# LYNX_DEBUG=lean LYNX_CACHE=0 mix run examples/model_checker/shop.exs
#
# A shop with a limited stock, whose buyers reserve an item and then confirm
# the purchase. The shop monitors each buyer between the two calls, so an item
# reserved by a buyer who dies before confirming goes back on the shelf. Over
# every interleaving of two buyers taking two turns each, whatever each one
# chooses, every item ends on the shelf or with a buyer who confirmed it.
# Another law holds for two buyers taking any number of turns: the shop's
# history, kept by a collector, counts the purchases confirmed and the
# reservations pending, and each item is always on the shelf, reserved, or
# confirmed. It explores the shop's configurations up to renaming their pids
# and references until no new one is found, in compiled code, which it
# trusts. The modules use Lynx.Recorder, as modules defined in a script have
# no BEAM file to translate.
ExUnit.start()

defmodule Shop do
  use Lynx.Recorder
  use GenServer

  def init(stock), do: {:ok, stock}

  def handle_call(:reserve, _from, 0), do: {:reply, :sold_out, 0}

  def handle_call(:reserve, {buyer, _tag}, stock) do
    ref = Process.monitor(buyer)
    {:reply, {:ok, ref}, stock - 1}
  end

  def handle_call({:confirm, ref}, _from, stock) do
    Process.demonitor(ref, [:flush])
    {:reply, :ok, stock}
  end

  def handle_info({:DOWN, _ref, :process, _buyer, _reason}, stock) do
    {:noreply, stock + 1}
  end
end

defmodule Buyer do
  # On each turn, reserves an item and then either confirms it or dies.
  use Lynx.Recorder
  use Lynx.Client

  def init(%{shop: shop}, _arg), do: %{shop: shop, bought: 0}

  def turn(state) do
    case GenServer.call(state.shop, :reserve, :infinity) do
      {:ok, ref} ->
        choices do
          :alive ->
            :ok = GenServer.call(state.shop, {:confirm, ref}, :infinity)
            {:ok, %{state | bought: state.bought + 1}}

          :dead ->
            {:stop, :crashed, state}
        end

      :sold_out ->
        {:ok, state}
    end
  end
end

defmodule Sales do
  # The purchases confirmed and the reservations still pending.
  use Lynx.Recorder
  use Lynx.Collector

  def init(_arg), do: %{confirmed: 0, reserved: []}

  def collect({:call, :reserve, {:ok, ref}, _from}, sales),
    do: %{sales | reserved: [ref | sales.reserved]}

  def collect({:call, {:confirm, ref}, :ok, _from}, sales),
    do: %{sales | confirmed: sales.confirmed + 1, reserved: List.delete(sales.reserved, ref)}

  def collect({:info, {:DOWN, ref, :process, _buyer, _reason}, _sender}, sales),
    do: %{sales | reserved: List.delete(sales.reserved, ref)}

  def collect(_event, sales), do: sales
end

defmodule ShopProofsTest do
  use ExUnit.Case, async: true
  use Lynx.Case
  @moduletag timeout: :infinity

  laws "shop" do
    def sold([]), do: 0
    def sold([%{state: buyer} | buyers]), do: buyer.bought + sold(buyers)

    def accounted?([%{state: stock}], buyers), do: stock + sold(buyers) == 2

    # The stock never goes negative, and every item ends on the shelf or with
    # a buyer who confirmed it, whatever each buyer chooses.
    server_law every_item_accounted,
      servers: [shop: {Shop, 2}],
      clients: [buyers: {Buyer, nil}],
      bound: [turns: 2, instances: 2],
      invariants: [shop: state >= 0],
      ensures: accounted?(servers.shop, clients.buyers),
      proof: ~LEAN"""
      lynx_check (depth := 16)
      """

    # Each item is on the shelf, reserved, or confirmed, however many turns
    # the buyers take. Once the shop sells out, no more reservations go
    # through, so the shop has finitely many states and histories once its
    # references are renamed.
    server_law every_item_tracked,
      servers: [shop: {Shop, 2}],
      clients: [buyers: {Buyer, nil}],
      bound: [turns: :infinity, instances: 2],
      history: {Sales, nil},
      invariants: [shop: state + history.confirmed + length(history.reserved) == 2],
      trust: :native,
      proof: ~LEAN"""
      lynx_check
      """
  end
end
