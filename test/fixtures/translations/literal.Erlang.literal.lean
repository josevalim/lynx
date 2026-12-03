module

public import Lynx
import Lynx.Runner.Elab
public import Lynx.Modules.Erlang.erlang

@[expose] public section

namespace Erlang.literal

section

set_option «match».ignoreUnusedAlts true

def «integers/0» : Except Lynx.Exception Lynx.Term :=
  pure
    (Lynx.Term.list
      [Lynx.Term.integer (-1), Lynx.Term.integer 0, Lynx.Term.integer 1,
        Lynx.Term.integer 9223372036854775808])

def «atoms/0» : Except Lynx.Exception Lynx.Term :=
  pure (Lynx.Term.list [Lynx.Term.atom "foo", Lynx.Term.atom "bar baz"])

def «empty_list/0» : Except Lynx.Exception Lynx.Term :=
  pure Lynx.Term.nil

def «tuples/0» : Except Lynx.Exception Lynx.Term :=
  pure
    (Lynx.Term.list
      [Lynx.Term.tuple #[], Lynx.Term.tuple #[Lynx.Term.atom "ok"],
        Lynx.Term.tuple #[Lynx.Term.atom "ok", Lynx.Term.integer 1],
        Lynx.Term.tuple
          #[Lynx.Term.atom "nested",
            Lynx.Term.tuple #[Lynx.Term.integer 1, Lynx.Term.list [Lynx.Term.atom "foo"]]]])

def «computed_tuples/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term :=
  pure (Lynx.Term.tuple #[Lynx.Term.atom "ok", _0, Lynx.Term.tuple #[_0, Lynx.Term.list [_0]]])

def «maps/0» : Except Lynx.Exception Lynx.Term :=
  pure
    (Lynx.Term.list
      [Lynx.Term.map [],
        Lynx.Term.map
          [(Lynx.Term.integer 1, Lynx.Term.map [(Lynx.Term.atom "b", Lynx.Term.integer 2)]),
            (Lynx.Term.atom "a", Lynx.Term.integer 1)]])

def «computed_maps/2» (_0 : Lynx.Term) (_1 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _2 ← pure (Lynx.Term.map (Lynx.Term.mapPutAll [] [(_0, Lynx.Term.integer 1), (_0, _1)]))
  pure
      (Lynx.Term.map (Lynx.Term.mapPutAll [] [(Lynx.Term.atom "a", Lynx.Term.integer 1), (_0, _2)]))

def «floats/0» : Except Lynx.Exception Lynx.Term :=
  pure
    (Lynx.Term.list
      [Lynx.Term.float ⟨Bool.true, 1023, 2251799813685248⟩, Lynx.Term.float ⟨Bool.false, 0, 0⟩,
        Lynx.Term.float ⟨Bool.true, 0, 0⟩, Lynx.Term.float ⟨Bool.false, 1023, 0⟩,
        Lynx.Term.float ⟨Bool.false, 1019, 2702159776422298⟩,
        Lynx.Term.float ⟨Bool.false, 26, 1528457577689945⟩, Lynx.Term.float ⟨Bool.false, 0, 1⟩,
        Lynx.Term.float ⟨Bool.false, 2046, 4503599627370495⟩,
        Lynx.Term.tuple
          #[Lynx.Term.atom "nested",
            Lynx.Term.list [Lynx.Term.float ⟨Bool.false, 1023, 2251799813685248⟩]],
        Lynx.Term.map
          [(Lynx.Term.integer 1, Lynx.Term.atom "integer"),
            (Lynx.Term.float ⟨Bool.false, 1023, 0⟩,
              Lynx.Term.float ⟨Bool.false, 1019, 2702159776422298⟩)]])

def «bitstrings/0» : Except Lynx.Exception Lynx.Term :=
  pure
    (Lynx.Term.list
      [Lynx.Term.bitstring ⟨#[0, 255]⟩ 0 (Lynx.Term.Bitstring.valid_aligned _),
        Lynx.Term.bitstring ⟨#[160]⟩ 3 (by decide +kernel),
        Lynx.Term.bitstring ⟨#[128, 255, 128]⟩ 1 (by decide +kernel)])

def lynx_literal_xcr6qjiw : Lynx.Term :=
  Lynx.Term.tuple
    #[Lynx.Term.integer 0, Lynx.Term.integer 1, Lynx.Term.integer 2, Lynx.Term.integer 3,
      Lynx.Term.integer 4, Lynx.Term.integer 5, Lynx.Term.integer 6, Lynx.Term.integer 7,
      Lynx.Term.integer 8, Lynx.Term.integer 9, Lynx.Term.integer 10, Lynx.Term.integer 11,
      Lynx.Term.integer 12, Lynx.Term.integer 13, Lynx.Term.integer 14, Lynx.Term.integer 15,
      Lynx.Term.integer 16, Lynx.Term.integer 17, Lynx.Term.integer 18, Lynx.Term.integer 19,
      Lynx.Term.integer 20, Lynx.Term.integer 21, Lynx.Term.integer 22, Lynx.Term.integer 23,
      Lynx.Term.integer 24, Lynx.Term.integer 25, Lynx.Term.integer 26, Lynx.Term.integer 27,
      Lynx.Term.integer 28, Lynx.Term.integer 29, Lynx.Term.integer 30, Lynx.Term.integer 31]

def «table/0» : Except Lynx.Exception Lynx.Term :=
  pure lynx_literal_xcr6qjiw

def «table_lookup/1» (_0 : Lynx.Term) : Except Lynx.Exception Lynx.Term := do
  let _3 ← Erlang.erlang.«element/2» _0 lynx_literal_xcr6qjiw
  let _1 ← Erlang.erlang.«+/2» _0 (Lynx.Term.integer 1)
  let _2 ← Erlang.erlang.«element/2» _1 lynx_literal_xcr6qjiw
  pure (Lynx.Term.tuple #[_3, _2])

def lynx_literal_bbjy4hhz : Lynx.Term :=
  Lynx.Term.list
    [Lynx.Term.integer 1, Lynx.Term.integer 2, Lynx.Term.integer 3, Lynx.Term.integer 4,
      Lynx.Term.integer 5, Lynx.Term.integer 6, Lynx.Term.integer 7, Lynx.Term.integer 8,
      Lynx.Term.list
        [Lynx.Term.integer 9, Lynx.Term.integer 10, Lynx.Term.integer 11, Lynx.Term.integer 12,
          Lynx.Term.integer 13, Lynx.Term.integer 14, Lynx.Term.integer 15, Lynx.Term.integer 16]]

def «pooled_list/0» : Except Lynx.Exception Lynx.Term :=
  pure lynx_literal_bbjy4hhz

def lynx_literal_pzlvkmdt : Lynx.Term :=
  Lynx.Term.map
    [(Lynx.Term.integer 1, Lynx.Term.integer 1), (Lynx.Term.integer 2, Lynx.Term.integer 2),
      (Lynx.Term.integer 3, Lynx.Term.integer 3), (Lynx.Term.integer 4, Lynx.Term.integer 4),
      (Lynx.Term.integer 5, Lynx.Term.integer 5), (Lynx.Term.integer 6, Lynx.Term.integer 6),
      (Lynx.Term.integer 7, Lynx.Term.integer 7), (Lynx.Term.integer 8, Lynx.Term.integer 8),
      (Lynx.Term.atom "nested",
        Lynx.Term.map
          [(Lynx.Term.integer 9, Lynx.Term.integer 9), (Lynx.Term.integer 10, Lynx.Term.integer 10),
            (Lynx.Term.integer 11, Lynx.Term.integer 11),
            (Lynx.Term.integer 12, Lynx.Term.integer 12),
            (Lynx.Term.integer 13, Lynx.Term.integer 13),
            (Lynx.Term.integer 14, Lynx.Term.integer 14),
            (Lynx.Term.integer 15, Lynx.Term.integer 15)])]

def «pooled_map/0» : Except Lynx.Exception Lynx.Term :=
  pure lynx_literal_pzlvkmdt

def lynx_literal_sxllxy4x : Lynx.Term :=
  Lynx.Term.bitstring
    ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25,
        26, 27, 28, 29, 30, 31, 32]⟩
    0 (Lynx.Term.Bitstring.valid_aligned _)

def «pooled_binary/0» : Except Lynx.Exception Lynx.Term :=
  pure lynx_literal_sxllxy4x

def lynx_literal_25irwduj : Lynx.Term :=
  Lynx.Term.tuple
    #[Lynx.Term.atom "nested",
      Lynx.Term.tuple
        #[Lynx.Term.integer 0, Lynx.Term.integer 1, Lynx.Term.integer 2, Lynx.Term.integer 3,
          Lynx.Term.integer 4, Lynx.Term.integer 5, Lynx.Term.integer 6, Lynx.Term.integer 7,
          Lynx.Term.integer 8, Lynx.Term.integer 9, Lynx.Term.integer 10, Lynx.Term.integer 11,
          Lynx.Term.integer 12, Lynx.Term.integer 13, Lynx.Term.integer 14, Lynx.Term.integer 15,
          Lynx.Term.integer 16, Lynx.Term.integer 17, Lynx.Term.integer 18, Lynx.Term.integer 19,
          Lynx.Term.integer 20, Lynx.Term.integer 21, Lynx.Term.integer 22, Lynx.Term.integer 23,
          Lynx.Term.integer 24, Lynx.Term.integer 25, Lynx.Term.integer 26, Lynx.Term.integer 27,
          Lynx.Term.integer 28, Lynx.Term.integer 29, Lynx.Term.integer 30, Lynx.Term.integer 31]]

def «pooled_nested/0» : Except Lynx.Exception Lynx.Term :=
  pure lynx_literal_25irwduj

def lynx_literal_ack5rlhe : Lynx.Term :=
  Lynx.Term.tuple
    #[Lynx.Term.bitstring
        ⟨#[82, 97, 110, 103, 101, 46, 110, 101, 119, 47, 50, 32, 97, 110, 100, 32, 102, 105, 114,
            115, 116, 46, 46, 108, 97, 115, 116, 32, 100, 101, 102, 97, 117, 108, 116, 32, 116, 111,
            32, 97, 32, 115, 116, 101, 112, 32, 111, 102, 32, 45, 49, 32, 119, 104, 101, 110, 32,
            108, 97, 115, 116, 32, 60, 32, 102, 105, 114, 115, 116, 46, 32, 85, 115, 101, 32, 82,
            97, 110, 103, 101, 46, 110, 101, 119, 40, 102, 105, 114, 115, 116, 44, 32, 108, 97, 115,
            116, 44, 32, 45, 49, 41, 32, 111, 114, 32, 102, 105, 114, 115, 116, 46, 46, 108, 97,
            115, 116, 47, 47, 45, 49, 44, 32, 111, 114, 32, 112, 97, 115, 115, 32, 49, 32, 105, 102,
            32, 116, 104, 97, 116, 32, 119, 97, 115, 32, 121, 111, 117, 114, 32, 105, 110, 116, 101,
            110, 116, 105, 111, 110]⟩
        0 (Lynx.Term.Bitstring.valid_aligned _),
      Lynx.Term.bitstring
        ⟨#[82, 97, 110, 103, 101, 46, 110, 101, 119, 47, 50, 32, 97, 110, 100, 32, 102, 105, 114,
            115, 116, 46, 46, 108, 97, 115, 116, 32, 100, 101, 102, 97, 117, 108, 116, 32, 116, 111,
            32, 97, 32, 115, 116, 101, 112, 32, 111, 102, 32, 45, 49, 32, 119, 104, 101, 110, 32,
            108, 97, 115, 116, 32, 60, 32, 102, 105, 114, 115, 116, 46, 32, 85, 115, 101, 32, 82,
            97, 110, 103, 101, 46, 110, 101, 119, 40, 102, 105, 114, 115, 116, 44, 32, 108, 97, 115,
            116, 44, 32, 45, 49, 41, 32, 111, 114, 32, 102, 105, 114, 115, 116, 46, 46, 108, 97,
            115, 116, 47, 47, 45, 49, 44, 32, 111, 114, 32, 112, 97, 115, 115, 32, 49, 32, 105, 102,
            32, 116, 104, 97, 116, 32, 119, 97, 115, 32, 121, 111, 117, 114, 32, 105, 110, 116, 101,
            110, 116, 105, 111, 110, 128]⟩
        1 (by decide +kernel)]

def «long_binaries/0» : Except Lynx.Exception Lynx.Term :=
  pure lynx_literal_ack5rlhe

end

end Erlang.literal
