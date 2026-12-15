# Used by "mix format"
locals_without_parens = [
  law: 2,
  laws: 2,
  server_law: 2,
  unbounded_server_law: 2,
  termination_suffix: 2,
  termination_suffix: 3,
  dynamic: 1,
  cutoff: 1,
  cutoff_impls: 1,
  cutoff_impls: 2,
  prelude: 1,
  postlude: 1
]

[
  inputs: ["{mix,.formatter}.exs", "{config,examples,lib,test}/**/*.{ex,exs}"],
  locals_without_parens: locals_without_parens,
  export: [locals_without_parens: locals_without_parens]
]
