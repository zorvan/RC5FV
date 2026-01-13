import Lake
open Lake DSL

package "tests" where
  version := v!"0.1.0"
  keywords := #["math"]
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩ -- pretty-prints `fun a ↦ b`
  ]

require "leanprover-community" / "mathlib" @ git "v4.22.0"
require "Paper-Proof" / "paperproof" @ git "v2.4.0"
require smt from git "https://github.com/ufmg-smite/lean-smt.git" @ "639e0417651be92f0d4991aca861c52fd34c9c1a"

@[default_target]
lean_lib «Tests» where
  -- add any library configuration options here
