/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
import Lake

open Lake DSL

package lse where
  version := v!"1.0.0"

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "25e572b8074098af3f09d4cb2a4231cbdc584534"

@[default_target] lean_lib LSE where
  moreLeanArgs := #["-DwarningAsError=true"]
lean_lib Challenge
lean_lib Solution where
  moreLeanArgs := #["-DwarningAsError=true"]
