module

import Mathlib

/-- The Kronecker delta: `1` if `i = j` and `0` otherwise. -/
def kronecker [DecidableEq τ] (i j : τ) : ℕ := if i = j then 1 else 0

/-- Claim: the Kronecker delta is identically `1`. -/
theorem provenLie (i j : τ) : kronecker i j = 1 := by
  simp [kronecker]

/- Why does this compile?

The definition of `kronecker` is fine: it takes `[DecidableEq τ]` as an argument, so it
works for any `τ : Sort u_1`. The theorem has no such argument, so Lean must synthesize
`DecidableEq τ` itself, while the universe level of the auto-bound `τ : Sort _` is still
undetermined. Instance search finds `decidableEq_of_subsingleton`, which needs
`Subsingleton τ`. This is satisfied by the instance `Subsingleton p` for `p : Prop`, which
forces `τ : Prop`. Then `i = j` holds by proof irrelevance.
-/
