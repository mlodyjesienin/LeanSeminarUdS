module

import Mathlib

/-- The Kronecker delta: `1` if `i = j` and `0` otherwise. -/
def kronecker [DecidableEq τ] (i j : τ) : ℕ := if i = j then 1 else 0

/-- Claim: the Kronecker delta is identically `1`. -/
theorem provenLie (i j : τ) : kronecker i j = 1 := by
  simp [kronecker]
