module

import Mathlib.RingTheory.Artinian.Module

/-- An integral domain: a commutative ring without zero divisors that is
    nontrivial (has at least two elements). -/
class IsIntegralDomain (R : Type) [CommRing R] : Prop where
  no_zero_divisors : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0
  nontrivial : 2 ≤ Nat.card R

/-- Claim: every integral domain is a field. -/
theorem lie (R : Type) [CommRing R] [h : IsIntegralDomain R]
    : IsField R := by
  have ⟨_, _⟩ := Nat.card_pos_iff.mp (Nat.zero_lt_of_lt h.nontrivial)
  have : Nontrivial R := by
    rw [← not_subsingleton_iff_nontrivial]
    intro _
    simpa [Nat.card_unique] using h.nontrivial
  have : NoZeroDivisors R := ⟨fun hab => h.no_zero_divisors _ _ hab⟩
  exact Ring.isField_iff_maximal_bot.mpr inferInstance
