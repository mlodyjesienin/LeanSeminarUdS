module

import Mathlib.Tactic

/-- There is no non-trivial homomorphism `(ℝ, +) → ℤ/2ℤ`. -/
theorem hom_real_zmod_two (f : ℝ →+ ZMod 2) : f = 0 := by
  sorry

/-- If `a³ = 1` and `a b a⁻¹ = b²`, then `b⁷ = 1`. -/
theorem pow_seven_eq_one {G : Type*} [Group G] (a b : G) (ha : a ^ 3 = 1)
    (hab : a * b * a⁻¹ = b ^ 2) : b ^ 7 = 1 := by
  sorry

/-- A subgroup of `(ℝ, +)` that contains an interval `(-ε, ε)` is all of `ℝ`. -/
theorem eq_top_of_interval (H : AddSubgroup ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x, |x| < ε → x ∈ H) : H = ⊤ := by
  sorry

/-- `ℤ[√2] = {a + b√2 | a, b ∈ ℤ}` as a subring of `ℝ`. -/
def Zsqrt2 : Subring ℝ where
  carrier := {x | ∃ a b : ℤ, x = a + b * √2}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a * c + 2 * b * d, a * d + b * c, ?_⟩
    have h : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast
    linear_combination (b * d : ℝ) * h
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by push_cast; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨-a, -b, by push_cast; ring⟩

lemma mem_Zsqrt2 {x : ℝ} : x ∈ Zsqrt2 ↔ ∃ a b : ℤ, x = a + b * √2 := Iff.rfl

/-- `ℤ[√2]` has infinitely many units. -/
theorem infinite_units_Zsqrt2 : Infinite Zsqrt2ˣ := by
  sorry

/-- Bonus: IMO 2013 Shortlist, N1 -/
theorem n1 {f : ℕ+ → ℕ+} : (∀ m n : ℕ+, m * m + f n ∣ m * f m + n) ↔ f = id := by
  sorry
