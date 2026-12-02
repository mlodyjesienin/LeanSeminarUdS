module

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel

def A : Type := {x : ℚ // x ≠ 1}
def op (a b : ℚ) : ℚ := a * b - a - b + 2

lemma op_ne_one {a b : ℚ} (ha : a ≠ 1) (hb : b ≠ 1) : op a b ≠ 1 := by
  sorry

instance : Mul A := sorry

instance : Semigroup A := sorry

instance : One A where
  one := ⟨2, sorry⟩

instance : Monoid A := sorry

lemma op_inv_ne_one {a : ℚ} (ha : a ≠ 1) : a / (a - 1) ≠ 1 := by
  sorry

instance : Inv A where
  inv a := ⟨a.val / (a.val - 1), op_inv_ne_one a.prop⟩

instance : Group A := sorry

instance : CommMonoid A := sorry

instance : CommGroup A := sorry

instance : IsLeftCancelMul A := sorry

#check Group.toCancelMonoid

example (a b c d : A) : a * (b * (c * d)) = a * b * c * d := by
  -- simp only [mul_assoc]
  sorry

example (a : A) : a ^ 2 * a ^ 3 = a ^ 5 := by
  -- rw [← pow_add]
  sorry

example (a b : A) : (a * b)⁻¹ * a * b = 1 := by
  -- group
  sorry

example (a b c : A) : a * b * c = c * b * a := by
  -- ac_rfl
  sorry

example (a b c : Additive A) : a + b - a + c - b = c := by
  -- abel
  sorry

example (a : A) (h : a * a = 1) : a.val = 0 ∨ a.val = 2 := by
  sorry

example (z : A) (hz : z.val = 0) : orderOf z = 2 := by
  sorry

example {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) : H.Normal := by
  sorry

example {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p) :
    IsCyclic G := by
  sorry
