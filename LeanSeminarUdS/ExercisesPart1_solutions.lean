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
  have h : op a b - 1 = (a - 1) * (b - 1) := by
    unfold op
    ring
  rw [← sub_ne_zero, h]
  exact mul_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hb)

instance : Mul A where
  mul a b := ⟨op a.val b.val, op_ne_one a.prop b.prop⟩

instance : Semigroup A where
  mul_assoc a b c := by
    apply Subtype.ext
    change op (op _ _) _ = op _ (op _ _)
    unfold op
    ring

instance : One A where
  one := ⟨2, by decide⟩

instance : Monoid A where
  one_mul a := by
    apply Subtype.ext
    change op 2 _ = _
    unfold op
    ring
  mul_one a := by
    apply Subtype.ext
    change op _ 2 = _
    unfold op
    ring

lemma op_inv_ne_one {a : ℚ} (ha : a ≠ 1) : a / (a - 1) ≠ 1 := by
  intro h
  rw [div_eq_one_iff_eq (sub_ne_zero.mpr ha)] at h
  linarith

instance : Inv A where
  inv a := ⟨a.val / (a.val - 1), op_inv_ne_one a.prop⟩

instance : Group A where
  inv_mul_cancel a := by
    have h : a.val - 1 ≠ 0 := sub_ne_zero.mpr a.prop
    apply Subtype.ext
    change op (_ / _) _ = 2
    unfold op
    field_simp
    ring

instance : CommMonoid A where
  mul_comm a b := by
    apply Subtype.ext
    change op _ _ = op _ _
    unfold op
    ring

instance : CommGroup A where

instance : IsLeftCancelMul A := by infer_instance

#check Group.toCancelMonoid

example (a b c d : A) : a * (b * (c * d)) = a * b * c * d := by
  simp only [mul_assoc]

example (a : A) : a ^ 2 * a ^ 3 = a ^ 5 := by
  rw [← pow_add]

example (a b : A) : (a * b)⁻¹ * a * b = 1 := by
  group

example (a b c : A) : a * b * c = c * b * a := by
  ac_rfl

example (a b c : Additive A) : a + b - a + c - b = c := by
  abel

example (a : A) (h : a * a = 1) : a.val = 0 ∨ a.val = 2 := by
  have h1 : op a.val a.val = 2 := congrArg Subtype.val h
  unfold op at h1
  have h2 : a.val * (a.val - 2) = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left
    exact h3
  · right
    linear_combination h3

example (z : A) (hz : z.val = 0) : orderOf z = 2 := by
  apply orderOf_eq_prime
  · apply Subtype.ext
    rw [pow_two]
    change op z.val z.val = 2
    rw [hz]
    norm_num [op]
  · intro h
    have := congrArg Subtype.val h
    change z.val = 2 at this
    rw [hz] at this
    norm_num at this

example {G : Type*} [Group G] (H : Subgroup G) (hH : H.index = 2) : H.Normal := by
  exact Subgroup.normal_of_index_eq_two hH

example {G : Type*} [Group G] {p : ℕ} (hp : p.Prime) (hG : Nat.card G = p) :
    IsCyclic G := by
  have : Fact p.Prime := ⟨hp⟩
  exact isCyclic_of_prime_card hG
