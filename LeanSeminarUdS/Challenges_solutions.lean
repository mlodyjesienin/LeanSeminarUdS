module

import Mathlib.Tactic

/-- There is no non-trivial homomorphism `(ℝ, +) → ℤ/2ℤ`. -/
theorem hom_real_zmod_two (f : ℝ →+ ZMod 2) : f = 0 := by
  refine AddMonoidHom.ext fun x => ?_
  have h2 : ∀ y : ZMod 2, y + y = 0 := by decide
  calc f x = f (x / 2 + x / 2) := by rw [add_halves]
    _ = f (x / 2) + f (x / 2) := map_add f _ _
    _ = 0 := h2 _

/-- If `a³ = 1` and `a b a⁻¹ = b²`, then `b⁷ = 1`. -/
theorem pow_seven_eq_one {G : Type*} [Group G] (a b : G) (ha : a ^ 3 = 1)
    (hab : a * b * a⁻¹ = b ^ 2) : b ^ 7 = 1 := by
  -- conjugating by `aⁿ` raises `b` to the power `2ⁿ`
  have key : ∀ n : ℕ, a ^ n * b * (a ^ n)⁻¹ = b ^ (2 ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc a ^ (n + 1) * b * (a ^ (n + 1))⁻¹ = a * (a ^ n * b * (a ^ n)⁻¹) * a⁻¹ := by group
        _ = b ^ (2 ^ (n + 1)) := by rw [ih, ← conj_pow, hab, ← pow_mul, ← pow_succ']
  have h3 := key 3
  rw [ha, one_mul, inv_one, mul_one] at h3
  have h8 : b ^ 2 ^ 3 = b * b ^ 7 := pow_succ' b 7
  rw [h8] at h3
  exact mul_eq_left.mp h3.symm

/-- A subgroup of `(ℝ, +)` that contains an interval `(-ε, ε)` is all of `ℝ`. -/
theorem eq_top_of_interval (H : AddSubgroup ℝ) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ x, |x| < ε → x ∈ H) : H = ⊤ := by
  rw [AddSubgroup.eq_top_iff']
  intro x
  -- Archimedes: pick `n > |x| / ε`, then `x / n` is small and `x = n • (x / n)`
  obtain ⟨n, hn⟩ := exists_nat_gt (|x| / ε)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have hsmall : |x / n| < ε := by
    rw [abs_div, Nat.abs_cast, div_lt_iff₀ hn0]
    rwa [div_lt_iff₀ hε, mul_comm] at hn
  have hx : x = n • (x / n) := by
    rw [nsmul_eq_mul]
    field_simp
  rw [hx]
  exact H.nsmul_mem (h _ hsmall) n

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
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  -- the unit `u = 1 + √2`, with inverse `-1 + √2`
  let u : Zsqrt2ˣ :=
    { val := ⟨1 + √2, mem_Zsqrt2.2 ⟨1, 1, by simp⟩⟩
      inv := ⟨-1 + √2, mem_Zsqrt2.2 ⟨-1, 1, by simp⟩⟩
      val_inv := by
        ext
        simp only [Subring.coe_mul, Subring.coe_one]
        linear_combination h2
      inv_val := by
        ext
        simp only [Subring.coe_mul, Subring.coe_one]
        linear_combination h2 }
  have h1 : (1 : ℝ) < 1 + √2 := lt_add_of_pos_right _ (Real.sqrt_pos.2 two_pos)
  -- `n ↦ uⁿ` is injective, because `n ↦ (1 + √2)ⁿ` is strictly increasing in `ℝ`
  refine Infinite.of_injective (fun n : ℕ => u ^ n) fun m n hmn => ?_
  have h := congrArg (fun v : Zsqrt2ˣ => ((v : Zsqrt2) : ℝ)) hmn
  simp only [Units.val_pow_eq_pow_val, SubmonoidClass.coe_pow] at h
  exact (pow_right_strictMono₀ h1).injective h

/-- Bonus: IMO 2013 Shortlist, N1 -/
theorem n1 {f : ℕ+ → ℕ+} : (∀ m n : ℕ+, m * m + f n ∣ m * f m + n) ↔ f = id := by
  constructor
  · intro h
    have f2_eq_2 : f 2 = 2 := by
      specialize h 2 2
      obtain ⟨k, hk⟩ := exists_eq_mul_left_of_dvd (PNat.dvd_iff.mp h)
      have k_eq_1 : k = 1 := by
        nlinarith
      apply PNat.eq
      nlinarith
    funext x
    rw [id_eq]
    refine le_antisymm ?_ ?_
    · specialize h 2 x
      rw [f2_eq_2] at h
      have := PNat.le_of_dvd h
      simpa
    · specialize h x x
      have := PNat.le_of_dvd h
      change (x * x + f x : ℕ) ≤ x * f x + x at this
      change (x : ℕ) ≤ f x
      nlinarith [PNat.pos x, PNat.pos (f x)]
  · intro h
    simp [h]
