module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

variable {R : Type} [CommRing R]

/--
Exercise 1. Prove that the intersection of two basic opens is the basic open
of the product.
-/
theorem basicOpen_mul (f g : R) :
    PrimeSpectrum.basicOpen (f * g) =
    PrimeSpectrum.basicOpen f ⊓ PrimeSpectrum.basicOpen g := by
  ext p
  -- change f*g ∉ p.asIdeal ↔ f ∉ p.asIdeal ∧ g ∉ p.asIdeal
  simp only [PrimeSpectrum.basicOpen_eq_zeroLocus_compl, Set.mem_compl_iff,
    PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff, SetLike.mem_coe,
    TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
  rw [←not_iff_not, not_not, not_and_or, not_not, not_not]
  exact Ideal.IsPrime.mul_mem_iff_mem_or_mem p.isPrime
  -- constructor <;> contrapose <;> rw [not_and_or, not_not, not_not]
  -- · intro hfg
  --   rcases hfg with hf | hg
  --   · exact Ideal.mul_mem_right g p.asIdeal hf
  --   · rw [mul_comm]
  --     exact Ideal.mul_mem_right f p.asIdeal hg
  -- · exact (Ideal.IsPrime.mul_mem_iff_mem_or_mem p.isPrime).mp
#check Ideal.mul_mem_left
#check Ideal.mul_mem_right

/--
Exercise 2. If D(g) is contained in D(f), prove there is a unique ring
homomorphism from R_f to R_g whose composite with R → R_f is R → R_g.
-/
lemma basicOpen_subset_basicOpen_if_radical (f g : R)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    g ∈ (Ideal.span {f}).radical := by
  -- exact (PrimeSpectrum.basicOpen_le_basicOpen_iff g f).mp h
  replace h : ∀ p : PrimeSpectrum R, g ∉ p.asIdeal → f ∉ p.asIdeal := by
    intro p hg
    exact h hg
  replace h : ∀ p : PrimeSpectrum R, f ∈ p.asIdeal → g ∈ p.asIdeal := by
    intro p
    contrapose
    exact h p
  rw [←PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical]
  rw [PrimeSpectrum.zeroLocus_span]
  rw [PrimeSpectrum.mem_vanishingIdeal]
  intro p hp
  apply h
  rw [PrimeSpectrum.mem_zeroLocus] at hp
  rwa [Set.singleton_subset_iff] at hp
  -- rw [Ideal.mem_radical_iff]

#check PrimeSpectrum.zeroLocus
#check PrimeSpectrum.vanishingIdeal
#check PrimeSpectrum.basicOpen_le_basicOpen_iff

theorem existsUnique_restriction (f g : R)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    ∃! ρ : Localization.Away f →+* Localization.Away g,
      ρ.comp (algebraMap R (Localization.Away f)) =
        algebraMap R (Localization.Away g) := by
  replace h := basicOpen_subset_basicOpen_if_radical f g h
  rw [Ideal.mem_radical_iff] at h
  -- obtain ⟨n,h⟩ := h
  simp only [Ideal.mem_span_singleton] at h
  -- obtain ⟨a,h⟩ := h
  have hf_unit_local : IsUnit (algebraMap R (Localization.Away g) f) := by
    exact (IsLocalization.Away.algebraMap_isUnit_iff g).mpr h
    -- apply isUnit_iff_exists_inv.mpr
    -- apply Exists.intro ((algebraMap R (Localization.Away g) a)*
    --   (IsLocalization.Away.invSelf g )^n)
    -- rw [←mul_assoc, ←map_mul, mul_comm f a, h]
    -- rw [map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
  let ρ : Localization.Away f →+* Localization.Away g :=
    IsLocalization.Away.lift f hf_unit_local
  apply ExistsUnique.intro ρ
  · exact IsLocalization.Away.lift_comp f hf_unit_local
  · intro y hy
    symm
    apply IsLocalization.lift_unique
    intro a
    exact RingHom.congr_fun hy a

#check IsLocalization.Away.invSelf
#check Localization.Away.invSelf

#check IsLocalization.lift_unique
#check IsLocalization.Away.lift

noncomputable def restriction
    (f g : R)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    Localization.Away f →+* Localization.Away g :=
  Classical.choose (existsUnique_restriction f g h).exists

theorem restriction_spec
    (f g : R)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    (restriction f g h).comp
        (algebraMap R (Localization.Away f)) =
      algebraMap R (Localization.Away g) := by
  exact Classical.choose_spec
    (existsUnique_restriction f g h).exists

/--
Exercise 3a. Restriction along D(f) ⊆ D(f) is the identity.
-/
theorem restriction_self (f : R) :
    restriction f f le_rfl =
      RingHom.id (Localization.Away f) := by
  let res := restriction f f le_rfl
  let id :=  RingHom.id (Localization.Away f)
  obtain ⟨φ, hcomp, hunique⟩ :=
    existsUnique_restriction f f le_rfl
  have h_restriction_eq_phi : res = φ :=
    hunique (res) (restriction_spec f f le_rfl)
  have hid :
      id.comp
          (algebraMap R (Localization.Away f)) =
        algebraMap R (Localization.Away f) := by
    rw [RingHom.id_comp]
  have h_id_eq_phi : id = φ :=
    hunique id hid
  -- change res = id
  -- rw [h_restriction_eq_phi]
  -- rw [h_id_eq_phi]
  trans
  · assumption
  · symm
    assumption

/--
Exercise 3b. Restriction along D(k) ⊆ D(g) ⊆ D(f) agrees with
restriction along the composite inclusion.
-/
theorem restriction_comp
    (f g k : R)
    (hgf : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (hkg : PrimeSpectrum.basicOpen k ≤ PrimeSpectrum.basicOpen g) :
    (restriction g k hkg).comp (restriction f g hgf) =
      restriction f k (le_trans hkg hgf) := by
  let r_fg := restriction f g hgf
  let r_fk := restriction f k (le_trans hkg hgf)
  let r_gk := restriction g k hkg
  let comp_fg := restriction_spec f g hgf
  let comp_fk := restriction_spec f k (le_trans hkg hgf)
  let comp_gk := restriction_spec g k hkg
  let h := comp_gk
  rw [←comp_fk] at h
  rw [←comp_fg] at h
  apply IsLocalization.ringHom_ext (Submonoid.powers f)
  rw [RingHom.comp_assoc]
  exact h
