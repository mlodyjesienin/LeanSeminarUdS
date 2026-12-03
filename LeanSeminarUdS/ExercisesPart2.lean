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
  sorry

/--
Exercise 2. If D(g) is contained in D(f), prove there is a unique ring
homomorphism from R_f to R_g whose composite with R → R_f is R → R_g.
-/
theorem existsUnique_restriction (f g : R)
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    ∃! ρ : Localization.Away f →+* Localization.Away g,
      ρ.comp (algebraMap R (Localization.Away f)) =
        algebraMap R (Localization.Away g) := by
  sorry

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
  sorry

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
  sorry
