module

public import Mathlib.RingTheory.Spectrum.Prime.Topology

/-! # Some Exercises for Lean + AI Seminar at UdS -/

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


/--
Exercise 3a. A restriction map from R_f to itself is the identity.
-/
theorem restriction_self
    (f : R)
    (ρ : Localization.Away f →+* Localization.Away f)
    (hρ :
      ρ.comp (algebraMap R (Localization.Away f)) =
        algebraMap R (Localization.Away f)) :
    ρ = RingHom.id (Localization.Away f) := by
  sorry

/--
Exercise 3b. Restricting from R_f to R_g and then to R_k
equals restricting directly from R_f to R_k.
-/
theorem restriction_comp
    (f g k : R)
    (ρfg : Localization.Away f →+* Localization.Away g)
    (ρgk : Localization.Away g →+* Localization.Away k)
    (ρfk : Localization.Away f →+* Localization.Away k)
    (hfg :
      ρfg.comp (algebraMap R (Localization.Away f)) =
        algebraMap R (Localization.Away g))
    (hgk :
      ρgk.comp (algebraMap R (Localization.Away g)) =
        algebraMap R (Localization.Away k))
    (hfk :
      ρfk.comp (algebraMap R (Localization.Away f)) =
        algebraMap R (Localization.Away k)) :
    ρgk.comp ρfg = ρfk := by
  sorry

/--
Exercise 3c. Restriction maps in both directions are
mutually inverse.
-/
theorem restriction_inverse
    (f g : R)
    (ρfg : Localization.Away f →+* Localization.Away g)
    (ρgf : Localization.Away g →+* Localization.Away f)
    (hfg :
      ρfg.comp (algebraMap R (Localization.Away f)) =
        algebraMap R (Localization.Away g))
    (hgf :
      ρgf.comp (algebraMap R (Localization.Away g)) =
        algebraMap R (Localization.Away f)) :
    ρgf.comp ρfg = RingHom.id (Localization.Away f) ∧
      ρfg.comp ρgf = RingHom.id (Localization.Away g) := by
  sorry
