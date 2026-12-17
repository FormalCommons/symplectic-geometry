/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity
import SymplecticGeometry.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Basic

/-!
# The Riesz idempotent of the part of the spectrum inside a circle

For an element `a` of a complex Banach algebra, Tau Ceti's
`rieszIdempotent a (spectrumBallClopens a μ r)` is the Riesz idempotent of the part of the
spectrum of `a` in the open disc `ball μ r`. When `0 ≤ r` and the circle `sphere μ r` misses the
spectrum, it is the contour integral `(2πi)⁻¹ ∮_{|z - μ| = r} (z1 - a)⁻¹ dz` (Tau Ceti's
`rieszIdempotent_spectrumBallClopens`). Tau Ceti proves that it is an idempotent commuting with
`a` and that it depends continuously on `a` at each `a` whose spectrum misses the circle. This
file adds its naturality and the continuity of the idempotents of a continuous family.

## Main results

* `ContinuousAlgEquiv.map_rieszIdempotent_spectrumBallClopens`: the idempotent is natural under
  continuous algebra isomorphisms, in particular under conjugation of operators by an isomorphism
  of Banach spaces; from `ContinuousAlgHom.map_rieszIdempotent`.
* `ContinuousWithinAt.rieszIdempotent_spectrumBallClopens`,
  `ContinuousAt.rieszIdempotent_spectrumBallClopens`,
  `ContinuousOn.rieszIdempotent_spectrumBallClopens`,
  `Continuous.rieszIdempotent_spectrumBallClopens`: continuity in a family, with the spectrum
  condition only where continuity is asked, from Tau Ceti's
  `continuousAt_rieszIdempotent_spectrumBallClopens`.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995, §I.5.3.
* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4.
-/

public section

open Metric Set TauCeti TopologicalSpace

namespace ContinuousAlgEquiv

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B]
  [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The Riesz idempotent of the part of the spectrum inside a circle is natural under continuous
algebra isomorphisms. -/
theorem map_rieszIdempotent_spectrumBallClopens (φ : A ≃A[ℂ] B) (a : A) (μ : ℂ) (r : ℝ) :
    φ (rieszIdempotent a (spectrumBallClopens a μ r)) =
      rieszIdempotent (φ a) (spectrumBallClopens (φ a) μ r) := by
  have hspec : spectrum ℂ (φ a) = spectrum ℂ a := AlgEquiv.spectrum_eq (φ : A ≃ₐ[ℂ] B) a
  refine ContinuousAlgHom.map_rieszIdempotent (φ : A →A[ℂ] B) _ _ fun x hx ↦ ?_
  -- The goal's `spectrumBallClopens (φ a) μ r` is indexed by `φ a`, but its points are taken in
  -- the spectrum of `(φ : A →A[ℂ] B) a`. The two agree only after unfolding the coercion, which
  -- `rw` and `simp` do not do, so that side is closed by `exact`.
  by_cases h : Disjoint (sphere μ r) (spectrum ℂ a)
  · have h' : Disjoint (sphere μ r) (spectrum ℂ (φ a)) := hspec ▸ h
    rw [mem_spectrumBallClopens h]
    exact mem_spectrumBallClopens h'
  · have h' : ¬Disjoint (sphere μ r) (spectrum ℂ (φ a)) := hspec ▸ h
    rw [spectrumBallClopens_eq_bot_of_not_disjoint h]
    have hbot {s : Set ℂ} (y : s) : y ∉ (⊥ : Clopens s) := fun hy ↦ by
      rwa [← SetLike.mem_coe, Clopens.coe_bot] at hy
    exact iff_of_false
      (fun hm ↦ hbot _ ((SetLike.ext_iff.1 (spectrumBallClopens_eq_bot_of_not_disjoint h') _).1 hm))
      (hbot _)

end ContinuousAlgEquiv

section Continuity

variable {A X : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [TopologicalSpace X]
  {μ : ℂ} {r : ℝ}

/-- The Riesz idempotent of the part of the spectrum inside a circle, of a family continuous
within `s` at `x` whose spectrum at `x` misses the circle, is continuous within `s` at `x`. -/
@[fun_prop]
theorem ContinuousWithinAt.rieszIdempotent_spectrumBallClopens {f : X → A} {s : Set X} {x : X}
    (hf : ContinuousWithinAt f s x) (h : Disjoint (sphere μ r) (spectrum ℂ (f x))) :
    ContinuousWithinAt (fun y ↦ rieszIdempotent (f y) (spectrumBallClopens (f y) μ r)) s x :=
  (continuousAt_rieszIdempotent_spectrumBallClopens h).comp_continuousWithinAt hf

/-- The Riesz idempotent of the part of the spectrum inside a circle, of a family continuous at
`x` whose spectrum at `x` misses the circle, is continuous at `x`. -/
@[fun_prop]
theorem ContinuousAt.rieszIdempotent_spectrumBallClopens {f : X → A} {x : X}
    (hf : ContinuousAt f x) (h : Disjoint (sphere μ r) (spectrum ℂ (f x))) :
    ContinuousAt (fun y ↦ rieszIdempotent (f y) (spectrumBallClopens (f y) μ r)) x :=
  (continuousAt_rieszIdempotent_spectrumBallClopens h).comp hf

/-- The Riesz idempotent of the part of the spectrum inside a circle, of a family continuous on
`s` whose spectra on `s` miss the circle, is continuous on `s`. -/
@[fun_prop]
theorem ContinuousOn.rieszIdempotent_spectrumBallClopens {f : X → A} {s : Set X}
    (hf : ContinuousOn f s) (h : ∀ x ∈ s, Disjoint (sphere μ r) (spectrum ℂ (f x))) :
    ContinuousOn (fun x ↦ rieszIdempotent (f x) (spectrumBallClopens (f x) μ r)) s :=
  fun x hx ↦ (hf x hx).rieszIdempotent_spectrumBallClopens (h x hx)

/-- The Riesz idempotent of the part of the spectrum inside a circle depends continuously on the
element, along a continuous family whose spectra miss the circle. -/
@[continuity, fun_prop]
theorem Continuous.rieszIdempotent_spectrumBallClopens {f : X → A} (hf : Continuous f)
    (h : ∀ x, Disjoint (sphere μ r) (spectrum ℂ (f x))) :
    Continuous fun x ↦ rieszIdempotent (f x) (spectrumBallClopens (f x) μ r) :=
  continuous_iff_continuousAt.mpr fun x ↦ hf.continuousAt.rieszIdempotent_spectrumBallClopens (h x)

end Continuity

end
