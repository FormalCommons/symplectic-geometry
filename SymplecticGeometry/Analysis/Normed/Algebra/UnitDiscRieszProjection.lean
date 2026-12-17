/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity
import SymplecticGeometry.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz
import SymplecticGeometry.MeasureTheory.Integral.CircleIntegral

/-!
# The Riesz idempotent of the part of the spectrum inside a circle

For an element `a` of a complex Banach algebra, Tau Ceti's
`rieszIdempotent a (spectrumBallClopens a μ r)` is the Riesz idempotent of the part of the
spectrum of `a` in the open disc `ball μ r`. When the circle `sphere μ r` misses the spectrum it
is the contour integral `(2πi)⁻¹ ∮_{|z - μ| = r} (z1 - a)⁻¹ dz` (Tau Ceti's
`rieszIdempotent_spectrumBallClopens`). Tau Ceti proves that it is an idempotent commuting with
`a` and that it depends continuously on `a` at each `a` whose spectrum misses the circle. This
file adds what the library uses besides, mostly for the unit circle `μ = 0`, `r = 1`.

The proof of `TauCeti.spectrumBallClopens_eq_bot_of_neg` is the negative-radius step of the proof
of Tau Ceti's `continuousAt_rieszIdempotent_spectrumBallClopens`.

## Main results

* `TauCeti.spectrumBallClopens_eq_bot_of_neg`: for a negative radius the part is empty.
* `TauCeti.map_rieszIdempotent_spectrumBallClopens`: the idempotent is natural under continuous
  algebra isomorphisms, in particular under conjugation of operators by an isomorphism of Banach
  spaces.
* `ContinuousWithinAt.rieszIdempotent_spectrumBallClopens`,
  `ContinuousAt.rieszIdempotent_spectrumBallClopens`,
  `ContinuousOn.rieszIdempotent_spectrumBallClopens`,
  `Continuous.rieszIdempotent_spectrumBallClopens`: continuity in a family, with the spectrum
  condition only where continuity is asked, from Tau Ceti's
  `continuousAt_rieszIdempotent_spectrumBallClopens`.
* `ContinuousLinearMap.eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_zero`,
  `ContinuousLinearMap.eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_self`: for an
  operator `T` on a complex Banach space, an eigenvector of `T` lies in the kernel of the
  idempotent only for an eigenvalue outside the closed disc, and, for the unit circle, in its
  range only for an eigenvalue of norm `< 1`; from
  `ContinuousLinearMap.mem_image_of_rieszIdempotent_apply_eq_self`.

## References

* [A. Hatcher, *Vector Bundles and K-Theory*][Hatcher2017], §2.1 (the splitting of a linear
  clutching function).
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995, §I.5.3.
* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4.
-/

public section

open Metric Set TopologicalSpace

namespace TauCeti

/-- The part of the spectrum inside a circle of negative radius is empty. -/
@[simp]
theorem spectrumBallClopens_eq_bot_of_neg {A : Type*} [Ring A] [Algebra ℂ A] {a : A} {μ : ℂ}
    {r : ℝ} (hr : r < 0) : spectrumBallClopens a μ r = ⊥ := by
  have h : Disjoint (sphere μ r) (spectrum ℂ a) := by
    rw [sphere_eq_empty_of_neg hr]
    exact empty_disjoint _
  exact Clopens.ext <| eq_empty_of_forall_notMem fun x hx ↦
    (dist_nonneg.trans_lt ((mem_spectrumBallClopens h).1 hx)).not_ge hr.le

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormedRing B]
  [NormedAlgebra ℂ B] [CompleteSpace B]

/-- The Riesz idempotent of the part of the spectrum inside a circle is natural under continuous
algebra isomorphisms. -/
theorem map_rieszIdempotent_spectrumBallClopens (φ : A ≃A[ℂ] B) (a : A) (μ : ℂ) (r : ℝ) :
    φ (rieszIdempotent a (spectrumBallClopens a μ r)) =
      rieszIdempotent (φ a) (spectrumBallClopens (φ a) μ r) := by
  have hspec : spectrum ℂ (φ a) = spectrum ℂ a := AlgEquiv.spectrum_eq (φ : A ≃ₐ[ℂ] B) a
  by_cases h : Disjoint (sphere μ r) (spectrum ℂ a)
  · have h' : Disjoint (sphere μ r) (spectrum ℂ (φ a)) := hspec ▸ h
    rcases lt_or_ge r 0 with hr | hr
    · rw [spectrumBallClopens_eq_bot_of_neg hr, spectrumBallClopens_eq_bot_of_neg hr,
        rieszIdempotent_bot, rieszIdempotent_bot, map_zero]
    have hres : ∀ z : ℂ, φ (resolvent a z) = resolvent (φ a) z := fun z ↦ by
      simp only [resolvent]
      rw [map_ringInverse φ, map_sub, AlgHomClass.commutes φ]
    rw [rieszIdempotent_spectrumBallClopens hr h, rieszIdempotent_spectrumBallClopens hr h',
      map_smul, ← φ.toContinuousLinearEquiv_apply, ← ContinuousLinearEquiv.circleIntegral_comp_comm]
    simp only [φ.toContinuousLinearEquiv_apply, hres]
  · have h' : ¬Disjoint (sphere μ r) (spectrum ℂ (φ a)) := hspec ▸ h
    rw [spectrumBallClopens_eq_bot_of_not_disjoint h, spectrumBallClopens_eq_bot_of_not_disjoint h',
      rieszIdempotent_bot, rieszIdempotent_bot, map_zero]

end TauCeti

open TauCeti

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

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- If the circle `sphere μ r` misses the spectrum of `T`, no nonzero vector in the kernel of the
Riesz idempotent of the part of the spectrum inside it is an eigenvector of `T` for an eigenvalue
`w` with `dist w μ ≤ r`. -/
theorem eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_zero {T : E →L[ℂ] E} {μ : ℂ}
    {r : ℝ} (h : Disjoint (sphere μ r) (spectrum ℂ T)) {v : E}
    (hP : rieszIdempotent T (spectrumBallClopens T μ r) v = 0) {w : ℂ} (hw : dist w μ ≤ r)
    (hT : T v = w • v) : v = 0 := by
  by_contra hv
  have hP' : rieszIdempotent T (spectrumBallClopens T μ r)ᶜ v = v := by
    rw [rieszIdempotent_compl]
    simp [hP]
  obtain ⟨z, hz, rfl⟩ := mem_image_of_rieszIdempotent_apply_eq_self _ hv hP' hT
  have hz' : ¬dist (z : ℂ) μ < r := by
    simpa [mem_spectrumBallClopens h] using hz
  exact disjoint_right.1 h z.property (mem_sphere.2 (le_antisymm hw (not_lt.mp hz')))

/-- If the unit circle misses the spectrum of `T`, no nonzero vector `v` in the range of the Riesz
idempotent of the part of the spectrum inside it satisfies `w • T v = v` for a scalar `w` with
`‖w‖ ≤ 1`: the eigenvalues of `T` on this range have norm `< 1`. -/
theorem eq_zero_of_rieszIdempotent_spectrumBallClopens_apply_eq_self {T : E →L[ℂ] E}
    (h : Disjoint (sphere (0 : ℂ) 1) (spectrum ℂ T)) {v : E}
    (hP : rieszIdempotent T (spectrumBallClopens T 0 1) v = v) {w : ℂ} (hw : ‖w‖ ≤ 1)
    (hT : w • T v = v) : v = 0 := by
  by_contra hv
  have hw0 : w ≠ 0 := by rintro rfl; simp at hT; exact hv hT.symm
  have hT' : T v = w⁻¹ • v := (eq_inv_smul_iff₀ hw0).mpr hT
  obtain ⟨z, hz, hzw⟩ := mem_image_of_rieszIdempotent_apply_eq_self _ hv hP hT'
  have hz' : ‖(z : ℂ)‖ < 1 := by
    simpa [mem_spectrumBallClopens h] using hz
  rw [hzw, norm_inv] at hz'
  have := (inv_lt_one₀ (norm_pos_iff.mpr hw0)).mp hz'
  linarith

end ContinuousLinearMap

end
