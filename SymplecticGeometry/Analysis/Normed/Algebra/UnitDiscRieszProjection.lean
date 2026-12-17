/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Continuity
public import TauCeti.MeasureTheory.Integral.Circle.Integral
import TauCeti.Analysis.Normed.Algebra.Spectrum
import SymplecticGeometry.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz
import SymplecticGeometry.MeasureTheory.Integral.CircleIntegral

/-!
# The Riesz projection onto the spectrum inside the unit disc

For an element `a` of a complex Banach algebra `A`, `unitDiscRieszProjection a` is the contour
integral `(2πi)⁻¹ ∮_{|z| = 1} (z1 - a)⁻¹ dz` of Mathlib's `resolvent` over the unit circle.

When no point of the spectrum of `a` lies on the unit circle, the integral is Tau Ceti's Riesz
idempotent of the part of the spectrum in the open unit disc, Tau Ceti's
`spectrumBallClopens a 0 1` (`unitDiscRieszProjection_eq_rieszIdempotent`, from Tau Ceti's
`rieszIdempotent_spectrumBallClopens`).

Hence `unitDiscRieszProjection a` is an idempotent commuting with `a`, and for an operator `T`
on a complex Banach space an eigenvector of `T` lies in its kernel only for an eigenvalue of norm
`> 1` and in its range only for an eigenvalue of norm `< 1`.

The projection is natural under continuous algebra isomorphisms, in particular under conjugation
of operators by an isomorphism of Banach spaces, and depends continuously on `a` as long as the
spectrum avoids the unit circle.

The proof of `Commute.unitDiscRieszProjection_right` adapts that of Tau Ceti's
`Commute.integral_smul_resolvent_right` from integrals over cycles to circle integrals.

## Main results

* `SymplecticGeometry.unitDiscRieszProjection`: the contour integral above.
* `SymplecticGeometry.unitDiscRieszProjection_eq_rieszIdempotent`: it is the Riesz idempotent of
  the part of the spectrum in the open unit disc.
* `SymplecticGeometry.isIdempotentElem_unitDiscRieszProjection`,
  `SymplecticGeometry.commute_unitDiscRieszProjection`: it is an idempotent commuting with `a`.
* `SymplecticGeometry.map_unitDiscRieszProjection`,
  `SymplecticGeometry.unitDiscRieszProjection_conjContinuousAlgEquiv`: naturality.
* `SymplecticGeometry.continuousAt_unitDiscRieszProjection`: continuity at each element whose
  spectrum avoids the unit circle, from Tau Ceti's
  `continuousAt_rieszIdempotent_spectrumBallClopens` and the upper hemicontinuity of the spectrum
  (`spectrum.eventually_disjoint_of_isClosed`).
* `ContinuousWithinAt.unitDiscRieszProjection`, `ContinuousAt.unitDiscRieszProjection`,
  `ContinuousOn.unitDiscRieszProjection`, `Continuous.unitDiscRieszProjection`: continuity in a
  family, with the spectrum condition only where continuity is asked.
* `SymplecticGeometry.eq_zero_of_unitDiscRieszProjection_apply_eq_zero`,
  `SymplecticGeometry.eq_zero_of_unitDiscRieszProjection_apply_eq_self`: where the eigenvalues
  of the two pieces lie, from `ContinuousLinearMap.mem_image_of_rieszIdempotent_apply_eq_self`
  (an eigenvalue on the range of a Riesz idempotent lies in its part of the spectrum).

## References

* [A. Hatcher, *Vector Bundles and K-Theory*][Hatcher2017], §2.1 (the splitting of a linear
  clutching function).
* T. Kato, *Perturbation Theory for Linear Operators*, Springer, 1995, §I.5.3.
* J. B. Conway, *A Course in Functional Analysis*, second edition, VII.4.
-/

public section

noncomputable section

open Complex Metric Set Filter TopologicalSpace TauCeti

open scoped Real Topology

namespace SymplecticGeometry

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormedRing B] [NormedAlgebra ℂ B]

/-- The **Riesz projection** of `a` for the unit circle: the contour integral
`(2πi)⁻¹ ∮_{|z| = 1} (z1 - a)⁻¹ dz` of the resolvent of `a`. When the spectrum of `a` avoids the
unit circle, it is the Riesz idempotent of the part of the spectrum in the open unit disc
(`unitDiscRieszProjection_eq_rieszIdempotent`). -/
def unitDiscRieszProjection (a : A) : A :=
  (2 * π * I)⁻¹ • ∮ z in C(0, 1), resolvent a z

theorem unitDiscRieszProjection_def (a : A) :
    unitDiscRieszProjection a = (2 * π * I)⁻¹ • ∮ z in C(0, 1), resolvent a z := (rfl)

/-- `unitDiscRieszProjection` is natural under continuous algebra isomorphisms. -/
theorem map_unitDiscRieszProjection (φ : A ≃A[ℂ] B) (a : A) :
    φ (unitDiscRieszProjection a) = unitDiscRieszProjection (φ a) := by
  have hres : ∀ z : ℂ, φ (resolvent a z) = resolvent (φ a) z := fun z ↦ by
    simp only [resolvent]
    rw [map_ringInverse φ, map_sub, AlgHomClass.commutes φ]
  rw [unitDiscRieszProjection_def, unitDiscRieszProjection_def, map_smul,
    ← φ.toContinuousLinearEquiv_apply, ← ContinuousLinearEquiv.circleIntegral_comp_comm]
  simp only [φ.toContinuousLinearEquiv_apply, hres]

variable [CompleteSpace A]

/-- If the spectrum of `a` avoids the unit circle, `unitDiscRieszProjection a` is Tau Ceti's Riesz
idempotent of the part of the spectrum in the open unit disc. -/
theorem unitDiscRieszProjection_eq_rieszIdempotent (a : A)
    (h : ∀ z ∈ spectrum ℂ a, ‖z‖ ≠ 1) :
    unitDiscRieszProjection a = rieszIdempotent a (spectrumBallClopens a 0 1) := by
  rw [unitDiscRieszProjection_def, rieszIdempotent_spectrumBallClopens zero_le_one
    (disjoint_right.2 fun z hz hs ↦ h z hz (mem_sphere_zero_iff_norm.1 hs))]

/-- If the spectrum of `a` avoids the unit circle, `unitDiscRieszProjection a` is idempotent. -/
theorem isIdempotentElem_unitDiscRieszProjection (a : A) (h : ∀ z ∈ spectrum ℂ a, ‖z‖ ≠ 1) :
    IsIdempotentElem (unitDiscRieszProjection a) := by
  rw [unitDiscRieszProjection_eq_rieszIdempotent a h]
  exact isIdempotentElem_rieszIdempotent a _

/-- Every element commuting with `a` commutes with `unitDiscRieszProjection a`. -/
theorem _root_.Commute.unitDiscRieszProjection_right {a b : A} (hb : Commute b a) :
    Commute b (unitDiscRieszProjection a) := by
  rw [unitDiscRieszProjection_def]
  refine Commute.smul_right ?_ _
  by_cases hi : CircleIntegrable (resolvent a) 0 1
  · have hl := (ContinuousLinearMap.mul ℂ A b).circleIntegral_comp_comm hi
    have hr := ((ContinuousLinearMap.mul ℂ A).flip b).circleIntegral_comp_comm hi
    simp only [ContinuousLinearMap.mul_apply', ContinuousLinearMap.flip_apply] at hl hr
    rw [Commute, SemiconjBy, ← hl, ← hr]
    exact circleIntegral.integral_congr zero_le_one fun z _ ↦ hb.resolvent_right z
  · rw [circleIntegral.integral_undef hi]
    exact Commute.zero_right b

/-- `a` commutes with its Riesz projection `unitDiscRieszProjection a`. -/
theorem commute_unitDiscRieszProjection (a : A) : Commute a (unitDiscRieszProjection a) :=
  (Commute.refl a).unitDiscRieszProjection_right

/-- The Riesz projection is continuous at every element whose spectrum avoids the unit circle. -/
theorem continuousAt_unitDiscRieszProjection {a : A} (h : ∀ z ∈ spectrum ℂ a, ‖z‖ ≠ 1) :
    ContinuousAt unitDiscRieszProjection a := by
  have hdisj (b : A) :
      Disjoint (sphere (0 : ℂ) 1) (spectrum ℂ b) ↔ ∀ z ∈ spectrum ℂ b, ‖z‖ ≠ 1 := by
    simp only [Set.disjoint_right, mem_sphere_zero_iff_norm, ne_eq]
  -- Near `a` the spectrum still avoids the unit circle, and there the integrand is continuous.
  -- Near `a` the spectrum still avoids the unit circle, and there the projection is Tau Ceti's
  -- Riesz idempotent of the part of the spectrum inside it.
  refine (continuousAt_rieszIdempotent_spectrumBallClopens ((hdisj a).2 h)).congr ?_
  filter_upwards [spectrum.eventually_disjoint_of_isClosed isClosed_sphere ((hdisj a).2 h)]
    with b hb
  exact (unitDiscRieszProjection_eq_rieszIdempotent b ((hdisj b).1 hb)).symm

/-- The Riesz projection of a family continuous within `s` at `x`, whose spectrum at `x` avoids
the unit circle, is continuous within `s` at `x`. -/
@[fun_prop]
theorem _root_.ContinuousWithinAt.unitDiscRieszProjection {X : Type*} [TopologicalSpace X]
    {f : X → A} {s : Set X} {x : X} (hf : ContinuousWithinAt f s x)
    (h : ∀ z ∈ spectrum ℂ (f x), ‖z‖ ≠ 1) :
    ContinuousWithinAt (fun y ↦ unitDiscRieszProjection (f y)) s x :=
  (continuousAt_unitDiscRieszProjection h).comp_continuousWithinAt hf

/-- The Riesz projection of a family continuous at `x`, whose spectrum at `x` avoids the unit
circle, is continuous at `x`. -/
@[fun_prop]
theorem _root_.ContinuousAt.unitDiscRieszProjection {X : Type*} [TopologicalSpace X]
    {f : X → A} {x : X} (hf : ContinuousAt f x) (h : ∀ z ∈ spectrum ℂ (f x), ‖z‖ ≠ 1) :
    ContinuousAt (fun y ↦ unitDiscRieszProjection (f y)) x :=
  (continuousAt_unitDiscRieszProjection h).comp hf

/-- The Riesz projection of a family continuous on `s`, whose spectra on `s` avoid the unit
circle, is continuous on `s`. -/
@[fun_prop]
theorem _root_.ContinuousOn.unitDiscRieszProjection {X : Type*} [TopologicalSpace X]
    {f : X → A} {s : Set X} (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, ∀ z ∈ spectrum ℂ (f x), ‖z‖ ≠ 1) :
    ContinuousOn (fun x ↦ unitDiscRieszProjection (f x)) s :=
  fun x hx ↦ (hf x hx).unitDiscRieszProjection (h x hx)

/-- The Riesz projection depends continuously on the element, along a continuous family whose
spectra avoid the unit circle. -/
@[continuity, fun_prop]
theorem _root_.Continuous.unitDiscRieszProjection {X : Type*} [TopologicalSpace X] {f : X → A}
    (hf : Continuous f) (h : ∀ x, ∀ z ∈ spectrum ℂ (f x), ‖z‖ ≠ 1) :
    Continuous fun x ↦ unitDiscRieszProjection (f x) :=
  continuous_iff_continuousAt.mpr fun x ↦ hf.continuousAt.unitDiscRieszProjection (h x)

end SymplecticGeometry

namespace SymplecticGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- The Riesz projection of the conjugate `e ∘ T ∘ e⁻¹` of an operator `T` is the conjugate of
the Riesz projection of `T`. -/
theorem unitDiscRieszProjection_conjContinuousAlgEquiv (e : E ≃L[ℂ] F) (T : E →L[ℂ] E) :
    unitDiscRieszProjection (e.conjContinuousAlgEquiv T) =
      e.conjContinuousAlgEquiv (unitDiscRieszProjection T) :=
  (map_unitDiscRieszProjection _ T).symm

/-- If the spectrum of `T` avoids the unit circle, no nonzero vector in the kernel of
`unitDiscRieszProjection T` is an eigenvector of `T` for an eigenvalue `w` with `‖w‖ ≤ 1`. -/
theorem eq_zero_of_unitDiscRieszProjection_apply_eq_zero {T : E →L[ℂ] E}
    (h : ∀ z ∈ spectrum ℂ T, ‖z‖ ≠ 1) {v : E} (hP : unitDiscRieszProjection T v = 0) {w : ℂ}
    (hw : ‖w‖ ≤ 1) (hT : T v = w • v) : v = 0 := by
  by_contra hv
  have hP' : rieszIdempotent T (spectrumBallClopens T 0 1)ᶜ v = v := by
    rw [rieszIdempotent_compl, ← unitDiscRieszProjection_eq_rieszIdempotent T h]
    simp [hP]
  obtain ⟨z, hz, rfl⟩ :=
    ContinuousLinearMap.mem_image_of_rieszIdempotent_apply_eq_self _ hv hP' hT
  have hz' : ¬ ‖(z : ℂ)‖ < 1 := by
    simpa [mem_spectrumBallClopens (disjoint_right.2 fun z hz hs ↦
      h z hz (mem_sphere_zero_iff_norm.1 hs))] using hz
  exact h z z.property (le_antisymm hw (not_lt.mp hz'))

/-- If the spectrum of `T` avoids the unit circle, no nonzero vector `v` in the range of
`unitDiscRieszProjection T` satisfies `w • T v = v` for a scalar `w` with `‖w‖ ≤ 1`: the
eigenvalues of `T` on this range have norm `< 1`. -/
theorem eq_zero_of_unitDiscRieszProjection_apply_eq_self {T : E →L[ℂ] E}
    (h : ∀ z ∈ spectrum ℂ T, ‖z‖ ≠ 1) {v : E} (hP : unitDiscRieszProjection T v = v) {w : ℂ}
    (hw : ‖w‖ ≤ 1) (hT : w • T v = v) : v = 0 := by
  by_contra hv
  have hw0 : w ≠ 0 := by rintro rfl; simp at hT; exact hv hT.symm
  have hT' : T v = w⁻¹ • v := (eq_inv_smul_iff₀ hw0).mpr hT
  rw [unitDiscRieszProjection_eq_rieszIdempotent T h] at hP
  obtain ⟨z, hz, hzw⟩ :=
    ContinuousLinearMap.mem_image_of_rieszIdempotent_apply_eq_self _ hv hP hT'
  have hz' : ‖(z : ℂ)‖ < 1 := by
    simpa [mem_spectrumBallClopens (disjoint_right.2 fun z hz hs ↦
      h z hz (mem_sphere_zero_iff_norm.1 hs))] using hz
  rw [hzw, norm_inv] at hz'
  have := (inv_lt_one₀ (norm_pos_iff.mpr hw0)).mp hz'
  linarith

end SymplecticGeometry

end
