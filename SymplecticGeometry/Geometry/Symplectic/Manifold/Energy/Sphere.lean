/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere
public import SymplecticGeometry.Geometry.Manifold.Complex.Orientation
import SymplecticGeometry.Geometry.Symplectic.Manifold.Energy.Sphere.FromTauCeti
import SymplecticGeometry.Geometry.Manifold.Orientation.ComplexStructure
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import TauCeti.Geometry.Manifold.Algebra.SMul.Basic
import TauCeti.Geometry.Symplectic.Manifold.Energy.Surface

/-!
# The energy of a pseudoholomorphic sphere, read on the plane

Let `u : OnePoint ℂ → X` be a smooth map of the Riemann sphere, pseudoholomorphic for the complex
structure of the sphere and an almost complex structure `J`, which on the plane is a map
`w : ℝ × ℝ → X` read in the real coordinates `Complex.equivRealProdCLM`. For any two-form `form` on
any manifold `X`, the energy `TauCeti.SmoothTwoForm.energy` of `u` is the integral over `ℝ × ℝ` of
the area density `form(∂ₛw, ∂ₜw)` of `w`
(`TauCeti.SmoothTwoForm.energy_eq_integral_eval₂_of_forall_eq`). No closedness of `form` and no
compactness of `X` is needed: the energy identity
`TauCeti.SmoothTwoForm.energy_eq_integralTopForm_mpullback` turns the energy into the area
`∫_{S²} u^* form`, which `TauCeti.SmoothTwoForm.integralTopForm_mpullback_eq_integral_eval₂` reads
in the affine coordinate, and `TauCeti.SmoothTwoForm.eval₂_mfderiv_eq_of_forall_eq` passes from
that coordinate to the real coordinates of the plane.

The proof follows that of Tau Ceti's
`TauCeti.SmoothTwoForm.sphereIntegral_eq_integral_eval₂_of_forall_eq`
(`TauCeti.Geometry.Symplectic.Manifold.Energy.Sphere`), which computes the area of the class of
`u` in the same way for a closed `form` on a compact manifold.

The energy of any map of the Riemann sphere is unchanged when the map is composed with a Möbius
transformation `x ↦ g • x`, `g ∈ GL(2, ℂ)` (`TauCeti.SmoothTwoForm.energy_comp_smul`): this is
Tau Ceti's `TauCeti.SmoothTwoForm.energy_comp_diffeomorph` for that biholomorphism, since the
frames `(e, i e)` of the sphere are positive for the orientation of its complex structure.

## Main results

* `TauCeti.SmoothTwoForm.energy_eq_integral_eval₂_of_forall_eq`: the energy of a pseudoholomorphic
  sphere is the area of its plane chart.
* `TauCeti.SmoothTwoForm.energy_comp_smul`: the energy of a sphere is invariant under Möbius
  transformations.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 2.2 (the energy of a pseudoholomorphic sphere).
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open SymplecticGeometry (complexCurveOrientation complexCurveOrientation_def
  orientation_eq_orientationAt_complexCurveOrientation)

namespace TauCeti.SmoothTwoForm

attribute [local instance] Complex.finrank_real_complex_fact

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {form : SmoothTwoForm I X} {J : SmoothAlmostComplexStructure I X} {u : OnePoint ℂ → X}

/-- **The energy of a pseudoholomorphic sphere, read on the plane.** Let `form` be a two-form on a
manifold `X`, and let `u : OnePoint ℂ → X` be a smooth map of the Riemann sphere, pseudoholomorphic
for the complex structure of the sphere and `J`, which on the plane is a map `w : ℝ × ℝ → X` read
in the real coordinates `Complex.equivRealProdCLM`. Then the energy of `u` is the integral over
`ℝ × ℝ` of the area density `form(∂ₛw, ∂ₜw)` of `w`. -/
theorem energy_eq_integral_eval₂_of_forall_eq (hu : ContMDiff 𝓘(ℝ, ℂ) I ∞ u)
    (hhol : IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
      J u) {w : ℝ × ℝ → X} (huw : ∀ z : ℂ, u z = w (Complex.equivRealProdCLM z)) :
    form.energy J (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (complexCurveOrientation ℂ (OnePoint ℂ)) u =
      ∫ y, form.eval₂ (w y) (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineReal)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I w y stdComplexLineImag) := by
  simp_rw [eval₂_mfderiv_eq_of_forall_eq hu huw]
  -- Unfold: Tau Ceti's `integralTopForm_mpullback_eq_integral_eval₂` is stated with
  -- `complexManifoldOrientation ℂ (OnePoint ℂ)` reindexed to `Fin 2`, which is
  -- `complexCurveOrientation` by definition.
  rw [complexCurveOrientation_def, energy_eq_integralTopForm_mpullback hhol.isPseudoholomorphicAt,
    integralTopForm_mpullback_eq_integral_eval₂ hu]
  exact ((Complex.volume_preserving_equiv_real_prod.symm).integral_comp
    Complex.measurableEquivRealProd.symm.measurableEmbedding _).symm

/-- **The energy of a sphere is invariant under Möbius transformations.** For every map
`u : OnePoint ℂ → X` and every `g ∈ GL(2, ℂ)`, the energy of `x ↦ u (g • x)` is the energy of `u`,
both taken for the complex structure and orientation of the Riemann sphere. This is
`TauCeti.SmoothTwoForm.energy_comp_diffeomorph` for the biholomorphism `x ↦ g • x`. -/
theorem energy_comp_smul (g : GL (Fin 2) ℂ) :
    form.energy J (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (complexCurveOrientation ℂ (OnePoint ℂ)) (fun x ↦ u (g • x)) =
      form.energy J (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (complexCurveOrientation ℂ (OnePoint ℂ)) u := by
  have ho := orientation_eq_orientationAt_complexCurveOrientation (M := OnePoint ℂ)
    (Module.finrank_self ℂ)
  have hΦ : ⇑(Diffeomorph.constSmul 𝓘(ℝ, ℂ) ∞ g) = (g • · : OnePoint ℂ → _) :=
    funext (Diffeomorph.constSmul_apply g)
  have h := energy_comp_diffeomorph (form := form) (J := J) (u := u) ho ho
    (Diffeomorph.constSmul 𝓘(ℝ, ℂ) ∞ g) (by simp)
    (hΦ ▸ isPseudoholomorphic_iff.1 (isPseudoholomorphic_const_smul (M := OnePoint ℂ) g))
  rwa [hΦ] at h

end TauCeti.SmoothTwoForm

end
