/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback

/-!
# `∂bar_J` of a function read in a chart that carries `J` to `i`

Let `J` be a smooth almost complex structure on a manifold `M`, and `ψ : M → ℂ` a partial
diffeomorphism that is pseudoholomorphic from `J` to multiplication by `i` at every point of its
source (`TauCeti.IsPseudoholomorphicAt`), as the
isothermal charts of `TauCeti.SmoothAlmostComplexStructure.exists_isothermal_partialDiffeomorph`
do. This file shows that the operator `∂bar_J` on functions (`dbarFunction`), evaluated on the
preimage under `dψ` of a vector `z : ℂ`, is the conjugate Wirtinger derivative of the function
read through `ψ⁻¹`, in the direction `z`. It uses Tau Ceti's
`OpenPartialHomeomorph.MDifferentiable.isPseudoholomorphicAt_symm`, by which `ψ⁻¹` is
pseudoholomorphic from `i` to `J`.

The file also records the trivial bound `κ * ‖∂_J f a‖ ≤ ‖∂bar_J f a‖` at a point `a` where
`∂_J f` (`delFunction`) vanishes, for a Riemannian metric on `M` that gives the operator norms.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_apply_mfderiv_symm_eq_conjWirtingerDeriv`:
  `∂bar_J f (dψ⁻¹ z) = conjWirtingerDeriv (f ∘ ψ.symm) · z`.
* `SmoothAlmostComplexStructure.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero`:
  if `∂_J f a = 0`, then `κ * ‖∂_J f a‖ ≤ ‖∂bar_J f a‖` for every real `κ`.
* `SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_apply_of_mdifferentiableAt`:
  on a complex manifold, for `h` holomorphic at `x` with values in a complex normed space,
  `∂bar (G ∘ h) x v = conjWirtingerDeriv G (h x) (dh_x v)`; for instance for a holomorphic
  chart. It composes Tau Ceti's `TauCeti.dbarFunction_comp_of_isPseudoholomorphicAt` with
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_self_apply`, and is the
  counterpart of Tau Ceti's `TauCeti.conjWirtingerDeriv_comp_apply_of_mdifferentiableAt`, where
  the holomorphic map goes the other way.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1.
-/

public section

open TauCeti Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Let `ψ` be a partial diffeomorphism from `M` to `ℂ` that is pseudoholomorphic from `J` to
multiplication by `i` at every point of its source. At `w` in its target, `∂bar_J f` at
`ψ.symm w`, evaluated on the preimage `dψ⁻¹ z` of `z : ℂ`, is the conjugate Wirtinger derivative
of `f ∘ ψ.symm` at `w` in the direction `z`. -/
theorem dbarFunction_apply_mfderiv_symm_eq_conjWirtingerDeriv
    (J : SmoothAlmostComplexStructure I M) {ψ : PartialDiffeomorph I 𝓘(ℝ, ℂ) M ℂ ∞}
    (hψ : ∀ y ∈ ψ.source, IsPseudoholomorphicAt J (ofComplexManifold ℂ ℂ) ψ y)
    {w : ℂ} (hw : w ∈ ψ.target) (f : M → F) (z : ℂ) :
    J.dbarFunction f (ψ.symm w) (mfderiv 𝓘(ℝ, ℂ) I ψ.symm w z) =
      conjWirtingerDeriv (f ∘ ψ.symm) w z := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set u := mfderiv 𝓘(ℝ, ℂ) I ψ.symm w z
  -- `ψ⁻¹` is pseudoholomorphic from `i` to `J` at `w`.
  have hJ : mfderiv 𝓘(ℝ, ℂ) I ψ.symm w (Complex.I • z) = J (ψ.symm w) u :=
    (ofComplexManifold_apply (E := ℂ) w z).symm ▸
      ((ψ.toOpenPartialHomeomorph_mdifferentiable hn).isPseudoholomorphicAt_symm hw
        (hψ _ (ψ.map_target hw))).mfderiv_apply_commute z
  rw [conjWirtingerDeriv_apply, ψ.fderiv_comp_symm_apply hn f hw,
    ψ.fderiv_comp_symm_apply hn f hw, hJ, dbarFunction_apply, ← Complex.coe_smul]
  norm_num
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- At a point `a` where `∂_J f` vanishes, `κ * ‖∂_J f a‖ ≤ ‖∂bar_J f a‖` for every real `κ`:
the left side is `0`. -/
theorem mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero
    (J : SmoothAlmostComplexStructure I M) {f : M → F} {a : M} (ha : J.delFunction f a = 0)
    (κ : ℝ) : κ * ‖J.delFunction f a‖ ≤ ‖J.dbarFunction f a‖ := by
  rw [ha, ContinuousLinearMap.opNorm_zero, mul_zero]
  exact ContinuousLinearMap.opNorm_nonneg _

section ComplexManifold

open scoped TauCeti.ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {E' F : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On a complex manifold `M`, with its own almost complex structure, let `h : M → E'` be
holomorphic at `x`, with values in a complex normed space, and `G : E' → F` real differentiable
at `h x`. Then `∂bar (G ∘ h)` at `x`, evaluated on `v`, is the conjugate Wirtinger derivative of
`G` at `h x` in the direction `dh_x v`. This applies to a holomorphic chart of `M`. -/
theorem dbarFunction_ofComplexManifold_comp_apply_of_mdifferentiableAt {h : M → E'} {x : M}
    (hh : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') h x) {G : E' → F}
    (hG : DifferentiableAt ℝ G (h x)) (v : TangentSpace 𝓘(ℝ, E) x) :
    (ofComplexManifold E M).dbarFunction (G ∘ h) x v =
      conjWirtingerDeriv G (h x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x v) := by
  rw [dbarFunction_comp_of_isPseudoholomorphicAt
    (isPseudoholomorphicAt_ofComplexManifold_iff.2 hh) hG.mdifferentiableAt,
    ContinuousLinearMap.comp_apply]
  exact dbarFunction_ofComplexManifold_self_apply G (h x) _

end ComplexManifold

end TauCeti.SmoothAlmostComplexStructure

end
