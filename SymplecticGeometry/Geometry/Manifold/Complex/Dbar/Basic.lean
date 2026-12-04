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
* `SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_apply_mfderiv_extChartAt_symm`:
  the same identity on a complex manifold, for its almost complex structure and the inverse of
  an extended chart, `∂bar f (dχ⁻¹ w) = conjWirtingerDeriv (f ∘ χ.symm) · w`.
* `SmoothAlmostComplexStructure.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero`:
  if `∂_J f a = 0`, then `κ * ‖∂_J f a‖ ≤ ‖∂bar_J f a‖` for every real `κ`.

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [IsManifold 𝓘(ℝ, E) ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On a complex manifold `M` modelled on `E`, let `χ` be the extended chart at `p` and `u` a point
of its target. Then `∂bar f` at `χ.symm u`, for the almost complex structure of `M`, evaluated on
the image `dχ⁻¹ w` of `w : E`, is the conjugate Wirtinger derivative of `f ∘ χ.symm` at `u` in the
direction `w`. -/
theorem dbarFunction_ofComplexManifold_apply_mfderiv_extChartAt_symm {p : M} {u : E}
    (hu : u ∈ (extChartAt 𝓘(ℝ, E) p).target) (f : M → F) (w : E) :
    (ofComplexManifold E M).dbarFunction f ((extChartAt 𝓘(ℝ, E) p).symm u)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm u w) =
      conjWirtingerDeriv (f ∘ (extChartAt 𝓘(ℝ, E) p).symm) u w := by
  -- `dχ⁻¹` turns multiplication by `i` into the almost complex structure.
  have hJ := ofComplexManifold_apply_mfderivWithin_extChartAt_symm (v := w) hu
  rw [modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ] at hJ
  have hs : ⇑(extChartAt 𝓘(ℝ, E) p).symm = (chartAt E p).symm := by
    ext; simp
  have hu' : u ∈ (chartAt E p).target := by simpa using hu
  have hd := fun v ↦ OpenPartialHomeomorph.fderiv_comp_symm_apply_of_mem_maximalAtlas
    (𝕜 := ℝ) (n := ∞) (by simp) (IsManifold.chart_mem_maximalAtlas p) hu' f v
  rw [conjWirtingerDeriv_apply, hs, hd, hd, ← hs, ← hJ, dbarFunction_apply, ← Complex.coe_smul]
  norm_num

end ComplexManifold
end TauCeti.SmoothAlmostComplexStructure

end
