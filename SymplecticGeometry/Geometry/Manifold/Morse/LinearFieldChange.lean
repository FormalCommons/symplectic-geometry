/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Local
public import TauCeti.Geometry.Manifold.Morse.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.Morse.LocalFunctionChange
import SymplecticGeometry.Topology.Algebra.Module.BilinearForm

/-!
# Changing a function near a nondegenerate critical point along a common linear field

Let `p` be a nondegenerate critical point of a smooth `f : M → ℝ`, and let `e` be a chart of the
maximal atlas at `p`. Let `f'` be smooth on the source of `e`, with `f' p = f p` and `p` a
critical point of `f'`, and write `B` and `B'` for the second derivatives of `f ∘ e.symm` and
`f' ∘ e.symm` at `e p`. Suppose that one linear map `A` and one `c > 0` satisfy
`c * (‖A z‖ ^ 2 + ‖B z‖ ^ 2) ≤ B z (A z)` and the same with `B'` for every `z`: this is the
inequality of `SymplecticGeometry.exists_gradientLike_chain_of_sigNeg_eq` for the quadratic forms
`z ↦ B z z / 2` and `z ↦ B' z z / 2`, whose derivatives at `z` are `B z` and `B' z`. Then `f` can
be replaced inside any neighbourhood of `p` by a smooth function equal to `f'` near `p`, without
new critical points.

Since `B` is invertible, `A` is bounded below
(`ContinuousLinearMap.exists_pos_mul_norm_sq_le_norm_sq_of_isInvertible`), so `B` and `B'` are
Lyapunov forms of `A`, and the field read from `z ↦ A (z - e p)` through `e` is gradient-like
near `p` both for `f` and for `f'`
(`SymplecticGeometry.isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub`). Near `p` it agrees
with a field gradient-like for `f` on all of `M`
(`SymplecticGeometry.IsGradientLikeAt.exists_isGradientLike_eventuallyEq`). The
change of function at a nondegenerate critical point with the field fixed, Proposition 9.23 (a) of
[CieliebakEliashberg2012] (`TauCeti.IsManifoldNondegenerateCriticalPoint.
exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul` in
`Morse/LocalFunctionChange.lean`), then gives the function, at time `1`.

## Main results

* `TauCeti.IsManifoldNondegenerateCriticalPoint.exists_isCompact_eventuallyEq_of_mul_le_apply`:
  the change of function.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Proposition 9.23
-/

public section

open Set Filter
open scoped ContDiff Manifold Topology
open TauCeti TauCeti.Manifold SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

namespace TauCeti.IsManifoldNondegenerateCriticalPoint

/-- **Changing a function near a nondegenerate critical point along a common linear field.** On
a σ-compact Hausdorff manifold, let `p` be a nondegenerate critical point of a smooth `f`, and
let `e` be a chart of the maximal atlas at `p`. Let `f'` be smooth on the source of `e`, with
`f' p = f p` and `p` a critical point of `f'`. Write `B` and `B'` for the second derivatives of
`f ∘ e.symm` and `f' ∘ e.symm` at `e p`, and suppose that some `A` and `c > 0` satisfy
`c * (‖A z‖ ^ 2 + ‖B z‖ ^ 2) ≤ B z (A z)` and `c * (‖A z‖ ^ 2 + ‖B' z‖ ^ 2) ≤ B' z (A z)` for
every `z`. Then for every neighbourhood `U` of `p` there are a compact `K ⊆ U ∩ e.source`, with
`p` in its interior, and a smooth `g : M → ℝ` equal to `f` outside `K` and to `f'` near `p`, with
no critical point in `K` other than `p`. -/
theorem exists_isCompact_eventuallyEq_of_mul_le_apply [T2Space M] [SigmaCompactSpace M]
    {f f' : M → ℝ} {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ f) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hpe : p ∈ e.source)
    (hf' : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f' e.source) (hff' : f' p = f p)
    (hp' : p ∈ criticalPoints 𝓘(ℝ, E) f') {A : E →L[ℝ] E} {c : ℝ} (hc : 0 < c)
    (hA : ∀ z, c * (‖A z‖ ^ 2 + ‖fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p) z‖ ^ 2) ≤
      fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p) z (A z))
    (hA' : ∀ z, c * (‖A z‖ ^ 2 + ‖fderiv ℝ (fderiv ℝ (f' ∘ e.symm)) (e p) z‖ ^ 2) ≤
      fderiv ℝ (fderiv ℝ (f' ∘ e.symm)) (e p) z (A z))
    {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ K : Set M, IsCompact K ∧ K ⊆ U ∩ e.source ∧ p ∈ interior K ∧
      ∃ g : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ g ∧ (∀ x ∉ K, g x = f x) ∧ g =ᶠ[𝓝 p] f' ∧
        ∀ x ∈ K, x ∈ criticalPoints 𝓘(ℝ, E) g → x = p := by
  have he₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  have hpc := (isManifoldNondegenerateCriticalPoint_modelWithCornersSelf_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (m := 2) (by simp) he) hpe).1 hp
  -- Since `B` is invertible, `A` is bounded below.
  obtain ⟨k, hk, hkA⟩ :=
    ContinuousLinearMap.exists_pos_mul_norm_sq_le_norm_sq_of_isInvertible hpc.isInvertible hc hA
  -- The linear field read through `e`.
  set Y : (x : M) → TangentSpace 𝓘(ℝ, E) x :=
    fun x ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (A (e x - e p))
  have hY : VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm Y =ᶠ[𝓝 (e p)]
      fun z ↦ A (z - e p) := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hpe)] with z hz
    rw [VectorField.mpullback_symm_apply_eq_mvfderiv_of_mem_maximalAtlas Y he₁ hz]
    have h := e.mvfderiv_apply_mfderiv_symm_apply_of_mem_maximalAtlas he₁ hz (A (z - e p))
    simp only [Y]
    rw [e.right_inv hz]
    exact h
  -- It is gradient-like near `p` for every function with the inequality at `p`.
  have hYat (φ : M → ℝ) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ e.source)
      (hpφ : p ∈ criticalPoints 𝓘(ℝ, E) φ)
      (h : ∀ z, c * (‖A z‖ ^ 2 + ‖fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e p) z‖ ^ 2) ≤
        fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e p) z (A z)) : IsGradientLikeAt φ Y p := by
    have hft : ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target :=
      (hφ.contDiffOn_comp_symm_of_mem_maximalAtlas he).mono fun z hz ↦ ⟨hz, e.map_target hz⟩
    have hd : ContDiffAt ℝ 2 (φ ∘ e.symm) (e p) :=
      (hft.contDiffAt (e.open_target.mem_nhds (e.map_source hpe))).of_le (by simp)
    refine isGradientLikeAt_of_mpullback_eventuallyEq_apply_sub he hpe
      (hd.hasFDerivAt_fderiv le_rfl)
      ((mvfderiv_modelWithCornersSelf_eq_zero_iff_fderiv_comp_symm_eq_zero he₁ hpe).1
        (TauCeti.mem_criticalPoints.1 hpφ)) hY (mul_pos hc hk) fun v ↦ ?_
    nlinarith [h v, hkA v, sq_nonneg ‖fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e p) v‖]
  -- A field gradient-like for `f` on `M` that is `Y` near `p`.
  obtain ⟨X, hX, hXY⟩ :=
    (hYat f hf.contMDiffOn hp.mem_criticalPoints hA).exists_isGradientLike_eventuallyEq
  obtain ⟨K, hK, hKV, hpK, F, hFc, -, hFK, -, hF1, -, -, hFcrit⟩ :=
    hp.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul hX hf
      (isOpen_interior.inter e.open_source) ⟨mem_interior_iff_mem_nhds.2 hU, hpe⟩
      (hf'.mono inter_subset_right) ((hYat f' hf' hp' hA').congr_field hXY) hff' one_pos
  exact ⟨K, hK, fun x hx ↦ ⟨interior_subset (hKV hx).1, (hKV hx).2⟩, hpK, F 1,
    hFc.comp (contMDiff_const.prodMk contMDiff_id), hFK 1, hF1, hFcrit 1⟩

end TauCeti.IsManifoldNondegenerateCriticalPoint

end
