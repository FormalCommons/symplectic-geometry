/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Local
public import TauCeti.Geometry.Manifold.Morse.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Geometry.Manifold.Morse.LocalCoordinates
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

The field read from `z ↦ A (z - e p)` through `e` is gradient-like near `p` both for `f` and for
`f'` (`SymplecticGeometry.isGradientLikeAt_apply_sub_of_le_apply`), since `B` is invertible and
so `A` is bounded below
(`ContinuousLinearMap.exists_pos_mul_norm_sq_le_norm_sq_of_isInvertible`). A cutoff glues it to
the gradient of any smooth metric into a field gradient-like for `f` on all of `M`
(`SymplecticGeometry.IsGradientLike.one_sub_smul_add_smul_right_of_forall_mem_tsupport`). The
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

open Bundle Set Metric Filter Function
open scoped ContDiff Manifold Topology
open TauCeti TauCeti.Manifold SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

namespace SymplecticGeometry

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- In a chart `e` of the maximal atlas at a critical point `p` of a function `φ` smooth on the
source of `e`, let `B` be the second derivative of `φ ∘ e.symm` at `e p`. If
`c * (‖A v‖ ^ 2 + ‖B v‖ ^ 2) ≤ B v (A v)` and `k * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2` for every `v`, with
`c, k > 0`, then the linear field `z ↦ A (z - e p)` satisfies the gradient-like inequality for
`φ ∘ e.symm` near `e p`. -/
private theorem exists_pos_eventually_mul_le_apply_sub {φ : M → ℝ}
    {e : OpenPartialHomeomorph M E} (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {p : M}
    (hpe : p ∈ e.source) (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ e.source)
    (hp : p ∈ criticalPoints 𝓘(ℝ, E) φ) {A : E →L[ℝ] E} {c k : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hkA : ∀ v, k * ‖v‖ ^ 2 ≤ ‖A v‖ ^ 2)
    (h : ∀ v, c * (‖A v‖ ^ 2 + ‖fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e p) v‖ ^ 2) ≤
      fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e p) v (A v)) :
    ∃ c' > 0, ∀ᶠ z in 𝓝 (e p), c' * (‖A (z - e p)‖ ^ 2 + ‖fderiv ℝ (φ ∘ e.symm) z‖ ^ 2) ≤
      fderiv ℝ (φ ∘ e.symm) z (A (z - e p)) := by
  have he₁ := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  have hft : ContDiffOn ℝ ∞ (φ ∘ e.symm) e.target :=
    (hφ.contDiffOn_comp_symm_of_mem_maximalAtlas he).mono fun z hz ↦ ⟨hz, e.map_target hz⟩
  have hd : ContDiffAt ℝ 2 (φ ∘ e.symm) (e p) :=
    (hft.contDiffAt (e.open_target.mem_nhds (e.map_source hpe))).of_le (by simp)
  have hD₀ : fderiv ℝ (φ ∘ e.symm) (e p) = 0 :=
    (mvfderiv_modelWithCornersSelf_eq_zero_iff_fderiv_comp_symm_eq_zero he₁ hpe).1
      (mem_criticalPoints.1 hp)
  refine (isGradientLikeAt_apply_sub_of_le_apply (hd.hasFDerivAt_fderiv le_rfl) hD₀
    (mul_pos hc hk) fun v ↦ ?_).exists_pos_eventually_mul_le
  nlinarith [h v, hkA v, sq_nonneg ‖fderiv ℝ (fderiv ℝ (φ ∘ e.symm)) (e p) v‖]

end SymplecticGeometry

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
  -- Since `B` is invertible, `A` is bounded below, and the linear field is gradient-like in the
  -- chart near `e p`, for `f` and for `f'`.
  obtain ⟨k, hk, hkA⟩ :=
    ContinuousLinearMap.exists_pos_mul_norm_sq_le_norm_sq_of_isInvertible hpc.isInvertible hc hA
  obtain ⟨c₁, hc₁, h₁⟩ := exists_pos_eventually_mul_le_apply_sub he hpe hf.contMDiffOn
    hp.mem_criticalPoints hc hk hkA hA
  obtain ⟨c₂, hc₂, h₂⟩ := exists_pos_eventually_mul_le_apply_sub he hpe hf' hp' hc hk hkA hA'
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (h₁.and (h₂.and (e.open_target.mem_nhds (e.map_source hpe))))
  -- The linear field read through `e`.
  set Y : (x : M) → TangentSpace 𝓘(ℝ, E) x :=
    fun x ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) (A (e x - e p))
  have hY (z : E) (hz : z ∈ e.target) :
      mvfderiv 𝓘(ℝ, E) e (e.symm z) (Y (e.symm z)) = A (z - e p) := by
    have h := e.mvfderiv_apply_mfderiv_symm_apply_of_mem_maximalAtlas he₁ hz (A (z - e p))
    simp only [Y]
    rw [e.right_inv hz]
    exact h
  have hYf : ∀ z ∈ ball (e p) r₀,
      c₁ * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (Y (e.symm z))‖ ^ 2 +
          ‖fderiv ℝ (f ∘ e.symm) z‖ ^ 2) ≤
        fderiv ℝ (f ∘ e.symm) z (mvfderiv 𝓘(ℝ, E) e (e.symm z) (Y (e.symm z))) := by
    intro z hz
    rw [hY z (hball z hz).2.2]
    exact (hball z hz).1
  have hYf' : ∀ z ∈ ball (e p) r₀,
      c₂ * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (Y (e.symm z))‖ ^ 2 +
          ‖fderiv ℝ (f' ∘ e.symm) z‖ ^ 2) ≤
        fderiv ℝ (f' ∘ e.symm) z (mvfderiv 𝓘(ℝ, E) e (e.symm z) (Y (e.symm z))) := by
    intro z hz
    rw [hY z (hball z hz).2.2]
    exact (hball z hz).2.1
  have hYat (x : M) (hx : x ∈ e.source) (hxb : e x ∈ ball (e p) r₀) : IsGradientLikeAt f Y x := by
    rw [mem_ball] at hxb
    exact isGradientLikeAt_of_mul_le_fderiv_comp_symm he hx (r := r₀ - dist (e x) (e p))
      (by linarith) hc₁ fun z hz ↦ hYf z (ball_subset_ball' (by linarith) hz)
  have hY'p : IsGradientLikeAt f' Y p := isGradientLikeAt_of_mul_le_fderiv_comp_symm he hpe hr₀ hc₂
    hYf'
  -- A field gradient-like for `f` on `M`: the gradient of a smooth metric.
  obtain ⟨gM⟩ : Nonempty
      (ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) :=
    nonempty_contMDiffRiemannianMetric
  have hX₀ := isGradientLike_mgradient gM f
  set X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x :=
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨gM.toRiemannianMetric⟩
    mgradient 𝓘(ℝ, E) f
  -- A cutoff, equal to `1` near `p` and to `0` off `W`.
  set W := e.source ∩ e ⁻¹' ball (e p) (r₀ / 2)
  have hW : IsOpen W := e.isOpen_inter_preimage isOpen_ball
  have himage (s : ℝ) (hs : s < r₀) : e.symm '' closedBall (e p) s ⊆ e.source ∧
      IsClosed (e.symm '' closedBall (e p) s) := by
    have hst : closedBall (e p) s ⊆ e.target :=
      fun z hz ↦ (hball z (closedBall_subset_ball hs hz)).2.2
    exact ⟨image_subset_iff.2 fun z hz ↦ e.map_target (hst hz),
      ((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hst)).isClosed⟩
  set T := e.symm '' closedBall (e p) (r₀ / 4)
  have hTW : T ⊆ W := by
    rintro _ ⟨z, hz, rfl⟩
    have hzt : z ∈ e.target := (hball z (closedBall_subset_ball (by linarith) hz)).2.2
    refine ⟨e.map_target hzt, ?_⟩
    rw [mem_preimage, e.right_inv hzt]
    exact closedBall_subset_ball (by linarith) hz
  obtain ⟨χ, -, hχr, hχ0, hχ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (I := 𝓘(ℝ, E))
    (n := (⊤ : ℕ∞)) hW.isClosed_compl (himage _ (by linarith)).2
    (disjoint_compl_left_iff_subset.2 hTW)
  have hχ (x : M) : χ x ∈ Icc (0 : ℝ) 1 := hχr (mem_range_self x)
  -- The support of `χ` lies in `e.symm '' closedBall (e p) (r₀ / 2)`, where `Y` is gradient-like.
  have hsupp : tsupport χ ⊆ e.symm '' closedBall (e p) (r₀ / 2) := by
    refine closure_minimal (fun x hx ↦ ?_) (himage _ (by linarith)).2
    have hxW : x ∈ W := by_contra fun h ↦ hx ((hχ0 x).1 h)
    exact ⟨e x, ball_subset_closedBall hxW.2, e.left_inv hxW.1⟩
  set X : (x : M) → TangentSpace 𝓘(ℝ, E) x := fun y ↦ (1 - χ y) • X₀ y + χ y • Y y
  have hX : IsGradientLike f X := by
    refine hX₀.one_sub_smul_add_smul_right_of_forall_mem_tsupport hχ fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := hsupp hx
    have hzt : z ∈ e.target := (hball z (closedBall_subset_ball (by linarith) hz)).2.2
    refine hYat _ (e.map_target hzt) ?_
    rw [e.right_inv hzt]
    exact closedBall_subset_ball (by linarith) hz
  -- Near `p`, the field is `Y`, which is gradient-like for `f'` there.
  have hT : T ∈ 𝓝 p := by
    have h := e.symm.image_mem_nhds (e.map_source hpe)
      (closedBall_mem_nhds (e p) (show 0 < r₀ / 4 by linarith))
    rwa [e.left_inv hpe] at h
  have hXY : X =ᶠ[𝓝 p] Y := by
    filter_upwards [hT] with y hy
    dsimp only [X]
    rw [(hχ1 y).1 hy, sub_self, zero_smul, one_smul, zero_add]
  obtain ⟨K, hK, hKV, hpK, F, hFc, -, hFK, -, hF1, -, -, hFcrit⟩ :=
    hp.exists_isCompact_family_eventuallyEq_one_sub_smul_add_smul hX hf
      (isOpen_interior.inter e.open_source) ⟨mem_interior_iff_mem_nhds.2 hU, hpe⟩
      (hf'.mono inter_subset_right) (hY'p.congr_field hXY) hff' one_pos
  exact ⟨K, hK, fun x hx ↦ ⟨interior_subset (hKV hx).1, (hKV hx).2⟩, hpK, F 1,
    hFc.comp (contMDiff_const.prodMk contMDiff_id), hFK 1, hF1, hFcrit 1⟩

end TauCeti.IsManifoldNondegenerateCriticalPoint

end
