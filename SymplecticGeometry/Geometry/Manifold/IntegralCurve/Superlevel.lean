/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Topology.OmegaLimit
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Monotone

/-!
# Forward integral curves in a compact superlevel set

Let `v` be a `C¹` vector field on a boundaryless manifold `M`, and `g : M → ℝ` a function which is
differentiable with `dg(v) ≥ 0` on an open set `U`. Then the relative superlevel set
`K = U ∩ {c ≤ g}`, when it is closed, is forward invariant: the maximal integral curve of `v`
through a point of `K` stays in `K` at every positive time of its interval of existence
(`SymplecticGeometry.mapsTo_maximalIntegralCurve_of_eq_inter_setOf_le`). The set `K` need not be
a level set of a regular value, and `v` may vanish on its boundary; what keeps the curves in `K`
is that `g` cannot decrease along them while they are in `U`.

If moreover `K` is compact, `dg(v) > 0` at the points of `U` where `v` does not vanish, and `v`
vanishes nowhere in `K` except possibly at `p`, then through every point of `K` there is an
integral curve defined for all positive time which stays in `K` and converges to `p`
(`SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOf_le`). There `v`
need only be `C¹` at the points of `U`: the proof runs on the open submanifold `U`, where the
curve is the maximal integral curve, and carries it back to `M` by the inclusion, along Tau
Ceti's `IsMIntegralCurveOn.map_of_mfderiv_eq`. On `U`, the cluster points as `t → ∞` lie in
`K`, and the maximal curves through them stay among the cluster points (Tau Ceti's
`TauCeti.mapClusterPt_atTop_maximalIntegralCurve`). Since `g` increases along the curve, it
takes one value at all cluster points, so it is constant along the curves through them, `dg(v)`
vanishes there, and they are zeros of `v`, hence equal to `p`. Tau Ceti's
`TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset` turns this into convergence.

This argument follows the proof of Tau Ceti's
`TauCeti.mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient`
(`TauCeti/Geometry/Manifold/Morse/GradientFlow.lean`), for a negative gradient, adapted here to a
field along which `g` increases, with `g` only differentiable on `U`.

## Main results

* `SymplecticGeometry.mapsTo_maximalIntegralCurve_of_eq_inter_setOf_le`: forward invariance of a
  closed relative superlevel set.
* `SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOf_le`: in a compact
  relative superlevel set in which `v` vanishes at most at `p`, the forward integral curves
  exist for all positive time, stay in the set and converge to `p`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 9, on gradient-like vector fields and Lyapunov functions.
-/

public section

open Filter Set TopologicalSpace
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g : M → ℝ} {U K : Set M} {c : ℝ} {x : M}

/-- **A closed relative superlevel set is forward invariant.** Let `v` be a `C¹` vector field on
a boundaryless manifold and `g` a function differentiable with `dg(v) ≥ 0` on an open set `U`.
If `K = U ∩ {c ≤ g}` is closed, the maximal integral curve of `v` through a point of `K` lies in
`K` at every nonnegative time of its interval of existence. -/
theorem mapsTo_maximalIntegralCurve_of_eq_inter_setOf_le
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K = U ∩ {y | c ≤ g y}) (hg : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) g y)
    (hgv : ∀ y ∈ U, 0 ≤ mvfderiv I g y (v y)) (hx : x ∈ K) :
    MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x ∩ Ici 0) K := by
  set γ := maximalIntegralCurve v x
  set J := maximalIntegralCurveInterval v x
  have hγ : IsMIntegralCurveOn γ v J := isMIntegralCurveOn_maximalIntegralCurve hv
  have hJ : IsOpen J := isOpen_maximalIntegralCurveInterval
  rintro b ⟨hb, hb0⟩
  have h0 : (0 : ℝ) ∈ J := zero_mem_maximalIntegralCurveInterval hv.contMDiffAt
  have hIcc : Icc 0 b ⊆ J := ordConnected_maximalIntegralCurveInterval.out h0 hb
  -- Continuous induction on `[0, b]`: from a time in `K`, the curve stays in `U` for a while,
  -- and `g` does not decrease along it there.
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := γ ⁻¹' K) ?_ ?_ ?_ ⟨hb0, le_rfl⟩
  · rw [inter_comm]
    exact (hγ.continuousOn.mono hIcc).preimage_isClosed_of_isClosed isClosed_Icc hK
  · simpa only [mem_preimage, γ, maximalIntegralCurve_zero] using hx
  · rintro t ⟨htK, htb⟩
    have htJ : t ∈ J := hIcc (Ico_subset_Icc_self htb)
    have hcont : ContinuousAt γ t := (hγ.continuousOn.continuousWithinAt htJ).continuousAt
      (hJ.mem_nhds htJ)
    have hKt : γ t ∈ U ∩ {y | c ≤ g y} := hKU ▸ htK
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      (inter_mem (hJ.mem_nhds htJ) (hcont.preimage_mem_nhds (hU.mem_nhds hKt.1)))
    filter_upwards [Ioo_mem_nhdsGT (show t < t + ε by linarith)] with u hu
    have hsub : Icc t u ⊆ Metric.ball t ε := fun r hr ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2, hu.2]
    have hmem (r : ℝ) (hr : r ∈ Icc t u) : r ∈ J ∧ γ r ∈ U := hball (hsub hr)
    have hmono := (hγ.mono fun r hr ↦ (hmem r hr).1).monotoneOn_comp (convex_Icc t u)
      (fun r hr ↦ hg _ (hmem r hr).2) (fun r hr ↦ hgv _ (hmem r (interior_subset hr)).2)
      ⟨le_rfl, hu.1.le⟩ ⟨hu.1.le, le_rfl⟩ hu.1.le
    rw [mem_preimage, hKU]
    exact ⟨(hmem u ⟨hu.1.le, le_rfl⟩).2, hKt.2.trans hmono⟩

/-- The case of `exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOf_le` where `v` is `C¹` on
all of `M`, with the conclusion that the curve tends to a zero of `v` in `K`. -/
private theorem exists_isMIntegralCurveOn_Ici_tendsto_of_contMDiff
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K = U ∩ {y | c ≤ g y}) (hg : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) g y)
    (hgv : ∀ y ∈ U, v y ≠ 0 → 0 < mvfderiv I g y (v y))
    (hp : (K ∩ {y | v y = 0}).Subsingleton) (hx : x ∈ K) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ici 0) ∧ MapsTo γ (Ici 0) K ∧
      ∃ q ∈ K ∩ {y | v y = 0}, Tendsto γ atTop (𝓝 q) := by
  set γ := maximalIntegralCurve v x
  have hgv' (y : M) (hy : y ∈ U) : 0 ≤ mvfderiv I g y (v y) := by
    by_cases h : v y = 0
    · rw [h, map_zero]
    · exact (hgv y hy h).le
  have hI : Ici 0 ⊆ maximalIntegralCurveInterval v x :=
    Ici_subset_maximalIntegralCurveInterval_of_isCompact_of_mapsTo hv hK
      (mapsTo_maximalIntegralCurve_of_eq_inter_setOf_le hv hU hK.isClosed hKU hg hgv' hx)
  have hmaps : MapsTo γ (Ici 0) K := fun t ht ↦
    mapsTo_maximalIntegralCurve_of_eq_inter_setOf_le hv hU hK.isClosed hKU hg hgv' hx ⟨hI ht, ht⟩
  have hγ : IsMIntegralCurveOn γ v (Ici 0) := (isMIntegralCurveOn_maximalIntegralCurve hv).mono hI
  have hKsub : K ⊆ U := hKU ▸ inter_subset_left
  have hmono : MonotoneOn (g ∘ γ) (Ici 0) := hγ.monotoneOn_comp (convex_Ici 0)
    (fun t ht ↦ hg _ (hKsub (hmaps ht))) fun t ht ↦ hgv' _ (hKsub (hmaps (interior_subset ht)))
  -- The cluster points of `γ` lie in `K`, and `g` takes there a value bounding it along `γ`.
  have hclK (z : M) (hz : MapClusterPt z atTop γ) : z ∈ K :=
    hK.isClosed.mem_of_mapClusterPt hz (by
      filter_upwards [eventually_ge_atTop 0] with t ht using hmaps ht)
  have hcl (z : M) (hz : MapClusterPt z atTop γ) : MapClusterPt (g z) atTop (g ∘ γ) :=
    hz.continuousAt_comp (hg z (hKsub (hclK z hz))).continuousAt
  have hle (z : M) (hz : MapClusterPt z atTop γ) (t : ℝ) (ht : 0 ≤ t) : g (γ t) ≤ g z :=
    isClosed_Ici.mem_of_mapClusterPt (hcl z hz) (by
      filter_upwards [eventually_ge_atTop t] with s hs using hmono ht (ht.trans hs) hs)
  have hgz (z z' : M) (hz : MapClusterPt z atTop γ) (hz' : MapClusterPt z' atTop γ) :
      g z ≤ g z' :=
    isClosed_Iic.mem_of_mapClusterPt (hcl z hz) (by
      filter_upwards [eventually_ge_atTop 0] with s hs using hle z' hz' s hs)
  -- Along the maximal curve through a cluster point `g` is constant near time `0`, since the
  -- points of that curve are cluster points too; so `dg(v)` vanishes there, and `v` with it.
  have hsub : {z | MapClusterPt z atTop γ} ⊆ K ∩ {y | v y = 0} := by
    intro z hz
    have hz0 : (0 : ℝ) ∈ maximalIntegralCurveInterval v z :=
      zero_mem_maximalIntegralCurveInterval hv.contMDiffAt
    have hJ := isOpen_maximalIntegralCurveInterval.mem_nhds hz0
    have hconst : g ∘ maximalIntegralCurve v z =ᶠ[𝓝 0] fun _ ↦ g z := by
      filter_upwards [hJ] with s hs
      have hs' := TauCeti.mapClusterPt_atTop_maximalIntegralCurve hv hI hz hs
      exact le_antisymm (hgz _ _ hs' hz) (hgz _ _ hz hs')
    have hzU := hKsub (hclK z hz)
    have h0 := ((isMIntegralCurveOn_maximalIntegralCurve hv).isMIntegralCurveAt
      hJ).mfderiv_apply_eq_zero_of_eventuallyEq_const
      (by rw [maximalIntegralCurve_zero]; exact hg z hzU) hconst
    rw [maximalIntegralCurve_zero] at h0
    exact ⟨hclK z hz, by_contra fun h ↦ (hgv z hzU h).ne' h0⟩
  obtain ⟨q, hq, hlim⟩ := TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset hK
    hγ.continuousOn hmaps hp.finite hsub
  exact ⟨γ, maximalIntegralCurve_zero, hγ, hmaps, q, hq, hlim⟩

/-- **Forward integral curves in a compact superlevel set converge to its only zero.** Let `v`
be a vector field on a boundaryless manifold which is `C¹` at the points of an open set `U`, and
`g` a function differentiable on `U`, with `dg(v) > 0` at the points of `U` where `v` does not
vanish. Let `K = U ∩ {c ≤ g}` be compact, and suppose that `v` has no zero in `K` other than `p`.
Then through every point `x` of `K` there is an integral curve of `v` on `[0, ∞)` which stays in
`K` and tends to `p`. -/
theorem exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOf_le
    (hv : ∀ y ∈ U, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) y) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K = U ∩ {y | c ≤ g y}) (hg : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) g y)
    (hgv : ∀ y ∈ U, v y ≠ 0 → 0 < mvfderiv I g y (v y)) {p : M}
    (hp : ∀ y ∈ K, v y = 0 → y = p) (hx : x ∈ K) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ici 0) ∧ MapsTo γ (Ici 0) K ∧
      Tendsto γ atTop (𝓝 p) := by
  -- Work on the open submanifold `U`, where `v` is `C¹` everywhere, and carry the curve back to
  -- `M` by the inclusion, whose differential is the identity.
  obtain ⟨V, rfl⟩ : ∃ V : Opens M, (V : Set M) = U := ⟨⟨U, hU⟩, rfl⟩
  have hKsub : K ⊆ V := hKU ▸ inter_subset_left
  have hvV : CMDiff 1 (fun y : V ↦ (⟨y, v y⟩ : TangentBundle I V)) := fun y ↦
    TauCeti.Manifold.contMDiffAt_tangentBundle_opens_iff.2 ((hv y y.property).comp y
      (contMDiff_subtypeVal (n := 1)).contMDiffAt)
  have hKV : IsCompact (Subtype.val ⁻¹' K : Set V) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKsub)
  have hgV (y : V) : MDifferentiableAt I 𝓘(ℝ) (g ∘ Subtype.val) y :=
    TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.2 (hg y y.property)
  have hdV (y : V) : mvfderiv I (g ∘ Subtype.val) y (v y) = mvfderiv I g y (v y) := by
    simp only [mvfderiv, ContinuousLinearMap.comp_apply]
    exact congrArg (NormedSpace.fromTangentSpace (g y))
      (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (v y))
  obtain ⟨γ, hγ0, hγ, hmaps, q, hq, hlim⟩ := exists_isMIntegralCurveOn_Ici_tendsto_of_contMDiff
    (M := V) (U := univ) (g := g ∘ Subtype.val) (c := c) (x := ⟨x, hKsub hx⟩) hvV isOpen_univ
    hKV (by ext y; simp [hKU]) (fun y _ ↦ hgV y) (fun y _ hy ↦ (hdV y).symm ▸ hgv y y.property hy)
    (fun y hy z hz ↦ Subtype.ext ((hp _ hy.1 hy.2).trans (hp _ hz.1 hz.2).symm)) hx
  refine ⟨Subtype.val ∘ γ, by simp [hγ0], hγ.map_of_mfderiv_eq
    (fun t _ ↦ (contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero)
    (fun t _ ↦ TauCeti.Manifold.mfderiv_subtype_val_apply _ _), hmaps, ?_⟩
  rw [← hp _ hq.1 hq.2]
  exact (continuous_subtypeVal.tendsto _).comp hlim

end SymplecticGeometry

end
