/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.IntegralCurve.Maximal
import TauCeti.Geometry.Manifold.IntegralCurve.Flow
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import TauCeti.Topology.OmegaLimit
import SymplecticGeometry.Topology.Order.OrderClosed
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Monotone
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback

/-!
# Forward integral curves in a compact superlevel set

Let `v` be a `C¹` vector field on a boundaryless manifold `M`, and `g : M → ℝ` a function which is
differentiable with `dg(v) ≥ 0` on an open set `U`. Then the relative superlevel set
`K = U ∩ {c ≤ g}`, when it is closed, is forward invariant: the maximal integral curve of `v`
through a point of `K` stays in `K` at every positive time of its interval of existence
(`SymplecticGeometry.mapsTo_maximalIntegralCurve_of_eq_inter_setOfPred_le`). The set `K` need not be
a level set of a regular value, and `v` may vanish on its boundary; what keeps the curves in `K`
is that `g` cannot decrease along them while they are in `U`. This is a continuous induction on
an interval of times, which needs neither the regularity of `v` nor maximal curves: any integral
curve of `v` on `[a, b]` that starts in `K` stays in `K`
(`IsMIntegralCurveOn.mapsTo_Icc_of_eq_inter_setOfPred_le`).

If moreover `K` is compact, `dg(v) > 0` at the points of `U` where `v` does not vanish, and `v`
vanishes nowhere in `K` except possibly at `p`, then through every point of `K` there is an
integral curve defined for all positive time which stays in `K` and converges to `p`
(`SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOfPred_le`). There `v`
need only be `C¹` at the points of `U`: the proof runs on the open submanifold `U`, with the
restriction `VectorField.mpullback I I Subtype.val v` of `v`, where the curve is the maximal
integral curve, and carries it back to `M` by
`VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff`. On `U`, the cluster points as
`t → ∞` lie in `K`, and the maximal curves through them stay among the cluster points (Tau Ceti's
`TauCeti.mapClusterPt_atTop_maximalIntegralCurve`). Since `g` increases along the curve, it
takes at each cluster point the supremum of its values along the curve
(`MapClusterPt.isLUB_image_Ici_of_monotoneOn`), hence one value at all of them, so it is constant
along the curves through them, `dg(v)` vanishes there, and they are zeros of `v`, hence equal to
`p`. Tau Ceti's `TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset` turns this into
convergence.

This argument follows the proof of Tau Ceti's
`TauCeti.mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient`
(`TauCeti/Geometry/Manifold/Morse/GradientFlow.lean`), for a negative gradient, adapted here to a
field along which `g` increases, with `g` only differentiable on `U`.

## Main results

* `IsMIntegralCurveOn.mapsTo_Icc_of_eq_inter_setOfPred_le`: an integral curve on `[a, b]` that
  starts in a closed relative superlevel set stays in it.
* `SymplecticGeometry.mapsTo_maximalIntegralCurve_of_eq_inter_setOfPred_le`: forward invariance of a
  closed relative superlevel set.
* `SymplecticGeometry.exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOfPred_le`: in a compact
  relative superlevel set in which `v` vanishes at most at `p`, the forward integral curves
  exist for all positive time, stay in the set and converge to `p`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 9, on gradient-like vector fields and Lyapunov functions.
-/

public section

open Filter Set TopologicalSpace
open scoped Manifold Topology

namespace IsMIntegralCurveOn

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {g : M → ℝ} {U K : Set M} {c : ℝ} {γ : ℝ → M} {a b : ℝ}

/-- **An integral curve on `[a, b]` stays in a closed relative superlevel set.** Let `g` be
differentiable with `dg(v) ≥ 0` on an open set `U`, and let `K = U ∩ {c ≤ g}` be closed. If `γ`
is an integral curve of `v` on `[a, b]` with `γ a ∈ K`, then `γ` maps `[a, b]` into `K`. -/
theorem mapsTo_Icc_of_eq_inter_setOfPred_le (hγ : IsMIntegralCurveOn γ v (Icc a b)) (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K = U ∩ {y | c ≤ g y}) (hg : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) g y)
    (hgv : ∀ y ∈ U, 0 ≤ mvfderiv I g y (v y)) (ha : γ a ∈ K) : MapsTo γ (Icc a b) K := by
  -- Continuous induction on `[a, b]`: from a time in `K`, the curve stays in `U` for a while,
  -- and `g` does not decrease along it there.
  refine fun s hs ↦ IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := γ ⁻¹' K) ?_ ha ?_ hs
  · rw [inter_comm]
    exact hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hK
  rintro t ⟨htK, hta, htb⟩
  have hKt : γ t ∈ U ∩ {y | c ≤ g y} := hKU ▸ htK
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1
    (hγ.continuousOn t ⟨hta, htb.le⟩ (hU.mem_nhds hKt.1))
  filter_upwards [Ioo_mem_nhdsGT (show t < min (t + ε) b by simp [hε, htb])] with u hu
  have hu' : u < t + ε ∧ u < b := lt_min_iff.1 hu.2
  have hsub : Icc t u ⊆ Icc a b := Icc_subset_Icc hta hu'.2.le
  have hmem (r : ℝ) (hr : r ∈ Icc t u) : γ r ∈ U := by
    refine hball ⟨?_, hsub hr⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2, hu'.1]
  have hmono := (hγ.mono hsub).monotoneOn_comp (convex_Icc t u) (fun r hr ↦ hg _ (hmem r hr))
    (fun r hr ↦ hgv _ (hmem r (interior_subset hr))) ⟨le_rfl, hu.1.le⟩ ⟨hu.1.le, le_rfl⟩ hu.1.le
  rw [mem_preimage, hKU]
  exact ⟨hmem u ⟨hu.1.le, le_rfl⟩, hKt.2.trans hmono⟩

end IsMIntegralCurveOn

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g : M → ℝ} {U K : Set M} {c : ℝ} {x : M}

/-- **A closed relative superlevel set is forward invariant.** Let `v` be a `C¹` vector field on
a boundaryless manifold and `g` a function differentiable with `dg(v) ≥ 0` on an open set `U`.
If `K = U ∩ {c ≤ g}` is closed, the maximal integral curve of `v` through a point of `K` lies in
`K` at every nonnegative time of its interval of existence. -/
theorem mapsTo_maximalIntegralCurve_of_eq_inter_setOfPred_le
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hU : IsOpen U) (hK : IsClosed K)
    (hKU : K = U ∩ {y | c ≤ g y}) (hg : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) g y)
    (hgv : ∀ y ∈ U, 0 ≤ mvfderiv I g y (v y)) (hx : x ∈ K) :
    MapsTo (maximalIntegralCurve v x) (maximalIntegralCurveInterval v x ∩ Ici 0) K := by
  rintro b ⟨hb, hb0⟩
  have h0 : (0 : ℝ) ∈ maximalIntegralCurveInterval v x :=
    zero_mem_maximalIntegralCurveInterval hv.contMDiffAt
  have hIcc : Icc 0 b ⊆ maximalIntegralCurveInterval v x :=
    ordConnected_maximalIntegralCurveInterval.out h0 hb
  exact ((isMIntegralCurveOn_maximalIntegralCurve hv).mono hIcc).mapsTo_Icc_of_eq_inter_setOfPred_le
    hU hK hKU hg hgv (by rwa [maximalIntegralCurve_zero]) ⟨hb0, le_rfl⟩

/-- The case of `exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOfPred_le` where `v` is `C¹`
on all of `M`, with the conclusion that the curve tends to a zero of `v` in `K`. -/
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
      (mapsTo_maximalIntegralCurve_of_eq_inter_setOfPred_le hv hU hK.isClosed hKU hg hgv' hx)
  have hmaps : MapsTo γ (Ici 0) K := fun t ht ↦
    mapsTo_maximalIntegralCurve_of_eq_inter_setOfPred_le hv hU hK.isClosed hKU hg hgv' hx
      ⟨hI ht, ht⟩
  have hγ : IsMIntegralCurveOn γ v (Ici 0) := (isMIntegralCurveOn_maximalIntegralCurve hv).mono hI
  have hKsub : K ⊆ U := hKU ▸ inter_subset_left
  have hmono : MonotoneOn (g ∘ γ) (Ici 0) := hγ.monotoneOn_comp (convex_Ici 0)
    (fun t ht ↦ hg _ (hKsub (hmaps ht))) fun t ht ↦ hgv' _ (hKsub (hmaps (interior_subset ht)))
  -- The cluster points of `γ` lie in `K`, and `g` takes there the supremum of its values
  -- along `γ`.
  have hclK (z : M) (hz : MapClusterPt z atTop γ) : z ∈ K :=
    hK.isClosed.mem_of_mapClusterPt hz (by
      filter_upwards [eventually_ge_atTop 0] with t ht using hmaps ht)
  have hlub (z : M) (hz : MapClusterPt z atTop γ) : IsLUB ((fun t ↦ g (γ t)) '' Ici 0) (g z) :=
    (hz.continuousAt_comp (hg z (hKsub (hclK z hz))).continuousAt).isLUB_image_Ici_of_monotoneOn
      hmono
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
      exact (hlub _ hs').unique (hlub _ hz)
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
theorem exists_isMIntegralCurveOn_Ici_tendsto_of_eq_inter_setOfPred_le
    (hv : ∀ y ∈ U, CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) y) (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K = U ∩ {y | c ≤ g y}) (hg : ∀ y ∈ U, MDifferentiableAt I 𝓘(ℝ) g y)
    (hgv : ∀ y ∈ U, v y ≠ 0 → 0 < mvfderiv I g y (v y)) {p : M}
    (hp : ∀ y ∈ K, v y = 0 → y = p) (hx : x ∈ K) :
    ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ v (Ici 0) ∧ MapsTo γ (Ici 0) K ∧
      Tendsto γ atTop (𝓝 p) := by
  -- Work on the open submanifold `U`, where the restriction of `v` is `C¹` everywhere, and carry
  -- the curve back to `M` by the inclusion.
  obtain ⟨V, rfl⟩ : ∃ V : Opens M, (V : Set M) = U := ⟨⟨U, hU⟩, rfl⟩
  set w := VectorField.mpullback I I (Subtype.val : V → M) v
  have hKsub : K ⊆ V := hKU ▸ inter_subset_left
  have hvV : CMDiff 1 (fun y : V ↦ (⟨y, w y⟩ : TangentBundle I V)) :=
    VectorField.contMDiff_mpullback_subtypeVal fun y hy ↦ (hv y hy).contMDiffWithinAt
  have hw (y : V) : w y = v y := VectorField.mpullback_subtypeVal_apply v y
  have hKV : IsCompact (Subtype.val ⁻¹' K : Set V) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by simpa using hKsub)
  have hgV (y : V) : MDifferentiableAt I 𝓘(ℝ) (g ∘ Subtype.val) y :=
    TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff.2 (hg y y.property)
  have hdV (y : V) : mvfderiv I (g ∘ Subtype.val) y (w y) = mvfderiv I g y (v y) := by
    rw [hw]; exact DFunLike.congr_fun (TauCeti.Manifold.mvfderiv_comp_subtype_val g y) (v y)
  obtain ⟨γ, hγ0, hγ, hmaps, q, hq, hlim⟩ := exists_isMIntegralCurveOn_Ici_tendsto_of_contMDiff
    (M := V) (U := univ) (g := g ∘ Subtype.val) (c := c) (x := ⟨x, hKsub hx⟩) hvV isOpen_univ
    hKV (by ext y; simp [hKU])
    (fun y _ ↦ hgV y) (fun y _ hy ↦ (hdV y).symm ▸ hgv y y.property (hw y ▸ hy))
    (fun y hy z hz ↦ Subtype.ext ((hp _ hy.1 ((hw y).symm.trans hy.2)).trans
      (hp _ hz.1 ((hw z).symm.trans hz.2)).symm)) hx
  refine ⟨Subtype.val ∘ γ, by simp [hγ0],
    VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff.1 hγ, hmaps, ?_⟩
  rw [← hp _ hq.1 ((hw q).symm.trans hq.2)]
  exact (continuous_subtypeVal.tendsto _).comp hlim

end SymplecticGeometry

end
