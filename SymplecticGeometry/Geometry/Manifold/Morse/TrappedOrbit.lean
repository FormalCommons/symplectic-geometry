/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import SymplecticGeometry.Dynamics.Flow.OmegaLimit
import SymplecticGeometry.Geometry.Manifold.Flow.Stable
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Monotone
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Dynamics.Flow.OmegaLimit
import TauCeti.Topology.OmegaLimit

/-!
# Forward orbits trapped in a compact set where a field is gradient-like

Let `Φ` be a flow on a Hausdorff manifold whose orbits are integral curves of a vector field `Y`,
and `K` a compact set at each point of which `Y` is gradient-like for a function `g`
(`SymplecticGeometry.IsGradientLikeAt`), with finitely many critical points of `g` in `K`. Nothing
is assumed of `Y` off `K`: it may be a cut-off of a field that is gradient-like only near `K`, so
that its flow is complete.

* `SymplecticGeometry.mem_criticalPoints_of_mapClusterPt_atTop_of_eventually_mem`: for `K` only
  closed, the cluster points at `+∞` of a forward orbit that eventually stays in `K` are critical
  points of `g` in `K`.
* `SymplecticGeometry.exists_mem_stableSet_of_forall_flow_apply_mem`: a point whose forward orbit
  stays in `K` lies in the stable set of a critical point of `g` in `K`.
* `SymplecticGeometry.IsGradientLike.exists_mem_stableSet_of_isCompact`: the case of a field
  gradient-like for `f` everywhere and `K = f ⁻¹' Icc a b`, for a point `x` with `a ≤ f x` whose
  forward orbit stays in `{f ≤ b}`.
* `SymplecticGeometry.mapsTo_flow_neg_of_eq_inter_setOf_le`: if `K = U ∩ {g ≤ c}` with `U` open
  and `g` differentiable on `U`, then `Φ (-t)` maps `K` into itself for every `t ≥ 0`.
* `SymplecticGeometry.mem_of_forall_flow_apply_mem`: let `Ψ` be the flow of a `C¹` field `X`,
  and `O` an open set such that `Y = X` near each point of `O ∩ K`, and which contains each
  critical point `q` of `g` in `K` with its stable set for `Ψ`. Then every point whose forward
  `Φ`-orbit stays in `K` lies in `O`.
* `SymplecticGeometry.exists_forall_ge_mapsTo_flow_neg`: if moreover the backward flow maps `K`
  into itself, then for every `T` large enough it maps `K` into `O` at time `-T`.
* `SymplecticGeometry.val_mem_of_forall_flow_apply_mem` and
  `SymplecticGeometry.exists_forall_ge_mapsTo_flow_neg_preimage_val`: the same two results when
  `Φ`, `Y`, `g` and `K` live on an open subset `W` of the manifold of `Ψ` and `X`, which need not
  be invariant under `Ψ`, and `Y = X` near each point of `K` over `O`.

`SymplecticGeometry.mem_of_forall_flow_apply_mem` and
`SymplecticGeometry.exists_forall_ge_mapsTo_flow_neg`, or their counterparts on an open subset,
are the step `Ω_T ⊆ O` of the conjugation of two Weinstein structures by their
Liouville flows, with `Ψ` the flow of the Weinstein structure and `Φ` the flow of a cut-off of the
other Liouville field. The fields need to agree only near `O ∩ K`, not on all of `O`: the stable
sets in `O` reach outside the region where the cut-off is trivial.

For the first, the function `g` is monotone along the forward orbit, so it is constant
along the orbits of its cluster points at `+∞` (`Flow.apply_flow_eq_of_mapClusterPt_of_monotoneOn`,
`Dynamics/Flow/OmegaLimit.lean`), which makes them critical points
(`SymplecticGeometry.IsGradientLikeAt.mem_criticalPoints_of_eventuallyEq_const`). Finitely many
cluster points then force convergence, which is the second result, by Tau Ceti's
`TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset`. The third is the second with
`K = f ⁻¹' Icc a b`, which the forward orbit does not leave
(`SymplecticGeometry.IsGradientLike.mapsTo_flow_Ici_preimage_Icc`). The backward invariance of
`U ∩ {g ≤ c}` is a continuous induction along the backward orbit, as in the proof of
`SymplecticGeometry.mapsTo_maximalIntegralCurve_of_eq_inter_setOf_le`
(`IntegralCurve/Superlevel.lean`): `Y` is gradient-like on an open set around `K`
(`SymplecticGeometry.isOpen_setOf_isGradientLikeAt`), where `g` cannot increase along the
backward orbit. The field need not be `C¹`, nor the level regular. The fifth result follows from
`Flow.mem_stableSet_of_eventuallyEq` (`Flow/Stable.lean`), and the sixth from Tau Ceti's
`Flow.eventually_mapsTo_of_isCompact_of_isOpen` for the reversed flow: the decreasing compact sets
`Φ (-T) '' K` close down on the points of `K` whose whole orbit stays in `K`.

On an open subset `W`, the `Φ`-orbit is carried to the manifold by the inclusion, as an integral
curve of the extension by zero `TauCeti.extendSectionByZero` of `Y`
(`VectorField.isMIntegralCurve_subtypeVal_comp_extendSectionByZero_iff`). This extension agrees
with `X` near each point of `K` over `O`, since `W` is open
(`VectorField.extendSectionByZero_eventuallyEq_of_eventuallyEq`), so
`IsMIntegralCurve.apply_zero_mem_stableSet_of_eventuallyEq` (`Flow/Stable.lean`) applies to it.
The backward statement then follows from `Flow.exists_forall_ge_mapsTo_neg`
(`Dynamics/Flow/OmegaLimit.lean`).

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Proposition 2.1.6.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Filter Set TauCeti TauCeti.Manifold TopologicalSpace Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {Φ : Flow ℝ M} {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {g : M → ℝ} {K : Set M}

omit [T2Space M] in
/-- **Cluster points of trapped forward orbits are critical.** Let `Φ` be a flow whose orbits are
integral curves of `Y`, and `K` a closed set on which `g` is differentiable and `Y` is
gradient-like for `g` near each point. If the forward orbit of `x` eventually stays in `K`, then
each of its cluster points at `+∞` is a critical point of `g` in `K`. -/
theorem mem_criticalPoints_of_mapClusterPt_atTop_of_eventually_mem
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hK : IsClosed K)
    (hg : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x) (hY : ∀ x ∈ K, IsGradientLikeAt g Y x)
    {x z : M} (hev : ∀ᶠ t in atTop, Φ t x ∈ K) (hz : MapClusterPt z atTop fun t ↦ Φ t x) :
    z ∈ criticalPoints 𝓘(ℝ, E) g ∩ K := by
  obtain ⟨a, hx⟩ := eventually_atTop.1 hev
  have hmono : MonotoneOn (g ∘ fun t ↦ Φ t x) (Ici a) :=
    ((hΦ x).isMIntegralCurveOn _).monotoneOn_comp (convex_Ici a) (fun t ht ↦ hg _ (hx t ht))
      fun t ht ↦ (hY _ (hx t (interior_subset ht))).mvfderiv_apply_nonneg
  have hzK {w : M} (hw : MapClusterPt w atTop fun t ↦ Φ t x) : w ∈ K :=
    hK.mem_of_mapClusterPt hw hev
  have hz0 : Φ 0 z ∈ K := by rw [Flow.map_zero_apply]; exact hzK hz
  -- `g` is constant along the orbit of `z`, so `z` is a critical point.
  have hc := (hY _ hz0).mem_criticalPoints_of_eventuallyEq_const ((hΦ z).isMIntegralCurveAt 0)
    (hg _ hz0) (.of_forall fun s ↦ Flow.apply_flow_eq_of_mapClusterPt_of_monotoneOn hmono
      (fun w hw ↦ (hg w (hzK hw)).continuousAt) hz s)
  rw [Flow.map_zero_apply] at hc
  exact ⟨hc, hzK hz⟩

/-- **Trapped forward orbits tend to critical points.** Let `Φ` be a flow whose orbits are
integral curves of `Y`, and `K` a compact set on which `g` is differentiable and `Y` is
gradient-like for `g` near each point, with finitely many critical points of `g` in `K`. If the
forward orbit of `x` stays in `K`, then `x` lies in the stable set of a critical point of `g` in
`K`. -/
theorem exists_mem_stableSet_of_forall_flow_apply_mem
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hK : IsCompact K)
    (hg : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x) (hY : ∀ x ∈ K, IsGradientLikeAt g Y x)
    (hfin : (criticalPoints 𝓘(ℝ, E) g ∩ K).Finite) {x : M} (hx : ∀ t, 0 ≤ t → Φ t x ∈ K) :
    ∃ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ K, x ∈ Φ.stableSet q := by
  obtain ⟨q, hq, hlim⟩ := TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset hK
    (Φ.continuous_eval_const x).continuousOn (fun t ht ↦ hx t ht) hfin fun _ hz ↦
      mem_criticalPoints_of_mapClusterPt_atTop_of_eventually_mem hΦ hK.isClosed hg hY
        (eventually_atTop.2 ⟨0, hx⟩) hz
  exact ⟨q, hq, Flow.mem_stableSet.2 hlim⟩

/-- **Forward orbits in a compact region tend to a critical point.** Let `Φ` be a flow of a
gradient-like field `Y` for a differentiable `f` on a Hausdorff manifold, and `a, b` reals such
that `f ⁻¹' Icc a b` is compact and contains finitely many critical points of `f`. If `a ≤ f x`
and `f (Φ t x) ≤ b` for all `t ≥ 0`, then `x` lies in the stable set of one of these critical
points. -/
theorem IsGradientLike.exists_mem_stableSet_of_isCompact {f : M → ℝ} (hY : IsGradientLike f Y)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
    {a b : ℝ} (hK : IsCompact (f ⁻¹' Icc a b))
    (hfin : (criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b).Finite) {x : M} (hx : a ≤ f x)
    (hb : ∀ t, 0 ≤ t → f (Φ t x) ≤ b) :
    ∃ p ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b, x ∈ Φ.stableSet p :=
  exists_mem_stableSet_of_forall_flow_apply_mem hΦ hK (fun y _ ↦ hf y)
    (fun y _ ↦ hY.isGradientLikeAt y) hfin fun _ ht ↦
      hY.mapsTo_flow_Ici_preimage_Icc (hΦ x) (fun _ ↦ hf _) hx hb ht

variable {U : Set M} {c : ℝ}

omit [T2Space M] in
/-- **A closed relative sublevel set is backward invariant.** Let `Φ` be a flow whose orbits are
integral curves of `Y`, and `K = U ∩ {g ≤ c}` a closed set, with `U` open, such that `g` is
differentiable on `U` and `Y` is gradient-like for `g` near each point of `K`. Then `Φ (-t)` maps
`K` into itself for every `t ≥ 0`. -/
theorem mapsTo_flow_neg_of_eq_inter_setOf_le (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y)
    (hU : IsOpen U) (hK : IsClosed K) (hKU : K = U ∩ {y | g y ≤ c})
    (hg : ∀ y ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g y) (hY : ∀ x ∈ K, IsGradientLikeAt g Y x)
    {t : ℝ} (ht : 0 ≤ t) : MapsTo (Φ (-t)) K K := by
  -- On the open set `W ⊇ K`, `g` is differentiable and does not decrease along `Y`.
  set W := U ∩ {y | IsGradientLikeAt g Y y}
  have hW : IsOpen W := hU.inter isOpen_setOf_isGradientLikeAt
  have hKW : K ⊆ W := fun y hy ↦ ⟨(hKU ▸ hy).1, hY y hy⟩
  intro x hx
  -- Continuous induction on `[0, t]` along the backward orbit `s ↦ Φ (-s) x`.
  have hcont : Continuous fun s : ℝ ↦ Φ (-s) x := (Φ.continuous_eval_const x).comp continuous_neg
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := (fun s ↦ Φ (-s) x) ⁻¹' K)
    ((hK.preimage hcont).inter isClosed_Icc) (by simpa using hx) ?_ ⟨ht, le_rfl⟩
  rintro s ⟨hsK, -⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
    (hcont.continuousAt.preimage_mem_nhds (hW.mem_nhds (hKW hsK)))
  filter_upwards [Ioo_mem_nhdsGT (show s < s + ε by linarith)] with u hu
  -- On `[-u, -s]` the forward orbit stays in `W`, so `g` does not decrease along it there.
  have hmem (r : ℝ) (hr : r ∈ Icc (-u) (-s)) : Φ r x ∈ W := by
    have : -r ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hr.1, hr.2, hu.2]
    simpa using hball this
  have hmono := ((hΦ x).isMIntegralCurveOn _).monotoneOn_comp (convex_Icc (-u) (-s))
    (fun r hr ↦ hg _ (hmem r hr).1)
    (fun r hr ↦ (hmem r (interior_subset hr)).2.mvfderiv_apply_nonneg)
    ⟨le_rfl, by linarith [hu.1]⟩ ⟨by linarith [hu.1], le_rfl⟩ (by linarith [hu.1])
  have hsK' : Φ (-s) x ∈ U ∩ {y | g y ≤ c} := hKU ▸ hsK
  rw [mem_preimage, hKU]
  exact ⟨(hmem (-u) ⟨le_rfl, by linarith [hu.1]⟩).1, hmono.trans hsK'.2⟩

variable {Ψ : Flow ℝ M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {O : Set M}

/-- **Trapped forward orbits start in a set holding the stable sets.** Let `Φ` and `Ψ` be flows
whose orbits are integral curves of `Y` and of a `C¹` field `X`. Let `K` be a compact set on which
`g` is differentiable and `Y` is gradient-like for `g` near each point, with finitely many
critical points of `g` in `K`, and `O` an open set, such that `Y = X` near each point of
`O ∩ K`, containing each critical point `q` of `g` in `K` and its stable set for `Ψ`. Then every
point whose forward `Φ`-orbit stays in `K` lies in `O`. -/
theorem mem_of_forall_flow_apply_mem
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hΨ : ∀ x, IsMIntegralCurve (fun t ↦ Ψ t x) X)
    (hK : IsCompact K) (hg : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x)
    (hY : ∀ x ∈ K, IsGradientLikeAt g Y x) (hfin : (criticalPoints 𝓘(ℝ, E) g ∩ K).Finite)
    (hO : IsOpen O) (hYX : ∀ x ∈ O ∩ K, Y =ᶠ[𝓝 x] X)
    (hcritO : criticalPoints 𝓘(ℝ, E) g ∩ K ⊆ O)
    (hstable : ∀ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ K, Ψ.stableSet q ⊆ O) {x : M}
    (hx : ∀ t, 0 ≤ t → Φ t x ∈ K) : x ∈ O := by
  obtain ⟨q, hq, hxq⟩ := exists_mem_stableSet_of_forall_flow_apply_mem hΦ hK hg hY hfin hx
  exact hstable q hq (Flow.mem_stableSet_of_eventuallyEq hX (hΦ x) hΨ hO hYX (hcritO hq)
    (hstable q hq) hxq hx)

/-- **The backward flow eventually pushes `K` into `O`.** In the setting of
`SymplecticGeometry.mem_of_forall_flow_apply_mem`, if moreover `Φ (-t)` maps `K` into itself for
every `t ≥ 0`, then there is a `T₀` such that `Φ (-T)` maps `K` into `O` for every `T ≥ T₀`. -/
theorem exists_forall_ge_mapsTo_flow_neg
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hΨ : ∀ x, IsMIntegralCurve (fun t ↦ Ψ t x) X)
    (hK : IsCompact K) (hg : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x)
    (hY : ∀ x ∈ K, IsGradientLikeAt g Y x) (hfin : (criticalPoints 𝓘(ℝ, E) g ∩ K).Finite)
    (hO : IsOpen O) (hYX : ∀ x ∈ O ∩ K, Y =ᶠ[𝓝 x] X)
    (hcritO : criticalPoints 𝓘(ℝ, E) g ∩ K ⊆ O)
    (hstable : ∀ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ K, Ψ.stableSet q ⊆ O)
    (hmaps : ∀ t, 0 ≤ t → MapsTo (Φ (-t)) K K) :
    ∃ T₀, ∀ T, T₀ ≤ T → MapsTo (Φ (-T)) K O := by
  have h := Flow.eventually_mapsTo_of_isCompact_of_isOpen (ϕ := Φ.reverse) (f := atTop)
    (fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id) hK
    ((eventually_ge_atTop 0).mono fun t ht y hy ↦ by
      simpa only [Flow.reverse_apply] using hmaps t ht hy)
    hO fun x hx ↦ mem_of_forall_flow_apply_mem hX hΦ hΨ hK hg hY hfin hO hYX hcritO hstable
      fun t _ ↦ by simpa only [Flow.reverse_apply, neg_neg] using hx (-t)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 h
  exact ⟨T₀, fun T hT y hy ↦ by simpa only [Flow.reverse_apply] using hT₀ T hT hy⟩

/-- **Trapped forward orbits on an open subset start in a set holding the stable sets.** Let `W`
be an open subset of `M`, `Φ` a flow on `W` whose orbits are integral curves of a field `Y` on
`W`, and `Ψ` a flow on `M` whose orbits are integral curves of a `C¹` field `X`. Let `K ⊆ W` be a
compact set on which `g` is differentiable and `Y` is gradient-like for `g` near each point, with
finitely many critical points of `g` in `K`, and `O ⊆ M` an open set such that `Y = X` near each
point of `K` over `O`, containing each critical point `q` of `g` in `K` and its stable set for
`Ψ`. Then every point of `W` whose forward `Φ`-orbit stays in `K` lies in `O`. -/
theorem val_mem_of_forall_flow_apply_mem {W : Opens M} {Φ : Flow ℝ W}
    {Y : (x : W) → TangentSpace 𝓘(ℝ, E) x} {g : W → ℝ} {K : Set W}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hΨ : ∀ x, IsMIntegralCurve (fun t ↦ Ψ t x) X)
    (hK : IsCompact K) (hg : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x)
    (hY : ∀ x ∈ K, IsGradientLikeAt g Y x) (hfin : (criticalPoints 𝓘(ℝ, E) g ∩ K).Finite)
    (hO : IsOpen O)
    (hYX : ∀ x ∈ Subtype.val ⁻¹' O ∩ K, Y =ᶠ[𝓝 x] fun y ↦ (X y : TangentSpace 𝓘(ℝ, E) y))
    (hcritO : ∀ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ K, (q : M) ∈ O)
    (hstable : ∀ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ K, Ψ.stableSet q ⊆ O) {x : W}
    (hx : ∀ t, 0 ≤ t → Φ t x ∈ K) : (x : M) ∈ O := by
  obtain ⟨q, hq, hxq⟩ := exists_mem_stableSet_of_forall_flow_apply_mem hΦ hK hg hY hfin hx
  -- Read in `M`, the `Φ`-orbit is an integral curve of `Y` extended by zero off `W`.
  have hγ : IsMIntegralCurve (fun t ↦ (Φ t x : M))
      (TauCeti.extendSectionByZero (V := TangentSpace 𝓘(ℝ, E)) Y) :=
    VectorField.isMIntegralCurve_subtypeVal_comp_extendSectionByZero_iff.2 (hΦ x)
  have hY'X : ∀ p ∈ O ∩ Subtype.val '' K,
      TauCeti.extendSectionByZero (V := TangentSpace 𝓘(ℝ, E)) Y =ᶠ[𝓝 p] X := by
    rintro _ ⟨hp, z, hz, rfl⟩
    exact VectorField.extendSectionByZero_eventuallyEq_of_eventuallyEq (hYX z ⟨hp, hz⟩)
  have hxΨ := hγ.apply_zero_mem_stableSet_of_eventuallyEq hX hΨ hO hY'X (hcritO q hq)
    (hstable q hq) ((continuous_subtypeVal.tendsto q).comp (Flow.mem_stableSet.1 hxq))
    fun t ht ↦ mem_image_of_mem _ (hx t ht)
  rw [Flow.map_zero_apply] at hxΨ
  exact hstable q hq hxΨ

/-- **The backward flow on an open subset eventually pushes `K` into `O`.** In the setting of
`SymplecticGeometry.val_mem_of_forall_flow_apply_mem`, if moreover `Φ (-t)` maps `K` into itself
for every `t ≥ 0`, then there is a `T₀` such that `Φ (-T)` maps `K` into the points of `W` that
lie in `O`, for every `T ≥ T₀`. -/
theorem exists_forall_ge_mapsTo_flow_neg_preimage_val {W : Opens M} {Φ : Flow ℝ W}
    {Y : (x : W) → TangentSpace 𝓘(ℝ, E) x} {g : W → ℝ} {K : Set W}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hΨ : ∀ x, IsMIntegralCurve (fun t ↦ Ψ t x) X)
    (hK : IsCompact K) (hg : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x)
    (hY : ∀ x ∈ K, IsGradientLikeAt g Y x) (hfin : (criticalPoints 𝓘(ℝ, E) g ∩ K).Finite)
    (hO : IsOpen O)
    (hYX : ∀ x ∈ Subtype.val ⁻¹' O ∩ K, Y =ᶠ[𝓝 x] fun y ↦ (X y : TangentSpace 𝓘(ℝ, E) y))
    (hcritO : ∀ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ K, (q : M) ∈ O)
    (hstable : ∀ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ K, Ψ.stableSet q ⊆ O)
    (hmaps : ∀ t, 0 ≤ t → MapsTo (Φ (-t)) K K) :
    ∃ T₀, ∀ T, T₀ ≤ T → MapsTo (Φ (-T)) K (Subtype.val ⁻¹' O) :=
  Flow.exists_forall_ge_mapsTo_neg hK hmaps (hO.preimage continuous_subtypeVal) fun _ ↦
    val_mem_of_forall_flow_apply_mem hX hΦ hΨ hK hg hY hfin hO hYX hcritO hstable

end SymplecticGeometry

end
