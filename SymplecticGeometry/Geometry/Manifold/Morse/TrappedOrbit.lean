/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
import SymplecticGeometry.Geometry.Manifold.Flow.StableSet
import SymplecticGeometry.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Dynamics.Flow.OmegaLimit
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.OmegaLimit

/-!
# Forward orbits trapped in a compact set where a field is gradient-like

Let `Φ` be a flow on a Hausdorff manifold whose orbits are integral curves of a vector field `Y`,
and `K` a compact set at each point of which `Y` is gradient-like for a function `g`
(`SymplecticGeometry.IsGradientLikeAt`), with finitely many critical points of `g` in `K`. Nothing
is assumed of `Y` off `K`: it may be a cut-off of a field that is gradient-like only near `K`, so
that its flow is complete.

* `SymplecticGeometry.exists_mem_stableSet_of_forall_flow_apply_mem`: a point whose forward orbit
  stays in `K` lies in the stable set of a critical point of `g` in `K`.
* `SymplecticGeometry.mem_of_forall_flow_apply_mem`: let `Ψ` be the flow of a `C¹` field `X`,
  and `O` an open set on which `Y = X` and which contains each critical point `q` of `g` in `K`
  with its stable set for `Ψ`. Then every point whose forward `Φ`-orbit stays in `K` lies in `O`.
* `SymplecticGeometry.exists_forall_ge_mapsTo_flow_neg`: if moreover the backward flow maps `K`
  into itself, then for every `T` large enough it maps `K` into `O` at time `-T`.

The last two are the step `Ω_T ⊆ O` of the conjugation of two Weinstein structures by their
Liouville flows, with `Ψ` the flow of the Weinstein structure and `Φ` the flow of a cut-off of the
other Liouville field.

The first result is the local form of
`SymplecticGeometry.IsGradientLike.exists_mem_stableSet_of_isCompact` (`Morse/GradientLike.lean`).
The function `g` is monotone along the forward orbit, so its value at
every cluster point at `+∞` is the supremum of its values along the orbit; the cluster points
form an invariant subset of `K`, so `g` is constant along their orbits, which makes them critical
points. Finitely many cluster points force convergence, by Tau Ceti's
`TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset`. The second result then follows from
`Flow.stableSet_subset_of_eqOn` (`Flow/StableSet.lean`), and the third from Tau Ceti's
`Flow.eventually_mapsTo_of_isCompact_of_isOpen` for the reversed flow: the decreasing compact sets
`Φ (-T) '' K` close down on the points of `K` whose whole orbit stays in `K`.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Proposition 2.1.6.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Filter Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {Φ : Flow ℝ M} {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} {g : M → ℝ} {K : Set M}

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
  have hmono : MonotoneOn (g ∘ fun t ↦ Φ t x) (Ici 0) :=
    ((hΦ x).isMIntegralCurveOn _).monotoneOn_comp (convex_Ici 0) (fun t ht ↦ hg _ (hx t ht))
      fun t ht ↦ (hY _ (hx t (interior_subset ht))).mvfderiv_apply_nonneg
  have hev : ∀ᶠ t in atTop, Φ t x ∈ K := eventually_atTop.2 ⟨0, hx⟩
  have hzK {z : M} (hz : MapClusterPt z atTop fun t ↦ Φ t x) : z ∈ K :=
    hK.isClosed.mem_of_mapClusterPt hz hev
  -- At a cluster point, `g` takes the supremum of its values along the forward orbit.
  have hlub {z : M} (hz : MapClusterPt z atTop fun t ↦ Φ t x) :
      IsLUB ((g ∘ fun t ↦ Φ t x) '' Ici 0) (g z) := by
    have hcl := hz.continuousAt_comp (hg z (hzK hz)).continuousAt
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact isClosed_Ici.mem_of_mapClusterPt hcl
        ((eventually_ge_atTop t).mono fun s hs ↦ hmono ht (ht.trans hs) hs)
    · exact isClosed_Iic.mem_of_mapClusterPt hcl
        ((eventually_ge_atTop 0).mono fun s hs ↦ hb ⟨s, hs, rfl⟩)
  have hcrit : {z | MapClusterPt z atTop fun t ↦ Φ t x} ⊆ criticalPoints 𝓘(ℝ, E) g ∩ K := by
    intro z hz
    have hz0 : Φ 0 z ∈ K := by rw [Flow.map_zero_apply]; exact hzK hz
    -- `g` is constant along the orbit of `z`, so `dg(Y) = 0` at `z`.
    have hc : Φ 0 z ∈ criticalPoints 𝓘(ℝ, E) g := by
      by_contra hzc
      have hpos := (hY _ hz0).mvfderiv_apply_pos hzc
      rw [mvfderiv_apply_eq_mfderiv_apply] at hpos
      exact hpos.ne' <|
        ((hΦ z).isMIntegralCurveAt 0).mfderiv_apply_eq_zero_of_eventuallyEq_const (y := g z)
          (hg _ hz0) (.of_forall fun s ↦ (hlub (Flow.mapClusterPt_atTop_flow hz s)).unique
            (hlub hz))
    rw [Flow.map_zero_apply] at hc
    exact ⟨hc, hzK hz⟩
  obtain ⟨q, hq, hlim⟩ := TauCeti.exists_tendsto_atTop_of_setOf_mapClusterPt_subset hK
    (Φ.continuous_eval_const x).continuousOn (fun t ht ↦ hx t ht) hfin hcrit
  exact ⟨q, hq, Flow.mem_stableSet.2 hlim⟩

variable {Ψ : Flow ℝ M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {O : Set M}

/-- **Trapped forward orbits start in a set holding the stable sets.** Let `Φ` and `Ψ` be flows
whose orbits are integral curves of `Y` and of a `C¹` field `X`. Let `K` be a compact set on which
`g` is differentiable and `Y` is gradient-like for `g` near each point, with finitely many
critical points of `g` in `K`, and `O` an open set on which `Y = X`, containing each critical
point `q` of `g` in `K` and its stable set for `Ψ`. Then every point whose forward `Φ`-orbit stays
in `K` lies in `O`. -/
theorem mem_of_forall_flow_apply_mem
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hΨ : ∀ x, IsMIntegralCurve (fun t ↦ Ψ t x) X)
    (hK : IsCompact K) (hg : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x)
    (hY : ∀ x ∈ K, IsGradientLikeAt g Y x) (hfin : (criticalPoints 𝓘(ℝ, E) g ∩ K).Finite)
    (hO : IsOpen O) (hYX : ∀ x ∈ O, Y x = X x) (hcritO : criticalPoints 𝓘(ℝ, E) g ∩ K ⊆ O)
    (hstable : ∀ q ∈ criticalPoints 𝓘(ℝ, E) g ∩ K, Ψ.stableSet q ⊆ O) {x : M}
    (hx : ∀ t, 0 ≤ t → Φ t x ∈ K) : x ∈ O := by
  obtain ⟨q, hq, hxq⟩ := exists_mem_stableSet_of_forall_flow_apply_mem hΦ hK hg hY hfin hx
  exact hstable q hq
    (Flow.stableSet_subset_of_eqOn hX hΦ hΨ hO hYX (hcritO hq) (hstable q hq) hxq)

/-- **The backward flow eventually pushes `K` into `O`.** In the setting of
`SymplecticGeometry.mem_of_forall_flow_apply_mem`, if moreover `Φ (-t)` maps `K` into itself for
every `t ≥ 0`, then there is a `T₀` such that `Φ (-T)` maps `K` into `O` for every `T ≥ T₀`. -/
theorem exists_forall_ge_mapsTo_flow_neg
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) Y) (hΨ : ∀ x, IsMIntegralCurve (fun t ↦ Ψ t x) X)
    (hK : IsCompact K) (hg : ∀ x ∈ K, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) g x)
    (hY : ∀ x ∈ K, IsGradientLikeAt g Y x) (hfin : (criticalPoints 𝓘(ℝ, E) g ∩ K).Finite)
    (hO : IsOpen O) (hYX : ∀ x ∈ O, Y x = X x) (hcritO : criticalPoints 𝓘(ℝ, E) g ∩ K ⊆ O)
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

end SymplecticGeometry

end
