/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike.Local
public import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Dynamics.Flow.OmegaLimit

/-!
# Limit points of flows of gradient-like vector fields

For a flow `Φ : Flow ℝ M` whose orbits are integral curves of a field `X` gradient-like for `f`.

## Main declarations

All names below are in the namespace `SymplecticGeometry`.

* `IsGradientLikeAt.mem_criticalPoints_of_eventuallyEq_const`: an integral curve along which `f`
  is locally constant passes through a critical point;
  `IsGradientLike.mem_criticalPoints_of_forall_flow_apply_eq`: so does an orbit along which `f`
  is constant.
* `IsGradientLike.mem_criticalPoints_of_mapClusterPt_atBot`: the cluster points of an orbit at
  `-∞` are critical points of `f`.
* `IsGradientLike.exists_flow_apply_le_or_mapClusterPt_atBot`: when `f ⁻¹' Icc a b` is
  compact, the backward orbit of a point of `{f ≤ b}` either reaches `{f ≤ a}` or clusters at
  `-∞`, only at critical points in `f ⁻¹' Icc a b`.
* `IsGradientLike.mapsTo_flow_Ici_preimage_Icc`: a forward orbit from `{a ≤ f}` that stays in
  `{f ≤ b}` stays in `f ⁻¹' Icc a b`. Such an orbit converges to a critical point when
  `f ⁻¹' Icc a b` is compact with finitely many of them
  (`IsGradientLike.exists_mem_stableSet_of_isCompact`, `Morse/TrappedOrbit.lean`).

## Implementation notes

The flow is any `Φ : Flow ℝ M` whose orbits are integral curves of `X`, such as Tau Ceti's
`TauCeti.globalFlow` of a complete field, without any symplectic structure. Since `f` increases
along the orbits, `-f` is a Lyapunov function, so it is constant along the orbit of a cluster
point at `-∞`, by the library's `Flow.apply_flow_eq_of_mapClusterPt_atBot_of_antitone`; then
`df(X) = 0` there, which makes the point critical. This follows the proof of the library's
`TauCeti.mvfderiv_eq_zero_of_mapClusterPt_atBot_globalFlow` (`Morse/Core/Compression.lean`).

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Proposition 2.1.6.
-/

public section

open Bundle Set
open scoped ContDiff Manifold Topology

open TauCeti TauCeti.Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

variable {Φ : Flow ℝ M}

open Filter

/-- An integral curve of a field that is gradient-like for `f` near `γ t₀`, along which `f` is
constant near the time `t₀`, passes at `t₀` through a critical point of `f`. -/
theorem IsGradientLikeAt.mem_criticalPoints_of_eventuallyEq_const {γ : ℝ → M} {t₀ c : ℝ}
    (hX : IsGradientLikeAt f X (γ t₀)) (hγ : IsMIntegralCurveAt γ X t₀)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (γ t₀)) (hfγ : f ∘ γ =ᶠ[𝓝 t₀] fun _ ↦ c) :
    γ t₀ ∈ criticalPoints 𝓘(ℝ, E) f := by
  by_contra h
  exact (hX.mvfderiv_apply_pos h).ne' <|
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply ..).trans
        (NormedSpace.fromTangentSpace_apply _ _)).trans <|
    hγ.mfderiv_apply_eq_zero_of_eventuallyEq_const hf hfγ

namespace IsGradientLike

/-- A point along whose orbit `f` is constant is a critical point of `f`. -/
theorem mem_criticalPoints_of_forall_flow_apply_eq (hX : IsGradientLike f X) {z : M}
    (hz' : IsMIntegralCurve (fun t ↦ Φ t z) X) (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f z)
    (hz : ∀ t, f (Φ t z) = f z) : z ∈ criticalPoints 𝓘(ℝ, E) f := by
  have h := (hX.isGradientLikeAt _).mem_criticalPoints_of_eventuallyEq_const
    (hz'.isMIntegralCurveAt 0) (by simpa only [Flow.map_zero_apply] using hf) (.of_forall hz)
  rwa [Flow.map_zero_apply] at h

/-- **Backward limit points of a gradient-like flow are critical.** If `Φ` is a flow of a
gradient-like field `X` for a differentiable `f`, every cluster point at `-∞` of an orbit of `Φ`
is a critical point of `f`. -/
theorem mem_criticalPoints_of_mapClusterPt_atBot (hX : IsGradientLike f X)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
    {x z : M} (hz : MapClusterPt z atBot fun t ↦ Φ t x) : z ∈ criticalPoints 𝓘(ℝ, E) f :=
  hX.mem_criticalPoints_of_forall_flow_apply_eq (hΦ z) (hf z) fun t ↦ neg_inj.1 <|
    Flow.apply_flow_eq_of_mapClusterPt_atBot_of_antitone (g := -f)
      (fun _ _ h ↦ neg_le_neg (hX.monotone_comp (hΦ x) (fun _ ↦ hf _) h))
      hf.continuous.neg hz t

/-- **Backward orbits in a compact region of a gradient-like flow.** Let `Φ` be a flow of a
gradient-like field `X` for a differentiable `f`, and `a, b` reals with `f ⁻¹' Icc a b` compact.
If `f x ≤ b`, then either `f (Φ t x) ≤ a` for some `t ≤ 0`, or the backward orbit of `x` has a
cluster point at `-∞`, and every such cluster point is a critical point of `f` in
`f ⁻¹' Icc a b`. -/
theorem exists_flow_apply_le_or_mapClusterPt_atBot (hX : IsGradientLike f X)
    (hΦ : ∀ x, IsMIntegralCurve (fun t ↦ Φ t x) X) (hf : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ) f)
    {a b : ℝ} (hK : IsCompact (f ⁻¹' Icc a b)) {x : M} (hx : f x ≤ b) :
    (∃ t ≤ 0, f (Φ t x) ≤ a) ∨
      ((∃ z, MapClusterPt z atBot fun t ↦ Φ t x) ∧ ∀ z, MapClusterPt z atBot (fun t ↦ Φ t x) →
        z ∈ criticalPoints 𝓘(ℝ, E) f ∩ f ⁻¹' Icc a b) := by
  refine or_iff_not_imp_left.2 fun h ↦ ?_
  simp only [not_exists, not_and, not_le] at h
  have hmem : ∀ᶠ t in atBot, Φ t x ∈ f ⁻¹' Icc a b :=
    (eventually_le_atBot 0).mono fun t ht ↦ ⟨(h t ht).le,
      (show f (Φ t x) ≤ f x by
        simpa only [Function.comp_apply, Flow.map_zero_apply] using
          hX.monotone_comp (hΦ x) (fun _ ↦ hf _) ht).trans hx⟩
  obtain ⟨z, -, hz⟩ := hK.exists_mapClusterPt_of_frequently hmem.frequently
  exact ⟨⟨z, hz⟩, fun z hz ↦ ⟨hX.mem_criticalPoints_of_mapClusterPt_atBot hΦ hf hz,
    (isClosed_Icc.preimage hf.continuous).mem_of_mapClusterPt hz hmem⟩⟩

/-- The forward orbit of a point of `{a ≤ f}` that stays in `{f ≤ b}` lies in `f ⁻¹' Icc a b`. -/
theorem mapsTo_flow_Ici_preimage_Icc (hX : IsGradientLike f X) {x : M}
    (hx' : IsMIntegralCurve (fun t ↦ Φ t x) X)
    (hf : ∀ t, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (Φ t x)) {a b : ℝ} (hx : a ≤ f x)
    (hb : ∀ t, 0 ≤ t → f (Φ t x) ≤ b) :
    MapsTo (fun t ↦ Φ t x) (Ici 0) (f ⁻¹' Icc a b) := fun t (ht : 0 ≤ t) ↦ ⟨by
  exact hx.trans (by
    simpa only [Function.comp_apply, Flow.map_zero_apply] using hX.monotone_comp hx' hf ht),
    hb t ht⟩

end IsGradientLike

end SymplecticGeometry

end
