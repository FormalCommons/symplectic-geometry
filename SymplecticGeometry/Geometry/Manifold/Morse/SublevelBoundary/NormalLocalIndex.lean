/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.NormalDegree
public import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import SymplecticGeometry.Analysis.InnerProductSpace.Calculus
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.DiskSphereLocalIndex
import SymplecticGeometry.Geometry.Manifold.Instances.Sphere
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.StableNormal
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TangentSpace
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.Transversality
import TauCeti.Topology.ContinuousOn.PuncturedNhds

/-!
# The local index of the normal map at a zero

Let `p` be a critical point of index `m + 1` and `q` one of index `m`, with Morse charts `φ`, `φ_q`
in which the adapted pseudo-gradient `X` is linear, and let `X` be Morse–Smale. Write
`F = hX.pushedMorseCellMap φ hk ε d : ℝᵐ⁺¹ → M` for the cell of `p` pushed down to the level `d`,
and `ν_q = φ_q.normalizedChartTake _ : M → ℝᵐ` for the normalized coordinates of negative weight at
`q`, so that the normal map `TauCeti.IsAdaptedPseudoGradient.normalMap` is `ν_q ∘ F` on the unit
sphere. Let `w` be a point of the sphere with `F w ∈ W^s(q)`, such that `0` is a time of linear
forward flow of `F w` in `φ_q` (the forward orbit of `F w` stays in the region of the chart where
the flow is linear). Then, with `D = dν_q(F w) ∘ dF(w)`:

* `ν_q ∘ F` has derivative `D` at `w`
  (`TauCeti.IsAdaptedPseudoGradient.hasFDerivAt_normalizedChartTake_comp_pushedMorseCellMap`);
* `D` kills no nonzero vector orthogonal to `w`
  (`eq_zero_of_inner_eq_zero_of_mfderiv_normalizedChartTake_comp_eq_zero`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`),
  so the linear map `v ↦ (⟪w, v⟫, D v)` from `ℝᵐ⁺¹` to `ℝ × ℝᵐ` is bijective
  (`TauCeti.IsAdaptedPseudoGradient.bijective_innerSL_prod_mfderiv_normalizedChartTake_comp`);
* `w` is an isolated zero of the normal map
  (`TauCeti.IsAdaptedPseudoGradient.exists_mem_opens_normalMap_eq_zero_iff`);
* the local index of the normal map at `w`, for the orientations of
  `TauCeti.IsAdaptedPseudoGradient.normalDegree`, is `(-1) ^ (m + 1)` times the sign of the
  determinant of the matrix of `v ↦ (⟪w, v⟫, D v)`
  (`TauCeti.IsAdaptedPseudoGradient.localIndex_normalMap_eq_neg_one_pow_mul_sign_det`).

The bijectivity is the transversality of the pushed-down sphere to `W^s(q)`
(`TauCeti.IsAdaptedPseudoGradient.bijective_comp_mfderiv_pushedMorseCellMap_subtype`) on the
tangent space `wᗮ` of the sphere, with the two conditions it asks of `dν_q(F w)` from
`TauCeti.IsAdaptedPseudoGradient.span_mtangentConeAt_le_ker_mfderiv_normalizedChartTake` and
`TauCeti.IsAdaptedPseudoGradient.map_ker_mvfderiv_mfderiv_normalizedChartTake_eq_top`; the first
component `⟪w, ·⟫` then accounts for the normal direction `w`. The local index is
`TauCeti.localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det` applied to
`ν_q ∘ F`.

The time of linear forward flow is assumed rather than derived: only there is `dν_q(F w)` the
stable normal coordinates of `W^s(q)` at `F w`
(`TauCeti.IsAdaptedPseudoGradient.mfderiv_normalizedChartTake`), and only there is `ν_q` known
to vanish at `F w`
(`TauCeti.IsAdaptedPseudoGradient.negativeCoord_toChart_flow_eq_zero_of_mem_stableSet`).

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §7.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.2 (local degrees).
-/

public section

noncomputable section

open Function Metric Set Module TopologicalSpace Topology
open SymplecticGeometry
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) {p q : M} (φ : MorseChart E f p)
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  (φq : MorseChart E f q)
  (hφq : ∀ y ∈ φq.toChart.source, φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
    fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  {m : ℕ} (hk : m + 1 ≤ finrank ℝ E) (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1)
  (hmq : manifoldMorseIndex 𝓘(ℝ, E) f q = m) {ε : ℝ} (hε : 0 < ε)
  (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (finrank ℝ E), m + 1 ≤ j.val → y j = 0} ⊆
    φ.normalizedChart.toOpenPartialHomeomorph.target)
  {d : ℝ} (hd : d ≤ f p - ε)
  (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - ε))

include hφ hkp hε hdisc hd hgap in
/-- **The derivative of `ν_q ∘ F`.** Let `F` send `w ∈ ℝᵐ⁺¹` to the point on the level `d` of the
orbit of `ψ⁻¹(√ε • (w, 0))`, `ψ` the normalized chart of `φ`, and `ν_q` be the first `m`
normalized coordinates of `φ_q`. At a point `w` of the unit sphere such that `F w` lies in the
source of the chart `φ_q`, the map `ν_q ∘ F` has derivative `dν_q(F w) ∘ dF(w)`. -/
theorem hasFDerivAt_normalizedChartTake_comp_pushedMorseCellMap (hf : IsMorse 𝓘(ℝ, E) f)
    {w : EuclideanSpace ℝ (Fin (m + 1))} (hw : ‖w‖ = 1)
    (hFq : hX.pushedMorseCellMap φ hk ε d w ∈ φq.toChart.source) :
    HasFDerivAt
      (φq.normalizedChartTake ((Nat.le_succ m).trans hk) ∘ hX.pushedMorseCellMap φ hk ε d)
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          (φq.normalizedChartTake ((Nat.le_succ m).trans hk))
          (hX.pushedMorseCellMap φ hk ε d w)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E)
          (hX.pushedMorseCellMap φ hk ε d) w)) w := by
  have hν := φq.mdifferentiableAt_normalizedChartTake ((Nat.le_succ m).trans hk) hFq
  have hF : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E)
      (hX.pushedMorseCellMap φ hk ε d) w :=
    (hX.contMDiffAt_pushedMorseCellMap φ hφ hk hkp hε hdisc hd hgap hf hw).mdifferentiableAt
      (by simp)
  exact (hν.hasMFDerivAt.comp w hF.hasMFDerivAt).hasFDerivAt

include hφ hφq hkp hε hdisc hd hgap hmq in
/-- **The linearization of the normal map at a zero is injective on the tangent space.** Let `X`
be Morse–Smale, `F` and `ν_q` as in
`TauCeti.IsAdaptedPseudoGradient.hasFDerivAt_normalizedChartTake_comp_pushedMorseCellMap`, and
`w` a point of the unit sphere with `F w ∈ W^s(q)`, such that `0` is a time of linear forward flow
of `F w` in `φ_q`. Then every `v ∈ ℝᵐ⁺¹` orthogonal to `w` with `dν_q(F w) (dF(w) v) = 0`
vanishes. -/
theorem eq_zero_of_inner_eq_zero_of_mfderiv_normalizedChartTake_comp_eq_zero
    (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f) {w : EuclideanSpace ℝ (Fin (m + 1))}
    (hw : ‖w‖ = 1) (hq : hX.pushedMorseCellMap φ hk ε d w ∈ hX.flow.stableSet q)
    (h0 : 0 ∈ hX.linearForwardTimes φq (hX.pushedMorseCellMap φ hk ε d w))
    (v : EuclideanSpace ℝ (Fin (m + 1))) (hvw : ⟪w, v⟫_ℝ = 0)
    (hv : (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          (φq.normalizedChartTake ((Nat.le_succ m).trans hk))
          (hX.pushedMorseCellMap φ hk ε d w)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E)
          (hX.pushedMorseCellMap φ hk ε d) w) v = 0) :
    v = 0 := by
  subst hmq
  set y := hX.pushedMorseCellMap φ hk ε d w
  set L := ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (φq.normalizedChartTake ((Nat.le_succ _).trans hk)) y).toLinearMap :
      E →ₗ[ℝ] EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
  have hbij := hX.bijective_comp_mfderiv_pushedMorseCellMap_subtype φ hφ hk hkp hε hdisc hd hgap
    h hf hw hq L
    (inf_le_left.trans (span_mtangentConeAt_le_ker_mfderiv_normalizedChartTake hφq hq h0))
    (map_ker_mvfderiv_mfderiv_normalizedChartTake_eq_top hφq hq h0) (by simp)
  have hvw' : v ∈ (ℝ ∙ w)ᗮ := Submodule.mem_orthogonal_singleton_iff_inner_right.2 hvw
  -- `simp` cannot unfold the composite applied to `v`: its values lie in a tangent space that is
  -- only definitionally `ℝᵐ`, so `hv` closes the goal by definition.
  have h0v := hbij.1 (a₁ := ⟨v, hvw'⟩) (a₂ := 0) (by rw [map_zero]; exact hv)
  simpa using congrArg Subtype.val h0v

include hφ hφq hkp hε hdisc hd hgap hmq in
/-- **The linearization of the normal map at a zero is invertible.** Let `X` be Morse–Smale, `F`
and `ν_q` as in
`TauCeti.IsAdaptedPseudoGradient.hasFDerivAt_normalizedChartTake_comp_pushedMorseCellMap`, and
`w` a point of the unit sphere with `F w ∈ W^s(q)`, such that `0` is a time of linear forward flow
of `F w` in `φ_q`. Then the linear map `v ↦ (⟪w, v⟫, dν_q(F w) (dF(w) v))` from `ℝᵐ⁺¹` to
`ℝ × ℝᵐ` is bijective. -/
theorem bijective_innerSL_prod_mfderiv_normalizedChartTake_comp (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {w : EuclideanSpace ℝ (Fin (m + 1))} (hw : ‖w‖ = 1)
    (hq : hX.pushedMorseCellMap φ hk ε d w ∈ hX.flow.stableSet q)
    (h0 : 0 ∈ hX.linearForwardTimes φq (hX.pushedMorseCellMap φ hk ε d w)) :
    Bijective ((innerSL ℝ w).prod
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
          (φq.normalizedChartTake ((Nat.le_succ m).trans hk))
          (hX.pushedMorseCellMap φ hk ε d w)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E)
          (hX.pushedMorseCellMap φ hk ε d) w) :
        EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m))) := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) =
      finrank ℝ (ℝ × EuclideanSpace ℝ (Fin m)) := by
    simp [add_comm]
  -- An injective linear map between spaces of the same finite dimension is bijective.
  refine (fun hinj ↦ ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
    hinj⟩) ?_
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, innerSL_apply_apply] at hv
  exact hX.eq_zero_of_inner_eq_zero_of_mfderiv_normalizedChartTake_comp_eq_zero φ hφ φq hφq hk
    hkp hmq hε hdisc hd hgap h hf hw hq h0 v hv.1 hv.2

include hφ hφq hkp hε hdisc hd hgap hmq in
/-- **A zero of the normal map on `W^s(q)` is isolated.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.bijective_innerSL_prod_mfderiv_normalizedChartTake_comp`, a
point `w` of the unit sphere with `F w ∈ W^s(q)`, such that `0` is a time of linear forward flow
of `F w` in `φ_q`, is a zero of the normal map, and some open set of the sphere around `w` contains
no other zero. -/
theorem exists_mem_opens_normalMap_eq_zero_iff (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (hq : hX.pushedMorseCellMap φ hk ε d w ∈ hX.flow.stableSet q)
    (h0 : 0 ∈ hX.linearForwardTimes φq (hX.pushedMorseCellMap φ hk ε d w)) :
    ∃ W : Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1), w ∈ W ∧
      ∀ z ∈ W, hX.normalMap φ φq hk ε d z = 0 ↔ z = w := by
  have hw : ‖(w : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere w
  have hFq : hX.pushedMorseCellMap φ hk ε d w ∈ φq.toChart.source := by
    simpa only [Flow.map_zero_apply] using ((hX.mem_linearForwardTimes φq).1 h0).1
  have hG := hX.hasFDerivAt_normalizedChartTake_comp_pushedMorseCellMap φ hφ φq hk hkp hε
    hdisc hd hgap hf hw hFq
  have hinj := hX.eq_zero_of_inner_eq_zero_of_mfderiv_normalizedChartTake_comp_eq_zero φ hφ φq hφq
    hk hkp hmq hε hdisc hd hgap h hf hw hq h0
  have hw0 : hX.normalMap φ φq hk ε d w = 0 := by
    rw [normalMap_def, pushedMorseSphereMap_apply]
    exact normalizedChartTake_eq_zero_of_mem_stableSet hφq ((Nat.le_succ m).trans hk) hmq hq h0
  have hev : ∀ᶠ z in 𝓝[≠] w, hX.normalMap φ φq hk ε d z ≠ 0 := by
    filter_upwards [hG.eventually_nhdsNE_sphere_ne_zero (w := w)
      (by rwa [normalMap_def, pushedMorseSphereMap_apply] at hw0) hinj] with z hz
    rwa [normalMap_def, pushedMorseSphereMap_apply]
  obtain ⟨U, hUo, hwU, hU⟩ := eventually_nhdsNE_ne_iff_exists_isOpen.1 hev
  exact ⟨⟨U, hUo⟩, hwU, fun z hz ↦ ⟨hU z hz, fun hzw ↦ hzw ▸ hw0⟩⟩

include hφ hφq hkp hε hdisc hd hgap hmq in
/-- **The local index of the normal map at a zero on `W^s(q)`.** Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.exists_mem_opens_normalMap_eq_zero_iff`, let `W` be an open set
of the unit sphere `S` of `ℝᵐ⁺¹` containing `w`, on which the normal map is continuous, and `M`
the matrix, in the standard bases, of `v ↦ (⟪w, v⟫, D v)` with `D = dν_q(F w) ∘ dF(w)`,
`ℝ × ℝᵐ` being read as `ℝᵐ⁺¹` by `Fin.cons`. Then the local index at `w` of the normal map
restricted to `W`, for the orientation `TauCeti.diskBoundarySphereOrientation m` of `S` restricted
to `W` and the standard orientation of `ℝᵐ`, is `(-1) ^ (m + 1) * sign (det M)`. These are the
orientations of `TauCeti.IsAdaptedPseudoGradient.normalDegree`. -/
theorem localIndex_normalMap_eq_neg_one_pow_mul_sign_det (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (hq : hX.pushedMorseCellMap φ hk ε d w ∈ hX.flow.stableSet q)
    (h0 : 0 ∈ hX.linearForwardTimes φq (hX.pushedMorseCellMap φ hk ε d w))
    (W : Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (hwW : w ∈ W)
    (hW : ContinuousOn (hX.normalMap φ φq hk ε d) W) :
    ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localIndex
        (HomologicalOrientation.euclideanSpace m)
        ⟨(W : Set _).domRestrict (hX.normalMap φ φq hk ε d), hW.domRestrict⟩ ⟨w, hwW⟩ =
      (-1) ^ (m + 1) * (SignType.sign (Matrix.of fun i j ↦
        Fin.cases ((w : EuclideanSpace ℝ (Fin (m + 1))) j)
          (fun k ↦ WithLp.ofLp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin m))
              (φq.normalizedChartTake ((Nat.le_succ m).trans hk))
              (hX.pushedMorseCellMap φ hk ε d w)).comp
            (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 1))) 𝓘(ℝ, E)
              (hX.pushedMorseCellMap φ hk ε d) w) (EuclideanSpace.single j 1)) k) i :
          Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ).det : ℤ) := by
  have hw : ‖(w : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := norm_eq_of_mem_sphere w
  have hFq : hX.pushedMorseCellMap φ hk ε d w ∈ φq.toChart.source := by
    simpa only [Flow.map_zero_apply] using ((hX.mem_linearForwardTimes φq).1 h0).1
  have hG := hX.hasFDerivAt_normalizedChartTake_comp_pushedMorseCellMap φ hφ φq hk hkp hε
    hdisc hd hgap hf hw hFq
  have hinj := hX.eq_zero_of_inner_eq_zero_of_mfderiv_normalizedChartTake_comp_eq_zero φ hφ φq hφq
    hk hkp hmq hε hdisc hd hgap h hf hw hq h0
  refine localIndex_diskBoundarySphereOrientation_eq_neg_one_pow_mul_sign_det W ⟨w, hwW⟩ hG _
    (fun z ↦ ?_) ?_ ((det_finCases_inner_ne_zero_iff _ _).2 hinj)
  · rw [ContinuousMap.coe_mk, Set.domRestrict_apply, normalMap_def, pushedMorseSphereMap_apply,
      comp_apply]
  · rw [ContinuousMap.coe_mk, Set.domRestrict_apply, normalMap_def, pushedMorseSphereMap_apply]
    exact normalizedChartTake_eq_zero_of_mem_stableSet hφq ((Nat.le_succ m).trans hk) hmq hq h0

end IsAdaptedPseudoGradient

end TauCeti

end
