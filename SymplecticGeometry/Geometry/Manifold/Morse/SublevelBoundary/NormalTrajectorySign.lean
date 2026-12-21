/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.NormalLocalIndex
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.OrientationSign
public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.CellFrame
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.NormalComparison
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TangentSpace
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Orientation.Prod
import SymplecticGeometry.LinearAlgebra.Orientation.LinearMapSign

/-!
# The local index of the normal map at a zero is a trajectory sign

Let `X` be a Morse–Smale pseudo-gradient adapted to the Morse function `f`, with orientation data
`𝔬 : TauCeti.MorseOrientation f X`, and let `p` and `q` be critical points of index `m + 1` and
`m`. Write `σ_d` for the cell of `p` pushed down to the level `d` and restricted to the unit sphere
`S` of `ℝᵐ⁺¹`, and `ν_q ∘ σ_d : S → ℝᵐ` for the normal map
`TauCeti.IsAdaptedPseudoGradient.normalMap` in the charts `𝔬.chart p` and `𝔬.chart q`. At a point
`w` of `S` with `σ_d w ∈ W^s(q)`, at which `0` is a time of linear forward flow in the chart at `q`,
the main theorem
`TauCeti.IsAdaptedPseudoGradient.localIndex_normalMap_eq_neg_one_pow_mul_trajectorySign` computes
the local index of the normal map, for the orientations of
`TauCeti.IsAdaptedPseudoGradient.normalDegree`:

`(-1) ^ m * 𝔬.normalizedSign p * 𝔬.normalizedSign q * sign(σ_d w)`,

where `sign(σ_d w)` is Tau Ceti's sign `TauCeti.IsAdaptedPseudoGradient.trajectorySign` of the
trajectory through `σ_d w`, for the orientations `𝔬.orientation p` and `𝔬.orientation q`. That
`w` is an isolated zero is `TauCeti.IsAdaptedPseudoGradient.exists_mem_opens_normalMap_eq_zero_iff`.

The sign `(-1) ^ m` collects three contributions:

* the local index is `(-1) ^ (m + 1)` times the sign of the linear map
  `A : v ↦ (⟪w, v⟫, D v)` from `ℝᵐ⁺¹` to `ℝ × ℝᵐ`, `D` being the linearization of the normal map
  (`TauCeti.IsAdaptedPseudoGradient.localIndex_normalMap_eq_neg_one_pow_mul_sign_det` and
  `SymplecticGeometry.sign_det_innerConsMatrix_eq_linearMapSign`);
* `A` is `G ∘ T ∘ C`, where `T` is the comparison map
  `TauCeti.IsAdaptedPseudoGradient.trajectoryComparison` at the cell point `x` over `w`, `C` the
  cell frame `TauCeti.MorseChart.cellFrameEquiv` after a reindexing, and `G` the map
  `(a, b) ↦ (-(2ε)⁻¹ a, e^τ N_q b)`
  (`TauCeti.IsAdaptedPseudoGradient.innerSL_prod_mfderiv_normalizedChartTake_comp_apply`). The
  map `C` carries the standard orientation to `𝔬.normalizedSign p • 𝔬.orientation p`
  (`TauCeti.MorseChart.map_cellFrameEquiv_orientation`), and `G` carries the target orientation
  of the trajectory signs to `-𝔬.normalizedSign q` times the standard orientation of `ℝ × ℝᵐ`:
  the factor `-(2ε)⁻¹ < 0` reverses `ℝ`, which accounts for one more sign;
* the trajectory sign is the same at `x` and at `σ_d w`, a point of the same orbit
  (`TauCeti.IsAdaptedPseudoGradient.trajectorySign_flow`).

Milnor (§7) computes the boundary coefficients of the cellular chain complex of a Morse function
as intersection numbers of the attaching sphere of `p` with the belt sphere of `q`; Hutchings
(§2.3) fixes the convention for the signs of the trajectories that Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.trajectorySign` follows. This file compares the two, up to the
signs above, at a single trajectory.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3.
-/

public section

open Function Metric Set Module TopologicalSpace
open SymplecticGeometry
open scoped ContDiff Manifold InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

namespace MorseChart

variable {f : M → ℝ} {p q : M}

/-- The map `(a, b) ↦ (c a, a' N_q b)` from `ℝ × V_q` to `ℝ × ℝᵐ`, for `c < 0 < a'` and `N_q` the
negative normalized coordinates of `φ_q`, carries the target orientation of the trajectory signs
for `oq` to `-u` times the orientation that lists the standard basis vector of `ℝ` and then the
standard basis of `ℝᵐ`, reindexed by `Fin (ind p)`, when `N_q` carries `oq` to `u` times the
standard orientation of `ℝᵐ`. -/
private theorem map_prodCongr_trajectoryTargetOrientation (φq : MorseChart E f q)
    (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) {u : ℤˣ}
    (hu : Orientation.map _ φq.negativeNormalizedCoord oq =
      Units.map (Int.castRingHom ℝ).toMonoidHom u •
        (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ).toBasis.orientation)
    {c a : ℝ} (hc : c < 0) (ha : 0 < a) :
    Orientation.map _ ((LinearEquiv.smulOfNeZero ℝ ℝ c hc.ne).prodCongr
        (φq.negativeNormalizedCoord.trans
          (LinearEquiv.smulOfNeZero ℝ _ a ha.ne')))
        (φq.trajectoryTargetOrientation oq hpq) =
      Units.map (Int.castRingHom ℝ).toMonoidHom (-u) •
        Orientation.reindex ℝ _ (finCongr hpq.symm)
          (Orientation.reindex ℝ _ (finCongr (Nat.add_comm 1 _))
            ((Basis.singleton (Fin 1) ℝ).orientation.prod
              (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ).toBasis.orientation
              (finrank_self ℝ) finrank_euclideanSpace_fin)) := by
  have h1 : Orientation.map (Fin 1) (LinearEquiv.smulOfNeZero ℝ ℝ c hc.ne)
      (Basis.singleton (Fin 1) ℝ).orientation = -(Basis.singleton (Fin 1) ℝ).orientation := by
    refine (Orientation.map_eq_neg_iff_det_neg _ _ (by simp)).2 ?_
    simpa using hc
  rw [trajectoryTargetOrientation_def, Orientation.map_reindex, Orientation.map_prod, h1,
    Orientation.map_trans, Orientation.map_smulOfNeZero_of_pos _ ha, hu,
    Orientation.prod_neg_left, Orientation.prod_units_smul_right,
    Orientation.reindex_finCongr_reindex_finCongr]
  rw [show Units.map (Int.castRingHom ℝ).toMonoidHom (-u) =
      -Units.map (Int.castRingHom ℝ).toMonoidHom u from Units.ext (by simp),
    Module.Ray.neg_units_smul, Orientation.reindex_neg, Orientation.reindex_units_smul]

/-- The cell frame `TauCeti.MorseChart.cellFrameEquiv`, after the reindexing of `ℝᵐ⁺¹` as
`ℝ^(ind p)`, carries the standard orientation of `ℝᵐ⁺¹` to `u • op`, when the negative normalized
coordinates of `φ` carry `op` to `u` times the standard orientation of `ℝ^(ind p)`. -/
private theorem map_cellFrameEquiv_reindex (φ : MorseChart E f p)
    (op : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
    {m : ℕ} (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = m + 1) {u : ℤˣ}
    (hu : Orientation.map _ φ.negativeNormalizedCoord op =
      Units.map (Int.castRingHom ℝ).toMonoidHom u •
        (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) ℝ).toBasis.orientation)
    {ε : ℝ} (hε : 0 < ε) :
    Orientation.map _ ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr hkp.symm)).toLinearEquiv.trans (φ.cellFrameEquiv hε))
        (Orientation.reindex ℝ _ (finCongr hkp.symm)
          (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.orientation) =
      Units.map (Int.castRingHom ℝ).toMonoidHom u • op := by
  have hb : ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.reindex (finCongr hkp.symm)).map
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hkp.symm)).toLinearEquiv =
        (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) ℝ).toBasis :=
    Basis.eq_of_apply_eq fun i ↦ by simp
  rw [Orientation.map_trans, ← Basis.orientation_reindex, ← Basis.orientation_map, hb,
    map_cellFrameEquiv_orientation,
    ← (Orientation.map _ φ.negativeNormalizedCoord).injective.eq_iff,
    Orientation.map_map_symm, Orientation.map_units_smul, hu, smul_smul, ← map_mul,
    Int.units_mul_self, map_one, one_smul]

end MorseChart

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-- **The local index of the normal map at a zero is a trajectory sign.** Let `X` be
Morse–Smale, `𝔬` orientation data for `f` and `X`, and `p`, `q` critical points of index `m + 1`
and `m`. Let `ε > 0`, `d ≤ f p - ε` a level such that no critical value lies in `[d, f p - ε]`,
and `w` a point of the unit sphere `S` of `ℝᵐ⁺¹` whose image `y` under the cell of `p` pushed down
to the level `d` lies in `W^s(q)`, such that `0` is a time of linear forward flow of `y` in the
chart `𝔬.chart q`. Then, for every open set `W` of `S` containing `w` on which the normal map is
continuous, the local index at `w` of the normal map restricted to `W`, for the orientations of
`TauCeti.IsAdaptedPseudoGradient.normalDegree`, is
`(-1) ^ m * 𝔬.normalizedSign p * 𝔬.normalizedSign q` times the sign
`TauCeti.IsAdaptedPseudoGradient.trajectorySign` of the trajectory through `y`, for the
orientations `𝔬.orientation p` and `𝔬.orientation q`. -/
theorem localIndex_normalMap_eq_neg_one_pow_mul_trajectorySign
    (hX : IsAdaptedPseudoGradient f X) (𝔬 : MorseOrientation f X) (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q : criticalPoints 𝓘(ℝ, E) f} {m : ℕ}
    (hk : m + 1 ≤ finrank ℝ E) (hmq : manifoldMorseIndex 𝓘(ℝ, E) f q = m)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    {ε : ℝ} (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (finrank ℝ E), m + 1 ≤ j.val → y j = 0} ⊆
      (𝔬.chart p).normalizedChart.toOpenPartialHomeomorph.target)
    {d : ℝ} (hd : d ≤ f p - ε)
    (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - ε))
    (w : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
    (hq : hX.pushedMorseCellMap (𝔬.chart p) hk ε d w ∈ hX.flow.stableSet q)
    (h0 : 0 ∈ hX.linearForwardTimes (𝔬.chart q) (hX.pushedMorseCellMap (𝔬.chart p) hk ε d w))
    (W : Opens (sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)) (hwW : w ∈ W)
    (hW : ContinuousOn (hX.normalMap (𝔬.chart p) (𝔬.chart q) hk ε d) W) :
    ((diskBoundarySphereOrientation m).comap W.isOpenEmbedding').localIndex
        (HomologicalOrientation.euclideanSpace m)
        ⟨(W : Set _).domRestrict (hX.normalMap (𝔬.chart p) (𝔬.chart q) hk ε d), hW.domRestrict⟩
        ⟨w, hwW⟩ =
      (-1) ^ m * 𝔬.normalizedSign p * 𝔬.normalizedSign q *
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq
          (hX.pushedMorseCellMap (𝔬.chart p) hk ε d w) := by
  subst hmq
  have hw : ‖(w : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1)))‖ = 1 :=
    norm_eq_of_mem_sphere w
  have hxpq := (hX.morseCellMap_mem_unstableSet_inter_stableSet_of_mem_stableSet (𝔬.chart p)
    (𝔬.coord_mfderiv_chart p) hk hpq hε hdisc hgap hw hq).1
  have hι : Fintype.card (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)) =
      finrank ℝ (ℝ × EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q))) := by
    rw [Fintype.card_fin, finrank_prod, finrank_self, finrank_euclideanSpace_fin, hpq, add_comm]
  have hc : -(2 * ε)⁻¹ < 0 := neg_neg_of_pos (by positivity)
  have hA := hX.innerSL_prod_mfderiv_normalizedChartTake_comp_apply (𝔬.chart p)
    (𝔬.coord_mfderiv_chart p) (𝔬.chart q) (𝔬.coord_mfderiv_chart q) hk hpq hε hdisc hd hgap hf
    hw hq h0
  set D : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1)) →L[ℝ]
      EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) :=
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
        ((𝔬.chart q).normalizedChartTake ((Nat.le_succ _).trans hk))
        (hX.pushedMorseCellMap (𝔬.chart p) hk ε d w)).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1))) 𝓘(ℝ, E)
        (hX.pushedMorseCellMap (𝔬.chart p) hk ε d) w)
  set x := (𝔬.chart p).normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w
  set Tc := hX.trajectoryComparison (𝔬.chart p) (𝔬.chart q) x
  set G := (LinearEquiv.smulOfNeZero ℝ ℝ (-(2 * ε)⁻¹) hc.ne).prodCongr
    ((𝔬.chart q).negativeNormalizedCoord.trans (LinearEquiv.smulOfNeZero ℝ _ _
      (Real.exp_pos (Flow.levelCrossingTime hX.flow f d x)).ne')) with hGdef
  have hG := MorseChart.map_prodCongr_trajectoryTargetOrientation (𝔬.chart q) (𝔬.orientation q)
    hpq (𝔬.map_orientation_eq_normalizedSign_smul q) hc
    (Real.exp_pos (Flow.levelCrossingTime hX.flow f d x))
  rw [← hGdef] at hG
  have hRT := congrArg (Units.map (Int.castRingHom ℝ).toMonoidHom (-𝔬.normalizedSign q) • ·) hG
  simp only [smul_smul, ← map_mul, Int.units_mul_self, map_one, one_smul] at hRT
  have hT := Orientation.linearMapSign_map_map (o := 𝔬.orientation p)
    (o' := (𝔬.chart q).trajectoryTargetOrientation (𝔬.orientation q) hpq)
    (L := Tc.toLinearMap) (L' := G.toLinearMap ∘ₗ Tc.toLinearMap) (LinearEquiv.refl ℝ _) G
    (fun _ ↦ rfl)
  rw [Orientation.map_refl, Equiv.refl_apply, ← trajectorySign_def] at hT
  have hLA := Orientation.linearMapSign_map_map
    (o := Orientation.reindex ℝ _ (finCongr hpq.symm)
      (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1)) ℝ).toBasis.orientation)
    (o' := Orientation.reindex ℝ _ (finCongr hpq.symm)
      (Orientation.reindex ℝ _ (finCongr (Nat.add_comm 1 _))
        ((Basis.singleton (Fin 1) ℝ).orientation.prod
          (EuclideanSpace.basisFun (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)) ℝ).toBasis.orientation
          (finrank_self ℝ) finrank_euclideanSpace_fin)))
    (L := ((innerSL ℝ (w : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1)))).prod
      D).toLinearMap)
    (L' := G.toLinearMap ∘ₗ Tc.toLinearMap)
    ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hpq.symm)).toLinearEquiv.trans
      ((𝔬.chart p).cellFrameEquiv hε))
    (LinearEquiv.refl ℝ _)
    -- `hA v` is stated with `-(2ε)⁻¹ * a` and `e^τ • N_q b`, which `G` gives by its definition
    -- (`smulOfNeZero` on `ℝ` is multiplication); its left side is `D` before the `set`.
    (fun v ↦ (hA v).symm)
  rw [Orientation.linearMapSign_reindex, Orientation.map_refl, Equiv.refl_apply,
    MorseChart.map_cellFrameEquiv_reindex (𝔬.chart p) (𝔬.orientation p)
    hpq (𝔬.map_orientation_eq_normalizedSign_smul p) hε, ← hRT,
    Orientation.linearMapSign_units_smul_right hι,
    Orientation.linearMapSign_units_smul_left hι, hT] at hLA
  have hflow : hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq
      (hX.pushedMorseCellMap (𝔬.chart p) hk ε d w) =
        hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq x := by
    rw [pushedMorseCellMap_apply, levelPoint_def,
      trajectorySign_flow (𝔬.coord_mfderiv_chart p) (𝔬.coord_mfderiv_chart q) h hf hxpq]
  rw [localIndex_normalMap_eq_neg_one_pow_mul_sign_det hX (𝔬.chart p) (𝔬.coord_mfderiv_chart p)
    (𝔬.chart q) (𝔬.coord_mfderiv_chart q) hk hpq rfl hε hdisc hd hgap h hf w hq h0 W hwW hW, hflow]
  refine (congrArg _ ((sign_det_innerConsMatrix_eq_linearMapSign _ _).trans hLA.symm)).trans ?_
  push_cast
  ring

end IsAdaptedPseudoGradient

end TauCeti

end
