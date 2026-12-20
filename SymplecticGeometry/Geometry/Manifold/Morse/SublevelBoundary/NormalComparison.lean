/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.CellFrame
public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TrajectoryPoints
public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
import SymplecticGeometry.Geometry.Manifold.Morse.CellMap
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelNormal
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.StableNormal
import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TangentSpace

/-!
# The linearization of the normal map through the comparison map

Let `p` be a critical point of index `m + 1` and `q` one of index `m`, with Morse charts `φ`, `φ_q`
in which the adapted pseudo-gradient `X` is linear. Write `x = ψ⁻¹(√ε • (w, 0))` for the point of
the cell of `p` over `w` in the unit sphere of `ℝᵐ⁺¹`, `ψ` being the normalized chart of `φ`, and
`y = F w` for the point where the orbit of `x` crosses the level `d`, so that `y` is the image of
`x` by the flow at the crossing time `τ = Flow.levelCrossingTime hX.flow f d x`
(`TauCeti.IsAdaptedPseudoGradient.levelPoint_def`). Let `ν_q` be the first `m` normalized
coordinates of `φ_q`, and `D = dν_q(y) ∘ dF(w)` the linearization of the normal map `ν_q ∘ F` at
`w`.

This file reads the linear map `v ↦ (⟪w, v⟫, D v)` from `ℝᵐ⁺¹` to `ℝ × ℝᵐ`, whose determinant
gives the local index of the normal map at a zero
(`TauCeti.IsAdaptedPseudoGradient.localIndex_normalMap_eq_neg_one_pow_mul_sign_det`), through the
comparison map `TauCeti.IsAdaptedPseudoGradient.trajectoryComparison φ φ_q x` at `x`, whose sign
is the sign of the trajectory through `x`:

* `TauCeti.IsAdaptedPseudoGradient.morseCellMap_mem_unstableSet_inter_stableSet_of_mem_stableSet`:
  if `F w ∈ W^s(q)`, then `x ∈ W^u(p) ∩ W^s(q)`, `p ≠ q` and `f q < d`;
* `TauCeti.IsAdaptedPseudoGradient.innerSL_prod_mfderiv_normalizedChartTake_comp_apply`: if
  moreover `0` is a time of linear forward flow of `y` in `φ_q`, then for every `v`,
  `(⟪w, v⟫, D v) = (-(2ε)⁻¹ a, e^τ N_q b)`, where `(a, b)` is the comparison map at `x` applied to
  `C v`, `C = TauCeti.MorseChart.cellFrameEquiv φ hε` read on `ℝᵐ⁺¹`, and `N_q` is the negative
  normalized coordinates of `φ_q`.

The first component is the derivative of `f` along the cell
(`TauCeti.MorseChart.mvfderiv_mfderiv_morseCellMap`), since the differential of the cell is the
unstable frame after `C`
(`TauCeti.IsAdaptedPseudoGradient.mfderiv_morseCellMap_eq_unstableFrame_of_eq`). The second
follows the differential of `F` through the level point
(`TauCeti.IsAdaptedPseudoGradient.mfderiv_pushedMorseCellMap`), which rescales the stable normal
coordinates by `e^τ` (`TauCeti.IsAdaptedPseudoGradient.stableNormal_mfderiv_levelPoint`), and
reads `dν_q(y)` as the stable normal coordinates at `y`
(`TauCeti.IsAdaptedPseudoGradient.mfderiv_normalizedChartTake_apply`). Since `y` is the image of
`x` by the flow, `TauCeti.IsAdaptedPseudoGradient.trajectorySign_flow` moves the sign of the
trajectory from `y` to `x`.

## References

* [M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*][Hutchings2002], 2002, §2.3.
* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965],
  Princeton University Press, 1965, §7.
-/

public section

open Metric Set Module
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

include hφ in
/-- **The cell point of a pushed-down point on `W^s(q)` flows from `p` to `q`.**
Under the hypotheses of
`TauCeti.IsAdaptedPseudoGradient.exists_morseCellMap_mem_unstableSet_inter_stableSet`, if the
point `F w` where the orbit of `x = ψ⁻¹(√ε • (w, 0))` crosses the level `d` lies in `W^s(q)`, for
`w` on the unit sphere, then `x ∈ W^u(p) ∩ W^s(q)`, `p ≠ q` and `f q < d`. -/
theorem morseCellMap_mem_unstableSet_inter_stableSet_of_mem_stableSet {k : ℕ}
    (hk : k ≤ finrank ℝ E) (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = k) {ε : ℝ} (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (finrank ℝ E), k ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    {d : ℝ} (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - ε))
    {w : EuclideanSpace ℝ (Fin k)} (hw : ‖w‖ = 1)
    (hq : hX.pushedMorseCellMap φ hk ε d w ∈ hX.flow.stableSet q) :
    φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w ∈
      hX.flow.unstableSet p ∩ hX.flow.stableSet q ∧ p ≠ q ∧ f q < d := by
  obtain ⟨b, hpb, hxb, hbd⟩ :=
    hX.exists_morseCellMap_mem_unstableSet_inter_stableSet φ hφ hk hkp hε hdisc hgap hw
  rw [pushedMorseCellMap_apply, levelPoint_def, Flow.apply_mem_stableSet_iff] at hq
  obtain rfl : b = q := by
    by_contra hbq
    exact disjoint_left.1 (Flow.disjoint_stableSet hbq) hxb.2 hq
  exact ⟨hxb, hpb, hbd⟩

variable (φq : MorseChart E f q)
  (hφq : ∀ y ∈ φq.toChart.source, φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
    fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))

include hφ hφq in
/-- **The linearization of the normal map through the comparison map.** Let `q` have Morse index
`m` and `p` index `m + 1`, `F` and `ν_q` as in
`TauCeti.IsAdaptedPseudoGradient.hasFDerivAt_normalizedChartTake_comp_pushedMorseCellMap`, and
`w` a point of the unit sphere with `F w ∈ W^s(q)`, such that `0` is a time of linear forward flow
of `F w` in `φ_q`. Let `x = ψ⁻¹(√ε • (w, 0))` be the cell point, `τ` the time at which its orbit
crosses the level `d`, `D = dν_q(F w) ∘ dF(w)`, and `C` the equivalence
`TauCeti.MorseChart.cellFrameEquiv φ hε` read on `ℝᵐ⁺¹`. Then for every `v ∈ ℝᵐ⁺¹`, with
`(a, b)` the comparison map at `x` on `C v`,
`(⟪w, v⟫, D v) = (-(2ε)⁻¹ a, e^τ N_q b)`, `N_q` being the negative normalized coordinates of
`φ_q`. -/
theorem innerSL_prod_mfderiv_normalizedChartTake_comp_apply
    (hk : manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ≤ finrank ℝ E)
    (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    {ε : ℝ} (hε : 0 < ε)
    (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (finrank ℝ E),
        manifoldMorseIndex 𝓘(ℝ, E) f q + 1 ≤ j.val → y j = 0} ⊆
      φ.normalizedChart.toOpenPartialHomeomorph.target)
    {d : ℝ} (hd : d ≤ f p - ε)
    (hgap : ∀ r ∈ criticalPoints 𝓘(ℝ, E) f, f r ∉ Icc d (f p - ε))
    (hf : IsMorse 𝓘(ℝ, E) f)
    {w : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1))} (hw : ‖w‖ = 1)
    (hq : hX.pushedMorseCellMap φ hk ε d w ∈ hX.flow.stableSet q)
    (h0 : 0 ∈ hX.linearForwardTimes φq (hX.pushedMorseCellMap φ hk ε d w))
    (v : EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1))) :
    ((innerSL ℝ w).prod
      ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
          (φq.normalizedChartTake ((Nat.le_succ _).trans hk))
          (hX.pushedMorseCellMap φ hk ε d w)).comp
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1))) 𝓘(ℝ, E)
          (hX.pushedMorseCellMap φ hk ε d) w) :
        EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1)) →L[ℝ]
          EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))) v =
      (-(2 * ε)⁻¹ * (hX.trajectoryComparison φ φq
          (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)
          (φ.cellFrameEquiv hε (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
            (finCongr hkp.symm) v))).1,
        Real.exp (Flow.levelCrossingTime hX.flow f d
            (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)) •
          φq.negativeNormalizedCoord (hX.trajectoryComparison φ φq
            (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w)
            (φ.cellFrameEquiv hε (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
              (finCongr hkp.symm) v))).2) := by
  set x := φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w
  obtain ⟨hxpq, -, hqd⟩ :=
    hX.morseCellMap_mem_unstableSet_inter_stableSet_of_mem_stableSet φ hφ hk hkp hε hdisc hgap
      hw hq
  have hU := hX.mfderiv_morseCellMap_eq_unstableFrame_of_eq φ hφ hk hkp hε hdisc hw.le v
  have h1 := φ.mvfderiv_mfderiv_morseCellMap hk hkp hε hdisc hw.le v
  rw [hU] at h1
  rw [ContinuousLinearMap.prod_apply, innerSL_apply_apply, trajectoryComparison_apply]
  refine Prod.ext ?_ ?_
  · rw [h1]
    field_simp
  · have hf1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 1 f (hX.levelPoint d x) :=
      hf.contMDiff.contMDiffAt.of_le (by simp)
    have hF : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1))) 𝓘(ℝ, E)
        (hX.pushedMorseCellMap φ hk ε d) w v =
          mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.levelPoint d) x
            (hX.unstableFrame φ x (φ.cellFrameEquiv hε
              (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hkp.symm) v))) := by
      rw [hX.mfderiv_pushedMorseCellMap φ hφ hk hkp hε hdisc hd hgap hf hw, ← hU]
      -- `ContinuousLinearMap.comp_apply` does not rewrite here, since the values of the inner
      -- differential lie in a tangent space that is only definitionally `E`.
      rfl
    have h2 := mfderiv_normalizedChartTake_apply hφq h0
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q + 1))) 𝓘(ℝ, E)
        (hX.pushedMorseCellMap φ hk ε d) w v)
    conv_rhs at h2 => rw [hF, pushedMorseCellMap_apply,
      hX.stableNormal_mfderiv_levelPoint hφq hxpq hqd (by linarith) hf1, map_smul]
    -- The second component of the goal is `h2` once the composite applied to `v` is read as the
    -- outer differential applied to the inner one, which holds by definition (see `hF`).
    exact h2

end IsAdaptedPseudoGradient

end TauCeti

end
