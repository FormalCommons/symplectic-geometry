/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.TrajectorySign
public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Cochain.OrientationLine
public import TauCeti.Geometry.Manifold.Morse.Boundary.Sign
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Adapted.Stable
import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.Orientation.Adapted.Unstable
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# Weber's signs against Tau Ceti's for an adapted negative gradient

Let `g` be a smooth Riemannian metric on a compact boundaryless manifold `M` and `f` a Morse
function whose negative gradient `-∇f` is an adapted pseudo-gradient, with proof `hX`, and let
`𝔬` be orientation data for it (`TauCeti.MorseOrientation`): a Morse chart at each critical point
in which `-∇f` is linear, and an orientation of the coordinates of negative weight of that chart.
Tau Ceti signs a trajectory from `p` to `q`, with `ind p = ind q + 1`, by
`TauCeti.IsAdaptedPseudoGradient.trajectorySign`: the sign of the map
`v ↦ (df (F v), N (F v))`, with `F` the unstable frame of `W^u(p)` and `N` the normal coordinates
of `W^s(q)` in the charts of `𝔬`. The library signs it by Weber's sign
`SymplecticGeometry.weberSign`, the sign of `v ↦ (-df v, [v])` on `T_z W^u(p)`, at a point `z`
of the trajectory, for the orientations of the unstable tangent spaces that
`SymplecticGeometry.unstableTangentChartEquiv` matches with those of `𝔬`.

This file shows that the two signs are opposite at every point of `W^u(p) ∩ W^s(q)`. The unstable
frame carries the orientation of `𝔬` at `p` to that of the tangent space of `W^u(p)`
(`SymplecticGeometry.unstableSetOrientation_eq_map_unstableSetFrameEquiv`), and the normal
coordinates carry the coorientation of `W^s(q)` to the orientation of `𝔬` at `q`
(`SymplecticGeometry.orientation_map_stableSetNormalEquiv_stableCoorientation`). Through these
isomorphisms Tau Ceti's comparison map becomes Weber's followed by `-1` on the factor `ℝ`, which
reverses the product orientation. No Morse–Smale hypothesis is needed: where the comparison maps
are not isomorphisms both signs are `0`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.trajectorySign_eq_neg_weberSign`: Tau Ceti's sign of a
  trajectory is minus Weber's sign.

## References

There is no published source for this comparison: it relates the library's signs to those of
Tau Ceti's `TauCeti.IsAdaptedPseudoGradient.trajectorySign`
(`TauCeti.Geometry.Manifold.Morse.Boundary.Sign`).

* [J. Weber, *The Morse–Witten complex via dynamical systems*, Expo. Math. 24 (2006),
  127–159][Weber2006], Definition 4.2 (the characteristic sign of a trajectory).
-/

public section

open Bundle TauCeti TauCeti.Manifold SymplecticGeometry
open scoped ContDiff Manifold

namespace TauCeti.IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

/-- **Tau Ceti's trajectory sign is minus Weber's sign.** Let `-∇f` be an adapted pseudo-gradient
of the Morse function `f` for the metric `g`, with any proof `hX`, and `𝔬` orientation data for
it. For critical points `p` and `q` with `ind p = ind q + 1` and a point `z` of
`W^u(p) ∩ W^s(q)`, Tau Ceti's sign `hX.trajectorySign` of `z` for the charts and orientations of
`𝔬` is minus Weber's sign `SymplecticGeometry.weberSign` of `z`, for the orientations of
`unstableTangent g hf p` and `unstableTangent g hf q` that
`SymplecticGeometry.unstableTangentChartEquiv` matches with `𝔬.orientation p` and
`𝔬.orientation q`. -/
theorem trajectorySign_eq_neg_weberSign (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f)
    (hfM : IsMorse 𝓘(ℝ, E) f) :
    letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
    ∀ (hX : IsAdaptedPseudoGradient f (fun y ↦ -mgradient 𝓘(ℝ, E) f y))
      (𝔬 : MorseOrientation f (fun y ↦ -mgradient 𝓘(ℝ, E) f y))
      (p q : criticalPoints 𝓘(ℝ, E) f)
      (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1) {z : M}
      (hz : z ∈ (negGradientFlow g hf).unstableSet p ∩ (negGradientFlow g hf).stableSet q),
      hX.trajectorySign (𝔬.chart p) (𝔬.chart q) (𝔬.orientation p) (𝔬.orientation q) hpq z =
        -weberSign g hf (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
          (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
          (Orientation.map _ (unstableTangentChartEquiv g hf
            (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints p.property)
            (𝔬.chart p)).symm (𝔬.orientation p))
          (Orientation.map _ (unstableTangentChartEquiv g hf
            (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property)
            (𝔬.chart q)).symm (𝔬.orientation q))
          hpq hz := by
  intro hX 𝔬 p q hpq z hz
  have hXg := hX.flow_eq_negGradientFlow hf
  set Fr := unstableSetFrameEquiv g hf hXg hfM (𝔬.coord_mfderiv_chart p) hz.1
  set Nr := stableSetNormalEquiv g hf hXg (𝔬.coord_mfderiv_chart q) hz.2
  -- Weber's comparison map, read through the frame and the normal coordinates, is Tau Ceti's
  -- followed by `-1` on the factor `ℝ`.
  have hL (v : {i // (𝔬.chart p).weight i < 0} → ℝ) :
      negGradientTrajectoryComparison g hf p q z (Fr v) =
        ((LinearEquiv.neg ℝ).prodCongr Nr.symm)
          (hX.trajectoryComparison (𝔬.chart p) (𝔬.chart q) z v) := by
    rw [negGradientTrajectoryComparison_apply, trajectoryComparison_apply,
      LinearEquiv.prodCongr_apply, coe_unstableSetFrameEquiv_apply]
    refine Prod.ext (LinearEquiv.neg_apply _).symm (Nr.injective ?_)
    rw [LinearEquiv.apply_symm_apply]
    exact stableSetNormalEquiv_mk g hf hXg (𝔬.coord_mfderiv_chart q) hz.2 _
  have hN := hX.orientation_map_stableSetNormalEquiv_stableCoorientation hf hfM 𝔬 q hz.2
  rw [← Equiv.eq_symm_apply, Orientation.map_symm] at hN
  -- `-1` reverses the standard orientation of `ℝ`.
  have hneg : Orientation.map (Fin 1) (LinearEquiv.neg ℝ)
      (Module.Basis.singleton (Fin 1) ℝ).orientation =
        -(Module.Basis.singleton (Fin 1) ℝ).orientation := by
    rw [Orientation.map_linearEquiv_neg _ (by simp), Module.finrank_self, pow_one,
      Module.Ray.units_smul_of_neg _ (by simp)]
  rw [weberSign_def, hX.unstableSetOrientation_eq_map_unstableSetFrameEquiv hf hfM 𝔬 p hz.1,
    trajectorySign_def, ← Orientation.linearMapSign_map_map Fr _ hL,
    MorseChart.trajectoryTargetOrientation_def, Orientation.map_reindex, Orientation.map_prod, ← hN,
    hneg, Orientation.prod_neg_left, Orientation.reindex_neg,
    Orientation.linearMapSign_neg_right (by
      rw [Fintype.card_fin, finrank_prod_quotient_span_mtangentConeAt_stableSet g hf
          (hfM.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints q.property) hz.2, hpq,
        add_comm]), neg_inj]
  -- Both sides now differ only in where the index types are recast.
  conv_rhs => rw [← Orientation.linearMapSign_reindex (finCongr (hpq.trans (add_comm _ _)).symm)]
  rw [Orientation.reindex_finCongr_reindex_finCongr, finCongr_refl, Orientation.reindex_refl,
    Equiv.refl_apply]

end TauCeti.IsAdaptedPseudoGradient

end
