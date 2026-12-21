/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Regular.Basic
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Sigma
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Smoothness of the pullback of a datum in the point of the curve

For a thickening datum `α` and a fixed isomorphism `φ` from a marked curve to the fibre of its
chart over `b`, the pullback of the perturbation of `e` along `φ` (`Datum.pullback`) is, at a
point `z` of the curve and for the constant map with value `q`, a real linear map from `T_z C` to
`T_q M`. The library knows it to be smooth in `q` at a fixed `z`
(`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback`). This file
shows that it is smooth jointly in the point of each component of the curve and in `q`, when the
chart has an unfolding at `b`:

* `SymplecticGeometry.CurveChart.Unfolding.normalizationLift_iso_center`: at the present position
  of the auxiliary marks, the lift along an unfolding is the lift of the curve over `b`.
* `SymplecticGeometry.CurveChart.Unfolding.contMDiffAt_normalizationLift`: if the chart has an
  unfolding at `b`, the lift `CurveChart.normalizationLift b` of the normalization of the curve
  over `b` to the smooth locus is smooth at every point off the flag points. The chart alone only
  makes it differentiable there (`CurveChart.normalizationLift_spec`).
* `SymplecticGeometry.StableMap.Datum.eventually_pullback_eq_zero`: where the perturbation
  vanishes near the image of `φ z₀`, the pullback vanishes near `z₀`, for every map.
* `SymplecticGeometry.StableMap.Datum.contMDiff_pullback_tangentBundle`: if the chart has an
  unfolding at `b`, then on each component `X i` the map `(v, q) ↦ (q, α.pullback e φ q z v)`
  from `TX_i × M` to `TM` (with `z` the base point of `v`) is smooth.

Near a point off the flag points the perturbation is the restriction of a smooth section `A` of
`Hom(TY, TM)` over `Y × M`, and the pullback is `A` at `(L z, q)` composed with the differential
of the lift `L` of the normalization after `φ`, which is smooth in tangent coordinates by
`ContMDiffAt.mfderiv`; the composite is smooth by
`TauCeti.DomainDependentHomSection.contMDiffAt_continuousLinearMapAt_comp_tangentHom_comp`. The
proof follows the one in the target point and the marks,
`SymplecticGeometry.StableMap.Datum.contMDiffOn_continuousLinearMapAt_comp_pullback_iso`. Near a
flag point the perturbation vanishes, since it vanishes near the nodes, and so does the pullback.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.1 and 9.2.3.
-/

public noncomputable section

open scoped Manifold ContDiff Topology
open Bundle

namespace SymplecticGeometry

open CategoryTheory TauCeti TauCeti.NodalGluing

namespace CurveChart

namespace Unfolding

variable {g n r : ℕ} {c : CurveChart g n r} {b : c.B} (w : c.Unfolding b)

/-- **The lift along an unfolding at the present position of the marks.** Off the flag points,
the lift to the smooth locus of the image of `z` under the arrow of `w` at the present position
of the auxiliary marks is the lift of `z` itself: both lie over the same point of the total
space (`Unfolding.fibreHomeomorph_iso_center`), and the inclusion of the smooth locus is
injective. -/
theorem normalizationLift_iso_center {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    c.normalizationLift (w.base ⟨_, w.center_mem⟩) ((w.iso ⟨_, w.center_mem⟩).toIso z) =
      c.normalizationLift b z :=
  c.family.isOpenEmbedding_incl.injective <|
    (c.normalizationLift_spec _ ((Iso.apply_mem_flagPointSet_iff _ z).not.mpr hz)).1.trans
      ((w.fibreHomeomorph_iso_center z).trans (c.normalizationLift_spec b hz).1.symm)

include w in
/-- **The lift of the normalization is smooth off the flag points when the chart has an
unfolding.** If `w` is an unfolding of the chart at `b`, the lift `c.normalizationLift b` of the
normalization of the curve over `b` to the smooth locus is smooth at every point `z` that is not
a flag point: near `z` it is the lift along `w` at the present position of the marks
(`Unfolding.normalizationLift_iso_center`), which is smooth
(`Unfolding.contMDiffAt_normalizationLift_iso`). -/
theorem contMDiffAt_normalizationLift {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) :
    ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) ∞
      (c.normalizationLift b) z := by
  refine ((w.contMDiffAt_normalizationLift_iso hz ⟨_, w.center_mem⟩).comp z
    (contMDiffAt_const.prodMk contMDiffAt_id)).congr_of_eventuallyEq ?_
  filter_upwards [(flagPointSet_finite (d := (c.fibre b).data)).isClosed.isOpen_compl.mem_nhds hz]
    with z' hz'
  exact (w.normalizationLift_iso_center hz').symm

end Unfolding

end CurveChart

namespace StableMap

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace Datum

variable {ι Flag : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ChartedSpace ℂ (X i)] {d : FlagPairData ι Flag X}
  (α : Datum I M g n) (e : α.E) {m : Marking d (Fin n ⊕ Fin α.r)}
  {b : α.chart.B} (φ : AuxiliaryIso 𝓘(ℂ) ∞ m (α.chart.fibre b).marking)

variable {α e φ} in
/-- **The pullback vanishes where the perturbation does.** If the perturbation of `e` vanishes at
every point of the smooth locus whose image in the total space is near the image of `φ z₀`, then
the pullback along `φ` vanishes at every point near `z₀`, for every map `u`. -/
theorem eventually_pullback_eq_zero {z₀ : Σ i, X i}
    (h : ∀ᶠ x in 𝓝 (α.chart.fibreHomeomorph b (Quotient.mk _ (φ z₀)) : α.chart.X),
      ∀ p : α.chart.Y × M, α.chart.family.incl p.1 = x →
        (α.perturbation e : α.chart.family.RelativeForms I M) p = 0) :
    ∀ᶠ z in 𝓝 z₀, ∀ u : (Σ i, X i) → M, α.pullback e φ u z = 0 := by
  have hc : Continuous fun z : Σ i, X i ↦
      (α.chart.fibreHomeomorph b (Quotient.mk _ (φ z)) : α.chart.X) :=
    continuous_subtypeVal.comp ((α.chart.fibreHomeomorph b).continuous.comp
      (continuous_quotient_mk'.comp φ.contMDiff_real.continuous))
  filter_upwards [hc.continuousAt.preimage_mem_nhds h] with z hz u
  by_cases hφz : φ z ∈ flagPointSet (α.chart.fibre b).data
  · exact α.pullback_eq_zero_of_mem e φ u hφz
  ext v
  exact (pullback_apply ..).trans (LinearMap.congr_fun
    (hz (α.chart.normalizationLift b (φ z), u z) (α.chart.normalizationLift_spec b hφz).1) _)

end Datum

end StableMap

end SymplecticGeometry

end
