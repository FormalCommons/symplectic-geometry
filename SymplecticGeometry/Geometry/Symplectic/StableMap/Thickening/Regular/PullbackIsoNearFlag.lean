/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.Thickening.Datum
public import SymplecticGeometry.Geometry.Symplectic.StableMap.DeligneMumford

/-!
# The pullback along an unfolding vanishes near the flag points

For a thickening datum `α`, a vector `e` of its obstruction space and an unfolding `w` of its
chart at `b`, consider the pullback of the perturbation of `e` at a point `z` of the
normalization of the curve over `b`, along the arrow `w.iso y` for a position `y ∈ w.U` of the
auxiliary marks, and for the constant map with value `q`. This file shows that it vanishes for
every `q` on a neighbourhood of `(y₀, z₀)` in `w.U × Σ i, X i`, whenever the image of `z₀` under
`w.iso y₀` in the total space of the chart is a node or a mark; in particular when `z₀` is a flag
point.

* `SymplecticGeometry.StableMap.Datum.eventually_pullback_iso_eq_zero_of_eventually`: the
  pullback vanishes near `(y₀, z₀)` once the perturbation vanishes over a neighbourhood of the
  image of `z₀` under `w.iso y₀` in the total space.
* `SymplecticGeometry.StableMap.Datum.eventually_pullback_iso_eq_zero_of_mem`: the same when
  that image is a node or a mark, since the perturbation vanishes near those
  (`SymplecticGeometry.CurveChart.perturbationForms_le_relativeFormsVanishingNear`).
* `SymplecticGeometry.StableMap.Datum.eventually_pullback_iso_eq_zero`: the same at a flag point
  `z₀`, whose image is a node.

The proof uses that the image of `(y, z)` in the total space is continuous jointly in `y` and
`z`, flag points included
(`SymplecticGeometry.CurveChart.Unfolding.continuous_fibreHomeomorph_iso`). At a flag point the
pullback vanishes by definition (`SymplecticGeometry.CurveChart.pullback_eq_zero_of_mem`);
elsewhere it is the perturbation at the lift of the image to the smooth locus. The derivative
in the marks, `SymplecticGeometry.StableMap.Datum.pullbackIsoDeriv_eq_zero`
(`Thickening/Regular/Basic.lean`), is proved from the first theorem by fixing the point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 9.2.1 and 9.2.3.
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold Topology

namespace SymplecticGeometry

namespace StableMap

open TauCeti TauCeti.NodalGluing

variable {F H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g n : ℕ}

namespace Datum

variable {α : Datum I M g n} {e : α.E} {b : α.chart.B} {w : α.chart.Unfolding b}

/-- **The pullback along an unfolding vanishes where the perturbation vanishes nearby, jointly
in the marks and the point.** If the perturbation of `e` vanishes at every point of the smooth
locus whose image in the total space is near the image of `z₀` under `w.iso y₀`, then the
pullback of the perturbation of `e` at `z` along `w.iso y`, for the constant map with value `q`,
vanishes for every `q` and every `(y, z)` near `(y₀, z₀)`. -/
theorem eventually_pullback_iso_eq_zero_of_eventually {y₀ : w.U}
    {z₀ : Σ i, (α.chart.fibre b).X i}
    (h : ∀ᶠ x in 𝓝 (α.chart.fibreHomeomorph (w.base y₀)
        (Quotient.mk _ ((w.iso y₀).toIso z₀)) : α.chart.X),
      ∀ p : α.chart.Y × M, α.chart.family.incl p.1 = x →
        (α.perturbation e : α.chart.family.RelativeForms I M) p = 0) :
    ∀ᶠ p in 𝓝 (y₀, z₀), ∀ q : M,
      α.chart.pullback (α.perturbation e).val (w.iso p.1) (fun _ ↦ q) p.2 = 0 := by
  filter_upwards [w.continuous_fibreHomeomorph_iso.continuousAt.eventually h] with p hp q
  by_cases hz : (w.iso p.1).toIso p.2 ∈ flagPointSet (α.chart.fibre (w.base p.1)).data
  · exact α.chart.pullback_eq_zero_of_mem _ (w.iso p.1) _ hz
  ext v
  exact (CurveChart.pullback_apply ..).trans (LinearMap.congr_fun
    (hp (α.chart.normalizationLift (w.base p.1) ((w.iso p.1).toIso p.2), q)
      (α.chart.normalizationLift_spec _ hz).1) _)

/-- **The pullback along an unfolding vanishes near the nodes and the marks, jointly in the marks
and the point.** If the image of `z₀` under `w.iso y₀` in the total space of the chart is a node
or a mark, then the pullback of the perturbation of `e` at `z` along `w.iso y`, for the constant
map with value `q`, vanishes for every `q` and every `(y, z)` near `(y₀, z₀)`. -/
theorem eventually_pullback_iso_eq_zero_of_mem {y₀ : w.U} {z₀ : Σ i, (α.chart.fibre b).X i}
    (h : (α.chart.fibreHomeomorph (w.base y₀) (Quotient.mk _ ((w.iso y₀).toIso z₀)) : α.chart.X) ∈
      α.chart.family.nodes ∪ α.chart.markSet) :
    ∀ᶠ p in 𝓝 (y₀, z₀), ∀ q : M,
      α.chart.pullback (α.perturbation e).val (w.iso p.1) (fun _ ↦ q) p.2 = 0 :=
  eventually_pullback_iso_eq_zero_of_eventually <|
    (NodalCurveFamily.mem_relativeFormsVanishingNear_iff.mp
      (α.chart.perturbationForms_le_relativeFormsVanishingNear
        (α.perturbation e).property)).filter_mono (nhds_le_nhdsSet h)

/-- **The pullback along an unfolding vanishes near the flag points, jointly in the marks and the
point.** For a flag point `z₀` of the curve over `b` and a position `y₀ ∈ w.U` of the auxiliary
marks, the pullback of the perturbation of `e` at `z` along `w.iso y`, for the constant map with
value `q`, vanishes for every `q` and every `(y, z)` near `(y₀, z₀)`. -/
theorem eventually_pullback_iso_eq_zero (y₀ : w.U) {z₀ : Σ i, (α.chart.fibre b).X i}
    (hz₀ : z₀ ∈ flagPointSet (α.chart.fibre b).data) :
    ∀ᶠ p in 𝓝 (y₀, z₀), ∀ q : M,
      α.chart.pullback (α.perturbation e).val (w.iso p.1) (fun _ ↦ q) p.2 = 0 := by
  refine eventually_pullback_iso_eq_zero_of_mem (Or.inl ?_)
  rw [α.chart.fibreHomeomorph_mem_nodes_iff, ← Set.mem_preimage, preimage_nodeSet]
  exact (Iso.apply_mem_flagPointSet_iff _ z₀).mpr hz₀

end Datum

end StableMap

end SymplecticGeometry

end
