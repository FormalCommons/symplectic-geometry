/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Chart.Smooth
public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NormalizedCoords
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Projectivization
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# The smooth structure of the moduli space of stable genus-zero curves

This file makes `Moduli L`, the space of stable genus-zero curves with marks labelled by a finite
type `L`, a smooth real manifold of dimension `2 * Fintype.card L - 6`, modelled on the Euclidean
space `EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))`, as in McDuff–Salamon
[McDuffSalamon2012], Appendix D.

Every point of `Moduli L` is the class of a stable tree of spheres `C`
(`TreeCurve.exists_toModuli_eq`), and near that class the cross-ratio chart of `C` is a local
homeomorphism onto an open set of `Fin (Fintype.card L - 3) → ℂ` whose inverse has every cross
ratio analytic where it is finite (`TreeCurve.exists_openPartialHomeomorph_contDiffOn_crossRatio`).
Composed with a fixed real linear equivalence `Moduli.coordEquiv L` of
`Fin (Fintype.card L - 3) → ℂ` with the Euclidean model, built from Tau Ceti's real linear
isometry `complexEuclideanRealLinearIsometryEquiv`, it is the chart `TreeCurve.moduliChart C hC`.
Every coordinate of a chart is a cross ratio, finite on the source of the chart, so every
coordinate of a transition map is a cross ratio of the inverse of a chart, finite on the
overlap: the transition maps are smooth, even complex analytic.

The charted space structure and the manifold structure are scoped instances, in the namespace
`SymplecticGeometry.StableCurve.Moduli`, so that they are opt-in: `Moduli (Option L)` is also the
total space of the universal curve over `Moduli L`, which is charted only off its nodes. Once the
scope is opened, the instances chart every `Moduli L'` with `L'` finite, `Moduli (Option L)`
included, so a file that charts the universal curve should not rely on instance search for its
total space.

## Main definitions

* `SymplecticGeometry.StableCurve.Moduli.coordEquiv`: the real linear equivalence of
  `Fin (Fintype.card L - 3) → ℂ` with `EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))`.
* `SymplecticGeometry.StableCurve.TreeCurve.moduliChart`: the chart of `Moduli L` at the class of
  a stable tree.
* `SymplecticGeometry.StableCurve.Moduli.chartedSpace`: the charted space structure of
  `Moduli L`, whose atlas is the set of charts at the classes of stable trees.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.exists_bijective_mfderiv_stratum_mul_nodeCrossRatio`:
  near the class of a stable tree `C`, the node cross ratios of `C`, rescaled by nonzero
  constants, together with a smooth map collecting the stratum coordinates, have a bijective
  differential at that class.
* `SymplecticGeometry.StableCurve.Moduli.isManifold`: `Moduli L` is a smooth real manifold.
* `SymplecticGeometry.StableCurve.Moduli.contMDiffOn_affineChart_coe`: every cross ratio
  `w ↦ w q`, read in `ℂ`, is smooth on the open set where it is finite.
* `SymplecticGeometry.StableCurve.Moduli.contMDiffAt_affineChart_coe`: the same, at a point where
  the cross ratio is finite.
* `SymplecticGeometry.StableCurve.Moduli.invChart_coe_eq_affineChart_coe`: a cross ratio read in
  the inverted chart is the cross ratio with the first and third labels exchanged, read in the
  affine chart.
* `SymplecticGeometry.StableCurve.Moduli.contMDiffOn_invChart_coe`,
  `SymplecticGeometry.StableCurve.Moduli.contMDiffAt_invChart_coe`: every cross ratio, read in
  `ℂ` by the inverted chart, is smooth where it is not `0`.
* `SymplecticGeometry.StableCurve.Moduli.contMDiff_coe_apply`,
  `SymplecticGeometry.StableCurve.Moduli.contMDiff_normalizedCoords`: every cross ratio, and
  every normalized coordinate, is a smooth map to the Riemann sphere `OnePoint ℂ`.
* `SymplecticGeometry.StableCurve.Moduli.contMDiffWithinAt_iff_affineChart`,
  `SymplecticGeometry.StableCurve.Moduli.contMDiffAt_iff_affineChart`: a map into `Moduli L` is
  `C^n` within a set at a point, or at a point, for every `n : ℕ∞`, if and only if it is
  continuous there and its cross ratios that are finite at the point are `C^n` there.
* `SymplecticGeometry.StableCurve.contMDiff_forget`,
  `SymplecticGeometry.StableCurve.contMDiff_forgetHomeomorph`: forgetting marks, and in particular
  relabelling them, is smooth.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

namespace SymplecticGeometry

namespace StableCurve

open Set Filter Topology
open scoped ContDiff Manifold

variable {L : Type*} [Fintype L]

namespace Moduli

variable (L) in
/-- The real linear equivalence of the coordinate space `Fin (Fintype.card L - 3) → ℂ` of the
cross-ratio charts with the Euclidean model `EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))` of
`Moduli L`: Tau Ceti's real linear isometry `complexEuclideanRealLinearIsometryEquiv` of
`EuclideanSpace ℂ (Fin m)` with `EuclideanSpace ℝ (Fin (2 * m))`, for `m = Fintype.card L - 3`,
followed by the relabelling of coordinates along `2 * (Fintype.card L - 3) =
2 * Fintype.card L - 6`. -/
noncomputable def coordEquiv :
    (Fin (Fintype.card L - 3) → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (Fintype.card L - 3) ↦ ℂ).symm.trans
    ((TauCeti.complexEuclideanRealLinearIsometryEquiv _).toContinuousLinearEquiv.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
        (finCongr (by omega : 2 * (Fintype.card L - 3) = 2 * Fintype.card L - 6))
        ).toContinuousLinearEquiv)

end Moduli

namespace TreeCurve

variable {C : TreeCurve L} (hC : C.IsStable)

variable (C) in
/-- **The chart of `Moduli L` at the class of a stable tree.** The cross-ratio chart of the stable
tree `C`, restricted to an open neighbourhood of the class `C.toModuli hC` on which it is a
local homeomorphism with an inverse analytic in every cross ratio
(`exists_openPartialHomeomorph_contDiffOn_crossRatio`), followed by the real linear equivalence
`Moduli.coordEquiv L` with the Euclidean model. -/
noncomputable def moduliChart :
    OpenPartialHomeomorph (Moduli L) (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) :=
  (C.exists_openPartialHomeomorph_contDiffOn_crossRatio hC).choose.transHomeomorph
    (Moduli.coordEquiv L).toHomeomorph

private theorem moduliChart_spec :
    let e := (C.exists_openPartialHomeomorph_contDiffOn_crossRatio hC).choose
    C.toModuli hC ∈ e.source ∧ e.source ⊆ C.crossRatioChartSource hC ∧
      ⇑e = C.crossRatioChart hC ∧ ⇑e.symm = C.crossRatioChartInv hC ∧
      ∀ q : Fin 4 ↪ L, ContDiffOn ℂ ω
        (fun y ↦ OnePoint.affineChart ((e.symm y : (Fin 4 ↪ L) → OnePoint ℂ) q))
        (e.target ∩ {y | (e.symm y : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ OnePoint.infty}) :=
  (C.exists_openPartialHomeomorph_contDiffOn_crossRatio hC).choose_spec

/-- The chart at the class of `C` is the cross-ratio chart of `C`, followed by
`Moduli.coordEquiv L`. -/
theorem moduliChart_apply (w : Moduli L) :
    C.moduliChart hC w = Moduli.coordEquiv L (C.crossRatioChart hC w) := by
  rw [moduliChart, OpenPartialHomeomorph.transHomeomorph_apply, (moduliChart_spec hC).2.2.1,
    ContinuousLinearEquiv.coe_toHomeomorph, Function.comp_apply]

/-- The inverse of the chart at the class of `C` is the inverse of the cross-ratio chart of `C`,
the plumbing of `C`, after the inverse of `Moduli.coordEquiv L`. -/
theorem moduliChart_symm_apply (x : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) :
    (C.moduliChart hC).symm x = C.crossRatioChartInv hC ((Moduli.coordEquiv L).symm x) := by
  rw [moduliChart, OpenPartialHomeomorph.transHomeomorph_symm_apply,
    (moduliChart_spec hC).2.2.2.1, ContinuousLinearEquiv.coe_symm_toHomeomorph,
    Function.comp_apply]

/-- The class of `C` lies in the source of its chart. -/
theorem toModuli_mem_moduliChart_source : C.toModuli hC ∈ (C.moduliChart hC).source :=
  (moduliChart_spec hC).1

/-- The source of the chart at the class of `C` lies where every cross ratio that the
cross-ratio chart of `C` reads is finite. -/
theorem moduliChart_source_subset : (C.moduliChart hC).source ⊆ C.crossRatioChartSource hC :=
  (moduliChart_spec hC).2.1

/-- **The inverse of a chart is smooth in every cross ratio.** For every quadruple `q` of labels,
the cross ratio at `q` of the inverse of the chart at the class of `C`, read in `ℂ`, is smooth on
the set of points of the target of the chart where it is finite. -/
theorem contDiffOn_affineChart_moduliChart_symm (q : Fin 4 ↪ L) :
    ContDiffOn ℝ ∞
      (fun x ↦ OnePoint.affineChart (((C.moduliChart hC).symm x : (Fin 4 ↪ L) → OnePoint ℂ) q))
      ((C.moduliChart hC).target ∩
        {x | ((C.moduliChart hC).symm x : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ OnePoint.infty}) := by
  have h := (((moduliChart_spec hC).2.2.2.2 q).restrict_scalars ℝ).of_le
    (le_top : (∞ : WithTop ℕ∞) ≤ ω)
  rw [(moduliChart_spec hC).2.2.2.1] at h
  simp only [moduliChart_symm_apply]
  refine h.comp (Moduli.coordEquiv L).symm.contDiff.contDiffOn ?_
  rintro x ⟨hx, hq⟩
  rw [moduliChart, OpenPartialHomeomorph.transHomeomorph_target,
    ContinuousLinearEquiv.coe_symm_toHomeomorph] at hx
  exact ⟨hx, hq⟩

/-- **The transition maps are smooth.** The transition map from the chart at the class of a stable
tree `C` to the chart at the class of a stable tree `C'` is smooth on its domain: each of its
coordinates is a cross ratio of the inverse of the first chart, finite on the overlap. -/
theorem contDiffOn_moduliChart_symm_trans {C' : TreeCurve L} (hC' : C'.IsStable) :
    ContDiffOn ℝ ∞ (C'.moduliChart hC' ∘ (C.moduliChart hC).symm)
      ((C.moduliChart hC).symm ≫ₕ C'.moduliChart hC').source := by
  have h : ContDiffOn ℝ ∞ (fun x ↦ C'.crossRatioChart hC' ((C.moduliChart hC).symm x))
      ((C.moduliChart hC).symm ≫ₕ C'.moduliChart hC').source := by
    refine contDiffOn_pi.2 fun i ↦ ?_
    simp only [crossRatioChart_apply]
    refine (C.contDiffOn_affineChart_moduliChart_symm hC _).mono fun x hx ↦ ?_
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hx
    exact ⟨hx.1, (mem_crossRatioChartSource_iff hC').1 (moduliChart_source_subset hC' hx.2) _⟩
  refine ((Moduli.coordEquiv L).contDiff.comp_contDiffOn h).congr fun x _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, moduliChart_apply]

end TreeCurve

namespace Moduli

variable (L) in
/-- **The charted space structure of `Moduli L`**, over the Euclidean space
`EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))`: its atlas is the set of charts
`TreeCurve.moduliChart C hC` at the classes of stable trees `C`, and the chart at a point `w` is
the chart at the chosen stable tree `TreeCurve.reprTree w`, whose class is `w`.

It is a scoped instance, so that it is opt-in; once the scope is opened it charts every
`Moduli L'` with `L'` finite, `Moduli (Option L)` included. -/
noncomputable scoped instance chartedSpace :
    ChartedSpace (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (Moduli L) where
  atlas := {e | ∃ (C : TreeCurve L) (hC : C.IsStable), e = C.moduliChart hC}
  chartAt w := (TreeCurve.reprTree w).moduliChart (TreeCurve.isStable_reprTree w)
  mem_chart_source w := by
    simpa using TreeCurve.toModuli_mem_moduliChart_source (TreeCurve.isStable_reprTree w)
  chart_mem_atlas w := ⟨_, _, rfl⟩

/-- The charts of the atlas of `Moduli L` are the charts at the classes of stable trees. -/
theorem mem_atlas_iff {e : OpenPartialHomeomorph (Moduli L)
    (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))} :
    e ∈ atlas (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (Moduli L) ↔
      ∃ (C : TreeCurve L) (hC : C.IsStable), e = C.moduliChart hC := by
  exact Iff.rfl

/-- The chart of `Moduli L` at a point `w` is the chart at the chosen stable tree over `w`. -/
theorem chartAt_eq (w : Moduli L) :
    chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) w =
      (TreeCurve.reprTree w).moduliChart (TreeCurve.isStable_reprTree w) :=
  (rfl)

/-- The chart of `Moduli L` at a point `w` is the chart at the class of a stable tree whose class
is `w`. -/
theorem exists_chartAt_eq (w : Moduli L) :
    ∃ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w ∧
      chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) w = C.moduliChart hC :=
  ⟨_, _, TreeCurve.toModuli_reprTree w, chartAt_eq w⟩

variable (L) in
/-- **`Moduli L` is a smooth manifold**, modelled on the Euclidean space
`EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))`: the transition maps of its charts are smooth
(`TreeCurve.contDiffOn_moduliChart_symm_trans`). It is a scoped instance, as `chartedSpace` is. -/
scoped instance isManifold :
    IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ∞ (Moduli L) :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' ↦ by
    obtain ⟨C, hC, rfl⟩ := mem_atlas_iff.1 he
    obtain ⟨C', hC', rfl⟩ := mem_atlas_iff.1 he'
    simpa only [OpenPartialHomeomorph.coe_trans, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, range_id, preimage_id,
      inter_univ]
      using TreeCurve.contDiffOn_moduliChart_symm_trans hC hC'

/-- **The cross ratios are smooth coordinates.** For every quadruple `q` of labels, the cross ratio
`w ↦ w q` of `Moduli L`, read in `ℂ` by the affine chart, is smooth on the open set where it is
finite. -/
theorem contMDiffOn_affineChart_coe (q : Fin 4 ↪ L) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) 𝓘(ℝ, ℂ) ∞
      (fun w : Moduli L ↦ OnePoint.affineChart ((w : (Fin 4 ↪ L) → OnePoint ℂ) q))
      {w | (w : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ OnePoint.infty} := by
  intro w hw
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨C, hC, -, hchart⟩ := exists_chartAt_eq w
  set e := C.moduliChart hC
  have hx : e w ∈ e.target ∩ {x | (e.symm x : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ OnePoint.infty} := by
    have hw' : w ∈ e.source := hchart ▸ mem_chart_source _ w
    refine ⟨e.map_source hw', ?_⟩
    rw [mem_ofPred_eq, e.left_inv hw']
    exact hw
  have hU := e.isOpen_inter_preimage_symm
    (s := {w : Moduli L | (w : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ OnePoint.infty})
    (isOpen_ne_fun (continuous_coe_apply q) continuous_const)
  rw [contMDiffAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt, extChartAt_coe_symm,
    extChartAt_coe, hchart]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id]
  exact ((C.contDiffOn_affineChart_moduliChart_symm hC q).contDiffAt
    (hU.mem_nhds hx)).contDiffWithinAt

/-- **The cross ratios are smooth coordinates near a point.** If the cross ratio `w q` of a point
`w` of `Moduli L` is finite, then `w' ↦ w' q`, read in `ℂ` by the affine chart, is smooth at
`w`. -/
theorem contMDiffAt_affineChart_coe {q : Fin 4 ↪ L} {w : Moduli L}
    (hw : (w : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ OnePoint.infty) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) 𝓘(ℝ, ℂ) ∞
      (fun w : Moduli L ↦ OnePoint.affineChart ((w : (Fin 4 ↪ L) → OnePoint ℂ) q)) w :=
  (contMDiffOn_affineChart_coe q).contMDiffAt
    ((isOpen_ne_fun (continuous_coe_apply q) continuous_const).mem_nhds hw)

/-- **The inverted chart of a cross ratio is the affine chart of another.** If `q'` is the
quadruple `q 2, q 1, q 0, q 3`, then the cross ratio of a point `w` of `Moduli L` at `q`, read in
the inverted chart `OnePoint.invChart`, is its cross ratio at `q'`, read in the affine chart:
exchanging the first and third labels inverts the cross ratio
(`apply_eq_inversion_smul_of_coe_eq_swap_first_third`). -/
theorem invChart_coe_eq_affineChart_coe (w : Moduli L) {q q' : Fin 4 ↪ L}
    (h : ⇑q' = ![q 2, q 1, q 0, q 3]) :
    OnePoint.invChart ((w : (Fin 4 ↪ L) → OnePoint ℂ) q) =
      OnePoint.affineChart ((w : (Fin 4 ↪ L) → OnePoint ℂ) q') := by
  rw [apply_eq_inversion_smul_of_coe_eq_swap_first_third (w := w) w.property h,
    OnePoint.affineChart_inversion_smul]

/-- **The cross ratios are smooth in the inverted chart.** For every quadruple `q` of labels, the
cross ratio `w ↦ w q` of `Moduli L`, read in `ℂ` by the inverted chart `OnePoint.invChart`, is
smooth on the open set where it is not `0`: there it is the cross ratio at `q 2, q 1, q 0, q 3`,
finite and read in the affine chart (`invChart_coe_eq_affineChart_coe`). -/
theorem contMDiffOn_invChart_coe (q : Fin 4 ↪ L) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) 𝓘(ℝ, ℂ) ∞
      (fun w : Moduli L ↦ OnePoint.invChart ((w : (Fin 4 ↪ L) → OnePoint ℂ) q))
      {w | (w : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ ((0 : ℂ) : OnePoint ℂ)} := by
  let q' : Fin 4 ↪ L := (Equiv.swap (0 : Fin 4) 2).toEmbedding.trans q
  have h : ⇑q' = ![q 2, q 1, q 0, q 3] := by
    simp only [q', Function.Embedding.coe_trans, Equiv.coe_toEmbedding, Fin.comp_swap_zero_two]
  refine ((contMDiffOn_affineChart_coe q').congr fun w _ ↦
    invChart_coe_eq_affineChart_coe w h).mono fun w hw ↦ ?_
  simp only [mem_ofPred_eq, apply_eq_inversion_smul_of_coe_eq_swap_first_third (w := w)
    w.property h, ne_eq, OnePoint.inversion_smul_eq_infty_iff] at hw ⊢
  exact hw

/-- **The cross ratios are smooth in the inverted chart near a point.** If the cross ratio `w q`
of a point `w` of `Moduli L` is not `0`, then `w' ↦ w' q`, read in `ℂ` by the inverted chart, is
smooth at `w`. -/
theorem contMDiffAt_invChart_coe {q : Fin 4 ↪ L} {w : Moduli L}
    (hw : (w : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ ((0 : ℂ) : OnePoint ℂ)) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) 𝓘(ℝ, ℂ) ∞
      (fun w : Moduli L ↦ OnePoint.invChart ((w : (Fin 4 ↪ L) → OnePoint ℂ) q)) w :=
  (contMDiffOn_invChart_coe q).contMDiffAt
    ((isOpen_ne_fun (continuous_coe_apply q) continuous_const).mem_nhds hw)

/-- **The cross ratios are smooth maps to the Riemann sphere.** For every quadruple `q` of labels,
the cross ratio `w ↦ w q` is a smooth map from `Moduli L` to `OnePoint ℂ`, with `OnePoint ℂ`
modelled on `𝓘(ℝ, ℂ)`: near a point where it is finite it is read in the affine chart
(`contMDiffAt_affineChart_coe`), and near a point where it is `∞` in the inverted chart
(`contMDiffAt_invChart_coe`). -/
theorem contMDiff_coe_apply (q : Fin 4 ↪ L) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) 𝓘(ℝ, ℂ) ∞
      (fun w : Moduli L ↦ (w : (Fin 4 ↪ L) → OnePoint ℂ) q) := by
  intro w
  let f : Moduli L → OnePoint ℂ := fun w ↦ (w : (Fin 4 ↪ L) → OnePoint ℂ) q
  rcases eq_or_ne (f w) OnePoint.infty with h | h
  · exact (OnePoint.contMDiffAt_iff_of_eq_infty h).2
      ⟨(continuous_coe_apply q).continuousAt, contMDiffAt_invChart_coe (by simp [f, h])⟩
  · exact (OnePoint.contMDiffAt_iff_of_ne_infty h).2
      ⟨(continuous_coe_apply q).continuousAt, contMDiffAt_affineChart_coe h⟩

/-- **The normalized coordinates are smooth maps to the Riemann sphere.** For a triple `t` of
labels and a label `i`, the normalized coordinate `normalizedCoords w t i` of the mark `i` with
respect to the marks of `t` is a smooth function of `w : Moduli L`, with values in `OnePoint ℂ`
modelled on `𝓘(ℝ, ℂ)`: it is constant if `i` is a label of `t`, and a cross ratio of `w`
otherwise (`contMDiff_coe_apply`). -/
theorem contMDiff_normalizedCoords (t : Fin 3 ↪ L) (i : L) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) 𝓘(ℝ, ℂ) ∞
      (fun w : Moduli L ↦ normalizedCoords w t i) := by
  by_cases hi : i ∈ range t
  · obtain ⟨k, rfl⟩ := hi
    simp only [normalizedCoords_apply_self]
    exact contMDiff_const
  · simp only [normalizedCoords_of_notMem _ hi]
    exact contMDiff_coe_apply _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Smooth maps into `Moduli L` are read on cross ratios, within a set.** A map `f` from a
manifold to `Moduli L` is `C^n` within a set `s` at `x`, for `n : ℕ∞`, if and only if it is
continuous within `s` at `x` and every cross ratio `y ↦ f y q` that is finite at `x`, read in `ℂ`
by the affine chart, is `C^n` within `s` at `x`. -/
theorem contMDiffWithinAt_iff_affineChart {n : ℕ∞} {f : M → Moduli L} {s : Set M} {x : M} :
    ContMDiffWithinAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) n f s x ↔
      ContinuousWithinAt f s x ∧
        ∀ q : Fin 4 ↪ L, (f x : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ OnePoint.infty →
          ContMDiffWithinAt I 𝓘(ℝ, ℂ) n
            (fun y ↦ OnePoint.affineChart ((f y : (Fin 4 ↪ L) → OnePoint ℂ) q)) s x := by
  refine ⟨fun hf ↦ ⟨hf.continuousWithinAt, fun q hq ↦ ?_⟩, fun ⟨hc, hq⟩ ↦ ?_⟩
  · exact ((contMDiffAt_affineChart_coe hq).of_le
      (by exact_mod_cast le_top)).comp_contMDiffWithinAt x hf
  obtain ⟨C, hC, -, hchart⟩ := exists_chartAt_eq (f x)
  have hfx : f x ∈ C.crossRatioChartSource hC :=
    TreeCurve.moduliChart_source_subset hC (hchart ▸ mem_chart_source _ (f x))
  refine contMDiffWithinAt_iff_target.2 ⟨hc, ?_⟩
  have h : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (f x) ∘ f =
      coordEquiv L ∘ fun y ↦ C.crossRatioChart hC (f y) := by
    ext1 y
    simp [hchart, TreeCurve.moduliChart_apply]
  rw [h]
  refine (coordEquiv L).contDiff.contMDiff.contMDiffAt.comp_contMDiffWithinAt x
    (contMDiffWithinAt_pi_module_iff.2 fun i ↦ ?_)
  simp only [TreeCurve.crossRatioChart_apply]
  exact hq _ ((TreeCurve.mem_crossRatioChartSource_iff hC).1 hfx _)

/-- **Smooth maps into `Moduli L` are read on cross ratios.** A map `f` from a manifold to
`Moduli L` is `C^n` at `x`, for `n : ℕ∞`, if and only if it is continuous at `x` and every cross
ratio `y ↦ f y q` that is finite at `x`, read in `ℂ` by the affine chart, is `C^n` at `x`: the
case `s = univ` of `contMDiffWithinAt_iff_affineChart`. -/
theorem contMDiffAt_iff_affineChart {n : ℕ∞} {f : M → Moduli L} {x : M} :
    ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) n f x ↔
      ContinuousAt f x ∧ ∀ q : Fin 4 ↪ L, (f x : (Fin 4 ↪ L) → OnePoint ℂ) q ≠ OnePoint.infty →
        ContMDiffAt I 𝓘(ℝ, ℂ) n
          (fun y ↦ OnePoint.affineChart ((f y : (Fin 4 ↪ L) → OnePoint ℂ) q)) x := by
  simp only [← contMDiffWithinAt_univ, ← continuousWithinAt_univ]
  exact contMDiffWithinAt_iff_affineChart

end Moduli

namespace TreeCurve

open scoped Moduli

variable {C : TreeCurve L} (hC : C.IsStable)

/-- The chart at the class of a stable tree belongs to the maximal atlas of `Moduli L`. -/
theorem moduliChart_mem_maximalAtlas :
    C.moduliChart hC ∈ IsManifold.maximalAtlas
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) ∞ (Moduli L) :=
  IsManifold.subset_maximalAtlas (Moduli.mem_atlas_iff.2 ⟨C, hC, rfl⟩)

/-- **Stratum coordinates and rescaled node cross ratios have a bijective differential.** For a
stable tree `C` and nonzero complex constants `c f` indexed by the flags of `C`, there is a map
`s` from `Moduli L` to a Euclidean space of real dimension `2 * Fintype.card L - 6` minus twice the
number of flags, smooth near the class `C.toModuli hC` (it collects the stratum coordinates of the
cross-ratio chart of `C`), such that `s` together with the node cross ratios
`w ↦ c f * w (coordQuad (.node _ f))`, read in `ℂ`, has a bijective differential at
`C.toModuli hC`: this map is the chart `C.moduliChart hC` followed by an injective real linear
map between spaces of the same dimension. -/
theorem exists_bijective_mfderiv_stratum_mul_nodeCrossRatio (c : C.Flag → ℂ)
    (hc : ∀ f, c f ≠ 0) :
    ∃ s : Moduli L → EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6 - 2 * Fintype.card C.Flag)),
      ∃ W ∈ 𝓝 (C.toModuli hC),
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6 - 2 * Fintype.card C.Flag))) ∞ s W ∧
        Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6 - 2 * Fintype.card C.Flag)) ×
            (C.Flag → ℂ))
          (fun w ↦ (s w, fun f ↦ c f * OnePoint.affineChart
            ((w : (Fin 4 ↪ L) → OnePoint ℂ) ((C.chartLabels hC).coordQuad (.node _ f)))))
          (C.toModuli hC)) := by
  set l := C.chartLabels hC
  set e := C.moduliChart hC
  have he := moduliChart_mem_maximalAtlas hC
  have he1 := IsManifold.maximalAtlas_subset_of_le (m := 1) (by simp) he
  have hmem := toModuli_mem_moduliChart_source hC
  -- The stratum coordinates, counted, are a real vector space of the dimension of the target.
  have := Fintype.ofFinite l.StratumIndex
  have hcard : Nat.card l.StratumIndex + Fintype.card C.Flag = Fintype.card L - 3 := by
    rw [← l.natCard_coordIndex, Nat.card_congr (ChartLabels.CoordIndex.equivSum l), Nat.card_sum,
      Nat.card_eq_fintype_card (α := C.Flag)]
  have hrank : Module.finrank ℝ (l.StratumIndex → ℂ) =
      Module.finrank ℝ
        (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6 - 2 * Fintype.card C.Flag))) := by
    rw [Module.finrank_pi_fintype, finrank_euclideanSpace_fin]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  -- The real linear map that sends the coordinates of the cross-ratio chart to the map of the
  -- statement: the stratum coordinates, sent to the Euclidean space, and the rescaled node
  -- coordinates.
  let B := ContinuousLinearEquiv.ofFinrankEq hrank
  let Φ : (Fin (Fintype.card L - 3) → ℂ) →L[ℝ]
      EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6 - 2 * Fintype.card C.Flag)) × (C.Flag → ℂ) :=
    ((B : (l.StratumIndex → ℂ) →L[ℝ] _).comp (ContinuousLinearMap.pi fun i ↦
        ContinuousLinearMap.proj (l.coordIndexEquiv (.stratum i)))).prod
      (ContinuousLinearMap.pi fun f ↦
        c f • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℂ) (l.coordIndexEquiv (.node _ f)))
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    simp only [Φ, B, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_pi', ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe,
      smul_apply, smul_eq_mul, Prod.mk_eq_zero, EmbeddingLike.map_eq_zero_iff,
      funext_iff, Pi.zero_apply, mul_eq_zero, hc, false_or] at hx
    ext j
    obtain ⟨k, rfl⟩ := l.coordIndexEquiv.surjective j
    cases k with
    | stratum i => exact hx.1 i
    | node f => exact hx.2 f
  have hΦ : Function.Bijective Φ := by
    refine ⟨hΦ_inj, LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_ |>.1 hΦ_inj⟩
    simp only [Module.finrank_prod, Module.finrank_pi_fintype, finrank_euclideanSpace_fin,
      Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      Fintype.card_fin]
    rw [Nat.card_eq_fintype_card] at hcard
    omega
  -- The map of the statement is the chart followed by a real linear map.
  let h := Φ.comp (Moduli.coordEquiv L).symm.toContinuousLinearMap
  have hF : (fun w ↦ ((h (e w)).1, fun f ↦ c f * OnePoint.affineChart
      ((w : (Fin 4 ↪ L) → OnePoint ℂ) (l.coordQuad (.node _ f))))) = h ∘ e := by
    ext1 w
    simp [h, Φ, e, moduliChart_apply, l]
  refine ⟨fun w ↦ (h (e w)).1, e.source, e.open_source.mem_nhds hmem, ?_, ?_⟩
  · exact ((ContinuousLinearMap.fst ℝ _ _).comp h).contMDiff.comp_contMDiffOn
      (contMDiffOn_of_mem_maximalAtlas he)
  rw [TauCeti.mfderiv_eq_fderiv_comp_of_eqOn (h := h) he1 (fun w _ ↦ congrFun hF w) hmem,
    h.fderiv, ContinuousLinearMap.coe_comp]
  exact (hΦ.comp (Moduli.coordEquiv L).symm.bijective).comp
    (TauCeti.isInvertible_mfderiv_chart he1 hmem).bijective

end TreeCurve

variable {L' : Type*} [Fintype L']

open scoped Moduli in
/-- **Forgetting marks is smooth.** For an embedding of labels `e : L' ↪ L`, the map
`forget e h : Moduli L → Moduli L'` is smooth: every cross ratio of its value is a cross ratio
of its argument (`forget_apply`), and these are smooth coordinates where they are finite. -/
theorem contMDiff_forget (e : L' ↪ L) (h : 3 ≤ Fintype.card L') :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L' - 6))) ∞ (forget e h) := fun w ↦
  Moduli.contMDiffAt_iff_affineChart.2 ⟨(continuous_forget e h).continuousAt, fun q hq ↦ by
    simp only [forget_apply] at hq ⊢
    exact Moduli.contMDiffAt_affineChart_coe hq⟩

open scoped Moduli in
/-- **Relabelling is smooth.** For a bijection of labels `σ : L' ≃ L`, the relabelling
`forgetHomeomorph σ h : Moduli L ≃ₜ Moduli L'` is smooth; it is `forget` along the embedding
`σ.toEmbedding` (`contMDiff_forget`). -/
theorem contMDiff_forgetHomeomorph (σ : L' ≃ L) (h : 3 ≤ Fintype.card L') :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L' - 6))) ∞ (forgetHomeomorph σ h) := by
  rw [show ⇑(forgetHomeomorph σ h) = forget σ.toEmbedding h from
    funext (forgetHomeomorph_apply σ h)]
  exact contMDiff_forget σ.toEmbedding h

end StableCurve

end SymplecticGeometry

end
