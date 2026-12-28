/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Remark.Coords
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.AffineChart
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Cluster
import SymplecticGeometry.Topology.Separation.Hausdorff

/-!
# Moving marks along the universal curve: smoothness and continuity

The labels are `K ⊕ M`, and `remarkBase`, `remarkMove` and the positions are those of
`Smooth/Remark/Basic.lean`; the coordinates `remarkCoords`, `remarkMoveCoords` and the open set
`remarkChartSet` are those of `Smooth/Remark/Coords.lean`.

The coordinates `remarkCoords` are smooth functions of the pair (`contMDiff_remarkCoords`):
normalized coordinates of the base point and of the points of the smooth locus, whose inclusion
into `Moduli (Option (K ⊕ M))` is smooth. Near a position, the first three coordinates of a
quadruple stay distinct for the same `s`, so each cross ratio of `remarkBase` is there the cross
ratio of four smooth maps, continuous, and smooth in the affine chart where it is finite. Hence
`remarkBase` is smooth on the positions (`contMDiffOn_remarkBase`), with no condition of
stability.

The same holds for `remarkMove`, with the coordinates `remarkMoveCoords`
(`contMDiff_remarkMoveCoords`). Read on the smooth locus, `remarkMoveLift h p x` is
`remarkMove h p x` where that is off the node locus, which holds at the positions in
`remarkChartSet h τ` (`coe_remarkMoveLift`). There it is smooth in the pair and the point
(`contMDiffOn_remarkMoveLift`). In the product chart for the triple `t` of the image of a point,
the first coordinate is that of `remarkBase` (`proj_remarkMove`), and the normalized coordinates of
the image with respect to the marks of `t` are, nearby, cross ratios of the smooth coordinates
`remarkMoveCoords s` for an `s` in which the marks of `t` have distinct coordinates. These cross
ratios keep the image in the source of that chart nearby, which gives continuity, and read off its
fibre coordinate there, which gives smoothness.

Through the nodes, `remarkMove` is continuous at every position, in the pair and the point of the
fibre (`continuousOn_remarkMove`). For every quadruple, its cross ratio is the extended cross ratio
of coordinates that are injective away from one position (`exists_injOn_remarkMoveCoords`,
`coe_remarkMove_apply_eq_crossRatioExtend`), which is continuous at such a quadruple
(`OnePoint.continuousAt_crossRatioExtend`). The coordinates are continuous on all of
`Moduli (Option (K ⊕ M))`, nodes included (`continuous_remarkMoveCoords`).

## Main definitions

* `SymplecticGeometry.StableCurve.remarkMoveLift`: `remarkMove` read on the smooth locus of the
  universal curve.

## Main results

* `SymplecticGeometry.StableCurve.contMDiffOn_remarkBase`: `remarkBase` is smooth on the
  positions.
* `SymplecticGeometry.StableCurve.coe_remarkMoveLift`,
  `SymplecticGeometry.StableCurve.contMDiffOn_remarkMoveLift`: at the positions in
  `remarkChartSet h τ`, the lift is `remarkMove`, and it is smooth in the pair and the point.
* `SymplecticGeometry.StableCurve.exists_isOpen_contMDiffOn_remark`: an open set around a base
  point with its own marks, at whose positions the tree with moved marks is stable, `remarkBase`
  is smooth, and the lift is `remarkMove` and smooth.
* `SymplecticGeometry.StableCurve.continuousOn_remarkMove`: `remarkMove` is continuous in the
  position and the point of the fibre, nodes included.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

/-! ### Smoothness of `remarkBase` -/

section SmoothRemark

open TreeCurve Filter Topology
open scoped Manifold ContDiff Moduli

variable {K M : Type*} [Fintype K] [Fintype M] [Fact (3 ≤ Fintype.card (K ⊕ M))]

/-- **The coordinates `remarkCoords` are smooth.** For three labels `s` and a label `l`, the
coordinate `remarkCoords s p l` is a smooth function of the pair `p`, with values in `OnePoint ℂ`
modelled on `𝓘(ℝ, ℂ)`: for a mark `inl k` it is a normalized coordinate of the base point
(`Moduli.contMDiff_normalizedCoords`), and for a mark `inr j` a normalized coordinate of the point
`p.2 j` of the smooth locus, whose inclusion into `Moduli (Option (K ⊕ M))` is smooth
(`contMDiff_subtypeVal_curveSmoothLocus`). -/
theorem contMDiff_remarkCoords (s : Fin 3 ↪ K ⊕ M) (l : K ⊕ M) :
    ContMDiff (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
        (ModelWithCorners.pi fun _ : M ↦
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℂ) ∞ fun p ↦ remarkCoords s p l := by
  rcases l with k | j
  · simp only [remarkCoords_inl]
    exact (Moduli.contMDiff_normalizedCoords s (.inl k)).comp contMDiff_fst
  · simp only [remarkCoords_inr]
    exact (Moduli.contMDiff_normalizedCoords (s.trans .some) none).comp
      ((contMDiff_subtypeVal_curveSmoothLocus (K ⊕ M)).comp
        ((contMDiff_apply (i := j)).comp contMDiff_snd))

/-- **The coordinates `remarkMoveCoords` are smooth.** For three labels `s` and a label `l` of
`Option (K ⊕ M)`, the coordinate `remarkMoveCoords s p x l` is a smooth function of the pair `p`
and the point `x` of the smooth locus of the universal curve: for the extra mark `none` it is a
normalized coordinate of `x`, and for a mark `some l` it is `remarkCoords s p l`
(`contMDiff_remarkCoords`). -/
theorem contMDiff_remarkMoveCoords (s : Fin 3 ↪ K ⊕ M) (l : Option (K ⊕ M)) :
    ContMDiff ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
        (ModelWithCorners.pi fun _ : M ↦
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))).prod
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, ℂ) ∞ fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
        curveSmoothLocus (K ⊕ M) ↦ remarkMoveCoords s z.1 (z.2 : Moduli (Option (K ⊕ M))) l := by
  rcases l with _ | l
  · simp only [remarkMoveCoords_none]
    exact (Moduli.contMDiff_normalizedCoords (s.trans .some) none).comp
      ((contMDiff_subtypeVal_curveSmoothLocus (K ⊕ M)).comp contMDiff_snd)
  · simp only [remarkMoveCoords_some]
    exact (contMDiff_remarkCoords s l).comp contMDiff_fst

variable [DecidableEq K] [DecidableEq M] {h : 3 ≤ Fintype.card (K ⊕ M)}

/-- Near a position `p₀`, within the positions, a cross ratio of `remarkBase` is the cross ratio
of the coordinates `remarkCoords s` for an `s` in which the first three are distinct at `p₀`. -/
private theorem exists_eventuallyEq_remarkBase_apply
    {p₀ : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))} (hp₀ : p₀ ∈ remarkPositions h)
    (q : Fin 4 ↪ K ⊕ M) :
    ∃ s : Fin 3 ↪ K ⊕ M, (remarkCoords s p₀ (q 0) ≠ remarkCoords s p₀ (q 1) ∧
      remarkCoords s p₀ (q 0) ≠ remarkCoords s p₀ (q 2) ∧
      remarkCoords s p₀ (q 1) ≠ remarkCoords s p₀ (q 2)) ∧
      (fun p ↦ (remarkBase h p : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) q) =ᶠ[𝓝[remarkPositions h] p₀]
        fun p ↦ OnePoint.crossRatio (remarkCoords s p (q 0)) (remarkCoords s p (q 1))
          (remarkCoords s p (q 2)) (remarkCoords s p (q 3)) := by
  obtain ⟨s, hs⟩ := exists_remarkCoords_pairwise_ne hp₀ q
  have hc (l : K ⊕ M) : Continuous fun p ↦ remarkCoords s p l :=
    (contMDiff_remarkCoords s l).continuous
  have hne : ∀ᶠ p in 𝓝 p₀, remarkCoords s p (q 0) ≠ remarkCoords s p (q 1) ∧
      remarkCoords s p (q 0) ≠ remarkCoords s p (q 2) ∧
      remarkCoords s p (q 1) ≠ remarkCoords s p (q 2) :=
    ((isOpen_ne_fun (hc _) (hc _)).inter ((isOpen_ne_fun (hc _) (hc _)).inter
      (isOpen_ne_fun (hc _) (hc _)))).mem_nhds hs
  refine ⟨s, hs, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with p hp hpos
  exact coe_remarkBase_apply_eq_crossRatio_remarkCoords hpos q hp.1 hp.2.1 hp.2.2

/-- **`remarkBase` is smooth on the positions.** The map `remarkBase h` is smooth on
`remarkPositions h`, from the product of the model of `Moduli (K ⊕ M)` with the product model of
the families of points of the smooth locus of the universal curve, to the model of
`Moduli (K ⊕ M)`. Near a position, each cross ratio of `remarkBase` is the cross ratio of four
smooth coordinates `remarkCoords s` (`coe_remarkBase_apply_eq_crossRatio_remarkCoords`), the
first three of them distinct, so it is continuous, and smooth in the affine chart where it is
finite; this is enough by `Moduli.contMDiffWithinAt_iff_affineChart`. No stability of the tree
with moved marks is needed, so this holds on every subset of the positions, such as their
intersection with `remarkChartSet h t`. -/
theorem contMDiffOn_remarkBase :
    ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
        (ModelWithCorners.pi fun _ : M ↦
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞ (remarkBase h)
      (remarkPositions h) := by
  intro p₀ hp₀
  have hc (s : Fin 3 ↪ K ⊕ M) (l : K ⊕ M) : Continuous fun p ↦ remarkCoords s p l :=
    (contMDiff_remarkCoords s l).continuous
  refine Moduli.contMDiffWithinAt_iff_affineChart.2 ⟨?_, fun q hq ↦ ?_⟩
  · refine Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2
      (continuousWithinAt_pi.2 fun q ↦ ?_)
    obtain ⟨s, ⟨h01, h02, h12⟩, hs⟩ := exists_eventuallyEq_remarkBase_apply hp₀ q
    exact ((hc s _).continuousAt.crossRatio (hc s _).continuousAt (hc s _).continuousAt
      (hc s _).continuousAt h01 h02 h12).continuousWithinAt.congr_of_eventuallyEq hs
      (hs.self_of_nhdsWithin hp₀)
  · obtain ⟨s, -, hs⟩ := exists_eventuallyEq_remarkBase_apply hp₀ q
    have h₀ : (remarkBase h p₀ : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) q = _ :=
      hs.self_of_nhdsWithin hp₀
    rw [h₀] at hq
    exact (OnePoint.contMDiffAt_affineChart_crossRatio hq (contMDiff_remarkCoords s _).contMDiffAt
      (contMDiff_remarkCoords s _).contMDiffAt (contMDiff_remarkCoords s _).contMDiffAt
      (contMDiff_remarkCoords s _).contMDiffAt).contMDiffWithinAt.congr_of_eventuallyEq
      (hs.fun_comp OnePoint.affineChart) (congrArg OnePoint.affineChart h₀)

end SmoothRemark

/-! ### `remarkMove` on the smooth locus and its smoothness -/

section SmoothRemarkMove

open TreeCurve Filter Topology
open scoped Manifold ContDiff Moduli

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

variable (h : 3 ≤ Fintype.card (K ⊕ M)) in
/-- **`remarkMove` on the smooth locus.** The map `remarkMove h p`, read on the smooth locus of the
universal curve: a point `x` goes to `remarkMove h p x` where that is off `nodeLocus`, and stays
where it is otherwise. At a position in `remarkChartSet h τ` and a point over its base point, it is
`remarkMove` (`coe_remarkMoveLift`). -/
def remarkMoveLift (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M)))
    (x : curveSmoothLocus (K ⊕ M)) : curveSmoothLocus (K ⊕ M) :=
  Subtype.mkD (remarkMove h p x) x

variable (h : 3 ≤ Fintype.card (K ⊕ M)) in
/-- The definition of `remarkMoveLift`. -/
theorem remarkMoveLift_def (p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M)))
    (x : curveSmoothLocus (K ⊕ M)) : remarkMoveLift h p x = Subtype.mkD (remarkMove h p x) x :=
  (rfl)

variable {h : 3 ≤ Fintype.card (K ⊕ M)}

/-- **The lift is `remarkMove` near the marks.** At a position `p` in `remarkChartSet h τ` and a
point `x` of the smooth locus over `p.1`, the lift `remarkMoveLift h p x` is `remarkMove h p x`:
there the tree with moved marks is stable, so `remarkMove h p` keeps the smooth locus. -/
theorem coe_remarkMoveLift {τ : M → Fin 3 ↪ K ⊕ M}
    {p : Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))}
    (hp : p ∈ remarkChartSet h τ ∩ remarkPositions h) {x : curveSmoothLocus (K ⊕ M)}
    (hx : proj h x = p.1) :
    (remarkMoveLift h p x : Moduli (Option (K ⊕ M))) = remarkMove h p x := by
  obtain ⟨C, hC, hb⟩ := exists_toModuli_eq p.1
  rw [remarkMoveLift_def]
  exact Subtype.coe_mkD_of_pos (Set.mem_compl ((remarkMove_mem_nodeLocus_iff hp.2 hC hb
    (isStable_remarkTree_of_mem_remarkChartSet hp.2 hp.1 hC hb) hx).not.2 x.property)) x

/-- **`remarkMove` is smooth off the nodes.** The map `((p, x) ↦ remarkMoveLift h p x)` is smooth
on the pairs of a position `p` in `remarkChartSet h τ` and a point `x` of the smooth locus over
`p.1`, from the product of the model of the pairs (that of `contMDiffOn_remarkBase`) with the model
of the smooth locus, to the model of the smooth locus. In the product chart at the image of a
point, the first coordinate is that of `remarkBase h p` (`proj_remarkMove`), smooth by
`contMDiffOn_remarkBase`, and the fibre coordinate is, nearby, a cross ratio of the smooth
coordinates `remarkMoveCoords s` (`coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords`), for
three labels `s` in which the marks of the chart have distinct coordinates. The same cross ratios
show that the image stays in the source of the chart, so that
`contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart` applies. -/
theorem contMDiffOn_remarkMoveLift [Fact (3 ≤ Fintype.card (K ⊕ M))]
    (τ : M → Fin 3 ↪ K ⊕ M) :
    ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
        (ModelWithCorners.pi fun _ : M ↦
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))).prod
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) × curveSmoothLocus (K ⊕ M) ↦
        remarkMoveLift h z.1 z.2)
      {z | z.1 ∈ remarkChartSet h τ ∩ remarkPositions h ∧ proj h z.2 = z.1.1} := by
  intro z₀ hz₀
  set S := {z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) × curveSmoothLocus (K ⊕ M) |
    z.1 ∈ remarkChartSet h τ ∩ remarkPositions h ∧ proj h z.2 = z.1.1}
  set f := fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
    curveSmoothLocus (K ⊕ M) ↦ remarkMoveLift h z.1 z.2
  have hfS (z) (hz : z ∈ S) : (f z : Moduli (Option (K ⊕ M))) = remarkMove h z.1 z.2 :=
    coe_remarkMoveLift hz.1 hz.2
  set t := curveSmoothLocusTriple (f z₀)
  have hsrc := mem_fibreCoordChart_curveSmoothLocusTriple_source (f z₀)
  -- Three labels `s` in which the marks of `t` have distinct coordinates at `z₀`.
  obtain ⟨s, hs⟩ := exists_injective_remarkCoords hz₀.1.2 t
  -- The coordinates and the cross ratios with the marks of `t`.
  set c := fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
    curveSmoothLocus (K ⊕ M) ↦ remarkMoveCoords s z.1 (z.2 : Moduli (Option (K ⊕ M)))
  have hc := contMDiff_remarkMoveCoords s
  set G := fun z l ↦ OnePoint.crossRatio (c z (some (t 0))) (c z (some (t 1)))
    (c z (some (t 2))) (c z l)
  have hs' : Function.Injective fun k ↦ c z₀ (some (t k)) := by
    simpa only [c, remarkMoveCoords_some] using hs
  obtain ⟨hs01, hs02, hs12⟩ := Fin.injective_three_iff.1 hs'
  have hG (l : Option (K ⊕ M)) : ContinuousAt (fun z ↦ G z l) z₀ :=
    (hc _).continuous.continuousAt.crossRatio (hc _).continuous.continuousAt
      (hc _).continuous.continuousAt (hc _).continuous.continuousAt hs01 hs02 hs12
  have hne : ∀ᶠ z in 𝓝 z₀, Function.Injective fun k ↦ c z (some (t k)) := by
    have hcc (l : Option (K ⊕ M)) : Continuous fun z ↦ c z l := (hc l).continuous
    filter_upwards [((isOpen_ne_fun (hcc (some (t 0))) (hcc (some (t 1)))).inter
      ((isOpen_ne_fun (hcc (some (t 0))) (hcc (some (t 2)))).inter
        (isOpen_ne_fun (hcc (some (t 1))) (hcc (some (t 2)))))).mem_nhds (x := z₀)
        ⟨hs01, hs02, hs12⟩] with z hz
    exact Fin.injective_three_iff.2 hz
  -- Near `z₀`, within `S`, the normalized coordinates of the image are the cross ratios `G`.
  have hnc : ∀ᶠ z in 𝓝[S] z₀, ∀ l, normalizedCoords
      ((f z : Moduli (Option (K ⊕ M))) : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ)
        (t.trans .some) l = G z l := by
    filter_upwards [nhdsWithin_le_nhds hne, self_mem_nhdsWithin] with z hz hzS l
    rw [hfS z hzS]
    refine normalizedCoords_eq_crossRatio (f := c z) (t := t.trans .some) hz (fun i hi ↦ ?_) l
    exact coe_remarkMove_apply_eq_crossRatio_remarkMoveCoords hzS.1.2 hzS.2 _
      (hz.ne (by decide : (0 : Fin 3) ≠ 1)) (hz.ne (by decide : (0 : Fin 3) ≠ 2))
      (hz.ne (by decide : (1 : Fin 3) ≠ 2))
  have hnc₀ := hnc.self_of_nhdsWithin hz₀
  obtain ⟨huniq, hfin⟩ := (mem_fibreCoordChart_source_iff h t).1 hsrc
  rw [(normalizedCoords_trans_some_none _ t).symm.trans (hnc₀ none)] at hfin
  rw [uniqueCoordLocus_def, mem_ofPred_eq] at huniq
  simp only [hnc₀] at huniq
  have hsub : ∀ᶠ z in 𝓝 z₀, ∀ i : K ⊕ M, G z₀ (some i) ≠ G z₀ none →
      G z (some i) ≠ G z none :=
    eventually_all.2 fun i ↦ by
      by_cases hi : G z₀ (some i) = G z₀ none
      · exact Eventually.of_forall fun _ h ↦ absurd hi h
      · filter_upwards [((hG (some i)).prodMk (hG none)).eventually
          ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hi)] with z hz
        exact fun _ ↦ hz
  -- Near `z₀`, within `S`, the image lies in the source of the chart for `t`, where the chart
  -- reads it as `remarkBase` and the cross ratio `G` of the extra mark.
  have hmem : ∀ᶠ z in 𝓝[S] z₀, (f z : Moduli (Option (K ⊕ M))) ∈ (fibreCoordChart h t).source := by
    filter_upwards [hnc, nhdsWithin_le_nhds hsub,
      nhdsWithin_le_nhds ((hG none).eventually_ne hfin)] with z hz hz1 hz2
    refine (mem_fibreCoordChart_source_iff h t).2
      ⟨?_, by rwa [(normalizedCoords_trans_some_none _ t).symm.trans (hz none)]⟩
    rw [uniqueCoordLocus_def, mem_ofPred_eq]
    simp only [hz]
    exact huniq.anti fun i hi ↦ by_contra fun hne ↦ hz1 i hne hi
  have hchart : ∀ᶠ z in 𝓝[S] z₀, fibreCoordChart h t (f z) =
      (remarkBase h z.1, OnePoint.affineChart (G z none)) := by
    filter_upwards [hnc, self_mem_nhdsWithin] with z hz hzS
    rw [fibreCoordChart_apply, (normalizedCoords_trans_some_none _ t).symm.trans (hz none),
      hfS z hzS, proj_remarkMove hzS.1.2 hzS.2]
  have hB : ContMDiffWithinAt ((𝓘(ℝ, EuclideanSpace ℝ
      (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod (ModelWithCorners.pi fun _ : M ↦
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))).prod
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞
      (fun z ↦ remarkBase h z.1) S z₀ :=
    (contMDiffOn_remarkBase.comp contMDiff_fst.contMDiffOn fun z (hz : z ∈ S) ↦ hz.1.2) z₀ hz₀
  have hA := OnePoint.contMDiffAt_affineChart_crossRatio hfin (hc _).contMDiffAt
    (hc _).contMDiffAt (hc _).contMDiffAt (hc _).contMDiffAt
  -- In the chart for `t`, the image reads as the smooth pair of `remarkBase` and `G`.
  have hchart₀ := hchart.self_of_nhdsWithin hz₀
  exact contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart hmem
    (hB.congr_of_eventuallyEq
      (hchart.mono fun z hz ↦ by dsimp only; rw [← fst_fibreCoordChart h t, hz])
      (by rw [← fst_fibreCoordChart h t, hchart₀]))
    (hA.contMDiffWithinAt.congr_of_eventuallyEq (hchart.mono fun z hz ↦ by dsimp only; rw [hz])
      (by rw [hchart₀]))

variable (h) in
/-- **Moving the marks near a base point is smooth off the nodes.** For every
`b₀ : Moduli (K ⊕ M)` there is an open set `U` of pairs `(b, y)` that contains `b₀` with the
values at `b₀` of the sections of the marks `inr j`, such that, at the positions in `U`:
* for every stable tree `C` that represents `b`, the tree with the marks moved to `(b, y)` is
  stable, so `remarkMove_eq_fiberHomeomorph`, `remarkFiberHomeomorph` and
  `remarkMove_mem_nodeLocus_iff` apply there;
* `remarkBase h` is smooth on them;
* for `x` in the smooth locus over `b`, `remarkMoveLift h (b, y) x` is `remarkMove h (b, y) x`;
* `((b, y), x) ↦ remarkMoveLift h (b, y) x` is smooth on the pairs with `x` over `b`.

The set is `remarkChartSet h t` for triples `t` given by
`exists_mem_remarkChartSet_markSection`. -/
theorem exists_isOpen_contMDiffOn_remark [Fact (3 ≤ Fintype.card (K ⊕ M))]
    (b₀ : Moduli (K ⊕ M)) :
    ∃ U : Set (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))), IsOpen U ∧
      (b₀, fun j ↦ markSectionSmoothLocus (.inr j) b₀) ∈ U ∧
      (∀ p (hp : p ∈ U ∩ remarkPositions h) {C : TreeCurve (K ⊕ M)} (hC : C.IsStable)
        (hb : C.toModuli hC = p.1), (remarkTree hC hp.2 hb).IsStable) ∧
      ContMDiffOn (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
          (ModelWithCorners.pi fun _ : M ↦
            𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞ (remarkBase h)
        (U ∩ remarkPositions h) ∧
      (∀ p ∈ U ∩ remarkPositions h, ∀ x : curveSmoothLocus (K ⊕ M), proj h x = p.1 →
        (remarkMoveLift h p x : Moduli (Option (K ⊕ M))) = remarkMove h p x) ∧
      ContMDiffOn ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod
          (ModelWithCorners.pi fun _ : M ↦
            𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ))).prod
            (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)) ∞
        (fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) × curveSmoothLocus (K ⊕ M) ↦
          remarkMoveLift h z.1 z.2)
        {z | z.1 ∈ U ∩ remarkPositions h ∧ proj h z.2 = z.1.1} := by
  obtain ⟨t, ht⟩ := exists_mem_remarkChartSet_markSection h b₀
  exact ⟨remarkChartSet h t, isOpen_remarkChartSet t, ht,
    fun _ hp _ hC hb ↦ isStable_remarkTree_of_mem_remarkChartSet hp.2 hp.1 hC hb,
    contMDiffOn_remarkBase.mono Set.inter_subset_right, fun _ hp _ hx ↦ coe_remarkMoveLift hp hx,
    contMDiffOn_remarkMoveLift t⟩

end SmoothRemarkMove

/-! ### Continuity of `remarkMove` through the nodes -/

section ContinuousRemarkMove

open TreeCurve Filter Topology

variable {K M : Type*} [Fintype K] [Fintype M]

/-- **The coordinates `remarkMoveCoords` are continuous.** For three labels `s` and a label `l` of
`Option (K ⊕ M)`, the coordinate `remarkMoveCoords s p w l` is a continuous function of the pair
`p` and of the point `w` of `Moduli (Option (K ⊕ M))`, nodes included: each is a normalized
coordinate (`Moduli.continuous_normalizedCoords_apply`) of `w`, of the base point `p.1` or of a
point `p.2 j`. -/
theorem continuous_remarkMoveCoords (s : Fin 3 ↪ K ⊕ M) (l : Option (K ⊕ M)) :
    Continuous fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
      Moduli (Option (K ⊕ M)) ↦ remarkMoveCoords s z.1 z.2 l := by
  rcases l with _ | k | j
  · simp only [remarkMoveCoords_none]
    exact (Moduli.continuous_normalizedCoords_apply (s.trans .some) none).comp continuous_snd
  · simp only [remarkMoveCoords_some, remarkCoords_inl]
    exact (Moduli.continuous_normalizedCoords_apply s (.inl k)).comp
      (continuous_fst.comp continuous_fst)
  · simp only [remarkMoveCoords_some, remarkCoords_inr]
    refine (Moduli.continuous_normalizedCoords_apply (s.trans .some) none).comp
      (f := fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
        Moduli (Option (K ⊕ M)) ↦
          ((z.1.2 j : curveSmoothLocus (K ⊕ M)) : Moduli (Option (K ⊕ M)))) ?_
    fun_prop

variable [DecidableEq K] [DecidableEq M] {h : 3 ≤ Fintype.card (K ⊕ M)}

/-- **`remarkMove` is continuous through the nodes.** The map `((p, w) ↦ remarkMove h p w)` is
continuous on the pairs of a position `p` and a point `w` of `Moduli (Option (K ⊕ M))` over
`p.1`, nodes of the fibre included. Each cross ratio of `remarkMove h p w` is, near such a pair,
the extended cross ratio of four coordinates `remarkMoveCoords s` that are continuous in `(p, w)`
(`coe_remarkMove_apply_eq_crossRatioExtend`, `continuous_remarkMoveCoords`), injective away from
one position (`exists_injOn_remarkMoveCoords`); the extended cross ratio is continuous at such a
quadruple (`OnePoint.continuousAt_crossRatioExtend`), also where the extra mark sits at a node
or a mark. No stability of the tree with moved marks is needed. -/
theorem continuousOn_remarkMove :
    ContinuousOn (fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
        Moduli (Option (K ⊕ M)) ↦ remarkMove h z.1 z.2)
      {z | z.1 ∈ remarkPositions h ∧ proj h z.2 = z.1.1} := by
  intro z₀ hz₀
  refine Topology.IsInducing.subtypeVal.continuousWithinAt_iff.2
    (continuousWithinAt_pi.2 fun q ↦ ?_)
  obtain ⟨s, k, hinj⟩ := exists_injOn_remarkMoveCoords hz₀.1 hz₀.2 q
  have hF : Continuous fun z : (Moduli (K ⊕ M) × (M → curveSmoothLocus (K ⊕ M))) ×
      Moduli (Option (K ⊕ M)) ↦ fun m ↦ remarkMoveCoords s z.1 z.2 (q m) :=
    continuous_pi fun m ↦ continuous_remarkMoveCoords s (q m)
  -- Near `z₀`, the coordinates stay injective away from `k`, and the cross ratio of
  -- `remarkMove` at `q` is their extended cross ratio.
  have heq : (fun z ↦ OnePoint.crossRatioExtend fun m ↦ remarkMoveCoords s z.1 z.2 (q m)) =ᶠ[
      𝓝[{z | z.1 ∈ remarkPositions h ∧ proj h z.2 = z.1.1}] z₀]
      fun z ↦ (remarkMove h z.1 z.2 : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) q := by
    filter_upwards [nhdsWithin_le_nhds (hF.continuousAt.eventually
      (hinj.eventually_injOn (toFinite _))), self_mem_nhdsWithin] with z hz hzS
    exact (coe_remarkMove_apply_eq_crossRatioExtend hzS.1 hzS.2 q hz).symm
  exact ((OnePoint.continuousAt_crossRatioExtend hinj).comp
    hF.continuousAt).continuousWithinAt.congr_of_eventuallyEq heq.symm
    (coe_remarkMove_apply_eq_crossRatioExtend hz₀.1 hz₀.2 q hinj)

end ContinuousRemarkMove

end SymplecticGeometry.StableCurve

end
