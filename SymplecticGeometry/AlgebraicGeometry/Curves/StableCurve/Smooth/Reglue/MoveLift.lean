/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Separated
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.UniversalCurve
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffNodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffThick
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Proj
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Smooth

/-!
# The regluing with an extra point, read on the smooth locus

The regluing with an extra point `TreeCurve.reglueMove` (`Smooth/Reglue/Basic.lean`) takes values
in `Moduli (Option (K ⊕ M))`. This file reads it on the smooth locus `curveSmoothLocus (K ⊕ M)` of
the universal curve: `TreeCurve.reglueMoveLift C hC y Z d σ τ x v w` is the regluing where that is
off the node locus, and a fixed point `d` of the smooth locus elsewhere, as `remarkMoveLift`
(`Smooth/Remark/Smooth.lean`) reads `remarkMove`.

Where the regluing is off the node locus, the lift, read in `Moduli (Option (K ⊕ M))`, is the
regluing (`TreeCurve.coe_reglueMoveLift_of_notMem_nodeLocus`). Under separated coordinates, this
holds for `((σ, τ), x)` near `((0, 0), x₀)` at every nonzero point of the plumbed domain that is at
no node that stays (`TreeCurve.eventually_coe_reglueMoveLift`), by
`TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain`
(`Smooth/Reglue/OffNodeLocus.lean`). The choice of `d` matters only off that set.

For fixed node positions `σ` and gluing parameters `τ`, the lift is smooth in the coordinates
`x` of the moved marks and `w` of the point, on that set and for `((σ, τ), x)` in an open set
that contains `((0, 0), x₀)`, in the product charts of the smooth locus
(`TreeCurve.exists_isOpen_contMDiffOn_reglueMoveLift`). The argument is that of
`contMDiffOn_remarkMoveLift` (`Smooth/Remark/Smooth.lean`): take the product chart
`fibreCoordChart` for the triple `t` of the image of a point. Its first coordinate is the base
point of the lift, which is the regluing `TreeCurve.reglueBase`
(`TreeCurve.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain`), smooth in `x` by
`TreeCurve.eventually_contMDiffAt_reglueBase`. The cross ratios of the lift are
`TreeCurve.reglueMoveCrossRatios`
(`TreeCurve.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain`), so its fibre
coordinate is the affine reading of one of them, smooth by
`TreeCurve.contDiffAt_affineChart_reglueMoveCrossRatios`. That cross ratio is finite, so its
denominator does not vanish and it is continuous (`TreeCurve.continuousAt_reglueMoveCrossRatios`);
with the continuity of the base point, this keeps the image in the source of the chart nearby
(`eventually_mem_uniqueCoordLocus_of_continuousWithinAt`), and
`contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart` applies.

## Main definitions

* `TreeCurve.reglueMoveLift`: the regluing with an extra point, read on the smooth locus.

## Main results

* `TreeCurve.coe_reglueMoveLift_of_notMem_nodeLocus`: off the node locus, the lift is the regluing.
* `TreeCurve.eventually_coe_reglueMoveLift`: near `((0, 0), x₀)`, the lift is the regluing at the
  nonzero points of the plumbed domain at no node that stays.
* `TreeCurve.exists_isOpen_contMDiffOn_reglueMoveLift`: for fixed `(σ, τ)`, the lift is smooth
  in the moved marks and the point there, for `((σ, τ), x)` in an open set around
  `((0, 0), x₀)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix Manifold ContDiff

namespace SymplecticGeometry.StableCurve

open scoped Moduli

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

/-- **The regluing with an extra point, read on the smooth locus.** With the data of
`TreeCurve.reglueMove` and a point `d` of the smooth locus of the universal curve, this is
`C.reglueMove hC y Z σ τ x v w` where that lies off the node locus, and `d` otherwise
(`Subtype.mkD`). -/
def reglueMoveLift (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (d : curveSmoothLocus (K ⊕ M))
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (v : C.V)
    (w : Fin 2 → ℂ) : curveSmoothLocus (K ⊕ M) :=
  Subtype.mkD (C.reglueMove hC y Z σ τ x v w) d

/-- The definition of `TreeCurve.reglueMoveLift`. -/
theorem reglueMoveLift_def (hC : C.IsStable) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (d : curveSmoothLocus (K ⊕ M))
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (v : C.V)
    (w : Fin 2 → ℂ) :
    C.reglueMoveLift hC y Z d σ τ x v w = Subtype.mkD (C.reglueMove hC y Z σ τ x v w) d :=
  (rfl)

/-- **Off the node locus, the lift is the regluing.** Where the regluing with an extra point
`C.reglueMove hC y Z σ τ x v w` lies off the node locus, its lift to the smooth locus, read in
`Moduli (Option (K ⊕ M))`, is the regluing. -/
theorem coe_reglueMoveLift_of_notMem_nodeLocus {hC : C.IsStable}
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {v : C.V} {w : Fin 2 → ℂ}
    (h : C.reglueMove hC y Z σ τ x v w ∉ nodeLocus (K ⊕ M)) (d : curveSmoothLocus (K ⊕ M)) :
    (C.reglueMoveLift hC y Z d σ τ x v w : Moduli (Option (K ⊕ M))) =
      C.reglueMove hC y Z σ τ x v w := by
  rw [reglueMoveLift_def]
  exact Subtype.coe_mkD_of_pos (Set.mem_compl h) d

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **The lift is the regluing on the plumbed domain.** Let `C` be stable, let the matrices `Z e`
be invertible and the branch coordinates separated (`TreeCurve.BranchCoordsSeparated`): for
distinct branches `e ≠ e₂` on one component, `b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has
`‖b 1‖ < ‖b 0‖`. Let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special points
of `C` (`hyC`). Then for `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, for every component `v` and every `w ≠ 0` in the plumbed domain of
`(σ, τ)` on `v` that is at no node that stays, the lift `C.reglueMoveLift hC y Z d σ τ x v w`, read
in `Moduli (Option (K ⊕ M))`, is `C.reglueMove hC y Z σ τ x v w`, whatever the point `d`. -/
theorem eventually_coe_reglueMoveLift
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (d : curveSmoothLocus (K ⊕ M)) (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 →
        w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v → ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        (C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 v w : Moduli (Option (K ⊕ M))) =
          C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w := by
  filter_upwards [C.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain y hy
    hZ hC hdet hyC hsep] with p hp d v w hw hwP hns
  exact C.coe_reglueMoveLift_of_notMem_nodeLocus (hp v w hw hwP hns) d

/-- Step of `TreeCurve.exists_isOpen_contMDiffOn_reglueMoveLift`: the lift is smooth at `q₀`
within a set `S` of pairs `(x, w)` on which it has the cross ratios `reglueMoveCrossRatios` and
lies over `reglueBase`, if `reglueBase` is smooth at `q₀.1`. -/
private theorem contMDiffWithinAt_reglueMoveLift [Fact (3 ≤ Fintype.card (K ⊕ M))]
    {hC : C.IsStable} {d : curveSmoothLocus (K ⊕ M)} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {v : C.V} {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    {S : Set ((M → Fin 2 → ℂ) × (Fin 2 → ℂ))} {q₀ : (M → Fin 2 → ℂ) × (Fin 2 → ℂ)}
    (hq₀ : q₀ ∈ S)
    (hfS : ∀ q ∈ S, ((C.reglueMoveLift hC y Z d σ τ q.1 v q.2 : Moduli (Option (K ⊕ M))) :
      (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) = C.reglueMoveCrossRatios hz y Z σ τ q.1 q.2)
    (hpS : ∀ q ∈ S, proj Fact.out (C.reglueMoveLift hC y Z d σ τ q.1 v q.2 :
      Moduli (Option (K ⊕ M))) = C.reglueBase hC y Z σ τ q.1)
    (hB : ContMDiffAt 𝓘(ℝ, M → Fin 2 → ℂ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞
      (C.reglueBase hC y Z σ τ) q₀.1) :
    ContMDiffWithinAt 𝓘(ℝ, (M → Fin 2 → ℂ) × (Fin 2 → ℂ))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ C.reglueMoveLift hC y Z d σ τ q.1 v q.2) S q₀ := by
  have h : 3 ≤ Fintype.card (K ⊕ M) := Fact.out
  set f := fun q : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ C.reglueMoveLift hC y Z d σ τ q.1 v q.2
  set G := fun q : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ C.reglueMoveCrossRatios hz y Z σ τ q.1 q.2
  replace hfS : ∀ q ∈ S,
      ((f q : Moduli (Option (K ⊕ M))) : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) = G q := hfS
  replace hpS : ∀ q ∈ S, proj h (f q) = C.reglueBase hC y Z σ τ q.1 := hpS
  set t := curveSmoothLocusTriple (f q₀)
  obtain ⟨huniq, hfin⟩ := (mem_fibreCoordChart_source_iff h t).1
    (mem_fibreCoordChart_curveSmoothLocusTriple_source (f q₀))
  have hfinG : G q₀ t.snocNone ≠ OnePoint.infty := by rwa [← hfS q₀ hq₀]
  -- The fibre coordinate `G · t.snocNone` is finite at `q₀`, so its denominator does not vanish
  -- there and it is continuous at `q₀`.
  have hGc : ContinuousAt (fun q ↦ G q t.snocNone) q₀ := by
    refine C.continuousAt_reglueMoveCrossRatios y hz σ τ (Or.inr ?_)
    have hfin' := hfinG
    simp only [G, reglueMoveCrossRatios_def, branchCrossRatios_def,
      branchMatrix_withMarking] at hfin'
    exact OnePoint.ne_zero_of_coe_projDiv_coe_ne_infty hfin'
  -- Near `q₀`, within `S`, the image lies in the source of the chart for `t`: its base point
  -- `reglueBase` and its value `G · t.snocNone` at `t.snocNone` are continuous.
  have hmem : ∀ᶠ q in 𝓝[S] q₀,
      (f q : Moduli (Option (K ⊕ M))) ∈ (fibreCoordChart h t).source := by
    have hcS : ContinuousWithinAt (fun q ↦ ((f q : Moduli (Option (K ⊕ M))) :
        (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) t.snocNone) S q₀ :=
      hGc.continuousWithinAt.congr (fun q hq ↦ by rw [hfS q hq]) (by rw [hfS q₀ hq₀])
    have hpS' : ContinuousWithinAt (fun q ↦ proj h (f q : Moduli (Option (K ⊕ M)))) S q₀ :=
      (hB.continuousAt.comp (x := q₀) continuous_fst.continuousAt).continuousWithinAt.congr hpS
        (hpS q₀ hq₀)
    filter_upwards [eventually_mem_uniqueCoordLocus_of_continuousWithinAt t h huniq hpS' hcS,
      hcS.eventually_ne hfin] with q hq1 hq2
    exact (mem_fibreCoordChart_source_iff h t).2 ⟨hq1, hq2⟩
  have hchart : ∀ᶠ q in 𝓝[S] q₀, fibreCoordChart h t (f q) =
      (C.reglueBase hC y Z σ τ q.1, OnePoint.affineChart (G q t.snocNone)) := by
    filter_upwards [self_mem_nhdsWithin] with q hq
    rw [fibreCoordChart_apply, hfS q hq, hpS q hq]
  have hchart₀ := hchart.self_of_nhdsWithin hq₀
  have hBS : ContMDiffWithinAt 𝓘(ℝ, (M → Fin 2 → ℂ) × (Fin 2 → ℂ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞
      (fun q : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ C.reglueBase hC y Z σ τ q.1) S q₀ :=
    (hB.comp q₀ contDiff_fst.contMDiff.contMDiffAt).contMDiffWithinAt
  have hA := (C.contDiffAt_affineChart_reglueMoveCrossRatios y hz σ τ t.snocNone hfinG
    (n := ∞)).contMDiffAt
  exact contMDiffWithinAt_curveSmoothLocus_of_fibreCoordChart hmem
    (hBS.congr_of_eventuallyEq
      (hchart.mono fun q hq ↦ by dsimp only; rw [← fst_fibreCoordChart h t, hq])
      (by rw [← fst_fibreCoordChart h t, hchart₀]))
    (hA.contMDiffWithinAt.congr_of_eventuallyEq (hchart.mono fun q hq ↦ by dsimp only; rw [hq])
      (by rw [hchart₀]))


include hy hZ in
/-- **The lift is smooth in the marks and the point for fixed `(σ, τ)`.** Under the hypotheses of
`TreeCurve.eventually_coe_reglueMoveLift`, there is an open set `U` of parameters
`((σ, τ), x)` that contains `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, such that for all
node positions `σ`, gluing parameters `τ`, points `d` of the smooth locus and components `v`, the
map `(x, w) ↦ C.reglueMoveLift hC y Z d σ τ x v w` is smooth on the pairs with `((σ, τ), x) ∈ U`
and `w ≠ 0` in the plumbed domain of `(σ, τ)` on `v` at no node that stays, from the coordinates
of the marks `inr j` and of the point to the model of the smooth locus `curveSmoothLocus (K ⊕ M)`
with its product charts. -/
theorem exists_isOpen_contMDiffOn_reglueMoveLift [Fact (3 ≤ Fintype.card (K ⊕ M))]
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : C.BranchCoordsSeparated Z) :
    ∃ U : Set ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)), IsOpen U ∧
      ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))) ∈ U ∧
      ∀ (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (d : curveSmoothLocus (K ⊕ M))
        (v : C.V),
        ContMDiffOn 𝓘(ℝ, (M → Fin 2 → ℂ) × (Fin 2 → ℂ))
          (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))).prod 𝓘(ℝ, ℂ)) ∞
          (fun q : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ C.reglueMoveLift hC y Z d σ τ q.1 v q.2)
          {q | ((σ, τ), q.1) ∈ U ∧ q.2 ≠ 0 ∧ q.2 ∈ C.regluePlumbedDomain Z σ τ v ∧
            ¬ C.IsAtStayingNode Z σ τ v q.2} := by
  have h : 3 ≤ Fintype.card (K ⊕ M) := Fact.out
  -- The open set: the interior of the parameters where the four facts below hold.
  refine ⟨interior {p | (∀ (d : curveSmoothLocus (K ⊕ M)) (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 →
      w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v → ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
      (C.reglueMoveLift hC y Z d p.1.1 p.1.2 p.2 v w : Moduli (Option (K ⊕ M))) =
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w) ∧
    (∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
      ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
      ∀ (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v),
        (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
          C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w) ∧
    (∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v →
      ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
      proj h (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w) = C.reglueBase hC y Z p.1.1 p.1.2 p.2) ∧
    ContMDiffAt 𝓘(ℝ, M → Fin 2 → ℂ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞
      (C.reglueBase hC y Z p.1.1 p.1.2) p.2}, isOpen_interior, mem_interior_iff_mem_nhds.2 <|
    (C.eventually_coe_reglueMoveLift y hy hZ hC hdet hyC hsep).and <|
    (C.eventually_forall_coe_reglueMove_of_mem_regluePlumbedDomain y hy hZ hC hdet hyC
      hsep).and <|
    (C.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain y hy hZ h hC hdet hyC
      hsep).and (C.eventually_contMDiffAt_reglueBase y hy hZ hC hdet), ?_⟩
  intro σ τ d v q₀ hq₀
  obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v).infinite_compl.nonempty
  -- On the set, the lift has the cross ratios `reglueMoveCrossRatios` and lies over `reglueBase`.
  refine C.contMDiffWithinAt_reglueMoveLift y hz hq₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (interior_subset hq₀.1).2.2.2
  · obtain ⟨h1, h2, -⟩ := interior_subset hq.1
    rw [h1 d v q.2 hq.2.1 hq.2.2.1 hq.2.2.2, h2 v q.2 hq.2.1 hq.2.2.1 hq.2.2.2 z hz]
  · obtain ⟨h1, -, h3, -⟩ := interior_subset hq.1
    rw [h1 d v q.2 hq.2.1 hq.2.2.1 hq.2.2.2, h3 v q.2 hq.2.1 hq.2.2.1 hq.2.2.2]

end TreeCurve

end SymplecticGeometry.StableCurve

end
