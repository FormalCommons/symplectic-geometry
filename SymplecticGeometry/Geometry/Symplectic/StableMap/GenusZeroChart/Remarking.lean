/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.GluingChart
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Remark.Smooth

/-!
# A remarking of the genus-zero chart at every point

For `1 ≤ r` and every point `b₀` of the base of the genus-zero chart
`SymplecticGeometry.StableCurve.genusZeroChart r`, this file builds a remarking
`SymplecticGeometry.StableCurve.genusZeroRemarking r b₀` of the chart at `b₀`
(`SymplecticGeometry.CurveChart.Remarking`).

The base of the chart is `Moduli (Fin 2 ⊕ Fin r)` and its smooth locus is
`curveSmoothLocus (Fin 2 ⊕ Fin r)`, both re-modelled along `genusZeroModelEquiv r`
(`GenusZeroChart/Model.lean`). On these spaces, `Smooth/Remark/Basic.lean` moves the auxiliary
marks: `remarkBase` and `remarkMove`, with the labels `Fin 2` kept and the labels `Fin r` moved. A
pair `(b, y)` of the chart is read as a pair of `Moduli (Fin 2 ⊕ Fin r)` and points of
`curveSmoothLocus (Fin 2 ⊕ Fin r)` by `genusZeroRemarkPair r`, a homeomorphism that is smooth
for the two pairs of models (`contMDiff_genusZeroRemarkPair`), and it is a position of new marks
of the chart exactly when its image is a position of `Smooth/Remark/Basic.lean`
(`mem_newMarkPositions_genusZeroChart_iff`).

The open set of the remarking is the preimage of the open set of
`StableCurve.exists_isOpen_contMDiffOn_remark` at `b₀`. On it, `base` and `move` are
`remarkBase` and `remarkMove` read through `genusZeroRemarkPair r`, and the smoothness of
`remarkBase` and of `remarkMoveLift`, and the continuity of `remarkMove` through the nodes
(`StableCurve.continuousOn_remarkMove`), carry over. The arrow `iso x` is built from the tree
`genusZeroTree b` with its auxiliary marks moved (`TreeCurve.remarkTree`), which is stable
there, followed by an isomorphism onto `genusZeroTree` of the new base point, since both trees have
the point `remarkBase` of `Moduli (Fin 2 ⊕ Fin r)` (`TreeCurve.nonempty_iso_iff_toModuli_eq`).
On the glued curves it is `remarkMove`, by `StableCurve.remarkMove_eq_fiberHomeomorph`
(`StableCurve.coe_fibreHomeomorph_genusZeroRemarkIso_eq_remarkMove`). At `b₀` with its marks,
`remarkMove` is the identity (`StableCurve.remarkMove_markSection`).

## Main definitions

* `SymplecticGeometry.StableCurve.genusZeroRemarkPair r`: a pair of a point of the base and a
  tuple of points of the smooth locus of the chart, read in `Moduli (Fin 2 ⊕ Fin r)` and
  `curveSmoothLocus (Fin 2 ⊕ Fin r)`.
* `SymplecticGeometry.StableCurve.genusZeroRemarkTreeIso`: an isomorphism from `genusZeroTree b`
  with its auxiliary marks moved onto `genusZeroTree` of the new base point.
* `SymplecticGeometry.StableCurve.genusZeroRemarkIso`: the arrow from the curve over `b` with
  auxiliary marks at `x` to the curve over the new base point.
* `SymplecticGeometry.StableCurve.genusZeroRemarking r b₀`: a remarking of the genus-zero chart
  at `b₀`.

## Main results

* `SymplecticGeometry.StableCurve.mem_newMarkPositions_genusZeroChart_iff`: the positions of new
  marks of the chart are the pairs read as positions of `Smooth/Remark/Basic.lean`.
* `SymplecticGeometry.StableCurve.nonempty_remarking_genusZeroChart`: the genus-zero chart has a
  remarking at every point of its base.

## References

* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace StableCurve

open TreeCurve
open scoped Moduli

variable (r : ℕ) [Fact (1 ≤ r)]

/-- **A pair of the genus-zero chart read on the universal curve.** A point `b` of the base
`GenusZeroBase r` and a tuple `y` of points of the smooth locus `GenusZeroSmoothLocus r`, read as
the point of `Moduli (Fin 2 ⊕ Fin r)` and the tuple of points of
`curveSmoothLocus (Fin 2 ⊕ Fin r)` that they are before re-modelling. -/
def genusZeroRemarkPair :
    (genusZeroChart r).B × (Fin r → (genusZeroChart r).Y) ≃ₜ
      Moduli (Fin 2 ⊕ Fin r) × (Fin r → curveSmoothLocus (Fin 2 ⊕ Fin r)) :=
  (genusZeroBaseHomeomorph r).symm.prodCongr
    (Homeomorph.piCongrRight fun _ ↦ (genusZeroSmoothLocusHomeomorph r).symm)

variable {r}

/-- The first component of `genusZeroRemarkPair r p` is `p.1` read in `Moduli (Fin 2 ⊕ Fin r)`. -/
@[simp]
theorem genusZeroRemarkPair_fst (p : (genusZeroChart r).B × (Fin r → (genusZeroChart r).Y)) :
    (genusZeroRemarkPair r p).1 = (genusZeroBaseHomeomorph r).symm p.1 :=
  (rfl)

/-- The second component of `genusZeroRemarkPair r p` is `p.2` read in
`curveSmoothLocus (Fin 2 ⊕ Fin r)`. -/
@[simp]
theorem genusZeroRemarkPair_snd (p : (genusZeroChart r).B × (Fin r → (genusZeroChart r).Y))
    (j : Fin r) :
    (genusZeroRemarkPair r p).2 j = (genusZeroSmoothLocusHomeomorph r).symm (p.2 j) :=
  (rfl)

/-- **Reading a pair on the universal curve is smooth**, from the models of the pairs of the
chart to the models of the pairs of `Moduli (Fin 2 ⊕ Fin r)`. -/
theorem contMDiff_genusZeroRemarkPair :
    ContMDiff (𝓘(ℝ, CurveChartModel 0 2 r).prod
        (ModelWithCorners.pi fun _ : Fin r ↦ 𝓘(ℝ, CurveChartModel 0 2 r).prod 𝓘(ℝ, ℂ)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod
        (ModelWithCorners.pi fun _ : Fin r ↦
          𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (Fin 2 ⊕ Fin r) - 6))).prod 𝓘(ℝ, ℂ)))
      ∞ (genusZeroRemarkPair r) :=
  (contMDiff_genusZeroBaseHomeomorph_symm.comp contMDiff_fst).prodMk
    (contMDiff_pi_iff.2 fun j ↦ contMDiff_genusZeroSmoothLocusHomeomorph_symm.comp
      ((contMDiff_apply (i := j)).comp contMDiff_snd))

/-- **The positions of new marks of the genus-zero chart** are the pairs whose reading on the
universal curve is a position of `Smooth/Remark/Basic.lean` (`StableCurve.remarkPositions`). -/
theorem mem_newMarkPositions_genusZeroChart_iff
    {p : (genusZeroChart r).B × (Fin r → (genusZeroChart r).Y)} :
    p ∈ (genusZeroChart r).newMarkPositions r ↔
      genusZeroRemarkPair r p ∈ remarkPositions Fact.out := by
  obtain ⟨b, y⟩ := p
  refine ((genusZeroChart r).mem_newMarkPositions_iff.trans ?_).trans
    (mem_remarkPositions_iff _).symm
  simp only [genusZeroChart_incl_apply, genusZeroChart_proj_apply',
    genusZeroChart_markSection_apply, ← coe_markSectionSmoothLocus, genusZeroRemarkPair_fst,
    genusZeroRemarkPair_snd]
  -- The two sides now differ by the identifications `genusZeroBaseHomeomorph r` and
  -- `genusZeroSmoothLocusHomeomorph r`, whose `Homeomorph` lemmas `simp` cannot apply to the
  -- points `b` and `y k` of the chart's own types, and by the inclusion of the smooth locus,
  -- which is injective (`Subtype.ext_iff`).
  exact and_congr (forall_congr' fun _ ↦ (genusZeroBaseHomeomorph r).eq_symm_apply.symm)
    (and_congr ((genusZeroSmoothLocusHomeomorph r).symm.injective.of_comp_iff y).symm
      (forall₂_congr fun _ _ ↦ not_congr
        ((genusZeroSmoothLocusHomeomorph r).symm_apply_eq.symm.trans Subtype.ext_iff)))

/-- At a point `b` with its own auxiliary marks, the pair reads as the point with the values of
the sections of the marks `inr j` of `Moduli (Fin 2 ⊕ Fin r)`. -/
theorem genusZeroRemarkPair_markSection (b : GenusZeroBase r) :
    genusZeroRemarkPair r (b, fun j ↦ (genusZeroChart r).markSection (.inr j) b) =
      ((genusZeroBaseHomeomorph r).symm b,
        fun j ↦ markSectionSmoothLocus (.inr j) ((genusZeroBaseHomeomorph r).symm b)) := by
  refine Prod.ext (genusZeroRemarkPair_fst _) (funext fun j ↦ ?_)
  simp only [genusZeroRemarkPair_snd, genusZeroChart_markSection, genusZeroMarkSection_apply,
    Homeomorph.symm_apply_apply]

section RemarkIso

variable {b : (genusZeroChart r).B} {x : Fin r → Σ i, ((genusZeroChart r).fibre b).X i}

/-- A position of the auxiliary marks of the curve over `b`, lifted to the smooth locus, reads as
a position of `Smooth/Remark/Basic.lean`. -/
theorem genusZeroRemarkPair_mem_remarkPositions
    (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions) :
    genusZeroRemarkPair r (b, (genusZeroChart r).normalizationLift b ∘ x) ∈
      remarkPositions Fact.out :=
  mem_newMarkPositions_genusZeroChart_iff.1
    ((genusZeroChart r).mk_normalizationLift_comp_mem_newMarkPositions hx)

/-- The point of `Moduli (Fin 2 ⊕ Fin r)` of the tree over `b` is the first component of a pair
over `b`. -/
theorem toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst
    (y : Fin r → (genusZeroChart r).Y) :
    (genusZeroTree b).toModuli (isStable_genusZeroTree b) = (genusZeroRemarkPair r (b, y)).1 :=
  (toModuli_genusZeroTree b).trans (genusZeroRemarkPair_fst (b, y)).symm

/-- **The auxiliary marks lifted, on the glued curve.** For a position `x` of the auxiliary marks
of the curve over `b`, the point of the glued curve of `genusZeroTree b` that `fiberHomeomorph`
sends to the lift of `x j` is the class of `x j`. -/
theorem fiberPoints_genusZeroRemarkPair
    (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions) (j : Fin r) :
    fiberPoints (isStable_genusZeroTree b) (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)
      (proj_eq_of_mem_remarkPositions (genusZeroRemarkPair_mem_remarkPositions hx)) j =
        Quotient.mk _ (x j) := by
  refine (fiberHomeomorph (isStable_genusZeroTree b)).injective (Subtype.ext ?_)
  rw [coe_fiberHomeomorph_fiberPoints, genusZeroRemarkPair_snd]
  have h := (genusZeroChart r).incl_normalizationLift b
    ((Marking.mem_auxiliaryPositions_iff.1 hx).2 j).1
  rw [genusZeroChart_incl_apply, genusZeroChart_fibreHomeomorph] at h
  exact h.trans (coe_genusZeroFibreHomeomorph b _)

/-- **The auxiliary marks lifted and brought back.** For a position `x` of the auxiliary marks of
the curve over `b`, the point of the glued curve of `genusZeroTree b` that `fiberHomeomorph` sends
to the lift of `x j` lifts back to `x j`. -/
theorem out_fiberPoints_genusZeroRemarkPair
    (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions) (j : Fin r) :
    (fiberPoints (isStable_genusZeroTree b) (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)
      (proj_eq_of_mem_remarkPositions (genusZeroRemarkPair_mem_remarkPositions hx)) j).out =
        x j :=
  (congrArg Quotient.out (fiberPoints_genusZeroRemarkPair hx j)).trans
    (out_mk_of_notMem_flagPointSet ((Marking.mem_auxiliaryPositions_iff.1 hx).2 j).1)

/-- **The lifted marks are the points `fiberSmoothPoints`.** For a position `x` of the auxiliary
marks of the curve over `b` and points `y j` of the glued curve of `genusZeroTree b`, off its
nodes, that are the classes of the points `x j`, the pair of `b` and the lift of `x` is the point
of `genusZeroTree b` together with the points `fiberSmoothPoints` of `y`. -/
theorem genusZeroRemarkPair_eq_fiberSmoothPoints {y : Fin r → GluedCurve (genusZeroTree b).data}
    (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions)
    (hgn : ∀ j, y j ∉ nodeSet (genusZeroTree b).data) (hm : ∀ j, y j = Quotient.mk _ (x j)) :
    genusZeroRemarkPair r (b, (genusZeroChart r).normalizationLift b ∘ x) =
      ((genusZeroTree b).toModuli (isStable_genusZeroTree b),
        fiberSmoothPoints (isStable_genusZeroTree b) hgn) := by
  refine Prod.ext (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _).symm
    (funext fun j ↦ Subtype.ext ?_)
  rw [coe_fiberSmoothPoints, hm j, ← fiberPoints_genusZeroRemarkPair hx j,
    coe_fiberHomeomorph_fiberPoints]

/-- **The tree with moved marks stays stable while each mark stays on its component.** For a
position `x` of the auxiliary marks of the curve over `b` with each point `x j` on the component
of the mark `inr j`, the tree `genusZeroTree b` with its marks moved to the lift of `x` is
stable. -/
theorem isStable_remarkTree_genusZeroRemarkPair
    (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions)
    (hc : ∀ j, (x j).1 = ((genusZeroTree b).marking.point (.inr j)).1) :
    (remarkTree (isStable_genusZeroTree b) (genusZeroRemarkPair_mem_remarkPositions hx)
      (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)).IsStable :=
  (isStable_moveMarks_iff fun j ↦
    (congrArg Sigma.fst (out_fiberPoints_genusZeroRemarkPair hx j)).trans (hc j)).2
      (isStable_genusZeroTree b)

/-- **The tree with moved marks is the tree over the new point.** For a position `x` of the
auxiliary marks of the curve over `b` at which the tree `genusZeroTree b` with its marks moved
(`TreeCurve.remarkTree`) is stable, an isomorphism from that tree onto the tree `genusZeroTree`
over the point `remarkBase` of the lifted position: both trees have that point of
`Moduli (Fin 2 ⊕ Fin r)`. -/
def genusZeroRemarkTreeIso (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions)
    (hC' : (remarkTree (isStable_genusZeroTree b) (genusZeroRemarkPair_mem_remarkPositions hx)
      (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)).IsStable) :
    (remarkTree (isStable_genusZeroTree b) (genusZeroRemarkPair_mem_remarkPositions hx)
      (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)).Iso
      (genusZeroTree (genusZeroBaseHomeomorph r (remarkBase Fact.out
        (genusZeroRemarkPair r (b, (genusZeroChart r).normalizationLift b ∘ x))))) :=
  ((nonempty_iso_iff_toModuli_eq hC' (isStable_genusZeroTree _)).2 (by
    rw [toModuli_remarkTree, toModuli_genusZeroTree, Homeomorph.symm_apply_apply])).some

/-- **The arrow of the genus-zero chart that moves the auxiliary marks.** For a position `x` of
the auxiliary marks of the curve over `b` at which the tree `genusZeroTree b` with its marks moved
is stable, the arrow from the curve over `b` with its auxiliary marks moved to `x` to the curve
over the point `remarkBase` of the lifted position that keeps every label and has the isomorphism
of nodal curves of `genusZeroRemarkTreeIso`. -/
def genusZeroRemarkIso (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions)
    (hC' : (remarkTree (isStable_genusZeroTree b) (genusZeroRemarkPair_mem_remarkPositions hx)
      (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)).IsStable) :
    ((genusZeroChart r).fibre b).withAuxiliary x hx ⟶
      (genusZeroChart r).fibre (genusZeroBaseHomeomorph r (remarkBase Fact.out
        (genusZeroRemarkPair r (b, (genusZeroChart r).normalizationLift b ∘ x)))) :=
  AuxiliaryIso.ofApplyEq (genusZeroRemarkTreeIso hx hC').toIso fun l ↦ by
    rcases l with a | j
    · rw [AuxiliaryMarkedCurve.marking_withAuxiliary, Marking.point_withAuxiliary_inl]
      have h := (genusZeroRemarkTreeIso hx hC').apply_point (.inl a)
      rw [marking_point_moveMarks_inl, ← AuxiliaryIso.coe_toIso] at h
      exact h
    · rw [AuxiliaryMarkedCurve.marking_withAuxiliary, Marking.point_withAuxiliary_inr,
        ← out_fiberPoints_genusZeroRemarkPair hx j]
      have h := (genusZeroRemarkTreeIso hx hC').apply_point (.inr j)
      rw [marking_point_moveMarks_inr, ← AuxiliaryIso.coe_toIso] at h
      exact h

/-- The arrow `genusZeroRemarkIso` has the isomorphism of nodal curves of
`genusZeroRemarkTreeIso`. -/
@[simp]
theorem toIso_genusZeroRemarkIso
    (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions)
    (hC' : (remarkTree (isStable_genusZeroTree b) (genusZeroRemarkPair_mem_remarkPositions hx)
      (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)).IsStable) :
    (genusZeroRemarkIso hx hC').toIso = (genusZeroRemarkTreeIso hx hC').toIso :=
  AuxiliaryIso.toIso_ofApplyEq ..

/-- The arrow `genusZeroRemarkIso` keeps every auxiliary label. -/
@[simp]
theorem perm_genusZeroRemarkIso
    (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions)
    (hC' : (remarkTree (isStable_genusZeroTree b) (genusZeroRemarkPair_mem_remarkPositions hx)
      (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)).IsStable) :
    (genusZeroRemarkIso hx hC').perm = 1 :=
  (AuxiliaryIso.perm_ofApplyEq ..).trans Equiv.Perm.one_def.symm

/-- **The arrow that moves the marks, on the glued curves.** The image in
`Moduli (Option (Fin 2 ⊕ Fin r))` of the point that `genusZeroRemarkIso` sends a point `z` to is
the image of `z` under `fiberHomeomorph` of the tree with moved marks. -/
theorem coe_fibreHomeomorph_genusZeroRemarkIso
    (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions)
    (hC' : (remarkTree (isStable_genusZeroTree b) (genusZeroRemarkPair_mem_remarkPositions hx)
      (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)).IsStable)
    (z : Σ i, ((genusZeroChart r).fibre b).X i) :
    ((genusZeroChart r).fibreHomeomorph _
        (Quotient.mk _ ((genusZeroRemarkIso hx hC').toIso z)) : (genusZeroChart r).X) =
      (fiberHomeomorph hC' (Quotient.mk _ z) : Moduli (Option (Fin 2 ⊕ Fin r))) := by
  refine (coe_genusZeroFibreHomeomorph _ _).trans ?_
  rw [toIso_genusZeroRemarkIso]
  exact (congrArg (fun w ↦ (fiberHomeomorph (isStable_genusZeroTree _) w :
      Moduli (Option (Fin 2 ⊕ Fin r))))
    (NodalGluing.Iso.gluedCurveHomeomorph_mk (genusZeroRemarkTreeIso hx hC').toIso z)).symm.trans
    (coe_fiberHomeomorph_gluedCurveHomeomorph (genusZeroRemarkTreeIso hx hC') hC'
      (isStable_genusZeroTree _) _)

/-- **The arrow that moves the marks is `remarkMove`.** The image in
`Moduli (Option (Fin 2 ⊕ Fin r))` of the point that `genusZeroRemarkIso` sends a point `z` to is
the image under `remarkMove`, at the pair of `b` and the lift of `x`, of the point of the fibre
over `b` that `fiberHomeomorph` of `genusZeroTree b` gives for `z`. -/
theorem coe_fibreHomeomorph_genusZeroRemarkIso_eq_remarkMove
    (hx : x ∈ ((genusZeroChart r).fibre b).marking.auxiliaryPositions)
    (hC' : (remarkTree (isStable_genusZeroTree b) (genusZeroRemarkPair_mem_remarkPositions hx)
      (toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst _)).IsStable)
    (z : Σ i, ((genusZeroChart r).fibre b).X i) :
    ((genusZeroChart r).fibreHomeomorph _
        (Quotient.mk _ ((genusZeroRemarkIso hx hC').toIso z)) : (genusZeroChart r).X) =
      remarkMove Fact.out (genusZeroRemarkPair r (b, (genusZeroChart r).normalizationLift b ∘ x))
        (fiberHomeomorph (isStable_genusZeroTree b) (Quotient.mk _ z)) := by
  have hb := toModuli_genusZeroTree_eq_genusZeroRemarkPair_fst (b := b)
    ((genusZeroChart r).normalizationLift b ∘ x)
  have hw : proj Fact.out (fiberHomeomorph (isStable_genusZeroTree b) (Quotient.mk _ z) :
      Moduli (Option (Fin 2 ⊕ Fin r))) = (genusZeroRemarkPair r
        (b, (genusZeroChart r).normalizationLift b ∘ x)).1 :=
    (fiberHomeomorph _ (Quotient.mk _ z)).property.trans hb
  refine (coe_fibreHomeomorph_genusZeroRemarkIso hx hC' z).trans ?_
  refine Eq.trans ?_ (remarkMove_eq_fiberHomeomorph
    (genusZeroRemarkPair_mem_remarkPositions hx) _ hb hC' hw).symm
  -- The point `⟨↑w, _⟩` of the fibre is `w` by eta for structures.
  exact congrArg (fun w ↦ (fiberHomeomorph hC' w : Moduli (Option (Fin 2 ⊕ Fin r))))
    ((fiberHomeomorph (isStable_genusZeroTree b)).symm_apply_apply _).symm

end RemarkIso


variable (r) in
/-- **A remarking of the genus-zero chart at `b₀`.** Its open set is the preimage under
`genusZeroRemarkPair r` of the open set of `StableCurve.exists_isOpen_contMDiffOn_remark` at
`b₀`; its base point and its map of the total space are `remarkBase` and `remarkMove` of the pair
read on the universal curve, and its arrows are `genusZeroRemarkIso`. -/
def genusZeroRemarking (b₀ : (genusZeroChart r).B) : (genusZeroChart r).Remarking b₀ :=
  let hU := exists_isOpen_contMDiffOn_remark (K := Fin 2) (M := Fin r) Fact.out
    ((genusZeroBaseHomeomorph r).symm b₀)
  have hmem (p : (genusZeroChart r).B × (Fin r → (genusZeroChart r).Y))
      (hp : p ∈ genusZeroRemarkPair r ⁻¹' hU.choose ∩ (genusZeroChart r).newMarkPositions r) :
      genusZeroRemarkPair r p ∈ hU.choose ∩ remarkPositions Fact.out :=
    ⟨hp.1, mem_newMarkPositions_genusZeroChart_iff.1 hp.2⟩
  { U := ⟨genusZeroRemarkPair r ⁻¹' hU.choose,
      hU.choose_spec.1.preimage (genusZeroRemarkPair r).continuous⟩
    center_mem := (congrArg (· ∈ hU.choose) (genusZeroRemarkPair_markSection b₀)).mpr
      hU.choose_spec.2.1
    base p := genusZeroBaseHomeomorph r (remarkBase Fact.out (genusZeroRemarkPair r p))
    contMDiffOn_base :=
      contMDiff_genusZeroBaseHomeomorph.comp_contMDiffOn (hU.choose_spec.2.2.2.1.comp
        contMDiff_genusZeroRemarkPair.contMDiffOn hmem)
    move p w := remarkMove Fact.out (genusZeroRemarkPair r p) w
    continuousOn_move := continuousOn_remarkMove.comp
      (((genusZeroRemarkPair r).continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq ↦ ⟨(hmem q.1 hq.1).2, genusZeroChart_proj_eq_iff.1 hq.2⟩
    moveLift p y := genusZeroSmoothLocusHomeomorph r (remarkMoveLift Fact.out
      (genusZeroRemarkPair r p) ((genusZeroSmoothLocusHomeomorph r).symm y))
    incl_moveLift p hp y hy := by
      refine (genusZeroChart_incl_apply _).trans ?_
      rw [Homeomorph.symm_apply_apply]
      exact (hU.choose_spec.2.2.2.2.1 _ (hmem p hp) _
        (genusZeroChart_proj_incl_eq_iff.1 hy)).trans
          (congrArg _ (genusZeroChart_incl_apply y)).symm
    contMDiffOn_moveLift :=
      contMDiff_genusZeroSmoothLocusHomeomorph.comp_contMDiffOn (hU.choose_spec.2.2.2.2.2.comp
        ((contMDiff_genusZeroRemarkPair.comp contMDiff_fst).prodMk
          (contMDiff_genusZeroSmoothLocusHomeomorph_symm.comp contMDiff_snd)).contMDiffOn
        fun q hq ↦ ⟨hmem q.1 hq.1, genusZeroChart_proj_incl_eq_iff.1 hq.2⟩)
    iso := fun {b} x hx hU' ↦ genusZeroRemarkIso hx (hU.choose_spec.2.2.1 _
      ⟨hU', genusZeroRemarkPair_mem_remarkPositions hx⟩ _ _)
    fibreHomeomorph_iso := fun {b} x hx _ z ↦
      (coe_fibreHomeomorph_genusZeroRemarkIso_eq_remarkMove hx _ z).trans
        (congrArg (remarkMove Fact.out (genusZeroRemarkPair r
          (b, (genusZeroChart r).normalizationLift b ∘ x)))
            (coe_genusZeroFibreHomeomorph b (Quotient.mk _ z))).symm
    move_center x _ := (congrArg (fun p ↦ remarkMove Fact.out p x)
      (genusZeroRemarkPair_markSection b₀)).trans (remarkMove_markSection _ x) }

/-- **The genus-zero chart has a remarking at every point of its base.** -/
theorem nonempty_remarking_genusZeroChart (b₀ : (genusZeroChart r).B) :
    Nonempty ((genusZeroChart r).Remarking b₀) :=
  ⟨genusZeroRemarking r b₀⟩

end StableCurve

end SymplecticGeometry

end
