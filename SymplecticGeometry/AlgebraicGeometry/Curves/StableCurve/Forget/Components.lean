/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DualGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction

/-!
# The components contracted by forgetting marks

For an embedding of labels `e : L' ↪ L` and a tree of spheres `C`, `Forget/Basic.lean` builds the
tree `C.forget e` and the contraction map `C.contraction e` as the composite of the steps of a
stabilization. This file says what that map does to each component of `C`.

Induction along the steps (`TreeCurve.stabilizeAux_induction`) shows what the contraction does
to each component `v` of `C`. A step sends the
sphere of the component it removes to one point (Tau Ceti's
`TauCeti.NodalGluing.contractTailMap_mk_of_fst_eq` and
`TauCeti.NodalGluing.contractBridgeMap_mk_of_fst_eq`), and the sphere of every other component
to the sphere of the same component, point by point (`TreeCurve.contractTailMap_mk_of_ne`,
`TreeCurve.contractBridgeMap_mk_of_ne`). So either `C.contraction e` collapses the sphere of `v`
to a point (`TreeCurve.IsContractedBy`), or it sends the point `z` of that sphere to the point `z`
of the sphere of a component `w` of `C.forget e` (`TreeCurve.not_isContractedBy_iff`). The two
cases exclude each other because no node of a tree joins a component to itself, so the sphere of a
component embeds in the glued curve (`TreeCurve.isClosedEmbedding_mk_sigmaMk`); in the second case
the contraction therefore embeds the sphere of `v` onto that of `w`
(`TreeCurve.isClosedEmbedding_contraction_mk`). Two components kept in this way go to different
components (`TreeCurve.eq_of_contraction_mk_eq`). Every component of `C.forget e` arises in this
way (`TreeCurve.exists_contraction_mk_eq`): the contraction map is surjective, the sphere of a
component of `C.forget e` is infinite, and the collapsed components and the other kept components
meet it in finitely many points. So the kept components of `C` are the components of
`C.forget e` (`TreeCurve.forgetComponentEquiv`).

Which components are contracted is read off the projections of the remaining marks. A component
that a step removes, a tail with at most one mark or an unmarked bridge, has at most two special
points (`TauCeti.NodalGluing.Marking.IsContractibleTail.encard_specialPoints_le_two`,
`TauCeti.NodalGluing.Marking.IsUnmarkedBridge.encard_specialPoints_le_two`), while three labels
with pairwise distinct projections give three special points
(`TreeCurve.three_le_encard_specialPoints_of_injective_pointToward`), and the other steps keep
the projections; so no three remaining labels have marks with pairwise distinct projections onto
a contracted component. A component that is not contracted keeps the projections of the points
of the glued curve as a component of `C.forget e`
(`TreeCurve.pointTowardPoint_forget_of_contraction_mk_eq`). Since a point of a glued curve is
determined by its projections, two points of the glued curve of `C` have the same image under the
contraction exactly when they have the same projections onto the kept components
(`TreeCurve.contraction_eq_contraction_iff`). The projections are kept in particular for the marks
(`TreeCurve.pointToward_forget_of_contraction_mk_eq`), and when at least
three labels remain, `C.forget e` is stable, so three labels have pairwise distinct projections
onto it (`TreeCurve.exists_embedding_injective_pointToward`). This gives the criterion
`TreeCurve.isContractedBy_iff_not_exists_injective_pointToward`. With fewer labels it fails,
since some component is never contracted (`TreeCurve.exists_not_isContractedBy`).

An injective contraction collapses no component, since the sphere of a component embeds in the
glued curve (`TreeCurve.not_isContractedBy_of_injective_contraction`), and conversely, by the
fibres of the contraction, a contraction that collapses no component is injective, whatever the
number of remaining labels (`TreeCurve.injective_contraction_iff_forall_not_isContractedBy`).
When `C` is stable and `e` is surjective, `C.reindex e` is stable and the contraction is
injective (`TreeCurve.injective_contraction_of_isStable_reindex`); hence no component of `C` is
contracted (`TreeCurve.not_isContractedBy_of_surjective`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.IsContractedBy`: a component whose sphere the
  contraction map sends to a single point.
* `SymplecticGeometry.StableCurve.TreeCurve.forgetComponentEquiv`: the bijection between the
  components of `C` that the contraction map keeps and the components of `C.forget e`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.not_isContractedBy_iff`: a component that the
  contraction map does not collapse is kept in coordinates as a component of the curve with marks
  forgotten; `SymplecticGeometry.StableCurve.TreeCurve.isClosedEmbedding_contraction_mk`: its
  sphere then embeds; `SymplecticGeometry.StableCurve.TreeCurve.eq_of_contraction_mk_eq`: two such
  components go to different components;
  `SymplecticGeometry.StableCurve.TreeCurve.exists_contraction_mk_eq`: every component of the
  curve with marks forgotten is the image, in coordinates, of a component of `C`;
  `SymplecticGeometry.StableCurve.TreeCurve.forgetComponentEquiv`: the resulting bijection between
  the kept components of `C` and the components of the curve with marks forgotten.
* `SymplecticGeometry.StableCurve.TreeCurve.contraction_eq_contraction_iff`: the fibres of the
  contraction map, through the projections onto the components that it keeps;
  `SymplecticGeometry.StableCurve.TreeCurve.injective_contraction_iff_forall_not_isContractedBy`:
  the contraction map is injective exactly when it collapses no component.
* `SymplecticGeometry.StableCurve.TreeCurve.isContractedBy_iff_not_exists_injective_pointToward`:
  when at least three labels remain, a component is contracted exactly when no three of them have
  marks with pairwise distinct projections onto it;
  `TreeCurve.exists_not_isContractedBy_and_not_exists_injective_pointToward`:
  with fewer labels the criterion fails.
* `SymplecticGeometry.StableCurve.TreeCurve.isContractedBy_of_forall_pointToward_ne`: when at
  least three labels remain, a component `u' ≠ v` is contracted when no remaining mark projects
  onto `v` at the flag point toward `u'`.
* `SymplecticGeometry.StableCurve.TreeCurve.not_isContractedBy_of_surjective`: forgetting no mark
  of a stable tree contracts no component.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

universe u v

variable {L : Type u} {L' : Type v} (C : TreeCurve L) (e : L' ↪ L)

/-! ### The components that the contraction collapses -/

section Components

variable {C}

/-- Each step of the stabilization, and so their composite, collapses each component to a point
or keeps it in coordinates as a component of the result. -/
private theorem stabilizeAux_mk_dichotomy (n : ℕ) (C : TreeCurve L) (v : C.V) :
    (∃ x, ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = x) ∨
      ∃ w, ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩ := by
  refine stabilizeAux_induction (fun C r ↦ ∀ v : C.V, (∃ x, ∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = x) ∨
      ∃ w, ∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (fun _ v ↦ .inr ⟨v, fun _ ↦ rfl⟩) ?_ ?_ n C v
  · intro C u hu r ih v
    by_cases hv : v = u
    · exact .inl ⟨_, fun z ↦ congrArg r.2 (contractTailMap_mk_of_fst_eq (d := C.data)
        hu.flagPoint_fst_eq_iff (x := ⟨v, z⟩) hv)⟩
    · have hstep (z : OnePoint ℂ) :=
        congrArg r.2 (contractTailMap_mk_of_ne C _ hu.subsingleton_marks hv z)
      exact (ih ⟨v, hv⟩).imp (fun ⟨x, hx⟩ ↦ ⟨x, fun z ↦ (hstep z).trans (hx z)⟩)
        fun ⟨w, hw⟩ ↦ ⟨w, fun z ↦ (hstep z).trans (hw z)⟩
  · intro C u hu r ih v
    by_cases hv : v = u
    · exact .inl ⟨_, fun z ↦ congrArg r.2 (contractBridgeMap_mk_of_fst_eq (d := C.data)
        hu.flagPoint_fst_eq_iff hu.fst_flags_zero_ne_fst_flags_one (x := ⟨v, z⟩) hv)⟩
    · have hstep (z : OnePoint ℂ) :=
        congrArg r.2 (contractBridgeMap_mk_of_ne C _ _ hu.point_fst_ne hv z)
      exact (ih ⟨v, hv⟩).imp (fun ⟨x, hx⟩ ↦ ⟨x, fun z ↦ (hstep z).trans (hx z)⟩)
        fun ⟨w, hw⟩ ↦ ⟨w, fun z ↦ (hstep z).trans (hw z)⟩

/-- The steps of the stabilization send two different components that they keep in coordinates
to different components. -/
private theorem stabilizeAux_mk_injective (n : ℕ) (C : TreeCurve L) {v v' : C.V}
    {w : (stabilizeAux n C).1.V}
    (hv : ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (hv' : ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v', z⟩) = Quotient.mk _ ⟨w, z⟩) :
    v = v' := by
  refine stabilizeAux_induction (fun C r ↦ ∀ (v v' : C.V) (w : r.1.V),
      (∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩) →
      (∀ z, r.2 (Quotient.mk _ ⟨v', z⟩) = Quotient.mk _ ⟨w, z⟩) → v = v')
    (fun C v v' w hv hv' ↦ ?_) ?_ ?_ n C v v' w hv hv'
  · exact (eq_of_forall_mk_sigmaMk_eq hv).trans (eq_of_forall_mk_sigmaMk_eq hv').symm
  · intro C u hu r ih v v' w hv hv'
    have hne (x : C.V) (hx : ∀ z, r.2 (contractTailMap C.data hu.flagPoint_fst_eq_iff
        (Quotient.mk _ ⟨x, z⟩)) = Quotient.mk _ ⟨w, z⟩) : x ≠ u := fun hxu ↦
      not_forall_mk_sigmaMk_eq w _ fun z ↦ (hx z).symm.trans (congrArg r.2
        (contractTailMap_mk_of_fst_eq (d := C.data) hu.flagPoint_fst_eq_iff (x := ⟨x, z⟩) hxu))
    have hstep (x : C.V) (hx : x ≠ u) (z : OnePoint ℂ) :=
      congrArg r.2 (contractTailMap_mk_of_ne C _ hu.subsingleton_marks hx z)
    exact congrArg Subtype.val (ih ⟨v, hne v hv⟩ ⟨v', hne v' hv'⟩ w
      (fun z ↦ (hstep v _ z).symm.trans (hv z)) fun z ↦ (hstep v' _ z).symm.trans (hv' z))
  · intro C u hu r ih v v' w hv hv'
    have hne (x : C.V) (hx : ∀ z, r.2 (contractBridgeMap C.data hu.flagPoint_fst_eq_iff
        hu.fst_flags_zero_ne_fst_flags_one (Quotient.mk _ ⟨x, z⟩)) = Quotient.mk _ ⟨w, z⟩) :
        x ≠ u := fun hxu ↦
      not_forall_mk_sigmaMk_eq w _ fun z ↦ (hx z).symm.trans (congrArg r.2
        (contractBridgeMap_mk_of_fst_eq (d := C.data) hu.flagPoint_fst_eq_iff
          hu.fst_flags_zero_ne_fst_flags_one (x := ⟨x, z⟩) hxu))
    have hstep (x : C.V) (hx : x ≠ u) (z : OnePoint ℂ) :=
      congrArg r.2 (contractBridgeMap_mk_of_ne C _ _ hu.point_fst_ne hx z)
    exact congrArg Subtype.val (ih ⟨v, hne v hv⟩ ⟨v', hne v' hv'⟩ w
      (fun z ↦ (hstep v _ z).symm.trans (hv z)) fun z ↦ (hstep v' _ z).symm.trans (hv' z))

variable (C) in
/-- A component `v` of `C` is **contracted by forgetting the marks** outside the range of `e`
when the contraction map `C.contraction e` sends its whole sphere to one point. Otherwise it is
kept in coordinates as a component of `C.forget e` (`TreeCurve.not_isContractedBy_iff`). -/
def IsContractedBy (v : C.V) : Prop :=
  ∃ x, ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = x

/-- The definition of a component contracted by forgetting marks. -/
theorem isContractedBy_iff {v : C.V} :
    C.IsContractedBy e v ↔ ∃ x, ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = x :=
  Iff.rfl

/-- **A component that is not contracted is kept in coordinates.** A component `v` of `C` is not
contracted by forgetting the marks outside the range of `e` exactly when there is a component `w`
of `C.forget e` such that the contraction map sends the point `z` of the sphere of `v` to the
point `z` of the sphere of `w`, for every `z`. So each component is either collapsed to a point
or kept in coordinates, and not both. -/
theorem not_isContractedBy_iff {v : C.V} :
    ¬ C.IsContractedBy e v ↔ ∃ w : (C.forget e).V,
      ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩ := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw⟩ ⟨x, hx⟩ ↦
    not_forall_mk_sigmaMk_eq w x fun z ↦ (hw z).symm.trans (hx z)⟩
  rw [isContractedBy_iff, contraction_def, stabilizeMap_def] at h
  rw [contraction_def, stabilizeMap_def]
  exact (stabilizeAux_mk_dichotomy _ (C.reindex e) v).resolve_left h

/-- **A component that is not contracted maps homeomorphically onto its image.** The contraction
map restricted to the sphere of a component `v` that is not contracted is a closed embedding: it is
the inclusion of the sphere of the component `w` of `C.forget e` given by
`TreeCurve.not_isContractedBy_iff`. -/
theorem isClosedEmbedding_contraction_mk {v : C.V} (h : ¬ C.IsContractedBy e v) :
    Topology.IsClosedEmbedding fun z : OnePoint ℂ ↦ C.contraction e (Quotient.mk _ ⟨v, z⟩) := by
  obtain ⟨w, hw⟩ := (not_isContractedBy_iff e).1 h
  convert (C.forget e).isClosedEmbedding_mk_sigmaMk w using 1
  exact funext hw

/-- **Components that are not contracted go to different components.** If the contraction map
keeps two components `v` and `v'` of `C` in coordinates as the same component `w` of
`C.forget e`, then `v = v'`. -/
theorem eq_of_contraction_mk_eq {v v' : C.V} {w : (C.forget e).V}
    (hv : ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (hv' : ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v', z⟩) = Quotient.mk _ ⟨w, z⟩) :
    v = v' := by
  rw [contraction_def, stabilizeMap_def] at hv hv'
  exact stabilizeAux_mk_injective _ (C.reindex e) hv hv'

/-- No three labels project to pairwise distinct points of a component that the steps of the
stabilization collapse to a point: the component that a step removes has at most two special
points, and the other steps keep the projections. -/
private theorem stabilizeAux_mk_not_injective (n : ℕ) (C : TreeCurve L) {v : C.V}
    (hv : ∃ x, ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = x) (q : Fin 3 → L) :
    ¬ Function.Injective fun k ↦ C.pointToward v (q k) := by
  refine stabilizeAux_induction (fun C r ↦ ∀ v : C.V, (∃ x, ∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = x) →
      ¬ Function.Injective fun k ↦ C.pointToward v (q k))
    (fun C v ⟨x, hx⟩ ↦ absurd hx (not_forall_mk_sigmaMk_eq v x)) ?_ ?_ n C v hv
  · intro C u hu r ih v ⟨x, hx⟩ hq
    by_cases hvu : v = u
    · subst hvu
      exact absurd (hu.encard_specialPoints_le_two.trans_lt (by decide))
        (three_le_encard_specialPoints_of_injective_pointToward hq).not_gt
    · refine ih ⟨v, hvu⟩ ⟨x, fun z ↦ (congrArg r.2
        (contractTailMap_mk_of_ne C _ hu.subsingleton_marks hvu z)).symm.trans (hx z)⟩ ?_
      convert hq using 2
      exact pointToward_contractTail _ _
  · intro C u hu r ih v ⟨x, hx⟩ hq
    by_cases hvu : v = u
    · subst hvu
      exact absurd (hu.encard_specialPoints_le_two.trans_lt (by decide))
        (three_le_encard_specialPoints_of_injective_pointToward hq).not_gt
    · refine ih ⟨v, hvu⟩ ⟨x, fun z ↦ (congrArg r.2
        (contractBridgeMap_mk_of_ne C _ _ hu.point_fst_ne hvu z)).symm.trans (hx z)⟩ ?_
      convert hq using 2
      exact pointToward_contractBridge _ _

/-- The steps of the stabilization keep the projections of points onto a component that they keep
in coordinates. -/
private theorem pointTowardPoint_stabilizeAux (n : ℕ) (C : TreeCurve L) {v : C.V}
    {w : (stabilizeAux n C).1.V}
    (hv : ∀ z, (stabilizeAux n C).2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (x : GluedCurve C.data) :
    (stabilizeAux n C).1.pointTowardPoint w ((stabilizeAux n C).2 x) = C.pointTowardPoint v x := by
  refine stabilizeAux_induction (fun C r ↦ ∀ (v : C.V) (w : r.1.V),
      (∀ z, r.2 (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩) →
        ∀ x, r.1.pointTowardPoint w (r.2 x) = C.pointTowardPoint v x)
    -- With no step, `r` is `⟨C, id⟩`, whose projections reduce to those of `C`.
    (fun C v w hv x ↦ by rw [eq_of_forall_mk_sigmaMk_eq hv]; rfl) ?_ ?_ n C v w hv x
  · intro C u hu r ih v w hv x
    have hvu : v ≠ u := fun hvu ↦ not_forall_mk_sigmaMk_eq w _ fun z ↦ (hv z).symm.trans
      (congrArg r.2 (contractTailMap_mk_of_fst_eq (d := C.data) hu.flagPoint_fst_eq_iff
        (x := ⟨v, z⟩) hvu))
    exact (ih ⟨v, hvu⟩ w (fun z ↦ (congrArg r.2
      (contractTailMap_mk_of_ne C _ hu.subsingleton_marks hvu z)).symm.trans (hv z)) _).trans
        (pointTowardPoint_contractTailMap (hm := hu.subsingleton_marks) _ x)
  · intro C u hu r ih v w hv x
    have hvu : v ≠ u := fun hvu ↦ not_forall_mk_sigmaMk_eq w _ fun z ↦ (hv z).symm.trans
      (congrArg r.2 (contractBridgeMap_mk_of_fst_eq (d := C.data) hu.flagPoint_fst_eq_iff
        hu.fst_flags_zero_ne_fst_flags_one (x := ⟨v, z⟩) hvu))
    exact (ih ⟨v, hvu⟩ w (fun z ↦ (congrArg r.2
      (contractBridgeMap_mk_of_ne C _ _ hu.point_fst_ne hvu z)).symm.trans (hv z)) _).trans
        (pointTowardPoint_contractBridgeMap (hm := hu.point_fst_ne) _ x)

/-- **A component kept in coordinates keeps the projections of points.** If the contraction map
sends the point `z` of the sphere of a component `v` of `C` to the point `z` of the sphere of a
component `w` of `C.forget e`, for every `z`, then the projection onto `w` of the image of a point
`x` of the glued curve of `C` is the projection of `x` onto `v`. -/
theorem pointTowardPoint_forget_of_contraction_mk_eq {v : C.V} {w : (C.forget e).V}
    (hv : ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (x : GluedCurve C.data) :
    (C.forget e).pointTowardPoint w (C.contraction e x) = C.pointTowardPoint v x := by
  rw [contraction_def, stabilizeMap_def] at hv ⊢
  exact (pointTowardPoint_stabilizeAux _ (C.reindex e) hv x).trans
    (pointTowardPoint_reindex C e v x)

/-- **A component kept in coordinates keeps the projections.** If the contraction map sends the
point `z` of the sphere of a component `v` of `C` to the point `z` of the sphere of a component
`w` of `C.forget e`, for every `z`, then the projection of the mark of `l` onto `w` is the
projection of the mark of `e l` of `C` onto `v`. -/
theorem pointToward_forget_of_contraction_mk_eq {v : C.V} {w : (C.forget e).V}
    (hv : ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩)
    (l : L') : (C.forget e).pointToward w l = C.pointToward v (e l) := by
  rw [← pointTowardPoint_mk_marking_point, ← contraction_mk_marking_point,
    pointTowardPoint_forget_of_contraction_mk_eq e hv, pointTowardPoint_mk_marking_point]

/-- **No three remaining labels see a contracted component.** If the contraction map collapses
the sphere of a component `v` of `C` to a point, then no three labels of `L'` have marks whose
projections onto `v` are pairwise distinct. -/
theorem not_exists_injective_pointToward_of_isContractedBy {v : C.V}
    (hv : C.IsContractedBy e v) :
    ¬ ∃ q : Fin 3 ↪ L', Function.Injective fun k ↦ C.pointToward v (e (q k)) := by
  rintro ⟨q, hq⟩
  rw [isContractedBy_iff, contraction_def, stabilizeMap_def] at hv
  exact stabilizeAux_mk_not_injective _ (C.reindex e) hv q
    (by simpa only [pointToward_reindex] using hq)

/-- **The components contracted by forgetting marks.** When at least three labels remain, a
component `v` of `C` is contracted by forgetting the marks outside the range of `e` exactly when
no three labels of `L'` have marks whose projections onto `v` are pairwise distinct. -/
theorem isContractedBy_iff_not_exists_injective_pointToward [Fintype L']
    (h : 3 ≤ Fintype.card L') {v : C.V} :
    C.IsContractedBy e v ↔
      ¬ ∃ q : Fin 3 ↪ L', Function.Injective fun k ↦ C.pointToward v (e (q k)) := by
  refine ⟨not_exists_injective_pointToward_of_isContractedBy e,
    fun hv ↦ by_contra fun hc ↦ hv ?_⟩
  -- A component that is not contracted is kept as a component of the stable tree `C.forget e`,
  -- which three labels see, with the same projections.
  obtain ⟨w, hw⟩ := (not_isContractedBy_iff e).1 hc
  obtain ⟨q, hq⟩ := exists_embedding_injective_pointToward (C.isStable_forget e h) w
  exact ⟨q, by simpa only [pointToward_forget_of_contraction_mk_eq e hw] using hq⟩

/-- **A component beyond every remaining mark is contracted.** Let at least three labels remain,
and let `u' ≠ v` be components such that no remaining mark projects onto `v` at the flag point
toward `u'`. Then `u'` is contracted, since every remaining mark projects onto `u'` at its flag
point toward `v`. -/
theorem isContractedBy_of_forall_pointToward_ne [Fintype L'] (h : 3 ≤ Fintype.card L')
    {u' v : C.V} (hu' : u' ≠ v) (hl : ∀ l, C.pointToward v (e l) ≠ C.flagPointToward v u') :
    C.IsContractedBy e u' := by
  rw [isContractedBy_iff_not_exists_injective_pointToward e h]
  rintro ⟨q, hq⟩
  have hk k := pointToward_eq_flagPointToward_of_pointToward_ne hu'.symm (hl (q k))
  exact absurd (hq ((hk 0).trans (hk 1).symm)) (by decide)

/-- **Every component of the forgotten tree comes from a component of `C`.** For each component
`w'` of `C.forget e` there is a component `u` of `C` that the contraction map keeps in coordinates
as `w'`: it sends the point `z` of the sphere of `u` to the point `z` of the sphere of `w'`, for
every `z`. -/
theorem exists_contraction_mk_eq (w' : (C.forget e).V) :
    ∃ u : C.V, ∀ z : OnePoint ℂ,
      C.contraction e (Quotient.mk _ ⟨u, z⟩) = Quotient.mk _ ⟨w', z⟩ := by
  by_contra! h
  -- Every point of the sphere of `w'` would be a flag point, or the image of a collapsed
  -- component, and there are finitely many of each.
  let g : C.V → GluedCurve (C.forget e).data :=
    fun u ↦ C.contraction e (Quotient.mk _ ⟨u, OnePoint.infty⟩)
  refine Set.infinite_univ (α := OnePoint ℂ) ((((flagPointSet_finite (C.forget e).data).preimage
    (sigma_mk_injective (i := w')).injOn).union ((Set.finite_range g).preimage
      ((C.forget e).isClosedEmbedding_mk_sigmaMk w').injective.injOn)).subset fun z _ ↦ ?_)
  obtain ⟨y, hy⟩ := C.contraction_surjective e (Quotient.mk _ ⟨w', z⟩)
  obtain ⟨⟨u, z'⟩, rfl⟩ := Quotient.exists_rep y
  by_cases hu : C.IsContractedBy e u
  · obtain ⟨x, hx⟩ := (isContractedBy_iff e).1 hu
    exact .inr ⟨u, (hx _).trans ((hx z').symm.trans hy)⟩
  obtain ⟨w'', hw''⟩ := (not_isContractedBy_iff e).1 hu
  rcases eq_or_mem_flagPointSet_of_gluedRel (C.forget e).data
    ((gluedRelSetoid_r _ _ _).1 (Quotient.exact ((hw'' z').symm.trans hy))) with h' | h'
  · -- Then `u` is kept as `w'`.
    obtain ⟨rfl, -⟩ := Sigma.mk.inj h'
    obtain ⟨z₀, hz₀⟩ := h u
    exact absurd (hw'' z₀) hz₀
  · exact .inl h'.2

/-- **The kept components of `C` are the components of the forgotten tree.** The bijection
between the components of `C` that the contraction map of forgetting the marks outside the range
of `e` does not collapse and the components of `C.forget e`: it sends `v` to the component as
which the contraction map keeps `v` in coordinates (`TreeCurve.not_isContractedBy_iff`). -/
def forgetComponentEquiv : {v : C.V // ¬ C.IsContractedBy e v} ≃ (C.forget e).V :=
  .ofBijective (fun v ↦ ((not_isContractedBy_iff e).1 v.property).choose) <| by
    have hspec (v : {v : C.V // ¬ C.IsContractedBy e v}) :=
      ((not_isContractedBy_iff e).1 v.property).choose_spec
    refine ⟨fun v v' h ↦ Subtype.ext (eq_of_contraction_mk_eq e (hspec v) ?_), fun w ↦ ?_⟩
    · dsimp only at h
      rw [h]
      exact hspec v'
    · obtain ⟨u, hu⟩ := exists_contraction_mk_eq e w
      exact ⟨⟨u, (not_isContractedBy_iff e).2 ⟨w, hu⟩⟩,
        eq_of_forall_mk_sigmaMk_eq fun z ↦ (hspec _ z).symm.trans (hu z)⟩

/-- The contraction map sends the point `z` of the sphere of a kept component `v` of `C` to the
point `z` of the sphere of `forgetComponentEquiv e v`. -/
@[simp]
theorem contraction_mk_forgetComponentEquiv (v : {v : C.V // ¬ C.IsContractedBy e v})
    (z : OnePoint ℂ) :
    C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨forgetComponentEquiv e v, z⟩ :=
  ((not_isContractedBy_iff e).1 v.property).choose_spec z

/-- The contraction map sends the point `z` of the sphere of `(forgetComponentEquiv e).symm w` to
the point `z` of the sphere of `w`. -/
theorem contraction_mk_forgetComponentEquiv_symm (w : (C.forget e).V) (z : OnePoint ℂ) :
    C.contraction e (Quotient.mk _ ⟨(forgetComponentEquiv e).symm w, z⟩) =
      Quotient.mk _ ⟨w, z⟩ := by
  rw [contraction_mk_forgetComponentEquiv, Equiv.apply_symm_apply]

/-- `forgetComponentEquiv e v` is the only component of `C.forget e` as which the contraction map
keeps `v` in coordinates. -/
theorem forgetComponentEquiv_eq_iff {v : {v : C.V // ¬ C.IsContractedBy e v}}
    {w : (C.forget e).V} :
    forgetComponentEquiv e v = w ↔
      ∀ z : OnePoint ℂ, C.contraction e (Quotient.mk _ ⟨v, z⟩) = Quotient.mk _ ⟨w, z⟩ := by
  refine ⟨fun h z ↦ h ▸ contraction_mk_forgetComponentEquiv e v z, fun h ↦ ?_⟩
  exact eq_of_forall_mk_sigmaMk_eq fun z ↦
    (contraction_mk_forgetComponentEquiv e v z).symm.trans (h z)

/-- The projection onto the component `forgetComponentEquiv e v` of `C.forget e` of the image of a
point `x` under the contraction map is the projection of `x` onto `v`. -/
@[simp]
theorem pointTowardPoint_forget_forgetComponentEquiv (v : {v : C.V // ¬ C.IsContractedBy e v})
    (x : GluedCurve C.data) :
    (C.forget e).pointTowardPoint (forgetComponentEquiv e v) (C.contraction e x) =
      C.pointTowardPoint v x :=
  pointTowardPoint_forget_of_contraction_mk_eq e (contraction_mk_forgetComponentEquiv e v) x

/-- The projection of the mark of `l` onto the component `forgetComponentEquiv e v` of
`C.forget e` is the projection of the mark of `e l` of `C` onto `v`. -/
@[simp]
theorem pointToward_forget_forgetComponentEquiv (v : {v : C.V // ¬ C.IsContractedBy e v})
    (l : L') :
    (C.forget e).pointToward (forgetComponentEquiv e v) l = C.pointToward v (e l) :=
  pointToward_forget_of_contraction_mk_eq e (contraction_mk_forgetComponentEquiv e v) l

/-- **The fibres of the contraction map.** Two points of the glued curve of `C` have the same
image under the contraction map of forgetting the marks outside the range of `e` exactly when
they have the same projection onto every component of `C` that this map does not collapse. -/
theorem contraction_eq_contraction_iff {x y : GluedCurve C.data} :
    C.contraction e x = C.contraction e y ↔
      ∀ v, ¬ C.IsContractedBy e v → C.pointTowardPoint v x = C.pointTowardPoint v y := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ eq_of_forall_pointTowardPoint_eq fun w ↦ ?_⟩
  · obtain ⟨w, hw⟩ := (not_isContractedBy_iff e).1 hv
    rw [← pointTowardPoint_forget_of_contraction_mk_eq e hw x, h,
      pointTowardPoint_forget_of_contraction_mk_eq e hw y]
  · obtain ⟨u, hu⟩ := exists_contraction_mk_eq e w
    rw [pointTowardPoint_forget_of_contraction_mk_eq e hu,
      pointTowardPoint_forget_of_contraction_mk_eq e hu]
    exact h u ((not_isContractedBy_iff e).2 ⟨w, hu⟩)

variable (C) in
/-- **Some component is not contracted.** Whatever labels remain, the contraction map of
forgetting marks keeps some component of `C` in coordinates. -/
theorem exists_not_isContractedBy : ∃ v : C.V, ¬ C.IsContractedBy e v := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (C.forget e).V)
  obtain ⟨u, hu⟩ := exists_contraction_mk_eq e w
  exact ⟨u, (not_isContractedBy_iff e).2 ⟨w, hu⟩⟩

variable (C) in
/-- **The criterion needs three labels.** With fewer than three labels left, no three labels have
marks with pairwise distinct projections onto any component, yet some component is not
contracted: the stabilization may stop at a single component, which no step contracts. So
`TreeCurve.isContractedBy_iff_not_exists_injective_pointToward` fails without its hypothesis
on the number of labels. -/
theorem exists_not_isContractedBy_and_not_exists_injective_pointToward [Fintype L']
    (h : Fintype.card L' < 3) :
    ∃ v : C.V, ¬ C.IsContractedBy e v ∧
      ¬ ∃ q : Fin 3 ↪ L', Function.Injective fun k ↦ C.pointToward v (e (q k)) := by
  obtain ⟨v, hv⟩ := C.exists_not_isContractedBy e
  exact ⟨v, hv, fun ⟨q, _⟩ ↦ h.not_ge (by simpa using Fintype.card_le_of_embedding q)⟩

/-- With no label left, a sphere with marks labelled by its own points is not contracted,
although no three labels have marks with pairwise distinct projections onto it. -/
example := exists_not_isContractedBy_and_not_exists_injective_pointToward
  (ofConfig (.refl (OnePoint ℂ))) (Function.Embedding.ofIsEmpty (α := Empty)) (by simp)

variable (C) in
/-- **An injective contraction collapses no component.** If the contraction map of forgetting the
marks outside the range of `e` is injective, then no component of `C` is contracted by it. -/
theorem not_isContractedBy_of_injective_contraction (h : Function.Injective (C.contraction e))
    (v : C.V) :
    ¬ C.IsContractedBy e v := by
  intro hv
  obtain ⟨_, hx⟩ := (isContractedBy_iff e).1 hv
  exact C.not_forall_mk_sigmaMk_eq v _ fun z ↦ h ((hx z).trans (hx OnePoint.infty).symm)

variable (C) in
/-- **The contraction is injective exactly when it collapses no component.** The contraction map
of forgetting the marks outside the range of `e` is injective exactly when no component of `C` is
contracted by it, whatever the number of remaining labels. -/
theorem injective_contraction_iff_forall_not_isContractedBy :
    Function.Injective (C.contraction e) ↔ ∀ v : C.V, ¬ C.IsContractedBy e v :=
  ⟨C.not_isContractedBy_of_injective_contraction e, fun h _ _ hxy ↦
    eq_of_forall_pointTowardPoint_eq fun v ↦ (contraction_eq_contraction_iff e).1 hxy v (h v)⟩

end Components

/-! ### Forgetting no mark of a stable tree -/

section Stable

variable {C}

variable [Fintype L]

/-- **Forgetting no mark of a stable tree contracts no component.** If `C` is stable and the
embedding of labels `e : L' ↪ L` is surjective, then no component of `C` is contracted by
`C.contraction e`. -/
theorem not_isContractedBy_of_surjective (hC : C.IsStable) (he : Function.Surjective e)
    (v : C.V) : ¬ C.IsContractedBy e v := by
  have := Fintype.ofInjective e e.injective
  exact C.not_isContractedBy_of_injective_contraction e
    (C.injective_contraction_of_isStable_reindex e
      ((isStable_reindex_iff_of_surjective C e he).2 hC)) v

end Stable

end TreeCurve

end SymplecticGeometry.StableCurve

end
