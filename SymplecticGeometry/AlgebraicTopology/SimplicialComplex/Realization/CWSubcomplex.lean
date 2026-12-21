/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
public import TauCeti.Topology.CWComplex.Classical.Subcomplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support

/-!
# Polyhedra of subcomplexes as CW subcomplexes and CW pairs

Let `K` be an abstract simplicial complex on a linearly ordered vertex type, so that its
realization carries the CW structure `AbstractSimplicialComplex.realizationCWComplex K`, whose
`n`-cells are the faces of `K` with `n + 1` vertices. For a family `M` of finite sets of vertices
closed under nonempty subsets (a `PreAbstractSimplicialComplex`), the points of `|K|` whose
barycentric support lies in `M` form the polyhedron of `M` in `|K|`.

This file shows that this polyhedron is a CW subcomplex of `|K|`, whose cells are the cells of
`|K|` with vertex set in `M`, and that for `L ≤ M` the polyhedron of `M` is a CW complex relative
to the polyhedron of `L`, whose `n`-cells are the faces with `n + 1` vertices in `M` and not in `L`,
with the characteristic maps of `|K|`. This is the form in which cellular invariants of the pair
of polyhedra, such as relative cellular homology, are computed from the simplicial structure.

## Main definitions and results

* `AbstractSimplicialComplex.realizationSubcomplex K M`: the polyhedron of `M` in `|K|`, as a CW
  subcomplex of `realizationCWComplex K`; its carrier and cells are given by
  `AbstractSimplicialComplex.coe_realizationSubcomplex` and
  `AbstractSimplicialComplex.mem_realizationSubcomplex_I_iff`, and it is monotone in `M`
  (`AbstractSimplicialComplex.realizationSubcomplex_mono`).
* `AbstractSimplicialComplex.realizationSubcomplexHomeomorph K M`: the carrier of
  `realizationSubcomplex K M` is homeomorphic, by the identity on points, to the subtype of points
  of `|K|` whose barycentric support lies in `M`.
* `AbstractSimplicialComplex.realizationSubcomplexOfLE K h`: for `h : L ≤ M`, the polyhedron of
  `L` as a CW subcomplex of the polyhedron of `M`; this is Tau Ceti's
  `Topology.RelCWComplex.Subcomplex.ofLE`, copied by Mathlib's `Subcomplex.copy` so that its
  carrier is the polyhedron of `L` by definition.
* `AbstractSimplicialComplex.realizationSubcomplexRelCWComplex K h`: the CW structure on the
  polyhedron of `M` relative to that of `L`, Tau Ceti's
  `Topology.RelCWComplex.Subcomplex.relCWComplex` for `realizationSubcomplexOfLE K h`.
* `AbstractSimplicialComplex.realizationSubcomplexRelCWComplexCellEquiv K h n`: its `n`-cells
  are the cells `c : RealizationCell K n` with `c.val.val ∈ M` and `c.val.val ∉ L`, and its
  characteristic maps are those of these cells
  (`AbstractSimplicialComplex.map_realizationSubcomplexRelCWComplex`), and so are its open cells,
  closed cells and cell frontiers
  (`AbstractSimplicialComplex.openCell_realizationSubcomplexRelCWComplex` and its siblings).
* `AbstractSimplicialComplex.finite_realizationSubcomplexRelCWComplex`: the relative structure is
  finite when `realizationCWComplex K` is; likewise for finite type and finite dimension.

The definitions `realizationSubcomplexOfLE` and `realizationSubcomplexRelCWComplex` are exposed,
so that Tau Ceti's lemmas about `Topology.RelCWComplex.Subcomplex.relCWComplex` apply to the pair
in other files too.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1 (simplicial
  complexes as CW complexes) and Section 2.2 (CW pairs).
-/

public section

noncomputable section

open Set Topology

namespace AbstractSimplicialComplex

variable {ι : Type*} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

/-- The polyhedron of a family `M` of finite vertex sets closed under nonempty subsets, the
points of `|K|` whose barycentric support lies in `M`, as a CW subcomplex of the CW structure
`realizationCWComplex K` on `|K|`. Its cells are the cells of `|K|` whose vertex set lies in `M`.
The family `M` need not consist of faces of `K`: only its faces of `K` contribute. -/
def realizationSubcomplex (M : PreAbstractSimplicialComplex ι) :
    letI := realizationCWComplex K
    CWComplex.Subcomplex (univ : Set (Realization K)) :=
  letI := realizationCWComplex K
  CWComplex.Subcomplex.mk' univ (realizationPolyhedron K M)
    (fun n ↦ {c | (realizationCellEquiv K n c).val.val ∈ M})
    (fun n c ↦ by
      intro x hx
      rw [← (realizationCellEquiv K n).symm_apply_apply c.val,
        closedCell_realizationCellEquiv_symm] at hx
      exact mem_realizationPolyhedron.mpr <| M.isRelLowerSet_faces.mem_of_le c.property hx
        (K.isRelLowerSet_faces.prop_of_mem (support_mem K x)))
    (by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq, mem_realizationPolyhedron]
      constructor
      · rintro ⟨n, c, hx⟩
        rw [← (realizationCellEquiv K n).symm_apply_apply c.val,
          openCell_realizationCellEquiv_symm, mem_ofPred_eq] at hx
        exact hx ▸ c.property
      · intro hx
        obtain ⟨n, c, hxc⟩ := mem_iUnion₂.mp
          ((CWComplex.iUnion_openCell_eq_complex (C := (univ : Set (Realization K)))).superset
            (mem_univ x))
        refine ⟨n, ⟨c, ?_⟩, hxc⟩
        rw [← (realizationCellEquiv K n).symm_apply_apply c,
          openCell_realizationCellEquiv_symm, mem_ofPred_eq] at hxc
        rw [mem_ofPred_eq, ← hxc]
        exact hx)

variable {K}

/-- The carrier of `realizationSubcomplex K M` is the set of points of `|K|` whose barycentric
support lies in `M`. -/
@[simp]
theorem coe_realizationSubcomplex (M : PreAbstractSimplicialComplex ι) :
    letI := realizationCWComplex K
    (realizationSubcomplex K M : Set (Realization K)) = realizationPolyhedron K M :=
  (rfl)

/-- A point of `|K|` lies in `realizationSubcomplex K M` exactly when its barycentric support
lies in `M`. -/
@[simp]
theorem mem_realizationSubcomplex {M : PreAbstractSimplicialComplex ι} {x : Realization K} :
    letI := realizationCWComplex K
    x ∈ realizationSubcomplex K M ↔ x.val.support ∈ M :=
  mem_realizationPolyhedron

variable (K) in
/-- The carrier of `realizationSubcomplex K M` is homeomorphic, by the identity on points, to the
polyhedron `realizationPolyhedron K M` of the points of `|K|` whose barycentric support lies in
`M`. -/
def realizationSubcomplexHomeomorph (M : PreAbstractSimplicialComplex ι) :
    letI := realizationCWComplex K
    realizationSubcomplex K M ≃ₜ realizationPolyhedron K M :=
  letI := realizationCWComplex K
  (Homeomorph.refl (Realization K)).subtype fun _ ↦
    mem_realizationSubcomplex.trans mem_realizationPolyhedron.symm

/-- The homeomorphism `realizationSubcomplexHomeomorph K M` is the identity on points. -/
@[simp]
theorem coe_realizationSubcomplexHomeomorph_apply {M : PreAbstractSimplicialComplex ι}
    (x : letI := realizationCWComplex K; realizationSubcomplex K M) :
    letI := realizationCWComplex K
    (realizationSubcomplexHomeomorph K M x : Realization K) = x :=
  Homeomorph.subtype_apply_coe _ _ x

/-- The inverse of the homeomorphism `realizationSubcomplexHomeomorph K M` is the identity on
points. -/
@[simp]
theorem coe_realizationSubcomplexHomeomorph_symm_apply {M : PreAbstractSimplicialComplex ι}
    (x : realizationPolyhedron K M) :
    letI := realizationCWComplex K
    ((realizationSubcomplexHomeomorph K M).symm x : Realization K) = x :=
  Homeomorph.subtype_symm_apply_coe _ _ x

/-- An `n`-cell of `|K|` is a cell of `realizationSubcomplex K M` exactly when its vertex set
lies in `M`. -/
@[simp]
theorem mem_realizationSubcomplex_I_iff {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    (c : (realizationCWComplex K).cell n) :
    letI := realizationCWComplex K
    c ∈ (realizationSubcomplex K M).I n ↔ (realizationCellEquiv K n c).val.val ∈ M :=
  Iff.rfl

/-- The CW subcomplex `realizationSubcomplex K M` is monotone in `M`. -/
theorem realizationSubcomplex_mono {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    letI := realizationCWComplex K
    realizationSubcomplex K L ≤ realizationSubcomplex K M := by
  let := realizationCWComplex K
  rw [← SetLike.coe_subset_coe, coe_realizationSubcomplex, coe_realizationSubcomplex]
  exact realizationPolyhedron_mono h

variable (K)

/-- For `L ≤ M`, the polyhedron of `L` in `|K|` as a CW subcomplex of the polyhedron of `M`.
This is Tau Ceti's `Topology.RelCWComplex.Subcomplex.ofLE`, copied so that its carrier is
`realizationSubcomplex K L` by definition. -/
@[expose]
def realizationSubcomplexOfLE {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    letI := realizationCWComplex K
    RelCWComplex.Subcomplex (realizationSubcomplex K M : Set (Realization K)) :=
  letI := realizationCWComplex K
  (RelCWComplex.Subcomplex.ofLE (realizationSubcomplex_mono (K := K) h)).copy
    (realizationSubcomplex K L) (RelCWComplex.Subcomplex.coe_ofLE _).symm
    (fun n ↦ Subtype.val ⁻¹' (realizationSubcomplex K L).I n)
    (funext fun n ↦ (RelCWComplex.Subcomplex.ofLE_I _ n).symm)

/-- The carrier of `realizationSubcomplexOfLE K h` is the polyhedron of `L` in `|K|`. -/
@[simp]
theorem coe_realizationSubcomplexOfLE {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    letI := realizationCWComplex K
    (realizationSubcomplexOfLE K h : Set (Realization K)) = realizationSubcomplex K L :=
  (rfl)

/-- The `n`-cells of `realizationSubcomplexOfLE K h` are the `n`-cells of the polyhedron of `M`
that are cells of the polyhedron of `L`. -/
@[simp]
theorem realizationSubcomplexOfLE_I {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) (n : ℕ) :
    letI := realizationCWComplex K
    (realizationSubcomplexOfLE K h).I n =
      (Subtype.val : (realizationSubcomplex K M).I n → (realizationCWComplex K).cell n) ⁻¹'
        (realizationSubcomplex K L).I n :=
  (rfl)

/-- For `L ≤ M`, the CW structure on the polyhedron of `M` in `|K|` relative to the polyhedron
of `L`: its `n`-cells are the `n`-cells of `|K|` with vertex set in `M` but not in `L`
(`realizationSubcomplexRelCWComplexCellEquiv`), with the characteristic maps of `|K|`
(`map_realizationSubcomplexRelCWComplex`). -/
@[expose, instance_reducible]
def realizationSubcomplexRelCWComplex {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    letI := realizationCWComplex K
    RelCWComplex (realizationSubcomplex K M : Set (Realization K)) (realizationSubcomplex K L) :=
  letI := realizationCWComplex K
  (realizationSubcomplexOfLE K h).relCWComplex

/-- The `n`-cells of the polyhedron of `M` relative to the polyhedron of `L` are the cells
`c : RealizationCell K n` whose vertex set lies in `M` but not in `L`. -/
def realizationSubcomplexRelCWComplexCellEquiv {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) (n : ℕ) :
    @RelCWComplex.cell _ _ _ _ (realizationSubcomplexRelCWComplex K h) n ≃
      {c : RealizationCell K n // c.val.val ∈ M ∧ c.val.val ∉ L} :=
  letI := realizationCWComplex K
  ((realizationSubcomplexOfLE K h).relCWComplexCellEquiv n).trans <|
    (Equiv.subtypeSubtypeEquivSubtypeInter
      (· ∈ (realizationSubcomplex K M).I n) (· ∉ (realizationSubcomplex K L).I n)).trans <|
    (realizationCellEquiv K n).subtypeEquiv
      (q := fun c : RealizationCell K n ↦ c.val.val ∈ M ∧ c.val.val ∉ L) fun _ ↦ Iff.rfl
/-- `realizationSubcomplexRelCWComplexCellEquiv` sends a relative `n`-cell to the cell of `|K|`
that it is as a cell of Tau Ceti's relative structure
`(realizationSubcomplexOfLE K h).relCWComplex`,
read through `realizationCellEquiv`. -/
theorem realizationSubcomplexRelCWComplexCellEquiv_apply {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) {n : ℕ} (i : @RelCWComplex.cell _ _ _ _ (realizationSubcomplexRelCWComplex K h) n) :
    letI := realizationCWComplex K
    (realizationSubcomplexRelCWComplexCellEquiv K h n i).val =
      realizationCellEquiv K n (@Subtype.val _ (· ∈ (realizationSubcomplex K M).I n)
        ((realizationSubcomplexOfLE K h).relCWComplexCellEquiv n i).val) :=
  (rfl)

/-- The relative `n`-cell that `realizationSubcomplexRelCWComplexCellEquiv` sends to a cell `c`
of `|K|` is, as a cell of Tau Ceti's relative structure
`(realizationSubcomplexOfLE K h).relCWComplex`, the cell `(realizationCellEquiv K n).symm c`. -/
theorem realizationSubcomplexRelCWComplexCellEquiv_symm_apply
    {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) {n : ℕ}
    (c : {c : RealizationCell K n // c.val.val ∈ M ∧ c.val.val ∉ L}) :
    letI := realizationCWComplex K
    @Subtype.val _ (· ∈ (realizationSubcomplex K M).I n)
        ((realizationSubcomplexOfLE K h).relCWComplexCellEquiv n
          ((realizationSubcomplexRelCWComplexCellEquiv K h n).symm c)).val =
      (realizationCellEquiv K n).symm c.val := by
  have := realizationSubcomplexRelCWComplexCellEquiv_apply K h
    ((realizationSubcomplexRelCWComplexCellEquiv K h n).symm c)
  rw [Equiv.apply_symm_apply] at this
  rw [this, Equiv.symm_apply_apply]

/-- The characteristic maps of the polyhedron of `M` relative to the polyhedron of `L` are the
characteristic maps of the corresponding cells of `|K|`. -/
@[simp]
theorem map_realizationSubcomplexRelCWComplex {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) {n : ℕ} (i : @RelCWComplex.cell _ _ _ _ (realizationSubcomplexRelCWComplex K h) n) :
    @RelCWComplex.map _ _ _ _ (realizationSubcomplexRelCWComplex K h) n i =
      (realizationSubcomplexRelCWComplexCellEquiv K h n i).val.characteristicMap := by
  let := realizationCWComplex K
  refine (RelCWComplex.Subcomplex.map_relCWComplex (realizationSubcomplexOfLE K h) n i).trans ?_
  rw [CWComplex.Subcomplex.map_def, ← map_realizationCellEquiv_symm]
  exact congrArg _ ((realizationCellEquiv K n).symm_apply_apply _).symm

/-- The open cell of a relative `n`-cell of the polyhedron of `M` over the polyhedron of `L` is the
set of points of `|K|` whose barycentric support is the face of that cell. -/
@[simp]
theorem openCell_realizationSubcomplexRelCWComplex {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) {n : ℕ} (i : @RelCWComplex.cell _ _ _ _ (realizationSubcomplexRelCWComplex K h) n) :
    @RelCWComplex.openCell _ _ _ _ (realizationSubcomplexRelCWComplex K h) n i =
      {x : Realization K |
        x.val.support = (realizationSubcomplexRelCWComplexCellEquiv K h n i).val.val.val} := by
  unfold RelCWComplex.openCell
  rw [map_realizationSubcomplexRelCWComplex]
  exact RealizationCell.image_characteristicMap_ball _

/-- The closed cell of a relative `n`-cell of the polyhedron of `M` over the polyhedron of `L` is
the set of points of `|K|` whose barycentric support lies in the face of that cell. -/
@[simp]
theorem closedCell_realizationSubcomplexRelCWComplex {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) {n : ℕ} (i : @RelCWComplex.cell _ _ _ _ (realizationSubcomplexRelCWComplex K h) n) :
    @RelCWComplex.closedCell _ _ _ _ (realizationSubcomplexRelCWComplex K h) n i =
      {x : Realization K |
        x.val.support ⊆ (realizationSubcomplexRelCWComplexCellEquiv K h n i).val.val.val} := by
  unfold RelCWComplex.closedCell
  rw [map_realizationSubcomplexRelCWComplex]
  exact RealizationCell.image_characteristicMap_closedBall _

/-- The frontier of a relative `n`-cell of the polyhedron of `M` over the polyhedron of `L` is the
set of points of `|K|` whose barycentric support is a proper subset of the face of that cell. -/
@[simp]
theorem cellFrontier_realizationSubcomplexRelCWComplex {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) {n : ℕ} (i : @RelCWComplex.cell _ _ _ _ (realizationSubcomplexRelCWComplex K h) n) :
    @RelCWComplex.cellFrontier _ _ _ _ (realizationSubcomplexRelCWComplex K h) n i =
      {x : Realization K |
        x.val.support ⊂ (realizationSubcomplexRelCWComplexCellEquiv K h n i).val.val.val} := by
  unfold RelCWComplex.cellFrontier
  rw [map_realizationSubcomplexRelCWComplex]
  exact RealizationCell.image_characteristicMap_sphere _

/-- The CW structure on the polyhedron of `M` relative to the polyhedron of `L` is finite
dimensional when `realizationCWComplex K` is. -/
theorem finiteDimensional_realizationSubcomplexRelCWComplex
    [letI := realizationCWComplex K; RelCWComplex.FiniteDimensional (univ : Set (Realization K))]
    {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    @RelCWComplex.FiniteDimensional _ _ _ _ (realizationSubcomplexRelCWComplex K h) :=
  letI := realizationCWComplex K
  RelCWComplex.Subcomplex.finiteDimensional_relCWComplex (realizationSubcomplexOfLE K h)

/-- The CW structure on the polyhedron of `M` relative to the polyhedron of `L` is of finite type
when `realizationCWComplex K` is. -/
theorem finiteType_realizationSubcomplexRelCWComplex
    [letI := realizationCWComplex K; RelCWComplex.FiniteType (univ : Set (Realization K))]
    {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    @RelCWComplex.FiniteType _ _ _ _ (realizationSubcomplexRelCWComplex K h) :=
  letI := realizationCWComplex K
  RelCWComplex.Subcomplex.finiteType_relCWComplex (realizationSubcomplexOfLE K h)

/-- The CW structure on the polyhedron of `M` relative to the polyhedron of `L` is finite when
`realizationCWComplex K` is. -/
theorem finite_realizationSubcomplexRelCWComplex
    [letI := realizationCWComplex K; RelCWComplex.Finite (univ : Set (Realization K))]
    {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    @RelCWComplex.Finite _ _ _ _ (realizationSubcomplexRelCWComplex K h) :=
  letI := realizationCWComplex K
  RelCWComplex.Subcomplex.finite_relCWComplex (realizationSubcomplexOfLE K h)

end AbstractSimplicialComplex
