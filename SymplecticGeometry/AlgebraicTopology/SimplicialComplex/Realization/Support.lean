/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic

/-!
# Points of a realization with a given support

For a face `σ` of an abstract simplicial complex `K`, the points of the realization of `K` whose
barycentric coordinates have support exactly `σ` form the open simplex of `σ`, and those whose
support lies in `σ` form its closed simplex, the range of the face inclusion of `σ`. This file
shows that the closed simplex is the closure of the open one, and says when Tau Ceti's
`AbstractSimplicialComplex.carrier` of a point, the face that its support is, lies in or equals
a given face. It also names the polyhedron of a precomplex `M` in the realization, the set of
points whose support is a face of `M`, shows that it grows with `M`, that a subcomplex of `K` is
determined by its polyhedron, and that the polyhedron of `K` itself is the whole realization.
Polyhedra are closed, and taking polyhedra turns `⊔` and `⊓` of precomplexes into `∪` and `∩`.
For an embedding `f` of vertices with `K.map f ≤ L`, the realization of `K` is homeomorphic to
the polyhedron of `K.map f` in the realization of `L`, by pushing barycentric coordinates forward
along `f`.

## Main results

* `AbstractSimplicialComplex.realizationPolyhedron`: the polyhedron of a precomplex `M` in the
  realization of `K`, the set of points whose support is a face of `M`.
* `AbstractSimplicialComplex.realizationPolyhedron_mono`: for precomplexes `P ≤ Q`, the
  polyhedron of `P` lies in that of `Q`.
* `AbstractSimplicialComplex.isClosed_realizationPolyhedron`: polyhedra are closed.
* `AbstractSimplicialComplex.realizationPolyhedron_sup`,
  `AbstractSimplicialComplex.realizationPolyhedron_inf`: the polyhedra of `M ⊔ N` and `M ⊓ N`.
* `AbstractSimplicialComplex.realizationPolyhedron_subset_realizationPolyhedron_iff`,
  `AbstractSimplicialComplex.realizationPolyhedron_inj`: for subcomplexes of `K`, the converse,
  so that two subcomplexes with the same polyhedron are equal.
* `AbstractSimplicialComplex.realizationHomeomorphPolyhedronMap`: for an embedding `f` of
  vertices with `K.map f ≤ L`, the homeomorphism from the realization of `K` onto the polyhedron
  of `K.map f` in the realization of `L`. It is Tau Ceti's
  `PreAbstractSimplicialComplex.realizationRelabelingHomeomorph` with its target written as a
  polyhedron.
* `AbstractSimplicialComplex.closure_setOf_support_eq_setOf_support_subset`: the closure of the
  set of points with support `σ` is the set of points with support in `σ`. Tau Ceti's
  `AbstractSimplicialComplex.closure_setOf_support_eq` writes the latter as the range of the
  inclusion of the face.

In `closure_setOf_support_eq_setOf_support_subset`, the set of points with support `σ` and the set
of points with support in `σ` are the open and the closed cell of `σ` in Tau Ceti's CW structure
`realizationCWComplex` on the realization (`openCell_realizationCellEquiv_symm`,
`closedCell_realizationCellEquiv_symm`), so `closure_setOf_support_eq_setOf_support_subset` is
Mathlib's `Topology.RelCWComplex.closure_openCell_eq_closedCell` for that cell.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

open Set TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- The polyhedron of a precomplex `M` in the realization of `K`: the points of `|K|` whose
barycentric support is a face of `M`. Since every support is a face of `K`, `M` need not be
`≤ K`: in general this is the polyhedron of the faces that `M` and `K` have in common. -/
def realizationPolyhedron (K : AbstractSimplicialComplex ι) (M : PreAbstractSimplicialComplex ι) :
    Set (Realization K) :=
  {x | x.val.support ∈ M}

theorem realizationPolyhedron_def (K : AbstractSimplicialComplex ι)
    (M : PreAbstractSimplicialComplex ι) :
    realizationPolyhedron K M = {x | x.val.support ∈ M} :=
  (rfl)

@[simp]
theorem mem_realizationPolyhedron {K : AbstractSimplicialComplex ι}
    {M : PreAbstractSimplicialComplex ι} {x : Realization K} :
    x ∈ realizationPolyhedron K M ↔ x.val.support ∈ M :=
  Iff.rfl

/-- The polyhedron of the empty precomplex `⊥` is empty: no point has its barycentric support
in `⊥`. -/
@[simp]
theorem realizationPolyhedron_bot (K : AbstractSimplicialComplex ι) :
    realizationPolyhedron K ⊥ = ∅ := by
  ext x
  simp [PreAbstractSimplicialComplex.notMem_bot]

/-- For precomplexes `P ≤ Q`, the polyhedron of `P` in the realization of `K` lies in that
of `Q`. -/
@[gcongr]
theorem realizationPolyhedron_mono {K : AbstractSimplicialComplex ι}
    {P Q : PreAbstractSimplicialComplex ι} (h : P ≤ Q) :
    realizationPolyhedron K P ⊆ realizationPolyhedron K Q :=
  fun _ hx ↦ mem_of_le_of_mem h hx

/-- The polyhedron of a precomplex is closed in the realization of `K`: this is Tau Ceti's
`AbstractSimplicialComplex.isClosed_setOf_support_mem`. -/
theorem isClosed_realizationPolyhedron (K : AbstractSimplicialComplex ι)
    (M : PreAbstractSimplicialComplex ι) : IsClosed (realizationPolyhedron K M) := by
  rw [realizationPolyhedron_def]
  exact isClosed_setOf_support_mem M

/-- The polyhedron of `M ⊔ N` is the union of the polyhedra of `M` and `N`. -/
@[simp]
theorem realizationPolyhedron_sup (K : AbstractSimplicialComplex ι)
    (M N : PreAbstractSimplicialComplex ι) :
    realizationPolyhedron K (M ⊔ N) = realizationPolyhedron K M ∪ realizationPolyhedron K N := by
  ext x
  simp only [mem_realizationPolyhedron, PreAbstractSimplicialComplex.mem_sup, mem_union]

/-- The polyhedron of `M ⊓ N` is the intersection of the polyhedra of `M` and `N`. -/
@[simp]
theorem realizationPolyhedron_inf (K : AbstractSimplicialComplex ι)
    (M N : PreAbstractSimplicialComplex ι) :
    realizationPolyhedron K (M ⊓ N) = realizationPolyhedron K M ∩ realizationPolyhedron K N := by
  ext x
  simp only [mem_realizationPolyhedron, PreAbstractSimplicialComplex.mem_inf, mem_inter_iff]

/-- For a subcomplex `P ≤ K`, the polyhedron of `P` in the realization of `K` lies in that of a
precomplex `Q` exactly when `P ≤ Q`: every face of `P` is the support of a point of `|K|`, its
barycentre. -/
theorem realizationPolyhedron_subset_realizationPolyhedron_iff {K : AbstractSimplicialComplex ι}
    {P Q : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex) :
    realizationPolyhedron K P ⊆ realizationPolyhedron K Q ↔ P ≤ Q := by
  refine ⟨fun h σ hσ ↦ ?_, realizationPolyhedron_mono⟩
  obtain ⟨x, hx⟩ := exists_support_eq (mem_of_le_of_mem hP hσ)
  have hxQ : x ∈ realizationPolyhedron K Q := h (by rwa [mem_realizationPolyhedron, hx])
  rwa [mem_realizationPolyhedron, hx] at hxQ

/-- Two subcomplexes `P Q ≤ K` have the same polyhedron in the realization of `K` exactly when
they are equal. -/
theorem realizationPolyhedron_inj {K : AbstractSimplicialComplex ι}
    {P Q : PreAbstractSimplicialComplex ι} (hP : P ≤ K.toPreAbstractSimplicialComplex)
    (hQ : Q ≤ K.toPreAbstractSimplicialComplex) :
    realizationPolyhedron K P = realizationPolyhedron K Q ↔ P = Q := by
  simp only [subset_antisymm_iff, le_antisymm_iff,
    realizationPolyhedron_subset_realizationPolyhedron_iff hP,
    realizationPolyhedron_subset_realizationPolyhedron_iff hQ]

/-- The polyhedron of `K` itself is the whole realization of `K`: the barycentric support of
every point is a face of `K`. -/
@[simp]
theorem realizationPolyhedron_self (K : AbstractSimplicialComplex ι) :
    realizationPolyhedron K K.toPreAbstractSimplicialComplex = univ :=
  eq_univ_of_forall (support_mem K)

/-- The carrier of a point `x` of the realization of `K` lies in a face `σ` exactly when the
barycentric coordinates of `x` are supported in `σ`. -/
@[simp]
theorem carrier_le_iff {K : AbstractSimplicialComplex ι} {x : Realization K} {σ : Face K} :
    carrier K x ≤ σ ↔ x.val.support ⊆ σ.val := by
  rw [face_le_iff, carrier_val]

/-- The carrier of a point `x` of the realization of `K` is the face `σ` exactly when the
barycentric coordinates of `x` have support `σ`. -/
@[simp]
theorem carrier_eq_iff {K : AbstractSimplicialComplex ι} {x : Realization K} {σ : Face K} :
    carrier K x = σ ↔ x.val.support = σ.val := by
  rw [Subtype.ext_iff, carrier_val]

/-- In the realization of `K`, the closure of the set of points whose barycentric coordinates
have support exactly the face `σ` is the set of points whose support lies in `σ`. -/
theorem closure_setOf_support_eq_setOf_support_subset {K : AbstractSimplicialComplex ι}
    {σ : Finset ι} (hσ : σ ∈ K) :
    closure {y : Realization K | y.val.support = σ} = {y | y.val.support ⊆ σ} := by
  classical
  let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  let := realizationCWComplex K
  have hne : σ.Nonempty := K.isRelLowerSet_faces.prop_of_mem hσ
  let c : RealizationCell K (σ.card - 1) :=
    ⟨⟨σ, hσ⟩, (Nat.sub_add_cancel (Finset.card_pos.mpr hne)).symm⟩
  have := Topology.RelCWComplex.closure_openCell_eq_closedCell
    (C := (univ : Set (Realization K))) (j := (realizationCellEquiv K _).symm c)
  rwa [openCell_realizationCellEquiv_symm, closedCell_realizationCellEquiv_symm] at this

section Map

variable {β : Type*} [DecidableEq β] (K : AbstractSimplicialComplex ι)
  {L : AbstractSimplicialComplex β} (f : ι ↪ β)

/-- For an embedding `f` of vertices with `K.map f ≤ L`, the homeomorphism from the realization
of `K` onto the polyhedron of `K.map f` in the realization of `L`. It pushes barycentric
coordinates forward along `f` (`coe_realizationHomeomorphPolyhedronMap_apply_val`). -/
noncomputable def realizationHomeomorphPolyhedronMap
    (h : K.toPreAbstractSimplicialComplex.map f ≤ L.toPreAbstractSimplicialComplex) :
    Realization K ≃ₜ realizationPolyhedron L (K.toPreAbstractSimplicialComplex.map f) :=
  (K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph f rfl rfl h).trans
    (Homeomorph.setCongr
      (realizationPolyhedron_def L (K.toPreAbstractSimplicialComplex.map f)).symm)

variable {K f} (h : K.toPreAbstractSimplicialComplex.map f ≤ L.toPreAbstractSimplicialComplex)

/-- `realizationHomeomorphPolyhedronMap` pushes barycentric coordinates forward along `f`. -/
@[simp]
theorem coe_realizationHomeomorphPolyhedronMap_apply_val (x : Realization K) :
    ((realizationHomeomorphPolyhedronMap K f h x : Realization L) : β →₀ ℝ) =
      Finsupp.mapDomain f x.val := by
  rw [realizationHomeomorphPolyhedronMap, Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_val f rfl rfl h x

/-- The inverse of `realizationHomeomorphPolyhedronMap` pulls barycentric coordinates back
along `f`. -/
@[simp]
theorem realizationHomeomorphPolyhedronMap_symm_apply_val
    (z : realizationPolyhedron L (K.toPreAbstractSimplicialComplex.map f)) :
    ((realizationHomeomorphPolyhedronMap K f h).symm z).val =
      Finsupp.comapDomain f (z : Realization L).val f.injective.injOn := by
  rw [realizationHomeomorphPolyhedronMap, Homeomorph.symm_trans_apply,
    Homeomorph.setCongr_symm_apply]
  exact K.toPreAbstractSimplicialComplex.realizationRelabelingHomeomorph_symm_val f rfl rfl h _

end Map

end AbstractSimplicialComplex

end
