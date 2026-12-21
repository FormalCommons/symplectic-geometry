/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

/-!
# Points of a realization with a given support

For a face `σ` of an abstract simplicial complex `K`, the points of the realization of `K` whose
barycentric coordinates have support exactly `σ` form the open simplex of `σ`, and those whose
support lies in `σ` form its closed simplex, the range of the face inclusion of `σ`. This file
shows that the closed simplex is the closure of the open one, and says when Tau Ceti's
`AbstractSimplicialComplex.carrier` of a point, the face that its support is, lies in or equals
a given face. It also names the polyhedron of a precomplex `M` in the realization, the set of
points whose support is a face of `M`, shows that it grows with `M`, that it depends only on the
faces that `M` shares with `K`, that it is closed, and that the polyhedron of `K` itself is the
whole realization.

## Main results

* `AbstractSimplicialComplex.realizationPolyhedron`: the polyhedron of a precomplex `M` in the
  realization of `K`, the set of points whose support is a face of `M`.
* `AbstractSimplicialComplex.realizationPolyhedron_mono`: for precomplexes `P ≤ Q`, the
  polyhedron of `P` lies in that of `Q`.
* `AbstractSimplicialComplex.realizationPolyhedron_inf_self`: the polyhedron of `M` is that of
  `M ⊓ K`.
* `AbstractSimplicialComplex.isClosed_realizationPolyhedron`: the polyhedron of every precomplex
  is closed, by Tau Ceti's `AbstractSimplicialComplex.isClosed_setOf_support_mem`.
* `AbstractSimplicialComplex.closure_setOf_support_eq`: the closure of the set of points with
  support `σ` is the set of points with support in `σ`.

In `closure_setOf_support_eq`, the set of points with support `σ` and the set of points with
support in `σ` are the open and the closed cell of `σ` in Tau Ceti's CW structure
`realizationCWComplex` on the realization (`openCell_realizationCellEquiv_symm`,
`closedCell_realizationCellEquiv_symm`), so `closure_setOf_support_eq` is Mathlib's
`Topology.RelCWComplex.closure_openCell_eq_closedCell` for that cell.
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

/-- The polyhedron of `K` itself is the whole realization of `K`: the barycentric support of
every point is a face of `K`. -/
@[simp]
theorem realizationPolyhedron_self (K : AbstractSimplicialComplex ι) :
    realizationPolyhedron K K.toPreAbstractSimplicialComplex = univ :=
  eq_univ_of_forall (support_mem K)

/-- The polyhedron of a precomplex `P` in the realization of `K` is that of the faces that `P`
and `K` have in common, since every barycentric support is a face of `K`. -/
theorem realizationPolyhedron_inf_self (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) :
    realizationPolyhedron K (P ⊓ K.toPreAbstractSimplicialComplex) =
      realizationPolyhedron K P := by
  ext x
  simp [support_mem]

/-- The polyhedron of every precomplex `P` is closed in the realization of `K`. -/
theorem isClosed_realizationPolyhedron (K : AbstractSimplicialComplex ι)
    (P : PreAbstractSimplicialComplex ι) : IsClosed (realizationPolyhedron K P) := by
  rw [← realizationPolyhedron_inf_self, realizationPolyhedron_def]
  exact isClosed_setOf_support_mem inf_le_right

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
theorem closure_setOf_support_eq {K : AbstractSimplicialComplex ι} {σ : Finset ι} (hσ : σ ∈ K) :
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

end AbstractSimplicialComplex

end
