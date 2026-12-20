/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

/-!
# Points of a realization with a given support

For a face `σ` of an abstract simplicial complex `K`, the points of the realization of `K` whose
barycentric coordinates have support exactly `σ` form the open simplex of `σ`, and those whose
support lies in `σ` form its closed simplex, the range of the face inclusion of `σ`. This file
shows that the closed simplex is the closure of the open one, and names the face that the support
of a point is.

## Main definitions

* `AbstractSimplicialComplex.supportFace`: the support of the barycentric coordinates of a point
  of the realization, as a face of `K`.

## Main results

* `AbstractSimplicialComplex.closure_setOf_support_eq`: the closure of the set of points with
  support `σ` is the set of points with support in `σ`.

The two sets are the open and the closed cell of `σ` in Tau Ceti's CW structure
`realizationCWComplex` on the realization (`openCell_realizationCellEquiv_symm`,
`closedCell_realizationCellEquiv_symm`), so the result is Mathlib's
`Topology.RelCWComplex.closure_openCell_eq_closedCell` for that cell.
-/

public section

open Set TauCeti.SetLike

namespace AbstractSimplicialComplex

variable {ι : Type*}

/-- The support of the barycentric coordinates of a point `x` of the realization of `K`, as a
face of `K`: the face whose open simplex contains `x`. -/
def supportFace {K : AbstractSimplicialComplex ι} (x : Realization K) : Face K :=
  ⟨x.val.support, support_mem K x⟩

/-- The face `supportFace x` is the support of the barycentric coordinates of `x`. -/
@[simp]
theorem coe_supportFace {K : AbstractSimplicialComplex ι} (x : Realization K) :
    (supportFace x).val = x.val.support :=
  (rfl)

/-- The face `supportFace x` lies in a face `σ` exactly when the barycentric coordinates of `x`
are supported in `σ`. -/
@[simp]
theorem supportFace_le_iff {K : AbstractSimplicialComplex ι} {x : Realization K} {σ : Face K} :
    supportFace x ≤ σ ↔ x.val.support ⊆ σ.val := by
  rw [face_le_iff, coe_supportFace]

/-- The face `supportFace x` is `σ` exactly when the barycentric coordinates of `x` have
support `σ`. -/
@[simp]
theorem supportFace_eq_iff {K : AbstractSimplicialComplex ι} {x : Realization K} {σ : Face K} :
    supportFace x = σ ↔ x.val.support = σ.val := by
  rw [Subtype.ext_iff, coe_supportFace]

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
