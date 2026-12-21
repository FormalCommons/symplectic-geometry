/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Map

/-!
# The model cell of a simplicial realization

This file is a part of Tau Ceti's file
`TauCeti/AlgebraicTopology/SimplicialComplex/Realization/CWComplex/AlternatingIncidence.lean`,
copied from Tau Ceti at commit `ee9a02b7a01f6109b956246654c114c3b071e632`. It holds the
section `Model` of that file: the cell spanned by all vertices of the full complex on `n + 1`
vertices, the increasing vertex map from it onto an `n`-cell of any complex, and the fact that
this map carries the model cell onto that cell. Tau Ceti uses them to define
`TauCeti.realizationFaceIncidence` and to transport it to every cell.

Changes from Tau Ceti's file: only the section `Model` is copied, with the `variable`, `open`
and `universe` lines it needs; the four declarations, `private` in Tau Ceti, are public here;
and the model cell, `TauCeti.modelCell` in Tau Ceti's file, is named `TauCeti.modelCell'` here,
since `TauCeti.modelCell` is the name of a public declaration of Tau Ceti
(`TauCeti/Analysis/BoundedVariation/Weighted/Cluster/Gaussian/Model/Basic.lean`). The imports are
reduced to the one module these declarations use.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1 (simplicial boundary) and Section 2.2
  (cellular boundary, and the equivalence of simplicial and cellular homology).
-/

public section

noncomputable section

open CategoryTheory Set Topology Topology.RelCWComplex

universe u

namespace TauCeti

open _root_.AbstractSimplicialComplex

variable {ι : Type u} [LinearOrder ι] {K : _root_.AbstractSimplicialComplex ι} {n : ℕ}

section Model

/-- The cell spanned by all vertices of the full complex on `n + 1` vertices. -/
def modelCell' (n : ℕ) :
    RealizationCell (⊤ : _root_.AbstractSimplicialComplex (ULift.{u} (Fin (n + 1)))) n :=
  ⟨⟨Finset.univ, Finset.univ_nonempty⟩, by simp⟩

/-- The vertex map from the full complex on `n + 1` vertices onto the vertices of an `n`-cell,
in increasing order. -/
def modelMap (c : RealizationCell K n) :
    PreAbstractSimplicialComplex.SimplicialMap
      (⊤ : _root_.AbstractSimplicialComplex
        (ULift.{u} (Fin (n + 1)))).toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex where
  toFun k := c.vertexEmbedding k.down
  map_face' _ hσ := K.isRelLowerSet_faces.mem_of_le c.val.property
    (Finset.image_subset_iff.2 fun _ _ ↦ c.vertexEmbedding_mem _) (Finset.image_nonempty.2 hσ)

/-- The vertex map onto a cell is increasing on the model cell. -/
theorem strictMonoOn_modelMap (c : RealizationCell K n) :
    StrictMonoOn (modelMap c) (↑(modelCell'.{u} n).val.val : Set (ULift.{u} (Fin (n + 1)))) :=
  fun _ _ _ _ h ↦ c.strictMono_vertexEmbedding h

/-- The increasing vertex map onto a cell carries the model cell onto that cell. -/
theorem modelCell_map (c : RealizationCell K n) :
    (modelCell'.{u} n).map (modelMap c) (strictMonoOn_modelMap c).injOn = c := by
  apply Subtype.ext
  apply Subtype.ext
  rw [RealizationCell.map_face,
    TauCeti.PreAbstractSimplicialComplex.SimplicialMap.coe_faceOrderHom_apply]
  conv_rhs => rw [← c.image_vertexEmbedding]
  ext v
  simp [modelCell', modelMap, -RealizationCell.image_vertexEmbedding]

end Model

end TauCeti
