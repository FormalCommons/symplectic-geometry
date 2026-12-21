/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.PairHomology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph
public import Mathlib.Topology.Category.TopCat.Monoidal
import SymplecticGeometry.Topology.Category.TopCat.Monoidal
import SymplecticGeometry.Topology.Category.TopPair

/-!
# The pair of polyhedra of a staircase product is the product of the pairs

Let `K` and `K'` be abstract simplicial complexes on linearly ordered vertex types whose ordered
product has finitely many faces, and let `L ≤ M` and `L' ≤ M'` be precomplexes. The pair of
polyhedra of the staircase product `M.orderedProdLex M'`, with lower part
`L.orderedProdLex M' ⊔ M.orderedProdLex L'`, in the realization of `K.orderedProdLex K'`, is
isomorphic to the product pair `(|M| × |M'|, |L| × |M'| ∪ |M| × |L'|)`, written in the form of the
target of `TopCat.singularHomologyCrossRelPair`. On ambient spaces the isomorphism is the inverse
of `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph`, restricted to the polyhedra.

The key step is `AbstractSimplicialComplex.mem_realizationPolyhedron_orderedProdLex_iff`: a point
lies in the polyhedron of a staircase product exactly when its two factors lie in the polyhedra of
the factors. The construction follows that of `SymplecticGeometry.PLCell.prodClosedStratumPairIso`
for the closed strata of a product of cells.

## Main definitions

* `AbstractSimplicialComplex.orderedProdLexRealizationPolyhedronHomeomorph`: the product of the
  polyhedra of `M` and `M'` is homeomorphic to the polyhedron of `M.orderedProdLex M'`.
* `AbstractSimplicialComplex.orderedProdLexPolyhedronPairIso`: the product of the pairs of
  polyhedra of `L ≤ M` and `L' ≤ M'` is the pair of polyhedra of their staircase product.

## Main results

* `AbstractSimplicialComplex.mem_realizationPolyhedron_orderedProdLex_sup_orderedProdLex_iff`:
  a point lies in the polyhedron of the lower part exactly when its first factor lies in that of
  `L` and its second in that of `M'`, or its first in that of `M` and its second in that of `L'`.
* `AbstractSimplicialComplex.orderedProdLexPolyhedronPairIso_hom_fst_apply`,
  `AbstractSimplicialComplex.orderedProdLexPolyhedronPairIso_inv_fst_apply`: on ambient spaces
  the isomorphism and its inverse are `orderedProdLexRealizationPolyhedronHomeomorph` and its
  inverse.
* `orderedProdLexRealizationHomeomorph_orderedProdLexPolyhedronPairIso_hom_fst_apply`,
  `AbstractSimplicialComplex.fst_orderedProdLexPolyhedronPairIso_inv_fst_apply`,
  `AbstractSimplicialComplex.snd_orderedProdLexPolyhedronPairIso_inv_fst_apply`: the same on
  points, read through `orderedProdLexRealizationHomeomorph`, in the form that `simp` uses.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

universe u

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex (orderedProdLex_sup_orderedProdLex_le)

variable {α β : Type u} [LinearOrder α] [LinearOrder β]
  (K : AbstractSimplicialComplex α) (K' : AbstractSimplicialComplex β)
  (hprod : (K.orderedProd K').faces.Finite)
  {L M : PreAbstractSimplicialComplex α} {L' M' : PreAbstractSimplicialComplex β}

/-- A point of the realization of `K.orderedProdLex K'` lies in the polyhedron of
`L.orderedProdLex M' ⊔ M.orderedProdLex L'` exactly when its first factor lies in the polyhedron
of `L` and its second in that of `M'`, or its first factor lies in the polyhedron of `M` and its
second in that of `L'`. -/
theorem mem_realizationPolyhedron_orderedProdLex_sup_orderedProdLex_iff
    (x : Realization (K.orderedProdLex K')) :
    x ∈ realizationPolyhedron (K.orderedProdLex K')
        (L.orderedProdLex M' ⊔ M.orderedProdLex L') ↔
      (K.orderedProdLexRealizationHomeomorph K' hprod x).1 ∈ realizationPolyhedron K L ∧
          (K.orderedProdLexRealizationHomeomorph K' hprod x).2 ∈ realizationPolyhedron K' M' ∨
        (K.orderedProdLexRealizationHomeomorph K' hprod x).1 ∈ realizationPolyhedron K M ∧
          (K.orderedProdLexRealizationHomeomorph K' hprod x).2 ∈ realizationPolyhedron K' L' := by
  rw [mem_realizationPolyhedron, PreAbstractSimplicialComplex.mem_sup,
    ← mem_realizationPolyhedron, ← mem_realizationPolyhedron,
    mem_realizationPolyhedron_orderedProdLex_iff K K' hprod,
    mem_realizationPolyhedron_orderedProdLex_iff K K' hprod]

/-- The identification of the realization of `K.orderedProdLex K'` with the product of the
realizations restricts to a homeomorphism from the product of the polyhedra of `M` and `M'`,
as the carrier of their monoidal product in `TopCat`, onto the polyhedron of
`M.orderedProdLex M'`. -/
def orderedProdLexRealizationPolyhedronHomeomorph :
    ↑(TopCat.of (realizationPolyhedron K M) ⊗ TopCat.of (realizationPolyhedron K' M')) ≃ₜ
      realizationPolyhedron (K.orderedProdLex K') (M.orderedProdLex M') :=
  (TopCat.prodHomeomorphTensorObj _ _).symm.trans <|
    (Homeomorph.Set.prod _ _).symm.trans <|
      ((K.orderedProdLexRealizationHomeomorph K' hprod).subtype fun x ↦
        (mem_realizationPolyhedron_orderedProdLex_iff K K' hprod x).trans Set.mem_prod.symm).symm

/-- The image of a point `p` under `orderedProdLexRealizationPolyhedronHomeomorph` goes, under the
identification of the realization of `K.orderedProdLex K'` with the product of the realizations,
to the pair of the two coordinates of `p`. -/
@[simp]
theorem orderedProdLexRealizationHomeomorph_orderedProdLexRealizationPolyhedronHomeomorph_apply
    (p : ↑(TopCat.of (realizationPolyhedron K M) ⊗ TopCat.of (realizationPolyhedron K' M'))) :
    K.orderedProdLexRealizationHomeomorph K' hprod
        (K.orderedProdLexRealizationPolyhedronHomeomorph K' hprod p).val =
      (p.1.val, p.2.val) := by
  rw [orderedProdLexRealizationPolyhedronHomeomorph, Homeomorph.trans_apply,
    Homeomorph.trans_apply, Homeomorph.subtype_symm_apply_coe, Homeomorph.apply_symm_apply,
    Homeomorph.Set.prod_symm_apply_coe, TopCat.prodHomeomorphTensorObj_symm_apply]

/-- The first coordinate of the inverse of `orderedProdLexRealizationPolyhedronHomeomorph` at a
point `q` of the polyhedron of `M.orderedProdLex M'` is the first factor of `q`. -/
@[simp]
theorem fst_orderedProdLexRealizationPolyhedronHomeomorph_symm_apply
    (q : realizationPolyhedron (K.orderedProdLex K') (M.orderedProdLex M')) :
    ((K.orderedProdLexRealizationPolyhedronHomeomorph K' hprod).symm q).1.val =
      (K.orderedProdLexRealizationHomeomorph K' hprod q.val).1 := by
  rw [orderedProdLexRealizationPolyhedronHomeomorph, Homeomorph.symm_trans_apply,
    Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Homeomorph.symm_symm,
    TopCat.fst_prodHomeomorphTensorObj]
  exact congrArg (fun p ↦ p.1.val)
    (Homeomorph.Set.prod_apply (realizationPolyhedron K M) (realizationPolyhedron K' M') _)

/-- The second coordinate of the inverse of `orderedProdLexRealizationPolyhedronHomeomorph` at a
point `q` of the polyhedron of `M.orderedProdLex M'` is the second factor of `q`. -/
@[simp]
theorem snd_orderedProdLexRealizationPolyhedronHomeomorph_symm_apply
    (q : realizationPolyhedron (K.orderedProdLex K') (M.orderedProdLex M')) :
    ((K.orderedProdLexRealizationPolyhedronHomeomorph K' hprod).symm q).2.val =
      (K.orderedProdLexRealizationHomeomorph K' hprod q.val).2 := by
  rw [orderedProdLexRealizationPolyhedronHomeomorph, Homeomorph.symm_trans_apply,
    Homeomorph.symm_trans_apply, Homeomorph.symm_symm, Homeomorph.symm_symm,
    TopCat.snd_prodHomeomorphTensorObj]
  exact congrArg (fun p ↦ p.2.val)
    (Homeomorph.Set.prod_apply (realizationPolyhedron K M) (realizationPolyhedron K' M') _)

variable (h : L ≤ M) (h' : L' ≤ M')

/-- **The pair of polyhedra of a staircase product is the product of the pairs.** For
precomplexes `L ≤ M` and `L' ≤ M'`, the product of the polyhedra of `M` and `M'`, with the
subspace `A × |M'| ∪ |M| × B` for the polyhedra `A` of `L` and `B` of `L'` read in those of `M`
and `M'`, is isomorphic to the pair of polyhedra of `M.orderedProdLex M'` and
`L.orderedProdLex M' ⊔ M.orderedProdLex L'` in the realization of `K.orderedProdLex K'`. On
ambient spaces it is `orderedProdLexRealizationPolyhedronHomeomorph`
(`AbstractSimplicialComplex.orderedProdLexPolyhedronPairIso_hom_fst_apply`). The source is the
target of `TopCat.singularHomologyCrossRelPair` for the pairs `TopPair.ofSubset A` and
`TopPair.ofSubset B`, which are `K.realizationPolyhedronPair h` and
`K'.realizationPolyhedronPair h'` up to `TopPair.ofSubsetPreimageValIso`. -/
def orderedProdLexPolyhedronPairIso :
    TopPair.ofSubset
        (fst (TopCat.of (realizationPolyhedron K M)) (TopCat.of (realizationPolyhedron K' M')) ⁻¹'
            (Subtype.val ⁻¹' realizationPolyhedron K L) ∪
          snd (TopCat.of (realizationPolyhedron K M)) (TopCat.of (realizationPolyhedron K' M')) ⁻¹'
            (Subtype.val ⁻¹' realizationPolyhedron K' L')) ≅
      (K.orderedProdLex K').realizationPolyhedronPair (orderedProdLex_sup_orderedProdLex_le h h') :=
  TopPair.ofSubsetIso (K.orderedProdLexRealizationPolyhedronHomeomorph K' hprod)
      (fun p ↦ by
        -- A point `(x, y)` of the product of the polyhedra of `M` and `M'` lies in the lower part
        -- exactly when `x` lies in the polyhedron of `L` or `y` in that of `L'`.
        rw [Set.mem_preimage,
          mem_realizationPolyhedron_orderedProdLex_sup_orderedProdLex_iff K K' hprod,
          orderedProdLexRealizationHomeomorph_orderedProdLexRealizationPolyhedronHomeomorph_apply]
        exact (or_congr (and_iff_left p.2.property) (and_iff_right p.1.property)).symm) ≪≫
    TopPair.ofSubsetPreimageValIso _

variable {K K'}

/-- On ambient spaces, `orderedProdLexPolyhedronPairIso` is
`orderedProdLexRealizationPolyhedronHomeomorph`. -/
theorem orderedProdLexPolyhedronPairIso_hom_fst_apply
    (p : ↑(TopCat.of (realizationPolyhedron K M) ⊗ TopCat.of (realizationPolyhedron K' M'))) :
    TopPair.Hom.fst (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom p =
      K.orderedProdLexRealizationPolyhedronHomeomorph K' hprod p := by
  rw [orderedProdLexPolyhedronPairIso, Iso.trans_hom, TopPair.Hom.fst_comp,
    ConcreteCategory.comp_apply, TopPair.ofSubsetPreimageValIso_hom_fst_apply,
    TopPair.ofSubsetIso_hom_fst_apply]

/-- On ambient spaces, the inverse of `orderedProdLexPolyhedronPairIso` is the inverse of
`orderedProdLexRealizationPolyhedronHomeomorph`. -/
theorem orderedProdLexPolyhedronPairIso_inv_fst_apply
    (q : ((K.orderedProdLex K').realizationPolyhedronPair
      (orderedProdLex_sup_orderedProdLex_le h h')).fst) :
    TopPair.Hom.fst (K.orderedProdLexPolyhedronPairIso K' hprod h h').inv q =
      (K.orderedProdLexRealizationPolyhedronHomeomorph K' hprod).symm q := by
  rw [orderedProdLexPolyhedronPairIso, Iso.trans_inv, TopPair.Hom.fst_comp,
    ConcreteCategory.comp_apply, TopPair.ofSubsetPreimageValIso_inv_fst_apply,
    TopPair.ofSubsetIso_inv_fst_apply]

/-- On ambient spaces, `orderedProdLexPolyhedronPairIso` sends `p` to the point that
`orderedProdLexRealizationHomeomorph` identifies with the pair of the coordinates of `p`. -/
-- The type of `Subtype.val` is given, and the point is `no_index`, so that `simp` uses this
-- lemma: `simp` reduces `↑(TopCat.of T)` to `T` in the goal but not in the types of the
-- continuous map that its index records for the lemma's left side.
@[simp]
theorem orderedProdLexRealizationHomeomorph_orderedProdLexPolyhedronPairIso_hom_fst_apply
    (p : ↑(TopCat.of (realizationPolyhedron K M) ⊗ TopCat.of (realizationPolyhedron K' M'))) :
    K.orderedProdLexRealizationHomeomorph K' hprod
        (Subtype.val (α := Realization (K.orderedProdLex K'))
          (no_index (TopPair.Hom.fst (K.orderedProdLexPolyhedronPairIso K' hprod h h').hom p))) =
      (p.1.val, p.2.val) := by
  rw [orderedProdLexPolyhedronPairIso_hom_fst_apply,
    orderedProdLexRealizationHomeomorph_orderedProdLexRealizationPolyhedronHomeomorph_apply]

/-- On ambient spaces, the first coordinate of the inverse of `orderedProdLexPolyhedronPairIso` at
a point `q` is the first factor of `q` under `orderedProdLexRealizationHomeomorph`. -/
-- The types of `Prod.fst` are given, and the point is `no_index`, so that `simp` uses this
-- lemma, as for the lemma above on `orderedProdLexPolyhedronPairIso` itself.
@[simp]
theorem fst_orderedProdLexPolyhedronPairIso_inv_fst_apply
    (q : ((K.orderedProdLex K').realizationPolyhedronPair
      (orderedProdLex_sup_orderedProdLex_le h h')).fst) :
    (Prod.fst (α := realizationPolyhedron K M) (β := realizationPolyhedron K' M')
        (no_index (TopPair.Hom.fst (K.orderedProdLexPolyhedronPairIso K' hprod h h').inv q))).val =
      (K.orderedProdLexRealizationHomeomorph K' hprod q.val).1 := by
  rw [orderedProdLexPolyhedronPairIso_inv_fst_apply,
    fst_orderedProdLexRealizationPolyhedronHomeomorph_symm_apply]

/-- On ambient spaces, the second coordinate of the inverse of `orderedProdLexPolyhedronPairIso`
at a point `q` is the second factor of `q` under `orderedProdLexRealizationHomeomorph`. -/
-- The types of `Prod.snd` are given, and the point is `no_index`, so that `simp` uses this
-- lemma, as for the lemma above on `orderedProdLexPolyhedronPairIso` itself.
@[simp]
theorem snd_orderedProdLexPolyhedronPairIso_inv_fst_apply
    (q : ((K.orderedProdLex K').realizationPolyhedronPair
      (orderedProdLex_sup_orderedProdLex_le h h')).fst) :
    (Prod.snd (α := realizationPolyhedron K M) (β := realizationPolyhedron K' M')
        (no_index (TopPair.Hom.fst (K.orderedProdLexPolyhedronPairIso K' hprod h h').inv q))).val =
      (K.orderedProdLexRealizationHomeomorph K' hprod q.val).2 := by
  rw [orderedProdLexPolyhedronPairIso_inv_fst_apply,
    snd_orderedProdLexRealizationPolyhedronHomeomorph_symm_apply]

end AbstractSimplicialComplex

end
