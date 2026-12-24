/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.Support
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph
import SymplecticGeometry.Data.Finsupp.Basic

/-!
# Realizations of ordered products on the lexicographic vertex order

The realization of `AbstractSimplicialComplex.orderedProdLex K L`, the ordered product with its
vertices relabelled through `toLex`, is identified with the product of the realizations of `K`
and `L` by Tau Ceti's `AbstractSimplicialComplex.orderedProdRealizationHomeomorph`, after the
inverse of `AbstractSimplicialComplex.realizationMapEquiv` along `toLex`. Under this
identification barycentric coordinates go to their two marginals, and the symmetry and the
associator of ordered products realize the swap and the associator of factors. A point lies in
the polyhedron of a staircase product of precomplexes exactly when its two factors lie in the
polyhedra of the factors.

## Main definitions

* `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph`: the realization of
  `K.orderedProdLex L` is the product of the realizations.

## Main results

* `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph_fst_val`,
  `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph_snd_val`: the two factors are
  the marginals of the barycentric coordinates.
* `AbstractSimplicialComplex.mem_realizationPolyhedron_orderedProdLex_iff`: the polyhedron of
  `A.orderedProdLex B` is the preimage of the product of the polyhedra of `A` and `B`.
* `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph_realizationMap_comm`,
  `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph_realizationMap_assoc`: the
  symmetry and the associator of ordered products realize `Prod.swap` and `Equiv.prodAssoc`.

## References

* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

namespace AbstractSimplicialComplex

open PreAbstractSimplicialComplex.SimplicialMap

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [LinearOrder γ]
  (K : AbstractSimplicialComplex α) (L : AbstractSimplicialComplex β)
  (R : AbstractSimplicialComplex γ)

/-- The realization of `K.orderedProdLex L` is the product of the realizations of `K` and `L`,
when the ordered product has finitely many faces: Tau Ceti's
`orderedProdRealizationHomeomorph`, after the inverse of `realizationMapEquiv` relabels the
vertices back through `ofLex`. -/
def orderedProdLexRealizationHomeomorph (hprod : (K.orderedProd L).faces.Finite) :
    Realization (K.orderedProdLex L) ≃ₜ Realization K × Realization L :=
  -- `K.orderedProdLex L` is the image complex `(K.orderedProd L).mapEquiv toLex` by definition.
  ((K.orderedProd L).realizationMapEquiv toLex).symm.trans
    (K.orderedProdRealizationHomeomorph L hprod)

/-- The first factor of the identification is the first marginal of the barycentric
coordinates. -/
@[simp]
theorem orderedProdLexRealizationHomeomorph_fst_val (hprod : (K.orderedProd L).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    (K.orderedProdLexRealizationHomeomorph L hprod x).1.val =
      Finsupp.mapDomain (fun p => (ofLex p).1) x.val := by
  -- Unfold the identification: `x` lives on `(K.orderedProd L).mapEquiv toLex` by definition of
  -- `orderedProdLex`, which the coordinate lemma of `realizationMapEquiv` needs to see.
  change (K.orderedProdRealizationHomeomorph L hprod
    (((K.orderedProd L).realizationMapEquiv toLex).symm x)).1.val = _
  rw [orderedProdRealizationHomeomorph_apply, orderedProdRealizationMap_fst_val]
  refine (congrArg (Finsupp.mapDomain Prod.fst)
    ((K.orderedProd L).realizationMapEquiv_symm_apply_val toLex x)).trans ?_
  rw [Finsupp.comapDomain_equiv, toLex_symm_eq, ← Finsupp.mapDomain_comp]
  rfl

/-- The second factor of the identification is the second marginal of the barycentric
coordinates. -/
@[simp]
theorem orderedProdLexRealizationHomeomorph_snd_val (hprod : (K.orderedProd L).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    (K.orderedProdLexRealizationHomeomorph L hprod x).2.val =
      Finsupp.mapDomain (fun p => (ofLex p).2) x.val := by
  -- Unfold the identification: `x` lives on `(K.orderedProd L).mapEquiv toLex` by definition of
  -- `orderedProdLex`, which the coordinate lemma of `realizationMapEquiv` needs to see.
  change (K.orderedProdRealizationHomeomorph L hprod
    (((K.orderedProd L).realizationMapEquiv toLex).symm x)).2.val = _
  rw [orderedProdRealizationHomeomorph_apply, orderedProdRealizationMap_snd_val]
  refine (congrArg (Finsupp.mapDomain Prod.snd)
    ((K.orderedProd L).realizationMapEquiv_symm_apply_val toLex x)).trans ?_
  rw [Finsupp.comapDomain_equiv, toLex_symm_eq, ← Finsupp.mapDomain_comp]
  rfl

/-- A point of the realization of `K.orderedProdLex L` lies in the polyhedron of the staircase
product `A.orderedProdLex B` of precomplexes exactly when its two factors lie in the polyhedra of
`A` and of `B`: the supports of the factors are the projections of the support of the point. -/
theorem mem_realizationPolyhedron_orderedProdLex_iff (hprod : (K.orderedProd L).faces.Finite)
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    (x : Realization (K.orderedProdLex L)) :
    x ∈ realizationPolyhedron (K.orderedProdLex L) (A.orderedProdLex B) ↔
      (K.orderedProdLexRealizationHomeomorph L hprod x).1 ∈ realizationPolyhedron K A ∧
        (K.orderedProdLexRealizationHomeomorph L hprod x).2 ∈ realizationPolyhedron L B := by
  have hx : x.val.support ∈
      K.toPreAbstractSimplicialComplex.orderedProdLex L.toPreAbstractSimplicialComplex := by
    rw [← orderedProdLex_toPreAbstractSimplicialComplex]
    exact support_mem _ x
  have hnn := Realization.nonneg _ x
  rw [mem_realizationPolyhedron, mem_realizationPolyhedron, mem_realizationPolyhedron,
    orderedProdLexRealizationHomeomorph_fst_val, orderedProdLexRealizationHomeomorph_snd_val,
    Finsupp.support_mapDomain_of_nonneg hnn, Finsupp.support_mapDomain_of_nonneg hnn,
    PreAbstractSimplicialComplex.mem_orderedProdLex_iff_of_mem hx, Finset.image_image,
    Finset.image_image, Function.comp_def, Function.comp_def]

/-- Under the identification of realizations with products, the symmetry of ordered products
realizes the swap of factors. -/
theorem orderedProdLexRealizationHomeomorph_realizationMap_comm
    (hKL : (K.orderedProd L).faces.Finite) (hLK : (L.orderedProd K).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    L.orderedProdLexRealizationHomeomorph K hLK ((orderedProdLexComm K L).realizationMap x) =
      (K.orderedProdLexRealizationHomeomorph L hKL x).swap := by
  ext <;> simp [← Finsupp.mapDomain_comp, Function.comp_def]

/-- Under the identifications of realizations with products, the associator of ordered products
realizes the associator of factors `Equiv.prodAssoc`. -/
theorem orderedProdLexRealizationHomeomorph_realizationMap_assoc
    (hKL : (K.orderedProd L).faces.Finite) (hLR : (L.orderedProd R).faces.Finite)
    (hKL_R : ((K.orderedProdLex L).orderedProd R).faces.Finite)
    (hK_LR : (K.orderedProd (L.orderedProdLex R)).faces.Finite)
    (x : Realization ((K.orderedProdLex L).orderedProdLex R)) :
    Prod.map id (L.orderedProdLexRealizationHomeomorph R hLR)
        (K.orderedProdLexRealizationHomeomorph (L.orderedProdLex R) hK_LR
          ((orderedProdLexAssoc K L R).realizationMap x)) =
      Equiv.prodAssoc _ _ _ (Prod.map (K.orderedProdLexRealizationHomeomorph L hKL) id
        ((K.orderedProdLex L).orderedProdLexRealizationHomeomorph R hKL_R x)) := by
  ext <;> simp [← Finsupp.mapDomain_comp, Function.comp_def]

end AbstractSimplicialComplex

end
