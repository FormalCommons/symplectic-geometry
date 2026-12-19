/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Map
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Product.Homeomorph

/-!
# Realizations of ordered products on the lexicographic vertex order

The realization of `AbstractSimplicialComplex.orderedProdLex K L`, the ordered product with its
vertices relabelled through `toLex`, is identified with the product of the realizations of `K`
and `L` by Tau Ceti's `AbstractSimplicialComplex.orderedProdRealizationHomeomorph`, after the
realization of the relabelling. Under this identification barycentric coordinates go to their
two marginals, and the symmetry and the associator of ordered products realize the swap and the
associator of factors.

## Main definitions

* `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph`: the realization of
  `K.orderedProdLex L` is the product of the realizations.

## Main results

* `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph_fst_val`,
  `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph_snd_val`: the two factors are
  the marginals of the barycentric coordinates.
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
`orderedProdRealizationHomeomorph`, after relabelling the vertices back through `ofLex`. -/
def orderedProdLexRealizationHomeomorph (hprod : (K.orderedProd L).faces.Finite) :
    Realization (K.orderedProdLex L) ≃ₜ Realization K × Realization L :=
  ((orderedProdOfLex K L).realizationHomeomorph (orderedProdToLex K L)
    (orderedProdToLex_comp_orderedProdOfLex K L)
    (orderedProdOfLex_comp_orderedProdToLex K L)).trans
      (K.orderedProdRealizationHomeomorph L hprod)

/-- The first factor of the identification is the first marginal of the barycentric
coordinates. -/
@[simp]
theorem orderedProdLexRealizationHomeomorph_fst_val (hprod : (K.orderedProd L).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    (K.orderedProdLexRealizationHomeomorph L hprod x).1.val =
      Finsupp.mapDomain (fun p => (ofLex p).1) x.val := by
  simp [orderedProdLexRealizationHomeomorph, ← Finsupp.mapDomain_comp]

/-- The second factor of the identification is the second marginal of the barycentric
coordinates. -/
@[simp]
theorem orderedProdLexRealizationHomeomorph_snd_val (hprod : (K.orderedProd L).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    (K.orderedProdLexRealizationHomeomorph L hprod x).2.val =
      Finsupp.mapDomain (fun p => (ofLex p).2) x.val := by
  simp [orderedProdLexRealizationHomeomorph, ← Finsupp.mapDomain_comp]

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
