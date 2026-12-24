/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Product
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Realization.MapEquiv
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
associator of ordered products realize the swap and the associator of factors, and the product
of monotone simplicial maps realizes the product of their realization maps. A point lies in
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
* `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph_realizationMap_orderedProdLexMap`:
  the product of monotone simplicial maps realizes `Prod.map` of their realization maps.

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
  (Homeomorph.cast (fun K => Realization K) (orderedProdLex_def K L)).trans
    (((K.orderedProd L).realizationMapEquiv toLex).symm.trans
      (K.orderedProdRealizationHomeomorph L hprod))

/-- The first factor of the identification is the first marginal of the barycentric
coordinates. -/
@[simp]
theorem orderedProdLexRealizationHomeomorph_fst_val (hprod : (K.orderedProd L).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    (K.orderedProdLexRealizationHomeomorph L hprod x).1.val =
      Finsupp.mapDomain (fun p => (ofLex p).1) x.val := by
  simp [orderedProdLexRealizationHomeomorph, orderedProdRealizationHomeomorph_apply,
    orderedProdRealizationMap_fst_val, ← Finsupp.mapDomain_comp]

/-- The second factor of the identification is the second marginal of the barycentric
coordinates. -/
@[simp]
theorem orderedProdLexRealizationHomeomorph_snd_val (hprod : (K.orderedProd L).faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    (K.orderedProdLexRealizationHomeomorph L hprod x).2.val =
      Finsupp.mapDomain (fun p => (ofLex p).2) x.val := by
  simp [orderedProdLexRealizationHomeomorph, orderedProdRealizationHomeomorph_apply,
    orderedProdRealizationMap_snd_val, ← Finsupp.mapDomain_comp]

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

/-- Under the identifications of realizations with products, the product of monotone simplicial
maps realizes the product `Prod.map` of the realization maps of its factors. -/
theorem orderedProdLexRealizationHomeomorph_realizationMap_orderedProdLexMap
    {γ' δ' : Type*} [LinearOrder γ'] [LinearOrder δ'] {K' : AbstractSimplicialComplex γ'}
    {L' : AbstractSimplicialComplex δ'}
    (f : PreAbstractSimplicialComplex.SimplicialMap K.toPreAbstractSimplicialComplex
      K'.toPreAbstractSimplicialComplex)
    (g : PreAbstractSimplicialComplex.SimplicialMap L.toPreAbstractSimplicialComplex
      L'.toPreAbstractSimplicialComplex) (hf : Monotone f) (hg : Monotone g)
    (hKL : (K.orderedProd L).faces.Finite) (hKL' : (K'.orderedProd L').faces.Finite)
    (x : Realization (K.orderedProdLex L)) :
    K'.orderedProdLexRealizationHomeomorph L' hKL'
        ((orderedProdLexMap f g hf hg).realizationMap x) =
      Prod.map f.realizationMap g.realizationMap
        (K.orderedProdLexRealizationHomeomorph L hKL x) := by
  ext <;> simp [← Finsupp.mapDomain_comp, Function.comp_def]

end AbstractSimplicialComplex

end
