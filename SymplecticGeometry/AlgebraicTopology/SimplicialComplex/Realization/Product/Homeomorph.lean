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

/-!
# Realizations of ordered products on the lexicographic vertex order

The realization of `AbstractSimplicialComplex.orderedProdLex K L`, the ordered product with its
vertices relabelled through `toLex`, is identified with the product of the realizations of `K`
and `L` by Tau Ceti's `AbstractSimplicialComplex.orderedProdRealizationHomeomorph`, after the
realization of the relabelling. Under this identification barycentric coordinates go to their
two marginals, and the symmetry and the associator of ordered products realize the swap and the
associator of factors. A point lies in the polyhedron of a staircase product of precomplexes
exactly when its two factors lie in the polyhedra of the factors, so the identification restricts
to a homeomorphism from the product of the polyhedra onto the polyhedron of the staircase
product.

## Main definitions

* `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph`: the realization of
  `K.orderedProdLex L` is the product of the realizations.
* `AbstractSimplicialComplex.orderedProdLexRealizationPolyhedronHomeomorph`: its restriction
  from the product of the polyhedra of `A` and `B` onto the polyhedron of `A.orderedProdLex B`.

## Main results

* `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph_fst_val`,
  `AbstractSimplicialComplex.orderedProdLexRealizationHomeomorph_snd_val`: the two factors are
  the marginals of the barycentric coordinates.
* `AbstractSimplicialComplex.mem_realizationPolyhedron_orderedProdLex_iff`: the polyhedron of
  `A.orderedProdLex B` is the preimage of the product of the polyhedra of `A` and `B`.
* `AbstractSimplicialComplex.coe_orderedProdLexRealizationPolyhedronHomeomorph_apply`,
  `AbstractSimplicialComplex.fst_orderedProdLexRealizationPolyhedronHomeomorph_symm_apply`,
  `AbstractSimplicialComplex.snd_orderedProdLexRealizationPolyhedronHomeomorph_symm_apply`: the
  restriction to the polyhedra and its inverse on points.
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

/-- The identification of the realization of `K.orderedProdLex L` with the product of the
realizations restricts to a homeomorphism from the product of the polyhedra of precomplexes `A`
and `B` onto the polyhedron of their staircase product `A.orderedProdLex B`. -/
def orderedProdLexRealizationPolyhedronHomeomorph (hprod : (K.orderedProd L).faces.Finite)
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β} :
    realizationPolyhedron K A × realizationPolyhedron L B ≃ₜ
      realizationPolyhedron (K.orderedProdLex L) (A.orderedProdLex B) :=
  (Homeomorph.Set.prod _ _).symm.trans <|
    ((K.orderedProdLexRealizationHomeomorph L hprod).subtype fun x ↦
      (mem_realizationPolyhedron_orderedProdLex_iff K L hprod x).trans Set.mem_prod.symm).symm

/-- The image of a pair `p` of points of the polyhedra of `A` and `B` under
`orderedProdLexRealizationPolyhedronHomeomorph` is the point of the realization of
`K.orderedProdLex L` that `orderedProdLexRealizationHomeomorph` identifies with the pair of the two
points. -/
@[simp]
theorem coe_orderedProdLexRealizationPolyhedronHomeomorph_apply
    (hprod : (K.orderedProd L).faces.Finite)
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    (p : realizationPolyhedron K A × realizationPolyhedron L B) :
    (K.orderedProdLexRealizationPolyhedronHomeomorph L hprod p).val =
      (K.orderedProdLexRealizationHomeomorph L hprod).symm (p.1.val, p.2.val) := by
  rw [orderedProdLexRealizationPolyhedronHomeomorph, Homeomorph.trans_apply,
    Homeomorph.subtype_symm_apply_coe, Homeomorph.Set.prod_symm_apply_coe]

/-- The first coordinate of the inverse of `orderedProdLexRealizationPolyhedronHomeomorph` at a
point `q` of the polyhedron of `A.orderedProdLex B` is the first factor of `q`. -/
@[simp]
theorem fst_orderedProdLexRealizationPolyhedronHomeomorph_symm_apply
    (hprod : (K.orderedProd L).faces.Finite)
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    (q : realizationPolyhedron (K.orderedProdLex L) (A.orderedProdLex B)) :
    ((K.orderedProdLexRealizationPolyhedronHomeomorph L hprod).symm q).1.val =
      (K.orderedProdLexRealizationHomeomorph L hprod q.val).1 := by
  rw [orderedProdLexRealizationPolyhedronHomeomorph, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm]
  exact congrArg (fun p ↦ p.1.val)
    (Homeomorph.Set.prod_apply (realizationPolyhedron K A) (realizationPolyhedron L B) _)

/-- The second coordinate of the inverse of `orderedProdLexRealizationPolyhedronHomeomorph` at a
point `q` of the polyhedron of `A.orderedProdLex B` is the second factor of `q`. -/
@[simp]
theorem snd_orderedProdLexRealizationPolyhedronHomeomorph_symm_apply
    (hprod : (K.orderedProd L).faces.Finite)
    {A : PreAbstractSimplicialComplex α} {B : PreAbstractSimplicialComplex β}
    (q : realizationPolyhedron (K.orderedProdLex L) (A.orderedProdLex B)) :
    ((K.orderedProdLexRealizationPolyhedronHomeomorph L hprod).symm q).2.val =
      (K.orderedProdLexRealizationHomeomorph L hprod q.val).2 := by
  rw [orderedProdLexRealizationPolyhedronHomeomorph, Homeomorph.symm_trans_apply,
    Homeomorph.symm_symm]
  exact congrArg (fun p ↦ p.2.val)
    (Homeomorph.Set.prod_apply (realizationPolyhedron K A) (realizationPolyhedron L B) _)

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
