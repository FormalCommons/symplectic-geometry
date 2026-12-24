/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Collar
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Orientation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Orientation.Homology
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap
public import SymplecticGeometry.Topology.PL.Triangulation.Prod
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedProd.StaircaseProd

/-!
# The strata `s × Δ¹` of the cylinder inside the product with the standard `1`-simplex

Let `X` be a cell and `s` a stratum of `X`. The cylinder `X.cylinder` and the product cell
`X.prod (simplex 1)` are both triangulated by the staircase product of the triangulation of `X`
with the full complex on two vertices, but on different vertex types: `Fin 2` for the cylinder,
and `ULift (Fin 2)` for the product, since `simplex 1` lives in the universe of `X`. The vertex
embedding `PLCell.cylinderProdVertex`, `(a, i) ↦ (a, ULift.up i)`, is strictly increasing, and
it carries the subcomplex of the stratum `interval s` of the cylinder onto that of the stratum
`(s, ⊤)` of the product. So it induces an injective `ℤ`-linear map between their orientation
modules (`PLCell.orientationCylinderProd`).

This map is combinatorial: on functions on finite sets of vertices it pushes forward along
`PLCell.cylinderProdVertex`. Composed with `PLCell.orientationCylinderInterval`, it sends an
orientation `z` of `s` to the product orientation `PLCell.orientationProd` of `z` and of the
standard generator `PLCell.stdSimplexOrientation ⊤` of the top stratum of `simplex 1`.

The last section reads this map in singular homology, where it can be compared with maps of
pairs that are not simplicial. The vertex embedding is a simplicial map of the triangulating
complexes (`PLCell.cylinderProdSimplicialMap`); its map of pairs of polyhedra, read in the pairs
of closed strata, is a map of pairs `PLCell.cylinderProdClosedStratumPairHom s`, which sends
`(x, τ)` to `(x, τ')`, where `τ'` has the weights of `τ` pushed forward along `ULift.up`
(`PLCell.coe_cylinderProdClosedStratumPairHom_fst_apply`; this rests on
`OrderedTriangulation.prod_e_symm_val_of_mapDomain`). On points it is the inverse of the
piecewise-linear homeomorphism `PLCell.prodSimplexOnePLHomeomorphCylinder` from `X.prod (simplex 1)`
to the cylinder (`PLCell.coe_cylinderProdClosedStratumPairHom_fst_apply_eq_symm`). Under the
identifications of the orientation modules with singular homology, `orientationCylinderProd s` is
the map induced by this map of pairs
(`PLCell.orientationEquivSingularHomology_orientationCylinderProd`).

## Main definitions

* `SymplecticGeometry.PLCell.cylinderProdVertex`: the vertex embedding
  `(a, i) ↦ (a, ULift.up i)` from the cylinder to `X.prod (simplex 1)`.
* `SymplecticGeometry.PLCell.orientationCylinderProd`: the induced map from the orientation module
  of `interval s` in the cylinder to that of `(s, ⊤)` in `X.prod (simplex 1)`.
* `SymplecticGeometry.PLCell.cylinderProdSimplicialMap`: the vertex embedding
  `PLCell.cylinderProdVertex` as a simplicial map of the triangulating complexes.
* `SymplecticGeometry.PLCell.cylinderProdClosedStratumPairHom`: the map of pairs of closed strata
  from `interval s` of the cylinder to `(s, ⊤)` of `X.prod (simplex 1)`.

## Main results

* `SymplecticGeometry.PLCell.map_cylinderProdVertex_subcomplex_interval`: the vertex embedding
  carries the subcomplex of `interval s` onto that of `(s, ⊤)`.
* `SymplecticGeometry.PLCell.map_cylinderProdVertex_pseudomanifoldBoundary`: and, in each
  degree, the boundary subcomplex onto the boundary subcomplex.
* `SymplecticGeometry.PLCell.orientationCylinderProd_injective`: the induced map is injective.
* `SymplecticGeometry.PLCell.orientationCylinderProd_orientationCylinderInterval`: its value on
  `orientationCylinderInterval s z` is `orientationProd s ⊤ (z ⊗ stdSimplexOrientation ⊤)`.
* `SymplecticGeometry.PLCell.coe_cylinderProdClosedStratumPairHom_fst_apply_eq_symm`: on points,
  `cylinderProdClosedStratumPairHom s` is the inverse of `prodSimplexOnePLHomeomorphCylinder`.
* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_orientationCylinderProd`: in
  singular homology, `orientationCylinderProd s` is the map of
  `cylinderProdClosedStratumPairHom s`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory TauCeti AbstractSimplicialComplex TensorProduct

namespace SymplecticGeometry

namespace PLCell

open PreAbstractSimplicialComplex OrderedSimplicialChain

universe u

variable {X : PLCell.{u}}

variable (X) in
/-- The vertex embedding from the triangulation of the cylinder `X.cylinder`, on
`X.triangulation.ι ×ₗ Fin 2`, to that of the product cell `X.prod (simplex 1)`, on
`X.triangulation.ι ×ₗ ULift (Fin 2)`: it sends `(a, i)` to `(a, ULift.up i)`
(`PLCell.cylinderProdVertex_apply`). -/
def cylinderProdVertex :
    X.cylinder.triangulation.ι ↪ (X.prod (simplex.{u} 1)).triangulation.ι :=
  ((Function.Embedding.refl X.triangulation.ι).prodMap
    ⟨ULift.up, ULift.up_injective⟩).congr toLex toLex

/-- `PLCell.cylinderProdVertex` sends `(a, i)` to `(a, ULift.up i)`. -/
@[simp]
theorem cylinderProdVertex_apply (a : X.triangulation.ι) (i : Fin 2) :
    X.cylinderProdVertex (toLex (a, i)) = toLex (a, ULift.up i) :=
  (rfl)

/-- The coordinates of `PLCell.cylinderProdVertex p` are those of `p`, the second one lifted by
`ULift.up`. -/
@[simp]
theorem ofLex_cylinderProdVertex (p : X.cylinder.triangulation.ι) :
    ofLex (α := X.triangulation.ι × ULift.{u} (Fin (1 + 1))) (X.cylinderProdVertex p) =
      ((ofLex (α := X.triangulation.ι × Fin 2) p).1,
        ULift.up (ofLex (α := X.triangulation.ι × Fin 2) p).2) :=
  (rfl)

/-- The vertex embedding from the cylinder to `X.prod (simplex 1)` is strictly increasing. -/
theorem strictMono_cylinderProdVertex :
    StrictMono (X.cylinderProdVertex :
      X.triangulation.ι ×ₗ Fin 2 → X.triangulation.ι ×ₗ ULift.{u} (Fin 2)) := by
  intro p q h
  rw [Prod.Lex.lt_iff] at h
  rw [Prod.Lex.lt_iff, ofLex_cylinderProdVertex, ofLex_cylinderProdVertex]
  exact h.imp id (And.imp_right ULift.up_lt.mpr)

/-- The vertex embedding `PLCell.cylinderProdVertex` carries the subcomplex of the stratum
`interval s` of the cylinder onto that of the stratum `(s, ⊤)` of `X.prod (simplex 1)`. -/
theorem map_cylinderProdVertex_subcomplex_interval (s : X.Idx) :
    (X.cylinder.subcomplex (CylinderIdx.interval s)).map X.cylinderProdVertex =
      (X.prod (simplex.{u} 1)).subcomplex ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx) := by
  rw [cylinder_subcomplex_interval, prod_subcomplex_mk, simplex_subcomplex, coe_top_simplex,
    simplex_univ]
  refine SetLike.ext fun σ => ?_
  -- `cylinderProdVertex` is, by definition, the inverse of the relabelling
  -- `(a, j) ↦ (a, ULift.down j)` of the vertices of the product.
  let e : X.triangulation.ι ×ₗ ULift.{u} (Fin 2) ≃ X.triangulation.ι ×ₗ Fin 2 :=
    ofLex.trans (((Equiv.refl _).prodCongr Equiv.ulift).trans toLex)
  rw [show ⇑X.cylinderProdVertex = ⇑e.symm from rfl, mem_map_equiv_symm_iff,
    ← image_prodMap_mem_orderedProdLex_iff (K := X.subcomplex s)
      (L := (⊤ : PreAbstractSimplicialComplex (Fin 2))) (K' := X.subcomplex s) (L' := ⊤)
      (f := id) (g := ULift.down) strictMono_id (fun _ _ h => h) (fun _ => by simp)
      (fun _ => by simp [mem_top]), Finset.map_eq_image]
  -- Both sides are images under the same map, with the decidable equality of the order.
  rfl

/-- The vertex embedding `PLCell.cylinderProdVertex` carries the boundary subcomplex of the
stratum `interval s` of the cylinder onto that of the stratum `(s, ⊤)` of `X.prod (simplex 1)`,
both as pseudomanifolds of dimension `k`. -/
theorem map_cylinderProdVertex_pseudomanifoldBoundary (s : X.Idx) (k : ℕ) :
    ((X.cylinder.subcomplex (CylinderIdx.interval s)).pseudomanifoldBoundary k).map
        X.cylinderProdVertex =
      ((X.prod (simplex.{u} 1)).subcomplex ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx)
        ).pseudomanifoldBoundary k := by
  rw [← map_cylinderProdVertex_subcomplex_interval,
    pseudomanifoldBoundary_map X.cylinderProdVertex.injective]

/-- The stratum `interval s` of the cylinder and the stratum `(s, ⊤)` of `X.prod (simplex 1)`
have the same dimension, `X.dim s + 1`. -/
theorem cylinder_dim_interval_eq_prod_simplex_dim (s : X.Idx) :
    X.cylinder.dim (CylinderIdx.interval s) =
      (X.prod (simplex.{u} 1)).dim ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx) := by
  rw [cylinder_dim_interval, prod_dim, simplex_dim_top]

/-- The `ℤ`-linear map from the orientation module of the stratum `interval s` of the cylinder
to that of the stratum `(s, ⊤)` of `X.prod (simplex 1)` induced by the vertex embedding
`PLCell.cylinderProdVertex`: it is
`PreAbstractSimplicialComplex.relativeTopCyclesMap` for that embedding, read in the degree
`(X.prod (simplex 1)).dim (s, ⊤)`. It is injective (`PLCell.orientationCylinderProd_injective`),
and on functions on finite sets of vertices it pushes forward along the embedding
(`PLCell.toFinsetFinsupp_orientationCylinderProd_apply`). -/
def orientationCylinderProd (s : X.Idx) :
    X.cylinder.orientation (CylinderIdx.interval s) →ₗ[ℤ]
      (X.prod (simplex.{u} 1)).orientation ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx) :=
  (LinearEquiv.ofEq _ _
      (orientation_def (X := X.prod (simplex.{u} 1)) ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx)).symm
    ).toLinearMap ∘ₗ
  (LinearEquiv.cast (R := ℤ)
      (M := fun n => ((X.prod (simplex.{u} 1)).subcomplex
        ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx)).relativeTopCycles ℤ n)
      (cylinder_dim_interval_eq_prod_simplex_dim s)).toLinearMap ∘ₗ
  relativeTopCyclesMap ℤ (map_cylinderProdVertex_subcomplex_interval s).le
      (map_cylinderProdVertex_pseudomanifoldBoundary s _).le ∘ₗ
  (LinearEquiv.ofEq _ _ (orientation_def (X := X.cylinder) (CylinderIdx.interval s))).toLinearMap

/-- The definition of `PLCell.orientationCylinderProd`. -/
theorem orientationCylinderProd_def (s : X.Idx) :
    X.orientationCylinderProd s =
      (LinearEquiv.ofEq _ _ (orientation_def (X := X.prod (simplex.{u} 1))
          ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx)).symm).toLinearMap ∘ₗ
        (LinearEquiv.cast (R := ℤ)
          (M := fun n => ((X.prod (simplex.{u} 1)).subcomplex
            ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx)).relativeTopCycles ℤ n)
          (cylinder_dim_interval_eq_prod_simplex_dim s)).toLinearMap ∘ₗ
        relativeTopCyclesMap ℤ (map_cylinderProdVertex_subcomplex_interval s).le
          (map_cylinderProdVertex_pseudomanifoldBoundary s _).le ∘ₗ
        (LinearEquiv.ofEq _ _
          (orientation_def (X := X.cylinder) (CylinderIdx.interval s))).toLinearMap :=
  (rfl)

/-- The map `PLCell.orientationCylinderProd` is injective. -/
theorem orientationCylinderProd_injective (s : X.Idx) :
    Function.Injective (X.orientationCylinderProd s) := by
  rw [orientationCylinderProd_def]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp <| (LinearEquiv.injective _).comp <|
    (relativeTopCyclesMap_injective X.cylinderProdVertex.injective _ _).comp
      (LinearEquiv.injective _)

/-- On functions on finite sets of vertices, `PLCell.orientationCylinderProd` pushes forward
along the vertex embedding `PLCell.cylinderProdVertex`. -/
theorem toFinsetFinsupp_orientationCylinderProd_apply (s : X.Idx)
    (w : X.cylinder.orientation (CylinderIdx.interval s)) :
    toFinsetFinsupp ℤ ((X.prod (simplex.{u} 1)).dim ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx))
        (X.orientationCylinderProd s w).val =
      Finsupp.mapDomain (Finset.map X.cylinderProdVertex)
        (toFinsetFinsupp ℤ (X.cylinder.dim (CylinderIdx.interval s)) w.val) := by
  rw [orientationCylinderProd_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.coe_toLinearMap, toFinsetFinsupp_cast_relativeTopCycles,
    LinearEquiv.coe_toLinearMap, toFinsetFinsupp_relativeTopCyclesMap_apply
      (fun _ _ => X.strictMono_cylinderProdVertex.strictMonoOn _), LinearEquiv.coe_ofEq_apply]
  congr 1
  funext σ
  exact (Finset.map_eq_image _ _).symm

/-- **The orientation of `s × Δ¹` in the product with `simplex 1`.** For an orientation `z` of
`s`, the map `PLCell.orientationCylinderProd` sends `PLCell.orientationCylinderInterval s z` to
the product orientation `PLCell.orientationProd` of `z` and of the standard generator
`PLCell.stdSimplexOrientation ⊤` of the top stratum of `simplex 1`, the edge with its vertices in
increasing order. -/
theorem orientationCylinderProd_orientationCylinderInterval (s : X.Idx) (z : X.orientation s) :
    X.orientationCylinderProd s (X.orientationCylinderInterval s z) =
      X.orientationProd (simplex.{u} 1) s ⊤ (z ⊗ₜ stdSimplexOrientation ⊤) := by
  refine Subtype.ext <| toFinsetFinsupp_injective ?_
  rw [toFinsetFinsupp_orientationCylinderProd_apply, toFinsetFinsupp_orientationCylinderInterval,
    toFinsetFinsupp_orientationProd_tmul,
    toFinsetFinsupp_stdSimplexOrientation_simplex, coe_top_simplex]
  -- `cylinderProdVertex` is the product of the identity with `ULift.up` by definition, so
  -- `staircaseProd_mapDomain_map` is matched by unification.
  refine (staircaseProd_mapDomain_map (φ := Function.Embedding.refl X.triangulation.ι)
    (ψ := ⟨ULift.up.{u}, ULift.up_injective⟩) strictMono_id (fun _ _ h => h)
    (toFinsetFinsupp ℤ (X.dim s) z.val)
    (Finsupp.single (Finset.univ : Finset (Fin 2)) 1)).symm.trans ?_
  rw [show Finset.map (Function.Embedding.refl X.triangulation.ι) = id from
      funext fun _ => Finset.map_refl, Finsupp.mapDomain_id, Finsupp.mapDomain_single,
    Finset.map_univ_of_surjective fun i => ⟨i.down, rfl⟩]

/-! ### The comparison in singular homology -/

variable (X) in
/-- The vertex embedding `PLCell.cylinderProdVertex`, `(a, i) ↦ (a, ULift.up i)`, as a simplicial
map from the triangulating complex of the cylinder `X.cylinder` to that of `X.prod (simplex 1)`. -/
def cylinderProdSimplicialMap :
    SimplicialMap X.cylinder.triangulation.K.toPreAbstractSimplicialComplex
      (X.prod (simplex.{u} 1)).triangulation.K.toPreAbstractSimplicialComplex where
  toFun := X.cylinderProdVertex
  map_face' σ hσ := by
    rw [← subcomplex_top, cylinder_top] at hσ
    rw [← subcomplex_top]
    exact (map_cylinderProdVertex_subcomplex_interval ⊤).le ⟨σ, hσ, rfl⟩

/-- The simplicial map `PLCell.cylinderProdSimplicialMap` acts on vertices as
`PLCell.cylinderProdVertex`. -/
@[simp]
theorem coe_cylinderProdSimplicialMap : ⇑X.cylinderProdSimplicialMap = ⇑X.cylinderProdVertex :=
  (rfl)

/-- The simplicial map `PLCell.cylinderProdSimplicialMap` carries the subcomplex of the stratum
`interval s` of the cylinder onto that of the stratum `(s, ⊤)` of `X.prod (simplex 1)`: the
form of `PLCell.map_cylinderProdVertex_subcomplex_interval` for the simplicial map. -/
theorem map_cylinderProdSimplicialMap_subcomplex_interval (s : X.Idx) :
    (X.cylinder.subcomplex (CylinderIdx.interval s)).map X.cylinderProdSimplicialMap =
      (X.prod (simplex.{u} 1)).subcomplex ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx) := by
  rw [coe_cylinderProdSimplicialMap, map_cylinderProdVertex_subcomplex_interval]

/-- The simplicial map `PLCell.cylinderProdSimplicialMap` carries the boundary subcomplex of the
stratum `interval s` of the cylinder onto that of the stratum `(s, ⊤)` of `X.prod (simplex 1)`, in
each degree: the form of `PLCell.map_cylinderProdVertex_pseudomanifoldBoundary` for the simplicial
map. -/
theorem map_cylinderProdSimplicialMap_pseudomanifoldBoundary (s : X.Idx) (k : ℕ) :
    ((X.cylinder.subcomplex (CylinderIdx.interval s)).pseudomanifoldBoundary k).map
        X.cylinderProdSimplicialMap =
      ((X.prod (simplex.{u} 1)).subcomplex ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx)
        ).pseudomanifoldBoundary k := by
  rw [coe_cylinderProdSimplicialMap, map_cylinderProdVertex_pseudomanifoldBoundary]

/-- The barycentric coordinates of `(x, τ')` in `X.prod (simplex 1)`, where `τ'` has the weights
of `τ` pushed forward along `ULift.up`, are those of `(x, τ)` in the cylinder, pushed
forward along the vertex embedding `PLCell.cylinderProdVertex`. -/
theorem prod_simplex_e_symm_val (x : X) (τ : Convexity.StdSimplex ℝ (Fin 2)) :
    ((X.prod (simplex.{u} 1)).triangulation.e.symm (x, τ.map ULift.up)).val =
      Finsupp.mapDomain X.cylinderProdVertex (X.cylinder.triangulation.e.symm (x, τ)).val := by
  refine (OrderedTriangulation.prod_e_symm_val_of_mapDomain (s := X.triangulation)
    (t := OrderedTriangulation.stdSimplex (Fin 2)) (s' := X.triangulation)
    (t' := (simplex.{u} 1).triangulation) (φ := id) (ψ := ULift.up) (y := τ)
    monotone_id (fun _ _ h => ULift.up_le.mpr h) Finsupp.mapDomain_id.symm ?_).trans ?_
  · rw [OrderedTriangulation.coe_stdSimplex_e_symm_apply]
    exact (OrderedTriangulation.coe_stdSimplex_e_symm_apply (ι := ULift.{u} (Fin 2)) _).trans
      (Convexity.StdSimplex.weights_map _ _)
  · -- The functions agree by `ofLex_cylinderProdVertex`; the triangulation of the cylinder is
    -- the staircase product by definition, which the `rfl` uses.
    exact congrArg₂ Finsupp.mapDomain
      (funext fun p => (congrArg toLex (ofLex_cylinderProdVertex p)).symm) rfl

variable (X) in
/-- The map of pairs of closed strata from the stratum `interval s` of the cylinder `X.cylinder`
to the stratum `(s, ⊤)` of `X.prod (simplex 1)` given by the simplicial map
`PLCell.cylinderProdSimplicialMap`: under the identifications of both pairs with pairs of polyhedra,
it is the map of pairs of polyhedra of that simplicial map. It sends `(x, τ)` to `(x, τ')`, where
`τ'` has the weights of `τ` pushed forward along `ULift.up`
(`PLCell.coe_cylinderProdClosedStratumPairHom_fst_apply`). -/
def cylinderProdClosedStratumPairHom (s : X.Idx) :
    X.cylinder.closedStratumPair (CylinderIdx.interval s) ⟶
      (X.prod (simplex.{u} 1)).closedStratumPair ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx) :=
  (X.cylinder.realizationPolyhedronPairIso (CylinderIdx.interval s)).inv ≫
    realizationPolyhedronPairMap X.cylinderProdSimplicialMap _ _
      (map_cylinderProdSimplicialMap_subcomplex_interval s).le
      (map_cylinderProdSimplicialMap_pseudomanifoldBoundary s _).le ≫
    ((X.prod (simplex.{u} 1)).realizationPolyhedronPairIsoOfDimEq _
      (cylinder_dim_interval_eq_prod_simplex_dim s).symm).hom

/-- The definition of `PLCell.cylinderProdClosedStratumPairHom`. -/
theorem cylinderProdClosedStratumPairHom_def (s : X.Idx) :
    X.cylinderProdClosedStratumPairHom s =
      (X.cylinder.realizationPolyhedronPairIso (CylinderIdx.interval s)).inv ≫
        realizationPolyhedronPairMap X.cylinderProdSimplicialMap _ _
          (map_cylinderProdSimplicialMap_subcomplex_interval s).le
          (map_cylinderProdSimplicialMap_pseudomanifoldBoundary s _).le ≫
        ((X.prod (simplex.{u} 1)).realizationPolyhedronPairIsoOfDimEq _
          (cylinder_dim_interval_eq_prod_simplex_dim s).symm).hom :=
  (rfl)

/-- The map of pairs `PLCell.cylinderProdClosedStratumPairHom s` sends `(x, τ)` to `(x, τ')`,
where `τ'` has the weights of `τ` pushed forward along `ULift.up`. -/
@[simp]
theorem coe_cylinderProdClosedStratumPairHom_fst_apply (s : X.Idx)
    (p : (X.cylinder.closedStratumPair (CylinderIdx.interval s)).fst) :
    (TopPair.Hom.fst (X.cylinderProdClosedStratumPairHom s) p).val =
      (p.val.1, p.val.2.map ULift.up) := by
  apply (X.prod (simplex.{u} 1)).triangulation.e.symm.injective
  refine Subtype.ext ?_
  rw [prod_simplex_e_symm_val, Prod.mk.eta, cylinderProdClosedStratumPairHom_def,
    TopPair.Hom.fst_comp, TopPair.Hom.fst_comp, TopCat.comp_app, TopCat.comp_app,
    realizationPolyhedronPairIsoOfDimEq_hom_fst_apply, Homeomorph.symm_apply_apply,
    coe_realizationPolyhedronPairMap_fst_apply, SimplicialMap.realizationMap_val,
    coe_cylinderProdSimplicialMap, realizationPolyhedronPairIso_inv_fst_apply]

/-- The map of pairs `PLCell.cylinderProdClosedStratumPairHom s` is, on points, the inverse of the
piecewise-linear homeomorphism `PLCell.prodSimplexOnePLHomeomorphCylinder` from `X.prod (simplex 1)`
to the cylinder. -/
theorem coe_cylinderProdClosedStratumPairHom_fst_apply_eq_symm (s : X.Idx)
    (p : (X.cylinder.closedStratumPair (CylinderIdx.interval s)).fst) :
    (TopPair.Hom.fst (X.cylinderProdClosedStratumPairHom s) p).val =
      X.prodSimplexOnePLHomeomorphCylinder.symm p.val := by
  refine X.prodSimplexOnePLHomeomorphCylinder.toHomeomorph.injective ?_
  rw [OrderedTriangulation.PLHomeomorph.coe_toHomeomorph,
    OrderedTriangulation.PLHomeomorph.apply_symm_apply, prodSimplexOnePLHomeomorphCylinder_apply,
    coe_cylinderProdClosedStratumPairHom_fst_apply, Convexity.StdSimplex.map_map,
    Equiv.ulift_apply, ← Function.id_def, Convexity.StdSimplex.map_id, Prod.mk.eta]

/-- **The comparison of `s × Δ¹` with `(s, ⊤)` in singular homology.** Under the
identifications of the orientation modules with relative singular homology, the map
`PLCell.orientationCylinderProd s`, followed by the change of degree from
`(X.prod (simplex 1)).dim (s, ⊤)` to `X.cylinder.dim (interval s)`, is the map of singular
homology induced by the map of pairs `PLCell.cylinderProdClosedStratumPairHom s`. -/
theorem orientationEquivSingularHomology_orientationCylinderProd (s : X.Idx)
    (w : X.cylinder.orientation (CylinderIdx.interval s)) :
    (((X.prod (simplex.{u} 1)).closedStratumPair ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx)
        ).singularHomologyCongrDegreeIso (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
          (cylinder_dim_interval_eq_prod_simplex_dim s).symm).hom.hom
      ((X.prod (simplex.{u} 1)).orientationEquivSingularHomology
        ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx) (X.orientationCylinderProd s w)) =
      (TopPair.singularHomologyMap (X.cylinderProdClosedStratumPairHom s)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
          (X.cylinder.dim (CylinderIdx.interval s))).hom
        (X.cylinder.orientationEquivSingularHomology (CylinderIdx.interval s) w) := by
  rw [orientationCylinderProd_def, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.comp_apply]
  -- `LinearEquiv.cast` is `cast`, `cylinderProdSimplicialMap` acts on vertices as
  -- `cylinderProdVertex`, and `cylinderProdClosedStratumPairHom` is the composite of the square,
  -- by definition.
  exact orientationEquivSingularHomology_relativeTopCyclesMap_of_comp _ X.cylinderProdSimplicialMap
    _ _ _ (Iso.hom_inv_id_assoc _ _) w

end PLCell

end SymplecticGeometry

end
