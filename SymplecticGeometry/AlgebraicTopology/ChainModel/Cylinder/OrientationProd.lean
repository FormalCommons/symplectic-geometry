/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Orientation
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cell.StdSimplex
public import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.RelativeTopCyclesMap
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

## Main definitions

* `SymplecticGeometry.PLCell.cylinderProdVertex`: the vertex embedding
  `(a, i) ↦ (a, ULift.up i)` from the cylinder to `X.prod (simplex 1)`.
* `SymplecticGeometry.PLCell.orientationCylinderProd`: the induced map from the orientation module
  of `interval s` in the cylinder to that of `(s, ⊤)` in `X.prod (simplex 1)`.

## Main results

* `SymplecticGeometry.PLCell.map_cylinderProdVertex_subcomplex_interval`: the vertex embedding
  carries the subcomplex of `interval s` onto that of `(s, ⊤)`.
* `SymplecticGeometry.PLCell.map_cylinderProdVertex_pseudomanifoldBoundary`: and, in each
  degree, the boundary subcomplex onto the boundary subcomplex.
* `SymplecticGeometry.PLCell.orientationCylinderProd_injective`: the induced map is injective.
* `SymplecticGeometry.PLCell.orientationCylinderProd_orientationCylinderInterval`: its value on
  `orientationCylinderInterval s z` is `orientationProd s ⊤ (z ⊗ stdSimplexOrientation ⊤)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open TauCeti AbstractSimplicialComplex TensorProduct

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
  -- `simplex 1` is `stdSimplex (ULift (Fin 2))` by definition (`simplex_eq_stdSimplex`), but
  -- rewriting with that equation changes the type of `⊤`; so the lemma for `stdSimplex` is
  -- applied to the cell `simplex 1` directly.
  have hstd : toFinsetFinsupp ℤ ((simplex.{u} 1).dim ⊤)
      (stdSimplexOrientation (⊤ : (simplex.{u} 1).Idx)).val =
        Finsupp.single (Finset.univ : Finset (ULift.{u} (Fin 2))) 1 :=
    toFinsetFinsupp_stdSimplexOrientation _
  refine Subtype.ext <| toFinsetFinsupp_injective ?_
  rw [toFinsetFinsupp_orientationCylinderProd_apply, toFinsetFinsupp_orientationCylinderInterval,
    toFinsetFinsupp_orientationProd_tmul, hstd]
  -- `cylinderProdVertex` is the product of the identity with `ULift.up` by definition, so
  -- `staircaseProd_mapDomain_map` is matched by unification.
  refine (staircaseProd_mapDomain_map (φ := Function.Embedding.refl X.triangulation.ι)
    (ψ := ⟨ULift.up.{u}, ULift.up_injective⟩) strictMono_id (fun _ _ h => h)
    (toFinsetFinsupp ℤ (X.dim s) z.val)
    (Finsupp.single (Finset.univ : Finset (Fin 2)) 1)).symm.trans ?_
  rw [show Finset.map (Function.Embedding.refl X.triangulation.ι) = id from
      funext fun _ => Finset.map_refl, Finsupp.mapDomain_id, Finsupp.mapDomain_single,
    Finset.map_univ_of_surjective fun i => ⟨i.down, rfl⟩]

end PLCell

end SymplecticGeometry

end
