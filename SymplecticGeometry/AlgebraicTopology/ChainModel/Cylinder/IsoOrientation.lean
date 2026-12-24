/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.OrientationProd
public import SymplecticGeometry.AlgebraicTopology.ChainModel.Cylinder.Iso
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoProd

/-!
# The comparison of `s × Δ¹` with `(s, ⊤)` is natural in isomorphisms of cells

Let `X` be a cell and `s` a stratum of `X`. The map `PLCell.orientationCylinderProd s` compares
the orientation module of the stratum `interval s` of the cylinder `X.cylinder` with that of the
stratum `(s, ⊤)` of the product cell `X.prod (simplex 1)`; it is the map of relative top cycles of
the vertex embedding `PLCell.cylinderProdVertex`. This file shows that it commutes with the
transport of orientation modules along an isomorphism of cells `f : X ⟶ Y` realized by an
equivalence of vertices: the transport along the cylinder `PLCell.Iso.cylinder f e he` on the side
of the cylinders, and along `f.prod (𝟙 (simplex 1))` on the side of the products.

The isomorphism of cylinders need not be simplicial, so the comparison is made in singular
homology. The vertex embedding is a simplicial map of the triangulating complexes
(`PLCell.cylinderProdSimplicialMap`); its map of pairs of polyhedra, read in the pairs of closed
strata, is a map of pairs `PLCell.cylinderProdClosedStratumPairHom s`, which sends `(x, τ)` to
`(x, τ')`, where `τ'` has the weights of `τ` pushed forward along `ULift.up`
(`PLCell.coe_cylinderProdClosedStratumPairHom_fst_apply`; this rests on
`OrderedTriangulation.prod_e_symm_val_of_mapDomain`). Under the identifications of the orientation
modules with singular homology, `orientationCylinderProd s` is the map induced by this map of pairs
(`PLCell.orientationEquivSingularHomology_orientationCylinderProd`), and the two composite maps of
pairs agree on points.

## Main definitions

* `SymplecticGeometry.PLCell.cylinderProdSimplicialMap`: the vertex embedding
  `PLCell.cylinderProdVertex` as a simplicial map of the triangulating complexes.
* `SymplecticGeometry.PLCell.cylinderProdClosedStratumPairHom`: the map of pairs of closed strata
  from `interval s` of the cylinder to `(s, ⊤)` of `X.prod (simplex 1)`.

## Main results

* `SymplecticGeometry.PLCell.orientationEquivSingularHomology_orientationCylinderProd`: in
  singular homology, `orientationCylinderProd s` is the map of
  `cylinderProdClosedStratumPairHom s`.
* `SymplecticGeometry.PLCell.Iso.orientationCylinderProd_orientationEquiv_cylinder`: the
  naturality of `orientationCylinderProd` under isomorphisms of cells realized by equivalences of
  vertices.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry

namespace PLCell

open PreAbstractSimplicialComplex AbstractSimplicialComplex

universe u

variable {X Y : PLCell.{u}}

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
  · -- `cylinderProdVertex` is `(a, i) ↦ (a, ULift.up i)` on lexicographic pairs by definition.
    congr 1
    funext p
    exact (congrArg toLex (ofLex_cylinderProdVertex p)).symm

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

namespace Iso

variable (f : X ⟶ Y) (e : X.triangulation.ι ≃ Y.triangulation.ι)
  (he : ∀ x, (Y.triangulation.e.symm (f x)).val =
    Finsupp.mapDomain e (X.triangulation.e.symm x).val)

/-- The maps of pairs `PLCell.cylinderProdClosedStratumPairHom` commute with the maps of pairs of
closed strata of the cylinder `PLCell.Iso.cylinder f e he` and of `f.prod (𝟙 (simplex 1))`: both
composites send `(x, τ)` to `(f x, τ')`, where `τ'` has the weights of `τ` pushed forward along
`ULift.up`. -/
theorem closedStratumPairHom_cylinder_comp_cylinderProdClosedStratumPairHom {s : X.Idx}
    {t : Y.Idx}
    (hc : (cylinder f e he).idxIso (CylinderIdx.interval s) = CylinderIdx.interval t)
    (hp : (f.prod (𝟙 (simplex.{u} 1))).idxIso ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx) =
      ((t, ⊤) : (Y.prod (simplex.{u} 1)).Idx)) :
    (cylinder f e he).closedStratumPairHom hc ≫ Y.cylinderProdClosedStratumPairHom t =
      X.cylinderProdClosedStratumPairHom s ≫
        (f.prod (𝟙 (simplex.{u} 1))).closedStratumPairHom hp :=
  TopPair.ofInclusion_hom_ext fun p ↦ by
    simp only [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    rw [coe_cylinderProdClosedStratumPairHom_fst_apply, closedStratumPairHom_fst_apply,
      closedStratumPairHom_fst_apply, coe_cylinderProdClosedStratumPairHom_fst_apply,
      cylinder_apply, prod_apply_mk]
    simp

/-- **The comparison of `s × Δ¹` with `(s, ⊤)` is natural in isomorphisms of cells.** Let
`f : X ⟶ Y` be an isomorphism of cells realized by an equivalence `e` of the vertices of the
triangulations, and let `f.idxIso s = t`. Transporting an orientation `w` of the stratum
`interval s` of the cylinder along `PLCell.Iso.cylinder f e he` and then comparing it with
`(t, ⊤)` in `Y.prod (simplex 1)` by `PLCell.orientationCylinderProd t` is the same as comparing it
with `(s, ⊤)` in `X.prod (simplex 1)` by `PLCell.orientationCylinderProd s` and then transporting
it along `f.prod (𝟙 (simplex 1))`. -/
theorem orientationCylinderProd_orientationEquiv_cylinder {s : X.Idx} {t : Y.Idx}
    (h : f.idxIso s = t) (w : X.cylinder.orientation (CylinderIdx.interval s)) :
    Y.orientationCylinderProd t
        ((cylinder f e he).orientationEquiv (by rw [cylinder_idxIso_interval, h]) w) =
      (f.prod (𝟙 (simplex.{u} 1))).orientationEquiv
        (t := ((t, ⊤) : (Y.prod (simplex.{u} 1)).Idx))
        ((prod_idxIso_apply_mk f _ s ⊤).trans (Prod.ext h rfl))
        (X.orientationCylinderProd s w) := by
  have hc : (cylinder f e he).idxIso (CylinderIdx.interval s) = CylinderIdx.interval t := by
    rw [cylinder_idxIso_interval, h]
  have hp : (f.prod (𝟙 (simplex.{u} 1))).idxIso ((s, ⊤) : (X.prod (simplex.{u} 1)).Idx) =
      ((t, ⊤) : (Y.prod (simplex.{u} 1)).Idx) :=
    (prod_idxIso_apply_mk f _ s ⊤).trans (Prod.ext h rfl)
  have hdX := (cylinder_dim_interval_eq_prod_simplex_dim s).symm
  have hdY := (cylinder_dim_interval_eq_prod_simplex_dim t).symm
  have hYX :
      Y.cylinder.dim (CylinderIdx.interval t) = X.cylinder.dim (CylinderIdx.interval s) := by
    rw [← hc, dim_idxIso]
  -- Compare both sides in singular homology of the pair of closed strata of `(t, ⊤)`, in the
  -- degree `X.cylinder.dim (interval s)`.
  apply ((Y.prod (simplex.{u} 1)).orientationEquivSingularHomology
    ((t, ⊤) : (Y.prod (simplex.{u} 1)).Idx)).injective
  apply (ModuleCat.mono_iff_injective (((Y.prod (simplex.{u} 1)).closedStratumPair
    ((t, ⊤) : (Y.prod (simplex.{u} 1)).Idx)).singularHomologyCongrDegreeIso
      (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) (hdY.trans hYX)).hom).mp inferInstance
  rw [orientationEquivSingularHomology_orientationEquiv _ hp hdX (hdY.trans hYX),
    Iso.inv_hom_id_apply, orientationEquivSingularHomology_orientationCylinderProd]
  -- The degrees of the strata of `Y` and of `X` agree only propositionally: split the change of
  -- degree, and generalize the degree of `Y`.
  have hsplit : ∀ (n : ℕ) (hn : Y.cylinder.dim (CylinderIdx.interval t) = n),
      (((Y.prod (simplex.{u} 1)).closedStratumPair ((t, ⊤) : (Y.prod (simplex.{u} 1)).Idx)
          ).singularHomologyCongrDegreeIso (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))
            (hdY.trans hn)).hom.hom
        ((Y.prod (simplex.{u} 1)).orientationEquivSingularHomology
          ((t, ⊤) : (Y.prod (simplex.{u} 1)).Idx)
          (Y.orientationCylinderProd t ((cylinder f e he).orientationEquiv hc w))) =
      (TopPair.singularHomologyMap (Y.cylinderProdClosedStratumPairHom t)
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n).hom
        (((Y.cylinder.closedStratumPair (CylinderIdx.interval t)).singularHomologyCongrDegreeIso
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) hn).hom.hom
          (Y.cylinder.orientationEquivSingularHomology (CylinderIdx.interval t)
            ((cylinder f e he).orientationEquiv hc w))) := by
    rintro _ rfl
    simpa using Y.orientationEquivSingularHomology_orientationCylinderProd t
      ((cylinder f e he).orientationEquiv hc w)
  rw [hsplit _ hYX, orientationEquivSingularHomology_orientationEquiv _ hc rfl hYX,
    Iso.inv_hom_id_apply, TopPair.singularHomologyCongrDegreeIso_hom, eqToHom_refl,
    ModuleCat.hom_id, LinearMap.id_apply, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← TopPair.singularHomologyMap_comp,
    closedStratumPairHom_cylinder_comp_cylinderProdClosedStratumPairHom f e he hc hp,
    TopPair.singularHomologyMap_comp, ModuleCat.hom_comp, LinearMap.comp_apply]

end Iso

end PLCell

end SymplecticGeometry

end
