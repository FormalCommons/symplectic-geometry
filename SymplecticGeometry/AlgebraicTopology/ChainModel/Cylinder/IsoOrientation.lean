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
import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Prod

/-!
# Naturality of the orientation modules of `s × Δ¹` in isomorphisms of cells

Let `X` be a cell and `s` a stratum of `X`. The map `PLCell.orientationCylinderProd s` compares
the orientation module of the stratum `interval s` of the cylinder `X.cylinder` with that of the
stratum `(s, ⊤)` of the product cell `X.prod (simplex 1)`; it is the map of relative top cycles of
the vertex embedding `PLCell.cylinderProdVertex`. This file shows that it commutes with the
transport of orientation modules along an isomorphism of cells `f : X ⟶ Y` realized by an
equivalence of vertices: the transport along the cylinder `PLCell.Iso.cylinder f e he` on the side
of the cylinders, and along `f.prod (𝟙 (simplex 1))` on the side of the products.

The isomorphism of cylinders need not be simplicial, so the comparison is made in singular
homology, where `orientationCylinderProd s` is the map of the map of pairs
`PLCell.cylinderProdClosedStratumPairHom s`
(`PLCell.orientationEquivSingularHomology_orientationCylinderProd`). The two composite maps of
pairs of closed strata agree on points
(`PLCell.Iso.closedStratumPairHom_cylinder_comp_cylinderProdClosedStratumPairHom`).

The last section deduces that the isomorphism `PLCell.orientationCylinderInterval s`, from the
orientation module of `s` to that of `interval s`, is natural in the same isomorphisms. Its
composite with `orientationCylinderProd s` is the product orientation with the standard generator
of `simplex 1` (`PLCell.orientationCylinderProd_orientationCylinderInterval`), which is natural
in `f.prod (𝟙 (simplex 1))` (`PLCell.Iso.orientationEquiv_prod_orientationProd_tmul`, with
`PLCell.Iso.orientationEquiv_id` for the factor `simplex 1`); and `orientationCylinderProd t` is
injective.

## Main results

* `SymplecticGeometry.PLCell.Iso.orientationCylinderProd_orientationEquiv_cylinder`: the
  naturality of `orientationCylinderProd` under isomorphisms of cells realized by equivalences of
  vertices.
* `SymplecticGeometry.PLCell.Iso.orientationEquiv_cylinder_orientationCylinderInterval`: the
  naturality of `orientationCylinderInterval` under the same isomorphisms, on elements;
  `SymplecticGeometry.PLCell.Iso.orientationEquiv_cylinder_comp_orientationCylinderInterval`:
  the same, as an equality of linear maps.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
-/

public section

noncomputable section

open CategoryTheory TauCeti

namespace SymplecticGeometry

namespace PLCell

universe u

variable {X Y : PLCell.{u}}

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
  TopPair.ofInclusion_hom_ext fun p ↦ by simp [cylinder_apply]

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

/-! ### Naturality of the orientation module of `s × Δ¹` -/

/-- **The orientation module of `s × Δ¹` is natural in isomorphisms of cells**, on elements. Let
`f : X ⟶ Y` be an isomorphism of cells realized by an equivalence `e` of the vertices of the
triangulations, and let `f.idxIso s = t`. For an orientation `z` of `s`, transporting
`PLCell.orientationCylinderInterval s z` along the cylinder `PLCell.Iso.cylinder f e he` gives
`PLCell.orientationCylinderInterval t` of the transport of `z` along `f`. No sign appears. -/
theorem orientationEquiv_cylinder_orientationCylinderInterval {s : X.Idx} {t : Y.Idx}
    (h : f.idxIso s = t) (z : X.orientation s) :
    (cylinder f e he).orientationEquiv (by rw [cylinder_idxIso_interval, h])
        (X.orientationCylinderInterval s z) =
      Y.orientationCylinderInterval t (f.orientationEquiv h z) := by
  apply Y.orientationCylinderProd_injective t
  rw [orientationCylinderProd_orientationEquiv_cylinder f e he h,
    orientationCylinderProd_orientationCylinderInterval,
    orientationCylinderProd_orientationCylinderInterval,
    Iso.orientationEquiv_prod_orientationProd_tmul f (𝟙 (simplex.{u} 1)) h (OrderIso.map_top _),
    orientationEquiv_id, LinearEquiv.refl_apply]

/-- **The orientation module of `s × Δ¹` is natural in isomorphisms of cells.** For an isomorphism
of cells `f : X ⟶ Y` realized by an equivalence `e` of vertices, with `f.idxIso s = t`, the
isomorphism `PLCell.orientationCylinderInterval s` followed by the transport along the cylinder
`PLCell.Iso.cylinder f e he` is the transport along `f` followed by
`PLCell.orientationCylinderInterval t`. -/
theorem orientationEquiv_cylinder_comp_orientationCylinderInterval {s : X.Idx} {t : Y.Idx}
    (h : f.idxIso s = t) :
    ((cylinder f e he).orientationEquiv
        (s := CylinderIdx.interval s) (t := CylinderIdx.interval t)
        (by rw [cylinder_idxIso_interval, h])).toLinearMap ∘ₗ
        (X.orientationCylinderInterval s).toLinearMap =
      (Y.orientationCylinderInterval t).toLinearMap ∘ₗ (f.orientationEquiv h).toLinearMap :=
  LinearMap.ext fun z ↦ orientationEquiv_cylinder_orientationCylinderInterval f e he h z

end Iso

end PLCell

end SymplecticGeometry

end
