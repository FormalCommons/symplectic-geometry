/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.ChainModel.FundamentalChain
public import SymplecticGeometry.AlgebraicTopology.ChainModel.IsoOrientation.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.ChangeOfCoefficients
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.OrderedChainFinset
import TauCeti.LinearAlgebra.LinearEquiv.Basic

/-!
# Isomorphisms of cells carry fundamental singular chains

Let `e : X ⟶ Y` be an isomorphism of cells (`SymplecticGeometry.PLCell.Iso`) that a map of
vertices `φ` realizes through the triangulations: the barycentric coordinates of `e x` are those
of `x` pushed forward along `φ`. Let `e.idxIso s = t`, and let `φ` be strictly increasing on each
face of the subcomplex of `s`. This file shows that the map of singular chains of `e` sends the
fundamental singular chain of `z` in `X.orientation s`
(`SymplecticGeometry.PLCell.fundamentalSingularChain`) to the fundamental singular chain of its
transport `e.orientationEquiv h z` (`SymplecticGeometry.PLCell.Iso.orientationEquiv`), moved from
degree `Y.dim t` to the equal degree `X.dim s`.

The homology classes of the two chains already correspond
(`SymplecticGeometry.PLCell.Iso.orientationEquivSingularHomology_orientationEquiv`); here the
chains themselves agree. The proof has three steps.

* Composed with the triangulation homeomorphism of `X`, the map `e` is the realization of the
  simplicial map of `φ` followed by the triangulation homeomorphism of `Y`: this is what it means
  for `φ` to realize `e`.
* The realization of a simplicial map strictly increasing on the cells of a chain carries its
  affine singular chain to the affine singular chain of its image
  (`TauCeti.singularChains_map_realizationMap_affineSingularChainLinearMap`).
* The image of the fundamental chain of `z` under the chain map of `φ` is the fundamental chain of
  the transport of `z`. Both are determined by their functions on finite sets of vertices, and
  there the transport moves each face `σ` to `σ.map φ`
  (`SymplecticGeometry.PLCell.Iso.toFinsetFinsupp_orientationEquiv_apply`).

## Main results

* `SymplecticGeometry.PLCell.Iso.singularChains_map_fundamentalSingularChain`: the map of singular
  chains of `e` sends the fundamental singular chain of `z` to that of `e.orientationEquiv h z`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016], §8.7.1
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1, the map from simplicial to singular
  chains
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.OrderedSimplicialChain

universe u

namespace SymplecticGeometry

namespace PLCell

namespace Iso

open PreAbstractSimplicialComplex AbstractSimplicialComplex

variable {X Y : PLCell.{u}} (e : X ⟶ Y) {φ : X.triangulation.ι ↪ Y.triangulation.ι}
  (hφ : X.triangulation.Realizes Y.triangulation φ e)

include hφ

/-- The triangulation homeomorphism of `X` followed by `e` is the realization of the simplicial
map of `φ` followed by the triangulation homeomorphism of `Y`. -/
private theorem triangulation_e_comp_eq_realizationMap_comp :
    TopCat.ofHom X.triangulation.e.toContinuousMap ≫
        TopCat.ofHom ⟨ConcreteCategory.hom e, map_continuous _⟩ =
      TopCat.ofHom (vertexSimplicialMap e hφ).realizationMap ≫
        TopCat.ofHom Y.triangulation.e.toContinuousMap := by
  ext y
  refine Y.triangulation.e.symm.injective (Subtype.ext ?_)
  simp only [TopCat.hom_comp, TopCat.hom_ofHom, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap, ContinuousMap.coe_mk, Homeomorph.symm_apply_apply,
    SimplicialMap.realizationMap_val, coe_vertexSimplicialMap]
  exact OrderedTriangulation.realizes_iff_forall_realization.mp hφ y

/-- **Isomorphisms of cells carry fundamental singular chains.** Let a map of vertices `φ` realize
the isomorphism of cells `e`, let `e.idxIso s = t`, and let `φ` be strictly increasing on each
face of the subcomplex of `s`. Then the map of singular chains of `e` sends the fundamental
singular chain of `z` to the fundamental singular chain of the transport `e.orientationEquiv h z`,
moved from degree `Y.dim t` to the equal degree `X.dim s`. -/
theorem singularChains_map_fundamentalSingularChain {s : X.Idx} {t : Y.Idx}
    (hmono : ∀ σ ∈ X.subcomplex s, StrictMonoOn φ (↑σ : Set X.triangulation.ι))
    (h : e.idxIso s = t) (z : X.orientation s) :
    (((singularChains (ULift.{u} ℤ)).map
        (TopCat.ofHom ⟨ConcreteCategory.hom e, map_continuous _⟩)).f (X.dim s)).hom
        (X.fundamentalSingularChain s z) =
      (((singularChains (ULift.{u} ℤ)).obj (TopCat.of Y)).XIsoOfEq
          (by rw [← h, dim_idxIso])).hom.hom
        (Y.fundamentalSingularChain t (e.orientationEquiv h z)) := by
  have ht : Y.dim t = X.dim s := by rw [← h, dim_idxIso]
  have hsupp : ∀ c ∈ (X.fundamentalChain s z).support,
      StrictMonoOn (vertexSimplicialMap e hφ) (↑c.val.val : Set X.triangulation.ι) :=
    fun c hc ↦ by
      rw [coe_vertexSimplicialMap]
      exact hmono _ (mem_supportedOn_iff.mp (X.fundamentalChain_mem_supportedOn s z) c hc)
  -- The chain map of `φ` carries the fundamental chain of `z` to that of its transport.
  have hchain : map ℤ (vertexSimplicialMap e hφ) (X.dim s) (X.fundamentalChain s z) =
      LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain Y.triangulation.K ℤ) ht
        (Y.fundamentalChain t (e.orientationEquiv h z)) := by
    have hcast : ∀ {m n : ℕ} (hmn : m = n) (y : OrderedSimplicialChain Y.triangulation.K ℤ m),
        toFinsetFinsupp ℤ n
            (LinearEquiv.cast (R := ℤ) (M := OrderedSimplicialChain Y.triangulation.K ℤ) hmn y) =
          toFinsetFinsupp ℤ m y := by
      rintro m n rfl y
      rw [LinearEquiv.cast_refl_apply]
    refine toFinsetFinsupp_injective ?_
    rw [toFinsetFinsupp_map_of_forall_mem_support_strictMonoOn _ _ hsupp,
      toFinsetFinsupp_fundamentalChain, hcast, toFinsetFinsupp_fundamentalChain,
      toFinsetFinsupp_orientationEquiv_apply e hφ hmono h, coe_vertexSimplicialMap]
    congr 1
    funext σ
    exact (Finset.map_eq_image φ σ).symm
  -- Moving an affine singular chain of `Y` to an equal degree is moving the ordered chain.
  have hdeg : ∀ {m n : ℕ} (hmn : m = n)
      (y : OrderedSimplicialChain Y.triangulation.K (ULift.{u} ℤ) m),
      (((singularChains (ULift.{u} ℤ)).obj (TopCat.of Y)).XIsoOfEq hmn).hom.hom
          ((((singularChains (ULift.{u} ℤ)).map
            (TopCat.ofHom Y.triangulation.e.toContinuousMap)).f m).hom
            (affineSingularChainLinearMap Y.triangulation.K (ULift.{u} ℤ) m y)) =
        (((singularChains (ULift.{u} ℤ)).map
            (TopCat.ofHom Y.triangulation.e.toContinuousMap)).f n).hom
          (affineSingularChainLinearMap Y.triangulation.K (ULift.{u} ℤ) n
            (LinearEquiv.cast (R := ULift.{u} ℤ)
              (M := OrderedSimplicialChain Y.triangulation.K (ULift.{u} ℤ)) hmn y)) := by
    rintro m n rfl y
    rw [HomologicalComplex.XIsoOfEq_rfl, CategoryTheory.Iso.refl_hom, ModuleCat.hom_id,
      LinearMap.id_apply, LinearEquiv.cast_refl_apply]
  -- By `triangulation_e_comp_eq_realizationMap_comp`, the map of singular chains of the
  -- triangulation homeomorphism of `X` followed by `e` is that of the realization of `φ`
  -- followed by the triangulation homeomorphism of `Y`.
  have hmap : ∀ w : ((singularChains (ULift.{u} ℤ)).obj
      (TopCat.of (Realization X.triangulation.K))).X (X.dim s),
      (((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom ⟨ConcreteCategory.hom e, map_continuous _⟩)).f (X.dim s)).hom
        ((((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom X.triangulation.e.toContinuousMap)).f (X.dim s)).hom w) =
      (((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom Y.triangulation.e.toContinuousMap)).f (X.dim s)).hom
        ((((singularChains (ULift.{u} ℤ)).map
          (TopCat.ofHom (vertexSimplicialMap e hφ).realizationMap)).f (X.dim s)).hom w) := by
    intro w
    have hw := congrArg (fun g ↦ (((singularChains (ULift.{u} ℤ)).map g).f (X.dim s)).hom w)
      (triangulation_e_comp_eq_realizationMap_comp e hφ)
    simpa only [Functor.map_comp, HomologicalComplex.comp_f, ModuleCat.hom_comp,
      LinearMap.comp_apply] using hw
  rw [fundamentalSingularChain_apply, fundamentalSingularChain_apply, hdeg ht]
  refine (hmap _).trans ?_
  rw [singularChains_map_realizationMap_affineSingularChainLinearMap _ _
      fun c hc ↦ hsupp c (Finsupp.support_mapRange hc),
    map_mapRange, hchain, ← mapRange_cast]

end Iso

end PLCell

end SymplecticGeometry

end
