/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.ULift
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import SymplecticGeometry.Algebra.Homology.HomologySequence
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

/-!
# Relative simplicial homology across universes

The universe lift of a pair `P` of simplicial sets (`SSetPair.uliftFunctor`) lifts both simplicial
sets by Tau Ceti's `SSet.uliftFunctor`. This file shows that relative simplicial chains and
homology commute with the universe lift of the pair and of the coefficient module.

* The universe lift of modules preserves cokernels, so the comparison of chains of simplicial sets
  `SSet.mapChainComplexUliftIso` descends to relative chains (`SSetPair.mapChainComplexUliftIso`).
* Since the lift of modules is exact, this gives the comparison of relative homology
  `SSetPair.uliftHomologyIso`, natural in the pair
  (`SSetPair.map_homologyMap_comp_uliftHomologyIso_hom`).
* The comparison commutes with the connecting morphisms
  (`SSetPair.map_homologyδ_comp_uliftHomologyIso_hom`), by the compatibility of exact functors
  with connecting morphisms,
  `HomologicalComplex.HomologySequence.δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app`,
  and the naturality of the connecting morphism in maps of short exact sequences.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits

universe w v u

namespace SSetPair

/-- The universe lift of a pair of simplicial sets: both simplicial sets are lifted by
`SSet.uliftFunctor`. -/
-- Reducible and exposed, so that the sides of a lifted pair are, also for `rw` and `simp`, the
-- lifted sides, as the comparisons of chains and of singular simplicial sets need.
@[expose, reducible]
def uliftFunctor : SSetPair.{v} ⥤ SSetPair.{max v u} where
  obj P := SSetPair.of (SSet.uliftFunctor.{u}.map P.hom)
  map f := SSetPair.homMk (SSet.uliftFunctor.map f.left) (SSet.uliftFunctor.map f.right)
    ((Functor.map_comp ..).symm.trans ((congrArg SSet.uliftFunctor.{u}.map (Arrow.w f.hom)).trans
      (Functor.map_comp ..)))

variable {k : Type w} [Ring k]

/-- The universe lift of the relative chains of a pair `P` of simplicial sets with coefficients in
`M` is the relative chain complex of the lifted pair with coefficients in the lift of `M`. -/
def mapChainComplexUliftIso (P : SSetPair.{v}) (M : ModuleCat.{v} k) :
    ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _).obj (P.chainComplex M) ≅
      (uliftFunctor.{v, u}.obj P).chainComplex ((ModuleCat.uliftFunctor.{u} k).obj M) :=
  IsColimit.coconePointsIsoOfNatIso
    (isColimitOfPreserves ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _)
      (P.isColimitCokernelCoforkChainComplex M))
    ((uliftFunctor.{v, u}.obj P).isColimitCokernelCoforkChainComplex _)
    (parallelPair.ext (SSet.mapChainComplexUliftIso.{w, v, u} P.left M)
      (SSet.mapChainComplexUliftIso.{w, v, u} P.right M)
      (SSet.map_chainComplexMap_comp_mapChainComplexUliftIso_hom P.hom M) (by simp))

/-- The comparison `SSetPair.mapChainComplexUliftIso` is compatible with the quotient maps from
the chains of the ambient simplicial sets. -/
@[reassoc]
lemma map_chainComplexπ_comp_mapChainComplexUliftIso_hom (P : SSetPair.{v})
    (M : ModuleCat.{v} k) :
    ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _).map (P.chainComplexπ M) ≫
        (P.mapChainComplexUliftIso M).hom =
      (SSet.mapChainComplexUliftIso.{w, v, u} P.right M).hom ≫
        (uliftFunctor.{v, u}.obj P).chainComplexπ _ :=
    by
  rw [mapChainComplexUliftIso]
  exact IsColimit.comp_coconePointsIsoOfNatIso_hom
    (isColimitOfPreserves ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _)
      (P.isColimitCokernelCoforkChainComplex M))
    ((uliftFunctor.{v, u}.obj P).isColimitCokernelCoforkChainComplex _)
    (parallelPair.ext (SSet.mapChainComplexUliftIso.{w, v, u} P.left M)
      (SSet.mapChainComplexUliftIso.{w, v, u} P.right M)
      (SSet.map_chainComplexMap_comp_mapChainComplexUliftIso_hom P.hom M) (by simp))
    WalkingParallelPair.one

instance (P : SSetPair.{v}) (M : ModuleCat.{v} k) :
    Epi (((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _).map (P.chainComplexπ M)) :=
  HomologicalComplex.epi_of_epi_f _ fun n ↦ by
    dsimp only [Functor.mapHomologicalComplex_map_f]
    infer_instance

/-- The comparison `SSetPair.mapChainComplexUliftIso` is natural in the pair. -/
@[reassoc]
lemma map_chainComplexMap_comp_mapChainComplexUliftIso_hom {P Q : SSetPair.{v}} (f : P ⟶ Q)
    (M : ModuleCat.{v} k) :
    ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _).map (chainComplexMap f M) ≫
        (Q.mapChainComplexUliftIso M).hom =
      (P.mapChainComplexUliftIso M).hom ≫ chainComplexMap (uliftFunctor.{v, u}.map f) _ := by
  rw [← cancel_epi (((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _).map
    (P.chainComplexπ M)), ← Functor.map_comp_assoc, ← chainComplexπ_naturality,
    Functor.map_comp_assoc, map_chainComplexπ_comp_mapChainComplexUliftIso_hom,
    map_chainComplexπ_comp_mapChainComplexUliftIso_hom_assoc]
  exact (SSet.map_chainComplexMap_comp_mapChainComplexUliftIso_hom_assoc f.right M _).trans
    (congrArg _ (chainComplexπ_naturality _ (uliftFunctor.{v, u}.map f)))

/-- The universe lift of the relative homology of a pair `P` of simplicial sets with coefficients
in `M` is the relative homology of the lifted pair with coefficients in the lift of `M`. -/
def uliftHomologyIso (P : SSetPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj (P.homology M n) ≅
      (uliftFunctor.{v, u}.obj P).homology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplexCompHomologyFunctorIso _ n).symm.app
      (P.chainComplex M) ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (P.mapChainComplexUliftIso M)

/-- The comparison `SSetPair.uliftHomologyIso` is the identification of the lift of the relative
homology with the homology of the lifted relative chains, followed by the map on homology of
`SSetPair.mapChainComplexUliftIso`. -/
lemma uliftHomologyIso_hom (P : SSetPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (P.uliftHomologyIso M n).hom =
      ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplexCompHomologyFunctorIso _ n).inv.app
          (P.chainComplex M) ≫
        HomologicalComplex.homologyMap (P.mapChainComplexUliftIso M).hom n :=
  (rfl)

/-- The comparison `SSetPair.uliftHomologyIso` is natural in the pair. -/
@[reassoc]
lemma map_homologyMap_comp_uliftHomologyIso_hom {P Q : SSetPair.{v}} (f : P ⟶ Q)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (SSetPair.homologyMap f M n) ≫
        (Q.uliftHomologyIso M n).hom =
      (P.uliftHomologyIso M n).hom ≫ SSetPair.homologyMap (uliftFunctor.{v, u}.map f) _ n := by
  rw [uliftHomologyIso_hom, uliftHomologyIso_hom, Category.assoc,
    SSetPair.homologyMap, ← HomologicalComplex.homologyMap_comp,
    ← map_chainComplexMap_comp_mapChainComplexUliftIso_hom, HomologicalComplex.homologyMap_comp]
  exact ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplexCompHomologyFunctorIso _
    n).inv.naturality_assoc (chainComplexMap f M) _

/-- The comparison `SSetPair.uliftHomologyIso` commutes with the connecting morphisms, the
homology of the smaller simplicial set being compared by `SSet.uliftHomologyIso`. -/
@[reassoc]
lemma map_homologyδ_comp_uliftHomologyIso_hom (P : SSetPair.{v}) (M : ModuleCat.{v} k)
    (n m : ℕ) (h : m + 1 = n) :
    (ModuleCat.uliftFunctor.{u} k).map (P.homologyδ M n m h) ≫
        (SSet.uliftHomologyIso.{w, v, u} P.left M m).hom =
      (P.uliftHomologyIso M n).hom ≫ (uliftFunctor.{v, u}.obj P).homologyδ _ n m h := by
  have hS := P.shortExact_chainComplexShortComplex M
  have hnm : (ComplexShape.down ℕ).Rel n m := by simpa using h
  let φ : (P.chainComplexShortComplex M).map
        ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex (ComplexShape.down ℕ)) ⟶
      (uliftFunctor.{v, u}.obj P).chainComplexShortComplex ((ModuleCat.uliftFunctor.{u} k).obj M) :=
    { τ₁ := (SSet.mapChainComplexUliftIso.{w, v, u} P.left M).hom
      τ₂ := (SSet.mapChainComplexUliftIso.{w, v, u} P.right M).hom
      τ₃ := (P.mapChainComplexUliftIso M).hom
      comm₁₂ := (SSet.map_chainComplexMap_comp_mapChainComplexUliftIso_hom P.hom M).symm
      comm₂₃ := (map_chainComplexπ_comp_mapChainComplexUliftIso_hom P M).symm }
  have hδ := HomologicalComplex.HomologySequence.δ_naturality φ
    (hS.map_of_exact ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _))
    ((uliftFunctor.{v, u}.obj P).shortExact_chainComplexShortComplex _) n m hnm
  have hF :=
    (HomologicalComplex.HomologySequence.δ_comp_mapHomologicalComplexCompHomologyFunctorIso_hom_app
      (ModuleCat.uliftFunctor.{u} k) hS
      (hS.map_of_exact ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _)) n m hnm).symm
  rw [uliftHomologyIso_hom, SSet.uliftHomologyIso_hom, SSet.homologyMapCoefficientsIso_hom,
    Category.assoc, ← HomologicalComplex.homologyMap_comp, ← SSet.mapChainComplexUliftIso_hom]
  rw [homologyδ, homologyδ, ← cancel_epi
      (((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
        (P.chainComplex M)),
    Category.assoc, Iso.hom_inv_id_app_assoc]
  refine ((reassoc_of% hF) _).trans ?_
  rw [Iso.hom_inv_id_app_assoc]
  exact hδ

end SSetPair

end
