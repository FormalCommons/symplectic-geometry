/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.ULift
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.MapCoefficients
import SymplecticGeometry.Algebra.Homology.HomologySequence
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Relative.Basic

/-!
# Relative simplicial homology across universes

The universe lift of a pair `P` of simplicial sets (`SSetPair.uliftFunctor`) lifts both simplicial
sets by Tau Ceti's `SSet.uliftFunctor`. This file shows that relative simplicial chains and
homology commute with the universe lift of the pair and of the coefficient module.

* The relative chains of `P` with coefficients in an object `M` of a preadditive category are the
  relative chains of the lifted pair: the comparison `SSet.chainComplexUliftIso` of the chains of
  both simplicial sets descends to the cokernels (`SSetPair.chainComplexUliftIso`).
* The universe lift of modules is exact and preserves coproducts, so it commutes with relative
  homology (`SSetPair.homologyMapCoefficientsIso`); followed by the map on homology of
  `SSetPair.chainComplexUliftIso`, this gives the comparison of relative homology
  `SSetPair.uliftHomologyIso`, natural in the pair
  (`SSetPair.map_homologyMap_comp_uliftHomologyIso_hom`).
* The comparison commutes with the connecting morphisms
  (`SSetPair.map_homologyδ_comp_uliftHomologyIso_hom`), by one application of the library's
  lemma on connecting morphisms along an exact functor
`HomologySequence.map_δ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_comp_homologyMap`
  to the universe lift of modules and to the map of short exact sequences of pairs that composes
  `SSetPair.chainComplexShortComplexMapIso` with the relabellings `SSet.chainComplexUliftIso` and
  `SSetPair.chainComplexUliftIso`.
* The comparison commutes with the maps from the homology of the larger simplicial set to relative
  homology (`SSetPair.map_homologyπ_comp_uliftHomologyIso_hom`).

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

section Chains

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{v} C]
  [HasCoproducts.{max v u} C]

/-- The relative chains of a pair `P` of simplicial sets with coefficients in `M` are the relative
chains of its universe lift: the map of cokernels induced by `SSet.chainComplexUliftIso` on the
chains of both simplicial sets of the pair. -/
def chainComplexUliftIso (P : SSetPair.{v}) (M : C) :
    P.chainComplex M ≅ (uliftFunctor.{v, u}.obj P).chainComplex M :=
  IsColimit.coconePointsIsoOfNatIso (P.isColimitCokernelCoforkChainComplex M)
    ((uliftFunctor.{v, u}.obj P).isColimitCokernelCoforkChainComplex M)
    (parallelPair.ext (P.left.chainComplexUliftIso.{v, u} M)
      (P.right.chainComplexUliftIso.{v, u} M)
      (SSet.chainComplexMap_comp_chainComplexUliftIso_hom P.hom M) (by simp))

/-- The comparison `SSetPair.chainComplexUliftIso` is compatible with the quotient maps from the
chains of the larger simplicial sets. -/
@[reassoc]
lemma chainComplexπ_comp_chainComplexUliftIso_hom (P : SSetPair.{v}) (M : C) :
    P.chainComplexπ M ≫ (P.chainComplexUliftIso.{v, u} M).hom =
      (P.right.chainComplexUliftIso.{v, u} M).hom ≫ (uliftFunctor.{v, u}.obj P).chainComplexπ M :=
  IsColimit.comp_coconePointsIsoOfNatIso_hom (P.isColimitCokernelCoforkChainComplex M)
    ((uliftFunctor.{v, u}.obj P).isColimitCokernelCoforkChainComplex M)
    (parallelPair.ext (P.left.chainComplexUliftIso.{v, u} M)
      (P.right.chainComplexUliftIso.{v, u} M)
      (SSet.chainComplexMap_comp_chainComplexUliftIso_hom P.hom M) (by simp))
    WalkingParallelPair.one

/-- The comparison `SSetPair.chainComplexUliftIso` is natural in the pair. -/
@[reassoc]
lemma chainComplexMap_comp_chainComplexUliftIso_hom {P Q : SSetPair.{v}} (f : P ⟶ Q) (M : C) :
    chainComplexMap f M ≫ (Q.chainComplexUliftIso.{v, u} M).hom =
      (P.chainComplexUliftIso M).hom ≫ chainComplexMap (uliftFunctor.{v, u}.map f) M := by
  rw [← cancel_epi (P.chainComplexπ M), ← chainComplexπ_naturality_assoc,
    chainComplexπ_comp_chainComplexUliftIso_hom, chainComplexπ_comp_chainComplexUliftIso_hom_assoc,
    SSet.chainComplexMap_comp_chainComplexUliftIso_hom_assoc]
  exact congrArg _ (chainComplexπ_naturality _ (uliftFunctor.{v, u}.map f))

end Chains

variable {k : Type w} [Ring k]

/-- The universe lift of the relative homology of a pair `P` of simplicial sets with coefficients
in `M` is the relative homology of the lifted pair with coefficients in the lift of `M`. -/
def uliftHomologyIso (P : SSetPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj (P.homology M n) ≅
      (uliftFunctor.{v, u}.obj P).homology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  P.homologyMapCoefficientsIso (ModuleCat.uliftFunctor.{u} k) M n ≪≫
    HomologicalComplex.homologyMapIso (P.chainComplexUliftIso.{v, u} _) n

/-- The comparison `SSetPair.uliftHomologyIso` is the comparison
`SSetPair.homologyMapCoefficientsIso` for the universe lift of modules, followed by the map on
homology of `SSetPair.chainComplexUliftIso`. -/
lemma uliftHomologyIso_hom (P : SSetPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (P.uliftHomologyIso M n).hom =
      (P.homologyMapCoefficientsIso (ModuleCat.uliftFunctor.{u} k) M n).hom ≫
        HomologicalComplex.homologyMap (P.chainComplexUliftIso.{v, u} _).hom n :=
  (rfl)

/-- The comparison `SSetPair.uliftHomologyIso` is natural in the pair. -/
@[reassoc]
lemma map_homologyMap_comp_uliftHomologyIso_hom {P Q : SSetPair.{v}} (f : P ⟶ Q)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (SSetPair.homologyMap f M n) ≫
        (Q.uliftHomologyIso M n).hom =
      (P.uliftHomologyIso M n).hom ≫ SSetPair.homologyMap (uliftFunctor.{v, u}.map f) _ n := by
  rw [uliftHomologyIso_hom, uliftHomologyIso_hom, homologyMapCoefficientsIso_hom_naturality_assoc,
    Category.assoc, SSetPair.homologyMap, SSetPair.homologyMap,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    chainComplexMap_comp_chainComplexUliftIso_hom]

/-- The comparison `SSetPair.uliftHomologyIso` commutes with the connecting morphisms, the
homology of the smaller simplicial set being compared by `SSet.uliftHomologyIso`. -/
@[reassoc]
lemma map_homologyδ_comp_uliftHomologyIso_hom (P : SSetPair.{v}) (M : ModuleCat.{v} k)
    (n m : ℕ) (h : m + 1 = n) :
    (ModuleCat.uliftFunctor.{u} k).map (P.homologyδ M n m h) ≫
        (SSet.uliftHomologyIso.{w, v, u} P.left M m).hom =
      (P.uliftHomologyIso M n).hom ≫ (uliftFunctor.{v, u}.obj P).homologyδ _ n m h := by
  open HomologicalComplex.HomologySequence in
  have hδ := map_δ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_comp_homologyMap _
    (P.shortExact_chainComplexShortComplex M) n m (by simpa using h)
    ((uliftFunctor.{v, u}.obj P).shortExact_chainComplexShortComplex _)
    ((P.chainComplexShortComplexMapIso (ModuleCat.uliftFunctor.{u} k) M).hom ≫
      { τ₁ := (P.left.chainComplexUliftIso.{v, u} _).hom
        τ₂ := (P.right.chainComplexUliftIso.{v, u} _).hom
        τ₃ := (P.chainComplexUliftIso.{v, u} _).hom
        comm₁₂ := (SSet.chainComplexMap_comp_chainComplexUliftIso_hom P.hom _).symm
        comm₂₃ := (chainComplexπ_comp_chainComplexUliftIso_hom P _).symm })
  rw [SSet.uliftHomologyIso_hom, SSet.homologyMapCoefficientsIso_hom, uliftHomologyIso_hom,
    homologyMapCoefficientsIso_hom, homologyδ, homologyδ]
  simpa only [ShortComplex.comp_τ₁, ShortComplex.comp_τ₃, chainComplexShortComplexMapIso_hom_τ₁,
    chainComplexShortComplexMapIso_hom_τ₃, HomologicalComplex.homologyMap_comp, Functor.id_obj,
    Category.assoc] using hδ

/-- The comparison `SSetPair.uliftHomologyIso` commutes with the maps from the homology of the
larger simplicial set to relative homology, the former being compared by `SSet.uliftHomologyIso`. -/
@[reassoc]
lemma map_homologyπ_comp_uliftHomologyIso_hom (P : SSetPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (P.homologyπ M n) ≫ (P.uliftHomologyIso M n).hom =
      (SSet.uliftHomologyIso.{w, v, u} P.right M n).hom ≫
        (uliftFunctor.{v, u}.obj P).homologyπ _ n := by
  rw [uliftHomologyIso_hom, SSet.uliftHomologyIso_hom,
    map_homologyπ_comp_homologyMapCoefficientsIso_hom_assoc, Category.assoc, homologyπ, homologyπ,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    chainComplexπ_comp_chainComplexUliftIso_hom]

end SSetPair

end
