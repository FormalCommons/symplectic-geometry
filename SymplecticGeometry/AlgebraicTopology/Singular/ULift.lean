/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.SimplicialSet.ULift
public import TauCeti.AlgebraicTopology.Singular.Relative
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic
import Mathlib.Algebra.Category.Grp.Ulift
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import SymplecticGeometry.Algebra.Homology.HomologySequence

/-!
# Singular homology across universes

A topological pair `P : TopPair.{v}` and a module `M : ModuleCat.{v} k` can be moved to a larger
universe by wrapping the spaces and the module in `ULift`. This file shows that relative singular
homology commutes with this change of universe: the universe lift of `Hₙ(P; M)` is
`Hₙ(P'; M')`, where `P'` is the lifted pair and `M'` the lifted module
(`TopPair.uliftSingularHomologyIso`), naturally in maps of pairs
(`TopPair.map_singularHomologyMap_comp_uliftSingularHomologyIso_hom`). With the same comparison for
the singular homology of a space (`TopCat.uliftSingularHomologyIso`) it commutes with the
connecting morphisms of the long exact sequences
(`TopPair.map_singularHomologyδ_comp_uliftSingularHomologyIso_hom`).

The comparison is built in three steps.

* The universe lift of modules `ModuleCat.uliftFunctor` preserves coproducts, so it carries the
  chains of a simplicial set `X` with coefficients in `M` to the chains of `X` with coefficients
  in `M'` (Mathlib's `SSet.chainComplexFunctorObjCompMapIso`). These are the chains of the lifted
  simplicial set, whose simplices are those of `X` (`SSet.chainComplexUliftIso`). Together they
  give `SSet.mapChainComplexUliftIso`, and, since the lift of modules is exact, the comparison of
  relative chains of pairs of simplicial sets (`SSetPair.mapChainComplexUliftIso`) and of homology
  (`SSet.uliftHomologyIso`, `SSetPair.uliftHomologyIso`).
* A singular simplex of the lift of a space `X` is a singular simplex of `X` followed by the
  homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X`, so the singular simplicial set of the lift is the
  lift of the singular simplicial set (`TopCat.toSSetUliftIso`), and likewise for pairs
  (`TopPair.toSSetPairUliftIso`).
* Combining the two gives `TopPair.uliftSingularHomologyIso`. Its compatibility with the connecting
  morphisms comes from that of exact functors (`CategoryTheory.ShortComplex.ShortExact.map_δ`)
  and the naturality of the connecting morphism in maps of short exact sequences.

## Main definitions

* `SSetPair.uliftFunctor`, `TopPair.uliftFunctor`: the universe lifts of pairs of simplicial sets
  and of topological pairs.
* `SSet.uliftHomologyIso`, `SSetPair.uliftHomologyIso`: the comparison for the homology of
  simplicial sets and of their pairs.
* `TopCat.uliftSingularHomologyIso`, `TopPair.uliftSingularHomologyIso`: the comparison for
  singular homology and for relative singular homology.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits Simplicial

universe w v u

namespace ModuleCat

variable (R : Type w) [Ring R]

/-- The universe lift of modules preserves colimits of shapes in the universe of its source. -/
instance preservesColimitsOfShape_uliftFunctor (J : Type v) [SmallCategory J] :
    PreservesColimitsOfShape J (uliftFunctor.{u, v} R) :=
  have : PreservesColimitsOfShape J
      (uliftFunctor.{u, v} R ⋙ forget₂ _ AddCommGrpCat) :=
    inferInstanceAs (PreservesColimitsOfShape J
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat ⋙ AddCommGrpCat.uliftFunctor.{u}))
  preservesColimitsOfShape_of_reflects_of_preserves _ (forget₂ _ AddCommGrpCat)

end ModuleCat

namespace SSet

section Desc

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{v} C]

/-- The map out of the `n`-chains of a simplicial set `X` with coefficients in `M` that is `f x`
on the summand of each `n`-simplex `x`. -/
def chainComplexXDesc (X : SSet.{v}) {M T : C} {n : ℕ} (f : X _⦋n⦌ → (M ⟶ T)) :
    (X.chainComplex M).X n ⟶ T :=
  Cofan.IsColimit.desc (X.isColimitChainComplexXCofan M n) f

/-- On the summand of `x`, the map `SSet.chainComplexXDesc f` is `f x`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_chainComplexXDesc (X : SSet.{v}) {M T : C} {n : ℕ} (f : X _⦋n⦌ → (M ⟶ T))
    (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ X.chainComplexXDesc f = f x :=
  Cofan.IsColimit.fac _ f x

end Desc

variable {C : Type*} [Category* C] [Preadditive C] [HasCoproducts.{v} C]
  [HasCoproducts.{max v u} C]

/-- The chains of a simplicial set `X` with coefficients in `M` are the chains of its universe
lift: the `n`-simplex `x` of `X` corresponds to the `n`-simplex `ULift.up x` of the lift. -/
def chainComplexUliftIso (X : SSet.{v}) (M : C) :
    X.chainComplex M ≅ (uliftFunctor.{u}.obj X).chainComplex M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦
      { hom := X.chainComplexXDesc
          fun x ↦ (uliftFunctor.{u}.obj X).ιChainComplex (X.uliftFunctorObjEquiv _ x)
        inv := (uliftFunctor.{u}.obj X).chainComplexXDesc
          fun x ↦ X.ιChainComplex ((X.uliftFunctorObjEquiv _).symm x)
        hom_inv_id := by ext x; simp
        inv_hom_id := by ext x; simp })
    (by
      rintro _ n rfl
      ext x
      simp only [ιChainComplex_chainComplexXDesc_assoc, ιChainComplex_d, ιChainComplex_d_assoc,
        Preadditive.sum_comp, Preadditive.zsmul_comp, ιChainComplex_chainComplexXDesc]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [SimplicialObject.δ, SimplicialObject.δ, uliftFunctor_obj_map_uliftFunctorObjEquiv])

/-- On the summand of an `n`-simplex `x` of `X`, the comparison `SSet.chainComplexUliftIso` is the
inclusion of the summand of `ULift.up x`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_chainComplexUliftIso_hom_f (X : SSet.{v}) (M : C) {n : ℕ} (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ (X.chainComplexUliftIso.{v, u} M).hom.f n =
      (uliftFunctor.{u}.obj X).ιChainComplex (X.uliftFunctorObjEquiv _ x) :=
  ιChainComplex_chainComplexXDesc ..

/-- The comparison `SSet.chainComplexUliftIso` is natural in the simplicial set. -/
@[reassoc]
lemma chainComplexMap_comp_chainComplexUliftIso_hom {X Y : SSet.{v}} (f : X ⟶ Y) (M : C) :
    chainComplexMap f M ≫ (Y.chainComplexUliftIso.{v, u} M).hom =
      (X.chainComplexUliftIso M).hom ≫ chainComplexMap (uliftFunctor.{u}.map f) M := by
  ext n x
  simp

section Module

variable {k : Type w} [Ring k]

/-- The universe lift of the chains of `X : SSet.{v}` with coefficients in `M : ModuleCat.{v} k`
is the chain complex of the universe lift of `X` with coefficients in the universe lift of `M`. -/
def mapChainComplexUliftIso (X : SSet.{v}) (M : ModuleCat.{v} k) :
    ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _).obj (X.chainComplex M) ≅
      (uliftFunctor.{u}.obj X).chainComplex ((ModuleCat.uliftFunctor.{u} k).obj M) :=
  (chainComplexFunctorObjCompMapIso (ModuleCat.uliftFunctor.{u} k) M).app X ≪≫
    X.chainComplexUliftIso.{v, u} _

/-- On the summand of an `n`-simplex `x` of `X`, the comparison `SSet.mapChainComplexUliftIso` is
the inclusion of the summand of `ULift.up x`. -/
@[reassoc]
lemma map_ιChainComplex_mapChainComplexUliftIso_hom_f (X : SSet.{v}) (M : ModuleCat.{v} k)
    {n : ℕ} (x : X _⦋n⦌) :
    (ModuleCat.uliftFunctor.{u} k).map (X.ιChainComplex x) ≫
        (X.mapChainComplexUliftIso M).hom.f n =
      (uliftFunctor.{u}.obj X).ιChainComplex (X.uliftFunctorObjEquiv _ x) := by
  rw [mapChainComplexUliftIso, Iso.trans_hom, HomologicalComplex.comp_f, Iso.app_hom,
    map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc,
    ιChainComplex_chainComplexUliftIso_hom_f]

/-- The comparison `SSet.mapChainComplexUliftIso` is natural in the simplicial set. -/
@[reassoc]
lemma map_chainComplexMap_comp_mapChainComplexUliftIso_hom {X Y : SSet.{v}} (f : X ⟶ Y)
    (M : ModuleCat.{v} k) :
    ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplex _).map (chainComplexMap f M) ≫
        (Y.mapChainComplexUliftIso M).hom =
      (X.mapChainComplexUliftIso M).hom ≫ chainComplexMap (uliftFunctor.{u}.map f) _ := by
  simp only [mapChainComplexUliftIso, Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [← chainComplexMap_comp_chainComplexUliftIso_hom]
  exact (chainComplexFunctorObjCompMapIso (ModuleCat.uliftFunctor.{u} k) M).hom.naturality_assoc
    f _

/-- The universe lift of the homology of `X : SSet.{v}` with coefficients in `M` is the homology
of the universe lift of `X` with coefficients in the universe lift of `M`. -/
def uliftHomologyIso (X : SSet.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj (X.homology M n) ≅
      (uliftFunctor.{u}.obj X).homology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplexCompHomologyFunctorIso _ n).symm.app
      (X.chainComplex M) ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso (X.mapChainComplexUliftIso M)

/-- The comparison `SSet.uliftHomologyIso` is natural in the simplicial set. -/
@[reassoc]
lemma map_homologyMap_comp_uliftHomologyIso_hom {X Y : SSet.{v}} (f : X ⟶ Y)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (SSet.homologyMap f M n) ≫ (Y.uliftHomologyIso M n).hom =
      (X.uliftHomologyIso M n).hom ≫ SSet.homologyMap (uliftFunctor.{u}.map f) _ n := by
  simp only [uliftHomologyIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, Category.assoc]
  rw [SSet.homologyMap, ← HomologicalComplex.homologyMap_comp,
    ← map_chainComplexMap_comp_mapChainComplexUliftIso_hom, HomologicalComplex.homologyMap_comp]
  exact ((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplexCompHomologyFunctorIso _
    n).inv.naturality_assoc (chainComplexMap f M) _

end Module

end SSet

namespace SSetPair

/-- The universe lift of simplicial sets preserves monomorphisms. -/
instance {X Y : SSet.{v}} (f : X ⟶ Y) [Mono f] : Mono (SSet.uliftFunctor.{u}.map f) := by
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro x y h
  have := (NatTrans.mono_iff_mono_app f).1 inferInstance n
  rw [mono_iff_injective] at this
  exact ULift.ext (this (by simpa using congrArg ULift.down h))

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

/-- The comparison `SSetPair.uliftHomologyIso` is natural in the pair. -/
@[reassoc]
lemma map_homologyMap_comp_uliftHomologyIso_hom {P Q : SSetPair.{v}} (f : P ⟶ Q)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (SSetPair.homologyMap f M n) ≫
        (Q.uliftHomologyIso M n).hom =
      (P.uliftHomologyIso M n).hom ≫ SSetPair.homologyMap (uliftFunctor.{v, u}.map f) _ n := by
  simp only [uliftHomologyIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    HomologicalComplex.homologyFunctor_map, Category.assoc]
  rw [SSetPair.homologyMap, ← HomologicalComplex.homologyMap_comp,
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
  have hF := hS.map_δ (ModuleCat.uliftFunctor.{u} k) n m hnm
  simp only [uliftHomologyIso, SSet.uliftHomologyIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom, HomologicalComplex.homologyFunctor_map]
  rw [homologyδ, homologyδ, ← cancel_epi
      (((ModuleCat.uliftFunctor.{u} k).mapHomologicalComplexCompHomologyFunctorIso _ n).hom.app
        (P.chainComplex M)),
    Category.assoc, Iso.hom_inv_id_app_assoc]
  refine ((reassoc_of% hF) _).trans ?_
  rw [Iso.hom_inv_id_app_assoc]
  exact hδ

end SSetPair

namespace TopCat

/-- The singular simplicial set of the universe lift of a space `X` is the universe lift of the
singular simplicial set of `X`: a singular simplex of the lift is a singular simplex of `X`
followed by the homeomorphism `X ≃ₜ TopCat.uliftFunctor.obj X`. -/
def toSSetUliftIso (X : TopCat.{v}) :
    toSSet.obj (uliftFunctor.{u}.obj X) ≅ SSet.uliftFunctor.{u}.obj (toSSet.obj X) :=
  NatIso.ofComponents (fun n ↦ Equiv.toIso
    (((uliftFunctor.{u}.obj X).toSSetObjEquiv n).trans
      (((Homeomorph.refl _).continuousMapCongr X.uliftFunctorObjHomeo.{u}.symm).trans
        ((X.toSSetObjEquiv n).symm.trans Equiv.ulift.symm))))
    (fun _ ↦ (rfl))

/-- The comparison `TopCat.toSSetUliftIso` is natural in the space. -/
@[reassoc]
lemma toSSet_map_uliftFunctor_map_comp_toSSetUliftIso_hom {X Y : TopCat.{v}} (f : X ⟶ Y) :
    toSSet.map (uliftFunctor.{u}.map f) ≫ (toSSetUliftIso Y).hom =
      (toSSetUliftIso X).hom ≫ SSet.uliftFunctor.map (toSSet.map f) :=
  (rfl)

end TopCat

namespace TopPair

/-- The universe lift of a topological pair: both spaces are lifted by `TopCat.uliftFunctor`. -/
-- Reducible and exposed, so that the sides of a lifted pair are, also for `rw` and `simp`, the
-- lifted sides, as the comparisons of chains and of singular simplicial sets need.
@[expose, reducible]
def uliftFunctor : TopPair.{v} ⥤ TopPair.{max v u} where
  obj P := TopPair.of (TopCat.uliftFunctor.{u}.map P.map)
    (P.fst.uliftFunctorObjHomeo.isEmbedding.comp
      (P.isEmbedding_map.comp P.snd.uliftFunctorObjHomeo.symm.isEmbedding))
  map f := TopPair.ofHom (TopCat.uliftFunctor.map (Hom.fst f)) (TopCat.uliftFunctor.map (Hom.snd f))
    ((Functor.map_comp ..).symm.trans ((congrArg TopCat.uliftFunctor.{u}.map (Arrow.w f.hom)).trans
      (Functor.map_comp ..)))

/-- The singular pair of the universe lift of a topological pair `P` is the universe lift of the
singular pair of `P`. -/
def toSSetPairUliftIso (P : TopPair.{v}) :
    toSSetPair.obj (uliftFunctor.{v, u}.obj P) ≅
      SSetPair.uliftFunctor.{v, u}.obj (toSSetPair.obj P) :=
  MorphismProperty.Comma.isoMk (TopCat.toSSetUliftIso P.snd) (TopCat.toSSetUliftIso P.fst)
    (TopCat.toSSet_map_uliftFunctor_map_comp_toSSetUliftIso_hom P.map).symm

/-- The comparison `TopPair.toSSetPairUliftIso` is natural in the pair. -/
@[reassoc]
lemma toSSetPair_map_uliftFunctor_map_comp_toSSetPairUliftIso_hom {P Q : TopPair.{v}}
    (f : P ⟶ Q) :
    toSSetPair.map (uliftFunctor.{v, u}.map f) ≫ (toSSetPairUliftIso Q).hom =
      (toSSetPairUliftIso P).hom ≫ SSetPair.uliftFunctor.map (toSSetPair.map f) :=
  (rfl)

variable {k : Type w} [Ring k]

/-- **Relative singular homology across universes.** The universe lift of the relative singular
homology of a pair `P : TopPair.{v}` with coefficients in `M : ModuleCat.{v} k` is the relative
singular homology of the universe lift of `P` with coefficients in the universe lift of `M`. -/
def uliftSingularHomologyIso (P : TopPair.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj (P.singularHomology M n) ≅
      (uliftFunctor.{v, u}.obj P).singularHomology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (toSSetPair.obj P).uliftHomologyIso M n ≪≫
    (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (((SSetPair.chainComplexFunctor _).obj _).mapIso (toSSetPairUliftIso P).symm)

/-- The comparison `TopPair.uliftSingularHomologyIso` is natural in maps of pairs. -/
@[reassoc]
lemma map_singularHomologyMap_comp_uliftSingularHomologyIso_hom {P Q : TopPair.{v}} (f : P ⟶ Q)
    (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).map (TopPair.singularHomologyMap f M n) ≫
        (Q.uliftSingularHomologyIso M n).hom =
      (P.uliftSingularHomologyIso M n).hom ≫
        TopPair.singularHomologyMap (uliftFunctor.{v, u}.map f) _ n := by
  simp only [uliftSingularHomologyIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    HomologicalComplex.homologyFunctor_map, Category.assoc, TopPair.singularHomologyMap]
  rw [SSetPair.map_homologyMap_comp_uliftHomologyIso_hom_assoc, SSetPair.homologyMap,
    SSetPair.homologyMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, ← Functor.map_comp]
  congr 3

end TopPair

namespace TopCat

variable {k : Type w} [Ring k]

/-- **Singular homology across universes.** The universe lift of the singular homology of a space
`X : TopCat.{v}` with coefficients in `M : ModuleCat.{v} k` is the singular homology of the
universe lift of `X` with coefficients in the universe lift of `M`. -/
def uliftSingularHomologyIso (X : TopCat.{v}) (M : ModuleCat.{v} k) (n : ℕ) :
    (ModuleCat.uliftFunctor.{u} k).obj ((toSSet.obj X).homology M n) ≅
      (toSSet.obj (uliftFunctor.{u}.obj X)).homology ((ModuleCat.uliftFunctor.{u} k).obj M) n :=
  (toSSet.obj X).uliftHomologyIso M n ≪≫
    (SSet.homologyFunctor ((ModuleCat.uliftFunctor.{u} k).obj M) n).mapIso
      (toSSetUliftIso X).symm

end TopCat

namespace TopPair

variable {k : Type w} [Ring k]

/-- The comparison `TopPair.uliftSingularHomologyIso` commutes with the connecting morphisms of
the long exact sequences of the pairs, the singular homology of the subspaces being compared by
`TopCat.uliftSingularHomologyIso`. -/
@[reassoc]
lemma map_singularHomologyδ_comp_uliftSingularHomologyIso_hom (P : TopPair.{v})
    (M : ModuleCat.{v} k) (n m : ℕ) (h : m + 1 = n) :
    (ModuleCat.uliftFunctor.{u} k).map (P.singularHomologyδ M n m h) ≫
        (TopCat.uliftSingularHomologyIso.{w, v, u} P.snd M m).hom =
      (P.uliftSingularHomologyIso M n).hom ≫
        (uliftFunctor.{v, u}.obj P).singularHomologyδ _ n m h := by
  have h₁ := SSetPair.map_homologyδ_comp_uliftHomologyIso_hom (toSSetPair.obj P) M n m h
  have h₂ := SSetPair.homologyδ_naturality (toSSetPairUliftIso.{v, u} P).inv
    ((ModuleCat.uliftFunctor.{u} k).obj M) n m h
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (((toSSetPair.obj P).uliftHomologyIso M n).hom ≫ ·)
      h₂).trans (Category.assoc _ _ _).symm)))

end TopPair

end
