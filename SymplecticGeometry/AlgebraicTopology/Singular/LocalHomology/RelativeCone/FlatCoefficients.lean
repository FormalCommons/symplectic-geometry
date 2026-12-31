/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.FlatCoefficients
public import TauCeti.Algebra.Homology.Embedding.MapExtend

/-!
# Relative cones with coefficients in a flat module

TODO
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex TauCeti MonoidalCategory

universe w v v' u u'

namespace TauCeti

section MapCoefficients

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  {B : Type u'} [Category.{v'} B] [HasCoproducts.{w} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [PreservesFiniteColimits F] (R : A)
  {X : TopCat.{w}} {M : Type w} [TopologicalSpace M] (Z : Compacts X →o Set M) (p : ℤ)

/-- The K-presheaf of relative chains `K ↦ C_(p - •)(M, M ∖ Z K; R)`, mapped termwise by a right
exact coproduct-preserving functor `F`, is the same K-presheaf with coefficients `F R`. At `K` it
is Tau Ceti's `HomologicalComplex.mapExtendIso`, followed by the extension of the identification
`SSetPair.mapChainComplexIso` for the pair `(M, M ∖ Z K)`. -/
def localChainKPresheafMapCoefficientsIso :
    localChainKPresheaf R Z p ⋙ F.mapHomologicalComplex _ ≅ localChainKPresheaf (F.obj R) Z p :=
  NatIso.ofComponents
    (fun K ↦ mapExtendIso F _ _ ≪≫
      ((ComplexShape.embeddingUpIntLE p).extendFunctor B).mapIso (SSetPair.mapChainComplexIso F R _))
    fun {K L} h ↦ by
      simp only [Functor.comp_map, localChainKPresheaf_map, localChainRestriction_def]
      exact (mapExtendIso_hom_naturality_assoc F _ _ _).trans
        (congrArg ((mapExtendIso F _ _).hom ≫ ·) ((extendMap_comp _ _ _).symm.trans
          ((congrArg (extendMap · _)
            (SSetPair.map_chainComplexMap_comp_mapChainComplexIso_hom F R _)).trans
            (extendMap_comp _ _ _)))) |>.trans (Category.assoc _ _ _).symm

lemma localChainKPresheafMapCoefficientsIso_hom_app (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheafMapCoefficientsIso F R Z p).hom.app K =
      (mapExtendIso F _ _).hom ≫ extendMap (SSetPair.mapChainComplexIso F R _).hom _ :=
  (rfl)

variable {N : Type w} [TopologicalSpace N] (j : C(M, N)) {Z' : Compacts X →o Set N}
  (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K)

/-- The identification `localChainKPresheafMapCoefficientsIso` commutes with the morphisms of
K-presheaves of relative chains induced by a continuous map. -/
@[reassoc]
lemma whiskerRight_localChainKPresheafMap_comp_localChainKPresheafMapCoefficientsIso_hom :
    Functor.whiskerRight (localChainKPresheafMap R j hZ p) (F.mapHomologicalComplex _) ≫
        (localChainKPresheafMapCoefficientsIso F R Z' p).hom =
      (localChainKPresheafMapCoefficientsIso F R Z p).hom ≫
        localChainKPresheafMap (F.obj R) j hZ p := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    localChainKPresheafMapCoefficientsIso_hom_app, localChainKPresheafMapCoefficientsIso_hom_app,
    localChainKPresheafMap_app, localChainKPresheafMap_app, localChainMap_def, localChainMap_def]
  exact (mapExtendIso_hom_naturality_assoc F _ _ _).trans
    (congrArg ((mapExtendIso F _ _).hom ≫ ·) ((extendMap_comp _ _ _).symm.trans
      ((congrArg (extendMap · _)
        (SSetPair.map_chainComplexMap_comp_mapChainComplexIso_hom F R _)).trans
        (extendMap_comp _ _ _)))) |>.trans (Category.assoc _ _ _).symm

end MapCoefficients

section CoefficientIso

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A} (e : R ≅ R')
  {X : TopCat.{w}} {M : Type w} [TopologicalSpace M] (Z : Compacts X →o Set M) (p : ℤ)

/-- The isomorphism of K-presheaves of relative chains `K ↦ C_(p - •)(M, M ∖ Z K)` induced by an
isomorphism of coefficients `e : R ≅ R'`. -/
def localChainKPresheafCoefficientIso :
    localChainKPresheaf R Z p ≅ localChainKPresheaf R' Z p :=
  NatIso.ofComponents
    (fun K ↦ ((ComplexShape.embeddingUpIntLE p).extendFunctor A).mapIso
      (((SSetPair.chainComplexFunctor A).mapIso e).app _))
    fun {K L} h ↦ by
      simp only [localChainKPresheaf_map, localChainRestriction_def]
      exact (extendMap_comp _ _ _).symm.trans ((congrArg (extendMap · _)
        (((SSetPair.chainComplexFunctor A).map e.hom).naturality _)).trans (extendMap_comp _ _ _))

lemma localChainKPresheafCoefficientIso_hom_app (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheafCoefficientIso e Z p).hom.app K =
      extendMap (((SSetPair.chainComplexFunctor A).map e.hom).app _) _ :=
  (rfl)

variable {N : Type w} [TopologicalSpace N] (j : C(M, N)) {Z' : Compacts X →o Set N}
  (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K)

/-- The isomorphism `localChainKPresheafCoefficientIso` commutes with the morphisms of
K-presheaves of relative chains induced by a continuous map. -/
@[reassoc]
lemma localChainKPresheafMap_comp_localChainKPresheafCoefficientIso_hom :
    localChainKPresheafMap R j hZ p ≫ (localChainKPresheafCoefficientIso e Z' p).hom =
      (localChainKPresheafCoefficientIso e Z p).hom ≫ localChainKPresheafMap R' j hZ p := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, localChainKPresheafCoefficientIso_hom_app,
    localChainKPresheafCoefficientIso_hom_app, localChainKPresheafMap_app,
    localChainKPresheafMap_app, localChainMap_def, localChainMap_def]
  exact (extendMap_comp _ _ _).symm.trans ((congrArg (extendMap · _)
    (((SSetPair.chainComplexFunctor A).map e.hom).naturality _)).trans (extendMap_comp _ _ _))

end CoefficientIso

end TauCeti

namespace SymplecticGeometry

variable {M : Type w} [TopologicalSpace M] (N : Set M) {Y : TopCat.{w}}
  (Z : Compacts Y →o Set M) (p : ℤ)

section MapCoefficients

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  {B : Type u'} [Category.{v'} B] [HasCoproducts.{w} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [PreservesFiniteColimits F] (R : A)

/-- The relative cone K-presheaf with coefficients `R`, mapped termwise by a right exact
coproduct-preserving functor `F`, is the relative cone K-presheaf with coefficients `F R`: Tau
Ceti's `NatTrans.mappingConeFunctorCompMapHomologicalComplexIso`, followed by the map of mapping
cones that `TauCeti.localChainKPresheafMapCoefficientsIso` induces on both terms. -/
def relativeConeKPresheafOfMapCoefficientsIso :
    relativeConeKPresheafOf R N Z p ⋙ F.mapHomologicalComplex _ ≅
      relativeConeKPresheafOf (F.obj R) N Z p :=
  (relativeConeInclusion R N Z p).mappingConeFunctorCompMapHomologicalComplexIso F ≪≫
    NatTrans.mappingConeFunctorMapIso (localChainKPresheafMapCoefficientsIso F R _ p)
      (localChainKPresheafMapCoefficientsIso F R Z p)
      (by
        rw [relativeConeInclusion_def, relativeConeInclusion_def]
        exact whiskerRight_localChainKPresheafMap_comp_localChainKPresheafMapCoefficientsIso_hom
          F R _ p _ _)

end MapCoefficients

section CoefficientIso

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A} (e : R ≅ R')

/-- The isomorphism of relative cone K-presheaves induced by an isomorphism of coefficients
`e : R ≅ R'`: the map of mapping cones that `TauCeti.localChainKPresheafCoefficientIso` induces on
both terms. -/
def relativeConeKPresheafOfCoefficientIso :
    relativeConeKPresheafOf R N Z p ≅ relativeConeKPresheafOf R' N Z p :=
  NatTrans.mappingConeFunctorMapIso (localChainKPresheafCoefficientIso e _ p)
    (localChainKPresheafCoefficientIso e Z p)
    (by
      rw [relativeConeInclusion_def, relativeConeInclusion_def]
      exact localChainKPresheafMap_comp_localChainKPresheafCoefficientIso_hom e _ p _ _)

end CoefficientIso

section Flat

variable {k : Type w} [CommRing k] (V : ModuleCat.{w} k) [Module.Flat k V]

/-- **`H⁰` of relative cones with coefficients in a flat module.** For a flat `k`-module `V`, the
K-presheaf `K ↦ H⁰` of the relative cone along `Z` with coefficients `k`, tensored on the right
with `V`, is `K ↦ H⁰` of the relative cone with coefficients `V`. Tensoring with `V` is exact, so
it commutes with cohomology, and it commutes with mapping cones and with relative chains
(`SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso`); the left unitor `k ⊗ V ≅ V` on
coefficients then gives `V`. -/
def relativeConeHomologyZeroTensorIso :
    (relativeConeKPresheafOf (ModuleCat.of k k) N Z p ⋙
        homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) ⋙ tensorRight V ≅
      relativeConeKPresheafOf V N Z p ⋙ homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0 :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((tensorRight V).mapHomologicalComplexCompHomologyFunctorIso _ 0).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (relativeConeKPresheafOfMapCoefficientsIso N Z p (tensorRight V) (𝟙_ (ModuleCat.{w} k)) ≪≫
        relativeConeKPresheafOfCoefficientIso N Z p (λ_ V)) _

end Flat

end SymplecticGeometry

end
