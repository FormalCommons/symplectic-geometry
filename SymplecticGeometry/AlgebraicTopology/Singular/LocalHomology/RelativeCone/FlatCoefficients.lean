/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.FlatCoefficients
public import SymplecticGeometry.Algebra.Homology.Embedding.MapExtendHomology

/-!
# Relative cones with coefficients in a flat module

Let `k` be a commutative ring and `V` a flat `k`-module. This file identifies the K-presheaf
`K ↦ H⁰` of the relative cone `SymplecticGeometry.relativeConeKPresheafOf (ModuleCat.of k k) N Z p`,
tensored on the right with `V`, with `K ↦ H⁰` of the relative cone with coefficients `V`
(`SymplecticGeometry.relativeConeHomologyZeroTensorIso`). It is the form for relative cones of
`TauCeti.localHomologyTensorIso`, in
`SymplecticGeometry/AlgebraicTopology/Singular/FlatCoefficients.lean`,
and it agrees with it on the relative term: after the maps that the inclusion `inr` of the second
term `C_(p - •)(M, M ∖ Z K)` into the cone induces on `H⁰`, the identification is
`TauCeti.localHomologyTensorIso` for `Hₘ(M, M ∖ Z K)`, `p = m`, read through
`TauCeti.localChainKPresheafHomologyIsoOf`
(`SymplecticGeometry.whiskerRight_mappingConeInr_comp_relativeConeHomologyZeroTensorIso_hom`).

The identification is built on chains, for any right exact coproduct-preserving functor `F` of
coefficients:

* `TauCeti.localChainKPresheafMapCoefficientsIso`: the K-presheaf of relative chains
  `K ↦ C_(p - •)(M, M ∖ Z K; R)`, mapped termwise by `F`, is the one with coefficients `F R`. At
  each `K` it is Tau Ceti's `HomologicalComplex.mapExtendIso`, which commutes `F` with the
  extension from `ℕ` to `ℤ`, followed by the identification `SSetPair.mapChainComplexIso` of
  relative chains;
* `TauCeti.localChainKPresheafCoefficientIso`: the isomorphism of these K-presheaves induced by an
  isomorphism of coefficients;
* `SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso` and
  `SymplecticGeometry.relativeConeKPresheafOfCoefficientIso`: the same for relative cones, through
  Tau Ceti's `NatTrans.mappingConeFunctorCompMapHomologicalComplexIso` and the maps of mapping cone
  functors `NatTrans.mappingConeFunctorMapIso`. Both commute with the inclusions `inr` of the
  relative chains of `M` into the cones.

For `F = - ⊗ V`, which is exact since `V` is flat (Tau Ceti's
`TauCeti.ModuleCat.preservesHomology_tensorRight`), the functor commutes with cohomology
(`Functor.mapHomologicalComplexCompHomologyFunctorIso`), and the left unitor `k ⊗ V ≅ V` changes
the coefficients to `V`, as in `TopPair.singularHomologyTensorIso`. The comparison with local
homology uses `HomologicalComplex.mapHomologicalComplexCompHomologyFunctorIso_inv_app_extend`, in
`SymplecticGeometry/Algebra/Homology/Embedding/MapExtendHomology.lean`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.A.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cones.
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

/-- The extension to `ℤ` of `SSetPair.mapChainComplexIso`, after Tau Ceti's
`HomologicalComplex.mapExtendIso`, is natural in the pair. -/
private lemma map_extendMap_chainComplexMap_comp_mapExtendIso_hom {P Q : SSetPair.{w}}
    (f : P ⟶ Q) :
    (F.mapHomologicalComplex _).map
        (extendMap (SSetPair.chainComplexMap f R) (ComplexShape.embeddingUpIntLE p)) ≫
        (mapExtendIso F _ _).hom ≫ extendMap (SSetPair.mapChainComplexIso F R Q).hom _ =
      ((mapExtendIso F _ _).hom ≫ extendMap (SSetPair.mapChainComplexIso F R P).hom _) ≫
        extendMap (SSetPair.chainComplexMap f (F.obj R)) _ :=
  (mapExtendIso_hom_naturality_assoc F _ _ _).trans
    (congrArg ((mapExtendIso F _ _).hom ≫ ·) ((extendMap_comp _ _ _).symm.trans
      ((congrArg (extendMap · _)
        (SSetPair.map_chainComplexMap_comp_mapChainComplexIso_hom F R f)).trans
        (extendMap_comp _ _ _)))) |>.trans (Category.assoc _ _ _).symm

/-- The K-presheaf of relative chains `K ↦ C_(p - •)(M, M ∖ Z K; R)`, mapped termwise by a right
exact coproduct-preserving functor `F`, is the same K-presheaf with coefficients `F R`. At `K` it
is Tau Ceti's `HomologicalComplex.mapExtendIso`, followed by the extension of the identification
`SSetPair.mapChainComplexIso` for the pair `(M, M ∖ Z K)`. -/
def localChainKPresheafMapCoefficientsIso :
    localChainKPresheaf R Z p ⋙ F.mapHomologicalComplex _ ≅ localChainKPresheaf (F.obj R) Z p :=
  NatIso.ofComponents
    (fun K ↦ mapExtendIso F _ _ ≪≫
      ((ComplexShape.embeddingUpIntLE p).extendFunctor B).mapIso
        (SSetPair.mapChainComplexIso F R _))
    fun {K L} h ↦ by
      simp only [Functor.comp_map, localChainKPresheaf_map, localChainRestriction_def]
      exact map_extendMap_chainComplexMap_comp_mapExtendIso_hom F R p _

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
  exact map_extendMap_chainComplexMap_comp_mapExtendIso_hom F R p _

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

/-- The identification `TauCeti.localChainKPresheafMapCoefficientsIso` commutes with the
inclusion of `N` in `M`, the morphism `SymplecticGeometry.relativeConeInclusion` of the relative
cone. -/
@[reassoc]
lemma whiskerRight_relativeConeInclusion_comp_localChainKPresheafMapCoefficientsIso_hom :
    Functor.whiskerRight (relativeConeInclusion R N Z p) (F.mapHomologicalComplex _) ≫
        (localChainKPresheafMapCoefficientsIso F R Z p).hom =
      (localChainKPresheafMapCoefficientsIso F R _ p).hom ≫
        relativeConeInclusion (F.obj R) N Z p := by
  rw [relativeConeInclusion_def, relativeConeInclusion_def]
  exact whiskerRight_localChainKPresheafMap_comp_localChainKPresheafMapCoefficientsIso_hom
    F R _ p _ _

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
      (whiskerRight_relativeConeInclusion_comp_localChainKPresheafMapCoefficientsIso_hom N Z p F R)

/-- The identification `SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso` restricts,
along the inclusions `inr` of the second terms into the relative cones, to the identification
`TauCeti.localChainKPresheafMapCoefficientsIso` of the relative chains along `Z`. -/
@[reassoc]
lemma whiskerRight_mappingConeInr_comp_relativeConeKPresheafOfMapCoefficientsIso_hom :
    Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R N Z p))
        (F.mapHomologicalComplex _) ≫ (relativeConeKPresheafOfMapCoefficientsIso N Z p F R).hom =
      (localChainKPresheafMapCoefficientsIso F R Z p).hom ≫
        NatTrans.mappingConeInr (relativeConeInclusion (F.obj R) N Z p) := by
  -- after the comparison of mapping cones, `F(inr)` is the inclusion `inr` of the image
  have h : Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion R N Z p))
      (F.mapHomologicalComplex _) ≫
        ((relativeConeInclusion R N Z p).mappingConeFunctorCompMapHomologicalComplexIso F).hom =
      NatTrans.mappingConeInr (Functor.whiskerRight (relativeConeInclusion R N Z p)
        (F.mapHomologicalComplex _)) := by
    ext K : 2
    rw [NatTrans.comp_app, Functor.whiskerRight_app,
      NatTrans.mappingConeFunctorCompMapHomologicalComplexIso_hom_app]
    exact CochainComplex.mappingCone.map_inr _ F
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    (NatTrans.mappingConeInr_comp_mappingConeFunctorMap _ _
      (whiskerRight_relativeConeInclusion_comp_localChainKPresheafMapCoefficientsIso_hom
        N Z p F R)))

end MapCoefficients

section CoefficientIso

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A} (e : R ≅ R')

/-- The isomorphism `TauCeti.localChainKPresheafCoefficientIso` commutes with the inclusion of
`N` in `M`, the morphism `SymplecticGeometry.relativeConeInclusion` of the relative cone. -/
@[reassoc]
lemma relativeConeInclusion_comp_localChainKPresheafCoefficientIso_hom :
    relativeConeInclusion R N Z p ≫ (localChainKPresheafCoefficientIso e Z p).hom =
      (localChainKPresheafCoefficientIso e _ p).hom ≫ relativeConeInclusion R' N Z p := by
  rw [relativeConeInclusion_def, relativeConeInclusion_def]
  exact localChainKPresheafMap_comp_localChainKPresheafCoefficientIso_hom e _ p _ _

/-- The isomorphism of relative cone K-presheaves induced by an isomorphism of coefficients
`e : R ≅ R'`: the map of mapping cones that `TauCeti.localChainKPresheafCoefficientIso` induces on
both terms. -/
def relativeConeKPresheafOfCoefficientIso :
    relativeConeKPresheafOf R N Z p ≅ relativeConeKPresheafOf R' N Z p :=
  NatTrans.mappingConeFunctorMapIso (localChainKPresheafCoefficientIso e _ p)
    (localChainKPresheafCoefficientIso e Z p)
    (relativeConeInclusion_comp_localChainKPresheafCoefficientIso_hom N Z p e)

/-- The isomorphism `SymplecticGeometry.relativeConeKPresheafOfCoefficientIso` restricts, along
the inclusions `inr` of the second terms into the relative cones, to the isomorphism
`TauCeti.localChainKPresheafCoefficientIso` of the relative chains along `Z`. -/
@[reassoc]
lemma mappingConeInr_comp_relativeConeKPresheafOfCoefficientIso_hom :
    NatTrans.mappingConeInr (relativeConeInclusion R N Z p) ≫
        (relativeConeKPresheafOfCoefficientIso N Z p e).hom =
      (localChainKPresheafCoefficientIso e Z p).hom ≫
        NatTrans.mappingConeInr (relativeConeInclusion R' N Z p) :=
  NatTrans.mappingConeInr_comp_mappingConeFunctorMap _ _
    (relativeConeInclusion_comp_localChainKPresheafCoefficientIso_hom N Z p e)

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
      (relativeConeKPresheafOfMapCoefficientsIso N Z p (tensorRight V) (ModuleCat.of k k) ≪≫
        relativeConeKPresheafOfCoefficientIso N Z p (λ_ V)) _

lemma relativeConeHomologyZeroTensorIso_hom_app (K : (Compacts Y)ᵒᵖ) :
    (relativeConeHomologyZeroTensorIso N Z p V).hom.app K =
      ((tensorRight V).mapHomologicalComplexCompHomologyFunctorIso _ 0).inv.app _ ≫
        homologyMap ((relativeConeKPresheafOfMapCoefficientsIso N Z p (tensorRight V)
          (ModuleCat.of k k)).hom.app K ≫
            (relativeConeKPresheafOfCoefficientIso N Z p (λ_ V)).hom.app K) 0 := by
  simp [relativeConeHomologyZeroTensorIso, homologyMap_comp]

/-- The step of
`SymplecticGeometry.whiskerRight_mappingConeInr_comp_relativeConeHomologyZeroTensorIso_hom` on the
relative chains of a pair, in the degree `0 = p - m`. -/
private lemma homologyMap_extend_singularHomologyTensorIso (P : TopPair.{w}) (m : ℕ)
    (hm : p - m = 0) :
    ((tensorRight V).mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) 0).inv.app
        ((P.singularChainComplex (𝟙_ (ModuleCat.{w} k))).extend
          (ComplexShape.embeddingUpIntLE p)) ≫
      homologyMap ((mapExtendIso (tensorRight V) (P.singularChainComplex (𝟙_ (ModuleCat.{w} k)))
          (ComplexShape.embeddingUpIntLE p)).hom ≫
          extendMap (SSetPair.mapChainComplexIso (tensorRight V) _ (TopPair.toSSetPair.obj P)).hom
            (ComplexShape.embeddingUpIntLE p)) 0 ≫
        homologyMap (extendMap (((SSetPair.chainComplexFunctor (ModuleCat.{w} k)).map
          (λ_ V).hom).app (TopPair.toSSetPair.obj P)) (ComplexShape.embeddingUpIntLE p)) 0 =
    (tensorRight V).map ((P.singularChainComplex (𝟙_ (ModuleCat.{w} k))).extendHomologyIso
        (ComplexShape.embeddingUpIntLE p) hm).hom ≫
      (P.singularHomologyTensorIso V m).hom ≫
        ((P.singularChainComplex V).extendHomologyIso (ComplexShape.embeddingUpIntLE p)
          hm).inv := by
  rw [TopPair.singularHomologyTensorIso_hom, TopPair.singularHomologyMapCoefficientsIso_def,
    SSetPair.homologyMapCoefficientsIso_hom, TopPair.singularHomologyCoefficientMap_def]
  simp only [Category.assoc]
  rw [← mapHomologicalComplexCompHomologyFunctorIso_inv_app_extend_assoc, homologyMap_comp,
    Category.assoc]
  congr 2
  rw [← extendHomologyIso_hom_naturality_assoc, ← extendHomologyIso_hom_naturality_assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **The square with the relative term.** For `m : ℕ` with `p - m = 0`, the identification
`SymplecticGeometry.relativeConeHomologyZeroTensorIso` restricts, along the maps that the
inclusion `inr` of the second term into the relative cone induces on `H⁰`, to the identification
`TauCeti.localHomologyTensorIso` of local homology `Hₘ(M, M ∖ Z K)` with flat coefficients, read
through `TauCeti.localChainKPresheafHomologyIsoOf`. -/
theorem whiskerRight_mappingConeInr_comp_relativeConeHomologyZeroTensorIso_hom (m : ℕ)
    (hm : p - m = 0) :
    Functor.whiskerRight (Functor.whiskerRight (NatTrans.mappingConeInr
        (relativeConeInclusion (ModuleCat.of k k) N Z p))
        (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)) (tensorRight V) ≫
        (relativeConeHomologyZeroTensorIso N Z p V).hom =
      Functor.whiskerRight (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z p m hm).hom
          (tensorRight V) ≫
        Functor.whiskerLeft Z.monotone.functor.op (localHomologyTensorNatIso V M m).hom ≫
        (localChainKPresheafHomologyIsoOf V Z p m hm).inv ≫
        Functor.whiskerRight (NatTrans.mappingConeInr (relativeConeInclusion V N Z p))
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) := by
  have key : Functor.whiskerRight (NatTrans.mappingConeInr
      (relativeConeInclusion (ModuleCat.of k k) N Z p)) ((tensorRight V).mapHomologicalComplex _) ≫
        (relativeConeKPresheafOfMapCoefficientsIso N Z p (tensorRight V) (ModuleCat.of k k)).hom ≫
          (relativeConeKPresheafOfCoefficientIso N Z p (λ_ V)).hom =
      (localChainKPresheafMapCoefficientsIso (tensorRight V) (ModuleCat.of k k) Z p).hom ≫
        (localChainKPresheafCoefficientIso (λ_ V) Z p).hom ≫
          NatTrans.mappingConeInr (relativeConeInclusion V N Z p) :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (whiskerRight_mappingConeInr_comp_relativeConeKPresheafOfMapCoefficientsIso_hom
        N Z p _ _)).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (mappingConeInr_comp_relativeConeKPresheafOfCoefficientIso_hom N Z p _))))
  ext K : 2
  -- The objects of the composites are stated through `ModuleCat.of k k` on one side and
  -- `𝟙_ (ModuleCat k)` on the other, which agree only after unfolding, so `rw` and `simp` do
  -- not see the composites; `erw` does.
  erw [NatTrans.comp_app]
  rw [Functor.whiskerRight_app, Functor.whiskerRight_app, relativeConeHomologyZeroTensorIso_hom_app]
  erw [((tensorRight V).mapHomologicalComplexCompHomologyFunctorIso _ 0).inv.naturality_assoc]
  have keyK : ((tensorRight V).mapHomologicalComplex _).map
      ((NatTrans.mappingConeInr (relativeConeInclusion (ModuleCat.of k k) N Z p)).app K) ≫
        (relativeConeKPresheafOfMapCoefficientsIso N Z p (tensorRight V)
          (ModuleCat.of k k)).hom.app K ≫
          (relativeConeKPresheafOfCoefficientIso N Z p (λ_ V)).hom.app K =
      (localChainKPresheafMapCoefficientsIso (tensorRight V) (ModuleCat.of k k) Z p).hom.app K ≫
        (localChainKPresheafCoefficientIso (λ_ V) Z p).hom.app K ≫
          (NatTrans.mappingConeInr (relativeConeInclusion V N Z p)).app K :=
    congr_app key K
  refine (congrArg (_ ≫ ·) ((homologyMap_comp _ _ _).symm.trans
    (congrArg (homologyMap · 0) keyK))).trans ?_
  refine (congrArg (_ ≫ ·) ((congrArg (homologyMap · 0) (Category.assoc _ _ _).symm).trans
    (homologyMap_comp _ _ _))).trans ((Category.assoc _ _ _).symm.trans ?_)
  refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
  refine congrArg (· ≫ homologyMap
    ((NatTrans.mappingConeInr (relativeConeInclusion V N Z p)).app K) 0) ?_
  rw [homologyMap_comp, localChainKPresheafMapCoefficientsIso_hom_app,
    localChainKPresheafCoefficientIso_hom_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    localHomologyTensorNatIso_hom_app, localChainKPresheafHomologyIsoOf_hom_app,
    localChainKPresheafHomologyIsoOf_inv_app, localHomologyTensorIso_def]
  exact homologyMap_extend_singularHomologyTensorIso p V _ m hm
end Flat

end SymplecticGeometry

end
