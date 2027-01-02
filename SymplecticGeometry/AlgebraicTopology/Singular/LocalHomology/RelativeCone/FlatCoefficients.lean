/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalChain.MapCoefficients
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary.Basic
import SymplecticGeometry.Algebra.Homology.HomotopyCategory.MappingCone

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
coefficients, from the identification `TauCeti.localChainKPresheafMapCoefficientsIso` of
K-presheaves of relative chains, in
`SymplecticGeometry/AlgebraicTopology/Singular/LocalHomology/LocalChain/MapCoefficients.lean`:
`SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso` is the same for relative cones,
through Tau Ceti's `NatTrans.mappingConeFunctorCompMapHomologicalComplexIso` and the maps of
mapping cone functors `NatTrans.mappingConeFunctorMapIso`; at each `K`, it is the comparison
`CochainComplex.mappingCone.mapHomologicalComplexIso` followed by a map of mapping cones
(`relativeConeKPresheafOfMapCoefficientsIso_hom_app`). A morphism of coefficients induces a
morphism of relative cones in the same way
(`SymplecticGeometry.relativeConeKPresheafOfCoefficientMap`, from
`TauCeti.localChainKPresheafCoefficientMap`), and the isomorphism of an isomorphism of coefficients
(`SymplecticGeometry.relativeConeKPresheafOfCoefficientIso`) is made of the morphisms of its
forward and inverse maps. All of these commute with the inclusions `inr` of the relative chains
of `M` into the cones. The identification for `F` is natural in `F`
(`whiskerLeft_mapHomologicalComplex_comp_relativeConeKPresheafOfMapCoefficientsIso_hom`).

For `F = - ⊗ V`, which is exact since `V` is flat (Tau Ceti's
`TauCeti.ModuleCat.preservesHomology_tensorRight`), the functor commutes with cohomology
(`Functor.mapHomologicalComplexCompHomologyFunctorIso`), and the left unitor `k ⊗ V ≅ V` changes
the coefficients to `V`, as in `TopPair.singularHomologyTensorIso`. The identification is natural
in the flat module `V`
(`SymplecticGeometry.relativeConeHomologyZeroTensorIso_hom_naturality_right`), as
`TauCeti.localHomologyTensorIso` is (`TauCeti.localHomologyTensorIso_hom_naturality_right`). The
comparison with local homology is the square on local chains
`TauCeti.whiskerRight_localChainKPresheafHomologyIsoOf_hom_comp_localHomologyTensorNatIso_hom`.

The identification also commutes with the connecting morphisms
`SymplecticGeometry.relativeConeHomologyZeroδ` of the cones to the local homology of `N`
(`SymplecticGeometry.whiskerRight_relativeConeHomologyZeroδ_comp_localHomologyTensorNatIso_hom`):
the projection of the cone onto its shifted first term commutes with `- ⊗ V` on cohomology
(`CochainComplex.mappingCone.map_homologyMap_triangle_mor₃_comp_shiftIso_hom_app`), and the
square on the local chains of `N`, in degree `1`, is the one above.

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

lemma relativeConeKPresheafOfMapCoefficientsIso_def :
    relativeConeKPresheafOfMapCoefficientsIso N Z p F R =
      (relativeConeInclusion R N Z p).mappingConeFunctorCompMapHomologicalComplexIso F ≪≫
        NatTrans.mappingConeFunctorMapIso (localChainKPresheafMapCoefficientsIso F R _ p)
          (localChainKPresheafMapCoefficientsIso F R Z p)
          (whiskerRight_relativeConeInclusion_comp_localChainKPresheafMapCoefficientsIso_hom
            N Z p F R) :=
  (rfl)

/-- The component at `K` of `SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso`: the
comparison `CochainComplex.mappingCone.mapHomologicalComplexIso` of `F` of the cone with the
mapping cone of the image, followed by the map of mapping cones that the components at `K` of
`TauCeti.localChainKPresheafMapCoefficientsIso` induce. -/
lemma relativeConeKPresheafOfMapCoefficientsIso_hom_app (K : (Compacts Y)ᵒᵖ) :
    (relativeConeKPresheafOfMapCoefficientsIso N Z p F R).hom.app K =
      (CochainComplex.mappingCone.mapHomologicalComplexIso
          ((relativeConeInclusion R N Z p).app K) F).hom ≫
        CochainComplex.mappingCone.map _ _
          ((localChainKPresheafMapCoefficientsIso F R _ p).hom.app K)
          ((localChainKPresheafMapCoefficientsIso F R Z p).hom.app K)
          (by
            simpa using congr_app
              (whiskerRight_relativeConeInclusion_comp_localChainKPresheafMapCoefficientsIso_hom
                N Z p F R) K) := by
  rw [relativeConeKPresheafOfMapCoefficientsIso_def, Iso.trans_hom, NatTrans.comp_app,
    NatTrans.mappingConeFunctorCompMapHomologicalComplexIso_hom_app,
    NatTrans.mappingConeFunctorMapIso_hom, NatTrans.mappingConeFunctorMap_app]
  -- the two sides differ only by `Functor.whiskerRight_app` in the first argument of
  -- `mappingCone.map`, which the other arguments depend on, so it cannot be rewritten there
  rfl

/-- The identification `SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso` restricts,
along the inclusions `inr` of the second terms into the relative cones, to the identification
`TauCeti.localChainKPresheafMapCoefficientsIso` of the relative chains along `Z`. -/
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
  rw [relativeConeKPresheafOfMapCoefficientsIso_def, Iso.trans_hom,
    NatTrans.mappingConeFunctorMapIso_hom]
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
    (NatTrans.mappingConeInr_comp_mappingConeFunctorMap _ _ _))

end MapCoefficients

section CoefficientMap

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' R'' : A}
  (f : R ⟶ R')

/-- The morphism `TauCeti.localChainKPresheafCoefficientMap` induced by a morphism of coefficients
commutes with the inclusion of `N` in `M`, the morphism
`SymplecticGeometry.relativeConeInclusion` of the relative cone. -/
@[reassoc]
lemma relativeConeInclusion_comp_localChainKPresheafCoefficientMap :
    relativeConeInclusion R N Z p ≫ localChainKPresheafCoefficientMap f Z p =
      localChainKPresheafCoefficientMap f _ p ≫ relativeConeInclusion R' N Z p := by
  rw [relativeConeInclusion_def, relativeConeInclusion_def]
  exact localChainKPresheafMap_comp_localChainKPresheafCoefficientMap f _ p _ _

/-- The morphism of relative cone K-presheaves induced by a morphism of coefficients
`f : R ⟶ R'`: the map of mapping cones that `TauCeti.localChainKPresheafCoefficientMap` induces
on both terms. -/
def relativeConeKPresheafOfCoefficientMap :
    relativeConeKPresheafOf R N Z p ⟶ relativeConeKPresheafOf R' N Z p :=
  NatTrans.mappingConeFunctorMap (localChainKPresheafCoefficientMap f _ p)
    (localChainKPresheafCoefficientMap f Z p)
    (relativeConeInclusion_comp_localChainKPresheafCoefficientMap N Z p f)

lemma relativeConeKPresheafOfCoefficientMap_def :
    relativeConeKPresheafOfCoefficientMap N Z p f =
      NatTrans.mappingConeFunctorMap (localChainKPresheafCoefficientMap f _ p)
        (localChainKPresheafCoefficientMap f Z p)
        (relativeConeInclusion_comp_localChainKPresheafCoefficientMap N Z p f) :=
  (rfl)

variable (R) in
/-- The morphism of relative cones induced by the identity of the coefficients is the
identity. -/
@[simp]
lemma relativeConeKPresheafOfCoefficientMap_id :
    relativeConeKPresheafOfCoefficientMap N Z p (𝟙 R) = 𝟙 _ := by
  rw [relativeConeKPresheafOfCoefficientMap_def]
  refine Eq.trans ?_
    (NatTrans.mappingConeFunctorMap_id (τ := relativeConeInclusion R N Z p) (by simp))
  congr 1 <;> exact localChainKPresheafCoefficientMap_id R _ p

/-- The morphisms of relative cones induced by morphisms of coefficients `f` and `f'` compose to
the one induced by `f ≫ f'`. -/
@[reassoc (attr := simp)]
lemma relativeConeKPresheafOfCoefficientMap_comp (f' : R' ⟶ R'') :
    relativeConeKPresheafOfCoefficientMap N Z p f ≫ relativeConeKPresheafOfCoefficientMap N Z p f' =
      relativeConeKPresheafOfCoefficientMap N Z p (f ≫ f') := by
  rw [relativeConeKPresheafOfCoefficientMap_def, relativeConeKPresheafOfCoefficientMap_def,
    relativeConeKPresheafOfCoefficientMap_def]
  refine (NatTrans.mappingConeFunctorMap_comp _ _ _ _ _ _).symm.trans ?_
  congr 1 <;> exact localChainKPresheafCoefficientMap_comp f _ p f'

/-- The morphism `SymplecticGeometry.relativeConeKPresheafOfCoefficientMap` restricts, along the
inclusions `inr` of the second terms into the relative cones, to the morphism
`TauCeti.localChainKPresheafCoefficientMap` of the relative chains along `Z`. -/
@[simp, reassoc]
lemma mappingConeInr_comp_relativeConeKPresheafOfCoefficientMap :
    NatTrans.mappingConeInr (relativeConeInclusion R N Z p) ≫
        relativeConeKPresheafOfCoefficientMap N Z p f =
      localChainKPresheafCoefficientMap f Z p ≫
        NatTrans.mappingConeInr (relativeConeInclusion R' N Z p) :=
  NatTrans.mappingConeInr_comp_mappingConeFunctorMap _ _ _

end CoefficientMap

section CoefficientIso

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A} (e : R ≅ R')

/-- The isomorphism of relative cone K-presheaves induced by an isomorphism of coefficients
`e : R ≅ R'`: the morphisms `SymplecticGeometry.relativeConeKPresheafOfCoefficientMap` of `e.hom`
and of `e.inv`. -/
def relativeConeKPresheafOfCoefficientIso :
    relativeConeKPresheafOf R N Z p ≅ relativeConeKPresheafOf R' N Z p where
  hom := relativeConeKPresheafOfCoefficientMap N Z p e.hom
  inv := relativeConeKPresheafOfCoefficientMap N Z p e.inv
  hom_inv_id := by
    rw [relativeConeKPresheafOfCoefficientMap_comp, e.hom_inv_id,
      relativeConeKPresheafOfCoefficientMap_id]
  inv_hom_id := by
    rw [relativeConeKPresheafOfCoefficientMap_comp, e.inv_hom_id,
      relativeConeKPresheafOfCoefficientMap_id]

/-- The isomorphism of relative cones induced by an isomorphism of coefficients `e` is the
morphism induced by `e.hom`. -/
@[simp]
lemma relativeConeKPresheafOfCoefficientIso_hom :
    (relativeConeKPresheafOfCoefficientIso N Z p e).hom =
      relativeConeKPresheafOfCoefficientMap N Z p e.hom :=
  (rfl)

/-- The inverse of the isomorphism of relative cones induced by an isomorphism of coefficients `e`
is the morphism induced by `e.inv`. -/
@[simp]
lemma relativeConeKPresheafOfCoefficientIso_inv :
    (relativeConeKPresheafOfCoefficientIso N Z p e).inv =
      relativeConeKPresheafOfCoefficientMap N Z p e.inv :=
  (rfl)

end CoefficientIso

section MapCoefficientsNatTrans

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  {B : Type u'} [Category.{v'} B] [HasCoproducts.{w} B] [Abelian B] {F G : A ⥤ B}
  [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [PreservesFiniteColimits F]
  [G.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) G] [PreservesFiniteColimits G]
  (R : A)

/-- The identification `SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso` is natural
in the functor: for `τ : F ⟶ G`, applying `τ` termwise to the relative cone corresponds to the
morphism `SymplecticGeometry.relativeConeKPresheafOfCoefficientMap` induced by the coefficient
morphism `τ R : F R ⟶ G R`. -/
@[reassoc]
lemma whiskerLeft_mapHomologicalComplex_comp_relativeConeKPresheafOfMapCoefficientsIso_hom
    (τ : F ⟶ G) :
    Functor.whiskerLeft (relativeConeKPresheafOf R N Z p) (NatTrans.mapHomologicalComplex τ _) ≫
        (relativeConeKPresheafOfMapCoefficientsIso N Z p G R).hom =
      (relativeConeKPresheafOfMapCoefficientsIso N Z p F R).hom ≫
        relativeConeKPresheafOfCoefficientMap N Z p (τ.app R) := by
  rw [relativeConeKPresheafOfMapCoefficientsIso_def, relativeConeKPresheafOfMapCoefficientsIso_def,
    Iso.trans_hom, Iso.trans_hom, NatTrans.mappingConeFunctorMapIso_hom,
    NatTrans.mappingConeFunctorMapIso_hom, relativeConeKPresheafOfCoefficientMap_def]
  -- the composites are joined with `Eq.trans`: their middle objects are the mapping cone functors,
  -- which `relativeConeKPresheafOf` folds, so the rewriting lemmas do not match them
  refine (NatTrans.mappingConeFunctorCompMapHomologicalComplexIso_hom_naturality_assoc _ _).trans
    ((congrArg (_ ≫ ·) ((NatTrans.mappingConeFunctorMap_comp ..).symm.trans
      (Eq.trans ?_ (NatTrans.mappingConeFunctorMap_comp ..)))).trans (Category.assoc _ _ _).symm)
  congr 1
  · exact whiskerLeft_mapHomologicalComplex_comp_localChainKPresheafMapCoefficientsIso_hom ..
  · exact whiskerLeft_mapHomologicalComplex_comp_localChainKPresheafMapCoefficientsIso_hom ..

end MapCoefficientsNatTrans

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

/-- For a morphism `α` of K-presheaves into the relative cone with coefficients `k`, the map that
`α` induces on `H⁰`, tensored with `V`, followed by
`SymplecticGeometry.relativeConeHomologyZeroTensorIso`, is the commutation of `- ⊗ V` with
cohomology followed by the map induced on `H⁰` by `α ⊗ V` and the identifications
`SymplecticGeometry.relativeConeKPresheafOfMapCoefficientsIso` and
`SymplecticGeometry.relativeConeKPresheafOfCoefficientIso`. -/
lemma whiskerRight_whiskerRight_comp_relativeConeHomologyZeroTensorIso_hom
    {G : (Compacts Y)ᵒᵖ ⥤ CochainComplex (ModuleCat.{w} k) ℤ}
    (α : G ⟶ relativeConeKPresheafOf (ModuleCat.of k k) N Z p) :
    Functor.whiskerRight
        (Functor.whiskerRight α (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0))
        (tensorRight V) ≫ (relativeConeHomologyZeroTensorIso N Z p V).hom =
      Functor.whiskerLeft G ((tensorRight V).mapHomologicalComplexCompHomologyFunctorIso _ 0).inv ≫
        Functor.whiskerRight (Functor.whiskerRight α ((tensorRight V).mapHomologicalComplex _) ≫
          (relativeConeKPresheafOfMapCoefficientsIso N Z p (tensorRight V) (ModuleCat.of k k)).hom ≫
          (relativeConeKPresheafOfCoefficientIso N Z p (λ_ V)).hom)
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) := by
  ext K : 2
  rw [NatTrans.comp_app, relativeConeHomologyZeroTensorIso_hom_app, Functor.whiskerRight_app,
    Functor.whiskerRight_app, ← Functor.comp_map, NatTrans.naturality_assoc]
  simp [homologyMap_comp]

variable {V} in
/-- **Naturality of `H⁰` of relative cones in the flat module.** The identification
`SymplecticGeometry.relativeConeHomologyZeroTensorIso` of `H⁰(cone; k) ⊗ V` with `H⁰(cone; V)` is
natural in the flat module `V`: a linear map `u : V ⟶ V'` of flat modules acts on the left by
`H⁰(cone; k) ◁ u` and on the right by the map that
`SymplecticGeometry.relativeConeKPresheafOfCoefficientMap` of `u` induces on `H⁰`. -/
@[reassoc]
theorem relativeConeHomologyZeroTensorIso_hom_naturality_right {V' : ModuleCat.{w} k}
    [Module.Flat k V'] (u : V ⟶ V') :
    Functor.whiskerLeft (relativeConeKPresheafOf (ModuleCat.of k k) N Z p ⋙
        homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0)
        ((curriedTensor (ModuleCat.{w} k)).flip.map u) ≫
        (relativeConeHomologyZeroTensorIso N Z p V').hom =
      (relativeConeHomologyZeroTensorIso N Z p V).hom ≫
        Functor.whiskerRight (relativeConeKPresheafOfCoefficientMap N Z p u)
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) := by
  -- the square on chains: `relativeConeKPresheafOfMapCoefficientsIso` is natural in the functor
  -- `- ⊗ V`, and the left unitor is natural in `V`
  have chains : Functor.whiskerLeft (relativeConeKPresheafOf (ModuleCat.of k k) N Z p)
        (NatTrans.mapHomologicalComplex ((curriedTensor (ModuleCat.{w} k)).flip.map u) _) ≫
        (relativeConeKPresheafOfMapCoefficientsIso N Z p (tensorRight V')
          (ModuleCat.of k k)).hom ≫ relativeConeKPresheafOfCoefficientMap N Z p (λ_ V').hom =
      ((relativeConeKPresheafOfMapCoefficientsIso N Z p (tensorRight V)
          (ModuleCat.of k k)).hom ≫ relativeConeKPresheafOfCoefficientMap N Z p (λ_ V).hom) ≫
        relativeConeKPresheafOfCoefficientMap N Z p u := by
    rw [whiskerLeft_mapHomologicalComplex_comp_relativeConeKPresheafOfMapCoefficientsIso_hom_assoc,
      relativeConeKPresheafOfCoefficientMap_comp, Category.assoc,
      relativeConeKPresheafOfCoefficientMap_comp]
    congr 2
    exact leftUnitor_naturality u
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    relativeConeHomologyZeroTensorIso_hom_app, relativeConeHomologyZeroTensorIso_hom_app,
    relativeConeKPresheafOfCoefficientIso_hom, relativeConeKPresheafOfCoefficientIso_hom,
    Functor.whiskerRight_app]
  -- joined with `Eq.trans`: the source is `H⁰` of the cone through the composite functor, which
  -- is the homology of the cone only after unfolding
  refine (NatTrans.app_homology_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc
    (τ := (curriedTensor (ModuleCat.{w} k)).flip.map u) ..).trans ?_
  rw [Category.assoc, homologyFunctor_map, ← homologyMap_comp, ← homologyMap_comp]
  congr 2
  exact congr_app chains K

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
  -- The square on local chains is stated with the unit `𝟙_ (ModuleCat k)`, which agrees with
  -- `ModuleCat.of k k` only after unfolding; restating it here with `ModuleCat.of k k` is the one
  -- step that relies on this.
  have square : Functor.whiskerRight
        (localChainKPresheafHomologyIsoOf (ModuleCat.of k k) Z p m hm).hom (tensorRight V) ≫
        Functor.whiskerLeft Z.monotone.functor.op (localHomologyTensorNatIso V M m).hom ≫
        (localChainKPresheafHomologyIsoOf V Z p m hm).inv =
      Functor.whiskerLeft (localChainKPresheaf (ModuleCat.of k k) Z p)
          ((tensorRight V).mapHomologicalComplexCompHomologyFunctorIso _ 0).inv ≫
        Functor.whiskerRight
          ((localChainKPresheafMapCoefficientsIso (tensorRight V) (ModuleCat.of k k) Z p).hom ≫
            (localChainKPresheafCoefficientIso (λ_ V) Z p).hom)
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) 0) :=
    whiskerRight_localChainKPresheafHomologyIsoOf_hom_comp_localHomologyTensorNatIso_hom V Z p m hm
  -- `inr` lands in `NatTrans.mappingConeFunctor`, the unfolded `relativeConeKPresheafOf`, so the
  -- composites below are joined with `Eq.trans` rather than rewritten.
  refine (whiskerRight_whiskerRight_comp_relativeConeHomologyZeroTensorIso_hom N Z p V _).trans ?_
  rw [reassoc_of% square]
  refine congrArg (_ ≫ ·) ((congrArg (Functor.whiskerRight · _) ?_).trans
    (Functor.whiskerRight_comp _ _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (whiskerRight_mappingConeInr_comp_relativeConeKPresheafOfMapCoefficientsIso_hom
      N Z p _ _)).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) (relativeConeKPresheafOfCoefficientIso_hom N Z p _)).trans
        ((mappingConeInr_comp_relativeConeKPresheafOfCoefficientMap N Z p _).trans
          (congrArg (· ≫ _) (localChainKPresheafCoefficientIso_hom _ Z p).symm)))).trans
        (Category.assoc _ _ _).symm)))

/-- **The square with the connecting morphism.** For a cone degree `q + 1`, the identification
`SymplecticGeometry.relativeConeHomologyZeroTensorIso` commutes with the connecting morphisms
`SymplecticGeometry.relativeConeHomologyZeroδ` to `K ↦ H_q(N, N ∖ Z K)`: `δ` with coefficients
`k`, tensored with `V`, followed by the identification `TauCeti.localHomologyTensorNatIso` of
local homology with flat coefficients, is the identification on `H⁰` of the cones followed by `δ`
with coefficients `V`. -/
@[reassoc]
theorem whiskerRight_relativeConeHomologyZeroδ_comp_localHomologyTensorNatIso_hom (q : ℕ) :
    Functor.whiskerRight (relativeConeHomologyZeroδ (ModuleCat.of k k) N Z q) (tensorRight V) ≫
        Functor.whiskerLeft (relativeConeSupportOf N Z).monotone.functor.op
          (localHomologyTensorNatIso V N q).hom =
      (relativeConeHomologyZeroTensorIso N Z (q + 1) V).hom ≫
        relativeConeHomologyZeroδ V N Z q := by
  -- the square on the local chains of `N`, in degree `1`
  have sq := whiskerRight_localChainKPresheafHomologyIsoOf_hom_comp_localHomologyTensorNatIso_hom
    V (relativeConeSupportOf N Z) (q + 1) q (i := 1) (by ring)
  rw [← Category.assoc, Iso.comp_inv_eq] at sq
  ext K : 2
  have sqK := congr_app sq K
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.assoc, localChainKPresheafHomologyIsoOf_hom_app, homologyFunctor_map,
    localChainKPresheafCoefficientIso_hom] at sqK
  -- the square of the inclusions of `N` in `M` with the change of coefficients on chains
  have comm := congr_app
    (whiskerRight_relativeConeInclusion_comp_localChainKPresheafMapCoefficientsIso_hom_assoc N Z
      (q + 1) (tensorRight V) (ModuleCat.of k k)
      (localChainKPresheafCoefficientMap (λ_ V).hom Z (q + 1))) K
  rw [relativeConeInclusion_comp_localChainKPresheafCoefficientMap] at comm
  simp only [NatTrans.comp_app, Functor.whiskerRight_app] at comm
  replace comm := comm.trans (Category.assoc _ _ _).symm
  have key := CochainComplex.mappingCone.map_homologyMap_triangle_mor₃_comp_shiftIso_hom_app
    (tensorRight V) _ _ _ _ comm 0 1 (by simp)
  -- the change of coefficients on the cone at `K` is the map of mapping cones of that square
  have hΨ : (relativeConeKPresheafOfMapCoefficientsIso N Z (q + 1) (tensorRight V)
      (ModuleCat.of k k)).hom.app K ≫
      (relativeConeKPresheafOfCoefficientIso N Z (q + 1) (λ_ V)).hom.app K =
      (CochainComplex.mappingCone.mapHomologicalComplexIso _ _).hom ≫
        CochainComplex.mappingCone.map _ _ _ _ comm := by
    rw [relativeConeKPresheafOfMapCoefficientsIso_hom_app,
      relativeConeKPresheafOfCoefficientIso_hom, relativeConeKPresheafOfCoefficientMap_def,
      NatTrans.mappingConeFunctorMap_app]
    exact (Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (CochainComplex.mappingCone.map_comp ..).symm)
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    relativeConeHomologyZeroδ_app, relativeConeHomologyZeroδ_app,
    relativeConeHomologyZeroTensorIso_hom_app, hΨ]
  -- `erw` and the closing `exact`: after `relativeConeHomologyZeroδ_app`, the objects of the
  -- composites are those of the cones and of the local chains only up to unfolding
  -- `relativeConeKPresheafOf` and `localChainKPresheaf`
  erw [Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  erw [sqK]
  erw [← Functor.map_comp_assoc]
  erw [reassoc_of% key]
  exact (Category.assoc _ _ _).symm

end Flat

end SymplecticGeometry

end
