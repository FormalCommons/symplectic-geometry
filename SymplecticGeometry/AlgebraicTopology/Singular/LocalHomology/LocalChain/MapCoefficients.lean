/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.FlatCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.MapCoefficients
public import SymplecticGeometry.Algebra.Homology.Embedding.MapExtendHomology

/-!
# Local chains along a functor of coefficients

Let `F` be a right exact, coproduct-preserving functor between abelian categories with
coproducts, and `R` an object of the source. This file identifies the K-presheaf of relative
chains `K ↦ C_(p - •)(M, M ∖ Z K; R)` of Tau Ceti's `TauCeti.localChainKPresheaf`, mapped termwise
by `F`, with the same K-presheaf with coefficients `F R`
(`TauCeti.localChainKPresheafMapCoefficientsIso`). At each `K` it is Tau Ceti's
`HomologicalComplex.mapExtendIso`, which commutes `F` with the extension from `ℕ` to `ℤ`, followed
by the extension of the identification `SSetPair.mapChainComplexIso` of relative chains; that
composite is natural in the pair
(`SSetPair.mapExtendIso_hom_comp_extendMap_mapChainComplexIso_hom_naturality`). It also gives the
isomorphism of these K-presheaves induced by an isomorphism of coefficients
(`TauCeti.localChainKPresheafCoefficientIso`), the case of an isomorphism of the morphism
induced by a morphism of coefficients (`TauCeti.localChainKPresheafCoefficientMap`). All of these
commute with the morphisms
`TauCeti.localChainKPresheafMap` induced by continuous maps. The identification
`TauCeti.localChainKPresheafMapCoefficientsIso` is also natural in the functor, through the
morphisms of coefficients
(`TauCeti.whiskerLeft_mapHomologicalComplex_comp_localChainKPresheafMapCoefficientsIso_hom`).

For a flat `k`-module `V` and `F = - ⊗ V`, which preserves homology, commuting `F` with cohomology
and then applying these two identifications, with the left unitor `k ⊗ V ≅ V` as change of
coefficients, is the library's identification `TauCeti.localHomologyTensorNatIso` of local homology
with flat coefficients, in `SymplecticGeometry/AlgebraicTopology/Singular/FlatCoefficients.lean`,
read through `TauCeti.localChainKPresheafHomologyIsoOf`
(`TauCeti.whiskerRight_localChainKPresheafHomologyIsoOf_hom_comp_localHomologyTensorNatIso_hom`).
On the chains of one pair this is
`TopPair.mapHomologicalComplexCompHomologyFunctorIso_inv_app_extend_singularChainComplex`, which
reads `TopPair.singularHomologyTensorIso` through `HomologicalComplex.extendHomologyIso`; its proof
uses `HomologicalComplex.mapHomologicalComplexCompHomologyFunctorIso_inv_app_extend`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.A.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.3 (Lemma A.6.2 in arXiv:1309.2370v4), for
  the K-presheaves of relative chains.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace HomologicalComplex MonoidalCategory

universe w v v' u u'

section MapCoefficients

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A]
  {B : Type u'} [Category.{v'} B] [HasCoproducts.{w} B] [Abelian B]
  (F : A ⥤ B) [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F]
  [PreservesFiniteColimits F] (R : A)

namespace SSetPair

/-- For an embedding `e` of `ℕ` (with the shape of chain complexes) into a complex shape, Tau
Ceti's `HomologicalComplex.mapExtendIso` followed by the extension of `SSetPair.mapChainComplexIso`,
the identification of `F` applied to `C(P; R).extend e` with `C(P; F R).extend e`, is natural in
the pair `P`. -/
@[reassoc]
lemma mapExtendIso_hom_comp_extendMap_mapChainComplexIso_hom_naturality {ι' : Type*}
    {c' : ComplexShape ι'} (e : (ComplexShape.down ℕ).Embedding c') {P Q : SSetPair.{w}}
    (f : P ⟶ Q) :
    (F.mapHomologicalComplex _).map (extendMap (chainComplexMap f R) e) ≫
        (mapExtendIso F _ e).hom ≫ extendMap (Q.mapChainComplexIso F R).hom e =
      ((mapExtendIso F _ e).hom ≫ extendMap (P.mapChainComplexIso F R).hom e) ≫
        extendMap (chainComplexMap f (F.obj R)) e := by
  rw [mapExtendIso_hom_naturality_assoc, Category.assoc, ← extendMap_comp, ← extendMap_comp,
    map_chainComplexMap_comp_mapChainComplexIso_hom]

end SSetPair

namespace TauCeti

variable {X : TopCat.{w}} {M : Type w} [TopologicalSpace M] (Z : Compacts X →o Set M) (p : ℤ)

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
      exact SSetPair.mapExtendIso_hom_comp_extendMap_mapChainComplexIso_hom_naturality F R _ _

-- Not `@[simp]`: after this rewrite, the composites around the right side keep the folded
-- objects of the left side, which agree with those of the right side only after unfolding, so
-- `simp` no longer cancels `x ≫ y = 𝟙 _` for the components `x`, `y` of the isomorphism and its
-- inverse, which it proves while these lemmas are untagged. The same holds for the other
-- component lemmas of this file.
lemma localChainKPresheafMapCoefficientsIso_hom_app (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheafMapCoefficientsIso F R Z p).hom.app K =
      (mapExtendIso F _ _).hom ≫ extendMap (SSetPair.mapChainComplexIso F R _).hom _ :=
  (rfl)

lemma localChainKPresheafMapCoefficientsIso_inv_app (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheafMapCoefficientsIso F R Z p).inv.app K =
      extendMap (SSetPair.mapChainComplexIso F R _).inv _ ≫ (mapExtendIso F _ _).inv :=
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
  exact SSetPair.mapExtendIso_hom_comp_extendMap_mapChainComplexIso_hom_naturality F R _ _

end TauCeti

end MapCoefficients

namespace TauCeti

section CoefficientMap

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' R'' : A}
  (f : R ⟶ R') {X : TopCat.{w}} {M : Type w} [TopologicalSpace M] (Z : Compacts X →o Set M)
  (p : ℤ)

/-- The morphism of K-presheaves of relative chains `K ↦ C_(p - •)(M, M ∖ Z K)` induced by a
morphism of coefficients `f : R ⟶ R'`. -/
def localChainKPresheafCoefficientMap : localChainKPresheaf R Z p ⟶ localChainKPresheaf R' Z p where
  app K := extendMap (((SSetPair.chainComplexFunctor A).map f).app _) _
  naturality {K L} h := by
    simp only [localChainKPresheaf_map, localChainRestriction_def]
    exact (extendMap_comp _ _ _).symm.trans ((congrArg (extendMap · _)
      (((SSetPair.chainComplexFunctor A).map f).naturality _)).trans (extendMap_comp _ _ _))

lemma localChainKPresheafCoefficientMap_app (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheafCoefficientMap f Z p).app K =
      extendMap (((SSetPair.chainComplexFunctor A).map f).app _) _ :=
  (rfl)

variable (R) in
/-- The morphism of K-presheaves of relative chains induced by the identity of the coefficients is
the identity. -/
@[simp]
lemma localChainKPresheafCoefficientMap_id :
    localChainKPresheafCoefficientMap (𝟙 R) Z p = 𝟙 _ := by
  ext K : 2
  rw [localChainKPresheafCoefficientMap_app, CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact extendMap_id _ _

/-- The morphisms of K-presheaves of relative chains induced by morphisms of coefficients `f` and
`f'` compose to the one induced by `f ≫ f'`. -/
@[reassoc (attr := simp)]
lemma localChainKPresheafCoefficientMap_comp (f' : R' ⟶ R'') :
    localChainKPresheafCoefficientMap f Z p ≫ localChainKPresheafCoefficientMap f' Z p =
      localChainKPresheafCoefficientMap (f ≫ f') Z p := by
  ext K : 2
  rw [NatTrans.comp_app, localChainKPresheafCoefficientMap_app,
    localChainKPresheafCoefficientMap_app, localChainKPresheafCoefficientMap_app,
    CategoryTheory.Functor.map_comp, NatTrans.comp_app]
  exact (extendMap_comp _ _ _).symm

variable {N : Type w} [TopologicalSpace N] (j : C(M, N)) {Z' : Compacts X →o Set N}
  (hZ : ∀ K, j ⁻¹' Z' K ⊆ Z K)

/-- The morphism `localChainKPresheafCoefficientMap` induced by a morphism of coefficients
commutes with the morphisms of K-presheaves of relative chains induced by a continuous map. -/
@[reassoc]
lemma localChainKPresheafMap_comp_localChainKPresheafCoefficientMap :
    localChainKPresheafMap R j hZ p ≫ localChainKPresheafCoefficientMap f Z' p =
      localChainKPresheafCoefficientMap f Z p ≫ localChainKPresheafMap R' j hZ p := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, localChainKPresheafCoefficientMap_app,
    localChainKPresheafCoefficientMap_app, localChainKPresheafMap_app,
    localChainKPresheafMap_app, localChainMap_def, localChainMap_def]
  exact (extendMap_comp _ _ _).symm.trans ((congrArg (extendMap · _)
    (((SSetPair.chainComplexFunctor A).map f).naturality _)).trans (extendMap_comp _ _ _))

variable {B : Type u'} [Category.{v'} B] [HasCoproducts.{w} B] [Abelian B] {F G : A ⥤ B}
  [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [PreservesFiniteColimits F]
  [G.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) G] [PreservesFiniteColimits G]

variable (R) in
/-- The identification `localChainKPresheafMapCoefficientsIso` is natural in the functor: for
`τ : F ⟶ G`, applying `τ` termwise to the relative chains corresponds to the morphism
`localChainKPresheafCoefficientMap` induced by the coefficient morphism `τ R : F R ⟶ G R`. -/
@[reassoc]
lemma whiskerLeft_mapHomologicalComplex_comp_localChainKPresheafMapCoefficientsIso_hom
    (τ : F ⟶ G) :
    Functor.whiskerLeft (localChainKPresheaf R Z p) (NatTrans.mapHomologicalComplex τ _) ≫
        (localChainKPresheafMapCoefficientsIso G R Z p).hom =
      (localChainKPresheafMapCoefficientsIso F R Z p).hom ≫
        localChainKPresheafCoefficientMap (τ.app R) Z p := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    localChainKPresheafMapCoefficientsIso_hom_app, localChainKPresheafMapCoefficientsIso_hom_app,
    localChainKPresheafCoefficientMap_app]
  -- joined with `Eq.trans`: the relative chains appear both as `localChainComplex` and as the
  -- chains of the pair, which agree only after unfolding
  exact (mapExtendIso_hom_natTrans_assoc (τ := τ) ..).trans
    ((congrArg (_ ≫ ·) ((extendMap_comp _ _ _).symm.trans ((congrArg (extendMap · _)
      (SSetPair.app_chainComplex_comp_mapChainComplexIso_hom (τ := τ) ..)).trans
        (extendMap_comp _ _ _)))).trans (Category.assoc _ _ _).symm)

end CoefficientMap

section CoefficientIso

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] {R R' : A} (e : R ≅ R')
  {X : TopCat.{w}} {M : Type w} [TopologicalSpace M] (Z : Compacts X →o Set M) (p : ℤ)

/-- The isomorphism of K-presheaves of relative chains `K ↦ C_(p - •)(M, M ∖ Z K)` induced by an
isomorphism of coefficients `e : R ≅ R'`: the morphisms `localChainKPresheafCoefficientMap` of
`e.hom` and of `e.inv`. -/
def localChainKPresheafCoefficientIso :
    localChainKPresheaf R Z p ≅ localChainKPresheaf R' Z p where
  hom := localChainKPresheafCoefficientMap e.hom Z p
  inv := localChainKPresheafCoefficientMap e.inv Z p
  hom_inv_id := by
    rw [localChainKPresheafCoefficientMap_comp, e.hom_inv_id, localChainKPresheafCoefficientMap_id]
  inv_hom_id := by
    rw [localChainKPresheafCoefficientMap_comp, e.inv_hom_id, localChainKPresheafCoefficientMap_id]

/-- The isomorphism of K-presheaves of relative chains induced by an isomorphism of coefficients
`e` is the morphism induced by `e.hom`. -/
@[simp]
lemma localChainKPresheafCoefficientIso_hom :
    (localChainKPresheafCoefficientIso e Z p).hom = localChainKPresheafCoefficientMap e.hom Z p :=
  (rfl)

/-- The inverse of the isomorphism of K-presheaves of relative chains induced by an isomorphism of
coefficients `e` is the morphism induced by `e.inv`. -/
@[simp]
lemma localChainKPresheafCoefficientIso_inv :
    (localChainKPresheafCoefficientIso e Z p).inv = localChainKPresheafCoefficientMap e.inv Z p :=
  (rfl)

lemma localChainKPresheafCoefficientIso_hom_app (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheafCoefficientIso e Z p).hom.app K =
      extendMap (((SSetPair.chainComplexFunctor A).map e.hom).app _) _ := by
  rw [localChainKPresheafCoefficientIso_hom, localChainKPresheafCoefficientMap_app]

lemma localChainKPresheafCoefficientIso_inv_app (K : (Compacts X)ᵒᵖ) :
    (localChainKPresheafCoefficientIso e Z p).inv.app K =
      extendMap (((SSetPair.chainComplexFunctor A).map e.inv).app _) _ := by
  rw [localChainKPresheafCoefficientIso_inv, localChainKPresheafCoefficientMap_app]

end CoefficientIso

end TauCeti

section Flat

variable {k : Type w} [CommRing k] (V : ModuleCat.{w} k) [Module.Flat k V]

namespace TopPair

/-- On the chains of a topological pair `P`, extended along `ℕ → ℤ, n ↦ p - n`, commuting
`- ⊗ V` with cohomology in degree `i = p - m` and then identifying the chains with coefficients
`k ⊗ V` with those with coefficients `V` is the identification
`TopPair.singularHomologyTensorIso`, `Hₘ(P; k) ⊗ V ≅ Hₘ(P; V)`, read through
`HomologicalComplex.extendHomologyIso` on both sides. -/
lemma mapHomologicalComplexCompHomologyFunctorIso_inv_app_extend_singularChainComplex
    (P : TopPair.{w}) (p : ℤ) (m : ℕ) {i : ℤ} (hi : p - m = i) :
    ((tensorRight V).mapHomologicalComplexCompHomologyFunctorIso (.up ℤ) i).inv.app
        ((P.singularChainComplex (𝟙_ (ModuleCat.{w} k))).extend
          (ComplexShape.embeddingUpIntLE p)) ≫
      homologyMap (((mapExtendIso (tensorRight V) (P.singularChainComplex (𝟙_ (ModuleCat.{w} k)))
          (ComplexShape.embeddingUpIntLE p)).hom ≫
          extendMap (SSetPair.mapChainComplexIso (tensorRight V) _ (TopPair.toSSetPair.obj P)).hom
            (ComplexShape.embeddingUpIntLE p)) ≫
        extendMap (((SSetPair.chainComplexFunctor (ModuleCat.{w} k)).map
          (λ_ V).hom).app (TopPair.toSSetPair.obj P)) (ComplexShape.embeddingUpIntLE p)) i =
    (tensorRight V).map ((P.singularChainComplex (𝟙_ (ModuleCat.{w} k))).extendHomologyIso
        (ComplexShape.embeddingUpIntLE p) hi).hom ≫
      (P.singularHomologyTensorIso V m).hom ≫
        ((P.singularChainComplex V).extendHomologyIso (ComplexShape.embeddingUpIntLE p)
          hi).inv := by
  rw [homologyMap_comp, TopPair.singularHomologyTensorIso_hom,
    TopPair.singularHomologyMapCoefficientsIso_def,
    SSetPair.homologyMapCoefficientsIso_hom, TopPair.singularHomologyCoefficientMap_def,
    Category.assoc, Category.assoc,
    ← mapHomologicalComplexCompHomologyFunctorIso_inv_app_extend_assoc,
    homologyMap_comp, Category.assoc, ← extendHomologyIso_hom_naturality_assoc,
    ← extendHomologyIso_hom_naturality_assoc, Iso.hom_inv_id, Category.comp_id]

end TopPair

namespace TauCeti

variable {X : TopCat.{w}} {M : Type w} [TopologicalSpace M] (Z : Compacts X →o Set M) (p : ℤ)

/-- **Local chains with flat coefficients.** For a flat `k`-module `V` and `i = p - m`, the
identification `TauCeti.localHomologyTensorNatIso`, `Hₘ(M, M ∖ Z K; k) ⊗ V ≅ Hₘ(M, M ∖ Z K; V)`,
read in the cohomology of local chains through `TauCeti.localChainKPresheafHomologyIsoOf`, is
obtained by commuting `- ⊗ V` with cohomology in degree `i`, then applying
`TauCeti.localChainKPresheafMapCoefficientsIso` for `- ⊗ V` and the change of coefficients
`TauCeti.localChainKPresheafCoefficientIso` along the left unitor `k ⊗ V ≅ V`. -/
theorem whiskerRight_localChainKPresheafHomologyIsoOf_hom_comp_localHomologyTensorNatIso_hom
    (m : ℕ) {i : ℤ} (hi : p - m = i) :
    Functor.whiskerRight (localChainKPresheafHomologyIsoOf (𝟙_ (ModuleCat.{w} k)) Z p m hi).hom
          (tensorRight V) ≫
        Functor.whiskerLeft Z.monotone.functor.op (localHomologyTensorNatIso V M m).hom ≫
        (localChainKPresheafHomologyIsoOf V Z p m hi).inv =
      Functor.whiskerLeft (localChainKPresheaf (𝟙_ (ModuleCat.{w} k)) Z p)
          ((tensorRight V).mapHomologicalComplexCompHomologyFunctorIso _ i).inv ≫
        Functor.whiskerRight ((localChainKPresheafMapCoefficientsIso (tensorRight V) _ Z p).hom ≫
          (localChainKPresheafCoefficientIso (λ_ V) Z p).hom)
          (homologyFunctor (ModuleCat.{w} k) (ComplexShape.up ℤ) i) := by
  ext K : 2
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  rw [localHomologyTensorNatIso_hom_app,
    localChainKPresheafHomologyIsoOf_hom_app, localChainKPresheafHomologyIsoOf_inv_app,
    localHomologyTensorIso_def, localChainKPresheafMapCoefficientsIso_hom_app,
    localChainKPresheafCoefficientIso_hom_app, homologyFunctor_map]
  exact (TopPair.mapHomologicalComplexCompHomologyFunctorIso_inv_app_extend_singularChainComplex
    V _ p m hi).symm

end TauCeti

end Flat

end
