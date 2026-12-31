/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.ReducedRelative
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.MapCoefficients
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.Singular.ReducedMapCoefficients

/-!
# Relative singular homology along an exact functor of coefficients

Let `F : C ⥤ D` be an additive functor between abelian categories with coproducts that preserves
coproducts and homology, and let `R : C`. Tau Ceti's
`CategoryTheory.Functor.singularHomologyFunctorObjCompIso` identifies `F (Hₙ(X; R))` with
`Hₙ(X; F R)` for a space `X`. This file gives the same identification for the relative singular
homology of a topological pair `P`, as the identification
`SSetPair.homologyMapCoefficientsIso` of its singular simplicial pair, and shows that it is
compatible with the long exact sequence of the pair.

## Main declarations

* `TopPair.singularHomologyCoefficientIso e P n : Hₙ(P; R) ≅ Hₙ(P; R')`: the change of
  coefficients along an isomorphism `e : R ≅ R'` of coefficients in one category, with inverse
  the change of coefficients along `e.inv`.
* `TopPair.singularHomologyMapCoefficientsIso F R P n : F (Hₙ(P; R)) ≅ Hₙ(P; F R)`, natural in
  the pair (`TopPair.singularHomologyMapCoefficientsIso_hom_naturality`), and
  `TopPair.singularHomologyFunctorCompIso F R n`, the same as an isomorphism of functors on
  topological pairs.
* `TopPair.app_singularHomology_comp_singularHomologyMapCoefficientsIso_hom`: it is natural in
  the functor `F`, a natural transformation `τ : F ⟶ G` corresponding to the change of
  coefficients along `τ R`. For the identity functor it is the identity
  (`TopPair.singularHomologyMapCoefficientsIso_id_hom`,
  `TopPair.singularHomologyMapCoefficientsIso_id_inv`).
* `TopPair.map_singularHomologyπ_comp_singularHomologyMapCoefficientsIso_hom`: it is compatible
  with the quotient map `TopPair.singularHomologyπ` from the homology of the ambient space, through
  `singularHomologyFunctorObjCompIso`.
* `TopPair.map_singularHomologyδ_comp_singularHomologyFunctorObjCompIso_hom`: it is compatible
  with the connecting morphism `TopPair.singularHomologyδ`.
* `TopPair.map_reducedSingularHomologyδ_comp_reducedSingularHomologyFunctorCompIso_hom`: it is
  compatible with the reduced connecting morphism `TopPair.reducedSingularHomologyδ`, through
  `CategoryTheory.Functor.reducedSingularHomologyFunctorCompIso`, in every degree.
* `TopPair.restrictScalarsHomologyMap_comp_map_singularHomologyδ`: the connecting morphism also
  commutes with a change of rings `f : R →+* S`, through `SSetPair.restrictScalarsHomologyMap`
  on the pair and `SSet.restrictScalarsHomologyMap` on the subspace; this is
  `SSetPair.restrictScalarsHomologyMap_comp_map_homologyδ` for the singular simplicial pair.

The proof of `TopPair.map_reducedSingularHomologyδ_comp_reducedSingularHomologyFunctorCompIso_hom`
follows that of Tau Ceti's `TopPair.reducedSingularHomologyδ_coefficient_naturality`, which
compares two coefficient objects of one category.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology TauCeti

universe w v v' u u'

namespace TopPair

section CoefficientIso

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  [CategoryWithHomology C] {R R' : C}

/-- The isomorphism `Hₙ(P; R) ≅ Hₙ(P; R')` of relative singular homology induced by an
isomorphism of coefficients `e : R ≅ R'`: the change of coefficients along `e.hom`, with inverse
the change of coefficients along `e.inv`. -/
def singularHomologyCoefficientIso (e : R ≅ R') (P : TopPair.{w}) (n : ℕ) :
    P.singularHomology R n ≅ P.singularHomology R' n where
  hom := P.singularHomologyCoefficientMap e.hom n
  inv := P.singularHomologyCoefficientMap e.inv n
  hom_inv_id := singularHomologyCoefficientMap_hom_inv_id e P n
  inv_hom_id := singularHomologyCoefficientMap_inv_hom_id e P n

@[simp]
lemma singularHomologyCoefficientIso_hom (e : R ≅ R') (P : TopPair.{w}) (n : ℕ) :
    (singularHomologyCoefficientIso e P n).hom = P.singularHomologyCoefficientMap e.hom n :=
  (rfl)

@[simp]
lemma singularHomologyCoefficientIso_inv (e : R ≅ R') (P : TopPair.{w}) (n : ℕ) :
    (singularHomologyCoefficientIso e P n).inv = P.singularHomologyCoefficientMap e.inv n :=
  (rfl)

end CoefficientIso

variable {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D] [Abelian C] [Abelian D]
  [HasCoproducts.{w} C] [HasCoproducts.{w} D] (F : C ⥤ D) [F.Additive]
  [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] (R : C)
  (P : TopPair.{w})

/-- **Relative singular homology commutes with an exact coproduct-preserving functor of
coefficients**: `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` for a topological pair `P`, the identification
`SSetPair.homologyMapCoefficientsIso` for its singular simplicial pair. -/
def singularHomologyMapCoefficientsIso (n : ℕ) :
    F.obj (P.singularHomology R n) ≅ P.singularHomology (F.obj R) n :=
  SSetPair.homologyMapCoefficientsIso F R (toSSetPair.obj P) n

lemma singularHomologyMapCoefficientsIso_def (n : ℕ) :
    P.singularHomologyMapCoefficientsIso F R n =
      SSetPair.homologyMapCoefficientsIso F R (toSSetPair.obj P) n :=
  (rfl)

variable {P} in
/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` is natural in the topological pair `P`. -/
@[reassoc]
lemma singularHomologyMapCoefficientsIso_hom_naturality {Q : TopPair.{w}} (f : P ⟶ Q) (n : ℕ) :
    F.map (TopPair.singularHomologyMap f R n) ≫ (Q.singularHomologyMapCoefficientsIso F R n).hom =
      (P.singularHomologyMapCoefficientsIso F R n).hom ≫
        TopPair.singularHomologyMap f (F.obj R) n :=
  SSetPair.homologyMapCoefficientsIso_hom_naturality F R (toSSetPair.map f) n

variable {F} in
/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` is natural in the functor: for a natural
transformation `τ : F ⟶ G`, the component of `τ` at `Hₙ(P; R)` followed by the identification
with `Hₙ(P; G R)` is the identification with `Hₙ(P; F R)` followed by the change of coefficients
along `τ R : F R ⟶ G R`. -/
@[reassoc]
lemma app_singularHomology_comp_singularHomologyMapCoefficientsIso_hom {G : C ⥤ D} [G.Additive]
    [∀ T : Type w, PreservesColimitsOfShape (Discrete T) G] [G.PreservesHomology] (τ : F ⟶ G)
    (n : ℕ) :
    τ.app (P.singularHomology R n) ≫ (P.singularHomologyMapCoefficientsIso G R n).hom =
      (P.singularHomologyMapCoefficientsIso F R n).hom ≫
        P.singularHomologyCoefficientMap (τ.app R) n :=
  SSetPair.app_homology_comp_homologyMapCoefficientsIso_hom R τ (toSSetPair.obj P) n

omit [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] in
/-- For the identity functor, the identification `𝟭 (Hₙ(P; R)) ≅ Hₙ(P; R)` is the identity. -/
@[simp]
lemma singularHomologyMapCoefficientsIso_id_hom (n : ℕ) :
    (P.singularHomologyMapCoefficientsIso (𝟭 C) R n).hom = 𝟙 _ :=
  SSetPair.homologyMapCoefficientsIso_id_hom R _ n

omit [F.Additive] [∀ T : Type w, PreservesColimitsOfShape (Discrete T) F] [F.PreservesHomology] in
/-- For the identity functor, the inverse identification `Hₙ(P; R) ≅ 𝟭 (Hₙ(P; R))` is the
identity. -/
@[simp]
lemma singularHomologyMapCoefficientsIso_id_inv (n : ℕ) :
    (P.singularHomologyMapCoefficientsIso (𝟭 C) R n).inv = 𝟙 _ :=
  SSetPair.homologyMapCoefficientsIso_id_inv R _ n

/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` as an isomorphism of functors on topological
pairs. -/
def singularHomologyFunctorCompIso (n : ℕ) :
    singularHomologyFunctor R n ⋙ F ≅ singularHomologyFunctor (F.obj R) n :=
  Functor.isoWhiskerRight (eqToIso (singularHomologyFunctor_eq_toSSetPair_comp R n)) F ≪≫
    Functor.isoWhiskerLeft toSSetPair (SSetPair.homologyFunctorCompIso F R n) ≪≫
    eqToIso (singularHomologyFunctor_eq_toSSetPair_comp (F.obj R) n).symm

/-- The component at a pair `P` of `TopPair.singularHomologyFunctorCompIso` is
`TopPair.singularHomologyMapCoefficientsIso`, up to the identification of the value of
`TopPair.singularHomologyFunctor` at `P` with `P.singularHomology`. -/
@[simp]
lemma singularHomologyFunctorCompIso_hom_app (n : ℕ) :
    (singularHomologyFunctorCompIso F R n).hom.app P =
      F.map (eqToHom (singularHomologyFunctor_obj P R n)) ≫
        (P.singularHomologyMapCoefficientsIso F R n).hom ≫
        eqToHom (singularHomologyFunctor_obj P (F.obj R) n).symm := by
  simp [singularHomologyFunctorCompIso, singularHomologyMapCoefficientsIso_def, eqToHom_map]

/-- The inverse of `TopPair.singularHomologyFunctorCompIso` at a pair `P` is that of
`TopPair.singularHomologyMapCoefficientsIso`, up to the identification of the value of
`TopPair.singularHomologyFunctor` at `P` with `P.singularHomology`. -/
@[simp]
lemma singularHomologyFunctorCompIso_inv_app (n : ℕ) :
    (singularHomologyFunctorCompIso F R n).inv.app P =
      eqToHom (singularHomologyFunctor_obj P (F.obj R) n) ≫
        (P.singularHomologyMapCoefficientsIso F R n).inv ≫
        F.map (eqToHom (singularHomologyFunctor_obj P R n).symm) := by
  simp [singularHomologyFunctorCompIso, singularHomologyMapCoefficientsIso_def, eqToHom_map]

/-- The identification `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` is compatible with the quotient maps from the
homology of the ambient space `X`, through `F (Hₙ(X; R)) ≅ Hₙ(X; F R)`. -/
lemma map_singularHomologyπ_comp_singularHomologyMapCoefficientsIso_hom (n : ℕ) :
    F.map (P.singularHomologyπ R n) ≫ (P.singularHomologyMapCoefficientsIso F R n).hom =
      (Functor.singularHomologyFunctorObjCompIso F R n).hom.app P.fst ≫
        P.singularHomologyπ (F.obj R) n := by
  rw [Functor.singularHomologyFunctorObjCompIso_hom_app_eq_homologyMapCoefficientsIso_hom,
    singularHomologyMapCoefficientsIso_def]
  exact SSetPair.map_homologyπ_comp_homologyMapCoefficientsIso_hom F R _ n

/-- `map_singularHomologyπ_comp_singularHomologyMapCoefficientsIso_hom` followed by a further
morphism `g'`. -/
-- Written out, not generated by `@[reassoc]`: the generated form keeps a composite
-- `(_ ≫ _) ≫ _`, since an object of the chain is spelled differently as the target of one
-- morphism and as the source of the next, and `Category.assoc` does not match it.
lemma map_singularHomologyπ_comp_singularHomologyMapCoefficientsIso_hom_assoc (n : ℕ)
    {Z : _} (g' : _ ⟶ Z) :
    F.map (P.singularHomologyπ R n) ≫ (P.singularHomologyMapCoefficientsIso F R n).hom ≫ g' =
      (Functor.singularHomologyFunctorObjCompIso F R n).hom.app P.fst ≫
        P.singularHomologyπ (F.obj R) n ≫ g' :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (map_singularHomologyπ_comp_singularHomologyMapCoefficientsIso_hom ..) g').trans <|
      Category.assoc _ _ _

/-- **The connecting morphism of a topological pair commutes with an exact functor of
coefficients**: `F` applied to the connecting morphism `Hₙ(P; R) ⟶ Hₘ(A; R)` to the homology of
the subspace `A`, followed by `F (Hₘ(A; R)) ≅ Hₘ(A; F R)`, is `F (Hₙ(P; R)) ≅ Hₙ(P; F R)` followed
by the connecting morphism with coefficients `F R`. -/
lemma map_singularHomologyδ_comp_singularHomologyFunctorObjCompIso_hom (n m : ℕ)
    (h : m + 1 = n) :
    F.map (P.singularHomologyδ R n m h) ≫
        (Functor.singularHomologyFunctorObjCompIso F R m).hom.app P.snd =
      (P.singularHomologyMapCoefficientsIso F R n).hom ≫ P.singularHomologyδ (F.obj R) n m h := by
  rw [Functor.singularHomologyFunctorObjCompIso_hom_app_eq_homologyMapCoefficientsIso_hom,
    singularHomologyMapCoefficientsIso_def]
  exact SSetPair.map_homologyδ_comp_homologyMapCoefficientsIso_hom F R _ n m h

/-- `TopPair.map_singularHomologyδ_comp_singularHomologyFunctorObjCompIso_hom` followed by a further
morphism `h'`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h'`.
lemma map_singularHomologyδ_comp_singularHomologyFunctorObjCompIso_hom_assoc (n m : ℕ)
    (h : m + 1 = n) {Z : D} (h' : _ ⟶ Z) :
    F.map (P.singularHomologyδ R n m h) ≫
        (Functor.singularHomologyFunctorObjCompIso F R m).hom.app P.snd ≫ h' =
      (P.singularHomologyMapCoefficientsIso F R n).hom ≫
        P.singularHomologyδ (F.obj R) n m h ≫ h' :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (map_singularHomologyδ_comp_singularHomologyFunctorObjCompIso_hom
      F R P n m h) h').trans (Category.assoc _ _ _)

/-- **The reduced connecting morphism of a topological pair commutes with an exact functor of
coefficients**: `F` applied to the reduced connecting morphism `Hₖ₊₁(P; R) ⟶ H̃ₖ(A; R)`, followed
by `F (H̃ₖ(A; R)) ≅ H̃ₖ(A; F R)`, is `F (Hₖ₊₁(P; R)) ≅ Hₖ₊₁(P; F R)` followed by the reduced
connecting morphism with coefficients `F R`, in every degree `k`, `0` included. -/
@[reassoc]
theorem map_reducedSingularHomologyδ_comp_reducedSingularHomologyFunctorCompIso_hom (k : ℕ) :
    F.map (P.reducedSingularHomologyδ R k) ≫
        (Functor.reducedSingularHomologyFunctorCompIso F R k).hom.app P.snd =
      (P.singularHomologyMapCoefficientsIso F R (k + 1)).hom ≫
        P.reducedSingularHomologyδ (F.obj R) k := by
  rw [← cancel_mono ((reducedSingularHomologyι (F.obj R) k).app P.snd), Category.assoc,
    Category.assoc, Functor.reducedSingularHomologyFunctorCompIso_hom_app_ι,
    reducedSingularHomologyδ_comp_ι, ← F.map_comp_assoc, reducedSingularHomologyδ_comp_ι]
  exact map_singularHomologyδ_comp_singularHomologyFunctorObjCompIso_hom F R P (k + 1) k rfl

section RestrictScalars

variable {R : Type v} {S : Type v'} [Ring R] [Ring S] (f : R →+* S) {M : ModuleCat.{w} R}
  {N : ModuleCat.{w} S} (g : M ⟶ (ModuleCat.restrictScalars f).obj N)

/-- **The connecting morphism of a topological pair commutes with a change of rings.** For a ring
homomorphism `f : R →+* S` and an `R`-linear map `g : M ⟶ f^* N`, the change of coefficients
`Hₙ(P; M) ⟶ f^* Hₙ(P; N)` along `g`, followed by the restriction of scalars of the connecting
morphism `Hₙ(P; N) ⟶ Hₘ(A; N)` to the homology of the subspace `A`, is the connecting morphism
with coefficients `M` followed by the change of coefficients `Hₘ(A; M) ⟶ f^* Hₘ(A; N)`. -/
@[reassoc]
theorem restrictScalarsHomologyMap_comp_map_singularHomologyδ (P : TopPair.{w}) (n m : ℕ)
    (h : m + 1 = n) :
    SSetPair.restrictScalarsHomologyMap f g (toSSetPair.obj P) n ≫
        (ModuleCat.restrictScalars f).map (P.singularHomologyδ N n m h) =
      P.singularHomologyδ M n m h ≫
        SSet.restrictScalarsHomologyMap f g (toSSetPair.obj P).left m :=
  SSetPair.restrictScalarsHomologyMap_comp_map_homologyδ f g _ n m h

end RestrictScalars

end TopPair

end
