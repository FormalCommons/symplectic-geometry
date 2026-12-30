/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive
public import TauCeti.Algebra.Homology.LinearYoneda

/-!
# Morphism complexes under restriction of scalars

Let `f : R →+* S` be a map of commutative rings and `F` the restriction of scalars along `f`,
from `S`-modules to `R`-modules. A chain map `θ : P ⟶ F Q` from a chain complex of `R`-modules
to the restriction of a chain complex of `S`-modules, and a morphism `e : F A ⟶ B` of
`R`-modules, induce the map of cochain complexes of `R`-modules
`RingHom.linearYonedaObjMap f θ e : F (Hom_S(Q, A)) ⟶ Hom_R(P, B)`, which sends a cochain `ψ`
to `θ ≫ F ψ ≫ e` (`RingHom.linearYonedaObjMap_f_apply`). It commutes with the maps induced by
chain maps of `P` and `Q` that `θ` intertwines (`RingHom.linearYonedaObjMap_naturality`).

The modules may lie in any universe, independently of those of `R` and `S`. For `f` the map
`ℤ → k` and the singular chains of a space or a pair, this is the comparison of `k`-linear
cochains with integral cochains (`TopCat.singularCochainComplexIntChainsHom`,
`TopPair.singularCochainComplexIntChainsHom`).

The construction follows Tau Ceti's `MonoidHom.linearYonedaObjMap`
(`TauCeti/RepresentationTheory/Homological/GroupCohomology/ChangeOfGroups.lean`), the same map
for restriction along a map of monoids, with the restriction of scalars along a ring map in place
of the restriction of representations.
-/

public section

noncomputable section

open CategoryTheory

universe v

namespace RingHom

variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
  {α : Type*} [AddRightCancelSemigroup α] [One α]

/-- **Restriction of scalars on morphism complexes.** For a ring map `f : R →+* S`, with `F` the
restriction of scalars along `f`, a chain map `θ : P ⟶ F Q` and a morphism `e : F A ⟶ B`, this is
the map of cochain complexes `F (Hom_S(Q, A)) ⟶ Hom_R(P, B)` sending `ψ` to `θ ≫ F ψ ≫ e`. -/
def linearYonedaObjMap {P : ChainComplex (ModuleCat.{v} R) α}
    {Q : ChainComplex (ModuleCat.{v} S) α} {A : ModuleCat.{v} S} {B : ModuleCat.{v} R}
    (θ : P ⟶ ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).obj Q)
    (e : (ModuleCat.restrictScalars.{v} f).obj A ⟶ B) :
    ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).obj (Q.linearYonedaObj S A) ⟶
      P.linearYonedaObj R B where
  f n := ModuleCat.ofHom (X := (ModuleCat.restrictScalars.{v} f).obj
      ((Q.linearYonedaObj S A).X n))
    { toFun ψ := θ.f n ≫ (ModuleCat.restrictScalars.{v} f).map ψ ≫ e
      map_add' ψ ψ' := by
        -- The restriction of scalars of a morphism is that morphism, on elements.
        ext x
        exact map_add e.hom _ _
      map_smul' r ψ := by
        -- An element `r` acts on restricted `S`-linear maps through `f r`.
        ext x
        simp only [ModuleCat.hom_comp, ModuleCat.hom_smul, LinearMap.comp_apply,
          LinearMap.smul_apply, id_apply]
        exact map_smul e.hom r _ }
  comm' i j _ := by
    ext (ψ : Q.X i ⟶ A)
    have h := θ.comm j i
    rw [Functor.mapHomologicalComplex_obj_d] at h
    -- Both sides are `ψ` precomposed with `d ≫ θ`, through `F`, and postcomposed with `e`. The
    -- terms of the two morphism complexes are the modules of morphisms only by unfolding
    -- `ChainComplex.linearYonedaObj`, so the equation is stated directly.
    exact (show P.d j i ≫ θ.f i ≫ (ModuleCat.restrictScalars.{v} f).map ψ ≫ e =
      θ.f j ≫ (ModuleCat.restrictScalars.{v} f).map (Q.d j i ≫ ψ) ≫ e by
        rw [Functor.map_comp, Category.assoc, ← Category.assoc (θ.f j), h, Category.assoc])

variable {P P' : ChainComplex (ModuleCat.{v} R) α} {Q Q' : ChainComplex (ModuleCat.{v} S) α}
  {A : ModuleCat.{v} S} {B : ModuleCat.{v} R}

/-- The map of morphism complexes sends a cochain `ψ` to `θ ≫ F ψ ≫ e`. -/
theorem linearYonedaObjMap_f_apply
    (θ : P ⟶ ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).obj Q)
    (e : (ModuleCat.restrictScalars.{v} f).obj A ⟶ B) (n : α) (ψ : Q.X n ⟶ A) :
    (f.linearYonedaObjMap θ e).f n ψ = θ.f n ≫ (ModuleCat.restrictScalars.{v} f).map ψ ≫ e :=
  (rfl)

/-- The map of morphism complexes commutes with the maps induced by chain maps `β : P ⟶ P'` and
`γ : Q ⟶ Q'` that the chain maps `θ` and `θ'` intertwine. -/
theorem linearYonedaObjMap_naturality
    {θ : P ⟶ ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).obj Q}
    {θ' : P' ⟶ ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).obj Q'}
    {β : P ⟶ P'} {γ : Q ⟶ Q'}
    (h : θ ≫ ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).map γ = β ≫ θ')
    (e : (ModuleCat.restrictScalars.{v} f).obj A ⟶ B) :
    ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).map
        ((TauCeti.ChainComplex.linearYonedaFunctor S A).map γ.op) ≫ f.linearYonedaObjMap θ e =
      f.linearYonedaObjMap θ' e ≫ (TauCeti.ChainComplex.linearYonedaFunctor R B).map β.op := by
  ext n (ψ : Q'.X n ⟶ A)
  have hn := congrArg (fun φ ↦ φ.f n) h
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f] at hn
  -- Both sides send `ψ` to `β ≫ θ' ≫ F ψ ≫ e`; the maps induced by chain maps act by
  -- precomposition, which the morphism complexes show only by unfolding, so the equation is
  -- stated directly.
  exact (show θ.f n ≫ (ModuleCat.restrictScalars.{v} f).map (γ.f n ≫ ψ) ≫ e =
    β.f n ≫ θ'.f n ≫ (ModuleCat.restrictScalars.{v} f).map ψ ≫ e by
      rw [Functor.map_comp, Category.assoc, reassoc_of% hn])

/-- `RingHom.linearYonedaObjMap_naturality` followed by a further morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: the middle object of the composite is spelled
-- differently as the target of the first morphism and the source of the second, so the
-- generated form keeps the left side as `(_ ≫ _) ≫ h`.
theorem linearYonedaObjMap_naturality_assoc
    {θ : P ⟶ ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).obj Q}
    {θ' : P' ⟶ ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).obj Q'}
    {β : P ⟶ P'} {γ : Q ⟶ Q'}
    (hθ : θ ≫ ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).map γ = β ≫ θ')
    (e : (ModuleCat.restrictScalars.{v} f).obj A ⟶ B)
    {Z : CochainComplex (ModuleCat.{v} R) α} (h : P.linearYonedaObj R B ⟶ Z) :
    ((ModuleCat.restrictScalars.{v} f).mapHomologicalComplex _).map
        ((TauCeti.ChainComplex.linearYonedaFunctor S A).map γ.op) ≫ f.linearYonedaObjMap θ e ≫ h =
      f.linearYonedaObjMap θ' e ≫ (TauCeti.ChainComplex.linearYonedaFunctor R B).map β.op ≫ h :=
  (Category.assoc _ _ _).symm.trans <|
    (eq_whisker (linearYonedaObjMap_naturality f hθ e) h).trans (Category.assoc _ _ _)

end RingHom

end
