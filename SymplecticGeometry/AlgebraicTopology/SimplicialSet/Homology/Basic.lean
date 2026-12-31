/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic

/-!
# Simplicial chains and homology: maps out of chains, change of coefficients, conjugation

For a morphism of simplicial sets `f : X ⟶ Y`, this file shows that the map
`SSet.homologyMap f` on simplicial homology commutes with the maps induced by a morphism of
coefficient objects `g : S ⟶ S'`.  It also shows that the chain maps of two morphisms of
simplicial sets which correspond under isomorphisms are conjugate by the chain maps of these
isomorphisms.

The `n`-chains of a simplicial set `X` are a coproduct of copies of the coefficient object, one
for each `n`-simplex, so a family of maps out of the coefficients indexed by the `n`-simplices
defines a map out of the `n`-chains (`SSet.chainComplexXDesc`).

## Main results

* `SSet.homologyMap_coefficient_naturality`: the map on homology induced by a map of simplicial
  sets commutes with a change of coefficients.
* `SSet.chainComplexMap_conj_f`: if `g ≫ e'.hom = e.hom ≫ g'` for isomorphisms `e` and `e'`, then
  the chain map of `g` is that of `g'` conjugated by the chain maps of `e` and `e'`.

This is the absolute form of Tau Ceti's `SSetPair.homologyMap_coefficient_naturality`
(`TauCeti/AlgebraicTopology/SimplicialSet/Homology/Relative/Basic.lean`), and its
proof is the same: the naturality of the natural transformation
`(SSet.chainComplexFunctor C).map g`, passed to homology.
-/

public section

open CategoryTheory Limits Simplicial

universe w v u

namespace SSet

/-- The map on simplicial homology induced by a morphism of simplicial sets `f : X ⟶ Y` commutes
with the maps induced by a coefficient morphism `g : S ⟶ S'`. -/
@[reassoc]
lemma homologyMap_coefficient_naturality {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{w} C] [CategoryWithHomology C] {X Y : SSet.{w}} (f : X ⟶ Y)
    {S S' : C} (g : S ⟶ S') (n : ℕ) :
    SSet.homologyMap f S n ≫
        HomologicalComplex.homologyMap (((chainComplexFunctor C).map g).app Y) n =
      HomologicalComplex.homologyMap (((chainComplexFunctor C).map g).app X) n ≫
        SSet.homologyMap f S' n := by
  rw [SSet.homologyMap, SSet.homologyMap, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, SSet.chainComplexMap, SSet.chainComplexMap,
    ((chainComplexFunctor C).map g).naturality f]

/-- If maps `g : A ⟶ B` and `g' : A' ⟶ B'` of simplicial sets correspond under isomorphisms
`e : A ≅ A'` and `e' : B ≅ B'`, then the chain map of `g` is that of `g'` conjugated by the chain
maps of `e` and `e'`. -/
@[reassoc]
lemma chainComplexMap_conj_f {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C]
    (T : C) {A B A' B' : SSet.{w}} (e : A ≅ A') (e' : B ≅ B')
    {g : A ⟶ B} {g' : A' ⟶ B'} (hg : g ≫ e'.hom = e.hom ≫ g') (m : ℕ) :
    (chainComplexMap e.hom T).f m ≫ (chainComplexMap g' T).f m ≫
        (chainComplexMap e'.inv T).f m = (chainComplexMap g T).f m := by
  simp only [chainComplexMap, ← HomologicalComplex.comp_f, ← Functor.map_comp]
  rw [← reassoc_of% hg, Iso.hom_inv_id, Category.comp_id]

/-- The map out of the `n`-chains of a simplicial set `X` with coefficients in `M` that is `f x`
on the summand of each `n`-simplex `x`. -/
noncomputable def chainComplexXDesc {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{w} C] (X : SSet.{w}) {M T : C} {n : ℕ} (f : X _⦋n⦌ → (M ⟶ T)) :
    (X.chainComplex M).X n ⟶ T :=
  Cofan.IsColimit.desc (X.isColimitChainComplexXCofan M n) f

/-- On the summand of `x`, the map `SSet.chainComplexXDesc f` is `f x`. -/
@[reassoc (attr := simp)]
lemma ιChainComplex_chainComplexXDesc {C : Type u} [Category.{v} C] [Preadditive C]
    [HasCoproducts.{w} C] (X : SSet.{w}) {M T : C} {n : ℕ} (f : X _⦋n⦌ → (M ⟶ T))
    (x : X _⦋n⦌) :
    X.ιChainComplex x ≫ X.chainComplexXDesc f = f x :=
  Cofan.IsColimit.fac _ f x

end SSet

end
