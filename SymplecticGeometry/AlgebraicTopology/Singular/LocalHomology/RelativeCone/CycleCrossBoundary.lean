/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CycleCrossHomology
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Boundary
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.CycleCross

/-!
# The cross product with a relative cycle and the connecting morphism of relative cones

Let `c` be a relative cycle of degree `b` of a pair `(X, X ∖ T)`, with coefficients `R` and a
multiplication `μ : R ⊗ R ⟶ R`, let `N` be a subset of a space `M`, `Z` a monotone map from the
compact subsets of a space `W` to the subsets of `M`, and `q : ℕ`. The cross product with `c` maps
the relative cone of `N ⊆ M` along `Z` in degree `q + 1` to that of `univ ×ˢ N ⊆ X × M` along
`K ↦ T × Z K` in degree `b + (q + 1)` (`SymplecticGeometry.relativeConeKPresheafOfCycleCross`).
This file proves that it commutes, up to the sign `(-1)^(b q)`, with the connecting morphisms
`SymplecticGeometry.relativeConeHomologyZeroδ` of the two cones, once the degree `b + (q + 1)` is
read as `n + 1` for `n = b + q`: on `H_q(N, N ∖ Z K; R)`, the other side of the square is the
cross product of local homology with the class `[c]`, followed by the map that
`X × N → univ ×ˢ N` induces on local homology
(`SymplecticGeometry.relativeConeKPresheafOfCycleCross_comp_relativeConeHomologyZeroδ_app`).

The proof reads the connecting morphism of the cone as the third map of its triangle on cohomology
in degree `0`, and uses that a map of mapping cones commutes with these third maps (Mathlib's
`CochainComplex.mappingCone.triangleMap`); on the shifted term of `N` the map is the cross product
on the relative chains of `N`, which
`SymplecticGeometry.localChainKPresheafCycleCross_homologyMap_app_eq` computes on homology.
Nothing here uses a manifold structure.

## Main results

* `SymplecticGeometry.relativeConeKPresheafOfCycleCross_comp_relativeConeHomologyZeroδ_app`:
  the square of the cross product with `c` with the connecting morphisms of relative cones.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product and its compatibility with connecting morphisms.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cone.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory HomologicalComplex TauCeti TopologicalSpace

universe u

namespace SymplecticGeometry

/-- The component of the connecting morphism of the relative cone, written for a degree `d` of
the cone and stated after the identification of the cones in two equal degrees. -/
private lemma homologyMap_eqToHom_comp_triangle_mor₃_comp_extendHomologyIso_hom
    {A : Type*} [Category* A] [Abelian A] [HasCoproducts.{u} A] (R : A)
    {M : Type u} [TopologicalSpace M] (N : Set M) {W : TopCat.{u}}
    (Z : Compacts W →o Set M) (K : (Compacts W)ᵒᵖ) {d₁ d₂ : ℤ} (h : d₁ = d₂) (n : ℕ)
    (h₁ : d₁ - n = 1) (h₂ : d₂ - n = 1) :
    homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf R N Z) h)).app K) 0 ≫
        homologyMap (CochainComplex.mappingCone.triangle
          ((relativeConeInclusion R N Z d₂).app K)).mor₃ 0 ≫
        ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom.app _ ≫
        ((localChainComplex R (relativeConeSupportOf N Z K.unop)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE d₂) h₂).hom =
      homologyMap (CochainComplex.mappingCone.triangle
          ((relativeConeInclusion R N Z d₁).app K)).mor₃ 0 ≫
        ((homologyFunctor A (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom.app _ ≫
        ((localChainComplex R (relativeConeSupportOf N Z K.unop)).extendHomologyIso
          (ComplexShape.embeddingUpIntLE d₁) h₁).hom := by
  subst h
  rw [eqToHom_refl, NatTrans.id_app, homologyMap_id, Category.id_comp]
  -- the two sides differ only in the proofs `h₁` and `h₂`
  rfl

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{u} C]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type u), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  {X M : Type u} [TopologicalSpace X] [TopologicalSpace M]
  {R : C} (μ : R ⊗ R ⟶ R) {T : Set X} {b : ℕ} (c : 𝟙_ C ⟶ (localChainComplex R T).X b)
  (hc : ∀ j, c ≫ (localChainComplex R T).d b j = 0)
  (N : Set M) {W : TopCat.{u}} (Z : Compacts W →o Set M)

/-- **The cross product with a relative cycle commutes with the connecting morphisms of relative
cones**, up to the sign `(-1)^(b q)`. For `n = b + q`, at a compact set `K`, the cross product with
`c` on `𝓗⁰` of the relative cone of `N ⊆ M` in degree `q + 1`, read in the cone of
`univ ×ˢ N ⊆ X × M` in degree `n + 1`, followed by the connecting morphism of that cone, is the
connecting morphism of the cone of `N ⊆ M`, followed by `(-1)^(b q)` times the cross product of
local homology with the class `[c]` and the map that `X × N → univ ×ˢ N` induces on local
homology. -/
theorem relativeConeKPresheafOfCycleCross_comp_relativeConeHomologyZeroδ_app
    (q n : ℕ) (hn : b + q = n) (K : (Compacts W)ᵒᵖ) :
    homologyMap ((relativeConeKPresheafOfCycleCross μ c hc N Z (q + 1)).app K) 0 ≫
        homologyMap ((eqToHom (congrArg (relativeConeKPresheafOf R (Set.univ ×ˢ N)
          (prodSupportOf T Z)) (by omega : (b : ℤ) + ((q : ℤ) + 1) = (n : ℤ) + 1))).app K) 0 ≫
        (relativeConeHomologyZeroδ R (Set.univ ×ˢ N) (prodSupportOf T Z) n).app K =
      ((-1 : ℤ) ^ (b * q)) • ((relativeConeHomologyZeroδ R N Z q).app K ≫
          (λ_ (localHomology R (relativeConeSupportOf N Z K.unop) q)).inv ≫
          (((localChainComplex R T).liftCycles c _ rfl (hc _) ≫
            (localChainComplex R T).homologyπ b) ▷
              localHomology R (relativeConeSupportOf N Z K.unop) q) ≫
          localHomologyMulCross μ T (relativeConeSupportOf N Z K.unop) b q n hn ≫
          localHomologyMap R (prodSubtypeToSubtypeProd N)
            (preimage_relativeConeSupportOf_prodSupportOf_subset N Z K.unop) n) := by
  rw [relativeConeHomologyZeroδ_app, relativeConeHomologyZeroδ_app]
  -- In what follows the objects between the maps are written in two ways: as values of the
  -- K-presheaves `relativeConeKPresheafOf` and `localChainKPresheaf`, and as the complexes they
  -- are (`relativeConeKPresheafOf_obj`, `localChainKPresheaf_obj`, both `rfl`). `rw` matches the
  -- objects of a composite syntactically, so each `erw` below rewrites up to these identities.
  have H := (homologyMap_eqToHom_comp_triangle_mor₃_comp_extendHomologyIso_hom R
    (Set.univ ×ˢ N) (prodSupportOf T Z) K (d₁ := (b : ℤ) + ((q : ℤ) + 1)) (d₂ := (n : ℤ) + 1)
    (by omega) n
    (by omega) (by omega))
  -- `erw`: `H` passes through the value of `relativeConeKPresheafOf` at `K`, the goal through
  -- the mapping cone of `relativeConeInclusion` at `K`
  erw [H]
  rw [relativeConeKPresheafOfCycleCross_def, NatTrans.mappingConeFunctorMap_app]
  have h3 := congrArg (homologyMap · 0) (CochainComplex.mappingCone.triangleMap _ _ _ _
    (NatTrans.congr_app (relativeConeInclusion_comp_localChainKPresheafCycleCross μ c hc N Z
      ((q : ℤ) + 1)) K)).comm₃
  have h4 := ((homologyFunctor C (ComplexShape.up ℤ) 0).shiftIso 1 0 1 (add_zero 1)).hom.naturality
    ((relativeConeSupportOfCycleCross μ c hc N Z ((q : ℤ) + 1)).app K)
  simp only [CochainComplex.mappingCone.triangleMap_hom₃,
    CochainComplex.mappingCone.triangleMap_hom₁, homologyMap_comp, Functor.comp_map,
    CochainComplex.homologyFunctor_shift,
    homologyFunctor_map] at h3 h4
  -- `erw`: `h3` and `h4` are stated for the complexes of `mappingCone.triangleMap` and of the
  -- shift of `homologyFunctor`, the goal for the values of the two K-presheaves at `K`
  erw [← reassoc_of% h3, reassoc_of% h4]
  have key : ∀ n' (hn' : q + b = n') (hi' : (b : ℤ) + ((q : ℤ) + 1) - (n' : ℕ) = 1),
      (localChainKPresheafHomologyIsoOf R (relativeConeSupportOf N Z) ((q : ℤ) + 1) q
          (by omega)).inv.app K ≫
        homologyMap ((localChainKPresheafCycleCross μ c hc (relativeConeSupportOf N Z)
          ((q : ℤ) + 1)).app K) 1 ≫
        (localChainKPresheafHomologyIsoOf R (prodSupportOf T (relativeConeSupportOf N Z))
          (b + ((q : ℤ) + 1)) n' hi').hom.app K =
      ((-1 : ℤ) ^ (b * q)) • ((λ_ _).inv ≫
        (((localChainComplex R T).liftCycles c _ rfl (hc _) ≫
          (localChainComplex R T).homologyπ b) ▷ _) ≫
        localHomologyMulCross μ T (relativeConeSupportOf N Z K.unop) b q n' (by omega)) := by
    intro n' hn' hi'
    subst hn'
    exact localChainKPresheafCycleCross_homologyMap_app_eq μ c hc _ _ K q (by omega) hi'
  have key' := key n (by omega) (by omega)
  rw [localChainKPresheafHomologyIsoOf_inv_app, localChainKPresheafHomologyIsoOf_hom_app] at key'
  replace key' := (Iso.inv_comp_eq _).1 key'
  have h5 := extendHomologyIso_hom_naturality
    (localChainMap R (prodSubtypeToSubtypeProd (X := X) N)
    (preimage_relativeConeSupportOf_prodSupportOf_subset (T := T) N Z K.unop))
    (ComplexShape.embeddingUpIntLE (b + ((q : ℤ) + 1))) (j := n) (j' := 1)
    (by simp only [ComplexShape.embeddingUpIntLE_f]; omega)
  rw [homologyMap_localChainMap] at h5
  rw [relativeConeSupportOfCycleCross_def, NatTrans.comp_app]
  -- `erw`: the maps are between values of `localChainKPresheaf` at `K`, and the
  -- `extendHomologyIso` that follows them is stated for `(localChainComplex R _).extend _`
  erw [homologyMap_comp_assoc, localChainKPresheafMap_app]
  -- `erw`: `h5` is stated for `(localChainComplex R _).extend _`, the goal for the value of
  -- `localChainKPresheaf` at `K`
  erw [h5]
  have key'' := fun {E : C} (g : _ ⟶ E) ↦ (Category.assoc _ _ g).symm.trans
    ((congrArg (· ≫ g) key').trans (Category.assoc _ _ g))
  -- `erw`: `key''` is stated for the complexes `(localChainComplex R _).extend _`, the goal
  -- for the values of `localChainKPresheaf` at `K`
  erw [key'']
  -- `erw`: as above, the objects around the scalar are values of `localChainKPresheaf` on one
  -- side of each composite and the complexes they are on the other
  erw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    Preadditive.comp_zsmul]
  -- the two sides agree up to associativity, but their objects only after unfolding the
  -- K-presheaves, so the identity is stated in `C` and applied by `exact`
  have assoc : ∀ {A B B' F₁ F₂ F₃ E₁ E₂ : C} (m : A ⟶ B) (S : B ⟶ B') (e : B' ⟶ F₁)
      (d₁ : F₁ ⟶ F₂) (d₂ : F₂ ⟶ F₃) (d₃ : F₃ ⟶ E₁) (g : E₁ ⟶ E₂),
      m ≫ S ≫ e ≫ (d₁ ≫ d₂ ≫ d₃) ≫ g = (m ≫ S ≫ e) ≫ d₁ ≫ d₂ ≫ d₃ ≫ g := by
    intros
    simp only [Category.assoc]
  exact congrArg (_ • ·) (assoc _ _ _ _ _ _ _)

end SymplecticGeometry

end
