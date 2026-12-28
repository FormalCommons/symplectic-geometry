/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePoint
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# The projection of a product of pairs to its first factor

For a pair `(X, A)` and a space `Y`, the projection `X × Y ⟶ X` is a map of pairs
`(X × Y, A × Y ∪ X × ∅) ⟶ (X, A)` (`TopCat.mapsTo_fst_preimage_union_snd_preimage_empty`). This
file computes it on cross products of pairs (`TopCat.singularHomologyCrossRelPair`). It also
gives the naturality of the cross product of pairs on elements, with coefficients in a commutative
ring `k` read through the unitor `k ⊗ k ≅ k`.

## Main results

* `TopCat.singularHomologyCrossRelPair_comp_singularHomologyMap_fst_eq_zero` and its form with
  coefficients in a commutative ring `k`, read through the unitor `k ⊗ k ≅ k`,
  `TopCat.singularHomologyMap_fst_singularHomologyCrossRelPair_eq_zero`: the projection kills the
  cross products `a × b` with `b` of positive degree, since it factors through `X × pt`.
* `TopCat.singularHomologyMap_fst_singularHomologyCrossRelPair_singularHomology₀Section`: it
  sends `c × [y]`, for the class `[y]` of a point `y` of `Y`, back to `c`.
* `TopCat.singularHomologyMap_tensorHom_singularHomologyCrossRelPair`: the map of pairs induced by
  `f × g` sends `a × b` to `f_* a × g_* b`, for coefficients in `k` and the cross product read
  through the unitor. It is the form on elements of
  `TopCat.singularHomologyCrossRelPair_naturality`, combined with Tau Ceti's
  `TopPair.singularHomologyMap_singularHomologyCoefficientMap`.

The first two are versions for pairs of Tau Ceti's
`TopCat.singularHomologyMap_fst_singularHomologyCrossBilinear_eq_zero`
(`TauCeti/AlgebraicTopology/Singular/ModuleChains/HomologyCross.lean`), which treats the absolute
cross product.
`TopCat.singularHomologyMap_fst_singularHomologyCrossRelPair_singularHomology₀Section` is computed
from `TopCat.singularHomology₀Section_singularHomologyCrossRel`
(`SymplecticGeometry/AlgebraicTopology/Singular/Kunneth/RelativePoint.lean`) and Tau Ceti's
`TopCat.singularHomologyCrossRel_comp_singularHomologyMap`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicTopology

universe u

namespace TopCat

variable {k : Type u} [CommRing k] (X Y : TopCat.{u}) (A : Set X) (R S : ModuleCat.{u} k)

/-- The projection `X × Y ⟶ X` maps `A × Y ∪ X × ∅` into `A`. -/
theorem mapsTo_fst_preimage_union_snd_preimage_empty :
    Set.MapsTo (fst X Y) (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' (∅ : Set Y)) A :=
  fun _ hz ↦ hz.resolve_right id

/-- **The projection kills the cross products with classes of positive degree.** For a pair
`(X, A)` and a space `Y`, the cross product `Hₚ(X, A; R) ⊗ H_q(Y, ∅; S) ⟶
Hₙ(X × Y, A × Y ∪ X × ∅; R ⊗ S)` followed by the map of pairs induced by the projection to `X`
vanishes when `q ≠ 0`. -/
theorem singularHomologyCrossRelPair_comp_singularHomologyMap_fst_eq_zero {p q n : ℕ}
    (h : p + q = n) (hq : q ≠ 0) :
    singularHomologyCrossRelPair X Y A ∅ R S p q n h ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))
        (R ⊗ S) n = 0 := by
  let t : Y ⟶ of PUnit.{u + 1} := ofHom (ContinuousMap.const Y PUnit.unit)
  have hnat := singularHomologyCrossRelPair_naturality X Y A ∅ R S p q n h (A' := A)
    (B' := (∅ : Set (of PUnit.{u + 1}))) (𝟙 X)
    (fun _ h ↦ h) t (fun _ h ↦ h)
  -- `H_q(PUnit, ∅; S)` vanishes, as `H_q(PUnit; S)` does.
  have : IsEmpty (TopPair.ofSubset (∅ : Set (of PUnit.{u + 1}))).snd :=
    inferInstanceAs (IsEmpty (∅ : Set (of PUnit.{u + 1})))
  have hz : IsZero ((TopPair.ofSubset (∅ : Set (of PUnit.{u + 1}))).singularHomology S q) :=
    (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace S (of PUnit.{u + 1}) hq).of_iso
      (asIso ((TopPair.ofSubset (∅ : Set (of PUnit.{u + 1}))).singularHomologyπ S q)).symm
  have hfac : TopPair.ofSubsetMap (𝟙 X ⊗ₘ t)
      (mapsTo_tensorHom_preimage_union (𝟙 X) t (fun _ h ↦ h) (fun _ h ↦ h)) ≫
      TopPair.ofSubsetMap (fst X (of PUnit.{u + 1}))
        (mapsTo_fst_preimage_union_snd_preimage_empty X (of PUnit.{u + 1}) A) =
      TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by simp)
  rw [← hfac, TopPair.singularHomologyMap_comp, ← reassoc_of% hnat,
    hz.eq_of_tgt (TopPair.singularHomologyMap _ S q) 0, MonoidalPreadditive.tensor_zero, zero_comp]

/-- **The projection kills the cross products with classes of positive degree**, with
coefficients in a commutative ring `k` and the cross product read through the unitor
`k ⊗ k ≅ k`: for `q ≠ 0`, `a ∈ Hₚ(X, A; k)` and `b ∈ H_q(Y, ∅; k)`, the map of pairs induced by
the projection to `X` sends `a × b ∈ Hₙ(X × Y, A × Y ∪ X × ∅; k)` to `0`. -/
theorem singularHomologyMap_fst_singularHomologyCrossRelPair_eq_zero {p q n : ℕ} (h : p + q = n)
    (hq : q ≠ 0)
    (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p : ModuleCat.{u} k))
    (b : ((TopPair.ofSubset (∅ : Set Y)).singularHomology (ModuleCat.of k k) q :
      ModuleCat.{u} k)) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))
        (ModuleCat.of k k) n
      ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' (∅ : Set Y))).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom n
        (singularHomologyCrossRelPair X Y A ∅ (ModuleCat.of k k) (ModuleCat.of k k) p q n h
          (a ⊗ₜ b))) = 0 := by
  have key : singularHomologyCrossRelPair X Y A ∅ (ModuleCat.of k k) (ModuleCat.of k k) p q n h ≫
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' (∅ : Set Y))).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom n ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))
        (ModuleCat.of k k) n = 0 := by
    -- The coefficients `k ⊗ k` and `𝟙_ ⊗ 𝟙_` of the two maps agree only up to unfolding, so the
    -- change of coefficients is moved past the map of pairs with `erw`.
    erw [← TopPair.singularHomologyMap_singularHomologyCoefficientMap
      (R := ModuleCat.of k k ⊗ ModuleCat.of k k) (λ_ (𝟙_ (ModuleCat.{u} k))).hom
      (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))]
    rw [reassoc_of% (singularHomologyCrossRelPair_comp_singularHomologyMap_fst_eq_zero X Y A
      (ModuleCat.of k k) (ModuleCat.of k k) h hq), zero_comp]
  exact (ConcreteCategory.congr_hom key (a ⊗ₜ b)).trans (LinearMap.zero_apply _)

/-- **The projection inverts the cross product with the class of a point.** With coefficients in
a commutative ring `k`, the cross product `c × [y] ∈ Hₘ(X × Y, A × Y ∪ X × ∅; k)` of a class
`c ∈ Hₘ(X, A; k)` with the class of a point `y` of `Y`, read through the unitor `k ⊗ k ≅ k`, is
sent back to `c` by the map of pairs induced by the projection to `X`. -/
theorem singularHomologyMap_fst_singularHomologyCrossRelPair_singularHomology₀Section (m : ℕ)
    (y : Y) (c : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) m : ModuleCat.{u} k)) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))
        (ModuleCat.of k k) m
      ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' (∅ : Set Y))).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom m
        (singularHomologyCrossRelPair X Y A ∅ (ModuleCat.of k k) (ModuleCat.of k k) m 0 m
          (add_zero m) (c ⊗ₜ (TopPair.ofSubset (∅ : Set Y)).singularHomologyπ (ModuleCat.of k k) 0
            (TauCeti.singularHomology₀Section (ModuleCat.of k k) y 1)))) = c := by
  let M := (TopPair.ofSubset A).singularHomology (ModuleCat.of k k) m
  let s := TauCeti.singularHomology₀Section (ModuleCat.of k k) y
  let π₀ := (TopPair.ofSubset (∅ : Set Y)).singularHomologyπ (ModuleCat.of k k) 0
  have hrel : singularHomologyCrossRel X Y A (ModuleCat.of k k) (ModuleCat.of k k) m 0 m
      (add_zero m) ≫ TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 _) fun _ hz ↦ Or.inl hz :
          TopPair.ofSubset (fst X Y ⁻¹' A) ⟶ TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' ∅))
        (ModuleCat.of k k ⊗ ModuleCat.of k k) m =
      M ◁ π₀ ≫ singularHomologyCrossRelPair X Y A ∅ (ModuleCat.of k k) (ModuleCat.of k k) m 0 m
        (add_zero m) := by
    rw [singularHomologyCrossRel_comp_singularHomologyMap, ← singularHomologyCrossRelPair_def,
      id_tensorHom]
  have hpt : (ρ_ M).inv ≫ M ◁ s ≫
      singularHomologyCrossRel X Y A (ModuleCat.of k k) (ModuleCat.of k k) m 0 m (add_zero m) =
      (TopPair.ofSubset A).singularHomologyCoefficientMap
          ((ρ_ (ModuleCat.of k k)).inv ≫ ModuleCat.of k k ◁ 𝟙 (𝟙_ (ModuleCat.{u} k))) m ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y))) (fun _ h ↦ h))
          (ModuleCat.of k k ⊗ ModuleCat.of k k) m := by
    have := singularHomology₀Section_singularHomologyCrossRel X Y A (ModuleCat.of k k)
      (ModuleCat.of k k) m y (𝟙 _)
    rwa [Category.id_comp] at this
  have hid : (TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y))) (fun _ h ↦ h) ≫
      (TopPair.ofSubsetMap (𝟙 _) fun _ hz ↦ Or.inl hz : TopPair.ofSubset (fst X Y ⁻¹' A) ⟶
        TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' ∅))) ≫
      TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A) =
      𝟙 _ := by
    have h₁ : TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y))) (fun _ h ↦ h) ≫
        (TopPair.ofSubsetMap (𝟙 _) fun _ hz ↦ Or.inl hz : TopPair.ofSubset (fst X Y ⁻¹' A) ⟶
          TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' ∅)) =
        (TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y)))
          (fun _ h ↦ Or.inl h) : TopPair.ofSubset A ⟶
            TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' ∅)) :=
      TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)
    have h₂ : (TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y)))
          (fun _ h ↦ Or.inl h) : TopPair.ofSubset A ⟶
            TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' ∅)) ≫
        TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A) =
        𝟙 _ :=
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (fun _ h ↦ h) (lift_fst _ _)).trans
        (TopPair.ofSubsetMap_id _)
    rw [h₁, h₂]
  have key : (ρ_ M).inv ≫ M ◁ s ≫ (M ◁ π₀ ≫
      singularHomologyCrossRelPair X Y A ∅ (ModuleCat.of k k) (ModuleCat.of k k) m 0 m
        (add_zero m)) ≫
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' (∅ : Set Y))).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom m ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))
        (ModuleCat.of k k) m = 𝟙 M := by
    -- The classes of `Y` enter `hrel` as the homology of its singular simplicial set and the goal
    -- through the singular homology functor, which agree only up to unfolding; hence `erw`, here
    -- and for the coefficients `k ⊗ k` and `𝟙_ ⊗ 𝟙_` below.
    erw [← hrel]
    rw [Category.assoc, reassoc_of% hpt]
    erw [← TopPair.singularHomologyMap_singularHomologyCoefficientMap
      (R := ModuleCat.of k k ⊗ ModuleCat.of k k) (λ_ (𝟙_ (ModuleCat.{u} k))).hom
      (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))]
    rw [← TopPair.singularHomologyMap_comp_assoc, ← TopPair.singularHomologyMap_comp_assoc, hid,
      TopPair.singularHomologyMap_id, Category.id_comp,
      ← TopPair.singularHomologyCoefficientMap_comp, whiskerLeft_id, Category.comp_id,
      unitors_equal]
    exact (congrArg (TopPair.singularHomologyCoefficientMap · _ m) (Iso.inv_hom_id _)).trans
      (TopPair.singularHomologyCoefficientMap_id _ _)
  exact ConcreteCategory.congr_hom key c

/-- **Naturality of the cross product of pairs, on elements.** With coefficients in a commutative
ring `k` and the cross product of pairs read through the unitor `k ⊗ k ≅ k`, for maps of pairs
`f : (X, A) ⟶ (X', A')` and `g : (Y, B) ⟶ (Y', B')`, `a ∈ Hᵢ(X, A; k)` and `b ∈ Hⱼ(Y, B; k)`,
the map of pairs induced by `f × g` sends `a × b` to `f_* a × g_* b`. -/
theorem singularHomologyMap_tensorHom_singularHomologyCrossRelPair {X Y X' Y' : TopCat.{u}}
    {A : Set X} {B : Set Y} {A' : Set X'} {B' : Set Y'}
    (f : X ⟶ X') (hf : Set.MapsTo f A A') (g : Y ⟶ Y') (hg : Set.MapsTo g B B') {i j n : ℕ}
    (hij : i + j = n)
    (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) i : ModuleCat.{u} k))
    (b : ((TopPair.ofSubset B).singularHomology (ModuleCat.of k k) j : ModuleCat.{u} k)) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (f ⊗ₘ g)
        (mapsTo_tensorHom_preimage_union f g hf hg)) (ModuleCat.of k k) n
      ((TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' B)).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom n
        (singularHomologyCrossRelPair X Y A B (ModuleCat.of k k) (ModuleCat.of k k) i j n hij
          (a ⊗ₜ b))) =
      (TopPair.ofSubset (fst X' Y' ⁻¹' A' ∪ snd X' Y' ⁻¹' B')).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom n
        (singularHomologyCrossRelPair X' Y' A' B' (ModuleCat.of k k) (ModuleCat.of k k) i j n hij
          (TopPair.singularHomologyMap (TopPair.ofSubsetMap f hf) (ModuleCat.of k k) i a ⊗ₜ
            TopPair.singularHomologyMap (TopPair.ofSubsetMap g hg) (ModuleCat.of k k) j b)) := by
  have key := singularHomologyCrossRelPair_naturality X Y A B (ModuleCat.of k k)
    (ModuleCat.of k k) i j n hij f hf g hg =≫
      (TopPair.ofSubset (fst X' Y' ⁻¹' A' ∪ snd X' Y' ⁻¹' B')).singularHomologyCoefficientMap
        (λ_ (𝟙_ (ModuleCat.{u} k))).hom n
  simp only [Category.assoc] at key
  -- The coefficients `k ⊗ k` and `𝟙_ ⊗ 𝟙_` of the two maps agree only up to unfolding, so the
  -- change of coefficients is moved past the map of pairs with `erw`.
  erw [TopPair.singularHomologyMap_singularHomologyCoefficientMap
    (R := ModuleCat.of k k ⊗ ModuleCat.of k k) (λ_ (𝟙_ (ModuleCat.{u} k))).hom] at key
  exact (ConcreteCategory.congr_hom key (a ⊗ₜ b)).symm

end TopCat
