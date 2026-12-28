/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePoint
import TauCeti.AlgebraicTopology.Singular.Contractible
import SymplecticGeometry.AlgebraicTopology.Singular.Empty

/-!
# The projection of a product of pairs to its first factor

For a pair `(X, A)` and a space `Y`, the projection `X × Y ⟶ X` is a map of pairs
`(X × Y, A × Y ∪ X × ∅) ⟶ (X, A)` (`TopCat.mapsTo_fst_preimage_union_snd_preimage_empty`). This
file computes it on cross products of pairs (`TopCat.singularHomologyCrossRelPair`), and with
coefficients in a commutative ring `k` on their bilinear form
(`TopCat.singularHomologyCrossRelPairBilinear`), and shows that it is an isomorphism in degree `0`
when `Y` is path-connected.

## Main results

* `TopCat.singularHomologyCrossRelPair_comp_singularHomologyMap_fst_eq_zero` and its form with
  coefficients in a commutative ring `k`,
  `TopCat.singularHomologyMap_fst_singularHomologyCrossRelPairBilinear_eq_zero`: the projection
  kills the cross products `a × b` with `b` of positive degree, since it factors through
  `X × pt`.
* `TopCat.singularHomologyMap_fst_singularHomologyCrossRelPairBilinear_singularHomology₀Section`:
  it sends `c × [y]`, for the class `[y]` of a point `y` of `Y`, back to `c`.
* `TopCat.isIso_singularHomologyMap_fst_zero`: for a path-connected `Y`, the projection induces
  an isomorphism `H₀(X × Y, A × Y ∪ X × ∅) ≅ H₀(X, A)`, with any coefficients. Its inverse comes
  from the section `x ↦ (x, y)` (`TopCat.ofSubsetMap_lift_const_comp_ofSubsetMap_fst`): on the
  absolute `H₀(X × Y)` the composite `(x, v) ↦ (x, y)` is the identity, since `(x, v)` and `(x, y)`
  are joined by a path, and the absolute `H₀` maps onto the relative one.

The first two are versions for pairs of Tau Ceti's
`TopCat.singularHomologyMap_fst_singularHomologyCrossBilinear_eq_zero`
(`TauCeti/AlgebraicTopology/Singular/ModuleChains/HomologyCross.lean`), which treats the absolute
cross product. The third is computed from
`TopCat.singularHomology₀Section_singularHomologyCrossRel`
(`SymplecticGeometry/AlgebraicTopology/Singular/Kunneth/RelativePoint.lean`) and Tau Ceti's
`TopCat.singularHomologyCrossRel_comp_singularHomologyMap`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product; Section 2.1 (zeroth homology, and relative homology).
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

/-- For a point `y` of `Y`, the map `x ↦ (x, y)` from `X` to `X × Y` maps `A` into
`A × Y ∪ X × ∅`. -/
theorem mapsTo_lift_const_preimage_union_snd_preimage_empty (y : Y) :
    Set.MapsTo (lift (𝟙 X) (ofHom (ContinuousMap.const X y))) A
      (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' (∅ : Set Y)) :=
  fun _ h ↦ Or.inl h

/-- For a point `y` of `Y`, the map of pairs `(X, A) ⟶ (X × Y, A × Y ∪ X × ∅)` given by
`x ↦ (x, y)` is a section of the projection to `X`. -/
theorem ofSubsetMap_lift_const_comp_ofSubsetMap_fst (y : Y) :
    TopPair.ofSubsetMap _ (mapsTo_lift_const_preimage_union_snd_preimage_empty X Y A y) ≫
      TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A) = 𝟙 _ :=
  (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ (fun _ h ↦ h) (lift_fst _ _)).trans
    (TopPair.ofSubsetMap_id _)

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
  have hz : IsZero ((TopPair.ofSubset (∅ : Set (of PUnit.{u + 1}))).singularHomology S q) :=
    TopPair.isZero_singularHomology_ofSubset_empty S
      (TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace S (of PUnit.{u + 1}) hq)
  have hfac : TopPair.ofSubsetMap (𝟙 X ⊗ₘ t)
      (mapsTo_tensorHom_preimage_union (𝟙 X) t (fun _ h ↦ h) (fun _ h ↦ h)) ≫
      TopPair.ofSubsetMap (fst X (of PUnit.{u + 1}))
        (mapsTo_fst_preimage_union_snd_preimage_empty X (of PUnit.{u + 1}) A) =
      TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A) :=
    TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by simp)
  rw [← hfac, TopPair.singularHomologyMap_comp, ← reassoc_of% hnat,
    hz.eq_of_tgt (TopPair.singularHomologyMap _ S q) 0, MonoidalPreadditive.tensor_zero, zero_comp]

/-- **The projection kills the cross products with classes of positive degree**, with
coefficients in a commutative ring `k`: for `q ≠ 0`, `a ∈ Hₚ(X, A; k)` and `b ∈ H_q(Y, ∅; k)`, the
map of pairs induced by the projection to `X` sends the bilinear cross product
`a × b ∈ Hₙ(X × Y, A × Y ∪ X × ∅; k)` to `0`. -/
theorem singularHomologyMap_fst_singularHomologyCrossRelPairBilinear_eq_zero {p q n : ℕ}
    (h : p + q = n) (hq : q ≠ 0)
    (a : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) p : ModuleCat.{u} k))
    (b : ((TopPair.ofSubset (∅ : Set Y)).singularHomology (ModuleCat.of k k) q :
      ModuleCat.{u} k)) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))
        (ModuleCat.of k k) n (singularHomologyCrossRelPairBilinear k X Y A ∅ p q n h a b) = 0 := by
  have key := singularHomologyCrossRelPair_comp_singularHomologyMap_fst_eq_zero X Y A
    (𝟙_ (ModuleCat.{u} k)) (𝟙_ _) h hq =≫
      (TopPair.ofSubset A).singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{u} k))).hom n
  rw [Category.assoc, TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    zero_comp] at key
  rw [singularHomologyCrossRelPairBilinear_apply]
  exact (ConcreteCategory.congr_hom key (a ⊗ₜ b)).trans (LinearMap.zero_apply _)

/-- **The projection inverts the cross product with the class of a point.** With coefficients in
a commutative ring `k`, the bilinear cross product `c × [y] ∈ Hₘ(X × Y, A × Y ∪ X × ∅; k)` of a
class `c ∈ Hₘ(X, A; k)` with the class of a point `y` of `Y` is sent back to `c` by the map of
pairs induced by the projection to `X`. -/
theorem singularHomologyMap_fst_singularHomologyCrossRelPairBilinear_singularHomology₀Section
    (m : ℕ) (y : Y)
    (c : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) m : ModuleCat.{u} k)) :
    TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))
        (ModuleCat.of k k) m
      (singularHomologyCrossRelPairBilinear k X Y A ∅ m 0 m (add_zero m) c
        ((TopPair.ofSubset (∅ : Set Y)).singularHomologyπ (ModuleCat.of k k) 0
          (TauCeti.singularHomology₀Section (ModuleCat.of k k) y 1))) = c := by
  let I := 𝟙_ (ModuleCat.{u} k)
  let M := (TopPair.ofSubset A).singularHomology I m
  let s := TauCeti.singularHomology₀Section I y
  let π₀ := (TopPair.ofSubset (∅ : Set Y)).singularHomologyπ I 0
  have hrel : singularHomologyCrossRel X Y A I I m 0 m (add_zero m) ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 _) fun _ hz ↦ Or.inl hz :
          TopPair.ofSubset (fst X Y ⁻¹' A) ⟶ TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' ∅))
        (I ⊗ I) m =
      M ◁ π₀ ≫ singularHomologyCrossRelPair X Y A ∅ I I m 0 m (add_zero m) := by
    rw [singularHomologyCrossRel_comp_singularHomologyMap, ← singularHomologyCrossRelPair_def,
      id_tensorHom]
  have hpt : (ρ_ M).inv ≫ M ◁ s ≫ singularHomologyCrossRel X Y A I I m 0 m (add_zero m) =
      (TopPair.ofSubset A).singularHomologyCoefficientMap ((ρ_ I).inv ≫ I ◁ 𝟙 I) m ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y))) (fun _ h ↦ h))
          (I ⊗ I) m := by
    have := singularHomology₀Section_singularHomologyCrossRel X Y A I I m y (𝟙 _)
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
      ofSubsetMap_lift_const_comp_ofSubsetMap_fst X Y A y
    rw [h₁, h₂]
  have key : (ρ_ M).inv ≫ M ◁ s ≫ (M ◁ π₀ ≫
      singularHomologyCrossRelPair X Y A ∅ I I m 0 m (add_zero m)) ≫
      (TopPair.ofSubset (fst X Y ⁻¹' A ∪ snd X Y ⁻¹' (∅ : Set Y))).singularHomologyCoefficientMap
        (λ_ I).hom m ≫
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X Y) (mapsTo_fst_preimage_union_snd_preimage_empty X Y A))
        I m = 𝟙 M := by
    -- The classes of `Y` enter `hrel` as the homology of its singular simplicial set and the goal
    -- through the singular homology functor, which agree only up to unfolding; hence `erw`.
    erw [← hrel]
    rw [Category.assoc, reassoc_of% hpt,
      ← TopPair.singularHomologyMap_singularHomologyCoefficientMap,
      ← TopPair.singularHomologyMap_comp_assoc, ← TopPair.singularHomologyMap_comp_assoc, hid,
      TopPair.singularHomologyMap_id, Category.id_comp,
      ← TopPair.singularHomologyCoefficientMap_comp, whiskerLeft_id, Category.comp_id,
      unitors_equal, Iso.inv_hom_id, TopPair.singularHomologyCoefficientMap_id]
  rw [singularHomologyCrossRelPairBilinear_apply]
  exact ConcreteCategory.congr_hom key c


section DegreeZero

variable {C : Type*} [Category C] [HasCoproducts.{u} C] [Preadditive C] [CategoryWithHomology C]
  (M : C)

/-- **The projection is an isomorphism on `H₀` when the second factor is path-connected.** For a
pair `(X, A)`, a nonempty path-connected space `Y` and coefficients `M`, the map of pairs
`H₀(X × Y, A × Y ∪ X × ∅; M) ⟶ H₀(X, A; M)` induced by the projection to `X` is an
isomorphism. Its inverse is induced by `x ↦ (x, y)` for any point `y` of `Y`. -/
theorem isIso_singularHomologyMap_fst_zero [PathConnectedSpace Y] :
    IsIso (TopPair.singularHomologyMap (TopPair.ofSubsetMap (fst X Y)
      (mapsTo_fst_preimage_union_snd_preimage_empty X Y A)) M 0) := by
  obtain ⟨y⟩ : Nonempty Y := inferInstance
  -- On absolute `H₀`, the map `(x, v) ↦ (x, y)` is the identity: `(x, y)` and `(x, v)` are
  -- joined by a path in `{x} × Y`.
  have habs : SSet.homologyMap
      (toSSet.map (fst X Y ≫ lift (𝟙 X) (ofHom (ContinuousMap.const X y)))) M 0 = 𝟙 _ :=
    -- `TauCeti.singularHomology₀_hom_ext` is stated on `singularHomologyFunctor`, whose maps are
    -- these homology maps by definition (`TauCeti.singularHomologyFunctor_obj_map`).
    TauCeti.singularHomology₀_hom_ext M fun z ↦ by
      refine ((TauCeti.singularHomology₀Section_naturality M _ z).trans
        (TauCeti.singularHomology₀Section_eq_of_joined M ?_)).trans (Category.comp_id _).symm
      -- The points of `X ⊗ Y` are the pairs of `X × Y`.
      obtain ⟨x, v⟩ := z
      exact (PathConnectedSpace.joined y v).map (f := fun w : Y ↦ ((x, w) : X × Y)) (by fun_prop)
  refine ⟨TopPair.singularHomologyMap (TopPair.ofSubsetMap _
    (mapsTo_lift_const_preimage_union_snd_preimage_empty X Y A y)) M 0, ?_, ?_⟩
  · rw [← TopPair.singularHomologyMap_comp, ← cancel_epi (TopPair.singularHomologyπ _ M 0),
      ← TopPair.singularHomologyπ_naturality, TopPair.Hom.fst_comp, TopPair.ofSubsetMap_fst,
      TopPair.ofSubsetMap_fst, habs]
    -- `habs` is stated on the homology of `toSSet.obj (X ⊗ Y)`, which is the source of
    -- `singularHomologyπ` written another way, so `Category.id_comp` applies only up to unfolding.
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · rw [← TopPair.singularHomologyMap_comp, ofSubsetMap_lift_const_comp_ofSubsetMap_fst,
      TopPair.singularHomologyMap_id]

end DegreeZero

end TopCat
