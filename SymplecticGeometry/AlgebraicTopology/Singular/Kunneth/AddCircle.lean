/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Projective
public import SymplecticGeometry.AlgebraicTopology.Singular.Circle.AddCircle
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePoint
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.Empty

/-!
# The homology of a pair times the circle

For a pair `(X, A)`, the circle `S = ℝ / pℤ` (`AddCircle p`, `p ≠ 0`) and coefficients in a
commutative ring `k`, this file describes the relative homology
`Hₙ₊₁(X × S, A × S ∪ X × ∅; k)` through cross products of pairs
(`TopCat.singularHomologyCrossRelPair`), read through the unitor `k ⊗ k ≅ k`. With `k = ULift ℤ`
and `p = 1` these are the coefficients of the orientation modules and the model circle.

## Main results

* `TopCat.exists_eq_singularHomologyCrossRelPair_addCircle`: every class of
  `Hₙ₊₁(X × S, A × S ∪ X × ∅; k)` is `c₀ × [x₀] + c₁ × g`, for `c₀ ∈ Hₙ₊₁(X, A; k)`,
  `c₁ ∈ Hₙ(X, A; k)`, the class `[x₀]` of a point of `S` and the generator
  `g = AddCircle.singularHomologyGenerator p k` of `H₁(S; k)`.
* `TopCat.exists_eq_singularHomologyCrossRelPair_singularHomologyGenerator_iff`: such a class is
  `c₁ × g` exactly when the projection to `X` sends it to `0`.

Along the way, for any space `Y` in place of `S`:

* `TopCat.singularHomologyCrossRelPair_comp_singularHomologyMap_fst_eq_zero` and its form with
  coefficients in `k`, `TopCat.singularHomologyMap_fst_singularHomologyCrossRelPair_eq_zero`: the
  projection to `X` kills the cross products `a × b` with `b` of positive degree, since the
  projection factors through `X × pt`;
* `TopCat.singularHomologyMap_fst_singularHomologyCrossRelPair_singularHomology₀Section`: it
  sends `c × [y]` back to `c`.

The decomposition comes from the Künneth theorem for a pair times a space with projective
homology (`TopCat.isIso_singularHomologyKunnethRelPair_empty_of_projective`) and the homology of
the circle (`SymplecticGeometry/AlgebraicTopology/Singular/Circle/AddCircle.lean`): only the
summands of degrees `(n + 1, 0)` and `(n, 1)` survive. Through the Künneth map, a submodule that
contains every cross product of pairs is everything
(`TopCat.eq_top_of_forall_singularHomologyCrossRelPair_mem`, in
`SymplecticGeometry/AlgebraicTopology/Singular/Kunneth/Projective.lean`). The proofs adapt
those of Tau Ceti's `TopCat.surjective_singularHomologySphereProdMap` and
`TopCat.mem_range_singularHomologyCrossBilinear_singularHomologyTopCatSphereGenerator_iff`
(`TauCeti/AlgebraicTopology/Singular/Kunneth/Sphere.lean`), which treat the absolute homology
of `Sᵈ⁺¹ × B`, to a pair times the circle; the cross product with the class of a point is
computed from `TopCat.singularHomology₀Section_singularHomologyCrossRel`
(`SymplecticGeometry/AlgebraicTopology/Singular/Kunneth/RelativePoint.lean`).

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the Künneth
  formula (Theorem 3B.6) and its relative form.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicTopology

universe u

namespace TopCat

section Projection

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

end Projection
section AddCircle

variable {k : Type} [CommRing k] (X : TopCat.{0}) (A : Set X) (p : ℝ) [NeZero p]

/-- The Künneth map of the pair `(X, A)` and the circle `ℝ / pℤ`, with coefficients in a
commutative ring `k`, is an isomorphism: the homology of the circle is free. -/
instance isIso_singularHomologyKunnethRelPair_addCircle (n : ℕ) :
    IsIso (singularHomologyKunnethRelPair X (of (AddCircle p)) A ∅ (ModuleCat.of k k)
      (ModuleCat.of k k) n) :=
  have (q : ℕ) : Projective (((singularHomologyFunctor (ModuleCat.{0} k) q).obj
      (ModuleCat.of k k)).obj (of (AddCircle p))) :=
    ModuleCat.projective_of_categoryTheory_projective _
  isIso_singularHomologyKunnethRelPair_empty_of_projective X _ A _ _ n

/-- **The homology of `(X, A) × (ℝ / pℤ)` in positive degrees.** With coefficients in a
commutative ring `k`, every class `y ∈ Hₙ₊₁(X × S, A × S ∪ X × ∅; k)`, for the circle
`S = ℝ / pℤ`, is `c₀ × [x₀] + c₁ × g` for some `c₀ ∈ Hₙ₊₁(X, A; k)` and `c₁ ∈ Hₙ(X, A; k)`,
where `[x₀]` is the class of a point `x₀` of `S`, `g` the generator
`AddCircle.singularHomologyGenerator p k` of `H₁(S; k)`, and the cross products of pairs are read
through the unitor `k ⊗ k ≅ k`. -/
theorem exists_eq_singularHomologyCrossRelPair_addCircle (x₀ : AddCircle p) (n : ℕ)
    (y : ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
      snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomology
        (ModuleCat.of k k) (n + 1) : ModuleCat.{0} k)) :
    ∃ (c₀ : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) (n + 1) : ModuleCat.{0} k))
      (c₁ : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) n : ModuleCat.{0} k)),
      y = (TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
          snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomologyCoefficientMap
            (λ_ (𝟙_ (ModuleCat.{0} k))).hom (n + 1)
          (singularHomologyCrossRelPair X (of (AddCircle p)) A ∅ (ModuleCat.of k k)
            (ModuleCat.of k k) (n + 1) 0 (n + 1) rfl
            (c₀ ⊗ₜ (TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
              (ModuleCat.of k k) 0 (TauCeti.singularHomology₀Section (ModuleCat.of k k) x₀ 1))) +
        (TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
          snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomologyCoefficientMap
            (λ_ (𝟙_ (ModuleCat.{0} k))).hom (n + 1)
          (singularHomologyCrossRelPair X (of (AddCircle p)) A ∅ (ModuleCat.of k k)
            (ModuleCat.of k k) n 1 (n + 1) rfl
            (c₁ ⊗ₜ (TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
              (ModuleCat.of k k) 1 (AddCircle.singularHomologyGenerator p k))) := by
  let S := of (AddCircle p)
  let R := ModuleCat.of k k
  let P := TopPair.ofSubset (fst X S ⁻¹' A ∪ snd X S ⁻¹' (∅ : Set S))
  let μ := P.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{0} k))).hom (n + 1)
  have : IsEmpty (TopPair.ofSubset (∅ : Set S)).snd := inferInstanceAs (IsEmpty (∅ : Set S))
  -- The classes of the form `c₀ × [x₀] + c₁ × g`, before the unitor is applied.
  let L : Submodule k ((P.singularHomology (R ⊗ R) (n + 1) : ModuleCat.{0} k)) :=
    (LinearMap.range (LinearMap.coprod
      (μ.hom ∘ₗ (singularHomologyCrossRelPair X S A ∅ R R (n + 1) 0 (n + 1) rfl).hom ∘ₗ
        (TensorProduct.mk k _ _).flip ((TopPair.ofSubset (∅ : Set S)).singularHomologyπ R 0
          (TauCeti.singularHomology₀Section R x₀ 1)))
      (μ.hom ∘ₗ (singularHomologyCrossRelPair X S A ∅ R R n 1 (n + 1) rfl).hom ∘ₗ
        (TensorProduct.mk k _ _).flip ((TopPair.ofSubset (∅ : Set S)).singularHomologyπ R 1
          (AddCircle.singularHomologyGenerator p k))))).comap μ.hom
  have hL : L = ⊤ := by
    refine eq_top_of_forall_singularHomologyCrossRelPair_mem X S A ∅ R R (n + 1) L
      fun i j h a b ↦ ?_
    obtain ⟨b, rfl⟩ : ∃ b' : (((singularHomologyFunctor (ModuleCat.{0} k) j).obj R).obj S :
        ModuleCat.{0} k), (TopPair.ofSubset (∅ : Set S)).singularHomologyπ R j b' = b :=
      (asIso ((TopPair.ofSubset (∅ : Set S)).singularHomologyπ R j)).toLinearEquiv.surjective b
    rcases j with _ | _ | j
    · obtain rfl : i = n + 1 := by omega
      have hb : (TopPair.ofSubset (∅ : Set S)).singularHomologyπ R 0 b =
          S.singularHomology₀ε R b • (TopPair.ofSubset (∅ : Set S)).singularHomologyπ R 0
            (TauCeti.singularHomology₀Section R x₀ 1) := by
        conv_lhs => rw [TauCeti.singularHomology₀_eq_smul_singularHomology₀Section x₀ b]
        exact map_smul _ _ _
      refine ⟨(S.singularHomology₀ε R b • a, 0), ?_⟩
      rw [hb, TensorProduct.tmul_smul, LinearMap.coprod_apply,
        map_zero, add_zero]
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        TensorProduct.smul_tmul']
    · obtain rfl : i = n := by omega
      have hb : (TopPair.ofSubset (∅ : Set S)).singularHomologyπ R 1 b =
          AddCircle.singularHomologyGeneratorCoord p k b •
            (TopPair.ofSubset (∅ : Set S)).singularHomologyπ R 1
              (AddCircle.singularHomologyGenerator p k) := by
        conv_lhs =>
          rw [AddCircle.eq_singularHomologyGeneratorCoord_smul_singularHomologyGenerator p k b]
        exact map_smul _ _ _
      refine ⟨(0, AddCircle.singularHomologyGeneratorCoord p k b • a), ?_⟩
      rw [hb, TensorProduct.tmul_smul, LinearMap.coprod_apply,
        map_zero, zero_add]
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply,
        TensorProduct.smul_tmul']
    · -- `H_q(S, ∅; k)` vanishes for `q ≥ 2`, as `H_q(S; k)` does.
      have := ModuleCat.subsingleton_of_isZero
        ((AddCircle.isZero_singularHomology_of_two_le p R (q := j + 2) (by omega)).of_iso
          (asIso ((TopPair.ofSubset (∅ : Set S)).singularHomologyπ R (j + 2))).symm)
      rw [Subsingleton.elim ((TopPair.ofSubset (∅ : Set S)).singularHomologyπ R (j + 2) b) 0,
        TensorProduct.tmul_zero, map_zero]
      exact L.zero_mem
  -- The unitor is an isomorphism, so `y` is the image of a class of `L`.
  have hy : P.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{0} k))).inv (n + 1) y ∈ L :=
    hL ▸ Submodule.mem_top
  obtain ⟨⟨c₀, c₁⟩, hc⟩ := hy
  refine ⟨c₀, c₁, ?_⟩
  have hμ : μ (P.singularHomologyCoefficientMap (λ_ (𝟙_ (ModuleCat.{0} k))).inv (n + 1) y) = y :=
    ConcreteCategory.congr_hom
      (TopPair.singularHomologyCoefficientMap_inv_hom_id P (λ_ (𝟙_ (ModuleCat.{0} k))) (n + 1)) y
  rw [← hμ, ← hc, LinearMap.coprod_apply]
  simp only [LinearMap.comp_apply, LinearMap.flip_apply, TensorProduct.mk_apply]
  -- The two sides differ only in how the morphisms of `ModuleCat` are applied, through
  -- `ModuleCat.Hom.hom` or through `ConcreteCategory.hom`, which agree by definition.
  rfl

/-- **The classes of `(X, A) × (ℝ / pℤ)` killed by the projection are cross products with the
generator.** With coefficients in a commutative ring `k`, a class
`y ∈ Hₙ₊₁(X × S, A × S ∪ X × ∅; k)`, for the circle `S = ℝ / pℤ`, is `c₁ × g` for some
`c₁ ∈ Hₙ(X, A; k)`, where `g` is the generator `AddCircle.singularHomologyGenerator p k` of
`H₁(S; k)` and the cross product of pairs is read through the unitor `k ⊗ k ≅ k`, if and only if
the map of pairs induced by the projection to `X` sends `y` to `0`. -/
theorem exists_eq_singularHomologyCrossRelPair_singularHomologyGenerator_iff (n : ℕ)
    (y : ((TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
      snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomology
        (ModuleCat.of k k) (n + 1) : ModuleCat.{0} k)) :
    (∃ c₁ : ((TopPair.ofSubset A).singularHomology (ModuleCat.of k k) n : ModuleCat.{0} k),
      y = (TopPair.ofSubset (fst X (of (AddCircle p)) ⁻¹' A ∪
          snd X (of (AddCircle p)) ⁻¹' (∅ : Set (of (AddCircle p))))).singularHomologyCoefficientMap
            (λ_ (𝟙_ (ModuleCat.{0} k))).hom (n + 1)
          (singularHomologyCrossRelPair X (of (AddCircle p)) A ∅ (ModuleCat.of k k)
            (ModuleCat.of k k) n 1 (n + 1) rfl
            (c₁ ⊗ₜ (TopPair.ofSubset (∅ : Set (of (AddCircle p)))).singularHomologyπ
              (ModuleCat.of k k) 1 (AddCircle.singularHomologyGenerator p k)))) ↔
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (fst X (of (AddCircle p)))
          (mapsTo_fst_preimage_union_snd_preimage_empty X (of (AddCircle p)) A))
        (ModuleCat.of k k) (n + 1) y = 0 := by
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨c₁, rfl⟩
    exact singularHomologyMap_fst_singularHomologyCrossRelPair_eq_zero X _ A rfl one_ne_zero _ _
  · obtain ⟨c₀, c₁, rfl⟩ := exists_eq_singularHomologyCrossRelPair_addCircle X A p 0 n y
    rw [map_add, singularHomologyMap_fst_singularHomologyCrossRelPair_singularHomology₀Section,
      singularHomologyMap_fst_singularHomologyCrossRelPair_eq_zero X _ A rfl one_ne_zero,
      add_zero] at hy
    subst hy
    exact ⟨c₁, by rw [TensorProduct.zero_tmul, map_zero, map_zero, zero_add]⟩

end AddCircle

end TopCat
