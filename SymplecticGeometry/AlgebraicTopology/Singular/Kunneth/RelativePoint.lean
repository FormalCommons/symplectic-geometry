/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Kunneth.Relative
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import SymplecticGeometry.AlgebraicTopology.Singular.CrossProduct
import SymplecticGeometry.AlgebraicTopology.Singular.PairMap
import SymplecticGeometry.Algebra.Category.ModuleCat.ULiftTensor
import SymplecticGeometry.Algebra.Group.ULift

/-!
# The relative cross product with the class of a point

For a pair `(X, B)`, a space `Y`, a point `y` of `Y` and a morphism `t : 𝟙_ C ⟶ S`, this file
computes the relative cross product (`TopCat.singularHomologyCrossRel`) of a class
`a ∈ Hₚ(X, B; R)` with the class `t[y] ∈ H₀(Y; S)` of `y` weighted by `t`: it is the image of `a`
under the coefficient map `R ≅ R ⊗ 𝟙_ C ⟶ R ⊗ S`, `r ↦ r ⊗ t`, followed by the map of pairs
`(X, B) ⟶ (X × Y, B × Y)`, `x ↦ (x, y)`
(`TopCat.singularHomology₀Section_singularHomologyCrossRel`). When a multiplication
`m : R ⊗ S ⟶ R` is applied afterwards and `t` is a right unit for it, the change of coefficients
cancels and only the map of pairs remains
(`TopCat.singularHomology₀Section_singularHomologyCrossRel_singularHomologyCoefficientMap`). Over
`ULift ℤ`, with `t = 1` and the product `ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ`, this is
`TopCat.singularHomologyCrossRel_singularHomology₀Section_one_uliftTensorSelfIso`.

On chains, the shuffle product with a singular vertex, followed by the projection to the first
factor, is a change of coefficients (`TopCat.rightUnitor_inv_whiskerLeft_shuffle_f_fst`, private
in Tau Ceti and copied into `SymplecticGeometry/AlgebraicTopology/Singular/CrossProduct.lean`);
the relative shuffle map is induced by the shuffle map, so the same holds for relative chains. The
proofs adapt that of `TopCat.singularHomology₀Section_singularHomologyCross` and of its private
step `TopCat.singularHomology₀Section_singularHomologyCross_map_fst`
(`TauCeti/AlgebraicTopology/Singular/CrossProduct.lean`, commit `ee9a02b7a0`), which treat the
absolute cross product, to the relative one.

## Main results

* `TopCat.singularHomology₀Section_singularHomologyCrossRel`: the relative cross product with the
  class of a point.
* `TopCat.singularHomology₀Section_singularHomologyCrossRel_singularHomologyCoefficientMap`: the
  same, with the coefficients multiplied back by a multiplication of which `t` is a right unit.
* `TopCat.singularHomologyCrossRel_singularHomology₀Section_one_uliftTensorSelfIso`: its form
  over `ULift ℤ`, with the coefficients multiplied back into `ULift ℤ`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the relative cross
  product.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory MonObj CartesianMonoidalCategory HomologicalComplex Limits
  AlgebraicTopology

universe w v u

namespace TopCat

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  (X Y : TopCat.{w}) (B : Set X) (R S : C)

/-- On relative chains, the relative shuffle product with a vertex `y`, weighted by `t`,
followed by the projection `(X × Y, B × Y) ⟶ (X, B)` is the coefficient map `r ↦ r ⊗ t`. -/
private theorem rightUnitor_inv_whiskerLeft_shuffleRel_f_fst (p : ℕ) (y : Y) (t : 𝟙_ C ⟶ S) :
    (ρ_ (((TopPair.ofSubset B).singularChainComplex R).X p)).inv ≫
        (((TopPair.ofSubset B).singularChainComplex R).X p ◁
          (t ≫ (toSSet.obj Y).ιChainComplex (toSSetObj₀Equiv.symm y))) ≫
        ιTensorObj ((TopPair.ofSubset B).singularChainComplex R) ((toSSet.obj Y).chainComplex S)
          p 0 p (add_zero p) ≫ (shuffleRel X Y B R S).f p ≫
          (TopPair.singularChainComplexMap
            (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ B)) (R ⊗ S)).f p =
      (((SSetPair.chainComplexFunctor C).map ((ρ_ R).inv ≫ R ◁ t)).app
        (TopPair.toSSetPair.obj (TopPair.ofSubset B))).f p := by
  refine (cancel_epi (((TopPair.ofSubset B).singularChainComplexπ R).f p)).1 ?_
  have h₁ := congrArg (fun φ ↦ φ.f p)
    (TopCat.singularChainComplexπ_tensorHom_id_shuffleRel X Y B R S)
  have h₂ := TopPair.singularChainComplexπFst_f_pair_naturality (R ⊗ S)
    (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ B)) p
  have h₃ := congrArg (fun φ ↦ φ.f p)
    (TopPair.singularChainComplexπ_coefficient_naturality (TopPair.ofSubset B)
      ((ρ_ R).inv ≫ R ◁ t))
  simp only [comp_f, TopPair.ofSubsetMap_fst] at h₁ h₂ h₃
  rw [TauCeti.singularChainComplexFunctor_map_app] at h₃
  have h₄ := ι_tensorHom ((TopPair.ofSubset B).singularChainComplexπ R)
    (𝟙 ((toSSet.obj Y).chainComplex S)) p 0 p (add_zero p)
  rw [id_f, tensorHom_id] at h₄
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, ← reassoc_of% h₄]
  -- `h₁`, `h₂` and `h₃` restated in degree `p`, with the tensor product of chain maps written as
  -- `HomologicalComplex.tensorHom` and the composites split, as in the goal; the chain complexes
  -- appear there in forms that agree with those of `h₁`, `h₂` and `h₃` only up to unfolding.
  have h₁' : (HomologicalComplex.tensorHom ((TopPair.ofSubset B).singularChainComplexπ R)
      (𝟙 ((toSSet.obj Y).chainComplex S))).f p ≫ (shuffleRel X Y B R S).f p =
      (shuffle X Y R S).f p ≫
        ((TopPair.ofSubset (fst X Y ⁻¹' B)).singularChainComplexπ (R ⊗ S)).f p := h₁
  rw [reassoc_of% h₁']
  refine Eq.trans (congrArg (fun φ ↦ _ ≫ _ ≫ _ ≫ φ)
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h₂.symm))) ?_
  have h₅ := (reassoc_of% (rightUnitor_inv_whiskerLeft_shuffle_f_fst X Y R S p y t))
    (((TopPair.ofSubset B).singularChainComplexπ (R ⊗ S)).f p)
  replace h₃ : (((SSet.chainComplexFunctor C).map ((ρ_ R).inv ≫ R ◁ t)).app (toSSet.obj X)).f p ≫
      ((TopPair.ofSubset B).singularChainComplexπ (R ⊗ S)).f p = _ := h₃
  exact h₅.trans h₃

variable (p : ℕ)
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorLeft (((TopPair.ofSubset B).singularChainComplex R).homology p))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).cycles 0))]
  [PreservesColimitsOfShape WalkingParallelPair
    (tensorRight (((toSSet.obj Y).chainComplex S).X ((ComplexShape.down ℕ).prev 0)))]

/-- The relative cross product with the class of a point, followed by the projection
`(X × Y, B × Y) ⟶ (X, B)`, is the coefficient map `r ↦ r ⊗ t`. -/
private theorem singularHomology₀Section_singularHomologyCrossRel_map_fst (y : Y) (t : 𝟙_ C ⟶ S) :
    (ρ_ _).inv ≫ (_ ◁ (t ≫ TauCeti.singularHomology₀Section S y)) ≫
        singularHomologyCrossRel X Y B R S p 0 p (add_zero p) ≫
          TopPair.singularHomologyMap
            (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ B)) (R ⊗ S) p =
      (TopPair.ofSubset B).singularHomologyCoefficientMap ((ρ_ R).inv ≫ R ◁ t) p := by
  have hi : cyclesCross ((TopPair.ofSubset B).singularChainComplex R)
      ((toSSet.obj Y).chainComplex S) p 0 p (add_zero p) ≫
      ((TopPair.ofSubset B).singularChainComplex R ⊗ (toSSet.obj Y).chainComplex S).iCycles p =
      (((TopPair.ofSubset B).singularChainComplex R).iCycles p ⊗ₘ
        ((toSSet.obj Y).chainComplex S).iCycles 0) ≫ ιTensorObj _ _ p 0 p (add_zero p) :=
    cyclesCross_iCycles _ _ p 0 p (add_zero p)
  have hcycles : (ρ_ (((TopPair.ofSubset B).singularChainComplex R).cycles p)).inv ≫
      (((TopPair.ofSubset B).singularChainComplex R).cycles p ◁
        (t ≫ ((toSSet.obj Y).chainComplex S).liftCycles
          ((toSSet.obj Y).ιChainComplex (toSSetObj₀Equiv.symm y)) 0 (by simp) (by simp))) ≫
      cyclesCross ((TopPair.ofSubset B).singularChainComplex R) ((toSSet.obj Y).chainComplex S)
        p 0 p (add_zero p) ≫
      cyclesMap (shuffleRel X Y B R S ≫ TopPair.singularChainComplexMap
        (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ B)) (R ⊗ S)) p =
      cyclesMap (((SSetPair.chainComplexFunctor C).map ((ρ_ R).inv ≫ R ◁ t)).app
        (TopPair.toSSetPair.obj (TopPair.ofSubset B))) p := by
    apply (cancel_mono (iCycles _ p)).1
    simp only [Category.assoc, cyclesMap_i]
    rw [reassoc_of% hi, whiskerLeft_comp_tensorHom_assoc, Category.assoc, liftCycles_i,
      rightUnitor_inv_comp_tensorHom_assoc, comp_f,
      rightUnitor_inv_whiskerLeft_shuffleRel_f_fst]
  -- The statement is proved for the homology objects of the relative singular chain complexes,
  -- which are the relative singular homology objects by definition, and read back through
  -- `singularHomologyCrossRel_def`.
  have key : (ρ_ (((TopPair.ofSubset B).singularChainComplex R).homology p)).inv ≫
      (((TopPair.ofSubset B).singularChainComplex R).homology p ◁
        (t ≫ SSet.ιHomology₀ S (toSSetObj₀Equiv.symm y))) ≫
      (homologyCross ((TopPair.ofSubset B).singularChainComplex R)
        ((toSSet.obj Y).chainComplex S) p 0 p (add_zero p) ≫
          homologyMap (shuffleRel X Y B R S) p) ≫
        homologyMap (TopPair.singularChainComplexMap
          (TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ B)) (R ⊗ S)) p =
      homologyMap (((SSetPair.chainComplexFunctor C).map ((ρ_ R).inv ≫ R ◁ t)).app
        (TopPair.toSSetPair.obj (TopPair.ofSubset B))) p := by
    apply (cancel_epi (((TopPair.ofSubset B).singularChainComplex R).homologyπ p)).1
    rw [Category.assoc, SSet.ιHomology₀_def, ← Category.assoc t,
      ← rightUnitor_inv_comp_tensorHom_assoc, ← whiskerLeft_comp_tensorHom_assoc,
      homologyπ_tensorHom_homologyCross_assoc]
    simp only [homologyπ_naturality_assoc, homologyπ_naturality]
    rw [← cyclesMap_comp_assoc, reassoc_of% hcycles]
  rw [singularHomologyCrossRel_def, TauCeti.singularHomology₀Section_def,
    TopPair.singularHomologyCoefficientMap_def]
  exact key

/-- **The relative cross product with the class of a point.** For a point `y` of `Y` and a
morphism `t : 𝟙_ C ⟶ S`, which selects a coefficient of `S`, the relative cross product `a × t[y]`
of a class `a ∈ Hₚ(X, B; R)` with the class of `y` weighted by `t` is the image of `a` under the
coefficient map `R ≅ R ⊗ 𝟙_ C ⟶ R ⊗ S`, `r ↦ r ⊗ t`, followed by the map of pairs
`(X, B) ⟶ (X × Y, B × Y)`, `x ↦ (x, y)`. -/
@[reassoc, elementwise]
theorem singularHomology₀Section_singularHomologyCrossRel (y : Y) (t : 𝟙_ C ⟶ S) :
    (ρ_ _).inv ≫ (_ ◁ (t ≫ TauCeti.singularHomology₀Section S y)) ≫
        singularHomologyCrossRel X Y B R S p 0 p (add_zero p) =
      (TopPair.ofSubset B).singularHomologyCoefficientMap ((ρ_ R).inv ≫ R ◁ t) p ≫
        TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y)))
            (fun _ h ↦ h)) (R ⊗ S) p := by
  let c : Y ⟶ Y := ofHom (ContinuousMap.const Y y)
  have hc : TauCeti.singularHomology₀Section S y =
      TauCeti.singularHomology₀Section S y ≫ ((singularHomologyFunctor C 0).obj S).map c :=
    (TauCeti.singularHomology₀Section_naturality S c y).symm
  have hpair : TopPair.ofSubsetMap (𝟙 X ⊗ₘ c)
      (mapsTo_tensorHom_preimage_fst (𝟙 X) c fun _ h ↦ h) =
      TopPair.ofSubsetMap (fst X Y) (Set.mapsTo_preimage _ B) ≫
        TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y)))
          (fun _ h ↦ h) :=
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _
      (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by ext; simp [c]))).symm
  have hnat := singularHomologyCrossRel_naturality X Y B R S p 0 p (add_zero p) (𝟙 X)
    (fun _ h ↦ h) c
  have hid : TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 X) fun _ h ↦ h) R p =
      𝟙 ((TopPair.ofSubset B).singularHomology R p) :=
    (congrArg (TopPair.singularHomologyMap · R p) (TopPair.ofSubsetMap_id _)).trans
      (TopPair.singularHomologyMap_id _ _ _)
  rw [hpair, TopPair.singularHomologyMap_comp, hid, id_tensorHom] at hnat
  rw [hc, ← Category.assoc t, whiskerLeft_comp_assoc]
  refine (congrArg (fun φ ↦ (ρ_ _).inv ≫ _ ≫ φ) hnat).trans ?_
  refine Eq.trans ?_ (congrArg (· ≫ _)
    (singularHomology₀Section_singularHomologyCrossRel_map_fst X Y B R S p y t))
  simp only [Category.assoc]

/-- **The relative cross product with the class of a point, for a multiplication with a unit.**
Let `m : R ⊗ S ⟶ R` multiply the coefficients `R` by those of `S`, and let `t : 𝟙_ C ⟶ S` be a
right unit for it, `r ⊗ t ↦ r`. The relative cross product `a × t[y]` of a class
`a ∈ Hₚ(X, B; R)` with the class of a point `y` of `Y` weighted by `t`, carried back to `R` by
`m`, is the image of `a` under the map of pairs `(X, B) ⟶ (X × Y, B × Y)`, `x ↦ (x, y)`. -/
@[reassoc]
theorem singularHomology₀Section_singularHomologyCrossRel_singularHomologyCoefficientMap
    (m : R ⊗ S ⟶ R) (t : 𝟙_ C ⟶ S) (hm : R ◁ t ≫ m = (ρ_ R).hom) (y : Y) :
    (ρ_ _).inv ≫ (_ ◁ (t ≫ TauCeti.singularHomology₀Section S y)) ≫
        singularHomologyCrossRel X Y B R S p 0 p (add_zero p) ≫
        (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomologyCoefficientMap m p =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y))) (fun _ h ↦ h)) R p := by
  rw [singularHomology₀Section_singularHomologyCrossRel_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    ← TopPair.singularHomologyCoefficientMap_comp_assoc, Category.assoc, hm, Iso.inv_hom_id,
    TopPair.singularHomologyCoefficientMap_id, Category.id_comp]

/-- **The relative cross product with the class of a point, over `ℤ`.** With coefficients
`ULift ℤ`, the relative cross product of a class `a ∈ Hₚ(X, B)` with the class of a point `y`
of `Y`, carried back to `ULift ℤ` by the product `ULift ℤ ⊗ ULift ℤ ≅ ULift ℤ`, is the image
of `a` under the map of pairs `(X, B) ⟶ (X × Y, B × Y)`, `x ↦ (x, y)`. -/
theorem singularHomologyCrossRel_singularHomology₀Section_one_uliftTensorSelfIso
    (X Y : TopCat.{0}) (B : Set X) (p : ℕ) (y : Y)
    (a : ((TopPair.ofSubset B).singularHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) p :
      ModuleCat.{0} ℤ)) :
    (TopPair.ofSubset (fst X Y ⁻¹' B)).singularHomologyCoefficientMap
        (ModuleCat.uliftTensorSelfIso ℤ).hom p
      (singularHomologyCrossRel X Y B (ModuleCat.of ℤ (ULift.{0} ℤ))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) p 0 p (add_zero p)
        (a ⊗ₜ TauCeti.singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) y 1)) =
      TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (lift (𝟙 X) (ofHom (ContinuousMap.const X y))) (fun _ h ↦ h))
        (ModuleCat.of ℤ (ULift.{0} ℤ)) p a := by
  -- The product of `ULift ℤ` is the multiplication of a monoid object, with unit `η`.
  have h := ConcreteCategory.congr_hom
    (singularHomology₀Section_singularHomologyCrossRel_singularHomologyCoefficientMap X Y B
      (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) p
      (ModuleCat.uliftTensorSelfIso ℤ).hom η[ModuleCat.of ℤ (ULift.{0} ℤ)]
      (ModuleCat.mul_ulift (R := ℤ) ▸ MonObj.mul_one _) y) a
  -- `ρ⁻¹` and the whiskering act on `a ⊗ 1` factorwise, and `η` sends `1` to `ULift.up 1 = 1`.
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  simpa [ModuleCat.one_ulift, ULift.up_one] using h

end TopCat

end
