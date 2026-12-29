/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.Line
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.ZeroDim.Chart
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
import Mathlib.CategoryTheory.Monoidal.Mon
import SymplecticGeometry.LinearAlgebra.Orientation.Prod
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePoint

/-!
# The cross product of local homology classes with the class of a point

This file computes the local cross product `SymplecticGeometry.localHomologyCrossAt` when one of
the two classes is the class of a point in degree zero, Tau Ceti's `localHomologyPointClass`.

* For any spaces, a class `a` of `Hₚ(X, X ∖ {x}; ℤ)` times the class of `y` in
  `H₀(Y, Y ∖ {y}; ℤ)` is the image of `a` under the inclusion `x' ↦ (x', y)`
  (`SymplecticGeometry.localHomologyCrossAt_tmul_localHomologyPointClass`). The cross product of
  pairs with a class that comes from the absolute homology of `Y` is the relative cross product
  read in the product of the pairs (Tau Ceti's
  `TopCat.singularHomologyCrossRel_comp_singularHomologyMap`), and over `ULift ℤ` the relative
  cross product with the class of a point is the image under that inclusion
  (`TopCat.singularHomologyCrossRel_singularHomology₀Section_one_uliftTensorSelfIso`).
* For any spaces, the class of `x` in `H₀(X, X ∖ {x}; ℤ)` times a class `b` of
  `H_q(Y, Y ∖ {y}; ℤ)` is the image of `b` under the inclusion `y' ↦ (x, y')`
  (`SymplecticGeometry.localHomologyCrossAt_localHomologyPointClass_tmul`). The exchange of factors
  carries this product to `b` times the class of `x`, with the sign `(-1)^(0 * q) = 1`
  (`SymplecticGeometry.localHomologyCrossAt_comp_localHomologyMap_prodSwap`), which the first
  case computes.
* The same holds for the cross product `SymplecticGeometry.localHomologyMulCrossAt` with any
  coefficients `R` and multiplication `μ` that has a right unit `η : 𝟙_ C ⟶ R`. On the right
  (`SymplecticGeometry.whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt`), the
  relative cross product with the class of `y` weighted by `η` is a change of coefficients
  followed by the inclusion (`TopCat.singularHomology₀Section_singularHomologyCrossRel`), and
  that change of coefficients followed by `μ` is the identity by the unit law. On the left, for a
  commutative `μ`
  (`SymplecticGeometry.localHomologyPointClass_whiskerRight_localHomologyMulCrossAt`), the
  exchange of factors reduces it to the right case, as for the integral one.
* Read for the unit `k` of `ModuleCat k`, multiplied by the left unitor, this computes the cross
  product with coefficients in a commutative ring `k`
  (`SymplecticGeometry.localHomologyLinearCross`), in any universe
  (`SymplecticGeometry.localHomologyLinearCross_tmul_localHomologyPointClass` and
  `SymplecticGeometry.eqToHom_localHomologyLinearCross_localHomologyPointClass_tmul`, the latter
  with the degree `0 + q` carried to `q` by `eqToHom`).
* For a real normed space `P` with one point, the image of a local orientation `z` of `Q` under
  the inclusion `y ↦ (0, y)` is `z` carried by the continuous linear equivalence `Q ≃ P × Q`
  (`TauCeti.LocalOrientation.coe_map_uniqueProd_symm_complZeroPairIso`, and
  `TauCeti.LocalOrientation.coe_map_prodUnique_symm_complZeroPairIso` for a factor on the right).

In terms of orientations, a space of dimension zero has two orientations, `positiveOrientation`
and its negative, and an orientation `ω` of it selects the local orientation
`Orientation.localOrientationOfZeroDim`: the class of the origin, with the sign of `ω`. The
product orientation with the positive one is the image under the inclusion of the other factor
(`Orientation.prod_positiveOrientation_right`). Hence:

* the local orientation selected by `ω` on `P` times the local orientation of `ω'` is the local
  orientation of `ω'.prod ω`, carried to `P × Q` by the exchange of factors
  (`Orientation.localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientation`);
* the local orientation of `ω` times the local orientation selected by `ω'` on `Q` is the local
  orientation of `ω.prod ω'`
  (`Orientation.localHomologyCrossAt_localOrientation_tmul_localOrientationOfZeroDim`);
* when both spaces have dimension zero, the product of the local orientations selected by `ω`
  and `ω'` is the one selected by `ω.prod ω'`, since the cross product of the classes of two
  points is the class of the pair and the product orientation is positive exactly when `ω` and
  `ω'` have the same sign
  (`Orientation.localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientationOfZeroDim`).

## Main results

* `SymplecticGeometry.localHomologyCrossAt_tmul_localHomologyPointClass`: the cross product with
  the class of a point on the right.
* `SymplecticGeometry.localHomologyCrossAt_localHomologyPointClass_tmul`: the cross product with
  the class of a point on the left.
* `SymplecticGeometry.whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt`,
  `SymplecticGeometry.localHomologyPointClass_whiskerRight_localHomologyMulCrossAt`: the same for
  a multiplication of the coefficients with a unit.
* `SymplecticGeometry.localHomologyLinearCross_tmul_localHomologyPointClass`,
  `SymplecticGeometry.eqToHom_localHomologyLinearCross_localHomologyPointClass_tmul`: the same
  with coefficients in a commutative ring `k`.
* `Orientation.localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientation`,
  `Orientation.localHomologyCrossAt_localOrientation_tmul_localOrientationOfZeroDim`: the same
  for the local orientations selected by orientations.
* `Orientation.localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientationOfZeroDim`:
  the cross product of two local orientations selected by orientations in dimension zero.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B (the cross product) and
  Section 3.3 (local orientations).
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Set Module TauCeti
open TopCat (mapsTo_preimage_fst_compl_union_preimage_snd_compl)

namespace SymplecticGeometry

section MulCrossAt

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  {R : C} (μ : R ⊗ R ⟶ R) (η : 𝟙_ C ⟶ R) {X Y : Type w} [TopologicalSpace X]
  [TopologicalSpace Y]

/-- **The cross product with the class of a point, for a multiplication with a right unit.** Let
`μ` be a multiplication of the coefficients `R` and `η : 𝟙_ C ⟶ R` a right unit for it. For points
`x` of `X` and `y` of `Y`, the cross product of a class of `Hₚ(X, X ∖ {x}; R)` with the class of
`y` in `H₀(Y, Y ∖ {y}; R)` weighted by `η` is the image of that class under the inclusion
`X → X × Y`, `x' ↦ (x', y)`. -/
@[reassoc]
theorem whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt (hμ : R ◁ η ≫ μ = (ρ_ R).hom)
    (x : X) (y : Y) (p : ℕ) :
    (ρ_ _).inv ≫ (localHomology R ({x} : Set X) p ◁
        (η ≫ localHomologyPointClass R ({y} : Set Y) y)) ≫
        localHomologyMulCrossAt μ x y p 0 p (add_zero p) =
      localHomologyMap R ((ContinuousMap.id X).prodMk (ContinuousMap.const X y))
        (fun _ h ↦ congrArg Prod.fst (Set.mem_singleton_iff.1 h)) p := by
  -- The cross product of pairs with a class that comes from the absolute homology of `Y` is the
  -- relative cross product, read in the product of the pairs.
  have hT := TopCat.singularHomologyCrossRel_comp_singularHomologyMap (TopCat.of X)
    (TopCat.of Y) ({x}ᶜ : Set (TopCat.of X)) ({y}ᶜ : Set (TopCat.of Y)) R R p 0 p (add_zero p)
  rw [← TopCat.singularHomologyCrossRelPair_def, id_tensorHom] at hT
  -- Term mode: the point class is the absolute class followed by the quotient map only up to
  -- unfolding the singular homology of `Y`, so `rw` would leave an ill-typed goal.
  have hA : localHomology R ({x} : Set X) p ◁ (η ≫ localHomologyPointClass R ({y} : Set Y) y) ≫
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ R R p 0 p
        (add_zero p) =
      localHomology R ({x} : Set X) p ◁ (η ≫ singularHomology₀Section R (X := TopCat.of Y) y) ≫
        TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) ({x}ᶜ : Set (TopCat.of X))
          R R p 0 p (add_zero p) ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (𝟙 _) fun _ hz ↦ Or.inl hz) (R ⊗ R) p :=
    (eq_whisker ((congrArg (_ ◁ ·) ((congrArg (η ≫ ·) (localHomologyPointClass_def R _ y)).trans
      (Category.assoc _ _ _).symm)).trans (whiskerLeft_comp _ _ _)) _).trans
        ((Category.assoc _ _ _).trans (whisker_eq _ hT.symm))
  rw [localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso,
    reassoc_of% hA, TopCat.singularHomology₀Section_singularHomologyCrossRel_assoc,
    ← TopPair.singularHomologyMap_comp_assoc, ← TopPair.singularHomologyMap_comp_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    ← TopPair.singularHomologyCoefficientMap_comp_assoc, Category.assoc, hμ, Iso.inv_hom_id,
    TopPair.singularHomologyCoefficientMap_id, Category.id_comp,
    TopPair.prodComplSingletonIso_hom]
  refine Eq.trans ?_ (localHomologyMap_def R _ _ p).symm
  -- The three maps of pairs compose to the inclusion `x' ↦ (x', y)`.
  congr 1
  refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
      ((mapsTo_preimage_fst_compl_union_preimage_snd_compl x y).comp fun _ hz ↦ Or.inl hz)
      rfl)).trans (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ ?_)
  ext x' <;> rw [ConcreteCategory.comp_apply, TopCat.tensorObjIsoProd_hom_apply]
  · exact ConcreteCategory.congr_hom (lift_fst (𝟙 (TopCat.of X))
      (TopCat.ofHom (ContinuousMap.const X y))) x'
  · exact ConcreteCategory.congr_hom (lift_snd (𝟙 (TopCat.of X))
      (TopCat.ofHom (ContinuousMap.const X y))) x'

/-- **The cross product with the class of a point on the left, for a commutative multiplication
with a unit.** Let `μ` be a commutative multiplication of the coefficients `R` and
`η : 𝟙_ C ⟶ R` a right unit for it, hence a unit. For points `x` of `X` and `y` of `Y`, the cross
product of the class of `x` in `H₀(X, X ∖ {x}; R)` weighted by `η` with a class of
`H_q(Y, Y ∖ {y}; R)` is the image of that class under the inclusion `Y → X × Y`,
`y' ↦ (x, y')`. -/
@[reassoc]
theorem localHomologyPointClass_whiskerRight_localHomologyMulCrossAt [BraidedCategory C]
    (hμc : (β_ R R).hom ≫ μ = μ) (hμ : R ◁ η ≫ μ = (ρ_ R).hom) (x : X) (y : Y) (q : ℕ) :
    (λ_ _).inv ≫ ((η ≫ localHomologyPointClass R ({x} : Set X) x) ▷
        localHomology R ({y} : Set Y) q) ≫
        localHomologyMulCrossAt μ x y 0 q q (zero_add q) =
      localHomologyMap R ((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y))
        (fun _ h ↦ congrArg Prod.snd (Set.mem_singleton_iff.1 h)) q := by
  -- The exchange of factors carries the product to the class times the class of `x`, with the
  -- sign `(-1)^(0 * q) = 1`.
  have hs := localHomologyMulCrossAt_comp_localHomologyMap_prodSwap μ hμc x y 0 q q (zero_add q)
  rw [zero_mul, pow_zero, one_smul] at hs
  have hr := whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt μ η hμ y x q
  -- Exchanging the factors twice induces the identity, since the exchange is a homeomorphism.
  have hid : localHomologyMap R ContinuousMap.prodSwap
        (S := {(x, y)}) (T := {(y, x)}) (fun _ hz ↦ Prod.swap_inj.1 (mem_singleton_iff.1 hz)) q ≫
      localHomologyMap R ContinuousMap.prodSwap
        (S := {(y, x)}) (T := {(x, y)}) (fun _ hz ↦ Prod.swap_inj.1 (mem_singleton_iff.1 hz)) q =
        𝟙 _ :=
    localHomologyMap_comp_localHomologyMap_symm _ (Homeomorph.prodComm X Y) _ _ q
  rw [← Category.comp_id (localHomologyMulCrossAt μ x y 0 q q _), ← hid, reassoc_of% hs,
    BraidedCategory.braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc, reassoc_of% hr]
  exact (localHomologyMap_comp R _ _ _ _ q).trans
    (localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl) _ _)

end MulCrossAt

section Linear

universe w

variable (k : Type w) [CommRing k] {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The cross product with the class of a point, with coefficients in `k`.** For points `x` of
`X` and `y` of `Y` and a class `a` of `Hₚ(X, X ∖ {x}; k)`, the cross product of `a` with the class
of `y` in `H₀(Y, Y ∖ {y}; k)` is the image of `a` under the inclusion `X → X × Y`,
`x' ↦ (x', y)`. -/
theorem localHomologyLinearCross_tmul_localHomologyPointClass (x : X) (y : Y) (p : ℕ)
    (a : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({x} : Set X) p) :
    (localHomologyLinearCross k x y p 0).hom
        (a ⊗ₜ localHomologyPointClass (ModuleCat.of k k) ({y} : Set Y) y 1) =
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.id X).prodMk (ContinuousMap.const X y))
        (fun _ h ↦ congrArg Prod.fst (Set.mem_singleton_iff.1 h)) p a := by
  -- The multiplication `k ⊗ k → k` (the left unitor) has the unit `𝟙`: `𝟙_` is a monoid object.
  have h := ConcreteCategory.congr_hom (whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom (𝟙 _) (MonObj.mul_one _) x y p) a
  rw [Category.id_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.rightUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerLeft_apply] at h
  rw [localHomologyLinearCross_def]
  -- `h` is stated in degree `p`, the goal in degree `p + 0`, which reduces to `p`.
  exact h

/-- **The cross product with the class of a point on the left, with coefficients in `k`.** For
points `x` of `X` and `y` of `Y` and a class `b` of `H_q(Y, Y ∖ {y}; k)`, the cross product of
the class of `x` in `H₀(X, X ∖ {x}; k)` with `b`, carried from degree `0 + q` to degree `q` by
`eqToHom`, is the image of `b` under the inclusion `Y → X × Y`, `y' ↦ (x, y')`. -/
theorem eqToHom_localHomologyLinearCross_localHomologyPointClass_tmul (x : X) (y : Y) (q : ℕ)
    (b : localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k) ({y} : Set Y) q) :
    (eqToHom (congrArg (localHomology (A := ModuleCat.{w} k) (ModuleCat.of k k)
        ({(x, y)} : Set (X × Y))) (zero_add q))).hom
      ((localHomologyLinearCross k x y 0 q).hom
        (localHomologyPointClass (ModuleCat.of k k) ({x} : Set X) x 1 ⊗ₜ b)) =
      localHomologyMap (ModuleCat.of k k) ((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y))
        (fun _ h ↦ congrArg Prod.snd (Set.mem_singleton_iff.1 h)) q b := by
  -- The multiplication `k ⊗ k → k` is commutative and has the unit `𝟙`.
  have h := ConcreteCategory.congr_hom (localHomologyPointClass_whiskerRight_localHomologyMulCrossAt
    (λ_ (𝟙_ (ModuleCat.{w} k))).hom (𝟙 _) (IsCommMonObj.mul_comm _) (MonObj.mul_one _) x y q) b
  rw [localHomologyMulCrossAt_eq_comp_eqToHom, Category.id_comp, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ModuleCat.MonoidalCategory.leftUnitor_inv_apply,
    ModuleCat.MonoidalCategory.whiskerRight_apply] at h
  rw [localHomologyLinearCross_def]
  exact h

end Linear

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The cross product with the class of a point.** For points `x` of `X` and `y` of `Y` and a
class `a` of `Hₚ(X, X ∖ {x}; ℤ)`, the cross product of `a` with the class of `y` in
`H₀(Y, Y ∖ {y}; ℤ)` is the image of `a` under the inclusion `X → X × Y`, `x' ↦ (x', y)`. -/
theorem localHomologyCrossAt_tmul_localHomologyPointClass (x : X) (y : Y) (p : ℕ)
    (a : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set X) p) :
    (localHomologyCrossAt x y p 0 p (add_zero p)).hom
        (a ⊗ₜ localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set Y) y 1) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((ContinuousMap.id X).prodMk (ContinuousMap.const X y))
        (fun _ h ↦ congrArg Prod.fst (Set.mem_singleton_iff.1 h)) p a := by
  have hT := TopCat.singularHomologyCrossRel_comp_singularHomologyMap (TopCat.of X) (TopCat.of Y)
    ({x}ᶜ : Set (TopCat.of X)) ({y}ᶜ : Set (TopCat.of Y)) (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ModuleCat.of ℤ (ULift.{0} ℤ)) p 0 p (add_zero p)
  have hT' := ConcreteCategory.congr_hom hT (a ⊗ₜ singularHomology₀Section
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of Y) y 1)
  -- The maps of pairs `x' ↦ (x', y)`, from `(X × Y, X ∖ {x} × Y)` to the product of the pairs,
  -- and from there to `(X × Y, (X × Y) ∖ {(x, y)})`.
  let L : TopPair.ofSubset ({x}ᶜ : Set (TopCat.of X)) ⟶
      TopPair.ofSubset (fst (TopCat.of X) (TopCat.of Y) ⁻¹' ({x}ᶜ : Set (TopCat.of X))) :=
    TopPair.ofSubsetMap (lift (𝟙 (TopCat.of X)) (TopCat.ofHom (ContinuousMap.const X y)))
      (fun _ h ↦ h)
  let G : TopPair.ofSubset (fst (TopCat.of X) (TopCat.of Y) ⁻¹' ({x}ᶜ : Set (TopCat.of X))) ⟶
      TopPair.ofSubset (fst (TopCat.of X) (TopCat.of Y) ⁻¹' ({x}ᶜ : Set (TopCat.of X)) ∪
        snd (TopCat.of X) (TopCat.of Y) ⁻¹' ({y}ᶜ : Set (TopCat.of Y))) :=
    TopPair.ofSubsetMap (𝟙 (TopCat.of X ⊗ TopCat.of Y)) (fun _ hz ↦ Or.inl hz)
  let M := TopPair.ofSubsetMap _ (mapsTo_preimage_fst_compl_union_preimage_snd_compl x y)
  have hF : L ≫ G ≫ M = TopPair.ofSubsetMap (B := ({x}ᶜ : Set (TopCat.of X)))
      (B' := ({(x, y)}ᶜ : Set (TopCat.of (X × Y))))
      (TopCat.ofHom ((ContinuousMap.id X).prodMk (ContinuousMap.const X y)))
      (fun x' hx' h ↦ hx' (congrArg Prod.fst h)) :=
    (congrArg (L ≫ ·) (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
      ((mapsTo_preimage_fst_compl_union_preimage_snd_compl x y).comp fun _ hz ↦ Or.inl hz)
      rfl)).trans
      (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by
        ext x' <;> rw [ConcreteCategory.comp_apply, TopCat.tensorObjIsoProd_hom_apply]
        · exact ConcreteCategory.congr_hom (lift_fst (𝟙 (TopCat.of X))
            (TopCat.ofHom (ContinuousMap.const X y))) x'
        · exact ConcreteCategory.congr_hom (lift_snd (𝟙 (TopCat.of X))
            (TopCat.ofHom (ContinuousMap.const X y))) x'))
  have h1 : TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y)
      ({x}ᶜ : Set (TopCat.of X))
      ({y}ᶜ : Set (TopCat.of Y)) (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) p 0 p
      (add_zero p) (a ⊗ₜ (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of Y))).singularHomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 0
        (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of Y) y 1)) =
      TopPair.singularHomologyMap G (ModuleCat.of ℤ (ULift.{0} ℤ) ⊗ ModuleCat.of ℤ (ULift.{0} ℤ)) p
        (TopCat.singularHomologyCrossRel (TopCat.of X) (TopCat.of Y) ({x}ᶜ : Set (TopCat.of X))
          (ModuleCat.of ℤ (ULift.{0} ℤ)) (ModuleCat.of ℤ (ULift.{0} ℤ)) p 0 p (add_zero p)
          (a ⊗ₜ singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of Y) y
            1)) := by
    rw [TopCat.singularHomologyCrossRelPair_def]
    refine Eq.trans ?_ hT'.symm
    -- `TensorProduct.map` acts on `a ⊗ s` factorwise by definition.
    rfl
  have hpc : localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set Y) y 1 =
      (TopPair.ofSubset ({y}ᶜ : Set (TopCat.of Y))).singularHomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) 0
        (singularHomology₀Section (ModuleCat.of ℤ (ULift.{0} ℤ)) (X := TopCat.of Y) y 1) :=
    localHomologyPointClass_def_apply _ _ _ _
  rw [hpc, localHomologyCrossAt_eq, ← TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, h1,
    ← ConcreteCategory.comp_apply (TopPair.singularHomologyMap G _ p),
    ← TopPair.singularHomologyMap_comp, ← ConcreteCategory.comp_apply,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap, ConcreteCategory.comp_apply,
    TopCat.singularHomologyCrossRel_singularHomology₀Section_one_uliftTensorSelfIso,
    ← ConcreteCategory.comp_apply, ← TopPair.singularHomologyMap_comp, hF]
  exact (ConcreteCategory.congr_hom (localHomologyMap_def ..) a).symm

/-- **The cross product with the class of a point, on the left.** For points `x` of `X` and `y`
of `Y` and a class `b` of `H_q(Y, Y ∖ {y}; ℤ)`, the cross product of the class of `x` in
`H₀(X, X ∖ {x}; ℤ)` with `b` is the image of `b` under the inclusion `Y → X × Y`,
`y' ↦ (x, y')`. -/
theorem localHomologyCrossAt_localHomologyPointClass_tmul (x : X) (y : Y) (q : ℕ)
    (b : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ)) ({y} : Set Y) q) :
    (localHomologyCrossAt x y 0 q q (zero_add q)).hom
        (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set X) x 1 ⊗ₜ b) =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((ContinuousMap.const Y x).prodMk (ContinuousMap.id Y))
        (fun _ h ↦ congrArg Prod.snd (Set.mem_singleton_iff.1 h)) q b := by
  -- The exchange of factors carries the product to `b` times the class of `x`, with sign `1`.
  have hs := localHomologyCrossAt_comp_localHomologyMap_prodSwap_apply x y 0 q q (zero_add q)
    (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) ({x} : Set X) x 1 ⊗ₜ b)
  rw [zero_mul, pow_zero, one_smul,
    ModuleCat.MonoidalCategory.braiding_hom_apply,
    localHomologyCrossAt_tmul_localHomologyPointClass] at hs
  -- Exchange the factors back.
  have hm := congrArg (localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ContinuousMap.prodSwap
    (S := {(y, x)}) (T := {(x, y)}) (fun _ hz ↦ Prod.swap_inj.1 (mem_singleton_iff.1 hz)) q) hs
  -- Exchanging the factors twice induces the identity, since the exchange is a homeomorphism.
  have hid : localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ContinuousMap.prodSwap
        (S := {(x, y)}) (T := {(y, x)}) (fun _ hz ↦ Prod.swap_inj.1 (mem_singleton_iff.1 hz)) q ≫
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) ContinuousMap.prodSwap
        (S := {(y, x)}) (T := {(x, y)}) (fun _ hz ↦ Prod.swap_inj.1 (mem_singleton_iff.1 hz)) q =
        𝟙 _ :=
    localHomologyMap_comp_localHomologyMap_symm _ (Homeomorph.prodComm X Y) _ _ q
  simp only [← ConcreteCategory.comp_apply] at hm
  rw [Category.assoc, hid, Category.comp_id] at hm
  refine hm.trans ?_
  exact ConcreteCategory.congr_hom ((localHomologyMap_comp _ _ _ _ _ q).trans
    (localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl) _ _)) b

end SymplecticGeometry

namespace TauCeti.LocalOrientation

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q]

/-- For a space `P` with one point, a local orientation `z` of `Q` at the origin carried to
`P × Q` by the continuous linear equivalence `y ↦ (0, y)` is the image of `z` under that
inclusion. -/
theorem coe_map_uniqueProd_symm_complZeroPairIso [Unique P] {d : ℕ}
    (z : LocalOrientation Q 0 d) :
    (z.map (ContinuousLinearEquiv.uniqueProd ℝ Q P).symm.complZeroPairIso).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.zeroSectionProd P Q).hom
        (fun _ h ↦ TopCat.injective_zeroSectionProd P Q
          ((Set.mem_singleton_iff.1 h).trans (TopCat.zeroSectionProd_apply 0).symm)) d z.val := by
  rw [coe_map, ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  exact ConcreteCategory.congr_hom (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ))
    (ContinuousMap.ext fun y ↦ by simp [Subsingleton.elim (α := P) _ 0]) _ _) _

/-- For a space `Q` with one point, a local orientation `z` of `P` at the origin carried to
`P × Q` by the continuous linear equivalence `x ↦ (x, 0)` is the image of `z` under that
inclusion. -/
theorem coe_map_prodUnique_symm_complZeroPairIso [Unique Q] {d : ℕ}
    (z : LocalOrientation P 0 d) :
    (z.map (ContinuousLinearEquiv.prodUnique ℝ P Q).symm.complZeroPairIso).val =
      localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ))
        ((ContinuousMap.id P).prodMk (ContinuousMap.const P (0 : Q)))
        (fun _ h ↦ congrArg Prod.fst (Set.mem_singleton_iff.1 h)) d z.val := by
  rw [coe_map, ContinuousLinearEquiv.singularHomologyMap_complZeroPairIso_hom_eq_localHomologyMap]
  exact ConcreteCategory.congr_hom (localHomologyMap_congr (ModuleCat.of ℤ (ULift.{0} ℤ))
    (j₁ := ((ContinuousLinearEquiv.prodUnique ℝ P Q).symm : P →L[ℝ] P × Q).toContinuousMap)
    (j₂ := (ContinuousMap.id P).prodMk (ContinuousMap.const P (0 : Q)))
    (ContinuousMap.ext fun _ ↦ Prod.ext rfl (Subsingleton.elim (α := Q) _ _)) _ _) _

end TauCeti.LocalOrientation

namespace Orientation

open SymplecticGeometry

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Q]
  [NormedSpace ℝ Q] {m : ℕ}

/-- **The cross product with a zero-dimensional local orientation, on the left.** Let `P` have
dimension zero, with an orientation `ω`, and `Q` dimension `m + 1`, with an orientation `ω'`. The
cross product of the local orientation `ω.localOrientationOfZeroDim hP` with the local orientation
of `ω'` is the local orientation of the product orientation `ω'.prod ω` of `Q × P`, carried to
`P × Q` by the exchange of factors. -/
theorem localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientation
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hP : finrank ℝ P = 0)
    (hQ : finrank ℝ Q = m + 1) (ω : Orientation ℝ P (Fin 0)) (ω' : Orientation ℝ Q (Fin (m + 1))) :
    (localHomologyCrossAt (0 : P) (0 : Q) 0 (m + 1) (m + 1) (zero_add _)).hom
        ((ω.localOrientationOfZeroDim hP).val ⊗ₜ (ω'.localOrientation hQ).val) =
      (((ω'.prod ω hQ hP).map (Fin (m + 1)) (LinearEquiv.prodComm ℝ Q P)).localOrientation
        (by rw [Module.finrank_prod, hP, hQ, zero_add])).val := by
  have : Subsingleton P := Module.finrank_zero_iff.1 hP
  let := uniqueOfSubsingleton (0 : P)
  have hPQ : finrank ℝ (P × Q) = m + 1 := by rw [Module.finrank_prod, hP, hQ, zero_add]
  let J : Q ≃L[ℝ] P × Q := (ContinuousLinearEquiv.uniqueProd ℝ Q P).symm
  -- The class of the origin times `ω'` is the local orientation of `ω'` carried to `P × Q` by `J`.
  have hJω : (localHomologyCrossAt (0 : P) (0 : Q) 0 (m + 1) (m + 1) (zero_add _)).hom
      (((positiveOrientation : Orientation ℝ P (Fin 0)).localOrientationOfZeroDim hP).val ⊗ₜ
        (ω'.localOrientation hQ).val) =
      ((ω'.map (Fin (m + 1)) J.toLinearEquiv).localOrientation hPQ).val := by
    rw [localOrientationOfZeroDim_positiveOrientation, localOrientationOfZeroDimChart_coe,
      localHomologyCrossAt_localHomologyPointClass_tmul,
      localOrientation_map J ω' hQ hPQ, LocalOrientation.coe_map_uniqueProd_symm_complZeroPairIso]
    exact (ConcreteCategory.congr_hom
      (localHomologyMap_congr _ (TopCat.hom_zeroSectionProd P Q) _ _) _).symm
  -- Linear algebra: `J` is the inclusion `Q → Q × P` followed by the exchange of factors.
  have hlin : (ω'.prod positiveOrientation hQ hP).map (Fin (m + 1)) (LinearEquiv.prodComm ℝ Q P) =
      ω'.map (Fin (m + 1)) J.toLinearEquiv := by
    rw [prod_positiveOrientation_right, ← Orientation.map_trans]
    congr 1
  rcases eq_or_eq_neg_of_isEmpty ω with rfl | rfl
  · rw [hJω, hlin]
  · rw [localOrientationOfZeroDim_neg, LocalOrientation.coe_neg, TensorProduct.neg_tmul, map_neg,
      hJω, prod_neg_right, Orientation.map_neg, localOrientation_neg, LocalOrientation.coe_neg,
      hlin]

/-- **The cross product with a zero-dimensional local orientation, on the right.** Let `P` have
dimension `m + 1`, with an orientation `ω`, and `Q` dimension zero, with an orientation `ω'`. The
cross product of the local orientation of `ω` with the local orientation
`ω'.localOrientationOfZeroDim hQ` is the local orientation of the product orientation
`ω.prod ω'`. -/
theorem localHomologyCrossAt_localOrientation_tmul_localOrientationOfZeroDim
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hP : finrank ℝ P = m + 1)
    (hQ : finrank ℝ Q = 0) (ω : Orientation ℝ P (Fin (m + 1))) (ω' : Orientation ℝ Q (Fin 0)) :
    (localHomologyCrossAt (0 : P) (0 : Q) (m + 1) 0 (m + 1) (add_zero _)).hom
        ((ω.localOrientation hP).val ⊗ₜ (ω'.localOrientationOfZeroDim hQ).val) =
      ((ω.prod ω' hP hQ).localOrientation (by rw [Module.finrank_prod, hP, hQ, add_zero])).val := by
  have : Subsingleton Q := Module.finrank_zero_iff.1 hQ
  let := uniqueOfSubsingleton (0 : Q)
  have hPQ : finrank ℝ (P × Q) = m + 1 := by rw [Module.finrank_prod, hP, hQ, add_zero]
  let J : P ≃L[ℝ] P × Q := (ContinuousLinearEquiv.prodUnique ℝ P Q).symm
  -- `ω` times the class of the origin is the local orientation of `ω` carried to `P × Q` by `J`.
  have hJω : (localHomologyCrossAt (0 : P) (0 : Q) (m + 1) 0 (m + 1) (add_zero _)).hom
      ((ω.localOrientation hP).val ⊗ₜ
        ((positiveOrientation : Orientation ℝ Q (Fin 0)).localOrientationOfZeroDim hQ).val) =
      ((ω.map (Fin (m + 1)) J.toLinearEquiv).localOrientation hPQ).val := by
    rw [localOrientationOfZeroDim_positiveOrientation, localOrientationOfZeroDimChart_coe,
      localHomologyCrossAt_tmul_localHomologyPointClass, localOrientation_map J ω hP hPQ]
    exact (LocalOrientation.coe_map_prodUnique_symm_complZeroPairIso _).symm
  -- `J` is `LinearEquiv.prodUnique` inverted, as a continuous linear equivalence.
  have hJ' : J.toLinearEquiv = (LinearEquiv.prodUnique (R := ℝ) (M := P) (M₂ := Q)).symm := rfl
  rcases eq_or_eq_neg_of_isEmpty ω' with rfl | rfl
  · rw [hJω, hJ', prod_positiveOrientation_right]
  · rw [localOrientationOfZeroDim_neg, LocalOrientation.coe_neg, TensorProduct.tmul_neg, map_neg,
      hJω, hJ', prod_neg_right, localOrientation_neg, LocalOrientation.coe_neg,
      prod_positiveOrientation_right]
/-- **The cross product of two zero-dimensional local orientations.** Let `P` and `Q` have
dimension zero, with orientations `ω` and `ω'`. The cross product of the local orientations
selected by `ω` and by `ω'` is the local orientation of `P × Q` selected by the product
orientation `ω.prod ω'`. -/
theorem localHomologyCrossAt_localOrientationOfZeroDim_tmul_localOrientationOfZeroDim
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] (hP : finrank ℝ P = 0)
    (hQ : finrank ℝ Q = 0) (ω : Orientation ℝ P (Fin 0)) (ω' : Orientation ℝ Q (Fin 0)) :
    (localHomologyCrossAt (0 : P) (0 : Q) 0 0 0 rfl).hom
        ((ω.localOrientationOfZeroDim hP).val ⊗ₜ (ω'.localOrientationOfZeroDim hQ).val) =
      ((ω.prod ω' hP hQ).localOrientationOfZeroDim
        (by rw [Module.finrank_prod, hP, hQ])).val := by
  have hpt : (localHomologyCrossAt (0 : P) (0 : Q) 0 0 0 rfl).hom
      (localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {(0 : P)} 0 1 ⊗ₜ
        localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {(0 : Q)} 0 1) =
      localHomologyPointClass (ModuleCat.of ℤ (ULift.{0} ℤ)) {(0 : P × Q)} 0 1 :=
    (localHomologyCrossAt_tmul_localHomologyPointClass _ _ 0 _).trans
      (localHomologyPointClass_map_apply _ _ _ _ _)
  -- The product orientation is indexed by `Fin (0 + 0)`, which instance search does not reduce.
  have : IsEmpty (Fin (0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
  rw [coe_localOrientationOfZeroDim, coe_localOrientationOfZeroDim, coe_localOrientationOfZeroDim,
    prod_eq_positiveOrientation_iff (m := 0) (n := 0)]
  by_cases hω : ω = positiveOrientation <;> by_cases hω' : ω' = positiveOrientation <;>
    simp only [hω, hω', iff_self, iff_true, iff_false,
      not_true_eq_false, ite_true, ite_false, TensorProduct.neg_tmul, TensorProduct.tmul_neg,
      map_neg, neg_neg, hpt]

end Orientation
