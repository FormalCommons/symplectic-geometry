/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.Data.Set.Prod
public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.Topology.Homeomorph.Action
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Assoc

/-!
# The cross product of local homology at points, with a multiplication of the coefficients

Let `R` be a coefficient object of a monoidal abelian category with a multiplication
`μ : R ⊗ R ⟶ R`. For points `x` of a space `X` and `y` of a space `Y`, this file defines the
cross product of local homology

`Hₚ(X, X ∖ {x}; R) ⊗ H_q(Y, Y ∖ {y}; R) ⟶ Hₙ(X × Y, X × Y ∖ {(x, y)}; R)`, for `p + q = n`

(`SymplecticGeometry.localHomologyMulCrossAt`): the cross product of the pairs `(X, X ∖ {x})`
and `(Y, Y ∖ {y})` (`TopCat.singularHomologyCrossRelPair`), followed by the map of pairs given by
the identity of `X × Y` (`TopPair.prodComplSingletonIso`) and by the map of coefficients that `μ`
induces. The degrees are free, tied by an equation, so that statements such as associativity need
no casts of degrees.

The cross product is natural in maps `f : X → X'` and `g : Y → Y'` with `f ⁻¹' {x'} ⊆ {x}` and
`g ⁻¹' {y'} ⊆ {y}`
(`SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCrossAt`), by the
naturality of the cross product of pairs (`TopCat.singularHomologyCrossRelPair_naturality`) and
of the change of coefficients. When `μ` is commutative, the exchange of factors `X × Y → Y × X`
carries `a × b` to `(-1)^(p * q) b × a`
(`SymplecticGeometry.localHomologyMulCrossAt_comp_localHomologyMap_prodSwap`), by the graded
commutativity of the cross product of pairs (`TopCat.singularHomologyCrossRelPair_comp_braiding`).

When `μ` is associative, so is this cross product
(`SymplecticGeometry.localHomologyMulCrossAt_assoc`): the map of local homology induced by the
homeomorphism `(X × Y) × Z ≃ₜ X × (Y × Z)` sends `(a × b) × c` to `a × (b × c)`. This is
`TopCat.singularHomologyCrossRelPair_compl_singleton_mul_assoc`, read in local homology.

The integral cross product `SymplecticGeometry.localHomologyCrossAt` (coefficients `ULift ℤ`,
multiplied by `ModuleCat.uliftTensorSelfIso`) and the `k`-linear cross product
`SymplecticGeometry.localHomologyLinearCross` (coefficients the unit `k`, multiplied by the left
unitor) are instances of it, and their naturality and associativity laws, and the graded
commutativity of the integral one, are derived from those here.

## Main definitions

* `SymplecticGeometry.localHomologyMulCrossAt`: the cross product of local homology at points,
  followed by a multiplication of the coefficients.

## Main results

* `SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCrossAt`: its
  naturality.
* `SymplecticGeometry.localHomologyMulCrossAt_assoc`: its associativity, for an associative
  multiplication.
* `SymplecticGeometry.localHomologyMulCrossAt_comp_localHomologyMap_prodSwap`: its graded
  commutativity, for a commutative multiplication.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.B, the cross product, its
  naturality, associativity and graded commutativity.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace SymplecticGeometry

open TauCeti

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCoproducts.{w} C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)]
  {R : C} (μ : R ⊗ R ⟶ R)

section Cross

variable {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- **The cross product of local homology at points, followed by a multiplication `μ` of the
coefficients**, `Hₚ(X, X ∖ {x}; R) ⊗ H_q(Y, Y ∖ {y}; R) ⟶ Hₙ(X × Y, X × Y ∖ {(x, y)}; R)` for
`p + q = n`: the cross product of the pairs `(X, X ∖ {x})` and `(Y, Y ∖ {y})`, then the map of
pairs given by the identity of `X × Y`, then the map of coefficients induced by `μ`. -/
def localHomologyMulCrossAt (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomology R ({x} : Set X) p ⊗ localHomology R ({y} : Set Y) q ⟶
      localHomology R ({(x, y)} : Set (X × Y)) n :=
  TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ R R p q n h ≫
    TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom (R ⊗ R) n ≫
    TopPair.singularHomologyCoefficientMap μ _ n

theorem localHomologyMulCrossAt_def (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q n h =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ R R p q n h ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom (R ⊗ R) n ≫
        TopPair.singularHomologyCoefficientMap μ _ n :=
  (rfl)

/-- The cross product in degree `n`, for `p + q = n`, is the one in degree `p + q` followed by the
change of degree. -/
theorem localHomologyMulCrossAt_eq_comp_eqToHom (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q n h =
      localHomologyMulCrossAt μ x y p q (p + q) rfl ≫
        eqToHom (congrArg (localHomology R ({(x, y)} : Set (X × Y))) h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

variable {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']

/-- **Naturality of the cross product of local homology at points** in maps `f : X → X'` and
`g : Y → Y'` with `f ⁻¹' {x'} ⊆ {x}` and `g ⁻¹' {y'} ⊆ {y}`: `f_* a × g_* b = (f × g)_* (a × b)`.
-/
@[reassoc]
theorem localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCrossAt (f : C(X, X'))
    (g : C(Y, Y')) {x : X} {x' : X'} {y : Y} {y' : Y'} (hf : f ⁻¹' {x'} ⊆ {x})
    (hg : g ⁻¹' {y'} ⊆ {y}) (p q n : ℕ) (h : p + q = n) :
    (localHomologyMap R f hf p ⊗ₘ localHomologyMap R g hg q) ≫
        localHomologyMulCrossAt μ x' y' p q n h =
      localHomologyMulCrossAt μ x y p q n h ≫
        localHomologyMap R (f.prodMap g) (Set.preimage_prodMap_singleton_subset hf hg) n := by
  simp only [localHomologyMulCrossAt_def]
  rw [localHomologyMap_def, localHomologyMap_def, localHomologyMap_def (j := f.prodMap g)
    (h := Set.preimage_prodMap_singleton_subset hf hg)]
  rw [TopCat.singularHomologyCrossRelPair_naturality_assoc, Category.assoc, Category.assoc,
    ← TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    ← TopPair.singularHomologyMap_comp_assoc, ← TopPair.singularHomologyMap_comp_assoc,
    TopPair.prodComplSingletonIso_hom, TopPair.prodComplSingletonIso_hom]
  congr 3
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (TopCat.tensorObjIsoProd_hom_comp_ofHom_prodMap f g).symm

/-- **Graded commutativity of the cross product of local homology at points.** For a commutative
multiplication `μ` of the coefficients, `a ∈ Hₚ(X, X ∖ {x}; R)` and `b ∈ H_q(Y, Y ∖ {y}; R)`, the
exchange of factors `X × Y → Y × X` carries `a × b` to `(-1)^(p * q) b × a`. -/
@[reassoc]
theorem localHomologyMulCrossAt_comp_localHomologyMap_prodSwap [BraidedCategory C]
    (hμ : (β_ R R).hom ≫ μ = μ) (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q n h ≫
        localHomologyMap R ContinuousMap.prodSwap (S := {(x, y)}) (T := {(y, x)})
          (fun _ hz ↦ Prod.swap_inj.1 (Set.mem_singleton_iff.1 hz)) n =
      ((-1 : ℤ) ^ (p * q)) • ((β_ _ _).hom ≫ localHomologyMulCrossAt μ y x q p n (by omega)) := by
  -- The graded commutativity of the cross product of pairs.
  have key := TopCat.singularHomologyCrossRelPair_comp_braiding (TopCat.of X) (TopCat.of Y)
    ({x}ᶜ : Set (TopCat.of X)) ({y}ᶜ : Set (TopCat.of Y)) R R p q n h
  -- Term mode: `rw [localHomologyMap_def]` finds no instance of its left side here, the goal being
  -- type-correct only up to unfolding; `congrArg` checks the equation up to unfolding.
  refine (congrArg (_ ≫ ·) (localHomologyMap_def _ _ _ _)).trans ?_
  rw [localHomologyMulCrossAt_def, localHomologyMulCrossAt_def, ← Category.assoc (β_ _ _).hom,
    ← Preadditive.zsmul_comp, ← key]
  simp only [Category.assoc]
  congr 1
  simp only [← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
    ← TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    ← TopPair.singularHomologyCoefficientMap_comp, hμ, ← TopPair.singularHomologyMap_comp_assoc]
  -- Both maps of pairs are the exchange of factors `X × Y → Y × X`.
  congr 2
  rw [TopPair.prodComplSingletonIso_hom, TopPair.prodComplSingletonIso_hom]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (by
    ext p <;> simp only [ConcreteCategory.comp_apply, TopCat.tensorObjIsoProd_hom_apply] <;> rfl)

end Cross

section Assoc

variable {X Y Z : Type w} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- **Associativity of the cross product of local homology at points.** For an associative
multiplication `μ` of the coefficients, the map of local homology induced by the homeomorphism
`(X × Y) × Z ≃ₜ X × (Y × Z)` sends `(a × b) × c` to `a × (b × c)`, for
`a ∈ Hₚ(X, X ∖ {x}; R)`, `b ∈ H_q(Y, Y ∖ {y}; R)` and `c ∈ H_r(Z, Z ∖ {z}; R)`. The factors keep
their order, so no sign enters. -/
@[reassoc]
theorem localHomologyMulCrossAt_assoc (hμ : (μ ▷ R) ≫ μ = (α_ R R R).hom ≫ (R ◁ μ) ≫ μ)
    (x : X) (y : Y) (z : Z) (p q r pq qr n : ℕ) (hpq : p + q = pq) (hqr : q + r = qr)
    (hn : pq + r = n) (hn' : p + qr = n) :
    (localHomologyMulCrossAt μ x y p q pq hpq ▷ localHomology R ({z} : Set Z) r) ≫
      localHomologyMulCrossAt μ (x, y) z pq r n hn ≫
        localHomologyMap R (Homeomorph.prodAssoc X Y Z).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq (y := (x, y, z)) rfl) n =
      (α_ _ _ _).hom ≫ (localHomology R ({x} : Set X) p ◁
          localHomologyMulCrossAt μ y z q r qr hqr) ≫
        localHomologyMulCrossAt μ x (y, z) p qr n hn' := by
  simp only [localHomologyMulCrossAt_def, localHomologyMap_def, Category.assoc]
  exact TopCat.singularHomologyCrossRelPair_compl_singleton_mul_assoc x y z p q r pq qr n
    hpq hqr hn hn' μ hμ

end Assoc

end SymplecticGeometry

end
