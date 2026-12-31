/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePair
public import SymplecticGeometry.Data.Set.Prod
public import SymplecticGeometry.Topology.Category.TopCat.Monoidal
public import SymplecticGeometry.Topology.Category.TopPair
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.Topology.Homeomorph.Action
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.Assoc
import SymplecticGeometry.AlgebraicTopology.Singular.Kunneth.RelativePoint
import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients

/-!
# The cross product of local homology, with a multiplication of the coefficients

Let `R` be a coefficient object of a monoidal abelian category with a multiplication
`μ : R ⊗ R ⟶ R`. For sets `S` of a space `X` and `T` of a space `Y`, this file defines the cross
product of local homology along `S` and `T`

`Hₚ(X, X ∖ S; R) ⊗ H_q(Y, Y ∖ T; R) ⟶ Hₙ(X × Y, X × Y ∖ S × T; R)`, for `p + q = n`

(`SymplecticGeometry.localHomologyMulCross`): the cross product of the pairs `(X, X ∖ S)` and
`(Y, Y ∖ T)` (`TopCat.singularHomologyCrossRelPair`), followed by the map of pairs given by the
identity of `X × Y` and by the map of coefficients that `μ` induces. The degrees are free, tied by
an equation, so that statements such as associativity need no casts of degrees. It is natural in
maps `f : X → X'` and `g : Y → Y'` with `f ⁻¹' S' ⊆ S` and `g ⁻¹' T' ⊆ T`
(`SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCross`), by the
naturality of the cross product of pairs (`TopCat.singularHomologyCrossRelPair_naturality`) and
of the change of coefficients. When the multiplication is an isomorphism `e : R ⊗ R ≅ R`, the
map after the cross product of the pairs is itself an isomorphism
(`SymplecticGeometry.singularHomologyProdComplIso`), from the homology of the product pair with
coefficients `R ⊗ R` to local homology along `S × T`
(`SymplecticGeometry.localHomologyMulCross_eq_comp_singularHomologyProdComplIso`).

At points `x` of `X` and `y` of `Y`, the cross product of local homology at points
(`SymplecticGeometry.localHomologyMulCrossAt`) is the cross product along `{x}` and `{y}`,
restricted from `{x} × {y}` to the equal set `{(x, y)}`. Unfolded, it is the cross product of
the pairs `(X, X ∖ {x})` and `(Y, Y ∖ {y})`, followed by the map of pairs
`TopPair.prodComplSingletonIso` and the map of coefficients
(`SymplecticGeometry.localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso`).
Its naturality in maps `f` and `g` with `f ⁻¹' {x'} ⊆ {x}` and `g ⁻¹' {y'} ⊆ {y}`
(`SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCrossAt`) is
that along sets, since maps of local homology commute with restrictions. When `μ` is
commutative, the exchange of factors `X × Y → Y × X` carries `a × b` to `(-1)^(p * q) b × a`
(`SymplecticGeometry.localHomologyMulCrossAt_comp_localHomologyMap_prodSwap`), by the graded
commutativity of the cross product of pairs (`TopCat.singularHomologyCrossRelPair_comp_braiding`).

When `μ` has a right unit `η : 𝟙_ C ⟶ R`, the cross product at points with the class of a point
`y` (Tau Ceti's `localHomologyPointClass`) weighted by `η` is the map of local homology induced by
the inclusion `x' ↦ (x', y)`
(`SymplecticGeometry.whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt`). The relative
cross product with that weighted class, followed by `μ`, is the inclusion, since the unit law
cancels the change of coefficients
(`TopCat.singularHomology₀Section_singularHomologyCrossRel_singularHomologyCoefficientMap`); it is
read in the product of the pairs by Tau Ceti's
`TopCat.singularHomologyCrossRel_comp_singularHomologyMap`. When `μ` is moreover commutative, the
class of a point on the left gives the inclusion `y' ↦ (x, y')`
(`SymplecticGeometry.localHomologyPointClass_whiskerRight_localHomologyMulCrossAt`): the exchange of
factors, with the sign `(-1)^(0 * q) = 1`, reduces it to the first case.

When `μ` is associative, so is the cross product at points
(`SymplecticGeometry.localHomologyMulCrossAt_assoc`): the map of local homology induced by the
homeomorphism `(X × Y) × Z ≃ₜ X × (Y × Z)` sends `(a × b) × c` to `a × (b × c)`. This is
`TopCat.singularHomologyCrossRelPair_compl_singleton_mul_assoc`, read in local homology.

The integral cross product `SymplecticGeometry.localHomologyCrossAt` (coefficients `ULift ℤ`,
multiplied by `ModuleCat.uliftTensorSelfIso`) and the `k`-linear cross products
`SymplecticGeometry.localHomologyLinearCrossProd` along sets and
`SymplecticGeometry.localHomologyLinearCross` at points (coefficients the unit `k`, multiplied by
the left unitor) are instances of these, and their naturality and associativity laws, and the
graded commutativity of the integral one, are derived from those here.

## Main definitions

* `SymplecticGeometry.localHomologyMulCross`: the cross product of local homology along sets,
  followed by a multiplication of the coefficients.
* `SymplecticGeometry.singularHomologyProdComplIso`: for `e : R ⊗ R ≅ R`, the homology of the
  product pair `(X × Y, (X ∖ S) × Y ∪ X × (Y ∖ T))` with coefficients `R ⊗ R` is local homology
  along `S × T` with coefficients `R`.
* `SymplecticGeometry.localHomologyMulCrossAt`: the cross product of local homology at points,
  followed by a multiplication of the coefficients.

## Main results

* `SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCross` and
  `SymplecticGeometry.localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCrossAt`: their
  naturality.
* `SymplecticGeometry.localHomologyMulCrossAt_assoc`: associativity at points, for an associative
  multiplication.
* `SymplecticGeometry.localHomologyMulCrossAt_comp_localHomologyMap_prodSwap`: graded
  commutativity at points, for a commutative multiplication.
* `SymplecticGeometry.whiskerLeft_localHomologyPointClass_localHomologyMulCrossAt`,
  `SymplecticGeometry.localHomologyPointClass_whiskerRight_localHomologyMulCrossAt`: the cross
  product with the class of a point, for a multiplication with a unit.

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

/-- **The cross product of local homology along sets, followed by a multiplication `μ` of the
coefficients**, `Hₚ(X, X ∖ S; R) ⊗ H_q(Y, Y ∖ T; R) ⟶ Hₙ(X × Y, X × Y ∖ S × T; R)` for
`p + q = n`: the cross product of the pairs `(X, X ∖ S)` and `(Y, Y ∖ T)`, then the inclusion of
`(X ∖ S) × Y ∪ X × (Y ∖ T)` into the complement of `S × T`, then the map of coefficients induced
by `μ`. -/
def localHomologyMulCross (S : Set X) (T : Set Y) (p q n : ℕ) (h : p + q = n) :
    localHomology R S p ⊗ localHomology R T q ⟶ localHomology R (S ×ˢ T) n :=
  TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) Sᶜ Tᶜ R R p q n h ≫
    TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
      (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod S T)) (R ⊗ R) n ≫
    TopPair.singularHomologyCoefficientMap μ _ n

theorem localHomologyMulCross_def (S : Set X) (T : Set Y) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCross μ S T p q n h =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) Sᶜ Tᶜ R R p q n h ≫
        TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
          (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod S T)) (R ⊗ R) n ≫
        TopPair.singularHomologyCoefficientMap μ _ n :=
  (rfl)

/-- **The homology of the product pair with coefficients `R ⊗ R` is local homology along
`S × T`**, `Hₙ(X × Y, (X ∖ S) × Y ∪ X × (Y ∖ T); R ⊗ R) ≅ Hₙ(X × Y, X × Y ∖ S × T; R)`, for an
isomorphism `e : R ⊗ R ≅ R`: the identification of the pairs (`TopPair.prodComplIso`), followed
by the change of coefficients along `e`. -/
def singularHomologyProdComplIso (e : R ⊗ R ≅ R) (S : Set X) (T : Set Y) (n : ℕ) :
    (TopPair.ofSubset (CartesianMonoidalCategory.fst (TopCat.of X) (TopCat.of Y) ⁻¹'
        (Sᶜ : Set (TopCat.of X)) ∪
        CartesianMonoidalCategory.snd (TopCat.of X) (TopCat.of Y) ⁻¹'
          (Tᶜ : Set (TopCat.of Y)))).singularHomology (R ⊗ R) n ≅
      localHomology R (S ×ˢ T) n :=
  TopPair.singularHomologyMapIso _ (TopPair.prodComplIso S T) n ≪≫
    TopPair.singularHomologyCoefficientIso e _ n

omit [MonoidalPreadditive C]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorLeft T)]
  [∀ (T : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft T)]
  [∀ T : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight T)] in
/-- The isomorphism `SymplecticGeometry.singularHomologyProdComplIso` is the map induced by
`TopCat.tensorObjIsoProd X Y` on the pairs, followed by the change of coefficients along
`e.hom`. -/
theorem singularHomologyProdComplIso_hom (e : R ⊗ R ≅ R) (S : Set X) (T : Set Y) (n : ℕ) :
    (singularHomologyProdComplIso e S T n).hom =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap (TopCat.tensorObjIsoProd X Y).hom
          (TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl_prod S T)) _ n ≫
        TopPair.singularHomologyCoefficientMap e.hom _ n := by
  rw [singularHomologyProdComplIso, Iso.trans_hom, TopPair.singularHomologyMapIso_hom,
    TopPair.singularHomologyCoefficientIso_hom, TopPair.prodComplIso_hom]

/-- For a multiplication `e.hom` that is an isomorphism, the cross product of local homology
along sets is the cross product of the pairs `(X, X ∖ S)` and `(Y, Y ∖ T)`, followed by the
isomorphism `SymplecticGeometry.singularHomologyProdComplIso` onto local homology along
`S × T`. -/
theorem localHomologyMulCross_eq_comp_singularHomologyProdComplIso (e : R ⊗ R ≅ R) (S : Set X)
    (T : Set Y) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCross e.hom S T p q n h =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) Sᶜ Tᶜ R R p q n h ≫
        (singularHomologyProdComplIso e S T n).hom := by
  rw [localHomologyMulCross_def, singularHomologyProdComplIso_hom]

variable {X' Y' : Type w} [TopologicalSpace X'] [TopologicalSpace Y']

/-- **Naturality of the cross product of local homology along sets** in maps `f : X → X'` and
`g : Y → Y'` with `f ⁻¹' S' ⊆ S` and `g ⁻¹' T' ⊆ T`: `f_* a × g_* b = (f × g)_* (a × b)`. -/
@[reassoc]
theorem localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCross (f : C(X, X'))
    (g : C(Y, Y')) {S : Set X} {S' : Set X'} {T : Set Y} {T' : Set Y'} (hf : f ⁻¹' S' ⊆ S)
    (hg : g ⁻¹' T' ⊆ T) (p q n : ℕ) (h : p + q = n) :
    (localHomologyMap R f hf p ⊗ₘ localHomologyMap R g hg q) ≫
        localHomologyMulCross μ S' T' p q n h =
      localHomologyMulCross μ S T p q n h ≫
        localHomologyMap R (f.prodMap g) (Set.preimage_prodMap_prod_subset hf hg) n := by
  simp only [localHomologyMulCross_def]
  rw [localHomologyMap_def, localHomologyMap_def, localHomologyMap_def (j := f.prodMap g)
    (h := Set.preimage_prodMap_prod_subset hf hg)]
  rw [TopCat.singularHomologyCrossRelPair_naturality_assoc, Category.assoc, Category.assoc,
    ← TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    ← TopPair.singularHomologyMap_comp_assoc, ← TopPair.singularHomologyMap_comp_assoc]
  congr 3
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _
    (TopCat.tensorObjIsoProd_hom_comp_ofHom_prodMap f g).symm

/-- **The cross product of local homology along sets commutes with restriction**: for `S' ⊆ S`
and `T' ⊆ T`, the cross product along `S` and `T` followed by the restriction from `S × T` to
`S' × T'` is the restrictions from `S` to `S'` and from `T` to `T'` followed by the cross product
along `S'` and `T'`. -/
@[reassoc]
theorem localHomologyMulCross_comp_localHomologyRestriction {S S' : Set X} {T T' : Set Y}
    (hS : S' ⊆ S) (hT : T' ⊆ T) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCross μ S T p q n h ≫ localHomologyRestriction R (Set.prod_mono hS hT) n =
      (localHomologyRestriction R hS p ⊗ₘ localHomologyRestriction R hT q) ≫
        localHomologyMulCross μ S' T' p q n h := by
  -- Restrictions are the maps of local homology induced by identities.
  have h' := localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCross μ
    (ContinuousMap.id X) (ContinuousMap.id Y) hS hT p q n h
  rw [localHomologyMap_id R hS p, localHomologyMap_id R hT q] at h'
  refine Eq.trans ?_ h'.symm
  congr 1
  exact ((localHomologyMap_congr R (ContinuousMap.ext fun _ ↦ rfl :
    (ContinuousMap.id X).prodMap (ContinuousMap.id Y) = ContinuousMap.id (X × Y))
      (Set.preimage_prodMap_prod_subset hS hT) n).trans (localHomologyMap_id R _ n)).symm

/-- **The cross product of local homology at points, followed by a multiplication `μ` of the
coefficients**, `Hₚ(X, X ∖ {x}; R) ⊗ H_q(Y, Y ∖ {y}; R) ⟶ Hₙ(X × Y, X × Y ∖ {(x, y)}; R)` for
`p + q = n`: the cross product of local homology along the sets `{x}` and `{y}`
(`SymplecticGeometry.localHomologyMulCross`), followed by the restriction from `{x} × {y}` to the
equal set `{(x, y)}`. -/
def localHomologyMulCrossAt (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomology R ({x} : Set X) p ⊗ localHomology R ({y} : Set Y) q ⟶
      localHomology R ({(x, y)} : Set (X × Y)) n :=
  localHomologyMulCross μ {x} {y} p q n h ≫
    localHomologyRestriction R Set.singleton_prod_singleton.ge n

theorem localHomologyMulCrossAt_def (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q n h =
      localHomologyMulCross μ {x} {y} p q n h ≫
        localHomologyRestriction R Set.singleton_prod_singleton.ge n :=
  (rfl)

/-- The cross product of local homology at points is the cross product of the pairs
`(X, X ∖ {x})` and `(Y, Y ∖ {y})`, then the map of pairs given by the identity of `X × Y`
(`TopPair.prodComplSingletonIso`), then the map of coefficients induced by `μ`. -/
theorem localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso (x : X) (y : Y)
    (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q n h =
      TopCat.singularHomologyCrossRelPair (TopCat.of X) (TopCat.of Y) {x}ᶜ {y}ᶜ R R p q n h ≫
        TopPair.singularHomologyMap (TopPair.prodComplSingletonIso x y).hom (R ⊗ R) n ≫
        TopPair.singularHomologyCoefficientMap μ _ n := by
  rw [localHomologyMulCrossAt_def, localHomologyMulCross_def, localHomologyRestriction_def,
    Category.assoc, Category.assoc, ← TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    TopPair.prodComplSingletonIso_hom, ← TopPair.singularHomologyMap_comp_assoc]
  congr 3
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)

/-- At two points, the cross product of local homology along the sets `{x}` and `{y}` is the cross
product of local homology at `x` and `y`, followed by the restriction from `(x, y)` to
`{x} × {y}`. -/
theorem localHomologyMulCrossAt_comp_localHomologyRestriction (x : X) (y : Y) (p q n : ℕ)
    (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q n h ≫
        localHomologyRestriction R Set.singleton_prod_singleton.subset n =
      localHomologyMulCross μ {x} {y} p q n h := by
  rw [localHomologyMulCrossAt_def, Category.assoc, localHomologyRestriction_comp,
    localHomologyRestriction_refl, Category.comp_id]

/-- The cross product in degree `n`, for `p + q = n`, is the one in degree `p + q` followed by the
change of degree. -/
theorem localHomologyMulCrossAt_eq_comp_eqToHom (x : X) (y : Y) (p q n : ℕ) (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q n h =
      localHomologyMulCrossAt μ x y p q (p + q) rfl ≫
        eqToHom (congrArg (localHomology R ({(x, y)} : Set (X × Y))) h) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

/-- The cross product of local homology at points in degree `p + q` is the cross product in any
degree `n` with `p + q = n`, followed by the transport along `n = p + q`. This is
`localHomologyMulCrossAt_eq_comp_eqToHom` read in the other direction. -/
theorem localHomologyMulCrossAt_add_eq_comp_eqToHom (x : X) (y : Y) (p q n : ℕ)
    (h : p + q = n) :
    localHomologyMulCrossAt μ x y p q (p + q) rfl =
      localHomologyMulCrossAt μ x y p q n h ≫
        eqToHom (congrArg (localHomology R ({(x, y)} : Set (X × Y))) h.symm) := by
  subst h
  rw [eqToHom_refl, Category.comp_id]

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
  rw [localHomologyMulCrossAt_def, localHomologyMulCrossAt_def,
    localHomologyMap_tensorHom_localHomologyMap_localHomologyMulCross_assoc, Category.assoc]
  -- Term mode: `rw` finds no instance of the restriction lemmas here, the goal being type-correct
  -- only up to unfolding `f.prodMap g`; `congrArg` checks the equation up to unfolding.
  exact congrArg (_ ≫ ·) ((localHomologyMap_comp_localHomologyRestriction R _ _ _ _).trans
    (localHomologyRestriction_comp_localHomologyMap R _ _ _ _).symm)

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
  rw [localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso,
    localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso,
    ← Category.assoc (β_ _ _).hom, ← Preadditive.zsmul_comp, ← key]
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

section PointClass

variable (η : 𝟙_ C ⟶ R) {X Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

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
  -- Carry the multiplication `μ` past the maps of pairs, where the unit law cancels it.
  rw [localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso,
    reassoc_of% hA, ← TopPair.singularHomologyMap_comp_assoc,
    TopPair.singularHomologyMap_singularHomologyCoefficientMap,
    TopCat.singularHomology₀Section_singularHomologyCrossRel_singularHomologyCoefficientMap_assoc
      _ _ _ R R p μ η hμ,
    ← TopPair.singularHomologyMap_comp, TopPair.prodComplSingletonIso_hom]
  refine Eq.trans ?_ (localHomologyMap_def R _ _ p).symm
  -- The three maps of pairs compose to the inclusion `x' ↦ (x', y)`.
  congr 1
  refine (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·)
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _
      ((TopCat.mapsTo_preimage_fst_compl_union_preimage_snd_compl x y).comp fun _ hz ↦ Or.inl hz)
      rfl)).trans (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ ?_)
  ext x' <;> rw [ConcreteCategory.comp_apply, TopCat.tensorObjIsoProd_hom_apply]
  · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_fst (𝟙 (TopCat.of X))
      (TopCat.ofHom (ContinuousMap.const X y))) x'
  · exact ConcreteCategory.congr_hom (CartesianMonoidalCategory.lift_snd (𝟙 (TopCat.of X))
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
        (S := {(x, y)}) (T := {(y, x)})
        (fun _ hz ↦ Prod.swap_inj.1 (Set.mem_singleton_iff.1 hz)) q ≫
      localHomologyMap R ContinuousMap.prodSwap
        (S := {(y, x)}) (T := {(x, y)})
        (fun _ hz ↦ Prod.swap_inj.1 (Set.mem_singleton_iff.1 hz)) q =
        𝟙 _ :=
    localHomologyMap_comp_localHomologyMap_symm _ (Homeomorph.prodComm X Y) _ _ q
  rw [← Category.comp_id (localHomologyMulCrossAt μ x y 0 q q _), ← hid, reassoc_of% hs,
    BraidedCategory.braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc, reassoc_of% hr]
  exact (localHomologyMap_comp R _ _ _ _ q).trans
    (localHomologyMap_congr _ (ContinuousMap.ext fun _ ↦ rfl) _ _)

end PointClass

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
  simp only [localHomologyMulCrossAt_eq_comp_singularHomologyMap_prodComplSingletonIso,
    localHomologyMap_def, Category.assoc]
  exact TopCat.singularHomologyCrossRelPair_compl_singleton_mul_assoc x y z p q r pq qr n
    hpq hqr hn hn' μ hμ

end Assoc

end SymplecticGeometry

end
