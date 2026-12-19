/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic
import TauCeti.Algebra.BigOperators.Finset.SDiff

/-!
# The equivariant partial virtual complexes of a circle-equivariant implicit atlas

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a space `X` with an action
of the circle, let `𝒮` be an `S¹`-equivariant structure on it
(`SymplecticGeometry.CircleEquivariantAtlas`), and let `B` be a finite set of
indices. This file builds the equivariant analogue of Tau Ceti's partial virtual complexes
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`), with the equivariant chains of
`SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains` in place of singular chains.

* **The deformation pairs with both actions.** For a subset `K ⊆ X` invariant under the circle,
  the deformation pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` of Tau Ceti's `deformationPairFunctor`
  carries the action of the circle `deformationCircleAction`, which preserves the complement of
  the support `Z_K` and commutes with the action of `Γ_B`. So `Γ_B` acts on it by maps of circle
  pairs: `SymplecticGeometry.CircleEquivariantAtlas.deformationCirclePairFunctor`, a functor
  `SingleObj Γ_B ⥤ CirclePair`. The identity of `D_(I,J,B)` restricts the pair of `L` to that of
  `K ⊆ L` (`deformationCirclePairRestriction`), and for `I ⊆ I' ⊆ J' ⊆ J ⊆ B` the comparison map
  of deformation spaces, which commutes with the circle, is a map of these functors
  (`deformationCirclePairArrow`), as Tau Ceti's `deformationPairArrow` is.
  The comparison map, with no new obstruction coordinates, is packaged as a morphism of `TopCat`,
  `TauCeti.ImplicitAtlas.Core.deformationMapHom`, in the namespace of Tau Ceti's atlases.
* **Invariant equivariant chains.** For an action `L` of a monoid `G` on a coefficient object and
  an action `P` of `G` on a circle pair, the limit of `circleChains.diagonalAction L P` is the
  complex of `G`-invariant equivariant chains; it is a functor of `P`
  (`SymplecticGeometry.circleChains.invariantFunctor`), the analogue of Tau Ceti's
  `TauCeti.ImplicitAtlas.invariantChainsFunctor`.
* **The partial complexes.** `SymplecticGeometry.CircleEquivariantAtlas.partialVirtualComplex` is
  the K-presheaf of cochain complexes on the quotient `X/S¹`
  (`MulAction.orbitRel.Quotient Circle X`) whose value on a compact set `K` is the complex of
  `Γ_B`-invariant equivariant chains, with coefficients in Tau Ceti's dual orientation line
  `TauCeti.ImplicitAtlas.partialVirtualCoefficients`, of the deformation pair of the invariant set
  `π⁻¹(K) ⊆ X`, shifted by `-(d + m_B)`, `m_B = dim E_B`.
* **The interval arrows.** `partialVirtualComplexMap` is induced by the comparison maps, and the
  interval arrow `partialVirtualComplexArrow` is it multiplied by `|Γ_(J ∖ J')|⁻¹`, as in Tau
  Ceti's `TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`. The arrows are strictly
  functorial and form the interval diagram `partialVirtualDiagram`.

## Grading

The cone `circleChains` has the equivariant chains `C^{S¹}_{j-1}` in cochain degree `-j`, for
`j ≥ -1`; it is zero above cochain degree `1`. The shift by `-(d + m_B)` puts `C^{S¹}_{n-1}` in
cochain degree `d + m_B - n`, where Tau Ceti's partial complex has the singular chains `C_n`.
Before `Γ_B`-invariants are taken, the cohomology in degree `q` is thus the equivariant homology
`H^{S¹}_{d + m_B - q - 1}` of the deformation pair. The complexes are zero above degree
`d + m_B + 1`, one degree higher than Tau Ceti's, which the truncation of their totals must allow
for.

The constructions follow those of Tau Ceti's file
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic`: the definitions and proofs of
`partialVirtualComplex`, `partialVirtualComplexMap`, `partialVirtualComplexArrow` (with
`partialVirtualComplexArrow_self` and
`partialVirtualComplexArrow_comp_partialVirtualComplexArrow`), `partialVirtualDiagram`,
`deformationPairRestriction` and `deformationPairArrow` are adapted here, with circle pairs and the
equivariant chains `circleChains.diagonalAction` in place of topological pairs and
`TopPair.diagonalChainAction`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 8.4.2, with Definitions 4.2.5 and 4.2.6 for
  the non-equivariant complexes.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module Set
open TauCeti TauCeti.ImplicitAtlas Pointwise

universe u

/-! ### Comparison maps of deformation spaces as maps of spaces -/

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- The action of `g ∈ Γ_B` on `D_(I,J,B)` preserves the complement of the support of `K`. -/
theorem mapsTo_deformationAction_compl (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (g : (α : B) → Γ α) (K : Set X) :
    Set.MapsTo (TopCat.ofHom (𝒜.deformationAction I hJB g).toContinuousMap)
      (𝒜.deformationSupport I hJB K)ᶜ (𝒜.deformationSupport I hJB K)ᶜ :=
  fun p hp h ↦ hp ((deformationAction_mem_deformationSupport_iff g p).1 h)

/-- For `K ⊆ L`, the identity of `D_(I,J,B)` sends the complement of the support of `L` into the
complement of the support of `K`. -/
theorem mapsTo_id_compl_deformationSupport (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K L : Set X} (h : K ⊆ L) :
    Set.MapsTo (𝟙 (TopCat.of (𝒜.deformationSpace I hJB)) : _ ⟶ _)
      (𝒜.deformationSupport I hJB L)ᶜ (𝒜.deformationSupport I hJB K)ᶜ :=
  fun _ hp ↦ Set.compl_subset_compl.2 (deformationSupport_mono h) hp

/-- The comparison map `D_(I,J,B) ⟶ D_(I',J',B)`, with no new obstruction coordinates, as a
morphism of `TopCat`. -/
def deformationMapHom {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hJB : J ⊆ B) :
    TopCat.of (𝒜.deformationSpace I hJB) ⟶ TopCat.of (𝒜.deformationSpace I' (hJ'J.trans hJB)) :=
  TopCat.ofHom ⟨fun p ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0,
    continuous_deformationMap.comp (continuous_id.prodMk continuous_const)⟩

@[simp]
theorem deformationMapHom_apply {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (p : 𝒜.deformationSpace I hJB) :
    𝒜.deformationMapHom hII' hI'J' hJ'J hJB p =
      𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0 :=
  (rfl)

/-- The comparison map of deformation spaces sends the complement of the support of `K` into the
complement of its support. -/
theorem mapsTo_deformationMapHom {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : Set X) :
    Set.MapsTo (𝒜.deformationMapHom hII' hI'J' hJ'J hJB) (𝒜.deformationSupport I hJB K)ᶜ
      (𝒜.deformationSupport I' (hJ'J.trans hJB) K)ᶜ :=
  fun p hp h ↦ hp ((deformationMap_mem_deformationSupport_iff p 0).1 h).1

end TauCeti.ImplicitAtlas.Core

namespace SymplecticGeometry

/-! ### Invariant equivariant chains -/

namespace circleChains

variable (C : Type*) [Category* C] [HasCoproducts.{u} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C] {G : Type*} [Monoid G] [HasLimitsOfShape (SingleObj G) C]
  (L : SingleObj G ⥤ C)

/-- **Invariant equivariant chains.** For an action `L` of a monoid `G` on a coefficient object,
the functor that sends an action `P` of `G` on a circle pair to the limit of the diagonal action
`circleChains.diagonalAction L P` on its equivariant chains with coefficients in `L`, the complex
of invariant equivariant chains, and an equivariant map of circle pairs to the induced map. This
is the analogue for equivariant chains of the invariant chains of Tau Ceti's
`TauCeti.ImplicitAtlas.invariantChainsFunctor`. -/
-- Exposed so that its values are definitionally the limits of `diagonalAction`: the statement of
-- `invariantFunctor_obj` typechecks only then.
@[expose]
def invariantFunctor : (SingleObj G ⥤ CirclePair.{u}) ⥤ CochainComplex C ℤ :=
  Functor.prod' ((Functor.const _).obj L) (𝟭 _) ⋙ prodFunctorToFunctorProd _ _ _ ⋙
    (Functor.whiskeringRight _ _ _).obj (bifunctor C) ⋙ lim

variable {C}

@[simp]
lemma invariantFunctor_obj (P : SingleObj G ⥤ CirclePair.{u}) :
    (invariantFunctor C L).obj P = limit (diagonalAction L P) :=
  (rfl)

lemma invariantFunctor_map {P Q : SingleObj G ⥤ CirclePair.{u}} (τ : P ⟶ Q) :
    (invariantFunctor C L).map τ =
      lim.map (Functor.whiskerRight (NatTrans.prod' (𝟙 L) τ) (bifunctor C)) :=
  (rfl)

end circleChains

/-- The preimage under the quotient map `α → α ⧸ G` of a set of orbits is invariant under `G`. -/
theorem _root_.MulAction.smul_preimage_orbitRel_mk {G α : Type*} [Group G] [MulAction G α]
    (K : Set (MulAction.orbitRel.Quotient G α)) (g : G) :
    g • (Quotient.mk (MulAction.orbitRel G α) ⁻¹' K) =
      Quotient.mk (MulAction.orbitRel G α) ⁻¹' K := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, Set.mem_preimage, Set.mem_preimage,
    MulAction.orbitRel.Quotient.quotient_smul_eq]

namespace CircleEquivariantAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜)

/-! ### The deformation pairs as circle pairs -/

/-- The action `deformationCircleAction` of the circle on the deformation space `D_(I,J,B)`, as a
`MulAction`; it is meant to be used as a local instance. -/
abbrev deformationMulAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    MulAction Circle (TopCat.of (𝒜.deformationSpace I hJB)) :=
  MulAction.compHom _ (𝒮.deformationCircleAction I hJB)

/-- Under `deformationMulAction`, `z • p` is `deformationCircleAction I hJB z p`. -/
theorem deformation_smul_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (z : Circle)
    (p : TopCat.of (𝒜.deformationSpace I hJB)) :
    (letI := 𝒮.deformationMulAction I hJB; z • p) = 𝒮.deformationCircleAction I hJB z p :=
  (rfl)

/-- The action `deformationMulAction` of the circle on a deformation space is jointly
continuous. -/
theorem deformationContinuousSMul (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    letI := 𝒮.deformationMulAction I hJB
    ContinuousSMul Circle (TopCat.of (𝒜.deformationSpace I hJB)) :=
  letI := 𝒮.deformationMulAction I hJB
  ⟨𝒮.continuous_deformationCircleAction I hJB⟩

section Pairs

variable {K L : Set X} (hK : ∀ z : Circle, z • K = K) (hL : ∀ z : Circle, z • L = L)

include hK in
/-- For a set `K` invariant under the circle, the circle preserves the complement of the support
of `K` in `D_(I,J,B)`. -/
theorem mapsTo_smul_compl_deformationSupport (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (z : Circle) :
    letI := 𝒮.deformationMulAction I hJB
    Set.MapsTo (z • · : TopCat.of (𝒜.deformationSpace I hJB) → _) (𝒜.deformationSupport I hJB K)ᶜ
      (𝒜.deformationSupport I hJB K)ᶜ :=
  fun p hp h ↦ hp ((𝒮.deformationCircleAction_mem_deformationSupport_iff_of_smul_eq hK z p).1 h)

/-- The deformation pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` of a subset `K ⊆ X` invariant under the
circle, as a circle pair. -/
abbrev deformationCirclePair (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) : CirclePair.{u} :=
  letI := 𝒮.deformationMulAction I hJB
  haveI := 𝒮.deformationContinuousSMul I hJB
  CirclePair.of (TopCat.of (𝒜.deformationSpace I hJB)) (𝒜.deformationSupport I hJB K)ᶜ
    (𝒮.mapsTo_smul_compl_deformationSupport hK I hJB)

/-- The action of `g ∈ Γ_B` on `D_(I,J,B)` commutes with that of the circle, written with the
action `deformationMulAction`. -/
theorem deformationAction_smul (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α)
    (z : Circle) (p : TopCat.of (𝒜.deformationSpace I hJB)) :
    letI := 𝒮.deformationMulAction I hJB
    TopCat.ofHom (𝒜.deformationAction I hJB g).toContinuousMap (z • p) =
      z • TopCat.ofHom (𝒜.deformationAction I hJB g).toContinuousMap p :=
  (𝒮.deformationCircleAction_deformationAction z g p).symm

/-- The identity of `D_(I,J,B)` commutes with the circle; this is the statement that
`CirclePair.ofHom` asks for. -/
theorem id_smul_deformation (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (z : Circle)
    (p : TopCat.of (𝒜.deformationSpace I hJB)) :
    letI := 𝒮.deformationMulAction I hJB
    (𝟙 (TopCat.of (𝒜.deformationSpace I hJB)) : _ ⟶ _) (z • p) =
      z • (𝟙 (TopCat.of (𝒜.deformationSpace I hJB)) : _ ⟶ _) p :=
  (rfl)

/-- The element `g` of `Γ_B` acts on the deformation pair of an invariant set by the map of circle
pairs induced by `deformationAction g`, which commutes with the circle. -/
def deformationCirclePairAct (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α) :
    𝒮.deformationCirclePair hK I hJB ⟶ 𝒮.deformationCirclePair hK I hJB :=
  letI := 𝒮.deformationMulAction I hJB
  haveI := 𝒮.deformationContinuousSMul I hJB
  CirclePair.ofHom (TopCat.ofHom (𝒜.deformationAction I hJB g).toContinuousMap)
    (𝒮.deformationAction_smul I hJB g)
    (𝒜.mapsTo_deformationAction_compl I hJB g K)

theorem deformationCirclePairAct_one (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒮.deformationCirclePairAct hK I hJB 1 = 𝟙 _ := by
  have h : TopCat.ofHom (𝒜.deformationAction I hJB 1).toContinuousMap = 𝟙 _ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    simp
  simp only [deformationCirclePairAct, h, CirclePair.ofHom_id]

theorem deformationCirclePairAct_mul (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (g h : (α : B) → Γ α) :
    𝒮.deformationCirclePairAct hK I hJB (g * h) =
      𝒮.deformationCirclePairAct hK I hJB h ≫ 𝒮.deformationCirclePairAct hK I hJB g := by
  have h' : TopCat.ofHom (𝒜.deformationAction I hJB (g * h)).toContinuousMap =
      TopCat.ofHom (𝒜.deformationAction I hJB h).toContinuousMap ≫
        TopCat.ofHom (𝒜.deformationAction I hJB g).toContinuousMap := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    simp
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  rw [deformationCirclePairAct, deformationCirclePairAct, deformationCirclePairAct,
    CirclePair.ofHom_comp]
  simp only [h']

/-- **The deformation pair with the actions of `Γ_B` and of the circle.** For a subset `K ⊆ X`
invariant under the circle, the deformation pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` with the action of
the circle `deformationCircleAction`, on which `Γ_B` acts by maps of circle pairs through
`deformationAction`, as a functor `SingleObj Γ_B ⥤ CirclePair`.
It is the equivariant counterpart of Tau Ceti's `deformationPairFunctor`. -/
-- Exposed so that its values are definitionally the circle pairs `deformationCirclePair`: maps of
-- functors out of and into it typecheck only then.
@[expose]
def deformationCirclePairFunctor (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u} :=
  SingleObj.functor
    { toFun g := .of (𝒮.deformationCirclePairAct hK I hJB g)
      map_one' := End.ext (𝒮.deformationCirclePairAct_one hK I hJB)
      map_mul' g h := End.ext (𝒮.deformationCirclePairAct_mul hK I hJB g h) }

@[simp]
theorem deformationCirclePairFunctor_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    (𝒮.deformationCirclePairFunctor hK I hJB).obj Y = 𝒮.deformationCirclePair hK I hJB :=
  (rfl)

theorem deformationCirclePairFunctor_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (g : (α : B) → Γ α) :
    (𝒮.deformationCirclePairFunctor hK I hJB).map (X := SingleObj.star _) (Y := SingleObj.star _)
      g = 𝒮.deformationCirclePairAct hK I hJB g :=
  (rfl)

include hL in
/-- **Restriction of the deformation circle pairs.** For invariant sets `K ⊆ L`, the identity of
`D_(I,J,B)` is a map of circle pairs from the deformation pair of `L` to that of `K`, equivariant
for `Γ_B`, as Tau Ceti's `deformationPairRestriction` is. -/
def deformationCirclePairRestriction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (h : K ⊆ L) :
    𝒮.deformationCirclePairFunctor hL I hJB ⟶ 𝒮.deformationCirclePairFunctor hK I hJB where
  app _ :=
    letI := 𝒮.deformationMulAction I hJB
    haveI := 𝒮.deformationContinuousSMul I hJB
    CirclePair.ofHom (𝟙 _) (𝒮.id_smul_deformation I hJB)
      (𝒜.mapsTo_id_compl_deformationSupport I hJB h)
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    rw [deformationCirclePairFunctor_map, deformationCirclePairFunctor_map,
      deformationCirclePairAct, deformationCirclePairAct]
    let := 𝒮.deformationMulAction I hJB
    have := 𝒮.deformationContinuousSMul I hJB
    refine (CirclePair.ofHom_comp _ _ _ _ _ _).trans
      (Eq.trans ?_ (CirclePair.ofHom_comp _ _ _ _ _ _).symm)
    simp only [Category.id_comp, Category.comp_id]

theorem deformationCirclePairRestriction_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (h : K ⊆ L) (Y : SingleObj ((α : B) → Γ α)) :
    (𝒮.deformationCirclePairRestriction hK hL I hJB h).app Y =
      letI := 𝒮.deformationMulAction I hJB
      haveI := 𝒮.deformationContinuousSMul I hJB
      CirclePair.ofHom (𝟙 _) (𝒮.id_smul_deformation I hJB)
        (𝒜.mapsTo_id_compl_deformationSupport I hJB h) :=
  (rfl)

/-- The comparison map `D_(I,J,B) ⟶ D_(I',J',B)` of deformation spaces, with no new obstruction
coordinates, commutes with the action of the circle. -/
theorem deformationMap_deformationCircleAction {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (z : Circle) (p : 𝒜.deformationSpace I hJB) :
    𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl
        (𝒮.deformationCircleAction I hJB z p) 0 =
      𝒮.deformationCircleAction I' (hJ'J.trans hJB) z
        (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) := by
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_))
  · simp
  · simp
  · simp only [val_deformationCircleAction_apply, Core.val_deformationMap_snd_snd]
    exact 𝒮.footprintMap_circleAct hJ'J z ⟨_, _⟩ _

/-- The comparison map of deformation spaces commutes with the circle, written with the actions
`deformationMulAction`. -/
theorem deformationMapHom_smul {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (z : Circle) (p : TopCat.of (𝒜.deformationSpace I hJB)) :
    letI := 𝒮.deformationMulAction I hJB
    letI := 𝒮.deformationMulAction I' (hJ'J.trans hJB)
    𝒜.deformationMapHom hII' hI'J' hJ'J hJB (z • p) =
      z • 𝒜.deformationMapHom hII' hI'J' hJ'J hJB p :=
  𝒮.deformationMap_deformationCircleAction hII' hI'J' hJ'J hJB z p

/-- **The comparison of deformation circle pairs.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B` and an invariant set
`K`, the comparison map `D_(I,J,B) ⟶ D_(I',J',B)` is an equivariant map of circle pairs, as in Tau
Ceti's `deformationPairArrow`. -/
def deformationCirclePairArrow {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒮.deformationCirclePairFunctor hK I hJB ⟶
      𝒮.deformationCirclePairFunctor hK I' (hJ'J.trans hJB) where
  app _ :=
    letI := 𝒮.deformationMulAction I hJB
    haveI := 𝒮.deformationContinuousSMul I hJB
    letI := 𝒮.deformationMulAction I' (hJ'J.trans hJB)
    haveI := 𝒮.deformationContinuousSMul I' (hJ'J.trans hJB)
    CirclePair.ofHom (𝒜.deformationMapHom hII' hI'J' hJ'J hJB)
      (𝒮.deformationMapHom_smul hII' hI'J' hJ'J hJB)
      (𝒜.mapsTo_deformationMapHom hII' hI'J' hJ'J hJB K)
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    have h : TopCat.ofHom (𝒜.deformationAction I hJB g).toContinuousMap ≫
        𝒜.deformationMapHom hII' hI'J' hJ'J hJB = 𝒜.deformationMapHom hII' hI'J' hJ'J hJB ≫
          TopCat.ofHom (𝒜.deformationAction I' (hJ'J.trans hJB) g).toContinuousMap := by
      refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
      have h := 𝒜.deformationMap_deformationAction (hII' := hII') (hIJ' := hII'.trans hI'J')
        (hJ'J := hJ'J) (hBB' := subset_rfl) g p 0
      simp only [Pi.zero_apply, map_zero] at h
      rw [← Pi.zero_def] at h
      exact h
    rw [deformationCirclePairFunctor_map, deformationCirclePairFunctor_map,
      deformationCirclePairAct, deformationCirclePairAct]
    let := 𝒮.deformationMulAction I hJB
    have := 𝒮.deformationContinuousSMul I hJB
    let := 𝒮.deformationMulAction I' (hJ'J.trans hJB)
    have := 𝒮.deformationContinuousSMul I' (hJ'J.trans hJB)
    refine (CirclePair.ofHom_comp _ _ _ _ _ _).trans
      (Eq.trans ?_ (CirclePair.ofHom_comp _ _ _ _ _ _).symm)
    simp only [h]

theorem deformationCirclePairArrow_app {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α)) :
    (𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB).app Y =
      letI := 𝒮.deformationMulAction I hJB
      haveI := 𝒮.deformationContinuousSMul I hJB
      letI := 𝒮.deformationMulAction I' (hJ'J.trans hJB)
      haveI := 𝒮.deformationContinuousSMul I' (hJ'J.trans hJB)
      CirclePair.ofHom (𝒜.deformationMapHom hII' hI'J' hJ'J hJB)
        (𝒮.deformationMapHom_smul hII' hI'J' hJ'J hJB)
        (𝒜.mapsTo_deformationMapHom hII' hI'J' hJ'J hJB K) :=
  (rfl)

end Pairs

section PairLaws

variable {I I' I'' J J' J'' B : Finset A} {K L M : Set X} (hK : ∀ z : Circle, z • K = K)
  (hL : ∀ z : Circle, z • L = L) (hM : ∀ z : Circle, z • M = M)

@[simp]
theorem deformationCirclePairRestriction_refl (hJB : J ⊆ B) :
    𝒮.deformationCirclePairRestriction hK hK I hJB subset_rfl = 𝟙 _ := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  rw [deformationCirclePairRestriction_app, NatTrans.id_app]
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  exact CirclePair.ofHom_id _ _

@[reassoc (attr := simp)]
theorem deformationCirclePairRestriction_comp_deformationCirclePairRestriction (hJB : J ⊆ B)
    (h₁ : K ⊆ L) (h₂ : L ⊆ M) :
    𝒮.deformationCirclePairRestriction hL hM I hJB h₂ ≫
        𝒮.deformationCirclePairRestriction hK hL I hJB h₁ =
      𝒮.deformationCirclePairRestriction hK hM I hJB (h₁.trans h₂) := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  rw [NatTrans.comp_app, deformationCirclePairRestriction_app,
    deformationCirclePairRestriction_app, deformationCirclePairRestriction_app]
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  exact (CirclePair.ofHom_comp _ _ _ _ _ _).trans (by simp only [Category.comp_id])

@[reassoc]
theorem deformationCirclePairRestriction_comp_deformationCirclePairArrow (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (h : K ⊆ L) :
    𝒮.deformationCirclePairRestriction hK hL I hJB h ≫
        𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB =
      𝒮.deformationCirclePairArrow hL hII' hI'J' hJ'J hJB ≫
        𝒮.deformationCirclePairRestriction hK hL I' (hJ'J.trans hJB) h := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, deformationCirclePairRestriction_app,
    deformationCirclePairRestriction_app, deformationCirclePairArrow_app,
    deformationCirclePairArrow_app]
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  let := 𝒮.deformationMulAction I' (hJ'J.trans hJB)
  have := 𝒮.deformationContinuousSMul I' (hJ'J.trans hJB)
  refine (CirclePair.ofHom_comp _ _ _ _ _ _).trans
    (Eq.trans ?_ (CirclePair.ofHom_comp _ _ _ _ _ _).symm)
  simp only [Category.id_comp, Category.comp_id]

@[simp]
theorem deformationCirclePairArrow_self (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒮.deformationCirclePairArrow hK subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
  have h : 𝒜.deformationMapHom subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Core.deformationMap_self hIJ p 0
  refine NatTrans.ext (funext fun Y ↦ ?_)
  rw [deformationCirclePairArrow_app, NatTrans.id_app]
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  refine Eq.trans ?_ (CirclePair.ofHom_id (𝒮.id_smul_deformation I hJB) fun _ hp ↦ hp)
  simp only [h]
  rfl

@[reassoc (attr := simp)]
theorem deformationCirclePairArrow_comp_deformationCirclePairArrow (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') (hJB : J ⊆ B) :
    𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB ≫
        𝒮.deformationCirclePairArrow hK hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
      𝒮.deformationCirclePairArrow hK (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB := by
  have h : 𝒜.deformationMapHom hII' hI'J' hJ'J hJB ≫
      𝒜.deformationMapHom hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
        𝒜.deformationMapHom (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact 𝒜.deformationMap_deformationMap _ _ _ subset_rfl p 0 0 0 rfl rfl
  refine NatTrans.ext (funext fun Y ↦ ?_)
  rw [NatTrans.comp_app, deformationCirclePairArrow_app, deformationCirclePairArrow_app,
    deformationCirclePairArrow_app]
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  let := 𝒮.deformationMulAction I' (hJ'J.trans hJB)
  have := 𝒮.deformationContinuousSMul I' (hJ'J.trans hJB)
  let := 𝒮.deformationMulAction I'' (hJ''J'.trans (hJ'J.trans hJB))
  have := 𝒮.deformationContinuousSMul I'' (hJ''J'.trans (hJ'J.trans hJB))
  exact (CirclePair.ofHom_comp _ _ _ _ _ _).trans (by simp only [h])

end PairLaws

/-! ### The deformation circle pairs as a K-presheaf on the quotient -/

variable (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)

/-- **The deformation circle pairs as a K-presheaf on `X/S¹`**: on a compact set `K` of the
quotient, the deformation circle pair of its preimage `π⁻¹(K) ⊆ X`, which is invariant, with the
action of `Γ_B`; the restrictions are `deformationCirclePairRestriction`. -/
-- Exposed so that its values are definitionally the deformation circle pairs: the partial virtual
-- complex is defined through it, and its values typecheck against those pairs only then.
@[expose]
def deformationCirclePairPresheaf :
    (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ ⥤
      (SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u}) where
  obj K :=
    𝒮.deformationCirclePairFunctor (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) I hJB
  map h := 𝒮.deformationCirclePairRestriction (MulAction.smul_preimage_orbitRel_mk _)
    (MulAction.smul_preimage_orbitRel_mk _) I hJB
    (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop)))
  map_id _ := 𝒮.deformationCirclePairRestriction_refl _ hJB
  map_comp _ _ :=
    (𝒮.deformationCirclePairRestriction_comp_deformationCirclePairRestriction _ _ _ hJB _ _).symm

@[simp]
theorem deformationCirclePairPresheaf_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.deformationCirclePairPresheaf I hJB).obj K =
      𝒮.deformationCirclePairFunctor (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) I hJB :=
  (rfl)

theorem deformationCirclePairPresheaf_map
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L) :
    (𝒮.deformationCirclePairPresheaf I hJB).map h =
      𝒮.deformationCirclePairRestriction (MulAction.smul_preimage_orbitRel_mk _)
        (MulAction.smul_preimage_orbitRel_mk _) I hJB
        (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop))) :=
  (rfl)

variable {I}

/-- The comparisons of deformation circle pairs, for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, as a map of the
K-presheaves of deformation circle pairs. -/
def deformationCirclePairPresheafArrow {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) :
    𝒮.deformationCirclePairPresheaf I hJB ⟶ 𝒮.deformationCirclePairPresheaf I' (hJ'J.trans hJB)
    where
  app K := by
    exact 𝒮.deformationCirclePairArrow (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _))
      hII' hI'J' hJ'J hJB
  naturality _ _ h := by
    exact 𝒮.deformationCirclePairRestriction_comp_deformationCirclePairArrow _ _ hII' hI'J' hJ'J
      hJB (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop)))

theorem deformationCirclePairPresheafArrow_app {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.deformationCirclePairPresheafArrow hJB hII' hI'J' hJ'J).app K =
      𝒮.deformationCirclePairArrow (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) hII'
        hI'J' hJ'J hJB := by
  -- The two sides agree by definition, but elaborating `(rfl)` against them fails to unify the
  -- values of `deformationCirclePairPresheaf` with the deformation circle pairs; `exact` succeeds.
  exact rfl

@[simp]
theorem deformationCirclePairPresheafArrow_self (hIJ : I ⊆ J) :
    𝒮.deformationCirclePairPresheafArrow hJB subset_rfl hIJ subset_rfl = 𝟙 _ :=
  NatTrans.ext (funext fun K ↦ by
    exact 𝒮.deformationCirclePairArrow_self (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _))
      hIJ hJB)

@[reassoc (attr := simp)]
theorem deformationCirclePairPresheafArrow_comp_deformationCirclePairPresheafArrow
    {I' I'' J' J'' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'') (hJ''J' : J'' ⊆ J') :
    𝒮.deformationCirclePairPresheafArrow hJB hII' hI'J' hJ'J ≫
        𝒮.deformationCirclePairPresheafArrow (hJ'J.trans hJB) hI'I'' hI''J'' hJ''J' =
      𝒮.deformationCirclePairPresheafArrow hJB (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) :=
  NatTrans.ext (funext fun K ↦ by
    exact 𝒮.deformationCirclePairArrow_comp_deformationCirclePairArrow
      (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) hII' hI'J' hJ'J hI'I'' hI''J''
      hJ''J' hJB)

/-! ### The equivariant partial virtual complexes -/

variable (k : Type u) [CommRing k]

variable (ρ) in
/-- The functor that sends a circle pair with an action of `Γ_B` to its complex of
`Γ_B`-invariant equivariant chains with coefficients in the dual orientation line `o_(E_B)^∨`
(`TauCeti.ImplicitAtlas.partialVirtualCoefficients`), shifted by `-(d + m_B)`, `m_B = dim E_B`,
so that the equivariant chains `C^{S¹}_{n-1}` sit in cochain degree `d + m_B - n`. -/
abbrev partialVirtualChainsFunctor (d : ℤ) (B : Finset A) :
    (SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u}) ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  circleChains.invariantFunctor (ModuleCat.{u} k) (partialVirtualCoefficients ρ k B) ⋙
    shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-(d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))

variable (I)

/-- **The equivariant partial virtual complex** of a circle-equivariant implicit atlas of virtual
dimension `d`, for `I ⊆ J ⊆ B` (Pardon, Definition 8.4.2): the K-presheaf of cochain complexes on
the quotient `X/S¹` whose value on a compact set `K` is the complex of `Γ_B`-invariant equivariant
chains of the deformation pair `(D_(I,J,B), D_(I,J,B) ∖ Z_(π⁻¹(K)))`, with coefficients in the dual
orientation line `o_(E_B)^∨`, shifted so that `C^{S¹}_{n-1}` sits in cochain degree
`d + m_B - n`, `m_B = dim E_B`. Its restrictions are induced by the identity of the deformation
space. It is the equivariant analogue of Tau Ceti's
`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`, with the cone `circleChains.diagonalAction` of
the Borel projection in place of the singular chains. -/
-- Exposed so that its values are definitionally the shifted limits: the statement of
-- `partialVirtualComplexMap_app`, a map between values, typechecks only then.
@[expose]
def partialVirtualComplex :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
      (TopCat.of (MulAction.orbitRel.Quotient Circle X)) :=
  𝒮.deformationCirclePairPresheaf I hJB ⋙ partialVirtualChainsFunctor ρ k d B

/-- The value of the equivariant partial virtual complex on a compact set `K` of `X/S¹` is the
limit of the diagonal action of `Γ_B` on the equivariant chains of the deformation pair of
`π⁻¹(K)`, shifted by `-(d + m_B)`. -/
@[simp]
theorem partialVirtualComplex_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.partialVirtualComplex I hJB k).obj K =
      (limit (circleChains.diagonalAction (partialVirtualCoefficients ρ k B)
        (𝒮.deformationCirclePairFunctor (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _))
          I hJB)))⟦-(d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))⟧ :=
  (rfl)

/-- The restrictions of the equivariant partial virtual complex are induced by the restrictions of
the deformation circle pairs. -/
theorem partialVirtualComplex_map
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L) :
    (𝒮.partialVirtualComplex I hJB k).map h = (partialVirtualChainsFunctor ρ k d B).map
      (𝒮.deformationCirclePairRestriction (MulAction.smul_preimage_orbitRel_mk _)
        (MulAction.smul_preimage_orbitRel_mk _) I hJB
        (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop)))) :=
  (rfl)

variable {I}

/-- **The comparison of equivariant partial virtual complexes** `R_IJ ⟶ R_I'J'`, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`, induced by the comparison maps of the deformation circle pairs, without
weight, as Tau Ceti's `TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`. -/
def partialVirtualComplexMap {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) :
    𝒮.partialVirtualComplex I hJB k ⟶ 𝒮.partialVirtualComplex I' (hJ'J.trans hJB) k :=
  Functor.whiskerRight (𝒮.deformationCirclePairPresheafArrow hJB hII' hI'J' hJ'J)
    (partialVirtualChainsFunctor ρ k d B)

theorem partialVirtualComplexMap_app {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.partialVirtualComplexMap hJB k hII' hI'J' hJ'J).app K =
      (partialVirtualChainsFunctor ρ k d B).map
        (𝒮.deformationCirclePairArrow (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _))
          hII' hI'J' hJ'J hJB) :=
  (rfl)

/-- The comparison of an equivariant partial virtual complex with itself is the identity. -/
@[simp]
theorem partialVirtualComplexMap_self (hIJ : I ⊆ J) :
    𝒮.partialVirtualComplexMap hJB k subset_rfl hIJ subset_rfl = 𝟙 _ := by
  rw [partialVirtualComplexMap, deformationCirclePairPresheafArrow_self, Functor.whiskerRight_id']
  rfl

/-- Comparisons of equivariant partial virtual complexes compose. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexMap_comp_partialVirtualComplexMap {I' I'' J' J'' : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') :
    𝒮.partialVirtualComplexMap hJB k hII' hI'J' hJ'J ≫
        𝒮.partialVirtualComplexMap (hJ'J.trans hJB) k hI'I'' hI''J'' hJ''J' =
      𝒮.partialVirtualComplexMap hJB k (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) := by
  exact (Functor.whiskerRight_comp _ _ _).symm.trans (by
    rw [deformationCirclePairPresheafArrow_comp_deformationCirclePairPresheafArrow]; rfl)

/-! ### The weighted interval arrows -/

variable (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The interval arrow** `R_IJ ⟶ R_I'J'` of the equivariant partial virtual complexes, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`: the comparison `partialVirtualComplexMap` multiplied by
`|Γ_(J ∖ J')|⁻¹ = ∏_(α ∈ J ∖ J') |Γ_α|⁻¹`, for coefficients in a commutative ring `k` in which the
orders of the isotropy groups are units (`hΓ`), as Tau Ceti's
`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow` is weighted. -/
def partialVirtualComplexArrow {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) :
    𝒮.partialVirtualComplex I hJB k ⟶ 𝒮.partialVirtualComplex I' (hJ'J.trans hJB) k :=
  (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ : k) • 𝒮.partialVirtualComplexMap hJB k hII' hI'J' hJ'J

theorem partialVirtualComplexArrow_def {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) :
    𝒮.partialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J =
      (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ : k) • 𝒮.partialVirtualComplexMap hJB k hII' hI'J' hJ'J :=
  (rfl)

/-- **The interval arrow of an interval to itself is the identity**: its weight is
`|Γ_∅|⁻¹ = 1`. -/
@[simp]
theorem partialVirtualComplexArrow_self (hIJ : I ⊆ J) :
    𝒮.partialVirtualComplexArrow hJB k hΓ subset_rfl hIJ subset_rfl = 𝟙 _ := by
  simp [partialVirtualComplexArrow_def]

/-- **The interval arrows compose**, for `I ⊆ I' ⊆ I'' ⊆ J'' ⊆ J' ⊆ J ⊆ B`: the comparisons
compose, and the weights multiply, since `J ∖ J''` is the disjoint union of `J ∖ J'` and
`J' ∖ J''`. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexArrow_comp_partialVirtualComplexArrow {I' I'' J' J'' : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') :
    𝒮.partialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J ≫
        𝒮.partialVirtualComplexArrow (hJ'J.trans hJB) k hΓ hI'I'' hI''J'' hJ''J' =
      𝒮.partialVirtualComplexArrow hJB k hΓ (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) := by
  simp [partialVirtualComplexArrow_def, smul_smul, ← Units.val_mul, ← mul_inv_rev,
    Finset.prod_sdiff_mul_prod_sdiff hJ'J hJ''J']

variable (B) in
/-- **The interval diagram of equivariant partial virtual complexes** of a finite set `B` of
indices: the equivariant partial virtual complex `R_IJ` on each interval `I ⊆ J` of subsets of
`B`, and the weighted interval arrow on each inclusion of intervals `I ⊆ I' ⊆ J' ⊆ J`, as Tau
Ceti's `TauCeti.ImplicitAtlas.Core.partialVirtualDiagram`. -/
-- Exposed so that its values are definitionally the partial virtual complexes: the statement of
-- `partialVirtualDiagram_map`, a map between values, typechecks only then.
@[expose]
def partialVirtualDiagram :
    IntervalDiagram (Set.Iic B)
      (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
        (TopCat.of (MulAction.orbitRel.Quotient Circle X))) where
  obj x := 𝒮.partialVirtualComplex x.unop.fst.val x.unop.snd.property k
  map {x y} f := 𝒮.partialVirtualComplexArrow x.unop.snd.property k hΓ
    (NonemptyInterval.le_def.1 (leOfHom f.unop)).1 y.unop.fst_le_snd
    (NonemptyInterval.le_def.1 (leOfHom f.unop)).2
  map_id _ := 𝒮.partialVirtualComplexArrow_self _ k hΓ _
  map_comp _ _ :=
    (𝒮.partialVirtualComplexArrow_comp_partialVirtualComplexArrow _ k hΓ _ _ _ _ _ _).symm

@[simp]
theorem partialVirtualDiagram_obj (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒮.partialVirtualDiagram B k hΓ).obj x =
      𝒮.partialVirtualComplex x.unop.fst.val x.unop.snd.property k :=
  (rfl)

theorem partialVirtualDiagram_map {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ} (f : x ⟶ y) :
    (𝒮.partialVirtualDiagram B k hΓ).map f =
      𝒮.partialVirtualComplexArrow x.unop.snd.property k hΓ
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).1 y.unop.fst_le_snd
        (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 :=
  (rfl)

end CircleEquivariantAtlas

end SymplecticGeometry
