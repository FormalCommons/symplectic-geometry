/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.GroupTheory.GroupAction.Quotient
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic
public import SymplecticGeometry.Topology.Category.TopCat.OrbitQuotient
public import SymplecticGeometry.Topology.Sets.Compacts
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic
public import TauCeti.Topology.Sheaves.KSheaf.IntervalDiagram
import SymplecticGeometry.Algebra.Homology.Embedding.IsSupported
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Vertex
import TauCeti.Algebra.BigOperators.Finset.SDiff

/-!
# The equivariant virtual complexes of a circle-equivariant implicit atlas

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a space `X` with an action
of the circle, let `𝒮` be an `S¹`-equivariant structure on it
(`SymplecticGeometry.CircleEquivariantAtlas`), and let `B` be a finite set of
indices. This file builds the equivariant analogue of Tau Ceti's partial virtual complexes
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`) and of their total, the virtual complex
(`TauCeti.ImplicitAtlas.Core.virtualComplex`), with the equivariant chains of
`SymplecticGeometry.Topology.ImplicitAtlas.Circle.Chains.Basic` in place of singular chains.

* **The deformation pairs with both actions.** For a subset `K ⊆ X` invariant under the circle,
  the deformation pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` of Tau Ceti's `deformationPairFunctor`
  carries the action of the circle `deformationCircleAction` (from `Circle/Basic.lean`), which
  commutes with the action of `Γ_B`. So `Γ_B` acts on it by maps of circle pairs:
  `SymplecticGeometry.CircleEquivariantAtlas.deformationCirclePairFunctor`, a functor
  `SingleObj Γ_B ⥤ CirclePair`, the functor `CirclePair.ofActionFunctor` of the two actions.
  Tau Ceti's restrictions `deformationPairRestriction` and comparisons `deformationPairArrow`
  commute with the circle too, and are maps of these functors
  (`deformationCirclePairRestriction`, `deformationCirclePairArrow`). The restrictions are
  `CirclePair.ofActionFunctorMap`, and on compact sets of `X/S¹` the deformation circle pairs
  form the K-presheaf `deformationCirclePairPresheaf`, which is `CirclePair.supportPairPresheaf`
  of the supports in `D_(I,J,B)`, so that their functor and presheaf laws are those of
  `Topology/Category/CirclePair.lean`. The comparisons are `CirclePair.ofActionFunctorHom` of
  Tau Ceti's comparison map, so their image under the faithful functor `CirclePair.forget` is
  Tau Ceti's comparison, and their laws are Tau Ceti's; the equivariance of that map under `Γ_B`
  is proved as in the naturality of Tau Ceti's `deformationPairArrow`. As in
  `Topology/Category/CirclePair.lean`, each pointwise `simp` lemma about them comes in two
  forms: one for points typed as `D_(I,J,B)`, and a primed one for points typed as the ambient
  space of the circle pair, which goes through the identifications
  `deformationCirclePairHomeomorph` and `deformationCirclePairFunctorHomeomorph`; with the primed
  forms, `ext; simp` proves their laws. Lemmas such as
  `forget_obj_deformationCirclePair_fst_eq_iff`, proved by `Iff.rfl`, retype an equation between
  points of `D_(I,J,B)` stated in that ambient space as one in `D_(I,J,B)`, so that plain `simp`
  closes such goals in either type.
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
* **The relative equivariant virtual complex.** `virtualComplex` is the flag total of
  `partialVirtualDiagram` (`TopCat.KPresheaf.intervalDiagramTotal`), the equivariant virtual
  cochains relative to the boundary `C_(S¹,vir)(− rel ∂; B)`, a K-presheaf on `X/S¹`. The total
  is formed in chain degrees, from the diagram `partialVirtualChainDiagram` of the partial
  complexes restricted along `ComplexShape.embeddingUpIntLE (d + m_B + 1)`, and extended back to
  `ℤ`. The one-vertex flag of the top interval `(B, B)` gives the inclusion
  `virtualComplexTopι : R_BB ⟶ C_(S¹,vir)(− rel ∂; B)`.

## Grading

The cone `circleChains` has the equivariant chains `C^{S¹}_{j-1}` in cochain degree `-j`, for
`j ≥ -1`; it is zero above cochain degree `1`. The shift by `-(d + m_B)` puts `C^{S¹}_{n-1}` in
cochain degree `d + m_B - n`, where Tau Ceti's partial complex has the singular chains `C_n`.
Before `Γ_B`-invariants are taken, the cohomology in degree `q` is thus the equivariant homology
`H^{S¹}_{d + m_B - q - 1}` of the deformation pair. The complexes are zero above degree
`d + m_B + 1`, one degree higher than Tau Ceti's
(`SymplecticGeometry.CircleEquivariantAtlas.isZero_partialVirtualComplex_obj_X`). So the totals
are truncated at `N = d + m_B + 1` rather than at Tau Ceti's `d + m_B`: restricting the partial
complexes to the cochain degrees `≤ N` then loses nothing. The instance
`isStrictlyLE_partialVirtualComplex_obj`, as Tau Ceti's
`isStrictlySupported_invariantChainsFunctor_obj`, says that they are `IsStrictlyLE N`, so that
their projections `HomologicalComplex.πStupidTrunc` are isomorphisms. It comes through
Mathlib's `CochainComplex.isStrictlyLE_shift` from the instances
`circleChains.isStrictlyLE_chainsFunctor_obj`, `circleChains.isStrictlyLE_bifunctor_obj` and
`circleChains.isStrictlyLE_invariantFunctor_obj`, which say that the complexes before the shift are
`IsStrictlyLE 1`.

The constructions follow those of Tau Ceti's file
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic`: the definitions and proofs of
`partialVirtualComplex`, `partialVirtualComplexMap`, `partialVirtualComplexArrow` (with
`partialVirtualComplexArrow_self` and
`partialVirtualComplexArrow_comp_partialVirtualComplexArrow`) and `partialVirtualDiagram` are
adapted here, with circle pairs and the equivariant chains `circleChains.diagonalAction` in place
of topological pairs and `TopPair.diagonalChainAction`; so is that of Tau Ceti's
`TauCeti.ImplicitAtlas.isZero_invariantChainsFunctor_obj_of_surjective`, the vanishing of the
invariant chains of a pair whose subspace is everything, as
`circleChains.isZero_invariantFunctor_obj_of_surjective`. Those of `partialVirtualChainDiagram`,
`virtualComplex` and `virtualComplexTopι` are adapted from Tau Ceti's file
`TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic`, with the truncation degree `d + m_B + 1` in
place of `d + m_B`; `virtualComplexTopι` is the instance of the generic inclusion of a vertex
`TopCat.KPresheaf.intervalDiagramTotalVertexι`, at the top vertex `⊤ = B`.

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
-- `invariantFunctor_obj` typechecks only then. Its values are given as those limits, and it is
-- implicitly reducible, so that they match the sources of the projections `limit.π` reducibly: a
-- map out of a value composes with a projection and reassociates, as in
-- `circleChains.invariantTransfer_app_comp_map_π_assoc`.
@[expose, implicit_reducible]
def invariantFunctor : (SingleObj G ⥤ CirclePair.{u}) ⥤ CochainComplex C ℤ where
  obj P := limit (diagonalAction L P)
  map τ := lim.map (Functor.whiskerRight (NatTrans.prod' (𝟙 L) τ) (bifunctor C))
  map_id P := (congrArg lim.map (Functor.whiskerRight_id' (bifunctor C))).trans
    (lim.map_id (diagonalAction L P))
  map_comp τ τ' := (congrArg lim.map ((congrArg (Functor.whiskerRight · (bifunctor C))
      (by ext <;> simp : NatTrans.prod' (𝟙 L) (τ ≫ τ') =
        NatTrans.prod' (𝟙 L) τ ≫ NatTrans.prod' (𝟙 L) τ')).trans
      (Functor.whiskerRight_comp _ _ _))).trans (lim.map_comp _ _)

variable {C}

@[simp]
lemma invariantFunctor_obj (P : SingleObj G ⥤ CirclePair.{u}) :
    (invariantFunctor C L).obj P = limit (diagonalAction L P) :=
  (rfl)

lemma invariantFunctor_map {P Q : SingleObj G ⥤ CirclePair.{u}} (τ : P ⟶ Q) :
    (invariantFunctor C L).map τ =
      lim.map (Functor.whiskerRight (NatTrans.prod' (𝟙 L) τ) (bifunctor C)) :=
  (rfl)

/-- The complex of invariant equivariant chains is zero in the cochain degrees `n ≥ 2`: it is
a limit of values of the cone `circleChains.bifunctor`, which are
(`circleChains.isStrictlyLE_bifunctor_obj`), and such a limit is too
(`HomologicalComplex.isStrictlySupported_limit`). -/
instance isStrictlyLE_invariantFunctor_obj (P : SingleObj G ⥤ CirclePair.{u}) :
    CochainComplex.IsStrictlyLE ((invariantFunctor C L).obj P) 1 := by
  rw [invariantFunctor_obj]
  have (Y : SingleObj G) : ((diagonalAction L P).obj Y).IsStrictlyLE 1 := by
    rw [diagonalAction_obj]
    infer_instance
  infer_instance

/-- The complex of invariant equivariant chains vanishes on an action of `G` on a circle pair whose
subspace is everything, since the cone of the Borel projection does
(`circleChains.isZero_bifunctor_obj_of_surjective`). -/
lemma isZero_invariantFunctor_obj_of_surjective {P : SingleObj G ⥤ CirclePair.{u}}
    (hP : Function.Surjective (CirclePair.forget.obj (P.obj (SingleObj.star G))).map) :
    IsZero ((invariantFunctor C L).obj P) := by
  rw [invariantFunctor_obj]
  exact (IsZero.iff_id_eq_zero _).2 <| limit.hom_ext fun j ↦ IsZero.eq_of_tgt
    (isZero_bifunctor_obj_of_surjective (L.obj j) hP) _ _

end circleChains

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

section Pairs

variable {K L : Set X} (hK : ∀ z : Circle, z • K = K) (hL : ∀ z : Circle, z • L = L)

/-- The deformation pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` of a subset `K ⊆ X` invariant under the
circle, as a circle pair. -/
-- Exposed so that the pair underlying it is definitionally Tau Ceti's deformation pair: the maps
-- of these circle pairs are maps of Tau Ceti's deformation pairs under `CirclePair.forget` only
-- then.
@[expose]
def deformationCirclePair (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) : CirclePair.{u} :=
  @CirclePair.of (TopCat.of (𝒜.deformationSpace I hJB)) (𝒮.deformationMulAction I hJB)
    (𝒮.deformationContinuousSMul I hJB) (𝒜.deformationSupport I hJB K)ᶜ
    (𝒮.mapsTo_smul_compl_deformationSupport hK I hJB)

/-- The ambient space of the deformation circle pair of `K` is `D_(I,J,B)`: the identity of
`D_(I,J,B)`, read as a homeomorphism from the ambient space of the pair underlying
`deformationCirclePair`. As for `CirclePair.ofHomeomorph`, the two types agree only after
unfolding, so the pointwise lemmas about points typed as that ambient space, such as those that
`ext` produces, go through it. -/
def deformationCirclePairHomeomorph (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (CirclePair.forget.obj (𝒮.deformationCirclePair hK I hJB)).fst ≃ₜ 𝒜.deformationSpace I hJB :=
  Homeomorph.refl _

-- Not `@[simp]`: the right side puts a point typed as one space where the other is expected,
-- which `simp` cannot see through, as for `CirclePair.ofHomeomorph_apply`.
theorem deformationCirclePairHomeomorph_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (p : (CirclePair.forget.obj (𝒮.deformationCirclePair hK I hJB)).fst) :
    𝒮.deformationCirclePairHomeomorph hK I hJB p = p :=
  (rfl)

theorem deformationCirclePairHomeomorph_symm_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (p : 𝒜.deformationSpace I hJB) : (𝒮.deformationCirclePairHomeomorph hK I hJB).symm p = p :=
  (rfl)

/-- An equation between points of `D_(I,J,B)`, read in the ambient space of the pair underlying
`deformationCirclePair`, is one in `D_(I,J,B)`. As a `simp` lemma it retypes such an equation, so
that `simp` closes it once its two sides agree, as `CirclePair.forget_obj_of_fst_eq_iff` does for
the circle pairs `CirclePair.of`. -/
@[simp]
theorem forget_obj_deformationCirclePair_fst_eq_iff (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (a b : 𝒜.deformationSpace I hJB) :
    Eq (α := (CirclePair.forget.obj (𝒮.deformationCirclePair hK I hJB)).fst) a b ↔ a = b :=
  Iff.rfl

/-- The circle acts on the deformation circle pair of `K` by `deformationCircleAction`. -/
@[simp]
theorem act_deformationCirclePair_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (z : Circle) (p : 𝒜.deformationSpace I hJB) :
    Eq (α := 𝒜.deformationSpace I hJB)
      (TopPair.Hom.fst (CirclePair.act (𝒮.deformationCirclePair hK I hJB) z) p)
      (𝒮.deformationCircleAction I hJB z p) :=
  letI := 𝒮.deformationMulAction I hJB
  haveI := 𝒮.deformationContinuousSMul I hJB
  (CirclePair.of_act_fst_apply _ _ (𝒮.mapsTo_smul_compl_deformationSupport hK I hJB) z p).trans
    (𝒮.deformation_smul_def I hJB z p)

/-- The circle acts on the deformation circle pair of `K` by `deformationCircleAction`, read
through `deformationCirclePairHomeomorph`. Unlike `act_deformationCirclePair_fst_apply`, this
applies to `p` typed as a point of the ambient space of the pair underlying
`deformationCirclePair`. -/
@[simp]
theorem act_deformationCirclePair_fst_apply' (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (z : Circle) (p : (CirclePair.forget.obj (𝒮.deformationCirclePair hK I hJB)).fst) :
    TopPair.Hom.fst (CirclePair.act (𝒮.deformationCirclePair hK I hJB) z) p =
      (𝒮.deformationCirclePairHomeomorph hK I hJB).symm
        (𝒮.deformationCircleAction I hJB z (𝒮.deformationCirclePairHomeomorph hK I hJB p)) :=
  𝒮.act_deformationCirclePair_fst_apply hK I hJB z p

/-- **The deformation pair with the actions of `Γ_B` and of the circle.** For a subset `K ⊆ X`
invariant under the circle, the deformation pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` with the action of
the circle `deformationCircleAction`, on which `g ∈ Γ_B` acts by `deformationAction g`, a map of
circle pairs since the two actions commute, as a functor `SingleObj Γ_B ⥤ CirclePair`: the functor
`CirclePair.ofActionFunctor` of these actions. -/
-- Exposed so that its values are definitionally the circle pairs `deformationCirclePair`: maps of
-- functors out of and into it typecheck only then.
@[expose]
def deformationCirclePairFunctor (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u} :=
  @CirclePair.ofActionFunctor _ _ (TopCat.of (𝒜.deformationSpace I hJB))
    (𝒮.deformationMulAction I hJB) (𝒮.deformationContinuousSMul I hJB) _ _
    (𝒮.deformationSMulCommClass I hJB) (𝒜.deformationSupport I hJB K)ᶜ
    (𝒮.mapsTo_smul_compl_deformationSupport hK I hJB)
    fun g p hp ↦ (Core.deformationAction_mem_deformationSupport_iff g p).not.2 hp

@[simp]
theorem deformationCirclePairFunctor_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    (𝒮.deformationCirclePairFunctor hK I hJB).obj Y = 𝒮.deformationCirclePair hK I hJB :=
  (rfl)

/-- The ambient space of the values of `deformationCirclePairFunctor` is `D_(I,J,B)`: the identity
of `D_(I,J,B)`, read as a homeomorphism from the ambient space of the pair underlying the value at
`Y`. This is `deformationCirclePairHomeomorph` for points typed as those that `ext` produces on
maps of these functors, which `simp` cannot retype as points of `deformationCirclePair`. -/
def deformationCirclePairFunctorHomeomorph (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    (CirclePair.forget.obj ((𝒮.deformationCirclePairFunctor hK I hJB).obj Y)).fst ≃ₜ
      𝒜.deformationSpace I hJB :=
  Homeomorph.refl _

-- Not `@[simp]`: the right side puts a point typed as one space where the other is expected,
-- which `simp` cannot see through, as for `CirclePair.ofHomeomorph_apply`.
theorem deformationCirclePairFunctorHomeomorph_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α))
    (p : (CirclePair.forget.obj ((𝒮.deformationCirclePairFunctor hK I hJB).obj Y)).fst) :
    𝒮.deformationCirclePairFunctorHomeomorph hK I hJB Y p = p :=
  (rfl)

theorem deformationCirclePairFunctorHomeomorph_symm_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.deformationSpace I hJB) :
    (𝒮.deformationCirclePairFunctorHomeomorph hK I hJB Y).symm p = p :=
  (rfl)

/-- An equation between points of `D_(I,J,B)`, read in the ambient space of the pair underlying the
value of `deformationCirclePairFunctor` at `Y`, is one in `D_(I,J,B)`, as in
`forget_obj_deformationCirclePair_fst_eq_iff`. -/
@[simp]
theorem forget_obj_deformationCirclePairFunctor_obj_fst_eq_iff (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α)) (a b : 𝒜.deformationSpace I hJB) :
    Eq (α := (CirclePair.forget.obj ((𝒮.deformationCirclePairFunctor hK I hJB).obj Y)).fst) a b ↔
      a = b :=
  Iff.rfl

/-- The element `g` of `Γ_B` acts on the deformation circle pair of `K` by the map of Tau Ceti's
deformation pair functor. -/
-- Not `@[simp]`: the pair underlying the right side is typed as Tau Ceti's, so that Tau Ceti's
-- pointwise lemmas no longer match after it; the pointwise lemma below is the simp lemma.
theorem forget_map_deformationCirclePairFunctor_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (g : (α : B) → Γ α) :
    CirclePair.forget.map ((𝒮.deformationCirclePairFunctor hK I hJB).map (X := SingleObj.star _)
      (Y := SingleObj.star _) g) =
      (𝒜.deformationPairFunctor I hJB K).map (X := SingleObj.star _) (Y := SingleObj.star _) g :=
  letI := 𝒮.deformationMulAction I hJB
  haveI := 𝒮.deformationContinuousSMul I hJB
  haveI := 𝒮.deformationSMulCommClass I hJB
  (CirclePair.forget_map_ofActionFunctor_map (TopCat.of (𝒜.deformationSpace I hJB)) _
    (𝒮.mapsTo_smul_compl_deformationSupport hK I hJB) _ g).trans
    (𝒜.deformationPairFunctor_map I hJB K g).symm

/-- The element `g` of `Γ_B` acts on the deformation circle pair of `K` by
`deformationAction g`. -/
@[simp]
theorem forget_map_deformationCirclePairFunctor_map_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α) (p : 𝒜.deformationSpace I hJB) :
    Eq (α := 𝒜.deformationSpace I hJB)
      (TopPair.Hom.fst (CirclePair.forget.map ((𝒮.deformationCirclePairFunctor hK I hJB).map
        (X := SingleObj.star _) (Y := SingleObj.star _) g)) p) (𝒜.deformationAction I hJB g p) := by
  rw [forget_map_deformationCirclePairFunctor_map]
  -- The two sides of Tau Ceti's lemma type the pair as Tau Ceti's, which is this one by definition.
  exact 𝒜.deformationPairFunctor_map_fst_apply I hJB K g p

/-- The element `g` of `Γ_B` acts on the deformation circle pair of `K` by
`deformationAction g`, read through `deformationCirclePairFunctorHomeomorph`. Unlike
`forget_map_deformationCirclePairFunctor_map_fst_apply`, this applies to `p` typed as a point of
the ambient space of the pair underlying the circle pair. -/
@[simp]
theorem forget_map_deformationCirclePairFunctor_map_fst_apply' (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α)
    (p : (CirclePair.forget.obj ((𝒮.deformationCirclePairFunctor hK I hJB).obj
      (SingleObj.star _))).fst) :
    TopPair.Hom.fst (CirclePair.forget.map ((𝒮.deformationCirclePairFunctor hK I hJB).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g)) p =
      (𝒮.deformationCirclePairFunctorHomeomorph hK I hJB (SingleObj.star _)).symm
        (𝒜.deformationAction I hJB g
          (𝒮.deformationCirclePairFunctorHomeomorph hK I hJB (SingleObj.star _) p)) :=
  𝒮.forget_map_deformationCirclePairFunctor_map_fst_apply hK I hJB g p

include hL in
/-- **Restriction of the deformation circle pairs.** For invariant sets `K ⊆ L`, the identity of
`D_(I,J,B)`, as a map of circle pairs from the deformation pair of `L` to that of `K`, equivariant
for `Γ_B` (`CirclePair.ofActionFunctorMap`); its underlying map of pairs is Tau Ceti's restriction
`deformationPairRestriction`. -/
def deformationCirclePairRestriction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (h : K ⊆ L) :
    𝒮.deformationCirclePairFunctor hL I hJB ⟶ 𝒮.deformationCirclePairFunctor hK I hJB :=
  @CirclePair.ofActionFunctorMap _ _ (TopCat.of (𝒜.deformationSpace I hJB))
    (𝒮.deformationMulAction I hJB) (𝒮.deformationContinuousSMul I hJB) _ _
    (𝒮.deformationSMulCommClass I hJB) _ _ _ _ _ _
    (Set.compl_subset_compl.2 (Core.deformationSupport_mono h))

include hL in
theorem deformationCirclePairRestriction_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (h : K ⊆ L) :
    𝒮.deformationCirclePairRestriction hK hL I hJB h =
      @CirclePair.ofActionFunctorMap _ _ (TopCat.of (𝒜.deformationSpace I hJB))
        (𝒮.deformationMulAction I hJB) (𝒮.deformationContinuousSMul I hJB) _ _
        (𝒮.deformationSMulCommClass I hJB) _ _ _ _ _ _
        (Set.compl_subset_compl.2 (Core.deformationSupport_mono h)) :=
  (rfl)

/-- The restriction of the deformation circle pairs is Tau Ceti's restriction of the deformation
pairs. -/
-- Not `@[simp]`: the pair underlying the right side is typed as Tau Ceti's, so that Tau Ceti's
-- pointwise lemmas no longer match after it; the pointwise lemma below is the simp lemma.
theorem forget_map_deformationCirclePairRestriction_app (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (h : K ⊆ L) (Y : SingleObj ((α : B) → Γ α)) :
    CirclePair.forget.map ((𝒮.deformationCirclePairRestriction hK hL I hJB h).app Y) =
      (𝒜.deformationPairRestriction I hJB h).app Y :=
  letI := 𝒮.deformationMulAction I hJB
  haveI := 𝒮.deformationContinuousSMul I hJB
  haveI := 𝒮.deformationSMulCommClass I hJB
  (CirclePair.forget_map_ofActionFunctorMap_app (TopCat.of (𝒜.deformationSpace I hJB))
    (𝒮.mapsTo_smul_compl_deformationSupport hL I hJB)
    (𝒮.mapsTo_smul_compl_deformationSupport hK I hJB) _ _ _ Y).trans
    (𝒜.deformationPairRestriction_app I hJB h Y).symm

/-- The restriction of the deformation circle pairs is the identity on `D_(I,J,B)`. -/
@[simp]
theorem forget_map_deformationCirclePairRestriction_app_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (h : K ⊆ L) (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.deformationSpace I hJB) :
    Eq (α := 𝒜.deformationSpace I hJB) (TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationCirclePairRestriction hK hL I hJB h).app Y)) p) p := by
  rw [forget_map_deformationCirclePairRestriction_app]
  -- The two sides of Tau Ceti's lemma type the pair as Tau Ceti's, which is this one by definition.
  exact 𝒜.deformationPairRestriction_app_fst_apply I hJB h Y p

/-- The restriction of the deformation circle pairs is the identity on `D_(I,J,B)`, read through
`deformationCirclePairFunctorHomeomorph`. Unlike
`forget_map_deformationCirclePairRestriction_app_fst_apply`, this applies to `p` typed as a point
of the ambient space of the pair underlying the circle pair of `L`. -/
@[simp]
theorem forget_map_deformationCirclePairRestriction_app_fst_apply' (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (h : K ⊆ L) (Y : SingleObj ((α : B) → Γ α))
    (p : (CirclePair.forget.obj ((𝒮.deformationCirclePairFunctor hL I hJB).obj Y)).fst) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationCirclePairRestriction hK hL I hJB h).app Y)) p =
      (𝒮.deformationCirclePairFunctorHomeomorph hK I hJB Y).symm
        (𝒮.deformationCirclePairFunctorHomeomorph hL I hJB Y p) :=
  𝒮.forget_map_deformationCirclePairRestriction_app_fst_apply hK hL I hJB h Y p

/-- **The comparison of deformation circle pairs.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B` and an invariant set
`K`, Tau Ceti's comparison `deformationPairArrow`, induced by the comparison map
`D_(I,J,B) ⟶ D_(I',J',B)`, as an equivariant map of circle pairs: the comparison map commutes with
the circle (`deformationMap_deformationCircleAction`). -/
def deformationCirclePairArrow {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒮.deformationCirclePairFunctor hK I hJB ⟶
      𝒮.deformationCirclePairFunctor hK I' (hJ'J.trans hJB) :=
  letI := 𝒮.deformationMulAction I hJB
  haveI := 𝒮.deformationContinuousSMul I hJB
  haveI := 𝒮.deformationSMulCommClass I hJB
  letI := 𝒮.deformationMulAction I' (hJ'J.trans hJB)
  haveI := 𝒮.deformationContinuousSMul I' (hJ'J.trans hJB)
  haveI := 𝒮.deformationSMulCommClass I' (hJ'J.trans hJB)
  CirclePair.ofActionFunctorHom
    (TopCat.ofHom ⟨fun p ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0,
      Core.continuous_deformationMap.comp (continuous_id.prodMk continuous_const)⟩)
    (𝒮.deformationMap_deformationCircleAction hII' hI'J' hJ'J hJB)
    (fun g p ↦ by
      have h := 𝒜.deformationMap_deformationAction (hII' := hII') (hIJ' := hII'.trans hI'J')
        (hJ'J := hJ'J) (hBB' := subset_rfl) g p 0
      simp only [Pi.zero_apply, map_zero] at h
      exact h)
    fun p hp h ↦ hp ((Core.deformationMap_mem_deformationSupport_iff p 0).1 h).1

/-- The comparison of deformation circle pairs is Tau Ceti's comparison of the deformation
pairs. -/
-- Not `@[simp]`: the pair underlying the right side is typed as Tau Ceti's, so that Tau Ceti's
-- pointwise lemmas no longer match after it; the pointwise lemma below is the simp lemma.
theorem forget_map_deformationCirclePairArrow_app {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α)) :
    CirclePair.forget.map ((𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB).app Y) =
      (𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K).app Y := by
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  have := 𝒮.deformationSMulCommClass I hJB
  let := 𝒮.deformationMulAction I' (hJ'J.trans hJB)
  have := 𝒮.deformationContinuousSMul I' (hJ'J.trans hJB)
  have := 𝒮.deformationSMulCommClass I' (hJ'J.trans hJB)
  exact (CirclePair.forget_map_ofActionFunctorHom_app
    (X := TopCat.of (𝒜.deformationSpace I hJB))
    (Y := TopCat.of (𝒜.deformationSpace I' (hJ'J.trans hJB))) _ _ _ _ Y).trans
    (𝒜.deformationPairArrow_app hII' hI'J' hJ'J hJB K Y).symm

/-- The comparison of deformation circle pairs is the comparison map of deformation spaces. -/
@[simp]
theorem forget_map_deformationCirclePairArrow_app_fst_apply {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.deformationSpace I hJB) :
    Eq (α := 𝒜.deformationSpace I' (hJ'J.trans hJB)) (TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB).app Y)) p)
      (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) := by
  rw [forget_map_deformationCirclePairArrow_app]
  -- The two sides of Tau Ceti's lemma type the pair as Tau Ceti's, which is this one by definition.
  exact 𝒜.deformationPairArrow_app_fst_apply hII' hI'J' hJ'J hJB K Y p

/-- The comparison of deformation circle pairs is the comparison map of deformation spaces, read
through `deformationCirclePairFunctorHomeomorph`. Unlike
`forget_map_deformationCirclePairArrow_app_fst_apply`, this applies to `p` typed as a point of
the ambient space of the pair underlying the source circle pair. -/
@[simp]
theorem forget_map_deformationCirclePairArrow_app_fst_apply' {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α))
    (p : (CirclePair.forget.obj ((𝒮.deformationCirclePairFunctor hK I hJB).obj Y)).fst) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB).app Y)) p =
      (𝒮.deformationCirclePairFunctorHomeomorph hK I' (hJ'J.trans hJB) Y).symm
        (𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl
          (𝒮.deformationCirclePairFunctorHomeomorph hK I hJB Y p) 0) :=
  𝒮.forget_map_deformationCirclePairArrow_app_fst_apply hK hII' hI'J' hJ'J hJB Y p

end Pairs

section PairLaws

variable {I I' I'' J J' J'' B : Finset A} {K L M : Set X} (hK : ∀ z : Circle, z • K = K)
  (hL : ∀ z : Circle, z • L = L) (hM : ∀ z : Circle, z • M = M)

@[simp]
theorem deformationCirclePairRestriction_refl (hJB : J ⊆ B) :
    𝒮.deformationCirclePairRestriction hK hK I hJB subset_rfl = 𝟙 _ := by
  ext Y p
  simp

@[reassoc (attr := simp)]
theorem deformationCirclePairRestriction_comp_deformationCirclePairRestriction (hJB : J ⊆ B)
    (h₁ : K ⊆ L) (h₂ : L ⊆ M) :
    𝒮.deformationCirclePairRestriction hL hM I hJB h₂ ≫
        𝒮.deformationCirclePairRestriction hK hL I hJB h₁ =
      𝒮.deformationCirclePairRestriction hK hM I hJB (h₁.trans h₂) := by
  ext Y p
  simp

@[reassoc]
theorem deformationCirclePairRestriction_comp_deformationCirclePairArrow (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (h : K ⊆ L) :
    𝒮.deformationCirclePairRestriction hK hL I hJB h ≫
        𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB =
      𝒮.deformationCirclePairArrow hL hII' hI'J' hJ'J hJB ≫
        𝒮.deformationCirclePairRestriction hK hL I' (hJ'J.trans hJB) h := by
  ext Y p
  simp

@[simp]
theorem deformationCirclePairArrow_self (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒮.deformationCirclePairArrow hK subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
  ext Y p
  simp [Core.deformationMap_self]

@[reassoc (attr := simp)]
theorem deformationCirclePairArrow_comp_deformationCirclePairArrow (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') (hJB : J ⊆ B) :
    𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB ≫
        𝒮.deformationCirclePairArrow hK hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
      𝒮.deformationCirclePairArrow hK (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB := by
  ext Y p
  simp [Core.deformationMap_deformationMap]

end PairLaws

/-! ### The deformation circle pairs as a K-presheaf on the quotient -/

variable (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)

/-- **The deformation circle pairs as a K-presheaf on `X/S¹`**: on a compact set `K` of the
quotient, the deformation circle pair of its preimage `π⁻¹(K) ⊆ X`, which is invariant, with the
action of `Γ_B`; the restrictions are `deformationCirclePairRestriction`. It is
`CirclePair.supportPairPresheaf` of the supports `Z_(π⁻¹(K))` in `D_(I,J,B)`, as Tau Ceti's
`deformationPairPresheaf` is `supportPairPresheaf` of the supports `Z_K`. The support map is
Tau Ceti's `deformationSupportHom` after `Compacts.properPreimageOrderHom` along the proper
quotient map `π` (`TopCat.isProperMap_orbitRelQuotientMk`). -/
-- Exposed so that its values are definitionally the deformation circle pairs: the partial virtual
-- complex is defined through it, and its values typecheck against those pairs only then.
@[expose]
def deformationCirclePairPresheaf :
    (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ ⥤
      (SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u}) :=
  @CirclePair.supportPairPresheaf _ _ (TopCat.of (𝒜.deformationSpace I hJB))
    (𝒮.deformationMulAction I hJB) (𝒮.deformationContinuousSMul I hJB) _ _
    (𝒮.deformationSMulCommClass I hJB) _ _
    ((𝒜.deformationSupportHom I hJB).comp
      (Compacts.properPreimageOrderHom (TopCat.isProperMap_orbitRelQuotientMk Circle X)))
    (fun z K ↦ 𝒮.mapsTo_smul_compl_deformationSupport
      (MulAction.smul_preimage_orbitRel_mk
        (K : Set (MulAction.orbitRel.Quotient Circle X))) I hJB z)
    fun g _ p hp ↦ (Core.deformationAction_mem_deformationSupport_iff g p).not.2 hp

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

-- So that simp can use it, the composition is taken in the category of functors on
-- `(Compacts (X/S¹))ᵒᵖ`: written as `≫`, its category would be read off the type of the presheaf,
-- whose `(TopCat.of _).carrier` simp reduces in the goal but not when it indexes a lemma.
@[reassoc (attr := simp)]
theorem deformationCirclePairPresheafArrow_comp_deformationCirclePairPresheafArrow
    {I' I'' J' J'' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'') (hJ''J' : J'' ⊆ J') :
    @CategoryStruct.comp ((Compacts (MulAction.orbitRel.Quotient Circle X))ᵒᵖ ⥤
        (SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u})) _ _ _ _
      (𝒮.deformationCirclePairPresheafArrow hJB hII' hI'J' hJ'J)
      (𝒮.deformationCirclePairPresheafArrow (hJ'J.trans hJB) hI'I'' hI''J'' hJ''J') =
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

/-- The complexes of the functor `partialVirtualChainsFunctor ρ k d B` are concentrated in the
cochain degrees `≤ d + m_B + 1`, `m_B = dim E_B`: the complex of invariant equivariant chains is
concentrated in the cochain degrees `≤ 1` (`circleChains.isStrictlyLE_invariantFunctor_obj`), and
the shift by `-(d + m_B)` moves these to the degrees `≤ d + m_B + 1`. -/
instance isStrictlyLE_partialVirtualChainsFunctor_obj
    (P : SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u}) :
    CochainComplex.IsStrictlyLE ((partialVirtualChainsFunctor ρ k d B).obj P)
      (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) :=
  CochainComplex.isStrictlyLE_shift _ 1 _ _ (by lia)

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

/-- The equivariant partial virtual complexes are concentrated in the cochain degrees
`≤ d + m_B + 1`, `m_B = dim E_B`, as all values of `partialVirtualChainsFunctor ρ k d B` are
(`isStrictlyLE_partialVirtualChainsFunctor_obj`). So the projection
`HomologicalComplex.πStupidTrunc` onto the extension of their restriction to chain degrees, through
which `virtualComplexTopι` reads `R_BB`, is an isomorphism (Mathlib's instance for strictly
supported complexes). -/
instance isStrictlyLE_partialVirtualComplex_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    CochainComplex.IsStrictlyLE ((𝒮.partialVirtualComplex I hJB k).obj K)
      (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) :=
  isStrictlyLE_partialVirtualChainsFunctor_obj k _

/-- **The equivariant partial virtual complexes vanish above degree `d + m_B + 1`**,
`m_B = dim E_B` (`isStrictlyLE_partialVirtualComplex_obj`). -/
theorem isZero_partialVirtualComplex_obj_X
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) {q : ℤ}
    (hq : d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1 < q) :
    IsZero (((𝒮.partialVirtualComplex I hJB k).obj K).X q) :=
  CochainComplex.isZero_of_isStrictlyLE _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) q

example (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    IsIso (((𝒮.partialVirtualComplex I hJB k).obj K).πStupidTrunc
      (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1))) :=
  inferInstance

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


/-! ### The relative equivariant virtual complex -/

variable (B) in
-- Exposed so that its values and maps are definitionally the restricted partial complexes and
-- interval arrows: the statements of `partialVirtualChainDiagram_obj_obj` and its companions
-- typecheck only then.
/-- **The equivariant partial virtual complexes in chain degrees.** For a finite set `B` of indices
and a compact set `K` of `X/S¹`, the interval diagram on the subsets of `B` whose value on
`I ⊆ J` is the equivariant partial virtual complex `R_IJ(K)` restricted along
`ComplexShape.embeddingUpIntLE (d + m_B + 1)`, `m_B = dim E_B`, with the weighted interval arrows.
It is a presheaf on the compact sets of `X/S¹`, through the restrictions of the partial complexes.
This is the analogue of Tau Ceti's `TauCeti.ImplicitAtlas.Core.partialVirtualChainDiagram`, whose
truncation degree is `d + m_B`. -/
@[expose]
def partialVirtualChainDiagram :
    (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ ⥤
      IntervalDiagram (Set.Iic B) (ChainComplex (ModuleCat.{u} k) ℕ) :=
  TopCat.KPresheaf.intervalDiagramRestriction (𝒮.partialVirtualDiagram B k hΓ)
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)

/-- The value of the diagram of `K` on an interval `I ⊆ J` is the equivariant partial virtual
complex `R_IJ(K)` in chain degrees. -/
@[simp]
theorem partialVirtualChainDiagram_obj_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    ((𝒮.partialVirtualChainDiagram B k hΓ).obj K).obj x =
      ((𝒮.partialVirtualComplex x.unop.fst.val x.unop.snd.property k).obj K).restriction
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  (rfl)

/-- The arrows of the diagram of `K` are the weighted interval arrows in chain degrees. -/
theorem partialVirtualChainDiagram_obj_map
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ)
    {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ} (f : x ⟶ y) :
    ((𝒮.partialVirtualChainDiagram B k hΓ).obj K).map f =
      HomologicalComplex.restrictionMap (((𝒮.partialVirtualDiagram B k hΓ).map f).app K)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  (rfl)

/-- For `K ⊆ L`, the map of diagrams from `L` to `K` is the restriction of the equivariant partial
virtual complexes on every interval. -/
theorem partialVirtualChainDiagram_map_app
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    ((𝒮.partialVirtualChainDiagram B k hΓ).map h).app x =
      HomologicalComplex.restrictionMap
        ((𝒮.partialVirtualComplex x.unop.fst.val x.unop.snd.property k).map h)
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  (rfl)

variable (B) in
-- Exposed so that its values and restrictions are definitionally the extended totals
-- (`virtualComplex_obj`, `virtualComplex_map`).
/-- **The relative equivariant virtual complex** `C_(S¹,vir)(− rel ∂; B)` of a circle-equivariant
implicit atlas with boundary of virtual dimension `d`, for a finite set `B` of indices (Pardon,
Definition 8.4.2): the K-presheaf of cochain complexes on `X/S¹` whose value on a compact set `K`
is the flag total of the interval diagram of equivariant partial virtual complexes `R_IJ(K)`,
`I ⊆ J ⊆ B`, with the weighted interval arrows (`TopCat.KPresheaf.intervalDiagramTotal`), formed
as Tau Ceti's `TauCeti.ImplicitAtlas.Core.virtualComplex` is from singular chains. The total is
formed in the chain degrees `d + m_B + 1 - q`, `m_B = dim E_B`, and extended back to the cochain
degrees `q ∈ ℤ`, so that a flag of length `p` lowers the cochain degree by `p`. The truncation
degree `d + m_B + 1` is one above Tau Ceti's `d + m_B`, because the cone `circleChains` is
nonzero in cochain degree `1`; the partial complexes vanish above it, so restricting them to
chain degrees loses nothing.

Milestone: *Circle-equivariant implicit atlas* (`JD0AN`, `C5AZ4@1`), the equivariant virtual
cochains relative to the boundary. -/
@[expose]
def virtualComplex :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
      (TopCat.of (MulAction.orbitRel.Quotient Circle X)) :=
  TopCat.KPresheaf.intervalDiagramTotal (𝒮.partialVirtualDiagram B k hΓ)
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)

/-- The relative equivariant virtual complex of a compact set `K` of `X/S¹` is the total of the
diagram of equivariant partial virtual complexes of `K` in chain degrees, extended to cochain
degrees. -/
@[simp]
theorem virtualComplex_obj (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.virtualComplex B k hΓ).obj K =
      ((𝒮.partialVirtualChainDiagram B k hΓ).obj K).total.extend
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  (rfl)

/-- The restrictions of the relative equivariant virtual complex are induced on the totals by the
restrictions of the equivariant partial virtual complexes. -/
theorem virtualComplex_map
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L) :
    (𝒮.virtualComplex B k hΓ).map h =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((𝒮.partialVirtualChainDiagram B k hΓ).map h))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  (rfl)

variable (B) in
/-- **The inclusion of the top equivariant partial complex** `R_BB ⟶ C_(S¹,vir)(− rel ∂; B)`: the
inclusion of the vertex `⊤ = B` into the flag total
(`TopCat.KPresheaf.intervalDiagramTotalVertexι`), that is, the summand of the one-vertex flag `(B)`
read in cochain degrees through the projection of `R_BB(K)` onto the extension of its restriction
to chain degrees, as Tau Ceti's `TauCeti.ImplicitAtlas.Core.virtualComplexTopι`. -/
def virtualComplexTopι :
    𝒮.partialVirtualComplex B (subset_refl B) k ⟶ 𝒮.virtualComplex B k hΓ :=
  TopCat.KPresheaf.intervalDiagramTotalVertexι (𝒮.partialVirtualDiagram B k hΓ)
    (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) ⊤

variable (B) in
theorem virtualComplexTopι_def :
    𝒮.virtualComplexTopι B k hΓ =
      TopCat.KPresheaf.intervalDiagramTotalVertexι (𝒮.partialVirtualDiagram B k hΓ)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) ⊤ :=
  (rfl)

/-- The component of the inclusion of the top equivariant partial complex at `K`. -/
theorem virtualComplexTopι_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.virtualComplexTopι B k hΓ).app K =
      ((𝒮.partialVirtualComplex B (subset_refl B) k).obj K).πStupidTrunc
          (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) ≫
        HomologicalComplex.extendMap (((𝒮.partialVirtualChainDiagram B k hΓ).obj K).vertexι ⊤)
          (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)) :=
  TopCat.KPresheaf.intervalDiagramTotalVertexι_app _ _ _ K

end CircleEquivariantAtlas

end SymplecticGeometry
