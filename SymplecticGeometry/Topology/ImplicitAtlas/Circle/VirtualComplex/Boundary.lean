/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.VirtualComplex
public import TauCeti.Topology.ImplicitAtlas.Boundary.DeformationSpace

/-!
# The equivariant boundary complexes of a circle-equivariant implicit atlas

Let `𝒜` be an implicit atlas with boundary of virtual dimension `d` on a space `X` with an action
of the circle, and let `𝒮` be an `S¹`-equivariant structure on it
(`SymplecticGeometry.CircleEquivariantAtlas`). This file builds the equivariant analogue of Tau
Ceti's boundary partial complexes `N'_IJ`
(`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplex`) and of their inclusion into the
partial virtual complexes, with circle pairs and the equivariant chains
`circleChains.diagonalAction` in place of topological pairs and singular chains.

* **The circle on the physical boundary.** Tau Ceti's physical boundary
  `∂ₓD = 𝒜.deformationBoundary I hJB ⊆ D_(I,J,B)` is invariant under `deformationCircleAction`,
  since the boundaries `∂X_J` of the thickenings are
  (`SymplecticGeometry.CircleEquivariantAtlas.circleAct_mem_boundary_iff`); so the circle acts on
  it, jointly continuously (`deformationBoundaryCircleAction`).
* **The boundary circle pairs.** For a subset `K ⊆ X` invariant under the circle, the pair
  `(∂ₓD, ∂ₓD ∖ Z_K)` is a circle pair on which `Γ_B` acts
  (`deformationBoundaryCirclePairFunctor`, a functor `SingleObj Γ_B ⥤ CirclePair`). Its
  restrictions, its inclusion into `deformationCirclePairFunctor` and its comparisons along Tau
  Ceti's `deformationBoundaryMap` are maps of these functors, built with `CirclePair.ofHom`.
* **As K-presheaves on `X/S¹`.** Through the preimages `π⁻¹(K)` of compact sets of the quotient,
  these form the K-presheaf `deformationBoundaryCirclePairPresheaf`, with the inclusion
  `deformationBoundaryCirclePairPresheafInclusion` into `deformationCirclePairPresheaf` and the
  comparisons `deformationBoundaryCirclePairPresheafArrow`.
* **The boundary complexes.** `boundaryPartialComplex` is the K-presheaf of `Γ_B`-invariant
  equivariant chains of the boundary circle pairs, in the degrees of `partialVirtualComplex`;
  `boundaryPartialComplexInclusion` is the map into the partial virtual complex induced by the
  inclusion, and `boundaryPartialComplexMap` the unweighted comparison, which commutes with the
  inclusion (`boundaryPartialComplexInclusion_comp_partialVirtualComplexMap`).

The constructions follow those of Tau Ceti's file
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`: the definitions and proofs of
`boundaryPairPresheaf`, `boundaryPairInclusion`, `boundaryPairArrow` (with
`boundaryPairArrow_app_comp_boundaryPairInclusion_app`, `boundaryPairArrow_self` and
`boundaryPairArrow_comp_boundaryPairArrow`), `boundaryPartialComplex`,
`boundaryPartialComplexInclusion`, `boundaryPartialComplexMap` (with
`boundaryPartialComplexMap_self` and `boundaryPartialComplexMap_comp_boundaryPartialComplexMap`)
and `boundaryPartialComplexInclusion_comp_partialVirtualComplexMap` are adapted here. Tau Ceti's
support pairs (`TauCeti.ImplicitAtlas.supportPairPresheaf`) are indexed by the compact sets of
`X`; here the pairs are first built for every invariant subset of `X`, as
`deformationCirclePairFunctor` is.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 8.4.2, with Definitions 4.2.1 and 4.2.5 for
  the non-equivariant complexes.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module Set
open TauCeti TauCeti.ImplicitAtlas Pointwise

universe u

namespace SymplecticGeometry

namespace CircleEquivariantAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} [MulAction Circle X]
  [ContinuousSMul Circle X] (𝒮 : CircleEquivariantAtlas 𝒜)

/-! ### The action of the circle on the physical boundary -/

/-- The physical boundary `∂ₓD ⊆ D_(I,J,B)` is invariant under the circle. -/
@[simp]
theorem deformationCircleAction_mem_deformationBoundary_iff {I J B : Finset A} {hJB : J ⊆ B}
    (z : Circle) (p : 𝒜.deformationSpace I hJB) :
    𝒮.deformationCircleAction I hJB z p ∈ 𝒜.deformationBoundary I hJB ↔
      p ∈ 𝒜.deformationBoundary I hJB := by
  simp only [ImplicitAtlasWithBoundary.mem_deformationBoundary, val_deformationCircleAction_apply,
    circleAct_mem_boundary_iff]

/-- **The action of the circle on the physical boundary** `∂ₓD ⊆ D_(I,J,B)`: the restriction of
`deformationCircleAction`. -/
def deformationBoundaryCircleAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Circle →* (𝒜.deformationBoundary I hJB ≃ₜ 𝒜.deformationBoundary I hJB) where
  toFun z := (𝒮.deformationCircleAction I hJB z).subtype fun p ↦
    (𝒮.deformationCircleAction_mem_deformationBoundary_iff z p).symm
  map_one' := by
    ext p : 2
    simp
  map_mul' z w := by
    ext p : 2
    simp

@[simp]
theorem coe_deformationBoundaryCircleAction_apply {I J B : Finset A} {hJB : J ⊆ B} (z : Circle)
    (p : 𝒜.deformationBoundary I hJB) :
    (𝒮.deformationBoundaryCircleAction I hJB z p : 𝒜.deformationSpace I hJB) =
      𝒮.deformationCircleAction I hJB z p :=
  (rfl)

/-- The action of the circle on the physical boundary is jointly continuous. -/
theorem continuous_deformationBoundaryCircleAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Continuous fun q : Circle × 𝒜.deformationBoundary I hJB ↦
      𝒮.deformationBoundaryCircleAction I hJB q.1 q.2 :=
  ((𝒮.continuous_deformationCircleAction I hJB).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))).subtype_mk _

/-- The actions of the circle and of `Γ_B` on the physical boundary commute. -/
theorem deformationBoundaryCircleAction_smul {I J B : Finset A} {hJB : J ⊆ B} (z : Circle)
    (g : (α : B) → Γ α) (p : 𝒜.deformationBoundary I hJB) :
    𝒮.deformationBoundaryCircleAction I hJB z (g • p) =
      g • 𝒮.deformationBoundaryCircleAction I hJB z p :=
  Subtype.ext (𝒮.deformationCircleAction_deformationAction z g p.val)

/-- The comparison map of physical boundary pieces commutes with the action of the circle
(`deformationMap_deformationCircleAction`). -/
theorem deformationBoundaryMap_deformationBoundaryCircleAction {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (z : Circle)
    (p : 𝒜.deformationBoundary I hJB) :
    𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB (𝒮.deformationBoundaryCircleAction I hJB z p) =
      𝒮.deformationBoundaryCircleAction I' (hJ'J.trans hJB) z
        (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB p) := by
  apply Subtype.ext
  rw [ImplicitAtlasWithBoundary.coe_deformationBoundaryMap_apply,
    coe_deformationBoundaryCircleAction_apply, coe_deformationBoundaryCircleAction_apply,
    ImplicitAtlasWithBoundary.coe_deformationBoundaryMap_apply]
  exact 𝒮.deformationMap_deformationCircleAction hII' hI'J' hJ'J hJB z p.val

/-- The action `deformationBoundaryCircleAction` of the circle on the physical boundary, as a
`MulAction`; it is meant to be used as a local instance. -/
noncomputable abbrev deformationBoundaryMulAction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    MulAction Circle (TopCat.of (𝒜.deformationBoundary I hJB)) :=
  MulAction.compHom _ (𝒮.deformationBoundaryCircleAction I hJB)

/-- Under `deformationBoundaryMulAction`, `z • p` is `deformationBoundaryCircleAction I hJB z p`. -/
theorem deformationBoundary_smul_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (z : Circle)
    (p : TopCat.of (𝒜.deformationBoundary I hJB)) :
    (letI := 𝒮.deformationBoundaryMulAction I hJB; z • p) =
      𝒮.deformationBoundaryCircleAction I hJB z p :=
  (rfl)

/-- The action `deformationBoundaryMulAction` of the circle on the physical boundary is jointly
continuous. -/
theorem deformationBoundaryContinuousSMul (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    letI := 𝒮.deformationBoundaryMulAction I hJB
    ContinuousSMul Circle (TopCat.of (𝒜.deformationBoundary I hJB)) :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  ⟨𝒮.continuous_deformationBoundaryCircleAction I hJB⟩

/-! ### The boundary circle pairs -/

section Pairs

variable {K L : Set X} (hK : ∀ z : Circle, z • K = K) (hL : ∀ z : Circle, z • L = L)

include hK in
/-- For a set `K` invariant under the circle, the circle preserves the complement of the support
`Z_K ∩ ∂ₓD` of `K` on the physical boundary. -/
theorem mapsTo_smul_compl_preimage_deformationSupport (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (z : Circle) :
    letI := 𝒮.deformationBoundaryMulAction I hJB
    Set.MapsTo (z • · : TopCat.of (𝒜.deformationBoundary I hJB) → _)
      (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ
      (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ :=
  fun p hp h ↦ hp ((𝒮.deformationCircleAction_mem_deformationSupport_iff_of_smul_eq hK z p.val).1 h)

/-- The physical boundary pair `(∂ₓD, ∂ₓD ∖ Z_K)` of a subset `K ⊆ X` invariant under the circle,
as a circle pair. -/
-- Exposed so that it is definitionally a circle pair `CirclePair.of`: the maps of these pairs are
-- built with `CirclePair.ofHom`, which typechecks only then.
@[expose]
def deformationBoundaryCirclePair (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    CirclePair.{u} :=
  @CirclePair.of (TopCat.of (𝒜.deformationBoundary I hJB)) (𝒮.deformationBoundaryMulAction I hJB)
    (𝒮.deformationBoundaryContinuousSMul I hJB) (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ
    (𝒮.mapsTo_smul_compl_preimage_deformationSupport hK I hJB)

/-- The element `g` of `Γ_B` acts on the boundary circle pair of `K` by the map of circle pairs
induced by `g • ·`. -/
def deformationBoundaryCirclePairSMul (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (g : (α : B) → Γ α) :
    𝒮.deformationBoundaryCirclePair hK I hJB ⟶ 𝒮.deformationBoundaryCirclePair hK I hJB :=
  let := 𝒮.deformationBoundaryMulAction I hJB
  have := 𝒮.deformationBoundaryContinuousSMul I hJB
  CirclePair.ofHom (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
    (fun z p ↦ (𝒮.deformationBoundaryCircleAction_smul z g p).symm)
    (fun p hp h ↦ hp ((Core.deformationAction_mem_deformationSupport_iff g p.val).1 h))

/-- The element `g` of `Γ_B` acts on the boundary circle pair of `K` by `g • ·`. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairSMul_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α) (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst (CirclePair.forget.map (𝒮.deformationBoundaryCirclePairSMul hK I hJB g)) p =
      g • p := by
  let := 𝒮.deformationBoundaryMulAction I hJB
  have := 𝒮.deformationBoundaryContinuousSMul I hJB
  exact CirclePair.forget_map_ofHom_fst_apply (X := TopCat.of (𝒜.deformationBoundary I hJB)) (Y := TopCat.of (𝒜.deformationBoundary I hJB))
    (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) _ _ p

/-- The element `g` of `Γ_B` acts on the boundary circle pair of `K` by the map of pairs induced
by `g • ·`. -/
-- Not `@[simp]`: the pair underlying the right side is typed as `TopPair.ofSubset`, so that the
-- pointwise lemmas no longer match after it; the pointwise lemma below is the simp lemma.
theorem forget_map_deformationBoundaryCirclePairSMul (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α) :
    CirclePair.forget.map (𝒮.deformationBoundaryCirclePairSMul hK I hJB g) =
      TopPair.ofSubsetMap (X := TopCat.of (𝒜.deformationBoundary I hJB))
        (B := (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ)
        (B' := (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ)
        (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
        (fun p hp h ↦ hp ((Core.deformationAction_mem_deformationSupport_iff g p.val).1 h)) := by
  let := 𝒮.deformationBoundaryMulAction I hJB
  have := 𝒮.deformationBoundaryContinuousSMul I hJB
  exact CirclePair.forget_map_ofHom _ _ _

/-- **The physical boundary pair with the actions of `Γ_B` and of the circle.** For a subset
`K ⊆ X` invariant under the circle, the circle pair `(∂ₓD, ∂ₓD ∖ Z_K)`, on which `g ∈ Γ_B` acts by
`g • ·`, as a functor `SingleObj Γ_B ⥤ CirclePair`. -/
-- Exposed so that its values are definitionally the circle pairs `deformationBoundaryCirclePair`:
-- maps of functors out of and into it typecheck only then.
@[expose]
def deformationBoundaryCirclePairFunctor (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u} :=
  SingleObj.functor
    { toFun g := .of (𝒮.deformationBoundaryCirclePairSMul hK I hJB g)
      map_one' := End.ext <| CirclePair.hom_ext <| ConcreteCategory.hom_ext _ _ fun p ↦
        (𝒮.forget_map_deformationBoundaryCirclePairSMul_fst_apply hK I hJB 1 p).trans
          (one_smul _ (p : 𝒜.deformationBoundary I hJB))
      map_mul' g h := End.ext <| CirclePair.hom_ext <| ConcreteCategory.hom_ext _ _ fun p ↦
        ((𝒮.forget_map_deformationBoundaryCirclePairSMul_fst_apply hK I hJB (g * h) p).trans
          (mul_smul g h (p : 𝒜.deformationBoundary I hJB))).trans
          ((congrArg (fun q : 𝒜.deformationBoundary _ _ ↦ g • q)
            (𝒮.forget_map_deformationBoundaryCirclePairSMul_fst_apply hK I hJB h p).symm).trans
            (𝒮.forget_map_deformationBoundaryCirclePairSMul_fst_apply hK I hJB g _).symm) }

@[simp]
theorem deformationBoundaryCirclePairFunctor_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    (𝒮.deformationBoundaryCirclePairFunctor hK I hJB).obj Y =
      𝒮.deformationBoundaryCirclePair hK I hJB :=
  (rfl)

@[simp]
theorem deformationBoundaryCirclePairFunctor_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (g : (α : B) → Γ α) :
    (𝒮.deformationBoundaryCirclePairFunctor hK I hJB).map (X := SingleObj.star _)
      (Y := SingleObj.star _) g = 𝒮.deformationBoundaryCirclePairSMul hK I hJB g :=
  (rfl)

include hL in
/-- **Restriction of the boundary circle pairs.** For invariant sets `K ⊆ L`, the identity of
`∂ₓD` as a map of circle pairs from the boundary pair of `L` to that of `K`, equivariant for
`Γ_B`. -/
def deformationBoundaryCirclePairRestriction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (h : K ⊆ L) :
    𝒮.deformationBoundaryCirclePairFunctor hL I hJB ⟶
      𝒮.deformationBoundaryCirclePairFunctor hK I hJB where
  app _ :=
    letI := 𝒮.deformationBoundaryMulAction I hJB
    haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
    CirclePair.ofHom (𝟙 _) (fun _ _ ↦ rfl)
      (Set.compl_subset_compl.2 (Set.preimage_mono (Core.deformationSupport_mono h)))
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    revert g
    intro (g : (α : B) → Γ α)
    let := 𝒮.deformationBoundaryMulAction I hJB
    have := 𝒮.deformationBoundaryContinuousSMul I hJB
    -- Both composites have ambient map `g • ·`, as the restriction is the identity.
    exact CirclePair.forget.map_injective <| (CirclePair.forget.map_comp _ _).trans <|
      (congrArg₂ (· ≫ ·) (𝒮.forget_map_deformationBoundaryCirclePairSMul hL I hJB g)
        (CirclePair.forget_map_ofHom (𝟙 _) _ _)).trans <|
      (TopPair.ofSubsetMap_comp_ofSubsetMap_eq
        (g := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) (g' := 𝟙 _) (a' := 𝟙 _)
        (b' := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) _ _ _ _
        (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)).trans <|
      (congrArg₂ (· ≫ ·) (CirclePair.forget_map_ofHom (𝟙 _) _ _)
        (𝒮.forget_map_deformationBoundaryCirclePairSMul hK I hJB g)).symm.trans
      (CirclePair.forget.map_comp _ _).symm

/-- The restriction of the boundary circle pairs is the identity on `∂ₓD`. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairRestriction_app_fst_apply (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (h : K ⊆ L) (Y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationBoundaryCirclePairRestriction hK hL I hJB h).app Y)) p = p := by
  let := 𝒮.deformationBoundaryMulAction I hJB
  have := 𝒮.deformationBoundaryContinuousSMul I hJB
  exact CirclePair.forget_map_ofHom_fst_apply (X := TopCat.of (𝒜.deformationBoundary I hJB)) (Y := TopCat.of (𝒜.deformationBoundary I hJB)) (𝟙 _) _ _ p

/-- **The inclusion of the boundary circle pairs.** The inclusion `∂ₓD ⟶ D_(I,J,B)`, as an
equivariant map of circle pairs `(∂ₓD, ∂ₓD ∖ Z_K) ⟶ (D_(I,J,B), D_(I,J,B) ∖ Z_K)`. -/
def deformationBoundaryCirclePairInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒮.deformationBoundaryCirclePairFunctor hK I hJB ⟶ 𝒮.deformationCirclePairFunctor hK I hJB where
  app _ :=
    letI := 𝒮.deformationBoundaryMulAction I hJB
    haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
    letI := 𝒮.deformationMulAction I hJB
    haveI := 𝒮.deformationContinuousSMul I hJB
    CirclePair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (fun _ _ ↦ rfl)
      fun _ hp ↦ hp
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    revert g
    intro (g : (α : B) → Γ α)
    let := 𝒮.deformationBoundaryMulAction I hJB
    have := 𝒮.deformationBoundaryContinuousSMul I hJB
    let := 𝒮.deformationMulAction I hJB
    have := 𝒮.deformationContinuousSMul I hJB
    -- Both composites send a point `p` of `∂ₓD` to `g • p`, read in `D_(I,J,B)`.
    exact CirclePair.forget.map_injective <| (CirclePair.forget.map_comp _ _).trans <|
      (congrArg₂ (· ≫ ·) (𝒮.forget_map_deformationBoundaryCirclePairSMul hK I hJB g)
        (CirclePair.forget_map_ofHom
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) _ _)).trans <|
      (TopPair.ofSubsetMap_comp_ofSubsetMap_eq
        (g := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
        (g' := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
        (a' := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
        (b' := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) _ _ _ _ (ConcreteCategory.hom_ext _ _ fun p ↦
        (Core.deformationSpace_smul_def g p.val).symm)).trans <|
      (congrArg₂ (· ≫ ·) (CirclePair.forget_map_ofHom
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) _ _)
        (𝒮.forget_map_deformationCirclePairFunctor_map hK I hJB g)).symm.trans
      (CirclePair.forget.map_comp _ _).symm

/-- The inclusion of the boundary circle pairs is the inclusion `∂ₓD ⟶ D_(I,J,B)`. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairInclusion_app_fst_apply (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationBoundaryCirclePairInclusion hK I hJB).app Y)) p = p.val := by
  let := 𝒮.deformationBoundaryMulAction I hJB
  have := 𝒮.deformationBoundaryContinuousSMul I hJB
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  exact CirclePair.forget_map_ofHom_fst_apply (X := TopCat.of (𝒜.deformationBoundary I hJB)) (Y := TopCat.of (𝒜.deformationSpace I hJB))
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) _ _ p

omit [MulAction Circle X] [ContinuousSMul Circle X] in
/-- The comparison map of physical boundary pieces maps the complement of the support of `K` into
the complement of the support of `K`. -/
theorem mapsTo_deformationBoundaryMap_compl_preimage_deformationSupport {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : Set X) :
    MapsTo (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB)
      (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ
      (Subtype.val ⁻¹' 𝒜.deformationSupport I' (hJ'J.trans hJB) K)ᶜ := fun p hp h ↦ by
  rw [mem_preimage, ImplicitAtlasWithBoundary.coe_deformationBoundaryMap_apply,
    Core.deformationMap_mem_deformationSupport_iff] at h
  exact hp h.1

/-- **The comparison of the boundary circle pairs.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B` and an invariant
set `K`, Tau Ceti's comparison map of physical boundary pieces `deformationBoundaryMap`, as an
equivariant map of circle pairs. -/
def deformationBoundaryCirclePairArrow {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒮.deformationBoundaryCirclePairFunctor hK I hJB ⟶
      𝒮.deformationBoundaryCirclePairFunctor hK I' (hJ'J.trans hJB) where
  app _ :=
    letI := 𝒮.deformationBoundaryMulAction I hJB
    haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
    letI := 𝒮.deformationBoundaryMulAction I' (hJ'J.trans hJB)
    haveI := 𝒮.deformationBoundaryContinuousSMul I' (hJ'J.trans hJB)
    CirclePair.ofHom (TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB))
      (𝒮.deformationBoundaryMap_deformationBoundaryCircleAction hII' hI'J' hJ'J hJB)
      (mapsTo_deformationBoundaryMap_compl_preimage_deformationSupport hII' hI'J' hJ'J hJB K)
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    revert g
    intro (g : (α : B) → Γ α)
    let := 𝒮.deformationBoundaryMulAction I hJB
    have := 𝒮.deformationBoundaryContinuousSMul I hJB
    let := 𝒮.deformationBoundaryMulAction I' (hJ'J.trans hJB)
    have := 𝒮.deformationBoundaryContinuousSMul I' (hJ'J.trans hJB)
    -- Both composites send `p` to `g • ψ(p)`, as the comparison map is equivariant.
    exact CirclePair.forget.map_injective <| (CirclePair.forget.map_comp _ _).trans <|
      (congrArg₂ (· ≫ ·) (𝒮.forget_map_deformationBoundaryCirclePairSMul hK I hJB g)
        (CirclePair.forget_map_ofHom
          (TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB)) _ _)).trans <|
      (TopPair.ofSubsetMap_comp_ofSubsetMap_eq
        (g := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
        (g' := TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB))
        (a' := TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB))
        (b' := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) _ _ _ _ (ConcreteCategory.hom_ext _ _ fun p ↦
        𝒜.deformationBoundaryMap_smul hII' hI'J' hJ'J hJB g p)).trans <|
      (congrArg₂ (· ≫ ·) (CirclePair.forget_map_ofHom
          (TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB)) _ _)
        (𝒮.forget_map_deformationBoundaryCirclePairSMul hK I' (hJ'J.trans hJB) g)).symm.trans
      (CirclePair.forget.map_comp _ _).symm

/-- The comparison of the boundary circle pairs is the comparison map of physical boundary
pieces. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairArrow_app_fst_apply {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationBoundaryCirclePairArrow hK hII' hI'J' hJ'J hJB).app Y)) p =
      𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB p := by
  let := 𝒮.deformationBoundaryMulAction I hJB
  have := 𝒮.deformationBoundaryContinuousSMul I hJB
  let := 𝒮.deformationBoundaryMulAction I' (hJ'J.trans hJB)
  have := 𝒮.deformationBoundaryContinuousSMul I' (hJ'J.trans hJB)
  exact CirclePair.forget_map_ofHom_fst_apply (X := TopCat.of (𝒜.deformationBoundary I hJB)) (Y := TopCat.of (𝒜.deformationBoundary I' (hJ'J.trans hJB)))
    (TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB)) _ _ p

end Pairs

end CircleEquivariantAtlas

end SymplecticGeometry
