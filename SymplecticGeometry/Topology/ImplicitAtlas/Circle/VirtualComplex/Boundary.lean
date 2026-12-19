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

* **The boundary circle pairs.** The circle acts on Tau Ceti's physical boundary
  `∂ₓD = 𝒜.deformationBoundary I hJB ⊆ D_(I,J,B)` by `deformationBoundaryCircleAction` (from
  `Circle/Basic.lean`). For a subset `K ⊆ X` invariant under the circle, the pair
  `(∂ₓD, ∂ₓD ∖ Z_K)` is then a circle pair on which `Γ_B` acts
  (`deformationBoundaryCirclePairFunctor`, a functor `SingleObj Γ_B ⥤ CirclePair`), the functor
  `CirclePair.ofActionFunctor` of the two actions, which commute
  (`deformationBoundarySMulCommClass`). Its restrictions are `CirclePair.ofActionFunctorMap`;
  its inclusion into `deformationCirclePairFunctor` and its comparisons along Tau Ceti's
  `deformationBoundaryMap` are maps of these functors, built with `CirclePair.ofHom`.
  As in `Circle/VirtualComplex.lean`, each pointwise `simp` lemma about them comes in two forms:
  one for points typed as `∂ₓD`, and a primed one for points typed as the ambient space of the
  circle pair, which goes through `deformationBoundaryCirclePairHomeomorph` and
  `deformationBoundaryCirclePairFunctorHomeomorph`; with the primed forms, `ext; simp` proves
  their laws.
* **As K-presheaves on `X/S¹`.** Through the preimages `π⁻¹(K)` of compact sets of the quotient,
  these form the K-presheaf `deformationBoundaryCirclePairPresheaf`, which is
  `CirclePair.supportPairPresheaf` of the supports on the physical boundary, with the inclusion
  `deformationBoundaryCirclePairPresheafInclusion` into `deformationCirclePairPresheaf` and the
  comparisons `deformationBoundaryCirclePairPresheafArrow`.
* **The boundary complexes.** `boundaryPartialComplex` is the K-presheaf of `Γ_B`-invariant
  equivariant chains of the boundary circle pairs, in the degrees of `partialVirtualComplex`;
  `boundaryPartialComplexInclusion` is the map into the partial virtual complex induced by the
  inclusion, and `boundaryPartialComplexMap` the unweighted comparison, which commutes with the
  inclusion (`boundaryPartialComplexInclusion_comp_partialVirtualComplexMap`). When the
  boundary `∂X_J` is empty, so is `∂ₓD`, and the boundary complex vanishes
  (`isZero_boundaryPartialComplex_obj_of_boundary_eq_empty`). It vanishes too when the boundary
  `bd` of `X` is empty (`isZero_boundaryPartialComplex_obj_of_bd_eq_empty`): `∂ₓD` then misses
  every support (`disjoint_deformationBoundary_deformationSupport_of_bd_eq_empty`, in the
  namespace `TauCeti.ImplicitAtlasWithBoundary`), so each boundary circle pair is `(∂ₓD, ∂ₓD)`.

The constructions follow those of Tau Ceti's file
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`: the definitions and proofs of
`mapsTo_deformationBoundaryMap_compl_boundarySupportHom`, `boundaryPairPresheaf`,
`boundaryPairInclusion`, `boundaryPairArrow` (with
`boundaryPairArrow_app_comp_boundaryPairInclusion_app`, `boundaryPairArrow_self` and
`boundaryPairArrow_comp_boundaryPairArrow`), `boundaryPartialComplex`,
`boundaryPartialComplexInclusion`, `boundaryPartialComplexMap` (with
`boundaryPartialComplexMap_self` and `boundaryPartialComplexMap_comp_boundaryPartialComplexMap`),
`boundaryPartialComplexInclusion_comp_partialVirtualComplexMap` and
`isZero_boundaryPartialComplex_obj_of_boundary_eq_empty` are adapted here. Tau Ceti's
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

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)

/-- The comparison map of physical boundary pieces maps the complement of the support
`Z_K ∩ ∂ₓD_(I,J,B)` of a subset `K ⊆ X` into the complement of `Z_K ∩ ∂ₓD_(I',J',B)`
(`deformationMap_mem_deformationSupport_iff`). Unlike Tau Ceti's
`mapsTo_deformationBoundaryMap_compl_boundarySupportHom`, `K` need not be compact. -/
theorem mapsTo_deformationBoundaryMap_compl_preimage_deformationSupport {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : Set X) :
    MapsTo (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB)
      (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ
      (Subtype.val ⁻¹' 𝒜.deformationSupport I' (hJ'J.trans hJB) K)ᶜ := fun p hp h ↦ by
  rw [mem_preimage, coe_deformationBoundaryMap_apply,
    ImplicitAtlas.Core.deformationMap_mem_deformationSupport_iff] at h
  exact hp h.1

/-- If `X` has empty boundary `bd`, the physical boundary `∂ₓD` of `D_(I,J,B)` misses the support
`Z_K` of every subset `K ⊆ X`: the footprint of a point of `Z_K ∩ ∂ₓD` would lie in `∂X_∅`, the
preimage of `bd` (`boundary_empty`, `footprintMap_mem_boundary_iff`). Unlike
`isEmpty_deformationBoundary_of_boundary_eq_empty`, `∂ₓD` itself may be nonempty. -/
theorem disjoint_deformationBoundary_deformationSupport_of_bd_eq_empty (hbd : bd = ∅)
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X) :
    Disjoint (𝒜.deformationBoundary I hJB : Set (𝒜.deformationSpace I hJB))
      (𝒜.deformationSupport I hJB K) := by
  refine Set.disjoint_left.2 fun p hp hK ↦ ?_
  obtain ⟨-, hx, -⟩ := ImplicitAtlas.Core.mem_deformationSupport.1 hK
  have := (𝒜.footprintMap_mem_boundary_iff (Finset.empty_subset J) ⟨_, hx⟩).2
    (mem_deformationBoundary.1 hp)
  rw [𝒜.boundary_empty] at this
  exact hbd.subset this

end TauCeti.ImplicitAtlasWithBoundary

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

/-! ### The boundary circle pairs -/

section Pairs

variable {K L : Set X} (hK : ∀ z : Circle, z • K = K) (hL : ∀ z : Circle, z • L = L)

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

/-- The ambient space of the boundary circle pair of `K` is `∂ₓD`: the identity of `∂ₓD`, read as
a homeomorphism from the ambient space of the pair underlying `deformationBoundaryCirclePair`. As
for `CirclePair.ofHomeomorph`, the two types agree only after unfolding, so the pointwise lemmas
about points typed as that ambient space go through it. -/
def deformationBoundaryCirclePairHomeomorph (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (CirclePair.forget.obj (𝒮.deformationBoundaryCirclePair hK I hJB)).fst ≃ₜ
      𝒜.deformationBoundary I hJB :=
  Homeomorph.refl _

-- Not `@[simp]`: the right side puts a point typed as one space where the other is expected,
-- which `simp` cannot see through, as for `CirclePair.ofHomeomorph_apply`.
theorem deformationBoundaryCirclePairHomeomorph_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (p : (CirclePair.forget.obj (𝒮.deformationBoundaryCirclePair hK I hJB)).fst) :
    𝒮.deformationBoundaryCirclePairHomeomorph hK I hJB p = p :=
  (rfl)

theorem deformationBoundaryCirclePairHomeomorph_symm_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (p : 𝒜.deformationBoundary I hJB) :
    (𝒮.deformationBoundaryCirclePairHomeomorph hK I hJB).symm p = p :=
  (rfl)

/-- The circle acts on the boundary circle pair of `K` by `deformationBoundaryCircleAction`. -/
@[simp]
theorem act_deformationBoundaryCirclePair_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (z : Circle) (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst (CirclePair.act (𝒮.deformationBoundaryCirclePair hK I hJB) z) p =
      𝒮.deformationBoundaryCircleAction I hJB z p :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
  (CirclePair.of_act_fst_apply _ _ (𝒮.mapsTo_smul_compl_preimage_deformationSupport hK I hJB) z
    p).trans (𝒮.deformationBoundary_smul_def I hJB z p)

/-- The circle acts on the boundary circle pair of `K` by `deformationBoundaryCircleAction`, read
through `deformationBoundaryCirclePairHomeomorph`. Unlike
`act_deformationBoundaryCirclePair_fst_apply`, this applies to `p` typed as a point of the ambient
space of the pair underlying `deformationBoundaryCirclePair`. -/
@[simp]
theorem act_deformationBoundaryCirclePair_fst_apply' (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (z : Circle)
    (p : (CirclePair.forget.obj (𝒮.deformationBoundaryCirclePair hK I hJB)).fst) :
    TopPair.Hom.fst (CirclePair.act (𝒮.deformationBoundaryCirclePair hK I hJB) z) p =
      (𝒮.deformationBoundaryCirclePairHomeomorph hK I hJB).symm
        (𝒮.deformationBoundaryCircleAction I hJB z
          (𝒮.deformationBoundaryCirclePairHomeomorph hK I hJB p)) :=
  𝒮.act_deformationBoundaryCirclePair_fst_apply hK I hJB z p

/-- **The physical boundary pair with the actions of `Γ_B` and of the circle.** For a subset
`K ⊆ X` invariant under the circle, the circle pair `(∂ₓD, ∂ₓD ∖ Z_K)`, on which `g ∈ Γ_B` acts by
`g • ·`, a map of circle pairs since the two actions commute (`deformationBoundarySMulCommClass`),
as a functor `SingleObj Γ_B ⥤ CirclePair`: the functor `CirclePair.ofActionFunctor` of these
actions. -/
-- Exposed so that its values are definitionally the circle pairs `deformationBoundaryCirclePair`:
-- maps of functors out of and into it typecheck only then.
@[expose]
def deformationBoundaryCirclePairFunctor (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u} :=
  @CirclePair.ofActionFunctor _ _ (TopCat.of (𝒜.deformationBoundary I hJB))
    (𝒮.deformationBoundaryMulAction I hJB) (𝒮.deformationBoundaryContinuousSMul I hJB) _ _
    (𝒮.deformationBoundarySMulCommClass I hJB) (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ
    (𝒮.mapsTo_smul_compl_preimage_deformationSupport hK I hJB)
    fun g p hp h ↦ hp ((Core.deformationAction_mem_deformationSupport_iff g p.val).1 h)

@[simp]
theorem deformationBoundaryCirclePairFunctor_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    (𝒮.deformationBoundaryCirclePairFunctor hK I hJB).obj Y =
      𝒮.deformationBoundaryCirclePair hK I hJB :=
  (rfl)

/-- The ambient space of the values of `deformationBoundaryCirclePairFunctor` is `∂ₓD`: the
identity of `∂ₓD`, read as a homeomorphism from the ambient space of the pair underlying the value
at `Y`. This is `deformationBoundaryCirclePairHomeomorph` for points typed as those that `ext`
produces on maps of these functors, which `simp` cannot retype as points of
`deformationBoundaryCirclePair`. -/
def deformationBoundaryCirclePairFunctorHomeomorph (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    (CirclePair.forget.obj ((𝒮.deformationBoundaryCirclePairFunctor hK I hJB).obj Y)).fst ≃ₜ
      𝒜.deformationBoundary I hJB :=
  Homeomorph.refl _

-- Not `@[simp]`: the right side puts a point typed as one space where the other is expected,
-- which `simp` cannot see through, as for `CirclePair.ofHomeomorph_apply`.
theorem deformationBoundaryCirclePairFunctorHomeomorph_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α))
    (p : (CirclePair.forget.obj ((𝒮.deformationBoundaryCirclePairFunctor hK I hJB).obj Y)).fst) :
    𝒮.deformationBoundaryCirclePairFunctorHomeomorph hK I hJB Y p = p :=
  (rfl)

theorem deformationBoundaryCirclePairFunctorHomeomorph_symm_apply (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationBoundary I hJB) :
    (𝒮.deformationBoundaryCirclePairFunctorHomeomorph hK I hJB Y).symm p = p :=
  (rfl)

/-- The element `g` of `Γ_B` acts on the boundary circle pair of `K` by the map of pairs induced
by `g • ·`. -/
-- Not `@[simp]`: the pair underlying the right side is typed as `TopPair.ofSubset`, so that the
-- pointwise lemmas no longer match after it; the pointwise lemma below is the simp lemma.
theorem forget_map_deformationBoundaryCirclePairFunctor_map (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α) :
    CirclePair.forget.map ((𝒮.deformationBoundaryCirclePairFunctor hK I hJB).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g) =
      TopPair.ofSubsetMap (X := TopCat.of (𝒜.deformationBoundary I hJB))
        (B := (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ)
        (B' := (Subtype.val ⁻¹' 𝒜.deformationSupport I hJB K)ᶜ)
        (TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
        (fun p hp h ↦ hp ((Core.deformationAction_mem_deformationSupport_iff g p.val).1 h)) :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
  haveI := 𝒮.deformationBoundarySMulCommClass I hJB
  CirclePair.forget_map_ofActionFunctor_map (TopCat.of (𝒜.deformationBoundary I hJB)) _
    (𝒮.mapsTo_smul_compl_preimage_deformationSupport hK I hJB) _ g

/-- The element `g` of `Γ_B` acts on the boundary circle pair of `K` by `g • ·`. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairFunctor_map_fst_apply (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α) (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst (CirclePair.forget.map ((𝒮.deformationBoundaryCirclePairFunctor hK I hJB).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g)) p = g • p :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
  haveI := 𝒮.deformationBoundarySMulCommClass I hJB
  CirclePair.forget_map_ofActionFunctor_map_fst_apply (TopCat.of (𝒜.deformationBoundary I hJB)) _
    (𝒮.mapsTo_smul_compl_preimage_deformationSupport hK I hJB) _ g p

/-- The element `g` of `Γ_B` acts on the boundary circle pair of `K` by `g • ·`, read through
`deformationBoundaryCirclePairFunctorHomeomorph`. Unlike
`forget_map_deformationBoundaryCirclePairFunctor_map_fst_apply`, this applies to `p` typed as a
point of the ambient space of the pair underlying the value of
`deformationBoundaryCirclePairFunctor`. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairFunctor_map_fst_apply' (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (g : (α : B) → Γ α)
    (p : (CirclePair.forget.obj ((𝒮.deformationBoundaryCirclePairFunctor hK I hJB).obj
      (SingleObj.star _))).fst) :
    TopPair.Hom.fst (CirclePair.forget.map ((𝒮.deformationBoundaryCirclePairFunctor hK I hJB).map
      (X := SingleObj.star _) (Y := SingleObj.star _) g)) p =
      (𝒮.deformationBoundaryCirclePairFunctorHomeomorph hK I hJB (SingleObj.star _)).symm
        (g • 𝒮.deformationBoundaryCirclePairFunctorHomeomorph hK I hJB (SingleObj.star _) p) :=
  𝒮.forget_map_deformationBoundaryCirclePairFunctor_map_fst_apply hK I hJB g p

include hL in
/-- **Restriction of the boundary circle pairs.** For invariant sets `K ⊆ L`, the identity of
`∂ₓD`, as a map of circle pairs from the boundary pair of `L` to that of `K`, equivariant for
`Γ_B` (`CirclePair.ofActionFunctorMap`). -/
def deformationBoundaryCirclePairRestriction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (h : K ⊆ L) :
    𝒮.deformationBoundaryCirclePairFunctor hL I hJB ⟶
      𝒮.deformationBoundaryCirclePairFunctor hK I hJB :=
  @CirclePair.ofActionFunctorMap _ _ (TopCat.of (𝒜.deformationBoundary I hJB))
    (𝒮.deformationBoundaryMulAction I hJB) (𝒮.deformationBoundaryContinuousSMul I hJB) _ _
    (𝒮.deformationBoundarySMulCommClass I hJB) _ _ _ _ _ _
    (Set.compl_subset_compl.2 (Set.preimage_mono (Core.deformationSupport_mono h)))

include hL in
theorem deformationBoundaryCirclePairRestriction_def (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (h : K ⊆ L) :
    𝒮.deformationBoundaryCirclePairRestriction hK hL I hJB h =
      @CirclePair.ofActionFunctorMap _ _ (TopCat.of (𝒜.deformationBoundary I hJB))
        (𝒮.deformationBoundaryMulAction I hJB) (𝒮.deformationBoundaryContinuousSMul I hJB) _ _
        (𝒮.deformationBoundarySMulCommClass I hJB) _ _ _ _ _ _
        (Set.compl_subset_compl.2 (Set.preimage_mono (Core.deformationSupport_mono h))) :=
  (rfl)

/-- The restriction of the boundary circle pairs is the identity on `∂ₓD`. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairRestriction_app_fst_apply (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (h : K ⊆ L) (Y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationBoundary I hJB) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationBoundaryCirclePairRestriction hK hL I hJB h).app Y)) p = p :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
  haveI := 𝒮.deformationBoundarySMulCommClass I hJB
  CirclePair.forget_map_ofActionFunctorMap_app_fst_apply
    (TopCat.of (𝒜.deformationBoundary I hJB))
    (𝒮.mapsTo_smul_compl_preimage_deformationSupport hL I hJB)
    (𝒮.mapsTo_smul_compl_preimage_deformationSupport hK I hJB) _ _ _ Y p

/-- The restriction of the boundary circle pairs is the identity on `∂ₓD`, read through
`deformationBoundaryCirclePairFunctorHomeomorph`. Unlike
`forget_map_deformationBoundaryCirclePairRestriction_app_fst_apply`, this applies to `p` typed as
a point of the ambient space of the pair underlying the boundary circle pair of `L`. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairRestriction_app_fst_apply' (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (h : K ⊆ L) (Y : SingleObj ((α : B) → Γ α))
    (p : (CirclePair.forget.obj ((𝒮.deformationBoundaryCirclePairFunctor hL I hJB).obj Y)).fst) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationBoundaryCirclePairRestriction hK hL I hJB h).app Y)) p =
      (𝒮.deformationBoundaryCirclePairFunctorHomeomorph hK I hJB Y).symm
        (𝒮.deformationBoundaryCirclePairFunctorHomeomorph hL I hJB Y p) :=
  𝒮.forget_map_deformationBoundaryCirclePairRestriction_app_fst_apply hK hL I hJB h Y p

/-- **The inclusion of the boundary circle pairs.** The inclusion `∂ₓD ⟶ D_(I,J,B)`, as an
equivariant map of circle pairs `(∂ₓD, ∂ₓD ∖ Z_K) ⟶ (D_(I,J,B), D_(I,J,B) ∖ Z_K)`. -/
def deformationBoundaryCirclePairInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒮.deformationBoundaryCirclePairFunctor hK I hJB ⟶ 𝒮.deformationCirclePairFunctor hK I hJB where
  app _ :=
    letI := 𝒮.deformationBoundaryMulAction I hJB
    haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
    letI := 𝒮.deformationMulAction I hJB
    haveI := 𝒮.deformationContinuousSMul I hJB
    CirclePair.ofHom (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
      (fun z p ↦ 𝒮.coe_deformationBoundaryCircleAction_apply z p) fun _ hp ↦ hp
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
      (congrArg₂ (· ≫ ·) (𝒮.forget_map_deformationBoundaryCirclePairFunctor_map hK I hJB g)
        (CirclePair.forget_map_ofHom
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) _ _)).trans <|
      (TopPair.ofSubsetMap_comp_ofSubsetMap_eq
        (g := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
        (g' := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
        (a' := TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
        (b' := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) _ _ _ _
        (ConcreteCategory.hom_ext _ _ fun p ↦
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
  exact CirclePair.forget_map_ofHom_fst_apply (X := TopCat.of (𝒜.deformationBoundary I hJB))
    (Y := TopCat.of (𝒜.deformationSpace I hJB))
    (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) _ _ p

/-- The inclusion of the boundary circle pairs is the inclusion `∂ₓD ⟶ D_(I,J,B)`, read through
`deformationBoundaryCirclePairFunctorHomeomorph` and `deformationCirclePairFunctorHomeomorph`.
Unlike `forget_map_deformationBoundaryCirclePairInclusion_app_fst_apply`, this applies to `p`
typed as a point of the ambient space of the pair underlying the boundary circle pair. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairInclusion_app_fst_apply' (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (Y : SingleObj ((α : B) → Γ α))
    (p : (CirclePair.forget.obj ((𝒮.deformationBoundaryCirclePairFunctor hK I hJB).obj Y)).fst) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationBoundaryCirclePairInclusion hK I hJB).app Y)) p =
      (𝒮.deformationCirclePairFunctorHomeomorph hK I hJB Y).symm
        (𝒮.deformationBoundaryCirclePairFunctorHomeomorph hK I hJB Y p).val :=
  (𝒮.forget_map_deformationBoundaryCirclePairInclusion_app_fst_apply hK I hJB Y p).trans
    (𝒮.deformationCirclePairFunctorHomeomorph_symm_apply hK I hJB Y _).symm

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
      (𝒜.mapsTo_deformationBoundaryMap_compl_preimage_deformationSupport hII' hI'J' hJ'J hJB K)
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
      (congrArg₂ (· ≫ ·) (𝒮.forget_map_deformationBoundaryCirclePairFunctor_map hK I hJB g)
        (CirclePair.forget_map_ofHom
          (TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB)) _ _)).trans <|
      (TopPair.ofSubsetMap_comp_ofSubsetMap_eq
        (g := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩)
        (g' := TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB))
        (a' := TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB))
        (b' := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩) _ _ _ _
        (ConcreteCategory.hom_ext _ _ fun p ↦
        𝒜.deformationBoundaryMap_smul hII' hI'J' hJ'J hJB g p)).trans <|
      (congrArg₂ (· ≫ ·) (CirclePair.forget_map_ofHom
          (TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB)) _ _)
        (𝒮.forget_map_deformationBoundaryCirclePairFunctor_map hK I' (hJ'J.trans hJB) g)).symm.trans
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
  exact CirclePair.forget_map_ofHom_fst_apply (X := TopCat.of (𝒜.deformationBoundary I hJB))
    (Y := TopCat.of (𝒜.deformationBoundary I' (hJ'J.trans hJB)))
    (TopCat.ofHom (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB)) _ _ p

/-- The comparison of the boundary circle pairs is the comparison map of physical boundary
pieces, read through `deformationBoundaryCirclePairFunctorHomeomorph`. Unlike
`forget_map_deformationBoundaryCirclePairArrow_app_fst_apply`, this applies to `p` typed as a
point of the ambient space of the pair underlying the source boundary circle pair. -/
@[simp]
theorem forget_map_deformationBoundaryCirclePairArrow_app_fst_apply' {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α))
    (p : (CirclePair.forget.obj ((𝒮.deformationBoundaryCirclePairFunctor hK I hJB).obj Y)).fst) :
    TopPair.Hom.fst (CirclePair.forget.map
      ((𝒮.deformationBoundaryCirclePairArrow hK hII' hI'J' hJ'J hJB).app Y)) p =
      (𝒮.deformationBoundaryCirclePairFunctorHomeomorph hK I' (hJ'J.trans hJB) Y).symm
        (𝒜.deformationBoundaryMap hII' hI'J' hJ'J hJB
          (𝒮.deformationBoundaryCirclePairFunctorHomeomorph hK I hJB Y p)) :=
  𝒮.forget_map_deformationBoundaryCirclePairArrow_app_fst_apply hK hII' hI'J' hJ'J hJB Y p

end Pairs

section PairLaws

variable {I I' I'' J J' J'' B : Finset A} {K L M : Set X} (hK : ∀ z : Circle, z • K = K)
  (hL : ∀ z : Circle, z • L = L) (hM : ∀ z : Circle, z • M = M)

@[simp]
theorem deformationBoundaryCirclePairRestriction_refl (hJB : J ⊆ B) :
    𝒮.deformationBoundaryCirclePairRestriction hK hK I hJB subset_rfl = 𝟙 _ := by
  ext Y p
  simp

@[reassoc (attr := simp)]
theorem deformationBoundaryCirclePairRestriction_comp_deformationBoundaryCirclePairRestriction
    (hJB : J ⊆ B) (h₁ : K ⊆ L) (h₂ : L ⊆ M) :
    𝒮.deformationBoundaryCirclePairRestriction hL hM I hJB h₂ ≫
        𝒮.deformationBoundaryCirclePairRestriction hK hL I hJB h₁ =
      𝒮.deformationBoundaryCirclePairRestriction hK hM I hJB (h₁.trans h₂) := by
  ext Y p
  simp

@[reassoc]
theorem deformationBoundaryCirclePairRestriction_comp_deformationBoundaryCirclePairArrow
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (h : K ⊆ L) :
    𝒮.deformationBoundaryCirclePairRestriction hK hL I hJB h ≫
        𝒮.deformationBoundaryCirclePairArrow hK hII' hI'J' hJ'J hJB =
      𝒮.deformationBoundaryCirclePairArrow hL hII' hI'J' hJ'J hJB ≫
        𝒮.deformationBoundaryCirclePairRestriction hK hL I' (hJ'J.trans hJB) h := by
  ext Y p
  simp

@[reassoc]
theorem deformationBoundaryCirclePairRestriction_comp_deformationBoundaryCirclePairInclusion
    (hJB : J ⊆ B) (h : K ⊆ L) :
    𝒮.deformationBoundaryCirclePairRestriction hK hL I hJB h ≫
        𝒮.deformationBoundaryCirclePairInclusion hK I hJB =
      𝒮.deformationBoundaryCirclePairInclusion hL I hJB ≫
        𝒮.deformationCirclePairRestriction hK hL I hJB h := by
  ext Y p
  simp

@[simp]
theorem deformationBoundaryCirclePairArrow_self (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒮.deformationBoundaryCirclePairArrow hK subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
  ext Y p
  simp

@[reassoc (attr := simp)]
theorem deformationBoundaryCirclePairArrow_comp_deformationBoundaryCirclePairArrow
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') (hJB : J ⊆ B) :
    𝒮.deformationBoundaryCirclePairArrow hK hII' hI'J' hJ'J hJB ≫
        𝒮.deformationBoundaryCirclePairArrow hK hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
      𝒮.deformationBoundaryCirclePairArrow hK (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J)
        hJB := by
  ext Y p
  simp only [NatTrans.comp_app, Functor.map_comp, TopPair.Hom.fst_comp, TopCat.hom_comp,
    ContinuousMap.comp_apply, forget_map_deformationBoundaryCirclePairArrow_app_fst_apply',
    Homeomorph.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]
  exact ContinuousMap.congr_fun
    (ImplicitAtlasWithBoundary.deformationBoundaryMap_comp_deformationBoundaryMap hII' hI'J' hJ'J
      hI'I'' hI''J'' hJ''J' hJB) _

/-- **The comparison of the boundary circle pairs commutes with their inclusion**: on the physical
boundary of `D_(I,J,B)`, the comparison of deformation circle pairs is the comparison of the
boundary circle pairs. -/
@[reassoc]
theorem deformationBoundaryCirclePairArrow_comp_deformationBoundaryCirclePairInclusion
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒮.deformationBoundaryCirclePairArrow hK hII' hI'J' hJ'J hJB ≫
        𝒮.deformationBoundaryCirclePairInclusion hK I' (hJ'J.trans hJB) =
      𝒮.deformationBoundaryCirclePairInclusion hK I hJB ≫
        𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB := by
  ext Y p
  simp

end PairLaws

/-! ### The boundary circle pairs as a K-presheaf on the quotient -/

section Presheaf

variable (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)

/-- **The boundary circle pairs as a K-presheaf on `X/S¹`**: on a compact set `K` of the quotient,
the boundary circle pair of its preimage `π⁻¹(K) ⊆ X`, which is invariant, with the action of
`Γ_B`; the restrictions are `deformationBoundaryCirclePairRestriction`. It is
`CirclePair.supportPairPresheaf` of the supports `Z_(π⁻¹(K)) ∩ ∂ₓD` on the physical boundary. -/
-- Exposed so that its values are definitionally the boundary circle pairs: the boundary complex is
-- defined through it, and its values typecheck against those pairs only then.
@[expose]
def deformationBoundaryCirclePairPresheaf :
    (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ ⥤
      (SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u}) :=
  @CirclePair.supportPairPresheaf _ _ (TopCat.of (𝒜.deformationBoundary I hJB))
    (𝒮.deformationBoundaryMulAction I hJB) (𝒮.deformationBoundaryContinuousSMul I hJB) _ _
    (𝒮.deformationBoundarySMulCommClass I hJB) _ _
    ⟨fun K ↦ Subtype.val ⁻¹'
        𝒜.deformationSupport I hJB (Quotient.mk (MulAction.orbitRel Circle X) ⁻¹' K),
      fun _ _ h ↦ Set.preimage_mono (Core.deformationSupport_mono (Set.preimage_mono h))⟩
    (fun z K ↦ 𝒮.mapsTo_smul_compl_preimage_deformationSupport
      (MulAction.smul_preimage_orbitRel_mk (K : Set _)) I hJB z)
    fun g _ p hp h ↦ hp ((Core.deformationAction_mem_deformationSupport_iff g p.val).1 h)

@[simp]
theorem deformationBoundaryCirclePairPresheaf_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.deformationBoundaryCirclePairPresheaf I hJB).obj K =
      𝒮.deformationBoundaryCirclePairFunctor
        (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) I hJB :=
  (rfl)

theorem deformationBoundaryCirclePairPresheaf_map
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L) :
    (𝒮.deformationBoundaryCirclePairPresheaf I hJB).map h =
      𝒮.deformationBoundaryCirclePairRestriction (MulAction.smul_preimage_orbitRel_mk _)
        (MulAction.smul_preimage_orbitRel_mk _) I hJB
        (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop))) :=
  (rfl)

/-- The inclusion of the boundary circle pairs, as a map of K-presheaves on `X/S¹`. -/
def deformationBoundaryCirclePairPresheafInclusion :
    𝒮.deformationBoundaryCirclePairPresheaf I hJB ⟶ 𝒮.deformationCirclePairPresheaf I hJB where
  app K := by
    exact 𝒮.deformationBoundaryCirclePairInclusion
      (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) I hJB
  naturality _ _ h := by
    rw [deformationBoundaryCirclePairPresheaf_map, deformationCirclePairPresheaf_map]
    exact 𝒮.deformationBoundaryCirclePairRestriction_comp_deformationBoundaryCirclePairInclusion
      _ _ hJB (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop)))

theorem deformationBoundaryCirclePairPresheafInclusion_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.deformationBoundaryCirclePairPresheafInclusion I hJB).app K =
      𝒮.deformationBoundaryCirclePairInclusion
        (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) I hJB := by
  -- The two sides agree by definition, but elaborating `(rfl)` against them fails to unify the
  -- values of the presheaves with the circle pair functors; `exact` succeeds.
  exact rfl

variable {I}

/-- The comparisons of the boundary circle pairs, for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, as a map of
K-presheaves on `X/S¹`. -/
def deformationBoundaryCirclePairPresheafArrow {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.deformationBoundaryCirclePairPresheaf I hJB ⟶
      𝒮.deformationBoundaryCirclePairPresheaf I' (hJ'J.trans hJB) where
  app K := by
    exact 𝒮.deformationBoundaryCirclePairArrow
      (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) hII' hI'J' hJ'J hJB
  naturality _ _ h := by
    exact 𝒮.deformationBoundaryCirclePairRestriction_comp_deformationBoundaryCirclePairArrow _ _
      hII' hI'J' hJ'J hJB (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop)))

theorem deformationBoundaryCirclePairPresheafArrow_app {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.deformationBoundaryCirclePairPresheafArrow hJB hII' hI'J' hJ'J).app K =
      𝒮.deformationBoundaryCirclePairArrow
        (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) hII' hI'J' hJ'J hJB := by
  -- As for `deformationBoundaryCirclePairPresheafInclusion_app`.
  exact rfl

@[simp]
theorem deformationBoundaryCirclePairPresheafArrow_self (hIJ : I ⊆ J) :
    𝒮.deformationBoundaryCirclePairPresheafArrow hJB subset_rfl hIJ subset_rfl = 𝟙 _ :=
  NatTrans.ext (funext fun K ↦ by
    exact 𝒮.deformationBoundaryCirclePairArrow_self
      (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) hIJ hJB)

@[reassoc (attr := simp)]
theorem
    deformationBoundaryCirclePairPresheafArrow_comp_deformationBoundaryCirclePairPresheafArrow
    {I' I'' J' J'' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'') (hJ''J' : J'' ⊆ J') :
    𝒮.deformationBoundaryCirclePairPresheafArrow hJB hII' hI'J' hJ'J ≫
        𝒮.deformationBoundaryCirclePairPresheafArrow (hJ'J.trans hJB) hI'I'' hI''J'' hJ''J' =
      𝒮.deformationBoundaryCirclePairPresheafArrow hJB (hII'.trans hI'I'') hI''J''
        (hJ''J'.trans hJ'J) :=
  NatTrans.ext (funext fun K ↦ by
    exact 𝒮.deformationBoundaryCirclePairArrow_comp_deformationBoundaryCirclePairArrow
      (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) hII' hI'J' hJ'J hI'I'' hI''J''
      hJ''J' hJB)

/-- The comparisons of the boundary circle pairs commute with their inclusions, as maps of
K-presheaves on `X/S¹`. -/
@[reassoc]
theorem
    deformationBoundaryCirclePairPresheafArrow_comp_deformationBoundaryCirclePairPresheafInclusion
    {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.deformationBoundaryCirclePairPresheafArrow hJB hII' hI'J' hJ'J ≫
        𝒮.deformationBoundaryCirclePairPresheafInclusion I' (hJ'J.trans hJB) =
      𝒮.deformationBoundaryCirclePairPresheafInclusion I hJB ≫
        𝒮.deformationCirclePairPresheafArrow hJB hII' hI'J' hJ'J :=
  NatTrans.ext (funext fun K ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, deformationBoundaryCirclePairPresheafArrow_app,
      deformationBoundaryCirclePairPresheafInclusion_app,
      deformationBoundaryCirclePairPresheafInclusion_app, deformationCirclePairPresheafArrow_app]
    exact 𝒮.deformationBoundaryCirclePairArrow_comp_deformationBoundaryCirclePairInclusion
      (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) hII' hI'J' hJ'J hJB)

end Presheaf

/-! ### The equivariant boundary complexes -/

section Complexes

variable (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (k : Type u) [CommRing k]

/-- **The equivariant boundary complex** `N'_IJ` of a circle-equivariant implicit atlas of virtual
dimension `d`, for `I ⊆ J ⊆ B` (Pardon, Definition 8.4.2): the K-presheaf of cochain complexes on
`X/S¹` whose value on a compact set `K` is the complex of `Γ_B`-invariant equivariant chains of the
physical boundary pair `(∂ₓD, ∂ₓD ∖ Z_(π⁻¹(K)))`, with coefficients in `o_(E_B)^∨`, in the cochain
degrees of the equivariant partial virtual complex `partialVirtualComplex`. It is the equivariant
analogue of Tau Ceti's `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplex`. -/
-- Exposed so that its values are definitionally the shifted limits: the statement of
-- `boundaryPartialComplexInclusion_app`, a map out of its values, typechecks only then.
@[expose]
def boundaryPartialComplex :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
      (TopCat.of (MulAction.orbitRel.Quotient Circle X)) :=
  𝒮.deformationBoundaryCirclePairPresheaf I hJB ⋙ partialVirtualChainsFunctor ρ k d B

/-- The value of the equivariant boundary complex on a compact set `K` of `X/S¹` is the limit of
the diagonal action of `Γ_B` on the equivariant chains of the physical boundary pair of `π⁻¹(K)`,
shifted by `-(d + m_B)`. -/
@[simp]
theorem boundaryPartialComplex_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.boundaryPartialComplex I hJB k).obj K =
      (limit (circleChains.diagonalAction (partialVirtualCoefficients ρ k B)
        (𝒮.deformationBoundaryCirclePairFunctor
          (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) I hJB)))⟦-(d + ∑ α ∈ B,
            (finrank ℝ (E α) : ℤ))⟧ :=
  (rfl)

/-- The restrictions of the equivariant boundary complex are induced by the restrictions of the
boundary circle pairs. -/
theorem boundaryPartialComplex_map
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L) :
    (𝒮.boundaryPartialComplex I hJB k).map h = (partialVirtualChainsFunctor ρ k d B).map
      (𝒮.deformationBoundaryCirclePairRestriction (MulAction.smul_preimage_orbitRel_mk _)
        (MulAction.smul_preimage_orbitRel_mk _) I hJB
        (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop)))) :=
  (rfl)

/-- The equivariant boundary complexes are concentrated in the cochain degrees `≤ d + m_B + 1`,
`m_B = dim E_B`, as the equivariant partial virtual complexes are
(`isStrictlyLE_partialVirtualComplex_obj`): the invariant equivariant chains are concentrated in
the cochain degrees `≤ 1` (`circleChains.isStrictlyLE_invariantFunctor_obj`), and the shift by
`-(d + m_B)` moves these to the degrees `≤ d + m_B + 1`. -/
instance isStrictlyLE_boundaryPartialComplex_obj
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    CochainComplex.IsStrictlyLE ((𝒮.boundaryPartialComplex I hJB k).obj K)
      (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) :=
  CochainComplex.isStrictlyLE_shift _ 1 _ _ (by lia)

/-- **The inclusion of the boundary chains** `i_* : N'_IJ ⟶ R_IJ` into the equivariant partial
virtual complex, induced by the inclusion of the boundary circle pairs. -/
def boundaryPartialComplexInclusion :
    𝒮.boundaryPartialComplex I hJB k ⟶ 𝒮.partialVirtualComplex I hJB k :=
  Functor.whiskerRight (𝒮.deformationBoundaryCirclePairPresheafInclusion I hJB)
    (partialVirtualChainsFunctor ρ k d B)

theorem boundaryPartialComplexInclusion_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.boundaryPartialComplexInclusion I hJB k).app K =
      (partialVirtualChainsFunctor ρ k d B).map
        (𝒮.deformationBoundaryCirclePairInclusion
          (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) I hJB) :=
  (rfl)

/-- If the boundary `∂X_J` of the thickening is empty, the equivariant boundary complex vanishes,
since the physical boundary `∂ₓD` is then empty. This is the equivariant analogue of Tau Ceti's
`TauCeti.ImplicitAtlasWithBoundary.isZero_boundaryPartialComplex_obj_of_boundary_eq_empty`. -/
theorem isZero_boundaryPartialComplex_obj_of_boundary_eq_empty (hJ : 𝒜.boundary J = ∅)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    IsZero ((𝒮.boundaryPartialComplex I hJB k).obj K) := by
  have := 𝒜.isEmpty_deformationBoundary_of_boundary_eq_empty I hJB hJ
  exact (shiftFunctor _ _).map_isZero
    (circleChains.isZero_invariantFunctor_obj_of_surjective _ fun p ↦ (this.false p).elim)

/-- If `X` has empty boundary `bd`, as for an implicit atlas without boundary, the equivariant
boundary complex vanishes: the physical boundary `∂ₓD` may be nonempty, but it misses the support
`Z_(π⁻¹(K))` (`disjoint_deformationBoundary_deformationSupport_of_bd_eq_empty`), so the subspace
`∂ₓD ∖ Z_(π⁻¹(K))` of the boundary circle pair is everything. -/
theorem isZero_boundaryPartialComplex_obj_of_bd_eq_empty (hbd : bd = ∅)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    IsZero ((𝒮.boundaryPartialComplex I hJB k).obj K) :=
  -- The boundary circle pair is exposed as `CirclePair.of` of the complement of the support, whose
  -- embedding is the inclusion of a subtype (`TopPair.ofSubset_map`); `rfl` sees through both.
  (shiftFunctor _ _).map_isZero (circleChains.isZero_invariantFunctor_obj_of_surjective _
    fun p ↦ ⟨⟨p, Set.disjoint_left.1
      (𝒜.disjoint_deformationBoundary_deformationSupport_of_bd_eq_empty hbd I hJB _)
        p.property⟩, rfl⟩)

variable {I}

/-- **The comparison of equivariant boundary complexes** `N'_IJ ⟶ N'_I'J'`, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`, induced by the comparisons of the boundary circle pairs, without weight, as
Tau Ceti's `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexMap`. -/
def boundaryPartialComplexMap {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) :
    𝒮.boundaryPartialComplex I hJB k ⟶ 𝒮.boundaryPartialComplex I' (hJ'J.trans hJB) k :=
  Functor.whiskerRight (𝒮.deformationBoundaryCirclePairPresheafArrow hJB hII' hI'J' hJ'J)
    (partialVirtualChainsFunctor ρ k d B)

theorem boundaryPartialComplexMap_app {I' J' : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.boundaryPartialComplexMap hJB k hII' hI'J' hJ'J).app K =
      (partialVirtualChainsFunctor ρ k d B).map
        (𝒮.deformationBoundaryCirclePairArrow
          (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) hII' hI'J' hJ'J hJB) :=
  (rfl)

/-- The comparison of an equivariant boundary complex with itself is the identity. -/
@[simp]
theorem boundaryPartialComplexMap_self (hIJ : I ⊆ J) :
    𝒮.boundaryPartialComplexMap hJB k subset_rfl hIJ subset_rfl = 𝟙 _ := by
  rw [boundaryPartialComplexMap, deformationBoundaryCirclePairPresheafArrow_self,
    Functor.whiskerRight_id']
  -- This is the identity of `deformationBoundaryCirclePairPresheaf ⋙ partialVirtualChainsFunctor`,
  -- which is the boundary complex by definition.
  rfl

/-- Comparisons of equivariant boundary complexes compose. -/
@[reassoc (attr := simp)]
theorem boundaryPartialComplexMap_comp_boundaryPartialComplexMap {I' I'' J' J'' : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') :
    𝒮.boundaryPartialComplexMap hJB k hII' hI'J' hJ'J ≫
        𝒮.boundaryPartialComplexMap (hJ'J.trans hJB) k hI'I'' hI''J'' hJ''J' =
      𝒮.boundaryPartialComplexMap hJB k (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) := by
  exact (Functor.whiskerRight_comp _ _ _).symm.trans (by
    rw [deformationBoundaryCirclePairPresheafArrow_comp_deformationBoundaryCirclePairPresheafArrow]
    rfl)

/-- **The inclusion of the boundary chains commutes with the comparisons**: the comparison of
equivariant partial virtual complexes restricts on the chains of the physical boundary to the
comparison of equivariant boundary complexes. -/
@[reassoc]
theorem boundaryPartialComplexInclusion_comp_partialVirtualComplexMap {I' J' : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.boundaryPartialComplexInclusion I hJB k ≫ 𝒮.partialVirtualComplexMap hJB k hII' hI'J' hJ'J =
      𝒮.boundaryPartialComplexMap hJB k hII' hI'J' hJ'J ≫
        𝒮.boundaryPartialComplexInclusion I' (hJ'J.trans hJB) k := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, boundaryPartialComplexInclusion_app,
    partialVirtualComplexMap_app, boundaryPartialComplexMap_app,
    boundaryPartialComplexInclusion_app]
  -- Both sides are the images under `F` of the two equal composites of maps of circle pairs
  -- (`deformationBoundaryCirclePairArrow_comp_deformationBoundaryCirclePairInclusion`), composed
  -- at values of the complexes that are values of `F` only by definition, so `F.map_comp` is
  -- applied as a term on each side.
  let F := partialVirtualChainsFunctor ρ k d B
  have h := congrArg F.map
    (𝒮.deformationBoundaryCirclePairArrow_comp_deformationBoundaryCirclePairInclusion
      (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) hII' hI'J' hJ'J hJB)
  exact (F.map_comp _ _).symm.trans (h.symm.trans (F.map_comp _ _))

end Complexes

end CircleEquivariantAtlas

end SymplecticGeometry
