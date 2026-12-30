/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Interval
public import Mathlib.Topology.Sheaves.KPresheaf
public import SymplecticGeometry.Topology.Category.CirclePair.SupportPair
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.VirtualComplex.Absolute
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.VirtualComplex.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.VirtualComplex.Transfer
public import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
public import SymplecticGeometry.Topology.Category.TopCat.OrbitQuotient
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Total
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Absolute
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.AbsoluteDiagram
import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Cone

/-!
# The comparison maps of the equivariant virtual complexes

Let `𝒮` be an `S¹`-equivariant structure on an implicit atlas with boundary `𝒜` of virtual
dimension `d` on a space `X`, and let `π : X → X/S¹` be the quotient map
`TopCat.orbitRelQuotientMk Circle X`, which is proper since the circle is compact
(`TopCat.isProperMap_orbitRelQuotientMk`, from Tau Ceti's
`MulAction.isProperMap_quotientMk_of_compactSpace`). This file
builds, for `I ⊆ J ⊆ B`, the map of K-presheaves on `X/S¹`
`SymplecticGeometry.CircleEquivariantAtlas.partialComparison` from the equivariant partial virtual
complex `𝒮.partialVirtualComplex I hJB k` to the pushforward `π_*` (Mathlib's
`TopCat.KPresheaf.pushforward`) of Tau Ceti's partial virtual complex
`𝒜.partialVirtualComplex k d I hJB`, and from these the comparison map
`SymplecticGeometry.CircleEquivariantAtlas.comparison` of the relative equivariant virtual complex
`𝒮.virtualComplex B k hΓ` to the pushforward of Tau Ceti's virtual complex
`𝒜.virtualComplex k hΓ d B`.

* **The circle pairs as pairs.** For a circle-invariant set `K ⊆ X`, the deformation circle pair
  functor of `K`, followed by the functor `CirclePair.forget`, is Tau Ceti's deformation pair
  functor of `K`, by identities: `deformationCirclePairForgetIso`. It commutes with the
  restrictions (`deformationCirclePairRestriction_forgetIso`) and with the comparisons
  (`deformationCirclePairArrow_forgetIso`). On compact sets of `X/S¹` these isomorphisms are the
  components of the isomorphism `deformationCirclePairPresheafForgetIso` of the deformation
  circle pairs of `π⁻¹(K)`, read as pairs, with Tau Ceti's deformation pairs of `π⁻¹(K)`, an
  instance of `CirclePair.supportPairPresheafForgetIso`, which gives its naturality.
* **The comparison of the chains.** `partialVirtualChainsComparison` is the natural
  transformation, in an action of `Γ_B` on a circle pair, from the invariant equivariant chains
  shifted by `-(d + m_B)` to Tau Ceti's invariant chains of the underlying pair in the cochain
  degrees `d + m_B - •`: the transfer `circleChains.invariantTransfer` shifted by `-(d + m_B)`,
  followed by the identification of `⟦1⟧ ⋙ ⟦-(d + m_B)⟧` with `⟦1 - (d + m_B)⟧`
  (`shiftFunctorAdd'`) and the inverse of Tau Ceti's
  `CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift` for
  `(d + m_B) + (1 - (d + m_B)) = 1`. No global sign is chosen: the map has only the degreewise
  signs `(-1)^(q(1 - d - m_B))` of `extendFunctorEmbeddingUpIntLEIsoShift`.
* **The partial comparison map.** `partialComparison` is `partialVirtualChainsComparison` at the
  deformation circle pairs of `π⁻¹(K)`, read through `deformationCirclePairPresheafForgetIso`.
  So its naturality in `K` comes from that of the transfer and of
  `CirclePair.supportPairPresheafForgetIso`.
  Its component at `K` is `partialComparison_app`.
* **Compatibility with the comparisons.** The partial comparison maps form commutative squares
  with the comparisons `partialVirtualComplexMap` of the equivariant partial virtual complexes and
  the pushforwards of Tau Ceti's comparisons `TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`
  (`partialVirtualComplexMap_comp_partialComparison`), by the naturality of
  `partialVirtualChainsComparison` and `deformationCirclePairArrow_forgetIso`; and so also with the
  interval arrows on both sides, which carry the same weight `|Γ_(J ∖ J')|⁻¹`
  (`partialVirtualComplexArrow_comp_partialComparison`).
* **The comparison map of the totals.** The partial comparison maps form a map of interval
  diagrams `partialComparisonDiagram`, from `partialVirtualDiagram` to the pushforward of Tau
  Ceti's diagram of partial virtual complexes. Its map of flag totals
  (`TopCat.KPresheaf.intervalDiagramTotalMap`) is formed at the truncation degree `d + m_B + 1` of
  the equivariant total, one above Tau Ceti's `d + m_B`. Tau Ceti's partial complexes vanish above
  `d + m_B`, so the totals formed at the two degrees agree
  (`TopCat.KPresheaf.intervalDiagramTotalTruncIso`), and the total of the pushed-forward diagram is
  the pushforward of the total (`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`). Composing
  the three gives `comparison`, with its component `comparison_app`; it commutes with the inclusions
  of the top partial complexes `virtualComplexTopι` and Tau Ceti's
  `TauCeti.ImplicitAtlas.Core.virtualComplexTopι` (`virtualComplexTopι_comp_comparison`).
* **The comparison of the boundary complexes.** On compact sets `K` of `X/S¹`, the boundary
  circle pairs of `π⁻¹(K)` of `Circle/VirtualComplex/Boundary.lean`, read as pairs through
  `CirclePair.forget`, are isomorphic to Tau Ceti's physical boundary pairs of `π⁻¹(K)`
  (`TauCeti.ImplicitAtlasWithBoundary.boundaryPairPresheaf`):
  `deformationBoundaryCirclePairPresheafForgetIso`, an instance of
  `CirclePair.supportPairPresheafForgetIso`. Tau Ceti's supports on the physical boundary
  (`TauCeti.ImplicitAtlasWithBoundary.boundarySupportHom`) agree with those of the circle pairs
  only by `TauCeti.ImplicitAtlasWithBoundary.boundarySupportHom_properPreimage_orbitRelQuotientMk`,
  so the components are the isomorphisms of pairs `TopPair.ofSubsetIso` of the identity of `∂ₓD`
  (`deformationBoundaryCirclePairPresheafForgetIso_hom_app_app`), and they commute with the
  restrictions (`deformationBoundaryCirclePairRestriction_forgetIso`). The map
  `boundaryPartialComparison` from the equivariant boundary complex `boundaryPartialComplex` to
  the pushforward of Tau Ceti's `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplex` is
  `partialVirtualChainsComparison` read through this isomorphism, as `partialComparison` is; its
  component at `K` is `boundaryPartialComparison_app`.
* **Compatibility of the boundary comparison maps.** On pairs, the isomorphisms
  `deformationBoundaryCirclePairPresheafForgetIso` and `deformationCirclePairPresheafForgetIso`
  turn the inclusions of the boundary circle pairs into Tau Ceti's
  `TauCeti.ImplicitAtlasWithBoundary.boundaryPairInclusion`
  (`deformationBoundaryCirclePairPresheafInclusion_forgetIso`), and the comparisons of boundary
  circle pairs into Tau Ceti's `TauCeti.ImplicitAtlasWithBoundary.boundaryPairArrow`
  (`deformationBoundaryCirclePairPresheafArrow_forgetIso`). By the naturality of
  `partialVirtualChainsComparison`, the comparison maps then form commutative squares with the
  inclusions of the boundary chains `boundaryPartialComplexInclusion` and `partialComparison`
  (`boundaryPartialComplexInclusion_comp_partialComparison`), with the comparisons
  `boundaryPartialComplexMap` (`boundaryPartialComplexMap_comp_boundaryPartialComparison`), and
  with the interval arrows `boundaryPartialComplexArrow`, which carry the same weight
  `|Γ_(J ∖ J')|⁻¹` on both sides (`boundaryPartialComplexArrow_comp_boundaryPartialComparison`).
* **The comparison maps of the absolute complexes.** The square of the inclusions of the boundary
  chains gives a map of mapping cones `absolutePartialComparison`, from the absolute equivariant
  partial complex `absolutePartialVirtualComplex` to the pushforward of Tau Ceti's
  `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex`. The pushforward is
  precomposition with the preimage functor, so it carries the mapping cone functor of Tau Ceti's
  inclusion to that of the pushed-forward inclusion by definition
  (`CategoryTheory.NatTrans.comp_mappingConeFunctor`). Its component is
  `absolutePartialComparison_app`. It commutes with the restrictions from the relative complexes
  (`partialVirtualComplexToAbsolute_comp_absolutePartialComparison`) and with the interval arrows
  (`absolutePartialVirtualComplexArrow_comp_absolutePartialComparison`), so it forms a map of
  interval diagrams `absolutePartialComparisonDiagram` from `absolutePartialVirtualDiagram` to the
  pushforward of Tau Ceti's `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualDiagram`,
  compatible with the restrictions of the diagrams
  (`partialVirtualDiagramToAbsolute_comp_absolutePartialComparisonDiagram`).
* **The comparison map of the absolute totals.** As for the relative complexes, the map of flag
  totals of `absolutePartialComparisonDiagram` is formed at the truncation degree `d + m_B + 1` of
  the absolute equivariant virtual complex `absoluteVirtualComplex`. The pushforward of Tau Ceti's
  absolute partial complexes vanishes above `d + m_B`, since these complexes do
  (`TauCeti.ImplicitAtlasWithBoundary.isStrictlyLE_absolutePartialVirtualDiagram_obj_obj`,
  `isStrictlyLE_absolutePartialVirtualDiagram_pushforward_obj_obj`), so
  `TopCat.KPresheaf.intervalDiagramTotalTruncIso` and
  `TopCat.KPresheaf.intervalDiagramTotalPushforwardIso` carry it to the pushforward of Tau Ceti's
  `TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplex`. The composite is
  `absoluteComparison`, with its component `absoluteComparison_app`; it commutes with the
  inclusions of the vertex `[B, B]` of the two diagrams
  (`intervalDiagramTotalVertexι_comp_absoluteComparison`).
* **The relative and the absolute comparison maps.** The comparison maps of the relative and of the
  absolute complexes commute with the restrictions `virtualComplexToAbsolute` and Tau Ceti's
  `TauCeti.ImplicitAtlasWithBoundary.virtualComplexToAbsolute`
  (`virtualComplexToAbsolute_comp_absoluteComparison`). Both restrictions and both comparison maps
  are maps of flag totals, so this follows from the square of interval diagrams
  `partialVirtualDiagramToAbsolute_comp_absolutePartialComparisonDiagram`, the naturality of
  `TopCat.KPresheaf.intervalDiagramTotalTruncIso` and that of
  `TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`.

In cochain degree `d + m_B - n` the partial comparison map sends the invariant equivariant chains
`C^{S¹}_{n-1}` to the invariant chains `C_n`, which Tau Ceti's partial complex has in that degree,
as Pardon's comparison of the equivariant and the ordinary virtual cochains does.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 8.4.2.
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module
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

/-! ### The deformation circle pairs read as pairs -/

section Pairs

variable {K L : Set X} (hK : ∀ z : Circle, z • K = K) (hL : ∀ z : Circle, z • L = L)

/-- **The deformation circle pairs are Tau Ceti's deformation pairs.** For a circle-invariant
set `K ⊆ X`, the deformation circle pair functor of `K`, followed by `CirclePair.forget`, is
isomorphic to Tau Ceti's deformation pair functor of `K`, by the identity of
`(D_(I,J,B), D_(I,J,B) ∖ Z_K)` at the one object of `SingleObj Γ_B`. -/
def deformationCirclePairForgetIso (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    𝒮.deformationCirclePairFunctor hK I hJB ⋙ CirclePair.forget ≅
      𝒜.deformationPairFunctor I hJB K :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {x y} g ↦ by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    -- The identities are typed across the two readings of the pair, which agree by definition, so
    -- `rw` cannot remove them; `exact` checks the composites up to that identification.
    exact (Category.comp_id _).trans
      ((𝒮.forget_map_deformationCirclePairFunctor_map hK I hJB g).trans (Category.id_comp _).symm)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
theorem deformationCirclePairForgetIso_hom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    Eq (α := (𝒜.deformationPairFunctor I hJB K).obj Y ⟶ (𝒜.deformationPairFunctor I hJB K).obj Y)
      ((𝒮.deformationCirclePairForgetIso hK I hJB).hom.app Y) (𝟙 _) :=
  (rfl)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
theorem deformationCirclePairForgetIso_inv_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    Eq (α := (𝒜.deformationPairFunctor I hJB K).obj Y ⟶ (𝒜.deformationPairFunctor I hJB K).obj Y)
      ((𝒮.deformationCirclePairForgetIso hK I hJB).inv.app Y) (𝟙 _) :=
  (rfl)

include hL in
/-- The identification of the deformation circle pairs with Tau Ceti's deformation pairs commutes
with the restrictions, for invariant sets `K ⊆ L`. -/
@[reassoc]
theorem deformationCirclePairRestriction_forgetIso (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (h : K ⊆ L) :
    Functor.whiskerRight (𝒮.deformationCirclePairRestriction hK hL I hJB h) CirclePair.forget ≫
        (𝒮.deformationCirclePairForgetIso hK I hJB).hom =
      (𝒮.deformationCirclePairForgetIso hL I hJB).hom ≫ 𝒜.deformationPairRestriction I hJB h := by
  ext Y : 2
  -- As in `deformationCirclePairForgetIso`, the identities are typed across the two readings of
  -- the pairs, so `rw` cannot remove them.
  exact (Category.comp_id _).trans
    ((𝒮.forget_map_deformationCirclePairRestriction_app hK hL I hJB h Y).trans
      (Category.id_comp _).symm)

/-- The identification of the deformation circle pairs with Tau Ceti's deformation pairs commutes
with the comparisons, for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`. -/
@[reassoc]
theorem deformationCirclePairArrow_forgetIso {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    Functor.whiskerRight (𝒮.deformationCirclePairArrow hK hII' hI'J' hJ'J hJB)
          CirclePair.forget ≫
        (𝒮.deformationCirclePairForgetIso hK I' (hJ'J.trans hJB)).hom =
      (𝒮.deformationCirclePairForgetIso hK I hJB).hom ≫
        𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K := by
  ext Y : 2
  -- As in `deformationCirclePairForgetIso`, the identities are typed across the two readings of
  -- the pairs, so `rw` cannot remove them.
  exact (Category.comp_id _).trans
    ((𝒮.forget_map_deformationCirclePairArrow_app hK hII' hI'J' hJ'J hJB Y).trans
      (Category.id_comp _).symm)

end Pairs

/-! ### The K-presheaf of deformation circle pairs read as pairs -/

variable (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)

/-- The support `Z_K` in `D_(I,J,B)` of the preimage `π⁻¹(K) ⊆ X` of a compact set `K` of `X/S¹`,
computed by `deformationSupportHom` on the compact set `π⁻¹(K)`, is the support of the set
`π⁻¹(K)`: these are the subsets of Tau Ceti's deformation pairs and of the deformation circle
pairs of `π⁻¹(K)`. -/
theorem _root_.TauCeti.ImplicitAtlas.Core.deformationSupportHom_properPreimage_orbitRelQuotientMk
    (𝒞 : ImplicitAtlas.Core Γ E ρ T act X)
    (K : Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X))) :
    𝒞.deformationSupportHom I hJB
        (Compacts.properPreimage (TopCat.isProperMap_orbitRelQuotientMk Circle X) K) =
      𝒞.deformationSupport I hJB (Quotient.mk (MulAction.orbitRel Circle X) ⁻¹' K) := by
  rw [Core.deformationSupportHom_apply, Compacts.coe_properPreimage,
    TopCat.coe_orbitRelQuotientMk, Compacts.carrier_eq_coe]

/-- **The deformation circle pairs of `π⁻¹(K)` are Tau Ceti's deformation pairs of `π⁻¹(K)`**, as
K-presheaves on `X/S¹`: the K-presheaf of deformation circle pairs, read as pairs through
`CirclePair.forget`, is isomorphic to Tau Ceti's K-presheaf of deformation pairs on `X`
pushed forward along the proper quotient map `π : X → X/S¹`
(`TopCat.KPresheaf.pushforward`), whose value at `K` is the deformation pair of `π⁻¹(K)`. It is
`CirclePair.supportPairPresheafForgetIso` for the supports in `D_(I,J,B)`, which agree by
`deformationSupportHom_properPreimage_orbitRelQuotientMk`; its components are
`deformationCirclePairForgetIso` (`deformationCirclePairPresheafForgetIso_hom_app`). -/
def deformationCirclePairPresheafForgetIso :
    𝒮.deformationCirclePairPresheaf I hJB ⋙
        (Functor.whiskeringRight _ _ _).obj CirclePair.forget.{u} ≅
      (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
        (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj
        (𝒜.deformationPairPresheaf I hJB) :=
  letI := 𝒮.deformationMulAction I hJB
  haveI := 𝒮.deformationContinuousSMul I hJB
  haveI := 𝒮.deformationSMulCommClass I hJB
  CirclePair.supportPairPresheafForgetIso _ _ _ _ _ _ _
    (𝒜.deformationSupportHom_properPreimage_orbitRelQuotientMk I hJB)

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
theorem deformationCirclePairPresheafForgetIso_hom_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    Eq (α := (𝒮.deformationCirclePairFunctor
          (MulAction.smul_preimage_orbitRel_mk
            (K.unop : Set (MulAction.orbitRel.Quotient Circle X)))
          I hJB ⋙ CirclePair.forget) ⟶
        (𝒜.deformationPairFunctor I hJB
          (Quotient.mk (MulAction.orbitRel Circle X) ⁻¹'
            (K.unop : Set (MulAction.orbitRel.Quotient Circle X)))))
      ((𝒮.deformationCirclePairPresheafForgetIso I hJB).hom.app K)
      (𝒮.deformationCirclePairForgetIso (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _))
        I hJB).hom := by
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  have := 𝒮.deformationSMulCommClass I hJB
  ext Y : 2
  refine ((congrArg (NatTrans.app · Y)
    (CirclePair.supportPairPresheafForgetIso_hom_app _ _ _ _ _ _ _ _ K)).trans
    (CirclePair.supportPairPresheafObjForgetIso_hom_app _ _ _ _ _ _ _ _ Y)).trans ?_
  rw [TopPair.ofSubsetIso_hom, deformationCirclePairForgetIso_hom_app]
  -- The two supports agree by definition, so the map of pairs induced by the identity of
  -- `D_(I,J,B)` is the identity of the one pair.
  exact TopPair.ofSubsetMap_id _

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Iso.hom_inv_id_app`, `Category.id_comp` and
-- `Category.comp_id` then no longer apply, so `simp` would stop cancelling it against the
-- component of the inverse.
theorem deformationCirclePairPresheafForgetIso_inv_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    Eq (α := (𝒜.deformationPairFunctor I hJB
          (Quotient.mk (MulAction.orbitRel Circle X) ⁻¹'
            (K.unop : Set (MulAction.orbitRel.Quotient Circle X)))) ⟶
        (𝒮.deformationCirclePairFunctor
          (MulAction.smul_preimage_orbitRel_mk
            (K.unop : Set (MulAction.orbitRel.Quotient Circle X)))
          I hJB ⋙ CirclePair.forget))
      ((𝒮.deformationCirclePairPresheafForgetIso I hJB).inv.app K)
      (𝒮.deformationCirclePairForgetIso (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _))
        I hJB).inv := by
  let := 𝒮.deformationMulAction I hJB
  have := 𝒮.deformationContinuousSMul I hJB
  have := 𝒮.deformationSMulCommClass I hJB
  ext Y : 2
  refine ((congrArg (NatTrans.app · Y)
    (CirclePair.supportPairPresheafForgetIso_inv_app _ _ _ _ _ _ _ _ K)).trans
    (CirclePair.supportPairPresheafObjForgetIso_inv_app _ _ _ _ _ _ _ _ Y)).trans ?_
  rw [TopPair.ofSubsetIso_inv, deformationCirclePairForgetIso_inv_app]
  -- As in `deformationCirclePairPresheafForgetIso_hom_app`.
  exact TopPair.ofSubsetMap_id _

/-! ### The comparison of the chains -/

variable (k : Type u) [CommRing k]

variable (ρ) in
/-- **The comparison of the equivariant and the ordinary partial virtual chains**, as a natural
transformation in an action `P` of `Γ_B` on a circle pair: from the invariant equivariant chains
of `P` shifted by `-(d + m_B)` (`partialVirtualChainsFunctor`) to Tau Ceti's invariant chains of
`P ⋙ CirclePair.forget` in the cochain degrees `d + m_B - •` (`invariantChainsFunctor`),
`m_B = dim E_B`. It is the transfer `circleChains.invariantTransfer` shifted by `-(d + m_B)`,
followed by the identification `shiftFunctorAdd'` of `⟦1⟧ ⋙ ⟦-(d + m_B)⟧` with
`⟦1 - (d + m_B)⟧` and the inverse of `CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift` for
`(d + m_B) + (1 - (d + m_B)) = 1`; it carries no sign beyond the degreewise signs of the latter. -/
def partialVirtualChainsComparison (d : ℤ) (B : Finset A) :
    partialVirtualChainsFunctor ρ k d B ⟶
      (Functor.whiskeringRight _ _ _).obj CirclePair.forget.{u} ⋙
        invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
  Functor.whiskerRight
      (circleChains.invariantTransfer (ModuleCat.{u} k) (partialVirtualCoefficients ρ k B))
      (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ)
        (-(d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))) ≫
    Functor.whiskerLeft ((Functor.whiskeringRight _ _ _).obj CirclePair.forget.{u} ⋙
        TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙ lim ⋙
          (ComplexShape.embeddingUpIntLE 1).extendFunctor (ModuleCat.{u} k))
      (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1
        (-(d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) (1 - (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
        (by ring)).inv ≫
    Functor.whiskerLeft ((Functor.whiskeringRight _ _ _).obj CirclePair.forget.{u} ⋙
        TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙ lim)
      (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k)
        (1 - (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) (by ring)).inv

omit [DecidableEq A] [∀ α, Finite (Γ α)] in
variable (ρ) in
/-- The component of the comparison of the partial virtual chains at `P`: the transfer at `P`
shifted by `-(d + m_B)`, followed by the inverses of `shiftFunctorAdd'` and of
`CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift`. -/
theorem partialVirtualChainsComparison_app (d : ℤ) (B : Finset A)
    (P : SingleObj ((α : B) → Γ α) ⥤ CirclePair.{u}) :
    (partialVirtualChainsComparison ρ k d B).app P =
      ((circleChains.invariantTransfer (ModuleCat.{u} k)
          (partialVirtualCoefficients ρ k B)).app P)⟦-(d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))⟧' ≫
        (shiftFunctorAdd' (CochainComplex (ModuleCat.{u} k) ℤ) 1
          (-(d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) (1 - (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))
          (by ring)).inv.app _ ≫
        (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k)
          (1 - (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) (by ring)).inv.app
          (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B)
            (P ⋙ CirclePair.forget))) :=
  (rfl)

/-! ### The partial comparison map -/

/-- **The partial comparison map** of a circle-equivariant implicit atlas of virtual dimension `d`,
for `I ⊆ J ⊆ B` (Pardon, Definition 8.4.2): the map of K-presheaves on `X/S¹` from the equivariant
partial virtual complex `R^{S¹}_IJ` to the pushforward, along the proper quotient map
`π : X → X/S¹`, of Tau Ceti's partial virtual complex `R_IJ`. On a compact set `K` of `X/S¹` it is
the comparison of the chains `partialVirtualChainsComparison` at the deformation circle pair of
`π⁻¹(K)`, read as Tau Ceti's deformation pair of `π⁻¹(K)` through
`deformationCirclePairPresheafForgetIso`. In cochain degree `d + m_B - n` it sends `C^{S¹}_{n-1}`
to `C_n`, with no global sign: only the degreewise signs of
`CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift`. -/
def partialComparison :
    𝒮.partialVirtualComplex I hJB k ⟶
      (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
        (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj
        (𝒜.partialVirtualComplex k d I hJB) :=
  Functor.whiskerLeft (𝒮.deformationCirclePairPresheaf I hJB)
      (partialVirtualChainsComparison ρ k d B) ≫
    Functor.whiskerRight (𝒮.deformationCirclePairPresheafForgetIso I hJB).hom
      (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))


/-- The component of the partial comparison map at a compact set `K` of `X/S¹`: the comparison of
the chains `partialVirtualChainsComparison` at the deformation circle pair of `π⁻¹(K)`, followed by
the map of invariant chains induced by its identification `deformationCirclePairForgetIso` with
Tau Ceti's deformation pair of `π⁻¹(K)`. By `partialVirtualChainsComparison_app`, the first map is
the transfer shifted by `-(d + m_B)`, followed by the inverses of `shiftFunctorAdd'` and of
`CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift`. -/
theorem partialComparison_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.partialComparison I hJB k).app K =
      (partialVirtualChainsComparison ρ k d B).app
          (𝒮.deformationCirclePairFunctor (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _))
            I hJB) ≫
        (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          ((𝒮.deformationCirclePairPresheafForgetIso I hJB).hom.app K) :=
  (rfl)

/-! ### Compatibility with the comparisons and the interval arrows -/

variable {I}

/-- **The partial comparison maps commute with the comparisons**, for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`: the
comparison `partialVirtualComplexMap` of the equivariant partial virtual complexes followed by the
partial comparison map of `(I', J')` is the partial comparison map of `(I, J)` followed by the
pushforward along `π : X → X/S¹` of Tau Ceti's comparison
`TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`. -/
@[reassoc]
theorem partialVirtualComplexMap_comp_partialComparison {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.partialVirtualComplexMap hJB k hII' hI'J' hJ'J ≫
        𝒮.partialComparison I' (hJ'J.trans hJB) k =
      𝒮.partialComparison I hJB k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB) := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, partialVirtualComplexMap_app, partialComparison_app,
    partialComparison_app, TopCat.KPresheaf.pushforward_map_app, Core.partialVirtualComplexMap_app,
    deformationCirclePairPresheafForgetIso_hom_app, deformationCirclePairPresheafForgetIso_hom_app]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine ((partialVirtualChainsComparison ρ k d B).naturality_assoc _ _).trans
    ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact (F.map_comp _ _).symm.trans ((F.congr_map (𝒮.deformationCirclePairArrow_forgetIso
    (MulAction.smul_preimage_orbitRel_mk _) hII' hI'J' hJ'J hJB)).trans (F.map_comp _ _))

/-- **The partial comparison maps commute with the interval arrows**, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`: the interval arrow `partialVirtualComplexArrow` of the equivariant partial
virtual complexes followed by the partial comparison map of `(I', J')` is the partial comparison
map of `(I, J)` followed by the pushforward along `π : X → X/S¹` of Tau Ceti's interval arrow
`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`. Both arrows carry the weight
`|Γ_(J ∖ J')|⁻¹`, so this follows from `partialVirtualComplexMap_comp_partialComparison`. -/
@[reassoc]
theorem partialVirtualComplexArrow_comp_partialComparison
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.partialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J ≫
        𝒮.partialComparison I' (hJ'J.trans hJB) k =
      𝒮.partialComparison I hJB k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB) := by
  rw [partialVirtualComplexArrow_def, Core.partialVirtualComplexArrow_def, Linear.smul_comp,
    partialVirtualComplexMap_comp_partialComparison]
  ext K : 2
  simp only [NatTrans.app_smul, NatTrans.comp_app, TopCat.KPresheaf.pushforward_map_app,
    Linear.comp_smul]


/-! ### The comparison map of the relative equivariant virtual complexes -/

section VirtualComplex

variable (B) (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The partial comparison maps as a map of interval diagrams**, for a finite set `B` of indices:
on each interval `I ⊆ J` of subsets of `B`, the partial comparison map `partialComparison` from the
equivariant partial virtual complex `R^{S¹}_IJ` to the pushforward along `π : X → X/S¹` of Tau
Ceti's `R_IJ`. It is natural in the interval by
`partialVirtualComplexArrow_comp_partialComparison`. -/
def partialComparisonDiagram :
    𝒮.partialVirtualDiagram B k hΓ ⟶
      𝒜.partialVirtualDiagram k hΓ d B ⋙
        TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X) where
  app x := 𝒮.partialComparison x.unop.fst.val x.unop.snd.property k
  naturality _ _ _ := 𝒮.partialVirtualComplexArrow_comp_partialComparison _ k hΓ _ _ _

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Category.id_comp`, `Category.comp_id` and
-- `NatTrans.naturality` then no longer apply.
theorem partialComparisonDiagram_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒮.partialVirtualComplex x.unop.fst.val x.unop.snd.property k ⟶
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj
          (𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property))
      ((𝒮.partialComparisonDiagram B k hΓ).app x)
      (𝒮.partialComparison x.unop.fst.val x.unop.snd.property k) :=
  (rfl)

/-- The values of the pushforward along `π : X → X/S¹` of Tau Ceti's diagram of partial virtual
complexes are concentrated in the cochain degrees `≤ d + m_B`, `m_B = dim E_B`, as Tau Ceti's
`isStrictlySupported_invariantChainsFunctor_obj` says of its values. -/
instance isStrictlyLE_partialVirtualDiagram_pushforward_obj_obj
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (((𝒜.partialVirtualDiagram k hΓ d B ⋙
        TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj x).obj
        K).IsStrictlyLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
  inferInstanceAs (((invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).obj
    _).IsStrictlySupported (ComplexShape.embeddingUpIntLE _))

/-- The values of the pushforward along `π : X → X/S¹` of Tau Ceti's diagram of partial virtual
complexes are concentrated in the cochain degrees `≤ d + m_B + 1`, the truncation degree of the
equivariant virtual complex. -/
instance isStrictlyLE_partialVirtualDiagram_pushforward_obj_obj_add_one
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (((𝒜.partialVirtualDiagram k hΓ d B ⋙
        TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj x).obj
        K).IsStrictlyLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) :=
  CochainComplex.isStrictlyLE_of_le _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) _ (by lia)

/-- **The comparison map of the relative equivariant virtual complexes**, for a finite set `B` of
indices (Pardon, Definition 8.4.2): the map of K-presheaves on `X/S¹` from the equivariant virtual
cochains relative to the boundary `C_(S¹,vir)(− rel ∂; B)` (`virtualComplex`) to the pushforward
along the proper quotient map `π : X → X/S¹` of Tau Ceti's virtual cochains `C_vir(− rel ∂; B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplex`). It is the map of flag totals
(`TopCat.KPresheaf.intervalDiagramTotalMap`) induced by the partial comparison maps
`partialComparisonDiagram`, at the truncation degree `d + m_B + 1` of the equivariant total,
followed by the identification `TopCat.KPresheaf.intervalDiagramTotalTruncIso` with the total at
Tau Ceti's degree `d + m_B`, which bounds Tau Ceti's partial complexes, and by the identification
`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso` of the total of the pushed-forward diagram
with the pushforward of the total. -/
def comparison :
    𝒮.virtualComplex B k hΓ ⟶
      (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
        (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj
        (𝒜.virtualComplex k hΓ d B) :=
  TopCat.KPresheaf.intervalDiagramTotalMap _ (𝒮.partialComparisonDiagram B k hΓ) ≫
    (TopCat.KPresheaf.intervalDiagramTotalTruncIso _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)
      (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).hom ≫
    (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _ _ _ _).hom

theorem comparison_def :
    𝒮.comparison B k hΓ =
      TopCat.KPresheaf.intervalDiagramTotalMap _ (𝒮.partialComparisonDiagram B k hΓ) ≫
        (TopCat.KPresheaf.intervalDiagramTotalTruncIso _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).hom ≫
        (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _ _ _ _).hom :=
  (rfl)

/-- The component of the comparison map at a compact set `K` of `X/S¹`: the map of extended totals
induced by the partial comparison maps at `K`, followed by the identification
`TauCeti.IntervalDiagram.totalExtendTruncIso` of the totals formed at `d + m_B + 1` and at
`d + m_B`. -/
theorem comparison_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.comparison B k hΓ).app K =
      (TopCat.KPresheaf.intervalDiagramTotalMap _ (𝒮.partialComparisonDiagram B k hΓ)).app K ≫
        (TopCat.KPresheaf.intervalDiagramTotalTruncIso _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).hom.app K := by
  rw [comparison_def, NatTrans.comp_app, NatTrans.comp_app,
    TopCat.KPresheaf.intervalDiagramTotalPushforwardIso_hom_app]
  -- The identity is typed across the two readings of the value at `K`, which agree by definition,
  -- so `rw` cannot remove it.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- **The comparison map commutes with the inclusions of the top partial complexes**: the inclusion
`virtualComplexTopι` of `R^{S¹}_BB` into the equivariant virtual complex, followed by the
comparison map, is the partial comparison map of `(B, B)` followed by the pushforward along
`π : X → X/S¹` of Tau Ceti's inclusion `TauCeti.ImplicitAtlas.Core.virtualComplexTopι`. -/
@[reassoc]
theorem virtualComplexTopι_comp_comparison :
    𝒮.virtualComplexTopι B k hΓ ≫ 𝒮.comparison B k hΓ =
      𝒮.partialComparison B (subset_refl B) k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.virtualComplexTopι k hΓ d B) := by
  rw [virtualComplexTopι_def, comparison_def,
    Core.virtualComplexTopι_eq_intervalDiagramTotalVertexι]
  -- The vertex inclusion is typed through the value of `partialVirtualDiagram` at `[⊤, ⊤]`, which
  -- is `R^{S¹}_BB` only by definition, so `rw` cannot rewrite after it; the squares of the vertex
  -- inclusion with the three maps are pasted instead. The component of `partialComparisonDiagram`
  -- at `[⊤, ⊤]` is, by definition, the partial comparison map of `(B, B)`.
  exact (TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap_assoc
      _ _ _ _).trans
    (congrArg (_ ≫ ·)
      ((TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalTruncIso_hom_assoc
        _ _ _ _ _).trans
      (TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalPushforwardIso_hom
        _ _ _ _ _)))

end VirtualComplex

/-! ### The comparison maps of the boundary complexes -/

section Boundary

variable (I)

variable (𝒜) in
/-- The support `Z_K ∩ ∂ₓD` on the physical boundary of the preimage `π⁻¹(K) ⊆ X` of a compact set
`K` of `X/S¹` is the preimage in `∂ₓD` of the support `Z_(π⁻¹(K))`: these are the subsets of
Tau Ceti's physical boundary pairs and of the boundary circle pairs of `π⁻¹(K)`. -/
theorem
    _root_.TauCeti.ImplicitAtlasWithBoundary.boundarySupportHom_properPreimage_orbitRelQuotientMk
    (K : Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X))) :
    𝒜.boundarySupportHom I hJB
        (Compacts.properPreimage (TopCat.isProperMap_orbitRelQuotientMk Circle X) K) =
      Subtype.val ⁻¹'
        𝒜.deformationSupport I hJB (Quotient.mk (MulAction.orbitRel Circle X) ⁻¹' K) := by
  rw [ImplicitAtlasWithBoundary.boundarySupportHom_apply, Compacts.coe_properPreimage,
    TopCat.coe_orbitRelQuotientMk, Compacts.carrier_eq_coe]

/-- **The boundary circle pairs of `π⁻¹(K)` are Tau Ceti's physical boundary pairs of `π⁻¹(K)`**,
as K-presheaves on `X/S¹`: the K-presheaf of boundary circle pairs
`deformationBoundaryCirclePairPresheaf`, read as pairs through `CirclePair.forget`, is isomorphic
to Tau Ceti's K-presheaf of physical boundary pairs
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairPresheaf` on `X` pushed forward along the proper
quotient map `π : X → X/S¹`. It is `CirclePair.supportPairPresheafForgetIso` for the supports on
`∂ₓD`, which agree by `boundarySupportHom_properPreimage_orbitRelQuotientMk`, so its components
are the isomorphisms of pairs induced by the identity of `∂ₓD`. -/
def deformationBoundaryCirclePairPresheafForgetIso :
    𝒮.deformationBoundaryCirclePairPresheaf I hJB ⋙
        (Functor.whiskeringRight _ _ _).obj CirclePair.forget.{u} ≅
      (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
        (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj
        (𝒜.boundaryPairPresheaf I hJB) :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
  haveI := 𝒮.deformationBoundarySMulCommClass I hJB
  CirclePair.supportPairPresheafForgetIso _ _ _ _ _ _ _
    (𝒜.boundarySupportHom_properPreimage_orbitRelQuotientMk I hJB)

/-- The component of `deformationBoundaryCirclePairPresheafForgetIso` at a compact set `K` of
`X/S¹`, at the one object of `SingleObj Γ_B`, is the isomorphism of pairs `TopPair.ofSubsetIso`
induced by the identity of `∂ₓD`, from the boundary circle pair `(∂ₓD, ∂ₓD ∖ Z_(π⁻¹(K)))` to Tau
Ceti's physical boundary pair of `π⁻¹(K)`, the same pair with its subset written through
`boundarySupportHom`. -/
theorem deformationBoundaryCirclePairPresheafForgetIso_hom_app_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom.app K).app Y =
      (TopPair.ofSubsetIso (X := TopCat.of (𝒜.deformationBoundary I hJB))
        (Y := TopCat.of (𝒜.deformationBoundary I hJB)) (Homeomorph.refl _)
        (CirclePair.supportPairPresheafObjForgetIso_mem_compl_iff
          (𝒜.boundarySupportHom_properPreimage_orbitRelQuotientMk I hJB) K.unop)).hom :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
  haveI := 𝒮.deformationBoundarySMulCommClass I hJB
  (congrArg (NatTrans.app · Y)
    (CirclePair.supportPairPresheafForgetIso_hom_app _ _ _ _ _ _ _ _ K)).trans
    (CirclePair.supportPairPresheafObjForgetIso_hom_app _ _ _ _ _ _ _ _ Y)

/-- The inverse of the component of `deformationBoundaryCirclePairPresheafForgetIso` at a compact
set `K` of `X/S¹`, at the one object of `SingleObj Γ_B`, is the inverse of the isomorphism of pairs
`TopPair.ofSubsetIso` induced by the identity of `∂ₓD`, as in
`deformationBoundaryCirclePairPresheafForgetIso_hom_app_app`. -/
theorem deformationBoundaryCirclePairPresheafForgetIso_inv_app_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) :
    ((𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).inv.app K).app Y =
      (TopPair.ofSubsetIso (X := TopCat.of (𝒜.deformationBoundary I hJB))
        (Y := TopCat.of (𝒜.deformationBoundary I hJB)) (Homeomorph.refl _)
        (CirclePair.supportPairPresheafObjForgetIso_mem_compl_iff
          (𝒜.boundarySupportHom_properPreimage_orbitRelQuotientMk I hJB) K.unop)).inv :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
  haveI := 𝒮.deformationBoundarySMulCommClass I hJB
  (congrArg (NatTrans.app · Y)
    (CirclePair.supportPairPresheafForgetIso_inv_app _ _ _ _ _ _ _ _ K)).trans
    (CirclePair.supportPairPresheafObjForgetIso_inv_app _ _ _ _ _ _ _ _ Y)

-- Not `@[simp]`: `simp` would rewrite this map to `𝟙 _` inside a composite that stays typed at
-- the objects before unfolding, where `Category.id_comp` and `Category.comp_id` then no longer
-- apply.
/-- On ambient spaces, the components of `deformationBoundaryCirclePairPresheafForgetIso` are the
identity of `∂ₓD`. -/
theorem deformationBoundaryCirclePairPresheafForgetIso_hom_app_app_fst
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) :
    Eq (α := TopCat.of (𝒜.deformationBoundary I hJB) ⟶ TopCat.of (𝒜.deformationBoundary I hJB))
      (TopPair.Hom.fst (((𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom.app K).app Y))
      (𝟙 _) :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
  haveI := 𝒮.deformationBoundarySMulCommClass I hJB
  (congrArg (fun f ↦ TopPair.Hom.fst (NatTrans.app f Y))
    (CirclePair.supportPairPresheafForgetIso_hom_app _ _ _ _ _ _ _ _ K)).trans
      (CirclePair.supportPairPresheafObjForgetIso_hom_app_fst _ _ _ _ _ _ _ _ Y)

-- Not `@[simp]`: `simp` would rewrite this map to `𝟙 _` inside a composite that stays typed at
-- the objects before unfolding, where `Category.id_comp` and `Category.comp_id` then no longer
-- apply.
/-- On ambient spaces, the inverses of the components of
`deformationBoundaryCirclePairPresheafForgetIso` are the identity of `∂ₓD`. -/
theorem deformationBoundaryCirclePairPresheafForgetIso_inv_app_app_fst
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) :
    Eq (α := TopCat.of (𝒜.deformationBoundary I hJB) ⟶ TopCat.of (𝒜.deformationBoundary I hJB))
      (TopPair.Hom.fst (((𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).inv.app K).app Y))
      (𝟙 _) :=
  letI := 𝒮.deformationBoundaryMulAction I hJB
  haveI := 𝒮.deformationBoundaryContinuousSMul I hJB
  haveI := 𝒮.deformationBoundarySMulCommClass I hJB
  (congrArg (fun f ↦ TopPair.Hom.fst (NatTrans.app f Y))
    (CirclePair.supportPairPresheafForgetIso_inv_app _ _ _ _ _ _ _ _ K)).trans
      (CirclePair.supportPairPresheafObjForgetIso_inv_app_fst _ _ _ _ _ _ _ _ Y)

/-- The identification `deformationBoundaryCirclePairPresheafForgetIso` of the boundary circle
pairs with Tau Ceti's physical boundary pairs commutes with the restrictions, for compact sets
`L ⊆ K` of `X/S¹`. This is the naturality of the isomorphism, the instance of
`CirclePair.supportPairPresheafObjForgetIso_hom_naturality` for the supports on `∂ₓD`. -/
theorem deformationBoundaryCirclePairRestriction_forgetIso
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L) :
    Functor.whiskerRight (𝒮.deformationBoundaryCirclePairRestriction
          (MulAction.smul_preimage_orbitRel_mk _) (MulAction.smul_preimage_orbitRel_mk _) I hJB
          (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop))))
          CirclePair.forget ≫
        (𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom.app L =
      (𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom.app K ≫
        (𝒜.boundaryPairPresheaf I hJB).map
          ((Compacts.properPreimage_mono
            (TopCat.isProperMap_orbitRelQuotientMk Circle X)).functor.op.map h) := by
  have := (𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom.naturality h
  rwa [Functor.comp_map, Functor.whiskeringRight_obj_map, deformationBoundaryCirclePairPresheaf_map,
    TopCat.KPresheaf.pushforward_obj_map] at this

-- Not generated by `@[reassoc]`: the objects of the two composites are typed through the
-- whiskered and pushed-forward presheaves, which they are only by definition, so
-- `Category.assoc` does not apply to the generated form, which would stay left-associated.
/-- `deformationBoundaryCirclePairRestriction_forgetIso` followed by a further map `g`. -/
theorem deformationBoundaryCirclePairRestriction_forgetIso_assoc
    {K L : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ} (h : K ⟶ L)
    {Z : SingleObj ((α : B) → Γ α) ⥤ TopPair}
    (g : ((TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
      (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj (𝒜.boundaryPairPresheaf I hJB)).obj L ⟶
        Z) :
    Functor.whiskerRight (𝒮.deformationBoundaryCirclePairRestriction
          (MulAction.smul_preimage_orbitRel_mk _) (MulAction.smul_preimage_orbitRel_mk _) I hJB
          (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop))))
          CirclePair.forget ≫
        (𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom.app L ≫ g =
      (𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom.app K ≫
        (𝒜.boundaryPairPresheaf I hJB).map
          ((Compacts.properPreimage_mono
            (TopCat.isProperMap_orbitRelQuotientMk Circle X)).functor.op.map h) ≫ g :=
  ((Category.assoc _ _ _).symm.trans
    (𝒮.deformationBoundaryCirclePairRestriction_forgetIso I hJB h =≫ g)).trans
      (Category.assoc _ _ _)

/-- **The comparison map of the equivariant boundary complexes**, for `I ⊆ J ⊆ B` (Pardon,
Definition 8.4.2): the map of K-presheaves on `X/S¹` from the equivariant boundary complex
`boundaryPartialComplex` to the pushforward, along the proper quotient map `π : X → X/S¹`, of Tau
Ceti's boundary partial complex `TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplex`. On a
compact set `K` of `X/S¹` it is the comparison of the chains `partialVirtualChainsComparison` at the
boundary circle pair of `π⁻¹(K)`, read as Tau Ceti's physical boundary pair of `π⁻¹(K)` through
`deformationBoundaryCirclePairPresheafForgetIso`, as `partialComparison` is for the partial virtual
complexes. -/
def boundaryPartialComparison :
    𝒮.boundaryPartialComplex I hJB k ⟶
      (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
        (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj
        (𝒜.boundaryPartialComplex k I hJB) :=
  Functor.whiskerLeft (𝒮.deformationBoundaryCirclePairPresheaf I hJB)
      (partialVirtualChainsComparison ρ k d B) ≫
    Functor.whiskerRight (𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom
      (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)))

/-- The component of the comparison map of the boundary complexes at a compact set `K` of `X/S¹`:
the comparison of the chains `partialVirtualChainsComparison` at the boundary circle pair of
`π⁻¹(K)`, followed by the map of invariant chains induced by the component at `K` of
`deformationBoundaryCirclePairPresheafForgetIso`, its identification with Tau Ceti's physical
boundary pair of `π⁻¹(K)`. -/
theorem boundaryPartialComparison_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.boundaryPartialComparison I hJB k).app K =
      (partialVirtualChainsComparison ρ k d B).app
          (𝒮.deformationBoundaryCirclePairFunctor
            (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _)) I hJB) ≫
        (invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).map
          ((𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom.app K) :=
  (rfl)

/-! ### Compatibility of the boundary comparison maps -/

/-- The identifications of the boundary circle pairs and of the deformation circle pairs of
`π⁻¹(K)` with Tau Ceti's pairs commute with the inclusions, as maps of K-presheaves on `X/S¹`:
the inclusion `deformationBoundaryCirclePairPresheafInclusion` of the boundary circle pairs, read
as pairs, followed by `deformationCirclePairPresheafForgetIso`, is
`deformationBoundaryCirclePairPresheafForgetIso` followed by the pushforward along `π` of Tau
Ceti's inclusion of the physical boundary pairs
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairInclusion`. -/
@[reassoc]
theorem deformationBoundaryCirclePairPresheafInclusion_forgetIso :
    Functor.whiskerRight (𝒮.deformationBoundaryCirclePairPresheafInclusion I hJB)
          ((Functor.whiskeringRight _ _ _).obj CirclePair.forget) ≫
        (𝒮.deformationCirclePairPresheafForgetIso I hJB).hom =
      (𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.boundaryPairInclusion I hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskeringRight_obj_map, TopCat.KPresheaf.pushforward_map_app]
  ext Y : 2
  refine TopPair.hom_ext_of_fst _ ?_
  simp only [NatTrans.comp_app, TopPair.Hom.fst_comp,
    deformationCirclePairPresheafForgetIso_hom_app,
    deformationBoundaryCirclePairPresheafInclusion_app,
    deformationBoundaryCirclePairPresheafForgetIso_hom_app_app_fst]
  -- On ambient spaces both composites are the inclusion `∂ₓD ⟶ D_(I,J,B)`. The identities left on
  -- both sides are typed across the two readings of the pairs, which agree by definition, so
  -- neither `rw` nor `simp` removes them; `exact` checks the composites up to that identification.
  exact ConcreteCategory.hom_ext _ _ fun p ↦
    (𝒮.forget_map_deformationBoundaryCirclePairInclusion_app_fst_apply _ I hJB Y p).trans
      (𝒜.boundaryPairInclusion_app_app_fst_apply I hJB _ Y p).symm

/-- **The boundary comparison maps commute with the inclusions of the boundary chains**: the
inclusion `boundaryPartialComplexInclusion` of the equivariant boundary complex followed by the
partial comparison map is the comparison map of the boundary complexes followed by the
pushforward along `π : X → X/S¹` of Tau Ceti's inclusion of the boundary chains
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexInclusion`. -/
@[reassoc]
theorem boundaryPartialComplexInclusion_comp_partialComparison :
    𝒮.boundaryPartialComplexInclusion I hJB k ≫ 𝒮.partialComparison I hJB k =
      𝒮.boundaryPartialComparison I hJB k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.boundaryPartialComplexInclusion k I hJB) := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, boundaryPartialComplexInclusion_app,
    ← deformationBoundaryCirclePairPresheafInclusion_app,
    partialComparison_app, boundaryPartialComparison_app, TopCat.KPresheaf.pushforward_map_app,
    ImplicitAtlasWithBoundary.boundaryPartialComplexInclusion_app]
  have h := NatTrans.congr_app (𝒮.deformationBoundaryCirclePairPresheafInclusion_forgetIso I hJB) K
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskeringRight_obj_map, TopCat.KPresheaf.pushforward_map_app] at h
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine ((partialVirtualChainsComparison ρ k d B).naturality_assoc _ _).trans
    ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact (F.map_comp _ _).symm.trans
    ((F.congr_map h).trans
      (F.map_comp _ _))

variable {I}

/-- The identification `deformationBoundaryCirclePairPresheafForgetIso` of the boundary circle
pairs with Tau Ceti's physical boundary pairs commutes with the comparisons, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`, as maps of K-presheaves on `X/S¹`: the comparison
`deformationBoundaryCirclePairPresheafArrow` of the boundary circle pairs, read as pairs,
corresponds to the pushforward along `π` of Tau Ceti's comparison of the physical boundary pairs
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairArrow`. -/
@[reassoc]
theorem deformationBoundaryCirclePairPresheafArrow_forgetIso {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    Functor.whiskerRight (𝒮.deformationBoundaryCirclePairPresheafArrow hJB hII' hI'J' hJ'J)
          ((Functor.whiskeringRight _ _ _).obj CirclePair.forget) ≫
        (𝒮.deformationBoundaryCirclePairPresheafForgetIso I' (hJ'J.trans hJB)).hom =
      (𝒮.deformationBoundaryCirclePairPresheafForgetIso I hJB).hom ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.boundaryPairArrow hII' hI'J' hJ'J hJB) := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskeringRight_obj_map, TopCat.KPresheaf.pushforward_map_app]
  ext Y : 2
  refine TopPair.hom_ext_of_fst _ ?_
  simp only [NatTrans.comp_app, TopPair.Hom.fst_comp,
    deformationBoundaryCirclePairPresheafForgetIso_hom_app_app_fst,
    deformationBoundaryCirclePairPresheafArrow_app]
  -- On ambient spaces both composites are the comparison map of physical boundary pieces. As in
  -- `deformationBoundaryCirclePairPresheafInclusion_forgetIso`, the identities left on both sides
  -- are typed across the two readings of the pairs, and `exact` checks the composites up to that.
  exact ConcreteCategory.hom_ext _ _ fun p ↦
    (𝒮.forget_map_deformationBoundaryCirclePairArrow_app_fst_apply _ hII' hI'J' hJ'J hJB Y p).trans
      (𝒜.boundaryPairArrow_app_app_fst_apply hII' hI'J' hJ'J hJB _ Y p).symm

/-- **The boundary comparison maps commute with the comparisons**, for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`: the
comparison `boundaryPartialComplexMap` of the equivariant boundary complexes followed by the
comparison map of the boundary complexes of `(I', J')` is the comparison map of the boundary
complexes of `(I, J)` followed by the pushforward along `π : X → X/S¹` of Tau Ceti's comparison
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexMap`. -/
@[reassoc]
theorem boundaryPartialComplexMap_comp_boundaryPartialComparison {I' J' : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.boundaryPartialComplexMap hJB k hII' hI'J' hJ'J ≫
        𝒮.boundaryPartialComparison I' (hJ'J.trans hJB) k =
      𝒮.boundaryPartialComparison I hJB k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.boundaryPartialComplexMap k hII' hI'J' hJ'J hJB) := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, boundaryPartialComplexMap_app,
    ← deformationBoundaryCirclePairPresheafArrow_app, boundaryPartialComparison_app,
    boundaryPartialComparison_app, TopCat.KPresheaf.pushforward_map_app,
    ImplicitAtlasWithBoundary.boundaryPartialComplexMap_app]
  have h := NatTrans.congr_app
    (𝒮.deformationBoundaryCirclePairPresheafArrow_forgetIso hJB hII' hI'J' hJ'J) K
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskeringRight_obj_map, TopCat.KPresheaf.pushforward_map_app] at h
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine ((partialVirtualChainsComparison ρ k d B).naturality_assoc _ _).trans
    ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
  exact (F.map_comp _ _).symm.trans
    ((F.congr_map h).trans
      (F.map_comp _ _))

/-- **The boundary comparison maps commute with the interval arrows**, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`: the interval arrow `boundaryPartialComplexArrow` of the equivariant
boundary complexes followed by the comparison map of the boundary complexes of `(I', J')` is the
comparison map of the boundary complexes of `(I, J)` followed by the pushforward along
`π : X → X/S¹` of Tau Ceti's interval arrow
`TauCeti.ImplicitAtlasWithBoundary.boundaryPartialComplexArrow`. Both arrows carry the weight
`|Γ_(J ∖ J')|⁻¹`, so this follows from `boundaryPartialComplexMap_comp_boundaryPartialComparison`.
-/
@[reassoc]
theorem boundaryPartialComplexArrow_comp_boundaryPartialComparison
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.boundaryPartialComplexArrow hJB k hΓ hII' hI'J' hJ'J ≫
        𝒮.boundaryPartialComparison I' (hJ'J.trans hJB) k =
      𝒮.boundaryPartialComparison I hJB k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.boundaryPartialComplexArrow k hΓ hII' hI'J' hJ'J hJB) := by
  rw [boundaryPartialComplexArrow_def, ImplicitAtlasWithBoundary.boundaryPartialComplexArrow_def,
    Linear.smul_comp, boundaryPartialComplexMap_comp_boundaryPartialComparison]
  ext K : 2
  simp only [NatTrans.app_smul, NatTrans.comp_app, TopCat.KPresheaf.pushforward_map_app,
    Linear.comp_smul]

end Boundary

/-! ### The comparison maps of the absolute equivariant partial complexes -/

section Absolute

variable (I)

/-- **The comparison map of the absolute equivariant partial complexes**, for `I ⊆ J ⊆ B`
(Pardon, Definition 8.4.2): the map of K-presheaves on `X/S¹` from the absolute equivariant
partial virtual complex `cone (i_*)` (`absolutePartialVirtualComplex`) to the pushforward along the
proper quotient map `π : X → X/S¹` of Tau Ceti's absolute partial virtual complex
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplex`. It is the map of mapping cones
(`CategoryTheory.NatTrans.mappingConeFunctorMap`) of the square
`boundaryPartialComplexInclusion_comp_partialComparison`, formed by the comparison maps of the
boundary and of the partial virtual complexes. -/
def absolutePartialComparison :
    𝒮.absolutePartialVirtualComplex I hJB k ⟶
      (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
        (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj
        (𝒜.absolutePartialVirtualComplex k I hJB) :=
  -- The target of the map of mapping cones is the mapping cone functor of the pushed-forward
  -- inclusion of the boundary chains. The pushforward is precomposition with the preimage functor,
  -- and Tau Ceti's absolute partial complex is the mapping cone functor of that inclusion, so the
  -- two are the same K-presheaf by definition (`NatTrans.comp_mappingConeFunctor`).
  NatTrans.mappingConeFunctorMap _ _
    (𝒮.boundaryPartialComplexInclusion_comp_partialComparison I hJB k)

/-- The component of the comparison map of the absolute equivariant partial complexes at a compact
set `K` of `X/S¹` is the map of mapping cones induced by the comparison maps of the boundary and of
the partial virtual complexes at `K`. -/
theorem absolutePartialComparison_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.absolutePartialComparison I hJB k).app K =
      CochainComplex.mappingCone.map _ _ ((𝒮.boundaryPartialComparison I hJB k).app K)
        ((𝒮.partialComparison I hJB k).app K)
        (NatTrans.congr_app (𝒮.boundaryPartialComplexInclusion_comp_partialComparison I hJB k)
          K) :=
  (rfl)

/-- **The comparison maps commute with the restrictions from the relative to the absolute
complexes**: the restriction `partialVirtualComplexToAbsolute` of the equivariant complexes
followed by the comparison map of the absolute complexes is the partial comparison map followed by
the pushforward along `π : X → X/S¹` of Tau Ceti's restriction
`TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexToAbsolute`. -/
@[reassoc]
theorem partialVirtualComplexToAbsolute_comp_absolutePartialComparison :
    𝒮.partialVirtualComplexToAbsolute I hJB k ≫ 𝒮.absolutePartialComparison I hJB k =
      𝒮.partialComparison I hJB k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.partialVirtualComplexToAbsolute k I hJB) := by
  -- Tau Ceti's restriction is not exposed: it is the inclusion of the mapping cone by
  -- `TauCeti.ImplicitAtlasWithBoundary.partialVirtualComplexToAbsolute_app`, as the library's is
  -- by `partialVirtualComplexToAbsolute_app`.
  have hS : 𝒮.partialVirtualComplexToAbsolute I hJB k =
      NatTrans.mappingConeInr (𝒮.boundaryPartialComplexInclusion I hJB k) :=
    NatTrans.ext (funext (𝒮.partialVirtualComplexToAbsolute_app I hJB k))
  have hT : 𝒜.partialVirtualComplexToAbsolute k I hJB =
      NatTrans.mappingConeInr (𝒜.boundaryPartialComplexInclusion k I hJB) :=
    NatTrans.ext (funext (𝒜.partialVirtualComplexToAbsolute_app k I hJB))
  rw [hS, hT]
  -- `π_*` is precomposition with the preimage functor (`TopCat.KPresheaf.pushforward`), so it
  -- carries the inclusion `NatTrans.mappingConeInr` to the whiskered inclusion.
  exact (NatTrans.mappingConeInr_comp_mappingConeFunctorMap _ _ _).trans
    (congrArg _ (NatTrans.whiskerLeft_mappingConeInr _ _).symm)

variable {I}

/-- **The comparison maps of the absolute complexes commute with the interval arrows**, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`: the interval arrow `absolutePartialVirtualComplexArrow` of the absolute
equivariant partial complexes followed by the comparison map of `(I', J')` is the comparison map of
`(I, J)` followed by the pushforward along `π : X → X/S¹` of Tau Ceti's interval arrow
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplexArrow`. On each compact set both
sides are maps of mapping cones, and their squares are
`boundaryPartialComplexArrow_comp_boundaryPartialComparison` and
`partialVirtualComplexArrow_comp_partialComparison`. -/
@[reassoc]
theorem absolutePartialVirtualComplexArrow_comp_absolutePartialComparison
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I' J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) :
    𝒮.absolutePartialVirtualComplexArrow hJB k hΓ hII' hI'J' hJ'J ≫
        𝒮.absolutePartialComparison I' (hJ'J.trans hJB) k =
      𝒮.absolutePartialComparison I hJB k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.absolutePartialVirtualComplexArrow k hΓ hII' hI'J' hJ'J hJB) := by
  -- Tau Ceti's interval arrow is not exposed: it is the map of mapping cone functors of
  -- `boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow` by
  -- `TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualComplexArrow_app`.
  have hT : 𝒜.absolutePartialVirtualComplexArrow k hΓ hII' hI'J' hJ'J hJB =
      NatTrans.mappingConeFunctorMap _ _
        (ImplicitAtlasWithBoundary.boundaryPartialComplexInclusion_comp_partialVirtualComplexArrow
          (𝒜 := 𝒜) hΓ hII' hI'J' hJ'J hJB) :=
    NatTrans.ext (funext (ImplicitAtlasWithBoundary.absolutePartialVirtualComplexArrow_app
      (𝒜 := 𝒜) hΓ hII' hI'J' hJ'J hJB))
  rw [absolutePartialVirtualComplexArrow_def, hT]
  -- `π_*` is precomposition with the preimage functor (`TopCat.KPresheaf.pushforward`), so it
  -- carries Tau Ceti's map of mapping cone functors to the whiskered one.
  refine (NatTrans.mappingConeFunctorMap_comp ..).symm.trans (Eq.trans ?_
    ((NatTrans.mappingConeFunctorMap_comp ..).trans
      (congrArg _ (NatTrans.whiskerLeft_mappingConeFunctorMap ..).symm)))
  congr 1
  · exact 𝒮.boundaryPartialComplexArrow_comp_boundaryPartialComparison hJB k hΓ hII' hI'J' hJ'J
  · exact 𝒮.partialVirtualComplexArrow_comp_partialComparison hJB k hΓ hII' hI'J' hJ'J

variable (B) (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The comparison maps of the absolute complexes as a map of interval diagrams**, for a finite
set `B` of indices: on each interval `I ⊆ J` of subsets of `B`, the comparison map
`absolutePartialComparison` from the absolute equivariant partial complex `cone (i_*)_IJ` to the
pushforward along `π : X → X/S¹` of Tau Ceti's absolute partial complex. Its target is the
pushforward of Tau Ceti's interval diagram
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualDiagram`, which is a cone diagram through
`TauCeti.ImplicitAtlasWithBoundary.absolutePartialVirtualDiagramIsoMappingCone`. It is natural in
the interval by `absolutePartialVirtualComplexArrow_comp_absolutePartialComparison`. -/
def absolutePartialComparisonDiagram :
    𝒮.absolutePartialVirtualDiagram B k hΓ ⟶
      𝒜.absolutePartialVirtualDiagram k hΓ B ⋙
        TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X) where
  app x := 𝒮.absolutePartialComparison x.unop.fst.val x.unop.snd.property k
  naturality x y f := by
    rw [absolutePartialVirtualDiagram_map]
    exact 𝒮.absolutePartialVirtualComplexArrow_comp_absolutePartialComparison _ k hΓ _ _ _

-- Not `@[simp]`: `simp` would rewrite this component inside a composite that stays typed at
-- the objects before unfolding, where `Category.id_comp`, `Category.comp_id` and
-- `NatTrans.naturality` then no longer apply.
theorem absolutePartialComparisonDiagram_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := 𝒮.absolutePartialVirtualComplex x.unop.fst.val x.unop.snd.property k ⟶
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj
          (𝒜.absolutePartialVirtualComplex k x.unop.fst.val x.unop.snd.property))
      ((𝒮.absolutePartialComparisonDiagram B k hΓ).app x)
      (𝒮.absolutePartialComparison x.unop.fst.val x.unop.snd.property k) :=
  (rfl)

/-- **The comparison maps commute with the restrictions, as maps of interval diagrams**: the
restriction `partialVirtualDiagramToAbsolute` of the equivariant diagrams followed by the map of
interval diagrams of the absolute comparison maps is the map of interval diagrams of the partial
comparison maps followed by the pushforward along `π : X → X/S¹` of Tau Ceti's restriction
`TauCeti.ImplicitAtlasWithBoundary.partialVirtualDiagramToAbsolute`. -/
@[reassoc]
theorem partialVirtualDiagramToAbsolute_comp_absolutePartialComparisonDiagram :
    𝒮.partialVirtualDiagramToAbsolute B k hΓ ≫ 𝒮.absolutePartialComparisonDiagram B k hΓ =
      𝒮.partialComparisonDiagram B k hΓ ≫
        Functor.whiskerRight (𝒜.partialVirtualDiagramToAbsolute k hΓ B)
          (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
            (TopCat.isProperMap_orbitRelQuotientMk Circle X)) := by
  ext x : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, partialVirtualDiagramToAbsolute_app,
    absolutePartialComparisonDiagram_app, partialComparisonDiagram_app, Functor.whiskerRight_app,
    ImplicitAtlasWithBoundary.partialVirtualDiagramToAbsolute_app]
  exact 𝒮.partialVirtualComplexToAbsolute_comp_absolutePartialComparison _ _ k

/-- The values of the pushforward along `π : X → X/S¹` of Tau Ceti's diagram of absolute partial
virtual complexes are concentrated in the cochain degrees `≤ d + m_B`, `m_B = dim E_B`, since the
values of that diagram are (`isStrictlyLE_absolutePartialVirtualDiagram_obj_obj`). -/
instance isStrictlyLE_absolutePartialVirtualDiagram_pushforward_obj_obj
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (((𝒜.absolutePartialVirtualDiagram k hΓ B ⋙
        TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj x).obj
        K).IsStrictlyLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) :=
  inferInstanceAs ((((𝒜.absolutePartialVirtualDiagram k hΓ B).obj x).obj _).IsStrictlyLE _)

/-- The values of the pushforward along `π : X → X/S¹` of Tau Ceti's diagram of absolute partial
virtual complexes are concentrated in the cochain degrees `≤ d + m_B + 1`, the truncation degree of
the absolute equivariant virtual complex. -/
instance isStrictlyLE_absolutePartialVirtualDiagram_pushforward_obj_obj_add_one
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ)
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (((𝒜.absolutePartialVirtualDiagram k hΓ B ⋙
        TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj x).obj
        K).IsStrictlyLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) :=
  CochainComplex.isStrictlyLE_of_le _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) _ (by lia)

/-- **The comparison map of the absolute equivariant virtual complexes**, for a finite set `B` of
indices (Pardon, Definition 8.4.2): the map of K-presheaves on `X/S¹` from the absolute
equivariant virtual cochains `C_(S¹,vir)(−; B)` (`absoluteVirtualComplex`) to the pushforward
along the proper quotient map `π : X → X/S¹` of Tau Ceti's absolute virtual cochains
`C_vir(−; B)` (`TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplex`). As `comparison` for the
relative complexes, it is the map of flag totals (`TopCat.KPresheaf.intervalDiagramTotalMap`)
induced by `absolutePartialComparisonDiagram`, at the truncation degree `d + m_B + 1` of the
equivariant total, followed by the identification `TopCat.KPresheaf.intervalDiagramTotalTruncIso`
with the total at Tau Ceti's degree `d + m_B`, which bounds Tau Ceti's absolute partial complexes,
and by the identification `TopCat.KPresheaf.intervalDiagramTotalPushforwardIso` of the total of
the pushed-forward diagram with the pushforward of the total. -/
def absoluteComparison :
    𝒮.absoluteVirtualComplex B k hΓ ⟶
      (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
        (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj
        (𝒜.absoluteVirtualComplex k hΓ B) :=
  TopCat.KPresheaf.intervalDiagramTotalMap _ (𝒮.absolutePartialComparisonDiagram B k hΓ) ≫
    (TopCat.KPresheaf.intervalDiagramTotalTruncIso _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)
      (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).hom ≫
    (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _ _ _ _).hom

theorem absoluteComparison_def :
    𝒮.absoluteComparison B k hΓ =
      TopCat.KPresheaf.intervalDiagramTotalMap _ (𝒮.absolutePartialComparisonDiagram B k hΓ) ≫
        (TopCat.KPresheaf.intervalDiagramTotalTruncIso _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).hom ≫
        (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _ _ _ _).hom :=
  (rfl)

/-- The component of the comparison map of the absolute complexes at a compact set `K` of `X/S¹`:
the map of extended totals induced by the comparison maps of the absolute partial complexes at
`K`, followed by the identification `TauCeti.IntervalDiagram.totalExtendTruncIso` of the totals
formed at `d + m_B + 1` and at `d + m_B`. -/
theorem absoluteComparison_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.absoluteComparison B k hΓ).app K =
      (TopCat.KPresheaf.intervalDiagramTotalMap _
          (𝒮.absolutePartialComparisonDiagram B k hΓ)).app K ≫
        (TopCat.KPresheaf.intervalDiagramTotalTruncIso _ (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1)
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).hom.app K := by
  rw [absoluteComparison_def, NatTrans.comp_app, NatTrans.comp_app,
    TopCat.KPresheaf.intervalDiagramTotalPushforwardIso_hom_app]
  -- The identity is typed across the two readings of the value at `K`, which agree by definition,
  -- so `rw` cannot remove it.
  exact congrArg (_ ≫ ·) (Category.comp_id _)

/-- **The comparison map of the absolute complexes commutes with the inclusions of the top
partial complexes**: the inclusion of the vertex `[B, B]`
(`TopCat.KPresheaf.intervalDiagramTotalVertexι`) of the absolute equivariant partial complex
`cone (i_*)_BB` into the absolute equivariant virtual complex, followed by the comparison map, is
the comparison map of the absolute partial complexes of `(B, B)` followed by the pushforward along
`π : X → X/S¹` of the inclusion of the vertex `[B, B]` into Tau Ceti's absolute virtual complex. -/
theorem intervalDiagramTotalVertexι_comp_absoluteComparison :
    TopCat.KPresheaf.intervalDiagramTotalVertexι (𝒮.absolutePartialVirtualDiagram B k hΓ)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) ⊤ ≫ 𝒮.absoluteComparison B k hΓ =
      𝒮.absolutePartialComparison B (subset_refl B) k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (TopCat.KPresheaf.intervalDiagramTotalVertexι (𝒜.absolutePartialVirtualDiagram k hΓ B)
            (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⊤) := by
  rw [absoluteComparison_def]
  -- As in `virtualComplexTopι_comp_comparison`, the squares of the vertex inclusion with the three
  -- maps are pasted. The component of `absolutePartialComparisonDiagram` at `[⊤, ⊤]` is, by
  -- definition, the comparison map of the absolute partial complexes of `(B, B)`.
  exact (TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap_assoc
      _ _ _ _).trans
    (congrArg (_ ≫ ·)
      ((TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalTruncIso_hom_assoc
        _ _ _ _ _).trans
      (TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalPushforwardIso_hom
        _ _ _ _ _)))

-- Not generated by `@[reassoc]`: the target of the vertex inclusion is the source of
-- `absoluteComparison` only by definition, so `Category.assoc` does not apply to the generated
-- form, which would stay left-associated.
/-- `intervalDiagramTotalVertexι_comp_absoluteComparison` followed by a further map `h`. -/
theorem intervalDiagramTotalVertexι_comp_absoluteComparison_assoc
    {Z : TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ)
      (TopCat.of (MulAction.orbitRel.Quotient Circle X))}
    (h : (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
      (TopCat.isProperMap_orbitRelQuotientMk Circle X)).obj (𝒜.absoluteVirtualComplex k hΓ B) ⟶
        Z) :
    TopCat.KPresheaf.intervalDiagramTotalVertexι (𝒮.absolutePartialVirtualDiagram B k hΓ)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ) + 1) ⊤ ≫ 𝒮.absoluteComparison B k hΓ ≫ h =
      𝒮.absolutePartialComparison B (subset_refl B) k ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (TopCat.KPresheaf.intervalDiagramTotalVertexι (𝒜.absolutePartialVirtualDiagram k hΓ B)
            (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⊤) ≫ h :=
  ((Category.assoc _ _ _).symm.trans
    (𝒮.intervalDiagramTotalVertexι_comp_absoluteComparison B k hΓ =≫ h)).trans
      (Category.assoc _ _ _)

/-- **The comparison maps commute with the restrictions from the relative to the absolute virtual
complexes**: the restriction `virtualComplexToAbsolute` of the equivariant virtual complexes
followed by the comparison map of the absolute complexes is the comparison map of the relative
complexes followed by the pushforward along `π : X → X/S¹` of Tau Ceti's restriction
`TauCeti.ImplicitAtlasWithBoundary.virtualComplexToAbsolute`. The four maps are built from maps of
flag totals, and the square of interval diagrams under them is
`partialVirtualDiagramToAbsolute_comp_absolutePartialComparisonDiagram`. -/
@[reassoc]
theorem virtualComplexToAbsolute_comp_absoluteComparison :
    𝒮.virtualComplexToAbsolute B k hΓ ≫ 𝒮.absoluteComparison B k hΓ =
      𝒮.comparison B k hΓ ≫
        (TopCat.KPresheaf.pushforward (TopCat.orbitRelQuotientMk Circle X)
          (TopCat.isProperMap_orbitRelQuotientMk Circle X)).map
          (𝒜.virtualComplexToAbsolute k hΓ B) := by
  rw [virtualComplexToAbsolute_def, absoluteComparison_def, comparison_def,
    ImplicitAtlasWithBoundary.virtualComplexToAbsolute_eq_intervalDiagramTotalMap]
  -- The totals are typed as `virtualComplex` and `absoluteVirtualComplex`, which they are only by
  -- definition, so `rw` cannot merge the maps of flag totals; the squares are pasted instead.
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  open TopCat.KPresheaf in
  exact (intervalDiagramTotalMap_comp_assoc ..).symm.trans <|
    (congrArg (intervalDiagramTotalMap _ · ≫ _)
      (𝒮.partialVirtualDiagramToAbsolute_comp_absolutePartialComparisonDiagram B k hΓ)).trans <|
    (intervalDiagramTotalMap_comp_assoc ..).trans <|
    congrArg (_ ≫ ·) <|
    (intervalDiagramTotalMap_comp_intervalDiagramTotalTruncIso_hom_assoc ..).trans <|
    congrArg (_ ≫ ·) <|
    intervalDiagramTotalMap_whiskerRight_comp_intervalDiagramTotalPushforwardIso_hom ..

end Absolute

end CircleEquivariantAtlas

end SymplecticGeometry

end
