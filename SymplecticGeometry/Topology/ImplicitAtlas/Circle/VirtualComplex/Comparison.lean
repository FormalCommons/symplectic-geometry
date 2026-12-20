/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Sheaves.KPresheaf
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.VirtualComplex.Transfer
public import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
public import TauCeti.Topology.Algebra.ProperAction.Basic

/-!
# The partial comparison maps of the equivariant partial virtual complexes

Let `𝒮` be an `S¹`-equivariant structure on an implicit atlas with boundary `𝒜` of virtual
dimension `d` on a space `X`, and let `π : X → X/S¹` be the quotient map, which is proper since
the circle is compact (Tau Ceti's `MulAction.isProperMap_quotientMk_of_compactSpace`). This file
builds, for `I ⊆ J ⊆ B`, the map of K-presheaves on `X/S¹`
`SymplecticGeometry.CircleEquivariantAtlas.partialComparison` from the equivariant partial virtual
complex `𝒮.partialVirtualComplex I hJB k` to the pushforward `π_*` (Mathlib's
`TopCat.KPresheaf.pushforward`) of Tau Ceti's partial virtual complex
`𝒜.partialVirtualComplex k d I hJB`.

* **The circle pairs as pairs.** For a circle-invariant set `K ⊆ X`, the deformation circle pair
  functor of `K`, followed by the functor `CirclePair.forget`, is Tau Ceti's deformation pair
  functor of `K`, by identities: `deformationCirclePairForgetIso`. It commutes with the
  restrictions (`deformationCirclePairRestriction_forgetIso`) and with the comparisons
  (`deformationCirclePairArrow_forgetIso`). On compact sets of `X/S¹` these isomorphisms form the
  isomorphism `deformationCirclePairPresheafForgetIso` of the deformation circle pairs of
  `π⁻¹(K)`, read as pairs, with Tau Ceti's deformation pairs of `π⁻¹(K)`.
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
  So its naturality in `K` comes from that of the transfer and from the restriction lemma above.
  Its component at `K` is `partialComparison_app`.
* **Compatibility with the comparisons.** The partial comparison maps form commutative squares
  with the comparisons `partialVirtualComplexMap` of the equivariant partial virtual complexes and
  the pushforwards of Tau Ceti's comparisons `TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`
  (`partialVirtualComplexMap_comp_partialComparison`), by the naturality of
  `partialVirtualChainsComparison` and `deformationCirclePairArrow_forgetIso`; and so also with the
  interval arrows on both sides, which carry the same weight `|Γ_(J ∖ J')|⁻¹`
  (`partialVirtualComplexArrow_comp_partialComparison`).

In cochain degree `d + m_B - n` it sends the invariant equivariant chains `C^{S¹}_{n-1}` to the
invariant chains `C_n`, which Tau Ceti's partial complex has in that degree, as Pardon's comparison
of the equivariant and the ordinary virtual cochains does.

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

@[simp]
theorem deformationCirclePairForgetIso_hom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    (𝒮.deformationCirclePairForgetIso hK I hJB).hom.app Y = 𝟙 _ :=
  (rfl)

@[simp]
theorem deformationCirclePairForgetIso_inv_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (Y : SingleObj ((α : B) → Γ α)) :
    (𝒮.deformationCirclePairForgetIso hK I hJB).inv.app Y = 𝟙 _ :=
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

/-- **The deformation circle pairs of `π⁻¹(K)` are Tau Ceti's deformation pairs of `π⁻¹(K)`**, as
K-presheaves on `X/S¹`: the K-presheaf of deformation circle pairs, read as pairs through
`CirclePair.forget`, is isomorphic to Tau Ceti's K-presheaf of deformation pairs on `X`
pushed forward along the proper quotient map `π : X → X/S¹`
(`TopCat.KPresheaf.pushforward`), whose value at `K` is the deformation pair of `π⁻¹(K)`. Its
components are `deformationCirclePairForgetIso`. -/
def deformationCirclePairPresheafForgetIso :
    𝒮.deformationCirclePairPresheaf I hJB ⋙
        (Functor.whiskeringRight _ _ _).obj CirclePair.forget.{u} ≅
      (TopCat.KPresheaf.pushforward (TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩)
        (MulAction.isProperMap_quotientMk_of_compactSpace (G := Circle) (X := X))).obj
        (𝒜.deformationPairPresheaf I hJB) :=
  NatIso.ofComponents
    (fun K ↦ by
      exact 𝒮.deformationCirclePairForgetIso (K := Quotient.mk _ ⁻¹' (K.unop : Set _))
        (MulAction.smul_preimage_orbitRel_mk _) I hJB)
    fun {K L} h ↦ by
      rw [Functor.comp_map, Functor.whiskeringRight_obj_map, deformationCirclePairPresheaf_map,
        TopCat.KPresheaf.pushforward_obj_map, Core.deformationPairPresheaf_map]
      exact 𝒮.deformationCirclePairRestriction_forgetIso (MulAction.smul_preimage_orbitRel_mk _)
        (MulAction.smul_preimage_orbitRel_mk _) I hJB
        (Set.preimage_mono (SetLike.coe_subset_coe.2 (leOfHom h.unop)))

@[simp]
theorem deformationCirclePairPresheafForgetIso_hom_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.deformationCirclePairPresheafForgetIso I hJB).hom.app K =
      (𝒮.deformationCirclePairForgetIso (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _))
        I hJB).hom :=
  (rfl)

@[simp]
theorem deformationCirclePairPresheafForgetIso_inv_app
    (K : (Compacts (TopCat.of (MulAction.orbitRel.Quotient Circle X)))ᵒᵖ) :
    (𝒮.deformationCirclePairPresheafForgetIso I hJB).inv.app K =
      (𝒮.deformationCirclePairForgetIso (MulAction.smul_preimage_orbitRel_mk (K.unop : Set _))
        I hJB).inv :=
  (rfl)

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
      (TopCat.KPresheaf.pushforward (TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩)
        (MulAction.isProperMap_quotientMk_of_compactSpace (G := Circle) (X := X))).obj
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
        (TopCat.KPresheaf.pushforward (TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩)
          (MulAction.isProperMap_quotientMk_of_compactSpace (G := Circle) (X := X))).map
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
        (TopCat.KPresheaf.pushforward (TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩)
          (MulAction.isProperMap_quotientMk_of_compactSpace (G := Circle) (X := X))).map
          (𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB) := by
  rw [partialVirtualComplexArrow_def, Core.partialVirtualComplexArrow_def, Linear.smul_comp,
    partialVirtualComplexMap_comp_partialComparison]
  ext K : 2
  simp only [NatTrans.app_smul, NatTrans.comp_app, TopCat.KPresheaf.pushforward_map_app,
    Linear.comp_smul]

end CircleEquivariantAtlas

end SymplecticGeometry

end
