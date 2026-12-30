/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Transport
public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Basic
public import TauCeti.Topology.Sheaves.KSheaf.Pullback

/-!
# The partial virtual complexes of a transported atlas

Let `𝒜` be an implicit atlas on `X` and `e : X ≃ₜ X'` a homeomorphism. The transport
`𝒜.transport e` (`TauCeti.ImplicitAtlas.Core.transport`) has the thickenings, Kuranishi maps,
regular loci and footprint maps of `𝒜`, and only its identification of `X_∅` with the base is
followed by `e`. So its deformation spaces `D_(I,J,B)`, their actions of `Γ_B` and their comparison
maps are those of `𝒜`, and the support `Z_K` of a set `K ⊆ X'` for the transport is the support of
`e⁻¹(K) = e.symm '' K` for `𝒜`. This file passes this to the deformation pairs and to the partial
virtual complexes (`TauCeti.ImplicitAtlas.Core.partialVirtualComplex`).

* **The deformation spaces and supports.** The deformation spaces of the transport are equal to
  those of `𝒜` (`TauCeti.ImplicitAtlas.Core.deformationSpace_transport`); along this equality
  (`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph`) the actions and comparison
  maps agree, and the support of `K` for the transport is that of `e⁻¹(K)` for `𝒜`
  (`TauCeti.ImplicitAtlas.Core.deformationSupport_transport`).
* **The deformation pairs.** For a subset `K ⊆ X'`, this gives an isomorphism of pairs with the
  action of `Γ_B` from the deformation pair of `K` for the transport to that of `e.symm '' K` for
  `𝒜` (`TauCeti.ImplicitAtlas.Core.deformationPairTransportIso`). It commutes with the
  restrictions along inclusions of supports
  (`TauCeti.ImplicitAtlas.Core.deformationPairRestriction_comp_deformationPairTransportIso_hom`)
  and with the comparisons behind the interval arrows
  (`TauCeti.ImplicitAtlas.Core.deformationPairTransportIso_hom_comp_deformationPairArrow`).
* **The partial virtual complexes.** Taking invariant relative chains gives, for every `d`, an
  isomorphism of K-presheaves on `X'` from the partial virtual complex `R_IJ` of the transport to
  the pullback along `e.symm : X' → X` (`TopCat.KPresheaf.pullback`) of that of `𝒜`
  (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexTransportIso`). It commutes with the
  comparisons of partial virtual complexes and with the weighted interval arrows
  (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexTransportIso_hom_comp_pullback_map_
  partialVirtualComplexMap`, `TauCeti.ImplicitAtlas.Core.partialVirtualComplexTransportIso_hom_comp_
  pullback_map_partialVirtualComplexArrow`), with the same weights `|Γ_(J ∖ J')|⁻¹`, since the
  groups of the transport are those of `𝒜`.

The definitions and proofs adapt those of Tau Ceti's inclusion of the partial virtual complexes of
a restricted atlas, in the namespace `TauCeti.ImplicitAtlas.Core` of
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Restrict`: `deformationPairInclusion`,
`deformationPairRestriction_comp_deformationPairInclusion`,
`deformationPairInclusion_comp_deformationPairArrow`, `partialVirtualComplexInclusion` and its
commutation lemmas
`partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexMap` and
`partialVirtualComplexInclusion_comp_pullback_map_partialVirtualComplexArrow`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5
  and 4.2.6 (the partial virtual complexes and their interval arrows).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']
  (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (e : X ≃ₜ X')

/-! ### The deformation spaces and their supports -/

/-- **The deformation spaces of a transport** `D_(I,J,B)` are those of `𝒜`: they are defined by the
Kuranishi maps, regular loci and footprint maps, which the transport keeps. -/
theorem deformationSpace_transport (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.transport e).deformationSpace I hJB = 𝒜.deformationSpace I hJB := by
  ext p
  rw [mem_deformationSpace, mem_deformationSpace]
  rfl

/-- The identification of the deformation spaces `D_(I,J,B)` of the transport `𝒜.transport e` with
those of `𝒜`, along their equality `TauCeti.ImplicitAtlas.Core.deformationSpace_transport`. -/
def deformationSpaceTransportHomeomorph (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.transport e).deformationSpace I hJB ≃ₜ 𝒜.deformationSpace I hJB :=
  Homeomorph.setCongr (𝒜.deformationSpace_transport e I hJB)

variable {𝒜 e}

/-- The identification of the deformation spaces of a transport with those of `𝒜` is the identity
on points of `E_B × ℝ^B × X_J`. -/
@[simp]
theorem coe_deformationSpaceTransportHomeomorph_apply {I J B : Finset A} {hJB : J ⊆ B}
    (p : (𝒜.transport e).deformationSpace I hJB) :
    (𝒜.deformationSpaceTransportHomeomorph e I hJB p : ((α : B) → E α) × (B → ℝ) × T J) = p :=
  (rfl)

/-- The inverse of the identification of the deformation spaces of a transport with those of `𝒜`
is the identity on points of `E_B × ℝ^B × X_J`. -/
@[simp]
theorem coe_deformationSpaceTransportHomeomorph_symm_apply {I J B : Finset A} {hJB : J ⊆ B}
    (p : 𝒜.deformationSpace I hJB) :
    ((𝒜.deformationSpaceTransportHomeomorph e I hJB).symm p :
      ((α : B) → E α) × (B → ℝ) × T J) = p :=
  (rfl)

/-- The identification of the deformation spaces of a transport with those of `𝒜` is equivariant
for `Γ_B`: the actions are defined by the same representations and actions on the thickenings. -/
theorem deformationSpaceTransportHomeomorph_deformationAction {I J B : Finset A} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (p : (𝒜.transport e).deformationSpace I hJB) :
    𝒜.deformationSpaceTransportHomeomorph e I hJB ((𝒜.transport e).deformationAction I hJB g p) =
      𝒜.deformationAction I hJB g (𝒜.deformationSpaceTransportHomeomorph e I hJB p) :=
  Subtype.ext <| by
    rw [coe_deformationSpaceTransportHomeomorph_apply, val_deformationAction_apply,
      val_deformationAction_apply, coe_deformationSpaceTransportHomeomorph_apply]

/-- The identification of the deformation spaces of a transport with those of `𝒜` commutes with
the comparison maps `D_(I,J,B) × E_(B' \ B) → D_(I',J',B')`
(`TauCeti.ImplicitAtlas.Core.deformationMap`): those of the transport are those of `𝒜`, since the
footprint maps are. -/
theorem deformationSpaceTransportHomeomorph_deformationMap {I I' J J' B B' : Finset A}
    {hII' : I ⊆ I'} {hIJ' : I ⊆ J'} {hJ'J : J' ⊆ J} {hJB : J ⊆ B} {hBB' : B ⊆ B'}
    (p : (𝒜.transport e).deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    𝒜.deformationSpaceTransportHomeomorph e I' (hJ'J.trans (hJB.trans hBB'))
        ((𝒜.transport e).deformationMap hII' hIJ' hJ'J hJB hBB' p e') =
      𝒜.deformationMap hII' hIJ' hJ'J hJB hBB' (𝒜.deformationSpaceTransportHomeomorph e I hJB p)
        e' := by
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_)) <;>
    rw [coe_deformationSpaceTransportHomeomorph_apply]
  · by_cases hα : α.val ∈ B
    · rw [val_deformationMap_fst_of_mem _ _ _ hα, val_deformationMap_fst_of_mem _ _ _ hα,
        coe_deformationSpaceTransportHomeomorph_apply]
    · rw [val_deformationMap_fst_of_notMem _ _ _ hα, val_deformationMap_fst_of_notMem _ _ _ hα]
  · by_cases hα : α.val ∈ B
    · rw [val_deformationMap_snd_fst_of_mem _ _ _ hα, val_deformationMap_snd_fst_of_mem _ _ _ hα,
        coe_deformationSpaceTransportHomeomorph_apply]
    · rw [val_deformationMap_snd_fst_of_notMem _ _ _ hα,
        val_deformationMap_snd_fst_of_notMem _ _ _ hα]
  · rw [val_deformationMap_snd_snd, val_deformationMap_snd_snd, footprintMap_transport]
    rfl

variable (𝒜 e)

/-- **The supports of a transport.** Under the identification of the deformation spaces of the
transport `𝒜.transport e` with those of `𝒜`, the support `Z_K ⊆ D_(I,J,B)` of a set `K ⊆ X'` for
the transport is the support of `e⁻¹(K)` for `𝒜`, since the base identification of the transport
is that of `𝒜` followed by `e`. -/
theorem deformationSupport_transport (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X') :
    (𝒜.transport e).deformationSupport I hJB K =
      𝒜.deformationSpaceTransportHomeomorph e I hJB ⁻¹' 𝒜.deformationSupport I hJB (e ⁻¹' K) := by
  ext p
  rw [Set.mem_preimage, mem_deformationSupport, mem_deformationSupport]
  rfl

/-- A point of a deformation space of the transport lies outside the support of `K ⊆ X'` exactly
when its image in the deformation space of `𝒜` lies outside the support of `e.symm '' K`, the
form in which `K` enters the pullback of K-presheaves along `e.symm`. -/
theorem mem_compl_deformationSupport_transport_iff (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Set X') (p : (𝒜.transport e).deformationSpace I hJB) :
    p ∈ ((𝒜.transport e).deformationSupport I hJB K)ᶜ ↔
      𝒜.deformationSpaceTransportHomeomorph e I hJB p ∈
        (𝒜.deformationSupport I hJB (e.symm '' K))ᶜ := by
  rw [Homeomorph.image_symm, deformationSupport_transport]
  rfl

/-! ### The deformation pairs -/

/-- **The isomorphism of deformation pairs of a transport**
`(D_(I,J,B), D_(I,J,B) ∖ Z_K) ≅ (D_(I,J,B), D_(I,J,B) ∖ Z_(e.symm '' K))`, for a subset `K ⊆ X'`,
from the deformation pair of `K` for `𝒜.transport e` to that of `e.symm '' K` for `𝒜`, induced by
the identification of the deformation spaces
(`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph`). It is equivariant for `Γ_B`
(`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph_deformationAction`), and it
matches the supports (`TauCeti.ImplicitAtlas.Core.mem_compl_deformationSupport_transport_iff`). -/
def deformationPairTransportIso (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X') :
    (𝒜.transport e).deformationPairFunctor I hJB K ≅
      𝒜.deformationPairFunctor I hJB (e.symm '' K) :=
  NatIso.ofComponents
    (fun _ ↦ TopPair.ofSubsetIso (𝒜.deformationSpaceTransportHomeomorph e I hJB)
      (𝒜.mem_compl_deformationSupport_transport_iff e I hJB K))
    fun {x y} g ↦ by
      obtain rfl : x = SingleObj.star _ := rfl
      obtain rfl : y = SingleObj.star _ := rfl
      rw [TopPair.ofSubsetIso_hom, deformationPairFunctor_map, deformationPairFunctor_map]
      exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun p ↦
        deformationSpaceTransportHomeomorph_deformationAction g p)

/-- The components of the isomorphism of deformation pairs of a transport are the maps of pairs
induced by the identification of the deformation spaces. -/
theorem deformationPairTransportIso_hom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Set X') (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.deformationPairTransportIso e I hJB K).hom.app Y =
      TopPair.ofSubsetMap
        (TopCat.ofHom (𝒜.deformationSpaceTransportHomeomorph e I hJB).toContinuousMap)
        fun p ↦ (𝒜.mem_compl_deformationSupport_transport_iff e I hJB K p).1 :=
  TopPair.ofSubsetIso_hom _ _

/-- The components of the inverse of the isomorphism of deformation pairs of a transport are the
maps of pairs induced by the inverse of the identification of the deformation spaces. -/
theorem deformationPairTransportIso_inv_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Set X') (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.deformationPairTransportIso e I hJB K).inv.app Y =
      TopPair.ofSubsetMap
        (TopCat.ofHom (𝒜.deformationSpaceTransportHomeomorph e I hJB).symm.toContinuousMap)
        fun p hp ↦ (𝒜.mem_compl_deformationSupport_transport_iff e I hJB K _).2
          (by simpa using hp) :=
  TopPair.ofSubsetIso_inv _ _

/-- The isomorphism of deformation pairs of a transport is the identification of the deformation
spaces. -/
@[simp]
theorem deformationPairTransportIso_hom_app_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : Set X') (Y : SingleObj ((α : B) → Γ α))
    (p : (𝒜.transport e).deformationSpace I hJB) :
    Eq (α := 𝒜.deformationSpace I hJB)
      (TopPair.Hom.fst ((𝒜.deformationPairTransportIso e I hJB K).hom.app Y) p)
      (𝒜.deformationSpaceTransportHomeomorph e I hJB p) := by
  rw [deformationPairTransportIso_hom_app]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of ((𝒜.transport e).deformationSpace I hJB))
    _ _ p

/-- The inverse of the isomorphism of deformation pairs of a transport is the inverse of the
identification of the deformation spaces. -/
@[simp]
theorem deformationPairTransportIso_inv_app_fst_apply (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (K : Set X') (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.deformationSpace I hJB) :
    Eq (α := (𝒜.transport e).deformationSpace I hJB)
      (TopPair.Hom.fst ((𝒜.deformationPairTransportIso e I hJB K).inv.app Y) p)
      ((𝒜.deformationSpaceTransportHomeomorph e I hJB).symm p) := by
  rw [deformationPairTransportIso_inv_app]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜.deformationSpace I hJB)) _ _ p

variable {𝒜 e}

/-- **The isomorphism of deformation pairs of a transport commutes with the restrictions** of the
deformation pairs along an inclusion of supports `K ⊆ L` in `X'`, and `e.symm '' K ⊆ e.symm '' L`
in `X`: both composites are induced by the identification of the deformation spaces. -/
@[reassoc]
theorem deformationPairRestriction_comp_deformationPairTransportIso_hom (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) {K L : Set X'} (h : K ⊆ L) :
    (𝒜.transport e).deformationPairRestriction I hJB h ≫
        (𝒜.deformationPairTransportIso e I hJB K).hom =
      (𝒜.deformationPairTransportIso e I hJB L).hom ≫
        𝒜.deformationPairRestriction I hJB (Set.image_mono h) := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, deformationPairRestriction_app,
    deformationPairRestriction_app, deformationPairTransportIso_hom_app,
    deformationPairTransportIso_hom_app]
  -- Both composites have ambient map `deformationSpaceTransportHomeomorph`, since the
  -- restrictions are identities.
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- **The isomorphism of deformation pairs of a transport commutes with the comparisons** of
deformation pairs `D_(I,J,B) → D_(I',J',B)` (`TauCeti.ImplicitAtlas.Core.deformationPairArrow`),
for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`
(`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph_deformationMap`). -/
@[reassoc]
theorem deformationPairTransportIso_hom_comp_deformationPairArrow {I I' J J' B : Finset A}
    (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : Set X') :
    (𝒜.deformationPairTransportIso e I hJB K).hom ≫
        𝒜.deformationPairArrow hII' hI'J' hJ'J hJB (e.symm '' K) =
      (𝒜.transport e).deformationPairArrow hII' hI'J' hJ'J hJB K ≫
        (𝒜.deformationPairTransportIso e I' (hJ'J.trans hJB) K).hom := by
  refine NatTrans.ext (funext fun _ ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, deformationPairArrow_app, deformationPairArrow_app,
    deformationPairTransportIso_hom_app, deformationPairTransportIso_hom_app]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun p ↦
    (deformationSpaceTransportHomeomorph_deformationMap p 0).symm)

/-! ### The partial virtual complexes -/

section Complexes

variable (𝒜 e) (k : Type u) [CommRing k] (d : ℤ)

/-- **The isomorphism of partial virtual complexes of a transport** `R^{𝒜.transport e}_IJ ≅
e.symm^* R^𝒜_IJ`, an isomorphism of K-presheaves on `X'` from the partial virtual complex of the
transport to the pullback along `e.symm : X' → X` (`TopCat.KPresheaf.pullback`) of that of `𝒜`:
on a compact set `K ⊆ X'`, the isomorphism of invariant relative chains
`C_(d + m_B - q)(D, D ∖ Z_K; o_(E_B)^∨)^(Γ_B) ≅ C_(d + m_B - q)(D, D ∖ Z_(e.symm '' K);
o_(E_B)^∨)^(Γ_B)` induced by the isomorphism of deformation pairs. Both complexes are formed with
the same virtual dimension `d`. -/
def partialVirtualComplexTransportIso (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (𝒜.transport e).partialVirtualComplex k d I hJB ≅
      (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).obj
        (𝒜.partialVirtualComplex k d I hJB) :=
  NatIso.ofComponents
    (fun K ↦ (invariantChainsFunctor ρ k B _).mapIso (𝒜.deformationPairTransportIso e I hJB K.unop))
    fun {K L} h ↦ by
      let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
      refine (F.map_comp _ _).symm.trans (Eq.trans (F.congr_map ?_) (F.map_comp _ _))
      rw [deformationPairPresheaf_map, deformationPairPresheaf_map]
      exact deformationPairRestriction_comp_deformationPairTransportIso_hom I hJB _

variable {𝒜 e k d}

/-- The component at `K` of the isomorphism of partial virtual complexes of a transport is the map
of invariant relative chains induced by the isomorphism of the deformation pairs of `K`. -/
theorem partialVirtualComplexTransportIso_hom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X'))ᵒᵖ) :
    (𝒜.partialVirtualComplexTransportIso e k d I hJB).hom.app K =
      (invariantChainsFunctor ρ k B _).map (𝒜.deformationPairTransportIso e I hJB K.unop).hom :=
  (rfl)

/-- The component at `K` of the inverse of the isomorphism of partial virtual complexes of a
transport is the map of invariant relative chains induced by the inverse of the isomorphism of the
deformation pairs of `K`. -/
theorem partialVirtualComplexTransportIso_inv_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X'))ᵒᵖ) :
    (𝒜.partialVirtualComplexTransportIso e k d I hJB).inv.app K =
      (invariantChainsFunctor ρ k B _).map (𝒜.deformationPairTransportIso e I hJB K.unop).inv :=
  (rfl)

/-- **The isomorphism of partial virtual complexes of a transport commutes with their
comparisons** `R_IJ ⟶ R_I'J'` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`), for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B`. -/
@[reassoc]
theorem partialVirtualComplexTransportIso_hom_comp_pullback_map_partialVirtualComplexMap
    {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    (𝒜.partialVirtualComplexTransportIso e k d I hJB).hom ≫
        (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).map
          (𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB) =
      (𝒜.transport e).partialVirtualComplexMap k d hII' hI'J' hJ'J hJB ≫
        (𝒜.partialVirtualComplexTransportIso e k d I' (hJ'J.trans hJB)).hom := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, NatTrans.comp_app, TopCat.KPresheaf.pullback_map_app,
    partialVirtualComplexMap_app, partialVirtualComplexMap_app,
    partialVirtualComplexTransportIso_hom_app, partialVirtualComplexTransportIso_hom_app]
  let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
  refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
  exact F.congr_map
    (deformationPairTransportIso_hom_comp_deformationPairArrow hII' hI'J' hJ'J hJB _)

/-- **The isomorphism of partial virtual complexes of a transport commutes with the interval
arrows** (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`): it commutes with the
comparisons, and the weights `|Γ_(J ∖ J')|⁻¹` are the same, since the groups of the transport are
those of `𝒜`. -/
@[reassoc]
theorem partialVirtualComplexTransportIso_hom_comp_pullback_map_partialVirtualComplexArrow
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    (𝒜.partialVirtualComplexTransportIso e k d I hJB).hom ≫
        (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).map
          (𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB) =
      (𝒜.transport e).partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB ≫
        (𝒜.partialVirtualComplexTransportIso e k d I' (hJ'J.trans hJB)).hom := by
  rw [partialVirtualComplexArrow_def, partialVirtualComplexArrow_def,
    TopCat.KPresheaf.pullback_map_smul, Linear.comp_smul, Linear.smul_comp,
    partialVirtualComplexTransportIso_hom_comp_pullback_map_partialVirtualComplexMap]

end Complexes

end TauCeti.ImplicitAtlas.Core

end
