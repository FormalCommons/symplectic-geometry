/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Shrinking
public import SymplecticGeometry.Topology.ImplicitAtlas.Transport

/-!
# The deformation spaces of a transport

Let `𝒜` be an implicit atlas on `X` and `e : X ≃ₜ X'` a homeomorphism. The transport
`𝒜.transport e` (`TauCeti.ImplicitAtlas.Core.transport`) keeps the Kuranishi maps, regular loci and
footprint maps of `𝒜`; only the identification of `X_∅` with the base is composed with `e`.

* **The deformation spaces and supports.** The deformation spaces `D_(I,J,B)` of the transport are
  equal to those of `𝒜` (`TauCeti.ImplicitAtlas.Core.deformationSpace_transport`). Along the
  resulting homeomorphism (`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph`) the
  actions of `Γ_B` and the comparison maps agree
  (`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph_deformationAction`,
  `TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph_deformationMap`), and the
  support `Z_K` of a set `K ⊆ X'` for the transport is the preimage of the support of `e⁻¹(K)` for
  `𝒜` (`TauCeti.ImplicitAtlas.Core.deformationSupport_transport`).
* **The map of deformation spaces of an isomorphism from a transport.** Let `𝒜'` be an implicit
  atlas on `X'` with the same isotropy groups and obstruction spaces. An isomorphism
  `Φ : (𝒜.transport e).Iso 𝒜'` whose isomorphisms of isotropy groups and of obstruction spaces are
  identities is a shrinking (`TauCeti.ImplicitAtlas.Core.Shrinking.ofIso`). Composing the
  homeomorphism above with its embedding of deformation spaces gives a continuous map
  `D^𝒜_(I,J,B) → D^{𝒜'}_(I,J,B)`, `(e, t, x) ↦ (e, t, Φ_J x)`, the
  **map of deformation spaces** `TauCeti.ImplicitAtlas.Core.Iso.transportDeformationMap`. It keeps
  the coordinates `(e, t)` (`TauCeti.ImplicitAtlas.Core.Iso.val_transportDeformationMap_apply`), is
  equivariant for `Γ_B` (`TauCeti.ImplicitAtlas.Core.Iso.transportDeformationMap_deformationAction`)
  and commutes with the comparison maps `TauCeti.ImplicitAtlas.Core.deformationMap`
  (`TauCeti.ImplicitAtlas.Core.Iso.transportDeformationMap_deformationMap`), each because both of
  its factors do.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1 (deformation
  spaces) [Pardon2016].
-/

public section

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']
  (𝒜 : ImplicitAtlas.Core Γ E ρ T act X) (e : X ≃ₜ X')

/-! ### The deformation spaces and supports of a transport -/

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

end TauCeti.ImplicitAtlas.Core

/-! ### The map of deformation spaces of an isomorphism from a transport -/

namespace TauCeti.ImplicitAtlas.Core.Iso

variable {A : Type u} [DecidableEq A] {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']
  {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {e : X ≃ₜ X'}
  {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X'} (Φ : (𝒜.transport e).Iso 𝒜')
  (hg : ∀ α, Φ.groupEquiv α = MulEquiv.refl _)
  (hE : ∀ α, Φ.obstructionEquiv α = LinearEquiv.refl ℝ _)

/-- **The map of deformation spaces of an isomorphism from a transport.** For an isomorphism
`Φ : (𝒜.transport e).Iso 𝒜'` whose isomorphisms of isotropy groups and of obstruction spaces are
identities, the continuous map `D^𝒜_(I,J,B) → D^{𝒜'}_(I,J,B)`: the identification of the
deformation spaces of `𝒜` with those of the transport
(`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph`) followed by the embedding of
deformation spaces of the shrinking `TauCeti.ImplicitAtlas.Core.Shrinking.ofIso Φ`. -/
def transportDeformationMap (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    C(𝒜.deformationSpace I hJB, 𝒜'.deformationSpace I hJB) :=
  ((Shrinking.ofIso Φ hg hE).deformationEmbedding I hJB).comp
    (𝒜.deformationSpaceTransportHomeomorph e I hJB).symm.toContinuousMap

theorem transportDeformationMap_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Φ.transportDeformationMap hg hE I hJB =
      ((Shrinking.ofIso Φ hg hE).deformationEmbedding I hJB).comp
        (𝒜.deformationSpaceTransportHomeomorph e I hJB).symm.toContinuousMap :=
  (rfl)

/-- The map of deformation spaces of an isomorphism from a transport is `(e, t, x) ↦ (e, t, Φ_J x)`:
it keeps the coordinates `(e, t)` and applies `Φ_J : X_J ≃ₜ X'_J` to the thickening coordinate. -/
@[simp]
theorem val_transportDeformationMap_apply {I J B : Finset A} {hJB : J ⊆ B}
    (p : 𝒜.deformationSpace I hJB) :
    (Φ.transportDeformationMap hg hE I hJB p).val =
      (p.val.1, p.val.2.1, Φ.thickeningHomeomorph J p.val.2.2) := by
  rw [transportDeformationMap_def, ContinuousMap.comp_apply,
    Shrinking.val_deformationEmbedding_apply, Shrinking.ofIso_thickeningMap,
    Homeomorph.coe_toContinuousMap, coe_deformationSpaceTransportHomeomorph_symm_apply]

/-- The map of deformation spaces of an isomorphism from a transport is equivariant for `Γ_B`, as
both of its factors are. -/
theorem transportDeformationMap_deformationAction {I J B : Finset A} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (p : 𝒜.deformationSpace I hJB) :
    Φ.transportDeformationMap hg hE I hJB (𝒜.deformationAction I hJB g p) =
      𝒜'.deformationAction I hJB g (Φ.transportDeformationMap hg hE I hJB p) := by
  rw [transportDeformationMap_def, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
    ← Shrinking.deformationEmbedding_deformationAction, Homeomorph.coe_toContinuousMap]
  congr 1
  rw [Homeomorph.symm_apply_eq, deformationSpaceTransportHomeomorph_deformationAction,
    Homeomorph.apply_symm_apply]

/-- The map of deformation spaces of an isomorphism from a transport commutes with the comparison
maps `D_(I,J,B) × E_(B' \ B) → D_(I',J',B')` (`TauCeti.ImplicitAtlas.Core.deformationMap`), as both
of its factors do. -/
theorem transportDeformationMap_deformationMap {I I' J J' B B' : Finset A} (hII' : I ⊆ I')
    (hIJ' : I ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (hBB' : B ⊆ B')
    (p : 𝒜.deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    Φ.transportDeformationMap hg hE I' (hJ'J.trans (hJB.trans hBB'))
        (𝒜.deformationMap hII' hIJ' hJ'J hJB hBB' p e') =
      𝒜'.deformationMap hII' hIJ' hJ'J hJB hBB' (Φ.transportDeformationMap hg hE I hJB p) e' := by
  rw [transportDeformationMap_def, ContinuousMap.comp_apply, transportDeformationMap_def,
    ContinuousMap.comp_apply, ← Shrinking.deformationEmbedding_deformationMap,
    Homeomorph.coe_toContinuousMap, Homeomorph.coe_toContinuousMap]
  congr 1
  rw [Homeomorph.symm_apply_eq, deformationSpaceTransportHomeomorph_deformationMap,
    Homeomorph.apply_symm_apply]

end TauCeti.ImplicitAtlas.Core.Iso

end
