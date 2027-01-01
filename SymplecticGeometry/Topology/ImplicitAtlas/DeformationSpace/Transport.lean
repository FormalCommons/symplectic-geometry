/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.DeformationSpace.Shrinking
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Transport

/-!
# The map of deformation spaces of an isomorphism from a transport

Let `𝒜` be an implicit atlas on `X`, `e : X ≃ₜ X'` a homeomorphism and `𝒜'` an implicit atlas on
`X'` with the same isotropy groups and obstruction spaces. An isomorphism
`Φ : (𝒜.transport e).Iso 𝒜'` whose isomorphisms of isotropy groups and of obstruction spaces are
identities is a shrinking (`TauCeti.ImplicitAtlas.Core.Shrinking.ofIso`), and the deformation
spaces of the transport are those of `𝒜`
(`TauCeti.ImplicitAtlas.Core.deformationSpaceTransportHomeomorph`). Their composite is a
continuous map `D^𝒜_(I,J,B) → D^{𝒜'}_(I,J,B)`, `(e, t, x) ↦ (e, t, Φ_J x)`, the
**map of deformation spaces** `TauCeti.ImplicitAtlas.Core.Iso.transportDeformationMap`.

* **It keeps the coordinates `(e, t)`**
  (`TauCeti.ImplicitAtlas.Core.Iso.val_transportDeformationMap_apply`).
* **It is equivariant** for the actions of `Γ_B`
  (`TauCeti.ImplicitAtlas.Core.Iso.transportDeformationMap_deformationAction`).
* **It commutes with the comparison maps** (`TauCeti.ImplicitAtlas.Core.deformationMap`)
  (`TauCeti.ImplicitAtlas.Core.Iso.transportDeformationMap_deformationMap`).

Each follows from the same property of its two factors.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1 (deformation
  spaces) [Pardon2016].
-/

public section

universe u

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
