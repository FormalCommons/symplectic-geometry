/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Shrinking
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Transport

/-!
# The partial virtual complexes along an isomorphism from a transport

Let `𝒜` be an implicit atlas on `X`, `e : X ≃ₜ X'` a homeomorphism, and
`Φ : (𝒜.transport e).Iso 𝒜'` an isomorphism of implicit atlases on `X'` whose isomorphisms of
isotropy groups and of obstruction spaces are identities. Then `Φ` is a shrinking
(`TauCeti.ImplicitAtlas.Core.Shrinking.ofIso`), and composing the inverse of the isomorphisms of a
transport with the maps of this shrinking gives maps from the pullback along `e.symm` of the
objects of `𝒜` to those of `𝒜'`:

* **The deformation pairs.** For a compact set `K ⊆ X'`, a map from the deformation pair of
  `e.symm '' K` for `𝒜` to that of `K` for `𝒜'`
  (`TauCeti.ImplicitAtlas.Core.Iso.transportDeformationPairHom`): the inverse of
  `TauCeti.ImplicitAtlas.Core.deformationPairTransportIso` followed by the map of deformation
  pairs of the shrinking. On points it is the map of deformation spaces
  `TauCeti.ImplicitAtlas.Core.Iso.transportDeformationMap`
  (`TauCeti.ImplicitAtlas.Core.Iso.transportDeformationPairHom_app_fst_apply`).
* **The partial virtual complexes.** A map of K-presheaves on `X'`, `e.symm^* R^𝒜_IJ ⟶ R^{𝒜'}_IJ`
  (`TauCeti.ImplicitAtlas.Core.Iso.transportPartialVirtualComplexHom`): the inverse of
  `TauCeti.ImplicitAtlas.Core.partialVirtualComplexTransportIso` followed by
  `TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom`. Its component at `K` is the map
  of invariant relative chains of the map of deformation pairs above
  (`TauCeti.ImplicitAtlas.Core.Iso.transportPartialVirtualComplexHom_app`).

The forms of these maps for the diagrams of partial virtual complexes and for the virtual cochain
complexes are in `SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.TransportShrinking`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.2.5
  and 4.2.6 (the partial virtual complexes).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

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

/-! ### The deformation pairs -/

/-- **The map of deformation pairs of an isomorphism from a transport**
`(D^𝒜_(I,J,B), D^𝒜_(I,J,B) ∖ Z_(e.symm '' K)) ⟶ (D^{𝒜'}_(I,J,B), D^{𝒜'}_(I,J,B) ∖ Z_K)`, for a
compact set `K ⊆ X'`: the inverse of the isomorphism of deformation pairs of the transport
(`TauCeti.ImplicitAtlas.Core.deformationPairTransportIso`), followed by the map of deformation
pairs of the shrinking `TauCeti.ImplicitAtlas.Core.Shrinking.ofIso Φ`. -/
def transportDeformationPairHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X')) :
    𝒜.deformationPairFunctor I hJB (e.symm '' K) ⟶ 𝒜'.deformationPairFunctor I hJB K :=
  (𝒜.deformationPairTransportIso e I hJB K).inv ≫
    ((Shrinking.ofIso Φ hg hE).deformationPairHom I hJB).app (Opposite.op K)

theorem transportDeformationPairHom_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X')) :
    Φ.transportDeformationPairHom hg hE I hJB K =
      (𝒜.deformationPairTransportIso e I hJB K).inv ≫
        ((Shrinking.ofIso Φ hg hE).deformationPairHom I hJB).app (Opposite.op K) :=
  (rfl)

/-- The map of deformation pairs of an isomorphism from a transport is, on points, the map of
deformation spaces `TauCeti.ImplicitAtlas.Core.Iso.transportDeformationMap`. -/
@[simp]
theorem transportDeformationPairHom_app_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X')) (y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationSpace I hJB) :
    Eq (α := 𝒜'.deformationSpace I hJB)
      (TopPair.Hom.fst ((Φ.transportDeformationPairHom hg hE I hJB K).app y) p)
      (Φ.transportDeformationMap hg hE I hJB p) := by
  rw [transportDeformationPairHom_def, transportDeformationMap_def, ContinuousMap.comp_apply,
    Homeomorph.coe_toContinuousMap]
  -- the deformation pairs of the transport are typed as values of the functor on one side and of
  -- the presheaf on the other, equal only by definition, so the composite is split up to unfolding
  erw [NatTrans.comp_app, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    deformationPairTransportIso_inv_app_fst_apply, Shrinking.deformationPairHom_app_app_fst_apply]

/-! ### The partial virtual complexes -/

variable (k : Type u) [CommRing k] (d : ℤ)

/-- **The map of partial virtual complexes of an isomorphism from a transport**
`e.symm^* R^𝒜_IJ ⟶ R^{𝒜'}_IJ`, a map of K-presheaves on `X'`: the inverse of the isomorphism of
partial virtual complexes of the transport
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexTransportIso`), followed by the map of partial
virtual complexes of the shrinking `TauCeti.ImplicitAtlas.Core.Shrinking.ofIso Φ`. Both complexes
are formed with the same virtual dimension `d`. -/
def transportPartialVirtualComplexHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).obj
        (𝒜.partialVirtualComplex k d I hJB) ⟶
      𝒜'.partialVirtualComplex k d I hJB :=
  (𝒜.partialVirtualComplexTransportIso e k d I hJB).inv ≫
    (Shrinking.ofIso Φ hg hE).partialVirtualComplexHom k d I hJB

variable {k d}

theorem transportPartialVirtualComplexHom_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Φ.transportPartialVirtualComplexHom hg hE k d I hJB =
      (𝒜.partialVirtualComplexTransportIso e k d I hJB).inv ≫
        (Shrinking.ofIso Φ hg hE).partialVirtualComplexHom k d I hJB :=
  (rfl)

/-- The component at `K` of the map of partial virtual complexes of an isomorphism from a
transport is the map of invariant relative chains induced by its map of the deformation pairs
of `K`. -/
theorem transportPartialVirtualComplexHom_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X'))ᵒᵖ) :
    (Φ.transportPartialVirtualComplexHom hg hE k d I hJB).app K =
      (invariantChainsFunctor ρ k B _).map (Φ.transportDeformationPairHom hg hE I hJB K.unop) := by
  rw [transportPartialVirtualComplexHom_def, NatTrans.comp_app,
    partialVirtualComplexTransportIso_inv_app, Shrinking.partialVirtualComplexHom_app,
    transportDeformationPairHom_def]
  -- the two maps of invariant chains are typed through the values of the partial virtual
  -- complexes, which are those of the functor only by definition, so `rw` cannot merge them
  exact (Functor.map_comp _ _ _).symm

end TauCeti.ImplicitAtlas.Core.Iso

end
