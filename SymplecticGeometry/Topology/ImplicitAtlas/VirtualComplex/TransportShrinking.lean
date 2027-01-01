/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.TransportShrinking
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Iso
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Transport

/-!
# The virtual cochain complexes along an isomorphism from a transport

Let `𝒜` be an implicit atlas on `X`, `e : X ≃ₜ X'` a homeomorphism, and
`Φ : (𝒜.transport e).Iso 𝒜'` an isomorphism of implicit atlases on `X'` whose isomorphisms of
isotropy groups and of obstruction spaces are identities. This file assembles the maps of partial
virtual complexes `e.symm^* R^𝒜_IJ ⟶ R^{𝒜'}_IJ` of `Φ`
(`TauCeti.ImplicitAtlas.Core.Iso.transportPartialVirtualComplexHom`) over the intervals of a
finite set `B`:

* **The diagrams.** A map of interval diagrams from the pullback along `e.symm` of the diagram
  of partial virtual complexes of `𝒜` to that of `𝒜'`
  (`TauCeti.ImplicitAtlas.Core.Iso.transportPartialVirtualDiagramHom`): the inverse of
  `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramTransportIso` followed by
  `TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualDiagramHom`. Its components are the maps of
  partial virtual complexes
  (`TauCeti.ImplicitAtlas.Core.Iso.transportPartialVirtualDiagramHom_app`).
* **The virtual complexes.** A map of K-presheaves on `X'`,
  `e.symm^* C_vir^𝒜(−; B) ⟶ C_vir^{𝒜'}(−; B)`
  (`TauCeti.ImplicitAtlas.Core.Iso.transportVirtualComplexHom`): the inverse of
  `TauCeti.ImplicitAtlas.Core.virtualComplexTransportIso` followed by
  `TauCeti.ImplicitAtlas.Core.virtualComplexIso`. It is the inverse of the identification of the
  flag total of the pulled-back diagram with the pullback of the flag total, followed by the map
  of flag totals of the map of diagrams
  (`TauCeti.ImplicitAtlas.Core.Iso.transportVirtualComplexHom_eq_intervalDiagramTotalMap`), and it
  restricts on the top partial complexes `R_BB` to their map
  (`TauCeti.ImplicitAtlas.Core.Iso.pullback_map_virtualComplexTopι_comp_
  transportVirtualComplexHom`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6 (the virtual
  cochain complexes) [Pardon2016].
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
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-! ### The diagrams of partial virtual complexes -/

/-- **The map of interval diagrams of partial virtual complexes of an isomorphism from a
transport**, for a finite set `B` of indices: the inverse of the isomorphism of diagrams of the
transport (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramTransportIso`), followed by the map of
diagrams of the shrinking `TauCeti.ImplicitAtlas.Core.Shrinking.ofIso Φ`. -/
def transportPartialVirtualDiagramHom (B : Finset A) :
    𝒜.partialVirtualDiagram k hΓ d B ⋙
        TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap) ⟶
      𝒜'.partialVirtualDiagram k hΓ d B :=
  (𝒜.partialVirtualDiagramTransportIso e k hΓ d B).inv ≫
    (Shrinking.ofIso Φ hg hE).partialVirtualDiagramHom k hΓ d B

variable {k hΓ d}

theorem transportPartialVirtualDiagramHom_def (B : Finset A) :
    Φ.transportPartialVirtualDiagramHom hg hE k hΓ d B =
      (𝒜.partialVirtualDiagramTransportIso e k hΓ d B).inv ≫
        (Shrinking.ofIso Φ hg hE).partialVirtualDiagramHom k hΓ d B :=
  (rfl)

-- Not `@[simp]`, for the reason given at `TauCeti.ImplicitAtlas.Core.Shrinking.
-- partialVirtualDiagramHom_app`.
/-- The component at an interval `I ⊆ J` of the map of interval diagrams of an isomorphism from a
transport is its map of partial virtual complexes. -/
theorem transportPartialVirtualDiagramHom_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).obj
          (𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property) ⟶
        𝒜'.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property)
      ((Φ.transportPartialVirtualDiagramHom hg hE k hΓ d B).app x)
      (Φ.transportPartialVirtualComplexHom hg hE k d x.unop.fst.val x.unop.snd.property) :=
  (congrArg₂ (· ≫ ·) (partialVirtualDiagramTransportIso_inv_app B x)
    (Shrinking.partialVirtualDiagramHom_app _ B x)).trans
    (transportPartialVirtualComplexHom_def ..).symm

/-! ### The virtual cochain complexes -/

variable (k hΓ d)

/-- **The map of virtual cochain complexes of an isomorphism from a transport**
`e.symm^* C_vir^𝒜(−; B) ⟶ C_vir^{𝒜'}(−; B)`, a map of K-presheaves on `X'`: the inverse of the
isomorphism of virtual complexes of the transport
(`TauCeti.ImplicitAtlas.Core.virtualComplexTransportIso`), followed by the isomorphism of virtual
complexes along `Φ` (`TauCeti.ImplicitAtlas.Core.virtualComplexIso`). Both complexes are formed
with the same virtual dimension `d`. -/
def transportVirtualComplexHom (B : Finset A) :
    (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).obj
        (𝒜.virtualComplex k hΓ d B) ⟶
      𝒜'.virtualComplex k hΓ d B :=
  (𝒜.virtualComplexTransportIso e k hΓ d B).inv ≫ (virtualComplexIso Φ hg hE k hΓ d B).hom

variable {k hΓ d}

theorem transportVirtualComplexHom_def (B : Finset A) :
    Φ.transportVirtualComplexHom hg hE k hΓ d B =
      (𝒜.virtualComplexTransportIso e k hΓ d B).inv ≫ (virtualComplexIso Φ hg hE k hΓ d B).hom :=
  (rfl)

/-- The map of virtual cochain complexes of an isomorphism from a transport is the inverse of the
identification of the flag total of the pulled-back diagram with the pullback of the flag total,
followed by the map of flag totals of its map of interval diagrams. -/
theorem transportVirtualComplexHom_eq_intervalDiagramTotalMap (B : Finset A) :
    Φ.transportVirtualComplexHom hg hE k hΓ d B =
      (TopCat.KPresheaf.intervalDiagramTotalPullbackIso _ _ _).inv ≫
        TopCat.KPresheaf.intervalDiagramTotalMap _
          (Φ.transportPartialVirtualDiagramHom hg hE k hΓ d B) := by
  rw [transportVirtualComplexHom_def, virtualComplexTransportIso_inv, virtualComplexIso_hom,
    virtualComplexShrinking_def, transportPartialVirtualDiagramHom_def,
    TopCat.KPresheaf.intervalDiagramTotalMap_comp]
  -- the virtual complexes are the flag totals only by definition, so `rw` cannot reassociate
  exact Category.assoc _ _ _

/-- **The map of virtual cochain complexes of an isomorphism from a transport restricts to the
map of the top partial complexes**: on the pullback of the summand `R^𝒜_BB`
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), it is the map of partial virtual complexes
`e.symm^* R^𝒜_BB ⟶ R^{𝒜'}_BB`, followed by the summand `R^{𝒜'}_BB` of `C_vir^{𝒜'}(−; B)`. -/
@[reassoc]
theorem pullback_map_virtualComplexTopι_comp_transportVirtualComplexHom (B : Finset A) :
    (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).map
          (𝒜.virtualComplexTopι k hΓ d B) ≫ Φ.transportVirtualComplexHom hg hE k hΓ d B =
      Φ.transportPartialVirtualComplexHom hg hE k d B (subset_refl B) ≫
        𝒜'.virtualComplexTopι k hΓ d B := by
  rw [transportVirtualComplexHom_def,
    pullback_map_virtualComplexTopι_comp_virtualComplexTransportIso_inv_assoc,
    virtualComplexTopι_comp_virtualComplexIso_hom, transportPartialVirtualComplexHom_def,
    Category.assoc]

end TauCeti.ImplicitAtlas.Core.Iso

end
