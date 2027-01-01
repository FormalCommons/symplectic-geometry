/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Transport
public import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Iso
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Total
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Basic
import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.MappingCone

/-!
# The virtual cochain complexes of a transported atlas

Let `𝒜` be an implicit atlas on `X` and `e : X ≃ₜ X'` a homeomorphism. The partial virtual
complexes `R_IJ` of the transport `𝒜.transport e` are the pullbacks along `e.symm : X' → X` of
those of `𝒜`, compatibly with the weighted interval arrows
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexTransportIso`). This file passes this to the
virtual cochain complexes `C_vir(−; B)` (`TauCeti.ImplicitAtlas.Core.virtualComplex`), the flag
totals of the interval diagrams of partial virtual complexes.

* **The diagrams.** The isomorphisms of partial virtual complexes form an isomorphism from the
  interval diagram of partial virtual complexes of the transport to the pullback along `e.symm` of
  that of `𝒜` (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramTransportIso`).
* **The virtual cochain complexes.** The induced map of flag totals, followed by the
  identification of the flag total of a pulled-back diagram with the pullback of the flag total
  (`TopCat.KPresheaf.intervalDiagramTotalPullbackIso`), is an isomorphism of K-presheaves on `X'`
  from `C_vir(−; B)` of the transport to the pullback of that of `𝒜`
  (`TauCeti.ImplicitAtlas.Core.virtualComplexTransportIso`). On the top partial complex `R_BB` it
  is the isomorphism of partial virtual complexes followed by the pullback of the inclusion of
  `R_BB` (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexTransportIso_hom`),
  and its inverse correspondingly:
  `TauCeti.ImplicitAtlas.Core.pullback_map_virtualComplexTopι_comp_virtualComplexTransportIso_inv`.

For an isomorphism `Φ : (𝒜.transport e).Iso 𝒜'` of implicit atlases on `X'` whose isomorphisms of
isotropy groups and of obstruction spaces are identities, the file then assembles its maps of
partial virtual complexes `e.symm^* R^𝒜_IJ ⟶ R^{𝒜'}_IJ`
(`TauCeti.ImplicitAtlas.Core.Iso.transportPartialVirtualComplexHom`, in
`SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Transport`) over the intervals of a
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

The statements follow Tau Ceti's inclusion of the virtual cochain complexes of a restricted atlas,
`TauCeti.ImplicitAtlas.Core.virtualComplexInclusion` and
`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexInclusion` in
`TauCeti.Topology.ImplicitAtlas.VirtualComplex.Restrict`; the proofs go through the library's
general facts on flag totals instead of unfolding the totals.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6
  (the virtual cochain complexes).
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
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-! ### The diagrams of partial virtual complexes -/

/-- **The isomorphism of interval diagrams of partial virtual complexes of a transport**, for a
finite set `B` of indices: on each interval `I ⊆ J ⊆ B`, the isomorphism of partial virtual
complexes `R^{𝒜.transport e}_IJ ≅ e.symm^* R^𝒜_IJ`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexTransportIso`), which commutes with the weighted
interval arrows. -/
def partialVirtualDiagramTransportIso (B : Finset A) :
    (𝒜.transport e).partialVirtualDiagram k hΓ d B ≅
      𝒜.partialVirtualDiagram k hΓ d B ⋙
        TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap) :=
  NatIso.ofComponents
    (fun x ↦ 𝒜.partialVirtualComplexTransportIso e k d x.unop.fst.val x.unop.snd.property)
    fun _ ↦ (partialVirtualComplexTransportIso_hom_comp_pullback_map_partialVirtualComplexArrow
      hΓ _ _ _ _).symm

variable {𝒜 e k hΓ d}

-- Not `@[simp]`, for the reason given at `TauCeti.ImplicitAtlas.Core.Shrinking.
-- partialVirtualDiagramHom_app`.
/-- The component at an interval `I ⊆ J` of the isomorphism of interval diagrams of a transport is
the isomorphism of partial virtual complexes. -/
theorem partialVirtualDiagramTransportIso_hom_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := (𝒜.transport e).partialVirtualComplex k d x.unop.fst.val x.unop.snd.property ⟶
        (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).obj
          (𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property))
      ((𝒜.partialVirtualDiagramTransportIso e k hΓ d B).hom.app x)
      (𝒜.partialVirtualComplexTransportIso e k d x.unop.fst.val x.unop.snd.property).hom :=
  (rfl)

-- Not `@[simp]`, for the reason given at `TauCeti.ImplicitAtlas.Core.Shrinking.
-- partialVirtualDiagramHom_app`.
/-- The component at an interval `I ⊆ J` of the inverse of the isomorphism of interval diagrams of
a transport is the inverse of the isomorphism of partial virtual complexes. -/
theorem partialVirtualDiagramTransportIso_inv_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).obj
          (𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property) ⟶
        (𝒜.transport e).partialVirtualComplex k d x.unop.fst.val x.unop.snd.property)
      ((𝒜.partialVirtualDiagramTransportIso e k hΓ d B).inv.app x)
      (𝒜.partialVirtualComplexTransportIso e k d x.unop.fst.val x.unop.snd.property).inv :=
  (rfl)

/-! ### The virtual cochain complexes -/

variable (𝒜 e k hΓ d)

/-- **The isomorphism of virtual cochain complexes of a transport** `C_vir^{𝒜.transport e}(−; B) ≅
e.symm^* C_vir^𝒜(−; B)`, an isomorphism of K-presheaves on `X'` from the virtual cochain complex
of the transport to the pullback along `e.symm : X' → X` (`TopCat.KPresheaf.pullback`) of that of
`𝒜`: the map of flag totals induced by the isomorphisms of partial virtual complexes on the
intervals `I ⊆ J ⊆ B`, followed by the identification of the flag total of the pulled-back diagram
with the pullback of the flag total. Both complexes are formed with the same virtual dimension
`d`. -/
def virtualComplexTransportIso (B : Finset A) :
    (𝒜.transport e).virtualComplex k hΓ d B ≅
      (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).obj
        (𝒜.virtualComplex k hΓ d B) :=
  TopCat.KPresheaf.intervalDiagramTotalMapIso _ (𝒜.partialVirtualDiagramTransportIso e k hΓ d B) ≪≫
    TopCat.KPresheaf.intervalDiagramTotalPullbackIso _ _ _

variable {𝒜 e k hΓ d}

/-- The isomorphism of virtual cochain complexes of a transport is the map of flag totals induced
by the isomorphism of interval diagrams, followed by the identification of the flag total of the
pulled-back diagram with the pullback of the flag total. -/
theorem virtualComplexTransportIso_hom (B : Finset A) :
    (𝒜.virtualComplexTransportIso e k hΓ d B).hom =
      TopCat.KPresheaf.intervalDiagramTotalMap _
          (𝒜.partialVirtualDiagramTransportIso e k hΓ d B).hom ≫
        (TopCat.KPresheaf.intervalDiagramTotalPullbackIso _ _ _).hom :=
  (Iso.trans_hom _ _).trans (congrArg (· ≫ _) (TopCat.KPresheaf.intervalDiagramTotalMapIso_hom _ _))

/-- The inverse of the isomorphism of virtual cochain complexes of a transport is the inverse of
the identification of the flag total of the pulled-back diagram with the pullback of the flag
total, followed by the map of flag totals induced by the inverse of the isomorphism of interval
diagrams. -/
theorem virtualComplexTransportIso_inv (B : Finset A) :
    (𝒜.virtualComplexTransportIso e k hΓ d B).inv =
      (TopCat.KPresheaf.intervalDiagramTotalPullbackIso _ _ _).inv ≫
        TopCat.KPresheaf.intervalDiagramTotalMap _
          (𝒜.partialVirtualDiagramTransportIso e k hΓ d B).inv :=
  (Iso.trans_inv _ _).trans (congrArg (_ ≫ ·) (TopCat.KPresheaf.intervalDiagramTotalMapIso_inv _ _))

/-- **The isomorphism of virtual cochain complexes of a transport restricts to the isomorphism of
the top partial complexes**: on the summand `R^{𝒜.transport e}_BB` of the one-vertex flag `(B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), it is the isomorphism of partial virtual
complexes `R^{𝒜.transport e}_BB ≅ e.symm^* R^𝒜_BB` followed by the pullback of the summand
`R^𝒜_BB` of `C_vir^𝒜(−; B)`. -/
@[reassoc]
theorem virtualComplexTopι_comp_virtualComplexTransportIso_hom (B : Finset A) :
    (𝒜.transport e).virtualComplexTopι k hΓ d B ≫ (𝒜.virtualComplexTransportIso e k hΓ d B).hom =
      (𝒜.partialVirtualComplexTransportIso e k d B (subset_refl B)).hom ≫
        (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).map
          (𝒜.virtualComplexTopι k hΓ d B) := by
  rw [virtualComplexTopι_eq_intervalDiagramTotalVertexι,
    virtualComplexTopι_eq_intervalDiagramTotalVertexι, virtualComplexTransportIso_hom]
  -- The vertex inclusions and the map of totals are typed through the values of the diagrams,
  -- which are the partial virtual complexes only by definition, so `rw` cannot go on; the
  -- square of the vertex inclusion with the two maps is applied by unification. The component at
  -- `[⊤, ⊤]` of the isomorphism of diagrams is `partialVirtualComplexTransportIso`
  -- (`partialVirtualDiagramTransportIso_hom_app`).
  exact TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_totalMap_pullbackIso_hom _ _ _ _ ⊤

/-- The inverse of the isomorphism of virtual cochain complexes of a transport restricts on the
pullback of the summand `R^𝒜_BB` to the inverse of the isomorphism of partial virtual complexes
`R^{𝒜.transport e}_BB ≅ e.symm^* R^𝒜_BB`, followed by the summand `R^{𝒜.transport e}_BB` of
`C_vir^{𝒜.transport e}(−; B)`. -/
@[reassoc]
theorem pullback_map_virtualComplexTopι_comp_virtualComplexTransportIso_inv (B : Finset A) :
    (TopCat.KPresheaf.pullback (TopCat.ofHom e.symm.toContinuousMap)).map
          (𝒜.virtualComplexTopι k hΓ d B) ≫ (𝒜.virtualComplexTransportIso e k hΓ d B).inv =
      (𝒜.partialVirtualComplexTransportIso e k d B (subset_refl B)).inv ≫
        (𝒜.transport e).virtualComplexTopι k hΓ d B := by
  rw [Iso.comp_inv_eq, Category.assoc, virtualComplexTopι_comp_virtualComplexTransportIso_hom,
    Iso.inv_hom_id_assoc]

end TauCeti.ImplicitAtlas.Core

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
