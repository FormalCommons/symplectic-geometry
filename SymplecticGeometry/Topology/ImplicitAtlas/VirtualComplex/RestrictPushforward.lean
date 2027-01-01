/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.RestrictPushforward
public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.SupportPair.Diagram
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Total
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Basic

/-!
# The pushed-forward virtual cochain complex of a closed subthickening

Let `𝒞 = (𝒜.restrictThickening hC Y hY).restrictRegLocus hR` be the restriction of an implicit
atlas `𝒜` on `X` to a subthickening over a **closed** set `Y ⊆ X`, so that the inclusion
`Y → X` is proper. The maps of K-presheaves on `X` from the pushforward along `Y → X` of the
partial virtual complexes `R^𝒞_IJ` to the `R^𝒜_IJ`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion`) commute with the
weighted interval arrows. This file passes them to the virtual cochain complexes `C_vir(−; B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplex`), the flag totals of the interval diagrams of partial
virtual complexes.

* **The diagrams.** The maps of partial virtual complexes form a map from the pushforward of the
  interval diagram of partial virtual complexes of `𝒞` to that of `𝒜`
  (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion`). It is the map of
  partial virtual diagrams along supports
  (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramSupportHom`) of the inclusions of deformation
  spaces, for the proper preimage along `Y → X` and the identity.
* **The virtual cochain complexes.** The identification of the pushforward of a flag total with
  the flag total of the pushed-forward diagram
  (`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`), followed by the map of flag totals of
  that map of diagrams, is a map of K-presheaves on `X` from the pushforward of `C_vir^𝒞(−; B)`
  to `C_vir^𝒜(−; B)` (`TauCeti.ImplicitAtlas.Core.virtualComplexPushforwardInclusion`). On the
  top partial complex `R_BB` it is the map of partial virtual complexes followed by the inclusion
  of `R^𝒜_BB`
  (`TauCeti.ImplicitAtlas.Core.pushforward_map_virtualComplexTopι_comp_
  virtualComplexPushforwardInclusion`).

This is the pushforward form of Tau Ceti's `TauCeti.ImplicitAtlas.Core.virtualComplexInclusion`,
which maps `C_vir^𝒞(−; B)` to the pullback of `C_vir^𝒜(−; B)` along `Y → X`. The statements follow
it and `TauCeti.ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexInclusion` in
`TauCeti.Topology.ImplicitAtlas.VirtualComplex.Restrict`; the definitions and proofs adapt those
of the library's `TauCeti.ImplicitAtlas.Core.virtualComplexTransportIso` and
`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexTransportIso_hom`
(`SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Transport`), with the pushforward in
place of the pullback.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6
  (the virtual cochain complexes) and §§6.1–6.2.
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
  {X : Type u} [TopologicalSpace X]
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {C : ∀ I : Finset A, Set (T I)}
  {hC : 𝒜.IsSubthickening C} {Y : Set X} {hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y}
  {R : ∀ I : Finset A, Set (C I)} (hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R)
  (hYc : IsClosed Y) (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-! ### The diagrams of partial virtual complexes -/

/-- **The inclusion of the pushed-forward interval diagram of partial virtual complexes** of the
restriction `𝒞` of `𝒜` to a subthickening over a closed set `Y ⊆ X`, with regular loci `R_I`, for
a finite set `B` of indices: on each interval `I ⊆ J ⊆ B`, the map
`R^𝒞_IJ(− ∩ Y) ⟶ R^𝒜_IJ` from the pushforward along `Y → X` of the partial virtual complex of `𝒞`
to that of `𝒜` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion`), which
commutes with the weighted interval arrows. It is the map of partial virtual diagrams along
supports (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramSupportHom`) of the inclusions of
deformation spaces, for the proper preimage `K ↦ K ∩ Y` on the side of `𝒞` and the identity on
the side of `𝒜`. -/
def partialVirtualDiagramPushforwardInclusion (B : Finset A) :
    ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualDiagram k hΓ d B ⋙
        TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal Y))
          hYc.isProperMap_ofHom_subtypeVal ⟶
      𝒜.partialVirtualDiagram k hΓ d B :=
  -- the pushforward along `Y → X` is, by definition, the precomposition with `K ↦ K ∩ Y`
  partialVirtualDiagramSupportHom
    (φ₁ := Compacts.properPreimageOrderHom hYc.isProperMap_ofHom_subtypeVal) (φ₂ := OrderHom.id) k
    (fun I {_} hJB ↦ deformationInclusion hR I hJB)
    (fun _ {_} _ ↦ deformationInclusion_deformationAction hR)
    (fun I {_} hJB ↦ mapsTo_deformationInclusion_compl_deformationSupportHom hR hYc I hJB)
    (fun hII' hI'J' hJ'J hJB p ↦
      deformationInclusion_deformationMap hR hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0)
    hΓ d

variable {hYc k hΓ d}

/-- The inclusion of the pushed-forward interval diagram is the map of partial virtual diagrams
along supports of the inclusions of deformation spaces, for the proper preimage along `Y → X` and
the identity. -/
theorem partialVirtualDiagramPushforwardInclusion_def (B : Finset A) :
    partialVirtualDiagramPushforwardInclusion hR hYc k hΓ d B =
      partialVirtualDiagramSupportHom
        (φ₁ := Compacts.properPreimageOrderHom hYc.isProperMap_ofHom_subtypeVal)
        (φ₂ := OrderHom.id) k
        (fun I {_} hJB ↦ deformationInclusion hR I hJB)
        (fun _ {_} _ ↦ deformationInclusion_deformationAction hR)
        (fun I {_} hJB ↦ mapsTo_deformationInclusion_compl_deformationSupportHom hR hYc I hJB)
        (fun hII' hI'J' hJ'J hJB p ↦
          deformationInclusion_deformationMap hR hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0)
        hΓ d :=
  (rfl)

-- Not `@[simp]`, for the reason given at `TauCeti.ImplicitAtlas.Core.Shrinking.
-- partialVirtualDiagramHom_app`.
/-- The component at an interval `I ⊆ J` of the inclusion of the pushed-forward interval diagram is
the inclusion of the pushed-forward partial virtual complexes. -/
theorem partialVirtualDiagramPushforwardInclusion_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal Y))
          hYc.isProperMap_ofHom_subtypeVal).obj
          (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualComplex k d
            x.unop.fst.val x.unop.snd.property) ⟶
        𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property)
      ((partialVirtualDiagramPushforwardInclusion hR hYc k hΓ d B).app x)
      (partialVirtualComplexPushforwardInclusion hR hYc k d x.unop.fst.val x.unop.snd.property) :=
  -- on each compact set, both are the invariant chains of the map of pairs along supports induced
  -- by the inclusion of deformation spaces
  NatTrans.ext (funext fun K ↦ by
    rw [partialVirtualDiagramPushforwardInclusion_def,
      partialVirtualComplexPushforwardInclusion_def]
    exact partialVirtualDiagramSupportHom_app_app _ _ _ _ hΓ d x K)

/-! ### The virtual cochain complexes -/

variable (hYc k hΓ d)

/-- **The inclusion of the pushed-forward virtual cochain complex** `C_vir^𝒞(− ∩ Y; B) ⟶
C_vir^𝒜(−; B)` of the restriction `𝒞` of `𝒜` to a subthickening over a closed set `Y ⊆ X`, with
regular loci `R_I`: a map of K-presheaves on `X` from the pushforward along the proper inclusion
`Y → X` (`TopCat.KPresheaf.pushforward`) of the virtual cochain complex of `𝒞` to that of `𝒜`.
It is the identification of the pushforward of the flag total with the flag total of the
pushed-forward diagram, followed by the map of flag totals induced by the maps
`R^𝒞_IJ(− ∩ Y) ⟶ R^𝒜_IJ` on the intervals `I ⊆ J ⊆ B`. Both complexes are formed with the same
virtual dimension `d`. -/
def virtualComplexPushforwardInclusion (B : Finset A) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal Y))
        hYc.isProperMap_ofHom_subtypeVal).obj
      (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).virtualComplex k hΓ d B) ⟶
      𝒜.virtualComplex k hΓ d B :=
  (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _ _ _ _).inv ≫
    TopCat.KPresheaf.intervalDiagramTotalMap _
      (partialVirtualDiagramPushforwardInclusion hR hYc k hΓ d B)

variable {hYc k hΓ d}

/-- The inclusion of the pushed-forward virtual cochain complex is the inverse of the
identification of the flag total of the pushed-forward diagram with the pushforward of the flag
total, followed by the map of flag totals induced by the inclusion of the pushed-forward interval
diagram. -/
theorem virtualComplexPushforwardInclusion_def (B : Finset A) :
    virtualComplexPushforwardInclusion hR hYc k hΓ d B =
      (TopCat.KPresheaf.intervalDiagramTotalPushforwardIso _ _
          (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).partialVirtualDiagram k hΓ d B)
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).inv ≫
        TopCat.KPresheaf.intervalDiagramTotalMap _
          (partialVirtualDiagramPushforwardInclusion hR hYc k hΓ d B) :=
  (rfl)

/-- **The inclusion of the pushed-forward virtual cochain complex restricts to the map of the top
partial complexes**: on the pushforward of the summand `R^𝒞_BB` of the one-vertex flag `(B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), it is the map of pushed-forward partial
virtual complexes `R^𝒞_BB(− ∩ Y) ⟶ R^𝒜_BB` followed by the summand `R^𝒜_BB` of
`C_vir^𝒜(−; B)`. -/
@[reassoc]
theorem pushforward_map_virtualComplexTopι_comp_virtualComplexPushforwardInclusion
    (B : Finset A) :
    (TopCat.KPresheaf.pushforward (TopCat.ofHom (ContinuousMap.subtypeVal Y))
          hYc.isProperMap_ofHom_subtypeVal).map
          (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).virtualComplexTopι k hΓ d B) ≫
        virtualComplexPushforwardInclusion hR hYc k hΓ d B =
      partialVirtualComplexPushforwardInclusion hR hYc k d B (subset_refl B) ≫
        𝒜.virtualComplexTopι k hΓ d B := by
  rw [virtualComplexTopι_eq_intervalDiagramTotalVertexι,
    virtualComplexTopι_eq_intervalDiagramTotalVertexι, virtualComplexPushforwardInclusion_def]
  -- The vertex inclusions and the map of totals are typed through the values of the diagrams,
  -- which are the partial virtual complexes only by definition, so `rw` cannot go on; the
  -- square of a vertex inclusion with the map of totals is applied by unification, and then the
  -- component at `[⊤, ⊤]` of the map of diagrams is `partialVirtualComplexPushforwardInclusion`
  -- (`partialVirtualDiagramPushforwardInclusion_app`).
  exact (TopCat.KPresheaf.pushforward_map_intervalDiagramTotalVertexι_comp _ _ _ _
    (partialVirtualDiagramPushforwardInclusion hR hYc k hΓ d B) ⊤).trans
      (congrArg (· ≫ _) (partialVirtualDiagramPushforwardInclusion_app hR B _))

end TauCeti.ImplicitAtlas.Core

end
