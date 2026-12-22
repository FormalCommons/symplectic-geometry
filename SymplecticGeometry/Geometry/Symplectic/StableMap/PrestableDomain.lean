/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.AuxiliaryMarks
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
public import TauCeti.AlgebraicTopology.Singular.SurfaceGenus
public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractionStep
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Confluence
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Connected
import TauCeti.Geometry.Manifold.ChartedSpace

/-!
# Prestable domain curves

The domain of a stable map, and a stable domain curve, is a marked nodal curve in Tau Ceti's
presentation by flag pairs, an object of `TauCeti.NodalGluing.AuxiliaryMarkedCurve 𝓘(ℂ) ∞ N R`.
Both ask the same conditions of the curve, apart from a stability condition, on the isotropy of
the map for the first and on the components for the second: this file states them once, as the
predicate `SymplecticGeometry.IsPrestableDomain g C`.

The curve `C` is a *prestable domain of genus `g`* when it has finitely many components and flag
pairs, its components are Hausdorff, compact and connected complex manifolds, its glued curve is
connected, and its dual graph, with the component genera `TauCeti.surfaceGenus`, has arithmetic
genus `g`. These are the conditions on the curve in the existential of Tau Ceti's
`TauCeti.effectiveClasses`. The finiteness and decidability instances are part of the
existential; `SymplecticGeometry.IsPrestableDomain.arithmeticGenus_eq` computes the genus with any
other choice of them.

The predicate is used by `SymplecticGeometry.IsStableDomainCurve`, which adds the stability of
every component, and is satisfied by the curve of every smooth map from a prestable domain, so of
every stable map and every thickened map
(`SymplecticGeometry.StableMap.SmoothNodalMap.isPrestableDomain`).

## Main definitions

* `SymplecticGeometry.IsPrestableDomain g C`: the marked nodal curve `C` is a prestable domain of
  arithmetic genus `g`.

## Main results

* `SymplecticGeometry.IsPrestableDomain.mk`: building the predicate from instances.
* `SymplecticGeometry.IsPrestableDomain.arithmeticGenus_eq`: the arithmetic genus of a prestable
  domain of genus `g` is `g`, for any choice of the finiteness and decidability instances.
* `SymplecticGeometry.IsPrestableDomain.surfaceGenus_le`: the components of a prestable domain of
  genus `g` have genus at most `g`.
* `SymplecticGeometry.IsPrestableDomain.isTree_serreGraph`: a prestable domain of genus `0` is a
  tree of components, all of genus `0`
  (`SymplecticGeometry.IsPrestableDomain.surfaceGenus_eq_zero`).
* `SymplecticGeometry.IsPrestableDomain.dense_compl_flagPointSet`: the points of the
  normalization that are not flag points are dense, a case of the general
  `TauCeti.NodalGluing.dense_compl_flagPointSet_of_perfectSpace`.
* `SymplecticGeometry.IsPrestableDomain.gluedCurveHomeomorph_injective`: an arrow out of a
  prestable domain is determined by the homeomorphism of glued curves that it induces.
* `SymplecticGeometry.IsPrestableDomain.of_contractionStep`: a contraction step
  (`TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep`) out of a prestable domain of genus
  `g` gives a prestable domain of genus `g`; the two cases are
  `SymplecticGeometry.IsPrestableDomain.contractTail` and
  `SymplecticGeometry.IsPrestableDomain.contractBridge`.
* `SymplecticGeometry.IsPrestableDomain.of_reflTransGen_contractionStep`: the same for finitely
  many contraction steps.
* `SymplecticGeometry.IsPrestableDomain.nonempty_iso_of_reflTransGen_contractionStep`: the
  stabilization of a prestable domain in the stable range `2 < 2g + #marks` does not depend on the
  order of the contractions. Two curves reached from it by contraction steps that admit no further
  step are isomorphic in `unorderedAuxiliaryIsomorphismGroupoid`. The proof is Newman's argument:
  strong induction on the number of components, with the diamond
  `TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.exists_reflGen_iso` and the transport
  of chains `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_iso`. It
  adapts Tau Ceti's `TauCeti.DualGraph.exists_iso_of_reflTransGen_labelledStabilizationStep`
  (`DualGraph/Stabilization.lean`) from labelled dual graphs to curves, by the same induction on
  the number of components in place of the number of vertices.
* `SymplecticGeometry.IsPrestableDomain.replace_marking`: replacing the marking by any other
  marking of the same nodal curve keeps a prestable domain of genus `g`. In particular forgetting
  the auxiliary marks does (`SymplecticGeometry.IsPrestableDomain.forgetAuxiliary`), and a curve
  is a prestable domain exactly when it is one once its auxiliary marks are forgotten
  (`SymplecticGeometry.isPrestableDomain_forgetAuxiliary_iff`). The stabilization is a prestable
  domain too
  (`SymplecticGeometry.IsPrestableDomain.stabilize`).
* `SymplecticGeometry.IsPrestableDomain.nonempty_hom_stabilize`: in the stable range, every curve
  reached from a prestable domain, with its auxiliary marks forgotten, by contraction steps, and
  admitting no further step, is isomorphic to its stabilization
  `TauCeti.NodalGluing.AuxiliaryMarkedCurve.stabilize`. Hence isomorphic prestable domains have
  isomorphic stabilizations
  (`SymplecticGeometry.IsPrestableDomain.nonempty_stabilize_hom_stabilize`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.1 and §9.3.
* [M. H. A. Newman, *On theories with a combinatorial definition of "equivalence"*, Ann. of Math.
  43 (1942), 223–243][Newman1942], for the passage from the diamond property to the uniqueness of
  normal forms, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public section

open TauCeti TauCeti.NodalGluing Filter Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

/-- **A prestable domain curve of arithmetic genus `g`.** The marked nodal curve `C` has finitely
many components and flag pairs; its components are Hausdorff, compact and connected complex
manifolds; its glued curve is connected; and its dual graph, with the component genera
`TauCeti.surfaceGenus`, has arithmetic genus `g`. These are the conditions on the curve in the
existential of Tau Ceti's `TauCeti.effectiveClasses`. -/
def IsPrestableDomain {N R : Type} (g : ℕ) (C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R) :
    Prop :=
  ∃ (_ : Fintype C.ι) (_ : DecidableEq C.ι) (_ : Fintype C.Flag) (_ : DecidableEq C.Flag)
    (_ : ∀ i, T2Space (C.X i)) (_ : ∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i))
    (_ : ∀ i, CompactSpace (C.X i)) (_ : ∀ i, ConnectedSpace (C.X i))
    (_ : ConnectedSpace (GluedCurve C.data)),
    (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g

section IsPrestableDomain

variable {N R : Type} {g : ℕ} {C : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R}

/-- A curve is a prestable domain of genus `g` exactly when, for some choice of the finiteness and
decidability instances, it satisfies the conditions of `IsPrestableDomain`. -/
theorem isPrestableDomain_iff : IsPrestableDomain g C ↔
    ∃ (_ : Fintype C.ι) (_ : DecidableEq C.ι) (_ : Fintype C.Flag) (_ : DecidableEq C.Flag)
      (_ : ∀ i, T2Space (C.X i)) (_ : ∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i))
      (_ : ∀ i, CompactSpace (C.X i)) (_ : ∀ i, ConnectedSpace (C.X i))
      (_ : ConnectedSpace (GluedCurve C.data)),
      (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g :=
  Iff.rfl

namespace IsPrestableDomain

/-- **Building a prestable domain** from instances on its components and its glued curve. -/
theorem mk [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag] [DecidableEq C.Flag]
    [∀ i, T2Space (C.X i)] [∀ i, IsManifold 𝓘(ℂ) ∞ (C.X i)] [∀ i, CompactSpace (C.X i)]
    [∀ i, ConnectedSpace (C.X i)] [ConnectedSpace (GluedCurve C.data)]
    (hg : (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g) :
    IsPrestableDomain g C :=
  ⟨_, _, _, _, inferInstance, inferInstance, inferInstance, inferInstance, _, hg⟩

/-- A prestable domain has finitely many components. -/
theorem finite_ι (h : IsPrestableDomain g C) : Finite C.ι := by
  obtain ⟨_, -⟩ := h
  infer_instance

/-- A prestable domain has finitely many flag pairs. -/
theorem finite_flag (h : IsPrestableDomain g C) : Finite C.Flag := by
  obtain ⟨_, _, _, -⟩ := h
  infer_instance

/-- The components of a prestable domain are Hausdorff. -/
theorem t2Space (h : IsPrestableDomain g C) (i : C.ι) : T2Space (C.X i) := by
  obtain ⟨_, _, _, _, h, -⟩ := h
  exact h i

/-- The components of a prestable domain are complex manifolds. -/
theorem isManifold (h : IsPrestableDomain g C) (i : C.ι) : IsManifold 𝓘(ℂ) ∞ (C.X i) := by
  obtain ⟨_, _, _, _, _, h, -⟩ := h
  exact h i

/-- The components of a prestable domain are compact. -/
theorem compactSpace (h : IsPrestableDomain g C) (i : C.ι) : CompactSpace (C.X i) := by
  obtain ⟨_, _, _, _, _, _, h, -⟩ := h
  exact h i

/-- The components of a prestable domain are connected. -/
theorem connectedSpace (h : IsPrestableDomain g C) (i : C.ι) : ConnectedSpace (C.X i) := by
  obtain ⟨_, _, _, _, _, _, _, h, -⟩ := h
  exact h i

/-- The glued curve of a prestable domain is connected. -/
theorem connectedSpace_gluedCurve (h : IsPrestableDomain g C) :
    ConnectedSpace (GluedCurve C.data) := by
  obtain ⟨_, _, _, _, _, _, _, _, h, -⟩ := h
  exact h

/-- **A prestable domain of genus `g` has arithmetic genus `g`**, computed with any choice of the
finiteness and decidability instances on its components and flag pairs. -/
theorem arithmeticGenus_eq [Fintype C.ι] [DecidableEq C.ι] [Fintype C.Flag] [DecidableEq C.Flag]
    [∀ i, ConnectedSpace (C.X i)] [ConnectedSpace (GluedCurve C.data)]
    (h : IsPrestableDomain g C) :
    (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus = g := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hg⟩ := h
  convert hg

/-- In a prestable domain the points of the normalization that are not flag points are dense:
the flag points are finitely many, and no point of a Riemann surface is isolated. -/
theorem dense_compl_flagPointSet (h : IsPrestableDomain g C) : Dense (flagPointSet C.data)ᶜ := by
  obtain ⟨_, _, _, _, _, -⟩ := h
  have := fun i ↦ ChartedSpace.perfectSpace (H := ℂ) (X := C.X i)
  exact dense_compl_flagPointSet_of_perfectSpace C.data

/-- **An arrow out of a prestable domain is determined by its action on the glued curve**: two
arrows from `C` to a curve `C'` with Hausdorff components, in the groupoid of curves with
unordered auxiliary marks, that induce the same homeomorphism of glued curves are equal. -/
theorem gluedCurveHomeomorph_injective (h : IsPrestableDomain g C)
    {C' : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R} [∀ i, T2Space (C'.X i)] :
    Function.Injective fun e : AuxiliaryIso 𝓘(ℂ) ∞ C.marking C'.marking ↦
      e.toIso.gluedCurveHomeomorph :=
  (Iso.gluedCurveHomeomorph_injective h.dense_compl_flagPointSet).comp
    AuxiliaryIso.toIso_injective

/-! ### Contraction steps and forgetting the auxiliary marks -/

/-- **Contracting a rational tail keeps a prestable domain.** If `C` is a prestable domain of
genus `g`, contracting a component of genus zero that is a tail carrying at most one mark gives a
prestable domain of genus `g`. -/
theorem contractTail (h : IsPrestableDomain g C) {v : C.ι} (hv : C.marking.IsContractibleTail v)
    (hg : surfaceGenus (C.X v) = 0) :
    IsPrestableDomain g (C.contractTailOf hv) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := id h
  have := connectedSpace_gluedCurve_deleteComponent_of_tail hv.flagPoint_fst_eq_iff (d := C.data)
  refine mk ?_
  have := arithmeticGenus_dualGraph_contractTail (fun i ↦ surfaceGenus (C.X i)) C.marking
    hv.flagPoint_fst_eq_iff hv.subsingleton_marks
  rw [hg, add_zero, h.arithmeticGenus_eq] at this
  convert this

/-- **Contracting a rational bridge keeps a prestable domain.** If `C` is a prestable domain of
genus `g`, contracting a component of genus zero that is a bridge carrying no mark gives a
prestable domain of genus `g`. -/
theorem contractBridge (h : IsPrestableDomain g C) {v : C.ι} (hv : C.marking.IsUnmarkedBridge v)
    (hg : surfaceGenus (C.X v) = 0) :
    IsPrestableDomain g (C.contractBridgeOf hv) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -⟩ := id h
  have := connectedSpace_gluedCurve_contractBridge hv.flagPoint_fst_eq_iff
    hv.fst_flags_zero_ne_fst_flags_one (d := C.data)
  refine mk ?_
  have := arithmeticGenus_dualGraph_contractBridge (fun i ↦ surfaceGenus (C.X i)) C.marking
    hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one hv.point_fst_ne
  rw [hg, add_zero, h.arithmeticGenus_eq] at this
  convert this

/-- **A contraction step keeps a prestable domain.** If `C` is a prestable domain of genus `g` and
`C'` is obtained from `C` by one contraction step, then `C'` is a prestable domain of genus `g`. -/
theorem of_contractionStep (h : IsPrestableDomain g C)
    {C' : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R}
    (hs : AuxiliaryMarkedCurve.ContractionStep C C') : IsPrestableDomain g C' := by
  cases hs with
  | tail hv hg => exact h.contractTail hv hg
  | bridge hv hg => exact h.contractBridge hv hg

/-- **Iterated contraction steps keep a prestable domain.** If `C` is a prestable domain of genus
`g` and `C'` is obtained from `C` by finitely many contraction steps, then `C'` is a prestable
domain of genus `g`. -/
theorem of_reflTransGen_contractionStep (h : IsPrestableDomain g C)
    {C' : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R}
    (hs : Relation.ReflTransGen AuxiliaryMarkedCurve.ContractionStep C C') :
    IsPrestableDomain g C' := by
  induction hs with
  | refl => exact h
  | tail _ hs ih => exact ih.of_contractionStep hs

open CategoryTheory in
/-- **Stabilization does not depend on the order of the contractions.** Let `C` be a prestable
domain of genus `g` with finitely many marks, in the stable range `2 < 2g + #marks`. Any two curves
`D₁` and `D₂` reached from `C` by finitely many contraction steps, and admitting no further step,
are isomorphic: there is an arrow `D₁ ⟶ D₂` of `unorderedAuxiliaryIsomorphismGroupoid`. -/
theorem nonempty_iso_of_reflTransGen_contractionStep [Finite N] [Finite R]
    {D₁ D₂ : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R} (h : IsPrestableDomain g C)
    (hr : 2 < 2 * g + Nat.card (N ⊕ R))
    (h₁ : Relation.ReflTransGen AuxiliaryMarkedCurve.ContractionStep C D₁)
    (h₂ : Relation.ReflTransGen AuxiliaryMarkedCurve.ContractionStep C D₂)
    (hD₁ : ∀ D, ¬ AuxiliaryMarkedCurve.ContractionStep D₁ D)
    (hD₂ : ∀ D, ¬ AuxiliaryMarkedCurve.ContractionStep D₂ D) :
    Nonempty (D₁ ⟶ D₂) := by
  induction hk : Nat.card C.ι using Nat.strong_induction_on generalizing C D₁ D₂ with
  | _ k ih =>
  rcases h₁.cases_head with rfl | ⟨C₁, hC₁, hC₁D₁⟩
  · rcases h₂.cases_head with rfl | ⟨C₂, hC₂, -⟩
    · exact ⟨𝟙 _⟩
    · exact (hD₁ _ hC₂).elim
  rcases h₂.cases_head with rfl | ⟨C₂, hC₂, hC₂D₂⟩
  · exact (hD₂ _ hC₁).elim
  -- Complete the diamond from `C`, run one corner to a curve admitting no step, and carry that
  -- chain along the arrow to the other corner.
  obtain ⟨_, _, _, _, -, -, -, _, _, hg⟩ := isPrestableDomain_iff.mp h
  have := Fintype.ofFinite N
  have := Fintype.ofFinite R
  obtain ⟨E₁, E₂, hE₁, hE₂, ⟨f⟩⟩ := hC₁.exists_reflGen_iso
    (by rw [hg, ← Nat.card_eq_fintype_card]; omega) hC₂
  have h₁' := h.of_contractionStep hC₁
  have h₂' := h.of_contractionStep hC₂
  have hE₁' := h₁'.of_reflTransGen_contractionStep hE₁.to_reflTransGen
  have hE₂' := h₂'.of_reflTransGen_contractionStep hE₂.to_reflTransGen
  obtain ⟨_, -⟩ := isPrestableDomain_iff.mp hE₁'
  obtain ⟨S₁, hS₁, hS₁'⟩ := E₁.exists_reflTransGen_contractionStep_forall_not
  have := hE₁'.connectedSpace
  have := hE₂'.connectedSpace
  obtain ⟨S₂, hS₂, ⟨f'⟩⟩ := AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_iso hS₁ f
  have := (hE₁'.of_reflTransGen_contractionStep hS₁).connectedSpace
  have := (hE₂'.of_reflTransGen_contractionStep hS₂).connectedSpace
  have hS₂' := (AuxiliaryMarkedCurve.forall_not_contractionStep_congr f').mp hS₁'
  obtain ⟨a⟩ := ih _ (hk ▸ hC₁.natCard_ι_lt) h₁' hC₁D₁ (hE₁.to_reflTransGen.trans hS₁) hD₁ hS₁'
    rfl
  obtain ⟨b⟩ := ih _ (hk ▸ hC₂.natCard_ι_lt) h₂' hC₂D₂ (hE₂.to_reflTransGen.trans hS₂) hD₂ hS₂'
    rfl
  exact ⟨a ≫ f' ≫ Groupoid.inv b⟩

/-- **Changing the marks keeps a prestable domain**: the curve `C` with its marking replaced by
any marking `m` of the same nodal curve, with any labels, is a prestable domain of the same genus,
since the components and their gluing are unchanged and the arithmetic genus of the dual graph
does not depend on the marks (`TauCeti.NodalGluing.arithmeticGenus_dualGraph_eq`). -/
theorem replace_marking {N' R' : Type} (h : IsPrestableDomain g C) (m : Marking C.data (N' ⊕ R')) :
    IsPrestableDomain g { C with marking := m } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hg⟩ := h
  exact ⟨_, _, _, _, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, (arithmeticGenus_dualGraph_eq _ _ _).trans hg⟩

/-- **Forgetting the auxiliary marks keeps a prestable domain**: the components and their gluing
are unchanged, and only the marks change. -/
theorem forgetAuxiliary {R' : Type} [IsEmpty R'] (h : IsPrestableDomain g C) :
    IsPrestableDomain g (C.forgetAuxiliary R') :=
  h.replace_marking _

/-- **The components of a prestable domain of genus `g` have genus at most `g`**: the arithmetic
genus is the sum of the genera of the components and the first Betti number of the dual graph
(`TauCeti.DualGraph.genus_le_arithmeticGenus`). -/
theorem surfaceGenus_le (h : IsPrestableDomain g C) (i : C.ι) : surfaceGenus (C.X i) ≤ g := by
  obtain ⟨_, _, _, _, -, -, -, _, _, hg⟩ := h
  exact hg ▸ (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).genus_le_arithmeticGenus i

/-- **A prestable domain of genus `0` has components of genus `0`.** -/
theorem surfaceGenus_eq_zero (h : IsPrestableDomain 0 C) (i : C.ι) : surfaceGenus (C.X i) = 0 :=
  Nat.le_zero.mp (h.surfaceGenus_le i)

/-- **A prestable domain of genus `0` is a tree of components**: its Serre graph is a tree, since
the first Betti number of its dual graph vanishes, so that it has one node fewer than components
(`TauCeti.NodalGluing.isTree_serreGraph_of_natCard_add_one`). -/
theorem isTree_serreGraph (h : IsPrestableDomain 0 C) : (serreGraph C.data).IsTree := by
  obtain ⟨_, _, _, _, -, -, -, _, _, hg⟩ := h
  have h1 := (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).firstBetti_add_card_vertex
  rw [DualGraph.arithmeticGenus_def, Nat.add_eq_zero_iff] at hg
  rw [hg.2, zero_add] at h1
  have h2 : Fintype.card (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).Edge =
      Fintype.card C.Flag := Fintype.card_congr (Equiv.refl _)
  have h3 : Fintype.card (dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).Vertex =
      Fintype.card C.ι := Fintype.card_congr (Equiv.refl _)
  exact isTree_serreGraph_of_natCard_add_one (by simp only [Nat.card_eq_fintype_card]; omega)

end IsPrestableDomain

/-- A curve is a prestable domain of genus `g` exactly when it is one once its auxiliary marks are
forgotten. -/
theorem isPrestableDomain_forgetAuxiliary_iff {R' : Type} [IsEmpty R'] :
    IsPrestableDomain g (C.forgetAuxiliary R') ↔ IsPrestableDomain g C :=
  -- `C` is the curve `C.forgetAuxiliary R'` with its marking replaced by that of `C`, by the eta
  -- rule for structures.
  ⟨fun h ↦ h.replace_marking C.marking, .forgetAuxiliary⟩

namespace IsPrestableDomain

section Stabilize

variable {R' : Type} [IsEmpty R']

/-- **The stabilization of a prestable domain is a prestable domain** of the same genus. -/
theorem stabilize [Finite C.ι] (h : IsPrestableDomain g C) :
    IsPrestableDomain g (C.stabilize R') :=
  h.forgetAuxiliary.of_reflTransGen_contractionStep
    (C.reflTransGen_contractionStep_stabilize R')

open CategoryTheory in
/-- **The stabilization does not depend on the order of the contractions.** Let `C` be a
prestable domain of genus `g` with finitely many distinguished marks `N`, with `2 < 2g + #N`.
Every curve `D` reached from `C`, with its auxiliary marks forgotten, by finitely many contraction
steps, and admitting no further step, is isomorphic to the stabilization of `C`: there is an arrow
`D ⟶ C.stabilize R'` of `unorderedAuxiliaryIsomorphismGroupoid`. -/
theorem nonempty_hom_stabilize [Finite N] [Finite C.ι] (h : IsPrestableDomain g C)
    (hr : 2 < 2 * g + Nat.card N) {D : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R'}
    (hD : Relation.ReflTransGen AuxiliaryMarkedCurve.ContractionStep (C.forgetAuxiliary R') D)
    (hD' : ∀ D', ¬ AuxiliaryMarkedCurve.ContractionStep D D') :
    Nonempty (D ⟶ C.stabilize R') :=
  h.forgetAuxiliary.nonempty_iso_of_reflTransGen_contractionStep (by simpa using hr) hD
    (C.reflTransGen_contractionStep_stabilize R') hD' (C.not_contractionStep_stabilize R')

open CategoryTheory in
/-- **Isomorphic curves have isomorphic stabilizations.** If `C` and `C'` are prestable domains
of genus `g` with finitely many distinguished marks `N`, with `2 < 2g + #N`, and `e : C ⟶ C'` is
an arrow of `unorderedAuxiliaryIsomorphismGroupoid`, then there is an arrow
`C.stabilize R' ⟶ C'.stabilize R'`. -/
theorem nonempty_stabilize_hom_stabilize [Finite N]
    {C' : AuxiliaryMarkedCurve.{0, 0, 0} 𝓘(ℂ) ∞ N R} [Finite C.ι] [Finite C'.ι]
    (h : IsPrestableDomain g C) (h' : IsPrestableDomain g C')
    (hr : 2 < 2 * g + Nat.card N) (e : C ⟶ C') :
    Nonempty (C.stabilize R' ⟶ C'.stabilize R') := by
  have := h.connectedSpace
  have := h'.connectedSpace
  -- Carry the chain of contractions of `C` along `e`, to a curve reached from `C'` that admits
  -- no step either.
  obtain ⟨D, hD, ⟨f⟩⟩ := AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_iso
    (D := C'.forgetAuxiliary R') (C.reflTransGen_contractionStep_stabilize R')
    (AuxiliaryMarkedCurve.forgetAuxiliaryHom e)
  have hDp := h'.forgetAuxiliary.of_reflTransGen_contractionStep hD
  have := (h.stabilize (R' := R')).connectedSpace
  have := hDp.connectedSpace
  have hD' := (AuxiliaryMarkedCurve.forall_not_contractionStep_congr f).mp
    (C.not_contractionStep_stabilize R')
  obtain ⟨f'⟩ := h'.nonempty_hom_stabilize hr hD hD'
  exact ⟨f ≫ f'⟩

end Stabilize

end IsPrestableDomain

end IsPrestableDomain

end SymplecticGeometry

end
