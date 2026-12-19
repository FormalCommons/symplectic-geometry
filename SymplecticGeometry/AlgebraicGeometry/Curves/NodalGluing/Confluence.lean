/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.ContractionStep
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DiamondBridgeBridge.Adjacent
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DiamondBridgeBridge.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DiamondTailBridge
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DiamondTailBridgeAttached
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.StableRange
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.TwoTails

/-!
# The diamond of contraction steps on curves

Let `C` be a connected marked nodal curve with finitely many components and nodes, whose dual
graph, with the genera of the components, is in the stable range `2pₐ - 2 + n > 0`. Two
contraction steps out of `C` can each be followed by at most one further step so that the two
curves reached are isomorphic, by an arrow of `unorderedAuxiliaryIsomorphismGroupoid`. This is
the local confluence that Newman's lemma turns into the independence of the stabilization from
the order of the contractions.

The proof is a case split on the two contracted components, each a tail or a bridge, and puts
together the cases proved in the files of the diamond:

* the same component: `AuxiliaryMarkedCurve.contractTail_eq_contractTail` and
  `AuxiliaryMarkedCurve.contractBridgeCongr`, and no component is both a tail and a bridge
  (`TauCeti.NodalGluing.false_of_tail_of_bridge`);
* two tails, which in the stable range are not attached to each other
  (`TauCeti.NodalGluing.fst_flagPoint_ne_of_tail_of_tail`):
  `AuxiliaryMarkedCurve.exists_contractionStep_contractTail_iso`;
* a tail and a bridge, according as the tail is attached to the bridge or not:
  `AuxiliaryMarkedCurve.exists_contractionStep_iso_of_tail_of_bridge` and
  `AuxiliaryMarkedCurve.exists_iso_contractTail_contractBridge_of_ne`;
* two bridges, according as they meet or not:
  `AuxiliaryMarkedCurve.exists_contractionStep_contractBridge_iso_of_fst_flagPoint_eq` and
  `AuxiliaryMarkedCurve.exists_contractionStep_contractBridge_iso`.

## Main results

* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.ContractionStep.exists_reflGen_iso`: the diamond
  property up to isomorphism for contraction steps in the stable range.
* `TauCeti.NodalGluing.AuxiliaryMarkedCurve.exists_reflTransGen_contractionStep_iso`: a chain of
  contraction steps out of a curve whose components are connected can be carried along an arrow
  to another such curve. With the diamond, this is what Newman's argument uses.

The proof of the diamond follows the case split of Tau Ceti's
`TauCeti.DualGraph.LabelledStabilizationStep.exists_reflGen_iso` (`DualGraph/Stabilization.lean`),
which proves the same for labelled dual graphs, with the cases on curves in place of those on
graphs. The transport of chains adapts Tau Ceti's
`TauCeti.DualGraph.exists_reflTransGen_labelledStabilizationStep_iso` (`DualGraph/Iso.lean`), by
the same induction along the chain, from labelled dual graphs to curves.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], §2, for the stabilization of pointed
  curves, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public section

open CategoryTheory
open scoped ContDiff Manifold

universe u u₁ u₂

namespace TauCeti.NodalGluing.AuxiliaryMarkedCurve

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {N R : Type*}

/-- **The diamond property of contraction steps, up to isomorphism.** Let `C` be a connected curve
with finitely many components and nodes, whose components are connected and whose dual graph,
with the genera of the components, is in the stable range `2pₐ - 2 + n > 0`. If `C₁` and `C₂` are
obtained from `C` by contraction steps, then each of them can be followed by at most one further
step, to curves `D₁` and `D₂` with an arrow `D₁ ⟶ D₂` of
`unorderedAuxiliaryIsomorphismGroupoid`. -/
theorem ContractionStep.exists_reflGen_iso {C C₁ C₂ : AuxiliaryMarkedCurve.{u, u, 0} I n N R}
    [∀ i, ConnectedSpace (C.X i)] [ConnectedSpace (GluedCurve C.data)] [Fintype C.ι]
    [DecidableEq C.ι] [Fintype C.Flag] [DecidableEq C.Flag] [Fintype (N ⊕ R)]
    (hrange : 0 < 2 * ((dualGraph (fun i ↦ surfaceGenus (C.X i)) C.marking).arithmeticGenus : ℤ) -
      2 + Fintype.card (N ⊕ R))
    (h₁ : ContractionStep C C₁) (h₂ : ContractionStep C C₂) :
    ∃ D₁ D₂, Relation.ReflGen ContractionStep C₁ D₁ ∧ Relation.ReflGen ContractionStep C₂ D₂ ∧
      Nonempty (D₁ ⟶ D₂) := by
  cases h₁ with
  | @tail v₁ p₁ htail₁ hm₁ hg₁ =>
    cases h₂ with
    | @tail v₂ p₂ htail₂ hm₂ hg₂ =>
      by_cases hne : v₁ = v₂
      · subst hne
        rw [C.contractTail_eq_contractTail htail₁ htail₂ hm₁ hm₂]
        exact ⟨_, _, .refl, .refl, ⟨𝟙 _⟩⟩
      have hatt := fst_flagPoint_ne_of_tail_of_tail _ C.marking hrange hne htail₁ hm₁ hg₁ htail₂
        hm₂ hg₂
      obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ := C.exists_contractionStep_contractTail_iso htail₁ hm₁ htail₂
        hm₂ hne ((fst_ne_fst_iff_of_tail_of_tail htail₁ htail₂ hne).mpr hatt) hg₁ hg₂
      exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩
    | @bridge v₂ p₂ hbridge₂ hp₂ hm₂ hg₂ =>
      by_cases hatt : (flagPoint C.data (p₁.1, !p₁.2)).1 = v₂
      · obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ := C.exists_contractionStep_iso_of_tail_of_bridge htail₁ hm₁
          hg₁ hbridge₂ hp₂ hm₂ hg₂ hatt
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩
      · obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ := C.exists_iso_contractTail_contractBridge_of_ne htail₁ hm₁
          hg₁ hbridge₂ hp₂ hm₂ hg₂ hatt
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩
  | @bridge v₁ p₁ hbridge₁ hp₁ hm₁ hg₁ =>
    cases h₂ with
    | @tail v₂ p₂ htail₂ hm₂ hg₂ =>
      by_cases hatt : (flagPoint C.data (p₂.1, !p₂.2)).1 = v₁
      · obtain ⟨D₂, D₁, hD₂, hD₁, ⟨e⟩⟩ := C.exists_contractionStep_iso_of_tail_of_bridge htail₂
          hm₂ hg₂ hbridge₁ hp₁ hm₁ hg₁ hatt
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, ⟨Groupoid.inv e⟩⟩
      · obtain ⟨D₂, D₁, hD₂, hD₁, ⟨e⟩⟩ := C.exists_iso_contractTail_contractBridge_of_ne htail₂
          hm₂ hg₂ hbridge₁ hp₁ hm₁ hg₁ hatt
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, ⟨Groupoid.inv e⟩⟩
    | @bridge v₂ p₂ hbridge₂ hp₂ hm₂ hg₂ =>
      by_cases hne : v₁ = v₂
      · subst hne
        exact ⟨_, _, .refl, .refl, ⟨C.contractBridgeCongr hbridge₁ hp₁ hbridge₂ hp₂ hm₁⟩⟩
      by_cases hadj : ∃ j, (flagPoint C.data ((p₁ j).1, !(p₁ j).2)).1 = v₂
      · obtain ⟨j, hj⟩ := hadj
        obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ :=
          C.exists_contractionStep_contractBridge_iso_of_fst_flagPoint_eq hrange hne hbridge₁ hp₁
            hm₁ hg₁ hbridge₂ hp₂ hm₂ hg₂ hj
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩
      · obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ := C.exists_contractionStep_contractBridge_iso hne hbridge₁
          hp₁ hm₁ hg₁ hbridge₂ hp₂ hm₂ hg₂ fun k hk ↦ hadj ⟨k, hk⟩
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩

/-- **A contraction step keeps the components connected**: the components of the contracted curve
are components of the original one. -/
theorem ContractionStep.connectedSpace {C C' : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R}
    [∀ i, ConnectedSpace (C.X i)] (h : ContractionStep C C') (i : C'.ι) :
    ConnectedSpace (C'.X i) := by
  -- The contractions are reducible, with components `C.X i.val`.
  cases h with
  | tail => exact inferInstanceAs (ConnectedSpace (C.X i.val))
  | bridge => exact inferInstanceAs (ConnectedSpace (C.X i.val))

/-- **Chains of contraction steps along isomorphisms.** If `C'` is reached from `C` by finitely
many contraction steps and `e : C ⟶ D` is an arrow of curves whose components are connected, then
some `D'` is reached from `D` by finitely many contraction steps, with an arrow `C' ⟶ D'`. -/
theorem exists_reflTransGen_contractionStep_iso
    {C C' D : AuxiliaryMarkedCurve.{u₁, u₂, 0} I n N R} [∀ i, ConnectedSpace (C.X i)]
    [∀ i, ConnectedSpace (D.X i)] (h : Relation.ReflTransGen ContractionStep C C') (e : C ⟶ D) :
    ∃ D', Relation.ReflTransGen ContractionStep D D' ∧ Nonempty (C' ⟶ D') := by
  -- The connectedness of the components goes along the chain, for `ContractionStep.exists_iso`.
  suffices ∃ D', Relation.ReflTransGen ContractionStep D D' ∧ Nonempty (C' ⟶ D') ∧
      (∀ i, ConnectedSpace (C'.X i)) ∧ ∀ i, ConnectedSpace (D'.X i) from
    this.imp fun _ h ↦ ⟨h.1, h.2.1⟩
  induction h with
  | refl => exact ⟨D, .refl, ⟨e⟩, inferInstance, inferInstance⟩
  | tail _ hs ih =>
    obtain ⟨D₁, hD₁, ⟨e₁⟩, _, _⟩ := ih
    obtain ⟨D₂, hD₂, e₂⟩ := hs.exists_iso e₁
    exact ⟨D₂, hD₁.tail hD₂, e₂, hs.connectedSpace, hD₂.connectedSpace⟩

end TauCeti.NodalGluing.AuxiliaryMarkedCurve

end
