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

* the same component: both steps contract it at the flag points that its predicate chooses, so
  they reach the same curve, and no component is both a tail and a bridge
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

The proof of the diamond follows the case split of Tau Ceti's
`TauCeti.DualGraph.LabelledStabilizationStep.exists_reflGen_iso` (`DualGraph/Stabilization.lean`),
which proves the same for labelled dual graphs, with the cases on curves in place of those on
graphs.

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

universe u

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
  | @tail v₁ hv₁ hg₁ =>
    have htail₁ := hv₁.flagPoint_fst_eq_iff
    have hm₁ := hv₁.subsingleton_marks
    cases h₂ with
    | @tail v₂ hv₂ hg₂ =>
      have htail₂ := hv₂.flagPoint_fst_eq_iff
      have hm₂ := hv₂.subsingleton_marks
      by_cases hne : v₁ = v₂
      · subst hne
        exact ⟨_, _, .refl, .refl, ⟨𝟙 _⟩⟩
      have hatt := fst_flagPoint_ne_of_tail_of_tail _ C.marking hrange hne htail₁ hm₁ hg₁ htail₂
        hm₂ hg₂
      obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ := C.exists_contractionStep_contractTail_iso htail₁ hm₁ htail₂
        hm₂ hne ((fst_ne_fst_iff_of_tail_of_tail htail₁ htail₂ hne).mpr hatt) hg₁ hg₂
      exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩
    | @bridge v₂ hv₂ hg₂ =>
      have hbridge₂ := hv₂.flagPoint_fst_eq_iff
      have hp₂ := hv₂.fst_flags_zero_ne_fst_flags_one
      have hm₂ := hv₂.point_fst_ne
      by_cases hatt : (flagPoint C.data (hv₁.flag.1, !hv₁.flag.2)).1 = v₂
      · obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ := C.exists_contractionStep_iso_of_tail_of_bridge htail₁ hm₁
          hg₁ hbridge₂ hp₂ hm₂ hg₂ hatt
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩
      · obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ := C.exists_iso_contractTail_contractBridge_of_ne htail₁ hm₁
          hg₁ hbridge₂ hp₂ hm₂ hg₂ hatt
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩
  | @bridge v₁ hv₁ hg₁ =>
    have hbridge₁ := hv₁.flagPoint_fst_eq_iff
    have hp₁ := hv₁.fst_flags_zero_ne_fst_flags_one
    have hm₁ := hv₁.point_fst_ne
    cases h₂ with
    | @tail v₂ hv₂ hg₂ =>
      have htail₂ := hv₂.flagPoint_fst_eq_iff
      have hm₂ := hv₂.subsingleton_marks
      by_cases hatt : (flagPoint C.data (hv₂.flag.1, !hv₂.flag.2)).1 = v₁
      · obtain ⟨D₂, D₁, hD₂, hD₁, ⟨e⟩⟩ := C.exists_contractionStep_iso_of_tail_of_bridge htail₂
          hm₂ hg₂ hbridge₁ hp₁ hm₁ hg₁ hatt
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, ⟨Groupoid.inv e⟩⟩
      · obtain ⟨D₂, D₁, hD₂, hD₁, ⟨e⟩⟩ := C.exists_iso_contractTail_contractBridge_of_ne htail₂
          hm₂ hg₂ hbridge₁ hp₁ hm₁ hg₁ hatt
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, ⟨Groupoid.inv e⟩⟩
    | @bridge v₂ hv₂ hg₂ =>
      have hbridge₂ := hv₂.flagPoint_fst_eq_iff
      have hp₂ := hv₂.fst_flags_zero_ne_fst_flags_one
      have hm₂ := hv₂.point_fst_ne
      by_cases hne : v₁ = v₂
      · subst hne
        exact ⟨_, _, .refl, .refl, ⟨𝟙 _⟩⟩
      by_cases hadj : ∃ j, (flagPoint C.data ((hv₁.flags j).1, !(hv₁.flags j).2)).1 = v₂
      · obtain ⟨j, hj⟩ := hadj
        obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ :=
          C.exists_contractionStep_contractBridge_iso_of_fst_flagPoint_eq hrange hne hbridge₁ hp₁
            hm₁ hg₁ hbridge₂ hp₂ hm₂ hg₂ hj
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩
      · obtain ⟨D₁, D₂, hD₁, hD₂, e⟩ := C.exists_contractionStep_contractBridge_iso hne hbridge₁
          hp₁ hm₁ hg₁ hbridge₂ hp₂ hm₂ hg₂ fun k hk ↦ hadj ⟨k, hk⟩
        exact ⟨D₁, D₂, .single hD₁, .single hD₂, e⟩

end TauCeti.NodalGluing.AuxiliaryMarkedCurve

end
