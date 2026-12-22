/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Contraction
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph

/-!
# Rational tails and bridges of the dual graph of a marked nodal curve

Tau Ceti's `NodalGluing/DualGraph.lean` attaches to a marked nodal curve, with genus labels on its
components, a dual graph `TauCeti.NodalGluing.dualGraph`. This file translates the rational tails
and rational bridges of that graph, which Tau Ceti's `DualGraph/Contraction.lean` contracts in a
stabilization step, into conditions on the flag points and marks of the curve.

## Main results

* `TauCeti.NodalGluing.arithmeticGenus_dualGraph_eq`: the arithmetic genus of the dual graph does
  not depend on the marks of the curve.
* `TauCeti.NodalGluing.valence_dualGraph_eq_ncard`: the valence of a component in the dual graph
  is the number of flag points on it.
* `TauCeti.NodalGluing.isRationalTail_dualGraph_iff`,
  `TauCeti.NodalGluing.isRationalBridge_dualGraph_iff`: a component is a rational tail, or a
  rational bridge, of the dual graph exactly when its genus label is zero and it carries one flag
  point, or two flag points of two different nodes.
* `TauCeti.NodalGluing.isRationalTail_dualGraph_and_numMarkings_le_one_iff`,
  `TauCeti.NodalGluing.isRationalBridge_dualGraph_and_forall_marking_ne_iff`: with the conditions
  on markings, these are `TauCeti.NodalGluing.Marking.IsContractibleTail` and
  `TauCeti.NodalGluing.Marking.IsUnmarkedBridge` on a component of genus label zero.
* `TauCeti.NodalGluing.stabilizationStep_dualGraph_contractTail`,
  `TauCeti.NodalGluing.stabilizationStep_dualGraph_contractBridge`: contracting such a tail or
  bridge of the dual graph is a `TauCeti.DualGraph.StabilizationStep`.
* `TauCeti.NodalGluing.Marking.IsContractibleTail.encard_specialPoints_le_two`,
  `TauCeti.NodalGluing.Marking.IsUnmarkedBridge.encard_specialPoints_le_two`: such a tail or
  bridge has at most two special points, by Tau Ceti's
  `TauCeti.NodalGluing.Marking.encard_specialPoints_le_degree_add` and
  `TauCeti.NodalGluing.Marking.encard_specialPoints_le_degree`, which bound the special points of
  a component by its degree in the Serre graph of the curve.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
-/

public section

namespace TauCeti.NodalGluing

section DualGraph

universe u

variable {ι Flag : Type u} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ConnectedSpace (X i)] {d : FlagPairData ι Flag X} [ConnectedSpace (GluedCurve d)]
  [Fintype ι] [DecidableEq ι] [Fintype Flag] [DecidableEq Flag] {L : Type*}
  (g : ι → ℕ) (m : Marking d L) {v : ι}

/-- **The arithmetic genus of the dual graph does not depend on the marks**: it is computed from
the components, their genera and the flag pairs only, so any two markings of the same nodal curve,
with any labels, give dual graphs of the same arithmetic genus. -/
theorem arithmeticGenus_dualGraph_eq {L' : Type*} (m' : Marking d L') :
    (dualGraph g m).arithmeticGenus = (dualGraph g m').arithmeticGenus := by
  simp only [DualGraph.arithmeticGenus_def, DualGraph.firstBetti_def]

/-- The valence of a component in the dual graph is the number of flag points on it. -/
theorem valence_dualGraph_eq_ncard (v : ι) :
    (dualGraph g m).valence v = {q | (flagPoint d q).1 = v}.ncard := by
  rw [valence_dualGraph, flagPointSet_eq_range,
    Set.ncard_preimage_sigmaMk_range (flagPoint_injective d).injOn]

/-- A component has valence one in the dual graph exactly when it carries a single flag point,
that is, when it is a tail. -/
theorem valence_dualGraph_eq_one_iff :
    (dualGraph g m).valence v = 1 ↔ ∃ p₀, ∀ p, (flagPoint d p).1 = v ↔ p = p₀ := by
  simp [valence_dualGraph_eq_ncard, Set.ncard_eq_one, Set.ext_iff]

/-- A component has valence two and carries no loop in the dual graph exactly when it carries
exactly two flag points, of two different nodes, that is, when it is a bridge. -/
theorem valence_dualGraph_eq_two_and_forall_endpoint_one_ne_iff :
    ((dualGraph g m).valence v = 2 ∧
        ∀ f, (dualGraph g m).endpoint f 0 = v → (dualGraph g m).endpoint f 1 ≠ v) ↔
      ∃ p : Fin 2 → Flag × Bool,
        (∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) ∧ (p 0).1 ≠ (p 1).1 := by
  refine ⟨fun ⟨h2, hloop⟩ ↦ ?_, fun ⟨p, hbridge, hp⟩ ↦
    ⟨valence_dualGraph_of_bridge g m hbridge hp, forall_endpoint_one_ne_of_bridge g m hbridge hp⟩⟩
  obtain ⟨a, b, hab, hs⟩ := Set.ncard_eq_two.mp ((valence_dualGraph_eq_ncard g m v).symm.trans h2)
  have hq (q : Flag × Bool) : (flagPoint d q).1 = v ↔ q = a ∨ q = b := by
    simpa using Set.ext_iff.mp hs q
  refine ⟨![a, b], by simpa using hq, fun hf ↦ ?_⟩
  -- Two flag points of one node on `v` are its two branches, which would make it a loop.
  obtain ⟨f, x⟩ := a
  obtain ⟨f', y⟩ := b
  obtain rfl : f = f' := hf
  have hx := (hq (f, x)).mpr (.inl rfl)
  have hy := (hq (f, y)).mpr (.inr rfl)
  refine hloop f ?_ ?_ <;> cases x <;> cases y <;>
    simp_all [fstPoint_def, sndPoint_def]

/-- A component is a rational tail of the dual graph exactly when its genus label is zero and it
is a tail, carrying a single flag point. -/
theorem isRationalTail_dualGraph_iff :
    (dualGraph g m).IsRationalTail v ↔ g v = 0 ∧ ∃ p₀, ∀ p, (flagPoint d p).1 = v ↔ p = p₀ := by
  rw [DualGraph.isRationalTail_iff, genus_dualGraph, valence_dualGraph_eq_one_iff]

/-- A component is a rational bridge of the dual graph exactly when its genus label is zero and it
is a bridge, carrying exactly two flag points, of two different nodes. -/
theorem isRationalBridge_dualGraph_iff :
    (dualGraph g m).IsRationalBridge v ↔ g v = 0 ∧ ∃ p : Fin 2 → Flag × Bool,
      (∀ q, (flagPoint d q).1 = v ↔ q = p 0 ∨ q = p 1) ∧ (p 0).1 ≠ (p 1).1 := by
  rw [DualGraph.isRationalBridge_iff, genus_dualGraph,
    ← valence_dualGraph_eq_two_and_forall_endpoint_one_ne_iff]

/-- A component carries at most one marking of the dual graph exactly when it carries at most one
mark. -/
theorem numMarkings_dualGraph_le_one_iff [Fintype L] :
    (dualGraph g m).numMarkings v ≤ 1 ↔ {l | (m.point l).1 = v}.Subsingleton := by
  simp [DualGraph.numMarkings_def, Finset.card_le_one, Set.Subsingleton]

/-- A component is a rational tail of the dual graph with at most one marking exactly when its
genus label is zero and it is a tail with at most one mark. -/
theorem isRationalTail_dualGraph_and_numMarkings_le_one_iff [Fintype L] :
    ((dualGraph g m).IsRationalTail v ∧ (dualGraph g m).numMarkings v ≤ 1) ↔
      g v = 0 ∧ m.IsContractibleTail v := by
  rw [isRationalTail_dualGraph_iff, numMarkings_dualGraph_le_one_iff,
    Marking.isContractibleTail_iff, and_assoc]

/-- A component is a rational bridge of the dual graph carrying no marking exactly when its genus
label is zero and it is an unmarked bridge. -/
theorem isRationalBridge_dualGraph_and_forall_marking_ne_iff :
    ((dualGraph g m).IsRationalBridge v ∧ ∀ l, (dualGraph g m).marking l ≠ v) ↔
      g v = 0 ∧ m.IsUnmarkedBridge v := by
  rw [isRationalBridge_dualGraph_iff, Marking.isUnmarkedBridge_iff, and_assoc]

/-- **Contracting a tail of genus label zero is a stabilization step of the dual graph**, when the
tail carries at most one mark. -/
theorem stabilizationStep_dualGraph_contractTail [Fintype L] (hv : m.IsContractibleTail v)
    (hg : g v = 0) :
    (dualGraph g m).StabilizationStep
      ((dualGraph g m).contractTail (valence_dualGraph_of_tail g m hv.flagPoint_fst_eq_iff)) :=
  .contractTail _ ((isRationalTail_dualGraph_and_numMarkings_le_one_iff g m).mpr ⟨hg, hv⟩).1
    ((isRationalTail_dualGraph_and_numMarkings_le_one_iff g m).mpr ⟨hg, hv⟩).2

/-- **Contracting a bridge of genus label zero is a stabilization step of the dual graph**, when
the bridge carries no mark. -/
theorem stabilizationStep_dualGraph_contractBridge [Fintype L] (hv : m.IsUnmarkedBridge v)
    (hg : g v = 0) :
    (dualGraph g m).StabilizationStep
      ((dualGraph g m).contractBridge
        (valence_dualGraph_of_bridge g m hv.flagPoint_fst_eq_iff hv.fst_flags_zero_ne_fst_flags_one)
        (forall_endpoint_one_ne_of_bridge g m hv.flagPoint_fst_eq_iff
          hv.fst_flags_zero_ne_fst_flags_one) hv.point_fst_ne) :=
  .contractBridge _ ((isRationalBridge_dualGraph_and_forall_marking_ne_iff g m).mpr ⟨hg, hv⟩).1
    hv.point_fst_ne

end DualGraph

/-! ### Special points of tails and bridges -/

section SpecialPoints

variable {ι Flag : Type*} {X : ι → Type*} {d : FlagPairData ι Flag X} {L : Type*}
  {m : Marking d L} {v : ι}

/-- A tail with at most one mark has at most two special points: its flag point and its mark. -/
theorem Marking.IsContractibleTail.encard_specialPoints_le_two (h : m.IsContractibleTail v) :
    (m.specialPoints v).encard ≤ 2 := by
  have hflag : {p : Flag × Bool | (flagPoint d p).1 = v} = {h.flag} :=
    Set.ext h.flagPoint_fst_eq_iff
  refine (m.encard_specialPoints_le_degree_add v).trans ?_
  rw [serreGraph_degree, hflag, Set.encard_singleton, ← one_add_one_eq_two]
  exact add_le_add_right (Set.encard_le_one_iff_subsingleton.2 h.subsingleton_marks) 1

/-- An unmarked bridge has at most two special points: its two flag points. -/
theorem Marking.IsUnmarkedBridge.encard_specialPoints_le_two (h : m.IsUnmarkedBridge v) :
    (m.specialPoints v).encard ≤ 2 := by
  have hflag : {q : Flag × Bool | (flagPoint d q).1 = v} = {h.flags 0, h.flags 1} :=
    Set.ext h.flagPoint_fst_eq_iff
  refine (Marking.encard_specialPoints_le_degree h.point_fst_ne).trans ?_
  rw [serreGraph_degree, hflag]
  exact (Set.encard_insert_le _ _).trans (by simp [one_add_one_eq_two])

end SpecialPoints

end TauCeti.NodalGluing

end
