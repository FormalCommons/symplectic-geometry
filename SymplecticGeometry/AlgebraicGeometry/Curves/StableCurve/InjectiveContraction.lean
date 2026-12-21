/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Forget.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smoothing
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Compactness
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Reconstruction
import TauCeti.Topology.Constructions.Pi

/-!
# The locus where forgetting marks contracts nothing

For an embedding of labels `e : L' ↪ L` with at least three labels in `L'`, the contraction map
`C.contraction e` of a tree of spheres `C` is injective exactly when it collapses no component,
and this is an open condition on the point of `C` in the space of stable curves.

The contraction is injective exactly when `C.reindex e`, the tree `C` with only the marks of the
labels of `L'`, is already stable (`TreeCurve.injective_contraction_iff_isStable_reindex`). If it
is, the stabilization takes no step and the contraction is the identity
(`TreeCurve.stabilizeAux_of_isStable`). If it is not, some component of `C` has no three labels
of `L'` with pairwise distinct projections onto it, since a component that three labels see has
three special points (`TreeCurve.isStable_reindex_iff_forall_exists_injective_pointToward`), so
the contraction collapses its sphere
(`TreeCurve.isContractedBy_iff_not_exists_injective_pointToward`).

For a stable tree, every component is the median of three labels `t`
(`TreeCurve.exists_median_eq`), and the projections onto it are read off from the normalized
coordinates of the cross ratios with respect to `t`
(`TreeCurve.injective_pointToward_iff_injective_normalizedCoords`). So the contraction is
injective exactly when, for every three distinct labels `t` of `L`, three labels of `L'` have
pairwise distinct normalized coordinates with respect to `t`
(`TreeCurve.injective_contraction_iff_forall_exists_injective_normalizedCoords`). This condition
depends only on the cross ratios, so it does not depend on the stable tree that represents a point
of `Moduli L` (`TreeCurve.injective_contraction_iff_of_crossRatios_eq`), and, the normalized
coordinates being continuous, it defines an open subset of `Moduli L`
(`StableCurve.isOpen_setOfPred_injective_contraction`). The stability of `C.reindex e` does not
depend on the representing tree either, since two stable trees with the same point are isomorphic
(`TreeCurve.isStable_reindex_iff_of_toModuli_eq`), and it is an open condition: through the first
equivalence when at least three labels remain, and never true otherwise
(`StableCurve.isOpen_reindexStableLocus`). The points where it holds form the set
`StableCurve.reindexStableLocus`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.injective_contraction_iff_isStable_reindex`,
  `SymplecticGeometry.StableCurve.TreeCurve.injective_contraction_iff_forall_not_isContractedBy`:
  when at least three labels remain, the contraction of forgetting marks is injective exactly when
  the tree with those marks forgotten is stable, and exactly when it collapses no component.
* `TreeCurve.injective_contraction_iff_forall_exists_injective_normalizedCoords` (in
  `SymplecticGeometry.StableCurve`): for a stable tree, the same condition in terms of its cross
  ratios.
* `SymplecticGeometry.StableCurve.TreeCurve.injective_contraction_iff_of_crossRatios_eq`: stable
  trees with the same cross ratios have injective contractions together.
* `SymplecticGeometry.StableCurve.isOpen_setOfPred_injective_contraction`: the set of points of the
  space of stable curves whose representing trees have injective contractions is open.
* `SymplecticGeometry.StableCurve.TreeCurve.isStable_reindex_iff_of_toModuli_eq`,
  `SymplecticGeometry.StableCurve.isOpen_reindexStableLocus`: the same two facts for the
  stability of the tree with only the remaining marks, for any number of remaining labels.
* `SymplecticGeometry.StableCurve.reindexStableLocus`: the set of points whose stable trees stay
  stable with only the remaining marks, with `mem_reindexStableLocus_iff_exists`: one such tree
  is enough.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Function Set TauCeti NodalGluing

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {L' : Type*} (C : TreeCurve L) (e : L' ↪ L)

/-- **The marks of `L'` keep a tree stable exactly when each component sees three of them.** The
tree `C` with only the marks of the labels in the range of `e` is stable exactly when, onto every
component, three labels of `L'` have marks with pairwise distinct projections. -/
theorem isStable_reindex_iff_forall_exists_injective_pointToward [Fintype L'] :
    (C.reindex e).IsStable ↔
      ∀ v : C.V, ∃ q : Fin 3 ↪ L', Injective fun k ↦ C.pointToward v (e (q k)) :=
  (C.reindex e).isStable_iff_forall_exists_injective_pointToward.trans <| forall_congr' fun v ↦ by
    simp only [pointToward_reindex C e v]

/-- **A tree stable with some of its marks is stable with all of them.** If the tree `C` with only
the marks of the labels in the range of `e` is stable, then `C` is stable. -/
theorem IsStable.of_reindex [Fintype L] [Fintype L'] {C : TreeCurve L} {e : L' ↪ L}
    (h : (C.reindex e).IsStable) : C.IsStable := by
  rw [isStable_reindex_iff_forall_exists_injective_pointToward] at h
  refine isStable_iff_forall_exists_injective_pointToward.2 fun v ↦ ?_
  obtain ⟨q, hq⟩ := h v
  exact ⟨q.trans e, hq⟩

/-- **The contraction is injective exactly when nothing needs to be contracted.** When at least
three labels remain, the contraction map of forgetting the marks outside the range of `e` is
injective exactly when the tree `C` with only the remaining marks is stable. -/
theorem injective_contraction_iff_isStable_reindex [Fintype L'] (hL : 3 ≤ Fintype.card L') :
    Injective (C.contraction e) ↔ (C.reindex e).IsStable :=
  ⟨fun hi ↦ (C.isStable_reindex_iff_forall_exists_injective_pointToward e).2 fun v ↦
      by_contra fun hq ↦ C.not_isContractedBy_of_injective_contraction e hi v
        ((isContractedBy_iff_not_exists_injective_pointToward e hL).2 hq),
    C.injective_contraction_of_isStable_reindex e⟩

/-- **The contraction is injective exactly when it collapses no component.** When at least three
labels remain, the contraction map of forgetting the marks outside the range of `e` is injective
exactly when no component of `C` is contracted by it. -/
theorem injective_contraction_iff_forall_not_isContractedBy [Fintype L']
    (hL : 3 ≤ Fintype.card L') :
    Injective (C.contraction e) ↔ ∀ v : C.V, ¬ C.IsContractedBy e v := by
  rw [injective_contraction_iff_isStable_reindex C e hL,
    isStable_reindex_iff_forall_exists_injective_pointToward]
  simp only [isContractedBy_iff_not_exists_injective_pointToward e hL, not_not]

variable {C}

/-- **The injectivity of the contraction in terms of cross ratios.** For a stable tree `C` and at
least three remaining labels, the contraction map of forgetting the marks outside the range of `e`
is injective exactly when, for every three distinct labels `t` of `L`, three labels of `L'` have
pairwise distinct normalized coordinates with respect to `t` in the cross ratios of `C`. -/
theorem injective_contraction_iff_forall_exists_injective_normalizedCoords [Fintype L]
    [Fintype L'] (hC : C.IsStable) (hL : 3 ≤ Fintype.card L') :
    Injective (C.contraction e) ↔ ∀ t : Fin 3 ↪ L, ∃ q : Fin 3 ↪ L',
      Injective fun k ↦ normalizedCoords C.crossRatios t (e (q k)) := by
  rw [injective_contraction_iff_isStable_reindex C e hL,
    isStable_reindex_iff_forall_exists_injective_pointToward]
  refine ⟨fun h t ↦ ?_, fun h v ↦ ?_⟩
  · simpa only [injective_pointToward_iff_injective_normalizedCoords
      (injective_pointToward_median t)] using h (C.median t)
  · obtain ⟨t, rfl⟩ := exists_median_eq hC v
    simpa only [injective_pointToward_iff_injective_normalizedCoords
      (injective_pointToward_median t)] using h t

/-- **The injectivity of the contraction does not depend on the representing tree.** If two
stable trees `C` and `C'` have the same cross ratios and at least three labels remain, the
contraction map of forgetting the marks outside the range of `e` is injective on `C` exactly when
it is on `C'`. -/
theorem injective_contraction_iff_of_crossRatios_eq [Fintype L] [Fintype L'] {C' : TreeCurve L}
    (hC : C.IsStable) (hC' : C'.IsStable) (h : C.crossRatios = C'.crossRatios)
    (hL : 3 ≤ Fintype.card L') :
    Injective (C.contraction e) ↔ Injective (C'.contraction e) := by
  rw [injective_contraction_iff_forall_exists_injective_normalizedCoords e hC hL,
    injective_contraction_iff_forall_exists_injective_normalizedCoords e hC' hL, h]

/-- **Stability of the remaining marks does not depend on the representing tree.** If two stable
trees `C` and `C'` have the same point in the space of stable curves, `C` with only the marks of
the labels of `L'` is stable exactly when `C'` with them is. The two trees are isomorphic
(`TreeCurve.nonempty_iso_iff_toModuli_eq`), and the isomorphism carries over to the trees with
fewer marks. -/
theorem isStable_reindex_iff_of_toModuli_eq [Fintype L] [Fintype L'] {C' : TreeCurve L}
    (hC : C.IsStable) (hC' : C'.IsStable) (h : C.toModuli hC = C'.toModuli hC') :
    (C.reindex e).IsStable ↔ (C'.reindex e).IsStable :=
  (((nonempty_iso_iff_toModuli_eq hC hC').2 h).some.reindex e).isStable_iff

end TreeCurve

variable {L : Type*} {L' : Type*} [Fintype L] [Fintype L']

/-- **Contracting nothing is an open condition.** For an embedding of labels `e : L' ↪ L` with at
least three labels in `L'`, the set of points `w` of the space of stable curves such that the
contraction map `C.contraction e` is injective for every stable tree `C` with point `w` is open.
By `TreeCurve.injective_contraction_iff_of_crossRatios_eq`, the contraction of one such tree is
injective exactly when that of every such tree is. -/
theorem isOpen_setOfPred_injective_contraction (e : L' ↪ L) (hL : 3 ≤ Fintype.card L') :
    IsOpen {w : Moduli L | ∀ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w →
      Injective (C.contraction e)} := by
  have hopen : IsOpen {w : Moduli L | ∀ t : Fin 3 ↪ L, ∃ q : Fin 3 ↪ L',
      Injective fun k ↦ normalizedCoords (w : (Fin 4 ↪ L) → OnePoint ℂ) t (e (q k))} := by
    simp only [ofPred_forall, ofPred_exists]
    exact isOpen_iInter_of_finite fun t ↦ isOpen_iUnion fun q ↦ isOpen_setOf_injective.preimage
      (continuous_pi fun k ↦ (continuous_apply _).comp
        ((continuous_normalizedCoords t).comp continuous_subtypeVal))
  convert hopen using 1
  ext w
  simp only [mem_ofPred_eq]
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  refine ⟨fun h ↦ ?_, fun h C' hC' hC'w ↦ ?_⟩
  · rw [TreeCurve.coe_toModuli,
      ← TreeCurve.injective_contraction_iff_forall_exists_injective_normalizedCoords e hC hL]
    exact h C hC rfl
  · rwa [TreeCurve.injective_contraction_iff_forall_exists_injective_normalizedCoords e hC' hL,
      ← TreeCurve.coe_toModuli C' hC', hC'w]

/-- **The locus where forgetting marks keeps stability.** For an embedding of labels
`e : L' ↪ L`, the set of points `w` of the space of stable curves such that `C.reindex e`, the
tree `C` with only the marks of the labels of `L'`, is stable for every stable tree `C` with
point `w`. -/
def reindexStableLocus (e : L' ↪ L) : Set (Moduli L) :=
  {w | ∀ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w → (C.reindex e).IsStable}

theorem reindexStableLocus_def (e : L' ↪ L) : reindexStableLocus e =
    {w | ∀ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w → (C.reindex e).IsStable} :=
  (rfl)

theorem mem_reindexStableLocus_iff {e : L' ↪ L} {w : Moduli L} :
    w ∈ reindexStableLocus e ↔
      ∀ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w → (C.reindex e).IsStable := by
  rw [reindexStableLocus_def, mem_ofPred_eq]

/-- **The point of a stable tree lies in the locus exactly when the tree stays stable.** For a
stable tree `C`, its point lies in `reindexStableLocus e` exactly when `C.reindex e` is stable:
by `TreeCurve.isStable_reindex_iff_of_toModuli_eq`, the other stable trees with the same point
follow. -/
@[simp]
theorem TreeCurve.toModuli_mem_reindexStableLocus_iff {e : L' ↪ L} {C : TreeCurve L}
    (hC : C.IsStable) : C.toModuli hC ∈ reindexStableLocus e ↔ (C.reindex e).IsStable :=
  ⟨fun h ↦ mem_reindexStableLocus_iff.1 h C hC rfl, fun h ↦ mem_reindexStableLocus_iff.2
    fun _ hC' hC'w ↦ (isStable_reindex_iff_of_toModuli_eq e hC hC' hC'w.symm).1 h⟩

/-- **A point lies in the locus exactly when some stable tree of it stays stable.** A point `w`
lies in `reindexStableLocus e` exactly when `C.reindex e` is stable for some stable tree `C` with
point `w`. -/
theorem mem_reindexStableLocus_iff_exists {e : L' ↪ L} {w : Moduli L} :
    w ∈ reindexStableLocus e ↔
      ∃ (C : TreeCurve L) (hC : C.IsStable), C.toModuli hC = w ∧ (C.reindex e).IsStable := by
  refine ⟨fun h ↦ ?_, fun ⟨C, hC, hCw, h⟩ ↦
    hCw ▸ (TreeCurve.toModuli_mem_reindexStableLocus_iff hC).2 h⟩
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  exact ⟨C, hC, rfl, (TreeCurve.toModuli_mem_reindexStableLocus_iff hC).1 h⟩

/-- **Keeping fewer marks stable is a stronger condition.** For embeddings of labels
`e' : L'' ↪ L'` and `e : L' ↪ L`, a point whose stable trees stay stable with only the marks of
the labels of `L''` has stable trees that stay stable with only the marks of the labels of `L'`. -/
theorem reindexStableLocus_trans_subset {L'' : Type*} [Fintype L''] (e' : L'' ↪ L')
    (e : L' ↪ L) : reindexStableLocus (e'.trans e) ⊆ reindexStableLocus e := fun _ hw ↦
  mem_reindexStableLocus_iff.2 fun C hC hCw ↦ TreeCurve.IsStable.of_reindex (e := e') <| by
    simpa only [TreeCurve.reindex_reindex] using mem_reindexStableLocus_iff.1 hw C hC hCw

/-- **The locus is empty when fewer than three labels remain.** If `L'` has fewer than three
labels, no stable tree stays stable with only the marks of the labels of `L'`. -/
theorem reindexStableLocus_eq_empty (e : L' ↪ L) (hL : Fintype.card L' < 3) :
    reindexStableLocus e = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw ↦ hL.not_ge ?_
  obtain ⟨C, hC, rfl⟩ := TreeCurve.exists_toModuli_eq w
  exact TreeCurve.three_le_card_of_isStable _
    ((TreeCurve.toModuli_mem_reindexStableLocus_iff hC).1 hw)

/-- **Keeping some marks stable is an open condition.** For an embedding of labels `e : L' ↪ L`,
the set `reindexStableLocus e` of points of the space of stable curves whose stable trees stay
stable with only the marks of the labels of `L'` is open. When fewer than three labels remain it
is empty. -/
theorem isOpen_reindexStableLocus (e : L' ↪ L) : IsOpen (reindexStableLocus e) := by
  by_cases hL : 3 ≤ Fintype.card L'
  · rw [reindexStableLocus_def]
    simpa only [TreeCurve.injective_contraction_iff_isStable_reindex _ e hL] using
      isOpen_setOfPred_injective_contraction e hL
  · rw [reindexStableLocus_eq_empty e (not_le.1 hL)]
    exact isOpen_empty

end SymplecticGeometry.StableCurve

end
