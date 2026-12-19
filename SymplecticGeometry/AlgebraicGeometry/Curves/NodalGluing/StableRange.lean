/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Basic
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.DualGraph
import SymplecticGeometry.AlgebraicGeometry.Curves.DualGraph.Closed
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.DualGraph

/-!
# Two contractible components of a curve in the stable range

Take a connected marked nodal curve given by flag-pair data `d` and a marking `m`, with genus
labels `g` on its components, whose dual graph is in the stable range `2pₐ - 2 + n > 0`. A tail of
genus label zero carrying at most one mark, and a bridge of genus label zero carrying no mark,
have nonpositive log-canonical degree. Two such components that carry both branches of every node
meeting them would be the whole curve, whose log-canonical degrees add up to `2pₐ - 2 + n`. So:

* two different tails of genus label zero, each carrying at most one mark, are not attached to
  each other;
* two different bridges of genus label zero carrying no mark are not joined by two nodes.

These are the two cases of the diamond of contraction steps that cannot occur in the stable range.

## Main results

* `TauCeti.NodalGluing.logCanonicalDegree_dualGraph_add_logCanonicalDegree_dualGraph`: if the
  nodes meeting two different components `v₁` and `v₂` have both branches on `v₁` or `v₂`, the
  log-canonical degrees of `v₁` and `v₂` in the dual graph add up to `2pₐ - 2 + n`.
* `TauCeti.NodalGluing.fst_flagPoint_ne_of_tail_of_tail`: in the stable range, a tail of genus
  label zero carrying at most one mark is not attached to another such tail.
* `TauCeti.NodalGluing.exists_fst_flagPoint_ne_of_bridge_of_bridge`: in the stable range, a
  bridge of genus label zero carrying no mark is not joined to another such bridge by both of its
  nodes.

The last two adapt, from dual graphs to curves, the private lemmas
`false_of_forall_endpoint_mem_pair` and `bridgeNeighbor_rev_ne_of_bridgeNeighbor_eq` of Tau Ceti's
`DualGraph/Stabilization.lean`, and their use in the case of two tails of
`exists_iso_contractTail_contractTail` there.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], §9.3.
* [F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks
  `M_{g,n}`*, Math. Scand. 52 (1983), 161–199][Knudsen1983], §2, for the stabilization of pointed
  curves, as cited in Tau Ceti's `DualGraph/Stabilization.lean`.
-/

public section

namespace TauCeti.NodalGluing

universe u

variable {ι Flag : Type u} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, ConnectedSpace (X i)] {d : FlagPairData ι Flag X} [ConnectedSpace (GluedCurve d)]
  [Fintype ι] [DecidableEq ι] [Fintype Flag] [DecidableEq Flag] {L : Type*} [Fintype L]
  (g : ι → ℕ) (m : Marking d L) {v₁ v₂ : ι}

/-- **Two components closed under the nodes make up the whole curve.** If every node with a
branch on `v₁` or `v₂` has its other branch on `v₁` or `v₂`, then, for `v₁ ≠ v₂`, the
log-canonical degrees of `v₁` and `v₂` in the dual graph add up to `2pₐ - 2 + n`. -/
theorem logCanonicalDegree_dualGraph_add_logCanonicalDegree_dualGraph (hne : v₁ ≠ v₂)
    (h : ∀ p : Flag × Bool, (flagPoint d p).1 = v₁ ∨ (flagPoint d p).1 = v₂ →
      (flagPoint d (p.1, !p.2)).1 = v₁ ∨ (flagPoint d (p.1, !p.2)).1 = v₂) :
    (dualGraph g m).logCanonicalDegree v₁ + (dualGraph g m).logCanonicalDegree v₂ =
      2 * (dualGraph g m).arithmeticGenus - 2 + Fintype.card L := by
  refine DualGraph.logCanonicalDegree_add_logCanonicalDegree_of_forall_endpoint_rev hne
    fun f k hk ↦ ?_
  have hrev : finTwoEquiv k.rev = !finTwoEquiv k := by fin_cases k <;> rfl
  rw [← fst_flagPoint_finTwoEquiv g m] at hk ⊢
  rw [hrev]
  exact h _ hk

/-- **Two tails are not attached to each other in the stable range.** Let `v₁ ≠ v₂` be tails of
genus label zero, each carrying at most one mark. If the dual graph is in the stable range
`2pₐ - 2 + n > 0`, the other branch of the node of the flag point `hv₁.flag` on `v₁`, where the
tail `v₁` is attached, does not lie on `v₂`. -/
theorem fst_flagPoint_ne_of_tail_of_tail
    (hrange : 0 < 2 * ((dualGraph g m).arithmeticGenus : ℤ) - 2 + Fintype.card L)
    (hne : v₁ ≠ v₂) (hv₁ : m.IsContractibleTail v₁) (hg₁ : g v₁ = 0)
    (hv₂ : m.IsContractibleTail v₂) (hg₂ : g v₂ = 0) :
    (flagPoint d (hv₁.flag.1, !hv₁.flag.2)).1 ≠ v₂ := by
  intro hatt
  have htail₁ := hv₁.flagPoint_fst_eq_iff
  have htail₂ := hv₂.flagPoint_fst_eq_iff
  have hsum := logCanonicalDegree_dualGraph_add_logCanonicalDegree_dualGraph g m hne fun p hp ↦ by
    rcases hp with hp | hp
    · obtain rfl := (htail₁ p).mp hp
      exact .inr hatt
    · obtain rfl := (htail₂ p).mp hp
      rw [← (htail₂ _).mp hatt]
      exact .inl ((htail₁ _).mpr (by simp))
  obtain ⟨h₁, hn₁⟩ := (isRationalTail_dualGraph_and_numMarkings_le_one_iff g m).mpr ⟨hg₁, hv₁⟩
  obtain ⟨h₂, hn₂⟩ := (isRationalTail_dualGraph_and_numMarkings_le_one_iff g m).mpr ⟨hg₂, hv₂⟩
  have := h₁.logCanonicalDegree_eq
  have := h₂.logCanonicalDegree_eq
  omega

/-- **Two bridges are not joined by two nodes in the stable range.** Let `v₁ ≠ v₂` be bridges of
genus label zero carrying no mark. If the dual graph is in the stable range `2pₐ - 2 + n > 0`, some
flag point `q` on `v₁` has the other branch `(q.1, !q.2)` of its node off `v₂`. -/
theorem exists_fst_flagPoint_ne_of_bridge_of_bridge
    (hrange : 0 < 2 * ((dualGraph g m).arithmeticGenus : ℤ) - 2 + Fintype.card L)
    (hne : v₁ ≠ v₂) (hv₁ : m.IsUnmarkedBridge v₁) (hg₁ : g v₁ = 0)
    (hv₂ : m.IsUnmarkedBridge v₂) (hg₂ : g v₂ = 0) :
    ∃ q, (flagPoint d q).1 = v₁ ∧ (flagPoint d (q.1, !q.2)).1 ≠ v₂ := by
  by_contra! hatt
  have hbridge₁ := hv₁.flagPoint_fst_eq_iff
  have hbridge₂ := hv₂.flagPoint_fst_eq_iff
  have hp := hv₁.fst_flags_zero_ne_fst_flags_one
  set p := hv₁.flags
  have hatt' (k : Fin 2) : (flagPoint d ((p k).1, !(p k).2)).1 = v₂ :=
    hatt _ ((hbridge₁ _).mpr (by fin_cases k <;> simp))
  -- The other branches of the two nodes at `v₁` are two different flag points on `v₂`, so they
  -- are all the flag points on `v₂`.
  have hother (x : Flag × Bool) (hx : (flagPoint d x).1 = v₂) :
      ∃ k, x = ((p k).1, !(p k).2) := by
    have h0 := (hbridge₂ _).mp (hatt' 0)
    have h1 := (hbridge₂ _).mp (hatt' 1)
    rcases (hbridge₂ x).mp hx with rfl | rfl <;> rcases h0 with h0 | h0 <;>
      rcases h1 with h1 | h1 <;>
      first
        | exact ⟨0, h0.symm⟩
        | exact ⟨1, h1.symm⟩
        | exact absurd (congrArg Prod.fst (h0.trans h1.symm)) hp
  have hsum := logCanonicalDegree_dualGraph_add_logCanonicalDegree_dualGraph g m hne fun x hx ↦ by
    rcases hx with hx | hx
    · exact .inr (hatt x hx)
    · obtain ⟨k, rfl⟩ := hother x hx
      exact .inl ((hbridge₁ _).mpr (by fin_cases k <;> simp))
  obtain ⟨h₁, hm₁⟩ :=
    (isRationalBridge_dualGraph_and_forall_marking_ne_iff g m).mpr ⟨hg₁, hv₁⟩
  obtain ⟨h₂, hm₂⟩ :=
    (isRationalBridge_dualGraph_and_forall_marking_ne_iff g m).mpr ⟨hg₂, hv₂⟩
  have h₁ := h₁.logCanonicalDegree_eq
  have h₂ := h₂.logCanonicalDegree_eq
  simp [DualGraph.numMarkings_def, hm₁, hm₂] at h₁ h₂
  omega

end TauCeti.NodalGluing

end
