/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Gradient.CornerModel.Basic

/-!
# The gluing through several boxes: the limits of the entrance and exit points of a chain

Let `c : Chains M (n + 1)` be a chain of `SymplecticGeometry.BoxChainData` that follows the
negative gradient flow `φ` between its boxes (`SymplecticGeometry.BoxChainData.FollowsFlow`),
whose pieces of nonzero box parameter are orbit segments of `φ` (as for pieces of their boxes,
`SymplecticGeometry.BoxChainData.exists_negGradientFlow_fst_eq_snd_of_mem_segmentPieces`), and
whose pieces of box parameter `0` enter in the stable set and leave in the unstable set of the
critical point `D.c (i + 1)` of their box `i`. Between two boxes of parameter `0`, every entrance
and exit point of the chain is then on one orbit of `φ`. This file says, box by box, in the stable
set and in the unstable set of which point each of them lies: the critical point of the nearest
box of parameter `0` after it, or before it, and the ends `xs'` and `ye'` of the chain where there
is no such box. Here `bs` and `be` say whether the chain is broken at its first and at its last
box, and `xs' = cond bs (D.c 1) xs` and `ye' = cond be (D.c (n + 1)) ye`, as in
`SymplecticGeometry.BoxChainData.chainLevelPoints_mem_brokenTrajectorySpace_of_mem_pieceChains`.

## Main results

* `SymplecticGeometry.BoxChainData.exit_mem_iff_entrance_mem`: for boxes `i < j` with no box of
  parameter `0` strictly between them, the exit point of box `i` and the entrance point of box `j`
  lie in the same invariant sets of the flow.
* `SymplecticGeometry.BoxChainData.exit_mem_stableSet_of_lt`,
  `SymplecticGeometry.BoxChainData.entrance_mem_stableSet_of_le` and
  `SymplecticGeometry.BoxChainData.fst_mem_stableSet`: an exit point, an entrance point and
  the first point of the chain lie in the stable set of the critical point of the first box of
  parameter `0` that they have not yet passed;
  `SymplecticGeometry.BoxChainData.exit_mem_stableSet_last`,
  `SymplecticGeometry.BoxChainData.entrance_mem_stableSet_last` and
  `SymplecticGeometry.BoxChainData.fst_mem_stableSet_last`: in that of the last end
  `ye' = cond be (D.c (n + 1)) ye` if there is no such box.
* `SymplecticGeometry.BoxChainData.entrance_mem_unstableSet_of_lt` and
  `SymplecticGeometry.BoxChainData.exit_mem_unstableSet_of_le`: an entrance and an exit point lie
  in the unstable set of the critical point of the last box of parameter `0` that they have passed;
  `SymplecticGeometry.BoxChainData.entrance_mem_unstableSet_first` and
  `SymplecticGeometry.BoxChainData.exit_mem_unstableSet_first`: in that of the first end
  `xs' = cond bs (D.c 1) xs` if there is no such box.

The boxes of parameter `0` around a point are given by hypotheses: a box `i` with `c.2.1 i = 0`,
and `c.2.1 l ≠ 0` for every box `l` in between.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 3.
* [K. Wehrheim, *Smooth structures on Morse trajectory spaces, featuring finite ends and
  associative gluing*][Wehrheim2012], §2.
-/

public section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)}
  {f : M → ℝ}

namespace BoxChainData

variable {hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 f} {D : BoxChainData g hf} {n : ℕ}

/-- If each `Φ j` reads the negative gradient flow forward in box `j`, then each piece of a chain
that is a piece of its box, of box time `t ≥ 0`, runs along one orbit of the flow. -/
theorem exists_negGradientFlow_fst_eq_snd_of_mem_segmentPieces
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] (hΦ : D.ReadsFlow)
    {c : Chains M n}
    (hseg : ∀ i : Fin n, c.2.1 i ≠ 0 → ∃ (γ' : (D.B i).unstable → (D.B i).stable)
      (X : Set ((D.B i).stable × (D.B i).unstable)) (t : ℝ), 0 ≤ t ∧
        c.2.2 i ∈ D.segmentPieces i γ' X t)
    (i : Fin n) (hi : c.2.1 i ≠ 0) :
    ∃ t, negGradientFlow g hf t (c.2.2 i).1 = (c.2.2 i).2 := by
  obtain ⟨_, _, t, ht, hq⟩ := hseg i hi
  exact ⟨t, (D.snd_eq_negGradientFlow_fst_of_mem_segmentPieces hΦ ht hq).symm⟩

section Invariant

variable {c : Chains M (n + 1)} {S : Set M}

/-- The first point of a chain that follows the flow and its entrance point into box `0` lie in
the same invariant sets of the flow. -/
theorem FollowsFlow.entrance_zero_mem_iff (hc : D.FollowsFlow c)
    (hS : IsInvariant (negGradientFlow g hf) S) : (c.2.2 0).1 ∈ S ↔ c.1 ∈ S := by
  rw [hc.entrance_zero, hS.flow_apply_mem_iff]

/-- The entrance and the exit point of a piece that runs along one orbit of the flow lie in the
same invariant sets of the flow. -/
theorem exit_mem_iff_entrance_mem_of_ne_zero {c : Chains M n}
    (hflow : ∀ i : Fin n, c.2.1 i ≠ 0 → ∃ t, negGradientFlow g hf t (c.2.2 i).1 = (c.2.2 i).2)
    (hS : IsInvariant (negGradientFlow g hf) S) {i : Fin n} (hi : c.2.1 i ≠ 0) :
    (c.2.2 i).2 ∈ S ↔ (c.2.2 i).1 ∈ S := by
  obtain ⟨t, ht⟩ := hflow i hi
  rw [← ht, hS.flow_apply_mem_iff]

/-- **Between two boxes of parameter `0`, a chain runs along one orbit.** For a chain that follows
the flow and whose pieces of nonzero parameter run along orbits of the flow, if no box strictly
between the boxes `i < j` has parameter `0`, then the exit point of box `i` and the entrance point
of box `j` lie in the same invariant sets of the flow. -/
theorem exit_mem_iff_entrance_mem (hc : D.FollowsFlow c)
    (hflow : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 →
      ∃ t, negGradientFlow g hf t (c.2.2 i).1 = (c.2.2 i).2)
    (hS : IsInvariant (negGradientFlow g hf) S) {i j : Fin (n + 1)} (hij : i < j)
    (hne : ∀ l, i < l → l < j → c.2.1 l ≠ 0) : (c.2.2 i).2 ∈ S ↔ (c.2.2 j).1 ∈ S := by
  induction j using Fin.induction with
  | zero => exact absurd hij (Fin.not_lt_zero i)
  | succ j ih =>
    rw [hc.entrance_succ, hS.flow_apply_mem_iff]
    rcases (Fin.le_castSucc_iff.2 hij).eq_or_lt with rfl | hij'
    · rfl
    · rw [ih hij' fun l hil hlj ↦ hne l hil (hlj.trans Fin.castSucc_lt_succ),
        exit_mem_iff_entrance_mem_of_ne_zero hflow hS
          (hne _ hij' Fin.castSucc_lt_succ)]

end Invariant

variable {c : Chains M (n + 1)}
  (hc : D.FollowsFlow c)
  (hflow : ∀ i : Fin (n + 1), c.2.1 i ≠ 0 →
    ∃ t, negGradientFlow g hf t (c.2.2 i).1 = (c.2.2 i).2)
  (hzero : ∀ i : Fin (n + 1), c.2.1 i = 0 →
    (c.2.2 i).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) ∧
      (c.2.2 i).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)))
include hc hflow hzero

/-! ### Stable sets -/

/-- The exit point of box `j` lies in the stable set of the critical point of the first box
`i > j` of parameter `0`. -/
theorem exit_mem_stableSet_of_lt {i j : Fin (n + 1)} (hji : j < i) (hi : c.2.1 i = 0)
    (hne : ∀ l, j < l → l < i → c.2.1 l ≠ 0) :
    (c.2.2 j).2 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) :=
  (exit_mem_iff_entrance_mem hc hflow (Flow.isInvariant_stableSet _ _) hji hne).2
    (hzero i hi).1

/-- The entrance point into box `j` lies in the stable set of the critical point of the first box
`i ≥ j` of parameter `0`. -/
theorem entrance_mem_stableSet_of_le {i j : Fin (n + 1)} (hji : j ≤ i) (hi : c.2.1 i = 0)
    (hne : ∀ l, j ≤ l → l < i → c.2.1 l ≠ 0) :
    (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) := by
  rcases hji.eq_or_lt with rfl | hji
  · exact (hzero j hi).1
  · exact (exit_mem_iff_entrance_mem_of_ne_zero hflow (Flow.isInvariant_stableSet _ _)
      (hne j le_rfl hji)).1 (exit_mem_stableSet_of_lt hc hflow hzero hji hi
        fun l hjl hli ↦ hne l hjl.le hli)

/-- The first point of the chain lies in the stable set of the critical point of the first box
`i` of parameter `0`. -/
theorem fst_mem_stableSet {i : Fin (n + 1)} (hi : c.2.1 i = 0)
    (hne : ∀ l < i, c.2.1 l ≠ 0) :
    c.1 ∈ (negGradientFlow g hf).stableSet (D.c (i + 1)) :=
  (hc.entrance_zero_mem_iff (Flow.isInvariant_stableSet _ _)).1
    (entrance_mem_stableSet_of_le hc hflow hzero (Fin.zero_le i) hi fun l _ ↦ hne l)

omit hzero in
/-- If no box after box `j` has parameter `0`, and `j` is not the last box in case the chain is
broken there (`be`), then the exit point of box `j` lies in the stable set of the last end
`ye' = cond be (D.c (n + 1)) ye` of the chain. These hypotheses force `be` to be false, so that
`ye'` is the point `ye` whose stable set the last exit point lies in. -/
theorem exit_mem_stableSet_last {be : Bool} (hbe : be = true → c.2.1 (Fin.last n) = 0) {ye : M}
    (hye : be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
    {j : Fin (n + 1)} (hne : ∀ l, j < l → c.2.1 l ≠ 0) (hj : be = true → j ≠ Fin.last n) :
    (c.2.2 j).2 ∈ (negGradientFlow g hf).stableSet (cond be (D.c (n + 1)) ye) := by
  rcases (Fin.le_last j).eq_or_lt with rfl | hjn
  · have hb : be = false := by simpa using mt hj (not_not.2 rfl)
    simpa [hb] using hye hb
  have hb : be = false := by simpa using mt hbe (hne _ hjn)
  rw [hb, Bool.cond_false, exit_mem_iff_entrance_mem hc hflow (Flow.isInvariant_stableSet _ _) hjn
    fun l hjl _ ↦ hne l hjl, ← exit_mem_iff_entrance_mem_of_ne_zero hflow
      (Flow.isInvariant_stableSet _ _) (hne _ hjn)]
  exact hye hb

omit hzero in
/-- If no box from box `j` on has parameter `0`, the entrance point into box `j` lies in the
stable set of the last end `ye' = cond be (D.c (n + 1)) ye` of the chain. Then the chain is not
broken at its last box, and `ye'` is `ye`. -/
theorem entrance_mem_stableSet_last {be : Bool} (hbe : be = true → c.2.1 (Fin.last n) = 0)
    {ye : M} (hye : be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
    {j : Fin (n + 1)} (hne : ∀ l, j ≤ l → c.2.1 l ≠ 0) :
    (c.2.2 j).1 ∈ (negGradientFlow g hf).stableSet (cond be (D.c (n + 1)) ye) := by
  have hb : be = false := by simpa using mt hbe (hne _ (Fin.le_last j))
  exact (exit_mem_iff_entrance_mem_of_ne_zero hflow (Flow.isInvariant_stableSet _ _)
    (hne j le_rfl)).1 (exit_mem_stableSet_last hc hflow hbe hye
      (fun l hjl ↦ hne l hjl.le) fun h ↦ absurd (hb ▸ h) Bool.false_ne_true)

omit hzero in
/-- If no box has parameter `0`, the first point of the chain lies in the stable set of the last
end `cond be (D.c (n + 1)) ye` of the chain. -/
theorem fst_mem_stableSet_last {be : Bool} (hbe : be = true → c.2.1 (Fin.last n) = 0) {ye : M}
    (hye : be = false → (c.2.2 (Fin.last n)).2 ∈ (negGradientFlow g hf).stableSet ye)
    (hne : ∀ l, c.2.1 l ≠ 0) :
    c.1 ∈ (negGradientFlow g hf).stableSet (cond be (D.c (n + 1)) ye) :=
  (hc.entrance_zero_mem_iff (Flow.isInvariant_stableSet _ _)).1
    (entrance_mem_stableSet_last hc hflow hbe hye fun l _ ↦ hne l)

/-! ### Unstable sets -/

/-- The entrance point into box `j` lies in the unstable set of the critical point of the last
box `i < j` of parameter `0`. -/
theorem entrance_mem_unstableSet_of_lt {i j : Fin (n + 1)} (hij : i < j) (hi : c.2.1 i = 0)
    (hne : ∀ l, i < l → l < j → c.2.1 l ≠ 0) :
    (c.2.2 j).1 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)) :=
  (exit_mem_iff_entrance_mem hc hflow (Flow.isInvariant_unstableSet _ _) hij hne).1
    (hzero i hi).2

/-- The exit point of box `j` lies in the unstable set of the critical point of the last box
`i ≤ j` of parameter `0`. -/
theorem exit_mem_unstableSet_of_le {i j : Fin (n + 1)} (hij : i ≤ j) (hi : c.2.1 i = 0)
    (hne : ∀ l, i < l → l ≤ j → c.2.1 l ≠ 0) :
    (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (D.c (i + 1)) := by
  rcases hij.eq_or_lt with rfl | hij
  · exact (hzero i hi).2
  · exact (exit_mem_iff_entrance_mem_of_ne_zero hflow (Flow.isInvariant_unstableSet _ _)
      (hne j hij le_rfl)).2 (entrance_mem_unstableSet_of_lt hc hflow hzero hij hi
        fun l hil hlj ↦ hne l hil hlj.le)

omit hzero in
/-- If no box before box `j` has parameter `0`, and `j` is not the first box in case the chain is
broken there (`bs`), then the entrance point into box `j` lies in the unstable set of the first
end `xs' = cond bs (D.c 1) xs` of the chain. These hypotheses force `bs` to be false, so that
`xs'` is the point `xs` whose unstable set the first point lies in. -/
theorem entrance_mem_unstableSet_first {bs : Bool} (hbs : bs = true → c.2.1 0 = 0) {xs : M}
    (hxs : bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs)
    {j : Fin (n + 1)} (hne : ∀ l < j, c.2.1 l ≠ 0) (hj : bs = true → j ≠ 0) :
    (c.2.2 j).1 ∈ (negGradientFlow g hf).unstableSet (cond bs (D.c 1) xs) := by
  rcases (Fin.zero_le j).eq_or_lt with rfl | h0j
  · have hb : bs = false := by simpa using mt hj (not_not.2 rfl)
    rw [hb, Bool.cond_false, hc.entrance_zero_mem_iff (Flow.isInvariant_unstableSet _ _)]
    exact hxs hb
  have hb : bs = false := by simpa using mt hbs (hne 0 h0j)
  rw [hb, Bool.cond_false, ← exit_mem_iff_entrance_mem hc hflow
    (Flow.isInvariant_unstableSet _ _) h0j fun l _ hlj ↦ hne l hlj,
    exit_mem_iff_entrance_mem_of_ne_zero hflow
      (Flow.isInvariant_unstableSet _ _) (hne 0 h0j),
    hc.entrance_zero_mem_iff (Flow.isInvariant_unstableSet _ _)]
  exact hxs hb

omit hzero in
/-- If no box up to box `j` has parameter `0`, the exit point of box `j` lies in the unstable set
of the first end `xs' = cond bs (D.c 1) xs` of the chain. Then the chain is not broken at its
first box, and `xs'` is `xs`. -/
theorem exit_mem_unstableSet_first {bs : Bool} (hbs : bs = true → c.2.1 0 = 0) {xs : M}
    (hxs : bs = false → c.1 ∈ (negGradientFlow g hf).unstableSet xs)
    {j : Fin (n + 1)} (hne : ∀ l ≤ j, c.2.1 l ≠ 0) :
    (c.2.2 j).2 ∈ (negGradientFlow g hf).unstableSet (cond bs (D.c 1) xs) := by
  have hb : bs = false := by simpa using mt hbs (hne 0 (Fin.zero_le j))
  exact (exit_mem_iff_entrance_mem_of_ne_zero hflow (Flow.isInvariant_unstableSet _ _)
    (hne j le_rfl)).2 (entrance_mem_unstableSet_first hc hflow hbs hxs
      (fun l hlj ↦ hne l hlj.le) fun h ↦ absurd (hb ▸ h) Bool.false_ne_true)

end BoxChainData

end SymplecticGeometry

end
