/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import SymplecticGeometry.Order.Interval.Basic
public import SymplecticGeometry.Data.Fin.Count
public import SymplecticGeometry.GroupTheory.Perm.Shuffle
public import TauCeti.Data.Finset.Sort
import SymplecticGeometry.Data.Finset.Sort
import SymplecticGeometry.Order.Extension.Linear
import SymplecticGeometry.Order.Prod.Chain
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.PrefixCount

/-!
# Staircase flags of a product of two flags

Let `σ = {s₀ < ⋯ < sₚ}` be a flag of a partially ordered set `S` and `τ = {t₀ < ⋯ < t_q}` one
of `T`. A path from `(s₀, t₀)` to `(sₚ, t_q)` in the grid `σ × τ` that takes `p + q` unit steps,
each either in `S` or in `T`, passes through a chain of `p + q + 1` vertices of `S × T`: a
*staircase flag*. These flags are the `(p + q)`-simplices into which `Δᵖ × Δ^q` is cut by
its triangulation along lattice paths; Pardon defines the product of homotopy colimits with this
triangulation (Appendix A.7).

A path is recorded, as Tau Ceti indexes `(p, q)`-shuffles in `GroupTheory/Perm/Shuffle.lean`, by
the set `c : Finset (Fin (p + q))` of its steps taken in `S`, with `#c = p`. After `k` steps the
path has taken `i = #{l ∈ c | l < k}` steps in `S` (`staircaseFst c k`) and `k - i` steps in `T`
(`staircaseSnd c k`), so it stands at `(sᵢ, t_(k - i))` (`staircaseVertex`). The lemmas on
the first count come from Tau Ceti's API for this count, in `TauCeti/Data/Fin/PrefixCount.lean`.
For `k ≤ p + q` the second count is Tau Ceti's `Finset.collapse c k`
(`TauCeti.IntervalDiagram.staircaseSnd_eq_collapse`), and its lemmas for such `k` come from Tau
Ceti's API for `Finset.collapse`, in `TauCeti/Data/Finset/Sort.lean`.

## Main definitions

* `TauCeti.IntervalDiagram.staircaseFst`, `TauCeti.IntervalDiagram.staircaseSnd`: the numbers of
  steps in each factor among the first `k` steps.
* `TauCeti.IntervalDiagram.staircaseVertex`: the `k`-th vertex of the staircase flag.
* `TauCeti.IntervalDiagram.staircaseFlag`: the staircase flag of `σ` and `τ` along the shuffle
  `c`, a finite set of `LinearExtension (S × T)`.

## Main results

* `TauCeti.IntervalDiagram.isFlag_staircaseFlag`, `TauCeti.IntervalDiagram.card_staircaseFlag`:
  a staircase flag is a flag with `p + q + 1` vertices. The count needs no flag hypothesis, since
  the vertices are distinct (`TauCeti.IntervalDiagram.staircaseVertex_injective`).
* `TauCeti.IntervalDiagram.orderEmbOfFin_staircaseFlag`: its `k`-th vertex in the order of the
  linear extension is `staircaseVertex … k`.
* `TauCeti.IntervalDiagram.flagInterval_staircaseFlag`: it spans the interval of
  `S × T` that corresponds to the pair of intervals spanned by `σ` and `τ`.
* `TauCeti.IntervalDiagram.staircaseFlag_inj`: distinct shuffles give distinct staircase flags.
* `TauCeti.IntervalDiagram.finsetCongr_staircaseFlag`: relabelling the vertices of `σ` and `τ`
  along maps that are strictly increasing on them relabels the staircase flag, since the
  increasing enumerations of the relabelled flags are the relabelled enumerations.
* `TauCeti.IntervalDiagram.isChain_image_ofLinearExtension_staircaseFlag`,
  `TauCeti.IntervalDiagram.image_ofLinearExtension_staircaseFlag_subset`,
  `TauCeti.IntervalDiagram.card_image_ofLinearExtension_staircaseFlag`: read in `S × T`, a
  staircase flag is a chain of the grid of the vertices of `σ` and `τ` with `#σ + #τ - 1`
  elements, the longest length that `IsChain.card_le_of_subset_product` allows.
* `TauCeti.IntervalDiagram.existsUnique_image_ofLinearExtension_staircaseFlag_eq`: conversely,
  each chain of that grid with `#σ + #τ - 1` elements comes from exactly one shuffle. Its core is
  `TauCeti.IntervalDiagram.exists_image_staircaseFst_staircaseSnd_eq`, the same fact for the grid
  `Fin (p + 1) × Fin (q + 1)` of indices.
* `TauCeti.IntervalDiagram.staircaseFst_map_swap`, `TauCeti.IntervalDiagram.staircaseSnd_map_swap`:
  exchanging the steps `k` and `k + 1` keeps the counts after `j` steps for `j ≠ k + 1`; with
  `Finset.sign_shufflePerm_map_swap`, it changes the sign of a shuffle whose steps `k` and `k + 1`
  are taken in different factors.
* `TauCeti.IntervalDiagram.staircaseVertex_map_swap`,
  `TauCeti.IntervalDiagram.erase_staircaseFlag_map_swap`: exchanging the steps `k` and `k + 1`
  moves only the vertex between them, so both staircase flags have the same face there. At a
  corner of the path the two shuffles differ, with opposite signs.
* `TauCeti.IntervalDiagram.staircaseFst_insert_map_succAboveEmb` and its three companions: the
  counts after a step is inserted at position `k`, in either factor.
* `TauCeti.IntervalDiagram.sign_shufflePerm_insert_map_succAboveEmb_eq_staircaseSnd`,
  `TauCeti.IntervalDiagram.sign_shufflePerm_map_succAboveEmb_eq_staircaseFst`: the sign of the
  shuffle after a step is inserted at position `k`, in terms of the counts of `c` at `k`.
* `TauCeti.IntervalDiagram.staircaseFlag_map_succAboveEmb_erase_succ`,
  `TauCeti.IntervalDiagram.staircaseFlag_map_succAboveEmb_erase_castSucc`: a face of a staircase
  flag that removes a vertex next to an inserted step in `T`, inside a run of steps in `T`, is the
  staircase flag of `σ` and of a face of `τ`.
* `TauCeti.IntervalDiagram.staircaseFlag_insert_map_succAboveEmb_erase_succ`,
  `TauCeti.IntervalDiagram.staircaseFlag_insert_map_succAboveEmb_erase_castSucc`: the same for an
  inserted step in `S`, with a face of `σ`.
* `TauCeti.IntervalDiagram.staircaseStep`: for a set `c` of `m` positions, the position of
  its `j`-th element, or the end `n` for `j = m`. At `c` and at `cᶜ`, it is the position of the
  step from the `j`-th to the `(j + 1)`-th vertex of `σ` or of `τ`, or the end of the path.
  Inserting a step in the same factor there and removing the vertex after it, or inserting a step
  at the start and removing the first vertex, turns the staircase flag of `σ` and `τ` along `c`
  into that of a face of `σ` or of `τ` along `c`
  (`TauCeti.IntervalDiagram.staircaseFlag_insert_map_succAboveEmb_staircaseStep_erase_succ`,
  `TauCeti.IntervalDiagram.staircaseFlag_insert_map_succAboveEmb_zero_erase_zero` and their
  companions for `τ`), and the removed vertex is not a corner of the new path
  (`TauCeti.IntervalDiagram.mem_insert_map_succAboveEmb_staircaseStep`,
  `TauCeti.IntervalDiagram.notMem_map_succAboveEmb_staircaseStep_compl`). Conversely, a position `k`
  of `Fin (n + 1)` that, if it is one of `Fin n`, lies in `c` is the step
  `staircaseStep hc j` for `j = staircaseFst c k`
  (`TauCeti.IntervalDiagram.staircaseStep_staircaseFst`); likewise a position in `cᶜ`, or the end,
  is the step of `cᶜ` numbered by `staircaseSnd c k`
  (`TauCeti.IntervalDiagram.staircaseStep_compl_staircaseSnd`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
* [C. P. Rourke, B. J. Sanderson,
  *Introduction to Piecewise-Linear Topology*][RourkeSanderson1972], Chapter 2
-/

public section

noncomputable section

open Finset

universe w₁ w₂

namespace TauCeti

namespace IntervalDiagram

/-! ### The numbers of steps in each factor -/

section Count

variable {n : ℕ} (c : Finset (Fin n))

/-- For a set `c` of positions in `Fin n`, the number `#{l ∈ c | l < k}` of its positions before
`k`. For the shuffle `c` of a staircase, the number of steps taken in the first factor among the
first `k` steps. -/
def staircaseFst (k : ℕ) : ℕ :=
  #{l ∈ c | l.val < k}

/-- For a set `c` of positions in `Fin n`, the number `k - #{l ∈ c | l < k}`. For `k ≤ n` it is
the number `Finset.collapse c k` of positions before `k` that are not in `c`
(`staircaseSnd_eq_collapse`); for the shuffle `c` of a staircase, the number of steps taken in the
second factor among the first `k` steps. -/
def staircaseSnd (k : ℕ) : ℕ :=
  k - staircaseFst c k

lemma staircaseFst_def (k : ℕ) : staircaseFst c k = #{l ∈ c | l.val < k} := (rfl)

lemma staircaseSnd_def (k : ℕ) : staircaseSnd c k = k - staircaseFst c k := (rfl)

@[simp]
lemma staircaseFst_zero : staircaseFst c 0 = 0 := by
  simp [staircaseFst_def]

@[simp]
lemma staircaseSnd_zero : staircaseSnd c 0 = 0 := by
  simp [staircaseSnd_def]

lemma staircaseFst_le_self (k : ℕ) : staircaseFst c k ≤ k :=
  card_filter_val_lt_le c k

@[simp]
lemma staircaseFst_add_staircaseSnd (k : ℕ) : staircaseFst c k + staircaseSnd c k = k := by
  have := staircaseFst_le_self c k
  rw [staircaseSnd_def]
  omega

lemma staircaseFst_le_card (k : ℕ) : staircaseFst c k ≤ #c :=
  card_filter_le _ _

lemma staircaseFst_of_le {k : ℕ} (hk : n ≤ k) : staircaseFst c k = #c :=
  card_filter_val_lt_of_le c hk

lemma staircaseSnd_of_le {k : ℕ} (hk : n ≤ k) : staircaseSnd c k = k - #c := by
  rw [staircaseSnd_def, staircaseFst_of_le c hk]

/-- One more step adds one to the count of the first factor if it is a position of `c`, and
nothing otherwise. -/
lemma staircaseFst_succ (k : Fin n) :
    staircaseFst c (k.val + 1) = staircaseFst c k.val + if k ∈ c then 1 else 0 :=
  card_filter_val_lt_add_one c k

/-- For `k ≤ n`, `staircaseSnd c k` is Tau Ceti's `Finset.collapse c k`, the number of positions
before `k` that are not in `c`. For `k > n` the two differ: `staircaseSnd c k = k - #c`
(`staircaseSnd_of_le`), while `Finset.collapse c k = #cᶜ`. -/
lemma staircaseSnd_eq_collapse {k : ℕ} (hk : k ≤ n) : staircaseSnd c k = c.collapse k := by
  have := card_filter_val_lt_add_card_compl_filter_val_lt c hk
  rw [staircaseSnd_def, staircaseFst_def, collapse_def]
  omega

lemma staircaseSnd_le_card_compl {k : ℕ} (hk : k ≤ n) : staircaseSnd c k ≤ #cᶜ :=
  (staircaseSnd_eq_collapse c hk).trans_le (collapse_le_card c k)

/-- For `k ≤ n`, the count of the second factor is the number of positions of `cᶜ` before `k`. -/
lemma staircaseFst_compl {k : ℕ} (hk : k ≤ n) : staircaseFst cᶜ k = staircaseSnd c k := by
  rw [staircaseSnd_eq_collapse c hk, collapse_def, staircaseFst_def]

/-- One more step adds one to the count of the second factor if it is not a position of `c`,
and nothing otherwise. -/
lemma staircaseSnd_succ (k : Fin n) :
    staircaseSnd c (k.val + 1) = staircaseSnd c k.val + if k ∈ c then 0 else 1 := by
  rw [staircaseSnd_eq_collapse c k.isLt, staircaseSnd_eq_collapse c k.isLt.le]
  split_ifs with h
  · exact collapse_succ_of_mem h
  · exact collapse_succ_of_notMem h

/-- At a position outside `c`, the count of the second factor goes up by one. -/
lemma staircaseSnd_succ_of_notMem {k : Fin n} (hk : k ∉ c) :
    staircaseSnd c (k.val + 1) = staircaseSnd c k.val + 1 := by
  rw [staircaseSnd_eq_collapse c k.isLt, staircaseSnd_eq_collapse c k.isLt.le]
  exact collapse_succ_of_notMem hk

lemma staircaseFst_succ_le (k : ℕ) : staircaseFst c (k + 1) ≤ staircaseFst c k + 1 := by
  simpa only [staircaseFst_def, Nat.add_sub_cancel_left] using card_filter_val_lt_le_add c k (k + 1)

lemma monotone_staircaseFst : Monotone (staircaseFst c) :=
  card_filter_val_lt_mono c

lemma monotone_staircaseSnd : Monotone (staircaseSnd c) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h₁ := staircaseFst_add_staircaseSnd c k
  have h₂ := staircaseFst_add_staircaseSnd c (k + 1)
  have := staircaseFst_succ_le c k
  omega

/-- A position is in `c` exactly when the count of the first factor goes up there. -/
lemma mem_iff_staircaseFst_succ (k : Fin n) :
    k ∈ c ↔ staircaseFst c (k.val + 1) = staircaseFst c k.val + 1 := by
  rw [staircaseFst_succ]
  split_ifs with h <;> simp [h]

/-- The counts of the first factor determine the set of positions. -/
lemma staircaseFst_injective : Function.Injective (staircaseFst (n := n)) :=
  fun _ _ h ↦ card_filter_val_lt_injective <| funext fun k ↦ by
    simp only [← staircaseFst_def, h]

/-- Renaming the positions along an equality `n = m` keeps the counts of the first factor. -/
lemma staircaseFst_map_finCongr {m : ℕ} (h : n = m) (j : ℕ) :
    staircaseFst (c.map (finCongr h).toEmbedding) j = staircaseFst c j := by
  simp [staircaseFst_def, filter_map]

/-- Renaming the positions along an equality `n = m` keeps the counts of the second factor. -/
lemma staircaseSnd_map_finCongr {m : ℕ} (h : n = m) (j : ℕ) :
    staircaseSnd (c.map (finCongr h).toEmbedding) j = staircaseSnd c j := by
  rw [staircaseSnd_def, staircaseSnd_def, staircaseFst_map_finCongr]

/-- The count of the first factor of the image of `a` under the increasing enumeration of `s` is
the count of `a` at the count of `s`. -/
lemma staircaseFst_map_orderEmbOfFin {m : ℕ} {s : Finset (Fin n)} (h : #s = m)
    (a : Finset (Fin m)) (k : ℕ) :
    staircaseFst (a.map (s.orderEmbOfFin h).toEmbedding) k =
      staircaseFst a (staircaseFst s k) := by
  simpa only [staircaseFst_def] using card_filter_val_lt_map_orderEmbOfFin h a k

end Count

/-! ### The position of the `j`-th step in one factor -/

section Step

variable {n m : ℕ} {c : Finset (Fin n)}

/-- A set `c` of `m` positions in `Fin n` has `m + 1` steps, read in `Fin (n + 1)`: the position
of its `j`-th element for `j < m`, and `n` for `j = m`. For the shuffle `c` of a staircase, it is
the position of the step from `sⱼ` to `s_(j + 1)`, or the end of the path; for `cᶜ`, the same for
`tⱼ`. -/
def staircaseStep (hc : #c = m) (j : Fin (m + 1)) : Fin (n + 1) :=
  if h : j.val < m then (c.orderEmbOfFin hc ⟨j, h⟩).castSucc else Fin.last n

lemma staircaseStep_def (hc : #c = m) (j : Fin (m + 1)) :
    staircaseStep hc j =
      if h : j.val < m then (c.orderEmbOfFin hc ⟨j, h⟩).castSucc else Fin.last n := (rfl)

@[simp]
lemma staircaseStep_castSucc (hc : #c = m) (j : Fin m) :
    staircaseStep hc j.castSucc = (c.orderEmbOfFin hc j).castSucc := by
  simp [staircaseStep_def]

@[simp]
lemma staircaseStep_last (hc : #c = m) : staircaseStep hc (Fin.last m) = Fin.last n := by
  simp [staircaseStep_def]

/-- Before the position `staircaseStep hc j`, `c` has `j` elements. -/
@[simp]
lemma staircaseFst_staircaseStep (hc : #c = m) (j : Fin (m + 1)) :
    staircaseFst c (staircaseStep hc j) = j := by
  rw [staircaseStep_def]
  split_ifs with h
  · rw [staircaseFst_def, Fin.val_castSucc]
    simpa only [Fin.lt_def] using card_filter_lt_orderEmbOfFin c hc ⟨j, h⟩
  · rw [Fin.val_last, staircaseFst_of_le c le_rfl, hc]
    omega

/-- Before the position `staircaseStep hc j` of the `j`-th step of `cᶜ`, the second count of `c`
is `j`. -/
@[simp]
lemma staircaseSnd_staircaseStep_compl (hc : #cᶜ = m) (j : Fin (m + 1)) :
    staircaseSnd c (staircaseStep hc j) = j := by
  rw [staircaseSnd_eq_collapse c (Nat.lt_succ_iff.1 (Fin.isLt _)), collapse_def, ← staircaseFst_def]
  exact staircaseFst_staircaseStep hc j

/-- The position `staircaseStep hc j`, if it is a position of `Fin n`, is in `c`. -/
lemma mem_of_val_eq_staircaseStep (hc : #c = m) (j : Fin (m + 1)) {l : Fin n}
    (hl : l.val = (staircaseStep hc j).val) : l ∈ c := by
  rw [staircaseStep_def] at hl
  split_ifs at hl with h
  · rw [Fin.val_castSucc, ← Fin.ext_iff] at hl
    exact hl ▸ orderEmbOfFin_mem c hc _
  · exact absurd hl (by simp [l.isLt.ne])

/-- A position `k` of `Fin (n + 1)` that, if it is a position of `Fin n`, lies in `c`, is the
step `staircaseStep hc j` for `j = staircaseFst c k`, the number of elements of `c` before it. -/
lemma staircaseStep_staircaseFst (hc : #c = m) (k : Fin (n + 1))
    (hk : ∀ l : Fin n, l.val = k.val → l ∈ c) :
    staircaseStep hc ⟨staircaseFst c k,
      Nat.lt_succ_of_le ((staircaseFst_le_card c k).trans_eq hc)⟩ = k := by
  rw [staircaseStep_def]
  split_ifs with h
  · have hk' : k.val < n := by
      by_contra h'
      have := staircaseFst_of_le c (k := k.val) (by omega)
      simp only at h
      omega
    rw [(orderEmbOfFin_eq_iff c hc ⟨_, h⟩ ⟨k, hk'⟩).2
      ⟨hk _ rfl, by simp [staircaseFst_def, Fin.lt_def]⟩]
    exact Fin.ext (Fin.val_castSucc _)
  · refine Fin.ext ?_
    rw [Fin.val_last]
    by_contra h'
    have hk' : k.val < n := by omega
    have h₁ := (mem_iff_staircaseFst_succ c ⟨k, hk'⟩).1 (hk _ rfl)
    simp only at h₁
    have := staircaseFst_le_card c (k.val + 1)
    simp only [not_lt] at h
    omega

/-- A position `k` of `Fin (n + 1)` that is not in `c`, or is the end `n`, is the step of `cᶜ`
numbered by the count `staircaseSnd c k` of the positions of `cᶜ` before it. -/
lemma staircaseStep_compl_staircaseSnd (hc : #cᶜ = m) {k : Fin (n + 1)}
    (hk : ∀ l : Fin n, l.val = k.val → l ∉ c) :
    staircaseStep hc ⟨staircaseSnd c k, Nat.lt_succ_of_le
      ((staircaseSnd_le_card_compl c (Nat.lt_succ_iff.1 k.isLt)).trans_eq hc)⟩ = k := by
  have e : staircaseSnd c k = staircaseFst cᶜ k :=
    (staircaseFst_compl c (Nat.lt_succ_iff.1 k.isLt)).symm
  convert staircaseStep_staircaseFst hc k fun l hl ↦ mem_compl.2 (hk l hl) using 3

/-- Inserting a position at `k = staircaseStep hc j` into `c` gives a set that has both `k` and
`k + 1`, when that is a position: for a shuffle, the vertex after `k + 1` steps of the new path
lies between two steps in the first factor, so it is not a corner. -/
lemma mem_insert_map_succAboveEmb_staircaseStep (hc : #c = m) (j : Fin (m + 1))
    {l : Fin (n + 1)}
    (hl : l.val = (staircaseStep hc j).val ∨ l.val = (staircaseStep hc j).val + 1) :
    l ∈ insert (staircaseStep hc j) (c.map (staircaseStep hc j).succAboveEmb) := by
  rcases hl with hl | hl
  · exact mem_insert.2 (Or.inl (Fin.ext hl))
  · have hk : (staircaseStep hc j).val < n := by omega
    refine mem_insert_of_mem (mem_map.2 ⟨⟨_, hk⟩, mem_of_val_eq_staircaseStep hc j rfl, ?_⟩)
    refine Fin.ext ?_
    simp only [Fin.coe_succAboveEmb, Fin.val_succAbove]
    split_ifs <;> omega

/-- Moving `c` past a new position `k = staircaseStep hc j`, the `j`-th step of `cᶜ`, gives a set
that has neither `k` nor `k + 1`: for a shuffle, the vertex after `k + 1` steps of the new path
lies between two steps in the second factor, so it is not a corner. -/
lemma notMem_map_succAboveEmb_staircaseStep_compl (hc : #cᶜ = m) (j : Fin (m + 1))
    {l : Fin (n + 1)}
    (hl : l.val = (staircaseStep hc j).val ∨ l.val = (staircaseStep hc j).val + 1) :
    l ∉ c.map (staircaseStep hc j).succAboveEmb := by
  simp only [mem_map, Fin.coe_succAboveEmb, not_exists, not_and]
  intro l' hl' e
  subst e
  rcases lt_or_ge l'.castSucc (staircaseStep hc j) with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc] at hl
    rw [Fin.lt_def, Fin.val_castSucc] at h
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ] at hl
    rw [Fin.le_def, Fin.val_castSucc] at h
    exact mem_compl.1 (mem_of_val_eq_staircaseStep hc j (by omega)) hl'

end Step

/-! ### Exchanging two adjacent steps and inserting a step -/

section Shuffle

variable {n : ℕ}

/-- Exchanging the positions `k` and `k + 1` keeps the count of the first factor after `j` steps
for every `j ≠ k + 1`. -/
lemma staircaseFst_map_swap (c : Finset (Fin (n + 1))) (k : Fin n) {j : ℕ}
    (hj : j ≠ k.val + 1) :
    staircaseFst (c.map (Equiv.swap k.castSucc k.succ).toEmbedding) j = staircaseFst c j := by
  rw [staircaseFst_def, staircaseFst_def, filter_map, card_map]
  refine congrArg card (filter_congr fun l _ ↦ ?_)
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

/-- Exchanging the positions `k` and `k + 1` keeps the count of the second factor after `j` steps
for every `j ≠ k + 1`. -/
lemma staircaseSnd_map_swap (c : Finset (Fin (n + 1))) (k : Fin n) {j : ℕ}
    (hj : j ≠ k.val + 1) :
    staircaseSnd (c.map (Equiv.swap k.castSucc k.succ).toEmbedding) j = staircaseSnd c j := by
  rw [staircaseSnd_def, staircaseSnd_def, staircaseFst_map_swap c k hj]

/-- Inserting a step at position `k` taken in the second factor: the counts of the first factor
are those of `c` up to `k`, and those of `c` one step earlier after `k`. -/
lemma staircaseFst_map_succAboveEmb (c : Finset (Fin n)) (k : Fin (n + 1)) (j : ℕ) :
    staircaseFst (c.map k.succAboveEmb) j =
      if j ≤ k then staircaseFst c j else staircaseFst c (j - 1) := by
  trans staircaseFst c (if j ≤ k then j else j - 1)
  swap
  · split_ifs <;> rfl
  rw [staircaseFst_def, filter_map, card_map, staircaseFst_def]
  refine congrArg card (filter_congr fun l _ ↦ ?_)
  simp only [Function.comp_apply, Fin.coe_succAboveEmb]
  rcases lt_or_ge l.castSucc k with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    rw [Fin.lt_def, Fin.val_castSucc] at h
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h]
    rw [Fin.le_def, Fin.val_castSucc] at h
    split_ifs <;> simp only [Fin.val_succ] <;> omega

/-- Inserting a step at position `k` taken in the first factor: the counts of the first factor
are those of `c` up to `k`, and one more than those of `c` one step earlier after `k`. -/
lemma staircaseFst_insert_map_succAboveEmb (c : Finset (Fin n)) (k : Fin (n + 1)) (j : ℕ) :
    staircaseFst (insert k (c.map k.succAboveEmb)) j =
      if j ≤ k then staircaseFst c j else staircaseFst c (j - 1) + 1 := by
  have e := staircaseFst_map_succAboveEmb c k j
  rw [staircaseFst_def] at e
  rw [staircaseFst_def, filter_insert]
  split_ifs at e ⊢ <;>
    first
    | omega
    | rw [card_insert_of_notMem (by simp [Fin.succAbove_ne]), e]

/-- Inserting a step at position `k` taken in the first factor: the counts of the second factor
are those of `c` up to `k`, and those of `c` one step earlier after `k`. -/
lemma staircaseSnd_insert_map_succAboveEmb (c : Finset (Fin n)) (k : Fin (n + 1)) (j : ℕ) :
    staircaseSnd (insert k (c.map k.succAboveEmb)) j =
      if j ≤ k then staircaseSnd c j else staircaseSnd c (j - 1) := by
  have := staircaseFst_le_self c (j - 1)
  rw [staircaseSnd_def, staircaseFst_insert_map_succAboveEmb, staircaseSnd_def, staircaseSnd_def]
  split_ifs <;> omega

/-- Inserting a step at position `k` taken in the second factor: the counts of the second factor
are those of `c` up to `k`, and one more than those of `c` one step earlier after `k`. -/
lemma staircaseSnd_map_succAboveEmb (c : Finset (Fin n)) (k : Fin (n + 1)) (j : ℕ) :
    staircaseSnd (c.map k.succAboveEmb) j =
      if j ≤ k then staircaseSnd c j else staircaseSnd c (j - 1) + 1 := by
  have := staircaseFst_le_self c (j - 1)
  rw [staircaseSnd_def, staircaseFst_map_succAboveEmb, staircaseSnd_def, staircaseSnd_def]
  split_ifs <;> omega

/-- Inserting a step at position `k` taken in the first factor multiplies the sign of the
shuffle by `-1` for each step of `c` before `k` taken in the second factor. -/
lemma sign_shufflePerm_insert_map_succAboveEmb_eq_staircaseSnd (c : Finset (Fin n))
    (k : Fin (n + 1)) :
    Equiv.Perm.sign (insert k (c.map k.succAboveEmb)).shufflePerm =
      (-1) ^ staircaseSnd c k * Equiv.Perm.sign c.shufflePerm := by
  rw [sign_shufflePerm_insert_map_succAboveEmb,
    staircaseSnd_eq_collapse c (Nat.lt_succ_iff.1 k.isLt), collapse_def]
  simp only [Fin.lt_def, Fin.val_castSucc]

/-- Inserting a step at position `k` taken in the second factor multiplies the sign of the
shuffle by `-1` for each step of `c` at or after `k` taken in the first factor. -/
lemma sign_shufflePerm_map_succAboveEmb_eq_staircaseFst (c : Finset (Fin n))
    (k : Fin (n + 1)) :
    Equiv.Perm.sign (c.map k.succAboveEmb).shufflePerm =
      (-1) ^ (#c - staircaseFst c k) * Equiv.Perm.sign c.shufflePerm := by
  have h := card_filter_add_card_filter_not (s := c) (fun a : Fin n ↦ a.val < k.val)
  have e : #{a ∈ c | k ≤ a.castSucc} = #{a ∈ c | ¬a.val < k.val} := by
    simp only [Fin.le_def, Fin.val_castSucc, not_lt]
  rw [sign_shufflePerm_map_succAboveEmb, e, staircaseFst_def]
  congr 2
  omega

end Shuffle

/-! ### Flags as chains of vertices -/

namespace IsFlag

variable {S : Type w₁} [PartialOrder S] {s : Finset (LinearExtension S)} {m : ℕ}

/-- The vertices of a flag, listed in the order of the linear extension, increase strictly in the
order of `S`. -/
lemma strictMono_orderEmbOfFin (hs : IsFlag s) (h : #s = m) :
    StrictMono fun i ↦ ofLinearExtension (s.orderEmbOfFin h i) := fun i j hij ↦
  lt_of_le_of_ne ((hs.le_iff (s.orderEmbOfFin_mem h i) (s.orderEmbOfFin_mem h j)).1
    ((s.orderEmbOfFin h).strictMono hij).le) fun e ↦ hij.ne ((s.orderEmbOfFin h).injective
    (ofLinearExtension_injective e))

/-- The vertices of a flag, read in `S`, form a chain of `S`. -/
lemma isChain_image_ofLinearExtension [DecidableEq S] (hs : IsFlag s) :
    IsChain (· ≤ ·) ((s.image ofLinearExtension : Finset S) : Set S) := by
  rintro x hx y hy -
  obtain ⟨a, ha, rfl⟩ := mem_image.1 (mem_coe.1 hx)
  obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_coe.1 hy)
  exact hs.total a ha b hb

end IsFlag

/-! ### Staircase flags -/

variable {S : Type w₁} {T : Type w₂} [PartialOrder S] [PartialOrder T]
  {σ : Finset (LinearExtension S)} {τ : Finset (LinearExtension T)} {p q : ℕ}
  {c : Finset (Fin (p + q))}

/-- The number of steps in the first factor stays at most `p`. -/
lemma staircaseFst_lt (hc : #c = p) (k : Fin (p + q + 1)) : staircaseFst c k < p + 1 :=
  Nat.lt_succ_of_le ((staircaseFst_le_card c k).trans_eq hc)

/-- The number of steps in the second factor stays at most `q`. -/
lemma staircaseSnd_lt (hc : #c = p) (k : Fin (p + q + 1)) : staircaseSnd c k < q + 1 :=
  Nat.lt_succ_of_le ((staircaseSnd_le_card_compl c (Nat.lt_succ_iff.1 k.isLt)).trans_eq
    (card_compl_of_card_eq hc rfl))

/-- The `k`-th vertex `(sᵢ, t_(k - i))`, with `i = #{l ∈ c | l < k}`, of the staircase flag of
the flags `σ = {s₀ < ⋯ < sₚ}` and `τ = {t₀ < ⋯ < t_q}` along the `(p, q)`-shuffle `c`. -/
def staircaseVertex (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) (k : Fin (p + q + 1)) :
    LinearExtension (S × T) :=
  toLinearExtension
    (ofLinearExtension (σ.orderEmbOfFin hσ ⟨staircaseFst c k, staircaseFst_lt hc k⟩),
     ofLinearExtension (τ.orderEmbOfFin hτ ⟨staircaseSnd c k, staircaseSnd_lt hc k⟩))

lemma staircaseVertex_def (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p)
    (k : Fin (p + q + 1)) :
    staircaseVertex hσ hτ hc k = toLinearExtension
      (ofLinearExtension (σ.orderEmbOfFin hσ ⟨staircaseFst c k, staircaseFst_lt hc k⟩),
       ofLinearExtension (τ.orderEmbOfFin hτ ⟨staircaseSnd c k, staircaseSnd_lt hc k⟩)) := (rfl)

@[simp]
lemma ofLinearExtension_staircaseVertex_fst (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p)
    (k : Fin (p + q + 1)) :
    (ofLinearExtension (staircaseVertex hσ hτ hc k)).1 =
      ofLinearExtension (σ.orderEmbOfFin hσ ⟨staircaseFst c k, staircaseFst_lt hc k⟩) := by
  rw [staircaseVertex_def, ofLinearExtension_toLinearExtension]

@[simp]
lemma ofLinearExtension_staircaseVertex_snd (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p)
    (k : Fin (p + q + 1)) :
    (ofLinearExtension (staircaseVertex hσ hτ hc k)).2 =
      ofLinearExtension (τ.orderEmbOfFin hτ ⟨staircaseSnd c k, staircaseSnd_lt hc k⟩) := by
  rw [staircaseVertex_def, ofLinearExtension_toLinearExtension]

/-- The first vertex of a staircase flag is `(s₀, t₀)`. -/
lemma staircaseVertex_zero (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    staircaseVertex hσ hτ hc 0 = toLinearExtension
      (ofLinearExtension (σ.min' (card_pos.1 (by omega))),
        ofLinearExtension (τ.min' (card_pos.1 (by omega)))) := by
  rw [← orderEmbOfFin_zero hσ p.succ_pos, ← orderEmbOfFin_zero hτ q.succ_pos,
    staircaseVertex_def]
  simp

/-- The last vertex of a staircase flag is `(sₚ, t_q)`. -/
lemma staircaseVertex_last (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    staircaseVertex hσ hτ hc (Fin.last _) = toLinearExtension
      (ofLinearExtension (σ.max' (card_pos.1 (by omega))),
        ofLinearExtension (τ.max' (card_pos.1 (by omega)))) := by
  rw [← orderEmbOfFin_last hσ p.succ_pos, ← orderEmbOfFin_last hτ q.succ_pos,
    staircaseVertex_def]
  congr 4
  · simp [staircaseFst_of_le c le_rfl, hc]
  · simp [staircaseSnd_of_le c le_rfl, hc]

/-- The vertices of a staircase flag are distinct: the vertex `(sᵢ, t_j)` determines the number
`i + j` of steps taken. This needs no flag hypothesis on `σ` and `τ`. -/
lemma staircaseVertex_injective (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    Function.Injective (staircaseVertex hσ hτ hc) := by
  intro k k' h
  have h₁ := congrArg (fun a ↦ (ofLinearExtension a).1) h
  have h₂ := congrArg (fun a ↦ (ofLinearExtension a).2) h
  simp only [ofLinearExtension_staircaseVertex_fst, ofLinearExtension_staircaseVertex_snd] at h₁ h₂
  rw [← coe_linearExtensionEquiv_symm, Equiv.apply_eq_iff_eq, OrderEmbedding.eq_iff_eq,
    Fin.mk.injEq] at h₁ h₂
  have := staircaseFst_add_staircaseSnd c k
  have := staircaseFst_add_staircaseSnd c k'
  exact Fin.ext (by omega)

/-- The vertices of a staircase flag increase strictly in the order of `S × T`. -/
lemma strictMono_ofLinearExtension_staircaseVertex (hσ' : IsFlag σ) (hτ' : IsFlag τ)
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    StrictMono fun k ↦ ofLinearExtension (staircaseVertex hσ hτ hc k) := by
  intro k k' hk
  have hf := monotone_staircaseFst c hk.le
  have hs := monotone_staircaseSnd c hk.le
  refine lt_of_le_of_ne (Prod.le_def.2 ⟨?_, ?_⟩) fun h ↦
    hk.ne (staircaseVertex_injective hσ hτ hc (by simpa using congrArg toLinearExtension h))
  · simpa using (hσ'.strictMono_orderEmbOfFin hσ).monotone (Fin.mk_le_mk.2 hf)
  · simpa using (hτ'.strictMono_orderEmbOfFin hτ).monotone (Fin.mk_le_mk.2 hs)

/-- The vertices of a staircase flag increase strictly in the order of the linear extension. -/
lemma strictMono_staircaseVertex (hσ' : IsFlag σ) (hτ' : IsFlag τ)
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    StrictMono (staircaseVertex hσ hτ hc) := fun k k' hk ↦ by
  have h := strictMono_ofLinearExtension_staircaseVertex hσ' hτ' hσ hτ hc hk
  exact (le_of_ofLinearExtension_le h.le).lt_of_ne fun e ↦ h.ne (congrArg ofLinearExtension e)

/-- The *staircase flag* of the flags `σ = {s₀ < ⋯ < sₚ}` of `S` and `τ = {t₀ < ⋯ < t_q}` of `T`
along the `(p, q)`-shuffle `c`, the set of steps taken in `S`: the chain of the vertices
`(sᵢ, t_(k - i))` of `S × T`, with `i = #{l ∈ c | l < k}`, for `0 ≤ k ≤ p + q`. -/
def staircaseFlag (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    Finset (LinearExtension (S × T)) :=
  univ.image (staircaseVertex hσ hτ hc)

lemma staircaseFlag_def (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    staircaseFlag hσ hτ hc = univ.image (staircaseVertex hσ hτ hc) := (rfl)

@[simp]
lemma mem_staircaseFlag (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p)
    {a : LinearExtension (S × T)} :
    a ∈ staircaseFlag hσ hτ hc ↔ ∃ k, staircaseVertex hσ hτ hc k = a := by
  simp [staircaseFlag_def]

lemma staircaseVertex_mem_staircaseFlag (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p)
    (k : Fin (p + q + 1)) : staircaseVertex hσ hτ hc k ∈ staircaseFlag hσ hτ hc :=
  (mem_staircaseFlag hσ hτ hc).2 ⟨k, rfl⟩

/-- A staircase flag is a flag of `S × T`. -/
lemma isFlag_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) : IsFlag (staircaseFlag hσ hτ hc) where
  nonempty := ⟨_, staircaseVertex_mem_staircaseFlag hσ hτ hc 0⟩
  total a ha b hb := by
    obtain ⟨k, rfl⟩ := (mem_staircaseFlag hσ hτ hc).1 ha
    obtain ⟨k', rfl⟩ := (mem_staircaseFlag hσ hτ hc).1 hb
    exact (le_total k k').imp
      (fun h ↦ (strictMono_ofLinearExtension_staircaseVertex hσ' hτ' hσ hτ hc).monotone h)
      (fun h ↦ (strictMono_ofLinearExtension_staircaseVertex hσ' hτ' hσ hτ hc).monotone h)

/-- A staircase flag of sets with `p + 1` and `q + 1` elements has `p + q + 1` vertices. -/
lemma card_staircaseFlag (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    #(staircaseFlag hσ hτ hc) = p + q + 1 := by
  rw [staircaseFlag_def, card_image_of_injective _ (staircaseVertex_injective hσ hτ hc),
    card_univ, Fintype.card_fin]

/-- The `k`-th vertex of a staircase flag, in the order of the linear extension, is
`staircaseVertex … k`. -/
lemma orderEmbOfFin_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) (k : Fin (p + q + 1)) :
    (staircaseFlag hσ hτ hc).orderEmbOfFin (card_staircaseFlag hσ hτ hc) k =
      staircaseVertex hσ hτ hc k := by
  rw [← orderEmbOfFin_unique (card_staircaseFlag hσ hτ hc)
    (staircaseVertex_mem_staircaseFlag hσ hτ hc) (strictMono_staircaseVertex hσ' hτ' hσ hτ hc)]

/-- The least vertex of a staircase flag is its first vertex. -/
lemma min'_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) :
    (staircaseFlag hσ hτ hc).min' (isFlag_staircaseFlag hσ' hτ' hσ hτ hc).nonempty =
      staircaseVertex hσ hτ hc 0 := by
  rw [← orderEmbOfFin_zero (card_staircaseFlag hσ hτ hc) (by omega)]
  exact orderEmbOfFin_staircaseFlag hσ' hτ' hσ hτ hc 0

/-- The greatest vertex of a staircase flag is its last vertex. -/
lemma max'_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) :
    (staircaseFlag hσ hτ hc).max' (isFlag_staircaseFlag hσ' hτ' hσ hτ hc).nonempty =
      staircaseVertex hσ hτ hc (Fin.last _) := by
  rw [← orderEmbOfFin_last (card_staircaseFlag hσ hτ hc) (by omega)]
  exact orderEmbOfFin_staircaseFlag hσ' hτ' hσ hτ hc (Fin.last _)

/-- A staircase flag of `σ` and `τ` spans the interval `[(s₀, t₀), (sₚ, t_q)]` of `S × T`, whose
factors are the intervals `[s₀, sₚ]` and `[t₀, t_q]` spanned by `σ` and `τ`. With
`tensor_obj_prodEquiv_symm`, it gives the value `A[s₀, sₚ] ⊗ B[t₀, t_q]` of the product
`tensor A B` of interval diagrams on the staircase flag. -/
lemma flagInterval_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ)
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    flagInterval (isFlag_staircaseFlag hσ' hτ' hσ hτ hc) =
      NonemptyInterval.prodEquiv.symm (flagInterval hσ', flagInterval hτ') := by
  rw [OrderIso.eq_symm_apply]
  ext <;> simp [min'_staircaseFlag hσ' hτ' hσ hτ hc, max'_staircaseFlag hσ' hτ' hσ hτ hc,
    staircaseVertex_zero, staircaseVertex_last]

/-- Distinct shuffles give distinct staircase flags. -/
lemma staircaseFlag_inj (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) {c' : Finset (Fin (p + q))} (hc : #c = p) (hc' : #c' = p) :
    staircaseFlag hσ hτ hc = staircaseFlag hσ hτ hc' ↔ c = c' := by
  refine ⟨fun h ↦ staircaseFst_injective (funext fun k ↦ ?_), fun h ↦ by subst h; rfl⟩
  rcases le_or_gt k (p + q) with hk | hk
  · have e : staircaseVertex hσ hτ hc ⟨k, Nat.lt_succ_of_le hk⟩ =
        staircaseVertex hσ hτ hc' ⟨k, Nat.lt_succ_of_le hk⟩ := by
      rw [← orderEmbOfFin_staircaseFlag hσ' hτ' hσ hτ hc,
        ← orderEmbOfFin_staircaseFlag hσ' hτ' hσ hτ hc']
      simp_rw [h]
    have e₁ := congrArg (fun a ↦ (ofLinearExtension a).1) e
    simp only [ofLinearExtension_staircaseVertex_fst] at e₁
    exact Fin.mk.inj_iff.1 ((hσ'.strictMono_orderEmbOfFin hσ).injective e₁)
  · rw [staircaseFst_of_le c hk.le, staircaseFst_of_le c' hk.le, hc, hc']

/-! ### Staircase flags as the longest chains of the grid -/

/-- A chain of `Fin (p + 1) × Fin (q + 1)` for the coordinatewise order with `p + q + 1` elements
is the set of the pairs of counts `(staircaseFst c k, staircaseSnd c k)`, `k ≤ p + q`, for some
`(p, q)`-shuffle `c`: the sum of the coordinates numbers its elements from `0` to `p + q`, and `c`
is the set of the steps at which the first coordinate goes up. -/
theorem exists_image_staircaseFst_staircaseSnd_eq {ρ : Finset (Fin (p + 1) × Fin (q + 1))}
    (hρ : IsChain (· ≤ ·) (ρ : Set (Fin (p + 1) × Fin (q + 1)))) (hρc : #ρ = p + q + 1) :
    ∃ (c : Finset (Fin (p + q))) (hc : #c = p),
      univ.image (fun k : Fin (p + q + 1) ↦
        ((⟨staircaseFst c k, staircaseFst_lt hc k⟩ : Fin (p + 1)),
          (⟨staircaseSnd c k, staircaseSnd_lt hc k⟩ : Fin (q + 1)))) = ρ := by
  classical
  obtain ⟨r, hr, hrρ, hrk⟩ := hρ.exists_strictMono_val_add_val_eq hρc
  let c : Finset (Fin (p + q)) := univ.filter fun l ↦ (r l.succ).1 ≠ (r l.castSucc).1
  have hfst : ∀ k : Fin (p + q + 1), staircaseFst c k = (r k).1 := by
    intro k
    induction k using Fin.induction with
    | zero =>
      have := hrk 0
      simp only [Fin.val_zero] at this
      simp only [Fin.val_zero, staircaseFst_zero]
      omega
    | succ l ih =>
      have hmono := (hr (Fin.castSucc_lt_succ (i := l))).le
      have h1 := Fin.le_def.1 hmono.1
      have h2 := Fin.le_def.1 hmono.2
      have e1 := hrk l.succ
      have e2 := hrk l.castSucc
      simp only [Fin.val_succ, Fin.val_castSucc] at e1 e2 ih ⊢
      rw [staircaseFst_succ, ih]
      by_cases hl : l ∈ c
      · simp only [hl, ↓reduceIte]
        have : (r l.succ).1 ≠ (r l.castSucc).1 := (mem_filter.1 hl).2
        have := Fin.val_ne_of_ne this
        omega
      · simp only [hl, ↓reduceIte]
        have : (r l.succ).1 = (r l.castSucc).1 := by simpa [c] using hl
        rw [this]
        omega
  have hc : #c = p := by
    have := hfst (Fin.last _)
    rw [Fin.val_last, staircaseFst_of_le c le_rfl] at this
    have e := hrk (Fin.last _)
    have := (r (Fin.last _)).1.isLt
    have := (r (Fin.last _)).2.isLt
    simp only [Fin.val_last] at e
    omega
  refine ⟨c, hc, ?_⟩
  have himage : univ.image r = ρ := eq_of_subset_of_card_le
    (fun x hx ↦ by obtain ⟨k, -, rfl⟩ := mem_image.1 hx; exact hrρ k)
    (by rw [card_image_of_injective _ hr.injective, card_univ, Fintype.card_fin, hρc])
  rw [← himage]
  refine image_congr fun k _ ↦ Prod.ext (Fin.ext (hfst k)) (Fin.ext ?_)
  have e := hrk k
  have := hfst k
  simp only [staircaseSnd_def]
  omega

section Relabel

variable {S' : Type*} {T' : Type*} [PartialOrder S'] [PartialOrder T']

/-- Relabelling the vertices of `σ` and `τ` along equivalences `e : S ≃ S'` and `e' : T ≃ T'`
that are strictly increasing on `σ` and on `τ` for the orders of the linear extensions relabels
the vertices of each staircase flag along `e × e'`. -/
theorem staircaseVertex_finsetCongr (e : S ≃ S') (e' : T ≃ T')
    (he : StrictMonoOn (linearExtensionEquiv.symm.trans (e.trans linearExtensionEquiv)) σ)
    (he' : StrictMonoOn (linearExtensionEquiv.symm.trans (e'.trans linearExtensionEquiv)) τ)
    (hσ : #σ = p + 1) (hτ : #τ = q + 1)
    (hσ' : #(Equiv.finsetCongr (linearExtensionEquiv.symm.trans (e.trans linearExtensionEquiv))
      σ) = p + 1)
    (hτ' : #(Equiv.finsetCongr (linearExtensionEquiv.symm.trans (e'.trans linearExtensionEquiv))
      τ) = q + 1) (hc : #c = p) (k : Fin (p + q + 1)) :
    staircaseVertex hσ' hτ' hc k =
      (linearExtensionEquiv.symm.trans ((e.prodCongr e').trans linearExtensionEquiv))
        (staircaseVertex hσ hτ hc k) := by
  rw [staircaseVertex_def, staircaseVertex_def]
  simp only [Equiv.finsetCongr_apply]
  rw [orderEmbOfFin_map_of_strictMonoOn he, orderEmbOfFin_map_of_strictMonoOn he']
  simp [coe_linearExtensionEquiv, coe_linearExtensionEquiv_symm]

/-- Relabelling the vertices of `σ` and `τ` along equivalences `e : S ≃ S'` and `e' : T ≃ T'`
that are strictly increasing on `σ` and on `τ` for the orders of the linear extensions relabels
each staircase flag along `e × e'`. -/
theorem finsetCongr_staircaseFlag (e : S ≃ S') (e' : T ≃ T')
    (he : StrictMonoOn (linearExtensionEquiv.symm.trans (e.trans linearExtensionEquiv)) σ)
    (he' : StrictMonoOn (linearExtensionEquiv.symm.trans (e'.trans linearExtensionEquiv)) τ)
    (hσ : #σ = p + 1) (hτ : #τ = q + 1)
    (hσ' : #(Equiv.finsetCongr (linearExtensionEquiv.symm.trans (e.trans linearExtensionEquiv))
      σ) = p + 1)
    (hτ' : #(Equiv.finsetCongr (linearExtensionEquiv.symm.trans (e'.trans linearExtensionEquiv))
      τ) = q + 1) (hc : #c = p) :
    Equiv.finsetCongr (linearExtensionEquiv.symm.trans ((e.prodCongr e').trans
        linearExtensionEquiv)) (staircaseFlag hσ hτ hc) = staircaseFlag hσ' hτ' hc := by
  classical
  rw [Equiv.finsetCongr_apply, staircaseFlag_def, staircaseFlag_def, map_eq_image, image_image]
  exact image_congr fun k _ ↦ (staircaseVertex_finsetCongr e e' he he' hσ hτ hσ' hτ' hc k).symm

end Relabel

section Decidable

variable [DecidableEq S] [DecidableEq T]

/-- The vertices of a staircase flag of `σ` and `τ`, read in `S × T`, lie in the grid of the
vertices of `σ` and of `τ`. -/
theorem image_ofLinearExtension_staircaseFlag_subset (hσ : #σ = p + 1) (hτ : #τ = q + 1)
    (hc : #c = p) :
    (staircaseFlag hσ hτ hc).image ofLinearExtension ⊆
      σ.image ofLinearExtension ×ˢ τ.image ofLinearExtension := by
  intro x hx
  obtain ⟨_, h, rfl⟩ := mem_image.1 hx
  obtain ⟨k, rfl⟩ := (mem_staircaseFlag hσ hτ hc).1 h
  exact mem_product.2 ⟨by simpa using mem_image_of_mem _ (orderEmbOfFin_mem σ hσ _),
    by simpa using mem_image_of_mem _ (orderEmbOfFin_mem τ hτ _)⟩

/-- The vertices of a staircase flag of the flags `σ` and `τ` form a chain of `S × T` for the
coordinatewise order. -/
theorem isChain_image_ofLinearExtension_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ)
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    IsChain (· ≤ ·)
      (((staircaseFlag hσ hτ hc).image ofLinearExtension : Finset (S × T)) : Set (S × T)) :=
  (isFlag_staircaseFlag hσ' hτ' hσ hτ hc).isChain_image_ofLinearExtension

/-- A staircase flag of sets with `p + 1` and `q + 1` elements has `#σ + #τ - 1` vertices in
`S × T`: by `IsChain.card_le_of_subset_product`, no chain of the grid `σ × τ` has more. -/
theorem card_image_ofLinearExtension_staircaseFlag (hσ : #σ = p + 1) (hτ : #τ = q + 1)
    (hc : #c = p) :
    #((staircaseFlag hσ hτ hc).image ofLinearExtension) + 1 = #σ + #τ := by
  rw [card_image_of_injective _ ofLinearExtension_injective, card_staircaseFlag, hσ, hτ]
  omega

/-- Let `σ` and `τ` be flags of `S` and `T` with `p + 1` and `q + 1` vertices. Every chain of the
grid of their vertices in `S × T`, for the coordinatewise order, with `#σ + #τ - 1` elements is
the set of vertices of the staircase flag of `σ` and `τ` along exactly one `(p, q)`-shuffle `c`.
Together with `isChain_image_ofLinearExtension_staircaseFlag`,
`image_ofLinearExtension_staircaseFlag_subset` and `card_image_ofLinearExtension_staircaseFlag`,
the staircase flags are exactly the longest chains of the grid. -/
theorem existsUnique_image_ofLinearExtension_staircaseFlag_eq (hσ' : IsFlag σ)
    (hτ' : IsFlag τ) (hσ : #σ = p + 1) (hτ : #τ = q + 1) {ρ : Finset (S × T)}
    (hρ : IsChain (· ≤ ·) (ρ : Set (S × T)))
    (hρst : ρ ⊆ σ.image ofLinearExtension ×ˢ τ.image ofLinearExtension)
    (hρc : #ρ + 1 = #σ + #τ) :
    ∃! c : Finset (Fin (p + q)), ∃ hc : #c = p,
      (staircaseFlag hσ hτ hc).image ofLinearExtension = ρ := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun c c' ⟨hc, h⟩ ⟨hc', h'⟩ ↦
    (staircaseFlag_inj hσ' hτ' hσ hτ hc hc').1
      (image_injective ofLinearExtension_injective (h.trans h'.symm))
  -- The vertices `(sᵢ, tⱼ)` of the grid, indexed by `(i, j)`.
  let e : Fin (p + 1) × Fin (q + 1) → S × T := fun x ↦
    (ofLinearExtension (σ.orderEmbOfFin hσ x.1), ofLinearExtension (τ.orderEmbOfFin hτ x.2))
  have hu := hσ'.strictMono_orderEmbOfFin hσ
  have hv := hτ'.strictMono_orderEmbOfFin hτ
  have he : ∀ x y, e x ≤ e y ↔ x ≤ y := fun x y ↦
    and_congr hu.le_iff_le hv.le_iff_le
  have heinj : Function.Injective e := fun x y h ↦
    le_antisymm ((he x y).1 h.le) ((he y x).1 h.ge)
  have hgrid : σ.image ofLinearExtension ×ˢ τ.image ofLinearExtension = univ.image e := by
    rw [← univ_product_univ, ← image_orderEmbOfFin_univ σ hσ, ← image_orderEmbOfFin_univ τ hτ,
      image_image, image_image, ← prodMap_image_product]
    -- The two sides differ only by unfolding the local definition `e`.
    rfl
  obtain ⟨ρ', -, himage⟩ := subset_image_iff.1 (hgrid ▸ hρst)
  have hρ' : IsChain (· ≤ ·) (ρ' : Set (Fin (p + 1) × Fin (q + 1))) := by
    intro x hx y hy hxy
    have := hρ (himage ▸ mem_image_of_mem e hx) (himage ▸ mem_image_of_mem e hy) (heinj.ne hxy)
    exact this.imp (he x y).1 (he y x).1
  have hρ'c : #ρ' = p + q + 1 := by
    rw [← card_image_of_injective _ heinj, himage]
    omega
  obtain ⟨c, hc, hc'⟩ := exists_image_staircaseFst_staircaseSnd_eq hρ' hρ'c
  refine ⟨c, hc, ?_⟩
  rw [← himage, ← hc', image_image, staircaseFlag_def, image_image]
  exact image_congr fun k _ ↦ Prod.ext (ofLinearExtension_staircaseVertex_fst hσ hτ hc k)
    (ofLinearExtension_staircaseVertex_snd hσ hτ hc k)


end Decidable

/-! ### Faces at a corner -/

section Corner

variable {c : Finset (Fin (p + (q + 1)))}

/-- Exchanging the steps `k` and `k + 1` of a staircase keeps every vertex but the one after
`k + 1` steps. The shuffle has `p + q + 1` steps, written `p + (q + 1)` so that the exchange of
two positions of `Fin (p + q + 1)` applies to it. -/
lemma staircaseVertex_map_swap (hσ : #σ = p + 1) (hτ : #τ = q + 1 + 1) (hc : #c = p)
    (k : Fin (p + q)) (hc' : #(c.map (Equiv.swap k.castSucc k.succ).toEmbedding) = p)
    {j : Fin (p + (q + 1) + 1)} (hj : j ≠ k.succ.castSucc) :
    staircaseVertex hσ hτ hc' j = staircaseVertex hσ hτ hc j := by
  have hj' : j.val ≠ k.val + 1 := fun h ↦ hj (Fin.ext (by simp [h]))
  simp only [staircaseVertex_def, staircaseFst_map_swap c k hj', staircaseSnd_map_swap c k hj']

/-- Removing the vertex after `k + 1` steps from the staircase flag along `c` gives the same face
as removing it from the staircase flag along the shuffle that exchanges the steps `k` and
`k + 1`. When exactly one of these two steps is in `c`, that vertex is a corner of the path and
the two shuffles differ, with opposite signs (`Finset.sign_shufflePerm_map_swap`); otherwise
they are equal. -/
lemma erase_staircaseFlag_map_swap (hσ : #σ = p + 1) (hτ : #τ = q + 1 + 1) (hc : #c = p)
    (k : Fin (p + q)) (hc' : #(c.map (Equiv.swap k.castSucc k.succ).toEmbedding) = p) :
    (staircaseFlag hσ hτ hc').erase (staircaseVertex hσ hτ hc' k.succ.castSucc) =
      (staircaseFlag hσ hτ hc).erase (staircaseVertex hσ hτ hc k.succ.castSucc) := by
  rw [staircaseFlag_def, staircaseFlag_def, ← image_erase (staircaseVertex_injective _ _ _),
    ← image_erase (staircaseVertex_injective _ _ _)]
  exact image_congr fun j hj ↦ staircaseVertex_map_swap hσ hτ hc k hc' (ne_of_mem_erase hj)

end Corner

/-! ### Faces inside a run of steps in one factor -/

/-- Removing the `k`-th vertex of a staircase flag leaves the vertices numbered `k.succAbove l`. -/
lemma staircaseFlag_erase_staircaseVertex (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p)
    (k : Fin (p + q + 1)) :
    (staircaseFlag hσ hτ hc).erase (staircaseVertex hσ hτ hc k) =
      univ.image fun l ↦ staircaseVertex hσ hτ hc (k.succAbove l) := by
  rw [staircaseFlag_def, ← image_erase (staircaseVertex_injective hσ hτ hc), ← compl_singleton,
    ← Fin.image_succAbove_univ, image_image, Function.comp_def]

/-- Inserting a step in the second factor at position `k` into a `(p, q)`-shuffle `c` whose
step `k`, if there is one, is also in the second factor, and removing the vertex after the
inserted step from the staircase flag along the new shuffle, gives the staircase flag along `c`
of `σ` and of `τ` with its vertex `t_(j + 1)` removed, `j` being `staircaseSnd c k`. -/
theorem staircaseFlag_map_succAboveEmb_erase_succ (hσ : #σ = p + 1) (hτ : #τ = q + 1 + 1)
    (hc : #c = p) (k : Fin (p + q + 1)) (hk : ∀ l : Fin (p + q), l.val = k.val → l ∉ c)
    (hc' : #(c.map k.succAboveEmb) = p)
    (hτ' : #(τ.erase (τ.orderEmbOfFin hτ
      ⟨staircaseSnd c k + 1, Nat.succ_lt_succ (staircaseSnd_lt hc k)⟩)) = q + 1) :
    (staircaseFlag hσ hτ hc').erase (staircaseVertex hσ hτ hc' k.succ) =
      staircaseFlag hσ hτ' hc := by
  rw [staircaseFlag_erase_staircaseVertex, staircaseFlag_def]
  congr 1
  funext l
  rw [staircaseVertex_def, staircaseVertex_def, orderEmbOfFin_erase_orderEmbOfFin]
  have h₁ : l.val ≤ k.val → staircaseSnd c l ≤ staircaseSnd c k := fun h ↦
    monotone_staircaseSnd c h
  have h₂ : k.val < l.val → staircaseSnd c k + 1 ≤ staircaseSnd c l := fun h ↦ by
    have hk' : k.val < p + q := lt_of_lt_of_le h (Nat.lt_succ_iff.1 l.isLt)
    rw [← staircaseSnd_succ_of_notMem c (hk ⟨k, hk'⟩ rfl)]
    exact monotone_staircaseSnd c h
  congr 4 <;> refine Fin.ext ?_ <;>
    simp only [staircaseFst_map_succAboveEmb, staircaseSnd_map_succAboveEmb, Fin.val_succAbove,
      Fin.val_succ] <;>
    split_ifs <;> first | rfl | omega

/-- Inserting a step in the second factor at position `k` into a `(p, q)`-shuffle `c` whose
step `k - 1`, if there is one, is also in the second factor, and removing the vertex before the
inserted step from the staircase flag along the new shuffle, gives the staircase flag along `c`
of `σ` and of `τ` with its vertex `t_j` removed, `j` being `staircaseSnd c k`. -/
theorem staircaseFlag_map_succAboveEmb_erase_castSucc (hσ : #σ = p + 1) (hτ : #τ = q + 1 + 1)
    (hc : #c = p) (k : Fin (p + q + 1)) (hk : ∀ l : Fin (p + q), l.val + 1 = k.val → l ∉ c)
    (hc' : #(c.map k.succAboveEmb) = p)
    (hτ' : #(τ.erase (τ.orderEmbOfFin hτ
      ⟨staircaseSnd c k, Nat.lt_succ_of_lt (staircaseSnd_lt hc k)⟩)) = q + 1) :
    (staircaseFlag hσ hτ hc').erase (staircaseVertex hσ hτ hc' k.castSucc) =
      staircaseFlag hσ hτ' hc := by
  rw [staircaseFlag_erase_staircaseVertex, staircaseFlag_def]
  congr 1
  funext l
  rw [staircaseVertex_def, staircaseVertex_def, orderEmbOfFin_erase_orderEmbOfFin]
  have h₁ : k.val ≤ l.val → staircaseSnd c k ≤ staircaseSnd c l := fun h ↦
    monotone_staircaseSnd c h
  have h₂ : l.val < k.val → staircaseSnd c l + 1 ≤ staircaseSnd c k := fun h ↦ by
    have hk' : k.val - 1 < p + q := by omega
    have e := staircaseSnd_succ_of_notMem c
      (hk ⟨k.val - 1, hk'⟩ (show k.val - 1 + 1 = k.val by omega))
    simp only [show k.val - 1 + 1 = k.val by omega] at e
    rw [e]
    exact Nat.succ_le_succ (monotone_staircaseSnd c (show l.val ≤ k.val - 1 by omega))
  congr 4 <;> refine Fin.ext ?_ <;>
    simp only [staircaseFst_map_succAboveEmb, staircaseSnd_map_succAboveEmb, Fin.val_succAbove,
      Fin.val_castSucc] <;>
    split_ifs <;> first | rfl | omega

/-- Inserting a step in the first factor at position `k` into a `(p, q)`-shuffle `c` whose
step `k`, if there is one, is also in the first factor, and removing the vertex after the
inserted step from the staircase flag along the new shuffle, gives the staircase flag along `c`
of `σ` with its vertex `s_(i + 1)` removed and of `τ`, `i` being `staircaseFst c k`. The new
shuffle is a subset of `Fin (p + q + 1)`, renamed into `Fin (p + 1 + q)` by `finCongr`. -/
theorem staircaseFlag_insert_map_succAboveEmb_erase_succ (hσ : #σ = p + 1 + 1)
    (hτ : #τ = q + 1) (hc : #c = p) (k : Fin (p + q + 1))
    (hk : ∀ l : Fin (p + q), l.val = k.val → l ∈ c)
    (hc' : #((insert k (c.map k.succAboveEmb)).map
      (finCongr (Nat.add_right_comm p q 1)).toEmbedding) = p + 1)
    (hσ' : #(σ.erase (σ.orderEmbOfFin hσ
      ⟨staircaseFst c k + 1, Nat.succ_lt_succ (staircaseFst_lt hc k)⟩)) = p + 1) :
    (staircaseFlag hσ hτ hc').erase
        (staircaseVertex hσ hτ hc' (Fin.cast (by omega) k.succ)) =
      staircaseFlag hσ' hτ hc := by
  rw [staircaseFlag_erase_staircaseVertex, staircaseFlag_def,
    ← map_univ_equiv (finCongr (Nat.add_right_comm p q 1)), map_eq_image _ univ, image_image]
  congr 1
  funext l
  simp only [Function.comp_apply, Equiv.coe_toEmbedding]
  rw [staircaseVertex_def, staircaseVertex_def, orderEmbOfFin_erase_orderEmbOfFin]
  have h₁ : l.val ≤ k.val → staircaseFst c l ≤ staircaseFst c k := fun h ↦
    monotone_staircaseFst c h
  have h₂ : k.val < l.val → staircaseFst c k + 1 ≤ staircaseFst c l := fun h ↦ by
    have hk' : k.val < p + q := lt_of_lt_of_le h (Nat.lt_succ_iff.1 l.isLt)
    rw [← (mem_iff_staircaseFst_succ c _).1 (hk ⟨k, hk'⟩ rfl)]
    exact monotone_staircaseFst c h
  congr 4 <;> refine Fin.ext ?_ <;>
    simp only [staircaseFst_map_finCongr, staircaseSnd_map_finCongr,
      staircaseFst_insert_map_succAboveEmb, staircaseSnd_insert_map_succAboveEmb, Fin.val_succAbove,
      Fin.val_succ, Fin.val_cast, finCongr_apply] <;>
    split_ifs <;> first | rfl | omega

/-- Inserting a step in the first factor at position `k` into a `(p, q)`-shuffle `c` whose
step `k - 1`, if there is one, is also in the first factor, and removing the vertex before the
inserted step from the staircase flag along the new shuffle, gives the staircase flag along `c`
of `σ` with its vertex `s_i` removed and of `τ`, `i` being `staircaseFst c k`. The new shuffle
is a subset of `Fin (p + q + 1)`, renamed into `Fin (p + 1 + q)` by `finCongr`. -/
theorem staircaseFlag_insert_map_succAboveEmb_erase_castSucc (hσ : #σ = p + 1 + 1)
    (hτ : #τ = q + 1) (hc : #c = p) (k : Fin (p + q + 1))
    (hk : ∀ l : Fin (p + q), l.val + 1 = k.val → l ∈ c)
    (hc' : #((insert k (c.map k.succAboveEmb)).map
      (finCongr (Nat.add_right_comm p q 1)).toEmbedding) = p + 1)
    (hσ' : #(σ.erase (σ.orderEmbOfFin hσ
      ⟨staircaseFst c k, Nat.lt_succ_of_lt (staircaseFst_lt hc k)⟩)) = p + 1) :
    (staircaseFlag hσ hτ hc').erase
        (staircaseVertex hσ hτ hc' (Fin.cast (by omega) k.castSucc)) =
      staircaseFlag hσ' hτ hc := by
  rw [staircaseFlag_erase_staircaseVertex, staircaseFlag_def,
    ← map_univ_equiv (finCongr (Nat.add_right_comm p q 1)), map_eq_image _ univ, image_image]
  congr 1
  funext l
  simp only [Function.comp_apply, Equiv.coe_toEmbedding]
  rw [staircaseVertex_def, staircaseVertex_def, orderEmbOfFin_erase_orderEmbOfFin]
  have h₁ : k.val ≤ l.val → staircaseFst c k ≤ staircaseFst c l := fun h ↦
    monotone_staircaseFst c h
  have h₂ : l.val < k.val → staircaseFst c l + 1 ≤ staircaseFst c k := fun h ↦ by
    have hk' : k.val - 1 < p + q := by omega
    have e := (mem_iff_staircaseFst_succ c _).1
      (hk ⟨k.val - 1, hk'⟩ (show k.val - 1 + 1 = k.val by omega))
    simp only [show k.val - 1 + 1 = k.val by omega] at e
    rw [e]
    exact Nat.succ_le_succ (monotone_staircaseFst c (show l.val ≤ k.val - 1 by omega))
  congr 4 <;> refine Fin.ext ?_ <;>
    simp only [staircaseFst_map_finCongr, staircaseSnd_map_finCongr,
      staircaseFst_insert_map_succAboveEmb, staircaseSnd_insert_map_succAboveEmb, Fin.val_succAbove,
      Fin.val_castSucc, Fin.val_cast, finCongr_apply] <;>
    split_ifs <;> first | rfl | omega

/-! ### Faces of `σ` and `τ` at an explicit vertex -/

/-- Inserting a step in the first factor at the start of a `(p, q)`-shuffle `c`, and removing the
first vertex from the staircase flag along the new shuffle, gives the staircase flag along `c` of
`σ` with its vertex `s₀` removed and of `τ`. The new shuffle is a subset of `Fin (p + q + 1)`,
renamed into `Fin (p + 1 + q)` by `finCongr`. -/
theorem staircaseFlag_insert_map_succAboveEmb_zero_erase_zero (hσ : #σ = p + 1 + 1)
    (hτ : #τ = q + 1) (hc : #c = p)
    (hc' : #((insert 0 (c.map (0 : Fin (p + q + 1)).succAboveEmb)).map
      (finCongr (Nat.add_right_comm p q 1)).toEmbedding) = p + 1)
    (hσ' : #(σ.erase (σ.orderEmbOfFin hσ 0)) = p + 1) :
    (staircaseFlag hσ hτ hc').erase (staircaseVertex hσ hτ hc' 0) = staircaseFlag hσ' hτ hc := by
  have e : (⟨staircaseFst c (0 : Fin (p + q + 1)), Nat.lt_succ_of_lt (staircaseFst_lt hc 0)⟩ :
      Fin (p + 1 + 1)) = 0 := Fin.ext (by simp [staircaseFst_zero])
  have h := staircaseFlag_insert_map_succAboveEmb_erase_castSucc hσ hτ hc 0
    (fun l hl ↦ absurd hl (by simp)) hc' (e ▸ hσ')
  convert h using 3 <;> first | exact Fin.ext (by simp) | rw [e]

/-- Inserting a step in the first factor into a `(p, q)`-shuffle `c` at the position
`k = staircaseStep hc j` of its step from `sⱼ` to `s_(j + 1)` (or at its end if `j = p`), and
removing the vertex after the inserted step from the staircase flag along the new shuffle, gives
the staircase flag along `c` of `σ` with its vertex `s_(j + 1)` removed and of `τ`. The new
shuffle is a subset of `Fin (p + q + 1)`, renamed into `Fin (p + 1 + q)` by `finCongr`; by
`mem_insert_map_succAboveEmb_staircaseStep`, the removed vertex is not a corner. -/
theorem staircaseFlag_insert_map_succAboveEmb_staircaseStep_erase_succ
    (hσ : #σ = p + 1 + 1) (hτ : #τ = q + 1) (hc : #c = p) (j : Fin (p + 1))
    (hc' : #((insert (staircaseStep hc j) (c.map (staircaseStep hc j).succAboveEmb)).map
      (finCongr (Nat.add_right_comm p q 1)).toEmbedding) = p + 1)
    (hσ' : #(σ.erase (σ.orderEmbOfFin hσ j.succ)) = p + 1) :
    (staircaseFlag hσ hτ hc').erase
        (staircaseVertex hσ hτ hc' (Fin.cast (by omega) (staircaseStep hc j).succ)) =
      staircaseFlag hσ' hτ hc := by
  have e : (⟨staircaseFst c (staircaseStep hc j) + 1,
      Nat.succ_lt_succ (staircaseFst_lt hc _)⟩ : Fin (p + 1 + 1)) = j.succ :=
    Fin.ext (by simp)
  have h := staircaseFlag_insert_map_succAboveEmb_erase_succ hσ hτ hc _
    (fun l hl ↦ mem_of_val_eq_staircaseStep hc j hl) hc' (e ▸ hσ')
  convert h using 3
  rw [e]

/-- Inserting a step in the second factor at the start of a `(p, q)`-shuffle `c`, and removing the
first vertex from the staircase flag along the new shuffle, gives the staircase flag along `c` of
`σ` and of `τ` with its vertex `t₀` removed. -/
theorem staircaseFlag_map_succAboveEmb_zero_erase_zero (hσ : #σ = p + 1) (hτ : #τ = q + 1 + 1)
    (hc : #c = p) (hc' : #(c.map (0 : Fin (p + q + 1)).succAboveEmb) = p)
    (hτ' : #(τ.erase (τ.orderEmbOfFin hτ 0)) = q + 1) :
    (staircaseFlag hσ hτ hc').erase (staircaseVertex hσ hτ hc' 0) = staircaseFlag hσ hτ' hc := by
  have e : (⟨staircaseSnd c (0 : Fin (p + q + 1)), Nat.lt_succ_of_lt (staircaseSnd_lt hc 0)⟩ :
      Fin (q + 1 + 1)) = 0 := Fin.ext (by simp [staircaseSnd_zero])
  have h := staircaseFlag_map_succAboveEmb_erase_castSucc hσ hτ hc 0
    (fun l hl ↦ absurd hl (by simp)) hc' (e ▸ hτ')
  convert h using 3 <;> first | exact Fin.ext (by simp) | rw [e]

/-- Inserting a step in the second factor into a `(p, q)`-shuffle `c` at the position
`k = staircaseStep (card_compl_of_card_eq hc rfl) j` of its step from `tⱼ` to `t_(j + 1)` (or at its
end if `j = q`), and removing the vertex after the inserted step from the staircase flag along the
new shuffle, gives the staircase flag along `c` of `σ` and of `τ` with its vertex `t_(j + 1)`
removed. By `notMem_map_succAboveEmb_staircaseStep_compl`, the removed vertex is not a corner. -/
theorem staircaseFlag_map_succAboveEmb_staircaseStep_compl_erase_succ (hσ : #σ = p + 1)
    (hτ : #τ = q + 1 + 1) (hc : #c = p) (j : Fin (q + 1))
    (hc' : #(c.map (staircaseStep (card_compl_of_card_eq hc rfl) j).succAboveEmb) = p)
    (hτ' : #(τ.erase (τ.orderEmbOfFin hτ j.succ)) = q + 1) :
    (staircaseFlag hσ hτ hc').erase
        (staircaseVertex hσ hτ hc' (staircaseStep (card_compl_of_card_eq hc rfl) j).succ) =
      staircaseFlag hσ hτ' hc := by
  have e : (⟨staircaseSnd c (staircaseStep (card_compl_of_card_eq hc rfl) j) + 1,
      Nat.succ_lt_succ (staircaseSnd_lt hc _)⟩ : Fin (q + 1 + 1)) = j.succ :=
    Fin.ext (by simp)
  have h := staircaseFlag_map_succAboveEmb_erase_succ hσ hτ hc _
    (fun l hl ↦ mem_compl.1 (mem_of_val_eq_staircaseStep _ j hl)) hc' (e ▸ hτ')
  convert h using 3
  rw [e]

end IntervalDiagram

end TauCeti
