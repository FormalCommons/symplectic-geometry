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
import TauCeti.Data.Fin.Basic
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Data.Finset.Sort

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
* `TauCeti.IntervalDiagram.prodEquiv_flagInterval_staircaseFlag`: it spans the interval of
  `S × T` that corresponds to the pair of intervals spanned by `σ` and `τ`.
* `TauCeti.IntervalDiagram.staircaseFlag_inj`: distinct shuffles give distinct staircase flags.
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
* `TauCeti.IntervalDiagram.staircaseFstStep`, `TauCeti.IntervalDiagram.staircaseSndStep`: the
  position of the step from the `j`-th to the `(j + 1)`-th vertex of `σ` or of `τ`, or the end of
  the path. Inserting a step in the same factor there and removing the vertex after it, or
  inserting a step at the start and removing the first vertex, turns the staircase flag of `σ`
  and `τ` along `c` into that of a face of `σ` or of `τ` along `c`
  (`TauCeti.IntervalDiagram.staircaseFlag_insert_map_succAboveEmb_staircaseFstStep_erase_succ`,
  `TauCeti.IntervalDiagram.staircaseFlag_insert_map_succAboveEmb_zero_erase_zero` and their
  companions for `τ`), and the removed vertex is not a corner of the new path
  (`TauCeti.IntervalDiagram.mem_insert_map_succAboveEmb_staircaseFstStep`,
  `TauCeti.IntervalDiagram.notMem_map_succAboveEmb_staircaseSndStep`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix A.7.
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

end Count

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
    (linearExtensionEquiv.symm.injective (by simpa only [coe_linearExtensionEquiv_symm] using e)))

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
    (by simp [card_compl, hc]))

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

/-- A staircase flag of `σ` and `τ` spans the interval `[(s₀, t₀), (sₚ, t_q)]` of `S × T`, which
corresponds to the pair of the intervals `[s₀, sₚ]` and `[t₀, t_q]` spanned by `σ` and `τ`.
With `tensor_obj`, it gives the value `A[s₀, sₚ] ⊗ B[t₀, t_q]` of the product `tensor A B` of
interval diagrams on the staircase flag. -/
lemma prodEquiv_flagInterval_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ)
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    NonemptyInterval.prodEquiv (flagInterval (isFlag_staircaseFlag hσ' hτ' hσ hτ hc)) =
      (flagInterval hσ', flagInterval hτ') := by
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

/-- The position of the step of the shuffle `c` from `sⱼ` to `s_(j + 1)`, the `j`-th of its steps
taken in the first factor, or `p + q`, the end of the path, if `j = p`. -/
def staircaseFstStep (hc : #c = p) (j : Fin (p + 1)) : Fin (p + q + 1) :=
  if h : j.val < p then (c.orderEmbOfFin hc ⟨j, h⟩).castSucc else Fin.last _

lemma staircaseFstStep_def (hc : #c = p) (j : Fin (p + 1)) :
    staircaseFstStep hc j =
      if h : j.val < p then (c.orderEmbOfFin hc ⟨j, h⟩).castSucc else Fin.last _ := (rfl)

lemma staircaseFstStep_of_lt (hc : #c = p) {j : Fin (p + 1)} (h : j.val < p) :
    staircaseFstStep hc j = (c.orderEmbOfFin hc ⟨j, h⟩).castSucc := by
  simp only [staircaseFstStep_def, h, ↓reduceDIte]

@[simp]
lemma staircaseFstStep_last (hc : #c = p) : staircaseFstStep hc (Fin.last p) = Fin.last _ := by
  simp [staircaseFstStep_def]

/-- Before the step `staircaseFstStep hc j`, the path has taken `j` steps in the first factor. -/
@[simp]
lemma staircaseFst_staircaseFstStep (hc : #c = p) (j : Fin (p + 1)) :
    staircaseFst c (staircaseFstStep hc j) = j := by
  rw [staircaseFstStep_def]
  split_ifs with h
  · rw [staircaseFst_def, Fin.val_castSucc]
    simpa only [Fin.lt_def] using card_filter_lt_orderEmbOfFin c hc ⟨j, h⟩
  · rw [Fin.val_last, staircaseFst_of_le c le_rfl, hc]
    omega

/-- The step at the position `staircaseFstStep hc j`, if there is one, is taken in the first
factor. -/
lemma mem_of_val_eq_staircaseFstStep (hc : #c = p) (j : Fin (p + 1)) {l : Fin (p + q)}
    (hl : l.val = (staircaseFstStep hc j).val) : l ∈ c := by
  rw [staircaseFstStep_def] at hl
  split_ifs at hl with h
  · rw [Fin.val_castSucc, ← Fin.ext_iff] at hl
    exact hl ▸ orderEmbOfFin_mem c hc _
  · exact absurd hl (by simp [l.isLt.ne])

/-- Inserting a step in the first factor at `k = staircaseFstStep hc j` gives a shuffle whose steps
at `k` and `k + 1`, those next to the vertex after `k + 1` steps, are both taken in the first
factor: that vertex is not a corner of the path. -/
lemma mem_insert_map_succAboveEmb_staircaseFstStep (hc : #c = p) (j : Fin (p + 1))
    {l : Fin (p + q + 1)}
    (hl : l.val = (staircaseFstStep hc j).val ∨ l.val = (staircaseFstStep hc j).val + 1) :
    l ∈ insert (staircaseFstStep hc j) (c.map (staircaseFstStep hc j).succAboveEmb) := by
  rcases hl with hl | hl
  · exact mem_insert.2 (Or.inl (Fin.ext hl))
  · have hk : (staircaseFstStep hc j).val < p + q := by omega
    refine mem_insert_of_mem (mem_map.2 ⟨⟨_, hk⟩, mem_of_val_eq_staircaseFstStep hc j rfl, ?_⟩)
    refine Fin.ext ?_
    simp only [Fin.coe_succAboveEmb, Fin.val_succAbove]
    split_ifs <;> omega

/-- The position of the step of the shuffle `c` from `tⱼ` to `t_(j + 1)`, the `j`-th of its steps
taken in the second factor, or `p + q`, the end of the path, if `j = q`. -/
def staircaseSndStep (hc : #c = p) (j : Fin (q + 1)) : Fin (p + q + 1) :=
  if h : j.val < q then
    (cᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hc]; omega) ⟨j, h⟩).castSucc
  else Fin.last _

lemma staircaseSndStep_def (hc : #c = p) (j : Fin (q + 1)) :
    staircaseSndStep hc j = if h : j.val < q then
      (cᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hc]; omega) ⟨j, h⟩).castSucc
    else Fin.last _ := (rfl)

lemma staircaseSndStep_of_lt (hc : #c = p) {j : Fin (q + 1)} (h : j.val < q) :
    staircaseSndStep hc j =
      (cᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, hc]; omega) ⟨j, h⟩).castSucc := by
  simp only [staircaseSndStep_def, h, ↓reduceDIte]

@[simp]
lemma staircaseSndStep_last (hc : #c = p) : staircaseSndStep hc (Fin.last q) = Fin.last _ := by
  simp [staircaseSndStep_def]

/-- Before the step `staircaseSndStep hc j`, the path has taken `j` steps in the second factor. -/
@[simp]
lemma staircaseSnd_staircaseSndStep (hc : #c = p) (j : Fin (q + 1)) :
    staircaseSnd c (staircaseSndStep hc j) = j := by
  rw [staircaseSndStep_def]
  split_ifs with h
  · rw [staircaseSnd_eq_card c (Nat.lt_succ_iff.1 (Fin.isLt _)), Fin.val_castSucc]
    simpa only [Fin.lt_def] using card_filter_lt_orderEmbOfFin cᶜ _ ⟨j, h⟩
  · rw [Fin.val_last, staircaseSnd_of_le c le_rfl, hc]
    omega

/-- The step at the position `staircaseSndStep hc j`, if there is one, is taken in the second
factor. -/
lemma notMem_of_val_eq_staircaseSndStep (hc : #c = p) (j : Fin (q + 1)) {l : Fin (p + q)}
    (hl : l.val = (staircaseSndStep hc j).val) : l ∉ c := by
  rw [staircaseSndStep_def] at hl
  split_ifs at hl with h
  · rw [Fin.val_castSucc, ← Fin.ext_iff] at hl
    exact mem_compl.1 (hl ▸ orderEmbOfFin_mem _ _ _)
  · exact absurd hl (by simp [l.isLt.ne])

/-- Inserting a step in the second factor at `k = staircaseSndStep hc j` gives a shuffle whose
steps at `k` and `k + 1`, those next to the vertex after `k + 1` steps, are both taken in the
second factor: that vertex is not a corner of the path. -/
lemma notMem_map_succAboveEmb_staircaseSndStep (hc : #c = p) (j : Fin (q + 1))
    {l : Fin (p + q + 1)}
    (hl : l.val = (staircaseSndStep hc j).val ∨ l.val = (staircaseSndStep hc j).val + 1) :
    l ∉ c.map (staircaseSndStep hc j).succAboveEmb := by
  simp only [mem_map, Fin.coe_succAboveEmb, not_exists, not_and]
  intro l' hl' e
  subst e
  rcases lt_or_ge l'.castSucc (staircaseSndStep hc j) with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.val_castSucc] at hl
    rw [Fin.lt_def, Fin.val_castSucc] at h
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.val_succ] at hl
    rw [Fin.le_def, Fin.val_castSucc] at h
    exact notMem_of_val_eq_staircaseSndStep hc j (by omega) hl'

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
`k = staircaseFstStep hc j` of its step from `sⱼ` to `s_(j + 1)` (or at its end if `j = p`), and
removing the vertex after the inserted step from the staircase flag along the new shuffle, gives
the staircase flag along `c` of `σ` with its vertex `s_(j + 1)` removed and of `τ`. The new
shuffle is a subset of `Fin (p + q + 1)`, renamed into `Fin (p + 1 + q)` by `finCongr`; by
`mem_insert_map_succAboveEmb_staircaseFstStep`, the removed vertex is not a corner. -/
theorem staircaseFlag_insert_map_succAboveEmb_staircaseFstStep_erase_succ
    (hσ : #σ = p + 1 + 1) (hτ : #τ = q + 1) (hc : #c = p) (j : Fin (p + 1))
    (hc' : #((insert (staircaseFstStep hc j) (c.map (staircaseFstStep hc j).succAboveEmb)).map
      (finCongr (Nat.add_right_comm p q 1)).toEmbedding) = p + 1)
    (hσ' : #(σ.erase (σ.orderEmbOfFin hσ j.succ)) = p + 1) :
    (staircaseFlag hσ hτ hc').erase
        (staircaseVertex hσ hτ hc' (Fin.cast (by omega) (staircaseFstStep hc j).succ)) =
      staircaseFlag hσ' hτ hc := by
  have e : (⟨staircaseFst c (staircaseFstStep hc j) + 1,
      Nat.succ_lt_succ (staircaseFst_lt hc _)⟩ : Fin (p + 1 + 1)) = j.succ :=
    Fin.ext (by simp)
  have h := staircaseFlag_insert_map_succAboveEmb_erase_succ hσ hτ hc _
    (fun l hl ↦ mem_of_val_eq_staircaseFstStep hc j hl) hc' (e ▸ hσ')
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
`k = staircaseSndStep hc j` of its step from `tⱼ` to `t_(j + 1)` (or at its end if `j = q`), and
removing the vertex after the inserted step from the staircase flag along the new shuffle, gives
the staircase flag along `c` of `σ` and of `τ` with its vertex `t_(j + 1)` removed. By
`notMem_map_succAboveEmb_staircaseSndStep`, the removed vertex is not a corner. -/
theorem staircaseFlag_map_succAboveEmb_staircaseSndStep_erase_succ (hσ : #σ = p + 1)
    (hτ : #τ = q + 1 + 1) (hc : #c = p) (j : Fin (q + 1))
    (hc' : #(c.map (staircaseSndStep hc j).succAboveEmb) = p)
    (hτ' : #(τ.erase (τ.orderEmbOfFin hτ j.succ)) = q + 1) :
    (staircaseFlag hσ hτ hc').erase (staircaseVertex hσ hτ hc' (staircaseSndStep hc j).succ) =
      staircaseFlag hσ hτ' hc := by
  have e : (⟨staircaseSnd c (staircaseSndStep hc j) + 1,
      Nat.succ_lt_succ (staircaseSnd_lt hc _)⟩ : Fin (q + 1 + 1)) = j.succ :=
    Fin.ext (by simp)
  have h := staircaseFlag_map_succAboveEmb_erase_succ hσ hτ hc _
    (fun l hl ↦ notMem_of_val_eq_staircaseSndStep hc j hl) hc' (e ▸ hτ')
  convert h using 3
  rw [e]

end IntervalDiagram

end TauCeti
