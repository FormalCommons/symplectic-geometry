/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Data.Finset.Sort
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import SymplecticGeometry.Order.Interval.Basic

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
(`staircaseSnd c k`), so it stands at `(sᵢ, t_(k - i))` (`staircaseVertex`).

## Main definitions

* `TauCeti.IntervalDiagram.staircaseFst`, `TauCeti.IntervalDiagram.staircaseSnd`: the numbers of
  steps in each factor among the first `k` steps.
* `TauCeti.IntervalDiagram.staircaseVertex`: the `k`-th vertex of the staircase flag.
* `TauCeti.IntervalDiagram.staircaseFlag`: the staircase flag of `σ` and `τ` along the shuffle
  `c`, a finite set of `LinearExtension (S × T)`.

## Main results

* `TauCeti.IntervalDiagram.isFlag_staircaseFlag`, `TauCeti.IntervalDiagram.card_staircaseFlag`:
  a staircase flag is a flag with `p + q + 1` vertices.
* `TauCeti.IntervalDiagram.orderEmbOfFin_staircaseFlag`: its `k`-th vertex in the order of the
  linear extension is `staircaseVertex … k`.
* `TauCeti.IntervalDiagram.prodEquiv_flagInterval_staircaseFlag`: it spans the interval of
  `S × T` that corresponds to the pair of intervals spanned by `σ` and `τ`.
* `TauCeti.IntervalDiagram.staircaseFlag_inj`: distinct shuffles give distinct staircase flags.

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
the number of positions before `k` that are not in `c` (`staircaseSnd_eq_card`); for the shuffle
`c` of a staircase, the number of steps taken in the second factor among the first `k` steps. -/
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

lemma staircaseFst_le_self (k : ℕ) : staircaseFst c k ≤ k := by
  rw [staircaseFst_def, ← card_range k]
  exact card_le_card_of_injOn Fin.val (fun l hl ↦ by simpa using (mem_filter.1 hl).2)
    Fin.val_injective.injOn

@[simp]
lemma staircaseFst_add_staircaseSnd (k : ℕ) : staircaseFst c k + staircaseSnd c k = k := by
  have := staircaseFst_le_self c k
  rw [staircaseSnd_def]
  omega

lemma staircaseFst_le_card (k : ℕ) : staircaseFst c k ≤ #c :=
  card_filter_le _ _

lemma staircaseFst_of_le {k : ℕ} (hk : n ≤ k) : staircaseFst c k = #c := by
  rw [staircaseFst_def, filter_true_of_mem fun l _ ↦ l.isLt.trans_le hk]

lemma staircaseSnd_of_le {k : ℕ} (hk : n ≤ k) : staircaseSnd c k = k - #c := by
  rw [staircaseSnd_def, staircaseFst_of_le c hk]

/-- One more step adds one to the count of the first factor if it is a position of `c`, and
nothing otherwise. -/
lemma staircaseFst_succ (k : Fin n) :
    staircaseFst c (k.val + 1) = staircaseFst c k.val + if k ∈ c then 1 else 0 := by
  have h : ({l ∈ c | l.val < k.val + 1} : Finset (Fin n)) =
      {l ∈ c | l.val < k.val} ∪ {l ∈ c | l = k} := by
    ext l
    simp only [mem_filter, mem_union, Fin.ext_iff, ← and_or_left]
    exact and_congr_right fun _ ↦ by omega
  rw [staircaseFst_def, staircaseFst_def, h, card_union_of_disjoint]
  · split_ifs with hk <;> simp [filter_eq', hk]
  · exact disjoint_filter.2 fun l _ hl h ↦ by simp [h] at hl

/-- One more step adds one to the count of the second factor if it is not a position of `c`,
and nothing otherwise. -/
lemma staircaseSnd_succ (k : Fin n) :
    staircaseSnd c (k.val + 1) = staircaseSnd c k.val + if k ∈ c then 0 else 1 := by
  have h₁ := staircaseFst_add_staircaseSnd c k.val
  have h₂ := staircaseFst_add_staircaseSnd c (k.val + 1)
  rw [staircaseFst_succ] at h₂
  split_ifs at h₂ ⊢ <;> omega

lemma staircaseFst_succ_le (k : ℕ) : staircaseFst c (k + 1) ≤ staircaseFst c k + 1 := by
  rcases lt_or_ge k n with hk | hk
  · rw [staircaseFst_succ c ⟨k, hk⟩]
    split_ifs <;> simp
  · rw [staircaseFst_of_le c hk, staircaseFst_of_le c (hk.trans k.le_succ)]
    exact Nat.le_succ _

lemma monotone_staircaseFst : Monotone (staircaseFst c) := fun _ _ h ↦
  card_le_card <| monotone_filter_right c fun _ _ hl ↦ hl.trans_le h

lemma monotone_staircaseSnd : Monotone (staircaseSnd c) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  have h₁ := staircaseFst_add_staircaseSnd c k
  have h₂ := staircaseFst_add_staircaseSnd c (k + 1)
  have := staircaseFst_succ_le c k
  omega

/-- For `k ≤ n`, `staircaseSnd c k` counts the positions before `k` that are not in `c`. -/
lemma staircaseSnd_eq_card {k : ℕ} (hk : k ≤ n) :
    staircaseSnd c k = #{l ∈ cᶜ | l.val < k} := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : ({l ∈ cᶜ | l.val < k + 1} : Finset (Fin n)) =
        {l ∈ cᶜ | l.val < k} ∪ {l ∈ cᶜ | l = ⟨k, hk⟩} := by
      ext l
      simp only [mem_filter, mem_union, Fin.ext_iff, ← and_or_left]
      exact and_congr_right fun _ ↦ by omega
    rw [staircaseSnd_succ c ⟨k, hk⟩, ih (by omega), h, card_union_of_disjoint,
      filter_eq' cᶜ ⟨k, hk⟩]
    · split_ifs with h₁ h₂ h₂ <;> simp_all
    · exact disjoint_filter.2 fun l _ hl h ↦ by simp [h] at hl

lemma staircaseSnd_le_card_compl {k : ℕ} (hk : k ≤ n) : staircaseSnd c k ≤ #cᶜ := by
  rw [staircaseSnd_eq_card c hk]
  exact card_filter_le _ _

/-- A position is in `c` exactly when the count of the first factor goes up there. -/
lemma mem_iff_staircaseFst_succ (k : Fin n) :
    k ∈ c ↔ staircaseFst c (k.val + 1) = staircaseFst c k.val + 1 := by
  rw [staircaseFst_succ]
  split_ifs with h <;> simp [h]

/-- The counts of the first factor determine the set of positions. -/
lemma staircaseFst_injective : Function.Injective (staircaseFst (n := n)) := by
  intro c c' h
  ext k
  rw [mem_iff_staircaseFst_succ, mem_iff_staircaseFst_succ, h]

end Count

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

/-- The vertices of a staircase flag increase strictly in the order of `S × T`. -/
lemma strictMono_ofLinearExtension_staircaseVertex (hσ' : IsFlag σ) (hτ' : IsFlag τ)
    (hσ : #σ = p + 1) (hτ : #τ = q + 1) (hc : #c = p) :
    StrictMono fun k ↦ ofLinearExtension (staircaseVertex hσ hτ hc k) := by
  intro k k' hk
  have hf := monotone_staircaseFst c hk.le
  have hs := monotone_staircaseSnd c hk.le
  refine lt_of_le_of_ne (Prod.le_def.2 ⟨?_, ?_⟩) fun h ↦ ?_
  · simpa using (hσ'.strictMono_orderEmbOfFin hσ).monotone (Fin.mk_le_mk.2 hf)
  · simpa using (hτ'.strictMono_orderEmbOfFin hτ).monotone (Fin.mk_le_mk.2 hs)
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simp only [ofLinearExtension_staircaseVertex_fst,
      ofLinearExtension_staircaseVertex_snd] at h₁ h₂
    have e₁ := Fin.mk.inj_iff.1 ((hσ'.strictMono_orderEmbOfFin hσ).injective h₁)
    have e₂ := Fin.mk.inj_iff.1 ((hτ'.strictMono_orderEmbOfFin hτ).injective h₂)
    have := staircaseFst_add_staircaseSnd c k
    have := staircaseFst_add_staircaseSnd c k'
    exact hk.ne (Fin.ext (by omega))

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

/-- A staircase flag of flags with `p + 1` and `q + 1` vertices has `p + q + 1` vertices. -/
lemma card_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) : #(staircaseFlag hσ hτ hc) = p + q + 1 := by
  rw [staircaseFlag_def, card_image_of_injective _
    (strictMono_staircaseVertex hσ' hτ' hσ hτ hc).injective, card_univ, Fintype.card_fin]

/-- The `k`-th vertex of a staircase flag, in the order of the linear extension, is
`staircaseVertex … k`. -/
lemma orderEmbOfFin_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) (k : Fin (p + q + 1)) :
    (staircaseFlag hσ hτ hc).orderEmbOfFin (card_staircaseFlag hσ' hτ' hσ hτ hc) k =
      staircaseVertex hσ hτ hc k := by
  rw [← orderEmbOfFin_unique (card_staircaseFlag hσ' hτ' hσ hτ hc)
    (staircaseVertex_mem_staircaseFlag hσ hτ hc) (strictMono_staircaseVertex hσ' hτ' hσ hτ hc)]

/-- The least vertex of a staircase flag is its first vertex. -/
lemma min'_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) :
    (staircaseFlag hσ hτ hc).min' (isFlag_staircaseFlag hσ' hτ' hσ hτ hc).nonempty =
      staircaseVertex hσ hτ hc 0 := by
  rw [← orderEmbOfFin_zero (card_staircaseFlag hσ' hτ' hσ hτ hc) (by omega)]
  exact orderEmbOfFin_staircaseFlag hσ' hτ' hσ hτ hc 0

/-- The greatest vertex of a staircase flag is its last vertex. -/
lemma max'_staircaseFlag (hσ' : IsFlag σ) (hτ' : IsFlag τ) (hσ : #σ = p + 1)
    (hτ : #τ = q + 1) (hc : #c = p) :
    (staircaseFlag hσ hτ hc).max' (isFlag_staircaseFlag hσ' hτ' hσ hτ hc).nonempty =
      staircaseVertex hσ hτ hc (Fin.last _) := by
  rw [← orderEmbOfFin_last (card_staircaseFlag hσ' hτ' hσ hτ hc) (by omega)]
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

end IntervalDiagram

end TauCeti
