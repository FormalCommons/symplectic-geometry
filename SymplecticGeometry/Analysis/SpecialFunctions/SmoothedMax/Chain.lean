/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.Basic

/-!
# Chains of smoothed maxima

`SymplecticGeometry.smoothedMaxChain δ A` is the chain whose first member is `A 0` and whose
`(i + 1)`-th member is the smoothed maximum of the `i`-th one and `A (i + 1)`.

## Main declarations

* `SymplecticGeometry.smoothedMaxChain`, with `smoothedMaxChain_zero`, `smoothedMaxChain_succ`
  and `smoothedMaxChain_succ_apply`.
* Its members are as smooth as the `A j`, globally or at a point (`contDiff_smoothedMaxChain`,
  `contDiffAt_smoothedMaxChain`), increase along the chain
  (`monotone_smoothedMaxChain`), lie above the `A j` they are built from
  (`le_smoothedMaxChain_of_le`) and at most `i δ / 2` above one of them
  (`exists_smoothedMaxChain_le_add`), keep the bounds of the slopes of the `A j`
  (`le_deriv_smoothedMaxChain`, `deriv_smoothedMaxChain_le`, `abs_deriv_smoothedMaxChain_le`),
  and are `A i` where the `A j` climb
  by at least `δ` from each to the next (`smoothedMaxChain_eq`,
  `smoothedMaxChain_eventuallyEq`), and are `A p` where they climb so up to `A p` and then
  fall so (`smoothedMaxChain_eq_of_le`, `smoothedMaxChain_eventuallyEq_of_le`), and are the
  smoothed maximum of `A p` and `A (p + 1)` where they climb so up to `A p` and fall so from
  `A (p + 1)` on (`smoothedMaxChain_eq_smoothedMax_of_lt`,
  `smoothedMaxChain_eventuallyEq_smoothedMax_of_lt`).

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 3, smoothing of maxima; the chains of smoothed maxima serve
  Proposition 3.25.
-/

public section

noncomputable section

open Set Filter Topology

namespace SymplecticGeometry

variable {δ : ℝ}

/-- The **chain of smoothed maxima** of a sequence of functions `A : ℕ → ℝ → ℝ`: its first member
is `A 0`, and each next one is the smoothed maximum, of width `δ`, of the previous member and the
next function of the sequence. -/
def smoothedMaxChain (δ : ℝ) (A : ℕ → ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => A 0
  | i + 1 => fun r ↦ smoothedMax δ (smoothedMaxChain δ A i r) (A (i + 1) r)

section smoothedMaxChain

variable {A : ℕ → ℝ → ℝ} {i : ℕ} {r : ℝ}

@[simp]
theorem smoothedMaxChain_zero (δ : ℝ) (A : ℕ → ℝ → ℝ) : smoothedMaxChain δ A 0 = A 0 :=
  (rfl)

theorem smoothedMaxChain_succ (δ : ℝ) (A : ℕ → ℝ → ℝ) (i : ℕ) :
    smoothedMaxChain δ A (i + 1) =
      fun r ↦ smoothedMax δ (smoothedMaxChain δ A i r) (A (i + 1) r) :=
  (rfl)

@[simp]
theorem smoothedMaxChain_succ_apply (δ : ℝ) (A : ℕ → ℝ → ℝ) (i : ℕ) (r : ℝ) :
    smoothedMaxChain δ A (i + 1) r = smoothedMax δ (smoothedMaxChain δ A i r) (A (i + 1) r) :=
  (rfl)

/-- A member of the chain of smoothed maxima is `Cⁿ` at `r` if the functions it is built from
are. -/
theorem contDiffAt_smoothedMaxChain {n : ℕ∞} (δ : ℝ) (hA : ∀ j ≤ i, ContDiffAt ℝ n (A j) r) :
    ContDiffAt ℝ n (smoothedMaxChain δ A i) r := by
  induction i with
  | zero => rw [smoothedMaxChain_zero]; exact hA 0 le_rfl
  | succ i ih =>
    rw [smoothedMaxChain_succ]
    exact (ih fun j hj ↦ hA j (Nat.le_succ_of_le hj)).smoothedMax (hA (i + 1) le_rfl) δ

/-- A member of the chain of smoothed maxima is as smooth as the functions it is built from. -/
theorem contDiff_smoothedMaxChain {n : ℕ∞} (δ : ℝ) (hA : ∀ j ≤ i, ContDiff ℝ n (A j)) :
    ContDiff ℝ n (smoothedMaxChain δ A i) :=
  contDiff_iff_contDiffAt.2 fun _ ↦
    contDiffAt_smoothedMaxChain δ fun j hj ↦ (hA j hj).contDiffAt

/-- A member of the chain of smoothed maxima is differentiable at `r` if the functions it is
built from are. -/
theorem differentiableAt_smoothedMaxChain (δ : ℝ)
    (hA : ∀ j ≤ i, DifferentiableAt ℝ (A j) r) :
    DifferentiableAt ℝ (smoothedMaxChain δ A i) r := by
  induction i with
  | zero => rw [smoothedMaxChain_zero]; exact hA 0 le_rfl
  | succ i ih =>
    rw [smoothedMaxChain_succ]
    exact (ih fun j hj ↦ hA j (Nat.le_succ_of_le hj)).smoothedMax (hA (i + 1) le_rfl) δ

/-- For `δ > 0`, each member of the chain of smoothed maxima lies below the next one. -/
theorem smoothedMaxChain_le_succ (hδ : 0 < δ) (A : ℕ → ℝ → ℝ) (i : ℕ) (r : ℝ) :
    smoothedMaxChain δ A i r ≤ smoothedMaxChain δ A (i + 1) r := by
  rw [smoothedMaxChain_succ_apply]
  exact le_smoothedMax_left hδ _ _

/-- For `δ > 0`, the chain of smoothed maxima increases at each point. -/
theorem monotone_smoothedMaxChain (hδ : 0 < δ) (A : ℕ → ℝ → ℝ) (r : ℝ) :
    Monotone fun i ↦ smoothedMaxChain δ A i r :=
  monotone_nat_of_le_succ fun i ↦ smoothedMaxChain_le_succ hδ A i r

/-- For `δ > 0`, the `i`-th member of the chain of smoothed maxima lies above `A i`. -/
theorem le_smoothedMaxChain (hδ : 0 < δ) (A : ℕ → ℝ → ℝ) (i : ℕ) (r : ℝ) :
    A i r ≤ smoothedMaxChain δ A i r := by
  cases i with
  | zero => rw [smoothedMaxChain_zero]
  | succ i =>
    rw [smoothedMaxChain_succ_apply]
    exact le_smoothedMax_right hδ _ _

/-- For `δ > 0`, the `i`-th member of the chain of smoothed maxima lies above every `A j` with
`j ≤ i`. -/
theorem le_smoothedMaxChain_of_le (hδ : 0 < δ) (A : ℕ → ℝ → ℝ) {j : ℕ} (hj : j ≤ i) (r : ℝ) :
    A j r ≤ smoothedMaxChain δ A i r :=
  (le_smoothedMaxChain hδ A j r).trans (monotone_smoothedMaxChain hδ A r hj)

/-- For `δ > 0`, the `i`-th member of the chain of smoothed maxima exceeds one of the functions
`A j`, `j ≤ i`, by at most `i δ / 2`. -/
theorem exists_smoothedMaxChain_le_add (hδ : 0 < δ) (A : ℕ → ℝ → ℝ) (i : ℕ) (r : ℝ) :
    ∃ j ≤ i, smoothedMaxChain δ A i r ≤ A j r + i * δ / 2 := by
  induction i with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ i ih =>
    obtain ⟨j, hj, h⟩ := ih
    have h₁ := smoothedMax_le_max_add hδ (smoothedMaxChain δ A i r) (A (i + 1) r)
    rw [smoothedMaxChain_succ_apply]
    push_cast
    rcases le_total (smoothedMaxChain δ A i r) (A (i + 1) r) with h₂ | h₂
    · rw [max_eq_right h₂] at h₁
      have : 0 ≤ (i : ℝ) * δ := by positivity
      exact ⟨i + 1, le_rfl, by linarith⟩
    · rw [max_eq_left h₂] at h₁
      exact ⟨j, Nat.le_succ_of_le hj, by linarith⟩

/-- The derivative at `r` of a member of the chain of smoothed maxima is at least `m` if those
of the functions it is built from are. -/
theorem le_deriv_smoothedMaxChain (δ : ℝ) {m : ℝ} (hA : ∀ j ≤ i, DifferentiableAt ℝ (A j) r)
    (hm : ∀ j ≤ i, m ≤ deriv (A j) r) : m ≤ deriv (smoothedMaxChain δ A i) r := by
  induction i with
  | zero => rw [smoothedMaxChain_zero]; exact hm 0 le_rfl
  | succ i ih =>
    have hA' : ∀ j ≤ i, DifferentiableAt ℝ (A j) r := fun j hj ↦ hA j (Nat.le_succ_of_le hj)
    rw [smoothedMaxChain_succ]
    exact (le_min (ih hA' fun j hj ↦ hm j (Nat.le_succ_of_le hj)) (hm (i + 1) le_rfl)).trans
      (min_deriv_le_deriv_smoothedMax (differentiableAt_smoothedMaxChain δ hA')
        (hA (i + 1) le_rfl))

/-- The derivative at `r` of a member of the chain of smoothed maxima is at most `G` if those
of the functions it is built from are. -/
theorem deriv_smoothedMaxChain_le (δ : ℝ) {G : ℝ} (hA : ∀ j ≤ i, DifferentiableAt ℝ (A j) r)
    (hG : ∀ j ≤ i, deriv (A j) r ≤ G) : deriv (smoothedMaxChain δ A i) r ≤ G := by
  induction i with
  | zero => rw [smoothedMaxChain_zero]; exact hG 0 le_rfl
  | succ i ih =>
    have hA' : ∀ j ≤ i, DifferentiableAt ℝ (A j) r := fun j hj ↦ hA j (Nat.le_succ_of_le hj)
    rw [smoothedMaxChain_succ]
    exact (deriv_smoothedMax_le_max (differentiableAt_smoothedMaxChain δ hA')
      (hA (i + 1) le_rfl)).trans
        (max_le (ih hA' fun j hj ↦ hG j (Nat.le_succ_of_le hj)) (hG (i + 1) le_rfl))

/-- The derivative at `r` of a member of the chain of smoothed maxima is at most `G` in absolute
value if those of the functions it is built from are. -/
theorem abs_deriv_smoothedMaxChain_le (δ : ℝ) {G : ℝ}
    (hA : ∀ j ≤ i, DifferentiableAt ℝ (A j) r) (hG : ∀ j ≤ i, |deriv (A j) r| ≤ G) :
    |deriv (smoothedMaxChain δ A i) r| ≤ G :=
  abs_le.2 ⟨le_deriv_smoothedMaxChain δ hA fun j hj ↦ (abs_le.1 (hG j hj)).1,
    deriv_smoothedMaxChain_le δ hA fun j hj ↦ (abs_le.1 (hG j hj)).2⟩

/-- For `δ > 0`, if at `r` each of `A 0, …, A i` lies at least `δ` below the next, then the
`i`-th member of the chain of smoothed maxima is `A i` at `r`. -/
theorem smoothedMaxChain_eq (hδ : 0 < δ) (h : ∀ j < i, A j r + δ ≤ A (j + 1) r) :
    smoothedMaxChain δ A i r = A i r := by
  induction i with
  | zero => rw [smoothedMaxChain_zero]
  | succ i ih =>
    rw [smoothedMaxChain_succ_apply, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)]
    exact smoothedMax_eq_right hδ (h i (Nat.lt_succ_self i))

/-- For `δ > 0`, if eventually along `l` each of `A 0, …, A i` lies at least `δ` below the next,
then the `i`-th member of the chain of smoothed maxima is eventually `A i` along `l`. -/
theorem smoothedMaxChain_eventuallyEq {l : Filter ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ r in l, ∀ j < i, A j r + δ ≤ A (j + 1) r) :
    smoothedMaxChain δ A i =ᶠ[l] A i :=
  h.mono fun _ ↦ smoothedMaxChain_eq hδ

/-- For `δ > 0`, if at `r` the `k`-th member of the chain of smoothed maxima is `M`, `A k r` is
at most `M`, and each of `A k, …, A i` lies at least `δ` above the next, then the `i`-th member
is still `M` at `r`. -/
theorem smoothedMaxChain_eq_of_le_of_fall {k : ℕ} {M : ℝ} (hδ : 0 < δ) (hki : k ≤ i)
    (hk : smoothedMaxChain δ A k r = M) (hkM : A k r ≤ M)
    (h : ∀ j, k ≤ j → j < i → A (j + 1) r + δ ≤ A j r) :
    smoothedMaxChain δ A i r = M := by
  suffices smoothedMaxChain δ A i r = M ∧ A i r ≤ M from this.1
  induction i, hki using Nat.le_induction with
  | base => exact ⟨hk, hkM⟩
  | succ i hki ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun j hj hji ↦ h j hj (Nat.lt_succ_of_lt hji)
    have h := h i hki (Nat.lt_succ_self i)
    rw [smoothedMaxChain_succ_apply, ih₁]
    exact ⟨smoothedMax_eq_left hδ (by linarith), by linarith⟩

/-- For `δ > 0`, if at `r` each of `A 0, …, A p` lies at least `δ` below the next and each of
`A p, …, A i` at least `δ` above the next, then the `i`-th member of the chain of smoothed maxima
is the peak `A p` at `r`. -/
theorem smoothedMaxChain_eq_of_le {p : ℕ} (hδ : 0 < δ) (hpi : p ≤ i)
    (h₁ : ∀ j < p, A j r + δ ≤ A (j + 1) r) (h₂ : ∀ j, p ≤ j → j < i → A (j + 1) r + δ ≤ A j r) :
    smoothedMaxChain δ A i r = A p r :=
  smoothedMaxChain_eq_of_le_of_fall hδ hpi (smoothedMaxChain_eq hδ h₁) le_rfl h₂

/-- For `δ > 0`, if eventually along `l` each of `A 0, …, A p` lies at least `δ` below the next
and each of `A p, …, A i` at least `δ` above the next, then the `i`-th member of the chain of
smoothed maxima is eventually `A p` along `l`. -/
theorem smoothedMaxChain_eventuallyEq_of_le {p : ℕ} {l : Filter ℝ} (hδ : 0 < δ) (hpi : p ≤ i)
    (h : ∀ᶠ r in l, (∀ j < p, A j r + δ ≤ A (j + 1) r) ∧
      ∀ j, p ≤ j → j < i → A (j + 1) r + δ ≤ A j r) :
    smoothedMaxChain δ A i =ᶠ[l] A p :=
  h.mono fun _ hr ↦ smoothedMaxChain_eq_of_le hδ hpi hr.1 hr.2

/-- For `δ > 0`, if at `r` each of `A 0, …, A p` lies at least `δ` below the next and each of
`A (p + 1), …, A i` at least `δ` above the next, then the `i`-th member of the chain of smoothed
maxima, for `p < i`, is the smoothed maximum of `A p` and `A (p + 1)` at `r`. -/
theorem smoothedMaxChain_eq_smoothedMax_of_lt {p : ℕ} (hδ : 0 < δ) (hpi : p < i)
    (h₁ : ∀ j < p, A j r + δ ≤ A (j + 1) r)
    (h₂ : ∀ j, p + 1 ≤ j → j < i → A (j + 1) r + δ ≤ A j r) :
    smoothedMaxChain δ A i r = smoothedMax δ (A p r) (A (p + 1) r) :=
  smoothedMaxChain_eq_of_le_of_fall hδ hpi
    (by rw [smoothedMaxChain_succ_apply, smoothedMaxChain_eq hδ h₁])
    (le_smoothedMax_right hδ _ _) h₂

/-- For `δ > 0`, if eventually along `l` each of `A 0, …, A p` lies at least `δ` below the next
and each of `A (p + 1), …, A i` at least `δ` above the next, then the `i`-th member of the chain
of smoothed maxima, for `p < i`, is eventually the smoothed maximum of `A p` and `A (p + 1)`
along `l`. -/
theorem smoothedMaxChain_eventuallyEq_smoothedMax_of_lt {p : ℕ} {l : Filter ℝ} (hδ : 0 < δ)
    (hpi : p < i)
    (h : ∀ᶠ r in l, (∀ j < p, A j r + δ ≤ A (j + 1) r) ∧
      ∀ j, p + 1 ≤ j → j < i → A (j + 1) r + δ ≤ A j r) :
    smoothedMaxChain δ A i =ᶠ[l] fun r ↦ smoothedMax δ (A p r) (A (p + 1) r) :=
  h.mono fun _ hr ↦ smoothedMaxChain_eq_smoothedMax_of_lt hδ hpi hr.1 hr.2

end smoothedMaxChain

end SymplecticGeometry

end
