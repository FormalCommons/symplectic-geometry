/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.PieceOpens

/-!
# The record of the induction with finitely many rounds

When the recursion over the critical points (`SymplecticGeometry.SteinInductionState.iterate`)
takes only finitely many rounds, `N` of them, its pieces `n < 2 N` are followed by the end step
at state `N`, which makes the structure Stein on all of the manifold
(`SymplecticGeometry.SteinInductionState.exists_isWeinsteinHomotopy_isSteinStructureOn_top`),
and then by constant pieces. This file
assembles these pieces into a record `SymplecticGeometry.SteinInduction` of the induction over
sublevels.

## Main declarations

* `SymplecticGeometry.SteinInductionState.antitone_iterate_v`: the positions of the barrier do
  not rise from one state to the next.
* `SymplecticGeometry.SteinInductionState.le_piecec_of_lt`: a lower bound for a position in the
  states `0, …, m` bounds the barriers of the pieces before `2 m` at that index.
* `SymplecticGeometry.SteinInductionState.nonempty_steinInduction_of_canStep`: when the rounds
  `k < N` can be taken and state `N` meets the hypotheses of the end step, there is a record of
  the induction. Piece `n < 2 N` is that of the rounds, piece `2 N` is the end step, with its
  barrier starting at the positions of state `N`, and the later pieces are constant at its end.

The induction over sublevels follows the proof of Theorem 13.9 of [CieliebakEliashberg2012].

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold Topology

namespace SymplecticGeometry

open Set Filter TopologicalSpace TauCeti TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]

namespace SteinInductionState

variable [T2Space M] {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f₀ : M → ℝ} {b : ℕ → ℝ} {x₀ : Σ β, SteinInductionState ω₀ X₀ f₀ b β} {p : ℕ → M}
  {u β' : ℕ → ℝ}

/-- The positions of state `k + 1` are at most those of state `k`. -/
theorem iterate_succ_v_le (k j : ℕ) :
    (iterate x₀ p u β' (k + 1)).2.v j ≤ (iterate x₀ p u β' k).2.v j := by
  by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
  · rw [iterate_succ_v h]
    exact (iterate x₀ p u β' k).2.next_v_le h j
  · rw [iterate_succ_of_not h]

/-- The positions of the states do not rise. -/
theorem antitone_iterate_v (j : ℕ) : Antitone fun k ↦ (iterate x₀ p u β' k).2.v j :=
  antitone_nat_of_succ_le fun k ↦ iterate_succ_v_le k j

/-- A lower bound for position `j` in the states `0, …, m` is a lower bound for the barriers at
`j` of the pieces `n < 2 m`. -/
theorem le_piecec_of_lt {m j : ℕ} {y : ℝ} (hy : ∀ k ≤ m, y ≤ (iterate x₀ p u β' k).2.v j)
    {n : ℕ} (hn : n < 2 * m) (t : unitInterval) : y ≤ piecec x₀ p u β' n j t := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [piecec_two_mul]
    exact hy k (by omega)
  · rw [piecec_two_mul_add_one]
    dsimp only
    nlinarith [mul_nonneg (unitInterval.one_sub_nonneg t) (sub_nonneg.2 (hy k (by omega))),
      mul_nonneg (unitInterval.nonneg t) (sub_nonneg.2 (hy (k + 1) (by omega)))]

/-- **The record of the induction with finitely many rounds.** On a Hausdorff manifold, let `x₀`
be a state whose stage is `(ω₀, X₀, f₀)` and whose positions are the levels `b`, and `p`, `u`,
`β'` the points, bounds and next levels of the rounds. If the rounds `k < N` can be taken, and
in state `N` every critical point of the function lies below the level `l` and every position at
or above the level `a` lies above `l`, then there is a record of the induction over sublevels
from `(ω₀, X₀, f₀)` with barrier levels `b`. -/
theorem nonempty_steinInduction_of_canStep {N : ℕ} (hσ : x₀.2.S.σ = ω₀) (hX : x₀.2.S.X = X₀)
    (hf : x₀.2.S.f = f₀) (hv₀ : x₀.2.v = b)
    (hcan : ∀ k < N, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k))
    (hcrit : criticalPoints 𝓘(ℝ, E) (iterate x₀ p u β' N).2.S.f ⊆
      (iterate x₀ p u β' N).2.S.f ⁻¹' Iio (iterate x₀ p u β' N).2.S.l)
    (hv : ∀ j, (iterate x₀ p u β' N).2.S.a ≤ (iterate x₀ p u β' N).2.v j →
      (iterate x₀ p u β' N).2.S.l < (iterate x₀ p u β' N).2.v j) :
    Nonempty (SteinInduction ω₀ X₀ f₀ b) := by
  classical
  obtain ⟨ft, hH, hft0, ⟨U, hU, hUf⟩, hmaps, ⟨cE, hcE, hcE0, -, -⟩, J', hJ', G', hG', hGJ⟩ :=
    (iterate x₀ p u β' N).2.exists_isWeinsteinHomotopy_isSteinStructureOn_top hcrit hv
  have hUsub := subset_of_mem_nhdsSet hU
  -- The pieces, the barriers, the almost complex structures, the open sets and the levels.
  let ω : ℕ → unitInterval → SmoothTwoForm 𝓘(ℝ, E) M := fun n t ↦
    if n < 2 * N then pieceω x₀ p u β' n t else (iterate x₀ p u β' N).2.S.σ
  let X : ℕ → unitInterval → Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯ :=
    fun n t ↦ if n < 2 * N then pieceX x₀ p u β' n t else hH.fieldSection 1
  let f : ℕ → unitInterval → M → ℝ := fun n t ↦
    if n < 2 * N then piecef x₀ p u β' n t else if n = 2 * N then ft t else ft 1
  let c : ℕ → ℕ → unitInterval → ℝ := fun n j t ↦
    if n < 2 * N then piecec x₀ p u β' n j t else if n = 2 * N then cE j t else cE j 1
  let J : ℕ → SmoothAlmostComplexStructure 𝓘(ℝ, E) M := fun n ↦
    if n < 2 * N then pieceJ x₀ p u β' n else J'
  let G : ℕ → Opens M := fun n ↦ if n < 2 * N then pieceOpens x₀ p u β' n else ⊤
  let e : ℕ → ℝ := fun n ↦
    if h : n < 2 * N then ((iterate x₀ p u β' (n / 2)).2.step (hcan (n / 2) (by omega))).ρ 1
    else n
  have hω₁ (n) (h : n < 2 * N) : ω n = pieceω x₀ p u β' n := by
    funext t; simp only [ω, h, ↓reduceIte]
  have hω₂ (n) (h : 2 * N ≤ n) : ω n = fun _ ↦ (iterate x₀ p u β' N).2.S.σ := by
    funext t; simp only [ω, not_lt.2 h, ↓reduceIte]
  have hX₁ (n t) (h : n < 2 * N) : X n t = pieceX x₀ p u β' n t := by simp only [X, h, ↓reduceIte]
  have hX₂ (n t) (h : 2 * N ≤ n) : ⇑(X n t) = (iterate x₀ p u β' N).2.S.X := by
    simp only [X, not_lt.2 h, ↓reduceIte, IsWeinsteinHomotopy.coe_fieldSection]
  have hf₁ (n) (h : n < 2 * N) : f n = piecef x₀ p u β' n := by
    funext t; simp only [f, h, ↓reduceIte]
  have hf₂ : f (2 * N) = ft := by funext t; simp [f]
  have hf₃ (n) (h : 2 * N < n) : f n = fun _ ↦ ft 1 := by
    funext t; simp [f, not_lt.2 h.le, h.ne']
  have hf₄ (n) (h : 2 * N ≤ n) : f n 1 = ft 1 := by
    rcases h.eq_or_lt with rfl | h
    · rw [hf₂]
    · rw [hf₃ n h]
  have hf₅ (n t) (h : 2 * N ≤ n) : ∃ s, f n t = ft s := by
    rcases h.eq_or_lt with rfl | h
    · exact ⟨t, by rw [hf₂]⟩
    · exact ⟨1, by rw [hf₃ n h]⟩
  have hc₁ (n) (h : n < 2 * N) : c n = piecec x₀ p u β' n := by
    funext j t; simp only [c, h, ↓reduceIte]
  have hc₂ : c (2 * N) = cE := by funext j t; simp [c]
  have hc₃ (n) (h : 2 * N < n) : c n = fun j _ ↦ cE j 1 := by
    funext j t; simp [c, not_lt.2 h.le, h.ne']
  have hc₄ (n j) (h : 2 * N ≤ n) : c n j 1 = cE j 1 := by
    rcases h.eq_or_lt with rfl | h
    · rw [hc₂]
    · rw [hc₃ n h]
  have hJ₁ (n) (h : n < 2 * N) : J n = pieceJ x₀ p u β' n := by simp only [J, h, ↓reduceIte]
  have hJ₂ (n) (h : 2 * N ≤ n) : J n = J' := by simp only [J, not_lt.2 h, ↓reduceIte]
  have hG₁ (n) (h : n < 2 * N) : G n = pieceOpens x₀ p u β' n := by simp only [G, h, ↓reduceIte]
  have hG₂ (n) (h : 2 * N ≤ n) : G n = ⊤ := by simp only [G, not_lt.2 h, ↓reduceIte]
  have he₁ (n) (h : n < 2 * N) :
      e n = ((iterate x₀ p u β' (n / 2)).2.step (hcan (n / 2) (by omega))).ρ 1 := by
    simp only [e, h, ↓reduceDIte]
  have he₂ (n : ℕ) (h : 2 * N ≤ n) : e n = n := by simp only [e, not_lt.2 h, ↓reduceDIte]
  -- On the open set of a piece `n < 2 N`, the end step is the function of the end of that piece.
  have hft (n s) (h : n < 2 * N) {x : M} (hx : x ∈ pieceOpens x₀ p u β' n) :
      ft s x = piecef x₀ p u β' n 1 x := by
    rw [mem_pieceOpens] at hx
    rw [hUf s x (hUsub (iterate_S_f_apply_lt_of_le (n := N) (by omega) hx).le), piecef_one]
    exact iterate_S_f_apply_of_le (by omega) hx
  -- The constant barrier at the end of the end step.
  have hcE1 : IsRegularBarrier E (fun _ ↦ ft 1) fun j _ ↦ cE j 1 :=
    isRegularBarrier_const (hcE.strictMono 1)
      (tendsto_atTop.2 fun C ↦ (hcE.eventually_le C).mono fun _ h ↦ h 1)
      fun j _ ↦ hcE.isRegularValue j 1
  refine ⟨{
    ω := ω
    X := X
    f := f
    isWeinsteinHomotopy := fun n ↦ ?_
    ω_zero_zero := ?_
    X_zero_zero := ?_
    f_zero_zero := ?_
    ω_succ_zero := fun n ↦ ?_
    X_succ_zero := fun n ↦ ?_
    f_succ_zero := fun n ↦ ?_
    c := c
    isRegularBarrier_c := fun n ↦ ?_
    c_zero_zero := fun j ↦ ?_
    c_succ_zero := fun n j ↦ ?_
    c' := fun j ↦ cE j 1
    eventually_c_eq := fun j ↦ ⟨2 * N + 1, fun n hn t ↦ by rw [hc₃ n (by omega)]⟩
    eventually_le_c := fun C ↦ ?_
    J := J
    G := G
    monotone_G := fun k n hkn ↦ ?_
    iSup_G := top_unique (hG₂ _ le_rfl ▸ le_iSup G (2 * N))
    isSteinStructureOn := fun n ↦ ?_
    ω_apply_of_lt := fun {k n} hkn t x hx ↦ ?_
    X_apply_of_lt := fun {k n} hkn t x hx ↦ ?_
    f_apply_of_lt := fun {k n} hkn t x hx ↦ ?_
    J_apply_of_lt := fun {k n} hkn x hx ↦ ?_
    e := e
    tendsto_e := tendsto_natCast_atTop_atTop.congr'
      ((eventually_ge_atTop (2 * N)).mono fun n hn ↦ (he₂ n hn).symm)
    preimage_Iic_e_subset := fun n ↦ ?_
    e_lt_apply := fun {k n} hkn t x hx ↦ ?_ }⟩
  · -- `isWeinsteinHomotopy`
    rcases lt_trichotomy n (2 * N) with h | rfl | h
    · simpa only [hω₁ _ h, hX₁ _ _ h, hf₁ _ h] using isWeinsteinHomotopy_piece x₀ p u β' n
    · simpa only [hω₂ _ le_rfl, hX₂ _ _ le_rfl, hf₂] using hH
    · simpa only [hω₂ _ h.le, hX₂ _ _ h.le, hf₃ _ h] using
        IsWeinsteinHomotopy.refl (hH.isWeinsteinStructure 1)
  · -- `ω_zero_zero`
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hω₂ 0 le_rfl, iterate_zero, hσ]
    · rw [hω₁ 0 (by omega), pieceω_zero_zero, hσ]
  · -- `X_zero_zero`
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [hX₂ 0 0 le_rfl, iterate_zero, hX]
    · rw [hX₁ 0 0 (by omega), coe_pieceX_zero_zero, hX]
  · -- `f_zero_zero`
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [show 0 = 2 * 0 from rfl, hf₂, hft0, iterate_zero, hf]
    · rw [hf₁ 0 (by omega), piecef_zero_zero, hf]
  · -- `ω_succ_zero`
    rcases lt_or_ge (n + 1) (2 * N) with h | h
    · rw [hω₁ _ h, hω₁ _ (by omega), pieceω_succ_zero]
    · rcases h.eq_or_lt with h | h
      · rw [hω₂ _ h.le, hω₁ _ (by omega), pieceω_one, show n / 2 + 1 = N by omega]
      · rw [hω₂ _ h.le, hω₂ _ (by omega)]
  · -- `X_succ_zero`
    rcases lt_or_ge (n + 1) (2 * N) with h | h
    · rw [hX₁ _ _ h, hX₁ _ _ (by omega), pieceX_succ_zero]
    · refine DFunLike.coe_injective ?_
      rcases h.eq_or_lt with h | h
      · rw [hX₂ _ _ h.le, hX₁ _ _ (by omega), coe_pieceX_one, show n / 2 + 1 = N by omega]
      · rw [hX₂ _ _ h.le, hX₂ _ _ (by omega)]
  · -- `f_succ_zero`
    rcases lt_or_ge (n + 1) (2 * N) with h | h
    · rw [hf₁ _ h, hf₁ _ (by omega), piecef_succ_zero]
    · rcases h.eq_or_lt with h | h
      · rw [← h, hf₂, hft0, hf₁ _ (by omega), piecef_one, show n / 2 + 1 = N by omega]
      · rw [hf₃ _ h, hf₄ _ (by omega)]
  · -- `isRegularBarrier_c`
    rcases lt_trichotomy n (2 * N) with h | rfl | h
    · rw [hf₁ _ h, hc₁ _ h]
      exact isRegularBarrier_piecec x₀ p u β' n
    · rw [hf₂, hc₂]
      exact hcE
    · rw [hf₃ _ h, hc₃ _ h]
      exact hcE1
  · -- `c_zero_zero`
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [show 0 = 2 * 0 from rfl, hc₂, hcE0, iterate_zero, hv₀]
    · rw [hc₁ 0 (by omega), piecec_zero_zero, hv₀]
  · -- `c_succ_zero`
    rcases lt_or_ge (n + 1) (2 * N) with h | h
    · rw [hc₁ _ h, hc₁ _ (by omega), piecec_succ_zero]
    · rcases h.eq_or_lt with h | h
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨N - 1, by omega⟩
        obtain rfl : N = k + 1 := by omega
        rw [← h, hc₂, hcE0, hc₁ _ (by omega), piecec_two_mul_add_one]
        simp
      · rw [hc₃ _ h, hc₄ _ _ (by omega)]
  · -- `eventually_le_c`
    filter_upwards [hcE.eventually_le C] with j hj n t
    rcases lt_trichotomy n (2 * N) with h | rfl | h
    · rw [hc₁ _ h]
      exact le_piecec_of_lt (fun k hk ↦ ((hcE0 j) ▸ hj 0).trans (antitone_iterate_v j hk)) h t
    · rw [hc₂]
      exact hj t
    · rw [hc₃ _ h]
      exact hj 1
  · -- `monotone_G`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [hG₁ _ h, hG₁ _ (by omega)]
      exact monotone_pieceOpens x₀ p u β' hkn
    · rw [hG₂ _ h]
      exact le_top
  · -- `isSteinStructureOn`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [hJ₁ _ h, hω₁ _ h, hX₁ _ _ h, hf₁ _ h, hG₁ _ h]
      exact isSteinStructureOn_piece x₀ p u β' n
    · rw [hJ₂ _ h, hω₂ _ h, hX₂ _ _ h, hf₄ _ h, hG₂ _ h]
      exact hJ'
  · -- `ω_apply_of_lt`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [hG₁ _ (by omega)] at hx
      rw [hω₁ _ h, hω₁ _ (by omega)]
      exact pieceω_apply_of_lt hkn t hx
    · rw [hω₂ _ h]
      rcases lt_or_ge k (2 * N) with hk | hk
      · rw [hG₁ _ hk, mem_pieceOpens] at hx
        rw [hω₁ _ hk, pieceω_one]
        exact iterate_S_σ_apply_of_le (by omega) hx
      · rw [hω₂ _ hk]
  · -- `X_apply_of_lt`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [hG₁ _ (by omega)] at hx
      rw [hX₁ _ _ h, hX₁ _ _ (by omega)]
      exact pieceX_apply_of_lt hkn t hx
    · rw [hX₂ _ _ h]
      rcases lt_or_ge k (2 * N) with hk | hk
      · rw [hG₁ _ hk, mem_pieceOpens] at hx
        rw [hX₁ _ _ hk, coe_pieceX_one]
        exact iterate_S_X_apply_of_le (by omega) hx
      · rw [hX₂ _ _ hk]
  · -- `f_apply_of_lt`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [hG₁ _ (by omega)] at hx
      rw [hf₁ _ h, hf₁ _ (by omega)]
      exact piecef_apply_of_lt hkn t hx
    · obtain ⟨s, hs⟩ := hf₅ n t h
      rw [hs]
      rcases lt_or_ge k (2 * N) with hk | hk
      · rw [hG₁ _ hk] at hx
        rw [hf₁ _ hk]
        exact hft k s hk hx
      · rw [hf₃ _ (by omega)] at hs
        rw [hf₄ _ hk, ← hs]
  · -- `J_apply_of_lt`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [hG₁ _ (by omega)] at hx
      rw [hJ₁ _ h, hJ₁ _ (by omega)]
      exact pieceJ_apply_of_lt hkn hx
    · rw [hJ₂ _ h]
      rcases lt_or_ge k (2 * N) with hk | hk
      · rw [hG₁ _ hk, mem_pieceOpens] at hx
        rw [hJ₁ _ hk, pieceJ_def,
          hGJ x (hG' (iterate_S_f_apply_lt_of_le (n := N) (by omega) hx).le)]
        exact iterate_S_J_apply_of_le (by omega) hx
      · rw [hJ₂ _ hk]
  · -- `preimage_Iic_e_subset`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [he₁ _ h, hf₁ _ h, hG₁ _ h]
      exact preimage_piecef_one_Iic_subset _
    · rw [hG₂ _ h]
      exact fun _ _ ↦ trivial
  · -- `e_lt_apply`
    have hk : k < 2 * N := by
      by_contra hk
      exact hx (by rw [hG₂ _ (not_lt.1 hk)]; trivial)
    rw [hG₁ _ hk] at hx
    rw [he₁ _ hk]
    rcases lt_or_ge n (2 * N) with h | h
    · rw [hf₁ _ h]
      exact iterate_step_ρ_lt_piecef_apply _ hkn t hx
    · obtain ⟨s, hs⟩ := hf₅ n t h
      rw [hs]
      rw [mem_pieceOpens, not_lt] at hx
      have hρ := iterate_step_ρ_lt_iterate_succ_S_a (hcan (k / 2) (by omega))
      have ha := iterate_S_a_le_apply (n := N) (by omega) hx
      have ha' := monotone_iterate_S_a (x₀ := x₀) (p := p) (u := u) (β' := β')
        (show k / 2 + 1 ≤ N by omega)
      dsimp only at ha'
      rcases le_or_gt ((iterate x₀ p u β' N).2.S.f x) (iterate x₀ p u β' N).2.S.a with hxa | hxa
      · rw [hUf s x (hUsub hxa)]
        linarith
      · have := hmaps s hxa
        simp only [mem_Ioi] at this
        linarith

end SteinInductionState

end SymplecticGeometry

end
