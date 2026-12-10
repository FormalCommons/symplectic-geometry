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

* `SymplecticGeometry.SteinInductionState.nonempty_steinInduction_of_canStep`: when the rounds
  `k < N` can be taken and state `N` meets the hypotheses of the end step, there is a record of
  the induction. Piece `n < 2 N` is that of the rounds, piece `2 N` is the end step, with its
  barrier starting at the positions of state `N`, and the later pieces are constant at its end.

The induction over sublevels follows the proof of Theorem 13.9 of [CieliebakEliashberg2012].

The plan of the induction, by stages that are glued one after another and a separate end step
once no critical level is left, follows the maintainer's addendum to the proposal on issue #14209
of this repository,
<https://github.com/FormalCommons/symplectic-geometry/issues/14209#issuecomment-7413654225>.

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

variable (x₀ p u β') in
/-- The forms of the record with finitely many rounds. -/
private noncomputable def lastω (N : ℕ) : ℕ → unitInterval → SmoothTwoForm 𝓘(ℝ, E) M :=
  fun n t ↦ if n < 2 * N then pieceω x₀ p u β' n t else (iterate x₀ p u β' N).2.S.σ

variable (x₀ p u β') in
/-- The fields of the record with finitely many rounds. -/
private noncomputable def lastX (N : ℕ) :
    ℕ → unitInterval → Cₛ^(⊤ : ℕ∞)⟮𝓘(ℝ, E); E, TangentSpace 𝓘(ℝ, E) (M := M)⟯ :=
  fun n t ↦ if n < 2 * N then pieceX x₀ p u β' n t
    else (iterate x₀ p u β' N).2.S.isWeinsteinStructure.fieldSection

variable (x₀ p u β') in
/-- The functions of the record with finitely many rounds, with end step `ft`. -/
private noncomputable def lastf (N : ℕ) (ft : unitInterval → M → ℝ) :
    ℕ → unitInterval → M → ℝ :=
  fun n t ↦ if n < 2 * N then piecef x₀ p u β' n t else if n = 2 * N then ft t else ft 1

variable (x₀ p u β') in
/-- The barriers of the record with finitely many rounds, with end barrier `cE`. -/
private noncomputable def lastc (N : ℕ) (cE : ℕ → unitInterval → ℝ) :
    ℕ → ℕ → unitInterval → ℝ :=
  fun n j t ↦ if n < 2 * N then piecec x₀ p u β' n j t else if n = 2 * N then cE j t else cE j 1

variable (x₀ p u β') in
/-- The almost complex structures of the record with finitely many rounds. -/
private noncomputable def lastJ (N : ℕ) (J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M) :
    ℕ → SmoothAlmostComplexStructure 𝓘(ℝ, E) M :=
  fun n ↦ if n < 2 * N then pieceJ x₀ p u β' n else J'

variable (x₀ p u β') in
/-- The open sets of the record with finitely many rounds. -/
private noncomputable def lastG (N : ℕ) : ℕ → Opens M :=
  fun n ↦ if n < 2 * N then pieceOpens x₀ p u β' n else ⊤

/-- The levels of the record with finitely many rounds. -/
private noncomputable def laste {N : ℕ}
    (hcan : ∀ k < N, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) : ℕ → ℝ :=
  fun n ↦ if h : n < 2 * N then ((iterate x₀ p u β' (n / 2)).2.step (hcan (n / 2) (by omega))).ρ 1
    else n

private theorem lastω_of_lt {N : ℕ} (n) (h : n < 2 * N) :
    lastω x₀ p u β' N n = pieceω x₀ p u β' n := by
  funext t; simp only [lastω, h, ↓reduceIte]

private theorem lastω_of_ge {N : ℕ} (n) (h : 2 * N ≤ n) :
    lastω x₀ p u β' N n = fun _ ↦ (iterate x₀ p u β' N).2.S.σ := by
  funext t; simp only [lastω, not_lt.2 h, ↓reduceIte]

private theorem lastX_of_lt {N : ℕ} (n t) (h : n < 2 * N) :
    lastX x₀ p u β' N n t = pieceX x₀ p u β' n t := by
  simp only [lastX, h, ↓reduceIte]

private theorem coe_lastX_of_ge {N : ℕ} (n t) (h : 2 * N ≤ n) :
    ⇑(lastX x₀ p u β' N n t) = (iterate x₀ p u β' N).2.S.X := by
  simp only [lastX, not_lt.2 h, ↓reduceIte, IsWeinsteinStructure.coe_fieldSection]

private theorem lastf_of_lt {N : ℕ} {ft : unitInterval → M → ℝ} (n) (h : n < 2 * N) :
    lastf x₀ p u β' N ft n = piecef x₀ p u β' n := by
  funext t; simp only [lastf, h, ↓reduceIte]

private theorem lastf_two_mul {N : ℕ} {ft : unitInterval → M → ℝ} :
    lastf x₀ p u β' N ft (2 * N) = ft := by
  funext t; simp [lastf]

private theorem lastf_of_gt {N : ℕ} {ft : unitInterval → M → ℝ} (n) (h : 2 * N < n) :
    lastf x₀ p u β' N ft n = fun _ ↦ ft 1 := by
  funext t; simp [lastf, not_lt.2 h.le, h.ne']

private theorem lastf_one_of_ge {N : ℕ} {ft : unitInterval → M → ℝ} (n) (h : 2 * N ≤ n) :
    lastf x₀ p u β' N ft n 1 = ft 1 := by
  rcases h.eq_or_lt with rfl | h
  · rw [lastf_two_mul]
  · rw [lastf_of_gt n h]

variable (x₀ p u β') in
private theorem exists_lastf_eq {N : ℕ} {ft : unitInterval → M → ℝ} (n t) (h : 2 * N ≤ n) :
    ∃ s, lastf x₀ p u β' N ft n t = ft s := by
  rcases h.eq_or_lt with rfl | h
  · exact ⟨t, by rw [lastf_two_mul]⟩
  · exact ⟨1, by rw [lastf_of_gt n h]⟩

private theorem lastc_of_lt {N : ℕ} {cE : ℕ → unitInterval → ℝ} (n) (h : n < 2 * N) :
    lastc x₀ p u β' N cE n = piecec x₀ p u β' n := by
  funext j t; simp only [lastc, h, ↓reduceIte]

private theorem lastc_two_mul {N : ℕ} {cE : ℕ → unitInterval → ℝ} :
    lastc x₀ p u β' N cE (2 * N) = cE := by
  funext j t; simp [lastc]

private theorem lastc_of_gt {N : ℕ} {cE : ℕ → unitInterval → ℝ} (n) (h : 2 * N < n) :
    lastc x₀ p u β' N cE n = fun j _ ↦ cE j 1 := by
  funext j t; simp [lastc, not_lt.2 h.le, h.ne']

private theorem lastc_one_of_ge {N : ℕ} {cE : ℕ → unitInterval → ℝ} (n j) (h : 2 * N ≤ n) :
    lastc x₀ p u β' N cE n j 1 = cE j 1 := by
  rcases h.eq_or_lt with rfl | h
  · rw [lastc_two_mul]
  · rw [lastc_of_gt n h]

private theorem lastJ_of_lt {N : ℕ} {J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (n)
    (h : n < 2 * N) : lastJ x₀ p u β' N J' n = pieceJ x₀ p u β' n := by
  simp only [lastJ, h, ↓reduceIte]

private theorem lastJ_of_ge {N : ℕ} {J' : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} (n)
    (h : 2 * N ≤ n) : lastJ x₀ p u β' N J' n = J' := by
  simp only [lastJ, not_lt.2 h, ↓reduceIte]

private theorem lastG_of_lt {N : ℕ} (n) (h : n < 2 * N) :
    lastG x₀ p u β' N n = pieceOpens x₀ p u β' n := by
  simp only [lastG, h, ↓reduceIte]

private theorem lastG_of_ge {N : ℕ} (n) (h : 2 * N ≤ n) : lastG x₀ p u β' N n = ⊤ := by
  simp only [lastG, not_lt.2 h, ↓reduceIte]

private theorem laste_of_lt {N : ℕ}
    {hcan : ∀ k < N, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)} (n) (h : n < 2 * N) :
    laste hcan n = ((iterate x₀ p u β' (n / 2)).2.step (hcan (n / 2) (by omega))).ρ 1 := by
  simp only [laste, h, ↓reduceDIte]

private theorem laste_of_ge {N : ℕ}
    {hcan : ∀ k < N, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)} (n : ℕ)
    (h : 2 * N ≤ n) : laste hcan n = n := by
  simp only [laste, not_lt.2 h, ↓reduceDIte]

/-- On the open set of a piece `n < 2 N`, the end step is the function of the end of that
piece. -/
private theorem ft_eq_piecef_one {N n : ℕ} {ft : unitInterval → M → ℝ} {U : Set M}
    (hU : U ∈ 𝓝ˢ ((iterate x₀ p u β' N).2.S.f ⁻¹' Iic (iterate x₀ p u β' N).2.S.a))
    (hUf : ∀ t, ∀ x ∈ U, ft t x = (iterate x₀ p u β' N).2.S.f x) (s) (h : n < 2 * N) {x : M}
    (hx : x ∈ pieceOpens x₀ p u β' n) : ft s x = piecef x₀ p u β' n 1 x := by
  rw [mem_pieceOpens] at hx
  rw [hUf s x (subset_of_mem_nhdsSet hU (iterate_S_f_apply_lt_of_le (n := N) (by omega) hx).le),
    piecef_one]
  exact iterate_S_f_apply_of_le (by omega) hx

/-- Off the open set of a piece `k < 2 N`, the end step lies above the level of that piece. -/
private theorem iterate_step_ρ_lt_ft {N k : ℕ} {ft : unitInterval → M → ℝ} {U : Set M}
    (hcan : ∀ k < N, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) (hk : k < 2 * N)
    (hU : U ∈ 𝓝ˢ ((iterate x₀ p u β' N).2.S.f ⁻¹' Iic (iterate x₀ p u β' N).2.S.a))
    (hUf : ∀ t, ∀ x ∈ U, ft t x = (iterate x₀ p u β' N).2.S.f x)
    (hmaps : ∀ t, MapsTo (ft t) ((iterate x₀ p u β' N).2.S.f ⁻¹' Ioi (iterate x₀ p u β' N).2.S.a)
      (Ioi (iterate x₀ p u β' N).2.S.a))
    (s) {x : M} (hx : x ∉ pieceOpens x₀ p u β' k) :
    ((iterate x₀ p u β' (k / 2)).2.step (hcan (k / 2) (by omega))).ρ 1 < ft s x := by
  rw [mem_pieceOpens, not_lt] at hx
  have hρ := iterate_step_ρ_lt_iterate_succ_S_a (hcan (k / 2) (by omega))
  have ha := iterate_S_a_le_apply (n := N) (by omega) hx
  have ha' := monotone_iterate_S_a (x₀ := x₀) (p := p) (u := u) (β' := β')
    (show k / 2 + 1 ≤ N by omega)
  dsimp only at ha'
  rcases le_or_gt ((iterate x₀ p u β' N).2.S.f x) (iterate x₀ p u β' N).2.S.a with hxa | hxa
  · rw [hUf s x (subset_of_mem_nhdsSet hU hxa)]
    linarith
  · have := hmaps s hxa
    simp only [mem_Ioi] at this
    linarith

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
  refine ⟨{
    ω := lastω x₀ p u β' N
    X := lastX x₀ p u β' N
    f := lastf x₀ p u β' N ft
    isWeinsteinHomotopy := fun n ↦ ?_
    ω_zero_zero := ?_
    X_zero_zero := ?_
    f_zero_zero := ?_
    ω_succ_zero := fun n ↦ ?_
    X_succ_zero := fun n ↦ ?_
    f_succ_zero := fun n ↦ ?_
    c := lastc x₀ p u β' N cE
    isRegularBarrier_c := fun n ↦ ?_
    c_zero_zero := fun j ↦ ?_
    c_succ_zero := fun n j ↦ ?_
    c' := fun j ↦ cE j 1
    eventually_c_eq := fun j ↦ ⟨2 * N + 1, fun n hn t ↦ by rw [lastc_of_gt n (by omega)]⟩
    eventually_le_c := fun C ↦ ?_
    J := lastJ x₀ p u β' N J'
    G := lastG x₀ p u β' N
    monotone_G := fun k n hkn ↦ ?_
    iSup_G := top_unique
      (lastG_of_ge (x₀ := x₀) (p := p) (u := u) (β' := β') _ le_rfl ▸ le_iSup _ (2 * N))
    isSteinStructureOn := fun n ↦ ?_
    ω_apply_of_lt := fun {k n} hkn t x hx ↦ ?_
    X_apply_of_lt := fun {k n} hkn t x hx ↦ ?_
    f_apply_of_lt := fun {k n} hkn t x hx ↦ ?_
    J_apply_of_lt := fun {k n} hkn x hx ↦ ?_
    e := laste hcan
    tendsto_e := tendsto_natCast_atTop_atTop.congr'
      ((eventually_ge_atTop (2 * N)).mono fun n hn ↦ (laste_of_ge n hn).symm)
    preimage_Iic_e_subset := fun n ↦ ?_
    e_lt_apply := fun {k n} hkn t x hx ↦ ?_ }⟩
  · -- `isWeinsteinHomotopy`
    rcases lt_trichotomy n (2 * N) with h | rfl | h
    · simpa only [lastω_of_lt _ h, lastX_of_lt _ _ h, lastf_of_lt _ h] using
        isWeinsteinHomotopy_piece x₀ p u β' n
    · simpa only [lastω_of_ge _ le_rfl, coe_lastX_of_ge _ _ le_rfl, lastf_two_mul] using hH
    · simpa only [lastω_of_ge _ h.le, coe_lastX_of_ge _ _ h.le, lastf_of_gt _ h] using
        IsWeinsteinHomotopy.refl (hH.isWeinsteinStructure 1)
  · -- `ω_zero_zero`
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [lastω_of_ge 0 le_rfl, iterate_zero, hσ]
    · rw [lastω_of_lt 0 (by omega), pieceω_zero_zero, hσ]
  · -- `X_zero_zero`
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [coe_lastX_of_ge 0 0 le_rfl, iterate_zero, hX]
    · rw [lastX_of_lt 0 0 (by omega), coe_pieceX_zero_zero, hX]
  · -- `f_zero_zero`
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [show 0 = 2 * 0 from rfl, lastf_two_mul, hft0, iterate_zero, hf]
    · rw [lastf_of_lt 0 (by omega), piecef_zero_zero, hf]
  · -- `ω_succ_zero`
    rcases lt_or_ge (n + 1) (2 * N) with h | h
    · rw [lastω_of_lt _ h, lastω_of_lt _ (by omega), pieceω_succ_zero]
    · rcases h.eq_or_lt with h | h
      · rw [lastω_of_ge _ h.le, lastω_of_lt _ (by omega), pieceω_one, show n / 2 + 1 = N by omega]
      · rw [lastω_of_ge _ h.le, lastω_of_ge _ (by omega)]
  · -- `X_succ_zero`
    rcases lt_or_ge (n + 1) (2 * N) with h | h
    · rw [lastX_of_lt _ _ h, lastX_of_lt _ _ (by omega), pieceX_succ_zero]
    · refine DFunLike.coe_injective ?_
      rcases h.eq_or_lt with h | h
      · rw [coe_lastX_of_ge _ _ h.le, lastX_of_lt _ _ (by omega), coe_pieceX_one,
          show n / 2 + 1 = N by omega]
      · rw [coe_lastX_of_ge _ _ h.le, coe_lastX_of_ge _ _ (by omega)]
  · -- `f_succ_zero`
    rcases lt_or_ge (n + 1) (2 * N) with h | h
    · rw [lastf_of_lt _ h, lastf_of_lt _ (by omega), piecef_succ_zero]
    · rcases h.eq_or_lt with h | h
      · rw [← h, lastf_two_mul, hft0, lastf_of_lt _ (by omega), piecef_one,
          show n / 2 + 1 = N by omega]
      · rw [lastf_of_gt _ h, lastf_one_of_ge _ (by omega)]
  · -- `isRegularBarrier_c`
    rcases lt_trichotomy n (2 * N) with h | rfl | h
    · rw [lastf_of_lt _ h, lastc_of_lt _ h]
      exact isRegularBarrier_piecec x₀ p u β' n
    · rw [lastf_two_mul, lastc_two_mul]
      exact hcE
    · rw [lastf_of_gt _ h, lastc_of_gt _ h]
      exact hcE.comp (fun _ ↦ 1) contMDiff_const
  · -- `c_zero_zero`
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · rw [show 0 = 2 * 0 from rfl, lastc_two_mul, hcE0, iterate_zero, hv₀]
    · rw [lastc_of_lt 0 (by omega), piecec_zero_zero, hv₀]
  · -- `c_succ_zero`
    rcases lt_or_ge (n + 1) (2 * N) with h | h
    · rw [lastc_of_lt _ h, lastc_of_lt _ (by omega), piecec_succ_zero]
    · rcases h.eq_or_lt with h | h
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨N - 1, by omega⟩
        obtain rfl : N = k + 1 := by omega
        rw [← h, lastc_two_mul, hcE0, lastc_of_lt _ (by omega), piecec_two_mul_add_one]
        simp
      · rw [lastc_of_gt _ h, lastc_one_of_ge _ _ (by omega)]
  · -- `eventually_le_c`
    filter_upwards [hcE.eventually_le C] with j hj n t
    rcases lt_trichotomy n (2 * N) with h | rfl | h
    · rw [lastc_of_lt _ h]
      exact le_piecec_of_lt x₀ p u β'
        (fun k hk ↦ ((hcE0 j) ▸ hj 0).trans (antitone_iterate_v j hk)) h t
    · rw [lastc_two_mul]
      exact hj t
    · rw [lastc_of_gt _ h]
      exact hj 1
  · -- `monotone_G`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [lastG_of_lt _ h, lastG_of_lt _ (by omega)]
      exact monotone_pieceOpens x₀ p u β' hkn
    · rw [lastG_of_ge _ h]
      exact le_top
  · -- `isSteinStructureOn`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [lastJ_of_lt _ h, lastω_of_lt _ h, lastX_of_lt _ _ h, lastf_of_lt _ h, lastG_of_lt _ h]
      exact isSteinStructureOn_piece x₀ p u β' n
    · rw [lastJ_of_ge _ h, lastω_of_ge _ h, coe_lastX_of_ge _ _ h, lastf_one_of_ge _ h,
        lastG_of_ge _ h]
      exact hJ'
  · -- `ω_apply_of_lt`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [lastG_of_lt _ (by omega)] at hx
      rw [lastω_of_lt _ h, lastω_of_lt _ (by omega)]
      exact pieceω_apply_of_lt hkn t hx
    · rw [lastω_of_ge _ h]
      rcases lt_or_ge k (2 * N) with hk | hk
      · rw [lastG_of_lt _ hk, mem_pieceOpens] at hx
        rw [lastω_of_lt _ hk, pieceω_one]
        exact iterate_S_σ_apply_of_le (by omega) hx
      · rw [lastω_of_ge _ hk]
  · -- `X_apply_of_lt`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [lastG_of_lt _ (by omega)] at hx
      rw [lastX_of_lt _ _ h, lastX_of_lt _ _ (by omega)]
      exact pieceX_apply_of_lt hkn t hx
    · rw [coe_lastX_of_ge _ _ h]
      rcases lt_or_ge k (2 * N) with hk | hk
      · rw [lastG_of_lt _ hk, mem_pieceOpens] at hx
        rw [lastX_of_lt _ _ hk, coe_pieceX_one]
        exact iterate_S_X_apply_of_le (by omega) hx
      · rw [coe_lastX_of_ge _ _ hk]
  · -- `f_apply_of_lt`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [lastG_of_lt _ (by omega)] at hx
      rw [lastf_of_lt _ h, lastf_of_lt _ (by omega)]
      exact piecef_apply_of_lt hkn t hx
    · obtain ⟨s, hs⟩ := exists_lastf_eq x₀ p u β' (ft := ft) n t h
      rw [hs]
      rcases lt_or_ge k (2 * N) with hk | hk
      · rw [lastG_of_lt _ hk] at hx
        rw [lastf_of_lt _ hk]
        exact ft_eq_piecef_one hU hUf s hk hx
      · rw [lastf_of_gt _ (by omega)] at hs
        rw [lastf_one_of_ge _ hk, ← hs]
  · -- `J_apply_of_lt`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [lastG_of_lt _ (by omega)] at hx
      rw [lastJ_of_lt _ h, lastJ_of_lt _ (by omega)]
      exact pieceJ_apply_of_lt hkn hx
    · rw [lastJ_of_ge _ h]
      rcases lt_or_ge k (2 * N) with hk | hk
      · rw [lastG_of_lt _ hk, mem_pieceOpens] at hx
        rw [lastJ_of_lt _ hk, pieceJ_def,
          hGJ x (hG' (iterate_S_f_apply_lt_of_le (n := N) (by omega) hx).le)]
        exact iterate_S_J_apply_of_le (by omega) hx
      · rw [lastJ_of_ge _ hk]
  · -- `preimage_Iic_e_subset`
    rcases lt_or_ge n (2 * N) with h | h
    · rw [laste_of_lt _ h, lastf_of_lt _ h, lastG_of_lt _ h]
      exact preimage_piecef_one_Iic_subset _
    · rw [lastG_of_ge _ h]
      exact fun _ _ ↦ trivial
  · -- `e_lt_apply`
    have hk : k < 2 * N := by
      by_contra hk
      exact hx (by rw [lastG_of_ge _ (not_lt.1 hk)]; trivial)
    rw [lastG_of_lt _ hk] at hx
    rw [laste_of_lt _ hk]
    rcases lt_or_ge n (2 * N) with h | h
    · rw [lastf_of_lt _ h]
      exact iterate_step_ρ_lt_piecef_apply _ hkn t hx
    · obtain ⟨s, hs⟩ := exists_lastf_eq x₀ p u β' (ft := ft) n t h
      rw [hs]
      exact iterate_step_ρ_lt_ft hcan hk hU hUf hmaps s hx

end SteinInductionState

end SymplecticGeometry

end
