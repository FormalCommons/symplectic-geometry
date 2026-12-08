/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.Induction

/-!
# The open sets and the levels of the pieces of the recursion

The recursion over the critical points (`SymplecticGeometry.SteinInductionState.iterate`) glues
its rounds into pieces: piece `2 k` is the homotopy of round `k`, piece `2 k + 1` the constant
family at its end. This file gives each piece the open set on which its end is Stein, the open
sublevel `{f < a}` of the state after its round, with the almost complex structure of that state,
and shows that the later pieces fix what the earlier ones built there. It also gives the levels
below which the ends of the pieces stay inside these open sets, and shows that they tend to
infinity when every round is taken.

## Main declarations

* `SymplecticGeometry.SteinInductionState.roundHomotopy_ft_apply_of_apply_le` and its siblings
  for the form and the field: the homotopy of a round is fixed on the sublevel `{f ≤ a}` of the
  stage of its state. `SymplecticGeometry.SteinInductionState.le_roundHomotopy_ft_apply`: it
  stays at least `v` where the function of the stage does, for `v ≤ a`.
* `SymplecticGeometry.SteinInductionState.monotone_iterate_S_a`,
  `SymplecticGeometry.SteinInductionState.iterate_S_f_apply_lt_of_le`,
  `SymplecticGeometry.SteinInductionState.iterate_S_f_apply_of_le` (and the same for the form,
  the field and the almost complex structure) and
  `SymplecticGeometry.SteinInductionState.iterate_S_a_le_apply`: the levels `a` of the states
  increase, and a point of the open sublevel `{f < a}` of a state stays in that of every later
  state, which keeps its form, field, function and almost complex structure there, while off it
  every later function stays at least `a`.
* `SymplecticGeometry.SteinInductionState.pieceOpens` and
  `SymplecticGeometry.SteinInductionState.pieceJ`: the open set and the almost complex structure
  of piece `n`, the open sublevel `{f < a}` of state `n / 2 + 1` and its almost complex
  structure. The end of each piece is Stein on its open set
  (`SymplecticGeometry.SteinInductionState.isSteinStructureOn_piece`), the open sets increase
  (`SymplecticGeometry.SteinInductionState.monotone_pieceOpens`), and every later piece, at every
  time, and every later almost complex structure agree on it with the end of the piece
  (`SymplecticGeometry.SteinInductionState.piecef_apply_of_lt` and its siblings).
* `SymplecticGeometry.SteinInductionState.preimage_piecef_one_Iic_subset` and
  `SymplecticGeometry.SteinInductionState.iterate_step_ρ_lt_piecef_apply`: the marked level
  `ρ 1` of the step of round `n / 2` bounds a sublevel of the end of piece `n` inside its open
  set, and every later piece stays above it off that open set.
* `SymplecticGeometry.SteinInductionState.strictMono_apply_of_canStep`,
  `SymplecticGeometry.SteinInductionState.tendsto_apply_atTop_of_canStep` and
  `SymplecticGeometry.SteinInductionState.tendsto_iterate_step_ρ`: when every round is taken, the
  critical values crossed increase strictly, and they and the marked levels tend to infinity.
* `SymplecticGeometry.SteinInductionState.u_le_apply_succ_of_canStep`: the bound of a round is at
  most the critical value crossed by the next round, when both can be taken.
* `SymplecticGeometry.SteinInductionState.exists_mem_pieceOpens_of_canStep` and
  `SymplecticGeometry.SteinInductionState.iSup_pieceOpens_of_canStep`: when every round is taken,
  the open sets of the pieces cover the manifold.

These are the open sets `G`, the almost complex structures `J` and the levels `e` of
`SymplecticGeometry.SteinInduction`, for the pieces of the rounds; they follow the induction over
sublevels in the proof of Theorem 13.9 of [CieliebakEliashberg2012].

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

section Round

variable [T2Space M] {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f₀ : M → ℝ} {b : ℕ → ℝ} {β : ℝ} (st : SteinInductionState ω₀ X₀ f₀ b β) {q : M} {u β' : ℝ}

/-- On the sublevel `{f ≤ a}` of the stage of a state, the forms of the homotopy of a round are
the form of the stage. -/
theorem roundHomotopy_ωt_apply_of_apply_le (t : unitInterval) {x : M} (hx : st.S.f x ≤ st.S.a) :
    ((st.roundHomotopy q u β').ωt t).val x = st.S.σ.val x := by
  by_cases h : st.CanStep q u β'
  · rw [st.roundHomotopy_of_canStep h]
    exact (st.step h).ωt_apply_of_apply_le t hx
  · rw [st.roundHomotopy_ωt_of_not h]

/-- On the sublevel `{f ≤ a}` of the stage of a state, the fields of the homotopy of a round are
the field of the stage. -/
theorem roundHomotopy_Xt_apply_of_apply_le (t : unitInterval) {x : M} (hx : st.S.f x ≤ st.S.a) :
    (st.roundHomotopy q u β').Xt t x = st.S.X x := by
  by_cases h : st.CanStep q u β'
  · rw [st.roundHomotopy_of_canStep h]
    exact (st.step h).Xt_apply_of_apply_le t hx
  · rw [st.roundHomotopy_Xt_of_not h]

/-- On the sublevel `{f ≤ a}` of the stage of a state, the functions of the homotopy of a round
are the function of the stage. -/
theorem roundHomotopy_ft_apply_of_apply_le (t : unitInterval) {x : M} (hx : st.S.f x ≤ st.S.a) :
    (st.roundHomotopy q u β').ft t x = st.S.f x := by
  by_cases h : st.CanStep q u β'
  · rw [st.roundHomotopy_of_canStep h]
    exact (st.step h).ft_apply_of_apply_le t hx
  · rw [st.roundHomotopy_ft_of_not h]

/-- For a level `v` at most the level `a` of the stage of a state, the functions of the homotopy
of a round stay at least `v` where the function of the stage is. -/
theorem le_roundHomotopy_ft_apply (t : unitInterval) {v : ℝ} (hv : v ≤ st.S.a) {x : M}
    (hx : v ≤ st.S.f x) : v ≤ (st.roundHomotopy q u β').ft t x := by
  by_cases h : st.CanStep q u β'
  · rw [st.roundHomotopy_of_canStep h]
    exact (st.step h).le_ft_apply_of_le t hv hx
  · rwa [st.roundHomotopy_ft_of_not h]

end Round

section Iterate

variable [T2Space M] {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f₀ : M → ℝ} {b : ℕ → ℝ} {x₀ : Σ β, SteinInductionState ω₀ X₀ f₀ b β} {p : ℕ → M}
  {u β' : ℕ → ℝ}

/-- The level `a` of the stage of state `k + 1` is at least that of state `k`. -/
theorem iterate_S_a_le_succ (k : ℕ) :
    (iterate x₀ p u β' k).2.S.a ≤ (iterate x₀ p u β' (k + 1)).2.S.a := by
  by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
  · rw [iterate_succ_S h]
    exact ((iterate x₀ p u β' k).2.a_lt_step_ρ h).trans
      ((iterate x₀ p u β' k).2.step_ρ_lt_next_a h) |>.le
  · rw [iterate_succ_of_not h]

/-- The levels `a` of the stages of the states increase. -/
theorem monotone_iterate_S_a : Monotone fun k ↦ (iterate x₀ p u β' k).2.S.a :=
  monotone_nat_of_le_succ iterate_S_a_le_succ

/-- The almost complex structure of state `k + 1` equals that of state `k` on the sublevel
`{f ≤ a}` of the stage of state `k`. -/
theorem iterate_succ_S_J_apply_of_apply_le {k : ℕ} {x : M}
    (hx : (iterate x₀ p u β' k).2.S.f x ≤ (iterate x₀ p u β' k).2.S.a) :
    (iterate x₀ p u β' (k + 1)).2.S.J.toEndomorphism x =
      (iterate x₀ p u β' k).2.S.J.toEndomorphism x := by
  by_cases h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)
  · rw [iterate_succ_S h, next_S_J]
    exact ((iterate x₀ p u β' k).2.step h).toEndomorphism_eq_of_apply_le hx
  · rw [iterate_succ_of_not h]

/-- A point of the open sublevel `{f < a}` of the stage of state `k` lies in the open sublevel
of the stage of every later state. -/
theorem iterate_S_f_apply_lt_of_le {k n : ℕ} (hkn : k ≤ n) {x : M}
    (hx : (iterate x₀ p u β' k).2.S.f x < (iterate x₀ p u β' k).2.S.a) :
    (iterate x₀ p u β' n).2.S.f x < (iterate x₀ p u β' n).2.S.a := by
  induction n, hkn using Nat.le_induction with
  | base => exact hx
  | succ n hkn ih =>
    rw [iterate_succ_S_f, roundHomotopy_ft_apply_of_apply_le _ 1 ih.le]
    exact ih.trans_le (iterate_S_a_le_succ n)

/-- On the open sublevel `{f < a}` of the stage of state `k`, every later state has the function
of state `k`. -/
theorem iterate_S_f_apply_of_le {k n : ℕ} (hkn : k ≤ n) {x : M}
    (hx : (iterate x₀ p u β' k).2.S.f x < (iterate x₀ p u β' k).2.S.a) :
    (iterate x₀ p u β' n).2.S.f x = (iterate x₀ p u β' k).2.S.f x := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    rw [iterate_succ_S_f,
      roundHomotopy_ft_apply_of_apply_le _ 1 (iterate_S_f_apply_lt_of_le hkn hx).le, ih]

/-- On the open sublevel `{f < a}` of the stage of state `k`, every later state has the form of
state `k`. -/
theorem iterate_S_σ_apply_of_le {k n : ℕ} (hkn : k ≤ n) {x : M}
    (hx : (iterate x₀ p u β' k).2.S.f x < (iterate x₀ p u β' k).2.S.a) :
    (iterate x₀ p u β' n).2.S.σ.val x = (iterate x₀ p u β' k).2.S.σ.val x := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    rw [iterate_succ_S_σ,
      roundHomotopy_ωt_apply_of_apply_le _ 1 (iterate_S_f_apply_lt_of_le hkn hx).le, ih]

/-- On the open sublevel `{f < a}` of the stage of state `k`, every later state has the field of
state `k`. -/
theorem iterate_S_X_apply_of_le {k n : ℕ} (hkn : k ≤ n) {x : M}
    (hx : (iterate x₀ p u β' k).2.S.f x < (iterate x₀ p u β' k).2.S.a) :
    (iterate x₀ p u β' n).2.S.X x = (iterate x₀ p u β' k).2.S.X x := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    rw [iterate_succ_S_X,
      roundHomotopy_Xt_apply_of_apply_le _ 1 (iterate_S_f_apply_lt_of_le hkn hx).le, ih]

/-- On the open sublevel `{f < a}` of the stage of state `k`, every later state has the almost
complex structure of state `k`. -/
theorem iterate_S_J_apply_of_le {k n : ℕ} (hkn : k ≤ n) {x : M}
    (hx : (iterate x₀ p u β' k).2.S.f x < (iterate x₀ p u β' k).2.S.a) :
    (iterate x₀ p u β' n).2.S.J.toEndomorphism x =
      (iterate x₀ p u β' k).2.S.J.toEndomorphism x := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    rw [iterate_succ_S_J_apply_of_apply_le (iterate_S_f_apply_lt_of_le hkn hx).le, ih]

/-- Off the open sublevel `{f < a}` of the stage of state `k`, the functions of every later
state stay at least that level `a`. -/
theorem iterate_S_a_le_apply {k n : ℕ} (hkn : k ≤ n) {x : M}
    (hx : (iterate x₀ p u β' k).2.S.a ≤ (iterate x₀ p u β' k).2.S.f x) :
    (iterate x₀ p u β' k).2.S.a ≤ (iterate x₀ p u β' n).2.S.f x := by
  induction n, hkn using Nat.le_induction with
  | base => exact hx
  | succ n hkn ih =>
    rw [iterate_succ_S_f]
    exact le_roundHomotopy_ft_apply _ 1 (monotone_iterate_S_a hkn) ih

/-- When round `k` can be taken, the critical value `f₀ (p k)` it crosses lies below the level
`c''` of state `k + 1`. -/
theorem apply_lt_iterate_succ_S_c'' {k : ℕ}
    (h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    f₀ (p k) < (iterate x₀ p u β' (k + 1)).2.S.c'' := by
  rw [iterate_succ_S h]
  exact ((iterate x₀ p u β' k).2.next_S_c''_mem_Ioo h).1

/-- When rounds `k` and `k + 1` can be taken, the bound `u k` of round `k` is at most the
critical value `f₀ (p (k + 1))` crossed by round `k + 1`. -/
theorem u_le_apply_succ_of_canStep {k : ℕ}
    (h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k))
    (h' : (iterate x₀ p u β' (k + 1)).2.CanStep (p (k + 1)) (u (k + 1)) (β' (k + 1))) :
    u k ≤ f₀ (p (k + 1)) := by
  have hc := apply_lt_iterate_succ_S_c'' h
  have hc' := h'.c''_lt
  have hcrit := h'.isManifoldNondegenerateCriticalPoint.mem_criticalPoints
  refine h.u_le_apply _ hcrit (lt_of_not_ge fun hle ↦ ?_)
  -- Otherwise `p (k + 1)` is a critical point with value in `(c'', β]` for state `k`, so it is
  -- `p k`, whose value lies below the level `c''` of state `k + 1`.
  have hmem : p (k + 1) ∈ criticalPoints 𝓘(ℝ, E) f₀ ∩
      f₀ ⁻¹' Ioc (iterate x₀ p u β' k).2.S.c'' (iterate x₀ p u β' k).1 :=
    ⟨hcrit, h.c''_lt.trans (hc.trans hc'), hle⟩
  rw [h.criticalPoints_inter_preimage_Ioc, mem_singleton_iff] at hmem
  rw [hmem] at hc'
  exact lt_irrefl _ (hc.trans hc')

/-- When every round can be taken, the critical values `f₀ (p k)` crossed by the rounds increase
strictly. -/
theorem strictMono_apply_of_canStep
    (hcan : ∀ k, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    StrictMono fun k ↦ f₀ (p k) :=
  strictMono_nat_of_lt_succ fun k ↦
    (apply_lt_iterate_succ_S_c'' (hcan k)).trans (hcan (k + 1)).c''_lt

/-- When every round can be taken, the critical values `f₀ (p k)` crossed by the rounds tend to
infinity: they increase strictly, and only finitely many critical points of `f₀` lie in a band
above the level `c''` of the first stage. -/
theorem tendsto_apply_atTop_of_canStep
    (hcan : ∀ k, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    Tendsto (fun k ↦ f₀ (p k)) atTop atTop := by
  have hmono := strictMono_apply_of_canStep hcan
  have hc₀ : Monotone fun k ↦ (iterate x₀ p u β' k).2.S.c'' :=
    monotone_nat_of_le_succ fun k ↦
      ((hcan k).c''_lt.trans (apply_lt_iterate_succ_S_c'' (hcan k))).le
  refine tendsto_atTop_atTop_of_monotone' hmono.monotone fun ⟨C, hC⟩ ↦ ?_
  refine (Set.infinite_of_injective_forall_mem (f := p)
    (s := criticalPoints 𝓘(ℝ, E) f₀ ∩ f₀ ⁻¹' Ioc (iterate x₀ p u β' 0).2.S.c'' C)
    (hmono.injective.of_comp (f := f₀))
    fun k ↦ ⟨(hcan k).isManifoldNondegenerateCriticalPoint.mem_criticalPoints,
      (hc₀ (Nat.zero_le k)).trans_lt (hcan k).c''_lt, hC ⟨k, rfl⟩⟩)
    ((iterate x₀ p u β' 0).2.S.finite_criticalPoints_inter_preimage_Ioc C)

/-- The marked level at the end of the step of round `k` lies above the critical value
`f₀ (p k)` it crosses. -/
private theorem apply_lt_iterate_step_ρ {k : ℕ}
    (h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    f₀ (p k) < ((iterate x₀ p u β' k).2.step h).ρ 1 :=
  (iterate x₀ p u β' k).2.S.f_apply_of_le h.c''_lt.le ▸
    ((iterate x₀ p u β' k).2.step h).apply_lt_ρ 1

end Iterate

section Pieces

variable [T2Space M] {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} {X₀ : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {f₀ : M → ℝ} {b : ℕ → ℝ} (x₀ : Σ β, SteinInductionState ω₀ X₀ f₀ b β) (p : ℕ → M)
  (u β' : ℕ → ℝ)

/-- The forms at the end of piece `n` are the form of state `n / 2 + 1`. -/
theorem pieceω_one (n : ℕ) : pieceω x₀ p u β' n 1 = (iterate x₀ p u β' (n / 2 + 1)).2.S.σ := by
  rw [pieceω_def, ite_self, iterate_succ_S_σ]

/-- The field at the end of piece `n` is the field of state `n / 2 + 1`. -/
theorem coe_pieceX_one (n : ℕ) :
    ⇑(pieceX x₀ p u β' n 1) = (iterate x₀ p u β' (n / 2 + 1)).2.S.X := by
  rw [coe_pieceX, ite_self, iterate_succ_S_X]

/-- The function at the end of piece `n` is the function of state `n / 2 + 1`. -/
theorem piecef_one (n : ℕ) : piecef x₀ p u β' n 1 = (iterate x₀ p u β' (n / 2 + 1)).2.S.f := by
  rw [piecef_def, ite_self, iterate_succ_S_f]

/-- **The open sets of the pieces.** For piece `n`, the open sublevel `{f < a}` of the stage of
state `n / 2 + 1`, the state at the end of round `n / 2`. -/
noncomputable def pieceOpens (n : ℕ) : Opens M :=
  (iterate x₀ p u β' (n / 2 + 1)).2.S.sublevelOpens (iterate x₀ p u β' (n / 2 + 1)).2.S.a

theorem pieceOpens_def (n : ℕ) :
    pieceOpens x₀ p u β' n =
      (iterate x₀ p u β' (n / 2 + 1)).2.S.sublevelOpens (iterate x₀ p u β' (n / 2 + 1)).2.S.a :=
  (rfl)

theorem mem_pieceOpens {n : ℕ} {x : M} :
    x ∈ pieceOpens x₀ p u β' n ↔
      (iterate x₀ p u β' (n / 2 + 1)).2.S.f x < (iterate x₀ p u β' (n / 2 + 1)).2.S.a := by
  rw [pieceOpens_def, SteinStage.mem_sublevelOpens]

/-- **The almost complex structures of the pieces.** For piece `n`, that of the stage of state
`n / 2 + 1`. -/
noncomputable def pieceJ (n : ℕ) : SmoothAlmostComplexStructure 𝓘(ℝ, E) M :=
  (iterate x₀ p u β' (n / 2 + 1)).2.S.J

theorem pieceJ_def (n : ℕ) : pieceJ x₀ p u β' n = (iterate x₀ p u β' (n / 2 + 1)).2.S.J :=
  (rfl)

/-- The open sets of the pieces increase. -/
theorem monotone_pieceOpens : Monotone (pieceOpens x₀ p u β') := by
  intro k n hkn x hx
  rw [mem_pieceOpens] at hx ⊢
  exact iterate_S_f_apply_lt_of_le (by omega) hx

/-- **The end of each piece is Stein on its open set**, for its almost complex structure. -/
theorem isSteinStructureOn_piece (n : ℕ) :
    IsSteinStructureOn (pieceJ x₀ p u β' n) (pieceω x₀ p u β' n 1) (pieceX x₀ p u β' n 1)
      (piecef x₀ p u β' n 1) (pieceOpens x₀ p u β' n) := by
  rw [pieceJ_def, pieceω_one, coe_pieceX_one, piecef_one, pieceOpens_def]
  exact SteinStage.isSteinStructureOn_sublevelOpens _

variable {x₀ p u β'}

/-- When every round can be taken, every point lies in the open set of some piece. -/
theorem exists_mem_pieceOpens_of_canStep
    (hcan : ∀ k, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) (x : M) :
    ∃ n, x ∈ pieceOpens x₀ p u β' n := by
  -- Take a round `k` with `f₀ x < f₀ (p k)`; then `f₀ x` lies below the level `c''` of state
  -- `k + 1`, and the step of round `k + 1` leaves `x` below its marked level.
  obtain ⟨k, hk⟩ := ((tendsto_apply_atTop_of_canStep hcan).eventually_gt_atTop (f₀ x)).exists
  set st := (iterate x₀ p u β' (k + 1)).2
  have h := hcan (k + 1)
  have hxc : f₀ x < st.S.c'' := hk.trans (apply_lt_iterate_succ_S_c'' (hcan k))
  have hxm : st.S.f x ≤ (st.step h).m :=
    ((st.S.apply_le_of_lt hxc).trans_lt (h.c''_lt.trans_eq (st.S.f_apply_of_le h.c''_lt.le).symm
      |>.trans (st.step h).apply_lt_m)).le
  have hxρ : (st.step h).ft 1 x ≤ (st.step h).ρ 1 :=
    (Set.ext_iff.1 ((st.step h).preimage_Iic_ρ 1) x).2 hxm
  refine ⟨2 * (k + 1), ?_⟩
  rw [mem_pieceOpens, show 2 * (k + 1) / 2 + 1 = k + 1 + 1 by omega, iterate_succ_S h, next_S_f]
  exact hxρ.trans_lt (st.step_ρ_lt_next_a h)

/-- When every round can be taken, the open sets of the pieces cover the manifold. -/
theorem iSup_pieceOpens_of_canStep
    (hcan : ∀ k, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    ⨆ n, pieceOpens x₀ p u β' n = ⊤ :=
  eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 (exists_mem_pieceOpens_of_canStep hcan x)

/-- For `k < n`, piece `n` at every time has on the open set of piece `k` the form of the end of
piece `k`. -/
theorem pieceω_apply_of_lt {k n : ℕ} (hkn : k < n) (t : unitInterval) {x : M}
    (hx : x ∈ pieceOpens x₀ p u β' k) :
    (pieceω x₀ p u β' n t).val x = (pieceω x₀ p u β' k 1).val x := by
  rw [mem_pieceOpens] at hx
  rw [pieceω_one, pieceω_def]
  rcases (show n / 2 = k / 2 ∨ k / 2 + 1 ≤ n / 2 by omega) with h | h
  · rw [ite_eq_right (c := Even n) (by rintro ⟨m, rfl⟩; omega), ← iterate_succ_S_σ, h]
  · rw [roundHomotopy_ωt_apply_of_apply_le _ _ (iterate_S_f_apply_lt_of_le h hx).le,
      iterate_S_σ_apply_of_le h hx]

/-- For `k < n`, piece `n` at every time has on the open set of piece `k` the field of the end
of piece `k`. -/
theorem pieceX_apply_of_lt {k n : ℕ} (hkn : k < n) (t : unitInterval) {x : M}
    (hx : x ∈ pieceOpens x₀ p u β' k) :
    pieceX x₀ p u β' n t x = pieceX x₀ p u β' k 1 x := by
  rw [mem_pieceOpens] at hx
  rw [coe_pieceX_one, coe_pieceX]
  rcases (show n / 2 = k / 2 ∨ k / 2 + 1 ≤ n / 2 by omega) with h | h
  · rw [ite_eq_right (c := Even n) (by rintro ⟨m, rfl⟩; omega), ← iterate_succ_S_X, h]
  · rw [roundHomotopy_Xt_apply_of_apply_le _ _ (iterate_S_f_apply_lt_of_le h hx).le,
      iterate_S_X_apply_of_le h hx]

/-- For `k < n`, piece `n` at every time has on the open set of piece `k` the function of the
end of piece `k`. -/
theorem piecef_apply_of_lt {k n : ℕ} (hkn : k < n) (t : unitInterval) {x : M}
    (hx : x ∈ pieceOpens x₀ p u β' k) :
    piecef x₀ p u β' n t x = piecef x₀ p u β' k 1 x := by
  rw [mem_pieceOpens] at hx
  rw [piecef_one, piecef_def]
  rcases (show n / 2 = k / 2 ∨ k / 2 + 1 ≤ n / 2 by omega) with h | h
  · rw [ite_eq_right (c := Even n) (by rintro ⟨m, rfl⟩; omega), ← iterate_succ_S_f, h]
  · rw [roundHomotopy_ft_apply_of_apply_le _ _ (iterate_S_f_apply_lt_of_le h hx).le,
      iterate_S_f_apply_of_le h hx]

/-- For `k < n`, the almost complex structure of piece `n` agrees on the open set of piece `k`
with that of piece `k`. -/
theorem pieceJ_apply_of_lt {k n : ℕ} (hkn : k < n) {x : M} (hx : x ∈ pieceOpens x₀ p u β' k) :
    (pieceJ x₀ p u β' n).toEndomorphism x = (pieceJ x₀ p u β' k).toEndomorphism x := by
  rw [mem_pieceOpens] at hx
  rw [pieceJ_def, pieceJ_def, iterate_S_J_apply_of_le (by omega) hx]

/-- The marked level at the end of the step of round `k` lies below the level `a` of state
`k + 1`. -/
theorem iterate_step_ρ_lt_iterate_succ_S_a {k : ℕ}
    (h : (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    ((iterate x₀ p u β' k).2.step h).ρ 1 < (iterate x₀ p u β' (k + 1)).2.S.a := by
  rw [iterate_succ_S h]
  exact (iterate x₀ p u β' k).2.step_ρ_lt_next_a h

/-- When round `n / 2` can be taken, the sublevel of the end of piece `n` at the marked level
`ρ 1` of the step of that round lies in the open set of piece `n`. -/
theorem preimage_piecef_one_Iic_subset {n : ℕ}
    (h : (iterate x₀ p u β' (n / 2)).2.CanStep (p (n / 2)) (u (n / 2)) (β' (n / 2))) :
    piecef x₀ p u β' n 1 ⁻¹' Iic (((iterate x₀ p u β' (n / 2)).2.step h).ρ 1) ⊆
      pieceOpens x₀ p u β' n := by
  rw [piecef_one, pieceOpens_def]
  exact SteinStage.preimage_Iic_subset_sublevelOpens _ (iterate_step_ρ_lt_iterate_succ_S_a h)

/-- When round `k / 2` can be taken, every later piece stays, off the open set of piece `k`,
above the marked level `ρ 1` of the step of that round. -/
theorem iterate_step_ρ_lt_piecef_apply {k n : ℕ}
    (h : (iterate x₀ p u β' (k / 2)).2.CanStep (p (k / 2)) (u (k / 2)) (β' (k / 2)))
    (hkn : k < n) (t : unitInterval) {x : M} (hx : x ∉ pieceOpens x₀ p u β' k) :
    ((iterate x₀ p u β' (k / 2)).2.step h).ρ 1 < piecef x₀ p u β' n t x := by
  rw [mem_pieceOpens, not_lt] at hx
  refine (iterate_step_ρ_lt_iterate_succ_S_a h).trans_le ?_
  rw [piecef_def]
  rcases (show n / 2 = k / 2 ∨ k / 2 + 1 ≤ n / 2 by omega) with h' | h'
  · rwa [ite_eq_right (c := Even n) (by rintro ⟨m, rfl⟩; omega), ← iterate_succ_S_f, h']
  · exact le_roundHomotopy_ft_apply _ _ (monotone_iterate_S_a h') (iterate_S_a_le_apply h' hx)

/-- When every round can be taken, the marked levels `ρ 1` of the steps of the rounds, taken
for piece `n` at round `n / 2`, tend to infinity. -/
theorem tendsto_iterate_step_ρ
    (hcan : ∀ k, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    Tendsto (fun n ↦ ((iterate x₀ p u β' (n / 2)).2.step (hcan (n / 2))).ρ 1) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ (apply_lt_iterate_step_ρ (hcan (n / 2))).le)
    ((tendsto_apply_atTop_of_canStep hcan).comp
      (Nat.tendsto_div_const_atTop two_ne_zero))

end Pieces

end SteinInductionState

end SymplecticGeometry

end
