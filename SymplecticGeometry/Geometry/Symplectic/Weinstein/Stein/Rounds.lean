/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Stein.PieceOpens

/-!
# The record of the induction when every round is taken

When every round of the recursion over the critical points
(`SymplecticGeometry.SteinInductionState.iterate`) can be taken, its pieces, their barriers,
almost complex structures, open sets and levels form a record
`SymplecticGeometry.SteinInduction` of the induction over sublevels.

## Main declarations

* `SymplecticGeometry.SteinInductionState.u_le_apply_succ_of_canStep`: the bound of a round is at
  most the critical value crossed by the next round, when both can be taken.
* `SymplecticGeometry.SteinInductionState.exists_mem_pieceOpens_of_canStep` and
  `SymplecticGeometry.SteinInductionState.iSup_pieceOpens_of_canStep`: when every round is taken,
  the open sets of the pieces cover the manifold.
* `SymplecticGeometry.SteinInductionState.nonempty_steinInduction_of_forall_canStep`: when every
  round is taken from a state whose stage is `(ω₀, X₀, f₀)` with positions `b`, there is a record
  `SymplecticGeometry.SteinInduction ω₀ X₀ f₀ b`.

This is the case of infinitely many critical points in the induction over sublevels of the proof
of Theorem 13.9 of [CieliebakEliashberg2012].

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

variable (x₀ p u β')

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
  eq_top_iff.2 fun x _ ↦ Opens.mem_iSup.2 (exists_mem_pieceOpens_of_canStep x₀ p u β' hcan x)

variable {x₀ p u β'}

/-- **The record of the induction when every round is taken.** On a Hausdorff manifold, let
`x₀` be a state of the recursion whose stage is `(ω₀, X₀, f₀)` and whose positions are `b`, and
let every round of the recursion from `x₀` across the points `p k`, with bounds `u k` and levels
`β' k`, be taken. Then there is a record `SymplecticGeometry.SteinInduction ω₀ X₀ f₀ b` of the
induction over sublevels. -/
theorem nonempty_steinInduction_of_forall_canStep (hσ : x₀.2.S.σ = ω₀) (hX : x₀.2.S.X = X₀)
    (hf : x₀.2.S.f = f₀) (hv : x₀.2.v = b)
    (hcan : ∀ k, (iterate x₀ p u β' k).2.CanStep (p k) (u k) (β' k)) :
    Nonempty (SteinInduction ω₀ X₀ f₀ b) :=
  ⟨{ ω := pieceω x₀ p u β'
     X := pieceX x₀ p u β'
     f := piecef x₀ p u β'
     isWeinsteinHomotopy := isWeinsteinHomotopy_piece x₀ p u β'
     ω_zero_zero := (pieceω_zero_zero x₀ p u β').trans hσ
     X_zero_zero := (coe_pieceX_zero_zero x₀ p u β').trans hX
     f_zero_zero := (piecef_zero_zero x₀ p u β').trans hf
     ω_succ_zero := pieceω_succ_zero x₀ p u β'
     X_succ_zero := pieceX_succ_zero x₀ p u β'
     f_succ_zero := piecef_succ_zero x₀ p u β'
     c := piecec x₀ p u β'
     isRegularBarrier_c := isRegularBarrier_piecec x₀ p u β'
     c_zero_zero := fun j ↦ (piecec_zero_zero x₀ p u β' j).trans (congrFun hv j)
     c_succ_zero := piecec_succ_zero x₀ p u β'
     c' := fun j ↦ (exists_piecec_eq x₀ p u β' j).choose
     eventually_c_eq := fun j ↦ (exists_piecec_eq x₀ p u β' j).choose_spec
     eventually_le_c := eventually_le_piecec x₀ p u β'
       (fun k ↦ u_le_apply_succ_of_canStep (hcan k) (hcan (k + 1)))
       (strictMono_apply_of_canStep hcan).monotone (tendsto_apply_atTop_of_canStep hcan)
     J := pieceJ x₀ p u β'
     G := pieceOpens x₀ p u β'
     monotone_G := monotone_pieceOpens x₀ p u β'
     iSup_G := iSup_pieceOpens_of_canStep x₀ p u β' hcan
     isSteinStructureOn := isSteinStructureOn_piece x₀ p u β'
     ω_apply_of_lt := pieceω_apply_of_lt
     X_apply_of_lt := pieceX_apply_of_lt
     f_apply_of_lt := piecef_apply_of_lt
     J_apply_of_lt := pieceJ_apply_of_lt
     e := fun n ↦ ((iterate x₀ p u β' (n / 2)).2.step (hcan (n / 2))).ρ 1
     tendsto_e := tendsto_iterate_step_ρ hcan
     preimage_Iic_e_subset := fun n ↦ preimage_piecef_one_Iic_subset (hcan (n / 2))
     e_lt_apply := fun hkn t _ hx ↦ iterate_step_ρ_lt_piecef_apply (hcan _) hkn t hx }⟩

end SteinInductionState

end SymplecticGeometry

end
