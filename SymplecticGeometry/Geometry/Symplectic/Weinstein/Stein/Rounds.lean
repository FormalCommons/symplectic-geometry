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
     iSup_G := iSup_pieceOpens_of_canStep hcan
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
