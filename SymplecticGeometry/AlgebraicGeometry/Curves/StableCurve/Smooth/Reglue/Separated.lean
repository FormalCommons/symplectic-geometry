/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.ModuliSet
import SymplecticGeometry.Analysis.Matrix.FinTwoDisc
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# Related points under separated branch coordinates

Let `C` be a tree of spheres with invertible matrices `Z e` of Möbius coordinates at the branches
`e` of its nodes. The branch coordinates are *separated* (`TreeCurve.BranchCoordsSeparated`)
when, for any two distinct branches `e ≠ e₂` on one component, the flag point `Z e₂ *ᵥ ![0, 1]`
of `e₂` lies outside the closed unit disc of the coordinate `u ↦ Z e *ᵥ ![u, 1]` of `e`, or is its
point at infinity: with `b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])`, this is `‖b 1‖ < ‖b 0‖`. This
is the condition that `CurveChart.BranchCoordinates.flagPoint_notMem` (`StableMap/GluingChart.lean`)
gives for the charts of the regluing, which ask that the closed disc of radius `2` in the
coordinate of a branch contain no other flag point; on the unit disc it is weaker. In particular
it follows from the condition `TreeCurve.RadiusTwoDiscs` of `Smooth/Reglue/Neck.lean`
(`TreeCurve.RadiusTwoDiscs.branchCoordsSeparated`).

Under this condition, for node positions and gluing parameters `(σ, τ)` near `(0, 0)`, two points
`w` on `v` and `w'` on `v'` that are related by the plumbing at a glued node `e` from `v` to `v'`
(`TreeCurve.RegluePlumbingRel`, `τ e.1 ≠ 0`) are at no node that stays, and one of them lies in
the thick domain `TreeCurve.reglueThickDomain` of its component
(`TreeCurve.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel`). The
neighbourhood of `(0, 0)` does not depend on `e`, `w` or `w'`. With
`TreeCurve.exists_regluePlumbingRel_of_notMem_reglueThickDomain`, it follows that near `(0, 0)`
every point of the plumbed domain outside the thick domain is related at a glued node to a nonzero
point of the thick domain of the next component, neither of them at a node that stays
(`TreeCurve.eventually_exists_regluePlumbingRel_of_notMem_reglueThickDomain`).

The proof needs no compactness. Write `N = Z e * !![1, σ e; 0, 1]`, `a = C.branchCoord Z σ e w`
(which is `adjugate N *ᵥ w`), and, for another branch `e₂` on `v`, `N₂ = Z e₂ * !![1, σ e₂; 0, 1]`,
`a₂ = C.branchCoord Z σ e₂ w` and `P = adjugate N₂ * N`. Then `N.det • a₂ = P *ᵥ a`
(`Matrix.det_smul_adjugate_mulVec`), and at `σ = 0` the first row of `P` is `![b 1, -b 0]`. So
for `σ` near `0` there is a margin `‖P 0 1‖ - ‖P 0 0‖` bounded below, and since `‖a 0‖ < ‖a 1‖`
the first entry of `P *ᵥ a` has norm at least this margin times `‖a 1‖`
(`Matrix.norm_mul_sub_norm_mul_le_norm_mulVec_zero`), while the second has norm at most
`(‖P 1 0‖ + ‖P 1 1‖) * ‖a 1‖` (`Matrix.norm_mulVec_one_le`). For `τ` near `0` this gives the
thick condition at `e₂`, and the first entry of `a₂` is nonzero, so `w` is not at the moved flag
point of `e₂`. At `e` itself, `u * u' = τ e.1` for the coordinates `u` of `w` and `u'` of `w'`
gives `‖τ e.1‖ ≤ ‖u‖ ^ 2` or `‖τ e.1‖ ≤ ‖u'‖ ^ 2`, the thick condition
at `e` or at `e.rev` (`TreeCurve.thick_or_thick_of_regluePlumbingRel`).

So, for a stable `C` and `((σ, τ), x)` near `((0, 0), x₀)`, related points have the same
regluing with an extra point `TreeCurve.reglueMove`, with one neighbourhood for all pairs
(`TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel`). At a node that stays this is
`TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel_of_eq_zero`. At a glued node, the cross
ratios `TreeCurve.reglueMoveCrossRatios` lie in `moduliSet` at whichever of the two points is
thick (`TreeCurve.eventually_forall_reglueMoveCrossRatios_mem_moduliSet`), and the glued case
`TreeCurve.reglueMove_eq_of_regluePlumbingRel_of_ne_zero`, at `e` or at `e.rev`, applies.

## Main results

* `TreeCurve.RadiusTwoDiscs.branchCoordsSeparated`: disjoint discs of radius `2` give separated
  branch coordinates.
* `TreeCurve.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel`:
  under separated branch coordinates, near `(0, 0)`, two points related at a glued node are at
  no node that stays, and one of them is in the thick domain.
* `TreeCurve.eventually_exists_regluePlumbingRel_of_notMem_reglueThickDomain`: under separated
  branch coordinates, near `(0, 0)`, a point of the plumbed domain outside the thick domain is
  related at a glued node to a nonzero point of the thick domain of the next component, and
  neither point is at a node that stays.
* `TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel`: under separated branch coordinates,
  near `((0, 0), x₀)`, related points have the same regluing with an extra point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

section Separated

variable {L : Type*} (C : TreeCurve L)

/-- The branch coordinates `Z` are *separated* when, for any two distinct branches `e ≠ e₂` on one
component, `b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has `‖b 1‖ < ‖b 0‖`: the flag point
`Z e₂ *ᵥ ![0, 1]` of `e₂` lies outside the closed unit disc of the coordinate
`u ↦ Z e *ᵥ ![u, 1]` of `e`, or is its point at infinity. -/
def BranchCoordsSeparated (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ e e₂ : (serreGraph C.data).E, (flagPoint C.data e).1 = (flagPoint C.data e₂).1 → e ≠ e₂ →
    ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 1‖ < ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 0‖

theorem branchCoordsSeparated_iff (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) :
    C.BranchCoordsSeparated Z ↔
      ∀ e e₂ : (serreGraph C.data).E, (flagPoint C.data e).1 = (flagPoint C.data e₂).1 →
        e ≠ e₂ →
        ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 1‖ < ‖(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 0‖ :=
  Iff.rfl

end Separated

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

variable {C} in
/-- **Disjoint discs of radius `2` give separated branch coordinates.** If the closed discs of
radius `2` in the coordinates `Z e` are pairwise disjoint on each component
(`TreeCurve.RadiusTwoDiscs`), then the branch coordinates are separated
(`TreeCurve.BranchCoordsSeparated`): the flag point `Z e₂ *ᵥ ![0, 1]` of a branch `e₂` is the
centre of its own disc, so it misses the closed disc of radius `2`, and so that of radius `1`, of
every other branch `e` on its component. -/
theorem RadiusTwoDiscs.branchCoordsSeparated
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ} (hD : C.RadiusTwoDiscs Z y) :
    C.BranchCoordsSeparated Z := fun e e₂ he hne ↦ by
  have hv : (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e₂)).1 := by
    rw [Marking.fst_specialPoint_inl, Marking.fst_specialPoint_inl, serreGraph_src,
      serreGraph_src, he]
  simpa only [one_mul, ← one_fin_two, mul_one] using
    (Z e).lt_norm_adjugate_mul_mulVec_of_det_ne_zero (σ := 0) (ρ := 1) zero_le_one
      (by norm_num) fun u hu ↦ hD.pairwise_disjoint e e₂ hne hv u 0 hu (by simp)

/-- **At a glued node, one of two related points is thick at the node.** If `w` and `w'` are
related by the plumbing at the node of `e`, with `a = C.branchCoord Z σ e w` and
`a' = C.branchCoord Z σ e.rev w'`, then `‖τ e.1‖ * ‖a 1‖ ^ 2 ≤ ‖a 0‖ ^ 2` or
`‖τ e.1‖ * ‖a' 1‖ ^ 2 ≤ ‖a' 0‖ ^ 2`: the thick condition holds at `e` or at `e.rev`. -/
theorem thick_or_thick_of_regluePlumbingRel
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {e : (serreGraph C.data).E} {w w' : Fin 2 → ℂ}
    (hr : C.RegluePlumbingRel Z σ τ e w w') :
    ‖τ e.1‖ * ‖C.branchCoord Z σ e w 1‖ ^ 2 ≤ ‖C.branchCoord Z σ e w 0‖ ^ 2 ∨
      ‖τ e.1‖ * ‖C.branchCoord Z σ ((serreGraph C.data).rev e) w' 1‖ ^ 2 ≤
        ‖C.branchCoord Z σ ((serreGraph C.data).rev e) w' 0‖ ^ 2 := by
  obtain ⟨h1, h1', -, -, h, -⟩ := C.regluePlumbingRel_iff.1 hr
  have hn : ‖C.branchAffineCoord Z σ e w‖ *
      ‖C.branchAffineCoord Z σ ((serreGraph C.data).rev e) w'‖ = ‖τ e.1‖ := by
    rw [← norm_mul, h]
  have key : ∀ (f : (serreGraph C.data).E) (u : Fin 2 → ℂ), C.branchCoord Z σ f u 1 ≠ 0 →
      (‖τ e.1‖ * ‖C.branchCoord Z σ f u 1‖ ^ 2 ≤ ‖C.branchCoord Z σ f u 0‖ ^ 2 ↔
        ‖τ e.1‖ ≤ ‖C.branchAffineCoord Z σ f u‖ ^ 2) := fun f u hu ↦ by
    rw [norm_branchAffineCoord, div_pow, le_div_iff₀ (by positivity)]
  rw [key e w h1, key _ w' h1']
  by_contra hc
  rw [not_or, not_le, not_le] at hc
  obtain ⟨hc, hc'⟩ := hc
  have : (‖C.branchAffineCoord Z σ e w‖ *
      ‖C.branchAffineCoord Z σ ((serreGraph C.data).rev e) w'‖) ^ 2 < ‖τ e.1‖ ^ 2 := by
    rw [mul_pow, sq ‖τ e.1‖]
    exact mul_lt_mul'' hc hc' (by positivity) (by positivity)
  rw [hn] at this
  exact lt_irrefl _ this

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}

/-- The matrix `adjugate N₂ * N` that passes from the coordinate of the branch `e`, moved by
`σ e`, to that of the branch `e₂`, moved by `σ e₂`. -/
private abbrev changeMatrix (σ : (serreGraph C.data).E → ℂ) (e e₂ : (serreGraph C.data).E) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  adjugate (Z e₂ * !![1, σ e₂; 0, 1]) * (Z e * !![1, σ e; 0, 1])

/-- Under separated branch coordinates, for `(σ, τ)` near `(0, 0)`, the matrices
`changeMatrix σ e e₂` of distinct branches on one component have a first row with
`‖P 0 0‖ < ‖P 0 1‖`, and the margin `‖P 0 1‖ - ‖P 0 0‖` dominates `‖τ e₂.1‖` times the norm of
the second row. -/
private theorem eventually_changeMatrix [Finite K] [Finite M]
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), ∀ e e₂ : (serreGraph C.data).E,
      (flagPoint C.data e).1 = (flagPoint C.data e₂).1 → e ≠ e₂ →
      ‖C.changeMatrix (Z := Z) p.1 e e₂ 0 0‖ < ‖C.changeMatrix (Z := Z) p.1 e e₂ 0 1‖ ∧
      ‖p.2 e₂.1‖ * (‖C.changeMatrix (Z := Z) p.1 e e₂ 1 0‖ +
          ‖C.changeMatrix (Z := Z) p.1 e e₂ 1 1‖) ^ 2 <
        (‖C.changeMatrix (Z := Z) p.1 e e₂ 0 1‖ - ‖C.changeMatrix (Z := Z) p.1 e e₂ 0 0‖) ^ 2 := by
  refine eventually_all.2 fun e ↦ eventually_all.2 fun e₂ ↦ ?_
  by_cases hv : (flagPoint C.data e).1 = (flagPoint C.data e₂).1
  swap
  · exact Eventually.of_forall fun _ h ↦ absurd h hv
  by_cases he : e = e₂
  · exact Eventually.of_forall fun _ _ h ↦ absurd he h
  have hb := (C.branchCoordsSeparated_iff Z).1 hsep e e₂ hv he
  have hz : ∀ f, (0 : (serreGraph C.data).E → ℂ) f = 0 := Pi.zero_apply
  -- At `σ = 0` the first row of the matrix is `![b 1, -b 0]`.
  have h0 : C.changeMatrix (Z := Z) (0 : (serreGraph C.data).E → ℂ) e e₂ 0 0 =
      (adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 1 := by
    simp only [changeMatrix, hz, ← one_fin_two, mul_one]
    simp [adjugate_fin_two, vecMul, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have h1 : C.changeMatrix (Z := Z) (0 : (serreGraph C.data).E → ℂ) e e₂ 0 1 =
      -(adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])) 0 := by
    simp only [changeMatrix, hz, ← one_fin_two, mul_one]
    simp [adjugate_fin_two, vecMul, mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hc : Continuous fun σ : (serreGraph C.data).E → ℂ ↦ C.changeMatrix (Z := Z) σ e e₂ := by
    unfold changeMatrix
    fun_prop
  have hc' : Continuous fun p : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ) ↦
      C.changeMatrix (Z := Z) p.1 e e₂ := hc.comp continuous_fst
  have hent : ∀ i j, Continuous fun p : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ) ↦
      ‖C.changeMatrix (Z := Z) p.1 e e₂ i j‖ := fun i j ↦
    ((continuous_apply j).comp ((continuous_apply i).comp hc')).norm
  have hτ : Continuous fun p : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ) ↦ ‖p.2 e₂.1‖ :=
    ((continuous_apply e₂.1).comp continuous_snd).norm
  have hlt : ‖C.changeMatrix (Z := Z) (0 : (serreGraph C.data).E → ℂ) e e₂ 0 0‖ <
      ‖C.changeMatrix (Z := Z) (0 : (serreGraph C.data).E → ℂ) e e₂ 0 1‖ := by
    rwa [h0, h1, norm_neg]
  have hA := ((hent 0 0).continuousAt (x := 0)).eventually_lt ((hent 0 1).continuousAt) hlt
  have hz' : (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)).2 e₂.1 = 0 :=
    (congrFun Prod.snd_zero _).trans (Pi.zero_apply _)
  have hbase : ‖(0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)).2 e₂.1‖ *
      (‖C.changeMatrix (Z := Z) (0 : (serreGraph C.data).E → ℂ) e e₂ 1 0‖ +
        ‖C.changeMatrix (Z := Z) (0 : (serreGraph C.data).E → ℂ) e e₂ 1 1‖) ^ 2 <
      (‖C.changeMatrix (Z := Z) (0 : (serreGraph C.data).E → ℂ) e e₂ 0 1‖ -
        ‖C.changeMatrix (Z := Z) (0 : (serreGraph C.data).E → ℂ) e e₂ 0 0‖) ^ 2 := by
    rw [hz', norm_zero, zero_mul]
    exact pow_pos (sub_pos.2 hlt) 2
  have hB := ((hτ.mul (((hent 1 0).add (hent 1 1)).pow 2)).continuousAt (x := 0)).eventually_lt
    ((((hent 0 1).sub (hent 0 0)).pow 2).continuousAt) hbase
  filter_upwards [hA, hB] with p hpA hpB _ _
  exact ⟨hpA, hpB⟩

/-- One side of the main result: if `(σ, τ)` satisfies the conclusion of
`eventually_changeMatrix`, the node of the branch `e` on `v` is glued and `w` has a coordinate
`u` with `‖u‖ < 1` at `e`, then `w` is at no node that stays and, at every other branch `e₂` on
`v`, satisfies the thick condition and is not at the moved flag point of `e₂`. -/
private theorem not_isAtStayingNode_and_thick_of_changeMatrix
    (hdet : ∀ e, (Z e).det ≠ 0) {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ}
    (hp : ∀ e e₂ : (serreGraph C.data).E,
      (flagPoint C.data e).1 = (flagPoint C.data e₂).1 → e ≠ e₂ →
      ‖C.changeMatrix (Z := Z) σ e e₂ 0 0‖ < ‖C.changeMatrix (Z := Z) σ e e₂ 0 1‖ ∧
      ‖τ e₂.1‖ * (‖C.changeMatrix (Z := Z) σ e e₂ 1 0‖ +
          ‖C.changeMatrix (Z := Z) σ e e₂ 1 1‖) ^ 2 <
        (‖C.changeMatrix (Z := Z) σ e e₂ 0 1‖ - ‖C.changeMatrix (Z := Z) σ e e₂ 0 0‖) ^ 2)
    {v : C.V} {e : (serreGraph C.data).E} (he : (flagPoint C.data e).1 = v) (hτ : τ e.1 ≠ 0)
    {w : Fin 2 → ℂ} (h1 : C.branchCoord Z σ e w 1 ≠ 0)
    (hu : ‖C.branchAffineCoord Z σ e w‖ < 1) :
    ¬ C.IsAtStayingNode Z σ τ v w ∧ ∀ e₂ : (serreGraph C.data).E, (flagPoint C.data e₂).1 = v →
      e₂ ≠ e → ‖τ e₂.1‖ * ‖C.branchCoord Z σ e₂ w 1‖ ^ 2 ≤ ‖C.branchCoord Z σ e₂ w 0‖ ^ 2 ∧
        C.branchCoord Z σ e₂ w 0 ≠ 0 := by
  rw [branchAffineCoord_def] at hu
  set a := C.branchCoord Z σ e w
  have ha1 : 0 < ‖a 1‖ := norm_pos_iff.2 h1
  have ha : ‖a 0‖ ≤ ‖a 1‖ := by
    rw [norm_div, div_lt_one ha1] at hu
    exact hu.le
  have hd : 0 < ‖(Z e * !![1, σ e; 0, 1]).det‖ := by
    rw [det_mul_fin_two_of_one_zero_one]
    exact norm_pos_iff.2 (hdet e)
  have side : ∀ e₂ : (serreGraph C.data).E, (flagPoint C.data e₂).1 = v → e₂ ≠ e →
      ‖τ e₂.1‖ * ‖C.branchCoord Z σ e₂ w 1‖ ^ 2 ≤ ‖C.branchCoord Z σ e₂ w 0‖ ^ 2 ∧
        C.branchCoord Z σ e₂ w 0 ≠ 0 := by
    intro e₂ he₂ hne
    obtain ⟨hP, ht⟩ := hp e e₂ (he.trans he₂.symm) (Ne.symm hne)
    set P := C.changeMatrix (Z := Z) σ e e₂
    set x := C.branchCoord Z σ e₂ w
    have hx : ∀ i, ‖(Z e * !![1, σ e; 0, 1]).det‖ * ‖x i‖ = ‖(P *ᵥ a) i‖ := fun i ↦ by
      rw [← norm_mul, ← smul_eq_mul, ← Pi.smul_apply]
      simp only [x, a, branchCoord_def]
      rw [det_smul_adjugate_mulVec (Z e * !![1, σ e; 0, 1])]
    have h0 : (‖P 0 1‖ - ‖P 0 0‖) * ‖a 1‖ ≤ ‖(P *ᵥ a) 0‖ := by
      have := P.norm_mul_sub_norm_mul_le_norm_mulVec_zero a
      have : ‖P 0 0‖ * ‖a 0‖ ≤ ‖P 0 0‖ * ‖a 1‖ := by gcongr
      linarith
    have h1' : ‖(P *ᵥ a) 1‖ ≤ (‖P 1 0‖ + ‖P 1 1‖) * ‖a 1‖ := by
      have := P.norm_mulVec_one_le a
      have : ‖P 1 0‖ * ‖a 0‖ ≤ ‖P 1 0‖ * ‖a 1‖ := by gcongr
      linarith
    have hm : 0 < (‖P 0 1‖ - ‖P 0 0‖) * ‖a 1‖ := mul_pos (sub_pos.2 hP) ha1
    refine ⟨?_, fun h ↦ ?_⟩
    · refine le_of_mul_le_mul_left ?_ (pow_pos hd 2)
      calc ‖(Z e * !![1, σ e; 0, 1]).det‖ ^ 2 * (‖τ e₂.1‖ * ‖x 1‖ ^ 2)
          = ‖τ e₂.1‖ * ‖(P *ᵥ a) 1‖ ^ 2 := by rw [← hx 1]; ring
        _ ≤ ‖τ e₂.1‖ * ((‖P 1 0‖ + ‖P 1 1‖) * ‖a 1‖) ^ 2 := by gcongr
        _ = ‖τ e₂.1‖ * (‖P 1 0‖ + ‖P 1 1‖) ^ 2 * ‖a 1‖ ^ 2 := by ring
        _ ≤ (‖P 0 1‖ - ‖P 0 0‖) ^ 2 * ‖a 1‖ ^ 2 := by gcongr
        _ = ((‖P 0 1‖ - ‖P 0 0‖) * ‖a 1‖) ^ 2 := by ring
        _ ≤ ‖(P *ᵥ a) 0‖ ^ 2 := by gcongr
        _ = ‖(Z e * !![1, σ e; 0, 1]).det‖ ^ 2 * ‖x 0‖ ^ 2 := by rw [← hx 0]; ring
    · have := hx 0
      rw [h, norm_zero, mul_zero] at this
      linarith
  refine ⟨C.not_isAtStayingNode_iff.2 fun e₂ he₂ hτ₂ hdet₂ ↦ ?_, side⟩
  by_cases hne : e₂ = e
  · exact hτ (hne ▸ hτ₂)
  · exact (side e₂ he₂ hne).2 ((C.branchCoord_apply_zero_eq_zero_iff Z σ e₂ w).2 hdet₂)

/-- **Under separated branch coordinates, one of two points related at a glued node is thick.**
Let the matrices `Z e` be invertible, and suppose that the branch coordinates are separated
(`TreeCurve.BranchCoordsSeparated`): for any two distinct branches `e ≠ e₂` on one component,
`b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has `‖b 1‖ < ‖b 0‖`: the flag point of
`e₂` lies outside the closed unit disc of the coordinate `u ↦ Z e *ᵥ ![u, 1]`. For `(σ, τ)` near
`(0, 0)`, let the branch `e` join the component `v` to the component `v'`, with `τ e.1 ≠ 0`, and
let `w` on `v` and `w'` on `v'` be related by the plumbing at the node of `e`. Then neither point
is at a node that stays, and `w` is in the thick domain of `v` or `w'` is in that of `v'`. The
neighbourhood does not depend on `e`, `w` or `w'`. -/
theorem eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel
    [Finite K] [Finite M] (hdet : ∀ e, (Z e).det ≠ 0)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
      ∀ (v v' : C.V) (e : (serreGraph C.data).E), (serreGraph C.data).src e = v →
      (serreGraph C.data).tgt e = v' → p.2 e.1 ≠ 0 → ∀ w w' : Fin 2 → ℂ,
      C.RegluePlumbingRel Z p.1 p.2 e w w' →
      ¬ C.IsAtStayingNode Z p.1 p.2 v w ∧ ¬ C.IsAtStayingNode Z p.1 p.2 v' w' ∧
        (w ∈ C.reglueThickDomain Z p.1 p.2 v ∨ w' ∈ C.reglueThickDomain Z p.1 p.2 v') := by
  filter_upwards [C.eventually_changeMatrix hsep] with p hp v v' e hv hv' hτ w w' hr
  have he : (flagPoint C.data e).1 = v := (serreGraph_src e).symm.trans hv
  have he' : (flagPoint C.data ((serreGraph C.data).rev e)).1 = v' :=
    (serreGraph_src _).symm.trans ((SerreGraph.src_rev _ e).trans hv')
  have hτ' : p.2 ((serreGraph C.data).rev e).1 ≠ 0 := by rwa [serreGraph_rev_fst]
  have hr' := C.regluePlumbingRel_rev_iff.2 hr
  obtain ⟨h1, -, hu, -, -, -⟩ := C.regluePlumbingRel_iff.1 hr
  obtain ⟨h1', -, hu', -, -, -⟩ := C.regluePlumbingRel_iff.1 hr'
  obtain ⟨hn, hs⟩ := C.not_isAtStayingNode_and_thick_of_changeMatrix hdet hp he hτ h1 hu
  obtain ⟨hn', hs'⟩ := C.not_isAtStayingNode_and_thick_of_changeMatrix hdet hp he' hτ' h1' hu'
  refine ⟨hn, hn', ?_⟩
  rcases C.thick_or_thick_of_regluePlumbingRel (C.regluePlumbingRel_rev_iff.1 hr') with h | h
  · refine .inl (C.mem_reglueThickDomain_iff.2 fun e₂ he₂ ↦ ?_)
    by_cases hne : e₂ = e
    · exact hne ▸ h
    · exact (hs e₂ he₂ hne).1
  · refine .inr (C.mem_reglueThickDomain_iff.2 fun e₂ he₂ ↦ ?_)
    by_cases hne : e₂ = (serreGraph C.data).rev e
    · rw [hne, serreGraph_rev_fst]
      exact h
    · exact (hs' e₂ he₂ hne).1

/-- **Under separated branch coordinates, a point in a neck is related to a thick point.** Let the
matrices `Z e` be invertible and the branch coordinates separated
(`TreeCurve.BranchCoordsSeparated`). For
`(σ, τ)` near `(0, 0)`, every point `w` of the plumbed domain of a component `v` that is not in
its thick domain has a branch `e` from `v` whose node is glued (`τ e.1 ≠ 0`) and a point `w' ≠ 0`
of the component `v'` of `e.rev` related to `w` by the plumbing at the node of `e`, such that
neither `w` nor `w'` is at a node that stays and `w'` is in the thick domain of `v'`. The
neighbourhood does not depend on `v` or `w`. -/
theorem eventually_exists_regluePlumbingRel_of_notMem_reglueThickDomain
    [Finite K] [Finite M] (hdet : ∀ e, (Z e).det ≠ 0)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ∈ C.regluePlumbedDomain Z p.1 p.2 v →
        w ∉ C.reglueThickDomain Z p.1 p.2 v →
        ∃ (e : (serreGraph C.data).E) (w' : Fin 2 → ℂ), (serreGraph C.data).src e = v ∧
          p.2 e.1 ≠ 0 ∧ C.RegluePlumbingRel Z p.1 p.2 e w w' ∧ w' ≠ 0 ∧
          ¬ C.IsAtStayingNode Z p.1 p.2 v w ∧
          ¬ C.IsAtStayingNode Z p.1 p.2 ((serreGraph C.data).tgt e) w' ∧
          w' ∈ C.reglueThickDomain Z p.1 p.2 ((serreGraph C.data).tgt e) := by
  have hτ : ∀ᶠ p in 𝓝 (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), ∀ f, ‖p.2 f‖ < 1 :=
    (continuous_snd.tendsto (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ))).eventually
      (Pi.eventually_forall_norm_lt one_pos)
  filter_upwards [hτ,
    C.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel hdet hsep]
    with p hτ hS v w hwP hwT
  obtain ⟨e, w', hv, hτ₀, hr⟩ :=
    C.exists_regluePlumbingRel_of_notMem_reglueThickDomain hτ hdet hwP hwT
  obtain ⟨hn, hn', hT⟩ := hS v _ e hv rfl hτ₀ w w' hr
  exact ⟨e, w', hv, hτ₀, hr, C.right_ne_zero_of_regluePlumbingRel hr, hn, hn',
    hT.resolve_left hwT⟩

section Near

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Near `((0, 0), x₀)`, related points have the same regluing with an extra point.** Let `C`
be stable, let `y` be homogeneous coordinates of the actual special points of `C` as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, with `y (inl e) = Z e *ᵥ ![0, 1]`, and let the
matrices `Z e` be invertible and the branch coordinates separated
(`TreeCurve.BranchCoordsSeparated`): for distinct branches `e ≠ e₂` on one component,
`b = adjugate (Z e) *ᵥ (Z e₂ *ᵥ ![0, 1])` has `‖b 1‖ < ‖b 0‖`. For
`((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, let the branch `e` join the
component `v` to the component `v'`, and let `w` on `v` and `w'` on `v'` be related by the
plumbing at the node of `e`. Then the regluing with the extra point at `w` on `v` is the one at
`w'` on `v'`. The neighbourhood does not depend on `e`, `w` or `w'`. -/
theorem eventually_reglueMove_eq_of_regluePlumbingRel (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hsep : C.BranchCoordsSeparated Z) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v v' : C.V) (e : (serreGraph C.data).E), (serreGraph C.data).src e = v →
      (serreGraph C.data).tgt e = v' → ∀ w w' : Fin 2 → ℂ,
      C.RegluePlumbingRel Z p.1.1 p.1.2 e w w' →
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w = C.reglueMove hC y Z p.1.1 p.1.2 p.2 v' w' := by
  filter_upwards [C.eventually_reglueMove_eq_of_regluePlumbingRel_of_eq_zero y hy hZ hC hdet,
    C.eventually_forall_reglueMoveCrossRatios_mem_moduliSet y hy hZ hC hdet hyC,
    (continuous_fst.tendsto _).eventually
      (C.eventually_not_isAtStayingNode_and_mem_reglueThickDomain_of_regluePlumbingRel hdet hsep)]
    with p h0 hm hs v v' e hv hv' w w' hr
  by_cases hτ : p.1.2 e.1 = 0
  · exact h0 v v' e hv hv' hτ w w' hr
  obtain ⟨hn, hn', hT⟩ := hs v v' e hv hv' hτ w w' hr
  have hr' := C.regluePlumbingRel_rev_iff.2 hr
  obtain ⟨h1, h1', -, -, -, -⟩ := C.regluePlumbingRel_iff.1 hr
  have hw : w ≠ 0 := fun h ↦ h1 (by simp [h])
  have hw' : w' ≠ 0 := fun h ↦ h1' (by simp [h])
  obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v).infinite_compl.nonempty
  obtain ⟨z', hz'⟩ := (C.marking.finite_specialPoints v').infinite_compl.nonempty
  rcases hT with hT | hT
  · exact C.reglueMove_eq_of_regluePlumbingRel_of_ne_zero hC hv hv' hz y p.2 hτ (hdet e)
      (hdet _) hr hn hn' (hm v w hw hT hn z hz)
  · -- `w'` is thick: apply the glued case at the branch `e.rev` from `v'` to `v`.
    exact (C.reglueMove_eq_of_regluePlumbingRel_of_ne_zero hC
      ((SerreGraph.src_rev _ e).trans hv') ((SerreGraph.tgt_rev _ e).trans hv) hz' y p.2
      (by rwa [serreGraph_rev_fst]) (hdet _) (hdet _) hr' hn' hn
      (hm v' w' hw' hT hn' z' hz')).symm

end Near

end TreeCurve

end SymplecticGeometry.StableCurve

end
