/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.SplitNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.BubbleNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.GluedNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Regluing with an extra point near a flag point, on the thick domain

Let `(f, s)` be a branch of the node `f` on the component `v`, with `Z (f, s)` invertible, and
write `a = C.branchCoord Z σ (f, s) w` for coordinates `w` on `v`. Where
`a 1 ≠ 0`, the number `u = a 0 / a 1` is the coordinate of `w` centred at the moved flag point of
`(f, s)`. This file shows that, for `w` in the thick domain `TreeCurve.reglueThickDomain` with
`a 1 ≠ 0` and independent of the moved flag points of the other branches on `v`, the regluing
with an extra point `TreeCurve.reglueMove` is `Subtype.mkD`, with default
`TreeCurve.reglueMoveDefault`, of the cross ratios of the marks of the tree `C.bubbleNode f`
(`TreeCurve.reglueMove_eq_mkD_bubbleNode`). They are computed with the moved branch matrices
extended to that tree (`TreeCurve.extendBubbleNode`), the new mark at the point `1` of the new
sphere, and the gluing parameters `TreeCurve.bubbleNodeGluing` (`Smooth/Plumbing/SplitNode.lean`),
which split `τ f` into `u`, at the node of the new sphere on the side of `(f, s)`, and `τ f / u`,
at its other node.

For `u ≠ 0` the extra point is at no node that stays, and the formula of
`TreeCurve.reglueMove_eq_mkD` becomes this one: where `a 0 ≠ 0` and `a 1 ≠ 0`, the cross ratios
`TreeCurve.reglueMoveCrossRatios` are those of the plumbing of `C.bubbleNode f` above
(`TreeCurve.reglueMoveCrossRatios_eq_branchCrossRatios_bubbleNode`, from
`TreeCurve.branchCrossRatios_markAt_eq_branchCrossRatios_bubbleNode` in
`Smooth/Plumbing/SplitNode.lean`). For `u = 0` the extra point is the moved flag point of
`(f, s)`, so on the thick domain the node `f` stays (`TreeCurve.eq_zero_of_mem_reglueThickDomain`),
and the formula is that of `TreeCurve.reglueMove_eq_mkD_of_branch`, since then both gluing
parameters of the new sphere are `0 = τ f`.

Near `(((0, 0), x₀), w₀)`, for `w₀ ≠ 0` proportional to the coordinates `y (inl (f, s))` of the
flag point of `(f, s)` and `y` as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, the
hypotheses on `a 1` and on the other branches hold, so the formula holds on the thick domain
(`TreeCurve.eventually_reglueMove_eq_mkD_bubbleNode`).

The regluing with an extra point is then continuous within the thick domain at every point near
`(((0, 0), x₀), w₀)` (`TreeCurve.eventually_continuousWithinAt_reglueMove_of_flagPoint`). The
parameters of `C.bubbleNode f` in that formula are continuous within the thick domain where
`a 1 ≠ 0` (`TreeCurve.continuousWithinAt_reglueBubbleNodeParams`). Of these, only the gluing
parameters need the thick domain (`TreeCurve.continuousWithinAt_bubbleNodeGluing`): where
`u = 0` the node `f` stays, and the gluing parameter `τ f / u` tends to `0`, since
`‖τ f / u‖ ^ 2 ≤ ‖τ f‖` on the thick domain. Within the thick domain, these parameters tend to
`((0, 0), m₀)` (`TreeCurve.tendsto_reglueBubbleNodeParams`), `m₀` the coordinates
`TreeCurve.bubbleNodeVec` of the marks of `C.bubbleNode f`, which is stable and on which these
coordinates separate the special points
(`TreeCurve.eq_of_det_bubbleNodeVec_eq_zero`). So the statements of
`Smooth/Plumbing/Branch.lean` on that tree give the continuity of its cross ratios
(`TreeCurve.eventually_continuousAt_branchCrossRatios_bubbleNode`) and their membership in
`moduliSet` (`TreeCurve.eventually_branchCrossRatios_bubbleNode_mem_moduliSet`) near the
parameters, from which the continuity follows
(`TreeCurve.continuousWithinAt_of_eventually_coe_eq_branchCrossRatios`). The thick domain is
closed (`TreeCurve.isClosed_setOf_mem_reglueThickDomain`), so off it the continuity within it
holds trivially.

Where the node `f` stays (`τ f = 0`), every `w` near `w₀` is in the thick domain
(`TreeCurve.eventually_mem_reglueThickDomain_of_flagPoint`): the condition of the thick domain
at the branches of `f` reads `0 ≤ ‖a 0‖ ^ 2`, and at the other branches `e` of `v` it holds
because `C.branchCoord Z σ e w 0` stays away from `0` near `w₀`, which is at no other flag point
of `v` (`TreeCurve.eventually_eq_of_det_mulVec_eq_zero`), while `τ` is small. So near
`(((0, 0), x₀), w₀)` the regluing with an extra point is continuous within the set where `f`
stays (`TreeCurve.eventually_continuousWithinAt_reglueMove_of_stays`), and so, for
parameters with `τ f = 0`, it is continuous in `w` alone
(`TreeCurve.eventually_continuousAt_reglueMove_extraPoint_of_flagPoint`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios_eq_branchCrossRatios_bubbleNode`:
  near the flag point of a branch `(f, s)`, the cross ratios of the regluing with an extra point
  are those of a plumbing of `C.bubbleNode f`.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueMove_eq_mkD_bubbleNode`: on the thick domain,
  near the moved flag point of a branch, the regluing with an extra point is given by the cross
  ratios of `C.bubbleNode f`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_eq_mkD_bubbleNode`: the same
  near `(((0, 0), x₀), w₀)` for `w₀` at the flag point of a branch.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousWithinAt_reglueMove_of_flagPoint`:
  the regluing with an extra point is continuous within the thick domain at every point near
  `(((0, 0), x₀), w₀)` for `w₀` at the flag point of a branch.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_continuousWithinAt_reglueMove_of_stays`:
  near the same point, the regluing with an extra point is continuous within the set where the
  node of the branch stays.
* `TreeCurve.eventually_forall_eventually_continuousAt_and_mem_reglueThickDomain`:
  for parameters near `((0, 0), x₀)`, the regluing with an extra point is continuous on a
  neighbourhood of the moved flag point of each branch whose node stays, which lies in the thick
  domain.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing Matrix
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M)) [Fintype K] [Fintype M] [DecidableEq K]
  [DecidableEq M] {v : C.V}

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- **The cross ratios of the regluing with an extra point near the flag point of a branch.** Let
`(f, s)` be a branch on `v` with `Z (f, s)` invertible, and write
`a = C.branchCoord Z σ (f, s) w` with `a 0 ≠ 0` and `a 1 ≠ 0`. Then the cross ratios
`TreeCurve.reglueMoveCrossRatios` are those of the marks of `C.bubbleNode f`,
computed with the moved branch matrices extended to it, the gluing parameters `τ` split at `f` by
`u = a 0 / a 1` (`TreeCurve.bubbleNodeGluing`), and the new mark at the point `1` of the new
sphere. -/
theorem reglueMoveCrossRatios_eq_branchCrossRatios_bubbleNode {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v) {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (hdet : (Z (f, s)).det ≠ 0)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) {w : Fin 2 → ℂ}
    (h₀ : C.branchCoord Z σ (f, s) w 0 ≠ 0) (h₁ : C.branchCoord Z σ (f, s) w 1 ≠ 0) :
    C.reglueMoveCrossRatios hz y Z σ τ x w =
      (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
        (C.extendBubbleNode f σ 0 0)
        (C.bubbleNodeGluing f s τ (C.branchAffineCoord Z σ (f, s) w))
        fun o ↦ o.elim ![1, 1] (C.reglueMarks y x) := by
  have hu : C.branchAffineCoord Z σ (f, s) w ≠ 0 :=
    (C.branchAffineCoord_eq_zero_iff Z σ (f, s) h₁).not.2 h₀
  rw [reglueMoveCrossRatios_def,
    branchCrossRatios_markAt_eq_branchCrossRatios_bubbleNode (by rwa [serreGraph_src]) hz hdet σ
      (fun g hg ↦ bubbleNodeGluing_some_of_ne s τ _ hg)
      (bubbleNodeGluing_some_self_mul_none s τ hu) hu h₁ (bubbleNodeGluing_side s τ _)
      (C.branchCoord_eq_smul_branchAffineCoord Z σ (f, s) h₁)]

/-- **The regluing with an extra point near the flag point of a branch, on the thick domain.**
Let `(f, s)` be a branch on `v` with `Z (f, s)` invertible, let `w` lie in the thick domain of
`(σ, τ)` on `v`, write `a = C.branchCoord Z σ (f, s) w` with `a 1 ≠ 0`, and
let `w` be independent of the coordinates `Z e *ᵥ ![σ e, 1]` of the moved flag points of the other
branches `e` on `v`. Then the regluing with an extra point is `Subtype.mkD`, with default
`TreeCurve.reglueMoveDefault`, of the cross ratios of the marks of `C.bubbleNode f`, computed with
the moved branch matrices extended to it, the gluing parameters `τ` split at `f` by `u = a 0 / a 1`
(`TreeCurve.bubbleNodeGluing`), and the new mark at the point `1` of the new sphere. -/
theorem reglueMove_eq_mkD_bubbleNode (hC : C.IsStable) {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v) {y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ}
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (hdet : (Z (f, s)).det ≠ 0)
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {w : Fin 2 → ℂ}
    (hw : w ∈ C.reglueThickDomain Z σ τ v)
    (h₁ : C.branchCoord Z σ (f, s) w 1 ≠ 0)
    (hn : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → e ≠ (f, s) →
      (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det ≠ 0) :
    C.reglueMove hC y Z σ τ x v w =
      Subtype.mkD ((C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
        (C.extendBubbleNode f σ 0 0)
        (C.bubbleNodeGluing f s τ (C.branchAffineCoord Z σ (f, s) w))
        fun o ↦ o.elim ![1, 1] (C.reglueMarks y x))
        (C.reglueMoveDefault hC x v w) := by
  have hd := C.branchCoord_apply_zero_eq_zero_iff Z σ (f, s) w
  by_cases h₀ : C.branchCoord Z σ (f, s) w 0 = 0
  · -- The point `w` is the moved flag point of `(f, s)`, whose node then stays.
    have hτ : τ f = 0 := C.eq_zero_of_mem_reglueThickDomain hw hv h₀ h₁
    rw [C.reglueMove_eq_mkD_of_branch hC (f, s) hv hτ (hd.1 h₀)
      fun e he _ hde ↦ ?_]
    · rw [reglueBubbleCrossRatios_def, (C.branchAffineCoord_eq_zero_iff Z σ (f, s) h₁).2 h₀,
        C.bubbleNodeGluing_zero_of_eq_zero s hτ]
    · by_contra hne
      exact hn e he (fun h ↦ hne (by rw [h])) hde
  · -- The extra point is at no node that stays, and `u ≠ 0`.
    have hns : ¬ C.IsAtStayingNode Z σ τ v w := by
      rw [not_isAtStayingNode_iff]
      intro e he _
      by_cases hes : e = (f, s)
      · subst hes
        exact mt hd.2 h₀
      · exact hn e he hes
    obtain ⟨z, hz⟩ := C.marking.nonempty_compl_specialPoints v
    rw [C.reglueMove_eq_mkD hC hz hns,
      C.reglueMoveCrossRatios_eq_branchCrossRatios_bubbleNode hv hz y hdet σ τ x h₀ h₁]

section Near

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hZ in
/-- **Near the flag point of a branch, the coordinate centred at the moved flag point is
defined.** Let `(f, s)` be a branch with `Z (f, s)` invertible, let `y` satisfy
`y (inl e) = Z e *ᵥ ![0, 1]` at every branch `e`, and let `w₀ ≠ 0` be proportional to
`y (inl (f, s))`.
For `(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, the vector
`a = C.branchCoord Z σ (f, s) w` has `a 1 ≠ 0`. -/
theorem eventually_branchCoord_apply_one_ne_zero {f : C.Flag} {s : Bool}
    (hdet : (Z (f, s)).det ≠ 0) {w₀ : Fin 2 → ℂ} (hw₀ : w₀ ≠ 0)
    (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      C.branchCoord Z p.1.1.1 (f, s) p.2 1 ≠ 0 := by
  -- At the base point the first coordinate of `w₀` vanishes, so the second does not.
  let F : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) →
      ℂ := fun p ↦ C.branchCoord Z p.1.1.1 (f, s) p.2 1
  have hc : Continuous F := by fun_prop
  refine hc.continuousAt.eventually_ne ?_
  simp only [F, Prod.fst_zero]
  refine C.branchCoord_apply_one_ne_zero_of_det_eq_zero Z 0 (f, s) hdet hw₀ ?_
  rw [Pi.zero_apply]
  exact hZ (f, s) ▸ hd₀

include hy hZ in
/-- **Near the flag point of a branch, the regluing with an extra point on the thick domain.** Let
`(f, s)` be a branch on `v` with `Z (f, s)` invertible, let `y` be homogeneous coordinates of the
special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, and let `w₀ ≠ 0` be
proportional to the coordinates `y (inl (f, s))` of the flag point of `(f, s)`. For
`(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, with `w` in the thick
domain of `(σ, τ)` on `v`, the regluing with an extra point is `Subtype.mkD`, with default
`TreeCurve.reglueMoveDefault`, of the cross ratios of the marks of `C.bubbleNode f` as in
`TreeCurve.reglueMove_eq_mkD_bubbleNode`. -/
theorem eventually_reglueMove_eq_mkD_bubbleNode (hC : C.IsStable) {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v) (hdet : (Z (f, s)).det ≠ 0) {w₀ : Fin 2 → ℂ}
    (hw₀ : w₀ ≠ 0) (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v →
      C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 =
        Subtype.mkD ((C.bubbleNode f).branchCrossRatios
          (C.extendBubbleNode f Z 1 !![0, 1; 1, 0]) (C.extendBubbleNode f p.1.1.1 0 0)
          (C.bubbleNodeGluing f s p.1.1.2
            (C.branchAffineCoord Z p.1.1.1 (f, s) p.2))
          fun o ↦ o.elim ![1, 1] (C.reglueMarks y p.1.2))
          (C.reglueMoveDefault hC p.1.2 v p.2) := by
  -- `w₀` is independent of the coordinates of the other flag points of `v`.
  have hf : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → e ≠ (f, s) →
      (Matrix.of ![y (.inl e), w₀]).det ≠ 0 := by
    intro e he hne h
    have hy0 := C.ne_zero_of_det_eq_zero_imp_eq hC y hy
    exact hne (Sum.inl_injective (hy _ _ (((congrArg Sigma.fst
      (C.marking.specialPoint_inl e)).trans he).trans ((congrArg Sigma.fst
        (C.marking.specialPoint_inl (f, s))).trans hv).symm)
      (OnePoint.det_eq_zero_of_ofHomogeneous_eq
        (((OnePoint.ofHomogeneous_eq_ofHomogeneous_iff (hy0 _) hw₀).2 h).trans
          ((OnePoint.ofHomogeneous_eq_ofHomogeneous_iff (hy0 _) hw₀).2 hd₀).symm))))
  have hn : ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
      fun j ↦ y (.inr (.inr j))), w₀), ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v →
        e ≠ (f, s) → (Matrix.of ![Z e *ᵥ ![p.1.1.1 e, 1], p.2]).det ≠ 0 := by
    refine eventually_all.2 fun e ↦ ?_
    by_cases he : (flagPoint C.data e).1 = v ∧ e ≠ (f, s)
    · exact (C.eventually_det_mulVec_ne_zero y hZ (hf e he.1 he.2)).mono fun p hp _ _ ↦ hp
    · exact Eventually.of_forall fun p h hne ↦ absurd ⟨h, hne⟩ he
  filter_upwards [C.eventually_branchCoord_apply_one_ne_zero y hZ hdet hw₀ hd₀, hn]
    with p h₁ hn hw
  exact C.reglueMove_eq_mkD_bubbleNode hC hv hdet hw h₁ hn

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
variable (Z v) in
/-- The parameters `(((σ, τ), x), w)` with `w` in the thick domain of `(σ, τ)` on `v` form a closed
set. -/
theorem isClosed_setOf_mem_reglueThickDomain :
    IsClosed {p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) ×
      (Fin 2 → ℂ) | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v} := by
  simp only [mem_reglueThickDomain_iff, ofPred_forall]
  exact isClosed_iInter fun e ↦ isClosed_iInter fun _ ↦ isClosed_le (by fun_prop) (by fun_prop)

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- **The gluing parameters of `C.bubbleNode f` are continuous on the thick domain.** Let `(f, s)`
be a branch on `v` and write `a = C.branchCoord Z σ (f, s) w` and
`u = a 0 / a 1`. At a point `(((σ, τ), x), w)` with `w` in the thick domain of `(σ, τ)` on `v`
and `a 1 ≠ 0`, the gluing parameters `TreeCurve.bubbleNodeGluing f s τ u` of `C.bubbleNode f`
are continuous within the thick domain. Where `u = 0` the node `f` stays, and the gluing
parameter `τ f / u` tends to `0` since `‖τ f / u‖ ^ 2 ≤ ‖τ f‖` on the thick domain. -/
theorem continuousWithinAt_bubbleNodeGluing {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v)
    {p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) × (Fin 2 → ℂ)}
    (hp : p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v)
    (h₁ : C.branchCoord Z p.1.1.1 (f, s) p.2 1 ≠ 0) :
    ContinuousWithinAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
        (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
      C.bubbleNodeGluing f s p.1.1.2
        (C.branchAffineCoord Z p.1.1.1 (f, s) p.2))
      {p | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v} p := by
  have hu : ContinuousAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.branchAffineCoord Z p.1.1.1 (f, s) p.2) p :=
    C.continuousAt_branchAffineCoord Z (f, s) continuous_fst.fst.fst continuous_snd h₁
  have hτ (g : C.Flag) : Continuous fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦ p.1.1.2 g := by fun_prop
  -- The gluing parameter `τ f / u` of the other node of the new sphere.
  have hd : ContinuousWithinAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦ p.1.1.2 f / C.branchAffineCoord Z p.1.1.1 (f, s) p.2)
      {p | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v} p := by
    by_cases hu₀ : C.branchAffineCoord Z p.1.1.1 (f, s) p.2 = 0
    · have hτf : p.1.1.2 f = 0 := C.eq_zero_of_mem_reglueThickDomain hp hv
        ((C.branchAffineCoord_eq_zero_iff Z _ (f, s) h₁).1 hu₀) h₁
      rw [ContinuousWithinAt, hu₀, div_zero]
      have h0 : Tendsto (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦ √‖p.1.1.2 f‖) (𝓝 p) (𝓝 0) := by
        simpa [hτf] using ((hτ f).norm.sqrt).tendsto p
      refine squeeze_zero_norm' ?_ (h0.mono_left nhdsWithin_le_nhds)
      filter_upwards [self_mem_nhdsWithin] with p' hp'
      exact abs_norm (E := ℂ) _ ▸
        Real.abs_le_sqrt (C.norm_div_sq_le_of_mem_reglueThickDomain hp' hv)
    · exact ((hτ f).continuousAt.div hu hu₀).continuousWithinAt
  refine continuousWithinAt_pi.2 fun o ↦ ?_
  simp only [bubbleNodeGluing_def]
  by_cases ho₁ : o = (bif s then none else some f)
  · simpa only [ite_eq_left ho₁] using hu.continuousWithinAt
  by_cases ho₂ : o = (bif s then some f else none)
  · simpa only [ite_eq_right ho₁, ite_eq_left ho₂] using hd
  simp only [ite_eq_right ho₁, ite_eq_right ho₂]
  rcases o with _ | g
  · exact (hτ f).continuousWithinAt
  · exact (hτ g).continuousWithinAt

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
/-- **The parameters of `C.bubbleNode f` are continuous on the thick domain.** Let `(f, s)` be a
branch on `v` and write `a = C.branchCoord Z σ (f, s) w` and
`u = a 0 / a 1`. At a point `(((σ, τ), x), w)` with `w` in the thick domain of `(σ, τ)` on `v`
and `a 1 ≠ 0`, the parameters of `C.bubbleNode f` in `TreeCurve.reglueMove_eq_mkD_bubbleNode`
are continuous within the thick domain: the extension `C.extendBubbleNode f σ 0 0` of `σ`, the
gluing parameters `TreeCurve.bubbleNodeGluing f s τ u`, and the coordinates of the marks, `![1, 1]`
for the new mark `none` and `C.reglueMarks y x` for the others. -/
theorem continuousWithinAt_reglueBubbleNodeParams {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v)
    {p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) × (Fin 2 → ℂ)}
    (hp : p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v)
    (h₁ : C.branchCoord Z p.1.1.1 (f, s) p.2 1 ≠ 0) :
    ContinuousWithinAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
        (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
      ((C.extendBubbleNode f p.1.1.1 0 0, C.bubbleNodeGluing f s p.1.1.2
        (C.branchAffineCoord Z p.1.1.1 (f, s) p.2)),
        fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y p.1.2)))
      {p | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v} p :=
  ((C.continuous_extendBubbleNode f continuous_fst.fst.fst continuous_const
    continuous_const).continuousWithinAt.prodMk
      (C.continuousWithinAt_bubbleNodeGluing hv hp h₁)).prodMk
    ((C.continuous_elim_reglueMarks y).comp
      (continuous_fst.snd.prodMk continuous_const)).continuousWithinAt

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hZ in
/-- **The parameters of `C.bubbleNode f` tend to the base parameters on the thick domain.** Let
`(f, s)` be a branch on `v` with `Z (f, s)` invertible, let `y` satisfy
`y (inl e) = Z e *ᵥ ![0, 1]` at every branch `e`, and let `w₀ ≠ 0` be proportional to
`y (inl (f, s))`. As `(((σ, τ), x), w)` tends to `(((0, 0), x₀), w₀)`, where
`x₀ j = y (inr (inr j))`, with `w` in the thick domain of `(σ, τ)` on `v`, the parameters of
`C.bubbleNode f` in `TreeCurve.reglueMove_eq_mkD_bubbleNode` tend to `((0, 0), m₀)`, where
`m₀ j = C.bubbleNodeVec f Z (fun l ↦ y (inr l)) (inr j)`. -/
theorem tendsto_reglueBubbleNodeParams {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v) (hdet : (Z (f, s)).det ≠ 0) {w₀ : Fin 2 → ℂ}
    (hw₀ : w₀ ≠ 0) (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    Tendsto (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
        (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
      ((C.extendBubbleNode f p.1.1.1 0 0, C.bubbleNodeGluing f s p.1.1.2
        (C.branchAffineCoord Z p.1.1.1 (f, s) p.2)),
        fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y p.1.2)))
      (𝓝[{p | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v}]
        (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))), w₀))
      (𝓝 ((0, 0), fun j ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j))) := by
  convert (C.continuousWithinAt_reglueBubbleNodeParams y hv (by simp)
    (C.eventually_branchCoord_apply_one_ne_zero y hZ hdet hw₀ hd₀).self_of_nhds).tendsto using 2
  -- At the base point, the parameters of `C.bubbleNode f` are `((0, 0), m₀)`.
  have h0 : C.branchCoord Z 0 (f, s) w₀ 0 = 0 := by
    refine (C.branchCoord_apply_zero_eq_zero_iff Z 0 (f, s) w₀).2 ?_
    rw [Pi.zero_apply]
    exact hZ (f, s) ▸ hd₀
  simp only [Prod.fst_zero, Prod.snd_zero, extendBubbleNode_zero]
  rw [(C.branchAffineCoord_eq_zero_iff' Z 0 (f, s)).2 (Or.inl h0),
    C.bubbleNodeGluing_zero_of_eq_zero s (Pi.zero_apply f),
    C.elim_reglueMarks_self Z y f]
  exact Prod.ext (Prod.ext rfl (funext fun o ↦ by cases o <;> rfl)) rfl

include hy hZ in
/-- **The regluing with an extra point is continuous on the thick domain near the flag point of a
branch.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, let
`(f, s)` be a branch on `v`, and let `w₀ ≠ 0` be proportional to the coordinates `y (inl (f, s))`
of its flag point. Then `C.reglueMove hC y Z σ τ x v w` is continuous in `(((σ, τ), x), w)`
within the set of the parameters with `w` in the thick domain of `(σ, τ)` on `v`, at every point
near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`. -/
theorem eventually_continuousWithinAt_reglueMove_of_flagPoint (hC : C.IsStable) {f : C.Flag}
    {s : Bool} (hv : (flagPoint C.data (f, s)).1 = v) (hdet : ∀ e, (Z e).det ≠ 0)
    {w₀ : Fin 2 → ℂ} (hw₀ : w₀ ≠ 0) (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      ContinuousWithinAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2)
        {p | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v} p := by
  set T := {p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) ×
    (Fin 2 → ℂ) | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v}
  -- The parameters of `C.bubbleNode f`, and their continuity on the thick domain.
  let Φ : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) →
      (((serreGraph (C.bubbleNode f).data).E → ℂ) × ((C.bubbleNode f).Flag → ℂ)) ×
        (Option (K ⊕ M) → Fin 2 → ℂ) := fun p ↦
    ((C.extendBubbleNode f p.1.1.1 0 0, C.bubbleNodeGluing f s p.1.1.2
      (C.branchAffineCoord Z p.1.1.1 (f, s) p.2)),
      fun o ↦ o.elim ![1, 1] (C.reglueMarks y p.1.2))
  have hΦ : ∀ p ∈ T, C.branchCoord Z p.1.1.1 (f, s) p.2 1 ≠ 0 →
      ContinuousWithinAt Φ T p := fun _ hp h₁ ↦
    C.continuousWithinAt_reglueBubbleNodeParams y hv hp h₁
  have h₁ := C.eventually_branchCoord_apply_one_ne_zero y hZ (hdet (f, s)) hw₀ hd₀
  -- The statements of `Smooth/Plumbing/Branch.lean` on `C.bubbleNode f`.
  have hc := C.eventually_continuousAt_branchCrossRatios_bubbleNode y hy hZ f
  have hm := C.eventually_branchCrossRatios_bubbleNode_mem_moduliSet hC hdet y hy hZ f
  have ht : Tendsto Φ (𝓝[T] (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
      fun j ↦ y (.inr (.inr j))), w₀)) (𝓝 ((0, 0), fun j ↦
        C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j))) :=
    C.tendsto_reglueBubbleNodeParams y hZ hv (hdet (f, s)) hw₀ hd₀
  -- Near the base point, on the thick domain, everything needed holds.
  have hev : ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
      fun j ↦ y (.inr (.inr j))), w₀), p ∈ T →
        ContinuousAt (fun q ↦ (C.bubbleNode f).branchCrossRatios
          (C.extendBubbleNode f Z 1 !![0, 1; 1, 0]) q.1.1 q.1.2 q.2) (Φ p) ∧
        (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
          (Φ p).1.1 (Φ p).1.2 (Φ p).2 ∈ moduliSet (Option (K ⊕ M)) ∧
        C.branchCoord Z p.1.1.1 (f, s) p.2 1 ≠ 0 ∧
        C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 =
          Subtype.mkD ((C.bubbleNode f).branchCrossRatios
            (C.extendBubbleNode f Z 1 !![0, 1; 1, 0]) (Φ p).1.1 (Φ p).1.2 (Φ p).2)
            (C.reglueMoveDefault hC p.1.2 v p.2) := by
    filter_upwards [eventually_nhdsWithin_iff.1 (ht.eventually (hc.and hm)), h₁,
      C.eventually_reglueMove_eq_mkD_bubbleNode y hy hZ hC hv (hdet (f, s)) hw₀ hd₀]
      with p hp h₁ hf hpT
    exact ⟨(hp hpT).1, (hp hpT).2, h₁, hf hpT⟩
  filter_upwards [hev.eventually_nhds] with p hp
  by_cases hpT : p ∈ T
  swap
  · exact continuousWithinAt_of_notMem_closure
      ((C.isClosed_setOf_mem_reglueThickDomain v Z).closure_eq ▸ hpT)
  obtain ⟨hcp, -, h₁p, -⟩ := hp.self_of_nhds hpT
  refine (C.bubbleNode f).continuousWithinAt_of_eventually_coe_eq_branchCrossRatios hcp
    (hΦ p hpT h₁p) ?_ hpT
  filter_upwards [eventually_nhdsWithin_iff.2 hp] with p' h'
  obtain ⟨-, hm', -, hf'⟩ := h'
  rw [hf', Subtype.coe_mkD_of_pos hm']

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
include hy hZ in
/-- **Near the flag point of a branch whose node stays, the extra point is in the thick domain.**
Let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, let `(f, s)` be a branch on `v`, and let
`w₀ ≠ 0` be proportional to the coordinates `y (inl (f, s))` of its flag point. For
`(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, if the node `f`
stays (`τ f = 0`), then `w` lies in the thick domain of `(σ, τ)` on `v`. -/
theorem eventually_mem_reglueThickDomain_of_flagPoint [Finite K] [Finite M] {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v) {w₀ : Fin 2 → ℂ} (hw₀ : w₀ ≠ 0)
    (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      p.1.1.2 f = 0 → p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v := by
  -- At `σ = 0`, the flag point of `(f, s)` is the only one of `v` dependent on `w₀`.
  have hE := (C.eventually_eq_of_det_mulVec_eq_zero y hy hZ).self_of_nhds
  have hfs : (Matrix.of ![Z (f, s) *ᵥ ![(0 : (serreGraph C.data).E → ℂ) (f, s), 1],
      w₀]).det = 0 := by
    rwa [Pi.zero_apply, ← hZ]
  -- At the other branches of `v`, the condition of the thick domain holds strictly near the base
  -- point, where its left side vanishes and its right side does not.
  have hev (e : (serreGraph C.data).E) : ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) ×
      (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))), w₀), (flagPoint C.data e).1 = v → e.1 ≠ f →
        ‖p.1.1.2 e.1‖ * ‖C.branchCoord Z p.1.1.1 e p.2 1‖ ^ 2 <
          ‖C.branchCoord Z p.1.1.1 e p.2 0‖ ^ 2 := by
    by_cases he : (flagPoint C.data e).1 = v ∧ e.1 ≠ f
    · have h0 : C.branchCoord Z 0 e w₀ 0 ≠ 0 := fun h ↦ he.2 <| congrArg Prod.fst
        (hE (f, s) e (hv.trans he.1.symm) w₀ hw₀ hfs
          ((C.branchCoord_apply_zero_eq_zero_iff Z 0 e w₀).1 h))
      have hc₁ : Continuous fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
            ‖p.1.1.2 e.1‖ * ‖C.branchCoord Z p.1.1.1 e p.2 1‖ ^ 2 := by
        fun_prop
      have hc₀ : Continuous fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦ ‖C.branchCoord Z p.1.1.1 e p.2 0‖ ^ 2 := by
        fun_prop
      refine (hc₁.continuousAt.eventually_lt hc₀.continuousAt ?_).mono fun _ h _ _ ↦ h
      simpa only [Prod.snd_zero, Prod.fst_zero, Pi.zero_apply, norm_zero, zero_mul] using
        pow_pos (norm_pos_iff.2 h0) 2
    · exact Eventually.of_forall fun _ h hne ↦ absurd ⟨h, hne⟩ he
  filter_upwards [eventually_all.2 hev] with p hp hτ
  refine C.mem_reglueThickDomain_iff.2 fun e he ↦ ?_
  by_cases hef : e.1 = f
  · rw [hef, hτ, norm_zero, zero_mul]
    positivity
  · exact (hp e he hef).le

include hy hZ in
/-- **The regluing with an extra point is continuous where the node of a branch stays, near its
flag point.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, let
`(f, s)` be a branch on `v`, and let `w₀ ≠ 0` be proportional to the coordinates `y (inl (f, s))`
of its flag point. At every point near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, the
map `(((σ, τ), x), w) ↦ C.reglueMove hC y Z σ τ x v w` is continuous within the set where the node
`f` stays (`τ f = 0`). -/
theorem eventually_continuousWithinAt_reglueMove_of_stays (hC : C.IsStable)
    {f : C.Flag} {s : Bool} (hv : (flagPoint C.data (f, s)).1 = v) (hdet : ∀ e, (Z e).det ≠ 0)
    {w₀ : Fin 2 → ℂ} (hw₀ : w₀ ≠ 0) (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      ContinuousWithinAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2)
        {p | p.1.1.2 f = 0} p := by
  -- Near such a point, the set where `f` stays lies in the thick domain.
  filter_upwards [C.eventually_continuousWithinAt_reglueMove_of_flagPoint y hy hZ hC hv hdet hw₀
    hd₀, (C.eventually_mem_reglueThickDomain_of_flagPoint y hy hZ hv hw₀ hd₀).eventually_nhds]
    with p hc hT
  exact hc.mono_of_mem_nhdsWithin (mem_nhdsWithin_iff_eventually.2 hT)

include hy hZ in
/-- **The regluing with an extra point is continuous in the extra point near the flag point of a
branch whose node stays.** Under the hypotheses of
`TreeCurve.eventually_continuousWithinAt_reglueMove_of_stays`, for
`(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, if the node `f` stays (`τ f = 0`), then
`C.reglueMove hC y Z σ τ x v` is continuous at `w`. -/
theorem eventually_continuousAt_reglueMove_extraPoint_of_flagPoint (hC : C.IsStable)
    {f : C.Flag} {s : Bool} (hv : (flagPoint C.data (f, s)).1 = v) (hdet : ∀ e, (Z e).det ≠ 0)
    {w₀ : Fin 2 → ℂ} (hw₀ : w₀ ≠ 0) (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      p.1.1.2 f = 0 →
        ContinuousAt (fun w ↦ C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v w) p.2 := by
  filter_upwards [C.eventually_continuousWithinAt_reglueMove_of_stays y hy hZ hC hv
    hdet hw₀ hd₀] with ⟨q, w⟩ hc hτ
  -- The slice `w' ↦ (q, w')` stays in the set where `f` stays, since `τ` is fixed along it.
  exact (continuousWithinAt_univ _ _).1
    (hc.comp (Continuous.prodMk_right q).continuousWithinAt fun _ _ ↦ hτ)

include hy hZ in
/-- **Near the moved flag point of a branch whose node stays, the regluing with an extra point is
continuous, uniformly in the parameters.** Under the hypotheses of
`TreeCurve.eventually_continuousAt_reglueMove_extraPoint_of_flagPoint`, for `((σ, τ), x)` near
`((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every branch `e` on a component `v` whose node
stays (`τ e.1 = 0`), every `w` near the moved flag point `Z e *ᵥ ![σ e, 1]` lies in the thick
domain of `(σ, τ)` on `v`, and `C.reglueMove hC y Z σ τ x v` is continuous at `w`. -/
theorem eventually_forall_eventually_continuousAt_and_mem_reglueThickDomain (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (e : (serreGraph C.data).E), (flagPoint C.data e).1 = v → p.1.2 e.1 = 0 →
        ∀ᶠ w in 𝓝 (Z e *ᵥ ![p.1.1 e, 1]),
          ContinuousAt (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v) w ∧
            w ∈ C.reglueThickDomain Z p.1.1 p.1.2 v := by
  refine eventually_all.2 fun v ↦ eventually_all.2 fun e ↦ ?_
  by_cases hv : (flagPoint C.data e).1 = v
  swap
  · exact Eventually.of_forall fun p h ↦ absurd h hv
  obtain ⟨f, s⟩ := e
  have hy0 : y (.inl (f, s)) ≠ 0 := by
    rw [hZ]
    exact mulVec_vecCons_one_ne_zero (hdet _) _
  have hd0 : (Matrix.of ![y (.inl (f, s)), y (.inl (f, s))]).det = 0 := det_of_self
  -- Along `p ↦ (p, Z e *ᵥ ![σ e, 1])`, the base point goes to `(((0, 0), x₀), y (inl e))`.
  have hT : Tendsto
      (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) ↦
        (p, Z (f, s) *ᵥ ![p.1.1 (f, s), 1]))
      (𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))))
      (𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        y (.inl (f, s)))) := by
    have hc : Continuous fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
        (M → Fin 2 → ℂ) ↦ (p, Z (f, s) *ᵥ ![p.1.1 (f, s), 1]) :=
      continuous_id.prodMk (continuous_const.matrix_mulVec
        (((continuous_apply _).comp continuous_fst.fst).matrixVecCons continuous_const))
    convert hc.tendsto _ using 2
    rw [hZ]
    simp only [Prod.fst_zero, Pi.zero_apply]
  filter_upwards [hT.eventually ((C.eventually_continuousAt_reglueMove_extraPoint_of_flagPoint y hy
      hZ hC hv hdet hy0 hd0).and (C.eventually_mem_reglueThickDomain_of_flagPoint y hy hZ hv hy0
      hd0)).eventually_nhds] with p hp _ hτ
  exact ((Continuous.prodMk_right p).tendsto _).eventually hp |>.mono fun w hw ↦
    ⟨hw.1 hτ, hw.2 hτ⟩

end Near

end TreeCurve

end SymplecticGeometry.StableCurve

end
