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
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# Regluing with an extra point near a flag point, on the thick domain

Let `(f, s)` be a branch of the node `f` on the component `v`, with `Z (f, s)` invertible, and
write `a = adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w` for coordinates `w` on `v`. Where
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
`Smooth/Plumbing/Branch.lean` on that tree give the continuity of its cross ratios and their
membership in `moduliSet` near the parameters, from which the continuity follows
(`TreeCurve.continuousWithinAt_of_eventually_coe_eq_branchCrossRatios`). The thick domain is
closed (`TreeCurve.isClosed_setOf_mem_reglueThickDomain`), so off it the continuity within it
holds trivially.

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
`a = adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w` with `a 0 ≠ 0` and `a 1 ≠ 0`. Then the
cross ratios `TreeCurve.reglueMoveCrossRatios` are those of the marks of `C.bubbleNode f`,
computed with the moved branch matrices extended to it, the gluing parameters `τ` split at `f` by
`u = a 0 / a 1` (`TreeCurve.bubbleNodeGluing`), and the new mark at the point `1` of the new
sphere. -/
theorem reglueMoveCrossRatios_eq_branchCrossRatios_bubbleNode {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v) {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (hdet : (Z (f, s)).det ≠ 0)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) {w : Fin 2 → ℂ}
    (h₀ : (adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w) 0 ≠ 0)
    (h₁ : (adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w) 1 ≠ 0) :
    C.reglueMoveCrossRatios hz y Z σ τ x w =
      (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
        (C.extendBubbleNode f σ 0 0)
        (C.bubbleNodeGluing f s τ ((adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w) 0 /
          (adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w) 1))
        fun o ↦ o.elim ![1, 1] (C.reglueMarks y x) := by
  rw [reglueMoveCrossRatios_def,
    branchCrossRatios_markAt_eq_branchCrossRatios_bubbleNode (by rwa [serreGraph_src]) hz hdet σ
      (fun g hg ↦ bubbleNodeGluing_some_of_ne s τ _ hg)
      (bubbleNodeGluing_some_self_mul_none s τ (div_ne_zero h₀ h₁)) (div_ne_zero h₀ h₁) h₁
      (bubbleNodeGluing_side s τ _)]
  generalize adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w = a at h₁ ⊢
  ext i
  fin_cases i <;> simp [mul_div_cancel₀ _ h₁]

/-- **The regluing with an extra point near the flag point of a branch, on the thick domain.**
Let `(f, s)` be a branch on `v` with `Z (f, s)` invertible, let `w` lie in the thick domain of
`(σ, τ)` on `v`, write `a = adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w` with `a 1 ≠ 0`, and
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
    (h₁ : (adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w) 1 ≠ 0)
    (hn : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → e ≠ (f, s) →
      (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det ≠ 0) :
    C.reglueMove hC y Z σ τ x v w =
      Subtype.mkD ((C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
        (C.extendBubbleNode f σ 0 0)
        (C.bubbleNodeGluing f s τ ((adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w) 0 /
          (adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w) 1))
        fun o ↦ o.elim ![1, 1] (C.reglueMarks y x))
        (C.reglueMoveDefault hC x v w) := by
  have hd := adjugate_mul_affine_mulVec_zero_eq_zero_iff (Z (f, s)) (σ (f, s)) w
  by_cases h₀ : (adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w) 0 = 0
  · -- The point `w` is the moved flag point of `(f, s)`, whose node then stays.
    have hτ : τ f = 0 := C.eq_zero_of_mem_reglueThickDomain hw hv h₀ h₁
    rw [C.reglueMove_eq_mkD_of_branch hC (f, s) hv hτ (hd.1 h₀)
      fun e he _ hde ↦ ?_]
    · rw [reglueBubbleCrossRatios_def, h₀, zero_div, C.bubbleNodeGluing_zero_of_eq_zero s hτ]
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
    obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v).infinite_compl.nonempty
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
`a = adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w` has `a 1 ≠ 0`. -/
theorem eventually_adjugate_mulVec_one_ne_zero {f : C.Flag} {s : Bool}
    (hdet : (Z (f, s)).det ≠ 0) {w₀ : Fin 2 → ℂ} (hw₀ : w₀ ≠ 0)
    (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1 ≠ 0 := by
  -- At the base point, `a = adjugate (Z (f, s)) *ᵥ w₀` has `a 0 = 0` and `a ≠ 0`, so `a 1 ≠ 0`.
  let F : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) →
      ℂ := fun p ↦ (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1
  have hc : Continuous F := by fun_prop
  refine hc.continuousAt.eventually_ne fun h1 ↦ ?_
  have h0 := (adjugate_mul_affine_mulVec_zero_eq_zero_iff _ 0 w₀).2 (hZ (f, s) ▸ hd₀)
  simp only [F, Prod.fst_zero] at h1
  rw [Pi.zero_apply] at h1
  have ha : adjugate (Z (f, s) * !![1, 0; 0, 1]) *ᵥ w₀ = 0 := by
    ext i
    fin_cases i
    · exact h0
    · exact h1
  exact adjugate_mulVec_ne_zero (by rwa [← one_fin_two, mul_one]) hw₀ ha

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
            ((adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
              (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1))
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
  filter_upwards [C.eventually_adjugate_mulVec_one_ne_zero y hZ hdet hw₀ hd₀, hn]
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
be a branch on `v` and write `a = adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w` and
`u = a 0 / a 1`. At a point `(((σ, τ), x), w)` with `w` in the thick domain of `(σ, τ)` on `v`
and `a 1 ≠ 0`, the gluing parameters `TreeCurve.bubbleNodeGluing f s τ u` of `C.bubbleNode f`
are continuous within the thick domain. Where `u = 0` the node `f` stays, and the gluing
parameter `τ f / u` tends to `0` since `‖τ f / u‖ ^ 2 ≤ ‖τ f‖` on the thick domain. -/
theorem continuousWithinAt_bubbleNodeGluing {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v)
    {p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) × (Fin 2 → ℂ)}
    (hp : p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v)
    (h₁ : (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1 ≠ 0) :
    ContinuousWithinAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
        (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
      C.bubbleNodeGluing f s p.1.1.2
        ((adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
          (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1))
      {p | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v} p := by
  have ha (i : Fin 2) : Continuous fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) i := by
    fun_prop
  have hu : ContinuousAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
          (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1) p :=
    (ha 0).continuousAt.div (ha 1).continuousAt h₁
  have hτ (g : C.Flag) : Continuous fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦ p.1.1.2 g := by fun_prop
  -- The gluing parameter `τ f / u` of the other node of the new sphere.
  have hd : ContinuousWithinAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦ p.1.1.2 f /
        ((adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
          (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1))
      {p | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v} p := by
    by_cases hu₀ : (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
        (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1 = 0
    · have hτf : p.1.1.2 f = 0 := C.eq_zero_of_mem_reglueThickDomain hp hv
        ((div_eq_zero_iff.1 hu₀).resolve_right h₁) h₁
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
branch on `v` and write `a = adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w` and
`u = a 0 / a 1`. At a point `(((σ, τ), x), w)` with `w` in the thick domain of `(σ, τ)` on `v`
and `a 1 ≠ 0`, the parameters of `C.bubbleNode f` in `TreeCurve.reglueMove_eq_mkD_bubbleNode`
are continuous within the thick domain: the extension `C.extendBubbleNode f σ 0 0` of `σ`, the
gluing parameters `TreeCurve.bubbleNodeGluing f s τ u`, and the coordinates of the marks, `![1, 1]`
for the new mark `none` and `C.reglueMarks y x` for the others. -/
theorem continuousWithinAt_reglueBubbleNodeParams {f : C.Flag} {s : Bool}
    (hv : (flagPoint C.data (f, s)).1 = v)
    {p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) × (Fin 2 → ℂ)}
    (hp : p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v)
    (h₁ : (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1 ≠ 0) :
    ContinuousWithinAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
        (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
      ((C.extendBubbleNode f p.1.1.1 0 0, C.bubbleNodeGluing f s p.1.1.2
        ((adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
          (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1)),
        fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y p.1.2)))
      {p | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v} p :=
  ((C.continuous_extendBubbleNode f continuous_fst.fst.fst continuous_const
    continuous_const).continuousWithinAt.prodMk
      (C.continuousWithinAt_bubbleNodeGluing hv hp h₁)).prodMk
    ((C.continuous_reglueMoveParams y).comp
      (continuous_fst.prodMk continuous_const)).snd.continuousWithinAt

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
        ((adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
          (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1)),
        fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y p.1.2)))
      (𝓝[{p | p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v}]
        (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))), w₀))
      (𝓝 ((0, 0), fun j ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j))) := by
  convert (C.continuousWithinAt_reglueBubbleNodeParams y hv (by simp)
    (C.eventually_adjugate_mulVec_one_ne_zero y hZ hdet hw₀ hd₀).self_of_nhds).tendsto using 2
  -- At the base point, the parameters of `C.bubbleNode f` are `((0, 0), m₀)`.
  have h0 := (adjugate_mul_affine_mulVec_zero_eq_zero_iff _ 0 w₀).2 (hZ (f, s) ▸ hd₀)
  simp only [Prod.fst_zero, Prod.snd_zero, extendBubbleNode_zero]
  rw [Pi.zero_apply, h0, zero_div,
    C.bubbleNodeGluing_zero_of_eq_zero s (Pi.zero_apply f), C.elim_reglueMarks_self Z y f]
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
      ((adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
        (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1)),
      fun o ↦ o.elim ![1, 1] (C.reglueMarks y p.1.2))
  have hΦ : ∀ p ∈ T, (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1 ≠ 0 →
      ContinuousWithinAt Φ T p := fun _ hp h₁ ↦
    C.continuousWithinAt_reglueBubbleNodeParams y hv hp h₁
  have h₁ := C.eventually_adjugate_mulVec_one_ne_zero y hZ (hdet (f, s)) hw₀ hd₀
  -- The statements of `Smooth/Plumbing/Branch.lean` on `C.bubbleNode f`.
  have hy' := eq_of_det_bubbleNodeVec_eq_zero (C := C) f Z y hy hZ
  have hZ' := bubbleNodeVec_inl (C := C) f Z fun l ↦ y (.inr l)
  have hc := (C.bubbleNode f).eventually_continuousAt_branchCrossRatios_of_pair (i₀ := none)
    (j₀ := none) _ (fun p q h hd ↦ Or.inl (hy' p q h hd)) hZ'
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
        (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1 ≠ 0 ∧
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

end Near

end TreeCurve

end SymplecticGeometry.StableCurve

end
