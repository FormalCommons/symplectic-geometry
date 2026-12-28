/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.SplitNode
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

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
sphere, and the gluing parameters `TreeCurve.bubbleNodeGluing`, which split `τ f` into `u`, at the
node of the new sphere on the side of `(f, s)`, and `τ f / u`, at its other node.

For `u ≠ 0` the extra point is at no node that stays, and the formula of
`TreeCurve.reglueMove_eq_mkD` becomes this one by
`TreeCurve.branchCrossRatios_markAt_eq_branchCrossRatios_bubbleNode`
(`Smooth/Plumbing/SplitNode.lean`). For `u = 0` the extra point is the moved flag point of
`(f, s)`, so on the thick domain the node `f` stays (`TreeCurve.eq_zero_of_mem_reglueThickDomain`),
and the formula is that of `TreeCurve.reglueMove_eq_mkD_of_branch`, since then both gluing
parameters of the new sphere are `0 = τ f`.

Near `(((0, 0), x₀), w₀)`, for `w₀ ≠ 0` proportional to the coordinates `y (inl (f, s))` of the
flag point of `(f, s)` and `y` as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, the
hypotheses on `a 1` and on the other branches hold, so the formula holds on the thick domain
(`TreeCurve.eventually_reglueMove_eq_mkD_bubbleNode`).

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.bubbleNodeGluing`: the gluing parameters of
  `C.bubbleNode f` that split the gluing parameter of `f` at `u`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueMove_eq_mkD_bubbleNode`: on the thick domain,
  near the moved flag point of a branch, the regluing with an extra point is given by the cross
  ratios of `C.bubbleNode f`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_eq_mkD_bubbleNode`: the same
  near `(((0, 0), x₀), w₀)` for `w₀` at the flag point of a branch.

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

section BubbleNodeGluing

variable {L : Type*} (C : TreeCurve L)

open Classical in
/-- **The gluing parameters of `C.bubbleNode f` that split the node `f` at `u`.** For a branch
`(f, s)` of the node `f`, gluing parameters `τ` of `C` and `u : ℂ`: the node of the new sphere on
the side of `(f, s)` (`some f` for `s = false`, `none` for `s = true`) gets `u`, its other node
gets `τ f / u`, and every other node `some g` keeps `τ g`. For `u ≠ 0` the two gluing parameters
of the new sphere multiply to `τ f` (`TreeCurve.bubbleNodeGluing_some_self_mul_none`). -/
def bubbleNodeGluing (f : C.Flag) (s : Bool) (τ : C.Flag → ℂ) (u : ℂ) : Option C.Flag → ℂ :=
  fun o ↦ if o = (bif s then none else some f) then u
    else if o = (bif s then some f else none) then τ f / u else o.elim (τ f) τ

open Classical in
/-- The definition of the gluing parameters of `C.bubbleNode f` that split the node `f`. -/
theorem bubbleNodeGluing_def (f : C.Flag) (s : Bool) (τ : C.Flag → ℂ) (u : ℂ) :
    C.bubbleNodeGluing f s τ u = fun o ↦ if o = (bif s then none else some f) then u
      else if o = (bif s then some f else none) then τ f / u else o.elim (τ f) τ :=
  (rfl)

variable {C} {f : C.Flag} (s : Bool) (τ : C.Flag → ℂ) (u : ℂ)

/-- The node `none` of the new sphere, at the branch `(f, true)`, gets `u` if `s = true` and
`τ f / u` if `s = false`. -/
@[simp]
theorem bubbleNodeGluing_none : C.bubbleNodeGluing f s τ u none = bif s then u else τ f / u := by
  cases s <;> simp [bubbleNodeGluing_def]

/-- The node `some f` of the new sphere, at the branch `(f, false)`, gets `τ f / u` if `s = true`
and `u` if `s = false`. -/
@[simp]
theorem bubbleNodeGluing_some_self :
    C.bubbleNodeGluing f s τ u (some f) = bif s then τ f / u else u := by
  cases s <;> simp [bubbleNodeGluing_def]

/-- A node `some g` with `g ≠ f` keeps the gluing parameter `τ g`. -/
@[simp]
theorem bubbleNodeGluing_some_of_ne {g : C.Flag} (hg : g ≠ f) :
    C.bubbleNodeGluing f s τ u (some g) = τ g := by
  cases s <;> simp [bubbleNodeGluing_def, hg]

/-- The node of the new sphere on the side of the branch `(f, s)` gets `u`. -/
theorem bubbleNodeGluing_side : C.bubbleNodeGluing f s τ u (bif s then none else some f) = u := by
  cases s <;> simp

variable {u} in
/-- For `u ≠ 0` the gluing parameters of the two nodes of the new sphere multiply to `τ f`. -/
theorem bubbleNodeGluing_some_self_mul_none (hu : u ≠ 0) :
    C.bubbleNodeGluing f s τ u (some f) * C.bubbleNodeGluing f s τ u none = τ f := by
  cases s <;> simp [mul_div_cancel₀, hu]

variable {τ} in
/-- If the node `f` stays, `τ f = 0`, then splitting it at `0` gives both nodes of the new sphere
the gluing parameter `τ f = 0`. -/
theorem bubbleNodeGluing_zero_of_eq_zero (hτ : τ f = 0) :
    C.bubbleNodeGluing f s τ 0 = fun o ↦ o.elim (τ f) τ := by
  funext o
  rcases o with _ | g
  · cases s <;> simp [hτ]
  · by_cases hg : g = f
    · subst hg
      cases s <;> simp [hτ]
    · simp [hg]

end BubbleNodeGluing

variable {K M : Type*} (C : TreeCurve (K ⊕ M)) [Fintype K] [Fintype M] [DecidableEq K]
  [DecidableEq M] {v : C.V}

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
  have hd := Matrix.det_of_mulVec_eq_neg_adjugate_mul_mulVec (Z (f, s)) (σ (f, s)) w
  by_cases h₀ : (adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w) 0 = 0
  · -- The point `w` is the moved flag point of `(f, s)`, whose node then stays.
    have hτ : τ f = 0 := C.eq_zero_of_mem_reglueThickDomain hw hv h₀ h₁
    rw [C.reglueMove_eq_mkD_of_branch hC (f, s) hv hτ (by rw [hd, h₀, neg_zero])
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
        rw [hd]
        exact neg_ne_zero.2 h₀
      · exact hn e he hes
    obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v).infinite_compl.nonempty
    rw [C.reglueMove_eq_mkD hC hz hns, reglueMoveCrossRatios_def,
      branchCrossRatios_markAt_eq_branchCrossRatios_bubbleNode (by rwa [serreGraph_src]) hz hdet σ
        (fun g hg ↦ bubbleNodeGluing_some_of_ne s τ _ hg)
        (bubbleNodeGluing_some_self_mul_none s τ (div_ne_zero h₀ h₁)) (div_ne_zero h₀ h₁) h₁
        (bubbleNodeGluing_side s τ _)]
    generalize adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w = a at h₁ ⊢
    ext i
    fin_cases i <;> simp [mul_div_cancel₀ _ h₁]

section Near

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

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
  -- At the base point, `a = adjugate (Z (f, s)) *ᵥ w₀` has `a 0 = 0` and `a ≠ 0`, so `a 1 ≠ 0`.
  let F : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) →
      ℂ := fun p ↦ (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1
  have hc : Continuous F := by
    simp only [F, adjugate_fin_two, mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    fun_prop
  have hb : F (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      w₀) ≠ 0 := by
    intro h1
    have h0 := Matrix.det_of_mulVec_eq_neg_adjugate_mul_mulVec (Z (f, s)) 0 w₀
    rw [← hZ (f, s), hd₀, eq_comm, neg_eq_zero] at h0
    simp only [F, Prod.fst_zero] at h1
    -- `Pi.zero_apply` alone does not match: the branch `(f, s)` has the type `C.Flag × Bool`, which
    -- is the type of the branches only once `serreGraph` is unfolded.
    rw [show (0 : (serreGraph C.data).E → ℂ) (f, s) = 0 from Pi.zero_apply _] at h1
    have ha : adjugate (Z (f, s) * !![1, 0; 0, 1]) *ᵥ w₀ = 0 := by
      ext i
      fin_cases i
      · exact h0
      · exact h1
    apply hw₀
    have := congrArg ((Z (f, s) * !![1, 0; 0, 1]) *ᵥ ·) ha
    simp only [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, mulVec_zero] at this
    refine (smul_eq_zero.1 this).resolve_left ?_
    simpa [det_mul, det_fin_two_of] using hdet
  -- `w₀` is independent of the coordinates of the other flag points of `v`.
  have hf : ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v → e ≠ (f, s) →
      (Matrix.of ![y (.inl e), w₀]).det ≠ 0 := by
    intro e he hne h
    have hcr := det_of_smul_eq_add (u := y (.inl e)) (v := y (.inl (f, s))) w₀
    rw [det_of_swap (u := w₀), hd₀, h, neg_zero, zero_smul, zero_smul, add_zero] at hcr
    refine hw₀ ((smul_eq_zero.1 hcr).resolve_left fun h' ↦ hne ?_)
    have := hy (.inl e) (.inl (f, s)) (((congrArg Sigma.fst (C.marking.specialPoint_inl e)).trans
      he).trans ((congrArg Sigma.fst (C.marking.specialPoint_inl (f, s))).trans hv).symm) h'
    exact Sum.inl_injective this
  have hn : ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
      fun j ↦ y (.inr (.inr j))), w₀), ∀ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v →
        e ≠ (f, s) → (Matrix.of ![Z e *ᵥ ![p.1.1.1 e, 1], p.2]).det ≠ 0 := by
    refine eventually_all.2 fun e ↦ ?_
    by_cases he : (flagPoint C.data e).1 = v ∧ e ≠ (f, s)
    · exact (C.eventually_det_mulVec_ne_zero y hZ (hf e he.1 he.2)).mono fun p hp _ _ ↦ hp
    · exact Eventually.of_forall fun p h hne ↦ absurd ⟨h, hne⟩ he
  filter_upwards [hc.continuousAt.eventually_ne hb, hn] with p h₁ hn hw
  exact C.reglueMove_eq_mkD_bubbleNode hC hv hdet hw h₁ hn

end Near

end TreeCurve

end SymplecticGeometry.StableCurve

end
