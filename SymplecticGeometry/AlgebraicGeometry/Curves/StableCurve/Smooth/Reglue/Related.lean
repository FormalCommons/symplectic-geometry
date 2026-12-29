/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.BubbleNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.GluedNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.Data.Subtype
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate

/-!
# Points related by the plumbing have the same regluing with an extra point

Let `C` be a stable tree of spheres with matrices `Z e` of Möbius coordinates at the branches `e`
of its nodes, node positions `σ` and gluing parameters `τ`, and write
`Ẑ e = Z e * !![1, σ e; 0, 1]`. For a branch `e` from the component `v` to the component `v'`,
homogeneous coordinates `w` on `v` and `w'` on `v'` are related by the plumbing at the node of `e`
(`TreeCurve.RegluePlumbingRel`) when `a = adjugate (Ẑ e) *ᵥ w` and
`a' = adjugate (Ẑ e.rev) *ᵥ w'` have `a 1 ≠ 0` and `a' 1 ≠ 0`, and the coordinates
`u = a 0 / a 1` and `u' = a' 0 / a' 1` satisfy `‖u‖ < 1`, `‖u'‖ < 1` and `u * u' = τ e.1`, with
`u = u' = 0` when the node stays. This is `CurveChart.BranchCoordinates.PlumbingRel` of
`StableMap/GluingChart.lean`, read through the matrices `Ẑ e`. The relation is symmetric
(`TreeCurve.regluePlumbingRel_rev_iff`).

Related points have the same regluing with an extra point `TreeCurve.reglueMove`:

* at a glued node (`τ e.1 ≠ 0`), when neither point is at a node that stays, both values are
  `Subtype.mkD` of the same cross ratios `TreeCurve.reglueMoveCrossRatios`
  (`TreeCurve.reglueMoveCrossRatios_eq_of_branch`), so they agree where these lie in `moduliSet`
  (`TreeCurve.reglueMove_eq_of_regluePlumbingRel_of_ne_zero`);
* at a node that stays (`τ e.1 = 0`), both points are at the moved flag points of `e` and of
  `e.rev`, and for parameters near `((0, 0), x₀)` both values are `Subtype.mkD` of the cross
  ratios `TreeCurve.reglueBubbleCrossRatios` of the tree with a new sphere at the node `e.1`
  (`TreeCurve.eventually_reglueMove_eq_mkD_of_branch`). These cross ratios depend only on the
  parameters and the node, and lie in `moduliSet` near `((0, 0), x₀)`
  (`TreeCurve.eventually_reglueBubbleCrossRatios_mem_moduliSet`, from
  `TreeCurve.eventually_branchCrossRatios_mem_moduliSet` on the tree with the new sphere), so the
  two values agree (`TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel_of_eq_zero`).

`TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel` combines the two cases, with one
neighbourhood of `((0, 0), x₀)` for all pairs of related points.

`TreeCurve.reglueMove` is `Subtype.mkD` with a default, `TreeCurve.reglueMoveDefault`, that
depends on the point. So at a glued node the statements ask that the cross ratios
`TreeCurve.reglueMoveCrossRatios`, which depend on the point, lie in `moduliSet`. They also ask
that neither point be at a node that stays: the relation constrains `w` only near the flag point
of `e`, and the unit disc of the coordinate of `e` may contain the moved flag point of another
branch on `v`, whose node may stay.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.RegluePlumbingRel`: the plumbing relation at the
  node of a branch, in the coordinates of the regluing.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel`: near
  `((0, 0), x₀)`, related points have the same regluing with an extra point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Filter Topology Matrix TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **The plumbing relation at the node of a branch**, in the coordinates of the regluing. For a
branch `e`, with `a = adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w` and
`a' = adjugate (Z e.rev * !![1, σ e.rev; 0, 1]) *ᵥ w'`, the coordinates `w` on the component of
`e` and `w'` on the component of `e.rev` are related when `a 1 ≠ 0`, `a' 1 ≠ 0`, and
`u = a 0 / a 1` and `u' = a' 0 / a' 1` satisfy `‖u‖ < 1`, `‖u'‖ < 1` and `u * u' = τ e.1`, with
`u = 0` and `u' = 0` when `τ e.1 = 0`. -/
def RegluePlumbingRel (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (e : (serreGraph C.data).E)
    (w w' : Fin 2 → ℂ) : Prop :=
  (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 ≠ 0 ∧
    (adjugate (Z ((serreGraph C.data).rev e) *
      !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1 ≠ 0 ∧
    ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
      (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1‖ < 1 ∧
    ‖(adjugate (Z ((serreGraph C.data).rev e) *
        !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 0 /
      (adjugate (Z ((serreGraph C.data).rev e) *
        !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1‖ < 1 ∧
    (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
        (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 *
      ((adjugate (Z ((serreGraph C.data).rev e) *
          !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 0 /
        (adjugate (Z ((serreGraph C.data).rev e) *
          !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1) = τ e.1 ∧
    (τ e.1 = 0 →
      (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
          (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 = 0 ∧
        (adjugate (Z ((serreGraph C.data).rev e) *
            !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 0 /
          (adjugate (Z ((serreGraph C.data).rev e) *
            !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1 = 0)

/-- The definition of the plumbing relation at the node of a branch. -/
theorem regluePlumbingRel_iff {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {e : (serreGraph C.data).E}
    {w w' : Fin 2 → ℂ} :
    C.RegluePlumbingRel Z σ τ e w w' ↔
      (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 ≠ 0 ∧
      (adjugate (Z ((serreGraph C.data).rev e) *
        !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1 ≠ 0 ∧
      ‖(adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
        (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1‖ < 1 ∧
      ‖(adjugate (Z ((serreGraph C.data).rev e) *
          !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 0 /
        (adjugate (Z ((serreGraph C.data).rev e) *
          !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1‖ < 1 ∧
      (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
          (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 *
        ((adjugate (Z ((serreGraph C.data).rev e) *
            !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 0 /
          (adjugate (Z ((serreGraph C.data).rev e) *
            !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1) = τ e.1 ∧
      (τ e.1 = 0 →
        (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
            (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 = 0 ∧
          (adjugate (Z ((serreGraph C.data).rev e) *
              !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 0 /
            (adjugate (Z ((serreGraph C.data).rev e) *
              !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1 = 0) :=
  Iff.rfl

/-- **The plumbing relation is symmetric**: `w` and `w'` are related at the node of `e` exactly
when `w'` and `w` are related at the node of `e.rev`. -/
theorem regluePlumbingRel_rev_iff {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {e : (serreGraph C.data).E}
    {w w' : Fin 2 → ℂ} :
    C.RegluePlumbingRel Z σ τ ((serreGraph C.data).rev e) w' w ↔
      C.RegluePlumbingRel Z σ τ e w w' := by
  simp only [regluePlumbingRel_iff, SerreGraph.rev_rev, serreGraph_rev_fst]
  constructor
  · rintro ⟨h1', h1, hu', hu, h, h0⟩
    exact ⟨h1, h1', hu, hu', by rw [mul_comm, h],
      fun hτ ↦ ⟨(h0 hτ).2, (h0 hτ).1⟩⟩
  · rintro ⟨h1, h1', hu, hu', h, h0⟩
    exact ⟨h1', h1, hu', hu, by rw [mul_comm, h],
      fun hτ ↦ ⟨(h0 hτ).2, (h0 hτ).1⟩⟩

/-- At a branch `e` whose node stays, if `w` and `w'` are related at the node of `e`, then `w` is
nonzero and the determinant of `w` with the moved flag point `Z e *ᵥ ![σ e, 1]` of `e` vanishes. -/
theorem ne_zero_and_det_eq_zero_of_regluePlumbingRel
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {e : (serreGraph C.data).E}
    {w w' : Fin 2 → ℂ} (hr : C.RegluePlumbingRel Z σ τ e w w') (hτ : τ e.1 = 0) :
    w ≠ 0 ∧ (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det = 0 := by
  obtain ⟨h1, -, -, -, -, h0⟩ := hr
  refine ⟨fun hw ↦ h1 (by simp [hw]), (adjugate_mul_affine_mulVec_zero_eq_zero_iff _ _ _).1 ?_⟩
  exact (div_eq_zero_iff.1 (h0 hτ).1).resolve_right h1

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

/-- **Points related at a glued node have the same regluing with an extra point.** Let the branch
`e` join the component `v` to the component `v'`, with `τ e.1 ≠ 0` and `Z e`, `Z e.rev`
invertible, and let `w` on `v` and `w'` on `v'` be related by the plumbing at the node of `e`.
If neither point is at a node that stays, and the cross ratios for regluing with the extra point
at `w`, computed on the tree with the new mark at a point `z` of `v` that is not special, lie in
`moduliSet`, then the regluing with the extra point at `w` on `v` is the one at `w'` on `v'`. -/
theorem reglueMove_eq_of_regluePlumbingRel_of_ne_zero (hC : C.IsStable)
    {e : (serreGraph C.data).E} {v v' : C.V} (hv : (serreGraph C.data).src e = v)
    (hv' : (serreGraph C.data).tgt e = v') {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} (x : M → Fin 2 → ℂ) {w w' : Fin 2 → ℂ} (hτ : τ e.1 ≠ 0)
    (hZ : (Z e).det ≠ 0) (hZ' : (Z ((serreGraph C.data).rev e)).det ≠ 0)
    (hr : C.RegluePlumbingRel Z σ τ e w w') (hn : ¬ C.IsAtStayingNode Z σ τ v w)
    (hn' : ¬ C.IsAtStayingNode Z σ τ v' w')
    (hm : C.reglueMoveCrossRatios hz y Z σ τ x w ∈ moduliSet (Option (K ⊕ M))) :
    C.reglueMove hC y Z σ τ x v w = C.reglueMove hC y Z σ τ x v' w' := by
  obtain ⟨h1, h1', -, -, h, -⟩ := hr
  have hz' := (C.marking.finite_specialPoints v').infinite_compl.nonempty.some_mem
  have hc := C.reglueMoveCrossRatios_eq_of_branch hv hv' hz hz' y Z σ τ x hτ hZ hZ' h1 h1' h
  rw [C.reglueMove_eq_mkD hC hz hn, C.reglueMove_eq_mkD hC hz' hn', Subtype.mkD_of_pos hm,
    Subtype.mkD_of_pos (hc ▸ hm)]
  simp only [hc]

section Near

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

omit [DecidableEq K] [DecidableEq M] in
include hy hZ in
/-- **Near `((0, 0), x₀)`, the cross ratios for regluing with the extra point at a node lie in
`moduliSet`.** Let `C` be stable, let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, with `y (inl e) = Z e *ᵥ ![0, 1]`, and let the
matrices `Z e` be invertible. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, the cross ratios `TreeCurve.reglueBubbleCrossRatios` of the tree with a
new sphere at the node `f` lie in `moduliSet`, for every node `f`. -/
theorem eventually_reglueBubbleCrossRatios_mem_moduliSet (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ f : C.Flag,
        C.reglueBubbleCrossRatios f y Z p.1.1 p.1.2 p.2 ∈ moduliSet (Option (K ⊕ M)) := by
  refine eventually_all.2 fun f ↦ ?_
  -- The cross ratios of the plumbings of `C.bubbleNode f` lie in `moduliSet` near
  -- `((0, 0), m₀)`, and the parameters of `C.bubbleNode f` tend to `((0, 0), m₀)`.
  have hm := (C.bubbleNode f).eventually_branchCrossRatios_mem_moduliSet _
    (eq_of_det_bubbleNodeVec_eq_zero (C := C) f Z y hy hZ)
    (bubbleNodeVec_inl (C := C) f Z fun l ↦ y (.inr l)) (IsStable.bubbleNode C f hC)
    (C.det_extendBubbleNode_ne_zero f hdet)
  have hc : Continuous fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) ↦
      ((C.extendBubbleNode f p.1.1 0 0, fun o : Option C.Flag ↦ o.elim (p.1.2 f) p.1.2),
        fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y p.2)) := by
    refine ((C.continuous_extendBubbleNode f continuous_fst.fst continuous_const
      continuous_const).prodMk (continuous_pi fun o ↦ ?_)).prodMk (continuous_pi fun o ↦ ?_) <;>
      rcases o with _ | g
    · exact (continuous_apply f).comp continuous_fst.snd
    · exact (continuous_apply g).comp continuous_fst.snd
    · exact continuous_const
    · exact (continuous_apply g).comp ((C.continuous_reglueMarks y).comp continuous_snd)
  have ht := hc.tendsto ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
    fun j ↦ y (.inr (.inr j)))
  -- At the base point, the parameters of `C.bubbleNode f` are `((0, 0), m₀)`.
  have h0 : ((C.extendBubbleNode f (0 : (serreGraph C.data).E → ℂ) 0 0,
      fun o : Option C.Flag ↦ o.elim ((0 : C.Flag → ℂ) f) 0),
      fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y fun j ↦ y (.inr (.inr j)))) =
      ((0, 0), fun j ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j)) := by
    rw [extendBubbleNode_zero, reglueMarks_self]
    refine Prod.ext (Prod.ext rfl (funext fun o ↦ ?_)) (funext fun o ↦ ?_) <;> rcases o with _ | g
    · rfl
    · rfl
    · exact (bubbleNodeVec_inr_none f Z _).symm
    · exact (bubbleNodeVec_inr_some f Z (fun l ↦ y (.inr l)) g).symm
  rw [Prod.fst_zero, Prod.snd_zero, h0] at ht
  filter_upwards [ht.eventually hm] with p hp
  rwa [reglueBubbleCrossRatios_def]

include hy hZ in
/-- **Near `((0, 0), x₀)`, points related at a node that stays have the same regluing with an
extra point.** Let `C` be stable, let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, with `y (inl e) = Z e *ᵥ ![0, 1]`, and let the
matrices `Z e` be invertible. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, let the branch `e` join the component `v` to the component `v'`, with
`τ e.1 = 0`, and let `w` on `v` and `w'` on `v'` be related by the plumbing at the node of `e`.
Then the regluing with the extra point at `w` on `v` is the one at `w'` on `v'`. The
neighbourhood does not depend on `e`, `w` or `w'`. -/
theorem eventually_reglueMove_eq_of_regluePlumbingRel_of_eq_zero (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v v' : C.V) (e : (serreGraph C.data).E), (serreGraph C.data).src e = v →
      (serreGraph C.data).tgt e = v' → p.1.2 e.1 = 0 → ∀ w w' : Fin 2 → ℂ,
      C.RegluePlumbingRel Z p.1.1 p.1.2 e w w' →
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w = C.reglueMove hC y Z p.1.1 p.1.2 p.2 v' w' := by
  filter_upwards [C.eventually_reglueMove_eq_mkD_of_branch y hy hZ hC,
    C.eventually_reglueBubbleCrossRatios_mem_moduliSet y hy hZ hC hdet]
    with p hp hm v v' e hv hv' hτ w w' hr
  have hτ' : p.1.2 ((serreGraph C.data).rev e).1 = 0 := by rwa [serreGraph_rev_fst]
  obtain ⟨hw, hd⟩ := C.ne_zero_and_det_eq_zero_of_regluePlumbingRel hr hτ
  obtain ⟨hw', hd'⟩ :=
    C.ne_zero_and_det_eq_zero_of_regluePlumbingRel (C.regluePlumbingRel_rev_iff.2 hr) hτ'
  have he : (flagPoint C.data e).1 = v := (serreGraph_src e).symm.trans hv
  have he' : (flagPoint C.data ((serreGraph C.data).rev e)).1 = v' :=
    (serreGraph_src _).symm.trans ((SerreGraph.src_rev _ e).trans hv')
  rw [hp v e he hτ w hw hd, hp v' _ he' hτ' w' hw' hd', serreGraph_rev_fst,
    Subtype.mkD_of_pos (hm e.1), Subtype.mkD_of_pos (hm e.1)]

include hy hZ in
/-- **Near `((0, 0), x₀)`, related points have the same regluing with an extra point.** Let `C`
be stable, let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, with `y (inl e) = Z e *ᵥ ![0, 1]`, and let the
matrices `Z e` be invertible. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, let the branch `e` join the component `v` to the component `v'`, and
let `w` on `v` and `w'` on `v'` be related by the plumbing at the node of `e`. Suppose that,
if the node of `e` is glued, neither point is at a node that stays, and the cross ratios
`TreeCurve.reglueMoveCrossRatios` at `w`, computed on the tree with the new mark at a point `z` of
`v` that is not special, lie in `moduliSet`. Then the regluing with the extra point at `w` on
`v` is the one at `w'` on `v'`. The neighbourhood does not depend on `e`, `w` or `w'`. -/
theorem eventually_reglueMove_eq_of_regluePlumbingRel (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v v' : C.V) (e : (serreGraph C.data).E), (serreGraph C.data).src e = v →
      (serreGraph C.data).tgt e = v' → ∀ {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
      (w w' : Fin 2 → ℂ), C.RegluePlumbingRel Z p.1.1 p.1.2 e w w' →
      (p.1.2 e.1 ≠ 0 → ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w ∧
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v' w' ∧
        C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w ∈ moduliSet (Option (K ⊕ M))) →
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w = C.reglueMove hC y Z p.1.1 p.1.2 p.2 v' w' := by
  filter_upwards [C.eventually_reglueMove_eq_of_regluePlumbingRel_of_eq_zero y hy hZ hC hdet]
    with p hp v v' e hv hv' z hz w w' hr hg
  by_cases hτ : p.1.2 e.1 = 0
  · exact hp v v' e hv hv' hτ w w' hr
  · obtain ⟨hn, hn', hm⟩ := hg hτ
    exact C.reglueMove_eq_of_regluePlumbingRel_of_ne_zero hC hv hv' hz y p.2 hτ (hdet e)
      (hdet _) hr hn hn' hm

end Near

end TreeCurve

end SymplecticGeometry.StableCurve

end
