/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.BubbleNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.GluedNode
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The extra point at a node that stays, uniformly near `((0, 0), x₀)`

Let `C` be a tree of spheres with matrices `Z e` of Möbius coordinates at the branches `e` of its
nodes, node positions `σ` and gluing parameters `τ`. At a branch `e` on a component `v`, write
`a = C.branchCoord Z σ e w` for homogeneous coordinates `w` on `v`. The determinant of the
matrix with rows `Z e *ᵥ ![σ e, 1]` and `w` is `-a 0` (`TreeCurve.branchCoord_apply_zero`), so
where `a 0 = 0` and the node of `e` stays (`τ e.1 = 0`) the extra point `w` is at a node that
stays (`TreeCurve.isAtStayingNode_of_branchCoord_apply_zero_eq_zero`). In the coordinate
`u = a 0 / a 1` of the plumbing relation, this is the case `u = 0` at a node that stays.

For coordinates `y` of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`
and `y (inl e) = Z e *ᵥ ![0, 1]`, the moved flag points `Z e *ᵥ ![σ e, 1]` of distinct branches
on one component stay independent for `σ` near `0` (`TreeCurve.eventually_eq_of_det_eq_zero`,
applied to the coordinates `y` with those of the flag points moved). A nonzero `w` is then
proportional to the moved flag point of at most one branch on its component, for all such `σ`
at once and whatever `w` is (`TreeCurve.eventually_eq_of_det_mulVec_eq_zero`). So for
parameters `((σ, τ), x)` near `((0, 0), x₀)`, at every point at the moved flag point of a branch
`e` whose node stays, the regluing with an extra point is `Subtype.mkD` of the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the tree with a new sphere at the node `e.1`
(`TreeCurve.eventually_reglueMove_eq_mkD_of_branch`). The two branches `e` and `e.rev` of a node
have the same node `e.1`, so at two points related by the plumbing relation at a node that stays
these cross ratios are the same.

These cross ratios depend only on the parameters and the node. When the matrices `Z e` are
invertible, they lie in `moduliSet` near `((0, 0), x₀)` for every node at once
(`TreeCurve.eventually_reglueBubbleCrossRatios_mem_moduliSet`): the tree with a new sphere at the
node is stable, `TreeCurve.eventually_branchCrossRatios_mem_moduliSet` applies to it, and its
parameters depend continuously on `((σ, τ), x)` and are `((0, 0), m₀)` at the base point
(`TreeCurve.tendsto_reglueBubbleParams`).

Both nodes of the new sphere then have the gluing parameter `τ e.1 = 0`, so these cross ratios lie
in the node locus of the universal curve
(`TreeCurve.branchCrossRatios_bubbleNode_mem_nodeLocus`). Hence near `((0, 0), x₀)` the regluing
at every point at a node that stays lies in the node locus, with one neighbourhood for all such
points (`TreeCurve.eventually_forall_reglueMove_mem_nodeLocus`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_eq_of_det_mulVec_eq_zero`: for `σ` near
  `0`, a nonzero `w` is proportional to the moved flag point of at most one branch on its
  component.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_eq_mkD_of_branch`: near
  `((0, 0), x₀)`, at the moved flag point of a branch whose node stays, the regluing with an
  extra point takes the cross ratios of the tree with a new sphere at that node.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueBubbleCrossRatios_mem_moduliSet`:
  near `((0, 0), x₀)`, the cross ratios of the tree with a new sphere at a node lie in `moduliSet`,
  for every node.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_forall_reglueMove_mem_nodeLocus`: near
  `((0, 0), x₀)`, the regluing with an extra point at a node that stays lies in the node locus,
  for every component and every nonzero point at a node that stays.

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

/-- At a branch `e` on `v` whose node stays (`τ e.1 = 0`), if
`a = C.branchCoord Z σ e w` has `a 0 = 0`, then the extra point `w` is at a node
that stays. -/
theorem isAtStayingNode_of_branchCoord_apply_zero_eq_zero
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {v : C.V} {w : Fin 2 → ℂ} {e : (serreGraph C.data).E}
    (he : (flagPoint C.data e).1 = v) (hτ : τ e.1 = 0)
    (h₀ : C.branchCoord Z σ e w 0 = 0) : C.IsAtStayingNode Z σ τ v w :=
  (C.isAtStayingNode_def Z σ τ v w).2
    ⟨e, he, hτ, (C.branchCoord_apply_zero_eq_zero_iff Z σ e w).1 h₀⟩

section Near

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Near `σ = 0` a point is at the moved flag point of at most one branch of its component.**
Let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, with `y (inl e) = Z e *ᵥ ![0, 1]`. For node
positions `σ` near `0`, if a nonzero `w` is proportional both to `Z e *ᵥ ![σ e, 1]` and to
`Z e' *ᵥ ![σ e', 1]`, for branches `e` and `e'` on one component, then `e' = e`. The
neighbourhood of `0` does not depend on `w`, `e` or `e'`. -/
theorem eventually_eq_of_det_mulVec_eq_zero [Finite K] [Finite M] :
    ∀ᶠ σ in 𝓝 (0 : (serreGraph C.data).E → ℂ), ∀ e e' : (serreGraph C.data).E,
      (flagPoint C.data e).1 = (flagPoint C.data e').1 → ∀ w : Fin 2 → ℂ, w ≠ 0 →
      (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det = 0 →
      (Matrix.of ![Z e' *ᵥ ![σ e', 1], w]).det = 0 → e' = e := by
  -- The coordinates `y` with those of the flag points moved by `σ`.
  let Y : ((serreGraph C.data).E → ℂ) → C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ :=
    fun σ ↦ Sum.elim (fun e ↦ Z e *ᵥ ![σ e, 1]) fun l ↦ y (.inr l)
  have hY : Continuous Y := by
    refine continuous_pi fun p ↦ ?_
    rcases p with e | l
    · exact continuous_const.matrix_mulVec ((continuous_apply e).matrixVecCons continuous_const)
    · exact continuous_const
  have h0 : Y 0 = y := by
    funext p
    rcases p with e | l
    · simp only [Y, Sum.elim_inl]
      rw [Pi.zero_apply, hZ e]
    · simp only [Y, Sum.elim_inr]
  filter_upwards [C.eventually_eq_of_det_eq_zero hY.continuousAt (by rwa [h0])]
    with σ hσ e e' hv w hw hd hd'
  by_contra hne
  refine hw (eq_zero_of_det_ne_zero_of_det_eq_zero (fun h ↦ hne ?_) hd hd')
  exact (Sum.inl_injective (hσ (.inl e) (.inl e')
    ((C.marking.specialPoint_inl e).symm ▸ (C.marking.specialPoint_inl e').symm ▸ hv) h)).symm

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]

include hy hZ in
/-- **Near `((0, 0), x₀)`, the regluing with an extra point at the moved flag point of a branch
whose node stays.** Let `C` be stable and let `y` be homogeneous coordinates of the special
points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, with
`y (inl e) = Z e *ᵥ ![0, 1]`. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, at every branch `e` on a component `v` whose node stays
(`τ e.1 = 0`) and every nonzero `w` proportional to `Z e *ᵥ ![σ e, 1]`, the regluing with an
extra point is `Subtype.mkD` of the cross ratios `TreeCurve.reglueBubbleCrossRatios` of the
tree with a new sphere at the node `e.1`, with default `TreeCurve.reglueMoveDefault`. The
neighbourhood does not depend on `v`, `e` or `w`. -/
theorem eventually_reglueMove_eq_mkD_of_branch (hC : C.IsStable) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (e : (serreGraph C.data).E), (flagPoint C.data e).1 = v → p.1.2 e.1 = 0 →
      ∀ w : Fin 2 → ℂ, w ≠ 0 → (Matrix.of ![Z e *ᵥ ![p.1.1 e, 1], w]).det = 0 →
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w =
        Subtype.mkD (C.reglueBubbleCrossRatios e.1 y Z p.1.1 p.1.2 p.2)
          (C.reglueMoveDefault hC p.2 v w) := by
  have h : Tendsto (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) ↦
      p.1.1) (𝓝 (0, fun j ↦ y (.inr (.inr j)))) (𝓝 0) :=
    continuous_fst.fst.tendsto' _ _ rfl
  filter_upwards [h.eventually (C.eventually_eq_of_det_mulVec_eq_zero y hy hZ)]
    with p hp v e he hτ w hw hd
  refine C.reglueMove_eq_mkD_of_branch hC e he hτ hd fun e' he' _ hd' ↦ ?_
  rw [hp e e' (he.trans he'.symm) w hw hd hd']

omit [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M] in
variable (Z) in
/-- **The parameters of the tree with a new sphere at a node tend to its base parameters.** The
node positions `C.extendBubbleNode f σ 0 0`, the gluing parameters `τ f` at the new node `none`
and `τ` at the others, and the coordinates `![1, 1]` of the new mark and `C.reglueMarks y x` of
the others, from which `TreeCurve.reglueBubbleCrossRatios` computes the cross ratios of
`C.bubbleNode f`, tend to `((0, 0), m₀)` as `((σ, τ), x)` tends to `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))` and `m₀ o = C.bubbleNodeVec f Z (fun l ↦ y (inr l)) (inr o)` are the
base coordinates of the marks of `C.bubbleNode f`. -/
theorem tendsto_reglueBubbleParams (f : C.Flag) :
    Tendsto (fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) ↦
        ((C.extendBubbleNode f p.1.1 0 0, fun o : Option C.Flag ↦ o.elim (p.1.2 f) p.1.2),
          fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y p.2)))
      (𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))))
      (𝓝 ((0 : ((serreGraph (C.bubbleNode f).data).E → ℂ) × ((C.bubbleNode f).Flag → ℂ)),
        fun o ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr o))) := by
  have hc : Continuous fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) × (M → Fin 2 → ℂ) ↦
      ((C.extendBubbleNode f p.1.1 0 0, fun o : Option C.Flag ↦ o.elim (p.1.2 f) p.1.2),
        fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y p.2)) := by
    refine ((C.continuous_extendBubbleNode f continuous_fst.fst continuous_const
      continuous_const).prodMk (continuous_pi fun o ↦ ?_)).prodMk
      ((C.continuous_elim_reglueMarks y).comp (continuous_snd.prodMk continuous_const))
    rcases o with _ | g
    · exact (continuous_apply f).comp continuous_fst.snd
    · exact (continuous_apply g).comp continuous_fst.snd
  have ht := hc.tendsto ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
    fun j ↦ y (.inr (.inr j)))
  -- At the base point, the parameters of `C.bubbleNode f` are `((0, 0), m₀)`.
  have h0 : ((C.extendBubbleNode f (0 : (serreGraph C.data).E → ℂ) 0 0,
      fun o : Option C.Flag ↦ o.elim ((0 : C.Flag → ℂ) f) 0),
      fun o : Option (K ⊕ M) ↦ o.elim ![1, 1] (C.reglueMarks y fun j ↦ y (.inr (.inr j)))) =
      ((0, 0), fun o ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr o)) := by
    rw [extendBubbleNode_zero, C.elim_reglueMarks_self Z y f]
    exact Prod.ext (Prod.ext rfl (funext fun o ↦ by cases o <;> rfl)) rfl
  rwa [Prod.fst_zero, Prod.snd_zero, h0] at ht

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
  filter_upwards [(C.tendsto_reglueBubbleParams Z y f).eventually
    (C.eventually_branchCrossRatios_bubbleNode_mem_moduliSet hC hdet y hy hZ f)] with p hp
  rwa [reglueBubbleCrossRatios_def]

include hy hZ in
/-- **The regluing with an extra point at a node that stays lies in the node locus, uniformly in
the point.** Let `C` be stable, let the matrices `Z e` be invertible, and let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, with
`y (inl e) = Z e *ᵥ ![0, 1]`. Then for `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, for every component `v` and every `w ≠ 0` at a node that stays
(`TreeCurve.IsAtStayingNode`), `C.reglueMove hC y Z σ τ x v w` lies in the node locus of the
universal curve. -/
theorem eventually_forall_reglueMove_mem_nodeLocus (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w ∈ nodeLocus (K ⊕ M) := by
  filter_upwards [C.eventually_reglueMove_eq_mkD_of_branch y hy hZ hC,
    C.eventually_reglueBubbleCrossRatios_mem_moduliSet y hy hZ hC hdet] with p he hm v w hw hst
  obtain ⟨e, hev, hτ, hd⟩ := (C.isAtStayingNode_def Z p.1.1 p.1.2 v w).1 hst
  rw [he v e hev hτ w hw hd, Subtype.mkD_of_pos (hm e.1)]
  -- The regluing is given by the plumbing of `C.bubbleNode e.1` with gluing parameter
  -- `τ e.1 = 0` at both nodes of the new sphere.
  have h := hm e.1
  rw [reglueBubbleCrossRatios_def] at h
  have hn := branchCrossRatios_bubbleNode_mem_nodeLocus hC e.1 _ _ _ hτ hτ h
  simpa only [reglueBubbleCrossRatios_def] using hn

end Near

end TreeCurve

end SymplecticGeometry.StableCurve

end
