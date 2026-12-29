/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.BubbleNode
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.SplitNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.BubbleNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Thick
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The cross ratios of the regluing with an extra point lie in `moduliSet`

Let `C` be a stable tree of spheres, `y` homogeneous coordinates of its actual special points as
in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, and `Z e` invertible matrices of Möbius
coordinates at the branches. This file shows that the cross ratios
`TreeCurve.reglueMoveCrossRatios` of the regluing with an extra point lie in
`moduliSet (Option (K ⊕ M))` for `((σ, τ), x)` near `((0, 0), x₀)`, `x₀ j = y (inr (inr j))`, at
every nonzero point `w` of the thick domain of every component that is at no node that stays,
with one neighbourhood for all of them
(`TreeCurve.eventually_forall_reglueMoveCrossRatios_mem_moduliSet`).

The argument is that of `TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus`
(`Smooth/Reglue/NodeLocus.lean`), with membership in `moduliSet` in place of avoiding the node
locus. Near a point `w₀` off the special points of `v` or at a mark of `v`, the statement is
`TreeCurve.eventually_reglueMoveCrossRatios_mem_moduliSet` and
`TreeCurve.eventually_reglueMoveCrossRatios_mem_moduliSet_of_mark`. Near the flag point of a branch
`(f, s)` on `v`, at a point `w` with `a = adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w`,
`a 0 ≠ 0` and `a 1 ≠ 0`, the cross ratios are those of `C.bubbleNode f` with the gluing parameters
`TreeCurve.bubbleNodeGluing` split at `f` by `u = a 0 / a 1`
(`TreeCurve.reglueMoveCrossRatios_eq_branchCrossRatios_bubbleNode`, from
`TreeCurve.branchCrossRatios_markAt_eq_branchCrossRatios_bubbleNode`). On the thick domain, off a
node that stays, `a 0 ≠ 0` (`TreeCurve.eq_zero_of_mem_reglueThickDomain`), and the parameters of
`C.bubbleNode f` tend to the base parameters (`TreeCurve.tendsto_reglueBubbleNodeParams`), near
which its cross ratios lie in `moduliSet` (`TreeCurve.eventually_branchCrossRatios_mem_moduliSet`).
The unit sphere of `Fin 2 → ℂ` is compact, there are finitely many components, and the cross
ratios, the thick domain and the nodes that stay do not change when `w` is rescaled
(`TreeCurve.reglueMoveCrossRatios_smul`), nor do the cross ratios depend on the point on which the
tree with the new mark is built (`TreeCurve.reglueMoveCrossRatios_congr`).

## Main results

* `TreeCurve.reglueMoveCrossRatios_eq_branchCrossRatios_bubbleNode`:
  near the flag point of a branch `(f, s)`, the cross ratios of the regluing with an extra point are
  those of a plumbing of `C.bubbleNode f`.
* `TreeCurve.eventually_reglueMoveCrossRatios_mem_moduliSet_of_flagPoint`:
  near a point at the flag point of a branch on `v`, the cross ratios lie in `moduliSet` on the
  thick domain, at the points at no node that stays.
* `TreeCurve.eventually_reglueMoveCrossRatios_mem_moduliSet_of_ne_zero`:
  the same near any nonzero point of `v`.
* `TreeCurve.eventually_forall_reglueMoveCrossRatios_mem_moduliSet`:
  near `((0, 0), x₀)`, the cross ratios lie in `moduliSet` at every nonzero point of the thick
  domain at no node that stays, on every component.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Set Filter Topology TauCeti NodalGluing OnePoint Matrix
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  (C : TreeCurve (K ⊕ M)) {v : C.V}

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

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])
  {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v) {w₀ : Fin 2 → ℂ}

omit [DecidableEq K] [DecidableEq M] in
include hy hZ in
/-- **Near a flag point, the cross ratios of the regluing with an extra point lie in `moduliSet`
on the thick domain.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`, let `(f, s)` be a branch on `v`, and let
`w₀ ≠ 0` be proportional to the coordinates `y (inl (f, s))` of its flag point. Then, for
`(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, with `w` in the thick
domain of `(σ, τ)` on `v` and not at a node that stays, the cross ratios
`TreeCurve.reglueMoveCrossRatios`, computed on the tree with the new mark at a point `z` of `v`
that is not special, lie in `moduliSet (Option (K ⊕ M))`. -/
theorem eventually_reglueMoveCrossRatios_mem_moduliSet_of_flagPoint (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) {f : C.Flag} {s : Bool} (hv : (flagPoint C.data (f, s)).1 = v)
    (hw₀ : w₀ ≠ 0) (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v →
      ¬ C.IsAtStayingNode Z p.1.1.1 p.1.1.2 v p.2 →
      C.reglueMoveCrossRatios hz y Z p.1.1.1 p.1.1.2 p.1.2 p.2 ∈ moduliSet (Option (K ⊕ M)) := by
  -- Near the base point, on the thick domain, the parameters of the plumbings of `C.bubbleNode f`
  -- tend to `((0, 0), m₀)`, near which its cross ratios lie in `moduliSet`.
  have hm := (C.bubbleNode f).eventually_branchCrossRatios_mem_moduliSet _
    (eq_of_det_bubbleNodeVec_eq_zero (C := C) f Z y hy hZ)
    (bubbleNodeVec_inl (C := C) f Z fun l ↦ y (.inr l)) (IsStable.bubbleNode C f hC)
    (C.det_extendBubbleNode_ne_zero f hdet)
  filter_upwards [eventually_nhdsWithin_iff.1
      ((C.tendsto_reglueBubbleNodeParams y hZ hv (hdet (f, s)) hw₀ hd₀).eventually hm),
    C.eventually_adjugate_mulVec_one_ne_zero y hZ (hdet (f, s)) hw₀ hd₀] with p hp h₁ hpT hns
  -- Off a node that stays, `a 0 ≠ 0`: for `a 0 = 0` the node `f` stays on the thick domain.
  have h₀ : (adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 ≠ 0 := fun h₀ ↦
    hns (C.isAtStayingNode_of_adjugate_mulVec_eq_zero hv
      (C.eq_zero_of_mem_reglueThickDomain hpT hv h₀ h₁) h₀)
  rw [C.reglueMoveCrossRatios_eq_branchCrossRatios_bubbleNode hv hz y (hdet (f, s)) _ _ _ h₀ h₁]
  exact hp hpT

omit [DecidableEq K] [DecidableEq M] in
include hy hZ in
/-- **Near any nonzero point, the cross ratios of the regluing with an extra point lie in
`moduliSet` on the thick domain.** Let `C` be stable, let the matrices `Z e` be invertible, let
`y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special points
of `C` (`hyC`), and let `w₀ ≠ 0`. Then, for `(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where
`x₀ j = y (inr (inr j))`, with `w` in the thick domain of `(σ, τ)` on `v` and not at a node that
stays, the cross ratios `TreeCurve.reglueMoveCrossRatios`, computed on the tree with the new mark
at a point `z` of `v` that is not special, lie in `moduliSet (Option (K ⊕ M))`. -/
theorem eventually_reglueMoveCrossRatios_mem_moduliSet_of_ne_zero (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hw₀ : w₀ ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v →
      ¬ C.IsAtStayingNode Z p.1.1.1 p.1.1.2 v p.2 →
      C.reglueMoveCrossRatios hz y Z p.1.1.1 p.1.1.2 p.1.2 p.2 ∈ moduliSet (Option (K ⊕ M)) := by
  -- The point `w₀` is at the flag point of a branch on `v`, at a mark of `v`, or off the special
  -- points of `v`.
  by_cases hsp : ∃ q, (C.marking.specialPoint q).1 = v ∧ (Matrix.of ![y q, w₀]).det = 0
  · obtain ⟨q, hqv, hd⟩ := hsp
    rcases q with ⟨f, s⟩ | l
    · rw [Marking.specialPoint_inl] at hqv
      exact C.eventually_reglueMoveCrossRatios_mem_moduliSet_of_flagPoint y hy hZ hz hC hdet hqv
        hw₀ hd
    · rw [Marking.specialPoint_inr] at hqv
      have hwl : ofHomogeneous w₀ = ofHomogeneous (y (.inr l)) := by
        rw [ofHomogeneous_eq_ofHomogeneous_iff hw₀ (ne_zero_of_det_eq_zero_imp_eq hC y hy _),
          Matrix.det_of_swap, hd, neg_zero]
      filter_upwards [C.eventually_reglueMoveCrossRatios_mem_moduliSet_of_mark y hy hZ hz hqv hw₀
        hwl hC hdet] with p hp _ _ using hp
  · simp only [not_exists, not_and] at hsp
    have hz₀ : ofHomogeneous w₀ ∉ C.marking.specialPoints v := fun hz ↦ by
      obtain ⟨q, hqv, hqz⟩ := (C.marking.mem_specialPoints_iff_exists_specialPoint).1 hz
      exact hsp q hqv (det_eq_zero_of_ofHomogeneous_eq (by rw [hyC, hqz]))
    filter_upwards [C.eventually_reglueMoveCrossRatios_mem_moduliSet y hy hZ hz₀ hsp hC hdet]
      with p hp _ _
    rwa [C.reglueMoveCrossRatios_congr hz hz₀]

omit [DecidableEq K] [DecidableEq M] in
include hy hZ in
/-- **The cross ratios of the regluing with an extra point lie in `moduliSet` on the thick domain,
uniformly in the point.** Let `C` be stable, let the matrices `Z e` be invertible, and let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special points
of `C` (`hyC`). Then for `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for
every component `v`, every `w ≠ 0` in the thick domain of `(σ, τ)` on `v` that is not at a node
that stays, and every point `z` of `v` that is not special, the cross ratios
`C.reglueMoveCrossRatios hz y Z σ τ x w` lie in `moduliSet (Option (K ⊕ M))`. -/
theorem eventually_forall_reglueMoveCrossRatios_mem_moduliSet (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.reglueThickDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        ∀ (z : OnePoint ℂ) (hz : z ∉ C.marking.specialPoints v),
          C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w ∈ moduliSet (Option (K ⊕ M)) := by
  -- A point of each component that is not special, on which the tree with the new mark is built.
  choose z hz using fun v : C.V ↦ (C.marking.finite_specialPoints v).infinite_compl.nonempty
  -- The unit sphere is compact, there are finitely many components, and the cross ratios, the
  -- thick domain and the nodes that stay depend on `w` only up to a nonzero scalar.
  have hS (v : C.V) : ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
        fun j ↦ y (.inr (.inr j))),
      ∀ w ∈ Metric.sphere (0 : Fin 2 → ℂ) 1, w ∈ C.reglueThickDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        C.reglueMoveCrossRatios (hz v) y Z p.1.1 p.1.2 p.2 w ∈ moduliSet (Option (K ⊕ M)) :=
    (isCompact_sphere (0 : Fin 2 → ℂ) 1).eventually_forall_of_forall_eventually
      fun w₀ hw₀ ↦ C.eventually_reglueMoveCrossRatios_mem_moduliSet_of_ne_zero y hy hZ (hz v) hC
        hdet hyC (ne_zero_of_mem_sphere one_ne_zero ⟨w₀, hw₀⟩)
  filter_upwards [eventually_all.2 hS] with p hp v w hw hwT hns z' hz'
  have hc : (‖w‖⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
  rw [C.reglueMoveCrossRatios_congr hz' (hz v),
    ← C.reglueMoveCrossRatios_smul (hz v) y Z p.1.1 p.1.2 p.2 w hc]
  exact hp v _ (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw))
    (C.smul_mem_reglueThickDomain _ hwT) (mt (C.isAtStayingNode_smul_iff hc).1 hns)

end TreeCurve

end SymplecticGeometry.StableCurve

end
