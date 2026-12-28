/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.GluedNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Mark
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Thick
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Regluing with an extra point off the node locus

Let `C` be a stable tree of spheres, `y` homogeneous coordinates of its actual special points as
in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, and `Z e` invertible matrices of Möbius
coordinates at the branches. This file shows that the regluing with an extra point
`TreeCurve.reglueMove` takes values off the node locus of the universal curve near
`(((0, 0), x₀), w₀)`, `x₀ j = y (inr (inr j))`, when the point `ofHomogeneous w₀` of the component
`v` is not a flag point of `v`.

The node locus is closed (`isClosed_nodeLocus`), so it is enough that `reglueMove` is continuous at
`(((0, 0), x₀), w₀)` and that its value there is off the node locus. That value is `remarkMove`
of the image under `fiberHomeomorph` of the point `⟨v, ofHomogeneous w₀⟩` of the glued curve
(`TreeCurve.eventually_reglueMove_zero_eq_remarkMove`), and `remarkMove` keeps the node locus
(`remarkMove_mem_nodeLocus_iff`); `fiberHomeomorph` sends exactly the nodes into it
(`TreeCurve.coe_fiberHomeomorph_mem_nodeLocus_iff`), and that point is not a node. This gives the
statement at any point of continuity off the flag points
(`TreeCurve.eventually_reglueMove_notMem_nodeLocus_of_continuousAt`). The continuity is known
when `ofHomogeneous w₀` is not a special point of `v`
(`TreeCurve.eventually_continuousAt_reglueMove`) and when it is the point of a mark of `v`
(`TreeCurve.eventually_continuousAt_reglueMove_of_mark`).

Near a flag point of `v` this argument fails: there the value at the base point is the node itself
(`TreeCurve.eventually_reglueMove_zero_eq_remarkMove_of_flagPoint`). For `w₀` at the flag point of
a branch `(f, s)` on `v`, the file shows instead that `reglueMove` is off the node locus at the
points `w` of the thick domain `TreeCurve.reglueThickDomain` that are at no node that stays
(`TreeCurve.eventually_reglueMove_notMem_nodeLocus_of_flagPoint`). On the thick domain,
`reglueMove` is given by the cross ratios of a plumbing of `C.bubbleNode f`
(`TreeCurve.eventually_reglueMove_eq_mkD_bubbleNode`), whose parameters tend to the base
parameters (`TreeCurve.tendsto_reglueBubbleNodeParams`). Off a node that stays, the gluing
parameter `u` of the node of the new sphere on the side of `(f, s)` is nonzero, since for `u = 0`
the node `f` stays on the thick domain (`TreeCurve.eq_zero_of_mem_reglueThickDomain`). Gluing a
node of the new sphere moves the new mark off the node locus
(`TreeCurve.eventually_branchCrossRatios_bubbleNode_notMem_nodeLocus`).

These local statements combine into one that is uniform in the point
(`TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus`): for `((σ, τ), x)` near
`((0, 0), x₀)`, the regluing with an extra point is off the node locus at every `w ≠ 0` of the
thick domain of every component that is at no node that stays. Every `w₀ ≠ 0` on `v` is at the
flag point of a branch on `v`, at a mark of `v`, or off the special points of `v`, so one of
the local statements holds near `(((0, 0), x₀), w₀)`
(`TreeCurve.eventually_reglueMove_notMem_nodeLocus_of_ne_zero`). The unit sphere of
`Fin 2 → ℂ` is compact and there are finitely many components, so a single neighbourhood of
`((0, 0), x₀)` serves for every unit vector `w`
(`IsCompact.eventually_forall_of_forall_eventually`). The regluing, the thick domain and the
nodes that stay do not change when `w` is rescaled by a nonzero number
(`TreeCurve.reglueMove_smul`, `TreeCurve.smul_mem_reglueThickDomain`,
`TreeCurve.isAtStayingNode_smul_iff`), which reduces every `w ≠ 0` to a unit vector.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_notMem_nodeLocus_of_continuousAt`:
  near a point of continuity `w₀ ≠ 0` off the flag points of `v`, the regluing with an extra point
  is off the node locus.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_notMem_nodeLocus`: near a point
  `w₀` off the special points of `v`, the regluing with an extra point is off the node locus.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_notMem_nodeLocus_of_mark`: the
  same near a point `w₀ ≠ 0` at a mark of `v`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_notMem_nodeLocus_of_flagPoint`:
  near a point `w₀ ≠ 0` at the flag point of a branch on `v`, the regluing with an extra point is
  off the node locus on the thick domain, at the points at no node that stays.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMove_notMem_nodeLocus_of_ne_zero`:
  near any point `w₀ ≠ 0` of `v`, the regluing with an extra point is off the node locus on the
  thick domain, at the points at no node that stays.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_forall_reglueMove_notMem_nodeLocus`: near
  `((0, 0), x₀)`, the regluing with an extra point is off the node locus at every nonzero point of
  the thick domain that is at no node that stays, on every component.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  (C : TreeCurve (K ⊕ M)) {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])
  {v : C.V} {w₀ : Fin 2 → ℂ}

include hy hZ in
/-- **The regluing with an extra point is off the node locus near a point of continuity off the
flag points.** Let `C` be stable, let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special points
of `C` (`hyC`), and let `w₀ ≠ 0` be homogeneous coordinates of a point of the component `v` that is
not a flag point of `v`. If `C.reglueMove hC y Z σ τ x v w` is continuous in `(((σ, τ), x), w)` at
`(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, then it lies off the node locus of the
universal curve for `(((σ, τ), x), w)` near that point. -/
theorem eventually_reglueMove_notMem_nodeLocus_of_continuousAt (hC : C.IsStable)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) (hw₀ : w₀ ≠ 0)
    (hf : (⟨v, ofHomogeneous w₀⟩ : Σ _ : C.V, OnePoint ℂ) ∉ flagPointSet C.data)
    (hc : ContinuousAt (fun p : ((((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
          (M → Fin 2 → ℂ)) × (Fin 2 → ℂ) ↦
        C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2)
      (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))), w₀)) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 ∉ nodeLocus (K ⊕ M) := by
  refine hc.preimage_mem_nhds ((isClosed_nodeLocus (L := K ⊕ M)).isOpen_compl.mem_nhds ?_)
  -- At the base point the regluing is `remarkMove` of the point of the glued curve at
  -- `ofHomogeneous w₀` on `v`, which is not a node.
  obtain ⟨hgi, hgn, hgk, h⟩ :=
    (C.eventually_reglueMove_zero_eq_remarkMove (Z := Z) y hy hZ hC hyC).self_of_nhds
  have hp := mem_remarkPositions_fiberSmoothPoints (C.three_le_card_of_isStable hC) hC hgi hgn hgk
  have hC' : (remarkTree hC hp rfl).IsStable :=
    (isStable_moveMarks_iff fun j ↦ by
      rw [fiberPoints_fiberSmoothPoints]
      exact C.out_reglueMovedPoints_fst (hgn j)).2 hC
  rw [mem_compl_iff, Prod.fst_zero, Prod.snd_zero, h v w₀ hw₀,
    remarkMove_mem_nodeLocus_iff hp hC rfl hC' (proj_fiberHomeomorph hC _),
    coe_fiberHomeomorph_mem_nodeLocus_iff, mk_mem_nodeSet_iff]
  exact hf

include hy hZ in
/-- **The regluing with an extra point is off the node locus near a point off the special
points.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are
coordinates of the actual special points of `C` (`hyC`), and let `ofHomogeneous w₀` not be a
special point of the component `v`, with `w₀` independent of the coordinates in `y` of the special
points of `v`. Then `C.reglueMove hC y Z σ τ x v w` lies off the node locus of the universal curve
for `(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`. -/
theorem eventually_reglueMove_notMem_nodeLocus (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hz₀ : ofHomogeneous w₀ ∉ C.marking.specialPoints v)
    (hw₀ : ∀ p, (C.marking.specialPoint p).1 = v → (Matrix.of ![y p, w₀]).det ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 ∉ nodeLocus (K ⊕ M) := by
  -- `w₀ ≠ 0`, since the stable tree `C` has special points on `v`.
  have hne : w₀ ≠ 0 := by
    rintro rfl
    obtain ⟨z, hz⟩ := Set.nonempty_of_encard_ne_zero
      (ne_of_gt (lt_trans two_pos ((isStable_iff_forall_two_lt_encard C).1 hC v)))
    obtain ⟨p, hp, -⟩ := (C.marking.mem_specialPoints_iff_exists_specialPoint).1 hz
    exact hw₀ p hp (by simp [Matrix.det_fin_two])
  refine C.eventually_reglueMove_notMem_nodeLocus_of_continuousAt y hy hZ hC hyC hne
    (fun h ↦ hz₀ ?_) (C.eventually_continuousAt_reglueMove y hy hZ hz₀ hw₀ hC hdet).self_of_nhds
  rw [Marking.specialPoints_def]
  exact Or.inl h

include hy hZ in
/-- **The regluing with an extra point is off the node locus near a mark.** Let `C` be stable,
let the matrices `Z e` be invertible, let `y` be homogeneous coordinates of the special points as
in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are coordinates of the actual special
points of `C` (`hyC`), let `l` be a mark of the component `v`, and let `w₀ ≠ 0` be homogeneous
coordinates of the point `ofHomogeneous (y (inr l))`. Then `C.reglueMove hC y Z σ τ x v w` lies
off the node locus of the universal curve for `(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where
`x₀ j = y (inr (inr j))`. -/
theorem eventually_reglueMove_notMem_nodeLocus_of_mark (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    {l : K ⊕ M} (hl : (C.marking.point l).1 = v) (hw₀ : w₀ ≠ 0)
    (hwl : ofHomogeneous w₀ = ofHomogeneous (y (.inr l))) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 ∉ nodeLocus (K ⊕ M) := by
  -- The point at `ofHomogeneous w₀` on `v` is the point of the mark `l`.
  have hpt : (⟨v, ofHomogeneous w₀⟩ : Σ _ : C.V, OnePoint ℂ) = C.marking.point l :=
    Sigma.ext hl.symm (heq_of_eq (by rw [hwl, hyC, Marking.specialPoint_inr]))
  refine C.eventually_reglueMove_notMem_nodeLocus_of_continuousAt y hy hZ hC hyC hw₀
    (hpt ▸ C.marking.point_notMem_flagPointSet l)
    (C.eventually_continuousAt_reglueMove_of_mark y hy hZ hl hw₀ hwl hC hdet).self_of_nhds

include hy hZ in
/-- **The regluing with an extra point is off the node locus near a flag point, on the thick
domain.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero`, let
`(f, s)` be a branch on `v`, and let `w₀ ≠ 0` be proportional to the coordinates `y (inl (f, s))`
of its flag point. Then, for `(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where
`x₀ j = y (inr (inr j))`, with `w` in the thick domain of `(σ, τ)` on `v` and not at a node that
stays, `C.reglueMove hC y Z σ τ x v w` lies off the node locus of the universal curve. -/
theorem eventually_reglueMove_notMem_nodeLocus_of_flagPoint (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) {f : C.Flag} {s : Bool} (hv : (flagPoint C.data (f, s)).1 = v)
    (hw₀ : w₀ ≠ 0) (hd₀ : (Matrix.of ![y (.inl (f, s)), w₀]).det = 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v →
      ¬ C.IsAtStayingNode Z p.1.1.1 p.1.1.2 v p.2 →
      C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 ∉ nodeLocus (K ⊕ M) := by
  -- Near the base point, on the thick domain, the regluing is given by the cross ratios of the
  -- plumbings of `C.bubbleNode f`, whose parameters tend to `((0, 0), m₀)`.
  have hdet' := C.det_extendBubbleNode_ne_zero f hdet
  have hm := (C.bubbleNode f).eventually_branchCrossRatios_mem_moduliSet _
    (eq_of_det_bubbleNodeVec_eq_zero (C := C) f Z y hy hZ)
    (bubbleNodeVec_inl (C := C) f Z fun l ↦ y (.inr l)) (IsStable.bubbleNode C f hC) hdet'
  have hn := C.eventually_branchCrossRatios_bubbleNode_notMem_nodeLocus hC hdet y hy hZ f
  filter_upwards [eventually_nhdsWithin_iff.1
      ((C.tendsto_reglueBubbleNodeParams y hZ hv (hdet (f, s)) hw₀ hd₀).eventually (hm.and hn)),
    C.eventually_reglueMove_eq_mkD_bubbleNode y hy hZ hC hv (hdet (f, s)) hw₀ hd₀,
    C.eventually_adjugate_mulVec_one_ne_zero y hZ (hdet (f, s)) hw₀ hd₀] with p hp he h₁ hpT hns
  obtain ⟨hm, hn⟩ := hp hpT
  rw [he hpT, Subtype.mkD_of_pos hm]
  refine hn ?_ hm
  -- Off a node that stays, the gluing parameter `u` of the node of the new sphere on the side
  -- of `(f, s)` is nonzero: for `u = 0` the node `f` stays on the thick domain.
  have hu : (Matrix.adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
      (Matrix.adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1 ≠ 0 := by
    refine div_ne_zero (fun h₀ ↦ hns ?_) h₁
    exact C.isAtStayingNode_of_adjugate_mulVec_eq_zero hv
      (C.eq_zero_of_mem_reglueThickDomain hpT hv h₀ h₁) h₀
  have hside := bubbleNodeGluing_side (C := C) (f := f) s p.1.1.2
    ((Matrix.adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 0 /
      (Matrix.adjugate (Z (f, s) * !![1, p.1.1.1 (f, s); 0, 1]) *ᵥ p.2) 1)
  cases s <;> simp only [Bool.cond_false, Bool.cond_true] at hside
  · exact Or.inr (by rw [hside]; exact hu)
  · exact Or.inl (by rw [hside]; exact hu)

include hy hZ in
/-- **The regluing with an extra point is off the node locus near any nonzero point, on the thick
domain.** Let `C` be stable, let the matrices `Z e` be invertible, let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are
coordinates of the actual special points of `C` (`hyC`), and let `w₀ ≠ 0`. Then, for
`(((σ, τ), x), w)` near `(((0, 0), x₀), w₀)`, where `x₀ j = y (inr (inr j))`, with `w` in the
thick domain of `(σ, τ)` on `v` and not at a node that stays, `C.reglueMove hC y Z σ τ x v w`
lies off the node locus of the universal curve. -/
theorem eventually_reglueMove_notMem_nodeLocus_of_ne_zero (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hw₀ : w₀ ≠ 0) :
    ∀ᶠ p in 𝓝 (((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
        w₀),
      p.2 ∈ C.reglueThickDomain Z p.1.1.1 p.1.1.2 v →
      ¬ C.IsAtStayingNode Z p.1.1.1 p.1.1.2 v p.2 →
      C.reglueMove hC y Z p.1.1.1 p.1.1.2 p.1.2 v p.2 ∉ nodeLocus (K ⊕ M) := by
  -- The point `w₀` is at the flag point of a branch on `v`, at a mark of `v`, or off the special
  -- points of `v`.
  by_cases hsp : ∃ q, (C.marking.specialPoint q).1 = v ∧ (Matrix.of ![y q, w₀]).det = 0
  · obtain ⟨q, hqv, hd⟩ := hsp
    rcases q with ⟨f, s⟩ | l
    · rw [Marking.specialPoint_inl] at hqv
      exact C.eventually_reglueMove_notMem_nodeLocus_of_flagPoint y hy hZ hC hdet hqv hw₀ hd
    · rw [Marking.specialPoint_inr] at hqv
      have hwl : ofHomogeneous w₀ = ofHomogeneous (y (.inr l)) := by
        rw [ofHomogeneous_eq_ofHomogeneous_iff hw₀ (ne_zero_of_det_eq_zero_imp_eq hC y hy _),
          Matrix.det_of_swap, hd, neg_zero]
      filter_upwards [C.eventually_reglueMove_notMem_nodeLocus_of_mark y hy hZ hC hdet hyC hqv
        hw₀ hwl] with p hp _ _ using hp
  · simp only [not_exists, not_and] at hsp
    have hz₀ : ofHomogeneous w₀ ∉ C.marking.specialPoints v := fun hz ↦ by
      obtain ⟨q, hqv, hqz⟩ := (C.marking.mem_specialPoints_iff_exists_specialPoint).1 hz
      exact hsp q hqv (det_eq_zero_of_ofHomogeneous_eq (by rw [hyC, hqz]))
    filter_upwards [C.eventually_reglueMove_notMem_nodeLocus y hy hZ hC hdet hyC hz₀ hsp]
      with p hp _ _ using hp

include hy hZ in
/-- **The regluing with an extra point is off the node locus on the thick domain, uniformly in the
point.** Let `C` be stable, let the matrices `Z e` be invertible, and let `y` be homogeneous
coordinates of the special points as in `TreeCurve.markVector_branchMatrix_zero_ne_zero` that are
coordinates of the actual special points of `C` (`hyC`). Then for `((σ, τ), x)` near
`((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every component `v` and every `w ≠ 0` in the
thick domain of `(σ, τ)` on `v` that is not at a node that stays,
`C.reglueMove hC y Z σ τ x v w` lies off the node locus of the universal curve. -/
theorem eventually_forall_reglueMove_notMem_nodeLocus (hC : C.IsStable)
    (hdet : ∀ e, (Z e).det ≠ 0) (hyC : ∀ p, ofHomogeneous (y p) = (C.marking.specialPoint p).2) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (w : Fin 2 → ℂ), w ≠ 0 → w ∈ C.reglueThickDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w ∉ nodeLocus (K ⊕ M) := by
  -- The unit sphere is compact, there are finitely many components, and the regluing, the thick
  -- domain and the nodes that stay depend on `w` only up to a nonzero scalar.
  have hS (v : C.V) : ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
        fun j ↦ y (.inr (.inr j))),
      ∀ w ∈ Metric.sphere (0 : Fin 2 → ℂ) 1, w ∈ C.reglueThickDomain Z p.1.1 p.1.2 v →
        ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v w →
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w ∉ nodeLocus (K ⊕ M) :=
    (isCompact_sphere (0 : Fin 2 → ℂ) 1).eventually_forall_of_forall_eventually
      fun w₀ hw₀ ↦ C.eventually_reglueMove_notMem_nodeLocus_of_ne_zero y hy hZ hC hdet hyC
        (ne_zero_of_mem_sphere one_ne_zero ⟨w₀, hw₀⟩)
  filter_upwards [eventually_all.2 hS] with p hp v w hw hwT hns
  have hc : (‖w‖⁻¹ : ℂ) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
  rw [← C.reglueMove_smul hC y Z p.1.1 p.1.2 p.2 v w hc]
  refine hp v _ ?_ (C.smul_mem_reglueThickDomain _ hwT)
    (mt (C.isAtStayingNode_smul_iff hc).1 hns)
  rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]

end TreeCurve

end SymplecticGeometry.StableCurve

end
