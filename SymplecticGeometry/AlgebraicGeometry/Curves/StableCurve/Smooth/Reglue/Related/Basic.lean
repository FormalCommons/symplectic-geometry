/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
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
(`TreeCurve.RegluePlumbingRel`) when `a = C.branchCoord Z σ e w` and
`a' = C.branchCoord Z σ e.rev w'` have `a 1 ≠ 0` and `a' 1 ≠ 0`, and the coordinates
`u = a 0 / a 1` and `u' = a' 0 / a' 1` satisfy `‖u‖ < 1`, `‖u'‖ < 1` and `u * u' = τ e.1`, with
`u = u' = 0` when the node stays. This is `CurveChart.BranchCoordinates.PlumbingRel` of
`StableMap/GluingChart.lean`, read through the matrices `Ẑ e`. The relation is symmetric
(`TreeCurve.regluePlumbingRel_rev_iff`). At a node that stays, with `Z e` and `Z e.rev`
invertible, two nonzero points are related exactly when they are proportional to the moved flag
points `Z e *ᵥ ![σ e, 1]` and `Z e.rev *ᵥ ![σ e.rev, 1]`
(`TreeCurve.regluePlumbingRel_iff_of_eq_zero`). At a glued node, for points of the plumbed
domains `TreeCurve.regluePlumbedDomain`, the relation is the equation
`a 0 * a' 0 = τ e.1 * a 1 * a' 1` (`TreeCurve.regluePlumbingRel_iff_mul_eq`). A point `w` in
the neck of a glued branch, with `‖τ e.1‖ < ‖u‖` and `‖u‖ ^ 2 < ‖τ e.1‖`, is related to the
point of `v'` with `u' = τ e.1 / u`
(`TreeCurve.regluePlumbingRel_mulVec_vecCons_div`). So a point of the plumbed domain
`TreeCurve.regluePlumbedDomain` outside the thick domain `TreeCurve.reglueThickDomain` is related
to a point of a neighbouring component at a glued node
(`TreeCurve.exists_regluePlumbingRel_of_notMem_reglueThickDomain`).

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
  (`TreeCurve.eventually_reglueBubbleCrossRatios_mem_moduliSet`, both in
  `Smooth/Reglue/StayingNode.lean`), so the two values agree
  (`TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel_of_eq_zero`).

`TreeCurve.reglueMove` is `Subtype.mkD` with a default, `TreeCurve.reglueMoveDefault`, that
depends on the point. So at a glued node the statement asks that the cross ratios
`TreeCurve.reglueMoveCrossRatios`, which depend on the point, lie in `moduliSet`. It also asks
that neither point be at a node that stays: the relation constrains `w` only near the flag point
of `e`, and the unit disc of the coordinate of `e` may contain the moved flag point of another
branch on `v`, whose node may stay. When the branch coordinates are separated, these hypotheses
hold near `((0, 0), x₀)`, and `TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel`
(`Smooth/Reglue/Separated.lean`) combines the two cases without them, with one neighbourhood of
`((0, 0), x₀)` for all pairs of related points.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.RegluePlumbingRel`: the plumbing relation at the
  node of a branch, in the coordinates of the regluing.

## Main results

* `TreeCurve.regluePlumbingRel_iff_mul_eq`: at a glued node, two points of the plumbed domains
  are related by the plumbing exactly when their coordinates satisfy
  `a 0 * a' 0 = τ e.1 * a 1 * a' 1`.
* `TreeCurve.exists_regluePlumbingRel_of_notMem_reglueThickDomain`: a point of the plumbed domain
  outside the thick domain is related to a point of a neighbouring component at a glued node.
* `TreeCurve.reglueMove_eq_of_regluePlumbingRel_of_ne_zero`: points related at a glued node have
  the same regluing with an extra point, where its cross ratios lie in `moduliSet`.
* `TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel_of_eq_zero`: near `((0, 0), x₀)`,
  points related at a node that stays have the same regluing with an extra point.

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
branch `e`, with `a = C.branchCoord Z σ e w` and
`a' = C.branchCoord Z σ e.rev w'`, the coordinates `w` on the component of
`e` and `w'` on the component of `e.rev` are related when `a 1 ≠ 0`, `a' 1 ≠ 0`, and the affine
coordinates `u = a 0 / a 1` and `u' = a' 0 / a' 1` (`TreeCurve.branchAffineCoord`) satisfy
`‖u‖ < 1`, `‖u'‖ < 1` and `u * u' = τ e.1`, with `u = 0` and `u' = 0` when `τ e.1 = 0`. -/
def RegluePlumbingRel (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
    (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ) (e : (serreGraph C.data).E)
    (w w' : Fin 2 → ℂ) : Prop :=
  C.branchCoord Z σ e w 1 ≠ 0 ∧ C.branchCoord Z σ ((serreGraph C.data).rev e) w' 1 ≠ 0 ∧
    ‖C.branchAffineCoord Z σ e w‖ < 1 ∧
    ‖C.branchAffineCoord Z σ ((serreGraph C.data).rev e) w'‖ < 1 ∧
    C.branchAffineCoord Z σ e w *
      C.branchAffineCoord Z σ ((serreGraph C.data).rev e) w' = τ e.1 ∧
    (τ e.1 = 0 →
      C.branchAffineCoord Z σ e w = 0 ∧
        C.branchAffineCoord Z σ ((serreGraph C.data).rev e) w' = 0)

/-- The definition of the plumbing relation at the node of a branch. -/
theorem regluePlumbingRel_iff {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {e : (serreGraph C.data).E}
    {w w' : Fin 2 → ℂ} :
    C.RegluePlumbingRel Z σ τ e w w' ↔
      C.branchCoord Z σ e w 1 ≠ 0 ∧
      C.branchCoord Z σ ((serreGraph C.data).rev e) w' 1 ≠ 0 ∧
      ‖C.branchAffineCoord Z σ e w‖ < 1 ∧
      ‖C.branchAffineCoord Z σ ((serreGraph C.data).rev e) w'‖ < 1 ∧
      C.branchAffineCoord Z σ e w *
        C.branchAffineCoord Z σ ((serreGraph C.data).rev e) w' = τ e.1 ∧
      (τ e.1 = 0 →
        C.branchAffineCoord Z σ e w = 0 ∧
          C.branchAffineCoord Z σ ((serreGraph C.data).rev e) w' = 0) :=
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

/-- **A point in the neck of a glued branch is related to a point of the other component.** Let
`a = C.branchCoord Z σ e w` with `‖τ e.1‖ * ‖a 1‖ < ‖a 0‖` (the plumbed domain at
`e`) and `‖a 0‖ ^ 2 < ‖τ e.1‖ * ‖a 1‖ ^ 2` (outside the thick domain at `e`), where
`‖τ e.1‖ < 1` and `Z e.rev` is invertible. Then, with `u = a 0 / a 1`, the point
`(Z e.rev * !![1, σ e.rev; 0, 1]) *ᵥ ![τ e.1 / u, 1]` of the other component is related to `w` by
the plumbing at the node of `e`. -/
theorem regluePlumbingRel_mulVec_vecCons_div
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {e : (serreGraph C.data).E} {w : Fin 2 → ℂ} (hτ : ‖τ e.1‖ < 1)
    (hZ : (Z ((serreGraph C.data).rev e)).det ≠ 0)
    (hP : ‖τ e.1‖ * ‖C.branchCoord Z σ e w 1‖ < ‖C.branchCoord Z σ e w 0‖)
    (hT : ‖C.branchCoord Z σ e w 0‖ ^ 2 < ‖τ e.1‖ * ‖C.branchCoord Z σ e w 1‖ ^ 2) :
    C.RegluePlumbingRel Z σ τ e w
      ((Z ((serreGraph C.data).rev e) * !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ
        ![τ e.1 / C.branchAffineCoord Z σ e w, 1]) := by
  -- In the coordinate of `e.rev`, the second point is `det (Z e.rev) • ![τ e.1 / u, 1]`.
  simp only [C.regluePlumbingRel_iff, branchAffineCoord_def]
  rw [C.branchCoord_def Z σ ((serreGraph C.data).rev e), adjugate_mulVec_mulVec,
    det_mul_fin_two_of_one_zero_one]
  generalize C.branchCoord Z σ e w = a at hP hT ⊢
  simp only [Pi.smul_apply, smul_eq_mul, cons_val_zero, cons_val_one, cons_val_fin_one,
    mul_one, mul_div_cancel_left₀ _ hZ]
  have h₁ : a 1 ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hT
    nlinarith [norm_nonneg (a 0)]
  have hτ₀ : τ e.1 ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_mul] at hT
    nlinarith [norm_nonneg (a 0)]
  have h₀ : a 0 ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hP
    nlinarith [norm_nonneg (τ e.1), norm_nonneg (a 1)]
  have hn₁ : 0 < ‖a 1‖ := norm_pos_iff.2 h₁
  have hu : a 0 / a 1 ≠ 0 := div_ne_zero h₀ h₁
  refine ⟨h₁, hZ, ?_, ?_, mul_div_cancel₀ _ hu, fun h ↦ (hτ₀ h).elim⟩
  · -- `‖a 0‖ < ‖a 1‖`, since `‖a 0‖ ^ 2 < ‖τ e.1‖ * ‖a 1‖ ^ 2 < ‖a 1‖ ^ 2`.
    rw [norm_div, div_lt_one hn₁]
    nlinarith [norm_nonneg (a 0), norm_nonneg (τ e.1)]
  · -- `‖τ e.1 / u‖ < 1`, since `‖τ e.1‖ < ‖u‖` on the plumbed domain.
    rw [norm_div, div_lt_one (norm_pos_iff.2 hu), norm_div, lt_div_iff₀ hn₁]
    exact hP

/-- **A point in a neck is related to a point of the next component.** Let `‖τ f‖ < 1` for every
node `f` and let the matrices `Z e` be invertible. If `w` is in the plumbed domain of `(σ, τ)` on
the component `v` but not in its thick domain, then there are a branch `e` from `v` whose node is
glued (`τ e.1 ≠ 0`) and a point `w'` of the component of `e.rev` that is related to `w` by the
plumbing at the node of `e`. -/
theorem exists_regluePlumbingRel_of_notMem_reglueThickDomain
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {v : C.V} {w : Fin 2 → ℂ} (hτ : ∀ f, ‖τ f‖ < 1)
    (hdet : ∀ e, (Z e).det ≠ 0) (hwP : w ∈ C.regluePlumbedDomain Z σ τ v)
    (hwT : w ∉ C.reglueThickDomain Z σ τ v) :
    ∃ (e : (serreGraph C.data).E) (w' : Fin 2 → ℂ), (serreGraph C.data).src e = v ∧
      τ e.1 ≠ 0 ∧ C.RegluePlumbingRel Z σ τ e w w' := by
  -- `w` fails the thick condition at a branch `e` on `v`, whose node is then glued.
  obtain ⟨e, he, hlt⟩ : ∃ e : (serreGraph C.data).E, (flagPoint C.data e).1 = v ∧
      ‖C.branchCoord Z σ e w 0‖ ^ 2 < ‖τ e.1‖ * ‖C.branchCoord Z σ e w 1‖ ^ 2 := by
    simpa [C.mem_reglueThickDomain_iff] using hwT
  have hτ₀ : τ e.1 ≠ 0 := fun h ↦ by
    rw [h, norm_zero, zero_mul] at hlt
    nlinarith [norm_nonneg (C.branchCoord Z σ e w 0)]
  exact ⟨e, _, (serreGraph_src e).trans he, hτ₀, C.regluePlumbingRel_mulVec_vecCons_div (hτ e.1)
    (hdet _) (C.mem_regluePlumbedDomain_iff.1 hwP e he hτ₀) hlt⟩

/-- At a branch `e` whose node stays, if `w` and `w'` are related at the node of `e`, then `w` is
nonzero and the determinant of `w` with the moved flag point `Z e *ᵥ ![σ e, 1]` of `e` vanishes. -/
theorem ne_zero_and_det_eq_zero_of_regluePlumbingRel
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {e : (serreGraph C.data).E}
    {w w' : Fin 2 → ℂ} (hr : C.RegluePlumbingRel Z σ τ e w w') (hτ : τ e.1 = 0) :
    w ≠ 0 ∧ (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det = 0 := by
  obtain ⟨h1, -, -, -, -, h0⟩ := hr
  refine ⟨fun hw ↦ h1 (by simp [hw]), (C.branchCoord_apply_zero_eq_zero_iff Z σ e w).1 ?_⟩
  exact (C.branchAffineCoord_eq_zero_iff Z σ e h1).1 (h0 hτ).1

/-- **The plumbing relation at a node that stays.** At a branch `e` whose node stays, with `Z e`
and `Z e.rev` invertible, `w` and `w'` are related at the node of `e` exactly when both are
nonzero, `w` is proportional to the moved flag point `Z e *ᵥ ![σ e, 1]` of `e`, and `w'` to the
moved flag point `Z e.rev *ᵥ ![σ e.rev, 1]` of `e.rev`. -/
theorem regluePlumbingRel_iff_of_eq_zero
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {e : (serreGraph C.data).E}
    {w w' : Fin 2 → ℂ} (hτ : τ e.1 = 0) (hZ : (Z e).det ≠ 0)
    (hZ' : (Z ((serreGraph C.data).rev e)).det ≠ 0) :
    C.RegluePlumbingRel Z σ τ e w w' ↔
      (w ≠ 0 ∧ (Matrix.of ![Z e *ᵥ ![σ e, 1], w]).det = 0) ∧
        (w' ≠ 0 ∧ (Matrix.of ![Z ((serreGraph C.data).rev e) *ᵥ
          ![σ ((serreGraph C.data).rev e), 1], w']).det = 0) := by
  have hτ' : τ ((serreGraph C.data).rev e).1 = 0 := by rwa [serreGraph_rev_fst]
  refine ⟨fun hr ↦ ⟨C.ne_zero_and_det_eq_zero_of_regluePlumbingRel hr hτ,
    C.ne_zero_and_det_eq_zero_of_regluePlumbingRel (C.regluePlumbingRel_rev_iff.2 hr) hτ'⟩, ?_⟩
  rintro ⟨⟨hw, hd⟩, hw', hd'⟩
  have h1 := C.branchCoord_apply_one_ne_zero_of_det_eq_zero Z σ e hZ hw hd
  have h1' := C.branchCoord_apply_one_ne_zero_of_det_eq_zero Z σ _ hZ' hw' hd'
  have hu := (C.branchAffineCoord_eq_zero_iff' Z σ e).2
    (.inl ((C.branchCoord_apply_zero_eq_zero_iff Z σ e w).2 hd))
  have hu' := (C.branchAffineCoord_eq_zero_iff' Z σ _).2
    (.inl ((C.branchCoord_apply_zero_eq_zero_iff Z σ _ w').2 hd'))
  refine C.regluePlumbingRel_iff.2 ⟨h1, h1', ?_, ?_, ?_, fun _ ↦ ⟨hu, hu'⟩⟩
  · rw [hu, norm_zero]
    exact one_pos
  · rw [hu', norm_zero]
    exact one_pos
  · rw [hu, zero_mul, hτ]

/-- **The plumbing relation across a glued node.** Let `e` be a branch over a node with
`τ e.1 ≠ 0`, and `w`, `w'` points of the plumbed domains of its source and of its target.
Then `w` and `w'` are related by the plumbing at `e` exactly when their coordinates `a` at `e`
and `a'` at its reverse satisfy `a 0 * a' 0 = τ e.1 * a 1 * a' 1`: the plumbed domains make
`a 0` and `a' 0` nonzero, and the affine coordinates `a 0 / a 1` and `a' 0 / a' 1`, of norms
greater than `‖τ e.1‖` and with product `τ e.1`, both have norm less than `1`. -/
theorem regluePlumbingRel_iff_mul_eq {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {e : (serreGraph C.data).E} (hτ : τ e.1 ≠ 0)
    {w w' : Fin 2 → ℂ} (hw : w ∈ C.regluePlumbedDomain Z σ τ ((serreGraph C.data).src e))
    (hw' : w' ∈ C.regluePlumbedDomain Z σ τ ((serreGraph C.data).tgt e)) :
    C.RegluePlumbingRel Z σ τ e w w' ↔
      C.branchCoord Z σ e w 0 * C.branchCoord Z σ ((serreGraph C.data).rev e) w' 0 =
        τ e.1 * C.branchCoord Z σ e w 1 * C.branchCoord Z σ ((serreGraph C.data).rev e) w' 1 := by
  have hev : (flagPoint C.data e).1 = (serreGraph C.data).src e := (serreGraph_src e).symm
  have hev' : (flagPoint C.data ((serreGraph C.data).rev e)).1 = (serreGraph C.data).tgt e :=
    (serreGraph_src _).symm.trans (SerreGraph.src_rev _ e)
  have hτ' : τ ((serreGraph C.data).rev e).1 ≠ 0 := by rwa [serreGraph_rev_fst]
  have ha0 := C.ne_zero_of_mem_regluePlumbedDomain hw hev hτ
  have ha0' := C.ne_zero_of_mem_regluePlumbedDomain hw' hev' hτ'
  have hu := fun h₁ ↦ C.lt_norm_branchAffineCoord_of_mem_regluePlumbedDomain hw hev hτ h₁
  have hu' := fun h₁ ↦ C.lt_norm_branchAffineCoord_of_mem_regluePlumbedDomain hw' hev' hτ' h₁
  rw [serreGraph_rev_fst] at hu'
  simp only [regluePlumbingRel_iff, branchAffineCoord_def] at hu hu' ⊢
  -- Write `a`, `a'` for the coordinates of `w`, `w'` at `e` and at its reverse.
  generalize C.branchCoord Z σ e w = a at *
  generalize C.branchCoord Z σ ((serreGraph C.data).rev e) w' = a' at *
  refine ⟨fun ⟨ha1, ha1', _, _, hmul, _⟩ ↦ ?_, fun hrel ↦ ?_⟩
  · field_simp at hmul
    linear_combination hmul
  have hprod : τ e.1 * a 1 * a' 1 ≠ 0 := hrel ▸ mul_ne_zero ha0 ha0'
  have ha1 : a 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod)
  have ha1' : a' 1 ≠ 0 := right_ne_zero_of_mul hprod
  have hmul : a 0 / a 1 * (a' 0 / a' 1) = τ e.1 := by
    field_simp
    linear_combination hrel
  have hn : ‖a 0 / a 1‖ * ‖a' 0 / a' 1‖ = ‖τ e.1‖ := by rw [← norm_mul, hmul]
  have ht0 : 0 < ‖τ e.1‖ := norm_pos_iff.2 hτ
  have h₀ := hu ha1
  have h₀' := hu' ha1'
  refine ⟨ha1, ha1', ?_, ?_, hmul, fun h0 ↦ (hτ h0).elim⟩ <;> nlinarith

/-- If `w` and `w'` are related by the plumbing at the node of a branch, then `w'` is nonzero. -/
theorem right_ne_zero_of_regluePlumbingRel
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    {σ : (serreGraph C.data).E → ℂ} {τ : C.Flag → ℂ} {e : (serreGraph C.data).E}
    {w w' : Fin 2 → ℂ} (hr : C.RegluePlumbingRel Z σ τ e w w') : w' ≠ 0 := by
  rintro rfl
  exact (C.regluePlumbingRel_iff.1 hr).2.1 (by simp)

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
  have hz' := (C.marking.nonempty_compl_specialPoints v').some_mem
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

end Near

end TreeCurve

end SymplecticGeometry.StableCurve

end
