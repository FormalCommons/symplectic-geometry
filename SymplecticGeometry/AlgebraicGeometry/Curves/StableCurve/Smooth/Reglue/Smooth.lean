/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Moduli
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The regluing is smooth in the moved marks

The labels are `K ⊕ M`, and `TreeCurve.reglueBase C hC y Z σ τ x` is the regluing of
`Smooth/Reglue/Basic.lean`. For fixed branch matrices, the vectors of the marks on a component
are images of their homogeneous coordinates under fixed matrices, so the numerators and
denominators `TreeCurve.crossRatioNum`, `TreeCurve.crossRatioDen` of their cross ratios are
smooth in a smooth family of coordinates (`TreeCurve.contDiff_crossRatioNum`,
`TreeCurve.contDiff_crossRatioDen`); they are polynomials in it.

Near `((0, 0), x₀)`, with the hypotheses of `TreeCurve.eventually_coe_reglueBase`, the cross
ratios of the regluing are `TreeCurve.reglueCrossRatios`, quotients `projDiv` of these numerators
and denominators for the coordinates `TreeCurve.reglueMarks y x`. A cross ratio that is finite at
`x` has a nonzero denominator there, and so near `x`, and its affine reading is then the quotient
of the numerator by the denominator, which is smooth in `x`. The regluing is continuous
(`TreeCurve.eventually_continuousAt_reglueBase`), so by `Moduli.contMDiffAt_iff_affineChart` it is
smooth in the coordinates `x` of the moved marks, for fixed node positions `σ` and gluing
parameters `τ` (`TreeCurve.eventually_contMDiffAt_reglueBase`). The argument is that of
`contMDiffOn_remarkBase` (`Smooth/Remark/Smooth.lean`), with the cross ratios read in homogeneous
coordinates as in `TreeCurve.analyticAt_affineChart_plumbCrossRatios_plumbParams`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_contMDiffAt_reglueBase`: near
  `((0, 0), x₀)`, the regluing is smooth in the coordinates of the moved marks, for fixed `σ` and
  `τ`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set Filter Topology TauCeti NodalGluing
open scoped Matrix Manifold ContDiff

namespace SymplecticGeometry.StableCurve

open scoped Moduli

namespace TreeCurve

/-! ### Smoothness of the cross ratios in the coordinates of the marks -/

section ContDiff

variable {L : Type*} (C : TreeCurve L) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : WithTop ℕ∞} (M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ)
  {m : E → L → Fin 2 → ℂ}

/-- **The vectors of the marks are smooth in their coordinates.** For fixed branch matrices `M`,
the vector of a mark on a component is `C^n` in a family `m` of homogeneous coordinates of the
marks that is `C^n` at every mark. -/
theorem contDiff_markVector (hm : ∀ i, ContDiff ℝ n fun x ↦ m x i) (v : C.V) (i : L) :
    ContDiff ℝ n fun x ↦ C.markVector M (m x) v i := by
  simp only [markVector_def]
  refine contDiff_pi.2 fun a ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact (contDiff_const.mul (contDiff_pi.1 (hm _) 0)).add
    (contDiff_const.mul (contDiff_pi.1 (hm _) 1))

/-- For fixed branch matrices `M`, the determinant of the vectors of two marks on a component is
`C^n` in a family `m` of homogeneous coordinates of the marks that is `C^n` at every mark. -/
theorem contDiff_det_markVector (hm : ∀ i, ContDiff ℝ n fun x ↦ m x i) (v : C.V) (i j : L) :
    ContDiff ℝ n fun x ↦
      (Matrix.of ![C.markVector M (m x) v i, C.markVector M (m x) v j]).det := by
  simp only [Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hi := C.contDiff_markVector M hm v i
  have hj := C.contDiff_markVector M hm v j
  exact ((contDiff_pi.1 hi 0).mul (contDiff_pi.1 hj 1)).sub
    ((contDiff_pi.1 hi 1).mul (contDiff_pi.1 hj 0))

/-- For fixed branch matrices `M`, the numerator of the cross ratio of four marks on a component
is `C^n` in a family `m` of homogeneous coordinates of the marks that is `C^n` at every mark. -/
theorem contDiff_crossRatioNum (hm : ∀ i, ContDiff ℝ n fun x ↦ m x i) (w : C.V)
    (q : Fin 4 ↪ L) : ContDiff ℝ n fun x ↦ C.crossRatioNum M (m x) w q := by
  simp only [crossRatioNum_def]
  exact (C.contDiff_det_markVector M hm w _ _).mul (C.contDiff_det_markVector M hm w _ _)

/-- For fixed branch matrices `M`, the denominator of the cross ratio of four marks on a component
is `C^n` in a family `m` of homogeneous coordinates of the marks that is `C^n` at every mark. -/
theorem contDiff_crossRatioDen (hm : ∀ i, ContDiff ℝ n fun x ↦ m x i) (w : C.V)
    (q : Fin 4 ↪ L) : ContDiff ℝ n fun x ↦ C.crossRatioDen M (m x) w q := by
  simp only [crossRatioDen_def]
  exact (C.contDiff_det_markVector M hm w _ _).mul (C.contDiff_det_markVector M hm w _ _)

end ContDiff

/-! ### Smoothness of the regluing in the moved marks -/

section Reglue

variable {K M : Type*} [Fintype M] (C : TreeCurve (K ⊕ M))

/-- The coordinates of a mark for regluing are smooth in the coordinates of the marks `inr j`:
they are constant for a mark `inl k`, and an evaluation for a mark `inr j`. -/
theorem contDiff_reglueMarks_apply (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    {n : WithTop ℕ∞} (i : K ⊕ M) : ContDiff ℝ n fun x ↦ C.reglueMarks y x i := by
  rcases i with k | j
  · simp only [reglueMarks_inl]
    exact contDiff_const
  · simp only [reglueMarks_inr]
    exact contDiff_pi.1 contDiff_id j

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

/-- **A finite cross ratio of the marks for regluing is smooth in the moved marks.** For fixed
node positions `σ` and gluing parameters `τ`, if the cross ratio
`TreeCurve.reglueCrossRatios C y Z σ τ x q` is finite at `x₁`, then its affine reading is smooth
in `x` at `x₁`: near `x₁` it is the quotient of the numerator by the denominator of the cross
ratio, both polynomial in `x`, and the denominator does not vanish. -/
theorem contDiffAt_affineChart_reglueCrossRatios (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) {x₁ : M → Fin 2 → ℂ} (q : Fin 4 ↪ K ⊕ M)
    (hq : C.reglueCrossRatios y Z σ τ x₁ q ≠ OnePoint.infty) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun x ↦ OnePoint.affineChart (C.reglueCrossRatios y Z σ τ x q)) x₁ := by
  set B := C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ
  have hN : ContDiff ℝ n fun x ↦ C.crossRatioNum B (C.reglueMarks y x) (C.plumbComponent q) q :=
    C.contDiff_crossRatioNum B (C.contDiff_reglueMarks_apply y) _ q
  have hD : ContDiff ℝ n fun x ↦ C.crossRatioDen B (C.reglueMarks y x) (C.plumbComponent q) q :=
    C.contDiff_crossRatioDen B (C.contDiff_reglueMarks_apply y) _ q
  -- The denominator does not vanish at `x₁`, since the cross ratio is finite there.
  have hD0 : C.crossRatioDen B (C.reglueMarks y x₁) (C.plumbComponent q) q ≠ 0 := fun h ↦ hq <| by
    rw [reglueCrossRatios_def, branchCrossRatios_def]
    dsimp only
    simp only [B] at h
    rw [h, OnePoint.coe_projDiv_coe_zero]
  refine (hN.contDiffAt.mul (hD.contDiffAt.inv hD0)).congr_of_eventuallyEq ?_
  filter_upwards [hD.continuous.continuousAt.eventually_ne hD0] with x hx
  rw [reglueCrossRatios_def, branchCrossRatios_def]
  dsimp only
  simp only [B, Pi.inv_apply] at hx ⊢
  rw [OnePoint.coe_projDiv_coe _ hx, OnePoint.affineChart_coe, div_eq_mul_inv]

variable [Fintype K]

include hy hZ in
/-- **The regluing is smooth in the moved marks near `((0, 0), x₀)`.** Let `C` be stable, let
the matrices `Z e` be invertible, and let `y` be homogeneous coordinates of the special points as
in `TreeCurve.markVector_branchMatrix_zero_ne_zero`. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, the regluing `x' ↦ C.reglueBase hC y Z σ τ x'` is smooth at `x`, from
the coordinates of the marks `inr j` to the model of `Moduli (K ⊕ M)`. -/
theorem eventually_contMDiffAt_reglueBase (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ContMDiffAt 𝓘(ℝ, M → Fin 2 → ℂ)
        𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) ∞
        (C.reglueBase hC y Z p.1.1 p.1.2) p.2 := by
  filter_upwards [C.eventually_continuousAt_reglueBase y hy hZ hC hdet,
    (C.eventually_coe_reglueBase y hy hZ hC hdet).eventually_nhds] with p hc hcoe
  have hi : Continuous fun x : M → Fin 2 → ℂ ↦ (p.1, x) := by fun_prop
  -- Near `p.2`, the cross ratios of the regluing are those of the marks.
  have hcoe' : ∀ᶠ x in 𝓝 p.2,
      (C.reglueBase hC y Z p.1.1 p.1.2 x : (Fin 4 ↪ K ⊕ M) → OnePoint ℂ) =
        C.reglueCrossRatios y Z p.1.1 p.1.2 x :=
    (hi.tendsto p.2).eventually hcoe
  refine Moduli.contMDiffAt_iff_affineChart.2
    ⟨ContinuousAt.comp (g := fun p : (((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)) ×
      (M → Fin 2 → ℂ) ↦ C.reglueBase hC y Z p.1.1 p.1.2 p.2) hc hi.continuousAt,
      fun q hq ↦ ?_⟩
  rw [hcoe'.self_of_nhds] at hq
  refine (C.contDiffAt_affineChart_reglueCrossRatios y p.1.1 p.1.2 q
    hq).contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hcoe'] with x hx
  rw [hx]

end Reglue

end TreeCurve

end SymplecticGeometry.StableCurve

end
