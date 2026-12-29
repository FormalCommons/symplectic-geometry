/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Moduli

/-!
# The regluing is smooth in the moved marks

The labels are `K ⊕ M`, and `TreeCurve.reglueBase C hC y Z σ τ x` is the regluing of
`Smooth/Reglue/Basic.lean`. For fixed branch matrices, the numerators and denominators
`TreeCurve.crossRatioNum`, `TreeCurve.crossRatioDen` of the cross ratios of the marks are smooth
in a smooth family of coordinates of the marks (`TreeCurve.contDiff_crossRatioNum`,
`TreeCurve.contDiff_crossRatioDen`, in `Smooth/Plumbing/CrossRatio.lean`).

Near `((0, 0), x₀)`, with the hypotheses of `TreeCurve.eventually_coe_reglueBase`, the cross
ratios of the regluing are `TreeCurve.reglueCrossRatios`, quotients `projDiv` of these numerators
and denominators for the coordinates `TreeCurve.reglueMarks y x`. A cross ratio that is finite at
`x` has a nonzero denominator there, and so near `x`, and its affine reading is then the quotient
of the numerator by the denominator, which is smooth in `x`
(`TreeCurve.contDiffAt_affineChart_branchCrossRatios`, in `Smooth/Plumbing/Branch.lean`). The
regluing is continuous (`TreeCurve.eventually_continuousAt_reglueBase`), so by
`Moduli.contMDiffAt_iff_affineChart` it is smooth in the coordinates `x` of the moved marks, for
fixed node positions `σ` and gluing parameters `τ` (`TreeCurve.eventually_contMDiffAt_reglueBase`).
The argument is that of `contMDiffOn_remarkBase` (`Smooth/Remark/Smooth.lean`), with the cross
ratios read in homogeneous coordinates as in
`TreeCurve.analyticAt_affineChart_plumbCrossRatios_plumbParams`.

The same reading applies to the cross ratios `TreeCurve.reglueMoveCrossRatios` of the regluing
with an extra point, as functions of the coordinates `x` of the moved marks and `w` of the extra
point: a finite one has a smooth affine reading in `(x, w)`
(`TreeCurve.contDiffAt_affineChart_reglueMoveCrossRatios`), and each is continuous in `(x, w)`
wherever its numerator and denominator do not both vanish
(`TreeCurve.continuousAt_reglueMoveCrossRatios`), so in particular wherever it is finite
(`TreeCurve.continuousAt_reglueMoveCrossRatios_of_ne_infty`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_contMDiffAt_reglueBase`: near
  `((0, 0), x₀)`, the regluing is smooth in the coordinates of the moved marks, for fixed `σ` and
  `τ`.
* `SymplecticGeometry.StableCurve.TreeCurve.contDiffAt_affineChart_reglueMoveCrossRatios`: a
  finite cross ratio for regluing with an extra point is smooth in the moved marks and the point,
  for fixed `σ` and `τ`.
* `SymplecticGeometry.StableCurve.TreeCurve.continuousAt_reglueMoveCrossRatios`: a cross ratio
  for regluing with an extra point is continuous in the moved marks and the point wherever its
  numerator and denominator do not both vanish, for fixed `σ` and `τ`.
* `SymplecticGeometry.StableCurve.TreeCurve.continuousAt_reglueMoveCrossRatios_of_ne_infty`: a
  finite cross ratio for regluing with an extra point is continuous in the moved marks and the
  point, for fixed `σ` and `τ`.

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

/-! ### Smoothness of the regluing in the moved marks -/

section Reglue

variable {K M : Type*} [Fintype M] (C : TreeCurve (K ⊕ M))

/-- The coordinates of a mark for regluing are smooth in the coordinates of the marks `inr j`:
they are constant for a mark `inl k`, and an evaluation for a mark `inr j`. -/
theorem contDiff_reglueMarks_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ) {n : WithTop ℕ∞} (i : K ⊕ M) :
    ContDiff 𝕜 n fun x ↦ C.reglueMarks y x i := by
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
ratio, and the denominator does not vanish; this is
`TreeCurve.contDiffAt_affineChart_branchCrossRatios` for the coordinates `C.reglueMarks y x`. -/
theorem contDiffAt_affineChart_reglueCrossRatios (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) {x₁ : M → Fin 2 → ℂ} (q : Fin 4 ↪ K ⊕ M)
    (hq : C.reglueCrossRatios y Z σ τ x₁ q ≠ OnePoint.infty) {n : WithTop ℕ∞} :
    ContDiffAt ℝ n (fun x ↦ OnePoint.affineChart (C.reglueCrossRatios y Z σ τ x q)) x₁ := by
  simp only [reglueCrossRatios_def] at hq ⊢
  exact C.contDiffAt_affineChart_branchCrossRatios Z σ τ (C.contDiff_reglueMarks_apply y) q hq

/-- The coordinates `fun o ↦ o.elim w (C.reglueMarks y x)` of a mark of the tree with an extra
mark are smooth in `(x, w)`: the mark `none` has the coordinates `w`, and a mark `some l` the
coordinates `C.reglueMarks y x l`. -/
theorem contDiff_elim_reglueMarks_apply {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] {n : WithTop ℕ∞} (o : Option (K ⊕ M)) :
    ContDiff 𝕜 n fun p : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ o.elim p.2 (C.reglueMarks y p.1) := by
  rcases o with _ | l
  · exact contDiff_snd
  · exact (C.contDiff_reglueMarks_apply y l).comp contDiff_fst

variable {v : C.V} {z : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)

/-- **A finite cross ratio for regluing with an extra point is smooth in the moved marks and the
point.** For fixed node positions `σ` and gluing parameters `τ`, if the cross ratio
`C.reglueMoveCrossRatios hz y Z σ τ x₁ w₁ q` is finite, then its affine reading is smooth in
`(x, w)` at `(x₁, w₁)`, over any field `𝕜` over which `ℂ` is a normed algebra, such as `ℝ` or
`ℂ`: near `(x₁, w₁)` it is the quotient of the numerator by the denominator of the cross ratio,
and the denominator does not vanish; this is
`TreeCurve.contDiffAt_affineChart_branchCrossRatios` on the tree `C.markAt v z hz`. -/
theorem contDiffAt_affineChart_reglueMoveCrossRatios {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedAlgebra 𝕜 ℂ] (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) {x₁ : M → Fin 2 → ℂ} {w₁ : Fin 2 → ℂ} (q : Fin 4 ↪ Option (K ⊕ M))
    (hq : C.reglueMoveCrossRatios hz y Z σ τ x₁ w₁ q ≠ OnePoint.infty) {n : WithTop ℕ∞} :
    ContDiffAt 𝕜 n
      (fun p : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
        OnePoint.affineChart (C.reglueMoveCrossRatios hz y Z σ τ p.1 p.2 q)) (x₁, w₁) := by
  simp only [reglueMoveCrossRatios_def] at hq ⊢
  exact (C.markAt v z hz).contDiffAt_affineChart_branchCrossRatios Z σ τ
    (C.contDiff_elim_reglueMarks_apply y) q hq

omit [Fintype M] in
/-- **A cross ratio for regluing with an extra point is continuous in the moved marks and the
point where its numerator and denominator do not both vanish.** For fixed node positions `σ` and
gluing parameters `τ`, if at `(x₁, w₁)` the numerator or the denominator of the cross ratio of `q`
on the tree `C.markAt v z hz` is nonzero, then `(x, w) ↦ C.reglueMoveCrossRatios hz y Z σ τ x w q`
is continuous at `(x₁, w₁)`. -/
theorem continuousAt_reglueMoveCrossRatios (σ : (serreGraph C.data).E → ℂ) (τ : C.Flag → ℂ)
    {x₁ : M → Fin 2 → ℂ} {w₁ : Fin 2 → ℂ} {q : Fin 4 ↪ Option (K ⊕ M)}
    (h : (C.markAt v z hz).crossRatioNum (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
        (fun o ↦ o.elim w₁ (C.reglueMarks y x₁)) ((C.markAt v z hz).crossRatioComponent q) q ≠ 0 ∨
      (C.markAt v z hz).crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
        (fun o ↦ o.elim w₁ (C.reglueMarks y x₁)) ((C.markAt v z hz).crossRatioComponent q) q ≠
          0) :
    ContinuousAt (fun p : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
      C.reglueMoveCrossRatios hz y Z σ τ p.1 p.2 q) (x₁, w₁) := by
  simp only [reglueMoveCrossRatios_def, branchCrossRatios_def, branchMatrix_withMarking]
  exact (C.markAt v z hz).continuousAt_projDiv_crossRatioNum_of_ne_zero
    (M := fun _ ↦ C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) continuous_const
    (C.continuous_elim_reglueMarks y) h

omit [Fintype M] in
/-- **A finite cross ratio for regluing with an extra point is continuous in the moved marks and
the point.** For fixed node positions `σ` and gluing parameters `τ`, if the cross ratio
`C.reglueMoveCrossRatios hz y Z σ τ x₁ w₁ q` is finite, then
`(x, w) ↦ C.reglueMoveCrossRatios hz y Z σ τ x w q` is continuous at `(x₁, w₁)`: the denominator
of the cross ratio does not vanish there, so this is
`TreeCurve.continuousAt_reglueMoveCrossRatios`. -/
theorem continuousAt_reglueMoveCrossRatios_of_ne_infty (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) {x₁ : M → Fin 2 → ℂ} {w₁ : Fin 2 → ℂ} {q : Fin 4 ↪ Option (K ⊕ M)}
    (hq : C.reglueMoveCrossRatios hz y Z σ τ x₁ w₁ q ≠ OnePoint.infty) :
    ContinuousAt (fun p : (M → Fin 2 → ℂ) × (Fin 2 → ℂ) ↦
      C.reglueMoveCrossRatios hz y Z σ τ p.1 p.2 q) (x₁, w₁) := by
  refine C.continuousAt_reglueMoveCrossRatios y hz σ τ (Or.inr ?_)
  simp only [reglueMoveCrossRatios_def, branchCrossRatios_def, branchMatrix_withMarking] at hq
  exact OnePoint.ne_zero_of_coe_projDiv_coe_ne_infty hq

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
