/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.FloerTrajectory
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLineHamiltonian
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.MeasureTheory.Integral.Prod.Basic

/-!
# The curvature along a flow line on the simplex

On the cylinder of a Floer trajectory that follows a flow line `ℓ` on the simplex, a family `σ`
of Floer data gives the perturbation `K = G dt` with `G = Floer.JHSimplex.flowLineHamiltonian σ ℓ`,
that is `G (s, t) y = -σ.H (ℓ.curve s) t y`. This file computes the curvature `R = ∂_s G` of `K`
(Tau Ceti's `TauCeti.SmoothTwoForm.hamiltonianCurvature` with zero `ds` component), shows that
it vanishes near both ends of the cylinder, and bounds its integral over `ℝ × [0, 1]` along any
map: the term that Tau Ceti's energy identity on a cylinder,
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`,
subtracts.

Write `∂_j H (x, t, y)` for the derivative of `x ↦ σ.H x t y` within the simplex in the
direction of the `j`-th coordinate, as in `Floer.JHSimplex.variation`. Since a flow line may run
in a face of the simplex, the chain rule is taken through `fderivWithin` on the simplex, along a
curve that stays in it.

## Main results

* `Floer.JHSimplex.hamiltonianCurvature_flowLineHamiltonian`: the curvature at `(s, t)` and `y`
  is `-∑ j, ∂_j H (ℓ s, t, y) * ℓ_j'(s)`.
* `Floer.JHSimplex.exists_hamiltonianCurvature_flowLineHamiltonian_eq_zero`: the curvature
  vanishes for `|s|` large, by Tau Ceti's
  `TauCeti.SmoothTwoForm.hamiltonianCurvature_eq_zero_of_cylindrical`.
* `Floer.JHSimplex.integrableOn_hamiltonianCurvature_flowLineHamiltonian`: along a `C¹` map, the
  curvature is integrable over `ℝ × [0, 1]`.
* `Floer.JHSimplex.abs_setIntegral_hamiltonianCurvature_flowLineHamiltonian_le`: if
  `|∂_j H| ≤ C j` everywhere, then for every map `u` of the cylinder the integral of the
  curvature along `u` over `ℝ × [0, 1]` is at most `∑ j, C j * ∫ |ℓ_j'|` in absolute value.
* `Floer.JHSimplex.abs_setIntegral_hamiltonianCurvature_flowLineHamiltonian_le_iSup`: on a
  compact manifold the same bound holds with `C j` the `j`-th supremum of
  `Floer.JHSimplex.variation`.
* `Floer.JHSimplex.abs_sum_setIntegral_hamiltonianCurvature_le_variation`: on a compact
  manifold, for a chain of flow lines that starts at the vertex `n` and ends at the vertex `0`,
  and any maps of the cylinders, the integrated curvatures add up to at most `σ.variation` in
  absolute value.
  Along such a chain `∫ |ℓ_j'|` adds up to `1` in each coordinate
  (`Floer.SimplexFlowLine.sum_integral_abs_deriv_apply_eq_one`), so the bound is taken over the
  whole chain at once rather than cylinder by cylinder.
* `Floer.Trajectory.abs_sum_setIntegral_hamiltonianCurvature_le_variation`: the case of the
  cylinders of a Floer trajectory, whose flow lines form such a chain.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories over families of Floer
  data indexed by simplices.
-/

public section

open Filter Function MeasureTheory Set TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

namespace Floer

namespace JHSimplex

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}

/-- **Chain rule along a flow line.** The `s`-derivative of `σ.H (ℓ.curve s) t y` is
`∑ j, ∂_j H (ℓ s, t, y) * ℓ_j'(s)`, where `∂_j H` is the derivative within the simplex in the
direction of the `j`-th coordinate, read as in `Floer.JHSimplex.variation`. -/
theorem hasDerivAt_H_curve (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) (t : ℝ) (y : M)
    (s : ℝ) :
    HasDerivAt (fun s ↦ σ.H (ℓ.curve s) t y)
      (∑ j, fderivWithin ℝ (extend Subtype.val (fun z ↦ σ.H z t y) 0) (orderPolytope (Fin n))
        (ℓ s) (Pi.single j 1) * deriv (fun s ↦ ℓ s j) s) s := by
  have hs := ℓ.apply_mem_orderPolytope s
  have hd := ((σ.contDiffOn_extend_H t y).differentiableOn (by simp) _ hs).hasFDerivWithinAt
  have h := (hd.comp_hasDerivWithinAt s (ℓ.hasDerivAt s).hasDerivWithinAt
    (fun s _ ↦ ℓ.apply_mem_orderPolytope s)).hasDerivAt univ_mem
  convert h using 1
  · funext s
    rw [comp_apply, ← SimplexFlowLine.coe_curve_apply, Subtype.val_injective.extend_apply]
  · have hv : simplexFlowField n (ℓ s) = ∑ j, deriv (fun s ↦ ℓ s j) s • Pi.single j 1 := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply, ℓ.deriv_apply]
    simp [hv, mul_comm]

/-- The `s`-derivative `fderiv ℝ (G · y) z (1, 0)` of the Hamiltonian along a flow line is
`-∑ j, ∂_j H (ℓ s, t, y) * ℓ_j'(s)` at `z = (s, t)`. -/
theorem fderiv_flowLineHamiltonian_apply_one_zero (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n)
    (z : ℝ × ℝ) (y : M) :
    fderiv ℝ (fun w ↦ σ.flowLineHamiltonian ℓ w y) z (1, 0) =
      -∑ j, fderivWithin ℝ (extend Subtype.val (fun x ↦ σ.H x z.2 y) 0)
        (orderPolytope (Fin n)) (ℓ z.1) (Pi.single j 1) * deriv (fun s ↦ ℓ s j) z.1 := by
  have hd : DifferentiableAt ℝ (fun w ↦ σ.flowLineHamiltonian ℓ w y) z :=
    ((σ.contMDiff_flowLineHamiltonian ℓ).comp (contMDiff_id.prodMk contMDiff_const)
      |>.contDiff.differentiable (by simp)) z
  rw [fderiv_apply_mk_one_zero hd]
  simp only [flowLineHamiltonian_apply]
  exact ((σ.hasDerivAt_H_curve ℓ z.2 y z.1).neg).deriv

/-- The curvature of the perturbation `K = G dt` along a flow line, at `z = (s, t)` and `y`, is
`-∑ j, ∂_j H (ℓ s, t, y) * ℓ_j'(s)`. -/
theorem hamiltonianCurvature_flowLineHamiltonian (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n)
    (z : ℝ × ℝ) (y : M) :
    ω.hamiltonianCurvature (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) z y =
      -∑ j, fderivWithin ℝ (extend Subtype.val (fun x ↦ σ.H x z.2 y) 0)
        (orderPolytope (Fin n)) (ℓ z.1) (Pi.single j 1) * deriv (fun s ↦ ℓ s j) z.1 := by
  rw [SmoothTwoForm.hamiltonianCurvature_zero_left, stdComplexLineReal_eq,
    fderiv_flowLineHamiltonian_apply_one_zero]

/-- The curvature of the perturbation `K = G dt` along a flow line vanishes for `|s|` large. -/
theorem exists_hamiltonianCurvature_flowLineHamiltonian_eq_zero (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) :
    ∃ c₀ : ℝ, ∀ z : ℝ × ℝ, c₀ ≤ |z.1| → ∀ y : M,
      ω.hamiltonianCurvature (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) z y = 0 := by
  obtain ⟨c, h₀, h₁⟩ := σ.exists_flowLineHamiltonian_eq_neg_vertexH ℓ
  refine ⟨c + 1, fun ⟨s, t⟩ hs y ↦
    ω.hamiltonianCurvature_eq_zero_of_cylindrical (Eventually.of_forall fun _ _ ↦ rfl) ?_ t y⟩
  rcases le_abs'.1 hs with hs | hs
  · filter_upwards [Iio_mem_nhds (show s < -c by linarith)] with s' hs' t'
    rw [h₀ (s', t') hs'.le, h₀ (s, t') (by dsimp only; linarith)]
  · filter_upwards [Ioi_mem_nhds (show c < s by linarith)] with s' hs' t'
    rw [h₁ (s', t') hs'.le, h₁ (s, t') (by dsimp only; linarith)]

/-- For a `C¹` map `u` of the cylinder, the curvature of the perturbation `K = G dt` along a flow
line, evaluated along `u`, is integrable over `ℝ × [0, 1]`: it is continuous and vanishes for
`|s|` large. -/
theorem integrableOn_hamiltonianCurvature_flowLineHamiltonian (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) {u : ℝ × ℝ → M} (hu : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 u) :
    IntegrableOn (fun z ↦ ω.hamiltonianCurvature (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) z (u z))
      (univ ×ˢ Icc 0 1) := by
  obtain ⟨c, hc⟩ := σ.exists_hamiltonianCurvature_flowLineHamiltonian_eq_zero ℓ
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact integrable_prod_restrict_of_continuous
    (ω.continuous_hamiltonianCurvature_zero_left_comp
      ((σ.contMDiff_flowLineHamiltonian ℓ).of_le (by simp)) hu)
    (isCompact_Icc (a := -c) (b := c)) isCompact_Icc
    fun s t _ hs ↦ hc (s, t) (not_lt.1 fun h ↦ hs (abs_le.1 h.le)) _

/-- If `|∂_j H (x, t, y)| ≤ C j` for all `j`, `x`, `t` and `y`, then for every map `u` of the
cylinder the integral over `ℝ × [0, 1]` of the curvature of `K = G dt` along `u` is at most
`∑ j, C j * ∫ |ℓ_j'|` in absolute value. No integrability of the curvature is assumed: the
integral of a function that is not integrable is `0`. -/
theorem abs_setIntegral_hamiltonianCurvature_flowLineHamiltonian_le (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) (u : ℝ × ℝ → M) {C : Fin n → ℝ}
    (hC : ∀ j (x : orderPolytope (Fin n)) t y,
      |fderivWithin ℝ (extend Subtype.val (fun z ↦ σ.H z t y) 0) (orderPolytope (Fin n)) x
        (Pi.single j 1)| ≤ C j) :
    |∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) z
      (u z)| ≤ ∑ j, C j * ∫ s, |deriv (fun s ↦ ℓ s j) s| := by
  have hμ : volume.restrict (univ ×ˢ Icc (0 : ℝ) 1) =
      (volume : Measure ℝ).prod (volume.restrict (Icc (0 : ℝ) 1)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hg : Integrable (fun z : ℝ × ℝ ↦ ∑ j, C j * |deriv (fun s ↦ ℓ s j) z.1|)
      (volume.restrict (univ ×ˢ Icc (0 : ℝ) 1)) := by
    rw [hμ]
    exact integrable_finsetSum _ fun j _ ↦
      ((ℓ.integrable_deriv_apply j).abs.const_mul (C j)).comp_fst _
  calc _ ≤ ∫ z in univ ×ˢ Icc (0 : ℝ) 1, ∑ j, C j * |deriv (fun s ↦ ℓ s j) z.1| := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun z ↦ ?_)
        rw [hamiltonianCurvature_flowLineHamiltonian, norm_neg, Real.norm_eq_abs]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        simpa only [SimplexFlowLine.coe_curve_apply] using hC j (ℓ.curve z.1) z.2 (u z)
    _ = ∑ j, C j * ∫ s, |deriv (fun s ↦ ℓ s j) s| := by
        rw [hμ, integral_fun_fst (fun s ↦ ∑ j, C j * |deriv (fun s ↦ ℓ s j) s|),
          integral_finsetSum _ fun j _ ↦ (ℓ.integrable_deriv_apply j).abs.const_mul (C j)]
        simp [integral_const_mul]

/-- On a compact manifold, for every map `u` of the cylinder the integral over `ℝ × [0, 1]` of the
curvature of `K = G dt` along `u` is at most `∑ j, C j * ∫ |ℓ_j'|` in absolute value, where
`C j = ⨆ x t y, |∂_j H (x, t, y)|` is the `j`-th supremum of `Floer.JHSimplex.variation`. -/
theorem abs_setIntegral_hamiltonianCurvature_flowLineHamiltonian_le_iSup [CompactSpace M]
    (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) (u : ℝ × ℝ → M) :
    |∫ z in univ ×ˢ Icc 0 1, ω.hamiltonianCurvature (fun _ _ ↦ 0) (σ.flowLineHamiltonian ℓ) z
      (u z)| ≤ ∑ j, (⨆ (x : orderPolytope (Fin n)) (t : ℝ) (y : M),
        |fderivWithin ℝ (extend Subtype.val (fun z ↦ σ.H z t y) 0) (orderPolytope (Fin n)) x
          (Pi.single j 1)|) * ∫ s, |deriv (fun s ↦ ℓ s j) s| :=
  σ.abs_setIntegral_hamiltonianCurvature_flowLineHamiltonian_le ℓ u
    σ.abs_fderivWithin_extend_H_le_iSup

/-- On a compact manifold, let `ℓ 0, …, ℓ k` be a chain of flow lines on the simplex from the
vertex `n` to the vertex `0`, each starting where the one before it ends. Then for any maps
`u i` of the cylinders, the integrals over `ℝ × [0, 1]` of the curvature of the perturbation
`K = G dt` of `ℓ i` along `u i` add up to at most `σ.variation` in absolute value. -/
theorem abs_sum_setIntegral_hamiltonianCurvature_le_variation [CompactSpace M]
    (σ : JHSimplex ω n) {k : ℕ} (ℓ : Fin (k + 1) → SimplexFlowLine n)
    (h₀ : (ℓ 0).startVertex = Fin.last n)
    (hsucc : ∀ i : Fin k, (ℓ i.succ).startVertex = (ℓ i.castSucc).endVertex)
    (hlast : (ℓ (Fin.last k)).endVertex = 0) (u : Fin (k + 1) → ℝ × ℝ → M) :
    |∑ i, ∫ z in univ ×ˢ Icc 0 1,
      ω.hamiltonianCurvature (fun _ _ ↦ 0) (σ.flowLineHamiltonian (ℓ i)) z (u i z)|
      ≤ σ.variation := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ ↦
    σ.abs_setIntegral_hamiltonianCurvature_flowLineHamiltonian_le_iSup (ℓ i)
      (u i)).trans_eq ?_
  rw [Finset.sum_comm, variation_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum, SimplexFlowLine.sum_integral_abs_deriv_apply_eq_one _ h₀ hsucc hlast,
    mul_one]

end JHSimplex

namespace Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ}
  {σ : JHSimplex ω n} {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- On a compact manifold, the integrals over `ℝ × [0, 1]` of the curvature of the perturbation
`K = G dt` of each cylinder of a Floer trajectory `x`, along the map `x.cylinderMap i` of that
cylinder, add up to at most `σ.variation` in absolute value. -/
theorem abs_sum_setIntegral_hamiltonianCurvature_le_variation [CompactSpace M]
    (x : Trajectory σ γx γy β) :
    |∑ i, ∫ z in univ ×ˢ Icc 0 1,
      ω.hamiltonianCurvature (fun _ _ ↦ 0) (σ.flowLineHamiltonian (x.flowLine i)) z
        (x.cylinderMap i z)| ≤ σ.variation :=
  σ.abs_sum_setIntegral_hamiltonianCurvature_le_variation _ x.startVertex_flowLine_zero
    x.startVertex_flowLine_succ x.endVertex_flowLine_last _

end Trajectory

end Floer

end SymplecticGeometry

end
