/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.FlowLine
public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Analysis.Calculus.FDeriv.Prod

/-!
# The Hamiltonian along a flow line on the simplex, and its curvature

On the cylinder of a Floer trajectory that follows a flow line `ℓ` on the simplex, a family `σ`
of Floer data gives the perturbation `K = G dt` with
`G (s, t) y = -σ.H (ℓ.curve s) t y`, in Tau Ceti's sign convention, as in the Floer equation
`SymplecticGeometry.Floer.Trajectory.floerOperator_cylinderMap`. This file names `G`,
`Floer.JHSimplex.flowLineHamiltonian σ ℓ`, and proves the two properties of it that Tau Ceti's
energy identity on a cylinder,
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action`,
asks of the `dt` component of a perturbation: joint smoothness, and agreement with fixed
Hamiltonians for `s ≤ -c₀` and for `s ≥ c₀`.

It then computes the curvature `R = ∂_s G` of `K` (Tau Ceti's
`TauCeti.SmoothTwoForm.hamiltonianCurvature` with zero `ds` component), shows that it vanishes
near both ends of the cylinder, and bounds its integral over `ℝ × [0, 1]` along any map, the
term that the energy identity subtracts. Write `∂_j H (x, t, y)` for the derivative of
`x ↦ σ.H x t y` within the simplex in the direction of the `j`-th coordinate, as in
`Floer.JHSimplex.variation`. Since a flow line may run in a face of the simplex, the chain rule
is taken through `fderivWithin` on the simplex, along a curve that stays in it.

## Main definitions

* `Floer.JHSimplex.flowLineHamiltonian σ ℓ`, the function `G` above.

## Main results

* `Floer.JHSimplex.contMDiff_flowLineHamiltonian`: `G` is smooth jointly in `(s, t)` and the
  point of `M`, from the joint smoothness of `σ.H` on the simplex and the smoothness of the flow
  line (`Floer.SimplexFlowLine.contDiff`).
* `Floer.JHSimplex.exists_flowLineHamiltonian_eq_neg_vertexH`: there is `c₀` such that
  `G (s, t)` is `-σ.vertexH ℓ.startVertex t` for `s ≤ -c₀` and `-σ.vertexH ℓ.endVertex t` for
  `c₀ ≤ s`, in the form of the hypotheses `hK₀`, `hK₁` of Tau Ceti's energy identity. It holds
  since the flow line tends to its vertices (`Floer.SimplexFlowLine.tendsto_curve_atBot`,
  `tendsto_curve_atTop`) and `σ.H` is constant near each vertex.
* `Floer.JHSimplex.hamiltonianCurvature_flowLineHamiltonian`: the curvature at `(s, t)` and `y`
  is `-∑ j, ∂_j H (ℓ s, t, y) * ℓ_j'(s)`.
* `Floer.JHSimplex.exists_hamiltonianCurvature_flowLineHamiltonian_eq_zero`: the curvature
  vanishes for `|s|` large, by Tau Ceti's
  `TauCeti.SmoothTwoForm.hamiltonianCurvature_eq_zero_of_cylindrical`.
* `Floer.JHSimplex.abs_setIntegral_hamiltonianCurvature_flowLineHamiltonian_le`: if
  `|∂_j H| ≤ C j` everywhere, then for every map `u` of the cylinder the integral of the
  curvature along `u` over `ℝ × [0, 1]` is at most `∑ j, C j * ∫ |ℓ_j'|` in absolute value.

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

/-- The **Hamiltonian along a flow line** `ℓ` on the simplex of a family `σ` of Floer data: the
function `G (s, t) y = -σ.H (ℓ.curve s) t y`. It is the `dt` component of the perturbation
`K = G dt` of the Floer equation on a cylinder of a trajectory that follows `ℓ`, in Tau Ceti's
sign convention. -/
noncomputable def flowLineHamiltonian (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ℝ × ℝ → M → ℝ :=
  fun z ↦ -σ.H (ℓ.curve z.1) z.2

theorem flowLineHamiltonian_def (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    σ.flowLineHamiltonian ℓ = fun z ↦ -σ.H (ℓ.curve z.1) z.2 :=
  (rfl)

theorem flowLineHamiltonian_apply (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) (z : ℝ × ℝ)
    (y : M) : σ.flowLineHamiltonian ℓ z y = -σ.H (ℓ.curve z.1) z.2 y := by
  simp only [flowLineHamiltonian_def, Pi.neg_apply]

/-- The Hamiltonian along a flow line has period `1` in time. -/
theorem flowLineHamiltonian_add_one (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) (s t : ℝ) :
    σ.flowLineHamiltonian ℓ (s, t + 1) = σ.flowLineHamiltonian ℓ (s, t) := by
  funext y
  simp only [flowLineHamiltonian_apply, σ.periodic]

/-- The Hamiltonian along a flow line is smooth jointly in the time `(s, t)` and the point
of `M`. -/
theorem contMDiff_flowLineHamiltonian (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) 𝓘(ℝ) (⊤ : ℕ∞) (uncurry (σ.flowLineHamiltonian ℓ)) := by
  obtain ⟨H', hH', hH⟩ := σ.exists_contMDiffOn_H
  have hg : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod I) (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) (⊤ : ℕ∞)
      (fun p : (ℝ × ℝ) × M ↦ ((ℓ p.1.1, p.1.2), p.2)) :=
    ((ℓ.contDiff.comp contDiff_fst).prodMk contDiff_snd).contMDiff.prodMap contMDiff_id
  refine (hH.comp_contMDiff hg fun p ↦
    ⟨⟨ℓ.apply_mem_orderPolytope p.1.1, mem_univ _⟩, mem_univ _⟩).neg.congr fun p ↦ ?_
  rw [uncurry_apply_pair, flowLineHamiltonian_apply, ← hH', SimplexFlowLine.coe_curve_apply,
    comp_apply]

/-- Near `s = -∞` the Hamiltonian along a flow line is minus the Hamiltonian of its start
vertex. -/
theorem eventually_flowLineHamiltonian_eq_atBot (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ∀ᶠ s in atBot, ∀ t, σ.flowLineHamiltonian ℓ (s, t) = -σ.vertexH ℓ.startVertex t := by
  filter_upwards [ℓ.tendsto_curve_atBot.eventually (σ.eventually_H_eq ℓ.startVertex)] with s hs t
  funext y
  rw [flowLineHamiltonian_apply, hs, vertexH_def, Pi.neg_apply]

/-- Near `s = ∞` the Hamiltonian along a flow line is minus the Hamiltonian of its end
vertex. -/
theorem eventually_flowLineHamiltonian_eq_atTop (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) :
    ∀ᶠ s in atTop, ∀ t, σ.flowLineHamiltonian ℓ (s, t) = -σ.vertexH ℓ.endVertex t := by
  filter_upwards [ℓ.tendsto_curve_atTop.eventually (σ.eventually_H_eq ℓ.endVertex)] with s hs t
  funext y
  rw [flowLineHamiltonian_apply, hs, vertexH_def, Pi.neg_apply]

/-- For some `c₀`, the Hamiltonian along a flow line is minus the Hamiltonian of the start
vertex for `s ≤ -c₀` and minus the Hamiltonian of the end vertex for `c₀ ≤ s`: the hypotheses
`hK₀`, `hK₁` of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.integral_floerEnergyDensity_eq_action_sub_action` for
the perturbation `K = G dt`. -/
theorem exists_flowLineHamiltonian_eq_neg_vertexH (σ : JHSimplex ω n)
    (ℓ : SimplexFlowLine n) :
    ∃ c₀ : ℝ,
      (∀ z : ℝ × ℝ, z.1 ≤ -c₀ → σ.flowLineHamiltonian ℓ z = -σ.vertexH ℓ.startVertex z.2) ∧
      ∀ z : ℝ × ℝ, c₀ ≤ z.1 → σ.flowLineHamiltonian ℓ z = -σ.vertexH ℓ.endVertex z.2 := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (σ.eventually_flowLineHamiltonian_eq_atBot ℓ)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (σ.eventually_flowLineHamiltonian_eq_atTop ℓ)
  refine ⟨max (-a) b, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · exact ha z.1 (by linarith [le_max_left (-a) b]) z.2
  · exact hb z.1 (le_of_max_le_right hz) z.2

/-- **Chain rule along a flow line.** The `s`-derivative of `σ.H (ℓ.curve s) t y` is
`∑ j, ∂_j H (ℓ s, t, y) * ℓ_j'(s)`, where `∂_j H` is the derivative within the simplex in the
direction of the `j`-th coordinate, read as in `Floer.JHSimplex.variation`. -/
theorem hasDerivAt_H_curve (σ : JHSimplex ω n) (ℓ : SimplexFlowLine n) (t : ℝ) (y : M)
    (s : ℝ) :
    HasDerivAt (fun s ↦ σ.H (ℓ.curve s) t y)
      (∑ j, fderivWithin ℝ (extend Subtype.val (fun z ↦ σ.H z t y) 0) (orderPolytope (Fin n))
        (ℓ s) (Pi.single j 1) * deriv (fun s ↦ ℓ s j) s) s := by
  obtain ⟨H', hH', hH⟩ := σ.exists_contMDiffOn_H
  have hF : ∀ x ∈ orderPolytope (Fin n),
      extend Subtype.val (fun z ↦ σ.H z t y) 0 x = H' x t y := fun x hx ↦ by
    lift x to orderPolytope (Fin n) using hx
    rw [Subtype.val_injective.extend_apply, ← hH']
  have hc : ContDiffOn ℝ (⊤ : ℕ∞) (fun x ↦ H' x t y) (orderPolytope (Fin n)) := by
    have hg : ContMDiff 𝓘(ℝ, Fin n → ℝ) (𝓘(ℝ, (Fin n → ℝ) × ℝ).prod I) (⊤ : ℕ∞)
        (fun x : Fin n → ℝ ↦ ((x, t), y)) :=
      (contDiff_id.prodMk contDiff_const).contMDiff.prodMk contMDiff_const
    exact (hH.comp hg.contMDiffOn fun x hx ↦ ⟨⟨hx, mem_univ _⟩, mem_univ _⟩).contDiffOn
  have hs := ℓ.apply_mem_orderPolytope s
  have hd := ((hc.differentiableOn (by simp) _ hs).congr hF (hF _ hs)).hasFDerivWithinAt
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

end JHSimplex

end Floer

end SymplecticGeometry

end
