/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.Riemannian.PartialDiffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Christoffel.Conformal

/-!
# The Levi-Civita connection in the rescaled charts

Let `D` be rescaled unitary charts (`SymplecticGeometry.RescaledUnitaryCharts`) on a manifold `M`
whose Riemannian metric is `g_J = σ(·, J ·)`. This file reads the Levi-Civita
connection of `g_J` in the chart `ψ = D.chart k x`, for `k ≥ k₀` with `k ≠ 0`.

Since `ψ` pulls `ω₀` back to `2π k σ` and intertwines `J` with `J_x`, the structure read in the
chart, the inverse of `ψ` pulls `g_J` back to `(2π k)⁻¹ g_{k,x}` on the target of `ψ`, where
`g_{k,x}(z)(u, v) = ω₀(u, J_x(z) v)` is `D.associatedBilinFormInChart k x`
(`SymplecticGeometry.RescaledUnitaryCharts.inner_mfderiv_chart_symm_apply`). The general reading
of the Levi-Civita connection through a partial diffeomorphism,
`CovariantDerivative.leviCivitaConnection_symm_apply_eq_fderiv_add_christoffelSecondKind`, then
gives it as the flat derivative plus the Christoffel symbols of `(2π k)⁻¹ g_{k,x}`, and these are
those of `g_{k,x}`, since a constant factor does not change the Christoffel symbols of the second
kind (Tau Ceti's `TauCeti.Manifold.christoffelSecondKind_smul_apply` for a constant function).

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.inner_mfderiv_chart_symm_apply`: the metric `g_J`
  read in the chart is `(2π k)⁻¹ g_{k,x}`.
* `SymplecticGeometry.RescaledUnitaryCharts.leviCivitaConnection_chart_symm_apply`: for a vector
  field `W` whose reading `w` in the chart is differentiable at `z`,
  `∇_{dψ⁻¹_z u} W = dψ⁻¹_z (Dw(z) u + Γ_{k,x}(z)(u, w z))`, with `Γ_{k,x}` the Christoffel symbols
  of the second kind of `g_{k,x}`.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002].
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018): the
  Christoffel symbols of a metric in coordinates.
-/

public section

open Bundle Manifold Set CovariantDerivative TauCeti TauCeti.Manifold
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (Bundle.TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]

namespace RescaledUnitaryCharts

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- **The metric read in a rescaled chart.** If the inner product on the tangent spaces is
`σ(·, J ·)`, then for `k ≥ k₀` with `k ≠ 0` and `z` in the target of the chart `ψ` centred at `x`,
`⟪dψ⁻¹_z u, dψ⁻¹_z v⟫ = (2π k)⁻¹ g_{k,x}(z)(u, v)`, where `g_{k,x}(z)(u, v) = ω₀(u, J_x(z) v)` and
`J_x` is `J` read in the chart. -/
theorem inner_mfderiv_chart_symm_apply (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = σ.eval₂ y v (J y w))
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (x : M) {z : StdSpace ι} (hz : z ∈ (D.chart k x).target)
    (u v : StdSpace ι) :
    inner ℝ (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z u)
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z v) =
      (2 * Real.pi * k)⁻¹ * D.associatedBilinFormInChart k x z u v := by
  set ψ := D.chart k x
  have hy : ψ.symm z ∈ ψ.source := ψ.map_target hz
  have hψy : ψ (ψ.symm z) = z := ψ.right_inv hz
  have h := D.eval₂_eq hk x _ hy (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm z u)
    (J (ψ.symm z) (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm z v))
  rw [← J.chartPushforward_apply_mvfderiv ψ hy, ψ.mvfderiv_apply_mfderiv_symm_apply (by simp) hz,
    ψ.mvfderiv_apply_mfderiv_symm_apply (by simp) hz, hψy] at h
  rw [hg, associatedBilinFormInChart_apply, ← h]
  field_simp

/-- **The Levi-Civita connection in a rescaled chart.** Let `M` carry a smooth Riemannian metric
whose inner product is `σ(·, J ·)`, let `k ≥ k₀` with `k ≠ 0`, and let `ψ` be the chart centred
at `x` for the power `k`. If a vector field `W` on `M` reads as `w y = dψ (W (ψ⁻¹ y))` on an
open set `U` inside the target of `ψ`, and `w` is differentiable at `z ∈ U`, then
`∇_{dψ⁻¹_z u} W = dψ⁻¹_z (Dw(z) u + Γ_{k,x}(z)(u, w z))`, with `Γ_{k,x}` the Christoffel symbols
of the second kind of the forms `g_{k,x} = ω₀(·, J_x ·)` read in the chart, its direction first. -/
theorem leviCivitaConnection_chart_symm_apply [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (x : M) {U : Set (StdSpace ι)} (hU : IsOpen U)
    (hUt : U ⊆ (D.chart k x).target) {W : Π y : M, TangentSpace I y} {w : StdSpace ι → StdSpace ι}
    (hw : ∀ y ∈ U, w y = mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) ((D.chart k x).symm y)
      (W ((D.chart k x).symm y)))
    {z : StdSpace ι} (hz : z ∈ U) (hwz : DifferentiableAt ℝ w z) (u : StdSpace ι) :
    leviCivitaConnection I M W ((D.chart k x).symm z)
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z u) =
      mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z
        (fderiv ℝ w z u +
          christoffelSecondKind (D.associatedBilinFormInChart k x) z u (w z)) := by
  have : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) (by exact_mod_cast le_top)
  set c : ℝ := (2 * Real.pi * k)⁻¹
  have hc : c ≠ 0 := by positivity
  have hG : ∀ y ∈ U, ∀ a b : StdSpace ι,
      inner ℝ (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm y a)
        (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm y b) =
        (fun y ↦ c • D.associatedBilinFormInChart k x y) y a b := fun y hy a b ↦ by
    rw [D.inner_mfderiv_chart_symm_apply hg hk hk0 x (hUt hy), smul_apply,
      smul_apply, smul_eq_mul]
  rw [leviCivitaConnection_symm_apply_eq_fderiv_add_christoffelSecondKind (D.chart k x)
    (by simp) hU hUt hG hw hz hwz u]
  -- The form `g_{k,x}` is differentiable at `z`, since `c • g_{k,x}` is the metric read in `ψ`.
  have hzt := hUt hz
  have hgd : DifferentiableAt ℝ (D.associatedBilinFormInChart k x) z := by
    have h : DifferentiableAt ℝ (fun y ↦ c • D.associatedBilinFormInChart k x y) z :=
      (D.chart k x).differentiableAt_of_inner_mfderiv_symm (by simp) hzt
        (Filter.eventually_of_mem (hU.mem_nhds hz) hG)
    have h' := DifferentiableAt.const_smul (𝕜 := ℝ) (E := StdSpace ι)
      (F := StdSpace ι →L[ℝ] StdSpace ι →L[ℝ] ℝ) h c⁻¹
    rwa [show (c⁻¹ • fun y ↦ c • D.associatedBilinFormInChart k x y) =
      D.associatedBilinFormInChart k x from funext fun y ↦ inv_smul_smul₀ hc _] at h'
  rw [christoffelSecondKind_smul_apply (f := fun _ ↦ c) (differentiableAt_const c) hgd hc
    (D.isInvertible_associatedBilinFormInChart hzt)]
  simp

end RescaledUnitaryCharts

end SymplecticGeometry

end
