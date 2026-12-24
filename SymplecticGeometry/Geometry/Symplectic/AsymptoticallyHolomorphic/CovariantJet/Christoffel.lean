/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.Connection
public import SymplecticGeometry.Geometry.Manifold.Riemannian.PartialDiffeomorph
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.ConnectionField
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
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
(`SymplecticGeometry.RescaledUnitaryCharts.gramInChart_chart`). The general reading
of the Levi-Civita connection through a partial diffeomorphism,
`CovariantDerivative.leviCivitaConnection_symm_apply_eq_fderiv_add_christoffelSecondKind`, then
gives it as the flat derivative plus the Christoffel symbols of `(2π k)⁻¹ g_{k,x}`, and these are
those of `g_{k,x}`, since a constant factor does not change the Christoffel symbols of the second
kind (Tau Ceti's `TauCeti.Manifold.christoffelSecondKind_smul_apply` for a constant function).

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.gramInChart_chart`: the metric `g_J` read in the
  chart, `PartialDiffeomorph.gramInChart`, is `(2π k)⁻¹ g_{k,x}`.
* `SymplecticGeometry.RescaledUnitaryCharts.leviCivitaConnection_chart_symm_apply`: for a vector
  field `W` whose reading `w` in the chart is differentiable at `z`,
  `∇_{dψ⁻¹_z u} W = dψ⁻¹_z (Dw(z) u + Γ_{k,x}(z)(u, w z))`, with `Γ_{k,x}` the Christoffel symbols
  of the second kind of `g_{k,x}`.
* `SymplecticGeometry.RescaledUnitaryCharts.isConnectionFieldAt_leviCivitaConnection_chart`: the
  same reading, stated with `CovariantDerivative.IsConnectionFieldAt` and the field `Γ_{k,x}`.
* `RescaledUnitaryCharts.exists_sum_norm_iteratedConnectionFDeriv_le_and_jetNormAt_le`, in the
  namespace `SymplecticGeometry`:
  for connection fields `A k x` on the model space that are `C^(r-1)` at `0` with uniformly
  bounded jets there, the sum over `j ≤ r` of the norms at `0` of
  `SymplecticGeometry.iteratedConnectionFDeriv` for `Γ_{k,x}` and `A k x` and the `r`-jet norm at
  `0` bound each other, with a constant independent of `k` and `x`. The comparisons of
  `CovariantJet/Basic.lean` and `CovariantJet/Dbar.lean` follow from it.

## References

* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996].
* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002].
* [J. M. Lee, *Introduction to Riemannian Manifolds*][Lee2018], 2nd ed., Springer GTM 176 (2018):
  the Christoffel symbols of a metric in coordinates.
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
the metric read in `ψ` at `z` is `(2π k)⁻¹ g_{k,x}(z)`, where `g_{k,x}(z)(u, v) = ω₀(u, J_x(z) v)`
and `J_x` is `J` read in the chart. -/
theorem gramInChart_chart (hg : ∀ y (v w : TangentSpace I y),
      inner ℝ v w = σ.eval₂ y v (J y w))
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (x : M) {z : StdSpace ι} (hz : z ∈ (D.chart k x).target) :
    (D.chart k x).gramInChart z = (2 * Real.pi * k)⁻¹ • D.associatedBilinFormInChart k x z := by
  set ψ := D.chart k x
  have hy : ψ.symm z ∈ ψ.source := ψ.map_target hz
  have hψy : ψ (ψ.symm z) = z := ψ.right_inv hz
  ext u v
  have h := D.eval₂_eq hk x _ hy (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm z u)
    (J (ψ.symm z) (mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm z v))
  rw [← J.chartPushforward_apply_mvfderiv ψ hy, ψ.mvfderiv_apply_mfderiv_symm_apply (by simp) hz,
    ψ.mvfderiv_apply_mfderiv_symm_apply (by simp) hz, hψy] at h
  rw [PartialDiffeomorph.gramInChart_apply, smul_apply, smul_apply, smul_eq_mul, hg,
    associatedBilinFormInChart_apply, ← h]
  field_simp

/-- **The Levi-Civita connection in a rescaled chart.** Let `M` carry a `C¹` Riemannian metric
whose inner product is `σ(·, J ·)`, let `k ≥ k₀` with `k ≠ 0`, and let `ψ` be the chart centred
at `x` for the power `k`. If a vector field `W` on `M` reads as `w y = dψ (W (ψ⁻¹ y))` on an
open set `U` inside the target of `ψ`, and `w` is differentiable at `z ∈ U`, then
`∇_{dψ⁻¹_z u} W = dψ⁻¹_z (Dw(z) u + Γ_{k,x}(z)(u, w z))`, with `Γ_{k,x}` the Christoffel symbols
of the second kind of the forms `g_{k,x} = ω₀(·, J_x ·)` read in the chart, its direction first. -/
theorem leviCivitaConnection_chart_symm_apply [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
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
  set c : ℝ := (2 * Real.pi * k)⁻¹
  have hc : c ≠ 0 := by positivity
  have hG : EqOn (fun y ↦ c • D.associatedBilinFormInChart k x y) (D.chart k x).gramInChart U :=
    fun y hy ↦ (D.gramInChart_chart hg hk hk0 x (hUt hy)).symm
  rw [leviCivitaConnection_symm_apply_eq_fderiv_add_christoffelSecondKind (D.chart k x)
    (by simp) hU hUt hG hw hz hwz u]
  -- The form `g_{k,x}` is differentiable at `z`, since `c • g_{k,x}` is the metric read in `ψ`.
  have hzt := hUt hz
  have hgd : DifferentiableAt ℝ (D.associatedBilinFormInChart k x) z := by
    have hgram : DifferentiableAt ℝ (D.chart k x).gramInChart z :=
      (((D.chart k x).contDiffOn_gramInChart (m := 1) (by simp)).contDiffAt
        ((D.chart k x).open_target.mem_nhds hzt)).differentiableAt one_ne_zero
    have h : DifferentiableAt ℝ (fun y ↦ c • D.associatedBilinFormInChart k x y) z :=
      hgram.congr_of_eventuallyEq (hG.eventuallyEq_of_mem (hU.mem_nhds hz))
    have : Invertible c := invertibleOfNonzero hc
    exact (differentiableAt_smul_iff (𝕜 := ℝ) (R := ℝ) (f := D.associatedBilinFormInChart k x)
      (x := z) c).1 h
  rw [christoffelSecondKind_smul_apply (f := fun _ ↦ c) (differentiableAt_const c) hgd hc
    (D.isInvertible_associatedBilinFormInChart hzt)]
  simp

/-- **The Levi-Civita connection reads as `d + Γ_{k,x}` in a rescaled chart.** Let `M` carry a
`C¹` Riemannian metric whose inner product is `σ(·, J ·)`, let `k ≥ k₀` with `k ≠ 0`, let `ψ` be
the chart centred at `x` for the power `k`, and let `U` be an open set inside the target of `ψ`.
Then at each `z ∈ U` the Levi-Civita connection reads as `d + Γ_{k,x}` in `ψ` and the
differentials `dψ_{ψ⁻¹ y}` (`CovariantDerivative.IsConnectionFieldAt`), where `Γ_{k,x}` is the
field of Christoffel symbols of the second kind of the forms `g_{k,x} = ω₀(·, J_x ·)`. -/
theorem isConnectionFieldAt_leviCivitaConnection_chart [FiniteDimensional ℝ E]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (x : M) {U : Set (StdSpace ι)} (hU : IsOpen U)
    (hUt : U ⊆ (D.chart k x).target) {z : StdSpace ι} (hz : z ∈ U) :
    IsConnectionFieldAt (leviCivitaConnection I M) (D.chart k x) U
      (fun y ↦ mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) ((D.chart k x).symm y))
      (christoffelSecondKind (D.associatedBilinFormInChart k x)) z :=
  (isConnectionFieldAt_mfderiv_iff (D.chart k x) (by simp) (hUt hz)).2 fun _ _ hw hwz u ↦
    D.leviCivitaConnection_chart_symm_apply hg hk hk0 x hU hUt hw hz hwz u

omit [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- **Covariant and flat jets at the centre bound each other uniformly.** On a boundaryless
manifold with `ρ₀ > 0`, let `A k x` be connection fields on the model space with fibre `F` that are
`C^(r-1)` at `0`, with `(r-1)`-jet norms at `0` at most `B`, for `k₀ ≤ k` with `k ≠ 0`. Then
there is a constant `C` such that for all `k₀ ≤ k` with `k ≠ 0`, every `x` and every `f` that is
`C^r` at `0`, the sum over `j ≤ r` of the norms at `0` of
`SymplecticGeometry.iteratedConnectionFDeriv Γ (A k x) j f`, for the Christoffel field `Γ` of
`D.associatedBilinFormInChart k x`, is at most `C` times the `r`-jet norm of `f` at `0`, and that
jet norm is at most `C` times the sum. -/
theorem exists_sum_norm_iteratedConnectionFDeriv_le_and_jetNormAt_le [I.Boundaryless]
    (hρ₀ : 0 < ρ₀) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ)
    (A : ℕ → M → StdSpace ι → StdSpace ι →L[ℝ] F →L[ℝ] F)
    (hA : ∀ k, k₀ ≤ k → k ≠ 0 → ∀ x, ContDiffAt ℝ (r - 1 : ℕ) (A k x) 0) (B : ℝ)
    (hB : ∀ k, k₀ ≤ k → k ≠ 0 → ∀ x, jetNormAt ℝ (r - 1) (A k x) 0 ≤ B) :
    ∃ C, ∀ k, k₀ ≤ k → k ≠ 0 → ∀ (x : M) (f : StdSpace ι → F), ContDiffAt ℝ r f 0 →
      ∑ j ∈ Finset.range (r + 1),
          ‖iteratedConnectionFDeriv (christoffelSecondKind (D.associatedBilinFormInChart k x))
            (A k x) j f 0‖ ≤ C * jetNormAt ℝ r f 0 ∧
        jetNormAt ℝ r f 0 ≤ C * ∑ j ∈ Finset.range (r + 1),
          ‖iteratedConnectionFDeriv (christoffelSecondKind (D.associatedBilinFormInChart k x))
            (A k x) j f 0‖ := by
  obtain ⟨BΓ, hBΓ⟩ := D.exists_jetNormAt_christoffelSecondKind_associatedBilinFormInChart_le hρ₀
    (r - 1)
  obtain ⟨C₁, hC₁⟩ := exists_sum_norm_iteratedConnectionFDeriv_le_jetNormAt (𝕜 := ℝ)
    (E := StdSpace ι) (F := F) r (max BΓ B)
  obtain ⟨C₂, hC₂⟩ := exists_jetNormAt_le_sum_norm_iteratedConnectionFDeriv (𝕜 := ℝ)
    (E := StdSpace ι) (F := F) r (max BΓ B)
  refine ⟨max C₁ C₂, fun k hk hk0 x f hf ↦ ?_⟩
  have hΓ := (D.contDiffAt_christoffelSecondKind_associatedBilinFormInChart hk x).of_le
    (m := (r - 1 : ℕ)) (WithTop.coe_le_coe.2 le_top)
  have hΓB := le_max_of_le_left (c := B) (hBΓ k hk hk0 x)
  have hAB := le_max_of_le_right (b := BΓ) (hB k hk hk0 x)
  exact ⟨(hC₁ _ _ f 0 hf hΓ (hA k hk hk0 x) hΓB hAB).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (jetNormAt_nonneg _ _ _)),
    (hC₂ _ _ f 0 hf hΓ (hA k hk hk0 x) hΓB hAB).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
