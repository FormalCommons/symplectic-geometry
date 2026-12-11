/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.IteratedReading
import SymplecticGeometry.Analysis.Normed.Module.Multilinear.NormScale
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.Christoffel
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic

/-!
# Jets and iterated covariant derivatives of sections of `L^k`

Let `D` be rescaled unitary charts, and write `∇ʲ` for Tau Ceti's iterated covariant derivative
`iteratedCovariantDerivative (leviCivitaConnection I M) (powerConnection α k) j`, for the
Levi-Civita connection of the metric `g_J = σ(·, J ·)` and the connection `powerConnection α k`
on `L^k = PowerBundle P k`. This file compares the norms of the `∇ʲ s` at a point `x` with the
jet norm `D.jetNorm k r s x` of the reading of `s` in the chart centred at `x`, at every order and
with constants independent of `k` and `x`. This makes the chart jets of the library equivalent
to the bounds on covariant derivatives in the metric `g_k = 2π k g_J` that Auroux uses.

* `RescaledUnitaryCharts.rpow_mul_norm_iteratedCovariantDerivative_eq`: `(2π k)^(-j/2) ‖∇ʲ s x‖`
  is the norm at `0` of `SymplecticGeometry.iteratedConnectionFDeriv Γ A₀ j f`, where `f` is
  the reading of `s`, `Γ` the Christoffel field of `D.associatedBilinFormInChart k x` and `A₀`
  the model connection field. This is the reading
  `RescaledUnitaryCharts.fibreEquiv_iteratedCovariantDerivative_chart_symm_apply` at the centre,
  where the derivative of the chart is `√(2π k)` times an isometry and the frame is unitary
  (`ContinuousMultilinearMap.norm_eq_pow_mul_norm_of_norm_apply_eq`).
* `RescaledUnitaryCharts.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm_and_le`:
  for every `r`, the sum over `j ≤ r` of `(2π k)^(-j/2) ‖∇ʲ s x‖` and the `r`-jet norm bound each
  other up to one constant, for all large `k`, every `x` and every `s` whose reading is `C^r` at
  `0`. Each of its two bounds is also stated alone, as
  `RescaledUnitaryCharts.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm` and
  `RescaledUnitaryCharts.exists_jetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative`.
  The comparison follows from the norm identity and the uniform comparison, at the centre of
  the charts, of `SymplecticGeometry.iteratedConnectionFDeriv` with `iteratedFDeriv`
  (`RescaledUnitaryCharts.exists_sum_norm_iteratedConnectionFDeriv_le_and_jetNormAt_le`), applied
  to the constant family `A₀`.

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002]
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.Manifold TauCeti.PrincipalBundle Bundle Metric CovariantDerivative Filter

namespace SymplecticGeometry

variable {ι : Type*} [Fintype ι]

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

attribute [local instance] finrank_real_complex_fact'

/-- **Rescaled iterated covariant derivatives at the centre of a chart.** Let `M` be Hausdorff,
carry the smooth Riemannian metric `σ(·, J ·)`, and let `α` be a connection form, `ρ₀ > 0` and
`k₀ ≤ k` with `k ≠ 0`. If the reading `f = D.reading k x s` of a section `s` of `L^k` is `Cʲ`
at `0`, then `(2π k)^(-j/2)` times the norm of `∇ʲ s x` is the norm of
`SymplecticGeometry.iteratedConnectionFDeriv Γ A₀ j f 0`, for the Christoffel field `Γ` of
`D.associatedBilinFormInChart k x` and the model connection field `A₀`. -/
theorem rpow_mul_norm_iteratedCovariantDerivative_eq [T2Space M]
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (x : M)
    {s : Π y, PowerBundle P k y} {j : ℕ} (hs : ContDiffAt ℝ j (D.reading k x s) 0) :
    (2 * Real.pi * k) ^ (-(j : ℝ) / 2) *
        ‖iteratedCovariantDerivative (leviCivitaConnection I M) (powerConnection α k) j s x‖ =
      ‖iteratedConnectionFDeriv (christoffelSecondKind (D.associatedBilinFormInChart k x))
        modelConnectionField j (D.reading k x s) 0‖ := by
  set ψ := D.chart k x
  set c := √(2 * Real.pi * k)
  have hkpos : (0 : ℝ) < 2 * Real.pi * k := by
    have : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    positivity
  have hx : ψ.symm 0 = x := D.chart_symm_zero hk x
  have h0 : (0 : StdSpace ι) ∈ ψ.target := D.zero_mem_chart_target hk x
  have hLc : ∀ v : TangentSpace I (ψ.symm 0), ‖mvfderiv I ψ (ψ.symm 0) v‖ = c * ‖v‖ := by
    rw [hx]
    exact D.norm_mvfderiv_chart_apply_self hg hk x
  have hsurj : Function.Surjective (mvfderiv I ψ (ψ.symm 0)) :=
    (ψ.bijective_mvfderiv (by simp) (ψ.map_target h0)).surjective
  have key := ContinuousMultilinearMap.norm_eq_pow_mul_norm_of_norm_apply_eq hsurj
    (Real.sqrt_pos.2 hkpos) hLc fun v ↦ by
      rw [← D.fibreEquiv_iteratedCovariantDerivative_chart_symm_apply hg hα hk hk0 x
        (zero_mem_ball (ι := ι) hρ₀ hk0) hs, LinearIsometryEquiv.norm_map]
      congr 2
      funext i
      exact (ψ.mfderiv_symm_apply_mvfderiv_apply_of_mem_target (by simp) h0 (v i)).symm
  rw [hx, Fintype.card_fin] at key
  rw [key, ← mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le,
    ← Real.rpow_add hkpos]
  rw [show -(j : ℝ) / 2 + 1 / 2 * j = 0 by ring, Real.rpow_zero, one_mul]

/-- **Rescaled covariant derivatives and the jet norm bound each other.** On a boundaryless,
Hausdorff manifold with the metric `σ(·, J ·)`, a connection form `α` and `ρ₀ > 0`, there is for
each `r` a constant `C` such that for all large `k`, every centre `x` and every section `s` of
`L^k` whose reading at `x` is `C^r` at `0`, the sum over `j ≤ r` of `(2π k)^(-j/2) ‖∇ʲ s x‖`
is at most `C` times the `r`-jet norm `D.jetNorm k r s x`, and that jet norm is at most `C` times
the sum. -/
theorem exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm_and_le
    [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ C, ∀ᶠ k : ℕ in atTop, ∀ (x : M) (s : Π y, PowerBundle P k y),
      ContDiffAt ℝ r (D.reading k x s) 0 →
      ∑ j ∈ Finset.range (r + 1), (2 * Real.pi * k) ^ (-(j : ℝ) / 2) *
          ‖iteratedCovariantDerivative (leviCivitaConnection I M) (powerConnection α k) j s x‖ ≤
        C * D.jetNorm k r s x ∧
      D.jetNorm k r s x ≤ C * ∑ j ∈ Finset.range (r + 1), (2 * Real.pi * k) ^ (-(j : ℝ) / 2) *
          ‖iteratedCovariantDerivative (leviCivitaConnection I M) (powerConnection α k) j s x‖ := by
  obtain ⟨C, hC⟩ := D.exists_sum_norm_iteratedConnectionFDeriv_le_and_jetNormAt_le hρ₀ r
    (fun _ _ ↦ modelConnectionField) (fun _ _ _ _ ↦ contDiff_modelConnectionField.contDiffAt) _
    fun _ _ _ _ ↦ le_rfl
  refine ⟨C, eventually_atTop.2 ⟨max k₀ 1, fun k hk x s hs ↦ ?_⟩⟩
  have hk₀ : k₀ ≤ k := le_of_max_le_left hk
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.1 (le_of_max_le_right hk)
  rw [Finset.sum_congr rfl fun j hj ↦ D.rpow_mul_norm_iteratedCovariantDerivative_eq hg hα hρ₀
    hk₀ hk0 x (hs.of_le (by exact_mod_cast Finset.mem_range_succ_iff.1 hj)), jetNorm_def]
  exact hC k hk₀ hk0 x _ hs

/-- **Rescaled covariant derivatives are bounded by the jet norm.** On a boundaryless, Hausdorff
manifold with the metric `σ(·, J ·)`, a connection form `α` and `ρ₀ > 0`, there is for each
`r` a constant `C` such that for all large `k`, every centre `x` and every section `s` of
`L^k` whose reading at `x` is `C^r` at `0`, the sum over `j ≤ r` of `(2π k)^(-j/2) ‖∇ʲ s x‖`
is at most `C` times the `r`-jet norm `D.jetNorm k r s x`. -/
theorem exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm [I.Boundaryless]
    [T2Space M] [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ C, ∀ᶠ k : ℕ in atTop, ∀ (x : M) (s : Π y, PowerBundle P k y),
      ContDiffAt ℝ r (D.reading k x s) 0 →
      ∑ j ∈ Finset.range (r + 1), (2 * Real.pi * k) ^ (-(j : ℝ) / 2) *
          ‖iteratedCovariantDerivative (leviCivitaConnection I M) (powerConnection α k) j s x‖ ≤
        C * D.jetNorm k r s x := by
  obtain ⟨C, hC⟩ :=
    D.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm_and_le hg hα hρ₀ r
  exact ⟨C, hC.mono fun _ h x s hs ↦ (h x s hs).1⟩

/-- **The jet norm is bounded by the rescaled covariant derivatives.** On a boundaryless, Hausdorff
manifold with the metric `σ(·, J ·)`, a connection form `α` and `ρ₀ > 0`, there is for each
`r` a constant `C` such that for all large `k`, every centre `x` and every section `s` of
`L^k` whose reading at `x` is `C^r` at `0`, the `r`-jet norm `D.jetNorm k r s x` is at most `C`
times the sum over `j ≤ r` of `(2π k)^(-j/2) ‖∇ʲ s x‖`. -/
theorem exists_jetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative [I.Boundaryless]
    [T2Space M] [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ C, ∀ᶠ k : ℕ in atTop, ∀ (x : M) (s : Π y, PowerBundle P k y),
      ContDiffAt ℝ r (D.reading k x s) 0 →
      D.jetNorm k r s x ≤ C * ∑ j ∈ Finset.range (r + 1), (2 * Real.pi * k) ^ (-(j : ℝ) / 2) *
          ‖iteratedCovariantDerivative (leviCivitaConnection I M) (powerConnection α k) j s x‖ := by
  obtain ⟨C, hC⟩ :=
    D.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm_and_le hg hα hρ₀ r
  exact ⟨C, hC.mono fun _ h x s hs ↦ (h x s hs).2⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
