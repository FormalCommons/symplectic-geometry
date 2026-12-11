/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.IteratedReading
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
* `RescaledUnitaryCharts.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_le_jetNorm` and
  `RescaledUnitaryCharts.exists_jetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative`: for
  every `r`, the sum over `j ≤ r` of `(2π k)^(-j/2) ‖∇ʲ s x‖` and the `r`-jet norm bound each
  other up to a constant, for all large `k`, every `x` and every `s` whose reading is `C^r` at
  `0`. They follow from the norm identity and the comparison of
  `SymplecticGeometry.iteratedConnectionFDeriv` with `iteratedFDeriv` on the model space, since
  the jets at `0` of `Γ` are bounded uniformly
  (`RescaledUnitaryCharts.exists_jetNormAt_christoffelSecondKind_associatedBilinFormInChart_le`)
  and `A₀` depends on neither `k` nor `x`.

## References

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002]
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff Topology
open TauCeti TauCeti.Manifold TauCeti.PrincipalBundle Bundle Metric CovariantDerivative Filter

namespace ContinuousMultilinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι V W F G : Type*} [Fintype ι]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- Let `L : V →L W` be surjective and multiply every norm by `c > 0`. If two continuous
multilinear maps `A` on `V` and `B` on `W` satisfy `‖A v‖ = ‖B (L ∘ v)‖` for every `v`, then
`‖A‖ = c ^ card ι * ‖B‖`. -/
theorem norm_eq_pow_mul_norm_of_norm_apply_eq {A : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ V) F}
    {B : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ W) G} {L : V →L[𝕜] W}
    (hL : Function.Surjective L) {c : ℝ} (hc : 0 < c) (hLc : ∀ v, ‖L v‖ = c * ‖v‖)
    (h : ∀ v, ‖A v‖ = ‖B fun i ↦ L (v i)‖) :
    ‖A‖ = c ^ Fintype.card ι * ‖B‖ := by
  refine le_antisymm (A.opNorm_le_bound (by positivity) fun v ↦ ?_) ?_
  · have hB := B.le_opNorm fun i ↦ L (v i)
    simp only [hLc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ] at hB
    rw [h]
    linarith
  · rw [← le_div_iff₀' (by positivity)]
    refine B.opNorm_le_bound (by positivity) fun u ↦ ?_
    choose w hw using hL
    have hw' (i : ι) : ‖w (u i)‖ = c⁻¹ * ‖u i‖ := by
      rw [eq_inv_mul_iff_mul_eq₀ hc.ne', ← hLc, hw]
    have hA := A.le_opNorm fun i ↦ w (u i)
    simp only [hw', Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, h, hw] at hA
    rw [div_eq_mul_inv, ← inv_pow]
    exact hA.trans_eq (by ring)

end ContinuousMultilinearMap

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


omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **Uniform jets of the Christoffel symbols at the centres.** On a boundaryless manifold and for
`ρ₀ > 0`, the `r`-jet norms at `0` of the Christoffel symbols of the second kind of the forms
`D.associatedBilinFormInChart k x` are bounded independently of `k₀ ≤ k`, `k ≠ 0`, and of
`x`. -/
theorem exists_jetNormAt_christoffelSecondKind_associatedBilinFormInChart_le [I.Boundaryless]
    (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ B, ∀ k, k₀ ≤ k → k ≠ 0 → ∀ x : M,
      jetNormAt ℝ r (christoffelSecondKind (D.associatedBilinFormInChart k x)) 0 ≤ B := by
  obtain ⟨C, hC0, hC⟩ :=
    D.exists_norm_iteratedFDeriv_christoffelSecondKind_associatedBilinFormInChart_le r
  refine ⟨(r + 1) * C, fun k hk hk0 x ↦ ?_⟩
  have hk1 : (√k)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0))
  rw [jetNormAt_def]
  calc _ ≤ ∑ _j ∈ Finset.range (r + 1), C := Finset.sum_le_sum fun j hj ↦
        (hC j (Finset.mem_range_succ_iff.1 hj) k hk x 0 (zero_mem_ball (ι := ι) hρ₀ hk0)).trans
          (mul_le_of_le_one_right hC0 hk1)
    _ = (r + 1) * C := by simp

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
  obtain ⟨B, hB⟩ := D.exists_jetNormAt_christoffelSecondKind_associatedBilinFormInChart_le hρ₀
    (r - 1)
  obtain ⟨C, hC⟩ := exists_sum_norm_iteratedConnectionFDeriv_le_jetNormAt (𝕜 := ℝ)
    (E := StdSpace ι) (F := ℂ) r (max B (jetNormAt ℝ (r - 1) (modelConnectionField (ι := ι)) 0))
  refine ⟨C, eventually_atTop.2 ⟨max k₀ 1, fun k hk x s hs ↦ ?_⟩⟩
  have hk₀ : k₀ ≤ k := le_of_max_le_left hk
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.1 (le_of_max_le_right hk)
  rw [Finset.sum_congr rfl fun j hj ↦ D.rpow_mul_norm_iteratedCovariantDerivative_eq hg hα hρ₀
    hk₀ hk0 x (hs.of_le (by exact_mod_cast Finset.mem_range_succ_iff.1 hj)), jetNorm_def]
  have hΓ := (D.contDiffOn_christoffelSecondKind_associatedBilinFormInChart k x).contDiffAt
    ((D.chart k x).open_target.mem_nhds (D.zero_mem_chart_target hk₀ x))
  exact hC _ _ _ 0 hs (hΓ.of_le (WithTop.coe_le_coe.2 le_top))
    contDiff_modelConnectionField.contDiffAt (le_max_of_le_left (hB k hk₀ hk0 x))
    (le_max_right _ _)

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
  obtain ⟨B, hB⟩ := D.exists_jetNormAt_christoffelSecondKind_associatedBilinFormInChart_le hρ₀
    (r - 1)
  obtain ⟨C, hC⟩ := exists_jetNormAt_le_sum_norm_iteratedConnectionFDeriv (𝕜 := ℝ)
    (E := StdSpace ι) (F := ℂ) r (max B (jetNormAt ℝ (r - 1) (modelConnectionField (ι := ι)) 0))
  refine ⟨C, eventually_atTop.2 ⟨max k₀ 1, fun k hk x s hs ↦ ?_⟩⟩
  have hk₀ : k₀ ≤ k := le_of_max_le_left hk
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.1 (le_of_max_le_right hk)
  rw [Finset.sum_congr rfl fun j hj ↦ D.rpow_mul_norm_iteratedCovariantDerivative_eq hg hα hρ₀
    hk₀ hk0 x (hs.of_le (by exact_mod_cast Finset.mem_range_succ_iff.1 hj)), jetNorm_def]
  have hΓ := (D.contDiffOn_christoffelSecondKind_associatedBilinFormInChart k x).contDiffAt
    ((D.chart k x).open_target.mem_nhds (D.zero_mem_chart_target hk₀ x))
  exact hC _ _ _ 0 hs (hΓ.of_le (WithTop.coe_le_coe.2 le_top))
    contDiff_modelConnectionField.contDiffAt (le_max_of_le_left (hB k hk₀ hk0 x))
    (le_max_right _ _)

end RescaledUnitaryCharts

end SymplecticGeometry

end
