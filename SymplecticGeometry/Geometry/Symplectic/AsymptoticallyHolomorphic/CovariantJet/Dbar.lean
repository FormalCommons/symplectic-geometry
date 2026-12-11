/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.DbarReading
import SymplecticGeometry.Analysis.Normed.Module.Multilinear.NormScale
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.CovariantJet.Christoffel
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic

/-!
# Jets of `∂̄ s` and the iterated covariant derivatives of `∂̄ s`

Let `D` be rescaled unitary charts, `s` a section of `L^k = PowerBundle P k`, and
`∂̄ s = J.zeroOnePart (D_k s)` its `(0,1)`-part, a section of `y ↦ T_yM →L[ℝ] L^k_y`. Write `∇̄ʲ`
for Tau Ceti's iterated covariant derivative
`iteratedCovariantDerivative (leviCivitaConnection I M) ((leviCivitaConnection I M).hom
(powerConnection α k)) j`, for the Levi-Civita connection of `σ(·, J ·)` and the hom connection
it forms with `powerConnection α k`. This file compares the norms of the `∇̄ʲ (∂̄ s)` at `x` with
the jet norm `D.dbarJetNorm k r s x` of the `∂̄` reading of `s` in the chart centred at `x`, at
every order and with constants independent of `k` and `x`. It is the counterpart for `∂̄ s` of
`CovariantJet/Basic.lean`.

Lean finds no norm on the space of `∇̄ʲ (∂̄ s) x`, which takes `j` vectors to a linear map on
`T_xM`. Its norm is therefore taken after uncurrying it into a map of `j + 1` vectors
(`ContinuousMultilinearMap.uncurryRight`), which has the same norm
(`ContinuousMultilinearMap.uncurryRight_norm`). The weight is `(2π k)^(-(j+1)/2)`, one factor
`(2π k)^(-1/2)` per slot.

The results are in the namespace `SymplecticGeometry.RescaledUnitaryCharts`.

* `rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_eq`:
  `(2π k)^(-(j+1)/2) ‖∇̄ʲ (∂̄ s) x‖` is the norm at `0` of
  `SymplecticGeometry.iteratedConnectionFDeriv Γ Ā j (D.dbarReading k x s)`, for `Γ` the
  Christoffel field of `D.associatedBilinFormInChart k x` and
  `Ā = SymplecticGeometry.homConnectionField Γ SymplecticGeometry.modelConnectionField`. This is
  the reading `fibreEquiv_iteratedCovariantDerivative_zeroOnePart_chart_symm_apply` of
  `CovariantJet/DbarReading.lean` at the centre, where the derivative of the chart is `√(2π k)`
  times an isometry and the frame is unitary
  (`ContinuousMultilinearMap.norm_eq_pow_mul_norm_of_norm_apply_eq`).
* `contDiffAt_homConnectionField_christoffelSecondKind_associatedBilinFormInChart`: `Ā` is
  smooth at `0`.
* `exists_jetNormAt_homConnectionField_christoffelSecondKind_le`: the jets at `0` of `Ā` are
  bounded uniformly in `k` and `x`, since those of `Γ` are
  (`exists_jetNormAt_christoffelSecondKind_associatedBilinFormInChart_le`) and
  `SymplecticGeometry.jetNormAt_homConnectionField_le`.
* `exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm_and_le`: for
  every `r`, the sum over `j ≤ r` of `(2π k)^(-(j+1)/2) ‖∇̄ʲ (∂̄ s) x‖` and the `r`-jet norm
  `D.dbarJetNorm k r s x` of `∂̄ s` bound each other up to one constant, for all large `k`, every
  `x` and every `s` whose reading is `C^(r+1)` at `0`. Each of its two bounds is also stated
  alone, as `exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm` and
  `exists_dbarJetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart`. As in
  `CovariantJet/Basic.lean`, the comparison follows from the norm identity and the uniform
  comparison, at the centre of the charts, of `SymplecticGeometry.iteratedConnectionFDeriv` with
  `iteratedFDeriv` (`exists_sum_norm_iteratedConnectionFDeriv_le_and_jetNormAt_le`), applied to
  the family `Ā`, whose jets are bounded uniformly.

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
  TauCeti.instNormedAddCommGroupBilinOp TauCeti.instNormedSpaceBilinOp

/-- **Rescaled iterated covariant derivatives of `∂̄ s` at the centre of a chart.** Let `M` be
Hausdorff and boundaryless, carry the smooth Riemannian metric `σ(·, J ·)`, and let `α` be a
connection form, `ρ₀ > 0` and `k₀ ≤ k` with `k ≠ 0`. If the reading of a section `s` of `L^k` in
the chart centred at `x` is `C^(j+1)` at `0`, then `(2π k)^(-(j+1)/2)` times the norm of
`∇̄ʲ (∂̄ s) x`, uncurried into a map of `j + 1` vectors, is the norm of
`SymplecticGeometry.iteratedConnectionFDeriv Γ Ā j (D.dbarReading k x s) 0`, for the
Christoffel field `Γ` of `D.associatedBilinFormInChart k x` and the hom connection field
`Ā = SymplecticGeometry.homConnectionField Γ SymplecticGeometry.modelConnectionField`. -/
theorem rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_eq [T2Space M] [I.Boundaryless]
    [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) (x : M)
    {s : Π y, PowerBundle P k y} {j : ℕ} (hs : ContDiffAt ℝ (j + 1) (D.reading k x s) 0) :
    (2 * Real.pi * k) ^ (-((j : ℝ) + 1) / 2) *
        ‖ContinuousMultilinearMap.uncurryRight (Ei := fun _ : Fin (j + 1) ↦ TangentSpace I x)
          (iteratedCovariantDerivative (leviCivitaConnection I M)
            ((leviCivitaConnection I M).hom (powerConnection α k)) j
            (fun y ↦ J.zeroOnePart (powerConnection α k s y)) x)‖ =
      ‖iteratedConnectionFDeriv (christoffelSecondKind (D.associatedBilinFormInChart k x))
        (homConnectionField (christoffelSecondKind (D.associatedBilinFormInChart k x))
          modelConnectionField) j (D.dbarReading k x s) 0‖ := by
  set ψ := D.chart k x
  set c := √(2 * Real.pi * k)
  set Γ := christoffelSecondKind (D.associatedBilinFormInChart k x)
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
  have hv : ∀ w : TangentSpace I (ψ.symm 0),
      mfderiv 𝓘(ℝ, StdSpace ι) I ψ.symm 0 (mvfderiv I ψ (ψ.symm 0) w) = w := fun w ↦
    ψ.mfderiv_symm_apply_mvfderiv_apply_of_mem_target (by simp) h0 w
  have key := ContinuousMultilinearMap.norm_eq_pow_mul_norm_of_norm_apply_eq
    (A := ContinuousMultilinearMap.uncurryRight
      (Ei := fun _ : Fin (j + 1) ↦ TangentSpace I (ψ.symm 0))
      (iteratedCovariantDerivative (leviCivitaConnection I M)
        ((leviCivitaConnection I M).hom (powerConnection α k)) j
        (fun y ↦ J.zeroOnePart (powerConnection α k s y)) (ψ.symm 0)))
    (B := (iteratedConnectionFDeriv Γ (homConnectionField Γ modelConnectionField) j
      (D.dbarReading k x s) 0).uncurryRight)
    hsurj (Real.sqrt_pos.2 hkpos) hLc fun v ↦ by
      rw [ContinuousMultilinearMap.uncurryRight_apply,
        ContinuousMultilinearMap.uncurryRight_apply,
        ← D.fibreEquiv_iteratedCovariantDerivative_zeroOnePart_chart_symm_apply hg hα hk hk0 x
          (zero_mem_ball (ι := ι) hρ₀ hk0) hs, LinearIsometryEquiv.norm_map]
      congr 2
      · congr 1
        funext i
        exact (hv _).symm
      · exact (hv _).symm
  rw [hx, Fintype.card_fin] at key
  rw [key, ContinuousMultilinearMap.uncurryRight_norm, ← mul_assoc, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_add hkpos]
  rw [show -((j : ℝ) + 1) / 2 + 1 / 2 * ((j + 1 : ℕ) : ℝ) = 0 by push_cast; ring, Real.rpow_zero,
    one_mul]

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- On a boundaryless manifold, for `k₀ ≤ k` the hom connection field
`SymplecticGeometry.homConnectionField Γ SymplecticGeometry.modelConnectionField`, for the
Christoffel field `Γ` of `D.associatedBilinFormInChart k x`, is smooth at `0`. -/
theorem contDiffAt_homConnectionField_christoffelSecondKind_associatedBilinFormInChart
    [I.Boundaryless] {k : ℕ} (hk : k₀ ≤ k) (x : M) :
    ContDiffAt ℝ ∞ (homConnectionField (christoffelSecondKind (D.associatedBilinFormInChart k x))
      modelConnectionField) 0 :=
  contDiffAt_homConnectionField (D.contDiffAt_christoffelSecondKind_associatedBilinFormInChart hk x)
    contDiff_modelConnectionField.contDiffAt

omit [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P] in
/-- **The jets of the hom connection field are bounded uniformly.** For `ρ₀ > 0` and every `r`,
the `r`-jet norm at `0` of
`SymplecticGeometry.homConnectionField Γ SymplecticGeometry.modelConnectionField`, for the
Christoffel field `Γ` of `D.associatedBilinFormInChart k x`, is bounded independently of
`k₀ ≤ k` with `k ≠ 0` and of `x`. -/
theorem exists_jetNormAt_homConnectionField_christoffelSecondKind_le [I.Boundaryless]
    (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ B, ∀ k, k₀ ≤ k → k ≠ 0 → ∀ x : M,
      jetNormAt ℝ r (homConnectionField (christoffelSecondKind (D.associatedBilinFormInChart k x))
        modelConnectionField) 0 ≤ B := by
  obtain ⟨B, hB⟩ := D.exists_jetNormAt_christoffelSecondKind_associatedBilinFormInChart_le hρ₀ r
  refine ⟨jetNormAt ℝ r (modelConnectionField (ι := ι)) 0 + B, fun k hk hk0 x ↦ ?_⟩
  have hΓ := D.contDiffAt_christoffelSecondKind_associatedBilinFormInChart hk x
  exact (jetNormAt_homConnectionField_le (hΓ.of_le (WithTop.coe_le_coe.2 le_top))
    contDiff_modelConnectionField.contDiffAt).trans (add_le_add_right (hB k hk hk0 x) _)

/-- **Rescaled covariant derivatives of `∂̄ s` and its jet norm bound each other.** On a
boundaryless, Hausdorff manifold with the metric `σ(·, J ·)`, a connection form `α` and `ρ₀ > 0`,
there is for each `r` a constant `C` such that for all large `k`, every centre `x` and every
section `s` of `L^k` whose reading at `x` is `C^(r+1)` at `0`, the sum over `j ≤ r` of
`(2π k)^(-(j+1)/2) ‖∇̄ʲ (∂̄ s) x‖` is at most `C` times the `r`-jet norm `D.dbarJetNorm k r s x`
of `∂̄ s`, and that jet norm is at most `C` times the sum. The norm of `∇̄ʲ (∂̄ s) x` is taken as
a map of `j + 1` vectors. -/
theorem exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm_and_le
    [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ C, ∀ᶠ k : ℕ in atTop, ∀ (x : M) (s : Π y, PowerBundle P k y),
      ContDiffAt ℝ (r + 1) (D.reading k x s) 0 →
      ∑ j ∈ Finset.range (r + 1), (2 * Real.pi * k) ^ (-((j : ℝ) + 1) / 2) *
          ‖ContinuousMultilinearMap.uncurryRight (Ei := fun _ : Fin (j + 1) ↦ TangentSpace I x)
            (iteratedCovariantDerivative (leviCivitaConnection I M)
              ((leviCivitaConnection I M).hom (powerConnection α k)) j
              (fun y ↦ J.zeroOnePart (powerConnection α k s y)) x)‖ ≤
        C * D.dbarJetNorm k r s x ∧
      D.dbarJetNorm k r s x ≤ C * ∑ j ∈ Finset.range (r + 1),
        (2 * Real.pi * k) ^ (-((j : ℝ) + 1) / 2) *
          ‖ContinuousMultilinearMap.uncurryRight (Ei := fun _ : Fin (j + 1) ↦ TangentSpace I x)
            (iteratedCovariantDerivative (leviCivitaConnection I M)
              ((leviCivitaConnection I M).hom (powerConnection α k)) j
              (fun y ↦ J.zeroOnePart (powerConnection α k s y)) x)‖ := by
  obtain ⟨B, hB⟩ := D.exists_jetNormAt_homConnectionField_christoffelSecondKind_le hρ₀ (r - 1)
  obtain ⟨C, hC⟩ := D.exists_sum_norm_iteratedConnectionFDeriv_le_and_jetNormAt_le hρ₀ r
    (fun k x ↦ homConnectionField (christoffelSecondKind (D.associatedBilinFormInChart k x))
      modelConnectionField)
    (fun k hk _ x ↦
      (D.contDiffAt_homConnectionField_christoffelSecondKind_associatedBilinFormInChart hk x).of_le
        (WithTop.coe_le_coe.2 le_top)) B hB
  refine ⟨C, eventually_atTop.2 ⟨max k₀ 1, fun k hk x s hs ↦ ?_⟩⟩
  have hk₀ : k₀ ≤ k := le_of_max_le_left hk
  have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.1 (le_of_max_le_right hk)
  rw [Finset.sum_congr rfl fun j hj ↦
    D.rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_eq hg hα hρ₀ hk₀ hk0 x
      (hs.of_le (by exact_mod_cast Nat.succ_le_succ (Finset.mem_range_succ_iff.1 hj))),
    dbarJetNorm_def]
  exact hC k hk₀ hk0 x _
    (D.contDiffAt_dbarReading (D.zero_mem_chart_target hk₀ x) (by exact_mod_cast hs))

/-- **Rescaled covariant derivatives of `∂̄ s` are bounded by its jet norm.** On a boundaryless,
Hausdorff manifold with the metric `σ(·, J ·)`, a connection form `α` and `ρ₀ > 0`, there is for
each `r` a constant `C` such that for all large `k`, every centre `x` and every section `s` of
`L^k` whose reading at `x` is `C^(r+1)` at `0`, the sum over `j ≤ r` of
`(2π k)^(-(j+1)/2) ‖∇̄ʲ (∂̄ s) x‖` is at most `C` times the `r`-jet norm `D.dbarJetNorm k r s x`
of `∂̄ s`. The norm of `∇̄ʲ (∂̄ s) x` is taken as a map of `j + 1` vectors. -/
theorem exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm
    [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ C, ∀ᶠ k : ℕ in atTop, ∀ (x : M) (s : Π y, PowerBundle P k y),
      ContDiffAt ℝ (r + 1) (D.reading k x s) 0 →
      ∑ j ∈ Finset.range (r + 1), (2 * Real.pi * k) ^ (-((j : ℝ) + 1) / 2) *
          ‖ContinuousMultilinearMap.uncurryRight (Ei := fun _ : Fin (j + 1) ↦ TangentSpace I x)
            (iteratedCovariantDerivative (leviCivitaConnection I M)
              ((leviCivitaConnection I M).hom (powerConnection α k)) j
              (fun y ↦ J.zeroOnePart (powerConnection α k s y)) x)‖ ≤
        C * D.dbarJetNorm k r s x := by
  obtain ⟨C, hC⟩ :=
    D.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm_and_le hg
      hα hρ₀ r
  exact ⟨C, hC.mono fun _ h x s hs ↦ (h x s hs).1⟩

/-- **The jet norm of `∂̄ s` is bounded by its rescaled covariant derivatives.** On a
boundaryless, Hausdorff manifold with the metric `σ(·, J ·)`, a connection form `α` and `ρ₀ > 0`,
there is for each `r` a constant `C` such that for all large `k`, every centre `x` and every
section `s` of `L^k` whose reading at `x` is `C^(r+1)` at `0`, the `r`-jet norm
`D.dbarJetNorm k r s x` of `∂̄ s` is at most `C` times the sum over `j ≤ r` of
`(2π k)^(-(j+1)/2) ‖∇̄ʲ (∂̄ s) x‖`. The norm of `∇̄ʲ (∂̄ s) x` is taken as a map of `j + 1`
vectors. -/
theorem exists_dbarJetNorm_le_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart
    [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    (hg : ∀ y (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) (r : ℕ) :
    ∃ C, ∀ᶠ k : ℕ in atTop, ∀ (x : M) (s : Π y, PowerBundle P k y),
      ContDiffAt ℝ (r + 1) (D.reading k x s) 0 →
      D.dbarJetNorm k r s x ≤ C * ∑ j ∈ Finset.range (r + 1),
        (2 * Real.pi * k) ^ (-((j : ℝ) + 1) / 2) *
          ‖ContinuousMultilinearMap.uncurryRight (Ei := fun _ : Fin (j + 1) ↦ TangentSpace I x)
            (iteratedCovariantDerivative (leviCivitaConnection I M)
              ((leviCivitaConnection I M).hom (powerConnection α k)) j
              (fun y ↦ J.zeroOnePart (powerConnection α k s y)) x)‖ := by
  obtain ⟨C, hC⟩ :=
    D.exists_sum_rpow_mul_norm_iteratedCovariantDerivative_zeroOnePart_le_dbarJetNorm_and_le hg
      hα hρ₀ r
  exact ⟨C, hC.mono fun _ h x s hs ↦ (h x s hs).2⟩

end RescaledUnitaryCharts

end SymplecticGeometry

end
