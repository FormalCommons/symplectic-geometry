/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedBasePoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedCriticalPoint
public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Perturbation.SummedRegularPoint

/-!
# The summed pair is a Lefschetz pencil

In Donaldson's construction of Lefschetz pencils, a uniformly transverse pair `s₀ k` is changed
on finitely many disjoint chart balls of radius `r` centred at the zeros of `s₀ k` and at the
points of `pencilCriticalSet J k (s₀ k)`, each change being a correction in the sense of
`RescaledUnitaryCharts.IsPairCorrection`. This file shows that, for `r` small and `k` large, once
every zero and every critical point is a centre, the shifts are small, and the critical values
are pairwise distinct, the pencil map of the summed pair `s₀ k + ∑ i ∈ S, t i` is a Lefschetz
pencil with base locus the zeros of `s₀ k`, for every almost complex structure `J'` compatible
with `σ` that the charts at the centres push forward to the standard one on the balls of radius
`r / 4`. It also records the linear model of the pencil map at each base point, and that
every point of `ℂℙ¹` other than the shifted critical values described below is a regular value.

The proof applies `SymplecticGeometry.IsLefschetzPencil.of_isLefschetzChart` with `A` the critical
set of `s₀ k`, taking its inputs from the three files on the summed pair:

* smoothness, regular points and nondegenerate kernels off the centres
  (`Perturbation/SummedRegularPoint.lean`);
* Lefschetz charts and the values of the pencil map at the critical centres
  (`Perturbation/SummedCriticalPoint.lean`), injectivity coming from that of these values;
* the linear model and a holomorphic chart at the base centres
  (`Perturbation/SummedBasePoint.lean`).

The distinct critical values are asked for in the form that
`SymplecticGeometry.exists_injOn_affineParam_add` (`Perturbation/CriticalValue.lean`) gives: the
value at a critical centre `x i` is `ProjectiveLine.affineParam j (q + c i)`, where `j` is the
index of the affine chart, `0` where `‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖` and `1` otherwise, and
`q` the reading at `x i` of the pencil quotient of `s₀ k`, or of its swap, at `0`.

## Main results

* `RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel.isLefschetzPencil_pencilMap_add_sum`,
  in the namespace `SymplecticGeometry`: the statement above.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Metric Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [CompactSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  (D : RescaledUnitaryCharts P σ J α (Fin 2) k₀ ρ₀)

/-- **The summed pair is a Lefschetz pencil.** Let `M` be closed, connected, Hausdorff and
boundaryless, with the metric `g(v, w) = σ(v, J w)` of a compatible pair, `α` a connection form,
and `D` rescaled unitary charts with `ι = Fin 2` and `ρ₀ > 0`. Let the pair `s₀` have
asymptotically holomorphic components, be uniformly transverse with constant `η > 0`, and be
uniformly transverse in the sense of `∂` of the pencil quotient with constants `η` and `η' > 0`.
There are `R > 0` and `c₀ > 0` such that for every `0 < r ≤ R`, for `k` large, the following
holds. Let `S` be a finite set of indices with centres `x i`, shifts `c i` with
`‖c i‖ ≤ c₀ * r ^ 2` and corrections `t i` of `s₀ k` at `x i` with radius `r` and shift `c i`
(`IsPairCorrection`), such that every zero of `s₀ k` and every point of
`pencilCriticalSet J k (s₀ k)` is some `x i`, and the images under `(D.chart k (x i)).symm` of
the closed balls of radius `r` are pairwise disjoint. Suppose that the values
`ProjectiveLine.affineParam j (q + c i)`, for `j` and `q` the chart index and the quotient
reading at the critical centre `x i` described in the module docstring, are pairwise distinct
over the indices `i ∈ S` with `x i` critical. Let `J'` be compatible with `σ`, and pushed forward
by each chart `D.chart k (x i)` to the standard structure on the ball of radius `r / 4`, and let
`B` be the finite set of zeros of `s₀ k`. Write `π` for the pencil map of
`s₀ k + ∑ i ∈ S, t i`. Then

* `π`, restricted to the complement of `B`, is a Lefschetz pencil for `σ` and `J'` with base
  locus `B`;
* every `τ` that differs from the value `ProjectiveLine.affineParam j (q + c i)` at each critical
  centre `x i` is a regular value of `π` restricted to the complement of `B`;
* for each `b ∈ B` there is `g : GL (Fin 2) ℂ` with `π ((D.chart k b).symm z) = g • [w]` for
  every `z ≠ 0` in the ball of radius `r / 4`, where `w = (complexToRealEuclidean (Fin 2)).symm z`.
-/
theorem isLefschetzPencil_pencilMap_add_sum [PreconnectedSpace M]
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η η' : ℝ}
    (hη : 0 < η) (hη' : 0 < η') {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y × PowerBundle P k y}
    (hs₁ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).1)
    (hs₂ : D.IsAsymptoticallyHolomorphic fun k y ↦ (s₀ k y).2)
    (hs : IsUniformlyTransversePair J α η s₀) (ht : D.IsUniformlyTransverseQuotientDel η η' s₀)
    {κ : Type*} :
    ∃ R > 0, ∃ c₀ > 0, ∀ r : ℝ, 0 < r → r ≤ R → ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (S : Finset κ) (x : κ → M) (c : κ → ℂ)
        (t : κ → Π y, PowerBundle P k y × PowerBundle P k y),
      (∀ i ∈ S, D.IsPairCorrection k (s₀ k) r (x i) (c i) (t i)) →
      (∀ i ∈ S, ‖c i‖ ≤ c₀ * r ^ 2) →
      (∀ a, s₀ k a = 0 → ∃ i ∈ S, x i = a) →
      (∀ a ∈ pencilCriticalSet J k (s₀ k), ∃ i ∈ S, x i = a) →
      (S : Set κ).PairwiseDisjoint (fun i ↦ (D.chart k (x i)).symm '' closedBall 0 r) →
      InjOn (fun i ↦ if ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖ then
          ProjectiveLine.affineParam 0 (D.quotientReading k (x i) (s₀ k) 0 + c i)
        else ProjectiveLine.affineParam 1
          (D.quotientReading k (x i) (fun y ↦ (s₀ k y).swap) 0 + c i))
        {i | i ∈ S ∧ x i ∈ pencilCriticalSet J k (s₀ k)} →
      ∀ J' : SmoothAlmostComplexStructure I M, σ.Compatible J' →
      (∀ i ∈ S, ∀ z ∈ ball 0 (r / 4),
        J'.chartPushforward (D.chart k (x i)).toOpenPartialHomeomorph z =
          stdComplexStructureCLM (Fin 2)) →
      ∀ B : Finset M, (B : Set M) = {y | s₀ k y = 0} →
        IsLefschetzPencil σ J' B (fun y : B.complOpens ↦ pencilMap k (s₀ k + ∑ i ∈ S, t i) y) ∧
        (∀ τ, (∀ i ∈ S, x i ∈ pencilCriticalSet J k (s₀ k) →
            (if ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖ then
              ProjectiveLine.affineParam 0 (D.quotientReading k (x i) (s₀ k) 0 + c i)
            else ProjectiveLine.affineParam 1
              (D.quotientReading k (x i) (fun y ↦ (s₀ k y).swap) 0 + c i)) ≠ τ) →
          IsRegularValue I 𝓘(ℝ, Fin 1 → ℂ)
            (fun y : B.complOpens ↦ pencilMap k (s₀ k + ∑ i ∈ S, t i) y) τ) ∧
        ∀ b ∈ B, ∃ g : GL (Fin 2) ℂ,
          ∀ z ∈ ball (0 : StdSpace (Fin 2)) (r / 4), ∀ hz : z ≠ 0,
            pencilMap k (s₀ k + ∑ i ∈ S, t i) ((D.chart k b).symm z) =
              g • Projectivization.mk ℂ ((complexToRealEuclidean (Fin 2)).symm z)
                ((LinearEquiv.map_ne_zero_iff _).2 hz) := by
  obtain ⟨R₁, hR₁, c₀, hc₀, hreg⟩ :=
    isRegularPoint_and_isNondegenerate_ker_pencilMap_add_sum D hg hJ hα hρ₀ hη hη' hs₁ hs₂ hs ht
      (κ := κ)
  obtain ⟨R₂, hR₂, hsmooth⟩ :=
    IsUniformlyTransversePair.contMDiffAt_pencilMap_add_sum D hg hJ hα hρ₀ hη hs₁ hs₂ hs (κ := κ)
  obtain ⟨R₃, hR₃, hcrit⟩ :=
    exists_isLefschetzChart_add_sum_of_mem_pencilCriticalSet D hg hJ hα hρ₀ hη hη' hs₁ hs₂ hs ht
      (κ := κ)
  refine ⟨min R₁ (min R₂ R₃), by positivity, c₀, hc₀, fun r hr hrR ↦ ?_⟩
  obtain ⟨hr₁, hr₂, hr₃⟩ : r ≤ R₁ ∧ r ≤ R₂ ∧ r ≤ R₃ := by simpa only [le_min_iff] using hrR
  filter_upwards [hreg r hr hr₁, hsmooth r hr hr₂, hcrit r hr hr₃,
    IsUniformlyTransversePair.eventually_exists_basePoint_model_add_sum D hg hα hρ₀ hη hs₁ hs₂ hs
      (κ := κ) hr]
    with k hregk hsmoothk hcritk hbasek S x c t hS hc hzero hcover hd hinj J' hJ' hJ'x B hB
  set p := pencilMap k (s₀ k + ∑ i ∈ S, t i)
  have hmemB {y : M} : y ∈ B ↔ s₀ k y = 0 := by
    rw [← Finset.mem_coe, hB, mem_ofPred_eq]
  -- At a critical centre, the chart and the value of the pencil map.
  have hcrit' := fun i hi hx ↦ hcritk S x c t hS hd i hi hx J' (hJ'x i hi)
  have hval : ∀ i ∈ S, x i ∈ pencilCriticalSet J k (s₀ k) →
      p (x i) = if ‖s₀ k (x i)‖ ≤ 2 * ‖(s₀ k (x i)).1‖ then
          ProjectiveLine.affineParam 0 (D.quotientReading k (x i) (s₀ k) 0 + c i)
        else ProjectiveLine.affineParam 1
          (D.quotientReading k (x i) (fun y ↦ (s₀ k y).swap) 0 + c i) := by
    intro i hi hx
    split_ifs with h
    exacts [((hcrit' i hi hx).1 h).2, ((hcrit' i hi hx).2 (not_le.1 h)).2]
  refine ⟨IsLefschetzPencil.of_isLefschetzChart (A := pencilCriticalSet J k (s₀ k)) hJ'.tames
    (fun y hy ↦ hsmoothk S x c t hS hd y fun h ↦ hy (hmemB.2 h)) (fun a ha _ ↦ ?_) ?_
    (fun y hy hyA ↦ (hregk S x c t hS hc hcover hd y (fun h ↦ hy (hmemB.2 h)) hyA).1)
    (fun y hy hyA ↦ (hregk S x c t hS hc hcover hd y (fun h ↦ hy (hmemB.2 h)) hyA).2)
    fun b hb ↦ ?_, fun τ hτ ↦ ?_, fun b hb ↦ ?_⟩
  · -- The Lefschetz charts at the critical points.
    obtain ⟨i, hi, rfl⟩ := hcover a ha
    rcases le_or_gt ‖s₀ k (x i)‖ (2 * ‖(s₀ k (x i)).1‖) with h | h
    · obtain ⟨φ, hφ⟩ := ((hcrit' i hi ha).1 h).1
      exact ⟨φ, 0, hφ⟩
    · obtain ⟨φ, hφ⟩ := ((hcrit' i hi ha).2 h).1
      exact ⟨φ, 1, hφ⟩
  · -- Injectivity on the critical points, from that of the critical values.
    rintro a ⟨ha, -⟩ a' ⟨ha', -⟩ haa'
    obtain ⟨i, hi, rfl⟩ := hcover a ha
    obtain ⟨j, hj, rfl⟩ := hcover a' ha'
    have hij : i = j := hinj ⟨hi, ha⟩ ⟨hj, ha'⟩ <| by
      simpa only [hval i hi ha, hval j hj ha'] using haa'
    rw [hij]
  · -- The holomorphic charts at the base points.
    obtain ⟨i, hi, rfl⟩ := hzero b (hmemB.1 hb)
    obtain ⟨-, -, hchart⟩ := hbasek S x c t hS hd i hi (hmemB.1 hb)
    exact hchart J' (hJ'x i hi) B
  · -- A value that no critical centre takes is regular: off `B` and the critical centres, the
    -- pencil map is regular.
    refine (isRegularValue_comp_val_iff B.complOpens).2 fun y hy hyτ ↦ ?_
    have hyB : s₀ k y ≠ 0 := fun h ↦ Finset.mem_complOpens.1 hy (hmemB.2 h)
    by_cases hyA : y ∈ pencilCriticalSet J k (s₀ k)
    · obtain ⟨i, hi, rfl⟩ := hcover y hyA
      exact absurd ((hval i hi hyA).symm.trans hyτ) (hτ i hi hyA)
    · exact (hregk S x c t hS hc hcover hd y hyB hyA).1
  · -- The linear models at the base points.
    obtain ⟨i, hi, rfl⟩ := hzero b (hmemB.1 hb)
    obtain ⟨g, hg, -⟩ := hbasek S x c t hS hd i hi (hmemB.1 hb)
    refine ⟨g, fun z hz hz0 ↦ hg z ?_ hz0⟩
    exact ball_subset_closedBall (ball_subset_ball (by linarith) hz)

end RescaledUnitaryCharts.IsUniformlyTransverseQuotientDel

end SymplecticGeometry

end
