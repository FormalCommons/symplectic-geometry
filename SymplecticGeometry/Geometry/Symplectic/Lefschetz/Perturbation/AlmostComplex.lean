/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.RescaledChart.Unitary
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.Rescale
import SymplecticGeometry.LinearAlgebra.Symplectic.Standard.Basic
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Pushforward

/-!
# A compatible structure that is standard in the rescaled charts on disjoint balls

In Donaldson's construction of Lefschetz pencils the almost complex structure `J` is replaced, at
the end, by a structure `J'` compatible with `σ` which, read in the rescaled chart at each base
point and each critical point, is the standard structure `J₀ = stdComplexStructure ι` on a small
ball. This file constructs it.

For rescaled unitary charts `D`, a power `k ≥ k₀`, a finite set `S` of centres and radii
`r < r' ≤ ρ₀ * √k` such that the images of the balls of radius `r'` under the inverses of the
charts at the points of `S` are pairwise disjoint, the theorem
`SymplecticGeometry.RescaledUnitaryCharts.exists_compatible_chartPushforward_eq` gives a smooth
`J'` compatible with `σ`, equal to `J` off these images, whose pushforward along the chart at
each `x ∈ S` is `J₀` on the closed ball of radius `r`.

The proof applies Tau Ceti's relative extension of compatible structures,
`TauCeti.SmoothTwoForm.Compatible.exists_compatible_eqOn`, to the form `2π k σ`, which is
compatible with `J` (`TauCeti.SmoothTwoForm.Compatible.smul`), with background `J`. The local
field, on the union of the open images, is the pushforward of the constant structure
`J₀.constSmooth` along the inverse of the chart at the centre of the image
(`PartialDiffeomorph.pushforwardAt`). It is smooth there by Tau Ceti's
`PartialDiffeomorph.contMDiffOn_pushforwardEndomorphism`, and compatible with `2π k σ` by
`PartialDiffeomorph.compatible_pushforwardAt`, since the chart pulls `stdForm ι` back to
`2π k σ` (`SymplecticGeometry.RescaledUnitaryCharts.eval₂_eq`) and `stdForm ι` is compatible
with `J₀` (`SymplecticGeometry.stdForm_compatible`). The closed set on which the extension is
this field is the union of the images of the closed balls of radius `r`. The construction
follows Tau Ceti's `PartialDiffeomorph.exists_compatible_mfderiv_apply_eq`, for several charts
at once and with a background structure kept off their images.

For `k = 0` the chart pulls `stdForm ι` back to `0`, so `StdSpace ι` is trivial
(`SymplecticGeometry.RescaledUnitaryCharts.subsingleton_stdSpace`) and `J` itself does.

## Main results

* `SymplecticGeometry.RescaledUnitaryCharts.subsingleton_stdSpace`: for rescaled unitary charts
  from the power `0` on, on a nonempty manifold, the model space is trivial.
* `SymplecticGeometry.RescaledUnitaryCharts.exists_compatible_chartPushforward_eq`: a structure
  compatible with `σ`, equal to `J` off disjoint chart balls, that reads as `J₀` in the charts on
  smaller closed balls.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Section 4.1 (relative existence of compatible almost complex structures) and Section 7.4.
-/

public section

open Metric Set TauCeti Bundle
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

/-- For rescaled unitary charts from the power `0` on, the model space `StdSpace ι` is trivial
as soon as `M` has a point: the chart for the power `0` pulls `stdForm ι` back to `0`, and its
derivative at its centre is onto. -/
theorem subsingleton_stdSpace (D : RescaledUnitaryCharts P σ J α ι 0 ρ₀) (x : M) :
    Subsingleton (StdSpace ι) := by
  have hsurj := ((D.chart 0 x).bijective_mvfderiv (by simp) (D.mem_source le_rfl x)).surjective
  refine ⟨fun a b ↦ ?_⟩
  suffices h0 : ∀ a : StdSpace ι, a = 0 by rw [h0 a, h0 b]
  refine fun a ↦ (stdForm ι).eq_of_forall_apply_eq fun c ↦ ?_
  obtain ⟨v, rfl⟩ := hsurj a
  obtain ⟨u, rfl⟩ := hsurj c
  rw [← D.eval₂_eq le_rfl x x (D.mem_source le_rfl x), Nat.cast_zero, mul_zero, zero_mul]
  exact (LinearMap.map_zero₂ _ _).symm

variable [FiniteDimensional ℝ E] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **A compatible structure that is standard in the charts on disjoint balls.** Let `D` be
rescaled unitary charts for `σ` and a compatible `J`, `k ≥ k₀`, `S` a finite set of points and
`r < r' ≤ ρ₀ * √k` radii such that the images of the balls of radius `r'` under the inverses of
the charts `D.chart k x`, `x ∈ S`, are pairwise disjoint. Then there is a smooth almost complex
structure `J'` compatible with `σ` whose pushforward along `D.chart k x`, for every `x ∈ S`, is
the standard structure `J₀` at every point of the closed ball of radius `r`, and which is `J` at
every point outside the images of the balls of radius `r'`. -/
theorem exists_compatible_chartPushforward_eq [T2Space M] [SigmaCompactSpace M]
    (hJ : σ.Compatible J) {k : ℕ} (hk : k₀ ≤ k) (S : Finset M) {r r' : ℝ} (hrr' : r < r')
    (hr' : r' ≤ ρ₀ * √k)
    (hS : (S : Set M).PairwiseDisjoint fun x ↦ (D.chart k x).symm '' ball 0 r') :
    ∃ J' : SmoothAlmostComplexStructure I M, σ.Compatible J' ∧
      (∀ x ∈ S, ∀ z ∈ closedBall (0 : StdSpace ι) r,
        J'.chartPushforward (D.chart k x).toOpenPartialHomeomorph z = stdComplexStructureCLM ι) ∧
      ∀ y ∉ ⋃ x ∈ S, (D.chart k x).symm '' ball 0 r',
        J'.almostComplexStructureAt y = J.almostComplexStructureAt y := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · -- For `k = 0` the model space is trivial, and `J` itself does.
    refine ⟨J, hJ, fun x _ z _ ↦ ?_, fun _ _ ↦ rfl⟩
    obtain rfl := Nat.le_zero.1 hk
    have := D.subsingleton_stdSpace x
    exact ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _
  set J₁ := (stdComplexStructure ι).constSmooth
  set U' : M → Set M := fun x ↦ (D.chart k x).symm '' ball 0 r'
  have hU'o (x : M) : IsOpen (U' x) := D.isOpen_image_symm_ball hk x hr'
  have hU's (x : M) : U' x ⊆ (D.chart k x).symm.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact (D.chart k x).map_target (D.ball_subset_target_of_le hk x hr' hz)
  -- The centre of the image containing a point, when there is one.
  let c : M → M := fun y ↦ if h : ∃ x ∈ S, y ∈ U' x then h.choose else y
  have hc {x : M} (hx : x ∈ S) {y : M} (hy : y ∈ U' x) : c y = x := by
    have h : ∃ x ∈ S, y ∈ U' x := ⟨x, hx, hy⟩
    rw [show c y = h.choose from dite_eq_left h]
    exact hS.elim_set h.choose_spec.1 hx y h.choose_spec.2 hy
  -- The local field: the pushforward of `J₀` along the inverse of the chart at the centre.
  let L : M → M → AlmostComplexStructure E := fun x y ↦
    if hy : y ∈ (D.chart k x).symm.target then (D.chart k x).symm.pushforwardAt J₁ hy
    else J.almostComplexStructureAt y
  have hL {x : M} {y : M} (hy : y ∈ (D.chart k x).symm.target) :
      L x y = (D.chart k x).symm.pushforwardAt J₁ hy := dite_eq_left hy
  set K : M → AlmostComplexStructure E := fun y ↦ L (c y) y
  have hK {x : M} (hx : x ∈ S) {y : M} (hy : y ∈ U' x) :
      K y = (D.chart k x).symm.pushforwardAt J₁ (hU's x hy) := by
    simp only [K]
    rw [hc hx hy]
    exact hL _
  set U := ⋃ x ∈ S, U' x
  set A := ⋃ x ∈ S, (D.chart k x).symm '' closedBall 0 r
  have hcb (x : M) : closedBall (0 : StdSpace ι) r ⊆ (D.chart k x).target :=
    (closedBall_subset_ball hrr').trans (D.ball_subset_target_of_le hk x hr')
  have hAU : A ⊆ U := biUnion_mono subset_rfl fun x _ ↦ image_mono (closedBall_subset_ball hrr')
  have hA : IsClosed A := isClosed_biUnion_finset fun x _ ↦
    ((isCompact_closedBall 0 r).image_of_continuousOn
      ((D.chart k x).symm.contMDiffOn.continuousOn.mono (by simpa using hcb x))).isClosed
  have hπ : 0 < 2 * Real.pi * k := by positivity
  have h₀ := hJ.smul (2 * Real.pi * k) hπ
  -- The local field is compatible with `2π k σ` on `U`.
  have hKc : ∀ y ∈ U, (h₀.isNondegenerate.symplecticFormAt y).Compatible (K y) := by
    intro y hy
    simp only [U, mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    rw [hK hx hyx]
    obtain ⟨z, hz, rfl⟩ := hyx
    have hzt : z ∈ (D.chart k x).target := D.ball_subset_target_of_le hk x hr' hz
    have hJ₁ : (stdForm ι).Compatible (J₁.almostComplexStructureAt z) := by
      rw [AlmostComplexStructure.constSmooth_almostComplexStructureAt]
      exact stdForm_compatible
    exact (D.chart k x).symm.compatible_pushforwardAt J₁ h₀.isNondegenerate (by simpa using hzt)
      hJ₁ fun v w ↦ by
        rw [SmoothForm.eval₂_smul, smul_eq_mul]
        refine (D.eval₂_eq hk x _ ((D.chart k x).map_target hzt) _ _).trans ?_
        have h (u : StdSpace ι) : mvfderiv I (D.chart k x) ((D.chart k x).symm z)
            (mfderiv 𝓘(ℝ, StdSpace ι) I (D.chart k x).symm z u) = u := by
          rw [mvfderiv_apply_eq_mfderiv_apply]
          exact (D.chart k x).mfderiv_apply_mfderiv_symm_apply (by simp) hzt u
        exact congrArg₂ (fun a b ↦ stdForm ι a b) (h v) (h w)
  -- The local field is smooth on `U`.
  have hKs : ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y) y
        (LinearMap.toContinuousLinearMap (K y).toLinearMap)) U := by
    intro y hy
    simp only [U, mem_iUnion] at hy
    obtain ⟨x, hx, hyx⟩ := hy
    refine (ContMDiffOn.contMDiffAt ?_ ((hU'o x).mem_nhds hyx)).contMDiffWithinAt
    refine (((D.chart k x).symm.contMDiffOn_pushforwardEndomorphism J₁).mono
      (hU's x)).congr fun y' hy' ↦ ?_
    rw [hK hx hy', PartialDiffeomorph.pushforwardAt_toLinearMap]
    -- Converting a continuous linear map to a linear map and back gives the original map.
    congr 1
  obtain ⟨J'', hJ'', hJA, hJU, -⟩ := h₀.exists_compatible_eqOn K hKc
    (isOpen_biUnion fun x _ ↦ hU'o x) hA hAU hKs
  refine ⟨J'', ?_, fun x hx z hz ↦ ?_, hJU⟩
  · have h := hJ''.smul (2 * Real.pi * k)⁻¹ (by positivity)
    rwa [smul_smul, inv_mul_cancel₀ hπ.ne', one_smul] at h
  · have hzt := hcb x hz
    have hzs : z ∈ (D.chart k x).symm.source := by simpa using hzt
    have hy : (D.chart k x).symm z ∈ A := mem_biUnion hx (mem_image_of_mem _ hz)
    have hy' : (D.chart k x).symm z ∈ U' x := ⟨z, closedBall_subset_ball hrr' hz, rfl⟩
    have h := hJA _ hy
    rw [hK hx hy'] at h
    refine ContinuousLinearMap.ext fun w ↦ ?_
    rw [SmoothAlmostComplexStructure.chartPushforward_apply,
      PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
      ← SmoothAlmostComplexStructure.almostComplexStructureAt_apply, h,
      PartialDiffeomorph.pushforwardAt_apply]
    refine (congrArg (mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) ((D.chart k x).symm z))
      ((D.chart k x).symm.pushforwardEndomorphism_mfderiv_apply J₁ hzs w)).trans ?_
    refine ((D.chart k x).mfderiv_apply_mfderiv_symm_apply (by simp) hzt _).trans ?_
    rw [AlmostComplexStructure.constSmooth_apply, stdComplexStructureCLM_apply]

end RescaledUnitaryCharts

end SymplecticGeometry

end
