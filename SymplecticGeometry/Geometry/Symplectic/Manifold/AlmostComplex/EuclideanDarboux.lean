/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Symplectic.Manifold.Darboux
import SymplecticGeometry.LinearAlgebra.Symplectic.Compatible
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Polar
import TauCeti.Geometry.Symplectic.Manifold.Darboux

/-!
# Compatible almost complex structures that are Euclidean in Darboux charts

Let `σ` be a symplectic form on a Hausdorff σ-compact boundaryless manifold `M` modelled on a
finite-dimensional space `E`, let `W` be a real inner product space of the dimension of `E`, and
let `S` be a finite set of points of `M`. This file shows that there is a smooth almost complex
structure `J` compatible with `σ` such that every point `x ∈ S` is the centre of a Darboux chart
`χ : M → W` in which the metric `g_J(u, v) = σ(u, J v)` of the pair is the inner product of `W`:
`g_J(u, v) = ⟪dχ u, dχ v⟫` on the source of `χ`.

The proof takes at each point of `S` a Darboux chart of Tau Ceti's
`TauCeti.SmoothTwoForm.IsSymplectic.exists_compatibleDarbouxChart`, which comes with a constant
almost complex structure `J₀` on `W` whose metric for the constant form is the inner product,
restricts these charts to pairwise disjoint neighbourhoods of the points, and glues the
pushforwards of the constant structures `J₀` along their inverses to a background compatible
structure (Tau Ceti's `TauCeti.SmoothTwoForm.IsNondegenerate.exists_compatible`) with the
library's `PartialDiffeomorph.exists_compatible_eq_pushforwardAt`. On a small ball around the
centre of each chart the glued structure is the pushforward of `J₀`, so there its metric is the
inner product of `W` read in the chart.

## Main results

* `TauCeti.SmoothTwoForm.IsSymplectic.exists_compatible_metric_eq_inner_darbouxChart`: the
  existence theorem above.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Sections 3.2 and 4.1.
-/

public section

open Set Bundle
open scoped ContDiff Manifold Topology RealInnerProductSpace

namespace TauCeti

namespace SmoothTwoForm

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- **A compatible almost complex structure that is Euclidean in Darboux charts at finitely many
points.** Let `σ` be a symplectic form on a Hausdorff σ-compact boundaryless manifold `M`
modelled on a finite-dimensional space, `W` a finite-dimensional real inner product space of the
dimension of the model, and `S` a finite set of points of `M`. Then there is a smooth almost
complex structure `J` compatible with `σ` such that every `x ∈ S` lies in the source of a smooth
partial diffeomorphism `χ : M → W` with `χ x = 0` which pulls a constant symplectic form on `W`
back to `σ` on its source, and on whose source the metric `σ(·, J ·)` of the pair, installed as
`TauCeti.SmoothTwoForm.Compatible.riemannianBundle`, is the inner product of `W` read through
the derivative of `χ`: `⟪u, v⟫ = ⟪dχ u, dχ v⟫`. -/
theorem IsSymplectic.exists_compatible_metric_eq_inner_darbouxChart [T2Space M]
    [SigmaCompactSpace M] [BoundarylessManifold I M] {σ : SmoothTwoForm I M}
    (hσ : σ.IsSymplectic) (hW : Module.finrank ℝ W = Module.finrank ℝ E) (S : Finset M) :
    ∃ (J : SmoothAlmostComplexStructure I M) (hJ : σ.Compatible J), ∀ x ∈ S,
      ∃ (χ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) (form₀ : SymplecticForm W),
        x ∈ χ.source ∧ χ x = 0 ∧
        (∀ y ∈ χ.source, ∀ u v : TangentSpace I y,
          σ.eval₂ y u v = form₀ (mvfderiv I χ y u) (mvfderiv I χ y v)) ∧
        ∀ y ∈ χ.source, ∀ u v : TangentSpace I y,
          letI := hJ.riemannianBundle
          ⟪u, v⟫ = ⟪mvfderiv I χ y u, mvfderiv I χ y v⟫ := by
  classical
  -- Darboux charts whose constant data have the inner product of `W` as metric.
  choose χ₁ form₀ J₀ hJ₀ hx₁ h0₁ hχ₁ using
    fun x : M ↦ hσ.exists_compatibleDarbouxChart (W := W) hW x
  -- Pairwise disjoint open neighbourhoods of the points of `S`.
  obtain ⟨U, hU, hUd⟩ := S.finite_toSet.t2_separation
  let ψ : M → PartialDiffeomorph I 𝓘(ℝ, W) M W ∞ := fun x ↦ (χ₁ x).restrOpen (U x) (hU x).2
  have hψs (x : M) : (ψ x).source = (χ₁ x).source ∩ U x := (χ₁ x).restrOpen_source _
  have hψc (x : M) : ⇑(ψ x) = χ₁ x := (χ₁ x).coe_restrOpen _
  have hψ (x : M) : ∀ y ∈ (ψ x).source, ∀ u v : TangentSpace I y,
      σ.eval₂ y u v = form₀ x (mvfderiv I (ψ x) y u) (mvfderiv I (ψ x) y v) :=
    restrOpen_darbouxChart (hU x).2 fun y hy ↦ hχ₁ x y hy.1
  have hxψ (x : M) : x ∈ (ψ x).source := by rw [hψs]; exact ⟨hx₁ x, (hU x).1⟩
  have h0ψ (x : M) : ψ x x = 0 := by rw [hψc]; exact h0₁ x
  -- A closed ball around `0` inside the target of each restricted chart.
  have hr (x : M) : ∃ r > 0, Metric.closedBall (0 : W) r ⊆ (ψ x).target :=
    Metric.nhds_basis_closedBall.mem_iff.1
      ((ψ x).open_target.mem_nhds (h0ψ x ▸ (ψ x).map_source (hxψ x)))
  choose r hr0 hrt using hr
  obtain ⟨J₁, hJ₁⟩ := hσ.isNondegenerate.exists_compatible
  obtain ⟨J, hJ, hJK, -⟩ := PartialDiffeomorph.exists_compatible_eq_pushforwardAt hJ₁ S
    (fun x ↦ (ψ x).symm) (fun x ↦ (J₀ x).constSmooth) (W := fun x ↦ (ψ x).target)
    (K := fun x ↦ Metric.closedBall 0 (r x)) (fun x _ ↦ (ψ x).open_target)
    (fun x _ ↦ by simp)
    (by
      refine hUd.mono fun x ↦ image_subset_iff.2 fun p hp ↦ ?_
      exact ((hψs x).le ((ψ x).map_target hp)).2)
    (fun x _ ↦ form₀ x)
    (fun x _ p _ ↦ by
      rw [AlmostComplexStructure.constSmooth_almostComplexStructureAt]
      exact SymplecticForm.compatible_of_apply_apply_eq_inner (hJ₀ x))
    (fun x _ p hp v w ↦ by
      have hp' : (ψ x).symm p ∈ (ψ x).source := (ψ x).map_target hp
      exact (hψ x _ hp' _ _).trans (congrArg₂ (form₀ x)
        ((ψ x).mvfderiv_apply_mfderiv_symm_apply (by simp) hp v)
        ((ψ x).mvfderiv_apply_mfderiv_symm_apply (by simp) hp w)))
    (fun x _ ↦ isCompact_closedBall 0 (r x)) (fun x _ ↦ hrt x)
  refine ⟨J, hJ, fun x hx ↦ ?_⟩
  -- The chart: `ψ x` restricted to the preimage of the open ball of radius `r x`.
  have hs : (ψ x).source ∩ ψ x ⁻¹' Metric.ball 0 (r x) ∈ 𝓝 x :=
    ((ψ x).contMDiffOn.continuousOn.isOpen_inter_preimage (ψ x).open_source
      Metric.isOpen_ball).mem_nhds
      ⟨hxψ x, by simp [h0ψ x, hr0 x]⟩
  obtain ⟨χ, hxχ, hχs, hχc, hχ⟩ := exists_darbouxChart_source_subset (hψ x) (hxψ x) hs
  refine ⟨χ, form₀ x, hxχ, by rw [hχc]; exact h0ψ x, hχ, fun y hy u v ↦ ?_⟩
  obtain ⟨hyψ, hyr⟩ := hχs hy
  have hy' : (ψ x).symm (ψ x y) ∈ (ψ x).symm.target :=
    (ψ x).map_target ((ψ x).map_source hyψ)
  have hJy := hJK x hx _ hy' ⟨ψ x y, Metric.ball_subset_closedBall hyr, rfl⟩
  have hpush := J.chartPushforward_eq_of_almostComplexStructureAt_eq (ψ x) (J₀ x).constSmooth
    ((ψ x).map_source hyψ) hJy
  have hJv : mvfderiv I (ψ x) y (J y v) = J₀ x (mvfderiv I (ψ x) y v) := by
    rw [← J.chartPushforward_apply_mvfderiv (ψ x) hyψ v, hpush]
    exact AlmostComplexStructure.constSmooth_apply _ _ _
  rw [hχc, hJ.inner_eq_eval₂ y u v, hψ x y hyψ, hJv]
  exact hJ₀ x _ _

end SmoothTwoForm

end TauCeti

end
