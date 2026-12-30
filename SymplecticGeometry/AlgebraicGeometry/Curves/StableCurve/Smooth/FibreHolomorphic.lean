/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.NodeChart.Family

/-!
# Maps into one fibre of the smooth locus of the universal curve

Let `f` be a map from a manifold `N`, on any real model with corners `I`, to the smooth locus
`curveSmoothLocus L` of the universal curve. Suppose that near `x₀` the map `f` stays in one
fibre of the projection to `Moduli L`, and that its fibre coordinate, the second component of
`fibreCoordChart` for the triple of labels `curveSmoothLocusTriple (f x₀)` of the product chart
at `f x₀`, is differentiable at `x₀`. Read in the product chart at `f x₀`, the map `f` has a
constant first component, so its differential at `x₀` is `w ↦ (0, φ' w)`, with `φ'` the
differential of the fibre coordinate (`mfderiv_curveSmoothLocus_eq_of_eventually_proj_eq`). Such
a differential takes values in the vertical space of the universal curve
(`mfderiv_mem_verticalSpace_of_mfderiv_eq_prod`), on which the complex structure of the fibres is
multiplication by `i` in the second component (`curveSmoothLocusVerticalStructure_apply`). So
when `N` is modelled on `ℂ` and `φ'` commutes with multiplication by `i`, as it does when the
fibre coordinate is holomorphic, the differential of `f` is complex linear for that structure,
and a differentiable `f` is holomorphic at `x₀` for the universal curve in the sense of
`NodalCurveFamily.IsHolomorphicAt` (`isHolomorphicAt_of_mfderiv_eq_prod`).

`Smooth/NormalizationLift.lean` applies these lemmas to the lift of the normalization of a
stable tree, in `mfderiv_normalizationLift_eq` and `isHolomorphicAt_normalizationLift`.

## Main results

* `SymplecticGeometry.StableCurve.mdifferentiableAt_curveSmoothLocus_of_eventually_proj_eq` and
  `SymplecticGeometry.StableCurve.mfderiv_curveSmoothLocus_eq_of_eventually_proj_eq`: a
  continuous map that stays in one fibre near `x₀` and has a differentiable fibre coordinate is
  differentiable at `x₀`, with differential `(0, φ')`.
* `SymplecticGeometry.StableCurve.mfderiv_mem_verticalSpace_of_mfderiv_eq_prod`: a differential
  of the form `(0, D)` is vertical.
* `SymplecticGeometry.StableCurve.isHolomorphicAt_of_mfderiv_eq_prod`: if moreover the map is
  differentiable there and `D` commutes with multiplication by `i`, the map is holomorphic there
  for the universal curve.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D, for the description of the space of stable curves by cross ratios.
-/

public section

open Set Filter Topology

namespace SymplecticGeometry.StableCurve

open TauCeti NodalGluing
open scoped Manifold ContDiff Moduli

variable {L : Type*} [Fintype L] [hL : Fact (3 ≤ Fintype.card L)]
  {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
  {f : N → curveSmoothLocus L} {x₀ : N}

omit [ChartedSpace H N] in
/-- Read in the product chart at `f x₀`, a map that stays near `x₀` in the fibre of `f x₀` has
first component the constant point of the chart of `Moduli L` at `proj (f x₀)`, and second
component its fibre coordinate. -/
private theorem eventuallyEq_extChartAt_comp_of_eventually_proj_eq
    (hp : ∀ᶠ x in 𝓝 x₀, proj hL.out (f x) = proj hL.out (f x₀)) :
    (extChartAt ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
      (f x₀) ∘ f) =ᶠ[𝓝 x₀] fun x ↦
      (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out (f x₀))
        (proj hL.out (f x₀)),
        (fibreCoordChart hL.out (curveSmoothLocusTriple (f x₀)) (f x)).2) := by
  filter_upwards [hp] with x hx
  rw [Function.comp_apply, extChartAt_curveSmoothLocus_apply, curveSmoothLocusChart_apply, hx]

/-- **A map into one fibre with a differentiable fibre coordinate is differentiable.** Let `f`
from a manifold to the smooth locus of the universal curve be continuous at `x₀`, stay near `x₀`
in the fibre of `f x₀`, and have a fibre coordinate in the product chart at `f x₀` that is
differentiable at `x₀`. Then `f` is differentiable at `x₀`. -/
theorem mdifferentiableAt_curveSmoothLocus_of_eventually_proj_eq (hc : ContinuousAt f x₀)
    (hp : ∀ᶠ x in 𝓝 x₀, proj hL.out (f x) = proj hL.out (f x₀))
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun x ↦ (fibreCoordChart hL.out (curveSmoothLocusTriple (f x₀)) (f x)).2) x₀) :
    MDifferentiableAt I ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod
      𝓘(ℝ, ℂ)) f x₀ :=
  mdifferentiableAt_iff_target.2 ⟨hc,
    (mdifferentiableAt_const.prodMk_space hφ).congr_of_eventuallyEq
      (eventuallyEq_extChartAt_comp_of_eventually_proj_eq hp)⟩

/-- **The differential of a map into one fibre.** Under the hypotheses of
`mdifferentiableAt_curveSmoothLocus_of_eventually_proj_eq`, the differential of `f` at `x₀`,
read in the product chart at `f x₀`, is zero on the base and the differential of the fibre
coordinate on the fibre. -/
theorem mfderiv_curveSmoothLocus_eq_of_eventually_proj_eq (hc : ContinuousAt f x₀)
    (hp : ∀ᶠ x in 𝓝 x₀, proj hL.out (f x) = proj hL.out (f x₀))
    (hφ : MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun x ↦ (fibreCoordChart hL.out (curveSmoothLocusTriple (f x₀)) (f x)).2) x₀) :
    mfderiv I ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
      f x₀ =
      (0 : TangentSpace I x₀ →L[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod
        (mfderiv I 𝓘(ℝ, ℂ)
          (fun x ↦ (fibreCoordChart hL.out (curveSmoothLocusTriple (f x₀)) (f x)).2) x₀) := by
  set J := (𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ)
  have h1 := (hasMFDerivAt_extChartAt_self (I := J) (f x₀)).comp x₀
    (mdifferentiableAt_curveSmoothLocus_of_eventually_proj_eq hc hp hφ).hasMFDerivAt
  have h2 := (hasMFDerivAt_const (I := I)
    (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))))
    (chartAt (EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (proj hL.out (f x₀))
      (proj hL.out (f x₀))) x₀).prodMk hφ.hasMFDerivAt
  have hu := hasMFDerivAt_unique h1
    (h2.congr_of_eventuallyEq (eventuallyEq_extChartAt_comp_of_eventually_proj_eq hp))
  -- `ContinuousLinearMap.id` and the tangent spaces act as the identity of the model space.
  exact ContinuousLinearMap.ext fun w ↦ congr($hu w)

/-- **A differential that vanishes on the base is vertical.** If the differential of `f` at `x₀`,
read in the product chart at `f x₀`, is `(0, D)`, then it takes values in the vertical space of
the universal curve, the kernel of the differential of the projection. -/
theorem mfderiv_mem_verticalSpace_of_mfderiv_eq_prod {D : TangentSpace I x₀ →L[ℝ] ℂ}
    (h : mfderiv I ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
      f x₀ = (0 : TangentSpace I x₀ →L[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod D)
    (w : TangentSpace I x₀) :
    mfderiv I ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
      f x₀ w ∈ (nodalCurveFamily L).verticalSpace (f x₀) := by
  rw [nodalCurveFamily_verticalSpace, mem_ker_mfderiv_proj_curveSmoothLocus_iff, h]
  -- The first component of `(0, D) w` is `0` by the definition of `ContinuousLinearMap.prod`;
  -- the tangent spaces in the goal block `ContinuousLinearMap.prod_apply`.
  rfl

omit [TopologicalSpace H] [ChartedSpace H N] in
/-- **A map into one fibre with a complex linear fibre differential is holomorphic.** If `f`, from
a manifold modelled on `ℂ`, is differentiable at `x₀`, and its differential at `x₀`, read in the
product chart at `f x₀`, is `(0, D)` with `D` commuting with multiplication by `i`, then `f` is
holomorphic at `x₀` for the universal curve `nodalCurveFamily L`: its differential takes vertical
values and is complex linear from multiplication by `i` to the complex structure of the fibre
(`curveSmoothLocusVerticalStructure`). -/
theorem isHolomorphicAt_of_mfderiv_eq_prod [ChartedSpace ℂ N] {D : ℂ →L[ℝ] ℂ}
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ)
      ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ)) f x₀)
    (h : mfderiv 𝓘(ℝ, ℂ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
      f x₀ = (0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))).prod D)
    (hD : ∀ w, D (Complex.I • w) = Complex.I • D w) :
    (nodalCurveFamily L).IsHolomorphicAt f x₀ := by
  refine (nodalCurveFamily L).isHolomorphicAt_iff_mfderiv_I_smul.2
    ⟨hd, fun w ↦ mfderiv_mem_verticalSpace_of_mfderiv_eq_prod (I := 𝓘(ℝ, ℂ)) h w, fun w ↦ ?_⟩
  rw [nodalCurveFamily_verticalStructure_apply, curveSmoothLocusVerticalStructure_apply]
  -- The coercion of the vertical vector unfolds to the differential, and the tangent spaces to
  -- `ℂ` and to the model space.
  change mfderiv 𝓘(ℝ, ℂ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
      f x₀ (Complex.I • w) =
    ((0 : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))), Complex.I *
      (mfderiv 𝓘(ℝ, ℂ) ((𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)))).prod 𝓘(ℝ, ℂ))
        f x₀ w : EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6)) × ℂ).2)
  rw [h]
  have h0 : (0 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin (2 * Fintype.card L - 6))) (Complex.I • w) = 0 :=
    zero_apply _
  exact Prod.ext h0 (hD w)

end SymplecticGeometry.StableCurve

end
