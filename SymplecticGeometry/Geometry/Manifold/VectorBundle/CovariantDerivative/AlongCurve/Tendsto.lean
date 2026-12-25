/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.TotalSpace.MFDeriv

/-!
# Convergence of covariant derivatives along curves in the tangent bundle

A curve `c : ℝ → TM` is a curve `t ↦ (c t).proj` in `M` together with a tangent field
`t ↦ (c t).snd` along it, and Tau Ceti's `CovariantDerivative.alongCurve` differentiates that field
along that curve. This file reads that covariant derivative in one fixed chart of `TM`, and
deduces that it passes to limits of curves in the sense of their `C¹` readings at a point.

The chart formula is Tau Ceti's `CovariantDerivative.symmL_alongCurveInChartWithin`: in the
trivialization of `TM` at a point `y₀` whose base set contains `(c τ).proj`, the covariant
derivative has coordinates `v' + Γ(y)(v, x')`, where `x` and `v` are the two components of the
reading of `c` in the chart of `TM` at a point over `y₀`, and `Γ` is the Christoffel map of the
connection in that trivialization. For a continuous connection, `Γ` is continuous on the base
set (Tau Ceti's `TauCeti.Manifold.contMDiffOn_christoffelMap`), and the inverse of the
trivialization is continuous on its target, so the covariant derivative converges as soon as the
points and the derivatives of the readings in that one chart converge. The convergence proof
follows that of the library's `CovariantDerivative.continuousAt_family_apply`, which treats the
covariant derivative of a family of sections in the same way.

## Main results

* `CovariantDerivative.alongCurve_eq_symmL_extChartAt`: the covariant derivative of a curve in
  `TM` along its base curve, read in the chart of `TM` at any point over whose base set the curve
  passes, for curves over any complete nontrivially normed field.
* `CovariantDerivative.tendsto_alongCurve_of_tendsto_deriv`: if curves `c i` in `TM` and times
  `τ i` are such that `c i (τ i)` tends to `c₀ τ₀` and the derivatives of their readings in the
  chart of `TM` at `c₀ τ₀` tend to that of `c₀`, then their covariant derivatives at `τ i` tend
  to that of `c₀` at `τ₀`, in the tangent bundle.

## References

* [M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992][doCarmo1992], Ch. 2.
-/

public section

open Bundle Filter TauCeti.Manifold
open scoped Manifold Topology

namespace CovariantDerivative

variable {E H M : Type*} [NormedAddCommGroup E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M]

section Chart

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] {I : ModelWithCorners 𝕜 E H} [IsManifold I 2 M]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **The covariant derivative of a curve in `TM`, read in a fixed chart.** Let `c : 𝕜 → TM` be
differentiable at `τ`, and let `X₀ ∈ TM` lie over a point `y₀` whose trivialization has
`(c τ).proj` in its base set. Write `φ` for the chart of `TM` at `X₀` and `D` for the derivative
of `φ ∘ c` at `τ`. Then the covariant derivative at `τ` of the field `t ↦ (c t).snd` along the
curve `t ↦ (c t).proj` is the vector at `(c τ).proj` with coordinates
`D.2 + Γ((c τ).proj)((φ (c τ)).2, D.1)` in the trivialization at `y₀`, `Γ` being the Christoffel
map of `cov` there. -/
theorem alongCurve_eq_symmL_extChartAt {c : 𝕜 → TangentBundle I M} {X₀ : TangentBundle I M}
    {τ : 𝕜} (hc : MDifferentiableAt 𝓘(𝕜) I.tangent c τ)
    (hX : (c τ).proj ∈ (trivializationAt E (TangentSpace I) X₀.proj).baseSet) :
    cov.alongCurve (fun t ↦ (c t).proj) (fun t ↦ (c t).snd) τ =
      (trivializationAt E (TangentSpace I) X₀.proj).symmL 𝕜 (c τ).proj
        ((deriv (extChartAt I.tangent X₀ ∘ c) τ).2 +
          christoffelMap (Module.finBasis 𝕜 E)
            (cov.isCovariantDerivativeOn
              (s := (trivializationAt E (TangentSpace I) X₀.proj).baseSet))
            (c τ).proj (extChartAt I.tangent X₀ (c τ)).2
            (deriv (extChartAt I.tangent X₀ ∘ c) τ).1) := by
  set eB := trivializationAt E (TangentSpace I) X₀.proj
  set φ := extChartAt I.tangent X₀
  have hsrc : c τ ∈ φ.source := by
    simpa [φ, eB, extChartAt_source] using hX
  have hφc : DifferentiableAt 𝕜 (φ ∘ c) τ := hc.differentiableAt_extChartAt_comp hsrc
  have hγ : MDifferentiableAt 𝓘(𝕜) I (fun t ↦ (c t).proj) τ :=
    (mdifferentiableAt_proj (TangentSpace I)).comp _ hc
  have hV : DifferentiableWithinAt 𝕜
      (sectionCoord 𝕜 (F := E) (fun t ↦ (c t).proj) (fun t ↦ (c t).snd) (c τ).proj) Set.univ τ :=
    (mdifferentiableAt_iff_differentiableAt.1 (mdifferentiableAt_sectionCoord (V := TangentSpace I)
      (fun t ↦ (c t).proj) (fun t ↦ (c t).snd) hc
      (FiberBundle.mem_baseSet_trivializationAt' _))).differentiableWithinAt
  -- The two components of the reading of `c` in `φ`.
  have hfst : (extChartAt I X₀.proj ∘ fun t ↦ (c t).proj) = fun t ↦ (φ (c t)).1 := by
    funext t
    simp [φ]
  have hsnd : sectionCoord 𝕜 (F := E) (fun t ↦ (c t).proj) (fun t ↦ (c t).snd) X₀.proj =ᶠ[𝓝 τ]
      fun t ↦ (φ (c t)).2 := by
    filter_upwards [((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp
      hc.continuousAt).preimage_mem_nhds (eB.open_baseSet.mem_nhds hX)] with t ht
    rw [sectionCoord_apply, extChartAt_totalSpace_apply_snd]
    exact (eB.continuousLinearMapAt_apply_of_mem (R := 𝕜) ht _)
  have hD₁ : deriv (extChartAt I X₀.proj ∘ fun t ↦ (c t).proj) τ = (deriv (φ ∘ c) τ).1 := by
    rw [hfst]
    exact ((ContinuousLinearMap.fst 𝕜 E E).hasFDerivAt.comp_hasDerivAt τ hφc.hasDerivAt).deriv
  have hD₂ : deriv (sectionCoord 𝕜 (F := E) (fun t ↦ (c t).proj) (fun t ↦ (c t).snd) X₀.proj) τ =
      (deriv (φ ∘ c) τ).2 := by
    rw [hsnd.deriv_eq]
    exact ((ContinuousLinearMap.snd 𝕜 E E).hasFDerivAt.comp_hasDerivAt τ hφc.hasDerivAt).deriv
  rw [← alongCurveWithin_univ, ← symmL_alongCurveInChartWithin cov _ _ hX hγ.mdifferentiableWithinAt
    hV, alongCurveInChartWithin_apply, derivWithin_univ, derivWithin_univ, hD₂, hsnd.eq_of_nhds,
    ← hD₁]

end Chart

section Tendsto

open scoped ContDiff

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
  [IsManifold I ∞ M] (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

/-- **Covariant derivatives along converging curves in `TM`.** Let `cov` be a continuous
connection on `TM`, and let `c i : ℝ → TM` be curves and `τ i` times, indexed along a filter `l`,
and `c₀` a curve and `τ₀` a time, such that `c i` is differentiable at `τ i` eventually along `l`
and `c₀` at `τ₀`. Read the curves in the chart `φ` of `TM` at `c₀ τ₀`. If `c i (τ i)` tends to
`c₀ τ₀` and the derivative of `φ ∘ c i` at `τ i` tends to that of `φ ∘ c₀` at `τ₀`, then the
covariant derivative at `τ i` of the field `t ↦ (c i t).snd` along `t ↦ (c i t).proj` tends to
that of `c₀` at `τ₀`, in the tangent bundle. -/
theorem tendsto_alongCurve_of_tendsto_deriv [T2Space M] [ContMDiffCovariantDerivative cov 0]
    {ι : Type*}
    {l : Filter ι} {c : ι → ℝ → TangentBundle I M} {τ : ι → ℝ} {c₀ : ℝ → TangentBundle I M}
    {τ₀ : ℝ} (hc : ∀ᶠ i in l, MDifferentiableAt 𝓘(ℝ) I.tangent (c i) (τ i))
    (hc₀ : MDifferentiableAt 𝓘(ℝ) I.tangent c₀ τ₀)
    (hval : Tendsto (fun i ↦ c i (τ i)) l (𝓝 (c₀ τ₀)))
    (hder : Tendsto (fun i ↦ deriv (extChartAt I.tangent (c₀ τ₀) ∘ c i) (τ i)) l
      (𝓝 (deriv (extChartAt I.tangent (c₀ τ₀) ∘ c₀) τ₀))) :
    Tendsto (fun i ↦ (⟨(c i (τ i)).proj,
        cov.alongCurve (fun t ↦ (c i t).proj) (fun t ↦ (c i t).snd) (τ i)⟩ : TangentBundle I M)) l
      (𝓝 ⟨(c₀ τ₀).proj, cov.alongCurve (fun t ↦ (c₀ t).proj) (fun t ↦ (c₀ t).snd) τ₀⟩) := by
  set X₀ := c₀ τ₀
  set eB := trivializationAt E (TangentSpace I) X₀.proj
  set φ := extChartAt I.tangent X₀
  have hcov : IsCovariantDerivativeOn E cov eB.baseSet := cov.isCovariantDerivativeOn
  have h₀ : X₀.proj ∈ eB.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hproj : Tendsto (fun i ↦ (c i (τ i)).proj) l (𝓝 X₀.proj) :=
    ((FiberBundle.continuous_proj E (TangentSpace I)).tendsto _).comp hval
  have hbase : ∀ᶠ i in l, (c i (τ i)).proj ∈ eB.baseSet :=
    hproj.eventually (eB.open_baseSet.mem_nhds h₀)
  -- The Christoffel map in the trivialization at `X₀.proj` is continuous there.
  have hΓ : ContinuousAt (christoffelMap (Module.finBasis ℝ E) hcov) X₀.proj := by
    have : ContMDiffCovariantDerivativeOn E 0 cov.toFun eB.baseSet :=
      cov.contMDiffCovariantDerivativeOn_of_isOpen eB.open_baseSet
    have : ContMDiffVectorBundle (0 + 1) E (TangentSpace I : M → Type _) I := by
      rw [zero_add]; infer_instance
    exact (contMDiffOn_christoffelMap (Module.finBasis ℝ E) hcov (n := 0)).continuousOn
      |>.continuousAt (eB.open_baseSet.mem_nhds h₀)
  -- The coordinates of the covariant derivatives converge.
  have hφ : Tendsto (fun i ↦ φ (c i (τ i))) l (𝓝 (φ X₀)) :=
    (continuousAt_extChartAt X₀).tendsto.comp hval
  have hA : Tendsto (fun i ↦ (deriv (φ ∘ c i) (τ i)).2 +
      christoffelMap (Module.finBasis ℝ E) hcov (c i (τ i)).proj (φ (c i (τ i))).2
        (deriv (φ ∘ c i) (τ i)).1) l
      (𝓝 ((deriv (φ ∘ c₀) τ₀).2 + christoffelMap (Module.finBasis ℝ E) hcov X₀.proj (φ X₀).2
        (deriv (φ ∘ c₀) τ₀).1)) :=
    hder.snd_nhds.add ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
      (((isBoundedBilinearMap_apply.continuous.tendsto _).comp
        ((hΓ.tendsto.comp hproj).prodMk_nhds hφ.snd_nhds)).prodMk_nhds hder.fst_nhds))
  rw [alongCurve_eq_symmL_extChartAt cov hc₀ h₀, eB.symmL_apply h₀]
  refine ((eB.continuousOn_symm.continuousAt (prod_mem_nhds (eB.open_baseSet.mem_nhds h₀)
    univ_mem)).tendsto.comp (hproj.prodMk_nhds hA)).congr' ?_
  filter_upwards [hc, hbase] with i hi hb
  rw [Function.comp_apply, alongCurve_eq_symmL_extChartAt cov hi hb, eB.symmL_apply hb]

end Tendsto

end CovariantDerivative

end
