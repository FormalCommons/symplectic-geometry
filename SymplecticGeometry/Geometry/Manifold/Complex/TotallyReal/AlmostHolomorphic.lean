/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.VectorBundle.Riemannian
public import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Basic
public import TauCeti.LinearAlgebra.TotallyReal.Basic

import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.ImaginaryCoordinate
import SymplecticGeometry.Analysis.Complex.TaylorExtension
import SymplecticGeometry.Analysis.Complex.Wirtinger.Comp
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.AlmostHolomorphic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Stability
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart

/-!
# Almost holomorphic extensions along a totally real map

For a finite type `ι'`, write a point `z` of `EuclideanSpace ℂ ι'` as `x + i y`, with `x` and
`y` the two components of Tau Ceti's `TauCeti.complexEuclideanEquivRealProd ι' z`, and call `z`
real when `y = 0`. This file compares a nonnegative function on a manifold, pulled back to
`EuclideanSpace ℂ ι'`, with the square of the imaginary coordinate near the real points where it
vanishes, and builds an almost holomorphic complexification of a map `ψ : ℝⁿ → ℂⁿ` whose
derivative at a point has a maximal totally real image, with an almost holomorphic extension
through it of a function on `ℝⁿ`. The Euclidean bounds that the comparison rests on are
in `SymplecticGeometry/Analysis/Calculus/IteratedFDeriv/ImaginaryCoordinate.lean`.
It also reads a bound on `∂̄` by a power of such a function on a complex manifold, through a map
into a chart, as a bound by a power of the imaginary coordinate.

## Main results

* `SymplecticGeometry.exists_almostHolomorphic_complexification_openPartialHomeomorph`: for
  `ψ : ℝⁿ → ℂⁿ` smooth near `x₀`, with the complex-linear extension of `dψ x₀` invertible, a
  smooth `Ψ : ℂⁿ → ℂⁿ` equal to `ψ` at the real points near `x₀ + i 0`, with `∂̄ Ψ` at
  `x + i y` of size `O(‖y‖ ^ N)`, together with its local inverse: an open partial
  homeomorphism `P` with `⇑P = Ψ`, `P.symm` smooth, and `dP.symm` bounded at the points
  `Ψ (x + i y)`. The map `Ψ` is the truncated Taylor extension
  `SymplecticGeometry.taylorExtension N` of a globally smooth map that agrees with `ψ` near `x₀`
  (`SymplecticGeometry.exists_contDiff_eqOn_ball_norm_conjWirtingerDeriv_taylorExtension_le`,
  which also bounds its `∂̄`), `P` comes from Tau Ceti's
  `TauCeti.ContDiffOn.exists_openPartialHomeomorph`, and `dP.symm` is bounded near
  `Ψ (x₀ + i 0)` by continuity.
* `SymplecticGeometry.exists_almostHolomorphic_extension_comp_symm`: for such a `P` and
  `f : ℝⁿ → ℂ` smooth near `x₀`, a map `Q` smooth on the target of `P` with
  `Q (P (x + i 0)) = f x` near `x₀` and `∂̄ Q` at `P (x + i y)` of size `O(‖y‖ ^ N)`. The
  map `Q` is the Taylor extension of `f` composed with `P.symm`; its conjugate Wirtinger
  derivative is bounded by `OpenPartialHomeomorph.norm_conjWirtingerDeriv_comp_symm_le`, with
  the derivative of `Q` kept bounded near `P (x₀ + i 0)` by continuity. The construction is
  that of `SymplecticGeometry.exists_localInverse_comp_taylorExtension`, with the inverse taken
  of the Taylor extension and not of the map extended.
* `SymplecticGeometry.exists_almostHolomorphic_complexification`: the two results above
  together, for `ψ` and `f` smooth near `x₀`: `Ψ` as above and `Q` smooth near the image
  of `Ψ` with `Q ∘ ψ = f` near `x₀`, such that `∂̄ Ψ` at `x + i y` and `∂̄ Q` at
  `Ψ (x + i y)` are `O(‖y‖ ^ N)`.
* `SymplecticGeometry.exists_mul_norm_sq_le_comp_of_criticalHessian_pos`: a lower bound
  `c * ‖y‖ ^ 2 ≤ ρ₀ (Ψ (x + i y))`, with `c > 0`, where `Ψ : EuclideanSpace ℂ ι' → M` is `C²`
  at a real point `z₀`, and `ρ₀ : M → ℝ` is `C²` at `Ψ z₀` and nonnegative near it, with
  `ρ₀ ∘ Ψ` zero at the real points near `z₀`. Its hypothesis is on `M`: the critical Hessian of
  `ρ₀` at `Ψ z₀` is positive off a subspace `L` (in the application, the tangent image of a
  totally real map), and the injective derivative `dΨ` maps the real vectors onto a space
  containing `L`. The point `Ψ z₀` is a local minimum, hence a critical point, of `ρ₀`, so the
  second derivative of `ρ₀ ∘ Ψ` at `z₀` is the critical Hessian of `ρ₀` on the image vectors
  (Tau Ceti's `TauCeti.criticalHessian_comp_apply`), and `dΨ` sends no nonzero imaginary vector
  into `L`. The Euclidean bound it reduces to is
  `SymplecticGeometry.exists_mul_norm_sq_le_of_nonneg_of_eq_zero`.
* `SymplecticGeometry.exists_norm_conjWirtingerDeriv_comp_le_of_dbarFunction_le`: on a complex
  manifold with a continuous Riemannian metric `g`, a bound
  `‖∂̄ D (v)‖ ^ 2 ≤ C * ρ₀ ^ k * g(v, v)` near `p` read through a map `Ψ : ℂⁿ → E` into the
  extended chart `χ` at `p`, `C²` at a real point `z₀` where it meets `χ p`, with
  `ρ₀ ∘ χ.symm ∘ Ψ` zero at the real points and `∂̄ Ψ = O(‖y‖ ^ N)`: for `k ≤ N`,
  `∂̄ (D ∘ χ.symm ∘ Ψ) = O(‖y‖ ^ k)` near `z₀`. The square of `‖∂̄ (D ∘ χ.symm)‖` is
  `O(ρ₀ ^ k)` near `χ p`, by the chart reading in `Complex/Dbar/Basic.lean`,
  `exists_norm_conjWirtingerDeriv_comp_extChartAt_symm_sq_le_of_dbarFunction_le`,
  and `ρ₀ ∘ χ.symm ∘ Ψ ≤ A ‖y‖ ^ 2`, by
  `SymplecticGeometry.exists_le_mul_norm_sq_of_nonneg_of_eq_zero`; the weighted bound
  `TauCeti.exists_norm_conjWirtingerDeriv_comp_le_of_norm_conjWirtingerDeriv_le`, with the
  weight `‖y‖`, then applies to `D ∘ χ.symm` and `Ψ`.
* `ContMDiffOn.exists_almostHolomorphic_complexification_chartAt`: the first and fourth
  results above, carried to a complex manifold `M` with a continuous Riemannian metric `g`.
  For `φ : ℝⁿ → M` smooth near `x₀` with maximal totally real tangent image at `x₀`, and
  `ρ₀ ≥ 0` vanishing along `φ` with critical Hessian at `φ x₀` positive off the tangent image
  of `φ`, the map `φ` is read in the holomorphic chart `e` at `φ x₀` followed by a complex-linear
  isomorphism `L : E ≃ ℂⁿ`, where its total reality makes the complex-linear extension of its
  derivative invertible (`MDifferentiableAt.isInvertible_complexExtension_fderiv_chart_comp`).
  The Euclidean result then gives `Ψ` and its local inverse `P.symm`, with
  `e⁻¹ (L⁻¹ (Ψ (x + i 0))) = φ x` near `x₀`. The local inverse read on `M` is
  `G = P.symm ∘ L ∘ e`, with `Ψ ∘ G = L ∘ e` near `φ x₀`; the bound on `dP.symm` makes `g`
  control its derivative (`exists_eventually_norm_mvfderiv_comp_extChartAt_sq_le_of_norm_fderiv_le`,
  in the namespace `Bundle.ContinuousRiemannianMetric`). The lower
  bound above, applied to the complexification read back in `M`, then gives
  `‖y‖ ^ 2 ≤ c * ρ₀ x` at `G x = x' + i y`, for `x` near `φ x₀`.
* `ContMDiffOn.exists_almostHolomorphic_extension_of_mem`: in that setting, there is
  `F : M → ℂ`, smooth near `φ x₀`, with `F ∘ φ = f` near `x₀` and
  `‖∂̄ F x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g x v v` near `φ x₀`, `∂̄` being Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction`. With `N = k + 1` in the previous result,
  `F = Q ∘ L ∘ e`, for the extension `Q` of `f` through `P.symm` given by
  `SymplecticGeometry.exists_almostHolomorphic_extension_comp_symm`. Its `∂̄` is that of `Q`
  composed with the derivative of the holomorphic chart
  (`SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_apply_of_mdifferentiableAt`),
  the imaginary coordinate is controlled by `ρ₀`, and `g` controls the chart derivative near
  `φ x₀` (`Bundle.ContinuousRiemannianMetric.exists_pos_eventually_norm_mvfderiv_extChartAt_sq_le`).
* `ContMDiffOn.exists_norm_sq_le_mul_pow_of_dbarFunction_le`: in the same setting, a map
  `D : M → F`, `C^(k + 1)` at `φ x₀`, zero along `φ` near `x₀` and with
  `‖∂̄ D x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g x v v` near `φ x₀` (such as the difference of two of the
  extensions above), satisfies `‖D x‖ ^ 2 ≤ C' * ρ₀ x ^ (k + 1)` and
  `‖dD x v‖ ^ 2 ≤ C' * ρ₀ x ^ k * g x v v` near `φ x₀`. With `Ψ` the complexification of `φ`
  read in the chart (`∂̄ (L⁻¹ ∘ Ψ) = O(‖y‖ ^ (k + 1))`), the bound on `∂̄ D` becomes
  `∂̄ (D ∘ e⁻¹ ∘ L⁻¹ ∘ Ψ) = O(‖y‖ ^ k)` by the `∂̄` bound through a complexification above, so
  `SymplecticGeometry.exists_norm_iteratedFDeriv_le_of_norm_conjWirtingerDeriv_le` makes
  `D ∘ e⁻¹ ∘ L⁻¹ ∘ Ψ` and its derivative `O(‖y‖ ^ (k + 1))` and `O(‖y‖ ^ k)`, as in the
  pairwise step of `SymplecticGeometry.exists_modelChart`. The bound `‖y‖ ^ 2 ≤ c ρ₀` at `G x`
  turns these into bounds by `ρ₀`, and the derivative of `D = (D ∘ e⁻¹ ∘ L⁻¹ ∘ Ψ) ∘ G` is read
  back through the bound on that of `G`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

namespace SymplecticGeometry

open TauCeti Topology
open scoped ContDiff Manifold

variable {ι' : Type*} [Fintype ι']

open Metric Set in
/-- **An almost holomorphic complexification of a totally real map, with its local inverse.** Let
`ψ : ℝⁿ → ℂⁿ` be smooth on an open set `U ∋ x₀`, suppose that the complex-linear extension of the
derivative of `ψ` at `x₀` is invertible, and let `1 ≤ N`. Write `z₀ = x₀ + i 0`. Then there are an
open `S ∋ z₀`, a smooth map `Ψ : ℂⁿ → ℂⁿ` with `Ψ (x + i 0) = ψ x` at the real points of `S`,
whose real derivative at `z₀` is that complex-linear extension, an open partial homeomorphism `P`
with `⇑P = Ψ`, `S ⊆ P.source` and `P.symm` smooth on `P.target`, and a constant `C` such that, for
`z = x + i y ∈ S`, the derivative of `P.symm` at `Ψ z` has norm at most `C` and the conjugate
Wirtinger derivative of `Ψ` at `z` has norm at most `C * ‖y‖ ^ N`. -/
theorem exists_almostHolomorphic_complexification_openPartialHomeomorph {N : ℕ} (hN : 1 ≤ N)
    {ψ : EuclideanSpace ℝ ι' → EuclideanSpace ℂ ι'} {U : Set (EuclideanSpace ℝ ι')}
    (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U) {x₀ : EuclideanSpace ℝ ι'} (hx₀ : x₀ ∈ U)
    (hinv : (ContinuousLinearMap.complexExtension ι' _ (fderiv ℝ ψ x₀)).IsInvertible) :
    ∃ S, IsOpen S ∧ (complexEuclideanEquivRealProd ι').symm (x₀, 0) ∈ S ∧
    ∃ Ψ : EuclideanSpace ℂ ι' → EuclideanSpace ℂ ι', ContDiff ℝ ∞ Ψ ∧
      fderiv ℝ Ψ ((complexEuclideanEquivRealProd ι').symm (x₀, 0)) =
        ContinuousLinearMap.complexExtension ι' _ (fderiv ℝ ψ x₀) ∧
      (fderiv ℝ Ψ ((complexEuclideanEquivRealProd ι').symm (x₀, 0))).IsInvertible ∧
      (∀ z ∈ S, (complexEuclideanEquivRealProd ι' z).2 = 0 →
        Ψ z = ψ (complexEuclideanEquivRealProd ι' z).1) ∧
    ∃ P : OpenPartialHomeomorph (EuclideanSpace ℂ ι') (EuclideanSpace ℂ ι'), ⇑P = Ψ ∧
      S ⊆ P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
    ∃ C, ∀ z ∈ S, ‖fderiv ℝ P.symm (Ψ z)‖ ≤ C ∧
      ‖conjWirtingerDeriv Ψ z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N := by
  set e := complexEuclideanEquivRealProd ι'
  set z₀ := e.symm (x₀, 0)
  -- A globally smooth map `ψ'` that agrees with `ψ` on a ball around `x₀`, with a bound
  -- `C₁ * ‖y‖ ^ N` on `∂̄` of its Taylor extension `Ψ` over it.
  obtain ⟨ψ', δ, C₁, hδ, hψ', hψψ', hC₁⟩ :=
    exists_contDiff_eqOn_ball_norm_conjWirtingerDeriv_taylorExtension_le (N := N) hU hψ hx₀
  set Ψ := taylorExtension N ψ'
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_infty_taylorExtension hψ'
  have hψN : ContDiff ℝ (N + 1) ψ' := hψ'.of_le (mod_cast le_top)
  have hψψ'x₀ : ψ' =ᶠ[𝓝 x₀] ψ :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hδ)) hψψ'
  have hdΨ : fderiv ℝ Ψ z₀ = ContinuousLinearMap.complexExtension ι' _ (fderiv ℝ ψ x₀) := by
    rw [fderiv_taylorExtension_ofReal hN hψN, hψψ'x₀.fderiv_eq]
  -- `P`: the local homeomorphism of the inverse function theorem, `P.symm` the local inverse.
  obtain ⟨A, hA⟩ := hinv
  obtain ⟨P, hP, hz₀P, -, hPc⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    hΨ.contDiffOn isOpen_univ (mem_univ z₀) (by simp) (hA.trans hdΨ.symm)
  have hdPs : ContinuousOn (fderiv ℝ P.symm) P.target :=
    hPc.continuousOn_fderiv_of_isOpen P.open_target (by simp)
  have hΨz₀ : Ψ z₀ ∈ P.target := hP ▸ P.map_source hz₀P
  -- `S`: an open set around `z₀`, in `P.source` and over the ball, on which the derivative of
  -- `P.symm` at `Ψ z` stays below `K`.
  set K := ‖fderiv ℝ P.symm (Ψ z₀)‖ + 1
  have hball : ∀ᶠ z in 𝓝 z₀, (e z).1 ∈ ball x₀ δ :=
    (e.continuous.fst.tendsto' z₀ x₀ (by simp [z₀])).eventually (ball_mem_nhds x₀ hδ)
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ P.source ∧ (e z).1 ∈ ball x₀ δ ∧ ‖fderiv ℝ P.symm (Ψ z)‖ < K :=
    (P.open_source.eventually_mem hz₀P).and (hball.and
      (((hdPs.continuousAt (P.open_target.mem_nhds hΨz₀)).comp
        hΨ.continuous.continuousAt).norm.eventually (gt_mem_nhds (lt_add_one _))))
  obtain ⟨S, hSs, hSo, hz₀S⟩ := _root_.mem_nhds_iff.1 hev
  refine ⟨S, hSo, hz₀S, Ψ, hΨ, hdΨ, hdΨ ▸ ⟨A, hA⟩, fun z hz hz0 ↦ ?_, P, hP,
    fun z hz ↦ (hSs hz).1, hPc, max K C₁, fun z hz ↦ ⟨(hSs hz).2.2.le.trans (le_max_left _ _),
      (hC₁ z (hSs hz).2.1).1.trans (by gcongr; exact le_max_right _ _)⟩⟩
  -- At the real points, `Ψ` is `ψ' = ψ`.
  calc Ψ z = Ψ (e.symm ((e z).1, 0)) := by
        rw [complexEuclideanEquivRealProd_symm_fst_zero_of_snd_eq_zero hz0]
    _ = ψ (e z).1 := (taylorExtension_ofReal N ψ' _).trans (hψψ' (hSs hz).2.1)

open Metric Set in
/-- **An almost holomorphic extension through a local inverse.** Let `P` be an open partial
homeomorphism of `ℂⁿ` with `P.symm` smooth on `P.target`, and let `S ⊆ P.source` be open, with `P`
differentiable on `S`, and constants `K` and `C` such that `‖dP.symm (P z)‖ ≤ K` and
`‖∂̄ P z‖ ≤ C * ‖y‖ ^ N` for `z = x + i y ∈ S`. Let `f : ℝⁿ → ℂ` be smooth on an open set `U ∋ x₀`,
with `z₀ = x₀ + i 0 ∈ S`. Then there are an open `S' ⊆ S` containing `z₀`, a map `Q : ℂⁿ → ℂ`
smooth on `P.target` with `Q (P (x + i 0)) = f x` for `x` near `x₀`, and a constant `C'` with
`‖∂̄ Q (P z)‖ ≤ C' * ‖y‖ ^ N` for `z = x + i y ∈ S'`. The map `Q` is the Taylor extension of a
smooth map that agrees with `f` near `x₀`, composed with `P.symm`. -/
theorem exists_almostHolomorphic_extension_comp_symm {N : ℕ}
    (P : OpenPartialHomeomorph (EuclideanSpace ℂ ι') (EuclideanSpace ℂ ι'))
    (hPs : ContDiffOn ℝ ∞ P.symm P.target) {S : Set (EuclideanSpace ℂ ι')} (hSo : IsOpen S)
    (hSP : S ⊆ P.source) (hPd : DifferentiableOn ℝ P S) {K C : ℝ}
    (hK : ∀ z ∈ S, ‖fderiv ℝ P.symm (P z)‖ ≤ K)
    (hC : ∀ z ∈ S, ‖conjWirtingerDeriv P z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N)
    {f : EuclideanSpace ℝ ι' → ℂ} {U : Set (EuclideanSpace ℝ ι')} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x₀ : EuclideanSpace ℝ ι'} (hx₀ : x₀ ∈ U)
    (hz₀ : (complexEuclideanEquivRealProd ι').symm (x₀, 0) ∈ S) :
    ∃ S' ⊆ S, IsOpen S' ∧ (complexEuclideanEquivRealProd ι').symm (x₀, 0) ∈ S' ∧
    ∃ Q : EuclideanSpace ℂ ι' → ℂ, ContDiffOn ℝ ∞ Q P.target ∧
      (∀ᶠ x in 𝓝 x₀, Q (P ((complexEuclideanEquivRealProd ι').symm (x, 0))) = f x) ∧
    ∃ C', ∀ z ∈ S',
      ‖conjWirtingerDeriv Q (P z)‖ ≤ C' * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N := by
  set e := complexEuclideanEquivRealProd ι'
  set z₀ := e.symm (x₀, 0)
  -- A globally smooth map `f'` that agrees with `f` on a ball around `x₀`, with a bound
  -- `C₂ * ‖y‖ ^ N` on `∂̄` of its Taylor extension `T` over it, and `Q = T ∘ P.symm`.
  obtain ⟨f', δ, C₂, hδ, hf', hff', hC₂⟩ :=
    exists_contDiff_eqOn_ball_norm_conjWirtingerDeriv_taylorExtension_le (N := N) hU hf hx₀
  set T := taylorExtension N f'
  have hT : ContDiff ℝ ∞ T := contDiff_infty_taylorExtension hf'
  set Q := T ∘ P.symm
  have hQ : ContDiffOn ℝ ∞ Q P.target := hT.comp_contDiffOn hPs
  have hdQ : ContinuousOn (fderiv ℝ Q) P.target :=
    hQ.continuousOn_fderiv_of_isOpen P.open_target (by simp)
  have hz₀P := hSP hz₀
  -- `S'`: an open set around `z₀`, in `S` and over the ball, on which the derivative of `Q` at
  -- `P z` stays below `B`.
  set B := ‖fderiv ℝ Q (P z₀)‖ + 1
  have hball : ∀ᶠ z in 𝓝 z₀, (e z).1 ∈ ball x₀ δ :=
    (e.continuous.fst.tendsto' z₀ x₀ (by simp [z₀])).eventually (ball_mem_nhds x₀ hδ)
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ S ∧ (e z).1 ∈ ball x₀ δ ∧ ‖fderiv ℝ Q (P z)‖ < B :=
    (hSo.eventually_mem hz₀).and (hball.and
      (((hdQ.continuousAt (P.open_target.mem_nhds (P.map_source hz₀P))).comp
        (P.continuousAt hz₀P)).norm.eventually (gt_mem_nhds (lt_add_one _))))
  obtain ⟨S', hS's, hS'o, hz₀S'⟩ := _root_.mem_nhds_iff.1 hev
  set a := max C 0
  set b := max C₂ 0
  set K' := max K 0
  refine ⟨S', fun z hz ↦ (hS's hz).1, hS'o, hz₀S', Q, hQ, ?_, (b + B * a) * K', fun z hz ↦ ?_⟩
  · -- `Q (P (x + i 0)) = T (x + i 0) = f' x = f x` near `x₀`.
    have hofR : Filter.Tendsto (fun x ↦ e.symm (x, 0)) (𝓝 x₀) (𝓝 z₀) :=
      (e.symm.continuous.comp (Continuous.prodMk_left 0)).tendsto x₀
    filter_upwards [hofR.eventually (P.open_source.eventually_mem hz₀P),
      isOpen_ball.mem_nhds (mem_ball_self hδ)] with x hxP hxb
    simp only [Q, Function.comp_apply, P.left_inv hxP]
    exact (taylorExtension_ofReal N f' x).trans (hff' hxb)
  -- `∂̄ Q (P z)` through `∂̄ T z`, `∂̄ P z` and `dP.symm (P z)`.
  obtain ⟨hzS, hzb, hzB⟩ := hS's hz
  set t := ‖(e z).2‖
  have hzP := hSP hzS
  have h1 : ‖conjWirtingerDeriv P z‖ ≤ a * t ^ N :=
    (hC z hzS).trans (by gcongr; exact le_max_left _ _)
  have h2 : ‖conjWirtingerDeriv T z‖ ≤ b * t ^ N :=
    (hC₂ z hzb).1.trans (by gcongr; exact le_max_left _ _)
  have h3 : ‖fderiv ℝ P.symm (P z)‖ ≤ K' := (hK z hzS).trans (le_max_left _ _)
  have hPsd : DifferentiableAt ℝ P.symm (P z) :=
    (hPs.contDiffAt (P.open_target.mem_nhds (P.map_source hzP))).differentiableAt (by simp)
  have hb := P.norm_conjWirtingerDeriv_comp_symm_le hzP
    ((hPd z hzS).differentiableAt (hSo.mem_nhds hzS)) hPsd (hT.differentiable (by simp) z)
  calc _ ≤ (b * t ^ N + B * (a * t ^ N)) * K' := by grw [hb, h1, h2, hzB.le, h3]
    _ = _ := by ring

open Metric Set in
/-- **An almost holomorphic complexification of a totally real map, with an extension through
it.** Let `ψ : ℝⁿ → ℂⁿ` and `f : ℝⁿ → ℂ` be smooth on an open set `U ∋ x₀`, suppose that the
complex-linear extension of the derivative of `ψ` at `x₀` is invertible, and let `1 ≤ N`.
Write `z₀ = x₀ + i 0`. Then there are an open `S ∋ z₀`, a smooth map `Ψ : ℂⁿ → ℂⁿ` with
`Ψ (x + i 0) = ψ x` at the real points of `S`, whose real derivative at `z₀` is that
complex-linear extension, an open `V ⊇ Ψ '' S`, a map `Q : ℂⁿ → ℂ` smooth on `V` with
`Q ∘ ψ = f` near `x₀`, and a constant `C` such that the conjugate Wirtinger derivatives of `Ψ`
at `z = x + i y ∈ S` and of `Q` at `Ψ z` have norm at most `C * ‖y‖ ^ N`. -/
theorem exists_almostHolomorphic_complexification {N : ℕ} (hN : 1 ≤ N)
    {ψ : EuclideanSpace ℝ ι' → EuclideanSpace ℂ ι'} {f : EuclideanSpace ℝ ι' → ℂ}
    {U : Set (EuclideanSpace ℝ ι')} (hU : IsOpen U) (hψ : ContDiffOn ℝ ∞ ψ U)
    (hf : ContDiffOn ℝ ∞ f U) {x₀ : EuclideanSpace ℝ ι'} (hx₀ : x₀ ∈ U)
    (hinv : (ContinuousLinearMap.complexExtension ι' _ (fderiv ℝ ψ x₀)).IsInvertible) :
    ∃ S, IsOpen S ∧ (complexEuclideanEquivRealProd ι').symm (x₀, 0) ∈ S ∧
    ∃ Ψ : EuclideanSpace ℂ ι' → EuclideanSpace ℂ ι', ContDiff ℝ ∞ Ψ ∧
      fderiv ℝ Ψ ((complexEuclideanEquivRealProd ι').symm (x₀, 0)) =
        ContinuousLinearMap.complexExtension ι' _ (fderiv ℝ ψ x₀) ∧
      (fderiv ℝ Ψ ((complexEuclideanEquivRealProd ι').symm (x₀, 0))).IsInvertible ∧
      (∀ z ∈ S, (complexEuclideanEquivRealProd ι' z).2 = 0 →
        Ψ z = ψ (complexEuclideanEquivRealProd ι' z).1) ∧
    ∃ V, IsOpen V ∧ Ψ '' S ⊆ V ∧ ∃ Q : EuclideanSpace ℂ ι' → ℂ, ContDiffOn ℝ ∞ Q V ∧
      (∀ᶠ x in 𝓝 x₀, Q (ψ x) = f x) ∧ ∃ C, ∀ z ∈ S,
        ‖conjWirtingerDeriv Q (Ψ z)‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N ∧
        ‖conjWirtingerDeriv Ψ z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N := by
  set e := complexEuclideanEquivRealProd ι'
  obtain ⟨S, hSo, hz₀S, Ψ, hΨ, hdΨ, hΨinv, hΨre, P, rfl, hSP, hPs, C₁, hC₁⟩ :=
    exists_almostHolomorphic_complexification_openPartialHomeomorph hN hU hψ hx₀ hinv
  obtain ⟨S', hS'S, hS'o, hz₀S', Q, hQ, hQf, C₂, hC₂⟩ :=
    exists_almostHolomorphic_extension_comp_symm P hPs hSo hSP
      (hΨ.differentiable (by simp)).differentiableOn
      (fun z hz ↦ (hC₁ z hz).1) (fun z hz ↦ (hC₁ z hz).2) hU hf hx₀ hz₀S
  refine ⟨S', hS'o, hz₀S', P, hΨ, hdΨ, hΨinv, fun z hz ↦ hΨre z (hS'S hz), P.target,
    P.open_target, ?_, Q, hQ, ?_, max C₁ C₂, fun z hz ↦ ⟨(hC₂ z hz).trans ?_,
      (hC₁ z (hS'S hz)).2.trans ?_⟩⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact P.map_source (hSP (hS'S hz))
  · -- At `x + i 0 ∈ S`, `P (x + i 0) = ψ x`.
    have hofR : Filter.Tendsto (fun x ↦ e.symm (x, 0)) (𝓝 x₀) (𝓝 (e.symm (x₀, 0))) :=
      (e.symm.continuous.comp (Continuous.prodMk_left 0)).tendsto x₀
    filter_upwards [hQf, hofR.eventually (hSo.mem_nhds hz₀S)] with x hx hxS
    rw [← hx, hΨre (e.symm (x, 0)) hxS (by simp [e])]
    simp [e]
  · gcongr; exact le_max_right _ _
  · gcongr; exact le_max_left _ _

section Manifold

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]

/-- **Quadratic lower bound in the imaginary coordinate on a manifold.** Let `ρ₀ : M → ℝ` be `C²`
at a point `x` of a manifold without boundary and nonnegative near `x`, and let `Ψ : ℂⁿ → M` be
`C²` at a real point `z₀` with `Ψ z₀ = x`, such that `ρ₀ (Ψ z) = 0` at the real points `z`
near `z₀`. Suppose that the derivative of `Ψ` at `z₀` is injective, that every vector of a
subspace `L` of `T_x M` is the image under it of a real vector, and that the critical Hessian of
`ρ₀` at `x` is positive on every vector outside `L`. Then there are a neighbourhood `U` of `z₀`
and a constant `c > 0` with `c * ‖y‖ ^ 2 ≤ ρ₀ (Ψ z)` for `z = x' + i y ∈ U`. -/
theorem exists_mul_norm_sq_le_comp_of_criticalHessian_pos {ρ₀ : M → ℝ}
    {Ψ : EuclideanSpace ℂ ι' → M} {z₀ : EuclideanSpace ℂ ι'} {x : M} (hΨx : Ψ z₀ = x)
    (hρ : ContMDiffAt I 𝓘(ℝ) 2 ρ₀ x) (hΨ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℂ ι') I 2 Ψ z₀)
    (hρ0 : ∀ᶠ x' in 𝓝 x, 0 ≤ ρ₀ x')
    (hre : ∀ᶠ z in 𝓝 z₀, (complexEuclideanEquivRealProd ι' z).2 = 0 → ρ₀ (Ψ z) = 0)
    (hz₀re : (complexEuclideanEquivRealProd ι' z₀).2 = 0)
    (hinj : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι') I Ψ z₀))
    {L : Submodule ℝ (TangentSpace I x)}
    (hL : ∀ w ∈ L, ∃ u, mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι') I Ψ z₀
      ((complexEuclideanEquivRealProd ι').symm (u, 0)) = w)
    (hpos : ∀ w ∉ L, 0 < criticalHessian I ρ₀ x w w) :
    ∃ U ∈ 𝓝 z₀, ∃ c > 0, ∀ z ∈ U, c * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ 2 ≤ ρ₀ (Ψ z) := by
  subst hΨx
  set e := complexEuclideanEquivRealProd ι'
  -- `Ψ z₀` is a minimum of `ρ₀`, hence a critical point.
  have hmin : IsLocalMin ρ₀ (Ψ z₀) := by
    have hx0 : ρ₀ (Ψ z₀) = 0 := hre.self_of_nhds hz₀re
    exact hρ0.mono fun x' hx' ↦ hx0 ▸ hx'
  have hcrit := hmin.mem_criticalPoints (I := I) BoundarylessManifold.isInteriorPoint
  -- An open set around `z₀` on which `ρ₀ ∘ Ψ` satisfies the hypotheses of the Euclidean bound.
  obtain ⟨S, hSs, hSo, hz₀S⟩ := mem_nhds_iff.1
    (((contMDiffAt_iff_contDiffAt.1 (hρ.comp z₀ hΨ)).eventually (by simp)).and
      ((hΨ.continuousAt.eventually hρ0).and hre))
  refine exists_mul_norm_sq_le_of_nonneg_of_eq_zero hSo
    (fun z hz ↦ (hSs hz).1.contDiffWithinAt) (fun z hz ↦ (hSs hz).2.1)
    (fun z hz ↦ (hSs hz).2.2) hz₀S hz₀re fun v hv ↦ ?_
  -- The second derivative of `ρ₀ ∘ Ψ` is the critical Hessian of `ρ₀` on the image vectors, and
  -- an imaginary vector `i v` with `dΨ (i v) ∈ L` is real, hence zero.
  have hchain := criticalHessian_comp_apply rfl hρ hΨ hcrit (e.symm (0, v)) (e.symm (0, v))
  rw [criticalHessian_modelSpace] at hchain
  refine (hpos _ fun hmem ↦ hv ?_).trans_eq hchain.symm
  obtain ⟨u, hu⟩ := hL _ hmem
  simpa using (congrArg Prod.snd (e.symm.injective (hinj hu))).symm

end Manifold

section Dbar

open Bundle Filter Set SmoothAlmostComplexStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A `∂̄` bound by `ρ₀`, read through a complexification as a bound in the imaginary
coordinate.** Let `M` be a complex manifold modelled on a finite-dimensional `E`, with a continuous
Riemannian metric `g`, let `χ` be the extended chart at `p`, and let `k ≤ N`. Let `ρ₀ : M → ℝ` be
`C²` at `p` and nonnegative near `p`, and `D : M → F` be `C¹` at `p`, with
`‖∂̄ D (v)‖ ^ 2 ≤ C * ρ₀ x ^ k * g_x(v, v)` for `x` near `p`, `∂̄` being `dbarFunction` for the
almost complex structure of `M`. Let `Ψ : ℂⁿ → E` be `C²` at a real point `z₀` with
`Ψ z₀ = χ p`, such that `ρ₀ (χ.symm (Ψ z)) = 0` at the real points `z` near `z₀`, and
`‖∂̄ Ψ z‖ ≤ C₁ * ‖y‖ ^ N` for `z = x + i y` near `z₀`. Then there is `C'` with
`‖∂̄ (D ∘ χ.symm ∘ Ψ) z‖ ≤ C' * ‖y‖ ^ k` for `z` near `z₀`. -/
theorem exists_norm_conjWirtingerDeriv_comp_le_of_dbarFunction_le
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {p : M} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {D : M → F} {ρ₀ : M → ℝ}
    {k N : ℕ} (hkN : k ≤ N) {C C₁ : ℝ}
    (hD : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 D p) (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ p)
    (hρ0 : ∀ᶠ x in 𝓝 p, 0 ≤ ρ₀ x)
    (hDbar : ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖(ofComplexManifold E M).dbarFunction D x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g.inner x v v)
    {Ψ : EuclideanSpace ℂ ι' → E} {z₀ : EuclideanSpace ℂ ι'}
    (hΨz₀ : Ψ z₀ = extChartAt 𝓘(ℝ, E) p p) (hΨ : ContDiffAt ℝ 2 Ψ z₀)
    (hz₀ : (complexEuclideanEquivRealProd ι' z₀).2 = 0)
    (hre : ∀ᶠ z in 𝓝 z₀, (complexEuclideanEquivRealProd ι' z).2 = 0 →
      ρ₀ ((extChartAt 𝓘(ℝ, E) p).symm (Ψ z)) = 0)
    (hΨbar : ∀ᶠ z in 𝓝 z₀,
      ‖conjWirtingerDeriv Ψ z‖ ≤ C₁ * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ N) :
    ∃ C', ∀ᶠ z in 𝓝 z₀, ‖conjWirtingerDeriv (D ∘ (extChartAt 𝓘(ℝ, E) p).symm ∘ Ψ) z‖ ≤
      C' * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ k := by
  set e := complexEuclideanEquivRealProd ι'
  set χ := extChartAt 𝓘(ℝ, E) p
  set u₀ := χ p
  have hχs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ χ.symm u₀ :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
  have hχu₀ : χ.symm u₀ = p := extChartAt_to_inv p
  have hΨt : Tendsto Ψ (𝓝 z₀) (𝓝 u₀) := by
    have h := hΨ.continuousAt.tendsto; rwa [hΨz₀] at h
  -- `D` and `ρ₀` read in the chart, and the bound on `∂̄ (D ∘ χ.symm)` by `ρ₀`.
  have hD' : ContDiffAt ℝ 1 (D ∘ χ.symm) u₀ :=
    contMDiffAt_iff_contDiffAt.1 ((hχu₀ ▸ hD).comp u₀ (hχs.of_le (by simp)))
  have hρ' : ContDiffAt ℝ 2 (ρ₀ ∘ χ.symm ∘ Ψ) z₀ := by
    have h := contMDiffAt_iff_contDiffAt.1 ((hχu₀ ▸ hρ).comp u₀ (hχs.of_le (by simp)))
    exact (hΨz₀ ▸ h).comp (g := ρ₀ ∘ χ.symm) z₀ hΨ
  obtain ⟨K, hK⟩ := exists_norm_conjWirtingerDeriv_comp_extChartAt_symm_sq_le_of_dbarFunction_le g
    (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hD).mono fun _ h ↦
      h.mdifferentiableAt one_ne_zero) hρ0 hDbar
  -- `ρ₀ ∘ χ.symm ∘ Ψ` is at most `A ‖y‖ ^ 2` near `z₀`.
  have hρ0' : ∀ᶠ z in 𝓝 z₀, 0 ≤ ρ₀ (χ.symm (Ψ z)) :=
    hΨt.eventually (hχs.continuousAt.eventually (by rw [hχu₀]; exact hρ0))
  obtain ⟨S, hSs, hSo, hz₀S⟩ := _root_.mem_nhds_iff.1
    ((hρ'.eventually (by simp)).and (hρ0'.and hre))
  obtain ⟨U, hU, A, hA⟩ := exists_le_mul_norm_sq_of_nonneg_of_eq_zero (r := ρ₀ ∘ χ.symm ∘ Ψ) hSo
    (fun z hz ↦ (hSs hz).1.contDiffWithinAt) (fun z hz ↦ (hSs hz).2.1)
    (fun z hz ↦ (hSs hz).2.2) (isCompact_singleton (x := z₀)) (singleton_subset_iff.2 hz₀S)
    (by simpa using hz₀)
  rw [nhdsSet_singleton] at hU
  -- So `‖∂̄ (D ∘ χ.symm) (Ψ z)‖ ≤ √(K A ^ k) ‖y‖ ^ k`, and the weighted bound concludes.
  set A' := max A 0
  set K' := Real.sqrt (max K 0 * A' ^ k)
  rw [← Function.comp_assoc]
  refine exists_norm_conjWirtingerDeriv_comp_le_of_norm_conjWirtingerDeriv_le (a := K') hkN
    (hΨz₀ ▸ hD') (hΨ.of_le (by norm_num)) (e.continuous.snd.norm).continuousAt
    (.of_forall fun _ ↦ norm_nonneg _) ?_ hΨbar
  filter_upwards [hU, hρ0', hΨt.eventually hK] with z hzU hρu hzK
  set t := ‖(e z).2‖
  have : 0 ≤ ρ₀ (χ.symm (Ψ z)) ^ k := pow_nonneg hρu k
  have hρA : ρ₀ (χ.symm (Ψ z)) ≤ A' * t ^ 2 :=
    (hA z hzU).trans (by gcongr; exact le_max_left _ _)
  rw [show K' * t ^ k = Real.sqrt (max K 0 * (A' * t ^ 2) ^ k) by
    rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_assoc, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]]
  refine Real.le_sqrt_of_sq_le (hzK.trans ?_)
  gcongr
  exact le_max_left _ _

end Dbar

section Extension

open Bundle Filter Set SmoothAlmostComplexStructure
open scoped ComplexManifold

variable {ι E M : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

omit [FiniteDimensional ℂ E] in
/-- Let `Ψ : ℂⁿ → ℂⁿ` be smooth, with invertible derivative at `z₀ = x₀' + i 0`, and equal near
`z₀`, at the real points `x + i 0`, to `φ` read in a holomorphic chart `e` at `φ x₀` followed by
`L : E ≃ ℂⁿ`, where `x₀'` is `x₀` in Euclidean coordinates. If `ρ₀` satisfies the hypotheses of
`exists_mul_norm_sq_le_comp_of_criticalHessian_pos` along the tangent image of `φ`, then
`ρ₀ (e⁻¹ (L⁻¹ (Ψ (x + i y))))` is at least `c * ‖y‖ ^ 2` near `z₀`, for some `c > 0`. -/
private theorem exists_mul_norm_sq_le_comp_chart_symm {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    {e : OpenPartialHomeomorph M E} (he : e ∈ atlas E M) (hpe : φ x₀ ∈ e.source)
    (L : E ≃L[ℂ] EuclideanSpace ℂ ι) {Ψ : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι}
    (hΨ : ContDiff ℝ ∞ Ψ) {S : Set (EuclideanSpace ℂ ι)} (hSo : IsOpen S)
    (hz₀S : (complexEuclideanEquivRealProd ι).symm ((EuclideanSpace.equiv ι ℝ).symm x₀, 0) ∈ S)
    (hΨinv : (fderiv ℝ Ψ ((complexEuclideanEquivRealProd ι).symm
      ((EuclideanSpace.equiv ι ℝ).symm x₀, 0))).IsInvertible)
    (hΨre : ∀ z ∈ S, (complexEuclideanEquivRealProd ι z).2 = 0 →
      Ψ z = L (e (φ (EuclideanSpace.equiv ι ℝ (complexEuclideanEquivRealProd ι z).1))))
    {ρ₀ : M → ℝ} (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ (φ x₀))
    (hρ0 : ∀ᶠ y in 𝓝 (φ x₀), 0 ≤ ρ₀ y) (hρφ : ∀ᶠ x in 𝓝 x₀, ρ₀ (φ x) = 0)
    (hpos : ∀ w ∉ LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap,
      0 < criticalHessian 𝓘(ℝ, E) ρ₀ (φ x₀) w w) :
    ∃ U₂ ∈ 𝓝 ((complexEuclideanEquivRealProd ι).symm ((EuclideanSpace.equiv ι ℝ).symm x₀, 0)),
      ∃ c > 0, ∀ z ∈ U₂,
        c * ‖(complexEuclideanEquivRealProd ι z).2‖ ^ 2 ≤ ρ₀ (e.symm (L.symm (Ψ z))) := by
  set p := φ x₀
  set q := EuclideanSpace.equiv ι ℝ
  set x₀' := q.symm x₀
  set W := U ∩ φ ⁻¹' e.source
  have hW : IsOpen W := hφ.continuousOn.isOpen_inter_preimage hU e.open_source
  have hx₀W : x₀ ∈ W := ⟨hx₀, hpe⟩
  have hx₀' : x₀' ∈ q ⁻¹' W := by simpa [x₀'] using hx₀W
  set c₀ := complexEuclideanEquivRealProd ι
  set z₀ := c₀.symm (x₀', 0)
  have hz₀re : (c₀ z₀).2 = 0 := by simp [z₀]
  have hΨz₀ : Ψ z₀ = L (e p) := by
    rw [hΨre z₀ hz₀S hz₀re]
    simp [x₀', z₀, c₀, p]
  -- `Ψ'`: the complexification read back in `M`.
  set Ψ' : EuclideanSpace ℂ ι → M := fun z ↦ e.symm (L.symm (Ψ z))
  have hΨ'z₀ : Ψ' z₀ = p := by simp [Ψ', hΨz₀, e.left_inv hpe]
  have hepT : L.symm (Ψ z₀) ∈ e.target := by simpa [hΨz₀] using e.map_source hpe
  have hLΨ : ContDiff ℝ ∞ (fun z ↦ L.symm (Ψ z)) := (L.symm.contDiff.restrict_scalars ℝ).comp hΨ
  have hΨ'd : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) ∞ Ψ' z₀ :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E))
      (n := ∞) he)).contMDiffAt (e.open_target.mem_nhds hepT)).comp z₀
      hLΨ.contMDiff.contMDiffAt
  have hΨ'md : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) Ψ' z₀ :=
    hΨ'd.mdifferentiableAt (by simp)
  -- At the real points near `z₀`, `Ψ'` is `φ ∘ q`.
  have hfst : Tendsto (fun z ↦ (c₀ z).1) (𝓝 z₀) (𝓝 x₀') := by
    have h : (c₀ z₀).1 = x₀' := by simp [z₀]
    exact h ▸ c₀.continuous.fst.continuousAt
  have hreal : ∀ᶠ u in 𝓝 x₀', c₀.symm (u, 0) ∈ S ∧ Ψ' (c₀.symm (u, 0)) = φ (q u) ∧
      ρ₀ (φ (q u)) = 0 := by
    have hR : Tendsto (fun u ↦ c₀.symm (u, 0)) (𝓝 x₀') (𝓝 z₀) :=
      (c₀.symm.continuous.comp (Continuous.prodMk_left 0)).tendsto x₀'
    filter_upwards [hR.eventually (hSo.mem_nhds hz₀S),
      (hW.preimage q.continuous).mem_nhds hx₀',
      (q.continuous.tendsto' x₀' x₀ (by simp [x₀'])).eventually hρφ] with u hu huW hu0
    refine ⟨hu, ?_, hu0⟩
    simp only [Ψ']
    rw [hΨre _ hu (by simp)]
    simp [c₀, e.left_inv huW.2]
  -- The derivative of `Ψ'` on real vectors is that of `φ`.
  set R : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℂ ι :=
    (c₀.symm : (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι) →L[ℝ] EuclideanSpace ℂ ι).comp
      (ContinuousLinearMap.inl ℝ _ _)
  have hRx : R x₀' = z₀ := by simp [R, z₀]
  have hmf (u : EuclideanSpace ℝ ι) :
      mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) Ψ' z₀ (c₀.symm (u, 0)) =
        mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀ (q u) := by
    have hΨ'R : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) Ψ' (R x₀')
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) Ψ' z₀) := by
      rw [hRx]; exact hΨ'md.hasMFDerivAt
    have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ, E) (Ψ' ∘ R) x₀'
        ((mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) Ψ' z₀).comp R) :=
      hΨ'R.comp x₀' R.hasMFDerivAt
    have hφx₀ : MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ (q x₀') := by
      simpa [x₀'] using (hφ.mdifferentiableOn (by simp) x₀ hx₀).mdifferentiableAt
        (hU.mem_nhds hx₀)
    have hq' : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ ι) 𝓘(ℝ, ι → ℝ) q x₀'
        (q : EuclideanSpace ℝ ι →L[ℝ] (ι → ℝ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 q.hasFDerivAt
    have h2' := hφx₀.hasMFDerivAt.comp x₀' hq'
    have h2 := h2'.congr_of_eventuallyEq (f₁ := Ψ' ∘ R)
      (hreal.mono fun u hu ↦ by simpa [R] using hu.2.1)
    have h := congrArg (fun T ↦ T u) (h1.mfderiv.symm.trans h2.mfderiv)
    have hRu : R u = c₀.symm (u, 0) := by simp [R]
    have hqx : mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ (q x₀') = mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀ := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [← hRu]
    exact h.trans (congrArg (fun T ↦ T (q u)) hqx)
  obtain ⟨A, hA⟩ := hΨinv
  -- `dΨ'` is injective: `Ψ' = e.symm ∘ L.symm ∘ Ψ`, and the three derivatives are invertible.
  have hinj : Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) Ψ' z₀) := by
    have hes : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (L.symm (Ψ z₀)) :=
      mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) he hepT
    have hG : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) (fun z ↦ L.symm (Ψ z)) z₀ :=
      (hLΨ.differentiable (by simp) z₀).mdifferentiableAt
    have hcomp := mfderiv_comp z₀ hes hG
    have h1 := (isInvertible_mfderiv_chart_symm
      (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E)) (n := 1) he) hepT).injective
    have h2 : Function.Injective
        (mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) (fun z ↦ L.symm (Ψ z)) z₀) := by
      have hGd : HasFDerivAt (fun z ↦ L.symm (Ψ z))
          (((L.symm : EuclideanSpace ℂ ι →L[ℂ] E).restrictScalars ℝ).comp (fderiv ℝ Ψ z₀)) z₀ :=
        ((L.symm : EuclideanSpace ℂ ι →L[ℂ] E).restrictScalars ℝ).hasFDerivAt.comp z₀
          (hΨ.differentiable (by simp) z₀).hasFDerivAt
      rw [(hasMFDerivAt_iff_hasFDerivAt.2 hGd).mfderiv]
      exact L.symm.injective.comp (hA ▸ A.injective)
    convert h1.comp h2 using 1
    exact congrArg DFunLike.coe hcomp
  have hre : ∀ᶠ z in 𝓝 z₀, (c₀ z).2 = 0 → ρ₀ (Ψ' z) = 0 := by
    filter_upwards [hfst.eventually hreal] with z hz hz0
    rw [← complexEuclideanEquivRealProd_symm_fst_zero_of_snd_eq_zero hz0]
    rw [hz.2.1]
    exact hz.2.2
  have hL : ∀ w ∈ LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap, ∃ u,
      mfderiv 𝓘(ℝ, EuclideanSpace ℂ ι) 𝓘(ℝ, E) Ψ' z₀ (c₀.symm (u, 0)) = w := by
    rintro _ ⟨a, rfl⟩
    exact ⟨q.symm a, (hmf _).trans
      (congrArg (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀) (q.apply_symm_apply a))⟩
  exact exists_mul_norm_sq_le_comp_of_criticalHessian_pos
    hΨ'z₀ hρ (hΨ'd.of_le (by simp)) hρ0 hre hz₀re hinj hL hpos

/-- **An almost holomorphic complexification of a totally real map into a complex manifold.** On
a complex manifold `M` whose complex dimension is `n = Fintype.card ι`, with a continuous
Riemannian metric `g`, let `φ : ℝⁿ → M` be smooth on an open set `U ∋ x₀`, with maximal totally
real tangent image at `x₀`, let `1 ≤ N`, and let `ρ₀ : M → ℝ` be `C²` at `φ x₀`, nonnegative near
`φ x₀`, zero at `φ x` for `x` near `x₀`, and with critical Hessian at `φ x₀` positive on every
vector outside the tangent image of `φ` at `x₀`. Let `e` be the chart at `φ x₀`, write
`z₀ = x₀ + i 0` in `ℂⁿ`, and read `ℝⁿ` as `EuclideanSpace ℝ ι` through `EuclideanSpace.equiv`.
Then there are a complex-linear isomorphism `L : E ≃ ℂⁿ`, a smooth `Ψ : ℂⁿ → ℂⁿ` with
`Ψ z₀ = L (e (φ x₀))`, an open `S ∋ z₀`, an open partial homeomorphism `P` with `⇑P = Ψ`,
`S ⊆ P.source` and `P.symm` smooth on `P.target`, a map `G : M → ℂⁿ` and constants `C`, `c > 0`
and `K ≥ 0` such that
* `e⁻¹ (L⁻¹ (Ψ (x + i 0))) = φ x` for `x` near `x₀`, so that each property that holds at `φ x`
  for every `x` near `x₀` holds at `e⁻¹ (L⁻¹ (Ψ z))` for every real point `z` near `z₀`, and
  `Ψ (x + i 0) = L (e (φ x))` for `x + i 0 ∈ S`;
* for `z = x + i y ∈ S`, the derivative of `P.symm` at `Ψ z` has norm at most `C`, and the
  conjugate Wirtinger derivatives of `Ψ` and of `L⁻¹ ∘ Ψ` at `z` have norm at most `C * ‖y‖ ^ N`;
* `G x` tends to `z₀` as `x` tends to `φ x₀`, and for `x` near `φ x₀`: `x` lies in the source of
  `e`, `Ψ (G x) = L (e x)`, `e⁻¹ (L⁻¹ (Ψ (G x))) = x`, `G x ∈ S`, `‖y‖ ^ 2 ≤ c * ρ₀ x` where
  `G x = x' + i y`, `G` is differentiable at `x`, and `‖dG x v‖ ^ 2 ≤ K * g x v v`. -/
theorem _root_.ContMDiffOn.exists_almostHolomorphic_complexification_chartAt
    (hcard : Fintype.card ι = Module.finrank ℂ E)
    {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    (htr : IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x₀)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap))
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {N : ℕ} (hN : 1 ≤ N) {ρ₀ : M → ℝ}
    (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ (φ x₀)) (hρ0 : ∀ᶠ y in 𝓝 (φ x₀), 0 ≤ ρ₀ y)
    (hρφ : ∀ᶠ x in 𝓝 x₀, ρ₀ (φ x) = 0)
    (hpos : ∀ w ∉ LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap,
      0 < criticalHessian 𝓘(ℝ, E) ρ₀ (φ x₀) w w) :
    ∃ L : E ≃L[ℂ] EuclideanSpace ℂ ι, ∃ Ψ : EuclideanSpace ℂ ι → EuclideanSpace ℂ ι,
      ContDiff ℝ ∞ Ψ ∧
      Ψ ((complexEuclideanEquivRealProd ι).symm ((EuclideanSpace.equiv ι ℝ).symm x₀, 0)) =
        L (chartAt E (φ x₀) (φ x₀)) ∧
      (∀ R : M → Prop, (∀ᶠ x in 𝓝 x₀, R (φ x)) → ∀ᶠ z in
        𝓝 ((complexEuclideanEquivRealProd ι).symm ((EuclideanSpace.equiv ι ℝ).symm x₀, 0)),
        (complexEuclideanEquivRealProd ι z).2 = 0 → R ((chartAt E (φ x₀)).symm (L.symm (Ψ z)))) ∧
      ∃ S, IsOpen S ∧
        (complexEuclideanEquivRealProd ι).symm ((EuclideanSpace.equiv ι ℝ).symm x₀, 0) ∈ S ∧
      (∀ z ∈ S, (complexEuclideanEquivRealProd ι z).2 = 0 →
        Ψ z = L (chartAt E (φ x₀)
          (φ (EuclideanSpace.equiv ι ℝ (complexEuclideanEquivRealProd ι z).1)))) ∧
      ∃ P : OpenPartialHomeomorph (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι), ⇑P = Ψ ∧
        S ⊆ P.source ∧ ContDiffOn ℝ ∞ P.symm P.target ∧
      ∃ C, (∀ z ∈ S, ‖fderiv ℝ P.symm (Ψ z)‖ ≤ C ∧
        ‖conjWirtingerDeriv Ψ z‖ ≤ C * ‖(complexEuclideanEquivRealProd ι z).2‖ ^ N ∧
        ‖conjWirtingerDeriv (fun z ↦ L.symm (Ψ z)) z‖ ≤
          C * ‖(complexEuclideanEquivRealProd ι z).2‖ ^ N) ∧
      ∃ G : M → EuclideanSpace ℂ ι, Tendsto G (𝓝 (φ x₀))
        (𝓝 ((complexEuclideanEquivRealProd ι).symm ((EuclideanSpace.equiv ι ℝ).symm x₀, 0))) ∧
      ∃ c > 0, ∃ K ≥ 0, ∀ᶠ x in 𝓝 (φ x₀), x ∈ (chartAt E (φ x₀)).source ∧
        Ψ (G x) = L (chartAt E (φ x₀) x) ∧ (chartAt E (φ x₀)).symm (L.symm (Ψ (G x))) = x ∧
        G x ∈ S ∧ ‖(complexEuclideanEquivRealProd ι (G x)).2‖ ^ 2 ≤ c * ρ₀ x ∧
        MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ ι) G x ∧
        ∀ v, ‖mvfderiv 𝓘(ℝ, E) G x v‖ ^ 2 ≤ K * g.inner x v v := by
  set p := φ x₀
  set e := chartAt E p
  have he : e ∈ atlas E M := chart_mem_atlas E p
  have hpe : p ∈ e.source := mem_chart_source E p
  obtain ⟨L⟩ : Nonempty (E ≃L[ℂ] EuclideanSpace ℂ ι) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hcard])
  set q := EuclideanSpace.equiv ι ℝ
  set W := U ∩ φ ⁻¹' e.source
  have hW : IsOpen W := hφ.continuousOn.isOpen_inter_preimage hU e.open_source
  have hx₀W : x₀ ∈ W := ⟨hx₀, hpe⟩
  have hd : ContDiffOn ℝ ∞ (e ∘ φ) W :=
    contMDiffOn_iff_contDiffOn.1 <|
      (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas he)).comp
        (hφ.mono inter_subset_left) fun _ hx ↦ hx.2
  set ψ : EuclideanSpace ℝ ι → EuclideanSpace ℂ ι := fun x ↦ L (e (φ (q x)))
  set x₀' := q.symm x₀
  have hψ : ContDiffOn ℝ ∞ ψ (q ⁻¹' W) :=
    (L.contDiff.restrict_scalars ℝ).comp_contDiffOn
      (hd.comp (s := q ⁻¹' W) q.contDiff.contDiffOn fun _ h ↦ h)
  have hinv := ((hφ.mdifferentiableOn (by simp) x₀ hx₀).mdifferentiableAt
    (hU.mem_nhds hx₀)).isInvertible_complexExtension_fderiv_chart_comp hcard he hpe htr L
  -- The Euclidean complexification `Ψ` of `ψ`, with its local inverse `P.symm`.
  have hx₀' : x₀' ∈ q ⁻¹' W := by simpa [x₀'] using hx₀W
  obtain ⟨S, hSo, hz₀S, Ψ, hΨ, -, hΨinv, hΨre, P, hP, hSP, hPs, C₁, hC₁⟩ :=
    exists_almostHolomorphic_complexification_openPartialHomeomorph hN (hW.preimage q.continuous)
      hψ hx₀' hinv
  set c₀ := complexEuclideanEquivRealProd ι
  set z₀ := c₀.symm (x₀', 0)
  have hΨz₀ : Ψ z₀ = L (e p) := by
    rw [hΨre z₀ hz₀S (by simp [z₀])]
    simp [ψ, x₀', z₀, c₀, p]
  obtain ⟨U₂, hU₂, c, hc, hcρ⟩ := exists_mul_norm_sq_le_comp_chart_symm hU hφ hx₀ he hpe L hΨ
    hSo hz₀S hΨinv hΨre hρ hρ0 hρφ hpos
  set S₀ := S ∩ interior U₂
  have hS₀ : S₀ ∈ 𝓝 z₀ :=
    (hSo.inter isOpen_interior).mem_nhds ⟨hz₀S, mem_interior_iff_mem_nhds.2 hU₂⟩
  have hfst : Tendsto (fun z ↦ q (c₀ z).1) (𝓝 z₀) (𝓝 x₀) := by
    have hq : q (c₀ z₀).1 = x₀ := by simp [z₀, x₀', c₀]
    exact hq ▸ (q.continuous.comp c₀.continuous.fst).continuousAt
  have hφre : ∀ᶠ z in 𝓝 z₀, (c₀ z).2 = 0 → e.symm (L.symm (Ψ z)) = φ (q (c₀ z).1) := by
    filter_upwards [hSo.mem_nhds hz₀S, hfst.eventually (hW.mem_nhds hx₀W)] with z hzS hz hz0
    rw [hΨre z hzS hz0]
    simp [ψ, e.left_inv hz.2]
  -- The local inverse of `Ψ` read on `M`: `G = P.symm ∘ L ∘ e`, with `Ψ ∘ G = L ∘ e`.
  have hLe : ContinuousAt (fun x ↦ L (e x)) p := L.continuous.continuousAt.comp (e.continuousAt hpe)
  have hLep : L (e p) ∈ P.target := by
    rw [← hΨz₀, ← hP]
    exact P.map_source (hSP hz₀S)
  set G : M → EuclideanSpace ℂ ι := fun x ↦ P.symm (L (e x))
  have hG : Tendsto G (𝓝 p) (𝓝 z₀) := by
    have hGp : G p = z₀ := by simp only [G, ← hΨz₀, ← hP, P.left_inv (hSP hz₀S)]
    exact hGp ▸ ((P.continuousAt_symm hLep).comp (f := fun x ↦ L (e x)) hLe).tendsto
  have hGev : ∀ᶠ x in 𝓝 p, x ∈ e.source ∧ L (e x) ∈ P.target ∧ G x ∈ S₀ :=
    (e.open_source.eventually_mem hpe).and
      ((hLe.eventually (P.open_target.eventually_mem hLep)).and (hG.eventually_mem hS₀))
  have hΨG : ∀ x, L (e x) ∈ P.target → Ψ (G x) = L (e x) := fun x hx ↦ by
    rw [← hP]
    exact P.right_inv hx
  -- The derivative of `P.symm ∘ L` at `e x` is at most `C₁ * ‖L‖`, so `g` bounds that of `G`.
  have hχ : (extChartAt 𝓘(ℝ, E) p : M → E) = e := by simp [e]
  obtain ⟨K, hK, hGK⟩ :=
    g.exists_eventually_norm_mvfderiv_comp_extChartAt_sq_le_of_norm_fderiv_le
      (h := fun w ↦ P.symm (L w)) (B := C₁ * ‖(L : E →L[ℂ] EuclideanSpace ℂ ι)‖) (by
      rw [hχ]
      filter_upwards [hGev] with x hx
      obtain ⟨-, hxT, hxS⟩ := hx
      have hd : DifferentiableAt ℝ P.symm (L (e x)) :=
        (hPs.contDiffAt (P.open_target.mem_nhds hxT)).differentiableAt (by simp)
      have hLd : HasFDerivAt (fun w : E ↦ L w)
          ((L : E →L[ℂ] EuclideanSpace ℂ ι).restrictScalars ℝ) (e x) :=
        ((L : E →L[ℂ] EuclideanSpace ℂ ι).restrictScalars ℝ).hasFDerivAt
      refine ⟨hd.comp _ hLd.differentiableAt, ?_⟩
      rw [fderiv_fun_comp _ hd hLd.differentiableAt, hLd.fderiv]
      have hb := (hC₁ (G x) hxS.1).1
      rw [hΨG x hxT] at hb
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      rw [ContinuousLinearMap.norm_restrictScalars]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  rw [hχ] at hGK
  refine ⟨L, Ψ, hΨ, hΨz₀, fun R hR ↦ ?_, S₀, hSo.inter isOpen_interior, mem_of_mem_nhds hS₀,
    fun z hz hz0 ↦ hΨre z hz.1 hz0, P, hP, fun z hz ↦ hSP hz.1, hPs,
    max C₁ (‖(L.symm : EuclideanSpace ℂ ι →L[ℂ] E)‖ * C₁), fun z hz ↦ ?_, G, hG, c⁻¹,
    inv_pos.2 hc, K, hK, ?_⟩
  · filter_upwards [hφre, hfst.eventually hR] with z hz hzR hz0
    rw [hz hz0]
    exact hzR
  · obtain ⟨hPb, hΨb⟩ := hC₁ z hz.1
    refine ⟨hPb.trans (le_max_left _ _), hΨb.trans (by gcongr; exact le_max_left _ _), ?_⟩
    have hL := (L.symm : EuclideanSpace ℂ ι →L[ℂ] E).conjWirtingerDeriv_comp_left
      (hΨ.differentiable (by simp) z)
    simp only [ContinuousLinearEquiv.coe_coe] at hL
    rw [hL]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ ‖(L.symm : EuclideanSpace ℂ ι →L[ℂ] E)‖ * C₁ * ‖(c₀ z).2‖ ^ N := by
          rw [mul_assoc]; gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _
  filter_upwards [hGev, hGK] with x hx hxK
  obtain ⟨hxe, hxT, hxS⟩ := hx
  have hΨ'G : e.symm (L.symm (Ψ (G x))) = x := by
    rw [hΨG x hxT, ContinuousLinearEquiv.symm_apply_apply, e.left_inv hxe]
  have hcG := hcρ (G x) (interior_subset hxS.2)
  rw [hΨ'G] at hcG
  exact ⟨hxe, hΨG x hxT, hΨ'G, hxS, (le_inv_mul_iff₀ hc).2 hcG, hxK⟩

/-- **A local almost holomorphic extension along a totally real map.** On a complex manifold `M`
whose complex dimension is `n = Fintype.card ι`, with a continuous Riemannian metric `g`,
let `φ : ℝⁿ → M` be smooth on an open set `U ∋ x₀`, with maximal totally real tangent image at
`x₀`. Let `f : ℝⁿ → ℂ` be smooth on `U`, `k : ℕ`, and `ρ₀ : M → ℝ` be `C²` at `φ x₀`,
nonnegative near `φ x₀`, zero at `φ x` for `x` near `x₀`, and with critical Hessian at `φ x₀`
positive on every vector outside the tangent image of `φ` at `x₀`. Then there are open sets
`V ∋ φ x₀` and `U₀ ∋ x₀`, a map `F : M → ℂ` smooth on `V` with `F ∘ φ = f` on `U₀`, and a
constant `C` with `‖∂̄ F x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g x v v` for `x ∈ V`, where `∂̄` is
`(ofComplexManifold E M).dbarFunction`. -/
theorem _root_.ContMDiffOn.exists_almostHolomorphic_extension_of_mem
    (hcard : Fintype.card ι = Module.finrank ℂ E)
    {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    (htr : IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x₀)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap))
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {f : (ι → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) {ρ₀ : M → ℝ}
    (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ (φ x₀)) (hρ0 : ∀ᶠ y in 𝓝 (φ x₀), 0 ≤ ρ₀ y)
    (hρφ : ∀ᶠ x in 𝓝 x₀, ρ₀ (φ x) = 0)
    (hpos : ∀ w ∉ LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap,
      0 < criticalHessian 𝓘(ℝ, E) ρ₀ (φ x₀) w w) :
    ∃ V, IsOpen V ∧ φ x₀ ∈ V ∧ ∃ U₀, IsOpen U₀ ∧ x₀ ∈ U₀ ∧ ∃ F : M → ℂ,
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F V ∧ EqOn (F ∘ φ) f U₀ ∧ ∃ C, ∀ x ∈ V, ∀ v,
        ‖(ofComplexManifold E M).dbarFunction F x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g.inner x v v := by
  obtain ⟨L, Ψ, hΨ, -, -, S, hSo, hz₀S, hΨre, P, hP, hSP, hPs, C₁, hC₁, G, hG, c, -, _, -, hGe⟩ :=
    hφ.exists_almostHolomorphic_complexification_chartAt hcard hU hx₀ htr g
      (N := k + 1) (by omega) hρ hρ0 hρφ hpos
  set p := φ x₀
  set e := chartAt E p
  have he : e ∈ atlas E M := chart_mem_atlas E p
  set q := EuclideanSpace.equiv ι ℝ
  set c₀ := complexEuclideanEquivRealProd ι
  set z₀ := c₀.symm (q.symm x₀, 0)
  have hz₀re : (c₀ z₀).2 = 0 := by simp [z₀]
  -- The extension `Q` of `f` through the local inverse `P.symm` of `Ψ`.
  have hPK : ∀ z ∈ S, ‖fderiv ℝ P.symm (P z)‖ ≤ C₁ := by rw [hP]; exact fun z hz ↦ (hC₁ z hz).1
  have hPC : ∀ z ∈ S, ‖conjWirtingerDeriv P z‖ ≤ C₁ * ‖(c₀ z).2‖ ^ (k + 1) := by
    rw [hP]; exact fun z hz ↦ (hC₁ z hz).2.1
  obtain ⟨S', -, hS'o, hz₀S', Q, hQ, hQf', C₂, hC₂⟩ :=
    exists_almostHolomorphic_extension_comp_symm P hPs hSo hSP
      (hP ▸ (hΨ.differentiable (by simp)).differentiableOn) hPK hPC (hU.preimage q.continuous)
      (hf.comp (s := q ⁻¹' U) q.contDiff.contDiffOn fun _ h ↦ h) (x₀ := q.symm x₀)
      (by simpa using hx₀) hz₀S
  rw [hP] at hQf' hC₂
  have hQf : ∀ᶠ x in 𝓝 x₀, Q (L (e (φ x))) = f x := by
    have hR : Tendsto (fun x ↦ c₀.symm (q.symm x, 0)) (𝓝 x₀) (𝓝 z₀) :=
      (c₀.symm.continuous.comp ((q.symm.continuous).prodMk continuous_const)).tendsto x₀
    filter_upwards [(q.symm.continuous.tendsto x₀).eventually hQf',
      hR.eventually (hSo.mem_nhds hz₀S)] with x hx hxS
    rw [hΨre (c₀.symm (q.symm x, 0)) hxS (by simp)] at hx
    simpa [c₀] using hx
  -- Near `p`, `g` bounds the derivative of the chart; the open set `V`.
  obtain ⟨B, -, hB⟩ := g.exists_pos_eventually_norm_mvfderiv_extChartAt_sq_le p
  rw [show (extChartAt 𝓘(ℝ, E) p : M → E) = e by simp [e]] at hB
  obtain ⟨V, hVs, hVo, hpV⟩ := _root_.mem_nhds_iff.1 (hB.and (hGe.and ((hG.eventually_mem
    (Metric.ball_mem_nhds z₀ one_pos)).and (hG.eventually_mem (hS'o.mem_nhds hz₀S')))))
  have hΛ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, EuclideanSpace ℂ ι) ∞ (fun x ↦ L (e x)) e.source :=
    (L.contDiff.restrict_scalars ℝ).contMDiff.comp_contMDiffOn
      (contMDiffOn_chart (I := 𝓘(ℝ, E)) (x := p))
  have hV₁ (x : M) (hx : x ∈ V) : L (e x) ∈ P.target := by
    obtain ⟨-, ⟨-, hzx, -, hzS, -⟩, -⟩ := hVs hx
    rw [← hzx, ← hP]
    exact P.map_source (hSP hzS)
  -- `F = Q ∘ L ∘ e` agrees with `f` along `φ` near `x₀`.
  obtain ⟨U₀, hU₀s, hU₀o, hx₀U₀⟩ := _root_.mem_nhds_iff.1 hQf
  refine ⟨V, hVo, hpV, U₀, hU₀o, hx₀U₀, fun x ↦ Q (L (e x)),
    hQ.contMDiffOn.comp (hΛ.mono fun x hx ↦ (hVs hx).2.1.1) hV₁, fun x hx ↦ hU₀s hx,
    (max C₂ 0) ^ 2 * ‖(L : E →L[ℂ] EuclideanSpace ℂ ι)‖ ^ 2 * c ^ k * B, fun x hx v ↦ ?_⟩
  obtain ⟨hTB, ⟨hxe, hzx, -, -, hcz, -⟩, hzb, hzS'⟩ := hVs hx
  set z := G x
  set t := ‖(c₀ z).2‖
  -- `∂̄ F` at `x` is `∂̄ Q` at `Ψ z = L (e x)`, after `L ∘ de`.
  have hQd : DifferentiableAt ℝ (fun w ↦ Q (L w)) (e x) :=
    ((hQ.differentiableOn (by simp)).differentiableAt (P.open_target.mem_nhds (hV₁ x hx))).comp _
      (L.differentiableAt.restrictScalars ℝ)
  have hdbar : (ofComplexManifold E M).dbarFunction (fun x ↦ Q (L (e x))) x v =
      conjWirtingerDeriv Q (Ψ z) (L (show E from mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v)) := by
    rw [← Function.comp_def (fun w ↦ Q (L w)) e,
      dbarFunction_ofComplexManifold_comp_apply_of_mdifferentiableAt
        (mdifferentiableAt_atlas he hxe) hQd,
      ← Function.comp_def Q L, conjWirtingerDeriv_comp_continuousLinearEquiv, hzx]
    -- `mfderiv e x v` lives in `TangentSpace 𝓘(ℝ, E) (e x)`, a type synonym of `E`, so
    -- `comp_apply` is applied with the vector given by unification rather than by `rw`.
    exact ContinuousLinearMap.comp_apply _ _ _
  -- The bounds: `∂̄ Q` at `Ψ z`, `ρ₀ x` from below, and `g` from below.
  have ht1 : t ≤ 1 := by
    have h := norm_complexEuclideanEquivRealProd_snd_le (z - z₀)
    rw [map_sub, Prod.snd_sub, hz₀re, sub_zero] at h
    exact h.trans (by simpa [dist_eq_norm] using (Metric.mem_ball.1 hzb).le)
  have hQz : ‖conjWirtingerDeriv Q (Ψ z)‖ ≤ max C₂ 0 * t ^ k :=
    (hC₂ z hzS').trans (mul_le_mul (le_max_left _ _)
      (pow_le_pow_of_le_one (norm_nonneg _) ht1 (Nat.le_succ k)) (by positivity)
      (le_max_right _ _))
  set w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e x v
  have hd1 : ‖(ofComplexManifold E M).dbarFunction (fun x ↦ Q (L (e x))) x v‖ ≤
      max C₂ 0 * t ^ k * (‖(L : E →L[ℂ] EuclideanSpace ℂ ι)‖ * ‖w‖) := by
    rw [hdbar]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (by gcongr; exact (L : E →L[ℂ] EuclideanSpace ℂ ι).le_opNorm w)
  have htk : (t ^ 2) ^ k ≤ (c * ρ₀ x) ^ k := pow_le_pow_left₀ (sq_nonneg t) hcz k
  calc ‖(ofComplexManifold E M).dbarFunction (fun x ↦ Q (L (e x))) x v‖ ^ 2
      ≤ (max C₂ 0 * t ^ k * (‖(L : E →L[ℂ] EuclideanSpace ℂ ι)‖ * ‖w‖)) ^ 2 := by gcongr
    _ = (max C₂ 0) ^ 2 * ‖(L : E →L[ℂ] EuclideanSpace ℂ ι)‖ ^ 2 * (t ^ 2) ^ k * ‖w‖ ^ 2 := by
      ring
    _ ≤ (max C₂ 0) ^ 2 * ‖(L : E →L[ℂ] EuclideanSpace ℂ ι)‖ ^ 2 * (c * ρ₀ x) ^ k *
        (B * g.inner x v v) := by
      have h0 : 0 ≤ (c * ρ₀ x) ^ k := (pow_nonneg (sq_nonneg t) k).trans htk
      gcongr
      exact hTB v
    _ = _ := by rw [mul_pow]; ring

/-- Let `Ψ : ℂⁿ → E` be smooth, meeting the chart `e` at `p` at a real point `z₀`, with
`‖∂̄ Ψ z‖ ≤ C₁ * ‖y‖ ^ (k + 1)` near `z₀`, and let `ρ₀` and `D : M → F` satisfy the hypotheses of
`exists_norm_conjWirtingerDeriv_comp_le_of_dbarFunction_le`, with `D` of class `C^(k + 1)` at `p`,
and both zero at `e⁻¹ (Ψ z)` for the real points `z` near `z₀`. Then near `z₀`,
`D ∘ e⁻¹ ∘ Ψ` is differentiable and is `O(‖y‖ ^ (k + 1))`, and its derivative is `O(‖y‖ ^ k)`. -/
private theorem exists_norm_comp_chartAt_symm_le_of_dbarFunction_le
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) {p : M} {k : ℕ}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {D : M → F} {ρ₀ : M → ℝ} {C C₁ : ℝ}
    (hD : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) (k + 1) D p) (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ p)
    (hρ0 : ∀ᶠ x in 𝓝 p, 0 ≤ ρ₀ x)
    (hDbar : ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖(ofComplexManifold E M).dbarFunction D x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g.inner x v v)
    {Ψ : EuclideanSpace ℂ ι → E} (hΨ : ContDiff ℝ ∞ Ψ) {z₀ : EuclideanSpace ℂ ι}
    (hΨz₀ : Ψ z₀ = chartAt E p p) (hz₀ : (complexEuclideanEquivRealProd ι z₀).2 = 0)
    (hre : ∀ᶠ z in 𝓝 z₀, (complexEuclideanEquivRealProd ι z).2 = 0 →
      ρ₀ ((chartAt E p).symm (Ψ z)) = 0 ∧ D ((chartAt E p).symm (Ψ z)) = 0)
    (hΨbar : ∀ᶠ z in 𝓝 z₀,
      ‖conjWirtingerDeriv Ψ z‖ ≤ C₁ * ‖(complexEuclideanEquivRealProd ι z).2‖ ^ (k + 1)) :
    ∃ U ∈ 𝓝 z₀, ∃ C', ∀ z ∈ U, DifferentiableAt ℝ (D ∘ (chartAt E p).symm ∘ Ψ) z ∧
      ‖D ((chartAt E p).symm (Ψ z))‖ ≤ C' * ‖(complexEuclideanEquivRealProd ι z).2‖ ^ (k + 1) ∧
      ‖fderiv ℝ (D ∘ (chartAt E p).symm ∘ Ψ) z‖ ≤
        C' * ‖(complexEuclideanEquivRealProd ι z).2‖ ^ k := by
  set e := chartAt E p
  have he : e ∈ atlas E M := chart_mem_atlas E p
  have hpe : p ∈ e.source := mem_chart_source E p
  -- The `∂̄` bound on `D` read through `Ψ` in the chart.
  have hχs : ((extChartAt 𝓘(ℝ, E) p).symm : E → M) = e.symm := by simp [e]
  obtain ⟨C₂, hC₂⟩ := exists_norm_conjWirtingerDeriv_comp_le_of_dbarFunction_le g k.le_succ
    (hD.of_le (by simp)) hρ hρ0 hDbar (by simp [hΨz₀, e]) (hΨ.contDiffAt.of_le (by simp)) hz₀
    (hre.mono fun z hz hz0 ↦ hχs ▸ (hz hz0).1) hΨbar
  rw [hχs] at hC₂
  -- `D' = D ∘ e⁻¹ ∘ Ψ` vanishes to order `k + 1` at the real points near `z₀`.
  set D' := D ∘ e.symm ∘ Ψ
  have hes : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ e.symm (e p) :=
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, E))
      (n := ∞) he)).contMDiffAt (e.open_target.mem_nhds (e.map_source hpe))
  have hDe : ContDiffAt ℝ (k + 1) (D ∘ e.symm) (Ψ z₀) := by
    rw [hΨz₀]
    exact contMDiffAt_iff_contDiffAt.1 (hD.comp_of_eq (hes.of_le (by simp)) (e.left_inv hpe))
  have hD' : ContDiffAt ℝ (k + 1) D' z₀ := by
    simpa only [D', Function.comp_assoc] using hDe.comp z₀ (hΨ.contDiffAt.of_le (by simp))
  obtain ⟨U₃, hU₃s, hU₃o, hz₀U₃⟩ := _root_.mem_nhds_iff.1
    ((hD'.eventually (by simp)).and (hre.and hC₂))
  obtain ⟨U', hU', C', hC'⟩ := exists_norm_iteratedFDeriv_le_of_norm_conjWirtingerDeriv_le hU₃o
    (fun z hz ↦ (hU₃s hz).1.contDiffWithinAt) (fun z hz hz0 ↦ ((hU₃s hz).2.1 hz0).2)
    (fun z hz ↦ (hU₃s hz).2.2) (isCompact_singleton (x := z₀))
    (singleton_subset_iff.2 hz₀U₃) (by simpa using hz₀)
  rw [nhdsSet_singleton] at hU'
  refine ⟨U₃ ∩ U', inter_mem (hU₃o.mem_nhds hz₀U₃) hU', C', fun z hz ↦
    ⟨(hU₃s hz.1).1.differentiableAt (by simp), ?_, ?_⟩⟩
  · have h := hC' z hz.2 0 (by omega)
    rwa [norm_iteratedFDeriv_zero, Nat.sub_zero] at h
  · have h := hC' z hz.2 1 (by omega)
    rwa [norm_iteratedFDeriv_one, Nat.add_sub_cancel] at h

/-- **Two almost holomorphic extensions along a totally real map differ to order `k + 1`.** Let
`M`, `g`, `φ`, `x₀`, `k` and `ρ₀` be as in `ContMDiffOn.exists_almostHolomorphic_extension_of_mem`,
and let `D : M → F` be `C^(k + 1)` at `φ x₀`, with `D (φ x) = 0` for `x` near `x₀` and
`‖∂̄ D x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g x v v` for `x` near `φ x₀`, where `∂̄` is
`(ofComplexManifold E M).dbarFunction`. Then there are an open set `V ∋ φ x₀` and a constant `C'`
with `‖D x‖ ^ 2 ≤ C' * ρ₀ x ^ (k + 1)` and `‖dD x v‖ ^ 2 ≤ C' * ρ₀ x ^ k * g x v v` for `x ∈ V`
and every tangent vector `v` at `x`. -/
theorem _root_.ContMDiffOn.exists_norm_sq_le_mul_pow_of_dbarFunction_le
    (hcard : Fintype.card ι = Module.finrank ℂ E)
    {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) {x₀ : ι → ℝ} (hx₀ : x₀ ∈ U)
    (htr : IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x₀)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap))
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (k : ℕ) {ρ₀ : M → ℝ}
    (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ (φ x₀)) (hρ0 : ∀ᶠ y in 𝓝 (φ x₀), 0 ≤ ρ₀ y)
    (hρφ : ∀ᶠ x in 𝓝 x₀, ρ₀ (φ x) = 0)
    (hpos : ∀ w ∉ LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x₀).toLinearMap,
      0 < criticalHessian 𝓘(ℝ, E) ρ₀ (φ x₀) w w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {D : M → F} {C : ℝ}
    (hD : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) (k + 1) D (φ x₀))
    (hDφ : ∀ᶠ x in 𝓝 x₀, D (φ x) = 0)
    (hDbar : ∀ᶠ x in 𝓝 (φ x₀), ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖(ofComplexManifold E M).dbarFunction D x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g.inner x v v) :
    ∃ V, IsOpen V ∧ φ x₀ ∈ V ∧ ∃ C', ∀ x ∈ V, ‖D x‖ ^ 2 ≤ C' * ρ₀ x ^ (k + 1) ∧
      ∀ v, ‖mvfderiv 𝓘(ℝ, E) D x v‖ ^ 2 ≤ C' * ρ₀ x ^ k * g.inner x v v := by
  -- A complexification `Ψ` of `φ` read in the chart, with `∂̄ (L⁻¹ ∘ Ψ) = O(‖y‖ ^ (k + 1))`.
  obtain ⟨L, Ψ, hΨ, hΨz₀, hreal, S, hSo, hz₀S, -, P, -, -, -, C₁, hC₁, G, hG, c, hc, K, hK,
    hGe⟩ := hφ.exists_almostHolomorphic_complexification_chartAt hcard hU hx₀ htr g
      (N := k + 1) (by omega) hρ hρ0 hρφ hpos
  set e := chartAt E (φ x₀)
  -- So `D' = D ∘ e⁻¹ ∘ L⁻¹ ∘ Ψ` is `O(‖y‖ ^ (k + 1))` and `dD'` is `O(‖y‖ ^ k)` on `U₃`.
  set D' := D ∘ e.symm ∘ fun z ↦ L.symm (Ψ z)
  obtain ⟨U₃, hU₃, C', hC'⟩ := exists_norm_comp_chartAt_symm_le_of_dbarFunction_le g hD hρ hρ0
    hDbar (Ψ := fun z ↦ L.symm (Ψ z)) ((L.symm.contDiff.restrict_scalars ℝ).comp hΨ)
    (by rw [hΨz₀, ContinuousLinearEquiv.symm_apply_apply]) (by simp)
    (hreal (fun y ↦ ρ₀ y = 0 ∧ D y = 0) (hρφ.and hDφ))
    (Filter.eventually_of_mem (hSo.mem_nhds hz₀S) fun z hz ↦ (hC₁ z hz).2.2)
  -- On an open `V ∋ φ x₀`, `D = D' ∘ G`, with `G x ∈ U₃`.
  obtain ⟨V, hVs, hVo, hpV⟩ := _root_.mem_nhds_iff.1 (hGe.and (hρ0.and (hG.eventually_mem hU₃)))
  have hDG (x : M) (hx : x ∈ V) : D =ᶠ[𝓝 x] D' ∘ G :=
    Filter.eventually_of_mem (hVo.mem_nhds hx) fun y hy ↦ by
      simp only [D', Function.comp_apply, (hVs hy).1.2.2.1]
  refine ⟨V, hVo, hpV, C' ^ 2 * c ^ (k + 1) + C' ^ 2 * c ^ k * K, fun x hx ↦ ?_⟩
  obtain ⟨⟨-, -, hΨ'z, -, hcz, hGd, hGK⟩, hρx, hzU₃⟩ := hVs hx
  set z := G x
  set t := ‖(complexEuclideanEquivRealProd ι z).2‖
  obtain ⟨hD'd, hC'0, hC'1⟩ := hC' z hzU₃
  have htk (j : ℕ) : (t ^ 2) ^ j ≤ c ^ j * ρ₀ x ^ j :=
    mul_pow c (ρ₀ x) j ▸ pow_le_pow_left₀ (sq_nonneg t) hcz j
  -- The bound on `D` itself.
  have h0 : ‖D x‖ ^ 2 ≤ C' ^ 2 * c ^ (k + 1) * ρ₀ x ^ (k + 1) := by
    calc ‖D x‖ ^ 2 ≤ (C' * t ^ (k + 1)) ^ 2 := by
          rw [← hΨ'z]; exact pow_le_pow_left₀ (norm_nonneg _) hC'0 2
      _ = C' ^ 2 * (t ^ 2) ^ (k + 1) := by ring
      _ ≤ C' ^ 2 * (c ^ (k + 1) * ρ₀ x ^ (k + 1)) := by gcongr; exact htk _
      _ = _ := by ring
  refine ⟨h0.trans ?_, fun v ↦ ?_⟩
  · nlinarith [mul_nonneg (by positivity : 0 ≤ C' ^ 2 * c ^ k * K) (pow_nonneg hρx (k + 1))]
  -- The bound on its derivative: `dD x = dD' (G x) ∘ dG x`.
  have hmf : mvfderiv 𝓘(ℝ, E) D x v = fderiv ℝ D' z (mvfderiv 𝓘(ℝ, E) G x v) := by
    rw [(hDG x hx).mvfderiv_eq]
    exact TauCeti.mvfderiv_comp_apply_of_differentiableAt hD'd hGd v
  have h1 : ‖mvfderiv 𝓘(ℝ, E) D x v‖ ^ 2 ≤ C' ^ 2 * c ^ k * K * (ρ₀ x ^ k * g.inner x v v) := by
    rw [hmf]
    calc ‖fderiv ℝ D' z (mvfderiv 𝓘(ℝ, E) G x v)‖ ^ 2
        ≤ (C' * t ^ k * ‖mvfderiv 𝓘(ℝ, E) G x v‖) ^ 2 := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
      _ = C' ^ 2 * (t ^ 2) ^ k * ‖mvfderiv 𝓘(ℝ, E) G x v‖ ^ 2 := by ring
      _ ≤ C' ^ 2 * (c ^ k * ρ₀ x ^ k) * (K * g.inner x v v) := by
          gcongr
          · exact htk k
          · exact hGK v
      _ = _ := by ring
  refine h1.trans ?_
  nlinarith [mul_nonneg (by positivity : 0 ≤ C' ^ 2 * c ^ (k + 1))
    (mul_nonneg (pow_nonneg hρx k) (g.inner_self_nonneg x v))]

end Extension

end SymplecticGeometry

end
