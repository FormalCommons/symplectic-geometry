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

import SymplecticGeometry.Analysis.Calculus.IteratedFDeriv.ImaginaryCoordinate
import SymplecticGeometry.Analysis.Complex.Wirtinger.Comp
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.AlmostHolomorphic
import SymplecticGeometry.Geometry.Manifold.Riemannian.PartialDiffeomorph
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback
import TauCeti.Topology.VectorBundle.Riemannian.Basic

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
It also reads a bound on `∂̄` by a power of such a function, on a complex manifold, first in a
chart and then through a map into the chart as a bound by a power of the imaginary coordinate.

## Main results

* `SymplecticGeometry.exists_almostHolomorphic_complexification`: for `ψ : ℝⁿ → ℂⁿ` and
  `f : ℝⁿ → ℂ` smooth near `x₀`, with the complex-linear extension of `dψ x₀` invertible, a
  smooth `Ψ : ℂⁿ → ℂⁿ` equal to `ψ` at the real points near `x₀ + i 0`, and a map `Q` smooth
  near the image of `Ψ` with `Q ∘ ψ = f` near `x₀`, such that `∂̄ Ψ` at `x + i y` and `∂̄ Q` at
  `Ψ (x + i y)` are `O(‖y‖ ^ N)`. The map `Ψ` is the truncated Taylor extension
  `SymplecticGeometry.taylorExtension N` of a globally smooth map that agrees with `ψ` near `x₀`
  (Tau Ceti's `ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional`), and `Q` is the
  Taylor extension of `f` composed with the local inverse of `Ψ` from Tau Ceti's
  `TauCeti.ContDiffOn.exists_openPartialHomeomorph`. Its conjugate Wirtinger derivative is
  bounded by `OpenPartialHomeomorph.norm_conjWirtingerDeriv_comp_symm_le`, with the
  derivatives of `Q` and of the local inverse kept bounded near `Ψ (x₀ + i 0)` by continuity.
  The construction is that of `SymplecticGeometry.exists_localInverse_comp_taylorExtension`,
  with the inverse taken of the Taylor extension and not of the map extended.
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
* `SymplecticGeometry.eventually_norm_conjWirtingerDeriv_comp_extChartAt_symm_sq_le`: on a
  complex manifold with a continuous Riemannian metric `g`, a bound
  `‖∂̄ D (v)‖ ^ 2 ≤ C * ρ₀ ^ k * g(v, v)` near `p`, with `D` differentiable and `ρ₀ ≥ 0`, gives
  `‖∂̄ (D ∘ χ.symm)‖ ^ 2 ≤ K * ρ₀ ^ k` near `χ p` in the extended chart `χ` at `p`. The
  `∂̄` of the chart reading is that of `D` on the images of the inverse chart
  (Tau Ceti's `TauCeti.conjWirtingerDeriv_comp_apply_of_mdifferentiableAt`, the inverse chart
  being holomorphic), and the inverse chart has bounded differential for `g` on a compact ball
  (`PartialDiffeomorph.exists_mul_norm_le_norm_mfderiv_symm_le`).
* `SymplecticGeometry.exists_norm_conjWirtingerDeriv_comp_le_of_dbarFunction_le`: the same
  bound read through a map `Ψ : ℂⁿ → E` into the chart, `C²` at a real point `z₀` where it
  meets `χ p`, with `ρ₀ ∘ χ.symm ∘ Ψ` zero at the real points and `∂̄ Ψ = O(‖y‖ ^ N)`: for
  `k ≤ N`, `∂̄ (D ∘ χ.symm ∘ Ψ) = O(‖y‖ ^ k)` near `z₀`. By the chain rule
  `TauCeti.norm_conjWirtingerDeriv_comp_le_of_differentiableAt`, it is bounded by the `∂̄` of
  `D ∘ χ.symm` at `Ψ z`, whose square is `O(ρ₀ ^ k)`, plus a bounded multiple of `∂̄ Ψ z`; and
  `ρ₀ ∘ χ.symm ∘ Ψ ≤ A ‖y‖ ^ 2`, by
  `SymplecticGeometry.exists_le_mul_norm_sq_of_nonneg_of_eq_zero`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

namespace SymplecticGeometry

open TauCeti Topology
open scoped ContDiff Manifold

variable {ι' : Type*} [Fintype ι']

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
  set z₀ := e.symm (x₀, 0)
  -- Globally smooth maps `ψ'` and `f'` that agree with `ψ` and `f` on `ball x₀ δ`.
  obtain ⟨ψ', hψ', -, hψψ'⟩ := ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional
    (n := ⊤) hψ (hU.mem_nhds hx₀)
  obtain ⟨f', hf', -, hff'⟩ := ContDiffOn.exists_contDiff_eventuallyEq_of_finiteDimensional
    (n := ⊤) hf (hU.mem_nhds hx₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hψψ'.and hff')
  set Ψ := taylorExtension N ψ'
  set T := taylorExtension N f'
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_taylorExtension (by
    rwa [← WithTop.coe_natCast, ← WithTop.coe_add, top_add])
  have hT : ContDiff ℝ ∞ T := contDiff_taylorExtension (by
    rwa [← WithTop.coe_natCast, ← WithTop.coe_add, top_add])
  have hψN : ContDiff ℝ (N + 1) ψ' := hψ'.of_le (mod_cast le_top)
  have hfN : ContDiff ℝ (N + 1) f' := hf'.of_le (mod_cast le_top)
  have hdΨ : fderiv ℝ Ψ z₀ = ContinuousLinearMap.complexExtension ι' _ (fderiv ℝ ψ x₀) := by
    rw [fderiv_taylorExtension_ofReal hN hψN, hψψ'.fderiv_eq]
  -- `P`: the local homeomorphism of the inverse function theorem, `P.symm` the local inverse.
  obtain ⟨A, hA⟩ := hinv
  obtain ⟨P, hP, hz₀P, -, hPc⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
    hΨ.contDiffOn isOpen_univ (mem_univ z₀) (by simp) (hA.trans hdΨ.symm)
  have hPΨ : ∀ z, P z = Ψ z := fun z ↦ by rw [hP]
  set Q := T ∘ P.symm
  have hQ : ContDiffOn ℝ ∞ Q P.target := hT.comp_contDiffOn hPc
  have hdPs : ContinuousOn (fderiv ℝ P.symm) P.target :=
    hPc.continuousOn_fderiv_of_isOpen P.open_target (by simp)
  have hdQ : ContinuousOn (fderiv ℝ Q) P.target :=
    hQ.continuousOn_fderiv_of_isOpen P.open_target (by simp)
  have hΨz₀ : Ψ z₀ ∈ P.target := hPΨ z₀ ▸ P.map_source hz₀P
  -- Bounds on `∂̄ Ψ` and `∂̄ T` over the compact ball of radius `δ / 2`.
  obtain ⟨C₁, hC₁⟩ := norm_conjWirtingerDeriv_taylorExtension_le hψN
    (isCompact_closedBall x₀ (δ / 2))
  obtain ⟨C₂, hC₂⟩ := norm_conjWirtingerDeriv_taylorExtension_le hfN
    (isCompact_closedBall x₀ (δ / 2))
  -- `S`: an open set around `z₀` on which the derivatives of `P.symm` and of `Q` at `Ψ z` stay
  -- bounded by `K`.
  set K := max (‖fderiv ℝ P.symm (Ψ z₀)‖ + 1) (‖fderiv ℝ Q (Ψ z₀)‖ + 1)
  have hcont := hΨ.continuous.continuousAt (x := z₀)
  have hball2 : ∀ᶠ z in 𝓝 z₀, (e z).1 ∈ ball x₀ (δ / 2) := by
    have h : (e z₀).1 = x₀ := by simp [z₀]
    have hc : ContinuousAt (fun z ↦ (e z).1) z₀ := e.continuous.fst.continuousAt
    exact hc.preimage_mem_nhds (h ▸ isOpen_ball.mem_nhds (mem_ball_self (by positivity)))
  have hev : ∀ᶠ z in 𝓝 z₀, z ∈ P.source ∧ (e z).1 ∈ ball x₀ (δ / 2) ∧
      ‖fderiv ℝ P.symm (Ψ z)‖ < ‖fderiv ℝ P.symm (Ψ z₀)‖ + 1 ∧
      ‖fderiv ℝ Q (Ψ z)‖ < ‖fderiv ℝ Q (Ψ z₀)‖ + 1 :=
    (P.open_source.eventually_mem hz₀P).and (hball2.and
      ((((hdPs.continuousAt (P.open_target.mem_nhds hΨz₀)).comp hcont).norm.eventually
        (gt_mem_nhds (lt_add_one _))).and
      (((hdQ.continuousAt (P.open_target.mem_nhds hΨz₀)).comp hcont).norm.eventually
        (gt_mem_nhds (lt_add_one _)))))
  obtain ⟨S, hSs, hSo, hz₀S⟩ := _root_.mem_nhds_iff.1 hev
  have hzS : ∀ z ∈ S, z ∈ P.source ∧ (e z).1 ∈ ball x₀ (δ / 2) ∧
      ‖fderiv ℝ P.symm (Ψ z)‖ ≤ K ∧ ‖fderiv ℝ Q (Ψ z)‖ ≤ K := fun z hz ↦
    ⟨(hSs hz).1, (hSs hz).2.1, (hSs hz).2.2.1.le.trans (le_max_left _ _),
      (hSs hz).2.2.2.le.trans (le_max_right _ _)⟩
  have hball' : ∀ x ∈ ball x₀ (δ / 2), ψ' x = ψ x ∧ f' x = f x := fun x hx ↦
    hball (ball_subset_ball (by linarith) hx)
  set a := max C₁ 0
  set b := max C₂ 0
  refine ⟨S, hSo, hz₀S, Ψ, hΨ, hdΨ, hdΨ ▸ ⟨A, hA⟩, fun z hz hz0 ↦ ?_, P.target, P.open_target,
    ?_, Q, hQ, ?_, a + (b + K * a) * K, fun z hz ↦ ?_⟩
  · -- At the real points, `Ψ` is `ψ' = ψ`.
    calc Ψ z = Ψ (e.symm ((e z).1, 0)) := by
          rw [complexEuclideanEquivRealProd_symm_fst_zero_of_snd_eq_zero hz0]
      _ = ψ (e z).1 := (taylorExtension_ofReal N ψ' _).trans (hball' _ (hzS z hz).2.1).1
  · rintro _ ⟨z, hz, rfl⟩
    rw [← hPΨ]
    exact P.map_source (hzS z hz).1
  · -- `Q (ψ x) = T (x + i 0) = f' x = f x` near `x₀`.
    have hofR : Filter.Tendsto (fun x ↦ e.symm (x, 0)) (𝓝 x₀) (𝓝 z₀) :=
      (e.symm.continuous.comp (Continuous.prodMk_left 0)).tendsto x₀
    filter_upwards [hofR.eventually (P.open_source.eventually_mem hz₀P),
      isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ))] with x hxP hxb
    obtain ⟨h1, h2⟩ := hball' x hxb
    have hx : ψ x = P (e.symm (x, 0)) := by
      rw [hPΨ, ← h1]; exact (taylorExtension_ofReal N ψ' x).symm
    simp only [hx, Q, Function.comp_apply, P.left_inv hxP]
    exact (taylorExtension_ofReal N f' x).trans h2
  obtain ⟨hzP, hzb, hKs, hKQ⟩ := hzS z hz
  set t := ‖(e z).2‖
  have h1 : ‖conjWirtingerDeriv Ψ z‖ ≤ a * t ^ N :=
    (hC₁ z (ball_subset_closedBall hzb)).trans (by gcongr; exact le_max_left _ _)
  have h2 : ‖conjWirtingerDeriv T z‖ ≤ b * t ^ N :=
    (hC₂ z (ball_subset_closedBall hzb)).trans (by gcongr; exact le_max_left _ _)
  refine ⟨?_, h1.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))⟩
  -- `Q = T ∘ P.symm`, and `dP.symm (Ψ z)` inverts `dΨ z`.
  have hPsd : DifferentiableAt ℝ P.symm (P z) :=
    (hPc.contDiffAt (P.open_target.mem_nhds (P.map_source hzP))).differentiableAt (by simp)
  have hb := P.norm_conjWirtingerDeriv_comp_symm_le hzP (hP ▸ hΨ.differentiable (by simp) z) hPsd
    (hT.differentiable (by simp) z)
  rw [hP] at hb
  calc _ ≤ (b * t ^ N + K * (a * t ^ N)) * K := by grw [hb, h1, h2, hKQ, hKs]
    _ ≤ _ := by nlinarith [show 0 ≤ a * t ^ N by positivity]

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


section Dbar

open Bundle Filter Set SmoothAlmostComplexStructure

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **A `∂̄` bound by a function, read in a chart.** Let `M` be a complex manifold modelled on a
finite-dimensional `E`, with a continuous Riemannian metric `g`, and let `χ` be the extended chart
at `p`. If `D` is differentiable and `ρ₀ ≥ 0` near `p`, and
`‖∂̄ D (v)‖ ^ 2 ≤ C * ρ₀ x ^ k * g_x(v, v)` for `x` near `p`, `∂̄` being `dbarFunction` for the
almost complex structure of `M`, then there is `K` with
`‖∂̄ (D ∘ χ.symm) u‖ ^ 2 ≤ K * ρ₀ (χ.symm u) ^ k` for `u` near `χ p`. -/
theorem eventually_norm_conjWirtingerDeriv_comp_extChartAt_symm_sq_le
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {p : M} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {D : M → F} {ρ₀ : M → ℝ}
    {k : ℕ} {C : ℝ} (hD : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) D x)
    (hρ0 : ∀ᶠ x in 𝓝 p, 0 ≤ ρ₀ x)
    (hDbar : ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖(ofComplexManifold E M).dbarFunction D x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g.inner x v v) :
    ∃ K, ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℝ, E) p p),
      ‖conjWirtingerDeriv (D ∘ (extChartAt 𝓘(ℝ, E) p).symm) u‖ ^ 2 ≤
        K * ρ₀ ((extChartAt 𝓘(ℝ, E) p).symm u) ^ k := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  have hκ : extChartAt 𝓘(ℝ, E) p = extChartAt 𝓘(ℂ, E) p := by
    rw [← modelWithCornersSelf_restrictScalars (𝕜 := ℝ) (𝕜' := ℂ),
      ModelWithCorners.extChartAt_restrictScalars]
  set χ := extChartAt 𝓘(ℝ, E) p
  set u₀ := χ p
  have hu₀ : u₀ ∈ χ.target := mem_extChartAt_target p
  have hχc : ContinuousAt χ.symm u₀ :=
    ((contMDiffOn_extChartAt_symm (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hu₀)).continuousAt
  -- A compact ball `B` around `u₀` in the chart target, over which the hypotheses hold.
  have hev : ∀ᶠ u in 𝓝 u₀, u ∈ χ.target ∧ MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) D (χ.symm u) ∧
      0 ≤ ρ₀ (χ.symm u) ∧
      ∀ v : TangentSpace 𝓘(ℝ, E) (χ.symm u),
        ‖(ofComplexManifold E M).dbarFunction D (χ.symm u) v‖ ^ 2 ≤
          C * ρ₀ (χ.symm u) ^ k * g.inner (χ.symm u) v v :=
    ((isOpen_extChartAt_target p).eventually_mem hu₀).and
      (hχc.eventually (by rw [extChartAt_to_inv p]; exact hD.and (hρ0.and hDbar)))
  obtain ⟨r, hr, hrB⟩ := Metric.eventually_nhds_iff_ball.1 hev
  set ψ := extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  have hBψ : Metric.closedBall u₀ (r / 2) ⊆ ψ.target := fun u hu ↦ by
    rw [extChartPartialDiffeomorph_target, (isOpen_extChartAt_target p).interior_eq]
    exact (hrB u (Metric.closedBall_subset_ball (by linarith) hu)).1
  -- `dχ⁻¹` is bounded by `B₁` on the ball, for the norm of `g`.
  obtain ⟨_, B₁, _, hB₁⟩ := ψ.exists_mul_norm_le_norm_mfderiv_symm_le (by simp)
    (isCompact_closedBall u₀ (r / 2)) hBψ
  have hψs : ⇑ψ.symm = χ.symm := funext (extChartPartialDiffeomorph_symm_apply 𝓘(ℝ, E) ∞ p)
  rw [hψs] at hB₁
  set Cp := max C 0
  set B₁' := max B₁ 0
  have hgn : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x, g.inner x v v = ‖v‖ ^ 2 := fun x v ↦ by
    rw [g.toRiemannianMetric.norm_eq_sqrt_inner x v, g.toRiemannianMetric_inner,
      Real.sq_sqrt (g.inner_self_nonneg x v)]
  refine ⟨Cp * B₁' ^ 2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds u₀ (half_pos hr)] with u hu
  have hu' := Metric.ball_subset_closedBall hu
  obtain ⟨hut, hDd, hρu, hDu⟩ := hrB u (Metric.closedBall_subset_ball (by linarith) hu')
  -- `χ.symm` is holomorphic, since `χ` is also the extended chart of the complex manifold.
  have hχd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) χ.symm u := by
    rw [hκ] at hut ⊢
    exact (mdifferentiableOn_extChartAt_symm (x := p) u hut).mdifferentiableAt
      ((isOpen_extChartAt_target p).mem_nhds hut)
  have : 0 ≤ ρ₀ (χ.symm u) ^ k := pow_nonneg hρu k
  -- `∂̄ (D ∘ χ.symm) u w` is `∂̄ D (dχ⁻¹ w)`.
  have hw : ∀ w, ‖conjWirtingerDeriv (D ∘ χ.symm) u w‖ ≤
      Real.sqrt (Cp * ρ₀ (χ.symm u) ^ k) * B₁' * ‖w‖ := fun w ↦ by
    rw [conjWirtingerDeriv_comp_apply_of_mdifferentiableAt hχd hDd, mul_assoc]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ B₁' * ‖w‖), ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ?_
    refine (hDu _).trans ?_
    rw [hgn]
    gcongr
    · exact le_max_left _ _
    · exact (hB₁ u hu' w).2.trans (by gcongr; exact le_max_left _ _)
  calc _ ≤ (Real.sqrt (Cp * ρ₀ (χ.symm u) ^ k) * B₁') ^ 2 := by
        gcongr
        exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) hw
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring

/-- **A `∂̄` bound by `ρ₀`, read through a complexification as a bound in the imaginary
coordinate.** Let `M` be a complex manifold modelled on a finite-dimensional `E`, with a continuous
Riemannian metric `g`, let `χ` be the extended chart at `p`, and let `k ≤ N`. Let `ρ₀ : M → ℝ` be
`C²` at `p` and nonnegative near `p`, and `D : M → ℂ` be `C¹` at `p`, with
`‖∂̄ D (v)‖ ^ 2 ≤ C * ρ₀ x ^ k * g_x(v, v)` for `x` near `p`, `∂̄` being `dbarFunction` for the
almost complex structure of `M`. Let `Ψ : ℂⁿ → E` be `C²` at a real point `z₀` with
`Ψ z₀ = χ p`, such that `ρ₀ (χ.symm (Ψ z)) = 0` at the real points `z` near `z₀`, and
`‖∂̄ Ψ z‖ ≤ C₁ * ‖y‖ ^ N` for `z = x + i y` near `z₀`. Then there is `C'` with
`‖∂̄ (D ∘ χ.symm ∘ Ψ) z‖ ≤ C' * ‖y‖ ^ k` for `z` near `z₀`. -/
theorem exists_norm_conjWirtingerDeriv_comp_le_of_dbarFunction_le
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {p : M} {D : M → ℂ} {ρ₀ : M → ℝ} {k N : ℕ} (hkN : k ≤ N) {C C₁ : ℝ}
    (hD : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) 1 D p) (hρ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ p)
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
  obtain ⟨K, hK⟩ := eventually_norm_conjWirtingerDeriv_comp_extChartAt_symm_sq_le g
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
  -- Bounds on the derivatives of `D ∘ χ.symm` at `Ψ z` and of `Ψ` at `z`, and `‖y‖ < 1`.
  have hdD := ((hD'.fderiv_right (m := 0) le_rfl).continuousAt.tendsto.comp hΨt).norm
  have hdΨ := (hΨ.fderiv_right (m := 0) (by norm_num)).continuousAt
  have hy : ContinuousAt (fun z ↦ ‖(e z).2‖) z₀ := (e.continuous.snd.norm).continuousAt
  set B₂ := ‖fderiv ℝ (D ∘ χ.symm) u₀‖ + 1
  set B₃ := ‖fderiv ℝ Ψ z₀‖ + 1
  set A' := max A 0
  set C₁' := max C₁ 0
  set K' := Real.sqrt (max K 0 * A' ^ k)
  refine ⟨K' * B₃ + B₂ * C₁', ?_⟩
  filter_upwards [hU, hρ0', hΨt.eventually hK, hΨbar, hΨt.eventually (hD'.eventually (by simp)),
    hΨ.eventually (by simp), hdD.eventually (gt_mem_nhds (lt_add_one _)),
    hdΨ.norm.eventually (gt_mem_nhds (lt_add_one _)),
    hy.eventually (gt_mem_nhds (show ‖(e z₀).2‖ < 1 by simp [hz₀]))] with
    z hzU hρu hzK hzΨ hzD hzΨd hzB₂ hzB₃ hz1
  set t := ‖(e z).2‖
  have : 0 ≤ ρ₀ (χ.symm (Ψ z)) ^ k := pow_nonneg hρu k
  have hρA : ρ₀ (χ.symm (Ψ z)) ≤ A' * t ^ 2 :=
    (hA z hzU).trans (by gcongr; exact le_max_left _ _)
  have h1 : ‖conjWirtingerDeriv (D ∘ χ.symm) (Ψ z)‖ ≤ K' * t ^ k := by
    rw [show K' * t ^ k = Real.sqrt (max K 0 * (A' * t ^ 2) ^ k) by
      rw [mul_pow, ← pow_mul, mul_comm 2 k, pow_mul, ← mul_assoc, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]]
    refine Real.le_sqrt_of_sq_le (hzK.trans ?_)
    gcongr
    exact le_max_left _ _
  have h2 : ‖fderiv ℝ (D ∘ χ.symm) (Ψ z)‖ ≤ B₂ := hzB₂.le
  have h3 : ‖fderiv ℝ Ψ z‖ ≤ B₃ := hzB₃.le
  have htN : t ^ N ≤ t ^ k := pow_le_pow_of_le_one (norm_nonneg _) hz1.le hkN
  have h4 : ‖conjWirtingerDeriv Ψ z‖ ≤ C₁' * t ^ k :=
    hzΨ.trans (by gcongr; exact le_max_left _ _)
  -- The chain rule for `∂̄`.
  rw [← Function.comp_assoc]
  calc _ ≤ ‖conjWirtingerDeriv (D ∘ χ.symm) (Ψ z)‖ * ‖fderiv ℝ Ψ z‖ +
        ‖fderiv ℝ (D ∘ χ.symm) (Ψ z)‖ * ‖conjWirtingerDeriv Ψ z‖ :=
        norm_conjWirtingerDeriv_comp_le_of_differentiableAt (hzD.differentiableAt one_ne_zero)
          (hzΨd.differentiableAt (by norm_num))
    _ ≤ K' * t ^ k * B₃ + B₂ * (C₁' * t ^ k) := by grw [h1, h2, h3, h4]
    _ = _ := by ring

end Dbar

end SymplecticGeometry

end
