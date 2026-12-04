/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import SymplecticGeometry.Analysis.InnerProductSpace.Euclidean.ComplexExtension
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import TauCeti.Analysis.InnerProductSpace.Euclidean.Complex
public import TauCeti.Geometry.Manifold.Morse.Hessian

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import SymplecticGeometry.Analysis.Calculus.SliceLowerBound
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.Surround.AlmostHolomorphic
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import SymplecticGeometry.Analysis.Complex.Wirtinger.Comp
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Almost holomorphic extensions along a totally real map

For a finite type `ι'`, write a point `z` of `EuclideanSpace ℂ ι'` as `x + i y`, with `x` and
`y` the two components of Tau Ceti's `TauCeti.complexEuclideanEquivRealProd ι' z`, and call `z`
real when `y = 0`. This file compares a nonnegative function with the square of the imaginary
coordinate near the real points where it vanishes, and builds an almost holomorphic
complexification of a map `ψ : ℝⁿ → ℂⁿ` whose derivative at a point has a maximal totally real
image, with an almost holomorphic extension through it of a function on `ℝⁿ`.

## Main results

* `SymplecticGeometry.exists_le_mul_norm_sq_of_nonneg_of_eq_zero`: a real function `r` that is
  `C²` and nonnegative on an open set `S`, and zero at the real points of `S`, satisfies
  `r (x + i y) ≤ C * ‖y‖ ^ 2` on a neighbourhood of any compact set of real points of `S`.
  The real points of `S` are local minima of `r`, so the derivative of `r` vanishes there as
  well (`IsLocalMin.fderiv_eq_zero`), and the bound is the case of order one of
  `SymplecticGeometry.exists_norm_iteratedFDeriv_le_of_iteratedFDeriv_eq_zero`, the Taylor
  estimate in the imaginary direction.
* `SymplecticGeometry.exists_mul_norm_sq_le_of_nonneg_of_eq_zero`: the matching lower bound
  `c * ‖y‖ ^ 2 ≤ r (x + i y)`, with `c > 0`, near a real point `z₀` of `S` at which the second
  derivative of `r` is positive on the nonzero imaginary vectors. In the coordinates `(x, y)`
  the real points of `S` are local minima of `r`, so `r` is critical along the slice `y = 0`,
  and the bound is the slice lemma
  `ContDiffAt.exists_pos_eventually_mul_norm_snd_sq_le_sub`, with the second derivative moved
  across the change of coordinates by Tau Ceti's
  `ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply`.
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
* `SymplecticGeometry.exists_mul_norm_sq_le_comp_of_criticalHessian_pos`: the same lower bound
  for `ρ₀ ∘ Ψ`, where `Ψ : EuclideanSpace ℂ ι' → M` is `C²` at a real point `z₀`, and
  `ρ₀ : M → ℝ` is `C²` at `Ψ z₀` and nonnegative near it, with `ρ₀ ∘ Ψ` zero at the real
  points near `z₀`. Its hypothesis is on `M`: the critical Hessian of `ρ₀` at `Ψ z₀` is positive
  off a subspace `L` (in the application, the tangent image of a totally real map), and the
  injective derivative `dΨ` maps the real vectors onto a space containing `L`. The point `Ψ z₀`
  is a local minimum, hence a critical point, of `ρ₀`, so the second derivative of `ρ₀ ∘ Ψ` at
  `z₀` is the critical Hessian of `ρ₀` on the image vectors (Tau Ceti's
  `TauCeti.criticalHessian_comp_apply`), and `dΨ` sends no nonzero imaginary vector into `L`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

namespace SymplecticGeometry

open TauCeti Topology
open scoped ContDiff Manifold

variable {ι' : Type*} [Fintype ι']

/-- **Quadratic upper bound in the imaginary coordinate.** Let `r : ℂⁿ → ℝ` be `C²` and
nonnegative on an open set `S`, and zero at the real points `x + i 0` of `S`. For every compact
set `L` of real points contained in `S`, there are a neighbourhood `U` of `L` and a constant `C`
with `r (x + i y) ≤ C * ‖y‖ ^ 2` for `x + i y ∈ U`. -/
theorem exists_le_mul_norm_sq_of_nonneg_of_eq_zero {r : EuclideanSpace ℂ ι' → ℝ}
    {S L : Set (EuclideanSpace ℂ ι')} (hS : IsOpen S) (hr : ContDiffOn ℝ 2 r S)
    (hr0 : ∀ z ∈ S, 0 ≤ r z)
    (hre : ∀ z ∈ S, (complexEuclideanEquivRealProd ι' z).2 = 0 → r z = 0)
    (hL : IsCompact L) (hLS : L ⊆ S) (hLre : ∀ z ∈ L, (complexEuclideanEquivRealProd ι' z).2 = 0) :
    ∃ U ∈ 𝓝ˢ L, ∃ C, ∀ z ∈ U, r z ≤ C * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ 2 := by
  obtain ⟨U, hU, C, hC⟩ := exists_norm_iteratedFDeriv_le_of_iteratedFDeriv_eq_zero (N := 1)
    hS hr hL hLS hLre fun x hx hxre j hj ↦ by
      have hx0 := hre x hx hxre
      interval_cases j
      · ext; simp [hx0]
      · have hmin : IsLocalMin r x :=
          Filter.mem_of_superset (hS.mem_nhds hx) fun z hz ↦ hx0 ▸ hr0 z hz
        ext; simp [iteratedFDeriv_one_apply, hmin.fderiv_eq_zero]
  refine ⟨U, hU, C, fun z hz ↦ (le_abs_self _).trans ?_⟩
  simpa using hC z hz 0 (Nat.zero_le _)

/-- **Quadratic lower bound in the imaginary coordinate.** Let `r : ℂⁿ → ℝ` be `C²` and
nonnegative on an open set `S`, and zero at the real points `x + i 0` of `S`. If at a real point
`z₀ ∈ S` the second derivative of `r` is positive on every nonzero imaginary vector `i v`, then
there are a neighbourhood `U` of `z₀` and a constant `c > 0` with `c * ‖y‖ ^ 2 ≤ r (x + i y)` for
`x + i y ∈ U`. -/
theorem exists_mul_norm_sq_le_of_nonneg_of_eq_zero {r : EuclideanSpace ℂ ι' → ℝ}
    {S : Set (EuclideanSpace ℂ ι')} {z₀ : EuclideanSpace ℂ ι'} (hS : IsOpen S)
    (hr : ContDiffOn ℝ 2 r S) (hr0 : ∀ z ∈ S, 0 ≤ r z)
    (hre : ∀ z ∈ S, (complexEuclideanEquivRealProd ι' z).2 = 0 → r z = 0) (hz₀ : z₀ ∈ S)
    (hz₀re : (complexEuclideanEquivRealProd ι' z₀).2 = 0)
    (hpos : ∀ v, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ r) z₀
      ((complexEuclideanEquivRealProd ι').symm (0, v))
      ((complexEuclideanEquivRealProd ι').symm (0, v))) :
    ∃ U ∈ 𝓝 z₀, ∃ c > 0, ∀ z ∈ U, c * ‖(complexEuclideanEquivRealProd ι' z).2‖ ^ 2 ≤ r z := by
  set e := complexEuclideanEquivRealProd ι'
  -- Work with `f = r ∘ e.symm` on `ℝⁿ × ℝⁿ`, near the point `(a₀, 0) = e z₀`.
  set a₀ := (e z₀).1
  have he₀ : e.symm (a₀, 0) = z₀ := by rw [← hz₀re]; exact e.symm_apply_apply z₀
  have hf : ContDiffAt ℝ 2 (r ∘ e.symm) (a₀, 0) :=
    (hr.contDiffAt (he₀ ▸ hS.mem_nhds hz₀)).comp _ e.symm.contDiff.contDiffAt
  -- The real points of `S` are local minima of `r`, so `f` is critical along the slice.
  have hcrit : ∀ᶠ a in 𝓝 a₀, fderiv ℝ (r ∘ e.symm) (a, 0) = 0 := by
    have hmk : Filter.Tendsto (fun a ↦ e.symm (a, 0)) (𝓝 a₀) (𝓝 z₀) :=
      he₀ ▸ (e.symm.continuous.comp (Continuous.prodMk_left 0)).tendsto a₀
    filter_upwards [hmk.eventually (hS.eventually_mem hz₀)] with a ha
    have hra : r (e.symm (a, 0)) = 0 := hre _ ha (by simp)
    have hmin : IsLocalMin r (e.symm (a, 0)) :=
      Filter.mem_of_superset (hS.mem_nhds ha) fun z hz ↦ hra ▸ hr0 z hz
    rw [e.symm.comp_right_fderiv, hmin.fderiv_eq_zero, ContinuousLinearMap.zero_comp]
  obtain ⟨c, hc, hcb⟩ := hf.exists_pos_eventually_mul_norm_snd_sq_le_sub hcrit fun w hw ↦ by
    rw [e.symm.fderiv_fderiv_comp_right_apply_apply, he₀]
    exact hpos w hw
  -- Pull the bound back along `e`; there `r z₀ = 0`.
  have hez₀ : e z₀ = (a₀, 0) := Prod.ext rfl hz₀re
  refine ⟨_, (hez₀ ▸ e.continuous.tendsto z₀) hcb, c, hc, fun z hz ↦ ?_⟩
  have hrz₀ : r z₀ = 0 := hre z₀ hz₀ hz₀re
  simpa [he₀, hrz₀] using hz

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

end SymplecticGeometry

end
