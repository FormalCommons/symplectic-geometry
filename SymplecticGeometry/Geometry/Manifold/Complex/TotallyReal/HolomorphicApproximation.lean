/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.LinearAlgebra.TotallyReal.Basic
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import Mathlib.Topology.VectorBundle.Riemannian
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.Complex.Dbar.Existence
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.TotallyReal
import SymplecticGeometry.Geometry.Manifold.Complex.SublevelDomain
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.GluedExtension
import SymplecticGeometry.Geometry.Manifold.Complex.WeightedPointwise
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Existence

/-!
# Holomorphic approximation on a totally real set

Let `M` be a Hausdorff, second countable complex manifold of complex dimension `n`, and
`φ : ℝⁿ → M` smooth and injective on an open set `U`, with maximal totally real tangent images
at the points of a compact `K ⊆ U`. Every `f : ℝⁿ → ℂ` smooth on `U` is approximated on `K`, in
value and first derivative, by `F ∘ φ` for an `F` holomorphic near `φ '' K`
(`ContMDiffOn.exists_mdifferentiableOn_near`).

## The argument

This is the route of Harvey and Wells. Fix a smooth Riemannian metric on `M` and its volume, and
let `k = n + 1`.

* A nonnegative smooth `ρ₀`, strictly plurisubharmonic near `φ '' K` and vanishing along `φ`
  (`ContMDiffOn.exists_contMDiff_isManifoldStrictlyPlurisubharmonicAt_of_isMaximalTotallyReal`),
  gives an extension `F₀` of `f` along `φ` with `|∂̄ F₀|² ≤ C ρ₀ ^ k`
  (`ContMDiffOn.exists_almostHolomorphic_extension`).
* A relatively compact open `Ω ⊇ φ '' K` with a strictly plurisubharmonic `ρ ≥ ρ₀`, constant on
  its frontier and equal to `ρ₀` near `φ '' K`
  (`exists_isOpen_eqOn_frontier_of_isManifoldStrictlyPlurisubharmonicAt`), carries Hörmander's
  `L²` estimate (`exists_mdifferentiableOn_lintegral_sub_le`): for large `t` there is `H_t`
  holomorphic on `Ω` with `∫_Ω |F₀ - H_t|² e^{-tρ}` at most a constant times
  `t⁻¹ ∫_Ω ρ ^ k e^{-tρ}`, which is `O(t ^ (-k - 1))` since `s ^ k e^{-ts} ≤ k! / t ^ k`
  (`TauCeti.pow_mul_exp_neg_mul_le`).
* The pointwise bounds of
  `IsCompact.exists_norm_sub_sq_le_and_norm_fderiv_comp_sub_sq_le_of_setLIntegral_le`, along `φ`,
  then bound `|H_t - F₀|²` and `‖d((H_t - F₀) ∘ φ)‖²` on `K` by a constant times `t⁻¹`, and
  `F₀ ∘ φ = f` near `K`, so `F = H_t` for a large `t` does.

## References

* R. Harvey, R. O. Wells, *Holomorphic approximation and hyperfunction theory on a `C¹` totally
  real submanifold of a complex manifold*, Math. Ann. 197 (1972).
* L. Hörmander, J. Wermer, *Uniform approximation on compact sets in `Cⁿ`*, Math. Scand. 23
  (1968).
* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open Bundle Filter MeasureTheory Module Set TauCeti TauCeti.SmoothAlmostComplexStructure
open scoped ContDiff ENNReal Manifold Topology

namespace SymplecticGeometry

variable {ι E M : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

attribute [local instance] TauCeti.ComplexManifold.isManifold_real

omit [FiniteDimensional ℂ E] in
/-- The bound on `∂̄ F₀` given by `ContMDiffOn.exists_almostHolomorphic_extension`, in the form
that `exists_mdifferentiableOn_lintegral_sub_le` takes: the factor `4` accounts for the `2⁻¹` of
`norm_dbarFunction_apply`, and `ρ₀` is replaced by a larger `ρ`. -/
private theorem norm_mvfderiv_add_sq_le
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hg : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v = ‖v‖ ^ 2)
    {F₀ : M → ℂ} {ρ₀ ρ : M → ℝ} {S : Set M} {C : ℝ} {k : ℕ}
    (hC : ∀ x ∈ S, ∀ v, ‖(ofComplexManifold E M).dbarFunction F₀ x v‖ ^ 2 ≤
      C * ρ₀ x ^ k * g.inner x v v)
    {x : M} (hx : x ∈ S) (h0 : 0 ≤ ρ₀ x) (hle : ρ₀ x ≤ ρ x) (v : TangentSpace 𝓘(ℝ, E) x) :
    ‖mvfderiv 𝓘(ℝ, E) F₀ x v + Complex.I • mvfderiv 𝓘(ℝ, E) F₀ x
        (ofComplexManifold E M x v)‖ ^ 2 ≤ 4 * max C 0 * ρ x ^ k * ‖v‖ ^ 2 := by
  have h := hC x hx v
  rw [norm_dbarFunction_apply, mul_pow, hg] at h
  have hk : ρ₀ x ^ k ≤ ρ x ^ k := pow_le_pow_left₀ h0 hle k
  have h' : C * ρ₀ x ^ k ≤ max C 0 * ρ x ^ k :=
    mul_le_mul (le_max_left C 0) hk (pow_nonneg h0 k) (le_max_right _ _)
  have h'' := mul_le_mul_of_nonneg_right h' (sq_nonneg ‖v‖)
  linarith

/-- The right-hand side of Hörmander's estimate for the bound `b = B ρ ^ k`, when `t` is large
compared with `A`: since `ρ ^ k e^{-tρ} ≤ k! t⁻¹ ^ k`, it is at most `D t⁻¹ ^ (k + 1)` with
`D = 2 max C' 0 · B k! · μ Ω`. -/
private theorem ofReal_div_mul_setLIntegral_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Ω : Set X} (hΩ : MeasurableSet Ω) (hμΩ : μ Ω ≠ ⊤) {ρ : X → ℝ} (hρ0 : ∀ x, 0 ≤ ρ x)
    {A C' B t : ℝ} (hB : 0 ≤ B) (ht0 : 0 < t) (htA : t / 2 ≤ t - A) (k : ℕ) :
    ENNReal.ofReal (C' / (t - A)) *
        ∫⁻ x in Ω, ENNReal.ofReal (B * ρ x ^ k * Real.exp (-(t * ρ x))) ∂μ ≤
      ENNReal.ofReal (2 * max C' 0 * (B * k.factorial) * (μ Ω).toReal * t⁻¹ ^ (k + 1)) := by
  have hC'0 : 0 ≤ max C' 0 := le_max_right _ _
  have hpt : ∀ x ∈ Ω, ENNReal.ofReal (B * ρ x ^ k * Real.exp (-(t * ρ x))) ≤
      ENNReal.ofReal (B * k.factorial * t⁻¹ ^ k) := by
    intro x _
    refine ENNReal.ofReal_le_ofReal ?_
    have h : ρ x ^ k * Real.exp (-(t * ρ x)) ≤ k.factorial * t⁻¹ ^ k := by
      simpa [div_eq_mul_inv, neg_mul] using pow_mul_exp_neg_mul_le ht0 (hρ0 x) k
    have := mul_le_mul_of_nonneg_left h hB
    linarith
  set m := (μ Ω).toReal
  have hC'le : C' / (t - A) ≤ 2 * max C' 0 * t⁻¹ := by
    calc C' / (t - A) ≤ max C' 0 / (t - A) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (by linarith)
      _ ≤ max C' 0 / (t / 2) := div_le_div_of_nonneg_left hC'0 (by positivity) htA
      _ = _ := by field_simp
  calc _ ≤ ENNReal.ofReal (2 * max C' 0 * t⁻¹) *
        (ENNReal.ofReal (B * k.factorial * t⁻¹ ^ k) * μ Ω) := by
        gcongr
        rw [← setLIntegral_const]
        exact setLIntegral_mono' hΩ hpt
    _ = ENNReal.ofReal (2 * max C' 0 * t⁻¹ * (B * k.factorial * t⁻¹ ^ k) * m) := by
        rw [← ENNReal.ofReal_toReal hμΩ, ← ENNReal.ofReal_mul (by positivity), ← mul_assoc,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
    _ = _ := by
        congr 1
        ring

variable [T2Space M]

/-- Steps (a)–(c) of the argument, for a smooth Riemannian metric `g` on `M` and its volume:
an open `Ω ⊇ φ '' K`, an extension `F₀` of `f` along `φ` near `K` with `∂̄ F₀ = 0` on
`φ '' K`, and a weight `ρ ≥ 0` vanishing on `φ '' K`, such that for every large `t` some `H`
holomorphic on `Ω` has `∫_Ω ‖F₀ - H‖² e^{-tρ}` at most `D t⁻¹ ^ (n + 2)`. -/
private theorem exists_lintegral_le_inv_pow
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E]
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hg : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v = ‖v‖ ^ 2)
    (hcard : Fintype.card ι = finrank ℂ E)
    {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) (hinj : InjOn φ U) {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ x ∈ K, IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).toLinearMap))
    {f : (ι → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ Ω, IsOpen Ω ∧ φ '' K ⊆ Ω ∧ ∃ F₀ : M → ℂ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ F₀ ∧
      (∃ U₀, IsOpen U₀ ∧ K ⊆ U₀ ∧ EqOn (F₀ ∘ φ) f U₀) ∧
      (∀ p ∈ φ '' K, (ofComplexManifold E M).dbarFunction F₀ p = 0) ∧
      ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∀ p ∈ φ '' K, ρ p = 0) ∧
      ∃ D T : ℝ, 0 ≤ D ∧ ∀ t, T ≤ t → ∃ H : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) H Ω ∧
        ∫⁻ x in Ω, ‖F₀ x - H x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(t * ρ x)))
            ∂riemannianVolume 𝓘(ℝ, E) M ≤ ENNReal.ofReal (D * t⁻¹ ^ (finrank ℂ E + 2)) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  set n := finrank ℂ E
  set k := n + 1
  set P := φ '' K
  have hP : IsCompact P := hK.image_of_continuousOn (hφ.continuousOn.mono hKU)
  -- The function `ρ₀`.
  obtain ⟨ρ₀, hρ₀, hρ₀0, V, hVo, hPV, hρ₀V, hρ₀φ, hpos⟩ :=
    hφ.exists_contMDiff_isManifoldStrictlyPlurisubharmonicAt_of_isMaximalTotallyReal
      (by rw [finrank_fintype_fun_eq_card, hcard]) hU hK hKU (hinj.mono hKU) htr
  have hρ₀P : ∀ p ∈ P, ρ₀ p = 0 := by
    rintro _ ⟨x, hx, rfl⟩; exact (hρ₀φ x hx).self_of_nhds
  -- The extension `F₀`.
  obtain ⟨V', hV'o, hPV', F₀, hF₀, ⟨U₀, hU₀o, hKU₀, hF₀f⟩, C, hC⟩ :=
    hφ.exists_almostHolomorphic_extension hcard hU hinj hK hKU htr g hf k
      (fun x _ ↦ (hρ₀.of_le (by simp)).contMDiffAt) (fun x _ ↦ Eventually.of_forall hρ₀0)
      hρ₀φ hpos
  -- The domain `Ω` and the weight `ρ`.
  obtain ⟨ρ, hρ, hρ₀ρ, hρρ₀, Ω, hΩ, hPΩ, hΩc, hΩV, c, -, hρc, hfr, hsp⟩ :=
    exists_isOpen_eqOn_frontier_of_isManifoldStrictlyPlurisubharmonicAt (n := ⊤) (by simp)
      hρ₀ hρ₀0 (hVo.inter hV'o) (fun x hx ↦ hρ₀V x hx.1) hP (subset_inter hPV hPV') hρ₀P
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x ↦ (hρ₀0 x).trans (hρ₀ρ x)
  have hρP : ∀ p ∈ P, ρ p = 0 := fun p hp ↦
    ((eventually_nhdsSet_iff_forall.1 hρρ₀ p hp).self_of_nhds).trans (hρ₀P p hp)
  -- `∂̄ F₀` vanishes on `P`, where `ρ₀` does.
  have hF₀P : ∀ p ∈ P, (ofComplexManifold E M).dbarFunction F₀ p = 0 := by
    intro p hp
    ext v
    have h := hC p (hPV' hp) v
    rw [hρ₀P p hp, zero_pow (Nat.succ_ne_zero n), mul_zero, zero_mul] at h
    simpa using h
  -- Hörmander's estimate on `Ω`, with `b = 4 max C 0 ρ ^ k`.
  set C₁ := max C 0
  obtain ⟨A, C', hsol⟩ := exists_mdifferentiableOn_lintegral_sub_le hΩ hΩc isOpen_univ
    (subset_univ _) hρ.contMDiffOn hsp hρc fun x hx ↦ hfr hx
  have hb : ∀ x ∈ Ω, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖mvfderiv 𝓘(ℝ, E) F₀ x v + Complex.I • mvfderiv 𝓘(ℝ, E) F₀ x
          (ofComplexManifold E M x v)‖ ^ 2 ≤ 4 * C₁ * ρ x ^ k * ‖v‖ ^ 2 := fun x hx ↦
    norm_mvfderiv_add_sq_le g hg hC (hΩV (subset_closure hx)).2 (hρ₀0 x) (hρ₀ρ x)
  -- The volume of `Ω` and the constant `D` of the weighted bound `D t⁻¹ ^ (k + 1)`.
  set μ := riemannianVolume 𝓘(ℝ, E) M
  have hμΩ : μ Ω ≠ ⊤ := (measure_mono subset_closure).trans_lt hΩc.measure_lt_top |>.ne
  set D := 2 * max C' 0 * (4 * C₁ * k.factorial) * (μ Ω).toReal
  have hD : 0 ≤ D := by
    have : 0 ≤ max C' 0 := le_max_right _ _
    have : 0 ≤ (μ Ω).toReal := ENNReal.toReal_nonneg
    positivity
  refine ⟨Ω, hΩ, hPΩ, F₀, hF₀, ⟨U₀, hU₀o, hKU₀, hF₀f⟩, hF₀P, ρ, hρ, hρ0, hρP, D, 2 * |A| + 1, hD,
    fun t htA ↦ ?_⟩
  have ht0 : 0 < t := by linarith [abs_nonneg A]
  have hAt : A < t := by linarith [le_abs_self A, abs_nonneg A]
  obtain ⟨H, hH, hint⟩ := hsol t hAt univ isOpen_univ (subset_univ _) F₀ hF₀.contMDiffOn
    (fun x ↦ 4 * C₁ * ρ x ^ k) hb
  exact ⟨H, hH, hint.trans (ofReal_div_mul_setLIntegral_le hΩ.measurableSet hμΩ hρ0
    (by positivity) ht0 (by linarith [le_abs_self A]) k)⟩

/-- The approximation, for a smooth Riemannian metric `g` on `M` and its volume: the pointwise
bounds along `φ` and the choice of `t`. -/
private theorem exists_mdifferentiableOn_near_of_riemannian
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
    [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E]
    [BorelSpace E]
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (hg : ∀ x (v : TangentSpace 𝓘(ℝ, E) x), g.inner x v v = ‖v‖ ^ 2)
    (hcard : Fintype.card ι = finrank ℂ E)
    {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) (hinj : InjOn φ U) {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ x ∈ K, IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).toLinearMap))
    {f : (ι → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V, IsOpen V ∧ φ '' K ⊆ V ∧ ∃ F : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) F V ∧
      ∀ x ∈ K, ‖F (φ x) - f x‖ < ε ∧ ‖fderiv ℝ (F ∘ φ) x - fderiv ℝ f x‖ < ε := by
  obtain ⟨Ω, hΩ, hPΩ, F₀, hF₀, ⟨U₀, hU₀o, hKU₀, hF₀f⟩, hF₀P, ρ, hρ, hρ0, hρP, D, T, hD, hH⟩ :=
    exists_lintegral_le_inv_pow g hg hcard hU hφ hinj hK hKU htr hf
  set n := finrank ℂ E
  -- The pointwise bounds along `φ`.
  obtain ⟨A₂, t₀, hpw⟩ :=
    hK.exists_norm_sub_sq_le_and_norm_fderiv_comp_sub_sq_le_of_setLIntegral_le isOpen_univ hΩ
      (subset_univ _) hPΩ (hF₀.contMDiffOn.of_le (by simp)) hF₀P
      (hρ.contMDiffOn.of_le (by simp)) (fun x _ ↦ hρ0 x) hρP hU (hφ.of_le (by simp)) hKU
      subset_rfl
  -- Choose `t ≥ max t₀ (max T 1)` with `max A₂ 0 * (D + 1) * t⁻¹ < ε ^ 2`.
  set B := max A₂ 0 * (D + 1)
  set t₁ := max t₀ (max T 1)
  set t := max t₁ (B / ε ^ 2) + 1
  have ht₁ : t₁ ≤ t := by linarith [le_max_left t₁ (B / ε ^ 2)]
  have ht1 : 1 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht₁
  have ht0 : 0 < t := one_pos.trans_le ht1
  have hBt : B * t⁻¹ < ε ^ 2 := by
    have hlt : B / ε ^ 2 < t := by linarith [le_max_right t₁ (B / ε ^ 2)]
    rw [div_lt_iff₀ (by positivity)] at hlt
    rw [← div_eq_mul_inv, div_lt_iff₀ ht0]
    linarith
  obtain ⟨H, hH, hint⟩ := hH t (((le_max_left _ _).trans (le_max_right _ _)).trans ht₁)
  refine ⟨Ω, hΩ, hPΩ, H, hH, fun x hx ↦ ?_⟩
  obtain ⟨hval, hder⟩ :=
    hpw t ((le_max_left _ _).trans ht₁) H hH (D * t⁻¹ ^ (n + 2)) (by positivity) hint x hx
  -- With `a = D t⁻¹ ^ (n + 2)`, both bounds are at most `(D + 1) t⁻¹`.
  have hi : t⁻¹ ^ 2 ≤ t⁻¹ := by
    rw [sq]; exact mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ ht1)
  have h1 : t ^ n * (D * t⁻¹ ^ (n + 2)) + t⁻¹ ^ 2 ≤ (D + 1) * t⁻¹ := by
    have : t ^ n * t⁻¹ ^ (n + 2) = t⁻¹ ^ 2 := by
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
    rw [mul_left_comm, this]
    nlinarith
  have h2 : t ^ (n + 1) * (D * t⁻¹ ^ (n + 2)) + t⁻¹ ≤ (D + 1) * t⁻¹ := by
    have : t ^ (n + 1) * t⁻¹ ^ (n + 2) = t⁻¹ := by
      rw [pow_succ _ (n + 1), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ht0.ne', one_pow, one_mul]
    rw [mul_left_comm, this]
    linarith
  have hA₂ (u : ℝ) (hu : 0 ≤ u) (hle : u ≤ (D + 1) * t⁻¹) : A₂ * u ≤ B * t⁻¹ := by
    calc A₂ * u ≤ max A₂ 0 * u := mul_le_mul_of_nonneg_right (le_max_left _ _) hu
      _ ≤ max A₂ 0 * ((D + 1) * t⁻¹) := mul_le_mul_of_nonneg_left hle (le_max_right _ _)
      _ = _ := by simp only [B]; ring
  -- `F₀ ∘ φ = f` near `x`.
  have hxU₀ : x ∈ U₀ := hKU₀ hx
  rw [show F₀ (φ x) = f x from hF₀f hxU₀] at hval
  rw [(Filter.eventuallyEq_of_mem (hU₀o.mem_nhds hxU₀) hF₀f).fderiv_eq] at hder
  constructor
  · refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 ?_
    exact hval.trans_lt ((hA₂ _ (by positivity) h1).trans_lt hBt)
  · refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le two_ne_zero).1 ?_
    exact hder.trans_lt ((hA₂ _ (by positivity) h2).trans_lt hBt)

/-- **Holomorphic approximation on a totally real set.** Let `M` be a Hausdorff, second
countable complex manifold whose complex dimension is `n = Fintype.card ι`, and
`φ : ℝⁿ → M` smooth and injective on an open set `U`, with maximal totally real tangent images
at the points of a compact `K ⊆ U`. For every `f : ℝⁿ → ℂ` smooth on `U` and every `ε > 0`,
there are an open `V ⊇ φ '' K` and `F : M → ℂ` holomorphic on `V` such that, at every point `x`
of `K`, `F (φ x)` is within `ε` of `f x` and the real derivative of `F ∘ φ` at `x` is within `ε`
of that of `f`. -/
theorem _root_.ContMDiffOn.exists_mdifferentiableOn_near [SecondCountableTopology M]
    (hcard : Fintype.card ι = finrank ℂ E)
    {φ : (ι → ℝ) → M} {U : Set (ι → ℝ)} (hU : IsOpen U)
    (hφ : ContMDiffOn 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) ∞ φ U) (hinj : InjOn φ U) {K : Set (ι → ℝ)}
    (hK : IsCompact K) (hKU : K ⊆ U)
    (htr : ∀ x ∈ K, IsMaximalTotallyReal
      ((ofComplexManifold E M).almostComplexStructureAt (φ x)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) φ x).toLinearMap))
    {f : (ι → ℝ) → ℂ} (hf : ContDiffOn ℝ ∞ f U) {ε : ℝ} (hε : 0 < ε) :
    ∃ V, IsOpen V ∧ φ '' K ⊆ V ∧ ∃ F : M → ℂ, MDifferentiableOn 𝓘(ℂ, E) 𝓘(ℂ) F V ∧
      ∀ x ∈ K, ‖F (φ x) - f x‖ < ε ∧ ‖fderiv ℝ (F ∘ φ) x - fderiv ℝ f x‖ < ε := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨g⟩ := nonempty_contMDiffRiemannianMetric (IB := 𝓘(ℝ, E)) (n := ⊤) (F := E)
    (E := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
    IsContMDiffRiemannianBundle.isContinuousRiemannianBundle_tangentSpace
  -- The inner product of the tangent spaces is `g`'s by the choice of the `RiemannianBundle`.
  exact exists_mdifferentiableOn_near_of_riemannian g.toContinuousRiemannianMetric
    (fun x v ↦ real_inner_self_eq_norm_sq v) hcard hU hφ hinj hK hKU htr hf hε

end SymplecticGeometry

end
