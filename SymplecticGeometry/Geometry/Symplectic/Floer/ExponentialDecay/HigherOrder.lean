/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.Geometry.Symplectic.AlmostComplex
import Mathlib.Analysis.Calculus.ContDiff.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Equation
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Compactness.Uniform
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Bounds on every derivative of a Floer half-cylinder

Let `V` be a finite-dimensional real normed space, and let
`J' : ℝ → V → AlmostComplexStructure V` and `X' : ℝ × V → V` be of class `C^m` on
`univ ×ˢ ball 0 r` and `1`-periodic in `t`. Let `v : ℝ × ℝ → V` be `C¹` on the half-cylinder
`s > a`, solve Floer's equation `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there, stay in
`closedBall 0 r'` with `r' < r`, and have bounded first derivative there. This file shows that
the `m`-th derivative of `v` is bounded on every smaller half-cylinder `s ≥ b`, `b > a`, and
the same at the other end.

## Main results

* `SymplecticGeometry.Floer.exists_norm_iteratedFDeriv_le_of_floer_atTop`: the bound on
  `‖D^m v (s, t)‖` for `s ≥ b`, uniformly in `t`.
* `SymplecticGeometry.Floer.exists_norm_iteratedFDeriv_le_of_floer_atBot`: the bound for
  `s ≤ b` when `v` solves the equation for `s < a` and `b < a`.

## The argument

The proof is by contradiction, through the compactness theorem for the nonlinear
Cauchy–Riemann equation with gradient bounds,
`TauCeti.exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le`.
Read on `ℂ` through `Complex.equivRealProdCLM`, the map `w = v ∘ equivRealProdCLM` solves
`∂ₛw + A ∂ₜw = f` (`SymplecticGeometry.Floer.fderiv_one_add_eq_of_floer`). If `‖D^m v‖` were
unbounded on `s ≥ b`, there would be centres `c n` with `(c n).re ≥ b` and
`‖D^m w (c n)‖ → ∞`. The translates `w (· + c n)` solve, on the disc of radius `b - a` about
`0`, the equation with data `J'` and `X'` translated in `t` by `(c n).im`; by periodicity this
translation may be taken in `[0, 1)`, and along a subsequence it converges, so that the data
converge in `C^m` on compact sets. The data are only defined over `ball 0 r`; composing them
with a smooth map `V → ball 0 r` that is the identity on `closedBall 0 r'`
(`TauCeti.exists_contDiff_cutoff_self`) extends them without changing the equation, as in
`TauCeti.forall_le_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_contDiffOn`. The
translates take values in the compact `closedBall 0 r'` and have bounded derivatives, so a
subsequence converges in `C^m` on compact subsets of the disc, and `D^m w (c n)` stays bounded
along it: a contradiction.

At the other end, the reflection `(s, t) ↦ (-s, -t)` turns a solution for `s < a` into one for
`s > -a`, with data `J'(-t, ·)` and `-X'(-t, ·)`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Theorem 4.1.1 and Appendix B.4][McDuffSalamon2012]
-/

public section

open Complex Filter Metric Set Topology TauCeti

namespace SymplecticGeometry

namespace Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J' : ℝ → V → AlmostComplexStructure V} {X' : ℝ × V → V} {v : ℝ × ℝ → V} {a : ℝ}

/-- The first step of `exists_norm_iteratedFDeriv_le_of_floer_atTop`: data `G` and `H` on all of
`ℂ × V`, of class `C^m`, with `G q * G q = -1`, such that every translate `u = w (· + c)` of
`w = v ∘ equivRealProdCLM` solves `∂ₛu + G(z + τ i, u) ∂ₜu = H(z + τ i, u)` at each `z` with
`(z + c).re > a`, where `τ` is the fractional part of `c.im`. -/
private theorem exists_contDiff_fderiv_translate_add_eq_of_floer {r r' : ℝ} {m : ℕ}
    (hr' : r' < r)
    (hJ : ContDiffOn ℝ m
      (fun p : ℝ × V ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ m X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (heq : ∀ s t, a < s → fderiv ℝ v (s, t) (1, 0) +
      J' t (v (s, t)) (fderiv ℝ v (s, t) (0, 1) - X' (t, v (s, t))) = 0)
    (hvr : ∀ s t, a < s → ‖v (s, t)‖ ≤ r') :
    ∃ (G : ℂ × V → V →L[ℝ] V) (H : ℂ × V → V), ContDiff ℝ m G ∧ ContDiff ℝ m H ∧
      (∀ q, G q * G q = -1) ∧ ∀ c z : ℂ, a < (z + c).re →
        fderiv ℝ (fun y ↦ (v ∘ equivRealProdCLM) (y + c)) z 1 +
            G (z + ((Int.fract c.im : ℝ) : ℂ) * I, (v ∘ equivRealProdCLM) (z + c))
              (fderiv ℝ (fun y ↦ (v ∘ equivRealProdCLM) (y + c)) z I) =
          H (z + ((Int.fract c.im : ℝ) : ℂ) * I, (v ∘ equivRealProdCLM) (z + c)) := by
  -- A smooth map into `ball 0 r` that is the identity on `closedBall 0 r'`.
  have hr'0 : 0 ≤ r' := (norm_nonneg _).trans (hvr (a + 1) 0 (by linarith))
  obtain ⟨d, hd, hdr, hdId, -⟩ := exists_contDiff_cutoff_self (0 : V)
    (r := (r' + r) / 2) (ε := r) (by linarith) (by linarith)
  have hdId' (x : V) (hx : ‖x‖ ≤ r') : d x = x :=
    hdId x (mem_closedBall_zero_iff.2 (hx.trans (by linarith)))
  -- The data, extended to all of `ℂ × V`.
  set Ĵ : ℝ × V → V →L[ℝ] V :=
    fun p ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap
  have hmaps : ∀ q : ℂ × V, (q.1.im, d q.2) ∈ (univ ×ˢ ball (0 : V) r) :=
    fun q ↦ ⟨mem_univ _, hdr _⟩
  have hin : ContDiff ℝ m fun q : ℂ × V ↦ (q.1.im, d q.2) :=
    (imCLM.contDiff.comp contDiff_fst).prodMk ((hd.of_le (by simp)).comp contDiff_snd)
  refine ⟨fun q ↦ Ĵ (q.1.im, d q.2), fun q ↦ Ĵ (q.1.im, d q.2) (X' (q.1.im, d q.2)),
    hJ.comp_contDiff hin hmaps,
    (hJ.comp_contDiff hin hmaps).clm_apply (hX.comp_contDiff hin hmaps),
    fun q ↦ ContinuousLinearMap.ext fun x ↦ by simp [Ĵ, AlmostComplexStructure.apply_apply],
    fun c z hz ↦ ?_⟩
  -- By periodicity, a translation by `c.im` in `t` is one by its fractional part.
  have hfract (y : ℝ) : y + c.im = y + Int.fract c.im + (⌊c.im⌋ : ℤ) * 1 := by
    simp only [Int.fract, mul_one]; ring
  have hJt (y : ℝ) (x : V) : J' (y + c.im) x = J' (y + Int.fract c.im) x := by
    rw [hfract]
    exact (show Function.Periodic (fun t ↦ J' t x) 1 from fun t ↦ hJper t x).int_mul _ _
  have hXt (y : ℝ) (x : V) : X' (y + c.im, x) = X' (y + Int.fract c.im, x) := by
    rw [hfract]
    exact (show Function.Periodic (fun t ↦ X' (t, x)) 1 from fun t ↦ hXper t x).int_mul _ _
  have h := fderiv_one_add_eq_of_floer (heq _ _ hz)
  have hwu : v ((z + c).re, (z + c).im) = (v ∘ equivRealProdCLM) (z + c) := by simp
  have hd' : d ((v ∘ equivRealProdCLM) (z + c)) = (v ∘ equivRealProdCLM) (z + c) :=
    hdId' _ (by rw [← hwu]; exact hvr _ _ hz)
  rw [hwu, add_im, hJt, hXt] at h
  beta_reduce
  rw [fderiv_comp_add_right, hd']
  simpa [Ĵ] using h

omit [FiniteDimensional ℝ V] in
/-- The second step of `exists_norm_iteratedFDeriv_le_of_floer_atTop`: a translate
`u = w (· + c)` of `w = v ∘ equivRealProdCLM` is `C¹` near each `z` with `(z + c).re > a`, and
there `‖u z‖ ≤ r'` and `‖Du z‖ ≤ M ‖equivRealProdCLM‖`. -/
private theorem contDiffAt_translate_and_norm_le_of_floer {r' M : ℝ}
    (hv : ContDiffOn ℝ 1 v (Ioi a ×ˢ univ)) (hvr : ∀ s t, a < s → ‖v (s, t)‖ ≤ r')
    (hdv : ∀ s t, a < s → ‖fderiv ℝ v (s, t)‖ ≤ M) {c z : ℂ} (hz : a < (z + c).re) :
    ContDiffAt ℝ 1 (fun y ↦ (v ∘ equivRealProdCLM) (y + c)) z ∧
      ‖(v ∘ equivRealProdCLM) (z + c)‖ ≤ r' ∧
      ‖fderiv ℝ (fun y ↦ (v ∘ equivRealProdCLM) (y + c)) z‖ ≤
        M * ‖(equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ := by
  set L : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  have hL : L (z + c) = ((z + c).re, (z + c).im) := by simp [L]
  refine ⟨?_, by simpa [hL] using hvr _ _ hz, ?_⟩
  · have hU : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
    exact ((hv.contDiffAt (hU.mem_nhds (by rw [hL]; exact ⟨hz, mem_univ _⟩))).comp _
      L.contDiff.contDiffAt).comp z (contDiffAt_id.add contDiffAt_const)
  · rw [fderiv_comp_add_right, L.comp_right_fderiv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [hL]
    exact hdv _ _ hz

/-- The compactness step of `exists_norm_iteratedFDeriv_le_of_floer_atTop`: for centres
`(s n, t n)` with `s n ≥ b`, the `m`-th derivatives of `w = v ∘ equivRealProdCLM` at these centres
converge along a subsequence. -/
private theorem exists_subseq_tendsto_iteratedFDeriv_of_floer {r r' M b : ℝ} {m : ℕ}
    (hm : 0 < m) (hr' : r' < r) (hab : a < b)
    (hJ : ContDiffOn ℝ m
      (fun p : ℝ × V ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ m X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hv : ContDiffOn ℝ 1 v (Ioi a ×ˢ univ))
    (heq : ∀ s t, a < s → fderiv ℝ v (s, t) (1, 0) +
      J' t (v (s, t)) (fderiv ℝ v (s, t) (0, 1) - X' (t, v (s, t))) = 0)
    (hvr : ∀ s t, a < s → ‖v (s, t)‖ ≤ r')
    (hdv : ∀ s t, a < s → ‖fderiv ℝ v (s, t)‖ ≤ M) {s t : ℕ → ℝ} (hs : ∀ n, b ≤ s n) :
    ∃ (ψ : ℕ → ℕ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin m ↦ ℂ) V), StrictMono ψ ∧
      Tendsto (fun n ↦ iteratedFDeriv ℝ m (v ∘ equivRealProdCLM)
        (equivRealProdCLM.symm (s (ψ n), t (ψ n)))) atTop (𝓝 T) := by
  obtain ⟨G, H, hG, hH, hG2, hequ⟩ :=
    exists_contDiff_fderiv_translate_add_eq_of_floer hr' hJ hX hJper hXper heq hvr
  have hu := fun {c z : ℂ} (hz : a < (z + c).re) ↦
    contDiffAt_translate_and_norm_le_of_floer hv hvr hdv hz
  set c : ℕ → ℂ := fun n ↦ equivRealProdCLM.symm (s n, t n)
  -- The translates of `w`, on the disc `Ω` of radius `b - a` about `0`.
  set Ω : TopologicalSpace.Opens ℂ := ⟨ball 0 (b - a), isOpen_ball⟩
  have hΩ (n : ℕ) (z : ℂ) (hz : z ∈ (Ω : Set ℂ)) : a < (z + c n).re := by
    have h1 : ‖z‖ < b - a := mem_ball_zero_iff.1 hz
    have h2 := neg_abs_le z.re
    have h3 := abs_re_le_norm z
    have h4 : (c n).re = s n := by simp [c]
    rw [add_re, h4]; linarith [hs n]
  -- Their data are `G` and `H` translated by `σ` in `t`.
  set τ : ℕ → ℝ := fun n ↦ Int.fract (c n).im
  set Jσ : ℝ → ℂ → V → V →L[ℝ] V := fun σ z x ↦ G (z + (σ : ℂ) * I, x)
  set ησ : ℝ → ℂ → V → V := fun σ z x ↦ H (z + (σ : ℂ) * I, x)
  have hJσ (σ : ℝ) : (fun q : ℂ × V ↦ Jσ σ q.1 q.2) = fun q ↦ G (q + ((σ : ℂ) * I, 0)) :=
    funext fun q ↦ by simp only [Jσ]; congr 1; ext <;> simp
  have hησ (σ : ℝ) : (fun q : ℂ × V ↦ ησ σ q.1 q.2) = fun q ↦ H (q + ((σ : ℂ) * I, 0)) :=
    funext fun q ↦ by simp only [ησ]; congr 1; ext <;> simp
  -- A convergent subsequence of the translations `τ n ∈ [0, 1]`.
  obtain ⟨τ₀, -, ψ, hψ, hτψ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).tendsto_subseq
    (x := τ) fun n ↦ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hconv {W : Type _} [NormedAddCommGroup W] [NormedSpace ℝ W] (K : ℂ × V → W)
      (hK : ContDiff ℝ m K) (i : ℕ) (hi : i ≤ m) :
      TendstoLocallyUniformly
        (fun n ↦ iteratedFDeriv ℝ i fun q : ℂ × V ↦ K (q + ((τ (ψ n) : ℂ) * I, 0)))
        (iteratedFDeriv ℝ i fun q : ℂ × V ↦ K (q + ((τ₀ : ℂ) * I, 0))) atTop := by
    simp only [iteratedFDeriv_comp_add_right']
    exact tendstoLocallyUniformly_of_forall_continuousAt
      (Φ := fun q (σ : ℝ) ↦ iteratedFDeriv ℝ i K (q + ((σ : ℂ) * I, 0)))
      (fun _ ↦ ((hK.continuous_iteratedFDeriv (by exact_mod_cast hi)).comp
        (by fun_prop)).continuousAt) (p := fun n ↦ τ (ψ n)) hτψ
  -- The compactness theorem for the translates along `ψ`.
  obtain ⟨φ, g, hφ, -, -, hlim⟩ :=
    exists_subseq_tendstoLocallyUniformlyOn_of_isWeakCauchyRiemannOn_of_norm_fderiv_le
      (p := 3) (by norm_num) (ℓ := m) hm (Ω := Ω)
      (J := fun n ↦ Jσ (τ (ψ n))) (η := fun n ↦ ησ (τ (ψ n))) (J₀ := Jσ τ₀) (η₀ := ησ τ₀)
      (u := fun n z ↦ (v ∘ equivRealProdCLM) (z + c (ψ n)))
      (fun n ↦ by rw [hJσ]; exact hG.comp (contDiff_id.add contDiff_const))
      (fun n ↦ by rw [hησ]; exact hH.comp (contDiff_id.add contDiff_const))
      (fun i hi ↦ by simp only [hJσ]; exact hconv G hG i hi)
      (fun i hi ↦ by simp only [hησ]; exact hconv H hH i hi)
      (fun n ↦ Eventually.of_forall fun z ↦ hG2 _)
      (fun n ↦ isWeakCauchyRiemannOn_of_contDiffOn
        (fun z hz ↦ (hu (hΩ (ψ n) z hz)).1.contDiffWithinAt)
        (fun z hz ↦ hequ _ z (hΩ (ψ n) z hz)))
      (fun K hKΩ _ ↦ ⟨closedBall 0 r', isCompact_closedBall _ _, fun n z hz ↦
        mem_closedBall_zero_iff.2 (hu (hΩ (ψ n) z (hKΩ hz))).2.1⟩)
      (fun K hKΩ _ ↦ ⟨_, fun n z hz ↦ (hu (hΩ (ψ n) z (hKΩ hz))).2.2⟩)
  -- Along the subsequence, `D^m w (c n)` is the `m`-th derivative of a translate at `0`.
  have h0 : (0 : ℂ) ∈ (Ω : Set ℂ) := mem_ball_self (by linarith)
  refine ⟨ψ ∘ φ, _, hψ.comp hφ, ((hlim m le_rfl).tendsto_at h0).congr fun n ↦ ?_⟩
  exact (iteratedFDeriv_comp_add_right (f := v ∘ equivRealProdCLM) m _ 0).trans
    (congrArg _ (zero_add _))

/-- **Bounds on every derivative of a solution of Floer's equation on a half-cylinder.** Let `V`
be a finite-dimensional real normed space, and let `J' : ℝ → V → AlmostComplexStructure V` and
`X' : ℝ × V → V` be of class `C^m` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`. Let `v` be
`C¹` on `Ioi a ×ˢ univ` and solve Floer's equation `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there,
with `‖v (s, t)‖ ≤ r'` for some `r' < r` and `‖Dv (s, t)‖ ≤ M` for `s > a`. Then for every
`b > a` there is `C` with `‖D^m v (s, t)‖ ≤ C` for all `s ≥ b` and all `t`. -/
theorem exists_norm_iteratedFDeriv_le_of_floer_atTop {r r' M b : ℝ} (m : ℕ) (hr' : r' < r)
    (hab : a < b)
    (hJ : ContDiffOn ℝ m
      (fun p : ℝ × V ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ m X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hv : ContDiffOn ℝ 1 v (Ioi a ×ˢ univ))
    (heq : ∀ s t, a < s → fderiv ℝ v (s, t) (1, 0) +
      J' t (v (s, t)) (fderiv ℝ v (s, t) (0, 1) - X' (t, v (s, t))) = 0)
    (hvr : ∀ s t, a < s → ‖v (s, t)‖ ≤ r')
    (hdv : ∀ s t, a < s → ‖fderiv ℝ v (s, t)‖ ≤ M) :
    ∃ C, ∀ s t, b ≤ s → ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨r', fun s t hs ↦ by
      simpa using hvr s t (hab.trans_le hs)⟩
  by_contra hne
  push Not at hne
  choose s t hs hst using fun n : ℕ ↦ hne n
  obtain ⟨ψ, T, hψ, hT⟩ := exists_subseq_tendsto_iteratedFDeriv_of_floer hm hr' hab hJ hX hJper
    hXper hv heq hvr hdv hs
  set L : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  -- Along the subsequence, `D^m v (s n, t n)` converges, but it is unbounded.
  have ht := hT.norm.mul_const (‖((L.symm : (ℝ × ℝ) ≃L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ)‖ ^ m)
  refine not_tendsto_nhds_of_tendsto_atTop ?_ _ ht
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  have hk : (n : ℝ) ≤ ψ n := by exact_mod_cast hψ.id_le n
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le_of_rightInverse
    ((L.symm : (ℝ × ℝ) ≃L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ) (L : ℂ →L[ℝ] ℝ × ℝ)
    (fun z ↦ by simp) (v ∘ L) (s (ψ n), t (ψ n)) m
  have hwv : (v ∘ L) ∘ ((L.symm : (ℝ × ℝ) ≃L[ℝ] ℂ) : (ℝ × ℝ) →L[ℝ] ℂ) = v :=
    funext fun p ↦ by simp
  rw [hwv, ContinuousLinearEquiv.coe_coe] at h
  exact hk.trans ((hst _).le.trans h)


/-- **Bounds on every derivative of a solution of Floer's equation at the negative end.** Let `V`
be a finite-dimensional real normed space, and let `J' : ℝ → V → AlmostComplexStructure V` and
`X' : ℝ × V → V` be of class `C^m` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`. Let `v` be
`C¹` on `Iio a ×ˢ univ` and solve Floer's equation `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there,
with `‖v (s, t)‖ ≤ r'` for some `r' < r` and `‖Dv (s, t)‖ ≤ M` for `s < a`. Then for every
`b < a` there is `C` with `‖D^m v (s, t)‖ ≤ C` for all `s ≤ b` and all `t`. -/
theorem exists_norm_iteratedFDeriv_le_of_floer_atBot {r r' M b : ℝ} (m : ℕ) (hr' : r' < r)
    (hba : b < a)
    (hJ : ContDiffOn ℝ m
      (fun p : ℝ × V ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap)
      (univ ×ˢ ball 0 r))
    (hX : ContDiffOn ℝ m X' (univ ×ˢ ball 0 r))
    (hJper : ∀ t x, J' (t + 1) x = J' t x) (hXper : ∀ t x, X' (t + 1, x) = X' (t, x))
    (hv : ContDiffOn ℝ 1 v (Iio a ×ˢ univ))
    (heq : ∀ s t, s < a → fderiv ℝ v (s, t) (1, 0) +
      J' t (v (s, t)) (fderiv ℝ v (s, t) (0, 1) - X' (t, v (s, t))) = 0)
    (hvr : ∀ s t, s < a → ‖v (s, t)‖ ≤ r')
    (hdv : ∀ s t, s < a → ‖fderiv ℝ v (s, t)‖ ≤ M) :
    ∃ C, ∀ s t, s ≤ b → ‖iteratedFDeriv ℝ m v (s, t)‖ ≤ C := by
  -- The reflection `(s, t) ↦ (-s, -t)`.
  have hmaps : MapsTo (fun p : ℝ × V ↦ (-p.1, p.2)) (univ ×ˢ ball 0 r) (univ ×ˢ ball 0 r) :=
    fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have hneg : ContDiff ℝ m fun p : ℝ × V ↦ (-p.1, p.2) := contDiff_fst.neg.prodMk contDiff_snd
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_floer_atTop (a := -a) (b := -b)
    (v := fun p ↦ v (-p)) (J' := fun t x ↦ J' (-t) x) (X' := fun p ↦ -X' (-p.1, p.2)) (M := M)
    m hr' (by linarith) (hJ.comp hneg.contDiffOn hmaps) (hX.comp hneg.contDiffOn hmaps).neg
    (fun t x ↦ by simpa [neg_add_eq_sub, sub_add_cancel] using (hJper (-(t + 1)) x).symm)
    (fun t x ↦ by
      have h := congrArg Neg.neg (hXper (-(t + 1)) x).symm
      simpa [neg_add_eq_sub, sub_add_cancel] using h)
    (hv.comp contDiff_neg.contDiffOn fun p hp ↦ ⟨neg_lt.1 hp.1, mem_univ _⟩)
    (fun s t hs ↦ by
      have h := heq (-s) (-t) (by linarith)
      rw [TauCeti.fderiv_comp_neg, Prod.neg_mk, neg_apply, neg_apply, ← neg_sub', map_neg,
        ← neg_add, h, neg_zero])
    (fun s t hs ↦ hvr (-s) (-t) (by linarith))
    (fun s t hs ↦ by
      rw [TauCeti.fderiv_comp_neg, norm_neg, Prod.neg_mk]
      exact hdv (-s) (-t) (by linarith))
  refine ⟨C, fun s t hs ↦ ?_⟩
  have h := (LinearIsometryEquiv.neg ℝ (E := ℝ × ℝ)).norm_iteratedFDeriv_comp_right
    (fun p ↦ v (-p)) (s, t) m
  have hvv : (fun p ↦ v (-p)) ∘ (LinearIsometryEquiv.neg ℝ (E := ℝ × ℝ)) = v :=
    funext fun p ↦ by simp
  rw [hvv] at h
  simp only [LinearIsometryEquiv.coe_neg, Prod.neg_mk] at h
  rw [h]
  exact hC (-s) (-t) (by linarith)

end Floer

end SymplecticGeometry

end
