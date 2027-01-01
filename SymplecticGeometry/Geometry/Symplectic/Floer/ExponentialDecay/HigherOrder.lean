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
import SymplecticGeometry.Geometry.Symplectic.Floer.ExponentialDecay.Equation
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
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

* `SymplecticGeometry.Floer.exists_norm_iteratedFDeriv_le_of_floer`: the bound on
  `‖D^m v (s, t)‖` for `s ≥ b`, uniformly in `t`.
* `SymplecticGeometry.Floer.exists_norm_iteratedFDeriv_le_of_floer_of_lt`: the bound for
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

/-- The step of `exists_norm_iteratedFDeriv_le_of_floer`: for centres `(s n, t n)` with
`s n ≥ b`, the `m`-th derivatives of `w = v ∘ equivRealProdCLM` at these centres converge along
a subsequence. -/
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
  set L : ℂ ≃L[ℝ] ℝ × ℝ := equivRealProdCLM
  set w : ℂ → V := v ∘ L
  set c : ℕ → ℂ := fun n ↦ L.symm (s n, t n)
  have hcre (n : ℕ) : (c n).re = s n := by simp [c, L]
  have hcim (n : ℕ) : (c n).im = t n := by simp [c, L]
  set τ : ℕ → ℝ := fun n ↦ Int.fract (t n)
  -- A smooth map into `ball 0 r` that is the identity on `closedBall 0 r'`.
  have hr'0 : 0 ≤ r' := (norm_nonneg _).trans (hvr b 0 hab)
  obtain ⟨d, hd, hdr, hdId, -⟩ := exists_contDiff_cutoff_self (0 : V)
    (r := (r' + r) / 2) (ε := r) (by linarith) (by linarith)
  have hdId' (x : V) (hx : ‖x‖ ≤ r') : d x = x :=
    hdId x (mem_closedBall_zero_iff.2 (hx.trans (by linarith)))
  -- The data, extended to all of `ℂ × V`.
  set Ĵ : ℝ × V → V →L[ℝ] V :=
    fun p ↦ LinearMap.toContinuousLinearMap (J' p.1 p.2).toLinearMap
  set G : ℂ × V → V →L[ℝ] V := fun q ↦ Ĵ (q.1.im, d q.2)
  set H : ℂ × V → V := fun q ↦ Ĵ (q.1.im, d q.2) (X' (q.1.im, d q.2))
  have hmaps : ∀ q : ℂ × V, (q.1.im, d q.2) ∈ (univ ×ˢ ball (0 : V) r) :=
    fun q ↦ ⟨mem_univ _, hdr _⟩
  have hin : ContDiff ℝ m fun q : ℂ × V ↦ (q.1.im, d q.2) :=
    (imCLM.contDiff.comp contDiff_fst).prodMk ((hd.of_le (by simp)).comp contDiff_snd)
  have hG : ContDiff ℝ m G := hJ.comp_contDiff hin hmaps
  have hH : ContDiff ℝ m H := (hJ.comp_contDiff hin hmaps).clm_apply (hX.comp_contDiff hin hmaps)
  -- The data translated by `σ` in `t`.
  set Jσ : ℝ → ℂ → V → V →L[ℝ] V := fun σ z x ↦ G (z + (σ : ℂ) * I, x)
  set ησ : ℝ → ℂ → V → V := fun σ z x ↦ H (z + (σ : ℂ) * I, x)
  have hJσ (σ : ℝ) : (fun q : ℂ × V ↦ Jσ σ q.1 q.2) = fun q ↦ G (q + ((σ : ℂ) * I, 0)) :=
    funext fun q ↦ by simp only [Jσ]; congr 1; ext <;> simp
  have hησ (σ : ℝ) : (fun q : ℂ × V ↦ ησ σ q.1 q.2) = fun q ↦ H (q + ((σ : ℂ) * I, 0)) :=
    funext fun q ↦ by simp only [ησ]; congr 1; ext <;> simp
  -- By periodicity, a translation by `t n` in `t` is one by `τ n`.
  have hfract (y : ℝ) (n : ℕ) : y + t n = y + τ n + (⌊t n⌋ : ℤ) * 1 := by
    simp only [τ, Int.fract, mul_one]; ring
  have hJp (x : V) : Function.Periodic (fun t ↦ J' t x) 1 := fun t ↦ hJper t x
  have hXp (x : V) : Function.Periodic (fun t ↦ X' (t, x)) 1 := fun t ↦ hXper t x
  have hJt (y : ℝ) (n : ℕ) (x : V) : J' (y + t n) x = J' (y + τ n) x := by
    rw [hfract]; exact (hJp x).int_mul _ _
  have hXt (y : ℝ) (n : ℕ) (x : V) : X' (y + t n, x) = X' (y + τ n, x) := by
    rw [hfract]; exact (hXp x).int_mul _ _
  -- The translates of `w`, on the disc `Ω` of radius `b - a` about `0`.
  set u : ℕ → ℂ → V := fun n z ↦ w (z + c n)
  set Ω : TopologicalSpace.Opens ℂ := ⟨ball 0 (b - a), isOpen_ball⟩
  have hΩ (n : ℕ) (z : ℂ) (hz : z ∈ (Ω : Set ℂ)) : a < (z + c n).re := by
    have h1 : ‖z‖ < b - a := mem_ball_zero_iff.1 hz
    have h2 := neg_abs_le z.re
    have h3 := abs_re_le_norm z
    rw [add_re, hcre]; linarith [hs n]
  have hU : IsOpen (Ioi a ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hLy (y : ℂ) : L y = (y.re, y.im) := by simp [L]
  have hwy (y : ℂ) : w y = v (y.re, y.im) := by simp [w, hLy]
  have hw (y : ℂ) (hy : a < y.re) : ContDiffAt ℝ 1 w y :=
    (hv.contDiffAt (hU.mem_nhds (by rw [hLy]; exact ⟨hy, mem_univ _⟩))).comp y
      L.contDiff.contDiffAt
  have hu1 (n : ℕ) : ContDiffOn ℝ 1 (u n) Ω := fun z hz ↦
    ((hw _ (hΩ n z hz)).comp z (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt
  have hdu (n : ℕ) (z : ℂ) : fderiv ℝ (u n) z = fderiv ℝ w (z + c n) :=
    fderiv_comp_add_right (c n)
  have huK (n : ℕ) (z : ℂ) (hz : z ∈ (Ω : Set ℂ)) : ‖u n z‖ ≤ r' := by
    simpa [u, hwy] using hvr _ _ (hΩ n z hz)
  have hequ (n : ℕ) (z : ℂ) (hz : z ∈ (Ω : Set ℂ)) :
      fderiv ℝ (u n) z 1 + Jσ (τ n) z (u n z) (fderiv ℝ (u n) z I) =
        ησ (τ n) z (u n z) := by
    have h := fderiv_one_add_eq_of_floer (heq _ _ (hΩ n z hz))
    have hd' : d (u n z) = u n z := hdId' _ (huK n z hz)
    have him : (z + c n).im = z.im + t n := by rw [add_im, hcim]
    have hwu : v ((z + c n).re, (z + c n).im) = u n z := (hwy _).symm
    rw [hwu, him, hJt, hXt] at h
    simpa [Jσ, ησ, G, H, Ĵ, hd', hdu] using h
  have hJ2 (n : ℕ) (z : ℂ) : Jσ (τ n) z (u n z) * Jσ (τ n) z (u n z) = -1 :=
    ContinuousLinearMap.ext fun x ↦ by
      simp [Jσ, G, Ĵ, AlmostComplexStructure.apply_apply]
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
      (u := fun n ↦ u (ψ n))
      (fun n ↦ by rw [hJσ]; exact hG.comp (contDiff_id.add contDiff_const))
      (fun n ↦ by rw [hησ]; exact hH.comp (contDiff_id.add contDiff_const))
      (fun i hi ↦ by simp only [hJσ]; exact hconv G hG i hi)
      (fun i hi ↦ by simp only [hησ]; exact hconv H hH i hi)
      (fun n ↦ Eventually.of_forall (hJ2 (ψ n)))
      (fun n ↦ isWeakCauchyRiemannOn_of_contDiffOn (hu1 (ψ n)) (hequ (ψ n)))
      (fun K hKΩ _ ↦ ⟨closedBall 0 r', isCompact_closedBall _ _, fun n z hz ↦
        mem_closedBall_zero_iff.2 (huK (ψ n) z (hKΩ hz))⟩)
      (fun K hKΩ _ ↦ ⟨M * ‖(L : ℂ →L[ℝ] ℝ × ℝ)‖, fun n z hz ↦ by
        rw [hdu, L.comp_right_fderiv]
        refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [hLy]
        exact hdv _ _ (hΩ _ z (hKΩ hz))⟩)
  -- Along the subsequence, `D^m w (c n)` is the `m`-th derivative of a translate at `0`.
  have h0 : (0 : ℂ) ∈ (Ω : Set ℂ) := mem_ball_self (by linarith)
  refine ⟨ψ ∘ φ, _, hψ.comp hφ, ((hlim m le_rfl).tendsto_at h0).congr fun n ↦ ?_⟩
  simp only [u, Function.comp_apply]
  rw [iteratedFDeriv_comp_add_right, zero_add]

/-- **Bounds on every derivative of a solution of Floer's equation on a half-cylinder.** Let `V`
be a finite-dimensional real normed space, and let `J' : ℝ → V → AlmostComplexStructure V` and
`X' : ℝ × V → V` be of class `C^m` on `univ ×ˢ ball 0 r` and `1`-periodic in `t`. Let `v` be
`C¹` on `Ioi a ×ˢ univ` and solve Floer's equation `∂ₛv + J'(t, v) (∂ₜv - X'(t, v)) = 0` there,
with `‖v (s, t)‖ ≤ r'` for some `r' < r` and `‖Dv (s, t)‖ ≤ M` for `s > a`. Then for every
`b > a` there is `C` with `‖D^m v (s, t)‖ ≤ C` for all `s ≥ b` and all `t`. -/
theorem exists_norm_iteratedFDeriv_le_of_floer {r r' M b : ℝ} (m : ℕ) (hr' : r' < r)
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
theorem exists_norm_iteratedFDeriv_le_of_floer_of_lt {r r' M b : ℝ} (m : ℕ) (hr' : r' < r)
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
  set e : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.neg ℝ
  have he (p : ℝ × ℝ) : e p = -p := rfl
  have hfd (p : ℝ × ℝ) : fderiv ℝ (v ∘ e) p = (fderiv ℝ v (-p)).comp (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) :=
    e.comp_right_fderiv
  have hmaps : MapsTo (fun p : ℝ × V ↦ (-p.1, p.2)) (univ ×ˢ ball 0 r) (univ ×ˢ ball 0 r) :=
    fun p hp ↦ ⟨mem_univ _, hp.2⟩
  have hneg : ContDiff ℝ m fun p : ℝ × V ↦ (-p.1, p.2) := contDiff_fst.neg.prodMk contDiff_snd
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_le_of_floer (a := -a) (b := -b) (v := v ∘ e)
    (J' := fun t x ↦ J' (-t) x) (X' := fun p ↦ -X' (-p.1, p.2)) m hr' (by linarith)
    (hJ.comp hneg.contDiffOn hmaps) (hX.comp hneg.contDiffOn hmaps).neg
    (fun t x ↦ by simpa [neg_add_eq_sub, sub_add_cancel] using (hJper (-(t + 1)) x).symm)
    (fun t x ↦ by
      have h := congrArg Neg.neg (hXper (-(t + 1)) x).symm
      simpa [neg_add_eq_sub, sub_add_cancel] using h)
    (hv.comp e.contDiff.contDiffOn fun p hp ↦ ⟨by simpa [he] using neg_lt.1 hp.1, mem_univ _⟩)
    (fun s t hs ↦ by
      have h := heq (-s) (-t) (by linarith)
      set q : ℝ × ℝ := (-s, -t)
      have h1 : fderiv ℝ v q (-1, 0) = -fderiv ℝ v q (1, 0) := by
        rw [← map_neg, Prod.neg_mk, neg_zero]
      have h2 : fderiv ℝ v q (0, -1) = -fderiv ℝ v q (0, 1) := by
        rw [← map_neg, Prod.neg_mk, neg_zero]
      have hX' : -(fderiv ℝ v q) (0, 1) - -X' (-t, v q) =
          -((fderiv ℝ v q) (0, 1) - X' (-t, v q)) := by abel
      simp only [Function.comp_apply, hfd, he, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe, Prod.neg_mk, neg_zero]
      rw [h1, h2, hX', map_neg, ← neg_add, h, neg_zero])
    (fun s t hs ↦ by simpa [he] using hvr (-s) (-t) (by linarith))
    (M := M * ‖(e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)‖) (fun s t hs ↦ by
      rw [hfd]
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      rw [Prod.neg_mk]
      exact hdv (-s) (-t) (by linarith))
  refine ⟨C * ‖(e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ)‖ ^ m, fun s t hs ↦ ?_⟩
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le_of_rightInverse
    (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) (fun p ↦ by simp [he]) (v ∘ e) (s, t) m
  have hvv : (v ∘ e) ∘ (e : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = v := funext fun p ↦ by simp [he]
  rw [hvv, ContinuousLinearEquiv.coe_coe, he, Prod.neg_mk] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hC (-s) (-t) (by linarith)) (by positivity))

end Floer

end SymplecticGeometry

end
