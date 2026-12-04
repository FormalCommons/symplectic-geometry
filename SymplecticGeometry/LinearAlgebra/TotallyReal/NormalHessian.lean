/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Analysis.InnerProductSpace.NormalHessian
public import TauCeti.LinearAlgebra.TotallyReal.Basic
public import Mathlib.Analysis.Complex.Basic
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Positivity of a normal Hessian over a totally real kernel

Let `E` be a finite-dimensional complex space, seen as a real one, `n : E →L[ℝ] G` a real linear
map to a real inner product space whose kernel is totally real for multiplication by `i`, and
`v ≠ 0` a vector of that kernel. On the complex line of `v`, the form
`a ↦ ω₁(a, i a) + Q(n a, n a) + Q(n (i a), n (i a))`, with `ω₁` antisymmetric and
`i`-invariant and `Q = normalHessian (n (i v)) γ R`, is `|c|²` times
`ω₁(v, i v) + γ (n (i v))` at `a = c v`, whatever `R` is. This file shows that if this number is
positive, then the form is positive at every `a ≠ 0` once `R` is large, uniformly over a compact
family of data.

## Main results

* `IsCompact.eventually_forall_pos_add_normalHessian`: the statement above.

The term in `R` is `R (‖P n a‖² + ‖P n (i a)‖²)`, `P` the orthogonal projection onto
`(ℝ ∙ n (i v))ᗮ`, which is nonnegative and vanishes only when `n a` and `n (i a)` lie on
`ℝ ∙ n (i v)`. Total reality of `ker n` then puts `a` on the complex line of `v`, and Tau Ceti's
Finsler lemma `IsCompact.eventually_exists_pos_forall_mul_norm_sq_le_mul_add` gives one `R` for
the whole family.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 8.7.
-/

public section

open Filter RealInnerProductSpace SymplecticGeometry TauCeti

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **Positivity of a normal Hessian over a totally real kernel, uniformly over a compact
family.** Let `ω₁ x` be antisymmetric `i`-invariant real bilinear forms on a complex space `E`
of finite real dimension, `n x : E →L[ℝ] G` real linear maps with kernels totally real for
multiplication by `i`, `v x ≠ 0` in the kernel of `n x`, and `γ x` covectors on `G`, all
continuous on a compact set `K`. If `ω₁ x (v x) (i v x) + γ x (n x (i v x)) > 0` on `K`, then for
every large `R`, with `Q = normalHessian (n x (i v x)) (γ x) R`,
`ω₁ x a (i a) + Q (n x a) (n x a) + Q (n x (i a)) (n x (i a)) > 0` for every `x ∈ K` and `a ≠ 0`.
-/
theorem IsCompact.eventually_forall_pos_add_normalHessian {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K)
    {ω₁ : X → E →L[ℝ] E →L[ℝ] ℝ} {n : X → E →L[ℝ] G} {v : X → E} {γ : X → G →L[ℝ] ℝ}
    (hc : ContinuousOn (fun x ↦ (ω₁ x, n x, v x, γ x)) K)
    (hω₁ : ∀ x ∈ K, ∀ a b, ω₁ x b a = -ω₁ x a b ∧
      ω₁ x (Complex.I • a) (Complex.I • b) = ω₁ x a b)
    (hT : ∀ x ∈ K, IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      (LinearMap.ker (n x : E →ₗ[ℝ] G)))
    (hv : ∀ x ∈ K, v x ∈ LinearMap.ker (n x : E →ₗ[ℝ] G) ∧ v x ≠ 0)
    (hline : ∀ x ∈ K, 0 < ω₁ x (v x) (Complex.I • v x) + γ x (n x (Complex.I • v x))) :
    ∀ᶠ R in atTop, ∀ x ∈ K, ∀ a ≠ 0, 0 < ω₁ x a (Complex.I • a) +
      normalHessian (n x (Complex.I • v x)) (γ x) R (n x a) (n x a) +
      normalHessian (n x (Complex.I • v x)) (γ x) R (n x (Complex.I • a))
        (n x (Complex.I • a)) := by
  -- Multiplication by `i`, as a real continuous linear map.
  let J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hJ (a : E) : J a = Complex.I • a := by simp [J]
  have hII (a : E) : Complex.I • Complex.I • a = -a := by
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  set w₀ : X → G := fun x ↦ n x (Complex.I • v x)
  -- A vector `a` of the kernel with `i a` in the kernel is zero.
  have hker {x : X} (hx : x ∈ K) {a : E} (ha : n x a = 0) (hIa : n x (Complex.I • a) = 0) :
      a = 0 := by
    have h := (hT x hx).apply_eq_zero_of_mem_of_apply_mem (v := a) ha hIa
    simpa [Complex.I_ne_zero] using h
  have hw₀0 {x : X} (hx : x ∈ K) : w₀ x ≠ 0 := fun h ↦
    (hv x hx).2 (hker hx (hv x hx).1 h)
  -- Continuity of the data.
  have hω : ContinuousOn ω₁ K := continuous_fst.comp_continuousOn hc
  have hn : ContinuousOn n K := (continuous_fst.comp continuous_snd).comp_continuousOn hc
  have hvc : ContinuousOn v K :=
    (continuous_fst.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hc
  have hγ : ContinuousOn γ K :=
    (continuous_snd.comp (continuous_snd.comp continuous_snd)).comp_continuousOn hc
  have hw : ContinuousOn w₀ K := hn.clm_apply (hvc.const_smul Complex.I)
  have hQ (γ' : X → G →L[ℝ] ℝ) (hγ' : ContinuousOn γ' K) (R : ℝ) :
      ContinuousOn (fun x ↦ normalHessian (w₀ x) (γ' x) R) K :=
    (contDiffOn_normalHessian (n := 0) R).continuousOn.comp (hw.prodMk hγ') fun x hx ↦ hw₀0 hx
  -- The form `(a, a') ↦ Q (f a) (f a')` depends continuously on `(Q, f)`.
  have continuousOn_pullback {Q : X → G →L[ℝ] G →L[ℝ] ℝ} {f : X → E →L[ℝ] G}
      (hQ : ContinuousOn Q K) (hf : ContinuousOn f K) :
      ContinuousOn (fun x ↦ ((ContinuousLinearMap.compL ℝ E G ℝ).flip (f x)).comp
        ((Q x).comp (f x))) K :=
    (((ContinuousLinearMap.compL ℝ E G ℝ).flip.continuous.comp_continuousOn hf)).clm_comp
      (hQ.clm_comp hf)
  have hnJ : ContinuousOn (fun x ↦ (n x).comp J) K := hn.clm_comp continuousOn_const
  -- The term in `R`, and the rest.
  let A : X → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦
    ((ContinuousLinearMap.compL ℝ E G ℝ).flip (n x)).comp ((normalHessian (w₀ x) 0 1).comp (n x)) +
    ((ContinuousLinearMap.compL ℝ E G ℝ).flip ((n x).comp J)).comp
      ((normalHessian (w₀ x) 0 1).comp ((n x).comp J))
  let B : X → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦
    ((ContinuousLinearMap.compL ℝ E E ℝ).flip J).comp (ω₁ x) +
    ((ContinuousLinearMap.compL ℝ E G ℝ).flip (n x)).comp
      ((normalHessian (w₀ x) (γ x) 0).comp (n x)) +
    ((ContinuousLinearMap.compL ℝ E G ℝ).flip ((n x).comp J)).comp
      ((normalHessian (w₀ x) (γ x) 0).comp ((n x).comp J))
  have hA (x : X) (a : E) : A x a a =
      normalHessian (w₀ x) 0 1 (n x a) (n x a) +
        normalHessian (w₀ x) 0 1 (n x (Complex.I • a)) (n x (Complex.I • a)) := by
    simp [A, hJ]
  have hB (x : X) (a : E) : B x a a = ω₁ x a (Complex.I • a) +
      normalHessian (w₀ x) (γ x) 0 (n x a) (n x a) +
        normalHessian (w₀ x) (γ x) 0 (n x (Complex.I • a)) (n x (Complex.I • a)) := by
    simp [B, hJ]
  have hAc : ContinuousOn A K :=
    (continuousOn_pullback (hQ _ continuousOn_const 1) hn).add
      (continuousOn_pullback (hQ _ continuousOn_const 1) hnJ)
  have hBc : ContinuousOn B K :=
    (((ContinuousLinearMap.compL ℝ E E ℝ).flip.continuous.comp_continuousOn
      continuousOn_const).clm_comp hω |>.add
      (continuousOn_pullback (hQ _ hγ 0) hn)).add
      (continuousOn_pullback (hQ _ hγ 0) hnJ)
  have hA₀ (x : X) (a : E) : 0 ≤ A x a a := by
    rw [hA, normalHessian_zero_one_apply_self, normalHessian_zero_one_apply_self]
    positivity
  -- Where the term in `R` vanishes, `a` is on the complex line of `v`, where the rest is
  -- positive.
  have hpos (x : X) (hx : x ∈ K) (a : E) (ha : a ≠ 0) (hA0 : A x a a = 0) : 0 < B x a a := by
    rw [hA, normalHessian_zero_one_apply_self, normalHessian_zero_one_apply_self] at hA0
    have h₁ := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [sq_nonneg ‖n x (Complex.I • a) - (⟪w₀ x, n x (Complex.I • a)⟫ /
        ‖w₀ x‖ ^ 2) • w₀ x‖]) (sq_nonneg _))))
    have h₂ := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm (by nlinarith [sq_nonneg ‖n x a - (⟪w₀ x, n x a⟫ /
        ‖w₀ x‖ ^ 2) • w₀ x‖]) (sq_nonneg _))))
    set s := ⟪w₀ x, n x a⟫ / ‖w₀ x‖ ^ 2
    set t := ⟪w₀ x, n x (Complex.I • a)⟫ / ‖w₀ x‖ ^ 2
    have hnv : n x (v x) = 0 := (hv x hx).1
    -- `a = t v + s i v`.
    have ha' : a = t • v x + s • Complex.I • v x := by
      rw [← sub_eq_zero]
      refine hker hx ?_ ?_
      · simp only [map_sub, map_add, map_smul, hnv, h₂, smul_zero, zero_add, w₀, sub_self]
      · simp only [smul_sub, smul_add, smul_comm Complex.I t, smul_comm Complex.I s, hII,
          map_sub, map_add, map_smul, map_neg, hnv, h₁, smul_zero, neg_zero, add_zero, w₀,
          sub_self]
    have hIa : Complex.I • a = t • Complex.I • v x - s • v x := by
      rw [ha', smul_add, smul_comm Complex.I t, smul_comm Complex.I s, hII, smul_neg,
        sub_eq_add_neg]
    have hanti (a b : E) := (hω₁ x hx a b).1
    have hvv : ω₁ x (v x) (v x) = 0 := by linarith [hanti (v x) (v x)]
    have hIvIv : ω₁ x (Complex.I • v x) (Complex.I • v x) = 0 := by
      linarith [hanti (Complex.I • v x) (Complex.I • v x)]
    have hIvv : ω₁ x (Complex.I • v x) (v x) = -ω₁ x (v x) (Complex.I • v x) :=
      hanti (v x) (Complex.I • v x)
    have hQw (c : ℝ) : normalHessian (w₀ x) (γ x) 0 (c • w₀ x) (c • w₀ x) =
        c ^ 2 * γ x (w₀ x) := by
      simp only [map_smul, smul_apply, normalHessian_apply_left (hw₀0 hx), smul_eq_mul]
      ring
    have hst : 0 < t ^ 2 + s ^ 2 := by
      by_contra h
      have ht : t = 0 := by nlinarith
      have hs : s = 0 := by nlinarith
      exact ha (by rw [ha', ht, hs, zero_smul, zero_smul, add_zero])
    have hl := hline x hx
    rw [hB, h₁, h₂, hQw, hQw, hIa, ha']
    simp only [map_add, map_sub, map_smul, add_apply, smul_apply, smul_eq_mul, hvv,
      hIvIv, hIvv]
    nlinarith
  filter_upwards [hK.eventually_exists_pos_forall_mul_norm_sq_le_mul_add hAc hBc
    (fun x _ ↦ hA₀ x) hpos] with R ⟨c, hc, hle⟩ x hx a ha
  have h := hle x hx a
  have h' : 0 < c * ‖a‖ ^ 2 := by have := norm_pos_iff.2 ha; positivity
  rw [hA, hB] at h
  simp only [normalHessian_eq_add_smul _ _ R, add_apply,
    smul_apply, smul_eq_mul]
  linarith
