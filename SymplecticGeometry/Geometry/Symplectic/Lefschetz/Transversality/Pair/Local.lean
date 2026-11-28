/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import SymplecticGeometry.Analysis.Complex.Avoidance
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.LocalTransversality
import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Local quantitative transversality for maps to `ℂ²`

A map `f : ℂⁿ → ℂ²` on the ball of radius `11 / 10` that is bounded in `C¹` by one and whose
`∂̄f` is small in `C¹` can be perturbed by a small affine map `z ↦ w₀ + W z` so that, at every
point of the closed unit ball, either the perturbed map `f_w` is not small or its Wirtinger
derivative `∂f_w(z) : ℂⁿ → ℂ²` is quantitatively onto: its adjoint is bounded below. The size of
the perturbation is `δ` and both lower bounds are `ε = δ / (log (1 / δ)) ^ p`. This is the rank-two
form of `SymplecticGeometry.exists_norm_le_max_ge_of_dbar_le`.

## Main results

* `SymplecticGeometry.exists_norm_le_forall_le_norm_or_le_norm_adjoint_of_dbar_le`: the
  estimate, with an exponent `p` depending only on `n` and all `δ` small enough.

## Implementation notes

A linear map `A : ℂⁿ → ℂ²` whose adjoint is small on a vector `y` is close to a matrix of rank at
most one: if `|y₀| ≤ |y₁|`, the second row of `A` is within `2 ‖A† y‖ / ‖y‖` of `λ` times the
first, for `λ = -conj y₀ / conj y₁` with `|λ| ≤ 1`, and symmetrically. So the matrices to avoid are,
up to that error, those whose row `k` is a covector `v` and whose other row is `λ v`, for `k = 0`
or `k = 1`.

For each `k`, the map `(z, λ, v) ↦ G_k(z, λ, v)`, from `ℂ^(2n+1)` to `ℂ^(2(n+1))`, whose row `i`
is the scalar map `SymplecticGeometry.transversalityMap` of the component `f_i`, minus the
holomorphic map that subtracts the row `i` of the rank-one matrix from the derivative, is
approximately holomorphic. The avoidance estimate for finitely many maps,
`SymplecticGeometry.exists_infDist_iUnion_image_ge`, applied to the two maps `K⁻¹ G_k` on the
compact set `‖z‖ ≤ 1`, `|λ|, |v_j| ≤ 2`, gives a small `w` far from both images. At a point where
both `|f_w z|` and `‖∂f_w(z)† y‖ / ‖y‖` were smaller than `ε`, the scalar bound
`SymplecticGeometry.norm_transversalityMap_sub_le`, row by row, would put `G_k(z, λ, v)` close to
`w` for the `λ` and the row `v` of `∂f_w(z)` above. The exponent is `p = p₀ + 1` as in the scalar
case.

## References

* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 2.
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997].
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

open Metric TauCeti ContinuousLinearMap

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### The linear algebra -/

/-- A sum over `Fin 2` is the sum of the values at its two distinct points. -/
private theorem sum_fin_two_eq_add {a b : Fin 2} (hab : a ≠ b) (g : Fin 2 → ℝ) :
    ∑ i, g i = g a + g b :=
  Fintype.sum_eq_add a b hab fun c hc ↦ by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all

/-- If `|y a| ≤ |y b|`, the row `b` of `B : E → ℂ²` differs from `λ` times its row `a`, for
`λ = -conj (y a) / conj (y b)`, by an operator of norm at most `2 ‖adjoint B y‖ / ‖y‖`. -/
private theorem norm_proj_comp_sub_smul_mul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (B : E →L[ℂ] EuclideanSpace ℂ (Fin 2))
    {y : EuclideanSpace ℂ (Fin 2)} {a b : Fin 2} (hab : a ≠ b) (hy : ‖y a‖ ≤ ‖y b‖)
    (hyb : y b ≠ 0) :
    ‖(EuclideanSpace.proj b).comp B -
        (-(starRingEnd ℂ (y a) / starRingEnd ℂ (y b))) • (EuclideanSpace.proj a).comp B‖ *
      ‖y‖ ≤ 2 * ‖adjoint B y‖ := by
  have hyb' : 0 < ‖y b‖ := norm_pos_iff.2 hyb
  have hcb : starRingEnd ℂ (y b) ≠ 0 := by simpa using hyb
  set D := (EuclideanSpace.proj b).comp B -
    (-(starRingEnd ℂ (y a) / starRingEnd ℂ (y b))) • (EuclideanSpace.proj a).comp B
  have hD : ‖D‖ ≤ ‖adjoint B y‖ / ‖y b‖ := by
    refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have hinner : inner ℂ y (B x) =
        starRingEnd ℂ (y a) * B x a + starRingEnd ℂ (y b) * B x b := by
      rw [PiLp.inner_apply, Fintype.sum_eq_add a b hab fun c hc ↦ by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all]
      simp [mul_comm]
    have key : starRingEnd ℂ (y b) * D x = inner ℂ (adjoint B y) x := by
      rw [adjoint_inner_left, hinner]
      simp only [D, sub_apply, smul_apply, coe_comp, Function.comp_apply,
        EuclideanSpace.coe_proj, smul_eq_mul]
      field_simp
      ring
    have hn : ‖y b‖ * ‖D x‖ ≤ ‖adjoint B y‖ * ‖x‖ := by
      have := norm_inner_le_norm (𝕜 := ℂ) (adjoint B y) x
      rwa [← key, norm_mul, Complex.norm_conj] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ hyb']
    linarith
  have hy2 : ‖y‖ ≤ 2 * ‖y b‖ := by
    have := PiLp.norm_le_sum_norm y
    rw [sum_fin_two_eq_add hab fun i ↦ ‖y i‖] at this
    linarith
  calc ‖D‖ * ‖y‖ ≤ ‖adjoint B y‖ / ‖y b‖ * (2 * ‖y b‖) :=
        mul_le_mul hD hy2 (norm_nonneg _) (by positivity)
    _ = 2 * ‖adjoint B y‖ := by field_simp

omit [DecidableEq σ] in
/-- A complex-linear form on `ℂ^σ` is the sum of its values on the coordinate vectors times the
coordinates. -/
private theorem sum_apply_single_smul_proj (ℓ : EuclideanSpace ℂ σ →L[ℂ] ℂ) [DecidableEq σ] :
    ∑ j, ℓ (EuclideanSpace.single j 1) • EuclideanSpace.proj j = ℓ := by
  ext x
  conv_rhs => rw [← (EuclideanSpace.basisFun σ ℂ).sum_repr x]
  simp [map_sum, mul_comm]

/-! ### The parameter space `(z, λ, v)` and the maps `G_k` -/

/-- The coordinates `z` of a point `(z, λ, v)` of `ℂ^(σ ⊕ Option σ)`, where `λ` is the
coordinate `inr none` and `v_j` the coordinate `inr (some j)`. -/
private noncomputable def zPart : EuclideanSpace ℂ (σ ⊕ Option σ) →L[ℂ] EuclideanSpace ℂ σ :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : σ ↦ ℂ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j ↦ EuclideanSpace.proj (Sum.inl j))

omit [DecidableEq σ] in
omit [Fintype σ] in
private theorem zPart_apply (x : EuclideanSpace ℂ (σ ⊕ Option σ)) (j : σ) :
    zPart x j = x (Sum.inl j) :=
  (rfl)

omit [DecidableEq σ] in
private theorem norm_zPart_le (x : EuclideanSpace ℂ (σ ⊕ Option σ)) : ‖zPart x‖ ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fintype.sum_sum_type]
  refine Real.sqrt_le_sqrt (le_add_of_le_of_nonneg (le_of_eq ?_)
    (Finset.sum_nonneg fun _ _ ↦ by positivity))
  simp [zPart_apply]

/-- The factor of row `i` in the rank-one matrix of the chart `k`: `1` on row `k`, and `λ` on the
other row. -/
private noncomputable def rowCoeff (k i : Fin 2) (x : EuclideanSpace ℂ (σ ⊕ Option σ)) : ℂ :=
  if i = k then 1 else x (Sum.inr none)

/-- The holomorphic part of `G_k`: its coordinate `(i, none)` is `-Σ_j z_j c_i v_j` and its
coordinate `(i, some j)` is `c_i v_j`, for `c_i = rowCoeff k i`. -/
private noncomputable def holoPart (k : Fin 2) (x : EuclideanSpace ℂ (σ ⊕ Option σ)) :
    EuclideanSpace ℂ (Fin 2 × Option σ) :=
  WithLp.toLp 2 fun p ↦ Option.elim p.2
    (-∑ j, x (Sum.inl j) * (rowCoeff k p.1 x * x (Sum.inr (some j))))
    (fun j ↦ rowCoeff k p.1 x * x (Sum.inr (some j)))

omit [DecidableEq σ] in
private theorem holoPart_none (k i : Fin 2) (x : EuclideanSpace ℂ (σ ⊕ Option σ)) :
    holoPart k x (i, none) = -∑ j, x (Sum.inl j) * (rowCoeff k i x * x (Sum.inr (some j))) :=
  (rfl)

omit [DecidableEq σ] in
private theorem holoPart_some (k i : Fin 2) (x : EuclideanSpace ℂ (σ ⊕ Option σ)) (j : σ) :
    holoPart k x (i, some j) = rowCoeff k i x * x (Sum.inr (some j)) :=
  (rfl)

omit [DecidableEq σ] in
private theorem contDiff_holoPart (k : Fin 2) : ContDiff ℂ 1 (holoPart (σ := σ) k) := by
  have hc (d : σ ⊕ Option σ) : ContDiff ℂ 1 fun x : EuclideanSpace ℂ (σ ⊕ Option σ) ↦ x d :=
    (EuclideanSpace.proj (𝕜 := ℂ) d).contDiff
  have hr (i : Fin 2) : ContDiff ℂ 1 (rowCoeff (σ := σ) k i) := by
    unfold rowCoeff
    split_ifs
    · exact contDiff_const
    · exact hc _
  rw [contDiff_piLp]
  rintro ⟨i, _ | j⟩ <;> simp only [holoPart_none, holoPart_some]
  · exact (ContDiff.sum fun j _ ↦
      (hc (Sum.inl j)).mul ((hr i).mul (hc (Sum.inr (some j))))).neg
  · exact (hr i).mul (hc _)

omit [DecidableEq σ] in
private theorem norm_holoPart_le {k : Fin 2} {x : EuclideanSpace ℂ (σ ⊕ Option σ)}
    (hx : ∀ d, ‖x d‖ ≤ 3) (p : Fin 2 × Option σ) :
    ‖holoPart k x p‖ ≤ 27 * Fintype.card σ + 9 := by
  have hr (i : Fin 2) : ‖rowCoeff k i x‖ ≤ 3 := by
    unfold rowCoeff
    split_ifs
    · norm_num
    · exact hx _
  have hm (i : Fin 2) (j : σ) : ‖rowCoeff k i x * x (Sum.inr (some j))‖ ≤ 9 := by
    rw [norm_mul]
    nlinarith [hr i, hx (Sum.inr (some j)), norm_nonneg (rowCoeff k i x),
      norm_nonneg (x (Sum.inr (some j)))]
  have hn : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  obtain ⟨i, _ | j⟩ := p
  · calc _ ≤ ∑ j, ‖x (Sum.inl j) * (rowCoeff k i x * x (Sum.inr (some j)))‖ := by
          rw [holoPart_none, norm_neg]
          exact norm_sum_le _ _
      _ ≤ ∑ _j : σ, (27 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul]
          nlinarith [hm i j, hx (Sum.inl j), norm_nonneg (x (Sum.inl j)),
            norm_nonneg (rowCoeff k i x * x (Sum.inr (some j)))]
      _ ≤ _ := by simp; linarith
  · rw [holoPart_some]
    linarith [hm i j]

/-- The part of `G_k` made of the scalar maps `transversalityMap` of the components of `f`, read
at the coordinates `z`. -/
private noncomputable def transPart (f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℂ (σ ⊕ Option σ)) : EuclideanSpace ℂ (Fin 2 × Option σ) :=
  WithLp.toLp 2 fun p ↦ transversalityMap (fun y ↦ f y p.1) (zPart x) p.2

private theorem transPart_apply (f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2))
    (x : EuclideanSpace ℂ (σ ⊕ Option σ)) (p : Fin 2 × Option σ) :
    transPart f x p = transversalityMap (fun y ↦ f y p.1) (zPart x) p.2 :=
  (rfl)

private theorem contDiffAt_transPart {f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2)}
    {x : EuclideanSpace ℂ (σ ⊕ Option σ)} (hf : ContDiffAt ℝ 2 f (zPart x)) :
    ContDiffAt ℝ 1 (transPart f) x := by
  rw [contDiffAt_piLp]
  rintro ⟨i, o⟩
  have hT := (contDiffAt_piLp 2).1
    (contDiffAt_transversalityMap ((contDiffAt_piLp 2).1 hf i)) o
  exact hT.comp x (((zPart (σ := σ)).contDiff (n := 1)).restrict_scalars ℝ).contDiffAt

/-- The bound on `∂̄ (transPart f)` from the scalar bound on each `∂̄ (transversalityMap f_i)`. -/
private theorem norm_conjWirtingerDeriv_transPart_le
    {f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℂ (σ ⊕ Option σ)}
    {ε : ℝ} (hf : ContDiffAt ℝ 2 f (zPart x))
    (hε0 : ∀ i, ‖conjWirtingerDeriv (fun y ↦ f y i) (zPart x)‖ ≤ ε)
    (hε1 : ∀ i b, ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv (fun y ↦ f y i) y b) (zPart x)‖ ≤
      ε * ‖b‖)
    (hz : ‖zPart x‖ ≤ 2) (v : EuclideanSpace ℂ (σ ⊕ Option σ)) :
    ‖conjWirtingerDeriv (transPart f) x v‖ ≤
      2 * (Fintype.card σ + 1) * ((3 * Fintype.card σ + 1) * ε * ‖v‖) := by
  have hd : DifferentiableAt ℝ (transPart f) x :=
    (contDiffAt_transPart hf).differentiableAt one_ne_zero
  have hfi (i : Fin 2) : ContDiffAt ℝ 2 (fun y ↦ f y i) (zPart x) := (contDiffAt_piLp 2).1 hf i
  have hcoord (p : Fin 2 × Option σ) : ‖conjWirtingerDeriv (transPart f) x v p‖ ≤
      (3 * Fintype.card σ + 1) * ε * ‖v‖ := by
    have h1 : conjWirtingerDeriv (transPart f) x v p =
        conjWirtingerDeriv (fun x' ↦ transPart f x' p) x v := by
      simpa using (congrArg (· v)
        ((EuclideanSpace.proj (𝕜 := ℂ) p).conjWirtingerDeriv_comp_left hd)).symm
    have hTd : DifferentiableAt ℝ (transversalityMap (fun y ↦ f y p.1)) (zPart x) :=
      (contDiffAt_transversalityMap (hfi p.1)).differentiableAt one_ne_zero
    set T := transversalityMap (fun y ↦ f y p.1)
    set P := EuclideanSpace.proj (𝕜 := ℂ) (ι := Option σ) p.2
    have hg : DifferentiableAt ℝ (fun u ↦ P (T u)) (zPart x) :=
      (P.restrictScalars ℝ).differentiableAt.comp _ hTd
    have h2 : (fun x' ↦ transPart f x' p) = (fun u ↦ P (T u)) ∘ zPart := by
      funext x'
      simp [P, T, transPart_apply]
    have hP (u : EuclideanSpace ℂ (Option σ)) : ‖P u‖ ≤ ‖u‖ := by
      simpa [P] using PiLp.norm_apply_le u p.2
    rw [h1, h2, ContinuousLinearMap.conjWirtingerDeriv_comp_right (zPart (σ := σ))
      (f := fun u ↦ P (T u)) (x := x) hg, coe_comp, Function.comp_apply,
      P.conjWirtingerDeriv_comp_left hTd, coe_comp, Function.comp_apply]
    refine (hP _).trans ?_
    refine (norm_conjWirtingerDeriv_transversalityMap_le (hfi p.1) (hε0 p.1) (hε1 p.1) hz
      (zPart v)).trans ?_
    have hε : 0 ≤ ε := (norm_nonneg _).trans (hε0 p.1)
    gcongr
    exact norm_zPart_le v
  calc _ ≤ ∑ p, ‖conjWirtingerDeriv (transPart f) x v p‖ := PiLp.norm_le_sum_norm _
    _ ≤ ∑ _p : Fin 2 × Option σ, (3 * Fintype.card σ + 1) * ε * ‖v‖ :=
        Finset.sum_le_sum fun p _ ↦ hcoord p
    _ = _ := by simp [Fintype.card_prod, Fintype.card_option]

/-- The compact set `‖z‖ ≤ 1`, `|λ| ≤ 2`, `|v_j| ≤ 2` of the parameter space. -/
private def paramSet : Set (EuclideanSpace ℂ (σ ⊕ Option σ)) :=
  {x | ‖zPart x‖ ≤ 1 ∧ ∀ o, ‖x (Sum.inr o)‖ ≤ 2}

omit [DecidableEq σ] in
private theorem norm_apply_le_of_mem_paramSet {x : EuclideanSpace ℂ (σ ⊕ Option σ)}
    (hx : x ∈ paramSet) (d : σ ⊕ Option σ) : ‖x d‖ ≤ 2 := by
  rcases d with j | o
  · rw [← zPart_apply]
    exact (PiLp.norm_apply_le _ j).trans (hx.1.trans one_le_two)
  · exact hx.2 o

omit [DecidableEq σ] in
private theorem isCompact_paramSet : IsCompact (paramSet (σ := σ)) := by
  have hclosed : IsClosed (paramSet (σ := σ)) := by
    simp only [paramSet, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_le (continuous_norm.comp zPart.continuous) continuous_const).inter
      (isClosed_iInter fun o ↦ isClosed_le
        (continuous_norm.comp (EuclideanSpace.proj (𝕜 := ℂ) (Sum.inr o)).continuous)
        continuous_const)
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    (isBounded_iff_forall_norm_le.2 ⟨2 * Fintype.card (σ ⊕ Option σ), fun x hx ↦ ?_⟩)
  calc ‖x‖ ≤ ∑ d, ‖x d‖ := PiLp.norm_le_sum_norm x
    _ ≤ ∑ _d : σ ⊕ Option σ, (2 : ℝ) :=
        Finset.sum_le_sum fun d _ ↦ norm_apply_le_of_mem_paramSet hx d
    _ = _ := by simp [mul_comm]

omit [DecidableEq σ] in
private theorem bounds_of_mem_thickening {x : EuclideanSpace ℂ (σ ⊕ Option σ)}
    (hx : x ∈ thickening (1 / 20) paramSet) :
    zPart x ∈ ball 0 (11 / 10) ∧ ∀ d, ‖x d‖ ≤ 3 := by
  obtain ⟨s, hs, hxs⟩ := mem_thickening_iff.1 hx
  rw [dist_eq_norm] at hxs
  refine ⟨?_, fun d ↦ ?_⟩
  · rw [mem_ball_zero_iff]
    have h1 : zPart x = zPart s + zPart (x - s) := by rw [← map_add, add_sub_cancel]
    calc ‖zPart x‖ ≤ ‖zPart s‖ + ‖zPart (x - s)‖ := h1 ▸ norm_add_le _ _
      _ ≤ 1 + ‖x - s‖ := add_le_add hs.1 (norm_zPart_le _)
      _ < 11 / 10 := by linarith
  · have h1 : x d = s d + (x - s) d := by simp
    calc ‖x d‖ ≤ ‖s d‖ + ‖(x - s) d‖ := h1 ▸ norm_add_le _ _
      _ ≤ 2 + ‖x - s‖ := add_le_add (norm_apply_le_of_mem_paramSet hs d) (PiLp.norm_apply_le _ _)
      _ ≤ 3 := by linarith

/-! ### The estimate -/

omit [DecidableEq σ] in
/-- The components of `f` inherit the hypotheses of the estimate. -/
private theorem component_bounds {f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2)}
    {z : EuclideanSpace ℂ σ} {U : Set (EuclideanSpace ℂ σ)} (hU : U ∈ nhds z)
    (hf : ∀ y ∈ U, ContDiffAt ℝ 2 f y) {ε : ℝ} (hf01 : ‖f z‖ ≤ 1 ∧ ‖fderiv ℝ f z‖ ≤ 1)
    (hdbar : ‖conjWirtingerDeriv f z‖ ≤ ε ∧
      ∀ b, ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv f y b) z‖ ≤ ε * ‖b‖) (i : Fin 2) :
    ContDiffAt ℝ 2 (fun y ↦ f y i) z ∧ ‖f z i‖ ≤ 1 ∧ ‖fderiv ℝ (fun y ↦ f y i) z‖ ≤ 1 ∧
      ‖conjWirtingerDeriv (fun y ↦ f y i) z‖ ≤ ε ∧
      ∀ b, ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv (fun y ↦ f y i) y b) z‖ ≤ ε * ‖b‖ := by
  have hz := hf z (mem_of_mem_nhds hU)
  set P := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) i
  have hP (u : EuclideanSpace ℂ (Fin 2)) : ‖P u‖ ≤ ‖u‖ := PiLp.norm_apply_le u i
  have hcomp {y : EuclideanSpace ℂ σ} (hy : ContDiffAt ℝ 2 f y) :
      conjWirtingerDeriv (fun y ↦ f y i) y = P.comp (conjWirtingerDeriv f y) :=
    P.conjWirtingerDeriv_comp_left (hy.differentiableAt two_ne_zero)
  refine ⟨(contDiffAt_piLp 2).1 hz i, hP _ |>.trans hf01.1, ?_, ?_, fun b ↦ ?_⟩
  · have hd : HasFDerivAt (fun y ↦ f y i) ((P.restrictScalars ℝ).comp (fderiv ℝ f z)) z :=
      (P.restrictScalars ℝ).hasFDerivAt.comp z
        (hz.differentiableAt two_ne_zero).hasFDerivAt
    rw [hd.fderiv]
    exact (opNorm_le_bound _ (norm_nonneg _) fun (v : EuclideanSpace ℂ σ) ↦
      (hP (fderiv ℝ f z v)).trans ((fderiv ℝ f z).le_opNorm v)).trans hf01.2
  · rw [hcomp hz]
    exact (opNorm_le_bound _ (norm_nonneg _) fun (v : EuclideanSpace ℂ σ) ↦
      (hP (conjWirtingerDeriv f z v)).trans ((conjWirtingerDeriv f z).le_opNorm v)).trans hdbar.1
  · have heq : (fun y ↦ conjWirtingerDeriv (fun y ↦ f y i) y b) =ᶠ[nhds z]
        fun y ↦ P (conjWirtingerDeriv f y b) :=
      Filter.eventually_of_mem hU fun y hy ↦ by dsimp only; rw [hcomp (hf y hy), comp_apply]
    have hdb : DifferentiableAt ℝ (fun y ↦ conjWirtingerDeriv f y b) z :=
      (hz.conjWirtingerDeriv_apply (m := 1) (by norm_num) b).differentiableAt one_ne_zero
    have hd : HasFDerivAt (fun y ↦ P (conjWirtingerDeriv f y b))
        ((P.restrictScalars ℝ).comp (fderiv ℝ (fun y ↦ conjWirtingerDeriv f y b) z)) z :=
      (P.restrictScalars ℝ).hasFDerivAt.comp z hdb.hasFDerivAt
    rw [heq.fderiv_eq, hd.fderiv]
    exact (opNorm_le_bound _ (norm_nonneg _) fun (v : EuclideanSpace ℂ σ) ↦
      (hP _).trans ((fderiv ℝ (fun y ↦ conjWirtingerDeriv f y b) z).le_opNorm v)).trans
      (hdbar.2 b)

omit [Fintype σ] [DecidableEq σ] in
private theorem rowCoeff_self (k : Fin 2) (x : EuclideanSpace ℂ (σ ⊕ Option σ)) :
    rowCoeff k k x = 1 := by
  simp [rowCoeff]

omit [Fintype σ] [DecidableEq σ] in
private theorem rowCoeff_of_ne {k i : Fin 2} (h : i ≠ k) (x : EuclideanSpace ℂ (σ ⊕ Option σ)) :
    rowCoeff k i x = x (Sum.inr none) := by
  simp [rowCoeff, h]

/-- The bound on `G_k` on the thickening of the parameter set. -/
private theorem norm_transPart_sub_holoPart_le
    {f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℂ (σ ⊕ Option σ)}
    (hx : x ∈ thickening (1 / 20) paramSet)
    (hf01 : ∀ i, ‖f (zPart x) i‖ ≤ 1 ∧ ‖fderiv ℝ (fun y ↦ f y i) (zPart x)‖ ≤ 1) (k : Fin 2) :
    ‖transPart f x - holoPart k x‖ ≤ 20 * (Fintype.card σ + 1) * (3 * Fintype.card σ + 1) := by
  obtain ⟨hzx, hxd⟩ := bounds_of_mem_thickening hx
  have hz2 : ‖zPart x‖ ≤ 2 := by rw [mem_ball_zero_iff] at hzx; linarith
  calc ‖transPart f x - holoPart k x‖ ≤ ∑ q, ‖(transPart f x - holoPart k x) q‖ :=
        PiLp.norm_le_sum_norm _
    _ ≤ ∑ _q : Fin 2 × Option σ, (10 * (3 * Fintype.card σ + 1) : ℝ) :=
        Finset.sum_le_sum fun q _ ↦ by
          rw [PiLp.sub_apply, transPart_apply]
          refine (norm_sub_le _ _).trans ?_
          have h1 := (PiLp.norm_apply_le _ q.2).trans
            (norm_transversalityMap_le (hf01 q.1).1 (hf01 q.1).2 hz2)
          have h2 := norm_holoPart_le (k := k) hxd q
          linarith
    _ = _ := by simp [Fintype.card_prod, Fintype.card_option]; ring

/-- Row `i` of `G_k(x) - w`, for `x = (z, λ, v)` with `|z| ≤ 1`, is bounded by `n + 2` times the
larger of `|f_w(z)_i|` and the norm of row `i` of `∂f_w(z)` minus row `i` of the rank-one matrix of
`x`. -/
private theorem norm_transPart_sub_holoPart_sub_apply_le
    {f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2)} {x : EuclideanSpace ℂ (σ ⊕ Option σ)}
    (hz : ‖zPart x‖ ≤ 1) (k i : Fin 2) (hdfi : DifferentiableAt ℝ (fun y ↦ f y i) (zPart x))
    (w : EuclideanSpace ℂ (Fin 2 × Option σ)) (o : Option σ) :
    ‖(transPart f x - holoPart k x - w) (i, o)‖ ≤ (Fintype.card σ + 2) *
      max ‖f (zPart x) i - w (i, none) - ∑ j, w (i, some j) * zPart x j‖
        ‖wirtingerDeriv (fun y ↦ f y i) (zPart x) -
            ∑ j, w (i, some j) • EuclideanSpace.proj (𝕜 := ℂ) j -
          rowCoeff k i x • ∑ j, x (Sum.inr (some j)) • EuclideanSpace.proj (𝕜 := ℂ) j‖ := by
  set w'' : EuclideanSpace ℂ (Option σ) :=
    WithLp.toLp 2 (fun o ↦ holoPart k x (i, o) + w (i, o))
  have hq : (transPart f x - holoPart k x - w) (i, o) =
      (transversalityMap (fun y ↦ f y i) (zPart x) - w'') o := by
    simp only [PiLp.sub_apply, transPart_apply, w'']
    ring
  have hval : f (zPart x) i - w'' none - ∑ j, w'' (some j) * zPart x j =
      f (zPart x) i - w (i, none) - ∑ j, w (i, some j) * zPart x j := by
    simp only [w'', holoPart_none, holoPart_some, zPart_apply, add_mul,
      Finset.sum_add_distrib]
    have : ∑ j, x (Sum.inl j) * (rowCoeff k i x * x (Sum.inr (some j))) =
        ∑ j, rowCoeff k i x * x (Sum.inr (some j)) * x (Sum.inl j) :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [this]
    ring
  have hsplit : ∑ j, w'' (some j) • EuclideanSpace.proj (𝕜 := ℂ) j =
      ∑ j, w (i, some j) • EuclideanSpace.proj (𝕜 := ℂ) j +
        rowCoeff k i x • ∑ j, x (Sum.inr (some j)) • EuclideanSpace.proj (𝕜 := ℂ) j := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show w'' (some j) = rowCoeff k i x * x (Sum.inr (some j)) + w (i, some j) by
      simp [w'', holoPart_some]]
    module
  rw [hq]
  refine (PiLp.norm_apply_le _ o).trans ((norm_transversalityMap_sub_le hdfi hz w'').trans ?_)
  rw [hval, wirtingerDeriv_sub_const_sub_sum_mul hdfi, hsplit, sub_add_eq_sub_sub]

/-- The heart of the estimate: if at a point `z` of the closed unit ball `|f_w(z)_i| < 2 ε` for both
rows and `‖A† y‖ < ε ‖y‖` for `A = ∂f_w(z)`, given by its rows, and `|y a| ≤ |y b|`, then some point
`x` of the parameter set has `G_a(x)` within `2 (n + 1) (n + 2) 2 ε` of `w`. -/
private theorem exists_mem_paramSet_norm_sub_lt
    {f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2)} {z : EuclideanSpace ℂ σ} (hz : ‖z‖ ≤ 1)
    (hdfi : ∀ i, DifferentiableAt ℝ (fun y ↦ f y i) z)
    (hfd : ∀ i, ‖fderiv ℝ (fun y ↦ f y i) z‖ ≤ 1) {w : EuclideanSpace ℂ (Fin 2 × Option σ)}
    (hw : ‖w‖ ≤ 1) {ε : ℝ} (hfw : ∀ i, ‖f z i - w (i, none) - ∑ j, w (i, some j) * z j‖ < 2 * ε)
    (A : EuclideanSpace ℂ σ →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hA : ∀ i, (EuclideanSpace.proj i).comp A =
      wirtingerDeriv (fun y ↦ f y i) z - ∑ j, w (i, some j) • EuclideanSpace.proj (𝕜 := ℂ) j)
    {y : EuclideanSpace ℂ (Fin 2)} (hy : ‖adjoint A y‖ < ε * ‖y‖) {a b : Fin 2} (hab : a ≠ b)
    (hyab : ‖y a‖ ≤ ‖y b‖) :
    ∃ x ∈ paramSet, ‖transPart f x - holoPart a x - w‖ <
      2 * (Fintype.card σ + 1) * ((Fintype.card σ + 2) * (2 * ε)) := by
  have hy0 : 0 < ‖y‖ := by
    by_contra h0
    have : ‖y‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, mul_zero] at hy
    exact (norm_nonneg _).not_gt hy
  have hε : 0 < ε := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hy) hy0.le
  have hyb : y b ≠ 0 := by
    intro h0
    have := PiLp.norm_le_sum_norm y
    rw [sum_fin_two_eq_add hab fun i ↦ ‖y i‖] at this
    rw [h0, norm_zero] at hyab this
    linarith
  set μ := -(starRingEnd ℂ (y a) / starRingEnd ℂ (y b))
  have hμ : ‖μ‖ ≤ 1 := by
    simp only [μ, norm_neg, norm_div, Complex.norm_conj]
    exact div_le_one_of_le₀ hyab (norm_nonneg _)
  set Aa := (EuclideanSpace.proj (𝕜 := ℂ) a).comp A
  obtain ⟨x, hxz, hxl, hxv⟩ : ∃ x : EuclideanSpace ℂ (σ ⊕ Option σ), zPart x = z ∧
      x (Sum.inr none) = μ ∧ ∀ j, x (Sum.inr (some j)) = Aa (EuclideanSpace.single j 1) :=
    ⟨WithLp.toLp 2 (Sum.elim (fun j ↦ z j)
      (fun o ↦ Option.elim o μ fun j ↦ Aa (EuclideanSpace.single j 1))),
      by ext j; simp [zPart_apply], rfl, fun _ ↦ rfl⟩
  have hAa (j : σ) : ‖Aa (EuclideanSpace.single j 1)‖ ≤ 2 := by
    have h' : Aa (EuclideanSpace.single j 1) =
        wirtingerDeriv (fun y ↦ f y a) z (EuclideanSpace.single j 1) - w (a, some j) := by
      simp [Aa, hA a]
    rw [h']
    have hwj : ‖w (a, some j)‖ ≤ 1 := (PiLp.norm_apply_le _ _).trans hw
    have := norm_wirtingerDeriv_single_le (hfd a) j
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hxS : x ∈ paramSet := by
    refine ⟨by rw [hxz]; exact hz, fun o ↦ ?_⟩
    rcases o with _ | j
    · rw [hxl]; linarith
    · rw [hxv]; exact hAa j
  have hv : ∑ j, x (Sum.inr (some j)) • EuclideanSpace.proj (𝕜 := ℂ) j = Aa := by
    simp only [hxv]
    exact sum_apply_single_smul_proj Aa
  refine ⟨x, hxS, ?_⟩
  have hrow (q : Fin 2 × Option σ) :
      ‖(transPart f x - holoPart a x - w) q‖ < (Fintype.card σ + 2) * (2 * ε) := by
    obtain ⟨i, o⟩ := q
    have h := norm_transPart_sub_holoPart_sub_apply_le (hxz ▸ hz) a i
      (hxz ▸ hdfi i) w o
    rw [hxz, hv, ← hA i] at h
    refine h.trans_lt (mul_lt_mul_of_pos_left (max_lt (hfw i) ?_) (by positivity))
    by_cases hia : i = a
    · subst hia
      rw [rowCoeff_self, one_smul, sub_self, norm_zero]
      positivity
    · have hib : i = b := by
        fin_cases a <;> fin_cases b <;> fin_cases i <;> simp_all
      subst hib
      rw [rowCoeff_of_ne hia, hxl]
      have h2 := norm_proj_comp_sub_smul_mul_le A hab hyab hyb
      refine lt_of_mul_lt_mul_right ?_ hy0.le
      linarith
  calc _ ≤ ∑ q, ‖(transPart f x - holoPart a x - w) q‖ := PiLp.norm_le_sum_norm _
    _ < ∑ _q : Fin 2 × Option σ, (Fintype.card σ + 2) * (2 * ε) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ hrow q
    _ = _ := by simp [Fintype.card_prod, Fintype.card_option]

omit [DecidableEq σ] in
/-- **Local quantitative transversality for maps to `ℂ²`.** There are an exponent `p > 0`,
depending only on `n = card σ`, and `δ₀ > 0` such that the following holds for `0 < δ < δ₀`, with
`ε = δ / (log (1 / δ)) ^ p`. Let `f : ℂⁿ → ℂ²` be `C²` on the ball of radius `11 / 10`, with
`|f| ≤ 1` and `‖Df‖ ≤ 1` there, and with `‖∂̄f‖ ≤ ε` and `‖D(∂̄f(·) b)‖ ≤ ε ‖b‖` for all `b`
there. Then some `w ∈ ℂ^(2 × (n + 1))`, indexed by `Fin 2 × Option σ`, has `‖w‖ ≤ δ` and, for
`f_w(z)_i = f(z)_i - w (i, none) - Σ_j w (i, some j) z_j`, at every point `z` of the closed unit
ball either `ε ≤ |f_w z|` or `ε ‖y‖ ≤ ‖∂f_w(z)† y‖` for every `y ∈ ℂ²`. -/
theorem exists_norm_le_forall_le_norm_or_le_norm_adjoint_of_dbar_le :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2),
        (∀ z ∈ ball 0 (11 / 10), ContDiffAt ℝ 2 f z) →
        (∀ z ∈ ball 0 (11 / 10), ‖f z‖ ≤ 1 ∧ ‖fderiv ℝ f z‖ ≤ 1) →
        (∀ z ∈ ball 0 (11 / 10), ‖conjWirtingerDeriv f z‖ ≤ δ / Real.log (1 / δ) ^ p ∧
          ∀ b, ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv f y b) z‖ ≤
            δ / Real.log (1 / δ) ^ p * ‖b‖) →
        ∃ w : EuclideanSpace ℂ (Fin 2 × Option σ), ‖w‖ ≤ δ ∧ ∀ z ∈ closedBall 0 1,
          δ / Real.log (1 / δ) ^ p ≤
              ‖f z - WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * z j)‖ ∨
            ∀ y, δ / Real.log (1 / δ) ^ p * ‖y‖ ≤
              ‖adjoint (wirtingerDeriv (fun u ↦ f u -
                WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * u j)) z) y‖ := by
  classical
  set n := Fintype.card σ
  have hι : Fintype.card (Fin 2 × Option σ) = Fintype.card (σ ⊕ Option σ) + 1 := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, Fintype.card_option]
    ring
  set p₀ := 2 * Fintype.card (σ ⊕ Option σ) * Fintype.card (Fin 2 × Option σ)
  have hS₀ : (⋃ _k : Fin 2, paramSet (σ := σ)).Nonempty :=
    ⟨0, Set.mem_iUnion.2 ⟨0, by simp [paramSet]⟩⟩
  obtain ⟨c, hc, δ₁, hδ₁, havoid⟩ := exists_infDist_iUnion_image_ge hι (κ := Fin 2)
    (S := fun _ ↦ paramSet) (fun _ ↦ isCompact_paramSet) hS₀ (r := 1 / 20) (by norm_num)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set K : ℝ := 20 * (n + 1) * (3 * n + 1)
  have hK : 1 ≤ K := by simp only [K]; nlinarith
  have hK0 : 0 < K := by linarith
  set C : ℝ := 4 * (n + 1) * (3 * n + 2)
  obtain ⟨δ₂, hδ₂, hsmall⟩ := exists_pos_forall_mul_div_log_pow_le (C := C) hc hδ₁ hK p₀
  refine ⟨p₀ + 1, Nat.succ_pos _, min δ₂ 1, by positivity, fun δ hδ hδδ₀ f hf hf01 hdbar ↦ ?_⟩
  obtain ⟨hδK, hL, hε⟩ := hsmall δ hδ (hδδ₀.trans_le (min_le_left _ _))
  have hδ1 : δ ≤ 1 := (hδδ₀.trans_le (min_le_right _ _)).le
  set ε := δ / Real.log (1 / δ) ^ (p₀ + 1)
  set η := c * (δ / K) / Real.log (1 / (δ / K)) ^ p₀
  have hε0 : 0 < ε := by positivity
  have hKn : ‖((K : ℂ)⁻¹)‖ = K⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hK0.le]
  have hcomp {z : EuclideanSpace ℂ σ} (hz : z ∈ ball 0 (11 / 10)) (i : Fin 2) :=
    component_bounds (isOpen_ball.mem_nhds hz) hf (hf01 z hz) (hdbar z hz) i
  set G : Fin 2 → EuclideanSpace ℂ (σ ⊕ Option σ) → EuclideanSpace ℂ (Fin 2 × Option σ) :=
    fun k ↦ ((K : ℂ)⁻¹) • (transPart f - holoPart k)
  have hGc (k : Fin 2) (x) (hx : x ∈ thickening (1 / 20) paramSet) :
      ContDiffAt ℝ 1 (G k) x := by
    obtain ⟨hzx, -⟩ := bounds_of_mem_thickening hx
    exact ((contDiffAt_transPart (hf _ hzx)).sub
      ((contDiff_holoPart k).restrict_scalars ℝ).contDiffAt).const_smul ((K : ℂ)⁻¹)
  have hGn (k : Fin 2) (x) (hx : x ∈ thickening (1 / 20) paramSet) : ‖G k x‖ ≤ 1 := by
    obtain ⟨hzx, -⟩ := bounds_of_mem_thickening hx
    simp only [G, Pi.smul_apply, Pi.sub_apply]
    rw [norm_smul, hKn, inv_mul_le_iff₀ hK0, mul_one]
    exact norm_transPart_sub_holoPart_le hx
      (fun i ↦ ⟨(hcomp hzx i).2.1, (hcomp hzx i).2.2.1⟩) k
  have hGd (k : Fin 2) (x) (hx : x ∈ thickening (1 / 20) paramSet) (d : σ ⊕ Option σ) :
      ‖conjWirtingerDeriv (G k) x (EuclideanSpace.single d 1)‖ ≤ η := by
    obtain ⟨hzx, -⟩ := bounds_of_mem_thickening hx
    have hz2 : ‖zPart x‖ ≤ 2 := by rw [mem_ball_zero_iff] at hzx; linarith
    have hdT : DifferentiableAt ℝ (transPart f) x :=
      (contDiffAt_transPart (hf _ hzx)).differentiableAt one_ne_zero
    have hdH : DifferentiableAt ℂ (holoPart k) x :=
      ((contDiff_holoPart k).differentiable one_ne_zero) x
    simp only [G]
    rw [conjWirtingerDeriv_const_smul, smul_apply, norm_smul, hKn,
      conjWirtingerDeriv_sub hdT (hdH.restrictScalars ℝ), hdH.conjWirtingerDeriv_eq_zero,
      sub_zero]
    have h := norm_conjWirtingerDeriv_transPart_le (hf _ hzx)
      (fun i ↦ (hcomp hzx i).2.2.2.1) (fun i ↦ (hcomp hzx i).2.2.2.2) hz2
      (EuclideanSpace.single d 1)
    simp only [PiLp.norm_single, norm_one, mul_one] at h
    calc _ ≤ 1 * (2 * (n + 1) * ((3 * n + 1) * ε)) :=
          mul_le_mul (inv_le_one_of_one_le₀ hK) h (norm_nonneg _) zero_le_one
      _ ≤ C * ε := by simp only [C]; nlinarith
      _ ≤ η := hε
  obtain ⟨w', hw', hdist⟩ := havoid (δ / K) (by positivity) hδK G hGc hGn hGd
  have hKw : ‖(K : ℂ) • w'‖ ≤ δ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hK0.le]
    calc K * ‖w'‖ ≤ K * (δ / K) := mul_le_mul_of_nonneg_left hw' hK0.le
      _ = δ := by field_simp
  refine ⟨(K : ℂ) • w', hKw, fun z hz ↦ ?_⟩
  set w := (K : ℂ) • w' with hw_def
  have hzB : z ∈ ball (0 : EuclideanSpace ℂ σ) (11 / 10) :=
    closedBall_subset_ball (by norm_num) hz
  have hdfi (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ f y i) z :=
    (hcomp hzB i).1.differentiableAt two_ne_zero
  have hc : DifferentiableAt ℂ (fun u : EuclideanSpace ℂ σ ↦
      WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * u j)) z := by
    rw [differentiableAt_euclidean]
    intro i
    exact (differentiableAt_const _).add (DifferentiableAt.fun_sum fun j _ ↦
      (differentiableAt_const _).mul (EuclideanSpace.proj (𝕜 := ℂ) j).differentiableAt)
  have hfwd : DifferentiableAt ℝ (fun u ↦ f u -
      WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * u j)) z :=
    ((hf z hzB).differentiableAt two_ne_zero).sub (hc.restrictScalars ℝ)
  have hA (i : Fin 2) : (EuclideanSpace.proj i).comp (wirtingerDeriv (fun u ↦ f u -
      WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * u j)) z) =
      wirtingerDeriv (fun y ↦ f y i) z - ∑ j, w (i, some j) • EuclideanSpace.proj j := by
    refine ((EuclideanSpace.proj (𝕜 := ℂ) i).wirtingerDeriv_comp_left hfwd).symm.trans ?_
    have : (fun y ↦ EuclideanSpace.proj (𝕜 := ℂ) i (f y -
        WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * y j))) =
        fun y ↦ f y i - w (i, none) - ∑ j, w (i, some j) * y j := by
      funext y
      simp [sub_sub]
    rw [this]
    exact wirtingerDeriv_sub_const_sub_sum_mul (hdfi i) _ _
  by_cases h1 : ε ≤ ‖f z - WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * z j)‖
  · exact Or.inl h1
  refine Or.inr fun y ↦ ?_
  by_contra hy
  rw [not_le] at h1 hy
  have hfw (i : Fin 2) : ‖f z i - w (i, none) - ∑ j, w (i, some j) * z j‖ < 2 * ε := by
    have := (PiLp.norm_apply_le
      (f z - WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * z j)) i).trans_lt h1
    rw [PiLp.sub_apply, PiLp.toLp_apply, ← sub_sub] at this
    linarith
  have hlt : ∀ a b : Fin 2, a ≠ b → ‖y a‖ ≤ ‖y b‖ → False := fun a b hab hyab ↦ by
    obtain ⟨x, hxS, hx⟩ := exists_mem_paramSet_norm_sub_lt (mem_closedBall_zero_iff.1 hz) hdfi
      (fun i ↦ (hcomp hzB i).2.2.1) (hKw.trans hδ1) hfw _ hA hy hab hyab
    have h1' : η ≤ ‖G a x - w'‖ := by
      rw [← dist_eq_norm']
      exact hdist.trans (infDist_le_dist_of_mem
        (Set.mem_iUnion.2 ⟨a, Set.mem_image_of_mem _ hxS⟩))
    have h2' : ‖G a x - w'‖ ≤ ‖transPart f x - holoPart a x - w‖ := by
      have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
      have : G a x - w' = ((K : ℂ)⁻¹) • (transPart f x - holoPart a x - w) := by
        simp only [G, Pi.smul_apply, Pi.sub_apply, hw_def, smul_sub, smul_smul,
          inv_mul_cancel₀ hKc, one_smul]
      rw [this, norm_smul, hKn]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hK)
    have hCε : 2 * (n + 1) * ((n + 2) * (2 * ε)) ≤ C * ε := by
      have : 0 ≤ n * (n + 1) * ε := by positivity
      simp only [C]
      nlinarith
    linarith
  rcases le_total ‖y 0‖ ‖y 1‖ with h | h
  · exact hlt 0 1 (by decide) h
  · exact hlt 1 0 (by decide) h

end SymplecticGeometry

end
