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

/-- If `|y a| ≤ |y b|`, the row `b` of `B : E → ℂ²` differs from `λ` times its row `a`, for
`λ = -conj (y a) / conj (y b)`, by an operator of norm at most `2 ‖adjoint B y‖ / ‖y‖`. -/
private theorem norm_proj_comp_sub_smul_mul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (B : E →L[ℂ] EuclideanSpace ℂ (Fin 2))
    {y : EuclideanSpace ℂ (Fin 2)} {a b : Fin 2} (hab : a ≠ b) (hy : ‖y a‖ ≤ ‖y b‖)
    (hyb : y b ≠ 0) :
    ‖(EuclideanSpace.proj b).comp B -
        (-(starRingEnd ℂ (y a) / starRingEnd ℂ (y b))) • (EuclideanSpace.proj a).comp B‖ *
      ‖y‖ ≤ 2 * ‖adjoint B y‖ := by
  have hsum (g : Fin 2 → ℝ) : ∑ i, g i = g a + g b :=
    Fintype.sum_eq_add a b hab fun c hc ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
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
    rw [hsum fun i ↦ ‖y i‖] at this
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
  sorry

end SymplecticGeometry

end
