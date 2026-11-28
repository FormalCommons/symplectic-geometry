/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Complex.Wirtinger.Basic
public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.FlatDbar
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import SymplecticGeometry.Analysis.Calculus.FDeriv.Equiv
import SymplecticGeometry.Analysis.Complex.Avoidance
import SymplecticGeometry.Analysis.InnerProductSpace.Adjoint
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Analysis.Complex.Wirtinger.Basic
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.LocalTransversality
import TauCeti.Analysis.InnerProductSpace.PiL2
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
* `SymplecticGeometry.exists_norm_le_forall_le_norm_or_le_norm_adjoint_of_dbar_le_of_one_le`: the
  same estimate for maps bounded in `C¹` by any `A ≥ 1`, with `p` and the threshold on `δ`
  depending only on `A` and `n`. It is the previous estimate for `A⁻¹ f` with the parameter
  `δ / A`, as in the proof of `SymplecticGeometry.exists_norm_le_max_ge_of_dbar_le_of_one_le`.
* `SymplecticGeometry.exists_norm_le_forall_le_norm_or_le_norm_sum_smul_flatDel_of_flatDbar_le`:
  the estimate with a `C¹` bound `A ≥ 1` for maps `f : StdSpace ι → ℂ²`, with hypotheses on the
  flat `∂̄` `SymplecticGeometry.flatDbar` of the two components and the complex coordinates
  `TauCeti.complexToRealEuclideanCoord`. The adjoint of `∂f_w(z)` at `y` is replaced by the
  covector `Σ_i conj (y_i) ∂(f_w)_i(z)`, for the flat `∂` `SymplecticGeometry.flatDel`, which has
  the same norm. It is the previous estimate for `f ∘ e`, for the isometry
  `e = TauCeti.complexToRealEuclideanIsometry ι`, as in the proof of
  `SymplecticGeometry.exists_norm_le_max_ge_of_flatDbar_le`; bounding the conjugate Wirtinger
  derivative of `f ∘ e` by those of its components costs a factor `2`, absorbed by one more
  power of `log (1 / δ)`.
* `SymplecticGeometry.norm_adjoint_wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply`: for
  `g : StdSpace ι → ℂ^κ`, the norm of `∂(g ∘ e)(u)† y` is that of `Σ_i conj (y_i) ∂g_i(e u)`.

## Implementation notes

A linear map `A : ℂⁿ → ℂ²` whose adjoint is small on a vector `y` is close to a matrix of rank at
most one: if `|y₀| ≤ |y₁|`, the second row of `A` is within `2 ‖A† y‖ / ‖y‖` of `λ` times the
first, for `λ = -conj y₀ / conj y₁` with `|λ| ≤ 1`, and symmetrically
(`ContinuousLinearMap.norm_proj_comp_sub_smul_proj_comp_mul_le`). So the matrices to avoid are,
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

* [D. Auroux, *A remark about Donaldson's construction of symplectic submanifolds*][Auroux2002],
  Proposition 3.
* [D. Auroux, *Symplectic 4-manifolds as branched coverings of ℂℙ²*][Auroux2000], Proposition 2.
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997].
* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999].
-/

public section

open Metric TauCeti ContinuousLinearMap

namespace SymplecticGeometry

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-! ### The parameter space `(z, λ, v)` and the maps `G_k` -/

/-- The coordinates `z` of a point `(z, λ, v)` of `ℂ^(σ ⊕ Option σ)`, where `λ` is the
coordinate `inr none` and `v_j` the coordinate `inr (some j)`: the first block of
`EuclideanSpace.sumEquivProd`. -/
private noncomputable def zPart : EuclideanSpace ℂ (σ ⊕ Option σ) →L[ℂ] EuclideanSpace ℂ σ :=
  (ContinuousLinearMap.fst ℂ _ _).comp
    (EuclideanSpace.sumEquivProd (𝕜 := ℂ) (ι := σ) (κ := Option σ)).toContinuousLinearMap

omit [DecidableEq σ] in
private theorem zPart_def (x : EuclideanSpace ℂ (σ ⊕ Option σ)) :
    zPart x = (EuclideanSpace.sumEquivProd x).1 :=
  (rfl)

omit [DecidableEq σ] in
private theorem zPart_apply (x : EuclideanSpace ℂ (σ ⊕ Option σ)) (j : σ) :
    zPart x j = x (Sum.inl j) := by
  rw [zPart_def, EuclideanSpace.sumEquivProd_apply_fst]

omit [DecidableEq σ] in
private theorem norm_zPart_le (x : EuclideanSpace ℂ (σ ⊕ Option σ)) : ‖zPart x‖ ≤ ‖x‖ := by
  have h := EuclideanSpace.norm_sq_sumEquivProd x
  rw [zPart_def]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg ‖(EuclideanSpace.sumEquivProd x).2‖])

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
/-- The witness of the estimate: a point `(z, μ, v)` of the parameter set whose coordinates `v`
are the values of a covector `B` on the standard basis. -/
private theorem exists_mem_paramSet_sum_smul_proj_eq {z : EuclideanSpace ℂ σ} (hz : ‖z‖ ≤ 1)
    {μ : ℂ} (hμ : ‖μ‖ ≤ 2) (B : EuclideanSpace ℂ σ →L[ℂ] ℂ)
    (hB : ∀ j, ‖B (EuclideanSpace.single j 1)‖ ≤ 2) :
    ∃ x ∈ paramSet, zPart x = z ∧ x (Sum.inr none) = μ ∧
      ∑ j, x (Sum.inr (some j)) • EuclideanSpace.proj (𝕜 := ℂ) j = B := by
  set x : EuclideanSpace ℂ (σ ⊕ Option σ) := WithLp.toLp 2 (Sum.elim (fun j ↦ z j)
    (fun o ↦ Option.elim o μ fun j ↦ B (EuclideanSpace.single j 1)))
  have hxz : zPart x = z := by ext j; simp [x, zPart_apply]
  refine ⟨x, ⟨hxz ▸ hz, fun o ↦ ?_⟩, hxz, by simp [x], ?_⟩
  · rcases o with _ | j
    · simpa [x] using hμ
    · simpa [x] using hB j
  · exact EuclideanSpace.ext_continuousLinearMap_single fun j ↦ by simp [x]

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
  -- Since `‖A† y‖ < ε ‖y‖`, both `y` and `ε` are nonzero.
  have hy0 : 0 < ‖y‖ := by
    by_contra h0
    have : ‖y‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, mul_zero] at hy
    exact (norm_nonneg _).not_gt hy
  have hε : 0 < ε := pos_of_mul_pos_left ((norm_nonneg _).trans_lt hy) hy0.le
  -- The witness `x = (z, μ, v)`: the ratio `μ` of the two rows that the linear algebra gives,
  -- and the row `a` of `A` as `v`.
  set μ := -(starRingEnd ℂ (y a) / starRingEnd ℂ (y b))
  have hμ : ‖μ‖ ≤ 1 := by
    simp only [μ, norm_neg, norm_div, Complex.norm_conj]
    exact div_le_one_of_le₀ hyab (norm_nonneg _)
  set Aa := (EuclideanSpace.proj (𝕜 := ℂ) a).comp A
  have hAa (j : σ) : ‖Aa (EuclideanSpace.single j 1)‖ ≤ 2 := by
    have h' : Aa (EuclideanSpace.single j 1) =
        wirtingerDeriv (fun y ↦ f y a) z (EuclideanSpace.single j 1) - w (a, some j) := by
      simp [Aa, hA a]
    rw [h']
    have hwj : ‖w (a, some j)‖ ≤ 1 := (PiLp.norm_apply_le _ _).trans hw
    have := norm_wirtingerDeriv_single_le (hfd a) j
    calc _ ≤ _ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  obtain ⟨x, hxS, hxz, hxl, hv⟩ :=
    exists_mem_paramSet_sum_smul_proj_eq hz (hμ.trans one_le_two) Aa hAa
  refine ⟨x, hxS, ?_⟩
  -- Each coordinate of `G_a(x) - w` is below `(n + 2) 2 ε`: on row `a` the rank-one matrix of `x`
  -- is row `a` of `A`, and on row `b` it is within `ε` of row `b` of `A` by the linear algebra.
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
      have h2 := A.norm_proj_comp_sub_smul_proj_comp_mul_le y hab hyab
      refine lt_of_mul_lt_mul_right ?_ hy0.le
      linarith
  calc _ ≤ ∑ q, ‖(transPart f x - holoPart a x - w) q‖ := PiLp.norm_le_sum_norm _
    _ < ∑ _q : Fin 2 × Option σ, (Fintype.card σ + 2) * (2 * ε) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun q _ ↦ hrow q
    _ = _ := by simp [Fintype.card_prod, Fintype.card_option]

/-- The hypotheses of the avoidance estimate for `G_k = transPart f - holoPart k`: on the
thickening of the parameter set it is `C¹`, it is bounded by `20 (n + 1) (3 n + 1)`, and its `∂̄`
on each standard basis vector is bounded by `2 (n + 1) (3 n + 1) ε`. -/
private theorem transPart_sub_holoPart_bounds
    {f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2)} {ε : ℝ}
    (hf : ∀ z ∈ ball 0 (11 / 10), ContDiffAt ℝ 2 f z)
    (hf01 : ∀ z ∈ ball 0 (11 / 10), ‖f z‖ ≤ 1 ∧ ‖fderiv ℝ f z‖ ≤ 1)
    (hdbar : ∀ z ∈ ball 0 (11 / 10), ‖conjWirtingerDeriv f z‖ ≤ ε ∧
      ∀ b, ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv f y b) z‖ ≤ ε * ‖b‖)
    (k : Fin 2) {x : EuclideanSpace ℂ (σ ⊕ Option σ)} (hx : x ∈ thickening (1 / 20) paramSet) :
    ContDiffAt ℝ 1 (transPart f - holoPart k) x ∧
      ‖transPart f x - holoPart k x‖ ≤ 20 * (Fintype.card σ + 1) * (3 * Fintype.card σ + 1) ∧
      ∀ d : σ ⊕ Option σ,
        ‖conjWirtingerDeriv (transPart f - holoPart k) x (EuclideanSpace.single d 1)‖ ≤
          2 * (Fintype.card σ + 1) * ((3 * Fintype.card σ + 1) * ε) := by
  obtain ⟨hzx, -⟩ := bounds_of_mem_thickening hx
  have hz2 : ‖zPart x‖ ≤ 2 := by rw [mem_ball_zero_iff] at hzx; linarith
  have hcomp (i : Fin 2) :=
    component_bounds (isOpen_ball.mem_nhds hzx) hf (hf01 _ hzx) (hdbar _ hzx) i
  have hT := contDiffAt_transPart (hf _ hzx)
  have hH := contDiff_holoPart (σ := σ) k
  refine ⟨hT.sub (hH.restrict_scalars ℝ).contDiffAt,
    norm_transPart_sub_holoPart_le hx (fun i ↦ ⟨(hcomp i).2.1, (hcomp i).2.2.1⟩) k, fun d ↦ ?_⟩
  have hdH : DifferentiableAt ℂ (holoPart k) x := (hH.differentiable one_ne_zero) x
  rw [conjWirtingerDeriv_sub (hT.differentiableAt one_ne_zero) (hdH.restrictScalars ℝ),
    hdH.conjWirtingerDeriv_eq_zero, sub_zero]
  simpa only [PiLp.norm_single, norm_one, mul_one] using
    norm_conjWirtingerDeriv_transPart_le (hf _ hzx) (fun i ↦ (hcomp i).2.2.2.1)
      (fun i ↦ (hcomp i).2.2.2.2) hz2 (EuclideanSpace.single d 1)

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
  -- The constants: the avoidance estimate for two maps on the parameter set gives `c`, `δ₁` and
  -- the exponent `p₀`; `K` bounds `|G_k|` and `C` absorbs the other constants.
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
  have hK : 1 ≤ K := by simp only [K]; nlinarith [hn]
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
  -- The avoidance estimate for the two maps `K⁻¹ G_k` gives `w'`, and the perturbation is `K w'`.
  set G : Fin 2 → EuclideanSpace ℂ (σ ⊕ Option σ) → EuclideanSpace ℂ (Fin 2 × Option σ) :=
    fun k ↦ ((K : ℂ)⁻¹) • (transPart f - holoPart k)
  have hGc (k : Fin 2) (x) (hx : x ∈ thickening (1 / 20) paramSet) :
      ContDiffAt ℝ 1 (G k) x :=
    (transPart_sub_holoPart_bounds hf hf01 hdbar k hx).1.const_smul ((K : ℂ)⁻¹)
  have hGn (k : Fin 2) (x) (hx : x ∈ thickening (1 / 20) paramSet) : ‖G k x‖ ≤ 1 := by
    simp only [G, Pi.smul_apply, Pi.sub_apply]
    rw [norm_smul, hKn, inv_mul_le_iff₀ hK0, mul_one]
    exact (transPart_sub_holoPart_bounds hf hf01 hdbar k hx).2.1
  have hGd (k : Fin 2) (x) (hx : x ∈ thickening (1 / 20) paramSet) (d : σ ⊕ Option σ) :
      ‖conjWirtingerDeriv (G k) x (EuclideanSpace.single d 1)‖ ≤ η := by
    simp only [G]
    rw [conjWirtingerDeriv_const_smul, smul_apply, norm_smul, hKn]
    calc _ ≤ 1 * (2 * (n + 1) * ((3 * n + 1) * ε)) :=
          mul_le_mul (inv_le_one_of_one_le₀ hK)
            ((transPart_sub_holoPart_bounds hf hf01 hdbar k hx).2.2 d) (norm_nonneg _)
            zero_le_one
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
  have hA (i : Fin 2) := proj_comp_wirtingerDeriv_sub_const_sub_sum_mul
    ((hf z hzB).differentiableAt two_ne_zero) (fun i ↦ w (i, none)) (fun i j ↦ w (i, some j)) i
  -- At `z`, either `|f_w z| ≥ ε`, or suppose `‖∂f_w(z)† y‖ < ε ‖y‖` for some `y`.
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
  -- Then, for the index `b` where `|y|` is larger, `G_a` comes within `C ε < η` of `w`, against
  -- the choice of `w'`.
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

omit [DecidableEq σ] in
/-- **Local quantitative transversality for maps to `ℂ²` with a `C¹` bound `A`.** For every
`A ≥ 1` there are an exponent `p > 0` and `δ₀ > 0`, depending only on `A` and `n = card σ`, such
that the following holds for `0 < δ < δ₀`, with `ε = δ / (log (1 / δ)) ^ p`. Let `f : ℂⁿ → ℂ²` be
`C²` on the ball of radius `11 / 10`, with `|f| ≤ A` and `‖Df‖ ≤ A` there, and with `‖∂̄f‖ ≤ ε` and
`‖D(∂̄f(·) b)‖ ≤ ε ‖b‖` for all `b` there. Then some `w ∈ ℂ^(2 × (n + 1))`, indexed by
`Fin 2 × Option σ`, has `‖w‖ ≤ δ` and, for
`f_w(z)_i = f(z)_i - w (i, none) - Σ_j w (i, some j) z_j`, at every point `z` of the closed unit
ball either `ε ≤ |f_w z|` or `ε ‖y‖ ≤ ‖∂f_w(z)† y‖` for every `y ∈ ℂ²`. -/
theorem exists_norm_le_forall_le_norm_or_le_norm_adjoint_of_dbar_le_of_one_le {A : ℝ}
    (hA : 1 ≤ A) :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ f : EuclideanSpace ℂ σ → EuclideanSpace ℂ (Fin 2),
        (∀ z ∈ ball 0 (11 / 10), ContDiffAt ℝ 2 f z) →
        (∀ z ∈ ball 0 (11 / 10), ‖f z‖ ≤ A ∧ ‖fderiv ℝ f z‖ ≤ A) →
        (∀ z ∈ ball 0 (11 / 10), ‖conjWirtingerDeriv f z‖ ≤ δ / Real.log (1 / δ) ^ p ∧
          ∀ b, ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv f y b) z‖ ≤
            δ / Real.log (1 / δ) ^ p * ‖b‖) →
        ∃ w : EuclideanSpace ℂ (Fin 2 × Option σ), ‖w‖ ≤ δ ∧ ∀ z ∈ closedBall 0 1,
          δ / Real.log (1 / δ) ^ p ≤
              ‖f z - WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * z j)‖ ∨
            ∀ y, δ / Real.log (1 / δ) ^ p * ‖y‖ ≤
              ‖adjoint (wirtingerDeriv (fun u ↦ f u -
                WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * u j)) z) y‖ := by
  obtain ⟨p, -, δ₁, hδ₁, H⟩ := exists_norm_le_forall_le_norm_or_le_norm_adjoint_of_dbar_le (σ := σ)
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    exists_pos_forall_mul_div_log_pow_le (c := 1) (C := 1) one_pos hδ₁ hA p
  refine ⟨p + 1, Nat.succ_pos _, δ₀, hδ₀, fun δ hδ hδδ₀ f hf hfA hdbar ↦ ?_⟩
  obtain ⟨hδA, hL, hε⟩ := hsmall δ hδ hδδ₀
  simp only [one_mul] at hε
  set ε := δ / Real.log (1 / δ) ^ (p + 1)
  set ε' := δ / A / Real.log (1 / (δ / A)) ^ p
  have hA0 : 0 < A := by linarith
  have hε0 : 0 ≤ ε := by positivity
  have hεA : A⁻¹ * ε ≤ ε' :=
    (mul_le_of_le_one_left hε0 (inv_le_one_of_one_le₀ hA)).trans hε
  -- The estimate for `A = 1` applies to `c • f` for `c = A⁻¹`, with the parameter `δ / A`.
  set c : ℂ := ((A⁻¹ : ℝ) : ℂ)
  have hc : ‖c‖ = A⁻¹ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have : Invertible c := invertibleOfNonzero (by simpa [c] using hA0.ne')
  obtain ⟨w', hw', hw'z⟩ := H (δ / A) (by positivity) hδA (c • f)
    (fun z hz ↦ (hf z hz).const_smul c)
    (fun z hz ↦ by
      obtain ⟨h0, h1⟩ := hfA z hz
      rw [Pi.smul_apply, fderiv_const_smul_of_invertible c, norm_smul, norm_smul, hc]
      exact ⟨(mul_le_mul_of_nonneg_left h0 (by positivity)).trans (inv_mul_cancel₀ hA0.ne').le,
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (inv_mul_cancel₀ hA0.ne').le⟩)
    (fun z hz ↦ by
      obtain ⟨h0, h1⟩ := hdbar z hz
      refine ⟨?_, fun b ↦ ?_⟩
      · rw [conjWirtingerDeriv_const_smul, norm_smul, hc]
        exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans hεA
      · have : (fun y ↦ conjWirtingerDeriv (c • f) y b) =
            c • fun y ↦ conjWirtingerDeriv f y b := by
          ext1 y
          rw [conjWirtingerDeriv_const_smul, smul_apply, Pi.smul_apply]
        rw [this, fderiv_const_smul_of_invertible, norm_smul, hc]
        calc A⁻¹ * ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv f y b) z‖ ≤ A⁻¹ * (ε * ‖b‖) := by
              gcongr
              exact h1 b
          _ ≤ ε' * ‖b‖ := by rw [← mul_assoc]; gcongr)
  refine ⟨(A : ℂ) • w', ?_, fun z hz ↦ ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hA0.le]
    calc A * ‖w'‖ ≤ A * (δ / A) := mul_le_mul_of_nonneg_left hw' hA0.le
      _ = δ := by field_simp
  -- The affine correction of `c • f` by `w'` is `c` times that of `f` by `A • w'`.
  have hcomp : (fun u ↦ (c • f) u -
      WithLp.toLp 2 (fun i ↦ w' (i, none) + ∑ j, w' (i, some j) * u j)) =
      c • fun u ↦ f u - WithLp.toLp 2 (fun i ↦ ((A : ℂ) • w') (i, none) +
        ∑ j, ((A : ℂ) • w') (i, some j) * u j) := by
    have hA' : (A : ℂ) ≠ 0 := by exact_mod_cast hA0.ne'
    ext u i
    simp only [c, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, mul_sub, mul_add,
      Finset.mul_sum]
    push_cast
    simp only [← mul_assoc, inv_mul_cancel₀ hA', one_mul]
  have hle : ∀ x : ℝ, 0 ≤ x → A⁻¹ * x ≤ x := fun x hx ↦
    mul_le_of_le_one_left hx (inv_le_one_of_one_le₀ hA)
  rcases hw'z z hz with h | h
  · left
    rw [congrFun hcomp z, Pi.smul_apply, norm_smul, hc] at h
    exact hε.trans (h.trans (hle _ (norm_nonneg _)))
  · right
    intro y
    have h' := h y
    rw [hcomp, wirtingerDeriv_const_smul, LinearIsometryEquiv.map_smulₛₗ, smul_apply, norm_smul,
      RCLike.norm_conj, hc] at h'
    calc ε * ‖y‖ ≤ ε' * ‖y‖ := mul_le_mul_of_nonneg_right hε (norm_nonneg _)
      _ ≤ _ := h'.trans (hle _ (norm_nonneg _))

/-! ### The estimate on `StdSpace ι`

Read through the real isometry `e = complexToRealEuclideanIsometry ι`, the estimate holds for maps
`f : StdSpace ι → ℂ²`, with the flat `∂̄` of the components `f_i` in place of the conjugate
Wirtinger derivative of `f`, and the complex coordinates `(complexToRealEuclidean ι).symm z j`.
The adjoint of `∂f_w(z)` at `y` has the norm of the covector `Σ_i conj (y_i) ∂(f_w)_i(z)`, for the
flat `∂` of the components. Bounding `∂̄f` by those of its two components costs a factor `2`, which
one more power of `log (1 / δ)` absorbs.
-/

variable {ι : Type*} [Fintype ι]
/-- For the isometry `e = complexToRealEuclideanIsometry ι` and a map `g : StdSpace ι → ℂ^κ`
differentiable at `e u`, the adjoint of the Wirtinger derivative of `g ∘ e` at `u`, applied to `y`,
has the norm of the covector `Σ_i conj (y_i) ∂g_i(e u)` on `StdSpace ι`, for the flat `∂` of the
components `g_i`. -/
theorem norm_adjoint_wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply {κ : Type*}
    [Fintype κ] {g : StdSpace ι → EuclideanSpace ℂ κ} {u : EuclideanSpace ℂ ι}
    (hg : DifferentiableAt ℝ g (complexToRealEuclideanIsometry ι u)) (y : EuclideanSpace ℂ κ) :
    ‖adjoint (wirtingerDeriv (g ∘ complexToRealEuclideanIsometry ι) u) y‖ =
      ‖∑ i, starRingEnd ℂ (y i) •
        flatDel (fun x ↦ g x i) (complexToRealEuclideanIsometry ι u)‖ := by
  set e := complexToRealEuclideanIsometry ι
  set T := wirtingerDeriv (g ∘ e) u
  have hd : DifferentiableAt ℝ (g ∘ e) u := hg.comp u e.differentiableAt
  have hT (i : κ) (v : EuclideanSpace ℂ ι) : T v i = flatDel (fun x ↦ g x i) (e u) (e v) := by
    have h1 := congrArg (· v) ((EuclideanSpace.proj (𝕜 := ℂ) i).wirtingerDeriv_comp_left hd)
    have h2 : (fun y ↦ EuclideanSpace.proj (𝕜 := ℂ) i ((g ∘ e) y)) = (fun x ↦ g x i) ∘ e := by
      ext1 y
      rw [PiLp.proj_apply, Function.comp_apply, Function.comp_apply]
    rw [h2, wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply, comp_apply,
      PiLp.proj_apply] at h1
    exact h1.symm
  have hS : ((innerSL ℂ y).comp T).restrictScalars ℝ =
      (∑ i, starRingEnd ℂ (y i) • flatDel (fun x ↦ g x i) (e u)) ∘L
        (e.toContinuousLinearEquiv : EuclideanSpace ℂ ι →L[ℝ] StdSpace ι) := by
    ext1 v
    simp [PiLp.inner_apply, hT, mul_comm]
  rw [← innerSL_apply_norm ℂ, ← innerSL_apply_comp,
    ← ((innerSL ℂ y).comp T).norm_restrictScalars (𝕜' := ℝ), hS]
  exact opNorm_comp_linearIsometryEquiv _ _

/-- For the isometry `e = complexToRealEuclideanIsometry ι` and `f : StdSpace ι → ℂ²` with
`f ∘ e` of class `C²` near `u`, if the flat `∂̄` of each component of `f` and its derivatives in
each direction `b` are bounded at `e u` by `ε` and `ε ‖b‖`, then those of the conjugate Wirtinger
derivative of `f ∘ e` at `u` are bounded by `2 ε` and `2 ε ‖b‖`. -/
private theorem conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_bounds
    {f : StdSpace ι → EuclideanSpace ℂ (Fin 2)} {u : EuclideanSpace ℂ ι}
    {U : Set (EuclideanSpace ℂ ι)} (hU : U ∈ nhds u)
    (hf : ∀ y ∈ U, ContDiffAt ℝ 2 (f ∘ complexToRealEuclideanIsometry ι) y) {ε : ℝ} (hε : 0 ≤ ε)
    (hdbar : ∀ i, ‖flatDbar (fun x ↦ f x i) (complexToRealEuclideanIsometry ι u)‖ ≤ ε ∧
      ∀ b, ‖fderiv ℝ (fun y ↦ flatDbar (fun x ↦ f x i) y b)
        (complexToRealEuclideanIsometry ι u)‖ ≤ ε * ‖b‖) :
    ‖conjWirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) u‖ ≤ 2 * ε ∧
      ∀ b, ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv (f ∘ complexToRealEuclideanIsometry ι) y b) u‖ ≤
        2 * ε * ‖b‖ := by
  set e := complexToRealEuclideanIsometry ι
  set F := f ∘ e
  have hu := hf u (mem_of_mem_nhds hU)
  have hFi (i : Fin 2) : (fun x ↦ F x i) = (fun z ↦ f z i) ∘ e := rfl
  refine ⟨opNorm_le_bound _ (by positivity) fun v ↦ ?_, fun b ↦ ?_⟩
  · calc ‖conjWirtingerDeriv F u v‖ ≤ ∑ i, ‖conjWirtingerDeriv F u v i‖ :=
          PiLp.norm_le_sum_norm _
      _ ≤ ∑ _i : Fin 2, ε * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
          rw [conjWirtingerDeriv_euclidean_apply (hu.differentiableAt two_ne_zero), hFi]
          refine (le_opNorm _ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [norm_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry]
          exact (hdbar i).1
      _ = 2 * ε * ‖v‖ := by simp; ring
  -- Near `u`, the components of `y ↦ ∂̄F(y) b` are `y ↦ ∂̄F_i(y) b`.
  have hG : DifferentiableAt ℝ (fun y ↦ conjWirtingerDeriv F y b) u :=
    (hu.conjWirtingerDeriv_apply (m := 1) (by norm_num) b).differentiableAt one_ne_zero
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  calc ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv F y b) u v‖ ≤
        ∑ i, ‖fderiv ℝ (fun y ↦ conjWirtingerDeriv F y b) u v i‖ :=
        PiLp.norm_le_sum_norm _
    _ ≤ ∑ _i : Fin 2, ε * ‖b‖ * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
        set P := EuclideanSpace.proj (𝕜 := ℂ) (ι := Fin 2) i
        have h1 : HasFDerivAt (fun y ↦ P (conjWirtingerDeriv F y b))
            ((P.restrictScalars ℝ).comp (fderiv ℝ (fun y ↦ conjWirtingerDeriv F y b) u)) u :=
          (P.restrictScalars ℝ).hasFDerivAt.comp u hG.hasFDerivAt
        have h2 : (fun y ↦ conjWirtingerDeriv (fun x ↦ F x i) y b) =ᶠ[nhds u]
            fun y ↦ P (conjWirtingerDeriv F y b) :=
          Filter.eventually_of_mem hU fun y hy ↦ by
            dsimp only [P]
            rw [PiLp.proj_apply,
              conjWirtingerDeriv_euclidean_apply ((hf y hy).differentiableAt two_ne_zero)]
        have hcomp : fderiv ℝ (fun y ↦ conjWirtingerDeriv F y b) u v i =
            fderiv ℝ (fun y ↦ conjWirtingerDeriv (fun x ↦ F x i) y b) u v := by
          rw [h2.fderiv_eq, h1.fderiv, comp_apply, coe_restrictScalars', PiLp.proj_apply]
        rw [hcomp, hFi]
        refine (le_opNorm _ v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        rw [norm_fderiv_conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_apply,
          ← LinearIsometryEquiv.norm_map e b]
        exact (hdbar i).2 (e b)
    _ = 2 * ε * ‖b‖ * ‖v‖ := by simp; ring

/-- **Local quantitative transversality for maps to `ℂ²` on `StdSpace ι`.** For every `A ≥ 1`
there are an exponent `p > 0` and `δ₀ > 0`, depending only on `A` and `n = card ι`, such that the
following holds for `0 < δ < δ₀`, with `ε = δ / (log (1 / δ)) ^ p`. Let `f : StdSpace ι → ℂ²` be
`C²` on the ball of radius `11 / 10`, with `|f| ≤ A` and `‖Df‖ ≤ A` there, and such that each
component `f_i` has `‖∂̄f_i‖ ≤ ε` and `‖D(∂̄f_i(·) b)‖ ≤ ε ‖b‖` for all `b` there, for the flat `∂̄`
`SymplecticGeometry.flatDbar`. Then some `w ∈ ℂ^(2 × (n + 1))`, indexed by `Fin 2 × Option ι`, has
`‖w‖ ≤ δ` and, for `(f_w)_i = f_i - w (i, none) - Σ_j w (i, some j) z_j` with
`z_j = (complexToRealEuclidean ι).symm z j`, at every point `z` of the closed unit ball either
`ε ≤ |f_w z|` or `ε ‖y‖ ≤ ‖Σ_i conj (y_i) ∂(f_w)_i(z)‖` for every `y ∈ ℂ²`, for the flat `∂`
`SymplecticGeometry.flatDel`. -/
theorem exists_norm_le_forall_le_norm_or_le_norm_sum_smul_flatDel_of_flatDbar_le {A : ℝ}
    (hA : 1 ≤ A) :
    ∃ p : ℕ, 0 < p ∧ ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
      ∀ f : StdSpace ι → EuclideanSpace ℂ (Fin 2),
        (∀ z ∈ ball 0 (11 / 10), ContDiffAt ℝ 2 f z) →
        (∀ z ∈ ball 0 (11 / 10), ‖f z‖ ≤ A ∧ ‖fderiv ℝ f z‖ ≤ A) →
        (∀ z ∈ ball 0 (11 / 10), ∀ i,
          ‖flatDbar (fun u ↦ f u i) z‖ ≤ δ / Real.log (1 / δ) ^ p ∧
            ∀ b, ‖fderiv ℝ (fun y ↦ flatDbar (fun u ↦ f u i) y b) z‖ ≤
              δ / Real.log (1 / δ) ^ p * ‖b‖) →
        ∃ w : EuclideanSpace ℂ (Fin 2 × Option ι), ‖w‖ ≤ δ ∧ ∀ z ∈ closedBall 0 1,
          δ / Real.log (1 / δ) ^ p ≤ ‖f z - WithLp.toLp 2 (fun i ↦ w (i, none) +
              ∑ j, w (i, some j) * (complexToRealEuclidean ι).symm z j)‖ ∨
            ∀ y : EuclideanSpace ℂ (Fin 2), δ / Real.log (1 / δ) ^ p * ‖y‖ ≤
              ‖∑ i, starRingEnd ℂ (y i) • flatDel (fun u ↦ f u i - w (i, none) -
                ∑ j, w (i, some j) * (complexToRealEuclidean ι).symm u j) z‖ := by
  obtain ⟨p, -, δ₁, hδ₁, H⟩ :=
    exists_norm_le_forall_le_norm_or_le_norm_adjoint_of_dbar_le_of_one_le (σ := ι) hA
  obtain ⟨δ₀, hδ₀, hsmall⟩ :=
    exists_pos_forall_mul_div_log_pow_le (c := 1) (C := 2) (K := 2) one_pos hδ₁ one_le_two p
  refine ⟨p + 1, Nat.succ_pos _, δ₀, hδ₀, fun δ hδ hδδ₀ f hf hfA hdbar ↦ ?_⟩
  obtain ⟨hδ2, hL, hε⟩ := hsmall δ hδ hδδ₀
  simp only [one_mul] at hε
  set ε := δ / Real.log (1 / δ) ^ (p + 1)
  have hε0 : 0 ≤ ε := div_nonneg hδ.le (pow_nonneg hL.le _)
  set e := complexToRealEuclideanIsometry ι
  set e := complexToRealEuclideanIsometry ι
  have hball {r : ℝ} {u : EuclideanSpace ℂ ι} (hu : u ∈ ball 0 r) : e u ∈ ball 0 r := by
    rwa [mem_ball_zero_iff, LinearIsometryEquiv.norm_map, ← mem_ball_zero_iff]
  have hF {u : EuclideanSpace ℂ ι} (hu : u ∈ ball 0 (11 / 10)) : ContDiffAt ℝ 2 (f ∘ e) u :=
    (hf _ (hball hu)).comp u e.contDiff.contDiffAt
  -- The estimate on `EuclideanSpace ℂ ι` applies to `f ∘ e` with the parameter `δ / 2`.
  obtain ⟨w, hw, hwz⟩ := H (δ / 2) (by positivity) hδ2 (f ∘ e) (fun u hu ↦ hF hu)
    (fun u hu ↦ by
      rw [Function.comp_apply, e.comp_right_fderiv,
        ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
      exact hfA _ (hball hu))
    (fun u hu ↦ by
      obtain ⟨h0, h1⟩ := conjWirtingerDeriv_comp_complexToRealEuclideanIsometry_bounds
        (isOpen_ball.mem_nhds hu) (fun y hy ↦ hF hy) hε0 (hdbar _ (hball hu))
      exact ⟨h0.trans hε, fun b ↦ (h1 b).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg b))⟩)
  refine ⟨w, hw.trans (by linarith), fun z hz ↦ ?_⟩
  set u := e.symm z
  have hu : u ∈ closedBall (0 : EuclideanSpace ℂ ι) 1 := by
    rwa [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, ← mem_closedBall_zero_iff]
  have heu : e u = z := e.apply_symm_apply z
  -- Read through `e`, the perturbed map `f_w ∘ e` is the perturbation of `f ∘ e` by `w`.
  set g : StdSpace ι → EuclideanSpace ℂ (Fin 2) := fun x ↦ f x - WithLp.toLp 2
    (fun i ↦ w (i, none) + ∑ j, w (i, some j) * (complexToRealEuclidean ι).symm x j)
  have hge : (fun x ↦ (f ∘ e) x -
      WithLp.toLp 2 (fun i ↦ w (i, none) + ∑ j, w (i, some j) * x j)) = g ∘ e := by
    ext1 x
    simp [g, e]
  rcases hwz u hu with h | h
  · left
    rw [congrFun hge u, Function.comp_apply, heu] at h
    linarith
  right
  intro y
  have hc (j : ι) :
      DifferentiableAt ℝ (fun x : StdSpace ι ↦ (complexToRealEuclidean ι).symm x j) z :=
    (complexToRealEuclideanCoord ι j).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun x ↦ (complexToRealEuclideanCoord_apply j x).symm)
  have hdg : DifferentiableAt ℝ g z :=
    ((hf z (closedBall_subset_ball (by norm_num) hz)).differentiableAt two_ne_zero).sub
      ((differentiableAt_piLp 2).2 fun i ↦ by
        simpa only [PiLp.toLp_apply] using (differentiableAt_const _).fun_add
          (DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_const _).fun_mul (hc j)))
  have hgi (i : Fin 2) : (fun x ↦ g x i) = fun x ↦ f x i - w (i, none) -
      ∑ j, w (i, some j) * (complexToRealEuclidean ι).symm x j := by
    ext1 x
    simp [g, sub_sub]
  have h' := h y
  rw [hge, norm_adjoint_wirtingerDeriv_comp_complexToRealEuclideanIsometry_apply (heu ▸ hdg),
    heu] at h'
  simp only [hgi] at h'
  calc ε * ‖y‖ ≤ (δ / 2 / Real.log (1 / (δ / 2)) ^ p) * ‖y‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ _ := h'

end SymplecticGeometry

end
