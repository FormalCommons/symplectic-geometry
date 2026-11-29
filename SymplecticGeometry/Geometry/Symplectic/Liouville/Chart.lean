/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.GradientLike
public import SymplecticGeometry.Geometry.Symplectic.Hamiltonian.Chart
public import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import SymplecticGeometry.Analysis.Normed.Operator.Functional
import SymplecticGeometry.Geometry.Manifold.Morse.LocalCoordinates
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.LocalDiffeomorph
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Opens
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.VectorField.Chart.Linearization

/-!
# Liouville fields read in a chart of the maximal atlas

## Two Liouville fields

Let `σ` be a closed nondegenerate two-form on a manifold `M` modelled on a finite-dimensional
space `E`, let `X` be a smooth Liouville field of `σ` on `M`, and let `X'` be a smooth Liouville
field, on an open set `U ∋ p`, of the restriction of `σ` to `U`. Suppose that `X` and `X'` are
both gradient-like for a function `f` near `p`; for `X'` this is said of a field `Y` on `M` that
agrees with `X'` on `U`, such as its extension by zero. Read everything in a chart `e` of the
maximal atlas whose source contains `p`: `f̃ = f ∘ e.symm`, and `X̃`, `Ỹ` the fields pushed
forward by `de`.

Near `p`, `X' - X` is the Hamiltonian field of a function `H` with `H p = 0`
(`TauCeti.IsLiouvilleVectorField.exists_eval₂_sub_eq_mvfderiv_opens`). Read in the chart, this
says `Ỹ z - X̃ z = J z (D(H ∘ e.symm)_z)`, with `J = TauCeti.SmoothTwoForm.inverseFlatInChart σ e`
(`TauCeti.SmoothTwoForm.IsNondegenerate.mvfderiv_eq_inverseFlatInChart_fderiv`). On a small ball
around `e p`, `J` is bounded, and so is its inverse
(`TauCeti.SmoothTwoForm.IsNondegenerate.exists_ball_norm_inverseFlatInChart_le`), and both fields
satisfy the gradient-like inequality of the model space
(`SymplecticGeometry.IsGradientLikeAt.exists_mul_le_fderiv_comp_symm₂`). The two inequalities give
`‖Ỹ z - X̃ z‖ ≤ 2 / c * ‖Df̃_z‖`
(`ContinuousLinearMap.norm_sub_le_div_mul_opNorm_of_mul_le_apply`), and the bound on the inverse
of `J` turns this into `‖D(H ∘ e.symm)_z‖ ≤ K ‖Df̃_z‖`.

These are the estimates that the cut-off step in the proof of Lemma 12.9 of
[CieliebakEliashberg2012] needs, in any chart; in a Morse or birth–death chart the radial
control of the normal form turns the last one into a bound on `H ∘ e.symm` itself.

## Charts in which the form is constant

Let `e` be a chart of the maximal atlas in which a smooth two-form `σ` reads, near `e p`, as
the constant form `ω₀` of a linear symplectic form, as in a Darboux chart. If `X` is a Liouville
field of `σ` that is `C¹` at a zero `p`, its derivative `A` at `e p`, read in `e`, satisfies
`ω₀ (A u) v + ω₀ u (A v) = ω₀ u v`
(`TauCeti.IsLiouvilleVectorField.apply_fderiv_mpullback_symm_add`). The form reads as `ω₀`, which
is closed, so `σ` is closed at `p`, and the pointwise transfer of `L_X σ = σ` along a local
diffeomorphism (`IsLocalDiffeomorphAt.mlieDerivForm_apply_eq_iff`) gives `L_Y ω₀ = ω₀` at `e p`
for the field `Y` read in the chart; at a zero, this identity is read off `A`
(`TauCeti.apply_sectionLinearization_add_of_mlieDerivForm_eq`). No closedness of `σ` is assumed.

Only `L_X σ = σ` at `p` is used
(`TauCeti.apply_fderiv_mpullback_symm_add_of_mlieDerivForm_apply_eq`). This also holds for a field
`Y` on `M` that agrees, on an open `U ∋ p`, with a `C¹` Liouville field of the restriction of
`σ` to `U`, when `σ` is closed at `p`: the inclusion of `U` is a local diffeomorphism that
relates the two fields (`TauCeti.IsLiouvilleVectorField.mlieDerivForm_apply_eq_of_forall_eq`).

Conversely, a `C¹` Liouville field of a form `η` on the model space, pulled back along `e` to an
open subset `U` of its source on which `σ` reads as `η`, is a Liouville field of the restriction
of `σ` to `U` (`TauCeti.IsLiouvilleVectorField.mpullback_of_mem_maximalAtlas`, by
`TauCeti.IsLiouvilleVectorField.mpullback` along the restriction of `e` to `U`, which pulls `η`
back to that restriction). For `η = ω₀` and the linear field `z ↦ A (z - c)` with `A` as above,
the field on `U` is smooth and is a Liouville field there
(`TauCeti.SymplecticForm.contMDiff_and_isLiouvilleVectorField_mpullback_apply_sub`, with
`TauCeti.SymplecticForm.isLiouvilleVectorField_constSmooth_of_fderiv`). These are the two ends of
the replacement of a Liouville field near a zero by its linearization, in the proof of
Proposition 12.12 of [CieliebakEliashberg2012].

## Main results

* `TauCeti.IsLiouvilleVectorField.exists_ball_mvfderiv_sub_eq_inverseFlatInChart`: the
  gradient-like inequalities, the Hamiltonian reading of `Ỹ - X̃`, the bound on `J`, and the
  bound on the derivative of the Hamiltonian, on a ball around `e p`.
* `TauCeti.IsLiouvilleVectorField.apply_fderiv_mpullback_symm_add`: the linearization at a zero,
  read in a chart where the form is constant, is a linear Liouville field of that form.
* `TauCeti.apply_fderiv_mpullback_symm_add_of_mlieDerivForm_apply_eq`: the same, for a field with
  `L_X σ = σ` at the zero only.
* `TauCeti.IsLiouvilleVectorField.mlieDerivForm_apply_eq_of_forall_eq`: a Liouville field on an
  open set, read on the manifold, satisfies `L_Y σ = σ` where `σ` is closed.
* `TauCeti.IsLiouvilleVectorField.mpullback_of_mem_maximalAtlas`: a Liouville field of the form
  read in a chart, pulled back along the chart, is a Liouville field of the form.
* `TauCeti.SymplecticForm.contMDiff_and_isLiouvilleVectorField_mpullback_apply_sub`: a linear
  Liouville field of the constant form, read in such a chart, is a smooth Liouville field.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 12.9 and the proof of Proposition 12.12
-/

public section

open Set Metric TopologicalSpace SymplecticGeometry
open scoped Manifold Topology ContDiff

namespace TauCeti.IsLiouvilleVectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **Two Liouville fields read in a chart.** Let `σ` be a closed nondegenerate two-form on `M`,
`X` a smooth Liouville field of `σ`, gradient-like for `f` near `p`, and `X'` a smooth Liouville
field, on an open `U ∋ p`, of the restriction of `σ` to `U`. Let `Y` be a field on `M` equal to
`X'` on `U` and gradient-like for `f` near `p`, and let `e` be a chart of the maximal atlas whose
source contains `p`. Write `f̃ = f ∘ e.symm`, `X̃ z = de (X (e.symm z))`,
`Ỹ z = de (Y (e.symm z))` and `J = SmoothTwoForm.inverseFlatInChart σ e`.

Then there are `r₀ > 0`, `c > 0`, `B`, `K` and `H : M → ℝ`, smooth on `U`, with `H p = 0`, such
that the ball of radius `r₀` around `e p` lies in the chart target, `e.symm` maps it into `U`,
and at each of its points `z`, with `H̃ = H ∘ e.symm`:
* `c (‖X̃ z‖² + ‖Df̃_z‖²) ≤ Df̃_z (X̃ z)` and `c (‖Ỹ z‖² + ‖Df̃_z‖²) ≤ Df̃_z (Ỹ z)`;
* `Ỹ z - X̃ z = J z (DH̃_z)`;
* `‖J z‖ ≤ B`;
* `H̃` is differentiable at `z`, and `‖DH̃_z‖ ≤ K ‖Df̃_z‖`. -/
theorem exists_ball_mvfderiv_sub_eq_inverseFlatInChart {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsClosed) (hσn : σ.IsNondegenerate) {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X))
    (hXσ : IsLiouvilleVectorField σ.val X) {p : M} (hXf : IsGradientLikeAt f X p) {U : Opens M}
    (hp : p ∈ U) {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% X'))
    (hX'σ : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).val X')
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hYX' : ∀ x (hx : x ∈ U), Y x = X' ⟨x, hx⟩)
    (hYf : IsGradientLikeAt f Y p) {e : OpenPartialHomeomorph M E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hpe : p ∈ e.source) :
    ∃ r₀ > 0, ∃ c > 0, ∃ B K : ℝ, ∃ H : M → ℝ, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ H U ∧ H p = 0 ∧
      ball (e p) r₀ ⊆ e.target ∧ e.symm '' ball (e p) r₀ ⊆ U ∧ ∀ z ∈ ball (e p) r₀,
        c * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))‖ ^ 2 +
            ‖fderiv ℝ (f ∘ e.symm) z‖ ^ 2) ≤
          fderiv ℝ (f ∘ e.symm) z (mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z))) ∧
        c * (‖mvfderiv 𝓘(ℝ, E) e (e.symm z) (Y (e.symm z))‖ ^ 2 +
            ‖fderiv ℝ (f ∘ e.symm) z‖ ^ 2) ≤
          fderiv ℝ (f ∘ e.symm) z (mvfderiv 𝓘(ℝ, E) e (e.symm z) (Y (e.symm z))) ∧
        mvfderiv 𝓘(ℝ, E) e (e.symm z) (Y (e.symm z)) -
            mvfderiv 𝓘(ℝ, E) e (e.symm z) (X (e.symm z)) =
          σ.inverseFlatInChart e z (fderiv ℝ (H ∘ e.symm) z) ∧
        ‖σ.inverseFlatInChart e z‖ ≤ B ∧
        DifferentiableAt ℝ (H ∘ e.symm) z ∧
        ‖fderiv ℝ (H ∘ e.symm) z‖ ≤ K * ‖fderiv ℝ (f ∘ e.symm) z‖ := by
  obtain ⟨V, hVU, hpV, H, hH, hHp, hdH⟩ := hXσ.exists_eval₂_sub_eq_mvfderiv_opens hσ hX hX' hX'σ hp
  obtain ⟨r₁, hr₁, c, hc, -, h₁₂⟩ := hXf.exists_mul_le_fderiv_comp_symm₂ hYf he hpe
  have he₁ : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) he
  obtain ⟨r₃, hr₃, B, B', hr₃t, hB⟩ := hσn.exists_ball_norm_inverseFlatInChart_le he₁ hpe
  -- The points of the chart that `e.symm` maps into `V`, where `H` is the Hamiltonian.
  have hV : e.symm ⁻¹' V ∈ 𝓝 (e p) :=
    (e.continuousAt_symm (e.map_source hpe)).preimage_mem_nhds
      (by rw [e.left_inv hpe]; exact V.isOpen.mem_nhds hpV)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (Filter.inter_mem (ball_mem_nhds _ hr₁) (ball_mem_nhds _ hr₃)) hV)
  refine ⟨r₀, hr₀, c, hc, B, 2 * max B' 0 / c, H, hH, hHp, fun z hz ↦ hr₃t (hball hz).1.2,
    ?_, fun z hz ↦ ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact hVU (hball hz).2
  obtain ⟨⟨hz₁, hz₃⟩, hzV⟩ := hball hz
  have hzt := hr₃t hz₃
  set x := e.symm z
  have hxU : x ∈ U := hVU hzV
  obtain ⟨i₁, i₂⟩ := h₁₂ z hz₁
  -- The difference of the two fields, read in the chart, is the Hamiltonian field of `H`.
  have h₃ : mvfderiv 𝓘(ℝ, E) e x (Y x) - mvfderiv 𝓘(ℝ, E) e x (X x) =
      σ.inverseFlatInChart e z (fderiv ℝ (H ∘ e.symm) z) := by
    rw [← map_sub]
    refine hσn.mvfderiv_eq_inverseFlatInChart_fderiv he₁ hzt fun w ↦ ?_
    rw [SmoothBundleForm.eval₂_sub_left, hYX' x hxU]
    exact hdH x hzV w
  have hHd : DifferentiableAt ℝ (H ∘ e.symm) z :=
    (((hH.contMDiffAt (U.isOpen.mem_nhds hxU)).mdifferentiableAt (by simp)).comp z
      (mdifferentiableAt_symm_of_mem_maximalAtlas he₁ hzt)).differentiableAt
  refine ⟨i₁, i₂, h₃, (hB z hz₃).1, hHd, ?_⟩
  -- `‖Ỹ - X̃‖ ≤ 2 / c * ‖Df̃‖`, and `J` is bounded below.
  set ℓ := fderiv ℝ (H ∘ e.symm) z
  calc ‖ℓ‖ ≤ max B' 0 * ‖σ.inverseFlatInChart e z ℓ‖ :=
        ((hB z hz₃).2 ℓ).trans (by gcongr; exact le_max_left _ _)
    _ ≤ max B' 0 * (2 / c * ‖fderiv ℝ (f ∘ e.symm) z‖) := by
        rw [← h₃]
        gcongr
        exact ContinuousLinearMap.norm_sub_le_div_mul_opNorm_of_mul_le_apply hc i₁ i₂
    _ = 2 * max B' 0 / c * ‖fderiv ℝ (f ∘ e.symm) z‖ := by ring

end TauCeti.IsLiouvilleVectorField

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M} {e : OpenPartialHomeomorph M E} {ω₀ : SymplecticForm E}

/-- **The linearization of a field in a chart where the form is constant.** Let `X` be a
vector field, `C¹` at a zero `p`, with `L_X σ = σ` at `p` for a smooth two-form `σ`, and `e` a
chart of the maximal atlas at `p` in which `σ` reads, near `e p`, as the constant form `ω₀`. Then
the derivative `A` at `e p` of `X` read in `e` satisfies `ω₀ (A u) v + ω₀ u (A v) = ω₀ u v`. -/
theorem apply_fderiv_mpullback_symm_add_of_mlieDerivForm_apply_eq
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p : M}
    (hX : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X) p)
    (hXσ : mlieDerivForm X σ.val p = σ.val p) (hXp : X p = 0)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hpe : p ∈ e.source)
    (hσω₀ : ∀ᶠ z in 𝓝 (e p),
      TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm σ.val z = ω₀.constSmooth.val z)
    (u v : E) :
    ω₀ (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) (e p) u) v +
        ω₀ u (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) (e p) v) = ω₀ u v := by
  set Y := VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X
  have hep : e p ∈ e.target := e.map_source hpe
  have hp : e.symm (e p) = p := e.left_inv hpe
  have hf := e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he hep
  have hX' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X) (e.symm (e p)) := by
    rw [hp]; exact hX
  have hY : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% Y) (e p) :=
    hX'.mpullback_vectorField_preimage hf.contMDiffAt (hf.isInvertible_mfderiv (by simp))
      (by simp)
  have hYX : ∀ᶠ z in 𝓝 (e p), mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm z (Y z) = X (e.symm z) := by
    filter_upwards [e.open_target.mem_nhds hep] with z hz
    exact (e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he hz).mfderiv_apply_mpullback
      (by simp) X
  -- The form `σ` is closed at `p`, since it reads as a constant form near `e p`.
  have hdσ : mextDeriv σ.val (e.symm (e p)) = 0 := by
    refine (hf.mextDeriv_apply_eq_iff (by simp) ((σ.contMDiff _).of_le (by simp)) (ψ := 0)).2 ?_
    rw [mpullback_zero, mextDeriv_congr_of_eventuallyEq hσω₀]
    exact (SmoothForm.isClosed_iff_forall_mextDeriv_apply_eq_zero _).1 ω₀.isClosed_constSmooth _
  -- Read in the chart, `Y` is a Liouville field of the constant form at `e p`.
  have hL := (hf.mlieDerivForm_apply_eq_iff (σ := σ) (η := ω₀.constSmooth) hσω₀ hY hX' hYX hdσ
    (ψ := σ.val)).1 (by rw [hp]; exact hXσ)
  rw [hσω₀.self_of_nhds] at hL
  have hY0 : Y (e p) = 0 :=
    (VectorField.mpullback_apply_eq_zero_iff (hf.isInvertible_mfderiv (by simp)) X).2
      (by rw [hp]; exact hXp)
  have h := apply_sectionLinearization_add_of_mlieDerivForm_eq hL hY0 u v
  rw [sectionLinearization_apply_eq_vectorFieldChartDerivative Y (e p) u,
    sectionLinearization_apply_eq_vectorFieldChartDerivative Y (e p) v,
    vectorFieldChartDerivative_modelSpace, ContinuousLinearMap.coe_coe] at h
  -- On pairs of vectors the constant form is `ω₀`.
  have hc (a b : E) : ω₀.constSmooth.val (e p) ![a, b] = ω₀ a b :=
    (SmoothBundleForm.eval₂_apply _ _ _ _).symm.trans (ω₀.constSmooth_apply _ a b)
  rwa [hc, hc, hc] at h

/-- **The linearization of a Liouville field in a chart where the form is constant.** Let `X` be
a Liouville field of a smooth two-form `σ`, `C¹` at a zero `p`, and `e` a chart of the maximal
atlas at `p` in which `σ` reads, near `e p`, as the constant form `ω₀`. Then the derivative `A`
at `e p` of `X` read in `e` satisfies `ω₀ (A u) v + ω₀ u (A v) = ω₀ u v`. -/
theorem IsLiouvilleVectorField.apply_fderiv_mpullback_symm_add
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {p : M}
    (hX : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X) p)
    (hXσ : IsLiouvilleVectorField σ.val X) (hXp : X p = 0)
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) (hpe : p ∈ e.source)
    (hσω₀ : ∀ᶠ z in 𝓝 (e p),
      TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm σ.val z = ω₀.constSmooth.val z)
    (u v : E) :
    ω₀ (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) (e p) u) v +
        ω₀ u (fderiv ℝ (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) (e p) v) = ω₀ u v :=
  apply_fderiv_mpullback_symm_add_of_mlieDerivForm_apply_eq hX
    (by rw [isLiouvilleVectorField_iff.1 hXσ]) hXp he hpe hσω₀ u v

omit [FiniteDimensional ℝ E] in
/-- **A Liouville field on an open set, read on the manifold.** Let `X'` be a Liouville field, on
an open set `U`, of the restriction of a smooth two-form `σ` to `U`, and `Y` a vector field on
`M` equal to `X'` on `U`. At a point `x ∈ U` where `X'` is `C¹` and `σ` is closed,
`L_Y σ = σ`. -/
theorem IsLiouvilleVectorField.mlieDerivForm_apply_eq_of_forall_eq {U : Opens M}
    {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX'σ : IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).val X')
    {Y : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hYX' : ∀ x (hx : x ∈ U), Y x = X' ⟨x, hx⟩)
    {x : M} (hx : x ∈ U) (hX' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X') ⟨x, hx⟩)
    (hdσ : mextDeriv σ.val x = 0) :
    mlieDerivForm Y σ.val x = σ.val x := by
  have hval : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Subtype.val : U → M) ⟨x, hx⟩ :=
    isLocalDiffeomorph_subtype_val _
  have hY := Manifold.contMDiffAt_tangentBundle_of_forall_eq hYX' hx hX'
  have hXY : ∀ᶠ y in 𝓝 (⟨x, hx⟩ : U),
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : U → M) y (X' y) = Y y :=
    Filter.Eventually.of_forall fun y ↦ by
      rw [Manifold.mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
        Manifold.tangentSpaceOpenEquiv_apply, hYX' y y.property]
  refine (hval.mlieDerivForm_apply_eq_iff (σ := σ)
    (η := SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ)
    (Filter.Eventually.of_forall fun y ↦ by rw [SmoothForm.coe_mpullback]) hX' hY hXY hdσ
    (ψ := σ.val)).2 ?_
  rw [isLiouvilleVectorField_iff.1 hX'σ, SmoothForm.coe_mpullback]

/-- **Liouville fields of a form read in a chart.** Let `e` be a chart of the maximal atlas, `U`
an open subset of its source, and `η` a two-form on the model space that is, at the points of
`e '' U`, the form `σ` read in `e`. A `C¹` Liouville field `Z` of `η`, pulled back along `e` to
`U`, is a Liouville field of the restriction of `σ` to `U`. -/
theorem IsLiouvilleVectorField.mpullback_of_mem_maximalAtlas
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {U : Opens M} (hU : (U : Set M) ⊆ e.source)
    {η : SmoothTwoForm 𝓘(ℝ, E) E}
    (hση : ∀ x ∈ U, TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm σ.val (e x) = η.val (e x))
    {Z : (z : E) → TangentSpace 𝓘(ℝ, E) z} (hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% Z))
    (hZη : IsLiouvilleVectorField η.val Z) :
    IsLiouvilleVectorField
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).val
      (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : U ↦ e x) Z) := by
  have hΦ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : U ↦ e x) :=
    e.isLocalDiffeomorph_restrict_of_mem_maximalAtlas he hU
  have hY := hZ.mpullback_vectorField hΦ.contMDiff
    (fun x ↦ (hΦ x).isInvertible_mfderiv (by simp)) (by simp)
  have h := hZη.mpullback hΦ.contMDiff hZ (hY.mdifferentiable one_ne_zero)
    fun x ↦ (hΦ x).mfderiv_apply_mpullback (by simp) Z
  convert h using 1
  funext x
  have hx := hU x.property
  have hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e x :=
    (e.isLocalDiffeomorphAt_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp)
  have hds : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm (e x) :=
    (e.isLocalDiffeomorphAt_symm_of_mem_maximalAtlas he (e.map_source hx)).mdifferentiableAt
      (by simp)
  -- At `x`, the form `η` pulls back along `e` to `σ`.
  have hσ : TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e η.val x = σ.val x := by
    rw [← e.mpullback_mpullback_symm_apply σ.val hx hd hds]
    exact mpullback_apply_congr (hση x x.property).symm
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]
  -- `mpullback_comp_at` is stated for a composite `g ∘ f`, which the restriction of `e` to `U`
  -- is only after unfolding `Function.comp`.
  change _ = TauCeti.mpullback _ _ (e ∘ Subtype.val) _ x
  rw [mpullback_comp_at ((contMDiff_subtypeVal (n := 1)).mdifferentiableAt one_ne_zero) hd]
  exact (mpullback_apply_congr hσ).symm

/-- **Linear Liouville fields read in a chart where the form is constant.** Let `e` be a chart of
the maximal atlas, `U` an open subset of its source on which `σ` reads in `e` as the constant form
`ω₀`, and `A` an operator with `ω₀ (A u) v + ω₀ u (A v) = ω₀ u v` for all `u`, `v`. Then for every
`c`, the field on `U` that reads in `e` as `z ↦ A (z - c)` is smooth, and is a Liouville field of
the restriction of `σ` to `U`. -/
theorem SymplecticForm.contMDiff_and_isLiouvilleVectorField_mpullback_apply_sub
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M) {U : Opens M} (hU : (U : Set M) ⊆ e.source)
    (hσω₀ : ∀ x ∈ U,
      TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm σ.val (e x) = ω₀.constSmooth.val (e x))
    {A : E →L[ℝ] E} (hA : ∀ u v, ω₀ (A u) v + ω₀ u (A v) = ω₀ u v) (c : E) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
        (T% (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : U ↦ e x) fun z ↦ A (z - c))) ∧
      IsLiouvilleVectorField
        (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtypeVal σ).val
        (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) (fun x : U ↦ e x) fun z ↦ A (z - c)) := by
  have hΦ : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : U ↦ e x) :=
    e.isLocalDiffeomorph_restrict_of_mem_maximalAtlas he hU
  set Z : (z : E) → TangentSpace 𝓘(ℝ, E) z := fun z ↦ A (z - c)
  have hZ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (T% Z) :=
    contMDiff_vectorSpace_iff_contDiff.2 (A.contDiff.comp (contDiff_id.sub contDiff_const))
  refine ⟨hZ.mpullback_vectorField hΦ.contMDiff
    (fun x ↦ (hΦ x).isInvertible_mfderiv (by simp)) (by simp),
    IsLiouvilleVectorField.mpullback_of_mem_maximalAtlas he hU hσω₀ (hZ.of_le (by simp)) ?_⟩
  exact ω₀.isLiouvilleVectorField_constSmooth_of_fderiv fun x u v ↦ by
    rw [fderiv_comp_sub, A.fderiv]
    exact hA u v

end TauCeti

end
