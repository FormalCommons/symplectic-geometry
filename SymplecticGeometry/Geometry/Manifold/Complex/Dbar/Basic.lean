/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Basic
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.DegreeOne
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Atlas
import SymplecticGeometry.Geometry.Manifold.MFDeriv.NormedSpace
import SymplecticGeometry.Geometry.Manifold.Riemannian.Basic
import SymplecticGeometry.Geometry.Manifold.Riemannian.PartialDiffeomorph
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Pullback
import TauCeti.Analysis.Complex.Wirtinger.Forms
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Opens.Basic

/-!
# `∂bar` read in a chart

Let `J` be a smooth almost complex structure on a manifold `M`, and `ψ : M → E'` a partial
diffeomorphism into a complex normed space that is pseudoholomorphic from `J` to multiplication by
`i` at every point of its source (`TauCeti.IsPseudoholomorphicAt`), as the
isothermal charts of `TauCeti.SmoothAlmostComplexStructure.exists_isothermal_partialDiffeomorph`
and the charts of a complex manifold do. This file shows that the operator `∂bar_J` on functions
(`dbarFunction`), evaluated on the preimage under `dψ` of a vector `z : E'`, is the conjugate
Wirtinger derivative of the function read through `ψ⁻¹`, in the direction `z`. It uses Tau Ceti's
`OpenPartialHomeomorph.MDifferentiable.isPseudoholomorphicAt_symm`, by which `ψ⁻¹` is
pseudoholomorphic from `i` to `J`.

The file also records the trivial bound `κ * ‖∂_J f a‖ ≤ ‖∂bar_J f a‖` at a point `a` where
`∂_J f` (`delFunction`) vanishes, for a Riemannian metric on `M` that gives the operator norms.
It reads the rough `1`-form `∂bar_J f` (`dbarRoughForm`, from
`SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.DegreeOne`) in charts below.

On a complex manifold `M`, with its own almost complex structure, it reads a bound on `∂bar f`
by a function in an extended chart of `M`, for the norms of a continuous Riemannian metric.

Last, it reads Tau Ceti's `∂bar` of a smooth `k`-form in an extended chart of a complex manifold:
in coordinates, `∂bar α (v₀, …, v_k)` is `∑ i, (-1)^i ∂̄_{vᵢ} (α(v₀, …, v_k without vᵢ))`, and
on a `1`-form `∂bar α (v, w)` is `∂̄_v (α(w)) - ∂̄_w (α(v))`. These are Tau Ceti's
`TauCeti.SmoothForm.delBar_apply` and `TauCeti.SmoothForm.delBar_apply_pair` on the model space
itself, read in a chart, and the proofs follow theirs.
The inverse chart, restricted to the open chart target, is holomorphic, so Tau Ceti's
`TauCeti.SmoothForm.mpullback_delBar` carries `∂bar` to that open subset of `E`, where
`TauCeti.SmoothForm.delBar_eq_alternatizeUncurryFin_of_opens` computes it.

## Main results

* `TauCeti.SmoothAlmostComplexStructure.dbarFunction_apply_mfderiv_symm_eq_conjWirtingerDeriv`:
  `∂bar_J f (dψ⁻¹ z) = conjWirtingerDeriv (f ∘ ψ.symm) · z`.
* `SmoothAlmostComplexStructure.mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero`:
  if `∂_J f a = 0`, then `κ * ‖∂_J f a‖ ≤ ‖∂bar_J f a‖` for every real `κ`.
* `TauCeti.SmoothAlmostComplexStructure.norm_toWithHermitianGram_dbarRoughForm_sq_le`: if
  `‖df_x v + i df_x (J v)‖ ^ 2 ≤ B ‖v‖ ^ 2` for every `v`, with `0 ≤ B`, then the squared
  Hermitian Gram norm of `∂bar_J f` at `x` is at most `B / 2`. Here `∂bar_J f x` is half of
  `v ↦ df_x v + i df_x (J v)`, and
  `SymplecticGeometry.WithHermitianGram.norm_toWithHermitianGram_ofSubsingleton_sq_le` bounds the
  squared Gram norm of a complex `1`-form by twice its squared operator norm.
* `SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_apply_of_mdifferentiableAt`:
  on a complex manifold, for `h` holomorphic at `x` with values in a complex normed space,
  `∂bar (G ∘ h) x v = conjWirtingerDeriv G (h x) (dh_x v)`; for instance for a holomorphic
  chart. It composes Tau Ceti's `TauCeti.dbarFunction_comp_of_isPseudoholomorphicAt` with
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_self_apply`, and is the
  counterpart of Tau Ceti's `TauCeti.conjWirtingerDeriv_comp_apply_of_mdifferentiableAt`, where
  the holomorphic map goes the other way.
* `SmoothAlmostComplexStructure.mvfderiv_add_I_smul_mvfderiv_ofComplexManifold_eq_zero`: on a
  complex manifold, for `f` holomorphic at `x`, `df_x v + i df_x (J v) = 0`, by Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_eq_zero_iff_isPseudoholomorphicAt`.
* `SmoothAlmostComplexStructure.dbarRoughForm_ofComplexManifold_eq_zero`: on a complex manifold,
  the `1`-form `∂bar f` vanishes at a point where `f` is holomorphic, by Tau Ceti's
  `TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_eq_zero_iff`.
* `SmoothAlmostComplexStructure.mpullback_dbarRoughForm_apply`: on a complex
  manifold, for `g : E' → M` holomorphic at `y` and `u` real differentiable at `g y`, the
  pullback by `g` of `∂bar u`, as a `1`-form, evaluated on `v` is
  `conjWirtingerDeriv (u ∘ g) y v`: Tau Ceti's
  `TauCeti.conjWirtingerDeriv_comp_apply_of_mdifferentiableAt`, read through `TauCeti.mpullback`.
* `dbarFunction_ofComplexManifold_apply_mfderivWithin_extChartAt_symm`, in the same namespace:
  on a complex manifold, for the extended chart `φ` at `p`, `z` in its target and any `u`,
  `∂bar u (φ.symm z) (dφ⁻¹ v) = conjWirtingerDeriv (u ∘ φ.symm) z v`: the first result, for the
  holomorphic chart restricted to its open target (`extChartPartialDiffeomorph`).
* `mpullbackWithin_extChartAt_symm_wedgeWith_dbarRoughForm_apply`, in the same namespace:
  for the extended chart `φ` at `p`, the reading in `φ` of `∂bar u ∧ f`, for a complex `1`-form `f`,
  on `(v, w)` is `∂̄_v (u ∘ φ.symm) f_φ(w) - ∂̄_w (u ∘ φ.symm) f_φ(v)`, by
  `TauCeti.mpullbackWithin_wedgeWith` and `TauCeti.RoughForm.wedgeWith_apply_one_one`.
* `SmoothAlmostComplexStructure.norm_conjWirtingerDeriv_comp_le_of_norm_mfderiv_le`: for `g`
  holomorphic from a complex normed space into a complex manifold `M` with a Riemannian metric,
  with `‖dg z w‖ ≤ b * ‖w‖`, `‖conjWirtingerDeriv (f ∘ g) z‖ ≤ ‖∂bar f (g z)‖ * b`. It is Tau
  Ceti's `TauCeti.conjWirtingerDeriv_comp_apply_of_mdifferentiableAt`, which writes the left
  side through `∂bar f` on the image of `dg z`, read with operator norms.
* `exists_norm_conjWirtingerDeriv_comp_extChartAt_symm_sq_le_of_dbarFunction_le`, in the same
  namespace: on a complex manifold with a continuous Riemannian metric `g`, a bound
  `‖∂bar D (v)‖ ^ 2 ≤ C * ρ₀ ^ k * g(v, v)` near `p`, with `D` differentiable and `ρ₀ ≥ 0`,
  gives `‖∂bar (D ∘ χ.symm)‖ ^ 2 ≤ K * ρ₀ ^ k` near `χ p` in the extended chart `χ` at `p`.
  The inverse chart is holomorphic, so the previous bound applies to it, and its differential
  is bounded for `g` on a compact ball
  (`PartialDiffeomorph.exists_mul_norm_le_norm_mfderiv_symm_le`).
* `exists_eventually_norm_dbarFunction_sq_le`, in the same namespace: on such a manifold, `∂bar u`
  of a map `u` that is `C¹` at `p` satisfies `‖∂bar u (v)‖ ^ 2 ≤ C * g(v, v)` near `p`. In the
  extended chart `χ` at `p`, which is holomorphic, `∂bar u (v)` is the conjugate Wirtinger
  derivative of `u ∘ χ.symm` applied to `dχ v`, and both factors are bounded near `p`.
* `TauCeti.SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply`: on a complex manifold, for
  a smooth `k`-form `α` read in the extended chart `φ` as `α_φ`, the reading of `∂bar α` on
  `v : Fin (k + 1) → E` at `y ∈ φ.target` is
  `∑ i, (-1) ^ i • conjWirtingerDeriv (α_φ · (i.removeNth v)) y (v i)`.
* `TauCeti.SmoothForm.mpullbackWithin_extChartAt_symm_delBar_apply_pair`: on a complex manifold,
  for a smooth `1`-form `α` read in the extended chart `φ` as `α_φ`, the reading of `∂bar α` on
  `v, w` at `y ∈ φ.target` is
  `conjWirtingerDeriv (α_φ · ![w]) y v - conjWirtingerDeriv (α_φ · ![v]) y w`.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix C.1.
-/

public section

open TauCeti Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Let `ψ` be a partial diffeomorphism from `M` to a complex normed space `E'` that is
pseudoholomorphic from `J` to multiplication by `i` at every point of its source. At `w` in its
target, `∂bar_J f` at `ψ.symm w`, evaluated on the preimage `dψ⁻¹ z` of `z : E'`, is the
conjugate Wirtinger derivative of `f ∘ ψ.symm` at `w` in the direction `z`. -/
theorem dbarFunction_apply_mfderiv_symm_eq_conjWirtingerDeriv
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    (J : SmoothAlmostComplexStructure I M) {ψ : PartialDiffeomorph I 𝓘(ℝ, E') M E' ∞}
    (hψ : ∀ y ∈ ψ.source, IsPseudoholomorphicAt J (ofComplexManifold E' E') ψ y)
    {w : E'} (hw : w ∈ ψ.target) (f : M → F) (z : E') :
    J.dbarFunction f (ψ.symm w) (mfderiv 𝓘(ℝ, E') I ψ.symm w z) =
      conjWirtingerDeriv (f ∘ ψ.symm) w z := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set u := mfderiv 𝓘(ℝ, E') I ψ.symm w z
  -- `ψ⁻¹` is pseudoholomorphic from `i` to `J` at `w`.
  have hJ : mfderiv 𝓘(ℝ, E') I ψ.symm w (Complex.I • z) = J (ψ.symm w) u :=
    (ofComplexManifold_apply (E := E') w z).symm ▸
      ((ψ.toOpenPartialHomeomorph_mdifferentiable hn).isPseudoholomorphicAt_symm hw
        (hψ _ (ψ.map_target hw))).mfderiv_apply_commute z
  rw [conjWirtingerDeriv_apply, ψ.fderiv_comp_symm_apply hn f hw,
    ψ.fderiv_comp_symm_apply hn f hw, hJ, dbarFunction_apply, ← Complex.coe_smul]
  norm_num
  rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)] in
/-- At a point `a` where `∂_J f` vanishes, `κ * ‖∂_J f a‖ ≤ ‖∂bar_J f a‖` for every real `κ`:
the left side is `0`. -/
theorem mul_norm_delFunction_le_norm_dbarFunction_of_delFunction_eq_zero
    (J : SmoothAlmostComplexStructure I M) {f : M → F} {a : M} (ha : J.delFunction f a = 0)
    (κ : ℝ) : κ * ‖J.delFunction f a‖ ≤ ‖J.dbarFunction f a‖ := by
  rw [ha, ContinuousLinearMap.opNorm_zero, mul_zero]
  exact ContinuousLinearMap.opNorm_nonneg _

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
open SymplecticGeometry WithHermitianGram in
/-- If `f : M → ℂ` satisfies `‖df_x v + i df_x (J v)‖ ^ 2 ≤ B * ‖v‖ ^ 2` for every tangent vector
`v` at `x`, with `0 ≤ B` and the norm of a Riemannian metric, then the squared Hermitian Gram norm
of the `1`-form `∂bar_J f` at `x` is at most `B / 2`. -/
theorem norm_toWithHermitianGram_dbarRoughForm_sq_le (J : SmoothAlmostComplexStructure I M)
    {f : M → ℂ} {x : M} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : TangentSpace I x,
      ‖mvfderiv I f x v + Complex.I • mvfderiv I f x (J x v)‖ ^ 2 ≤ B * ‖v‖ ^ 2) :
    ‖toWithHermitianGram I M 1 x (J.dbarRoughForm f x)‖ ^ 2 ≤ B / 2 := by
  -- `∂bar_J f x v` is half of `df_x v + i df_x (J v)`.
  have hl := norm_toWithHermitianGram_ofSubsingleton_sq_le_of_norm_apply_sq_le x
    (J.dbarFunction f x) (B := B / 4) (by positivity) fun v ↦ by
      rw [norm_dbarFunction_apply, mul_pow]
      linarith [h v]
  rw [dbarRoughForm_def]
  linarith

section ComplexManifold

open scoped TauCeti.ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {E' F : Type*} [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- On a complex manifold `M`, with its own almost complex structure, let `h : M → E'` be
holomorphic at `x`, with values in a complex normed space, and `G : E' → F` real differentiable
at `h x`. Then `∂bar (G ∘ h)` at `x`, evaluated on `v`, is the conjugate Wirtinger derivative of
`G` at `h x` in the direction `dh_x v`. This applies to a holomorphic chart of `M`. -/
theorem dbarFunction_ofComplexManifold_comp_apply_of_mdifferentiableAt {h : M → E'} {x : M}
    (hh : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E') h x) {G : E' → F}
    (hG : DifferentiableAt ℝ G (h x)) (v : TangentSpace 𝓘(ℝ, E) x) :
    (ofComplexManifold E M).dbarFunction (G ∘ h) x v =
      conjWirtingerDeriv G (h x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') h x v) := by
  rw [dbarFunction_comp_of_isPseudoholomorphicAt
    (isPseudoholomorphicAt_ofComplexManifold_iff.2 hh) hG.mdifferentiableAt,
    ContinuousLinearMap.comp_apply]
  exact dbarFunction_ofComplexManifold_self_apply G (h x) _

/-- On a complex manifold `M`, let `g : E' → M` be holomorphic at `y`, from a complex normed
space, and `u : M → F` real differentiable at `g y`. Then the pullback by `g` of the classical
`∂bar u`, viewed as a `1`-form, evaluated at `y` on `v`, is the conjugate Wirtinger derivative of
`u ∘ g` at `y` in the direction `v`. -/
theorem mpullback_dbarRoughForm_apply {g : E' → M} {y : E'}
    (hg : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E) g y) {u : M → F}
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) u (g y)) (v : E') :
    mpullback 𝓘(ℝ, E') 𝓘(ℝ, E) g ((ofComplexManifold E M).dbarRoughForm u) y ![v] =
      conjWirtingerDeriv (u ∘ g) y v := by
  rw [conjWirtingerDeriv_comp_apply_of_mdifferentiableAt hg hu, mpullback_apply,
    dbarRoughForm_apply]
  simp

/-- **`∂bar` read in an extended chart of a complex manifold.** Let `φ` be the extended chart at
`p` of a complex manifold `M`, `z` a point of its target and `u : M → F` any function. Then
`∂bar u` at `φ.symm z`, evaluated on the image of `v : E` under the differential of `φ.symm` at
`z`, is the conjugate Wirtinger derivative of `u ∘ φ.symm` at `z` in the direction `v`. -/
theorem dbarFunction_ofComplexManifold_apply_mfderivWithin_extChartAt_symm (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (u : M → F) (v : E) :
    (ofComplexManifold E M).dbarFunction u ((extChartAt 𝓘(ℝ, E) p).symm z)
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) z v) =
      conjWirtingerDeriv (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z v := by
  set ψ := extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  have hψs : ⇑ψ.symm = (extChartAt 𝓘(ℝ, E) p).symm :=
    funext (extChartPartialDiffeomorph_symm_apply 𝓘(ℝ, E) ∞ p)
  have hzψ : z ∈ ψ.target := (extChartPartialDiffeomorph_target_of_boundaryless 𝓘(ℝ, E) ∞ p).ge hz
  -- `ψ` is the holomorphic chart at `p`, so it is pseudoholomorphic on its source.
  have hψ (y : M) (hy : y ∈ ψ.source) :
      IsPseudoholomorphicAt (ofComplexManifold E M) (ofComplexManifold E E) ψ y := by
    rw [extChartPartialDiffeomorph_source, extChartAt_source] at hy
    rw [coe_extChartPartialDiffeomorph]
    exact isPseudoholomorphicAt_ofComplexManifold_iff.2
      (mdifferentiableAt_extChartAt (I := 𝓘(ℂ, E)) hy.1)
  have h := (ofComplexManifold E M).dbarFunction_apply_mfderiv_symm_eq_conjWirtingerDeriv hψ hzψ u v
  rw [ModelWithCorners.Boundaryless.range_eq_univ, mfderivWithin_univ]
  rwa [hψs] at h

/-- Let `φ` be the extended chart at `p` of a complex manifold `M` and `z` a point of its target.
If `∂bar u` vanishes at `φ.symm z`, then the conjugate Wirtinger derivative of `u ∘ φ.symm`
vanishes at `z`. -/
theorem conjWirtingerDeriv_comp_extChartAt_symm_eq_zero (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) {u : M → F}
    (hu : (ofComplexManifold E M).dbarFunction u ((extChartAt 𝓘(ℝ, E) p).symm z) = 0) :
    conjWirtingerDeriv (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z = 0 := by
  ext v
  rw [← dbarFunction_ofComplexManifold_apply_mfderivWithin_extChartAt_symm p hz u v, hu,
    zero_apply, zero_apply]

/-- **The `1`-form `∂bar u` read in an extended chart.** Let `φ` be the extended chart at `p` of
a complex manifold `M`, `z` a point of its target and `u : M → F` any function. Then the pullback
by `φ.symm` of `∂bar u`, viewed as a `1`-form, evaluated at `z` on `v`, is the conjugate
Wirtinger derivative of `u ∘ φ.symm` at `z` in the direction `v`. -/
theorem mpullbackWithin_extChartAt_symm_dbarRoughForm_apply (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (u : M → F) (v : E) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E))
        ((ofComplexManifold E M).dbarRoughForm u) z ![v] =
      conjWirtingerDeriv (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z v := by
  rw [mpullbackWithin_apply, dbarRoughForm_apply]
  -- `![v] 0` is `v` by definition; `Matrix.cons_val_zero` does not rewrite it, as the vector is
  -- typed through `TangentSpace`.
  exact dbarFunction_ofComplexManifold_apply_mfderivWithin_extChartAt_symm p hz u v

/-- **The `2`-form `∂bar u ∧ f` read in an extended chart.** Let `φ` be the extended chart at `p`
of a complex manifold `M`, `z` a point of its target, `u : M → ℂ` any function and `f` a complex
`1`-form. Then the pullback by `φ.symm` of `∂bar u ∧ f`, the wedge being
`TauCeti.RoughForm.wedgeWith` for the multiplication of `ℂ`, evaluated at `z` on `(v, w)`, is
`∂̄_v (u ∘ φ.symm) · f_φ(w) - ∂̄_w (u ∘ φ.symm) · f_φ(v)`, where `∂̄_v` is the conjugate
Wirtinger derivative at `z` in the direction `v` and `f_φ` the pullback of `f` by `φ.symm` at
`z`. -/
theorem mpullbackWithin_extChartAt_symm_wedgeWith_dbarRoughForm_apply (p : M) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) (u : M → ℂ)
    (f : RoughForm 𝓘(ℝ, E) M ℂ 1) (v w : E) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E))
        (((ofComplexManifold E M).dbarRoughForm u).wedgeWith (ContinuousLinearMap.mul ℝ ℂ) f) z
          ![v, w] =
      conjWirtingerDeriv (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z v *
          mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) f z
            ![w] -
        conjWirtingerDeriv (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z w *
          mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) f z
            ![v] := by
  rw [← mpullbackWithin_extChartAt_symm_dbarRoughForm_apply p hz u v,
    ← mpullbackWithin_extChartAt_symm_dbarRoughForm_apply p hz u w,
    mpullbackWithin_wedgeWith, RoughForm.wedgeWith_apply_one_one _ _ _ z v w]
  simp only [ContinuousLinearMap.mul_apply']

/-- On a complex manifold `M`, with its own almost complex structure `J`, the differential of a
function `f : M → F` holomorphic at `x` is complex linear: `df_x v + i df_x (J v) = 0` for every
tangent vector `v`. -/
theorem mvfderiv_add_I_smul_mvfderiv_ofComplexManifold_eq_zero {f : M → F} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) f x v +
      Complex.I • mvfderiv 𝓘(ℝ, E) f x (ofComplexManifold E M x v) = 0 := by
  have hJ := isPseudoholomorphicAt_ofComplexManifold_iff.2 hf
  rw [(((ofComplexManifold E M).dbarFunction_eq_zero_iff f x).1
    (((ofComplexManifold E M).dbarFunction_eq_zero_iff_isPseudoholomorphicAt
      hJ.mdifferentiableAt).2 hJ) v), smul_smul, Complex.I_mul_I, neg_one_smul, add_neg_cancel]

/-- On a complex manifold `M`, with its own almost complex structure, the `1`-form `∂bar f` of a
function `f : M → F` vanishes at a point `x` where `f` is holomorphic. -/
theorem dbarRoughForm_ofComplexManifold_eq_zero {f : M → F} {x : M}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, F) f x) :
    (ofComplexManifold E M).dbarRoughForm f x = 0 := by
  have h := (dbarFunction_ofComplexManifold_eq_zero_iff
    (isPseudoholomorphicAt_ofComplexManifold_iff.2 hf).mdifferentiableAt).2 hf
  exact ContinuousAlternatingMap.ext fun v ↦ by simp [h]

end ComplexManifold

section Chart

open Filter Set
open scoped Topology TauCeti.ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {F : Type*}
  [NormedAddCommGroup F] [NormedSpace ℂ F]

variable [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)] in
/-- Let `g` be holomorphic at `z`, from a complex normed space into a complex manifold `M`, and
`f` real differentiable at `g z`. If `‖dg z w‖ ≤ b * ‖w‖` for every `w`, then the conjugate
Wirtinger derivative of `f ∘ g` at `z` is at most `‖∂bar f (g z)‖ * b`, the norms on the tangent
spaces of `M` being those of a Riemannian metric. -/
theorem norm_conjWirtingerDeriv_comp_le_of_norm_mfderiv_le
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E'] {g : E' → M} {z : E'} {f : M → F}
    (hg : MDifferentiableAt 𝓘(ℂ, E') 𝓘(ℂ, E) g z)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f (g z)) {b : ℝ} (hb : 0 ≤ b)
    (hgb : ∀ w : E', ‖mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) g z w‖ ≤ b * ‖w‖) :
    ‖conjWirtingerDeriv (f ∘ g) z‖ ≤ ‖(ofComplexManifold E M).dbarFunction f (g z)‖ * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  rw [conjWirtingerDeriv_comp_apply_of_mdifferentiableAt hg hf, mul_assoc]
  exact ((ofComplexManifold E M).dbarFunction f (g z)).le_opNorm_of_le (hgb w)

variable [FiniteDimensional ℂ E]

/-- **A `∂bar` bound by a function, read in a chart.** Let `M` be a complex manifold modelled on
a finite-dimensional `E`, with a continuous Riemannian metric `g`, and let `χ` be the extended
chart at `p`. If `D` is differentiable and `ρ₀ ≥ 0` near `p`, and
`‖∂bar D (v)‖ ^ 2 ≤ C * ρ₀ x ^ k * g_x(v, v)` for `x` near `p`, `∂bar` being `dbarFunction` for
the almost complex structure of `M`, then there is `K` with
`‖∂bar (D ∘ χ.symm) u‖ ^ 2 ≤ K * ρ₀ (χ.symm u) ^ k` for `u` near `χ p`. -/
theorem exists_norm_conjWirtingerDeriv_comp_extChartAt_symm_sq_le_of_dbarFunction_le
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    {p : M} {D : M → F} {ρ₀ : M → ℝ} {k : ℕ} {C : ℝ}
    (hD : ∀ᶠ x in 𝓝 p, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) D x)
    (hρ0 : ∀ᶠ x in 𝓝 p, 0 ≤ ρ₀ x)
    (hDbar : ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖(ofComplexManifold E M).dbarFunction D x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g.inner x v v) :
    ∃ K, ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℝ, E) p p),
      ‖conjWirtingerDeriv (D ∘ (extChartAt 𝓘(ℝ, E) p).symm) u‖ ^ 2 ≤
        K * ρ₀ ((extChartAt 𝓘(ℝ, E) p).symm u) ^ k := by
  let : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  set χ := extChartAt 𝓘(ℝ, E) p
  set u₀ := χ p
  -- A compact ball around `u₀` in the chart target, over which the hypotheses hold.
  obtain ⟨r, hr, hrB⟩ : ∃ r > 0, Metric.ball u₀ r ⊆ χ.target ∩ χ.symm ⁻¹' {x |
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) D x ∧ 0 ≤ ρ₀ x ∧ ∀ v : TangentSpace 𝓘(ℝ, E) x,
        ‖(ofComplexManifold E M).dbarFunction D x v‖ ^ 2 ≤ C * ρ₀ x ^ k * g.inner x v v} := by
    simpa only [ModelWithCorners.range_eq_univ, Set.inter_univ] using
      TauCeti.exists_ball_inter_range_subset_extChartAt (I := 𝓘(ℝ, E)) (hD.and (hρ0.and hDbar))
  set ψ := extChartPartialDiffeomorph 𝓘(ℝ, E) ∞ p
  have hBψ : Metric.closedBall u₀ (r / 2) ⊆ ψ.target := fun u hu ↦ by
    rw [extChartPartialDiffeomorph_target_of_boundaryless]
    exact (hrB (Metric.closedBall_subset_ball (by linarith) hu)).1
  -- `dχ⁻¹` is bounded by `B₁` on the ball, for the norm of `g`.
  obtain ⟨_, B₁, _, hB₁⟩ := ψ.exists_mul_norm_le_norm_mfderiv_symm_le (by simp)
    (isCompact_closedBall u₀ (r / 2)) hBψ
  have hψs : ⇑ψ.symm = χ.symm := funext (extChartPartialDiffeomorph_symm_apply 𝓘(ℝ, E) ∞ p)
  rw [hψs] at hB₁
  set Cp := max C 0
  set B₁' := max B₁ 0
  -- The norm of `g` on a tangent space is the square root of `g.inner`.
  have hgn : ∀ x : M, ∀ v : TangentSpace 𝓘(ℝ, E) x, g.inner x v v = ‖v‖ ^ 2 :=
    fun _ v ↦ real_inner_self_eq_norm_sq v
  refine ⟨Cp * B₁' ^ 2, ?_⟩
  filter_upwards [Metric.ball_mem_nhds u₀ (half_pos hr)] with u hu
  have hu' := Metric.ball_subset_closedBall hu
  obtain ⟨hut, hDd, hρu, hDu⟩ := hrB (Metric.closedBall_subset_ball (by linarith) hu')
  -- `χ.symm` is holomorphic: `χ` is also the extended chart at `p` of the complex manifold.
  have hχd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) χ.symm u :=
    mdifferentiableAt_extChartAt_symm hut
  have : 0 ≤ ρ₀ (χ.symm u) ^ k := pow_nonneg hρu k
  have hDn : ‖(ofComplexManifold E M).dbarFunction D (χ.symm u)‖ ≤
      Real.sqrt (Cp * ρ₀ (χ.symm u) ^ k) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    rw [← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity)]
    refine Real.le_sqrt_of_sq_le ((hDu v).trans ?_)
    rw [hgn]
    gcongr
    exact le_max_left _ _
  calc _ ≤ (Real.sqrt (Cp * ρ₀ (χ.symm u) ^ k) * B₁') ^ 2 := by
        gcongr
        refine (norm_conjWirtingerDeriv_comp_le_of_norm_mfderiv_le hχd hDd (le_max_right _ _)
          fun w ↦ (hB₁ u hu' w).2.trans (by gcongr; exact le_max_left _ _)).trans ?_
        gcongr
    _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring


omit [FiniteDimensional ℂ E] in
/-- On a complex manifold `M` with a continuous Riemannian metric `g`, the `∂bar` of a map
`u : M → F` that is `C¹` at `p` is bounded by `g` near `p`: there is `C` with
`‖∂bar u (v)‖ ^ 2 ≤ C * g_x(v, v)` for every `x` near `p` and every tangent vector `v` at `x`. -/
theorem exists_eventually_norm_dbarFunction_sq_le
    (g : ContinuousRiemannianMetric E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)) {p : M} {u : M → F}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) 1 u p) :
    ∃ C, ∀ᶠ x in 𝓝 p, ∀ v : TangentSpace 𝓘(ℝ, E) x,
      ‖(ofComplexManifold E M).dbarFunction u x v‖ ^ 2 ≤ C * g.inner x v v := by
  set χ := extChartAt 𝓘(ℝ, E) p
  set h := u ∘ χ.symm
  have hh : ContDiffAt ℝ 1 h (χ p) := hu.contDiffAt_comp_extChartAt_symm
  have hχ : ContinuousAt χ p := continuousAt_extChartAt p
  obtain ⟨B, -, hBp⟩ := g.exists_pos_eventually_norm_mvfderiv_extChartAt_sq_le p
  refine ⟨(‖fderiv ℝ h (χ p)‖ + 1) ^ 2 * B, ?_⟩
  filter_upwards [hBp, (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).eventually_mem
      (mem_extChartAt_source p), hχ.eventually (hh.eventually (by simp)),
    hχ.eventually ((hh.continuousAt_fderiv (by simp)).norm.eventually
      (gt_mem_nhds (lt_add_one _)))] with x hxB hxs hxd hxb v
  -- Near `x`, `u` is `h ∘ χ`, and `χ` is also the holomorphic chart at `p`.
  have heq : u =ᶠ[𝓝 x] h ∘ χ := by
    filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℝ, E)) p).mem_nhds hxs] with y hy
    simp [h, χ.left_inv hy]
  have hχd : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, E) χ x :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℂ, E)) (by simpa using hxs)
  rw [heq.dbarFunction_eq _,
    dbarFunction_ofComplexManifold_comp_apply_of_mdifferentiableAt hχd
      (hxd.differentiableAt (by simp))]
  have hv := hxB v
  rw [mvfderiv_eq_mfderiv_apply] at hv
  -- `w` is `dχ_x v`, seen in `E` rather than in the tangent space at `χ x`.
  set w : E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) χ x v
  calc _ ≤ (‖fderiv ℝ h (χ x)‖ * ‖w‖) ^ 2 := by
        gcongr; exact norm_conjWirtingerDeriv_apply_le h (χ x) w
    _ ≤ ((‖fderiv ℝ h (χ p)‖ + 1) * ‖w‖) ^ 2 := by
        gcongr
    _ ≤ _ := by rw [mul_pow, mul_assoc]; gcongr

end Chart

end TauCeti.SmoothAlmostComplexStructure

namespace TauCeti.SmoothForm

open Set SmoothAlmostComplexStructure
open scoped TauCeti.ComplexManifold

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- On a complex manifold `M` modelled on `E`, with its own almost complex structure, let `α` be
a smooth `k`-form and `φ` the extended chart at `x`, which is holomorphic. At a point `y` of the
chart target, the reading of `∂bar α` in `φ` (its pullback by `φ.symm`) on `v₀, …, v_k` is
`∑ i, (-1)^i ∂̄_{vᵢ} (α_φ(v₀, …, v_k without vᵢ))`, the conjugate Wirtinger derivatives at `y` of
the reading `α_φ` of `α` in `φ`. This is Tau Ceti's `TauCeti.SmoothForm.delBar_apply`, read in a
chart. -/
theorem mpullbackWithin_extChartAt_symm_delBar_apply {k : ℕ} (α : SmoothForm 𝓘(ℝ, E) M F k)
    (x : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) (v : Fin (k + 1) → E) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E))
        ((ofComplexManifold E M).delBar α).val (F := F) (k := k + 1) y v =
      ∑ i : Fin (k + 1), (-1 : ℂ) ^ (i : ℕ) •
        conjWirtingerDeriv (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
          (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) α.val (F := F) (k := k) z
            (i.removeNth v)) y (v i) := by
  set φ := extChartAt 𝓘(ℝ, E) x
  -- `φ.symm`, restricted to the open chart target `T`, is smooth and holomorphic.
  let T := extChartTargetOpens 𝓘(ℝ, E) x
  have hT (z : T) : (z : E) ∈ φ.target := mem_extChartTargetOpens.1 z.property
  let g : T → M := fun z ↦ φ.symm z
  have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g :=
    (contMDiff_subtypeVal.comp (extChartAtDiffeomorph (I := 𝓘(ℝ, E)) ∞ x).symm.contMDiff).congr
      fun z ↦ (coe_extChartAtDiffeomorph_symm_apply x z).symm
  have hJ : IsPseudoholomorphic (ofComplexManifold E T) (ofComplexManifold E M) g :=
    isPseudoholomorphic_ofComplexManifold_iff.2 fun z ↦
      (mdifferentiableAt_extChartAt_symm (I := 𝓘(ℂ, E)) (hT z)).comp z
        ((contMDiff_subtypeVal (I := 𝓘(ℂ, E)) (n := 1)).mdifferentiable one_ne_zero z)
  -- The pullback by `g` of a form is its reading in `φ`, on `T`.
  have key {k : ℕ} (β : SmoothForm 𝓘(ℝ, E) M F k) (z : T) :
      (mpullback g hg β).val z =
        mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) β.val z := by
    rw [coe_mpullback, mpullback_comp_subtype_val_apply (f := φ.symm), modelWithCornersSelf_coe,
      range_id, mpullbackWithin_univ]
  have hd : DifferentiableAt ℝ (E := E) (F := E [⋀^Fin k]→L[ℝ] F)
      (mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) α.val) y :=
    ((contDiffOn_mpullbackWithin_extChartAt_symm α x).contDiffAt
      ((isOpen_extChartAt_target x).mem_nhds hy)).differentiableAt (by simp)
  rw [← key _ ⟨y, mem_extChartTargetOpens.2 hy⟩, mpullback_delBar _ hg hJ,
    delBar_eq_alternatizeUncurryFin_of_opens _
      (η₀ := mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) φ.symm (range 𝓘(ℝ, E)) α.val) (key α)]
  exact alternatizeUncurryFin_complexAntilinearPartL_fderiv_apply hd v

/-- On a complex manifold `M` modelled on `E`, with its own almost complex structure, let `α` be
a smooth `1`-form and `φ` the extended chart at `x`, which is holomorphic. At a point `y` of the
chart target, the reading of `∂bar α` in `φ` (its pullback by `φ.symm`) on `v, w` is
`∂̄_v (α_φ(w)) - ∂̄_w (α_φ(v))`, the conjugate Wirtinger derivatives at `y` of the reading `α_φ`
of `α` in `φ`. This is Tau Ceti's `TauCeti.SmoothForm.delBar_apply_pair`, read in a chart. -/
theorem mpullbackWithin_extChartAt_symm_delBar_apply_pair (α : SmoothForm 𝓘(ℝ, E) M F 1)
    (x : M) {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).target) (v w : E) :
    mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E))
        ((ofComplexManifold E M).delBar α).val (F := F) (k := 2) y ![v, w] =
      conjWirtingerDeriv (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm
          (range 𝓘(ℝ, E)) α.val (F := F) (k := 1) z ![w]) y v -
        conjWirtingerDeriv (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
          (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) α.val (F := F) (k := 1) z
            ![v]) y w := by
  have h0 : Fin.removeNth 0 ![v, w] = ![w] := by ext i; fin_cases i; rfl
  have h1 : Fin.removeNth 1 ![v, w] = ![v] := by ext i; fin_cases i; rfl
  -- Read the evaluated vectors in `E` rather than in its tangent-space synonym.
  change mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E))
        ((ofComplexManifold E M).delBar α).val (F := F) (k := 2) y (![v, w] : Fin 2 → E) =
      conjWirtingerDeriv (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x).symm
          (range 𝓘(ℝ, E)) α.val (F := F) (k := 1) z (![w] : Fin 1 → E)) y v -
        conjWirtingerDeriv (fun z ↦ mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
          (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) α.val (F := F) (k := 1) z
            (![v] : Fin 1 → E)) y w
  rw [mpullbackWithin_extChartAt_symm_delBar_apply α x hy, Fin.sum_univ_two, h0, h1]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_smul, neg_one_smul,
    Matrix.cons_val_zero, Matrix.cons_val_one, sub_eq_add_neg]

end TauCeti.SmoothForm

end
