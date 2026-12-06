/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Geometry.Manifold.Flow.Complete
public import SymplecticGeometry.Geometry.Symplectic.Liouville.OfPrimitive
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Leibniz
import SymplecticGeometry.Geometry.Manifold.Flow.TimeChange
import SymplecticGeometry.Geometry.Symplectic.Liouville.VectorField
import SymplecticGeometry.LinearAlgebra.BilinearForm.Nondegenerate
import SymplecticGeometry.Topology.Algebra.Module.Alternating.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Exp
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Rescaling the primitive of a Liouville field

Let `X` be a Liouville vector field of a closed two-form `σ`, so that `λ = ι_X σ` is a primitive
of `σ`, and let `h` be a smooth function. This file studies the two-form `d(h λ)`
(`SymplecticGeometry.rescaledForm σ X h`) and the vector field
`(h / (h + dh(X))) X` (`SymplecticGeometry.rescaledField X h`). By the Leibniz rule,
`d(h λ) = dh ∧ λ + h σ`, and since `λ(X) = σ(X, X) = 0`, contracting with `X` gives
`ι_X d(h λ) = (h + dh(X)) λ`. So where `h + dh(X)` does not vanish, the rescaled field is the
field dual to the primitive `h λ` of the rescaled form, and it is a Liouville field of that form.

The nondegeneracy of `d(h α)` is first proved at a single point, for any smooth one-form `α`:
it needs `dα` to be nondegenerate only at that point, with `ι_X dα = α` there.

## Main declarations

* `TauCeti.SmoothForm.nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_of_bilinFormAt_eq`: if `dα`
  is nondegenerate at `x`, `ι_X dα = α` at `x`, and neither `h x` nor `h x + dh_x(X)` is zero,
  then `d(h α)` is nondegenerate at `x`.
* `TauCeti.SmoothForm.nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ`: the same in finite
  dimension, with `X` the Liouville field `TauCeti.SmoothForm.liouvilleField` of `α`.
* `TauCeti.SmoothForm.liouvilleField_funSMulₗ`: under the same hypotheses, the Liouville field of
  `h α` at `x` is `(h x / (h x + dh_x(X_x))) • X_x`.
* `SymplecticGeometry.rescaledForm`: the two-form `d(h ι_X σ)`, with `rescaledForm_def` and the
  pointwise formula `rescaledForm_apply`.
* `SymplecticGeometry.rescaledField`: the field `x ↦ (h x / (h x + dh_x (X x))) • X x`, with
  `rescaledField_def` and `rescaledField_apply`, the smoothness of its factor
  `contMDiff_div_self_add_mvfderiv`, and its smoothness `contMDiff_rescaledField`.
* `SymplecticGeometry.interior_rescaledField_rescaledForm`: `ι_Y d(h λ) = h λ` for the rescaled
  field `Y`, when `h + dh(X)` vanishes nowhere.
* `SymplecticGeometry.isLiouvilleVectorField_rescaledField`: the rescaled field is a Liouville
  field of the rescaled form.
* `SymplecticGeometry.isNondegenerate_rescaledForm` and `isSymplectic_rescaledForm`: the rescaled
  form is nondegenerate when neither `h` nor `h + dh(X)` vanishes anywhere, and then it is
  symplectic if `σ` is.
* `SymplecticGeometry.rescaledForm_one`, `rescaledField_one`: rescaling by `1` changes nothing.
* `SymplecticGeometry.rescaledForm_add`, `rescaledForm_smul` and
  `rescaledForm_one_sub_smul_one_add_smul`: the rescaled form is linear in `h`, so that
  `t ↦ rescaledForm σ X ((1 - t) • 1 + t • h)` interpolates linearly between `σ` and
  `rescaledForm σ X h`.
* `SymplecticGeometry.rescaledField_exp_comp_apply`: rescaling by `exp ∘ f` gives the field
  `(1 + df(X))⁻¹ • X`.
* `SymplecticGeometry.isCompleteVectorField_rescaledField_exp_comp`: for a smooth proper `f` with
  `df(X) ≥ 0`, that field is complete, whether or not `X` is.
* `SymplecticGeometry.expSMul`: the smooth function `x ↦ exp (t * f x)`, with `expSMul_apply`,
  `expSMul_zero` and the derivative `mvfderiv_expSMul_apply`.
* `SymplecticGeometry.isSmoothFamily_funSMulₗ_expSMul`: the forms `exp (t f) α`,
  `t ∈ [0, 1]`, form a smooth family; by `expSMul_zero` and `TauCeti.SmoothForm.funSMulₗ_one`
  it starts at `α`, and it ends at `exp f α`.
* `SymplecticGeometry.nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_expSMul` and
  `liouvilleField_funSMulₗ_expSMul`: where `dα` is nondegenerate and `1 + t df(X) ≠ 0`,
  `d(exp (t f) α)` is nondegenerate and its Liouville field is `(1 + t df(X))⁻¹ • X`, for the
  Liouville field `X` of `α`. The variants `..._of_mem_unitInterval` and
  `one_add_mul_mvfderiv_liouvilleField_pos` take `t ∈ [0, 1]` and `0 < 1 + df(X)` instead, which
  makes the factor positive.

## Implementation notes

The field `X` and the function `h` are bundled smooth objects, so that `h • ι_X σ` is a smooth
one-form (Tau Ceti's `TauCeti.SmoothForm.funSMulₗ` and `TauCeti.SmoothTwoForm.interiorₗ`), and the
rescaled form is its exterior derivative `TauCeti.mextDerivₗ`. No Weinstein structure is needed:
only the Liouville condition enters. Nondegeneracy is proved one point at a time: at `x`, the
Leibniz rule `SmoothForm.bilinFormAt_mextDerivₗ_funSMulₗ_apply` writes `d(h α)` as
`h B + dh ⊗ α - α ⊗ dh` with `B = dα`, and `ι_X dα = α` makes `(h x)⁻¹ X` dual to `α` under
`h B`, so the library's `LinearMap.BilinForm.IsAlt.nondegenerate_add_linMulLin_sub` applies.
For a Liouville field `X` of a closed form `σ`, the one-form `α = ι_X σ` has `dα = σ`, which
gives the global statement.

Along the field rescaled by `exp ∘ f`, the function `f` changes at the rate
`df(X) / (1 + df(X)) ∈ [0, 1)`, so with `f` proper the field is complete by Tau Ceti's
`TauCeti.isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le`; the argument is that of
`SymplecticGeometry.isCompleteVectorField_dCLiouvilleField_exp_comp`.

For the path `t ↦ exp (t f) α`, the factor `h = exp (t f)` has `h + dh(X) = h (1 + t df(X))`,
so the pointwise results for `h α` apply wherever `1 + t df(X) ≠ 0`; for `t ∈ [0, 1]` this
follows from `0 < 1 + df(X)` by `TauCeti.one_add_mvfderiv_const_smul_pos`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 12.1 (i) and Remark 12.2 (a): rescaling the Liouville form of a Weinstein structure by a
  positive function. Here only `h + dh(X) ≠ 0` (and `h ≠ 0` for nondegeneracy) is assumed,
  which holds for a positive `h` with `dh(X) ≥ 0`.
* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Remark 11.16: reparametrizing by the exponential to make the field complete.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Rescaling a one-form at a point -/

section

variable [IsManifold I 2 M] {α : SmoothForm I M ℝ 1} {h : C^∞⟮I, M; ℝ⟯} {x : M}

/-- **Nondegeneracy of a rescaled one-form at a point.** Let `α` be a smooth one-form whose
exterior derivative is nondegenerate at `x`, and let `X` be a vector at `x` with `ι_X dα = α`
there. If `h x ≠ 0` and `h x + dh_x(X) ≠ 0`, then `d(h α)` is nondegenerate at `x`. -/
theorem nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_of_bilinFormAt_eq {X : TangentSpace I x}
    (hnd : ((mextDerivₗ I 1 α).bilinFormAt x).Nondegenerate)
    (hX : ∀ w, (mextDerivₗ I 1 α).bilinFormAt x X w = α.val x ![w])
    (hh : h x ≠ 0) (hne : h x + mvfderiv I h x X ≠ 0) :
    ((mextDerivₗ I 1 (funSMulₗ h α)).bilinFormAt x).Nondegenerate := by
  set B := (mextDerivₗ I 1 α).bilinFormAt x
  set a : TangentSpace I x →ₗ[ℝ] ℝ := (mvfderiv I h x).toLinearMap
  set b : TangentSpace I x →ₗ[ℝ] ℝ := (degreeOneEquiv α x).toLinearMap
  have hB : (h x • B).IsAlt := (isAlt_bilinFormAt _ x).smul (h x)
  -- `(h x)⁻¹ X` is dual to `α` under `h x • B`.
  have hw (v : TangentSpace I x) : (h x • B) ((h x)⁻¹ • X) v = b v := by
    rw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply, hX,
      smul_smul, inv_mul_cancel₀ hh, one_smul]
    simp [b]
  have haw : 1 + a ((h x)⁻¹ • X) ≠ 0 := by
    rw [map_smul, smul_eq_mul, inv_mul_eq_div, one_add_div hh]
    exact div_ne_zero (by simpa [a] using hne) hh
  convert hB.nondegenerate_add_linMulLin_sub
    ((TauCeti.BilinForm.nondegenerate_smul_iff (IsRegular.of_ne_zero hh)).2 hnd) hw haw using 1
  refine LinearMap.ext₂ fun v w ↦ ?_
  simp only [bilinFormAt_mextDerivₗ_funSMulₗ_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.BilinForm.linMulLin_apply, smul_eq_mul, a, b,
    ContinuousLinearMap.coe_coe, degreeOneEquiv_apply_apply_vec]
  ring

end

section

variable [IsManifold I ∞ M] {α : SmoothForm I M ℝ 1} {h : C^∞⟮I, M; ℝ⟯} {x : M}

/-- **Nondegeneracy of a rescaled one-form at a point, through its Liouville field.** On a
finite-dimensional manifold, if `dα` is nondegenerate at `x`, `h x ≠ 0` and
`h x + dh_x(X_x) ≠ 0` for the Liouville field `X = α.liouvilleField`, then `d(h α)` is
nondegenerate at `x`. -/
theorem nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ [FiniteDimensional ℝ E]
    (hnd : ((mextDerivₗ I 1 α).bilinFormAt x).Nondegenerate) (hh : h x ≠ 0)
    (hne : h x + mvfderiv I h x (liouvilleField α x) ≠ 0) :
    ((mextDerivₗ I 1 (funSMulₗ h α)).bilinFormAt x).Nondegenerate :=
  nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_of_bilinFormAt_eq hnd (fun w ↦ by
    rw [bilinFormAt_apply, eval₂_liouvilleField (SmoothTwoForm.isInvertible_flat_iff.2 hnd)])
    hh hne

/-- **The Liouville field of a rescaled one-form at a point.** On a finite-dimensional manifold,
if `dα` is nondegenerate at `x`, `h x ≠ 0` and `h x + dh_x(X_x) ≠ 0` for the Liouville field
`X = α.liouvilleField`, then the Liouville field of `h α` at `x` is
`(h x / (h x + dh_x(X_x))) • X_x`. -/
theorem liouvilleField_funSMulₗ [FiniteDimensional ℝ E]
    (hnd : ((mextDerivₗ I 1 α).bilinFormAt x).Nondegenerate) (hh : h x ≠ 0)
    (hne : h x + mvfderiv I h x (liouvilleField α x) ≠ 0) :
    (funSMulₗ h α).liouvilleField x =
      (h x / (h x + mvfderiv I h x (liouvilleField α x))) • liouvilleField α x := by
  rw [liouvilleField_eq_iff (SmoothTwoForm.isInvertible_flat_iff.2
    (nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ hnd hh hne))]
  intro w
  set X := liouvilleField α x
  -- `dα(X, v) = α(v)` for every `v`, and so `α(X) = dα(X, X) = 0`.
  have hX (v : TangentSpace I x) : (mextDerivₗ I 1 α).bilinFormAt x X v = α.val x ![v] := by
    rw [bilinFormAt_apply, eval₂_liouvilleField (SmoothTwoForm.isInvertible_flat_iff.2 hnd)]
  have hXX (c : ℝ) : α.val x ![c • X] = 0 := by
    rw [← hX, map_smul, isAlt_bilinFormAt _ x X, smul_zero]
  rw [← bilinFormAt_apply, bilinFormAt_mextDerivₗ_funSMulₗ_apply, hXX, map_smul, map_smul,
    LinearMap.smul_apply, hX, coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    smul_eq_mul]
  field_simp
  ring

end

end TauCeti.SmoothForm

namespace SymplecticGeometry

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-! ### The rescaled form -/

/-- The **rescaled form** `d(h ι_X σ)` of a two-form `σ`, a vector field `X` and a function `h`.
When `X` is a Liouville field of a closed form `σ`, it is `dh ∧ ι_X σ + h σ`
(`SymplecticGeometry.rescaledForm_apply_of_isLiouvilleVectorField`). -/
def rescaledForm (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) : SmoothTwoForm I M :=
  mextDerivₗ I 1 (SmoothForm.funSMulₗ h (σ.interiorₗ X))

variable {σ : SmoothTwoForm I M} {X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯} {h : C^∞⟮I, M; ℝ⟯}

/-- The rescaled form is, by definition, `d(h ι_X σ)`. -/
theorem rescaledForm_def (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) :
    rescaledForm σ X h = mextDerivₗ I 1 (SmoothForm.funSMulₗ h (σ.interiorₗ X)) :=
  (rfl)

/-- The rescaled form is the exterior derivative of the rough one-form `x ↦ h x • (ι_X σ)_x`. -/
theorem coe_rescaledForm (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) :
    (rescaledForm σ X h).val = mextDeriv (fun x ↦ h x • RoughForm.interior X σ.val x) := by
  rw [rescaledForm_def, mextDerivₗ_apply, SmoothForm.coe_funSMulₗ, SmoothTwoForm.coe_interiorₗ]

/-- The rescaled form is closed. -/
theorem isClosed_rescaledForm (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) : (rescaledForm σ X h).IsClosed :=
  SmoothForm.isClosed_mextDerivₗ _

/-- **The Leibniz rule for the rescaled form.** With `λ = ι_X σ`,
`d(h λ)(v, w) = dh(v) λ(w) - dh(w) λ(v) + h dλ(v, w)`. -/
theorem rescaledForm_apply (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h : C^∞⟮I, M; ℝ⟯) (x : M) (v w : TangentSpace I x) :
    (rescaledForm σ X h).val x ![v, w] =
      mvfderiv I h x v * σ.val x ![X x, w] - mvfderiv I h x w * σ.val x ![X x, v] +
        h x * mextDeriv (RoughForm.interior X σ.val) x ![v, w] := by
  rw [← SmoothBundleForm.eval₂_apply, ← SmoothForm.bilinFormAt_apply, rescaledForm_def,
    SmoothForm.bilinFormAt_mextDerivₗ_funSMulₗ_apply,
    ← SmoothForm.mextDeriv_eq_bilinFormAt,
    SmoothTwoForm.coe_interiorₗ, RoughForm.interior_apply, RoughForm.interior_apply]

/-- **The rescaled form of a Liouville field.** If `X` is a Liouville field of a closed form `σ`
and `λ = ι_X σ`, then `d(h λ) = dh ∧ λ + h σ`:
`d(h λ)(v, w) = dh(v) σ(X, w) - dh(w) σ(X, v) + h σ(v, w)`. -/
theorem rescaledForm_apply_of_isLiouvilleVectorField (hσ : σ.IsClosed)
    (hX : IsLiouvilleVectorField σ.val X) (x : M) (v w : TangentSpace I x) :
    (rescaledForm σ X h).val x ![v, w] =
      mvfderiv I h x v * σ.val x ![X x, w] - mvfderiv I h x w * σ.val x ![X x, v] +
        h x * σ.val x ![v, w] := by
  rw [rescaledForm_apply]
  congr 2
  rw [← SmoothTwoForm.coe_interiorₗ, ← mextDerivₗ_apply, hX.mextDerivₗ_interiorₗ hσ]

/-- Rescaling the primitive of a Liouville field by the constant function `1` gives back the
form. -/
@[simp]
theorem rescaledForm_one (hσ : σ.IsClosed) (hX : IsLiouvilleVectorField σ.val X) :
    rescaledForm σ X 1 = σ := by
  rw [rescaledForm_def, SmoothForm.funSMulₗ_one, hX.mextDerivₗ_interiorₗ hσ]

/-- The rescaled form is additive in the function. -/
theorem rescaledForm_add (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (h₁ h₂ : C^∞⟮I, M; ℝ⟯) :
    rescaledForm σ X (h₁ + h₂) = rescaledForm σ X h₁ + rescaledForm σ X h₂ := by
  simp only [rescaledForm_def, SmoothForm.funSMulₗ_add, map_add]

/-- The rescaled form commutes with constant multiples of the function. -/
theorem rescaledForm_smul (σ : SmoothTwoForm I M) (X : Cₛ^∞⟮I; E, TangentSpace I (M := M)⟯)
    (c : ℝ) (h : C^∞⟮I, M; ℝ⟯) :
    rescaledForm σ X (c • h) = c • rescaledForm σ X h := by
  simp only [rescaledForm_def, SmoothForm.funSMulₗ_smul, map_smul]

/-- **The rescaled form is affine in the function.** For a Liouville field `X` of a closed form
`σ`, rescaling by `(1 - t) • 1 + t • h` gives `(1 - t) • σ + t • rescaledForm σ X h`. -/
theorem rescaledForm_one_sub_smul_one_add_smul (hσ : σ.IsClosed)
    (hX : IsLiouvilleVectorField σ.val X) (h : C^∞⟮I, M; ℝ⟯) (t : ℝ) :
    rescaledForm σ X ((1 - t) • 1 + t • h) = (1 - t) • σ + t • rescaledForm σ X h := by
  rw [rescaledForm_add, rescaledForm_smul, rescaledForm_smul, rescaledForm_one hσ hX]

/-! ### The rescaled field -/

/-- The **rescaled field** `(h / (h + dh(X))) X` of a vector field `X` and a function `h`. -/
def rescaledField (X : (x : M) → TangentSpace I x) (h : M → ℝ) : (x : M) → TangentSpace I x :=
  fun x ↦ (h x / (h x + mvfderiv I h x (X x))) • X x

omit [IsManifold I ∞ M] in
/-- The rescaled field is, by definition, `x ↦ (h x / (h x + dh_x (X x))) • X x`. -/
theorem rescaledField_def (X : (x : M) → TangentSpace I x) (h : M → ℝ) :
    rescaledField X h = fun x ↦ (h x / (h x + mvfderiv I h x (X x))) • X x :=
  (rfl)

omit [IsManifold I ∞ M] in
/-- The value of the rescaled field at a point. -/
theorem rescaledField_apply (X : (x : M) → TangentSpace I x) (h : M → ℝ) (x : M) :
    rescaledField X h x = (h x / (h x + mvfderiv I h x (X x))) • X x :=
  (rfl)

omit [IsManifold I ∞ M] in
/-- Rescaling by the constant function `1` leaves the field unchanged. -/
@[simp]
theorem rescaledField_one (X : (x : M) → TangentSpace I x) : rescaledField X 1 = X := by
  funext x
  rw [rescaledField_apply, Pi.one_apply, Pi.one_def, mvfderiv_const]
  simp

/-- The factor `x ↦ h x / (h x + dh_x (X x))` of the rescaled field is smooth for smooth `X` and
`h`, where `h + dh(X)` vanishes nowhere. -/
theorem contMDiff_div_self_add_mvfderiv (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ h x / (h x + mvfderiv I h x (X x)) :=
  h.contMDiff.div₀ (h.contMDiff.add
    (h.contMDiff.mvfderiv X.contMDiff (by simp))) hne

/-- The rescaled field of smooth `X` and `h` is smooth where `h + dh(X)` vanishes nowhere. -/
theorem contMDiff_rescaledField (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    ContMDiff I I.tangent ∞ (T% (rescaledField X h)) :=
  (contMDiff_div_self_add_mvfderiv hne).smul_section X.contMDiff

/-! ### The rescaled structure -/

/-- **The contraction of the rescaled form with the rescaled field.** If `X` is a Liouville field
of a closed form `σ` and `h + dh(X)` vanishes nowhere, then
`ι_Y d(h ι_X σ) = h ι_X σ` for `Y = (h / (h + dh(X))) X`. -/
theorem interior_rescaledField_rescaledForm (hσ : σ.IsClosed)
    (hX : IsLiouvilleVectorField σ.val X) (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    RoughForm.interior (rescaledField X h) (rescaledForm σ X h).val =
      (SmoothForm.funSMulₗ h (σ.interiorₗ X)).val := by
  funext x
  refine ContinuousAlternatingMap.ext_fin_one fun v ↦ ?_
  rw [RoughForm.interior_apply, SmoothForm.coe_funSMulₗ, SmoothTwoForm.coe_interiorₗ,
    ContinuousAlternatingMap.smul_apply, RoughForm.interior_apply, rescaledField_apply]
  -- The pair `![c • X x, v]`, written so that the formula of the rescaled form applies.
  rw [show (Matrix.vecCons ((h x / (h x + mvfderiv I h x (X x))) • X x) ![v] :
      Fin 2 → TangentSpace I x) = ![(h x / (h x + mvfderiv I h x (X x))) • X x, v] from rfl,
    rescaledForm_apply_of_isLiouvilleVectorField hσ hX]
  set c := h x / (h x + mvfderiv I h x (X x))
  have hc : c * (h x + mvfderiv I h x (X x)) = h x := div_mul_cancel₀ _ (hne x)
  -- Read the values of `σ` at `x` through its bilinear form, which is linear in each slot.
  simp only [← SmoothBundleForm.eval₂_apply, ← SmoothForm.bilinFormAt_apply, map_smul,
    LinearMap.smul_apply, SmoothForm.isAlt_bilinFormAt σ x (X x), smul_eq_mul]
  have hB : σ.val x ![X x, v] = σ.bilinFormAt x (X x) v := by
    rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  linear_combination σ.bilinFormAt x (X x) v * hc - h x * hB

/-- **The rescaled field is a Liouville field of the rescaled form**, when `X` is a Liouville
field of a closed form `σ` and `h + dh(X)` vanishes nowhere. -/
theorem isLiouvilleVectorField_rescaledField (hσ : σ.IsClosed)
    (hX : IsLiouvilleVectorField σ.val X) (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    IsLiouvilleVectorField (rescaledForm σ X h).val (rescaledField X h) := by
  rw [coe_rescaledForm]
  refine isLiouvilleVectorField_mextDeriv_of_interior_eq ?_
    ((contMDiff_rescaledField hne).mdifferentiable (by simp)) ?_
  · have hs := (SmoothForm.funSMulₗ h (σ.interiorₗ X)).isSmoothForm
    rw [SmoothForm.coe_funSMulₗ, SmoothTwoForm.coe_interiorₗ] at hs
    exact hs.of_le (by simp)
  · simpa only [← coe_rescaledForm, SmoothForm.coe_funSMulₗ, SmoothTwoForm.coe_interiorₗ] using
      interior_rescaledField_rescaledForm hσ hX hne

/-- **The rescaled form is nondegenerate** when `σ` is closed and nondegenerate, `X` is a
Liouville field of `σ`, and neither `h` nor `h + dh(X)` vanishes. -/
theorem isNondegenerate_rescaledForm (hσ : σ.IsClosed) (hnd : σ.IsNondegenerate)
    (hX : IsLiouvilleVectorField σ.val X) (hh : ∀ x, h x ≠ 0)
    (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    (rescaledForm σ X h).IsNondegenerate := by
  rw [SmoothTwoForm.isNondegenerate_iff_forall_ker_bilinFormAt_eq_bot]
  intro x
  rw [← SmoothForm.nondegenerate_bilinFormAt_iff_ker_eq_bot]
  have hd := hX.mextDerivₗ_interiorₗ hσ
  rw [rescaledForm_def]
  refine SmoothForm.nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_of_bilinFormAt_eq
    (by rw [hd]; exact hnd.nondegenerate_bilinFormAt x) (fun w ↦ ?_) (hh x) (hne x)
  rw [hd, SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply, SmoothTwoForm.coe_interiorₗ,
    RoughForm.interior_apply]

/-- **The rescaled form is symplectic** when `σ` is, `X` is a Liouville field of `σ`, and neither
`h` nor `h + dh(X)` vanishes. -/
theorem isSymplectic_rescaledForm (hσ : σ.IsSymplectic) (hX : IsLiouvilleVectorField σ.val X)
    (hh : ∀ x, h x ≠ 0) (hne : ∀ x, h x + mvfderiv I h x (X x) ≠ 0) :
    (rescaledForm σ X h).IsSymplectic :=
  ⟨isClosed_rescaledForm σ X h,
    isNondegenerate_rescaledForm hσ.isClosed hσ.isNondegenerate hX hh hne⟩

/-! ### Rescaling by the exponential of a function -/

omit [IsManifold I ∞ M] in
/-- **The field rescaled by `exp ∘ f`.** Where `f` is differentiable, rescaling `X` by `exp ∘ f`
gives `(1 + df(X))⁻¹ • X`. -/
theorem rescaledField_exp_comp_apply (X : (x : M) → TangentSpace I x) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    rescaledField X (Real.exp ∘ f) x = (1 + mvfderiv I f x (X x))⁻¹ • X x := by
  simp only [rescaledField_apply, Function.comp_def, mvfderiv_exp hf,
    smul_apply, smul_eq_mul]
  rw [← mul_one_add, div_mul_cancel_left₀ (Real.exp_pos _).ne']

/-- **Rescaling by `exp ∘ f` makes a field complete.** Let `X` be a smooth vector field and `f` a
smooth proper function with `df(X) ≥ 0`. Then the rescaled field `(1 + df(X))⁻¹ • X` of `X` by
`exp ∘ f` is complete, whether or not `X` is: along it, `f` changes at a rate in `[0, 1)`. -/
theorem isCompleteVectorField_rescaledField_exp_comp [T2Space M] [BoundarylessManifold I M]
    {X : (x : M) → TangentSpace I x} (hX : ContMDiff I I.tangent ∞ (T% X)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hfp : IsProperMap f) (hXf : ∀ x, 0 ≤ mvfderiv I f x (X x)) :
    IsCompleteVectorField (rescaledField X (Real.exp ∘ f)) := by
  have hfd : MDifferentiable I 𝓘(ℝ) f := hf.mdifferentiable (by simp)
  have hY : rescaledField X (Real.exp ∘ f) = fun x ↦ (1 + mvfderiv I f x (X x))⁻¹ • X x :=
    funext fun x ↦ rescaledField_exp_comp_apply X (hfd x)
  have hc : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x ↦ (1 + mvfderiv I f x (X x))⁻¹ :=
    (contMDiff_const.add (hf.mvfderiv hX (by simp))).inv₀
      fun x ↦ (add_pos_of_pos_of_nonneg one_pos (hXf x)).ne'
  rw [hY]
  refine isCompleteVectorField_of_isProperMap_of_abs_mvfderiv_le
    ((hc.smul_section hX).of_le (by simp)) hfp hfd (C := 1) fun x ↦ ?_
  have h₀ := hXf x
  rw [map_smul, smul_eq_mul, abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
  linarith

/-! ### The path of exponential rescalings -/

section ExpSMul

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The smooth function `x ↦ exp (t * f x)`, the exponential of `t • f`. -/
def expSMul (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) : C^∞⟮I, M; ℝ⟯ :=
  ⟨fun x ↦ Real.exp (t * f x), Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul f.contMDiff)⟩

omit [IsManifold I ∞ M] in
/-- The value of `exp (t f)` at a point. -/
@[simp]
theorem expSMul_apply (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (x : M) :
    expSMul f t x = Real.exp (t * f x) :=
  (rfl)

omit [IsManifold I ∞ M] in
/-- At `t = 0`, `exp (t f)` is the constant function `1`. -/
@[simp]
theorem expSMul_zero (f : C^∞⟮I, M; ℝ⟯) : expSMul f 0 = 1 := by
  ext x
  simp

omit [IsManifold I ∞ M] in
/-- The derivative of `exp (t f)`: `d(exp (t f))_x(v) = exp (t f x) * (t * df_x(v))`. -/
theorem mvfderiv_expSMul_apply (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (x : M) (v : TangentSpace I x) :
    mvfderiv I (expSMul f t) x v = Real.exp (t * f x) * (t * mvfderiv I f x v) := by
  have hf : MDifferentiableAt I 𝓘(ℝ) f x := f.contMDiff.mdifferentiableAt (by simp)
  have he : ⇑(expSMul f t) = fun y ↦ Real.exp (t • f y) := funext fun y ↦ expSMul_apply f t y
  rw [he, mvfderiv_exp (g := fun y ↦ t • f y) (hf.const_smul t), mvfderiv_const_smul hf t,
    smul_apply, smul_apply, smul_eq_mul]
  -- The remaining `•` is that of `ℝ` on a tangent space of `ℝ`, which is multiplication.
  exact congrArg (Real.exp (t * f x) * ·) (smul_eq_mul _ _)

omit [IsManifold I ∞ M] in
/-- `exp (t f) + d(exp (t f))(v) = exp (t f) (1 + t df(v))`. -/
theorem expSMul_add_mvfderiv_expSMul (f : C^∞⟮I, M; ℝ⟯) (t : ℝ) (x : M)
    (v : TangentSpace I x) :
    expSMul f t x + mvfderiv I (expSMul f t) x v =
      Real.exp (t * f x) * (1 + t * mvfderiv I f x v) := by
  rw [expSMul_apply, mvfderiv_expSMul_apply]
  ring

/-- **The path of exponential rescalings is smooth.** For a smooth form `α` and a smooth
function `f`, the forms `exp (t f) α`, `t ∈ [0, 1]`, form a smooth family. -/
theorem isSmoothFamily_funSMulₗ_expSMul (f : C^∞⟮I, M; ℝ⟯) (α : SmoothForm I M F k) :
    IsSmoothFamily (𝓡∂ 1) fun t : unitInterval ↦ SmoothForm.funSMulₗ (expSMul f t) α :=
  (isSmoothFamily_const α).funSMul_family _
    (Real.contDiff_exp.contMDiff.comp
      ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul (f.contMDiff.comp contMDiff_snd)))

variable [FiniteDimensional ℝ E] {α : SmoothForm I M ℝ 1} {f : C^∞⟮I, M; ℝ⟯} {x : M} {t : ℝ}

/-- **Nondegeneracy along the path of exponential rescalings.** If `dα` is nondegenerate at `x`
and `1 + t df_x(X_x) ≠ 0` for the Liouville field `X` of `α`, then `d(exp (t f) α)` is
nondegenerate at `x`. -/
theorem nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_expSMul
    (hnd : ((mextDerivₗ I 1 α).bilinFormAt x).Nondegenerate)
    (hne : 1 + t * mvfderiv I f x (α.liouvilleField x) ≠ 0) :
    ((mextDerivₗ I 1 (SmoothForm.funSMulₗ (expSMul f t) α)).bilinFormAt x).Nondegenerate :=
  SmoothForm.nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ hnd (Real.exp_pos _).ne'
    (by rw [expSMul_add_mvfderiv_expSMul]; exact mul_ne_zero (Real.exp_pos _).ne' hne)

/-- **The Liouville field along the path of exponential rescalings.** If `dα` is nondegenerate at
`x` and `1 + t df_x(X_x) ≠ 0` for the Liouville field `X` of `α`, then the Liouville field of
`exp (t f) α` at `x` is `(1 + t df_x(X_x))⁻¹ • X_x`. -/
theorem liouvilleField_funSMulₗ_expSMul
    (hnd : ((mextDerivₗ I 1 α).bilinFormAt x).Nondegenerate)
    (hne : 1 + t * mvfderiv I f x (α.liouvilleField x) ≠ 0) :
    (SmoothForm.funSMulₗ (expSMul f t) α).liouvilleField x =
      (1 + t * mvfderiv I f x (α.liouvilleField x))⁻¹ • α.liouvilleField x := by
  have he := expSMul_add_mvfderiv_expSMul f t x (α.liouvilleField x)
  rw [SmoothForm.liouvilleField_funSMulₗ hnd (Real.exp_pos _).ne'
    (by rw [he]; exact mul_ne_zero (Real.exp_pos _).ne' hne), he, expSMul_apply,
    div_mul_cancel_left₀ (Real.exp_pos _).ne']

omit [FiniteDimensional ℝ E] in
/-- If `0 < 1 + df_x(X_x)` for the Liouville field `X` of `α`, then `0 < 1 + t df_x(X_x)` for
every `t ∈ [0, 1]`. -/
theorem one_add_mul_mvfderiv_liouvilleField_pos (t : unitInterval)
    (hpos : 0 < 1 + mvfderiv I f x (α.liouvilleField x)) :
    0 < 1 + t * mvfderiv I f x (α.liouvilleField x) := by
  have h := TauCeti.one_add_mvfderiv_const_smul_pos (v := α.liouvilleField) (τ := f) t.property hpos
  rwa [mvfderiv_const_smul_field, smul_apply, smul_eq_mul] at h

/-- **Nondegeneracy along the path `exp (t f) α`, `t ∈ [0, 1]`.** If `dα` is nondegenerate at `x`
and `0 < 1 + df_x(X_x)` for the Liouville field `X` of `α`, then `d(exp (t f) α)` is
nondegenerate at `x` for every `t ∈ [0, 1]`. -/
theorem nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_expSMul_of_mem_unitInterval
    (t : unitInterval) (hnd : ((mextDerivₗ I 1 α).bilinFormAt x).Nondegenerate)
    (hpos : 0 < 1 + mvfderiv I f x (α.liouvilleField x)) :
    ((mextDerivₗ I 1 (SmoothForm.funSMulₗ (expSMul f t) α)).bilinFormAt x).Nondegenerate :=
  nondegenerate_bilinFormAt_mextDerivₗ_funSMulₗ_expSMul hnd
    (one_add_mul_mvfderiv_liouvilleField_pos t hpos).ne'

/-- **The Liouville field along the path `exp (t f) α`, `t ∈ [0, 1]`.** If `dα` is nondegenerate
at `x` and `0 < 1 + df_x(X_x)` for the Liouville field `X` of `α`, then for every `t ∈ [0, 1]`
the Liouville field of `exp (t f) α` at `x` is `c • X_x` with `c = (1 + t df_x(X_x))⁻¹ > 0`. -/
theorem liouvilleField_funSMulₗ_expSMul_of_mem_unitInterval (t : unitInterval)
    (hnd : ((mextDerivₗ I 1 α).bilinFormAt x).Nondegenerate)
    (hpos : 0 < 1 + mvfderiv I f x (α.liouvilleField x)) :
    0 < (1 + t * mvfderiv I f x (α.liouvilleField x))⁻¹ ∧
      (SmoothForm.funSMulₗ (expSMul f t) α).liouvilleField x =
        (1 + t * mvfderiv I f x (α.liouvilleField x))⁻¹ • α.liouvilleField x :=
  ⟨inv_pos.2 (one_add_mul_mvfderiv_liouvilleField_pos t hpos),
    liouvilleField_funSMulₗ_expSMul hnd (one_add_mul_mvfderiv_liouvilleField_pos t hpos).ne'⟩

end ExpSMul

end SymplecticGeometry

end
