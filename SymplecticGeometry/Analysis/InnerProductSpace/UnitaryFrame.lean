/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.BilinearForm.Properties
import TauCeti.Analysis.InnerProductSpace.SesquilinearForm
import TauCeti.LinearAlgebra.Complex.LeviForm

/-!
# Unitary frames of a Hermitian metric

Let `E` be a finite-dimensional complex normed space and `g : E →L[ℝ] E →L[ℝ] ℝ` a real bilinear
form on `E` that is symmetric, invariant under multiplication by `Complex.I` and positive
definite, that is, the real part of a Hermitian metric. This file builds unitary frames of `g`:
complex-linear isomorphisms `A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E`, with
`Module.finrank ℂ E = Fintype.card τ + 1`, such that `g (A v) (A w) = Re ⟪v, w⟫` for all `v, w`.
The extra index `none` is used to adapt the first vector of the frame to a real covector.

## Main definitions and results

* `InnerProductSpace.Core.exists_linearEquiv_euclideanSpace_apply_single`: a finite-dimensional
  space with an inner product core is isometric to `EuclideanSpace 𝕜 ι` by a linear isomorphism
  that sends a chosen basis vector to a chosen unit vector.
* `ContinuousLinearMap.hermitianCore`: the complex inner product `⟪v, w⟫ = g v w + i g (i v) w`
  on `E` whose real part is `g`, as a core that is not an instance.
* `ContinuousLinearMap.exists_unitaryFrame_apply_none`: a unitary frame of `g` whose vector
  of index `none` is a prescribed vector `u` with `g u u = 1`, and
  `ContinuousLinearMap.exists_unitaryFrame`: a unitary frame of `g`.
* `ContinuousLinearMap.exists_unitaryFrame_adapted`: for a nonzero real covector `ℓ`, a unitary
  frame of `g` with `ℓ (A v) = a * Re (v none)`, where `a > 0` is the largest value of `ℓ` on
  `{v | g v v ≤ 1}`; `ContinuousLinearEquiv.image_setOf_apply_none_eq_zero` deduces that such a
  frame maps `{v | v none = 0}` onto `{w | ℓ w = 0 ∧ ℓ (i w) = 0}`.
* `ContinuousLinearMap.opNorm_le_of_re_inner` and
  `ContinuousLinearEquiv.opNorm_symm_le_of_re_inner`: if `c ‖v‖² ≤ g v v ≤ C ‖v‖²`, a linear map
  that carries `Re ⟪v, v⟫` to `g` has norm at most `(√c)⁻¹`, and the inverse of such an
  isomorphism has norm at most `√C`.

The frames come from Mathlib's `Orthonormal.exists_orthonormalBasis_extension_of_card_eq`, applied
to the inner product space structure `InnerProductSpace.ofCore` of
`ContinuousLinearMap.hermitianCore`, which is installed only inside a proof. That core is Tau
Ceti's `LinearMap.IsSymm.innerProductCore` for the Levi form `LinearMap.BilinForm.leviForm` of
`2 • g`, which `LinearMap.BilinForm.leviForm_two_smul_apply` computes. The `g`-dual of the
covector, from Mathlib's `LinearMap.BilinForm.toDual`, normalized, is the adapted first vector.

## References

* [D. Huybrechts, *Complex Geometry: An Introduction*][Huybrechts2005], Section 1.2: the
  Hermitian form `g - i ω` of a Riemannian metric compatible with a complex structure. With
  `ω v w = g (i v) w`, that form is linear in its first variable and is the complex conjugate
  of `ContinuousLinearMap.hermitianCore`, which is conjugate-linear in its first variable as
  Mathlib's inner products are.
-/

public section

open Complex ComplexConjugate Module
open scoped InnerProductSpace

namespace InnerProductSpace.Core

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A finite-dimensional vector space with an inner product core `c` is isometric to
`EuclideanSpace 𝕜 ι`, for any `ι` of the right cardinality, by a linear isomorphism that sends
the basis vector of a prescribed index `i` to a prescribed vector `u` with `c.inner u u = 1`. -/
theorem exists_linearEquiv_euclideanSpace_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V] (c : Core 𝕜 V)
    (hV : finrank 𝕜 V = Fintype.card ι) (i : ι) {u : V} (hu : c.inner u u = 1) :
    ∃ A : EuclideanSpace 𝕜 ι ≃ₗ[𝕜] V,
      (∀ v w, c.inner (A v) (A w) = ⟪v, w⟫_𝕜) ∧ A (EuclideanSpace.single i 1) = u := by
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore c.toCore
  have hon : Orthonormal 𝕜 (({i} : Set ι).domRestrict fun _ ↦ u) := by
    refine ⟨fun j ↦ ?_, fun j k hjk ↦ absurd (Subsingleton.elim j k) hjk⟩
    rw [norm_eq_sqrt_re_inner (𝕜 := 𝕜)]
    -- The inner product of `InnerProductSpace.ofCore` is the one of the core, by definition.
    change √(RCLike.re (c.inner u u)) = 1
    rw [hu]
    simp
  obtain ⟨b, hb⟩ := hon.exists_orthonormalBasis_extension_of_card_eq hV
  refine ⟨b.repr.symm.toLinearEquiv, fun v w ↦ b.repr.symm.inner_map_map v w, ?_⟩
  simpa using hb i rfl

end InnerProductSpace.Core

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace ContinuousLinearMap

variable {g : E →L[ℝ] E →L[ℝ] ℝ} {τ : Type*} [Fintype τ]

/-- The complex inner product on `E` whose real part is a real bilinear form `g` that is
symmetric, invariant under multiplication by `i` and positive definite:
`⟪v, w⟫ = g v w + i g (i v) w`, conjugate-linear in `v`. It is Tau Ceti's
`LinearMap.IsSymm.innerProductCore` for the Levi form of `2 • g`. It is a core, not an instance,
since `E` already carries a norm. -/
@[instance_reducible]
noncomputable def hermitianCore (g : E →L[ℝ] E →L[ℝ] ℝ) (hsymm : ∀ v w, g v w = g w v)
    (hI : ∀ v w, g (I • v) (I • w) = g v w) (hpos : ∀ v, v ≠ 0 → 0 < g v v) :
    InnerProductSpace.Core ℂ E :=
  (LinearMap.BilinForm.isSymm_leviForm (B := (2 : ℝ) • g.toLinearMap₁₂)
    ⟨fun u v ↦ by simp [hsymm u v]⟩).innerProductCore fun v hv ↦ by
      rw [LinearMap.BilinForm.leviForm_two_smul_apply (B := g.toLinearMap₁₂) hI]
      exact hpos v hv

/-- The inner product of `ContinuousLinearMap.hermitianCore` is `g v w + i g (i v) w`. -/
theorem hermitianCore_inner (hsymm : ∀ v w, g v w = g w v)
    (hI : ∀ v w, g (I • v) (I • w) = g v w) (hpos : ∀ v, v ≠ 0 → 0 < g v v) (v w : E) :
    (hermitianCore g hsymm hI hpos).inner v w = ⟨g v w, g (I • v) w⟩ := by
  rw [hermitianCore, LinearMap.IsSymm.innerProductCore_inner,
    LinearMap.BilinForm.leviForm_two_smul_apply (B := g.toLinearMap₁₂) hI,
    toLinearMap₁₂_apply_apply_apply, toLinearMap₁₂_apply_apply_apply]

/-- The real part of the inner product of `ContinuousLinearMap.hermitianCore` is `g`. -/
@[simp]
theorem re_hermitianCore_inner (hsymm : ∀ v w, g v w = g w v)
    (hI : ∀ v w, g (I • v) (I • w) = g v w) (hpos : ∀ v, v ≠ 0 → 0 < g v v) (v w : E) :
    ((hermitianCore g hsymm hI hpos).inner v w).re = g v w := by
  rw [hermitianCore_inner]

/-- The imaginary part of the inner product of `ContinuousLinearMap.hermitianCore` is
`g (i v) w`. -/
@[simp]
theorem im_hermitianCore_inner (hsymm : ∀ v w, g v w = g w v)
    (hI : ∀ v w, g (I • v) (I • w) = g v w) (hpos : ∀ v, v ≠ 0 → 0 < g v v) (v w : E) :
    ((hermitianCore g hsymm hI hpos).inner v w).im = g (I • v) w := by
  rw [hermitianCore_inner]

/-- **A unitary frame with a prescribed first vector.** Let `g` be a real bilinear form on a
complex normed space `E` of complex dimension `Fintype.card τ + 1` that is symmetric, invariant
under multiplication by `i` and positive definite. For every `u` with `g u u = 1` there is a
complex-linear isomorphism `A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E` with
`g (A v) (A w) = Re ⟪v, w⟫` for all `v, w` that sends the basis vector of index `none` to `u`. -/
theorem exists_unitaryFrame_apply_none [DecidableEq τ]
    (hE : finrank ℂ E = Fintype.card τ + 1) (hsymm : ∀ v w, g v w = g w v)
    (hI : ∀ v w, g (I • v) (I • w) = g v w) (hpos : ∀ v, v ≠ 0 → 0 < g v v) {u : E}
    (hu : g u u = 1) :
    ∃ A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E,
      (∀ v w, g (A v) (A w) = (⟪v, w⟫_ℂ).re) ∧ A (EuclideanSpace.single none 1) = u := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  have hIu : g (I • u) u = 0 := by
    have h := LinearMap.BilinForm.apply_I_smul_right (B := g.toLinearMap₁₂) hI u u
    simp only [toLinearMap₁₂_apply_apply_apply, hsymm u (I • u)] at h
    linarith
  obtain ⟨A, hA, hAu⟩ :=
    (hermitianCore g hsymm hI hpos).exists_linearEquiv_euclideanSpace_apply_single
      (hE.trans (Fintype.card_option).symm) none (u := u)
      (Complex.ext (by simpa using hu) (by simpa using hIu))
  refine ⟨A.toContinuousLinearEquiv, fun v w ↦ ?_, hAu⟩
  simpa using congrArg re (hA v w)

/-- **A unitary frame.** A real bilinear form `g` on a complex normed space `E` of complex
dimension `Fintype.card τ + 1` that is symmetric, invariant under multiplication by `i` and
positive definite has a unitary frame: a complex-linear isomorphism
`A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E` with `g (A v) (A w) = Re ⟪v, w⟫` for all `v, w`. -/
theorem exists_unitaryFrame (hE : finrank ℂ E = Fintype.card τ + 1)
    (hsymm : ∀ v w, g v w = g w v) (hI : ∀ v w, g (I • v) (I • w) = g v w)
    (hpos : ∀ v, v ≠ 0 → 0 < g v v) :
    ∃ A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E, ∀ v w, g (A v) (A w) = (⟪v, w⟫_ℂ).re := by
  classical
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨u, hu⟩ : ∃ u : E, u ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero (R := ℂ) |>.mp (by omega)
  have hgu : 0 < g u u := hpos u hu
  obtain ⟨A, hA, -⟩ := exists_unitaryFrame_apply_none (τ := τ) hE hsymm hI hpos
    (u := (√(g u u))⁻¹ • u) (by
      simp only [map_smul, smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hgu.le, inv_mul_cancel₀ hgu.ne'])
  exact ⟨A, hA⟩

/-- **A unitary frame adapted to a real covector.** Let `g` be a real bilinear form on a complex
normed space `E` of complex dimension `Fintype.card τ + 1` that is symmetric, invariant under
multiplication by `i` and positive definite, and `ℓ` a nonzero real covector on `E`. Let `a` be
the `g`-norm of `ℓ`, the largest value of `ℓ` on `{v | g v v ≤ 1}`; it is positive. There is a
unitary frame `A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E` of `g` with `ℓ (A v) = a * Re (v none)`
for all `v`: its vector of index `none` is the `g`-dual of `ℓ` divided by its `g`-norm. -/
theorem exists_unitaryFrame_adapted
    (hE : finrank ℂ E = Fintype.card τ + 1) (hsymm : ∀ v w, g v w = g w v)
    (hI : ∀ v w, g (I • v) (I • w) = g v w) (hpos : ∀ v, v ≠ 0 → 0 < g v v) {ℓ : E →L[ℝ] ℝ}
    (hℓ : ℓ ≠ 0) :
    ∃ (A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E) (a : ℝ), 0 < a ∧
      IsGreatest (ℓ '' {v | g v v ≤ 1}) a ∧ (∀ v w, g (A v) (A w) = (⟪v, w⟫_ℂ).re) ∧
      ∀ v, ℓ (A v) = a * (v none).re := by
  classical
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  -- The `g`-dual `z` of `ℓ`, from the nondegeneracy of `g`.
  let B : LinearMap.BilinForm ℝ E := g.toLinearMap₁₂
  have hB : B.Nondegenerate :=
    ⟨fun m hm ↦ by_contra fun h ↦ (hpos m h).ne' (hm m),
      fun m hm ↦ by_contra fun h ↦ (hpos m h).ne' (hm m)⟩
  set z := (B.toDual hB).symm ℓ.toLinearMap
  have hz (w : E) : g z w = ℓ w := by
    have := B.toDual_def hB (m := z) (n := w)
    simp only [z, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  have hz0 : z ≠ 0 := by
    rintro h
    exact hℓ (ContinuousLinearMap.ext fun w ↦ by simp [← hz w, h])
  have hgz : 0 < g z z := hpos z hz0
  set a := √(g z z)
  have ha : 0 < a := Real.sqrt_pos.mpr hgz
  have haa : a * a = g z z := Real.mul_self_sqrt hgz.le
  set u := a⁻¹ • z
  have hu : g u u = 1 := by
    simp only [u, map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, haa, inv_mul_cancel₀ hgz.ne']
  obtain ⟨A, hA, hAu⟩ := exists_unitaryFrame_apply_none (τ := τ) hE hsymm hI hpos hu
  have hzu : z = a • u := by simp [u, smul_smul, ha.ne']
  have hℓA (v : EuclideanSpace ℂ (Option τ)) :
      ℓ (A v) = a * (⟪EuclideanSpace.single none 1, v⟫_ℂ).re := by
    rw [← hz, hzu, map_smul, smul_apply, smul_eq_mul, ← hAu, hA]
  refine ⟨A, a, ha, ⟨⟨u, hu.le, ?_⟩, ?_⟩, hA,
    fun v ↦ by simp [hℓA, EuclideanSpace.inner_single_left]⟩
  · rw [← hz]
    simp only [u, map_smul, smul_eq_mul]
    rw [← haa]
    field_simp
  · rintro _ ⟨w, hw, rfl⟩
    set x := A.symm w
    have hx : ‖x‖ ≤ 1 := by
      have h := hA x x
      rw [A.apply_symm_apply,
        show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x] at h
      have hw' : g w w ≤ 1 := hw
      nlinarith [norm_nonneg x]
    calc ℓ w = ℓ (A x) := by rw [A.apply_symm_apply]
      _ = a * (⟪EuclideanSpace.single none 1, x⟫_ℂ).re := hℓA x
      _ ≤ a * (‖EuclideanSpace.single none (1 : ℂ)‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)) ha.le
      _ ≤ a := by simpa [PiLp.norm_single] using mul_le_of_le_one_right ha.le hx

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- If a complex-linear map `A : F →L[ℂ] E` carries the real part of the inner product of `F` to
`g` on the diagonal, and `c ‖v‖² ≤ g v v` with `0 < c`, then `‖A‖ ≤ (√c)⁻¹`. -/
theorem opNorm_le_of_re_inner {A : F →L[ℂ] E} (hA : ∀ v, g (A v) (A v) = (⟪v, v⟫_ℂ).re)
    {c : ℝ} (hc : 0 < c) (hg : ∀ v, c * ‖v‖ ^ 2 ≤ g v v) :
    ‖A‖ ≤ (√c)⁻¹ := by
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h := hg (A v)
  rw [hA, show (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) v] at h
  have hsc : 0 < √c := Real.sqrt_pos.mpr hc
  rw [inv_mul_eq_div, le_div_iff₀ hsc]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg v) two_ne_zero).mp ?_
  rw [mul_pow, Real.sq_sqrt hc.le]
  linarith

end ContinuousLinearMap

namespace ContinuousLinearEquiv

variable {τ : Type*}

/-- If a complex-linear isomorphism `A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E` satisfies
`ℓ (A v) = a * Re (v none)` with `a ≠ 0`, then `A` maps the complex hyperplane `{v | v none = 0}`
onto the complex kernel `{w | ℓ w = 0 ∧ ℓ (i w) = 0}` of the real covector `ℓ`. -/
theorem image_setOf_apply_none_eq_zero {A : EuclideanSpace ℂ (Option τ) ≃L[ℂ] E}
    {ℓ : E →L[ℝ] ℝ} {a : ℝ} (ha : a ≠ 0) (hA : ∀ v, ℓ (A v) = a * (v none).re) :
    A '' {v | v none = 0} = {w | ℓ w = 0 ∧ ℓ (I • w) = 0} := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨by simp [hA, show v none = 0 from hv], ?_⟩
    rw [← A.map_smul, hA]
    simp [show v none = 0 from hv]
  · rintro ⟨h1, h2⟩
    refine ⟨A.symm w, ?_, A.apply_symm_apply w⟩
    rw [← A.apply_symm_apply w, hA] at h1
    rw [← A.apply_symm_apply w, ← A.map_smul, hA] at h2
    simp only [PiLp.smul_apply, smul_eq_mul, mul_re, I_re, zero_mul, I_im, one_mul, zero_sub,
      mul_neg, neg_eq_zero, mul_eq_zero, ha, false_or] at h1 h2
    exact Complex.ext h1 h2

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {g : E →L[ℝ] E →L[ℝ] ℝ}

/-- If a complex-linear isomorphism `A : F ≃L[ℂ] E` carries the real part of the inner product of
`F` to `g` on the diagonal, and `g v v ≤ C ‖v‖²`, then `‖A⁻¹‖ ≤ √C`. -/
theorem opNorm_symm_le_of_re_inner {A : F ≃L[ℂ] E} (hA : ∀ v, g (A v) (A v) = (⟪v, v⟫_ℂ).re)
    {C : ℝ} (hg : ∀ v, g v v ≤ C * ‖v‖ ^ 2) :
    ‖(A.symm : E →L[ℂ] F)‖ ≤ √C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg C) fun w ↦ ?_
  have h := hA (A.symm w)
  rw [A.apply_symm_apply, show (⟪A.symm w, A.symm w⟫_ℂ).re = ‖A.symm w‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _] at h
  rw [ContinuousLinearEquiv.coe_coe, ← Real.sqrt_sq (norm_nonneg (A.symm w)),
    ← Real.sqrt_sq (norm_nonneg w), ← Real.sqrt_mul' _ (sq_nonneg _)]
  exact Real.sqrt_le_sqrt (h ▸ hg w)

end ContinuousLinearEquiv
