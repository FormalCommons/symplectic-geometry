/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Flow.Family
public import SymplecticGeometry.Geometry.Manifold.VectorField.Prod
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.LieDeriv
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Family
import TauCeti.Geometry.Manifold.ContMDiff.Subtype.Cutoff
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Product
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Basic
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth

/-!
# Slices of families of forms on `ℝ × M`

This file records how time derivatives of slices behave under pullback along
`id × f : ℝ × M → ℝ × N`, for a smooth `f : M → N`. The slice of `(id × f)^* α` at time `t` is
`f^* α_t` (Tau Ceti's `TauCeti.SmoothForm.mpullback_prodMk_mpullback_prodMap`), and the slice at
time `t` of its time derivative (`TauCeti.SmoothForm.timeDeriv`) is the pullback along `f` of
the slice of `∂_t α`: both are the velocity of `u ↦ f^* α_u`, by Tau Ceti's
`TauCeti.SmoothForm.hasDerivAt_mpullback_prodMk_timeDeriv`. For the segment
`σ_t = σ₀ + c(t) (σ₁ - σ₀)` (Tau Ceti's `TauCeti.SmoothForm.lineMapFamily`) and a primitive `β`
of `σ₁ - σ₀`, the slices of `∂_t σ` are the exterior derivatives `d (c'(t) β)`, by Tau Ceti's
`TauCeti.SmoothForm.mpullback_prodMk_timeDeriv_lineMapFamily`; Moser's argument uses these as the
primitives of its velocity.

Finally, the file contracts forms on `ℝ × M` with the time field `∂_t = (1, 0)`, the smooth
section `SymplecticGeometry.timeField` of the tangent bundle. The contraction `ι_{∂_t} σ` of a
smooth form (`TauCeti.SmoothForm.timeInterior`) is the library's bundled interior product
`TauCeti.SmoothForm.interiorProduct` with it, which is linear in `σ`; it needs only a `C¹`
manifold `M`. The library's bundled Cartan formula
`TauCeti.SmoothForm.lieDeriv_eq_interiorProduct_add`, at the time field, writes the time
derivative of `σ` as `ι_{∂_t} dσ + d (ι_{∂_t} σ)`; for closed `σ`, the time derivative is the
exterior derivative of the contraction. Since `id × f` sends `∂_t` to `∂_t`, the contraction
commutes with pullback along `id × f`, and it vanishes on forms pulled back from `M` along the
projection. For a one-form `Λ` that need not be closed, Tau Ceti's
`TauCeti.mlieDerivForm_apply_eq_mextDeriv_add` gives the slices of `∂_t Λ` on vectors tangent to
`M` as `dΛ (∂_t, ·) + d (Λ (∂_t))`.

Last, the restriction of a form on `ℝ × M` to `J × M`, for an open set `J` of times, has the
same time derivative at each time of `J`. It is read on `ℝ × M` through a map `ℝ → J` which is
the identity near that time (Tau Ceti's `TopologicalSpace.Opens.exists_contMDiff_eventuallyEq_id`),
and Tau Ceti's `TauCeti.hasDerivAt_mpullback_prodMk_comp` computes the derivative there. The
proof adapts that of Tau Ceti's `TauCeti.mpullback_prodMk_mlieDerivForm_mpullback_prodMap`,
which goes the other way, from a form on `J × M` to its pullback to `ℝ × M` through a map
`ℝ → J`.

## Main results

* `TauCeti.SmoothForm.mpullback_prodMk_timeDeriv_mpullback_prodMap'`: the slices of the time
  derivative, for a reparametrization `c` of time,
  `ι_t^* ∂_t ((c × f)^* α) = c'(t) f^* ι_{c t}^* ∂_t α`; the case `c = id` is Tau Ceti's
  `TauCeti.SmoothForm.mpullback_prodMk_timeDeriv_mpullback_prodMap`.
* `TauCeti.SmoothForm.mpullback_prodMk_timeDeriv_apply_eq_zero`: the slices of `∂_t α` vanish at
  a point where all slices of `α` vanish.
* `TauCeti.SmoothForm.mpullback_prodMk_mlieDerivForm_lineMapFamily_eq_mextDeriv`: if
  `dβ = σ₁ - σ₀`, the slices of the time derivative of `σ₀ + c(t) (σ₁ - σ₀)` are `d (c'(t) β)`.
* `TauCeti.SmoothForm.timeInterior`: the contraction `ι_{∂_t} σ` with the time field.
* `TauCeti.SmoothForm.timeDeriv_eq_lieDeriv_timeField`: the time derivative is the Lie
  derivative `TauCeti.SmoothForm.lieDeriv` along the time field.
* `TauCeti.SmoothForm.timeDeriv_eq_timeInterior_mextDerivₗ_add`: Cartan's formula
  `∂_t σ = ι_{∂_t} dσ + d (ι_{∂_t} σ)`.
* `TauCeti.SmoothForm.mextDerivₗ_timeInterior`: `d (ι_{∂_t} σ) = ∂_t σ` for closed `σ`.
* `TauCeti.SmoothForm.timeDeriv_mextDerivₗ`: `∂_t (dB) = d (∂_t B)`.
* `TauCeti.SmoothForm.mpullback_prodMk_mlieDerivForm_eq_mextDeriv_timeInterior`: its slices,
  `ι_t^* L_{∂_t} σ = d (ι_t^* ι_{∂_t} σ)` for closed `σ`.
* `TauCeti.SmoothForm.mpullback_prodMk_timeDeriv_apply_one`: for a one-form `Λ`, the slice of
  `∂_t Λ` on `u` tangent to `M` is `dΛ (∂_t, (0, u)) + d (Λ (∂_t)) (0, u)`.
* `TauCeti.SmoothForm.mpullback_prodMap_timeInterior`:
  `(id × f)^* ι_{∂_t} σ = ι_{∂_t} (id × f)^* σ`.
* `TauCeti.SmoothForm.timeInterior_mpullback_snd`: the contraction with `∂_t` of a form pulled
  back along the projection `ℝ × M → M` is zero.
* `TauCeti.mpullback_prodMk_mlieDerivForm_mpullback_prodMap_subtypeVal`: the restriction of a
  form to `J × M` has the time derivative of the form at the times of `J`.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012, Chapter 22 (the
  derivative of pullbacks of a time-dependent family of forms along a time-dependent flow).
* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012, Theorem 14.35
  (Cartan's formula, for the contraction with the time field).
-/

public section

noncomputable section

open Set Bundle

open scoped ContDiff Manifold

namespace TauCeti.SmoothForm

variable {E H M E' H' N F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-! ### The contraction with the time field -/

section TimeInterior

variable [IsManifold I 1 M] [IsManifold J 1 N]

/-- The contraction `ι_{∂_t} σ` of a smooth form `σ` on `ℝ × M` with the time field
`∂_t = (1, 0)`, as a smooth form of one degree less: the interior product
`TauCeti.SmoothForm.interiorProduct` with the section `SymplecticGeometry.timeField`. -/
def timeInterior (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)) :
    SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k :=
  interiorProduct SymplecticGeometry.timeField σ

/-- `ι_{∂_t} σ` is the interior product of `σ` with the time field. -/
theorem timeInterior_def (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)) :
    σ.timeInterior = interiorProduct SymplecticGeometry.timeField σ :=
  (rfl)

/-- The underlying form of `ι_{∂_t} σ` is the contraction of `σ` with `∂_t = (1, 0)`. -/
@[simp]
theorem coe_timeInterior (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)) :
    σ.timeInterior.val = RoughForm.interior (I := 𝓘(ℝ, ℝ).prod I) (F := F) (k := k)
      (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val := by
  rw [timeInterior_def, coe_interiorProduct, SymplecticGeometry.coe_timeField]

/-- The contraction with the time field is additive. -/
@[simp]
theorem timeInterior_add (σ τ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)) :
    (σ + τ).timeInterior = σ.timeInterior + τ.timeInterior :=
  map_add _ σ τ

/-- The contraction with the time field commutes with multiplication by a constant. -/
@[simp]
theorem timeInterior_smul (c : ℝ) (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)) :
    (c • σ).timeInterior = c • σ.timeInterior :=
  map_smul _ c σ

/-- The contraction of the zero form with the time field is zero. -/
@[simp]
theorem timeInterior_zero :
    (0 : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)).timeInterior = 0 :=
  map_zero _

/-- The contraction with the time field commutes with negation. -/
@[simp]
theorem timeInterior_neg (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)) :
    (-σ).timeInterior = -σ.timeInterior :=
  map_neg _ σ

/-- The contraction with the time field commutes with subtraction. -/
@[simp]
theorem timeInterior_sub (σ τ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)) :
    (σ - τ).timeInterior = σ.timeInterior - τ.timeInterior :=
  map_sub _ σ τ

/-- The contraction with the time field commutes with pullback along `id × f`, which sends the
time field `∂_t` of `ℝ × M` to that of `ℝ × N`: `(id × f)^* ι_{∂_t} σ = ι_{∂_t} (id × f)^* σ`. -/
theorem mpullback_prodMap_timeInterior (f : M → N) (hf : ContMDiff I J ∞ f)
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod J) (ℝ × N) F (k + 1)) :
    mpullback (Prod.map id f) (contMDiff_id.prodMap hf) σ.timeInterior =
      (mpullback (Prod.map id f) (contMDiff_id.prodMap hf) σ).timeInterior := by
  rw [mpullback_eq_iff, coe_timeInterior, coe_timeInterior, coe_mpullback]
  refine mpullback_interior (F := F) _ _ _ _ fun p ↦ ?_
  rw [mfderiv_prodMap mdifferentiableAt_id (hf.mdifferentiableAt (by simp)), mfderiv_id]
  exact Prod.ext rfl (mfderiv I J f p.2).map_zero

/-- A form pulled back from `M` along the projection `ℝ × M → M` has zero contraction with the
time field, since the projection kills `∂_t`. -/
@[simp]
theorem timeInterior_mpullback_snd (β : SmoothForm I M F (k + 1)) :
    (mpullback (Prod.snd : ℝ × M → M) contMDiff_snd β).timeInterior = 0 := by
  refine Subtype.ext ?_
  rw [coe_timeInterior, coe_mpullback, interior_mpullback_snd_eq_zero, ZeroMemClass.coe_zero]

end TimeInterior

/-! ### Cartan's formula for the time field -/

section Cartan

variable [IsManifold I 2 M]

/-- The time derivative `∂_t σ` of a smooth form `σ` on `ℝ × M` is its Lie derivative
`L_{∂_t} σ` along the time field `SymplecticGeometry.timeField`. -/
theorem timeDeriv_eq_lieDeriv_timeField (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) :
    σ.timeDeriv = lieDeriv SymplecticGeometry.timeField σ :=
  Subtype.ext (by rw [coe_timeDeriv, coe_lieDeriv, SymplecticGeometry.coe_timeField])

/-- **Cartan's formula for the time field.** The time derivative `∂_t σ = L_{∂_t} σ` of a smooth
form `σ` on `ℝ × M` is `ι_{∂_t} dσ + d (ι_{∂_t} σ)`. -/
theorem timeDeriv_eq_timeInterior_mextDerivₗ_add
    (σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)) :
    σ.timeDeriv = (mextDerivₗ _ (k + 1) σ).timeInterior + mextDerivₗ _ k σ.timeInterior := by
  rw [timeDeriv_eq_lieDeriv_timeField, lieDeriv_eq_interiorProduct_add, timeInterior_def,
    timeInterior_def]

/-- **Cartan's formula for the time field, on closed forms.** For a closed form `σ` on `ℝ × M`,
the exterior derivative of `ι_{∂_t} σ` is the time derivative `∂_t σ = L_{∂_t} σ`. -/
theorem mextDerivₗ_timeInterior {σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)}
    (hσ : σ.IsClosed) :
    mextDerivₗ (𝓘(ℝ, ℝ).prod I) k σ.timeInterior = σ.timeDeriv := by
  rw [timeDeriv_eq_timeInterior_mextDerivₗ_add, (isClosed_iff_mextDerivₗ_eq_zero σ).1 hσ,
    timeInterior_zero, zero_add]

/-- The time derivative of a smooth form on `ℝ × M` commutes with the exterior derivative:
`∂_t (dB) = d (∂_t B)`. -/
theorem timeDeriv_mextDerivₗ (B : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)) :
    (mextDerivₗ _ (k + 1) B).timeDeriv = mextDerivₗ _ (k + 1) B.timeDeriv := by
  rw [← mextDerivₗ_timeInterior (isClosed_mextDerivₗ B),
    timeDeriv_eq_timeInterior_mextDerivₗ_add B, map_add,
    (isClosed_iff_mextDerivₗ_eq_zero _).1 (isClosed_mextDerivₗ _), add_zero]

/-- For a closed form `σ` on `ℝ × M`, the slice at time `t` of the time derivative
`L_{∂_t} σ` is the exterior derivative of the slice of `ι_{∂_t} σ`:
`ι_t^* L_{∂_t} σ = d (ι_t^* ι_{∂_t} σ)`. -/
theorem mpullback_prodMk_mlieDerivForm_eq_mextDeriv_timeInterior
    {σ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F (k + 1)} (hσ : σ.IsClosed) (t : ℝ) :
    TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) σ.val) =
      mextDeriv (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        σ.timeInterior).val := by
  have h := congrArg Subtype.val (congrArg (mpullback (Prod.mk t)
    (contMDiff_const.prodMk contMDiff_id)) (mextDerivₗ_timeInterior hσ).symm)
  simpa [← mextDerivₗ_mpullback] using h

/-- **Cartan's formula for the slices of the time derivative of a one-form.** For a smooth
one-form `Λ` on `ℝ × M`, the slice at time `t` of `∂_t Λ = L_{∂_t} Λ` takes on a vector `u`
tangent to `M` at `x` the value `dΛ (∂_t, (0, u)) + df (0, u)` at `(t, x)`, where `f = Λ (∂_t)`
is the contraction of `Λ` with the time field. -/
theorem mpullback_prodMk_timeDeriv_apply_one
    (Λ : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F 1) (t : ℝ) (x : M) (u : TangentSpace I x) :
    (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) Λ.timeDeriv).val x ![u] =
      (mextDerivₗ _ 1 Λ).val (t, x) ![((1 : ℝ), (0 : E)), ((0 : ℝ), u)] +
        mvfderiv (𝓘(ℝ, ℝ).prod I) (fun p ↦ Λ.val p ![((1 : ℝ), (0 : E))]) (t, x)
          ((0 : ℝ), u) := by
  rw [mpullback_prodMk_apply, coe_timeDeriv, mextDerivₗ_apply,
    show (fun i ↦ (((0 : ℝ), ![u] i) : TangentSpace (𝓘(ℝ, ℝ).prod I) (t, x))) = ![((0 : ℝ), u)]
      from funext (Fin.forall_fin_one.2 rfl)]
  exact mlieDerivForm_apply_eq_mextDeriv_add (fun _ ↦ rfl) (Λ.mdifferentiableAt _)
    (SymplecticGeometry.contMDiff_timeField.mdifferentiableAt (by simp)) _

end Cartan

/-! ### Time derivatives of pullbacks along `c × f` -/

variable [IsManifold I 2 M] [IsManifold J 2 N] [I.Boundaryless] [J.Boundaryless]

/-- The time derivative of a family reparametrized in time: for a smooth `c : ℝ → ℝ`, the slice at
time `t` of `∂_t ((c × f)^* α)` is `c'(t)` times the pullback along `f` of the slice of `∂_t α` at
time `c t`. -/
theorem mpullback_prodMk_timeDeriv_mpullback_prodMap' {c : ℝ → ℝ}
    (hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ c) (f : M → N) (hf : ContMDiff I J ∞ f)
    (α : SmoothForm (𝓘(ℝ, ℝ).prod J) (ℝ × N) F k) (t : ℝ) :
    mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (mpullback (Prod.map c f) (hc.prodMap hf) α).timeDeriv =
      deriv c t • mpullback f hf
        (mpullback (Prod.mk (c t)) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv) := by
  apply Subtype.ext
  funext x
  -- Both sides at `x` are the velocity at `t` of `u ↦ (f^* α_{c(u)})ₓ`.
  have h₁ := hasDerivAt_mpullback_prodMk_timeDeriv
    (mpullback (Prod.map c f) (hc.prodMap hf) α) t x
  have h₃ : HasDerivAt
      (fun u ↦ @id (E' [⋀^Fin k]→L[ℝ] F)
        ((mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val (f x)))
      (@id (E' [⋀^Fin k]→L[ℝ] F)
        ((mpullback (Prod.mk (c t)) (contMDiff_const.prodMk contMDiff_id)
          α.timeDeriv).val (f x))) (c t) :=
    α.hasDerivAt_mpullback_prodMk_timeDeriv (c t) (f x)
  have hct : HasDerivAt c (deriv c t) t :=
    ((contMDiff_iff_contDiff.1 hc).differentiable (by simp) t).hasDerivAt
  have h₂ := ((ContinuousAlternatingMap.compContinuousLinearMapCLM
    (mfderiv I J f x : E →L[ℝ] E') :
      (E' [⋀^Fin k]→L[ℝ] F) →L[ℝ] E [⋀^Fin k]→L[ℝ] F)).hasFDerivAt.comp_hasDerivAt t
        (h₃.scomp t hct)
  have hx (γ : SmoothForm J N F k) : (mpullback f hf γ).val x =
      ContinuousAlternatingMap.compContinuousLinearMapCLM (ι := Fin k) (F := F)
        (mfderiv I J f x : E →L[ℝ] E') (γ.val (f x)) := by
    rw [coe_mpullback, TauCeti.mpullback_apply_eq_compContinuousLinearMapCLM]
  have hs (u : ℝ) := congrArg (fun γ ↦ γ.val x) (mpullback_prodMk_mpullback_prodMap' hc f hf α u)
  simp only [hs, hx, SmoothBundleForm.smul_apply] at h₁ h₂ ⊢
  refine h₁.unique ?_
  convert h₂ using 1
  · rw [map_smul, ContinuousAlternatingMap.compContinuousLinearMapCLM_apply]
    -- The two functions differ only by `Function.comp` and `id`, which unfold.
    exact Iff.rfl

/-- If every slice of a form `α` on `ℝ × M` vanishes at `x`, then so does every slice of its time
derivative `∂_t α`. -/
theorem mpullback_prodMk_timeDeriv_apply_eq_zero {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k}
    {x : M} (h : ∀ u : ℝ,
      (mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val x = 0) (t : ℝ) :
    (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id) α.timeDeriv).val x = 0 := by
  -- The slice of `∂_t α` at `x` is the velocity of the constant function `0`.
  have h' := α.hasDerivAt_mpullback_prodMk_timeDeriv t x
  simp only [h] at h'
  exact h'.unique (hasDerivAt_const t 0)

end TauCeti.SmoothForm

/-! ### Time derivatives of segments -/

namespace TauCeti.SmoothForm

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- The slices of the time derivative of the segment `α₀ + c(t) (α₁ - α₀)`
(`TauCeti.SmoothForm.lineMapFamily`), as rough forms: the pullback along `x ↦ (t, x)` of the Lie
derivative along `∂_t = (1, 0)` is the underlying form of `c'(t) (α₁ - α₀)`. -/
@[simp]
theorem mpullback_prodMk_mlieDerivForm_lineMapFamily (α₀ α₁ : SmoothForm I M F k) {c : ℝ → ℝ}
    (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) (lineMapFamily α₀ α₁ hc).val) =
      (deriv c t • (α₁ - α₀)).val := by
  rw [← coe_timeDeriv]
  exact (mpullback_eq_iff _).1 (mpullback_prodMk_timeDeriv_lineMapFamily α₀ α₁ hc t)

/-- **A primitive of the velocity of a segment.** If `dβ = α₁ - α₀`, then at every time `t` the
slice of the time derivative of the segment `α₀ + c(t) (α₁ - α₀)`
(`TauCeti.SmoothForm.lineMapFamily`) is the exterior derivative of the slice at `t` of
`TauCeti.SmoothForm.lineMapFamily 0 β` for the function `c'`, which is `c'(t) β`. -/
theorem mpullback_prodMk_mlieDerivForm_lineMapFamily_eq_mextDeriv
    {α₀ α₁ : SmoothForm I M F (k + 1)} {β : SmoothForm I M F k}
    (hβ : mextDeriv β.val = (α₁ - α₀).val) {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    TauCeti.mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t)
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) (lineMapFamily α₀ α₁ hc).val) =
      mextDeriv (mpullback (Prod.mk t) (contMDiff_const.prodMk contMDiff_id)
        (lineMapFamily 0 β (contDiff_infty_iff_deriv.1 hc).2)).val := by
  rw [mpullback_prodMk_mlieDerivForm_lineMapFamily, mpullback_prodMk_lineMapFamily, zero_add,
    sub_zero, smul_toRoughForm, smul_toRoughForm, mextDeriv_smul, hβ]

end TauCeti.SmoothForm

/-! ### Restriction to an open set of times -/

namespace TauCeti

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M] [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}

/-- **Time derivatives of a restricted family.** For an open set `J` of times, the restriction
`(val × id)^* β` of a smooth form `β` on `ℝ × M` to `J × M` has, at each time `t ∈ J`, the time
derivative of `β`: `ι_t^* L_{∂_t} ((val × id)^* β) = ι_t^* L_{∂_t} β`. -/
theorem mpullback_prodMk_mlieDerivForm_mpullback_prodMap_subtypeVal
    {J : TopologicalSpace.Opens ℝ} (β : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × M) F k) (t : J) :
    mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk t) (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E)))
        (SmoothForm.mpullback (Prod.map Subtype.val id)
          (contMDiff_subtypeVal.prodMap contMDiff_id) β).val) =
      mpullback I (𝓘(ℝ, ℝ).prod I) (Prod.mk (t : ℝ))
        (mlieDerivForm (fun _ ↦ ((1 : ℝ), (0 : E))) β.val) := by
  funext x
  -- Read the times of `J` through a map `g : ℝ → J` which is the identity near `t`.
  obtain ⟨g, hg, hgid⟩ := J.exists_contMDiff_eventuallyEq_id (convex_singleton (t : ℝ))
    isCompact_singleton (singleton_nonempty _) (singleton_subset_iff.mpr t.property)
  have hu := hgid _ rfl
  have hgt : g t = t := Subtype.ext hu.self_of_nhds
  have h := hasDerivAt_mpullback_prodMk_comp (hg.of_le (by simp)) hu x
    ((SmoothForm.mpullback (Prod.map Subtype.val id)
      (contMDiff_subtypeVal.prodMap contMDiff_id) β).mdifferentiableAt _)
  rw [hgt] at h
  refine h.unique ((hasDerivAt_mpullback_prodMk (t : ℝ) x
    (β.mdifferentiableAt _)).congr_of_eventuallyEq ?_)
  -- Near `t`, the slices of the restriction at the times `g v` are the slices of `β` at `v`.
  filter_upwards [hu] with v hv
  have hs := congrArg (fun γ ↦ γ.val x)
    (SmoothForm.mpullback_prodMk_mpullback_prodMap_id β contMDiff_subtypeVal (g v))
  simp only [SmoothForm.coe_mpullback, hv, id] at hs
  rw [SmoothForm.coe_mpullback]
  -- `hs` reads the forms in the tangent spaces of `M`, the goal in the model `E`.
  exact hs

end TauCeti

end
