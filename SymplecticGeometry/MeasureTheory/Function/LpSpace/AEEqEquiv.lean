/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Identifying subspaces of `Lᵖ` and `L^q` that have the same functions

Let `f : M →ₗ[𝕜] Lp E p μ` and `g : N →ₗ[𝕜] Lp E q μ` be injective linear maps, possibly at two
different exponents. If every `f x` is almost everywhere equal to some `g y`, and every `g y` to
some `f x`, then `M` and `N` are linearly equivalent by the map sending `x` to the unique `y` with
`g y =ᵐ[μ] f x`.

Neither `Lp E p μ` nor `Lp E q μ` need contain the other, but both are submodules
(`MeasureTheory.Lp.LpSubmodule`) of the space `α →ₘ[μ] E` of classes of functions, so the images
of `f` and `g` there are equal submodules, and the equivalence is built from
`LinearEquiv.ofInjective` and `LinearEquiv.ofEq`.

## Main results

* `MeasureTheory.Lp.linearEquivOfAEEq`: the equivalence.
* `MeasureTheory.Lp.linearEquivOfAEEq_apply_eq_iff` and
  `MeasureTheory.Lp.linearEquivOfAEEq_symm_apply_eq_iff`: it sends `x` to `y`, and its inverse
  sends `y` to `x`, exactly when `g y` and `f x` are almost everywhere equal.
-/

public section

open scoped ENNReal

namespace MeasureTheory

namespace Lp

variable {α 𝕜 E M N : Type*} {m : MeasurableSpace α} {p q : ℝ≥0∞} {μ : Measure α}
  [NormedAddCommGroup E] [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
  [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N]
  {f : M →ₗ[𝕜] Lp E p μ} {g : N →ₗ[𝕜] Lp E q μ}

variable (𝕜 E p μ) in
/-- The inclusion of `Lp E p μ` into the space `α →ₘ[μ] E` of classes of functions, as a linear
map: the inclusion of the submodule `LpSubmodule 𝕜 E p μ`. -/
@[expose] noncomputable def toAEEqFunₗ : Lp E p μ →ₗ[𝕜] α →ₘ[μ] E :=
  (LpSubmodule 𝕜 E p μ).subtype

@[simp]
theorem toAEEqFunₗ_apply (u : Lp E p μ) : toAEEqFunₗ 𝕜 E p μ u = u :=
  rfl

theorem toAEEqFunₗ_injective : Function.Injective (toAEEqFunₗ 𝕜 E p μ) :=
  Subtype.val_injective

/-- The images of `f` and `g` in `α →ₘ[μ] E` are equal when each `f x` is almost everywhere equal
to some `g y` and each `g y` to some `f x`. -/
theorem range_toAEEqFunₗ_comp_eq
    (hfg : ∀ x, ∃ y, (g y : α → E) =ᵐ[μ] f x) (hgf : ∀ y, ∃ x, (f x : α → E) =ᵐ[μ] g y) :
    LinearMap.range (toAEEqFunₗ 𝕜 E p μ ∘ₗ f) = LinearMap.range (toAEEqFunₗ 𝕜 E q μ ∘ₗ g) := by
  ext u
  simp only [LinearMap.mem_range, LinearMap.comp_apply, toAEEqFunₗ_apply]
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := hfg x
    exact ⟨y, AEEqFun.ext hy⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hgf y
    exact ⟨x, AEEqFun.ext hx⟩

/-- Given injective linear maps `f : M →ₗ[𝕜] Lp E p μ` and `g : N →ₗ[𝕜] Lp E q μ` such that each
`f x` is almost everywhere equal to some `g y` and each `g y` to some `f x`, the linear equivalence
`M ≃ₗ[𝕜] N` that sends `x` to the unique `y` with `g y =ᵐ[μ] f x`
(`linearEquivOfAEEq_apply_eq_iff`). -/
noncomputable def linearEquivOfAEEq (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ x, ∃ y, (g y : α → E) =ᵐ[μ] f x) (hgf : ∀ y, ∃ x, (f x : α → E) =ᵐ[μ] g y) :
    M ≃ₗ[𝕜] N :=
  (LinearEquiv.ofInjective _ (((toAEEqFunₗ_injective (𝕜 := 𝕜)).comp hf :))).trans <|
    (LinearEquiv.ofEq _ _ (range_toAEEqFunₗ_comp_eq hfg hgf)).trans
      (LinearEquiv.ofInjective _ (((toAEEqFunₗ_injective (𝕜 := 𝕜)).comp hg :))).symm

variable (hf : Function.Injective f) (hg : Function.Injective g)
  (hfg : ∀ x, ∃ y, (g y : α → E) =ᵐ[μ] f x) (hgf : ∀ y, ∃ x, (f x : α → E) =ᵐ[μ] g y)

/-- `linearEquivOfAEEq` sends `x` to an element whose image under `g` is almost everywhere equal
to `f x`. -/
theorem coeFn_linearEquivOfAEEq (x : M) :
    (g (linearEquivOfAEEq hf hg hfg hgf x) : α → E) =ᵐ[μ] f x := by
  refine AEEqFun.ext_iff.1 ?_
  have h := LinearEquiv.ofInjective_symm_apply (f := toAEEqFunₗ 𝕜 E q μ ∘ₗ g)
    (h := ((toAEEqFunₗ_injective (𝕜 := 𝕜)).comp hg :))
    (LinearEquiv.ofEq _ _ (range_toAEEqFunₗ_comp_eq hfg hgf)
      (LinearEquiv.ofInjective _ (((toAEEqFunₗ_injective (𝕜 := 𝕜)).comp hf :)) x))
  rw [LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply] at h
  simpa only [linearEquivOfAEEq, LinearEquiv.trans_apply, LinearMap.comp_apply,
    toAEEqFunₗ_apply] using h

/-- `linearEquivOfAEEq` sends `x` to `y` exactly when `g y` is almost everywhere equal to
`f x`. -/
theorem linearEquivOfAEEq_apply_eq_iff {x : M} {y : N} :
    linearEquivOfAEEq hf hg hfg hgf x = y ↔ (g y : α → E) =ᵐ[μ] f x := by
  refine ⟨fun h ↦ h ▸ coeFn_linearEquivOfAEEq hf hg hfg hgf x, fun h ↦ hg (Lp.ext ?_)⟩
  exact (coeFn_linearEquivOfAEEq hf hg hfg hgf x).trans h.symm

/-- The inverse of `linearEquivOfAEEq` sends `y` to `x` exactly when `f x` is almost everywhere
equal to `g y`. -/
theorem linearEquivOfAEEq_symm_apply_eq_iff {x : M} {y : N} :
    (linearEquivOfAEEq hf hg hfg hgf).symm y = x ↔ (f x : α → E) =ᵐ[μ] g y := by
  rw [LinearEquiv.symm_apply_eq, eq_comm, linearEquivOfAEEq_apply_eq_iff]
  exact ⟨.symm, .symm⟩

/-- The inverse of `linearEquivOfAEEq` sends `y` to an element whose image under `f` is almost
everywhere equal to `g y`. -/
theorem coeFn_linearEquivOfAEEq_symm (y : N) :
    (f ((linearEquivOfAEEq hf hg hfg hgf).symm y) : α → E) =ᵐ[μ] g y :=
  (linearEquivOfAEEq_symm_apply_eq_iff hf hg hfg hgf).1 rfl

end Lp

end MeasureTheory
