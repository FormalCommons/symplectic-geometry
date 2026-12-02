/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Pseudoconvex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import SymplecticGeometry.Analysis.Calculus.FDeriv.Comp
import SymplecticGeometry.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Complex.LeviForm.ScalarComp
import SymplecticGeometry.Analysis.Normed.Module.RCLike.Extend
import SymplecticGeometry.Analysis.RCLike.Extend

/-!
# Positivity of the Levi form on the complex tangencies of a level

For a real function `f` on a complex normed space `V` and a point `x`, the complex tangencies of
the level of `f` through `x` are the vectors `v` with `df_x v = 0` and `df_x (i v) = 0`. The
predicate `SymplecticGeometry.IsLeviPosLevelAt f x` says that the real part of the Levi form
`TauCeti.leviForm f x` is positive on each nonzero such `v`. Where `df_x ≠ 0` and `f` is `C²`,
this is the strict `i`-convexity of that level at `x`, read through the defining function `f`.

* `SymplecticGeometry.IsLeviPosLevelAt.congr_of_eventuallyEq`: it depends only on the germ of
  `f` at `x`, by Tau Ceti's `TauCeti.leviForm_congr_of_eventuallyEq`;
* `SymplecticGeometry.isLeviPosLevelAt_add_const_iff`,
  `SymplecticGeometry.isLeviPosLevelAt_const_add_iff`: it does not change when a constant is
  added to `f`;
* `SymplecticGeometry.IsLeviPosLevelMarginAt ε f x`: a margin `ε` for that positivity which sees
  only the level of `f` through `x`, measured against a bound `A` of `df_x` and of `D²f(x)` on
  the kernel of `df_x`. A positive margin gives `IsLeviPosLevelAt`
  (`SymplecticGeometry.IsLeviPosLevelMarginAt.isLeviPosLevelAt`), and a margin against
  `max ‖D²f(x)‖ ‖df_x‖` gives one
  (`SymplecticGeometry.IsLeviPosLevelAt.isLeviPosLevelMarginAt`); it decreases with `ε`
  (`SymplecticGeometry.IsLeviPosLevelMarginAt.mono`), depends only on the germ of `f` at `x`,
  and does not change when a constant is added or subtracted;
* `SymplecticGeometry.IsLeviPosLevelMarginAt.of_fderiv_eq_smul`: the margin passes to `g` with
  `dg_x = c • df_x`, `c > 0`, when `D²g(x)` and the Levi diagonal of `g` are `c` times those of
  `f` along the level;
* `SymplecticGeometry.IsLeviPosLevelMarginAt.comp`,
  `SymplecticGeometry.IsLeviPosLevelMarginAt.mul_of_eq_zero`: through it, the margin passes from
  `u` to `h ∘ u` with `h' > 0`, by `SymplecticGeometry.fderiv_scalar_comp`,
  Tau Ceti's `TauCeti.fderiv_fderiv_scalar_comp_apply` and the library's
  `TauCeti.re_leviForm_scalar_comp_apply_self`,
  and to `a * u` with `a > 0` at a zero of `u`, by Tau Ceti's product rule
  `TauCeti.fderiv_fderiv_mul_apply` and `TauCeti.re_leviForm_apply`;
* `SymplecticGeometry.IsLeviPosLevelMarginAt.exists_isLeviPosLevelAt_exp_mul_sub`: for `f` `C²` at
  `x` and `0 < ε`, a margin `ε` of the level becomes a margin `ε / 9` against
  `max ‖D²q(x)‖ ‖dq_x‖` for the defining function `q y = exp (β (y - x)) (f y - f x)` of the same
  level, for a suitable real functional `β`, with `dq_x = df_x`;
* `TauCeti.IsStrictlyPlurisubharmonicAt.isLeviPosLevelAt`: a strictly plurisubharmonic function
  has it;
* `TauCeti.exists_re_leviForm_sub_le_of_abs_fderiv_I_smul_le`: a vector `v` with `df_x v = 0`
  and `df_x (i v)` small is close to a complex tangency `v₀`, whose Levi diagonal exceeds that of
  `v` by at most a multiple of `‖D²f(x)‖ ‖v‖²`. The vector `v₀` is `v` minus a complex multiple
  of a vector at which the `ℂ`-linear extension of `df_x` is `1`
  (`StrongDual.exists_extendRCLike_apply_eq_zero_norm_sub_le`).

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2, on the Levi form of a hypersurface, and §4.7, on its positivity with a margin.
-/

public section

namespace SymplecticGeometry

open Filter Topology TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f g : V → ℝ} {x : V}

/-- The Levi form of `f : V → ℝ` at `x` is **positive on the complex tangencies of the level** of
`f` through `x`: its real part is positive on each nonzero `v` with `df_x v = 0` and
`df_x (i v) = 0`. -/
def IsLeviPosLevelAt (f : V → ℝ) (x : V) : Prop :=
  ∀ v : V, v ≠ 0 → fderiv ℝ f x v = 0 → fderiv ℝ f x (Complex.I • v) = 0 →
    0 < (leviForm f x v v).re

theorem isLeviPosLevelAt_iff :
    IsLeviPosLevelAt f x ↔ ∀ v : V, v ≠ 0 → fderiv ℝ f x v = 0 →
      fderiv ℝ f x (Complex.I • v) = 0 → 0 < (leviForm f x v v).re :=
  Iff.rfl

/-- Positivity of the Levi form on the complex tangencies of the level through `x` passes to a
function that agrees with `f` near `x`. -/
theorem IsLeviPosLevelAt.congr_of_eventuallyEq (hf : IsLeviPosLevelAt f x) (h : g =ᶠ[𝓝 x] f) :
    IsLeviPosLevelAt g x := by
  rw [isLeviPosLevelAt_iff, h.fderiv_eq, leviForm_congr_of_eventuallyEq h]
  exact hf

/-- Adding a constant on the right does not change whether the Levi form is positive on the
complex tangencies of the level. -/
@[simp]
theorem isLeviPosLevelAt_add_const_iff (c : ℝ) :
    IsLeviPosLevelAt (fun y ↦ f y + c) x ↔ IsLeviPosLevelAt f x := by
  simp only [isLeviPosLevelAt_iff, fderiv_add_const, leviForm_add_const]

/-- Adding a constant on the left does not change whether the Levi form is positive on the
complex tangencies of the level. -/
@[simp]
theorem isLeviPosLevelAt_const_add_iff (c : ℝ) :
    IsLeviPosLevelAt (fun y ↦ c + f y) x ↔ IsLeviPosLevelAt f x := by
  simp only [isLeviPosLevelAt_iff, fderiv_const_add, leviForm_const_add]

/-- **A margin for the Levi form on the level of `f` through `x`.** With `ℓ = df_x`,
`IsLeviPosLevelMarginAt ε f x` says that some `A > 0` bounds `‖ℓ‖`, bounds `|D²f(x) y z|` by
`A ‖y‖ ‖z‖` for `y`, `z` in the kernel of `ℓ`, and has `ε A ‖v‖² ≤ Re L_f(x)(v, v)` for every
complex tangency `v` (`ℓ v = 0` and `ℓ (i v) = 0`). Unlike a margin measured against
`max ‖D²f(x)‖ ‖df_x‖`, the second derivative is only bounded along the level, so the margin does
not see how the levels of `f` are spaced. The predicate does not ask `ℓ ≠ 0`. -/
def IsLeviPosLevelMarginAt (ε : ℝ) (f : V → ℝ) (x : V) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ‖fderiv ℝ f x‖ ≤ A ∧
    (∀ y z : V, fderiv ℝ f x y = 0 → fderiv ℝ f x z = 0 →
      |fderiv ℝ (fderiv ℝ f) x y z| ≤ A * ‖y‖ * ‖z‖) ∧
    ∀ v : V, fderiv ℝ f x v = 0 → fderiv ℝ f x (Complex.I • v) = 0 →
      ε * A * ‖v‖ ^ 2 ≤ (leviForm f x v v).re

theorem isLeviPosLevelMarginAt_iff {ε : ℝ} :
    IsLeviPosLevelMarginAt ε f x ↔ ∃ A : ℝ, 0 < A ∧ ‖fderiv ℝ f x‖ ≤ A ∧
      (∀ y z : V, fderiv ℝ f x y = 0 → fderiv ℝ f x z = 0 →
        |fderiv ℝ (fderiv ℝ f) x y z| ≤ A * ‖y‖ * ‖z‖) ∧
      ∀ v : V, fderiv ℝ f x v = 0 → fderiv ℝ f x (Complex.I • v) = 0 →
        ε * A * ‖v‖ ^ 2 ≤ (leviForm f x v v).re :=
  Iff.rfl

/-- A positive margin makes the Levi form positive on the complex tangencies of the level. -/
theorem IsLeviPosLevelMarginAt.isLeviPosLevelAt {ε : ℝ} (hf : IsLeviPosLevelMarginAt ε f x)
    (hε : 0 < ε) : IsLeviPosLevelAt f x := by
  obtain ⟨A, hA, -, -, hL⟩ := hf
  exact fun v hv h₁ h₂ ↦ (by positivity : 0 < ε * A * ‖v‖ ^ 2).trans_le (hL v h₁ h₂)

/-- A margin of the level gives every smaller margin. -/
theorem IsLeviPosLevelMarginAt.mono {ε ε' : ℝ} (hf : IsLeviPosLevelMarginAt ε f x)
    (h : ε' ≤ ε) : IsLeviPosLevelMarginAt ε' f x := by
  obtain ⟨A, hA, hℓ, hD, hL⟩ := hf
  refine ⟨A, hA, hℓ, hD, fun v h₁ h₂ ↦ le_trans ?_ (hL v h₁ h₂)⟩
  gcongr

/-- A margin of the level through `x` passes to a function that agrees with `f` near `x`. -/
theorem IsLeviPosLevelMarginAt.congr_of_eventuallyEq {ε : ℝ} (hf : IsLeviPosLevelMarginAt ε f x)
    (h : g =ᶠ[𝓝 x] f) : IsLeviPosLevelMarginAt ε g x := by
  rw [isLeviPosLevelMarginAt_iff, h.fderiv_eq, h.fderiv.fderiv_eq,
    leviForm_congr_of_eventuallyEq h]
  exact hf

/-- Adding a constant on the right does not change the margins of the level. -/
@[simp]
theorem isLeviPosLevelMarginAt_add_const_iff {ε : ℝ} (c : ℝ) :
    IsLeviPosLevelMarginAt ε (fun y ↦ f y + c) x ↔ IsLeviPosLevelMarginAt ε f x := by
  have h : fderiv ℝ (fun y ↦ f y + c) = fderiv ℝ f := funext fun _ ↦ fderiv_add_const c
  simp only [isLeviPosLevelMarginAt_iff, h, leviForm_add_const]

/-- Adding a constant on the left does not change the margins of the level. -/
@[simp]
theorem isLeviPosLevelMarginAt_const_add_iff {ε : ℝ} (c : ℝ) :
    IsLeviPosLevelMarginAt ε (fun y ↦ c + f y) x ↔ IsLeviPosLevelMarginAt ε f x := by
  have h : fderiv ℝ (fun y ↦ c + f y) = fderiv ℝ f := funext fun _ ↦ fderiv_const_add c
  simp only [isLeviPosLevelMarginAt_iff, h, leviForm_const_add]

/-- Subtracting a constant does not change the margins of the level. -/
@[simp]
theorem isLeviPosLevelMarginAt_sub_const_iff {ε : ℝ} (c : ℝ) :
    IsLeviPosLevelMarginAt ε (fun y ↦ f y - c) x ↔ IsLeviPosLevelMarginAt ε f x := by
  simp only [sub_eq_add_neg, isLeviPosLevelMarginAt_add_const_iff]

/-- **A margin against the full derivatives gives a margin of the level.** If the Levi form of
`f` is positive on the complex tangencies of its level through `x`, and its real part is at least
`ε max ‖D²f(x)‖ ‖df_x‖ ‖v‖²` on each of them, then `IsLeviPosLevelMarginAt ε f x`. Where
that maximum vanishes, so does the Levi form, and the positivity forces `V` to be trivial;
there `A = 1` serves. -/
theorem IsLeviPosLevelAt.isLeviPosLevelMarginAt {ε : ℝ} (hf : IsLeviPosLevelAt f x)
    (h : ∀ v : V, fderiv ℝ f x v = 0 → fderiv ℝ f x (Complex.I • v) = 0 →
      ε * max ‖fderiv ℝ (fderiv ℝ f) x‖ ‖fderiv ℝ f x‖ * ‖v‖ ^ 2 ≤ (leviForm f x v v).re) :
    IsLeviPosLevelMarginAt ε f x := by
  set M := max ‖fderiv ℝ (fderiv ℝ f) x‖ ‖fderiv ℝ f x‖
  rcases (by positivity : 0 ≤ M).lt_or_eq with hM | hM
  · refine ⟨M, hM, le_max_right _ _, fun y z _ _ ↦ ?_, h⟩
    rw [← Real.norm_eq_abs]
    exact ((fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ y z).trans (by gcongr; exact le_max_left _ _)
  · have hD : ‖fderiv ℝ (fderiv ℝ f) x‖ = 0 :=
      le_antisymm (hM ▸ le_max_left _ _) (by positivity)
    have hℓ : ‖fderiv ℝ f x‖ = 0 := le_antisymm (hM ▸ le_max_right _ _) (by positivity)
    -- With `D²f(x) = 0` the Levi diagonal vanishes, so every complex tangency is zero.
    have hL (v : V) : (leviForm f x v v).re = 0 := by
      simpa [hD] using abs_re_leviForm_apply_self_sub_apply_self_le f x v 0
    refine ⟨1, one_pos, hℓ.le.trans zero_le_one, fun y z _ _ ↦ ?_, fun v h₁ h₂ ↦ ?_⟩
    · rw [← Real.norm_eq_abs]
      refine ((fderiv ℝ (fderiv ℝ f) x).le_opNorm₂ y z).trans ?_
      rw [hD, zero_mul, zero_mul]
      positivity
    · by_cases hv : v = 0
      · simp [hv]
      · exact absurd (hf v hv h₁ h₂) (by rw [hL]; exact lt_irrefl 0)

/-- **A rescaled derivative keeps the margin of the level.** Let `c > 0` and
`dg_x = c • df_x`, so that `g` and `f` have the same kernel and the same complex tangencies at
`x`. If `D²g(x) = c D²f(x)` on the kernel of `df_x` and `Re L_g(x)(v, v) = c Re L_f(x)(v, v)` on
the complex tangencies of `f`, then a margin `ε` of the level of `f` through `x` is one of the
level of `g`, with the bound `A` replaced by `c A`. -/
theorem IsLeviPosLevelMarginAt.of_fderiv_eq_smul {ε c : ℝ} (hf : IsLeviPosLevelMarginAt ε f x)
    (hc : 0 < c) (hd : fderiv ℝ g x = c • fderiv ℝ f x)
    (hD : ∀ y z : V, fderiv ℝ f x y = 0 → fderiv ℝ f x z = 0 →
      fderiv ℝ (fderiv ℝ g) x y z = c * fderiv ℝ (fderiv ℝ f) x y z)
    (hL : ∀ v : V, fderiv ℝ f x v = 0 → fderiv ℝ f x (Complex.I • v) = 0 →
      (leviForm g x v v).re = c * (leviForm f x v v).re) :
    IsLeviPosLevelMarginAt ε g x := by
  obtain ⟨A, hA, hℓ, hDf, hLf⟩ := hf
  have hker (y : V) : fderiv ℝ g x y = 0 ↔ fderiv ℝ f x y = 0 := by
    simp [hd, hc.ne']
  refine ⟨c * A, by positivity, ?_, fun y z hy hz ↦ ?_, fun v h₁ h₂ ↦ ?_⟩
  · rw [hd, norm_smul, Real.norm_of_nonneg hc.le]
    gcongr
  · rw [hker] at hy hz
    rw [hD y z hy hz, abs_mul, abs_of_pos hc, mul_assoc c, mul_assoc c]
    gcongr
    simpa only [mul_assoc] using hDf y z hy hz
  · rw [hker] at h₁ h₂
    rw [hL v h₁ h₂]
    calc ε * (c * A) * ‖v‖ ^ 2 = c * (ε * A * ‖v‖ ^ 2) := by ring
      _ ≤ c * (leviForm f x v v).re := by gcongr; exact hLf v h₁ h₂

/-- **Reparametrizing the values keeps the margin of the level.** If `u` is `C²` at `p` and
`h : ℝ → ℝ` is `C²` at `u p` with `0 < h'(u p)`, then a margin `ε` of the level of `u` through
`p` is one of the level of `h ∘ u`, with the bound `A` replaced by `h'(u p) A`. -/
theorem IsLeviPosLevelMarginAt.comp {ε : ℝ} {u : V → ℝ} {p : V} {h : ℝ → ℝ}
    (hf : IsLeviPosLevelMarginAt ε u p) (hu : ContDiffAt ℝ 2 u p) (hh : ContDiffAt ℝ 2 h (u p))
    (hpos : 0 < deriv h (u p)) : IsLeviPosLevelMarginAt ε (h ∘ u) p := by
  refine hf.of_fderiv_eq_smul hpos ?_ (fun y z hy hz ↦ ?_) (fun v h₁ h₂ ↦ ?_)
  · rw [fderiv_scalar_comp (hh.differentiableAt two_ne_zero) (hu.differentiableAt two_ne_zero)]
    ext y
    simp [mul_comm]
  · simp [fderiv_fderiv_scalar_comp_apply hh hu, hy, hz, mul_comm]
  · simp [re_leviForm_scalar_comp_apply_self hh hu, h₁, h₂]

/-- **A positive factor keeps the margin of the level through a zero.** If `u` and `a` are `C²`
at `p`, `u p = 0` and `0 < a p`, then a margin `ε` of the level of `u` through `p` is one of the
level of `a * u`, with the bound `A` replaced by `a p A`. Near `p`, the level of `a * u` through
`p` is then the zero set of `u`, the level of `u` through `p`. Where `u p ≠ 0` the level of
`a * u` through `p` is another hypersurface, and `d(a * u)_p` has the term `u p da_p`, so the
hypothesis `u p = 0` cannot be dropped. -/
theorem IsLeviPosLevelMarginAt.mul_of_eq_zero {ε : ℝ} {u a : V → ℝ} {p : V}
    (hf : IsLeviPosLevelMarginAt ε u p) (hu : ContDiffAt ℝ 2 u p) (ha : ContDiffAt ℝ 2 a p)
    (hu₀ : u p = 0) (hpos : 0 < a p) : IsLeviPosLevelMarginAt ε (a * u) p := by
  refine hf.of_fderiv_eq_smul hpos ?_ (fun y z hy hz ↦ ?_) (fun v h₁ h₂ ↦ ?_)
  · rw [fderiv_mul (ha.differentiableAt two_ne_zero) (hu.differentiableAt two_ne_zero), hu₀,
      zero_smul, add_zero]
  · simp [fderiv_fderiv_mul_apply ha hu, hu₀, hy, hz]
  · simp [re_leviForm_apply, fderiv_fderiv_mul_apply ha hu, hu₀, h₁, h₂]
    ring

/-- **A margin of the level, normalized at `x`.** Let `f` be `C²` at `x` with a positive margin
`ε` of its level through `x`, and `ℓ = df_x`. Then for some real functional `β` the function
`q y = exp (β (y - x)) (f y - f x)`, whose zero set is the level of `f` through `x`, has
`dq_x = ℓ`, positive Levi form on the complex tangencies of that level, and the real part of its
Levi diagonal at least `ε / 9 · max ‖D²q(x)‖ ‖dq_x‖ ‖v‖²` on each of them. -/
theorem IsLeviPosLevelMarginAt.exists_isLeviPosLevelAt_exp_mul_sub {ε : ℝ}
    (hf : IsLeviPosLevelMarginAt ε f x) (hf₂ : ContDiffAt ℝ 2 f x) (hε : 0 < ε) :
    ∃ β : V →L[ℝ] ℝ,
      fderiv ℝ (fun y ↦ Real.exp (β (y - x)) * (f y - f x)) x = fderiv ℝ f x ∧
      IsLeviPosLevelAt (fun y ↦ Real.exp (β (y - x)) * (f y - f x)) x ∧
      ∀ v : V, fderiv ℝ f x v = 0 → fderiv ℝ f x (Complex.I • v) = 0 →
        ε / 9 * max ‖fderiv ℝ (fderiv ℝ fun y ↦ Real.exp (β (y - x)) * (f y - f x)) x‖
          ‖fderiv ℝ (fun y ↦ Real.exp (β (y - x)) * (f y - f x)) x‖ * ‖v‖ ^ 2 ≤
          (leviForm (fun y ↦ Real.exp (β (y - x)) * (f y - f x)) x v v).re := by
  obtain ⟨A, hA, hℓA, hDA, hLA⟩ := hf
  set ℓ := fderiv ℝ f x
  set D := fderiv ℝ (fderiv ℝ f) x
  -- A vector `n` along which `v ↦ v - ℓ v • n` projects onto the kernel of `ℓ`.
  obtain ⟨n, hPℓ, hP⟩ := ContinuousLinearMap.exists_apply_sub_smul_eq_zero_norm_le ℓ
  set β : V →L[ℝ] ℝ := -(D n) + (D n n / 2) • ℓ
  set e : V → ℝ := fun y ↦ Real.exp (β (y - x))
  set g : V → ℝ := fun y ↦ f y - f x
  have hq : (fun y ↦ Real.exp (β (y - x)) * (f y - f x)) = e * g := rfl
  have he₂ : ContDiffAt ℝ 2 e x := by fun_prop
  have hg₂ : ContDiffAt ℝ 2 g x := hf₂.sub contDiffAt_const
  have hex : e x = 1 := by simp [e]
  have hgx : g x = 0 := by simp [g]
  have hDg : fderiv ℝ g = fderiv ℝ f := funext fun _ ↦ fderiv_sub_const _
  have hDe : fderiv ℝ e x = β := by
    have := (HasFDerivAt.exp (β.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x))).fderiv
    exact this.trans (by simp)
  have hd₁ : fderiv ℝ (e * g) x = ℓ := by
    rw [fderiv_mul (he₂.differentiableAt two_ne_zero) (hg₂.differentiableAt two_ne_zero), hex,
      hgx, hDg]
    simp [ℓ]
  -- The second derivative of `q` is that of `f` read through the projection.
  have hd₂ (v w : V) :
      fderiv ℝ (fderiv ℝ (e * g)) x v w = D (v - ℓ v • n) (w - ℓ w • n) := by
    have hsymm : IsSymmSndFDerivAt ℝ f x := hf₂.isSymmSndFDerivAt (by simp)
    have h₁ : D n v = D v n := hsymm n v
    have h₂ : D n w = D w n := hsymm n w
    rw [fderiv_fderiv_mul_apply he₂ hg₂, hex, hgx, hDg, hDe]
    simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul, β, add_apply, neg_apply]
    rw [h₁, h₂]
    ring
  have hD₂ : ‖fderiv ℝ (fderiv ℝ (e * g)) x‖ ≤ 9 * A := by
    refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun v w ↦ ?_
    rw [hd₂, Real.norm_eq_abs]
    calc |D (v - ℓ v • n) (w - ℓ w • n)| ≤ A * ‖v - ℓ v • n‖ * ‖w - ℓ w • n‖ :=
          hDA _ _ (hPℓ v) (hPℓ w)
      _ ≤ A * (3 * ‖v‖) * (3 * ‖w‖) := by gcongr <;> exact hP _
      _ = 9 * A * ‖v‖ * ‖w‖ := by ring
  -- On a complex tangency the Levi forms of `q` and `f` agree.
  have hL (v : V) (h₁ : ℓ v = 0) (h₂ : ℓ (Complex.I • v) = 0) :
      leviForm (e * g) x v v = leviForm f x v v := by
    have h₀ : (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x)) v = 0 := by
      rw [StrongDual.extendRCLike_apply_eq_zero_iff, RCLike.I_to_complex, hDg]
      exact ⟨h₁, h₂⟩
    have hLg : leviForm g x = leviForm f x := by
      simp [g, sub_eq_add_neg]
    rw [leviForm_mul_apply he₂ hg₂, h₀, hex, hgx, hLg]
    simp
  refine ⟨β, hq ▸ hd₁, ?_, fun v h₁ h₂ ↦ ?_⟩
  · refine fun v hv h₁ h₂ ↦ ?_
    rw [hq, hd₁] at h₁ h₂
    rw [hq, hL v h₁ h₂]
    exact (by positivity : 0 < ε * A * ‖v‖ ^ 2).trans_le (hLA v h₁ h₂)
  · rw [hq, hd₁, hL v h₁ h₂]
    refine le_trans ?_ (hLA v h₁ h₂)
    have : max ‖fderiv ℝ (fderiv ℝ (e * g)) x‖ ‖ℓ‖ ≤ 9 * A :=
      max_le hD₂ (by linarith)
    calc ε / 9 * max ‖fderiv ℝ (fderiv ℝ (e * g)) x‖ ‖ℓ‖ * ‖v‖ ^ 2
        ≤ ε / 9 * (9 * A) * ‖v‖ ^ 2 := by gcongr
      _ = ε * A * ‖v‖ ^ 2 := by ring

/-- A strictly plurisubharmonic function has positive Levi form on the complex tangencies of its
level. -/
theorem _root_.TauCeti.IsStrictlyPlurisubharmonicAt.isLeviPosLevelAt
    (hf : IsStrictlyPlurisubharmonicAt f x) : IsLeviPosLevelAt f x :=
  isLeviPosLevelAt_iff.2 fun v hv _ _ ↦ isStrictlyPlurisubharmonicAt_iff.1 hf v hv

/-- **A complex tangency near an almost tangent vector.** Let `ℓ = df_x`, and let `v` be a vector
with `ℓ v = 0` and `|ℓ (i v)| ≤ ‖ℓ‖ ε ‖v‖`, where `4 ε ≤ 1`. Then some complex tangency `v₀` of
the level of `f` through `x` has `‖v‖ / 2 ≤ ‖v₀‖`, and the real part of the Levi diagonal of `f`
at `x` drops by at most `5 ε ‖D²f(x)‖ ‖v‖² / 2` from `v₀` to `v`. -/
theorem _root_.TauCeti.exists_re_leviForm_sub_le_of_abs_fderiv_I_smul_le {v : V} {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : 4 * ε ≤ 1) (hv : fderiv ℝ f x v = 0)
    (hIv : |fderiv ℝ f x (Complex.I • v)| ≤ ‖fderiv ℝ f x‖ * (ε * ‖v‖)) :
    ∃ v₀ : V, fderiv ℝ f x v₀ = 0 ∧ fderiv ℝ f x (Complex.I • v₀) = 0 ∧ ‖v‖ / 2 ≤ ‖v₀‖ ∧
      (leviForm f x v₀ v₀).re - 5 / 2 * ε * ‖fderiv ℝ (fderiv ℝ f) x‖ * ‖v‖ ^ 2 ≤
        (leviForm f x v v).re := by
  set ℓ := fderiv ℝ f x
  set n := ‖v‖
  have hn : 0 ≤ n := norm_nonneg v
  -- The `ℂ`-linear extension of `ℓ` is small at `v`, so `v` is near its kernel.
  have hlam : ‖(StrongDual.extendRCLike ℓ : StrongDual ℂ V) v‖ ≤ ‖ℓ‖ * (ε * n) := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [StrongDual.sq_norm_extendRCLike_apply, hv, RCLike.I_to_complex, zero_pow two_ne_zero,
      zero_add]
    exact sq_le_sq.2 (hIv.trans (le_abs_self _))
  obtain ⟨v₀, hv₀, hvv₀⟩ :=
    StrongDual.exists_extendRCLike_apply_eq_zero_norm_sub_le ℓ (by positivity) hlam
  rw [StrongDual.extendRCLike_apply_eq_zero_iff, RCLike.I_to_complex] at hv₀
  have h₁ := norm_sub_norm_le v (v - v₀)
  have h₂ := norm_sub_le v (v - v₀)
  rw [sub_sub_cancel] at h₁ h₂
  have hεn : 4 * ε * n ≤ n := by nlinarith
  refine ⟨v₀, hv₀.1, hv₀.2, by linarith, ?_⟩
  -- The move from `v₀` to `v`.
  have hmove := (abs_le.1 (abs_re_leviForm_apply_self_sub_apply_self_le f x v v₀)).1
  have h₃ : ‖fderiv ℝ (fderiv ℝ f) x‖ * (n + ‖v₀‖) * ‖v - v₀‖ ≤
      ‖fderiv ℝ (fderiv ℝ f) x‖ * (5 / 2 * n) * (2 * (ε * n)) := by
    gcongr
    linarith
  linarith

end SymplecticGeometry

end
