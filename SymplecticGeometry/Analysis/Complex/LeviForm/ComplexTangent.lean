/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.Pseudoconvex
import SymplecticGeometry.Analysis.Complex.LeviForm.Basic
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
* `SymplecticGeometry.IsLeviPosLevelMarginAt.comp`,
  `SymplecticGeometry.IsLeviPosLevelMarginAt.mul_of_eq_zero`: the margin passes from `u` to
  `h ∘ u` with `h' > 0`, and to `a * u` with `a > 0` at a zero of `u`, by Tau Ceti's chain and
  product rules `TauCeti.fderiv_fderiv_scalar_comp_apply`, `TauCeti.leviForm_scalar_comp_apply`,
  `TauCeti.fderiv_fderiv_mul_apply` and `TauCeti.leviForm_mul_apply`;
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

/-- **Reparametrizing the values keeps the margin of the level.** If `u` is `C²` at `p` and
`h : ℝ → ℝ` is `C²` at `u p` with `0 < h'(u p)`, then a margin `ε` of the level of `u` through
`p` is one of the level of `h ∘ u`, with the bound `A` replaced by `h'(u p) A`. -/
theorem IsLeviPosLevelMarginAt.comp {ε : ℝ} {u : V → ℝ} {p : V} {h : ℝ → ℝ}
    (hf : IsLeviPosLevelMarginAt ε u p) (hu : ContDiffAt ℝ 2 u p) (hh : ContDiffAt ℝ 2 h (u p))
    (hpos : 0 < deriv h (u p)) : IsLeviPosLevelMarginAt ε (h ∘ u) p := by
  obtain ⟨A, hA, hℓ, hD, hL⟩ := hf
  set c := deriv h (u p)
  have hd : fderiv ℝ (h ∘ u) p = c • fderiv ℝ u p :=
    ((hh.differentiableAt two_ne_zero).hasDerivAt.comp_hasFDerivAt p
      (hu.differentiableAt two_ne_zero).hasFDerivAt).fderiv
  have hker (y : V) : fderiv ℝ (h ∘ u) p y = 0 ↔ fderiv ℝ u p y = 0 := by
    simp [hd, hpos.ne']
  refine ⟨c * A, by positivity, ?_, fun y z hy hz ↦ ?_, fun v h₁ h₂ ↦ ?_⟩
  · rw [hd, norm_smul, Real.norm_of_nonneg hpos.le]
    gcongr
  · rw [hker] at hy hz
    rw [fderiv_fderiv_scalar_comp_apply hh hu, hy, hz, zero_mul, zero_smul, zero_add,
      smul_eq_mul, abs_mul, abs_of_pos hpos, mul_comm _ c, mul_assoc c, mul_assoc c]
    gcongr
    simpa only [mul_assoc] using hD y z hy hz
  · rw [hker] at h₁ h₂
    have h₀ : (StrongDual.extendRCLike (fderiv ℝ u p) : StrongDual ℂ V) v = 0 :=
      (StrongDual.extendRCLike_apply_eq_zero_iff _ v).2 ⟨h₁, h₂⟩
    rw [leviForm_scalar_comp_apply hh hu, h₀, mul_zero, mul_zero, mul_zero, add_zero,
      Complex.re_ofReal_mul]
    calc ε * (c * A) * ‖v‖ ^ 2 = c * (ε * A * ‖v‖ ^ 2) := by ring
      _ ≤ c * (leviForm u p v v).re := by gcongr; exact hL v h₁ h₂

/-- **A positive factor keeps the margin of the level through a zero.** If `u` and `a` are `C²`
at `p`, `u p = 0` and `0 < a p`, then a margin `ε` of the level of `u` through `p` is one of the
level of `a * u`, with the bound `A` replaced by `a p A`. Near `p`, the level of `a * u` through
`p` is then the zero set of `u`, the level of `u` through `p`. Where `u p ≠ 0` the level of
`a * u` through `p` is another hypersurface, and `d(a * u)_p` has the term `u p da_p`, so the
hypothesis `u p = 0` cannot be dropped. -/
theorem IsLeviPosLevelMarginAt.mul_of_eq_zero {ε : ℝ} {u a : V → ℝ} {p : V}
    (hf : IsLeviPosLevelMarginAt ε u p) (hu : ContDiffAt ℝ 2 u p) (ha : ContDiffAt ℝ 2 a p)
    (hu₀ : u p = 0) (hpos : 0 < a p) : IsLeviPosLevelMarginAt ε (a * u) p := by
  obtain ⟨A, hA, hℓ, hD, hL⟩ := hf
  have hd : fderiv ℝ (a * u) p = a p • fderiv ℝ u p := by
    rw [fderiv_mul (ha.differentiableAt two_ne_zero) (hu.differentiableAt two_ne_zero), hu₀,
      zero_smul, add_zero]
  have hker (y : V) : fderiv ℝ (a * u) p y = 0 ↔ fderiv ℝ u p y = 0 := by
    simp [hd, hpos.ne']
  refine ⟨a p * A, by positivity, ?_, fun y z hy hz ↦ ?_, fun v h₁ h₂ ↦ ?_⟩
  · rw [hd, norm_smul, Real.norm_of_nonneg hpos.le]
    gcongr
  · rw [hker] at hy hz
    rw [fderiv_fderiv_mul_apply ha hu, hu₀, hy, hz, zero_mul, add_zero, mul_zero, add_zero,
      zero_mul, add_zero, abs_mul, abs_of_pos hpos, mul_assoc (a p), mul_assoc (a p)]
    gcongr
    simpa only [mul_assoc] using hD y z hy hz
  · rw [hker] at h₁ h₂
    have h₀ : (StrongDual.extendRCLike (fderiv ℝ u p) : StrongDual ℂ V) v = 0 :=
      (StrongDual.extendRCLike_apply_eq_zero_iff _ v).2 ⟨h₁, h₂⟩
    simp only [leviForm_mul_apply ha hu, hu₀, h₀, map_zero, mul_zero, zero_mul, add_zero,
      Complex.ofReal_zero, Complex.re_ofReal_mul]
    calc ε * (a p * A) * ‖v‖ ^ 2 = a p * (ε * A * ‖v‖ ^ 2) := by ring
      _ ≤ a p * (leviForm u p v v).re := by gcongr; exact hL v h₁ h₂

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
