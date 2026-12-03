/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.LeviForm
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import SymplecticGeometry.Analysis.SpecialFunctions.SmoothedMax.OrderIso

/-!
# Target normalization below a level

Let `φ` and `ψ` be functions on a complex manifold such that `ψ` agrees near every point of
`{φ ≤ β}` with `h ∘ φ`, for a function `h` of one real variable. Let `κ` be a function of one real
variable with `κ y = A * h y + c₀` for `y ≥ β'`, where `β' < β`. Then the function

  `ψ' x = if φ x ≤ β then κ (φ x) else A * ψ x + c₀`

is `κ ∘ φ` near every point of `{φ ≤ β}` and `A * ψ + c₀` near every point of `{φ > β}`. So it is
as smooth as `φ`, `ψ` and `κ`, equals `A * ψ + c₀` on `{φ > β'}`, and, if `κ` is convex with
positive slope and `A > 0`, it is strictly plurisubharmonic where `φ ≤ β` and `φ` is, and where
`φ > β` and `ψ` is. If moreover `κ` is the identity up to `α < β`, it equals `φ` on `{φ ≤ α}`.

For `h` convex on `[α, ∞)` with `h α < h β'`, such `κ`, `A` and `c₀` are given by
`ConvexOn.exists_contDiff_eq_id_eq_mul_add`. Applied to the function `ψ` that surrounds a
sublevel of `φ` and a disc attached to it, where `ψ = h ∘ φ` away from the disc, this replaces `ψ`
by a positive multiple of itself plus a constant, which is `φ` itself below the level `α`.

## Main declarations

* `SymplecticGeometry.eventuallyEq_ite_le_comp` and
  `SymplecticGeometry.eventuallyEq_ite_le_mul_add`: the germs of `ψ'` on the two sides.
* `SymplecticGeometry.contMDiff_ite_le_comp`: `ψ'` is `Cⁿ`.
* `SymplecticGeometry.ite_le_comp_eq_self` and `SymplecticGeometry.ite_le_comp_eq_mul_add`:
  `ψ' = φ` on `{φ ≤ α}` and `ψ' = A * ψ + c₀` on `{φ > β'}`.
* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_ite_le_comp` and
  `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_ite_le_mul_add`: strict
  plurisubharmonicity of `ψ'` on the two sides.
* `SymplecticGeometry.exists_contMDiff_eq_self_eq_mul_add`: all of this, with `κ`, `A` and `c₀`
  chosen for `α < β'`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 8, the surrounding of a `J`-convex sublevel and an attached disc, and Chapter 13, its use
  across one critical level.
-/

public section

open Set Filter Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

open TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {φ ψ : M → ℝ} {h κ : ℝ → ℝ} {A c₀ β β' : ℝ}

/-- If `ψ = h ∘ φ` near every point of `{φ ≤ β}`, `κ = A * h + c₀` on `[β', ∞)` with `β' < β`,
and `φ` is continuous, then the function equal to `κ ∘ φ` on `{φ ≤ β}` and to `A * ψ + c₀`
elsewhere is `κ ∘ φ` near every point of `{φ ≤ β}`. -/
theorem eventuallyEq_ite_le_comp (hφ : Continuous φ) (hβ' : β' < β)
    (hκ : ∀ y, β' ≤ y → κ y = A * h y + c₀) (hψ : ∀ x, φ x ≤ β → ψ =ᶠ[𝓝 x] h ∘ φ) {x : M}
    (hx : φ x ≤ β) :
    (fun y ↦ if φ y ≤ β then κ (φ y) else A * ψ y + c₀) =ᶠ[𝓝 x] κ ∘ φ := by
  rcases hx.lt_or_eq with hx | hx
  · filter_upwards [hφ.continuousAt.eventually (Iio_mem_nhds hx)] with y hy
    simp [le_of_lt hy]
  · filter_upwards [hψ x hx.le, hφ.continuousAt.eventually (Ioi_mem_nhds (hx ▸ hβ'))]
      with y hy hy'
    split_ifs
    · rfl
    · rw [hy, Function.comp_apply, Function.comp_apply, hκ _ (le_of_lt hy')]

/-- The function equal to `κ ∘ φ` on `{φ ≤ β}` and to `A * ψ + c₀` elsewhere is `A * ψ + c₀`
near every point of `{φ > β}`, if `φ` is continuous. -/
theorem eventuallyEq_ite_le_mul_add (hφ : Continuous φ) {x : M} (hx : β < φ x) :
    (fun y ↦ if φ y ≤ β then κ (φ y) else A * ψ y + c₀) =ᶠ[𝓝 x]
      fun y ↦ A * ψ y + c₀ := by
  filter_upwards [hφ.continuousAt.eventually (Ioi_mem_nhds hx)] with y hy
  simp [not_le.2 (mem_Ioi.1 hy)]

/-- If `φ`, `ψ` and `κ` are `Cⁿ`, `ψ = h ∘ φ` near every point of `{φ ≤ β}` and
`κ = A * h + c₀` on `[β', ∞)` with `β' < β`, then the function equal to `κ ∘ φ` on `{φ ≤ β}` and
to `A * ψ + c₀` elsewhere is `Cⁿ`. -/
theorem contMDiff_ite_le_comp {n : ℕ∞} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n φ)
    (hψn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n ψ) (hκn : ContDiff ℝ n κ) (hβ' : β' < β)
    (hκ : ∀ y, β' ≤ y → κ y = A * h y + c₀) (hψ : ∀ x, φ x ≤ β → ψ =ᶠ[𝓝 x] h ∘ φ) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n fun y ↦ if φ y ≤ β then κ (φ y) else A * ψ y + c₀ := by
  intro x
  rcases le_or_gt (φ x) β with hx | hx
  · exact (hκn.comp_contMDiff hφ x).congr_of_eventuallyEq
      (eventuallyEq_ite_le_comp hφ.continuous hβ' hκ hψ hx)
  · have haff : ContDiff ℝ n fun t : ℝ ↦ A * t + c₀ :=
      (contDiff_const.mul contDiff_id).add contDiff_const
    exact (haff.comp_contMDiff hψn x).congr_of_eventuallyEq
      (eventuallyEq_ite_le_mul_add hφ.continuous hx)

omit [TopologicalSpace M] [ChartedSpace E M] in
/-- If `κ` is the identity on `(-∞, α]` and `α ≤ β`, then the function equal to `κ ∘ φ` on
`{φ ≤ β}` and to `A * ψ + c₀` elsewhere is `φ` on `{φ ≤ α}`. -/
theorem ite_le_comp_eq_self {α : ℝ} (hαβ : α ≤ β) (hκ : ∀ y ≤ α, κ y = y) {x : M}
    (hx : φ x ≤ α) : (if φ x ≤ β then κ (φ x) else A * ψ x + c₀) = φ x := by
  simp only [hx.trans hαβ, ↓reduceIte, hκ _ hx]

/-- If `ψ = h ∘ φ` near every point of `{φ ≤ β}` and `κ = A * h + c₀` on `[β', ∞)`, then the
function equal to `κ ∘ φ` on `{φ ≤ β}` and to `A * ψ + c₀` elsewhere is `A * ψ + c₀` on
`{φ > β'}`. -/
theorem ite_le_comp_eq_mul_add (hκ : ∀ y, β' ≤ y → κ y = A * h y + c₀)
    (hψ : ∀ x, φ x ≤ β → ψ =ᶠ[𝓝 x] h ∘ φ) {x : M} (hx : β' < φ x) :
    (if φ x ≤ β then κ (φ x) else A * ψ x + c₀) = A * ψ x + c₀ := by
  split_ifs with hxβ
  · rw [hκ _ hx.le, (hψ x hxβ).eq_of_nhds, Function.comp_apply]
  · rfl

/-- If `φ` is `C²` and continuous, `κ` is `C²` with `κ' > 0` and `κ'' ≥ 0` at `φ x`, `ψ = h ∘ φ`
near every point of `{φ ≤ β}`, and `κ = A * h + c₀` on `[β', ∞)` with `β' < β`, then the function
equal to `κ ∘ φ` on `{φ ≤ β}` and to `A * ψ + c₀` elsewhere is strictly plurisubharmonic at each
`x` with `φ x ≤ β` at which `φ` is. -/
theorem isManifoldStrictlyPlurisubharmonicAt_ite_le_comp (hφc : Continuous φ) {x : M}
    (hφ : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 φ x) (hκn : ContDiffAt ℝ 2 κ (φ x))
    (hκ₁ : 0 < deriv κ (φ x)) (hκ₂ : 0 ≤ iteratedDeriv 2 κ (φ x)) (hβ' : β' < β)
    (hκ : ∀ y, β' ≤ y → κ y = A * h y + c₀) (hψ : ∀ x, φ x ≤ β → ψ =ᶠ[𝓝 x] h ∘ φ)
    (hx : φ x ≤ β) (hpsh : IsManifoldStrictlyPlurisubharmonicAt E φ x) :
    IsManifoldStrictlyPlurisubharmonicAt E
      (fun y ↦ if φ y ≤ β then κ (φ y) else A * ψ y + c₀) x :=
  (hpsh.scalar_comp hκn hφ hκ₁ hκ₂).congr_of_eventuallyEq
    (eventuallyEq_ite_le_comp hφc hβ' hκ hψ hx)

/-- If `φ` is continuous, `ψ` is `C²` at `x` and strictly plurisubharmonic there, `A > 0` and
`β < φ x`, then the function equal to `κ ∘ φ` on `{φ ≤ β}` and to `A * ψ + c₀` elsewhere is
strictly plurisubharmonic at `x`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_ite_le_mul_add (hφ : Continuous φ) {x : M}
    (hψn : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 ψ x) (hA : 0 < A) (hx : β < φ x)
    (hpsh : IsManifoldStrictlyPlurisubharmonicAt E ψ x) :
    IsManifoldStrictlyPlurisubharmonicAt E
      (fun y ↦ if φ y ≤ β then κ (φ y) else A * ψ y + c₀) x := by
  have hd : deriv (fun y : ℝ ↦ A * y + c₀) = fun _ ↦ A := by
    ext y
    simp
  have h2 : iteratedDeriv 2 (fun y : ℝ ↦ A * y + c₀) (ψ x) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd, deriv_const]
  exact (hpsh.scalar_comp (φ := fun y ↦ A * y + c₀) ((contDiff_const.mul contDiff_id).add
    contDiff_const).contDiffAt hψn (by rw [hd]; exact hA) h2.ge).congr_of_eventuallyEq
    (eventuallyEq_ite_le_mul_add hφ hx)

/-- **Target normalization below a level.** Let `φ` and `ψ` be `Cⁿ` functions on a complex
manifold, `2 ≤ n`, and `h` a `Cⁿ` function of one real variable, convex on `[α, ∞)`, with
`α < β' < β`, `h α < h β'`, and `ψ = h ∘ φ` near every point of `{φ ≤ β}`. Then there are `A > 0`,
a real `c₀` and a `Cⁿ` function `κ` with `κ' ≥ 1` and `κ'' ≥ 0` such that the function `ψ'` equal
to `κ ∘ φ` on `{φ ≤ β}` and to `A * ψ + c₀` elsewhere is `Cⁿ`, equals `φ` on `{φ ≤ α}` and
`A * ψ + c₀` on `{φ > β'}`, and is strictly plurisubharmonic at every point of `{φ ≤ β}` at which
`φ` is and at every point of `{φ > β}` at which `ψ` is. -/
theorem exists_contMDiff_eq_self_eq_mul_add {n : ℕ∞} (hn : 2 ≤ n) {α : ℝ}
    (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n φ) (hψn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n ψ)
    (hhc : ConvexOn ℝ (Ici α) h) (hh : ContDiff ℝ n h) (hαβ' : α < β') (hβ' : β' < β)
    (hhαβ' : h α < h β') (hψ : ∀ x, φ x ≤ β → ψ =ᶠ[𝓝 x] h ∘ φ) :
    ∃ A > 0, ∃ c₀ : ℝ, ∃ κ : ℝ → ℝ, ContDiff ℝ n κ ∧ (∀ y, 1 ≤ deriv κ y) ∧
      (∀ y, 0 ≤ iteratedDeriv 2 κ y) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n (fun y ↦ if φ y ≤ β then κ (φ y) else A * ψ y + c₀) ∧
      (∀ x, φ x ≤ α → (if φ x ≤ β then κ (φ x) else A * ψ x + c₀) = φ x) ∧
      (∀ x, β' < φ x → (if φ x ≤ β then κ (φ x) else A * ψ x + c₀) = A * ψ x + c₀) ∧
      (∀ x, φ x ≤ β → IsManifoldStrictlyPlurisubharmonicAt E φ x →
        IsManifoldStrictlyPlurisubharmonicAt E
          (fun y ↦ if φ y ≤ β then κ (φ y) else A * ψ y + c₀) x) ∧
      ∀ x, β < φ x → IsManifoldStrictlyPlurisubharmonicAt E ψ x →
        IsManifoldStrictlyPlurisubharmonicAt E
          (fun y ↦ if φ y ≤ β then κ (φ y) else A * ψ y + c₀) x := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  have hn2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ n := WithTop.coe_le_coe.2 hn
  obtain ⟨A, hA, c₀, κ, hκn, hκ₁, hκ₂, hκα, hκ⟩ :=
    hhc.exists_contDiff_eq_id_eq_mul_add hh hn0 hαβ' hhαβ'
  have hκ₂ := hκ₂ hn
  refine ⟨A, hA, c₀, κ, hκn, hκ₁, hκ₂, contMDiff_ite_le_comp hφ hψn hκn hβ' hκ hψ,
    fun x hx ↦ ite_le_comp_eq_self (hαβ'.trans hβ').le hκα hx,
    fun x hx ↦ ite_le_comp_eq_mul_add hκ hψ hx, fun x hx hpsh ↦ ?_, fun x hx hpsh ↦ ?_⟩
  · exact isManifoldStrictlyPlurisubharmonicAt_ite_le_comp hφ.continuous ((hφ x).of_le hn2)
      ((hκn.of_le hn2).contDiffAt) (zero_lt_one.trans_le (hκ₁ _)) (hκ₂ _) hβ' hκ hψ hx hpsh
  · exact isManifoldStrictlyPlurisubharmonicAt_ite_le_mul_add hφ.continuous ((hψn x).of_le hn2)
      hA hx hpsh

end SymplecticGeometry

end
