/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Smoothness of the partial derivatives of a map on a product

* `ContDiffAt.fderiv_slice_left`: if `f : P × E → X` is `Cⁿ` at `(p, x)` and `m + 1 ≤ n`, then
  the partial derivative of `f` in the first variable, `q ↦ fderiv 𝕜 (fun l ↦ f (l, q.2)) q.1`,
  is `Cᵐ` at `(p, x)`. This is the first-variable counterpart of Tau Ceti's
  `ContDiffAt.fderiv_slice`, from which it follows by swapping the two factors.
* `ContDiffAt.uncurry_right`: if `uncurry f` is `Cⁿ` at `(p, x)`, then the slice `q ↦ f q x` is
  `Cⁿ` at `p`. It is the counterpart in the first variable of Tau Ceti's
  `ContDiffAt.uncurry_left`.
* `ContDiff.fderiv_slice_left` and `ContDiff.fderiv_slice`: the global forms, for a map that is
  `Cⁿ` everywhere, of the partial derivatives in the first and in the second variable.
* `ContDiff.comp_neg_fst`: a `Cⁿ` map on a product stays `Cⁿ` after the reflection
  `(x, y) ↦ (-x, y)` of the first factor.
* `ContDiffOn.uncurry_left` and `ContDiffOn.uncurry_right`: if `uncurry f` is `Cⁿ` on `s ×ˢ t`,
  then for `a ∈ s` the slice `f a` is `Cⁿ` on `t`, and for `b ∈ t` the slice `a ↦ f a b` is `Cⁿ`
  on `s`. These are the smooth counterparts of Mathlib's `ContinuousOn.uncurry_left` and
  `ContinuousOn.uncurry_right`, and take their arguments in the same way.
* `ContDiffOn.continuousOn_deriv_uncurry_of_isOpen`: if `uncurry f` is `Cⁿ`, `n ≥ 1`, on
  `s ×ˢ t` with `t ⊆ 𝕜` open, then the partial derivative `(a, b) ↦ deriv (f a) b` is
  continuous on `s ×ˢ t`, whatever the set `s` of parameters. It follows from Mathlib's
  `ContDiffWithinAt.fderivWithin_apply`.
-/

public section

namespace ContDiffAt

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The partial derivative in the first variable of a map on a product that is `Cⁿ` at `(p, x)`
is `Cᵐ` at `(p, x)`, jointly in both variables, for `m + 1 ≤ n`. -/
theorem fderiv_slice_left {n m : WithTop ℕ∞} {f : P × E → X} {p : P} {x : E}
    (hf : ContDiffAt 𝕜 n f (p, x)) (hmn : m + 1 ≤ n) :
    ContDiffAt 𝕜 m (fun q : P × E ↦ fderiv 𝕜 (fun l ↦ f (l, q.2)) q.1) (p, x) :=
  ((hf.comp (x, p) (contDiffAt_snd.prodMk contDiffAt_fst)).fderiv_slice hmn).comp (p, x)
    (contDiffAt_snd.prodMk contDiffAt_fst)

/-- The slice `q ↦ f q x` of a family `f` such that `uncurry f` is `Cⁿ` at `(p, x)` is `Cⁿ` at
`p`. -/
theorem uncurry_right {n : WithTop ℕ∞} {f : P → E → X} {p : P} {x : E}
    (hf : ContDiffAt 𝕜 n (Function.uncurry f) (p, x)) : ContDiffAt 𝕜 n (fun q ↦ f q x) p :=
  hf.comp p (contDiffAt_id.prodMk contDiffAt_const)

end ContDiffAt

namespace ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The partial derivative in the first variable of a `Cⁿ` map on a product is `Cᵐ`, jointly in
both variables, for `m + 1 ≤ n`. -/
theorem fderiv_slice_left {n m : WithTop ℕ∞} {f : P × E → X} (hf : ContDiff 𝕜 n f)
    (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m (fun q : P × E ↦ fderiv 𝕜 (fun l ↦ f (l, q.2)) q.1) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.fderiv_slice_left hmn

/-- The partial derivative in the second variable of a `Cⁿ` map on a product is `Cᵐ`, jointly in
both variables, for `m + 1 ≤ n`. -/
theorem fderiv_slice {n m : WithTop ℕ∞} {f : P × E → X} (hf : ContDiff 𝕜 n f)
    (hmn : m + 1 ≤ n) :
    ContDiff 𝕜 m (fun q : P × E ↦ fderiv 𝕜 (fun y ↦ f (q.1, y)) q.2) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ hf.contDiffAt.fderiv_slice hmn

/-- A `Cⁿ` map on a product composed with the reflection `(x, y) ↦ (-x, y)` of the first factor
is `Cⁿ`. -/
theorem comp_neg_fst {n : WithTop ℕ∞} {f : P × E → X} (hf : ContDiff 𝕜 n f) :
    ContDiff 𝕜 n fun z : P × E ↦ f (-z.1, z.2) :=
  hf.comp (contDiff_fst.neg.prodMk contDiff_snd)

end ContDiff

namespace ContDiffOn

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {P : Type*} [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- The slice `f a`, at a point `a ∈ s`, of a family `f` such that `uncurry f` is `Cⁿ` on
`s ×ˢ t` is `Cⁿ` on `t`. -/
theorem uncurry_left {n : WithTop ℕ∞} {f : P → E → X} {s : Set P} {t : Set E} (a : P)
    (ha : a ∈ s) (hf : ContDiffOn 𝕜 n (Function.uncurry f) (s ×ˢ t)) :
    ContDiffOn 𝕜 n (f a) t :=
  hf.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hb ↦ ⟨ha, hb⟩

/-- The slice `a ↦ f a b`, at a point `b ∈ t`, of a family `f` such that `uncurry f` is `Cⁿ` on
`s ×ˢ t` is `Cⁿ` on `s`. -/
theorem uncurry_right {n : WithTop ℕ∞} {f : P → E → X} {s : Set P} {t : Set E} (b : E)
    (hb : b ∈ t) (hf : ContDiffOn 𝕜 n (Function.uncurry f) (s ×ˢ t)) :
    ContDiffOn 𝕜 n (fun a ↦ f a b) s :=
  hf.comp (contDiffOn_id.prodMk contDiffOn_const) fun _ ha ↦ ⟨ha, hb⟩

/-- **The partial derivative in a variable that ranges over an open set is continuous.** If
`uncurry f` is `Cⁿ`, `n ≥ 1`, on `s ×ˢ t`, where `t ⊆ 𝕜` is open but `s` is any set, then
`(a, b) ↦ deriv (f a) b` is continuous on `s ×ˢ t`. -/
theorem continuousOn_deriv_uncurry_of_isOpen {n : WithTop ℕ∞} {f : P → 𝕜 → X} {s : Set P}
    {t : Set 𝕜} (hf : ContDiffOn 𝕜 n (Function.uncurry f) (s ×ˢ t)) (ht : IsOpen t)
    (hn : 1 ≤ n) : ContinuousOn (fun x : P × 𝕜 ↦ deriv (f x.1) x.2) (s ×ˢ t) := by
  intro x hx
  have hc : ContDiffOn 𝕜 n (Function.uncurry f ∘ fun p : (P × 𝕜) × 𝕜 ↦ (p.1.1, p.2))
      ((s ×ˢ t) ×ˢ t) :=
    hf.comp (by fun_prop) fun p hp ↦ ⟨hp.1.1, hp.2⟩
  -- `hc` in the curried form that `fderivWithin_apply` takes; the two maps agree by `rfl`.
  have hF : ContDiffWithinAt 𝕜 n (Function.uncurry fun (y : P × 𝕜) b ↦ f y.1 b)
      ((s ×ˢ t) ×ˢ t) (x, x.2) :=
    hc.contDiffWithinAt ⟨hx, hx.2⟩
  have := hF.fderivWithin_apply (g := Prod.snd) (k := fun _ ↦ (1 : 𝕜)) (m := 0)
    contDiffWithinAt_snd contDiffWithinAt_const ht.uniqueDiffOn (by simpa using hn) hx
    fun p hp ↦ hp.2
  refine this.continuousWithinAt.congr (fun y hy ↦ ?_) ?_
  · rw [fderivWithin_of_isOpen ht hy.2, fderiv_apply_one_eq_deriv]
  · rw [fderivWithin_of_isOpen ht hx.2, fderiv_apply_one_eq_deriv]

end ContDiffOn

end
