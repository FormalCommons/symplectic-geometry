/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.ContDiff.Prod

/-!
# Smoothness of the partial derivatives of a map on a product

* `ContDiffAt.fderiv_slice_left`: if `f : P × E → X` is `Cⁿ` at `(p, x)` and `m + 1 ≤ n`, then
  the partial derivative of `f` in the first variable, `q ↦ fderiv 𝕜 (fun l ↦ f (l, q.2)) q.1`,
  is `Cᵐ` at `(p, x)`. This is the first-variable counterpart of Tau Ceti's
  `ContDiffAt.fderiv_slice`, from which it follows by swapping the two factors.
* `ContDiff.fderiv_slice_left` and `ContDiff.fderiv_slice`: the global forms, for a map that is
  `Cⁿ` everywhere, of the partial derivatives in the first and in the second variable.
* `ContDiffOn.uncurry_left` and `ContDiffOn.uncurry_right`: if `uncurry f` is `Cⁿ` on `s ×ˢ t`,
  then for `a ∈ s` the slice `f a` is `Cⁿ` on `t`, and for `b ∈ t` the slice `a ↦ f a b` is `Cⁿ`
  on `s`. These are the smooth counterparts of Mathlib's `ContinuousOn.uncurry_left` and
  `ContinuousOn.uncurry_right`, and take their arguments in the same way.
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

end ContDiffOn

end
