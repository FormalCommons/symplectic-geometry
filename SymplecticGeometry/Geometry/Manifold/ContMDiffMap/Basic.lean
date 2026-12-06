/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import TauCeti.Geometry.Manifold.ContMDiffMap.Basic

/-!
# Basic lemmas on bundled `C^n` maps

The function underlying a composite (`ContMDiffMap.coe_comp`), for rewriting a bundled map where
it stands as a function rather than applied to a point, as Tau Ceti's `ContMDiffMap.coe_id` does
for the identity.

Evaluation of a composite `g.comp ⟨f, hf⟩` of bundled `C^n` maps whose inner map is written with
the anonymous constructor (`ContMDiffMap.comp_mk_apply`). Such a term has the bare subtype
`{ f // ContMDiff I I' n f }` as the type of its inner map, so neither `ContMDiffMap.comp_apply`
nor `ContMDiffMap.coeFn_mk` rewrites it, and `simp` needs this lemma to evaluate it.

Tau Ceti's `e^{t f}` at `t = 0` is the constant function `1` (`ContMDiffMap.expMul_zero`), and
`e^{g(s) f(x)}` is jointly `C^n` in `(s, x)` wherever `g` is `C^n`
(`ContMDiffMap.contMDiff_expMul_apply`).

The file has the name of Tau Ceti's `Geometry/Manifold/ContMDiffMap/Basic.lean`, which evaluates
other bundled `C^n` maps pointwise, so that the two can join.
-/

public section

open scoped Manifold

namespace ContMDiffMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {n : WithTop ℕ∞}

/-- The function underlying a composite of bundled `C^n` maps is the composite of their
functions. -/
@[simp]
theorem coe_comp (g : C^n⟮I', M'; I'', M''⟯) (f : C^n⟮I, M; I', M'⟯) :
    ⇑(g.comp f) = ⇑g ∘ ⇑f :=
  (rfl)

/-- The composite `g ∘ f` of a bundled `C^n` map `g` with a `C^n` map `f`, bundled by the
anonymous constructor, takes the value `g (f x)` at `x`. -/
@[simp, grind =]
theorem comp_mk_apply (g : C^n⟮I', M'; I'', M''⟯) (f : M → M') (hf : ContMDiff I I' n f)
    (x : M) : (g.comp ⟨f, hf⟩) x = g (f x) :=
  rfl

section Exp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : WithTop ℕ∞}

/-- At `t = 0`, `e^{t f}` is the constant function `1`. -/
@[simp]
theorem expMul_zero (f : C^n⟮I, M; ℝ⟯) : expMul f 0 = 1 := by
  ext x
  simp

/-- For a real `C^n` function `f` on `M` and a real `C^n` function `g` on `N`, the function
`(s, x) ↦ e^{g(s) f(x)}` is `C^n` on `N × M`. -/
theorem contMDiff_expMul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
    {N : Type*} [TopologicalSpace N] [ChartedSpace G N] {g : N → ℝ}
    (hg : ContMDiff J 𝓘(ℝ) n g) (f : C^n⟮I, M; ℝ⟯) :
    ContMDiff (J.prod I) 𝓘(ℝ) n fun p : N × M ↦ expMul f (g p.1) p.2 := by
  simp only [expMul_apply]
  exact Real.contDiff_exp.contMDiff.comp
    ((hg.comp contMDiff_fst).mul (f.contMDiff.comp contMDiff_snd))

end Exp

end ContMDiffMap

end
