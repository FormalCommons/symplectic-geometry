/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.LeviForm
import Mathlib.Geometry.Manifold.Algebra.Structures
import SymplecticGeometry.Analysis.Complex.LeviForm.Basic
import SymplecticGeometry.Analysis.Complex.LeviForm.ScalarComp
import SymplecticGeometry.Analysis.Complex.Pseudoconvex
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Singleton
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange

/-!
# The Levi form on a complex manifold: its diagonal, and positivity near a point

For a real function `f` on a complex manifold that is `C²` at `x`, strong `q`-pseudoconvexity at
`x` (Tau Ceti's `TauCeti.IsManifoldStronglyPseudoconvexAt`) holds at all points near `x`, and so
does strict plurisubharmonicity:

* `TauCeti.IsManifoldStronglyPseudoconvexAt.eventually`,
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.eventually`.

Both survive adding `t • g` for a real `C²` function `g`, at all `(t, y)` near `(0, x)`:

* `TauCeti.IsManifoldStronglyPseudoconvexAt.eventually_add_smul`,
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.eventually_add_smul`.

In the preferred chart at `x` this is `TauCeti.IsStronglyPseudoconvexAt.eventually_add_smul`,
and Tau Ceti's `isManifoldStronglyPseudoconvexAt_iff_of_mem_maximalAtlas` lets that one chart
serve all nearby points. The openness statements are the case `g = 0`.

It also records three facts about the real part of the Levi form on the diagonal:

* `TauCeti.re_manifoldLeviForm_scalar_comp_apply_self`: for a composition `φ ∘ f` with a real
  function `φ`, in terms of `df(v)` and `df(i v)`, read in the preferred chart from its
  normed-space form `TauCeti.re_leviForm_scalar_comp_apply_self`;
* `TauCeti.mul_add_le_re_manifoldLeviForm_scalar_comp_apply_self`: if `K φ' ≤ φ''`, the lower
  bound `φ' (Re L f(v, v) + K / 4 · (df(v)² + df(i v)²))` for it, derived from the previous one
  as `TauCeti.mul_add_le_re_leviForm_scalar_comp_apply_self` is from its normed-space form;
* `TauCeti.eventually_forall_re_manifoldLeviForm_add_mul_pos`: if it is positive on the nonzero
  `v` with `df(v) = df(i v) = 0`, it becomes positive on all nonzero `v` once a large multiple of
  `df(v)² + df(i v)²` is added. This is Tau Ceti's Finsler lemma
  `IsCompact.eventually_exists_pos_forall_mul_norm_sq_le_mul_add` for one pair of forms.

`TauCeti.manifoldLeviForm_sum` is the sum rule for finite sums, read in the preferred chart from
Tau Ceti's normed-space form `TauCeti.leviForm_sum`. By
`TauCeti.manifoldLeviForm_mul_of_mem_tsupport_imp`, the Levi form of `r * p` at `x` is `r(x)`
times that of `p` when `p` vanishes to first order at `x` in case `x` lies in the closed support
of `r`: this is Tau Ceti's `TauCeti.manifoldLeviForm_mul_of_eq_zero_of_mvfderiv_eq_zero` on that
support, and off it `r * p` vanishes near `x`.

Adding a constant to `f`, on either side, or subtracting one, does not change its Levi form:
`TauCeti.manifoldLeviForm_add_const`, `TauCeti.manifoldLeviForm_const_add` and
`TauCeti.manifoldLeviForm_sub_const`, read in the preferred chart from the normed-space forms
`TauCeti.leviForm_add_const` and `TauCeti.leviForm_const_add`. The Levi form of the zero function
vanishes (`TauCeti.manifoldLeviForm_zero`), by Tau Ceti's `TauCeti.manifoldLeviForm_const`. With
Tau Ceti's `TauCeti.manifoldLeviForm_smul` this gives
`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.const_mul_add`: `A * f + c` is strictly
plurisubharmonic wherever `f` is, for `A > 0`, and with Tau Ceti's
`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.add` it gives
`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.mul_add_mul_add`: `a * f + b * g + c` is strictly
plurisubharmonic wherever `f` and `g` are, for `a, b ≥ 0` not both zero.

By `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.of_comp`, if `u ∘ g` is strictly
plurisubharmonic at `x` and the complex derivative of `g` at `x` is surjective, then `u` is
strictly plurisubharmonic at `g x`: the converse of Tau Ceti's
`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp`.

By `TauCeti.leviForm_comp_extChartAt_symm_apply`, for the chart `φ = extChartAt 𝓘(ℝ, E) p` and
`z` in its target, the Levi form of `u ∘ φ.symm` at `z` is that of `u` at `φ.symm z`, taken on
the images of its arguments under the real differential of `φ.symm` at `z`. That differential is
the complex coordinate change of tangent spaces from the chart at `p` to the chart at `φ.symm z`
(`SymplecticGeometry.mfderiv_chartAt_symm_eq_tangentCoordChange` and Tau Ceti's
`TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply`), so the statement is
Tau Ceti's `TauCeti.manifoldLeviForm_tangentCoordChange`.
With the difference rule `TauCeti.leviForm_sub`, `TauCeti.leviForm_comp_extChartAt_symm_sub_apply`
does the same for `y ↦ u (φ.symm y) - g y`, with `g : E → ℝ` of class `C²` at `z`: its Levi
form at `z` is that of `u`, so carried over, minus that of `g`.
In the other direction, `TauCeti.manifoldLeviForm_eq_leviForm_comp_chartAt_symm` reads the Levi
form of `f` at a point `x` of the source of the chart `c` at `p`, on real tangent vectors, as the
Levi form of `f ∘ c.symm` at `c x` on their coordinates in the chart at `p`: the real tangent
coordinate change from `x` to `p` is inverted by the complex one from `p` to `x`, and Tau Ceti's
`TauCeti.manifoldLeviForm_tangentCoordChange` applies.

On a complex normed space `E` seen as a manifold modelled on itself,
`TauCeti.isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt` says that strict
plurisubharmonicity is that of the Levi form on `E`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2.
-/

public section

open Filter Topology
open scoped Manifold ContDiff

namespace TauCeti

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- On a complex normed space `E`, seen as a complex manifold modelled on itself, strict
plurisubharmonicity of `u : E → ℝ` at `z` is strict plurisubharmonicity in the sense of complex
vector spaces: positive definiteness of the Levi form `leviForm u z`. -/
@[simp]
theorem isManifoldStrictlyPlurisubharmonicAt_iff_isStrictlyPlurisubharmonicAt
    {u : E → ℝ} {z : E} :
    IsManifoldStrictlyPlurisubharmonicAt E u z ↔ IsStrictlyPlurisubharmonicAt u z := by
  rw [isManifoldStrictlyPlurisubharmonicAt_iff, isStrictlyPlurisubharmonicAt_iff]
  simp only [manifoldLeviForm_eq_leviForm]

end ModelSpace

section Const

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- Adding a constant on the right to a function on a complex manifold does not change its Levi
form. -/
@[simp]
theorem manifoldLeviForm_add_const (f : M → ℝ) (c : ℝ) (x : M) :
    manifoldLeviForm E (fun y ↦ f y + c) x = manifoldLeviForm E f x := by
  rw [manifoldLeviForm_def, manifoldLeviForm_def]
  exact leviForm_add_const (f ∘ (chartAt E x).symm) c (chartAt E x x)

/-- Adding a constant on the left to a function on a complex manifold does not change its Levi
form. -/
@[simp]
theorem manifoldLeviForm_const_add (c : ℝ) (f : M → ℝ) (x : M) :
    manifoldLeviForm E (fun y ↦ c + f y) x = manifoldLeviForm E f x := by
  rw [manifoldLeviForm_def, manifoldLeviForm_def]
  exact leviForm_const_add c (f ∘ (chartAt E x).symm) (chartAt E x x)

/-- The Levi form of the zero function on a complex manifold vanishes. -/
@[simp]
theorem manifoldLeviForm_zero (x : M) : manifoldLeviForm E (0 : M → ℝ) x = 0 :=
  manifoldLeviForm_const 0 x

/-- Subtracting a constant from a function on a complex manifold does not change its Levi form.
-/
@[simp]
theorem manifoldLeviForm_sub_const (f : M → ℝ) (c : ℝ) (x : M) :
    manifoldLeviForm E (fun y ↦ f y - c) x = manifoldLeviForm E f x := by
  simp_rw [sub_eq_add_neg]
  exact manifoldLeviForm_add_const f (-c) x

/-- **The sum rule for a finite sum.** The Levi form at `x` of a finite sum of real functions
that are `C²` at `x` is the sum of their Levi forms. -/
theorem manifoldLeviForm_sum {ι : Type*} (s : Finset ι) {f : ι → M → ℝ} {x : M}
    (hf : ∀ i ∈ s, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 (f i) x) :
    manifoldLeviForm E (∑ i ∈ s, f i) x = ∑ i ∈ s, manifoldLeviForm E (f i) x := by
  simp_rw [manifoldLeviForm_def]
  rw [show (∑ i ∈ s, f i) ∘ (chartAt E x).symm =
    ∑ i ∈ s, f i ∘ (chartAt E x).symm by ext; simp]
  exact leviForm_sum s fun i hi ↦ (hf i hi).contDiffAt_comp_chartAt_symm

/-- **The Levi form of `r * p` where `p` vanishes to first order on `tsupport r`.** If `p`
vanishes with its differential at `x` whenever `x` lies in the closed support of `r`, then
the Levi form of `r * p` at `x` is `r(x)` times that of `p`. -/
theorem manifoldLeviForm_mul_of_mem_tsupport_imp {r p : M → ℝ} {x : M}
    (hr : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 r x) (hp : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 p x)
    (h : x ∈ tsupport r → p x = 0 ∧ mvfderiv 𝓘(ℝ, E) p x = 0) :
    manifoldLeviForm E (r * p) x = (r x : ℂ) • manifoldLeviForm E p x := by
  by_cases hx : x ∈ tsupport r
  · exact manifoldLeviForm_mul_of_eq_zero_of_mvfderiv_eq_zero hr hp (h hx).1 (h hx).2
  · rw [manifoldLeviForm_congr_of_eventuallyEq (f := r * p)
      (notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hx (tsupport_mul_subset_left h)), Pi.zero_def,
      manifoldLeviForm_const, image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_smul]

/-- If `f` is strictly plurisubharmonic at `x` and `A > 0`, then so is `A * f + c`, for every
constant `c`. -/
theorem IsManifoldStrictlyPlurisubharmonicAt.const_mul_add {f : M → ℝ} {x : M} {A : ℝ}
    (c : ℝ) (hA : 0 < A) (h : IsManifoldStrictlyPlurisubharmonicAt E f x) :
    IsManifoldStrictlyPlurisubharmonicAt E (fun y ↦ A * f y + c) x := by
  rw [isManifoldStrictlyPlurisubharmonicAt_iff] at h ⊢
  intro v hv
  have hf : (fun y ↦ A * f y + c) = fun y ↦ (A • f) y + c := by
    ext y
    rw [Pi.smul_apply, smul_eq_mul]
  rw [hf, manifoldLeviForm_add_const, manifoldLeviForm_smul]
  simpa using mul_pos hA (h v hv)

/-- **Nonnegative combinations of strictly plurisubharmonic functions.** If `f` and `g` are of
class `C²` and strictly plurisubharmonic at `x`, then so is `a * f + b * g + c` for all `a, b ≥ 0`
with `0 < a + b` and every constant `c`. -/
theorem IsManifoldStrictlyPlurisubharmonicAt.mul_add_mul_add {f g : M → ℝ} {x : M}
    (hf : IsManifoldStrictlyPlurisubharmonicAt E f x)
    (hg : IsManifoldStrictlyPlurisubharmonicAt E g x) (hf' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (hg' : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 g x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (c : ℝ) :
    IsManifoldStrictlyPlurisubharmonicAt E (fun y ↦ a * f y + b * g y + c) x := by
  -- A vanishing coefficient leaves one term, since `0 * g` is not strictly plurisubharmonic.
  obtain rfl | ha := ha.eq_or_lt
  · simpa using hg.const_mul_add c (by simpa using hab)
  obtain rfl | hb := hb.eq_or_lt
  · simpa using hf.const_mul_add c ha
  have h := (hf.const_mul_add c ha).add (hg.const_mul_add 0 hb)
    ((contMDiffAt_const.mul hf').add contMDiffAt_const) ((contMDiffAt_const.mul hg').add
      contMDiffAt_const)
  convert h using 1
  ext y
  simp only [Pi.add_apply]
  ring

end Const

section Diagonal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **The real part of the Levi form of `φ ∘ f` on the diagonal.** For `f` of class `C²` at `x`
and `φ : ℝ → ℝ` of class `C²` at `f x`, the real part of the Levi form of `φ ∘ f` at `x` on `(v, v)`
is `φ'(f x)` times that of `f`, plus `φ''(f x) / 4` times `df(v)² + df(i v)²`. -/
theorem re_manifoldLeviForm_scalar_comp_apply_self {φ : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) (v : E) :
    (manifoldLeviForm E (φ ∘ f) x v v).re = deriv φ (f x) * (manifoldLeviForm E f x v v).re +
      iteratedDeriv 2 φ (f x) / 4 * (mvfderiv 𝓘(ℝ, E) f x v ^ 2 +
        mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) ^ 2) := by
  have hfx : (f ∘ (chartAt E x).symm) (chartAt E x x) = f x := by
    rw [Function.comp_apply, (chartAt E x).left_inv (mem_chart_source E x)]
  have h := re_leviForm_scalar_comp_apply_self (hfx ▸ hφ) hf.contDiffAt_comp_chartAt_symm v
  rwa [hfx, TauCeti.fderiv_comp_chartAt_symm, ← Function.comp_assoc, ← manifoldLeviForm_def,
    ← manifoldLeviForm_def] at h

/-- **Post-composition with a function that is convex relative to its slope.** For `f` of class
`C²` at `x` and `φ : ℝ → ℝ` of class `C²` at `f x` with `K φ'(f x) ≤ φ''(f x)`, the real part of
the Levi form of `φ ∘ f` at `x` on `(v, v)` is at least `φ'(f x)` times
`Re L f(v, v) + K / 4 · (df(v)² + df(i v)²)`. For `K = 0` this is Tau Ceti's
`TauCeti.le_re_manifoldLeviForm_scalar_comp_apply_self`. -/
theorem mul_add_le_re_manifoldLeviForm_scalar_comp_apply_self {φ : ℝ → ℝ} {f : M → ℝ} {x : M}
    (hφ : ContDiffAt ℝ 2 φ (f x)) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) {K : ℝ}
    (hK : K * deriv φ (f x) ≤ iteratedDeriv 2 φ (f x)) (v : E) :
    deriv φ (f x) * ((manifoldLeviForm E f x v v).re +
        K / 4 * (mvfderiv 𝓘(ℝ, E) f x v ^ 2 + mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) ^ 2)) ≤
      (manifoldLeviForm E (φ ∘ f) x v v).re := by
  rw [re_manifoldLeviForm_scalar_comp_apply_self hφ hf]
  have hQ : 0 ≤ mvfderiv 𝓘(ℝ, E) f x v ^ 2 + mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) ^ 2 := by
    positivity
  nlinarith [mul_le_mul_of_nonneg_right hK hQ]

/-- **The Levi form plus a large multiple of the squared differential.** If the real part of the
Levi form of `f` at `x` is positive on the nonzero vectors `v` with `df(v) = df(i v) = 0`, then
for every large enough `c`, the real part of the Levi form plus `c (df(v)² + df(i v)²)` is
positive on every nonzero `v`. -/
theorem eventually_forall_re_manifoldLeviForm_add_mul_pos [FiniteDimensional ℂ E] {f : M → ℝ}
    {x : M} (hL : ∀ v : E, v ≠ 0 → mvfderiv 𝓘(ℝ, E) f x v = 0 →
      mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) = 0 → 0 < (manifoldLeviForm E f x v v).re) :
    ∀ᶠ c in atTop, ∀ v : E, v ≠ 0 → 0 < (manifoldLeviForm E f x v v).re +
      c * (mvfderiv 𝓘(ℝ, E) f x v ^ 2 + mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) ^ 2) := by
  have : FiniteDimensional ℝ E := .complexToReal E
  let B := fderiv ℝ (fderiv ℝ (f ∘ (chartAt E x).symm)) (chartAt E x x)
  let D : E →L[ℝ] ℝ := mvfderiv 𝓘(ℝ, E) f x
  let J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hJ (v : E) : J v = Complex.I • v := by simp [J]
  -- Finsler's lemma, for the forms `a = df ⊗ df + (df ∘ J) ⊗ (df ∘ J)` and `b`, whose diagonal
  -- is the real part of the Levi form.
  let a : E →L[ℝ] E →L[ℝ] ℝ := D.smulRight D + (D.comp J).smulRight (D.comp J)
  let b : E →L[ℝ] E →L[ℝ] ℝ := (4 : ℝ)⁻¹ • (B + B.bilinearComp J J)
  -- `D` is `mvfderiv` with `TangentSpace 𝓘(ℝ, E) x` and `TangentSpace 𝓘(ℝ) (f x)` read as `E`
  -- and `ℝ`, which they are by definition.
  have hD (v : E) : D v = mvfderiv 𝓘(ℝ, E) f x v := rfl
  have ha (v : E) :
      a v v = mvfderiv 𝓘(ℝ, E) f x v ^ 2 + mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) ^ 2 := by
    simp only [a, _root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, hJ, smul_eq_mul, hD]
    ring
  have hb (v : E) : b v v = (manifoldLeviForm E f x v v).re := by
    simp only [b, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.bilinearComp_apply, hJ, smul_eq_mul, manifoldLeviForm_def,
      re_leviForm_apply]
    ring
  filter_upwards [isCompact_singleton.eventually_exists_pos_forall_mul_norm_sq_le_mul_add
    (K := {()}) (a := fun _ ↦ a) (b := fun _ ↦ b) continuousOn_const continuousOn_const
    (fun _ _ v ↦ by rw [ha]; positivity) fun _ _ v hv h ↦ by
      rw [ha] at h
      rw [hb]
      have h1 : mvfderiv 𝓘(ℝ, E) f x v = 0 := by nlinarith
      have h2 : mvfderiv 𝓘(ℝ, E) f x (Complex.I • v) = 0 := by nlinarith
      exact hL v hv h1 h2] with t ⟨c, hc, h⟩ v hv
  have h := h () rfl v
  rw [ha, hb] at h
  have : 0 < c * ‖v‖ ^ 2 := by have := norm_pos_iff.2 hv; positivity
  linarith

end Diagonal

section Eventually

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) 2 M]
  {f : M → ℝ} {x : M}

/-- **Strong `q`-pseudoconvexity survives small multiples of a `C²` function** on a complex
manifold. If `f` is real `C²` and strongly `q`-pseudoconvex at `x`, and `g` is real `C²` at `x`,
then `f + t • g` is strongly `q`-pseudoconvex at `y` for all `(t, y)` near `(0, x)`. -/
theorem IsManifoldStronglyPseudoconvexAt.eventually_add_smul {q : ℕ} {g : M → ℝ}
    (h : IsManifoldStronglyPseudoconvexAt E q f x) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 g x) :
    ∀ᶠ p : ℝ × M in 𝓝 (0, x), IsManifoldStronglyPseudoconvexAt E q (f + p.1 • g) p.2 := by
  have : IsManifold 𝓘(ℝ, E) 2 M :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) 2 M)
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ, E)) (n := 2) x
  have hx := mem_chart_source E x
  -- Read `f` and `g` in the preferred chart at `x`, and use the statement on the model space.
  have h' := ((isManifoldStronglyPseudoconvexAt_iff_of_mem_maximalAtlas he hx hf).1 h
    ).eventually_add_smul hf.contDiffAt_comp_chartAt_symm hg.contDiffAt_comp_chartAt_symm
  have hcont : ContinuousAt (fun p : ℝ × M ↦ (p.1, chartAt E x p.2)) (0, x) :=
    continuousAt_fst.prodMk ((chartAt E x).continuousAt hx |>.comp continuousAt_snd)
  have hfg := ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hf).and
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg)
  filter_upwards [continuousAt_snd.eventually hfg,
    continuousAt_snd.eventually ((chartAt E x).open_source.mem_nhds hx), hcont h']
    with p ⟨hfy, hgy⟩ hy hy'
  exact (isManifoldStronglyPseudoconvexAt_iff_of_mem_maximalAtlas he hy
    (hfy.add ((contMDiffAt_const (I' := 𝓘(ℝ)) (c := p.1)).smul hgy))).2 hy'

/-- **Strict plurisubharmonicity survives small multiples of a `C²` function** on a complex
manifold. If `f` is real `C²` and strictly plurisubharmonic at `x`, and `g` is real `C²` at `x`,
then `f + t • g` is strictly plurisubharmonic at `y` for all `(t, y)` near `(0, x)`. -/
theorem IsManifoldStrictlyPlurisubharmonicAt.eventually_add_smul {g : M → ℝ}
    (h : IsManifoldStrictlyPlurisubharmonicAt E f x) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 g x) :
    ∀ᶠ p : ℝ × M in 𝓝 (0, x), IsManifoldStrictlyPlurisubharmonicAt E (f + p.1 • g) p.2 := by
  simpa only [isManifoldStronglyPseudoconvexAt_zero_iff] using
    (h.isManifoldStronglyPseudoconvexAt 0).eventually_add_smul hf hg

/-- **Strong `q`-pseudoconvexity is an open condition** on a complex manifold. If `f` is real
`C²` at `x` and strongly `q`-pseudoconvex at `x`, then it is strongly `q`-pseudoconvex at every
point near `x`. -/
theorem IsManifoldStronglyPseudoconvexAt.eventually {q : ℕ}
    (h : IsManifoldStronglyPseudoconvexAt E q f x) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) :
    ∀ᶠ y in 𝓝 x, IsManifoldStronglyPseudoconvexAt E q f y := by
  simpa using (continuousAt_const.prodMk continuousAt_id).eventually
    (h.eventually_add_smul hf (contMDiffAt_const (c := (0 : ℝ))))

/-- **Strict plurisubharmonicity is an open condition** on a complex manifold. If `f` is real
`C²` at `x` and strictly plurisubharmonic at `x`, then it is strictly plurisubharmonic at every
point near `x`. -/
theorem IsManifoldStrictlyPlurisubharmonicAt.eventually
    (h : IsManifoldStrictlyPlurisubharmonicAt E f x) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) :
    ∀ᶠ y in 𝓝 x, IsManifoldStrictlyPlurisubharmonicAt E f y := by
  simpa only [isManifoldStronglyPseudoconvexAt_zero_iff] using
    (h.isManifoldStronglyPseudoconvexAt 0).eventually hf

end Eventually

section Comp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace F N] {g : M → N} {u : N → ℝ} {x : M}

/-- **Strict plurisubharmonicity descends along holomorphic submersions.** If the complex
manifold derivative of the complex `C²` map `g` at `x` is surjective, `u` is real `C²` at `g x`,
and `u ∘ g` is strictly plurisubharmonic at `x`, then `u` is strictly plurisubharmonic at `g x`.
This is a converse of Tau Ceti's `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp`. -/
theorem IsManifoldStrictlyPlurisubharmonicAt.of_comp
    (h : IsManifoldStrictlyPlurisubharmonicAt E (u ∘ g) x)
    (hu : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ) 2 u (g x)) (hg : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) 2 g x)
    (hg' : Function.Surjective (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, F) g x)) :
    IsManifoldStrictlyPlurisubharmonicAt F u (g x) := by
  rw [isManifoldStrictlyPlurisubharmonicAt_iff] at h ⊢
  intro w hw
  obtain ⟨v, rfl⟩ := hg' w
  refine (h v fun hv ↦ hw (by subst hv; exact map_zero _)).trans_eq ?_
  exact congrArg Complex.re (manifoldLeviForm_comp_apply hu hg v v)

end Comp

section Chart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

/-- **The Levi form in the chart at `p`.** Let `φ = extChartAt 𝓘(ℝ, E) p` and let `z` lie in its
target. For a real function `u` that is `C²` at `φ.symm z`, the Levi form of `u ∘ φ.symm` at `z`
on `w` and `w'` is the Levi form of `u` at `φ.symm z` on the images of `w` and `w'` under the real
differential of `φ.symm` at `z`. -/
theorem leviForm_comp_extChartAt_symm_apply [IsManifold 𝓘(ℂ, E) 2 M] {p : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) {u : M → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u ((extChartAt 𝓘(ℝ, E) p).symm z)) (w w' : E) :
    leviForm (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z w w' =
      manifoldLeviForm E u ((extChartAt 𝓘(ℝ, E) p).symm z)
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) z w)
        (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) z
          w') := by
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.restrictScalars ℝ ‹_›
  have hzt : z ∈ (chartAt E p).target := by simpa using hz
  have hx : (chartAt E p).symm z ∈ (chartAt E p).source := (chartAt E p).map_target hzt
  -- The real differential of `φ.symm` at `z` is the complex coordinate change from the chart at
  -- `p` to the chart at `φ.symm z`.
  have hD (v : E) : mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm
      (Set.range 𝓘(ℝ, E)) z v =
        tangentCoordChange 𝓘(ℂ, E) p ((chartAt E p).symm z) ((chartAt E p).symm z) v := by
    rw [← tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ
      ⟨hx, mem_chart_source E _⟩, modelWithCornersSelf_coe, Set.range_id, mfderivWithin_univ,
      extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
      SymplecticGeometry.mfderiv_chartAt_symm_eq_tangentCoordChange hzt]
    -- The two sides differ only in the instances on `TangentSpace 𝓘(ℝ, E) _`, which are those of
    -- `E` by definition.
    rfl
  rw [hD, hD, extChartAt_coe_symm, modelWithCornersSelf_coe_symm, Function.comp_id,
    manifoldLeviForm_tangentCoordChange hx (by simpa using hu), (chartAt E p).right_inv hzt]

/-- **The Levi form in the chart at `p`, less a function on `E`.** Let `φ = extChartAt 𝓘(ℝ, E) p`
and let `z` lie in its target. For a real function `u` on `M` that is `C²` at `φ.symm z` and a
real function `g` on `E` that is `C²` at `z`, the Levi form of `y ↦ u (φ.symm y) - g y` at `z` on
`w` and `w'` is the Levi form of `u` at `φ.symm z` on the images of `w` and `w'` under the real
differential of `φ.symm` at `z`, minus the Levi form of `g` at `z` on `w` and `w'`. -/
theorem leviForm_comp_extChartAt_symm_sub_apply [IsManifold 𝓘(ℂ, E) 2 M] {p : M} {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) p).target) {u : M → ℝ}
    (hu : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 u ((extChartAt 𝓘(ℝ, E) p).symm z)) {g : E → ℝ}
    (hg : ContDiffAt ℝ 2 g z) (w w' : E) :
    leviForm (fun y ↦ u ((extChartAt 𝓘(ℝ, E) p).symm y) - g y) z w w' =
      manifoldLeviForm E u ((extChartAt 𝓘(ℝ, E) p).symm z)
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) z w)
          (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) p).symm (Set.range 𝓘(ℝ, E)) z
            w') -
        leviForm g z w w' := by
  have : IsManifold 𝓘(ℝ, E) 2 M := IsManifold.restrictScalars ℝ ‹_›
  have hcomp : ContDiffAt ℝ 2 (u ∘ (extChartAt 𝓘(ℝ, E) p).symm) z :=
    hu.contDiffAt_comp_extChartAt_symm_of_mem_target hz
  have hfun : (fun y ↦ u ((extChartAt 𝓘(ℝ, E) p).symm y) - g y) =
      u ∘ (extChartAt 𝓘(ℝ, E) p).symm - g := by
    ext; simp
  rw [hfun, leviForm_sub hcomp hg, LinearMap.sub_apply, LinearMap.sub_apply,
    leviForm_comp_extChartAt_symm_apply hz hu]

/-- **The Levi form on real tangent vectors, in the chart at `p`.** For `x` in the source of the
chart `c` at `p` and a real function `f` that is `C²` at `x`, the Levi form of `f` at `x` on real
tangent vectors `v` and `w` is the Levi form of `f ∘ c.symm` at `c x` on the coordinates of `v`
and `w` in the chart at `p`, given by the real tangent coordinate change from `x` to `p`. -/
theorem manifoldLeviForm_eq_leviForm_comp_chartAt_symm [IsManifold 𝓘(ℂ, E) 2 M]
    [IsManifold 𝓘(ℝ, E) 1 M] {p x : M}
    (hx : x ∈ (chartAt E p).source) {f : M → ℝ} (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x)
    (v w : TangentSpace 𝓘(ℝ, E) x) :
    manifoldLeviForm E f x v w =
      leviForm (f ∘ (chartAt E p).symm) (chartAt E p x)
        (tangentCoordChange 𝓘(ℝ, E) x p x v) (tangentCoordChange 𝓘(ℝ, E) x p x w) := by
  -- The complex coordinate change from `p` to `x` undoes the real one from `x` to `p`.
  have hv (v : TangentSpace 𝓘(ℝ, E) x) :
      v = tangentCoordChange 𝓘(ℂ, E) p x x (tangentCoordChange 𝓘(ℝ, E) x p x v) := by
    rw [← tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ (𝕜' := ℂ) (x := p)
      ⟨hx, mem_chart_source E x⟩]
    exact (tangentCoordChange_tangentCoordChange (I := 𝓘(ℝ, E)) (y := p)
      (mem_extChartAt_source x) (by simpa using hx) v).symm
  rw [← manifoldLeviForm_tangentCoordChange hx hf, ← hv, ← hv]

end Chart

end TauCeti

end
