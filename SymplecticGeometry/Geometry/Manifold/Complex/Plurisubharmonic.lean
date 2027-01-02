/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.Pseudoconvex.Morse
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Symplectic.Manifold.Flat
public import TauCeti.Topology.Maps.Proper.Metric
public import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Dolbeault.Potential
import SymplecticGeometry.Analysis.Convex.Deriv
import SymplecticGeometry.LinearAlgebra.BilinearForm.Positive
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import SymplecticGeometry.Topology.Maps.Proper
import SymplecticGeometry.Analysis.SpecialFunctions.ExpDeriv
import SymplecticGeometry.Analysis.SpecialFunctions.Log.Deriv
import SymplecticGeometry.Geometry.Symplectic.Manifold.Rescale

/-!
# Stein functions and their Kähler forms

Let `M` be a complex manifold modelled on `E`, seen as a real manifold, with the almost complex
structure `J = ofComplexManifold E M` (multiplication by `i` on each tangent space). For a smooth
real function `f`, write `ω_f = d(-df ∘ J)`, the real two-form
`mextDerivₗ 𝓘(ℝ, E) 1 (J.covectorComplexStructure (mextDerivₗ 𝓘(ℝ, E) 0 (ofFunction f)))`.
By `coe_mextDerivₗ_covectorComplexStructure_eq_two_smul_ddbarForm`, it is `2 i∂∂bar f`, so
`ω_f(v, J w)` is four times the real part of the Levi form of `f` on `(v, w)`.

A **Stein function** on `M` is a smooth, proper function, bounded below and strictly
plurisubharmonic at every point. Its form `ω_f` is a Kähler form for `J`, and hence symplectic.

## Main declarations

* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_apply_I_smul`,
  `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_apply_toEndomorphism`: at every point,
  `ω_f(v, J w) = 4 Re L_f(v, w)`, where `L_f` is the Levi form of `f`.
* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_val_eq_of_manifoldLeviForm_eq`: `ω_f`
  at `x` depends only on the Levi form of `f` at `x`.
* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_mul_apply_of_eq_zero`:
  `ω_(ρ q) = ρ(x) ω_q` at a point `x` where `q` and `dq` vanish, by Tau Ceti's
  `TauCeti.manifoldLeviForm_mul_of_eq_zero_of_mvfderiv_eq_zero`.
* `SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_iff_forall_pos`: a smooth `f` is
  strictly plurisubharmonic at `x` iff `0 < ω_f(v, i v)` at `x` for every `v ≠ 0`.
* `SymplecticGeometry.leviMetric f x`: the real bilinear form `g_f(v, w) = ω_f(v, J w)` on the
  tangent space `E` at `x`, with `SymplecticGeometry.leviMetric_apply_eq`, `g_f = 4 Re L_f`, and
  `SymplecticGeometry.leviMetric_apply_self_pos`, its positivity where `f` is strictly
  plurisubharmonic.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.pos_bilinFormAt`: the same positivity, as
  `0 < ω_f(v, J_x v)` for the bilinear form of `ω_f` at `x` and the complex structure `J_x`.
* `SymplecticGeometry.isKahler_mextDerivₗ_covectorComplexStructure`: `ω_f` is Kähler for `J`
  when `f` is strictly plurisubharmonic at every point; `SymplecticGeometry.isKahler_potentialForm`:
  so is its quarter, the form `potentialForm` of the potential `f`.
* `SymplecticGeometry.isInvertible_flat_mextDerivₗ_covectorComplexStructure`: the flat map of
  `ω_f` is invertible at a point where `f` is strictly plurisubharmonic.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exp_comp`: `exp ∘ f` is strictly
  plurisubharmonic at `x` when `f` is.
* `TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp_subtypeVal`: the restriction of `f` to an
  open subset `U` is strictly plurisubharmonic at each point of `U` where `f` is.
* `SymplecticGeometry.IsSteinFunction E φ`: smooth, proper, bounded below and strictly
  plurisubharmonic everywhere.
* `SymplecticGeometry.IsSteinFunction.continuous`,
  `SymplecticGeometry.IsSteinFunction.isCompact_setOf_le`,
  `SymplecticGeometry.IsSteinFunction.isCompact_preimage_Icc`: a Stein function is continuous,
  and its sublevel sets `{φ ≤ a}` and its regions `φ ⁻¹' Icc a b` are compact.
* `SymplecticGeometry.IsSteinFunction.comp`: `h ∘ φ` is a Stein function for a smooth
  `h : ℝ → ℝ` with `h' > 0` and `h'' ≥ 0`.
* `SymplecticGeometry.IsSteinFunction.exp_comp`: `exp ∘ φ` is a Stein function when `φ` is.
* `SymplecticGeometry.isSteinFunction_neg_log_neg`: `-log (-ψ)` is a Stein function when `ψ` is
  smooth, negative and strictly plurisubharmonic, with compact sets `{ψ ≤ -ε}` for `ε > 0`. Here
  `IsSteinFunction.comp` does not apply, since `s ↦ -log (-s)` is smooth only on `s < 0`.
* `SymplecticGeometry.IsSteinFunction.exists_isMorse`: a Stein function on a Hausdorff manifold
  is `C⁰`-close to a Stein Morse function, by Tau Ceti's
  `exists_isMorse_isProperMap_bddBelow_isManifoldStrictlyPlurisubharmonicAt`.
* `SymplecticGeometry.isSteinFunction_norm_sq`: `‖z‖²` on a finite-dimensional complex inner
  product space.
* `SymplecticGeometry.IsSteinFunction.isKahler`, `SymplecticGeometry.IsSteinFunction.isSymplectic`:
  `ω_f` of a Stein function is Kähler for `J`, and symplectic.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Definitions 7.4.7 and 7.4.8.
* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 2.
-/

public section

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-! ### Positivity of `ω_f` -/

/-- The value of `ω_f = d(-df ∘ J)` at `x` on `(v, i w)` is `4 Re L_f(x)(v, w)`, where `L_f` is
the Levi form of `f`. -/
theorem mextDerivₗ_covectorComplexStructure_apply_I_smul (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M)
    (v w : E) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).val x ![v, Complex.I • w] =
      4 * (manifoldLeviForm E f x v w).re := by
  have hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x := f.contMDiff.contMDiffAt.of_le (by simp)
  have h := congrArg Complex.re (mk_ddbarForm_apply_eq_two_mul_manifoldLeviForm hf v w)
  rw [coe_mextDerivₗ_covectorComplexStructure_eq_two_smul_ddbarForm (u := f) _
    (fun y ↦ congrFun (SmoothForm.ofFunction_apply_zero f) y)]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul, h]
  ring

/-- The value of `ω_f = d(-df ∘ J)` at `x` on `(v, J w)`, for tangent vectors `v` and `w` at `x`,
is `4 Re L_f(x)(v, w)`, where `L_f` is the Levi form of `f`. -/
theorem mextDerivₗ_covectorComplexStructure_apply_toEndomorphism (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (x : M) (v w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).val x
        ![v, (ofComplexManifold E M).toEndomorphism x w] =
      4 * (manifoldLeviForm E f x v w).re := by
  rw [toEndomorphism_ofComplexManifold_apply (E := E) x w]
  exact mextDerivₗ_covectorComplexStructure_apply_I_smul f x v w

/-- **`ω_f` at a point is determined by the Levi form there.** If two smooth real functions `f`
and `g` have the same Levi form at `x`, then `ω_f` and `ω_g` agree at `x`. -/
theorem mextDerivₗ_covectorComplexStructure_val_eq_of_manifoldLeviForm_eq
    {f g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} (h : manifoldLeviForm E f x = manifoldLeviForm E g x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).val x =
      (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction g)))).val x := by
  have key (v w : TangentSpace 𝓘(ℝ, E) x) :
      (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).val x
          ![v, (ofComplexManifold E M).toEndomorphism x w] =
      (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction g)))).val x
          ![v, (ofComplexManifold E M).toEndomorphism x w] := by
    rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism,
      mextDerivₗ_covectorComplexStructure_apply_toEndomorphism, h]
  ext m
  -- The second vector of the pair is `J w` for some `w`.
  obtain ⟨w, hw⟩ := (ofComplexManifold E M).surjective x (m 1)
  have hm : m = ![m 0, (ofComplexManifold E M).toEndomorphism x w] := by
    ext i
    fin_cases i
    · rfl
    · exact hw.symm
  rw [hm]
  exact key (m 0) w

/-- **`ω` of a product at a first-order zero.** If the smooth real function `q` vanishes with its
differential at `x`, then `ω_(ρ q) = ρ(x) ω_q` at `x`, for every smooth real function `ρ`. -/
theorem mextDerivₗ_covectorComplexStructure_mul_apply_of_eq_zero
    {ρ q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} (hq : q x = 0) (hdq : mvfderiv 𝓘(ℝ, E) q x = 0) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (ρ * q))))).val x =
      ρ x • (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction q)))).val x := by
  -- `ρ q` and `ρ(x) q` have the same Levi form at `x`.
  rw [mextDerivₗ_covectorComplexStructure_val_eq_of_manifoldLeviForm_eq (g := ρ x • q),
    SmoothForm.ofFunction_smul, map_smul, map_smul, map_smul]
  · exact SmoothBundleForm.smul_apply _ _ x
  · rw [ContMDiffMap.coe_mul, ContMDiffMap.coe_smul, manifoldLeviForm_smul]
    exact manifoldLeviForm_mul_of_eq_zero_of_mvfderiv_eq_zero
      (ρ.contMDiff.contMDiffAt.of_le (by simp)) (q.contMDiff.contMDiffAt.of_le (by simp)) hq hdq

/-- **Strict plurisubharmonicity is positivity of `ω_f`.** A smooth real function `f` on a complex
manifold is strictly plurisubharmonic at `x` iff `0 < ω_f(v, i v)` at `x` for every `v ≠ 0`,
where `ω_f = d(-df ∘ J)`. -/
theorem isManifoldStrictlyPlurisubharmonicAt_iff_forall_pos (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) :
    IsManifoldStrictlyPlurisubharmonicAt E f x ↔ ∀ v : E, v ≠ 0 →
      0 < (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).val x ![v, Complex.I • v] := by
  simp only [isManifoldStrictlyPlurisubharmonicAt_iff,
    mextDerivₗ_covectorComplexStructure_apply_I_smul]
  exact forall₂_congr fun _ _ ↦ by constructor <;> intro h <;> linarith

/-! ### The metric `g_f(v, w) = ω_f(v, J w)` -/

/-- The **metric of `f`** at `x`: the real bilinear form `g_f(v, w) = ω_f(v, J w)` on the
tangent space `E` at `x`, where `ω_f = d(-df ∘ J)` and `J` is the complex structure of `M`. It
is `4 Re L_f(v, w)`, with `L_f` the Levi form of `f` (`SymplecticGeometry.leviMetric_apply_eq`),
it is symmetric (`SymplecticGeometry.isSymm_leviMetric`), and it is positive definite where `f`
is strictly plurisubharmonic (`SymplecticGeometry.leviMetric_apply_self_pos`). -/
def leviMetric (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) : LinearMap.BilinForm ℝ E :=
  -- The tangent space at `x` is `E`; the form is stated on `E` so that it applies to `v : E`.
  (((mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).bilinFormAt x).compl₂
    ((ofComplexManifold E M).toEndomorphism x).toLinearMap :
      LinearMap.BilinForm ℝ (TangentSpace 𝓘(ℝ, E) x))

theorem leviMetric_apply (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (v w : E) :
    leviMetric f x v w = SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))) x v
      ((ofComplexManifold E M).toEndomorphism x w) := by
  -- `leviMetric f x` is the form `bilinFormAt` of `ω_f` composed with `J`, read on `E`.
  exact SmoothForm.bilinFormAt_apply _ x v _

/-- `g_f(v, w) = 4 Re L_f(v, w)`, where `L_f` is the Levi form of `f` at `x`. -/
theorem leviMetric_apply_eq (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) (v w : E) :
    leviMetric f x v w = 4 * (manifoldLeviForm E f x v w).re := by
  -- `v` and `w` are read as tangent vectors at `x`, the type of `SmoothBundleForm.eval₂_apply`.
  have h (v w : TangentSpace 𝓘(ℝ, E) x) := (SmoothBundleForm.eval₂_apply _ x v _).trans
    (mextDerivₗ_covectorComplexStructure_apply_toEndomorphism f x v w)
  exact (leviMetric_apply f x v w).trans (h v w)

/-- `g_f` is symmetric, `g_f(v, w) = g_f(w, v)`, since the Levi form of `f` is Hermitian. -/
theorem isSymm_leviMetric (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) : (leviMetric f x).IsSymm := by
  refine LinearMap.BilinForm.isSymm_def.2 fun v w ↦ ?_
  rw [leviMetric_apply_eq, leviMetric_apply_eq,
    ← (isSymm_manifoldLeviForm (f.contMDiff.contMDiffAt.of_le (by simp))).eq v w]
  simp

/-- Where `f` is strictly plurisubharmonic, `g_f(v, v) > 0` for every `v ≠ 0`. -/
theorem leviMetric_apply_self_pos {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M}
    (hf : IsManifoldStrictlyPlurisubharmonicAt E f x) {v : E} (hv : v ≠ 0) :
    0 < leviMetric f x v v := by
  rw [leviMetric_apply_eq]
  have := isManifoldStrictlyPlurisubharmonicAt_iff.1 hf v hv
  positivity

/-- **Strict plurisubharmonicity gives positivity of `ω_f` on `(v, J v)`, as a bilinear form.** If
a smooth real function `f` on a complex manifold is strictly plurisubharmonic at `x`, then the
bilinear form of `ω_f = d(-df ∘ J)` at `x` is positive on `(v, J_x v)` for every nonzero tangent
vector `v` at `x`. -/
theorem _root_.TauCeti.IsManifoldStrictlyPlurisubharmonicAt.pos_bilinFormAt
    {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} (hf : IsManifoldStrictlyPlurisubharmonicAt E f x)
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ≠ 0) :
    0 < (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))).bilinFormAt x v
      ((ofComplexManifold E M).almostComplexStructureAt x v) := by
  have h := leviMetric_apply f x v v ▸ leviMetric_apply_self_pos hf hv
  simpa [SmoothForm.bilinFormAt_apply] using h

/-- **The form of a strictly plurisubharmonic function is Kähler.** If a smooth real function `f`
on a complex manifold is strictly plurisubharmonic at every point, then `ω_f = d(-df ∘ J)` is a
Kähler form for the complex structure of `M`. -/
theorem isKahler_mextDerivₗ_covectorComplexStructure [FiniteDimensional ℂ E]
    {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E f x) :
    SmoothTwoForm.IsKahler (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))) (ofComplexManifold E M) := by
  have hω := coe_mextDerivₗ_covectorComplexStructure_eq_two_smul_ddbarForm (u := f)
    (SmoothForm.ofFunction f) fun y ↦ congrFun (SmoothForm.ofFunction_apply_zero f) y
  refine SmoothTwoForm.isKahler_ofComplexManifold_iff.2
    ⟨SmoothForm.isClosed_mextDerivₗ _, ⟨SmoothTwoForm.invariant_iff.2 fun x v w ↦ ?_,
      SmoothTwoForm.tames_iff.2 fun x v hv ↦
        leviMetric_apply f x v v ▸ leviMetric_apply_self_pos (hf x) hv⟩⟩
  simp only [SmoothBundleForm.eval₂_apply]
  rw [toEndomorphism_ofComplexManifold_apply (E := E) x v,
    toEndomorphism_ofComplexManifold_apply (E := E) x w, hω]
  simpa using ddbarForm_apply_I_smul (E := E) f x v w

/-- **Strict plurisubharmonicity at a point makes `ω_f` nondegenerate there.** If a smooth real
function `f` on a finite-dimensional complex manifold is strictly plurisubharmonic at `x`, then
the flat map of `ω_f = d(-df ∘ J)` at `x` is invertible. -/
theorem isInvertible_flat_mextDerivₗ_covectorComplexStructure [FiniteDimensional ℂ E]
    {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} (hf : IsManifoldStrictlyPlurisubharmonicAt E f x) :
    (SmoothTwoForm.flat (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))) x).IsInvertible := by
  -- `ω_f` tames `J` at `x`, so it is nondegenerate there.
  exact SmoothTwoForm.isInvertible_flat_iff.2 <| LinearMap.BilinForm.nondegenerate_of_apply_pos
    (J := (ofComplexManifold E M).almostComplexStructureAt x) fun _ hv ↦ hf.pos_bilinFormAt hv

/-- **The form of a strictly plurisubharmonic potential is Kähler.** If a smooth real function
`f` on a complex manifold is strictly plurisubharmonic at every point, then its form
`(1/4) d(-df ∘ J)` is a Kähler form for the complex structure of `M`. -/
theorem isKahler_potentialForm [FiniteDimensional ℂ E]
    {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E f x) :
    SmoothTwoForm.IsKahler ((ofComplexManifold E M).potentialForm (SmoothForm.ofFunction f))
      (ofComplexManifold E M) := by
  rw [potentialForm_def]
  exact (isKahler_mextDerivₗ_covectorComplexStructure hf).smul _ (by norm_num)

/-! ### Composition with the exponential -/

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- If `f` is strictly plurisubharmonic at `x`, so is `exp ∘ f`. -/
theorem _root_.TauCeti.IsManifoldStrictlyPlurisubharmonicAt.exp_comp {f : M → ℝ} {x : M}
    (h : IsManifoldStrictlyPlurisubharmonicAt E f x) (hf : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x) :
    IsManifoldStrictlyPlurisubharmonicAt E (Real.exp ∘ f) x :=
  h.scalar_comp Real.contDiff_exp.contDiffAt hf (by simp [Real.exp_pos])
    (by simp [(Real.exp_pos _).le])

/-! ### Restriction to an open subset -/

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- If `f` is strictly plurisubharmonic at a point `x` of an open subset `U`, then so is its
restriction `f ∘ Subtype.val` to `U`. No smoothness of `f` is assumed: the preferred chart of `U`
at `x` is the restriction of the chart of `M` at `x` (`TopologicalSpace.Opens.chartAt_eq`), so
the two coordinate expressions of `f` agree near the image of `x`. -/
theorem _root_.TauCeti.IsManifoldStrictlyPlurisubharmonicAt.comp_subtypeVal {f : M → ℝ}
    {U : TopologicalSpace.Opens M} {x : U} (h : IsManifoldStrictlyPlurisubharmonicAt E f x) :
    IsManifoldStrictlyPlurisubharmonicAt E (f ∘ Subtype.val) x := by
  have e : chartAt E (x : M) (x : M) = chartAt E x x := by
    simp [TopologicalSpace.Opens.chartAt_eq]
  rw [isManifoldStrictlyPlurisubharmonicAt_iff] at h ⊢
  rwa [manifoldLeviForm_def, ← e, Function.comp_assoc,
    ← leviForm_congr_of_eventuallyEq
      ((TopologicalSpace.Opens.chartAt_subtypeVal_symm_eventuallyEq U).fun_comp f),
    ← manifoldLeviForm_def]

/-! ### Stein functions -/

variable (E) in
/-- A **Stein function** on a complex manifold `M` modelled on `E`: a smooth real function that is
proper, bounded below and strictly plurisubharmonic at every point. -/
structure IsSteinFunction (φ : M → ℝ) : Prop where
  /-- A Stein function is smooth on the underlying real manifold. -/
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ φ
  /-- A Stein function is proper. -/
  isProperMap : IsProperMap φ
  /-- A Stein function is bounded below. -/
  bddBelow : BddBelow (range φ)
  /-- A Stein function is strictly plurisubharmonic at every point. -/
  isStrictlyPlurisubharmonic : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E φ x

namespace IsSteinFunction

variable {φ : M → ℝ}

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- A Stein function is continuous. -/
theorem continuous (hφ : IsSteinFunction E φ) : Continuous φ :=
  hφ.contMDiff.continuous

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The sublevel sets `{x | φ x ≤ a}` of a Stein function are compact. -/
theorem isCompact_setOf_le (hφ : IsSteinFunction E φ) (a : ℝ) : IsCompact {x | φ x ≤ a} :=
  hφ.isProperMap.isCompact_preimage_Iic hφ.bddBelow a

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- The regions `φ ⁻¹' Icc a b` of a Stein function are compact, since it is proper. -/
theorem isCompact_preimage_Icc (hφ : IsSteinFunction E φ) (a b : ℝ) :
    IsCompact (φ ⁻¹' Icc a b) :=
  hφ.isProperMap.isCompact_preimage isCompact_Icc

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
variable (E) in
/-- Every function on an empty manifold is a Stein function. -/
theorem of_isEmpty [IsEmpty M] (φ : M → ℝ) : IsSteinFunction E φ :=
  ⟨isEmptyElim, continuous_of_discreteTopology.isProperMap, by simp, isEmptyElim⟩

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Composing a Stein function with a smooth `h : ℝ → ℝ` with `h' > 0` and `h'' ≥ 0` gives a
Stein function. -/
theorem comp (hφ : IsSteinFunction E φ) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hh₁ : ∀ t, 0 < deriv h t) (hh₂ : ∀ t, 0 ≤ iteratedDeriv 2 h t) :
    IsSteinFunction E (h ∘ φ) where
  contMDiff := hh.contMDiff.comp hφ.contMDiff
  isProperMap := by
    -- A convex `h` with `h' > 0` tends to `∞`.
    have hd : Differentiable ℝ h := hh.differentiable (by simp)
    have hconv : ConvexOn ℝ univ h :=
      convexOn_univ_of_iteratedDeriv_two_nonneg (hh.of_le (by simp)) hh₂
    have hh_tendsto := ConvexOn.tendsto_atTop_of_hasDerivWithinAt_Ioi_pos (x := 0)
      (hconv.subset (subset_univ _) (convex_Ici 0)) (hd 0).hasDerivAt.hasDerivWithinAt (hh₁ 0)
    exact hφ.isProperMap.comp_of_tendsto_atTop hφ.bddBelow hh.continuous hh_tendsto
  bddBelow := hφ.bddBelow.range_comp_left (strictMono_of_deriv_pos hh₁).monotone
  isStrictlyPlurisubharmonic x :=
    (hφ.isStrictlyPlurisubharmonic x).scalar_comp (hh.contDiffAt.of_le (by simp))
      (hφ.contMDiff.contMDiffAt.of_le (by simp)) (hh₁ _) (hh₂ _)

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- If `φ` is a Stein function, so is `exp ∘ φ`. -/
theorem exp_comp (hφ : IsSteinFunction E φ) : IsSteinFunction E (Real.exp ∘ φ) :=
  hφ.comp Real.contDiff_exp (fun t ↦ by simp [Real.exp_pos]) fun t ↦ by
    simp [(Real.exp_pos t).le]

end IsSteinFunction

omit [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Let `ψ` be a smooth negative function, strictly plurisubharmonic at every point, whose sets
`{ψ ≤ -ε}` are compact for every `ε > 0`. Then `-log (-ψ)` is a Stein function. -/
theorem isSteinFunction_neg_log_neg {ψ : M → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ ψ) (hneg : ∀ x, ψ x < 0)
    (hpsh : ∀ x, IsManifoldStrictlyPlurisubharmonicAt E ψ x)
    (hK : ∀ ε > 0, IsCompact (ψ ⁻¹' Iic (-ε))) :
    IsSteinFunction E fun x ↦ -Real.log (-ψ x) := by
  -- The function is `h ∘ ψ` for `h s = -log (0 - s)`, smooth and convex increasing on `s < 0`.
  have hcomp : (fun x ↦ -Real.log (-ψ x)) = (fun s ↦ -Real.log (0 - s)) ∘ ψ := by
    ext x; simp
  have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ fun x ↦ -Real.log (-ψ x) := by
    rw [hcomp]
    exact fun x ↦ (Real.contDiffAt_neg_log_sub (hneg x)).comp_contMDiffAt (hψ x)
  -- Each sublevel set `{-log (-ψ) ≤ a}` lies in the compact set `{ψ ≤ -exp (-a)}`.
  have hsub (a : ℝ) : IsCompact ((fun x ↦ -Real.log (-ψ x)) ⁻¹' Iic a) := by
    refine (hK _ (Real.exp_pos (-a))).of_isClosed_subset
      (isClosed_Iic.preimage hsmooth.continuous) fun x hx ↦ ?_
    simpa using (Real.neg_log_sub_le_iff (c := 0) (hneg x)).1 (by simpa using hx)
  refine ⟨hsmooth, isProperMap_of_isCompact_preimage_Iic hsmooth.continuous hsub, ?_, fun x ↦ ?_⟩
  · -- A continuous function with compact sublevel sets attains its minimum.
    rcases isEmpty_or_nonempty M with _ | ⟨⟨x₀⟩⟩
    · simp
    obtain ⟨x, hx⟩ := hsmooth.continuous.exists_forall_le' x₀ <|
      Filter.mem_of_superset (hsub _).compl_mem_cocompact fun y hy ↦ (not_le.1 hy).le
    exact ⟨_, forall_mem_range.2 hx⟩
  · have h₁ : 0 < deriv (fun s ↦ -Real.log (0 - s)) (ψ x) := by
      rw [(Real.hasDerivAt_neg_log_sub (hneg x)).deriv]
      exact inv_pos.2 (sub_pos.2 (hneg x))
    rw [hcomp]
    exact (hpsh x).scalar_comp (Real.contDiffAt_neg_log_sub (hneg x)) ((hψ x).of_le (by simp)) h₁
      (by rw [Real.iteratedDeriv_two_neg_log_sub]; positivity)

namespace IsSteinFunction

variable {φ : M → ℝ}

/-- **Morse perturbation of a Stein function.** On a Hausdorff complex manifold, every Stein
function `φ` is within `C⁰` distance `1` of a Stein Morse function whose critical points have
real Morse index at most `dim_ℂ E`. -/
theorem exists_isMorse [FiniteDimensional ℂ E] [T2Space M] (hφ : IsSteinFunction E φ) :
    ∃ g : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, IsMorse 𝓘(ℝ, E) g ∧ IsSteinFunction E g ∧
      (∀ x ∈ criticalPoints 𝓘(ℝ, E) g, manifoldMorseIndex 𝓘(ℝ, E) g x ≤ finrank ℂ E) ∧
      ∀ x, |g x - φ x| < 1 := by
  obtain ⟨g, hgm, hgp, hgb, hgs, hgi, hgφ⟩ :=
    exists_isMorse_isProperMap_bddBelow_isManifoldStrictlyPlurisubharmonicAt hφ.contMDiff
      hφ.isProperMap hφ.bddBelow hφ.isStrictlyPlurisubharmonic
  exact ⟨g, hgm, ⟨g.contMDiff, hgp, hgb, hgs⟩, hgi, hgφ⟩

/-! ### The Kähler form of a Stein function -/

variable [FiniteDimensional ℂ E]

/-- **The Kähler form of a Stein function.** For a Stein function `f`, the two-form
`ω_f = d(-df ∘ J)` is a Kähler form for the complex structure of `M`. -/
theorem isKahler {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : IsSteinFunction E f) :
    SmoothTwoForm.IsKahler (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))) (ofComplexManifold E M) :=
  isKahler_mextDerivₗ_covectorComplexStructure hf.isStrictlyPlurisubharmonic

/-- For a Stein function `f`, the two-form `ω_f = d(-df ∘ J)` is symplectic. -/
theorem isSymplectic {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} (hf : IsSteinFunction E f) :
    SmoothTwoForm.IsSymplectic (mextDerivₗ 𝓘(ℝ, E) 1
      ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction f)))) :=
  hf.isKahler.isSymplectic

end IsSteinFunction

/-- **The squared norm is a Stein function** on a finite-dimensional complex inner product
space. -/
theorem isSteinFunction_norm_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] : IsSteinFunction V fun z : V ↦ ‖z‖ ^ 2 where
  contMDiff := by
    let : InnerProductSpace ℝ V := InnerProductSpace.rclikeToReal ℂ V
    exact (contDiff_norm_sq ℝ).contMDiff
  isProperMap := by simpa using isProperMap_norm_sq_sub (0 : V)
  bddBelow := ⟨0, by rintro _ ⟨z, rfl⟩; positivity⟩
  isStrictlyPlurisubharmonic z := by
    have h := (isManifoldStrictlyPlurisubharmonicAt_norm_sq_sub_comp_iff (E := V) (a := 0)
      (i := id) (x := z) contMDiffAt_id).2
      (by simpa using (NormedSpace.fromTangentSpace z).injective)
    simpa using h

end SymplecticGeometry

end
