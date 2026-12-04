/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
public import SymplecticGeometry.Analysis.InnerProductSpace.NormalHessian
public import TauCeti.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.Complex.AlmostComplexStructure
import SymplecticGeometry.LinearAlgebra.TotallyReal.NormalHessian
import SymplecticGeometry.Analysis.Normed.Operator.Bilinear
import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.LinearAlgebra.Complex.Module

/-!
# Adding a function with a normal Hessian to `φ₁`

Let `M` be a complex manifold with complex structure `J`, and for a smooth real function `f` write
`ω_f = d(-df ∘ J)`. Fix a point `x`, a real linear map `n` from the tangent space at `x` to a real
inner product space `G`, and a tangent vector `v` with `n v = 0` and `n (J v) ≠ 0`. Let `q` be a
smooth function whose Hessian at `x` is `N(n a, n b)`, with `N = normalHessian (n (J v)) γ R`.

The first result computes `ω_q(v, J w) = γ (n (J w))` at `x`, for every `w`. So adding `q` to a
function `φ₁` shifts `w ↦ ω(v, J w)` at `x` by `γ (n (J w))`. The second result uses this when
`dq = 0` at `x` and `γ (n (J w))` is the defect `dφ₁(w) - ω_φ₁(v, J w)`: then
`ω_(φ₁ + q)(v, J w) = d(φ₁ + q)(w)` for all `w`, the hypothesis of
`dCLiouvilleField_eq_of_forall` for `φ₁ + q` that makes `v` its Liouville field at `x`.

The computation: `ω_f(v, J w) = 4 Re L_f(v, w)`
(`mextDerivₗ_covectorComplexStructure_apply_toEndomorphism`), the Levi form is additive
(`TauCeti.manifoldLeviForm_add`), and `4 Re L_q(v, w) = Hess q(v, w) + Hess q(i v, i w)` at any
point (`TauCeti.re_manifoldLeviForm_apply`). The first term vanishes since `n v = 0`, and the
second is `N(n (i v), n (i w)) = γ (n (i w))` by `normalHessian_apply_left`.

The third result is about positivity rather than the Liouville field. Over a compact set `K` in
the source of the chart at `x₀`, with data `n`, `v`, `γ` read in that chart and continuous on `K`,
with `ker n` totally real and `ω_φ₁(v, J v) + γ (n (J v)) > 0`, every `q` with such a Hessian
makes `φ₁ + q` strictly plurisubharmonic at the points of `K` once `R` is large. Written with the
second derivative `H` of `φ₁` in the chart, `4 Re L_φ₁(a, a)` is `ω₁(a, i a)` for the
antisymmetric form `ω₁(a, b) = H(i a, b) - H(a, i b)`, continuous on `K`, and
`IsCompact.eventually_forall_pos_add_normalHessian` gives one `R` for all of `K`.

This is a step of the proof of Cieliebak–Eliashberg, Lemma 8.7.

## Main results

* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_apply_toEndomorphism_eq_normalHessian`:
  `ω_q(v, J w) = γ (n (J w))` at `x`.
* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_add_apply_toEndomorphism_eq_mvfderiv`:
  `ω_(φ₁ + q)(v, J w) = d(φ₁ + q)(w)` at `x`, under the conditions above.
* `IsCompact.eventually_forall_isManifoldStrictlyPlurisubharmonicAt_add`: `φ₁ + q` is strictly
  plurisubharmonic on `K` for large `R`, under the conditions above.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 8.7
-/

public section

noncomputable section

open Filter

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TauCeti TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- **`ω_q(v, J ·)` for a function with a normal Hessian.** Let `n` be a real linear map from the
tangent space at `x` to a real inner product space, and `v` a tangent vector at `x` with `n v = 0`
and `n (J v) ≠ 0`. If the smooth function `q` has Hessian `normalHessian (n (J v)) γ R (n a) (n b)`
at `x`, then `ω_q(v, J w) = γ (n (J w))` at `x` for every `w`, where `ω_q = d(-dq ∘ J)`. -/
theorem mextDerivₗ_covectorComplexStructure_apply_toEndomorphism_eq_normalHessian
    {q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} {n : TangentSpace 𝓘(ℝ, E) x →L[ℝ] G}
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : n v = 0)
    (hJv : n ((ofComplexManifold E M).toEndomorphism x v) ≠ 0) {γ : G →L[ℝ] ℝ} {R : ℝ}
    (hq : ∀ a b, criticalHessian 𝓘(ℝ, E) q x a b =
      normalHessian (n ((ofComplexManifold E M).toEndomorphism x v)) γ R (n a) (n b))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction q)))).val x
        ![v, (ofComplexManifold E M).toEndomorphism x w] =
      γ (n ((ofComplexManifold E M).toEndomorphism x w)) := by
  -- `4 Re L_q(v, w) = Hess q(v, w) + Hess q(i v, i w)`; the first term vanishes since `n v = 0`.
  have h₁ := hq v w
  rw [hv, map_zero, zero_apply] at h₁
  have h₂ := hq ((ofComplexManifold E M).toEndomorphism x v)
    ((ofComplexManifold E M).toEndomorphism x w)
  rw [normalHessian_apply_left hJv, toEndomorphism_ofComplexManifold_apply,
    toEndomorphism_ofComplexManifold_apply] at h₂
  have h₃ (a b : E) : 4 * (manifoldLeviForm E q x a b).re = criticalHessian 𝓘(ℝ, E) q x a b +
      criticalHessian 𝓘(ℝ, E) q x (Complex.I • a) (Complex.I • b) := by
    rw [re_manifoldLeviForm_apply]
    ring
  rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism, h₃ v w,
    toEndomorphism_ofComplexManifold_apply]
  linarith

/-- **Correcting `ω(v, J ·)` by a function with a normal Hessian.** Let `n` be a real linear map
from the tangent space at `x` to a real inner product space, and `v` a tangent vector at `x` with
`n v = 0` and `n (J v) ≠ 0`. Let the smooth function `q` have zero differential and Hessian
`normalHessian (n (J v)) γ R (n a) (n b)` at `x`, where `γ (n (J w)) = dφ₁(w) - ω_φ₁(v, J w)` for
every `w`. Then `ω_(φ₁ + q)(v, J w) = d(φ₁ + q)(w)` at `x` for every `w`, where
`ω_f = d(-df ∘ J)`. -/
theorem mextDerivₗ_covectorComplexStructure_add_apply_toEndomorphism_eq_mvfderiv
    {φ₁ q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯} {x : M} {n : TangentSpace 𝓘(ℝ, E) x →L[ℝ] G}
    {v : TangentSpace 𝓘(ℝ, E) x} (hv : n v = 0)
    (hJv : n ((ofComplexManifold E M).toEndomorphism x v) ≠ 0) {γ : G →L[ℝ] ℝ} {R : ℝ}
    (hγ : ∀ w, γ (n ((ofComplexManifold E M).toEndomorphism x w)) =
      mvfderiv 𝓘(ℝ, E) φ₁ x w -
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val x
          ![v, (ofComplexManifold E M).toEndomorphism x w])
    (hdq : mvfderiv 𝓘(ℝ, E) q x = 0)
    (hq : ∀ a b, criticalHessian 𝓘(ℝ, E) q x a b =
      normalHessian (n ((ofComplexManifold E M).toEndomorphism x v)) γ R (n a) (n b))
    (w : TangentSpace 𝓘(ℝ, E) x) :
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction (φ₁ + q))))).val x
        ![v, (ofComplexManifold E M).toEndomorphism x w] =
      mvfderiv 𝓘(ℝ, E) (φ₁ + q) x w := by
  have hC (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x :=
    f.contMDiff.contMDiffAt.of_le (by simp)
  have hD (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f x :=
    f.contMDiff.mdifferentiableAt (by simp)
  have hqω := mextDerivₗ_covectorComplexStructure_apply_toEndomorphism_eq_normalHessian hv hJv hq w
  have hγw := hγ w
  rw [mextDerivₗ_covectorComplexStructure_apply_toEndomorphism] at hqω hγw ⊢
  -- The Levi form and the differential are additive, and `dq = 0` at `x`.
  have hadd (a b : E) : (manifoldLeviForm E (φ₁ + q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) x a b).re =
      (manifoldLeviForm E φ₁ x a b).re + (manifoldLeviForm E q x a b).re := by
    rw [ContMDiffMap.coe_add, manifoldLeviForm_add (hC _) (hC _), LinearMap.add_apply,
      LinearMap.add_apply, Complex.add_re]
  rw [hadd v w, ContMDiffMap.coe_add, mvfderiv_add (hD _) (hD _), hdq, add_zero]
  linarith

/-- **Strict plurisubharmonicity of `φ₁ + q` for a normal Hessian, uniformly over a compact set.**
Let `K` be a compact subset of the source of the chart at `x₀`, and write `T x` for the tangent
coordinate change from the chart at `x₀` to the chart at `x`. Over `K`, let `n x : E →L[ℝ] G` be
real linear maps whose kernels are totally real for multiplication by `i`, `v x ≠ 0` vectors in
those kernels, and `γ x` covectors on `G`, all continuous on `K`, read in the chart at `x₀`.
Suppose that `ω_φ₁(T x (v x), J (T x (v x))) + γ x (n x (i v x)) > 0` on `K`, where
`ω_f = d(-df ∘ J)`. Then for every large `R`, at every `x ∈ K`, each smooth `q` whose Hessian at
`x` reads `normalHessian (n x (i v x)) (γ x) R (n x a) (n x b)` on `T x a` and `T x b` makes
`φ₁ + q` strictly plurisubharmonic at `x`. -/
theorem _root_.IsCompact.eventually_forall_isManifoldStrictlyPlurisubharmonicAt_add
    [FiniteDimensional ℂ E] {K : Set M} (hK : IsCompact K) {x₀ : M}
    (hKx₀ : K ⊆ (chartAt E x₀).source) (φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    {n : M → E →L[ℝ] G} {v : M → E} {γ : M → G →L[ℝ] ℝ}
    (hc : ContinuousOn (fun x ↦ (n x, v x, γ x)) K)
    (hT : ∀ x ∈ K, IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      (LinearMap.ker (n x : E →ₗ[ℝ] G)))
    (hv : ∀ x ∈ K, v x ∈ LinearMap.ker (n x : E →ₗ[ℝ] G) ∧ v x ≠ 0)
    (hline : ∀ x ∈ K, 0 <
      (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val x
        ![tangentCoordChange 𝓘(ℂ, E) x₀ x x (v x),
          (ofComplexManifold E M).toEndomorphism x (tangentCoordChange 𝓘(ℂ, E) x₀ x x (v x))] +
        γ x (n x (Complex.I • v x))) :
    ∀ᶠ R in atTop, ∀ x ∈ K, ∀ q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ a b, criticalHessian 𝓘(ℝ, E) q x (tangentCoordChange 𝓘(ℂ, E) x₀ x x a)
          (tangentCoordChange 𝓘(ℂ, E) x₀ x x b) =
        normalHessian (n x (Complex.I • v x)) (γ x) R (n x a) (n x b)) →
      IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + q) x := by
  set c := chartAt E x₀
  have hca : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ∞ M := IsManifold.chart_mem_maximalAtlas x₀
  have hC (f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) (x : M) : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) 2 f x :=
    f.contMDiff.contMDiffAt.of_le (by simp)
  -- The second derivative `H` of `φ₁` read in the chart at `x₀`, continuous and symmetric.
  set H : M → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ fderiv ℝ (fderiv ℝ (φ₁ ∘ c.symm)) (c x)
  have hg {x : M} (hx : x ∈ c.source) : ContDiffAt ℝ ∞ (φ₁ ∘ c.symm) (c x) :=
    φ₁.contMDiff.contMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ hca) hx
  have hH : ContinuousOn H c.source := fun x hx ↦
    (((hg hx).fderiv_right (m := 1) (by simp)).fderiv_right (m := 0)
      (by simp)).continuousAt.comp_continuousWithinAt (c.continuousOn x hx)
  have hsymm {x : M} (hx : x ∈ c.source) (a b : E) : H x a b = H x b a :=
    ((hg hx).isSymmSndFDerivAt (by simp)) a b
  -- `ω₁ x a b = H x (i a) b - H x a (i b)`, which is `ω_φ₁` in the chart at `x₀`.
  let J : E →L[ℝ] E := (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
  have hJ (a : E) : J a = Complex.I • a := by simp [J]
  set ω₁ : M → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦
    (H x).bilinearComp J (.id ℝ E) - (H x).bilinearComp (.id ℝ E) J
  have hω₁ (x : M) (a b : E) : ω₁ x a b = H x (Complex.I • a) b - H x a (Complex.I • b) := by
    simp [ω₁, hJ]
  have hω₁I (x : M) (a : E) :
      ω₁ x a (Complex.I • a) = H x a a + H x (Complex.I • a) (Complex.I • a) := by
    rw [hω₁, Complex.I_smul_I_smul, map_neg, sub_neg_eq_add, add_comm]
  have hre {x : M} (hx : x ∈ c.source) (a : E) :
      4 * (manifoldLeviForm E φ₁ x (tangentCoordChange 𝓘(ℂ, E) x₀ x x a)
        (tangentCoordChange 𝓘(ℂ, E) x₀ x x a)).re = ω₁ x a (Complex.I • a) := by
    rw [manifoldLeviForm_tangentCoordChange hx (hC φ₁ x), re_leviForm_apply, hω₁I]
    ring
  have hωc : ContinuousOn ω₁ K :=
    ((hH.clm_bilinearComp continuousOn_const continuousOn_const).sub
      (hH.clm_bilinearComp continuousOn_const continuousOn_const)).mono hKx₀
  have hpos := hK.eventually_forall_pos_add_normalHessian (hωc.prodMk hc)
    (fun x hx a b ↦ by rw [hω₁, hω₁, hsymm (hKx₀ hx) a, hsymm (hKx₀ hx) (Complex.I • a)]; ring)
    hT hv fun x hx ↦ by
      have h := hline x hx
      have e := mextDerivₗ_covectorComplexStructure_apply_toEndomorphism φ₁ x
        (tangentCoordChange 𝓘(ℂ, E) x₀ x x (v x)) (tangentCoordChange 𝓘(ℂ, E) x₀ x x (v x))
      rw [hre (hKx₀ hx)] at e
      linarith
  filter_upwards [hpos] with R hR x hx q hq
  rw [isManifoldStrictlyPlurisubharmonicAt_iff_of_mem_maximalAtlas
    (IsManifold.maximalAtlas_subset_of_le (by simp) hca) (hKx₀ hx) (hC (φ₁ + q) x),
    isStrictlyPlurisubharmonicAt_iff]
  intro a ha
  rw [← manifoldLeviForm_tangentCoordChange (hKx₀ hx) (hC (φ₁ + q) x), ContMDiffMap.coe_add,
    manifoldLeviForm_add (hC φ₁ x) (hC q x), LinearMap.add_apply, LinearMap.add_apply,
    Complex.add_re, re_manifoldLeviForm_apply (f := q), ← map_smul, hq, hq]
  have := hre (hKx₀ hx) a
  have := hR x hx a ha
  linarith

end SymplecticGeometry

end
