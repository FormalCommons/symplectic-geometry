/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Complex.Plurisubharmonic
public import SymplecticGeometry.Analysis.InnerProductSpace.NormalHessian
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Analysis.Normed.Module.Multilinear.Curry
import SymplecticGeometry.Geometry.Manifold.Complex.AlmostComplexStructure
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.TotallyReal
import SymplecticGeometry.Geometry.Manifold.Immersion.Chart
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.LinearAlgebra.TotallyReal.NormalHessian
import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart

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
makes `φ₁ + q` strictly plurisubharmonic at the points of `K` once `R` is large. In the chart,
`4 Re L_φ₁(a, a)` is `ω₁(a, i a)` for the form `ω₁ = 4 Im L_φ₁` (`TauCeti.imLeviFormCLM`), which
is antisymmetric since `L_φ₁` is Hermitian and continuous on `K` by
`TauCeti.continuousOn_imLeviFormCLM`. Then `IsCompact.eventually_forall_pos_add_normalHessian`
gives one `R` for all of `K`.

The fourth result chooses `γ` (as `Γ s`) and `n (J v)` smoothly along the image of an
immersion `ι`, as functions of the tangential coordinate `s` of a slice chart `ψ`
(`IsImmersionAtOfComplement`, with `L = h.equiv` and `n_p u = (L⁻¹ (dψ_p u)).2`), so that the
family of normal Hessians is smooth in `s`. Write `α = dφ₁ - ω_φ₁(v, J ·)`. If `X` is a tangent
vector with `n X = n (J w)`, then `J w - X` is tangent to the image of `ι`, and
`w + J X = -J (J w - X)`; since `α` vanishes on `J dι` (by `dφ₁ (J dι ·) = 0` and since `ω_φ₁`
vanishes on the image of `dι`), we get `α (w) = α (-J X)`.
Taking `X = dψ⁻¹ (L (0, u))` for `u = n (J w)` gives
`Γ s u = α (-J dψ⁻¹ (L (0, u)))`, which needs no total reality; total reality at `x₀` only makes
`n (J v) ≠ 0`. Read in `ψ`, the complex structure is Tau Ceti's
`TauCeti.SmoothAlmostComplexStructure.chartPushforward`, smooth by
`TauCeti.SmoothAlmostComplexStructure.contDiffOn_chartPushforward`, and `dφ₁` and `ω_φ₁` are
pullbacks along `ψ⁻¹`, smooth by `TauCeti.SmoothForm.contDiffOn_mpullback`; the slice point over
`s` is `ψ⁻¹ (L (s, 0))`.

This is a step of the proof of Cieliebak–Eliashberg, Lemma 8.7.

## Main results

* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_apply_toEndomorphism_eq_normalHessian`:
  `ω_q(v, J w) = γ (n (J w))` at `x`.
* `SymplecticGeometry.mextDerivₗ_covectorComplexStructure_add_apply_toEndomorphism_eq_mvfderiv`:
  `ω_(φ₁ + q)(v, J w) = d(φ₁ + q)(w)` at `x`, under the conditions above.
* `IsCompact.eventually_forall_isManifoldStrictlyPlurisubharmonicAt_add`: `φ₁ + q` is strictly
  plurisubharmonic on `K` for large `R`, under the conditions above.
* `Manifold.IsImmersionAtOfComplement.exists_contDiffOn_normalCovector`: a smooth choice of `γ`
  and of `n (J v)` along the image of an immersion, in the tangential coordinate of a slice chart.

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
  have hg {x : M} (hx : x ∈ c.source) : ContDiffAt ℝ ∞ (φ₁ ∘ c.symm) (c x) :=
    φ₁.contMDiff.contMDiffAt.contDiffAt_comp_symm_of_mem_maximalAtlas
      (IsManifold.maximalAtlas_subset_restrictScalars ℝ hca) hx
  -- `ω₁ x = 4 Im L_φ₁`, read in the chart at `x₀`: this is `ω_φ₁` in that chart.
  set ω₁ : M → E →L[ℝ] E →L[ℝ] ℝ := fun x ↦ (4 : ℝ) • imLeviFormCLM (φ₁ ∘ c.symm) (c x)
  have hre {x : M} (hx : x ∈ c.source) (a : E) :
      4 * (manifoldLeviForm E φ₁ x (tangentCoordChange 𝓘(ℂ, E) x₀ x x a)
        (tangentCoordChange 𝓘(ℂ, E) x₀ x x a)).re = ω₁ x a (Complex.I • a) := by
    rw [manifoldLeviForm_tangentCoordChange hx (hC φ₁ x)]
    simp [ω₁, c]
  have hωc : ContinuousOn ω₁ K := by
    refine (((continuousOn_imLeviFormCLM c.open_target fun y hy ↦ ?_).comp c.continuousOn
      c.mapsTo).const_smul (4 : ℝ)).mono hKx₀
    have h := hg (c.map_target hy)
    rw [c.right_inv hy] at h
    exact (h.of_le (by simp)).contDiffWithinAt
  have hpos := hK.eventually_forall_pos_add_normalHessian (hωc.prodMk hc)
    (fun x hx a b ↦ by
      simp [ω₁, ← (isSymm_leviForm ((hg (hKx₀ hx)).of_le (by simp))).eq a b])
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

section NormalCovector

open Manifold Topology

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F']

/-- **A smooth choice of the normal data along a slice.** Let `ι : F → M` be a smooth map that is
an immersion at `x₀`, with slice chart `ψ = h.codChart` and `L = h.equiv`, tangential coordinate
`s p = (L⁻¹ (ψ p)).1` and normal map `n_p u = (L⁻¹ (dψ_p u)).2`. Let `Y` be a smooth vector field
on `F` with `Y x₀ ≠ 0`, and `φ₁` a smooth function such that `dφ₁ (J dι u) = 0` near `x₀` and
the image of `dι` is totally real at `x₀`. Then there are an open set `U ∋ s (ι x₀)` and maps
`Γ : F → (F' →L[ℝ] ℝ)` and `V : F → F'`, smooth on `U`, with `V ≠ 0` on `U`, such that for every
`y` near `x₀`, with `p = ι y` and `v = dι (Y y)`: `s p ∈ U`, `V (s p) = n_p (J v)`, `n_p v = 0`,
and `Γ (s p) (n_p (J w)) = dφ₁(w) - ω_φ₁(v, J w)` for every tangent vector `w` at `p`, where
`ω_φ₁ = d(-dφ₁ ∘ J)`. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.exists_contDiffOn_normalCovector
    {ι : F → M} (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) {x₀ : F}
    (h : IsImmersionAtOfComplement F' 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι x₀)
    {Y : F → F} (hY : ContDiff ℝ ∞ Y) (hY₀ : Y x₀ ≠ 0) (φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hιJ : IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x₀)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀).toLinearMap))
    (hφ₁J : ∀ᶠ y in 𝓝 x₀, ∀ u, mvfderiv 𝓘(ℝ, E) φ₁ (ι y)
      ((ofComplexManifold E M).toEndomorphism (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y u)) = 0) :
    ∃ U : Set F, IsOpen U ∧ (h.equiv.symm (h.codChart.extend 𝓘(ℝ, E) (ι x₀))).1 ∈ U ∧
    ∃ Γ : F → F' →L[ℝ] ℝ, ∃ V : F → F', ContDiffOn ℝ ∞ Γ U ∧ ContDiffOn ℝ ∞ V U ∧
      (∀ s ∈ U, V s ≠ 0) ∧ ∀ᶠ y in 𝓝 x₀,
        (h.equiv.symm (h.codChart.extend 𝓘(ℝ, E) (ι y))).1 ∈ U ∧
        V (h.equiv.symm (h.codChart.extend 𝓘(ℝ, E) (ι y))).1 =
          (h.equiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)
            ((ofComplexManifold E M).toEndomorphism (ι y)
              (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y))))).2 ∧
        (h.equiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)
          (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y)))).2 = 0 ∧
        ∀ w : TangentSpace 𝓘(ℝ, E) (ι y),
          Γ (h.equiv.symm (h.codChart.extend 𝓘(ℝ, E) (ι y))).1
              (h.equiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)
                ((ofComplexManifold E M).toEndomorphism (ι y) w))).2 =
            mvfderiv 𝓘(ℝ, E) φ₁ (ι y) w -
              (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
                (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val (ι y)
                ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y),
                  (ofComplexManifold E M).toEndomorphism (ι y) w] := by
  set c := h.codChart
  set e := h.domChart
  set L := h.equiv
  have hcE : (c.extend 𝓘(ℝ, E) : M → E) = c := by simp
  have heE : (e.extend 𝓘(ℝ, F) : F → F) = e := by simp
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := h.codChart_mem_maximalAtlas
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ F := h.domChart_mem_maximalAtlas
  have hcs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
    contMDiffOn_symm_of_mem_maximalAtlas hc
  have hcc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_of_mem_maximalAtlas hc
  -- The data read in the chart `c`: the complex structure, `dφ₁` and `ω_φ₁`.
  set Jc := (ofComplexManifold E M).chartPushforward c
  set θ := TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)).val
  set θ' : E → E [⋀^Fin 1]→L[ℝ] ℝ := fun x ↦ θ x
  set Ω := TauCeti.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val
  set Ω' : E → E [⋀^Fin 2]→L[ℝ] ℝ := fun x ↦ Ω x
  have hJc : ContDiffOn ℝ ∞ Jc c.target :=
    (ofComplexManifold E M).contDiffOn_chartPushforward hcc hcs
  have hθ := SmoothForm.contDiffOn_mpullback
    (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)) c.open_target hcs
  have hΩ := SmoothForm.contDiffOn_mpullback
    (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
      (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))) c.open_target hcs
  -- The slice point over `s`, and the tangent image of `Y` there, read in `c`.
  set z : F → E := fun s ↦ L (s, 0)
  set D : F → E := fun s ↦ L (fderiv ℝ e (e.symm s) (Y (e.symm s)), 0)
  have hz : ContDiff ℝ ∞ z := (L.contDiff).comp (contDiff_id.prodMk contDiff_const)
  have hD : ContDiffOn ℝ ∞ D e.target :=
    (L.contDiff).comp_contDiffOn ((OpenPartialHomeomorph.contDiffOn_fderiv_symm_apply he (by simp)
      hY.contDiffOn).prodMk contDiffOn_const)
  have hzc : Set.MapsTo z e.target c.target := fun s hs ↦ by
    have hs' : e.symm s ∈ e.source := e.map_target hs
    have := h.equiv_domChart_extend_apply hs'
    rw [heE, hcE, e.right_inv hs] at this
    simp only [z]
    rw [this]
    exact c.map_source (h.source_subset_preimage_source hs')
  -- `V s = n (J v)`, and the covector `Γ s = α ∘ (-J) ∘ dψ⁻¹ ∘ L (0, ·)`, read in `c`.
  set V : F → F' := fun s ↦ (L.symm (Jc (z s) (D s))).2
  have hV : ContDiffOn ℝ ∞ V e.target :=
    (contDiff_snd.comp L.symm.contDiff).comp_contDiffOn
      ((hJc.comp hz.contDiffOn hzc).clm_apply hD)
  set A : F → F' →L[ℝ] E := fun s ↦
    -((Jc (z s)).comp ((L : F × F' →L[ℝ] E).comp (ContinuousLinearMap.inr ℝ F F')))
  have hA : ContDiffOn ℝ ∞ A e.target :=
    ((hJc.comp hz.contDiffOn hzc).clm_comp contDiffOn_const).neg
  set β : F → E →L[ℝ] ℝ := fun s ↦
    continuousMultilinearCurryFin1 ℝ E ℝ
        (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
          (θ' (z s))) -
      (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)
        (continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ
          (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ
            (Ω' (z s)))) (D s)).comp (Jc (z s))
  have hθz : ContDiffOn ℝ ∞ (fun s ↦ (θ' (z s))) e.target := by
    exact hθ.comp hz.contDiffOn hzc
  have hΩz : ContDiffOn ℝ ∞ (fun s ↦ (Ω' (z s))) e.target := by
    exact hΩ.comp hz.contDiffOn hzc
  have hβ₁ := (continuousMultilinearCurryFin1 ℝ E ℝ).contDiff.comp_contDiffOn
    ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).contDiff.comp_contDiffOn hθz)
  have hβ₂ := (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).contDiff.comp_contDiffOn
    ((continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ).contDiff.comp_contDiffOn
      ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).contDiff.comp_contDiffOn hΩz))
  have hβ : ContDiffOn ℝ ∞ β e.target :=
    hβ₁.sub ((hβ₂.clm_apply hD).clm_comp (hJc.comp hz.contDiffOn hzc))
  set Γ : F → F' →L[ℝ] ℝ := fun s ↦ (β s).comp (A s)
  have hΓ : ContDiffOn ℝ ∞ Γ e.target := hβ.clm_comp hA
  -- Pointwise identities over the source of `e`.
  have hpy {y : F} (hy : y ∈ e.source) : ι y ∈ c.source := h.source_subset_preimage_source hy
  have hsy {y : F} (hy : y ∈ e.source) : (L.symm (c.extend 𝓘(ℝ, E) (ι y))).1 = e y := by
    rw [h.equiv_symm_codChart_extend_apply hy, heE]
  have hzy {y : F} (hy : y ∈ e.source) : z (e y) = c (ι y) := by
    have := h.equiv_domChart_extend_apply hy
    rwa [heE, hcE] at this
  have hdc {p : M} (hp : p ∈ c.source) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c p :=
    (hcc.contMDiffAt (c.open_source.mem_nhds hp)).mdifferentiableAt (by simp)
  have hdcs {p : M} (hp : p ∈ c.source) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c p) :=
    (hcs.contMDiffAt (c.open_target.mem_nhds (c.map_source hp))).mdifferentiableAt (by simp)
  have hDy {y : F} (hy : y ∈ e.source) :
      D (e y) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y)) := by
    have := h.mfderiv_extend_mfderiv_apply (by simp) hy (Y y)
    rw [hcE, heE, mfderiv_eq_fderiv] at this
    rw [this]
    simp only [D, e.left_inv hy]
    -- `NormedSpace.fromTangentSpace` is the identity of `E`, by definition.
    rfl
  have hJy {p : M} (hp : p ∈ c.source)
      (u : TangentSpace 𝓘(ℝ, E) p) :
      Jc (c p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p u) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c p ((ofComplexManifold E M).toEndomorphism p u) := by
    have := ContMDiffAlmostComplexStructure.mfderiv_comp_toEndomorphism
      ((ofComplexManifold E M).toContMDiff ⊤) c hp (hdc hp) (hdcs hp)
    rw [toContMDiff_chartPushforward] at this
    simp only [toContMDiff_toEndomorphism_apply] at this
    exact congr($this u).symm
  have hVy {y : F} (hy : y ∈ e.source) : V (e y) =
      (L.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) ((ofComplexManifold E M).toEndomorphism (ι y)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y))))).2 := by
    simp only [V]
    rw [hzy hy, hDy hy]
    exact congrArg (fun x ↦ (L.symm x).2) (hJy (hpy hy) _)
  -- `β` at the slice point is `α = dφ₁ - ω_φ₁(v, J ·)`, read in `c`.
  have hβa {y : F} (hy : y ∈ e.source)
      (a : TangentSpace 𝓘(ℝ, E) (ι y)) :
      β (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) a) =
        mvfderiv 𝓘(ℝ, E) φ₁ (ι y) a -
          (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val (ι y)
            ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y),
              (ofComplexManifold E M).toEndomorphism (ι y) a] := by
    have hp := hpy hy
    have hinv (u : TangentSpace 𝓘(ℝ, E) (ι y)) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (ι y))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) u) = u :=
      c.mfderiv_symm_apply_mfderiv_apply hp (hdc hp) (hdcs hp) u
    have e1 (x : E) : (Fin.snoc 0 x : Fin 1 → E) = ![x] := by
      funext i; fin_cases i; rfl
    have e2 (x x' : E) : (Fin.snoc (Fin.snoc 0 x : Fin 1 → E) x' : Fin 2 → E) = ![x, x'] := by
      funext i; fin_cases i <;> rfl
    have hβapp (s : F) (b : E) :
        β s b = θ' (z s) ![b] - Ω' (z s) ![D s, Jc (z s) b] := by
      simp only [β, _root_.sub_apply, ContinuousLinearMap.comp_apply,
        continuousMultilinearCurryFin1_apply, continuousMultilinearCurryRightEquiv_apply',
        ContinuousAlternatingMap.toContinuousMultilinearMapCLM_apply,
        ContinuousAlternatingMap.coe_toContinuousMultilinearMap, e2]
      rw [e1]
    refine (hβapp (e y) _).trans ?_
    rw [hzy hy, hDy hy, hJy hp]
    have hθp : θ' (c (ι y)) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) a] =
        mvfderiv 𝓘(ℝ, E) φ₁ (ι y) a := by
      have h1 := mpullback_apply_one (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) c.symm
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)).val (c (ι y))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) a)
      rw [hinv, c.left_inv hp, mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero] at h1
      exact h1
    have hΩp : Ω' (c (ι y)) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y)),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) ((ofComplexManifold E M).toEndomorphism (ι y) a)] =
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val (ι y)
            ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y),
              (ofComplexManifold E M).toEndomorphism (ι y) a] := by
      have h1 := mpullback_apply_pair (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E)) c.symm
        (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val (c (ι y))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y)))
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) ((ofComplexManifold E M).toEndomorphism (ι y) a))
      rw [hinv, hinv, c.left_inv hp] at h1
      exact h1
    rw [hθp, hΩp]
  -- The open set `U`, where `V ≠ 0` on the target of `e`.
  set U := e.target ∩ V ⁻¹' {0}ᶜ
  have hUo : IsOpen U :=
    hV.continuousOn.isOpen_inter_preimage e.open_target isOpen_compl_singleton
  have hx₀ : x₀ ∈ e.source := h.mem_domChart_source
  -- `v ≠ 0` at `x₀`, since `dι` is injective there.
  have hv₀ : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ (Y x₀) ≠ 0 := fun h0 ↦
    hY₀ (h.mfderiv_injective (by simp) (h0.trans (map_zero _).symm))
  -- `n (J v) ≠ 0` at `x₀`, by total reality.
  have hV₀ : V (e x₀) ≠ 0 := by
    rw [hVy hx₀]
    intro h0
    have hJv := (h.snd_equiv_symm_mfderiv_extend_eq_zero_iff (by simp) hx₀ _).1
      (by rw [hcE]; exact h0)
    have hmem : (ofComplexManifold E M).toEndomorphism (ι x₀)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀ (Y x₀)) ∈
        (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀).toLinearMap).map
          ((ofComplexManifold E M).toEndomorphism (ι x₀)).toLinearMap :=
      Submodule.mem_map_of_mem (LinearMap.mem_range.2 ⟨Y x₀, rfl⟩)
    have h3 := Submodule.disjoint_def.1 ((isTotallyReal_iff _ _).1 hιJ) _ hJv hmem
    rw [toEndomorphism_ofComplexManifold_apply] at h3
    exact (smul_eq_zero (M := E).1 h3).elim Complex.I_ne_zero hv₀
  have hx₀U : e x₀ ∈ U := ⟨e.map_source hx₀, hV₀⟩
  refine ⟨U, hUo, (hsy hx₀).symm ▸ hx₀U, Γ, V, hΓ.mono Set.inter_subset_left,
    hV.mono Set.inter_subset_left, fun s hs ↦ hs.2, ?_⟩
  have hω := eventually_eval₂_mextDerivₗ_covectorComplexStructure_mfderiv_eq_zero hι hφ₁J
  have hUn : ∀ᶠ y in 𝓝 x₀, e y ∈ U :=
    (e.continuousAt hx₀).preimage_mem_nhds (hUo.mem_nhds hx₀U)
  filter_upwards [hω, hφ₁J, e.open_source.mem_nhds hx₀, hUn] with y hωy hφy hy hyU
  have hp := hpy hy
  rw [hsy hy, hcE]
  refine ⟨hyU, hVy hy, ?_, fun w ↦ ?_⟩
  · have h1 := (h.snd_equiv_symm_mfderiv_extend_eq_zero_iff (by simp) hy
      (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y))).2 (LinearMap.mem_range.2 ⟨Y y, rfl⟩)
    rwa [hcE] at h1
  -- `X = dc⁻¹ (L (0, u))` lifts `u = n (J w)`; then `J w - X` is tangent to the image of `ι`.
  set u := (L.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y)
    ((ofComplexManifold E M).toEndomorphism (ι y) w))).2 with hu
  set X : TangentSpace 𝓘(ℝ, E) (ι y) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm (c (ι y)) (L (0, u))
  have hX : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y) X = L (0, u) := by
    have h1 := c.mfderiv_apply_mfderiv_symm_apply (c.map_source hp)
      (by rw [c.left_inv hp]; exact hdc hp) (hdcs hp) (L (0, u))
    rw [c.left_inv hp] at h1
    exact h1
  have hA : A (e y) u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y)
      (-(ofComplexManifold E M).toEndomorphism (ι y) X) := by
    simp only [A, _root_.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe]
    rw [hzy hy, ← hX, hJy hp]
    exact (map_neg _ _).symm
  have hr : (ofComplexManifold E M).toEndomorphism (ι y) w - X ∈
      LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y).toLinearMap := by
    rw [← h.snd_equiv_symm_mfderiv_extend_eq_zero_iff (by simp) hy, hcE, map_sub]
    refine (congrArg Prod.snd (L.symm.map_sub _ _)).trans ?_
    rw [hX, Prod.snd_sub, ContinuousLinearEquiv.symm_apply_apply, ← hu, sub_self]
  obtain ⟨r, hr⟩ := LinearMap.mem_range.1 hr
  have hJJ (a : TangentSpace 𝓘(ℝ, E) (ι y)) : (ofComplexManifold E M).toEndomorphism (ι y)
      ((ofComplexManifold E M).toEndomorphism (ι y) a) = -a := by
    simp
  have hw : w - -(ofComplexManifold E M).toEndomorphism (ι y) X =
      -(ofComplexManifold E M).toEndomorphism (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y r) := by
    rw [ContinuousLinearMap.coe_coe] at hr
    rw [hr, map_sub, hJJ]
    abel
  -- `α` vanishes on `J dι r`, by `hφ₁J` and since `ω_φ₁` vanishes on the image of `dι`.
  have hkey : β (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y)
      (w - -(ofComplexManifold E M).toEndomorphism (ι y) X)) = 0 := by
    rw [hw, hβa hy, map_neg, hφy r, neg_zero, zero_sub, neg_eq_zero, map_neg, hJJ, _root_.neg_neg,
      ← SmoothBundleForm.eval₂_apply]
    exact hωy _ _
  have hΓu : Γ (e y) u = β (e y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (ι y)
      (-(ofComplexManifold E M).toEndomorphism (ι y) X)) := by
    simp only [Γ, ContinuousLinearMap.comp_apply]
    rw [hA]
  rw [hΓu, ← hβa hy w]
  exact (sub_eq_zero.1 ((map_sub _ _ _).symm.trans
    ((congrArg (β (e y)) (map_sub _ _ _).symm).trans hkey))).symm


end NormalCovector

end SymplecticGeometry

end
