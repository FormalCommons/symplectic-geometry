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
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.Complex.AlmostComplexStructure
import SymplecticGeometry.Geometry.Manifold.Complex.JConvex.TotallyReal
import SymplecticGeometry.Geometry.Manifold.Complex.TotallyReal.Stability
import SymplecticGeometry.Geometry.Manifold.Immersion.Chart
import SymplecticGeometry.Geometry.Manifold.Immersion.Slice
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.LinearAlgebra.ComplexStructure.Kernel
import SymplecticGeometry.LinearAlgebra.TotallyReal.NormalHessian
import TauCeti.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.PartialDiffeomorph
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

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
vanishes on the image of `dι`), we get `α (w) = α (-J X)`
(`LinearMap.apply_eq_apply_neg_of_map_eq`).
Taking `X = dψ⁻¹ (L (0, u))` for `u = n (J w)` gives
`Γ s u = α (-J dψ⁻¹ (L (0, u)))`, which needs no total reality; total reality at `x₀` only makes
`n (J v) ≠ 0`. The chart `ψ` is read as a partial diffeomorphism
(`OpenPartialHomeomorph.toPartialDiffeomorphOfMemMaximalAtlas`). In it, the complex structure is
Tau Ceti's `TauCeti.SmoothAlmostComplexStructure.chartPushforward`, smooth by
`TauCeti.SmoothAlmostComplexStructure.contDiffOn_chartPushforward_toOpenPartialHomeomorph`, and
`dφ₁` and `ω_φ₁` are pullbacks along `ψ⁻¹`, smooth by
`PartialDiffeomorph.contDiffOn_mpullbackWithin_symm` and evaluated by
`PartialDiffeomorph.mpullbackWithin_symm_apply_mvfderiv`; the slice point over `s` is
`ψ⁻¹ (L (s, 0))`, and `L (s, 0)` lies in the target of `ψ`
(Mathlib's `Manifold.IsImmersionAtOfComplement.target_subset_preimage_target`).

The fifth result supplies the total reality that the third asks for, along the immersion. Take
any chart at `z` and the complex tangent coordinate change `T` from it to the chart at `ι y`,
as in the third result. The kernel of `n ∘ T` is the preimage under `T` of the image of `dι`
(`Manifold.IsImmersionAtOfComplement.snd_equiv_symm_mfderiv_extend_eq_zero_iff`), that is the
image of `dι` under the reverse coordinate change. That map is injective and complex linear,
and `J` is multiplication by `i`, so Tau Ceti's `TauCeti.IsTotallyReal.map` carries total
reality of the image of `dι` for `J` to total reality of the kernel for `i`.

The sixth result puts the third, fourth and fifth together along an immersion `ι` near `x₀`. It
takes as input data of the form that the fourth result produces: `Γ` continuous on an open set
`U`, `V ≠ 0` on `U`, and the identities for `V` and `Γ` at the points `ι y` near `x₀`. On the
compact set `K = ι '' closedBall x₀ r` the data of the third result are functions of the point
`y = e⁻¹ (s p)` over `p`, for the domain chart `e`: the normal map `a ↦ n_(ι y) (T a)`, the
vector `T⁻¹ (dι (Y y))` and the covector `Γ (s (ι y))`, with `T` the complex tangent coordinate
change from the chart at `ι x₀` to the chart at `ι y`. The first is continuous by
`SymplecticGeometry.continuousOn_mvfderiv_extend_comp_tangentCoordChange_restrictScalars`, the
second by `SymplecticGeometry.continuousAt_tangentCoordChange_mfderiv_apply`, since `ι` is
`C¹` on the domain chart (Mathlib's `Manifold.IsImmersionAtOfComplement.contMDiffOn`).
Total reality near `x₀` comes from
`TauCeti.ContMDiffAlmostComplexStructure.eventually_isTotallyReal_range_mfderiv` and the fifth
result. The positivity that the third result asks for is, by the identity for `Γ` at
`w = dι (Y y)`, the positivity of `d(φ₁ ∘ ι) (Y y)`, which holds near `x₀` when it holds at `x₀`.

The last result is the local germ along the disc, for a smooth map `ι` that is an immersion
at `x₀`. Its slice chart at `x₀` is taken with a Euclidean normal space (Tau Ceti's
`Manifold.IsImmersionAtOfComplement.nonempty_continuousLinearEquiv` and Mathlib's
`Manifold.IsImmersionAtOfComplement.congr_F`). The fourth result gives `Γ` and `V`, the sixth
a large `R`, and `q` is a global function equal near `ι x₀` to the normal quadratic
`½ Q_s(y, y)` of `Q_s = normalHessian (V s) (Γ s) R`, which is smooth by
`contDiffOn_normalHessian` and symmetric by `normalHessian_comm`
(`Manifold.IsImmersionAtOfComplement.exists_contMDiff_eventually_criticalHessian_eq_bilin_snd`).
At the points `ι y` near `ι x₀`, the sixth result makes `φ₁ + q` strictly plurisubharmonic, the
second gives `ω_(φ₁ + q)(dι (Y y), J w) = d(φ₁ + q)(w)`, and `dCLiouvilleField_eq_of_forall`
turns this into the Liouville field.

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
* `Manifold.IsImmersionAtOfComplement.isTotallyReal_ker_snd_equiv_symm_mfderiv`: the kernel of
  the normal map of a slice chart, read in tangent coordinates, is totally real for `i` when the
  image of `dι` is totally real for `J`.
* `Manifold.IsImmersionAtOfComplement.eventually_forall_isManifoldStrictlyPlurisubharmonicAt_add`:
  along an immersion, `φ₁ + q` is strictly plurisubharmonic at the points `ι y` near `x₀` for
  large `R`, given data as the fourth result provides.
* `Manifold.IsImmersionAt.exists_dCLiouvilleField_add_eq`: along a smooth map that is an
  immersion at `x₀`, with totally real tangent image at `x₀`, a smooth `q` vanishing to first
  order along the image near `ι x₀`, with `φ₁ + q` strictly plurisubharmonic there and
  Liouville field `dι Y`.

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

/-- The step of `Manifold.IsImmersionAtOfComplement.exists_contDiffOn_normalCovector` that reads
the data in the codomain chart `ψ`: `n_p (J v)`, and the covector `α = dφ₁ - ω_φ₁(v, J ·)` read
through `dψ_p`, are smooth functions of the tangential coordinate `s p` on the target of the
domain chart. -/
private theorem exists_contDiffOn_normalVector_covector
    {ι : F → M} {x₀ : F} (h : IsImmersionAtOfComplement F' 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι x₀)
    {Y : F → F} (hY : ContDiff ℝ ∞ Y) (φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) :
    ∃ V : F → F', ∃ β : F → E →L[ℝ] ℝ, ContDiffOn ℝ ∞ V h.domChart.target ∧
      ContDiffOn ℝ ∞ β h.domChart.target ∧ ∀ y ∈ h.domChart.source,
        V (h.domChart y) =
          (h.equiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)
            ((ofComplexManifold E M).toEndomorphism (ι y)
              (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y))))).2 ∧
        ∀ a : TangentSpace 𝓘(ℝ, E) (ι y),
          β (h.domChart y) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y) a) =
            mvfderiv 𝓘(ℝ, E) φ₁ (ι y) a -
              (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
                (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val (ι y)
                ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y),
                  (ofComplexManifold E M).toEndomorphism (ι y) a] := by
  have hsnoc (b b' : E) : (Fin.snoc (Fin.snoc 0 b : Fin 1 → E) b' : Fin 2 → E) = ![b, b'] := by
    funext i
    fin_cases i <;> rfl
  set c := h.codChart
  set e := h.domChart
  set L := h.equiv
  set Jx := (ofComplexManifold E M).toEndomorphism
  have heE : (e.extend 𝓘(ℝ, F) : F → F) = e := by simp
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := h.codChart_mem_maximalAtlas
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ F := h.domChart_mem_maximalAtlas
  -- The codomain chart as a smooth partial diffeomorphism `Φ`; its function is `c.extend`.
  set Φ := c.toPartialDiffeomorphOfMemMaximalAtlas hc
  have hΦ : (Φ : M → E) = c.extend 𝓘(ℝ, E) :=
    (c.coe_toPartialDiffeomorphOfMemMaximalAtlas hc).trans c.extend_coe.symm
  have hΦs : Φ.source = c.source := c.toPartialDiffeomorphOfMemMaximalAtlas_source hc
  rw [← hΦ]
  -- The data read in `Φ`: the complex structure, `dφ₁` and `ω_φ₁`.
  set Jc := (ofComplexManifold E M).chartPushforward Φ.toOpenPartialHomeomorph
  have hJc : ContDiffOn ℝ ∞ Jc Φ.target :=
    (ofComplexManifold E M).contDiffOn_chartPushforward_toOpenPartialHomeomorph Φ
  set α₁ := mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)
  set ω₁ := mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure α₁)
  -- The values of these pullbacks are alternating maps on the tangent spaces
  -- `TangentSpace 𝓘(ℝ, E) x`; the ascriptions read them on `E`, which these are by definition.
  set θ : E → E [⋀^Fin 1]→L[ℝ] ℝ := mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm Φ.target α₁.val
  set Ω : E → E [⋀^Fin 2]→L[ℝ] ℝ := mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm Φ.target ω₁.val
  have hθ : ContDiffOn ℝ ∞ θ Φ.target := Φ.contDiffOn_mpullbackWithin_symm α₁
  have hΩ : ContDiffOn ℝ ∞ Ω Φ.target := Φ.contDiffOn_mpullbackWithin_symm ω₁
  -- A form read in `Φ`, at `Φ p` on the images under `dΦ` of tangent vectors at `p`.
  have hform {k : ℕ} (φ : RoughForm 𝓘(ℝ, E) M ℝ k) {p : M} (hp : p ∈ Φ.source)
      (v : Fin k → TangentSpace 𝓘(ℝ, E) p) :
      mpullbackWithin 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm Φ.target φ (Φ p)
        (fun i ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ p (v i)) = φ p v := by
    simpa only [mvfderiv_apply_eq_mfderiv_apply] using
      Φ.mpullbackWithin_symm_apply_mvfderiv (by simp) φ hp v
  -- The slice point over `s`, and the tangent image of `Y` there, read in `Φ`.
  set z : F → E := fun s ↦ L (s, 0)
  set D : F → E := fun s ↦ L (fderiv ℝ e (e.symm s) (Y (e.symm s)), 0)
  have hz : ContDiff ℝ ∞ z := (L.contDiff).comp (contDiff_id.prodMk contDiff_const)
  have hD : ContDiffOn ℝ ∞ D e.target :=
    (L.contDiff).comp_contDiffOn ((OpenPartialHomeomorph.contDiffOn_fderiv_symm_apply he (by simp)
      hY.contDiffOn).prodMk contDiffOn_const)
  have hzc : Set.MapsTo z e.target Φ.target := fun s hs ↦ by
    simpa [Φ] using h.target_subset_preimage_target (by simpa using hs)
  set β : F → E →L[ℝ] ℝ := fun s ↦
    (ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm (θ (z s)) -
      (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)
        (continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ
          (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ (Ω (z s)))) (D s)).comp
        (Jc (z s))
  have hβapp (s : F) (b : E) :
      β s b = θ (z s) (fun _ ↦ b) - Ω (z s) ![D s, Jc (z s) b] := by
    simp only [β, _root_.sub_apply, ContinuousLinearMap.comp_apply,
      continuousMultilinearCurryFin1_apply, continuousMultilinearCurryRightEquiv_apply',
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM_apply,
      ContinuousAlternatingMap.coe_toContinuousMultilinearMap,
      ContinuousAlternatingMap.ofSubsingletonLIE_symm_apply,
      ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply, hsnoc]
  refine ⟨fun s ↦ (L.symm (Jc (z s) (D s))).2, β,
    (contDiff_snd.comp L.symm.contDiff).comp_contDiffOn
      ((hJc.comp hz.contDiffOn hzc).clm_apply hD), ?_, fun y hy ↦ ?_⟩
  · have hΩ₂ := (continuousMultilinearCurryFin1 ℝ E (E →L[ℝ] ℝ)).contDiff.comp_contDiffOn
      ((continuousMultilinearCurryRightEquiv' ℝ 1 E ℝ).contDiff.comp_contDiffOn
        ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ).contDiff.comp_contDiffOn
          (hΩ.comp hz.contDiffOn hzc)))
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (0 : Fin 1)).symm.contDiff.comp_contDiffOn
      (hθ.comp hz.contDiffOn hzc)).sub
      ((hΩ₂.clm_apply hD).clm_comp (hJc.comp hz.contDiffOn hzc))
  have hp : ι y ∈ Φ.source := hΦs ▸ h.source_subset_preimage_source hy
  have hzy : z (e y) = Φ (ι y) := by
    simp only [z]
    rw [hΦ, ← h.equiv_domChart_extend_apply hy, heE]
  have hDy : D (e y) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y)) := by
    have := h.mfderiv_extend_mfderiv_apply (by simp) hy (Y y)
    rw [← hΦ, heE, mfderiv_eq_fderiv] at this
    rw [this]
    simp only [D, e.left_inv hy]
    -- `NormedSpace.fromTangentSpace` is the identity of `E`, by definition.
    rfl
  have hJy (u : TangentSpace 𝓘(ℝ, E) (ι y)) :
      Jc (Φ (ι y)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) u) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) (Jx (ι y) u) :=
    (ofComplexManifold E M).chartPushforward_apply_mfderiv Φ hp u
  refine ⟨by simp only; rw [hzy, hDy, hJy], fun a ↦ ?_⟩
  have e1 : θ (Φ (ι y)) (fun _ ↦ mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) a) =
      mvfderiv 𝓘(ℝ, E) φ₁ (ι y) a := by
    have h1 := hform α₁.val hp ![a]
    rw [mextDerivₗ_zero_apply, SmoothForm.ofFunction_apply_zero] at h1
    refine (congrArg (θ (Φ (ι y))) (funext fun i ↦ ?_)).trans h1
    exact congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y)) (Matrix.cons_val_fin_one a _ i).symm
  have e2 : Ω (Φ (ι y)) ![mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y)),
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) (Jx (ι y) a)] =
      ω₁.val (ι y) ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y), Jx (ι y) a] := by
    have h2 := hform (k := 2) ω₁.val hp
      (![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y), Jx (ι y) a] : Fin 2 → TangentSpace 𝓘(ℝ, E) (ι y))
    refine (congrArg (Ω (Φ (ι y))) (funext fun i ↦ ?_)).trans h2
    fin_cases i <;> rfl
  refine (hβapp (e y) _).trans ?_
  rw [hzy, hDy, hJy, e1, e2]

/-- The step of `Manifold.IsImmersionAtOfComplement.exists_contDiffOn_normalCovector` at one point
`p = ι y`: if `dφ₁` vanishes on `J dι` and `ω_φ₁` on the image of `dι`, a covector `β₀` that reads
`α = dφ₁ - ω_φ₁(v, J ·)` through `dψ_p` satisfies `α w = α (-J X)` whenever `n_p X = n_p (J w)`.
-/
private theorem apply_mfderiv_eq_apply_mfderiv_neg_of_snd_eq
    {ι : F → M} {x₀ : F} (h : IsImmersionAtOfComplement F' 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι x₀)
    {y : F} (hy : y ∈ h.domChart.source) {Y : F → F} {φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hφ : ∀ u, mvfderiv 𝓘(ℝ, E) φ₁ (ι y)
      ((ofComplexManifold E M).toEndomorphism (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y u)) = 0)
    (hω : ∀ v w : TangentSpace 𝓘(ℝ, F) y,
      SmoothBundleForm.eval₂ (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
          (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))) (ι y)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y w) = 0)
    {β₀ : E →L[ℝ] ℝ}
    (hβ : ∀ a : TangentSpace 𝓘(ℝ, E) (ι y),
      β₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y) a) =
        mvfderiv 𝓘(ℝ, E) φ₁ (ι y) a -
          (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
            (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val (ι y)
            ![mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y), (ofComplexManifold E M).toEndomorphism (ι y) a])
    {w X : TangentSpace 𝓘(ℝ, E) (ι y)}
    (hX : (h.equiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y) X)).2 =
      (h.equiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)
        ((ofComplexManifold E M).toEndomorphism (ι y) w))).2) :
    β₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y) w) =
      β₀ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)
        (-(ofComplexManifold E M).toEndomorphism (ι y) X)) := by
  set Jx := (ofComplexManifold E M).toEndomorphism
  set dψ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)
  -- `α = β₀ ∘ dψ` and `n = (h.equiv⁻¹ ∘ dψ) (·) |>.2`, as linear maps on the tangent space.
  obtain ⟨α, hα⟩ : ∃ α : TangentSpace 𝓘(ℝ, E) (ι y) →ₗ[ℝ] ℝ, ∀ a, α a = β₀ (dψ a) :=
    ⟨(β₀.comp dψ).toLinearMap, fun a ↦ ContinuousLinearMap.comp_apply _ _ a⟩
  obtain ⟨n, hn⟩ : ∃ n : TangentSpace 𝓘(ℝ, E) (ι y) →ₗ[ℝ] F',
      ∀ a, n a = (h.equiv.symm (dψ a)).2 :=
    ⟨(LinearMap.snd ℝ F F').comp ((h.equiv.symm : E →L[ℝ] F × F').toLinearMap.comp
      dψ.toLinearMap), fun a ↦ rfl⟩
  have hkey := LinearMap.apply_eq_apply_neg_of_map_eq (J := (Jx (ι y)).toLinearMap) (n := n)
    (α := α) (w := w) (X := X) (LinearMap.ext fun a ↦ by simp [Jx]) (fun k hk ↦ by
      -- The kernel of `n` is the range of `dι`, where `α ∘ J` vanishes.
      obtain ⟨r, rfl⟩ := LinearMap.mem_range.1
        ((h.snd_equiv_symm_mfderiv_extend_eq_zero_iff (by simp) hy k).1 ((hn k).symm.trans hk))
      simp only [ContinuousLinearMap.coe_coe]
      rw [hα, hβ, hφ r, zero_sub, neg_eq_zero]
      have h1 := hω (Y y) (-r)
      rw [map_neg, SmoothBundleForm.eval₂_apply] at h1
      rwa [show Jx (ι y) (Jx (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y r)) =
        -mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y r by simp [Jx]])
    (by rw [hn, hn, hX, ContinuousLinearMap.coe_coe])
  rwa [ContinuousLinearMap.coe_coe, hα, hα] at hkey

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
  obtain ⟨V, β, hV, hβ, hVβ⟩ := exists_contDiffOn_normalVector_covector h hY φ₁
  set c := h.codChart
  set e := h.domChart
  set L := h.equiv
  set Jx := (ofComplexManifold E M).toEndomorphism
  have heE : (e.extend 𝓘(ℝ, F) : F → F) = e := by simp
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M := h.codChart_mem_maximalAtlas
  set Φ := c.toPartialDiffeomorphOfMemMaximalAtlas hc
  have hΦ : (Φ : M → E) = c.extend 𝓘(ℝ, E) :=
    (c.coe_toPartialDiffeomorphOfMemMaximalAtlas hc).trans c.extend_coe.symm
  have hΦs : Φ.source = c.source := c.toPartialDiffeomorphOfMemMaximalAtlas_source hc
  have hVβ' := hVβ
  rw [← hΦ] at hVβ ⊢
  -- The covector `Γ s = α ∘ (-J) ∘ dΦ⁻¹ ∘ L (0, ·)`, with `J` read in `Φ`.
  set Jc := (ofComplexManifold E M).chartPushforward Φ.toOpenPartialHomeomorph
  have hJc : ContDiffOn ℝ ∞ Jc Φ.target :=
    (ofComplexManifold E M).contDiffOn_chartPushforward_toOpenPartialHomeomorph Φ
  have hzc : Set.MapsTo (fun s ↦ L (s, 0)) e.target Φ.target := fun s hs ↦ by
    simpa [Φ] using h.target_subset_preimage_target (by simpa using hs)
  set A : F → F' →L[ℝ] E := fun s ↦
    -((Jc (L (s, 0))).comp ((L : F × F' →L[ℝ] E).comp (ContinuousLinearMap.inr ℝ F F')))
  have hA : ContDiffOn ℝ ∞ A e.target :=
    ((hJc.comp ((L.contDiff).comp (contDiff_id.prodMk contDiff_const)).contDiffOn hzc).clm_comp
      contDiffOn_const).neg
  set Γ : F → F' →L[ℝ] ℝ := fun s ↦ (β s).comp (A s)
  -- Pointwise identities over the source of `e`.
  have hpy {y : F} (hy : y ∈ e.source) : ι y ∈ Φ.source :=
    hΦs ▸ h.source_subset_preimage_source hy
  have hsy {y : F} (hy : y ∈ e.source) : (L.symm (Φ (ι y))).1 = e y := by
    rw [hΦ, h.equiv_symm_codChart_extend_apply hy, heE]
  -- In `Φ`, the range of `dι` at `y` is the kernel of `n = (L⁻¹ ∘ dΦ) (·) |>.2`.
  have hrange {y : F} (hy : y ∈ e.source) (a : TangentSpace 𝓘(ℝ, E) (ι y)) :
      a ∈ LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y).toLinearMap ↔
        (L.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) a)).2 = 0 := by
    rw [hΦ]
    exact (h.snd_equiv_symm_mfderiv_extend_eq_zero_iff (by simp) hy a).symm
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
    rw [(hVβ x₀ hx₀).1]
    intro h0
    have h3 := hιJ.apply_eq_zero_of_mem_of_apply_mem (LinearMap.mem_range.2 ⟨Y x₀, rfl⟩)
      ((hrange hx₀ _).2 h0)
    rw [ContinuousLinearMap.coe_coe, toEndomorphism_ofComplexManifold_apply] at h3
    exact (smul_eq_zero (M := E).1 h3).elim Complex.I_ne_zero hv₀
  have hx₀U : e x₀ ∈ U := ⟨e.map_source hx₀, hV₀⟩
  refine ⟨U, hUo, (hsy hx₀).symm ▸ hx₀U, Γ, V, (hβ.clm_comp hA).mono Set.inter_subset_left,
    hV.mono Set.inter_subset_left, fun s hs ↦ hs.2, ?_⟩
  have hω := eventually_eval₂_mextDerivₗ_covectorComplexStructure_mfderiv_eq_zero hι hφ₁J
  have hUn : ∀ᶠ y in 𝓝 x₀, e y ∈ U :=
    (e.continuousAt hx₀).preimage_mem_nhds (hUo.mem_nhds hx₀U)
  filter_upwards [hω, hφ₁J, e.open_source.mem_nhds hx₀, hUn] with y hωy hφy hy hyU
  have hp := hpy hy
  rw [hsy hy]
  refine ⟨hyU, (hVβ y hy).1, (hrange hy _).1 (LinearMap.mem_range.2 ⟨Y y, rfl⟩), fun w ↦ ?_⟩
  -- `X = dΦ⁻¹ (L (0, u))` lifts `u = n (J w)`.
  set u := (L.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) (Jx (ι y) w))).2
  set X : TangentSpace 𝓘(ℝ, E) (ι y) := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ.symm (Φ (ι y)) (L (0, u))
  have hX : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) X = L (0, u) := by
    have h1 := Φ.mfderiv_apply_mfderiv_symm_apply (by simp) (Φ.map_source hp) (L (0, u))
    rwa [PartialDiffeomorph.symm_toPartialEquiv, Φ.left_inv hp] at h1
  have hA : A (e y) u = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) (-Jx (ι y) X) := by
    simp only [A, _root_.neg_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe]
    rw [show L (e y, 0) = Φ (ι y) by rw [hΦ, ← h.equiv_domChart_extend_apply hy, heE], ← hX,
      show Jc (Φ (ι y)) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) X) =
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ (ι y) (Jx (ι y) X) from
        (ofComplexManifold E M).chartPushforward_apply_mfderiv Φ hp X]
    exact (map_neg _ _).symm
  -- `α w = α (-J X)` for `α = dφ₁ - ω_φ₁(v, J ·)`, which is `Γ (e y) u`.
  have hkey := apply_mfderiv_eq_apply_mfderiv_neg_of_snd_eq h hy hφy hωy (hVβ' y hy).2
    (w := w) (X := X) (by rw [← hΦ, hX, ContinuousLinearEquiv.symm_apply_apply])
  rw [← hΦ] at hkey
  rw [← (hVβ y hy).2 w, hkey]
  simp only [Γ, ContinuousLinearMap.comp_apply]
  rw [hA]

/-- **The slice-chart normal map in tangent coordinates has a totally real kernel.** Let `ι` be an
immersion at `x₀` with slice chart `ψ = h.codChart` and `L = h.equiv`, and `y` a point of the
domain chart. If the image of `dι` at `y` is totally real for the complex structure `J` at `ι y`,
then for every chart of `M` at `z` whose source contains `ι y`, the kernel of
`a ↦ (L⁻¹ (dψ (T a))).2`, the normal map read in that chart through the complex tangent
coordinate change `T = tangentCoordChange 𝓘(ℂ, E) z (ι y) (ι y)`, is totally real for
multiplication by `i`. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.isTotallyReal_ker_snd_equiv_symm_mfderiv
    {ι : F → M} {x₀ : F} (h : IsImmersionAtOfComplement F' 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι x₀)
    {y : F} (hy : y ∈ h.domChart.source) {z : M} (hz : ι y ∈ (chartAt E z).source)
    (hT : IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι y)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y).toLinearMap)) :
    IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      (LinearMap.ker ((ContinuousLinearMap.snd ℝ F F').comp
        ((h.equiv.symm : E →L[ℝ] F × F').comp
          ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)).comp
            ((tangentCoordChange 𝓘(ℂ, E) z (ι y) (ι y)).restrictScalars ℝ)))).toLinearMap) := by
  have hz' : ι y ∈ (extChartAt 𝓘(ℂ, E) z).source := by rwa [extChartAt_source]
  have hy' : ι y ∈ (extChartAt 𝓘(ℂ, E) (ι y)).source := mem_extChartAt_source _
  -- `S = T⁻¹`, the tangent coordinate change back from `ι y` to `z`.
  set S := tangentCoordChange 𝓘(ℂ, E) (ι y) z (ι y)
  set T := tangentCoordChange 𝓘(ℂ, E) z (ι y) (ι y)
  have hST (b : E) : S (T b) = b :=
    congrArg (· b) (tangentCoordChange_comp_tangentCoordChange _ hz' hy')
  have hTS (b : E) : T (S b) = b :=
    congrArg (· b) (tangentCoordChange_comp_tangentCoordChange _ hy' hz')
  -- The kernel is `T⁻¹ (range dι) = S (range dι)`.
  have hker : LinearMap.ker ((ContinuousLinearMap.snd ℝ F F').comp
      ((h.equiv.symm : E →L[ℝ] F × F').comp
        ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)).comp
          (T.restrictScalars ℝ)))).toLinearMap =
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y).toLinearMap).map
        ((S : E →ₗ[ℂ] E).restrictScalars ℝ) := by
    ext a
    refine LinearMap.mem_ker.trans <|
      (h.snd_equiv_symm_mfderiv_extend_eq_zero_iff (by simp) hy _).trans <|
        Iff.trans ?_ Submodule.mem_map.symm
    refine ⟨fun ha ↦ ⟨_, ha, hST a⟩, ?_⟩
    rintro ⟨b, hb, rfl⟩
    exact (hTS b).symm ▸ hb
  rw [hker]
  refine hT.map (Function.LeftInverse.injective (g := T) hTS) (LinearMap.ext fun v ↦ ?_)
  -- `v` is a tangent vector at `ι y`, read as a vector of `E` to multiply it by `i`, as in
  -- `toEndomorphism_ofComplexManifold_apply`.
  exact (congrArg S (toEndomorphism_ofComplexManifold_apply (ι y) v)).trans
    (map_smul S Complex.I (show E from v))

end NormalCovector

end SymplecticGeometry

namespace Manifold.IsImmersionAtOfComplement

open SymplecticGeometry TauCeti TauCeti.SmoothAlmostComplexStructure Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Strict plurisubharmonicity of `φ₁ + q` for a normal Hessian, along an immersion.** Let
`ι : F → M` be an immersion at `x₀`, with slice chart `ψ = h.codChart`,
`L = h.equiv`, tangential coordinate `s p = (L⁻¹ (ψ p)).1` and normal map
`n_p u = (L⁻¹ (dψ_p u)).2`, and suppose the image of `dι` is totally real at `x₀`. Let `Y` be a
continuous vector field on `F` and `φ₁` a smooth function with `d(φ₁ ∘ ι) (Y x₀) > 0` at `x₀`,
and write `v_y = dι (Y y)`. Let `Γ : F → (G →L[ℝ] ℝ)` be continuous on an open set `U` and
`V : F → G` nonzero on `U`, such that for every `y` near `x₀`, with `p = ι y`: `s p ∈ U`,
`V (s p) = n_p (J v_y)`, `n_p v_y = 0`, and `Γ (s p) (n_p (J w)) = dφ₁(w) - ω_φ₁(v_y, J w)` for
every `w`, where `ω_φ₁ = d(-dφ₁ ∘ J)`. Then for every large `R`, at every `y` near `x₀`, each
smooth `q` whose Hessian at `ι y` is `normalHessian (V (s p)) (Γ (s p)) R (n_p a) (n_p b)` makes
`φ₁ + q` strictly plurisubharmonic at `ι y`. -/
theorem eventually_forall_isManifoldStrictlyPlurisubharmonicAt_add
    [FiniteDimensional ℂ E] {ι : F → M} {x₀ : F}
    (h : IsImmersionAtOfComplement G 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι x₀)
    {Y : F → F} (hY : Continuous Y) (φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯)
    (hιJ : IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x₀)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀).toLinearMap))
    {U : Set F} (hU : IsOpen U) {Γ : F → G →L[ℝ] ℝ} {V : F → G}
    (hΓ : ContinuousOn Γ U) (hV0 : ∀ s ∈ U, V s ≠ 0)
    (hdata : ∀ᶠ y in 𝓝 x₀,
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
                  (ofComplexManifold E M).toEndomorphism (ι y) w])
    (hY₀ : 0 < fderiv ℝ (φ₁ ∘ ι) x₀ (Y x₀)) :
    ∀ᶠ R in atTop, ∀ᶠ y in 𝓝 x₀, ∀ q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯,
      (∀ a b, criticalHessian 𝓘(ℝ, E) q (ι y) a b =
        normalHessian (V (h.equiv.symm (h.codChart.extend 𝓘(ℝ, E) (ι y))).1)
          (Γ (h.equiv.symm (h.codChart.extend 𝓘(ℝ, E) (ι y))).1) R
          (h.equiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y) a)).2
          (h.equiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y) b)).2) →
      IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + q) (ι y) := by
  have : FiniteDimensional ℝ F :=
    finiteDimensional_of_injective_mfderiv (h.mfderiv_injective (by simp))
  set c := h.codChart
  set e := h.domChart
  -- `ι` is `C¹` on the domain chart.
  have hι {y : F} (hy : y ∈ e.source) : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) 1 ι y :=
    (h.contMDiffOn.of_le (by simp)).contMDiffAt (e.open_source.mem_nhds hy)
  set L := h.equiv
  set z := ι x₀
  set Jx := (ofComplexManifold E M).toEndomorphism
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) 1 M :=
    IsManifold.maximalAtlas_subset_of_le (by simp) h.codChart_mem_maximalAtlas
  have heE : (e.extend 𝓘(ℝ, F) : F → F) = e := by simp
  -- The tangential coordinate `s`, its continuity, and the point of `F` over `p`.
  set s : M → F := fun p ↦ (L.symm (c.extend 𝓘(ℝ, E) p)).1
  have hsy {y : F} (hy : y ∈ e.source) : s (ι y) = e y := by
    simp only [s]
    rw [h.equiv_symm_codChart_extend_apply hy, heE]
  have hsc {p : M} (hp : p ∈ c.source) : ContinuousAt s p :=
    continuous_fst.continuousAt.comp (L.symm.continuous.continuousAt.comp
      (c.continuousAt_extend (I := 𝓘(ℝ, E)) hp))
  set yOf : M → F := fun p ↦ e.symm (s p)
  have hyOf {y : F} (hy : y ∈ e.source) : yOf (ι y) = y := by
    simp only [yOf]
    rw [hsy hy, e.left_inv hy]
  -- The data on `F`, read in the chart at `z = ι x₀` through the complex coordinate changes.
  set N : F → E →L[ℝ] G := fun y ↦ (ContinuousLinearMap.snd ℝ F G).comp
    ((L.symm : E →L[ℝ] F × G).comp ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.extend 𝓘(ℝ, E)) (ι y)).comp
      ((tangentCoordChange 𝓘(ℂ, E) z (ι y) (ι y)).restrictScalars ℝ)))
  set vF : F → E := fun y ↦
    tangentCoordChange 𝓘(ℂ, E) (ι y) z (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y))
  set γF : F → G →L[ℝ] ℝ := fun y ↦ Γ (s (ι y))
  have hN {y : F} (hy : y ∈ e.source) (hz : ι y ∈ (chartAt E z).source) :
      ContinuousAt N y := by
    have h1 := ((continuousOn_mvfderiv_extend_comp_tangentCoordChange_restrictScalars ℝ (𝕜' := ℂ)
      hc z).continuousAt ((c.open_source.inter (chartAt E z).open_source).mem_nhds
        ⟨h.source_subset_preimage_source hy, hz⟩)).comp (hι hy).continuousAt
    refine ((continuousAt_const (y := ContinuousLinearMap.snd ℝ F G)).clm_comp
      ((continuousAt_const (y := (L.symm : E →L[ℝ] F × G))).clm_comp h1)).congr ?_
    filter_upwards with y'
    ext a
    -- `d%` is `mfderiv` into `E`.
    exact congrArg (fun b ↦ (L.symm b).2) (mvfderiv_apply_eq_mfderiv_apply _ _ _)
  have hvF {y : F} (hy : y ∈ e.source) (hz : ι y ∈ (chartAt E z).source) : ContinuousAt vF y :=
    continuousAt_tangentCoordChange_mfderiv_apply ℝ (hι hy) hY.continuousAt hz
  have hγF {y : F} (hy : y ∈ e.source) (hU' : s (ι y) ∈ U) : ContinuousAt γF y :=
    (hΓ.continuousAt (hU.mem_nhds hU')).comp (f := s ∘ ι)
      ((hsc (h.source_subset_preimage_source hy)).comp (hι hy).continuousAt)
  -- `T⁻¹` followed by `T`, and `N` on `i • vF`.
  have hTT {y : F} (hz : ι y ∈ (chartAt E z).source) (b : E) :
      tangentCoordChange 𝓘(ℂ, E) z (ι y) (ι y) (tangentCoordChange 𝓘(ℂ, E) (ι y) z (ι y) b) = b :=
    tangentCoordChange_tangentCoordChange (mem_extChartAt_source (ι y))
      (by rwa [extChartAt_source]) b
  have hvy {y : F} (hz : ι y ∈ (chartAt E z).source) :
      tangentCoordChange 𝓘(ℂ, E) z (ι y) (ι y) (vF y) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y) :=
    hTT hz _
  have hNJ {y : F} (hz : ι y ∈ (chartAt E z).source) :
      N y (Complex.I • vF y) = (L.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.extend 𝓘(ℝ, E)) (ι y)
        (Jx (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y))))).2 := by
    have h1 : tangentCoordChange 𝓘(ℂ, E) z (ι y) (ι y) (Complex.I • vF y) =
        Jx (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y)) := by
      rw [map_smul, hvy hz, toEndomorphism_ofComplexManifold_apply]
    exact congrArg (fun b ↦ (L.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.extend 𝓘(ℝ, E)) (ι y) b)).2) h1
  -- The conditions near `x₀`, on a closed ball of radius `r`.
  have hTR := ((ofComplexManifold E M).toContMDiff 0).eventually_isTotallyReal_range_mfderiv
    ((hι h.mem_domChart_source).of_le (by simp)) (h.mfderiv_injective (by simp))
    (by simpa only [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt,
      SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] using hιJ)
  simp only [SmoothAlmostComplexStructure.toContMDiff_almostComplexStructureAt,
    SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap] at hTR
  have hφι : ContDiffOn ℝ 1 (φ₁ ∘ ι) e.source :=
    contMDiffOn_iff_contDiffOn.1
      ((φ₁.contMDiff.of_le (by simp)).comp_contMDiffOn (h.contMDiffOn.of_le (by simp)))
  have hpos : ∀ᶠ y in 𝓝 x₀, 0 < fderiv ℝ (φ₁ ∘ ι) y (Y y) :=
    (((hφι.continuousOn_fderiv_of_isOpen e.open_source le_rfl).continuousAt
      (e.open_source.mem_nhds h.mem_domChart_source)).clm_apply hY.continuousAt).eventually
      (Ioi_mem_nhds hY₀)
  have hzs : ∀ᶠ y in 𝓝 x₀, ι y ∈ (chartAt E z).source :=
    (hι h.mem_domChart_source).continuousAt.preimage_mem_nhds
      ((chartAt E z).open_source.mem_nhds (mem_chart_source E z))
  obtain ⟨r, hr, hP⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
    ((e.open_source.eventually_mem h.mem_domChart_source).and (hzs.and (hdata.and (hTR.and hpos))))
  have hcy {y : F} (hy : y ∈ e.source) : ι y ∈ c.source := h.source_subset_preimage_source hy
  set K := ι '' Metric.closedBall x₀ r
  have hK : IsCompact K := (isCompact_closedBall x₀ r).image_of_continuousOn fun y hy ↦
    (hι (hP hy).1).continuousAt.continuousWithinAt
  have hKz : K ⊆ (chartAt E z).source := by
    rintro _ ⟨y, hy, rfl⟩
    exact (hP hy).2.1
  -- Continuity of the data on `K`, as functions of the point `yOf p` of `F` over `p`.
  have hg : ContinuousOn (fun y ↦ (N y, vF y, γF y)) (Metric.closedBall x₀ r) := fun y hy ↦
    ((hN (hP hy).1 (hP hy).2.1).prodMk ((hvF (hP hy).1 (hP hy).2.1).prodMk
      (hγF (hP hy).1 (hP hy).2.2.1.1))).continuousWithinAt
  have hyOfc : ContinuousOn yOf K := by
    rintro _ ⟨y, hy, rfl⟩
    have hy' := (hP hy).1
    exact ((e.continuousAt_symm (by rw [hsy hy']; exact e.map_source hy')).comp
      (hsc (hcy hy'))).continuousWithinAt
  have hmaps : Set.MapsTo yOf K (Metric.closedBall x₀ r) := by
    rintro _ ⟨y, hy, rfl⟩
    rwa [hyOf (hP hy).1]
  have hT : ∀ p ∈ K, IsTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
      (LinearMap.ker (N (yOf p) : E →ₗ[ℝ] G)) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hye, hyz, -, hTRy, -⟩ := hP hy
    rw [hyOf hye]
    exact h.isTotallyReal_ker_snd_equiv_symm_mfderiv hye hyz hTRy
  have hv : ∀ p ∈ K, vF (yOf p) ∈ LinearMap.ker (N (yOf p) : E →ₗ[ℝ] G) ∧ vF (yOf p) ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hye, hyz, ⟨hsU, hVy, hnv, -⟩, -, -⟩ := hP hy
    rw [hyOf hye]
    refine ⟨LinearMap.mem_ker.2 ?_, fun h0 ↦ hV0 _ hsU ?_⟩
    · -- `N y (vF y)` is the normal map at `ι y` applied to `T (T⁻¹ v_y) = v_y`.
      exact (congrArg (fun b ↦ (L.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (c.extend 𝓘(ℝ, E)) (ι y) b)).2)
        (hvy hyz)).trans hnv
    · have h1 := hTT hyz (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y))
      rw [show tangentCoordChange 𝓘(ℂ, E) (ι y) z (ι y)
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y)) = 0 from h0, map_zero] at h1
      have hv0 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y) = 0 := h1.symm
      rw [hVy, hv0, map_zero, map_zero]
      -- The zero tangent vector at `ψ (ι y)` is the zero of `E`.
      exact congrArg Prod.snd (map_zero L.symm)
  have hline : ∀ p ∈ K, 0 <
      (mextDerivₗ 𝓘(ℝ, E) 1 ((ofComplexManifold E M).covectorComplexStructure
        (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction φ₁)))).val p
        ![tangentCoordChange 𝓘(ℂ, E) z p p (vF (yOf p)),
          (ofComplexManifold E M).toEndomorphism p
            (tangentCoordChange 𝓘(ℂ, E) z p p (vF (yOf p)))] +
        γF (yOf p) (N (yOf p) (Complex.I • vF (yOf p))) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hye, hyz, ⟨-, -, -, hΓy⟩, -, hposy⟩ := hP hy
    rw [hyOf hye, hNJ hyz, hvy hyz]
    have hd : mvfderiv 𝓘(ℝ, E) φ₁ (ι y) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y)) =
        fderiv ℝ (φ₁ ∘ ι) y (Y y) := by
      exact (mvfderiv_comp_apply y (φ₁.contMDiff.mdifferentiableAt (by simp))
        ((hι hye).mdifferentiableAt (by simp)) (Y y)).symm.trans
        (mvfderiv_eq_fderiv_apply (⇑φ₁ ∘ ι) y (Y y))
    have := hΓy (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι y (Y y))
    simp only [γF]
    linarith
  have hR := hK.eventually_forall_isManifoldStrictlyPlurisubharmonicAt_add hKz φ₁
    (hg.comp hyOfc hmaps) hT hv hline
  filter_upwards [hR] with R hR
  filter_upwards [Metric.closedBall_mem_nhds x₀ hr] with y hy q hq
  obtain ⟨hye, hyz, ⟨-, hVy, -, -⟩, -, -⟩ := hP hy
  refine hR (ι y) ⟨y, hy, rfl⟩ q fun a b ↦ ?_
  rw [hyOf hye, hNJ hyz, ← hVy]
  exact hq _ _

end Manifold.IsImmersionAtOfComplement

namespace Manifold.IsImmersionAt

open SymplecticGeometry TauCeti TauCeti.SmoothAlmostComplexStructure Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The local germ along the disc.** Let `ι : F → M` be a smooth map into a complex manifold
that is an immersion at `x₀`, `Y` a smooth vector field on `F`, and `φ₁` a smooth function on
`M`. Suppose that at `x₀` the image of `dι` is totally real, that near `x₀` the differential of
`φ₁` vanishes on the image of `J dι`, and that `d(φ₁ ∘ ι) (Y x₀) > 0`. Then there is a smooth
function `q` on `M` such that, at every point `ι x` with `x` near `x₀`, `q` and its differential
vanish, `φ₁ + q` is strictly plurisubharmonic, and the Liouville field of `φ₁ + q` is `dι (Y x)`. -/
theorem exists_dCLiouvilleField_add_eq [FiniteDimensional ℂ E] [T2Space M] {ι : F → M}
    {x₀ : F} (hι : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι) (hι₀ : IsImmersionAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι x₀)
    {Y : F → F} (hY : ContDiff ℝ ∞ Y) {φ₁ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
    (hιJ : IsTotallyReal ((ofComplexManifold E M).toEndomorphism (ι x₀)).toLinearMap
      (LinearMap.range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x₀).toLinearMap))
    (hφ₁J : ∀ᶠ x in 𝓝 x₀, ∀ u, mvfderiv 𝓘(ℝ, E) φ₁ (ι x)
      ((ofComplexManifold E M).toEndomorphism (ι x) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x u)) = 0)
    (hY₀ : 0 < fderiv ℝ (φ₁ ∘ ι) x₀ (Y x₀)) :
    ∃ q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ∀ᶠ x in 𝓝 x₀, q (ι x) = 0 ∧ mvfderiv 𝓘(ℝ, E) q (ι x) = 0 ∧
      IsManifoldStrictlyPlurisubharmonicAt E (φ₁ + q) (ι x) ∧
      dCLiouvilleField (φ₁ + q) (ι x) = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x (Y x) := by
  -- A slice chart at `x₀` whose normal space is a Euclidean space.
  set G := EuclideanSpace ℝ (Fin (Module.finrank ℝ E - Module.finrank ℝ F))
  have h₀ := hι₀.isImmersionAtOfComplement_complement
  obtain ⟨eG⟩ := h₀.nonempty_continuousLinearEquiv (Q := G) (by simp [G])
  have h : IsImmersionAtOfComplement G 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ ι x₀ :=
    (IsImmersionAtOfComplement.congr_F eG).1 h₀
  have hY0 : Y x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hY₀
  -- The normal data `Γ` and `V` along the slice, and a large `R`.
  obtain ⟨U, hU, hxU, Γ, V, hΓ, hV, hV0, hdata⟩ :=
    h.exists_contDiffOn_normalCovector hι hY hY0 φ₁ hιJ hφ₁J
  obtain ⟨R, hR⟩ := (h.eventually_forall_isManifoldStrictlyPlurisubharmonicAt_add hY.continuous
    φ₁ hιJ hU hΓ.continuousOn hV0 hdata hY₀).exists
  -- The normal quadratic of `Q s = normalHessian (V s) (Γ s) R`.
  set Q : F → G →L[ℝ] G →L[ℝ] ℝ := fun s ↦ normalHessian (V s) (Γ s) R
  have hQ : ContDiffOn ℝ ∞ Q U :=
    (contDiffOn_normalHessian R).comp (hV.prodMk hΓ) fun s hs ↦ hV0 s hs
  obtain ⟨g, hg, -, hgy⟩ := h.exists_contMDiff_eventually_criticalHessian_eq_bilin_snd
    (Q := Q) (by simp) le_rfl hU hxU hQ fun s _ a b ↦ normalHessian_comm _ _ _ a b
  set q : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨g, hg⟩
  have hqg : (q : M → ℝ) = g := ContMDiffMap.coeFn_mk _ _
  refine ⟨q, ?_⟩
  filter_upwards [hdata, hgy, hR] with y ⟨hyU, hVy, hnv, hΓy⟩ ⟨hg0, hdg, hHg⟩ hRy
  rw [← hqg] at hg0 hdg hHg
  -- The normal map of the slice chart at `ι y`.
  set n : TangentSpace 𝓘(ℝ, E) (ι y) →L[ℝ] G := (ContinuousLinearMap.snd ℝ F G).comp
    ((h.equiv.symm : E →L[ℝ] F × G).comp
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y)))
  have hn (a : TangentSpace 𝓘(ℝ, E) (ι y)) :
      n a = (h.equiv.symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (h.codChart.extend 𝓘(ℝ, E)) (ι y) a)).2 :=
    -- `ContinuousLinearMap.comp_apply` does not fire here: the source of `n` is the tangent space
    -- `TangentSpace 𝓘(ℝ, E) (ι y)`, not `E`, so the composition is unfolded by `rfl`.
    rfl
  have hdq : mvfderiv 𝓘(ℝ, E) q (ι y) = 0 := mvfderiv_eq_zero_iff.2 hdg
  have hpsh := hRy q hHg
  refine ⟨hg0, hdq, hpsh, dCLiouvilleField_eq_of_forall hpsh fun w ↦ ?_⟩
  refine mextDerivₗ_covectorComplexStructure_add_apply_toEndomorphism_eq_mvfderiv (n := n)
    (γ := Γ (h.equiv.symm (h.codChart.extend 𝓘(ℝ, E) (ι y))).1) (R := R) hnv ?_ hΓy hdq ?_ w
  · rw [hn, ← hVy]
    exact hV0 _ hyU
  · intro a b
    rw [hn, hn, hn, ← hVy]
    exact hHg a b

end Manifold.IsImmersionAt

end
