/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ImmersionDiff
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.RCLike.Basic
public import SymplecticGeometry.LinearAlgebra.FiniteDimensional.SupRange
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import SymplecticGeometry.Analysis.Calculus.ImplicitFunction.TopologicalParameter
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Immersion
import SymplecticGeometry.Geometry.Manifold.MFDeriv.SliceChart
import SymplecticGeometry.Geometry.Manifold.Transversality.Open
import SymplecticGeometry.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv

/-!
# Following a transverse intersection point

Let `P` be a topological space, `f : P × X → M` a family of maps between manifolds, and
`ι : N → M` an inducing map that is `C¹` at `y₀`. Suppose that `f (p₀, z₀) = ι y₀`,
that `z₀` and `y₀` are interior points, that the differentials at `z₀` of `f (p₀, ·)` and at `y₀`
of `ι` have ranges that together span the tangent space of `M`, and that
`dim X + dim N = dim M`. If the slices `f (p, ·)` are differentiable near `(p₀, z₀)`, with
differentials continuous at `(p₀, z₀)` in tangent coordinates, and `f` is continuous at
`(p₀, z₀)` and in `p` nearby, then the intersection point `z₀` of `f (p₀, ·)` with the image of
`ι` continues uniquely and continuously to the slices `f (p, ·)` for `p` near `p₀`
(`SymplecticGeometry.exists_continuousOn_mem_range_continuation`). The parameter space `P`
carries no smooth structure. For `ι` one may take a `TauCeti.SmoothEmbedding` of class `Cⁿ`,
`n ≥ 1`, by `TauCeti.SmoothEmbedding.isEmbedding` with `Topology.IsEmbedding.isInducing`, and
`TauCeti.SmoothEmbedding.contMDiff`.

When `P` is a manifold and `f` is jointly `C^n` at `(p₀, z₀)`, with `1 ≤ n`, the hypotheses on
the continuity of `f` and on its slices and their differentials hold, the last by Tau Ceti's
`ContMDiffAt.mfderiv_right`; this gives
`SymplecticGeometry.exists_continuousOn_mem_range_continuation_of_contMDiffAt`. If moreover `f` is
jointly `C^n` near `(p₀, z₀)`, `ι` is `C^n` near `y₀`, `p₀` is an interior point and the model
space of `P` is complete, then the followed point is `C^n` in the parameter
(`SymplecticGeometry.exists_contMDiffOn_mem_range_continuation`).

The continued intersection point stays transverse: the spanning condition holds at `ζ p` for
every `p` near `p₀`
(`SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`). This combines the
continuation with `SymplecticGeometry.eventually_range_mfderiv_sup_range_eq_top_of_continuousAt`,
the openness of the spanning condition, and is a local form of the stability of transversality of
Guillemin and Pollack [GuilleminPollack1974, Chapter 1, §6].

When `P` is a manifold, the derivative of a followed point `ζ : P → X` that is differentiable at
`p₀` is determined by the equation: differentiating `p ↦ f (p, ζ p)`, whose values near `p₀` lie in
the image of `ι`, gives that `d_z f (dζ v) + d_p f v` lies in the range of the differential of `ι`
at `y₀` (`SymplecticGeometry.mfderiv_apply_mfderiv_add_mfderiv_mem_range`, by
`IsDiffImmersionAt.range_mfderiv_le_of_eventually_mem_range` for an inducing `ι` that is an
immersion at `y₀` in the sense of differentials). Under transversality and the dimension count,
the differential of `ι` at `y₀` is injective, so `ι` is such an immersion there, and the
differential of `f (p₀, ·)` induces an isomorphism of the tangent space of `X` at `z₀` with the
tangent space of `M` modulo that range (`LinearMap.equivQuotientOfCodisjointRange`); `dζ v` is
minus its inverse applied to the class of `d_p f v`
(`SymplecticGeometry.mfderiv_eq_neg_equivQuotientOfCodisjointRange_symm`). Neither of these two
theorems asks `ι` to be `C¹` at `y₀`, or `y₀` to be an interior point.
For a family that is jointly `C^n` near the base point, the `C^n` followed point and its
derivative at `p₀` come together in
`SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv`.

The proof of the existence reads everything in the extended charts of `X` at `z₀`, of `N` at `y₀`
and of `M` at `ι y₀`, and solves `φ (f (p, ψ u)) - φ (ι (χ v)) = 0` for `(u, v)` with the implicit
function theorem with a topological parameter,
`SymplecticGeometry.exists_continuousOn_zero_continuation`.
The derivatives of the two terms come from
`SymplecticGeometry.eventually_hasFDerivAt_extChartAt_slice`, applied to `ι` with the one-point
parameter space `Unit`, and their
continuity from the hypothesis on `f` and from Mathlib's `ContMDiffAt.mfderiv_const`. At the base
point the derivative in `(u, v)` is `(a, b) ↦ df a - dι b`
(`SymplecticGeometry.hasFDerivAt_extChartAt_sub`), which is invertible by the transversality and
the dimension count
(`ContinuousLinearMap.isInvertible_comp_fst_sub_comp_snd_of_sup_range_eq_top`). Since `ι` is
inducing, the points of its image near `ι y₀` come from points near `y₀`, which gives the
uniqueness.

For the smooth form, the same equation is read in a chart of `P` at `p₀` as well, which makes it
a `C^n` equation on an open subset of a normed space. Tau Ceti's
`ContDiffOn.exists_isOpen_contDiffOn_implicitFunction` solves it by a map that is `C^n` on a
neighbourhood of the base parameter, and Mathlib's `ContDiffAt.eventually_apply_implicitFunction`
shows that this map solves the equation. Its derivative in `(u, v)` at the base point is the
same invertible map as above. The uniqueness of the continuous solution then shows that the
smooth solution is the followed point.

## Main results

* `SymplecticGeometry.exists_continuousOn_mem_range_continuation`: existence, uniqueness near
  `z₀` and continuity in the parameter of the intersection point of `f (p, ·)` with `ι`.
* `SymplecticGeometry.exists_continuousOn_mem_range_continuation_of_contMDiffAt`: the same for a
  family over a manifold that is jointly `C^n`, `1 ≤ n`, at the base point.
* `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`: the continued
  intersection point stays transverse.
* `SymplecticGeometry.exists_contMDiffOn_mem_range_continuation`: for a family that is jointly
  `C^n` near the base point, the followed point is `C^n` in the parameter.
* `SymplecticGeometry.hasFDerivAt_extChartAt_sub`: the derivative of the equation in charts at the
  base point.
* `SymplecticGeometry.mfderiv_apply_mfderiv_add_mfderiv_mem_range`: for a followed point `ζ`
  that is differentiable at `p₀`, the differential of `f (p₀, ·)` applied to the derivative of
  `ζ`, plus the partial derivative of `f` in `p`, lies in the range of the differential of `ι`.
* `SymplecticGeometry.mfderiv_eq_neg_equivQuotientOfCodisjointRange_symm`: under transversality
  and the dimension count, the derivative of `ζ` at `p₀` given by the quotient isomorphism.
* `SymplecticGeometry.exists_contMDiffOn_mem_range_continuation_mfderiv`: the `C^n` followed
  point together with its derivative at `p₀`, in both forms.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], Theorem C.40.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §9.2.
* [V. Guillemin and A. Pollack, *Differential Topology*][GuilleminPollack1974], Chapter 1, §6.
-/

public section

open Filter Metric Module Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [FiniteDimensional 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {IN : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN 1 N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 1 M]

namespace SymplecticGeometry

omit [IsRCLikeNormedField 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']
  [FiniteDimensional 𝕜 F] [IsManifold I 1 X] [IsManifold IN 1 N] [IsManifold J 1 M] in
/-- Let `g : X → M` and `ι : N → M` have the derivatives `D₁` at the interior point `z₀` and `D₂`
at the interior point `y₀`, with `g z₀ = ι y₀`. Read in the extended charts `ψ` at `z₀`, `χ` at
`y₀` and `φ` at `ι y₀`, the map `(u, v) ↦ φ (g (ψ⁻¹ u)) - φ (ι (χ⁻¹ v))` has the derivative
`(a, b) ↦ D₁ a - D₂ b` at `(ψ z₀, χ y₀)`. -/
theorem hasFDerivAt_extChartAt_sub {g : X → M} {ι : N → M} {z₀ : X} {y₀ : N}
    {D₁ : E →L[𝕜] F} {D₂ : E' →L[𝕜] F}
    (hg : HasMFDerivAt I J g z₀ D₁) (hι : HasMFDerivAt IN J ι y₀ D₂) (hgy : g z₀ = ι y₀)
    (hz₀ : I.IsInteriorPoint z₀) (hy₀ : IN.IsInteriorPoint y₀) :
    HasFDerivAt (fun x : E × E' ↦ extChartAt J (ι y₀) (g ((extChartAt I z₀).symm x.1)) -
        extChartAt J (ι y₀) (ι ((extChartAt IN y₀).symm x.2)))
      (D₁ ∘L ContinuousLinearMap.fst 𝕜 E E' - D₂ ∘L ContinuousLinearMap.snd 𝕜 E E')
      (extChartAt I z₀ z₀, extChartAt IN y₀ y₀) := by
  have h₁ := hg.2.hasFDerivAt (range_mem_nhds_isInteriorPoint hz₀)
  rw [writtenInExtChartAt, hgy] at h₁
  have h₂ := hι.2.hasFDerivAt (range_mem_nhds_isInteriorPoint hy₀)
  rw [writtenInExtChartAt] at h₂
  exact (h₁.comp (extChartAt I z₀ z₀, extChartAt IN y₀ y₀) hasFDerivAt_fst).sub
    (h₂.comp (extChartAt I z₀ z₀, extChartAt IN y₀ y₀) hasFDerivAt_snd)

variable {P : Type*} [TopologicalSpace P]

/-- The equation of an intersection point of `f (p, ·)` with `ι`, read in the extended charts at
`z₀`, `y₀` and `ι y₀`, has near `(p₀, (extChartAt I z₀ z₀, extChartAt IN y₀ y₀))` a unique
solution in every small closed ball, which depends continuously on `p`: the implicit function
theorem with a topological parameter, applied to the two terms read in charts. -/
private theorem exists_continuousOn_extChartAt_sub_eq_zero {f : P × X → M} {ι : N → M}
    {p₀ : P} {z₀ : X} {y₀ : N} (hι : ContMDiffAt IN J 1 ι y₀)
    (hfy : f (p₀, z₀) = ι y₀) (hf : ContinuousAt f (p₀, z₀))
    (hfp : ∀ᶠ q in 𝓝 (p₀, z₀), ContinuousAt (fun p ↦ f (p, q.2)) q.1)
    (hd : ∀ᶠ q in 𝓝 (p₀, z₀), MDifferentiableAt I J (fun z ↦ f (q.1, z)) q.2)
    (hc : ContinuousAt (fun q ↦ inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q) (p₀, z₀))
    (hz₀ : I.IsInteriorPoint z₀) (hy₀ : IN.IsInteriorPoint y₀)
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤)
    (hdim : finrank 𝕜 E + finrank 𝕜 E' = finrank 𝕜 F) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ U ∈ 𝓝 p₀, ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧
      ∃ w : P → E × E', w p₀ = (extChartAt I z₀ z₀, extChartAt IN y₀ y₀) ∧ ContinuousOn w V ∧
        ∀ p ∈ V, w p ∈ closedBall (extChartAt I z₀ z₀, extChartAt IN y₀ y₀) r ∧
          extChartAt J (ι y₀) (f (p, (extChartAt I z₀).symm (w p).1)) -
            extChartAt J (ι y₀) (ι ((extChartAt IN y₀).symm (w p).2)) = 0 ∧
          ∀ x ∈ closedBall (extChartAt I z₀ z₀, extChartAt IN y₀ y₀) r,
            extChartAt J (ι y₀) (f (p, (extChartAt I z₀).symm x.1)) -
              extChartAt J (ι y₀) (ι ((extChartAt IN y₀).symm x.2)) = 0 → x = w p := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have : CompleteSpace E' := FiniteDimensional.completeSpace 𝕜 E'
  set ψ := extChartAt I z₀
  set χ := extChartAt IN y₀
  set φ := extChartAt J (ι y₀)
  set u₀ := ψ z₀
  set v₀ := χ y₀
  -- The derivatives of the slices of `f` and of `ι`, read in charts.
  set A : P × E → E →L[𝕜] F := fun q ↦ inTangentCoordinates I J Prod.snd f
    (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) (q.1, ψ.symm q.2)
  set B : E' → E' →L[𝕜] F := fun v ↦ inTangentCoordinates IN J id ι (mfderiv IN J ι) y₀ (χ.symm v)
  set Φ : P × (E × E') → F := fun q ↦ φ (f (q.1, ψ.symm q.2.1)) - φ (ι (χ.symm q.2.2))
  set Φ' : P × (E × E') → E × E' →L[𝕜] F := fun q ↦
    A (q.1, q.2.1) ∘L ContinuousLinearMap.fst 𝕜 E E' - B q.2.2 ∘L ContinuousLinearMap.snd 𝕜 E E'
  have hπ₁c : ContinuousAt (fun q : P × (E × E') ↦ (q.1, q.2.1)) (p₀, (u₀, v₀)) :=
    continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)
  have hπ₂c : ContinuousAt (fun q : P × (E × E') ↦ q.2.2) (p₀, (u₀, v₀)) :=
    continuousAt_snd.comp continuousAt_snd
  have hπ₁ : Tendsto (fun q : P × (E × E') ↦ (q.1, q.2.1)) (𝓝 (p₀, (u₀, v₀))) (𝓝 (p₀, u₀)) :=
    hπ₁c.tendsto
  have hπ₂ : Tendsto (fun q : P × (E × E') ↦ q.2.2) (𝓝 (p₀, (u₀, v₀))) (𝓝 v₀) := hπ₂c.tendsto
  -- Derivative of the slices of `f` read in charts.
  have hA : ∀ᶠ q in 𝓝 (p₀, u₀), HasFDerivAt (fun u ↦ φ (f (q.1, ψ.symm u))) (A q) q.2 := by
    have h := eventually_hasFDerivAt_extChartAt_slice hf hd hz₀
    rwa [hfy] at h
  -- Derivative of `ι` read in charts.
  have hB : ∀ᶠ v in 𝓝 v₀, HasFDerivAt (fun v ↦ φ (ι (χ.symm v))) (B v) v := by
    have hιd : ∀ᶠ y in 𝓝 y₀, MDifferentiableAt IN J ι y :=
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hι).mono
        fun y hy ↦ hy.mdifferentiableAt one_ne_zero
    have h := eventually_hasFDerivAt_extChartAt_slice (P := Unit) (f := fun q ↦ ι q.2)
      (p₀ := ()) (z₀ := y₀) (I := IN) (J := J)
      (hι.continuousAt.comp (x := ((), y₀)) continuousAt_snd)
      ((continuousAt_snd (p := ((), y₀))).eventually hιd) hy₀
    exact ((continuous_const.prodMk continuous_id).tendsto v₀).eventually h
  have hAc : ContinuousAt A (p₀, u₀) := continuousAt_inTangentCoordinates_slice_extChartAt_symm hc
  have hBc : ContinuousAt B v₀ :=
    (hι.mfderiv_const (m := 0) le_rfl).continuousAt.comp_of_eq (continuousAt_extChartAt_symm y₀)
      (extChartAt_to_inv y₀)
  -- The hypotheses of the implicit function theorem.
  have hΦ₀ : Φ (p₀, (u₀, v₀)) = 0 := by simp [Φ, ψ, χ, u₀, v₀, hfy]
  have hΦd : ∀ᶠ q in 𝓝 (p₀, (u₀, v₀)), HasFDerivAt (fun x ↦ Φ (q.1, x)) (Φ' q) q.2 := by
    filter_upwards [hπ₁.eventually hA, hπ₂.eventually hB] with q h₁ h₂
    exact (h₁.comp q.2 (hasFDerivAt_fst (p := q.2))).sub (h₂.comp q.2 (hasFDerivAt_snd (p := q.2)))
  have hΦc : ∀ᶠ q in 𝓝 (p₀, (u₀, v₀)), ContinuousAt (fun p ↦ Φ (p, q.2)) q.1 := by
    have h := eventually_continuousAt_extChartAt_slice (I := I) (J := J) hf hfp
    rw [hfy] at h
    filter_upwards [hπ₁.eventually h] with q hq
    exact hq.sub continuousAt_const
  have hΦ'c : ContinuousAt Φ' (p₀, (u₀, v₀)) :=
    ((hAc.comp_of_eq hπ₁c rfl).clm_comp continuousAt_const).sub
      ((hBc.comp_of_eq hπ₂c rfl).clm_comp continuousAt_const)
  -- At the base point, `Φ'` is the derivative `(a, b) ↦ df a - dι b`, which is invertible.
  have hinv : (Φ' (p₀, (u₀, v₀))).IsInvertible := by
    have heq := hΦd.self_of_nhds.unique (hasFDerivAt_extChartAt_sub hd.self_of_nhds.hasMFDerivAt
      (hι.mdifferentiableAt one_ne_zero).hasMFDerivAt hfy hz₀ hy₀)
    rw [heq]
    exact ContinuousLinearMap.isInvertible_comp_fst_sub_comp_snd_of_sup_range_eq_top htr hdim.le
  exact exists_continuousOn_zero_continuation hΦ₀ hΦd hΦc hΦ'c hinv

/-- **Following a transverse intersection point over a topological parameter.** Let
`f : P × X → M` be a family of maps over a topological space `P` and `ι : N → M` an inducing
map that is `C¹` at `y₀`, with `f (p₀, z₀) = ι y₀`, where `z₀` and `y₀` are interior points.
Suppose that `f` is continuous at `(p₀, z₀)` and continuous in `p` near it, that the slices
`f (p, ·)` are differentiable near `(p₀, z₀)` with differentials continuous at `(p₀, z₀)` in tangent
coordinates, that the ranges of the differentials of `f (p₀, ·)` at `z₀` and of `ι` at `y₀` span
the tangent space of `M`, and that `dim X + dim N = dim M`.

Then for every neighbourhood `U` of `p₀` there are an open neighbourhood `V ⊆ U` of `p₀`, a
neighbourhood `W` of `z₀` and a map `ζ : P → X`, continuous on `V`, with `ζ p₀ = z₀`, such that
for `p ∈ V` the point `ζ p` is the only `z ∈ W` with `f (p, z)` in the image of `ι`.

This is the continuation of a transverse intersection point by the implicit function theorem,
as in Lee [Lee2013, Theorem C.40] and Pardon [Pardon2016, §9.2], with a parameter that is only a
topological space, and with only continuity, not differentiability, of the solution. -/
theorem exists_continuousOn_mem_range_continuation {f : P × X → M} {ι : N → M}
    (hιi : IsInducing ι) {p₀ : P} {z₀ : X} {y₀ : N} (hι : ContMDiffAt IN J 1 ι y₀)
    (hfy : f (p₀, z₀) = ι y₀) (hf : ContinuousAt f (p₀, z₀))
    (hfp : ∀ᶠ q in 𝓝 (p₀, z₀), ContinuousAt (fun p ↦ f (p, q.2)) q.1)
    (hd : ∀ᶠ q in 𝓝 (p₀, z₀), MDifferentiableAt I J (fun z ↦ f (q.1, z)) q.2)
    (hc : ContinuousAt (fun q ↦ inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q) (p₀, z₀))
    (hz₀ : I.IsInteriorPoint z₀) (hy₀ : IN.IsInteriorPoint y₀)
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤)
    (hdim : finrank 𝕜 E + finrank 𝕜 E' = finrank 𝕜 F) :
    ∀ U ∈ 𝓝 p₀, ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ∃ W ∈ 𝓝 z₀, ∃ ζ : P → X,
      ζ p₀ = z₀ ∧ ContinuousOn ζ V ∧ ∀ p ∈ V, ζ p ∈ W ∧ f (p, ζ p) ∈ range ι ∧
        ∀ z ∈ W, f (p, z) ∈ range ι → z = ζ p := by
  intro U hU
  set ψ := extChartAt I z₀
  set χ := extChartAt IN y₀
  set φ := extChartAt J (ι y₀)
  set u₀ := ψ z₀
  set v₀ := χ y₀
  have hπ₁ : Tendsto (fun q : P × (E × E') ↦ (q.1, q.2.1)) (𝓝 (p₀, (u₀, v₀))) (𝓝 (p₀, u₀)) :=
    (continuousAt_fst.prodMk (continuousAt_fst.comp continuousAt_snd)).tendsto
  have hπ₂ : Tendsto (fun q : P × (E × E') ↦ q.2.2) (𝓝 (p₀, (u₀, v₀))) (𝓝 v₀) :=
    (continuousAt_snd.comp continuousAt_snd).tendsto
  have hιχ : ContinuousAt (fun v ↦ ι (χ.symm v)) v₀ :=
    hι.continuousAt.comp_of_eq (continuousAt_extChartAt_symm y₀) (extChartAt_to_inv y₀)
  have hfψ : ContinuousAt (fun q : P × E ↦ f (q.1, ψ.symm q.2)) (p₀, u₀) :=
    hf.comp_of_eq (continuousAt_prodMk_extChartAt_symm p₀ z₀) (by simp [ψ, u₀])
  have hsrc₀ : φ.source ∈ 𝓝 (ι (χ.symm v₀)) := by
    simp only [φ, χ, v₀, extChartAt_to_inv]
    exact extChartAt_source_mem_nhds _
  -- The conditions on charts near the base point.
  have hgood : ∀ᶠ q in 𝓝 (p₀, (u₀, v₀)), f (q.1, ψ.symm q.2.1) ∈ φ.source ∧
      q.2.1 ∈ ψ.target ∧ q.2.2 ∈ χ.target ∧ ι (χ.symm q.2.2) ∈ φ.source := by
    have hsrc : φ.source ∈ 𝓝 (f ((p₀, u₀).1, ψ.symm (p₀, u₀).2)) := by
      simp only [φ, ψ, u₀, extChartAt_to_inv, hfy]
      exact extChartAt_source_mem_nhds _
    have h₁ := hπ₁.eventually (hfψ.eventually_mem hsrc)
    have hπ₀ : Tendsto (fun q : P × (E × E') ↦ q.2.1) (𝓝 (p₀, (u₀, v₀))) (𝓝 u₀) :=
      (continuousAt_fst.comp continuousAt_snd).tendsto
    have h₂ := hπ₀.eventually_mem (mem_interior_iff_mem_nhds.1 (I.isInteriorPoint_iff.1 hz₀))
    have h₃ := hπ₂.eventually (mem_interior_iff_mem_nhds.1 (IN.isInteriorPoint_iff.1 hy₀))
    have h₄ := hπ₂.eventually (hιχ.eventually_mem hsrc₀)
    filter_upwards [h₁, h₂, h₃, h₄] with q h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨pa, hpa, pb, hpb, hgood'⟩ := eventually_prod_iff.1
    (nhds_prod_eq (x := p₀) (y := (u₀, v₀)) ▸ hgood)
  obtain ⟨ε, hε, hεb⟩ := Metric.eventually_nhds_iff_ball.1 hpb
  obtain ⟨r, hIFT, hr⟩ := ((exists_continuousOn_extChartAt_sub_eq_zero hι hfy hf hfp hd hc hz₀ hy₀
    htr hdim).and (Ioo_mem_nhdsGT hε)).exists
  have hrb : ∀ x ∈ closedBall (u₀, v₀) r, pb x := fun x hx ↦
    hεb x (lt_of_le_of_lt (mem_closedBall.1 hx) hr.2)
  -- Points of the image of `ι` near `ι y₀` come from points of `N` whose chart image lies in
  -- the closed ball of radius `r`.
  have hNy : {y | y ∈ χ.source ∧ χ y ∈ closedBall v₀ r} ∈ 𝓝 y₀ :=
    inter_mem (extChartAt_source_mem_nhds y₀)
      ((continuousAt_extChartAt y₀).preimage_mem_nhds (closedBall_mem_nhds _ hr.1))
  rw [hιi.nhds_eq_comap, mem_comap] at hNy
  obtain ⟨O, hO, hOsub⟩ := hNy
  obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.1 (hf.preimage_mem_nhds (hfy ▸ hO))
  obtain ⟨V, hVo, hp₀V, hVU, w, hw₀, hwc, hw⟩ :=
    hIFT (U ∩ ({p | pa p} ∩ s)) (inter_mem hU (inter_mem hpa hs))
  set ζ : P → X := fun p ↦ ψ.symm (w p).1
  set W : Set X := t ∩ (ψ.source ∩ ψ ⁻¹' closedBall u₀ r)
  have hW : W ∈ 𝓝 z₀ := inter_mem ht (inter_mem (extChartAt_source_mem_nhds z₀)
    ((continuousAt_extChartAt z₀).preimage_mem_nhds (closedBall_mem_nhds _ hr.1)))
  have hζ₀ : ζ p₀ = z₀ := by simp [ζ, hw₀, ψ]
  have hζc : ContinuousOn ζ V :=
    (continuousOn_extChartAt_symm z₀).comp (continuous_fst.comp_continuousOn hwc)
      fun p hp ↦ (hgood' (hVU hp).2.1 (hrb _ (hw p hp).1)).2.1
  refine ⟨V ∩ ζ ⁻¹' interior W, hζc.isOpen_inter_preimage hVo isOpen_interior,
    ⟨hp₀V, by rw [mem_preimage, hζ₀]; exact mem_interior_iff_mem_nhds.2 hW⟩,
    fun p hp ↦ (hVU hp.1).1, W, hW, ζ, hζ₀, hζc.mono inter_subset_left, ?_⟩
  rintro p ⟨hpV, hpW⟩
  obtain ⟨hwb, hΦw, huniq⟩ := hw p hpV
  have hgp := hgood' (hVU hpV).2.1 (hrb _ hwb)
  refine ⟨interior_subset hpW, ⟨χ.symm (w p).2, ?_⟩, ?_⟩
  · exact (φ.injOn hgp.2.2.2 hgp.1 (sub_eq_zero.1 hΦw).symm)
  · rintro z hz ⟨y, hy⟩
    have hyO : y ∈ ι ⁻¹' O := by
      rw [mem_preimage, hy]
      exact hst ⟨(hVU hpV).2.2, hz.1⟩
    obtain ⟨hyχ, hyb⟩ := hOsub hyO
    have hxb : (ψ z, χ y) ∈ closedBall (u₀, v₀) r := by
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le (mem_closedBall.1 hz.2.2) (mem_closedBall.1 hyb)
    have hΦx : φ (f (p, ψ.symm (ψ z, χ y).1)) - φ (ι (χ.symm (ψ z, χ y).2)) = 0 := by
      simp [ψ.left_inv hz.2.1, χ.left_inv hyχ, hy]
    have h := huniq _ hxb hΦx
    calc z = ψ.symm (ψ z) := (ψ.left_inv hz.2.1).symm
      _ = ζ p := congrArg (fun x ↦ ψ.symm x.1) h

/-- **Following a transverse intersection point, with transversality along the way.** In the
setting of `SymplecticGeometry.exists_continuousOn_mem_range_continuation`, the continued
intersection point stays transverse: for every neighbourhood `U` of `p₀` there are an open
neighbourhood `V ⊆ U` of `p₀`, a neighbourhood `W` of `z₀` and a map `ζ : P → X`, continuous on
`V`, with `ζ p₀ = z₀`, such that for `p ∈ V` the point `ζ p` is the only `z ∈ W` with `f (p, z)`
in the image of `ι`, and the ranges of the differentials of `f (p, ·)` at `ζ p` and of `ι` at
each `y` with `ι y = f (p, ζ p)` span the tangent space of `M`. -/
theorem exists_continuousOn_mem_range_transverse_continuation {f : P × X → M} {ι : N → M}
    (hιi : IsInducing ι) {p₀ : P} {z₀ : X} {y₀ : N} (hι : ContMDiffAt IN J 1 ι y₀)
    (hfy : f (p₀, z₀) = ι y₀) (hf : ContinuousAt f (p₀, z₀))
    (hfp : ∀ᶠ q in 𝓝 (p₀, z₀), ContinuousAt (fun p ↦ f (p, q.2)) q.1)
    (hd : ∀ᶠ q in 𝓝 (p₀, z₀), MDifferentiableAt I J (fun z ↦ f (q.1, z)) q.2)
    (hc : ContinuousAt (fun q ↦ inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q) (p₀, z₀))
    (hz₀ : I.IsInteriorPoint z₀) (hy₀ : IN.IsInteriorPoint y₀)
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤)
    (hdim : finrank 𝕜 E + finrank 𝕜 E' = finrank 𝕜 F) :
    ∀ U ∈ 𝓝 p₀, ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ∃ W ∈ 𝓝 z₀, ∃ ζ : P → X,
      ζ p₀ = z₀ ∧ ContinuousOn ζ V ∧ ∀ p ∈ V, ζ p ∈ W ∧ f (p, ζ p) ∈ range ι ∧
        (∀ z ∈ W, f (p, z) ∈ range ι → z = ζ p) ∧ ∀ y, ι y = f (p, ζ p) →
          LinearMap.range (mfderiv I J (fun z ↦ f (p, z)) (ζ p) : E →L[𝕜] F).toLinearMap ⊔
            LinearMap.range (mfderiv IN J ι y : E' →L[𝕜] F).toLinearMap = ⊤ := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  intro U hU
  obtain ⟨V, hVo, hp₀V, hVU, W, hW, ζ, hζ₀, hζc, hζ⟩ :=
    exists_continuousOn_mem_range_continuation hιi hι hfy hf hfp hd hc hz₀ hy₀ htr hdim U hU
  have hT := eventually_range_mfderiv_sup_range_eq_top_of_continuousAt hιi hι hfy hf hc htr hζ₀
    (hζc.continuousAt (hVo.mem_nhds hp₀V))
  refine ⟨V ∩ interior {p | _}, hVo.inter isOpen_interior,
    ⟨hp₀V, mem_interior_iff_mem_nhds.2 hT⟩, inter_subset_left.trans hVU, W, hW, ζ, hζ₀,
    hζc.mono inter_subset_left, fun p hp ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hζ p hp.1
  exact ⟨h₁, h₂, h₃, interior_subset hp.2⟩

section ContMDiff

open scoped Manifold

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

/-- **Following a transverse intersection point of a smooth family.** The form of
`SymplecticGeometry.exists_continuousOn_mem_range_continuation` for a family `f : P × X → M`
over a manifold `P` that is jointly `C^n` at `(p₀, z₀)`, with `1 ≤ n`; this regularity gives the
hypotheses there on the continuity of `f` and on the slices `f (p, ·)` and their differentials.

Let `ι : N → M` be an inducing map that is `C¹` at `y₀`, with `f (p₀, z₀) = ι y₀`, where `z₀` and
`y₀` are interior points. Suppose that the ranges of the differentials of `f (p₀, ·)` at `z₀`
and of `ι` at `y₀` span the tangent space of `M`, and that `dim X + dim N = dim M`. Then for
every neighbourhood `U` of `p₀` there are an open neighbourhood `V ⊆ U` of `p₀`, a neighbourhood
`W` of `z₀` and a map `ζ : P → X`, continuous on `V`, with `ζ p₀ = z₀`, such that for `p ∈ V`
the point `ζ p` is the only `z ∈ W` with `f (p, z)` in the image of `ι`.

As in Lee [Lee2013, Theorem C.40] and Pardon [Pardon2016, §9.2], but with only continuity, not
differentiability, of the solution. If moreover `f` is `C^n` near the base point, `ι` is `C^n`
near `y₀`, `p₀` is an interior point and the model space of `P` is complete, then
`SymplecticGeometry.exists_contMDiffOn_mem_range_continuation` gives a `C^n` solution. -/
theorem exists_continuousOn_mem_range_continuation_of_contMDiffAt {n : WithTop ℕ∞}
    {f : P × X → M} {ι : N → M} (hιi : IsInducing ι) {p₀ : P} {z₀ : X} {y₀ : N}
    (hι : ContMDiffAt IN J 1 ι y₀) (hfy : f (p₀, z₀) = ι y₀)
    (hf : ContMDiffAt (IP.prod I) J n f (p₀, z₀)) (hn : 1 ≤ n)
    (hz₀ : I.IsInteriorPoint z₀) (hy₀ : IN.IsInteriorPoint y₀)
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤)
    (hdim : finrank 𝕜 E + finrank 𝕜 E' = finrank 𝕜 F) :
    ∀ U ∈ 𝓝 p₀, ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ∃ W ∈ 𝓝 z₀, ∃ ζ : P → X,
      ζ p₀ = z₀ ∧ ContinuousOn ζ V ∧ ∀ p ∈ V, ζ p ∈ W ∧ f (p, ζ p) ∈ range ι ∧
        ∀ z ∈ W, f (p, z) ∈ range ι → z = ζ p := by
  have hf₁ := (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le hn)
  refine exists_continuousOn_mem_range_continuation hιi hι hfy hf.continuousAt
    (hf₁.mono fun q hq ↦ hq.continuousAt.comp (continuousAt_id.prodMk continuousAt_const))
    (hf₁.mono fun q hq ↦
      (ContMDiffAt.curry_right (f := fun p z ↦ f (p, z)) hq).mdifferentiableAt one_ne_zero)
    (ContMDiffAt.mfderiv_right (f := fun p z ↦ f (p, z)) (m := 0) hf
      (by simpa using hn)).continuousAt hz₀ hy₀ htr hdim

omit [IsRCLikeNormedField 𝕜] [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']
  [FiniteDimensional 𝕜 F] [IsManifold IP 1 P] [IsManifold I 1 X] [IsManifold IN 1 N]
  [IsManifold J 1 M] in
/-- For a family `f : P × X → M` that is `C^n` near `(p₀, z₀)` and a map `ι` that is `C^n` near
`y₀`, with `f (p₀, z₀) = ι y₀` and interior base points, the difference of `f` and `ι` read in
the extended charts at `p₀`, `z₀`, `y₀` and `ι y₀` is `C^n` near the base point. -/
private theorem eventually_contDiffAt_extChartAt_sub {n : WithTop ℕ∞}
    [IsManifold IP n P] [IsManifold I n X] [IsManifold IN n N] [IsManifold J n M]
    {f : P × X → M} {ι : N → M} {p₀ : P} {z₀ : X} {y₀ : N}
    (hι : ∀ᶠ y in 𝓝 y₀, ContMDiffAt IN J n ι y) (hfy : f (p₀, z₀) = ι y₀)
    (hf : ∀ᶠ q in 𝓝 (p₀, z₀), ContMDiffAt (IP.prod I) J n f q)
    (hp₀ : IP.IsInteriorPoint p₀) (hz₀ : I.IsInteriorPoint z₀) (hy₀ : IN.IsInteriorPoint y₀) :
    ∀ᶠ q in 𝓝 (extChartAt IP p₀ p₀, (extChartAt I z₀ z₀, extChartAt IN y₀ y₀)),
      ContDiffAt 𝕜 n (fun q : EP × (E × E') ↦
        extChartAt J (ι y₀) (f ((extChartAt IP p₀).symm q.1, (extChartAt I z₀).symm q.2.1)) -
          extChartAt J (ι y₀) (ι ((extChartAt IN y₀).symm q.2.2))) q := by
  set φP := extChartAt IP p₀
  set ψ := extChartAt I z₀
  set χ := extChartAt IN y₀
  set b : EP × (E × E') := (φP p₀, (ψ z₀, χ y₀))
  set T : EP × (E × E') → P × X := fun q ↦ (φP.symm q.1, ψ.symm q.2.1)
  set S : EP × (E × E') → N := fun q ↦ χ.symm q.2.2
  have hTc : ContinuousAt T b :=
    ((continuousAt_extChartAt_symm p₀).comp (x := b) continuousAt_fst).prodMk
      ((continuousAt_extChartAt_symm z₀).comp (x := b) (continuousAt_fst.comp continuousAt_snd))
  have hSc : ContinuousAt S b :=
    (continuousAt_extChartAt_symm y₀).comp (x := b) (continuousAt_snd.comp continuousAt_snd)
  have hTb : T b = (p₀, z₀) := by simp [T, b, φP, ψ]
  have hSb : S b = y₀ := by simp [S, b, χ]
  have hT := hTc.tendsto
  have hS := hSc.tendsto
  rw [hTb] at hT
  rw [hSb] at hS
  have hsrcf : (chartAt G (ι y₀)).source ∈ 𝓝 (f (p₀, z₀)) := by
    rw [hfy]; exact chart_source_mem_nhds G _
  have hsrcι : (chartAt G (ι y₀)).source ∈ 𝓝 (ι y₀) := chart_source_mem_nhds G _
  have hint₁ : ∀ᶠ q in 𝓝 b, q.1 ∈ interior φP.target :=
    continuousAt_fst.eventually_mem (isOpen_interior.mem_nhds (IP.isInteriorPoint_iff.1 hp₀))
  have hint₂ : ∀ᶠ q in 𝓝 b, q.2.1 ∈ interior ψ.target :=
    (continuousAt_fst.comp continuousAt_snd).eventually_mem
      (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.1 hz₀))
  have hint₃ : ∀ᶠ q in 𝓝 b, q.2.2 ∈ interior χ.target :=
    (continuousAt_snd.comp continuousAt_snd).eventually_mem
      (isOpen_interior.mem_nhds (IN.isInteriorPoint_iff.1 hy₀))
  filter_upwards [hint₁, hint₂, hint₃, hT.eventually hf, hS.eventually hι,
    hT.eventually (hf.self_of_nhds.continuousAt.eventually_mem hsrcf),
    hS.eventually ((hι.self_of_nhds).continuousAt.eventually_mem hsrcι)]
    with q h₁ h₂ h₃ hfq hιq hsf hsι
  have hTq : ContMDiffAt 𝓘(𝕜, EP × (E × E')) (IP.prod I) n T q :=
    (((contMDiffOn_extChartAt_symm p₀).contMDiffAt (mem_interior_iff_mem_nhds.1 h₁)).comp q
      contDiffAt_fst.contMDiffAt).prodMk
    (((contMDiffOn_extChartAt_symm z₀).contMDiffAt (mem_interior_iff_mem_nhds.1 h₂)).comp q
      (contDiffAt_fst.comp q contDiffAt_snd).contMDiffAt)
  have hSq : ContMDiffAt 𝓘(𝕜, EP × (E × E')) IN n S q :=
    ((contMDiffOn_extChartAt_symm y₀).contMDiffAt (mem_interior_iff_mem_nhds.1 h₃)).comp q
      (contDiffAt_snd.comp q contDiffAt_snd).contMDiffAt
  exact ((contMDiffAt_extChartAt' hsf).comp q (hfq.comp q hTq)).contDiffAt.sub
    ((contMDiffAt_extChartAt' hsι).comp q (hιq.comp q hSq)).contDiffAt

omit [IsManifold IP 1 P] [IsManifold I 1 X] [IsManifold IN 1 N] [IsManifold J 1 M] in
/-- A transverse intersection point of a family `f : P × X → M`, jointly `C^n` near `(p₀, z₀)`,
with a map `ι` that is `C^n` near `y₀`, is followed near `p₀` by a map `ζ` that is `C^n` near
`p₀`: the smooth implicit function theorem for the equation of
`exists_continuousOn_extChartAt_sub_eq_zero`, read in a chart of `P` as well. -/
private theorem exists_eventually_contMDiffAt_mem_range [CompleteSpace EP] {n : WithTop ℕ∞}
    [IsManifold IP n P] [IsManifold I n X] [IsManifold IN n N] [IsManifold J n M]
    {f : P × X → M} {ι : N → M} {p₀ : P} {z₀ : X} {y₀ : N}
    (hι : ∀ᶠ y in 𝓝 y₀, ContMDiffAt IN J n ι y) (hfy : f (p₀, z₀) = ι y₀)
    (hf : ∀ᶠ q in 𝓝 (p₀, z₀), ContMDiffAt (IP.prod I) J n f q) (hn : 1 ≤ n)
    (hp₀ : IP.IsInteriorPoint p₀) (hz₀ : I.IsInteriorPoint z₀) (hy₀ : IN.IsInteriorPoint y₀)
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤)
    (hdim : finrank 𝕜 E + finrank 𝕜 E' = finrank 𝕜 F) :
    ∃ ζ : P → X, ζ p₀ = z₀ ∧ ∀ᶠ p in 𝓝 p₀, ContMDiffAt IP I n ζ p ∧ f (p, ζ p) ∈ range ι := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  have : CompleteSpace E' := FiniteDimensional.completeSpace 𝕜 E'
  have : CompleteSpace F := FiniteDimensional.completeSpace 𝕜 F
  have hn₀ : n ≠ 0 := by rintro rfl; exact absurd hn (by simp)
  set φP := extChartAt IP p₀
  set ψ := extChartAt I z₀
  set χ := extChartAt IN y₀
  set φ := extChartAt J (ι y₀)
  set e₀ := φP p₀
  set u₀ := ψ z₀
  set v₀ := χ y₀
  set b : EP × (E × E') := (e₀, (u₀, v₀))
  set T : EP × (E × E') → P × X := fun q ↦ (φP.symm q.1, ψ.symm q.2.1)
  set S : EP × (E × E') → N := fun q ↦ χ.symm q.2.2
  set Φ : EP × (E × E') → F := fun q ↦ φ (f (T q)) - φ (ι (S q))
  have hΦd : ∀ᶠ q in 𝓝 b, ContDiffAt 𝕜 n Φ q :=
    eventually_contDiffAt_extChartAt_sub hι hfy hf hp₀ hz₀ hy₀
  set s := interior {q | ContDiffAt 𝕜 n Φ q}
  have hs : IsOpen s := isOpen_interior
  have hbs : b ∈ s := mem_interior_iff_mem_nhds.2 hΦd
  have hΦs : ContDiffOn 𝕜 n Φ s := fun q hq ↦
    (interior_subset hq : ContDiffAt 𝕜 n Φ q).contDiffWithinAt
  set hcd := hΦs.contDiffAt (hs.mem_nhds hbs)
  -- The derivative of the equation in `(u, v)` at the base point is `(a, b) ↦ df a - dι b`,
  -- which is invertible.
  have he : (fun x ↦ Φ (e₀, x)) = fun x : E × E' ↦ φ (f (p₀, ψ.symm x.1)) - φ (ι (χ.symm x.2)) := by
    funext x
    simp [Φ, T, S, e₀, φP]
  have hpart := hasFDerivAt_extChartAt_sub ((ContMDiffAt.curry_right
    (f := fun p z ↦ f (p, z)) hf.self_of_nhds).mdifferentiableAt hn₀).hasMFDerivAt
    (hι.self_of_nhds.mdifferentiableAt hn₀).hasMFDerivAt hfy hz₀ hy₀
  rw [← he] at hpart
  have hi : (fderiv 𝕜 Φ b ∘L .inr 𝕜 EP (E × E')).IsInvertible := by
    rw [(((hcd.differentiableAt hn₀).hasFDerivAt).comp (u₀, v₀)
      (hasFDerivAt_prodMk_right e₀ (u₀, v₀))).unique hpart]
    exact ContinuousLinearMap.isInvertible_comp_fst_sub_comp_snd_of_sup_range_eq_top htr hdim.le
  -- The smooth implicit function `g`, defined and `C^n` on the open set `U` around `e₀`, and the
  -- map `ζ` that it gives, read back through the chart of `X`.
  obtain ⟨U, hU, he₀U, hgU⟩ := hΦs.exists_isOpen_contDiffOn_implicitFunction hs hbs hn₀ hi
  set g := hcd.implicitFunction hn₀ hi
  have hg₀ : g (φP p₀) = (u₀, v₀) := hcd.implicitFunction_apply_self hn₀ hi
  have hΦb : Φ b = 0 := by simp [Φ, T, S, b, φP, ψ, χ, e₀, u₀, v₀, hfy]
  have hgc : ContinuousAt (fun p ↦ g (φP p)) p₀ :=
    (hgU.continuousOn.continuousAt (hU.mem_nhds he₀U)).comp (x := p₀) (continuousAt_extChartAt p₀)
  have hgt := hgc.tendsto
  rw [hg₀] at hgt
  set ζ : P → X := fun p ↦ ψ.symm (g (φP p)).1
  have hζ₀ : ζ p₀ = z₀ := by simp [ζ, hg₀, u₀, ψ]
  have hζc : ContinuousAt ζ p₀ :=
    (continuousAt_extChartAt_symm z₀).comp_of_eq (continuousAt_fst.comp hgc) (by simp [hg₀, u₀, ψ])
  refine ⟨ζ, hζ₀, ?_⟩
  -- Near `p₀`: `φP p` lies in `U` and `g (φP p)` solves the equation; `ζ p` lies in the interior
  -- of the chart's target; and `p`, `f (p, ζ p)` and the point of `ι` that `g` gives lie in the
  -- sources of the charts.
  have hφP := (continuousAt_extChartAt (I := IP) p₀).tendsto
  have hfζ : Tendsto (fun p ↦ f (p, ζ p)) (𝓝 p₀) (𝓝 (f (p₀, z₀))) := by
    have h := (continuousAt_id.prodMk hζc).tendsto
    rw [hζ₀] at h
    exact hf.self_of_nhds.continuousAt.tendsto.comp h
  have hιc : Tendsto (fun p ↦ ι (χ.symm (g (φP p)).2)) (𝓝 p₀) (𝓝 (ι y₀)) := by
    have h := (continuousAt_extChartAt_symm y₀).tendsto.comp (continuousAt_snd.tendsto.comp hgt)
    simp only [extChartAt_to_inv] at h
    exact hι.self_of_nhds.continuousAt.tendsto.comp h
  filter_upwards [hφP.eventually (hU.mem_nhds he₀U),
    hφP.eventually (hcd.eventually_apply_implicitFunction hn₀ hi),
    hgt.eventually ((continuousAt_fst (p := (u₀, v₀))).eventually_mem
      (isOpen_interior.mem_nhds (I.isInteriorPoint_iff.1 hz₀))),
    extChartAt_source_mem_nhds (I := IP) p₀,
    hfζ.eventually_mem (by rw [hfy]; exact extChartAt_source_mem_nhds (I := J) (ι y₀)),
    hιc.eventually_mem (extChartAt_source_mem_nhds (I := J) (ι y₀))]
    with p hpU hpΦ hpint hpsrc hfsrc hιsrc
  refine ⟨?_, ⟨χ.symm (g (φP p)).2, ?_⟩⟩
  · -- `ζ` is the chart inverse, composed with `g` and the chart of `P`.
    exact ((contMDiffOn_extChartAt_symm z₀).contMDiffAt (mem_interior_iff_mem_nhds.1 hpint)).comp
      p ((contDiffAt_fst.comp _ (hgU.contDiffAt (hU.mem_nhds hpU))).contMDiffAt.comp p
        (contMDiffAt_extChartAt' (by rwa [← extChartAt_source IP])))
  · -- The equation in charts says that `φ` takes the same value at `f (p, ζ p)` and at a point of
    -- the image of `ι`, and `φ` is injective on its source.
    have h : Φ (φP p, g (φP p)) = 0 := hpΦ.trans hΦb
    simp only [Φ, T, S, sub_eq_zero, φP.left_inv hpsrc] at h
    exact φ.injOn hιsrc hfsrc h.symm

omit [IsManifold I 1 X] [IsManifold IN 1 N] [IsManifold J 1 M] [IsManifold IP 1 P] in
/-- **Following a transverse intersection point of a smooth family, smoothly.** Let
`f : P × X → M` be a family over a manifold `P` that is jointly `C^n` near `(p₀, z₀)`, with
`1 ≤ n`, and let `ι : N → M` be an inducing map that is `C^n` near `y₀`, with
`f (p₀, z₀) = ι y₀`, where `p₀`, `z₀` and `y₀` are interior points. Suppose that the ranges of
the differentials of `f (p₀, ·)` at `z₀` and of `ι` at `y₀` span the tangent space of `M`, and
that `dim X + dim N = dim M`. Then for every neighbourhood `U` of `p₀` there are an open
neighbourhood `V ⊆ U` of `p₀`, a neighbourhood `W` of `z₀` and a map `ζ : P → X`, of class `C^n`
on `V`, with `ζ p₀ = z₀`, such that for `p ∈ V` the point `ζ p` is the only `z ∈ W` with
`f (p, z)` in the image of `ι`.

For `ι` one may take a `TauCeti.SmoothEmbedding` of class `C^n`. This is the continuation of a
transverse intersection point by the implicit function theorem, as in Lee [Lee2013, Theorem C.40]
and Pardon [Pardon2016, §9.2]; the model space of `P` is only assumed complete. -/
theorem exists_contMDiffOn_mem_range_continuation [CompleteSpace EP] {n : WithTop ℕ∞}
    [IsManifold IP n P] [IsManifold I n X] [IsManifold IN n N] [IsManifold J n M]
    {f : P × X → M} {ι : N → M} (hιi : IsInducing ι) {p₀ : P} {z₀ : X} {y₀ : N}
    (hι : ∀ᶠ y in 𝓝 y₀, ContMDiffAt IN J n ι y) (hfy : f (p₀, z₀) = ι y₀)
    (hf : ∀ᶠ q in 𝓝 (p₀, z₀), ContMDiffAt (IP.prod I) J n f q) (hn : 1 ≤ n)
    (hp₀ : IP.IsInteriorPoint p₀) (hz₀ : I.IsInteriorPoint z₀) (hy₀ : IN.IsInteriorPoint y₀)
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤)
    (hdim : finrank 𝕜 E + finrank 𝕜 E' = finrank 𝕜 F) :
    ∀ U ∈ 𝓝 p₀, ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ∃ W ∈ 𝓝 z₀, ∃ ζ : P → X,
      ζ p₀ = z₀ ∧ ContMDiffOn IP I n ζ V ∧ ∀ p ∈ V, ζ p ∈ W ∧ f (p, ζ p) ∈ range ι ∧
        ∀ z ∈ W, f (p, z) ∈ range ι → z = ζ p := by
  have : IsManifold IP 1 P := IsManifold.of_le hn
  have : IsManifold I 1 X := IsManifold.of_le hn
  have : IsManifold IN 1 N := IsManifold.of_le hn
  have : IsManifold J 1 M := IsManifold.of_le hn
  intro U hU
  obtain ⟨ζ, hζ₀, hev⟩ := exists_eventually_contMDiffAt_mem_range hι hfy hf hn hp₀ hz₀ hy₀ htr
    hdim
  set S := interior {p | ContMDiffAt IP I n ζ p ∧ f (p, ζ p) ∈ range ι}
  have hS : S ∈ 𝓝 p₀ := isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hev)
  obtain ⟨V, hVo, hp₀V, hVU, W, hW, ζ', -, -, hζ'⟩ :=
    exists_continuousOn_mem_range_continuation_of_contMDiffAt hιi (hι.self_of_nhds.of_le hn) hfy
      hf.self_of_nhds hn hz₀ hy₀ htr hdim (U ∩ S) (inter_mem hU hS)
  have hSp : ∀ p ∈ V, ContMDiffAt IP I n ζ p ∧ f (p, ζ p) ∈ range ι :=
    fun p hp ↦ interior_subset (hVU hp).2
  have hζc : ContinuousOn ζ V := fun p hp ↦ (hSp p hp).1.continuousAt.continuousWithinAt
  refine ⟨V ∩ ζ ⁻¹' interior W, hζc.isOpen_inter_preimage hVo isOpen_interior,
    ⟨hp₀V, by rw [mem_preimage, hζ₀]; exact mem_interior_iff_mem_nhds.2 hW⟩,
    fun p hp ↦ (hVU hp.1).1, W, hW, ζ, hζ₀, fun p hp ↦ (hSp p hp.1).1.contMDiffWithinAt, ?_⟩
  rintro p ⟨hpV, hpW⟩
  have hζW : ζ p ∈ W := interior_subset hpW
  refine ⟨hζW, (hSp p hpV).2, fun z hz hzι ↦ ?_⟩
  obtain ⟨-, -, huniq⟩ := hζ' p hpV
  rw [huniq z hz hzι, huniq _ hζW (hSp p hpV).2]

end ContMDiff

section Derivative

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace 𝕜 EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners 𝕜 EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

omit [IsRCLikeNormedField 𝕜] [FiniteDimensional 𝕜 E] [IsManifold I 1 X] [FiniteDimensional 𝕜 E']
  [IsManifold IN 1 N] [FiniteDimensional 𝕜 F] [IsManifold J 1 M] in
/-- **The derivative of a followed intersection point.** Let `f : P × X → M` be differentiable at
`(p₀, z₀)`, and let `ι : N → M` be an inducing map that is an immersion at `y₀` in the sense of
differentials, with `f (p₀, z₀) = ι y₀`. If `ζ : P → X` is differentiable at `p₀`, with
`ζ p₀ = z₀` and `f (p, ζ p)` in the image of `ι` for `p` near `p₀`, then for every tangent vector
`v` of `P` at `p₀`, the differential of `f (p₀, ·)` at `z₀` applied to the derivative of `ζ` along
`v`, plus the partial derivative of `f` in `p` at `(p₀, z₀)` along `v`, lies in the range of the
differential of `ι` at `y₀`. -/
theorem mfderiv_apply_mfderiv_add_mfderiv_mem_range {f : P × X → M} {ι : N → M}
    (hιi : IsInducing ι) {p₀ : P} {z₀ : X} {y₀ : N} (hι : IsDiffImmersionAt IN J ι y₀)
    (hfy : f (p₀, z₀) = ι y₀) (hf : MDifferentiableAt (IP.prod I) J f (p₀, z₀)) {ζ : P → X}
    (hζ₀ : ζ p₀ = z₀) (hζ : MDifferentiableAt IP I ζ p₀)
    (hmem : ∀ᶠ p in 𝓝 p₀, f (p, ζ p) ∈ range ι) (v : TangentSpace IP p₀) :
    mfderiv I J (fun z ↦ f (p₀, z)) z₀ (mfderiv IP I ζ p₀ v) +
        mfderiv IP J (fun p ↦ f (p, z₀)) p₀ v ∈
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap := by
  subst hζ₀
  have hpr : HasMFDerivAt IP (IP.prod I) (fun p ↦ (p, ζ p)) p₀
      ((ContinuousLinearMap.id 𝕜 EP).prod (mfderiv IP I ζ p₀)) :=
    (hasMFDerivAt_id p₀).prodMk hζ.hasMFDerivAt
  have hc := hf.hasMFDerivAt.comp p₀ hpr
  have h := hι.range_mfderiv_le_of_eventually_mem_range hιi hc.mdifferentiableAt hfy hmem
    (LinearMap.mem_range_self _ v)
  have he : (mfderiv (IP.prod I) J f (p₀, ζ p₀) ∘L
      (ContinuousLinearMap.id 𝕜 EP).prod (mfderiv IP I ζ p₀)) v =
      mfderiv I J (fun z ↦ f (p₀, z)) (ζ p₀) (mfderiv IP I ζ p₀ v) +
        mfderiv IP J (fun p ↦ f (p, ζ p₀)) p₀ v := by
    -- `(A ∘L (id.prod B)) v` is `A (v, B v)` by definition
    exact (mfderiv_prod_eq_add_apply hf).trans (add_comm _ _)
  rw [hc.mfderiv] at h
  exact he ▸ h

omit [IsManifold I 1 X] [IsManifold IN 1 N] [IsManifold J 1 M] in
/-- **The derivative of a followed transverse intersection point.** Let `f : P × X → M` be
differentiable at `(p₀, z₀)`, and let `ι : N → M` be an inducing map with `f (p₀, z₀) = ι y₀`.
Let `ζ : P → X` be differentiable at `p₀`, with `ζ p₀ = z₀` and `f (p, ζ p)` in the image of `ι`
for `p` near `p₀`. Suppose that the ranges of the differentials of `f (p₀, ·)` at `z₀` and of `ι`
at `y₀` span the tangent space of `M`, and that `dim X + dim N = dim M`. Then the differential of
`f (p₀, ·)` at `z₀`, followed by the quotient map, is an isomorphism from the tangent space of `X`
at `z₀` onto the tangent space of `M` at `ι y₀` modulo the range of the differential of `ι` at
`y₀` (`LinearMap.equivQuotientOfCodisjointRange`), and the derivative of `ζ` at `p₀` along a
tangent vector `v` is minus its inverse applied to the class of the partial derivative of `f` in
`p` at `(p₀, z₀)` along `v`.

The two hypotheses on the differentials make that of `ι` at `y₀` injective, so `ι` is an
immersion at `y₀` and `SymplecticGeometry.mfderiv_apply_mfderiv_add_mfderiv_mem_range` applies.

This is the formula for the derivative of the solution of the implicit function theorem, as in
Lee [Lee2013, Theorem C.40], for the equation of an intersection point of `f (p, ·)` with `ι` as
in Pardon [Pardon2016, §9.2]; here the differentiability of `ζ` at `p₀` is a hypothesis. -/
theorem mfderiv_eq_neg_equivQuotientOfCodisjointRange_symm {f : P × X → M} {ι : N → M}
    (hιi : IsInducing ι) {p₀ : P} {z₀ : X} {y₀ : N} (hfy : f (p₀, z₀) = ι y₀)
    (hf : MDifferentiableAt (IP.prod I) J f (p₀, z₀)) {ζ : P → X} (hζ₀ : ζ p₀ = z₀)
    (hζ : MDifferentiableAt IP I ζ p₀) (hmem : ∀ᶠ p in 𝓝 p₀, f (p, ζ p) ∈ range ι)
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤)
    (hdim : finrank 𝕜 E + finrank 𝕜 E' = finrank 𝕜 F) (v : TangentSpace IP p₀) :
    mfderiv IP I ζ p₀ v = -(LinearMap.equivQuotientOfCodisjointRange (codisjoint_iff.mpr htr)
      ((Nat.add_le_add_left (LinearMap.finrank_range_le _) _).trans hdim.le)).symm
        (Submodule.Quotient.mk (mfderiv IP J (fun p ↦ f (p, z₀)) p₀ v)) := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have hι : IsDiffImmersionAt IN J ι y₀ := .of_injective_of_finiteDimensional
    (LinearMap.injective_of_sup_range_eq_top ((sup_comm _ _).trans htr)
      ((add_comm _ _).trans hdim).le)
  exact LinearMap.eq_neg_equivQuotientOfCodisjointRange_symm_mk_of_add_mem (codisjoint_iff.mpr htr)
    ((Nat.add_le_add_left (LinearMap.finrank_range_le _) _).trans hdim.le)
    (mfderiv_apply_mfderiv_add_mfderiv_mem_range hιi hι hfy hf hζ₀ hζ hmem v)

omit [IsManifold I 1 X] [IsManifold IN 1 N] [IsManifold J 1 M] in
/-- **Following a transverse intersection point of a smooth family, with its derivative.** Let
`f : P × X → M` be a family over a manifold `P` that is jointly `C^n` near `(p₀, z₀)`, with
`1 ≤ n`, and let `ι : N → M` be an inducing map that is `C^n` near `y₀`, with
`f (p₀, z₀) = ι y₀`, where `p₀`, `z₀` and `y₀` are interior points and the model space of `P` is
complete. Suppose that the ranges of the differentials of `f (p₀, ·)` at `z₀` and of `ι` at `y₀`
span the tangent space of `M`, and that `dim X + dim N = dim M`. Then for every neighbourhood
`U` of `p₀` there are an open neighbourhood `V ⊆ U` of `p₀`, a neighbourhood `W` of `z₀` and a
map `ζ : P → X`, of class `C^n` on `V`, with `ζ p₀ = z₀`, such that for `p ∈ V` the point `ζ p`
is the only `z ∈ W` with `f (p, z)` in the image of `ι`. Moreover, for every tangent vector `v`
of `P` at `p₀`, the differential of `f (p₀, ·)` at `z₀` applied to the derivative of `ζ` along
`v`, plus the partial derivative of `f` in `p` at `(p₀, z₀)` along `v`, lies in the range of the
differential of `ι` at `y₀`; and the derivative of `ζ` along `v` is minus the inverse of the
isomorphism `LinearMap.equivQuotientOfCodisjointRange`, induced by the differential of
`f (p₀, ·)` at `z₀`, applied to the class of that partial derivative.

This combines `SymplecticGeometry.exists_contMDiffOn_mem_range_continuation` with
`SymplecticGeometry.mfderiv_eq_neg_equivQuotientOfCodisjointRange_symm`, the second form of the
derivative; the first is that of `SymplecticGeometry.mfderiv_apply_mfderiv_add_mfderiv_mem_range`.
It is the implicit
function theorem together with the formula for the derivative of its solution, as in Lee
[Lee2013, Theorem C.40], for the equation of an intersection point of `f (p, ·)` with `ι` as in
Pardon [Pardon2016, §9.2]; the model space of `P` is only assumed complete. -/
theorem exists_contMDiffOn_mem_range_continuation_mfderiv [CompleteSpace EP] {n : WithTop ℕ∞}
    [IsManifold IP n P] [IsManifold I n X] [IsManifold IN n N] [IsManifold J n M]
    {f : P × X → M} {ι : N → M} (hιi : IsInducing ι) {p₀ : P} {z₀ : X} {y₀ : N}
    (hι : ∀ᶠ y in 𝓝 y₀, ContMDiffAt IN J n ι y) (hfy : f (p₀, z₀) = ι y₀)
    (hf : ∀ᶠ q in 𝓝 (p₀, z₀), ContMDiffAt (IP.prod I) J n f q) (hn : 1 ≤ n)
    (hp₀ : IP.IsInteriorPoint p₀) (hz₀ : I.IsInteriorPoint z₀) (hy₀ : IN.IsInteriorPoint y₀)
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤)
    (hdim : finrank 𝕜 E + finrank 𝕜 E' = finrank 𝕜 F) :
    ∀ U ∈ 𝓝 p₀, ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ V ⊆ U ∧ ∃ W ∈ 𝓝 z₀, ∃ ζ : P → X,
      ζ p₀ = z₀ ∧ ContMDiffOn IP I n ζ V ∧
      (∀ p ∈ V, ζ p ∈ W ∧ f (p, ζ p) ∈ range ι ∧ ∀ z ∈ W, f (p, z) ∈ range ι → z = ζ p) ∧
      ∀ v : TangentSpace IP p₀,
        mfderiv I J (fun z ↦ f (p₀, z)) z₀ (mfderiv IP I ζ p₀ v) +
            mfderiv IP J (fun p ↦ f (p, z₀)) p₀ v ∈
          LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap ∧
        mfderiv IP I ζ p₀ v = -(LinearMap.equivQuotientOfCodisjointRange
          (codisjoint_iff.mpr htr)
          ((Nat.add_le_add_left (LinearMap.finrank_range_le _) _).trans hdim.le)).symm
            (Submodule.Quotient.mk (mfderiv IP J (fun p ↦ f (p, z₀)) p₀ v)) := by
  intro U hU
  obtain ⟨V, hVo, hp₀V, hVU, W, hW, ζ, hζ₀, hζ, hζV⟩ :=
    exists_contMDiffOn_mem_range_continuation hιi hι hfy hf hn hp₀ hz₀ hy₀ htr hdim U hU
  have hn₀ : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hfd := hf.self_of_nhds.mdifferentiableAt hn₀
  have hζd := (hζ.contMDiffAt (hVo.mem_nhds hp₀V)).mdifferentiableAt hn₀
  have hmem : ∀ᶠ p in 𝓝 p₀, f (p, ζ p) ∈ range ι :=
    eventually_of_mem (hVo.mem_nhds hp₀V) fun p hp ↦ (hζV p hp).2.1
  refine ⟨V, hVo, hp₀V, hVU, W, hW, ζ, hζ₀, hζ, hζV, fun v ↦ ?_⟩
  have h := mfderiv_eq_neg_equivQuotientOfCodisjointRange_symm hιi hfy hfd hζ₀ hζd hmem htr hdim v
  refine ⟨?_, h⟩
  -- `d_z f (-a) + w = -(d_z f a - w)`, and `d_z f a - w` lies in the range for `a` the inverse of
  -- the quotient isomorphism applied to the class of `w`.
  rw [h, map_neg, neg_add_eq_sub, ← neg_sub]
  exact neg_mem (LinearMap.apply_equivQuotientOfCodisjointRange_symm_mk_sub_mem _ _ _)

end Derivative

end SymplecticGeometry

end
