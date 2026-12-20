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
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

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
`SymplecticGeometry.exists_continuousOn_mem_range_continuation_of_contMDiffAt`.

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

The proof of the existence reads everything in the extended charts of `X` at `z₀`, of `N` at `y₀`
and of `M` at `ι y₀`, and solves `φ (f (p, ψ u)) - φ (ι (χ v)) = 0` for `(u, v)` with the implicit
function theorem with a topological parameter,
`SymplecticGeometry.exists_continuousOn_zero_continuation`.
The derivatives of the two terms come from
`SymplecticGeometry.eventually_hasFDerivAt_extChartAt_slice`, applied to `ι` with the one-point
parameter space `Unit`, and their
continuity from the hypothesis on `f` and from Mathlib's `ContMDiffAt.mfderiv_const`. At the base
point the derivative in `(u, v)` is `(a, b) ↦ df a - dι b`, which is injective by
`LinearMap.injective_coprod_of_sup_range_eq_top`, and hence invertible by the dimension count
(Tau Ceti's `ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq`). Since `ι` is
inducing, the points of its image near `ι y₀` come from points near `y₀`, which gives the
uniqueness.

## Main results

* `SymplecticGeometry.exists_continuousOn_mem_range_continuation`: existence, uniqueness near
  `z₀` and continuity in the parameter of the intersection point of `f (p, ·)` with `ι`.
* `SymplecticGeometry.exists_continuousOn_mem_range_continuation_of_contMDiffAt`: the same for a
  family over a manifold that is jointly `C^n`, `1 ≤ n`, at the base point.
* `SymplecticGeometry.exists_continuousOn_mem_range_transverse_continuation`: the continued
  intersection point stays transverse.
* `SymplecticGeometry.mfderiv_apply_mfderiv_add_mfderiv_mem_range`: for a followed point `ζ`
  that is differentiable at `p₀`, the differential of `f (p₀, ·)` applied to the derivative of
  `ζ`, plus the partial derivative of `f` in `p`, lies in the range of the differential of `ι`.
* `SymplecticGeometry.mfderiv_eq_neg_equivQuotientOfCodisjointRange_symm`: under transversality
  and the dimension count, the derivative of `ζ` at `p₀` given by the quotient isomorphism.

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
  have hinv : (Φ' (p₀, (u₀, v₀))).IsInvertible := by
    have hA₀ : A (p₀, u₀) = mfderiv I J (fun z ↦ f (p₀, z)) z₀ := by
      simp only [A, ψ, u₀, extChartAt_to_inv]
      exact TauCeti.Manifold.inTangentCoordinates_eq_self_of_eq _ _ _ rfl rfl
    have hB₀ : B v₀ = mfderiv IN J ι y₀ := by
      simp only [B, χ, v₀, extChartAt_to_inv]
      exact TauCeti.Manifold.inTangentCoordinates_eq_self_of_eq _ _ _ rfl rfl
    have hdim' : finrank 𝕜 (E × E') = finrank 𝕜 F := by rw [finrank_prod, hdim]
    refine (ContinuousLinearMap.isInvertible_iff_injective_of_finrank_eq hdim').2 ?_
    -- Name the two differentials as maps `E → F` and `E' → F`.
    obtain ⟨Df, hDf⟩ : ∃ D : E →L[𝕜] F, mfderiv I J (fun z ↦ f (p₀, z)) z₀ = D := ⟨_, rfl⟩
    obtain ⟨Dι, hDι⟩ : ∃ D : E' →L[𝕜] F, mfderiv IN J ι y₀ = D := ⟨_, rfl⟩
    rw [hDf, hDι] at htr
    rw [hDf] at hA₀
    rw [hDι] at hB₀
    have hinj := LinearMap.injective_coprod_of_sup_range_eq_top (f := Df.toLinearMap)
      (g := -Dι.toLinearMap) (by rwa [LinearMap.range_neg]) hdim.le
    have heq : ⇑(Φ' (p₀, (u₀, v₀))) = ⇑(Df.toLinearMap.coprod (-Dι.toLinearMap)) := by
      funext x
      simp [Φ', hA₀, hB₀, sub_eq_add_neg]
    rw [heq]
    exact hinj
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
differentiability, of the solution. -/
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

end Derivative

end SymplecticGeometry

end
