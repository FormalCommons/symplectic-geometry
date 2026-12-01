/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.Basic
public import SymplecticGeometry.Geometry.Manifold.Morse.ComplexNegativity
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Basic
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import SymplecticGeometry.AlgebraicTopology.Homotopy.Relative.CellDimension
import SymplecticGeometry.Analysis.SpecialFunctions.Pow.Asymptotics
import SymplecticGeometry.Geometry.Manifold.Morse.Hessian
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CovariantDerivative.Linearization
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.Metric
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartHessian
import SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ChartTransition
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import SymplecticGeometry.LinearAlgebra.Complex.DominantLinearPart.Basic
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.MorseBott
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.Tube
import SymplecticGeometry.Topology.Category.TopCat.Pushout
import SymplecticGeometry.Topology.CWComplex.Gluing
import TauCeti.Analysis.Calculus.ContDiff.Differentiable
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Manifold.Morse.Deformation.Cofibration
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Critical points of `log |s_k|²` and Lefschetz connectivity for uniformly transverse sequences

Let `s` be an asymptotically holomorphic sequence of sections of the powers `PowerBundle P k`
which is uniformly transverse with constant `η` (`SymplecticGeometry.IsUniformlyTransverse`).
Then, for `k` large, at every point `x` where `s k` is differentiable, does not vanish, and is a
critical point of `y ↦ log ‖s k y‖ ^ 2` (Tau Ceti's `TauCeti.criticalPoints`), the norm of
`s k x` is at least `η`
(`SymplecticGeometry.IsUniformlyTransverse.le_norm_of_mem_criticalPoints`).

At such a point the `(1,0)`-part and the `(0,1)`-part of `powerConnection α k (s k) x` have equal
operator norms, since the connection is metric and the fibres are complex lines
(`CovariantDerivative.IsMetricCompatible.norm_oneZeroPart_eq_norm_zeroOnePart_of_log`). The
rescaled `(0,1)`-part is `O(k ^ (-1/2))` uniformly
(`SymplecticGeometry.RescaledUnitaryCharts.exists_rpow_mul_norm_zeroOnePart_powerConnection_le`),
so for `k` large the derivative term of `IsUniformlyTransverse` is below `η`, and the maximum
there is attained by `‖s k x‖`.

On a boundaryless manifold and for `η > 0`, this gives the second step: for `k` large, at such
a point `f = log ‖s k‖²` is complex negative for `J`
(`TauCeti.SmoothAlmostComplexStructure.IsComplexNegativeAt`):
`Hess f (v, v) + Hess f (J v, J v) < 0` for every nonzero tangent vector `v`
(`SymplecticGeometry.IsUniformlyTransverse.isComplexNegativeAt_log_norm_sq`). In the chart
centred at `x`, the reading `F` of `s k` has `|F 0| ≥ η` and a bounded first derivative, while its
`∂̄` reading, with its first derivative, and the derivative of the pushed-forward almost complex
structure are `O(k ^ (-1/2))`. So the chart estimate
`SymplecticGeometry.fderiv_fderiv_log_norm_sq_add_stdComplexStructure_le` bounds the sum by a
negative multiple of the square norm. The critical Hessian is carried to the chart by
`PartialDiffeomorph.criticalHessian_apply_eq_fderiv_fderiv`, and the derivative of the chart
carries `J` at `x` to the standard structure. The Morse index of `f` at `x` is then at least
half the dimension of `M`
(`SymplecticGeometry.IsUniformlyTransverse.finrank_div_two_le_manifoldMorseIndex`), by
`TauCeti.SmoothAlmostComplexStructure.IsComplexNegativeAt.finrank_div_two_le_manifoldMorseIndex`.

When `s k` is smooth, the negativity above passes to the critical points of the smooth
function `Bundle.logNormSq`, which is `y ↦ log ‖s k y‖²` on the open submanifold
`Bundle.nonzeroOpens` where `s k` does not vanish, for the restricted almost complex
structure `J.restrictOpen`
(`SymplecticGeometry.IsUniformlyTransverse.isComplexNegativeAt_logNormSq`),
by `TauCeti.SmoothAlmostComplexStructure.IsComplexNegativeAt.comp_subtypeVal`.

On a Hausdorff manifold, given `ε > 0` such that no point with `0 < ‖s k x‖² ≤ ε` is critical,
this function can then be made Morse without changing it on `{‖s k‖² ≤ ε}` and without losing the
index bound, by a compactly supported change; its sublevel set at `log ε` is still
`{‖s k‖² ≤ ε}`, `log ε` stays a regular value, the bands above it are compact, and the perturbed
function lies below one of its regular values, which can be taken above `log ε`
(`SymplecticGeometry.IsUniformlyTransverse.exists_isMorse_eqOn_logNormSq`, from
`TauCeti.SmoothAlmostComplexStructure.exists_isMorse_eqOn_preimage_Iic`).

The Morse theory of this perturbation gives a relative CW model of `W = {s k ≠ 0}` over
`A = {0 < ‖s k‖² ≤ ε}` with cells only in dimensions at least `dim M / 2`, together with the
homotopy extension property of `A` in `W`
(`SymplecticGeometry.IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_nonzeroOpens`).
Here `A` is the sublevel set `{g ≤ log ε}` and `W` the sublevel set `{g ≤ b}`. Starting from `A`
as a CW complex over itself, Tau Ceti's
`TauCeti.IsMorse.exists_relCWComplex_extension_homotopyEquiv_sublevel` adds one cell for each
critical point between the two levels, as Tau Ceti's own
`TauCeti.IsMorse.exists_relCWComplex_homotopyEquiv_sublevel` does with base the sublevel set, and
`TauCeti.hasHomotopyExtensionProperty_sublevel_of_isRegularValue` gives the homotopy extension
property. This is the form, with `A` and `W` as sets of `M`, that
`SymplecticGeometry.exists_relCWComplex_homotopyEquiv_of_isPushout` takes.

These are the first steps of the Morse theory of `log |s_k|²` away from the zero set.

The two bounds of the first step, read at a zero `x` of `s k` and for `η > 0`, give
transversality: there the first term of the maximum vanishes, so the rescaled `(1,0)`-part is at
least `η`, while the rescaled `(0,1)`-part is `O(k ^ (-1/2))`. For `k` large the `(0,1)`-part
has the smaller operator norm
(`SymplecticGeometry.IsUniformlyTransverse.eventually_norm_zeroOnePart_lt_norm_oneZeroPart`), and
`ContinuousLinearMap.surjective_add_of_norm_lt` makes their sum
`powerConnection α k (s k) x` surjective. At a zero this is the linearization of `s k`
(`CovariantDerivative.apply_eq_sectionLinearization`), so the linearization is surjective
(`SymplecticGeometry.IsUniformlyTransverse.eventually_surjective_sectionLinearization`), which is
the transversality hypothesis of the tube and Morse–Bott results on the zero set.

The inequality between the two parts is also stated by itself, with the `(1,0)`- and
`(0,1)`-parts written as `TauCeti.complexLinearPartContinuousLinearMap` and
`TauCeti.complexAntilinearPartContinuousLinearMap` for `J` and multiplication by `i`
(`IsUniformlyTransverse.eventually_norm_complexAntilinearPart_lt_norm_complexLinearPart`, in the
namespace `SymplecticGeometry`). This is the form of the hypothesis of the zero set criterion
`SymplecticGeometry.dualClass_zeroSet_eq_complexEulerClass_of_norm_dbar_lt`, and it needs no
differentiability of `s k`.

Together these give the milestone: for `k` large, `M` is homotopy equivalent to a relative CW
complex over the zero set `Z = {s k = 0}` with no cell of dimension below `dim M / 2`
(`SymplecticGeometry.IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_zeroSet`). Take
`ε > 0` below the threshold of the tube retraction
`SymplecticGeometry.exists_pos_forall_retraction_sublevel_norm_sq` and below that of
`SymplecticGeometry.exists_pos_forall_notMem_criticalPoints_log_norm_sq`. The interiors of the
tube `T = {‖s k‖² ≤ ε}` and of `W = {s k ≠ 0}` cover `M`, so `M` is the pushout of `T` and `W`
along `A = T ∩ W` (`CategoryTheory.IsPushout.of_interior_union_interior_eq_univ`). Gluing the
model of `W` over `A` to the tube, and moving the base to its deformation retract `Z`
(`SymplecticGeometry.exists_relCWComplex_homotopyEquiv_of_isPushout`), keeps the cells. The
intermediate results above assume `s k` smooth only for the `k` they concern, and asymptotic
holomorphy makes `s k` smooth for `k` large
(`RescaledUnitaryCharts.IsAsymptoticallyHolomorphic.eventually_contMDiff`).
When `Z` is nonempty, its inclusion into `M` is then `(dim M / 2 - 1)`-connected
(`SymplecticGeometry.IsUniformlyTransverse.isNConnected_zeroSet_inclusion`), by
`ContinuousMap.IsNConnected.of_relCWComplex_homotopyEquiv`, as there are no cells below `dim M / 2`;
a transverse zero also forces `dim M ≥ 2`, the real rank of the line bundle.

## One section at a time

Asymptotic holomorphy enters the argument above only through three facts about `s k`, for one
`k`: the rescaled `(0,1)`-part of `powerConnection α k (s k)` is below `η` everywhere; at the
points where `η ≤ ‖s k x‖`, the `1`-jet norms of `s k` and of `∂̄ (s k)` are at most some `C` and
`δ` with `δ / η + D.bound 1 * k ^ (-1/2) * C / η + δ * C / η ^ 2 < 1 / 4`, and the readings there
are regular enough; and `s k` is smooth. So the file first proves each step for a single section
`s` of `PowerBundle P k` under these hypotheses, together with `k₀ ≤ k`, `k ≠ 0` and
`η ≤ transversalityQuantity J α k s x` for all `x`:
`SymplecticGeometry.le_norm_of_mem_criticalPoints_of_le_transversalityQuantity`,
`SymplecticGeometry.surjective_sectionLinearization_of_le_transversalityQuantity`,
`SymplecticGeometry.RescaledUnitaryCharts.isComplexNegativeAt_log_norm_sq`, and, from complex
negativity alone, the Morse perturbation and the relative CW models
(`SymplecticGeometry.exists_relCWComplex_homotopyEquiv_zeroSet_of_isComplexNegativeAt`). The
relative CW model over the zero set and the connectivity of its inclusion for one section are
`SymplecticGeometry.RescaledUnitaryCharts.exists_relCWComplex_homotopyEquiv_zeroSet` and
`SymplecticGeometry.RescaledUnitaryCharts.isNConnected_zeroSet_inclusion`. The theorems about
uniformly transverse asymptotically holomorphic sequences are then corollaries, with
`δ = C * k ^ (-1/2)` for the constant `C` of the `1`-jet bounds.

## Small changes of uniformly transverse sequences

The results for one section also apply to sections that are not asymptotically holomorphic but
differ little from an asymptotically holomorphic sequence `s₀` that is uniformly transverse with
constant `η > 0`, for the metric `g(u, w) = σ(u, J w)`. There is `lam₀ > 0` such that, for `k`
large, a section `s` of `PowerBundle P k` with smooth readings, whose change `s - s₀ k` has
`1`-jet norm at most `lam₀` everywhere and `2`-jet norm at most `lam₀` wherever `η / 4 ≤ N y`,
for some `N ≥ ‖s₀ k‖`, satisfies the hypotheses of the results for one section with `η / 2`:
the transversality quantity moves by at most `lam₀`
(`SymplecticGeometry.RescaledUnitaryCharts.abs_transversalityQuantity_add_sub_le_jetNorm`); the
rescaled `(0,1)`-part of `s` is the norm of its `∂̄` reading at the centre
(`SymplecticGeometry.RescaledUnitaryCharts.rpow_mul_norm_zeroOnePart_powerConnection_eq`), which
is `O(k ^ (-1/2))` for `s₀ k` and at most the `1`-jet norm for the change; where
`η / 2 ≤ ‖s x‖` we have `η / 4 ≤ ‖s₀ k x‖`, so there the `1`-jet norm of `∂̄` of the change is at
most a constant times `lam₀`
(`SymplecticGeometry.RescaledUnitaryCharts.exists_dbarJetNorm_le_jetNorm`), and the error term of
the chart estimate is below `1 / 4` once `lam₀` and `k ^ (-1/2)` are small enough. This gives the
relative CW model and the connectivity of the zero set of `s`
(`IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_zeroSet_of_jetNorm_sub_le`
and `IsUniformlyTransverse.exists_isNConnected_zeroSet_inclusion_of_jetNorm_sub_le`, in the
namespace `SymplecticGeometry`).
The hypotheses are in the form in which the existence of Lefschetz pencils gives the components
of its changed pair, with `N` the norm of the pair `s₀ k`.

## References

* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997],
  Proposition 2 and §5.1
* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff ContinuousMap
open TauCeti Bundle Topology

namespace SymplecticGeometry

universe u

variable {E H : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, Nonempty (P x)] [∀ x, MulAction Circleᵐᵒᵖ (P x)]
  [PrincipalBundle Circle P] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}

/-! ### One section with small `∂̄` -/

section OneSection

omit [FiniteDimensional ℝ E] [CompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Norm at least `η` at the critical points of `log ‖s‖²`.** Let `s` be a section of
`PowerBundle P k`, differentiable and nonzero at a critical point `x` of
`y ↦ log (‖s y‖ ^ 2)`. If `η` is at most the transversality quantity of `s` at `x`, while
`(2π k)^(-1/2)` times the norm of the `(0,1)`-part of `powerConnection α k s x` is less than `η`,
then `η ≤ ‖s x‖`. -/
theorem le_norm_of_mem_criticalPoints_of_le_transversalityQuantity {k : ℕ}
    {s : Π y, PowerBundle P k y} {x : M} {η : ℝ} (ht : η ≤ transversalityQuantity J α k s x)
    (hd : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k s x)‖ < η)
    (hdiff : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) (hx : s x ≠ 0)
    (hcrit : x ∈ criticalPoints I (fun y ↦ Real.log (‖s y‖ ^ 2))) : η ≤ ‖s x‖ := by
  have heq := (isMetricCompatible_powerConnection α k).norm_oneZeroPart_eq_norm_zeroOnePart_of_log
    J (PowerBundle.finrank_eq_one P k x) hdiff hx (mem_criticalPoints.1 hcrit)
  rcases (le_transversalityQuantity_iff k s x).1 ht with h | h
  · exact h
  · rw [heq] at h
    exact absurd h hd.not_ge

omit [FiniteDimensional ℝ E] [CompactSpace M] [∀ x, Nonempty (P x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **The `(0,1)`-part is smaller than the `(1,0)`-part at a zero.** Let `x` be a zero of a
section `s` of `PowerBundle P k`. If `η` is at most the transversality quantity of `s` at `x`,
while `(2π k)^(-1/2)` times the norm of the `(0,1)`-part of `powerConnection α k s x` is less than
`η`, then that `(0,1)`-part has smaller operator norm than the `(1,0)`-part. -/
theorem norm_zeroOnePart_lt_norm_oneZeroPart_of_le_transversalityQuantity {k : ℕ}
    {s : Π y, PowerBundle P k y} {x : M} {η : ℝ} (ht : η ≤ transversalityQuantity J α k s x)
    (hd : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k s x)‖ < η)
    (hx : s x = 0) :
    ‖J.zeroOnePart (powerConnection α k s x)‖ < ‖J.oneZeroPart (powerConnection α k s x)‖ := by
  rw [transversalityQuantity_of_eq_zero hx] at ht
  exact lt_of_mul_lt_mul_left (hd.trans_le ht) (by positivity)

omit [FiniteDimensional ℝ E] [CompactSpace M] [∀ x, Nonempty (P x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Transversality at a zero.** Let `x` be a zero of a section `s` of `PowerBundle P k` where
`s` is differentiable. If `η` is at most the transversality quantity of `s` at `x`, while
`(2π k)^(-1/2)` times the norm of the `(0,1)`-part of `powerConnection α k s x` is less than `η`,
then the linearization of `s` at `x` is surjective. -/
theorem surjective_sectionLinearization_of_le_transversalityQuantity {k : ℕ}
    {s : Π y, PowerBundle P k y} {x : M} {η : ℝ} (ht : η ≤ transversalityQuantity J α k s x)
    (hd : (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k s x)‖ < η)
    (hdiff : MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) x) (hx : s x = 0) :
    Function.Surjective (sectionLinearization (F := PowerModel k) I id s x) := by
  rw [← (powerConnection α k).apply_eq_sectionLinearization hdiff hx,
    ← J.oneZeroPart_add_zeroOnePart (powerConnection α k s x)]
  exact ContinuousLinearMap.surjective_add_of_norm_lt (PowerBundle.finrank_eq_one P k x)
    (J.oneZeroPart_apply_almostComplexStructure _)
    (SmoothAlmostComplexStructure.isZeroOneForm_iff.1
      (SmoothAlmostComplexStructure.isZeroOneForm_zeroOnePart _))
    (norm_zeroOnePart_lt_norm_oneZeroPart_of_le_transversalityQuantity ht hd hx)

omit [FiniteDimensional ℝ E] [CompactSpace M] [∀ x, Nonempty (P x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- At a critical point `x` of `log ‖s‖²` where `s x ≠ 0` and the reading `F` of `s` in the chart
centred at `x` is `C²` at `0`, the sum of the critical Hessians in the directions `v` and `J v` is
the sum of the second derivatives of `log ‖F‖²` at `0` in the directions `u` and `J₀ u`, for `u`
the image of `v` under the derivative of the chart. -/
private theorem criticalHessian_add_criticalHessian_eq [I.Boundaryless]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) {k : ℕ} (hk : k₀ ≤ k) {x : M}
    {s : Π y, PowerBundle P k y} (hF : ContDiffAt ℝ 2 (D.reading k x s) 0) (hx : s x ≠ 0)
    (hcrit : x ∈ criticalPoints I (fun y ↦ Real.log (‖s y‖ ^ 2))) (v : TangentSpace I x) :
    criticalHessian I (fun y ↦ Real.log (‖s y‖ ^ 2)) x v v +
        criticalHessian I (fun y ↦ Real.log (‖s y‖ ^ 2)) x (J x v) (J x v) =
      fderiv ℝ (fderiv ℝ fun z ↦ Real.log (‖D.reading k x s z‖ ^ 2)) 0
          (mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) x v)
          (mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) x v) +
        fderiv ℝ (fderiv ℝ fun z ↦ Real.log (‖D.reading k x s z‖ ^ 2)) 0
          (stdComplexStructure ι (mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) x v))
          (stdComplexStructure ι (mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) x v)) := by
  set f : M → ℝ := fun y ↦ Real.log (‖s y‖ ^ 2)
  set g : StdSpace ι → ℝ := fun z ↦ Real.log (‖D.reading k x s z‖ ^ 2)
  have hx0 : D.chart k x x = 0 := D.apply_self hk x
  have hsrc : x ∈ (D.chart k x).source := D.mem_source hk x
  have hfg : f ∘ (D.chart k x).symm = g := funext fun z ↦ by
    simp only [f, g, Function.comp_apply, D.norm_reading]
  have hF0 : D.reading k x s 0 ≠ 0 := by
    rw [← norm_ne_zero_iff, D.norm_reading_apply_zero hk]
    exact norm_ne_zero_iff.2 hx
  have hg : ContDiffAt ℝ 2 (f ∘ (D.chart k x).symm) (D.chart k x x) := by
    rw [hfg, hx0]
    exact (Real.contDiffAt_log.2 (by positivity)).comp _ (hF.norm_sq ℝ)
  have hH (w : TangentSpace I x) :
      criticalHessian I f x w w = fderiv ℝ (fderiv ℝ g) 0
        (mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) x w)
        (mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) x w) := by
    rw [(D.chart k x).criticalHessian_apply_eq_fderiv_fderiv (by simp) hsrc hg hcrit, hfg, hx0]
  have hJv := D.mvfderiv_chart_apply_almostComplex hk x v
  rw [mvfderiv_apply_eq_mfderiv_apply, mvfderiv_apply_eq_mfderiv_apply] at hJv
  rw [hH, hH, ← hJv]


omit [FiniteDimensional ℝ E] [CompactSpace M] [∀ x, Nonempty (P x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- If the `1`-jet norm of the reading `F` of `s` in the chart centred at `x` is at most `C`, that
of its `∂̄` reading `G` at most `δ`, and `η ≤ ‖F 0‖` with `η > 0`, then the error term of the chart
estimate `fderiv_fderiv_log_norm_sq_add_stdComplexStructure_le` is at most
`δ / η + B * k ^ (-1/2) * C / η + δ * C / η ^ 2`, for `B` the bound of order `1` on the
derivative of the pushed-forward almost complex structure. -/
private theorem chartError_le (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hρ₀ : 0 < ρ₀)
    {k : ℕ} (hk : k₀ ≤ k) (hk0 : k ≠ 0) {x : M} {s : Π y, PowerBundle P k y} {C δ η : ℝ}
    (hη : 0 < η) (hjet : D.jetNorm k 1 s x ≤ C) (hdbar : D.dbarJetNorm k 1 s x ≤ δ)
    (hFη : η ≤ ‖D.reading k x s 0‖) :
    ‖fderiv ℝ (D.dbarReading k x s) 0‖ / ‖D.reading k x s 0‖ +
        ‖fderiv ℝ (J.chartPushforward (D.chart k x).toOpenPartialHomeomorph) 0‖ *
          ‖fderiv ℝ (D.reading k x s) 0‖ / ‖D.reading k x s 0‖ +
        ‖D.dbarReading k x s 0‖ * ‖fderiv ℝ (D.reading k x s) 0‖ / ‖D.reading k x s 0‖ ^ 2 ≤
      δ / η + D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C / η + δ * C / η ^ 2 := by
  set t : ℝ := (k : ℝ) ^ (-1 / 2 : ℝ)
  rw [D.dbarJetNorm_def] at hdbar
  rw [D.jetNorm_def] at hjet
  have hdG := (norm_fderiv_le_jetNormAt le_rfl _ _).trans hdbar
  have hG0 := (norm_le_jetNormAt 1 _ _).trans hdbar
  have hdF := (norm_fderiv_le_jetNormAt le_rfl _ _).trans hjet
  have hdJ := D.norm_fderiv_chartPushforward_zero_le hρ₀ hk (by omega) x
  have hbt : 0 ≤ D.bound 1 * t := hdJ.trans' (ContinuousLinearMap.opNorm_nonneg _)
  have hδ : 0 ≤ δ := hG0.trans' (norm_nonneg _)
  have hC0 : 0 ≤ C := hdF.trans' (norm_nonneg _)
  have h₁ := div_le_div₀ hδ hdG hη hFη
  have h₂ := div_le_div₀ (mul_nonneg hbt hC0) (mul_le_mul hdJ hdF (norm_nonneg _) hbt) hη hFη
  have h₃ := div_le_div₀ (mul_nonneg hδ hC0) (mul_le_mul hG0 hdF (norm_nonneg _) hδ)
    (by positivity) (pow_le_pow_left₀ hη.le hFη 2)
  exact add_le_add (add_le_add h₁ h₂) h₃

omit [FiniteDimensional ℝ E] [CompactSpace M] [∀ x, Nonempty (P x)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **The critical Hessian of `log ‖s‖²` is negative in complex directions where `∂̄ s` is
small.** On a boundaryless manifold, let `D` be rescaled unitary charts of radius `ρ₀ > 0`,
`k₀ ≤ k` with `k ≠ 0`, `s` a section of `PowerBundle P k`, and `x` a critical point of
`f = log (‖s‖ ^ 2)` with `η ≤ ‖s x‖` for some `η > 0`. Suppose that the reading of `s` in the
chart centred at `x` is `C²` at `0` and its `∂̄` reading differentiable there, that the `1`-jet
norm of `s` at `x` is at most `C` and that of `∂̄ s` at most `δ`, and that
`δ / η + D.bound 1 * k ^ (-1/2) * C / η + δ * C / η ^ 2 < 1 / 4`. Then `f` is complex negative
for `J` at `x`: `Hess f (v, v) + Hess f (J v, J v) < 0` for every nonzero tangent vector `v`. -/
theorem RescaledUnitaryCharts.isComplexNegativeAt_log_norm_sq [I.Boundaryless]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hρ₀ : 0 < ρ₀) {k : ℕ} (hk : k₀ ≤ k)
    (hk0 : k ≠ 0) {s : Π y, PowerBundle P k y} {x : M} {η C δ : ℝ} (hη : 0 < η)
    (hF : ContDiffAt ℝ 2 (D.reading k x s) 0) (hG : DifferentiableAt ℝ (D.dbarReading k x s) 0)
    (hjet : D.jetNorm k 1 s x ≤ C) (hdbar : D.dbarJetNorm k 1 s x ≤ δ)
    (herr : δ / η + D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C / η + δ * C / η ^ 2 < 1 / 4)
    (hle : η ≤ ‖s x‖) (hcrit : x ∈ criticalPoints I (fun y ↦ Real.log (‖s y‖ ^ 2))) :
    J.IsComplexNegativeAt (fun y ↦ Real.log (‖s y‖ ^ 2)) x := by
  have hx : s x ≠ 0 := norm_pos_iff.1 (hη.trans_le hle)
  refine SmoothAlmostComplexStructure.isComplexNegativeAt_def.2 fun v hv ↦ ?_
  have hsrc := D.mem_source hk x
  have hF0 : ‖D.reading k x s 0‖ = ‖s x‖ := by
    rw [D.norm_reading_apply_zero hk]
  have hJd := D.differentiableAt_chartPushforward_zero hk x
  rw [criticalHessian_add_criticalHessian_eq D hk hF hx hcrit v]
  have hu : (mfderiv I 𝓘(ℝ, StdSpace ι) (D.chart k x) x v : StdSpace ι) ≠ 0 := by
    intro h
    have hv' := (D.chart k x).mfderiv_symm_apply_mfderiv_apply (by simp) hsrc v
    rw [h, map_zero] at hv'
    exact hv hv'.symm
  refine (fderiv_fderiv_log_norm_sq_add_stdComplexStructure_le hF hJd
    (D.chartPushforward_zero hk x) hG
    (Filter.Eventually.of_forall (D.dbarReading_def k x s))
    (norm_ne_zero_iff.1 (hF0 ▸ norm_ne_zero_iff.2 hx)) _).trans_lt ?_
  -- The error term is below `1 / 4`.
  have hε := chartError_le D hρ₀ hk hk0 hη hjet hdbar (hF0 ▸ hle)
  refine mul_neg_of_neg_of_pos ?_ (pow_pos ((@norm_pos_iff (StdSpace ι) _).2 hu) 2)
  linarith

omit [FiniteDimensional ℝ E] [CompactSpace M] [∀ x, Nonempty (P x)]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Complex negativity passes to `{s ≠ 0}`.** On a boundaryless manifold, let `s` be a smooth
section of `PowerBundle P k` (`hsm`) such that `y ↦ log (‖s y‖ ^ 2)` is complex negative for `J`
at each of its critical points where `s` does not vanish. Then `g = logNormSq hsm` is complex
negative for `J.restrictOpen (nonzeroOpens hsm)` at each of its critical points. -/
theorem isComplexNegativeAt_logNormSq_of_isComplexNegativeAt [I.Boundaryless] {k : ℕ}
    {s : Π y, PowerBundle P k y} (hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (hneg : ∀ x, s x ≠ 0 → x ∈ criticalPoints I (fun y ↦ Real.log (‖s y‖ ^ 2)) →
      J.IsComplexNegativeAt (fun y ↦ Real.log (‖s y‖ ^ 2)) x) :
    ∀ x ∈ criticalPoints I (logNormSq hsm),
      (J.restrictOpen (nonzeroOpens hsm)).IsComplexNegativeAt (logNormSq hsm) x := by
  intro x hx
  rw [coe_logNormSq] at hx ⊢
  have hcrit := mem_criticalPoints_comp_subtypeVal.1 hx
  have hs0 : s x ≠ 0 := mem_nonzeroOpens.1 x.property
  have hf := ((contMDiff_norm_sq_bundle I ∞ (PowerModel k) (PowerBundle P k)).comp
    hsm).contMDiffAt.log (pow_ne_zero 2 (norm_ne_zero_iff.2 hs0))
  exact (hneg x hs0 hcrit).comp_subtypeVal (hf.of_le (by simp)) hcrit

omit [∀ x, Nonempty (P x)] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **A Morse perturbation of `log ‖s‖²` on `{s ≠ 0}` with index at least half the
dimension.** On a compact Hausdorff boundaryless manifold, let `s` be a smooth section of
`PowerBundle P k` (`hsm`) such that `f = logNormSq hsm` is complex negative for
`J.restrictOpen (nonzeroOpens hsm)` at each of its critical points, and let `ε > 0` be such that
`y ↦ log ‖s y‖²` has no critical point `x` with `0 < ‖s x‖² ≤ ε`. Then there is a Morse function
`g` on `U = nonzeroOpens hsm` which agrees with `f` where `‖s‖² ≤ ε` and whose sublevel set
`{g ≤ log ε}` is `{‖s‖² ≤ ε}`, such that `g - f` has compact support, whose Morse index at each
critical point is at least `dim M / 2`, for which `log ε` is a regular value, such that each band
`g⁻¹[log ε, b]` is compact, and which has a regular value `b > log ε` with `{g ≤ b}` all of
`U`. -/
theorem exists_isMorse_eqOn_logNormSq_of_isComplexNegativeAt [I.Boundaryless] [T2Space M]
    {k : ℕ} {s : Π y, PowerBundle P k y} (hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (hneg : ∀ x ∈ criticalPoints I (logNormSq hsm),
      (J.restrictOpen (nonzeroOpens hsm)).IsComplexNegativeAt (logNormSq hsm) x)
    {ε : ℝ} (hε : 0 < ε)
    (hcrit : ∀ x : M, 0 < ‖s x‖ ^ 2 → ‖s x‖ ^ 2 ≤ ε →
      x ∉ criticalPoints I (fun y ↦ Real.log (‖s y‖ ^ 2))) :
    ∃ g : C^∞⟮I, nonzeroOpens hsm; 𝓘(ℝ), ℝ⟯, IsMorse I g ∧
      (∀ x : nonzeroOpens hsm, ‖s x‖ ^ 2 ≤ ε → g x = logNormSq hsm x) ∧
      (∀ x : nonzeroOpens hsm, g x ≤ Real.log ε ↔ ‖s x‖ ^ 2 ≤ ε) ∧
      HasCompactSupport (fun x ↦ g x - logNormSq hsm x) ∧
      (∀ x ∈ criticalPoints I g, Module.finrank ℝ E / 2 ≤ manifoldMorseIndex I g x) ∧
      IsRegularValue I 𝓘(ℝ) g (Real.log ε) ∧
      (∀ b, IsCompact (g ⁻¹' Set.Icc (Real.log ε) b)) ∧
      ∃ b, Real.log ε < b ∧ IsRegularValue I 𝓘(ℝ) g b ∧ {x | g x ≤ b} = Set.univ := by
  have hpos (x : nonzeroOpens hsm) : 0 < ‖s x‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (mem_nonzeroOpens.1 x.property)) 2
  have hle (x : nonzeroOpens hsm) :
      Real.log ε ≤ logNormSq hsm x ↔ ε ≤ ‖s x‖ ^ 2 := by
    rw [logNormSq_apply, Real.log_le_log_iff hε (hpos x)]
  -- The superlevel set `{log ε ≤ f}` is `{ε ≤ ‖s‖²}`, a compact subset of `M` inside `U`.
  have hS : IsCompact {y : M | ε ≤ ‖s y‖ ^ 2} :=
    (isClosed_le continuous_const ((contMDiff_norm_sq_bundle I ∞ (PowerModel k)
      (PowerBundle P k)).comp hsm).continuous).isCompact
  have hSU : {y : M | ε ≤ ‖s y‖ ^ 2} ⊆ nonzeroOpens hsm := fun y hy ↦
    mem_nonzeroOpens.2 fun h ↦ by simp [h] at hy; linarith
  have hK : IsCompact (logNormSq hsm ⁻¹' Set.Ici (Real.log ε)) := by
    have he : logNormSq hsm ⁻¹' Set.Ici (Real.log ε) =
        Subtype.val ⁻¹' {y : M | ε ≤ ‖s y‖ ^ 2} := Set.ext fun x ↦ hle x
    rw [he, Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_left.2 hSU]
    exact hS
  have hcrit' (x : nonzeroOpens hsm) (hx : x ∈ criticalPoints I (logNormSq hsm)) :
      Real.log ε < logNormSq hsm x := by
    rw [coe_logNormSq, mem_criticalPoints_comp_subtypeVal] at hx
    refine lt_of_not_ge fun h ↦ hcrit x (hpos x) ?_ hx
    rwa [logNormSq_apply, Real.log_le_log_iff (hpos x) hε] at h
  obtain ⟨g, -, hgM, hgf, hIic, hgc, hgi, hreg, hgK, b, hεb, hb, hgb⟩ :=
    (J.restrictOpen (nonzeroOpens hsm)).exists_isMorse_eqOn_preimage_Iic hK hcrit' hneg
      Filter.univ_mem
  have hgle (x : nonzeroOpens hsm) : g x ≤ Real.log ε ↔ ‖s x‖ ^ 2 ≤ ε := by
    have h := Set.ext_iff.1 hIic x
    simp only [Set.mem_preimage, Set.mem_Iic] at h
    rw [h, logNormSq_apply, Real.log_le_log_iff (hpos x) hε]
  refine ⟨g, hgM, fun x hx ↦ hgf ?_, hgle, hgc, hgi, hreg,
    fun b ↦ hgK.of_isClosed_subset (isClosed_Icc.preimage (map_continuous g))
      (Set.preimage_mono Set.Icc_subset_Ici_self),
    b, hεb, hb, Set.eq_univ_of_forall fun x ↦ (hgb x).le⟩
  rw [Set.mem_preimage, Set.mem_Iic, logNormSq_apply]
  exact Real.log_le_log (hpos x) hx

omit [∀ x, Nonempty (P x)] [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **A relative CW model of `{s ≠ 0}` over `{0 < ‖s‖² ≤ ε}`.** In the setting of
`SymplecticGeometry.exists_isMorse_eqOn_logNormSq_of_isComplexNegativeAt`, write
`A = {x | 0 < ‖s x‖² ≤ ε}` and `W = {x | s x ≠ 0}`, the set of `nonzeroOpens hsm`. Then `A` has
the homotopy extension property in `W`, and `W` is homotopy equivalent to a Hausdorff relative CW
complex `X`, in the universe of `M`, over the image of a closed embedding `j : A → X`, with no
cell of dimension less than `dim M / 2`, by a homotopy equivalence `h` with `h (j a) = a`. -/
theorem exists_relCWComplex_homotopyEquiv_nonzeroOpens_of_isComplexNegativeAt [I.Boundaryless]
    [T2Space M] {k : ℕ} {s : Π y, PowerBundle P k y}
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (hneg : ∀ x ∈ criticalPoints I (logNormSq hsm),
      (J.restrictOpen (nonzeroOpens hsm)).IsComplexNegativeAt (logNormSq hsm) x)
    {ε : ℝ} (hε : 0 < ε)
    (hcrit : ∀ x : M, 0 < ‖s x‖ ^ 2 → ‖s x‖ ^ 2 ≤ ε →
      x ∉ criticalPoints I (fun y ↦ Real.log (‖s y‖ ^ 2))) :
    (∀ hAW : {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε} ⊆ (nonzeroOpens hsm : Set M),
      HasHomotopyExtensionProperty (Set.range (ContinuousMap.inclusion hAW))) ∧
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
      (j : C({x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε}, X))
      (_ : RelCWComplex (Set.univ : Set X) (Set.range j))
      (h : X ≃ₕ (nonzeroOpens hsm : Set M)),
      IsClosedEmbedding j ∧ (∀ a, (h (j a) : M) = a) ∧
      ∀ m < Module.finrank ℝ E / 2, IsEmpty (RelCWComplex.cell (Set.univ : Set X) m) := by
  set U := nonzeroOpens hsm
  set A : Set M := {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε}
  obtain ⟨g, hgM, -, hgle, -, hgi, hreg, hgK, b, hεb, hb, hgb⟩ :=
    exists_isMorse_eqOn_logNormSq_of_isComplexNegativeAt hsm hneg hε hcrit
  have hpos (x : U) : 0 < ‖s x‖ ^ 2 := pow_pos (norm_pos_iff.2 (mem_nonzeroOpens.1 x.property)) 2
  have hAU : A ⊆ (U : Set M) := fun x hx ↦ mem_nonzeroOpens.2 fun h ↦ by simp [A, h] at hx
  -- `A` is the sublevel set `{g ≤ log ε}`, read in `M`.
  have hset : {x : U | g x ≤ Real.log ε} = Subtype.val ⁻¹' A := by
    ext x
    exact (hgle x).trans ⟨fun hx ↦ ⟨hpos x, hx⟩, And.right⟩
  let eA : A ≃ₜ {x : U | g x ≤ Real.log ε} :=
    (Homeomorph.Set.preimageVal hAU).symm.trans (Homeomorph.setCongr hset.symm)
  let eW : {x : U | g x ≤ b} ≃ₜ (U : Set M) :=
    (Homeomorph.setCongr hgb).trans (Homeomorph.Set.univ U)
  have heA (a : A) : ((eA a : U) : M) = a := by
    simp only [eA, Homeomorph.trans_apply, Homeomorph.Set.preimageVal_symm_apply,
      Homeomorph.setCongr_apply]
  have heW (y : {x : U | g x ≤ b}) : (eW y : M) = (y : U) := rfl
  refine ⟨fun hAW ↦ ?_, ?_⟩
  · have hA := hasHomotopyExtensionProperty_sublevel_of_isRegularValue g.contMDiff hεb (hgK b) hreg
    -- Mathlib states no coercion lemma for `ContinuousMap.inclusion`, whose underlying map is
    -- `Set.inclusion` by definition.
    have hr : Set.range (ContinuousMap.inclusion hAW) = {x : U | g x ≤ Real.log ε} :=
      (Set.range_inclusion hAW).trans hset.symm
    -- The subtype of `U` as a set of `M` is the subtype of `U` itself.
    rw [hr]
    exact hA
  -- Start from `A`, a CW complex relative to itself with no cells.
  let := relCWComplexSelf (Set.univ : Set A) isClosed_univ
  obtain ⟨X, _, _, j, D', _, h, hD', hj, -, hh, e, -⟩ :=
    hgM.exists_relCWComplex_extension_homotopyEquiv_sublevel hεb.le (hgK b) hreg hb A Set.univ
      eA.toHomotopyEquiv
  rw [Set.image_univ] at hD'
  subst hD'
  refine ⟨X, _, ‹_›, j, ‹_›, h.trans eW.toHomotopyEquiv, hj, fun a ↦ ?_, fun m hm ↦ ?_⟩
  · rw [ContinuousMap.HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv, heW, hh,
      Homeomorph.coe_toHomotopyEquiv, heA]
  -- The new cells are indexed by critical points, of index at least `dim M / 2`.
  have : IsEmpty {x ∈ criticalPoints I g ∩ g ⁻¹' Set.Ioc (Real.log ε) b |
      manifoldMorseIndex I g x = m} :=
    ⟨fun ⟨x, ⟨hx, _⟩, hxm⟩ ↦ absurd (hgi x hx) (by omega)⟩
  exact (e m).isEmpty

omit [∀ x, Nonempty (P x)] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **A relative CW model of `M` over the zero set.** On a compact Hausdorff boundaryless
manifold, let `s` be a smooth section of `PowerBundle P k` (`hsm`) whose linearization is
surjective at each zero, and such that `logNormSq hsm` is complex negative for
`J.restrictOpen (nonzeroOpens hsm)` at each of its critical points. Then `M` is homotopy
equivalent to a Hausdorff relative CW complex `X`, in the universe of `M`, over the image of a
closed embedding `j` of the zero set `Z = {x | s x = 0}`, with no cell of dimension less than
`dim M / 2`, by a homotopy equivalence `h` with `h (j z) = z`. -/
theorem exists_relCWComplex_homotopyEquiv_zeroSet_of_isComplexNegativeAt [I.Boundaryless]
    [T2Space M] {k : ℕ} {s : Π y, PowerBundle P k y}
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    (hsurj : ∀ x, s x = 0 →
      Function.Surjective (sectionLinearization (F := PowerModel k) I id s x))
    (hneg : ∀ x ∈ criticalPoints I (logNormSq hsm),
      (J.restrictOpen (nonzeroOpens hsm)).IsComplexNegativeAt (logNormSq hsm) x) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (j : C({x : M | s x = 0}, X))
      (_ : RelCWComplex (Set.univ : Set X) (Set.range j)) (h : X ≃ₕ M),
      IsClosedEmbedding j ∧ (∀ z, h (j z) = z) ∧
      ∀ m < Module.finrank ℝ E / 2, IsEmpty (RelCWComplex.cell (Set.univ : Set X) m) := by
  -- A compact manifold is second countable, as the tube retraction asks.
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have hcont : Continuous fun y ↦ ‖s y‖ ^ 2 :=
    ((contMDiff_norm_sq_bundle I ∞ (PowerModel k) (PowerBundle P k)).comp hsm).continuous
  -- Choose `ε` below the thresholds of the tube retraction and of the critical points.
  obtain ⟨ε₁, hε₁, hret⟩ := exists_pos_forall_retraction_sublevel_norm_sq hsm hsurj
  obtain ⟨ε₂, hε₂, hcrit⟩ :=
    exists_pos_forall_notMem_criticalPoints_log_norm_sq hsm hsurj (by simp)
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨hZT, r, hr, hr'⟩ := hret ε hε (min_le_left _ _)
  obtain ⟨hHEP, X, _, _, j, _, h, hj, hh, hcell⟩ :=
    exists_relCWComplex_homotopyEquiv_nonzeroOpens_of_isComplexNegativeAt hsm hneg hε
      fun x h0 h1 ↦ hcrit x h0 (h1.trans (min_le_right _ _))
  -- `M` is the pushout of the tube `T = {‖s‖² ≤ ε}` and `W = {s ≠ 0}` along `T ∩ W`.
  have hAT : {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε} ⊆ {x | ‖s x‖ ^ 2 ≤ ε} :=
    fun _ hx ↦ hx.2
  have hAW : {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε} ⊆ (nonzeroOpens hsm : Set M) :=
    fun x hx ↦ mem_nonzeroOpens.2 fun h0 ↦ by simp [h0] at hx
  have hWT : (nonzeroOpens hsm : Set M) ∩ {x : M | ‖s x‖ ^ 2 ≤ ε} ⊆
      {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε} :=
    fun x ⟨hx', hx⟩ ↦ ⟨pow_pos (norm_pos_iff.2 (mem_nonzeroOpens.1 hx')) 2, hx⟩
  have hcover : interior (nonzeroOpens hsm : Set M) ∪
      interior {x : M | ‖s x‖ ^ 2 ≤ ε} = Set.univ := by
    rw [(nonzeroOpens hsm).isOpen.interior_eq]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : s x = 0
    · exact Or.inr (interior_maximal (t := {y | ‖s y‖ ^ 2 < ε})
        (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)
        (isOpen_lt hcont continuous_const) (by simp [hx, hε]))
    · exact Or.inl (mem_nonzeroOpens.2 hx)
  obtain ⟨X', _, _, j', _, h', hj', hh', ⟨e⟩⟩ := exists_relCWComplex_homotopyEquiv_of_isPushout
    (CategoryTheory.IsPushout.of_interior_union_interior_eq_univ hAW hAT hWT hcover) (hHEP hAW)
    hZT r hr hr'.homotopic hj.isEmbedding h hh
  refine ⟨X', _, ‹_›, j', ‹_›, h', hj', hh', fun m hm ↦ ?_⟩
  have := hcell m hm
  exact (e m).isEmpty

omit
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Lefschetz connectivity for one section with small `∂̄`: a relative CW model of `M` over the
zero set.** On a compact Hausdorff boundaryless manifold, let `D` be rescaled unitary charts of
radius `ρ₀ > 0`, `k₀ ≤ k` with `k ≠ 0`, and `s` a smooth section of `PowerBundle P k`. Let
`η` be at most the transversality quantity of `s` everywhere, and suppose that, everywhere,
`(2π k)^(-1/2)` times the norm of the `(0,1)`-part of `powerConnection α k s` is less than `η`.
Suppose that at every point `x` with `η ≤ ‖s x‖` the reading of `s` in the chart centred at `x` is
`C²` at `0` and its `∂̄` reading differentiable there, the `1`-jet norm of `s` at `x` is at most
`C` and that of `∂̄ s` at most `δ`, where
`δ / η + D.bound 1 * k ^ (-1/2) * C / η + δ * C / η ^ 2 < 1 / 4`. Then `M` is homotopy
equivalent to a Hausdorff relative CW complex `X`, in the universe of `M`, over the image of a
closed embedding `j` of the zero set `Z = {x | s x = 0}`, with no cell of dimension less than
`dim M / 2`, by a homotopy equivalence `h` with `h (j z) = z`. -/
theorem RescaledUnitaryCharts.exists_relCWComplex_homotopyEquiv_zeroSet [I.Boundaryless]
    [T2Space M] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hρ₀ : 0 < ρ₀) {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) {s : Π y, PowerBundle P k y}
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    {η C δ : ℝ} (ht : ∀ x, η ≤ transversalityQuantity J α k s x)
    (hd : ∀ x, (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k s x)‖ < η)
    (hreg : ∀ x, η ≤ ‖s x‖ →
      ContDiffAt ℝ 2 (D.reading k x s) 0 ∧ DifferentiableAt ℝ (D.dbarReading k x s) 0)
    (hjet : ∀ x, η ≤ ‖s x‖ → D.jetNorm k 1 s x ≤ C ∧ D.dbarJetNorm k 1 s x ≤ δ)
    (herr : δ / η + D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C / η + δ * C / η ^ 2 < 1 / 4) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (j : C({x : M | s x = 0}, X))
      (_ : RelCWComplex (Set.univ : Set X) (Set.range j)) (h : X ≃ₕ M),
      IsClosedEmbedding j ∧ (∀ z, h (j z) = z) ∧
      ∀ m < Module.finrank ℝ E / 2, IsEmpty (RelCWComplex.cell (Set.univ : Set X) m) := by
  refine exists_relCWComplex_homotopyEquiv_zeroSet_of_isComplexNegativeAt (J := J) hsm
    (fun x hx ↦ surjective_sectionLinearization_of_le_transversalityQuantity (ht x) (hd x)
      (hsm.mdifferentiableAt (by simp)) hx)
    (isComplexNegativeAt_logNormSq_of_isComplexNegativeAt hsm fun x hx hcrit ↦ ?_)
  have hle := le_norm_of_mem_criticalPoints_of_le_transversalityQuantity (ht x) (hd x)
    (hsm.mdifferentiableAt (by simp)) hx hcrit
  have hη : 0 < η := (by positivity : (0 : ℝ) ≤ _).trans_lt (hd x)
  exact D.isComplexNegativeAt_log_norm_sq hρ₀ hk hk0 hη (hreg x hle).1 (hreg x hle).2
    (hjet x hle).1 (hjet x hle).2 herr hle hcrit

omit
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Lefschetz connectivity for one section with small `∂̄`: the inclusion of the zero set is
`(n - 1)`-connected.** Under the hypotheses of
`SymplecticGeometry.RescaledUnitaryCharts.exists_relCWComplex_homotopyEquiv_zeroSet`, if the zero
set `Z = {x | s x = 0}` is nonempty, then its inclusion into `M` is `(dim M / 2 - 1)`-connected. -/
theorem RescaledUnitaryCharts.isNConnected_zeroSet_inclusion [I.Boundaryless]
    [T2Space M] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hρ₀ : 0 < ρ₀) {k : ℕ}
    (hk : k₀ ≤ k) (hk0 : k ≠ 0) {s : Π y, PowerBundle P k y}
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)))
    {η C δ : ℝ} (ht : ∀ x, η ≤ transversalityQuantity J α k s x)
    (hd : ∀ x, (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k s x)‖ < η)
    (hreg : ∀ x, η ≤ ‖s x‖ →
      ContDiffAt ℝ 2 (D.reading k x s) 0 ∧ DifferentiableAt ℝ (D.dbarReading k x s) 0)
    (hjet : ∀ x, η ≤ ‖s x‖ → D.jetNorm k 1 s x ≤ C ∧ D.dbarJetNorm k 1 s x ≤ δ)
    (herr : δ / η + D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C / η + δ * C / η ^ 2 < 1 / 4)
    (hZ : ∃ x, s x = 0) :
    (ContinuousMap.subtypeVal {x : M | s x = 0}).IsNConnected (Module.finrank ℝ E / 2 - 1) := by
  obtain ⟨x, hx⟩ := hZ
  obtain ⟨X, _, _, j, _, h, hj, hh, hcell⟩ :=
    D.exists_relCWComplex_homotopyEquiv_zeroSet hρ₀ hk hk0 hsm ht hd hreg hjet herr
  -- A zero where `s` is transverse forces `2 ≤ dim M`, the real rank of the bundle.
  have hn : 1 ≤ Module.finrank ℝ E / 2 := by
    have h2 := finrank_le_of_surjective_sectionLinearization
      (surjective_sectionLinearization_of_le_transversalityQuantity (ht x) (hd x)
        (hsm.mdifferentiableAt (by simp)) hx)
    rw [PowerModel.finrank_real_eq_two] at h2
    omega
  exact ContinuousMap.IsNConnected.of_relCWComplex_homotopyEquiv h hj.isEmbedding hh
    fun m hm ↦ hcell m (by omega)

end OneSection

/-! ### Uniformly transverse asymptotically holomorphic sequences -/

section Sequence

/-- For an asymptotically holomorphic sequence `s` that is uniformly transverse with constant
`η > 0`, there is `C` such that for `k` large `s k` satisfies the hypotheses of the results above
for one section, with `C` and `δ = C * k ^ (-1/2)`. -/
private theorem IsUniformlyTransverse.exists_eventually_oneSection
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in Filter.atTop, k₀ ≤ k ∧ k ≠ 0 ∧
      (∀ x, η ≤ transversalityQuantity J α k (s k) x) ∧
      (∀ x, (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k (s k) x)‖ <
        η) ∧
      (∀ x, ContDiffAt ℝ 2 (D.reading k x (s k)) 0 ∧
        DifferentiableAt ℝ (D.dbarReading k x (s k)) 0) ∧
      (∀ x, D.jetNorm k 1 (s k) x ≤ C ∧
        D.dbarJetNorm k 1 (s k) x ≤ C * (k : ℝ) ^ (-1 / 2 : ℝ)) ∧
      C * (k : ℝ) ^ (-1 / 2 : ℝ) / η + D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C / η +
        C * (k : ℝ) ^ (-1 / 2 : ℝ) * C / η ^ 2 < 1 / 4 := by
  obtain ⟨hreg, hjets⟩ := (D.isAsymptoticallyHolomorphic_def s).1 hs
  obtain ⟨C, hC⟩ := hjets 1
  refine ⟨C, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0,
    isUniformlyTransverse_def.1 ht,
    D.eventually_rpow_mul_norm_zeroOnePart_powerConnection_lt hJ hα hρ₀ hs hη, hreg, hC,
    Real.eventually_mul_rpow_neg_half_lt (C / η + D.bound 1 * C / η + C * C / η ^ 2)
      (by norm_num : (0 : ℝ) < 1 / 4)] with k hk hk0 htk hdk hregk hCk hsk
  refine ⟨hk, hk0, htk, hdk, fun x ↦ ⟨(hregk x).1.of_le (by simp),
    (hregk x).2.differentiableAt (by simp)⟩, hCk, lt_of_eq_of_lt (by ring) hsk⟩

/-- **Uniformly transverse sequences have norm at least `η` at the critical points of
`log |s_k|²`.** Let `M` be compact, with a continuous Riemannian metric, `σ` compatible with `J`,
`α` a connection form, and `D` rescaled unitary charts of radius `ρ₀ > 0`. If `s` is
asymptotically holomorphic for `D` and uniformly transverse with constant `η`, then for `k`
large, at every point `x` where `s k` is differentiable and does not vanish and which is a
critical point of `y ↦ log (‖s k y‖ ^ 2)`, we have `η ≤ ‖s k x‖`. -/
theorem IsUniformlyTransverse.le_norm_of_mem_criticalPoints
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ}
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)) x → s k x ≠ 0 →
      x ∈ criticalPoints I (fun y ↦ Real.log (‖s k y‖ ^ 2)) → η ≤ ‖s k x‖ := by
  rcases le_or_gt η 0 with hη | hη
  · exact Filter.Eventually.of_forall fun k x _ _ _ ↦ hη.trans (norm_nonneg _)
  filter_upwards [isUniformlyTransverse_def.1 ht,
    D.eventually_rpow_mul_norm_zeroOnePart_powerConnection_lt hJ hα hρ₀ hs hη]
    with k hk hsk x hdiff hx hcrit
  exact le_norm_of_mem_criticalPoints_of_le_transversalityQuantity (hk x) (hsk x) hdiff hx hcrit

/-- **The `(0,1)`-part is smaller than the `(1,0)`-part at the zeros of uniformly transverse
sequences.** Let `M` be compact, with a continuous Riemannian metric, `σ` compatible with `J`, `α`
a connection form, and `D` rescaled unitary charts of radius `ρ₀ > 0`. If `s` is asymptotically
holomorphic for `D` and uniformly transverse with constant `η > 0`, then for `k` large, at every
zero `x` of `s k`, the `(0,1)`-part of `powerConnection α k (s k) x` for `J` has smaller operator
norm than its `(1,0)`-part. -/
theorem IsUniformlyTransverse.eventually_norm_zeroOnePart_lt_norm_oneZeroPart
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M, s k x = 0 →
      ‖J.zeroOnePart (powerConnection α k (s k) x)‖ <
        ‖J.oneZeroPart (powerConnection α k (s k) x)‖ := by
  filter_upwards [isUniformlyTransverse_def.1 ht,
    D.eventually_rpow_mul_norm_zeroOnePart_powerConnection_lt hJ hα hρ₀ hs hη] with k hk hsk x hx
  exact norm_zeroOnePart_lt_norm_oneZeroPart_of_le_transversalityQuantity (hk x) (hsk x) hx

/-- **Uniformly transverse sequences are transverse to the zero section for `k` large.** Let `M`
be compact, with a continuous Riemannian metric, `σ` compatible with `J`, `α` a connection form,
and `D` rescaled unitary charts of radius `ρ₀ > 0`. If `s` is asymptotically holomorphic for `D`
and uniformly transverse with constant `η > 0`, then for `k` large, at every zero `x` of `s k`
where `s k` is differentiable, the linearization of `s k` at `x` is surjective. -/
theorem IsUniformlyTransverse.eventually_surjective_sectionLinearization
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)) x → s k x = 0 →
      Function.Surjective (sectionLinearization (F := PowerModel k) I id (s k) x) := by
  filter_upwards [isUniformlyTransverse_def.1 ht,
    D.eventually_rpow_mul_norm_zeroOnePart_powerConnection_lt hJ hα hρ₀ hs hη]
    with k hk hsk x hdiff hx
  exact surjective_sectionLinearization_of_le_transversalityQuantity (hk x) (hsk x) hdiff hx

/-- **Uniformly transverse sequences have dominant complex-linear derivative at their zeros.**
Let `M` be compact, with a continuous Riemannian metric, `σ` compatible with `J`, `α` a connection
form, and `D` rescaled unitary charts of radius `ρ₀ > 0`. If `s` is asymptotically holomorphic for
`D` and uniformly transverse with constant `η > 0`, then for `k` large, at every zero `x` of `s k`,
the complex-antilinear part of `∇ s_k(x)`, for `J` on `T_x M` and multiplication by `i` on the
fibre, has smaller operator norm than its complex-linear part. Here `∇` is the connection
`powerConnection α k`, and the operator norms are those of the given metric and of the fibre. -/
theorem IsUniformlyTransverse.eventually_norm_complexAntilinearPart_lt_norm_complexLinearPart
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M, s k x = 0 →
      ‖complexAntilinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (powerConnection α k (s k) x)‖ <
        ‖complexLinearPartContinuousLinearMap (J.toEndomorphism x)
          (Complex.smulIEquiv (PowerBundle P k x) : PowerBundle P k x →L[ℝ] PowerBundle P k x)
          (powerConnection α k (s k) x)‖ := by
  filter_upwards [ht.eventually_norm_zeroOnePart_lt_norm_oneZeroPart D hJ hα hρ₀ hη hs]
    with k hk x hx
  have hlt := hk x hx
  rwa [J.zeroOnePart_eq_complexAntilinearPartContinuousLinearMap,
    J.oneZeroPart_eq_complexLinearPartContinuousLinearMap] at hlt

/-- **The critical Hessian of `log |s_k|²` is negative in complex directions.** In the setting of
`SymplecticGeometry.IsUniformlyTransverse.le_norm_of_mem_criticalPoints`, on a boundaryless
manifold and with `η > 0`: for `k` large, at every point `x` where `s k` is differentiable and
does not vanish and which is a critical point of `f = log (‖s k‖ ^ 2)`, the function `f` is
complex negative for `J`: `Hess f (v, v) + Hess f (J v, J v) < 0` for every nonzero tangent vector
`v` at `x`. -/
theorem IsUniformlyTransverse.isComplexNegativeAt_log_norm_sq [I.Boundaryless]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)) x → s k x ≠ 0 →
      x ∈ criticalPoints I (fun y ↦ Real.log (‖s k y‖ ^ 2)) →
      J.IsComplexNegativeAt (fun y ↦ Real.log (‖s k y‖ ^ 2)) x := by
  obtain ⟨C, hC⟩ := ht.exists_eventually_oneSection D hJ hα hρ₀ hη hs
  filter_upwards [hC] with k ⟨hk, hk0, htk, hdk, hregk, hCk, herr⟩ x hdiff hx hcrit
  exact D.isComplexNegativeAt_log_norm_sq hρ₀ hk hk0 hη (hregk x).1 (hregk x).2 (hCk x).1
    (hCk x).2 herr
    (le_norm_of_mem_criticalPoints_of_le_transversalityQuantity (htk x) (hdk x) hdiff hx hcrit)
    hcrit

/-- **The Morse index of `log |s_k|²` at its critical points is at least half the dimension.**
In the setting of `SymplecticGeometry.IsUniformlyTransverse.le_norm_of_mem_criticalPoints`, on a
boundaryless manifold and with `η > 0`: for `k` large, at every point `x` where `s k` is
differentiable and does not vanish and which is a critical point of `log (‖s k‖ ^ 2)`, the Morse
index there is at least `dim M / 2`. -/
theorem IsUniformlyTransverse.finrank_div_two_le_manifoldMorseIndex [I.Boundaryless]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ x : M,
      MDifferentiableAt I (I.prod 𝓘(ℝ, PowerModel k))
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)) x → s k x ≠ 0 →
      x ∈ criticalPoints I (fun y ↦ Real.log (‖s k y‖ ^ 2)) →
      Module.finrank ℝ E / 2 ≤ manifoldMorseIndex I (fun y ↦ Real.log (‖s k y‖ ^ 2)) x := by
  filter_upwards [ht.isComplexNegativeAt_log_norm_sq D hJ hα hρ₀ hη hs]
    with k hk x hdiff hx hcrit
  exact (hk x hdiff hx hcrit).finrank_div_two_le_manifoldMorseIndex

/-- **The critical Hessian of `log |s_k|²` on `{s_k ≠ 0}` is negative in complex directions.**
In the setting of `SymplecticGeometry.IsUniformlyTransverse.le_norm_of_mem_criticalPoints`, on a
boundaryless manifold, with `η > 0`: for `k` large, whenever `s k` is smooth (`hsm`), at every
critical point `x` of `g = logNormSq hsm` on `U = nonzeroOpens hsm`, the function `g` is complex
negative for `J_U = J.restrictOpen U`: `Hess g (v, v) + Hess g (J_U v, J_U v) < 0` for every
nonzero tangent vector `v` at `x`. -/
theorem IsUniformlyTransverse.isComplexNegativeAt_logNormSq [I.Boundaryless]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)), ∀ x ∈ criticalPoints I (logNormSq hsm),
      (J.restrictOpen (nonzeroOpens hsm)).IsComplexNegativeAt (logNormSq hsm) x := by
  filter_upwards [ht.isComplexNegativeAt_log_norm_sq D hJ hα hρ₀ hη hs] with k hk hsm
  exact isComplexNegativeAt_logNormSq_of_isComplexNegativeAt hsm fun x hx hcrit ↦
    hk x (hsm.mdifferentiableAt (by simp)) hx hcrit

/-- **A Morse perturbation of `log |s_k|²` on `{s_k ≠ 0}` with index at least half the
dimension.** In the setting of
`SymplecticGeometry.IsUniformlyTransverse.le_norm_of_mem_criticalPoints`, on a Hausdorff
boundaryless manifold, with `η > 0`: for `k` large, whenever `s k` is smooth (`hsm`), and every
`ε > 0` such that `y ↦ log ‖s k y‖²` has no critical point `x` with `0 < ‖s k x‖² ≤ ε`, there is a
Morse function `g` on `U = nonzeroOpens hsm` which agrees with `f = logNormSq hsm` where
`‖s k‖² ≤ ε` and whose sublevel set `{g ≤ log ε}` is `{‖s k‖² ≤ ε}`, such that `g - f` has
compact support, whose Morse index at each critical point is at least `dim M / 2`, for which
`log ε` is a regular value, such that each band `g⁻¹[log ε, b]` is compact, and which has a
regular value `b > log ε` with `{g ≤ b}` all of `U`. -/
theorem IsUniformlyTransverse.exists_isMorse_eqOn_logNormSq [I.Boundaryless] [T2Space M]
    (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)), ∀ ε : ℝ, 0 < ε →
      (∀ x : M, 0 < ‖s k x‖ ^ 2 → ‖s k x‖ ^ 2 ≤ ε →
        x ∉ criticalPoints I (fun y ↦ Real.log (‖s k y‖ ^ 2))) →
      ∃ g : C^∞⟮I, nonzeroOpens hsm; 𝓘(ℝ), ℝ⟯, IsMorse I g ∧
        (∀ x : nonzeroOpens hsm, ‖s k x‖ ^ 2 ≤ ε → g x = logNormSq hsm x) ∧
        (∀ x : nonzeroOpens hsm, g x ≤ Real.log ε ↔ ‖s k x‖ ^ 2 ≤ ε) ∧
        HasCompactSupport (fun x ↦ g x - logNormSq hsm x) ∧
        (∀ x ∈ criticalPoints I g, Module.finrank ℝ E / 2 ≤ manifoldMorseIndex I g x) ∧
        IsRegularValue I 𝓘(ℝ) g (Real.log ε) ∧
        (∀ b, IsCompact (g ⁻¹' Set.Icc (Real.log ε) b)) ∧
        ∃ b, Real.log ε < b ∧ IsRegularValue I 𝓘(ℝ) g b ∧ {x | g x ≤ b} = Set.univ := by
  filter_upwards [ht.isComplexNegativeAt_logNormSq D hJ hα hρ₀ hη hs] with k hk hsm ε hε hcrit
  exact exists_isMorse_eqOn_logNormSq_of_isComplexNegativeAt hsm (hk hsm) hε hcrit

/-- **A relative CW model of `{s_k ≠ 0}` over `{0 < ‖s_k‖² ≤ ε}`.** In the setting of
`SymplecticGeometry.IsUniformlyTransverse.le_norm_of_mem_criticalPoints`, on a Hausdorff
boundaryless manifold, with `η > 0`: for `k` large, whenever `s k` is smooth (`hsm`), and every
`ε > 0` such that `y ↦ log ‖s k y‖²` has no critical point `x` with `0 < ‖s k x‖² ≤ ε`, write
`A = {x | 0 < ‖s k x‖² ≤ ε}` and `W = {x | s k x ≠ 0}`, the set of `nonzeroOpens hsm`. Then
`A` has the homotopy extension property in `W`, and `W` is homotopy equivalent to a Hausdorff
relative CW complex `X`, in the universe of `M`, over the image of a closed embedding
`j : A → X`, with no cell of dimension less than `dim M / 2`, by a homotopy equivalence `h` with
`h (j a) = a`. -/
theorem IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_nonzeroOpens [I.Boundaryless]
    [T2Space M] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀) (hJ : σ.Compatible J)
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ hsm : ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
      (fun y ↦ TotalSpace.mk' (PowerModel k) y (s k y)), ∀ ε : ℝ, 0 < ε →
      (∀ x : M, 0 < ‖s k x‖ ^ 2 → ‖s k x‖ ^ 2 ≤ ε →
        x ∉ criticalPoints I (fun y ↦ Real.log (‖s k y‖ ^ 2))) →
      (∀ hAW : {x : M | 0 < ‖s k x‖ ^ 2 ∧ ‖s k x‖ ^ 2 ≤ ε} ⊆ (nonzeroOpens hsm : Set M),
        HasHomotopyExtensionProperty (Set.range (ContinuousMap.inclusion hAW))) ∧
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
        (j : C({x : M | 0 < ‖s k x‖ ^ 2 ∧ ‖s k x‖ ^ 2 ≤ ε}, X))
        (_ : RelCWComplex (Set.univ : Set X) (Set.range j))
        (h : X ≃ₕ (nonzeroOpens hsm : Set M)),
        IsClosedEmbedding j ∧ (∀ a, (h (j a) : M) = a) ∧
        ∀ m < Module.finrank ℝ E / 2, IsEmpty (RelCWComplex.cell (Set.univ : Set X) m) := by
  filter_upwards [ht.isComplexNegativeAt_logNormSq D hJ hα hρ₀ hη hs] with k hk hsm ε hε hcrit
  exact exists_relCWComplex_homotopyEquiv_nonzeroOpens_of_isComplexNegativeAt hsm (hk hsm) hε
    hcrit

/-- **Lefschetz connectivity: a relative CW model of `M` over the zero set.** In the setting of
`SymplecticGeometry.IsUniformlyTransverse.le_norm_of_mem_criticalPoints`, on a Hausdorff
boundaryless manifold, with `η > 0`: for `k` large, `M` is homotopy equivalent to a Hausdorff
relative CW complex `X`, in the universe of `M`, over the image of a closed embedding `j` of the
zero set `Z_k = {x | s k x = 0}`, with no cell of dimension less than `dim M / 2`, by a homotopy
equivalence `h` with `h (j z) = z`. So `M` is, up to homotopy, `Z_k` with cells of dimension at
least `dim M / 2` attached.

Milestone: *Lefschetz connectivity of asymptotically holomorphic hypersurfaces*. -/
theorem IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_zeroSet [I.Boundaryless]
    [T2Space M] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop,
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (j : C({x : M | s k x = 0}, X))
        (_ : RelCWComplex (Set.univ : Set X) (Set.range j)) (h : X ≃ₕ M),
        IsClosedEmbedding j ∧ (∀ z, h (j z) = z) ∧
        ∀ m < Module.finrank ℝ E / 2, IsEmpty (RelCWComplex.cell (Set.univ : Set X) m) := by
  obtain ⟨C, hC⟩ := ht.exists_eventually_oneSection D hJ hα hρ₀ hη hs
  filter_upwards [hC, hs.eventually_contMDiff D hρ₀]
    with k ⟨hk, hk0, htk, hdk, hregk, hCk, herr⟩ hsm
  exact D.exists_relCWComplex_homotopyEquiv_zeroSet hρ₀ hk hk0 hsm htk hdk (fun x _ ↦ hregk x)
    (fun x _ ↦ hCk x) herr

/-- **Lefschetz connectivity: the inclusion of the zero set is `(n - 1)`-connected.** In the
setting of `SymplecticGeometry.IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_zeroSet`,
for `k` large, if the zero set `Z_k = {x | s k x = 0}` is nonempty, then its inclusion into `M` is
`(dim M / 2 - 1)`-connected. -/
theorem IsUniformlyTransverse.isNConnected_zeroSet_inclusion [I.Boundaryless]
    [T2Space M] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hJ : σ.Compatible J) (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s : ∀ k : ℕ, Π y, PowerBundle P k y} (hs : D.IsAsymptoticallyHolomorphic s)
    (ht : IsUniformlyTransverse J α η s) :
    ∀ᶠ k : ℕ in Filter.atTop, (∃ x, s k x = 0) →
      (ContinuousMap.subtypeVal {x : M | s k x = 0}).IsNConnected
        (Module.finrank ℝ E / 2 - 1) := by
  obtain ⟨C, hC⟩ := ht.exists_eventually_oneSection D hJ hα hρ₀ hη hs
  filter_upwards [hC, hs.eventually_contMDiff D hρ₀]
    with k ⟨hk, hk0, htk, hdk, hregk, hCk, herr⟩ hsm hZ
  exact D.isNConnected_zeroSet_inclusion hρ₀ hk hk0 hsm htk hdk (fun x _ ↦ hregk x)
    (fun x _ ↦ hCk x) herr hZ

end Sequence

/-! ### Small changes of uniformly transverse sequences -/

section Change

omit [FiniteDimensional ℝ E] [CompactSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- For an asymptotically holomorphic sequence `s₀` that is uniformly transverse with constant
`η > 0`, for the metric `g(u, w) = σ(u, J w)`, there is `lam₀ > 0` such that, for `k` large,
every section `s` of `PowerBundle P k` whose readings are smooth at the centres of the charts and
whose change `s - s₀ k` has `1`-jet norm at most `lam₀` everywhere and `2`-jet norm at most `lam₀`
where `η / 4 ≤ N y`, for a function `N` with `‖s₀ k y‖ ≤ N y`, satisfies the hypotheses of the
results for one section, with `η / 2` in place of `η`. -/
private theorem IsUniformlyTransverse.exists_eventually_oneSection_of_jetNorm_sub_le
    [I.Boundaryless] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₀ : D.IsAsymptoticallyHolomorphic s₀)
    (ht : IsUniformlyTransverse J α η s₀) :
    ∃ lam₀ > 0, ∀ᶠ k : ℕ in Filter.atTop, k₀ ≤ k ∧ k ≠ 0 ∧
      ∀ (s : Π y, PowerBundle P k y) (N : M → ℝ), (∀ y, ‖s₀ k y‖ ≤ N y) →
      (∀ y, ContDiffAt ℝ ∞ (D.reading k y s) 0) →
      (∀ y, D.jetNorm k 1 (fun y ↦ s y - s₀ k y) y ≤ lam₀) →
      (∀ y, η / 4 ≤ N y → D.jetNorm k 2 (fun y ↦ s y - s₀ k y) y ≤ lam₀) →
      ContMDiff I (I.prod 𝓘(ℝ, PowerModel k)) ∞
        (fun y ↦ TotalSpace.mk' (PowerModel k) y (s y)) ∧
      (∀ x, η / 2 ≤ transversalityQuantity J α k s x) ∧
      (∀ x, (2 * Real.pi * k) ^ (-1 / 2 : ℝ) * ‖J.zeroOnePart (powerConnection α k s x)‖ <
        η / 2) ∧
      (∀ x, ContDiffAt ℝ 2 (D.reading k x s) 0 ∧ DifferentiableAt ℝ (D.dbarReading k x s) 0) ∧
      ∃ C δ : ℝ, (∀ x, η / 2 ≤ ‖s x‖ → D.jetNorm k 1 s x ≤ C ∧ D.dbarJetNorm k 1 s x ≤ δ) ∧
        δ / (η / 2) + D.bound 1 * (k : ℝ) ^ (-1 / 2 : ℝ) * C / (η / 2) +
          δ * C / (η / 2) ^ 2 < 1 / 4 := by
  obtain ⟨hreg, hjets⟩ := (D.isAsymptoticallyHolomorphic_def s₀).1 hs₀
  obtain ⟨C, hC⟩ := hjets 1
  obtain ⟨c, hc0, hc⟩ := D.exists_dbarJetNorm_le_jetNorm hρ₀ 1
  set C₀ := max C 0
  set C₁ := C₀ + 1
  set A := 1 / (η / 2) + C₁ / (η / 2) ^ 2 with hA
  have : 0 ≤ C₀ := le_max_right _ _
  have hApos : 0 < A := by positivity
  set lam₀ := min (η / 4) (min 1 (1 / (8 * (c + 1) * A)))
  have hl₁ : lam₀ ≤ η / 4 := min_le_left _ _
  have hl₂ : lam₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hl₃ : lam₀ ≤ 1 / (8 * (c + 1) * A) := (min_le_right _ _).trans (min_le_right _ _)
  have hcl : c * lam₀ * A < 1 / 8 := by
    calc c * lam₀ * A ≤ c * (1 / (8 * (c + 1) * A)) * A := by gcongr
      _ = c / (8 * (c + 1)) := by field_simp
      _ < 1 / 8 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  refine ⟨lam₀, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop k₀, Filter.eventually_ne_atTop 0, hreg, hC,
    isUniformlyTransverse_def.1 ht,
    Real.eventually_mul_rpow_neg_half_lt C₀ (by positivity : (0 : ℝ) < η / 4),
    Real.eventually_mul_rpow_neg_half_lt (C₀ * A + D.bound 1 * C₁ / (η / 2))
      (by norm_num : (0 : ℝ) < 1 / 8)] with k hk hk0 hreg₀ hCk htk hδk herrk
  refine ⟨hk, hk0, fun s N hN hsr hjet₁ hjet₂ ↦ ?_⟩
  rw [← Pi.sub_def] at hjet₁ hjet₂
  set τ : ℝ := (k : ℝ) ^ (-1 / 2 : ℝ)
  have : 0 ≤ τ := Real.rpow_nonneg (Nat.cast_nonneg k) _
  set t := s - s₀ k
  have hst : s₀ k + t = s := add_sub_cancel (s₀ k) s
  have hr₀ (y : M) : ContDiffAt ℝ ∞ (D.reading k y (s₀ k)) 0 := (hreg₀ y).1
  have hrt (y : M) : ContDiffAt ℝ ∞ (D.reading k y t) 0 := by
    rw [D.reading_sub]
    exact (hsr y).sub (hr₀ y)
  have hd₀ (y : M) := (hr₀ y).differentiableAt (by simp)
  have hdt (y : M) := (hrt y).differentiableAt (by simp)
  have hdbar₀ (y : M) : D.dbarJetNorm k 1 (s₀ k) y ≤ C₀ * τ :=
    (hCk y).2.trans (by gcongr; exact le_max_left _ _)
  refine ⟨fun x ↦ D.contMDiffAt_of_contDiffAt_reading hρ₀ hk hk0 (hsr x), fun x ↦ ?_,
    fun x ↦ ?_, fun x ↦ ⟨(hsr x).of_le (by simp), ?_⟩,
    C₁, C₀ * τ + c * lam₀, fun x hx ↦ ?_, ?_⟩
  · -- Transversality: the change moves the transversality quantity by at most `lam₀`.
    have h := D.abs_transversalityQuantity_add_sub_le_jetNorm hg hα hρ₀ hk hk0 (hd₀ x) (hdt x)
    rw [hst] at h
    linarith [(abs_le.1 h).1, htk x, hjet₁ x]
  · -- The rescaled `(0,1)`-part: `O(k ^ (-1/2))` for `s₀ k`, at most `lam₀` for the change.
    rw [D.rpow_mul_norm_zeroOnePart_powerConnection_eq hg hα hρ₀ hk hk0
      ((hsr x).differentiableAt (by simp)), ← hst, D.dbarReading_add (hd₀ x) (hdt x)]
    have h₁ : ‖D.dbarReading k x (s₀ k) 0‖ ≤ C₀ * τ := by
      rw [← D.dbarJetNorm_zero k]
      exact (D.dbarJetNorm_mono k _ x (Nat.zero_le 1)).trans (hdbar₀ x)
    have h₂ : ‖D.dbarReading k x t 0‖ ≤ lam₀ := by
      rw [← D.rpow_mul_norm_zeroOnePart_powerConnection_eq hg hα hρ₀ hk hk0 (hdt x)]
      exact (D.rpow_mul_norm_zeroOnePart_powerConnection_le_jetNorm hg hα hρ₀ hk hk0
        (hdt x)).trans (hjet₁ x)
    linarith [norm_add_le (D.dbarReading k x (s₀ k) 0) (D.dbarReading k x t 0)]
  · exact (D.contDiffAt_dbarReading (n := 1) (D.zero_mem_chart_target hk x)
      ((hsr x).of_le (by simp))).differentiableAt (by simp)
  · -- Where `η / 2 ≤ ‖s x‖`, the norm of `s₀ k` is at least `η / 4`, so the `2`-jet bound
    -- holds there.
    have hNx : η / 4 ≤ N x := by
      have h₁ : ‖t x‖ ≤ lam₀ := (D.norm_le_jetNorm hk 1 t x).trans (hjet₁ x)
      have h₂ : ‖s x‖ ≤ ‖s₀ k x‖ + ‖t x‖ := by
        rw [← hst, Pi.add_apply]
        exact norm_add_le _ _
      linarith [hN x]
    rw [← hst]
    refine ⟨(D.jetNorm_add_le (contDiffAt_infty.1 (hr₀ x) 1)
      (contDiffAt_infty.1 (hrt x) 1)).trans ?_, (D.dbarJetNorm_add_le
        ((hr₀ x).eventually_differentiableAt (by simp))
        ((hrt x).eventually_differentiableAt (by simp)) (contDiffAt_infty.1 (hreg₀ x).2 1)
        ?_).trans ?_⟩
    · linarith [(hCk x).1, le_max_left C 0, hjet₁ x]
    · exact_mod_cast D.contDiffAt_dbarReading (n := 1) (D.zero_mem_chart_target hk x)
        ((hrt x).of_le (by simp))
    · have h₂ : D.jetNorm k (1 + 1) t x ≤ lam₀ := hjet₂ x hNx
      have := hc hk hk0 x t (contDiffAt_infty.1 (hrt x) _)
      have : c * D.jetNorm k (1 + 1) t x ≤ c * lam₀ := by gcongr
      linarith [hdbar₀ x]
  · -- The error term of the chart estimate.
    have hkey : (C₀ * τ + c * lam₀) / (η / 2) + D.bound 1 * τ * C₁ / (η / 2) +
        (C₀ * τ + c * lam₀) * C₁ / (η / 2) ^ 2 =
          (C₀ * A + D.bound 1 * C₁ / (η / 2)) * τ + c * lam₀ * A := by
      rw [hA]
      ring
    rw [hkey]
    linarith

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Lefschetz connectivity for small changes of uniformly transverse sequences: a relative CW
model of `M` over the zero set.** On a compact Hausdorff boundaryless manifold with the metric
`g(u, w) = σ(u, J w)`, let `α` be a connection form, `D` rescaled unitary charts of radius
`ρ₀ > 0`, and `s₀` an asymptotically holomorphic sequence for `D` that is uniformly transverse with
constant `η > 0`. Then there is `lam₀ > 0` such that, for `k` large, the following holds for every
section `s` of `PowerBundle P k` whose readings in the charts are smooth at their centres, and
every function `N` with `‖s₀ k y‖ ≤ N y`: if the change `s - s₀ k` has `1`-jet norm at most
`lam₀` everywhere and `2`-jet norm at most `lam₀` wherever `η / 4 ≤ N y`, then `M` is homotopy
equivalent to a Hausdorff relative CW complex `X`, in the universe of `M`, over the image of a
closed embedding `j` of the zero set `Z = {x | s x = 0}`, with no cell of dimension less than
`dim M / 2`, by a homotopy equivalence `h` with `h (j z) = z`. The same holds for every smaller
bound in place of `lam₀`. -/
theorem IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_zeroSet_of_jetNorm_sub_le
    [I.Boundaryless] [T2Space M] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₀ : D.IsAsymptoticallyHolomorphic s₀)
    (ht : IsUniformlyTransverse J α η s₀) :
    ∃ lam₀ > 0, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (s : Π y, PowerBundle P k y) (N : M → ℝ), (∀ y, ‖s₀ k y‖ ≤ N y) →
      (∀ y, ContDiffAt ℝ ∞ (D.reading k y s) 0) →
      (∀ y, D.jetNorm k 1 (fun y ↦ s y - s₀ k y) y ≤ lam₀) →
      (∀ y, η / 4 ≤ N y → D.jetNorm k 2 (fun y ↦ s y - s₀ k y) y ≤ lam₀) →
      ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (j : C({x : M | s x = 0}, X))
        (_ : RelCWComplex (Set.univ : Set X) (Set.range j)) (h : X ≃ₕ M),
        IsClosedEmbedding j ∧ (∀ z, h (j z) = z) ∧
        ∀ m < Module.finrank ℝ E / 2, IsEmpty (RelCWComplex.cell (Set.univ : Set X) m) := by
  obtain ⟨lam₀, hlam₀, h⟩ := ht.exists_eventually_oneSection_of_jetNorm_sub_le D hg hα hρ₀ hη hs₀
  refine ⟨lam₀, hlam₀, h.mono fun k ⟨hk, hk0, hks⟩ s N hN hsr h₁ h₂ ↦ ?_⟩
  obtain ⟨hsm, htq, hd, hreg, C, δ, hjet, herr⟩ := hks s N hN hsr h₁ h₂
  exact D.exists_relCWComplex_homotopyEquiv_zeroSet hρ₀ hk hk0 hsm htq hd (fun x _ ↦ hreg x) hjet
    herr

omit [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
/-- **Lefschetz connectivity for small changes of uniformly transverse sequences: the inclusion
of the zero set is `(n - 1)`-connected.** In the setting of
`IsUniformlyTransverse.exists_relCWComplex_homotopyEquiv_zeroSet_of_jetNorm_sub_le`,
there is `lam₀ > 0` such that, for `k` large, for every section `s` of `PowerBundle P k` whose
readings are smooth at the centres of the charts and every `N` with `‖s₀ k y‖ ≤ N y`, if the
change `s - s₀ k` has `1`-jet norm at most `lam₀` everywhere and `2`-jet norm at most `lam₀`
wherever `η / 4 ≤ N y`, and the zero set `Z = {x | s x = 0}` is nonempty, then the inclusion of
`Z` into `M` is `(dim M / 2 - 1)`-connected. The same holds for every smaller bound in place of
`lam₀`. -/
theorem IsUniformlyTransverse.exists_isNConnected_zeroSet_inclusion_of_jetNorm_sub_le
    [I.Boundaryless] [T2Space M] (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)
    (hg : ∀ (y : M) (v w : TangentSpace I y), inner ℝ v w = σ.eval₂ y v (J y w))
    (hα : IsCircleConnectionForm α) (hρ₀ : 0 < ρ₀) {η : ℝ} (hη : 0 < η)
    {s₀ : ∀ k : ℕ, Π y, PowerBundle P k y} (hs₀ : D.IsAsymptoticallyHolomorphic s₀)
    (ht : IsUniformlyTransverse J α η s₀) :
    ∃ lam₀ > 0, ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (s : Π y, PowerBundle P k y) (N : M → ℝ), (∀ y, ‖s₀ k y‖ ≤ N y) →
      (∀ y, ContDiffAt ℝ ∞ (D.reading k y s) 0) →
      (∀ y, D.jetNorm k 1 (fun y ↦ s y - s₀ k y) y ≤ lam₀) →
      (∀ y, η / 4 ≤ N y → D.jetNorm k 2 (fun y ↦ s y - s₀ k y) y ≤ lam₀) → (∃ x, s x = 0) →
      (ContinuousMap.subtypeVal {x : M | s x = 0}).IsNConnected (Module.finrank ℝ E / 2 - 1) := by
  obtain ⟨lam₀, hlam₀, h⟩ := ht.exists_eventually_oneSection_of_jetNorm_sub_le D hg hα hρ₀ hη hs₀
  refine ⟨lam₀, hlam₀, h.mono fun k ⟨hk, hk0, hks⟩ s N hN hsr h₁ h₂ hZ ↦ ?_⟩
  obtain ⟨hsm, htq, hd, hreg, C, δ, hjet, herr⟩ := hks s N hN hsr h₁ h₂
  exact D.isNConnected_zeroSet_inclusion hρ₀ hk hk0 hsm htq hd (fun x _ ↦ hreg x) hjet herr hZ

end Change

end SymplecticGeometry

end
