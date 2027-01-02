/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.Flow
public import SymplecticGeometry.Geometry.Manifold.CenteredExtChartAt
public import TauCeti.Dynamics.Flow.LevelCrossing
public import TauCeti.Analysis.ODE.Linear
import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Symplectic.Liouville.VectorField.Basic
import TauCeti.Dynamics.Flow.Lyapunov
import SymplecticGeometry.Dynamics.Flow.Stable
import SymplecticGeometry.Dynamics.Flow.StrictLyapunov.Basic
import SymplecticGeometry.Dynamics.Flow.Orbit.Basic
import SymplecticGeometry.Geometry.Manifold.Flow.LevelCrossing
import SymplecticGeometry.Geometry.Manifold.Morse.EnergyBarrier
import SymplecticGeometry.Geometry.Manifold.Flow.Chart
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Chart
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Atlas
import SymplecticGeometry.Geometry.Manifold.VectorField.Chart
import SymplecticGeometry.Geometry.Manifold.Morse.Linearization
import SymplecticGeometry.Analysis.ODE.LyapunovPerron.ParameterDerivative
import SymplecticGeometry.Analysis.ODE.LyapunovBilinForm
import SymplecticGeometry.Analysis.Calculus.FDeriv.Graph
import SymplecticGeometry.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import SymplecticGeometry.Analysis.Calculus.Deriv.ContinuousLinearMap
import SymplecticGeometry.Analysis.Calculus.Deriv.MeanValue
import TauCeti.Analysis.ODE.ExponentialDichotomy
import SymplecticGeometry.Analysis.ODE.ExponentialDichotomy
import TauCeti.Analysis.Calculus.TangentCone.Basic
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.LinearAlgebra.TotallyReal.Basic
import SymplecticGeometry.LinearAlgebra.TotallyReal.Basic
import Mathlib.Analysis.ODE.Transform
import TauCeti.Geometry.Symplectic.Liouville.Scaling
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Flow.Stable
import SymplecticGeometry.Geometry.Manifold.MFDeriv.UniqueDifferential
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import TauCeti.Geometry.Manifold.MFDeriv.Opens
import SymplecticGeometry.Geometry.Manifold.Flow.Opens
import TauCeti.Geometry.Manifold.ExtChartAt
public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import TauCeti.Geometry.Manifold.VectorField.Immersion
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.IdempotentRange
import SymplecticGeometry.Topology.Algebra.Module.ContinuousLinearMap.Idempotent

/-!
# Stable sets of the flow of a Weinstein structure

Let `(ω, X, f)` be a Weinstein structure on a Hausdorff boundaryless manifold `M`, with flow `φ`
(`SymplecticGeometry.IsWeinsteinStructure.flow`, in `Weinstein/Flow.lean`). This file gives the
level crossings of the flow and studies its stable sets. Since `X` is gradient-like for `f`,
the function `f` increases along every orbit; so on the stable set of a point `p`, the set of
points whose orbits tend to `p`, the function `f` is at most `f p`. Near a nondegenerate critical
point `p`, read in the chart at `p`, an orbit of the stable set that starts close to `p`, at a
value of `f` close to `f p`, never moves far from `p`. From this and the local stable graph of the
field read in that chart, the stable set of `p` near `p` is the image of a smooth disc in the
stable subspace of the linearization of `X` at `p`, along which the derivative of the flow, read
in the chart at `p`, stays bounded for all positive times.

From this the file proves that the stable sets of the nondegenerate critical points are
isotropic. The conformal scaling `φ_t^* ω = e^t ω` of the flow is Tau Ceti's
`TauCeti.IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul`, stated for `globalFlow`, which
applies to `SymplecticGeometry.IsWeinsteinStructure.flow` after a rewrite with
`SymplecticGeometry.IsWeinsteinStructure.flow_def`. The scaling of `ι_X ω` is the case of a
constant time of `SymplecticGeometry.IsWeinsteinStructure.mpullback_flow_timeChange_apply`: a
time change `z ↦ φ_{τ z} z` pulls `ι_X ω` back to `e^τ ι_X ω` at each point where `τ` is
differentiable, by `TauCeti.mpullback_globalFlow_timeChange_apply_eq_exp_smul_of_interior_eq`
(`Liouville/TimeChange.lean`). With them,
`Flow.mpullback_eq_zero_of_mpullback_eq_exp_smul` shows that a map into the stable set along
which the derivative of the flow, read in the chart at `p`, stays bounded for all large times
pulls both forms back to zero. A map `γ` into the stable set of `p`, differentiable at `y`, has
such a bound: the orbit of `γ y` enters the part of the stable set covered by the local disc at
some time `T`, and by continuity so do the orbits of the points `γ z` with `z` near `y`
(`IsWeinsteinStructure.LocalStableDisc.eventually_eventually_flow_mem_image_ball`,
whose two steps are those of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.exists_eventually_mem_linearForwardTimes`); the left
inverse of the disc then writes the time-`T` map composed with `γ` near `y` as the disc composed
with a map differentiable at `y`, and the chain rule carries the bound of the disc over to `γ`.
The same bound gives the isotropy of such a disc for a form `ω'` defined only on an open set `U`
around it, with a Liouville field `X'` equal to `X` along the disc. Along the disc the maximal
flow of `X'` is that of `X` for positive times, by
`TauCeti.coe_flowOf_opens_eq_of_isMIntegralCurveOn_Ici` applied to the forward orbits. Tau Ceti's
`TauCeti.IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul` then scales `ω'` along the
disc, and `TauCeti.RoughForm.mpullback_eq_zero_of_tendsto_of_mpullback_eq_exp_smul` concludes.

## Main declarations

* `SymplecticGeometry.IsWeinsteinStructure.contMDiffOn_levelCrossingTime_of_mvfderiv_pos` and
  `SymplecticGeometry.IsWeinsteinStructure.contMDiffOn_flow_levelCrossingTime_of_mvfderiv_pos`:
  for a smooth `g` with `dg(X) > 0` on the level `g ⁻¹' {c}`, the time at which orbits cross that
  level, and the crossing point, are smooth on the open set of points whose orbits meet it.
* `SymplecticGeometry.IsWeinsteinStructure.contMDiffOn_levelCrossingTime_of_isRegularValue`: the
  case `g = f` at a regular value: the crossing time of a regular level of `f` is smooth on the
  open set of points whose orbits meet it.
* `IsWeinsteinStructure.isOpen_setOfPred_exists_flow_apply_eq_of_isRegularValue` and
  `SymplecticGeometry.IsWeinsteinStructure.contMDiffOn_flow_levelCrossingTime_of_isRegularValue`:
  the points whose orbits meet a regular level of `f` form an open set, on which the crossing
  point is smooth.
* `SymplecticGeometry.IsWeinsteinStructure.apply_le_of_mem_stableSet`: `f x ≤ f p` for every `x`
  in the stable set of `p`.
* `SymplecticGeometry.IsWeinsteinStructure.apply_lt_of_mem_stableSet`: a point `x ≠ p` of the
  stable set of `p` has `f x < f p`;
  `SymplecticGeometry.IsWeinsteinStructure.strictMono_comp_flow_of_mem_stableSet`: `f` increases
  strictly along its orbit.
* `IsWeinsteinStructure.exists_forall_flow_mem_source_and_norm_centeredExtChartAt_le`
  states that at a nondegenerate critical point `p`, the orbits of the points of the stable set
  of `p` that start in a small ball of the chart at `p`, with `f` close to `f p`, stay in a
  slightly larger ball.
* `SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc`: a local stable disc of `p`, a
  smooth map from the stable subspace of an operator `A` with injective differential on a ball,
  whose image there lies in the stable set of `p` and contains every point of it near `p` at
  which `f` is close to `f p`, whose orbits in positive time stay in the chart at `p`, and along
  which the derivative of the flow, read in that chart, exists and is bounded in positive time;
  it comes with the projection `P` onto the stable subspace along the unstable one, for which
  `x ↦ P (c x)` is a left inverse of the disc, for `c` the centred chart at `p`
  (`SymplecticGeometry.centeredExtChartAt`).
* `SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc.Q`: the corestriction of `P` to the
  stable subspace, with `.coe_Q_apply`.
* `SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc.π`: the left inverse
  `Q ∘ c` of the disc, with `.π_ι`.
* `SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc.tendsto_ι` and
  `.exists_pos_mapsTo_ball`: the disc tends to `p` at `0`, and maps a ball around `0` into
  any given neighbourhood of `p`.
* `IsWeinsteinStructure.LocalStableDisc.eventually_eventually_flow_mem_image_ball`: for all
  large times `T`, the time-`T` flow maps a family in the stable set, continuous at `y`,
  into the disc near `y`.
* `SymplecticGeometry.IsWeinsteinStructure.exists_localStableDisc`: a nondegenerate critical
  point `p` has a local stable disc over the stable subspace of the linearization at `p`.
* `SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc.contMDiffOn_π`,
  `.exists_norm_centeredExtChartAt_ι_le` and `.exists_forall_π_flow_mem_ball_and_ι_eq`: the left
  inverse is smooth on the source of the chart, the chart image of the disc grows at most
  linearly near `0`, and orbits of points of the disc close to `p` stay in the disc at small
  values of the left inverse.
* `SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc.P_eq` and
  `.exists_pos_forall_ι_eq`: two local stable discs of `p` over the same operator have the same
  projection, and agree on a ball around `0`.
* `SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc.IsHessianStrictAntiRadius`: a
  radius of the disc on whose ball, for `H` the critical Hessian of `f` at `p`, the value of
  `-H` at the left inverse strictly decreases along each orbit through a nonzero point, with a
  negative derivative at every time `t ≥ 0`.
* `SymplecticGeometry.IsWeinsteinStructure.LocalStableDisc.exists_forall_flow_strictAntiOn`: on
  every local stable disc of a nondegenerate critical point `p`, some radius `ρ' ∈ (0, ρ]` is
  such a radius.
* `SymplecticGeometry.IsWeinsteinStructure.mpullback_interior_eq_zero_of_bounded` and
  `SymplecticGeometry.IsWeinsteinStructure.mpullback_eq_zero_of_bounded`: a map `γ` with `γ y`
  in the stable set of `p` pulls `ι_X ω` and `ω` back to zero at `y`, if the derivative at `y`
  of `γ` followed by the flow, read in the chart at `p`, is bounded for all large times on each
  tangent vector.
* `IsWeinsteinStructure.exists_eventually_norm_mvfderiv_le_of_range_subset_stableSet`: that bound
  holds for every map `γ` into the stable set of a nondegenerate critical point that is
  differentiable at `y`.
* `IsWeinsteinStructure.interior_apply_mfderiv_eq_zero_of_range_subset_stableSet` and
  `IsWeinsteinStructure.apply_mfderiv_mfderiv_eq_zero_of_range_subset_stableSet`: for such a
  map, `ι_X ω` and `ω` vanish at `γ y` on the image of the differential of `γ` at `y`; the
  stable sets of the nondegenerate critical points are isotropic.
* `IsWeinsteinStructure.mpullback_eq_zero_of_range_subset_stableSet`: a smooth map into such a
  stable set pulls `ω` back to zero.
* `IsWeinsteinStructure.isTotallyReal_range_mfderiv_of_range_subset_stableSet`: so the image of
  the differential of such a map is totally real for every almost complex structure that `ω`
  tames at `γ y`.
* `IsWeinsteinStructure.isTotallyReal_range_mfderiv_of_image_subset_stableSet`: the same for a map
  that sends only a neighbourhood of `y` into the stable set.
* `IsWeinsteinStructure.mpullback_eq_zero_of_isLiouvilleVectorField_of_image_subset_stableSet`:
  a disc in the stable set of a nondegenerate critical point, kept by the forward flow, is
  isotropic for every form on a neighbourhood of it and of the point whose Liouville field
  equals `X` along the disc.
* `IsWeinsteinStructure.LocalStableDisc.mfderiv_apply_eq_mfderiv_ι_apply`: a map that goes
  through a local stable disc near `y` has, at `y`, the differential of the disc composed with
  that of its left inverse followed by the map.
* `IsWeinsteinStructure.mem_range_mfderiv_of_image_subset_stableSet`: the Liouville field is
  tangent to every immersed disc in the stable set of a nondegenerate critical point whose
  dimension is the Morse index.
* `IsWeinsteinStructure.mvfderiv_toEndomorphism_mfderiv_eq_zero_of_range_subset_stableSet`: for
  a Weinstein structure that is Stein for `J` on an open set `O`, `df` vanishes on `J` of the
  image of the differential of a map into a stable set, at its points in `O`.
* `IsWeinsteinStructure.exists_contDiff_mfderiv_apply_eq_of_range_subset_stableSet`: along a
  smooth immersion `ι : F → M` with image in such a stable set, `X` is `dι (Y x)` for a smooth
  field `Y` on `F` with `d(f ∘ ι)(Y) > 0` off the zeros of `Y`.
* `IsWeinsteinStructure.mfderiv_apply_eq_of_forall_image_closedBall_eq` and
  `IsWeinsteinStructure.mpullback_apply_eq_of_forall_image_closedBall_eq`: a map that fixes
  pointwise the closed unit disc of such an embedded disc, and is differentiable along it, fixes
  `X` there, and so does the pullback along such a diffeomorphism of a field equal to `X` there.

## Implementation notes

Tau Ceti's pseudo-gradients decrease the function, while a Weinstein field increases it; the
bound on the stable set is therefore `TauCeti.Flow.le_of_mem_stableSet_of_antitone` applied to
`-f`. By `IsWeinsteinStructure.strictMono_comp_flow`, `f` increases strictly along every orbit
that is not a rest point, and by `Flow.exists_apply_ne_of_mem_stableSet_of_ne` the orbit of a
point `x ≠ p` of the stable set of `p` is not one; the strict bound is then
`Flow.lt_of_mem_stableSet_of_ne` applied to `-f`. The confinement near a critical point is
`IsGradientLike.exists_forall_mem_source_and_norm_centeredExtChartAt_le`
(`SymplecticGeometry.Geometry.Manifold.Morse.EnergyBarrier`), applied to the orbits of the flow;
a nondegenerate critical point is isolated by Tau Ceti's
`TauCeti.IsManifoldNondegenerateCriticalPoint.eventually_notMem_criticalPoints`.
The disc is built in the extended chart `e` at `p`. The dichotomy for the linearization `A`
(`IsGradientLike.exists_projection_exponential_bounds`, in
`SymplecticGeometry.Geometry.Manifold.Morse.Linearization`) gives a projection `P`
onto the stable subspace, and `ContinuousLinearMap.exists_localStableGraph_of_contDiffAt_infty`,
applied to the smooth field read in `e` with a confinement radius within the chart target, gives
the graph map `g`, `C^1` on a ball and `C^m` on a smaller ball for each `m`, and the confined
forward solutions over `range P`. The disc is
`z ↦ e.symm (e p + z + g z)`. Its orbits are the solutions read back through `e`, by
`TauCeti.extChartAt_symm_add_eq_globalFlow`; the covering statement combines the confinement of
the stable set with the description of the confined solutions as the graph, and the differential
is injective since `P ∘ g = 0`, by
`ContinuousLinearMap.injective_fderiv_add_comp_subtype`.
The disc is smooth on the whole ball although `g` is known to be `C^m` only near `0`: the orbit
of a point `ι z` of the disc enters, at some time `T`, the region where `g` is `C^m`, and the
confined solutions there lie on the graph, so that `ι = φ_{-T} ∘ ι ∘ h` near `z`, with
`h w = P (c (φ_T (ι w)))`, for `c` the centred chart at `p`. The map `h` is differentiable at `z`
and has the `C^m` left inverse `u ↦ P (c (φ_{-T} (ι u)))`, so it is `C^m` at `z` by
`ContDiffAt.of_local_left_inverse_of_finrank_eq`, and then so is `ι`.
The covering step, which first confines the orbits of the stable set near `p` and then identifies
them with the local stable graph, follows the plan of Tau Ceti's
`TauCeti.IsNondegenerateCriticalPoint.eventually_forall_dist_le_of_mem_stableSet`
(`TauCeti.Analysis.Calculus.Morse.GlobalChart`), for negative gradient flows on a vector space.

Along an orbit of the disc, with `w t = c (φ_t (ι z))` and `ζ t = Q (w t)`, the derivative
of `-H (ζ t) (ζ t)` is `-2 * H (P w) (P (Y w))`, where `Y` is the field read in `e` and recentred
at `p` (by `ContinuousLinearMap.hasDerivAt_apply_self`). The linear bound on the disc puts
`w t` in a cone `‖w‖ ≤ C * ‖P w‖`, on which
`ContinuousLinearMap.exists_forall_half_mul_norm_sq_le_apply`, applied with the bound
`c * ‖v‖ ^ 2 ≤ H v (A v)` of
`IsGradientLike.exists_pos_mul_norm_sq_le_criticalHessian`, makes the derivative at most
`-c * ‖ζ t‖ ^ 2`; the forward invariance of small discs keeps the orbit in that region.

For the tangency of the field, let `γ` be an immersion at `y` into the stable set of `p` whose
source has dimension the Morse index, that is, the dimension `k` of the stable subspace. The orbit
of `γ y` enters the part of the stable set that the disc covers at some time `T`, and stays there
for times near `T`. Near `y`, then, `φ_T ∘ γ = ι ∘ h` with `h = π ∘ φ_T ∘ γ`, and near `0` the
orbit `c` of `φ_T (γ y)` is `ι ∘ π ∘ c`. The differential of `h` at `y` is injective between
spaces of dimension `k`, so it is onto; the vector `X (φ_T (γ y))`, which is the velocity of `c`,
is thus `dφ_T (dγ v)` for some `v`, and `dφ_T`, which is injective, carries `X (γ y)` to it.
For a smooth immersion `ι` of a vector space into the stable set, the field `Y` with
`dι (Y x) = X (ι x)` is then smooth by Tau Ceti's `ContMDiff.existsUnique_vectorField_mfderiv_eq`,
which lifts a smooth field tangent to an immersion; and `d(f ∘ ι)(Y) = df (X) > 0` where
`Y ≠ 0`, since `X` is gradient-like and vanishes along `ι` only where `Y` does.
A map `Φ` that is the identity on the closed unit disc `ι '' closedBall 0 1` then fixes `X`
there: `X` lies in the image of the differential of `ι`, and `Φ ∘ ι = ι` on the closed ball, a
convex set with nonempty interior and hence of unique differentiability at each of its points
(`UniqueMDiffWithinAt.mfderiv_apply_eq_of_eqOn_comp`).

For a Weinstein structure that is a Stein structure for `J` on an open set `O`, the form
`ι_X ω` is `-df ∘ J` on `O` (`IsSteinStructureOn.apply_eq_neg_mvfderiv_toEndomorphism`). Since
`ι_X ω` vanishes on the image of the differential of a map into a stable set, `df` then vanishes
on `J` of that image at the points of the map in `O`.

## References

* [K. Cieliebak and Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Lemma 11.13 (a), that the one-form `ι_X ω` vanishes on the stable manifold of a critical point
  of a Weinstein structure, so that this manifold is isotropic; Proposition 11.9 (b) proves the
  isotropy of the local stable manifold by the same argument; Proposition 12.14, the normal form
  near a stable disc, for which the tangency of the Liouville field to such a disc is needed
* C. Chicone, *Ordinary Differential Equations with Applications*, second edition,
  Springer, 2006, §4.3, for the local stable manifold of a hyperbolic rest point
-/

public section

open Filter Function Metric Set TauCeti TopologicalSpace
open scoped Manifold Topology

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A point of a local stable graph of `g` over the range of `P` is `P u + g (P u)`. -/
private theorem eq_add_of_mem_localStableGraph {P : E →L[ℝ] E} (hP : IsIdempotentElem P)
    {g : E → E} (hPg : ∀ z, P (g z) = 0) {Φ : E → Prop} {ρ : ℝ}
    (hset : {u | Φ u ∧ ‖P u‖ ≤ ρ} = (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ))
    {u : E} (hu : Φ u) (huP : ‖P u‖ ≤ ρ) : u = P u + g (P u) := by
  have hmem : u ∈ {u | Φ u ∧ ‖P u‖ ≤ ρ} := ⟨hu, huP⟩
  rw [hset] at hmem
  obtain ⟨w, ⟨⟨v, hv⟩, -⟩, hw⟩ := hmem
  simp only at hw
  have hPu : P u = w := by
    rw [← hw, map_add, hPg, add_zero, ← hv]
    exact ContinuousLinearMap.IsIdempotentElem.apply_apply hP v
  rw [hPu, hw]

namespace IsWeinsteinStructure

variable (hW : IsWeinsteinStructure ω X f)

/-- **The crossing time of an upward level is smooth.** Let `g` be smooth with `dg(X) > 0` at
each point of the level `g ⁻¹' {c}`. Then the time `Flow.levelCrossingTime φ g c` at which orbits
of the flow `φ` of a Weinstein structure cross that level is smooth on the set of points whose
orbits meet it, which is open by `TauCeti.isOpen_setOfPred_exists_flow_apply_eq`. -/
theorem contMDiffOn_levelCrossingTime_of_mvfderiv_pos {g : M → ℝ} {c : ℝ}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) g)
    (hgX : ∀ x, g x = c → 0 < mvfderiv 𝓘(ℝ, E) g x (X x)) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (Flow.levelCrossingTime hW.flow g c)
      {x | ∃ t, g (hW.flow t x) = c} :=
  _root_.TauCeti.contMDiffOn_levelCrossingTime_of_mvfderiv_pos le_top hW.contMDiff_field
    hW.isCompleteVectorField hW.flowOf_eq_flow hg hgX

/-- **The crossing time of a regular level is smooth.** For a regular value `b` of the function of
a Weinstein structure with flow `φ`, the time `Flow.levelCrossingTime φ f b` at which orbits cross
the level `f ⁻¹' {b}` is smooth on the open set of points whose orbits meet that level. -/
theorem contMDiffOn_levelCrossingTime_of_isRegularValue {b : ℝ}
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) (Flow.levelCrossingTime hW.flow f b)
      {x | ∃ t, f (hW.flow t x) = b} :=
  hW.contMDiffOn_levelCrossingTime_of_mvfderiv_pos hW.isGeneralizedMorse.contMDiff
    fun _ hx ↦ hW.isGradientLike.mvfderiv_apply_pos_of_isRegularValue hb hx

/-- **Orbits that cross a regular level form an open set.** For a regular value `b` of the
function of a Weinstein structure, the points whose orbits under its flow meet the level
`f ⁻¹' {b}` form an open set. -/
theorem isOpen_setOfPred_exists_flow_apply_eq_of_isRegularValue {b : ℝ}
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) :
    IsOpen {x | ∃ t, f (hW.flow t x) = b} :=
  isOpen_setOfPred_exists_flow_apply_eq hW.isMIntegralCurve_flow
    hW.isGeneralizedMorse.contMDiff.continuous fun _ hx ↦
      ⟨hW.isGeneralizedMorse.contMDiff.mdifferentiableAt (by simp),
        hW.isGradientLike.mvfderiv_apply_pos_of_isRegularValue hb hx⟩

/-- **The crossing point of an upward level is smooth.** Let `g` be smooth with `dg(X) > 0` at
each point of the level `g ⁻¹' {c}`. Then the map `y ↦ φ (Flow.levelCrossingTime φ g c y) y`, for
`φ` the flow of a Weinstein structure, which follows each orbit to the level, is smooth on the
set of points whose orbits meet it. -/
theorem contMDiffOn_flow_levelCrossingTime_of_mvfderiv_pos {g : M → ℝ} {c : ℝ}
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) (⊤ : ℕ∞) g)
    (hgX : ∀ x, g x = c → 0 < mvfderiv 𝓘(ℝ, E) g x (X x)) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞)
      (fun y ↦ hW.flow (Flow.levelCrossingTime hW.flow g c y) y)
      {x | ∃ t, g (hW.flow t x) = c} :=
  _root_.TauCeti.contMDiffOn_flow_levelCrossingTime_of_mvfderiv_pos le_top hW.contMDiff_field
    hW.isCompleteVectorField hW.flowOf_eq_flow hg hgX

/-- **The crossing point of a regular level is smooth.** For a regular value `b` of the function
of a Weinstein structure with flow `φ`, the map `y ↦ φ (Flow.levelCrossingTime φ f b y) y`, which
follows each orbit to the level `f ⁻¹' {b}`, is smooth on the open set of points whose orbits
meet that level. -/
theorem contMDiffOn_flow_levelCrossingTime_of_isRegularValue {b : ℝ}
    (hb : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f b) :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) (⊤ : ℕ∞)
      (fun y ↦ hW.flow (Flow.levelCrossingTime hW.flow f b y) y)
      {x | ∃ t, f (hW.flow t x) = b} :=
  hW.contMDiffOn_flow_levelCrossingTime_of_mvfderiv_pos hW.isGeneralizedMorse.contMDiff
    fun _ hx ↦ hW.isGradientLike.mvfderiv_apply_pos_of_isRegularValue hb hx

/-- **The function is bounded on a stable set by its value at the limit.** If the orbit of `x`
under the flow of a Weinstein structure `(ω, X, f)` tends to `p`, then `f x ≤ f p`. -/
theorem apply_le_of_mem_stableSet {p x : M} (hx : x ∈ hW.flow.stableSet p) : f x ≤ f p := by
  have hanti : Antitone fun t ↦ (-f) (hW.flow t x) := fun a b hab ↦ by
    simpa using hW.monotone_comp_flow x hab
  simpa using Flow.le_of_mem_stableSet_of_antitone hx
    (hW.isGeneralizedMorse.contMDiff.continuous.neg.continuousAt) hanti

/-- **The function increases strictly along an orbit of a stable set.** If the orbit of `x ≠ p`
under the flow of a Weinstein structure `(ω, X, f)` tends to `p`, then `f` is strictly increasing
along it. -/
theorem strictMono_comp_flow_of_mem_stableSet {p x : M} (hx : x ∈ hW.flow.stableSet p)
    (hxp : x ≠ p) : StrictMono fun t ↦ f (hW.flow t x) :=
  hW.strictMono_comp_flow (Flow.exists_apply_ne_of_mem_stableSet_of_ne hx hxp)

/-- **The function is strictly below its limit on a stable set.** If the orbit of `x ≠ p` under
the flow of a Weinstein structure `(ω, X, f)` tends to `p`, then `f x < f p`. -/
theorem apply_lt_of_mem_stableSet {p x : M} (hx : x ∈ hW.flow.stableSet p) (hxp : x ≠ p) :
    f x < f p := by
  simpa using Flow.lt_of_mem_stableSet_of_ne (fun _ hy ↦ (hW.strictMono_comp_flow hy).neg)
    hW.isGeneralizedMorse.contMDiff.continuous.neg.continuousAt hx hxp

/-- **Confinement of the stable set in the chart at a critical point.** Let `p` be a
nondegenerate critical point of the function of a Weinstein structure, and `c` the centred chart
at `p` (`centeredExtChartAt`). There is `r₀ > 0` with the closed ball of radius `r₀` about `0`
in the target of `c`, such that for every `r ∈ (0, r₀]` there is `ε > 0` with the following
property: the orbit of a point `x` of the stable set of `p`, with `x` in the source of `c`,
`‖c x‖ ≤ r / 2` and `f p - ε < f x`, lies in the source of `c` with `‖c (φ_t x)‖ ≤ r` at every
time `t ≥ 0`. -/
theorem exists_forall_flow_mem_source_and_norm_centeredExtChartAt_le {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) :
    ∃ r₀ > 0, closedBall (0 : E) r₀ ⊆ (centeredExtChartAt 𝓘(ℝ, E) p).target ∧
      ∀ r ∈ Ioc 0 r₀, ∃ ε > 0, ∀ x ∈ hW.flow.stableSet p,
        x ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source →
        ‖centeredExtChartAt 𝓘(ℝ, E) p x‖ ≤ r / 2 → f p - ε < f x →
        ∀ t, 0 ≤ t → hW.flow t x ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source ∧
          ‖centeredExtChartAt 𝓘(ℝ, E) p (hW.flow t x)‖ ≤ r := by
  obtain ⟨r₀, hr₀, hsub, h⟩ :=
    hW.isGradientLike.exists_forall_mem_source_and_norm_centeredExtChartAt_le
      (hW.isGeneralizedMorse.contMDiff.of_le (by simp)) hW.contMDiff_field.continuous
      hp.eventually_notMem_criticalPoints
  refine ⟨r₀, hr₀, hsub, fun r hr ↦ ?_⟩
  obtain ⟨ε, hε, hconf⟩ := h r hr
  have h₀ (x : M) : hW.flow 0 x = x := hW.flow.map_zero_apply x
  exact ⟨ε, hε, fun x hx hxs hxr hfx t ht ↦ hconf (fun s ↦ hW.flow s x)
    (hW.isMIntegralCurve_flow x) (Flow.mem_stableSet.1 hx) (by rwa [h₀]) (by rwa [h₀])
    (by rwa [h₀]) t ht⟩

/-- A **local stable disc** of a point `p` for the flow `φ` of a Weinstein structure `(ω, X, f)`,
over the stable subspace `S` of an operator `A` on `E`, read in the extended chart `e` at `p`.
It is a map `ι : S → M` with `ι 0 = p` and a radius `ρ > 0` such that:
* on the ball of radius `ρ`, `ι` is smooth and its differential is injective;
* `ι` maps that ball into the stable set of `p`;
* the image of that ball contains every point of the stable set of `p` that lies in some
  neighbourhood `U` of `p` and at which `f` exceeds `f p - ε`, for some `ε > 0`;
* at each point `z` of that ball and each `t ≥ 0`, the point `φ_t (ι z)` lies in the source of
  `e`, the map `w ↦ e (φ_t (ι w))` is differentiable at `z`, and its derivative there is bounded
  independently of `t`;

together with an idempotent `P : E →L[ℝ] E` commuting with `A`, with range `S` and kernel the
unstable subspace of `A`, such that `x ↦ P (c x)` is a left inverse of `ι` on the ball of
radius `ρ`, for `c` the centred chart at `p` (`centeredExtChartAt`). The corestriction
`Q : E →L[ℝ] S` of `P` is `IsWeinsteinStructure.LocalStableDisc.Q`.

`IsWeinsteinStructure.exists_localStableDisc` gives one at every nondegenerate critical point
`p`, for `A` the linearization of the Liouville field at `p`. -/
@[ext]
structure LocalStableDisc (hW : IsWeinsteinStructure ω X f) (p : M) (A : E →L[ℝ] E) where
  /-- The disc, a map from the stable subspace of `A` to `M`. -/
  ι : A.stableSubspace → M
  /-- The radius of the ball of the stable subspace on which the disc has its properties. -/
  ρ : ℝ
  ρ_pos : 0 < ρ
  ι_zero : ι 0 = p
  contMDiffAt_ι : ∀ z ∈ ball (0 : A.stableSubspace) ρ,
    ContMDiffAt 𝓘(ℝ, A.stableSubspace) 𝓘(ℝ, E) (⊤ : ℕ∞) ι z
  injective_mfderiv_ι : ∀ z ∈ ball (0 : A.stableSubspace) ρ,
    Injective (mfderiv 𝓘(ℝ, A.stableSubspace) 𝓘(ℝ, E) ι z)
  image_ball_subset_stableSet : ι '' ball 0 ρ ⊆ hW.flow.stableSet p
  exists_stableSet_inter_subset_image_ball :
    ∃ U ∈ 𝓝 p, ∃ ε > 0, hW.flow.stableSet p ∩ U ∩ {x | f p - ε < f x} ⊆ ι '' ball 0 ρ
  exists_forall_flow_mem_source_and_norm_fderiv_le : ∀ z ∈ ball (0 : A.stableSubspace) ρ,
    ∃ C : ℝ, ∀ t, 0 ≤ t →
      hW.flow t (ι z) ∈ (extChartAt 𝓘(ℝ, E) p).source ∧
        DifferentiableAt ℝ (fun w ↦ extChartAt 𝓘(ℝ, E) p (hW.flow t (ι w))) z ∧
        ‖fderiv ℝ (fun w ↦ extChartAt 𝓘(ℝ, E) p (hW.flow t (ι w))) z‖ ≤ C
  /-- The projection onto the stable subspace of `A` along its unstable subspace. -/
  P : E →L[ℝ] E
  isIdempotentElem_P : IsIdempotentElem P
  commute_P : Commute A P
  range_P : (P : E →ₗ[ℝ] E).range = A.stableSubspace
  ker_P : (P : E →ₗ[ℝ] E).ker = A.unstableSubspace
  P_centeredExtChartAt_ι : ∀ z ∈ ball (0 : A.stableSubspace) ρ,
    P (centeredExtChartAt 𝓘(ℝ, E) p (ι z)) = z

attribute [simp] LocalStableDisc.ι_zero

/-- **The local stable disc of a nondegenerate critical point.** Let `p` be a nondegenerate
critical point of the function of a Weinstein structure, and `A` the linearization of the
Liouville field at `p`. Then `p` has a local stable disc over the stable subspace of `A`
(`IsWeinsteinStructure.LocalStableDisc`). -/
theorem exists_localStableDisc {p : M} (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {A : E →L[ℝ] E} (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    Nonempty (hW.LocalStableDisc p A) := by
  have hXp := hW.mdifferentiableAt_field p
  have hp0 : X p = 0 := hW.isGradientLike.eq_zero_iff.2 hp.mem_criticalPoints
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (fun x ↦ (X x : TangentBundle 𝓘(ℝ, E) M)) :=
    hW.contMDiff_field.of_le (by simp)
  -- The dichotomy of the linearization, and the confinement radius `r₀`.
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ :=
    hW.isGradientLike.exists_projection_exponential_bounds hp hXp hA
  have hPS : (P : E →ₗ[ℝ] E).range = A.stableSubspace :=
    ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds
      (NNReal.coe_pos.2 hα) hP hAP hs hu
  have hPU : (P : E →ₗ[ℝ] E).ker = A.unstableSubspace :=
    ContinuousLinearMap.ker_eq_unstableSubspace_of_exponential_bounds hα hP hAP hs hu
  obtain ⟨r₀, hr₀, hr₀t, hconf⟩ :=
    hW.exists_forall_flow_mem_source_and_norm_centeredExtChartAt_le hp
  -- The local stable graph of the coordinate field, with confinement radius at most `r₀`; the
  -- graph map is `C^1` on the ball of radius `ρ`, and `C^m` on a smaller ball for every `m`.
  obtain ⟨r, hr, hrr₀, ρ, hρ, g, -, -, hg0, -, hg1, hgn, hPg, -, hset, htend, y, hy⟩ :=
    ContinuousLinearMap.exists_localStableGraph_of_contDiffAt_infty hs hu hα hP hAP
      (hW.contMDiff_field p).contDiffAt_mpullback_extChartAt_symm
      ((VectorField.mpullback_extChartAt_symm_self X p).trans hp0)
      (hA ▸ hXp.hasFDerivAt_mpullback_extChartAt_symm) hr₀
  set e := extChartAt 𝓘(ℝ, E) p with he
  set κ := centeredExtChartAt 𝓘(ℝ, E) p with hκ
  set S := A.stableSubspace
  have hPz (z : S) : P z = z :=
    ContinuousLinearMap.IsIdempotentElem.apply_coe_range hP ⟨z, hPS.ge z.property⟩
  have hball (z : S) (hz : z ∈ ball (0 : S) ρ) : (z : E) ∈ Set.range P ∩ closedBall 0 ρ :=
    ⟨⟨z, hPz z⟩, by simpa using (mem_ball_zero_iff.1 hz).le⟩
  set ι : S → M := fun z ↦ e.symm (e p + ((z : E) + g z)) with hι
  -- On the ball, the orbits of the disc are the confined solutions `y z` read in the chart.
  have horb (z : S) (hz : z ∈ ball (0 : S) ρ) (t : ℝ) (ht : 0 ≤ t) :
      e p + y z t ∈ e.target ∧ hW.flow t (ι z) = e.symm (e p + y z t) := by
    obtain ⟨hyi, hymaps, hy0, -⟩ := hy z (hball z hz)
    have htarget (s : ℝ) (hs : 0 ≤ s) : e p + y z s ∈ e.target := by
      have h := hr₀t (closedBall_subset_closedBall hrr₀ (hymaps (mem_Ici.2 hs)))
      rwa [mem_centeredExtChartAt_target_iff, add_comm] at h
    refine ⟨htarget t ht, ?_⟩
    have h := TauCeti.extChartAt_symm_add_eq_globalFlow hv hW.isCompleteVectorField hyi htarget ht
    rw [hy0, ← hW.flow_def] at h
    exact h.symm
  have hq (z : S) (hz : z ∈ ball (0 : S) ρ) : e p + ((z : E) + g z) ∈ e.target := by
    obtain ⟨-, -, hy0, -⟩ := hy z (hball z hz)
    simpa [hy0] using (horb z hz 0 le_rfl).1
  -- Where `g` is `C^m`, so is `ι`.
  have hF (m : ℕ) (z : S) (hgz : ContDiffAt ℝ m g z) :
      ContDiffAt ℝ m (fun w : S ↦ e p + ((w : E) + g w)) z :=
    contDiffAt_const.add (S.subtypeL.contDiff.contDiffAt.add
      (hgz.comp (f := S.subtypeL) z S.subtypeL.contDiff.contDiffAt))
  have hιC (m : ℕ) (z : S) (hz : z ∈ ball (0 : S) ρ) (hgz : ContDiffAt ℝ m g z) :
      ContMDiffAt 𝓘(ℝ, S) 𝓘(ℝ, E) m ι z := by
    have hsymm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) m e.symm (e p + ((z : E) + g z)) :=
      (contMDiffAt_extChartAt_symm (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) (hq z hz)).of_le
        (by exact_mod_cast le_top)
    exact hsymm.comp z (hF m z hgz).contMDiffAt
  -- A confined forward solution that starts over the ball starts on the graph of `g`.
  have hQ (x : E) : P x ∈ S := hPS ▸ LinearMap.mem_range_self (P : E →ₗ[ℝ] E) x
  set Q : E →L[ℝ] S := P.codRestrict S hQ
  have hQP (x : E) : (Q x : E) = P x := ContinuousLinearMap.coe_codRestrict_apply _ _ _ x
  -- The map `Q ∘ κ` is a left inverse of `ι` on the ball.
  have hQι (z : S) (hz : z ∈ ball (0 : S) ρ) : Q (κ (ι z)) = z := by
    ext
    rw [hQP, hκ, centeredExtChartAt_apply, hι, e.right_inv (hq z hz), add_sub_cancel_left,
      map_add, hPg, add_zero, hPz]
  -- Smoothness spreads from a small ball to the ball of radius `ρ` along the flow: for `T`
  -- large, `ι = φ_{-T} ∘ ι ∘ h` near `z`, with `h` landing where `g` is `C^m`, and `h` has the
  -- `C^m` left inverse `u ↦ Q (κ (φ_{-T} (ι u)))`.
  have hsmooth (m : ℕ) (hm : m ≠ 0) (z : S) (hz : z ∈ ball (0 : S) ρ) :
      ContMDiffAt 𝓘(ℝ, S) 𝓘(ℝ, E) m ι z := by
    have hm0 : (m : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hm
    obtain ⟨ρm, hρm, hgm⟩ := hgn m
    obtain ⟨hyi, hymaps, -, hyd, -⟩ := hy z (hball z hz)
    have hlim : Tendsto (fun t ↦ ‖P (y z t)‖) atTop (𝓝 0) := by
      simpa using ((P.continuous.tendsto 0).comp (htend _ hyi hymaps)).norm
    obtain ⟨T, hT0, hTz⟩ :=
      ((eventually_ge_atTop 0).and (hlim.eventually (gt_mem_nhds (lt_min hρ hρm)))).exists
    set h : S → S := fun w ↦ Q (y w T) with hh
    have hhd : DifferentiableAt ℝ h z :=
      Q.differentiableAt.comp z ((hyd T hT0).comp (f := S.subtypeL) z S.subtypeL.differentiableAt)
    have hnorm (w : S) : ‖h w‖ = ‖P (y w T)‖ := by
      rw [← Submodule.norm_coe, hQP]
    have hev : ∀ᶠ w in 𝓝 z, w ∈ ball (0 : S) ρ ∧ ‖h w‖ < min ρ ρm :=
      (isOpen_ball.eventually_mem hz).and
        ((continuous_norm.continuousAt.comp hhd.continuousAt).eventually
          (gt_mem_nhds (by rwa [Function.comp_apply, hnorm])))
    -- Along the flow, `φ_T ∘ ι = ι ∘ h` near `z`.
    have hιh : ∀ᶠ w in 𝓝 z, ι (h w) = hW.flow T (ι w) := hev.mono fun w ⟨hw, hhw⟩ ↦ by
      rw [hnorm] at hhw
      obtain ⟨hwi, hwmaps, -⟩ := hy w (hball w hw)
      have hgw := eq_add_of_mem_localStableGraph hP hPg hset ⟨fun s ↦ y w (s + T),
        (hwi.comp_add T).mono fun s hs ↦ by
          rw [mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add, mem_Ici]
          exact add_nonneg hT0 hs,
        rfl, fun s hs ↦ hwmaps (mem_Ici.2 (add_nonneg hs hT0))⟩
        (by simpa using hhw.le.trans (min_le_left _ _))
      simp only [zero_add] at hgw
      rw [(horb w hw T hT0).2, hgw]
      simp only [hι, hh, hQP]
    obtain ⟨-, hhz⟩ := hev.self_of_nhds
    have hhzρ : h z ∈ ball (0 : S) ρ := mem_ball_zero_iff.2 (hhz.trans_le (min_le_left _ _))
    have hgh : ContDiffAt ℝ m g (h z) :=
      hgm _ (by simpa [Submodule.norm_coe] using hhz.le.trans (min_le_right _ _))
    have hιhz : ContMDiffAt 𝓘(ℝ, S) 𝓘(ℝ, E) m ι (h z) := hιC m (h z) hhzρ hgh
    have hback : hW.flow (-T) (ι (h z)) = ι z := by rw [hιh.self_of_nhds, Flow.map_neg_apply_map]
    -- The left inverse of `h`.
    have hk : ContDiffAt ℝ m (fun u ↦ Q (κ (hW.flow (-T) (ι u)))) (h z) := by
      have hsrc : ι z ∈ κ.source :=
        (centeredExtChartAt_source_eq_extChartAt_source _ p).symm.subset (e.map_target (hq z hz))
      have h1 : ContMDiffAt 𝓘(ℝ, S) 𝓘(ℝ, E) m (fun u ↦ κ (hW.flow (-T) (ι u))) (h z) :=
        ((contMDiffAt_centeredExtChartAt' (n := ((⊤ : ℕ∞) : WithTop ℕ∞)) hsrc).of_le
          (by exact_mod_cast le_top)).comp_of_eq
          ((((hW.contMDiff_flow_apply (-T)).of_le (by exact_mod_cast le_top)).contMDiffAt).comp
            (h z) hιhz) hback
      exact Q.contDiff.contDiffAt.comp _ (contMDiffAt_iff_contDiffAt.1 h1)
    have hkh : ∀ᶠ w in 𝓝 z, Q (κ (hW.flow (-T) (ι (h w)))) = w :=
      (hιh.and hev).mono fun w ⟨hw, hw', _⟩ ↦ by rw [hw, Flow.map_neg_apply_map, hQι w hw']
    have hhC : ContDiffAt ℝ m h z :=
      ContDiffAt.of_local_left_inverse_of_finrank_eq hk hhd hkh hm0 rfl
    have hcomp : ContMDiffAt 𝓘(ℝ, S) 𝓘(ℝ, E) m (fun w ↦ hW.flow (-T) (ι (h w))) z :=
      (((hW.contMDiff_flow_apply (-T)).of_le (by exact_mod_cast le_top)).contMDiffAt).comp z
        (hιhz.comp z hhC.contMDiffAt)
    exact hcomp.congr_of_eventuallyEq
      (hιh.mono fun w hw ↦ by beta_reduce; rw [hw, Flow.map_neg_apply_map])
  -- Smoothness and injectivity of the differential.
  have hιz (z : S) (hz : z ∈ ball (0 : S) ρ) :
      ContMDiffAt 𝓘(ℝ, S) 𝓘(ℝ, E) (⊤ : ℕ∞) ι z ∧ Injective (mfderiv 𝓘(ℝ, S) 𝓘(ℝ, E) ι z) := by
    have hgz : ContDiffAt ℝ 1 g z := by exact_mod_cast hg1 _ (hball z hz).2
    have hinj : Injective (fderiv ℝ (fun w : S ↦ e p + ((w : E) + g w)) z) := by
      rw [fderiv_const_add]
      exact P.injective_fderiv_add_comp_subtype (fun w hw ↦ hPz ⟨w, hw⟩) hPg
        (hgz.differentiableAt one_ne_zero)
    refine ⟨contMDiffAt_infty.2 fun m ↦ ?_,
      injective_mfderiv_extChartAt_symm_comp (hq z hz) hinj⟩
    exact (hsmooth (m + 1) m.succ_ne_zero z hz).of_le (by exact_mod_cast m.le_succ)
  -- The image lies in the stable set.
  have hst : ι '' ball 0 ρ ⊆ hW.flow.stableSet p := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨hyi, hymaps, -⟩ := hy z (hball z hz)
    refine Flow.mem_stableSet.2 (Tendsto.congr' (f₁ := fun t ↦ e.symm (e p + y z t)) ?_ ?_)
    · filter_upwards [eventually_ge_atTop 0] with t ht using (horb z hz t ht).2.symm
    · have h1 : Tendsto (fun t ↦ e p + y z t) atTop (𝓝 (e p)) := by
        simpa using (htend _ hyi hymaps).const_add (e p)
      have h := (continuousAt_extChartAt_symm (I := 𝓘(ℝ, E)) p).tendsto.comp h1
      simpa [he, Function.comp_def] using h
  -- The image covers the stable set near `p`, at values of `f` close to `f p`.
  have hcov : ∃ U ∈ 𝓝 p, ∃ ε > 0,
      hW.flow.stableSet p ∩ U ∩ {x | f p - ε < f x} ⊆ ι '' ball 0 ρ := by
    obtain ⟨ε, hε, hc⟩ := hconf r ⟨hr, hrr₀⟩
    set δ := min (r / 2) (ρ / (‖P‖ + 1))
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    refine ⟨chartBall 𝓘(ℝ, E) p δ, chartBall_mem_nhds _ p hδ, ε, hε, ?_⟩
    rintro x ⟨⟨hx, hxc⟩, hfx⟩
    obtain ⟨hxκ, hxb⟩ := (mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).1 hxc
    have hcx := hc x hx hxκ (hxb.le.trans (min_le_left _ _)) hfx
    set Y : ℝ → E := fun t ↦ κ (hW.flow t x)
    have hYi : IsIntegralCurveOn Y
        (fun _ w ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X (e p + w))
        (Ici 0) := by
      have h := TauCeti.isIntegralCurveOn_centeredExtChartAt_globalFlow hv
        hW.isCompleteVectorField (s := Ici 0) (p := p) (x := x) fun t ht ↦ by
          rw [← hW.flow_def]; exact (hcx t ht).1
      rwa [← hW.flow_def] at h
    have hY0 : Y 0 = κ x := by simp only [Y, Flow.map_zero_apply]
    have hPY : ‖P (Y 0)‖ < ρ := by
      have h1 : ‖P‖ * (ρ / (‖P‖ + 1)) < ρ := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg P]
      calc ‖P (Y 0)‖ ≤ ‖P‖ * (ρ / (‖P‖ + 1)) :=
            P.le_opNorm_of_le (by rw [hY0]; exact hxb.le.trans (min_le_right _ _))
        _ < ρ := h1
    have hw := eq_add_of_mem_localStableGraph hP hPg hset
      ⟨Y, hYi, rfl, fun t ht ↦ mem_closedBall_zero_iff.2 (hcx t ht).2⟩ hPY.le
    refine ⟨Q (Y 0), by simpa [hQP] using hPY, ?_⟩
    simp only [hι, hQP]
    rw [← hw, hY0, hκ, centeredExtChartAt_apply, add_sub_cancel,
      e.left_inv ((centeredExtChartAt_source_eq_extChartAt_source _ p).subset hxκ)]
  -- The derivative of `w ↦ e (φ_t (ι w))` is bounded in `t ≥ 0`.
  have hbd (z : S) (hz : z ∈ ball (0 : S) ρ) : ∃ C : ℝ, ∀ t, 0 ≤ t →
      hW.flow t (ι z) ∈ e.source ∧ DifferentiableAt ℝ (fun w ↦ e (hW.flow t (ι w))) z ∧
        ‖fderiv ℝ (fun w ↦ e (hW.flow t (ι w))) z‖ ≤ C := by
    obtain ⟨-, -, -, hyd, C, hC⟩ := hy z (hball z hz)
    refine ⟨C, fun t ht ↦ ?_⟩
    have heq : (fun w ↦ e (hW.flow t (ι w))) =ᶠ[𝓝 z] fun w ↦ e p + y w t := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [(horb w hw t ht).2, e.right_inv (horb w hw t ht).1]
    have hD : HasFDerivAt (fun w : S ↦ e p + y w t)
        ((fderiv ℝ (fun v ↦ y v t) z).comp S.subtypeL) z :=
      ((hyd t ht).hasFDerivAt.comp (f := S.subtypeL) z S.subtypeL.hasFDerivAt).const_add _
    refine ⟨(horb z hz t ht).2 ▸ e.map_target (horb z hz t ht).1,
      (hD.congr_of_eventuallyEq heq).differentiableAt, ?_⟩
    rw [heq.fderiv_eq, hD.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le S)).trans (hC t ht))
  exact ⟨{
    ι := ι
    ρ := ρ
    ρ_pos := hρ
    ι_zero := by simpa [hι, hg0] using e.left_inv (mem_extChartAt_source p)
    contMDiffAt_ι := fun z hz ↦ (hιz z hz).1
    injective_mfderiv_ι := fun z hz ↦ (hιz z hz).2
    image_ball_subset_stableSet := hst
    exists_stableSet_inter_subset_image_ball := hcov
    exists_forall_flow_mem_source_and_norm_fderiv_le := hbd
    P := P
    isIdempotentElem_P := hP
    commute_P := hAP
    range_P := hPS
    ker_P := hPU
    P_centeredExtChartAt_ι := fun z hz ↦ by
      rw [← hQP, hQι z hz] }⟩

namespace LocalStableDisc

variable {hW} {p : M} {A : E →L[ℝ] E} (D : hW.LocalStableDisc p A)

/-- A local stable disc is continuous at `0`, where it takes the value `p`: `ι z` tends to `p`
as `z` tends to `0`. -/
theorem tendsto_ι : Tendsto D.ι (𝓝 0) (𝓝 p) := by
  simpa using (D.contMDiffAt_ι 0 (mem_ball_self D.ρ_pos)).continuousAt.tendsto

/-- A local stable disc maps a ball around `0` into any given neighbourhood `U` of `p`: there
is `δ > 0` such that `ι` maps the ball of radius `δ` into `U`. -/
theorem exists_pos_mapsTo_ball {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ δ > 0, MapsTo D.ι (ball (0 : A.stableSubspace) δ) U := by
  simpa only [mapsTo_iff_subset_preimage] using Metric.mem_nhds_iff.1 (D.tendsto_ι hU)

/-- A local stable disc covers the stable set near its centre: there is an open set `O`
containing `p` whose points in the stable set of `p` all lie in the image under `ι` of the ball
of radius `ρ`. -/
theorem exists_isOpen_stableSet_inter_subset_image_ball :
    ∃ O, IsOpen O ∧ p ∈ O ∧ hW.flow.stableSet p ∩ O ⊆ D.ι '' ball 0 D.ρ := by
  obtain ⟨U, hU, ε, hε, hcov⟩ := D.exists_stableSet_inter_subset_image_ball
  refine ⟨interior U ∩ {x | f p - ε < f x}, isOpen_interior.inter
    (isOpen_lt continuous_const hW.isGeneralizedMorse.contMDiff.continuous),
    ⟨mem_interior_iff_mem_nhds.2 hU, by simpa using hε⟩, ?_⟩
  rintro x ⟨hx, hxU, hxf⟩
  exact hcov ⟨⟨hx, interior_subset hxU⟩, hxf⟩

/-- **Flowing a stable family into a local stable disc.** Let `γ : Y → M` be continuous at `y`,
with `γ z` in the stable set of `p` for every `z` near `y`. Then for every large enough time `T`,
the time-`T` flow maps `γ z`, for every `z` near `y`, into the image under `ι` of the ball of
radius `ρ`. -/
theorem eventually_eventually_flow_mem_image_ball {Y : Type*} [TopologicalSpace Y] {γ : Y → M}
    {y : Y} (hγ : ContinuousAt γ y) (hs : ∀ᶠ z in 𝓝 y, γ z ∈ hW.flow.stableSet p) :
    ∀ᶠ T in atTop, ∀ᶠ z in 𝓝 y, hW.flow T (γ z) ∈ D.ι '' ball 0 D.ρ := by
  obtain ⟨O, hO, hpO, hOι⟩ := D.exists_isOpen_stableSet_inter_subset_image_ball
  filter_upwards [(Flow.mem_stableSet.1 hs.self_of_nhds).eventually (hO.mem_nhds hpO)] with T hT
  filter_upwards [hs, ((hW.flow.continuous_toFun _).continuousAt.comp
    hγ).preimage_mem_nhds (hO.mem_nhds hT)] with z hzs hz
  exact hOι ⟨(Flow.apply_mem_stableSet_iff _ _).2 hzs, hz⟩

/-- The corestriction `Q : E →L[ℝ] S` of the projection `P` of a local stable disc to its range,
the stable subspace `S` of `A`. -/
noncomputable def Q : E →L[ℝ] A.stableSubspace :=
  D.P.codRestrict A.stableSubspace fun x ↦ D.range_P ▸ LinearMap.mem_range_self _ x

theorem Q_def :
    D.Q = D.P.codRestrict A.stableSubspace fun x ↦ D.range_P ▸ LinearMap.mem_range_self _ x :=
  (rfl)

@[simp]
theorem coe_Q_apply (v : E) : (D.Q v : E) = D.P v := by
  rw [Q_def, ContinuousLinearMap.coe_codRestrict_apply]

/-- The left inverse `π = Q ∘ c` of a local stable disc, for `c` the centred chart at `p`
(`centeredExtChartAt`): it maps `M` to the stable subspace, inverts the disc on its ball (`π_ι`)
and is smooth on the source of `c` (`contMDiffOn_π`). -/
noncomputable def π : M → A.stableSubspace :=
  D.Q ∘ centeredExtChartAt 𝓘(ℝ, E) p

theorem π_def : D.π = D.Q ∘ centeredExtChartAt 𝓘(ℝ, E) p :=
  (rfl)

theorem π_apply (x : M) : D.π x = D.Q (centeredExtChartAt 𝓘(ℝ, E) p x) := by
  rw [π_def, Function.comp_apply]

theorem coe_π_apply (x : M) : (D.π x : E) = D.P (centeredExtChartAt 𝓘(ℝ, E) p x) := by
  rw [π_apply, coe_Q_apply]

@[simp]
theorem π_self : D.π p = 0 := by
  rw [π_apply, centeredExtChartAt_self, map_zero]

/-- The map `π` is a left inverse of a local stable disc on the ball of radius `ρ`. -/
theorem π_ι {z : A.stableSubspace} (hz : z ∈ ball 0 D.ρ) : D.π (D.ι z) = z :=
  Subtype.ext <| by rw [coe_π_apply, D.P_centeredExtChartAt_ι z hz]

/-- **A closed ball inside the disc.** Let `L` be a continuous linear map to the stable
subspace, and `s * ‖L‖ < ρ'` for a radius `ρ' ≤ ρ`. Then for `‖v‖ ≤ s`, the point `L v` lies in
the ball of radius `ρ'`, and the left inverse `π` sends `ι (L v)` back to `L v`. -/
theorem mem_ball_and_π_ι_apply_of_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V →L[ℝ] A.stableSubspace} {ρ' s : ℝ} (hρ'ρ : ρ' ≤ D.ρ) (hsL : s * ‖L‖ < ρ') {v : V}
    (hv : ‖v‖ ≤ s) : L v ∈ ball 0 ρ' ∧ D.π (D.ι (L v)) = L v := by
  have hLv : L v ∈ ball 0 ρ' :=
    mem_ball_zero_iff.2 ((L.le_opNorm_of_le hv).trans_lt (by rwa [mul_comm]))
  exact ⟨hLv, D.π_ι (ball_subset_ball hρ'ρ hLv)⟩

/-- The left inverse `π` of a local stable disc is smooth on the source of the centred chart
at `p`. -/
theorem contMDiffOn_π :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, A.stableSubspace) (⊤ : ℕ∞) D.π
      (centeredExtChartAt 𝓘(ℝ, E) p).source := by
  rw [π_def]
  exact D.Q.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_centeredExtChartAt _ p)

/-- The left inverse `π` of a local stable disc is smooth on the source of the extended chart
at `p`, which is the source of the centred chart. -/
theorem contMDiffOn_π_extChartAt_source :
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, A.stableSubspace) (⊤ : ℕ∞) D.π (extChartAt 𝓘(ℝ, E) p).source := by
  rw [← centeredExtChartAt_source_eq_extChartAt_source 𝓘(ℝ, E) p]
  exact D.contMDiffOn_π

/-- The left inverse `π` of a local stable disc is smooth at each point of the source of the
centred chart at `p`. -/
theorem contMDiffAt_π {x : M} (hx : x ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source) :
    ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, A.stableSubspace) (⊤ : ℕ∞) D.π x :=
  D.contMDiffOn_π.contMDiffAt ((centeredExtChartAt 𝓘(ℝ, E) p).open_source.mem_nhds hx)

/-- The left inverse `π` of a local stable disc is differentiable at each point of the source
of the centred chart at `p`. -/
theorem mdifferentiableAt_π {x : M} (hx : x ∈ (centeredExtChartAt 𝓘(ℝ, E) p).source) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, A.stableSubspace) D.π x :=
  (D.contMDiffAt_π hx).mdifferentiableAt (by simp)

/-- The image under `ι` of the ball of radius `ρ` of a local stable disc of `p` lies in the
source of the centred chart at `p`. -/
theorem image_ball_subset_source :
    D.ι '' ball 0 D.ρ ⊆ (centeredExtChartAt 𝓘(ℝ, E) p).source := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨C, hC⟩ := D.exists_forall_flow_mem_source_and_norm_fderiv_le w hw
  rw [centeredExtChartAt_source_eq_extChartAt_source]
  simpa using (hC 0 le_rfl).1

/-- **A first-order bound at the centre.** Read in the centred chart `c` at `p`, a local stable
disc `ι` of `p` satisfies `‖c (ι z)‖ ≤ C * ‖z‖` near `0`, for some constant `C`. -/
theorem exists_norm_centeredExtChartAt_ι_le :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ z ∈ ball (0 : A.stableSubspace) δ,
      ‖centeredExtChartAt 𝓘(ℝ, E) p (D.ι z)‖ ≤ C * ‖z‖ := by
  obtain ⟨C, hC⟩ := D.exists_forall_flow_mem_source_and_norm_fderiv_le 0 (mem_ball_self D.ρ_pos)
  have hd : DifferentiableAt ℝ (fun w ↦ extChartAt 𝓘(ℝ, E) p (D.ι w)) 0 := by
    simpa using (hC 0 le_rfl).2.1
  obtain ⟨C, hC⟩ := hd.hasFDerivAt.isBigO_sub.bound
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff_ball.1 hC
  exact ⟨C, δ, hδ, fun z hz ↦ by simpa using h z hz⟩

/-- Two local stable discs of `p` over the same operator `A` have the same projection `P`: both
are the idempotent with range the stable subspace and kernel the unstable subspace of `A`. -/
theorem P_eq (D' : hW.LocalStableDisc p A) : D.P = D'.P :=
  ContinuousLinearMap.IsIdempotentElem.ext D.isIdempotentElem_P D'.isIdempotentElem_P
    ⟨D.range_P.trans D'.range_P.symm, D.ker_P.trans D'.ker_P.symm⟩

/-- **Uniqueness of local stable discs near the centre.** Two local stable discs `ι` and `ι'` of
`p` over the same operator `A` agree near `0`: there is `r > 0` with `ι z = ι' z` for every `z`
in the ball of radius `r`. -/
theorem exists_pos_forall_ι_eq (D' : hW.LocalStableDisc p A) :
    ∃ r > 0, ∀ z ∈ ball (0 : A.stableSubspace) r, D.ι z = D'.ι z := by
  obtain ⟨O, hO, hpO, hOι⟩ := D'.exists_isOpen_stableSet_inter_subset_image_ball
  obtain ⟨δ, hδ, hδO⟩ := D.exists_pos_mapsTo_ball (hO.mem_nhds hpO)
  refine ⟨min δ D.ρ, lt_min hδ D.ρ_pos, fun z hz ↦ ?_⟩
  have hzρ : z ∈ ball 0 D.ρ := ball_subset_ball (min_le_right _ _) hz
  obtain ⟨z', hz', hzz'⟩ := hOι
    ⟨D.image_ball_subset_stableSet ⟨z, hzρ, rfl⟩, hδO (ball_subset_ball (min_le_left _ _) hz)⟩
  have : z = z' := Subtype.ext <| by
    rw [← D.P_centeredExtChartAt_ι z hzρ, ← D'.P_centeredExtChartAt_ι z' hz', hzz', D.P_eq D']
  rw [← hzz', this]

/-- **Forward invariance of a local stable disc near `p`.** Let `ι` be a local stable disc of a
nondegenerate critical point `p`, with radius `ρ` and left inverse `π`, and `φ` the flow. For
every `ρ₁ > 0` there is `ρ₂ ∈ (0, min ρ ρ₁]` such that for `z` in the ball of radius `ρ₂` and
`t ≥ 0`, the point `π (φ_t (ι z))` lies in the ball of radius `ρ₁` and
`ι (π (φ_t (ι z))) = φ_t (ι z)`. -/
theorem exists_forall_π_flow_mem_ball_and_ι_eq
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁) :
    ∃ ρ₂ ∈ Ioc 0 (min D.ρ ρ₁), ∀ z ∈ ball (0 : A.stableSubspace) ρ₂, ∀ t, 0 ≤ t →
      D.π (hW.flow t (D.ι z)) ∈ ball 0 ρ₁ ∧ D.ι (D.π (hW.flow t (D.ι z))) = hW.flow t (D.ι z) := by
  obtain ⟨O, hO, hpO, hOι⟩ := D.exists_isOpen_stableSet_inter_subset_image_ball
  set e := extChartAt 𝓘(ℝ, E) p
  -- A neighbourhood `V` of `p` lies in `O` and is mapped by `π` into the ball of radius `ρ₁`;
  -- orbits that start near `p`, with `f` close to `f p`, stay in `V`.
  have hV : O ∩ D.π ⁻¹' ball 0 ρ₁ ∈ 𝓝 p :=
    inter_mem (hO.mem_nhds hpO)
      ((D.contMDiffAt_π (mem_centeredExtChartAt_source _ p)).continuousAt.preimage_mem_nhds
        (by rw [D.π_self]; exact ball_mem_nhds _ hρ₁))
  obtain ⟨r₀, hr₀, -, hconf⟩ := hW.exists_forall_flow_mem_source_and_norm_centeredExtChartAt_le hp
  obtain ⟨r₁, hr₁, -, hr₁V⟩ := exists_chartBall_subset (I := 𝓘(ℝ, E)) hV
  obtain ⟨ε', hε', hc⟩ := hconf (min r₀ (r₁ / 2)) ⟨lt_min hr₀ (by positivity), min_le_left _ _⟩
  have hW₀ : (chartBall 𝓘(ℝ, E) p (min r₀ (r₁ / 2) / 2) : Set M) ∩
      {x | f p - ε' < f x} ∈ 𝓝 p :=
    inter_mem (chartBall_mem_nhds _ p (by positivity))
      (hW.isGeneralizedMorse.contMDiff.continuous.continuousAt.eventually_const_lt
        (by simp [hε']))
  obtain ⟨δ, hδ, hδW⟩ := D.exists_pos_mapsTo_ball hW₀
  refine ⟨min δ (min D.ρ ρ₁), ⟨lt_min hδ (lt_min D.ρ_pos hρ₁), min_le_right _ _⟩,
    fun z hz t ht ↦ ?_⟩
  obtain ⟨hzc, hzf⟩ := hδW (ball_subset_ball (min_le_left _ _) hz)
  obtain ⟨hzs, hzb⟩ := (mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).1 hzc
  have hzst : D.ι z ∈ hW.flow.stableSet p :=
    D.image_ball_subset_stableSet
      ⟨z, ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hz, rfl⟩
  obtain ⟨hts, htb⟩ := hc (D.ι z) hzst hzs hzb.le hzf t ht
  have hxV : hW.flow t (D.ι z) ∈ O ∩ D.π ⁻¹' ball 0 ρ₁ :=
    hr₁V ((mem_chartBall_iff_norm_centeredExtChartAt_lt _ _).2 ⟨hts, by
      linarith [min_le_right r₀ (r₁ / 2)]⟩)
  obtain ⟨w, hw, hwx⟩ := hOι ⟨(Flow.apply_mem_stableSet_iff _ _).2 hzst, hxV.1⟩
  refine ⟨hxV.2, ?_⟩
  rw [← hwx, D.π_ι hw]

/-- A radius `ρ'` on which `-H` decreases along the orbits of a local stable disc `D`, with map
`ι`, radius `ρ` and left inverse `π`, of a point `p` for a Weinstein structure with function `f`
and flow `φ`, where `H` is the critical Hessian of `f` at `p`: for every `z` in the ball of
radius `ρ'` and every `t ≥ 0`, the point `ζ t = π (φ_t (ι z))` lies in the ball of radius `ρ`
and `ι (ζ t) = φ_t (ι z)`; and if `z ≠ 0`, then `t ↦ -H (ζ t) (ζ t)` has a negative derivative
at every `t ≥ 0` and is strictly antitone on `[0, ∞)`. -/
def IsHessianStrictAntiRadius (ρ' : ℝ) : Prop :=
  ∀ z ∈ ball (0 : A.stableSubspace) ρ',
    (∀ t, 0 ≤ t →
      D.π (hW.flow t (D.ι z)) ∈ ball 0 D.ρ ∧ D.ι (D.π (hW.flow t (D.ι z))) = hW.flow t (D.ι z)) ∧
    (z ≠ 0 → (∀ t, 0 ≤ t → ∃ d < 0, HasDerivAt (fun s ↦
      -criticalHessian 𝓘(ℝ, E) f p (D.π (hW.flow s (D.ι z)) : E)
        (D.π (hW.flow s (D.ι z)) : E)) d t) ∧
      StrictAntiOn (fun t ↦
        -criticalHessian 𝓘(ℝ, E) f p (D.π (hW.flow t (D.ι z)) : E)
          (D.π (hW.flow t (D.ι z)) : E))
        (Ici 0))

/-- The defining property of `LocalStableDisc.IsHessianStrictAntiRadius`. -/
theorem isHessianStrictAntiRadius_def (ρ' : ℝ) :
    D.IsHessianStrictAntiRadius ρ' ↔ ∀ z ∈ ball (0 : A.stableSubspace) ρ',
      (∀ t, 0 ≤ t →
        D.π (hW.flow t (D.ι z)) ∈ ball 0 D.ρ ∧ D.ι (D.π (hW.flow t (D.ι z))) = hW.flow t (D.ι z)) ∧
      (z ≠ 0 → (∀ t, 0 ≤ t → ∃ d < 0, HasDerivAt (fun s ↦
        -criticalHessian 𝓘(ℝ, E) f p (D.π (hW.flow s (D.ι z)) : E)
          (D.π (hW.flow s (D.ι z)) : E)) d t) ∧
        StrictAntiOn (fun t ↦
          -criticalHessian 𝓘(ℝ, E) f p (D.π (hW.flow t (D.ι z)) : E)
            (D.π (hW.flow t (D.ι z)) : E))
          (Ici 0)) :=
  Iff.rfl

/-- **The disc coordinate shrinks along the flow.** Let `L : V →L[ℝ] A.stableSubspace` satisfy
`-H (L v) (L v) = ‖v‖ ^ 2` for the critical Hessian `H` of `f` at `p`, and let `ρ' ≤ ρ` be a radius
on which `-H` decreases along the orbits of `D`, with `s * ‖L‖ < ρ'`. If `v₁ ≠ 0` and `v₂` have
norm at most `s`, and the flow carries `ι (L v₁)` to `ι (L v₂)` in a positive time, then
`‖v₂‖ < ‖v₁‖`. -/
theorem norm_lt_of_flow_apply_ι_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {L : V →L[ℝ] A.stableSubspace} {ρ' s : ℝ}
    (hHL : ∀ v, -criticalHessian 𝓘(ℝ, E) f p (L v : E) (L v : E) = ‖v‖ ^ 2)
    (hρ'ρ : ρ' ≤ D.ρ) (hdec : D.IsHessianStrictAntiRadius ρ') (hsL : s * ‖L‖ < ρ')
    {v₁ v₂ : V} (hv₁ : ‖v₁‖ ≤ s) (hv₂ : ‖v₂‖ ≤ s) (hv₁0 : v₁ ≠ 0) {t : ℝ} (ht : 0 < t)
    (h : hW.flow t (D.ι (L v₁)) = D.ι (L v₂)) : ‖v₂‖ < ‖v₁‖ := by
  obtain ⟨hL₁, hπ₁⟩ := D.mem_ball_and_π_ι_apply_of_norm_le hρ'ρ hsL hv₁
  have hπ₂ := (D.mem_ball_and_π_ι_apply_of_norm_le hρ'ρ hsL hv₂).2
  have hL0 : L v₁ ≠ 0 := fun h0 ↦ hv₁0 <| by
    have h0' : (L v₁ : E) = 0 := by simp [h0]
    have h : ‖v₁‖ ^ 2 = 0 := by
      rw [← hHL, h0']
      -- `rw` cannot use `map_zero₂` here: the `0` is in `E`, not in `TangentSpace 𝓘(ℝ, E) p`.
      exact neg_eq_zero.2 (ContinuousLinearMap.map_zero₂ _ _)
    simpa using h
  have hanti := (((D.isHessianStrictAntiRadius_def ρ').1 hdec _ hL₁).2 hL0).2
    (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ht
  simp only [Flow.map_zero_apply, h] at hanti
  rw [hπ₁, hπ₂, hHL, hHL] at hanti
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hanti

/-- **`-H` decreases along a local stable disc.** Let `D` be a local stable disc, with radius
`ρ`, of a nondegenerate critical point `p` of the function `f` of a Weinstein structure
`(ω, X, f)`, over the stable subspace of the linearization `A` of `X` at `p`. There is a radius
`ρ' ∈ (0, ρ]` on which the negative of the critical Hessian of `f` at `p`, read through the left
inverse of `D`, decreases strictly along the forward orbits of the nonzero points of the disc
(`LocalStableDisc.IsHessianStrictAntiRadius`). -/
theorem exists_forall_flow_strictAntiOn
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hA : A = sectionLinearization (F := E) 𝓘(ℝ, E) id X p) :
    ∃ ρ' ∈ Ioc 0 D.ρ, D.IsHessianStrictAntiRadius ρ' := by
  simp only [isHessianStrictAntiRadius_def, criticalHessian_def]
  obtain ⟨C, δ₁, hδ₁, hC⟩ := D.exists_norm_centeredExtChartAt_ι_le
  set e := extChartAt 𝓘(ℝ, E) p
  set H := fderiv ℝ (fderiv ℝ (f ∘ e.symm)) (e p)
  set κ := centeredExtChartAt 𝓘(ℝ, E) p with hκ
  have hXp := hW.mdifferentiableAt_field p
  have hp0 : X p = 0 := hW.isGradientLike.eq_zero_iff.2 hp.mem_criticalPoints
  obtain ⟨c, hc, hcB⟩ := hW.isGradientLike.exists_pos_mul_norm_sq_le_criticalHessian hp hXp hA
  rw [criticalHessian_def] at hcB
  have hB := hp.isSymmSndFDerivAt_comp_extChartAt_symm
  -- The coordinate field `Y`, recentred at `p`, vanishes at `0` with derivative `A` there.
  set Y : E → E := fun w ↦ VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X (e p + w) with hYdef
  have hY0 : Y 0 = 0 := by
    simp only [hYdef]
    rw [add_zero]
    exact (VectorField.mpullback_extChartAt_symm_self X p).trans hp0
  have hY : HasFDerivAt Y A 0 := by
    have h : HasFDerivAt (VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) e.symm X) A (e p + 0) := by
      rw [add_zero, hA]
      exact hXp.hasFDerivAt_mpullback_extChartAt_symm
    exact (h.comp 0 ((hasFDerivAt_id 0).const_add (e p))).congr_fderiv A.comp_id
  obtain ⟨δ, hδ, hδB⟩ :=
    ContinuousLinearMap.exists_forall_half_mul_norm_sq_le_apply hc hcB D.commute_P hY0 hY C
  -- On the disc over a small ball, `H ζ (P (Y w)) ≥ c / 2 * ‖ζ‖ ^ 2` at `w = κ (ι ζ)`.
  set ρ₁ := min D.ρ (min δ₁ (δ / (|C| + 1)))
  have hρ₁ : 0 < ρ₁ := lt_min D.ρ_pos (lt_min hδ₁ (by positivity))
  have hkey (ζ : A.stableSubspace) (hζ : ζ ∈ ball 0 ρ₁) :
      D.P (κ (D.ι ζ)) = ζ ∧ c / 2 * ‖ζ‖ ^ 2 ≤ H ζ (D.P (Y (κ (D.ι ζ)))) := by
    rw [mem_ball_zero_iff] at hζ
    have hζρ : ζ ∈ ball 0 D.ρ := mem_ball_zero_iff.2 (hζ.trans_le (min_le_left _ _))
    have hPw : D.P (κ (D.ι ζ)) = ζ := by
      rw [← D.coe_π_apply, D.π_ι hζρ]
    have hw : ‖κ (D.ι ζ)‖ ≤ C * ‖ζ‖ :=
      hC ζ (mem_ball_zero_iff.2 (hζ.trans_le ((min_le_right _ _).trans
        (min_le_left _ _))))
    have hζδ : ‖ζ‖ < δ / (|C| + 1) := hζ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hwδ : ‖κ (D.ι ζ)‖ < δ :=
      calc ‖κ (D.ι ζ)‖ ≤ C * ‖ζ‖ := hw
        _ ≤ (|C| + 1) * ‖ζ‖ := by gcongr; linarith [le_abs_self C]
        _ < (|C| + 1) * (δ / (|C| + 1)) := by gcongr
        _ = δ := by field_simp
    have h := hδB _ hwδ (by rw [hPw]; exact hw)
    rw [hPw] at h
    exact ⟨hPw, h⟩
  obtain ⟨ρ', ⟨hρ', hρ'le⟩, hρ'inv⟩ := D.exists_forall_π_flow_mem_ball_and_ι_eq hp hρ₁
  have hρ'ρ : ρ' ≤ D.ρ := hρ'le.trans (min_le_left _ _)
  refine ⟨ρ', ⟨hρ', hρ'ρ⟩, fun z hz ↦ ?_⟩
  have hzρ : z ∈ ball 0 D.ρ := ball_subset_ball hρ'ρ hz
  set ζ : ℝ → A.stableSubspace := fun s ↦ D.π (hW.flow s (D.ι z)) with hζdef
  set w : ℝ → E := fun s ↦ κ (hW.flow s (D.ι z)) with hwdef
  have hinv' (t : ℝ) (ht : 0 ≤ t) : ζ t ∈ ball 0 ρ₁ ∧ D.ι (ζ t) = hW.flow t (D.ι z) :=
    hρ'inv z hz t ht
  refine ⟨fun t ht ↦ ⟨ball_subset_ball (min_le_left _ _) (hinv' t ht).1, (hinv' t ht).2⟩,
    fun hz0 ↦ ?_⟩
  obtain ⟨C', hC'⟩ := D.exists_forall_flow_mem_source_and_norm_fderiv_le z hzρ
  -- The derivative of `-H (ζ s) (ζ s)` at `t ≥ 0`, through the chart solution `w`.
  have hderiv (t : ℝ) (ht : 0 ≤ t) : ∃ d < 0, HasDerivAt (fun s ↦ -H (ζ s) (ζ s)) d t := by
    have hO : IsOpen {s | hW.flow s (D.ι z) ∈ e.source} :=
      (isOpen_extChartAt_source p).preimage (hW.flow.continuous_eval_const (D.ι z))
    have hwi : IsIntegralCurveOn w (fun _ ↦ Y) {s | hW.flow s (D.ι z) ∈ e.source} := by
      have h := TauCeti.isIntegralCurveOn_centeredExtChartAt_globalFlow
        (hW.contMDiff_field.of_le (by simp)) hW.isCompleteVectorField
        (s := {s | hW.flow s (D.ι z) ∈ e.source}) (p := p) (x := D.ι z) fun s hs ↦ by
          rw [← hW.flow_def, centeredExtChartAt_source_eq_extChartAt_source]; exact hs
      rwa [← hW.flow_def] at h
    have hwt : HasDerivAt w (Y (w t)) t :=
      (hwi t (hC' t ht).1).hasDerivAt (hO.mem_nhds (hC' t ht).1)
    have hfun : (fun s ↦ -H (ζ s) (ζ s)) = fun s ↦ -H (D.P (w s)) (D.P (w s)) := by
      funext s
      simp only [hζdef, hwdef, hκ, D.coe_π_apply]
    have hd : HasDerivAt (fun s ↦ -H (ζ s) (ζ s)) (-(2 * H (D.P (w t)) (D.P (Y (w t))))) t := by
      rw [hfun]
      exact (ContinuousLinearMap.hasDerivAt_apply_self
        (D.P.hasFDerivAt.comp_hasDerivAt t hwt) (hB _ _)).neg
    refine ⟨_, ?_, hd⟩
    -- `w t` is the chart point of `ι (ζ t)`, and `ζ t ≠ 0` since the orbit of `ι z` avoids `p`.
    have hwζ : w t = κ (D.ι (ζ t)) := by simp only [hwdef, (hinv' t ht).2]
    obtain ⟨hPw, hle⟩ := hkey (ζ t) (hinv' t ht).1
    have hζ0 : ζ t ≠ 0 := by
      intro h0
      have hxp : hW.flow t (D.ι z) = p := by rw [← (hinv' t ht).2, h0, D.ι_zero]
      have hzp : D.ι z = p :=
        Flow.eq_of_fixed_of_mem_orbit (hW.flow_apply_of_mem_criticalPoints hp.mem_criticalPoints)
          ((Flow.mem_orbit_iff _).2 ⟨t, hxp⟩)
      apply hz0
      rw [← D.π_ι hzρ, hzp, D.π_self]
    rw [hwζ, hPw]
    have := mul_pos (half_pos hc) (pow_pos (norm_pos_iff.2 hζ0) 2)
    linarith
  exact ⟨hderiv, .of_forall_hasDerivAt_neg (convex_Ici 0) hderiv⟩

end LocalStableDisc

section Bounded

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- **A forward derivative bound makes `ι_X ω` vanish.** Let `(ω, X, f)` be a Weinstein
structure with flow `φ`, `e` the extended chart at `p`, and `γ : N → M` differentiable at `y`,
with `γ y` in the stable set of `p`. If for each tangent vector `v` at `y` the derivative of
`z ↦ e (φ_t (γ z))` at `y` on `v` is bounded for all large `t`, then the pullback of the one-form
`ι_X ω` by `γ` vanishes at `y`. -/
theorem mpullback_interior_eq_zero_of_bounded {p : M} {γ : N → M} {y : N}
    (hγ : MDifferentiableAt I' 𝓘(ℝ, E) γ y) (hy : γ y ∈ hW.flow.stableSet p)
    (hb : ∀ v : TangentSpace I' y, ∃ C, ∀ᶠ t in atTop,
      ‖mvfderiv I' (fun z ↦ extChartAt 𝓘(ℝ, E) p (hW.flow t (γ z))) y v‖ ≤ C) :
    mpullback I' 𝓘(ℝ, E) γ (RoughForm.interior X ω.val) y = 0 := by
  refine hW.flow.mpullback_eq_zero_of_mpullback_eq_exp_smul
    (fun t ↦ (hW.contMDiff_flow_apply t).mdifferentiable (by simp))
    (hW.isSmoothForm_interior.of_le (by simp))
    (fun t ↦ funext fun x ↦ hW.mpullback_flow_timeChange_apply (τ := fun _ ↦ t)
      mdifferentiableAt_const) hγ hy hb

/-- **A forward derivative bound makes `ω` vanish.** Let `(ω, X, f)` be a Weinstein structure
with flow `φ`, `e` the extended chart at `p`, and `γ : N → M` differentiable at `y`, with `γ y`
in the stable set of `p`. If for each tangent vector `v` at `y` the derivative of
`z ↦ e (φ_t (γ z))` at `y` on `v` is bounded for all large `t`, then the pullback of `ω` by `γ`
vanishes at `y`. -/
theorem mpullback_eq_zero_of_bounded {p : M} {γ : N → M} {y : N}
    (hγ : MDifferentiableAt I' 𝓘(ℝ, E) γ y) (hy : γ y ∈ hW.flow.stableSet p)
    (hb : ∀ v : TangentSpace I' y, ∃ C, ∀ᶠ t in atTop,
      ‖mvfderiv I' (fun z ↦ extChartAt 𝓘(ℝ, E) p (hW.flow t (γ z))) y v‖ ≤ C) :
    mpullback I' 𝓘(ℝ, E) γ ω.val y = 0 := by
  refine hW.flow.mpullback_eq_zero_of_mpullback_eq_exp_smul
    (fun t ↦ (hW.contMDiff_flow_apply t).mdifferentiable (by simp))
    (ω.isSmoothForm.of_le (by simp)) (fun t ↦ ?_) hγ hy hb
  rw [flow_def]
  exact IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul _ _
    ω.mdifferentiable hW.isLiouvilleVectorField t

/-- **Maps into the stable set have a forward derivative bound.** Let `(ω, X, f)` be a Weinstein
structure with flow `φ`, `p` a nondegenerate critical point of `f`, `e` the extended chart at
`p`, and `γ : N → M` differentiable at `y`, with range in the stable set of `p`. Then for each
tangent vector `v` at `y`, the derivative of `z ↦ e (φ_t (γ z))` at `y` on `v` is bounded for all
large `t`. -/
theorem exists_eventually_norm_mvfderiv_le_of_range_subset_stableSet {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {γ : N → M} {y : N}
    (hγ : MDifferentiableAt I' 𝓘(ℝ, E) γ y) (hs : range γ ⊆ hW.flow.stableSet p)
    (v : TangentSpace I' y) :
    ∃ C, ∀ᶠ t in atTop,
      ‖mvfderiv I' (fun z ↦ extChartAt 𝓘(ℝ, E) p (hW.flow t (γ z))) y v‖ ≤ C := by
  set A : E →L[ℝ] E := sectionLinearization (F := E) 𝓘(ℝ, E) id X p with hA
  obtain ⟨D⟩ := hW.exists_localStableDisc hp hA
  set e := extChartAt 𝓘(ℝ, E) p
  -- At some time `T`, the orbits of the points `γ z` with `z` near `y` are on the disc.
  obtain ⟨T, hnear⟩ := (D.eventually_eventually_flow_mem_image_ball hγ.continuousAt
    (Eventually.of_forall fun z ↦ hs ⟨z, rfl⟩)).exists
  have hγT : MDifferentiableAt I' 𝓘(ℝ, E) (fun z ↦ hW.flow T (γ z)) y :=
    ((hW.contMDiff_flow_apply T).mdifferentiable (by simp)).mdifferentiableAt.comp y hγ
  have hιπ (z : N) (hz : hW.flow T (γ z) ∈ D.ι '' ball 0 D.ρ) :
      D.π (hW.flow T (γ z)) ∈ ball 0 D.ρ ∧ D.ι (D.π (hW.flow T (γ z))) = hW.flow T (γ z) := by
    obtain ⟨w, hw, hwz⟩ := hz
    rw [← hwz, D.π_ι hw]
    exact ⟨hw, rfl⟩
  -- Near `y`, `φ_T ∘ γ` is `ι ∘ h` with `h = π ∘ φ_T ∘ γ` differentiable at `y`.
  obtain ⟨C, hC⟩ :=
    D.exists_forall_flow_mem_source_and_norm_fderiv_le _ (hιπ y hnear.self_of_nhds).1
  have hh := (D.mdifferentiableAt_π (D.image_ball_subset_source hnear.self_of_nhds)).comp y hγT
  refine ⟨C * ‖mvfderiv I' (D.π ∘ fun z ↦ hW.flow T (γ z)) y v‖, ?_⟩
  filter_upwards [eventually_ge_atTop T] with t ht
  obtain ⟨-, hd, hn⟩ := hC (t - T) (sub_nonneg.2 ht)
  have heq : (fun z ↦ e (hW.flow t (γ z))) =ᶠ[𝓝 y]
      (fun w ↦ e (hW.flow (t - T) (D.ι w))) ∘ D.π ∘ fun z ↦ hW.flow T (γ z) := by
    filter_upwards [hnear] with z hz
    rw [Function.comp_apply, Function.comp_apply, (hιπ z hz).2, ← Flow.map_add, sub_add_cancel]
  rw [heq.mvfderiv_eq,
    mvfderiv_comp_apply_of_differentiableAt (M := N) (g := D.π ∘ fun z ↦ hW.flow T (γ z)) hd hh v]
  exact (fderiv ℝ _ _).le_of_opNorm_le hn _

/-- **Stable sets are `ι_X ω`-isotropic.** Let `(ω, X, f)` be a Weinstein structure, `p` a
nondegenerate critical point of `f`, and `γ : N → M` differentiable at `y`, with range in the
stable set of `p`. Then the one-form `ι_X ω` vanishes at `γ y` on the image of the differential
of `γ` at `y`.

See [CieliebakEliashberg2012], Lemma 11.13 (a). -/
theorem interior_apply_mfderiv_eq_zero_of_range_subset_stableSet {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {γ : N → M} {y : N}
    (hγ : MDifferentiableAt I' 𝓘(ℝ, E) γ y) (hs : range γ ⊆ hW.flow.stableSet p)
    (v : TangentSpace I' y) :
    RoughForm.interior X ω.val (γ y) ![mfderiv I' 𝓘(ℝ, E) γ y v] = 0 := by
  rw [← mpullback_apply_one, hW.mpullback_interior_eq_zero_of_bounded hγ (hs ⟨y, rfl⟩)
    (hW.exists_eventually_norm_mvfderiv_le_of_range_subset_stableSet hp hγ hs)]
  rw [FunLike.coe_zero, Pi.zero_apply]

/-- **Stable sets are isotropic.** Let `(ω, X, f)` be a Weinstein structure, `p` a nondegenerate
critical point of `f`, and `γ : N → M` differentiable at `y`, with range in the stable set of
`p`. Then `ω` vanishes at `γ y` on every pair of vectors in the image of the differential of `γ`
at `y`.

See [CieliebakEliashberg2012], Lemma 11.13 (a). -/
theorem apply_mfderiv_mfderiv_eq_zero_of_range_subset_stableSet {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {γ : N → M} {y : N}
    (hγ : MDifferentiableAt I' 𝓘(ℝ, E) γ y) (hs : range γ ⊆ hW.flow.stableSet p)
    (v w : TangentSpace I' y) :
    ω.val (γ y) ![mfderiv I' 𝓘(ℝ, E) γ y v, mfderiv I' 𝓘(ℝ, E) γ y w] = 0 := by
  rw [← mpullback_apply_pair, hW.mpullback_eq_zero_of_bounded hγ (hs ⟨y, rfl⟩)
    (hW.exists_eventually_norm_mvfderiv_le_of_range_subset_stableSet hp hγ hs)]
  rw [FunLike.coe_zero, Pi.zero_apply]

/-- **Smooth maps into a stable set pull `ω` back to zero.** Let `(ω, X, f)` be a Weinstein
structure, `p` a nondegenerate critical point of `f`, and `γ : N → M` a smooth map with range in
the stable set of `p`. Then the pullback of `ω` by `γ` is zero.

See [CieliebakEliashberg2012], Lemma 11.13 (a). -/
theorem mpullback_eq_zero_of_range_subset_stableSet [IsManifold I' 1 N] {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {γ : N → M}
    (hγ : ContMDiff I' 𝓘(ℝ, E) (⊤ : ℕ∞) γ) (hs : range γ ⊆ hW.flow.stableSet p) :
    SmoothForm.mpullback γ hγ ω = 0 :=
  SmoothBundleForm.ext fun y ↦ by
    have hγy := (hγ y).mdifferentiableAt (by simp)
    rw [SmoothForm.coe_mpullback, hW.mpullback_eq_zero_of_bounded hγy (hs ⟨y, rfl⟩)
      (hW.exists_eventually_norm_mvfderiv_le_of_range_subset_stableSet hp hγy hs)]
    simp

/-- **Stable sets are totally real for a tame structure.** Let `(ω, X, f)` be a Weinstein
structure, `p` a nondegenerate critical point of `f`, and `γ : N → M` differentiable at `y`, with
range in the stable set of `p`. If `ω` tames an almost complex structure `J` at `γ y`, that is
`ω (v, J v) > 0` for every nonzero tangent vector `v` there, then the image of the differential of
`γ` at `y` is totally real for `J` at `γ y`: it is isotropic for `ω`
(`apply_mfderiv_mfderiv_eq_zero_of_range_subset_stableSet`), and an isotropic subspace of a
taming form is totally real (`TauCeti.isTotallyReal_of_forall_apply_eq_zero`). -/
theorem isTotallyReal_range_mfderiv_of_range_subset_stableSet {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {γ : N → M} {y : N}
    (hγ : MDifferentiableAt I' 𝓘(ℝ, E) γ y) (hs : range γ ⊆ hW.flow.stableSet p)
    {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : ∀ v : TangentSpace 𝓘(ℝ, E) (γ y), v ≠ 0 → 0 < ω.eval₂ (γ y) v (J (γ y) v)) :
    IsTotallyReal (J.toEndomorphism (γ y)).toLinearMap
      (LinearMap.range (mfderiv I' 𝓘(ℝ, E) γ y).toLinearMap) := by
  have hpos (v : TangentSpace 𝓘(ℝ, E) (γ y)) (hv : v ≠ 0) :
      0 < ω.bilinFormAt (γ y) v ((J.toEndomorphism (γ y)).toLinearMap v) := by
    rw [SmoothForm.bilinFormAt_apply]
    exact hJ v hv
  refine isTotallyReal_of_forall_apply_eq_zero hpos ?_
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩
  rw [SmoothForm.bilinFormAt_apply, SmoothBundleForm.eval₂_apply]
  exact hW.apply_mfderiv_mfderiv_eq_zero_of_range_subset_stableSet hp hγ hs v w

/-- **Stable discs are totally real for a tame structure.** Let `(ω, X, f)` be a Weinstein
structure, `p` a nondegenerate critical point of `f`, and `γ : N → M` differentiable at `y`, with
`γ '' V` in the stable set of `p` for some neighbourhood `V` of `y`. If `ω` tames an almost
complex structure `J` at `γ y`, then the image of the differential of `γ` at `y` is totally real
for `J` at `γ y`. This is `isTotallyReal_range_mfderiv_of_range_subset_stableSet` for the
restriction of `γ` to an open subset of `V` containing `y`. -/
theorem isTotallyReal_range_mfderiv_of_image_subset_stableSet {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {γ : N → M} {y : N}
    (hγ : MDifferentiableAt I' 𝓘(ℝ, E) γ y) {V : Set N} (hV : V ∈ 𝓝 y)
    (hs : γ '' V ⊆ hW.flow.stableSet p) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    (hJ : ∀ v : TangentSpace 𝓘(ℝ, E) (γ y), v ≠ 0 → 0 < ω.eval₂ (γ y) v (J (γ y) v)) :
    IsTotallyReal (J.toEndomorphism (γ y)).toLinearMap
      (LinearMap.range (mfderiv I' 𝓘(ℝ, E) γ y).toLinearMap) := by
  obtain ⟨W, hWV, hWo, hyW⟩ := mem_nhds_iff.1 hV
  set U : Opens N := ⟨W, hWo⟩
  rw [← Manifold.range_mfderiv_comp_subtype_val (U := U) ⟨y, hyW⟩]
  refine hW.isTotallyReal_range_mfderiv_of_range_subset_stableSet (γ := γ ∘ (Subtype.val : U → N))
    (y := ⟨y, hyW⟩) hp (Manifold.mdifferentiableAt_comp_subtype_val_iff.2 hγ) ?_ hJ
  rintro _ ⟨z, rfl⟩
  exact hs ⟨z, hWV z.property, rfl⟩

/-- **A stable disc is isotropic for every local form whose Liouville field is `X` along it.** Let
`(ω, X, f)` be a Weinstein structure with flow `φ`, `p` a nondegenerate critical point of `f`, and
`ι : F → M` differentiable on `ball 0 r`, with `ι '' ball 0 r` in the stable set of `p` and kept
by `φ_t` for `t ≥ 0`. Let `U` be an open set containing `ι '' ball 0 r` and `p`, `ω'` a smooth
two-form on `U`, and `X'` a `C¹` Liouville field for `ω'` on `U`, `L_{X'} ω' = ω'`, equal to `X`
at the points of `ι '' ball 0 r`. Then the pullback of `ω'` along `ι`, restricted to the ball,
vanishes.

The argument is that of Lemma 11.13 (a) of [CieliebakEliashberg2012]: along the disc the flow of
`X'` is `φ`, which scales `ω'` there by `e^t`. -/
theorem mpullback_eq_zero_of_isLiouvilleVectorField_of_image_subset_stableSet {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : F → M} {r : ℝ}
    (hι : MDifferentiableOn 𝓘(ℝ, F) 𝓘(ℝ, E) ι (ball 0 r))
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p)
    (hιX : ∀ z ∈ ball (0 : F) r, ∀ t, 0 ≤ t → hW.flow t (ι z) ∈ ι '' ball 0 r)
    {U : Opens M} (hιU : ι '' ball 0 r ⊆ U) (hpU : p ∈ U)
    {ω' : SmoothTwoForm 𝓘(ℝ, E) U} {X' : (x : U) → TangentSpace 𝓘(ℝ, E) x}
    (hX' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1 (T% X'))
    (hX'ω' : IsLiouvilleVectorField ω'.val X')
    (hX'ι : ∀ x : U, (x : M) ∈ ι '' ball 0 r → X' x = X x) :
    mpullback 𝓘(ℝ, F) 𝓘(ℝ, E)
      (fun z : (⟨ball (0 : F) r, isOpen_ball⟩ : Opens F) ↦
        (⟨ι z, hιU (mem_image_of_mem ι z.property)⟩ : U)) ω'.val = 0 := by
  set B : Opens F := ⟨ball (0 : F) r, isOpen_ball⟩
  set γ₀ : B → U := fun z ↦ ⟨ι z, hιU (mem_image_of_mem ι z.property)⟩
  -- Along the disc, the flow of `X'` is that of `X`.
  have hfl (z : B) {t : ℝ} (ht : 0 < t) :
      (t, γ₀ z) ∈ flowDomain X' ∧ ((flowOf X' t (γ₀ z) : U) : M) = hW.flow t (ι z) := by
    have h := coe_flowOf_opens_eq_of_isMIntegralCurveOn_Ici hX' hιU hX'ι
      (γ := fun s ↦ hW.flow s (ι z)) ((hW.isMIntegralCurve_flow (ι z)).isMIntegralCurveOn _)
      (fun s hs ↦ hιX z z.property s hs) ht.le
    simpa only [Flow.map_zero_apply] using h
  have hdι (z : B) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) (fun z : B ↦ ι z) z :=
    (hι.mdifferentiableAt (isOpen_ball.mem_nhds z.property)).comp z
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
  have hdγ₀ (z : B) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) γ₀ z :=
    Manifold.mdifferentiableAt_subtype_val_comp_iff.1 (hdι z)
  funext y
  refine RoughForm.mpullback_eq_zero_of_tendsto_of_mpullback_eq_exp_smul (p := ⟨p, hpU⟩)
    (γ := fun t ↦ flowOf X' t ∘ γ₀) (ω'.isSmoothForm.of_le (by simp)) ?_ ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (mdifferentiableAt_flowOf_apply hX' (hfl y ht).1).comp y (hdγ₀ y)
  · rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    refine (Flow.mem_stableSet.1 (hιp ⟨y, y.property, rfl⟩)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (hfl y ht).2.symm
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [mpullback_comp_at (hdγ₀ y) (mdifferentiableAt_flowOf_apply hX' (hfl y ht).1)]
    rw [mpullback_apply_congr (η := Real.exp t • ω'.val)
      (IsLiouvilleVectorField.mpullback_flowOf_apply_eq_exp_smul hX' ω'.mdifferentiable hX'ω'
        (hfl y ht).1), mpullback_smul, Pi.smul_apply]
  · intro v
    obtain ⟨C, hC⟩ :=
      hW.exists_eventually_norm_mvfderiv_le_of_range_subset_stableSet hp (hdι y)
      (by rintro _ ⟨z, rfl⟩; exact hιp ⟨z, z.property, rfl⟩) v
    refine ⟨C, ?_⟩
    filter_upwards [hC, eventually_gt_atTop 0] with t hCt ht
    convert hCt using 4
    funext z
    rw [comp_apply, Opens.extChartAt_apply, (hfl z ht).2]

variable {hW} in
/-- **Maps through a local stable disc.** Let `ι` be a local stable disc of `p`, with radius `ρ`
and left inverse `π`, and `g : N → M` differentiable at `y`, with `g z` in the image under `ι` of
the ball of radius `ρ` for every `z` near `y`. Then the differential of `g` at `y` is that of
`π ∘ g` followed by that of `ι` at `π (g y)`. -/
theorem LocalStableDisc.mfderiv_apply_eq_mfderiv_ι_apply {p : M} {A : E →L[ℝ] E}
    (D : hW.LocalStableDisc p A) {g : N → M} {y : N} (hg : MDifferentiableAt I' 𝓘(ℝ, E) g y)
    (h : ∀ᶠ z in 𝓝 y, g z ∈ D.ι '' ball 0 D.ρ) (v : TangentSpace I' y) :
    mfderiv I' 𝓘(ℝ, E) g y v = mfderiv 𝓘(ℝ, A.stableSubspace) 𝓘(ℝ, E) D.ι (D.π (g y))
      (mfderiv I' 𝓘(ℝ, A.stableSubspace) (D.π ∘ g) y v) := by
  have hπg := (D.mdifferentiableAt_π (D.image_ball_subset_source h.self_of_nhds)).comp y hg
  obtain ⟨w, hw, hwy⟩ := h.self_of_nhds
  have heq : g =ᶠ[𝓝 y] D.ι ∘ (D.π ∘ g) := by
    filter_upwards [h] with z ⟨u, hu, huz⟩
    rw [comp_apply, comp_apply, ← huz, D.π_ι hu]
  have hι : MDifferentiableAt 𝓘(ℝ, A.stableSubspace) 𝓘(ℝ, E) D.ι (D.π (g y)) := by
    rw [← hwy, D.π_ι hw]
    exact (D.contMDiffAt_ι w hw).mdifferentiableAt (by simp)
  rw [((hι.hasMFDerivAt.comp y hπg.hasMFDerivAt).congr_of_eventuallyEq heq).mfderiv]
  -- What remains is a `tangentSpaceCast` between `g y` and `ι (π (g y))`, the identity of `E`.
  rfl

/-- **The Liouville field is tangent to discs in the stable set.** Let `(ω, X, f)` be a Weinstein
structure, `p` a nondegenerate critical point of `f`, and `γ : N → M` differentiable at `y` with
injective differential there, where `N` is modelled on a space whose dimension is the Morse index
of `p`. If `γ` maps a neighbourhood `V` of `y` into the stable set of `p`, then `X (γ y)` lies in
the image of the differential of `γ` at `y`. -/
theorem mem_range_mfderiv_of_image_subset_stableSet {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    (hk : Module.finrank ℝ E' = manifoldMorseIndex 𝓘(ℝ, E) f p) {γ : N → M} {y : N}
    (hγ : MDifferentiableAt I' 𝓘(ℝ, E) γ y) (hinj : Injective (mfderiv I' 𝓘(ℝ, E) γ y))
    {V : Set N} (hV : V ∈ 𝓝 y) (hs : γ '' V ⊆ hW.flow.stableSet p) :
    X (γ y) ∈ range (mfderiv I' 𝓘(ℝ, E) γ y) := by
  set A : E →L[ℝ] E := sectionLinearization (F := E) 𝓘(ℝ, E) id X p with hA
  have hS : Module.finrank ℝ A.stableSubspace = Module.finrank ℝ E' :=
    (hW.isGradientLike.finrank_stableSubspace_eq_manifoldMorseIndex hp
      (hW.mdifferentiableAt_field p) rfl).trans hk.symm
  obtain ⟨D⟩ := hW.exists_localStableDisc hp hA
  -- At some time `T`, the orbits of the points `γ z` with `z` near `y`, and those of the points
  -- of the orbit of `γ y` at times near `0`, are on the disc.
  have hy : γ y ∈ hW.flow.stableSet p := hs ⟨y, mem_of_mem_nhds hV, rfl⟩
  obtain ⟨T, h1, h2⟩ := ((D.eventually_eventually_flow_mem_image_ball hγ.continuousAt
    (Filter.mem_of_superset hV fun z hz ↦ hs ⟨z, hz, rfl⟩)).and
    (D.eventually_eventually_flow_mem_image_ball
      (hW.flow.continuous_eval_const _).continuousAt
      (Eventually.of_forall fun t ↦ (Flow.apply_mem_stableSet_iff _ t).2 hy))).exists
  replace h2 : ∀ᶠ t in 𝓝 (0 : ℝ), hW.flow t (hW.flow T (γ y)) ∈ D.ι '' ball 0 D.ρ := by
    filter_upwards [h2] with t ht
    rwa [Flow.apply_comm] at ht
  set ψ := hW.flow T
  have hψ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) ψ :=
    (hW.contMDiff_flow_apply T).mdifferentiable (by simp)
  -- Near `y`, the map `ψ ∘ γ` goes through the disc.
  have hdh := D.mfderiv_apply_eq_mfderiv_ι_apply (g := ψ ∘ γ) ((hψ _).comp y hγ) h1
  -- Near `0`, the orbit `c` of `ψ (γ y)` goes through the disc.
  set c : ℝ → M := fun t ↦ hW.flow t (ψ (γ y))
  have hc0 : c 0 = ψ (γ y) := Flow.map_zero_apply _ _
  have hcX : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X (c 0))) :=
    hW.isMIntegralCurve_flow (ψ (γ y)) 0
  have hdc := D.mfderiv_apply_eq_mfderiv_ι_apply hcX.mdifferentiableAt h2
  rw [hc0] at hdc
  -- The differential of `π ∘ ψ ∘ γ` at `y` is injective, hence bijective by the dimensions.
  have hψinj : Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (γ y)) := hW.injective_mfderiv_flow T (γ y)
  have hcomp (v : TangentSpace I' y) : mfderiv I' 𝓘(ℝ, E) (ψ ∘ γ) y v =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (γ y) (mfderiv I' 𝓘(ℝ, E) γ y v) :=
    mfderiv_comp_apply y (hψ _) hγ v
  set L := mfderiv I' 𝓘(ℝ, A.stableSubspace) (D.π ∘ ψ ∘ γ) y
  have hLinj : Injective L := by
    intro v w hvw
    refine hinj (hψinj ?_)
    rw [← hcomp, ← hcomp, hdh v, hdh w]
    exact congrArg _ hvw
  have : Module.Finite ℝ (TangentSpace 𝓘(ℝ, A.stableSubspace) ((D.π ∘ ψ ∘ γ) y)) :=
    inferInstanceAs (Module.Finite ℝ A.stableSubspace)
  have hLinj' : Injective (L : TangentSpace I' y →ₗ[ℝ]
      TangentSpace 𝓘(ℝ, A.stableSubspace) ((D.π ∘ ψ ∘ γ) y)) := by
    rwa [ContinuousLinearMap.coe_coe]
  have : Module.Finite ℝ (TangentSpace I' y) := Module.Finite.of_injective _ hLinj'
  have hdim : Module.finrank ℝ (TangentSpace I' y) =
      Module.finrank ℝ (TangentSpace 𝓘(ℝ, A.stableSubspace) ((D.π ∘ ψ ∘ γ) y)) :=
    -- The tangent spaces of `N` and of `A.stableSubspace` are `E'` and `A.stableSubspace`.
    hS.symm
  obtain ⟨v, hv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    hdim).1 hLinj'
    (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, A.stableSubspace) (D.π ∘ c) 0 (1 : ℝ))
  -- Then `dψ (dγ v) = dι (L v) = dc 1 = X (ψ (γ y)) = dψ (X (γ y))`.
  refine ⟨v, hψinj ?_⟩
  rw [hW.mfderiv_flow_apply_self, ← hcomp, hdh v]
  have hX1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) c 0 (1 : ℝ) = X (ψ (γ y)) := by
    rw [← Manifold.curveVelocity_apply, ← hc0]
    exact (Manifold.isMIntegralCurve_iff_curveVelocity_eq.1 (hW.isMIntegralCurve_flow _) 0).2
  have hv' : L v = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, A.stableSubspace) (D.π ∘ c) 0 (1 : ℝ) := by
    rwa [ContinuousLinearMap.coe_coe] at hv
  rw [hv']
  exact (hdc (1 : ℝ)).symm.trans hX1

end Bounded

/-- **The Liouville field read through an immersed disc in a stable set.** Let `(ω, X, f)` be a
Weinstein structure, `p` a nondegenerate critical point of `f`, and `ι : F → M` a smooth
immersion of a finite-dimensional real normed space whose dimension is the Morse index of `p`,
with image in the stable set of `p`. Then `X` is the image under the differential of `ι` of a
smooth field `Y` on `F`, which is gradient-like for `f ∘ ι` in the sense that
`d(f ∘ ι)_x (Y x) > 0` wherever `Y x ≠ 0`. -/
theorem exists_contDiff_mfderiv_apply_eq_of_range_subset_stableSet {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsImmersion 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι)
    (hιp : range ι ⊆ hW.flow.stableSet p) :
    ∃ Y : F → F, ContDiff ℝ (⊤ : ℕ∞) Y ∧
      (∀ x, mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x (Y x) = X (ι x)) ∧
      ∀ x, Y x ≠ 0 → 0 < fderiv ℝ (f ∘ ι) x (Y x) := by
  have hιd (x : F) : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι x :=
    hι.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  -- `X` is tangent to `ι`, so Tau Ceti's lifting of tangent fields along immersions applies.
  have htan (x : F) : X (ι x) ∈ range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) ι x) :=
    hW.mem_range_mfderiv_of_image_subset_stableSet hp hk (hιd x)
      (hι.mfderiv_injective (by simp) x) univ_mem ((image_subset_range _ _).trans hιp)
  obtain ⟨Y, ⟨hY, hYX⟩, -⟩ := ContMDiff.existsUnique_vectorField_mfderiv_eq hι.contMDiff
    (m := (⊤ : ℕ∞)) (by simp) (fun x ↦ isDiffImmersionAt_iff.1 (hι.isDiffImmersionAt (by simp) x))
    hW.contMDiff_field htan
  refine ⟨Y, contMDiff_vectorSpace_iff_contDiff.1 hY, hYX, fun x hx ↦ ?_⟩
  have hXx : X (ι x) ≠ 0 := fun h0 ↦
    hx (hι.mfderiv_injective (by simp) x ((hYX x).trans (h0.trans (map_zero _).symm)))
  have hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ) f (ι x) :=
    hW.isGeneralizedMorse.contMDiff.mdifferentiable (by simp) _
  rw [← mvfderiv_eq_fderiv_apply, mvfderiv_comp_apply x hf (hιd x), hYX x]
  exact hW.isGradientLike.mvfderiv_apply_pos_of_ne_zero hXx

/-- **A map fixing a disc in a stable set fixes the Liouville field along it.** Let `(ω, X, f)`
be a Weinstein structure, `p` a nondegenerate critical point of `f`, and `ι : F → M` a smooth
embedding with `finrank ℝ F` the Morse index of `p` and `ι '' ball 0 r ⊆ hW.flow.stableSet p` for
some `1 < r`. Let `Φ : M → M` be differentiable at the points of the disc
`Δ = ι '' closedBall 0 1`, with `Φ x = x` at those points. Then the differential of `Φ` at each
point `x` of `Δ` maps `X x` to itself. -/
theorem mfderiv_apply_eq_of_forall_image_closedBall_eq {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι) {r : ℝ} (hr : 1 < r)
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p) {Φ : M → M}
    (hΦ : ∀ x ∈ ι '' closedBall 0 1, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x)
    (hΦΔ : ∀ x ∈ ι '' closedBall 0 1, Φ x = x) :
    ∀ x ∈ ι '' closedBall 0 1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) Φ x (X x) = X x := by
  rintro _ ⟨z, hz, rfl⟩
  -- `X (ι z)` is tangent to the disc, and `Φ ∘ ι = ι` on the closed ball, which is a set of
  -- unique differentiability at each of its points.
  have hιz : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) ι z :=
    hι.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  obtain ⟨v, hv⟩ := hW.mem_range_mfderiv_of_image_subset_stableSet hp hk hιz
    (hι.isImmersion.mfderiv_injective (by simp) z)
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).trans_lt hr))) hιp
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, F) (closedBall (0 : F) 1) z :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (TauCeti.uniqueDiffOn_closedBall 0 one_pos z hz)
  rw [← hv]
  exact UniqueMDiffWithinAt.mfderiv_apply_eq_of_eqOn_comp hu hz (hΦ _ ⟨z, hz, rfl⟩)
    hιz.hasMFDerivAt.hasMFDerivWithinAt hιz.hasMFDerivAt.hasMFDerivWithinAt
    (fun y hy ↦ hΦΔ _ ⟨y, hy, rfl⟩) v

/-- **The pullback of a field along a map fixing a disc in a stable set.** With the hypotheses of
`mfderiv_apply_eq_of_forall_image_closedBall_eq`, for a diffeomorphism `Φ` of `M`, the pullback
`Φ^* Y'` of every field `Y'` with `Y' = X` at the points of the disc `Δ = ι '' closedBall 0 1`
equals `X` at those points. -/
theorem mpullback_apply_eq_of_forall_image_closedBall_eq {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hk : Module.finrank ℝ F = manifoldMorseIndex 𝓘(ℝ, E) f p) {ι : F → M}
    (hι : Manifold.IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) (⊤ : ℕ∞) ι) {r : ℝ} (hr : 1 < r)
    (hιp : ι '' ball 0 r ⊆ hW.flow.stableSet p) (Φ : M ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M)
    (hΦΔ : ∀ x ∈ ι '' closedBall 0 1, Φ x = x)
    {Y' : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hY' : ∀ x ∈ ι '' closedBall 0 1, Y' x = X x) :
    ∀ x ∈ ι '' closedBall 0 1, VectorField.mpullback 𝓘(ℝ, E) 𝓘(ℝ, E) Φ Y' x = X x := by
  intro x hx
  rw [VectorField.mpullback_apply_eq_iff (Φ.isInvertible_mfderiv (by simp)), hΦΔ x hx, hY' x hx]
  exact hW.mfderiv_apply_eq_of_forall_image_closedBall_eq hp hk hι hr hιp
    (fun y _ ↦ Φ.contMDiff.mdifferentiable (by simp) y) hΦΔ x hx

end IsWeinsteinStructure

section Stein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) (⊤ : ℕ∞) M]
  [T2Space M]
  {ω : SmoothTwoForm 𝓘(ℝ, E) M} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]

/-- **The differential of a Stein function vanishes on `J` of a disc in the stable set.** Let
`(ω, X, f)` be a Weinstein structure that is a Stein structure for `J` on an open set `O`, `p` a
nondegenerate critical point of `f`, and `γ : N → M` differentiable at `y`. If the range of `γ`
lies in the stable set of `p` and `γ y ∈ O`, then `df` vanishes at `γ y` on `J` of the image of
the differential of `γ` at `y`: there `ι_X ω = -df ∘ J`
(`IsSteinStructureOn.apply_eq_neg_mvfderiv_toEndomorphism`), and `ι_X ω` vanishes on that
image (`IsWeinsteinStructure.interior_apply_mfderiv_eq_zero_of_range_subset_stableSet`). -/
theorem IsWeinsteinStructure.mvfderiv_toEndomorphism_mfderiv_eq_zero_of_range_subset_stableSet
    (hW : IsWeinsteinStructure ω X f) {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M}
    {O : Opens M} (hS : IsSteinStructureOn J ω X f O) {p : M}
    (hp : IsManifoldNondegenerateCriticalPoint 𝓘(ℝ, E) f p) {γ : N → M} {y : N}
    (hγ : MDifferentiableAt I' 𝓘(ℝ, E) γ y) (hs : range γ ⊆ hW.flow.stableSet p) (hy : γ y ∈ O)
    (u : TangentSpace I' y) :
    mvfderiv 𝓘(ℝ, E) f (γ y) (J.toEndomorphism (γ y) (mfderiv I' 𝓘(ℝ, E) γ y u)) = 0 := by
  rw [← neg_eq_zero, ← hS.apply_eq_neg_mvfderiv_toEndomorphism hy, ← RoughForm.interior_apply]
  exact hW.interior_apply_mfderiv_eq_zero_of_range_subset_stableSet hp hγ hs u

end Stein

end SymplecticGeometry

end
