/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Related
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Parametric
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import TauCeti.Geometry.Manifold.VectorField.ModelChart
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.Diffeomorph.Prod
import SymplecticGeometry.Topology.VectorBundle.Basic
import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Topology.Algebra.Support
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import TauCeti.Topology.VectorBundle.Coordinates
import SymplecticGeometry.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Time-dependent flows: joint smoothness, uniqueness on intervals, naturality

Let `X` be a `C^n` time-dependent vector field, `1 ≤ n`, on a finite-dimensional boundaryless
manifold `M`, whose suspension on `ℝ × M` is complete. Tau Ceti's
`TauCeti.timeDependentFlowDiffeomorph hc hn hX s t` is the flow of `X` from time `s` to time `t`,
as a `C^n` diffeomorphism of `M`. For a fixed initial time `s`, these diffeomorphisms form a
jointly `C^n` family in `(t, x)`.

For a family `X a` of time-dependent fields indexed by the points of a boundaryless manifold `N`,
jointly `C^n` in `(a, t, x)` and with complete suspensions, the flows are `C^n` in the parameter
`a` as well, and here `M` need only be modelled on a complete normed space. Tau Ceti's
`TauCeti.contMDiffAt_timeDependentFlowOf_param` gives this at every point where the flow is
defined, and Tau Ceti's `TauCeti.contMDiff_timeDependentFlowOf_param` everywhere on a compact `M`;
`TauCeti.contMDiff_timeDependentFlowOf_param_of_complete` replaces compactness by the
completeness of the suspensions.

Tau Ceti proves that solutions of the time-dependent equation are unique on open intervals
(`TauCeti.timeDependentFlowOf_eq_of_hasMFDerivAt`).
`TauCeti.timeDependentFlowOf_eq_of_hasMFDerivWithinAt` is the same statement on any
preconnected set of times, such as a closed interval, with derivatives within that set. Its proof
follows Tau Ceti's: both curves are lifted through their clocks to integral curves of the
suspension, and these agree by Tau Ceti's uniqueness theorem for integral curves on preconnected
sets, `IsMIntegralCurveOn.eqOn_of_isPreconnected`.
The lift of a solution through its clock is
`TauCeti.hasMFDerivWithinAt_prodMk_timeDependentSuspensionField`, at one time, and
`TauCeti.isMIntegralCurveOn_prodMk_timeDependentSuspensionField_iff`, on a set of times, where
the lift is an integral curve exactly when the curve is a solution; and
`TauCeti.contMDiffAt_timeDependentSuspensionField` is the pointwise form of Tau Ceti's
`TauCeti.contMDiff_timeDependentSuspensionField`, whose proof, through
`TauCeti.contMDiff_const_prod_field`, it follows. When the suspension is complete, the curves of
the flow, lifted through their clocks, are integral curves of the suspension for all times
(`TauCeti.isMIntegralCurve_prodMk_timeDependentFlowOf`).

A trajectory that is defined and lies in an open set at all times between `s` and `t` does so
on an open interval around these times
(`TauCeti.exists_Ioo_forall_mem_timeDependentFlowDomain_and_mem`): the times at which it is
defined and in the set form an open set, by Tau Ceti's
`TauCeti.exists_Ioo_of_mem_timeDependentFlowDomain` and the continuity of the trajectory
(`TauCeti.hasMFDerivAt_timeDependentFlowOf`), and Tau Ceti's
`IsOpen.exists_Ioo_subset_of_uIcc_subset` finishes, as in
`TauCeti.exists_Ioo_forall_mem_flowDomain_and_flowOf_mem` for autonomous flows.

Let `Φ : ℝ × M → ℝ` be a differentiable function whose derivative along the suspension `(1, X)`
vanishes on an open set containing the band `|Φ| < δ` over `[a, b]`. Then `Φ` is constant on
`[a, b]` along each lifted flow curve that meets the band at a time of `[a, b]`
(`TauCeti.apply_timeDependentFlowOf_eq_of_abs_lt`): it is locally constant by Tau Ceti's
`IsMIntegralCurveOn.apply_eq_of_mvfderiv_apply_eq_zero` wherever the curve lies in that set, and
connectedness of `[a, b]` finishes. With the intermediate value theorem it follows that the sign
of `Φ` is the same at all times of `[a, b]` along every such curve
(`TauCeti.apply_timeDependentFlowOf_nonpos_iff`).

A time-dependent field on `M × N` that vanishes outside a compact set and has no component along
`N` on a level `M × {y}` induces a field on `M`, to which the inclusion `x ↦ (x, y)` relates it;
by Tau Ceti's `MDifferentiable.apply_timeDependentFlowOf` the inclusion intertwines the two
flows, so the flow keeps the level (`TauCeti.timeDependentFlowOf_snd_eq_of_forall_snd_eq_zero`).

A diffeomorphism `ψ` that carries one time-dependent field to another at every time carries the
suspension of the first to that of the second through `id × ψ`
(`TauCeti.mfderiv_prodMap_id_timeDependentSuspensionField`), so Tau Ceti's naturality of
flows, `Diffeomorph.apply_flowOf` (`TauCeti/Geometry/Manifold/Flow/Diffeomorph.lean`), gives
`Diffeomorph.apply_timeDependentFlowOf`. Tau Ceti's `Diffeomorph.mem_flowDomain_apply_iff`, from
the same file, applied to the diffeomorphism
`(Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ n).prodCongrOfModels ψ` of `ℝ × M` onto
`ℝ × M'`, shows that the flow domains correspond
(`Diffeomorph.mem_timeDependentFlowDomain_apply_iff`).

A `C^(n+1)` curve `γ` that maps a closed interval into the base set of a trivialization `e` of
the tangent bundle is a trajectory, on that interval, of a jointly `C^n` time-dependent field that
vanishes outside a compact set (`Bundle.Trivialization.exists_timeDependentField_eq_curveVelocity`).
More generally, for a `C^(n+1)` family `Γ : N × ℝ → B` of curves whose curve at `a₀` maps the
interval into the base set, one family of fields, jointly `C^n` in the parameter as well, serves
for all parameters near `a₀`
(`Bundle.Trivialization.exists_timeDependentField_param_eq_curveVelocity`); a single curve is a
constant family. The velocities of the curves, read in `e`, are the tangent maps of the curves
applied to the unit vector in time, which are jointly smooth by Tau Ceti's
`ContMDiff.contMDiff_tangentMap_family`. They are multiplied by smooth cutoffs, in parameter and
time and in space, from Tau Ceti's `IsCompact.exists_contMDiff_one_nhds_tsupport_subset`, equal
to `1` near `{a₀} × [a, b]` and near its image, and mapped back by `e.symmL`, which vanishes off
the base set. Since the interval is compact, both cutoffs are `1` on the product of a
neighbourhood of `a₀` with the interval.

For a `C^n` time-dependent field with complete suspension, the differential of the flow map from
time `s` to time `t`, read in the tangent coordinates at fixed points, is invertible wherever
these coordinates are defined, since the flow map is a diffeomorphism and Tau Ceti's
`ContinuousLinearMap.isInvertible_inCoordinates_iff` reads invertibility in coordinates. For a
fixed initial time it is `C^m` in `(t, x)` when `m + 1 ≤ n`, by the joint smoothness of the flow
and `ContMDiffWithinAt.mfderiv_inCoordinates`
(`SymplecticGeometry/Geometry/Manifold/ContMDiff/MFDeriv.lean`).

## Main results

* `TauCeti.contMDiff_timeDependentFlowDiffeomorph`: the map
  `(t, x) ↦ timeDependentFlowDiffeomorph hc hn hX s t x` is `C^n` on `ℝ × M`. It is Tau Ceti's
  `TauCeti.contMDiff_timeDependentFlowOf` restricted to a fixed initial time.
* `TauCeti.contMDiff_timeDependentFlowOf_param_of_complete`: the time-dependent flows of a
  jointly `C^n` family of fields with complete suspensions are `C^n` in the parameter, both times
  and the initial point.
* `TauCeti.contMDiff_timeDependentFlowDiffeomorph_param`: for a fixed initial time, the flow
  diffeomorphisms of such a family are jointly `C^n` in the parameter, the final time and the
  point.
* `TauCeti.hasMFDerivWithinAt_prodMk_timeDependentSuspensionField` and
  `TauCeti.contMDiffAt_timeDependentSuspensionField`: a solution lifted through its clock is an
  integral curve of the suspension, and the suspension of a field `C^n` at a point is `C^n` there.
* `TauCeti.contMDiff_neg_comp_neg_timeDependentField`: the time reversal `(t, x) ↦ -X (-t) x` of
  a jointly `C^n` field is jointly `C^n`, by Tau Ceti's `ContMDiff.smul_totalSpace` with the
  scalar `-1`.
* `TauCeti.isMIntegralCurveOn_prodMk_timeDependentSuspensionField_iff`: a curve solves the
  equation on a set of times if and only if its lift is an integral curve of the suspension there.
* `TauCeti.isMIntegralCurve_prodMk_timeDependentFlowOf`: for a complete suspension, the curves of
  the flow, lifted through their clocks, are integral curves of the suspension.
* `TauCeti.timeDependentFlowOf_eq_of_hasMFDerivWithinAt`: uniqueness of solutions on a
  preconnected set of times.
* `TauCeti.exists_Ioo_forall_mem_timeDependentFlowDomain_and_mem`: a trajectory segment in an
  open set extends, within the set, to an open interval of times.
* `TauCeti.timeDependentFlowOf_snd_eq_of_forall_snd_eq_zero`: a flow tangent to a level
  `M × {y}` of a product keeps it.
* `Diffeomorph.apply_timeDependentFlowOf`: a diffeomorphism relating two time-dependent fields
  conjugates their flows.
* `Diffeomorph.mem_timeDependentFlowDomain_apply_iff`: it maps the domain of one flow onto that of
  the other.
* `TauCeti.isUnit_inCoordinates_mfderiv_timeDependentFlowOf`: the differential of a flow map in
  fixed tangent coordinates is invertible.
* `TauCeti.contMDiffAt_inCoordinates_mfderiv_timeDependentFlowOf`: for a fixed initial time, it
  is `C^m` in the final time and the point, `m + 1 ≤ n`.
* `Bundle.Trivialization.exists_timeDependentField_eq_curveVelocity`: a compactly supported
  time-dependent field whose value along a curve, on a closed interval, is its velocity.
* `Bundle.Trivialization.exists_timeDependentField_param_eq_curveVelocity`: the same for the
  curves of a family near a given parameter, with fields that depend smoothly on the parameter.
-/

public section

open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The suspension of `X` at `(t, x)` is `(1, X t x)`. -/
theorem timeDependentSuspensionField_apply (X : ℝ → (x : M) → TangentSpace I x) (p : ℝ × M) :
    timeDependentSuspensionField X p = ((1 : ℝ), X p.1 p.2) :=
  Prod.ext (timeDependentSuspensionField_fst X p) (timeDependentSuspensionField_snd X p)

/-- The time-dependent flow from a fixed time `s` of a `C^n` time-dependent vector field, `1 ≤ n`,
with complete suspension is jointly `C^n` in the final time and the initial point. -/
theorem contMDiff_timeDependentFlowDiffeomorph [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField (timeDependentSuspensionField X)) (s : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I n
      (fun p : ℝ × M ↦ timeDependentFlowDiffeomorph hc hn hX s p.1 p.2) :=
  (contMDiff_timeDependentFlowOf hc hn hX).comp
    ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd) |>.congr fun p ↦
      timeDependentFlowDiffeomorph_apply hc hn hX s p.1 p.2

/-! ### Families of time-dependent fields -/

section Param

variable {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [CompleteSpace EN]
  [TopologicalSpace HN] {J : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N]
  [T2Space N] [BoundarylessManifold J N]

/-- **The time-dependent flow of a family is smooth in the parameter.** Let `X a` be a family of
time-dependent vector fields on a Hausdorff boundaryless manifold `M` modelled on a complete
normed space, indexed by the points `a` of a Hausdorff boundaryless manifold `N` modelled on a
complete normed space, and jointly `C^n` in `(a, t, x)`, `1 ≤ n`, such that the suspension of
every `X a` is complete. Then `(a, s, t, x) ↦ timeDependentFlowOf (X a) s t x` is `C^n`. -/
theorem contMDiff_timeDependentFlowOf_param_of_complete [CompleteSpace E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] [IsManifold J 1 N] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] [IsManifold J n N] {X : N → ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (J.prod (𝓘(ℝ, ℝ).prod I)) I.tangent n
      (fun z : N × ℝ × M ↦ (⟨z.2.2, X z.1 z.2.1 z.2.2⟩ : TangentBundle I M)))
    (hc : ∀ a, IsCompleteVectorField (timeDependentSuspensionField (X a))) :
    ContMDiff (J.prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I)) I n
      (fun y : N × (ℝ × ℝ) × M ↦ timeDependentFlowOf (X y.1) y.2.1.1 y.2.1.2 y.2.2) := by
  -- By completeness the flow of `X a` is defined at all times, so Tau Ceti's pointwise
  -- statement applies everywhere.
  rintro ⟨a, ⟨s, t⟩, x⟩
  exact contMDiffAt_timeDependentFlowOf_param hn hX
    (mem_timeDependentFlowDomain.2 ((hc a).mem_flowDomain _ _))

/-- **The flow diffeomorphisms of a family are jointly smooth.** For a family `X a` of
time-dependent vector fields as in `TauCeti.contMDiff_timeDependentFlowOf_param_of_complete`,
jointly `C^n` in `(a, t, x)`, `1 ≤ n`, with complete suspensions, and an initial time `s`, the map
`(a, t, x) ↦ timeDependentFlowDiffeomorph … s t x`, the flow of `X a` from `s` to `t` applied
to `x`, is `C^n`. -/
theorem contMDiff_timeDependentFlowDiffeomorph_param [FiniteDimensional ℝ E] [T2Space M]
    [BoundarylessManifold I M] [IsManifold I 1 M] [IsManifold J 1 N] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] [IsManifold J n N] {X : N → ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (J.prod (𝓘(ℝ, ℝ).prod I)) I.tangent n
      (fun z : N × ℝ × M ↦ (⟨z.2.2, X z.1 z.2.1 z.2.2⟩ : TangentBundle I M)))
    (hc : ∀ a, IsCompleteVectorField (timeDependentSuspensionField (X a))) (s : ℝ) :
    ContMDiff (J.prod (𝓘(ℝ, ℝ).prod I)) I n (fun p : N × ℝ × M ↦
      timeDependentFlowDiffeomorph (hc p.1) hn
        (hX.comp (contMDiff_const (c := p.1).prodMk contMDiff_id)) s p.2.1 p.2.2) :=
  (contMDiff_timeDependentFlowOf_param_of_complete hn hX hc).comp
    (contMDiff_fst.prodMk ((contMDiff_const (c := s).prodMk contMDiff_snd.fst).prodMk
      contMDiff_snd.snd)) |>.congr fun _ ↦ timeDependentFlowDiffeomorph_apply ..

end Param

/-! ### The suspension at a point -/

section Suspension

variable {X : ℝ → (x : M) → TangentSpace I x}

/-- **A solution lifted through its clock.** If a curve `c` solves `c' u = X u (c u)` at `u`,
with derivative within `S`, then `r ↦ (r, c r)` has at `u` the velocity of the suspension of `X`
within `S`. -/
theorem hasMFDerivWithinAt_prodMk_timeDependentSuspensionField {c : ℝ → M} {S : Set ℝ} {u : ℝ}
    (h : HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c S u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (c u)))) :
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun r ↦ (r, c r)) S u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (timeDependentSuspensionField X (u, c u))) := by
  rw [timeDependentSuspensionField_apply]
  -- Both derivatives send `r` to `(r, r • X u (c u))`; the clock component on the right is
  -- `r • 1 = r * 1`.
  exact ((hasMFDerivWithinAt_id S u).prodMk h).congr_mfderiv
    (ContinuousLinearMap.ext fun r ↦ Prod.ext (mul_one (M := ℝ) r).symm rfl)

/-- **Solutions on a set are integral curves of the suspension.** A curve `c` solves
`c' u = X u (c u)` at every `u ∈ S`, with derivatives within `S`, if and only if
`r ↦ (r, c r)` is an integral curve on `S` of the suspension of `X`. -/
theorem isMIntegralCurveOn_prodMk_timeDependentSuspensionField_iff {c : ℝ → M} {S : Set ℝ} :
    IsMIntegralCurveOn (fun r ↦ (r, c r)) (timeDependentSuspensionField X) S ↔
      ∀ u ∈ S, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I c S u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (c u))) := by
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦
    hasMFDerivWithinAt_prodMk_timeDependentSuspensionField (h u hu)⟩
  -- The second component of the lift is `c`, and that of the suspension is `X`.
  exact ((hasMFDerivAt_snd (u, c u)).comp_hasMFDerivWithinAt u (h u hu)).congr_mfderiv
    (ContinuousLinearMap.ext fun r : ℝ ↦ congrArg (r • ·) (timeDependentSuspensionField_snd X _))

/-- The suspension of a time-dependent vector field that is jointly `C^n` at a point `p` of
`ℝ × M` is a vector field on `ℝ × M` that is `C^n` at `p`. -/
theorem contMDiffAt_timeDependentSuspensionField [IsManifold I 1 M] {n : ℕ∞ω} {p : ℝ × M}
    (hX : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) p) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : ℝ × M ↦ (⟨p, timeDependentSuspensionField X p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) p := by
  have hs : (fun p : ℝ × M ↦ (⟨p, timeDependentSuspensionField X p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) =
      fun p ↦ ⟨p, ((1 : ℝ), X p.1 p.2)⟩ :=
    funext fun p ↦ congrArg (Bundle.TotalSpace.mk p)
      (timeDependentSuspensionField_apply X p)
  rw [hs]
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := ℝ) (I' := I)
    (M' := M)).contMDiffAt.comp p
      (((contMDiff_tangentBundle_mk_const (1 : ℝ)).comp contMDiff_fst).contMDiffAt.prodMk hX)

/-- **Reversing time preserves joint `C^n` regularity.** If the time-dependent field `X` is jointly
`C^n`, so is its time reversal `(t, x) ↦ -X (-t) x`. -/
theorem contMDiff_neg_comp_neg_timeDependentField [IsManifold I 1 M] {n : ℕ∞ω}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, -X (-p.1) p.2⟩ : TangentBundle I M)) := by
  -- Negating the vector is multiplying it by the constant scalar `-1`.
  simpa only [Function.comp_apply, neg_one_smul] using
    (contMDiff_const (c := (-1 : ℝ))).smul_totalSpace
      (hX.comp ((contDiff_neg.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd))

end Suspension

/-! ### Uniqueness of solutions on preconnected sets of times -/

section Icc

open Set

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ}

/-- **The curves of a complete time-dependent flow, lifted through their clocks.** If the
suspension of a `C¹` time-dependent vector field `X` is complete, then for every initial time `s`
and point `x`, the curve `r ↦ (r, timeDependentFlowOf X s r x)` is an integral curve of the
suspension of `X`, defined for all times. -/
theorem isMIntegralCurve_prodMk_timeDependentFlowOf
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField (timeDependentSuspensionField X)) (s : ℝ) (x : M) :
    IsMIntegralCurve (fun r ↦ (r, timeDependentFlowOf X s r x))
      (timeDependentSuspensionField X) := fun _ ↦
  hasMFDerivWithinAt_univ.1 (hasMFDerivWithinAt_prodMk_timeDependentSuspensionField
    (hasMFDerivAt_timeDependentFlowOf hX
      (mem_timeDependentFlowDomain.2 (hc.mem_flowDomain _ _))).hasMFDerivWithinAt)

/-- **Uniqueness of solutions on a preconnected set of times.** Let `X` be a `C¹` time-dependent
vector field whose suspension is complete. A curve `γ` that solves `γ' u = X u (γ u)` on a
preconnected `S ⊆ ℝ`, with derivatives within `S`, such as one-sided derivatives at the ends of a
closed interval, is the curve of the time-dependent flow through `γ s` at time `s`, for all
`s, t ∈ S`. -/
theorem timeDependentFlowOf_eq_of_hasMFDerivWithinAt
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField (timeDependentSuspensionField X)) {γ : ℝ → M} {S : Set ℝ}
    (hS : IsPreconnected S)
    (hγ : ∀ u ∈ S, HasMFDerivWithinAt 𝓘(ℝ, ℝ) I γ S u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hs : s ∈ S) (ht : t ∈ S) :
    timeDependentFlowOf X s t (γ s) = γ t := by
  -- A solution, lifted through its clock, is an integral curve of the suspension.
  have h₁ : IsMIntegralCurveOn (fun r ↦ (r, γ r)) (timeDependentSuspensionField X) S :=
    isMIntegralCurveOn_prodMk_timeDependentSuspensionField_iff.2 hγ
  have h₂ := (isMIntegralCurve_prodMk_timeDependentFlowOf hX hc s (γ s)).isMIntegralCurveOn S
  have heq := h₂.eqOn_of_isPreconnected h₁ hS hs
    (fun _ _ ↦ (contMDiff_timeDependentSuspensionField hX).contMDiffAt)
    (by simp [timeDependentFlowOf_self]) ht
  exact congrArg Prod.snd heq

end Icc

/-! ### Trajectory segments in open sets -/

section Open

open Set

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {X : ℝ → (x : M) → TangentSpace I x} {s t : ℝ}

/-- **A trajectory segment in an open set lies in a longer one.** If the trajectory of `x` from
time `s` under a jointly `C¹` time-dependent field `X` is defined at time `t` and lies in an
open set `U` at all times between `s` and `t`, then it is defined and lies in `U` at all times of
an open interval containing those times. This is the
time-dependent analogue of `TauCeti.exists_Ioo_forall_mem_flowDomain_and_flowOf_mem`. -/
theorem exists_Ioo_forall_mem_timeDependentFlowDomain_and_mem
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {U : Set M} (hU : IsOpen U) {x : M} (hdom : ((s, t), x) ∈ timeDependentFlowDomain X)
    (hxU : ∀ u ∈ uIcc s t, timeDependentFlowOf X s u x ∈ U) :
    ∃ a b, uIcc s t ⊆ Ioo a b ∧ ∀ u ∈ Ioo a b,
      ((s, u), x) ∈ timeDependentFlowDomain X ∧ timeDependentFlowOf X s u x ∈ U := by
  have hO : IsOpen {u | ((s, u), x) ∈ timeDependentFlowDomain X ∧
      timeDependentFlowOf X s u x ∈ U} := by
    refine isOpen_iff_mem_nhds.2 fun u hu ↦ ?_
    obtain ⟨a, b, -, hub, hab⟩ := exists_Ioo_of_mem_timeDependentFlowDomain hu.1
    filter_upwards [Ioo_mem_nhds hub.1 hub.2,
      (hasMFDerivAt_timeDependentFlowOf hX hu.1).continuousAt.preimage_mem_nhds
        (hU.mem_nhds hu.2)] with w hw hwU
    exact ⟨hab w hw, hwU⟩
  exact hO.exists_Ioo_subset_of_uIcc_subset fun u hu ↦
    ⟨uIcc_subset_setOf_mem_timeDependentFlowDomain hdom hu, hxU u hu⟩

end Open

/-! ### Functions conserved along the flow near a band -/

section Conservation

open Set Topology

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {X : ℝ → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  (hc : IsCompleteVectorField (timeDependentSuspensionField X))
  {Φ : ℝ × M → ℝ} (hΦ : MDifferentiable (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) Φ) {U : Set (ℝ × M)}
  (hU : IsOpen U)
  (hΦU : ∀ p ∈ U, mvfderiv (𝓘(ℝ, ℝ).prod I) Φ p (timeDependentSuspensionField X p) = 0)
  {a b δ : ℝ} (hδU : ∀ p : ℝ × M, p.1 ∈ Icc a b → |Φ p| < δ → p ∈ U)
include hX hc hΦ hU hΦU hδU

/-- **Conservation in a band.** Let `X` be a `C¹` time-dependent vector field with complete
suspension, and `Φ : ℝ × M → ℝ` a differentiable function whose derivative along the suspension
`(1, X)` vanishes on an open set `U` containing the band `{(t, x) | t ∈ [a, b], |Φ (t, x)| < δ}`.
If the curve `t ↦ (t, timeDependentFlowOf X r t x)` meets the band at a time `s ∈ [a, b]`, then
`Φ` takes the same value along it at every time of `[a, b]`. -/
theorem apply_timeDependentFlowOf_eq_of_abs_lt (r : ℝ) (x : M) {s t : ℝ} (hs : s ∈ Icc a b)
    (ht : t ∈ Icc a b) (hsδ : |Φ (s, timeDependentFlowOf X r s x)| < δ) :
    Φ (t, timeDependentFlowOf X r t x) = Φ (s, timeDependentFlowOf X r s x) := by
  set γ : ℝ → ℝ × M := fun τ ↦ (τ, timeDependentFlowOf X r τ x)
  have hγ := isMIntegralCurve_prodMk_timeDependentFlowOf hX hc r x
  -- `Φ ∘ γ` is locally constant at the times where `γ` lies in `U`.
  have hloc (τ : ℝ) (hτ : γ τ ∈ U) : ∀ᶠ w in 𝓝 τ, Φ (γ w) = Φ (γ τ) := by
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hU.preimage hγ.continuous) τ hτ
    filter_upwards [Metric.ball_mem_nhds τ hε] with w hw
    exact (hγ.isMIntegralCurveOn _).apply_eq_of_mvfderiv_apply_eq_zero
      (convex_ball τ ε).isPreconnected (fun _ _ ↦ hΦ _)
      (fun _ hu ↦ hΦU _ (hball hu)) (Metric.mem_ball_self hε) hw
  -- At a time of `[a, b]` where `Φ ∘ γ` takes its value at `s`, `γ` lies in the band.
  have hU' (v : ℝ) (hv : v ∈ Icc a b) (hgv : Φ (γ v) = Φ (γ s)) : γ v ∈ U :=
    hδU _ hv (hgv ▸ hsδ)
  -- So the times where `Φ ∘ γ` is locally equal to its value at `s` are open and closed in
  -- `[a, b]`.
  have hsub : Icc a b ⊆ {v | ∀ᶠ w in 𝓝 v, Φ (γ w) = Φ (γ s)} := by
    refine isPreconnected_Icc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨s, hs, hloc s (hU' s hs rfl)⟩ ?_
    rintro v ⟨hv, hvab⟩
    have hgv : Φ (γ v) = Φ (γ s) :=
      closure_minimal (t := {w | Φ (γ w) = Φ (γ s)})
        (fun _ hw ↦ Filter.Eventually.self_of_nhds hw)
        (isClosed_eq (hΦ.continuous.comp hγ.continuous) continuous_const) hv
    exact (hloc v (hU' v hvab hgv)).mono fun w hw ↦ Eq.trans hw hgv
  exact (hsub ht).self_of_nhds

/-- **A function conserved in a band keeps its sign along the flow.** Under the hypotheses of
`TauCeti.apply_timeDependentFlowOf_eq_of_abs_lt`, with `0 < δ`, the function `Φ` is
nonpositive along the curve `t ↦ (t, timeDependentFlowOf X r t x)` at one time of `[a, b]` if and
only if it is at any other: such a curve can reach the level `{Φ = 0}` only by staying on it. -/
theorem apply_timeDependentFlowOf_nonpos_iff (hδ : 0 < δ) (r : ℝ) (x : M) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    Φ (s, timeDependentFlowOf X r s x) ≤ 0 ↔ Φ (t, timeDependentFlowOf X r t x) ≤ 0 := by
  set g : ℝ → ℝ := fun τ ↦ Φ (τ, timeDependentFlowOf X r τ x)
  have hg : Continuous g :=
    hΦ.continuous.comp (isMIntegralCurve_prodMk_timeDependentFlowOf hX hc r x).continuous
  by_contra hne
  -- Otherwise `g` vanishes between `s` and `t`, and is then constant on `[a, b]`.
  have h0 : (0 : ℝ) ∈ uIcc (g s) (g t) := by
    rw [mem_uIcc]
    rcases le_or_gt (g s) 0 with h | h
    · exact Or.inl ⟨h, (lt_of_not_ge fun h' ↦ hne ⟨fun _ ↦ h', fun _ ↦ h⟩).le⟩
    · exact Or.inr ⟨not_lt.1 fun h' ↦ hne ⟨fun h'' ↦ absurd h'' (not_le.2 h),
        fun h'' ↦ absurd h'' (not_le.2 h')⟩, h.le⟩
  obtain ⟨u, hu, hgu⟩ := intermediate_value_uIcc hg.continuousOn h0
  have hua : u ∈ Icc a b := uIcc_subset_Icc hs ht hu
  have hgu' : |g u| < δ := by rw [hgu, abs_zero]; exact hδ
  exact hne (by
    rw [apply_timeDependentFlowOf_eq_of_abs_lt hX hc hΦ hU hΦU hδU r x hua hs hgu',
      apply_timeDependentFlowOf_eq_of_abs_lt hX hc hΦ hU hΦU hδU r x hua ht hgu'])

end Conservation

/-! ### Flows that keep a level of a product -/

section Level

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [CompleteSpace E] [T2Space M] [T2Space N] [IsManifold I 1 M] [IsManifold J 1 N]
  [BoundarylessManifold I M] [BoundarylessManifold J N]

/-- **A flow tangent to a level of a product keeps it.** Let `X` be a `C¹` time-dependent vector
field on `M × N` that vanishes, at every time, outside a fixed compact set. If at every time `X`
has no component along `N` at the points of the level `M × {y}`, then the time-dependent flow of
`X` between any two times keeps `M × {y}`. -/
theorem timeDependentFlowOf_snd_eq_of_forall_snd_eq_zero
    {X : ℝ → (p : M × N) → TangentSpace (I.prod J) p}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod J)) (I.prod J).tangent 1
      (fun p : ℝ × (M × N) ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle (I.prod J) (M × N))))
    {K : Set (M × N)} (hK : IsCompact K) (hXK : ∀ u, ∀ p ∉ K, X u p = 0) {y : N}
    (hy : ∀ u x, (X u (x, y)).2 = 0) (s t : ℝ) (x : M) :
    (timeDependentFlowOf X s t (x, y)).2 = y := by
  -- The field on `M` that `X` induces on the level `M × {y}`.
  set Z : ℝ → (x : M) → TangentSpace I x := fun u x ↦ (X u (x, y)).1
  have hZ : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, Z p.1 p.2⟩ : TangentBundle I M)) :=
    contMDiff_fst.comp ((contMDiff_equivTangentBundleProd (I := I) (M := M) (I' := J)
      (M' := N)).comp (hX.comp (contMDiff_fst.prodMk (contMDiff_snd.prodMk contMDiff_const))))
  have hcZ : IsCompleteVectorField (timeDependentSuspensionField Z) :=
    isCompleteVectorField_timeDependentSuspensionField hZ (hK.image continuous_fst)
      fun u x hx ↦ by
        simp only [Z, hXK u (x, y) fun h ↦ hx ⟨_, h, rfl⟩]
        exact Prod.fst_zero
  -- `x ↦ (x, y)` carries `Z` to `X`, so it intertwines their flows.
  have h := MDifferentiable.apply_timeDependentFlowOf (f := fun x : M ↦ (x, y))
    (mdifferentiable_id.prodMk mdifferentiable_const) hZ hX
    (fun u x ↦ by rw [mfderiv_prod_left]; exact Prod.ext rfl (hy u x).symm)
    (mem_timeDependentFlowDomain.2 (hcZ.mem_flowDomain _ _)) (s := s) (t := t) (x := x)
  rw [← h]

end Level

/-! ### The differential of the flow in fixed tangent charts -/

section Coordinates

variable [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  {X : ℝ → (x : M) → TangentSpace I x}
  (hc : IsCompleteVectorField (timeDependentSuspensionField X)) {n : ℕ∞} (hn : 1 ≤ n)
  [IsManifold I n M]
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hc hn hX

/-- For a `C^n` time-dependent vector field, `1 ≤ n`, with complete suspension, the differential at
`x` of the flow map from time `s` to time `t`, read in the tangent coordinates at `p` and at `q`, is
invertible whenever the chart at `p` contains `x` and the chart at `q` contains its image. -/
theorem isUnit_inCoordinates_mfderiv_timeDependentFlowOf {p q x : M} {s t : ℝ}
    (hx : x ∈ (chartAt H p).source) (hq : timeDependentFlowOf X s t x ∈ (chartAt H q).source) :
    IsUnit (ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) p x q
      (timeDependentFlowOf X s t x) (mfderiv I I (timeDependentFlowOf X s t) x)) := by
  rw [← ContinuousLinearMap.isInvertible_iff_isUnit,
    ContinuousLinearMap.isInvertible_inCoordinates_iff hx hq,
    ← coe_timeDependentFlowMFDerivEquiv hc hn hX s t x]
  exact ⟨_, rfl⟩

/-- For a `C^n` time-dependent vector field with complete suspension and `m + 1 ≤ n`, the
differential of the flow map from a fixed time `s` to the time `t`, at the point `x`, read in the
tangent coordinates at a point `p` whose chart contains `x₀` and at the image of `x₀` at time
`t₀`, is a `C^m` function of `(t, x)` at `(t₀, x₀)`. -/
theorem contMDiffAt_inCoordinates_mfderiv_timeDependentFlowOf {m : ℕ∞} (hmn : m + 1 ≤ n)
    (s : ℝ) {p x₀ : M} {t₀ : ℝ} (hx₀ : x₀ ∈ (chartAt H p).source) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, E →L[ℝ] E) m (fun z : ℝ × M ↦
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E (TangentSpace I) p z.2
        (timeDependentFlowOf X s t₀ x₀) (timeDependentFlowOf X s z.1 z.2)
        (mfderiv I I (timeDependentFlowOf X s z.1) z.2)) (t₀, x₀) := by
  have hmn' : ((m : ℕ∞ω) + 1) ≤ n := by exact_mod_cast hmn
  have : IsManifold I ((m : ℕ∞ω) + 1) M := .of_le hmn'
  have hf : ContMDiff ((𝓘(ℝ, ℝ).prod I).prod I) I n
      (Function.uncurry fun (z : ℝ × M) ↦ timeDependentFlowOf X s z.1) :=
    (contMDiff_timeDependentFlowOf hc hn hX).comp
      ((contMDiff_const.prodMk (contMDiff_fst.comp contMDiff_fst)).prodMk contMDiff_snd)
  have h := ContMDiffWithinAt.mfderiv_inCoordinates (f := fun z : ℝ × M ↦
      timeDependentFlowOf X s z.1) (g := Prod.snd) (t := Set.univ) (x₀ := (t₀, x₀))
    hf.contMDiffAt.contMDiffWithinAt contMDiffAt_snd.contMDiffWithinAt (Set.mem_univ _) hmn' hx₀
  rwa [contMDiffWithinAt_univ] at h

end Coordinates

end TauCeti

/-! ### Naturality under diffeomorphisms -/

namespace Diffeomorph

open TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {n : ℕ∞ω} {X : ℝ → (x : M) → TangentSpace I x} {Y : ℝ → (y : M') → TangentSpace I' y}

/-- If a differentiable map `ψ` carries the time-dependent vector field `X` to `Y` at every time,
then `id × ψ` carries the suspension of `X` on `ℝ × M` to that of `Y` on `ℝ × M'`. -/
theorem _root_.TauCeti.mfderiv_prodMap_id_timeDependentSuspensionField {ψ : M → M'}
    (hψ : MDifferentiable I I' ψ) (hXY : ∀ t x, mfderiv I I' ψ x (X t x) = Y t (ψ x))
    (p : ℝ × M) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I') (Prod.map id ψ) p
      (timeDependentSuspensionField X p) = timeDependentSuspensionField Y (Prod.map id ψ p) := by
  obtain ⟨u, y⟩ := p
  have h := Manifold.mfderiv_prodMap_apply (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) (p := (u, y))
    mdifferentiableAt_id (hψ y) ((1 : ℝ), X u y)
  rw [Manifold.tangentSpaceProdEquiv_symm_apply, Manifold.tangentSpaceProdEquiv_symm_apply,
    mfderiv_id, hXY] at h
  exact (congrArg _ (timeDependentSuspensionField_apply X (u, y))).trans
    (h.trans (timeDependentSuspensionField_apply Y (u, ψ y)).symm)

/-- A diffeomorphism `ψ` that carries the time-dependent vector field `X` to `Y` at every time
carries the domain of the time-dependent flow of `X` onto that of `Y`: the flow of `Y` from `s`
to `t` is defined at `ψ x` exactly when the flow of `X` from `s` to `t` is defined at `x`. -/
theorem mem_timeDependentFlowDomain_apply_iff (ψ : M ≃ₘ^n⟮I, I'⟯ M') (hn : n ≠ 0)
    (hXY : ∀ t x, mfderiv I I' ψ x (X t x) = Y t (ψ x)) {s t : ℝ} {x : M} :
    ((s, t), ψ x) ∈ timeDependentFlowDomain Y ↔ ((s, t), x) ∈ timeDependentFlowDomain X := by
  -- The diffeomorphism `id × ψ` relates the suspensions, whose flow domains give the
  -- time-dependent ones.
  have h := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ n).prodCongrOfModels ψ).mem_flowDomain_apply_iff hn
    (t := t - s) (x := (s, x)) (by
      rw [coe_prodCongrOfModels, coe_refl]
      exact mfderiv_prodMap_id_timeDependentSuspensionField (ψ.mdifferentiable hn) hXY)
  rw [coe_prodCongrOfModels, coe_refl, Prod.map_apply, id_eq] at h
  rw [mem_timeDependentFlowDomain, mem_timeDependentFlowDomain, h]

variable [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M']

/-- **Naturality of time-dependent flows.** A diffeomorphism `ψ` that carries the time-dependent
vector field `X` to a `C¹` time-dependent field `Y` at every time conjugates their flows:
`ψ (φˣ_{s, t} x) = φʸ_{s, t} (ψ x)`. Outside the flow domains both sides are the junk value
`ψ x`. -/
theorem apply_timeDependentFlowOf (ψ : M ≃ₘ^n⟮I, I'⟯ M') (hn : n ≠ 0)
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : ℝ × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')))
    (hXY : ∀ t x, mfderiv I I' ψ x (X t x) = Y t (ψ x)) (s t : ℝ) (x : M) :
    ψ (timeDependentFlowOf X s t x) = timeDependentFlowOf Y s t (ψ x) := by
  -- The diffeomorphism `id × ψ` of the extended phase spaces carries one suspension to the other.
  -- The time-dependent flows are read off the flows of the suspensions.
  have h := ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ n).prodCongrOfModels ψ).apply_flowOf hn
    (contMDiff_timeDependentSuspensionField hY) (by
      rw [coe_prodCongrOfModels, coe_refl]
      exact mfderiv_prodMap_id_timeDependentSuspensionField (ψ.mdifferentiable hn) hXY)
    (t - s) (s, x)
  rw [coe_prodCongrOfModels, coe_refl] at h
  rw [timeDependentFlowOf_def, timeDependentFlowOf_def]
  simpa using congrArg Prod.snd h

end Diffeomorph

namespace Bundle.Trivialization

open Function Set Filter TauCeti TauCeti.Manifold
open scoped Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B] [T2Space B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [T2Space N]

/-- **A compactly supported field through the velocities of a family of curves.** Let
`Γ : N × ℝ → B` be a `C^(n+1)` family of curves in `B`, with parameters in a
finite-dimensional Hausdorff manifold `N`, whose curve at `a₀` maps `Set.Icc a b` into the base
set of a trivialization `e` of the tangent bundle of `B`. There are a neighbourhood `U` of `a₀`
and a family `V c` of time-dependent vector fields on `B`, jointly `C^n` in parameter, time
and point, vanishing outside one compact set `K`, such that for `c ∈ U` and `u ∈ Set.Icc a b`
the value of `V c u` at `Γ (c, u)` is the velocity at `u` of the curve `r ↦ Γ (c, r)`. -/
theorem exists_timeDependentField_param_eq_curveVelocity {n : ℕ∞} {Γ : N × ℝ → B}
    (e : Trivialization F (π F (TangentSpace J))) [MemTrivializationAtlas e]
    (hΓ : ContMDiff (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ) {a₀ : N} {a b : ℝ}
    (hΓe : MapsTo (fun u ↦ Γ (a₀, u)) (Icc a b) e.baseSet) :
    ∃ U ∈ 𝓝 a₀, ∃ (V : N → ℝ → Π y : B, TangentSpace J y) (K : Set B), IsCompact K ∧
      ContMDiff (IN.prod (𝓘(ℝ, ℝ).prod J)) J.tangent n
        (fun p : N × ℝ × B ↦ (⟨p.2.2, V p.1 p.2.1 p.2.2⟩ : TangentBundle J B)) ∧
      (∀ c u, ∀ y ∉ K, V c u y = 0) ∧
      ∀ c ∈ U, ∀ u ∈ Icc a b, V c u (Γ (c, u)) = curveVelocity J (fun r ↦ Γ (c, r)) u := by
  have hC : IsCompact ({a₀} ×ˢ Icc a b) := isCompact_singleton.prod isCompact_Icc
  have hCO : {a₀} ×ˢ Icc a b ⊆ Γ ⁻¹' e.baseSet := by
    rintro ⟨c, u⟩ ⟨hc, hu⟩
    obtain rfl : c = a₀ := mem_singleton_iff.1 hc
    exact hΓe hu
  -- Cut-offs in the parameters and time, and in space.
  obtain ⟨χ, hχ, hχ1, -, hχO, -⟩ := hC.exists_contMDiff_one_nhds_tsupport_subset
    (IN.prod 𝓘(ℝ, ℝ)) (e.open_baseSet.preimage hΓ.continuous) hCO
  obtain ⟨ψ, hψ, hψ1, hψc, hψU, -⟩ := (hC.image hΓ.continuous
    ).exists_contMDiff_one_nhds_tsupport_subset J e.open_baseSet (image_subset_iff.2 hCO)
  -- Both are `1` on a tube around `{a₀} × Icc a b`.
  obtain ⟨U, hU, T, hT, hUT⟩ := mem_prod_iff.1 (by
    rw [← isCompact_singleton.nhdsSet_prod_eq isCompact_Icc]
    exact hχ1.and ((hΓ.continuous.tendsto_nhdsSet (mapsTo_image Γ _)).eventually hψ1) :
      {p : N × ℝ | χ p = 1 ∧ ψ (Γ p) = 1} ∈ 𝓝ˢ {a₀} ×ˢ 𝓝ˢ (Icc a b))
  -- The velocities of the curves of the family, as a map to the tangent bundle.
  have hvel : ContMDiff (IN.prod 𝓘(ℝ, ℝ)) J.tangent n
      (fun p : N × ℝ ↦ (⟨Γ p, curveVelocity J (fun r ↦ Γ (p.1, r)) p.2⟩ : TangentBundle J B)) :=
    (ContMDiff.contMDiff_tangentMap_family (f := fun c r ↦ Γ (c, r)) hΓ le_rfl).comp
      (contMDiff_fst.prodMk ((contMDiff_tangentBundle_mk_const (1 : ℝ)).comp contMDiff_snd))
      |>.congr fun p ↦ by simp [tangentMap, curveVelocity_apply]
  -- The velocities read in `e`, cut off in the parameter and time.
  let v : N × ℝ → F := fun p ↦ (e ⟨Γ p, curveVelocity J (fun r ↦ Γ (p.1, r)) p.2⟩).2
  have hv {p : N × ℝ} (hp : Γ p ∈ e.baseSet) :
      ContMDiffAt (IN.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) n v p :=
    ((e.contMDiffAt_iff (e.mem_source.2 hp)).1 (hvel p)).2
  let w : N × ℝ → F := fun p ↦ χ p • v p
  have hw : ContMDiff (IN.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, F) n w :=
    ContMDiffOn.contMDiff_smul_of_tsupport_subset (fun p hp ↦ (hv hp).contMDiffWithinAt)
      (e.open_baseSet.preimage hΓ.continuous)
      (hχ.of_le (by exact_mod_cast le_top)).contMDiffOn hχO
  -- The field read in `e` as `ψ y • w (c, u)`, which `ψ` cuts off in space.
  let V : N → ℝ → Π y : B, TangentSpace J y := fun c u y ↦ e.symmL ℝ y (ψ y • w (c, u))
  have hV0 {c : N} {u : ℝ} {y : B} (hy : y ∉ tsupport ψ) : V c u y = 0 := by
    simp only [V, image_eq_zero_of_notMem_tsupport hy, zero_smul, map_zero]
  refine ⟨U, nhdsSet_singleton (x := a₀) ▸ hU, V, tsupport ψ, hψc, ?_, fun c u y hy ↦ hV0 hy,
    fun c hc u hu ↦ ?_⟩
  · rintro ⟨c₀, u₀, y₀⟩
    by_cases hy₀ : y₀ ∈ e.baseSet
    · have hsm : ContMDiffAt (IN.prod (𝓘(ℝ, ℝ).prod J)) 𝓘(ℝ, F) n
          (fun p : N × ℝ × B ↦ (e (⟨p.2.2, V p.1 p.2.1 p.2.2⟩ : TangentBundle J B)).2)
          (c₀, u₀, y₀) := by
        refine ((((hψ.of_le (by exact_mod_cast le_top)) y₀).comp (c₀, u₀, y₀)
          contMDiffAt_snd.snd).smul ((hw (c₀, u₀)).comp (c₀, u₀, y₀)
          (contMDiffAt_fst.prodMk contMDiffAt_snd.fst))).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_snd.snd.continuousAt (x := (c₀, u₀, y₀))).preimage_mem_nhds
          (e.open_baseSet.mem_nhds hy₀)] with p hp
        simp only [V, e.symmL_apply hp, e.apply_mk_symm hp, Pi.smul_apply', comp_apply]
      exact (e.contMDiffAt_iff (e.mem_source.2 hy₀)).2 ⟨contMDiffAt_snd.snd, hsm⟩
    · -- Off the base set, `ψ` vanishes nearby and so does the field.
      have hy : y₀ ∉ tsupport ψ := fun h ↦ hy₀ (hψU h)
      refine (((contMDiff_zeroSection _ _).contMDiffAt).comp (c₀, u₀, y₀)
        contMDiffAt_snd.snd).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.snd.continuousAt (x := (c₀, u₀, y₀))).preimage_mem_nhds
        ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hy)] with p hp
      simp [zeroSection_def, hV0 hp]
  · obtain ⟨hχ1, hψ1⟩ := hUT (mk_mem_prod hc (subset_of_mem_nhdsSet hT hu))
    have hb : Γ (c, u) ∈ e.baseSet :=
      hχO (TauCeti.preimage_one_subset_tsupport χ hχ1)
    simp only [V, w, v, hψ1, hχ1, one_smul, e.symmL_apply hb]
    exact e.symm_apply_apply_mk hb _

/-- **A compactly supported field through the velocities of a curve.** Let `γ` be a `C^(n+1)`
curve in `B` that maps `Set.Icc a b` into the base set of a trivialization `e` of the tangent
bundle of `B`. There is a time-dependent vector field `V` on `B`, jointly `C^n` in time and point,
that vanishes outside a compact set `K` at all times and whose value at `γ u` at time `u` is the
velocity of `γ` at `u`, for every `u ∈ Set.Icc a b`. -/
theorem exists_timeDependentField_eq_curveVelocity {n : ℕ∞} {γ : ℝ → B}
    (e : Trivialization F (π F (TangentSpace J))) [MemTrivializationAtlas e]
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {a b : ℝ} (hγe : MapsTo γ (Icc a b) e.baseSet) :
    ∃ (V : ℝ → Π y : B, TangentSpace J y) (K : Set B), IsCompact K ∧
      ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
        (fun p : ℝ × B ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle J B)) ∧
      (∀ u, ∀ y ∉ K, V u y = 0) ∧ ∀ u ∈ Icc a b, V u (γ u) = curveVelocity J γ u := by
  -- The constant family of curves `(c, u) ↦ γ u`, with parameters in `ℝ`.
  obtain ⟨U, hU, V, K, hK, hV, hV0, hVγ⟩ := e.exists_timeDependentField_param_eq_curveVelocity
    (IN := 𝓘(ℝ, ℝ)) (Γ := fun p : ℝ × ℝ ↦ γ p.2) (hγ.comp contMDiff_snd) (a₀ := 0) hγe
  exact ⟨V 0, K, hK, hV.comp (contMDiff_const.prodMk contMDiff_id), hV0 0,
    hVγ 0 (mem_of_mem_nhds hU)⟩

end Bundle.Trivialization

end
