/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Basic
public import SymplecticGeometry.Geometry.Manifold.ContMDiff.Curve
public import SymplecticGeometry.Topology.FiberBundle.Basic
public import Mathlib.Dynamics.Flow
public import TauCeti.Geometry.Diffeomorphism.Group
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import SymplecticGeometry.Topology.Connected.Clopen
import SymplecticGeometry.Geometry.Manifold.Flow.TimeDependent
import SymplecticGeometry.Algebra.Order.Monoid.NatCast
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Curve

/-!
# Parallel transport as a flow, as a diffeomorphism, in families of curves and in trivializations

Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of
finite-dimensional boundaryless Hausdorff manifolds, and `γ` a `C^(n+1)` curve in `B`.

If a jointly `C^n` time-dependent vector field `V` on `B`, vanishing outside a compact set, has
the velocity of `γ` as its value along `γ` at the times between `s` and `t`, then parallel
transport along `γ` from `s` to `t` is, on the fibre over `γ s`, the time-dependent flow of the
horizontal lift of `V` from `s` to `t`
(`TauCeti.IsEhresmannConnection.parallelTransport_eq_timeDependentFlowOf`): the trajectories of
that flow are horizontal lifts of `γ`
(`TauCeti.IsEhresmannConnection.isHorizontalMap_timeDependentFlowOf_horizontalLiftField`), and
transport follows every such lift (`TauCeti.IsEhresmannConnection.parallelTransport_eq`).

Such a field exists for times in a closed interval that `γ` maps into the base set of one
trivialization of the tangent bundle of `B`
(`Bundle.Trivialization.exists_timeDependentField_eq_curveVelocity`), and its flow is then a
`C^n` diffeomorphism of `P` (Tau Ceti's `TauCeti.timeDependentFlowDiffeomorph`). Transport from
`s` to `t` is the composition of the transports over the pieces of a subdivision of the interval
between them (`TauCeti.IsEhresmannConnection.parallelTransport_parallelTransport`), so it is the
restriction to the fibre over `γ s` of a composition of such diffeomorphisms
(`TauCeti.IsEhresmannConnection.exists_diffeomorph_eqOn_parallelTransport`). Rather than choosing
the subdivision, the proof applies `Continuous.induction₂_of_mapsTo_nhds`, a form of Mathlib's
`PreconnectedSpace.induction₂'`, to the relation between two times that some diffeomorphism of
`P` agrees with transport between them on the fibre: it is transitive, and holds between any two
times of an interval that `γ` maps into the base set of one trivialization.

For a `C^(n+1)` family `Γ : N × ℝ → B` of curves, with parameters in a finite-dimensional
boundaryless Hausdorff manifold `N`, transport along the curves `u ↦ Γ (a, u)` is, for `a` near a
given `a₀`, the restriction to the fibres of one `C^n` map `N × P → P`
(`TauCeti.IsEhresmannConnection.exists_contMDiff_parallelTransport_param`). The proof is the one
above with parameters. Near `a₀` and between two times of an interval that the curve at `a₀` maps
into the base set of one trivialization, transport is the flow of the lift of a family of fields
that depends smoothly on the parameter
(`Bundle.Trivialization.exists_timeDependentField_param_eq_curveVelocity`), and such flows are
jointly `C^n` in the parameter and the point (`TauCeti.contMDiff_timeDependentFlowOf_param`). The
relation to which `Continuous.induction₂_of_mapsTo_nhds` is applied now also carries a
neighbourhood of `a₀`, and its transitivity composes the maps on the intersection of the
neighbourhoods. The statement is local in the parameter, so no smooth maps need to be glued.
For a family that is `C^(n+1)` only on `U ×ˢ univ`, for an open set `U` of `N`, the same holds
with a map that is `C^n` on `U ×ˢ univ`
(`TauCeti.IsEhresmannConnection.exists_contMDiffOn_parallelTransport_param`): apply the result
above with the open set `U` as the manifold of parameters, and read the map on `N × P` with
`ContMDiff.contMDiffOn_opens_prod_of_eq`. Hence transport is `C^n` as a function of the pair
`(a, x)` on the set of pairs with `a ∈ U` and `f x = Γ (a, s)`
(`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_param`). Transport from `s` to `t`
along `u ↦ Γ (a, u)` is transport from `0` to `1` along `u ↦ Γ (a, s + (t - s) * u)`
(`TauCeti.IsEhresmannConnection.parallelTransport_comp`), a family of curves with parameters
`(a, s, t)`, so for a family that is `C^(n+1)` on `U ×ˢ univ` transport is also `C^n` in the
initial and final times `s` and `t`
(`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_param_times`). Fixing `s`, or
taking a single curve and fixing `t`, gives
`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_param_endTime` and
`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_startTime`.

A flow `φ : Flow ℝ B` that is jointly `C^(n+1)` in the time and the point lifts to `P`: for each
time `T`, sending `x` to its transport along the trajectory `u ↦ φ u (f x)` from `0` to `T` is a
`C^n` diffeomorphism of `P` (`TauCeti.IsEhresmannConnection.flowLiftDiffeomorph`) that covers
`φ T`. The trajectory through the image of `x` is that of `f x` shifted in time, so by
`TauCeti.IsEhresmannConnection.parallelTransport_comp` and
`TauCeti.IsEhresmannConnection.parallelTransport_parallelTransport` the lifts satisfy the group
law of a flow (`TauCeti.IsEhresmannConnection.parallelTransport_flow_add`), and the lift at `-T`
is the inverse of the lift at `T`. Both are smooth because transport along curves
`u ↦ Γ (f x, u)` of a smooth family that passes through `f x` at the starting time is smooth in
`x` (`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_basePoint`), which is
`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_param` composed with `x ↦ (f x, x)`.

For trivializations `e e' : Bundle.Trivialization Z f` with fibre `Z`, transport is read in the
model fibre as `TauCeti.IsEhresmannConnection.parallelTransportIn`: a point `v` goes to the
second coordinate in `e'` of the transport of the point with coordinates `(γ s, v)` in `e`. When
`e` and `e'` are `C^n` with `C^n` inverses, in the form of the fields of Tau Ceti's
`TauCeti.MapFiber.Atlas.IsContMDiff`, this reading is a `C^n` diffeomorphism of `Z`; for a loop
and `e = e'` it is the holonomy of the loop read in `e`. Its smoothness is the case of a constant
family of curves of the smoothness of the reading in a family and in its two times
(`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_param_times`), which composes
`e.symm`, the transport in the family and `e'`; fixing the times, or only the initial one, gives
`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_param` and
`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_param_endTime`; the latter for a
single curve is `TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_endTime`.

## Main results

* `TauCeti.IsEhresmannConnection.parallelTransport_eq_timeDependentFlowOf`: transport along `γ`
  is the time-dependent flow of the horizontal lift of a field through the velocities of `γ`.
* `IsEhresmannConnection.exists_timeDependentField_eqOn_parallelTransport_of_mapsTo_baseSet`:
  over an interval that `γ` maps into the base set of one trivialization, transport between any
  two of its times is the flow of one horizontal field with complete suspension, which the
  derivative of `f` maps to the velocity of `γ`.
* `IsEhresmannConnection.exists_timeDependentField_eqOn_parallelTransport_apply_eq`: through a
  horizontal vector `h` at `x` passes such a field, with its curve chosen through `f x` with
  velocity the image of `h` (`TauCeti.Manifold.exists_contMDiff_curveVelocity_eq`); its value at
  time `0` is horizontal and has the same image as `h`, so it is `h`.
* `IsEhresmannConnection.exists_timeDependentField_param_eqOn_parallelTransport_of_mapsTo_baseSet`:
  the same for a `C^(n+1)` family of curves, near a parameter, with a family of horizontal
  fields that is jointly `C^n` in the parameter; the result above is its constant family.
* `TauCeti.IsEhresmannConnection.exists_diffeomorph_eqOn_parallelTransport`: transport from the
  fibre over `γ s` onto the fibre over `γ t` is the restriction of a `C^n` diffeomorphism of `P`.
* `TauCeti.IsEhresmannConnection.exists_contMDiff_parallelTransport_param`: transport along the
  curves of a `C^(n+1)` family is, near each parameter, the restriction of a `C^n` map of the
  parameters and the points of `P`.
* `TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_param`: for a family that is
  `C^(n+1)` on an open set of parameters, transport is `C^n` in the parameter and the point.
* `TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransport_param_times`: for a family of
  curves that is `C^(n+1)` on an open set of parameters, transport between varying initial and
  final times is `C^n` in the parameter, those times and the point.
* `TauCeti.IsEhresmannConnection.flowLiftDiffeomorph`: a flow of the base, jointly `C^(n+1)`, lifted
  at a time `T` by transport along its trajectories, as a `C^n` diffeomorphism of `P` that covers
  the time-`T` map (`TauCeti.IsEhresmannConnection.apply_flowLiftDiffeomorph`).
* `TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_param_times`: for a family of
  curves, transport read in two trivializations is `C^n` in the parameter, the two times and the
  point of `Z`.
* `TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_param`: for a family of curves,
  transport read in two trivializations is `C^n` in the parameter and the point of `Z`.
* `TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph`: transport read in two
  trivializations, as a `C^n` diffeomorphism of the model fibre, with inverse the transport back
  (`TauCeti.IsEhresmannConnection.symm_parallelTransportInDiffeomorph`); transport from a time
  to itself is `1` (`TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_self`), and
  transports compose, in the same namespace
  (`parallelTransportInDiffeomorph_mul_parallelTransportInDiffeomorph`).
* `TauCeti.IsEhresmannConnection.parallelTransportIn_coordChange`: a change of trivializations
  conjugates the reading by the coordinate changes; changing only the start trivialization
  composes it with one coordinate change
  (`TauCeti.IsEhresmannConnection.parallelTransportIn_coordChange_left`).
* `TauCeti.IsEhresmannConnection.parallelTransportIn_curveConcat`: transport along a
  concatenation of two curves, read in trivializations, is the composite of the transports; so is
  transport along two curves that meet, flattened at their ends by `Real.smoothTransition` before
  they are concatenated
  (`TauCeti.IsEhresmannConnection.parallelTransportIn_curveConcat_comp_smoothTransition`), and
  transport around their loop concatenation `SymplecticGeometry.loopConcat`
  (`TauCeti.IsEhresmannConnection.parallelTransportIn_loopConcat`).
* `TauCeti.IsEhresmannConnection.exists_periodic_parallelTransportIn_eq`: transport along a path
  `c`, read in trivializations, conjugates the holonomy of a loop `γ` at `c 1` to the holonomy of
  a periodic loop at `c 0`, which runs along `c`, around `γ` and back
  (`TauCeti.IsEhresmannConnection.exists_periodic_parallelTransport_eq`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.3.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer
  (1993), §9.
-/

public section

noncomputable section

open Function Bundle Set Filter TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsEhresmannConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [I.Boundaryless]
  [T2Space P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B] [J.Boundaryless]
  [T2Space B]
  {n : ℕ∞} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D)

variable {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N] [IN.Boundaryless]
  [T2Space N]

/-- **Parallel transport is the flow of a lifted field.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, `γ` a `C²` curve in `B`, and `V` a
jointly `C^n` time-dependent vector field on `B` that vanishes outside a compact set and whose
value at `γ u` at time `u` is the velocity of `γ` at `u`, for every `u ∈ Set.uIcc s t`. On the
fibre over `γ s`, parallel transport along `γ` from `s` to `t` is the time-dependent flow from `s`
to `t` of the horizontal lift of `V`. -/
theorem parallelTransport_eq_timeDependentFlowOf (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J 2 γ)
    {V : ℝ → Π y : B, TangentSpace J y}
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      (fun p : ℝ × B ↦ (⟨p.2, V p.1 p.2⟩ : TangentBundle J B)))
    {K : Set B} (hK : IsCompact K) (hV0 : ∀ u, ∀ y ∉ K, V u y = 0) {s t : ℝ}
    (hVγ : ∀ u ∈ uIcc s t, V u (γ u) = curveVelocity J γ u) :
    EqOn (hD.parallelTransport γ s t)
      (timeDependentFlowOf (fun u ↦ hD.horizontalLiftField (V u)) s t) (f ⁻¹' {γ s}) := by
  intro x hx
  rw [mem_preimage, mem_singleton_iff] at hx
  have hn' : (1 : ℕ∞ω) ≤ n := mod_cast hn
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := SymplecticGeometry.two_le_add_one_of_one_le hn'
  obtain ⟨hc, hh, hγc⟩ := hD.isHorizontalMap_timeDependentFlowOf_horizontalLiftField hn hf hfp
    (hγ.mdifferentiable (by simp)) hV hK hV0 isPreconnected_uIcc hVγ left_mem_uIcc hx
  exact hD.parallelTransport_eq hn' (hf.of_le h2) hγ
    (hc.mdifferentiable (zero_lt_one.trans_le hn').ne') hh hγc (timeDependentFlowOf_self _ s x)

omit [IN.Boundaryless] in
include hD in
/-- **Parallel transport over a short interval, in a family of curves, is the flow of a family of
horizontal fields.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map
`f : P → B`, and `Γ : N × ℝ → B` a `C^(n+1)` family of curves in `B` whose curve at `a₀` maps
`Icc a b` into the base set of one trivialization of the tangent bundle of `B`. There are a
neighbourhood `U` of `a₀` and a family `X` of time-dependent vector fields on `P` with parameters
in `N`, jointly `C^n` in the parameter, the time and the point, with values in `D` and with
complete suspensions, such that for every `c ∈ U`:
* for `u ∈ Icc a b` and `y` over `Γ (c, u)`, the derivative of `f` at `y` maps `X c u y` to the
  velocity of `u ↦ Γ (c, u)` at `u`;
* for all `s t ∈ Icc a b`, the time-dependent flow of `X c` from `s` to `t` agrees with parallel
  transport along `u ↦ Γ (c, u)` from `s` to `t` on the fibre over `Γ (c, s)`. -/
theorem exists_timeDependentField_param_eqOn_parallelTransport_of_mapsTo_baseSet (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {Γ : N × ℝ → B}
    (hΓ : ContMDiff (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ) {a₀ : N} {a b : ℝ}
    (e : Trivialization F (π F (TangentSpace J))) [MemTrivializationAtlas e]
    (hΓe : MapsTo (fun u ↦ Γ (a₀, u)) (Icc a b) e.baseSet) :
    ∃ U ∈ 𝓝 a₀, ∃ X : N → ℝ → Π x : P, TangentSpace I x,
      (∀ c, IsCompleteVectorField (timeDependentSuspensionField (X c))) ∧
      ContMDiff ((IN.prod 𝓘(ℝ, ℝ)).prod I) I.tangent n
        (fun p : (N × ℝ) × P ↦ (⟨p.2, X p.1.1 p.1.2 p.2⟩ : TangentBundle I P)) ∧
      (∀ c u x, X c u x ∈ D x) ∧
      (∀ c ∈ U, ∀ u ∈ Icc a b, ∀ y, f y = Γ (c, u) →
        mfderiv I J f y (X c u y) = curveVelocity J (fun u ↦ Γ (c, u)) u) ∧
      ∀ c ∈ U, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        EqOn (timeDependentFlowOf (X c) s t) (hD.parallelTransport (fun u ↦ Γ (c, u)) s t)
          (f ⁻¹' {Γ (c, s)}) := by
  have h2 : (2 : ℕ∞ω) ≤ n + 1 := SymplecticGeometry.two_le_add_one_of_one_le (mod_cast hn)
  obtain ⟨U, hU, V, K, hK, hV, hV0, hVγ⟩ :=
    e.exists_timeDependentField_param_eq_curveVelocity hΓ hΓe
  -- The fields of the family at a parameter `c`.
  have hVc (c : N) : ContMDiff (𝓘(ℝ, ℝ).prod J) J.tangent n
      (fun p : ℝ × B ↦ (⟨p.2, V c p.1 p.2⟩ : TangentBundle J B)) :=
    hV.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  refine ⟨U, hU, fun c u ↦ hD.horizontalLiftField (V c u), fun c ↦
    hD.isCompleteVectorField_timeDependentSuspensionField_horizontalLiftField hn hf hfp (hVc c) hK
      (hV0 c),
    hD.contMDiff_horizontalLiftField_family (V := fun q : N × ℝ ↦ V q.1 q.2) hf hV,
    fun c u x ↦ hD.horizontalLiftField_mem _ x, fun c hc u hu y hy ↦ ?_,
    fun c hc s hs t ht x hx ↦ ?_⟩
  · rw [hD.mfderiv_horizontalLiftField, hy, hVγ c hc u hu]
  have hΓc : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) (fun u ↦ Γ (c, u)) :=
    hΓ.comp (contMDiff_const.prodMk contMDiff_id)
  exact (hD.parallelTransport_eq_timeDependentFlowOf hn hf hfp (hΓc.of_le h2) (hVc c) hK (hV0 c)
    (fun u hu ↦ hVγ c hc u (uIcc_subset_Icc hs ht hu)) hx).symm

include hD in
/-- **Parallel transport over a short interval is the flow of one horizontal field.** Let `D` be
a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and `γ` a `C^(n+1)`
curve in `B` that maps `Icc a b` into the base set of one trivialization of the tangent bundle of
`B`. There is a jointly `C^n` time-dependent vector field `X` on `P`, with values in `D` and with
complete suspension, such that:
* for `u ∈ Icc a b` and `y` over `γ u`, the derivative of `f` at `y` maps `X u y` to the velocity
  of `γ` at `u`;
* for all `s t ∈ Icc a b`, the time-dependent flow of `X` from `s` to `t` agrees with parallel
  transport along `γ` from `s` to `t` on the fibre over `γ s`. -/
theorem exists_timeDependentField_eqOn_parallelTransport_of_mapsTo_baseSet (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {a b : ℝ}
    (e : Trivialization F (π F (TangentSpace J))) [MemTrivializationAtlas e]
    (hγe : MapsTo γ (Icc a b) e.baseSet) :
    ∃ X : ℝ → Π x : P, TangentSpace I x,
      IsCompleteVectorField (timeDependentSuspensionField X) ∧
      ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
        (fun p : ℝ × P ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I P)) ∧
      (∀ u x, X u x ∈ D x) ∧
      (∀ u ∈ Icc a b, ∀ y, f y = γ u → mfderiv I J f y (X u y) = curveVelocity J γ u) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        EqOn (timeDependentFlowOf X s t) (hD.parallelTransport γ s t) (f ⁻¹' {γ s}) := by
  obtain ⟨U, hU, X, hXc, hX, hXD, hXv, hXγ⟩ :=
    hD.exists_timeDependentField_param_eqOn_parallelTransport_of_mapsTo_baseSet (IN := 𝓘(ℝ, ℝ))
      (a₀ := (0 : ℝ)) (Γ := fun p : ℝ × ℝ ↦ γ p.2) hn hf hfp (hγ.comp contMDiff_snd) e hγe
  exact ⟨X 0, hXc 0, hX.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd),
    hXD 0, hXv 0 (mem_of_mem_nhds hU), hXγ 0 (mem_of_mem_nhds hU)⟩

include hD in
/-- **A field whose flow is transport and which passes through a given horizontal vector.** Let
`D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and `h` a
horizontal vector at `x`. There are a smooth curve `γ` in `B` with `γ 0 = f x` whose velocity at
`0` is the image of `h` under the derivative of `f`, an interval `Icc a b` that is a neighbourhood
of `0`, and a jointly `C^n` time-dependent vector field `X` on `P`, with values in `D` and with
complete suspension, such that `X 0 x = h` and the time-dependent flow of `X` from `s` to `t`
agrees with parallel transport along `γ` from `s` to `t` on the fibre over `γ s`, for all
`s t ∈ Icc a b`. -/
theorem exists_timeDependentField_eqOn_parallelTransport_apply_eq (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {x : P} {h : TangentSpace I x}
    (hh : h ∈ D x) :
    ∃ γ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) J ∞ γ ∧ γ 0 = f x ∧
      curveVelocity J γ 0 = mfderiv I J f x h ∧
      ∃ a b : ℝ, Icc a b ∈ 𝓝 0 ∧ ∃ X : ℝ → Π y : P, TangentSpace I y,
        IsCompleteVectorField (timeDependentSuspensionField X) ∧
        ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
          (fun p : ℝ × P ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I P)) ∧
        (∀ u y, X u y ∈ D y) ∧
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
          EqOn (timeDependentFlowOf X s t) (hD.parallelTransport γ s t) (f ⁻¹' {γ s})) ∧
        X 0 x = h := by
  obtain ⟨γ, hγ, hγ0, hγv⟩ :=
    exists_contMDiff_curveVelocity_eq (I := J) (n := ∞) (f x) (mfderiv I J f x h)
  have hγn : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ := hγ.of_le (by exact_mod_cast le_top)
  -- An interval about `0` that `γ` maps into the base set of the trivialization at `f x`.
  let e := trivializationAt F (TangentSpace J) (f x)
  obtain ⟨a, b, h0, hab, hγe⟩ := exists_Icc_mem_subset_of_mem_nhds
    (hγ.continuous.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds (x := γ 0) (by
      rw [hγ0]
      exact mem_baseSet_trivializationAt F (TangentSpace J) (f x))))
  obtain ⟨X, hXc, hX, hXD, hXv, hXγ⟩ :=
    hD.exists_timeDependentField_eqOn_parallelTransport_of_mapsTo_baseSet hn hf hfp hγn e hγe
  refine ⟨γ, hγ, hγ0, hγv, a, b, hab, X, hXc, hX, hXD, hXγ, ?_⟩
  have hv : mfderiv I J f x (X 0 x) = mfderiv I J f x h := by rw [hXv 0 h0 x hγ0.symm, hγv]
  exact congrArg Subtype.val (((hD.eq_horizontalLift_iff (w := ⟨X 0 x, hXD 0 x⟩)).2 hv).trans
    (hD.horizontalLift_mfderiv x ⟨h, hh⟩))

include hD in
/-- The local step of `TauCeti.IsEhresmannConnection.exists_diffeomorph_eqOn_parallelTransport`:
between two times of a closed interval that `γ` maps into the base set of one trivialization of
the tangent bundle of `B`, transport is the restriction of the flow of a cut-off lifted field. -/
private theorem exists_diffeomorph_eqOn_parallelTransport_of_mapsTo_baseSet (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {a b : ℝ}
    (e : Trivialization F (π F (TangentSpace J))) [MemTrivializationAtlas e]
    (hγe : MapsTo γ (Icc a b) e.baseSet) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∃ Ψ : P ≃ₘ^n⟮I, I⟯ P, EqOn Ψ (hD.parallelTransport γ s t) (f ⁻¹' {γ s}) := by
  obtain ⟨X, hXc, hX, -, -, hXγ⟩ :=
    hD.exists_timeDependentField_eqOn_parallelTransport_of_mapsTo_baseSet hn hf hfp hγ e hγe
  exact ⟨timeDependentFlowDiffeomorph hXc hn hX s t, fun x hx ↦ by
    rw [timeDependentFlowDiffeomorph_apply]
    exact hXγ s hs t ht hx⟩

include hD in
/-- **Parallel transport is the restriction of a diffeomorphism.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless
Hausdorff manifolds, and `γ` a `C^(n+1)` curve in `B`. There is a `C^n` diffeomorphism `Ψ` of
`P` that agrees with parallel transport along `γ` from `s` to `t` on the fibre over `γ s` and maps
that fibre onto the fibre over `γ t`. For `n = ∞`, `Ψ` is smooth. -/
theorem exists_diffeomorph_eqOn_parallelTransport (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (s t : ℝ) :
    ∃ Ψ : P ≃ₘ^n⟮I, I⟯ P, EqOn Ψ (hD.parallelTransport γ s t) (f ⁻¹' {γ s}) ∧
      Ψ '' (f ⁻¹' {γ s}) = f ⁻¹' {γ t} := by
  -- Times between which some diffeomorphism agrees with transport on the fibre.
  let R : ℝ → ℝ → Prop := fun a b ↦
    ∃ Ψ : P ≃ₘ^n⟮I, I⟯ P, EqOn Ψ (hD.parallelTransport γ a b) (f ⁻¹' {γ a})
  -- The relation is transitive: compose the diffeomorphisms, and transport.
  have htrans : IsTrans ℝ R := ⟨fun a b c ⟨Ψ₁, h₁⟩ ⟨Ψ₂, h₂⟩ ↦ ⟨Ψ₁.trans Ψ₂, fun x hx ↦ by
    rw [Diffeomorph.coe_trans, comp_apply, h₁ hx,
      h₂ (hD.apply_parallelTransport hn hf hfp hγ hx b),
      hD.parallelTransport_parallelTransport hn hf hfp hγ hx]⟩⟩
  -- It holds between two times of an interval that `γ` maps into the base set of one
  -- trivialization.
  obtain ⟨Ψ, hΨ⟩ := hγ.continuous.induction₂_of_mapsTo_nhds
    (fun b ↦ (trivializationAt F (TangentSpace J) b).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' b)) R
    (fun _ _ _ hmaps _ hu _ hv ↦
      hD.exists_diffeomorph_eqOn_parallelTransport_of_mapsTo_baseSet hn hf hfp hγ _ hmaps hu hv)
    s t
  exact ⟨Ψ, hΨ, hΨ.image_eq.trans (hD.bijOn_parallelTransport hn hf hfp hγ s t).image_eq⟩

include hD in
/-- The local step of `TauCeti.IsEhresmannConnection.exists_contMDiff_parallelTransport_param`:
if the curve at `a₀` of the family `Γ` maps a closed interval into the base set of one
trivialization of the tangent bundle of `B`, then near `a₀`, between two times of that interval,
transport along the curves of the family is the restriction of a `C^n` map of `N × P`. -/
private theorem exists_contMDiff_parallelTransport_param_of_mapsTo_baseSet (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {Γ : N × ℝ → B}
    (hΓ : ContMDiff (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ) {a₀ : N} {a b : ℝ}
    (e : Trivialization F (π F (TangentSpace J))) [MemTrivializationAtlas e]
    (hΓe : MapsTo (fun u ↦ Γ (a₀, u)) (Icc a b) e.baseSet) :
    ∃ U ∈ 𝓝 a₀, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∃ Ψ : N × P → P, ContMDiff (IN.prod I) I n Ψ ∧
      ∀ c ∈ U, EqOn (fun x ↦ Ψ (c, x)) (hD.parallelTransport (fun u ↦ Γ (c, u)) s t)
        (f ⁻¹' {Γ (c, s)}) := by
  obtain ⟨U, hU, X, hXc, hX, -, -, hXΓ⟩ :=
    hD.exists_timeDependentField_param_eqOn_parallelTransport_of_mapsTo_baseSet hn hf hfp hΓ e hΓe
  exact ⟨U, hU, fun s hs t ht ↦ ⟨_, (contMDiff_timeDependentFlowOf_param hn hX hXc).comp
    (f := fun p : N × P ↦ ((p.1, s, t), p.2))
    ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd),
    fun c hc ↦ hXΓ c hc s hs t ht⟩⟩

include hD in
/-- **Parallel transport depends smoothly on a family of curves.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless
Hausdorff manifolds, and `Γ : N × ℝ → B` a `C^(n+1)` family of curves in `B`, with parameters in a
finite-dimensional boundaryless Hausdorff manifold `N`. For times `s t` and `a₀ : N`, there are a
neighbourhood `U` of `a₀` and a `C^n` map `Ψ : N × P → P` such that, for every `a ∈ U`,
`x ↦ Ψ (a, x)` agrees on the fibre over `Γ (a, s)` with parallel transport along the curve
`u ↦ Γ (a, u)` from `s` to `t`. For `n = ∞`, `Ψ` is smooth. -/
theorem exists_contMDiff_parallelTransport_param (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {Γ : N × ℝ → B} (hΓ : ContMDiff (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ)
    (s t : ℝ) (a₀ : N) :
    ∃ U ∈ 𝓝 a₀, ∃ Ψ : N × P → P, ContMDiff (IN.prod I) I n Ψ ∧
      ∀ a ∈ U, EqOn (fun x ↦ Ψ (a, x)) (hD.parallelTransport (fun u ↦ Γ (a, u)) s t)
        (f ⁻¹' {Γ (a, s)}) := by
  -- Times between which, near `a₀`, some `C^n` map agrees with transport on the fibres.
  let R : ℝ → ℝ → Prop := fun u v ↦ ∃ U ∈ 𝓝 a₀, ∃ Ψ : N × P → P, ContMDiff (IN.prod I) I n Ψ ∧
    ∀ a ∈ U, EqOn (fun x ↦ Ψ (a, x)) (hD.parallelTransport (fun r ↦ Γ (a, r)) u v)
      (f ⁻¹' {Γ (a, u)})
  have hΓc (a : N) : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) (fun u ↦ Γ (a, u)) :=
    hΓ.comp (contMDiff_const.prodMk contMDiff_id)
  -- The relation is transitive: compose the maps on the intersection of the neighbourhoods.
  have htrans : IsTrans ℝ R := ⟨fun u v w ⟨U₁, hU₁, Ψ₁, hΨ₁, h₁⟩ ⟨U₂, hU₂, Ψ₂, hΨ₂, h₂⟩ ↦
    ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, fun p ↦ Ψ₂ (p.1, Ψ₁ p), hΨ₂.comp (contMDiff_fst.prodMk hΨ₁),
      fun a ha x hx ↦ by
        simp only [h₁ a ha.1 hx,
          h₂ a ha.2 (hD.apply_parallelTransport hn hf hfp (hΓc a) hx v),
          hD.parallelTransport_parallelTransport hn hf hfp (hΓc a) hx]⟩⟩
  -- It holds between two times of an interval that the curve at `a₀` maps into the base set of
  -- one trivialization.
  refine (hΓc a₀).continuous.induction₂_of_mapsTo_nhds
    (fun b ↦ (trivializationAt F (TangentSpace J) b).open_baseSet.mem_nhds
      (FiberBundle.mem_baseSet_trivializationAt' b)) R
    (fun _ _ _ hmaps u hu v hv ↦ ?_) s t
  obtain ⟨U, hU, hΨ⟩ :=
    hD.exists_contMDiff_parallelTransport_param_of_mapsTo_baseSet hn hf hfp hΓ _ hmaps
  exact ⟨U, hU, hΨ u hu v hv⟩

include hD in
/-- **Parallel transport depends smoothly on a family of curves, on an open set of parameters.**
Let `Γ : N × ℝ → B` be a family of curves that is `C^(n+1)` on `U ×ˢ univ`, for an open set `U`
of `N`. Near a parameter `a₀ ∈ U`, transport along the curves `u ↦ Γ (a, u)` from `s` to `t` is,
on the fibre over `Γ (a, s)`, the restriction of a map `N × P → P` that is `C^n` on `U ×ˢ univ`. -/
theorem exists_contMDiffOn_parallelTransport_param (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {U : Set N} (hU : IsOpen U)
    {Γ : N × ℝ → B} (hΓ : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ (U ×ˢ univ)) (s t : ℝ)
    {a₀ : N} (ha₀ : a₀ ∈ U) :
    ∃ Φ : N × P → P, ContMDiffOn (IN.prod I) I n Φ (U ×ˢ univ) ∧ ∀ᶠ a in 𝓝 a₀, ∀ x,
      f x = Γ (a, s) → Φ (a, x) = hD.parallelTransport (fun u ↦ Γ (a, u)) s t x := by
  classical
  let W : TopologicalSpace.Opens N := ⟨U, hU⟩
  -- The family read on the open set `W`, as a manifold.
  have hΓW : ContMDiff (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) (fun p : W × ℝ ↦ Γ (p.1, p.2)) :=
    hΓ.comp_contMDiff ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)
      fun p ↦ ⟨p.1.property, mem_univ _⟩
  obtain ⟨V, hV, Ψ, hΨ, hΨeq⟩ :=
    hD.exists_contMDiff_parallelTransport_param hn hf hfp hΓW s t ⟨a₀, ha₀⟩
  refine ⟨fun p ↦ if h : p.1 ∈ U then Ψ (⟨p.1, h⟩, p.2) else p.2,
    hΨ.contMDiffOn_opens_prod_of_eq (U := W) fun a ha x ↦ dite_eq_left ha, ?_⟩
  filter_upwards [hU.isOpenEmbedding_subtypeVal.image_mem_nhds.2 hV] with a ⟨c, hc, hca⟩ x hx
  subst hca
  simp only [dite_eq_left c.property]
  exact hΨeq c hc hx

include hD in
/-- **Parallel transport is smooth in a family of curves.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless
Hausdorff manifolds, `U` an open set of a manifold `N` of the same kind, and `Γ : N × ℝ → B` a
family of curves that is `C^(n+1)` on `U ×ˢ univ`. The map `(a, x) ↦` transport of `x` along
`u ↦ Γ (a, u)` from `s` to `t` is `C^n` on the set of pairs with `a ∈ U` and `f x = Γ (a, s)`. -/
theorem contMDiffOn_parallelTransport_param (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {U : Set N} (hU : IsOpen U) {Γ : N × ℝ → B}
    (hΓ : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ (U ×ˢ univ)) (s t : ℝ) :
    ContMDiffOn (IN.prod I) I n (fun p : N × P ↦ hD.parallelTransport (fun u ↦ Γ (p.1, u)) s t p.2)
      {p | p.1 ∈ U ∧ f p.2 = Γ (p.1, s)} := by
  rintro ⟨a₀, x₀⟩ ⟨ha₀, hx₀⟩
  obtain ⟨Φ, hΦ, hΦeq⟩ := hD.exists_contMDiffOn_parallelTransport_param hn hf hfp hU hΓ s t ha₀
  have hev : ∀ᶠ p : N × P in 𝓝 (a₀, x₀), ∀ x, f x = Γ (p.1, s) →
      Φ (p.1, x) = hD.parallelTransport (fun u ↦ Γ (p.1, u)) s t x :=
    (continuous_fst.tendsto (a₀, x₀)).eventually hΦeq
  refine ((hΦ.contMDiffAt (prod_mem_nhds (hU.mem_nhds ha₀) univ_mem)).contMDiffWithinAt
    ).congr_of_eventuallyEq ?_ (hev.self_of_nhds x₀ hx₀).symm
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with p hp hpS
  exact (hp p.2 hpS.2).symm

/-- **Parallel transport is smooth in a family of curves and in its two times.** Let `D` be a
`C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, `U` an open set of a manifold `N` of the same kind, and
`Γ : N × ℝ → B` a family of curves that is `C^(n+1)` on `U ×ˢ univ`. The map `((a, s, t), x) ↦`
transport of `x` along `u ↦ Γ (a, u)` from `s` to `t` is `C^n` on the set of points with `a ∈ U`
and `f x = Γ (a, s)`. -/
theorem contMDiffOn_parallelTransport_param_times (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {U : Set N} (hU : IsOpen U) {Γ : N × ℝ → B}
    (hΓ : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ (U ×ˢ univ)) :
    ContMDiffOn ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) I n
      (fun p : (N × ℝ × ℝ) × P ↦ hD.parallelTransport (fun u ↦ Γ (p.1.1, u)) p.1.2.1 p.1.2.2 p.2)
      {p | p.1.1 ∈ U ∧ f p.2 = Γ (p.1.1, p.1.2.1)} := by
  -- Transport from `s` to `t` along `Γ (a, ·)` is transport from `0` to `1` along
  -- `u ↦ Γ (a, s + (t - s) * u)`, a family of curves with parameters `(a, s, t)`.
  have hφ : ContMDiff ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (n + 1)
      fun q : (N × ℝ × ℝ) × ℝ ↦ q.1.2.1 + (q.1.2.2 - q.1.2.1) * q.2 :=
    (by fun_prop : ContDiff ℝ (n + 1) fun r : (ℝ × ℝ) × ℝ ↦ r.1.1 + (r.1.2 - r.1.1) * r.2
      ).contMDiff.comp (contMDiff_fst.snd.prodMk_space contMDiff_snd)
  have hT := hD.contMDiffOn_parallelTransport_param hn hf hfp (hU.prod isOpen_univ)
    (hΓ.comp (contMDiff_fst.fst.prodMk hφ).contMDiffOn fun q hq ↦ ⟨hq.1.1, mem_univ _⟩) 0 1
  refine (hT.mono ?_).congr fun p hp ↦ ?_
  · exact fun p hp ↦ ⟨⟨hp.1, mem_univ _⟩, by simpa using hp.2⟩
  have h := hD.parallelTransport_comp hn hf hfp (γ := fun u ↦ Γ (p.1.1, u))
    (hΓ.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨hp.1, mem_univ _⟩)
    (φ := fun u ↦ p.1.2.1 + (p.1.2.2 - p.1.2.1) * u) (by fun_prop) 0 1
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  exact (congrFun h p.2).symm

include hD in
/-- **Parallel transport is smooth in a family of curves and in its final time.** Let `D` be a
`C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, `U` an open set of a manifold `N` of the same kind, and
`Γ : N × ℝ → B` a family of curves that is `C^(n+1)` on `U ×ˢ univ`. The map `((a, t), x) ↦`
transport of `x` along `u ↦ Γ (a, u)` from `s` to `t` is `C^n` on the set of points with `a ∈ U`
and `f x = Γ (a, s)`. -/
theorem contMDiffOn_parallelTransport_param_endTime (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {U : Set N} (hU : IsOpen U) {Γ : N × ℝ → B}
    (hΓ : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ (U ×ˢ univ)) (s : ℝ) :
    ContMDiffOn ((IN.prod 𝓘(ℝ, ℝ)).prod I) I n
      (fun p : (N × ℝ) × P ↦ hD.parallelTransport (fun u ↦ Γ (p.1.1, u)) s p.1.2 p.2)
      {p | p.1.1 ∈ U ∧ f p.2 = Γ (p.1.1, s)} :=
  (hD.contMDiffOn_parallelTransport_param_times hn hf hfp hU hΓ).comp
    ((contMDiff_fst.fst.prodMk (contMDiff_const.prodMk_space contMDiff_fst.snd)).prodMk
      contMDiff_snd).contMDiffOn fun _ hp ↦ hp

include hD in
/-- **Parallel transport is smooth in its starting time.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless
Hausdorff manifolds, and `γ` a `C^(n+1)` curve in `B`. The map `(s, x) ↦` transport of `x` along
`γ` from `s` to `t` is `C^n` on the set of pairs with `f x = γ s`. -/
theorem contMDiffOn_parallelTransport_startTime (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (t : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I n (fun p : ℝ × P ↦ hD.parallelTransport γ p.1 t p.2)
      {p | f p.2 = γ p.1} :=
  (hD.contMDiffOn_parallelTransport_param_times (IN := 𝓘(ℝ, ℝ)) (N := ℝ) hn hf hfp isOpen_univ
    (Γ := fun p ↦ γ p.2) (hγ.comp contMDiff_snd).contMDiffOn).comp
    (((contMDiff_const (c := (0 : ℝ))).prodMk (contMDiff_fst.prodMk_space contMDiff_const)).prodMk
      contMDiff_snd).contMDiffOn fun _ hp ↦ ⟨mem_univ _, hp⟩


section FlowLift

include hD in
/-- **Parallel transport along curves that start at the base point is smooth.** Let `D` be a
`C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, `U` an open set of `B`, and `Γ : B × ℝ → B` a family of curves
that is `C^(n+1)` on `U ×ˢ univ`, the curve `u ↦ Γ (b, u)` passing through `b` at time `s` for
each `b ∈ U`. Then the map sending `x` to its transport along `u ↦ Γ (f x, u)` from `s` to `t`
is `C^n` on `f ⁻¹' U`. -/
theorem contMDiffOn_parallelTransport_basePoint (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {U : Set B} (hU : IsOpen U) {Γ : B × ℝ → B}
    (hΓ : ContMDiffOn (J.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ (U ×ˢ univ)) {s : ℝ}
    (hΓs : ∀ b ∈ U, Γ (b, s) = b) (t : ℝ) :
    ContMDiffOn I I n (fun x ↦ hD.parallelTransport (fun u ↦ Γ (f x, u)) s t x) (f ⁻¹' U) :=
  (hD.contMDiffOn_parallelTransport_param hn hf hfp hU hΓ s t).comp
    ((hf.of_le le_self_add).prodMk contMDiff_id).contMDiffOn fun _ hx ↦ ⟨hx, (hΓs _ hx).symm⟩

include hD in
/-- **Parallel transport along curves that start at the base point is smooth.** Let `D` be a
`C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, and `Γ : B × ℝ → B` a `C^(n+1)` family of curves, the curve
`u ↦ Γ (b, u)` passing through `b` at time `s` for each `b`. Then the map sending `x` to its
transport along `u ↦ Γ (f x, u)` from `s` to `t` is `C^n`. -/
theorem contMDiff_parallelTransport_basePoint (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {Γ : B × ℝ → B} (hΓ : ContMDiff (J.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ)
    {s : ℝ} (hΓs : ∀ b, Γ (b, s) = b) (t : ℝ) :
    ContMDiff I I n (fun x ↦ hD.parallelTransport (fun u ↦ Γ (f x, u)) s t x) := by
  rw [← contMDiffOn_univ]
  simpa using hD.contMDiffOn_parallelTransport_basePoint hn hf hfp isOpen_univ hΓ.contMDiffOn
    (fun b _ ↦ hΓs b) t

include hD in
/-- **The group law of the transport along the trajectories of a flow.** For a flow `φ` of `B`
that is jointly `C^(n+1)` in the time and the point, transport along `u ↦ φ u (f x)` from `0` to
`s`, followed by transport of the resulting point `y` along `u ↦ φ u (f y)` from `0` to `t`, is
transport along `u ↦ φ u (f x)` from `0` to `s + t`. -/
theorem parallelTransport_flow_add {φ : Flow ℝ B} (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J (n + 1) (fun p : ℝ × B ↦ φ p.1 p.2)) (s t : ℝ) (x : P) :
    hD.parallelTransport (fun u ↦ φ u (f (hD.parallelTransport (fun u ↦ φ u (f x)) 0 s x))) 0 t
        (hD.parallelTransport (fun u ↦ φ u (f x)) 0 s x) =
      hD.parallelTransport (fun u ↦ φ u (f x)) 0 (s + t) x := by
  have hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) fun u ↦ φ u (f x) :=
    hφ.comp (contMDiff_id.prodMk contMDiff_const)
  have hx : f x = φ 0 (f x) := (φ.map_zero_apply _).symm
  -- The trajectory through the transported point is the trajectory of `f x`, shifted by `s`.
  have hcurve : (fun u ↦ φ u (f (hD.parallelTransport (fun u ↦ φ u (f x)) 0 s x))) =
      (fun u ↦ φ u (f x)) ∘ (· + s) := by
    funext u
    rw [hD.apply_parallelTransport hn hf hfp hγ hx s, comp_apply, Flow.map_add]
  rw [hcurve, hD.parallelTransport_comp hn hf hfp hγ (by fun_prop), zero_add,
    hD.parallelTransport_parallelTransport hn hf hfp hγ hx, add_comm]

/-- **The lift of a flow by parallel transport.** Let `D` be a `C^n` Ehresmann connection,
`1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless Hausdorff
manifolds, and `φ` a flow of `B` that is jointly `C^(n+1)` in the time and the point. For a time
`T`, the `C^n` diffeomorphism of `P` that sends `x` to its transport along the trajectory
`u ↦ φ u (f x)` from `0` to `T`. It covers `φ T`
(`TauCeti.IsEhresmannConnection.apply_flowLiftDiffeomorph`), its inverse is the lift at time
`-T` (`TauCeti.IsEhresmannConnection.flowLiftDiffeomorph_symm`), and the lifts satisfy the group
law of a flow (`TauCeti.IsEhresmannConnection.flowLiftDiffeomorph_zero`,
`TauCeti.IsEhresmannConnection.flowLiftDiffeomorph_add`). -/
def flowLiftDiffeomorph (φ : Flow ℝ B) (T : ℝ) (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J (n + 1) (fun p : ℝ × B ↦ φ p.1 p.2)) :
    P ≃ₘ^n⟮I, I⟯ P where
  toFun x := hD.parallelTransport (fun u ↦ φ u (f x)) 0 T x
  invFun y := hD.parallelTransport (fun u ↦ φ u (f y)) 0 (-T) y
  left_inv x := by
    dsimp only
    rw [hD.parallelTransport_flow_add hn hf hfp hφ, add_neg_cancel, parallelTransport_self]
  right_inv y := by
    dsimp only
    rw [hD.parallelTransport_flow_add hn hf hfp hφ, neg_add_cancel, parallelTransport_self]
  contMDiff_toFun := hD.contMDiff_parallelTransport_basePoint hn hf hfp
    (Γ := fun p : B × ℝ ↦ φ p.2 p.1) (hφ.comp (contMDiff_snd.prodMk contMDiff_fst))
    (fun b ↦ φ.map_zero_apply b) T
  contMDiff_invFun := hD.contMDiff_parallelTransport_basePoint hn hf hfp
    (Γ := fun p : B × ℝ ↦ φ p.2 p.1) (hφ.comp (contMDiff_snd.prodMk contMDiff_fst))
    (fun b ↦ φ.map_zero_apply b) (-T)

/-- The lift of `φ` at time `T` sends `x` to its transport along `u ↦ φ u (f x)` from `0` to
`T`. -/
@[simp]
theorem flowLiftDiffeomorph_apply (φ : Flow ℝ B) (T : ℝ) (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J (n + 1) (fun p : ℝ × B ↦ φ p.1 p.2)) (x : P) :
    hD.flowLiftDiffeomorph φ T hn hf hfp hφ x =
      hD.parallelTransport (fun u ↦ φ u (f x)) 0 T x :=
  (rfl)

/-- The lift of `φ` at time `s + t` is the lift at time `s` followed by the lift at time `t`. -/
theorem flowLiftDiffeomorph_add (φ : Flow ℝ B) (s t : ℝ) (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J (n + 1) (fun p : ℝ × B ↦ φ p.1 p.2)) (x : P) :
    hD.flowLiftDiffeomorph φ (s + t) hn hf hfp hφ x =
      hD.flowLiftDiffeomorph φ t hn hf hfp hφ (hD.flowLiftDiffeomorph φ s hn hf hfp hφ x) := by
  simp only [flowLiftDiffeomorph_apply, hD.parallelTransport_flow_add hn hf hfp hφ]

/-- The lift of `φ` at time `0` is the identity. -/
@[simp]
theorem flowLiftDiffeomorph_zero (φ : Flow ℝ B) (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J (n + 1) (fun p : ℝ × B ↦ φ p.1 p.2)) :
    hD.flowLiftDiffeomorph φ 0 hn hf hfp hφ = Diffeomorph.refl I P n :=
  Diffeomorph.ext fun x ↦ by
    rw [flowLiftDiffeomorph_apply, parallelTransport_self, Diffeomorph.coe_refl, id_eq]

/-- The inverse of the lift of `φ` at time `T` is the lift at time `-T`. -/
@[simp]
theorem flowLiftDiffeomorph_symm (φ : Flow ℝ B) (T : ℝ) (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J (n + 1) (fun p : ℝ × B ↦ φ p.1 p.2)) :
    (hD.flowLiftDiffeomorph φ T hn hf hfp hφ).symm = hD.flowLiftDiffeomorph φ (-T) hn hf hfp hφ :=
  Diffeomorph.ext fun y ↦ by
    have h : hD.flowLiftDiffeomorph φ T hn hf hfp hφ
        (hD.flowLiftDiffeomorph φ (-T) hn hf hfp hφ y) = y := by
      rw [← flowLiftDiffeomorph_add, neg_add_cancel, flowLiftDiffeomorph_zero,
        Diffeomorph.coe_refl, id_eq]
    exact (congrArg _ h).symm.trans (Diffeomorph.symm_apply_apply _ _)

/-- The inverse of the lift of `φ` at time `T` sends `y` to its transport along `u ↦ φ u (f y)`
from `0` to `-T`. -/
theorem flowLiftDiffeomorph_symm_apply (φ : Flow ℝ B) (T : ℝ) (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J (n + 1) (fun p : ℝ × B ↦ φ p.1 p.2)) (y : P) :
    (hD.flowLiftDiffeomorph φ T hn hf hfp hφ).symm y =
      hD.parallelTransport (fun u ↦ φ u (f y)) 0 (-T) y := by
  rw [flowLiftDiffeomorph_symm, flowLiftDiffeomorph_apply]

/-- The lift of `φ` at time `T` covers `φ T`: it maps the fibre over `b` into the fibre over
`φ T b`. -/
theorem apply_flowLiftDiffeomorph (φ : Flow ℝ B) (T : ℝ) (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J (n + 1) (fun p : ℝ × B ↦ φ p.1 p.2)) (x : P) :
    f (hD.flowLiftDiffeomorph φ T hn hf hfp hφ x) = φ T (f x) := by
  rw [flowLiftDiffeomorph_apply]
  exact hD.apply_parallelTransport hn hf hfp (hφ.comp (contMDiff_id.prodMk contMDiff_const))
    (φ.map_zero_apply _).symm T

/-- The lift `Φ` of `φ` at time `T` covers `φ T`: `f ∘ Φ = φ T ∘ f`. -/
theorem comp_flowLiftDiffeomorph (φ : Flow ℝ B) (T : ℝ) (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J (n + 1) (fun p : ℝ × B ↦ φ p.1 p.2)) :
    f ∘ hD.flowLiftDiffeomorph φ T hn hf hfp hφ = φ T ∘ f :=
  funext (hD.apply_flowLiftDiffeomorph φ T hn hf hfp hφ)

end FlowLift

section Trivialization

variable {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]

/-- **Parallel transport read in trivializations.** For trivializations `e` and `e'` of `f` with
fibre `Z`, the map `Z → Z` that sends `v` to the second coordinate in `e'` of the transport along
`γ` from `s` to `t` of the point with coordinates `(γ s, v)` in `e`. When `γ s ∈ e.baseSet` and
`γ t ∈ e'.baseSet` this is parallel transport from the fibre over `γ s` to the fibre over `γ t`
read in the model fibre (`TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph`); for a
loop at `b` and `e = e'` it is the holonomy of the loop read in `e`. -/
def parallelTransportIn (e e' : Trivialization Z f) (γ : ℝ → B) (s t : ℝ) (v : Z) : Z :=
  (e' (hD.parallelTransport γ s t (e.toOpenPartialHomeomorph.symm (γ s, v)))).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space P] [FiniteDimensional ℝ F]
  [IsManifold J ∞ B] [J.Boundaryless] [T2Space B] in
theorem parallelTransportIn_def (e e' : Trivialization Z f) (γ : ℝ → B) (s t : ℝ) (v : Z) :
    hD.parallelTransportIn e e' γ s t v =
      (e' (hD.parallelTransport γ s t (e.toOpenPartialHomeomorph.symm (γ s, v)))).2 :=
  (rfl)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space P] [FiniteDimensional ℝ F]
  [IsManifold J ∞ B] [J.Boundaryless] [T2Space B] in
/-- Transport read in trivializations depends only on the curve on `[[s, t]]`. -/
theorem parallelTransportIn_congr {e e' : Trivialization Z f} {γ₁ γ₂ : ℝ → B} {s t : ℝ}
    (h : EqOn γ₁ γ₂ (uIcc s t)) :
    hD.parallelTransportIn e e' γ₁ s t = hD.parallelTransportIn e e' γ₂ s t := by
  funext v
  rw [parallelTransportIn_def, parallelTransportIn_def, hD.parallelTransport_congr h,
    h left_mem_uIcc]

/-- Transport from `s` to `t` along a reparametrization `γ ∘ φ`, read in two trivializations, is
transport from `φ s` to `φ t` along `γ`, read in the same trivializations. -/
theorem parallelTransportIn_comp (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (e e' : Trivialization Z f) (s t : ℝ) :
    hD.parallelTransportIn e e' (γ ∘ φ) s t = hD.parallelTransportIn e e' γ (φ s) (φ t) := by
  funext v
  rw [parallelTransportIn_def, parallelTransportIn_def, hD.parallelTransport_comp hn hf hfp hγ hφ,
    comp_apply]

/-- **Transport along a segment, run forth and back.** Let `h` be a `C²` function with `h 0 = 0`
and `h (1 / 2) = 1`. Transport from `0` to `1 / 2` along `t ↦ γ (a + (c - a) * h t)`, read in two
trivializations, is transport along `γ` from `a` to `c`, read in the same trivializations. -/
theorem parallelTransportIn_comp_add_mul_half (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (h₀ : h 0 = 0) (h₁ : h (1 / 2) = 1) (a c : ℝ)
    (e e' : Trivialization Z f) :
    hD.parallelTransportIn e e' (fun t ↦ γ (a + (c - a) * h t)) 0 (1 / 2) =
      hD.parallelTransportIn e e' γ a c := by
  have := hD.parallelTransportIn_comp hn hf hfp hγ (φ := fun t ↦ a + (c - a) * h t)
    (contDiff_const.add (contDiff_const.mul hh)) e e' 0 (1 / 2)
  rwa [comp_def, h₀, h₁, mul_zero, add_zero, mul_one, add_sub_cancel] at this

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space P] [FiniteDimensional ℝ F]
  [IsManifold J ∞ B] [J.Boundaryless] [T2Space B] in
/-- Transport from a time to itself, read twice in the same trivialization, is the identity. -/
@[simp]
theorem parallelTransportIn_self {e : Trivialization Z f} {γ : ℝ → B} {s : ℝ}
    (hs : γ s ∈ e.baseSet) (v : Z) : hD.parallelTransportIn e e γ s s v = v := by
  rw [parallelTransportIn_def, parallelTransport_self, e.apply_symm_apply' hs]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ F]
  [J.Boundaryless] [T2Space B] in
/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a `C²` map `f : P → B`. Transport along
the constant curve at a point `b` of the base set of `e`, read twice in `e`, is the identity. -/
theorem parallelTransportIn_const (hn : 1 ≤ n) (hf : ContMDiff I J 2 f) {e : Trivialization Z f}
    {b : B} (hb : b ∈ e.baseSet) (s t : ℝ) (v : Z) :
    hD.parallelTransportIn e e (fun _ ↦ b) s t v = v := by
  rw [parallelTransportIn_def, hD.parallelTransport_const (mod_cast hn) hf,
    e.apply_symm_apply' hb]

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and
`γ` a `C^(n+1)` curve in `B`. The transport along `γ` from `s` to `t` of a point over `γ s` lies
in the source of every trivialization of `f` whose base set contains `γ t`. -/
theorem parallelTransport_mem_source (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {s : ℝ} {x : P}
    (hx : f x = γ s) {e : Trivialization Z f} {t : ℝ} (ht : γ t ∈ e.baseSet) :
    hD.parallelTransport γ s t x ∈ e.source :=
  e.mem_source.2 (hD.apply_parallelTransport hn hf hfp hγ hx t ▸ ht)

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and
`γ` a `C^(n+1)` curve in `B`. If `γ s ∈ e.baseSet` and `γ t ∈ e'.baseSet`, the point of the fibre
over `γ t` with coordinate `hD.parallelTransportIn e e' γ s t v` in `e'` is the transport from `s`
to `t` of the point of the fibre over `γ s` with coordinate `v` in `e`. -/
theorem fiberInclusionMap_parallelTransportIn (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    {e e' : Trivialization Z f} {s t : ℝ} (hs : γ s ∈ e.baseSet) (ht : γ t ∈ e'.baseSet)
    (v : Z) :
    e'.fiberInclusionMap ht (hD.parallelTransportIn e e' γ s t v) =
      hD.parallelTransport γ s t (e.fiberInclusionMap hs v) := by
  have hy := hD.apply_parallelTransport hn hf hfp hγ (e.proj_symm_apply' (x := v) hs) t
  rw [parallelTransportIn_def, e.fiberInclusionMap_apply hs, e'.fiberInclusionMap_apply ht, ← hy,
    e'.symm_apply_mk_proj
      (hD.parallelTransport_mem_source hn hf hfp hγ (e.proj_symm_apply' hs) ht)]

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and
`γ₁` a `C^(n+1)` curve in `B`. Let `γ₂` be a curve in `B` with `γ₁ t = γ₂ t'`, and suppose
`γ₁ s ∈ e.baseSet` and `γ₂ t' ∈ e'.baseSet`. Transport along `γ₁` from `s` to `t` read in `e` and
`e'`, followed by transport along `γ₂` from `t'` to `u` read in `e'` and `e''`, sends `v` to the
second coordinate in `e''` of the point obtained from the point with coordinates `(γ₁ s, v)` in
`e` by transport along `γ₁` from `s` to `t` and then along `γ₂` from `t'` to `u`. -/
theorem parallelTransportIn_parallelTransportIn_of_eq (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₁)
    {e e' : Trivialization Z f} (e'' : Trivialization Z f) {s t t' u : ℝ}
    (h : γ₁ t = γ₂ t') (hs : γ₁ s ∈ e.baseSet) (ht : γ₂ t' ∈ e'.baseSet) (v : Z) :
    hD.parallelTransportIn e' e'' γ₂ t' u (hD.parallelTransportIn e e' γ₁ s t v) =
      (e'' (hD.parallelTransport γ₂ t' u
        (hD.parallelTransport γ₁ s t (e.toOpenPartialHomeomorph.symm (γ₁ s, v))))).2 := by
  have ht₁ : γ₁ t ∈ e'.baseSet := h ▸ ht
  rw [hD.parallelTransportIn_def e' e'' γ₂, ← h, ← e'.fiberInclusionMap_apply ht₁,
    hD.fiberInclusionMap_parallelTransportIn hn hf hfp hγ₁ hs ht₁, e.fiberInclusionMap_apply hs]

/-- Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and
`γ` a `C^(n+1)` curve in `B`. If `γ s ∈ e.baseSet` and `γ t ∈ e'.baseSet`, transport from `s` to
`t` read in `e` and `e'`, followed by transport from `t` to `u` read in `e'` and `e''`, is
transport from `s` to `u` read in `e` and `e''`. -/
theorem parallelTransportIn_parallelTransportIn (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    {e e' : Trivialization Z f} (e'' : Trivialization Z f) {s t : ℝ} (hs : γ s ∈ e.baseSet)
    (ht : γ t ∈ e'.baseSet) (u : ℝ) (v : Z) :
    hD.parallelTransportIn e' e'' γ t u (hD.parallelTransportIn e e' γ s t v) =
      hD.parallelTransportIn e e'' γ s u v := by
  rw [hD.parallelTransportIn_parallelTransportIn_of_eq hn hf hfp hγ e'' rfl hs ht,
    hD.parallelTransport_parallelTransport hn hf hfp hγ (e.proj_symm_apply' hs),
    parallelTransportIn_def]

/-- **Transport along a concatenation, read in trivializations.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and `γ₁ γ₂` two `C^(n+1)` curves in
`B`, the first equal to `y` on `[1, ∞)` and the second equal to `y` on `(-∞, 0]`. Let `e` and `e'`
be trivializations of `f` whose base sets contain `γ₁ 0` and `y`. For every trivialization `e''`,
transport along the concatenation `TauCeti.curveConcat γ₁ γ₂` from `0` to `1`, read in `e` and
`e''`, is transport along `γ₁` from `0` to `1` read in `e` and `e'`, followed by transport along
`γ₂` from `0` to `1` read in `e'` and `e''`. -/
theorem parallelTransportIn_curveConcat (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₂) {y : B} (h₁ : ∀ t, 1 ≤ t → γ₁ t = y)
    (h₂ : ∀ t ≤ 0, γ₂ t = y) {e e' : Trivialization Z f} (e'' : Trivialization Z f)
    (hs : γ₁ 0 ∈ e.baseSet) (hy : y ∈ e'.baseSet) :
    hD.parallelTransportIn e e'' (curveConcat γ₁ γ₂) 0 1 =
      hD.parallelTransportIn e' e'' γ₂ 0 1 ∘ hD.parallelTransportIn e e' γ₁ 0 1 := by
  funext v
  rw [comp_apply, hD.parallelTransportIn_parallelTransportIn_of_eq hn hf hfp hγ₁ e''
      ((h₁ 1 le_rfl).trans (h₂ 0 le_rfl).symm) hs ((h₂ 0 le_rfl).symm ▸ hy),
    parallelTransportIn_def, curveConcat_zero,
    hD.parallelTransport_curveConcat hn hf hfp hγ₁ hγ₂ h₁ h₂ (e.proj_symm_apply' hs)]

/-- **Transport along two joined curves, flattened at their ends, read in trivializations.** Let
`D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and `γ₁ γ₂`
two `C^(n+1)` curves in `B` with `γ₁ 1 = γ₂ 0`. Let `e` and `e'` be trivializations of `f` whose
base sets contain `γ₁ 0` and `γ₂ 0`. For every trivialization `e''`, transport from `0` to `1`
along the concatenation of `γ₁ ∘ Real.smoothTransition` and `γ₂ ∘ Real.smoothTransition`, read in
`e` and `e''`, is transport along `γ₁` from `0` to `1` read in `e` and `e'`, followed by transport
along `γ₂` from `0` to `1` read in `e'` and `e''`. -/
theorem parallelTransportIn_curveConcat_comp_smoothTransition (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ₁ γ₂ : ℝ → B}
    (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₁) (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₂)
    (h : γ₁ 1 = γ₂ 0) {e e' : Trivialization Z f} (e'' : Trivialization Z f)
    (hs : γ₁ 0 ∈ e.baseSet) (hy : γ₂ 0 ∈ e'.baseSet) :
    hD.parallelTransportIn e e''
        (curveConcat (γ₁ ∘ Real.smoothTransition) (γ₂ ∘ Real.smoothTransition)) 0 1 =
      hD.parallelTransportIn e' e'' γ₂ 0 1 ∘ hD.parallelTransportIn e e' γ₁ 0 1 := by
  funext v
  rw [comp_apply, hD.parallelTransportIn_parallelTransportIn_of_eq hn hf hfp hγ₁ e'' h hs hy,
    parallelTransportIn_def, curveConcat_zero, comp_apply, Real.smoothTransition.zero,
    hD.parallelTransport_curveConcat_comp_smoothTransition hn hf hfp hγ₁ hγ₂ h
      (e.proj_symm_apply' hs)]

/-- **Transport around a loop concatenation, read in trivializations.** Let `D` be a `C^n`
Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B`, and `γ₁ γ₂` two `C^(n+1)`
curves in `B` with `γ₁ 1 = γ₂ 0` and `γ₂ 1 = γ₁ 0`. Let `e` and `e'` be trivializations of `f`
whose base sets contain `γ₁ 0` and `γ₂ 0`. For every trivialization `e''`, transport from `0` to
`1` along the loop concatenation `SymplecticGeometry.loopConcat γ₁ γ₂`, read in `e` and `e''`, is
transport along `γ₁` from `0` to `1` read in `e` and `e'`, followed by transport along `γ₂` from
`0` to `1` read in `e'` and `e''`. -/
theorem parallelTransportIn_loopConcat (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ₁ γ₂ : ℝ → B} (hγ₁ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₁)
    (hγ₂ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ₂) (h₁ : γ₁ 1 = γ₂ 0) (h₂ : γ₂ 1 = γ₁ 0)
    {e e' : Trivialization Z f} (e'' : Trivialization Z f) (hs : γ₁ 0 ∈ e.baseSet)
    (hy : γ₂ 0 ∈ e'.baseSet) :
    hD.parallelTransportIn e e'' (SymplecticGeometry.loopConcat γ₁ γ₂) 0 1 =
      hD.parallelTransportIn e' e'' γ₂ 0 1 ∘ hD.parallelTransportIn e e' γ₁ 0 1 := by
  have hφ₁ {k : ℕ∞} : ContDiff ℝ k fun r : ℝ ↦ Real.smoothTransition (2 * r - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  have hφ₂ {k : ℕ∞} : ContDiff ℝ k fun r : ℝ ↦ Real.smoothTransition (2 * r) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  rw [hD.parallelTransportIn_congr
      ((SymplecticGeometry.eqOn_loopConcat h₂).mono (uIcc_of_le zero_le_one).subset),
    hD.parallelTransportIn_curveConcat hn hf hfp (hγ₁.comp hφ₁.contMDiff) (hγ₂.comp hφ₂.contMDiff)
      (y := γ₁ 1) (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.one_of_one_le (by linarith)])
      (fun t ht ↦ by rw [comp_apply, Real.smoothTransition.zero_of_nonpos (by linarith), h₁]) e''
      (by rwa [comp_apply, Real.smoothTransition.zero_of_nonpos (by norm_num)]) (h₁ ▸ hy),
    hD.parallelTransportIn_comp hn hf hfp hγ₁ hφ₁, hD.parallelTransportIn_comp hn hf hfp hγ₂ hφ₂]
  norm_num [Real.smoothTransition.zero_of_nonpos, Real.smoothTransition.one_of_one_le]

/-- **Smoothness of transport in trivializations, in a family of curves and in its two times.**
Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of
finite-dimensional boundaryless Hausdorff manifolds, `U` an open set of a manifold `N` of the same
kind, `Γ : N × ℝ → B` a family of curves that is `C^(n+1)` on `U ×ˢ univ`, and `e`, `e'`
trivializations of `f` with fibre `Z`, the inverse of `e` being `C^n` on its target and `e'` being
`C^n` on its source. The map `((a, s, t), v) ↦` transport of `v` along `u ↦ Γ (a, u)` from `s` to
`t`, read in `e` and `e'`, is `C^n` on the set of points with `a ∈ U`, `Γ (a, s) ∈ e.baseSet` and
`Γ (a, t) ∈ e'.baseSet`. -/
theorem contMDiffOn_parallelTransportIn_param_times (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {U : Set N} (hU : IsOpen U) {Γ : N × ℝ → B}
    (hΓ : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ (U ×ˢ univ)) {e e' : Trivialization Z f}
    (he : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source) :
    ContMDiffOn ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod IZ) IZ n
      (fun p : (N × ℝ × ℝ) × Z ↦
        hD.parallelTransportIn e e' (fun u ↦ Γ (p.1.1, u)) p.1.2.1 p.1.2.2 p.2)
      {p | p.1.1 ∈ U ∧ Γ (p.1.1, p.1.2.1) ∈ e.baseSet ∧ Γ (p.1.1, p.1.2.2) ∈ e'.baseSet} := by
  have hT := hD.contMDiffOn_parallelTransport_param_times hn hf hfp hU hΓ
  -- The curve `u ↦ Γ (a, u)`, for `a ∈ U`.
  have hslice {a : N} (ha : a ∈ U) : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) fun u ↦ Γ (a, u) :=
    hΓ.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) fun _ ↦ ⟨ha, mem_univ _⟩
  -- The point with coordinates `(Γ (a, s), v)` in `e`, at the parameter `(a, s, t)`.
  have hΓs : ContMDiffOn ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod IZ) (J.prod IZ) n
      (fun p : (N × ℝ × ℝ) × Z ↦ (Γ (p.1.1, p.1.2.1), p.2))
      {p | p.1.1 ∈ U ∧ Γ (p.1.1, p.1.2.1) ∈ e.baseSet ∧ Γ (p.1.1, p.1.2.2) ∈ e'.baseSet} := by
    have hΓ' : ContMDiffOn ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod IZ) J n
        (fun p : (N × ℝ × ℝ) × Z ↦ Γ (p.1.1, p.1.2.1)) {p | p.1.1 ∈ U} :=
      (hΓ.of_le (by simp)).comp (contMDiff_fst.fst.prodMk
        (contDiff_fst.contMDiff.comp contMDiff_fst.snd)).contMDiffOn fun _ hp ↦ ⟨hp, mem_univ _⟩
    exact (hΓ'.prodMk contMDiffOn_snd).mono fun _ hp ↦ hp.1
  have hg : ContMDiffOn ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod IZ) ((IN.prod 𝓘(ℝ, ℝ × ℝ)).prod I) n
      (fun p : (N × ℝ × ℝ) × Z ↦ (p.1, e.toOpenPartialHomeomorph.symm (Γ (p.1.1, p.1.2.1), p.2)))
      {p | p.1.1 ∈ U ∧ Γ (p.1.1, p.1.2.1) ∈ e.baseSet ∧ Γ (p.1.1, p.1.2.2) ∈ e'.baseSet} :=
    contMDiffOn_fst.prodMk (he.comp hΓs fun p hp ↦ e.mem_target.2 hp.2.1)
  have hx {p : (N × ℝ × ℝ) × Z} (hp : Γ (p.1.1, p.1.2.1) ∈ e.baseSet) :
      f (e.toOpenPartialHomeomorph.symm (Γ (p.1.1, p.1.2.1), p.2)) = Γ (p.1.1, p.1.2.1) :=
    e.proj_symm_apply' hp
  have h₁ := hT.comp hg fun p hp ↦ ⟨hp.1, hx hp.2.1⟩
  have h₂ := he'.comp h₁ fun p hp ↦
    hD.parallelTransport_mem_source hn hf hfp (hslice hp.1) (hx hp.2.1) hp.2.2
  exact (contMDiff_snd.comp_contMDiffOn h₂).congr fun p _ ↦ by
    simp only [comp_apply, parallelTransportIn_def]

/-- **Smoothness of transport in trivializations, in a family of curves and in its final time.**
Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of
finite-dimensional boundaryless Hausdorff manifolds, `U` an open set of a manifold `N` of the same
kind, `Γ : N × ℝ → B` a family of curves that is `C^(n+1)` on `U ×ˢ univ`, and `e`, `e'`
trivializations of `f` with fibre `Z`, the inverse of `e` being `C^n` on its target and `e'` being
`C^n` on its source. The map `((a, t), v) ↦` transport of `v` along `u ↦ Γ (a, u)` from `s` to
`t`, read in `e` and `e'`, is `C^n` on the set of points with `a ∈ U`, `Γ (a, s) ∈ e.baseSet` and
`Γ (a, t) ∈ e'.baseSet`. -/
theorem contMDiffOn_parallelTransportIn_param_endTime (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {U : Set N} (hU : IsOpen U)
    {Γ : N × ℝ → B} (hΓ : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ (U ×ˢ univ))
    {e e' : Trivialization Z f}
    (he : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source) (s : ℝ) :
    ContMDiffOn ((IN.prod 𝓘(ℝ, ℝ)).prod IZ) IZ n
      (fun p : (N × ℝ) × Z ↦ hD.parallelTransportIn e e' (fun u ↦ Γ (p.1.1, u)) s p.1.2 p.2)
      {p | p.1.1 ∈ U ∧ Γ (p.1.1, s) ∈ e.baseSet ∧ Γ (p.1.1, p.1.2) ∈ e'.baseSet} :=
  (hD.contMDiffOn_parallelTransportIn_param_times hn hf hfp hU hΓ he he').comp
    ((contMDiff_fst.fst.prodMk (contMDiff_const.prodMk_space contMDiff_fst.snd)).prodMk
      contMDiff_snd).contMDiffOn fun _ hp ↦ hp

/-- **Smoothness of transport in trivializations in its final time.** Let `D` be a `C^n`
Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, `γ` a `C^(n+1)` curve in `B`, and `e`, `e'` trivializations of
`f` with fibre `Z`, the inverse of `e` being `C^n` on its target and `e'` being `C^n` on its
source. If `γ s ∈ e.baseSet`, the map `(t, v) ↦` transport of `v` along `γ` from `s` to `t`, read
in `e` and `e'`, is `C^n` on the set of pairs with `γ t ∈ e'.baseSet`. -/
theorem contMDiffOn_parallelTransportIn_endTime (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    {e e' : Trivialization Z f}
    (he : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source) {s : ℝ} (hs : γ s ∈ e.baseSet) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod IZ) IZ n (fun p : ℝ × Z ↦ hD.parallelTransportIn e e' γ s p.1 p.2)
      {p | γ p.1 ∈ e'.baseSet} :=
  (hD.contMDiffOn_parallelTransportIn_param_endTime (IN := 𝓘(ℝ, ℝ)) (N := ℝ) hn hf hfp
    isOpen_univ (Γ := fun p ↦ γ p.2) (hγ.comp contMDiff_snd).contMDiffOn he he' s).comp
    (((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun _ hp ↦ ⟨mem_univ _, hs, hp⟩

/-- **Smoothness of transport in trivializations, in a family of curves.** Let `D` be a `C^n`
Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, `U` an open set of a manifold `N` of the same kind,
`Γ : N × ℝ → B` a family of curves that is `C^(n+1)` on `U ×ˢ univ`, and `e`, `e'`
trivializations of `f` with fibre `Z`, the inverse of `e` being `C^n` on its target and `e'` being
`C^n` on its source. The map `(a, v) ↦` transport of `v` along `u ↦ Γ (a, u)` from `s` to `t`,
read in `e` and `e'`, is `C^n` on the set of pairs with `a ∈ U`, `Γ (a, s) ∈ e.baseSet` and
`Γ (a, t) ∈ e'.baseSet`. -/
theorem contMDiffOn_parallelTransportIn_param (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {U : Set N} (hU : IsOpen U) {Γ : N × ℝ → B}
    (hΓ : ContMDiffOn (IN.prod 𝓘(ℝ, ℝ)) J (n + 1) Γ (U ×ˢ univ)) {e e' : Trivialization Z f}
    (he : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source) (s t : ℝ) :
    ContMDiffOn (IN.prod IZ) IZ n
      (fun p : N × Z ↦ hD.parallelTransportIn e e' (fun u ↦ Γ (p.1, u)) s t p.2)
      {p | p.1 ∈ U ∧ Γ (p.1, s) ∈ e.baseSet ∧ Γ (p.1, t) ∈ e'.baseSet} :=
  (hD.contMDiffOn_parallelTransportIn_param_times hn hf hfp hU hΓ he he').comp
    ((contMDiff_fst.prodMk (contMDiff_const (c := (s, t)))).prodMk contMDiff_snd).contMDiffOn
    fun _ hp ↦ hp

/-- **Smoothness of transport in trivializations.** Let `D` be a `C^n` Ehresmann connection,
`1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless Hausdorff
manifolds, `γ` a `C^(n+1)` curve in `B`, and `e`, `e'` trivializations of `f` with fibre `Z`, the
inverse of `e` being `C^n` on its target and `e'` being `C^n` on its source. If
`γ s ∈ e.baseSet` and `γ t ∈ e'.baseSet`, transport from `s` to `t` read in `e` and `e'` is a
`C^n` map of `Z`. -/
theorem contMDiff_parallelTransportIn (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    {e e' : Trivialization Z f}
    (he : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source) {s t : ℝ} (hs : γ s ∈ e.baseSet)
    (ht : γ t ∈ e'.baseSet) : ContMDiff IZ IZ n (hD.parallelTransportIn e e' γ s t) :=
  (hD.contMDiffOn_parallelTransportIn_param (IN := 𝓘(ℝ, ℝ)) (N := ℝ) hn hf hfp isOpen_univ
    (Γ := fun p ↦ γ p.2) (hγ.comp contMDiff_snd).contMDiffOn he he' s t).comp_contMDiff
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id) fun _ ↦ ⟨mem_univ _, hs, ht⟩

/-- **Parallel transport in trivializations as a diffeomorphism.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless
Hausdorff manifolds, `γ` a `C^(n+1)` curve in `B`, and `e`, `e'` trivializations of `f` with fibre
`Z`, each `C^n` on its source with a `C^n` inverse on its target. If `γ s ∈ e.baseSet` and
`γ t ∈ e'.baseSet`, transport from `s` to `t` read in `e` and `e'` is a `C^n` diffeomorphism of
`Z`, whose inverse is transport from `t` to `s` read in `e'` and `e`. For a loop at `b` and
`e = e'`, it is the holonomy of the loop read in `e`. -/
def parallelTransportInDiffeomorph (e e' : Trivialization Z f) (γ : ℝ → B) (s t : ℝ)
    (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (he : ContMDiffOn I (J.prod IZ) n e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source)
    (he'_symm : ContMDiffOn (J.prod IZ) I n e'.toOpenPartialHomeomorph.symm e'.target)
    (hs : γ s ∈ e.baseSet) (ht : γ t ∈ e'.baseSet) : Z ≃ₘ^n⟮IZ, IZ⟯ Z where
  toFun := hD.parallelTransportIn e e' γ s t
  invFun := hD.parallelTransportIn e' e γ t s
  left_inv v := by
    rw [hD.parallelTransportIn_parallelTransportIn hn hf hfp hγ e hs ht,
      parallelTransportIn_self _ hs]
  right_inv v := by
    rw [hD.parallelTransportIn_parallelTransportIn hn hf hfp hγ e' ht hs,
      parallelTransportIn_self _ ht]
  contMDiff_toFun := hD.contMDiff_parallelTransportIn hn hf hfp hγ he_symm he' hs ht
  contMDiff_invFun := hD.contMDiff_parallelTransportIn hn hf hfp hγ he'_symm he ht hs

/-- The diffeomorphism `parallelTransportInDiffeomorph` is the map `parallelTransportIn`. -/
@[simp]
theorem coe_parallelTransportInDiffeomorph (e e' : Trivialization Z f) (γ : ℝ → B) (s t : ℝ)
    (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (he : ContMDiffOn I (J.prod IZ) n e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source)
    (he'_symm : ContMDiffOn (J.prod IZ) I n e'.toOpenPartialHomeomorph.symm e'.target)
    (hs : γ s ∈ e.baseSet) (ht : γ t ∈ e'.baseSet) :
    ⇑(hD.parallelTransportInDiffeomorph e e' γ s t hn hf hfp hγ he he_symm he' he'_symm hs ht) =
      hD.parallelTransportIn e e' γ s t :=
  (rfl)

/-- The inverse of transport from `s` to `t` read in `e` and `e'` is transport from `t` to `s`
read in `e'` and `e`. -/
@[simp]
theorem symm_parallelTransportInDiffeomorph (e e' : Trivialization Z f) (γ : ℝ → B) (s t : ℝ)
    (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (he : ContMDiffOn I (J.prod IZ) n e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source)
    (he'_symm : ContMDiffOn (J.prod IZ) I n e'.toOpenPartialHomeomorph.symm e'.target)
    (hs : γ s ∈ e.baseSet) (ht : γ t ∈ e'.baseSet) :
    (hD.parallelTransportInDiffeomorph e e' γ s t hn hf hfp hγ he he_symm he' he'_symm hs ht).symm =
      hD.parallelTransportInDiffeomorph e' e γ t s hn hf hfp hγ he' he'_symm he he_symm ht hs :=
  (rfl)

/-- A set of diffeomorphisms of the model fibre contains some diffeomorphism whose underlying map
is transport from `s` to `t` read in `e` and `e'` exactly when it contains the diffeomorphism
`parallelTransportInDiffeomorph`. -/
theorem exists_mem_coe_eq_parallelTransportIn_iff (e e' : Trivialization Z f) (γ : ℝ → B)
    (s t : ℝ) (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (he : ContMDiffOn I (J.prod IZ) n e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source)
    (he'_symm : ContMDiffOn (J.prod IZ) I n e'.toOpenPartialHomeomorph.symm e'.target)
    (hs : γ s ∈ e.baseSet) (ht : γ t ∈ e'.baseSet) (S : Set (Z ≃ₘ^n⟮IZ, IZ⟯ Z)) :
    (∃ φ ∈ S, ⇑φ = hD.parallelTransportIn e e' γ s t) ↔
      hD.parallelTransportInDiffeomorph e e' γ s t hn hf hfp hγ he he_symm he' he'_symm hs ht ∈
        S :=
  ⟨fun ⟨_, hφ, h⟩ ↦
      DFunLike.coe_injective (h.trans (coe_parallelTransportInDiffeomorph ..).symm) ▸ hφ,
    fun h ↦ ⟨_, h, coe_parallelTransportInDiffeomorph ..⟩⟩

/-- Transport from a time to itself, read twice in the same trivialization, is the identity
diffeomorphism of the model fibre. -/
@[simp]
theorem parallelTransportInDiffeomorph_self (e : Trivialization Z f) (γ : ℝ → B) (s : ℝ)
    (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (he : ContMDiffOn I (J.prod IZ) n e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (hs : γ s ∈ e.baseSet) :
    hD.parallelTransportInDiffeomorph e e γ s s hn hf hfp hγ he he_symm he he_symm hs hs = 1 :=
  DFunLike.ext _ _ (hD.parallelTransportIn_self hs)

/-- Transport from `s` to `t` read in `e` and `e'`, followed by transport from `t` to `u` read in
`e'` and `e''`, is transport from `s` to `u` read in `e` and `e''`, as diffeomorphisms of the
model fibre. -/
@[simp]
theorem parallelTransportInDiffeomorph_mul_parallelTransportInDiffeomorph
    (e e' e'' : Trivialization Z f) (γ : ℝ → B) (s t u : ℝ) (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    (he : ContMDiffOn I (J.prod IZ) n e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source)
    (he'_symm : ContMDiffOn (J.prod IZ) I n e'.toOpenPartialHomeomorph.symm e'.target)
    (he'' : ContMDiffOn I (J.prod IZ) n e'' e''.source)
    (he''_symm : ContMDiffOn (J.prod IZ) I n e''.toOpenPartialHomeomorph.symm e''.target)
    (hs : γ s ∈ e.baseSet) (ht : γ t ∈ e'.baseSet) (hu : γ u ∈ e''.baseSet) :
    hD.parallelTransportInDiffeomorph e' e'' γ t u hn hf hfp hγ he' he'_symm he'' he''_symm ht hu *
        hD.parallelTransportInDiffeomorph e e' γ s t hn hf hfp hγ he he_symm he' he'_symm hs ht =
      hD.parallelTransportInDiffeomorph e e'' γ s u hn hf hfp hγ he he_symm he'' he''_symm hs hu :=
  DFunLike.ext _ _ (hD.parallelTransportIn_parallelTransportIn hn hf hfp hγ e'' hs ht u)

/-- **Change of trivializations.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper
`C^(n+1)` map `f : P → B`, and `γ` a `C^(n+1)` curve in `B`. If `γ s` lies in the base sets of `e`
and `e₂`, and `γ t` in that of `e'`, transport from `s` to `t` read in `e₂` and `e₂'` is
transport read in `e` and `e'`, conjugated by the coordinate changes from `e₂` to `e` at `γ s` and
from `e'` to `e₂'` at `γ t`. -/
theorem parallelTransportIn_coordChange (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    {e e' e₂ e₂' : Trivialization Z f} {s t : ℝ} (hs : γ s ∈ e.baseSet)
    (hs₂ : γ s ∈ e₂.baseSet) (ht : γ t ∈ e'.baseSet) (v : Z) :
    hD.parallelTransportIn e₂ e₂' γ s t v =
      e'.coordChange e₂' (γ t) (hD.parallelTransportIn e e' γ s t (e₂.coordChange e (γ s) v)) := by
  rw [hD.parallelTransportIn_def e, ← e.fiberInclusionMap_apply hs,
    e₂.fiberInclusionMap_coordChange e hs₂ hs, e₂.fiberInclusionMap_apply hs₂]
  have hy := hD.apply_parallelTransport hn hf hfp hγ (e₂.proj_symm_apply' (x := v) hs₂) t
  rw [← hy, e'.coordChange_apply_snd e₂' (hy ▸ ht), parallelTransportIn_def]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space P] [FiniteDimensional ℝ F]
  [IsManifold J ∞ B] [J.Boundaryless] [T2Space B] in
/-- **Change of the start trivialization.** For any curve `γ` with `γ s` in the base sets of `e`
and `e₂`, transport along `γ` from `s` to `t` read in `e₂` and `e'` is the coordinate change from
`e₂` to `e` at `γ s` followed by transport read in `e` and `e'`. -/
theorem parallelTransportIn_coordChange_left {γ : ℝ → B} {e e' e₂ : Trivialization Z f}
    {s t : ℝ} (hs : γ s ∈ e.baseSet) (hs₂ : γ s ∈ e₂.baseSet) (v : Z) :
    hD.parallelTransportIn e₂ e' γ s t v =
      hD.parallelTransportIn e e' γ s t (e₂.coordChange e (γ s) v) := by
  rw [parallelTransportIn_def, parallelTransportIn_def, e₂.symm_apply_mk_coordChange e hs₂ hs]

/-- **Holonomy conjugated by a path.** Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a
proper `C^(n+1)` map `f : P → B`, `γ` a `C^m` curve in `B`, `n + 1 ≤ m`, with `γ 1 = γ 0`, and
`c` a `C^m` curve with `c 1 = γ 0`. For trivializations `e` and `e'` whose base sets contain
`c 0` and `γ 0`, there is a `C^m` curve `δ`, `1`-periodic with `δ 0 = c 0`, such that transport
along `c` from `0` to `1`, read in `e` and `e'`, takes the holonomy of `δ` read in `e` to the
holonomy of `γ` read in `e'`: `δ` runs along `c`, around `γ` and back along `c`. -/
theorem exists_periodic_parallelTransportIn_eq (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {m : ℕ∞} (hnm : n + 1 ≤ m) {c γ : ℝ → B}
    (hc : ContMDiff 𝓘(ℝ, ℝ) J m c) (hγ : ContMDiff 𝓘(ℝ, ℝ) J m γ) (hγ₁ : γ 1 = γ 0)
    (hcγ : c 1 = γ 0) {e e' : Trivialization Z f} (he : c 0 ∈ e.baseSet)
    (he' : γ 0 ∈ e'.baseSet) :
    ∃ δ : ℝ → B, ContMDiff 𝓘(ℝ, ℝ) J m δ ∧ Periodic δ 1 ∧ δ 0 = c 0 ∧
      ∀ v, hD.parallelTransportIn e e' c 0 1 (hD.parallelTransportIn e e δ 0 1 v) =
        hD.parallelTransportIn e' e' γ 0 1 (hD.parallelTransportIn e e' c 0 1 v) := by
  have hnm' : ((n + 1 : ℕ∞) : ℕ∞ω) ≤ m := mod_cast hnm
  have hc' := hc.of_le hnm'
  have hγ' := hγ.of_le hnm'
  obtain ⟨δ, hδ, hδp, hδ0, hδT⟩ :=
    hD.exists_periodic_parallelTransport_parallelTransport_eq hn hf hfp hnm hc hγ hγ₁ hcγ
  have hδ1 : δ 1 = c 0 := by simpa using (hδp 0).trans hδ0
  have hδe0 : δ 0 ∈ e.baseSet := hδ0 ▸ he
  have hδe1 : δ 1 ∈ e.baseSet := hδ1 ▸ he
  have hc1 : c 1 ∈ e'.baseSet := hcγ ▸ he'
  have hγ1 : γ 1 ∈ e'.baseSet := hγ₁ ▸ he'
  refine ⟨δ, hδ, hδp, hδ0, fun v ↦ (e'.leftInverse_snd_fiberInclusionMap hγ1).injective ?_⟩
  calc e'.fiberInclusionMap hγ1
        (hD.parallelTransportIn e e' c 0 1 (hD.parallelTransportIn e e δ 0 1 v))
      = hD.parallelTransport c 0 1
          (hD.parallelTransport δ 0 1 (e.fiberInclusionMap hδe0 v)) := by
        rw [e'.fiberInclusionMap_congr hγ1 hc1 (hγ₁.trans hcγ.symm),
          hD.fiberInclusionMap_parallelTransportIn hn hf hfp hc' he hc1,
          e.fiberInclusionMap_congr he hδe1 hδ1.symm,
          hD.fiberInclusionMap_parallelTransportIn hn hf hfp (hδ.of_le hnm') hδe0 hδe1]
    _ = hD.parallelTransport γ 0 1
          (hD.parallelTransport c 0 1 (e.fiberInclusionMap he v)) := by
        rw [e.fiberInclusionMap_congr hδe0 he hδ0]
        exact hδT _ (e.proj_fiberInclusionMap he v)
    _ = e'.fiberInclusionMap hγ1
          (hD.parallelTransportIn e' e' γ 0 1 (hD.parallelTransportIn e e' c 0 1 v)) := by
        rw [hD.fiberInclusionMap_parallelTransportIn hn hf hfp hγ' he' hγ1,
          e'.fiberInclusionMap_congr he' hc1 hcγ.symm,
          hD.fiberInclusionMap_parallelTransportIn hn hf hfp hc' he hc1]

end Trivialization

end IsEhresmannConnection

end TauCeti

end
