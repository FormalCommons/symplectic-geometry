/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.Homotopy.AddCircle
public import SymplecticGeometry.Topology.Homotopy.ZerothHomotopy
public import TauCeti.Geometry.Manifold.Flow.Periodic
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Path
public import TauCeti.Topology.Homotopy.AddCircle
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Regularity
import SymplecticGeometry.Geometry.Manifold.Flow.TimeDependent
import SymplecticGeometry.Geometry.Manifold.MFDeriv.FixedPoint

/-!
# Periodic solutions are fixed by the flow over one period

For a `C¹` time-dependent vector field `X` on a boundaryless manifold and a `T`-periodic solution
`γ` of `X` (Tau Ceti's `TauCeti.periodicSolutions X T`), the flow of `X` from time `s + T` back to
time `s` fixes `γ s` (`TauCeti.timeDependentFlowOf_add_period_apply_of_mem_periodicSolutions`).
At `s = 0` this says that the return map `φ_{T, 0}` fixes `γ 0`
(`TauCeti.timeDependentFlowOf_period_zero_apply_of_mem_periodicSolutions`). Tau Ceti's
`TauCeti.periodicSolutionsEquivFixedPoints` gives the converse correspondence for the forward
flow of a periodic field; here neither `X` need be periodic nor the flow be complete.

A periodic solution of a `C^n` field is moreover a `C^n` curve
(`TauCeti.contMDiff_of_mem_periodicSolutions`), by Tau Ceti's
`TauCeti.contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent`.

A `T`-periodic solution, contractible or not, is a loop on the circle `AddCircle T`
(`TauCeti.periodicSolutionLoop`, Tau Ceti's `Function.Periodic.liftContinuousMap` of it), which
sends the class of `t` to `γ t`; read on the real line it solves the equation of `γ`
(`TauCeti.hasMFDerivAt_periodicSolutionLoop_coe`) and is as smooth as the field
(`TauCeti.contMDiff_periodicSolutionLoop_coe`). For a contractible `1`-periodic solution, its
loop read back on the unit interval by Tau Ceti's `ContinuousMap.toLoop` is Tau Ceti's
`TauCeti.orbitLoop` (`TauCeti.toLoop_periodicSolutionLoop_apply_eq_orbitLoop`), by
`Function.Periodic.toLoop_liftContinuousMap_apply`, and `TauCeti.orbitLoop` read on the circle is
that loop (`TauCeti.toAddCircle_orbitLoop`). The loop of a contractible periodic solution is
null-homotopic (`TauCeti.nullhomotopic_periodicSolutionLoop`), and a periodic solution whose loop
is null-homotopic is contractible (`TauCeti.mem_contractiblePeriodicSolutions_iff_nullhomotopic`),
such as one whose loop lies in a class that contains a constant loop
(`TauCeti.mem_contractiblePeriodicSolutions_of_mk_eq`).

For a complete field, moving the constant path at `γ r` by the flow from time `r` gives the loop
of a `1`-periodic solution `γ` of any class on the unit interval
(`TauCeti.timeDependentFlowPathHomeomorph_const_eq_toLoop_periodicSolutionLoop`). This is Tau
Ceti's `TauCeti.timeDependentFlowPathHomeomorph_const_eq_orbitLoop`, with the same proof, for
solutions that need not be contractible.

For a `T`-periodic field with complete suspension on a manifold modelled on a complete space, the
return maps of `X` and of its time reversal `(t, x) ↦ -X (-t) x` have the same nondegenerate fixed
points (`TauCeti.isNondegenerateFixedPt_timeDependentFlowOf_neg_comp_neg_iff`). By Tau Ceti's
`TauCeti.timeDependentFlowOf_eq_timeDependentFlowOf_sub` and periodicity, the return map of the
reversed field is the flow of `X` from `T` back to `0`, the inverse of the return map of `X`, and
nondegeneracy passes to the inverse of a diffeomorphism
(`Diffeomorph.isNondegenerateFixedPt_symm_iff`). Tau Ceti's
`TauCeti.SymplecticForm.isNondegenerateFixedPt_timeDependentHamiltonianFlow_reverse` draws the
same conclusion for Hamiltonian fields on a symplectic vector space, by another proof, through the
linearized equation.
-/

public section

open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I 1 M] [BoundarylessManifold I M] {X : ℝ → (x : M) → TangentSpace I x} {T : ℝ}

omit [BoundarylessManifold I M] in
/-- **Flowing back over a period fixes a periodic orbit.** For a `C¹` time-dependent vector
field `X` and a `T`-periodic solution `γ`, flowing back over one period, from time `s + T` to time
`s`, fixes `γ s`. -/
theorem timeDependentFlowOf_add_period_apply_of_mem_periodicSolutions
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) (s : ℝ) :
    timeDependentFlowOf X (s + T) s (γ s) = γ s := by
  have h := timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt)
    (mem_periodicSolutions.1 hγ).1 (s + T) s
  rwa [periodic_of_mem_periodicSolutions hγ s] at h

omit [BoundarylessManifold I M] in
/-- **The return map fixes a periodic orbit.** For a `C¹` time-dependent vector field `X` and a
`T`-periodic solution `γ`, the flow from time `T` back to time `0` fixes `γ 0`. -/
theorem timeDependentFlowOf_period_zero_apply_of_mem_periodicSolutions
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) :
    timeDependentFlowOf X T 0 (γ 0) = γ 0 := by
  simpa only [zero_add] using timeDependentFlowOf_add_period_apply_of_mem_periodicSolutions hX hγ 0

omit [T2Space M] in
/-- **Periodic solutions are as smooth as the field.** On a boundaryless manifold, a `T`-periodic
solution `γ` of a time-dependent vector field `X` of class `C^n` is a `C^n` curve. -/
theorem contMDiff_of_mem_periodicSolutions {n : ℕ∞} [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {γ : ℝ → M} (hγ : γ ∈ periodicSolutions X T) : ContMDiff 𝓘(ℝ, ℝ) I n γ :=
  contMDiff_of_contMDiff_of_forall_hasMFDerivAt_timeDependent hX (mem_periodicSolutions.1 hγ).1


/-! ### The loop of a periodic solution on the circle -/

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- The **loop of a `T`-periodic solution** `γ`, of any free homotopy class, as a map from the
circle `AddCircle T`: the class of `t` goes to `γ t`. -/
def periodicSolutionLoop (γ : periodicSolutions X T) : C(AddCircle T, M) :=
  (periodic_of_mem_periodicSolutions γ.property).liftContinuousMap
    (continuous_of_mem_periodicSolutions γ.property)

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
theorem periodicSolutionLoop_def (γ : periodicSolutions X T) :
    periodicSolutionLoop γ = (periodic_of_mem_periodicSolutions γ.property).liftContinuousMap
      (continuous_of_mem_periodicSolutions γ.property) :=
  (rfl)

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- The loop of a periodic solution `γ` sends the class of `t` to `γ t`. -/
@[simp]
theorem periodicSolutionLoop_coe (γ : periodicSolutions X T) (t : ℝ) :
    periodicSolutionLoop γ t = γ.val t := by
  rw [periodicSolutionLoop_def, Function.Periodic.liftContinuousMap_apply]

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- The loop of a periodic solution that stays at a point `z` is the constant loop at `z`. -/
theorem periodicSolutionLoop_eq_const {γ : periodicSolutions X T} {z : M}
    (hγ : ∀ t, γ.val t = z) : periodicSolutionLoop γ = ContinuousMap.const (AddCircle T) z := by
  ext t
  induction t using QuotientAddGroup.induction_on with
  | H t => rw [periodicSolutionLoop_coe, hγ, ContinuousMap.const_apply]

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- The loop of a periodic solution `γ` of `X`, read on the real line, solves the equation of `γ`:
its derivative at `t` is `X t` at its value. -/
theorem hasMFDerivAt_periodicSolutionLoop_coe (γ : periodicSolutions X T) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun t : ℝ ↦ periodicSolutionLoop γ t) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (periodicSolutionLoop γ t))) := by
  have h := (mem_periodicSolutions.1 γ.property).1 t
  rwa [← funext (periodicSolutionLoop_coe γ)] at h

omit [T2Space M] in
/-- **The loop of a periodic solution is as smooth as the field.** On a boundaryless manifold, the
loop of a `T`-periodic solution `γ` of a time-dependent vector field `X` of class `C^n`, read on the
real line, is a `C^n` curve. -/
theorem contMDiff_periodicSolutionLoop_coe {n : ℕ∞} [IsManifold I n M]
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (γ : periodicSolutions X T) : ContMDiff 𝓘(ℝ, ℝ) I n fun t : ℝ ↦ periodicSolutionLoop γ t := by
  simpa only [periodicSolutionLoop_coe] using contMDiff_of_mem_periodicSolutions hX γ.property

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- The loop of a contractible `1`-periodic solution, read on `AddCircle 1` and back on the unit
interval, is Tau Ceti's `TauCeti.orbitLoop` of it. -/
theorem toLoop_periodicSolutionLoop_apply_eq_orbitLoop (γ : contractiblePeriodicSolutions X 1)
    (t : unitInterval) :
    (periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset γ)).toLoop t =
      orbitLoop γ t := by
  rw [periodicSolutionLoop_def, Function.Periodic.toLoop_liftContinuousMap_apply,
    Function.Periodic.loop_apply, zero_add, mul_one, orbitLoop_apply, Set.coe_inclusion]

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- Tau Ceti's loop `TauCeti.orbitLoop` of a contractible `1`-periodic solution, read on the circle
`AddCircle 1`, is the loop `TauCeti.periodicSolutionLoop` of the solution. -/
theorem toAddCircle_orbitLoop (γ : contractiblePeriodicSolutions X 1) :
    (orbitLoop γ).toAddCircle 1 =
      periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset γ) := by
  ext θ
  obtain ⟨t, rfl⟩ := AddCircle.surjective_ofUnitInterval θ
  rw [AddCircle.ofUnitInterval_apply, Path.toAddCircle_apply_mul, periodicSolutionLoop_coe,
    mul_one, orbitLoop_apply,
    Set.coe_inclusion contractiblePeriodicSolutions_subset]

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **The loop of a contractible periodic solution is null-homotopic**: for a contractible
`T`-periodic solution `γ`, the loop `TauCeti.periodicSolutionLoop` of `γ` on `AddCircle T` is
homotopic to a constant loop. -/
theorem nullhomotopic_periodicSolutionLoop (γ : contractiblePeriodicSolutions X T) :
    (periodicSolutionLoop
      (Set.inclusion contractiblePeriodicSolutions_subset γ)).Nullhomotopic := by
  obtain ⟨g, hg, hgγ⟩ := (mem_contractiblePeriodicSolutions.1 γ.property).2
  have hg' :
      g = periodicSolutionLoop (Set.inclusion contractiblePeriodicSolutions_subset γ) := by
    ext θ
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [hgγ, periodicSolutionLoop_coe, Set.coe_inclusion contractiblePeriodicSolutions_subset]
  exact hg' ▸ hg

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **A periodic solution is contractible exactly when its loop is null-homotopic**: a
`T`-periodic solution `γ` lies in `TauCeti.contractiblePeriodicSolutions X T` exactly when its
loop `TauCeti.periodicSolutionLoop γ` on `AddCircle T` is homotopic to a constant loop. -/
theorem mem_contractiblePeriodicSolutions_iff_nullhomotopic (γ : periodicSolutions X T) :
    γ.val ∈ contractiblePeriodicSolutions X T ↔ (periodicSolutionLoop γ).Nullhomotopic :=
  ⟨fun h ↦ nullhomotopic_periodicSolutionLoop ⟨γ.val, h⟩,
    fun h ↦ mem_contractiblePeriodicSolutions.2
      ⟨γ.property, periodicSolutionLoop γ, h, periodicSolutionLoop_coe γ⟩⟩

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **A periodic solution in a class of constant loops is contractible**: if the loop
`TauCeti.periodicSolutionLoop γ` of a `T`-periodic solution `γ` lies in a path component `c` of
the free loop space that contains a constant loop, then `γ` is contractible. -/
theorem mem_contractiblePeriodicSolutions_of_mk_eq {γ : periodicSolutions X T}
    {c : ZerothHomotopy C(AddCircle T, M)}
    (hc : c.ContainsConst)
    (h : ZerothHomotopy.mk (periodicSolutionLoop γ) = c) :
    γ.val ∈ contractiblePeriodicSolutions X T :=
  (mem_contractiblePeriodicSolutions_iff_nullhomotopic γ).2
    (ZerothHomotopy.containsConst_mk_iff.1 (h ▸ hc))

section Path

variable [CompleteSpace E] (hc : IsCompleteVectorField (timeDependentSuspensionField X))
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))

/-- **The loop of a periodic solution as a path moved by the flow.** For a `1`-periodic solution
`γ` of a complete field `X`, contractible or not, moving the constant path at `γ r` by the flow
from time `r` gives the loop of `γ` on the unit interval: the point `γ r` flows to `γ t` at every
time `t`. -/
theorem timeDependentFlowPathHomeomorph_const_eq_toLoop_periodicSolutionLoop (r : ℝ)
    (γ : periodicSolutions X 1) :
    timeDependentFlowPathHomeomorph hc hX r (ContinuousMap.const unitInterval (γ.val r)) =
      (periodicSolutionLoop γ).toLoop.toContinuousMap :=
  ContinuousMap.ext fun t ↦ by
    rw [timeDependentFlowPathHomeomorph_apply, ContinuousMap.const_apply, Path.coe_toContinuousMap,
      ContinuousMap.toLoop_apply, mul_one, periodicSolutionLoop_coe]
    exact timeDependentFlowOf_eq_of_forall_hasMFDerivAt (fun _ ↦ hX.contMDiffAt)
      (mem_periodicSolutions.1 γ.property).1 r t

end Path

section Reverse

variable [CompleteSpace E]

/-- **Reversing time preserves nondegenerate fixed points of the return map.** Let `X` be a
jointly `C¹`, `T`-periodic time-dependent vector field with complete suspension. Then `x` is a
nondegenerate fixed point of the return map `timeDependentFlowOf (fun t x ↦ -X (-t) x) 0 T` of the
reversed field exactly when it is one of the return map `timeDependentFlowOf X 0 T` of `X`: the
former is the inverse of the latter. -/
theorem isNondegenerateFixedPt_timeDependentFlowOf_neg_comp_neg_iff
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hc : IsCompleteVectorField (timeDependentSuspensionField X)) (hT : Function.Periodic X T)
    (x : M) :
    IsNondegenerateFixedPt I (timeDependentFlowOf (fun t x ↦ -X (-t) x) 0 T) x ↔
      IsNondegenerateFixedPt I (timeDependentFlowOf X 0 T) x := by
  set Φ := timeDependentFlowDiffeomorph hc le_rfl hX 0 T
  -- The reversed field flows from `0` to `T` as `X` flows from `0` to `-T`, that is, by
  -- periodicity, from `T` to `0`.
  have hrev : timeDependentFlowOf (fun t x ↦ -X (-t) x) 0 T = Φ.symm := funext fun y ↦ by
    rw [timeDependentFlowDiffeomorph_symm_apply,
      timeDependentFlowOf_eq_timeDependentFlowOf_sub hc hX
        (contMDiff_neg_comp_neg_timeDependentField hX) (θ := 0) (fun u y ↦ by rw [zero_sub]),
      ← timeDependentFlowOf_add_period_add_period hX hT, zero_sub, zero_sub, neg_zero, zero_add,
      neg_add_cancel]
  have hΦ : ⇑Φ = timeDependentFlowOf X 0 T :=
    funext (timeDependentFlowDiffeomorph_apply hc le_rfl hX 0 T)
  rw [hrev, Φ.isNondegenerateFixedPt_symm_iff one_ne_zero, hΦ]

end Reverse

end TauCeti
