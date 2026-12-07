/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
import SymplecticGeometry.Geometry.Manifold.VectorField.Pullback
import SymplecticGeometry.Geometry.Manifold.Flow.Basic

/-!
# Flows on open submanifolds

Let `X` be a `C¹` vector field on a Hausdorff boundaryless manifold `M`, `W` an open subset of
`M`, and `X'` a `C¹` vector field on the open submanifold `W`. The tangent spaces of `W` are those
of `M`, so it makes sense to ask that `X' y = X y` for the points `y` of `W` lying in an open set
`U`. This file shows that the two flows then agree along every trajectory segment on which the
fields agree.

* If the trajectory of `x ∈ W` under `X` stays in `U ∩ W` for the times between `0` and `t`, then
  the trajectory of `x` under `X'` is defined up to time `t`, and it is the same curve
  (`TauCeti.coe_flowOf_opens_eq_flowOf`).
* If the trajectory of `y ∈ W` under `X'` stays over `U` for the times between `0` and `t`, then
  the trajectory of `y` under `X` is defined up to time `t`, and it is the same curve
  (`TauCeti.flowOf_coe_eq_coe_flowOf_opens`).
* On a complete model space, if an integral curve of `X` on `[0, ∞)` stays in a set `S ⊆ W`,
  not necessarily open, over which `X'` agrees with `X`, then it is the trajectory of its
  initial point under `X'` at all times `t ≥ 0`
  (`TauCeti.coe_flowOf_opens_eq_of_isMIntegralCurveOn_Ici`). The curve, lifted to `W`, is an
  integral curve of `X'` on `[0, ∞)`, and `IsMIntegralCurveOn.flowOf_eq_of_Ici` concludes.

In the first two cases the segment lies in an open interval of times on which the trajectory
stays in the open set where the fields agree
(`TauCeti.exists_Ioo_forall_mem_flowDomain_and_flowOf_mem`, in
`SymplecticGeometry.Geometry.Manifold.Flow.Basic`). On that interval the trajectory, carried from
`W` to `M` by the inclusion or lifted from `M` to `W`, is an integral curve of the other field, by
`VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff`, since over `U` the field `X'` is the
restriction of `X` to `W`; uniqueness of maximal integral curves concludes.
The second comparison follows the proof of Tau Ceti's
`TauCeti.timeDependentFlowOf_restrict_opens`
(`TauCeti/Geometry/Manifold/Flow/TimeDependent/Opens.lean`),
where the field on the open set is the restriction of a time-dependent field on `M`; here the two
fields need only agree over `U`. Neither of these two needs a complete model space.

## Main results

* `TauCeti.coe_flowOf_opens_eq_flowOf`: a trajectory of `X` in `U ∩ W` is a trajectory of `X'`.
* `TauCeti.flowOf_coe_eq_coe_flowOf_opens`: a trajectory of `X'` over `U` is a trajectory of `X`.
* `TauCeti.coe_flowOf_opens_eq_of_isMIntegralCurveOn_Ici`: an integral curve of `X` on `[0, ∞)`
  in a set over which the fields agree is a forward trajectory of `X'`.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], on maximal flows of vector fields
  and the uniqueness of their integral curves.
-/

public section

open Set TopologicalSpace
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

variable {W : Opens M} {X : (x : M) → TangentSpace I x} {X' : (y : W) → TangentSpace I y}
  (hX : CMDiff 1 (fun y ↦ (⟨y, X y⟩ : TangentBundle I M)))
  (hX' : CMDiff 1 (fun y ↦ (⟨y, X' y⟩ : TangentBundle I W)))
  {U : Set M} (hU : IsOpen U) (hXX' : ∀ y : W, (y : M) ∈ U → X' y = X y) {t : ℝ}
include hX hX' hU hXX'

/-- **A trajectory in the open submanifold where the fields agree.** Let `X` be a `C¹` field on
`M`, `X'` a `C¹` field on an open submanifold `W`, and `U` an open set over which `X'` agrees
with `X`. If the trajectory of `x ∈ W` under `X` is defined up to time `t` and lies in `U ∩ W`
for the times between `0` and `t`, then the trajectory of `x` under `X'` is defined up to time
`t`, and the two trajectories have the same point at time `t`. -/
theorem coe_flowOf_opens_eq_flowOf {x : M} (hx : x ∈ W) (ht : (t, x) ∈ flowDomain X)
    (htU : MapsTo (fun s ↦ flowOf X s x) (uIcc 0 t) (U ∩ W)) :
    (t, (⟨x, hx⟩ : W)) ∈ flowDomain (M := W) X' ∧
      (flowOf (M := W) X' t ⟨x, hx⟩ : M) = flowOf X t x := by
  obtain ⟨a, b, hsub, hab⟩ :=
    exists_Ioo_forall_mem_flowDomain_and_flowOf_mem hX (hU.inter W.isOpen) ht htU
  have h0 : (0 : ℝ) ∈ Ioo a b := hsub left_mem_uIcc
  have htab : t ∈ Ioo a b := hsub right_mem_uIcc
  -- The trajectory of `x` under `X`, lifted to `W` where it lies in `W`.
  classical
  set γ : ℝ → W := fun s ↦ if h : flowOf X s x ∈ W then ⟨_, h⟩ else ⟨x, hx⟩ with hγ_def
  have hγ (s : ℝ) (hs : s ∈ Ioo a b) : (γ s : M) = flowOf X s x := by
    have hm : flowOf X s x ∈ W := (hab s hs).2.2
    simp only [hγ_def, hm, ↓reduceDIte]
  have hcurve : IsMIntegralCurveOn γ X' (Ioo a b) := fun s hs ↦ by
    have hXs : VectorField.mpullback I I Subtype.val X (γ s) = X' (γ s) := by
      rw [VectorField.mpullback_subtypeVal_apply, hXX' _ (by rw [hγ s hs]; exact (hab s hs).2.1)]
    exact hXs ▸ VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff.2
      (((isMIntegralCurveOn_flowOf hX x).mono fun r hr ↦ (hab r hr).1).congr hγ) s hs
  have hγ0 : γ 0 = ⟨x, hx⟩ := Subtype.ext ((hγ 0 h0).trans (flowOf_zero X x))
  have hdom := hcurve.sub_mem_flowDomain h0 htab
  have heq := hcurve.flowOf_sub_eq hX' h0 htab
  rw [sub_zero, hγ0] at hdom heq
  refine ⟨hdom, ?_⟩
  rw [heq]
  exact hγ t htab

/-- **A trajectory of a field on an open submanifold, read in the manifold.** Let `X` be a `C¹`
field on `M`, `X'` a `C¹` field on an open submanifold `W`, and `U` an open set over which `X'`
agrees with `X`. If the trajectory of `y ∈ W` under `X'` is defined up to time `t` and lies over
`U` for the times between `0` and `t`, then the trajectory of `y` under `X` is defined up to time
`t`, and the two trajectories have the same point at time `t`. -/
theorem flowOf_coe_eq_coe_flowOf_opens {y : W} (ht : (t, y) ∈ flowDomain (M := W) X')
    (htU : MapsTo (fun s ↦ (flowOf (M := W) X' s y : M)) (uIcc 0 t) U) :
    (t, (y : M)) ∈ flowDomain X ∧ flowOf X t y = (flowOf (M := W) X' t y : M) := by
  obtain ⟨a, b, hsub, hab⟩ := exists_Ioo_forall_mem_flowDomain_and_flowOf_mem hX'
    (hU.preimage continuous_subtypeVal) ht htU
  have h0 : (0 : ℝ) ∈ Ioo a b := hsub left_mem_uIcc
  have htab : t ∈ Ioo a b := hsub right_mem_uIcc
  -- The trajectory of `y` under `X'`, carried to `M` by the inclusion.
  have hcurve : IsMIntegralCurveOn (Subtype.val ∘ fun s ↦ flowOf (M := W) X' s y) X (Ioo a b) := by
    refine VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff.1 fun s hs ↦ ?_
    have hXs : X' (flowOf (M := W) X' s y) =
        VectorField.mpullback I I Subtype.val X (flowOf (M := W) X' s y) := by
      rw [VectorField.mpullback_subtypeVal_apply, hXX' _ (hab s hs).2]
    exact hXs ▸ ((isMIntegralCurveOn_flowOf hX' y).mono fun r hr ↦ (hab r hr).1) s hs
  have hdom := hcurve.sub_mem_flowDomain h0 htab
  have heq := hcurve.flowOf_sub_eq hX h0 htab
  simp only [sub_zero, Function.comp_apply, flowOf_zero] at hdom heq
  exact ⟨hdom, heq⟩

omit hX hU hXX' in
/-- **A closed-ray trajectory along which the fields agree.** Let `X'` be a `C¹` field on an open
submanifold `W`, equal to `X` at the points of `W` in a set `S ⊆ W`, and `γ` an integral curve of
`X` on `[0, ∞)` that stays in `S`. Then for every `t ≥ 0` the trajectory of `γ 0` under `X'` is
defined at time `t`, with value `γ t`. Unlike in `TauCeti.coe_flowOf_opens_eq_flowOf`, the set
where the fields agree need not be open, and `γ` need only have a one-sided derivative at `0`. -/
theorem coe_flowOf_opens_eq_of_isMIntegralCurveOn_Ici [CompleteSpace E] {S : Set M}
    (hSW : S ⊆ W) (hXX'S : ∀ y : W, (y : M) ∈ S → X' y = X y) {γ : ℝ → M}
    (hγ : IsMIntegralCurveOn γ X (Ici 0)) (hγS : ∀ s, 0 ≤ s → γ s ∈ S) (ht : 0 ≤ t) :
    (t, (⟨γ 0, hSW (hγS 0 le_rfl)⟩ : W)) ∈ flowDomain (M := W) X' ∧
      (flowOf (M := W) X' t ⟨γ 0, hSW (hγS 0 le_rfl)⟩ : M) = γ t := by
  -- The curve `γ`, lifted to `W` and frozen before time `0`.
  set c : ℝ → W := fun s ↦ ⟨γ (max s 0), hSW (hγS _ (le_max_right _ _))⟩
  have hcγ : EqOn (Subtype.val ∘ c) γ (Ici 0) := fun s hs ↦ by
    simp [c, max_eq_left (mem_Ici.1 hs)]
  have hc : IsMIntegralCurveOn c X' (Ici 0) := fun s hs ↦ by
    have hXs : VectorField.mpullback I I Subtype.val X (c s) = X' (c s) := by
      rw [VectorField.mpullback_subtypeVal_apply,
        hXX'S _ (by simpa [c, max_eq_left (mem_Ici.1 hs)] using hγS s hs)]
    exact hXs ▸ VectorField.isMIntegralCurveOn_mpullback_subtypeVal_iff.2 (hγ.congr hcγ) s hs
  have hc0 : c 0 = ⟨γ 0, hSW (hγS 0 le_rfl)⟩ := Subtype.ext (by simp [c])
  obtain ⟨hdom, heq⟩ := hc.flowOf_eq_of_Ici hX' ht
  rw [hc0] at hdom heq
  exact ⟨hdom, by rw [heq]; exact hcγ (mem_Ici.2 ht)⟩

end TauCeti

end
