/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Orientation
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import TauCeti.Analysis.Normed.Module.Orientation
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.Topology.Algebra.Module.Determinant

/-!
# Linear equivalences joined by injective maps transport orientations alike

Let `L x : V → W` be a continuous family of injective continuous linear maps between real normed
spaces, `V` finite-dimensional, over a preconnected space. If two of its members are the linear
equivalences `S` and `T`, then `S` and `T` carry each orientation of `V` to the same orientation of
`W` (`Orientation.map_eq_map_of_continuous`): the determinant of `S⁻¹ ∘ L x` never vanishes and is
`1` where `L x = S`, so it is positive where `L x = T`
(`TauCeti.det_pos_of_continuous_of_forall_det_ne_zero`).

Tau Ceti's `Orientation.eventually_map_eq_map_of_continuousAt` is the local form of this, for
families of linear equivalences near a point. Its filter form for maps tending to a linear
equivalence `e₀` is `Orientation.eventually_exists_continuousLinearEquiv_and_map_eq_of_tendsto`:
such maps are eventually linear equivalences, since these form an open set
(`ContinuousLinearEquiv.isOpen`), and they then transport every orientation as `e₀` does. The
proof follows Tau Ceti's `Orientation.eventually_bijective_and_linearMapSign_eq`, and passes from
one orientation to all of them through Tau Ceti's `Orientation.map_eq_map_iff_det_pos`.

## Main results

* `Orientation.map_eq_map_of_continuous`: two linear equivalences that a continuous family of
  injective linear maps over a preconnected space joins transport orientations alike.
* `Orientation.eventually_exists_continuousLinearEquiv_and_map_eq_of_tendsto`: maps tending to a
  linear equivalence `e₀` are eventually linear equivalences that transport orientations as `e₀`
  does.
-/

public section

open Filter Module
open scoped Topology

namespace Orientation

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {ι : Type*} [Fintype ι]

/-- **Linear equivalences joined by injective maps transport orientations alike.** Let `L` be a
continuous family of injective continuous linear maps `V → W`, `V` finite-dimensional, over a
preconnected space. If `L x₀` is the linear equivalence `S` and `L x₁` the linear equivalence
`T`, then `S` and `T` carry each orientation of `V`, indexed by a type of cardinality the
dimension of `V`, to the same orientation of `W`. -/
theorem map_eq_map_of_continuous [FiniteDimensional ℝ V] {X : Type*} [TopologicalSpace X]
    [PreconnectedSpace X] {L : X → V →L[ℝ] W} (hL : Continuous L)
    (hinj : ∀ x, Function.Injective (L x)) {S T : V ≃ₗ[ℝ] W} {x₀ x₁ : X}
    (hS : (L x₀ : V →ₗ[ℝ] W) = S) (hT : (L x₁ : V →ₗ[ℝ] W) = T)
    (hι : Fintype.card ι = finrank ℝ V) (o : Orientation ℝ V ι) :
    map ι S o = map ι T o := by
  -- The determinant of `S⁻¹ ∘ L x` never vanishes, and is `1` at `x₀`.
  let A (x : X) : V →L[ℝ] V := (S.toContinuousLinearEquiv.symm : W →L[ℝ] V).comp (L x)
  have hA (x : X) : (A x : V →ₗ[ℝ] V) = S.symm.toLinearMap ∘ₗ (L x : V →ₗ[ℝ] W) :=
    LinearMap.ext fun v ↦ by simp [A]
  have hne (x : X) : (A x).det ≠ 0 := by
    rw [ContinuousLinearMap.det, hA, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not,
      LinearMap.ker_eq_bot]
    exact S.symm.injective.comp (hinj x)
  have h₀ : 0 < (A x₀).det := by
    rw [ContinuousLinearMap.det, hA, hS, ← LinearEquiv.coe_trans, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, LinearMap.det_id]
    exact one_pos
  have h₁ := TauCeti.det_pos_of_continuous_of_forall_det_ne_zero
    (continuous_const.clm_comp hL) hne h₀ x₁
  rw [ContinuousLinearMap.det, hA, hT, ← LinearEquiv.coe_trans] at h₁
  exact ((o.map_eq_map_iff_det_pos T S hι).2 h₁).symm

/-- **Maps tending to a linear equivalence eventually transport orientations alike.** Let
continuous linear maps `B a : V → W`, `V` complete, tend along `l` to a continuous linear
equivalence `e₀`. Then eventually along `l` the map `B a` is a continuous linear equivalence `F`,
and `F` carries each orientation of `V`, indexed by a type of cardinality the dimension of `V`, to
the same orientation of `W` as `e₀` does. -/
theorem eventually_exists_continuousLinearEquiv_and_map_eq_of_tendsto [CompleteSpace V]
    {α : Type*} {l : Filter α} {B : α → V →L[ℝ] W} {e₀ : V ≃L[ℝ] W}
    (hB : Tendsto B l (𝓝 (e₀ : V →L[ℝ] W))) (hι : Fintype.card ι = finrank ℝ V) :
    ∀ᶠ a in l, ∃ F : V ≃L[ℝ] W, (F : V →L[ℝ] W) = B a ∧
      ∀ o : Orientation ℝ V ι, map ι F.toLinearEquiv o = map ι e₀.toLinearEquiv o := by
  have hequiv := hB.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e₀, rfl⟩)
  rcases isEmpty_or_nonempty (Orientation ℝ V ι) with hO | hO
  · filter_upwards [hequiv] with a ⟨F, hF⟩
    exact ⟨F, hF, fun o ↦ hO.elim o⟩
  obtain ⟨o₀⟩ := hO
  -- Whether `F` transports an orientation as `e₀` does depends only on `det (e₀⁻¹ ∘ F)`, so the
  -- statement for one orientation `o₀` gives it for all.
  filter_upwards [hequiv, hB.eventually (eventually_map_eq_map_of_continuousAt hι o₀ (L := id)
    (fun _ ↦ continuousAt_id) rfl)] with a ⟨F, hF⟩ ha
  refine ⟨F, hF, fun o ↦ ?_⟩
  rw [map_eq_map_iff_det_pos o _ _ hι, ← map_eq_map_iff_det_pos o₀ _ _ hι]
  exact ha F hF

end Orientation

end
