/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Basic
public import TauCeti.Geometry.Manifold.Morse.Boundary.Integral
import SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Frame
import SymplecticGeometry.LinearAlgebra.Orientation.LinearMapSign
import TauCeti.LinearAlgebra.Orientation.Basic
import TauCeti.LinearAlgebra.Orientation.Prod

/-!
# Orientation data and signs under a change of function with a fixed pseudo-gradient

Let `X` be a pseudo-gradient adapted to `f : M → ℝ`, and let `g : M → ℝ` strictly decrease along
`X` wherever `df ≠ 0` and be `f` plus a constant near each critical point of `f`, so that `X` is
also a pseudo-gradient adapted to `g`
(`TauCeti.IsAdaptedPseudoGradient.of_forall_eventuallyEq_add_const`). This file carries the
orientation data `TauCeti.MorseOrientation f X`, which the signs of the integral Morse complex are
built from, over to `(g, X)`.

At a critical point `p`, the Morse chart of `g` is the Morse chart of `f` cut down to the interior
of the set where `g` is `f` plus `g p - f p`, and read as a chart of `g`
(`TauCeti.MorseChart.congrEventuallyAddConst`, from
`SymplecticGeometry.Geometry.Manifold.Morse.Rearrangement.Basic`). Its weights are those of
the chart of `f`, but only up to an equality that does not hold by definition, so its space of
coordinates of negative weight is a different type. The orientation of that space is moved across
by the linear equivalence that keeps each coordinate, and its index type is recast along the
equality of the Morse indices of `f` and `g` at `p`.

With these data, the sign of each trajectory between critical points of consecutive index is the
same for `(f, X)` and for `(g, X)`. The charts of `g` are first read back as charts of `f` with the
same map, coordinates and weights, which changes no sign
(`TauCeti.IsAdaptedPseudoGradient.trajectorySign_map_negativeChange`). In such charts the
comparison maps for `f` and for `g` differ only in their first component, the derivative of the
function along the unstable frame
(`TauCeti.IsAdaptedPseudoGradient.trajectoryComparison_congrAddConst`), and both derivatives are
negative on the vector of the frame that is sent to the velocity, which has no normal coordinates.
So the two maps have the same sign (`Orientation.linearMapSign_prod_eq_of_mul_pos`).

## Main definitions

* `TauCeti.MorseChart.negativeWeightCongr`: for two Morse charts with the same weights, the linear
  equivalence between their spaces of coordinates of negative weight that keeps each coordinate.
* `TauCeti.MorseOrientation.congrEventuallyAddConst`: orientation data for `(f, X)` give
  orientation data for `(g, X)`.

## Main results

* `TauCeti.MorseOrientation.congrEventuallyAddConst_chart` and
  `congrEventuallyAddConst_orientation`: the charts and
  orientations of the new orientation data.
* `TauCeti.MorseChart.trajectoryTargetOrientation_congrEventuallyAddConst`: the orientation of
  `ℝ × V`, for `V` the coordinates of negative weight, against which the signs of trajectories
  are measured, is carried across in the same way.
* `TauCeti.MorseChart.negativeChange_eq_negativeWeightCongr`: between Morse charts with the same
  map, coordinates and weights, the change of negative coordinates keeps each coordinate.
* `TauCeti.IsAdaptedPseudoGradient.exists_unstableFrame_eq` and `stableNormal_apply_self`: the
  velocity is in the range of the unstable frame, and has no normal coordinates.
* `TauCeti.IsAdaptedPseudoGradient.trajectorySign_congrAddConst` and
  `trajectorySign_map_congrEventuallyAddConst`: the signs agree in charts of `f` and of `g` where
  `g` is `f` plus a constant.
* `TauCeti.IsAdaptedPseudoGradient.trajectorySign_congrEventuallyAddConst`: the sign of the
  trajectory through a point of `W^u(p) ∩ W^s(q)` for `(f, X)` and orientation data `𝔬` is its
  sign for `(g, X)` and `𝔬.congrEventuallyAddConst hdg hloc`.

`TauCeti.MorseOrientation.congrEventuallyAddConst` and its lemmas follow Tau Ceti's
`TauCeti.MorseOrientation.pullback`, `pullback_chart`, `pullback_orientation` and
`TauCeti.MorseChart.trajectoryTargetOrientation_pullback`, where the weights agree by definition
and only the index type of the orientation is recast. `exists_unstableFrame_eq` and
`stableNormal_apply_self` are steps of the proof of Tau Ceti's
`TauCeti.IsAdaptedPseudoGradient.surjective_trajectoryComparison`, and the proof of
`negativeChange_eq_negativeWeightCongr` follows that of `TauCeti.MorseChart.negativeChange_self`.

## References

* [M. Audin and M. Damian, *Morse Theory and Floer Homology*][AudinDamian2014], Chapter 4.
* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §4.
-/

public section

open Filter Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {f g : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace MorseChart

section NegativeWeightCongr

variable {x y : M} (φ : MorseChart E f x) (ψ : MorseChart E g y) (h : φ.weight = ψ.weight)

/-- For two Morse charts `φ` and `ψ`, possibly of different functions at different points, with
the same weights, the linear equivalence between their spaces of coordinates of negative weight
that keeps each coordinate. -/
noncomputable def negativeWeightCongr :
    ({i // φ.weight i < 0} → ℝ) ≃ₗ[ℝ] ({i // ψ.weight i < 0} → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (Equiv.subtypeEquivRight fun i ↦ by rw [h])

/-- `φ.negativeWeightCongr ψ h` keeps each coordinate. -/
@[simp]
theorem negativeWeightCongr_apply (c : {i // φ.weight i < 0} → ℝ) (i : {i // ψ.weight i < 0}) :
    φ.negativeWeightCongr ψ h c i = c ⟨i, by rw [h]; exact i.property⟩ :=
  (rfl)

/-- The inverse of `φ.negativeWeightCongr ψ h` is `ψ.negativeWeightCongr φ h.symm`. -/
@[simp]
theorem negativeWeightCongr_symm :
    (φ.negativeWeightCongr ψ h).symm = ψ.negativeWeightCongr φ h.symm :=
  (rfl)

/-- The linear equivalence from a Morse chart to itself is the identity. -/
@[simp]
theorem negativeWeightCongr_self : φ.negativeWeightCongr φ rfl = LinearEquiv.refl ℝ _ :=
  (rfl)

end NegativeWeightCongr

section CongrEventuallyAddConst

variable {x : M} (φ : MorseChart E f x) (h : ∃ c, g =ᶠ[𝓝 x] fun y ↦ f y + c)

/-- **The target orientation is carried across.** Moving the orientation `oq` of the coordinates
of negative weight of `φ` to `φ.congrEventuallyAddConst h`, along the linear equivalence that keeps
each coordinate and the equality of the Morse indices of `f` and `g` at `x`, moves the target
orientation of the trajectories ending at `x` along the product of the identity of `ℝ` with that
linear equivalence, and recasts its index type. -/
theorem trajectoryTargetOrientation_congrEventuallyAddConst {p : M}
    (oq : Orientation ℝ ({i // φ.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f x)))
    (hx : manifoldMorseIndex 𝓘(ℝ, E) g x = manifoldMorseIndex 𝓘(ℝ, E) f x)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) g p = manifoldMorseIndex 𝓘(ℝ, E) g x + 1)
    (hpq' : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f x + 1)
    (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) g p) :
    (φ.congrEventuallyAddConst h).trajectoryTargetOrientation
        (Orientation.reindex ℝ _ (finCongr hx.symm)
          (Orientation.map _ (φ.negativeWeightCongr (φ.congrEventuallyAddConst h)
            (φ.congrEventuallyAddConst_weight h).symm) oq)) hpq =
      Orientation.reindex ℝ _ (finCongr hp)
        (Orientation.map _ ((LinearEquiv.refl ℝ ℝ).prodCongr
          (φ.negativeWeightCongr (φ.congrEventuallyAddConst h)
            (φ.congrEventuallyAddConst_weight h).symm))
          (φ.trajectoryTargetOrientation oq hpq')) := by
  rw [trajectoryTargetOrientation_def, trajectoryTargetOrientation_def,
    Orientation.prod_reindex_finCongr_right, Orientation.reindex_finCongr_reindex_finCongr,
    Orientation.map_reindex, Orientation.reindex_finCongr_reindex_finCongr, Orientation.map_prod,
    Orientation.map_refl, Equiv.refl_apply]

end CongrEventuallyAddConst


section NegativeChange

variable [FiniteDimensional ℝ E] {x : M}

/-- **The change of negative coordinates between charts with the same map.** If two Morse charts
`φ` and `φ'` of `f` at `x` have the same map, coordinates and weights, possibly on different
sources, the change of negative coordinates from `φ` to `φ'` keeps each coordinate. -/
theorem negativeChange_eq_negativeWeightCongr {φ φ' : MorseChart E f x}
    (hc : ⇑φ'.toChart = ⇑φ.toChart) (hcoord : φ'.coord = φ.coord) (hw : φ.weight = φ'.weight) :
    φ.negativeChange φ' = φ.negativeWeightCongr φ' hw := by
  refine LinearEquiv.ext fun c ↦ funext fun i ↦ ?_
  have htr : ⇑(φ.toChart.symm.trans φ'.toChart) = ⇑(φ.toChart.symm.trans φ.toChart) := by
    rw [OpenPartialHomeomorph.coe_trans, OpenPartialHomeomorph.coe_trans, hc]
  have hself := congrFun (congrArg DFunLike.coe (φ.negativeChange_self)) c
  rw [negativeChange_apply, LinearEquiv.refl_apply] at hself
  rw [negativeChange_apply, negativeWeightCongr_apply, htr]
  conv_rhs => rw [← hself]
  rw [φ'.negativeCoord_apply, φ.negativeCoord_apply, hcoord]

end NegativeChange
end MorseChart

namespace MorseOrientation

variable (𝔬 : MorseOrientation f X)
  (hdg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
  (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c)

/-- **Orientation data under a change of function with a fixed pseudo-gradient.** If `g` strictly
decreases along `X` wherever `df ≠ 0`, and is `f` plus a constant near each critical point of `f`,
orientation data `𝔬` for `(f, X)` give orientation data for `(g, X)`: at a critical point `p`, the
Morse chart of `𝔬` at `p` cut down to the interior of the set where `g` is `f` plus `g p - f p`
(`TauCeti.MorseChart.congrEventuallyAddConst`), with the orientation of `𝔬` at `p` moved along
the linear equivalence of the coordinates of negative weight that keeps each coordinate, and its
index type recast along the equality of the Morse indices of `f` and `g` at `p`. -/
-- The body is exposed: the type of `orientation` depends on `chart`, and stating
-- `congrEventuallyAddConst_orientation` needs `(𝔬.congrEventuallyAddConst hdg hloc).chart` to
-- reduce to the new charts.
@[expose]
noncomputable def congrEventuallyAddConst : MorseOrientation g X where
  chart p :=
    (𝔬.chart ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸ p.property⟩)
    |>.congrEventuallyAddConst
      (exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property)
  coord_mfderiv_chart p := MorseChart.coord_mfderiv_congrEventuallyAddConst _
    (𝔬.coord_mfderiv_chart
      ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸ p.property⟩)
  orientation p := Orientation.reindex ℝ _
    (finCongr (by
      obtain ⟨c, hc⟩ := exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property
      exact (manifoldMorseIndex_eq_of_eventuallyEq_add_const hc).symm))
    (Orientation.map _ (MorseChart.negativeWeightCongr _ _
      (MorseChart.congrEventuallyAddConst_weight _ _).symm)
      (𝔬.orientation
        ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸ p.property⟩))

variable (p : criticalPoints 𝓘(ℝ, E) g)

/-- The Morse chart of `𝔬.congrEventuallyAddConst hdg hloc` at `p` is that of `𝔬`, cut down and
read as a chart of `g`. -/
@[simp]
theorem congrEventuallyAddConst_chart :
    (𝔬.congrEventuallyAddConst hdg hloc).chart p =
      (𝔬.chart ⟨p, criticalPoints_eq_of_forall_eventuallyEq_add_const hdg hloc ▸
        p.property⟩).congrEventuallyAddConst
        (exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property) :=
  rfl

variable (hp : (p : M) ∈ criticalPoints 𝓘(ℝ, E) f) (h : ∃ c, g =ᶠ[𝓝 (p : M)] fun x ↦ f x + c)

/-- The form of `TauCeti.MorseOrientation.congrEventuallyAddConst_chart` for any proofs `hp`
that `p` is a critical point of `f` and `h` that `g` is `f` plus a constant near `p`. -/
theorem congrEventuallyAddConst_chart' :
    (𝔬.congrEventuallyAddConst hdg hloc).chart p = (𝔬.chart ⟨p, hp⟩).congrEventuallyAddConst h :=
  rfl

/-- The orientation of `𝔬.congrEventuallyAddConst hdg hloc` at `p` is that of `𝔬`, moved along
the linear equivalence of the coordinates of negative weight that keeps each coordinate, with its
index type recast. -/
theorem congrEventuallyAddConst_orientation
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) g p) :
    (𝔬.congrEventuallyAddConst hdg hloc).orientation p = Orientation.reindex ℝ _ (finCongr hind)
      (Orientation.map _ ((𝔬.chart ⟨p, hp⟩).negativeWeightCongr
        ((𝔬.chart ⟨p, hp⟩).congrEventuallyAddConst h)
        ((𝔬.chart ⟨p, hp⟩).congrEventuallyAddConst_weight h).symm)
        (𝔬.orientation ⟨p, hp⟩)) :=
  rfl

end MorseOrientation


/-! ### The signs of the trajectories -/

section TrajectorySign

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X) (hX' : IsAdaptedPseudoGradient g X)

/-- **The velocity is in the range of the unstable frame.** If `f` is Morse and `X` is linear in
a Morse chart `φ` of `f` at `x`, then at each point `y` of `W^u(x)` some vector of negative
coordinates is sent to `X y` by the unstable frame. -/
theorem exists_unstableFrame_eq (hf : IsMorse 𝓘(ℝ, E) f) {x : M} {φ : MorseChart E f x}
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {y : M} (hy : y ∈ hX.flow.unstableSet x) :
    ∃ v, hX.unstableFrame φ y v = X y := by
  have hXu : (X y : E) ∈ Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.unstableSet x) y) :=
    Submodule.subset_span
      (hX.mem_mtangentConeAt_of_isInvariant (Flow.isInvariant_unstableSet hX.flow x) hy)
  exact (Set.ext_iff.1 (hX.range_unstableFrame hφ hf hy) (X y)).2 hXu

/-- **The velocity has no normal coordinates.** If `X` is linear in a Morse chart `φ` of `f` at
`x`, then at each point `y` of `W^s(x)` the normal coordinates of `X y` vanish. -/
theorem stableNormal_apply_self {x : M} {φ : MorseChart E f x}
    (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
      fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
    {y : M} (hy : y ∈ hX.flow.stableSet x) :
    hX.stableNormal φ y (X y) = 0 :=
  (stableNormal_eq_zero_iff hφ hy _).2 (Submodule.subset_span
    (hX.mem_mtangentConeAt_of_isInvariant (Flow.isInvariant_stableSet hX.flow x) hy))

variable {p q : M} {φp : MorseChart E f p} {φq : MorseChart E f q}
  (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
    fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
  (hφq : ∀ y ∈ φq.toChart.source, φq.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φq.toChart y (X y)) =
    fun i ↦ -(φq.weight i * φq.coord (φq.toChart y) i))
  (op : Orientation ℝ ({i // φp.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f p)))
  (oq : Orientation ℝ ({i // φq.weight i < 0} → ℝ) (Fin (manifoldMorseIndex 𝓘(ℝ, E) f q)))
  (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
  (hpq' : manifoldMorseIndex 𝓘(ℝ, E) g p = manifoldMorseIndex 𝓘(ℝ, E) g q + 1)
  (hindp : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) g p)
  (hindq : manifoldMorseIndex 𝓘(ℝ, E) f q = manifoldMorseIndex 𝓘(ℝ, E) g q)

include hφp hφq

/-- **The sign of a trajectory does not change with the function, in charts where it differs by a
constant.** Let `X` be adapted both to a Morse function `f` and to `g`, linear in Morse charts `φp`
and `φq` of `f`, and let `g` be `f` plus a constant on the source of each. At a point `y` of
`W^u(p) ∩ W^s(q)`, the sign of the trajectory for `g` in the charts `φp.congrAddConst hp` and
`φq.congrAddConst hq`, with the orientations `op` and `oq` reindexed by the Morse indices of `g`,
is its sign for `f` in `φp` and `φq`. The comparison maps differ only in their first component,
the derivative of `g` or of `f` along the unstable frame, and both are negative on the vector of
the frame that is sent to the velocity `X y`, which has no normal coordinates. -/
theorem trajectorySign_congrAddConst (hf : IsMorse 𝓘(ℝ, E) f) {cp cq : ℝ}
    (hp : ∀ y ∈ φp.toChart.source, g y = f y + cp) (hq : ∀ y ∈ φq.toChart.source, g y = f y + cq)
    {y : M} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    hX'.trajectorySign (φp.congrAddConst hp) (φq.congrAddConst hq)
        (Orientation.reindex ℝ _ (finCongr hindp) op) (Orientation.reindex ℝ _ (finCongr hindq) oq)
        hpq' y =
      hX.trajectorySign φp φq op oq hpq y := by
  have hne : p ≠ q := by rintro rfl; omega
  have ht : (φq.congrAddConst hq).trajectoryTargetOrientation
      (Orientation.reindex ℝ _ (finCongr hindq) oq) hpq' =
      Orientation.reindex ℝ _ (finCongr hindp) (φq.trajectoryTargetOrientation oq hpq) := by
    rw [MorseChart.trajectoryTargetOrientation_def, MorseChart.trajectoryTargetOrientation_def,
      Orientation.prod_reindex_finCongr_right, Orientation.reindex_finCongr_reindex_finCongr,
      Orientation.reindex_finCongr_reindex_finCongr]
  rw [trajectorySign_def, trajectorySign_def, ht, Orientation.linearMapSign_reindex,
    trajectoryComparison_congrAddConst hX hX' hf hp hq hφp hφq hy, trajectoryComparison_eq_prodL]
  beta_reduce
  rw [ContinuousLinearMap.prodL_apply, ContinuousLinearMap.coe_prod, ContinuousLinearMap.coe_prod]
  obtain ⟨v, hv⟩ := hX.exists_unstableFrame_eq hf hφp hy.1
  have hdf := hX.mvfderiv_apply_lt_zero y (hX.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet
    hne hy)
  have hdg := hX'.mvfderiv_apply_lt_zero y (hX'.mfderiv_ne_zero_of_mem_unstableSet_inter_stableSet
    hne (by rwa [← hX.flow_congr hX']))
  refine (Orientation.linearMapSign_prod_eq_of_mul_pos (v := v) ?_ ?_ ?_).symm
  · rw [Fintype.card_fin, φq.finrank_prod_negativeWeight_fun]
    omega
  · rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, hv,
      hX.stableNormal_apply_self hφq hy.2]
  · rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, hv]
    exact mul_pos_of_neg_of_neg hdf hdg

/-- **The sign of a trajectory does not change with the function.** Let `X` be adapted both to a
Morse function `f` and to `g`, linear in Morse charts `φp` and `φq` of `f`, and let `g` be `f`
plus a constant near `p` and near `q`. At a point `y` of `W^u(p) ∩ W^s(q)`, the sign of the
trajectory for `g` in the charts `φp.congrEventuallyAddConst hp` and
`φq.congrEventuallyAddConst hq`, with the orientations `op` and `oq` carried across as in
`TauCeti.MorseOrientation.congrEventuallyAddConst`, is its sign for `f` in `φp` and `φq`. -/
theorem trajectorySign_map_congrEventuallyAddConst (hf : IsMorse 𝓘(ℝ, E) f)
    (hp : ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c) (hq : ∃ c, g =ᶠ[𝓝 q] fun x ↦ f x + c)
    {y : M} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    hX'.trajectorySign (φp.congrEventuallyAddConst hp) (φq.congrEventuallyAddConst hq)
        (Orientation.reindex ℝ _ (finCongr hindp) (Orientation.map _
          (φp.negativeWeightCongr _ (φp.congrEventuallyAddConst_weight hp).symm) op))
        (Orientation.reindex ℝ _ (finCongr hindq) (Orientation.map _
          (φq.negativeWeightCongr _ (φq.congrEventuallyAddConst_weight hq).symm) oq))
        hpq' y =
      hX.trajectorySign φp φq op oq hpq y := by
  -- Read the charts of `g` back as charts `χp` and `χq` of `f`, with the same maps, coordinates
  -- and weights; they have the same negative coordinates as the charts of `g`.
  have hfp : ∀ z ∈ (φp.congrEventuallyAddConst hp).toChart.source, f z = g z + (f p - g p) :=
    fun z hz ↦ by
      have := φp.apply_eq_add_sub_of_mem_congrEventuallyAddConst_source hp hz
      linarith
  have hfq : ∀ z ∈ (φq.congrEventuallyAddConst hq).toChart.source, f z = g z + (f q - g q) :=
    fun z hz ↦ by
      have := φq.apply_eq_add_sub_of_mem_congrEventuallyAddConst_source hq hz
      linarith
  set χp := (φp.congrEventuallyAddConst hp).congrAddConst hfp
  set χq := (φq.congrEventuallyAddConst hq).congrAddConst hfq
  have hχp := MorseChart.coord_mfderiv_congrAddConst _ hfp
    (MorseChart.coord_mfderiv_congrEventuallyAddConst hp hφp)
  have hχq := MorseChart.coord_mfderiv_congrAddConst _ hfq
    (MorseChart.coord_mfderiv_congrEventuallyAddConst hq hφq)
  have hcp : φp.negativeChange χp = φp.negativeWeightCongr χp
      (φp.congrEventuallyAddConst_weight hp).symm :=
    MorseChart.negativeChange_eq_negativeWeightCongr
      (φp.coe_congrEventuallyAddConst_toChart hp) (φp.congrEventuallyAddConst_coord hp) _
  have hcq : φq.negativeChange χq = φq.negativeWeightCongr χq
      (φq.congrEventuallyAddConst_weight hq).symm :=
    MorseChart.negativeChange_eq_negativeWeightCongr
      (φq.coe_congrEventuallyAddConst_toChart hq) (φq.congrEventuallyAddConst_coord hq) _
  have hg : ∀ z ∈ χp.toChart.source, g z = f z + (g p - f p) := fun z hz ↦
    φp.apply_eq_add_sub_of_mem_congrEventuallyAddConst_source hp hz
  have hg' : ∀ z ∈ χq.toChart.source, g z = f z + (g q - f q) := fun z hz ↦
    φq.apply_eq_add_sub_of_mem_congrEventuallyAddConst_source hq hz
  have h := trajectorySign_congrAddConst hX hX' hχp hχq
    (Orientation.map _ (φp.negativeChange χp) op) (Orientation.map _ (φq.negativeChange χq) oq)
    hpq hpq' hindp hindq hf hg hg' hy
  rw [trajectorySign_map_negativeChange hφp hχp hφq hχq hf op oq hpq hy, hcp, hcq] at h
  exact h

end IsAdaptedPseudoGradient

/-- **The signs of the trajectories do not change with the function.** Let `X` be a
pseudo-gradient adapted to a Morse function `f`, let `g` strictly decrease along `X` wherever
`df ≠ 0` and be `f` plus a constant near each critical point of `f`, and let `X` be adapted to
`g` (as it is by `TauCeti.IsAdaptedPseudoGradient.of_forall_eventuallyEq_add_const`). For
orientation data `𝔬` for `(f, X)`, critical points `p` and `q` with `ind p = ind q + 1`, and a
point `y` of `W^u(p) ∩ W^s(q)`, the sign of the trajectory through `y` for `g` with the orientation
data `𝔬.congrEventuallyAddConst hdg hloc` is its sign for `f` with `𝔬`. -/
theorem IsAdaptedPseudoGradient.trajectorySign_congrEventuallyAddConst
    (hX : IsAdaptedPseudoGradient f X) (hX' : IsAdaptedPseudoGradient g X)
    (hf : IsMorse 𝓘(ℝ, E) f) (𝔬 : MorseOrientation f X)
    (hdg : ∀ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x ≠ 0 → mvfderiv 𝓘(ℝ, E) g x (X x) < 0)
    (hloc : ∀ p, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0 → ∃ c, g =ᶠ[𝓝 p] fun x ↦ f x + c)
    {p q : criticalPoints 𝓘(ℝ, E) g} (hp : (p : M) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hq : (q : M) ∈ criticalPoints 𝓘(ℝ, E) f)
    (hpq : manifoldMorseIndex 𝓘(ℝ, E) f p = manifoldMorseIndex 𝓘(ℝ, E) f q + 1)
    (hpq' : manifoldMorseIndex 𝓘(ℝ, E) g p = manifoldMorseIndex 𝓘(ℝ, E) g q + 1)
    {y : M} (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) :
    hX'.trajectorySign ((𝔬.congrEventuallyAddConst hdg hloc).chart p)
        ((𝔬.congrEventuallyAddConst hdg hloc).chart q)
        ((𝔬.congrEventuallyAddConst hdg hloc).orientation p)
        ((𝔬.congrEventuallyAddConst hdg hloc).orientation q) hpq' y =
      hX.trajectorySign (𝔬.chart ⟨p, hp⟩) (𝔬.chart ⟨q, hq⟩) (𝔬.orientation ⟨p, hp⟩)
        (𝔬.orientation ⟨q, hq⟩) hpq y := by
  obtain ⟨cp, hcp⟩ := exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc p.property
  obtain ⟨cq, hcq⟩ := exists_eventuallyEq_add_const_of_mem_criticalPoints hdg hloc q.property
  have hindp := manifoldMorseIndex_eq_of_eventuallyEq_add_const (E := E) hcp
  have hindq := manifoldMorseIndex_eq_of_eventuallyEq_add_const (E := E) hcq
  rw [MorseOrientation.congrEventuallyAddConst_orientation 𝔬 hdg hloc p hp ⟨cp, hcp⟩ hindp.symm,
    MorseOrientation.congrEventuallyAddConst_orientation 𝔬 hdg hloc q hq ⟨cq, hcq⟩ hindq.symm]
  exact hX.trajectorySign_map_congrEventuallyAddConst hX' (𝔬.coord_mfderiv_chart ⟨p, hp⟩)
    (𝔬.coord_mfderiv_chart ⟨q, hq⟩) _ _ hpq hpq' hindp.symm hindq.symm hf ⟨cp, hcp⟩ ⟨cq, hcq⟩ hy

end TrajectorySign
end TauCeti

end
