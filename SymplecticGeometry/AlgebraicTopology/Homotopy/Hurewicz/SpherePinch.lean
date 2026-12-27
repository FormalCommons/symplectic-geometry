/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import SymplecticGeometry.Topology.Compactification.OnePoint.Basic

/-!
# Pinching a sphere to a point on a circle of an annulus

Let `l` be an equiconnecting map of `X` on the neighbourhood `W` of the diagonal, in the sense of
Tau Ceti's `TauCeti.IsEquiconnecting`, and let `w : C(OnePoint E, X)` be a map from the one-point
compactification of a proper normed group `E` (for `E = ℂ`, the Riemann sphere). Suppose that `w`
stays `W`-close to a point `c` on the closed annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂`: `(w y, c) ∈ W` there.
The *pinched map* `SymplecticGeometry.spherePinch` follows, at each `y` of the open annulus, the
connecting path `l (w y, c)` from `w y` towards `c` for the time `φ y`, where
`φ = SymplecticGeometry.annulusBump z ρ₁ ρ₂` is a tent function in `‖y - z‖` that vanishes off
the open annulus and, for `ρ₁ < ρ₂`, is `1` on its middle circle `‖y - z‖ = (ρ₁ + ρ₂) / 2`. So
the pinched map is `w` off the open annulus and at `∞`, and then `c` on the middle circle.

Running the same construction with `φ` scaled by a time `t ∈ [0, 1]` is a homotopy from `w` to
the pinched map (`SymplecticGeometry.spherePinchHomotopy`), so on the Riemann sphere the pinched
map has the spherical class of `w` (`SymplecticGeometry.sphericalClass_spherePinch`). Since the
pinched map is constant on a circle, it can then be cut along that circle by
`SymplecticGeometry.sphericalClass_eq_sphereCutOuter_add_sphereCutDisc`.

## Main definitions

* `SymplecticGeometry.annulusBump z ρ₁ ρ₂`: the tent function of the annulus, as a continuous map
  `OnePoint E → I`.
* `SymplecticGeometry.spherePinch h w z ρ₁ ρ₂ c hw`: the pinched map.
* `SymplecticGeometry.spherePinchHomotopy h w z ρ₁ ρ₂ c hw`: the homotopy from `w` to it.

## Main results

* The value lemmas `SymplecticGeometry.spherePinch_apply_coe_of_le_or_le` (off the open annulus),
  `SymplecticGeometry.spherePinch_apply_infty` and
  `SymplecticGeometry.spherePinch_apply_coe_of_mem_sphere` (on the middle circle).
* `SymplecticGeometry.sphericalClass_spherePinch`: pinching does not change the spherical class.

## References

* J. Dugundji, *Locally equiconnected spaces and absolute neighborhood retracts*, Fund. Math. 57
  (1965), 187–193.
-/

public section

noncomputable section

open Filter Metric OnePoint Set Topology unitInterval

namespace SymplecticGeometry

variable {E X : Type*} [NormedAddCommGroup E] [ProperSpace E] [TopologicalSpace X]

/-- The tent function of the annulus `ρ₁ < ‖y - z‖ < ρ₂` in the one-point compactification of
`E`: at `y : E` it is `min (‖y - z‖ - ρ₁) (ρ₂ - ‖y - z‖) / (|ρ₂ - ρ₁| / 2)`, clamped to `[0, 1]`,
and at `∞` it is `0`. It vanishes off the open annulus and, for `ρ₁ < ρ₂`, is `1` on its
middle circle. -/
def annulusBump (z : E) (ρ₁ ρ₂ : ℝ) : C(OnePoint E, I) :=
  OnePoint.continuousMapMk
    ⟨fun y => projIcc 0 1 zero_le_one (min (‖y - z‖ - ρ₁) (ρ₂ - ‖y - z‖) / (|ρ₂ - ρ₁| / 2)),
      continuous_projIcc.comp (by fun_prop)⟩ 0 <| by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isCompact_closedBall z ρ₂).compl_mem_coclosedCompact_of_isClosed
      isClosed_closedBall] with y hy
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hy
    exact (projIcc_of_le_left zero_le_one (div_nonpos_of_nonpos_of_nonneg
      ((min_le_right _ _).trans (by linarith)) (by positivity))).symm

variable {z : E} {ρ₁ ρ₂ : ℝ}

theorem annulusBump_apply_coe (y : E) :
    annulusBump z ρ₁ ρ₂ y =
      projIcc 0 1 zero_le_one (min (‖y - z‖ - ρ₁) (ρ₂ - ‖y - z‖) / (|ρ₂ - ρ₁| / 2)) :=
  (rfl)

@[simp]
theorem annulusBump_apply_infty : annulusBump z ρ₁ ρ₂ ∞ = 0 :=
  (rfl)

/-- The tent function of the annulus vanishes off the open annulus. -/
theorem annulusBump_apply_coe_of_le_or_le {y : E} (hy : ‖y - z‖ ≤ ρ₁ ∨ ρ₂ ≤ ‖y - z‖) :
    annulusBump z ρ₁ ρ₂ y = 0 := by
  rw [annulusBump_apply_coe]
  refine projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  rcases hy with hy | hy
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The tent function of the annulus is `1` on its middle circle. -/
theorem annulusBump_apply_coe_of_mem_sphere (hρ : ρ₁ < ρ₂) {y : E}
    (hy : y ∈ sphere z ((ρ₁ + ρ₂) / 2)) : annulusBump z ρ₁ ρ₂ y = 1 := by
  rw [mem_sphere, dist_eq_norm] at hy
  rw [annulusBump_apply_coe, hy, abs_of_pos (sub_pos.2 hρ)]
  refine projIcc_of_right_le _ (le_of_eq ?_)
  rw [show (ρ₁ + ρ₂) / 2 - ρ₁ = (ρ₂ - ρ₁) / 2 by ring,
    show ρ₂ - (ρ₁ + ρ₂) / 2 = (ρ₂ - ρ₁) / 2 by ring, min_self,
    div_self (by linarith)]

variable {W : Set (X × X)} {l : X × X → I → X}

open scoped Classical in
/-- The homotopy of the pinching as a function on `I × OnePoint E`: at time `t`, it follows the
connecting path from `w y` towards `c` for the time `t * annulusBump z ρ₁ ρ₂ y` on the open
annulus, and is `w` elsewhere. -/
private def spherePinchFun (l : X × X → I → X) (w : C(OnePoint E, X)) (z : E) (ρ₁ ρ₂ : ℝ) (c : X)
    (q : I × OnePoint E) : X :=
  if q.2 ∈ ((↑) : E → OnePoint E) '' {y | ρ₁ < ‖y - z‖ ∧ ‖y - z‖ < ρ₂} then
    l (w q.2, c) (q.1 * annulusBump z ρ₁ ρ₂ q.2)
  else w q.2

private theorem continuous_spherePinchFun (h : TauCeti.IsEquiconnecting W l)
    (w : C(OnePoint E, X)) (c : X) (hw : ∀ y : E, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w y, c) ∈ W) :
    Continuous (spherePinchFun l w z ρ₁ ρ₂ c) := by
  set A : Set E := {y | ρ₁ < ‖y - z‖ ∧ ‖y - z‖ < ρ₂}
  have hn : Continuous fun y : E => ‖y - z‖ := by fun_prop
  have hA : closure A ⊆ {y | ρ₁ ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ ρ₂} :=
    closure_minimal (fun y hy => ⟨hy.1.le, hy.2.le⟩)
      ((isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const))
  have hAc : IsCompact (closure A) :=
    (isCompact_closedBall z ρ₂).of_isClosed_subset isClosed_closure fun y hy => by
      rw [mem_closedBall, dist_eq_norm]; exact (hA hy).2
  have hpre : {q : I × OnePoint E | q.2 ∈ ((↑) : E → OnePoint E) '' A} =
      univ ×ˢ ((↑) '' A) := by
    ext; simp
  classical
  unfold spherePinchFun
  refine continuous_if (fun q hq => ?_) ?_ (w.continuous.comp continuous_snd).continuousOn
  · rw [hpre, frontier_univ_prod_eq, frontier_image_coe hAc] at hq
    obtain ⟨-, y, hy, hyq⟩ := hq
    have hyA := hA (frontier_subset_closure hy)
    have hyb : ‖y - z‖ ≤ ρ₁ ∨ ρ₂ ≤ ‖y - z‖ := by
      by_contra! hlt
      exact hy.2 (interior_maximal subset_rfl
        ((isOpen_lt continuous_const hn).inter (isOpen_lt hn continuous_const)) hlt)
    rw [← hyq, annulusBump_apply_coe_of_le_or_le hyb, mul_zero]
    exact h.apply_zero _ (hw y hyA.1 hyA.2)
  · rw [hpre, closure_prod_eq, closure_univ]
    refine h.continuousOn_comp (w.continuous.comp continuous_snd).continuousOn
      continuousOn_const (continuous_fst.mul
        ((annulusBump z ρ₁ ρ₂).continuous.comp continuous_snd)).continuousOn ?_
    rintro ⟨t, p⟩ ⟨-, hp⟩
    obtain ⟨y, hy, rfl⟩ := closure_minimal (image_mono subset_closure)
      (hAc.image continuous_coe).isClosed hp
    exact hw y (hA hy).1 (hA hy).2

/-- The sphere `w` **pinched** on the annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂`, on which it is `W`-close to the
point `c`: on the open annulus it is `y ↦ l (w y, c) (annulusBump z ρ₁ ρ₂ y)`, the point reached
along the connecting path from `w y` to `c` at the time given by the tent function of the annulus;
elsewhere, and at `∞`, it is `w`. For `ρ₁ < ρ₂` it is `c` on the middle circle of the annulus
(`SymplecticGeometry.spherePinch_apply_coe_of_mem_sphere`). -/
def spherePinch (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint E, X)) (z : E) (ρ₁ ρ₂ : ℝ)
    (c : X) (hw : ∀ y : E, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w y, c) ∈ W) : C(OnePoint E, X) where
  toFun p := spherePinchFun l w z ρ₁ ρ₂ c (1, p)
  continuous_toFun := (continuous_spherePinchFun h w c hw).comp (by fun_prop)

variable (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint E, X)) {c : X}
  (hw : ∀ y : E, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w y, c) ∈ W)

open scoped Classical in
theorem spherePinch_apply (p : OnePoint E) :
    spherePinch h w z ρ₁ ρ₂ c hw p =
      if p ∈ ((↑) : E → OnePoint E) '' {y | ρ₁ < ‖y - z‖ ∧ ‖y - z‖ < ρ₂} then
        l (w p, c) (annulusBump z ρ₁ ρ₂ p)
      else w p := by
  rw [spherePinch, ContinuousMap.coe_mk, spherePinchFun, one_mul]

/-- On the open annulus, the pinched map follows the connecting path from `w y` to `c` for the
time given by the tent function. -/
theorem spherePinch_apply_coe_of_lt_of_lt {y : E} (hy₁ : ρ₁ < ‖y - z‖) (hy₂ : ‖y - z‖ < ρ₂) :
    spherePinch h w z ρ₁ ρ₂ c hw y = l (w y, c) (annulusBump z ρ₁ ρ₂ y) := by
  rw [spherePinch_apply, ite_eq_left (mem_image_of_mem _
    (show y ∈ {y : E | ρ₁ < ‖y - z‖ ∧ ‖y - z‖ < ρ₂} from ⟨hy₁, hy₂⟩))]

/-- Off the open annulus, the pinched map is `w`. -/
theorem spherePinch_apply_coe_of_le_or_le {y : E} (hy : ‖y - z‖ ≤ ρ₁ ∨ ρ₂ ≤ ‖y - z‖) :
    spherePinch h w z ρ₁ ρ₂ c hw y = w y := by
  rw [spherePinch_apply, ite_eq_right]
  rintro ⟨x, hx, hxy⟩
  rw [coe_injective hxy] at hx
  rcases hy with hy | hy
  · exact absurd hx.1 hy.not_gt
  · exact absurd hx.2 hy.not_gt

@[simp]
theorem spherePinch_apply_infty : spherePinch h w z ρ₁ ρ₂ c hw ∞ = w ∞ := by
  rw [spherePinch_apply, ite_eq_right]
  rintro ⟨x, -, hx⟩
  exact coe_ne_infty x hx

/-- For `ρ₁ < ρ₂`, the pinched map is `c` on the middle circle `‖y - z‖ = (ρ₁ + ρ₂) / 2` of the
annulus. -/
theorem spherePinch_apply_coe_of_mem_sphere (hρ : ρ₁ < ρ₂) {y : E}
    (hy : y ∈ sphere z ((ρ₁ + ρ₂) / 2)) : spherePinch h w z ρ₁ ρ₂ c hw y = c := by
  have hy' : ‖y - z‖ = (ρ₁ + ρ₂) / 2 := by rwa [mem_sphere, dist_eq_norm] at hy
  rw [spherePinch_apply_coe_of_lt_of_lt h w hw (by linarith) (by linarith),
    annulusBump_apply_coe_of_mem_sphere hρ hy]
  exact h.apply_one _ (hw y (by linarith) (by linarith))

/-- The homotopy from `w` to the pinched map `spherePinch h w z ρ₁ ρ₂ c hw`: at time `t` it is the
pinched map with the tent function scaled by `t`. -/
def spherePinchHomotopy : w.Homotopy (spherePinch h w z ρ₁ ρ₂ c hw) where
  toFun := spherePinchFun l w z ρ₁ ρ₂ c
  continuous_toFun := continuous_spherePinchFun h w c hw
  map_zero_left p := by
    rw [spherePinchFun]
    split_ifs with hp
    · obtain ⟨y, hy, rfl⟩ := hp
      rw [zero_mul]
      exact h.apply_zero _ (hw y hy.1.le hy.2.le)
    · rfl
  map_one_left _ := (rfl)

open scoped Classical in
theorem spherePinchHomotopy_apply (q : I × OnePoint E) :
    spherePinchHomotopy h w hw q =
      if q.2 ∈ ((↑) : E → OnePoint E) '' {y | ρ₁ < ‖y - z‖ ∧ ‖y - z‖ < ρ₂} then
        l (w q.2, c) (q.1 * annulusBump z ρ₁ ρ₂ q.2)
      else w q.2 :=
  (rfl)

/-- The pinched map is homotopic to `w`. -/
theorem spherePinch_homotopic : (spherePinch h w z ρ₁ ρ₂ c hw).Homotopic w :=
  ⟨(spherePinchHomotopy h w hw).symm⟩

/-- **Pinching does not change the spherical class**: the sphere `w` pinched on an annulus on
which it is `W`-close to a point has the spherical class of `w`. -/
theorem sphericalClass_spherePinch {X : Type} [TopologicalSpace X] {W : Set (X × X)}
    {l : X × X → I → X} (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint ℂ, X)) {z : ℂ}
    {ρ₁ ρ₂ : ℝ} {c : X} (hw : ∀ y : ℂ, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w y, c) ∈ W) :
    sphericalClass (spherePinch h w z ρ₁ ρ₂ c hw) = sphericalClass w :=
  sphericalClass_eq_of_homotopic (spherePinch_homotopic h w hw)

end SymplecticGeometry

end
