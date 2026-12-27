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
public import TauCeti.Analysis.SpecialFunctions.BarTent
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import SymplecticGeometry.Topology.Homotopy.Equiconnecting

/-!
# Spheres that stay near a point

The cutting lemma `SymplecticGeometry.sphericalClass_eq_sphereCutOuterFinset_add_sum` needs a
sphere that is constant on a circle. This file is about spheres that only stay close to a point,
closeness being read through an equiconnecting map `l` of `X` on a neighbourhood `W` of the
diagonal (Tau Ceti's `TauCeti.IsEquiconnecting`). A sphere that stays near one point everywhere
has spherical class `0`, and a sphere that stays near a point on an annulus can be pinched there
to a sphere that is constant on a circle, without changing its spherical class.

## Pinching on an annulus

Let `w : C(OnePoint E, X)` be a map from the one-point compactification of a proper normed group
`E` (for `E = ℂ`, the Riemann sphere). Suppose that `w` stays `W`-close to a point `c` on the
closed annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂`: `(w y, c) ∈ W` there.
The *pinched map* `SymplecticGeometry.spherePinch` follows, at each `y` of the closed annulus, the
connecting path `l (w y, c)` from `w y` towards `c` for the time `φ y`, where
`φ = SymplecticGeometry.annulusBump z ρ₁ ρ₂` is Tau Ceti's tent function `TauCeti.barTent` of
`(ρ₁, ρ₂)` at `‖y - z‖`, rescaled and clamped to `[0, 1]`. It vanishes off the open annulus and,
for `ρ₁ < ρ₂`, is `1` on its middle circle `‖y - z‖ = (ρ₁ + ρ₂) / 2`. So the pinched map is `w`
off the open annulus and at `∞`, and then `c` on the middle circle. It is the case of the general
construction `TauCeti.IsEquiconnecting.pinch` where `φ` is this tent function and the closed set
is the image of the closed annulus.

Running the same construction with `φ` scaled by a time `t ∈ [0, 1]` is a homotopy from `w` to
the pinched map (`SymplecticGeometry.spherePinchHomotopy`, the case of
`TauCeti.IsEquiconnecting.pinchHomotopy`), so on the Riemann sphere the pinched
map has the spherical class of `w` (`SymplecticGeometry.sphericalClass_spherePinch`). Since the
pinched map is constant on a circle, it can then be cut along that circle by
`SymplecticGeometry.sphericalClass_eq_sphereCutOuter_add_sphereCutDisc`.

## Main definitions

* `SymplecticGeometry.annulusBump z ρ₁ ρ₂`: the tent function of the annulus, as a continuous map
  `OnePoint E → I`.
* `SymplecticGeometry.spherePinch h w z ρ₁ ρ₂ c hw`: the pinched map.
* `SymplecticGeometry.spherePinchHomotopy h w z ρ₁ ρ₂ c hw`: the homotopy from `w` to it.

## Main results

* `SymplecticGeometry.sphericalClass_eq_zero_of_isEquiconnecting`: a sphere `w` with
  `(w p, c) ∈ W` at every point `p` of the Riemann sphere has spherical class `0`. The connecting
  paths of `l` give a homotopy from `w` to the constant map `c`
  (`TauCeti.IsEquiconnecting.homotopicRel`), and the spherical class is homotopy invariant.
* The value lemmas `SymplecticGeometry.spherePinch_apply_coe_of_le_or_le` (off the open annulus),
  `SymplecticGeometry.spherePinch_apply_infty` and
  `SymplecticGeometry.spherePinch_apply_coe_of_mem_sphere` (on the middle circle).
* `SymplecticGeometry.sphericalClass_spherePinch`: pinching does not change the spherical class.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 4.2 (the Hurewicz map).
* J. Dugundji, *Locally equiconnected spaces and absolute neighborhood retracts*, Fund. Math. 57
  (1965), 187–193.
-/

public section

noncomputable section

open Filter Metric OnePoint Set Topology unitInterval

namespace SymplecticGeometry

variable {E X : Type*} [NormedAddCommGroup E] [ProperSpace E] [TopologicalSpace X]

/-- The tent function of the annulus `ρ₁ < ‖y - z‖ < ρ₂` in the one-point compactification of
`E`: at `y : E` it is `TauCeti.barTent (ρ₁, ρ₂) ‖y - z‖ / ((ρ₂ - ρ₁) / 2)`, clamped to `[0, 1]`,
and at `∞` it is `0`. It vanishes off the open annulus and, for `ρ₁ < ρ₂`, is `1` on its
middle circle. -/
def annulusBump (z : E) (ρ₁ ρ₂ : ℝ) : C(OnePoint E, I) :=
  OnePoint.continuousMapMk
    ⟨fun y => projIcc 0 1 zero_le_one (TauCeti.barTent (ρ₁, ρ₂) ‖y - z‖ / ((ρ₂ - ρ₁) / 2)),
      continuous_projIcc.comp (by fun_prop)⟩ 0 <| by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(isCompact_closedBall z ρ₂).compl_mem_coclosedCompact_of_isClosed
      isClosed_closedBall] with y hy
    rw [mem_compl_iff, mem_closedBall, dist_eq_norm, not_le] at hy
    rw [ContinuousMap.coe_mk, TauCeti.barTent_eq_zero_iff.2 (Or.inr hy.le), zero_div,
      projIcc_left, Set.Icc.mk_zero]

variable {z : E} {ρ₁ ρ₂ : ℝ}

theorem annulusBump_apply_coe (y : E) :
    annulusBump z ρ₁ ρ₂ y =
      projIcc 0 1 zero_le_one (TauCeti.barTent (ρ₁, ρ₂) ‖y - z‖ / ((ρ₂ - ρ₁) / 2)) :=
  (rfl)

@[simp]
theorem annulusBump_apply_infty : annulusBump z ρ₁ ρ₂ ∞ = 0 :=
  (rfl)

/-- The tent function of the annulus vanishes off the open annulus. -/
theorem annulusBump_apply_coe_of_le_or_le {y : E} (hy : ‖y - z‖ ≤ ρ₁ ∨ ρ₂ ≤ ‖y - z‖) :
    annulusBump z ρ₁ ρ₂ y = 0 := by
  rw [annulusBump_apply_coe, TauCeti.barTent_eq_zero_iff.2 hy, zero_div, projIcc_left,
    Set.Icc.mk_zero]

/-- The tent function of the annulus is `1` on its middle circle. -/
theorem annulusBump_apply_coe_of_mem_sphere (hρ : ρ₁ < ρ₂) {y : E}
    (hy : y ∈ sphere z ((ρ₁ + ρ₂) / 2)) : annulusBump z ρ₁ ρ₂ y = 1 := by
  rw [mem_sphere, dist_eq_norm] at hy
  rw [annulusBump_apply_coe, hy, TauCeti.barTent_eq_sub_fst (by dsimp only; linarith)
    (by dsimp only; linarith), show (ρ₁ + ρ₂) / 2 - (ρ₁, ρ₂).1 = (ρ₂ - ρ₁) / 2 by dsimp only; ring,
    div_self (by linarith), projIcc_right, Set.Icc.mk_one]

/-- The image in `OnePoint E` of the closed annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂` is closed. -/
private theorem isClosed_image_coe_annulus :
    IsClosed (((↑) : E → OnePoint E) '' {y | ρ₁ ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ ρ₂}) := by
  have hn : Continuous fun y : E => ‖y - z‖ := by fun_prop
  have hA : IsClosed {y : E | ρ₁ ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ ρ₂} :=
    (isClosed_le continuous_const hn).inter (isClosed_le hn continuous_const)
  refine isClosed_image_coe.2 ⟨hA, (isCompact_closedBall z ρ₂).of_isClosed_subset hA ?_⟩
  intro y hy
  rw [mem_closedBall, dist_eq_norm]
  exact hy.2

/-- The tent function of the annulus vanishes off the image of the closed annulus. -/
private theorem mem_image_coe_annulus_of_annulusBump_ne_zero {p : OnePoint E}
    (hp : annulusBump z ρ₁ ρ₂ p ≠ 0) :
    p ∈ ((↑) : E → OnePoint E) '' {y | ρ₁ ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ ρ₂} := by
  induction p using OnePoint.rec with
  | infty => exact absurd annulusBump_apply_infty hp
  | coe y =>
    refine mem_image_of_mem _ ⟨?_, ?_⟩ <;> by_contra! hy <;>
      exact hp (annulusBump_apply_coe_of_le_or_le
        (by first | exact Or.inl hy.le | exact Or.inr hy.le))

variable {W : Set (X × X)} {l : X × X → I → X}

/-- The sphere `w` **pinched** on the annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂`, on which it is `W`-close to the
point `c`: on the annulus it is `y ↦ l (w y, c) (annulusBump z ρ₁ ρ₂ y)`, the point reached along
the connecting path from `w y` to `c` at the time given by the tent function of the annulus;
elsewhere, and at `∞`, it is `w`. It is the case of `TauCeti.IsEquiconnecting.pinch` where `φ` is
the tent function. For `ρ₁ < ρ₂` it is `c` on the middle circle of the annulus
(`SymplecticGeometry.spherePinch_apply_coe_of_mem_sphere`). -/
def spherePinch (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint E, X)) (z : E) (ρ₁ ρ₂ : ℝ)
    (c : X) (hw : ∀ y : E, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w y, c) ∈ W) : C(OnePoint E, X) :=
  h.pinch w c (annulusBump z ρ₁ ρ₂) isClosed_image_coe_annulus
    (fun _ => mem_image_coe_annulus_of_annulusBump_ne_zero)
    fun _ ⟨y, hy, hyp⟩ => hyp ▸ hw y hy.1 hy.2

variable (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint E, X)) {c : X}
  (hw : ∀ y : E, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w y, c) ∈ W)

/-- On the closed annulus, the pinched map follows the connecting path from `w y` to `c` for the
time given by the tent function. -/
theorem spherePinch_apply_coe_of_le_of_le {y : E} (hy₁ : ρ₁ ≤ ‖y - z‖) (hy₂ : ‖y - z‖ ≤ ρ₂) :
    spherePinch h w z ρ₁ ρ₂ c hw y = l (w y, c) (annulusBump z ρ₁ ρ₂ y) := by
  rw [spherePinch, h.pinch_apply_of_mem _ _ _ _ _ _ (mem_image_of_mem _
    (show y ∈ {y : E | ρ₁ ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ ρ₂} from ⟨hy₁, hy₂⟩))]

/-- Off the open annulus, the pinched map is `w`. -/
theorem spherePinch_apply_coe_of_le_or_le {y : E} (hy : ‖y - z‖ ≤ ρ₁ ∨ ρ₂ ≤ ‖y - z‖) :
    spherePinch h w z ρ₁ ρ₂ c hw y = w y := by
  rw [spherePinch,
    h.pinch_apply_of_eq_zero _ _ _ _ _ _ (annulusBump_apply_coe_of_le_or_le hy)]

@[simp]
theorem spherePinch_apply_infty : spherePinch h w z ρ₁ ρ₂ c hw ∞ = w ∞ := by
  rw [spherePinch, h.pinch_apply_of_eq_zero _ _ _ _ _ _ annulusBump_apply_infty]

/-- For `ρ₁ < ρ₂`, the pinched map is `c` on the middle circle `‖y - z‖ = (ρ₁ + ρ₂) / 2` of the
annulus. -/
theorem spherePinch_apply_coe_of_mem_sphere (hρ : ρ₁ < ρ₂) {y : E}
    (hy : y ∈ sphere z ((ρ₁ + ρ₂) / 2)) : spherePinch h w z ρ₁ ρ₂ c hw y = c := by
  rw [spherePinch,
    h.pinch_apply_of_eq_one _ _ _ _ _ _ (annulusBump_apply_coe_of_mem_sphere hρ hy)]

/-- The homotopy from `w` to the pinched map `spherePinch h w z ρ₁ ρ₂ c hw`: at time `t` it is the
pinched map with the tent function scaled by `t`. It is `TauCeti.IsEquiconnecting.pinchHomotopy`
for the tent function. -/
def spherePinchHomotopy : w.Homotopy (spherePinch h w z ρ₁ ρ₂ c hw) :=
  h.pinchHomotopy w c (annulusBump z ρ₁ ρ₂) _ _ _

open scoped Classical in
theorem spherePinchHomotopy_apply (q : I × OnePoint E) :
    spherePinchHomotopy h w hw q =
      if q.2 ∈ ((↑) : E → OnePoint E) '' {y | ρ₁ ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ ρ₂} then
        l (w q.2, c) (q.1 * annulusBump z ρ₁ ρ₂ q.2)
      else w q.2 :=
  h.pinchHomotopy_apply _ _ _ _ _ _ q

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

/-- **A sphere that stays near one point has spherical class `0`.** Let `l` be an equiconnecting
map of `X` on `W`. If a map `w` from the Riemann sphere and a point `c` have `(w p, c) ∈ W` for
every `p`, then the spherical class of `w` is `0`. -/
theorem sphericalClass_eq_zero_of_isEquiconnecting {X : Type} [TopologicalSpace X]
    {W : Set (X × X)} {l : X × X → unitInterval → X} (h : TauCeti.IsEquiconnecting W l)
    {w : C(OnePoint ℂ, X)} {c : X} (hw : ∀ p, (w p, c) ∈ W) : sphericalClass w = 0 :=
  (sphericalClass_eq_of_homotopic
    (h.homotopicRel (g := ContinuousMap.const (OnePoint ℂ) c) hw).homotopic).trans
    (sphericalClass_const c)

end SymplecticGeometry

end
