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

## Pinching on finitely many annuli

For annuli `ρ₁ i ≤ ‖y - z i‖ ≤ ρ₂ i`, `i ∈ s`, with pairwise disjoint closed balls
`closedBall (z i) (ρ₂ i)`, on the annulus `i` of which `w` stays `W`-close to `c i`,
`SymplecticGeometry.spherePinchFinset` pinches all of them at once. Adding an annulus to the
family pinches the map once more on it (`SymplecticGeometry.spherePinchFinset_insert`), so by
induction on `s` the result is homotopic to `w` and has its spherical class. It is `c i` on the
middle circle of the annulus `i`, which is what
`SymplecticGeometry.sphericalClass_eq_sphereCutOuterFinset_add_sum` needs. The construction and
the induction follow those of `SymplecticGeometry.sphereCutOuterFinset`.

## Main definitions

* `SymplecticGeometry.annulusBump z ρ₁ ρ₂`: the tent function of the annulus, as a continuous map
  `OnePoint E → I`.
* `SymplecticGeometry.spherePinch h w z ρ₁ ρ₂ c hw`: the pinched map.
* `SymplecticGeometry.spherePinchHomotopy h w z ρ₁ ρ₂ c hw`: the homotopy from `w` to it.
* `SymplecticGeometry.spherePinchFinset h w z ρ₁ ρ₂ c s hw hd`: the map pinched on the annuli of a
  finite family.

## Main results

* `SymplecticGeometry.sphericalClass_eq_zero_of_isEquiconnecting`: a sphere `w` with
  `(w p, c) ∈ W` at every point `p` of the Riemann sphere has spherical class `0`. The connecting
  paths of `l` give a homotopy from `w` to the constant map `c`
  (`TauCeti.IsEquiconnecting.homotopicRel`), and the spherical class is homotopy invariant.
* The value lemmas `SymplecticGeometry.spherePinch_apply_coe_of_le_or_le` (off the open annulus),
  `SymplecticGeometry.spherePinch_apply_infty` and
  `SymplecticGeometry.spherePinch_apply_coe_of_mem_sphere` (on the middle circle).
* `SymplecticGeometry.sphericalClass_spherePinch`: pinching does not change the spherical class.
* The value lemmas `SymplecticGeometry.spherePinchFinset_apply_coe_of_le_or_le`,
  `SymplecticGeometry.spherePinchFinset_apply_infty` and
  `SymplecticGeometry.spherePinchFinset_apply_coe_of_mem_sphere`, and
  `SymplecticGeometry.sphericalClass_spherePinchFinset`: the same for a finite family of annuli.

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

/-! ### A finite family of annuli -/


section Finset

variable {ι : Type*} {z : ι → E} {ρ₁ ρ₂ : ι → ℝ} {c : ι → X} {s : Finset ι}

open scoped Classical in
/-- The function behind `spherePinchFinset`: at a point of the image of the closed annulus
`ρ₁ i ≤ ‖y - z i‖ ≤ ρ₂ i` for some `i ∈ s`, the point reached along the connecting path from
`w p` to `c i` at the time given by the tent function of that annulus; `w` elsewhere. -/
private def spherePinchFinsetFun (l : X × X → I → X) (w : C(OnePoint E, X)) (z : ι → E)
    (ρ₁ ρ₂ : ι → ℝ) (c : ι → X) (s : Finset ι) (p : OnePoint E) : X :=
  if hp : ∃ i ∈ s, p ∈ ((↑) : E → OnePoint E) '' {y | ρ₁ i ≤ ‖y - z i‖ ∧ ‖y - z i‖ ≤ ρ₂ i} then
    l (w p, c hp.choose) (annulusBump (z hp.choose) (ρ₁ hp.choose) (ρ₂ hp.choose) p)
  else w p

private theorem spherePinchFinsetFun_coe_of_le_of_le
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i)) {i : ι} (hi : i ∈ s)
    {y : E} (hy₁ : ρ₁ i ≤ ‖y - z i‖) (hy₂ : ‖y - z i‖ ≤ ρ₂ i) :
    spherePinchFinsetFun l w z ρ₁ ρ₂ c s y =
      l (w y, c i) (annulusBump (z i) (ρ₁ i) (ρ₂ i) y) := by
  have hp : ∃ i ∈ s, (y : OnePoint E) ∈
      ((↑) : E → OnePoint E) '' {y | ρ₁ i ≤ ‖y - z i‖ ∧ ‖y - z i‖ ≤ ρ₂ i} :=
    ⟨i, hi, mem_image_of_mem _ ⟨hy₁, hy₂⟩⟩
  rw [spherePinchFinsetFun, dite_eq_left hp]
  obtain ⟨hi', y', hy', hyy'⟩ := hp.choose_spec
  rw [coe_injective hyy'] at hy'
  rw [hd.elim hi' hi (not_disjoint_iff.2 ⟨y, mem_closedBall_iff_norm.2 hy'.2,
    mem_closedBall_iff_norm.2 hy₂⟩)]

private theorem spherePinchFinsetFun_coe_of_notMem {y : E}
    (hy : ∀ i ∈ s, ¬(ρ₁ i ≤ ‖y - z i‖ ∧ ‖y - z i‖ ≤ ρ₂ i)) :
    spherePinchFinsetFun l w z ρ₁ ρ₂ c s y = w y := by
  rw [spherePinchFinsetFun, dite_eq_right]
  rintro ⟨i, hi, y', hy', hyy'⟩
  exact hy i hi (coe_injective hyy' ▸ hy')

private theorem spherePinchFinsetFun_infty : spherePinchFinsetFun l w z ρ₁ ρ₂ c s ∞ = w ∞ := by
  rw [spherePinchFinsetFun, dite_eq_right]
  rintro ⟨i, -, y, -, hy⟩
  exact coe_ne_infty y hy

omit [ProperSpace E] in
/-- A point of the closed ball `j ∉ s` lies outside the closed balls `i ∈ s` when the closed
balls of `insert j s` are pairwise disjoint. -/
private theorem lt_norm_sub_of_insert [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hd : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i))
    {y : E} (hy : ‖y - z j‖ ≤ ρ₂ j) {i : ι} (hi : i ∈ s) : ρ₂ i < ‖y - z i‖ :=
  not_le.1 fun hyi => (hd (by simp [hi]) (by simp) (ne_of_mem_of_not_mem hi hj)).notMem_of_mem_left
    (mem_closedBall_iff_norm.2 hyi) (mem_closedBall_iff_norm.2 hy)

/-- Adding the annulus `j ∉ s` to the family pinches the map once more, on that annulus. -/
private theorem spherePinchFinsetFun_insert [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hd : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i))
    (g : C(OnePoint E, X)) (hg : ⇑g = spherePinchFinsetFun l w z ρ₁ ρ₂ c s)
    (hg' : ∀ y : E, ρ₁ j ≤ ‖y - z j‖ → ‖y - z j‖ ≤ ρ₂ j → (g y, c j) ∈ W) :
    spherePinchFinsetFun l w z ρ₁ ρ₂ c (insert j s) =
      spherePinch h g (z j) (ρ₁ j) (ρ₂ j) (c j) hg' := by
  have hds := hd.subset (Finset.coe_subset.2 (Finset.subset_insert j s))
  ext p
  induction p with
  | infty => rw [spherePinch_apply_infty, hg, spherePinchFinsetFun_infty w,
      spherePinchFinsetFun_infty w]
  | coe y =>
    by_cases hyj : ρ₁ j ≤ ‖y - z j‖ ∧ ‖y - z j‖ ≤ ρ₂ j
    · rw [spherePinch_apply_coe_of_le_of_le _ _ _ hyj.1 hyj.2,
        spherePinchFinsetFun_coe_of_le_of_le w hd (Finset.mem_insert_self j s) hyj.1 hyj.2, hg,
        spherePinchFinsetFun_coe_of_notMem w fun i hi hyi =>
          (lt_norm_sub_of_insert hj hd hyj.2 hi).not_ge hyi.2]
    rw [spherePinch_apply_coe_of_le_or_le _ _ _ (by
      by_contra! hy
      exact hyj ⟨hy.1.le, hy.2.le⟩), hg]
    by_cases hys : ∃ i ∈ s, ρ₁ i ≤ ‖y - z i‖ ∧ ‖y - z i‖ ≤ ρ₂ i
    · obtain ⟨i, hi, hyi⟩ := hys
      rw [spherePinchFinsetFun_coe_of_le_of_le w hd (Finset.mem_insert_of_mem hi) hyi.1 hyi.2,
        spherePinchFinsetFun_coe_of_le_of_le w hds hi hyi.1 hyi.2]
    · push Not at hys
      rw [spherePinchFinsetFun_coe_of_notMem w (Finset.forall_mem_insert _ _ _ |>.2
          ⟨hyj, fun i hi hyi => (hys i hi hyi.1).not_ge hyi.2⟩),
        spherePinchFinsetFun_coe_of_notMem w fun i hi hyi => (hys i hi hyi.1).not_ge hyi.2]

include h in
private theorem continuous_spherePinchFinsetFun
    (hw : ∀ i ∈ s, ∀ y : E, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, c i) ∈ W)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i)) :
    Continuous (spherePinchFinsetFun l w z ρ₁ ρ₂ c s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert w.continuous using 1
    ext p
    rw [spherePinchFinsetFun, dite_eq_right (by simp)]
  | insert j s hj ih =>
    let g : C(OnePoint E, X) :=
      ⟨_, ih (fun i hi => hw i (Finset.mem_insert_of_mem hi)) (hd.subset (by simp))⟩
    have hg' : ∀ y : E, ρ₁ j ≤ ‖y - z j‖ → ‖y - z j‖ ≤ ρ₂ j → (g y, c j) ∈ W :=
      fun y hy₁ hy₂ => by
        rw [ContinuousMap.coe_mk, spherePinchFinsetFun_coe_of_notMem w fun i hi hyi =>
          (lt_norm_sub_of_insert hj hd hy₂ hi).not_ge hyi.2]
        exact hw j (Finset.mem_insert_self j s) y hy₁ hy₂
    rw [spherePinchFinsetFun_insert h w hj hd g rfl hg']
    exact (spherePinch h g (z j) (ρ₁ j) (ρ₂ j) (c j) hg').continuous

/-- The sphere `w` **pinched on finitely many annuli** at once. The annuli
`ρ₁ i ≤ ‖y - z i‖ ≤ ρ₂ i`, `i ∈ s`, have pairwise disjoint closed balls
`closedBall (z i) (ρ₂ i)`, and on the annulus `i` the sphere `w` is `W`-close to the point `c i`.
On the annulus `i` the pinched map is `y ↦ l (w y, c i) (annulusBump (z i) (ρ₁ i) (ρ₂ i) y)`, as
for `SymplecticGeometry.spherePinch`; off the annuli, and at `∞`, it is `w`. -/
def spherePinchFinset (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint E, X)) (z : ι → E)
    (ρ₁ ρ₂ : ι → ℝ) (c : ι → X) (s : Finset ι)
    (hw : ∀ i ∈ s, ∀ y : E, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, c i) ∈ W)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i)) : C(OnePoint E, X) where
  toFun := spherePinchFinsetFun l w z ρ₁ ρ₂ c s
  continuous_toFun := continuous_spherePinchFinsetFun h w hw hd

variable (hw : ∀ i ∈ s, ∀ y : E, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, c i) ∈ W)
  (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i))

private theorem coe_spherePinchFinset :
    ⇑(spherePinchFinset h w z ρ₁ ρ₂ c s hw hd) = spherePinchFinsetFun l w z ρ₁ ρ₂ c s :=
  (rfl)

/-- On the closed annulus `i ∈ s`, the map pinched on the family follows the connecting path from
`w y` to `c i` for the time given by the tent function of that annulus. -/
theorem spherePinchFinset_apply_coe_of_le_of_le {i : ι} (hi : i ∈ s) {y : E}
    (hy₁ : ρ₁ i ≤ ‖y - z i‖) (hy₂ : ‖y - z i‖ ≤ ρ₂ i) :
    spherePinchFinset h w z ρ₁ ρ₂ c s hw hd y =
      l (w y, c i) (annulusBump (z i) (ρ₁ i) (ρ₂ i) y) := by
  rw [coe_spherePinchFinset, spherePinchFinsetFun_coe_of_le_of_le w hd hi hy₁ hy₂]

/-- Off the open annuli of the family, the pinched map is `w`. -/
theorem spherePinchFinset_apply_coe_of_le_or_le {y : E}
    (hy : ∀ i ∈ s, ‖y - z i‖ ≤ ρ₁ i ∨ ρ₂ i ≤ ‖y - z i‖) :
    spherePinchFinset h w z ρ₁ ρ₂ c s hw hd y = w y := by
  by_cases hys : ∃ i ∈ s, ρ₁ i ≤ ‖y - z i‖ ∧ ‖y - z i‖ ≤ ρ₂ i
  · obtain ⟨i, hi, hy₁, hy₂⟩ := hys
    rw [spherePinchFinset_apply_coe_of_le_of_le h w hw hd hi hy₁ hy₂,
      annulusBump_apply_coe_of_le_or_le (hy i hi), h.apply_zero _ (hw i hi y hy₁ hy₂)]
  · push Not at hys
    rw [coe_spherePinchFinset,
      spherePinchFinsetFun_coe_of_notMem w fun i hi hyi => (hys i hi hyi.1).not_ge hyi.2]

@[simp]
theorem spherePinchFinset_apply_infty : spherePinchFinset h w z ρ₁ ρ₂ c s hw hd ∞ = w ∞ := by
  rw [coe_spherePinchFinset, spherePinchFinsetFun_infty w]

/-- For `i ∈ s` with `ρ₁ i < ρ₂ i`, the map pinched on the family is `c i` on the middle circle
`‖y - z i‖ = (ρ₁ i + ρ₂ i) / 2` of the annulus `i`. -/
theorem spherePinchFinset_apply_coe_of_mem_sphere {i : ι} (hi : i ∈ s) (hρ : ρ₁ i < ρ₂ i)
    {y : E} (hy : y ∈ sphere (z i) ((ρ₁ i + ρ₂ i) / 2)) :
    spherePinchFinset h w z ρ₁ ρ₂ c s hw hd y = c i := by
  have hy' : ‖y - z i‖ = (ρ₁ i + ρ₂ i) / 2 := by rwa [mem_sphere, dist_eq_norm] at hy
  have hy₁ : ρ₁ i ≤ ‖y - z i‖ := by rw [hy']; linarith
  have hy₂ : ‖y - z i‖ ≤ ρ₂ i := by rw [hy']; linarith
  rw [spherePinchFinset_apply_coe_of_le_of_le h w hw hd hi hy₁ hy₂,
    annulusBump_apply_coe_of_mem_sphere hρ hy, h.apply_one _ (hw i hi y hy₁ hy₂)]

@[simp]
theorem spherePinchFinset_empty
    (hw : ∀ i ∈ (∅ : Finset ι), ∀ y : E, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, c i) ∈ W)
    (hd : ((∅ : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i)) :
    spherePinchFinset h w z ρ₁ ρ₂ c ∅ hw hd = w := by
  ext p
  induction p with
  | infty => simp
  | coe y => exact spherePinchFinset_apply_coe_of_le_or_le h w hw hd (by simp)

/-- On the closed annulus `j ∉ s`, the map pinched on the annuli `i ∈ s` is `W`-close to `c j`,
as `w` is, when the closed balls of `insert j s` are pairwise disjoint. -/
theorem spherePinchFinset_mem_of_insert [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hw' : ∀ i ∈ insert j s, ∀ y : E, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, c i) ∈ W)
    (hd' : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i))
    (y : E) (hy₁ : ρ₁ j ≤ ‖y - z j‖) (hy₂ : ‖y - z j‖ ≤ ρ₂ j) :
    (spherePinchFinset h w z ρ₁ ρ₂ c s (fun i hi => hw' i (Finset.mem_insert_of_mem hi)) hd y,
      c j) ∈ W := by
  rw [spherePinchFinset_apply_coe_of_le_or_le h w _ hd fun i hi =>
    Or.inr (lt_norm_sub_of_insert hj hd' hy₂ hi).le]
  exact hw' j (Finset.mem_insert_self j s) y hy₁ hy₂

/-- Adding an annulus `j ∉ s` to the family pinches the map once more, on that annulus. -/
theorem spherePinchFinset_insert [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hw' : ∀ i ∈ insert j s, ∀ y : E, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, c i) ∈ W)
    (hd' : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i)) :
    spherePinchFinset h w z ρ₁ ρ₂ c (insert j s) hw' hd' =
      spherePinch h
        (spherePinchFinset h w z ρ₁ ρ₂ c s (fun i hi => hw' i (Finset.mem_insert_of_mem hi)) hd)
        (z j) (ρ₁ j) (ρ₂ j) (c j) (spherePinchFinset_mem_of_insert h w hd hj hw' hd') :=
  DFunLike.coe_injective <| by
    rw [coe_spherePinchFinset,
      spherePinchFinsetFun_insert h w hj hd' _ (coe_spherePinchFinset h w _ hd)]

/-- The sphere pinched on finitely many annuli is homotopic to `w`. -/
theorem spherePinchFinset_homotopic : (spherePinchFinset h w z ρ₁ ρ₂ c s hw hd).Homotopic w := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [spherePinchFinset_empty]
  | insert j s hj ih =>
    have hds := hd.subset (Finset.coe_subset.2 (Finset.subset_insert j s))
    rw [spherePinchFinset_insert h w hds hj]
    exact (spherePinch_homotopic h _ _).trans (ih _ hds)

/-- **Pinching on finitely many annuli does not change the spherical class**: the sphere `w`
pinched at once on finitely many annuli with pairwise disjoint closed balls, on each of which it
is `W`-close to a point, has the spherical class of `w`. -/
theorem sphericalClass_spherePinchFinset {X : Type} [TopologicalSpace X] {W : Set (X × X)}
    {l : X × X → I → X} (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint ℂ, X)) {ι : Type*}
    {z : ι → ℂ} {ρ₁ ρ₂ : ι → ℝ} {c : ι → X} {s : Finset ι}
    (hw : ∀ i ∈ s, ∀ y : ℂ, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, c i) ∈ W)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i)) :
    sphericalClass (spherePinchFinset h w z ρ₁ ρ₂ c s hw hd) = sphericalClass w :=
  sphericalClass_eq_of_homotopic (spherePinchFinset_homotopic h w hw hd)

end Finset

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
