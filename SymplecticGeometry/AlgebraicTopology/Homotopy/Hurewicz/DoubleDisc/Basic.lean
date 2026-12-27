/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import SymplecticGeometry.Geometry.Euclidean.Inversion

/-!
# The doubled disc

Two maps `f g : ℂ → X` that are continuous on the closed disc `closedBall z r`, with `0 < r`, and
agree on its boundary circle `sphere z r` glue to a map from the Riemann sphere,
`doubledDisc z hr f g hf hg hfg : C(OnePoint ℂ, X)`. It is `f` on the closed disc, and outside the
open disc it is `g` composed with the inversion in the circle, `p ↦ z + r ^ 2 / conj (p - z)`,
which maps the outside of the open disc onto the closed disc minus its centre; it sends `∞` to
`g z`. So the Riemann sphere is seen as two copies of the closed disc glued along their boundary,
with `f` on one copy and `g` on the other.

The inversion is Mathlib's `EuclideanGeometry.inversion z r`, which on `ℂ` is given by the formula
above (Tau Ceti's `TauCeti.inversion_eq_conj_reciprocal`). It reverses the orientation, so the
copy of `g` enters the sphere with the opposite orientation.

## Main definitions

* `SymplecticGeometry.doubledDisc`: the doubled disc of `f` and `g`.

## Main results

* `SymplecticGeometry.doubledDisc_coe_of_mem_closedBall`: on the closed disc it is `f`.
* `SymplecticGeometry.doubledDisc_coe_of_notMem_ball`: outside the open disc it is
  `p ↦ g (z + r ^ 2 / conj (p - z))`.
* `SymplecticGeometry.doubledDisc_infty`: it sends `∞` to `g z`.
* `SymplecticGeometry.doubledDisc_congr`: it depends only on `f` and `g` on the closed disc.
* `SymplecticGeometry.doubledDisc_comp`: naturality under continuous maps `X → Y`.
-/

public section

noncomputable section

open ComplexConjugate EuclideanGeometry Filter Metric OnePoint Set
open scoped Topology

namespace SymplecticGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The gluing of `f` on the closed disc and `g ∘ inversion` outside it is continuous on `ℂ`. -/
private theorem continuous_ite_inversion {z : ℂ} {r : ℝ} (hr : 0 < r) {f g : ℂ → X}
    (hf : ContinuousOn f (closedBall z r)) (hg : ContinuousOn g (closedBall z r))
    (hfg : EqOn f g (sphere z r)) :
    Continuous fun p : ℂ ↦ if dist p z ≤ r then f p else g (inversion z r p) := by
  rw [← continuousOn_univ]
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro p ⟨-, hp⟩
    have hp : p ∈ sphere z r := frontier_closedBall_subset_sphere hp
    rw [inversion_of_mem_sphere hp]
    exact hfg hp
  · rw [univ_inter]
    exact hf.mono (closure_minimal subset_rfl isClosed_closedBall)
  · rw [univ_inter]
    have hinv : ContinuousOn (inversion z r) {p | r ≤ dist p z} := fun p hp ↦
      (continuousAt_const.inversion continuousAt_const continuousAt_id
        (dist_pos.1 (hr.trans_le hp))).continuousWithinAt
    refine (hg.comp hinv fun p hp ↦
      (dist_inversion_center_le_iff hr (dist_pos.1 (hr.trans_le hp))).2 hp).mono ?_
    exact closure_minimal (fun p hp ↦ (not_le.1 hp).le)
      (isClosed_le continuous_const (continuous_id.dist continuous_const))

/-- The **doubled disc** of two maps `f g : ℂ → X` that are continuous on the closed disc
`closedBall z r`, with `0 < r`, and agree on the circle `sphere z r`: the map from the Riemann
sphere that is `f` on the closed disc, `p ↦ g (z + r ^ 2 / conj (p - z))` outside the open disc
(the inversion in the circle), and `g z` at `∞`. -/
def doubledDisc (z : ℂ) {r : ℝ} (hr : 0 < r) (f g : ℂ → X) (hf : ContinuousOn f (closedBall z r))
    (hg : ContinuousOn g (closedBall z r)) (hfg : EqOn f g (sphere z r)) : C(OnePoint ℂ, X) :=
  continuousMapMk ⟨fun p ↦ if dist p z ≤ r then f p else g (inversion z r p),
    continuous_ite_inversion hr hf hg hfg⟩ (g z) <| by
    rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
    have hev : ∀ᶠ p in Bornology.cobounded ℂ, r < dist p z :=
      (tendsto_dist_right_cobounded_atTop z).eventually_gt_atTop r
    have hlim : Tendsto (inversion z r) (Bornology.cobounded ℂ) (𝓝[closedBall z r] z) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_inversion_cobounded_nhds_center z r, hev.mono fun p hp ↦
        (dist_inversion_center_le_iff hr (dist_pos.1 (hr.trans hp))).2 hp.le⟩
    refine ((hg z (mem_closedBall_self hr.le)).tendsto.comp hlim).congr' ?_
    filter_upwards [hev] with p hp
    simp [hp.not_ge]

variable (z : ℂ) {r : ℝ} (hr : 0 < r) {f g : ℂ → X} (hf : ContinuousOn f (closedBall z r))
  (hg : ContinuousOn g (closedBall z r)) (hfg : EqOn f g (sphere z r))

/-- At a point of `ℂ`, the doubled disc is `f` on the closed disc and `g` composed with the
inversion in the circle `sphere z r` outside it. -/
theorem doubledDisc_coe (p : ℂ) :
    doubledDisc z hr f g hf hg hfg p = if dist p z ≤ r then f p else g (inversion z r p) :=
  (rfl)

/-- The doubled disc sends `∞` to `g z`, the value of `g` at the centre of the disc. -/
@[simp]
theorem doubledDisc_infty : doubledDisc z hr f g hf hg hfg ∞ = g z :=
  (rfl)

/-- On the closed disc `closedBall z r`, the doubled disc is `f`. -/
theorem doubledDisc_coe_of_mem_closedBall {p : ℂ} (hp : p ∈ closedBall z r) :
    doubledDisc z hr f g hf hg hfg p = f p := by
  simp [doubledDisc_coe, mem_closedBall.1 hp]

/-- Outside the open disc `ball z r`, the doubled disc is `g` composed with the inversion in the
circle `sphere z r`, `p ↦ z + r ^ 2 / conj (p - z)`. -/
theorem doubledDisc_coe_of_notMem_ball {p : ℂ} (hp : p ∉ ball z r) :
    doubledDisc z hr f g hf hg hfg p = g (z + r ^ 2 / conj (p - z)) := by
  have hinv := TauCeti.inversion_eq_conj_reciprocal z r p
  rw [RCLike.ofReal_eq_complex_ofReal] at hinv
  rw [← hinv]
  rcases (not_lt.1 (mt mem_ball.2 hp)).eq_or_lt with h | h
  · have hs : p ∈ sphere z r := mem_sphere.2 h.symm
    rw [doubledDisc_coe_of_mem_closedBall z hr hf hg hfg (sphere_subset_closedBall hs),
      inversion_of_mem_sphere hs, hfg hs]
  · simp [doubledDisc_coe, h.not_ge]

/-- The doubled disc depends only on the values of `f` and `g` on the closed disc
`closedBall z r`. -/
theorem doubledDisc_congr {f' g' : ℂ → X} (hf' : ContinuousOn f' (closedBall z r))
    (hg' : ContinuousOn g' (closedBall z r)) (hfg' : EqOn f' g' (sphere z r))
    (hff' : EqOn f f' (closedBall z r)) (hgg' : EqOn g g' (closedBall z r)) :
    doubledDisc z hr f g hf hg hfg = doubledDisc z hr f' g' hf' hg' hfg' := by
  ext x
  induction x using OnePoint.rec with
  | infty => simpa using hgg' (mem_closedBall_self hr.le)
  | coe p =>
    rw [doubledDisc_coe, doubledDisc_coe]
    split_ifs with h
    · exact hff' (mem_closedBall.2 h)
    · have hpz : p ≠ z := fun hpz ↦ h (by rw [hpz, dist_self]; exact hr.le)
      exact hgg' (mem_closedBall.2 ((dist_inversion_center_le_iff hr hpz).2 (not_le.1 h).le))

/-- **Naturality of the doubled disc**: for `h : C(X, Y)`, the doubled disc of `h ∘ f` and
`h ∘ g` is `h` composed with the doubled disc of `f` and `g`. -/
theorem doubledDisc_comp (h : C(X, Y)) :
    doubledDisc z hr (h ∘ f) (h ∘ g) (h.continuous.comp_continuousOn hf)
      (h.continuous.comp_continuousOn hg) (hfg.comp_left (g := h)) =
      h.comp (doubledDisc z hr f g hf hg hfg) := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp
  | coe p =>
    rw [ContinuousMap.comp_apply, doubledDisc_coe, doubledDisc_coe]
    split_ifs <;> rfl

end SymplecticGeometry

end
