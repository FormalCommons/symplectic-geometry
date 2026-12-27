/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Homotopy.Basic
import TauCeti.Analysis.Normed.Module.Basic
import TauCeti.Topology.Compactification.OnePoint.Map
import TauCeti.Topology.Maps.Proper.Metric
import SymplecticGeometry.Topology.Compactification.OnePoint.Homotopy

/-!
# Collapsing an annulus onto a circle

Fix a point `z` of a real normed space `E` and reals `0 < a < r < b`. The piecewise linear profile
`ρ = SymplecticGeometry.annulusCollapseRadius a r b`,
`ρ t = min (r / a * t) r + max (t - b) 0`, is `t ↦ r / a * t` on `(-∞, a]`, constant equal to `r`
on `[a, b]` and `t ↦ t - b + r` on `[b, ∞)`. It is continuous, monotone, strictly increasing off
`[a, b]`, vanishes at `0` and stays at bounded distance from the identity on `[0, ∞)`.

The radial map `SymplecticGeometry.annulusCollapseMap z a r b`,
`x ↦ z + (ρ ‖x - z‖ / ‖x - z‖) • (x - z)`, moves each point along its ray from `z` so that its
distance to `z` becomes `ρ ‖x - z‖`. It collapses the closed annulus `a ≤ ‖x - z‖ ≤ b` onto the
sphere `sphere z r`, which it fixes pointwise, maps the ball `ball z a` into `ball z r` by a
homothety, maps the complement of `closedBall z b` outside `closedBall z r`, and maps
`closedBall z b` into `closedBall z r` and the complement of `ball z a` outside `ball z r`. It
stays at distance at most `r + b` from the identity, so on a proper space it is a proper map and
extends, by fixing `∞`, to a continuous self-map `SymplecticGeometry.onePointAnnulusCollapse` of
`OnePoint E`. The straight-line homotopy to the identity also stays at bounded distance from the
identity, so it extends as well (`OnePoint.homotopicRel_of_isProperMap`), and the extension is
homotopic to the identity relative to `{∞}`
(`SymplecticGeometry.homotopicRel_onePointAnnulusCollapse`).

For `E = ℂ`, this map of the Riemann sphere `OnePoint ℂ` turns a map that is constant on the
circle `sphere z r` into a homotopic one that is constant on a whole closed annulus around it.

The continuity of the radial map at `z` is Tau Ceti's `Continuous.div_norm_smul`.
-/

public section

open Set Metric OnePoint unitInterval

namespace SymplecticGeometry

/-! ### The radial profile -/

/-- The piecewise linear profile `t ↦ min (r / a * t) r + max (t - b) 0`. For `0 < a ≤ b` and
`0 ≤ r`, it is `t ↦ r / a * t` up to `a`, constant equal to `r` on `[a, b]`, and `t ↦ t - b + r`
from `b` on. -/
noncomputable def annulusCollapseRadius (a r b t : ℝ) : ℝ :=
  min (r / a * t) r + max (t - b) 0

variable {a r b t : ℝ}

theorem annulusCollapseRadius_def (a r b t : ℝ) :
    annulusCollapseRadius a r b t = min (r / a * t) r + max (t - b) 0 :=
  (rfl)

@[fun_prop]
theorem continuous_annulusCollapseRadius (a r b : ℝ) :
    Continuous (annulusCollapseRadius a r b) := by
  unfold annulusCollapseRadius; fun_prop

theorem annulusCollapseRadius_zero (hr : 0 ≤ r) (hb : 0 ≤ b) :
    annulusCollapseRadius a r b 0 = 0 := by
  simp [annulusCollapseRadius_def, hr, hb]

theorem annulusCollapseRadius_of_le (ha : 0 < a) (hr : 0 ≤ r) (hab : a ≤ b) (ht : t ≤ a) :
    annulusCollapseRadius a r b t = r / a * t := by
  have h : r / a * t ≤ r := by
    calc r / a * t ≤ r / a * a := mul_le_mul_of_nonneg_left ht (div_nonneg hr ha.le)
      _ = r := div_mul_cancel₀ r ha.ne'
  rw [annulusCollapseRadius_def, min_eq_left h, max_eq_right (by linarith), add_zero]

theorem annulusCollapseRadius_of_mem_Icc (ha : 0 < a) (hr : 0 ≤ r) (ht : t ∈ Icc a b) :
    annulusCollapseRadius a r b t = r := by
  have h : r ≤ r / a * t := by
    calc r = r / a * a := (div_mul_cancel₀ r ha.ne').symm
      _ ≤ r / a * t := mul_le_mul_of_nonneg_left ht.1 (div_nonneg hr ha.le)
  rw [annulusCollapseRadius_def, min_eq_right h, max_eq_right (by linarith [ht.2]), add_zero]

theorem annulusCollapseRadius_of_ge (ha : 0 < a) (hr : 0 ≤ r) (hab : a ≤ b) (ht : b ≤ t) :
    annulusCollapseRadius a r b t = t - b + r := by
  have h : r ≤ r / a * t := by
    calc r = r / a * a := (div_mul_cancel₀ r ha.ne').symm
      _ ≤ r / a * t := mul_le_mul_of_nonneg_left (hab.trans ht) (div_nonneg hr ha.le)
  rw [annulusCollapseRadius_def, min_eq_right h, max_eq_left (by linarith)]
  ring

theorem monotone_annulusCollapseRadius (ha : 0 ≤ a) (hr : 0 ≤ r) :
    Monotone (annulusCollapseRadius a r b) := fun s t hst ↦ by
  rw [annulusCollapseRadius_def, annulusCollapseRadius_def]
  gcongr

theorem strictMonoOn_annulusCollapseRadius_Iic (ha : 0 < a) (hr : 0 < r) (hab : a ≤ b) :
    StrictMonoOn (annulusCollapseRadius a r b) (Iic a) := fun s hs t ht hst ↦ by
  rw [annulusCollapseRadius_of_le ha hr.le hab hs, annulusCollapseRadius_of_le ha hr.le hab ht]
  exact mul_lt_mul_of_pos_left hst (div_pos hr ha)

theorem strictMonoOn_annulusCollapseRadius_Ici (ha : 0 < a) (hr : 0 ≤ r) (hab : a ≤ b) :
    StrictMonoOn (annulusCollapseRadius a r b) (Ici b) := fun s hs t ht hst ↦ by
  rw [annulusCollapseRadius_of_ge ha hr hab hs, annulusCollapseRadius_of_ge ha hr hab ht]
  linarith

theorem annulusCollapseRadius_nonneg (ha : 0 ≤ a) (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ annulusCollapseRadius a r b t := by
  rw [annulusCollapseRadius_def]
  exact add_nonneg (le_min (mul_nonneg (div_nonneg hr ha) ht) hr) (le_max_right _ _)

/-- On `[0, ∞)`, the profile stays within `r + b` of the identity. -/
theorem abs_annulusCollapseRadius_sub_le (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (ht : 0 ≤ t) :
    |annulusCollapseRadius a r b t - t| ≤ r + b := by
  rw [annulusCollapseRadius_def, abs_le]
  have h1 : 0 ≤ min (r / a * t) r := le_min (mul_nonneg (div_nonneg hr ha) ht) hr
  have h2 : min (r / a * t) r ≤ r := min_le_right _ _
  have h3 : t - b ≤ max (t - b) 0 := le_max_left _ _
  have h4 : max (t - b) 0 ≤ t := max_le (by linarith) ht
  constructor <;> linarith

/-! ### The radial map on `E` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial map `x ↦ z + (ρ ‖x - z‖ / ‖x - z‖) • (x - z)` for the profile
`ρ = annulusCollapseRadius a r b`. For `0 < a ≤ r ≤ b`, it collapses the closed annulus
`a ≤ ‖x - z‖ ≤ b` onto `sphere z r`. -/
noncomputable def annulusCollapseMap (z : E) (a r b : ℝ) (x : E) : E :=
  z + (annulusCollapseRadius a r b ‖x - z‖ / ‖x - z‖) • (x - z)

variable (z : E)

theorem annulusCollapseMap_def (a r b : ℝ) (x : E) :
    annulusCollapseMap z a r b x = z + (annulusCollapseRadius a r b ‖x - z‖ / ‖x - z‖) • (x - z) :=
  (rfl)

@[simp]
theorem annulusCollapseMap_self (a r b : ℝ) : annulusCollapseMap z a r b z = z := by
  simp [annulusCollapseMap_def]

/-- The radial map moves `x` to distance `ρ ‖x - z‖` from `z`. -/
theorem norm_annulusCollapseMap_sub (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (x : E) :
    ‖annulusCollapseMap z a r b x - z‖ = annulusCollapseRadius a r b ‖x - z‖ := by
  rcases eq_or_ne x z with rfl | hx
  · simp [annulusCollapseRadius_zero hr hb]
  have hx' : ‖x - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  rw [annulusCollapseMap_def, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
    (div_nonneg (annulusCollapseRadius_nonneg ha hr (norm_nonneg _)) (norm_nonneg _)),
    div_mul_cancel₀ _ hx']

/-- The radial map stays within distance `r + b` of the identity. -/
theorem dist_annulusCollapseMap_le (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) (x : E) :
    dist (annulusCollapseMap z a r b x) x ≤ r + b := by
  rcases eq_or_ne x z with rfl | hx
  · simpa using add_nonneg hr hb
  have hx' : ‖x - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hx)
  have h : annulusCollapseMap z a r b x - x =
      (annulusCollapseRadius a r b ‖x - z‖ / ‖x - z‖ - 1) • (x - z) := by
    rw [annulusCollapseMap_def, sub_smul, one_smul]
    abel
  have h2 : (annulusCollapseRadius a r b ‖x - z‖ / ‖x - z‖ - 1) * ‖x - z‖ =
      annulusCollapseRadius a r b ‖x - z‖ - ‖x - z‖ := by
    rw [sub_mul, div_mul_cancel₀ _ hx', one_mul]
  rw [dist_eq_norm, h, norm_smul, Real.norm_eq_abs, ← abs_of_nonneg (norm_nonneg (x - z)),
    ← abs_mul, abs_of_nonneg (norm_nonneg (x - z)), h2]
  exact abs_annulusCollapseRadius_sub_le ha hr hb (norm_nonneg _)

theorem continuous_annulusCollapseMap (hr : 0 ≤ r) (hb : 0 ≤ b) :
    Continuous (annulusCollapseMap z a r b) := by
  have h := Continuous.div_norm_smul (τ := fun x : E ↦ annulusCollapseRadius a r b ‖x - z‖)
    (y := fun x : E ↦ x - z) (by fun_prop) (by fun_prop) fun x hx ↦ by
      have : ‖x - z‖ = 0 :=
        (isClosed_eq (f := fun q : E ↦ ‖q - z‖) (by fun_prop) continuous_const).frontier_subset hx
      simp [this, annulusCollapseRadius_zero hr hb]
  exact continuous_const.add h

/-- On a proper space, the radial map is proper, since it stays at bounded distance from the
identity. -/
theorem isProperMap_annulusCollapseMap [ProperSpace E] (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    IsProperMap (annulusCollapseMap z a r b) :=
  isProperMap_id.of_dist_le (continuous_annulusCollapseMap z hr hb) fun x ↦
    (dist_comm _ _).trans_le (dist_annulusCollapseMap_le z ha hr hb x)

/-- On the closed ball `closedBall z a`, the radial map is the homothety of centre `z` and ratio
`r / a`. -/
theorem annulusCollapseMap_of_norm_sub_le (ha : 0 < a) (hr : 0 ≤ r) (hab : a ≤ b) {x : E}
    (hx : ‖x - z‖ ≤ a) : annulusCollapseMap z a r b x = z + (r / a) • (x - z) := by
  rcases eq_or_ne x z with rfl | hxz
  · simp
  have hx' : ‖x - z‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hxz)
  rw [annulusCollapseMap_def, annulusCollapseRadius_of_le ha hr hab hx, mul_div_cancel_right₀ _ hx']

/-- The radial map fixes the sphere `sphere z r` pointwise. -/
theorem annulusCollapseMap_of_mem_sphere (ha : 0 < a) (har : a ≤ r) (hrb : r ≤ b) {x : E}
    (hx : x ∈ sphere z r) : annulusCollapseMap z a r b x = x := by
  rw [mem_sphere_iff_norm] at hx
  have hr : 0 < r := ha.trans_le har
  rw [annulusCollapseMap_def, hx, annulusCollapseRadius_of_mem_Icc ha hr.le ⟨har, hrb⟩,
    div_self hr.ne', one_smul, add_sub_cancel]

/-- The radial map collapses the closed annulus `a ≤ ‖x - z‖ ≤ b` onto the sphere
`sphere z r`. -/
theorem image_annulusCollapseMap_annulus (ha : 0 < a) (har : a ≤ r) (hrb : r ≤ b) :
    annulusCollapseMap z a r b '' {x | ‖x - z‖ ∈ Icc a b} = sphere z r := by
  have hr : 0 < r := ha.trans_le har
  refine Subset.antisymm ?_ fun y hy ↦ ⟨y, ?_, annulusCollapseMap_of_mem_sphere z ha har hrb hy⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_sphere_iff_norm, norm_annulusCollapseMap_sub z ha.le hr.le (hr.le.trans hrb),
      annulusCollapseRadius_of_mem_Icc ha hr.le hx]
  · rw [mem_sphere_iff_norm] at hy
    rw [mem_ofPred_eq]
    rw [hy]
    exact ⟨har, hrb⟩

/-- The radial map sends the ball `ball z a` into the ball `ball z r`. -/
theorem mapsTo_annulusCollapseMap_ball (ha : 0 < a) (hr : 0 < r) (hab : a ≤ b) :
    MapsTo (annulusCollapseMap z a r b) (ball z a) (ball z r) := fun x hx ↦ by
  rw [mem_ball_iff_norm] at hx ⊢
  rw [norm_annulusCollapseMap_sub z ha.le hr.le (ha.le.trans hab),
    annulusCollapseRadius_of_le ha hr.le hab hx.le]
  calc r / a * ‖x - z‖ < r / a * a := mul_lt_mul_of_pos_left hx (div_pos hr ha)
    _ = r := div_mul_cancel₀ r ha.ne'

/-- The radial map sends the complement of `closedBall z b` outside `closedBall z r`. -/
theorem mapsTo_annulusCollapseMap_compl_closedBall (ha : 0 < a) (hr : 0 ≤ r) (hab : a ≤ b) :
    MapsTo (annulusCollapseMap z a r b) (closedBall z b)ᶜ (closedBall z r)ᶜ := fun x hx ↦ by
  simp only [mem_compl_iff, mem_closedBall_iff_norm, not_le] at hx ⊢
  rw [norm_annulusCollapseMap_sub z ha.le hr (ha.le.trans hab),
    annulusCollapseRadius_of_ge ha hr hab hx.le]
  linarith

/-- The radial map sends the closed ball `closedBall z b` into the closed ball `closedBall z r`. -/
theorem mapsTo_annulusCollapseMap_closedBall (ha : 0 < a) (hr : 0 ≤ r) (hab : a ≤ b) :
    MapsTo (annulusCollapseMap z a r b) (closedBall z b) (closedBall z r) := fun x hx ↦ by
  rw [mem_closedBall_iff_norm] at hx ⊢
  rw [norm_annulusCollapseMap_sub z ha.le hr (ha.le.trans hab)]
  calc annulusCollapseRadius a r b ‖x - z‖ ≤ annulusCollapseRadius a r b b :=
        monotone_annulusCollapseRadius ha.le hr hx
    _ = r := annulusCollapseRadius_of_mem_Icc ha hr ⟨hab, le_rfl⟩

/-- The radial map sends the complement of `ball z a` into the complement of `ball z r`. -/
theorem mapsTo_annulusCollapseMap_compl_ball (ha : 0 < a) (hr : 0 ≤ r) (hab : a ≤ b) :
    MapsTo (annulusCollapseMap z a r b) (ball z a)ᶜ (ball z r)ᶜ := fun x hx ↦ by
  simp only [mem_compl_iff, mem_ball_iff_norm, not_lt] at hx ⊢
  rw [norm_annulusCollapseMap_sub z ha.le hr (ha.le.trans hab)]
  calc r = annulusCollapseRadius a r b a :=
        (annulusCollapseRadius_of_mem_Icc ha hr ⟨le_rfl, hab⟩).symm
    _ ≤ annulusCollapseRadius a r b ‖x - z‖ := monotone_annulusCollapseRadius ha.le hr hx

/-! ### The extension to the one-point compactification -/

variable [ProperSpace E]

/-- The collapse of the closed annulus `a ≤ ‖x - z‖ ≤ b` onto `sphere z r`, as a continuous
self-map of `OnePoint E` that is `annulusCollapseMap z a r b` on `E` and fixes `∞`. -/
noncomputable def onePointAnnulusCollapse (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b) :
    C(OnePoint E, OnePoint E) :=
  ⟨OnePoint.map (annulusCollapseMap z a r b),
    TauCeti.continuous_onePointMap_of_isProperMap (isProperMap_annulusCollapseMap z ha hr hb)⟩

variable (ha : 0 ≤ a) (hr : 0 ≤ r) (hb : 0 ≤ b)

theorem coe_onePointAnnulusCollapse :
    ⇑(onePointAnnulusCollapse z ha hr hb) = OnePoint.map (annulusCollapseMap z a r b) :=
  (rfl)

@[simp]
theorem onePointAnnulusCollapse_coe (x : E) :
    onePointAnnulusCollapse z ha hr hb x = ↑(annulusCollapseMap z a r b x) := by
  simp [coe_onePointAnnulusCollapse]

@[simp]
theorem onePointAnnulusCollapse_infty : onePointAnnulusCollapse z ha hr hb ∞ = ∞ := by
  simp [coe_onePointAnnulusCollapse]

/-- The collapse sends the closed ball `closedBall z b` of `E` into the closed ball
`closedBall z r`. -/
theorem mapsTo_onePointAnnulusCollapse_image_closedBall (ha' : 0 < a) (hab : a ≤ b) :
    MapsTo (onePointAnnulusCollapse z ha hr hb) ((↑) '' closedBall z b)
      ((↑) '' closedBall z r) := by
  rintro _ ⟨x, hx, rfl⟩
  rw [onePointAnnulusCollapse_coe]
  exact mem_image_of_mem _ (mapsTo_annulusCollapseMap_closedBall z ha' hr hab hx)

/-- The collapse sends the complement of the ball `ball z a` of `E`, `∞` included, into the
complement of the ball `ball z r`. -/
theorem mapsTo_onePointAnnulusCollapse_compl_image_ball (ha' : 0 < a) (hab : a ≤ b) :
    MapsTo (onePointAnnulusCollapse z ha hr hb) ((↑) '' ball z a)ᶜ ((↑) '' ball z r)ᶜ := by
  intro q hq
  induction q with
  | infty => simp
  | coe x =>
    rw [onePointAnnulusCollapse_coe, mem_compl_iff, coe_injective.mem_set_image]
    exact mapsTo_annulusCollapseMap_compl_ball z ha' hr hab fun hx ↦ hq (mem_image_of_mem _ hx)

/-- The collapse of an annulus onto a circle in `OnePoint E` is homotopic to the identity,
relative to `{∞}`, through the straight-line homotopy on `E`. -/
theorem homotopicRel_onePointAnnulusCollapse :
    (onePointAnnulusCollapse z ha hr hb).HomotopicRel (ContinuousMap.id _) {∞} := by
  set F : I × E → E := fun p ↦ p.2 + (p.1 : ℝ) • (annulusCollapseMap z a r b p.2 - p.2) with hFdef
  have hFc : Continuous F := by
    have := continuous_annulusCollapseMap z (a := a) hr hb
    fun_prop
  have hF : IsProperMap F := isProperMap_snd_of_compactSpace.of_dist_le hFc (C := r + b)
    fun p ↦ by
      rw [dist_comm, hFdef, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg p.1.property.1, ← dist_eq_norm]
      exact (mul_le_of_le_one_left dist_nonneg p.1.property.2).trans
        (dist_annulusCollapseMap_le z ha hr hb p.2)
  refine (OnePoint.homotopicRel_of_isProperMap hF ?_ ?_).symm
  · funext y
    induction y using OnePoint.rec <;> simp [hFdef]
  · simp [hFdef, coe_onePointAnnulusCollapse]

end SymplecticGeometry

end
