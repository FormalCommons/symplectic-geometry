/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
import SymplecticGeometry.AlgebraicTopology.Singular.EqOnCover
import SymplecticGeometry.Topology.Compactification.OnePoint.Affine
import SymplecticGeometry.Topology.Compactification.OnePoint.AnnulusCollapse
import SymplecticGeometry.Topology.Compactification.OnePoint.Basic

/-!
# Cutting a sphere along a circle on which it is constant

Let `w : C(OnePoint ℂ, X)` be a map from the Riemann sphere that is constant, with value `c`, on
the circle `Metric.sphere z r`. Cutting the sphere along that circle gives two spheres:

* the *outer map* `SymplecticGeometry.sphereCutOuter w z r c h`, which is `w` off the open disc
  `Metric.ball z r` and `c` on it;
* the *disc map* `SymplecticGeometry.sphereCutDisc w z r c hr h`, which reads `w` on the closed
  disc `Metric.closedBall z r` through the affine map `y ↦ z + r * y` from the closed unit disc,
  and is `c` outside the unit disc and at `∞`.

Both are continuous because `w` takes the value `c` on the circle where the pieces meet. The
constancy hypothesis is `∀ y ∈ Metric.sphere z r, w y = c`; the outer map of a disc that is
disjoint from a second circle still satisfies it on that circle, with the same value. So the
maps can be formed again for a second disc after cutting along a first.

## Main definitions

* `SymplecticGeometry.sphereCutOuter`: the outer map.
* `SymplecticGeometry.sphereCutDisc`: the disc map.

## Main results

* The value lemmas: `SymplecticGeometry.sphereCutOuter_apply_coe_of_mem_ball`,
  `SymplecticGeometry.sphereCutOuter_apply_coe_of_mem_closedBall`,
  `SymplecticGeometry.sphereCutOuter_apply_coe_of_notMem_ball`,
  `SymplecticGeometry.sphereCutOuter_apply_infty`,
  `SymplecticGeometry.sphereCutDisc_apply_coe_of_norm_le_one`,
  `SymplecticGeometry.sphereCutDisc_apply_coe_of_one_lt_norm`,
  `SymplecticGeometry.sphereCutDisc_apply_coe_of_one_le_norm`,
  `SymplecticGeometry.sphereCutDisc_apply_infty`.
* `SymplecticGeometry.sphereCutDisc_apply_coe_div`: the disc map read through
  `y ↦ (y - z) / r` is `w` on `Metric.closedBall z r` and `c` elsewhere.
* For two discs with disjoint closures:
  `SymplecticGeometry.sphereCutOuter_apply_coe_of_mem_sphere` (the outer map of one disc is still
  constant on the other circle), `SymplecticGeometry.sphereCutOuter_comm` (the outer maps of the
  two discs commute) and `SymplecticGeometry.sphereCutDisc_sphereCutOuter` (cutting along the
  first disc does not change the disc map of the second).
* `SymplecticGeometry.sphericalClass_add_eq_of_eqOn_swap`: if the Riemann sphere is covered by
  open sets `U` and `V`, and maps `f₁ f₂ g₁ g₂` satisfy `f₁ = g₁`, `f₂ = g₂` on `U` and
  `f₁ = g₂`, `f₂ = g₁` on `V`, then `[f₁] + [f₂] = [g₁] + [g₂]` for the spherical classes.
* `SymplecticGeometry.sphericalClass_eq_sphereCutOuter_add_sphereCutDisc`: the spherical class
  of `w` is the sum of those of the outer map and the disc map.

## The additivity of the spherical class

Let `s` be the self-map of the sphere that collapses the closed annulus
`r / 2 ≤ ‖x - z‖ ≤ 2 * r` onto the circle (`SymplecticGeometry.onePointAnnulusCollapse`), and
let `w_in` be the disc map read back through `y ↦ (y - z) / r`, which is `w` on the closed disc
and `c` off it. On `U = ball z (2 * r)` the maps `w ∘ s` and `w_in ∘ s` agree, and
`w_out ∘ s = c`; on the complement `V` of `closedBall z (r / 2)`, with `∞`, `w ∘ s = w_out ∘ s`
and `w_in ∘ s = c`. So the maps `w ∘ s`, `c`, `w_in ∘ s`, `w_out ∘ s` agree crosswise on the
open cover `U ∪ V`, and `ContinuousMap.homologyMap_add_eq_of_eqOn_swap`, a form of the
Mayer–Vietoris argument with small chains, gives `[w ∘ s] = [w_in ∘ s] + [w_out ∘ s]`. Both `s`
and the affine map are homotopic to the identity, so they leave the classes unchanged
(`SymplecticGeometry.sphericalClass_eq_of_homotopic`); in particular no orientation sign enters.
The case `r = 0` is trivial: the outer map is then `w` and the disc map is constant.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (Proposition 2.21, small chains)
  and Section 4.2 (the Hurewicz map).
-/

public section

noncomputable section

open Metric OnePoint Set

namespace SymplecticGeometry

variable {X : Type*} [TopologicalSpace X]

open scoped Classical in
/-- The outer map of `w` along the circle `sphere z r`, on which `w` takes the value `c`: it is
`w` off the open disc `ball z r` (in particular at `∞`) and the constant `c` on that disc. -/
def sphereCutOuter (w : C(OnePoint ℂ, X)) (z : ℂ) (r : ℝ) (c : X)
    (h : ∀ y ∈ sphere z r, w y = c) : C(OnePoint ℂ, X) where
  toFun p := if p ∈ ((↑) : ℂ → OnePoint ℂ) '' ball z r then c else w p
  continuous_toFun := by
    refine continuous_if (fun p hp => ?_) continuousOn_const w.continuous.continuousOn
    obtain ⟨y, hy, rfl⟩ := (frontier_image_coe isBounded_ball.isCompact_closure).subset hp
    exact (h y (frontier_ball_subset_sphere hy)).symm

variable (w : C(OnePoint ℂ, X)) {z : ℂ} {r : ℝ} {c : X} (h : ∀ y ∈ sphere z r, w y = c)

open scoped Classical in
theorem sphereCutOuter_apply (p : OnePoint ℂ) :
    sphereCutOuter w z r c h p =
      if p ∈ ((↑) : ℂ → OnePoint ℂ) '' ball z r then c else w p :=
  (rfl)

@[simp]
theorem sphereCutOuter_apply_coe_of_mem_ball {y : ℂ} (hy : y ∈ ball z r) :
    sphereCutOuter w z r c h y = c := by
  rw [sphereCutOuter_apply, ite_eq_left (mem_image_of_mem _ hy)]

@[simp]
theorem sphereCutOuter_apply_coe_of_notMem_ball {y : ℂ} (hy : y ∉ ball z r) :
    sphereCutOuter w z r c h y = w y := by
  rw [sphereCutOuter_apply, ite_eq_right]
  rintro ⟨x, hx, hxy⟩
  exact hy (coe_injective hxy ▸ hx)

@[simp]
theorem sphereCutOuter_apply_infty : sphereCutOuter w z r c h ∞ = w ∞ := by
  rw [sphereCutOuter_apply, ite_eq_right]
  rintro ⟨x, -, hx⟩
  exact coe_ne_infty x hx

/-- The outer map is `c` on the closed disc `closedBall z r`: on its boundary circle, `w` takes the
value `c`. -/
-- Not `@[simp]`: on the circle `sphereCutOuter_apply_coe_of_notMem_ball` applies too.
theorem sphereCutOuter_apply_coe_of_mem_closedBall {y : ℂ} (hy : y ∈ closedBall z r) :
    sphereCutOuter w z r c h y = c := by
  rcases (mem_closedBall.1 hy).lt_or_eq with hy' | hy'
  · exact sphereCutOuter_apply_coe_of_mem_ball w h hy'
  · rw [sphereCutOuter_apply_coe_of_notMem_ball w h (by simp [hy'])]
    exact h y hy'

open scoped Classical in
/-- The disc map of `w` along the circle `sphere z r`, on which `w` takes the value `c`: it is
`y ↦ w (z + r * y)` on the closed unit disc of `ℂ`, and `c` outside it and at `∞`. -/
def sphereCutDisc (w : C(OnePoint ℂ, X)) (z : ℂ) (r : ℝ) (c : X) (hr : 0 ≤ r)
    (h : ∀ y ∈ sphere z r, w y = c) : C(OnePoint ℂ, X) where
  toFun p := if p ∈ ((↑) : ℂ → OnePoint ℂ) '' ball 0 1
    then p.elim c (fun y => w ↑(z + r * y)) else c
  continuous_toFun := by
    refine continuous_if (fun p hp => ?_) ?_ continuousOn_const
    · obtain ⟨y, hy, rfl⟩ := (frontier_image_coe isBounded_ball.isCompact_closure).subset hp
      refine h _ ?_
      have := mem_sphere_zero_iff_norm.1 (frontier_ball_subset_sphere hy)
      simp [Complex.norm_real, this, abs_of_nonneg hr]
    · refine ContinuousOn.mono (s := range ((↑) : ℂ → OnePoint ℂ)) ?_ <|
        (closure_minimal (image_mono ball_subset_closedBall)
          (isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall 0 1⟩)).trans
          (image_subset_range _ _)
      rintro _ ⟨y, rfl⟩
      refine (continuousAt_coe.2 ?_).continuousWithinAt
      exact (by fun_prop : Continuous fun y : ℂ => w ↑(z + r * y)).continuousAt

variable {hr : 0 ≤ r}

open scoped Classical in
theorem sphereCutDisc_apply (p : OnePoint ℂ) :
    sphereCutDisc w z r c hr h p =
      if p ∈ ((↑) : ℂ → OnePoint ℂ) '' ball 0 1 then p.elim c (fun y => w ↑(z + r * y))
      else c :=
  (rfl)

@[simp]
theorem sphereCutDisc_apply_coe_of_norm_le_one {y : ℂ} (hy : ‖y‖ ≤ 1) :
    sphereCutDisc w z r c hr h y = w ↑(z + r * y) := by
  rw [sphereCutDisc_apply]
  rcases hy.lt_or_eq with hy | hy
  · rw [ite_eq_left (mem_image_of_mem _ (mem_ball_zero_iff.2 hy))]
    exact elim_some _ _ _
  · rw [ite_eq_right]
    · refine (h _ ?_).symm
      simp [Complex.norm_real, hy, abs_of_nonneg hr]
    · rintro ⟨x, hx, hxy⟩
      rw [coe_injective hxy, mem_ball_zero_iff] at hx
      exact hx.ne hy

@[simp]
theorem sphereCutDisc_apply_coe_of_one_lt_norm {y : ℂ} (hy : 1 < ‖y‖) :
    sphereCutDisc w z r c hr h y = c := by
  rw [sphereCutDisc_apply, ite_eq_right]
  rintro ⟨x, hx, hxy⟩
  rw [coe_injective hxy, mem_ball_zero_iff] at hx
  exact hx.not_gt hy

/-- The disc map is `c` on and outside the unit circle. On the circle, `w` takes the value `c`
at `z + r * y`. -/
-- Not `@[simp]`: on the unit circle `sphereCutDisc_apply_coe_of_norm_le_one` applies too.
theorem sphereCutDisc_apply_coe_of_one_le_norm {y : ℂ} (hy : 1 ≤ ‖y‖) :
    sphereCutDisc w z r c hr h y = c := by
  rcases hy.lt_or_eq with hy | hy
  · exact sphereCutDisc_apply_coe_of_one_lt_norm _ _ hy
  · rw [sphereCutDisc_apply_coe_of_norm_le_one _ _ hy.ge]
    refine h _ ?_
    simp [Complex.norm_real, ← hy, abs_of_nonneg hr]

@[simp]
theorem sphereCutDisc_apply_infty : sphereCutDisc w z r c hr h ∞ = c := by
  rw [sphereCutDisc_apply]
  split_ifs <;> simp

open scoped Classical in
/-- The disc map read through the affine map `y ↦ (y - z) / r` is `w` on the closed disc
`closedBall z r` and `c` elsewhere. -/
theorem sphereCutDisc_apply_coe_div (hr' : 0 < r) (y : ℂ) :
    sphereCutDisc w z r c hr h ↑((y - z) / r) = if y ∈ closedBall z r then w y else c := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr'.ne'
  have hnorm : ‖(y - z) / r‖ = dist y z / r := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr, dist_eq_norm]
  split_ifs with hy
  · rw [sphereCutDisc_apply_coe_of_norm_le_one _ _ (by
      rw [hnorm, div_le_one hr']; exact mem_closedBall.1 hy), mul_div_cancel₀ _ hr0,
      add_sub_cancel]
  · refine sphereCutDisc_apply_coe_of_one_le_norm _ _ ?_
    rw [hnorm, le_div_iff₀ hr', one_mul]
    exact (not_le.1 (mt mem_closedBall.2 hy)).le

/-! ### Two discs -/

variable {z' : ℂ} {r' : ℝ} {c' : X}

/-- If the circle `sphere z' r'` does not meet the open disc `ball z r`, the outer map of `w`
along `sphere z r` takes the value `c'` on `sphere z' r'`, as `w` does. -/
theorem sphereCutOuter_apply_coe_of_mem_sphere (h' : ∀ y ∈ sphere z' r', w y = c')
    (hd : Disjoint (ball z r) (sphere z' r')) :
    ∀ y ∈ sphere z' r', sphereCutOuter w z r c h y = c' := fun y hy => by
  rw [sphereCutOuter_apply_coe_of_notMem_ball _ _ (hd.notMem_of_mem_right hy), h' y hy]

/-- For two discs with disjoint closures, the outer maps along their circles commute. -/
theorem sphereCutOuter_comm (h' : ∀ y ∈ sphere z' r', w y = c')
    (hd : Disjoint (closedBall z r) (closedBall z' r')) :
    sphereCutOuter (sphereCutOuter w z r c h) z' r' c'
        (sphereCutOuter_apply_coe_of_mem_sphere w h h'
          (hd.mono ball_subset_closedBall sphere_subset_closedBall)) =
      sphereCutOuter (sphereCutOuter w z' r' c' h') z r c
        (sphereCutOuter_apply_coe_of_mem_sphere w h' h
          (hd.symm.mono ball_subset_closedBall sphere_subset_closedBall)) := by
  have hb := hd.mono (ball_subset_closedBall (x := z)) (ball_subset_closedBall (x := z'))
  ext p
  induction p with
  | infty => simp
  | coe y =>
    by_cases hy : y ∈ ball z r
    · simp [hy, hb.notMem_of_mem_left hy]
    · by_cases hy' : y ∈ ball z' r' <;> simp [hy, hy']

/-- If the closed disc `closedBall z' r'` does not meet the open disc `ball z r`, cutting along
`sphere z r` first does not change the disc map along `sphere z' r'`. -/
theorem sphereCutDisc_sphereCutOuter {hr' : 0 ≤ r'} (h' : ∀ y ∈ sphere z' r', w y = c')
    (hd : Disjoint (ball z r) (closedBall z' r')) :
    sphereCutDisc (sphereCutOuter w z r c h) z' r' c' hr'
        (sphereCutOuter_apply_coe_of_mem_sphere w h h' (hd.mono_right sphere_subset_closedBall)) =
      sphereCutDisc w z' r' c' hr' h' := by
  ext p
  induction p with
  | infty => simp
  | coe y =>
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · have : z' + r' * y ∉ ball z r := hd.notMem_of_mem_right <| by
        simpa [dist_eq_norm, Complex.norm_real, abs_of_nonneg hr'] using
          mul_le_of_le_one_right hr' hy
      simp [hy, this]
    · simp [hy]

/-! ### The spherical class of a sphere cut along a circle -/

/-- **Spherical classes of maps that agree crosswise on an open cover.** Let the Riemann sphere be
the union of open sets `U` and `V`, and let `f₁ f₂ g₁ g₂ : C(OnePoint ℂ, X)` satisfy `f₁ = g₁`,
`f₂ = g₂` on `U` and `f₁ = g₂`, `f₂ = g₁` on `V`. Then the spherical classes satisfy
`[f₁] + [f₂] = [g₁] + [g₂]`. -/
theorem sphericalClass_add_eq_of_eqOn_swap {X : Type} [TopologicalSpace X] {U V : Set (OnePoint ℂ)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ) {f₁ f₂ g₁ g₂ : C(OnePoint ℂ, X)}
    (h₁U : EqOn f₁ g₁ U) (h₂U : EqOn f₂ g₂ U) (h₁V : EqOn f₁ g₂ V) (h₂V : EqOn f₂ g₁ V) :
    sphericalClass f₁ + sphericalClass f₂ = sphericalClass g₁ + sphericalClass g₂ := by
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))
  have H : F.map (TopCat.ofHom f₁) + F.map (TopCat.ofHom f₂) =
      F.map (TopCat.ofHom g₁) + F.map (TopCat.ofHom g₂) := by
    simp only [F, TauCeti.singularHomologyFunctor_obj_map]
    exact ContinuousMap.homologyMap_add_eq_of_eqOn_swap _ hU hV hUV h₁U h₂U h₁V h₂V 2
  ext1
  simp only [AddSubgroup.coe_add, coe_sphericalClass_eq_mapFundamentalClass, ← map_add,
    TauCeti.HomologicalOrientation.mapFundamentalClass_def]
  congr 1
  -- The fundamental class is typed in `SSet.homology`, which `LinearMap.add_apply` does not see
  -- through, so the sum of the two maps is applied by `exact`.
  exact congrArg (fun φ ↦ φ.hom
    ((TauCeti.complexHomologicalOrientation (OnePoint ℂ)).fundamentalClass
      Complex.finrank_real_complex)) H

/-- The case `r > 0` of `sphericalClass_eq_sphereCutOuter_add_sphereCutDisc`. -/
private theorem sphericalClass_eq_sphereCutOuter_add_sphereCutDisc_of_pos {X : Type}
    [TopologicalSpace X] (w : C(OnePoint ℂ, X)) {z : ℂ} {r : ℝ} {c : X}
    (h : ∀ y ∈ sphere z r, w y = c) (hr : 0 < r) :
    sphericalClass w =
      sphericalClass (sphereCutOuter w z r c h) +
        sphericalClass (sphereCutDisc w z r c hr.le h) := by
  classical
  set wOut := sphereCutOuter w z r c h
  set wDisc := sphereCutDisc w z r c hr.le h
  -- `wIn` is the disc map read back on `closedBall z r`: `w` there and `c` elsewhere
  set wIn := wDisc.comp (onePointAffineHomeomorph z hr.ne').symm.toContinuousMap
  have hIn : ∀ y : ℂ, wIn y = if y ∈ closedBall z r then w y else c := fun y => by
    have : (r⁻¹ • (y - z) : ℂ) = (y - z) / r := by
      rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    simp only [wIn, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      onePointAffineHomeomorph_symm_coe, this]
    exact sphereCutDisc_apply_coe_div w h hr y
  have hwIn : sphericalClass wIn = sphericalClass wDisc := by
    simpa using sphericalClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl wDisc).comp
      (homotopicRel_onePointAffineHomeomorph_symm z hr).homotopic)
  -- the values of `wOut` and `wIn` on the closed disc and off the open disc
  have hD : ∀ q ∈ ((↑) : ℂ → OnePoint ℂ) '' closedBall z r, wOut q = c ∧ wIn q = w q := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨sphereCutOuter_apply_coe_of_mem_closedBall w h hy, by rw [hIn, ite_eq_left hy]⟩
  have hDc : ∀ q ∉ ((↑) : ℂ → OnePoint ℂ) '' ball z r, wOut q = w q ∧ wIn q = c := by
    intro q hq
    induction q with
    | infty => exact ⟨sphereCutOuter_apply_infty w h, by simp [wIn, wDisc]⟩
    | coe y =>
      rw [coe_injective.mem_set_image] at hq
      refine ⟨sphereCutOuter_apply_coe_of_notMem_ball w h hq, ?_⟩
      rw [hIn]
      split_ifs with hy
      · exact h y (mem_sphere.2 (le_antisymm (mem_closedBall.1 hy) (not_lt.1 hq)))
      · rfl
  -- `s` collapses the annulus `r / 2 ≤ ‖x - z‖ ≤ 2 * r` onto `sphere z r`, and is homotopic to
  -- the identity
  have ha : 0 < r / 2 := half_pos hr
  have hab : r / 2 ≤ 2 * r := by linarith
  set s := onePointAnnulusCollapse z ha.le hr.le (ha.le.trans hab)
  have hcomp : ∀ v : C(OnePoint ℂ, X), sphericalClass (v.comp s) = sphericalClass v := fun v => by
    simpa using sphericalClass_eq_of_homotopic ((ContinuousMap.Homotopic.refl v).comp
      (homotopicRel_onePointAnnulusCollapse ..).homotopic)
  have hsU : MapsTo s ((↑) '' ball z (2 * r)) ((↑) '' closedBall z r) :=
    (mapsTo_onePointAnnulusCollapse_image_closedBall z _ _ _ ha hab).mono_left
      (image_mono ball_subset_closedBall)
  have hsV : MapsTo s ((↑) '' closedBall z (r / 2))ᶜ ((↑) '' ball z r)ᶜ :=
    (mapsTo_onePointAnnulusCollapse_compl_image_ball z _ _ _ ha hab).mono_left
      (compl_subset_compl.2 (image_mono ball_subset_closedBall))
  -- On `U = ball z (2 * r)`, `w ∘ s = wIn ∘ s` and `c = wOut ∘ s`; on the complement `V` of
  -- `closedBall z (r / 2)`, `w ∘ s = wOut ∘ s` and `c = wIn ∘ s`.
  have key := sphericalClass_add_eq_of_eqOn_swap (U := (↑) '' ball z (2 * r))
    (V := ((↑) '' closedBall z (r / 2))ᶜ) (isOpen_image_coe.2 isOpen_ball)
    (isClosed_image_coe.2 ⟨isClosed_closedBall, isCompact_closedBall _ _⟩).isOpen_compl
    ?_ (f₁ := w.comp s) (f₂ := ContinuousMap.const _ c) (g₁ := wIn.comp s) (g₂ := wOut.comp s)
    (fun q hq => (hD _ (hsU hq)).2.symm) (fun q hq => (hD _ (hsU hq)).1.symm)
    (fun q hq => (hDc _ (hsV hq)).1.symm) (fun q hq => (hDc _ (hsV hq)).2.symm)
  · rw [sphericalClass_const, add_zero, hcomp, hcomp, hcomp, hwIn] at key
    exact key.trans (add_comm _ _)
  · refine eq_univ_of_forall fun q => or_iff_not_imp_right.2 fun hq => ?_
    obtain ⟨y, hy, rfl⟩ := not_not.1 hq
    exact ⟨y, closedBall_subset_ball (by linarith) hy, rfl⟩

/-- **Additivity of the spherical class under a cut along a circle.** If `w` takes the value `c`
on the circle `sphere z r`, `r ≥ 0`, its spherical class is the sum of those of the outer map and
of the disc map: `[w] = [w_out] + [w_disc]`. For `r = 0` the outer map is `w` and the disc map is
constant. -/
theorem sphericalClass_eq_sphereCutOuter_add_sphereCutDisc {X : Type} [TopologicalSpace X]
    (w : C(OnePoint ℂ, X)) {z : ℂ} {r : ℝ} {c : X} (h : ∀ y ∈ sphere z r, w y = c) (hr : 0 ≤ r) :
    sphericalClass w =
      sphericalClass (sphereCutOuter w z r c h) + sphericalClass (sphereCutDisc w z r c hr h) := by
  rcases hr.eq_or_lt with rfl | hr'
  · have hOut : sphereCutOuter w z 0 c h = w := by
      ext q
      induction q with
      | infty => simp
      | coe y => simp
    have hDisc : sphereCutDisc w z 0 c hr h = ContinuousMap.const _ c := by
      ext q
      induction q with
      | infty => simp
      | coe y =>
        rcases le_or_gt ‖y‖ 1 with hy | hy
        · simpa [hy] using h z (by simp)
        · simp [hy]
    rw [hOut, hDisc, sphericalClass_const, add_zero]
  · exact sphericalClass_eq_sphereCutOuter_add_sphereCutDisc_of_pos w h hr'

end SymplecticGeometry

end
