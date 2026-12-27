/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.DoubleDisc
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

Both are continuous because `w` takes the value `c` on the circle where the pieces meet. The disc
map is the doubled disc `SymplecticGeometry.doubledDisc` of `y ↦ w (z + r * y)` and the constant
`c` on the closed unit disc, and its value lemmas are those of the doubled disc. The outer map is
not of that form, since `w` composed with the inversion in the circle need not be continuous at
the centre of the disc, so it is glued directly.

The constancy hypothesis is `∀ y ∈ Metric.sphere z r, w y = c`; the outer map of a disc that is
disjoint from a second circle still satisfies it on that circle, with the same value. So the
maps can be formed again for a second disc after cutting along a first.

## Main definitions

* `SymplecticGeometry.sphereCutOuter`: the outer map.
* `SymplecticGeometry.sphereCutDisc`: the disc map.
* `SymplecticGeometry.sphereCutOuterFinset`: the outer map along the circles of a finite family
  of discs with pairwise disjoint closures: `c i` on the `i`-th open disc and `w` elsewhere.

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
* `SymplecticGeometry.sphereCutDisc_congr`: the disc map depends only on `w` on the closed disc.
* `SymplecticGeometry.sphereCutOuterFinset_insert`: adding a disc to the family cuts the outer
  map once more along its circle.
* `SymplecticGeometry.sphericalClass_eq_sphereCutOuterFinset_add_sum`: for a finite family of
  discs with pairwise disjoint closures, `[w] = [w_out] + ∑ i, [w_i]`. It follows from the case of
  one disc by induction on the family.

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

/-- The disc map of `w` along the circle `sphere z r`, on which `w` takes the value `c`: it is
`y ↦ w (z + r * y)` on the closed unit disc of `ℂ`, and `c` outside it and at `∞`. It is the
doubled disc (`SymplecticGeometry.doubledDisc`) of `y ↦ w (z + r * y)` and the constant `c` on the
closed unit disc. -/
def sphereCutDisc (w : C(OnePoint ℂ, X)) (z : ℂ) (r : ℝ) (c : X) (hr : 0 ≤ r)
    (h : ∀ y ∈ sphere z r, w y = c) : C(OnePoint ℂ, X) :=
  doubledDisc 0 one_pos (fun y => w ↑(z + r * y)) (fun _ => c)
    (w.continuous.comp (continuous_coe.comp (by fun_prop))).continuousOn continuousOn_const
    fun y hy => h _ <| by
      simp [Complex.norm_real, mem_sphere_zero_iff_norm.1 hy, abs_of_nonneg hr]

variable {hr : 0 ≤ r}

@[simp]
theorem sphereCutDisc_apply_coe_of_norm_le_one {y : ℂ} (hy : ‖y‖ ≤ 1) :
    sphereCutDisc w z r c hr h y = w ↑(z + r * y) := by
  rw [sphereCutDisc]
  exact doubledDisc_coe_of_mem_closedBall _ _ _ _ _ (mem_closedBall_zero_iff.2 hy)

/-- The disc map is `c` on and outside the unit circle. On the circle, `w` takes the value `c`
at `z + r * y`. -/
-- Not `@[simp]`: on the unit circle `sphereCutDisc_apply_coe_of_norm_le_one` applies too.
theorem sphereCutDisc_apply_coe_of_one_le_norm {y : ℂ} (hy : 1 ≤ ‖y‖) :
    sphereCutDisc w z r c hr h y = c := by
  rw [sphereCutDisc]
  exact doubledDisc_coe_of_notMem_ball _ _ _ _ _ fun hy' => (mem_ball_zero_iff.1 hy').not_ge hy

@[simp]
theorem sphereCutDisc_apply_coe_of_one_lt_norm {y : ℂ} (hy : 1 < ‖y‖) :
    sphereCutDisc w z r c hr h y = c :=
  sphereCutDisc_apply_coe_of_one_le_norm _ _ hy.le

@[simp]
theorem sphereCutDisc_apply_infty : sphereCutDisc w z r c hr h ∞ = c := by
  rw [sphereCutDisc]
  exact doubledDisc_infty _ _ _ _ _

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
    (mapsTo_onePointAnnulusCollapse_image_closedBall z _ _ _).mono_left
      (image_mono ball_subset_closedBall)
  have hsV : MapsTo s ((↑) '' closedBall z (r / 2))ᶜ ((↑) '' ball z r)ᶜ :=
    (mapsTo_onePointAnnulusCollapse_compl_image_ball z _ _ _ ha).mono_left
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

/-! ### A finite family of discs -/

/-- The disc map along `sphere z r` depends only on the values of `w` on the closed disc
`closedBall z r`. -/
theorem sphereCutDisc_congr {w' : C(OnePoint ℂ, X)} (h' : ∀ y ∈ sphere z r, w' y = c)
    (hw : ∀ y ∈ closedBall z r, w' y = w y) :
    sphereCutDisc w' z r c hr h' = sphereCutDisc w z r c hr h := by
  ext p
  induction p with
  | infty => simp
  | coe y =>
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · have : z + r * y ∈ closedBall z r := by
        simpa [dist_eq_norm, Complex.norm_real, abs_of_nonneg hr] using
          mul_le_of_le_one_right hr hy
      simp [hy, hw _ this]
    · simp [hy]

section Finset

variable {ι : Type*}

open scoped Classical in
/-- The function behind `sphereCutOuterFinset`: `c i` on the open disc `ball (z i) (r i)` for
`i ∈ s`, and `w` elsewhere. -/
private def sphereCutOuterFinsetFun (w : C(OnePoint ℂ, X)) (z : ι → ℂ) (r : ι → ℝ) (c : ι → X)
    (s : Finset ι) (p : OnePoint ℂ) : X :=
  if hp : ∃ i ∈ s, p ∈ ((↑) : ℂ → OnePoint ℂ) '' ball (z i) (r i) then c hp.choose else w p

variable {z : ι → ℂ} {r : ι → ℝ} {c : ι → X} {s : Finset ι}

private theorem sphereCutOuterFinsetFun_coe_of_mem_ball
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i)) {i : ι} (hi : i ∈ s)
    {y : ℂ} (hy : y ∈ ball (z i) (r i)) : sphereCutOuterFinsetFun w z r c s y = c i := by
  have hp : ∃ i ∈ s, (y : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' ball (z i) (r i) :=
    ⟨i, hi, mem_image_of_mem _ hy⟩
  rw [sphereCutOuterFinsetFun, dite_eq_left hp]
  obtain ⟨hi', y', hy', hyy'⟩ := hp.choose_spec
  rw [coe_injective hyy'] at hy'
  rw [hd.elim hi' hi (not_disjoint_iff.2 ⟨y, ball_subset_closedBall hy',
    ball_subset_closedBall hy⟩)]

private theorem sphereCutOuterFinsetFun_coe_of_notMem_ball {y : ℂ}
    (hy : ∀ i ∈ s, y ∉ ball (z i) (r i)) : sphereCutOuterFinsetFun w z r c s y = w y := by
  rw [sphereCutOuterFinsetFun, dite_eq_right]
  rintro ⟨i, hi, y', hy', hyy'⟩
  exact hy i hi (coe_injective hyy' ▸ hy')

private theorem sphereCutOuterFinsetFun_infty : sphereCutOuterFinsetFun w z r c s ∞ = w ∞ := by
  rw [sphereCutOuterFinsetFun, dite_eq_right]
  rintro ⟨i, -, y, -, hy⟩
  exact coe_ne_infty y hy

private theorem sphereCutOuterFinsetFun_coe_of_mem_closedBall [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hd : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i))
    {y : ℂ} (hy : y ∈ closedBall (z j) (r j)) : sphereCutOuterFinsetFun w z r c s y = w y :=
  sphereCutOuterFinsetFun_coe_of_notMem_ball w fun i hi hyi =>
    (hd (by simp [hi]) (by simp) (ne_of_mem_of_not_mem hi hj)).notMem_of_mem_right hy
      (ball_subset_closedBall hyi)

/-- Adding the disc `j` to `s` cuts the outer function along `sphere (z j) (r j)` once more. -/
private theorem sphereCutOuterFinsetFun_insert [DecidableEq ι] {j : ι}
    (hd : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i))
    (g : C(OnePoint ℂ, X)) (hg : ⇑g = sphereCutOuterFinsetFun w z r c s)
    (hg' : ∀ y ∈ sphere (z j) (r j), g y = c j) :
    sphereCutOuterFinsetFun w z r c (insert j s) = sphereCutOuter g (z j) (r j) (c j) hg' := by
  have hds := hd.subset (Finset.coe_subset.2 (Finset.subset_insert j s))
  ext p
  induction p with
  | infty => rw [sphereCutOuter_apply_infty, hg, sphereCutOuterFinsetFun_infty,
      sphereCutOuterFinsetFun_infty]
  | coe y =>
    by_cases hyj : y ∈ ball (z j) (r j)
    · rw [sphereCutOuter_apply_coe_of_mem_ball _ _ hyj,
        sphereCutOuterFinsetFun_coe_of_mem_ball w hd (by simp) hyj]
    rw [sphereCutOuter_apply_coe_of_notMem_ball _ _ hyj, hg]
    by_cases hys : ∃ i ∈ s, y ∈ ball (z i) (r i)
    · obtain ⟨i, hi, hyi⟩ := hys
      rw [sphereCutOuterFinsetFun_coe_of_mem_ball w hd (by simp [hi]) hyi,
        sphereCutOuterFinsetFun_coe_of_mem_ball w hds hi hyi]
    · push Not at hys
      rw [sphereCutOuterFinsetFun_coe_of_notMem_ball w hys,
        sphereCutOuterFinsetFun_coe_of_notMem_ball w
          (Finset.forall_mem_insert _ _ _ |>.2 ⟨hyj, hys⟩)]

private theorem continuous_sphereCutOuterFinsetFun (h : ∀ i, ∀ y ∈ sphere (z i) (r i), w y = c i)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i)) :
    Continuous (sphereCutOuterFinsetFun w z r c s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert w.continuous using 1
    ext p
    rw [sphereCutOuterFinsetFun, dite_eq_right (by simp)]
  | insert j s hj ih =>
    let g : C(OnePoint ℂ, X) := ⟨_, ih (hd.subset (by simp))⟩
    have hg' : ∀ y ∈ sphere (z j) (r j), g y = c j := fun y hy => by
      rw [ContinuousMap.coe_mk, sphereCutOuterFinsetFun_coe_of_mem_closedBall w hj hd
        (sphere_subset_closedBall hy), h j y hy]
    rw [sphereCutOuterFinsetFun_insert w hd g rfl hg']
    exact (sphereCutOuter g (z j) (r j) (c j) hg').continuous

/-- The outer map of `w` along the circles `sphere (z i) (r i)`, `i ∈ s`, whose closed discs are
pairwise disjoint and on each of which `w` takes the value `c i`: it is `c i` on the open disc
`ball (z i) (r i)` for `i ∈ s`, and `w` off these discs (in particular at `∞`). -/
def sphereCutOuterFinset (w : C(OnePoint ℂ, X)) (z : ι → ℂ) (r : ι → ℝ) (c : ι → X)
    (s : Finset ι) (h : ∀ i, ∀ y ∈ sphere (z i) (r i), w y = c i)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i)) : C(OnePoint ℂ, X) where
  toFun := sphereCutOuterFinsetFun w z r c s
  continuous_toFun := continuous_sphereCutOuterFinsetFun w h hd

variable (h : ∀ i, ∀ y ∈ sphere (z i) (r i), w y = c i)
  (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i))

private theorem coe_sphereCutOuterFinset :
    ⇑(sphereCutOuterFinset w z r c s h hd) = sphereCutOuterFinsetFun w z r c s :=
  (rfl)

theorem sphereCutOuterFinset_apply_coe_of_mem_ball {i : ι} (hi : i ∈ s) {y : ℂ}
    (hy : y ∈ ball (z i) (r i)) : sphereCutOuterFinset w z r c s h hd y = c i := by
  rw [coe_sphereCutOuterFinset, sphereCutOuterFinsetFun_coe_of_mem_ball w hd hi hy]

theorem sphereCutOuterFinset_apply_coe_of_notMem_ball {y : ℂ}
    (hy : ∀ i ∈ s, y ∉ ball (z i) (r i)) : sphereCutOuterFinset w z r c s h hd y = w y := by
  rw [coe_sphereCutOuterFinset, sphereCutOuterFinsetFun_coe_of_notMem_ball w hy]

@[simp]
theorem sphereCutOuterFinset_apply_infty : sphereCutOuterFinset w z r c s h hd ∞ = w ∞ := by
  rw [coe_sphereCutOuterFinset, sphereCutOuterFinsetFun_infty w]

@[simp]
theorem sphereCutOuterFinset_empty (hd : ((∅ : Finset ι) : Set ι).PairwiseDisjoint
    fun i => closedBall (z i) (r i)) : sphereCutOuterFinset w z r c ∅ h hd = w := by
  ext p
  induction p with
  | infty => simp
  | coe y => exact sphereCutOuterFinset_apply_coe_of_notMem_ball w h hd (by simp)

/-- If the closed discs of `insert j s`, `j ∉ s`, are pairwise disjoint, the outer map along the
circles of `s` is `w` on the closed disc `closedBall (z j) (r j)`. -/
theorem sphereCutOuterFinset_apply_coe_of_mem_closedBall [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hd' : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i))
    {y : ℂ} (hy : y ∈ closedBall (z j) (r j)) : sphereCutOuterFinset w z r c s h hd y = w y := by
  rw [coe_sphereCutOuterFinset, sphereCutOuterFinsetFun_coe_of_mem_closedBall w hj hd' hy]

/-- If the closed discs of `insert j s`, `j ∉ s`, are pairwise disjoint, the outer map along the
circles of `s` takes the value `c j` on `sphere (z j) (r j)`, as `w` does. -/
theorem sphereCutOuterFinset_apply_coe_of_mem_sphere [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hd' : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i)) :
    ∀ y ∈ sphere (z j) (r j), sphereCutOuterFinset w z r c s h hd y = c j := fun y hy => by
  rw [sphereCutOuterFinset_apply_coe_of_mem_closedBall w h hd hj hd'
    (sphere_subset_closedBall hy), h j y hy]

/-- Adding a disc `j ∉ s` to the family cuts the outer map once more, along
`sphere (z j) (r j)`. -/
theorem sphereCutOuterFinset_insert [DecidableEq ι] {j : ι} (hj : j ∉ s)
    (hd' : ((insert j s : Finset ι) : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i)) :
    sphereCutOuterFinset w z r c (insert j s) h hd' =
      sphereCutOuter (sphereCutOuterFinset w z r c s h hd) (z j) (r j) (c j)
        (sphereCutOuterFinset_apply_coe_of_mem_sphere w h hd hj hd') :=
  DFunLike.coe_injective <| by
    rw [coe_sphereCutOuterFinset,
      sphereCutOuterFinsetFun_insert w hd' _ (coe_sphereCutOuterFinset w h hd) _]

/-- **Additivity of the spherical class under cuts along finitely many circles.** Let the closed
discs `closedBall (z i) (r i)`, `i ∈ s`, with `r i ≥ 0`, be pairwise disjoint, and let `w` take
the value `c i` on each circle `sphere (z i) (r i)`. Then the spherical class of `w` is the sum of
that of the outer map and of those of the disc maps: `[w] = [w_out] + ∑ i ∈ s, [w_i]`. For a
`Fintype` family, take `s = Finset.univ`. -/
theorem sphericalClass_eq_sphereCutOuterFinset_add_sum {X : Type} [TopologicalSpace X]
    (w : C(OnePoint ℂ, X)) {z : ι → ℂ} {r : ι → ℝ} {c : ι → X} (s : Finset ι)
    (h : ∀ i, ∀ y ∈ sphere (z i) (r i), w y = c i) (hr : ∀ i, 0 ≤ r i)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i)) :
    sphericalClass w = sphericalClass (sphereCutOuterFinset w z r c s h hd) +
      ∑ i ∈ s, sphericalClass (sphereCutDisc w (z i) (r i) (c i) (hr i) (h i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hds := hd.subset (Finset.coe_subset.2 (Finset.subset_insert j s))
    have hj' := sphereCutOuterFinset_apply_coe_of_mem_sphere w h hds hj hd
    rw [ih hds, sphericalClass_eq_sphereCutOuter_add_sphereCutDisc _ hj' (hr j),
      sphereCutOuterFinset_insert w h hds hj hd, Finset.sum_insert hj,
      sphereCutDisc_congr w (h j) hj' fun y hy =>
        sphereCutOuterFinset_apply_coe_of_mem_closedBall w h hds hj hd hy, add_assoc]

end Finset

end SymplecticGeometry

end
