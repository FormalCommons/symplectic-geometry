/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
public import SymplecticGeometry.Topology.Compactification.OnePoint.Affine
import SymplecticGeometry.Analysis.SpecialFunctions.BarTent

/-!
# Pinching and cutting spheres under affine rescalings

Let `A = SymplecticGeometry.onePointAffineHomeomorph a hκ.ne'` be the extension to `OnePoint E` of
the affine map `y ↦ a + κ • y`, for `κ > 0`. It multiplies distances by `κ`, so it carries the
annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂` onto the annulus `κ * ρ₁ ≤ ‖y - (a + κ • z)‖ ≤ κ * ρ₂`, and the tent
function of the first annulus is that of the second read through `A`
(`SymplecticGeometry.annulusBump_apply_coe_add_smul`, from the homogeneity of Tau Ceti's tent
function, `TauCeti.barTent_smul`). So pinching and cutting a sphere commute with `A`:

* `SymplecticGeometry.spherePinch_comp_onePointAffineHomeomorph`: pinching `w ∘ A` on an annulus
  is pinching `w` on its image, then composing with `A`;
* `SymplecticGeometry.sphereCutDisc_comp_onePointAffineHomeomorph`: on the Riemann sphere, the
  disc map of `w ∘ A` along `sphere z r` is the disc map of `w` along
  `sphere (a + κ * z) (κ * r)`.

The disc map `SymplecticGeometry.sphereCutDisc w z r c hr h` reads `w` on `closedBall z r`
through `y ↦ z + r * y`. A sphere pinched on an annulus inside the open disc `ball z r` therefore
has as disc map the disc map of `w`, pinched on the annulus read in these coordinates, with centre
`(z' - z) / r` and radii `ρ₁ / r`, `ρ₂ / r`
(`SymplecticGeometry.sphereCutDisc_spherePinch`). By `SymplecticGeometry.sphericalClass_spherePinch`
its spherical class is that of the disc map of `w`
(`SymplecticGeometry.sphericalClass_sphereCutDisc_spherePinch`).

The disc map along a circle inside `closedBall z ρ₂` of `w` pinched on the annulus
`ρ₁ ≤ ‖y - z‖ ≤ ρ₂` depends only on `w` on that closed ball
(`SymplecticGeometry.sphereCutDisc_spherePinch_congr`), and when `w` is pinched on several
annuli with disjoint closed balls, its disc map along a circle inside the closed ball of one of
them is that of `w` pinched on that annulus alone
(`SymplecticGeometry.sphereCutDisc_spherePinchFinset`).

## Main results

* `SymplecticGeometry.annulusBump_apply_coe_add_smul`
* `SymplecticGeometry.spherePinch_comp_onePointAffineHomeomorph`
* `SymplecticGeometry.sphereCutDisc_comp_onePointAffineHomeomorph`
* `SymplecticGeometry.sphereCutDisc_spherePinch`
* `SymplecticGeometry.sphericalClass_sphereCutDisc_spherePinch`
* `SymplecticGeometry.sphereCutDisc_spherePinch_congr`
* `SymplecticGeometry.sphereCutDisc_spherePinchFinset`

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 4.2 (the Hurewicz map).
-/

public section

open Metric OnePoint Set unitInterval

namespace SymplecticGeometry

section Normed

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace X]

/-- The tent function of an annulus is invariant under the affine maps `y ↦ a + κ • y`, `κ > 0`:
the tent function of the annulus `κ * ρ₁ ≤ ‖y - (a + κ • z)‖ ≤ κ * ρ₂` at `a + κ • y` is that of
the annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂` at `y`. -/
theorem annulusBump_apply_coe_add_smul (a z y : E) {κ : ℝ} (hκ : 0 < κ) (ρ₁ ρ₂ : ℝ) :
    annulusBump (a + κ • z) (κ * ρ₁) (κ * ρ₂) ↑(a + κ • y) = annulusBump z ρ₁ ρ₂ y := by
  rw [annulusBump_apply_coe, annulusBump_apply_coe, ← dist_eq_norm, dist_add_left, dist_smul₀,
    Real.norm_of_nonneg hκ.le, dist_eq_norm,
    ← smul_eq_mul κ ρ₁, ← smul_eq_mul κ ρ₂, ← Prod.smul_mk, TauCeti.barTent_smul hκ.le,
    smul_eq_mul, smul_eq_mul, show (κ * ρ₂ - κ * ρ₁) / 2 = κ * ((ρ₂ - ρ₁) / 2) by ring,
    mul_div_mul_left _ _ hκ.ne']

variable {W : Set (X × X)} {l : X × X → I → X}

/-- **Pinching commutes with affine rescalings.** Let `A` be the extension to `OnePoint E` of
`y ↦ a + κ • y`, `κ > 0`. Pinching `w ∘ A` on the annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂` is pinching `w` on
its image under `A`, the annulus `κ * ρ₁ ≤ ‖y - (a + κ • z)‖ ≤ κ * ρ₂`, and then composing
with `A`. -/
theorem spherePinch_comp_onePointAffineHomeomorph (h : TauCeti.IsEquiconnecting W l)
    (w : C(OnePoint E, X)) (a z : E) {κ : ℝ} (hκ : 0 < κ) {ρ₁ ρ₂ : ℝ} {c : X}
    (hw : ∀ y : E, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ →
      (w.comp (onePointAffineHomeomorph a hκ.ne').toContinuousMap y, c) ∈ W)
    (hw' : ∀ y : E, κ * ρ₁ ≤ ‖y - (a + κ • z)‖ → ‖y - (a + κ • z)‖ ≤ κ * ρ₂ → (w y, c) ∈ W) :
    spherePinch h (w.comp (onePointAffineHomeomorph a hκ.ne').toContinuousMap) z ρ₁ ρ₂ c hw =
      (spherePinch h w (a + κ • z) (κ * ρ₁) (κ * ρ₂) c hw').comp
        (onePointAffineHomeomorph a hκ.ne').toContinuousMap := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe y =>
    have hn : ‖a + κ • y - (a + κ • z)‖ = κ * ‖y - z‖ := by
      rw [← dist_eq_norm, dist_add_left, dist_smul₀, Real.norm_of_nonneg hκ.le, dist_eq_norm]
    simp only [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      onePointAffineHomeomorph_coe]
    by_cases hy : ρ₁ ≤ ‖y - z‖ ∧ ‖y - z‖ ≤ ρ₂
    · rw [spherePinch_apply_coe_of_le_of_le h _ hw hy.1 hy.2,
        spherePinch_apply_coe_of_le_of_le h _ hw' (hn ▸ mul_le_mul_of_nonneg_left hy.1 hκ.le)
          (hn ▸ mul_le_mul_of_nonneg_left hy.2 hκ.le), annulusBump_apply_coe_add_smul a z y hκ]
      simp
    · rw [not_and_or, not_le, not_le] at hy
      rw [spherePinch_apply_coe_of_le_or_le h _ hw (hy.imp le_of_lt le_of_lt),
        spherePinch_apply_coe_of_le_or_le h _ hw' (hn ▸ hy.imp
          (fun hy => (mul_lt_mul_of_pos_left hy hκ).le)
          (fun hy => (mul_lt_mul_of_pos_left hy hκ).le))]
      simp

end Normed

section Complex

variable {X : Type*} [TopologicalSpace X]

/-- **The disc map commutes with affine rescalings.** Let `A` be the extension to the Riemann
sphere of `y ↦ a + κ * y`, `κ > 0`. The disc map of `w ∘ A` along `sphere z r` is the disc map
of `w` along the image circle `sphere (a + κ * z) (κ * r)`. -/
theorem sphereCutDisc_comp_onePointAffineHomeomorph (w : C(OnePoint ℂ, X)) (a z : ℂ) {κ : ℝ}
    (hκ : 0 < κ) {r : ℝ} {c : X} (hr : 0 ≤ r)
    (h : ∀ y ∈ sphere z r, w.comp (onePointAffineHomeomorph a hκ.ne').toContinuousMap y = c)
    (hr' : 0 ≤ κ * r) (h' : ∀ y ∈ sphere (a + κ * z) (κ * r), w y = c) :
    sphereCutDisc (w.comp (onePointAffineHomeomorph a hκ.ne').toContinuousMap) z r c hr h =
      sphereCutDisc w (a + κ * z) (κ * r) c hr' h' := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe y =>
    rcases le_or_gt ‖y‖ 1 with hy | hy
    · simp only [sphereCutDisc_apply_coe_of_norm_le_one _ _ hy, ContinuousMap.comp_apply,
        Homeomorph.coe_toContinuousMap, onePointAffineHomeomorph_coe, Complex.real_smul]
      congr 2
      push_cast
      ring
    · simp [hy]

variable {W : Set (X × X)} {l : X × X → I → X}

/-- The affine map `y ↦ z + r * y` multiplies distances by `r > 0`, in the form used below. -/
private theorem norm_add_mul_sub {z z' : ℂ} {r : ℝ} (hr : 0 < r) (y : ℂ) :
    ‖z + r * y - z'‖ = r * ‖y - (z' - z) / r‖ := by
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  rw [show z + r * y - z' = r * (y - (z' - z) / r) by field_simp; ring, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hr.le]

/-- If `closedBall z' ρ₂ ⊆ ball z r`, the map `y ↦ z + r * y` carries the annulus
`ρ₁ / r ≤ ‖y - (z' - z) / r‖ ≤ ρ₂ / r` onto the annulus `ρ₁ ≤ ‖y - z'‖ ≤ ρ₂`, and the first annulus
lies in the closed unit disc. -/
private theorem mem_annulus_of_mem_annulus_div {z z' : ℂ} {r ρ₁ ρ₂ : ℝ} (hr : 0 < r)
    (hball : closedBall z' ρ₂ ⊆ ball z r) {y : ℂ} (hy₁ : ρ₁ / r ≤ ‖y - (z' - z) / r‖)
    (hy₂ : ‖y - (z' - z) / r‖ ≤ ρ₂ / r) :
    ρ₁ ≤ ‖z + r * y - z'‖ ∧ ‖z + r * y - z'‖ ≤ ρ₂ ∧ ‖y‖ ≤ 1 := by
  rw [norm_add_mul_sub hr]
  have h₂ : r * ‖y - (z' - z) / r‖ ≤ ρ₂ := (le_div_iff₀' hr).1 hy₂
  refine ⟨(div_le_iff₀' hr).1 hy₁, h₂, ?_⟩
  have hb := hball (mem_closedBall.2 (by rwa [dist_eq_norm, norm_add_mul_sub hr]))
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg hr.le] at hb
  exact ((mul_lt_iff_lt_one_right hr).1 hb).le

/-- **The disc map of a sphere pinched inside the disc.** Let the closed ball `closedBall z' ρ₂`
lie in the open disc `ball z r`, `r > 0`. The disc map along `sphere z r` of `w` pinched on the
annulus `ρ₁ ≤ ‖y - z'‖ ≤ ρ₂` is the disc map of `w` pinched on the same annulus read through
`y ↦ z + r * y`: the annulus `ρ₁ / r ≤ ‖y - (z' - z) / r‖ ≤ ρ₂ / r`. -/
theorem sphereCutDisc_spherePinch (h : TauCeti.IsEquiconnecting W l) (w : C(OnePoint ℂ, X))
    {z z' : ℂ} {r ρ₁ ρ₂ : ℝ} {c c' : X} (hr : 0 < r) (hball : closedBall z' ρ₂ ⊆ ball z r)
    (hw : ∀ y : ℂ, ρ₁ ≤ ‖y - z'‖ → ‖y - z'‖ ≤ ρ₂ → (w y, c') ∈ W)
    (hc : ∀ y ∈ sphere z r, w y = c)
    (hc' : ∀ y ∈ sphere z r, spherePinch h w z' ρ₁ ρ₂ c' hw y = c)
    (hw' : ∀ y : ℂ, ρ₁ / r ≤ ‖y - (z' - z) / r‖ → ‖y - (z' - z) / r‖ ≤ ρ₂ / r →
      (sphereCutDisc w z r c hr.le hc y, c') ∈ W) :
    sphereCutDisc (spherePinch h w z' ρ₁ ρ₂ c' hw) z r c hr.le hc' =
      spherePinch h (sphereCutDisc w z r c hr.le hc) ((z' - z) / r) (ρ₁ / r) (ρ₂ / r) c' hw' := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp
  | coe y =>
    by_cases hy : ρ₁ / r ≤ ‖y - (z' - z) / r‖ ∧ ‖y - (z' - z) / r‖ ≤ ρ₂ / r
    · obtain ⟨h₁, h₂, hy₁⟩ := mem_annulus_of_mem_annulus_div hr hball hy.1 hy.2
      rw [sphereCutDisc_apply_coe_of_norm_le_one _ _ hy₁,
        spherePinch_apply_coe_of_le_of_le h _ hw h₁ h₂,
        spherePinch_apply_coe_of_le_of_le h _ hw' hy.1 hy.2,
        sphereCutDisc_apply_coe_of_norm_le_one _ _ hy₁]
      have hz : z + (r : ℂ) * ((z' - z) / r) = z' := by
        rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hr.ne'), add_sub_cancel]
      have hb := annulusBump_apply_coe_add_smul z ((z' - z) / r) y hr (ρ₁ / r) (ρ₂ / r)
      rw [Complex.real_smul, Complex.real_smul, hz, mul_div_cancel₀ _ hr.ne',
        mul_div_cancel₀ _ hr.ne'] at hb
      rw [hb]
    · rw [not_and_or, not_le, not_le] at hy
      rw [spherePinch_apply_coe_of_le_or_le h _ hw' (hy.imp le_of_lt le_of_lt)]
      rcases le_or_gt ‖y‖ 1 with hy₁ | hy₁
      · rw [sphereCutDisc_apply_coe_of_norm_le_one _ _ hy₁,
          sphereCutDisc_apply_coe_of_norm_le_one _ _ hy₁,
          spherePinch_apply_coe_of_le_or_le h _ hw (by
            rw [norm_add_mul_sub hr]
            exact hy.imp (fun hy => ((lt_div_iff₀' hr).1 hy).le)
              fun hy => ((div_lt_iff₀' hr).1 hy).le)]
      · simp [hy₁]

/-- **The disc map of a sphere pinched inside the disc has the class of the disc map.** If the
closed ball `closedBall z' ρ₂` lies in the open disc `ball z r`, `r > 0`, the disc map along
`sphere z r` of `w` pinched on the annulus `ρ₁ ≤ ‖y - z'‖ ≤ ρ₂` has the spherical class of the
disc map of `w`. -/
theorem sphericalClass_sphereCutDisc_spherePinch {X : Type} [TopologicalSpace X]
    {W : Set (X × X)} {l : X × X → I → X} (h : TauCeti.IsEquiconnecting W l)
    (w : C(OnePoint ℂ, X)) {z z' : ℂ} {r ρ₁ ρ₂ : ℝ} {c c' : X} (hr : 0 < r)
    (hball : closedBall z' ρ₂ ⊆ ball z r)
    (hw : ∀ y : ℂ, ρ₁ ≤ ‖y - z'‖ → ‖y - z'‖ ≤ ρ₂ → (w y, c') ∈ W)
    (hc : ∀ y ∈ sphere z r, w y = c)
    (hc' : ∀ y ∈ sphere z r, spherePinch h w z' ρ₁ ρ₂ c' hw y = c) :
    sphericalClass (sphereCutDisc (spherePinch h w z' ρ₁ ρ₂ c' hw) z r c hr.le hc') =
      sphericalClass (sphereCutDisc w z r c hr.le hc) := by
  have hw' : ∀ y : ℂ, ρ₁ / r ≤ ‖y - (z' - z) / r‖ → ‖y - (z' - z) / r‖ ≤ ρ₂ / r →
      (sphereCutDisc w z r c hr.le hc y, c') ∈ W := fun y hy₁ hy₂ => by
    obtain ⟨h₁, h₂, hy⟩ := mem_annulus_of_mem_annulus_div hr hball hy₁ hy₂
    rw [sphereCutDisc_apply_coe_of_norm_le_one _ _ hy]
    exact hw _ h₁ h₂
  rw [sphereCutDisc_spherePinch h w hr hball hw hc hc' hw', sphericalClass_spherePinch]

/-- **The disc map of a pinched sphere depends only on the sphere on the closed ball.** If `w'`
agrees with `w` on `closedBall z ρ₂`, then for `0 ≤ r ≤ ρ₂` the disc maps along `sphere z r` of
`w'` and of `w` pinched on the annulus `ρ₁ ≤ ‖y - z‖ ≤ ρ₂` are equal. -/
theorem sphereCutDisc_spherePinch_congr (h : TauCeti.IsEquiconnecting W l)
    {w w' : C(OnePoint ℂ, X)} {z : ℂ} {ρ₁ ρ₂ r : ℝ} {c d : X}
    (hw : ∀ y : ℂ, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w y, c) ∈ W)
    (hw' : ∀ y : ℂ, ρ₁ ≤ ‖y - z‖ → ‖y - z‖ ≤ ρ₂ → (w' y, c) ∈ W)
    (hww' : ∀ y ∈ closedBall z ρ₂, w' y = w y) (hr : 0 ≤ r) (hrρ : r ≤ ρ₂)
    (hd : ∀ y ∈ sphere z r, spherePinch h w z ρ₁ ρ₂ c hw y = d)
    (hd' : ∀ y ∈ sphere z r, spherePinch h w' z ρ₁ ρ₂ c hw' y = d) :
    sphereCutDisc (spherePinch h w' z ρ₁ ρ₂ c hw') z r d hr hd' =
      sphereCutDisc (spherePinch h w z ρ₁ ρ₂ c hw) z r d hr hd :=
  sphereCutDisc_congr _ _ _ fun _ hy =>
    spherePinch_apply_congr h w hw hw' (hww' _ (closedBall_subset_closedBall hrρ hy))

/-- **The disc map of a sphere pinched on several annuli.** For `j ∈ s` and `0 ≤ r ≤ ρ₂ j`, the
disc map along `sphere (z j) r` of `w` pinched on the annuli of the family is the disc map of `w`
pinched on the annulus `j` alone. -/
theorem sphereCutDisc_spherePinchFinset (h : TauCeti.IsEquiconnecting W l)
    (w : C(OnePoint ℂ, X)) {ι : Type*} {z : ι → ℂ} {ρ₁ ρ₂ : ι → ℝ} {c : ι → X} {s : Finset ι}
    (hw : ∀ i ∈ s, ∀ y : ℂ, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, c i) ∈ W)
    (hs : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i)) {j : ι} (hj : j ∈ s)
    {r : ℝ} {d : X} (hr : 0 ≤ r) (hrρ : r ≤ ρ₂ j)
    (hd : ∀ y ∈ sphere (z j) r, spherePinchFinset h w z ρ₁ ρ₂ c s hw hs y = d)
    (hd' : ∀ y ∈ sphere (z j) r, spherePinch h w (z j) (ρ₁ j) (ρ₂ j) (c j) (hw j hj) y = d) :
    sphereCutDisc (spherePinchFinset h w z ρ₁ ρ₂ c s hw hs) (z j) r d hr hd =
      sphereCutDisc (spherePinch h w (z j) (ρ₁ j) (ρ₂ j) (c j) (hw j hj)) (z j) r d hr hd' :=
  sphereCutDisc_congr _ _ _ fun _ hy =>
    spherePinchFinset_apply_coe_of_mem_closedBall h w hw hs hj
      (closedBall_subset_closedBall hrρ hy)

end Complex

end SymplecticGeometry

end
