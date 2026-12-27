/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCutLimit
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereRescale
import SymplecticGeometry.Topology.Compactification.OnePoint.Affine
import SymplecticGeometry.Topology.Homotopy.Equiconnecting

/-!
# The disc piece of a sphere whose rescaled reading is close to a sphere

Let `X` be compact, `l` an equiconnecting map of `X` on `W`, and `e : X → F` a continuous injective
map into a metric space, through which closeness in `X` is measured. Let `V` be a map from the
Riemann sphere to `X` with `V ∞ = c`, and `ζ j`, `j ∈ s`, finitely many points of `ℂ`.

Let `w` be another map from the Riemann sphere to `X`, and `A y = a + κ * y`, `κ > 0`, a real
affine map of `ℂ`. Suppose that `w` is near `c` on an annulus `r₁ ≤ ‖y - p‖ ≤ r₂`, that its reading
`w ∘ A` is near `V` on the preimage of the closed disc `closedBall p r₂` off small discs
`ball (ζ j) (ρ₁ j)`, that `V` is near `c` where `A` leaves the disc `ball p r₁`, and that the
images under `A` of the closed discs `closedBall (ζ j) (ρ₂ j)` lie in `closedBall p r₁`. This file
shows that the disc piece of `w` about `p`, pinched to `c` on the annulus and cut along its middle
circle, has the spherical class of `V` plus those of the disc pieces of `w` about the points
`A (ζ j)`, pinched to `V (ζ j)` on the annuli `κ * ρ₁ j ≤ ‖y - A (ζ j)‖ ≤ κ * ρ₂ j`
(`SymplecticGeometry.exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_add_sum`). It is the
step for one level of a bubble tree in the proof that the spherical class is preserved under
Gromov convergence, in McDuff and Salamon's proof of [McDuffSalamon2012], Theorem 5.3.1, stated
for maps of the Riemann sphere.

## Proof

Read the disc piece `D` of the pinched `w` about `p` through the real affine map that sends the
coordinates of `A` to the coordinates of `D`. The result `G` has the class of `D`, since that map
is homotopic to the identity (`SymplecticGeometry.homotopicRel_onePointAffineHomeomorph`), and it
is the pinched `w` read through `A` on the preimage of the disc and `c` outside it
(`SymplecticGeometry.sphereCutDisc_apply_coe_div`). On the annulus about `p` the pinched `w`
stays near `c`, since the connecting paths of `l` between close points stay close to their
endpoint (`TauCeti.IsEquiconnecting.exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt`), and `V`
is near `c` there; so `G` is close to `V` off the discs `ball (ζ j) (ρ₁ j)`. By
`SymplecticGeometry.exists_pos_sphericalClass_sphereCutOuterFinset_spherePinchFinset` the outer
piece of `G`, pinched and cut along the circles about the points `ζ j`, has the class of `V`, and
the cutting formula `SymplecticGeometry.sphericalClass_eq_sphereCutOuterFinset_add_sum` adds the
disc pieces of the pinched `G`. Each of them depends only on the values on its closed disc
(`SymplecticGeometry.sphereCutDisc_congr`), where the pinched `G` is the pinched `w` read through
`A`, by the invariance of the tent functions of annuli under `A`
(`SymplecticGeometry.annulusBump_apply_coe_add_smul`); so it is the disc piece of the pinched `w`
about `A (ζ j)` (`SymplecticGeometry.sphereCutDisc_comp_onePointAffineHomeomorph`).

## Main results

* `SymplecticGeometry.exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_add_sum`

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Theorem 5.3.1.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 4.2 (the Hurewicz map).
-/

public section

noncomputable section

open Metric OnePoint Set unitInterval

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X] {W : Set (X × X)} {l : X × X → I → X} {F : Type*}
  [MetricSpace F] {e : X → F} {ι : Type*}

/-- Let `G` agree with `w ∘ A`, for `A y = a + κ * y` and `κ > 0`, on the closed disc
`closedBall (ζ j) (ρ₂ j)` of the annulus `j` of a family. Then the disc map of `G` pinched on the
annuli of the family, along the middle circle of the annulus `j`, is the disc map of `w` pinched
on the image of that annulus under `A`, along its middle circle. -/
private theorem sphereCutDisc_spherePinchFinset_eq (h : TauCeti.IsEquiconnecting W l)
    {G : C(OnePoint ℂ, X)} (w : C(OnePoint ℂ, X)) (a : ℂ) {κ : ℝ} (hκ : 0 < κ) {ζ : ι → ℂ}
    {ρ₁ ρ₂ : ι → ℝ} {c : ι → X} {s : Finset ι}
    (hG : ∀ i ∈ s, ∀ y : ℂ, ρ₁ i ≤ ‖y - ζ i‖ → ‖y - ζ i‖ ≤ ρ₂ i → (G y, c i) ∈ W)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (ζ i) (ρ₂ i)) {j : ι} (hj : j ∈ s)
    (hρ₁ : 0 ≤ ρ₁ j) (hρ : ρ₁ j < ρ₂ j) (hGw : ∀ y : ℂ, ‖y - ζ j‖ ≤ ρ₂ j → G y = w ↑(a + κ * y))
    (hw : ∀ y : ℂ, κ * ρ₁ j ≤ ‖y - (a + κ * ζ j)‖ → ‖y - (a + κ * ζ j)‖ ≤ κ * ρ₂ j →
      (w y, c j) ∈ W) :
    sphereCutDisc (spherePinchFinset h G ζ ρ₁ ρ₂ c s hG hd) (ζ j) ((ρ₁ j + ρ₂ j) / 2) (c j)
        (by linarith) (fun _ hy => spherePinchFinset_apply_coe_of_mem_sphere h G hG hd hj hρ hy) =
      sphereCutDisc (spherePinch h w (a + κ * ζ j) (κ * ρ₁ j) (κ * ρ₂ j) (c j) hw) (a + κ * ζ j)
        ((κ * ρ₁ j + κ * ρ₂ j) / 2) (c j) (by nlinarith) fun _ hy =>
          spherePinch_apply_coe_of_mem_sphere h w hw (mul_lt_mul_of_pos_left hρ hκ) hy := by
  set PG := spherePinchFinset h G ζ ρ₁ ρ₂ c s hG hd
  set Pj := spherePinch h w (a + κ * ζ j) (κ * ρ₁ j) (κ * ρ₂ j) (c j) hw
  set A := onePointAffineHomeomorph a hκ.ne'
  have hm0 : 0 ≤ (ρ₁ j + ρ₂ j) / 2 := by linarith
  have hm : (ρ₁ j + ρ₂ j) / 2 ≤ ρ₂ j := by linarith
  have hA : ∀ y : ℂ, A y = ↑(a + κ * y) := fun y => by
    simp [A, Complex.real_smul]
  have hnormA : ∀ y z : ℂ, ‖a + κ * y - (a + κ * z)‖ = κ * ‖y - z‖ := fun y z => by
    rw [show a + κ * y - (a + κ * z) = κ * (y - z) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hκ.le]
  have hPj : ∀ y ∈ sphere (ζ j) ((ρ₁ j + ρ₂ j) / 2), Pj.comp A.toContinuousMap y = c j := by
    intro y hy
    rw [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, hA]
    refine spherePinch_apply_coe_of_mem_sphere h w _ (mul_lt_mul_of_pos_left hρ hκ) ?_
    rw [mem_sphere_iff_norm, hnormA, mem_sphere_iff_norm.1 hy]
    ring
  -- on the closed disc, `PG` is `Pj` read through `A`
  have hagree : ∀ y ∈ closedBall (ζ j) ((ρ₁ j + ρ₂ j) / 2),
      Pj.comp A.toContinuousMap y = PG y := by
    intro y hy
    have hy₂ : ‖y - ζ j‖ ≤ ρ₂ j := (mem_closedBall_iff_norm.1 hy).trans hm
    rw [ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, hA]
    by_cases hy₁ : ρ₁ j ≤ ‖y - ζ j‖
    · rw [spherePinchFinset_apply_coe_of_le_of_le h G hG hd hj hy₁ hy₂,
        spherePinch_apply_coe_of_le_of_le h w _
          (by rw [hnormA]; exact mul_le_mul_of_nonneg_left hy₁ hκ.le)
          (by rw [hnormA]; exact mul_le_mul_of_nonneg_left hy₂ hκ.le), hGw y hy₂]
      have hb := annulusBump_apply_coe_add_smul a (ζ j) y hκ (ρ₁ j) (ρ₂ j)
      rw [Complex.real_smul, Complex.real_smul] at hb
      rw [hb]
    · push Not at hy₁
      have hoff : ∀ i ∈ s, ‖y - ζ i‖ ≤ ρ₁ i ∨ ρ₂ i ≤ ‖y - ζ i‖ := fun i hi => by
        by_cases hij : i = j
        · subst hij; exact Or.inl hy₁.le
        · have := (hd (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hj) hij).notMem_of_mem_right
            (mem_closedBall_iff_norm.2 hy₂)
          rw [mem_closedBall_iff_norm, not_le] at this
          exact Or.inr this.le
      rw [spherePinchFinset_apply_coe_of_le_or_le h G hG hd hoff,
        spherePinch_apply_coe_of_le_or_le h w _
          (Or.inl (by rw [hnormA]; exact mul_le_mul_of_nonneg_left hy₁.le hκ.le)), hGw y hy₂]
  rw [← sphereCutDisc_congr PG _ hPj hagree,
    sphereCutDisc_comp_onePointAffineHomeomorph Pj a (ζ j) hκ hm0 hPj (mul_nonneg hκ.le hm0)
      fun y hy => by
        refine spherePinch_apply_coe_of_mem_sphere h w _ (mul_lt_mul_of_pos_left hρ hκ) ?_
        rw [mem_sphere_iff_norm, mem_sphere_iff_norm.1 hy]
        ring]
  exact sphereCutDisc_congr_radius _ _ _ _ (by ring) rfl

/-- **The disc piece of a sphere whose rescaled reading is close to a sphere `V`.** Let `X` be
compact, `l` an equiconnecting map of `X` on `W`, `e : X → F` a continuous injective map into a
metric space, `V` a map from the Riemann sphere to `X` with `V ∞ = c`, and `ζ j`, `j ∈ s`,
finitely many points of `ℂ`. There are `ρ > 0` and `ε > 0` with the following property. Take
radii `0 ≤ ρ₁ j < ρ₂ j ≤ ρ` with pairwise disjoint closed discs `closedBall (ζ j) (ρ₂ j)`, a map
`w`, the affine map `A y = a + κ * y` with `κ > 0`, and an annulus `r₁ ≤ ‖y - p‖ ≤ r₂` with
`0 ≤ r₁ < r₂`. Suppose that

* the closed discs `closedBall (A (ζ j)) (κ * ρ₂ j)` lie in `closedBall p r₁`;
* `dist (e (w (A y))) (e (V y)) < ε` where `A y ∈ closedBall p r₂` and `y` is off the open discs
  `ball (ζ j) (ρ₁ j)`;
* `dist (e (w y)) (e c) < ε` on the annulus about `p`;
* `dist (e (V y)) (e c) < ε` where `A y ∉ ball p r₁`.

Then `w` is `W`-close to `c` on the annulus about `p` and to `V (ζ j)` on the annuli
`κ * ρ₁ j ≤ ‖y - A (ζ j)‖ ≤ κ * ρ₂ j`, and the disc piece of `w` pinched to `c` about `p`, cut
along the middle circle, has the spherical class of `V` plus the spherical classes of the disc
pieces of `w` pinched to `V (ζ j)` about the points `A (ζ j)`, each cut along the middle circle of
its annulus. -/
theorem exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_add_sum [CompactSpace X]
    (h : TauCeti.IsEquiconnecting W l) (he : Continuous e) (he' : Function.Injective e)
    (V : C(OnePoint ℂ, X)) {c : X} (hVc : V ∞ = c) (ζ : ι → ℂ) (s : Finset ι) :
    ∃ ρ > 0, ∃ ε > 0, ∀ (ρ₁ ρ₂ : ι → ℝ) (hρ : ∀ j ∈ s, 0 ≤ ρ₁ j ∧ ρ₁ j < ρ₂ j ∧ ρ₂ j ≤ ρ)
      (_ : (s : Set ι).PairwiseDisjoint fun j => closedBall (ζ j) (ρ₂ j))
      (w : C(OnePoint ℂ, X)) (a : ℂ) {κ : ℝ} (hκ : 0 < κ) (p : ℂ) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
      (hr : r₁ < r₂),
      (∀ j ∈ s, closedBall (a + κ * ζ j) (κ * ρ₂ j) ⊆ closedBall p r₁) →
      (∀ y : ℂ, a + κ * y ∈ closedBall p r₂ → (∀ j ∈ s, y ∉ ball (ζ j) (ρ₁ j)) →
        dist (e (w ↑(a + κ * y))) (e (V y)) < ε) →
      (∀ y : ℂ, r₁ ≤ ‖y - p‖ → ‖y - p‖ ≤ r₂ → dist (e (w y)) (e c) < ε) →
      (∀ y : ℂ, a + κ * y ∉ ball p r₁ → dist (e (V y)) (e c) < ε) →
      ∃ (hw : ∀ y : ℂ, r₁ ≤ ‖y - p‖ → ‖y - p‖ ≤ r₂ → (w y, c) ∈ W)
        (hwj : ∀ j ∈ s, ∀ y : ℂ, κ * ρ₁ j ≤ ‖y - (a + κ * ζ j)‖ →
          ‖y - (a + κ * ζ j)‖ ≤ κ * ρ₂ j → (w y, V (ζ j)) ∈ W),
        sphericalClass (sphereCutDisc (spherePinch h w p r₁ r₂ c hw) p ((r₁ + r₂) / 2) c
          (by linarith) fun _ hy => spherePinch_apply_coe_of_mem_sphere h w hw hr hy) =
          sphericalClass V + ∑ j : s, sphericalClass (sphereCutDisc
            (spherePinch h w (a + κ * ζ j) (κ * ρ₁ j) (κ * ρ₂ j) (V (ζ j)) (hwj j j.property))
            (a + κ * ζ j) ((κ * ρ₁ j + κ * ρ₂ j) / 2) (V (ζ j))
            (by nlinarith [(hρ j j.property).1, (hρ j j.property).2.1]) fun _ hy =>
              spherePinch_apply_coe_of_mem_sphere h w _
                (mul_lt_mul_of_pos_left (hρ j j.property).2.1 hκ) hy) := by
  classical
  obtain ⟨ρ, hρ0, ε₁, hε₁, H⟩ :=
    exists_pos_sphericalClass_sphereCutOuterFinset_spherePinchFinset h he he' V ζ s
  obtain ⟨δ, hδ, hδl⟩ :=
    h.exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt he he' (half_pos hε₁)
  refine ⟨ρ, hρ0, min δ (ε₁ / 2), by positivity, fun ρ₁ ρ₂ hρ hd w a κ hκ p r₁ r₂ hr₁ hr hsub
    hwV hwc hVc' => ?_⟩
  have hεδ : min δ (ε₁ / 2) ≤ δ := min_le_left _ _
  have hεε : min δ (ε₁ / 2) ≤ ε₁ / 2 := min_le_right _ _
  have hw : ∀ y : ℂ, r₁ ≤ ‖y - p‖ → ‖y - p‖ ≤ r₂ → (w y, c) ∈ W :=
    fun y hy₁ hy₂ => (hδl _ _ ((hwc y hy₁ hy₂).trans_le hεδ)).1
  set m : ℝ := (r₁ + r₂) / 2 with hm_def
  have hm₁ : r₁ < m := by rw [hm_def]; linarith
  have hm₂ : m < r₂ := by rw [hm_def]; linarith
  have hm0 : 0 < m := hr₁.trans_lt hm₁
  set Pw := spherePinch h w p r₁ r₂ c hw
  have hPw : ∀ y ∈ sphere p m, Pw y = c := fun _ hy =>
    spherePinch_apply_coe_of_mem_sphere h w hw hr hy
  set D := sphereCutDisc Pw p m c hm0.le hPw
  -- `B` sends the coordinates of `A` to those of `D`
  have hκm : 0 < κ / m := div_pos hκ hm0
  set B := onePointAffineHomeomorph ((a - p) / m) hκm.ne'
  set G := D.comp B.toContinuousMap
  have hGD : sphericalClass G = sphericalClass D :=
    sphericalClass_comp_of_homotopic_id D
      (homotopicRel_onePointAffineHomeomorph ((a - p) / m) hκm).homotopic
  have hB : ∀ y : ℂ, (a - p) / m + (κ / m : ℝ) • y = (a + κ * y - p) / m := fun y => by
    have hm' : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm0.ne'
    rw [Complex.real_smul]
    push_cast
    field_simp
    ring
  have hG : ∀ y : ℂ, G y = if a + κ * y ∈ closedBall p m then Pw ↑(a + κ * y) else c := by
    intro y
    simp only [G, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap, B,
      onePointAffineHomeomorph_coe, hB, D]
    exact sphereCutDisc_apply_coe_div Pw hPw hm0 _
  have hGinf : G ∞ = c := by
    simp [G, B, D]
  -- `G` is the reading of `w` through `A` near the discs of the points `ζ j`
  have hGw : ∀ y : ℂ, ‖a + κ * y - p‖ ≤ r₁ → G y = w ↑(a + κ * y) := by
    intro y hy
    rw [hG, ite_eq_left (mem_closedBall_iff_norm.2 (hy.trans hm₁.le))]
    exact spherePinch_apply_coe_of_le_or_le h w hw (Or.inl hy)
  -- `G` is close to `V` off the inner discs
  have hGV : ∀ q : OnePoint ℂ, (∀ j ∈ s, q ∉ ((↑) : ℂ → OnePoint ℂ) '' ball (ζ j) (ρ₁ j)) →
      dist (e (G q)) (e (V q)) < ε₁ := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => rw [hGinf, hVc, dist_self]; exact hε₁
    | coe y =>
      have hy : ∀ j ∈ s, y ∉ ball (ζ j) (ρ₁ j) := fun j hj hyj => hq j hj (mem_image_of_mem _ hyj)
      rw [hG]
      split_ifs with hA
      · rcases le_or_gt ‖a + κ * y - p‖ r₁ with h₁ | h₁
        · rw [spherePinch_apply_coe_of_le_or_le h w hw (Or.inl h₁)]
          exact (hwV y (closedBall_subset_closedBall (hm₂.le) hA) hy).trans_le
            (hεε.trans (half_le_self hε₁.le))
        · have h₂ : ‖a + κ * y - p‖ ≤ r₂ := (mem_closedBall_iff_norm.1 hA).trans hm₂.le
          rw [spherePinch_apply_coe_of_le_of_le h w hw h₁.le h₂]
          have hl := (hδl _ _ ((hwc _ h₁.le h₂).trans_le hεδ)).2 (annulusBump p r₁ r₂ ↑(a + κ * y))
          have hV := hVc' y fun hb => (mem_ball_iff_norm.1 hb).not_gt h₁
          calc dist (e (l (w ↑(a + κ * y), c) _)) (e (V y))
              ≤ dist (e (l (w ↑(a + κ * y), c) _)) (e c) + dist (e c) (e (V y)) :=
                dist_triangle _ _ _
            _ < ε₁ / 2 + ε₁ / 2 := by
                rw [dist_comm (e c)]
                exact add_lt_add_of_lt_of_le hl ((hV.trans_le hεε).le)
            _ = ε₁ := add_halves ε₁
      · have hV := hVc' y fun hb => hA (ball_subset_closedBall
          (ball_subset_ball hm₁.le hb))
        rw [dist_comm]
        exact (hV.trans_le hεε).trans (half_lt_self hε₁)
  obtain ⟨hwG, hclass⟩ := H ρ₁ ρ₂ hρ hd G hGV
  -- a point of a closed disc of the family lies in `closedBall p r₁` after `A`
  have hnormA : ∀ y z : ℂ, ‖a + κ * y - (a + κ * z)‖ = κ * ‖y - z‖ := fun y z => by
    rw [show a + κ * y - (a + κ * z) = κ * (y - z) by ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hκ.le]
  have hin : ∀ j ∈ s, ∀ y : ℂ, ‖y - ζ j‖ ≤ ρ₂ j → ‖a + κ * y - p‖ ≤ r₁ := fun j hj y hy =>
    mem_closedBall_iff_norm.1 (hsub j hj (mem_closedBall_iff_norm.2 (by
      rw [hnormA]; exact mul_le_mul_of_nonneg_left hy hκ.le)))
  -- the inverse of `A`
  have hAinv : ∀ y : ℂ, a + κ * ((κ : ℂ)⁻¹ * (y - a)) = y := fun y => by
    have : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
    field_simp
    ring
  have hwj : ∀ j ∈ s, ∀ y : ℂ, κ * ρ₁ j ≤ ‖y - (a + κ * ζ j)‖ →
      ‖y - (a + κ * ζ j)‖ ≤ κ * ρ₂ j → (w y, V (ζ j)) ∈ W := by
    intro j hj y hy₁ hy₂
    set y' : ℂ := (κ : ℂ)⁻¹ * (y - a)
    have hny : ‖y - (a + κ * ζ j)‖ = κ * ‖y' - ζ j‖ := by
      rw [← hnormA, hAinv]
    rw [hny] at hy₁ hy₂
    have h₁ := le_of_mul_le_mul_left hy₁ hκ
    have h₂ := le_of_mul_le_mul_left hy₂ hκ
    have := hwG j hj y' h₁ h₂
    rwa [hGw y' (hin j hj y' h₂), hAinv] at this
  refine ⟨hw, hwj, ?_⟩
  -- the cutting formula, with the radii and values extended off `s`
  set PG := spherePinchFinset h G ζ ρ₁ ρ₂ (fun j => V (ζ j)) s hwG hd
  set mj : ι → ℝ := fun j => (ρ₁ j + ρ₂ j) / 2
  set r' : ι → ℝ := fun j => if j ∈ s then mj j else 0
  set c' : ι → X := fun j => if j ∈ s then V (ζ j) else PG (ζ j)
  have h' : ∀ j, ∀ y ∈ sphere (ζ j) (r' j), PG y = c' j := by
    intro j y hy
    by_cases hj : j ∈ s
    · simp only [r', c', hj, ite_true] at hy ⊢
      exact spherePinchFinset_apply_coe_of_mem_sphere h G hwG hd hj (hρ j hj).2.1 hy
    · simp only [r', c', hj, ite_false, sphere_zero, mem_singleton_iff] at hy ⊢
      rw [hy]
  have hr' : ∀ j, 0 ≤ r' j := fun j => by
    by_cases hj : j ∈ s
    · simp only [r', mj, hj, ite_true]; linarith [(hρ j hj).1, (hρ j hj).2.1]
    · simp [r', hj]
  have hmj : ∀ j ∈ s, mj j ≤ ρ₂ j := fun j hj => by
    simp only [mj]; linarith [(hρ j hj).2.1]
  have hd' : (s : Set ι).PairwiseDisjoint fun j => closedBall (ζ j) (r' j) :=
    hd.mono_on fun j hj => by
      simp only [r', Finset.mem_coe.1 hj, ite_true]
      exact closedBall_subset_closedBall (hmj j hj)
  have hcut := sphericalClass_eq_sphereCutOuterFinset_add_sum PG s h' hr' hd'
  have hout : sphereCutOuterFinset PG ζ r' c' s (fun j _ => h' j) hd' =
      sphereCutOuterFinset PG ζ mj (fun j => V (ζ j)) s
        (fun _ hj _ hy => spherePinchFinset_apply_coe_of_mem_sphere h G hwG hd hj
          (hρ _ hj).2.1 hy)
        (hd.mono_on fun j hj => closedBall_subset_closedBall (hmj j hj)) := by
    ext q
    induction q using OnePoint.rec with
    | infty => simp
    | coe y =>
      by_cases hy : ∃ j ∈ s, y ∈ ball (ζ j) (mj j)
      · obtain ⟨j, hj, hyj⟩ := hy
        rw [sphereCutOuterFinset_apply_coe_of_mem_ball _ _ _ hj hyj,
          sphereCutOuterFinset_apply_coe_of_mem_ball _ _ _ hj (by simpa [r', hj] using hyj)]
        simp [c', hj]
      · push Not at hy
        rw [sphereCutOuterFinset_apply_coe_of_notMem_ball _ _ _ hy,
          sphereCutOuterFinset_apply_coe_of_notMem_ball _ _ _ fun j hj => by
            simpa [r', hj] using hy j hj]
  rw [hout, hclass] at hcut
  -- each disc piece of `PG` is a disc piece of the pinched `w`
  have hdisc : ∀ j : s,
      sphericalClass (sphereCutDisc PG (ζ j) (r' j) (c' j) (hr' j) (h' j)) =
        sphericalClass (sphereCutDisc
          (spherePinch h w (a + κ * ζ j) (κ * ρ₁ j) (κ * ρ₂ j) (V (ζ j)) (hwj j j.property))
          (a + κ * ζ j) ((κ * ρ₁ j + κ * ρ₂ j) / 2) (V (ζ j))
          (by nlinarith [(hρ j j.property).1, (hρ j j.property).2.1]) fun _ hy =>
            spherePinch_apply_coe_of_mem_sphere h w _
              (mul_lt_mul_of_pos_left (hρ j j.property).2.1 hκ) hy) := by
    rintro ⟨j, hj⟩
    have hr'j : r' j = mj j := by simp [r', hj]
    have hc'j : c' j = V (ζ j) := by simp [c', hj]
    rw [sphereCutDisc_congr_radius PG (h' j) (by linarith [(hρ j hj).1, (hρ j hj).2.1])
      (fun _ hy => spherePinchFinset_apply_coe_of_mem_sphere h G hwG hd hj (hρ j hj).2.1 hy)
      hr'j hc'j]
    exact congrArg sphericalClass (sphereCutDisc_spherePinchFinset_eq h w a hκ hwG hd hj
      (hρ j hj).1 (hρ j hj).2.1 (fun y hy => hGw y (hin j hj y hy)) (hwj j hj))
  rw [← hGD, ← sphericalClass_spherePinchFinset h G hwG hd, hcut,
    ← Finset.sum_coe_sort s, Fintype.sum_congr _ _ hdisc]

end SymplecticGeometry

end
