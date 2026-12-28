/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.DoubleDisc.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.DoubleDisc.Pinch
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Close
public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Torsor
public import SymplecticGeometry.Topology.Homotopy.AsymptoticCylinderClass
public import TauCeti.Topology.Homotopy.LocallyEquiconnected.Basic
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.AsymptoticClose
import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.GlueDiscs
import SymplecticGeometry.Topology.Algebra.Periodic
import SymplecticGeometry.Topology.Homotopy.Equiconnecting

/-!
# A cylinder close to another off small discs

Read `ℝ × ℝ` as `ℂ` through `(s, t) ↦ s + t i`. Let `X` be a compact space with an
equiconnecting map `l` on `W`, read through a continuous injective map `e` into a metric space so
that `W` contains the pairs that are close enough. Let `u v : ℝ × ℝ → X` be
continuous cylinders, `1`-periodic in `t`, with asymptotic ends, and let `closedBall (z i) ρ` be
finitely many pairwise disjoint closed discs in one open strip `c < im < c + 1`. Suppose that `u`
and `v` are close off the discs, that on the disc `i` the cylinder `v` stays close to a point
`p i`, and that `u` stays close to `p i` on the annulus `ρ / 2 ≤ ‖q - z i‖ ≤ ρ`. Replace `u` on
each disc by a map `G i` of the Riemann sphere that agrees with `u` there, pinched to `p i` on that
annulus (`SymplecticGeometry.spherePinch`) and then made constant `p i` inside the middle circle
of radius `3 ρ / 4` (`SymplecticGeometry.sphereCutOuter`). This file shows that the class of `u`,
minus the class of `v` between the classes along the connecting paths of the end loops, is the sum
of the spherical classes of the doubled discs of `G i` and `u`.

This is the topological step that compares the cylinders of a sequence of Floer trajectories with
their limit cylinder once the bubbles are cut off at the bubbling points; the form of `G i` is that
of `exists_pos_forall_eventually_sphericalClass_doubledDisc_eq_neg_sum_cylinderMap` in the
namespace `SymplecticGeometry.Floer.Trajectory`.

## Proof

Glue the maps `G i` into `u` on the discs and their translates
(`SymplecticGeometry.CylinderClass.glueDiscs`). The class of `u` minus that of the glued cylinder
is the sum of the spherical classes of the doubled discs
(`SymplecticGeometry.CylinderClass.coe_ofAsymptotic_vsub_ofAsymptotic_glueDiscs`). The glued
cylinder is close to `v` at every point of the closed strip `c ≤ im ≤ c + 1`, and so everywhere by
periodicity: off the discs it is `u`; inside the middle circles it is `p i`, which `v` is close
to; and on the outer half of each annulus it is a point of the connecting path from a value of `u`
to `p i`, which stays close to `p i` since that value is
(`TauCeti.IsEquiconnecting.exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt`). So
`SymplecticGeometry.CylinderClass.ofAsymptotic_eq_ofEquiconnecting_trans` writes the class of the
glued cylinder as that of `v` between the classes along the connecting paths of the end loops.

## Main results

* `SymplecticGeometry.CylinderClass.exists_coe_ofAsymptotic_vsub_eq_sum_sphericalClass_doubledDisc`

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Function Metric Set Filter Topology TauCeti
open scoped unitInterval OnePoint

namespace SymplecticGeometry.CylinderClass

variable {X : Type} [TopologicalSpace X] [CompactSpace X] {F : Type*} [MetricSpace F] {e : X → F}
  {ι : Type*} [Fintype ι]

/-- **A cylinder close to another off small discs, with pinched spheres on the discs.** Let `e`
be a continuous injective map of a compact space `X` into a metric space, `l` an equiconnecting
map of `X` on `W`, and `ε > 0` such that `W` contains the pairs `(p, q)` with
`dist (e p) (e q) < ε`. There is `0 < ε' ≤ ε` with the following property.

Read `ℝ × ℝ` as `ℂ`. Let `u v : ℝ × ℝ → X` be continuous cylinders, `1`-periodic in `t`, whose
loops tend to `a` and `b` for `u` and to `x` and `y` for `v`, with `dist (e (a θ)) (e (x θ)) < ε`
and `dist (e (b θ)) (e (y θ)) < ε`. Let `closedBall (z i) ρ`, `0 < ρ`, be finitely many pairwise
disjoint closed discs in one open strip `c < im < c + 1`, and `p i` points of `X`. Suppose that
the values of `u` and `v` are `ε'`-close at the points of the closed strip `c ≤ im ≤ c + 1` off the
closed discs, that `v` is `ε'`-close to `p i` on the disc `i`, and that `u` is `ε'`-close to `p i`
on the annulus `ρ / 2 ≤ ‖q - z i‖ ≤ ρ`. Let `w i` be a map of the Riemann sphere that agrees with
`u` on the disc `i`, and `G i` the map `w i` pinched to `p i` on the annulus and made constant
`p i` inside the circle of radius `3 ρ / 4`. The closeness of `w i` to `p i` on the annulus that
the pinch needs, and the agreement of `G i` with `u` on the circle of radius `ρ` that the doubled
disc needs, are proved in the statement from these hypotheses.

Then the class of `u`, minus the class along the connecting paths from `a` to `x`, followed by
the class of `v`, followed by the reverse of the class along the connecting paths from `b` to `y`,
is the sum over `i` of the spherical classes of the doubled discs about `z i` of radius `ρ`, with
`G i` on the disc and `u` on its image under the inversion in the circle.

On a locally equiconnected `X`,
`TauCeti.LocallyEquiconnectedSpace.exists_isEquiconnecting_of_dist_lt`
gives such `W`, `l` and `ε`. -/
theorem exists_coe_ofAsymptotic_vsub_eq_sum_sphericalClass_doubledDisc (he : Continuous e)
    (he' : Injective e) {W : Set (X × X)} {l : X × X → I → X} (h : TauCeti.IsEquiconnecting W l)
    {ε : ℝ} (hε : 0 < ε) (hεW : ∀ p q, dist (e p) (e q) < ε → (p, q) ∈ W) :
    ∃ ε' > 0, ∃ hε'ε : ε' ≤ ε,
      ∀ {a b x y : C(AddCircle (1 : ℝ), X)} {u v : ℝ × ℝ → X} (hu : Continuous u)
        (hloop : ∀ s, u (s, 0) = u (s, 1))
        (h₀ : ∀ t : I, Tendsto u (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (a.toLoop t)))
        (h₁ : ∀ t : I, Tendsto u (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (b.toLoop t)))
        (hv : Continuous v) (hloop' : ∀ s, v (s, 0) = v (s, 1))
        (h₀' : ∀ t : I, Tendsto v (atBot ×ˢ 𝓝 (t : ℝ)) (𝓝 (x.toLoop t)))
        (h₁' : ∀ t : I, Tendsto v (atTop ×ˢ 𝓝 (t : ℝ)) (𝓝 (y.toLoop t)))
        (hax : ∀ θ, dist (e (a θ)) (e (x θ)) < ε) (hby : ∀ θ, dist (e (b θ)) (e (y θ)) < ε),
        (∀ s t, u (s, t + 1) = u (s, t)) → (∀ s t, v (s, t + 1) = v (s, t)) →
        ∀ {z : ι → ℂ} {ρ : ℝ} (hρ : 0 < ρ) {c : ℝ},
        (∀ i, closedBall (z i) ρ ⊆ Complex.im ⁻¹' Ioo c (c + 1)) →
        (Pairwise fun i j ↦ Disjoint (closedBall (z i) ρ) (closedBall (z j) ρ)) →
        ∀ {p : ι → X},
        (∀ q : ℂ, q.im ∈ Icc c (c + 1) → (∀ i, q ∉ closedBall (z i) ρ) →
          dist (e (u (q.re, q.im))) (e (v (q.re, q.im))) < ε') →
        (∀ i, ∀ q ∈ closedBall (z i) ρ, dist (e (v (q.re, q.im))) (e (p i)) < ε') →
        ∀ (hup : ∀ i (q : ℂ), ρ / 2 ≤ ‖q - z i‖ → ‖q - z i‖ ≤ ρ →
            dist (e (u (q.re, q.im))) (e (p i)) < ε')
          (w : ι → C(OnePoint ℂ, X)) (hwu : ∀ i, ∀ q ∈ closedBall (z i) ρ, w i q = u (q.re, q.im))
          (G : ι → C(OnePoint ℂ, X))
          (hG : ∀ i, G i = sphereCutOuter (spherePinch h (w i) (z i) (ρ / 2) ρ (p i)
            fun q h₁ h₂ ↦ hεW _ _ <| hwu i q (mem_closedBall_iff_norm.2 h₂) ▸
              (hup i q h₁ h₂).trans_le hε'ε) (z i) ((ρ / 2 + ρ) / 2) (p i)
            fun _ hq ↦ spherePinch_apply_coe_of_mem_sphere h (w i) _ (half_lt_self hρ) hq),
        ↑(ofAsymptotic hu hloop h₀ h₁ -ᵥ
            (ofEquiconnecting h a x fun θ ↦ hεW _ _ (hax θ)).trans
              ((ofAsymptotic hv hloop' h₀' h₁').trans
                (ofEquiconnecting h b y fun θ ↦ hεW _ _ (hby θ)).symm) :
            torusClasses (ZerothHomotopy.mk a)) =
          ((∑ i, sphericalClass
            (doubledDisc (z i) hρ (fun q ↦ G i q) (fun q ↦ u (q.re, q.im))
              ((G i).continuous.comp OnePoint.continuous_coe).continuousOn
              (hu.comp (Complex.continuous_re.prodMk Complex.continuous_im)).continuousOn
              fun q hq ↦ (DFunLike.congr_fun (hG i) (q : OnePoint ℂ)).trans <|
                (sphereCutOuter_spherePinch_apply_coe_of_mem_sphere h (w i) _ (half_lt_self hρ)
                  hq).trans (hwu i q (sphere_subset_closedBall hq))) :
              sphericalClasses X 1) :
            ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
              (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)) := by
  obtain ⟨δ, hδ, hδW⟩ := h.exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt he he' (half_pos hε)
  have hε' : min δ (ε / 2) ≤ ε / 2 := min_le_right _ _
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), hε'.trans (half_le_self hε.le), ?_⟩
  intro a b x y u v hu hloop h₀ h₁ hv hloop' h₀' h₁' hax hby hper hper' z ρ hρ c hD hdisj p huv
    hvp hup w hwu G hG
  have hw : ∀ i (q : ℂ), ρ / 2 ≤ ‖q - z i‖ → ‖q - z i‖ ≤ ρ → (w i q, p i) ∈ W :=
    fun i q h₁ h₂ ↦ hεW _ _ <| hwu i q (mem_closedBall_iff_norm.2 h₂) ▸
      (hup i q h₁ h₂).trans_le (hε'.trans (half_le_self hε.le))
  have hGu : ∀ i, EqOn (fun q : ℂ ↦ G i q) (fun q ↦ u (q.re, q.im)) (sphere (z i) ρ) :=
    fun i q hq ↦ (DFunLike.congr_fun (hG i) (q : OnePoint ℂ)).trans <|
      (sphereCutOuter_spherePinch_apply_coe_of_mem_sphere h (w i) (hw i) (half_lt_self hρ)
        hq).trans (hwu i q (sphere_subset_closedBall hq))
  set g : ι → ℂ → X := fun i q ↦ G i q
  have hg : ∀ i, ContinuousOn (g i) (closedBall (z i) ρ) := fun i ↦
    ((G i).continuous.comp OnePoint.continuous_coe).continuousOn
  set u' := glueDiscs u z (fun _ ↦ ρ) g with hu'_def
  -- On the closed strip, the glued cylinder is `ε`-close to `v`.
  have hstrip : ∀ q : ℂ, q.im ∈ Icc c (c + 1) →
      dist (e (u' (q.re, q.im))) (e (v (q.re, q.im))) < ε := by
    intro q hq
    by_cases hqD : ∃ i, q ∈ closedBall (z i) ρ
    · obtain ⟨i, hqi⟩ := hqD
      rw [hu'_def, glueDiscs_apply_of_mem_closedBall (r := fun _ ↦ ρ) hD hdisj hqi]
      simp only [g, hG i]
      by_cases hqb : q ∈ ball (z i) ((ρ / 2 + ρ) / 2)
      · rw [sphereCutOuter_apply_coe_of_mem_ball _ _ hqb, dist_comm]
        exact (hvp i q hqi).trans_le (hε'.trans (half_le_self hε.le))
      · rw [sphereCutOuter_apply_coe_of_notMem_ball _ _ hqb]
        rw [mem_ball, dist_eq_norm, not_lt] at hqb
        have hq₁ : ρ / 2 ≤ ‖q - z i‖ := by linarith
        have hq₂ : ‖q - z i‖ ≤ ρ := by rwa [mem_closedBall, dist_eq_norm] at hqi
        rw [spherePinch_apply_coe_of_le_of_le h (w i) (hw i) hq₁ hq₂, hwu i q hqi]
        calc _ ≤ _ + _ := dist_triangle_right _ _ (e (p i))
          _ < ε / 2 + ε / 2 :=
            add_lt_add ((hδW _ _ ((hup i q hq₁ hq₂).trans_le (min_le_left _ _))).2 _)
              ((hvp i q hqi).trans_le hε')
          _ = ε := add_halves ε
    · push Not at hqD
      rw [hu'_def, glueDiscs_apply_of_notMem (r := fun _ ↦ ρ) hD hq hqD]
      exact (huv q hq hqD).trans_le (hε'.trans (half_le_self hε.le))
  -- By periodicity in `t`, the glued cylinder is `ε`-close to `v` everywhere.
  have hall : ∀ s (t : I), (u' (s, t), v (s, t)) ∈ W := by
    have key := Periodic.forall_of_forall_mem_Icc
      (p := fun q : ℝ × ℝ ↦ dist (e (u' (q.1, q.2 + c))) (e (v (q.1, q.2 + c))) < ε) one_pos
      (fun q ↦ by
        simp only [add_right_comm _ (1 : ℝ) c, hper', glueDiscs_apply_add_one hD hdisj hper, u'])
      (fun a r hr ↦ hstrip ⟨a, r + c⟩ ⟨by simp [hr.1], by simp; linarith [hr.2]⟩)
    intro s t
    simpa using hεW _ _ (key (s, t - c))
  rw [← ofAsymptotic_eq_ofEquiconnecting_trans h hall (fun θ ↦ hεW _ _ (hax θ))
    (fun θ ↦ hεW _ _ (hby θ)) (continuous_glueDiscs hu hper hD hdisj hg hGu)
    (glueDiscs_apply_zero_eq_apply_one hD hdisj hper) (fun t ↦ tendsto_glueDiscs_atBot (h₀ t))
    (fun t ↦ tendsto_glueDiscs_atTop (h₁ t)) hv hloop' h₀' h₁']
  exact coe_ofAsymptotic_vsub_ofAsymptotic_glueDiscs hper (fun _ ↦ hρ) hD hdisj hg hGu

end SymplecticGeometry.CylinderClass

end
