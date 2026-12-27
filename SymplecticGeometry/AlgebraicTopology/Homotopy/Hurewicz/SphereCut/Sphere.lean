/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.Reparametrization
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Limit
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereRescale
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# A sphere near a sphere `V` off small discs in both charts of the Riemann sphere

Let `X` be compact, `l` an equiconnecting map of `X` on `W`, and `e : X → F` a continuous injective
map into a metric space, through which closeness in `X` is measured. Let `V` be a map from the
Riemann sphere to `X`, `τ` the inversion of the Riemann sphere, which reads the chart at `∞`
(`τ ↑y = OnePoint.invChart.symm y`), and take finitely many points `ζ i`, `i ∈ s`, of the affine
chart and `ξ j`, `j ∈ t`, of the chart at `∞`, all distinct as points of the sphere.

This file shows that for every small enough `ρ > 0` a sphere `w` that is close to `V`, through
`e`, off the discs of radius `ρ / 2` about these points, in their charts, has the spherical class
of `V` plus the classes of its disc pieces: the disc pieces about the points `ζ i` of `w`, and
about the points `ξ j` of `w ∘ τ`, each pinched to the value of `V` at the point on the annulus
`ρ / 2 ≤ ‖y - ·‖ ≤ ρ` and cut along the middle circle of that annulus
(`SymplecticGeometry.exists_pos_sphericalClass_eq_add_sum_sphereCutDisc_spherePinch`). The bound
on the closeness does not depend on `ρ`. The annuli and the cut radius are those of the
statement for one chart, in the namespace `SymplecticGeometry.Floer.Trajectory`,
`exists_pos_forall_eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum`, so
that its disc pieces appear here as they are. This is the step for the root of a tree of
spheres, with bubbling points in both charts, in McDuff and Salamon's proof that the spherical
class is preserved under Gromov convergence, [McDuffSalamon2012], Theorem 5.3.1, stated for maps
of the Riemann sphere.

## Proof

Pinch `w` towards the points `V (ζ i)` on the annuli about the `ζ i` and cut the result along
their middle circles: by the cutting formula
`SymplecticGeometry.sphericalClass_eq_sphereCutOuterFinset_add_sum` the class of `w` is that of
the outer piece `O` plus those of the disc pieces, which are the disc pieces of `w` pinched on one
annulus alone (`SymplecticGeometry.sphereCutDisc_spherePinchFinset`). The inversion `τ` is a
Möbius transformation (`OnePoint.invChart_symm_eq_smul`), so `O ∘ τ` has the class of `O`
(`SymplecticGeometry.sphericalClass_comp_of_mdifferentiable_of_injective`). For small `ρ` the
images under `τ` of the closed discs about the `ξ j` miss the closed discs about the `ζ i`; so
`O ∘ τ` is `w ∘ τ` on the closed discs about the `ξ j`, and it is close to `V ∘ τ` off the discs
of radius `ρ / 2` about them, by the pointwise closeness of the outer piece
(`SymplecticGeometry.exists_pos_dist_sphereCutOuterFinset_spherePinchFinset_lt`). Pinching and
cutting `O ∘ τ` about the `ξ j` in the same way, the outer piece has the class of `V ∘ τ`, which
is that of `V`
(`SymplecticGeometry.exists_pos_sphericalClass_sphereCutOuterFinset_spherePinchFinset`), and the
disc pieces depend only on `O ∘ τ` on the closed discs
(`SymplecticGeometry.sphereCutDisc_spherePinch_congr`), where it is `w ∘ τ`.

## Main results

* `SymplecticGeometry.exists_pos_sphericalClass_eq_add_sum_sphereCutDisc_spherePinch`

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Theorem 5.3.1.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 4.2 (the Hurewicz map).
-/

public section

noncomputable section

open Filter Metric OnePoint Set Topology unitInterval
open scoped Manifold

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X] {W : Set (X × X)} {l : X × X → I → X} {F : Type*}
  [MetricSpace F] {e : X → F} {ι κ : Type*}

/-- For small radii, the closed discs about finitely many distinct points `ζ i` of the affine chart
are pairwise disjoint, those about finitely many distinct points `ξ j` are pairwise disjoint, and
the images under a continuous `τ` of the closed discs about the `ξ j` miss the closed discs about
the `ζ i`, provided that the points `τ ↑(ξ j)` differ from the points `↑(ζ i)`. -/
private theorem eventually_pairwiseDisjoint_closedBall {τ : C(OnePoint ℂ, OnePoint ℂ)}
    {ζ : ι → ℂ} {s : Finset ι} {ξ : κ → ℂ} {t : Finset κ} (hζ : InjOn ζ s) (hξ : InjOn ξ t)
    (hζξ : ∀ i ∈ s, ∀ j ∈ t, (ζ i : OnePoint ℂ) ≠ τ (ξ j)) :
    ∀ᶠ ρ in 𝓝 (0 : ℝ), (s : Set ι).PairwiseDisjoint (fun i => closedBall (ζ i) ρ) ∧
      (t : Set κ).PairwiseDisjoint (fun j => closedBall (ξ j) ρ) ∧
      ∀ i ∈ s, ∀ j ∈ t, ∀ y : ℂ, ‖y - ξ j‖ ≤ ρ → ∀ y' : ℂ, ‖y' - ζ i‖ ≤ ρ →
        τ y ≠ (y' : OnePoint ℂ) := by
  -- distinct centres are more than twice the radius apart
  have hdζ : ∀ᶠ ρ in 𝓝 (0 : ℝ), (s : Set ι).PairwiseDisjoint fun i => closedBall (ζ i) ρ := by
    filter_upwards [TauCeti.eventually_closedBall_subset_and_lt_dist (s.finite_toSet.image ζ)
      (U := fun _ => univ) fun _ _ => univ_mem] with ρ hρ i hi i' hi' hii
    have := hρ.2 _ (mem_image_of_mem ζ hi) _ (mem_image_of_mem ζ hi') fun hzz => hii (hζ hi hi' hzz)
    exact closedBall_disjoint_closedBall (by linarith)
  have hdξ : ∀ᶠ ρ in 𝓝 (0 : ℝ), (t : Set κ).PairwiseDisjoint fun j => closedBall (ξ j) ρ := by
    filter_upwards [TauCeti.eventually_closedBall_subset_and_lt_dist (t.finite_toSet.image ξ)
      (U := fun _ => univ) fun _ _ => univ_mem] with ρ hρ j hj j' hj' hjj
    have := hρ.2 _ (mem_image_of_mem ξ hj) _ (mem_image_of_mem ξ hj') fun hzz => hjj (hξ hj hj' hzz)
    exact closedBall_disjoint_closedBall (by linarith)
  have hsep : ∀ i ∈ s, ∀ j ∈ t, ∀ᶠ ρ in 𝓝 (0 : ℝ), ∀ y : ℂ, ‖y - ξ j‖ ≤ ρ → ∀ y' : ℂ,
      ‖y' - ζ i‖ ≤ ρ → τ y ≠ (y' : OnePoint ℂ) := by
    intro i hi j hj
    obtain ⟨U, hU, U', hU', hUU'⟩ := Filter.disjoint_iff.1 (disjoint_nhds_nhds.2 (hζξ i hi j hj))
    have h₁ : (fun y : ℂ => τ y) ⁻¹' U' ∈ 𝓝 (ξ j) :=
      (τ.continuous.comp continuous_coe).continuousAt.preimage_mem_nhds hU'
    have h₂ : ((↑) : ℂ → OnePoint ℂ) ⁻¹' U ∈ 𝓝 (ζ i) :=
      continuous_coe.continuousAt.preimage_mem_nhds hU
    filter_upwards [eventually_closedBall_subset h₁, eventually_closedBall_subset h₂]
      with ρ hρ₁ hρ₂ y hy y' hy' hyy'
    exact hUU'.ne_of_mem (hρ₂ (mem_closedBall_iff_norm.2 hy'))
      (hρ₁ (mem_closedBall_iff_norm.2 hy)) hyy'.symm
  exact hdζ.and (hdξ.and ((eventually_all_finset s).2 fun i hi =>
    (eventually_all_finset t).2 fun j hj => hsep i hi j hj))

/-- **A sphere close to `V` off small discs in both charts.** Let `X` be compact, `l` an
equiconnecting map of `X` on `W`, `e : X → F` a continuous injective map into a metric space, `V`
a map from the Riemann sphere to `X`, and `τ` the inversion of the Riemann sphere,
`τ ↑y = OnePoint.invChart.symm y`. Let `ζ i`, `i ∈ s`, be points of `ℂ` and `ξ j`, `j ∈ t`,
points of the chart at `∞`, such that the points `↑(ζ i)` and `OnePoint.invChart.symm (ξ j)` of
the sphere are pairwise distinct. There are `ρ₀ > 0` and `ε > 0` with the following property. Let
`0 < ρ ≤ ρ₀`, and let `w` be a map with `dist (e (w p)) (e (V p)) < ε` at every point `p` outside
the images of the discs `ball (ζ i) (ρ / 2)` under the inclusion of `ℂ` and of the discs
`ball (ξ j) (ρ / 2)` under `OnePoint.invChart.symm`. Then `w` is `W`-close to `V (ζ i)` on the
annulus `ρ / 2 ≤ ‖y - ζ i‖ ≤ ρ`, `w ∘ τ` is `W`-close to `V (OnePoint.invChart.symm (ξ j))` on
the annulus `ρ / 2 ≤ ‖y - ξ j‖ ≤ ρ`, and the spherical class of `w` is that of `V` plus the
classes of the disc pieces of `w` about the points `ζ i` and of `w ∘ τ` about the points `ξ j`,
each pinched to that value of `V` on its annulus and cut along the middle circle. -/
theorem exists_pos_sphericalClass_eq_add_sum_sphereCutDisc_spherePinch [CompactSpace X]
    (h : TauCeti.IsEquiconnecting W l) (he : Continuous e) (he' : Function.Injective e)
    (V : C(OnePoint ℂ, X)) {τ : C(OnePoint ℂ, OnePoint ℂ)}
    (hτ : ∀ y : ℂ, τ y = invChart.symm y) (ζ : ι → ℂ) (s : Finset ι) (ξ : κ → ℂ)
    (t : Finset κ) (hζ : InjOn ζ s) (hξ : InjOn ξ t)
    (hζξ : ∀ i ∈ s, ∀ j ∈ t, (ζ i : OnePoint ℂ) ≠ invChart.symm (ξ j)) :
    ∃ ρ₀ > 0, ∃ ε > 0, ∀ (ρ : ℝ) (hρ : 0 < ρ), ρ ≤ ρ₀ → ∀ w : C(OnePoint ℂ, X),
      (∀ p, (∀ i ∈ s, p ∉ ((↑) : ℂ → OnePoint ℂ) '' ball (ζ i) (ρ / 2)) →
        (∀ j ∈ t, p ∉ invChart.symm '' ball (ξ j) (ρ / 2)) → dist (e (w p)) (e (V p)) < ε) →
      ∃ (hw : ∀ i ∈ s, ∀ y : ℂ, ρ / 2 ≤ ‖y - ζ i‖ → ‖y - ζ i‖ ≤ ρ → (w y, V (ζ i)) ∈ W)
        (hw' : ∀ j ∈ t, ∀ y : ℂ, ρ / 2 ≤ ‖y - ξ j‖ → ‖y - ξ j‖ ≤ ρ →
          (w.comp τ y, V (invChart.symm (ξ j))) ∈ W),
        sphericalClass w = sphericalClass V +
          ∑ i : s, sphericalClass (sphereCutDisc
            (spherePinch h w (ζ i) (ρ / 2) ρ (V (ζ i)) (hw i i.property)) (ζ i)
            ((ρ / 2 + ρ) / 2) (V (ζ i)) (by positivity) fun _ hy =>
              spherePinch_apply_coe_of_mem_sphere h w _ (half_lt_self hρ) hy) +
          ∑ j : t, sphericalClass (sphereCutDisc
            (spherePinch h (w.comp τ) (ξ j) (ρ / 2) ρ (V (invChart.symm (ξ j)))
              (hw' j j.property)) (ξ j) ((ρ / 2 + ρ) / 2) (V (invChart.symm (ξ j)))
            (by positivity) fun _ hy =>
              spherePinch_apply_coe_of_mem_sphere h (w.comp τ) _ (half_lt_self hρ) hy) := by
  -- `τ` is the Möbius transformation `z ↦ 1 / z`
  set g : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero
    (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) (by simp)
  have hτg : (τ : OnePoint ℂ → OnePoint ℂ) = fun p => g • p :=
    denseRange_coe.equalizer τ.continuous (continuous_const_smul g)
      (funext fun y => (hτ y).trans (invChart_symm_eq_smul y))
  have hτinj : Function.Injective τ := by
    rw [hτg]
    exact MulAction.injective g
  have hτclass : ∀ v : C(OnePoint ℂ, X), sphericalClass (v.comp τ) = sphericalClass v :=
    sphericalClass_comp_of_mdifferentiable_of_injective (by
      rw [hτg]
      exact (contMDiff_const_smul g : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ⊤ fun p : OnePoint ℂ => g • p)
        |>.mdifferentiable (by simp)) hτinj
  -- the constants
  obtain ⟨ρ₂, hρ₂, ε₂, hε₂, H₂⟩ :=
    exists_pos_sphericalClass_sphereCutOuterFinset_spherePinchFinset h he he' (V.comp τ) ξ t
  obtain ⟨ρ₁, hρ₁, ε₁, hε₁, H₁⟩ :=
    exists_pos_dist_sphereCutOuterFinset_spherePinchFinset_lt h he he' V ζ s hε₂
  obtain ⟨δ, hδ, hδd⟩ := Metric.eventually_nhds_iff.1 (eventually_pairwiseDisjoint_closedBall hζ hξ
    (τ := τ) fun i hi j hj => by rw [hτ]; exact hζξ i hi j hj)
  refine ⟨min (min ρ₁ ρ₂) (δ / 2), lt_min (lt_min hρ₁ hρ₂) (half_pos hδ), ε₁, hε₁,
    fun ρ hρ hρ₀ w hwV => ?_⟩
  have hρρ₁ : ρ ≤ ρ₁ := hρ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρρ₂ : ρ ≤ ρ₂ := hρ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨hdζ, hdξ, hsep⟩ := hδd (y := ρ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hρ]
    linarith [min_le_right (min ρ₁ ρ₂) (δ / 2)])
  have hρ2 : ρ / 2 < ρ := half_lt_self hρ
  -- `w` is close to `V` on the annuli about the points `ζ i`
  have hann : ∀ i ∈ s, ∀ y : ℂ, (fun _ => ρ / 2) i ≤ ‖y - ζ i‖ → ‖y - ζ i‖ ≤ (fun _ => ρ) i →
      dist (e (w y)) (e (V y)) < ε₁ := by
    intro i hi y hy₁ hy₂
    refine hwV y (fun i' hi' ⟨y', hy', hyy'⟩ => ?_) fun j hj ⟨y', hy', hyy'⟩ => ?_
    · rw [coe_injective hyy', mem_ball_iff_norm] at hy'
      by_cases hii : i' = i
      · subst hii
        exact hy₁.not_gt hy'
      · exact (hdζ (Finset.mem_coe.2 hi') (Finset.mem_coe.2 hi) hii).notMem_of_mem_right
          (mem_closedBall_iff_norm.2 hy₂) (mem_closedBall_iff_norm.2 (by linarith))
    · rw [← hτ] at hyy'
      exact hsep i hi j hj y' (by linarith [mem_ball_iff_norm.1 hy']) y hy₂ hyy'
  obtain ⟨hw, hO⟩ := H₁ (fun _ => ρ / 2) (fun _ => ρ) (fun _ _ => ⟨hρ2, hρρ₁⟩) hdζ w hann
  set Pw := spherePinchFinset h w ζ (fun _ => ρ / 2) (fun _ => ρ) (fun i => V (ζ i)) s hw hdζ
  have hm0 : 0 ≤ (ρ / 2 + ρ) / 2 := by positivity
  have hmρ : (ρ / 2 + ρ) / 2 < ρ := by linarith
  have hPw : ∀ i ∈ s, ∀ y ∈ sphere (ζ i) ((ρ / 2 + ρ) / 2), Pw y = V (ζ i) := fun _ hi _ hy =>
    spherePinchFinset_apply_coe_of_mem_sphere h _ hw hdζ hi hρ2 hy
  have hdm : (s : Set ι).PairwiseDisjoint fun i => closedBall (ζ i) ((ρ / 2 + ρ) / 2) :=
    hdζ.mono_on fun _ _ => closedBall_subset_closedBall hmρ.le
  set O := sphereCutOuterFinset Pw ζ (fun _ => (ρ / 2 + ρ) / 2) (fun i => V (ζ i)) s hPw hdm
  -- off the closed discs about the points `ζ i`, the outer piece `O` is `w`
  have hOw : ∀ q : OnePoint ℂ, (∀ i ∈ s, q ∉ ((↑) : ℂ → OnePoint ℂ) '' closedBall (ζ i) ρ) →
      O q = w q := by
    intro q hq
    induction q using OnePoint.rec with
    | infty => simp [O, Pw]
    | coe y =>
      have hy : ∀ i ∈ s, ρ < ‖y - ζ i‖ := fun i hi =>
        not_le.1 fun hy => hq i hi (mem_image_of_mem _ (mem_closedBall_iff_norm.2 hy))
      rw [sphereCutOuterFinset_apply_coe_of_notMem_ball _ _ _ fun i hi hyi =>
          (mem_ball_iff_norm.1 hyi).not_ge (hmρ.trans (hy i hi)).le,
        spherePinchFinset_apply_coe_of_le_or_le h w hw hdζ fun i hi => Or.inr (hy i hi).le]
  -- `O ∘ τ` is close to `V ∘ τ` off the discs about the points `ξ j`
  have hOτ : ∀ p, (∀ j ∈ t, p ∉ ((↑) : ℂ → OnePoint ℂ) '' ball (ξ j) (ρ / 2)) →
      dist (e (O.comp τ p)) (e (V.comp τ p)) < ε₂ := by
    intro p hp
    refine hO (τ p) (or_iff_not_imp_left.2 fun hA => hwV (τ p) (fun i hi hi' => hA ⟨i, hi,
      image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall hρ2.le)) hi'⟩)
      fun j hj ⟨y', hy', hyy'⟩ => hp j hj ⟨y', hy', hτinj ((hτ y').trans hyy')⟩)
  obtain ⟨hwO, hclass⟩ := H₂ (fun _ => ρ / 2) (fun _ => ρ) (fun _ _ => ⟨by positivity, hρ2, hρρ₂⟩)
    hdξ (O.comp τ) hOτ
  -- on the closed discs about the points `ξ j`, `O ∘ τ` is `w ∘ τ`
  have hOτw : ∀ j ∈ t, ∀ y ∈ closedBall (ξ j) ρ, O.comp τ y = w.comp τ y := fun j hj y hy =>
    hOw (τ y) fun i hi ⟨y', hy', hyy'⟩ =>
      hsep i hi j hj y (mem_closedBall_iff_norm.1 hy) y' (mem_closedBall_iff_norm.1 hy') hyy'.symm
  have hw' : ∀ j ∈ t, ∀ y : ℂ, ρ / 2 ≤ ‖y - ξ j‖ → ‖y - ξ j‖ ≤ ρ →
      (w.comp τ y, V (invChart.symm (ξ j))) ∈ W := fun j hj y hy₁ hy₂ => by
    rw [← hOτw j hj y (mem_closedBall_iff_norm.2 hy₂), ← hτ]
    exact hwO j hj y hy₁ hy₂
  refine ⟨hw, hw', ?_⟩
  -- the cutting formula about the points `ζ i`
  have hcut₁ := sphericalClass_eq_sphereCutOuterFinset_add_sum Pw s hPw (fun _ _ => hm0) hdm
  -- the cutting formula about the points `ξ j`
  set PO := spherePinchFinset h (O.comp τ) ξ (fun _ => ρ / 2) (fun _ => ρ)
    (fun j => V.comp τ (ξ j)) t hwO hdξ
  have hPO : ∀ j ∈ t, ∀ y ∈ sphere (ξ j) ((ρ / 2 + ρ) / 2), PO y = V.comp τ (ξ j) :=
    fun _ hj _ hy => spherePinchFinset_apply_coe_of_mem_sphere h _ hwO hdξ hj hρ2 hy
  have hcut₂ := sphericalClass_eq_sphereCutOuterFinset_add_sum PO t hPO (fun _ _ => hm0)
    (hdξ.mono_on fun _ _ => closedBall_subset_closedBall hmρ.le)
  rw [hclass, hτclass, sphericalClass_spherePinchFinset, hτclass] at hcut₂
  rw [sphericalClass_spherePinchFinset] at hcut₁
  rw [hcut₁, hcut₂, add_right_comm, ← Finset.univ_eq_attach, ← Finset.univ_eq_attach]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) ?_
  · refine Fintype.sum_congr _ _ fun i => congrArg sphericalClass ?_
    exact sphereCutDisc_spherePinchFinset h w hw hdζ i.property hm0 hmρ.le _ _
  · refine Fintype.sum_congr _ _ fun j => congrArg sphericalClass ?_
    have hval : V.comp τ (ξ j) = V (invChart.symm (ξ j)) := by
      rw [ContinuousMap.comp_apply, hτ]
    -- change the value of the pinch from `(V ∘ τ) (ξ j)` to `V (invChart.symm (ξ j))`
    have hc : ∀ (c₁ c₂ : X) (_ : c₁ = c₂) hw₁ hw₂ h₁ h₂,
        sphereCutDisc (spherePinch h (w.comp τ) (ξ j) (ρ / 2) ρ c₁ hw₁) (ξ j) ((ρ / 2 + ρ) / 2)
          c₁ hm0 h₁ =
        sphereCutDisc (spherePinch h (w.comp τ) (ξ j) (ρ / 2) ρ c₂ hw₂) (ξ j) ((ρ / 2 + ρ) / 2)
          c₂ hm0 h₂ := by
      rintro c₁ c₂ rfl _ _ _ _
      rfl
    rw [sphereCutDisc_spherePinchFinset h (O.comp τ) hwO hdξ j.property hm0 hmρ.le _
        fun _ hy => spherePinch_apply_coe_of_mem_sphere h _ (hwO j j.property) hρ2 hy,
      ← sphereCutDisc_spherePinch_congr h (w := O.comp τ) (w' := w.comp τ) (hwO j j.property)
        (fun y hy₁ hy₂ => by
          rw [← hOτw j j.property y (mem_closedBall_iff_norm.2 hy₂)]
          exact hwO j j.property y hy₁ hy₂)
        (fun y hy => (hOτw j j.property y hy).symm) hm0 hmρ.le _
        fun _ hy => spherePinch_apply_coe_of_mem_sphere h _ _ hρ2 hy]
    exact hc _ _ hval _ _ _ _

end SymplecticGeometry

end
