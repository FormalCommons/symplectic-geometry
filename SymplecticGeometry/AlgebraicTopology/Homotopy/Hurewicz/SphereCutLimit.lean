/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
import SymplecticGeometry.Topology.Homotopy.Equiconnecting
import SymplecticGeometry.Topology.UniformSpace.Compact

/-!
# The outer piece of a pinched and cut sphere near a given sphere

Let `X` be compact, `l` an equiconnecting map of `X` on `W`, and `e : X → F` a continuous injective
map into a metric space, through which closeness in `X` is measured. Let `V` be a map from the
Riemann sphere to `X`, and `z i`, `i ∈ s`, finitely many points of `ℂ`.

Pinch a sphere `w` towards the point `V (z i)` on annuli `ρ₁ i ≤ ‖y - z i‖ ≤ ρ₂ i`
(`SymplecticGeometry.spherePinchFinset`) and cut the result along the middle circles of the annuli
(`SymplecticGeometry.sphereCutOuterFinset`), on which it is `V (z i)`. The outer piece forgets
what `w` does inside the circles. This file shows that its spherical class is that of `V` as soon
as `w` is `ε`-close to `V`, through `e`, off the inner discs `ball (z i) (ρ₁ i)`, provided that
the annuli are small enough for `V` to stay near `V (z i)` on them; the bound `ε` depends on `V`,
the points `z i`, `e` and `l` only
(`SymplecticGeometry.exists_pos_sphericalClass_sphereCutOuterFinset_spherePinchFinset`).
In particular this holds eventually along a filter when maps `Vₙ` converge to `V` uniformly
there, through `e`, whatever the maps `Vₙ` do inside the inner discs
(`SymplecticGeometry.exists_pos_eventually_sphericalClass_sphereCutOuterFinset_spherePinchFinset`).

## Proof

Pinch and cut `V` in the same way. Its disc pieces stay near the points `V (z i)`, so they have
spherical class `0` (`SymplecticGeometry.sphericalClass_eq_zero_of_isEquiconnecting`), and the
cutting formula `SymplecticGeometry.sphericalClass_eq_sphereCutOuterFinset_add_sum` gives the
outer piece of the pinched `V` the class of the pinched `V`, which is that of `V`
(`SymplecticGeometry.sphericalClass_sphereCutOuterFinset_of_isEquiconnecting`). The outer pieces
of `w` and of `V` are both `V (z i)` inside the middle circles; on the outer halves of the
annuli both stay near `V (z i)`, since the connecting paths of `l` between close points stay
close to their endpoint
(`TauCeti.IsEquiconnecting.exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt`); and off the
annuli they are `w` and `V`. So the two outer pieces are close everywhere, hence homotopic along
the connecting paths (`TauCeti.IsEquiconnecting.homotopicRel`), and they have the same class.

## Main results

* `SymplecticGeometry.sphericalClass_sphereCutOuterFinset_of_isEquiconnecting`: cutting a sphere
  along circles of discs on which it stays `W`-close to the points `c i` does not change its
  spherical class.
* `SymplecticGeometry.exists_pos_sphericalClass_sphereCutOuterFinset_spherePinchFinset`: the
  outer piece of the pinched and cut `w` has the spherical class of `V` when `w` is `ε`-close to
  `V` off the inner discs.
* `SymplecticGeometry.exists_pos_eventually_sphericalClass_sphereCutOuterFinset_spherePinchFinset`:
  the outer piece of the pinched and cut `Vₙ` has the spherical class of `V` eventually along
  the filter.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 4.2 (the Hurewicz map).
* J. Dugundji, *Locally equiconnected spaces and absolute neighborhood retracts*, Fund. Math. 57
  (1965), 187–193.
-/

public section

noncomputable section

open Filter Metric OnePoint Set Topology unitInterval

namespace SymplecticGeometry

/-- **Cutting along discs where a sphere stays near the cut values keeps its class.** Let `l` be
an equiconnecting map of `X` on `W`, and let the closed discs `closedBall (z i) (r i)`, `i ∈ s`,
with `r i ≥ 0`, be pairwise disjoint. If `w` takes the value `c i` on the circle
`sphere (z i) (r i)` and `(w y, c i) ∈ W` on the closed disc, for each `i ∈ s`, then the outer map
of `w` along these circles has the spherical class of `w`. -/
theorem sphericalClass_sphereCutOuterFinset_of_isEquiconnecting {X : Type} [TopologicalSpace X]
    {W : Set (X × X)} {l : X × X → I → X} (hW : TauCeti.IsEquiconnecting W l)
    (w : C(OnePoint ℂ, X)) {ι : Type*} {z : ι → ℂ} {r : ι → ℝ} {c : ι → X} {s : Finset ι}
    (h : ∀ i ∈ s, ∀ y ∈ sphere (z i) (r i), w y = c i)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r i)) (hr : ∀ i ∈ s, 0 ≤ r i)
    (hc : ∀ i ∈ s, ∀ y ∈ closedBall (z i) (r i), (w y, c i) ∈ W) :
    sphericalClass (sphereCutOuterFinset w z r c s h hd) = sphericalClass w := by
  classical
  -- the cutting formula asks for its hypotheses at every index, so extend `r` and `c` off `s` by
  -- the circle of radius `0` and the value of `w` at its centre
  set r' : ι → ℝ := fun i => if i ∈ s then r i else 0
  set c' : ι → X := fun i => if i ∈ s then c i else w (z i)
  have h' : ∀ i, ∀ y ∈ sphere (z i) (r' i), w y = c' i := by
    intro i y hy
    by_cases hi : i ∈ s
    · simp only [r', c', hi, ite_true] at hy ⊢
      exact h i hi y hy
    · simp only [r', c', hi, ite_false, sphere_zero, mem_singleton_iff] at hy ⊢
      rw [hy]
  have hr' : ∀ i, 0 ≤ r' i := fun i => by
    by_cases hi : i ∈ s
    · simpa [r', hi] using hr i hi
    · simp [r', hi]
  have hd' : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (r' i) :=
    fun i hi j hj hij => by
      simpa only [Function.onFun, r', Finset.mem_coe.1 hi, Finset.mem_coe.1 hj, ite_true] using
        hd hi hj hij
  have hout : sphereCutOuterFinset w z r' c' s (fun i _ => h' i) hd' =
      sphereCutOuterFinset w z r c s h hd := by
    ext p
    induction p with
    | infty => simp
    | coe y =>
      by_cases hy : ∃ i ∈ s, y ∈ ball (z i) (r i)
      · obtain ⟨i, hi, hyi⟩ := hy
        rw [sphereCutOuterFinset_apply_coe_of_mem_ball _ _ _ hi hyi,
          sphereCutOuterFinset_apply_coe_of_mem_ball _ _ _ hi (by simpa [r', hi] using hyi)]
        simp [c', hi]
      · push Not at hy
        rw [sphereCutOuterFinset_apply_coe_of_notMem_ball _ _ _ hy,
          sphereCutOuterFinset_apply_coe_of_notMem_ball _ _ _ fun i hi => by
            simpa [r', hi] using hy i hi]
  have hdisc :
      ∀ i ∈ s, sphericalClass (sphereCutDisc w (z i) (r' i) (c' i) (hr' i) (h' i)) = 0 := by
    intro i hi
    refine sphericalClass_eq_zero_of_isEquiconnecting hW (c := c' i) fun p => ?_
    induction p with
    | infty => rw [sphereCutDisc_apply_infty]; exact hW.mk_self_mem _
    | coe y =>
      rcases le_or_gt ‖y‖ 1 with hy | hy
      · rw [sphereCutDisc_apply_coe_of_norm_le_one _ _ hy]
        simp only [c', r', hi, ite_true]
        refine hc i hi _ ?_
        simpa [dist_eq_norm, Complex.norm_real, abs_of_nonneg (hr i hi)] using
          mul_le_of_le_one_right (hr i hi) hy
      · rw [sphereCutDisc_apply_coe_of_one_lt_norm _ _ hy]
        exact hW.mk_self_mem _
  have key := sphericalClass_eq_sphereCutOuterFinset_add_sum w s h' hr' hd'
  rw [Finset.sum_eq_zero hdisc, add_zero, hout] at key
  exact key.symm

section Limit

variable {X : Type} [TopologicalSpace X] {W : Set (X × X)} {l : X × X → I → X} {F : Type*}
  [MetricSpace F] {e : X → F} {ι : Type*} {z : ι → ℂ} {ρ₁ ρ₂ : ι → ℝ} {c : ι → X}
  {s : Finset ι}

/-- Where a sphere is `δ`-close to `c i` on the closed ball of radius `ρ₂ i`, the sphere pinched
on the annuli stays `ε`-close to `c i`, when connecting paths between `δ`-close points stay
`ε`-close to their endpoint and `y` lies outside the closed balls of the other indices. -/
private theorem dist_spherePinchFinset_lt (h : TauCeti.IsEquiconnecting W l) {δ ε : ℝ}
    (hδ : ∀ a b, dist (e a) (e b) < δ → (a, b) ∈ W ∧ ∀ t, dist (e (l (a, b) t)) (e b) < ε)
    (w : C(OnePoint ℂ, X))
    (hw : ∀ i ∈ s, ∀ y : ℂ, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, c i) ∈ W)
    (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i)) {i : ι} (hi : i ∈ s)
    {y : ℂ} (hy : ‖y - z i‖ ≤ ρ₂ i) (hfar : ∀ j ∈ s, j ≠ i → ρ₂ j < ‖y - z j‖)
    (hwy : dist (e (w y)) (e (c i)) < δ) :
    dist (e (spherePinchFinset h w z ρ₁ ρ₂ c s hw hd y)) (e (c i)) < ε := by
  rcases le_or_gt (ρ₁ i) ‖y - z i‖ with h₁ | h₁
  · rw [spherePinchFinset_apply_coe_of_le_of_le h w hw hd hi h₁ hy]
    exact (hδ _ _ hwy).2 _
  · have hoff : ∀ j ∈ s, ‖y - z j‖ ≤ ρ₁ j ∨ ρ₂ j ≤ ‖y - z j‖ := fun j hj => by
      by_cases hji : j = i
      · subst hji
        exact Or.inl h₁.le
      · exact Or.inr (hfar j hj hji).le
    rw [spherePinchFinset_apply_coe_of_le_or_le h w hw hd hoff]
    have := (hδ _ _ hwy).2 0
    rwa [h.apply_zero _ (hδ _ _ hwy).1] at this

/-- **The outer piece of a pinched and cut sphere keeps the class of a nearby sphere.** Let `X`
be compact, `l` an equiconnecting map of `X` on `W`, `e : X → F` a continuous injective map into a
metric space, `V` a map from the Riemann sphere to `X`, and `z i`, `i ∈ s`, finitely many points
of `ℂ`. There are `ρ > 0` and `ε > 0` with the following property. Take radii with
`0 ≤ ρ₁ i < ρ₂ i ≤ ρ` and pairwise disjoint closed discs `closedBall (z i) (ρ₂ i)`, and a map `w`
with `dist (e (w p)) (e (V p)) < ε` at every point `p` off the open discs `ball (z i) (ρ₁ i)`.
Then `w` is `W`-close to `V (z i)` on the annulus `ρ₁ i ≤ ‖y - z i‖ ≤ ρ₂ i`, and the outer piece
of `w` pinched towards `V (z i)` on these annuli (`SymplecticGeometry.spherePinchFinset`) and cut
along their middle circles (`SymplecticGeometry.sphereCutOuterFinset`) has the spherical class of
`V`. -/
theorem exists_pos_sphericalClass_sphereCutOuterFinset_spherePinchFinset
    [CompactSpace X] (h : TauCeti.IsEquiconnecting W l)
    (he : Continuous e) (he' : Function.Injective e)
    (V : C(OnePoint ℂ, X)) (z : ι → ℂ) (s : Finset ι) :
    ∃ ρ > 0, ∃ ε > 0, ∀ (ρ₁ ρ₂ : ι → ℝ) (hρ : ∀ i ∈ s, 0 ≤ ρ₁ i ∧ ρ₁ i < ρ₂ i ∧ ρ₂ i ≤ ρ)
      (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i))
      (w : C(OnePoint ℂ, X)),
      (∀ p, (∀ i ∈ s, p ∉ ((↑) : ℂ → OnePoint ℂ) '' ball (z i) (ρ₁ i)) →
        dist (e (w p)) (e (V p)) < ε) →
      ∃ hw : ∀ i ∈ s, ∀ y : ℂ, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, V (z i)) ∈ W,
        sphericalClass (sphereCutOuterFinset
          (spherePinchFinset h w z ρ₁ ρ₂ (fun i => V (z i)) s hw hd) z
          (fun i => (ρ₁ i + ρ₂ i) / 2) (fun i => V (z i)) s
          (fun _ hi _ hy => spherePinchFinset_apply_coe_of_mem_sphere h _ hw hd hi (hρ _ hi).2.1 hy)
          (hd.mono_on fun i hi => closedBall_subset_closedBall (by linarith [(hρ i hi).2.1]))) =
          sphericalClass V := by
  obtain ⟨ε₀, hε₀, hε₀W⟩ := exists_pos_forall_dist_lt_imp_mem_of_mem_nhdsSet
    (h.isOpen.mem_nhdsSet.2 h.diagonal_subset) he he'
  obtain ⟨δ, hδ, hδl⟩ :=
    h.exists_pos_forall_dist_lt_imp_mem_and_dist_apply_lt he he' (half_pos hε₀)
  -- `ρ` is small enough for `V` to stay `δ / 2`-close to `V (z i)` on `closedBall (z i) ρ`
  have hcont : ∀ i ∈ s, ∀ᶠ ρ in 𝓝[>] (0 : ℝ),
      ∀ y : ℂ, ‖y - z i‖ ≤ ρ → dist (e (V y)) (e (V (z i))) < δ / 2 := by
    intro i _
    obtain ⟨r, hr, hr'⟩ := Metric.continuousAt_iff.1
      (he.comp (V.continuous.comp continuous_coe)).continuousAt (δ / 2) (half_pos hδ)
    filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hr)] with ρ hρ y hy
    exact hr' (by rw [dist_eq_norm]; linarith)
  obtain ⟨ρ, hρV, hρ0⟩ := (((eventually_all_finset s).2 hcont).and self_mem_nhdsWithin).exists
  refine ⟨ρ, hρ0, min (δ / 2) ε₀, by positivity, fun ρ₁ ρ₂ hρ hd w hn => ?_⟩
  -- a point of a closed ball of the family lies outside the closed balls of the other indices
  have hfar : ∀ i ∈ s, ∀ y : ℂ, ‖y - z i‖ ≤ ρ₂ i → ∀ j ∈ s, j ≠ i → ρ₂ j < ‖y - z j‖ :=
    fun i hi y hy j hj hji => by
      have := (hd (Finset.mem_coe.2 hj) (Finset.mem_coe.2 hi) hji).notMem_of_mem_right
        (mem_closedBall_iff_norm.2 hy)
      rwa [mem_closedBall_iff_norm, not_le] at this
  -- a point outside the inner discs is one where `w` is close to `V`
  have hmem : ∀ y : ℂ, (∀ j ∈ s, ρ₁ j ≤ ‖y - z j‖) →
      ∀ i ∈ s, (y : OnePoint ℂ) ∉ ((↑) : ℂ → OnePoint ℂ) '' ball (z i) (ρ₁ i) :=
    fun y hy i hi ⟨y', hy', hyy'⟩ => by
      rw [coe_injective hyy', mem_ball, dist_eq_norm] at hy'
      exact (hy i hi).not_gt hy'
  -- on the annulus `i`, both `V` and `w` are `δ`-close to `V (z i)`
  have hV₁ : ∀ i ∈ s, ∀ y : ℂ, ‖y - z i‖ ≤ ρ₂ i → dist (e (V y)) (e (V (z i))) < δ :=
    fun i hi y hy => (hρV i hi y (hy.trans (hρ i hi).2.2)).trans (half_lt_self hδ)
  have hw₀ : ∀ i ∈ s, ∀ y : ℂ, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i →
      dist (e (w y)) (e (V (z i))) < δ := by
    intro i hi y hy₁ hy₂
    have hy := hmem y fun j hj => by
      by_cases hji : j = i
      · exact hji ▸ hy₁
      · exact (hρ j hj).2.1.le.trans (hfar i hi y hy₂ j hj hji).le
    calc dist (e (w y)) (e (V (z i)))
        ≤ dist (e (w y)) (e (V y)) + dist (e (V y)) (e (V (z i))) := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 :=
          add_lt_add_of_lt_of_lt ((hn _ hy).trans_le (min_le_left _ _))
            (hρV i hi y (hy₂.trans (hρ i hi).2.2))
      _ = δ := add_halves δ
  have hw : ∀ i ∈ s, ∀ y : ℂ, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (w y, V (z i)) ∈ W :=
    fun i hi y hy₁ hy₂ => (hδl _ _ (hw₀ i hi y hy₁ hy₂)).1
  have hwV : ∀ i ∈ s, ∀ y : ℂ, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i → (V y, V (z i)) ∈ W :=
    fun i hi y _ hy₂ => (hδl _ _ (hV₁ i hi y hy₂)).1
  refine ⟨hw, ?_⟩
  set c : ι → X := fun i => V (z i)
  set m : ι → ℝ := fun i => (ρ₁ i + ρ₂ i) / 2
  have hm : ∀ i ∈ s, ρ₁ i ≤ m i ∧ m i ≤ ρ₂ i := fun i hi => by
    constructor <;> simp only [m] <;> linarith [(hρ i hi).2.1]
  have hdm : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (m i) :=
    hd.mono_on fun i hi => closedBall_subset_closedBall (hm i hi).2
  set P := spherePinchFinset h V z ρ₁ ρ₂ c s hwV hd
  set Pw := spherePinchFinset h w z ρ₁ ρ₂ c s hw hd
  have hP : ∀ i ∈ s, ∀ y ∈ sphere (z i) (m i), P y = c i := fun _ hi _ hy =>
    spherePinchFinset_apply_coe_of_mem_sphere h _ hwV hd hi (hρ _ hi).2.1 hy
  have hPw : ∀ i ∈ s, ∀ y ∈ sphere (z i) (m i), Pw y = c i := fun _ hi _ hy =>
    spherePinchFinset_apply_coe_of_mem_sphere h _ hw hd hi (hρ _ hi).2.1 hy
  -- the outer pieces of `Pw` and `P` are `W`-close everywhere
  have hclose : ∀ p, (sphereCutOuterFinset Pw z m c s hPw hdm p,
      sphereCutOuterFinset P z m c s hP hdm p) ∈ W := by
    intro p
    induction p with
    | infty =>
      simp only [sphereCutOuterFinset_apply_infty, Pw, P, spherePinchFinset_apply_infty]
      refine hε₀W _ _ ?_
      exact (hn ∞ fun i _ ⟨y, _, hy⟩ => coe_ne_infty y hy).trans_le (min_le_right _ _)
    | coe y =>
      by_cases hb : ∃ i ∈ s, y ∈ ball (z i) (m i)
      · obtain ⟨i, hi, hyi⟩ := hb
        rw [sphereCutOuterFinset_apply_coe_of_mem_ball _ _ _ hi hyi,
          sphereCutOuterFinset_apply_coe_of_mem_ball _ _ _ hi hyi]
        exact h.mk_self_mem _
      push Not at hb
      rw [sphereCutOuterFinset_apply_coe_of_notMem_ball _ _ _ hb,
        sphereCutOuterFinset_apply_coe_of_notMem_ball _ _ _ hb]
      by_cases hA : ∃ i ∈ s, ‖y - z i‖ ≤ ρ₂ i
      · obtain ⟨i, hi, hy₂⟩ := hA
        have hy₁ : ρ₁ i ≤ ‖y - z i‖ := by
          have := hb i hi
          rw [mem_ball, dist_eq_norm, not_lt] at this
          exact (hm i hi).1.trans this
        refine hε₀W _ _ ((dist_triangle_right _ _ (e (c i))).trans_lt ?_)
        linarith [dist_spherePinchFinset_lt h hδl w hw hd hi hy₂ (hfar i hi y hy₂)
            (hw₀ i hi y hy₁ hy₂),
          dist_spherePinchFinset_lt h hδl V hwV hd hi hy₂ (hfar i hi y hy₂) (hV₁ i hi y hy₂)]
      · push Not at hA
        have hoff : ∀ i ∈ s, ‖y - z i‖ ≤ ρ₁ i ∨ ρ₂ i ≤ ‖y - z i‖ :=
          fun i hi => Or.inr (hA i hi).le
        rw [spherePinchFinset_apply_coe_of_le_or_le h _ hw hd hoff,
          spherePinchFinset_apply_coe_of_le_or_le h _ hwV hd hoff]
        refine hε₀W _ _ ?_
        exact (hn _ (hmem y fun j hj => ((hρ j hj).2.1.trans (hA j hj)).le)).trans_le
          (min_le_right _ _)
  -- the disc pieces of `P` are `W`-close to the points `c i`
  have hPc : ∀ i ∈ s, ∀ y ∈ closedBall (z i) (m i), (P y, c i) ∈ W := fun i hi y hy => by
    have hy₂ : ‖y - z i‖ ≤ ρ₂ i := (mem_closedBall_iff_norm.1 hy).trans (hm i hi).2
    exact hε₀W _ _ ((dist_spherePinchFinset_lt h hδl V hwV hd hi hy₂ (hfar i hi y hy₂)
      (hV₁ i hi y hy₂)).trans (half_lt_self hε₀))
  calc sphericalClass (sphereCutOuterFinset Pw z m c s hPw hdm)
      = sphericalClass (sphereCutOuterFinset P z m c s hP hdm) :=
        sphericalClass_eq_of_homotopic (h.homotopicRel hclose).homotopic
    _ = sphericalClass P := sphericalClass_sphereCutOuterFinset_of_isEquiconnecting h P hP hdm
        (fun i hi => (hρ i hi).1.trans (hm i hi).1) hPc
    _ = sphericalClass V := sphericalClass_spherePinchFinset h V hwV hd

/-- **The outer piece of a pinched and cut sphere keeps the class of a uniform limit.** Let `X`
be compact, `l` an equiconnecting map of `X` on `W`, `e : X → F` a continuous injective map into a
metric space, `V` a map from the Riemann sphere to `X`, and `z i`, `i ∈ s`, finitely many points
of `ℂ`. There is `ρ > 0` with the following property. Take radii with
`0 ≤ ρ₁ i < ρ₂ i ≤ ρ` and pairwise disjoint closed discs `closedBall (z i) (ρ₂ i)`, and maps
`Vₙ` that converge to `V` uniformly, through `e`, off the open discs `ball (z i) (ρ₁ i)`. Then
for `n` eventually along the filter `p`, the map `Vₙ` is `W`-close to `V (z i)` on the annulus
`ρ₁ i ≤ ‖y - z i‖ ≤ ρ₂ i`, and the outer piece of `Vₙ` pinched towards `V (z i)` on these annuli
(`SymplecticGeometry.spherePinchFinset`) and cut along their middle circles
(`SymplecticGeometry.sphereCutOuterFinset`) has the spherical class of `V`. -/
theorem exists_pos_eventually_sphericalClass_sphereCutOuterFinset_spherePinchFinset
    [CompactSpace X] {α : Type*} {p : Filter α} (h : TauCeti.IsEquiconnecting W l)
    (he : Continuous e) (he' : Function.Injective e)
    (V : C(OnePoint ℂ, X)) (z : ι → ℂ) (s : Finset ι) :
    ∃ ρ > 0, ∀ (ρ₁ ρ₂ : ι → ℝ) (hρ : ∀ i ∈ s, 0 ≤ ρ₁ i ∧ ρ₁ i < ρ₂ i ∧ ρ₂ i ≤ ρ)
      (hd : (s : Set ι).PairwiseDisjoint fun i => closedBall (z i) (ρ₂ i))
      (Vₙ : α → C(OnePoint ℂ, X)),
      TendstoUniformlyOn (fun n x => e (Vₙ n x)) (fun x => e (V x)) p
        {x | ∀ i ∈ s, x ∉ ((↑) : ℂ → OnePoint ℂ) '' ball (z i) (ρ₁ i)} →
      ∀ᶠ n in p, ∃ hw : ∀ i ∈ s, ∀ y : ℂ, ρ₁ i ≤ ‖y - z i‖ → ‖y - z i‖ ≤ ρ₂ i →
          (Vₙ n y, V (z i)) ∈ W,
        sphericalClass (sphereCutOuterFinset
          (spherePinchFinset h (Vₙ n) z ρ₁ ρ₂ (fun i => V (z i)) s hw hd) z
          (fun i => (ρ₁ i + ρ₂ i) / 2) (fun i => V (z i)) s
          (fun _ hi _ hy => spherePinchFinset_apply_coe_of_mem_sphere h _ hw hd hi (hρ _ hi).2.1 hy)
          (hd.mono_on fun i hi => closedBall_subset_closedBall (by linarith [(hρ i hi).2.1]))) =
          sphericalClass V := by
  obtain ⟨ρ, hρ0, ε, hε, H⟩ :=
    exists_pos_sphericalClass_sphereCutOuterFinset_spherePinchFinset h he he' V z s
  refine ⟨ρ, hρ0, fun ρ₁ ρ₂ hρ hd Vₙ hV => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hV ε hε] with n hn
  exact H ρ₁ ρ₂ hρ hd (Vₙ n) fun x hx => (dist_comm _ _).trans_lt (hn x hx)

end Limit

end SymplecticGeometry

end
