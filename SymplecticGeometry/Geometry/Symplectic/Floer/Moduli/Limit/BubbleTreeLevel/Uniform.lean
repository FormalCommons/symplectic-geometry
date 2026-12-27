/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# The maps near a level of a tree of spheres are close to its sphere

Let `T` be a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` of maps `u k` of the plane, and `i` one of
its levels, found in the rescaling with centres `T.s i k` and scales `T.ε i k > 0`, at the point
`T.w i` of that rescaling. In the plane of `u k`, the level is found about
`pₖ = T.s i k + T.ε i k • T.w i`, at the scale `T.ε i k`; its own rescaling is the affine map
`Aₖ y = cₖ + κₖ • y` (`T.levelRescale i k`), with `cₖ = T.s i k + T.ε i k • T.s' i k` and
`κₖ = T.ε i k * T.ε' i k`, whose inverse is `T.levelCoord i k`. This file shows that, if the
neck of the level is mapped near the sphere of the level at `∞`, then for every `ε > 0`, every
small enough `ρ > 0`, every `ρ' > 0`, and all large `k`, measured through `e`:

* `u k ∘ Aₖ` is within `ε` of the sphere of `i` at the points `y` with `Aₖ y` within
  `T.ε i k * ρ` of `pₖ` and at distance at least `ρ'` from the points `T.w j` at which the
  children `j` of `i` are found;
* `u k` is within `ε` of the sphere of `i` at `∞` on the annulus
  `T.ε i k * ρ / 2 ≤ dist · pₖ ≤ T.ε i k * ρ`;
* the sphere of `i` is within `ε` of its value at `∞` at the points `y` with `Aₖ y` outside the
  ball of radius `T.ε i k * ρ / 2` about `pₖ`.

These are the closeness hypotheses under which a disc piece of `u k` about `pₖ` carries the class
of the sphere of `i` and of the disc pieces about its children. The statement holds for any tree
of spheres, and takes the bound on the neck as a hypothesis, so that it applies to the trees of
the readings of sphere components (`SphereBubbleTree/LevelUniform.lean`) as to those of other
limits.

## Main results

* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.eventually_forall_dist_lt_sphere_of_neck`: the three
  bounds for a level of any tree of spheres whose neck has a small image.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.eventually_forall_dist_lt_of_isAttached`: for an
  attached tree, bounds on the root neck and on the neck below each level combine into one bound,
  with the sphere of each level at `∞` as the target below it.
* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.forall_dist_lt_equivRealProdCLM_symm_of_forall_dist_lt`:
  the three bounds at one step, read in `ℂ` for a map of the Riemann sphere that agrees with the
  maps on the disc of the level.

## Proof

Fix a large `C`. On the compact set of the `y` with `‖y‖ ≤ C` off the open discs of radius `ρ'`
about the children's points, which avoids the bubbling points of the level, the rescaled maps
converge uniformly to the map of the level (`TauCeti.SmoothTwoForm.IsBubbleLevel`, field
`tendstoLocallyUniformlyOn`). For `‖y‖ ≥ C`, the point `Aₖ y` lies in the neck of the level,
which is mapped near the sphere's value at `∞`, and the map of the level tends to that value at
infinity (field `tendsto_cocompact`). The annulus about `pₖ` lies in the neck for large `k`, since
eventually `cₖ` is close to `pₖ` and `κₖ C` is small, both at the scale `T.ε i k`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.eventually_norm_sub_lt_and_mul_lt`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function OnePoint Metric Set Topology TauCeti

namespace TauCeti.SmoothTwoForm.BubbleTreeSpheres

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F]
  {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}
  (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- The distance, in the rescaling in which a level is found, from the point `T.w i`. -/
private theorem dist_smul_sub_w (i : T.ι) {k : ℕ} (hl : 0 < T.ε i k) (x : ℝ × ℝ) :
    dist ((T.ε i k)⁻¹ • (x - T.s i k)) (T.w i) =
      (T.ε i k)⁻¹ * dist x (T.s i k + T.ε i k • T.w i) := by
  have : (T.ε i k)⁻¹ • (x - T.s i k) - T.w i =
      (T.ε i k)⁻¹ • (x - (T.s i k + T.ε i k • T.w i)) := by
    match_scalars <;> field_simp
  rw [dist_eq_norm, dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le]

/-- Far from the point at which a level is found, in the scale `T.ε i k` of its place, the
reading at the level is large, once the composed centre of the level is close to that point and
its composed scale is small, both at that scale. -/
private theorem le_norm_levelCoord (i : T.ι) {k : ℕ} (hκ : 0 < T.ε i k * T.ε' i k) {ρ C : ℝ}
    (hc : ‖T.s i k + T.ε i k • T.s' i k - (T.s i k + T.ε i k • T.w i)‖ < T.ε i k * (ρ / 2) / 2)
    (hC : T.ε i k * T.ε' i k * C < T.ε i k * (ρ / 2) / 2) {x : ℝ × ℝ}
    (hx : T.ε i k * ρ / 2 ≤ dist x (T.s i k + T.ε i k • T.w i)) :
    C ≤ ‖T.levelCoord i k x‖ := by
  by_contra! h
  have hxc := (eq_sub_of_add_eq'
    ((T.levelRescale_def i k _).symm.trans (T.levelRescale_levelCoord hκ.ne' x))).symm
  have htri :=
    norm_sub_le_norm_sub_add_norm_sub x (T.s i k + T.ε i k • T.s' i k) (T.s i k + T.ε i k • T.w i)
  rw [hxc, norm_smul, Real.norm_of_nonneg hκ.le] at htri
  rw [dist_eq_norm] at hx
  linarith [mul_lt_mul_of_pos_left h hκ]

/-- **The maps near a level of a tree are close to its sphere off its children's discs.** Let
`T` be a tree of spheres of maps `u k`, `e` continuous, and `i` a level of `T` whose scales
`T.ε i k` are eventually positive. Write `pₖ = T.s i k + T.ε i k • T.w i` for the point at which
`i` is found, `Aₖ = T.levelRescale i k` for the rescaling
`y ↦ T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y` of `i`, and suppose that the neck of
`i` has a small image: for every `ε > 0`, every small enough `ρ > 0` and every large enough
`C`, for all large `k`, every point `x` with `dist x pₖ ≤ T.ε i k * ρ` (in the form
`dist ((T.ε i k)⁻¹ • (x - T.s i k)) (T.w i) ≤ ρ`) whose reading at `i` has norm at least
`C` is mapped by `u k` within `ε` of the sphere of `i` at `∞`, through `e`. Then, for every
`ε > 0`, every small enough `ρ > 0`, every `ρ' > 0` and all large `k`, through `e`:

* `u k (Aₖ y)` is within `ε` of the sphere of `i` at `y`, for every `y` with
  `dist (Aₖ y) pₖ ≤ T.ε i k * ρ` and `ρ' ≤ dist y (T.w j)` for every child `j` of `i`;
* `u k x` is within `ε` of the sphere of `i` at `∞`, for every `x` with
  `T.ε i k * ρ / 2 ≤ dist x pₖ ≤ T.ε i k * ρ`;
* the sphere of `i` at `y` is within `ε` of its value at `∞`, for every `y` with
  `T.ε i k * ρ / 2 ≤ dist (Aₖ y) pₖ`. -/
theorem eventually_forall_dist_lt_sphere_of_neck (he : Continuous e) (i : T.ι)
    (hpos : ∀ᶠ k in atTop, 0 < T.ε i k)
    (hneck : ∀ ε > 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop, ∀ x,
      dist ((T.ε i k)⁻¹ • (x - T.s i k)) (T.w i) ≤ ρ → C ≤ ‖T.levelCoord i k x‖ →
      dist (e (u k x)) (e (T.sphere i ∞)) < ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ ρ' > 0, ∀ᶠ k in atTop,
      (∀ y, dist (T.levelRescale i k y) (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ →
        (∀ j, T.parent j = Option.some i → ρ' ≤ dist y (T.w j)) →
        dist (e (u k (T.levelRescale i k y)))
          (e (T.sphere i (equivRealProdCLM.symm y))) < ε) ∧
      (∀ x, T.ε i k * ρ / 2 ≤ dist x (T.s i k + T.ε i k • T.w i) →
        dist x (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ →
        dist (e (u k x)) (e (T.sphere i ∞)) < ε) ∧
      ∀ y, T.ε i k * ρ / 2 ≤ dist (T.levelRescale i k y) (T.s i k + T.ε i k • T.w i) →
        dist (e (T.sphere i (equivRealProdCLM.symm y))) (e (T.sphere i ∞)) < ε := by
  have hv := T.isBubbleLevel i
  have hε2 : 0 < ε / 2 := half_pos hε
  -- Far out, the map of the level is close to its value at `∞`.
  have hcoc : ∀ᶠ C in atTop, ∀ y, C ≤ ‖y‖ → dist (e (T.v i y)) (e (T.sphere i ∞)) < ε / 2 := by
    have h := ((he.tendsto _).comp hv.tendsto_cocompact).eventually (ball_mem_nhds _ hε2)
    rw [← cobounded_eq_cocompact, hasBasis_cobounded_norm.eventually_iff] at h
    obtain ⟨C₀, -, hC₀⟩ := h
    exact eventually_atTop.2 ⟨C₀, fun C hC y hy ↦ by simpa using hC₀ (hC.trans hy)⟩
  filter_upwards [hneck (ε / 2) hε2, self_mem_nhdsWithin] with ρ hρN (hρ : 0 < ρ) ρ' hρ'
  obtain ⟨C, hCk, hCv⟩ := (hρN.and hcoc).exists
  -- The compact part of the plane of the level, off the children's discs.
  set K := closedBall (0 : ℝ × ℝ) C ∩ {y | ∀ j, T.parent j = Option.some i → ρ' ≤ dist y (T.w j)}
  have hK : IsCompact K := by
    refine (isCompact_closedBall _ _).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
      isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hKZ : K ⊆ (↑(T.Z i))ᶜ := fun y hy hyZ ↦ by
    obtain ⟨j, hj, rfl⟩ := T.surjOn_w i hyZ
    have := hy.2 j hj
    rw [dist_self] at this
    exact hρ'.not_ge this
  have hU := tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      (hv.tendstoLocallyUniformlyOn.mono hKZ)) ε hε
  filter_upwards [hCk, hU, hpos, hv.tendsto_scale.eventually self_mem_nhdsWithin,
    hv.eventually_norm_sub_lt_and_mul_lt hpos C (half_pos hρ)]
    with k hN hUk hl (hε' : 0 < T.ε' i k) ⟨hc, hκC⟩
  have hκ : 0 < T.ε i k * T.ε' i k := mul_pos hl hε'
  have hball {x : ℝ × ℝ} (hx : dist x (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ) :
      dist ((T.ε i k)⁻¹ • (x - T.s i k)) (T.w i) ≤ ρ := by
    rw [T.dist_smul_sub_w i hl]
    exact (inv_mul_le_iff₀ hl).2 hx
  refine ⟨fun y hy hch ↦ ?_, fun x hx₁ hx₂ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [sphere_coe, ContinuousLinearEquiv.apply_symm_apply]
    by_cases hC : ‖y‖ ≤ C
    · rw [dist_comm, BubbleTreeLevels.levelRescale_def]
      exact hUk y ⟨mem_closedBall_zero_iff.2 hC, hch⟩
    · have h₁ :=
        hN _ (hball hy) (by rw [T.levelCoord_levelRescale hκ.ne']; exact (not_le.1 hC).le)
      have h₂ := hCv y (not_le.1 hC).le
      linarith [dist_triangle_right (e (u k (T.levelRescale i k y))) (e (T.v i y))
        (e (T.sphere i ∞))]
  · exact (hN x (hball hx₂) (T.le_norm_levelCoord i hκ hc hκC hx₁)).trans (half_lt_self hε)
  · have h := T.le_norm_levelCoord i hκ hc hκC hy
    rw [T.levelCoord_levelRescale hκ.ne'] at h
    rw [sphere_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact (hCv y h).trans (half_lt_self hε)

/-- **One bound for the root neck and the necks below all the levels of an attached tree.** Let
`T` be a tree of spheres whose spheres are attached to each other, `f k` maps of the plane and
`z` a point. Suppose that, for every small enough `ρ > 0` and every large enough `C`, for all
large `k`, `f k` maps within `ε` of `e (T.sphere T.root ∞)` every point `y` with
`dist y z ≤ ρ` whose reading at the root has norm at least `C`, and that, for each level `b`
with parent `a`, the same holds of the points whose reading at `a` lies within `ρ` of `T.w b`
and whose reading at `b` has norm at least `C`, with the sphere of `a` at `T.w b` as target.
Then one choice of `ρ` and `C` serves for the root and for all the levels at once, and the
target below a level `b` is the sphere of `b` at `∞`. -/
theorem eventually_forall_dist_lt_of_isAttached (hTa : T.IsAttached T.sphere)
    (f : ℕ → ℝ × ℝ → F) (z : ℝ × ℝ) {ε : ℝ}
    (hroot : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop, ∀ y, dist y z ≤ ρ →
      C ≤ ‖T.levelCoord T.root k y‖ → dist (f k y) (e (T.sphere T.root ∞)) < ε)
    (hpar : ∀ ⦃a b : T.ι⦄, T.parent b = Option.some a →
      ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop, ∀ y,
        dist (T.levelCoord a k y) (T.w b) ≤ ρ → C ≤ ‖T.levelCoord b k y‖ →
        dist (f k y) (e (T.sphere a (equivRealProdCLM.symm (T.w b)))) < ε) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop,
      (∀ y, dist y z ≤ ρ → C ≤ ‖T.levelCoord T.root k y‖ →
        dist (f k y) (e (T.sphere T.root ∞)) < ε) ∧
      ∀ ⦃a b : T.ι⦄, T.parent b = Option.some a → ∀ y,
        dist (T.levelCoord a k y) (T.w b) ≤ ρ → C ≤ ‖T.levelCoord b k y‖ →
        dist (f k y) (e (T.sphere b ∞)) < ε := by
  -- The neck below each level, with the sphere of `b` at `∞` as the attaching point.
  have hchild (a b : T.ι) : ∀ᶠ ρ in 𝓝[>] 0, ∀ᶠ C in atTop, ∀ᶠ k in atTop,
      T.parent b = Option.some a → ∀ y,
        dist (T.levelCoord a k y) (T.w b) ≤ ρ → C ≤ ‖T.levelCoord b k y‖ →
        dist (f k y) (e (T.sphere b ∞)) < ε := by
    by_cases hab : T.parent b = Option.some a
    · rw [hTa.apply_infty hab]
      exact (hpar hab).mono fun _ h ↦ h.mono fun _ h ↦ h.mono fun _ h _ ↦ h
    · exact .of_forall fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ h ↦ absurd h hab
  -- The tree has finitely many levels, so one `ρ` and one `C` serve for all of them.
  filter_upwards [hroot, eventually_all.2 fun a ↦ eventually_all.2 (hchild a)] with ρ hρr hρc
  filter_upwards [hρr, eventually_all.2 fun a ↦ eventually_all.2 fun b ↦ hρc a b] with C hCr hCc
  filter_upwards [hCr, eventually_all.2 fun a ↦ eventually_all.2 fun b ↦ hCc a b] with k hkr hkc
  exact ⟨hkr, fun a b hab ↦ hkc a b hab⟩

/-- **The bounds at a level, read in `ℂ`.** Let `w` be a map of the Riemann sphere that agrees
with `u k`, read in `ℂ` through `Complex.equivRealProdCLM`, on the closed disc of radius
`T.ε i k * ρ` about the point `pₖ = T.s i k + T.ε i k • T.w i` at which the level `i` is found.
The three bounds of `eventually_forall_dist_lt_sphere_of_neck` at `i`, at one step `k`, at the
radii `ρ` and `ρ' = ρ / 2`, with the radius `ρ / 4` about the points of the children, give the
same three bounds for `w`, with the norm of `ℂ` in place of the sup norm of `ℝ × ℝ`, at the
radius `ρ` and with the radius `ρ / 2` about the points of the children. These are the
closeness hypotheses at `i` of
`SymplecticGeometry.exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_sum`. -/
theorem forall_dist_lt_equivRealProdCLM_symm_of_forall_dist_lt (i : T.ι)
    {w : C(OnePoint ℂ, M)} {k : ℕ} {ρ ρ' ε : ℝ}
    (hw : ∀ y ∈ closedBall (equivRealProdCLM.symm (T.s i k + T.ε i k • T.w i)) (T.ε i k * ρ),
      w y = u k (equivRealProdCLM y))
    (hρ' : 2 * ρ' = ρ)
    (h₁ : ∀ y, dist (T.levelRescale i k y) (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ →
      (∀ j, T.parent j = Option.some i → ρ / 4 ≤ dist y (T.w j)) →
      dist (e (u k (T.levelRescale i k y))) (e (T.sphere i (equivRealProdCLM.symm y))) < ε)
    (h₂ : ∀ y, T.ε i k * ρ / 2 ≤ dist y (T.s i k + T.ε i k • T.w i) →
      dist y (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ → dist (e (u k y)) (e (T.sphere i ∞)) < ε)
    (h₂' : ∀ y, T.ε i k * ρ' / 2 ≤ dist y (T.s i k + T.ε i k • T.w i) →
      dist y (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ' → dist (e (u k y)) (e (T.sphere i ∞)) < ε)
    (h₃' : ∀ y, T.ε i k * ρ' / 2 ≤ dist (T.levelRescale i k y) (T.s i k + T.ε i k • T.w i) →
      dist (e (T.sphere i (equivRealProdCLM.symm y))) (e (T.sphere i ∞)) < ε) :
    (∀ y : ℂ, equivRealProdCLM.symm (T.s i k + T.ε i k • T.s' i k) +
        ((T.ε i k * T.ε' i k : ℝ) : ℂ) * y ∈
          closedBall (equivRealProdCLM.symm (T.s i k + T.ε i k • T.w i)) (T.ε i k * ρ) →
      (∀ j, T.parent j = Option.some i → y ∉ ball (equivRealProdCLM.symm (T.w j)) (ρ / 2)) →
      dist (e (w ↑(equivRealProdCLM.symm (T.s i k + T.ε i k • T.s' i k) +
        ((T.ε i k * T.ε' i k : ℝ) : ℂ) * y))) (e (T.sphere i y)) < ε) ∧
    (∀ y : ℂ, T.ε i k * ρ / 2 ≤ ‖y - equivRealProdCLM.symm (T.s i k + T.ε i k • T.w i)‖ →
      ‖y - equivRealProdCLM.symm (T.s i k + T.ε i k • T.w i)‖ ≤ T.ε i k * ρ →
      dist (e (w y)) (e (T.sphere i ∞)) < ε) ∧
    (∀ y : ℂ, equivRealProdCLM.symm (T.s i k + T.ε i k • T.s' i k) +
        ((T.ε i k * T.ε' i k : ℝ) : ℂ) * y ∉
          ball (equivRealProdCLM.symm (T.s i k + T.ε i k • T.w i)) (T.ε i k * ρ / 2) →
      dist (e (T.sphere i y)) (e (T.sphere i ∞)) < ε) := by
  have hR := T.equivRealProdCLM_symm_levelRescale i k
  refine ⟨fun y hy hy' ↦ ?_, fun y hy₁ hy₂ ↦ ?_, fun y hy ↦ ?_⟩
  · have := h₁ (equivRealProdCLM y) (by
      rw [dist_eq_norm]
      refine (norm_le_norm_equivRealProdCLM_symm _).trans ?_
      rwa [map_sub, hR, ContinuousLinearEquiv.symm_apply_apply, ← dist_eq_norm,
        ← mem_closedBall])
      fun j hj ↦ by
        have hj₁ := hy' j hj
        rw [mem_ball, not_lt, dist_eq_norm] at hj₁
        have hj₂ := norm_sub_equivRealProdCLM_symm_le_two_mul y (T.w j)
        rw [← dist_eq_norm (equivRealProdCLM y)] at hj₂
        linarith
    rwa [hw _ hy, ← ContinuousLinearEquiv.symm_apply_apply equivRealProdCLM y, ← hR,
      ContinuousLinearEquiv.apply_symm_apply]
  · have hn₁ := norm_equivRealProdCLM_sub_le y (T.s i k + T.ε i k • T.w i)
    have hn₂ := norm_sub_equivRealProdCLM_symm_le_two_mul y (T.s i k + T.ε i k • T.w i)
    rw [← dist_eq_norm (equivRealProdCLM y)] at hn₁ hn₂
    rw [hw y (by rwa [mem_closedBall, dist_eq_norm])]
    rcases le_total (T.ε i k * ρ / 2) (dist (equivRealProdCLM y) (T.s i k + T.ε i k • T.w i))
      with hy | hy
    · exact h₂ _ hy (by linarith)
    · subst hρ'
      exact h₂' _ (by linarith) (by linarith)
  · have hn := norm_equivRealProdCLM_symm_le_two_mul
      (T.levelRescale i k (equivRealProdCLM y) - (T.s i k + T.ε i k • T.w i))
    rw [map_sub, hR, ContinuousLinearEquiv.symm_apply_apply,
      ← dist_eq_norm (T.levelRescale i k _)] at hn
    rw [mem_ball, not_lt, dist_eq_norm] at hy
    subst hρ'
    simpa using h₃' (equivRealProdCLM y) (by linarith)

end TauCeti.SmoothTwoForm.BubbleTreeSpheres

end
