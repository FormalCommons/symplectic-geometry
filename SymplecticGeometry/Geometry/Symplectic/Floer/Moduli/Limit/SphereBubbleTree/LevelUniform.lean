/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.NeckUniform

/-!
# The readings at a level of a tree of a sphere component's limit are close to its sphere

Let `T` be a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` of maps `u k` of the plane, and `i` one of
its levels, found in the rescaling with centres `T.s i k` and scales `T.ε i k > 0`, at the point
`T.w i` of that rescaling. In the plane of `u k`, the level is found about
`pₖ = T.s i k + T.ε i k • T.w i`, at the scale `T.ε i k`; its own rescaling is the affine map
`Aₖ y = cₖ + κₖ • y`, with `cₖ = T.s i k + T.ε i k • T.s' i k` and `κₖ = T.ε i k * T.ε' i k`,
whose inverse is `T.levelCoord i k`. This file shows that, if the neck of the level is mapped
near the sphere of the level at `∞` (the bounds of
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/SphereBubbleTree/NeckUniform.lean`),
then for every `ε > 0`, every small enough `ρ > 0`, every `ρ' > 0`, and all large `k`, measured
through `e`:

* `u k ∘ Aₖ` is within `ε` of the sphere of `i` at the points `y` with `Aₖ y` within
  `T.ε i k * ρ` of `pₖ` and at distance at least `ρ'` from the points `T.w j` at which the
  children `j` of `i` are found;
* `u k` is within `ε` of the sphere of `i` at `∞` on the annulus
  `T.ε i k * ρ / 2 ≤ dist · pₖ ≤ T.ε i k * ρ`;
* the sphere of `i` is within `ε` of its value at `∞` at the points `y` with `Aₖ y` outside the
  ball of radius `T.ε i k * ρ / 2` about `pₖ`.

These are the closeness hypotheses under which a disc piece of `u k` about `pₖ` carries the class
of the sphere of `i` and of the disc pieces about its children.

## Main results

* `TauCeti.SmoothTwoForm.BubbleTreeSpheres.eventually_forall_dist_lt_sphere_of_neck`: the three
  bounds for a level of any tree of spheres whose neck has a small image;
* `SymplecticGeometry.Floer.Trajectory.exists_pos_forall_eventually_forall_dist_lt_sphere_level`:
  the three bounds at every level of a balanced, attached tree at a bubbling point of a
  `SymplecticGeometry.Floer.ChartBubbleTreeLimit` of the readings of sphere components, for a gap
  below the threshold of the neck bounds
  `exists_pos_forall_eventually_forall_dist_lt_of_chartBubbleTreeLimit`, in the same namespace.
  It is stated for one chart, so that it applies to both charts of a `SphereBubbleTreeLimit`.

## Proof

Fix a large `C`. On the compact set of the `y` with `‖y‖ ≤ C` off the open discs of radius `ρ'`
about the children's points, which avoids the bubbling points of the level, the rescaled maps
converge uniformly to the map of the level (`TauCeti.SmoothTwoForm.IsBubbleLevel`, field
`tendstoLocallyUniformlyOn`). For `‖y‖ ≥ C`, the point `Aₖ y` lies in the neck of the level,
which is mapped near the sphere's value at `∞`, and the map of the level tends to that value at
infinity (field `tendsto_cocompact`). The annulus about `pₖ` lies in the neck for large `k`, since
the centres `T.s' i k` tend to `T.w i` and the scales `T.ε' i k` tend to `0`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function OnePoint Metric Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (IsConvergentRoot)

namespace TauCeti.SmoothTwoForm.BubbleTreeSpheres

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F]
  {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}
  (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

/-- The place of a point relative to the point `pₖ = T.s i k + T.ε i k • T.w i` at which a level
is found, through its reading at the level. -/
private theorem sub_eq_smul_add_smul_levelCoord (i : T.ι) {k : ℕ} (hl : T.ε i k ≠ 0)
    (hε' : T.ε' i k ≠ 0) (x : ℝ × ℝ) :
    x - (T.s i k + T.ε i k • T.w i) =
      T.ε i k • (T.s' i k - T.w i + T.ε' i k • T.levelCoord i k x) := by
  rw [BubbleTreeLevels.levelCoord_def]
  match_scalars <;> field_simp
  ring

/-- The distance, in the rescaling in which a level is found, from the point `T.w i`. -/
private theorem dist_smul_sub_w (i : T.ι) {k : ℕ} (hl : 0 < T.ε i k) (x : ℝ × ℝ) :
    dist ((T.ε i k)⁻¹ • (x - T.s i k)) (T.w i) =
      (T.ε i k)⁻¹ * dist x (T.s i k + T.ε i k • T.w i) := by
  have : (T.ε i k)⁻¹ • (x - T.s i k) - T.w i =
      (T.ε i k)⁻¹ • (x - (T.s i k + T.ε i k • T.w i)) := by
    match_scalars <;> field_simp
  rw [dist_eq_norm, dist_eq_norm, this, norm_smul, Real.norm_of_nonneg (inv_pos.2 hl).le]

/-- Far from the point at which a level is found, in the scale `T.ε i k` of its place, the
reading at the level is large, once the centres of the level are close to `T.w i` and its scale
is small. -/
private theorem le_norm_levelCoord (i : T.ι) {k : ℕ} (hl : 0 < T.ε i k) (hε' : 0 < T.ε' i k)
    {ρ C : ℝ} (hsmall : ‖T.s' i k - T.w i‖ + T.ε' i k * C < ρ / 2) {x : ℝ × ℝ}
    (hx : T.ε i k * ρ / 2 ≤ dist x (T.s i k + T.ε i k • T.w i)) :
    C ≤ ‖T.levelCoord i k x‖ := by
  rw [dist_eq_norm, T.sub_eq_smul_add_smul_levelCoord i hl.ne' hε'.ne', norm_smul,
    Real.norm_of_nonneg hl.le] at hx
  have h₁ := norm_add_le (T.s' i k - T.w i) (T.ε' i k • T.levelCoord i k x)
  rw [norm_smul, Real.norm_of_nonneg hε'.le] at h₁
  have h₂ : ρ / 2 ≤ ‖T.s' i k - T.w i + T.ε' i k • T.levelCoord i k x‖ :=
    le_of_mul_le_mul_left (by linarith) hl
  by_contra! hC
  nlinarith [mul_lt_mul_of_pos_left hC hε']

/-- **The readings at a level of a tree are close to its sphere off its children's discs.** Let
`T` be a tree of spheres of maps `u k`, `e` continuous, and `i` a level of `T` whose scales
`T.ε i k` are eventually positive. Write `pₖ = T.s i k + T.ε i k • T.w i` for the point at which
`i` is found, `Aₖ y = T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y` for the rescaling
of `i`, and suppose that the neck of `i` has a small image: for every `ε > 0`, every small enough
`ρ > 0` and every large enough `C`, for all large `k`, every point `x` with
`dist x pₖ ≤ T.ε i k * ρ` (in the form `dist ((T.ε i k)⁻¹ • (x - T.s i k)) (T.w i) ≤ ρ`) whose
reading at `i` has norm at least `C` is mapped by `u k` within `ε` of the sphere of `i` at `∞`,
through `e`. Then, for every `ε > 0`, every small enough `ρ > 0`, every `ρ' > 0` and all large
`k`, through `e`:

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
      (∀ y, dist (T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y)
          (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ →
        (∀ j, T.parent j = Option.some i → ρ' ≤ dist y (T.w j)) →
        dist (e (u k (T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y)))
          (e (T.sphere i (equivRealProdCLM.symm y))) < ε) ∧
      (∀ x, T.ε i k * ρ / 2 ≤ dist x (T.s i k + T.ε i k • T.w i) →
        dist x (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ →
        dist (e (u k x)) (e (T.sphere i ∞)) < ε) ∧
      ∀ y, T.ε i k * ρ / 2 ≤ dist (T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y)
          (T.s i k + T.ε i k • T.w i) →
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
  -- The centres of the level tend to `T.w i` and its scales to `0`.
  have hlim : Tendsto (fun k ↦ ‖T.s' i k - T.w i‖ + T.ε' i k * C) atTop (𝓝 0) := by
    have h₁ := (hv.tendsto_center.sub_const (T.w i)).norm
    have h₂ := (tendsto_nhds_of_tendsto_nhdsWithin hv.tendsto_scale).mul_const C
    simpa using h₁.add h₂
  filter_upwards [hCk, hU, hpos, hv.tendsto_scale.eventually self_mem_nhdsWithin,
    hlim.eventually (gt_mem_nhds (half_pos hρ))] with k hN hUk hl (hε' : 0 < T.ε' i k) hsmall
  have hκ : T.ε i k * T.ε' i k ≠ 0 := (mul_pos hl hε').ne'
  have hball {x : ℝ × ℝ} (hx : dist x (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ) :
      dist ((T.ε i k)⁻¹ • (x - T.s i k)) (T.w i) ≤ ρ := by
    rw [T.dist_smul_sub_w i hl]
    exact (inv_mul_le_iff₀ hl).2 hx
  refine ⟨fun y hy hch ↦ ?_, fun x hx₁ hx₂ ↦ ?_, fun y hy ↦ ?_⟩
  · rw [sphere_coe, ContinuousLinearEquiv.apply_symm_apply]
    by_cases hC : ‖y‖ ≤ C
    · rw [dist_comm]
      exact hUk y ⟨mem_closedBall_zero_iff.2 hC, hch⟩
    · have h₁ := hN _ (hball hy) (by rw [T.levelCoord_add_smul hκ]; exact (not_le.1 hC).le)
      have h₂ := hCv y (not_le.1 hC).le
      linarith [dist_triangle_right (e (u k (T.s i k + T.ε i k • T.s' i k +
        (T.ε i k * T.ε' i k) • y))) (e (T.v i y)) (e (T.sphere i ∞))]
  · exact (hN x (hball hx₂) (T.le_norm_levelCoord i hl hε' hsmall hx₁)).trans
      (half_lt_self hε)
  · have h := T.le_norm_levelCoord i hl hε' hsmall hy
    rw [T.levelCoord_add_smul hκ] at h
    rw [sphere_coe, ContinuousLinearEquiv.apply_symm_apply]
    exact (hCv y h).trans (half_lt_self hε)

end TauCeti.SmoothTwoForm.BubbleTreeSpheres

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **The readings at a level of a tree of a limit in one chart are close to its sphere.** Let
`σ` be a family of Floer data over the simplex, `e : M → F` an injective `C¹` map and `J₀` a
structure on `M`. There is `δ₀ > 0` with the following property. Let `x k` be trajectories and
`a k` a sphere component of each, read through smooth diffeomorphisms `g k` of the Riemann sphere,
pseudoholomorphic for its complex structure, and the restriction `c` to `ℂ` of a Möbius
transformation. Let `L` be a `ChartBubbleTreeLimit` of these readings `u k`, for `J₀` and a gap
`η < δ₀`, `z` a bubbling point of `L` in its disc, and `T` a balanced tree of spheres of the
readings at `z`, with centres `0`, scales `1` and the mass of `z`, whose spheres are attached to
each other. For a level `i` of `T`, write `pₖ = T.s i k + T.ε i k • T.w i` for the point at which
it is found (`z` at the root), and
`Aₖ y = T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y` for its rescaling, whose inverse
is `T.levelCoord i k`. Then, for every `ε > 0`, every small enough `ρ > 0`, every `ρ' > 0` and all
large `k`, measured through `e`:

* `u k (Aₖ y)` is within `ε` of the sphere of `i` at `y`, for every `y` with
  `dist (Aₖ y) pₖ ≤ T.ε i k * ρ` and `ρ' ≤ dist y (T.w j)` for every child `j` of `i`;
* `u k` is within `ε` of the sphere of `i` at `∞` on the annulus
  `T.ε i k * ρ / 2 ≤ dist · pₖ ≤ T.ε i k * ρ`;
* the sphere of `i` at `y` is within `ε` of its value at `∞`, for every `y` with
  `T.ε i k * ρ / 2 ≤ dist (Aₖ y) pₖ`. -/
theorem exists_pos_forall_eventually_forall_dist_lt_sphere_level
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (J₀ : SmoothAlmostComplexStructure I M) :
    ∃ δ₀ > 0, ∀ ⦃γx : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1⦄
      ⦃γy : ℕ → periodicSolutions
        (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1⦄
      ⦃β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))⦄
      ⦃x : ∀ k, Trajectory σ (γx k) (γy k) (β k)⦄
      ⦃a : ∀ k, {v // v ∉ range (x k).domain.cylinders}⦄
      ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g k)) →
      ∀ ⦃c : ℂ → OnePoint ℂ⦄, (∃ A : GL (Fin 2) ℂ, ∀ z, c z = A • (z : OnePoint ℂ)) →
      ∀ ⦃δ η : ℝ⦄ ⦃v₀ : ℂ → M⦄ ⦃ρ₀ : ℝ⦄
        (L : ChartBubbleTreeLimit ω J₀ e δ η
          (fun k y ↦ (x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y)))) v₀ ρ₀),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.bubblingZ →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ (x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z),
      T.IsBalanced η → T.IsAttached T.sphere → ∀ i : T.ι,
      ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ ρ' > 0, ∀ᶠ k in atTop,
        (∀ y, dist (T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y)
            (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ →
          (∀ j, T.parent j = Option.some i → ρ' ≤ dist y (T.w j)) →
          dist (e ((x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm
              (T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y))))))
            (e (T.sphere i (equivRealProdCLM.symm y))) < ε) ∧
        (∀ y, T.ε i k * ρ / 2 ≤ dist y (T.s i k + T.ε i k • T.w i) →
          dist y (T.s i k + T.ε i k • T.w i) ≤ T.ε i k * ρ →
          dist (e ((x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y)))))
            (e (T.sphere i ∞)) < ε) ∧
        ∀ y, T.ε i k * ρ / 2 ≤ dist (T.s i k + T.ε i k • T.s' i k + (T.ε i k * T.ε' i k) • y)
            (T.s i k + T.ε i k • T.w i) →
          dist (e (T.sphere i (equivRealProdCLM.symm y))) (e (T.sphere i ∞)) < ε := by
  obtain ⟨δ₀, hδ₀, h⟩ :=
    exists_pos_forall_eventually_forall_dist_lt_of_chartBubbleTreeLimit σ he he_inj J₀
  refine ⟨δ₀, hδ₀, fun γx γy β x a g hg c hc δ η v₀ ρ₀ L hη z hz T hT hTa i ε hε ↦ ?_⟩
  refine T.eventually_forall_dist_lt_sphere_of_neck he.continuous i (T.prop i).eventually_pos
    (fun ε hε ↦ ?_) hε
  -- The neck of `i` is the root neck, or the neck below `i` in its parent.
  refine (h hg hc L hη hz T hT hTa hε).mono fun ρ hρ ↦ hρ.mono fun C hC ↦
    hC.mono fun k hk y hy hyC ↦ ?_
  rcases hpar : T.parent i with _ | i'
  · obtain rfl := (T.parent_eq_none_iff i).1 hpar
    exact hk.1 y (by simpa using hy) hyC
  · refine hk.2 hpar y ?_ hyC
    rwa [T.ε_eq_of_parent_eq_some hpar, T.s_eq_of_parent_eq_some hpar,
      ← SmoothTwoForm.BubbleTreeLevels.levelCoord_def] at hy

end SymplecticGeometry.Floer.Trajectory

end
