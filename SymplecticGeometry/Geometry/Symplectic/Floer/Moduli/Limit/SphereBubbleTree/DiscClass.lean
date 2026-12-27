/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.LevelUniform
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Tree
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# A small disc about a bubbling point of a sphere component's limit carries its tree

Let `w k : C(OnePoint ℂ, M)` be maps of the Riemann sphere whose values on `ℂ` are the sphere
components of Floer trajectories, read through smooth diffeomorphisms `g k` of the Riemann sphere,
pseudoholomorphic for its complex structure, and the restriction `c` to `ℂ` of a Möbius
transformation. Let `L` be a `SymplecticGeometry.Floer.ChartBubbleTreeLimit` of their readings in
the real coordinates `Complex.equivRealProdCLM`, `z` a bubbling point of `L`, and `T` a balanced
tree of spheres of the readings at `z` whose spheres are attached to each other, such as
`SymplecticGeometry.Floer.ChartBubbleTreeLimit.hasAttachedBubbleTree` gives.

This file shows that, for a gap of `L` below the threshold of the neck bounds of
`NeckUniform.lean`, for an equiconnecting map `l` of `M` on `W`, every small enough `ρ > 0` and
all large `k`, the map `w k` is `W`-close to `c₀ = T.sphere T.root ∞` on the annulus
`ρ / 2 ≤ ‖y - z‖ ≤ ρ`, and the disc piece (`SymplecticGeometry.sphereCutDisc`) about `z` of `w k`
pinched to `c₀` on that annulus (`SymplecticGeometry.spherePinch`), cut along its middle circle,
has the spherical class `∑ i, sphericalClass (T.sphere i)`. Taking `c` to be the inclusion of
`ℂ` or `OnePoint.invChart.symm`, this applies to both charts of a sphere component's limit.

## Proof

This is the tree statement for maps of the Riemann sphere,
`SymplecticGeometry.exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_sum`
(`SphereCut/Tree.lean`), applied at each large `k` with the tree of levels of `T`, the spheres of
`T`, the points `T.w j` read in `ℂ`, and, at a level `i`, the centre `T.s i k + T.ε i k • T.w i`,
the scale `T.ε i k` and the rescaling `T.levelRescale i k` read in `ℂ`. Its closeness hypotheses
are the three bounds of
`SymplecticGeometry.Floer.Trajectory.exists_pos_forall_eventually_forall_dist_lt_sphere_level`
(`LevelUniform.lean`). Those are stated for the sup norm of `ℝ × ℝ`, which lies between half the
norm of `ℂ` and that norm (`TauCeti.norm_le_norm_equivRealProdCLM_symm`,
`TauCeti.norm_equivRealProdCLM_symm_le_two_mul`), so they are taken at the radius `ρ` and at
`ρ / 2`, with the radius `ρ / 4` about the children's points. The discs of the children nest
inside the inner disc of their parent's annulus for large `k`, since the centres `T.s' i k` of a
level tend to its point `T.w i` and its scales `T.ε' i k` tend to `0`
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_center`, `tendsto_scale`).

## Main results

In the namespace `SymplecticGeometry.Floer.Trajectory`:

* `exists_pos_forall_eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum`

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public section

open Complex Filter Function OnePoint Metric Set Topology TauCeti
open scoped Manifold TauCeti.ComplexManifold
open SymplecticGeometry (IsConvergentRoot sphericalClass sphereCutDisc spherePinch
  spherePinch_apply_coe_of_mem_sphere)

namespace SymplecticGeometry.Floer.Trajectory

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A small disc about a bubbling point of a limit in one chart carries the classes of its
tree.** Let `σ` be a family of Floer data over the simplex, `e : M → F` an injective `C¹` map,
`J₀` a structure on `M` and `l` an equiconnecting map of `M` on `W`. There is `δ₀ > 0` with the
following property. Let `x k` be trajectories and `a k` a sphere component of each, read through
smooth diffeomorphisms `g k` of the Riemann sphere, pseudoholomorphic for its complex structure,
and the restriction `c` to `ℂ` of a Möbius transformation, and let `w k : C(OnePoint ℂ, M)` agree
on `ℂ` with these readings. Let `L` be a `ChartBubbleTreeLimit` of the readings in real
coordinates, for `J₀` and a gap `η < δ₀`, `z` a bubbling point of `L` in its disc, and `T` a
balanced tree of spheres of the readings at `z`, with centres `0`, scales `1` and the mass of `z`,
whose spheres are attached to each other. Write `z'` for `z` read in `ℂ` and `c₀` for the value
of the root sphere of `T` at `∞`.

Then for every small enough `ρ > 0` and all large `k`, the map `w k` is `W`-close to `c₀` on the
annulus `ρ / 2 ≤ ‖y - z'‖ ≤ ρ`, and the disc piece about `z'` of `w k` pinched to `c₀` on that
annulus, cut along the circle of radius `3 ρ / 4`, has the spherical class
`∑ i, sphericalClass (T.sphere i)`. -/
theorem exists_pos_forall_eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum
    (σ : JHSimplex ω n) {e : M → F} (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e)
    (J₀ : SmoothAlmostComplexStructure I M) {W : Set (M × M)} {l : M × M → unitInterval → M}
    (h : TauCeti.IsEquiconnecting W l) :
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
      ∀ ⦃w : ℕ → C(OnePoint ℂ, M)⦄,
      (∀ k (y : ℂ), w k y = (x k).sphereMap (a k).property (g k (c y))) →
      ∀ ⦃δ η : ℝ⦄ ⦃v₀ : ℂ → M⦄ ⦃ρ₀ : ℝ⦄
        (L : ChartBubbleTreeLimit ω J₀ e δ η
          (fun k y ↦ (x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y)))) v₀ ρ₀),
      η < δ₀ → ∀ ⦃z : ℝ × ℝ⦄, z ∈ L.bubblingZ →
      ∀ T : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) J₀ e
          (fun k y ↦ (x k).sphereMap (a k).property (g k (c (equivRealProdCLM.symm y))))
          (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.m z),
      T.IsBalanced η → T.IsAttached T.sphere →
      ∀ᶠ ρ in 𝓝[>] 0, ∀ hρ : 0 < ρ, ∀ᶠ k in atTop,
        ∃ hw : ∀ y : ℂ, ρ / 2 ≤ ‖y - equivRealProdCLM.symm z‖ →
            ‖y - equivRealProdCLM.symm z‖ ≤ ρ → (w k y, T.sphere T.root ∞) ∈ W,
          sphericalClass (sphereCutDisc
            (spherePinch h (w k) (equivRealProdCLM.symm z) (ρ / 2) ρ (T.sphere T.root ∞) hw)
            (equivRealProdCLM.symm z) ((ρ / 2 + ρ) / 2) (T.sphere T.root ∞) (by positivity)
            fun _ hy ↦ spherePinch_apply_coe_of_mem_sphere h (w k) hw (half_lt_self hρ) hy) =
          ∑ i, sphericalClass ⟨T.sphere i, (T.contMDiff_sphere i).continuous⟩ := by
  classical
  obtain ⟨δ₀, hδ₀, hlev⟩ :=
    exists_pos_forall_eventually_forall_dist_lt_sphere_level σ he he_inj J₀
  refine ⟨δ₀, hδ₀, fun γx γy β x a g hg c hc w hW δ η v₀ ρ₀ L hη z hz T hT hTa ↦ ?_⟩
  -- The constants of the statement for maps of the Riemann sphere, for the tree of `T`.
  obtain ⟨r₀, hr₀, ε, hε, H⟩ := exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_sum h
    he.continuous he_inj T.parent T.wellFounded_parent T.root (fun i ↦ (T.parent_eq_none_iff i).1)
    (fun i ↦ ⟨T.sphere i, (T.contMDiff_sphere i).continuous⟩)
    (fun i ↦ equivRealProdCLM.symm (T.w i))
    (fun i _ _ hj hk hjk ↦ T.injOn_w i hj hk (equivRealProdCLM.symm.injective hjk))
    (fun _ _ hj ↦ T.isAttached_iff.1 hTa hj)
  -- The three bounds at every level, at the radii `ρ` and `ρ / 2`.
  have hhalf : Tendsto (fun ρ : ℝ ↦ ρ / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa using ((continuous_id.div_const (2 : ℝ)).tendsto (0 : ℝ))),
      eventually_nhdsWithin_of_forall fun _ hx ↦ half_pos hx⟩
  have hL := fun i ↦ hlev hg hc L hη hz T hT hTa i hε
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hr₀),
    eventually_all.2 hL, hhalf.eventually (eventually_all.2 hL)] with ρ hρr₀ hL₁ hL₂ hρ
  -- The sup norm of `ℝ × ℝ` lies between half the norm of `ℂ` and that norm.
  have hd : ∀ P Q : ℝ × ℝ, dist P Q ≤ ‖equivRealProdCLM.symm P - equivRealProdCLM.symm Q‖ :=
    fun P Q ↦ by rw [dist_eq_norm, ← map_sub]; exact norm_le_norm_equivRealProdCLM_symm _
  have hd₂ : ∀ P Q : ℝ × ℝ, ‖equivRealProdCLM.symm P - equivRealProdCLM.symm Q‖ ≤ 2 * dist P Q :=
    fun P Q ↦ by rw [dist_eq_norm, ← map_sub]; exact norm_equivRealProdCLM_symm_le_two_mul _
  -- The discs of the children eventually nest inside the inner disc of their parent's annulus.
  have hnest : ∀ i j : T.ι, ∀ᶠ k in atTop, T.ε' i k * ρ +
      ‖equivRealProdCLM.symm (T.s' i k - T.w i + T.ε' i k • T.w j)‖ < ρ / 2 := by
    intro i j
    have h₁ := (T.isBubbleLevel i).tendsto_center
    have h₂ := tendsto_nhds_of_tendsto_nhdsWithin (T.isBubbleLevel i).tendsto_scale
    have h₃ : Tendsto (fun k ↦ T.ε' i k * ρ +
        ‖equivRealProdCLM.symm (T.s' i k - T.w i + T.ε' i k • T.w j)‖) atTop
        (𝓝 (0 * ρ + ‖equivRealProdCLM.symm (T.w i - T.w i + (0 : ℝ) • T.w j)‖)) :=
      (h₂.mul_const ρ).add (((equivRealProdCLM.symm.continuous.tendsto _).comp
        ((h₁.sub_const _).add (h₂.smul_const _))).norm)
    simp only [zero_mul, sub_self, zero_smul, add_zero, map_zero, norm_zero] at h₃
    exact h₃.eventually (gt_mem_nhds (half_pos hρ))
  filter_upwards [eventually_all.2 fun i ↦ hL₁ i (ρ / 4) (by positivity),
    eventually_all.2 fun i ↦ hL₂ i (ρ / 4) (by positivity),
    eventually_all.2 fun i ↦ (T.prop i).eventually_pos,
    eventually_all.2 fun i ↦ (T.isBubbleLevel i).tendsto_scale.eventually self_mem_nhdsWithin,
    eventually_all.2 fun i ↦ eventually_all.2 (hnest i)] with k hk₁ hk₂ hkε hkε' hkn
  -- The rescaling of a level, read in `ℂ`.
  have hR : ∀ i (Y : ℝ × ℝ), equivRealProdCLM.symm (T.levelRescale i k Y) =
      equivRealProdCLM.symm (T.s i k + T.ε i k • T.s' i k) +
        ((T.ε i k * T.ε' i k : ℝ) : ℂ) * equivRealProdCLM.symm Y := fun i Y ↦ by
    rw [SmoothTwoForm.BubbleTreeLevels.levelRescale_def, map_add (equivRealProdCLM.symm),
      _root_.map_smul,
      Complex.real_smul]
  have hroot : T.s T.root k + T.ε T.root k • T.w T.root = z := by simp
  obtain ⟨hw, hcl⟩ := H ρ hρ hρr₀ (w k) (fun i ↦ equivRealProdCLM.symm (T.s i k + T.ε i k • T.w i))
    (fun i ↦ T.ε i k) (hkε T.root) (fun i ↦ equivRealProdCLM.symm (T.s i k + T.ε i k • T.s' i k))
    (fun i ↦ T.ε i k * T.ε' i k) (fun i ↦ mul_pos (hkε i) (hkε' i))
    (fun i j hj ↦ by
      rw [← hR, SmoothTwoForm.BubbleTreeLevels.levelRescale_def, T.s_eq_of_parent_eq_some hj,
        T.ε_eq_of_parent_eq_some hj])
    (fun i j hj ↦ by rw [T.ε_eq_of_parent_eq_some hj])
    (fun i j _ ↦ by
      refine closedBall_subset_closedBall' ?_
      rw [dist_eq_norm, ← equivRealProdCLM.apply_symm_apply (T.w j), ← hR,
        ContinuousLinearEquiv.apply_symm_apply, ← map_sub,
        show T.levelRescale i k (T.w j) - (T.s i k + T.ε i k • T.w i) =
          T.ε i k • (T.s' i k - T.w i + T.ε' i k • T.w j) by
          rw [SmoothTwoForm.BubbleTreeLevels.levelRescale_def]; module,
        _root_.map_smul, norm_smul, Real.norm_of_nonneg (hkε i).le]
      have := hkn i j
      nlinarith [hkε i])
    (fun i y hy hy' ↦ by
      have := (hk₁ i).1 (equivRealProdCLM y) (by
        refine (hd _ _).trans ?_
        rwa [hR, ContinuousLinearEquiv.symm_apply_apply, ← dist_eq_norm, ← mem_closedBall])
        fun j hj ↦ by
          have h₁ := hy' j hj
          rw [mem_ball, not_lt, dist_eq_norm] at h₁
          have h₂ := hd₂ (equivRealProdCLM y) (T.w j)
          rw [ContinuousLinearEquiv.symm_apply_apply] at h₂
          linarith
      rwa [hR, ContinuousLinearEquiv.symm_apply_apply, ← hW] at this)
    (fun i y hy₁ hy₂ ↦ by
      have h₁ := hd (equivRealProdCLM y) (T.s i k + T.ε i k • T.w i)
      have h₂ := hd₂ (equivRealProdCLM y) (T.s i k + T.ε i k • T.w i)
      rw [ContinuousLinearEquiv.symm_apply_apply] at h₁ h₂
      rw [hW]
      rcases le_total (T.ε i k * ρ / 2) (dist (equivRealProdCLM y) (T.s i k + T.ε i k • T.w i))
        with hy | hy
      · have := (hk₁ i).2.1 (equivRealProdCLM y) hy (by linarith)
        rwa [ContinuousLinearEquiv.symm_apply_apply] at this
      · have := (hk₂ i).2.1 (equivRealProdCLM y) (by linarith) (by linarith)
        rwa [ContinuousLinearEquiv.symm_apply_apply] at this)
    (fun i y hy ↦ by
      have h₂ := hd₂ (T.levelRescale i k (equivRealProdCLM y)) (T.s i k + T.ε i k • T.w i)
      rw [hR, ContinuousLinearEquiv.symm_apply_apply] at h₂
      rw [mem_ball, not_lt, dist_eq_norm] at hy
      simpa using (hk₂ i).2.2 (equivRealProdCLM y) (by linarith))
  -- At the root, the centre is `z` and the scale is `1`.
  have hp : equivRealProdCLM.symm (T.s T.root k + T.ε T.root k • T.w T.root) =
      equivRealProdCLM.symm z := by rw [hroot]
  have ht : T.ε T.root k = 1 := by simp
  refine ⟨fun y hy₁ hy₂ ↦ hw y (by rwa [hp, ht, one_mul]) (by rwa [hp, ht, one_mul]), ?_⟩
  refine Eq.trans ?_ hcl
  -- The two disc pieces have the same centre and radii, so they are equal.
  have key : ∀ (q q' : ℂ) (r₁ r₁' r₂ r₂' : ℝ) hw hw' h0 h0' P P', q = q' → r₁ = r₁' → r₂ = r₂' →
      sphericalClass (sphereCutDisc (spherePinch h (w k) q r₁ r₂ (T.sphere T.root ∞) hw) q
        ((r₁ + r₂) / 2) (T.sphere T.root ∞) h0 P) =
      sphericalClass (sphereCutDisc (spherePinch h (w k) q' r₁' r₂' (T.sphere T.root ∞) hw') q'
        ((r₁' + r₂') / 2) (T.sphere T.root ∞) h0' P') := by
    rintro q _ r₁ _ r₂ _ _ _ _ _ _ _ rfl rfl rfl
    rfl
  exact key _ _ _ _ _ _ _ _ _ _ _ _ hp.symm (by rw [ht, one_mul]) (by rw [ht, one_mul])

end SymplecticGeometry.Floer.Trajectory

end
