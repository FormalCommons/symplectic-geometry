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
`ρ / 2`, with the radius `ρ / 4` about the children's points; a private lemma does this at one
level and one step. The discs of the children nest inside the inner disc of their parent's annulus
for large `k` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_closedBall_levelRescale_subset`),
and the rescaling of a level is read in `ℂ` by
`TauCeti.SmoothTwoForm.BubbleTreeLevels.equivRealProdCLM_symm_levelRescale`.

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

omit [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- The bounds of `exists_pos_forall_eventually_forall_dist_lt_sphere_level` at a level `i` of
`T`, at one step `k`, at the radii `ρ` and `ρ' = ρ / 2`, with the radius `ρ / 4` about the points
of the children, give the three closeness hypotheses at `i` of the tree statement for maps of the
Riemann sphere, for a map `w` that reads `u k` in `ℂ`. Those use the norm of `ℂ` where the bounds
use the sup norm of `ℝ × ℝ`. -/
private theorem forall_dist_lt_of_forall_dist_lt_sphere_level {Ks Kt : ℕ → ℝ × ℝ → M → ℝ}
    {J₀ : SmoothAlmostComplexStructure I M} {e : M → F} {u : ℕ → ℝ × ℝ → M}
    {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ} {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ}
    {m : ℝ} (T : SmoothTwoForm.BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)
    {w : C(OnePoint ℂ, M)} {k : ℕ} (hw : ∀ y : ℂ, w y = u k (equivRealProdCLM y)) {ρ ρ' ε : ℝ}
    (hρ' : 2 * ρ' = ρ) (i : T.ι)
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
    rwa [hw, ← ContinuousLinearEquiv.symm_apply_apply equivRealProdCLM y, ← hR,
      ContinuousLinearEquiv.apply_symm_apply]
  · have hn₁ := norm_equivRealProdCLM_sub_le y (T.s i k + T.ε i k • T.w i)
    have hn₂ := norm_sub_equivRealProdCLM_symm_le_two_mul y (T.s i k + T.ε i k • T.w i)
    rw [← dist_eq_norm (equivRealProdCLM y)] at hn₁ hn₂
    rw [hw]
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
  have hL := fun i ↦ hlev hg hc L hη hz T hT hTa i hε
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hr₀),
    eventually_all.2 hL,
    (eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 1 / 2)) (eventually_all.2 hL)]
    with ρ hρr₀ hL₁ hL₂ hρ
  filter_upwards [eventually_all.2 fun i ↦ hL₁ i (ρ / 4) (by positivity),
    eventually_all.2 fun i ↦ hL₂ i (ρ / 4) (by positivity),
    eventually_all.2 fun i ↦ (T.prop i).eventually_pos,
    eventually_all.2 fun i ↦ (T.isBubbleLevel i).tendsto_scale.eventually self_mem_nhdsWithin,
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      T.eventually_closedBall_levelRescale_subset i j (T.prop i).eventually_pos hρ]
    with k hk₁ hk₂ hkε hkε' hkn
  have hR := fun i ↦ T.equivRealProdCLM_symm_levelRescale i k
  have hB := fun i ↦ forall_dist_lt_of_forall_dist_lt_sphere_level T
    (fun y ↦ by rw [hW, ContinuousLinearEquiv.symm_apply_apply]) (by ring : 2 * (1 / 2 * ρ) = ρ)
    i (hk₁ i).1 (hk₁ i).2.1 (hk₂ i).2.1 (hk₂ i).2.2
  obtain ⟨hw, hcl⟩ := H ρ hρ hρr₀ (w k) (fun i ↦ equivRealProdCLM.symm (T.s i k + T.ε i k • T.w i))
    (fun i ↦ T.ε i k) (hkε T.root) (fun i ↦ equivRealProdCLM.symm (T.s i k + T.ε i k • T.s' i k))
    (fun i ↦ T.ε i k * T.ε' i k) (fun i ↦ mul_pos (hkε i) (hkε' i))
    (fun i j hj ↦ by
      rw [← hR, SmoothTwoForm.BubbleTreeLevels.levelRescale_def, T.s_eq_of_parent_eq_some hj,
        T.ε_eq_of_parent_eq_some hj])
    (fun i j hj ↦ by rw [T.ε_eq_of_parent_eq_some hj])
    (fun i j _ ↦ by rw [← hR]; exact hkn i j) (fun i ↦ (hB i).1) (fun i ↦ (hB i).2.1)
    (fun i ↦ (hB i).2.2)
  -- At the root, the centre is `z` and the scale is `1`.
  have hp : equivRealProdCLM.symm (T.s T.root k + T.ε T.root k • T.w T.root) =
      equivRealProdCLM.symm z := by simp
  have ht : T.ε T.root k = 1 := by simp
  refine ⟨fun y hy₁ hy₂ ↦ hw y (by rwa [hp, ht, one_mul]) (by rwa [hp, ht, one_mul]), ?_⟩
  refine Eq.trans ?_ hcl
  simp

end SymplecticGeometry.Floer.Trajectory

end
