/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Basic
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SpherePinch
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.SphereCut.Tree
import SymplecticGeometry.Combinatorics.ParentForest
import TauCeti.Analysis.Complex.EquivRealProd

/-!
# A small disc about the root of a tree of spheres carries the classes of the tree

Let `T` be a `TauCeti.SmoothTwoForm.BubbleTreeSpheres` of maps `u k` of the plane, whose root is
found at the point `z` of the plane itself (a `SymplecticGeometry.IsConvergentRoot` at `z`, with
centres `0` and scales `1`), and whose spheres are attached to each other. Read the plane as `ℂ`
through `Complex.equivRealProdCLM`, write `z'` for `z` read in `ℂ` and
`c₀ = T.sphere T.root ∞`. Suppose that every level `i` has the three bounds
of `TauCeti.SmoothTwoForm.BubbleTreeSpheres.eventually_forall_dist_lt_sphere_of_neck`
(`BubbleTreeLevel/Uniform.lean`), for every `ε > 0`, every small enough `ρ > 0`, every `ρ' > 0`
and all large `k`.

This file shows that, for an equiconnecting map `l` of `M` on `W`, every small enough `ρ > 0` and
all large `k`, every map `w` of the Riemann sphere that agrees with the reading of `u k` on the
closed disc `closedBall z' ρ` is `W`-close to `c₀` on the annulus `ρ / 2 ≤ ‖y - z'‖ ≤ ρ`, and
the disc piece (`SymplecticGeometry.sphereCutDisc`) about `z'` of `w` pinched to `c₀` on that
annulus (`SymplecticGeometry.spherePinch`), cut along its middle circle, has the spherical class
`∑ i, sphericalClass (T.sphere i)`.

It is the step shared by the trees of the readings of sphere components
(`SphereBubbleTree/DiscClass.lean`) and of shifted trajectory cylinders
(`CylinderBubbleTree/DiscClass.lean`), which differ only in where the bounds come from.

## Main results

In the namespace `TauCeti.SmoothTwoForm.BubbleTreeSpheres`:

* `forall_dist_lt_equivRealProdCLM_symm_of_forall_dist_lt`: the three bounds at one level and
  one step, read in `ℂ` for a map of the Riemann sphere that agrees with the maps on the disc of
  the level.
* `eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum`: the class of the disc piece
  about the root.

## Proof

This is the tree statement for maps of the Riemann sphere,
`SymplecticGeometry.exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_sum`
(`SphereCut/Tree.lean`), applied at each large `k` with the tree of levels of `T`, the spheres of
`T`, the points `T.w j` read in `ℂ`, and, at a level `i`, the centre `T.s i k + T.ε i k • T.w i`,
the scale `T.ε i k` and the rescaling `T.levelRescale i k` read in `ℂ`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.equivRealProdCLM_symm_levelRescale`). The bounds are
stated for the sup norm of `ℝ × ℝ`, which lies between half the norm of `ℂ` and that norm
(`TauCeti.norm_le_norm_equivRealProdCLM_symm`, `TauCeti.norm_equivRealProdCLM_symm_le_two_mul`),
so they are taken at the radius `ρ` and at `ρ / 2`, with the radius `ρ / 4` about the children's
points. The discs of the children nest inside the inner disc of their parent's annulus for large
`k` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_closedBall_levelRescale_subset`), so by
induction from the root along the ancestor relation the disc of every level lies in
`closedBall z' ρ`, where `w` agrees with the reading.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Filter Function OnePoint Metric Set Topology TauCeti
open SymplecticGeometry (IsConvergentRoot sphericalClass sphereCutDisc spherePinch
  spherePinch_apply_coe_of_mem_sphere)

namespace TauCeti.SmoothTwoForm.BubbleTreeSpheres

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {F : Type*} [NormedAddCommGroup F]
  {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M} {e : M → F}
  {u : ℕ → ℝ × ℝ → M} {P : (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {s₀ : ℕ → ℝ × ℝ}
  {ε₀ : ℕ → ℝ} {w₀ : ℝ × ℝ} {m : ℝ}

section

variable (T : BubbleTreeSpheres ω Ks Kt J₀ e u P s₀ ε₀ w₀ m)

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

end

/-- **A small disc about the root of a tree of spheres carries the classes of the tree.** Let `T`
be a tree of spheres of maps `u k` of the plane, whose root is convergent at `z`, with centres
`0` and scales `1`, whose spheres are attached to each other, and such that every level `j` has
the three bounds of `eventually_forall_dist_lt_sphere_of_neck`: for every `ε > 0`, every small
enough `ρ > 0`, every `ρ' > 0` and all large `k`. Let `e : M → F` be continuous and injective
and `l` an equiconnecting map of `M` on `W`. Write `z'` for `z` read in `ℂ` and `c₀` for the
value of the root sphere at `∞`.

Then for every small enough `ρ > 0` and all large `k`, every map `w` of the Riemann sphere that
agrees with `y ↦ u k (y.re, y.im)` on `closedBall z' ρ` is `W`-close to `c₀` on the annulus
`ρ / 2 ≤ ‖y - z'‖ ≤ ρ`, and the disc piece about `z'` of `w` pinched to `c₀` on that annulus,
cut along the circle of radius `3 ρ / 4`, has the spherical class
`∑ j, sphericalClass (T.sphere j)`. -/
theorem eventually_sphericalClass_sphereCutDisc_spherePinch_eq_sum [CompactSpace M] {z : ℝ × ℝ}
    (T : BubbleTreeSpheres ω Ks Kt J₀ e u (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z m)
    (he : Continuous e) (he_inj : Injective e) {W : Set (M × M)} {l : M × M → unitInterval → M}
    (h : TauCeti.IsEquiconnecting W l) (hTa : T.IsAttached T.sphere)
    (hlev : ∀ j : T.ι, ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ᶠ ρ in 𝓝[>] 0, ∀ ρ' > 0, ∀ᶠ k in atTop,
      (∀ y, dist (T.levelRescale j k y) (T.s j k + T.ε j k • T.w j) ≤ T.ε j k * ρ →
        (∀ j', T.parent j' = Option.some j → ρ' ≤ dist y (T.w j')) →
        dist (e (u k (T.levelRescale j k y))) (e (T.sphere j (equivRealProdCLM.symm y))) < ε) ∧
      (∀ y, T.ε j k * ρ / 2 ≤ dist y (T.s j k + T.ε j k • T.w j) →
        dist y (T.s j k + T.ε j k • T.w j) ≤ T.ε j k * ρ →
          dist (e (u k y)) (e (T.sphere j ∞)) < ε) ∧
      ∀ y, T.ε j k * ρ / 2 ≤ dist (T.levelRescale j k y) (T.s j k + T.ε j k • T.w j) →
        dist (e (T.sphere j (equivRealProdCLM.symm y))) (e (T.sphere j ∞)) < ε) :
    ∀ᶠ ρ in 𝓝[>] 0, ∀ hρ : 0 < ρ, ∀ᶠ k in atTop, ∀ w : C(OnePoint ℂ, M),
      (∀ y ∈ closedBall (equivRealProdCLM.symm z) ρ, w y = u k (equivRealProdCLM y)) →
      ∃ hw : ∀ y : ℂ, ρ / 2 ≤ ‖y - equivRealProdCLM.symm z‖ →
          ‖y - equivRealProdCLM.symm z‖ ≤ ρ → (w y, T.sphere T.root ∞) ∈ W,
        sphericalClass (sphereCutDisc
          (spherePinch h w (equivRealProdCLM.symm z) (ρ / 2) ρ (T.sphere T.root ∞) hw)
          (equivRealProdCLM.symm z) ((ρ / 2 + ρ) / 2) (T.sphere T.root ∞) (by positivity)
          fun _ hy ↦ spherePinch_apply_coe_of_mem_sphere h w hw (half_lt_self hρ) hy) =
        ∑ j, sphericalClass ⟨T.sphere j, (T.contMDiff_sphere j).continuous⟩ := by
  classical
  -- The constants of the statement for maps of the Riemann sphere, for the tree of `T`.
  obtain ⟨r₀, hr₀, ε, hε, H⟩ :=
    SymplecticGeometry.exists_pos_sphericalClass_sphereCutDisc_spherePinch_eq_sum h he he_inj
      T.parent T.wellFounded_parent T.root (fun i ↦ (T.parent_eq_none_iff i).1)
      (fun i ↦ ⟨T.sphere i, (T.contMDiff_sphere i).continuous⟩)
      (fun i ↦ equivRealProdCLM.symm (T.w i))
      (fun i _ _ hj hk hjk ↦ T.injOn_w i hj hk (equivRealProdCLM.symm.injective hjk))
      (fun _ _ hj ↦ T.isAttached_iff.1 hTa hj)
  -- The three bounds at every level, at the radii `ρ` and `ρ / 2`.
  have hL := fun j ↦ hlev j hε
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hr₀),
    eventually_all.2 hL,
    (eventually_nhdsGT_zero_mul_left (by norm_num : (0 : ℝ) < 1 / 2)) (eventually_all.2 hL)]
    with ρ hρr₀ hL₁ hL₂ hρ
  filter_upwards [eventually_all.2 fun j ↦ hL₁ j (ρ / 4) (by positivity),
    eventually_all.2 fun j ↦ hL₂ j (ρ / 4) (by positivity),
    eventually_all.2 fun j ↦ (T.prop j).eventually_pos,
    eventually_all.2 fun j ↦ (T.isBubbleLevel j).tendsto_scale.eventually self_mem_nhdsWithin,
    eventually_all.2 fun j ↦ eventually_all.2 fun j' ↦
      T.eventually_closedBall_levelRescale_subset j j' (T.prop j).eventually_pos hρ]
    with k hk₁ hk₂ hkε hkε' hkn
  intro w hwu
  have hR := fun j ↦ T.equivRealProdCLM_symm_levelRescale j k
  -- The centres, scales and nested discs of the levels, read in `ℂ`.
  have hp : ∀ j j', T.parent j' = Option.some j →
      equivRealProdCLM.symm (T.s j' k + T.ε j' k • T.w j') =
        equivRealProdCLM.symm (T.s j k + T.ε j k • T.s' j k) +
          ((T.ε j k * T.ε' j k : ℝ) : ℂ) * equivRealProdCLM.symm (T.w j') := fun j j' hj ↦ by
    rw [← hR, BubbleTreeLevels.levelRescale_def, T.s_eq_of_parent_eq_some hj,
      T.ε_eq_of_parent_eq_some hj]
  have ht : ∀ j j', T.parent j' = Option.some j → T.ε j' k = T.ε j k * T.ε' j k :=
    fun j j' hj ↦ by rw [T.ε_eq_of_parent_eq_some hj]
  have hsub : ∀ j j', T.parent j' = Option.some j →
      closedBall (equivRealProdCLM.symm (T.s j k + T.ε j k • T.s' j k) +
          ((T.ε j k * T.ε' j k : ℝ) : ℂ) * equivRealProdCLM.symm (T.w j'))
        ((T.ε j k * T.ε' j k) * ρ) ⊆
      closedBall (equivRealProdCLM.symm (T.s j k + T.ε j k • T.w j)) (T.ε j k * ρ / 2) :=
    fun j j' _ ↦ by rw [← hR]; exact hkn j j'
  -- At the root, the centre is `z` and the scale is `1`.
  have hp₀ : equivRealProdCLM.symm (T.s T.root k + T.ε T.root k • T.w T.root) =
      equivRealProdCLM.symm z := by simp
  have ht₀ : T.ε T.root k = 1 := by simp
  -- The disc of every level lies in the disc of the root.
  have hnest : ∀ j, closedBall (equivRealProdCLM.symm (T.s j k + T.ε j k • T.w j)) (T.ε j k * ρ) ⊆
      closedBall (equivRealProdCLM.symm z) ρ := by
    intro j
    induction SymplecticGeometry.isAncestor_of_forall_parent_eq_none_imp_eq T.wellFounded_parent
        (fun i ↦ (T.parent_eq_none_iff i).1) j
      using IsAncestor.tail_induction_on with
    | refl => rw [hp₀, ht₀, one_mul]
    | @tail b _ _ hc ih =>
      rw [hp _ _ hc, ht _ _ hc]
      exact (hsub _ _ hc).trans ((closedBall_subset_closedBall
        (by linarith [mul_pos (hkε b) hρ])).trans ih)
  have hB := fun j ↦ T.forall_dist_lt_equivRealProdCLM_symm_of_forall_dist_lt j (w := w)
    (fun y hy ↦ hwu y (hnest j hy))
    (by ring : 2 * (1 / 2 * ρ) = ρ) (hk₁ j).1 (hk₁ j).2.1 (hk₂ j).2.1 (hk₂ j).2.2
  obtain ⟨hw, hcl⟩ := H ρ hρ hρr₀ w (fun j ↦ equivRealProdCLM.symm (T.s j k + T.ε j k • T.w j))
    (fun j ↦ T.ε j k) (hkε T.root) (fun j ↦ equivRealProdCLM.symm (T.s j k + T.ε j k • T.s' j k))
    (fun j ↦ T.ε j k * T.ε' j k) (fun j ↦ mul_pos (hkε j) (hkε' j)) hp ht hsub
    (fun j ↦ (hB j).1) (fun j ↦ (hB j).2.1) (fun j ↦ (hB j).2.2)
  refine ⟨fun y hy₁ hy₂ ↦ hw y (by rwa [hp₀, ht₀, one_mul]) (by rwa [hp₀, ht₀, one_mul]), ?_⟩
  refine Eq.trans ?_ hcl
  simp

end TauCeti.SmoothTwoForm.BubbleTreeSpheres

end
