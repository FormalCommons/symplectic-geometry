/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Limit
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubbleTreeGraft

/-!
# The tree of spheres of one sphere component's limit, with its trees at the bubbling points

Let `L : SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit e δ η x v g` be the limit of
reparametrized sphere components of Floer trajectories, with limit sphere `L.w₀`, and suppose that
it does not bubble at `∞`: `(0 : ℝ × ℝ) ∉ L.atInfty.Z`. Each bubbling point of `L.affine` in the
disc of radius `L.r`, and of `L.atInfty` in the disc of radius `L.r⁻¹`, carries a balanced,
stable tree of spheres `S`, attached to each other and, at the root, to the limit sphere
(`SymplecticGeometry.Floer.ChartBubbleTreeLimit.hasAttachedBubbleTree`); the other bubbling points
carry no mass (`SymplecticGeometry.Floer.ChartBubbleTreeLimit.support_subset`).

This file merges them into one rooted tree of bubble levels
`SymplecticGeometry.Floer.BubbleLevelTree 0`, with spheres: its root carries `L.w₀`, and each tree
`S`, pinned at its point (`SymplecticGeometry.Floer.BubbleLevelTree.recenter`), is grafted onto
the root (`SymplecticGeometry.Floer.BubbleLevelTree.graft`) at the coordinate of its point in the
affine chart: a point `z` of the affine chart at `z`, and a point `z ≠ 0` of the chart at `∞` at
`1 / z`. The points of the two charts lie on either side of the circle of radius `L.r`, so the
grafts are at distinct points.

The children of the component, which `L` does not see, are placed afterwards; so the root level
of this tree may be constant with fewer than two children, and only its other levels are shown to
be stable.

## Main results

* `SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit.exists_bubbleLevelTree`: the tree
  of spheres of `L` with its trees at the bubbling points: its spheres are smooth,
  pseudoholomorphic and attached, its root sphere is `L.w₀`, every other level with a constant
  sphere has at least two children, the sum of the energies of its spheres is the limit of the
  energies of the components, and each tree at a bubbling point is a subtree hanging from the
  root at that point, with the same spheres.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Complex Metric Set TauCeti
open scoped Manifold OnePoint TauCeti.ComplexManifold
open SymplecticGeometry (complexCurveOrientation)

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}

/-- **The tree of spheres of a sphere component's limit, with its trees at the bubbling points.**
Let `L` be a `SphereBubbleTreeLimit` that does not bubble at `∞`. There are a rooted tree of bubble
levels `T`, pinned at `0`, and spheres `u a` of its levels, smooth and pseudoholomorphic for
`σ.J L.b₀`, such that:

* the root sphere is `L.w₀`, and the spheres are attached;
* every level other than the root whose sphere is constant has at least two children;
* the energies of the spheres sum to the energy of `L.w₀` plus the masses of the bubbling points
  of `L.affine` and `L.atInfty`, the limit of the energies of the components
  (`SphereBubbleTreeLimit.tendsto_sphereEnergy`);
* every bubbling point `z` of `L.affine` with `|z| < L.r` carries a balanced, stable tree of
  spheres `S`, attached to each other, whose levels embed by an injective `f` into those of `T`:
  the root of `S` goes to a child of the root of `T` found at `z`, every other level keeps its
  point, the children in `T` of a level `f j` are the images of the children of `j` in `S`, and
  the spheres are those of `S`;
* likewise every bubbling point `z` of `L.atInfty` with `|z| < L.r⁻¹`, whose tree hangs from the
  root of `T` at the point `1 / z` of the affine chart. -/
theorem exists_bubbleLevelTree (L : SphereBubbleTreeLimit e δ η x v g)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) :
    ∃ (T : BubbleLevelTree 0) (u : T.ι → OnePoint ℂ → M),
      u T.root = L.w₀ ∧
      (∀ a, ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) (u a)) ∧
      (∀ a, IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
        (σ.J L.b₀) (u a)) ∧
      T.IsAttached u ∧
      (∀ a ≠ T.root, (∀ z z', u a z = u a z') → 2 ≤ Nat.card {b // T.parent b = some a}) ∧
      ∑ a, ω.energy (σ.J L.b₀) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
          (complexCurveOrientation ℂ (OnePoint ℂ)) (u a) =
        ω.energy (σ.J L.b₀) (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ))
            (complexCurveOrientation ℂ (OnePoint ℂ)) L.w₀ +
          ((∑ z ∈ L.affine.Z, L.affine.m z) + ∑ z ∈ L.atInfty.Z, L.atInfty.m z) ∧
      (∀ z ∈ L.affine.Z, ‖equivRealProdCLM.symm z‖ < L.r →
        ∃ S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
            (fun k y ↦ (x k).sphereMap (v k).property (g k (equivRealProdCLM.symm y)))
            (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.affine.m z),
          S.IsBalanced η ∧ S.IsStable ∧ S.IsAttached S.sphere ∧
          ∃ f : S.ι → T.ι, Function.Injective f ∧ T.parent (f S.root) = some T.root ∧
            T.w (f S.root) = z ∧ (∀ j ≠ S.root, T.w (f j) = S.w j) ∧
            (∀ y j, T.parent y = some (f j) ↔ ∃ j', S.parent j' = some j ∧ f j' = y) ∧
            ∀ j, u (f j) = S.sphere j) ∧
      ∀ z ∈ L.atInfty.Z, ‖equivRealProdCLM.symm z‖ < L.r⁻¹ →
        ∃ S : SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
            (fun k y ↦ (x k).sphereMap (v k).property
              (g k (OnePoint.invChart.symm (equivRealProdCLM.symm y))))
            (IsConvergentRoot z) (fun _ ↦ 0) (fun _ ↦ 1) z (L.atInfty.m z),
          S.IsBalanced η ∧ S.IsStable ∧ S.IsAttached S.sphere ∧
          ∃ f : S.ι → T.ι, Function.Injective f ∧ T.parent (f S.root) = some T.root ∧
            T.w (f S.root) = equivRealProdCLM (equivRealProdCLM.symm z)⁻¹ ∧
            (∀ j ≠ S.root, T.w (f j) = S.w j) ∧
            (∀ y j, T.parent y = some (f j) ↔ ∃ j', S.parent j' = some j ∧ f j' = y) ∧
            ∀ j, u (f j) = S.sphere j := by
  classical
  -- The bubbling points that carry a tree, in each chart.
  set A := L.affine.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r with hA
  set B := L.atInfty.Z.filter fun z ↦ ‖equivRealProdCLM.symm z‖ < L.r⁻¹ with hB
  have hAZ (z : A) : z.val ∈ L.affine.Z := (Finset.mem_filter.1 z.property).1
  have hAr (z : A) : equivRealProdCLM.symm z.val ∈ ball (0 : ℂ) L.r :=
    mem_ball_zero_iff.2 (Finset.mem_filter.1 z.property).2
  have hBZ (z : B) : z.val ∈ L.atInfty.Z := (Finset.mem_filter.1 z.property).1
  have hBr (z : B) : equivRealProdCLM.symm z.val ∈ ball (0 : ℂ) L.r⁻¹ :=
    mem_ball_zero_iff.2 (Finset.mem_filter.1 z.property).2
  have hB0 (z : B) : equivRealProdCLM.symm z.val ≠ 0 := fun h ↦
    hL (by simpa [show z.val = 0 from equivRealProdCLM.symm.injective (by simpa using h)]
      using hBZ z)
  choose SA hSA using fun z : A ↦
    hasAttachedBubbleTree_iff.1 (L.affine.hasAttachedBubbleTree z.val (hAZ z) (hAr z))
  choose SB hSB using fun z : B ↦
    hasAttachedBubbleTree_iff.1 (L.atInfty.hasAttachedBubbleTree z.val (hBZ z) (hBr z))
  -- The points of the grafts, in the affine chart, and the trees grafted there.
  let pt : A ⊕ B → ℝ × ℝ :=
    Sum.elim (fun z ↦ z.val) fun z ↦ equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹
  have hpt : pt.Injective := by
    have hr : 0 < L.r := zero_lt_one.trans L.one_lt_r
    have key (z : A) (z' : B) : pt (.inl z) ≠ pt (.inr z') := by
      intro h
      have h₁ := mem_ball_zero_iff.1 (hAr z)
      have h₂ := mem_ball_zero_iff.1 (hBr z')
      have h₃ : equivRealProdCLM.symm z.val = (equivRealProdCLM.symm z'.val)⁻¹ := by
        simpa only [pt, Sum.elim_inl, Sum.elim_inr, ContinuousLinearEquiv.symm_apply_apply,
          inv_inj] using congrArg equivRealProdCLM.symm h
      rw [h₃, norm_inv] at h₁
      have h₄ := (lt_inv_comm₀ (norm_pos_iff.2 (hB0 z')) hr).1 h₂
      exact h₁.not_gt h₄
    rintro (z | z) (z' | z') h
    · exact congrArg _ (Subtype.ext h)
    · exact absurd h (key z z')
    · exact absurd h.symm (key z' z)
    · refine congrArg _ (Subtype.ext (equivRealProdCLM.symm.injective ?_))
      simpa only [pt, Sum.elim_inl, Sum.elim_inr, ContinuousLinearEquiv.symm_apply_apply,
          inv_inj] using congrArg equivRealProdCLM.symm h
  let S : (k : A ⊕ B) → BubbleLevelTree (pt k) := fun k ↦
    match k with
    | .inl z => (SA z).toBubbleLevelTree.recenter _
    | .inr z => (SB z).toBubbleLevelTree.recenter _
  let w : (k : A ⊕ B) → (S k).ι → OnePoint ℂ → M := fun k ↦
    match k with
    | .inl z => (SA z).sphere
    | .inr z => (SB z).sphere
  let T := (BubbleLevelTree.single 0).graft (fun _ ↦ ()) pt S (fun _ _ _ h ↦ hpt h)
    (fun _ _ h ↦ by simp at h)
  let f := BubbleLevelTree.graftInr (BubbleLevelTree.single 0) (fun _ ↦ ()) pt S
    (fun _ _ _ h ↦ hpt h) (fun _ _ h ↦ by simp at h)
  let u := BubbleLevelTree.graftSphere (T := BubbleLevelTree.single 0) (fun _ ↦ L.w₀) w
  refine ⟨T, u, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BubbleLevelTree.graftSphere_graft_root ..
  · intro a
    induction a using BubbleLevelTree.graft_induction with
    | inl a => simpa [u] using L.contMDiff
    | inr k j =>
      rcases k with z | z
      · simpa [u, w] using (SA z).contMDiff_sphere j
      · simpa [u, w] using (SB z).contMDiff_sphere j
  · intro a
    induction a using BubbleLevelTree.graft_induction with
    | inl a => simpa [u] using L.isPseudoholomorphic
    | inr k j =>
      rcases k with z | z
      · simpa [u, w] using (SA z).isPseudoholomorphic_sphere j
      · simpa [u, w] using (SB z).isPseudoholomorphic_sphere j
  · refine BubbleLevelTree.isAttached_graftSphere _ _ _
      (BubbleLevelTree.isAttached_iff.2 fun _ _ h ↦ by simp at h) (fun k ↦ ?_) (fun k ↦ ?_)
    · rcases k with z | z
      · exact (BubbleLevelTree.isAttached_recenter_iff _ _).2 (hSA z).2.2.1
      · exact (BubbleLevelTree.isAttached_recenter_iff _ _).2 (hSB z).2.2.1
    · rcases k with z | z
      · simpa [w, S, pt] using (hSA z).2.2.2
      · have h := (hSB z).2.2.2
        rw [OnePoint.invChart_symm_of_ne_zero (hB0 z)] at h
        simpa only [w, S, pt, Sum.elim_inr, ContinuousLinearEquiv.symm_apply_apply] using h
  · intro a ha hu
    induction a using BubbleLevelTree.graft_induction with
    | inl a => exact absurd (by simp [T]) ha
    | inr k j =>
      refine le_trans ?_
        (BubbleLevelTree.natCard_parent_eq_some_le_natCard_graft_inr _ _ _ _ _ _ k j)
      rcases k with z | z
      · exact (SA z).two_le_natCard_of_sphere_eq j ((hSA z).2.1.two_le_card j)
          (by simpa [u, w] using hu)
      · exact (SB z).two_le_natCard_of_sphere_eq j ((hSB z).2.1.two_le_card j)
          (by simpa [u, w] using hu)
  · rw [BubbleLevelTree.sum_graftSphere, Fintype.sum_sum_type]
    have hsumA : ∑ z : A, L.affine.m z.val = ∑ z ∈ L.affine.Z, L.affine.m z := by
      rw [Finset.sum_coe_sort A L.affine.m, hA, Finset.sum_filter_of_ne]
      intro z _ hz
      exact mem_ball_zero_iff.1 (L.affine.support_subset hz).2
    have hsumB : ∑ z : B, L.atInfty.m z.val = ∑ z ∈ L.atInfty.Z, L.atInfty.m z := by
      rw [Finset.sum_coe_sort B L.atInfty.m, hB, Finset.sum_filter_of_ne]
      intro z _ hz
      exact mem_ball_zero_iff.1 (L.atInfty.support_subset hz).2
    simp only [Finset.univ_unique, Finset.sum_singleton, ← hsumA, ← hsumB, w]
    congr 2
    · exact Finset.sum_congr rfl fun z _ ↦ (SA z).eq_sum_energy.symm
    · exact Finset.sum_congr rfl fun z _ ↦ (SB z).eq_sum_energy.symm
  · intro z hz hzr
    have hzA : z ∈ A := Finset.mem_filter.2 ⟨hz, hzr⟩
    refine ⟨SA ⟨z, hzA⟩, (hSA _).1, (hSA _).2.1, (hSA _).2.2.1,
      f (.inl ⟨z, hzA⟩), BubbleLevelTree.graftInr_injective .., ?_, ?_, ?_, ?_, ?_⟩
    · exact BubbleLevelTree.graft_parent_graftInr_root (BubbleLevelTree.single 0) _ pt S _ _
        (.inl ⟨z, hzA⟩) |>.trans (congrArg some (BubbleLevelTree.graft_root ..).symm)
    · simp [T, f, S, pt]
    · intro j hj
      exact (BubbleLevelTree.graft_w_graftInr ..).trans (BubbleLevelTree.recenter_w_of_ne _ _ hj)
    · intro y j
      rw [BubbleLevelTree.graft_parent_eq_some_graftInr_iff]
      exact ⟨fun ⟨j', h, h'⟩ ↦ ⟨j', h', h.symm⟩, fun ⟨j', h', h⟩ ↦ ⟨j', h.symm, h'⟩⟩
    · intro j
      simp [u, w, f]
  · intro z hz hzr
    have hzB : z ∈ B := Finset.mem_filter.2 ⟨hz, hzr⟩
    refine ⟨SB ⟨z, hzB⟩, (hSB _).1, (hSB _).2.1, (hSB _).2.2.1,
      f (.inr ⟨z, hzB⟩), BubbleLevelTree.graftInr_injective .., ?_, ?_, ?_, ?_, ?_⟩
    · exact BubbleLevelTree.graft_parent_graftInr_root (BubbleLevelTree.single 0) _ pt S _ _
        (.inr ⟨z, hzB⟩) |>.trans (congrArg some (BubbleLevelTree.graft_root ..).symm)
    · simp [T, f, S, pt]
    · intro j hj
      exact (BubbleLevelTree.graft_w_graftInr ..).trans (BubbleLevelTree.recenter_w_of_ne _ _ hj)
    · intro y j
      rw [BubbleLevelTree.graft_parent_eq_some_graftInr_iff]
      exact ⟨fun ⟨j', h, h'⟩ ↦ ⟨j', h', h.symm⟩, fun ⟨j', h', h⟩ ↦ ⟨j', h.symm, h'⟩⟩
    · intro j
      simp [u, w, f]

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

end
