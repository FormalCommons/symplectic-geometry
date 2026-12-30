/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.NodeChart.Chart
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.OffNodeLocus
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Open
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Proj
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Thick
import SymplecticGeometry.Analysis.Normed.Group.Pi
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Near a node that stays, one side of the node fills a branch of a node chart

Let `e` be a branch on a component `v` whose node stays (`τ e.1 = 0`), and let
`w₀ = Z e *ᵥ ![σ e, 1]` be its moved flag point. The regluing with an extra point
`TreeCurve.reglueMove` sends `w₀` to a node `P` of the fibre of the universal curve over
`TreeCurve.reglueBase`. This file shows that, for `((σ, τ), x)` near `((0, 0), x₀)`, the images
of the points of `v` near `w₀` that are not proportional to `w₀` contain one of the two branches,
of some radius `r > 0`, of the fibre through `P` in any node chart at `P`
(`TreeCurve.eventually_nodeBranch_subset_image_reglueMove`).

The argument is topological, and its core is a statement about node charts alone
(`SymplecticGeometry.IsNodeChart.exists_nodeBranch_subset_image`, in `StableMap/NodeChart.lean`):
a continuous map `g` from a closed disc around `0 ∈ ℂ` into the fibre through the node, which sends
only `0` to the node and maps the punctured open disc onto a set open in the fibre, fills a branch.
Here `g s = reglueMove v (w₀ + s • u)` for a direction `u` not proportional to `w₀`. It is
continuous near `0`, and `w₀ + s • u` lies in the thick domain there, hence in the plumbed
domain (`TreeCurve.eventually_forall_eventually_continuousAt_and_mem_reglueThickDomain`). For
`s ≠ 0` small, `w₀ + s • u` is at no node that stays
(`TreeCurve.eventually_not_isAtStayingNode_add_smul`), so `g s` lies over `reglueBase`, off the
node locus, and the regluing is open onto the fibre along the line there
(`TreeCurve.eventually_reglueMove_line_image_mem_nhdsWithin`). The point `g 0 = P` lies over
`reglueBase` (`TreeCurve.eventually_forall_proj_reglueMove_of_isAtStayingNode`) and in the node
locus (`TreeCurve.eventually_forall_reglueMove_mem_nodeLocus`), so `g s ≠ P` for `s ≠ 0`.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.eventually_nodeBranch_subset_image_reglueMove`: near
  `((0, 0), x₀)`, the images under the regluing with an extra point of the points near the moved
  flag point of a branch whose node stays, not proportional to it, fill a branch of any node chart
  at the image of that flag point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set Filter Topology Metric Matrix TauCeti NodalGluing
open scoped Matrix Manifold

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

variable [Fintype K] [Fintype M] [DecidableEq K] [DecidableEq M]
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

open scoped Moduli in
/-- Step of `TreeCurve.eventually_nodeBranch_subset_image_reglueMove`, for fixed `(σ, τ, x)` at
which the regluing with an extra point lies over `reglueBase`, off the node locus, and is open onto
the fibre along complex lines at the nonzero points of the plumbed domain of `v` at no node that
stays; lies over `reglueBase` and in the node locus at the moved flag point `w₀` of a branch `e`
on `v` whose node stays; and is continuous near `w₀`, where the points lie in the thick domain. -/
private theorem nodeBranch_subset_image_reglueMove_of_forall [hL : Fact (3 ≤ Fintype.card (K ⊕ M))]
    {hC : C.IsStable} (hdet : ∀ e, (Z e).det ≠ 0) {σ : (serreGraph C.data).E → ℂ}
    {τ : C.Flag → ℂ} {x : M → Fin 2 → ℂ} {v : C.V} {e : (serreGraph C.data).E}
    (hev : (flagPoint C.data e).1 = v) (he : τ e.1 = 0) (hτ : ∀ f, ‖τ f‖ < 1)
    (hct : ∀ᶠ w in 𝓝 (Z e *ᵥ ![σ e, 1]), ContinuousAt (C.reglueMove hC y Z σ τ x v) w ∧
      w ∈ C.reglueThickDomain Z σ τ v)
    (hproj : ∀ w : Fin 2 → ℂ, w ≠ 0 → w ∈ C.regluePlumbedDomain Z σ τ v →
      ¬ C.IsAtStayingNode Z σ τ v w →
        proj hL.out (C.reglueMove hC y Z σ τ x v w) = C.reglueBase hC y Z σ τ x)
    (hproj₀ : proj hL.out (C.reglueMove hC y Z σ τ x v (Z e *ᵥ ![σ e, 1])) =
      C.reglueBase hC y Z σ τ x)
    (hoff : ∀ w : Fin 2 → ℂ, w ≠ 0 → w ∈ C.regluePlumbedDomain Z σ τ v →
      ¬ C.IsAtStayingNode Z σ τ v w → C.reglueMove hC y Z σ τ x v w ∉ nodeLocus (K ⊕ M))
    (hnode : C.reglueMove hC y Z σ τ x v (Z e *ᵥ ![σ e, 1]) ∈ nodeLocus (K ⊕ M))
    (hline : ∀ w : Fin 2 → ℂ, w ≠ 0 → w ∈ C.regluePlumbedDomain Z σ τ v →
      ¬ C.IsAtStayingNode Z σ τ v w → ∀ u : Fin 2 → ℂ, (of ![w, u]).det ≠ 0 →
      ∀ N ∈ 𝓝 (0 : ℂ), (fun s : ℂ ↦ C.reglueMove hC y Z σ τ x v (w + s • u)) ''
          {s ∈ N | w + s • u ∈ C.regluePlumbedDomain Z σ τ v} ∈
        𝓝[proj hL.out ⁻¹' {C.reglueBase hC y Z σ τ x}] (C.reglueMove hC y Z σ τ x v w))
    {U : Set (Moduli (Option (K ⊕ M)))} {V : Set (Moduli (K ⊕ M))} {t : Moduli (K ⊕ M) → ℂ}
    {φ : Moduli (Option (K ⊕ M)) → Moduli (K ⊕ M) × ℂ × ℂ}
    (hφ : IsNodeChart 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) (proj hL.out)
      ((↑) : curveSmoothLocus (K ⊕ M) → Moduli (Option (K ⊕ M)))
      curveSmoothLocusVerticalStructure (C.reglueMove hC y Z σ τ x v (Z e *ᵥ ![σ e, 1])) U V t φ)
    {N : Set (Fin 2 → ℂ)} (hN : N ∈ 𝓝 (Z e *ᵥ ![σ e, 1])) :
    ∃ r > 0,
      nodeZBranch (proj hL.out) U φ (C.reglueMove hC y Z σ τ x v (Z e *ᵥ ![σ e, 1])) r ⊆
        C.reglueMove hC y Z σ τ x v '' {w ∈ N ∩ C.regluePlumbedDomain Z σ τ v |
          (of ![Z e *ᵥ ![σ e, 1], w]).det ≠ 0} ∨
      nodeWBranch (proj hL.out) U φ (C.reglueMove hC y Z σ τ x v (Z e *ᵥ ![σ e, 1])) r ⊆
        C.reglueMove hC y Z σ τ x v '' {w ∈ N ∩ C.regluePlumbedDomain Z σ τ v |
          (of ![Z e *ᵥ ![σ e, 1], w]).det ≠ 0} := by
  set R := C.reglueMove hC y Z σ τ x v
  set w₀ := Z e *ᵥ ![σ e, 1]
  have hw₀ : w₀ ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero (hdet e) h0) 1)
  -- The line `γ` through `w₀` in a direction `u` not proportional to `w₀`.
  obtain ⟨u, hu⟩ := exists_det_ne_zero_of_ne_zero hw₀
  set γ : ℂ → Fin 2 → ℂ := fun s ↦ w₀ + s • u
  have hγc : Continuous γ := by fun_prop
  have hγ0 : γ 0 = w₀ := by simp [γ]
  have hdetγ (s : ℂ) : (of ![w₀, γ s]).det = s * (of ![w₀, u]).det := by
    rw [det_of_add_smul_right]
    simp [det_fin_two, mul_comm]
  have hdetu (s : ℂ) : (of ![γ s, u]).det = (of ![w₀, u]).det := by
    simp only [γ, det_fin_two, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cons_val_zero, cons_val_one]
    ring
  -- Near `0`, the regluing is continuous along the line, which stays in `N`, in the thick domain
  -- and off `0`; off `0`, the line is at no node that stays.
  have hnear : ∀ᶠ s in 𝓝 (0 : ℂ), ContinuousAt (fun s ↦ R (γ s)) s ∧ γ s ∈ N ∧
      γ s ∈ C.reglueThickDomain Z σ τ v ∧ γ s ≠ 0 :=
    ((hγ0 ▸ hγc.tendsto 0).eventually (hct.and ((eventually_mem_set.2 hN).and
      (eventually_ne_nhds hw₀)))).mono fun s hs ↦
        ⟨hs.1.1.comp hγc.continuousAt, hs.2.1, hs.1.2, hs.2.2⟩
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff_ball.1
    (hnear.and (eventually_nhdsWithin_iff.1 (C.eventually_not_isAtStayingNode_add_smul hdet σ τ v
      hu)))
  -- The facts at the points of the closed disc of radius `ρ = ε / 2`.
  set ρ := ε / 2
  have hρε {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) ρ) : s ∈ ball (0 : ℂ) ε :=
    closedBall_subset_ball (half_lt_self hε) hs
  have hP {s : ℂ} (hs : s ∈ closedBall (0 : ℂ) ρ) (hs0 : s ≠ 0) :
      γ s ≠ 0 ∧ γ s ∈ C.regluePlumbedDomain Z σ τ v ∧ ¬ C.IsAtStayingNode Z σ τ v (γ s) :=
    ⟨(hεs s (hρε hs)).1.2.2.2,
      C.mem_regluePlumbedDomain_of_mem_reglueThickDomain_of_ne_zero hτ (fun e _ _ ↦ hdet e)
        (hεs s (hρε hs)).1.2.2.1 (hεs s (hρε hs)).1.2.2.2, (hεs s (hρε hs)).2 hs0⟩
  have hR0 : R (γ 0) = R w₀ := by rw [hγ0]
  have hF : ∀ s ∈ closedBall (0 : ℂ) ρ, proj hL.out (R (γ s)) = proj hL.out (R w₀) := fun s hs ↦ by
    by_cases hs0 : s = 0
    · rw [hs0, hR0]
    · exact (hproj _ (hP hs hs0).1 (hP hs hs0).2.1 (hP hs hs0).2.2).trans hproj₀.symm
  obtain ⟨r, hr, hsub⟩ := hφ.exists_nodeBranch_subset_image (g := fun s ↦ R (γ s))
    (half_pos hε) (fun s hs ↦ (hεs s (hρε hs)).1.1.continuousWithinAt) hR0 hF
    (fun s hs hs0 heq ↦ hoff _ (hP hs hs0).1 (hP hs hs0).2.1 (hP hs hs0).2.2
      (by convert hnode using 1))
    (fun s hs hs0 ↦ by
      have hsc := ball_subset_closedBall hs
      -- Along the line through `γ s` in the direction `u`, near the parameter `0`.
      have hN' : (fun s' : ℂ ↦ s + s') ⁻¹' (ball 0 ρ \ {0}) ∈ 𝓝 (0 : ℂ) := by
        refine (by fun_prop : Continuous fun s' : ℂ ↦ s + s').continuousAt.preimage_mem_nhds ?_
        rw [add_zero]
        exact (isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hs, hs0⟩
      have hm := hline (γ s) (hP hsc hs0).1 (hP hsc hs0).2.1 (hP hsc hs0).2.2 u
        (by rw [hdetu]; exact hu) _ hN'
      rw [← hproj₀] at hm
      refine mem_of_superset hm ?_
      rintro _ ⟨s', ⟨hs', -⟩, rfl⟩
      refine ⟨s + s', hs', ?_⟩
      simp only [R, γ, add_smul, add_assoc])
  -- The image of the punctured open disc lies in the required set.
  have himg : (fun s ↦ R (γ s)) '' (ball 0 ρ \ {0}) ⊆
      R '' {w ∈ N ∩ C.regluePlumbedDomain Z σ τ v | (of ![w₀, w]).det ≠ 0} := by
    rintro _ ⟨s, ⟨hs, hs0⟩, rfl⟩
    have hsc := ball_subset_closedBall hs
    exact ⟨γ s, ⟨⟨(hεs s (hρε hsc)).1.2.1, (hP hsc hs0).2.1⟩,
      by rw [hdetγ]; exact mul_ne_zero hs0 hu⟩, rfl⟩
  exact ⟨r, hr, hsub.imp (fun h ↦ h.trans himg) (fun h ↦ h.trans himg)⟩

open scoped Moduli in
include hy hZ in
/-- **Near a node that stays, the images of one side fill a branch of a node chart.** Let `C` be
stable, let every `Z e` be invertible, and let `y` be homogeneous coordinates of the actual special
points of `C` (`hyC`) such that two special points of one component with dependent coordinates are
equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Let the closed discs of radius `2` in the coordinates
`Z e` be pairwise disjoint on each component and miss its marks (`TreeCurve.RadiusTwoDiscs`). Then
for `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every branch `e` on a
component `v` whose node stays (`τ e.1 = 0`), with moved flag point `w₀ = Z e *ᵥ ![σ e, 1]`, every
node chart at `P = C.reglueMove hC y Z σ τ x v w₀` and every neighbourhood `N` of `w₀`, there is
`r > 0` such that one of the two branches of radius `r` of the fibre through `P` in the chart lies
in the image under `C.reglueMove hC y Z σ τ x v` of the points `w` of `N` in the plumbed domain of
`(σ, τ)` on `v` that are not proportional to `w₀`. -/
theorem eventually_nodeBranch_subset_image_reglueMove [hL : Fact (3 ≤ Fintype.card (K ⊕ M))]
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (e : (serreGraph C.data).E), (flagPoint C.data e).1 = v → p.1.2 e.1 = 0 →
      ∀ {U : Set (Moduli (Option (K ⊕ M)))} {V : Set (Moduli (K ⊕ M))} {t : Moduli (K ⊕ M) → ℂ}
        {φ : Moduli (Option (K ⊕ M)) → Moduli (K ⊕ M) × ℂ × ℂ},
      IsNodeChart 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * Fintype.card (K ⊕ M) - 6))) (proj hL.out)
        ((↑) : curveSmoothLocus (K ⊕ M) → Moduli (Option (K ⊕ M)))
        curveSmoothLocusVerticalStructure
        (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v (Z e *ᵥ ![p.1.1 e, 1])) U V t φ →
      ∀ N ∈ 𝓝 (Z e *ᵥ ![p.1.1 e, 1]), ∃ r > 0,
        nodeZBranch (proj hL.out) U φ
            (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v (Z e *ᵥ ![p.1.1 e, 1])) r ⊆
          C.reglueMove hC y Z p.1.1 p.1.2 p.2 v ''
            {w ∈ N ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v |
              (of ![Z e *ᵥ ![p.1.1 e, 1], w]).det ≠ 0} ∨
        nodeWBranch (proj hL.out) U φ
            (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v (Z e *ᵥ ![p.1.1 e, 1])) r ⊆
          C.reglueMove hC y Z p.1.1 p.1.2 p.2 v ''
            {w ∈ N ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v |
              (of ![Z e *ᵥ ![p.1.1 e, 1], w]).det ≠ 0} := by
  have hsep := hD.branchCoordsSeparated
  have hτ1 : ∀ᶠ p in 𝓝 (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), ∀ f, ‖p.2 f‖ < 1 :=
    (continuous_snd.tendsto (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ))).eventually
      (Pi.eventually_forall_norm_lt one_pos)
  filter_upwards [(continuous_fst.tendsto _).eventually hτ1,
    C.eventually_forall_eventually_continuousAt_and_mem_reglueThickDomain y hy hZ hC hdet,
    C.eventually_forall_proj_reglueMove_of_mem_regluePlumbedDomain y hy hZ hL.out hC hdet hyC hsep,
    C.eventually_forall_proj_reglueMove_of_isAtStayingNode y hy hZ hL.out hC hdet hyC hsep,
    C.eventually_forall_reglueMove_notMem_nodeLocus_of_mem_regluePlumbedDomain y hy hZ hC hdet
      hyC hsep,
    C.eventually_forall_reglueMove_mem_nodeLocus y hy hZ hC hdet,
    C.eventually_reglueMove_line_image_mem_nhdsWithin y hy hZ hL.out hC hdet hyC hD]
    with p hτ hct hproj hproj₀ hoff hnode hline v e hev he U V t φ hφ N hN
  -- The moved flag point of `e` is a nonzero point at a node that stays.
  have hw₀ : Z e *ᵥ ![p.1.1 e, 1] ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero (hdet e) h0) 1)
  have hst₀ : C.IsAtStayingNode Z p.1.1 p.1.2 v (Z e *ᵥ ![p.1.1 e, 1]) :=
    (C.isAtStayingNode_def Z p.1.1 p.1.2 v _).2 ⟨e, hev, he, by
      rw [det_fin_two]; simp only [of_apply, cons_val_zero, cons_val_one]; ring⟩
  exact C.nodeBranch_subset_image_reglueMove_of_forall y hdet hev he hτ (hct v e hev he) (hproj v)
    (hproj₀ v _ hw₀ hst₀) (hoff v) (hnode v _ hw₀ hst₀) (hline v) hφ hN

end TreeCurve

end SymplecticGeometry.StableCurve

end
