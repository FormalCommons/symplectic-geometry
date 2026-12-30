/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.NodeChart.Chart
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.NodeBranch
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Proj
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Converse
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Thick
import SymplecticGeometry.Analysis.Normed.Group.Pi

/-!
# The regluing is open onto the fibre at the nodes that stay

Let `e` be a branch from the component `v₀` to the component `v₁` whose node stays (`τ e.1 = 0`),
with moved flag points `w₀ = Z e *ᵥ ![σ e, 1]` on `v₀` and `w₁ = Z e.rev *ᵥ ![σ e.rev, 1]` on
`v₁`. The regluing with an extra point `TreeCurve.reglueMove` sends both to one node `P` of the
fibre of the universal curve over `TreeCurve.reglueBase`. This file shows that, for `((σ, τ), x)`
near `((0, 0), x₀)`, the images of any neighbourhoods of `w₀` and of `w₁` in the plumbed domains of
their components together form a neighbourhood of `P` in that fibre
(`TreeCurve.eventually_reglueMove_image_union_mem_nhdsWithin_of_eq_zero`). With
`TreeCurve.eventually_reglueMove_image_mem_nhdsWithin` (`Smooth/Reglue/Open.lean`), at the points
at no node that stays, this makes the image of the regluing open in the fibre.

Take a node chart at `P` (`SymplecticGeometry.StableCurve.exists_isNodeChart_of_mem_nodeLocus`,
which applies by `TreeCurve.eventually_forall_reglueMove_mem_nodeLocus`). By
`TreeCurve.eventually_nodeBranch_subset_image_reglueMove`, the images of the points near `w₀` not
proportional to `w₀` contain one of the two branches of the fibre through `P`, and so do the
images of the points near `w₁` not proportional to `w₁`. These two sets of images are disjoint:
by `TreeCurve.eventually_reglueMove_eq_iff_exists_regluePlumbingRel`, two such points with the same
image would be related by the plumbing at a branch from `v₀` to `v₁`, which is `e` since `C` is a
tree, and at the node of `e`, which stays, only points proportional to `w₀` are related
(`TreeCurve.regluePlumbingRel_iff_of_eq_zero`). As the branches are nonempty, the two sides fill
different branches, and the two branches with the node form a neighbourhood of the node in the
fibre (`SymplecticGeometry.IsNodeChart.nodeZBranch_union_nodeWBranch_union_mem_nhdsWithin`).

## Main results

* `TreeCurve.eventually_reglueMove_image_union_mem_nhdsWithin_of_eq_zero`:
  near `((0, 0), x₀)`, at a node that stays, the images under the regluing with an extra point of
  neighbourhoods of its two moved flag points form a neighbourhood of the node in the fibre over
  `reglueBase`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*][McDuffSalamon2012],
  Appendix D.
-/

public section

open Set Filter Topology Matrix TauCeti NodalGluing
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
include hy hZ in
/-- **The regluing is open onto the fibre at the nodes that stay.** Let `C` be stable, let every
`Z e` be invertible, and let `y` be homogeneous coordinates of the actual special points of `C`
(`hyC`) such that two special points of one component with dependent coordinates are equal, with
`y (inl e) = Z e *ᵥ ![0, 1]`. Let the closed discs of radius `2` in the coordinates `Z e` be
pairwise disjoint on each component and miss its marks (`TreeCurve.RadiusTwoDiscs`). Then for
`((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`, for every branch `e` from a
component `v₀` to a component `v₁` whose node stays (`τ e.1 = 0`), with moved flag points
`w₀ = Z e *ᵥ ![σ e, 1]` and `w₁ = Z e.rev *ᵥ ![σ e.rev, 1]`, and all neighbourhoods `N₀` of `w₀`
and `N₁` of `w₁`, the images of `N₀ ∩ C.regluePlumbedDomain Z σ τ v₀` under
`C.reglueMove hC y Z σ τ x v₀` and of `N₁ ∩ C.regluePlumbedDomain Z σ τ v₁` under
`C.reglueMove hC y Z σ τ x v₁` together form a neighbourhood of `C.reglueMove hC y Z σ τ x v₀ w₀`
within the fibre of `proj` over `C.reglueBase hC y Z σ τ x`. The neighbourhood of
`((0, 0), x₀)` does not depend on `e`, `N₀` or `N₁`. -/
theorem eventually_reglueMove_image_union_mem_nhdsWithin_of_eq_zero
    [hL : Fact (3 ≤ Fintype.card (K ⊕ M))] (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v₀ v₁ : C.V) (e : (serreGraph C.data).E), (serreGraph C.data).src e = v₀ →
      (serreGraph C.data).tgt e = v₁ → p.1.2 e.1 = 0 →
      ∀ N₀ ∈ 𝓝 (Z e *ᵥ ![p.1.1 e, 1]),
      ∀ N₁ ∈ 𝓝 (Z ((serreGraph C.data).rev e) *ᵥ ![p.1.1 ((serreGraph C.data).rev e), 1]),
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v₀ '' (N₀ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₀) ∪
            C.reglueMove hC y Z p.1.1 p.1.2 p.2 v₁ ''
              (N₁ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₁) ∈
          𝓝[proj hL.out ⁻¹' {C.reglueBase hC y Z p.1.1 p.1.2 p.2}]
            (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v₀ (Z e *ᵥ ![p.1.1 e, 1])) := by
  have hτ1 : ∀ᶠ p in 𝓝 (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), ∀ f, ‖p.2 f‖ < 1 :=
    (continuous_snd.tendsto (0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ))).eventually
      (Pi.eventually_forall_norm_lt one_pos)
  filter_upwards [(continuous_fst.tendsto _).eventually hτ1,
    C.eventually_forall_eventually_continuousAt_and_mem_reglueThickDomain y hy hZ hC hdet,
    C.eventually_nodeBranch_subset_image_reglueMove y hy hZ hC hdet hyC hD,
    C.eventually_reglueMove_eq_of_regluePlumbingRel_of_eq_zero y hy hZ hC hdet,
    C.eventually_forall_reglueMove_mem_nodeLocus y hy hZ hC hdet,
    C.eventually_forall_proj_reglueMove_of_isAtStayingNode y hy hZ hL.out hC hdet hyC
      hD.branchCoordsSeparated,
    C.eventually_reglueMove_eq_iff_exists_regluePlumbingRel y hy hZ hC hdet hyC hD]
    with p hτ hct hNB heq hnode hproj₀ hrel v₀ v₁ e hv₀ hv₁ he N₀ hN₀ N₁ hN₁
  set e' := (serreGraph C.data).rev e
  have hne (f : (serreGraph C.data).E) : Z f *ᵥ ![p.1.1 f, 1] ≠ 0 := fun h0 ↦
    one_ne_zero (congrFun (eq_zero_of_mulVec_eq_zero (hdet f) h0) 1)
  have hdet_self (u : Fin 2 → ℂ) : (of ![u, u]).det = 0 := by
    rw [det_fin_two]; simp only [of_apply, cons_val_zero, cons_val_one]; ring
  have he' : p.1.2 e'.1 = 0 := by rwa [serreGraph_rev_fst]
  have hev₀ : (flagPoint C.data e).1 = v₀ := (serreGraph_src e).symm.trans hv₀
  have hev₁ : (flagPoint C.data e').1 = v₁ :=
    (serreGraph_src _).symm.trans ((SerreGraph.src_rev _ e).trans hv₁)
  have hst₀ : C.IsAtStayingNode Z p.1.1 p.1.2 v₀ (Z e *ᵥ ![p.1.1 e, 1]) :=
    (C.isAtStayingNode_def Z p.1.1 p.1.2 v₀ _).2 ⟨e, hev₀, he, hdet_self _⟩
  -- The two moved flag points have the same image `P`, a node over `reglueBase`.
  have hP : C.reglueMove hC y Z p.1.1 p.1.2 p.2 v₀ (Z e *ᵥ ![p.1.1 e, 1]) =
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v₁ (Z e' *ᵥ ![p.1.1 e', 1]) :=
    heq v₀ v₁ e hv₀ hv₁ he _ _ ((C.regluePlumbingRel_iff_of_eq_zero he (hdet e) (hdet e')).2
      ⟨⟨hne e, hdet_self _⟩, hne e', hdet_self _⟩)
  -- A node chart at `P`, and the branches that the two sides fill.
  obtain ⟨U, V, t, φ, hφ, -⟩ := exists_isNodeChart_of_mem_nodeLocus (hnode v₀ _ (hne e) hst₀)
  have hφ₁ := hφ
  rw [hP] at hφ₁
  obtain ⟨r₀, hr₀, h₀⟩ := hNB v₀ e hev₀ he hφ N₀ hN₀
  obtain ⟨r₁, hr₁, h₁⟩ := hNB v₁ e' hev₁ he' hφ₁ N₁ hN₁
  rw [← hP] at h₁
  rw [← hproj₀ v₀ _ (hne e) hst₀]
  set R₀ := C.reglueMove hC y Z p.1.1 p.1.2 p.2 v₀
  set R₁ := C.reglueMove hC y Z p.1.1 p.1.2 p.2 v₁
  set w₀ := Z e *ᵥ ![p.1.1 e, 1]
  set w₁ := Z e' *ᵥ ![p.1.1 e', 1]
  -- The moved flag point `w₀` lies in the plumbed domain of `v₀`.
  have hw₀P : w₀ ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v₀ :=
    C.mem_regluePlumbedDomain_of_mem_reglueThickDomain_of_ne_zero hτ (fun f _ _ ↦ hdet f)
      (hct v₀ e hev₀ he).self_of_nhds.2 (hne e)
  -- No point is the image of a point near `w₀` not proportional to `w₀` and of a point near `w₁`
  -- not proportional to `w₁`.
  have hdisj {T : Set (Moduli (Option (K ⊕ M)))} (hT : T.Nonempty)
      (hT₀ : T ⊆ R₀ '' {w ∈ N₀ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₀ | (of ![w₀, w]).det ≠ 0})
      (hT₁ : T ⊆ R₁ '' {w ∈ N₁ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₁ | (of ![w₁, w]).det ≠ 0}) :
      False := by
    obtain ⟨q, hq⟩ := hT
    obtain ⟨w, ⟨⟨-, hwP⟩, hw⟩, hwq⟩ := hT₀ hq
    obtain ⟨w', ⟨⟨-, hwP'⟩, hw'⟩, hwq'⟩ := hT₁ hq
    -- A point not proportional to another is nonzero.
    have hne' {a b : Fin 2 → ℂ} (h : (of ![a, b]).det ≠ 0) : b ≠ 0 := fun hb ↦
      h (by simp [hb, det_fin_two])
    have hvv : v₀ ≠ v₁ := fun h ↦ C.isTree.isAcyclic.src_ne_tgt e (hv₀.trans (h.trans hv₁.symm))
    obtain ⟨f, hf₀, hf₁, hr⟩ := (hrel v₀ v₁ w w' hwP hwP'
      (hne' hw) (hne' hw') (.inl hvv)).1 (hwq.trans hwq'.symm)
    obtain rfl : f = e := C.isTree.isAcyclic.eq_of_src_eq_of_tgt_eq (hf₀.trans hv₀.symm)
      (hf₁.trans hv₁.symm)
    exact hw ((C.regluePlumbingRel_iff_of_eq_zero he (hdet f) (hdet e')).1 hr).1.2
  have hsub₀ : R₀ '' {w ∈ N₀ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₀ | (of ![w₀, w]).det ≠ 0} ⊆
      R₀ '' (N₀ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₀) ∪
        R₁ '' (N₁ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₁) :=
    (image_mono (sep_subset _ _)).trans subset_union_left
  have hsub₁ : R₁ '' {w ∈ N₁ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₁ | (of ![w₁, w]).det ≠ 0} ⊆
      R₀ '' (N₀ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₀) ∪
        R₁ '' (N₁ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₁) :=
    (image_mono (sep_subset _ _)).trans subset_union_right
  have hr : 0 < min r₀ r₁ := lt_min hr₀ hr₁
  refine mem_of_superset (hφ.nodeZBranch_union_nodeWBranch_union_mem_nhdsWithin hr) ?_
  have hPmem : {R₀ w₀} ⊆ R₀ '' (N₀ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₀) ∪
      R₁ '' (N₁ ∩ C.regluePlumbedDomain Z p.1.1 p.1.2 v₁) :=
    singleton_subset_iff.2 (.inl ⟨w₀, ⟨mem_of_mem_nhds hN₀, hw₀P⟩, rfl⟩)
  rcases h₀ with hZ₀ | hW₀ <;> rcases h₁ with hZ₁ | hW₁
  · exact (hdisj (hφ.nodeZBranch_nonempty hr) ((nodeZBranch_mono (min_le_left _ _)).trans hZ₀)
      ((nodeZBranch_mono (min_le_right _ _)).trans hZ₁)).elim
  · exact union_subset (union_subset ((nodeZBranch_mono (min_le_left _ _)).trans (hZ₀.trans hsub₀))
      ((nodeWBranch_mono (min_le_right _ _)).trans (hW₁.trans hsub₁))) hPmem
  · exact union_subset (union_subset ((nodeZBranch_mono (min_le_right _ _)).trans (hZ₁.trans hsub₁))
      ((nodeWBranch_mono (min_le_left _ _)).trans (hW₀.trans hsub₀))) hPmem
  · exact (hdisj (hφ.nodeWBranch_nonempty hr) ((nodeWBranch_mono (min_le_left _ _)).trans hW₀)
      ((nodeWBranch_mono (min_le_right _ _)).trans hW₁)).elim

end TreeCurve

end SymplecticGeometry.StableCurve

end
