/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Moduli
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.NodeLocus
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.BubbleNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Stratum
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# Finite cross ratios across a glued node

On a tree of spheres `C : TreeCurve L` with Möbius coordinates `Z e` at the branches, the cross
ratios `TreeCurve.branchCrossRatios C Z σ τ m` of the plumbing are computed from the vectors of
the marks on the component `crossRatioComponent C q` of each quadruple `q`
(`Smooth/Plumbing/Branch.lean`). If the gluing parameter `τ f` of a node does not vanish, the
branch matrix over `f` is invertible, so two marks beyond `f` whose vectors are independent on
the far side of `f` stay independent on the near side. This file uses that to show that some
cross ratios stay finite when a node is glued, and that gluing a node of a new sphere moves the
new mark off the node locus:

* `TreeCurve.eventually_branchCrossRatios_ne_infty_of_crosses`: if `q 2` and `q 3` lie beyond a
  branch `e` out of `crossRatioComponent C q` and project to distinct points of its target, then
  near the base parameters `((0, 0), m₀)` the cross ratio at `q` is finite wherever `τ e.1 ≠ 0`;
* `TreeCurve.exists_eventually_branchCrossRatios_optionQuad_ne_infty`: on a stable tree with
  labels `Option L`, for each branch `e` out of the component of the mark `none`, there are labels
  `a ≠ a'` beyond `e` and `b` not beyond it whose quadruple `(none, b, a, a')` has this property;
* `TreeCurve.exists_eventually_branchCrossRatios_bubbleNode_ne_infty`: the case of the tree
  `C.bubbleNode f` with the new sphere at the node `f`, its branch matrices
  `C.extendBubbleNode f Z 1 !![0, 1; 1, 0]` and the base coordinates of the marks given by
  `TreeCurve.bubbleNodeVec`, for either node of the new sphere;
* `TreeCurve.eventually_branchCrossRatios_bubbleNode_mem_moduliSet`: in that setting, near the
  base parameters, the cross ratios of the plumbing lie in `moduliSet (Option L)`;
* `TreeCurve.eventually_continuousAt_branchCrossRatios_bubbleNode`: in that setting, the cross
  ratios of the plumbing are continuous near the base parameters;
* `TreeCurve.eventually_branchCrossRatios_bubbleNode_notMem_nodeLocus`: in that setting, near the
  base parameters, gluing either node of the new sphere puts the cross ratios off the node locus
  `nodeLocus L`. At the base parameters only the two sides of `f` can witness the node locus
  (`TreeCurve.mem_iff_mem_iff_pointToward_eq_of_crossRatios_optionQuad`), so by continuity no
  other set of labels does nearby, and the finite cross ratio across the glued node rules out the
  sides of `f`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Filter Topology TauCeti NodalGluing OnePoint Matrix

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u}

/-- **A cross ratio across a glued node is finite near the base parameters.** Let the matrices
`Z e` be invertible and let `y` be homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`. Let `e` be a branch out of the component
`crossRatioComponent C q` such that the marks of `q 2` and `q 3` lie beyond `e` and project to
distinct points of its target. Then for all `((σ, τ), m)` near `((0, 0), m₀)`, where
`m₀ j = y (.inr j)`, the cross ratio `TreeCurve.branchCrossRatios C Z σ τ m q` is finite if
`τ e.1 ≠ 0`: the vectors of `q 2` and `q 3` on `crossRatioComponent C q` are their vectors on the
target of `e` carried by the branch matrix of `e`, which is invertible. -/
theorem eventually_branchCrossRatios_ne_infty_of_crosses (C : TreeCurve L)
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (hdet : ∀ e, (Z e).det ≠ 0)
    (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])
    {e : (serreGraph C.data).E} {q : Fin 4 ↪ L}
    (hq : C.crossRatioComponent q = (serreGraph C.data).src e)
    (h2 : (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point (q 2)).1 e)
    (h3 : (serreGraph C.data).Crosses ((serreGraph C.data).src e) (C.marking.point (q 3)).1 e)
    (h23 : C.pointToward ((serreGraph C.data).tgt e) (q 2) ≠
      C.pointToward ((serreGraph C.data).tgt e) (q 3)) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
        fun j ↦ y (.inr j)),
      p.1.2 e.1 ≠ 0 → C.branchCrossRatios Z p.1.1 p.1.2 p.2 q ≠ ∞ := by
  have hM := (C.continuous_branchMatrix_moved Z).comp
    (continuous_fst (X := ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ))
      (Y := L → Fin 2 → ℂ))
  have hm := continuous_snd (X := ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ))
    (Y := L → Fin 2 → ℂ)
  -- At the base parameters, marks with distinct projections onto a component have independent
  -- vectors there, and so near the base parameters.
  have hev {v : C.V} {i j : L} (h : C.pointToward v i ≠ C.pointToward v j) :
      ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
          fun j ↦ y (.inr j)),
        (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v
            i,
          C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v
            j]).det ≠ 0 := by
    refine C.eventually_det_markVector_ne_zero hM hm ?_
    simpa only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      branchMatrix_mul_one_fin_two] using C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ h
  have h01 := (C.pairwise_ne_pointToward_crossRatioComponent q).1
  rw [hq] at h01
  filter_upwards [hev h01, hev h23] with p hp01 hp23 hτ
  set M := C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2
  -- The branch matrix of `e` is invertible.
  have hMe : (M e).det ≠ 0 :=
    C.det_branchMatrix_ne_zero hτ ((det_mul_fin_two_of_one_zero_one _ _).trans_ne (hdet e))
      ((det_mul_fin_two_of_one_zero_one _ _).trans_ne (hdet _))
  have hden : C.crossRatioDen M p.2 (C.crossRatioComponent q) q ≠ 0 := by
    rw [crossRatioDen_def, hq, C.markVector_eq_mulVec_of_crosses M p.2 h2,
      C.markVector_eq_mulVec_of_crosses M p.2 h3, det_of_mulVec_mulVec]
    exact mul_ne_zero hp01 (mul_ne_zero hMe hp23)
  rw [branchCrossRatios_def]
  dsimp only
  rwa [Ne, coe_projDiv_coe_eq_infty_iff]

/-- **A finite cross ratio across a glued node at the component of the mark `none`.** Let
`C : TreeCurve (Option L)` be stable, let the matrices `Z e` be invertible, and let `y` be
homogeneous coordinates of the special points as in
`TreeCurve.markVector_branchMatrix_zero_ne_zero`. For each branch `e` out of the component of
the mark `none`, there are labels `a ≠ a'` whose marks lie beyond `e`, seen from that component,
and a label `b` whose mark does not, such that for all `((σ, τ), m)` near `((0, 0), m₀)`, where
`m₀ j = y (.inr j)`, the cross ratio of the quadruple `(none, b, a, a')` is finite if
`τ e.1 ≠ 0`. -/
theorem exists_eventually_branchCrossRatios_optionQuad_ne_infty [Fintype L]
    (C : TreeCurve (Option L)) (hC : C.IsStable)
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (hdet : ∀ e, (Z e).det ≠ 0)
    (y : C.Flag × Bool ⊕ Option L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])
    {e : (serreGraph C.data).E} (he : (serreGraph C.data).src e = (C.marking.point none).1) :
    ∃ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'),
      (serreGraph C.data).Crosses ((serreGraph C.data).src e)
        (C.marking.point (Option.some a)).1 e ∧
      (serreGraph C.data).Crosses ((serreGraph C.data).src e)
        (C.marking.point (Option.some a')).1 e ∧
      ¬(serreGraph C.data).Crosses ((serreGraph C.data).src e)
        (C.marking.point (Option.some b)).1 e ∧
      ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
          fun j ↦ y (.inr j)),
        p.1.2 e.1 ≠ 0 →
          C.branchCrossRatios Z p.1.1 p.1.2 p.2 (optionQuad b a a' hba hba' haa') ≠ ∞ := by
  set s := (serreGraph C.data).src e
  -- No label beyond `e` is `none`, whose mark lies on the source of `e`.
  have hnone {k : Option L} (hk : (serreGraph C.data).Crosses s (C.marking.point k).1 e) :
      k ≠ none := by
    rintro rfl
    exact SerreGraph.not_crosses_self _ e (he ▸ hk)
  obtain ⟨i, j, hij, hi, hj⟩ := exists_crosses_pointToward_ne hC e
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 (hnone hi)
  obtain ⟨a', rfl⟩ := Option.ne_none_iff_exists'.1 (hnone hj)
  have hfl (k : Option L) :
      C.pointToward s k = (flagPoint C.data e).2 ↔
        (serreGraph C.data).Crosses s (C.marking.point k).1 e :=
    pointToward_eq_flagPoint_iff rfl
  have hn : C.pointToward s none ≠ (flagPoint C.data e).2 := fun h ↦ hnone ((hfl none).1 h) rfl
  -- A label `b` that projects onto `s` neither to the flag point of `e` nor to the mark `none`.
  obtain ⟨b, hbe, hbn⟩ : ∃ b : L,
      C.pointToward s (Option.some b) ≠ (flagPoint C.data e).2 ∧
      C.pointToward s (Option.some b) ≠ C.pointToward s none := by
    obtain ⟨k, l, hkl, hk, hl⟩ := exists_pointToward_ne_ne hC s (flagPoint C.data e).2
    have hsome {k : Option L} (hk : C.pointToward s k ≠ C.pointToward s none) :
        ∃ b : L, k = b :=
      Option.ne_none_iff_exists'.1 (by rintro rfl; exact hk rfl)
    by_cases hkn : C.pointToward s k = C.pointToward s none
    · have hln : C.pointToward s l ≠ C.pointToward s none := hkn ▸ hkl.symm
      obtain ⟨b, rfl⟩ := hsome hln
      exact ⟨b, hl, hln⟩
    · obtain ⟨b, rfl⟩ := hsome hkn
      exact ⟨b, hk, hkn⟩
  have ha := (hfl _).2 hi
  have ha' := (hfl _).2 hj
  have hba : b ≠ a := by rintro rfl; exact hbe ha
  have hba' : b ≠ a' := by rintro rfl; exact hbe ha'
  have haa' : a ≠ a' := by rintro rfl; exact hij rfl
  refine ⟨b, a, a', hba, hba', haa', hi, hj, fun h ↦ hbe ((hfl _).2 h), ?_⟩
  have hq : C.crossRatioComponent (optionQuad b a a' hba hba' haa') = s := by
    refine (C.eq_crossRatioComponent_iff.2 ?_).symm
    simp only [coe_optionQuad, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact ⟨hbn.symm, ha ▸ hn, ha ▸ hbe⟩
  exact C.eventually_branchCrossRatios_ne_infty_of_crosses hdet y hy hZ hq (by simpa using hi)
    (by simpa using hj) (by simpa using hij)

/-- **Gluing a node of the new sphere keeps a cross ratio across it finite.** Let `C` be stable,
let the matrices `Z e` be invertible, and let `y` be homogeneous coordinates of the special
points of `C` with `y (.inl e) = Z e *ᵥ ![0, 1]`, such that two distinct special points of one
component have independent coordinates. On `C.bubbleNode f`, with the branch matrices
`C.extendBubbleNode f Z 1 !![0, 1; 1, 0]` and the base coordinates
`m₀ j = C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j)` of the marks, let `e` be a branch out
of the new sphere `none`, that is, `(some f, true)` over the node `some f` or `(none, false)`
over the node `none`. Then there are labels `a ≠ a'` whose marks lie beyond `e`, seen from the
new sphere, and a label `b` whose mark does not, such that for all `((σ', τ'), m)` near
`((0, 0), m₀)` the cross ratio of the quadruple `(none, b, a, a')` is finite if
`τ' e.1 ≠ 0`. -/
theorem exists_eventually_branchCrossRatios_bubbleNode_ne_infty [Fintype L] (C : TreeCurve L)
    (hC : C.IsStable) {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ e, (Z e).det ≠ 0) (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (f : C.Flag)
    {e : (serreGraph (C.bubbleNode f).data).E}
    (he : (serreGraph (C.bubbleNode f).data).src e = none) :
    ∃ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'),
      (serreGraph (C.bubbleNode f).data).Crosses none
        ((C.bubbleNode f).marking.point (Option.some a)).1 e ∧
      (serreGraph (C.bubbleNode f).data).Crosses none
        ((C.bubbleNode f).marking.point (Option.some a')).1 e ∧
      ¬(serreGraph (C.bubbleNode f).data).Crosses none
        ((C.bubbleNode f).marking.point (Option.some b)).1 e ∧
      ∀ᶠ p in 𝓝 ((0 : ((serreGraph (C.bubbleNode f).data).E → ℂ) ×
            ((C.bubbleNode f).Flag → ℂ)),
          fun j ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j)),
        p.1.2 e.1 ≠ 0 →
          (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
            p.1.1 p.1.2 p.2 (optionQuad b a a' hba hba' haa') ≠ ∞ := by
  have hdet' := C.det_extendBubbleNode_ne_zero f hdet
  have h := (C.bubbleNode f).exists_eventually_branchCrossRatios_optionQuad_ne_infty
    (IsStable.bubbleNode C f hC) hdet' _ (eq_of_det_bubbleNodeVec_eq_zero (C := C) f Z y hy hZ)
    (bubbleNodeVec_inl (C := C) f Z fun l ↦ y (.inr l))
    (he.trans (congrArg Sigma.fst (C.bubbleNodeMarking_point_none f)).symm)
  rwa [he] at h


/-- **Near the base coordinates, the cross ratios of the marks of `C.bubbleNode f` lie in
`moduliSet`.** Let `C` be stable, let the matrices `Z e` be invertible, and let `y` be
homogeneous coordinates of the special points of `C` with `y (.inl e) = Z e *ᵥ ![0, 1]`, such
that two distinct special points of one component have independent coordinates. For a node `f`,
the cross ratios `TreeCurve.branchCrossRatios` of the marks of `C.bubbleNode f`, for the branch
matrices `C.extendBubbleNode f Z 1 !![0, 1; 1, 0]`, lie in `moduliSet (Option L)` for all
`((σ', τ'), m)` near `((0, 0), m₀)`, where
`m₀ j = C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j)` are the base coordinates of the marks
of `C.bubbleNode f`. -/
theorem eventually_branchCrossRatios_bubbleNode_mem_moduliSet [Fintype L] (C : TreeCurve L)
    (hC : C.IsStable) {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ e, (Z e).det ≠ 0) (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (f : C.Flag) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph (C.bubbleNode f).data).E → ℂ) ×
          ((C.bubbleNode f).Flag → ℂ)),
        fun j ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j)),
      (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0]) p.1.1 p.1.2
        p.2 ∈ moduliSet (Option L) :=
  (C.bubbleNode f).eventually_branchCrossRatios_mem_moduliSet _
    (eq_of_det_bubbleNodeVec_eq_zero (C := C) f Z y hy hZ)
    (bubbleNodeVec_inl (C := C) f Z fun l ↦ y (.inr l)) (IsStable.bubbleNode C f hC)
    (C.det_extendBubbleNode_ne_zero f hdet)

/-- **Near the base coordinates, the cross ratios of the marks of `C.bubbleNode f` are
continuous.** Let `y` be homogeneous coordinates of the special points of `C` with
`y (.inl e) = Z e *ᵥ ![0, 1]`, such that two distinct special points of one component have
independent coordinates. For a node `f`, the cross ratios `TreeCurve.branchCrossRatios` of the
marks of `C.bubbleNode f`, for the branch matrices `C.extendBubbleNode f Z 1 !![0, 1; 1, 0]`, are
continuous in `((σ', τ'), m)` at every point near `((0, 0), m₀)`, where
`m₀ j = C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j)` are the base coordinates of the marks
of `C.bubbleNode f`. -/
theorem eventually_continuousAt_branchCrossRatios_bubbleNode [Finite L] (C : TreeCurve L)
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ} (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (f : C.Flag) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph (C.bubbleNode f).data).E → ℂ) ×
          ((C.bubbleNode f).Flag → ℂ)),
        fun j ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j)),
      ContinuousAt (fun p : (((serreGraph (C.bubbleNode f).data).E → ℂ) ×
          ((C.bubbleNode f).Flag → ℂ)) × (Option L → Fin 2 → ℂ) ↦
        (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0]) p.1.1 p.1.2
          p.2) p :=
  (C.bubbleNode f).eventually_continuousAt_branchCrossRatios_of_pair (i₀ := none) (j₀ := none) _
    (fun p q h hd ↦ Or.inl (eq_of_det_bubbleNodeVec_eq_zero (C := C) f Z y hy hZ p q h hd))
    (bubbleNodeVec_inl (C := C) f Z fun l ↦ y (.inr l))

/-- **Gluing a node of the new sphere moves the new mark off the node locus.** Let `C` be stable,
let the matrices `Z e` be invertible, and let `y` be homogeneous coordinates of the special points
of `C` with `y (.inl e) = Z e *ᵥ ![0, 1]`, such that two distinct special points of one component
have independent coordinates. On `C.bubbleNode f`, with the branch matrices
`C.extendBubbleNode f Z 1 !![0, 1; 1, 0]` and the base coordinates
`m₀ j = C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j)` of the marks, for all `((σ', τ'), m)`
near `((0, 0), m₀)` at which one of the two nodes `none`, `some f` of the new sphere has a nonzero
gluing parameter, the cross ratios of the plumbing are not in the node locus whenever they lie in
`moduliSet (Option L)`. -/
theorem eventually_branchCrossRatios_bubbleNode_notMem_nodeLocus [Fintype L] (C : TreeCurve L)
    (hC : C.IsStable) {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : ∀ e, (Z e).det ≠ 0) (y : C.Flag × Bool ⊕ L → Fin 2 → ℂ)
    (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
      (Matrix.of ![y p, y q]).det = 0 → p = q)
    (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1]) (f : C.Flag) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph (C.bubbleNode f).data).E → ℂ) ×
          ((C.bubbleNode f).Flag → ℂ)),
        fun j ↦ C.bubbleNodeVec f Z (fun l ↦ y (.inr l)) (.inr j)),
      (p.1.2 none ≠ 0 ∨ p.1.2 (Option.some f) ≠ 0) →
        ∀ h : (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
            p.1.1 p.1.2 p.2 ∈ moduliSet (Option L),
          (⟨_, h⟩ : Moduli (Option L)) ∉ nodeLocus L := by
  set C' := C.bubbleNode f
  set y' := C.bubbleNodeVec f Z fun l ↦ y (.inr l)
  have hy' := eq_of_det_bubbleNodeVec_eq_zero (C := C) f Z y hy hZ
  have hZ' := bubbleNodeVec_inl (C := C) f Z fun l ↦ y (.inr l)
  -- At the base parameters, the cross ratios are those of `C'` with its special points moved.
  have hx : ∀ p q, (C'.marking.specialPoint p).1 = (C'.marking.specialPoint q).1 →
      ofHomogeneous (y' p) = ofHomogeneous (y' q) → p = q :=
    fun _ _ ↦ C'.eq_of_ofHomogeneous_eq y' hy'
  set D := C'.moveSpecialPoints (fun p ↦ ofHomogeneous (y' p)) hx
  have hD : D.IsStable := (isStable_moveSpecialPoints_iff hx).2 (IsStable.bubbleNode C f hC)
  have hbase := C'.branchCrossRatios_zero_eq_crossRatios y' hy' hZ'
  have hcont := (C.eventually_continuousAt_branchCrossRatios_bubbleNode y hy hZ f).self_of_nhds
  -- The two branches out of the new sphere, over the nodes `some f` and `none`.
  have hs₁ := serreGraph_src_bubbleNodeData_some_self_true C f
  have hs₂ := serreGraph_src_bubbleNodeData_none_false C f
  obtain ⟨b₁, a₁, a₁', hba₁, hba₁', haa₁, ha₁, ha₁', hb₁, hev₁⟩ :=
    C.exists_eventually_branchCrossRatios_bubbleNode_ne_infty hC hdet y hy hZ f hs₁
  obtain ⟨b₂, a₂, a₂', hba₂, hba₂', haa₂, ha₂, ha₂', hb₂, hev₂⟩ :=
    C.exists_eventually_branchCrossRatios_bubbleNode_ne_infty hC hdet y hy hZ f hs₂
  -- Marks beyond a branch out of the new sphere share its flag point, the others do not.
  have h₁a := (pointToward_eq_pointToward_iff_crosses hs₁ ha₁).2 ha₁'
  have h₁b := (pointToward_eq_pointToward_iff_crosses hs₁ ha₁).not.2 hb₁
  have h₂a := (pointToward_eq_pointToward_iff_crosses hs₂ ha₂).2 ha₂'
  have h₂b := (pointToward_eq_pointToward_iff_crosses hs₂ ha₂).not.2 hb₂
  -- Each set of labels fails to witness the node locus near the base parameters.
  have key (A : Set L) : ∀ᶠ p in 𝓝 ((0 : ((serreGraph C'.data).E → ℂ) × (C'.Flag → ℂ)),
        fun j ↦ y' (.inr j)),
      (p.1.2 none ≠ 0 ∨ p.1.2 (Option.some f) ≠ 0) →
        ¬((∃ a ∈ A, ∃ a' ∈ A, a ≠ a') ∧ (∃ b ∉ A, ∃ b' ∉ A, b ≠ b') ∧
          ∀ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'), (a' ∈ A ↔ a ∈ A) →
            (b ∈ A ↔ a ∉ A) →
              C'.branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0]) p.1.1 p.1.2 p.2
                (optionQuad b a a' hba hba' haa') = ∞) := by
    by_cases hrel : ∀ j k : L,
        (j ∈ A ↔ k ∈ A) ↔ C'.pointToward none (Option.some j) = C'.pointToward none (Option.some k)
    · -- `A` is a side of `f`: the quadruple across the glued node has a finite cross ratio.
      filter_upwards [hev₁, hev₂] with p h₁ h₂ hτ hA
      obtain ⟨-, -, hA⟩ := hA
      rcases hτ with hτ | hτ
      · exact h₂ hτ (hA b₂ a₂ a₂' hba₂ hba₂' haa₂ ((hrel _ _).2 h₂a)
          (by have := (hrel b₂ a₂).not.2 h₂b; tauto))
      · exact h₁ hτ (hA b₁ a₁ a₁' hba₁ hba₁' haa₁ ((hrel _ _).2 h₁a)
          (by have := (hrel b₁ a₁).not.2 h₁b; tauto))
    by_cases hA₂ : (∃ a ∈ A, ∃ a' ∈ A, a ≠ a') ∧ (∃ b ∉ A, ∃ b' ∉ A, b ≠ b')
    swap
    · exact Eventually.of_forall fun _ _ h ↦ hA₂ ⟨h.1, h.2.1⟩
    obtain ⟨⟨a, ha, -⟩, ⟨b, hb, -⟩⟩ := hA₂
    -- Otherwise some quadruple of the condition has a finite cross ratio at the base parameters.
    obtain ⟨b', a', a'', hba, hba', haa', hcond₁, hcond₂, hne⟩ :
        ∃ (b a a' : L) (hba : b ≠ a) (hba' : b ≠ a') (haa' : a ≠ a'), (a' ∈ A ↔ a ∈ A) ∧
          (b ∈ A ↔ a ∉ A) ∧ D.crossRatios (optionQuad b a a' hba hba' haa') ≠ ∞ := by
      by_contra! h
      refine hrel fun j k ↦ ?_
      rw [← pointToward_moveSpecialPoints_eq_iff hx]
      refine mem_iff_mem_iff_pointToward_eq_of_crossRatios_optionQuad hD
        (P₁ := D.pointToward none (Option.some a₁)) (P₂ := D.pointToward none (Option.some b₁))
        ?_ ?_ ?_ ⟨a, ha⟩ ⟨b, hb⟩ h j k
      · exact (pointToward_moveSpecialPoints_eq_iff hx).not.2
          (pointToward_bubbleNode_none_none_ne_none_some f a₁)
      · exact (pointToward_moveSpecialPoints_eq_iff hx).not.2
          (pointToward_bubbleNode_none_none_ne_none_some f b₁)
      · -- On the new sphere the old marks project to `0` or `∞`, and `a₁`, `b₁` to distinct ones.
        intro j
        refine Or.imp (pointToward_moveSpecialPoints_eq_iff hx).2
          (pointToward_moveSpecialPoints_eq_iff hx).2 ?_
        have := pointToward_bubbleNode_none_some_eq_zero_or_eq_infty f j
        have := pointToward_bubbleNode_none_some_eq_zero_or_eq_infty f a₁
        have := pointToward_bubbleNode_none_some_eq_zero_or_eq_infty f b₁
        grind
    rw [← hbase] at hne
    filter_upwards [((continuous_apply (optionQuad b' a' a'' hba hba' haa')).continuousAt.comp
      hcont).eventually_ne hne] with p hp _ hA
    obtain ⟨-, -, hA⟩ := hA
    exact hp (hA b' a' a'' hba hba' haa' hcond₁ hcond₂)
  filter_upwards [eventually_all.2 key] with p hp hτ h hmem
  obtain ⟨A, hA⟩ := mem_nodeLocus_iff.1 hmem
  exact hp A hτ hA

end TreeCurve

end SymplecticGeometry.StableCurve

end
