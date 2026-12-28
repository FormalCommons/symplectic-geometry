/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The plumbing at a node factors through a new sphere

Let `C : TreeCurve L` be a tree of spheres, `f` a node of `C` and `(f, s)` a branch of `f`, on the
component `v`. Put a new mark at a point `z` of `v` that is not special (`TreeCurve.markAt`), and
give it the homogeneous coordinates `w`; for the moved coordinate matrix
`A = Z (f, s) * !![1, σ (f, s); 0, 1]` of the branch, write `adjugate A *ᵥ w = c • ![u, 1]`, so
that `u` is the coordinate of the new mark centred at the moved point of the node. On the other
side, insert a new sphere at `f` that carries the new mark at `1` (`TreeCurve.bubbleNode`), with
the coordinate matrices extended by `1` and `!![0, 1; 1, 0]`, the node positions by `0`, and the
gluing parameter `u` at the node of the new sphere on the side of `(f, s)`, the two gluing
parameters of the new sphere multiplying to `τ f`. Then for `u ≠ 0` the cross ratios of the marks
for the moved branch matrices agree in the two trees
(`TreeCurve.branchCrossRatios_markAt_eq_branchCrossRatios_bubbleNode`): the point `1` of the new
sphere sits at `u` in the coordinate on the side of `(f, s)`, and the plumbing of the new sphere
at its two nodes is the plumbing of `C` at `f`. This holds also for `τ f = 0`.

The proof compares the vectors of the marks (`TreeCurve.markVector`) on the components where
the cross ratios are computed, which correspond by
`TreeCurve.plumbComponent_markAt_eq_of_plumbComponent_bubbleNode_eq_some` and
`TreeCurve.plumbComponent_markAt_eq_of_plumbComponent_bubbleNode_eq_none`: on an old component
they agree up to nonzero scalars, and on the new sphere they agree, up to nonzero scalars, after
the matrix of the branch from `v` to the new sphere, which is invertible since `u ≠ 0`. The
cross ratio of four vectors changes under neither
(`TreeCurve.projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq`). For this the moved branch
matrices of `C.bubbleNode f` at the four branches on the new sphere are written out
(`TreeCurve.branchMatrix_bubbleNode_some_self_false` and its three companions), and every
component lies on one side of the node `f` (`TreeCurve.crosses_fst_or_crosses_snd`).

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing
open scoped Matrix

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u}

open Matrix SerreGraph

section CrossRatio

variable {K : Type*} [Field K]

/-- **The cross ratio of the vectors of four marks under a matrix and scalars.** If an invertible
matrix `G`, followed by a nonzero scalar `c k`, carries the vector of the mark of each `q k` on
`w'` for the branch matrices `M'` of `C'` to its vector on `w` for the branch matrices `M` of `C`,
the two cross ratios `projDiv num den` agree. -/
theorem projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq {C C' : TreeCurve L}
    {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) K}
    {M' : (serreGraph C'.data).E → Matrix (Fin 2) (Fin 2) K} {m m' : L → Fin 2 → K} {w : C.V}
    {w' : C'.V} {q : Fin 4 ↪ L} (G : Matrix (Fin 2) (Fin 2) K) (hG : G.det ≠ 0)
    (c : Fin 4 → K) (hc : ∀ k, c k ≠ 0)
    (h : ∀ k, c k • (G *ᵥ C'.markVector M' m' w' (q k)) = C.markVector M m w (q k)) :
    OnePoint.projDiv ((C'.crossRatioNum M' m' w' q : K) : OnePoint K)
        ((C'.crossRatioDen M' m' w' q : K) : OnePoint K) =
      OnePoint.projDiv ((C.crossRatioNum M m w q : K) : OnePoint K)
        ((C.crossRatioDen M m w q : K) : OnePoint K) := by
  have key (k l : Fin 4) :
      (of ![C.markVector M m w (q k), C.markVector M m w (q l)]).det =
        c k * c l * (G.det *
          (of ![C'.markVector M' m' w' (q k), C'.markVector M' m' w' (q l)]).det) := by
    rw [← h k, ← h l, det_of_smul_smul, det_of_mulVec_mulVec]
  have hP : c 0 * c 1 * c 2 * c 3 * G.det ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hc 0) (hc 1)) (hc 2)) (hc 3))
      (pow_ne_zero 2 hG)
  have hN : C.crossRatioNum M m w q =
      c 0 * c 1 * c 2 * c 3 * G.det ^ 2 * C'.crossRatioNum M' m' w' q := by
    rw [crossRatioNum_def, crossRatioNum_def, key 2 1, key 0 3]
    ring
  have hD : C.crossRatioDen M m w q =
      c 0 * c 1 * c 2 * c 3 * G.det ^ 2 * C'.crossRatioDen M' m' w' q := by
    rw [crossRatioDen_def, crossRatioDen_def, key 0 1, key 2 3]
    ring
  rw [hN, hD, OnePoint.coe_mul_projDiv_coe_mul hP]

end CrossRatio

section BubbleNodeMatrix

variable {R : Type*} [CommRing R] (C : TreeCurve L) (f : C.Flag)
  (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R) (σ : (serreGraph C.data).E → R)
  (τ' : Option C.Flag → R)

/-- **The moved branch matrix from `C.data.fst f` to the new sphere.** With `Z` and `σ` extended
to `C.bubbleNode f` as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, the moved branch matrix
at `(some f, false)` is the moved coordinate matrix of `(f, false)` times
`!![0, τ' (some f); 1, 0]`. -/
theorem branchMatrix_bubbleNode_some_self_false :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some f, false) =
      Z (f, false) * !![1, σ (f, false); 0, 1] * !![0, τ' (some f); 1, 0] := by
  -- `rw` fails: the dart `(some f, false)` has the type `Option C.Flag × Bool`, which is the
  -- type of the branches only once `serreGraph` is unfolded.
  erw [branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_false, extendBubbleNode_some_false,
    extendBubbleNode_some_self_true, ← one_fin_two, Matrix.mul_one, adjugate_one]

/-- **The moved branch matrix from the new sphere to `C.data.fst f`.** With `Z` and `σ` extended
as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, the moved branch matrix at
`(some f, true)` is `!![0, τ' (some f); 1, 0]` times the adjugate of the moved coordinate matrix
of `(f, false)`. -/
theorem branchMatrix_bubbleNode_some_self_true :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some f, true) =
      !![0, τ' (some f); 1, 0] * adjugate (Z (f, false) * !![1, σ (f, false); 0, 1]) := by
  -- `rw` fails, as in `TreeCurve.branchMatrix_bubbleNode_some_self_false`.
  erw [branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_true, extendBubbleNode_some_false,
    extendBubbleNode_some_self_true, ← one_fin_two, Matrix.mul_one, Matrix.one_mul]

/-- **The moved branch matrix from `C.data.snd f` to the new sphere.** With `Z` and `σ` extended
as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, the moved branch matrix at `(none, true)`
is minus the moved coordinate matrix of `(f, true)` times `!![0, τ' none; 1, 0]` and
`!![0, 1; 1, 0]`: the sign comes from `adjugate !![0, 1; 1, 0] = -!![0, 1; 1, 0]`. -/
theorem branchMatrix_bubbleNode_none_true :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, true) =
      -(Z (f, true) * !![1, σ (f, true); 0, 1] * !![0, τ' none; 1, 0] * !![0, 1; 1, 0]) := by
  -- `rw` fails, as in `TreeCurve.branchMatrix_bubbleNode_some_self_false`.
  erw [branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_true, extendBubbleNode_none_false,
    extendBubbleNode_none_true, ← one_fin_two, Matrix.mul_one]
  rw [adjugate_fin_two_of, ← Matrix.mul_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The moved branch matrix from the new sphere to `C.data.snd f`.** With `Z` and `σ` extended
as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, the moved branch matrix at `(none, false)`
is `!![0, 1; 1, 0] * !![0, τ' none; 1, 0]` times the adjugate of the moved coordinate matrix of
`(f, true)`. -/
theorem branchMatrix_bubbleNode_none_false :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, false) =
      !![0, 1; 1, 0] * !![0, τ' none; 1, 0] *
        adjugate (Z (f, true) * !![1, σ (f, true); 0, 1]) := by
  -- `rw` fails, as in `TreeCurve.branchMatrix_bubbleNode_some_self_false`.
  erw [branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_false, extendBubbleNode_none_false,
    extendBubbleNode_none_true, ← one_fin_two, Matrix.mul_one]

end BubbleNodeMatrix

section BubbleNode

/-- **Each component lies on one side of a node.** For a node `f` of `C` and a component `x`, the
path from `C.data.fst f` to `x` crosses `(f, false)`, or the path from `x` to `C.data.snd f`
does. -/
theorem crosses_fst_or_crosses_snd (C : TreeCurve L) (f : C.Flag) (x : C.V) :
    (serreGraph C.data).Crosses (C.data.fst f) x (f, false) ∨
      (serreGraph C.data).Crosses x (C.data.snd f) (f, false) := by
  have he := crosses_src_tgt (Γ := serreGraph C.data) (C.isTree.isAcyclic.src_ne_tgt (f, false))
  rw [serreGraph_src_false, serreGraph_tgt_false] at he
  exact C.isTree.isAcyclic.crosses_or_crosses he (C.isTree.nonempty_path _ _)

variable {C : TreeCurve L} {f : C.Flag}
  {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {M' : (serreGraph (C.bubbleNodeData f)).E → Matrix (Fin 2) (Fin 2) ℂ}
  (hM : ∀ g, g ≠ f → ∀ b, M' (some g, b) = M (g, b))
  (hfalse : M' (some f, false) * M' (none, false) = M (f, false))
  (htrue : M' (none, true) * M' (some f, true) = -M (f, true))
  {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℂ} {u c : ℂ} (hu : u ≠ 0) (hc : c ≠ 0)

/-- The vector of the new mark of `C.bubbleNode f` on a component. -/
private theorem markVector_bubbleNode_none (m' : Option L → Fin 2 → ℂ) (x : Option C.V) :
    (C.bubbleNode f).markVector M' m' x none =
      (C.bubbleNode f).transitionMatrix M' x none *ᵥ m' none := by
  rw [markVector_def, bubbleNode_marking, bubbleNodeMarking_point_none]

/-- The vector of an old mark of `C.bubbleNode f` on a component. -/
private theorem markVector_bubbleNode_some (m' : Option L → Fin 2 → ℂ) (x : Option C.V)
    (j : L) :
    (C.bubbleNode f).markVector M' m' x (some j) =
      (C.bubbleNode f).transitionMatrix M' x (some (C.marking.point j).1) *ᵥ m' (some j) := by
  rw [markVector_def, bubbleNode_marking, bubbleNodeMarking_point_some, toOptionSigma_fst]

include hM hfalse htrue in
/-- On an old component, an old mark has the same vector in both trees, up to sign. -/
private theorem markVector_bubbleNode_some_some (m' : Option L → Fin 2 → ℂ) (x : C.V) (j : L) :
    ∃ a : ℂ, a ≠ 0 ∧ a • (C.bubbleNode f).markVector M' m' (some x) (some j) =
      C.transitionMatrix M x (C.marking.point j).1 *ᵥ m' (some j) := by
  rw [markVector_bubbleNode_some]
  by_cases h : (serreGraph C.data).Crosses x (C.marking.point j).1 (f, true)
  · refine ⟨-1, by norm_num, ?_⟩
    rw [C.transitionMatrix_bubbleNode_some_some_of_crosses hM hfalse htrue h, neg_mulVec,
      neg_one_smul, neg_neg]
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [C.transitionMatrix_bubbleNode_some_some_of_not_crosses hM hfalse htrue h, one_smul]

include hM hfalse htrue hu hc in
/-- On an old component, the new mark at `![1, 1]` on the new sphere has, up to a nonzero scalar,
the vector of a point of coordinate `u` at the branch `(f, false)`, when the node `some f` has
gluing parameter `u`. -/
private theorem markVector_bubbleNode_some_none_fst {τ₁ : ℂ}
    (h₁ : M' (some f, false) = A₀ * !![0, u; 1, 0])
    (h₂ : M' (none, true) = -(A₁ * !![0, τ₁; 1, 0] * !![0, 1; 1, 0]))
    (h₆ : M (f, true) = A₁ * !![0, u * τ₁; 1, 0] * adjugate A₀) (hA : A₀.det ≠ 0) (x : C.V) :
    ∃ a : ℂ, a ≠ 0 ∧ a • ((C.bubbleNode f).transitionMatrix M' (some x) none *ᵥ ![1, 1]) =
      C.transitionMatrix M x (C.data.fst f) *ᵥ (c • (A₀ *ᵥ ![u, 1])) := by
  rcases C.crosses_fst_or_crosses_snd f x with h | h
  · have hr := crosses_rev.2 h
    rw [serreGraph_rev, Bool.not_false] at hr
    have hb := hr.isBetween_src
    have hst := C.transitionMatrix_src_tgt M (f, true)
    rw [serreGraph_src_true] at hb hst
    rw [serreGraph_tgt_true] at hst
    rw [C.transitionMatrix_bubbleNode_some_none_of_crosses_true hM hfalse htrue hr,
      C.transitionMatrix_eq_mul_of_isBetween M hb, hst, ← mulVec_mulVec, ← mulVec_mulVec]
    refine ⟨-(c * A₀.det * u), by simp [hc, hA, hu],
      (mulVec_smul _ _ _).symm.trans (congrArg _ ?_)⟩
    rw [h₂, h₆]
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, adjugate_fin_two, Matrix.mul_apply,
        det_fin_two] <;> ring
  · rw [C.transitionMatrix_bubbleNode_some_none_of_crosses_false hM hfalse htrue h,
      ← mulVec_mulVec]
    refine ⟨c, hc, (mulVec_smul _ _ _).symm.trans (congrArg _ ?_)⟩
    rw [h₁]
    ext i
    fin_cases i <;> simp [hc, Fin.sum_univ_two, Matrix.mul_apply] <;> ring

include hM hfalse htrue hu hc in
/-- On an old component, the new mark at `![1, 1]` on the new sphere has, up to a nonzero scalar,
the vector of a point of coordinate `u` at the branch `(f, true)`, when the node `none` has
gluing parameter `u`. -/
private theorem markVector_bubbleNode_some_none_snd {τ₀ : ℂ}
    (h₁ : M' (some f, false) = A₀ * !![0, τ₀; 1, 0])
    (h₂ : M' (none, true) = -(A₁ * !![0, u; 1, 0] * !![0, 1; 1, 0]))
    (h₅ : M (f, false) = A₀ * !![0, τ₀ * u; 1, 0] * adjugate A₁) (hA : A₁.det ≠ 0) (x : C.V) :
    ∃ a : ℂ, a ≠ 0 ∧ a • ((C.bubbleNode f).transitionMatrix M' (some x) none *ᵥ ![1, 1]) =
      C.transitionMatrix M x (C.data.snd f) *ᵥ (c • (A₁ *ᵥ ![u, 1])) := by
  rcases C.crosses_fst_or_crosses_snd f x with h | h
  · have hr := crosses_rev.2 h
    rw [serreGraph_rev, Bool.not_false] at hr
    rw [C.transitionMatrix_bubbleNode_some_none_of_crosses_true hM hfalse htrue hr,
      ← mulVec_mulVec]
    refine ⟨-c, neg_ne_zero.2 hc,
      (mulVec_smul _ _ _).symm.trans (congrArg _ ?_)⟩
    rw [h₂]
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, Matrix.mul_apply] <;> ring
  · have hb := h.isBetween_src
    have hst := C.transitionMatrix_src_tgt M (f, false)
    rw [serreGraph_src_false] at hb hst
    rw [serreGraph_tgt_false] at hst
    rw [C.transitionMatrix_bubbleNode_some_none_of_crosses_false hM hfalse htrue h,
      C.transitionMatrix_eq_mul_of_isBetween M hb, hst, ← mulVec_mulVec, ← mulVec_mulVec]
    refine ⟨c * A₁.det * u, by simp [hc, hA, hu],
      (mulVec_smul _ _ _).symm.trans (congrArg _ ?_)⟩
    rw [h₁, h₅]
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, adjugate_fin_two, Matrix.mul_apply,
        det_fin_two] <;> ring

include hM hfalse htrue hu hc in
/-- On the new sphere, after the matrix `M' (some f, false)` from `C.data.fst f` to the new sphere,
each mark has, up to a nonzero scalar, its vector on `C.data.fst f` in the tree with the new mark
at coordinate `u` at the branch `(f, false)`. -/
private theorem mulVec_markVector_bubbleNode_none_fst (m : L → Fin 2 → ℂ)
    (h₁ : M' (some f, false) = A₀ * !![0, u; 1, 0])
    (h₃ : M' (some f, true) = !![0, u; 1, 0] * adjugate A₀) (hA : A₀.det ≠ 0) (a : Option L) :
    ∃ k : ℂ, k ≠ 0 ∧ k • (M' (some f, false) *ᵥ
        (C.bubbleNode f).markVector M' (fun o ↦ o.elim ![1, 1] m) none a) =
      C.transitionMatrix M (C.data.fst f) (a.elim (C.data.fst f) fun j ↦
        (C.marking.point j).1) *ᵥ a.elim (c • (A₀ *ᵥ ![u, 1])) m := by
  rcases a with _ | j
  · refine ⟨c, hc, ?_⟩
    rw [markVector_bubbleNode_none, (C.bubbleNode f).transitionMatrix_self, one_mulVec]
    simp only [Option.elim_none, transitionMatrix_self, one_mulVec, h₁]
    congr 1
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply] <;> ring
  · rw [markVector_bubbleNode_some]
    simp only [Option.elim_some]
    rcases C.crosses_fst_or_crosses_snd f (C.marking.point j).1 with h | h
    · have hT := C.transitionMatrix_eq_mul_of_crosses M (e := (f, false))
        (by rwa [serreGraph_src_false])
      rw [serreGraph_src_false, serreGraph_tgt_false] at hT
      refine ⟨1, one_ne_zero, ?_⟩
      rw [C.transitionMatrix_bubbleNode_none_some_of_crosses_false hM hfalse htrue h, hT,
        mulVec_mulVec, ← Matrix.mul_assoc, hfalse, one_smul]
    · have hr := crosses_rev.2 h
      rw [serreGraph_rev, Bool.not_false] at hr
      refine ⟨(u * A₀.det)⁻¹, inv_ne_zero (mul_ne_zero hu hA), ?_⟩
      rw [C.transitionMatrix_bubbleNode_none_some_of_crosses_true hM hfalse htrue hr,
        mulVec_mulVec, ← Matrix.mul_assoc, h₁, h₃,
        show A₀ * !![0, u; 1, 0] * (!![0, u; 1, 0] * adjugate A₀) = (u * A₀.det) • 1 by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc !![0, u; 1, 0], show !![0, u; 1, 0] *
            !![0, u; 1, 0] = u • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
              ext i j; fin_cases i <;> fin_cases j <;> simp,
            Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, mul_adjugate, smul_smul],
        Matrix.smul_mul, Matrix.one_mul, smul_mulVec, inv_smul_smul₀ (mul_ne_zero hu hA)]

include hM hfalse htrue hu hc in
/-- On the new sphere, after the matrix `M' (none, true)` from `C.data.snd f` to the new sphere,
each mark has, up to a nonzero scalar, its vector on `C.data.snd f` in the tree with the new mark
at coordinate `u` at the branch `(f, true)`. -/
private theorem mulVec_markVector_bubbleNode_none_snd (m : L → Fin 2 → ℂ)
    (h₂ : M' (none, true) = -(A₁ * !![0, u; 1, 0] * !![0, 1; 1, 0]))
    (h₄ : M' (none, false) = !![0, 1; 1, 0] * !![0, u; 1, 0] * adjugate A₁) (hA : A₁.det ≠ 0)
    (a : Option L) :
    ∃ k : ℂ, k ≠ 0 ∧ k • (M' (none, true) *ᵥ
        (C.bubbleNode f).markVector M' (fun o ↦ o.elim ![1, 1] m) none a) =
      C.transitionMatrix M (C.data.snd f) (a.elim (C.data.snd f) fun j ↦
        (C.marking.point j).1) *ᵥ a.elim (c • (A₁ *ᵥ ![u, 1])) m := by
  rcases a with _ | j
  · refine ⟨-c, neg_ne_zero.2 hc, ?_⟩
    rw [markVector_bubbleNode_none, (C.bubbleNode f).transitionMatrix_self, one_mulVec]
    simp only [Option.elim_none, transitionMatrix_self, one_mulVec, h₂]
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, Matrix.mul_apply] <;> ring
  · rw [markVector_bubbleNode_some]
    simp only [Option.elim_some]
    rcases C.crosses_fst_or_crosses_snd f (C.marking.point j).1 with h | h
    · refine ⟨(-(u * A₁.det))⁻¹, inv_ne_zero (neg_ne_zero.2 (mul_ne_zero hu hA)), ?_⟩
      rw [C.transitionMatrix_bubbleNode_none_some_of_crosses_false hM hfalse htrue h,
        mulVec_mulVec, ← Matrix.mul_assoc, h₂, h₄,
        show -(A₁ * !![0, u; 1, 0] * !![0, 1; 1, 0]) * (!![0, 1; 1, 0] * !![0, u; 1, 0] *
            adjugate A₁) = (-(u * A₁.det)) • 1 by
          rw [show -(A₁ * !![0, u; 1, 0] * !![0, 1; 1, 0]) * (!![0, 1; 1, 0] * !![0, u; 1, 0] *
              adjugate A₁) = -(A₁ * (!![0, u; 1, 0] * (!![0, 1; 1, 0] * !![0, 1; 1, 0]) *
                !![0, u; 1, 0]) * adjugate A₁) by simp only [Matrix.mul_assoc, Matrix.neg_mul],
            show !![0, u; 1, 0] * (!![0, 1; 1, 0] * !![0, 1; 1, 0]) * !![0, u; 1, 0] =
              u • (1 : Matrix (Fin 2) (Fin 2) ℂ) by
                ext i j; fin_cases i <;> fin_cases j <;> simp,
            Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, mul_adjugate, smul_smul, neg_smul],
        Matrix.smul_mul, Matrix.one_mul, smul_mulVec,
        inv_smul_smul₀ (neg_ne_zero.2 (mul_ne_zero hu hA))]
    · have hr := crosses_rev.2 h
      rw [serreGraph_rev, Bool.not_false] at hr
      have hT := C.transitionMatrix_eq_mul_of_crosses M (e := (f, true))
        (by rwa [serreGraph_src_true])
      rw [serreGraph_src_true, serreGraph_tgt_true] at hT
      refine ⟨-1, by norm_num, ?_⟩
      rw [C.transitionMatrix_bubbleNode_none_some_of_crosses_true hM hfalse htrue hr, hT,
        mulVec_mulVec, ← Matrix.mul_assoc, htrue]
      simp only [Matrix.neg_mul, neg_mulVec, neg_one_smul, neg_neg]

include hM hfalse htrue hu hc in
/-- The cross ratios agree for a new mark on `C.data.fst f`, for any branch matrices of the two
trees related as the moved branch matrices are. -/
private theorem projDiv_crossRatioNum_markAt_fst {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints (C.data.fst f)) {τ₁ : ℂ}
    (h₁ : M' (some f, false) = A₀ * !![0, u; 1, 0])
    (h₂ : M' (none, true) = -(A₁ * !![0, τ₁; 1, 0] * !![0, 1; 1, 0]))
    (h₃ : M' (some f, true) = !![0, u; 1, 0] * adjugate A₀)
    (h₆ : M (f, true) = A₁ * !![0, u * τ₁; 1, 0] * adjugate A₀) (hA : A₀.det ≠ 0)
    (m : L → Fin 2 → ℂ) (q : Fin 4 ↪ Option L) :
    OnePoint.projDiv
        (((C.markAt (C.data.fst f) z hz).crossRatioNum M (fun o ↦ o.elim (c • (A₀ *ᵥ ![u, 1])) m)
          ((C.markAt (C.data.fst f) z hz).plumbComponent q) q : ℂ) : OnePoint ℂ)
        (((C.markAt (C.data.fst f) z hz).crossRatioDen M (fun o ↦ o.elim (c • (A₀ *ᵥ ![u, 1])) m)
          ((C.markAt (C.data.fst f) z hz).plumbComponent q) q : ℂ) : OnePoint ℂ) =
      OnePoint.projDiv
        (((C.bubbleNode f).crossRatioNum M' (fun o ↦ o.elim ![1, 1] m)
          ((C.bubbleNode f).plumbComponent q) q : ℂ) : OnePoint ℂ)
        (((C.bubbleNode f).crossRatioDen M' (fun o ↦ o.elim ![1, 1] m)
          ((C.bubbleNode f).plumbComponent q) q : ℂ) : OnePoint ℂ) := by
  rcases hq : (C.bubbleNode f).plumbComponent q with _ | x
  · rw [plumbComponent_markAt_eq_of_plumbComponent_bubbleNode_eq_none hz (.inl rfl) hq]
    choose k hk hkv using mulVec_markVector_bubbleNode_none_fst hM hfalse htrue hu hc m h₁ h₃ hA
    refine (projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq (M' (some f, false)) ?_
      (fun i ↦ k (q i)) (fun i ↦ hk _) fun i ↦ ?_).symm
    · rw [h₁, det_mul, det_fin_two_of]
      simpa using And.intro hA hu
    · rw [hkv]
      rcases q i with _ | j
      · rw [markVector_markAt_none, Option.elim_none, Option.elim_none]
      · rw [markVector_markAt_some, markVector_def, Option.elim_some, Option.elim_some]
  · rw [plumbComponent_markAt_eq_of_plumbComponent_bubbleNode_eq_some hz (.inl rfl) hq]
    have key (a : Option L) : ∃ k : ℂ, k ≠ 0 ∧
        k • (C.bubbleNode f).markVector M' (fun o ↦ o.elim ![1, 1] m) (some x) a =
          (C.markAt (C.data.fst f) z hz).markVector M
            (fun o ↦ o.elim (c • (A₀ *ᵥ ![u, 1])) m) x a := by
      rcases a with _ | j
      · rw [markVector_bubbleNode_none, markVector_markAt_none]
        exact markVector_bubbleNode_some_none_fst hM hfalse htrue hu hc h₁ h₂ h₆ hA x
      · rw [markVector_markAt_some, C.markVector_def]
        exact markVector_bubbleNode_some_some hM hfalse htrue _ x j
    choose k hk hkv using key
    refine (projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq 1 (by simp)
      (fun i ↦ k (q i)) (fun i ↦ hk _) fun i ↦ ?_).symm
    rw [one_mulVec, hkv]

include hM hfalse htrue hu hc in
/-- The cross ratios agree for a new mark on `C.data.snd f`, for any branch matrices of the two
trees related as the moved branch matrices are. -/
private theorem projDiv_crossRatioNum_markAt_snd {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints (C.data.snd f)) {τ₀ : ℂ}
    (h₁ : M' (some f, false) = A₀ * !![0, τ₀; 1, 0])
    (h₂ : M' (none, true) = -(A₁ * !![0, u; 1, 0] * !![0, 1; 1, 0]))
    (h₄ : M' (none, false) = !![0, 1; 1, 0] * !![0, u; 1, 0] * adjugate A₁)
    (h₅ : M (f, false) = A₀ * !![0, τ₀ * u; 1, 0] * adjugate A₁) (hA : A₁.det ≠ 0)
    (m : L → Fin 2 → ℂ) (q : Fin 4 ↪ Option L) :
    OnePoint.projDiv
        (((C.markAt (C.data.snd f) z hz).crossRatioNum M (fun o ↦ o.elim (c • (A₁ *ᵥ ![u, 1])) m)
          ((C.markAt (C.data.snd f) z hz).plumbComponent q) q : ℂ) : OnePoint ℂ)
        (((C.markAt (C.data.snd f) z hz).crossRatioDen M (fun o ↦ o.elim (c • (A₁ *ᵥ ![u, 1])) m)
          ((C.markAt (C.data.snd f) z hz).plumbComponent q) q : ℂ) : OnePoint ℂ) =
      OnePoint.projDiv
        (((C.bubbleNode f).crossRatioNum M' (fun o ↦ o.elim ![1, 1] m)
          ((C.bubbleNode f).plumbComponent q) q : ℂ) : OnePoint ℂ)
        (((C.bubbleNode f).crossRatioDen M' (fun o ↦ o.elim ![1, 1] m)
          ((C.bubbleNode f).plumbComponent q) q : ℂ) : OnePoint ℂ) := by
  rcases hq : (C.bubbleNode f).plumbComponent q with _ | x
  · rw [plumbComponent_markAt_eq_of_plumbComponent_bubbleNode_eq_none hz (.inr rfl) hq]
    choose k hk hkv using mulVec_markVector_bubbleNode_none_snd hM hfalse htrue hu hc m h₂ h₄ hA
    refine (projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq (M' (none, true)) ?_
      (fun i ↦ k (q i)) (fun i ↦ hk _) fun i ↦ ?_).symm
    · rw [h₂, det_neg, det_mul, det_mul, det_fin_two_of, det_fin_two_of]
      simpa using And.intro hA hu
    · rw [hkv]
      rcases q i with _ | j
      · rw [markVector_markAt_none, Option.elim_none, Option.elim_none]
      · rw [markVector_markAt_some, markVector_def, Option.elim_some, Option.elim_some]
  · rw [plumbComponent_markAt_eq_of_plumbComponent_bubbleNode_eq_some hz (.inr rfl) hq]
    have key (a : Option L) : ∃ k : ℂ, k ≠ 0 ∧
        k • (C.bubbleNode f).markVector M' (fun o ↦ o.elim ![1, 1] m) (some x) a =
          (C.markAt (C.data.snd f) z hz).markVector M
            (fun o ↦ o.elim (c • (A₁ *ᵥ ![u, 1])) m) x a := by
      rcases a with _ | j
      · rw [markVector_bubbleNode_none, markVector_markAt_none]
        exact markVector_bubbleNode_some_none_snd hM hfalse htrue hu hc h₁ h₂ h₅ hA x
      · rw [markVector_markAt_some, C.markVector_def]
        exact markVector_bubbleNode_some_some hM hfalse htrue _ x j
    choose k hk hkv using key
    refine (projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq 1 (by simp)
      (fun i ↦ k (q i)) (fun i ↦ hk _) fun i ↦ ?_).symm
    rw [one_mulVec, hkv]

/-- **The plumbing at a node factors through a new sphere.** Let `(f, s)` be a branch of the node
`f` on the component `v`, and `z` a point of `v` that is not special. Give the new mark of
`C.markAt v z hz` the homogeneous coordinates `w`, with
`adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w = c • ![u, 1]` for `c ≠ 0` and `u ≠ 0`, so that
`u` is the coordinate of the new mark centred at the moved point of the node. On
`C.bubbleNode f` extend `Z` by `1` and `!![0, 1; 1, 0]` and `σ` by `0`, keep the gluing parameters
`τ g` of the nodes `some g` with `g ≠ f`, give the node of the new sphere on the side of `(f, s)`
(`some f` for `s = false`, `none` for `s = true`) the gluing parameter `u`, and let the gluing
parameters of the two nodes of the new sphere multiply to `τ f`. If `Z (f, s)` is invertible, the
cross ratios of the marks for the moved branch matrices of the two trees agree, the new mark of
`C.bubbleNode f` having the coordinates `![1, 1]`. This includes `τ f = 0`. -/
theorem branchCrossRatios_markAt_eq_branchCrossRatios_bubbleNode {C : TreeCurve L} {f : C.Flag}
    {s : Bool} {v : C.V} (hv : (serreGraph C.data).src (f, s) = v) {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
    (hZ : (Z (f, s)).det ≠ 0) (σ : (serreGraph C.data).E → ℂ) {τ : C.Flag → ℂ}
    {τ' : Option C.Flag → ℂ} (hτ : ∀ g, g ≠ f → τ' (some g) = τ g)
    (hτf : τ' (some f) * τ' none = τ f) {u c : ℂ} (hu : u ≠ 0) (hc : c ≠ 0)
    (hus : τ' (bif s then none else some f) = u) {w : Fin 2 → ℂ}
    (hw : adjugate (Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ w = c • ![u, 1]) (m : L → Fin 2 → ℂ) :
    (C.markAt v z hz).branchCrossRatios Z σ τ (fun o ↦ o.elim w m) =
      (C.bubbleNode f).branchCrossRatios (C.extendBubbleNode f Z 1 !![0, 1; 1, 0])
        (C.extendBubbleNode f σ 0 0) τ' (fun o ↦ o.elim ![1, 1] m) := by
  have hdet (e : (serreGraph C.data).E) : (Z e * !![1, σ e; 0, 1]).det = (Z e).det := by
    simp [det_mul, det_fin_two_of]
  have hA : (Z (f, s) * !![1, σ (f, s); 0, 1]).det ≠ 0 := (hdet (f, s)).trans_ne hZ
  -- The coordinates of the new mark are a nonzero multiple of the moved coordinate matrix of the
  -- branch applied to `![u, 1]`.
  have hw' : w = (c / (Z (f, s) * !![1, σ (f, s); 0, 1]).det) •
      ((Z (f, s) * !![1, σ (f, s); 0, 1]) *ᵥ ![u, 1]) := by
    rw [div_eq_inv_mul, ← smul_smul, ← mulVec_smul, ← hw, mulVec_mulVec, mul_adjugate,
      smul_mulVec, one_mulVec, smul_smul, inv_mul_cancel₀ hA, one_smul]
  have hc' : c / (Z (f, s) * !![1, σ (f, s); 0, 1]).det ≠ 0 := div_ne_zero hc hA
  have hM := fun g hg b ↦ C.branchMatrix_bubbleNode_some_of_ne f Z σ τ τ' hg (hτ g hg) b
  have hfalse := C.branchMatrix_bubbleNode_some_false_mul_none_false f Z σ τ τ' hτf
  have htrue := C.branchMatrix_bubbleNode_none_true_mul_some_true f Z σ τ τ' hτf
  have h₁ := C.branchMatrix_bubbleNode_some_self_false f Z σ τ'
  have h₂ := C.branchMatrix_bubbleNode_none_true f Z σ τ'
  have h₃ := C.branchMatrix_bubbleNode_some_self_true f Z σ τ'
  have h₄ := C.branchMatrix_bubbleNode_none_false f Z σ τ'
  have h₅ : C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (f, false) =
      Z (f, false) * !![1, σ (f, false); 0, 1] * !![0, τ' (some f) * τ' none; 1, 0] *
        adjugate (Z (f, true) * !![1, σ (f, true); 0, 1]) := by
    -- `rw` fails: the dart `(f, false)` has the type `C.Flag × Bool`, which is the type of the
    -- branches only once `serreGraph` is unfolded.
    erw [branchMatrix_def]
    simp only [serreGraph_rev, Bool.not_false, hτf]
  have h₆ : C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (f, true) =
      Z (f, true) * !![1, σ (f, true); 0, 1] * !![0, τ' (some f) * τ' none; 1, 0] *
        adjugate (Z (f, false) * !![1, σ (f, false); 0, 1]) := by
    -- `rw` fails, as for `(f, false)`.
    erw [branchMatrix_def]
    simp only [serreGraph_rev, Bool.not_true, hτf]
  rw [branchCrossRatios_def, branchCrossRatios_def, branchMatrix_withMarking]
  funext q
  cases s
  · rw [serreGraph_src_false] at hv
    subst hv
    simp only [Bool.cond_false] at hus
    subst hus
    rw [hw']
    exact projDiv_crossRatioNum_markAt_fst hM hfalse htrue hu hc' hz h₁ h₂ h₃ h₆ hA m q
  · rw [serreGraph_src_true] at hv
    subst hv
    simp only [Bool.cond_true] at hus
    subst hus
    rw [hw']
    exact projDiv_crossRatioNum_markAt_snd hM hfalse htrue hu hc' hz h₁ h₂ h₄ h₅ hA m q

end BubbleNode

end TreeCurve

end SymplecticGeometry.StableCurve

end
