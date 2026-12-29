/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Branch
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.LinearAlgebra.Matrix.Adjugate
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
`TreeCurve.crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some` and
`TreeCurve.crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none`: on an old
component they agree up to nonzero scalars, and on the new sphere they agree, up to nonzero scalars,
after the matrix of the branch from `v` to the new sphere, which is invertible since `u ≠ 0`. The
cross ratio of four vectors changes under neither
(`TreeCurve.projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq`). For this the moved branch
matrices of `C.bubbleNode f` from the two old components at `f` to the new sphere are written out
(`TreeCurve.branchMatrix_bubbleNode_some_self_false`,
`TreeCurve.branchMatrix_bubbleNode_none_true`), their products with the reverse branch matrices
are scalars (`TreeCurve.branchMatrix_mul_branchMatrix_rev`), the vectors of the marks of
`C.bubbleNode f` are written out (`TreeCurve.markVector_bubbleNode_none`,
`TreeCurve.markVector_bubbleNode_some`), and every component of a tree lies on one side of the
node `f` (`TauCeti.SerreGraph.IsTree.crosses_src_or_crosses_tgt`).

Given `u`, the gluing parameters `TreeCurve.bubbleNodeGluing` of `C.bubbleNode f` give `u` to the
node of the new sphere on the side of `(f, s)`, `τ f / u` to its other node and `τ g` to every
other node `g`. For `u ≠ 0` they satisfy the hypotheses on the gluing parameters of
`TreeCurve.branchCrossRatios_markAt_eq_branchCrossRatios_bubbleNode`
(`TreeCurve.bubbleNodeGluing_some_of_ne`, `TreeCurve.bubbleNodeGluing_some_self_mul_none`,
`TreeCurve.bubbleNodeGluing_side`).

The same comparison of vectors handles a node that is glued rather than split. Let `e` be a
branch from `v` to `v'` with `τ e.1 ≠ 0` and `Z e`, `Z e.rev` invertible, write
`Ẑ e = Z e * !![1, σ e; 0, 1]`, and let the branch matrix of `e` for `Ẑ` send `w'` on `v'` to a
nonzero multiple of `w` on `v`. Then the cross ratios of the marks are the same with the new mark
at `w` on `v` and at `w'` on `v'` (`TreeCurve.branchCrossRatios_markAt_eq_of_mulVec_eq_smul`).
The product of the branch matrix of `e` with that of `e.rev` is a nonzero scalar
(`TreeCurve.branchMatrix_mul_branchMatrix_rev`). At each quadruple,
the two components where the cross ratios are computed are equal, or are `v` and `v'`
(`TreeCurve.crossRatioComponent_markAt_eq_or`): on a common component the vectors of the marks
agree up to nonzero scalars (`TreeCurve.exists_markVector_markAt_eq_smul`), and on `v` and `v'` the
branch matrix of `e` carries the vectors on `v'` to nonzero multiples of those on `v`
(`TreeCurve.exists_mulVec_markVector_markAt_eq_smul`). Two cases follow. Any `w'` on `v'` may be
moved to its image under the branch matrix of `e` on `v`
(`TreeCurve.branchCrossRatios_markAt_eq_branchMatrix_mulVec`). And `w` on `v` and `w'` on `v'`
may be points that the plumbing at the node of `e` identifies: for `a = adjugate (Ẑ e) *ᵥ w` and
`a' = adjugate (Ẑ e.rev) *ᵥ w'`, we have `a 1 ≠ 0`, `a' 1 ≠ 0` and
`(a 0 / a 1) * (a' 0 / a' 1) = τ e.1` (`TreeCurve.branchCrossRatios_markAt_eq_of_branch`), since
then the branch matrix of `e` sends `w'` to a nonzero multiple of `w`
(`TreeCurve.exists_branchMatrix_mulVec_eq_smul`).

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
  rw [branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_false, extendBubbleNode_some_false,
    extendBubbleNode_some_self_true, ← one_fin_two, Matrix.mul_one, adjugate_one]

/-- **The moved branch matrix from `C.data.snd f` to the new sphere.** With `Z` and `σ` extended
as in `TreeCurve.branchMatrix_bubbleNode_some_of_ne`, the moved branch matrix at `(none, true)`
is minus the moved coordinate matrix of `(f, true)` times `!![0, τ' none; 1, 0]` and
`!![0, 1; 1, 0]`: the sign comes from `adjugate !![0, 1; 1, 0] = -!![0, 1; 1, 0]`. -/
theorem branchMatrix_bubbleNode_none_true :
    (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, true) =
      -(Z (f, true) * !![1, σ (f, true); 0, 1] * !![0, τ' none; 1, 0] * !![0, 1; 1, 0]) := by
  rw [branchMatrix_def]
  simp only [serreGraph_rev, Bool.not_true, extendBubbleNode_none_false,
    extendBubbleNode_none_true, ← one_fin_two, Matrix.mul_one]
  rw [adjugate_fin_two_of, ← Matrix.mul_neg]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end BubbleNodeMatrix

section BubbleNodeMarkVector

variable {R : Type*} [CommRing R] (C : TreeCurve L) (f : C.Flag)
  (M' : (serreGraph (C.bubbleNodeData f)).E → Matrix (Fin 2) (Fin 2) R)

/-- The vector of the new mark `none` of `C.bubbleNode f` on a component `x` is its coordinates
carried from the new sphere by the transition matrix. -/
@[simp]
theorem markVector_bubbleNode_none (m' : Option L → Fin 2 → R) (x : Option C.V) :
    (C.bubbleNode f).markVector M' m' x none =
      (C.bubbleNode f).transitionMatrix M' x none *ᵥ m' none := by
  rw [markVector_def, bubbleNode_marking, bubbleNodeMarking_point_none]

/-- The vector of an old mark `some j` of `C.bubbleNode f` on a component `x` is its coordinates
carried by the transition matrix from the old component `some (C.marking.point j).1` that
carries it. -/
@[simp]
theorem markVector_bubbleNode_some (m' : Option L → Fin 2 → R) (x : Option C.V) (j : L) :
    (C.bubbleNode f).markVector M' m' x (some j) =
      (C.bubbleNode f).transitionMatrix M' x (some (C.marking.point j).1) *ᵥ m' (some j) := by
  rw [markVector_def, bubbleNode_marking, bubbleNodeMarking_point_some, toOptionSigma_fst]

end BubbleNodeMarkVector

section BubbleNode

variable {C : TreeCurve L} {f : C.Flag}
  {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {M' : (serreGraph (C.bubbleNodeData f)).E → Matrix (Fin 2) (Fin 2) ℂ}
  (hM : ∀ g, g ≠ f → ∀ b, M' (some g, b) = M (g, b))
  (hfalse : M' (some f, false) * M' (none, false) = M (f, false))
  (htrue : M' (none, true) * M' (some f, true) = -M (f, true))
  {A₀ A₁ : Matrix (Fin 2) (Fin 2) ℂ} {u c : ℂ} (hu : u ≠ 0) (hc : c ≠ 0)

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
  rcases C.isTree.crosses_src_or_crosses_tgt (f, false) x with h | h <;>
      simp only [serreGraph_src_false, serreGraph_tgt_false] at h
  · have hr := crosses_rev.2 h
    rw [serreGraph_rev, Bool.not_false] at hr
    have hst := C.transitionMatrix_tgt_eq_mul_of_crosses M (e := (f, true)) (by simpa using hr)
    rw [serreGraph_src_true, serreGraph_tgt_true] at hst
    rw [C.transitionMatrix_bubbleNode_some_none_of_crosses_true hM hfalse htrue hr, hst,
      ← mulVec_mulVec, ← mulVec_mulVec]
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
  rcases C.isTree.crosses_src_or_crosses_tgt (f, false) x with h | h <;>
      simp only [serreGraph_src_false, serreGraph_tgt_false] at h
  · have hr := crosses_rev.2 h
    rw [serreGraph_rev, Bool.not_false] at hr
    rw [C.transitionMatrix_bubbleNode_some_none_of_crosses_true hM hfalse htrue hr,
      ← mulVec_mulVec]
    refine ⟨-c, neg_ne_zero.2 hc,
      (mulVec_smul _ _ _).symm.trans (congrArg _ ?_)⟩
    rw [h₂]
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, Matrix.mul_apply] <;> ring
  · have hst := C.transitionMatrix_tgt_eq_mul_of_crosses M (e := (f, false)) (by simpa using h)
    rw [serreGraph_src_false, serreGraph_tgt_false] at hst
    rw [C.transitionMatrix_bubbleNode_some_none_of_crosses_false hM hfalse htrue h, hst,
      ← mulVec_mulVec, ← mulVec_mulVec]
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
    (h₃ : M' (some f, false) * M' (some f, true) = (u * A₀.det) • 1) (hA : A₀.det ≠ 0)
    (a : Option L) :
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
    rcases C.isTree.crosses_src_or_crosses_tgt (f, false) (C.marking.point j).1 with h | h <;>
      simp only [serreGraph_src_false, serreGraph_tgt_false] at h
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
        mulVec_mulVec, ← Matrix.mul_assoc, h₃, Matrix.smul_mul, Matrix.one_mul, smul_mulVec,
        inv_smul_smul₀ (mul_ne_zero hu hA)]

include hM hfalse htrue hu hc in
/-- On the new sphere, after the matrix `M' (none, true)` from `C.data.snd f` to the new sphere,
each mark has, up to a nonzero scalar, its vector on `C.data.snd f` in the tree with the new mark
at coordinate `u` at the branch `(f, true)`. -/
private theorem mulVec_markVector_bubbleNode_none_snd (m : L → Fin 2 → ℂ)
    (h₂ : M' (none, true) = -(A₁ * !![0, u; 1, 0] * !![0, 1; 1, 0]))
    (h₄ : M' (none, true) * M' (none, false) = (-(u * A₁.det)) • 1) (hA : A₁.det ≠ 0)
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
    rcases C.isTree.crosses_src_or_crosses_tgt (f, false) (C.marking.point j).1 with h | h <;>
      simp only [serreGraph_src_false, serreGraph_tgt_false] at h
    · refine ⟨(-(u * A₁.det))⁻¹, inv_ne_zero (neg_ne_zero.2 (mul_ne_zero hu hA)), ?_⟩
      rw [C.transitionMatrix_bubbleNode_none_some_of_crosses_false hM hfalse htrue h,
        mulVec_mulVec, ← Matrix.mul_assoc, h₄, Matrix.smul_mul, Matrix.one_mul, smul_mulVec,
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
    (h₃ : M' (some f, false) * M' (some f, true) = (u * A₀.det) • 1)
    (h₆ : M (f, true) = A₁ * !![0, u * τ₁; 1, 0] * adjugate A₀) (hA : A₀.det ≠ 0)
    (m : L → Fin 2 → ℂ) (q : Fin 4 ↪ Option L) :
    OnePoint.projDiv
        (((C.markAt (C.data.fst f) z hz).crossRatioNum M (fun o ↦ o.elim (c • (A₀ *ᵥ ![u, 1])) m)
          ((C.markAt (C.data.fst f) z hz).crossRatioComponent q) q : ℂ) : OnePoint ℂ)
        (((C.markAt (C.data.fst f) z hz).crossRatioDen M (fun o ↦ o.elim (c • (A₀ *ᵥ ![u, 1])) m)
          ((C.markAt (C.data.fst f) z hz).crossRatioComponent q) q : ℂ) : OnePoint ℂ) =
      OnePoint.projDiv
        (((C.bubbleNode f).crossRatioNum M' (fun o ↦ o.elim ![1, 1] m)
          ((C.bubbleNode f).crossRatioComponent q) q : ℂ) : OnePoint ℂ)
        (((C.bubbleNode f).crossRatioDen M' (fun o ↦ o.elim ![1, 1] m)
          ((C.bubbleNode f).crossRatioComponent q) q : ℂ) : OnePoint ℂ) := by
  rcases hq : (C.bubbleNode f).crossRatioComponent q with _ | x
  · rw [crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none hz (.inl rfl) hq]
    choose k hk hkv using mulVec_markVector_bubbleNode_none_fst hM hfalse htrue hu hc m h₁ h₃ hA
    refine (projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq (M' (some f, false)) ?_
      (fun i ↦ k (q i)) (fun i ↦ hk _) fun i ↦ ?_).symm
    · rw [h₁, det_mul, det_fin_two_of]
      simpa using And.intro hA hu
    · rw [hkv]
      rcases q i with _ | j
      · rw [markVector_markAt_none, Option.elim_none, Option.elim_none]
      · rw [markVector_markAt_some, markVector_def, Option.elim_some, Option.elim_some]
  · rw [crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some hz (.inl rfl) hq]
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
    (h₄ : M' (none, true) * M' (none, false) = (-(u * A₁.det)) • 1)
    (h₅ : M (f, false) = A₀ * !![0, τ₀ * u; 1, 0] * adjugate A₁) (hA : A₁.det ≠ 0)
    (m : L → Fin 2 → ℂ) (q : Fin 4 ↪ Option L) :
    OnePoint.projDiv
        (((C.markAt (C.data.snd f) z hz).crossRatioNum M (fun o ↦ o.elim (c • (A₁ *ᵥ ![u, 1])) m)
          ((C.markAt (C.data.snd f) z hz).crossRatioComponent q) q : ℂ) : OnePoint ℂ)
        (((C.markAt (C.data.snd f) z hz).crossRatioDen M (fun o ↦ o.elim (c • (A₁ *ᵥ ![u, 1])) m)
          ((C.markAt (C.data.snd f) z hz).crossRatioComponent q) q : ℂ) : OnePoint ℂ) =
      OnePoint.projDiv
        (((C.bubbleNode f).crossRatioNum M' (fun o ↦ o.elim ![1, 1] m)
          ((C.bubbleNode f).crossRatioComponent q) q : ℂ) : OnePoint ℂ)
        (((C.bubbleNode f).crossRatioDen M' (fun o ↦ o.elim ![1, 1] m)
          ((C.bubbleNode f).crossRatioComponent q) q : ℂ) : OnePoint ℂ) := by
  rcases hq : (C.bubbleNode f).crossRatioComponent q with _ | x
  · rw [crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_none hz (.inr rfl) hq]
    choose k hk hkv using mulVec_markVector_bubbleNode_none_snd hM hfalse htrue hu hc m h₂ h₄ hA
    refine (projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq (M' (none, true)) ?_
      (fun i ↦ k (q i)) (fun i ↦ hk _) fun i ↦ ?_).symm
    · rw [h₂, det_neg, det_mul, det_mul, det_fin_two_of, det_fin_two_of]
      simpa using And.intro hA hu
    · rw [hkv]
      rcases q i with _ | j
      · rw [markVector_markAt_none, Option.elim_none, Option.elim_none]
      · rw [markVector_markAt_some, markVector_def, Option.elim_some, Option.elim_some]
  · rw [crossRatioComponent_markAt_eq_of_crossRatioComponent_bubbleNode_eq_some hz (.inr rfl) hq]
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
  have hA : (Z (f, s) * !![1, σ (f, s); 0, 1]).det ≠ 0 :=
    (det_mul_fin_two_of_one_zero_one _ _).trans_ne hZ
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
  -- The products of the branch matrices between `v` and the new sphere with their reverses.
  have h₃ : (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some f, false) *
      (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (some f, true) =
      (τ' (some f) * (Z (f, false) * !![1, σ (f, false); 0, 1]).det) • 1 := by
    have := (C.bubbleNode f).branchMatrix_mul_branchMatrix_rev
      (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1])
      τ' (some f, false)
    rw [serreGraph_rev] at this
    simpa [extendBubbleNode_some_false, extendBubbleNode_some_self_true, det_fin_two_of]
      using this
  have h₄ : (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, true) *
      (C.bubbleNode f).branchMatrix (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1]) τ' (none, false) =
      (-(τ' none * (Z (f, true) * !![1, σ (f, true); 0, 1]).det)) • 1 := by
    have := (C.bubbleNode f).branchMatrix_mul_branchMatrix_rev
      (fun e ↦ C.extendBubbleNode f Z 1 !![0, 1; 1, 0] e *
        !![1, C.extendBubbleNode f σ 0 0 e; 0, 1])
      τ' (none, true)
    rw [serreGraph_rev] at this
    simpa [extendBubbleNode_none_false, extendBubbleNode_none_true, det_fin_two_of] using this
  have h₅ : C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (f, false) =
      Z (f, false) * !![1, σ (f, false); 0, 1] * !![0, τ' (some f) * τ' none; 1, 0] *
        adjugate (Z (f, true) * !![1, σ (f, true); 0, 1]) := by
    rw [branchMatrix_def]
    simp only [serreGraph_rev, Bool.not_false, hτf]
  have h₆ : C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ (f, true) =
      Z (f, true) * !![1, σ (f, true); 0, 1] * !![0, τ' (some f) * τ' none; 1, 0] *
        adjugate (Z (f, false) * !![1, σ (f, false); 0, 1]) := by
    rw [branchMatrix_def]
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

section GluedNode

/-- **Points related by the branch matrix give the same cross ratios.** Let the branch `e` join
the component `v` to the component `v'`, with `τ e.1 ≠ 0` and `Z e`, `Z e.rev` invertible, and
let the moved branch matrix of `e`, for `Ẑ e = Z e * !![1, σ e; 0, 1]`, send `w'` to `c • w` with
`c ≠ 0`. Then for points `z` of `v` and `z'` of `v'` that are not special, and any coordinates `m`
of the old marks, the cross ratios of the marks for the moved branch matrices agree, with the new
mark at `w` on `v` and at `w'` on `v'`. -/
theorem branchCrossRatios_markAt_eq_of_mulVec_eq_smul {C : TreeCurve L}
    {e : (serreGraph C.data).E} {v v' : C.V} (hv : (serreGraph C.data).src e = v)
    (hv' : (serreGraph C.data).tgt e = v') {z z' : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) (hz' : z' ∉ C.marking.specialPoints v')
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) {w w' : Fin 2 → ℂ} {c : ℂ} (hτ : τ e.1 ≠ 0)
    (hZ : (Z e).det ≠ 0) (hZ' : (Z ((serreGraph C.data).rev e)).det ≠ 0) (hc : c ≠ 0)
    (hcw : C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e *ᵥ w' = c • w)
    (m : L → Fin 2 → ℂ) :
    (C.markAt v z hz).branchCrossRatios Z σ τ (fun o ↦ o.elim w m) =
      (C.markAt v' z' hz').branchCrossRatios Z σ τ (fun o ↦ o.elim w' m) := by
  have hA : (Z e * !![1, σ e; 0, 1]).det ≠ 0 :=
    (det_mul_fin_two_of_one_zero_one _ _).trans_ne hZ
  have hA' : (Z ((serreGraph C.data).rev e) *
      !![1, σ ((serreGraph C.data).rev e); 0, 1]).det ≠ 0 :=
    (det_mul_fin_two_of_one_zero_one _ _).trans_ne hZ'
  have hk := mul_ne_zero hτ (mul_ne_zero hA hA')
  have hM := C.branchMatrix_mul_branchMatrix_rev (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e
  funext q
  simp only [branchCrossRatios_def, branchMatrix_withMarking]
  rcases crossRatioComponent_markAt_eq_or hv hv' hz hz' q with hq | ⟨hq, hq'⟩
  · rw [hq]
    choose d hd hdv using C.exists_markVector_markAt_eq_smul hv hv' hz hz' hc hk hcw hM m
      ((C.markAt v' z' hz').crossRatioComponent q)
    exact projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq 1 (by simp) (fun i ↦ d (q i))
      (fun i ↦ hd _) fun i ↦ by rw [one_mulVec, hdv]
  · rw [hq, hq']
    choose d hd hdv using C.exists_mulVec_markVector_markAt_eq_smul hv hv' hz hz' hc hk hcw hM m
    refine (projDiv_crossRatioNum_eq_of_smul_mulVec_markVector_eq
      (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e)
      (C.det_branchMatrix_ne_zero (Z := fun e ↦ Z e * !![1, σ e; 0, 1]) hτ hA
        hA') (fun i ↦ (d (q i))⁻¹) (fun i ↦ inv_ne_zero (hd _)) fun i ↦ ?_).symm
    rw [hdv, smul_smul, inv_mul_cancel₀ (hd _), one_smul]

/-- **Moving the new mark across a glued node by the branch matrix.** Let the branch `e` join the
component `v` to the component `v'`, with `τ e.1 ≠ 0` and `Z e`, `Z e.rev` invertible, and write
`Ẑ e = Z e * !![1, σ e; 0, 1]`. Then for points `z` of `v` and `z'` of `v'` that are not special,
any `w'` and any coordinates `m` of the old marks, the cross ratios of the marks for the moved
branch matrices with the new mark at `w'` on `v'` are those with the new mark on `v` at the image
of `w'` under the moved branch matrix of `e`. -/
theorem branchCrossRatios_markAt_eq_branchMatrix_mulVec {C : TreeCurve L}
    {e : (serreGraph C.data).E} {v v' : C.V} (hv : (serreGraph C.data).src e = v)
    (hv' : (serreGraph C.data).tgt e = v') {z z' : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) (hz' : z' ∉ C.marking.specialPoints v')
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (hτ : τ e.1 ≠ 0) (hZ : (Z e).det ≠ 0)
    (hZ' : (Z ((serreGraph C.data).rev e)).det ≠ 0) (w' : Fin 2 → ℂ) (m : L → Fin 2 → ℂ) :
    (C.markAt v' z' hz').branchCrossRatios Z σ τ (fun o ↦ o.elim w' m) =
      (C.markAt v z hz).branchCrossRatios Z σ τ
        (fun o ↦ o.elim (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ e *ᵥ w') m) :=
  (branchCrossRatios_markAt_eq_of_mulVec_eq_smul hv hv' hz hz' Z σ τ hτ hZ hZ' one_ne_zero
    (one_smul _ _).symm m).symm

/-- **Points related at a glued node give the same cross ratios.** Let the branch `e` join the
component `v` to the component `v'`, with `τ e.1 ≠ 0` and `Z e`, `Z e.rev` invertible, and write
`Ẑ e = Z e * !![1, σ e; 0, 1]`. Let `a = adjugate (Ẑ e) *ᵥ w` and `a' = adjugate (Ẑ e.rev) *ᵥ w'`
have `a 1 ≠ 0`, `a' 1 ≠ 0` and `(a 0 / a 1) * (a' 0 / a' 1) = τ e.1`, so that the points `w` of
`v` and `w'` of `v'` are identified by the plumbing at the node of `e`. Then for points `z` of `v`
and `z'` of `v'` that are not special, and any coordinates `m` of the old marks, the cross ratios
of the marks for the moved branch matrices agree, with the new mark at `w` on `v` and at `w'` on
`v'`. -/
theorem branchCrossRatios_markAt_eq_of_branch {C : TreeCurve L} {e : (serreGraph C.data).E}
    {v v' : C.V} (hv : (serreGraph C.data).src e = v) (hv' : (serreGraph C.data).tgt e = v')
    {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
    (hz' : z' ∉ C.marking.specialPoints v')
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) {w w' : Fin 2 → ℂ} (hτ : τ e.1 ≠ 0)
    (hZ : (Z e).det ≠ 0) (hZ' : (Z ((serreGraph C.data).rev e)).det ≠ 0)
    (h1 : (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 ≠ 0)
    (h1' : (adjugate (Z ((serreGraph C.data).rev e) *
      !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1 ≠ 0)
    (h : (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 0 /
        (adjugate (Z e * !![1, σ e; 0, 1]) *ᵥ w) 1 *
      ((adjugate (Z ((serreGraph C.data).rev e) *
          !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 0 /
        (adjugate (Z ((serreGraph C.data).rev e) *
          !![1, σ ((serreGraph C.data).rev e); 0, 1]) *ᵥ w') 1) = τ e.1)
    (m : L → Fin 2 → ℂ) :
    (C.markAt v z hz).branchCrossRatios Z σ τ (fun o ↦ o.elim w m) =
      (C.markAt v' z' hz').branchCrossRatios Z σ τ (fun o ↦ o.elim w' m) := by
  obtain ⟨c, hc, hcw⟩ := C.exists_branchMatrix_mulVec_eq_smul (fun e ↦ Z e * !![1, σ e; 0, 1])
    hτ ((det_mul_fin_two_of_one_zero_one _ _).trans_ne hZ) h1 h1' h
  exact branchCrossRatios_markAt_eq_of_mulVec_eq_smul hv hv' hz hz' Z σ τ hτ hZ hZ' hc hcw m

end GluedNode

section BubbleNodeGluing

variable (C : TreeCurve L)

/-- **The gluing parameters of `C.bubbleNode f` that split the node `f` at `u`.** For a branch
`(f, s)` of the node `f`, gluing parameters `τ` of `C` and `u : ℂ`: the node of the new sphere on
the side of `(f, s)` (`some f` for `s = false`, `none` for `s = true`) gets `u`, its other node
gets `τ f / u`, and every other node `some g` keeps `τ g`. For `u ≠ 0` the two gluing parameters
of the new sphere multiply to `τ f` (`TreeCurve.bubbleNodeGluing_some_self_mul_none`). -/
noncomputable def bubbleNodeGluing (f : C.Flag) (s : Bool) (τ : C.Flag → ℂ) (u : ℂ) :
    Option C.Flag → ℂ :=
  fun o ↦ if o = (bif s then none else some f) then u
    else if o = (bif s then some f else none) then τ f / u else o.elim (τ f) τ

/-- The definition of the gluing parameters of `C.bubbleNode f` that split the node `f`. -/
theorem bubbleNodeGluing_def (f : C.Flag) (s : Bool) (τ : C.Flag → ℂ) (u : ℂ) :
    C.bubbleNodeGluing f s τ u = fun o ↦ if o = (bif s then none else some f) then u
      else if o = (bif s then some f else none) then τ f / u else o.elim (τ f) τ :=
  (rfl)

variable {C} {f : C.Flag} (s : Bool) (τ : C.Flag → ℂ) (u : ℂ)

/-- The node `none` of the new sphere, at the branch `(f, true)`, gets `u` if `s = true` and
`τ f / u` if `s = false`. -/
@[simp]
theorem bubbleNodeGluing_none : C.bubbleNodeGluing f s τ u none = bif s then u else τ f / u := by
  cases s <;> simp [bubbleNodeGluing_def]

/-- The node `some f` of the new sphere, at the branch `(f, false)`, gets `τ f / u` if `s = true`
and `u` if `s = false`. -/
@[simp]
theorem bubbleNodeGluing_some_self :
    C.bubbleNodeGluing f s τ u (some f) = bif s then τ f / u else u := by
  cases s <;> simp [bubbleNodeGluing_def]

/-- A node `some g` with `g ≠ f` keeps the gluing parameter `τ g`. -/
@[simp]
theorem bubbleNodeGluing_some_of_ne {g : C.Flag} (hg : g ≠ f) :
    C.bubbleNodeGluing f s τ u (some g) = τ g := by
  cases s <;> simp [bubbleNodeGluing_def, hg]

/-- The node of the new sphere on the side of the branch `(f, s)` gets `u`. -/
theorem bubbleNodeGluing_side : C.bubbleNodeGluing f s τ u (bif s then none else some f) = u := by
  cases s <;> simp

variable {u} in
/-- For `u ≠ 0` the gluing parameters of the two nodes of the new sphere multiply to `τ f`. -/
theorem bubbleNodeGluing_some_self_mul_none (hu : u ≠ 0) :
    C.bubbleNodeGluing f s τ u (some f) * C.bubbleNodeGluing f s τ u none = τ f := by
  cases s <;> simp [mul_div_cancel₀, hu]

variable {τ} in
/-- If the node `f` stays, `τ f = 0`, then splitting it at `0` gives both nodes of the new sphere
the gluing parameter `τ f = 0`. -/
theorem bubbleNodeGluing_zero_of_eq_zero (hτ : τ f = 0) :
    C.bubbleNodeGluing f s τ 0 = fun o ↦ o.elim (τ f) τ := by
  funext o
  rcases o with _ | g
  · cases s <;> simp [hτ]
  · by_cases hg : g = f
    · subst hg
      cases s <;> simp [hτ]
    · simp [hg]

end BubbleNodeGluing

end TreeCurve

end SymplecticGeometry.StableCurve

end
