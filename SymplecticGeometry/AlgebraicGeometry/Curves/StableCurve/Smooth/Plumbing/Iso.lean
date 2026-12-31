/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Matrix
public import TauCeti.Combinatorics.Graph.Serre.Iso
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Between

/-!
# The plumbing matrices of two trees of spheres along an isomorphism of their trees

Let `C` and `C'` be trees of spheres and `φ` an isomorphism of their Serre graphs, such as the
isomorphism `e.toIso.toSerreGraphIso` of an isomorphism of trees `e`. This file compares the
transition matrices and the branch matrices of `Smooth/Plumbing/Matrix.lean` of `C` and `C'` read
through `φ`, when the matrices of `C'` are those of `C` changed by a matrix `N v` on each
component `v` of `C`, up to scalars:

* the transition matrix of `C'` for `M'` between the images of two components is the transition
  matrix of `C` between them for `M'` read through `φ` (`TreeCurve.transitionMatrix_equivV`).
  The proof is an induction along the path in the tree, as for
  `TreeCurve.transitionMatrix_restrict` in `Smooth/Plumbing/Restrict.lean`, with the fact that
  `φ` preserves crossings;
* on one tree, if `M' p * N (tgt p)` is a scalar multiple of `N (src p) * M p` for every branch
  `p`, then the transition matrix for `M'` between two components, times `N` of the second, is a
  scalar multiple of `N` of the first times the transition matrix for `M`
  (`TreeCurve.exists_transitionMatrix_mul_eq_smul`), by the same induction. With the previous
  item, the same holds along `φ` when `M' (φ p) * N (tgt p)` is a scalar multiple of
  `N (src p) * M p` (`TreeCurve.exists_transitionMatrix_equivV_mul_eq_smul`);
* if the coordinate matrices `Z' (φ p)` of `C'` are the products `N (src p) * Z p` up to a
  scalar and the gluing parameters agree, the branch matrices satisfy the hypothesis above
  (`TreeCurve.branchMatrix_equivE_mul`), so their transition matrices satisfy its conclusion
  (`TreeCurve.exists_transitionMatrix_branchMatrix_equivV_mul_eq_smul`).

The scalar on the coordinate matrices of a branch `p` is a scalar multiple of the whole matrix,
so that it rescales both homogeneous coordinates alike: it does not change the affine coordinate
at the flag point of `p`, and so keeps the relation `u * u' = τ` between the coordinates at the
two ends of a node.

## Main results

All in the namespace `SymplecticGeometry.StableCurve`.

* `TreeCurve.transitionMatrix_equivV`: naturality of the transition matrices along `φ`.
* `TreeCurve.exists_transitionMatrix_mul_eq_smul`: the transition matrices of one tree after a
  change of its matrices by a matrix on each component, up to a scalar.
* `TreeCurve.exists_transitionMatrix_equivV_mul_eq_smul`,
  `TreeCurve.exists_transitionMatrix_equivV_mul_eq_smul_of_ne_zero`:
  the two combined along `φ`, up to a scalar, nonzero when those of the branches are.
* `TreeCurve.branchMatrix_equivE_mul`: naturality of the branch
  matrices along `φ`, up to a scalar.
* `TreeCurve.exists_transitionMatrix_branchMatrix_equivV_mul_eq_smul`:
  naturality of the transition matrices of the branch matrices along `φ`, up to a nonzero scalar.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public noncomputable section

open TauCeti NodalGluing SerreGraph
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L L' : Type*} {C : TreeCurve L} {C' : TreeCurve L'}
  (φ : (serreGraph C.data).Iso (serreGraph C'.data)) {R : Type*} [CommRing R]

/-- **The transition matrices along an isomorphism of trees.** Let `φ` be an isomorphism of the
Serre graphs of `C` and `C'`, and `M'` matrices on the branches of `C'`. For all components `u`
and `w` of `C`, the transition matrix of `C'` for `M'` from `φ u` to `φ w` is the transition
matrix of `C` from `u` to `w` for the matrices `M' (φ p)` on the branches `p` of `C`. -/
theorem transitionMatrix_equivV (M' : (serreGraph C'.data).E → Matrix (Fin 2) (Fin 2) R)
    (u w : C.V) :
    C'.transitionMatrix M' (φ.equivV u) (φ.equivV w) =
      C.transitionMatrix (fun p ↦ M' (φ.equivE p)) u w := by
  refine SerreGraph.crosses_induction (motive := fun x ↦
      C'.transitionMatrix M' (φ.equivV x) (φ.equivV w) =
        C.transitionMatrix (fun p ↦ M' (φ.equivE p)) x w)
    (C.isTree.nonempty_path u w) (by simp) ?_
  intro p hp ih
  replace hp := hp.crosses_src
  have hp' : (serreGraph C'.data).Crosses ((serreGraph C'.data).src (φ.equivE p))
      (φ.equivV w) (φ.equivE p) := by
    rw [Iso.map_src, Iso.crosses_equivV_iff]
    exact hp
  have hT := C'.transitionMatrix_eq_mul_of_crosses M' hp'
  rw [Iso.map_src, Iso.map_tgt] at hT
  rw [hT, ih, C.transitionMatrix_eq_mul_of_crosses _ hp]

/-- **The transition matrices after a change by a matrix on each component.** Let `M` and `M'`
be matrices on the branches of `C`, `N v` a matrix for each component `v`, and `c p` scalars
such that `M' p * N (tgt p) = c p • (N (src p) * M p)` for every branch `p`. Then for all
components `u` and `w`, the transition matrix for `M'` from `u` to `w` times `N w` is
`a • (N u * T)`, where `T` is the transition matrix for `M` from `u` to `w`, for some `a` in the
submonoid generated by the scalars `c p`. -/
theorem exists_transitionMatrix_mul_eq_smul
    {M M' : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
    {N : C.V → Matrix (Fin 2) (Fin 2) R} {c : (serreGraph C.data).E → R}
    (h : ∀ p, M' p * N ((serreGraph C.data).tgt p) =
      c p • (N ((serreGraph C.data).src p) * M p))
    (u w : C.V) :
    ∃ a ∈ Submonoid.closure (Set.range c),
      C.transitionMatrix M' u w * N w = a • (N u * C.transitionMatrix M u w) := by
  refine SerreGraph.crosses_induction (motive := fun x ↦ ∃ a ∈ Submonoid.closure (Set.range c),
      C.transitionMatrix M' x w * N w = a • (N x * C.transitionMatrix M x w))
    (C.isTree.nonempty_path u w) ⟨1, one_mem _, by simp⟩ ?_
  rintro p hp ⟨a, ha, hpa⟩
  replace hp := hp.crosses_src
  refine ⟨a * c p, mul_mem ha (Submonoid.subset_closure ⟨p, rfl⟩), ?_⟩
  rw [C.transitionMatrix_eq_mul_of_crosses M' hp, C.transitionMatrix_eq_mul_of_crosses M hp,
    Matrix.mul_assoc, hpa, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.smul_mul, smul_smul,
    Matrix.mul_assoc]

/-- **The transition matrices along an isomorphism of trees, changed by a matrix on each
component.** Let `φ` be an isomorphism of the Serre graphs of `C` and `C'`, `M` and `M'`
matrices on the branches of `C` and `C'`, `N v` a matrix for each component `v` of `C`, and
`c p` scalars such that `M' (φ p) * N (tgt p) = c p • (N (src p) * M p)` for every branch `p`
of `C`. Then for all components `u` and `w` of `C`, the transition matrix of `C'` for `M'` from
`φ u` to `φ w` times `N w` is `a • (N u * T)`, where `T` is the transition matrix of `C` for `M`
from `u` to `w`, for some `a` in the submonoid generated by the scalars `c p`. -/
theorem exists_transitionMatrix_equivV_mul_eq_smul
    {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
    {M' : (serreGraph C'.data).E → Matrix (Fin 2) (Fin 2) R}
    {N : C.V → Matrix (Fin 2) (Fin 2) R} {c : (serreGraph C.data).E → R}
    (h : ∀ p, M' (φ.equivE p) * N ((serreGraph C.data).tgt p) =
      c p • (N ((serreGraph C.data).src p) * M p))
    (u w : C.V) :
    ∃ a ∈ Submonoid.closure (Set.range c),
      C'.transitionMatrix M' (φ.equivV u) (φ.equivV w) * N w =
        a • (N u * C.transitionMatrix M u w) := by
  rw [transitionMatrix_equivV]
  exact exists_transitionMatrix_mul_eq_smul h u w

/-- **The transition matrices along an isomorphism of trees, up to a nonzero scalar.** Under the
hypotheses of `TreeCurve.exists_transitionMatrix_equivV_mul_eq_smul`, over a domain and with
every scalar `c p` nonzero, the scalar relating the transition matrices is nonzero. -/
theorem exists_transitionMatrix_equivV_mul_eq_smul_of_ne_zero [IsDomain R]
    {M : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
    {M' : (serreGraph C'.data).E → Matrix (Fin 2) (Fin 2) R}
    {N : C.V → Matrix (Fin 2) (Fin 2) R} {c : (serreGraph C.data).E → R}
    (hc : ∀ p, c p ≠ 0)
    (h : ∀ p, M' (φ.equivE p) * N ((serreGraph C.data).tgt p) =
      c p • (N ((serreGraph C.data).src p) * M p))
    (u w : C.V) :
    ∃ a : R, a ≠ 0 ∧
      C'.transitionMatrix M' (φ.equivV u) (φ.equivV w) * N w =
        a • (N u * C.transitionMatrix M u w) := by
  obtain ⟨a, ha, hT⟩ := exists_transitionMatrix_equivV_mul_eq_smul φ h u w
  have hle : Submonoid.closure (Set.range c) ≤ nonZeroDivisors R :=
    Submonoid.closure_le.2 (Set.range_subset_iff.2 fun p ↦ mem_nonZeroDivisors_of_ne_zero (hc p))
  exact ⟨a, nonZeroDivisors.ne_zero (hle ha), hT⟩

/-- **The branch matrices along an isomorphism of trees.** Let `φ` be an isomorphism of the
Serre graphs of `C` and `C'`, and let the gluing parameters `τ'` of `C'` and `τ` of `C` agree
along `φ`. If the coordinate matrix `Z' (φ p)` of `C'` is `b p • (N (src p) * Z p)` for every
branch `p` of `C`, then the branch matrix of `C'` at `φ p` times `N (tgt p)` is
`(b p * b p' * det (N (tgt p))) • (N (src p) * B)`, where `p'` is the reverse of `p` and `B` the
branch matrix of `C` at `p`. -/
theorem branchMatrix_equivE_mul {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
    {Z' : (serreGraph C'.data).E → Matrix (Fin 2) (Fin 2) R} {τ : C.Flag → R}
    {τ' : C'.Flag → R} {N : C.V → Matrix (Fin 2) (Fin 2) R} {b : (serreGraph C.data).E → R}
    (hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1)
    (hZ : ∀ p, Z' (φ.equivE p) = b p • (N ((serreGraph C.data).src p) * Z p))
    (p : (serreGraph C.data).E) :
    C'.branchMatrix Z' τ' (φ.equivE p) * N ((serreGraph C.data).tgt p) =
      (b p * b ((serreGraph C.data).rev p) * (N ((serreGraph C.data).tgt p)).det) •
        (N ((serreGraph C.data).src p) * C.branchMatrix Z τ p) := by
  have hrev : Z' ((serreGraph C'.data).rev (φ.equivE p)) =
      b ((serreGraph C.data).rev p) •
        (N ((serreGraph C.data).tgt p) * Z ((serreGraph C.data).rev p)) := by
    rw [← Iso.map_rev, hZ, SerreGraph.src_rev]
  rw [branchMatrix_def, branchMatrix_def, hτ, hZ, hrev, Matrix.adjugate_smul,
    Matrix.adjugate_mul_distrib, Fintype.card_fin, pow_one]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.adjugate_mul,
    Matrix.mul_one, smul_smul]
  ring_nf

/-- **The transition matrices of the branch matrices along an isomorphism of trees.** Under the
hypotheses of `TreeCurve.branchMatrix_equivE_mul`, over a domain, with the scalars `b p` and the
determinants of the matrices `N v` nonzero, for all components `u` and `w` of `C` the transition
matrix of `C'` for the branch matrices from `φ u` to `φ w` times `N w` is a nonzero multiple of
`N u` times the transition matrix of `C` for the branch matrices from `u` to `w`. -/
theorem exists_transitionMatrix_branchMatrix_equivV_mul_eq_smul [IsDomain R]
    {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) R}
    {Z' : (serreGraph C'.data).E → Matrix (Fin 2) (Fin 2) R} {τ : C.Flag → R}
    {τ' : C'.Flag → R} {N : C.V → Matrix (Fin 2) (Fin 2) R} {b : (serreGraph C.data).E → R}
    (hτ : ∀ p, τ' (φ.equivE p).1 = τ p.1)
    (hZ : ∀ p, Z' (φ.equivE p) = b p • (N ((serreGraph C.data).src p) * Z p))
    (hb : ∀ p, b p ≠ 0) (hN : ∀ v, (N v).det ≠ 0) (u w : C.V) :
    ∃ a : R, a ≠ 0 ∧
      C'.transitionMatrix (C'.branchMatrix Z' τ') (φ.equivV u) (φ.equivV w) * N w =
        a • (N u * C.transitionMatrix (C.branchMatrix Z τ) u w) :=
  exists_transitionMatrix_equivV_mul_eq_smul_of_ne_zero φ
    (fun p ↦ mul_ne_zero (mul_ne_zero (hb p) (hb _)) (hN _))
    (branchMatrix_equivE_mul φ hτ hZ) u w

end TreeCurve

end SymplecticGeometry.StableCurve

end
