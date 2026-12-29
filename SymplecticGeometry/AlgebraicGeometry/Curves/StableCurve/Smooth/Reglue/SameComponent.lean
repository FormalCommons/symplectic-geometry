/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Equal cross ratios of the regluing with an extra point on one component

Let `C` be a stable tree of spheres, with matrices `Z e` of Möbius coordinates at the branches of
its nodes, and `y` homogeneous coordinates of its special points such that two special points of
one component with dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Write
`x₀ j = y (inr (inr j))`.

For three labels `t` whose marks project onto a component `v` at pairwise distinct points, the
quadruple `t.snocNone`, the three labels followed by the new mark, is computed on `v` in the tree
with the new mark on `v`. More generally, with the new mark on any component `v` and the marks of
`t` seen at distinct points of a component `u`, the cross ratio `TreeCurve.reglueMoveCrossRatios`
at `t.snocNone` is the quotient `projDiv` of `TreeCurve.crossRatioNum` by
`TreeCurve.crossRatioDen` at `t.snocNone` on `u`, whatever `w` is
(`TreeCurve.reglueMoveCrossRatios_snocNone_eq_projDiv`). By `TreeCurve.markVector_markAt_some`
and `TreeCurve.markVector_markAt_none`, the vectors in these are the moved mark vectors of `t k`
on `u` and `C.transitionMatrix B u v *ᵥ w`, for the moved branch matrices `B`.
Where `u = v` and the vectors of the marks of `t` on `v` are pairwise independent,
the cross ratio `TreeCurve.reglueMoveCrossRatios` at `t.snocNone` is the cross ratio of the points
of these three vectors and of the point `ofHomogeneous w` of the new mark
(`TreeCurve.reglueMoveCrossRatios_snocNone`). Since a cross ratio with three distinct points
fixed is injective in the fourth (`OnePoint.crossRatio_bijective`), equal cross ratios for two
nonzero `w` and `w'` on `v` give `ofHomogeneous w = ofHomogeneous w'`.

The vectors of the marks on `v` at gluing parameters `0` are pairwise independent for marks with
distinct projections (`TreeCurve.det_markVector_branchMatrix_zero_ne_zero'`), and stay so near
`((0, 0), x₀)` by continuity. So for `((σ, τ), x)` near `((0, 0), x₀)`, equal cross ratios of
the regluing with an extra point at `w` and `w'` on the same component give proportional
vectors (`TreeCurve.eventually_det_eq_zero_of_reglueMoveCrossRatios_eq`). The argument is that
of `TreeCurve.eq_of_crossRatios_addMark_eq`, with the vectors of the marks for the moved branch
matrices in place of the projections of the marks.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios_snocNone_eq_projDiv`: the
  cross ratio of three marks seen at distinct points of `u`, followed by the new mark, as the
  quotient of the numerator and the denominator of their cross ratio on `u`.
* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios_snocNone`: the cross ratio of
  three marks seen at distinct points of `v`, followed by the new mark at `w` on `v`.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_det_eq_zero_of_reglueMoveCrossRatios_eq`:
  near `((0, 0), x₀)`, equal cross ratios of the regluing with an extra point at `w` and `w'` on
  one component give `(Matrix.of ![w', w]).det = 0`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Filter Topology Matrix TauCeti NodalGluing OnePoint
open scoped Matrix

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **The cross ratio of three marks and the new mark, in homogeneous coordinates.** Let the
marks of the labels `t 0`, `t 1`, `t 2` project onto the component `u` at pairwise distinct points.
Then the cross ratio of the regluing with an extra point at `w` on `v`, at the quadruple
`t.snocNone`, is `projDiv` of `TreeCurve.crossRatioNum` by `TreeCurve.crossRatioDen` at
`t.snocNone` on `u`, in the tree with the new mark on `v`, for the moved branch matrices `B` and
the coordinates `w` of the new mark and `C.reglueMarks y x` of the others. By
`markVector_markAt_some` and `markVector_markAt_none`, the vectors in these are those of the marks
of `t k` on `u` for `B`, and `C.transitionMatrix B u v *ᵥ w` for the new mark. Nothing is assumed
on `w` or on the determinants. -/
theorem reglueMoveCrossRatios_snocNone_eq_projDiv {v u : C.V} {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (w : Fin 2 → ℂ) {t : Fin 3 ↪ K ⊕ M}
    (ht : Function.Injective fun k ↦ C.pointToward u (t k)) :
    C.reglueMoveCrossRatios hz y Z σ τ x w t.snocNone =
      projDiv
        ↑((C.markAt v z hz).crossRatioNum (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
          (fun o ↦ o.elim w (C.reglueMarks y x)) u t.snocNone)
        ↑((C.markAt v z hz).crossRatioDen (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
          (fun o ↦ o.elim w (C.reglueMarks y x)) u t.snocNone) := by
  have ht' := Fin.injective_three_iff.1 ht
  -- The quadruple is computed on `u`: the marks of `t` project onto it at distinct points.
  have hu : u = (C.markAt v z hz).crossRatioComponent t.snocNone := by
    refine (C.markAt v z hz).eq_crossRatioComponent_iff.2 ?_
    simpa only [Function.Embedding.snocNone_zero, Function.Embedding.snocNone_one,
      Function.Embedding.snocNone_two, pointToward_markAt_some] using ht'
  rw [reglueMoveCrossRatios_def, branchCrossRatios_def]
  beta_reduce
  rw [← hu, branchMatrix_withMarking]

/-- **The cross ratio of three marks and the extra point on their component.** Let the marks of
the labels `t 0`, `t 1`, `t 2` project onto the component `v` at pairwise distinct points, and let
their vectors on `v`, for the moved branch matrices and the coordinates `C.reglueMarks y x`, be
pairwise independent. Then for a point `z` of `v` that is not special and a nonzero `w`, the cross
ratio of the regluing with an extra point at `t.snocNone` is the cross ratio of the points of
these three vectors and of `ofHomogeneous w`. -/
theorem reglueMoveCrossRatios_snocNone {v : C.V} {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) {w : Fin 2 → ℂ} (hw : w ≠ 0) {t : Fin 3 ↪ K ⊕ M}
    (ht : Function.Injective fun k ↦ C.pointToward v (t k))
    (hdet : ∀ k l, k ≠ l →
      (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
          (C.reglueMarks y x) v (t k),
        C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
          (C.reglueMarks y x) v (t l)]).det ≠ 0) :
    C.reglueMoveCrossRatios hz y Z σ τ x w t.snocNone =
      crossRatio
        (ofHomogeneous (C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
          (C.reglueMarks y x) v (t 0)))
        (ofHomogeneous (C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
          (C.reglueMarks y x) v (t 1)))
        (ofHomogeneous (C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
          (C.reglueMarks y x) v (t 2)))
        (ofHomogeneous w) := by
  rw [C.reglueMoveCrossRatios_snocNone_eq_projDiv hz y Z σ τ x w ht,
    projDiv_crossRatioNum_crossRatioDen] <;>
    simp only [Function.Embedding.snocNone_zero, Function.Embedding.snocNone_one,
      Function.Embedding.snocNone_two, Function.Embedding.snocNone_three, markVector_markAt_some,
      markVector_markAt_none, transitionMatrix_self, one_mulVec, Option.elim_none,
      Option.elim_some]
  exacts [hw, hdet 0 1 (by decide), hdet 0 2 (by decide), hdet 1 2 (by decide)]

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Near `((0, 0), x₀)`, equal cross ratios of the regluing with an extra point on one
component give proportional vectors.** Let `C` be stable and let `y` be homogeneous coordinates
of the special points such that two special points of one component with dependent coordinates
are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`: for every component `v`, points `z`, `z'` of `v` that are not special,
and any `w`, `w'`, if the cross ratios of the regluing with the extra point at `w` and at `w'`
on `v` are equal, then `w'` and `w` are proportional. The neighbourhood does not depend on `v`,
`z`, `z'`, `w` or `w'`. -/
theorem eventually_det_eq_zero_of_reglueMoveCrossRatios_eq [Fintype K] [Fintype M]
    (hC : C.IsStable) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
        (hz' : z' ∉ C.marking.specialPoints v) {w w' : Fin 2 → ℂ},
        C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w =
          C.reglueMoveCrossRatios hz' y Z p.1.1 p.1.2 p.2 w' →
        (Matrix.of ![w', w]).det = 0 := by
  -- On each component, three labels whose marks project onto it at pairwise distinct points.
  choose t ht using exists_embedding_injective_pointToward hC
  -- Their vectors on it are pairwise independent near `((0, 0), m₀)`.
  have hA : ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      ∀ v k l, k ≠ l →
        (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v
            (t v k),
          C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 v
            (t v l)]).det ≠ 0 := by
    refine eventually_all.2 fun v ↦ eventually_all.2 fun k ↦ eventually_all.2 fun l ↦ ?_
    by_cases hkl : k = l
    · exact Eventually.of_forall fun _ h ↦ absurd hkl h
    refine (C.eventually_det_markVector_ne_zero
      ((C.continuous_branchMatrix_moved Z).comp continuous_fst) continuous_snd ?_).mono
        fun _ h _ ↦ h
    simpa only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      branchMatrix_mul_one_fin_two] using
      C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ ((ht v).ne hkl)
  filter_upwards [C.tendsto_prodMap_reglueMarks y hA] with p hp v z z' hz hz' w w' h
  -- If `w` or `w'` is zero, a row of the matrix vanishes.
  rcases eq_or_ne w 0 with rfl | hw
  · simp [det_fin_two]
  rcases eq_or_ne w' 0 with rfl | hw'
  · simp [det_fin_two]
  rw [C.reglueMoveCrossRatios_congr hz' hz] at h
  have h' := congrFun h (t v).snocNone
  rw [C.reglueMoveCrossRatios_snocNone hz y Z p.1.1 p.1.2 p.2 hw (ht v) (hp v),
    C.reglueMoveCrossRatios_snocNone hz y Z p.1.1 p.1.2 p.2 hw' (ht v) (hp v)] at h'
  -- The points of the three vectors are pairwise distinct, so the cross ratio is injective in
  -- the fourth point.
  have hne {k l : Fin 3} (hkl : k ≠ l) := (ofHomogeneous_eq_ofHomogeneous_iff
    (left_ne_zero_of_det_ne_zero (hp v k l hkl))
    (right_ne_zero_of_det_ne_zero (hp v k l hkl))).not.2 (hp v k l hkl)
  refine (ofHomogeneous_eq_ofHomogeneous_iff hw' hw).1
    ((crossRatio_bijective ⟨hne (by decide), hne (by decide), hne (by decide)⟩).injective h').symm

end TreeCurve

end SymplecticGeometry.StableCurve

end
