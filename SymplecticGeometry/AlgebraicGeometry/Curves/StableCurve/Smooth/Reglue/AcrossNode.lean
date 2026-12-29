/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo
import SymplecticGeometry.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# The extra point on either side of a staying node

Let `C` be a stable tree of spheres, with matrices `Z e` of Möbius coordinates at the branches of
its nodes, and `y` homogeneous coordinates of its special points such that two special points of
one component with dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Write
`x₀ j = y (inr (inr j))` and `B` for the branch matrices of the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`.

A cross ratio `projDiv a b` of finite points is `∞` exactly when `b = 0`
(`OnePoint.coe_projDiv_coe_eq_infty_iff`), the case `a = 0` included. So for three marks whose
projections onto a component `u` are pairwise distinct, followed by the new mark, the cross ratio
`TreeCurve.reglueMoveCrossRatios` is `∞` exactly when the vector of the third mark on `u` and that
of the new mark are dependent, once the vectors of the first two marks on `u` are independent
(`TreeCurve.reglueMoveCrossRatios_snocNone_eq_infty_iff`).

Let a branch `e`, from `u` to `u'`, lie on the path from `v` to `v'`, with `τ e.1 = 0`. Then the
branch matrices of `e` and of its reverse have determinant `0` and multiply to `0`
(`TreeCurve.det_branchMatrix`, `TreeCurve.branchMatrix_mul_branchMatrix_rev`). Take marks `i`,
`j` beyond `e` with distinct projections onto `u'`, and marks `k`, `l` beyond the reverse of `e`
with distinct projections onto `u` (`TreeCurve.exists_crosses_pointToward_ne`). With the new mark
on `v`, its vector on `u'` and that of `k` are both images under the branch matrix of the reverse of
`e`, so the quadruple `(i, j, k, new)` has cross ratio `∞`. If the same holds with the new mark on
`v'`, its vector `n'` on `u'` depends on that of `k`, which the branch matrix of `e` kills, so its
vector on `u`, the image of `n'` under that matrix, is `0`. Then the quadruples `(k, i, l, new)`
and `(l, i, k, new)` have cross ratio `∞` with the new mark on `v'`; with the new mark on `v`, this
would make its vector `n` on `u` depend on those of `k` and of `l`, which are independent, so
`n = 0`. Near `((0, 0), x₀)`, uniformly, the vectors of marks with distinct projections are
independent (`TreeCurve.det_markVector_branchMatrix_zero_ne_zero'`, by continuity), so the cross
ratios of the regluing with an extra point on `v` at a `w` whose vector on `u` is nonzero differ
from those with an extra point on `v'`, whatever `w'` is
(`TreeCurve.eventually_reglueMoveCrossRatios_ne_of_crosses`).

When every `Z e` is invertible, a nonzero `w` is enough. Follow the vector of the new mark on `v`
from `v` toward the source of `e` (`TauCeti.SerreGraph.crosses_induction`). Either it is still
nonzero there, or it vanishes first just beyond some branch `f` crossed on the way. Then the
branch matrix of `f` kills a nonzero vector, so its determinant, a nonzero multiple of the gluing
parameter of its node (`TreeCurve.det_branchMatrix`), is `0`, and the result above applies to the
reverse of `f`, which is crossed from `v` to `v'`
(`TreeCurve.eventually_reglueMoveCrossRatios_ne_of_crosses_of_ne_zero`).

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.reglueMoveCrossRatios_snocNone_eq_infty_iff`: the
  cross ratio of three marks seen at distinct points of `u`, followed by the new mark, is `∞`
  exactly when the vectors of the third mark and of the new mark on `u` are dependent.
* `SymplecticGeometry.StableCurve.TreeCurve.eventually_reglueMoveCrossRatios_ne_of_crosses`: near
  `((0, 0), x₀)`, across a branch whose node stays, the cross ratios of the regluing with an
  extra point on either side differ, when the vector of the point on the near side is nonzero on
  the source of the branch.
* `TreeCurve.eventually_reglueMoveCrossRatios_ne_of_crosses_of_ne_zero`: the same for every
  nonzero vector `w` of the point on the near side, when the coordinate matrices `Z e` are
  invertible.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Filter Topology Matrix TauCeti NodalGluing OnePoint

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))

/-- **Where the cross ratio of three marks and the new mark is `∞`.** For three labels `t` whose
marks project onto a component `u` at pairwise distinct points, and whose first two have
independent vectors on `u`, the cross ratio of the regluing with an extra point at `w` on `v`, at
the quadruple `t.snocNone`, is `∞` exactly when the vector of the third mark on `u` and the
vector of the new mark on `u` are dependent. -/
theorem reglueMoveCrossRatios_snocNone_eq_infty_iff {v u : C.V} {z : OnePoint ℂ}
    (hz : z ∉ C.marking.specialPoints v) (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
    (Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ) (σ : (serreGraph C.data).E → ℂ)
    (τ : C.Flag → ℂ) (x : M → Fin 2 → ℂ) (w : Fin 2 → ℂ) {t : Fin 3 ↪ K ⊕ M}
    (ht : Function.Injective fun k ↦ C.pointToward u (t k))
    (h01 : (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
        (C.reglueMarks y x) u (t 0),
      C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
        (C.reglueMarks y x) u (t 1)]).det ≠ 0) :
    C.reglueMoveCrossRatios hz y Z σ τ x w t.snocNone = ∞ ↔
      (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ)
          (C.reglueMarks y x) u (t 2),
        C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, σ e; 0, 1]) τ) u v *ᵥ w]).det =
        0 := by
  have ht' := Fin.injective_three_iff.1 ht
  -- The quadruple is computed on `u`: the marks of `t` project onto it at distinct points.
  have hu : u = (C.markAt v z hz).crossRatioComponent t.snocNone := by
    refine (C.markAt v z hz).eq_crossRatioComponent_iff.2 ?_
    simpa only [Function.Embedding.snocNone_zero, Function.Embedding.snocNone_one,
      Function.Embedding.snocNone_two, pointToward_markAt_some] using ht'
  rw [reglueMoveCrossRatios_def, branchCrossRatios_def]
  beta_reduce
  rw [← hu, branchMatrix_withMarking, coe_projDiv_coe_eq_infty_iff, crossRatioDen_def]
  simp only [Function.Embedding.snocNone_zero, Function.Embedding.snocNone_one,
    Function.Embedding.snocNone_two, Function.Embedding.snocNone_three, markVector_markAt_some,
    markVector_markAt_none, Option.elim_none, Option.elim_some]
  exact ⟨fun h ↦ (mul_eq_zero.1 h).resolve_left h01, fun h ↦ by rw [h, mul_zero]⟩

variable {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Near `((0, 0), x₀)`, the extra point on either side of a staying node gives different cross
ratios.** Let `C` be stable and let `y` be homogeneous coordinates of the special points such that
two special points of one component with dependent coordinates are equal, with
`y (inl e) = Z e *ᵥ ![0, 1]`. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`, and `B` the branch matrices of `Z e * !![1, σ e; 0, 1]` and `τ`: let the
branch `e` lie on the path in the tree from `v` to `v'`, with `τ e.1 = 0`, let `z` and `z'` be
points of `v` and `v'` that are not special, and let `w` have a nonzero vector
`transitionMatrix B (src e) v *ᵥ w` on the source of `e`. Then the cross ratios of the regluing
with the extra point at `w` on `v` differ from those with the extra point at any `w'` on `v'`.
The neighbourhood does not depend on `v`, `v'`, `e`, `z`, `z'`, `w` or `w'`. -/
theorem eventually_reglueMoveCrossRatios_ne_of_crosses [Fintype K] [Fintype M]
    (hC : C.IsStable) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ {v v' : C.V} {e : (serreGraph C.data).E}, (serreGraph C.data).Crosses v v' e →
        p.1.2 e.1 = 0 → ∀ {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
        (hz' : z' ∉ C.marking.specialPoints v') {w : Fin 2 → ℂ} (w' : Fin 2 → ℂ),
        C.transitionMatrix (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2)
          ((serreGraph C.data).src e) v *ᵥ w ≠ 0 →
        C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w ≠
          C.reglueMoveCrossRatios hz' y Z p.1.1 p.1.2 p.2 w' := by
  -- Marks with distinct projections onto a component have independent vectors there, near
  -- `((0, 0), m₀)`.
  have hA : ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr j)),
      ∀ u i j, C.pointToward u i ≠ C.pointToward u j →
        (of ![C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 u i,
          C.markVector (C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2) p.2 u
            j]).det ≠ 0 := by
    refine eventually_all.2 fun u ↦ eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
    by_cases hij : C.pointToward u i = C.pointToward u j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    refine (C.eventually_det_markVector_ne_zero
      ((C.continuous_branchMatrix_moved Z).comp continuous_fst) continuous_snd ?_).mono
        fun _ h _ ↦ h
    simpa only [Function.comp_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
      branchMatrix_mul_one_fin_two] using C.det_markVector_branchMatrix_zero_ne_zero' y hy hZ hij
  filter_upwards [C.tendsto_prodMap_reglueMarks y hA] with p hp v v' e he hτ z z' hz hz' w w' hw
    heq
  set B := C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2 with hB
  set m := C.reglueMarks y p.2
  set u := (serreGraph C.data).src e
  set u' := (serreGraph C.data).tgt e
  set r := (serreGraph C.data).rev e
  have hp' : ∀ u i j, C.pointToward u i ≠ C.pointToward u j →
      (of ![C.markVector B m u i, C.markVector B m u j]).det ≠ 0 := hp
  -- Marks `i`, `j` beyond `e` and `k`, `l` beyond its reverse, none of them at the flag point of
  -- the branch that it lies beyond.
  obtain ⟨i, j, hij, hci, hcj⟩ := exists_crosses_pointToward_ne hC e
  obtain ⟨k, l, hkl, hck, hcl⟩ := exists_crosses_pointToward_ne hC r
  have hi : C.pointToward u' i ≠ (flagPoint C.data r).2 := pointToward_tgt_ne_flagPoint_rev hci
  have hj : C.pointToward u' j ≠ (flagPoint C.data r).2 := pointToward_tgt_ne_flagPoint_rev hcj
  have hk := pointToward_tgt_ne_flagPoint_rev hck
  have hl := pointToward_tgt_ne_flagPoint_rev hcl
  simp only [r, SerreGraph.tgt_rev, SerreGraph.src_rev, SerreGraph.rev_rev] at hkl hck hk hl
  replace hij : C.pointToward u' i ≠ C.pointToward u' j := hij
  replace hkl : C.pointToward u k ≠ C.pointToward u l := hkl
  replace hck : (serreGraph C.data).Crosses u' (C.marking.point k).1 r := hck
  replace hk : C.pointToward u k ≠ (flagPoint C.data e).2 := hk
  replace hl : C.pointToward u l ≠ (flagPoint C.data e).2 := hl
  have pi : C.pointToward u i = (flagPoint C.data e).2 := pointToward_eq_flagPoint rfl hci
  have pk : C.pointToward u' k = (flagPoint C.data r).2 :=
    pointToward_eq_flagPoint (SerreGraph.src_rev _ e) hck
  have hik' : C.pointToward u' i ≠ C.pointToward u' k := fun h ↦ hi (h.trans pk)
  -- The branch matrices of `e` and of its reverse are singular, and multiply to `0`.
  have hτr : p.1.2 r.1 = 0 := by rw [serreGraph_rev_fst, hτ]
  have hdetr : (B r).det = 0 := by rw [hB, det_branchMatrix, hτr, neg_zero, zero_mul]
  have hBB : B e * B r = 0 := by
    rw [hB, branchMatrix_mul_branchMatrix_rev, hτ, zero_mul, zero_smul]
  -- The vector of `k` on `u'` is its vector on `u` under the branch matrix of the reverse.
  have hk' : C.markVector B m u' k = B r *ᵥ C.markVector B m u k := by
    have := C.markVector_eq_mulVec_of_crosses B m (e := r)
      (by rw [SerreGraph.src_rev]; exact hck)
    rwa [SerreGraph.src_rev, SerreGraph.tgt_rev] at this
  have hjk' : C.pointToward u' j ≠ C.pointToward u' k := fun h ↦ hj (h.trans pk)
  have hki : C.pointToward u k ≠ C.pointToward u i := fun h ↦ hk (h.trans pi)
  have hik : C.pointToward u i ≠ C.pointToward u k := fun h ↦ hk (h.symm.trans pi)
  have hli : C.pointToward u l ≠ C.pointToward u i := fun h ↦ hl (h.trans pi)
  have hil : C.pointToward u i ≠ C.pointToward u l := fun h ↦ hl (h.symm.trans pi)
  -- For three marks seen at distinct points of `u₀`, the cross ratio with the new mark is `∞`
  -- exactly when the vectors of the third mark and of the new mark on `u₀` are dependent.
  have hinf {v₀ u₀ : C.V} {z₀ : OnePoint ℂ} (hz₀ : z₀ ∉ C.marking.specialPoints v₀)
      (w₀ : Fin 2 → ℂ) {a b c : K ⊕ M} (hab : C.pointToward u₀ a ≠ C.pointToward u₀ b)
      (hac : C.pointToward u₀ a ≠ C.pointToward u₀ c)
      (hbc : C.pointToward u₀ b ≠ C.pointToward u₀ c) :
      C.reglueMoveCrossRatios hz₀ y Z p.1.1 p.1.2 p.2 w₀
          (⟨![a, b, c], (Fin.injective_three_iff.2 ⟨hab, hac, hbc⟩).of_comp⟩ :
            Fin 3 ↪ K ⊕ M).snocNone = ∞ ↔
        (of ![C.markVector B m u₀ c, C.transitionMatrix B u₀ v₀ *ᵥ w₀]).det = 0 := by
    have := C.reglueMoveCrossRatios_snocNone_eq_infty_iff hz₀ y Z p.1.1 p.1.2 p.2 w₀
      (t := ⟨![a, b, c], (Fin.injective_three_iff.2 ⟨hab, hac, hbc⟩).of_comp⟩)
      (by simpa only [Function.Embedding.coeFn_mk] using
        Fin.injective_three_iff.2 ⟨hab, hac, hbc⟩)
      (by simpa only [Function.Embedding.coeFn_mk, cons_val_zero, cons_val_one] using
        hp' u₀ a b hab)
    simpa only [Function.Embedding.coeFn_mk, cons_val_two, tail_cons, head_cons] using this
  -- With the new mark on `v`, the quadruple `(i, j, k, new)` has cross ratio `∞`: the vectors
  -- of `k` and of the new mark on `u'` are images under the singular matrix `B r`.
  have hT : C.transitionMatrix B u' v = B r * C.transitionMatrix B u v := by
    have := C.transitionMatrix_eq_mul_of_crosses B (SerreGraph.crosses_rev.2 he).crosses_src
    rwa [SerreGraph.src_rev, SerreGraph.tgt_rev] at this
  have h1 := (congrFun heq _).symm.trans ((hinf hz w hij hik' hjk').2
    (by rw [hk', hT, ← mulVec_mulVec, det_of_mulVec_mulVec, hdetr, zero_mul]))
  -- So with the new mark on `v'`, its vector on `u'` depends on that of `k`, which `B e` kills:
  -- its vector on `u` is `0`.
  have hn : C.transitionMatrix B u v' *ᵥ w' = 0 := by
    rw [C.transitionMatrix_eq_mul_of_crosses B he.crosses_src, ← mulVec_mulVec]
    exact mulVec_eq_zero_of_det_eq_zero ((hinf hz' w' hij hik' hjk').1 h1)
      (right_ne_zero_of_det_ne_zero (hp' u' i k hik'))
      (by rw [hk', mulVec_mulVec, hBB, zero_mulVec])
  -- Then every quadruple of three marks seen at distinct points of `u` and the new mark on `v'`
  -- has cross ratio `∞`. With the new mark on `v`, the quadruples `(k, i, l, new)` and
  -- `(l, i, k, new)` make its vector on `u` depend on those of `k` and of `l`.
  have hv' {a b c : K ⊕ M} (hab : C.pointToward u a ≠ C.pointToward u b)
      (hac : C.pointToward u a ≠ C.pointToward u c)
      (hbc : C.pointToward u b ≠ C.pointToward u c) :=
    (hinf hz' w' hab hac hbc).2 (by rw [hn]; simp [det_fin_two])
  have h2 := (hinf hz w hki hkl hil).1 ((congrFun heq _).trans (hv' hki hkl hil))
  have h3 := (hinf hz w hli hkl.symm hik).1 ((congrFun heq _).trans (hv' hli hkl.symm hik))
  exact hw (eq_zero_of_det_ne_zero_of_det_eq_zero (hp' u k l hkl) h3 h2)

include hy hZ in
/-- **Near `((0, 0), x₀)`, an extra point on either side of a staying node gives different cross
ratios.** Let `C` be stable, let every `Z e` be invertible, and let `y` be homogeneous coordinates
of the special points such that two special points of one component with dependent coordinates
are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. For `((σ, τ), x)` near `((0, 0), x₀)`, where
`x₀ j = y (inr (inr j))`: let the branch `e` lie on the path in the tree from `v` to `v'`, with
`τ e.1 = 0`, let `z` and `z'` be points of `v` and `v'` that are not special, and let `w` be
nonzero. Then the cross ratios of the regluing with the extra point at `w` on `v` differ from
those with the extra point at any `w'` on `v'`. The neighbourhood does not depend on `v`, `v'`,
`e`, `z`, `z'`, `w` or `w'`. -/
theorem eventually_reglueMoveCrossRatios_ne_of_crosses_of_ne_zero [Fintype K] [Fintype M]
    (hC : C.IsStable) (hZdet : ∀ e, (Z e).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ {v v' : C.V} {e : (serreGraph C.data).E}, (serreGraph C.data).Crosses v v' e →
        p.1.2 e.1 = 0 → ∀ {z z' : OnePoint ℂ} (hz : z ∉ C.marking.specialPoints v)
        (hz' : z' ∉ C.marking.specialPoints v') {w : Fin 2 → ℂ} (w' : Fin 2 → ℂ), w ≠ 0 →
        C.reglueMoveCrossRatios hz y Z p.1.1 p.1.2 p.2 w ≠
          C.reglueMoveCrossRatios hz' y Z p.1.1 p.1.2 p.2 w' := by
  filter_upwards [C.eventually_reglueMoveCrossRatios_ne_of_crosses y hy hZ hC] with p hp v v' e
    he hτ z z' hz hz' w w' hw
  set B := C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2 with hB
  -- It is enough to find a branch `f` crossed from `v` to `v'` whose node stays, and on whose
  -- source the vector of the new mark is nonzero. Walk from `v` to the source of `e`: either the
  -- vector stays nonzero up to there, or it vanishes first beyond a branch on the way, whose
  -- branch matrix is then singular, so that its node stays.
  suffices h : C.transitionMatrix B ((serreGraph C.data).src e) v *ᵥ w ≠ 0 ∨
      ∃ f, (serreGraph C.data).Crosses v v' f ∧ p.1.2 f.1 = 0 ∧
        C.transitionMatrix B ((serreGraph C.data).src f) v *ᵥ w ≠ 0 by
    obtain h | ⟨f, hf, hτf, hwf⟩ := h
    · exact hp he hτ hz hz' w' h
    · exact hp hf hτf hz hz' w' hwf
  refine SerreGraph.crosses_induction
    (motive := fun x ↦ C.transitionMatrix B x v *ᵥ w ≠ 0 ∨
      ∃ f, (serreGraph C.data).Crosses v v' f ∧ p.1.2 f.1 = 0 ∧
        C.transitionMatrix B ((serreGraph C.data).src f) v *ᵥ w ≠ 0)
    he.isBetween_src.symm.nonempty_path_right (.inl (by rwa [transitionMatrix_self, one_mulVec]))
    fun g hg ih ↦ ih.elim (fun hn ↦ ?_) .inr
  rw [C.transitionMatrix_eq_mul_of_crosses B hg.crosses_src, ← mulVec_mulVec]
  by_cases h0 : B g *ᵥ (C.transitionMatrix B ((serreGraph C.data).tgt g) v *ᵥ w) = 0
  · -- The branch matrix of `g` kills a nonzero vector, so the node of `g` stays.
    refine .inr ⟨(serreGraph C.data).rev g, he.isBetween_src.crosses_of_crosses_left
      (SerreGraph.crosses_rev.2 hg), ?_, by rwa [SerreGraph.src_rev]⟩
    have hdet : (B g).det = 0 := by_contra fun hd ↦ hn (eq_zero_of_mulVec_eq_zero hd h0)
    rw [hB, det_branchMatrix] at hdet
    simpa [hZdet, serreGraph_rev_fst] using hdet
  · exact .inl h0

end TreeCurve

end SymplecticGeometry.StableCurve

end
