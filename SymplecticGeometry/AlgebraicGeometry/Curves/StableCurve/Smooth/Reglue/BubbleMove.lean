/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.AcrossNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.BubbleCrossRatios
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Independent
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.Data.Fin.Tuple.Injective
import SymplecticGeometry.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.FinTwo

/-!
# The extra point at a staying node and at a plumbed point not at a staying node

Let `C` be a stable tree of spheres with invertible matrices `Z e` of Möbius coordinates at the
branches of its nodes, and `y` homogeneous coordinates of its special points such that two special
points of one component with dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`.
Assume that the closed discs of radius `2` in the coordinates `Z e` are pairwise disjoint on each
component and miss its marks, as in `TreeCurve.eventually_neckDiscs_reglue`. Write
`x₀ j = y (inr (inr j))`, `B` for the branch matrices of the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, and `T` for their transition matrices.

This file shows that, for parameters `((σ, τ), x)` near `((0, 0), x₀)`, the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the regluing with the extra point at a node `e.1` that
stays differ from the cross ratios `TreeCurve.reglueMoveCrossRatios` of the regluing with the extra
point at a point `w'` of the plumbed domain of a component `v'` that is at no node that stays
(`TreeCurve.eventually_reglueBubbleCrossRatios_ne_reglueMoveCrossRatios`).

Let `e` go from `u` to `u'`, and take marks `i`, `j` beyond `e` and `k`, `l` beyond its reverse
`r`, with distinct projections (`TreeCurve.exists_crosses_pointToward_ne`). With the extra point at
the node, the quadruples `(i, j, k, new)` and `(k, l, i, new)` have cross ratio `∞`
(`TreeCurve.reglueBubbleCrossRatios_snocNone_eq_infty`, for `e` and for `r`). With the extra point
at `w'` on `v'`, this says that `T u' v' *ᵥ w'` depends on the vector of `k` on `u'`, and
`T u v' *ᵥ w'` on that of `i` on `u` (`TreeCurve.reglueMoveCrossRatios_snocNone_eq_infty_iff`).
The node stays, so these vectors are nonzero multiples of the moved flag points
`Z r *ᵥ ![σ r, 1]` and `Z e *ᵥ ![σ e, 1]`
(`TreeCurve.exists_branchMatrix_shift_mulVec_eq_smul_of_eq_zero`). But the path from `v'` does
not cross both `e` from `u` and `r` from `u'` (`TauCeti.SerreGraph.Crosses.not_crosses_rev_left`),
and near `((0, 0), x₀)` the discs of radius `1` fit the necks
(`TreeCurve.eventually_neckDiscs_reglue`), so one of the two dependences is ruled out by
`TreeCurve.det_mulVec_transitionMatrix_mulVec_ne_zero_of_not_crosses`.

The choice of the marks and the independence of their vectors near `((0, 0), x₀)` follow the
proof of `TreeCurve.eventually_reglueMoveCrossRatios_ne_of_crosses`.

## Main result

* `TreeCurve.eventually_reglueBubbleCrossRatios_ne_reglueMoveCrossRatios`:
  near `((0, 0), x₀)`, the cross ratios with the extra point at a staying node differ from those
  with the extra point at a plumbed point that is at no node that stays.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open Filter Topology Matrix TauCeti NodalGluing OnePoint

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {K M : Type*} (C : TreeCurve (K ⊕ M))
  {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  (y : C.Flag × Bool ⊕ (K ⊕ M) → Fin 2 → ℂ)
  (hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q)
  (hZ : ∀ e : (serreGraph C.data).E, y (.inl e) = Z e *ᵥ ![0, 1])

include hy hZ in
/-- **Near `((0, 0), x₀)`, the extra point at a staying node and at a plumbed point at no staying
node give different cross ratios.** Let `C` be stable, let every `Z e` be invertible, and let `y`
be homogeneous coordinates of the special points such that two special points of one component
with dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Let the closed discs of
radius `2` in the coordinates `Z e` be pairwise disjoint on each component and miss its marks.
For `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`: let `e` be a branch whose
node stays (`τ e.1 = 0`), let `z'` be a point of a component `v'` that is not special, and let
`w'` be a point of the plumbed domain of `v'` that is at no node that stays. Then the cross ratios
of the regluing with the extra point at the node `e.1` differ from those with the extra point at
`w'` on `v'`. The neighbourhood does not depend on `e`, `v'`, `z'` or `w'`. -/
theorem eventually_reglueBubbleCrossRatios_ne_reglueMoveCrossRatios [Fintype K] [Fintype M]
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hdisc : ∀ e e' : (serreGraph C.data).E, e ≠ e' →
      (C.marking.specialPoint (.inl e)).1 = (C.marking.specialPoint (.inl e')).1 →
        ∀ u u' : ℂ, ‖u‖ ≤ 2 → ‖u'‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], Z e' *ᵥ ![u', 1]]).det ≠ 0)
    (hmark : ∀ (e : (serreGraph C.data).E) (k : K ⊕ M),
      (C.marking.specialPoint (.inr k)).1 = (C.marking.specialPoint (.inl e)).1 →
        ∀ u : ℂ, ‖u‖ ≤ 2 → (of ![Z e *ᵥ ![u, 1], y (.inr k)]).det ≠ 0) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ e : (serreGraph C.data).E, p.1.2 e.1 = 0 → ∀ {v' : C.V} {z' : OnePoint ℂ}
        (hz' : z' ∉ C.marking.specialPoints v') {w' : Fin 2 → ℂ},
        w' ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v' → ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v' w' →
        C.reglueBubbleCrossRatios e.1 y Z p.1.1 p.1.2 p.2 ≠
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
  filter_upwards [C.tendsto_prodMap_reglueMarks y hA,
    C.eventually_neckDiscs_reglue hdet y hdisc hmark] with p hp hN e hτ v' z' hz' w' hw' hn' heq
  set B := C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2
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
  have hjk' : C.pointToward u' j ≠ C.pointToward u' k := fun h ↦ hj (h.trans pk)
  have hki : C.pointToward u k ≠ C.pointToward u i := fun h ↦ hk (h.trans pi)
  have hli : C.pointToward u l ≠ C.pointToward u i := fun h ↦ hl (h.trans pi)
  have hτr : p.1.2 r.1 = 0 := by rw [serreGraph_rev_fst, hτ]
  -- For three marks seen at distinct points of `u₀`, the cross ratio with the extra point at the
  -- node is `∞` when the third mark lies beyond the branch `d` of that node from `u₀`, and the
  -- cross ratio with the extra point at `w'` is `∞` exactly when the vector of the third mark on
  -- `u₀` and `T u₀ v' *ᵥ w'` are dependent. So the latter vectors are dependent.
  have hdep {d : (serreGraph C.data).E} (hd : d.1 = e.1) {a b c : K ⊕ M}
      (hab : C.pointToward ((serreGraph C.data).tgt d) a ≠
        C.pointToward ((serreGraph C.data).tgt d) b)
      (hac : C.pointToward ((serreGraph C.data).tgt d) a ≠
        C.pointToward ((serreGraph C.data).tgt d) c)
      (hbc : C.pointToward ((serreGraph C.data).tgt d) b ≠
        C.pointToward ((serreGraph C.data).tgt d) c)
      (hc : (serreGraph C.data).Crosses ((serreGraph C.data).tgt d) (C.marking.point c).1
        ((serreGraph C.data).rev d)) :
      (of ![C.markVector B m ((serreGraph C.data).tgt d) c,
        C.transitionMatrix B ((serreGraph C.data).tgt d) v' *ᵥ w']).det = 0 := by
    have hinj : Function.Injective fun l ↦
        C.pointToward ((serreGraph C.data).tgt d) (![a, b, c] l) :=
      Fin.injective_three_iff.2 ⟨hab, hac, hbc⟩
    set t : Fin 3 ↪ K ⊕ M := ⟨![a, b, c], hinj.of_comp⟩
    have ht : Function.Injective fun l ↦ C.pointToward ((serreGraph C.data).tgt d) (t l) := by
      simpa only [t, Function.Embedding.coeFn_mk] using hinj
    have h01 := hp' _ a b hab
    have hiff := C.reglueMoveCrossRatios_snocNone_eq_infty_iff hz' y Z p.1.1 p.1.2 p.2 w' ht
      (by simpa only [t, Function.Embedding.coeFn_mk, cons_val_zero, cons_val_one] using h01)
    have hτd : p.1.2 d.1 = 0 := by rw [hd]; exact hτ
    have hinf := C.reglueBubbleCrossRatios_snocNone_eq_infty (e := d) y Z p.1.1 hτd p.2 ht
      (by simpa only [t, Function.Embedding.coeFn_mk, cons_val_two, tail_cons, head_cons] using hc)
    rw [hd, congrFun heq, hiff] at hinf
    simpa only [t, Function.Embedding.coeFn_mk, cons_val_two, tail_cons, head_cons] using hinf
  -- A nonzero vector in the image of the branch matrix of a branch whose node stays is a nonzero
  -- multiple of its moved flag point, so a vector `n` that depends on it depends on that point.
  have hflag {d : (serreGraph C.data).E} (hd : p.1.2 d.1 = 0) {a n : Fin 2 → ℂ}
      (ha : B d *ᵥ a ≠ 0) (hda : (of ![B d *ᵥ a, n]).det = 0) :
      (of ![Z d *ᵥ ![p.1.1 d, 1], n]).det = 0 := by
    obtain ⟨c, hc⟩ := C.exists_branchMatrix_shift_mulVec_eq_smul_of_eq_zero Z p.1.1 hd a
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact ha (by rw [hc, zero_smul])
    rw [hc, ← one_smul ℂ n, det_of_smul_smul, mul_one] at hda
    simpa only [one_smul] using (mul_eq_zero.1 hda).resolve_left hc0
  by_cases he : (serreGraph C.data).Crosses u v' e
  · -- The path from `u'` to `v'` does not cross `r`, but `T u' v' *ᵥ w'` depends on the vector
    -- of `k` on `u'`, a nonzero multiple of the moved flag point of `r`.
    have h1 := hdep (d := e) rfl hij hik' hjk' hck
    have hk' : C.markVector B m u' k = B r *ᵥ C.markVector B m u k := by
      have := C.markVector_eq_mulVec_of_crosses B m (e := r)
        (by rw [SerreGraph.src_rev]; exact hck)
      rwa [SerreGraph.src_rev, SerreGraph.tgt_rev] at this
    rw [hk'] at h1
    refine C.det_mulVec_transitionMatrix_mulVec_ne_zero_of_not_crosses hN (e := r)
      (Sum.elim_inl _ _ _)
      hτr (SerreGraph.src_rev _ e) he.not_crosses_rev_left hw' hn' (hflag hτr ?_ h1)
    intro h0
    exact right_ne_zero_of_det_ne_zero (hp' u' i k hik') (hk'.trans h0)
  · -- The path from `u` to `v'` does not cross `e`, but `T u v' *ᵥ w'` depends on the vector of
    -- `i` on `u`, a nonzero multiple of the moved flag point of `e`.
    have h2 := hdep (d := r) (serreGraph_rev_fst e) (a := k) (b := l) (c := i)
      (by rwa [SerreGraph.tgt_rev]) (by rwa [SerreGraph.tgt_rev])
      (by rwa [SerreGraph.tgt_rev]) (by rwa [SerreGraph.tgt_rev, SerreGraph.rev_rev])
    rw [SerreGraph.tgt_rev] at h2
    have hi' : C.markVector B m u i = B e *ᵥ C.markVector B m u' i :=
      C.markVector_eq_mulVec_of_crosses B m hci
    rw [hi'] at h2
    refine C.det_mulVec_transitionMatrix_mulVec_ne_zero_of_not_crosses hN (e := e)
      (Sum.elim_inl _ _ _)
      hτ rfl he hw' hn' (hflag hτ ?_ h2)
    intro h0
    exact left_ne_zero_of_det_ne_zero (hp' u i k (Ne.symm hki)) (hi'.trans h0)

end TreeCurve

end SymplecticGeometry.StableCurve

end
