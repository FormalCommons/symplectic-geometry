/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Neck
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.AcrossNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.BubbleCrossRatios
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Independent
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.ModuliSet
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Separated
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.StayingNode
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.StableTree
import SymplecticGeometry.Analysis.Normed.Group.Pi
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
component and miss its marks (`TreeCurve.RadiusTwoDiscs`). Write
`x₀ j = y (inr (inr j))`, `B` for the branch matrices of the moved coordinate matrices
`Z e * !![1, σ e; 0, 1]` and the gluing parameters `τ`, and `T` for their transition matrices.

This file shows that, for parameters `((σ, τ), x)` near `((0, 0), x₀)`, the cross ratios
`TreeCurve.reglueBubbleCrossRatios` of the regluing with the extra point at a node `e.1` that
stays differ from the cross ratios `TreeCurve.reglueMoveCrossRatios` of the regluing with the extra
point at a point `w'` of the plumbed domain of a component `v'` that is at no node that stays
(`TreeCurve.eventually_reglueBubbleCrossRatios_ne_reglueMoveCrossRatios`).

Let `e` go from `u` to `u'`, and take marks `i`, `j` beyond `e` and `k`, `l` beyond its reverse
`r`, with distinct projections (`TreeCurve.exists_crosses_crosses_rev_pointToward_ne`). With the
extra point at the node, the quadruples `(i, j, k, new)` and `(k, l, i, new)` have cross ratio `∞`
(`TreeCurve.reglueBubbleCrossRatios_snocNone_eq_infty`, for `e` and for `r`). With the extra point
at `w'` on `v'`, this says that `T u' v' *ᵥ w'` depends on the vector of `k` on `u'`, and
`T u v' *ᵥ w'` on that of `i` on `u`
(`TreeCurve.reglueMoveCrossRatios_snocNone_eq_infty_iff_of_ne`).
The node stays, so these vectors are nonzero multiples of the moved flag points
`Z r *ᵥ ![σ r, 1]` and `Z e *ᵥ ![σ e, 1]`
(`TreeCurve.exists_branchMatrix_shift_mulVec_eq_smul_of_eq_zero`). But the path from `v'` does
not cross both `e` from `u` and `r` from `u'` (`TauCeti.SerreGraph.Crosses.not_crosses_rev_left`),
and near `((0, 0), x₀)` the discs of radius `1` fit the necks
(`TreeCurve.eventually_neckDiscs_reglue`), so one of the two dependences is ruled out by
`TreeCurve.det_mulVec_transitionMatrix_mulVec_ne_zero_of_not_crosses`.

The independence of the vectors of the marks near `((0, 0), x₀)` follows the proof of
`TreeCurve.eventually_reglueMoveCrossRatios_ne_of_crosses`.

It follows that the regluing with an extra point `TreeCurve.reglueMove` at a nonzero point at the
moved flag point of a branch whose node stays differs from the one at a nonzero point of a plumbed
domain at no node that stays (`TreeCurve.eventually_reglueMove_ne_of_isAtStayingNode`). The first
is given by `TreeCurve.reglueBubbleCrossRatios`, which lie in `moduliSet`. If the second point is
in the thick domain, it is given by `TreeCurve.reglueMoveCrossRatios`, which lie in `moduliSet`
there. Otherwise the plumbing relates it to a thick point across a glued node, at no node that
stays and with the same regluing
(`TreeCurve.eventually_exists_regluePlumbingRel_of_notMem_reglueThickDomain`,
`TreeCurve.eventually_reglueMove_eq_of_regluePlumbingRel`); the radius-`2` condition gives the
separated branch coordinates that these need (`TreeCurve.RadiusTwoDiscs.branchCoordsSeparated`).

## Main results

* `TreeCurve.eventually_reglueBubbleCrossRatios_ne_reglueMoveCrossRatios`:
  near `((0, 0), x₀)`, the cross ratios with the extra point at a staying node differ from those
  with the extra point at a plumbed point that is at no node that stays.
* `TreeCurve.eventually_reglueMove_ne_of_isAtStayingNode`: near `((0, 0), x₀)`, the regluing with
  an extra point at a staying node differs from the one at a plumbed point at no staying node.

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
radius `2` in the coordinates `Z e` be pairwise disjoint on each component and miss its marks
(`TreeCurve.RadiusTwoDiscs`).
For `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`: let `e` be a branch whose
node stays (`τ e.1 = 0`), let `z'` be a point of a component `v'` that is not special, and let
`w'` be a point of the plumbed domain of `v'` that is at no node that stays. Then the cross ratios
of the regluing with the extra point at the node `e.1` differ from those with the extra point at
`w'` on `v'`. The neighbourhood does not depend on `e`, `v'`, `z'` or `w'`. -/
theorem eventually_reglueBubbleCrossRatios_ne_reglueMoveCrossRatios [Fintype K] [Fintype M]
    (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hD : C.RadiusTwoDiscs Z y) :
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
    C.eventually_neckDiscs_reglue hdet y hD] with p hp hN e hτ v' z' hz' w' hw' hn' heq
  set B := C.branchMatrix (fun e ↦ Z e * !![1, p.1.1 e; 0, 1]) p.1.2
  set m := C.reglueMarks y p.2
  set u := (serreGraph C.data).src e
  set u' := (serreGraph C.data).tgt e
  set r := (serreGraph C.data).rev e
  have hp' : ∀ u i j, C.pointToward u i ≠ C.pointToward u j →
      (of ![C.markVector B m u i, C.markVector B m u j]).det ≠ 0 := hp
  -- Marks `i`, `j` beyond `e` and `k`, `l` beyond its reverse.
  obtain ⟨i, j, k, l, hci, -, hck, -, hij, hik', hjk', hkl, hki, hli⟩ :=
    exists_crosses_crosses_rev_pointToward_ne hC e
  have hτr : p.1.2 r.1 = 0 := by rw [serreGraph_rev_fst, hτ]
  -- For three marks seen at distinct points of the target of a branch `d` over the node, the third
  -- one beyond the reverse of `d`, the cross ratio with the extra point at the node is `∞`. So,
  -- with the extra point at `w'`, the vector of the third mark there and `T (tgt d) v' *ᵥ w'` are
  -- dependent.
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
    have hτd : p.1.2 d.1 = 0 := by rw [hd]; exact hτ
    have hinf := C.reglueBubbleCrossRatios_snocNone_eq_infty (e := d) y Z p.1.1 hτd p.2
      (t := ⟨![a, b, c], (Fin.injective_three_iff.2 ⟨hab, hac, hbc⟩).of_comp⟩)
      (by simpa only [Function.Embedding.coeFn_mk] using Fin.injective_three_iff.2 ⟨hab, hac, hbc⟩)
      (by simpa only [Function.Embedding.coeFn_mk, cons_val_two, tail_cons, head_cons] using hc)
    rw [hd, congrFun heq] at hinf
    exact (C.reglueMoveCrossRatios_snocNone_eq_infty_iff_of_ne hz' y Z p.1.1 p.1.2 p.2 w' hab hac
      hbc (hp' _ a b hab)).1 hinf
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

include hy hZ in
/-- **Near `((0, 0), x₀)`, the regluing with an extra point at a staying node differs from the one
at a plumbed point at no staying node.** Let `C` be stable, let every `Z e` be invertible, and let
`y` be homogeneous coordinates of the special points of `C` such that two special points of one
component with dependent coordinates are equal, with `y (inl e) = Z e *ᵥ ![0, 1]`. Let the closed
discs of radius `2` in the coordinates `Z e` be pairwise disjoint on each component and miss its
marks (`TreeCurve.RadiusTwoDiscs`).
For `((σ, τ), x)` near `((0, 0), x₀)`, where `x₀ j = y (inr (inr j))`: let `e` be a branch on a
component `v` whose node stays (`τ e.1 = 0`), let `w ≠ 0` be proportional to the moved flag point
`Z e *ᵥ ![σ e, 1]`, and let `w' ≠ 0` be a point of the plumbed domain of a component `v'` that is
at no node that stays. Then the regluing with the extra point at `w` on `v` differs from the one at
`w'` on `v'`. The neighbourhood does not depend on `e`, `w`, `v'` or `w'`. -/
theorem eventually_reglueMove_ne_of_isAtStayingNode [DecidableEq K] [DecidableEq M] [Fintype K]
    [Fintype M] (hC : C.IsStable) (hdet : ∀ e, (Z e).det ≠ 0)
    (hyC : ∀ p, OnePoint.ofHomogeneous (y p) = (C.marking.specialPoint p).2)
    (hD : C.RadiusTwoDiscs Z y) :
    ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)), fun j ↦ y (.inr (.inr j))),
      ∀ (v : C.V) (e : (serreGraph C.data).E), (flagPoint C.data e).1 = v → p.1.2 e.1 = 0 →
      ∀ w : Fin 2 → ℂ, w ≠ 0 → (of ![Z e *ᵥ ![p.1.1 e, 1], w]).det = 0 →
      ∀ (v' : C.V) (w' : Fin 2 → ℂ), w' ≠ 0 → w' ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v' →
      ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v' w' →
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w ≠ C.reglueMove hC y Z p.1.1 p.1.2 p.2 v' w' := by
  have hsep := hD.branchCoordsSeparated
  have hτ : ∀ᶠ p in 𝓝 ((0 : ((serreGraph C.data).E → ℂ) × (C.Flag → ℂ)),
      fun j ↦ y (.inr (.inr j))), ∀ f, ‖p.1.2 f‖ < 1 :=
    (continuous_fst.snd.tendsto' _ (0 : C.Flag → ℂ) rfl).eventually
      (Pi.eventually_forall_norm_lt one_pos)
  filter_upwards [hτ, C.eventually_reglueMove_eq_mkD_of_branch y hy hZ hC,
    C.eventually_reglueBubbleCrossRatios_mem_moduliSet y hy hZ hC hdet,
    C.eventually_forall_reglueMoveCrossRatios_mem_moduliSet y hy hZ hC hdet hyC,
    C.eventually_reglueBubbleCrossRatios_ne_reglueMoveCrossRatios y hy hZ hC hdet hD,
    C.eventually_reglueMove_eq_of_regluePlumbingRel y hy hZ hC hdet hyC hsep,
    (continuous_fst.tendsto _).eventually
      (C.eventually_exists_regluePlumbingRel_of_notMem_reglueThickDomain hdet hsep)]
    with p hτ hb hbm hm hne hrel hex v e he hτe w hw hd v' w' hw' hwP hn
  -- The cross ratios at the staying node are the regluing at `w`.
  have hL : (C.reglueMove hC y Z p.1.1 p.1.2 p.2 v w : (Fin 4 ↪ Option (K ⊕ M)) → OnePoint ℂ) =
      C.reglueBubbleCrossRatios e.1 y Z p.1.1 p.1.2 p.2 := by
    rw [hb v e he hτe w hw hd, Subtype.coe_mkD_of_pos (hbm e.1)]
  -- The point `w'` may be replaced by a nonzero point of the plumbed and thick domains at no
  -- staying node, with the same regluing.
  obtain ⟨v'', w'', hw'', hwT'', hn'', heq⟩ : ∃ (v'' : C.V) (w'' : Fin 2 → ℂ), w'' ≠ 0 ∧
      w'' ∈ C.reglueThickDomain Z p.1.1 p.1.2 v'' ∧ ¬ C.IsAtStayingNode Z p.1.1 p.1.2 v'' w'' ∧
      C.reglueMove hC y Z p.1.1 p.1.2 p.2 v' w' =
        C.reglueMove hC y Z p.1.1 p.1.2 p.2 v'' w'' := by
    by_cases hwT : w' ∈ C.reglueThickDomain Z p.1.1 p.1.2 v'
    · exact ⟨v', w', hw', hwT, hn, rfl⟩
    obtain ⟨f, w'', hf, -, hr, hw'', -, hn'', hwT''⟩ := hex v' w' hwP hwT
    exact ⟨_, w'', hw'', hwT'', hn'', hrel v' _ f hf rfl w' w'' hr⟩
  have hwP'' : w'' ∈ C.regluePlumbedDomain Z p.1.1 p.1.2 v'' :=
    C.mem_regluePlumbedDomain_of_mem_reglueThickDomain_of_ne_zero hτ (fun f _ _ ↦ hdet f) hwT''
      hw''
  obtain ⟨z, hz⟩ := (C.marking.finite_specialPoints v'').infinite_compl.nonempty
  intro h
  refine hne e hτe hz hwP'' hn'' ?_
  rw [← hL, h, heq, C.coe_reglueMove_of_mem hC hz hn'' (hm v'' w'' hw'' hwT'' hn'' z hz)]

end TreeCurve

end SymplecticGeometry.StableCurve

end
