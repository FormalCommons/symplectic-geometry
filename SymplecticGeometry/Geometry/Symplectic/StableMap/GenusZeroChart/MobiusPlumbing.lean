/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.MobiusMatrix
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic

/-!
# The plumbing relation and the nodes that stay of the genus-zero chart, in tree coordinates

Let `ζ : (genusZeroChart r).BranchCoordinates b₀` be Möbius coordinates at the branches of the
nodes of `genusZeroTree b₀`, and `Z e = genusZeroMobiusMatrix ζ e` their matrices, so that the
point with coordinate `u` at the branch `e` is `ofHomogeneous (Z e *ᵥ ![u, 1])` on the component
of `e` (`StableCurve.genusZeroChart_pt_eq`). This file reads two of the sets of
`StableMap/GluingChart.lean` in the homogeneous coordinates of `Smooth/Reglue/`, on points
`⟨v, ofHomogeneous w⟩` of the normalization with `w ≠ 0`:

* the plumbing relation `ζ.PlumbingRel σ τ` relates two such points exactly when, at some branch
  `e` from the first component to the second, `TreeCurve.RegluePlumbingRel` relates their
  coordinates (`StableCurve.genusZeroChart_plumbingRel_mk_ofHomogeneous_iff`). The other branch
  `(e.1, !e.2)` of the node of `e` that `ζ.PlumbingRel` uses is the reverse half-edge
  `(serreGraph _).rev e`;
* a point is one of the nodes that stay, `ζ.remainingNodes σ τ`, exactly when its coordinates
  satisfy `TreeCurve.IsAtStayingNode`
  (`StableCurve.genusZeroChart_mk_ofHomogeneous_mem_remainingNodes_iff`).

Both sets of `Smooth/Reglue/` take the matrices `Z` unmoved and apply the node positions `σ`
themselves, through the moved matrices `Z e * !![1, σ e; 0, 1]` of `TreeCurve.branchCoord`. The
step that links the two readings is `TreeCurve.ofHomogeneous_eq_ofHomogeneous_mulVec_iff`
(`Smooth/Plumbing/Branch.lean`): where
`Z e` is invertible, a nonzero vector `w` gives the point `σ e + u` of the coordinate of `e`
exactly when its affine coordinate `TreeCurve.branchAffineCoord` at `e` is defined and equal to
`u`.

## Main results

* `SymplecticGeometry.StableCurve.genusZeroChart_plumbingRel_mk_ofHomogeneous_iff`: the plumbing
  relation of `ζ` is `TreeCurve.RegluePlumbingRel` in the matrices `genusZeroMobiusMatrix ζ`.
* `SymplecticGeometry.StableCurve.genusZeroChart_mk_ofHomogeneous_mem_remainingNodes_iff`: the
  nodes that stay are the points with `TreeCurve.IsAtStayingNode`;
  `StableCurve.mem_remainingNodes_iff_isAtStayingNode` is the same for any point `z` and any
  `w ≠ 0` with `ofHomogeneous w = z.2`.
* `SymplecticGeometry.StableCurve.genusZeroChart_pt_add_eq_mk_ofHomogeneous_iff`: the point with
  coordinate `σ e + u` at a branch, read through the affine coordinate at the branch.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous)

namespace SymplecticGeometry

namespace StableCurve

variable {r : ℕ} [Fact (1 ≤ r)] {b₀ : (genusZeroChart r).B}
  (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- The point with coordinate `u` at the branch `e` is the point `y` of the component `v` exactly
when `v` is the component of `e` and `y = ofHomogeneous (Z e *ᵥ ![u, 1])`, where
`Z e = genusZeroMobiusMatrix ζ e`. -/
theorem genusZeroChart_pt_eq_mk_iff (e : (genusZeroTree b₀).Flag × Bool) (u : ℂ)
    (v : (genusZeroTree b₀).V) (y : OnePoint ℂ) :
    ζ.pt e u = ⟨v, y⟩ ↔ (serreGraph (genusZeroTree b₀).data).src e = v ∧
      ofHomogeneous ((genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![u, 1]) = y := by
  rw [genusZeroChart_pt_eq]
  -- `exact`, not `rw`: the components of `(genusZeroChart r).fibre b₀` are those of
  -- `genusZeroTree b₀` only up to unfolding, which `rw` does not do inside types.
  exact Sigma.mk.inj_iff.trans (and_congr (by rw [serreGraph_src]; exact Iff.rfl) heq_iff_eq)

/-- The point with coordinate `σ e + u` at the branch `e` is the point of the nonzero vector `w`
on the component `v` exactly when `v` is the source of `e` and, in the matrices
`Z = genusZeroMobiusMatrix ζ`, the affine coordinate of `w` at `e`
(`TreeCurve.branchAffineCoord`) is defined and equal to `u`. -/
theorem genusZeroChart_pt_add_eq_mk_ofHomogeneous_iff (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (e : (genusZeroTree b₀).Flag × Bool) (u : ℂ) (v : (genusZeroTree b₀).V) {w : Fin 2 → ℂ}
    (hw : w ≠ 0) :
    ζ.pt e (σ e + u) = ⟨v, ofHomogeneous w⟩ ↔ (serreGraph (genusZeroTree b₀).data).src e = v ∧
      (genusZeroTree b₀).branchCoord
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ e w 1 ≠ 0 ∧
      (genusZeroTree b₀).branchAffineCoord
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ e w = u := by
  rw [genusZeroChart_pt_eq_mk_iff, eq_comm (b := ofHomogeneous w)]
  exact and_congr_right' (TreeCurve.ofHomogeneous_eq_ofHomogeneous_mulVec_iff (genusZeroTree b₀)
    (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ e
    (genusZeroMobiusMatrix ζ e).det_ne_zero hw u)

/-- **The plumbing relation in tree coordinates.** In the matrices `Z = genusZeroMobiusMatrix ζ`,
the plumbing relation `ζ.PlumbingRel σ τ` relates the points of nonzero vectors `w` on the
component `v` and `w'` on the component `v'` exactly when, at some branch `e` from `v` to `v'`
(whose reverse `(serreGraph _).rev e` starts at `v'`), `TreeCurve.RegluePlumbingRel` relates
`w` and `w'`. -/
theorem genusZeroChart_plumbingRel_mk_ofHomogeneous_iff (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) {v v' : (genusZeroTree b₀).V} {w w' : Fin 2 → ℂ}
    (hw : w ≠ 0) (hw' : w' ≠ 0) :
    ζ.PlumbingRel σ τ ⟨v, ofHomogeneous w⟩ ⟨v', ofHomogeneous w'⟩ ↔
      ∃ e : (serreGraph (genusZeroTree b₀).data).E,
        (serreGraph (genusZeroTree b₀).data).src e = v ∧
        (serreGraph (genusZeroTree b₀).data).src ((serreGraph (genusZeroTree b₀).data).rev e) =
          v' ∧
        (genusZeroTree b₀).RegluePlumbingRel
          (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ e w w' := by
  refine (ζ.plumbingRel_def σ τ _ _).trans ?_
  refine exists_congr fun (e : (serreGraph (genusZeroTree b₀).data).E) ↦ ?_
  -- The far point of `ζ.PlumbingRel` sits at `(e.1, !e.2)`, which is the reverse half-edge
  -- `(serreGraph _).rev e` by `serreGraph_rev`; `rw` cannot apply it, since the flags of
  -- `(genusZeroChart r).fibre b₀` are those of `genusZeroTree b₀` only up to unfolding, so the
  -- point lemma is used at `(serreGraph _).rev e` and matched by `exact`.
  have hpt (u : ℂ) := genusZeroChart_pt_add_eq_mk_ofHomogeneous_iff ζ σ e u v hw
  have hpt' (u' : ℂ) := genusZeroChart_pt_add_eq_mk_ofHomogeneous_iff ζ σ
    ((serreGraph (genusZeroTree b₀).data).rev e) u' v' hw'
  constructor
  · rintro ⟨u, u', hu, hu', huu', h0, hz, hz'⟩
    obtain ⟨hv, h1, rfl⟩ := (hpt u).1 hz.symm
    obtain ⟨hv', h1', rfl⟩ := (hpt' u').1 hz'.symm
    exact ⟨hv, hv', (genusZeroTree b₀).regluePlumbingRel_iff.2 ⟨h1, h1', hu, hu', huu', h0⟩⟩
  · rintro ⟨hv, hv', hr⟩
    obtain ⟨h1, h1', hu, hu', huu', h0⟩ := (genusZeroTree b₀).regluePlumbingRel_iff.1 hr
    exact ⟨_, _, hu, hu', huu', h0, ((hpt _).2 ⟨hv, h1, rfl⟩).symm,
      ((hpt' _).2 ⟨hv', h1', rfl⟩).symm⟩

/-- **The nodes that stay, in tree coordinates.** In the matrices `Z = genusZeroMobiusMatrix ζ`,
the point of a nonzero vector `w` on the component `v` is one of the nodes that stay,
`ζ.remainingNodes σ τ`, exactly when `TreeCurve.IsAtStayingNode` holds of `w`: at some branch `e`
on `v` whose node is not glued, `w` is proportional to `Z e *ᵥ ![σ e, 1]`. -/
theorem genusZeroChart_mk_ofHomogeneous_mem_remainingNodes_iff
    (σ : (genusZeroTree b₀).Flag × Bool → ℂ) (τ : (genusZeroTree b₀).Flag → ℂ)
    {v : (genusZeroTree b₀).V} {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    (⟨v, ofHomogeneous w⟩ : Σ i, ((genusZeroChart r).fibre b₀).X i) ∈ ζ.remainingNodes σ τ ↔
      (genusZeroTree b₀).IsAtStayingNode
        (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ v w := by
  refine ζ.mem_remainingNodes_iff.trans ?_
  rw [TreeCurve.isAtStayingNode_def]
  refine exists_congr fun (e : (serreGraph (genusZeroTree b₀).data).E) ↦ ?_
  have hpt := genusZeroChart_pt_eq_mk_iff ζ e (σ e) v (ofHomogeneous w)
  have hdet := OnePoint.ofHomogeneous_eq_ofHomogeneous_iff
    (genusZeroMobiusMatrix_mulVec_ne_zero ζ e (σ e)) hw
  -- `exact` matches the source `(serreGraph _).src e` of `hpt` with the component
  -- `(flagPoint _ e).1` of `IsAtStayingNode`, which `serreGraph_src` equates by `rfl`; as above,
  -- `rw` cannot rewrite it here.
  exact ⟨fun ⟨hτ, hz⟩ ↦ ⟨(hpt.1 hz.symm).1, hτ, hdet.1 (hpt.1 hz.symm).2⟩,
    fun ⟨hv, hτ, h⟩ ↦ ⟨hτ, (hpt.2 ⟨hv, hdet.2 h⟩).symm⟩⟩

/-- **The nodes that stay in homogeneous coordinates.** For homogeneous coordinates `w ≠ 0` of a
point `z` of the normalization, `z` is one of the nodes that stay `ζ.remainingNodes σ τ` exactly
when `(genusZeroTree b₀).IsAtStayingNode Z σ τ z.1 w`, for the matrices
`Z e = genusZeroMobiusMatrix ζ e`. -/
theorem mem_remainingNodes_iff_isAtStayingNode (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) {z : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ}
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (hwz : ofHomogeneous w = z.2) :
    z ∈ ζ.remainingNodes σ τ ↔ (genusZeroTree b₀).IsAtStayingNode
      (fun e ↦ (genusZeroMobiusMatrix ζ e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ z.1 w := by
  obtain ⟨v, b⟩ := z
  subst hwz
  exact genusZeroChart_mk_ofHomogeneous_mem_remainingNodes_iff ζ σ τ hw

end StableCurve

end SymplecticGeometry

end
