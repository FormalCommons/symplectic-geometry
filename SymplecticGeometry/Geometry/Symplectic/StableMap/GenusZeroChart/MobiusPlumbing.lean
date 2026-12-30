/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.MobiusMatrix
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Basic
import SymplecticGeometry.Geometry.Symplectic.StableMap.BranchCoordinatePlumbing

/-!
# The plumbing relation and the nodes that stay of the genus-zero chart, in tree coordinates

Let `ζ : (genusZeroChart r).BranchCoordinates b₀` be Möbius coordinates at the branches of the
nodes of `genusZeroTree b₀`, and `Z e = ζ.mobiusMatrix (𝟙 _) e` their matrices, so that the
point with coordinate `u` at the branch `e` is `ofHomogeneous (Z e *ᵥ ![u, 1])` on the component
of `e` (`StableCurve.genusZeroChart_pt_eq`). This file reads two of the sets of
`StableMap/GluingChart.lean` in the homogeneous coordinates of `Smooth/Reglue/`, on points
`⟨v, ofHomogeneous w⟩` of the normalization with `w ≠ 0`:

* the plumbing relation `ζ.PlumbingRel σ τ` relates two such points exactly when, at some branch
  `e` from the first component to the second, `TreeCurve.RegluePlumbingRel` relates their
  coordinates (`StableCurve.genusZeroChart_plumbingRel_mk_ofHomogeneous_iff`);
* a point is one of the nodes that stay, `ζ.remainingNodes σ τ`, exactly when its coordinates
  satisfy `TreeCurve.IsAtStayingNode` (`StableCurve.mem_remainingNodes_iff_isAtStayingNode`).

Since the curve over `b₀` is the curve of `genusZeroTree b₀`, these are the case `φ := 𝟙 _` of
`CurveChart.BranchCoordinates.plumbingRel_iff_regluePlumbingRel` and
`CurveChart.BranchCoordinates.mem_remainingNodes_iff_isAtStayingNode`
(`StableMap/BranchCoordinatePlumbing.lean`), for any chart and any arrow to a tree: the identity
arrow carries each point to itself and the parameters `σ` and `τ` to themselves.

## Main results

* `SymplecticGeometry.StableCurve.genusZeroChart_plumbingRel_mk_ofHomogeneous_iff`: the plumbing
  relation of `ζ` is `TreeCurve.RegluePlumbingRel` in the matrices `ζ.mobiusMatrix (𝟙 _)`.
* `SymplecticGeometry.StableCurve.mem_remainingNodes_iff_isAtStayingNode`: for homogeneous
  coordinates `w ≠ 0` of a point `z`, the point is one of the nodes that stay exactly when
  `TreeCurve.IsAtStayingNode` holds of `w`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

noncomputable section

open TauCeti TauCeti.NodalGluing Matrix
open scoped CategoryTheory
open OnePoint (ofHomogeneous)

namespace SymplecticGeometry

namespace StableCurve

variable {r : ℕ} [Fact (1 ≤ r)] {b₀ : (genusZeroChart r).B}
  (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- **The plumbing relation in tree coordinates.** In the matrices `Z = ζ.mobiusMatrix (𝟙 _)`,
the plumbing relation `ζ.PlumbingRel σ τ` relates the points of nonzero vectors `w` on the
component `v` and `w'` on the component `v'` exactly when, at some branch `e` from `v` to `v'`
(whose reverse `(serreGraph _).rev e` starts at `v'`), `TreeCurve.RegluePlumbingRel` relates
`w` and `w'`. This is `CurveChart.BranchCoordinates.plumbingRel_iff_regluePlumbingRel` for the
identity arrow. -/
theorem genusZeroChart_plumbingRel_mk_ofHomogeneous_iff (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) {v v' : (genusZeroTree b₀).V} {w w' : Fin 2 → ℂ}
    (hw : w ≠ 0) (hw' : w' ≠ 0) :
    ζ.PlumbingRel σ τ ⟨v, ofHomogeneous w⟩ ⟨v', ofHomogeneous w'⟩ ↔
      ∃ e : (serreGraph (genusZeroTree b₀).data).E,
        (serreGraph (genusZeroTree b₀).data).src e = v ∧
        (serreGraph (genusZeroTree b₀).data).src ((serreGraph (genusZeroTree b₀).data).rev e) =
          v' ∧
        (genusZeroTree b₀).RegluePlumbingRel
          (fun e ↦ (ζ.mobiusMatrix (𝟙 _) e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ e w w' := by
  have h := ζ.plumbingRel_iff_regluePlumbingRel (T := genusZeroTree b₀) (𝟙 _) σ τ
    (v := v) (v' := v') hw hw' (genusZeroChart_toIso_id_apply _) (genusZeroChart_toIso_id_apply _)
  rw [AuxiliaryMarkedCurve.toIso_id] at h
  -- `erw`: as in `genusZeroChart_pt_eq`, the identity isomorphism in `h` goes from the curve over
  -- `b₀` to the curve of `genusZeroTree b₀`, which agree only up to unfolding.
  erw [Iso.branchEquiv_refl, Iso.edgeEquiv_refl] at h
  exact h

/-- **The nodes that stay in homogeneous coordinates.** For homogeneous coordinates `w ≠ 0` of a
point `z` of the normalization, `z` is one of the nodes that stay `ζ.remainingNodes σ τ` exactly
when `(genusZeroTree b₀).IsAtStayingNode Z σ τ z.1 w`, for the matrices
`Z e = ζ.mobiusMatrix (𝟙 _) e`: at some branch `e` on `z.1` whose node is not glued, `w` is
proportional to `Z e *ᵥ ![σ e, 1]`. This is
`CurveChart.BranchCoordinates.mem_remainingNodes_iff_isAtStayingNode` for the identity arrow. -/
theorem mem_remainingNodes_iff_isAtStayingNode (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) {z : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ}
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (hwz : ofHomogeneous w = z.2) :
    z ∈ ζ.remainingNodes σ τ ↔ (genusZeroTree b₀).IsAtStayingNode
      (fun e ↦ (ζ.mobiusMatrix (𝟙 _) e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ z.1 w := by
  obtain ⟨v, b⟩ := z
  subst hwz
  have h := ζ.mem_remainingNodes_iff_isAtStayingNode (T := genusZeroTree b₀) (𝟙 _) σ τ
    (v := v) hw (genusZeroChart_toIso_id_apply _)
  rw [AuxiliaryMarkedCurve.toIso_id] at h
  -- `erw`, for the reason given in `genusZeroChart_plumbingRel_mk_ofHomogeneous_iff`.
  erw [Iso.branchEquiv_refl, Iso.edgeEquiv_refl] at h
  exact h

end StableCurve

end SymplecticGeometry

end
