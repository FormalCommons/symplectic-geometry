/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.Basic
public import SymplecticGeometry.Geometry.Symplectic.StableMap.BranchCoordinateTree

/-!
# Möbius matrices of the branch coordinates of the genus-zero chart

The curve of the genus-zero chart `genusZeroChart r` over `b₀` is, by construction, the curve of
the stable tree of spheres `genusZeroTree b₀` (`StableCurve.genusZeroChart_fibre`, which holds by
definition). So the identity arrow `𝟙 _` of that curve is an arrow to the curve of a tree of
spheres, and the Möbius matrices, homogeneous coordinates of the special points and discs of
radius `2` of Möbius coordinates `ζ : (genusZeroChart r).BranchCoordinates b₀` are those of
`BranchCoordinateTree.lean` read through it: `ζ.mobiusMatrix (𝟙 _)` and `ζ.specialVector (𝟙 _)`,
with `CurveChart.BranchCoordinates.eq_of_det_specialVector_eq_zero` and
`CurveChart.BranchCoordinates.radiusTwoDiscs_mobiusMatrix`.

This file states the point dictionary `CurveChart.BranchCoordinates.apply_pt` in this case, where
the arrow is the identity, so that the point with coordinate `u` at the branch `e` is the point
`ofHomogeneous (Z e *ᵥ ![u, 1])` of the component of `e` itself, where `Z = ζ.mobiusMatrix (𝟙 _)`.

## Main results

* `SymplecticGeometry.StableCurve.genusZeroChart_pt_eq`: the point dictionary.
* `SymplecticGeometry.StableCurve.genusZeroChart_toIso_id_apply`: the identity arrow, read as an
  arrow to the curve of `genusZeroTree b₀`, fixes every point.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
-/

public section

noncomputable section

open CategoryTheory TauCeti TauCeti.NodalGluing Matrix
open OnePoint (ofHomogeneous)

namespace SymplecticGeometry

namespace StableCurve

variable {r : ℕ} [Fact (1 ≤ r)] {b₀ : (genusZeroChart r).B}
  (ζ : (genusZeroChart r).BranchCoordinates b₀)

/-- The identity arrow of the curve over `b₀`, read as an arrow to the curve of
`genusZeroTree b₀`, carries each point to itself. -/
theorem genusZeroChart_toIso_id_apply (z : Σ i, ((genusZeroChart r).fibre b₀).X i) :
    (𝟙 ((genusZeroChart r).fibre b₀) :
      _ ⟶ (genusZeroTree b₀).toAuxiliaryMarkedCurve).toIso z = z := by
  rw [AuxiliaryMarkedCurve.toIso_id]
  exact Iso.refl_apply _

/-- **The point dictionary.** The point with coordinate `u` at the branch `e` is the point
`ofHomogeneous (Z e *ᵥ ![u, 1])` of the component of `e`, where `Z = ζ.mobiusMatrix (𝟙 _)`. This
is `CurveChart.BranchCoordinates.apply_pt` for the identity arrow. -/
theorem genusZeroChart_pt_eq (e : (genusZeroTree b₀).Flag × Bool) (u : ℂ) :
    ζ.pt e u = ⟨(flagPoint (genusZeroTree b₀).data e).1,
      ofHomogeneous ((ζ.mobiusMatrix (𝟙 _) e : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![u, 1])⟩ := by
  have h := ζ.apply_pt (𝟙 _) e u
  rw [AuxiliaryMarkedCurve.toIso_id] at h
  -- `erw`: the identity isomorphism in `h` goes from the curve over `b₀` to the curve of
  -- `genusZeroTree b₀`, which are equal only by `genusZeroChart_fibre`, so the left sides of
  -- `Iso.branchEquiv_refl` and `Iso.refl_apply` match it only up to unfolding.
  erw [Iso.branchEquiv_refl, Iso.refl_apply] at h
  exact h

end StableCurve

end SymplecticGeometry

end
