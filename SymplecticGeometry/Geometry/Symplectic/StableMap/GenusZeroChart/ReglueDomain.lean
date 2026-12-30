/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.GenusZeroChart.MobiusMatrix
public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Plumbed
import SymplecticGeometry.Geometry.Symplectic.StableMap.BranchCoordinatePlumbing

/-!
# The plumbed and thick domains of the genus-zero chart in tree coordinates

For Möbius coordinates `ζ : (genusZeroChart r).BranchCoordinates b₀`, the plumbed domain
`ζ.plumbedDomain σ τ` and the thick domain `ζ.thickDomain σ τ` of `StableMap/GluingChart.lean`
are subsets of the normalization of the curve over `b₀`, cut out by discs in the coordinates
`ζ.pt e`. In the matrices `Z e = ζ.mobiusMatrix (𝟙 _) e` of these coordinates, the sets
`TreeCurve.regluePlumbedDomain Z σ τ v` and `TreeCurve.reglueThickDomain Z σ τ v` of
`Smooth/Reglue/` cut out the same sets in homogeneous coordinates `w` on each component `v`.

Since the curve over `b₀` is the curve of `genusZeroTree b₀`, these are the case `φ := 𝟙 _` of
`CurveChart.BranchCoordinates.mem_plumbedDomain_iff_mem_regluePlumbedDomain` and
`CurveChart.BranchCoordinates.mem_thickDomain_iff_mem_reglueThickDomain`
(`StableMap/BranchCoordinatePlumbing.lean`), for any chart and any arrow to a tree: the identity
arrow carries each point to itself and the parameters `σ` and `τ` to themselves.

## Main results

* `SymplecticGeometry.StableCurve.mem_plumbedDomain_iff_mem_regluePlumbedDomain`: for homogeneous
  coordinates `w ≠ 0` of a point `z`, the point lies in `ζ.plumbedDomain σ τ` exactly when
  `w ∈ (genusZeroTree b₀).regluePlumbedDomain Z σ τ z.1`.
* `SymplecticGeometry.StableCurve.mem_thickDomain_iff_mem_reglueThickDomain`: the same for
  `ζ.thickDomain σ τ` and `(genusZeroTree b₀).reglueThickDomain Z σ τ z.1`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
* [J. W. Robbin, D. A. Salamon, *A construction of the Deligne–Mumford orbifold*,
  J. Eur. Math. Soc. 8 (2006)][RobbinSalamon2006], Section 5.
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

/-- **The plumbed domain in homogeneous coordinates.** For homogeneous coordinates `w ≠ 0` of a
point `z` of the normalization, `z` lies in the plumbed domain `ζ.plumbedDomain σ τ` exactly when
`w` lies in `(genusZeroTree b₀).regluePlumbedDomain Z σ τ z.1`, for the matrices
`Z e = ζ.mobiusMatrix (𝟙 _) e`. This is
`CurveChart.BranchCoordinates.mem_plumbedDomain_iff_mem_regluePlumbedDomain` for the identity
arrow. -/
theorem mem_plumbedDomain_iff_mem_regluePlumbedDomain (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) {z : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ}
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (hwz : ofHomogeneous w = z.2) :
    z ∈ ζ.plumbedDomain σ τ ↔ w ∈ (genusZeroTree b₀).regluePlumbedDomain
      (fun e ↦ (ζ.mobiusMatrix (𝟙 _) e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ z.1 := by
  obtain ⟨v, b⟩ := z
  subst hwz
  have h := ζ.mem_plumbedDomain_iff_mem_regluePlumbedDomain (T := genusZeroTree b₀) (𝟙 _) σ τ
    (v := v) hw (genusZeroChart_toIso_id_apply _)
  rw [AuxiliaryMarkedCurve.toIso_id] at h
  -- `erw`: as in `genusZeroChart_pt_eq`, the identity isomorphism in `h` goes from the curve over
  -- `b₀` to the curve of `genusZeroTree b₀`, which agree only up to unfolding.
  erw [Iso.branchEquiv_refl, Iso.edgeEquiv_refl] at h
  exact h

/-- **The thick domain in homogeneous coordinates.** For homogeneous coordinates `w ≠ 0` of a
point `z` of the normalization, `z` lies in the thick domain `ζ.thickDomain σ τ` exactly when `w`
lies in `(genusZeroTree b₀).reglueThickDomain Z σ τ z.1`, for the matrices
`Z e = ζ.mobiusMatrix (𝟙 _) e`. This is
`CurveChart.BranchCoordinates.mem_thickDomain_iff_mem_reglueThickDomain` for the identity
arrow. -/
theorem mem_thickDomain_iff_mem_reglueThickDomain (σ : (genusZeroTree b₀).Flag × Bool → ℂ)
    (τ : (genusZeroTree b₀).Flag → ℂ) {z : Σ _ : (genusZeroTree b₀).V, OnePoint ℂ}
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (hwz : ofHomogeneous w = z.2) :
    z ∈ ζ.thickDomain σ τ ↔ w ∈ (genusZeroTree b₀).reglueThickDomain
      (fun e ↦ (ζ.mobiusMatrix (𝟙 _) e : Matrix (Fin 2) (Fin 2) ℂ)) σ τ z.1 := by
  obtain ⟨v, b⟩ := z
  subst hwz
  have h := ζ.mem_thickDomain_iff_mem_reglueThickDomain (T := genusZeroTree b₀) (𝟙 _) σ τ
    (v := v) hw (genusZeroChart_toIso_id_apply _)
  rw [AuxiliaryMarkedCurve.toIso_id] at h
  -- `erw`, for the reason given in `mem_plumbedDomain_iff_mem_regluePlumbedDomain`.
  erw [Iso.branchEquiv_refl, Iso.edgeEquiv_refl] at h
  exact h

end StableCurve

end SymplecticGeometry

end
