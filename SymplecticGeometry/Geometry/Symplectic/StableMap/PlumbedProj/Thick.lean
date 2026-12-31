/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Fibre

/-!
# The thick domain covers the plumbed curve

Let `ζ : c.BranchCoordinates b₀` be Möbius coordinates at the branches of the nodes of the curve
over `b₀` of a chart `c` of genus `0`, and `p = (σ, τ, x)` a parameter of the plumbed curve. The
map `ζ.plumbedProj p hp` onto the plumbed curve (`StableMap/PlumbedProj/Basic.lean`) is already
onto from the plumbed domain `ζ.plumbedDomain σ τ`. This file shows that it is onto from the
smaller thick domain `ζ.thickDomain σ τ` of `StableMap/GluingChart.lean`, which is compact
(`CurveChart.BranchCoordinates.isCompact_thickDomain`) and on which a regluing is continuous.

A point of the plumbed domain outside the thick domain lies in the annulus
`‖τ e.1‖ < ‖u‖ < √‖τ e.1‖` about `σ e` at a branch `e`, and the plumbing relation relates it to
a point of the opposite branch in the thick domain
(`CurveChart.BranchCoordinates.exists_mem_thickDomain_of_mem_plumbedDomain`); the two points have
the same image (`CurveChart.BranchCoordinates.plumbedProj_eq_plumbedProj_iff`).

## Main results

* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj_image_thickDomain`: the thick
  domain covers the plumbed curve.
* `SymplecticGeometry.CurveChart.BranchCoordinates.thickDomain_subset_plumbedDomain_of_mem`: for a
  parameter of the plumbed curve, the thick domain lies in the plumbed domain.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

namespace SymplecticGeometry

namespace CurveChart

namespace BranchCoordinates

variable {n r : ℕ} {c : CurveChart 0 n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)
  (p : ReglueParam c b₀) (hp : p ∈ ζ.plumbingParameters)

/-- For a parameter `p = (σ, τ, x)` of the plumbed curve, the thick domain `ζ.thickDomain σ τ`
lies in the plumbed domain `ζ.plumbedDomain σ τ`. -/
theorem thickDomain_subset_plumbedDomain_of_mem {p : ReglueParam c b₀}
    (hp : p ∈ ζ.plumbingParameters) :
    ζ.thickDomain p.1 p.2.1 ⊆ ζ.plumbedDomain p.1 p.2.1 :=
  ζ.thickDomain_subset_plumbedDomain
    (ζ.mem_parameters_iff.1 (ζ.plumbingParameters_subset_parameters hp)).2.1

/-- **The thick domain covers the plumbed curve.** For a parameter `p = (σ, τ, x)` of the
plumbed curve, every point of the glued curve of the plumbed tree is the image under
`ζ.plumbedProj p hp` of a point of the thick domain `ζ.thickDomain σ τ`. -/
theorem plumbedProj_image_thickDomain :
    ζ.plumbedProj p hp '' ζ.thickDomain p.1 p.2.1 = Set.univ := by
  obtain ⟨hσ, hτ, -⟩ := ζ.mem_parameters_iff.1 (ζ.plumbingParameters_subset_parameters hp)
  refine Set.eq_univ_of_forall fun y ↦ ?_
  obtain ⟨z, hz, rfl⟩ : y ∈ ζ.plumbedProj p hp '' ζ.plumbedDomain p.1 p.2.1 := by
    rw [ζ.plumbedProj_image_plumbedDomain p hp]
    exact Set.mem_univ y
  obtain ⟨z', hz', h⟩ := ζ.exists_mem_thickDomain_of_mem_plumbedDomain hσ hτ hz
  refine ⟨z', hz', ?_⟩
  by_cases hne : z = z'
  · rw [hne]
  · exact ((ζ.plumbedProj_eq_plumbedProj_iff p hp hz
      (ζ.thickDomain_subset_plumbedDomain_of_mem hp hz') hne).2
      (h.resolve_left (Ne.symm hne))).symm

/-- **The map from the thick domain onto the plumbed curve.** For a parameter `p = (σ, τ, x)` of
the plumbed curve, the restriction of `ζ.plumbedProj p hp` to the thick domain
`ζ.thickDomain σ τ` is surjective onto the glued curve of the plumbed tree. -/
theorem surjective_domRestrict_plumbedProj_thickDomain :
    Function.Surjective ((ζ.thickDomain p.1 p.2.1).domRestrict (ζ.plumbedProj p hp)) := by
  rw [← Set.range_eq_univ, Set.range_domRestrict]
  exact ζ.plumbedProj_image_thickDomain p hp

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
