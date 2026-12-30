/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Reglue.Related.Class

/-!
# The fibres of the map onto the plumbed curve

Let `ζ : c.BranchCoordinates b₀` be Möbius coordinates at the branches of the nodes of the curve
over `b₀` of a chart `c` of genus `0`, and `p = (σ, τ, x)` a parameter of the plumbed curve. This
file shows that two different points `z` and `z'` of the plumbed domain `ζ.plumbedDomain σ τ` have
the same image under the map `ζ.plumbedProj p hp` onto the plumbed curve
(`StableMap/PlumbedProj/Basic.lean`) exactly when the plumbing relation `ζ.PlumbingRel σ τ` of
`StableMap/GluingChart.lean` relates them. This is the identification of points that the field
`glue_eq_glue_iff` of `CurveChart.Regluing` asks of a regluing.

The arrow `c.fibreTreeIso b₀` carries `z` and `z'` to points `⟨v, ofHomogeneous w⟩` and
`⟨v', ofHomogeneous w'⟩` of the tree of spheres `c.fibreTree b₀`, with `w` and `w'` in the plumbed
domains of `v` and `v'`
(`CurveChart.BranchCoordinates.mem_plumbedDomain_iff_mem_regluePlumbedDomain`).
There the map into the smoothed tree identifies them exactly when they are related by the
plumbing at a branch from `v` to `v'`
(`TreeCurve.NeckDiscs.smoothingIncl_mk_eq_smoothingIncl_mk_iff`), and this relation is
`ζ.PlumbingRel σ τ` read through the arrow
(`CurveChart.BranchCoordinates.plumbingRel_iff_regluePlumbingRel`).

## Main results

* `SymplecticGeometry.CurveChart.BranchCoordinates.plumbedProj_eq_plumbedProj_iff`: two different
  points of the plumbed domain have the same image under the map onto the plumbed curve exactly
  when the plumbing relation relates them.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

open OnePoint (ofHomogeneous toHomogeneous toHomogeneous_ne_zero)

namespace SymplecticGeometry

namespace CurveChart

namespace BranchCoordinates

variable {n r : ℕ} {c : CurveChart 0 n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)
  (p : ReglueParam c b₀) (hp : p ∈ ζ.plumbingParameters)

/-- **The fibres of the map onto the plumbed curve are the plumbing relation.** For a parameter
`p = (σ, τ, x)` of the plumbed curve, two different points `z` and `z'` of the plumbed domain
`ζ.plumbedDomain σ τ` have the same image under `ζ.plumbedProj p hp` exactly when
`ζ.PlumbingRel σ τ` relates them. -/
theorem plumbedProj_eq_plumbedProj_iff {z z' : Σ i, (c.fibre b₀).X i}
    (hz : z ∈ ζ.plumbedDomain p.1 p.2.1) (hz' : z' ∈ ζ.plumbedDomain p.1 p.2.1)
    (hne : z ≠ z') :
    ζ.plumbedProj p hp z = ζ.plumbedProj p hp z' ↔ ζ.PlumbingRel p.1 p.2.1 z z' := by
  set φ := c.fibreTreeIso b₀
  -- The images of `z` and `z'` under the arrow, in homogeneous coordinates.
  have hw := (OnePoint.sigma_mk_ofHomogeneous_toHomogeneous (φ.toIso z)).symm
  have hw' := (OnePoint.sigma_mk_ofHomogeneous_toHomogeneous (φ.toIso z')).symm
  have hne' : φ.toIso z ≠ φ.toIso z' := (EquivLike.injective φ.toIso).ne hne
  rw [ζ.plumbingRel_iff_regluePlumbingRel φ p.1 p.2.1 (toHomogeneous_ne_zero _)
    (toHomogeneous_ne_zero _) hw hw', plumbedProj_def, plumbedProj_def]
  rw [hw, hw'] at hne'
  conv_lhs => rw [hw, hw']
  exact (neckDiscs_fibreTree (ζ.mem_plumbingParameters_iff.1 hp).1
    (ζ.mem_plumbingParameters_iff.1 hp).2).smoothingIncl_mk_eq_smoothingIncl_mk_iff
      (ζ.reglueVector_ne_zero φ p.1 p.2.2)
      (ζ.reglueVector_inl φ p.1 p.2.2)
      ((ζ.mem_plumbedDomain_iff_mem_regluePlumbedDomain φ p.1 p.2.1
        (toHomogeneous_ne_zero _) hw).1 hz)
      ((ζ.mem_plumbedDomain_iff_mem_regluePlumbedDomain φ p.1 p.2.1
        (toHomogeneous_ne_zero _) hw').1 hz')
      (toHomogeneous_ne_zero _) (toHomogeneous_ne_zero _) hne'

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
