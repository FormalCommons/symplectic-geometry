/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.LocalInverse

/-!
# Holomorphic local inverses of the map onto the plumbed curve

Let `ζ : c.BranchCoordinates b₀` be Möbius coordinates at the branches of the nodes of the curve
over `b₀` of a chart `c` of genus `0`, and `p = (σ, τ, x)` a parameter of the plumbed curve. The
map `ζ.plumbedProj p hp` of `StableMap/PlumbedProj/Basic.lean` goes from the normalization of the
curve over `b₀` to the glued curve of the plumbed tree `ζ.plumbedTree p hp`. This file shows that,
near each point `y` of the normalization of the plumbed tree that is not a flag point, it has a
holomorphic local inverse `g`: `g` is holomorphic at `y`, and near `y` it takes values in the
plumbed domain `ζ.plumbedDomain σ τ`, off the nodes that stay `ζ.remainingNodes σ τ`, and
`ζ.plumbedProj p hp ∘ g` is the quotient map onto the glued curve. This is the hypothesis of
holomorphy that
`TauCeti.NodalGluing.AuxiliaryIso.existsUnique_gluedCurveHomeomorph_eq_of_eventually`
asks of a homeomorphism of glued curves, off the finitely many flag points.

The map `g` is a holomorphic local inverse of `TreeCurve.smoothingIncl` off the flag points of
the smoothed tree (`TreeCurve.NeckDiscs.exists_contMDiff_eventually_smoothingIncl_eq`), followed
by the inverse of the arrow `c.fibreTreeIso b₀`. The readings
`CurveChart.BranchCoordinates.apply_mem_offNecks_iff` and
`CurveChart.BranchCoordinates.apply_mem_zeroFlagPoints_iff` turn its conditions off the necks and
off the flag points of the nodes that stay into the conditions on `g`.

## Main results

* `CurveChart.BranchCoordinates.exists_mdifferentiableAt_eventually_plumbedProj_eq`:
  holomorphic local inverses of `ζ.plumbedProj p hp` off the flag points of the plumbed tree.

## References

* [D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed.,
  AMS (2012)][McDuffSalamon2012], Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016)][Pardon2016], Appendix C, §C.1.
-/

public section

open CategoryTheory TauCeti TauCeti.NodalGluing Matrix Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CurveChart

namespace BranchCoordinates

variable {n r : ℕ} {c : CurveChart 0 n r} {b₀ : c.B} (ζ : c.BranchCoordinates b₀)
  (p : ReglueParam c b₀) (hp : p ∈ ζ.plumbingParameters)

/-- **Holomorphic local inverses of the map onto the plumbed curve.** For a parameter
`p = (σ, τ, x)` of the plumbed curve and a point `y` of the normalization of the plumbed tree
`ζ.plumbedTree p hp` that is not a flag point, there is a map `g` from that normalization to the
normalization of the curve over `b₀`, holomorphic at `y`, such that for every `y'` near `y` the
point `g y'` lies in the plumbed domain `ζ.plumbedDomain σ τ`, is not a node that stays
(`ζ.remainingNodes σ τ`), and is sent by `ζ.plumbedProj p hp` to the class of `y'`. -/
theorem exists_mdifferentiableAt_eventually_plumbedProj_eq
    {y : Σ _ : (ζ.plumbedTree p hp).V, OnePoint ℂ}
    (hy : y ∉ flagPointSet (ζ.plumbedTree p hp).data) :
    ∃ g : (Σ _ : (ζ.plumbedTree p hp).V, OnePoint ℂ) → Σ i, (c.fibre b₀).X i,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y ∧ ∀ᶠ y' in 𝓝 y,
        g y' ∈ ζ.plumbedDomain p.1 p.2.1 ∧ g y' ∉ ζ.remainingNodes p.1 p.2.1 ∧
          ζ.plumbedProj p hp (g y') = Quotient.mk _ y' := by
  set φ := c.fibreTreeIso b₀
  have hN := neckDiscs_of_mem_plumbingParameters hp
  obtain ⟨k, hk, hev⟩ := hN.exists_contMDiff_eventually_smoothingIncl_eq
    (h := ⟨_, hN⟩) (hy := eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp)
    (fun e ↦ ζ.reglueVector_ne_zero _ _ _ _) hy
  refine ⟨fun y' ↦ φ.toIso.symm (k y'), ?_, ?_⟩
  · exact (φ.toIso.symm.toDiffeomorph.contMDiff.mdifferentiable (by simp)).mdifferentiableAt.comp
      _ (hk.mdifferentiable (by simp)).mdifferentiableAt
  filter_upwards [hev] with y' hy'
  have hφ (z : Σ _ : (c.fibreTree b₀).V, OnePoint ℂ) : φ.toIso (φ.toIso.symm z) = z :=
    Iso.apply_symm_apply _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← ζ.apply_mem_offNecks_iff φ p.1 p.2.1, hφ]
    exact hy'.1.1
  · rw [← ζ.apply_mem_zeroFlagPoints_iff φ p.1 p.2.1 p.2.2, hφ]
    exact hy'.1.2
  · rw [plumbedProj_def, hφ]
    exact hy'.2

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
