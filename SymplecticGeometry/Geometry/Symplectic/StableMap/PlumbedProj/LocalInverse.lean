/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.PlumbedProj.Basic
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Cover
import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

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

Write `y = ⟨v, w⟩`. Some component `u` of the tree of spheres `c.fibreTree b₀` in the class `v`
has its point `M⁻¹ • w` off the necks, `M` being the Möbius transformation
`TreeCurve.smoothingMoebius` of `u` onto its class
(`TreeCurve.NeckDiscs.exists_contractClass_eq_and_mk_inv_smul_mem_offNecks`). That point is not a
flag point of a node that stays, since those go to flag points of the plumbed tree
(`TreeCurve.mk_smoothingMoebius_smul_mem_flagPointSet`). The map `g` is the retraction onto the
component `v` (`ContinuousMap.sigmaRetraction`), followed by `M⁻¹`, the inclusion of the component
`u`, and the inverse of the arrow `c.fibreTreeIso b₀`: each step is holomorphic. The points of the
tree off the necks and not at a flag point of a node that stay form an open set, which the
readings `CurveChart.BranchCoordinates.apply_mem_offNecks_iff` and
`CurveChart.BranchCoordinates.apply_mem_zeroFlagPoints_iff` turn into the conditions on `g`, and
on the component `v` the map `TreeCurve.smoothingIncl` undoes `M⁻¹`
(`TreeCurve.smoothingIncl_def`).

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
  obtain ⟨v, w⟩ := y
  set φ := c.fibreTreeIso b₀
  have hN := neckDiscs_of_mem_plumbingParameters hp
  -- A component `u` of the class `v` at which the point over `w` lies off the necks.
  obtain ⟨u, hu, hoff⟩ := hN.exists_contractClass_eq_and_mk_inv_smul_mem_offNecks
    ((c.fibreTree b₀).smoothingComponentEquiv _ ⟨_, hN⟩
      (eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp) v) w
  replace hu := (Equiv.symm_apply_eq _).2 hu
  set M := (c.fibreTree b₀).smoothingMoebius
    (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *
      !![1, p.1 (φ.toIso.branchEquiv.symm e); 0, 1]) (p.2.1 ∘ φ.toIso.edgeEquiv.symm) u
  -- The retraction onto `v`, followed by `M⁻¹` onto the component `u` of the tree.
  set k : (Σ _ : (ζ.plumbedTree p hp).V, OnePoint ℂ) → Σ _ : (c.fibreTree b₀).V, OnePoint ℂ :=
    fun y' ↦ ⟨u, M⁻¹ • ContinuousMap.sigmaRetraction v w y'⟩ with hk
  have hkc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ k :=
    (contMDiff_sigmaMk u).comp ((contMDiff_const_smul M⁻¹).comp
      (contMDiff_sigmaRetraction (M := fun _ : (ζ.plumbedTree p hp).V ↦ OnePoint ℂ) v w))
  have hkv (w' : OnePoint ℂ) : k ⟨v, w'⟩ = ⟨u, M⁻¹ • w'⟩ := by
    rw [hk]
    dsimp only
    rw [ContinuousMap.sigmaRetraction_sigmaMk]
  refine ⟨φ.toIso.symm ∘ k, ?_, ?_⟩
  · exact (φ.toIso.symm.toDiffeomorph.contMDiff.mdifferentiable (by simp)).mdifferentiableAt.comp
      _ (hkc.mdifferentiable (by simp)).mdifferentiableAt
  -- The points of the tree off the necks and not at a flag point of a node that stays.
  set S := (c.fibreTree b₀).offNecks
      (fun e ↦ (ζ.mobiusMatrix φ e : Matrix (Fin 2) (Fin 2) ℂ) *
        !![1, p.1 (φ.toIso.branchEquiv.symm e); 0, 1])
      (p.2.1 ∘ φ.toIso.edgeEquiv.symm) (fun _ ↦ 1) \
    (c.fibreTree b₀).zeroFlagPoints (ζ.reglueVector φ p.1 p.2.2) (p.2.1 ∘ φ.toIso.edgeEquiv.symm)
  have hkS : k ⟨v, w⟩ ∈ S := by
    rw [hkv]
    refine ⟨hoff, fun hz ↦ hy ?_⟩
    have := StableCurve.TreeCurve.mk_smoothingMoebius_smul_mem_flagPointSet (h := ⟨_, hN⟩)
      (hy := eq_of_det_reglueVector_eq_zero_of_mem_plumbingParameters hp) hz
      (fun e ↦ ζ.reglueVector_ne_zero _ _ _ _)
    dsimp only at this
    rwa [smul_inv_smul, hu] at this
  have hev : ∀ᶠ y' in 𝓝 (⟨v, w⟩ : Σ _ : (ζ.plumbedTree p hp).V, OnePoint ℂ),
      y' ∈ Set.range (Sigma.mk v) ∧ k y' ∈ S :=
    Filter.inter_mem
      ((isOpen_range_sigmaMk (σ := fun _ : (ζ.plumbedTree p hp).V ↦ OnePoint ℂ)).mem_nhds
        ⟨w, rfl⟩)
      (hkc.continuous.continuousAt.preimage_mem_nhds
        (((c.fibreTree b₀).isOpen_offNecks_diff_zeroFlagPoints _ _ _ hN.det_ne_zero
          hN.pos).mem_nhds hkS))
  filter_upwards [hev] with y' ⟨⟨w', hw'⟩, hy'⟩
  subst hw'
  have hφ : φ.toIso ((φ.toIso.symm ∘ k) ⟨v, w'⟩) = k ⟨v, w'⟩ := Iso.apply_symm_apply _ _
  refine ⟨?_, ?_, ?_⟩
  · rw [← ζ.apply_mem_offNecks_iff φ p.1 p.2.1, hφ]
    exact hy'.1
  · rw [← ζ.apply_mem_zeroFlagPoints_iff φ p.1 p.2.1 p.2.2, hφ]
    exact hy'.2
  · rw [plumbedProj_def, hφ, hkv, StableCurve.TreeCurve.smoothingIncl_def]
    dsimp only
    rw [smul_inv_smul, hu]
    -- The glued curves of the plumbed tree and of the smoothing it unfolds to agree only up to
    -- unfolding `plumbedTree`.
    rfl

end BranchCoordinates

end CurveChart

end SymplecticGeometry

end
