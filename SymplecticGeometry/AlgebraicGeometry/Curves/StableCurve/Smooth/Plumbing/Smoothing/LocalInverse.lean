/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Incl
public import TauCeti.Geometry.Manifold.ContMDiff.Sigma
import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Smooth.Plumbing.Smoothing.Cover
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Holomorphic local inverses of the map into the smoothed tree

Let `C : TreeCurve L` be a tree of spheres whose radii `r` fit the necks. This file shows that the
map `TreeCurve.smoothingIncl C τ h hy` of `Smoothing/Incl.lean` has holomorphic local inverses:
near each point `x` of the normalization of `C.smoothing τ h hy`, the quotient map onto the glued
curve factors through `TreeCurve.smoothingIncl` by a holomorphic map `g` that takes values off the
necks. When the vectors at the flags do not vanish and `x` is not a flag point, `g` also takes
values off the flag points of the nodes with `τ f = 0`.

Write `x = ⟨v, w⟩`. Some component `u` of `C` in the class `v` has its point `M⁻¹ • w` off the
necks, `M` being the Möbius transformation `TreeCurve.smoothingMoebius` of `u` onto its class
(`TreeCurve.NeckDiscs.exists_contractClass_eq_and_mk_inv_smul_mem_offNecks`). The map `g` is the
retraction onto the component `v` (`ContinuousMap.sigmaRetraction`), followed by `M⁻¹` and the
inclusion of the component `u`; it is holomorphic everywhere. The points off the necks form an
open set (`TreeCurve.isOpen_offNecks`), and on the component `v` the map
`TreeCurve.smoothingIncl` undoes `M⁻¹` (`TreeCurve.smoothingIncl_def`). If `x` is not a flag
point, the point `g x` is not a flag point of a node with `τ f = 0`, since those go to flag points
of the smoothed tree (`TreeCurve.mk_smoothingMoebius_smul_mem_flagPointSet`), and these finitely
many points form a closed set (`TreeCurve.finite_zeroFlagPoints`).

## Main results

* `TreeCurve.NeckDiscs.exists_contMDiff_eventually_mem_offNecks_smoothingIncl_eq`: holomorphic
  local inverses of `TreeCurve.smoothingIncl` with values off the necks, at every point.
* `SymplecticGeometry.StableCurve.TreeCurve.NeckDiscs.exists_contMDiff_eventually_smoothingIncl_eq`:
  off the flag points of the smoothed tree, they also miss the flag points of the nodes with
  `τ f = 0`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Appendix C, §C.1.
-/

public section

open TauCeti NodalGluing Topology
open scoped Manifold ContDiff

namespace SymplecticGeometry.StableCurve

namespace TreeCurve

variable {L : Type*} {C : TreeCurve L} {Z : (serreGraph C.data).E → Matrix (Fin 2) (Fin 2) ℂ}
  {y : C.Flag × Bool ⊕ L → Fin 2 → ℂ} {τ : C.Flag → ℂ} {h : ∃ r, C.NeckDiscs Z y τ r}
  {hy : ∀ p q, (C.marking.specialPoint p).1 = (C.marking.specialPoint q).1 →
    (Matrix.of ![y p, y q]).det = 0 → p = q} {r : C.Flag → ℝ}

/-- **Holomorphic local inverses of the map into the smoothed tree, at every point.** If the
radii `r` fit the necks, then for each point `x` of the normalization of `C.smoothing τ h hy` there
is a holomorphic map `g` from that normalization to the normalization of `C` such that `g x` gives
back `x` (its class, at its image under the Möbius transformation of its component, is `x`), and,
for every `x'` near `x`, the point `g x'` is off the necks and is sent by
`TreeCurve.smoothingIncl` to the class of `x'`. -/
theorem NeckDiscs.exists_contMDiff_eventually_mem_offNecks_smoothingIncl_eq
    (hr : C.NeckDiscs Z y τ r) (x : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ) :
    ∃ g : (Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ) → Σ _ : C.V, OnePoint ℂ,
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧
        (⟨(C.smoothingComponentEquiv τ h hy).symm (C.data.contractClass _ (g x).1),
          C.smoothingMoebius Z τ (g x).1 • (g x).2⟩ : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ) =
          x ∧
        ∀ᶠ x' in 𝓝 x, g x' ∈ C.offNecks Z τ r ∧
          C.smoothingIncl τ h hy (g x') = Quotient.mk _ x' := by
  obtain ⟨v, w⟩ := x
  -- A component `u` of the class `v` at which the point over `w` lies off the necks.
  obtain ⟨u, hu, hoff⟩ :=
    hr.exists_contractClass_eq_and_mk_inv_smul_mem_offNecks (C.smoothingComponentEquiv τ h hy v) w
  replace hu := (Equiv.symm_apply_eq _).2 hu
  set M := C.smoothingMoebius Z τ u
  -- The retraction onto `v`, followed by `M⁻¹` onto the component `u`.
  set g : (Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ) → Σ _ : C.V, OnePoint ℂ :=
    fun x' ↦ ⟨u, M⁻¹ • ContinuousMap.sigmaRetraction v w x'⟩ with hg
  have hgc : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g :=
    (contMDiff_sigmaMk u).comp ((contMDiff_const_smul M⁻¹).comp
      (contMDiff_sigmaRetraction (M := fun _ : (C.smoothing τ h hy).V ↦ OnePoint ℂ) v w))
  have hgv (w' : OnePoint ℂ) : g ⟨v, w'⟩ = ⟨u, M⁻¹ • w'⟩ := by
    rw [hg]
    dsimp only
    rw [ContinuousMap.sigmaRetraction_sigmaMk]
  refine ⟨g, hgc, ?_, ?_⟩
  · rw [hgv]
    dsimp only
    rw [smul_inv_smul, hu]
  have hgS : g ⟨v, w⟩ ∈ C.offNecks Z τ r := by
    rw [hgv]
    exact hoff
  filter_upwards [(isOpen_range_sigmaMk (σ := fun _ : (C.smoothing τ h hy).V ↦ OnePoint ℂ)).mem_nhds
      ⟨w, rfl⟩, hgc.continuous.continuousAt.preimage_mem_nhds
        ((C.isOpen_offNecks τ r hr.det_ne_zero hr.pos).mem_nhds hgS)]
    with x' ⟨w', hw'⟩ hx'
  subst hw'
  refine ⟨hx', ?_⟩
  rw [hgv, smoothingIncl_def]
  dsimp only
  rw [smul_inv_smul, hu]

/-- **Holomorphic local inverses of the map into the smoothed tree.** If the radii `r` fit the
necks and no flag vector `y (.inl e)` vanishes, then for each point `x` of the normalization of
`C.smoothing τ h hy` that is not a flag point, there is a holomorphic map `g` from that
normalization to the normalization of `C` such that, for every `x'` near `x`, the point `g x'` is
off the necks, is not a flag point of a node with `τ f = 0`, and is sent by
`TreeCurve.smoothingIncl` to the class of `x'`. -/
theorem NeckDiscs.exists_contMDiff_eventually_smoothingIncl_eq (hr : C.NeckDiscs Z y τ r)
    (hy0 : ∀ e, y (.inl e) ≠ 0) {x : Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ}
    (hx : x ∉ flagPointSet (C.smoothing τ h hy).data) :
    ∃ g : (Σ _ : (C.smoothing τ h hy).V, OnePoint ℂ) → Σ _ : C.V, OnePoint ℂ,
      ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ ∀ᶠ x' in 𝓝 x,
        g x' ∈ C.offNecks Z τ r \ C.zeroFlagPoints y τ ∧
          C.smoothingIncl τ h hy (g x') = Quotient.mk _ x' := by
  obtain ⟨g, hgc, hgx, hev⟩ := hr.exists_contMDiff_eventually_mem_offNecks_smoothingIncl_eq x
  -- `g x` is not a flag point of a node with `τ f = 0`: those go to flag points of the smoothed
  -- tree.
  have hgZ : g x ∉ C.zeroFlagPoints y τ := fun hz ↦
    hx (hgx ▸ mk_smoothingMoebius_smul_mem_flagPointSet (h := h) (hy := hy) hz hy0)
  refine ⟨g, hgc, ?_⟩
  filter_upwards [hev, hgc.continuous.continuousAt.preimage_mem_nhds
    ((C.finite_zeroFlagPoints y τ).isClosed.isOpen_compl.mem_nhds hgZ)] with x' h1 h2
  exact ⟨⟨h1.1, h2⟩, h1.2⟩

end TreeCurve

end SymplecticGeometry.StableCurve

end
