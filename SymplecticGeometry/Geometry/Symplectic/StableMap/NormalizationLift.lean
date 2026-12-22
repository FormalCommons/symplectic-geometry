/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.StableMap.DomainCurve
import SymplecticGeometry.Geometry.Symplectic.StableMap.FibreChart
import SymplecticGeometry.Geometry.Symplectic.StableMap.Transition
import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
import TauCeti.Analysis.Complex.RiemannSurface.CriticalPoint

/-!
# The vertical differential of the lift of the normalization is injective

For a chart of stable curves `c : CurveChart g n r` and a point `b` of its base, the lift
`CurveChart.normalizationLift c b` of the normalization of the curve over `b` to the smooth locus
is an immersion into the fibre off the flag points: its vertical differential
`CurveChart.verticalDeriv c b z` is injective (`CurveChart.injective_verticalDeriv`), hence a
real linear isomorphism onto the vertical tangent space (`CurveChart.bijective_verticalDeriv`).

The proof reads the lift in a holomorphic coordinate of the fibre. Near the image of `z` there is
a map `ψ` to `ℂ` (`NodalCurveFamily.exists_fibreCoordinate`) that is injective on the fibre and
whose differential on vertical vectors is injective and complex linear. Near `z`, off the flag
points, the composite `ψ ∘ normalizationLift c b` is real differentiable with a differential that
commutes with multiplication by `i`, so it is holomorphic by Tau Ceti's
`TauCeti.mdifferentiableAt_iff_mvfderiv_ofComplexManifold_apply`, and it is injective, since the
lift is (`CurveChart.eq_of_fibreHomeomorph_mk_eq`). By Tau Ceti's
`TauCeti.RiemannSurface.localMultiplicity_eq_one_iff` it has local multiplicity one at `z`, so by
`TauCeti.RiemannSurface.mfderiv_real_eq_zero_iff_localMultiplicity_ne_one` its real differential
at `z` is nonzero. That differential is the differential of `ψ` on vertical vectors after the
vertical differential of the lift, which is therefore nonzero; being complex linear on a complex
line, it is injective (Tau Ceti's `LinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero`). This is the
classical fact that an injective holomorphic map of Riemann surfaces is an immersion; Tau Ceti
cites Forster [Forster1981], §2, for this local behaviour of holomorphic maps.

## References

* [O. Forster, *Lectures on Riemann Surfaces*, Graduate Texts in Mathematics 81, Springer,
  1981][Forster1981]
-/

public section

open Set Topology Filter TauCeti.NodalGluing
open scoped Manifold

namespace SymplecticGeometry

namespace CurveChart

variable {g n r : ℕ} (c : CurveChart g n r)

/-- **The vertical differential of the lift of the normalization is injective** off the flag
points: at a point `z` of the normalization of the curve over `b` that is not a flag point, the
differential of `CurveChart.normalizationLift c b` at `z`, with values in the vertical tangent
space, is injective. -/
theorem injective_verticalDeriv (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) : Function.Injective (c.verticalDeriv b z) := by
  set L := c.normalizationLift b
  obtain ⟨U, ψ, hUo, hzU, hψd, hψi, hψl⟩ := c.family.exists_fibreCoordinate (L z)
  set W := (flagPointSet (c.fibre b).data)ᶜ ∩ L ⁻¹' U
  have hW : W ∈ 𝓝 z := inter_mem
    ((flagPointSet_finite (d := (c.fibre b).data)).isClosed.isOpen_compl.mem_nhds hz)
    ((c.normalizationLift_spec b hz).2.1.continuousAt.preimage_mem_nhds (hUo.mem_nhds hzU))
  have hb {z' : Σ i, (c.fibre b).X i} (hz' : z' ∈ W) :
      c.family.proj (c.family.incl (L z')) = c.family.proj (c.family.incl (L z)) :=
    (c.proj_incl_normalizationLift b hz'.1).trans (c.proj_incl_normalizationLift b hz).symm
  -- The real differential of `ψ ∘ L` is that of `ψ` on vertical vectors after `verticalDeriv`.
  have hder {z' : Σ i, (c.fibre b).X i} (hz' : z' ∈ W) :
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ L) z').toLinearMap =
        ((mfderiv (𝓘(ℝ, CurveChartModel g n r).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ψ (L z')).toLinearMap ∘ₗ
          (c.family.verticalSpace (L z')).subtype) ∘ₗ c.verticalDeriv b z' := by
    rw [mfderiv_comp z' (hψd _ hz'.2) (c.normalizationLift_spec b hz'.1).2.1]
    ext v
    simp [L, c.coe_verticalDeriv_apply b hz'.1]
  have hhol : ∀ z' ∈ W, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ L) z' := by
    intro z' hz'
    have hr : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ L) z' :=
      (hψd _ hz'.2).comp z' (c.normalizationLift_spec b hz'.1).2.1
    have hl : TauCeti.IsComplexLinear (DistribSMul.toLinearMap ℝ ℂ Complex.I)
        (DistribSMul.toLinearMap ℝ ℂ Complex.I)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ L) z').toLinearMap := by
      rw [hder hz']
      exact (hψl _ hz'.2 (hb hz')).1.comp (c.isComplexLinear_verticalDeriv b hz'.1)
    refine (TauCeti.mdifferentiableAt_iff_mvfderiv_ofComplexManifold_apply hr).2 fun v ↦ ?_
    rw [TauCeti.SmoothAlmostComplexStructure.ofComplexManifold_apply_tangentSpace (E := ℂ)]
    exact hl.apply v
  have hinj : InjOn (ψ ∘ L) W := by
    intro z₁ hz₁ z₂ hz₂ h
    have hL := hψi ⟨hz₁.2, hb hz₁⟩ ⟨hz₂.2, hb hz₂⟩ h
    refine c.eq_of_fibreHomeomorph_mk_eq hz₁.1 ?_
    rw [← (c.normalizationLift_spec b hz₁.1).1, ← (c.normalizationLift_spec b hz₂.1).1]
    exact congrArg c.family.incl hL
  -- An injective holomorphic function has multiplicity one, so its real differential is nonzero.
  have hev : ∀ᶠ z' in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ ∘ L) z' := eventually_of_mem hW hhol
  have hne : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ ∘ L) z ≠ 0 := fun h ↦
    (TauCeti.RiemannSurface.mfderiv_real_eq_zero_iff_localMultiplicity_ne_one hev).1 h
      ((TauCeti.RiemannSurface.localMultiplicity_eq_one_iff hev).2 ⟨W, hW, hinj⟩)
  -- A complex linear map out of `ℂ` that vanishes at a nonzero vector is zero.
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hv0 ↦ hne ?_
  have h0 := LinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero (c.verticalDeriv b z)
    (A := (c.family.verticalStructure (L z)).toLinearMap)
    (by simpa using (c.isComplexLinear_verticalDeriv b hz).apply 1)
    (TauCeti.AlmostComplexStructure.apply_apply _) hv0 hv
  refine ContinuousLinearMap.ext fun w ↦ ?_
  have hw := LinearMap.congr_fun (hder (mem_of_mem_nhds hW)) w
  have h0w : c.verticalDeriv b z w = 0 := LinearMap.congr_fun h0 w
  simp only [LinearMap.coe_comp, Function.comp_apply, h0w, map_zero] at hw
  simpa using hw

/-- **The vertical differential of the lift of the normalization is bijective** off the flag
points: at a point `z` of the normalization of the curve over `b` that is not a flag point, the
differential of `CurveChart.normalizationLift c b` at `z` is a real linear isomorphism onto the
vertical tangent space. -/
theorem bijective_verticalDeriv (b : c.B) {z : Σ i, (c.fibre b).X i}
    (hz : z ∉ flagPointSet (c.fibre b).data) : Function.Bijective (c.verticalDeriv b z) := by
  refine ⟨c.injective_verticalDeriv b hz, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1
    (c.injective_verticalDeriv b hz)
  rw [NodalCurveFamily.finrank_verticalSpace]
  exact Complex.finrank_real_complex

end CurveChart

end SymplecticGeometry

end
