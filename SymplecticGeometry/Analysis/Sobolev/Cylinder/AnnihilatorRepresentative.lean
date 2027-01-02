/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Analysis.Sobolev.Cylinder.Periodization
import SymplecticGeometry.Analysis.Sobolev.JetOperator
import SymplecticGeometry.Analysis.Sobolev.Strip.Annihilator

/-!
# Smooth periodic representatives of annihilators on the cylinder

Let `F` be a finite-dimensional complex inner product space and `a : ℝ × ℝ → F × F × F →L[ℝ] F`
a coefficient field on jets `(v, b, c)` (value, `∂ₛ`, `∂ₜ`) of maps `ℝ × ℝ → F`, of period one
in `t`, with principal part `b + i c` and zero-order part `B z = a z ∘ inl`, so that its operator
is `D = ∂ₛ + i ∂ₜ + B`. Pairings are taken with the real inner product `Re ⟪·, ·⟫`. This file
shows that weak annihilators of `D` on the cylinder are as regular as `B`.

## Main results

* `TauCeti.CylinderSobolev.exists_stronglyMeasurable_periodic_memLpLoc_ae_eq`: a section in `Lᵠ`
  of the strip, `q ≥ 1`, agrees almost everywhere on the strip with a strongly measurable map of
  period one in `t` that is locally `Lᵠ` on the plane.
* `exists_contDiff_periodic_ae_eq_of_periodic_of_forall_integral_inner_jet_eq_zero`, in the
  namespace `TauCeti.CylinderSobolev`:
  a section `g` of period one in `t`, locally `Lᵠ` on the plane, `q > 1`, that annihilates `D ξ`
  for every test section `ξ` of the cylinder agrees almost everywhere on the plane with a
  `t`-periodic map of class `Cˡ`. Such a `g` need not lie in any `Lᵠ` of the strip: a sum of
  sections in `L^{q₁}` and `L^{q₂}` of the strip, extended periodically, is one.
* `TauCeti.CylinderSobolev.exists_contDiff_periodic_ae_eq_of_forall_integral_inner_jet_eq_zero`:
  a section `η ∈ Lᵠ` of the strip, `q > 1`, that annihilates `D ξ` for every test section `ξ` of
  the cylinder agrees almost everywhere on the strip with a `t`-periodic map of class `Cˡ`.

## Proof

The first steps are those of Tau Ceti's
`TauCeti.CylinderSobolev.memLp_two_of_forall_integral_inner_firstOrderJetCoeff_eq_zero`. A
periodic, locally `Lᵠ` section that annihilates `D` on the strip annihilates it on the plane
(`TauCeti.CylinderSobolev.integral_inner_jet_eq_zero_of_forall_testSection`). The plane theorem
`SymplecticGeometry.exists_contDiff_ae_eq_of_forall_integral_inner_jet_eq_zero` gives a `Cˡ`
representative `g₀`, which is periodic, since `g₀` and `g₀ (·, · + 1)` are continuous and agree
almost everywhere. A section `η ∈ Lᵠ` of the strip is extended with period one in `t`
(`TauCeti.CylinderSobolev.exists_stronglyMeasurable_periodic_ae_eq`), which makes it locally `Lᵠ`
on the plane (`TauCeti.CylinderSobolev.memLpLoc_univ_of_periodic`).

The interior regularity behind the plane theorem is that of Appendix B.4 of McDuff–Salamon,
which Tau Ceti's files cite; this file was not compared with the book.

## References

* [D. McDuff, D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed.,
  Appendix B.4][McDuffSalamon2012]
-/


public section

open Complex Filter MeasureTheory Set TauCeti
open ContinuousLinearMap (inl)
open TauCeti.StripSobolev (jet jet_apply stripMeasure)
open TauCeti.CylinderSobolev (testSection)
open scoped NNReal InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

namespace TauCeti.CylinderSobolev

/-- **Periodic, locally `Lᵠ` representatives of sections in `Lᵠ` of the strip.** A section
`η ∈ Lᵠ` of the strip, `1 ≤ q`, agrees almost everywhere on the strip with a strongly measurable
map `g` of period one in `t` that is locally `Lᵠ` on the plane. -/
theorem exists_stronglyMeasurable_periodic_memLpLoc_ae_eq {W : Type*} [NormedAddCommGroup W]
    {q : ℝ≥0} (hq : 1 ≤ q) {η : ℝ × ℝ → W} (hη : MemLp η q stripMeasure) :
    ∃ g : ℝ × ℝ → W, StronglyMeasurable g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      g =ᵐ[stripMeasure] η ∧ MemLpLoc q univ g := by
  obtain ⟨g, hgm, hgper, hgη⟩ :=
    CylinderSobolev.exists_stronglyMeasurable_periodic_ae_eq (hη.toLp η)
  have hgη' : g =ᵐ[stripMeasure] η := hgη.trans hη.coeFn_toLp
  exact ⟨g, hgm, hgper, hgη',
    CylinderSobolev.memLpLoc_univ_of_periodic hgm hgper hq (hη.ae_eq hgη'.symm)⟩

/-- **Periodic, locally `Lᵠ` annihilators of `∂ₛ + i ∂ₜ + B` are smooth.** Let `a` be a
coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, of period one in `t`, with principal
part `a z (0, b, c) = b + i c` and zero-order part `z ↦ a z ∘ inl` of class `Cˡ` on the plane. If
`g : ℝ × ℝ → F` has period one in `t`, is locally `Lᵠ` on the plane, `q > 1`, and satisfies
`∫ Re ⟪g, a (jet ξ)⟫ = 0` over the strip for every test section `ξ` of the cylinder, then `g`
agrees almost everywhere on the plane with a map of period one in `t` that is of class `Cˡ`. -/
theorem exists_contDiff_periodic_ae_eq_of_periodic_of_forall_integral_inner_jet_eq_zero
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c) {ℓ : ℕ∞}
    (hB : ContDiff ℝ ℓ fun z ↦ (a z).comp (inl ℝ F (F × F))) {q : ℝ≥0} (hq : 1 < q)
    {g : ℝ × ℝ → F} (hgper : ∀ s t, g (s, t + 1) = g (s, t)) (hgloc : MemLpLoc q univ g)
    (h : ∀ ξ ∈ testSection F, ∫ z, (inner ℂ (g z) (a z (jet ξ z))).re ∂stripMeasure = 0) :
    ∃ η₀ : ℝ × ℝ → F, ContDiff ℝ ℓ η₀ ∧ (∀ s t, η₀ (s, t + 1) = η₀ (s, t)) ∧ g =ᵐ[volume] η₀ := by
  let : InnerProductSpace ℝ F := InnerProductSpace.complexToReal
  replace h : ∀ ξ ∈ testSection F, ∫ z, ⟪g z, a z (jet ξ z)⟫_ℝ ∂stripMeasure = 0 := by
    simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex] using h
  have hac : Continuous a := continuous_of_continuous_comp_inl_I_smul ha hB.continuous
  -- `g` annihilates `D` on the plane, so it has a `Cˡ` representative.
  obtain ⟨η₁, hη₁, hgη₁⟩ :=
    SymplecticGeometry.exists_contDiff_ae_eq_of_forall_integral_inner_jet_eq_zero ha hB
      (by exact_mod_cast hq) hgloc fun ξ hξ hξc ↦ by
        simpa only [real_inner_eq_re_inner ℂ, RCLike.re_to_complex] using
          CylinderSobolev.integral_inner_jet_eq_zero_of_forall_testSection hac hper
            (locallyIntegrableOn_univ.1 (hgloc.locallyIntegrableOn (by exact_mod_cast hq.le)
              isOpen_univ.isLocallyClosed)) hgper h (hξ.of_le (by simp)) hξc
  -- Continuous maps that agree almost everywhere are equal, so `η₁` has period one in `t`.
  refine ⟨η₁, hη₁, fun s t ↦ ?_, hgη₁⟩
  have hmp : MeasurePreserving (fun z : ℝ × ℝ ↦ (z.1, z.2 + 1)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_add_right volume 1)
  have hshift : (fun z : ℝ × ℝ ↦ η₁ (z.1, z.2 + 1)) =ᵐ[volume] η₁ := by
    filter_upwards [hmp.quasiMeasurePreserving.ae_eq_comp hgη₁, hgη₁] with z hz hz'
    simp only [Function.comp_apply] at hz
    rw [← hz, hgper, hz']
  have hc : Continuous fun z : ℝ × ℝ ↦ η₁ (z.1, z.2 + 1) :=
    hη₁.continuous.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))
  exact congrFun ((Continuous.ae_eq_iff_eq volume hc hη₁.continuous).1 hshift) (s, t)

/-- **Annihilators of `∂ₛ + i ∂ₜ + B` on the cylinder have smooth periodic representatives.**
Let `a` be a coefficient field on jets `(v, b, c)` of maps `ℝ × ℝ → F`, of period one in `t`, with
principal part `a z (0, b, c) = b + i c` and zero-order part `z ↦ a z ∘ inl` of class `Cˡ` on the
plane. If `η ∈ Lᵠ` on the strip, `q > 1`, satisfies `∫ Re ⟪η, a (jet ξ)⟫ = 0` over the strip for
every test section `ξ` of the cylinder, then `η` agrees almost everywhere on the strip with a map
of period one in `t` that is of class `Cˡ` on the plane. -/
theorem exists_contDiff_periodic_ae_eq_of_forall_integral_inner_jet_eq_zero
    {a : ℝ × ℝ → F × F × F →L[ℝ] F} (hper : ∀ s t, a (s, t + 1) = a (s, t))
    (ha : ∀ z b c, a z (0, b, c) = b + I • c) {ℓ : ℕ∞}
    (hB : ContDiff ℝ ℓ fun z ↦ (a z).comp (inl ℝ F (F × F))) {q : ℝ≥0} (hq : 1 < q)
    {η : ℝ × ℝ → F} (hη : MemLp η q stripMeasure)
    (h : ∀ ξ ∈ testSection F, ∫ z, (inner ℂ (η z) (a z (jet ξ z))).re ∂stripMeasure = 0) :
    ∃ η₀ : ℝ × ℝ → F, ContDiff ℝ ℓ η₀ ∧ (∀ s t, η₀ (s, t + 1) = η₀ (s, t)) ∧
      η =ᵐ[stripMeasure] η₀ := by
  -- A representative `g` of `η` of period one in `t`, locally `Lᵠ`.
  obtain ⟨g, -, hgper, hgη', hgloc⟩ := exists_stronglyMeasurable_periodic_memLpLoc_ae_eq hq.le hη
  obtain ⟨η₀, hη₀, hη₀per, hgη₀⟩ :=
    exists_contDiff_periodic_ae_eq_of_periodic_of_forall_integral_inner_jet_eq_zero hper ha hB hq
      hgper hgloc fun ξ hξ ↦ (integral_congr_ae (hgη'.mono fun z hz ↦ by rw [hz])).trans (h ξ hξ)
  refine ⟨η₀, hη₀, hη₀per, hgη'.symm.trans ?_⟩
  rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
  exact ae_restrict_of_ae hgη₀

end TauCeti.CylinderSobolev

end
