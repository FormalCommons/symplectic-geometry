/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
public import Mathlib.Analysis.Convex.Uniform.Space
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import SymplecticGeometry.MeasureTheory.Function.LpSpace.AEEqEquiv
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Exponent.AdjointDecay
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Fredholm
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
public import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# The cokernels of the weighted cylinder operator on `W^{1,r}` and on `H¹` agree

Let `Φ i : x.CylinderFrame i F` be frames along the cylinders of a thickened Floer trajectory,
`κ` an admissible weight (`ThickenedTrajectory.IsAdmissibleWeight`) and `2 < r < ∞`. This file
shows that the cokernels of `(Φ i).weightedOperatorL κ r : W1p F r → Lʳ` and of
`(Φ i).weightedOperatorL κ 2 : H1 F → L²` have the same dimension. With
`Kernel/Equiv.lean`, which does the same for the kernels, this says that the index of the weighted
operator does not depend on the exponent.

## Main results

* `ThickenedTrajectory.IsAdmissibleWeight.weightedAnnihilatorEquiv`: a linear equivalence between
  the continuous functionals on `Lʳ` that vanish on the range of `(Φ i).weightedOperatorL κ r`
  and those on `L²` that vanish on the range of `(Φ i).weightedOperatorL κ 2`; a functional and its
  image agree on every function that lies in both spaces
  (`ThickenedTrajectory.IsAdmissibleWeight.weightedAnnihilatorEquiv_apply_of_ae_eq`).
* `ThickenedTrajectory.IsAdmissibleWeight.finrank_quotient_range_weightedOperatorL_eq`: the two
  cokernels have the same dimension.

## Proof

By Tau Ceti's `MeasureTheory.Lp.strongDualEquiv`, a continuous functional on `Lʳ` is integration
against a density in `L^{r'}`, `r' = r / (r - 1)`, with values in the real dual of `F`, and a
continuous functional on `L²` is integration against a square-integrable one. Such a functional
vanishes on the range of the operator exactly when its density annihilates the image of the test
sections (`IsAdmissibleWeight.strongDualEquiv_mem_ker_precomp_weightedOperatorL_iff`): the jets of
test sections are dense in `W1p F p` (Tau Ceti's `TauCeti.StripSobolev.denseRange_toJetClosure`),
and the operator acts on them pointwise (`CylinderFrame.coeFn_weightedOperatorL`). Read through
the real part of the inner product of `F`, an annihilating density in `L^{r'}` is square integrable
(`IsAdmissibleWeight.memLp_two_of_forall_integral_inner_weightedCoeff_eq_zero`), and a
square-integrable one lies in `L^{r'}`
(`IsAdmissibleWeight.memLp_of_forall_integral_inner_weightedOperatorL_eq_zero`). So the two spaces
of annihilating densities have the same functions, and `MeasureTheory.Lp.linearEquivOfAEEq`
(`MeasureTheory/Function/LpSpace/AEEqEquiv.lean`) gives the equivalence. Both operators are
Fredholm (`IsAdmissibleWeight.isFredholm_weightedOperatorL`), so the space of functionals that
vanish on the range has the dimension of the cokernel (Tau Ceti's
`ContinuousLinearMap.finrank_ker_precomp_eq_finrank_quotient_range`).
-/

public section

open MeasureTheory TauCeti TauCeti.CylinderSobolev
open ContinuousLinearMap (precomp)
open TauCeti.StripSobolev (jet stripMeasure)
open scoped ENNReal

namespace SymplecticGeometry

namespace Floer

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E E} {M : Type} [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold I (⊤ : ℕ∞) M]

variable [FiniteDimensional ℝ E] {ω : SmoothTwoForm I M} {n : ℕ}
  [I.Boundaryless] [CompactSpace M] [T2Space M] {hω : ω.IsSymplectic}
  {R : ReferenceLoops I ω} {c : ZerothHomotopy C(AddCircle (1 : ℝ), M)}

namespace ThickenedTrajectory

variable {σ : JHSimplex ω n} {p : LoopCappedOrbit R (σ.vertexH 0) c}
  {q : LoopCappedOrbit R (σ.vertexH (Fin.last n)) c}
  {β : CylinderClass (periodicSolutionLoop q.solution) (periodicSolutionLoop p.solution)}
  {h} {𝔰 : Stratum (trajectoryTriple hω σ p q h)}
  {A : Finset (Stratum.atlasIndex (fun t ↦ ThickeningDatum ω t.n) 𝔰)}
  {x : ThickenedTrajectory σ p q β h 𝔰 A}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

namespace IsAdmissibleWeight

variable {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
  {i : Fin (x.domain.length + 1)}

include hκ in
/-- On the jet of a test section, integrating a field of real functionals against the weighted
operator is integrating it against the weighted field applied to the jet. -/
private theorem integral_weightedOperatorL_toW1p (w : ℝ × ℝ → StrongDual ℝ F) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (ξ : testSection F) :
    ∫ z, w z ((Φ i).weightedOperatorL κ p (toW1p p ξ) z) ∂stripMeasure =
      ∫ z, w z ((Φ i).weightedCoeff κ z (jet (ξ : ℝ × ℝ → F) z)) ∂stripMeasure := by
  obtain ⟨L, hL⟩ := hκ.exists_norm_deriv_le
  refine integral_congr_ae ?_
  filter_upwards [(Φ i).coeFn_weightedOperatorL hL p (toW1p p ξ),
    StripSobolev.coeFn_jetLp p ξ] with z h₁ h₂
  rw [h₁, StripSobolev.coe_toJetClosure, h₂]

/-- A continuous functional on `Lᵖ` vanishes on the range of the weighted operator on `W1p F p`
exactly when it vanishes on the images of the jets of test sections, which are dense. -/
private theorem mem_ker_precomp_weightedOperatorL_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Λ : StrongDual ℝ (Lp F p stripMeasure)) :
    Λ ∈ (precomp ℝ ((Φ i).weightedOperatorL κ p)).ker ↔
      ∀ ξ : testSection F, Λ ((Φ i).weightedOperatorL κ p (toW1p p ξ)) = 0 := by
  rw [ContinuousLinearMap.mem_ker_precomp_iff]
  refine ⟨fun h ξ ↦ h _, fun h ↦ congrFun <|
    (StripSobolev.denseRange_toJetClosure p (testSection F)).equalizer
      (Λ.comp ((Φ i).weightedOperatorL κ p)).continuous continuous_const (funext h)⟩

variable [FiniteDimensional ℝ F]

include hκ in
/-- **Annihilators of the weighted operator, read through their densities.** For Hölder
conjugate exponents `1 < p < ∞` and `p'`, the functional on `Lᵖ` of integration against a
density `u ∈ L^{p'}` of real functionals vanishes on the range of the weighted operator on
`W1p F p` exactly when `∫ u (weightedCoeff κ (jet ξ)) = 0` for every test section `ξ`. -/
theorem strongDualEquiv_mem_ker_precomp_weightedOperatorL_iff {p p' : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ p')] [p'.HolderConjugate p] (hp : 1 < p) (hpt : p ≠ ∞)
    [UniformConvexSpace F] (u : Lp (StrongDual ℝ F) p' stripMeasure) :
    Lp.strongDualEquiv ℝ stripMeasure p' p hp hpt u ∈
        (precomp ℝ ((Φ i).weightedOperatorL κ p)).ker ↔
      ∀ ξ ∈ testSection F,
        ∫ z, u z ((Φ i).weightedCoeff κ z (jet ξ z)) ∂stripMeasure = 0 := by
  rw [mem_ker_precomp_weightedOperatorL_iff]
  simp only [Lp.strongDualEquiv_apply, hκ.integral_weightedOperatorL_toW1p, Subtype.forall]

include hκ in
/-- For Hölder conjugate exponents `2 < r < ∞` and `r'`, an annihilator in `L^{r'}` of the range
of the weighted operator on `W1p F r` is square integrable. -/
private theorem memLp_two_of_strongDualEquiv_mem_ker {r r' : ℝ≥0∞} [Fact (1 ≤ r)]
    [Fact (1 ≤ r')] [r'.HolderConjugate r] (hr : 2 < r) (hrt : r ≠ ∞) [UniformConvexSpace F]
    {u : Lp (StrongDual ℝ F) r' stripMeasure}
    (hu : Lp.strongDualEquiv ℝ stripMeasure r' r (ENNReal.one_lt_two.trans hr) hrt u ∈
      (precomp ℝ ((Φ i).weightedOperatorL κ r)).ker) :
    MemLp u 2 stripMeasure := by
  let _ : InnerProductSpace ℝ F := .complexToReal
  rw [hκ.strongDualEquiv_mem_ker_precomp_weightedOperatorL_iff] at hu
  set η : ℝ × ℝ → F := fun z ↦ (InnerProductSpace.toDual ℝ F).symm (u z) with hη_def
  have hη : ∀ z v, u z v = (inner ℂ (η z) v).re := fun z v ↦ by
    rw [← RCLike.re_to_complex, ← real_inner_eq_re_inner, hη_def,
      InnerProductSpace.toDual_symm_apply]
  have hr't : r' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt r' r).2
    (ENNReal.one_lt_two.trans hr)).ne
  have hr'1 : 1 < r' := (ENNReal.HolderConjugate.lt_top_iff_one_lt r r').1 hrt.lt_top
  have hr'2 : r' ≤ 2 := by
    by_contra h
    have h₁ : r⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 hr
    have h₂ : r'⁻¹ < 2⁻¹ := ENNReal.inv_lt_inv.2 (not_le.1 h)
    have := ENNReal.add_lt_add h₁ h₂
    rw [ENNReal.inv_two_add_inv_two, (ENNReal.HolderConjugate.inv_add_inv_eq_one r r')] at this
    exact lt_irrefl _ this
  have hηq : MemLp η (r'.toNNReal : ℝ≥0∞) stripMeasure := by
    rw [ENNReal.coe_toNNReal hr't]
    exact (Lp.memLp u).of_le
      ((InnerProductSpace.toDual ℝ F).symm.continuous.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable u)) (ae_of_all _ fun z ↦ by simp [hη_def])
  have hη2 : MemLp η 2 stripMeasure :=
    hκ.memLp_two_of_forall_integral_inner_weightedCoeff_eq_zero i
      (by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hr't]; exact_mod_cast hr'1)
      (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hr't]; exact_mod_cast hr'2)
      hηq fun ξ hξ ↦ by simpa only [hη] using hu ξ hξ
  exact hη2.of_le (Lp.aestronglyMeasurable u) (ae_of_all _ fun z ↦ by simp [hη_def])

include hκ in
/-- An annihilator in `L²` of the range of the weighted operator on `H1 F` lies in every `Lᵖ`,
`p ≠ 0`. -/
private theorem memLp_of_strongDualEquiv_two_mem_ker [UniformConvexSpace F]
    {u : Lp (StrongDual ℝ F) 2 stripMeasure}
    (hu : Lp.strongDualEquiv ℝ stripMeasure 2 2 ENNReal.one_lt_two ENNReal.ofNat_ne_top u ∈
      (precomp ℝ ((Φ i).weightedOperatorL κ 2)).ker) {p : ℝ≥0∞} (hp : p ≠ 0) :
    MemLp u p stripMeasure := by
  let _ : InnerProductSpace ℝ F := .complexToReal
  rw [ContinuousLinearMap.mem_ker_precomp_iff] at hu
  set η : ℝ × ℝ → F := fun z ↦ (InnerProductSpace.toDual ℝ F).symm (u z) with hη_def
  have hη : ∀ z v, u z v = (inner ℂ (η z) v).re := fun z v ↦ by
    rw [← RCLike.re_to_complex, ← real_inner_eq_re_inner, hη_def,
      InnerProductSpace.toDual_symm_apply]
  have hη2 : MemLp η 2 stripMeasure :=
    (Lp.memLp u).of_le ((InnerProductSpace.toDual ℝ F).symm.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable u)) (ae_of_all _ fun z ↦ by simp [hη_def])
  have hηp : MemLp η p stripMeasure :=
    hκ.memLp_of_forall_integral_inner_weightedOperatorL_eq_zero i hη2 (fun ξ ↦ by
      simpa only [Lp.strongDualEquiv_apply, hη] using hu ξ) hp
  exact hηp.of_le (Lp.aestronglyMeasurable u) (ae_of_all _ fun z ↦ by simp [hη_def])

include hκ in
/-- If two densities agree almost everywhere and the functional of the first vanishes on the range
of the weighted operator on `W1p F p`, then the functional of the second vanishes on the range of
the weighted operator on `W1p F p'`. -/
private theorem strongDualEquiv_mem_ker_congr [UniformConvexSpace F]
    {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p] [Fact (1 ≤ p')]
    [Fact (1 ≤ q')] [q'.HolderConjugate p'] (hp : 1 < p) (hpt : p ≠ ∞) (hp' : 1 < p')
    (hp't : p' ≠ ∞) {u : Lp (StrongDual ℝ F) q stripMeasure}
    {u' : Lp (StrongDual ℝ F) q' stripMeasure}
    (h : (u : ℝ × ℝ → StrongDual ℝ F) =ᵐ[stripMeasure] u')
    (hu : Lp.strongDualEquiv ℝ stripMeasure q p hp hpt u ∈
      (precomp ℝ ((Φ i).weightedOperatorL κ p)).ker) :
    Lp.strongDualEquiv ℝ stripMeasure q' p' hp' hp't u' ∈
      (precomp ℝ ((Φ i).weightedOperatorL κ p')).ker := by
  rw [hκ.strongDualEquiv_mem_ker_precomp_weightedOperatorL_iff] at hu ⊢
  intro ξ hξ
  rw [← hu ξ hξ]
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

include hκ in
/-- **Annihilators of the weighted operator on `W^{1,r}` and on `H¹`.** For an admissible weight
`κ` and `2 < r < ∞`, a linear equivalence between the continuous functionals on `Lʳ` that vanish
on the range of `(Φ i).weightedOperatorL κ r` and the continuous functionals on `L²` that vanish on
the range of `(Φ i).weightedOperatorL κ 2`. It sends a functional to one that agrees with it on
every function in both `Lʳ` and `L²` (`weightedAnnihilatorEquiv_apply_of_ae_eq`). -/
noncomputable def weightedAnnihilatorEquiv (hr : 2 < r) (hrt : r ≠ ∞) :
    (precomp ℝ ((Φ i).weightedOperatorL κ r) :
        StrongDual ℝ (Lp F r stripMeasure) →L[ℝ] StrongDual ℝ (W1p F r)).ker ≃ₗ[ℝ]
      (precomp ℝ ((Φ i).weightedOperatorL κ 2) :
        StrongDual ℝ (Lp F 2 stripMeasure) →L[ℝ] StrongDual ℝ (W1p F 2)).ker := by
  have : UniformConvexSpace F := InnerProductSpace.uniformConvexSpace ℂ
  have : Fact (1 ≤ r.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ r⟩
  let ψ := Lp.strongDualEquiv (H := F) ℝ stripMeasure r.conjExponent r
    (ENNReal.one_lt_two.trans hr) hrt
  let ψ₂ := Lp.strongDualEquiv (H := F) ℝ stripMeasure 2 2 ENNReal.one_lt_two
    ENNReal.ofNat_ne_top
  refine Lp.linearEquivOfAEEq (f := ψ.symm.toLinearEquiv.toLinearMap ∘ₗ Submodule.subtype _)
    (g := ψ₂.symm.toLinearEquiv.toLinearMap ∘ₗ Submodule.subtype _)
    (ψ.symm.injective.comp Subtype.val_injective) (ψ₂.symm.injective.comp Subtype.val_injective)
    (fun Λ ↦ ?_) (fun Λ ↦ ?_)
  · have hΛ := Λ.property
    rw [← ψ.apply_symm_apply (Λ : StrongDual ℝ (Lp F r stripMeasure))] at hΛ
    have hu := hκ.memLp_two_of_strongDualEquiv_mem_ker hr hrt hΛ
    refine ⟨⟨_, hκ.strongDualEquiv_mem_ker_congr _ hrt ENNReal.one_lt_two ENNReal.ofNat_ne_top
      hu.coeFn_toLp.symm hΛ⟩, ?_⟩
    simpa only [ψ, ψ₂, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
      using hu.coeFn_toLp
  · have hΛ := Λ.property
    rw [← ψ₂.apply_symm_apply (Λ : StrongDual ℝ (Lp F 2 stripMeasure))] at hΛ
    have hu : MemLp _ r.conjExponent stripMeasure :=
      hκ.memLp_of_strongDualEquiv_two_mem_ker hΛ (zero_lt_one.trans_le Fact.out).ne'
    refine ⟨⟨_, hκ.strongDualEquiv_mem_ker_congr _ _ (ENNReal.one_lt_two.trans hr) hrt
      hu.coeFn_toLp.symm hΛ⟩, ?_⟩
    simpa only [ψ, ψ₂, LinearMap.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.symm_apply_apply]
      using hu.coeFn_toLp

include hκ in
/-- The image of a functional `Λ` on `Lʳ` under `weightedAnnihilatorEquiv` agrees with `Λ` on every
function that lies both in `L²` and in `Lʳ`. -/
theorem weightedAnnihilatorEquiv_apply_of_ae_eq (hr : 2 < r) (hrt : r ≠ ∞)
    (Λ : (precomp ℝ ((Φ i).weightedOperatorL κ r) :
      StrongDual ℝ (Lp F r stripMeasure) →L[ℝ] StrongDual ℝ (W1p F r)).ker)
    {f₂ : Lp F 2 stripMeasure} {f : Lp F r stripMeasure}
    (h : (f₂ : ℝ × ℝ → F) =ᵐ[stripMeasure] f) :
    (hκ.weightedAnnihilatorEquiv hr hrt Λ : StrongDual ℝ (Lp F 2 stripMeasure)) f₂ =
      (Λ : StrongDual ℝ (Lp F r stripMeasure)) f := by
  have : UniformConvexSpace F := InnerProductSpace.uniformConvexSpace ℂ
  have : Fact (1 ≤ r.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ r⟩
  have key : (((Lp.strongDualEquiv ℝ stripMeasure 2 2 ENNReal.one_lt_two
      ENNReal.ofNat_ne_top).symm (hκ.weightedAnnihilatorEquiv hr hrt Λ) :
        Lp (StrongDual ℝ F) 2 stripMeasure) : ℝ × ℝ → StrongDual ℝ F) =ᵐ[stripMeasure]
      ((Lp.strongDualEquiv ℝ stripMeasure r.conjExponent r (ENNReal.one_lt_two.trans hr)
        hrt).symm Λ : Lp (StrongDual ℝ F) r.conjExponent stripMeasure) := by
    unfold weightedAnnihilatorEquiv
    exact Lp.coeFn_linearEquivOfAEEq
      (f := (Lp.strongDualEquiv (H := F) ℝ stripMeasure r.conjExponent r
        (ENNReal.one_lt_two.trans hr) hrt).symm.toLinearEquiv.toLinearMap ∘ₗ Submodule.subtype _)
      (g := (Lp.strongDualEquiv (H := F) ℝ stripMeasure 2 2 ENNReal.one_lt_two
        ENNReal.ofNat_ne_top).symm.toLinearEquiv.toLinearMap ∘ₗ Submodule.subtype _) _ _ _ _ Λ
  rw [← Lp.integral_strongDualEquiv_symm_apply (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top,
    ← Lp.integral_strongDualEquiv_symm_apply (p := r.conjExponent) (ENNReal.one_lt_two.trans hr)
      hrt]
  refine integral_congr_ae ?_
  filter_upwards [key, h] with z h₁ h₂
  rw [h₁, h₂]

include hκ in
/-- **The cokernels of the weighted operator on `W^{1,r}` and on `H¹` have the same dimension**,
for an admissible weight and `2 < r < ∞`. -/
theorem finrank_quotient_range_weightedOperatorL_eq (hr : 2 < r) (hrt : r ≠ ∞) :
    Module.finrank ℝ (Lp F r stripMeasure ⧸ ((Φ i).weightedOperatorL κ r).range) =
      Module.finrank ℝ (Lp F 2 stripMeasure ⧸ ((Φ i).weightedOperatorL κ 2).range) := by
  have h₁ := hκ.isFredholm_weightedOperatorL i hr.le hrt
  have h₂ := hκ.isFredholm_weightedOperatorL i le_rfl ENNReal.ofNat_ne_top
  have := h₁.finite_coker
  have := h₂.finite_coker
  rw [← ContinuousLinearMap.finrank_ker_precomp_eq_finrank_quotient_range _ h₁.isClosed_range,
    ← ContinuousLinearMap.finrank_ker_precomp_eq_finrank_quotient_range _ h₂.isClosed_range]
  exact (hκ.weightedAnnihilatorEquiv (i := i) hr hrt).finrank_eq

end IsAdmissibleWeight

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
