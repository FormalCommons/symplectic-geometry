/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder
public import Mathlib.Analysis.Convex.Uniform.Space
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp
import SymplecticGeometry.MeasureTheory.Function.LpSpace.AEEqEquiv
import SymplecticGeometry.MeasureTheory.Function.LpSpace.InnerProductDual
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.AdjointDecay
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Fredholm
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Data.ENNReal.Holder
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Annihilator
public import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# The cokernels of the weighted cylinder operator on `W^{1,r}` and on `H¹` agree

Let `Φ i : x.CylinderFrame i F` be frames along the cylinders of a thickened Floer trajectory,
`κ` an admissible weight (`ThickenedTrajectory.IsAdmissibleWeight`) and `2 < r < ∞`. This file
shows that the cokernels of `(Φ i).weightedOperatorL κ r : W1p F r → Lʳ` and of
`(Φ i).weightedOperatorL κ 2 : H1 F → L²` have the same dimension. Together
with the same statement for the kernels, it shows that the index of the weighted operator does not
depend on the exponent.

## Main results

* `ThickenedTrajectory.IsAdmissibleWeight.weightedAnnihilatorEquiv`: a linear equivalence between
  the continuous functionals on `Lʳ` that vanish on the range of `(Φ i).weightedOperatorL κ r`
  and those on `L²` that vanish on the range of `(Φ i).weightedOperatorL κ 2`; a functional and its
  image agree on every function that lies in both spaces
  (`ThickenedTrajectory.IsAdmissibleWeight.weightedAnnihilatorEquiv_apply_of_ae_eq`, and
  `_symm_apply_of_ae_eq` for the inverse), since their densities agree almost everywhere
  (`ThickenedTrajectory.IsAdmissibleWeight.coeFn_strongDualEquiv_symm_weightedAnnihilatorEquiv`
  and `_symm`).
* `ThickenedTrajectory.IsAdmissibleWeight.finrank_quotient_range_weightedOperatorL_eq`: the two
  cokernels have the same dimension.
* `ThickenedTrajectory.IsAdmissibleWeight.mem_range_weightedOperatorL_two_of_ae_eq`: a function in
  `L²` that agrees almost everywhere with the image of an element of `W1p F r` lies in the range of
  the operator on `W1p F 2`.

## Proof

By Tau Ceti's `MeasureTheory.Lp.strongDualEquiv`, a continuous functional on `Lʳ` is integration
against a density in `L^{r'}`, `r' = r / (r - 1)`, with values in the real dual of `F`, and a
continuous functional on `L²` is integration against a square-integrable one. Such a functional
vanishes on the range of the operator exactly when its density annihilates the image of the test
sections (`IsAdmissibleWeight.strongDualEquiv_mem_ker_precomp_weightedOperatorL_iff`): the jets of
test sections are dense in `W1p F p` (Tau Ceti's `TauCeti.StripSobolev.denseRange_toJetClosure`),
and the operator acts on them pointwise (`IsAdmissibleWeight.weightedOperatorL_toW1p_ae_eq`). Read
through the real part of the inner product of `F`, a density of real functionals becomes a field
of vectors in the same `Lˢ` (`MeasureTheory.memLp_toDual_symm_comp_iff`). So an annihilating
density in `L^{r'}` is square integrable
(`IsAdmissibleWeight.memLp_two_of_forall_integral_inner_weightedCoeff_eq_zero`), and a
square-integrable one lies in `L^{r'}`
(`IsAdmissibleWeight.memLp_of_forall_integral_inner_weightedOperatorL_eq_zero`). So the two spaces
of annihilating densities have the same functions, and `MeasureTheory.Lp.linearEquivOfAEEq`
(`MeasureTheory/Function/LpSpace/AEEqEquiv.lean`) gives the equivalence. Both operators are
Fredholm (`IsAdmissibleWeight.isFredholm_weightedOperatorL`), so the space of functionals that
vanish on the range has the dimension of the cokernel (Tau Ceti's
`ContinuousLinearMap.finrank_ker_precomp_eq_finrank_quotient_range`).

The range of the operator on `W1p F 2` is closed, so by Tau Ceti's
`Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero` (Hahn–Banach) a function in `L²` lies
in it once every continuous functional that vanishes on the range vanishes at the function.
The inverse of `weightedAnnihilatorEquiv` turns such a functional into one on `Lʳ` that agrees
with it on functions in both spaces and vanishes on the range of the operator on `W1p F r`.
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

section CompleteSpace

variable [CompleteSpace F]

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
  simp only [Lp.strongDualEquiv_apply, Subtype.forall]
  refine forall₂_congr fun ξ hξ ↦ ?_
  rw [integral_congr_ae (by
    filter_upwards [hκ.weightedOperatorL_toW1p_ae_eq i p ⟨ξ, hξ⟩] with z hz
    rw [hz])]

include hκ in
/-- For Hölder conjugate exponents `2 < r < ∞` and `r'`, the density in `L^{r'}` of a functional
on `Lʳ` that vanishes on the range of the weighted operator on `W1p F r` is square integrable. -/
private theorem memLp_two_strongDualEquiv_symm {r r' : ℝ≥0∞} [Fact (1 ≤ r)]
    [Fact (1 ≤ r')] [r'.HolderConjugate r] (hr : 2 < r) (hrt : r ≠ ∞) [UniformConvexSpace F]
    {Λ : StrongDual ℝ (Lp F r stripMeasure)}
    (hΛ : Λ ∈ (precomp ℝ ((Φ i).weightedOperatorL κ r)).ker) :
    MemLp ((Lp.strongDualEquiv ℝ stripMeasure r' r (ENNReal.one_lt_two.trans hr) hrt).symm Λ) 2
      stripMeasure := by
  obtain ⟨u, rfl⟩ :=
    (Lp.strongDualEquiv ℝ stripMeasure r' r (ENNReal.one_lt_two.trans hr) hrt).surjective Λ
  rw [hκ.strongDualEquiv_mem_ker_precomp_weightedOperatorL_iff] at hΛ
  rw [LinearIsometryEquiv.symm_apply_apply]
  let _ : InnerProductSpace ℝ F := .complexToReal
  have hη (z : ℝ × ℝ) (v : F) :
      u z v = (inner ℂ ((InnerProductSpace.toDual ℝ F).symm (u z)) v).re := by
    rw [← RCLike.re_to_complex, ← real_inner_eq_re_inner, InnerProductSpace.toDual_symm_apply]
  have hr't : r' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt r' r).2
    (ENNReal.one_lt_two.trans hr)).ne
  have hr'1 : 1 < r' := (ENNReal.HolderConjugate.lt_top_iff_one_lt r r').1 hrt.lt_top
  have hr'2 : r' ≤ 2 := ENNReal.HolderConjugate.le_two (p := r) hr.le
  refine memLp_toDual_symm_comp_iff.1 <|
    hκ.memLp_two_of_forall_integral_inner_weightedCoeff_eq_zero i
      (by rw [← ENNReal.coe_lt_coe, ENNReal.coe_toNNReal hr't]; exact_mod_cast hr'1)
      (by rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hr't]; exact_mod_cast hr'2)
      (memLp_toDual_symm_comp_iff.2 ?_) fun ξ hξ ↦ by simpa only [hη] using hΛ ξ hξ
  rw [ENNReal.coe_toNNReal hr't]
  exact Lp.memLp u

include hκ in
/-- The density in `L²` of a functional on `L²` that vanishes on the range of the weighted
operator on `H1 F` lies in every `Lᵖ`, `p ≠ 0`. -/
private theorem memLp_strongDualEquiv_two_symm [UniformConvexSpace F]
    {Λ : StrongDual ℝ (Lp F 2 stripMeasure)}
    (hΛ : Λ ∈ (precomp ℝ ((Φ i).weightedOperatorL κ 2)).ker) {s : ℝ≥0∞} (hs : s ≠ 0) :
    MemLp ((Lp.strongDualEquiv ℝ stripMeasure 2 2 ENNReal.one_lt_two
      ENNReal.ofNat_ne_top).symm Λ) s stripMeasure := by
  obtain ⟨u, rfl⟩ :=
    (Lp.strongDualEquiv ℝ stripMeasure 2 2 ENNReal.one_lt_two ENNReal.ofNat_ne_top).surjective Λ
  rw [ContinuousLinearMap.mem_ker_precomp_iff] at hΛ
  rw [LinearIsometryEquiv.symm_apply_apply]
  let _ : InnerProductSpace ℝ F := .complexToReal
  have hη (z : ℝ × ℝ) (v : F) :
      u z v = (inner ℂ ((InnerProductSpace.toDual ℝ F).symm (u z)) v).re := by
    rw [← RCLike.re_to_complex, ← real_inner_eq_re_inner, InnerProductSpace.toDual_symm_apply]
  exact memLp_toDual_symm_comp_iff.1 <|
    hκ.memLp_of_forall_integral_inner_weightedOperatorL_eq_zero i
      (memLp_toDual_symm_comp_iff.2 (Lp.memLp u))
      (fun ξ ↦ by simpa only [Lp.strongDualEquiv_apply, hη] using hΛ ξ) hs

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

include hκ in
/-- The density of a functional on `Lᵖ` that vanishes on the range of the weighted operator on
`W1p F p` gives, read in `L^{q'}`, a functional on `L^{p'}` that vanishes on the range of the
weighted operator on `W1p F p'`, provided that it lies in `L^{q'}`. -/
private theorem strongDualEquiv_toLp_mem_ker [UniformConvexSpace F]
    {p p' q q' : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p] [Fact (1 ≤ p')]
    [Fact (1 ≤ q')] [q'.HolderConjugate p'] (hp : 1 < p) (hpt : p ≠ ∞) (hp' : 1 < p')
    (hp't : p' ≠ ∞) {Λ : StrongDual ℝ (Lp F p stripMeasure)}
    (hΛ : Λ ∈ (precomp ℝ ((Φ i).weightedOperatorL κ p)).ker)
    (hu : MemLp ((Lp.strongDualEquiv ℝ stripMeasure q p hp hpt).symm Λ) q' stripMeasure) :
    Lp.strongDualEquiv ℝ stripMeasure q' p' hp' hp't (hu.toLp _) ∈
      (precomp ℝ ((Φ i).weightedOperatorL κ p')).ker := by
  refine hκ.strongDualEquiv_mem_ker_congr hp hpt hp' hp't hu.coeFn_toLp.symm ?_
  rwa [LinearIsometryEquiv.apply_symm_apply]

end CompleteSpace

variable {r : ℝ≥0∞} [Fact (1 ≤ r)]

include hκ in
/-- **Annihilators of the weighted operator on `W^{1,r}` and on `H¹`.** For an admissible weight
`κ` and `2 < r < ∞`, a linear equivalence between the continuous functionals on `Lʳ` that vanish
on the range of `(Φ i).weightedOperatorL κ r` and the continuous functionals on `L²` that vanish on
the range of `(Φ i).weightedOperatorL κ 2`. The density of the image of a functional is almost
everywhere equal to the density of the functional
(`coeFn_strongDualEquiv_symm_weightedAnnihilatorEquiv`), so the two functionals agree on every
function in both `Lʳ` and `L²` (`weightedAnnihilatorEquiv_apply_of_ae_eq`). -/
noncomputable def weightedAnnihilatorEquiv (hr : 2 < r) (hrt : r ≠ ∞) :
    (precomp ℝ ((Φ i).weightedOperatorL κ r) :
        StrongDual ℝ (Lp F r stripMeasure) →L[ℝ] StrongDual ℝ (W1p F r)).ker ≃ₗ[ℝ]
      (precomp ℝ ((Φ i).weightedOperatorL κ 2) :
        StrongDual ℝ (Lp F 2 stripMeasure) →L[ℝ] StrongDual ℝ (W1p F 2)).ker :=
  haveI := (Φ i).finiteDimensional
  haveI : UniformConvexSpace F := InnerProductSpace.uniformConvexSpace ℂ
  haveI : Fact (1 ≤ r.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ r⟩
  let ψ := Lp.strongDualEquiv (H := F) ℝ stripMeasure r.conjExponent r
    (ENNReal.one_lt_two.trans hr) hrt
  let ψ₂ := Lp.strongDualEquiv (H := F) ℝ stripMeasure 2 2 ENNReal.one_lt_two ENNReal.ofNat_ne_top
  Lp.linearEquivOfAEEq (f := ψ.symm.toLinearEquiv.toLinearMap ∘ₗ Submodule.subtype _)
    (g := ψ₂.symm.toLinearEquiv.toLinearMap ∘ₗ Submodule.subtype _)
    (ψ.symm.injective.comp Subtype.val_injective) (ψ₂.symm.injective.comp Subtype.val_injective)
    (fun Λ ↦
      have hu := hκ.memLp_two_strongDualEquiv_symm (r' := r.conjExponent) hr hrt Λ.property
      ⟨⟨_, hκ.strongDualEquiv_toLp_mem_ker _ hrt ENNReal.one_lt_two ENNReal.ofNat_ne_top
        Λ.property hu⟩, by
          simpa only [ψ, ψ₂, LinearMap.comp_apply, Submodule.coe_subtype,
            LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
            LinearIsometryEquiv.symm_apply_apply]
            using hu.coeFn_toLp⟩)
    (fun Λ ↦
      have hu := hκ.memLp_strongDualEquiv_two_symm Λ.property
        (zero_lt_one.trans_le (Fact.out : 1 ≤ r.conjExponent)).ne'
      ⟨⟨_, hκ.strongDualEquiv_toLp_mem_ker _ _ (ENNReal.one_lt_two.trans hr) hrt
        Λ.property hu⟩, by
          simpa only [ψ, ψ₂, LinearMap.comp_apply, Submodule.coe_subtype,
            LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
            LinearIsometryEquiv.symm_apply_apply]
            using hu.coeFn_toLp⟩)

variable [CompleteSpace F] [UniformConvexSpace F] [Fact (1 ≤ r.conjExponent)]

/-- The density in `L²` of the image of `Λ` under `weightedAnnihilatorEquiv` is almost everywhere
equal to the density of `Λ` in `L^{r'}`, `r' = r / (r - 1)`. -/
theorem coeFn_strongDualEquiv_symm_weightedAnnihilatorEquiv (hr : 2 < r) (hrt : r ≠ ∞)
    (Λ : (precomp ℝ ((Φ i).weightedOperatorL κ r) :
      StrongDual ℝ (Lp F r stripMeasure) →L[ℝ] StrongDual ℝ (W1p F r)).ker) :
    ((Lp.strongDualEquiv ℝ stripMeasure 2 2 ENNReal.one_lt_two ENNReal.ofNat_ne_top).symm
        (hκ.weightedAnnihilatorEquiv hr hrt Λ : StrongDual ℝ (Lp F 2 stripMeasure)) :
          ℝ × ℝ → StrongDual ℝ F) =ᵐ[stripMeasure]
      (Lp.strongDualEquiv ℝ stripMeasure r.conjExponent r (ENNReal.one_lt_two.trans hr) hrt).symm
        (Λ : StrongDual ℝ (Lp F r stripMeasure)) := by
  dsimp only [weightedAnnihilatorEquiv]
  exact Lp.coeFn_linearEquivOfAEEq (g := (Lp.strongDualEquiv (H := F) ℝ stripMeasure 2 2
    ENNReal.one_lt_two ENNReal.ofNat_ne_top).symm.toLinearEquiv.toLinearMap ∘ₗ
      Submodule.subtype _) ..

/-- The density in `L^{r'}`, `r' = r / (r - 1)`, of the image of `Λ` under the inverse of
`weightedAnnihilatorEquiv` is almost everywhere equal to the density of `Λ` in `L²`. -/
theorem coeFn_strongDualEquiv_symm_weightedAnnihilatorEquiv_symm (hr : 2 < r) (hrt : r ≠ ∞)
    (Λ : (precomp ℝ ((Φ i).weightedOperatorL κ 2) :
      StrongDual ℝ (Lp F 2 stripMeasure) →L[ℝ] StrongDual ℝ (W1p F 2)).ker) :
    ((Lp.strongDualEquiv ℝ stripMeasure r.conjExponent r (ENNReal.one_lt_two.trans hr) hrt).symm
        ((hκ.weightedAnnihilatorEquiv hr hrt).symm Λ : StrongDual ℝ (Lp F r stripMeasure)) :
          ℝ × ℝ → StrongDual ℝ F) =ᵐ[stripMeasure]
      (Lp.strongDualEquiv ℝ stripMeasure 2 2 ENNReal.one_lt_two ENNReal.ofNat_ne_top).symm
        (Λ : StrongDual ℝ (Lp F 2 stripMeasure)) := by
  simpa using (hκ.coeFn_strongDualEquiv_symm_weightedAnnihilatorEquiv hr hrt
    ((hκ.weightedAnnihilatorEquiv hr hrt).symm Λ)).symm

omit [CompleteSpace F] [UniformConvexSpace F] [Fact (1 ≤ r.conjExponent)] in
/-- The image of a functional `Λ` on `Lʳ` under `weightedAnnihilatorEquiv` agrees with `Λ` on every
function that lies both in `L²` and in `Lʳ`. -/
theorem weightedAnnihilatorEquiv_apply_of_ae_eq (hr : 2 < r) (hrt : r ≠ ∞)
    (Λ : (precomp ℝ ((Φ i).weightedOperatorL κ r) :
      StrongDual ℝ (Lp F r stripMeasure) →L[ℝ] StrongDual ℝ (W1p F r)).ker)
    {f₂ : Lp F 2 stripMeasure} {f : Lp F r stripMeasure}
    (h : (f₂ : ℝ × ℝ → F) =ᵐ[stripMeasure] f) :
    (hκ.weightedAnnihilatorEquiv hr hrt Λ : StrongDual ℝ (Lp F 2 stripMeasure)) f₂ =
      (Λ : StrongDual ℝ (Lp F r stripMeasure)) f := by
  have := (Φ i).finiteDimensional
  have : UniformConvexSpace F := InnerProductSpace.uniformConvexSpace ℂ
  have : Fact (1 ≤ r.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ r⟩
  rw [← Lp.integral_strongDualEquiv_symm_apply (p := 2) ENNReal.one_lt_two ENNReal.ofNat_ne_top,
    ← Lp.integral_strongDualEquiv_symm_apply (p := r.conjExponent) (ENNReal.one_lt_two.trans hr)
      hrt]
  refine integral_congr_ae ?_
  filter_upwards [hκ.coeFn_strongDualEquiv_symm_weightedAnnihilatorEquiv hr hrt Λ, h]
    with z h₁ h₂
  rw [h₁, h₂]

omit [CompleteSpace F] [UniformConvexSpace F] [Fact (1 ≤ r.conjExponent)] in
/-- The image of a functional `Λ` on `L²` under the inverse of `weightedAnnihilatorEquiv` agrees
with `Λ` on every function that lies both in `Lʳ` and in `L²`. -/
theorem weightedAnnihilatorEquiv_symm_apply_of_ae_eq (hr : 2 < r) (hrt : r ≠ ∞)
    (Λ : (precomp ℝ ((Φ i).weightedOperatorL κ 2) :
      StrongDual ℝ (Lp F 2 stripMeasure) →L[ℝ] StrongDual ℝ (W1p F 2)).ker)
    {f : Lp F r stripMeasure} {f₂ : Lp F 2 stripMeasure}
    (h : (f : ℝ × ℝ → F) =ᵐ[stripMeasure] f₂) :
    ((hκ.weightedAnnihilatorEquiv hr hrt).symm Λ : StrongDual ℝ (Lp F r stripMeasure)) f =
      (Λ : StrongDual ℝ (Lp F 2 stripMeasure)) f₂ := by
  simpa using (hκ.weightedAnnihilatorEquiv_apply_of_ae_eq hr hrt
    ((hκ.weightedAnnihilatorEquiv hr hrt).symm Λ) h.symm).symm

omit [CompleteSpace F] [UniformConvexSpace F] [Fact (1 ≤ r.conjExponent)] in
include hκ in
/-- **Square-integrable images of `W^{1,r}` sections lie in the range of the `H¹` operator.** For
an admissible weight `κ` and `2 < r < ∞`, if the image of `ζ ∈ W1p F r` under
`(Φ i).weightedOperatorL κ r` agrees almost everywhere with `η ∈ L²`, then `η` is the image of an
element of `W1p F 2` under `(Φ i).weightedOperatorL κ 2`. -/
theorem mem_range_weightedOperatorL_two_of_ae_eq (hr : 2 < r) (hrt : r ≠ ∞) (ζ : W1p F r)
    {η : Lp F 2 stripMeasure}
    (h : ((Φ i).weightedOperatorL κ r ζ : ℝ × ℝ → F) =ᵐ[stripMeasure] η) :
    η ∈ ((Φ i).weightedOperatorL κ 2).range := by
  have := (Φ i).finiteDimensional
  rw [← (hκ.isFredholm_weightedOperatorL i le_rfl ENNReal.ofNat_ne_top).isClosed_range
    |>.submodule_topologicalClosure_eq, Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero]
  intro φ hφ
  have hφ' : φ ∈ (precomp ℝ ((Φ i).weightedOperatorL κ 2) :
      StrongDual ℝ (Lp F 2 stripMeasure) →L[ℝ] StrongDual ℝ (W1p F 2)).ker :=
    ContinuousLinearMap.mem_ker_precomp_iff.2 fun ξ ↦ hφ _ (LinearMap.mem_range_self _ ξ)
  rw [← hκ.weightedAnnihilatorEquiv_symm_apply_of_ae_eq hr hrt ⟨φ, hφ'⟩ h]
  exact ContinuousLinearMap.mem_ker_precomp_iff.1 ((hκ.weightedAnnihilatorEquiv hr hrt).symm
    ⟨φ, hφ'⟩).property ζ

omit [CompleteSpace F] [UniformConvexSpace F] [Fact (1 ≤ r.conjExponent)] in
include hκ in
/-- **The cokernels of the weighted operator on `W^{1,r}` and on `H¹` have the same dimension**,
for an admissible weight and `2 < r < ∞`. -/
theorem finrank_quotient_range_weightedOperatorL_eq (hr : 2 < r) (hrt : r ≠ ∞) :
    Module.finrank ℝ (Lp F r stripMeasure ⧸ ((Φ i).weightedOperatorL κ r).range) =
      Module.finrank ℝ (Lp F 2 stripMeasure ⧸ ((Φ i).weightedOperatorL κ 2).range) := by
  have := (Φ i).finiteDimensional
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
