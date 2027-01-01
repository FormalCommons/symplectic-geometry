/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.Cylinder
import SymplecticGeometry.MeasureTheory.Function.LpSpace.AEEqEquiv
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Exponent.Kernel.HigherExponent
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted.KernelRegularity

/-!
# The kernels of the weighted cylinder operator on `W^{1,r}` and on `H¹` agree

Let `Φ i : x.CylinderFrame i F` be frames along the cylinders of a thickened Floer trajectory,
`κ` an admissible weight (`ThickenedTrajectory.IsAdmissibleWeight`) and `2 < r < ∞`. The spaces
`W1p F r` and `H1 F = W1p F 2` are subspaces of `Lʳ` and of `L²` of the strip, neither contained
in the other, but an element of the kernel of `(Φ i).weightedOperatorL κ r` and one of the kernel
of `(Φ i).weightedOperatorL κ 2` can be compared as functions on the strip, up to null sets. This
file shows that this identifies the two kernels.

## Main results

* `ThickenedTrajectory.IsAdmissibleWeight.weightedKerEquiv`: the linear equivalence between the
  kernel of `(Φ i).weightedOperatorL κ r` and that of `(Φ i).weightedOperatorL κ 2` that sends
  `ζ` to the element of `H1 F` equal to it almost everywhere on the strip
  (`ThickenedTrajectory.IsAdmissibleWeight.weightedKerEquiv_apply_eq_iff`).
* `ThickenedTrajectory.IsAdmissibleWeight.finrank_ker_weightedOperatorL_eq`: the two kernels have
  the same dimension.

## Proof

By `IsAdmissibleWeight.exists_mem_H1_of_weightedOperatorL_eq_zero`
(`Regular/Sobolev/Weighted/KernelRegularity.lean`), each element of the first kernel is almost
everywhere equal to one of the second, and by
`IsAdmissibleWeight.exists_mem_W1p_of_weightedOperatorL_eq_zero` (`Kernel/HigherExponent.lean`),
each element of the second kernel is almost everywhere equal to one of the first. The two kernels
embed linearly and injectively into `Lʳ` and `L²`, so `MeasureTheory.Lp.linearEquivOfAEEq`
(`MeasureTheory/Function/LpSpace/AEEqEquiv.lean`) gives the equivalence.
-/

public section

open MeasureTheory TauCeti TauCeti.CylinderSobolev
open TauCeti.StripSobolev (stripMeasure)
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
  {i : Fin (x.domain.length + 1)} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hrt : r ≠ ∞)

include hκ hr hrt in
/-- **The kernels of the weighted operator on `W^{1,r}` and on `H¹` agree.** For an admissible
weight `κ` and `2 < r < ∞`, the linear equivalence between the kernel of
`(Φ i).weightedOperatorL κ r` on `W1p F r` and that of `(Φ i).weightedOperatorL κ 2` on `H1 F`
that sends `ζ` to the element almost everywhere equal to it on the strip
(`weightedKerEquiv_apply_eq_iff`). -/
noncomputable def weightedKerEquiv :
    ((Φ i).weightedOperatorL κ r).ker ≃ₗ[ℝ]
      ((Φ i).weightedOperatorL κ 2).ker :=
  Lp.linearEquivOfAEEq (M := ((Φ i).weightedOperatorL κ r).ker)
    (N := ((Φ i).weightedOperatorL κ 2).ker)
    (f := (W1p F r).subtype ∘ₗ ((Φ i).weightedOperatorL κ r).ker.subtype)
    (g := (H1 F).subtype ∘ₗ ((Φ i).weightedOperatorL κ 2).ker.subtype)
    (Subtype.val_injective.comp Subtype.val_injective)
    (Subtype.val_injective.comp Subtype.val_injective)
    (fun ζ ↦ by
      have := (Φ i).finiteDimensional
      obtain ⟨ζ₂, h0, -, h⟩ := hκ.exists_mem_H1_of_weightedOperatorL_eq_zero hr hrt ζ.property
      exact ⟨⟨ζ₂, h0⟩, h⟩)
    (fun ζ ↦ by
      obtain ⟨ζ₀, -, -, h₂, ζᵣ, h0, hᵣ⟩ :=
        hκ.exists_mem_W1p_of_weightedOperatorL_eq_zero hr.le hrt ζ.property
      exact ⟨⟨ζᵣ, h0⟩, hᵣ.trans h₂.symm⟩)

/-- `weightedKerEquiv` sends `ζ` in the kernel on `W1p F r` to `η` in the kernel on `H1 F` exactly
when `η` and `ζ` are almost everywhere equal on the strip. -/
theorem weightedKerEquiv_apply_eq_iff {ζ : ((Φ i).weightedOperatorL κ r).ker}
    {η : ((Φ i).weightedOperatorL κ 2).ker} :
    hκ.weightedKerEquiv hr hrt ζ = η ↔
      ((η : H1 F) : Lp (F × F × F) 2 stripMeasure) =ᵐ[stripMeasure]
        ((ζ : W1p F r) : Lp (F × F × F) r stripMeasure) :=
  Lp.linearEquivOfAEEq_apply_eq_iff ..

/-- The inverse of `weightedKerEquiv` sends `η` in the kernel on `H1 F` to `ζ` in the kernel on
`W1p F r` exactly when `ζ` and `η` are almost everywhere equal on the strip. -/
theorem weightedKerEquiv_symm_apply_eq_iff {ζ : ((Φ i).weightedOperatorL κ r).ker}
    {η : ((Φ i).weightedOperatorL κ 2).ker} :
    (hκ.weightedKerEquiv hr hrt).symm η = ζ ↔
      ((ζ : W1p F r) : Lp (F × F × F) r stripMeasure) =ᵐ[stripMeasure]
        ((η : H1 F) : Lp (F × F × F) 2 stripMeasure) :=
  Lp.linearEquivOfAEEq_symm_apply_eq_iff ..

/-- The equivalence `weightedKerEquiv` sends an element of the kernel on `W1p F r` to an element
of the kernel on `H1 F` that is almost everywhere equal to it on the strip. -/
theorem coe_weightedKerEquiv_ae_eq (ζ : ((Φ i).weightedOperatorL κ r).ker) :
    ((hκ.weightedKerEquiv hr hrt ζ : H1 F) : Lp (F × F × F) 2 stripMeasure) =ᵐ[stripMeasure]
      ((ζ : W1p F r) : Lp (F × F × F) r stripMeasure) :=
  (hκ.weightedKerEquiv_apply_eq_iff hr hrt).1 rfl

/-- The inverse of `weightedKerEquiv` sends an element of the kernel on `H1 F` to an element of
the kernel on `W1p F r` that is almost everywhere equal to it on the strip. -/
theorem coe_weightedKerEquiv_symm_ae_eq (ζ : ((Φ i).weightedOperatorL κ 2).ker) :
    (((hκ.weightedKerEquiv hr hrt).symm ζ : W1p F r) : Lp (F × F × F) r stripMeasure)
      =ᵐ[stripMeasure] ((ζ : H1 F) : Lp (F × F × F) 2 stripMeasure) :=
  (hκ.weightedKerEquiv_symm_apply_eq_iff hr hrt).1 rfl

include hκ hr hrt in
/-- **The kernels of the weighted operator on `W^{1,r}` and on `H¹` have the same dimension**,
for an admissible weight and `2 < r < ∞`. -/
theorem finrank_ker_weightedOperatorL_eq :
    Module.finrank ℝ (((Φ i).weightedOperatorL κ r).ker) =
      Module.finrank ℝ (((Φ i).weightedOperatorL κ 2).ker) :=
  (hκ.weightedKerEquiv hr hrt).finrank_eq

end IsAdmissibleWeight

end ThickenedTrajectory

end Floer

end SymplecticGeometry

end
