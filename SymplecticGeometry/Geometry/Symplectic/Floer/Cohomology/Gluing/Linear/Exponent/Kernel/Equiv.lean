/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Thickening.Regular.Sobolev.Weighted
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Exponent.Kernel.HigherExponent
import SymplecticGeometry.Geometry.Symplectic.Floer.Cohomology.Gluing.Linear.Exponent.Kernel.Regularity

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
  (`ThickenedTrajectory.IsAdmissibleWeight.coe_weightedKerEquiv_ae_eq`).
* `ThickenedTrajectory.IsAdmissibleWeight.finrank_ker_weightedOperatorL_eq`: the two kernels have
  the same dimension.

## Proof

By `IsAdmissibleWeight.exists_mem_H1_of_weightedOperatorL_eq_zero` (`Kernel/Regularity.lean`),
each element of the first kernel is almost everywhere equal to one of the second, which is
unique since an element of `Lp` is determined by its class. This gives a map, linear because the
class of a sum or a multiple is the sum or the multiple of the classes, and injective for the
same reason. By `IsAdmissibleWeight.exists_mem_W1p_of_weightedOperatorL_eq_zero`
(`Kernel/HigherExponent.lean`), each element of the second kernel is almost everywhere equal to
one of the first, so the map is onto.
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
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℝ F]

namespace IsAdmissibleWeight

variable {Φ : ∀ i, x.CylinderFrame i F} {κ : ℝ → ℝ} {δ : ℝ} (hκ : IsAdmissibleWeight Φ κ δ)
  {i : Fin (x.domain.length + 1)} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : 2 < r) (hrt : r ≠ ∞)

/-- The element of the kernel on `H1 F` that is almost everywhere equal to an element of the
kernel on `W1p F r`. -/
private noncomputable def toKerH1 (ζ : ((Φ i).weightedOperatorL κ r).ker) :
    ((Φ i).weightedOperatorL κ 2).ker :=
  ⟨(hκ.exists_mem_H1_of_weightedOperatorL_eq_zero hr hrt ζ.property).choose,
    (hκ.exists_mem_H1_of_weightedOperatorL_eq_zero hr hrt ζ.property).choose_spec.1⟩

private theorem toKerH1_ae_eq (ζ : ((Φ i).weightedOperatorL κ r).ker) :
    (((toKerH1 hκ hr hrt ζ : H1 F) : Lp (F × F × F) 2 stripMeasure)) =ᵐ[stripMeasure]
      ((ζ : W1p F r) : Lp (F × F × F) r stripMeasure) :=
  (hκ.exists_mem_H1_of_weightedOperatorL_eq_zero hr hrt ζ.property).choose_spec.2.2

omit [FiniteDimensional ℝ F] in
/-- Two elements of a kernel on `W1p F p` that are almost everywhere equal are equal. -/
private theorem ker_ext {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {a b : ((Φ i).weightedOperatorL κ p).ker}
    (h : ((a : W1p F p) : Lp (F × F × F) p stripMeasure) =ᵐ[stripMeasure]
      ((b : W1p F p) : Lp (F × F × F) p stripMeasure)) : a = b :=
  Subtype.ext (Subtype.ext (Lp.ext h))

/-- **The kernels of the weighted operator on `W^{1,r}` and on `H¹` agree.** For an admissible
weight `κ` and `2 < r < ∞`, the linear equivalence between the kernel of
`(Φ i).weightedOperatorL κ r` on `W1p F r` and that of `(Φ i).weightedOperatorL κ 2` on `H1 F`
that sends `ζ` to the element almost everywhere equal to it on the strip
(`coe_weightedKerEquiv_ae_eq`). -/
noncomputable def weightedKerEquiv :
    ((Φ i).weightedOperatorL κ r).ker ≃ₗ[ℝ]
      ((Φ i).weightedOperatorL κ 2).ker :=
  LinearEquiv.ofBijective
    { toFun := toKerH1 hκ hr hrt
      map_add' := fun ζ η ↦ ker_ext <| by
        filter_upwards [toKerH1_ae_eq hκ hr hrt (ζ + η), toKerH1_ae_eq hκ hr hrt ζ,
          toKerH1_ae_eq hκ hr hrt η,
          Lp.coeFn_add ((toKerH1 hκ hr hrt ζ : H1 F) : Lp (F × F × F) 2 stripMeasure)
            ((toKerH1 hκ hr hrt η : H1 F) : Lp (F × F × F) 2 stripMeasure),
          Lp.coeFn_add ((ζ : W1p F r) : Lp (F × F × F) r stripMeasure)
            ((η : W1p F r) : Lp (F × F × F) r stripMeasure)] with z h₀ h₁ h₂ h₃ h₄
        simp only [Submodule.coe_add] at h₀ h₃ h₄ ⊢
        rw [h₀, h₄, h₃, Pi.add_apply, Pi.add_apply, h₁, h₂]
      map_smul' := fun a ζ ↦ ker_ext <| by
        filter_upwards [toKerH1_ae_eq hκ hr hrt (a • ζ), toKerH1_ae_eq hκ hr hrt ζ,
          Lp.coeFn_smul a ((toKerH1 hκ hr hrt ζ : H1 F) : Lp (F × F × F) 2 stripMeasure),
          Lp.coeFn_smul a ((ζ : W1p F r) : Lp (F × F × F) r stripMeasure)] with z h₀ h₁ h₂ h₃
        simp only [Submodule.coe_smul, RingHom.id_apply] at h₀ h₂ h₃ ⊢
        rw [h₀, h₃, h₂, Pi.smul_apply, Pi.smul_apply, h₁] }
    ⟨fun ζ η hζη ↦ ker_ext <| (toKerH1_ae_eq hκ hr hrt ζ).symm.trans <| by
        have : toKerH1 hκ hr hrt ζ = toKerH1 hκ hr hrt η := hζη
        exact this ▸ toKerH1_ae_eq hκ hr hrt η,
      fun ζ ↦ by
        obtain ⟨ζ₀, -, -, h₂, ζᵣ, h0, hᵣ⟩ :=
          hκ.exists_mem_W1p_of_weightedOperatorL_eq_zero hr.le hrt ζ.property
        exact ⟨⟨ζᵣ, h0⟩, ker_ext <| (toKerH1_ae_eq hκ hr hrt _).trans (hᵣ.trans h₂.symm)⟩⟩

/-- The equivalence `weightedKerEquiv` sends an element of the kernel on `W1p F r` to an element
of the kernel on `H1 F` that is almost everywhere equal to it on the strip. -/
theorem coe_weightedKerEquiv_ae_eq (ζ : ((Φ i).weightedOperatorL κ r).ker) :
    ((hκ.weightedKerEquiv hr hrt ζ : H1 F) : Lp (F × F × F) 2 stripMeasure) =ᵐ[stripMeasure]
      ((ζ : W1p F r) : Lp (F × F × F) r stripMeasure) :=
  toKerH1_ae_eq hκ hr hrt ζ

/-- The inverse of `weightedKerEquiv` sends an element of the kernel on `H1 F` to an element of
the kernel on `W1p F r` that is almost everywhere equal to it on the strip. -/
theorem coe_weightedKerEquiv_symm_ae_eq (ζ : ((Φ i).weightedOperatorL κ 2).ker) :
    (((hκ.weightedKerEquiv hr hrt).symm ζ : W1p F r) : Lp (F × F × F) r stripMeasure)
      =ᵐ[stripMeasure] ((ζ : H1 F) : Lp (F × F × F) 2 stripMeasure) := by
  simpa using (hκ.coe_weightedKerEquiv_ae_eq hr hrt ((hκ.weightedKerEquiv hr hrt).symm ζ)).symm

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
