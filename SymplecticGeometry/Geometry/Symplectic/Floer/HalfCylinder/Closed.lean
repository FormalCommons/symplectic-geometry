/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Symplectic.Floer.Manifold.Reflection
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.MeasureTheory.Integral.Lebesgue.Strip

/-!
# The reflection of a finite-energy Floer half-cylinder

This file is a part of Tau Ceti's file `TauCeti/Geometry/Symplectic/Floer/HalfCylinder/Closed.lean`,
as of the commit `ee9a02b7a0` of Tau Ceti, the version that this library is pinned to. It contains
one step of the proof of Tau Ceti's theorem
`exists_mem_periodicSolutions_tendstoUniformly_atBot_of_floer_of_cylindrical`, in the namespace
`TauCeti.SmoothTwoForm.IsNondegenerate`, and not that theorem itself, which the library takes from
Tau Ceti:

* `TauCeti.SmoothTwoForm.IsNondegenerate.halfCylinder_comp_neg`: the reflection
  `v(s, t) = u(-s, -t)` of a `C³` finite-energy Floer half-cylinder `(-∞, a) × ℝ` for `H_t dt` and
  `J_t`, of period one in `t`, is a `C³` finite-energy Floer half-cylinder `(-a, ∞) × ℝ` for the
  reflected data `H∨_t = -H_{-t}` and `J∨_t = J_{-t}`.

It is stated under its Tau Ceti name and namespace, with Tau Ceti's statement, proof and
docstring. The changes are these: it is public, where Tau Ceti's is `private`, since
`SymplecticGeometry/Geometry/Symplectic/Floer/Moduli/Limit/EndGradient.lean` uses it; and the
variables are declared without the typeclasses `FiniteDimensional ℝ E`, `I.Boundaryless` and
`CompactSpace M`, which Tau Ceti's file declares for its other results and omits from this one;
more generally, the file keeps only the variables and the imports that this lemma needs, and so
leaves out Tau Ceti's variables `F` and `e` and its `omit … in` line.
Because of the first change, a move of Tau Ceti past this commit keeps this file: it can be
deleted only once Tau Ceti makes this declaration public.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on finite-energy Floer trajectories and their limits at
  nondegenerate orbits.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., Section 4.6,
  on bubbling off finitely many points.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E HM M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace HM] {I : ModelWithCorners ℝ E HM} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {H : ℝ → M → ℝ}
  {J : ℝ → (x : M) → AlmostComplexStructure (TangentSpace I x)} {u : ℝ × ℝ → M} {a : ℝ}

/-- The reflection `v(s, t) = u(-s, -t)` of a `C³` finite-energy Floer half-cylinder
`(-∞, a) × ℝ` for `H_t dt` and `J_t`, of period one in `t`, is a `C³` finite-energy Floer
half-cylinder `(-a, ∞) × ℝ` of period one in `t`, for the reflected data `H∨_t = -H_{-t}` and
`J∨_t = J_{-t}`. -/
theorem halfCylinder_comp_neg (hHper : Periodic H 1)
    (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 u (Iio a ×ˢ univ))
    (hper : ∀ s, s < a → Periodic (fun t ↦ u (s, t)) 1)
    (hfl : ∀ z ∈ Iio a ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J z.2 (u z)) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).toLinearMap)
    (hE : ∫⁻ z in Iio a ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 3 (fun w ↦ u (-w)) (Ioi (-a) ×ˢ univ) ∧
      (∀ s, -a < s → Periodic (fun t ↦ u (-(s, t))) 1) ∧
      (∀ z ∈ Ioi (-a) ×ˢ univ, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J (-z.2) (u (-z))) (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun w x ↦ -H (-w.2) x)
          (fun w ↦ u (-w)) z).toLinearMap) ∧
      ∫⁻ z in Ioi (-a) ×ˢ Icc 0 1, ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0)
        (fun w x ↦ -H (-w.2) x) (fun w ↦ u (-w)) z) ≠ ⊤ := by
  have hmem {z : ℝ × ℝ} (hz : z ∈ Ioi (-a) ×ˢ (univ : Set ℝ)) : -z ∈ Iio a ×ˢ (univ : Set ℝ) :=
    ⟨neg_lt.1 hz.1, mem_univ _⟩
  refine ⟨hu.comp contDiff_neg.contMDiff.contMDiffOn fun z hz ↦ hmem hz,
    fun s hs t ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · simp only [Prod.neg_mk, neg_add', (hper (-s) (neg_lt.1 hs)).sub_eq]
  · exact (ω.isComplexLinearMap_perturbedMFDeriv_comp_neg_iff u z _ (fun _ _ ↦ neg_zero.symm)
      fun _ _ ↦ rfl).2 (hfl (-z) (hmem hz))
  -- The reflection carries `(-a, ∞) × [0, 1]` to `(-∞, a) × [-1, 0]`, and by periodicity the
  -- energy over `(-∞, a) × [-1, 0]` is the energy over `(-∞, a) × [0, 1]`.
  have hset : Ioi (-a) ×ˢ Icc (0 : ℝ) 1 =
      (fun w ↦ -w) ⁻¹' (Iio a ×ˢ ((· + (1 : ℝ)) ⁻¹' Icc 0 1)) := by
    ext ⟨s, t⟩
    simp only [mem_prod, mem_Ioi, mem_Icc, mem_preimage, Prod.neg_mk, mem_Iio, neg_lt]
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;> exact ⟨h₁, by linarith, by linarith⟩
  rw [hset, ω.lintegral_floerEnergyDensity_comp_neg (Ks := fun _ _ ↦ 0) (Kt := fun w ↦ H w.2)
      (Ks' := fun _ _ ↦ 0) (Kt' := fun w x ↦ -H (-w.2) x) u _ (fun _ _ ↦ neg_zero.symm)
      fun _ _ ↦ rfl]
  have h := setLIntegral_prod_preimage_add_eq_of_periodic (μ := volume) (c := 1)
    (g := fun z ↦ ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z))
    measurableSet_Iio
    (fun s hs t ↦ by rw [ω.floerEnergyDensity_add_one_of_isOpen hHper isOpen_Iio hper hs t])
    (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
  rw [← Measure.volume_eq_prod] at h
  rwa [h]

end TauCeti.SmoothTwoForm.IsNondegenerate
