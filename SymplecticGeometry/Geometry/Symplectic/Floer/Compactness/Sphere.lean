/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Analysis.Complex.RealChart
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
public import TauCeti.Geometry.Symplectic.Floer.Manifold
import TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Regularity
import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic.OnePoint

/-!
# A holomorphic plane that is holomorphic at infinity is a pseudoholomorphic sphere

Let `v : ℝ × ℝ → M` be a `C¹` map of the plane, holomorphic for a smooth almost complex structure
`J₀` on `M`, that is, a solution of the Floer equation with zero perturbation and the structure
`J₀`. Read `v` in the chart at infinity of the Riemann sphere, as `y ↦ v(y⁻¹)`, and fill the point
`0` with a point `q`. If this filled map is smooth and `J₀`-holomorphic at `0`, then the map
`V : OnePoint ℂ → M` equal to `v` on the plane, read in the real coordinates
`Complex.equivRealProdCLM`, and to `q` at `∞`, is smooth and pseudoholomorphic for the complex
structure of the Riemann sphere and `J₀`
(`TauCeti.SmoothTwoForm.exists_contMDiff_isPseudoholomorphic_onePoint_of_contMDiffAt_inv`).

Both properties are tested in the two charts of the Riemann sphere
(`TauCeti.contMDiff_onePoint_iff`,
`TauCeti.isPseudoholomorphic_onePoint_iff`). On the plane, a `C¹` `J₀`-holomorphic map is smooth
(`TauCeti.SmoothTwoForm.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero`); at `∞` the
hypotheses give what is needed. A map of the plane is `J₀`-holomorphic at a point exactly when it is
differentiable there and its derivative, the perturbed derivative with zero data, is complex linear
(`TauCeti.SmoothTwoForm.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero`).

The proof of the extension follows the end of the proof of Tau Ceti's
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_tendsto_cocompact_and_contMDiff_onePoint`
(`TauCeti.Geometry.Symplectic.Floer.Compactness.Sphere`), which builds the same sphere once the
singularity at infinity is removed, and the end of the proof of
`TauCeti.SmoothTwoForm.IsNondegenerate.exists_contMDiff_isPseudoholomorphic_onePoint`, for the
plane chart. Here the behaviour at infinity is a hypothesis, so no removal of singularities, and
neither tameness nor compactness of `M`, is needed.

## Main results

* `TauCeti.SmoothTwoForm.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero`:
  pseudoholomorphicity of a map of the plane at a point, in terms of the perturbed derivative.
* `TauCeti.SmoothTwoForm.exists_contMDiff_isPseudoholomorphic_onePoint_of_contMDiffAt_inv`: a
  holomorphic plane that is smooth and holomorphic in the chart at infinity extends to a smooth
  pseudoholomorphic sphere.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Section 4.5 (removal of singularities).
-/

public section

open Complex Function OnePoint
open scoped Manifold TauCeti.ComplexManifold

namespace TauCeti.SmoothTwoForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {J₀ : SmoothAlmostComplexStructure I M}

/-- A map `u` of the plane is `J₀`-holomorphic at `z` exactly when it is differentiable at `z` and
its perturbed derivative with zero data, which is its derivative, is complex linear for the
standard complex structure of the plane and `J₀`. The two-form `ω` occurs only in
`SmoothTwoForm.perturbedMFDeriv`, so it is explicit. -/
theorem isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero
    (ω : SmoothTwoForm I M) {u : ℝ × ℝ → M} {z : ℝ × ℝ} :
    IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ u z ↔
      MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I u z ∧
        IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J₀.almostComplexStructureAt (u z))
          (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) u z).toLinearMap := by
  rw [perturbedMFDeriv_zero, ← SmoothAlmostComplexStructure.product_almostComplexStructureAt]
  exact ⟨fun hu ↦ ⟨hu.mdifferentiableAt, hu.mfderiv_isComplexLinear⟩, fun ⟨hd, hlin⟩ ↦
    isPseudoholomorphicAt_iff_isComplexLinearMap.2 ⟨_, hd.hasMFDerivAt, hlin⟩⟩

variable [FiniteDimensional ℝ E] [I.Boundaryless]

/-- **A holomorphic plane that is holomorphic at infinity is a pseudoholomorphic sphere.** Let
`v : ℝ × ℝ → M` be a `C¹` map, holomorphic for `J₀`, and let `q ∈ M`. Suppose that the map
`y ↦ v(y⁻¹)` of the chart at infinity, filled with `q` at `0`, is smooth and `J₀`-holomorphic at
`0`. Then the map `V` of the Riemann sphere `OnePoint ℂ` into `M` which is `v` on the plane, read in
the real coordinates `Complex.equivRealProdCLM`, and `q` at `∞`, is smooth and pseudoholomorphic
for the complex structure of the Riemann sphere and `J₀`. -/
theorem exists_contMDiff_isPseudoholomorphic_onePoint_of_contMDiffAt_inv {v : ℝ × ℝ → M} {q : M}
    (hv : ContMDiff 𝓘(ℝ, ℝ × ℝ) I 1 v)
    (hhol : ∀ y, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (v y))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0) v y).toLinearMap)
    (hg : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞)
      (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) 0)
    (hgh : IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J₀.almostComplexStructureAt (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q 0))
      (ω.perturbedMFDeriv (fun _ _ ↦ 0) (fun _ _ ↦ 0)
        (update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q) 0).toLinearMap) :
    ∃ V : OnePoint ℂ → M, (∀ z : ℂ, V z = v (equivRealProdCLM z)) ∧ V ∞ = q ∧
      ContMDiff 𝓘(ℝ, ℂ) I (⊤ : ℕ∞) V ∧
      IsPseudoholomorphic (SmoothAlmostComplexStructure.ofComplexManifold ℂ (OnePoint ℂ)) J₀ V := by
  -- On the plane, the `C¹` `J₀`-holomorphic map `v` is smooth.
  have hvs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) v := contMDiffOn_univ.1 <|
    ω.contMDiffOn_of_isComplexLinearMap_perturbedMFDeriv_zero J₀ isOpen_univ
      hv.contMDiffOn fun y _ ↦ hhol y
  set g : ℝ × ℝ → M := update (fun y ↦ v (Complex.realChart (fun ζ ↦ ζ⁻¹) y)) 0 q
  -- In the inverted chart of the Riemann sphere, the extension of `v` by `q` at `∞` is the filled
  -- map `g` read in complex coordinates.
  have hgc : (fun x : OnePoint ℂ ↦ x.elim q fun z ↦ v (equivRealProdCLM z)) ∘ invChart.symm =
      g ∘ equivRealProdCLM := by
    funext z
    rcases eq_or_ne z 0 with rfl | hz
    · simp only [comp_apply, invChart_symm_zero, elim_infty, map_zero, g, update_self]
    · have hz' : equivRealProdCLM z ≠ 0 := (map_ne_zero_iff _ equivRealProdCLM.injective).2 hz
      simp only [comp_apply, invChart_symm_of_ne_zero hz, elim_some, g, update_of_ne hz',
        Complex.realChart_apply, ContinuousLinearEquiv.symm_apply_apply]
  have hg₀ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I (⊤ : ℕ∞) g (equivRealProdCLM 0) := by
    rwa [map_zero]
  have hgh₀ : IsPseudoholomorphicAt (SmoothAlmostComplexStructure.product ℝ) J₀ g
      (equivRealProdCLM 0) := by
    rw [map_zero]
    exact ω.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero.2
      ⟨hg.mdifferentiableAt (by simp), hgh⟩
  have hRs : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) (⊤ : ℕ∞) equivRealProdCLM :=
    equivRealProdCLM.contDiff.contMDiff
  have hRe := isPseudoholomorphic_iff.1 isPseudoholomorphic_equivRealProdCLM
  exact ⟨fun x ↦ x.elim q fun z ↦ v (equivRealProdCLM z), fun _ ↦ rfl, rfl,
    contMDiff_onePoint_iff.2 ⟨hvs.comp hRs, hgc ▸ hg₀.comp 0 (hRs 0)⟩,
    isPseudoholomorphic_onePoint_iff.2
      ⟨isPseudoholomorphic_iff.2 fun z ↦
        (ω.isPseudoholomorphicAt_iff_isComplexLinearMap_perturbedMFDeriv_zero.2
          ⟨(hvs _).mdifferentiableAt (by simp), hhol _⟩).comp (hRe z),
        hgc ▸ hgh₀.comp (hRe 0)⟩⟩

end TauCeti.SmoothTwoForm

end
