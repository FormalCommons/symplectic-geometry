/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Topology.Algebra.Module.ComplexSmulI

import Mathlib.Geometry.Manifold.VectorBundle.Hom
import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates

/-!
# The `J`-linear part of a family of maps into the tangent spaces

Let `J` be a smooth almost complex structure on a real manifold `M`, `G` a complex normed space,
and `C : G → T_x M` a real-linear map. Its `J`-linear part is `½ (C - J ∘ C ∘ i)`, with `i`
multiplication by `Complex.I` on `G` (`Complex.smulIEquiv G`). It is the continuous form of Tau
Ceti's `TauCeti.complexLinearPart` for `i` and `J` at `x`, written out because the tangent spaces
carry no norm. This file shows that it is complex linear for `J`
(`TauCeti.SmoothAlmostComplexStructure.inv_two_smul_sub_comp_smulIEquiv_apply_I_smul`), that a map
already complex linear for `J` is its own `J`-linear part
(`TauCeti.SmoothAlmostComplexStructure.inv_two_smul_sub_comp_smulIEquiv_eq_self`), and that for a
family `C x : G → T_(ι x) M` along a `Cⁿ` map `ι : X → M`, the `J`-linear part is `Cⁿ` in tangent
coordinates where `C` is (`ContMDiffAt.inTangentCoordinates_inv_two_smul_sub_comp_smulIEquiv`).
The last holds since `J` is smooth, so that composing with it keeps a family `Cⁿ` in tangent
coordinates (`ContMDiffAt.inTangentCoordinates_comp`).

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §2.2
-/

public section

noncomputable section

open Manifold
open scoped ContDiff

namespace TauCeti.SmoothAlmostComplexStructure

open ContinuousLinearMap

variable {E H M G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup G] [NormedSpace ℂ G] (J : SmoothAlmostComplexStructure I M)

/-- The `J`-linear part `½ (C - J ∘ C ∘ i)` of a real-linear map `C : G → T_x M` is complex linear
for `J`: it carries `Complex.I • v` to `J` of its value at `v`. -/
theorem inv_two_smul_sub_comp_smulIEquiv_apply_I_smul (x : M) (C : G →L[ℝ] TangentSpace I x)
    (v : G) :
    ((2⁻¹ : ℝ) • (C - (J.toEndomorphism x ∘L C) ∘L (Complex.smulIEquiv G : G →L[ℝ] G)))
        (Complex.I • v) =
      J.toEndomorphism x (((2⁻¹ : ℝ) •
        (C - (J.toEndomorphism x ∘L C) ∘L (Complex.smulIEquiv G : G →L[ℝ] G))) v) := by
  simp only [smul_apply, sub_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.smulIEquiv_apply, smul_smul, Complex.I_mul_I, map_smul, map_sub, J.apply_apply]
  rw [neg_one_smul, map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm]

/-- A real-linear map `C : G → T_x M` that is complex linear for `J` is its own `J`-linear part
`½ (C - J ∘ C ∘ i)`. -/
theorem inv_two_smul_sub_comp_smulIEquiv_eq_self {x : M} {C : G →L[ℝ] TangentSpace I x}
    (hC : ∀ v, C (Complex.I • v) = J.toEndomorphism x (C v)) :
    (2⁻¹ : ℝ) • (C - (J.toEndomorphism x ∘L C) ∘L (Complex.smulIEquiv G : G →L[ℝ] G)) = C := by
  ext v
  simp only [smul_apply, sub_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.smulIEquiv_apply, hC, J.apply_apply, sub_neg_eq_add]
  module

end TauCeti.SmoothAlmostComplexStructure

open TauCeti ContinuousLinearMap

/-- Let `J` be a smooth almost complex structure on `M` and `C x : G → T_(ι x) M` a family of
real-linear maps along a map `ι : X → M` that is `Cⁿ` at `x₀`. If `C` is `Cⁿ` at `x₀` when read in
tangent coordinates, then so is its `J`-linear part `x ↦ ½ (C x - J ∘ C x ∘ i)`. -/
theorem ContMDiffAt.inTangentCoordinates_inv_two_smul_sub_comp_smulIEquiv {n : ℕ∞}
    {E H M G X EX HX : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
    [ChartedSpace HX X] (J : SmoothAlmostComplexStructure I M) {ι : X → M} {f : X → G}
    {C : ∀ x, G →L[ℝ] TangentSpace I (ι x)} {x₀ : X} (hι : ContMDiffAt IX I n ι x₀)
    (hC : ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) n (inTangentCoordinates 𝓘(ℝ, G) I f ι C x₀) x₀) :
    ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) n
      (inTangentCoordinates 𝓘(ℝ, G) I f ι (fun x ↦ (2⁻¹ : ℝ) • (C x -
        (J.toEndomorphism (ι x) ∘L C x) ∘L (Complex.smulIEquiv G : G →L[ℝ] G))) x₀) x₀ := by
  have hJ : ContMDiffAt IX 𝓘(ℝ, E →L[ℝ] E) n
      (inTangentCoordinates I I ι ι (fun x ↦ J.toEndomorphism (ι x)) x₀) x₀ :=
    ((contMDiffAt_hom_bundle _).1 (((J.toEndomorphism.contMDiff (ι x₀)).of_le
      (by exact_mod_cast le_top)).comp x₀ hι)).2
  have hJC := (hJ.inTangentCoordinates_comp 𝓘(ℝ, G) hι.continuousAt hC
    ).inTangentCoordinates_clm_comp I
    (f' := f) (U := fun _ ↦ (Complex.smulIEquiv G : G →L[ℝ] G)) contMDiffAt_const
  -- Near `x₀`, each reading is the family composed with the tangent coordinate change.
  have hΩ : ∀ᶠ x in nhds x₀, ι x ∈ (chartAt H (ι x₀)).source :=
    hι.continuousAt.preimage_mem_nhds ((chartAt H (ι x₀)).open_source.mem_nhds
      (mem_chart_source H (ι x₀)))
  have hC' := hC.congr_of_eventuallyEq (hΩ.mono fun x hx ↦
    (SymplecticGeometry.inTangentCoordinates_eq_tangentCoordChange_comp I C hx).symm)
  have hJC' := hJC.congr_of_eventuallyEq (hΩ.mono fun x hx ↦
    (SymplecticGeometry.inTangentCoordinates_eq_tangentCoordChange_comp I
      (fun x ↦ (J.toEndomorphism (ι x) ∘L C x) ∘L (Complex.smulIEquiv G : G →L[ℝ] G)) hx).symm)
  refine ((contMDiffAt_const : ContMDiffAt IX 𝓘(ℝ, ℝ) n (fun _ ↦ (2⁻¹ : ℝ)) x₀).smul
    (hC'.sub hJC')).congr_of_eventuallyEq (hΩ.mono fun x hx ↦ ?_)
  rw [Pi.smul_apply', SymplecticGeometry.inTangentCoordinates_eq_tangentCoordChange_comp I _ hx]
  -- `tangentCoordChange` acts on `E`, and the families take values in `T_(ι x) M`, which is `E`
  -- only by definition, so `comp_smul` and `comp_sub` do not match these composites. Composing
  -- with the tangent coordinate change is the linear map `compL`, which commutes with both.
  exact ((compL ℝ G E E (tangentCoordChange I (ι x) (ι x₀) (ι x))).map_smul _ _).trans
    (congrArg _ ((compL ℝ G E E (tangentCoordChange I (ι x) (ι x₀) (ι x))).map_sub _ _))
