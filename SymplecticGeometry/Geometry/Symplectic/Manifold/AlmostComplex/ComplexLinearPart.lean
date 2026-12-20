/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
public import TauCeti.LinearAlgebra.Complex.LinearPart

import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.LinearAlgebra.Complex.Module
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Trivialization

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

The same holds for the `J`-antilinear part `½ (L + J ∘ L ∘ j)` of Tau Ceti's
`TauCeti.complexAntilinearPart`, for a family `L y : V → T_y M` and any endomorphism `j` of a
finite-dimensional space `V`, read in the trivialization of the tangent bundle at a fixed point
`y₀` on the chart source there
(`SmoothAlmostComplexStructure.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart`):
there `J` is read through Tau Ceti's `Bundle.Trivialization.almostComplexCoordinates`, which is
smooth on the base set of the trivialization.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  §2.2
-/

public section

noncomputable section

open Bundle Manifold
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
    Complex.smulIEquiv_apply, Complex.I_smul_I_smul, map_smul, map_sub, J.apply_apply]
  rw [map_neg, map_neg, sub_neg_eq_add, sub_neg_eq_add, add_comm]

/-- A real-linear map `C : G → T_x M` that is complex linear for `J` is its own `J`-linear part
`½ (C - J ∘ C ∘ i)`. -/
theorem inv_two_smul_sub_comp_smulIEquiv_eq_self {x : M} {C : G →L[ℝ] TangentSpace I x}
    (hC : ∀ v, C (Complex.I • v) = J.toEndomorphism x (C v)) :
    (2⁻¹ : ℝ) • (C - (J.toEndomorphism x ∘L C) ∘L (Complex.smulIEquiv G : G →L[ℝ] G)) = C := by
  ext v
  simp only [smul_apply, sub_apply, comp_apply, ContinuousLinearEquiv.coe_coe,
    Complex.smulIEquiv_apply, hC, J.apply_apply, sub_neg_eq_add]
  module

/-- Let `V` be a real normed space of finite dimension with an endomorphism `j`, and
`L y : V → T_y M` a family of real-linear maps. If the reading
`y ↦ T_{y₀}(y) ∘ L y` of `L` in the trivialization of the tangent bundle of `M` at `y₀` is `Cⁿ`
on a subset `s` of the chart source at `y₀`, then so is the reading of the complex-antilinear
part `½ (L y + J y ∘ L y ∘ j)` of `L y` for `j` and `J` at `y`
(`TauCeti.complexAntilinearPart`). -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : V →ₗ[ℝ] V)
    {L : ∀ y : M, V →ₗ[ℝ] TangentSpace I y} {n : ℕ∞} {y₀ : M} {s : Set M}
    (hs : s ⊆ (chartAt H y₀).source)
    (hL : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] E) n
      (fun y ↦ (trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y ∘L
        LinearMap.toContinuousLinearMap (L y)) s) :
    ContMDiffOn I 𝓘(ℝ, V →L[ℝ] E) n
      (fun y ↦ (trivializationAt E (TangentSpace I) y₀).continuousLinearMapAt ℝ y ∘L
        LinearMap.toContinuousLinearMap
          (complexAntilinearPart j (J.almostComplexStructureAt y).toLinearMap (L y))) s := by
  -- On `s`, the reading is `½ (R y + J' y ∘ R y ∘ j)`, with `R` the reading of `L` and `J'` the
  -- reading of `J` in the same trivialization, which is smooth on its base set.
  have hJ := ((trivializationAt E (TangentSpace I) y₀).contMDiffOn_almostComplexCoordinates
    (J.toContMDiff n)).mono (hs.trans_eq (by simp))
  refine ((contMDiffOn_const (I' := 𝓘(ℝ)) (c := (2⁻¹ : ℝ))).smul (hL.add
    ((hJ.clm_comp hL).clm_comp (contMDiffOn_const (c := LinearMap.toContinuousLinearMap j))))).congr
    fun y hy ↦ ?_
  have hy' : y ∈ (trivializationAt E (TangentSpace I) y₀).baseSet := by simpa using hs hy
  ext v
  simp [Trivialization.almostComplexCoordinates_apply, -Trivialization.continuousLinearMapAt_apply,
    Trivialization.symmL_continuousLinearMapAt _ hy']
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
  refine ((contMDiffAt_const : ContMDiffAt IX 𝓘(ℝ, ℝ) n (fun _ ↦ (2⁻¹ : ℝ)) x₀).smul
    (hC.sub hJC)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (inCoordinates_smul _ _).trans (congrArg _ (inCoordinates_sub _ _))
