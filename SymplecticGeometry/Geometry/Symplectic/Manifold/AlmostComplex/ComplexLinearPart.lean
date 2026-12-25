/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import SymplecticGeometry.Analysis.Normed.Operator.ComplexLinearPart

import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Trivialization

/-!
# The `J`-linear part of a family of maps into the tangent spaces

Let `J` be a smooth almost complex structure on a real manifold `M`, `G` a complex normed space,
and `C : G → T_x M` a real-linear map. Its `J`-linear part is `½ (C - J ∘ C ∘ i)`, with `i`
multiplication by `Complex.I` on `G` (`Complex.smulIEquiv G`). It is Tau Ceti's
`TauCeti.complexLinearPart` for `i` and `J` at `x`, applied to `C` and written as a continuous
linear map, so Tau Ceti's `TauCeti.isComplexLinear_complexLinearPart` and
`TauCeti.IsComplexLinear.complexLinearPart_eq` say that it is complex linear for `J` and that a
map already complex linear for `J` is its own `J`-linear part. This file shows that for a family
`C x : G → T_(ι x) M` along a `Cⁿ` map `ι : X → M`, the `J`-linear part is `Cⁿ` in tangent
coordinates where `C` is (`ContMDiffAt.inTangentCoordinates_inv_two_smul_sub_comp_smulIEquiv`).
The same holds for a family `j x : T_(ι x) M → T_(ι x) M` along `ι` in place of `J`, where `j`
is itself `Cⁿ` in tangent coordinates
(`ContMDiffAt.inTangentCoordinates_inv_two_smul_sub_comp_comp_smulIEquiv`), since composing with
`j` then keeps a family `Cⁿ` in tangent coordinates (`ContMDiffAt.inTangentCoordinates_comp`).

The same holds for the `J`-antilinear part `½ (L + J ∘ L ∘ j)` of Tau Ceti's
`TauCeti.complexAntilinearPart`, for a family `L y : V → T_y M` and any endomorphism `j` of a
finite-dimensional space `V`, read in a trivialization of the tangent bundle from its atlas, on
the base set of that trivialization
(`SmoothAlmostComplexStructure.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart`):
there `J` is read through Tau Ceti's `Bundle.Trivialization.almostComplexCoordinates`, which is
smooth on that base set. More generally this holds for a family `L p : V → T_(f p) M` along a
map `f : N → M`, within a set at a point that `f` sends into that base set, where `f` and the
family are `Cⁿ`. In the namespace `SmoothAlmostComplexStructure`, this is
`contMDiffWithinAt_continuousLinearMapAt_comp_complexAntilinearPart_comp`, and its forms on a set
that `f` maps into that base set and at a point follow from it
(`contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_comp`,
`contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp`).

For smooth almost complex structures on two manifolds, the continuous antilinear-part operator
`TauCeti.complexAntilinearPartContinuousLinearMap` for their endomorphisms at two points, applied
to a continuous map between the tangent spaces there, is Tau Ceti's algebraic
`TauCeti.complexAntilinearPart` for the pointwise almost complex structures
(`SmoothAlmostComplexStructure.complexAntilinearPartContinuousLinearMap_toEndomorphism_apply`).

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

/-- Let `V` be a real normed space of finite dimension with an endomorphism `j`, `f : N → M` a
map that is `Cⁿ` within a set `s` at `x` and sends `x` into the base set of a trivialization `e`
of the tangent bundle of `M` from its atlas, and `L p : V → T_{f p} M` a family of real-linear
maps along `f`. If the reading `p ↦ e(f p) ∘ L p` of `L` in `e` is `Cⁿ` within `s` at `x`, then so
is the reading of the complex-antilinear part `½ (L p + J (f p) ∘ L p ∘ j)` of `L p` for `j` and
`J` at `f p` (`TauCeti.complexAntilinearPart`). -/
theorem contMDiffWithinAt_continuousLinearMapAt_comp_complexAntilinearPart_comp {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : V →ₗ[ℝ] V)
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : ℕ∞}
    {f : N → M} {s : Set N} {x : N} (hf : ContMDiffWithinAt IN I n f s x)
    {L : ∀ p : N, V →ₗ[ℝ] TangentSpace I (f p)}
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (hx : f x ∈ e.baseSet)
    (hL : ContMDiffWithinAt IN 𝓘(ℝ, V →L[ℝ] E) n
      (fun p ↦ e.continuousLinearMapAt ℝ (f p) ∘L LinearMap.toContinuousLinearMap (L p)) s x) :
    ContMDiffWithinAt IN 𝓘(ℝ, V →L[ℝ] E) n
      (fun p ↦ e.continuousLinearMapAt ℝ (f p) ∘L LinearMap.toContinuousLinearMap
        (complexAntilinearPart j (J.almostComplexStructureAt (f p)).toLinearMap (L p))) s x := by
  -- Near `x` in `s`, the reading is `½ (R p + J' (f p) ∘ R p ∘ j)`, with `R` the reading of `L`
  -- and `J'` the reading of `J` in the same trivialization, which is smooth on its base set.
  have hJ := ((e.contMDiffOn_almostComplexCoordinates (J.toContMDiff n)).contMDiffAt
    (e.open_baseSet.mem_nhds hx)).comp_contMDiffWithinAt x hf
  refine ((contMDiffWithinAt_const (I' := 𝓘(ℝ)) (c := (2⁻¹ : ℝ))).smul (hL.add
    ((hJ.clm_comp hL).clm_comp
      (contMDiffWithinAt_const (c := LinearMap.toContinuousLinearMap j))))).congr_of_eventuallyEq
    ?_ ?_
  · filter_upwards [hf.continuousWithinAt.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx)]
      with p hp
    ext v
    simp [Trivialization.almostComplexCoordinates_apply,
      -Trivialization.continuousLinearMapAt_apply, Trivialization.symmL_continuousLinearMapAt _ hp]
  · ext v
    simp [Trivialization.almostComplexCoordinates_apply,
      -Trivialization.continuousLinearMapAt_apply, Trivialization.symmL_continuousLinearMapAt _ hx]

/-- Let `V` be a real normed space of finite dimension with an endomorphism `j`, `f : N → M` a
`Cⁿ` map on a set `s` that maps `s` into the base set of a trivialization `e` of the tangent
bundle of `M` from its atlas, and `L p : V → T_{f p} M` a family of real-linear maps along `f`.
If the reading `p ↦ e(f p) ∘ L p` of `L` in `e` is `Cⁿ` on `s`, then so is the reading of the
complex-antilinear part `½ (L p + J (f p) ∘ L p ∘ j)` of `L p` for `j` and `J` at `f p`
(`TauCeti.complexAntilinearPart`). -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_comp {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : V →ₗ[ℝ] V)
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : ℕ∞}
    {f : N → M} {s : Set N} (hf : ContMDiffOn IN I n f s)
    {L : ∀ p : N, V →ₗ[ℝ] TangentSpace I (f p)}
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (hs : Set.MapsTo f s e.baseSet)
    (hL : ContMDiffOn IN 𝓘(ℝ, V →L[ℝ] E) n
      (fun p ↦ e.continuousLinearMapAt ℝ (f p) ∘L LinearMap.toContinuousLinearMap (L p)) s) :
    ContMDiffOn IN 𝓘(ℝ, V →L[ℝ] E) n
      (fun p ↦ e.continuousLinearMapAt ℝ (f p) ∘L LinearMap.toContinuousLinearMap
        (complexAntilinearPart j (J.almostComplexStructureAt (f p)).toLinearMap (L p))) s :=
  fun x hx ↦ J.contMDiffWithinAt_continuousLinearMapAt_comp_complexAntilinearPart_comp j
    (hf x hx) e (hs hx) (hL x hx)

/-- Let `V` be a real normed space of finite dimension with an endomorphism `j`, `f : N → M` a
map that is `Cⁿ` at `x` and sends `x` into the base set of a trivialization `e` of the tangent
bundle of `M` from its atlas, and `L p : V → T_{f p} M` a family of real-linear maps along `f`.
If the reading `p ↦ e(f p) ∘ L p` of `L` in `e` is `Cⁿ` at `x`, then so is the reading of the
complex-antilinear part `½ (L p + J (f p) ∘ L p ∘ j)` of `L p` for `j` and `J` at `f p`
(`TauCeti.complexAntilinearPart`). -/
theorem contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : V →ₗ[ℝ] V)
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {n : ℕ∞}
    {f : N → M} {x : N} (hf : ContMDiffAt IN I n f x)
    {L : ∀ p : N, V →ₗ[ℝ] TangentSpace I (f p)}
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    (hx : f x ∈ e.baseSet)
    (hL : ContMDiffAt IN 𝓘(ℝ, V →L[ℝ] E) n
      (fun p ↦ e.continuousLinearMapAt ℝ (f p) ∘L LinearMap.toContinuousLinearMap (L p)) x) :
    ContMDiffAt IN 𝓘(ℝ, V →L[ℝ] E) n
      (fun p ↦ e.continuousLinearMapAt ℝ (f p) ∘L LinearMap.toContinuousLinearMap
        (complexAntilinearPart j (J.almostComplexStructureAt (f p)).toLinearMap (L p))) x :=
  J.contMDiffWithinAt_continuousLinearMapAt_comp_complexAntilinearPart_comp j hf e hx hL

/-- Let `V` be a real normed space of finite dimension with an endomorphism `j`, and
`L y : V → T_y M` a family of real-linear maps. If the reading `y ↦ e(y) ∘ L y` of `L` in a
trivialization `e` of the tangent bundle of `M` from its atlas is `Cⁿ` on a subset `s` of the
base set of `e`, then so is the reading of the complex-antilinear part `½ (L y + J y ∘ L y ∘ j)`
of `L y` for `j` and `J` at `y` (`TauCeti.complexAntilinearPart`). -/
theorem contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (j : V →ₗ[ℝ] V)
    {L : ∀ y : M, V →ₗ[ℝ] TangentSpace I y} {n : ℕ∞}
    (e : Trivialization E (TotalSpace.proj : TangentBundle I M → M)) [MemTrivializationAtlas e]
    {s : Set M} (hs : s ⊆ e.baseSet)
    (hL : ContMDiffOn I 𝓘(ℝ, V →L[ℝ] E) n
      (fun y ↦ e.continuousLinearMapAt ℝ y ∘L LinearMap.toContinuousLinearMap (L y)) s) :
    ContMDiffOn I 𝓘(ℝ, V →L[ℝ] E) n
      (fun y ↦ e.continuousLinearMapAt ℝ y ∘L LinearMap.toContinuousLinearMap
        (complexAntilinearPart j (J.almostComplexStructureAt y).toLinearMap (L y))) s :=
  J.contMDiffOn_continuousLinearMapAt_comp_complexAntilinearPart_comp j contMDiffOn_id e hs hL

/-- For smooth almost complex structures `J'` on `N` and `J` on `M`, the continuous operator
`TauCeti.complexAntilinearPartContinuousLinearMap` for `J'` at `z` and `J` at `y` sends a
continuous real-linear map `F : T_z N → T_y M` to Tau Ceti's `TauCeti.complexAntilinearPart` of
`F` for the almost complex structures of the two tangent spaces. -/
theorem complexAntilinearPartContinuousLinearMap_toEndomorphism_apply {E' H' N : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    (J' : SmoothAlmostComplexStructure I' N) (z : N) (y : M)
    (F : TangentSpace I' z →L[ℝ] TangentSpace I y) :
    complexAntilinearPartContinuousLinearMap (V := E') (W := E) (J'.toEndomorphism z)
        (J.toEndomorphism y) F =
      LinearMap.toContinuousLinearMap (complexAntilinearPart
        (J'.almostComplexStructureAt z).toLinearMap (J.almostComplexStructureAt y).toLinearMap
        (F : TangentSpace I' z →ₗ[ℝ] TangentSpace I y)) := by
  rw [almostComplexStructureAt_toLinearMap, almostComplexStructureAt_toLinearMap]
  exact complexAntilinearPartContinuousLinearMap_apply (V := E') (W := E) _ _ _

end TauCeti.SmoothAlmostComplexStructure

open TauCeti ContinuousLinearMap

/-- Let `j x : T_(ι x) M → T_(ι x) M` and `C x : G → T_(ι x) M` be families of real-linear maps
along a map `ι : X → M` that is `Cⁿ` at `x₀`. If `j` and `C` are `Cⁿ` at `x₀` when read in tangent
coordinates, then so is `x ↦ ½ (C x - j x ∘ C x ∘ i)`, the `j x`-linear part of `C x` when
`j x ∘ j x = -1`. -/
theorem ContMDiffAt.inTangentCoordinates_inv_two_smul_sub_comp_comp_smulIEquiv {n : ℕ∞}
    {E H M G X EX HX : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace HX] {IX : ModelWithCorners ℝ EX HX} [TopologicalSpace X]
    [ChartedSpace HX X] {ι : X → M} {f : X → G}
    {j : ∀ x, TangentSpace I (ι x) →L[ℝ] TangentSpace I (ι x)}
    {C : ∀ x, G →L[ℝ] TangentSpace I (ι x)} {x₀ : X} (hι : ContMDiffAt IX I n ι x₀)
    (hj : ContMDiffAt IX 𝓘(ℝ, E →L[ℝ] E) n (inTangentCoordinates I I ι ι j x₀) x₀)
    (hC : ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) n (inTangentCoordinates 𝓘(ℝ, G) I f ι C x₀) x₀) :
    ContMDiffAt IX 𝓘(ℝ, G →L[ℝ] E) n
      (inTangentCoordinates 𝓘(ℝ, G) I f ι (fun x ↦ (2⁻¹ : ℝ) • (C x -
        (j x ∘L C x) ∘L (Complex.smulIEquiv G : G →L[ℝ] G))) x₀) x₀ := by
  have hjC := (hj.inTangentCoordinates_comp 𝓘(ℝ, G) hι.continuousAt hC
    ).inTangentCoordinates_clm_comp I
    (f' := f) (U := fun _ ↦ (Complex.smulIEquiv G : G →L[ℝ] G)) contMDiffAt_const
  refine ((contMDiffAt_const : ContMDiffAt IX 𝓘(ℝ, ℝ) n (fun _ ↦ (2⁻¹ : ℝ)) x₀).smul
    (hC.sub hjC)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (inCoordinates_smul _ _).trans (congrArg _ (inCoordinates_sub _ _))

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
  exact hι.inTangentCoordinates_inv_two_smul_sub_comp_comp_smulIEquiv hJ hC
