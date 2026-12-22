/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
public import TauCeti.Topology.Algebra.Module.ComplexSmulI
public import TauCeti.LinearAlgebra.Complex.LinearPart
public import TauCeti.Geometry.Manifold.Complex.AlmostComplexStructure
public import TauCeti.Geometry.Manifold.Instances.Sigma

import SymplecticGeometry.Geometry.Manifold.VectorBundle.Tangent.Coordinates
import TauCeti.LinearAlgebra.Complex.Module
import SymplecticGeometry.Topology.VectorBundle.Coordinates
import TauCeti.Topology.VectorBundle.Coordinates
import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Trivialization
import SymplecticGeometry.Geometry.Manifold.Complex.TangentCoordinates
import SymplecticGeometry.LinearAlgebra.Complex.LinearPart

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
`contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp`). When the source is the
tangent space of a complex manifold at a moving point `zf p`, read through the trivialization of
its tangent bundle at `zf x`, the change of source coordinates near `zf x` is complex linear, so it
commutes with taking the antilinear part for the complex structure of the manifold, and the same
conclusion holds for that part
(`contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL`). On a disjoint union
of complex manifolds, the complex structure at a point is that of its component at that point
(`almostComplexStructureAt_ofComplexManifold_sigma`), so this also reads on the components.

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

open scoped TauCeti.ComplexManifold in
/-- On a disjoint union of complex manifolds, the complex structure at a point `z` is that of the
component of `z` at `z.2`: both are multiplication by `i` on `G`. -/
theorem almostComplexStructureAt_ofComplexManifold_sigma [FiniteDimensional ℂ G] {ι : Type*}
    {X : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, ChartedSpace G (X i)]
    [∀ i, IsManifold 𝓘(ℂ, G) ∞ (X i)] (z : Σ i, X i) :
    ((ofComplexManifold G (Σ i, X i)).almostComplexStructureAt z).toLinearMap =
      ((ofComplexManifold G (X z.1)).almostComplexStructureAt z.2).toLinearMap := by
  simp only [almostComplexStructureAt_toLinearMap, toEndomorphism_ofComplexManifold]

open scoped TauCeti.ComplexManifold in
/-- **The antilinear part commutes with a holomorphic change of source coordinates.** Let `zf`
be a family of points of a complex manifold `Z` modelled on `G`, continuous at `x`, `qf` a family
of points of `M`, smooth at `x` with `qf x` in the chart source at `q₀`, and
`L p : G → T_{qf p} M` a family of real-linear maps, with `G` seen as the tangent space of `Z` at
`zf p`. Suppose that `L p`, read on the source in the trivialization of the tangent bundle of `Z`
at `zf x` and on the target in the trivialization of the tangent bundle of `M` at `q₀`, is smooth
at `x`. Then so is, read in the same way, the complex-antilinear part of `L p` for the complex
structure of `Z` at `zf p` and for `J` at `qf p`.

Near `zf x` the source change is complex linear
(`SymplecticGeometry.symmL_trivializationAt_complex_smul`), so it commutes with taking the
antilinear part, and the claim follows from
`contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp`. -/
theorem contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp_symmL
    {Z : Type*} [FiniteDimensional ℂ G] [TopologicalSpace Z] [ChartedSpace G Z]
    [IsManifold 𝓘(ℂ, G) ∞ Z]
    {EN HN N : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {IN : ModelWithCorners ℝ EN HN} [TopologicalSpace N] [ChartedSpace HN N] {x : N}
    {zf : N → Z} (hzf : ContinuousAt zf x)
    {qf : N → M} (hqf : ContMDiffAt IN I ∞ qf x) {q₀ : M} (hq : qf x ∈ (chartAt H q₀).source)
    {L : ∀ p : N, G →ₗ[ℝ] TangentSpace I (qf p)}
    (hL : ContMDiffAt IN 𝓘(ℝ, G →L[ℝ] E) ∞
      (fun p ↦ (trivializationAt E (TangentSpace I) q₀).continuousLinearMapAt ℝ (qf p) ∘L
        LinearMap.toContinuousLinearMap (L p) ∘L
        (trivializationAt G (TangentSpace 𝓘(ℝ, G)) (zf x)).symmL ℝ (zf p)) x) :
    ContMDiffAt IN 𝓘(ℝ, G →L[ℝ] E) ∞
      (fun p ↦ (trivializationAt E (TangentSpace I) q₀).continuousLinearMapAt ℝ (qf p) ∘L
        LinearMap.toContinuousLinearMap (complexAntilinearPart
          ((SmoothAlmostComplexStructure.ofComplexManifold G Z).almostComplexStructureAt
            (zf p)).toLinearMap
          (J.almostComplexStructureAt (qf p)).toLinearMap (L p)) ∘L
        (trivializationAt G (TangentSpace 𝓘(ℝ, G)) (zf x)).symmL ℝ (zf p)) x := by
  set Tz := trivializationAt G (TangentSpace 𝓘(ℝ, G)) (zf x)
  -- Multiplication by `i` on `G`, and the source change as a real-linear map.
  set j : G →ₗ[ℝ] G := Complex.I • LinearMap.id
  set S : ∀ z : Z, G →ₗ[ℝ] TangentSpace 𝓘(ℝ, G) z := fun z ↦ (Tz.symmL ℝ z).toLinearMap
  have h := J.contMDiffAt_continuousLinearMapAt_comp_complexAntilinearPart_comp j hqf
    (L := fun p ↦ L p ∘ₗ S (zf p)) (trivializationAt E (TangentSpace I) q₀) (by simpa using hq)
    (hL.congr_of_eventuallyEq
      -- `LinearMap.comp_apply` does not fire on the composite: its middle space is the tangent
      -- space at `zf p`, which is `G` only by definition. The two sides agree by unfolding.
      (.of_forall fun p ↦ by ext v; rfl))
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hzf.preimage_mem_nhds
    ((chartAt G (zf x)).open_source.mem_nhds (mem_chart_source G (zf x)))] with p hp
  have hS : IsComplexLinear j
      ((SmoothAlmostComplexStructure.ofComplexManifold G Z).almostComplexStructureAt
        (zf p)).toLinearMap (S (zf p)) :=
    isComplexLinear_of_apply fun v ↦ by
      simp only [j, S, LinearMap.smul_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe,
        SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
      exact (SymplecticGeometry.symmL_trivializationAt_complex_smul hp Complex.I v).trans
        (SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold_apply _ _).symm
  have key := hS.complexAntilinearPart_comp_right
    (J' := (J.almostComplexStructureAt (qf p)).toLinearMap) (L p)
  ext v
  -- Both sides are the trivialization at `q₀` applied to the two sides of `key` at `v`, through
  -- compositions whose middle spaces are `G` only by definition, which `rw` does not see through.
  exact congrArg ((trivializationAt E (TangentSpace I) q₀).continuousLinearMapAt ℝ (qf p))
    (LinearMap.congr_fun key v).symm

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
