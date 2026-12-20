/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.LinearAlgebra.Prod

/-!
# Transversality of a family of maps to a map is an open condition

Let `P` be a topological space, `f : P × X → M` a family of maps between manifolds and
`ι : N → M` a map that is `C¹` at `y₀`, with `f (p₀, z₀) = ι y₀`. If the ranges of the
differentials of `f (p₀, ·)` at `z₀` and of `ι` at `y₀` span the tangent space of `M`, then so do
those of `f (p, ·)` at `z` and of `ι` at `y` for every `((p, z), y)` near `((p₀, z₀), y₀)` with
`f (p, z) = ι y` (`SymplecticGeometry.eventually_range_mfderiv_sup_range_eq_top`). This needs only
that the slice differentials of `f` be continuous at `(p₀, z₀)` in tangent coordinates: in the
tangent coordinates at the base point the two differentials form a continuous family of linear
maps, and surjectivity onto a finite-dimensional space is an open condition (Tau Ceti's
`TauCeti.isOpen_setOf_surjective`). The proof adapts the library's
`ContMDiffAt.eventually_surjective_mfderiv` from one differential to the coproduct of two. When
`ι` is inducing, the points of `N` that `ι` sends near `ι y₀` are near `y₀`, so the spanning holds
along every `ζ` continuous at `p₀` with `ζ p₀ = z₀`
(`SymplecticGeometry.eventually_range_mfderiv_sup_range_eq_top_of_continuousAt`).

This is a local form, at one intersection point, of the stability of transversality of Guillemin
and Pollack [GuilleminPollack1974, Chapter 1, §6], which they state for a homotopy of maps out of a
compact manifold.

## Main results

* `SymplecticGeometry.surjective_coprod_inTangentCoordinates_iff`: the two differentials read in
  tangent coordinates at the base points form a surjective map exactly when their ranges span.
* `SymplecticGeometry.eventually_range_mfderiv_sup_range_eq_top`: the spanning of the tangent
  space of `M` by the ranges of the two differentials is an open condition.
* `SymplecticGeometry.eventually_range_mfderiv_sup_range_eq_top_of_continuousAt`: for `ι`
  inducing, the spanning holds along every `ζ` continuous at `p₀` with `ζ p₀ = z₀`.

## References

* [V. Guillemin and A. Pollack, *Differential Topology*][GuilleminPollack1974], Chapter 1, §6.
-/

public section

open Filter Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I 1 X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {IN : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold IN 1 N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {M : Type*} [TopologicalSpace M] [ChartedSpace G M] [IsManifold J 1 M]
  {P : Type*}

namespace SymplecticGeometry

/-- Let `f : P × X → M` and `ι : N → M` with `f (p₀, z₀) = ι y₀`, and let `f q = ι y`, where
`q.2`, `y` and `ι y` lie in the base sets of the tangent trivializations at `z₀`, `y₀` and
`ι y₀`. Then the map `(a, b) ↦ A a + B b`, where `A` is the differential of `f (q.1, ·)` at
`q.2` and `B` that of `ι` at `y`, both read in the tangent coordinates at the base points, is onto
exactly when the ranges of the two differentials span the tangent space of `M` at `f q`. -/
theorem surjective_coprod_inTangentCoordinates_iff {f : P × X → M} {ι : N → M}
    {p₀ : P} {z₀ : X} {y₀ : N} (hfy : f (p₀, z₀) = ι y₀) {q : P × X} {y : N}
    (hq : q.2 ∈ (trivializationAt E (TangentSpace I) z₀).baseSet)
    (hy : y ∈ (trivializationAt E' (TangentSpace IN) y₀).baseSet)
    (hιy : ι y ∈ (trivializationAt F (TangentSpace J) (ι y₀)).baseSet) (hfq : f q = ι y) :
    Function.Surjective ((inTangentCoordinates I J Prod.snd f
        (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q).coprod
          (inTangentCoordinates IN J id ι (mfderiv IN J ι) y₀ y)) ↔
      LinearMap.range (mfderiv I J (fun z ↦ f (q.1, z)) q.2 : E →L[𝕜] F).toLinearMap ⊔
        LinearMap.range (mfderiv IN J ι y : E' →L[𝕜] F).toLinearMap = ⊤ := by
  let e : F ≃L[𝕜] F :=
    (trivializationAt F (TangentSpace J) (ι y₀)).continuousLinearEquivAt 𝕜 (ι y) hιy
  let s : E ≃L[𝕜] E :=
    ((trivializationAt E (TangentSpace I) z₀).continuousLinearEquivAt 𝕜 q.2 hq).symm
  let s' : E' ≃L[𝕜] E' :=
    ((trivializationAt E' (TangentSpace IN) y₀).continuousLinearEquivAt 𝕜 y hy).symm
  let D : E →L[𝕜] F := mfderiv I J (fun z ↦ f (q.1, z)) q.2
  let D' : E' →L[𝕜] F := mfderiv IN J ι y
  have hA : inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q =
        (e : F →L[𝕜] F) ∘L D ∘L (s : E →L[𝕜] E) := by
    rw [inTangentCoordinates, TauCeti.Manifold.inCoordinates_tangentSpace_congr hfq hfy]
    exact ContinuousLinearMap.inCoordinates_eq (x₀ := z₀) hq hιy
  have hB : inTangentCoordinates IN J id ι (mfderiv IN J ι) y₀ y =
      (e : F →L[𝕜] F) ∘L D' ∘L (s' : E' →L[𝕜] E') :=
    ContinuousLinearMap.inCoordinates_eq hy hιy
  have hC : (inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q).coprod
        (inTangentCoordinates IN J id ι (mfderiv IN J ι) y₀ y) =
      (e : F →L[𝕜] F) ∘L D.coprod D' ∘L (s.prodCongr s' : E × E' →L[𝕜] E × E') := by
    rw [hA, hB]
    ext a <;> simp
  rw [hC, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe, EquivLike.comp_surjective,
    EquivLike.surjective_comp]
  exact LinearMap.surjective_coprod_iff D.toLinearMap D'.toLinearMap

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [TopologicalSpace P]

/-- **Spanning of the differentials is an open condition.** Let `f : P × X → M` be a family of
maps over a topological space `P` whose slice differentials are continuous at `(p₀, z₀)` in
tangent coordinates, and `ι : N → M` a map that is `C¹` at `y₀`, with `f (p₀, z₀) = ι y₀`. If the
ranges of the differentials of `f (p₀, ·)` at `z₀` and of `ι` at `y₀` span the tangent space of
`M`, then the same holds at every pair `((p, z), y)` near `((p₀, z₀), y₀)` with `f (p, z) = ι y`. -/
theorem eventually_range_mfderiv_sup_range_eq_top {f : P × X → M} {ι : N → M}
    {p₀ : P} {z₀ : X} {y₀ : N} (hι : ContMDiffAt IN J 1 ι y₀) (hfy : f (p₀, z₀) = ι y₀)
    (hc : ContinuousAt (fun q ↦ inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q) (p₀, z₀))
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤) :
    ∀ᶠ x : (P × X) × N in 𝓝 ((p₀, z₀), y₀), f x.1 = ι x.2 →
      LinearMap.range (mfderiv I J (fun z ↦ f (x.1.1, z)) x.1.2 : E →L[𝕜] F).toLinearMap ⊔
        LinearMap.range (mfderiv IN J ι x.2 : E' →L[𝕜] F).toLinearMap = ⊤ := by
  -- The two differentials read in tangent coordinates at the base point, as one map.
  let C : (P × X) × N → E × E' →L[𝕜] F := fun x ↦
    (inTangentCoordinates I J Prod.snd f (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2)
      (p₀, z₀) x.1).coprod (inTangentCoordinates IN J id ι (mfderiv IN J ι) y₀ x.2)
  have hCc : ContinuousAt C ((p₀, z₀), y₀) := by
    have h := (ContinuousLinearMap.coprodEquivL (S := 𝕜)).continuous.continuousAt.comp
      ((hc.comp (x := ((p₀, z₀), y₀)) continuousAt_fst).prodMk
        ((hι.mfderiv_const (m := 0) le_rfl).continuousAt.comp (x := ((p₀, z₀), y₀))
          continuousAt_snd))
    -- Elaborated against the goal, the term above makes the unifier unfold `C` and time out;
    -- elaborated alone, its type is `C` up to a definitional unfolding that `exact` checks.
    exact h
  have hC₀ : Function.Surjective (C ((p₀, z₀), y₀)) :=
    (surjective_coprod_inTangentCoordinates_iff hfy
      (FiberBundle.mem_baseSet_trivializationAt' z₀)
      (FiberBundle.mem_baseSet_trivializationAt' y₀)
      (FiberBundle.mem_baseSet_trivializationAt' (ι y₀)) hfy).2 htr
  filter_upwards [hCc.preimage_mem_nhds (TauCeti.isOpen_setOf_surjective.mem_nhds hC₀),
    (continuous_snd.comp continuous_fst).continuousAt.preimage_mem_nhds
      ((trivializationAt E (TangentSpace I) z₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' z₀)),
    continuousAt_snd.preimage_mem_nhds
      ((trivializationAt E' (TangentSpace IN) y₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' y₀)),
    (hι.continuousAt.comp continuousAt_snd).preimage_mem_nhds
      ((trivializationAt F (TangentSpace J) (ι y₀)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (ι y₀)))]
    with x hC hx hy hιy hfx
  exact (surjective_coprod_inTangentCoordinates_iff hfy hx hy hιy hfx).1 hC

/-- **Transversality persists along a point that moves continuously.** In the setting of
`SymplecticGeometry.eventually_range_mfderiv_sup_range_eq_top`, let moreover `ι` be inducing and
`f` continuous at `(p₀, z₀)`. Then for every `ζ : P → X` continuous at `p₀` with `ζ p₀ = z₀`, and
every `p` near `p₀`, the ranges of the differentials of `f (p, ·)` at `ζ p` and of `ι` at each `y`
with `ι y = f (p, ζ p)` span the tangent space of `M`. -/
theorem eventually_range_mfderiv_sup_range_eq_top_of_continuousAt {f : P × X → M} {ι : N → M}
    (hιi : IsInducing ι) {p₀ : P} {z₀ : X} {y₀ : N} (hι : ContMDiffAt IN J 1 ι y₀)
    (hfy : f (p₀, z₀) = ι y₀) (hf : ContinuousAt f (p₀, z₀))
    (hc : ContinuousAt (fun q ↦ inTangentCoordinates I J Prod.snd f
      (fun q ↦ mfderiv I J (fun z ↦ f (q.1, z)) q.2) (p₀, z₀) q) (p₀, z₀))
    (htr : LinearMap.range (mfderiv I J (fun z ↦ f (p₀, z)) z₀ : E →L[𝕜] F).toLinearMap ⊔
      LinearMap.range (mfderiv IN J ι y₀ : E' →L[𝕜] F).toLinearMap = ⊤)
    {ζ : P → X} (hζ₀ : ζ p₀ = z₀) (hζ : ContinuousAt ζ p₀) :
    ∀ᶠ p in 𝓝 p₀, ∀ y, ι y = f (p, ζ p) →
      LinearMap.range (mfderiv I J (fun z ↦ f (p, z)) (ζ p) : E →L[𝕜] F).toLinearMap ⊔
        LinearMap.range (mfderiv IN J ι y : E' →L[𝕜] F).toLinearMap = ⊤ := by
  have h := eventually_range_mfderiv_sup_range_eq_top hι hfy hc htr
  rw [nhds_prod_eq] at h
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 h
  -- The points of `N` that `ι` sends near `ι y₀` are near `y₀`.
  have hpb' : {y | pb y} ∈ 𝓝 y₀ := hpb
  rw [hιi.nhds_eq_comap, mem_comap] at hpb'
  obtain ⟨O, hO, hOsub⟩ := hpb'
  have hq : Tendsto (fun p ↦ (p, ζ p)) (𝓝 p₀) (𝓝 (p₀, z₀)) := by
    simpa [hζ₀] using (continuousAt_id.prodMk hζ).tendsto
  filter_upwards [hq.eventually hpa, hq.eventually (hf.eventually_mem (hfy ▸ hO))]
    with p hp hpO y hy
  exact hpab hp (hOsub (show ι y ∈ O from hy ▸ hpO)) hy.symm

end SymplecticGeometry

end
