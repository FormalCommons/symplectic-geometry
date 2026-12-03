/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.VectorBundle.ComplexStructure
public import SymplecticGeometry.Topology.VectorBundle.Complex.RestrictScalars
public import SymplecticGeometry.Topology.VectorBundle.Complex.Structure
import TauCeti.Geometry.Manifold.VectorBundle.ComplexStructure

/-!
# The complex bundle of a smooth complex structure is smooth

Let `V` be a `Cⁿ` real vector bundle with finite-dimensional model fibre `F` over a manifold `M`,
and `J` a `Cⁿ` complex structure on `V`
(`SymplecticGeometry.Bundle.ContMDiffComplexStructure I n F V`). For a complex model `G` of half
the real dimension of `F`, Tau Ceti makes `J.toContinuousComplexStructure.Fiber`, which is `V`
with `J` as multiplication by `i`, a complex vector bundle with model fibre `G`
(`TauCeti.Bundle.ContinuousComplexStructure.vectorPrebundle`).

Tau Ceti proves that, for a continuous complex structure that is a `Cⁿ` section of the
endomorphism bundle, this complex bundle is a `Cⁿ` real vector bundle
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiffVectorBundle_fiber`) and that the identity
of the fibres is `Cⁿ` on total spaces in both directions
(`TauCeti.Bundle.ContinuousComplexStructure.contMDiff_totalSpace_fiberEquiv` and
`contMDiff_totalSpace_fiberEquiv_symm`). This file applies these to `J`, and derives the
smoothness of two identifications that the library builds on them: along a pull-back, as in the
proof of `SymplecticGeometry.Bundle.ContMDiffComplexStructure.continuous_pullbackFiberEquiv`
with Tau Ceti's `Bundle.Pullback.contMDiff_iff`, and along an isomorphism that commutes with the
complex structures.

## Main results

* `SymplecticGeometry.Bundle.ContMDiffComplexStructure.contMDiff_toContinuousComplexStructure`:
  the continuous complex structure underlying `J` is a `Cⁿ` section of the endomorphism bundle.
* `SymplecticGeometry.Bundle.ContMDiffComplexStructure.contMDiffVectorBundle`: the complex bundle
  of `J` is a `Cⁿ` real vector bundle, as an instance.
* `SymplecticGeometry.Bundle.ContMDiffComplexStructure.contMDiff_pullbackFiberEquiv`: along a
  `Cⁿ` map, the identification of the complex bundle of the pull-back of `J` with the pull-back
  of the complex bundle of `J` is `Cⁿ` on total spaces.
* `SymplecticGeometry.Bundle.ContMDiffComplexStructure.contMDiff_fiberEquivOfIntertwines`: a `Cⁿ`
  isomorphism of real bundles that carries `J` to a second `Cⁿ` complex structure is `Cⁿ` as an
  isomorphism of their complex bundles.

## References

* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §§3 and 14
-/

public section

noncomputable section

open _root_.Bundle Set Module Topology
open scoped ContDiff Manifold VectorBundle.ComplexToReal

namespace SymplecticGeometry.Bundle.ContMDiffComplexStructure

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {I : ModelWithCorners ℝ EB HB}
  [TopologicalSpace M] [ChartedSpace HB M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle ℝ F V] {n : ℕ∞} [ContMDiffVectorBundle n F V I]
  (J : ContMDiffComplexStructure I n F V)

omit [ContMDiffVectorBundle n F V I] in
/-- The continuous complex structure underlying `J` is a `Cⁿ` section of the endomorphism bundle
of `V`: the hypothesis of Tau Ceti's smoothness results on its complex bundle. -/
theorem contMDiff_toContinuousComplexStructure :
    ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n fun x ↦
      TotalSpace.mk' (F →L[ℝ] F) (E := fun x ↦ V x →L[ℝ] V x) x
        (J.toContinuousComplexStructure x) := by
  simpa only [toContinuousComplexStructure_apply] using J.toEndomorphism.contMDiff

variable [FiniteDimensional ℝ F]

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [Fact (finrank ℝ F = 2 * finrank ℂ G)]

/-- The complex bundle `J.toContinuousComplexStructure.Fiber` of a `Cⁿ` complex structure, as a
real vector bundle, is a `Cⁿ` vector bundle: Tau Ceti's
`TauCeti.Bundle.ContinuousComplexStructure.contMDiffVectorBundle_fiber`, as an instance. -/
instance contMDiffVectorBundle :
    ContMDiffVectorBundle n G J.toContinuousComplexStructure.Fiber I :=
  J.toContinuousComplexStructure.contMDiffVectorBundle_fiber G
    J.contMDiff_toContinuousComplexStructure

omit J in
/-- Along a `Cⁿ` map `f : N → M`, the identification
`SymplecticGeometry.Bundle.ContMDiffComplexStructure.pullbackFiberEquiv` of the complex bundle of
`J.pullback f hf` with the pull-back of the complex bundle of `J` is `Cⁿ` on total spaces. -/
theorem contMDiff_pullbackFiberEquiv {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace ℝ EN] [TopologicalSpace HN] {I' : ModelWithCorners ℝ EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {K : Type*} [FunLike K N M] [ContinuousMapClass K N M]
    (J : ContMDiffComplexStructure I n F V) (f : K) (hf : ContMDiff I' I n f) :
    ContMDiff (I'.prod 𝓘(ℝ, G)) (I'.prod 𝓘(ℝ, G)) n
      fun p : TotalSpace G (J.pullback f hf).toContinuousComplexStructure.Fiber ↦
        TotalSpace.mk' G (E := (f : N → M) *ᵖ J.toContinuousComplexStructure.Fiber) p.proj
          (J.pullbackFiberEquiv f hf p.proj p.snd) := by
  have := Pullback.contMDiffVectorBundle (F := F) (E := V) hf
  refine (Pullback.contMDiff_iff f hf).2 ⟨contMDiff_proj _,
    ((J.toContinuousComplexStructure.contMDiff_totalSpace_fiberEquiv_symm G
      J.contMDiff_toContinuousComplexStructure).comp ((Pullback.contMDiff_lift f hf).comp
      ((J.pullback f hf).toContinuousComplexStructure.contMDiff_totalSpace_fiberEquiv G
        (J.pullback f hf).contMDiff_toContinuousComplexStructure))).congr fun p ↦ ?_⟩
  simp [pullbackFiberEquiv_apply]
  -- `rfl` identifies the base point `(Pullback.lift f ⟨p.proj, _⟩).proj` with `f p.proj`.
  rfl

omit [ContMDiffVectorBundle n F V I] in
/-- **A smooth isomorphism that carries `J` to `J'` is a smooth isomorphism of complex bundles.**
Let `J` and `J'` be `Cⁿ` complex structures on `V` and on a second real vector bundle `V'`,
with complex models `G` and `G'`. If real-linear isomorphisms `Φ x : V x ≃ V' x` that carry `J`
to `J'` are `Cⁿ` on total spaces, then so are the complex-linear isomorphisms
`TauCeti.Bundle.ContinuousComplexStructure.fiberEquivOfIntertwines` that they give from the complex
bundle of `J` to that of `J'`. -/
theorem contMDiff_fiberEquivOfIntertwines {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
    [FiniteDimensional ℝ F'] {V' : M → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)]
    [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
    [∀ x, ContinuousSMul ℝ (V' x)] [TopologicalSpace (TotalSpace F' V')]
    [FiberBundle F' V'] [VectorBundle ℝ F' V']
    (J' : ContMDiffComplexStructure I n F' V')
    (G' : Type*) [NormedAddCommGroup G'] [NormedSpace ℂ G'] [FiniteDimensional ℂ G']
    [Fact (finrank ℝ F' = 2 * finrank ℂ G')] (Φ : ∀ x, V x ≃L[ℝ] V' x)
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F')) n
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (Φ p.proj p.snd)))
    (hJ : ∀ x v, Φ x (J.toContinuousComplexStructure x v) =
      J'.toContinuousComplexStructure x (Φ x v)) :
    ContMDiff (I.prod 𝓘(ℝ, G)) (I.prod 𝓘(ℝ, G')) n
      fun p : TotalSpace G J.toContinuousComplexStructure.Fiber ↦
        TotalSpace.mk' G' (E := J'.toContinuousComplexStructure.Fiber) p.proj
          (J.toContinuousComplexStructure.fiberEquivOfIntertwines (f := id)
            J'.toContinuousComplexStructure Φ hJ p.proj p.snd) :=
  ((J'.toContinuousComplexStructure.contMDiff_totalSpace_fiberEquiv_symm G'
    J'.contMDiff_toContinuousComplexStructure).comp
    (hΦ.comp (J.toContinuousComplexStructure.contMDiff_totalSpace_fiberEquiv G
      J.contMDiff_toContinuousComplexStructure))).congr fun p ↦ by
      simp [TauCeti.Bundle.ContinuousComplexStructure.fiberEquivOfIntertwines_apply]

end SymplecticGeometry.Bundle.ContMDiffComplexStructure

end
