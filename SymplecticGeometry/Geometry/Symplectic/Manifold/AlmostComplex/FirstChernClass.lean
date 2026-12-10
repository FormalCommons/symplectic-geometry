/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.ComplexTangentBundle
public import TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
public import TauCeti.Topology.VectorBundle.Orientation.Complex.FirstChernClass
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import SymplecticGeometry.Topology.VectorBundle.Complex.Structure

/-!
# Naturality of the first Chern class along pseudoholomorphic local diffeomorphisms

Let `j` and `J` be smooth almost complex structures on manifolds `N` and `M`, and `f : N → M` a
map. At a point where `f` is pseudoholomorphic from `j` to `J` and a local diffeomorphism, the
differential of `f` is a complex-linear isomorphism of the complex tangent spaces
(`TauCeti.IsPseudoholomorphicAt.mfderivFiberEquiv`). So for a continuous map `ι : Y → N` into
the set of such points, `ι^* c₁(TN, j) = ι^* f^* c₁(TM, J)`.

For a pseudoholomorphic embedding `f : M → X`, the formula `f^* c₁(TX, J) = c₁(TM, j) + c₁(ν)`
is Tau Ceti's
`TauCeti.SmoothEmbedding.firstChernClass_add_firstChernClass_normal_eq_singularCohomologyMap`.

## Main results

* `TauCeti.IsPseudoholomorphicAt.mfderivFiberEquiv`: at a point where a pseudoholomorphic map
  is a local diffeomorphism, its differential as a complex-linear isomorphism of the fibres of
  the complex tangent bundles. `TauCeti.IsPseudoholomorphicAt.continuous_mfderivFiberEquiv`:
  along a continuous map `ι` into such points, these isomorphisms are continuous on the total
  space of the pull-back by `ι`.
* `TauCeti.IsPseudoholomorphicAt.singularCohomologyMap_firstChernClass_eq`: the naturality
  `ι^* c₁(TN, j) = ι^* f^* c₁(TM, J)`, by
  `TauCeti.firstChernClass_eq_singularCohomologyMap_of_fiberwise`.

## Implementation notes

The fibre isomorphisms `TauCeti.IsPseudoholomorphicAt.mfderivFiberEquiv` and their continuity
adapt Tau Ceti's private `mfderivFiberEquiv` and `continuous_mfderivFiberRealEquiv`
(`TauCeti/Geometry/Symplectic/Manifold/AlmostComplex/Chern.lean`) from a diffeomorphism to a
pseudoholomorphic map at the points where it is a local diffeomorphism, and from the tangent
bundle of the source to its pull-back by `ι`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §14.
-/

public section

open _root_.Bundle Module
open scoped Manifold

namespace TauCeti.IsPseudoholomorphicAt

variable {E : Type} {H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) M]
  {E' : Type} {H' : Type*} {N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ((⊤ : ℕ∞) : WithTop ℕ∞) N]
  {j : SmoothAlmostComplexStructure I' N} {J : SmoothAlmostComplexStructure I M} {f : N → M}
  {n : WithTop ℕ∞}

/-- At a point `x` where `f : N → M` is pseudoholomorphic from `j` to `J` and a local
diffeomorphism, its differential, as a real-linear isomorphism of tangent spaces, intertwines
`j x` with `J (f x)`. -/
theorem mfderivToContinuousLinearEquiv_apply_commute {x : N} (hj : IsPseudoholomorphicAt j J f x)
    (hf : IsLocalDiffeomorphAt I' I n f x) (hn : n ≠ 0) (v : TangentSpace I' x) :
    hf.mfderivToContinuousLinearEquiv hn ((j.toContMDiff ⊤).toContinuousComplexStructure x v) =
      (J.toContMDiff ⊤).toContinuousComplexStructure (f x)
        (hf.mfderivToContinuousLinearEquiv hn v) := by
  simp only [SmoothAlmostComplexStructure.toContMDiff_apply,
    ContMDiffAlmostComplexStructure.toContinuousComplexStructure_apply]
  rw [← ContinuousLinearEquiv.coe_coe, hf.mfderivToContinuousLinearEquiv_coe]
  exact hj.mfderiv_apply_commute v

/-- The differential at `x` of a map `f : N → M` that is pseudoholomorphic from `j` to `J` and a
local diffeomorphism at `x`, as a complex-linear isomorphism from the tangent space of `N` at
`x` with `j` to the tangent space of `M` at `f x` with `J`. -/
noncomputable def mfderivFiberEquiv {x : N} (hj : IsPseudoholomorphicAt j J f x)
    (hf : IsLocalDiffeomorphAt I' I n f x) (hn : n ≠ 0) :
    (j.toContMDiff ⊤).toContinuousComplexStructure.Fiber x ≃L[ℂ]
      (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber (f x) :=
  _root_.TauCeti.Bundle.ContinuousComplexStructure.fiberEquivOfCommuteAt _ _
    (hf.mfderivToContinuousLinearEquiv hn) (hj.mfderivToContinuousLinearEquiv_apply_commute hf hn)

/-- On the underlying real tangent spaces, `mfderivFiberEquiv` is the differential of `f`. -/
@[simp]
theorem fiberEquiv_mfderivFiberEquiv {x : N} (hj : IsPseudoholomorphicAt j J f x)
    (hf : IsLocalDiffeomorphAt I' I n f x) (hn : n ≠ 0)
    (v : (j.toContMDiff ⊤).toContinuousComplexStructure.Fiber x) :
    (J.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv (f x)
        (hj.mfderivFiberEquiv hf hn v) =
      mfderiv I' I f x ((j.toContMDiff ⊤).toContinuousComplexStructure.fiberEquiv x v) := by
  rw [mfderivFiberEquiv,
    _root_.TauCeti.Bundle.ContinuousComplexStructure.fiberEquiv_fiberEquivOfCommuteAt,
    ← ContinuousLinearEquiv.coe_coe, hf.mfderivToContinuousLinearEquiv_coe]

variable (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [Fact (finrank ℝ E = 2 * finrank ℂ G)]
  [Fact (finrank ℝ E' = 2 * finrank ℂ G)]
  {Y : Type} [TopologicalSpace Y] (ι : C(Y, N))

/-- Along a continuous map `ι : Y → N` into the points where a map `f`, pseudoholomorphic from
`j` to `J` at those points, is a local diffeomorphism, the isomorphisms `mfderivFiberEquiv`
are continuous from the total space of the pull-back by `ι` of `(TN, j)` to that of `(TM, J)`. -/
theorem continuous_mfderivFiberEquiv {f : C(N, M)}
    (hj : ∀ x, IsPseudoholomorphicAt j J f (ι x)) (hι : ∀ x, IsLocalDiffeomorphAt I' I n f (ι x))
    (hn : n ≠ 0) :
    Continuous fun v : TotalSpace G (⇑ι *ᵖ (j.toContMDiff ⊤).toContinuousComplexStructure.Fiber) ↦
      TotalSpace.mk' G (E := (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)
        (f (ι v.proj)) ((hj v.proj).mfderivFiberEquiv (hι v.proj) hn v.snd) := by
  refine _root_.TauCeti.Bundle.ContinuousComplexStructure.continuous_fiberEquivOfCommuteAt_pullback
    (G₁ := G) (G₂ := G) _ _ ι (fun x ↦ f (ι x)) _
    (fun x ↦ (hj x).mfderivToContinuousLinearEquiv_apply_commute (hι x) hn)
    ((continuous_iff_continuousAt.2 fun v ↦ ((hι v.proj).contMDiffAt.continuousAt_tangentMap
      (ENat.one_le_iff_ne_zero_withTop.2 hn)).comp
        (Pullback.continuous_lift _ _ _).continuousAt).congr fun v ↦ ?_)
  rw [Function.comp_apply]
  -- The map is `tangentMap f` after `Pullback.lift`. Neither has a lemma that reads it at `v`,
  -- and `IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe` cannot be rewritten at the
  -- fibre of the pull-back that `v.snd` lies in, so all three are unfolded.
  rfl

/-- **Naturality of the first Chern class along a pseudoholomorphic local diffeomorphism.** Let
`f : N → M` be a map and `ι : Y → N` a continuous map such that, at every point `ι x`, `f`
is pseudoholomorphic from `j` to `J` and a local diffeomorphism. Then the pull-backs by `ι` of
`c₁(TN, j)` and of `f^* c₁(TM, J)` agree; both are computed with the complex model `G`. -/
theorem singularCohomologyMap_firstChernClass_eq {f : C(N, M)}
    (hj : ∀ x, IsPseudoholomorphicAt j J f (ι x)) (hι : ∀ x, IsLocalDiffeomorphAt I' I n f (ι x))
    (hn : n ≠ 0) :
    TopCat.singularCohomologyMap (TopCat.ofHom ι) 2
        (firstChernClass G (j.toContMDiff ⊤).toContinuousComplexStructure.Fiber) =
      TopCat.singularCohomologyMap (TopCat.ofHom ι) 2
        (TopCat.singularCohomologyMap (TopCat.ofHom f) 2
          (firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)) := by
  have h := firstChernClass_eq_singularCohomologyMap_of_fiberwise
    (E' := ⇑ι *ᵖ (j.toContMDiff ⊤).toContinuousComplexStructure.Fiber)
    (g := f.comp ι)
    (φ := fun x ↦ (hj x).mfderivFiberEquiv (hι x) hn)
    (continuous_mfderivFiberEquiv G ι hj hι hn)
  rw [firstChernClass_pullback, TopCat.ofHom_comp, TopCat.singularCohomologyMap_comp_apply] at h
  exact h

end TauCeti.IsPseudoholomorphicAt

end
