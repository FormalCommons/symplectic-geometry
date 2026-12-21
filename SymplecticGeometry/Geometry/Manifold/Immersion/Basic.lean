/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible

/-!
# Immersions: empty source, dimension bound, and equal dimensions

Every map out of an empty manifold is a `C^n` immersion, for any `n`, since the condition at each
point of the source holds vacuously, and so it is a `C^n` smooth embedding, since it is also a
topological embedding. The complement in the definition of
`Manifold.IsImmersion` may be taken to be the model space of the target, as in the empty case of
Tau Ceti's `TauCeti.isImmersion_iff_forall_isImmersionAt`.

A map that is an immersion at a single point, into a manifold with finite-dimensional model, does
not lower dimension: the source's model has dimension at most the target's. This holds for every
`n`, `n = 0` included, since `Manifold.IsImmersionAt` comes with a continuous linear equivalence
from the product of the source's model and a complement onto the target's model. An immersion
out of a nonempty manifold therefore satisfies the same bound, the immersion counterpart of Tau
Ceti's `Manifold.IsSubmersion.finrank_le`. Without a point of the source the bound fails: by
`Manifold.IsImmersion.of_isEmpty`, a map from an empty manifold modelled on a space of any
dimension is an immersion.

A `C^n` immersion at a point, `n ≠ 0`, into a manifold whose model has finite dimension equal to
that of the source's model has onto differential there, so the point is regular: an injective
linear map between spaces of the same finite dimension is onto (Tau Ceti's
`TauCeti.isInvertible_mfderiv_iff_injective`). Unlike Tau Ceti's
`TauCeti.isRegularPoint_iff_injective_mfderiv`, only the target's model need be
finite-dimensional.

## Main results

* `Manifold.IsImmersion.of_isEmpty`: a map from an empty manifold is an immersion.
* `Manifold.IsSmoothEmbedding.of_isEmpty`: a map from an empty manifold is a smooth embedding.
* `Manifold.IsImmersionAt.finrank_le`: an immersion at a point does not lower dimension.
* `Manifold.IsImmersion.finrank_le`: an immersion from a nonempty manifold does not lower
  dimension.
* `Manifold.IsImmersionAt.isRegularPoint_of_finrank_eq`: an immersion at a point between
  manifolds of equal finite dimension is regular there.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218 (2013),
  Chapter 4.
-/

public section

namespace Manifold.IsImmersion

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {J : ModelWithCorners 𝕜 E' H'} [TopologicalSpace N] [ChartedSpace H' N]

variable (I J) in
/-- Every map from an empty manifold `M` is a `C^n` immersion, for every `n`. -/
theorem of_isEmpty [IsEmpty M] (n : WithTop ℕ∞) (f : M → N) : IsImmersion I J n f :=
  IsImmersionOfComplement.isImmersion (F := E') isEmptyElim

variable (I J) in
/-- Every map from an empty manifold `M` is a `C^n` smooth embedding, for every `n`: it is an
immersion (`Manifold.IsImmersion.of_isEmpty`) and a topological embedding. -/
theorem _root_.Manifold.IsSmoothEmbedding.of_isEmpty [IsEmpty M] (n : WithTop ℕ∞) (f : M → N) :
    IsSmoothEmbedding I J n f :=
  ⟨IsImmersion.of_isEmpty I J n f, .of_subsingleton f⟩

/-- **An immersion at a point does not lower dimension**: if `f : M → N` is a `C^n` immersion at
some point `x`, for any `n`, and the model of `N` is finite-dimensional, then the model of `M` has
dimension at most that of the model of `N`. -/
theorem _root_.Manifold.IsImmersionAt.finrank_le [FiniteDimensional 𝕜 E'] {n : WithTop ℕ∞}
    {f : M → N} {x : M} (h : IsImmersionAt I J n f x) :
    Module.finrank 𝕜 E ≤ Module.finrank 𝕜 E' :=
  LinearMap.finrank_le_finrank_of_injective
    (f := (h.equiv : E × h.complement →L[𝕜] E').toLinearMap.comp (LinearMap.inl 𝕜 E h.complement))
    (h.equiv.injective.comp LinearMap.inl_injective)

/-- **An immersion does not lower dimension**: a `C^n` immersion `f`, for any `n`, from a nonempty
manifold `M` into a manifold `N` with finite-dimensional model has source model of dimension at
most that of the target model. -/
theorem finrank_le [FiniteDimensional 𝕜 E'] [Nonempty M] {n : WithTop ℕ∞} {f : M → N}
    (h : IsImmersion I J n f) : Module.finrank 𝕜 E ≤ Module.finrank 𝕜 E' :=
  (h.isImmersionAt (Classical.arbitrary M)).finrank_le

end Manifold.IsImmersion

namespace Manifold.IsImmersionAt

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {n : WithTop ℕ∞} {g : N → M} {z : N}

/-- A `C^n` immersion `g` at `z`, `n ≠ 0`, into a manifold whose model is finite-dimensional, of
the same `finrank` as the source's model, has onto differential at `z`: `z` is a regular point
of `g`. -/
theorem isRegularPoint_of_finrank_eq (h : IsImmersionAt J I n g z) (hn : n ≠ 0)
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E) : TauCeti.IsRegularPoint J I g z :=
  TauCeti.isRegularPoint_iff.2 ((TauCeti.isInvertible_mfderiv_iff_injective hdim).2
    (h.mfderiv_injective hn)).surjective

end Manifold.IsImmersionAt

end
