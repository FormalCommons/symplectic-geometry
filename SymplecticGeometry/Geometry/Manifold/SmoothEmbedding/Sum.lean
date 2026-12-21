/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import TauCeti.Geometry.Manifold.Immersion.Basic
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# Smooth embeddings of a disjoint union

For manifolds `M` and `M'` modelled on the same `I`, the inclusions `Sum.inl : M → M ⊕ M'` and
`Sum.inr : M' → M ⊕ M'` are local diffeomorphisms. Hence two immersions `f : M → N` and
`g : M' → N` glue to an immersion `Sum.elim f g`, when the model of `N` is finite-dimensional,
and two smooth embeddings with disjoint closed images glue to a smooth embedding.

## Main results

* `Manifold.isLocalDiffeomorph_inl`, `Manifold.isLocalDiffeomorph_inr`: the inclusions of the
  summands of a disjoint union are local diffeomorphisms.
* `Manifold.IsImmersion.sumElim`: two immersions into a manifold with a finite-dimensional model
  glue to an immersion of the disjoint union.
* `Manifold.IsSmoothEmbedding.sumElim`: two smooth embeddings with disjoint closed images glue to
  a smooth embedding of the disjoint union.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], second edition, Springer GTM 218
  (2013), Chapter 4 (immersions and embeddings).
-/

public section

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {M M' N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M']
  [ChartedSpace H M'] [TopologicalSpace N] [ChartedSpace H' N] {n : ℕ∞ω}

variable (I M M' n) in
/-- **The left inclusion of a disjoint union is a local diffeomorphism**: it is a partial
diffeomorphism from `M` onto the open set `range Sum.inl`, with inverse `Sum.elim id (const x)`
there for any `x : M`. -/
theorem isLocalDiffeomorph_inl [IsManifold I n M] [IsManifold I n M'] :
    IsLocalDiffeomorph I I n (@Sum.inl M M') := fun x ↦
  PartialDiffeomorph.isLocalDiffeomorphAt (I := I) (J := I) (M := M) (N := M ⊕ M') (n := n)
    { toFun := Sum.inl
      invFun := Sum.elim id fun _ ↦ x
      source := univ
      target := range Sum.inl
      map_source' := fun y _ ↦ mem_range_self y
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun _ _ ↦ rfl
      right_inv' := by
        rintro _ ⟨y, rfl⟩
        rfl
      open_source := isOpen_univ
      open_target := isOpen_range_inl
      contMDiffOn_toFun := ContMDiff.inl.contMDiffOn
      contMDiffOn_invFun := (contMDiff_id.sumElim contMDiff_const).contMDiffOn }
    (mem_univ x)

variable (I M M' n) in
/-- **The right inclusion of a disjoint union is a local diffeomorphism.** -/
theorem isLocalDiffeomorph_inr [IsManifold I n M] [IsManifold I n M'] :
    IsLocalDiffeomorph I I n (@Sum.inr M M') := fun x ↦
  PartialDiffeomorph.isLocalDiffeomorphAt (I := I) (J := I) (M := M') (N := M ⊕ M') (n := n)
    { toFun := Sum.inr
      invFun := Sum.elim (fun _ ↦ x) id
      source := univ
      target := range Sum.inr
      map_source' := fun y _ ↦ mem_range_self y
      map_target' := fun _ _ ↦ mem_univ _
      left_inv' := fun _ _ ↦ rfl
      right_inv' := by
        rintro _ ⟨y, rfl⟩
        rfl
      open_source := isOpen_univ
      open_target := isOpen_range_inr
      contMDiffOn_toFun := ContMDiff.inr.contMDiffOn
      contMDiffOn_invFun := (contMDiff_const.sumElim contMDiff_id).contMDiffOn }
    (mem_univ x)

/-- **Two immersions glue to an immersion of the disjoint union**, when the model of the target
is finite-dimensional. -/
theorem IsImmersion.sumElim [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E'] [IsManifold I n M]
    [IsManifold I n M'] {f : M → N} {g : M' → N} (hf : IsImmersion I J n f)
    (hg : IsImmersion I J n g) :
    IsImmersion I J n (Sum.elim f g) := by
  refine TauCeti.isImmersion_iff_forall_isImmersionAt.2 ?_
  rintro (x | x)
  · exact (TauCeti.isImmersionAt_comp_isLocalDiffeomorphAt_iff
      (isLocalDiffeomorph_inl I M M' n x)).1 (hf.isImmersionAt x)
  · exact (TauCeti.isImmersionAt_comp_isLocalDiffeomorphAt_iff
      (isLocalDiffeomorph_inr I M M' n x)).1 (hg.isImmersionAt x)

/-- **Two smooth embeddings with disjoint closed images glue to a smooth embedding** of the
disjoint union, when the model of the target is finite-dimensional. -/
theorem IsSmoothEmbedding.sumElim [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E']
    [IsManifold I n M] [IsManifold I n M'] {f : M → N} {g : M' → N}
    (hf : IsSmoothEmbedding I J n f) (hg : IsSmoothEmbedding I J n g) (hfc : IsClosed (range f))
    (hgc : IsClosed (range g))
    (hfg : Disjoint (range f) (range g)) :
    IsSmoothEmbedding I J n (Sum.elim f g) :=
  ⟨hf.isImmersion.sumElim hg.isImmersion,
    ((⟨hf.isEmbedding, hfc⟩ : IsClosedEmbedding _).sumElim
      (⟨hg.isEmbedding, hgc⟩ : IsClosedEmbedding _)
      (hf.isEmbedding.injective.sumElim hg.isEmbedding.injective fun a b h ↦
        hfg.ne_of_mem (mem_range_self a) (mem_range_self b) h)).isEmbedding⟩

end Manifold

end
