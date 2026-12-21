/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-!
# Reparametrising immersions and smooth embeddings across two models

Tau Ceti's `TauCeti.isImmersion_comp_diffeomorph`, `TauCeti.isSmoothEmbedding_comp_diffeomorph`
and `TauCeti.SmoothEmbedding.compDiffeomorph` reparametrise an immersion or a smooth embedding
`f : M → N` by a diffeomorphism `e : M' ≃ M` for which `M'` and `M` have the same model with
corners. This file allows `M'` and `M` to be modelled on different spaces, when the source `M'`
and the target `N` have no boundary and `N` has a finite-dimensional model: then being an
immersion is a condition on the differential alone, and the differential of `f ∘ e` is that of
`f` after the linear isomorphism `de`. In the same setting, a diffeomorphism between two models
is itself a smooth embedding, by Tau Ceti's `Diffeomorph.isSmoothEmbedding_comp` applied to the
identity; Tau Ceti's `TauCeti.isSmoothEmbedding_diffeomorph` covers only one model. On the side
of the target, `TauCeti.SmoothEmbedding.transDiffeomorphOfBoundaryless` bundles Tau Ceti's
`Diffeomorph.isSmoothEmbedding_comp`, the transport of an embedding by a diffeomorphism of the
target onto a manifold on another model, as Tau Ceti's `TauCeti.SmoothEmbedding.transDiffeomorph`
does on one model.

The proof of `TauCeti.isImmersion_comp_diffeomorph_of_boundaryless` follows that of Tau Ceti's
`Diffeomorph.isImmersion_comp`, which composes on the other side, with Tau Ceti's
`IsLocalDiffeomorphAt.injective_mfderiv_comp_iff`, applied to `e` as a local diffeomorphism at
each point, in place of the chain rule. The bundled
`TauCeti.SmoothEmbedding.compDiffeomorphOfBoundaryless` and its lemmas follow Tau Ceti's
`TauCeti.SmoothEmbedding.compDiffeomorph` and its lemmas; its differential and the range of that
differential come from Tau Ceti's `IsLocalDiffeomorphAt.mfderiv_comp` and
`IsLocalDiffeomorphAt.range_mfderiv_comp`, applied in the same way.

Conversely, two smooth embeddings with the same image differ by a diffeomorphism of their sources,
by Tau Ceti's `Manifold.IsSmoothEmbedding.exists_diffeomorph_of_range_eq`, so their differentials
have the same range at points with the same value
(`Manifold.IsSmoothEmbedding.range_mfderiv_eq_of_range_eq`): the image of the differential of an
embedding at a point depends only on the image of the embedding.

## Main results

* `TauCeti.isImmersion_comp_diffeomorph_of_boundaryless`: precomposing an immersion with a
  diffeomorphism from a manifold on another model gives an immersion.
* `TauCeti.isSmoothEmbedding_comp_diffeomorph_of_boundaryless`: the same for smooth embeddings.
* `Diffeomorph.isSmoothEmbedding`: a diffeomorphism between boundaryless manifolds on different
  models, with a finite-dimensional target model, is a smooth embedding.
* `TauCeti.SmoothEmbedding.comp_transDiffeomorph_symm`: applying a diffeomorphism `φ` after the
  transport of an embedding by `φ⁻¹` gives back the embedding.
* `Manifold.IsSmoothEmbedding.range_mfderiv_eq_of_range_eq`: two smooth embeddings with the same
  image have differentials with the same range at points with the same value.
* `Manifold.IsSmoothEmbedding.range_mfderiv_eq_of_range_eq_inter`: the same when the image of one
  embedding is the part of the image of the other in an open set.

## Main definitions

* `TauCeti.SmoothEmbedding.compDiffeomorphOfBoundaryless`: a bundled smooth embedding
  reparametrised by a diffeomorphism from a manifold on another model.
* `TauCeti.SmoothEmbedding.transDiffeomorphOfBoundaryless`: a bundled smooth embedding
  transported by a diffeomorphism onto a manifold on another model.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Chapter 1, for immersions and
  embeddings and their behaviour under composition.
-/

public section

noncomputable section

namespace TauCeti

open _root_.Manifold Set
open scoped _root_.Manifold ContDiff

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' E'' H H' G M M' N : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 E'' G}
  [I'.Boundaryless] [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H' M']
  [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} [IsManifold I' n M'] [IsManifold J n N] {f : M → N}

/-- Reparametrising a `C^n` immersion `f : M → N`, `1 ≤ n`, by a diffeomorphism `e : M' ≃ M`
gives an immersion `f ∘ e`, also when `M'` has a different model from `M`, provided `M'` and `N`
have no boundary and `N` has a finite-dimensional model. -/
theorem isImmersion_comp_diffeomorph_of_boundaryless (e : M' ≃ₘ^n⟮I', I⟯ M) (hn : 1 ≤ n)
    (h : IsImmersion I J n f) : IsImmersion I' J n (f ∘ e) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  exact (h.contMDiff.comp e.contMDiff).isImmersion_of_injective_mfderiv hn fun x ↦
    ((e.isLocalDiffeomorph x).injective_mfderiv_comp_iff hn0).2 (h.mfderiv_injective hn0 (e x))

/-- Reparametrising a `C^n` smooth embedding `f : M → N`, `1 ≤ n`, by a diffeomorphism
`e : M' ≃ M` gives a smooth embedding `f ∘ e`, also when `M'` has a different model from `M`,
provided `M'` and `N` have no boundary and `N` has a finite-dimensional model. -/
theorem isSmoothEmbedding_comp_diffeomorph_of_boundaryless (e : M' ≃ₘ^n⟮I', I⟯ M) (hn : 1 ≤ n)
    (h : IsSmoothEmbedding I J n f) : IsSmoothEmbedding I' J n (f ∘ e) :=
  ⟨isImmersion_comp_diffeomorph_of_boundaryless e hn h.isImmersion,
    h.isEmbedding.comp e.toHomeomorph.isEmbedding⟩

/-- A `C^n` diffeomorphism `Φ : M' ≃ N`, `1 ≤ n`, is a smooth embedding, also when `M'` and `N`
have different models, provided both have no boundary and `N` has a finite-dimensional model. -/
theorem _root_.Diffeomorph.isSmoothEmbedding (Φ : M' ≃ₘ^n⟮I', J⟯ N) (hn : 1 ≤ n) :
    IsSmoothEmbedding I' J n Φ :=
  Φ.isSmoothEmbedding_comp (f := id) hn IsSmoothEmbedding.id

namespace SmoothEmbedding

/-- **Reparametrisation across two models.** A `C^n` diffeomorphism `e : M' ≃ M`, `1 ≤ n`, turns
a bundled smooth embedding `f : M → N` into the bundled smooth embedding `f ∘ e : M' → N`, for a
boundaryless `M'` whose model may differ from that of `M`, and a boundaryless `N` with a
finite-dimensional model. -/
def compDiffeomorphOfBoundaryless (f : SmoothEmbedding I J n M N) (e : M' ≃ₘ^n⟮I', I⟯ M)
    (hn : 1 ≤ n) : SmoothEmbedding I' J n M' N :=
  SmoothEmbedding.ofIsSmoothEmbedding (f ∘ e)
    (isSmoothEmbedding_comp_diffeomorph_of_boundaryless e hn f.isSmoothEmbedding)

@[simp]
theorem compDiffeomorphOfBoundaryless_apply (f : SmoothEmbedding I J n M N)
    (e : M' ≃ₘ^n⟮I', I⟯ M) (hn : 1 ≤ n) (x : M') :
    f.compDiffeomorphOfBoundaryless e hn x = f (e x) := by
  simp only [compDiffeomorphOfBoundaryless, ofIsSmoothEmbedding_apply, Function.comp_apply]

@[simp]
theorem coe_compDiffeomorphOfBoundaryless (f : SmoothEmbedding I J n M N)
    (e : M' ≃ₘ^n⟮I', I⟯ M) (hn : 1 ≤ n) :
    ⇑(f.compDiffeomorphOfBoundaryless e hn) = f ∘ e :=
  funext (compDiffeomorphOfBoundaryless_apply f e hn)

/-- Reparametrisation does not move the image of an embedding. Not a `simp` lemma:
`coe_compDiffeomorphOfBoundaryless` rewrites its left-hand side. -/
theorem range_compDiffeomorphOfBoundaryless (f : SmoothEmbedding I J n M N)
    (e : M' ≃ₘ^n⟮I', I⟯ M) (hn : 1 ≤ n) :
    range (f.compDiffeomorphOfBoundaryless e hn) = range f := by
  rw [coe_compDiffeomorphOfBoundaryless]
  exact (EquivLike.surjective e).range_comp _

/-- **Chain rule for reparametrisation across two models.** The differential of
`f.compDiffeomorphOfBoundaryless e hn` at `x` is that of `f` at `e x` after that of `e` at `x`. -/
theorem mfderiv_compDiffeomorphOfBoundaryless (f : SmoothEmbedding I J n M N)
    (e : M' ≃ₘ^n⟮I', I⟯ M) (hn : 1 ≤ n) (x : M') :
    mfderiv I' J (f.compDiffeomorphOfBoundaryless e hn) x =
      (mfderiv I J f (e x)).comp (mfderiv I' I e x) := by
  rw [coe_compDiffeomorphOfBoundaryless]
  exact (e.isLocalDiffeomorph x).mfderiv_comp (by rintro rfl; simp at hn) f

/-- Reparametrisation across two models does not move the tangent image: the range of the
differential of `f.compDiffeomorphOfBoundaryless e hn` at `x` is that of the differential of `f`
at `e x`. -/
theorem range_mfderiv_compDiffeomorphOfBoundaryless (f : SmoothEmbedding I J n M N)
    (e : M' ≃ₘ^n⟮I', I⟯ M) (hn : 1 ≤ n) (x : M') :
    (mfderiv I' J (f.compDiffeomorphOfBoundaryless e hn) x).range =
      (mfderiv I J f (e x)).range := by
  rw [coe_compDiffeomorphOfBoundaryless]
  exact (e.isLocalDiffeomorph x).range_mfderiv_comp (by rintro rfl; simp at hn)

/-- On a single boundaryless model, reparametrisation across two models is Tau Ceti's
`SmoothEmbedding.compDiffeomorph`. -/
theorem compDiffeomorphOfBoundaryless_eq_compDiffeomorph {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [I.Boundaryless] [IsManifold I n X]
    (f : SmoothEmbedding I J n M N) (e : X ≃ₘ^n⟮I, I⟯ M) (hn : 1 ≤ n) :
    f.compDiffeomorphOfBoundaryless e hn = f.compDiffeomorph e :=
  SmoothEmbedding.ext fun x ↦ by simp

/-- Reparametrising twice across two models is reparametrising by the composite
diffeomorphism. -/
@[simp]
theorem compDiffeomorphOfBoundaryless_compDiffeomorphOfBoundaryless
    {F H'' M'' : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace H'']
    {I'' : ModelWithCorners 𝕜 F H''} [I''.Boundaryless]
    [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' n M'']
    (f : SmoothEmbedding I J n M N) (e : M' ≃ₘ^n⟮I', I⟯ M) (e' : M'' ≃ₘ^n⟮I'', I'⟯ M')
    (hn : 1 ≤ n) :
    (f.compDiffeomorphOfBoundaryless e hn).compDiffeomorphOfBoundaryless e' hn =
      f.compDiffeomorphOfBoundaryless (e'.trans e) hn :=
  SmoothEmbedding.ext fun x ↦ by simp

end SmoothEmbedding

namespace SmoothEmbedding

section TransDiffeomorphOfBoundaryless

variable {𝕜 : Type*} [RCLike 𝕜]
  {E E' E'' H G G' M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [FiniteDimensional 𝕜 E'']
  [TopologicalSpace H] [TopologicalSpace G] [TopologicalSpace G']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {K : ModelWithCorners 𝕜 E'' G'}
  [I.Boundaryless] [K.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace P] [ChartedSpace G' P]
  {n : ℕ∞ω} [IsManifold I n M] [IsManifold K n P]

/-- **Ambient transport across two models.** A `C^n` diffeomorphism `e : N ≃ P`, `1 ≤ n`, turns a
bundled smooth embedding `f : M → N` into the bundled smooth embedding `e ∘ f : M → P`, for a
boundaryless `M` and a boundaryless `P` with a finite-dimensional model that may differ from
that of `N`. -/
def transDiffeomorphOfBoundaryless (f : SmoothEmbedding I J n M N) (e : N ≃ₘ^n⟮J, K⟯ P)
    (hn : 1 ≤ n) : SmoothEmbedding I K n M P :=
  SmoothEmbedding.ofIsSmoothEmbedding (e ∘ f) (e.isSmoothEmbedding_comp hn f.isSmoothEmbedding)

@[simp]
theorem transDiffeomorphOfBoundaryless_apply (f : SmoothEmbedding I J n M N)
    (e : N ≃ₘ^n⟮J, K⟯ P) (hn : 1 ≤ n) (x : M) :
    f.transDiffeomorphOfBoundaryless e hn x = e (f x) := by
  simp only [transDiffeomorphOfBoundaryless, ofIsSmoothEmbedding_apply, Function.comp_apply]

@[simp]
theorem coe_transDiffeomorphOfBoundaryless (f : SmoothEmbedding I J n M N)
    (e : N ≃ₘ^n⟮J, K⟯ P) (hn : 1 ≤ n) :
    ⇑(f.transDiffeomorphOfBoundaryless e hn) = e ∘ f :=
  funext (transDiffeomorphOfBoundaryless_apply f e hn)

end TransDiffeomorphOfBoundaryless

section TransDiffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' H G M N P : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E']
  [NormedSpace 𝕜 E'] [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace G N]
  [TopologicalSpace P] [ChartedSpace G P] {n : ℕ∞ω} [IsManifold J n P]

/-- Transporting a smooth embedding `f : M → N` by the inverse of a diffeomorphism
`φ : P ≃ N` and then applying `φ` gives back `f`: `φ ∘ (φ⁻¹ ∘ f) = f`. -/
theorem comp_transDiffeomorph_symm (f : SmoothEmbedding I J n M N) (φ : P ≃ₘ^n⟮J, J⟯ N) :
    φ ∘ f.transDiffeomorph φ.symm = f := by
  funext y
  simp

end TransDiffeomorph

end SmoothEmbedding

section RangeEq

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' F H H' G M P N : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} {J : ModelWithCorners 𝕜 F G}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace P] [ChartedSpace H' P]
  [TopologicalSpace N] [ChartedSpace G N] {n : ℕ∞ω} {f : M → N} {g : P → N}

/-- **Smooth embeddings with the same image have the same tangent images.** If `f : M → N` and
`g : P → N` are `C^n` smooth embeddings, `n ≠ 0`, with the same image, and `f x = g y`, then the
differential of `f` at `x` and that of `g` at `y` have the same range. The sources `M` and `P` may
have different models. -/
theorem _root_.Manifold.IsSmoothEmbedding.range_mfderiv_eq_of_range_eq
    (hf : IsSmoothEmbedding I J n f) (hg : IsSmoothEmbedding I' J n g) (h : range f = range g)
    (hn : n ≠ 0) {x : M} {y : P} (hxy : f x = g y) :
    (mfderiv I J f x).range = (mfderiv I' J g y).range := by
  obtain ⟨e, he⟩ := hf.exists_diffeomorph_of_range_eq hg h
  have hy : e x = y := hg.isEmbedding.injective ((he x).trans hxy)
  rw [← show g ∘ e = f from funext he, (e.isLocalDiffeomorph x).range_mfderiv_comp hn, hy]

/-- **Tangent images of a smooth embedding depend only on its image near the point.** If
`f : M → N` and `g : P → N` are `C^n` smooth embeddings, `n ≠ 0`, and the image of `f` is the part
of that of `g` in an open set `V`, then at points with `f x = g y` the differentials of `f` and `g`
have the same range. -/
theorem _root_.Manifold.IsSmoothEmbedding.range_mfderiv_eq_of_range_eq_inter [IsManifold I' n P]
    (hf : IsSmoothEmbedding I J n f) (hg : IsSmoothEmbedding I' J n g) {V : Set N} (hV : IsOpen V)
    (h : range f = range g ∩ V) (hn : n ≠ 0) {x : M} {y : P} (hxy : f x = g y) :
    (mfderiv I J f x).range = (mfderiv I' J g y).range := by
  have hy : y ∈ g ⁻¹' V := by
    rw [mem_preimage, ← hxy]
    exact (h ▸ mem_range_self x : f x ∈ range g ∩ V).2
  let U : TopologicalSpace.Opens P := ⟨g ⁻¹' V, hV.preimage hg.contMDiff.continuous⟩
  have hU : range (g ∘ (Subtype.val : U → P)) = range g ∩ V := by
    rw [range_comp, Subtype.range_coe, ← image_preimage_eq_range_inter]
    exact congrArg (g '' ·) TopologicalSpace.Opens.coe_mk
  rw [hf.range_mfderiv_eq_of_range_eq (hg.comp_subtypeVal U) (h.trans hU.symm) hn
    (y := ⟨y, hy⟩) hxy,
    (isLocalDiffeomorph_subtype_val (I := I') (n := n) ⟨y, hy⟩).range_mfderiv_comp hn]

end RangeEq

end TauCeti

end
