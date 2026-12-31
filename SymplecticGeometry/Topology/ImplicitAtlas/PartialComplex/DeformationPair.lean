/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute

/-!
# Points of the deformation pairs

Tau Ceti's deformation pair functor `TauCeti.ImplicitAtlas.Core.deformationPairFunctor` takes
each object to the pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)`, and its physical boundary pairs
`TauCeti.ImplicitAtlasWithBoundary.boundaryPairPresheaf` take each object to
`(∂ₓD, ∂ₓD ∖ Z_K)`. Tau Ceti's `@[simp]` lemma
`TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj` rewrites a deformation pair to
`TauCeti.TopPair.ofSubset …` where the pair occurs as a term. But `simp` cannot use it where the
pair occurs in the type of a point: the type `α` of an equation `@Eq α a b` between points of
`(… .obj Y).fst`, or the type of the bound point in an ext goal. Such points stay typed as points
of `(… .obj Y).fst`, and the lemmas of `simp` about points of `D_(I,J,B)`, such as
`ConcreteCategory.id_apply` and `ConcreteCategory.comp_apply`, do not apply to them. For the
physical boundary pairs Tau Ceti has no such `obj` lemma for `boundaryPairPresheaf` at all.

This file gives the lemmas that bridge the two readings:

* `TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_fst_eq_iff` and
  `TauCeti.ImplicitAtlasWithBoundary.boundaryPairPresheaf_obj_obj_fst_eq_iff` retype equations
  between points, so that `simp` can close them;
* `TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_hom_ext` is an ext lemma for maps out of
  a deformation pair whose points lie in `D_(I,J,B)`;
* `TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_id_fst_apply` and
  `TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_comp_fst_apply` evaluate identities and
  composites at such points.

If Tau Ceti's definitions come to unfold at reducible transparency, so that `simp` sees the types
of these points as `D_(I,J,B)` and `∂ₓD`, the lemmas that `simp` then no longer needs can go.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5 (the deformation
  pairs) [Pardon2016].
-/

public section

open CategoryTheory TopologicalSpace

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type u} [TopologicalSpace X]
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}

/-- An equation between points of `D_(I,J,B)`, read in the ambient space of Tau Ceti's deformation
pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)`, is one in `D_(I,J,B)`. As a `simp` lemma it retypes such an
equation, so that `simp` closes it once its two sides agree: `simp` closes a goal `a = a` only
in a type that it sees without unfolding the deformation pair. -/
@[simp]
theorem deformationPairFunctor_obj_fst_eq_iff (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (K : Set X) (Y : SingleObj ((α : B) → Γ α))
    (a b : 𝒜.deformationSpace I hJB) :
    Eq (α := ((𝒜.deformationPairFunctor I hJB K).obj Y).fst) a b ↔ a = b :=
  Iff.rfl

/-- **Extensionality for maps out of a deformation pair**: two maps of pairs out of
`(D_(I,J,B), D_(I,J,B) ∖ Z_K)` are equal once their maps of ambient spaces agree at each point of
`D_(I,J,B)`. The points are those of the deformation space, not of the ambient space of the pair,
which is `D_(I,J,B)` only by unfolding the deformation pair functor, so that `simp` lemmas about
points of `D_(I,J,B)` apply to them. -/
@[ext]
theorem deformationPairFunctor_obj_hom_ext {I : Finset A}
    {J B : Finset A} {hJB : J ⊆ B} {K : Set X} {y : SingleObj ((α : B) → Γ α)} {Q : TopPair.{u}}
    {f g : (𝒜.deformationPairFunctor I hJB K).obj y ⟶ Q}
    (h : ∀ p : 𝒜.deformationSpace I hJB, TopPair.Hom.fst f p = TopPair.Hom.fst g p) : f = g :=
  TopPair.hom_ext_of_fst _ (ConcreteCategory.hom_ext _ _ h)

/-- The identity of a deformation pair is the identity at each point of `D_(I,J,B)`. It is not a
`simp` lemma, since `simp` first rewrites its left side by `TopPair.Hom.fst_id`; it is meant for
`simp [-TopPair.Hom.fst_id, deformationPairFunctor_obj_id_fst_apply]` after `ext`
(`TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_hom_ext`), where the point does not have
the type that `ConcreteCategory.id_apply` asks for. -/
theorem deformationPairFunctor_obj_id_fst_apply (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) (K : Set X) (y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationSpace I hJB) :
    Eq (α := 𝒜.deformationSpace I hJB)
      (TopPair.Hom.fst (𝟙 ((𝒜.deformationPairFunctor I hJB K).obj y)) p) p :=
  rfl

/-- A composite of maps of pairs, from the deformation pair of `D^{𝒜'}_(I',J',B)` and `K'`
through that of `D^𝒜_(I,J,B)` and `K`, at a point of `D^{𝒜'}_(I',J',B)`, with the intermediate
point read in `D^𝒜_(I,J,B)`. The two pairs may differ in their atlases, index sets and supports.
It is not a `simp` lemma, since `simp` first rewrites its left side by `TopPair.Hom.fst_comp`; it
is meant for `simp [-TopPair.Hom.fst_comp, deformationPairFunctor_obj_comp_fst_apply]`, where the
points do not have the types that `ConcreteCategory.comp_apply` asks for. -/
theorem deformationPairFunctor_obj_comp_fst_apply
    {I I' J J' B : Finset A} {hJB : J ⊆ B} {hJ'B : J' ⊆ B} {K K' : Set X}
    {y : SingleObj ((α : B) → Γ α)} {Q : TopPair.{u}}
    (f : (𝒜'.deformationPairFunctor I' hJ'B K').obj y ⟶ (𝒜.deformationPairFunctor I hJB K).obj y)
    (g : (𝒜.deformationPairFunctor I hJB K).obj y ⟶ Q) (p : 𝒜'.deformationSpace I' hJ'B) :
    TopPair.Hom.fst (f ≫ g) p =
      TopPair.Hom.fst g (TopPair.Hom.fst f p : 𝒜.deformationSpace I hJB) :=
  rfl

end TauCeti.ImplicitAtlas.Core

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}

/-- An equation between points of `∂ₓD`, read in the ambient space of Tau Ceti's physical boundary
pair `(∂ₓD, ∂ₓD ∖ Z_K)`, is one in `∂ₓD`, as in
`TauCeti.ImplicitAtlas.Core.deformationPairFunctor_obj_fst_eq_iff`. -/
@[simp]
theorem boundaryPairPresheaf_obj_obj_fst_eq_iff
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ)
    (Y : SingleObj ((α : B) → Γ α)) (a b : 𝒜.deformationBoundary I hJB) :
    Eq (α := (((𝒜.boundaryPairPresheaf I hJB).obj K).obj Y).fst) a b ↔ a = b :=
  Iff.rfl

end TauCeti.ImplicitAtlasWithBoundary

end
