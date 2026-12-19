/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Relative
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.SplitMono

/-!
# Relative singular chains of a subpair

A map of topological pairs `f : (X, A) ⟶ (X', A')` whose ambient map is injective and with
`A = f⁻¹(A')` induces, in every degree, a split monomorphism of relative singular chains
(`TopPair.isSplitMono_singularChainComplexMap_f`); so the relative chain functor sends it to a
monomorphism in every degree (`TopPair.mono_singularChainComplexFunctor_obj_map_f`).
It is the case of the singular pairs of `SSetPair.isSplitMono_chainComplexMap_f`: a singular
simplex of `X` whose image lies in `A'` lies in `A`, and so comes from a singular simplex of `A`,
since `A` is embedded in `X`.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w v u

namespace TopPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {P P' : TopPair.{w}} (f : P ⟶ P') (R : C)

/-- **Relative chains of a subpair.** If the ambient map of a map of topological pairs
`f : (X, A) ⟶ (X', A')` is injective and a point of `X` lies in `A` as soon as its image lies in
`A'`, then in each degree the map of relative singular chains induced by `f` is a split
monomorphism. -/
lemma isSplitMono_singularChainComplexMap_f (hf : Function.Injective (Hom.fst f))
    (hA : ∀ x, Hom.fst f x ∈ Set.range P'.map → x ∈ Set.range P.map) (n : ℕ) :
    IsSplitMono ((singularChainComplexMap f R).f n) := by
  have : Mono (toSSetPair.map f).right := by
    rw [toSSetPair_map_right]
    have : Mono (Hom.fst f) := (TopCat.mono_iff_injective _).2 hf
    exact Functor.map_mono _ _
  refine SSetPair.isSplitMono_chainComplexMap_f _ R (fun n x hx ↦ ?_) n
  have hx' := (P'.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ _).1 hx
  refine (P.isEmbedding_map.isInducing.mem_range_toSSet_map_app_iff _ _).2 ?_
  rintro _ ⟨p, rfl⟩
  -- The simplex of `X'` is that of `X` followed by `f`, by
  -- `TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app`, which is `rfl`; `rw` cannot use it here, since
  -- the simplicial sets of `toSSetPair` are those of `TopCat.toSSet` only up to unfolding.
  exact hA _ (hx' ⟨p, rfl⟩)

/-- `TopPair.isSplitMono_singularChainComplexMap_f`, for the relative singular chain functor: the
map of relative chains of a subpair is a monomorphism in each degree. -/
lemma mono_singularChainComplexFunctor_obj_map_f (hf : Function.Injective (Hom.fst f))
    (hA : ∀ x, Hom.fst f x ∈ Set.range P'.map → x ∈ Set.range P.map) (n : ℕ) :
    Mono ((((singularChainComplexFunctor C).obj R).map f).f n) := by
  have := isSplitMono_singularChainComplexMap_f f R hf hA n
  rw [singularChainComplexFunctor_obj_map, HomologicalComplex.comp_f,
    HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f, HomologicalComplex.eqToHom_f]
  infer_instance

end TopPair

end
