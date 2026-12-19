/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative

/-!
# Relative chains of a subpair

Let `f : P ⟶ P'` be a map of pairs of simplicial sets whose ambient map is a monomorphism and
whose subspace is the preimage of that of `P'`: a simplex of the ambient space of `P` whose image
comes from the subspace of `P'` comes from the subspace of `P`. Then in every degree the map of
relative chains `SSetPair.chainComplexMap f R` is a split monomorphism
(`SSetPair.isSplitMono_chainComplexMap_f`).

A retraction of the ambient chains sends each simplex in the image of `f` back to the simplex it
comes from and the other simplices to zero. By the preimage condition it sends the chains of the
subspace of `P'` to those of the subspace of `P`, so it descends to relative chains. This is the
argument of Tau Ceti's `TauCeti.TopTriple.isSplitMono_singularChainComplexMap_innerToTotal_f`,
for the inclusion of the subspace of a triple, applied to a map of pairs.
-/

public section

open CategoryTheory Limits Opposite Simplicial

universe w v u

namespace SSetPair

variable {C : Type u} [Category.{v} C] [HasCoproducts.{w} C] [Preadditive C]
  {P P' : SSetPair.{w}} (f : P ⟶ P') (R : C)

open Classical in
/-- The retraction of the ambient chains of `f`: a simplex in the image of `f.right` goes to one
simplex that it comes from, and the other simplices go to zero. -/
private noncomputable def ambientRetraction (n : ℕ) :
    (P'.right.chainComplex R).X n ⟶ (P.right.chainComplex R).X n :=
  Cofan.IsColimit.desc (P'.right.isColimitChainComplexXCofan R n) fun y ↦
    if h : y ∈ Set.range (f.right.app (op ⦋n⦌)) then P.right.ιChainComplex h.choose else 0

open Classical in
@[reassoc]
private lemma ιChainComplex_ambientRetraction {n : ℕ} (y : P'.right _⦋n⦌) :
    P'.right.ιChainComplex y ≫ ambientRetraction f R n =
      if h : y ∈ Set.range (f.right.app (op ⦋n⦌)) then P.right.ιChainComplex h.choose
      else 0 := by
  exact Cofan.IsColimit.fac (P'.right.isColimitChainComplexXCofan R n) _ y

private lemma chainComplexMap_f_ambientRetraction [Mono f.right] (n : ℕ) :
    (SSet.chainComplexMap f.right R).f n ≫ ambientRetraction f R n = 𝟙 _ := by
  ext x
  have hx : f.right.app (op ⦋n⦌) x ∈ Set.range (f.right.app (op ⦋n⦌)) := ⟨x, rfl⟩
  have hinj : Function.Injective (f.right.app (op ⦋n⦌)) :=
    (mono_iff_injective _).1 inferInstance
  rw [SSet.ι_chainComplexMap_f_assoc, ιChainComplex_ambientRetraction,
    dite_eq_left_of_eq_true (eq_true hx), Category.comp_id, hinj hx.choose_spec]

variable {f} in
private lemma hom_ambientRetraction_π
    (hf : ∀ (n : ℕ) (x : P.right _⦋n⦌), f.right.app (op ⦋n⦌) x ∈ Set.range (P'.hom.app (op ⦋n⦌)) →
      x ∈ Set.range (P.hom.app (op ⦋n⦌))) (n : ℕ) :
    (SSet.chainComplexMap P'.hom R).f n ≫ ambientRetraction f R n ≫ (P.chainComplexπ R).f n =
      0 := by
  refine SSet.chainComplex_hom_ext (X := P'.left) (R := R) fun a ↦ ?_
  -- The target of `P'.hom` is `(𝟭 SSet).obj P'.right`, which `rw` does not unfold.
  rw [SSet.ι_chainComplexMap_f_assoc]
  dsimp only [Functor.id_obj]
  rw [ιChainComplex_ambientRetraction_assoc, comp_zero]
  split_ifs with h
  · obtain ⟨b, hb⟩ := hf n h.choose (by rw [h.choose_spec]; exact ⟨a, rfl⟩)
    rw [← hb, ← SSet.ι_chainComplexMap_f_assoc, P.chainComplex_condition_f, comp_zero]
  · rw [zero_comp]

/-- **Relative chains of a subpair.** If the ambient map of a map of pairs of simplicial sets
`f : P ⟶ P'` is a monomorphism and every simplex of the ambient space of `P` whose image comes
from the subspace of `P'` comes from the subspace of `P`, then in each degree the map of relative
chains induced by `f` is a split monomorphism. -/
lemma isSplitMono_chainComplexMap_f [Mono f.right]
    (hf : ∀ (n : ℕ) (x : P.right _⦋n⦌), f.right.app (op ⦋n⦌) x ∈ Set.range (P'.hom.app (op ⦋n⦌)) →
      x ∈ Set.range (P.hom.app (op ⦋n⦌))) (n : ℕ) :
    IsSplitMono ((chainComplexMap f R).f n) := by
  let ρ : (P'.chainComplex R).X n ⟶ (P.chainComplex R).X n :=
    (P'.isColimitCokernelCoforkChainComplexX R n).desc
      (CokernelCofork.ofπ _ (hom_ambientRetraction_π R hf n))
  have hρ : (P'.chainComplexπ R).f n ≫ ρ = ambientRetraction f R n ≫ (P.chainComplexπ R).f n :=
    (P'.isColimitCokernelCoforkChainComplexX R n).fac _ WalkingParallelPair.one
  have hπ : (P.chainComplexπ R).f n ≫ (chainComplexMap f R).f n =
      (SSet.chainComplexMap f.right R).f n ≫ (P'.chainComplexπ R).f n :=
    congrArg (fun g ↦ g.f n) (((chainComplexFunctorπ C).app R).naturality f).symm
  refine ⟨⟨ρ, (cancel_epi ((P.chainComplexπ R).f n)).1 ?_⟩⟩
  rw [reassoc_of% hπ, hρ, reassoc_of% chainComplexMap_f_ambientRetraction, Category.comp_id]

lemma mono_chainComplexMap_f [Mono f.right]
    (hf : ∀ (n : ℕ) (x : P.right _⦋n⦌), f.right.app (op ⦋n⦌) x ∈ Set.range (P'.hom.app (op ⦋n⦌)) →
      x ∈ Set.range (P.hom.app (op ⦋n⦌))) (n : ℕ) :
    Mono ((chainComplexMap f R).f n) :=
  have := isSplitMono_chainComplexMap_f f R hf n
  inferInstance

end SSetPair

end
