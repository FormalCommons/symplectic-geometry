/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMap.Basic
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import SymplecticGeometry.AlgebraicTopology.Singular.PairHomotopy

/-!
# Chain homotopies of the maps of relative chains induced by homotopic maps

Let `F` be a homotopy between continuous maps `g₀, g₁ : M → M'` that, at every time, sends no
point outside `S ⊆ M` into `T ⊆ M'`. It is a homotopy of maps of pairs
`(M, M ∖ S) → (M', M' ∖ T)` (Tau Ceti's `TopPair.ofSubsetHomotopy`), whose prism operator (Tau
Ceti's `TopPair.Homotopy.singularChainComplexMap`) is a chain homotopy between the chain maps
`TauCeti.localChainMap` induced by `g₀` and `g₁` (`TauCeti.localChainMapHomotopy`). These chain
homotopies are natural in maps of spaces that commute with the homotopies
(`TauCeti.localChainMap_f_comp_localChainMapHomotopy_hom`), by the naturality of the prism
operator (`TopPair.Homotopy.singularChainComplexMap_hom_comm`).

For monotone maps `Z`, `Z'` from the compact subsets of a space to the subsets of `M` and of `M'`,
their extensions to cochain complexes indexed by `ℤ` (Mathlib's `Homotopy.extend`) join the
components of the morphisms of K-presheaves of relative chains `TauCeti.localChainKPresheafMap`
induced by `g₀` and `g₁` (`TauCeti.localChainKPresheafMapHomotopy`). They are the chain-level form
of Tau Ceti's `TauCeti.localHomologyMap_eq_of_homotopy`, which is proved through the same
homotopy of maps of pairs.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1 (the prism operator).
-/

public section

noncomputable section

open CategoryTheory Limits Set TopologicalSpace HomologicalComplex

universe w v u

namespace TauCeti

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M M' : Type w} [TopologicalSpace M] [TopologicalSpace M'] {g₀ g₁ : C(M, M')}

/-- The chain homotopy of relative singular chains `C(M, M ∖ S) ⟶ C(M', M' ∖ T)` induced by a
homotopy `F` from `g₀` to `g₁` that sends no point outside `S` into `T` at any time: the prism
operator of the homotopy of maps of pairs that `F` gives. -/
def localChainMapHomotopy (F : g₀.Homotopy g₁) {S : Set M} {T : Set M'}
    (hF : ∀ (τ : unitInterval) (x : M), F (τ, x) ∈ T → x ∈ S) (h₀ : g₀ ⁻¹' T ⊆ S)
    (h₁ : g₁ ⁻¹' T ⊆ S) :
    Homotopy (localChainMap R g₀ h₀) (localChainMap R g₁ h₁) :=
  (Homotopy.ofEq (localChainMap_def R g₀ h₀)).trans
    (((TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom g₀) (g₁ := TopCat.ofHom g₁)
      (B := (Sᶜ : Set (TopCat.of M))) (B' := (Tᶜ : Set (TopCat.of M'))) F
      fun τ x hx h ↦ hx (hF τ x h)).singularChainComplexMap R).trans
      (Homotopy.ofEq (localChainMap_def R g₁ h₁).symm))

/-- The components of `TauCeti.localChainMapHomotopy` are those of the prism operator of the
homotopy of maps of pairs that `F` gives. -/
lemma localChainMapHomotopy_hom (F : g₀.Homotopy g₁) {S : Set M} {T : Set M'}
    (hF : ∀ (τ : unitInterval) (x : M), F (τ, x) ∈ T → x ∈ S) (h₀ : g₀ ⁻¹' T ⊆ S)
    (h₁ : g₁ ⁻¹' T ⊆ S) (i j : ℕ) :
    (localChainMapHomotopy R F hF h₀ h₁).hom i j =
      ((TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom g₀) (g₁ := TopCat.ofHom g₁)
        (B := (Sᶜ : Set (TopCat.of M))) (B' := (Tᶜ : Set (TopCat.of M'))) F
        fun τ x hx h ↦ hx (hF τ x h)).singularChainComplexMap R).hom i j := by
  simp only [localChainMapHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom, Pi.zero_apply,
    zero_add, add_zero]

/-- The prism operators of a homotopy `F` on `(M, M ∖ S)` and of a homotopy `F'` on
`(M₂, M₂ ∖ S₂)` commute with the chain maps induced by `u : M → M₂` and `v : M' → M₂'` when
`F' (τ, u x) = v (F (τ, x))`. -/
@[reassoc]
lemma localChainMap_f_comp_localChainMapHomotopy_hom {M₂ M₂' : Type w}
    [TopologicalSpace M₂] [TopologicalSpace M₂'] {g₀' g₁' : C(M₂, M₂')} (F : g₀.Homotopy g₁)
    (F' : g₀'.Homotopy g₁') {S : Set M} {T : Set M'} {S₂ : Set M₂} {T₂ : Set M₂'}
    (hF : ∀ (τ : unitInterval) (x : M), F (τ, x) ∈ T → x ∈ S) (h₀ : g₀ ⁻¹' T ⊆ S)
    (h₁ : g₁ ⁻¹' T ⊆ S) (hF' : ∀ (τ : unitInterval) (x : M₂), F' (τ, x) ∈ T₂ → x ∈ S₂)
    (h₀' : g₀' ⁻¹' T₂ ⊆ S₂) (h₁' : g₁' ⁻¹' T₂ ⊆ S₂) (u : C(M, M₂)) (v : C(M', M₂'))
    (hu : u ⁻¹' S₂ ⊆ S) (hv : v ⁻¹' T₂ ⊆ T) (huv : ∀ τ x, F' (τ, u x) = v (F (τ, x)))
    (i j : ℕ) :
    (localChainMap R u hu).f i ≫ (localChainMapHomotopy R F' hF' h₀' h₁').hom i j =
      (localChainMapHomotopy R F hF h₀ h₁).hom i j ≫ (localChainMap R v hv).f j := by
  rw [localChainMapHomotopy_hom, localChainMapHomotopy_hom, localChainMap_def, localChainMap_def]
  refine TopPair.Homotopy.singularChainComplexMap_hom_comm _ _ ?_ R i j
  ext q
  simp only [TopCat.hom_comp, ContinuousMap.comp_apply, TopCat.Homotopy.h_hom_apply]
  rw [TopPair.ofSubsetHomotopy_fst_apply, TopPair.ofSubsetHomotopy_fst_apply,
    TopPair.ofSubsetMap_fst, TopPair.ofSubsetMap_fst, TopCat.whiskerRight_apply]
  exact huv _ _

variable {Y : TopCat.{w}} {Z : Compacts Y →o Set M} {Z' : Compacts Y →o Set M'} (p : ℤ)

/-- The homotopy between the components at `K` of the morphisms of K-presheaves of relative chains
induced by `g₀` and `g₁`: the prism operator of `F`, extended to cochain complexes indexed by
`ℤ`. -/
def localChainKPresheafMapHomotopy (F : g₀.Homotopy g₁)
    (hZ : ∀ K (τ : unitInterval) (x : M), F (τ, x) ∈ Z' K → x ∈ Z K)
    (hZ₀ : ∀ K, g₀ ⁻¹' Z' K ⊆ Z K) (hZ₁ : ∀ K, g₁ ⁻¹' Z' K ⊆ Z K) (K : (Compacts Y)ᵒᵖ) :
    Homotopy ((localChainKPresheafMap R g₀ hZ₀ p).app K)
      ((localChainKPresheafMap R g₁ hZ₁ p).app K) :=
  (Homotopy.ofEq (localChainKPresheafMap_app R g₀ hZ₀ p K)).trans
    (((localChainMapHomotopy R F (hZ K.unop) (hZ₀ K.unop) (hZ₁ K.unop)).extend
      (ComplexShape.embeddingUpIntLE p)).trans
      (Homotopy.ofEq (localChainKPresheafMap_app R g₁ hZ₁ p K).symm))

/-- The components of `TauCeti.localChainKPresheafMapHomotopy` are those of the extension of
`TauCeti.localChainMapHomotopy`. -/
lemma localChainKPresheafMapHomotopy_hom (F : g₀.Homotopy g₁)
    (hZ : ∀ K (τ : unitInterval) (x : M), F (τ, x) ∈ Z' K → x ∈ Z K)
    (hZ₀ : ∀ K, g₀ ⁻¹' Z' K ⊆ Z K) (hZ₁ : ∀ K, g₁ ⁻¹' Z' K ⊆ Z K) (K : (Compacts Y)ᵒᵖ)
    (i j : ℤ) :
    (localChainKPresheafMapHomotopy R p F hZ hZ₀ hZ₁ K).hom i j =
      ((localChainMapHomotopy R F (hZ K.unop) (hZ₀ K.unop) (hZ₁ K.unop)).extend
        (ComplexShape.embeddingUpIntLE p)).hom i j := by
  -- The components of the two `Homotopy.ofEq` are zero. `rw [Homotopy.trans_hom]` finds no
  -- instance of its left side in this goal, so the sum is read off by unfolding `Homotopy.trans`.
  exact (zero_add _).trans (add_zero _)

end TauCeti
