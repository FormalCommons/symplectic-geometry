/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import SymplecticGeometry.AlgebraicTopology.Singular.PairHomotopy
import TauCeti.Algebra.Homology.Embedding.HomotopyEquiv

/-!
# Homotopy invariance of the maps of relative cones

Let `F` be a homotopy between continuous maps `g₀, g₁ : M → M'` that sends `[0, 1] × N` into
`N' ⊆ M'`, and let `Z`, `Z'` be monotone maps from the compact subsets of a space `Y` to the
subsets of `M` and of `M'` such that, at every time, `F` sends no point outside `Z K` into
`Z' K`. Then `g₀` and `g₁` induce the same morphism on the cohomology of the relative cone
K-presheaves `SymplecticGeometry.relativeConeKPresheafOf R N Z p` and
`SymplecticGeometry.relativeConeKPresheafOf R N' Z' p`, in every degree
(`SymplecticGeometry.whiskerRight_relativeConeKPresheafOfMap_homologyFunctor_eq_of_homotopy`).
It is the form for relative cones of Tau Ceti's `TauCeti.localHomologyMap_eq_of_homotopy`.

At each compact set `K`, the homotopy of maps of pairs that `F` gives on
`(M, M ∖ Z K) → (M', M' ∖ Z' K)` (Tau Ceti's `TopPair.ofSubsetHomotopy`), and the one that its
restriction gives on `(N, N ∖ Z K) → (N', N' ∖ Z' K)`, induce chain homotopies of relative
singular chains (Tau Ceti's `TopPair.Homotopy.singularChainComplexMap`, the prism operator). These
commute with the inclusions of `N` and of `N'`, by the naturality of the prism operator
(`TopPair.Homotopy.singularChainComplexMap_hom_comm`), and so do their extensions to cochain
complexes indexed by `ℤ` (Mathlib's `Homotopy.extend`, with Tau Ceti's `Homotopy.extend_hom_comm`).
Tau Ceti's `CochainComplex.mappingCone.mapHomotopy` then joins the two maps of mapping cones
(`SymplecticGeometry.relativeConeKPresheafOfMapHomotopy`). The construction follows that of
`SymplecticGeometry.relativeConeKPresheafOfCycleCrossHomotopy`, with the prism operator in place of
the cross product with a bounding chain.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], §2.1 (the prism operator).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Lemma A.6.4 (Lemma A.6.3 in arXiv:1309.2370v4), for
  the relative cones.
-/

public section

noncomputable section

open CategoryTheory Limits Set TopologicalSpace HomologicalComplex TauCeti

universe w v u

namespace SymplecticGeometry

variable {A : Type u} [Category.{v} A] [HasCoproducts.{w} A] [Abelian A] (R : A)
  {M M' : Type w} [TopologicalSpace M] [TopologicalSpace M'] {g₀ g₁ : C(M, M')}

/-- The chain homotopy of relative singular chains `C(M, M ∖ S) ⟶ C(M', M' ∖ T)` induced by a
homotopy `F` from `g₀` to `g₁` that sends no point outside `S` into `T` at any time: the prism
operator of the homotopy of maps of pairs that `F` gives. -/
private def localChainMapHomotopy (F : g₀.Homotopy g₁) {S : Set M} {T : Set M'}
    (hF : ∀ (τ : unitInterval) (x : M), F (τ, x) ∈ T → x ∈ S) (h₀ : g₀ ⁻¹' T ⊆ S)
    (h₁ : g₁ ⁻¹' T ⊆ S) :
    Homotopy (localChainMap R g₀ h₀) (localChainMap R g₁ h₁) :=
  (Homotopy.ofEq (localChainMap_def R g₀ h₀)).trans
    (((TopPair.ofSubsetHomotopy (g₀ := TopCat.ofHom g₀) (g₁ := TopCat.ofHom g₁)
      (B := (Sᶜ : Set (TopCat.of M))) (B' := (Tᶜ : Set (TopCat.of M'))) F
      fun τ x hx h ↦ hx (hF τ x h)).singularChainComplexMap R).trans
      (Homotopy.ofEq (localChainMap_def R g₁ h₁).symm))

private lemma localChainMapHomotopy_hom (F : g₀.Homotopy g₁) {S : Set M} {T : Set M'}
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
private lemma localChainMap_f_comp_localChainMapHomotopy_hom {M₂ M₂' : Type w}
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

variable {N : Set M} {N' : Set M'} {Y : TopCat.{w}} {Z : Compacts Y →o Set M}
  {Z' : Compacts Y →o Set M'} (p : ℤ)

/-- The homotopy `F` restricted to `[0, 1] × N`, with values in `N'`: a homotopy between the
restrictions `N → N'` of its ends. -/
private def restrictHomotopy (F : g₀.Homotopy g₁)
    (hN : ∀ (τ : unitInterval) (x : M), x ∈ N → F (τ, x) ∈ N') (hN₀ : MapsTo g₀ N N')
    (hN₁ : MapsTo g₁ N N') :
    (g₀.restrictMapsTo hN₀).Homotopy (g₁.restrictMapsTo hN₁) where
  toFun q := ⟨F (q.1, q.2), hN q.1 q.2 q.2.property⟩
  continuous_toFun := by fun_prop
  map_zero_left x := Subtype.ext (F.apply_zero x)
  map_one_left x := Subtype.ext (F.apply_one x)

/-- The homotopy between the components at `K` of the morphisms of K-presheaves of relative chains
induced by `g₀` and `g₁`: the prism operator of `F`, extended to cochain complexes indexed by
`ℤ`. -/
private def localChainKPresheafMapHomotopy (F : g₀.Homotopy g₁)
    (hZ : ∀ K (τ : unitInterval) (x : M), F (τ, x) ∈ Z' K → x ∈ Z K)
    (hZ₀ : ∀ K, g₀ ⁻¹' Z' K ⊆ Z K) (hZ₁ : ∀ K, g₁ ⁻¹' Z' K ⊆ Z K) (K : (Compacts Y)ᵒᵖ) :
    Homotopy ((localChainKPresheafMap R g₀ hZ₀ p).app K)
      ((localChainKPresheafMap R g₁ hZ₁ p).app K) :=
  (Homotopy.ofEq (localChainKPresheafMap_app R g₀ hZ₀ p K)).trans
    (((localChainMapHomotopy R F (hZ K.unop) (hZ₀ K.unop) (hZ₁ K.unop)).extend
      (ComplexShape.embeddingUpIntLE p)).trans
      (Homotopy.ofEq (localChainKPresheafMap_app R g₁ hZ₁ p K).symm))

private lemma localChainKPresheafMapHomotopy_hom (F : g₀.Homotopy g₁)
    (hZ : ∀ K (τ : unitInterval) (x : M), F (τ, x) ∈ Z' K → x ∈ Z K)
    (hZ₀ : ∀ K, g₀ ⁻¹' Z' K ⊆ Z K) (hZ₁ : ∀ K, g₁ ⁻¹' Z' K ⊆ Z K) (K : (Compacts Y)ᵒᵖ)
    (i j : ℤ) :
    (localChainKPresheafMapHomotopy R p F hZ hZ₀ hZ₁ K).hom i j =
      ((localChainMapHomotopy R F (hZ K.unop) (hZ₀ K.unop) (hZ₁ K.unop)).extend
        (ComplexShape.embeddingUpIntLE p)).hom i j := by
  exact (zero_add _).trans (add_zero _)

variable (hN₀ : MapsTo g₀ N N') (hN₁ : MapsTo g₁ N N') (hZ₀ : ∀ K, g₀ ⁻¹' Z' K ⊆ Z K)
  (hZ₁ : ∀ K, g₁ ⁻¹' Z' K ⊆ Z K)

/-- **Homotopic maps induce homotopic maps of relative cones.** Let `F` be a homotopy from `g₀`
to `g₁ : M → M'` that sends `[0, 1] × N` into `N'` and, at every time, no point outside `Z K`
into `Z' K`. At each compact set `K`, a homotopy between the components at `K` of the morphisms
of relative cones `relativeConeKPresheafOf R N Z p ⟶ relativeConeKPresheafOf R N' Z' p` induced
by `g₀` and by `g₁`. It is Tau Ceti's `CochainComplex.mappingCone.mapHomotopy` of the prism
operators of `F` on the relative chains of `M` and of its restriction on those of `N`. -/
def relativeConeKPresheafOfMapHomotopy (F : g₀.Homotopy g₁)
    (hN : ∀ (τ : unitInterval) (x : M), x ∈ N → F (τ, x) ∈ N')
    (hZ : ∀ K (τ : unitInterval) (x : M), F (τ, x) ∈ Z' K → x ∈ Z K) (K : (Compacts Y)ᵒᵖ) :
    Homotopy ((relativeConeKPresheafOfMap g₀ hN₀ hZ₀ p R).app K)
      ((relativeConeKPresheafOfMap g₁ hN₁ hZ₁ p R).app K) :=
  (Homotopy.ofEq (relativeConeKPresheafOfMap_app g₀ hN₀ hZ₀ p R K)).trans
    ((CochainComplex.mappingCone.mapHomotopy _ _ _ _ _ _
      (localChainKPresheafMapHomotopy R p (restrictHomotopy F hN hN₀ hN₁)
        (fun K τ x hx ↦ by
          rw [relativeConeSupportOf_apply, mem_preimage] at hx ⊢
          exact hZ K τ x hx) _ _ K)
      (localChainKPresheafMapHomotopy R p F hZ hZ₀ hZ₁ K)
      (fun i j ↦ by
        rw [localChainKPresheafMapHomotopy_hom, localChainKPresheafMapHomotopy_hom,
          relativeConeInclusion_app, relativeConeInclusion_app]
        exact Homotopy.extend_hom_comm _ _ _ _ _
          (localChainMap_f_comp_localChainMapHomotopy_hom R _ _ _ _ _ _ _ _ _ _ _ _
            fun _ _ ↦ rfl) i j)).trans
      (Homotopy.ofEq (relativeConeKPresheafOfMap_app g₁ hN₁ hZ₁ p R K).symm))

/-- **Homotopy invariance of the maps of relative cones.** Let `F` be a homotopy from `g₀` to
`g₁ : M → M'` that sends `[0, 1] × N` into `N'` and, at every time, no point outside `Z K` into
`Z' K`. Then the morphisms of relative cones
`relativeConeKPresheafOf R N Z p ⟶ relativeConeKPresheafOf R N' Z' p` induced by `g₀` and by
`g₁` induce the same morphism on cohomology in every degree `n`; `n = 0` is the case of `H⁰`. -/
theorem whiskerRight_relativeConeKPresheafOfMap_homologyFunctor_eq_of_homotopy
    (F : g₀.Homotopy g₁) (hN : ∀ (τ : unitInterval) (x : M), x ∈ N → F (τ, x) ∈ N')
    (hZ : ∀ K (τ : unitInterval) (x : M), F (τ, x) ∈ Z' K → x ∈ Z K) (n : ℤ) :
    Functor.whiskerRight (relativeConeKPresheafOfMap g₀ hN₀ hZ₀ p R)
        (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n) =
      Functor.whiskerRight (relativeConeKPresheafOfMap g₁ hN₁ hZ₁ p R)
        (HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n) := by
  ext K : 2
  simpa only [Functor.whiskerRight_app, HomologicalComplex.homologyFunctor_map] using
    (relativeConeKPresheafOfMapHomotopy R p hN₀ hN₁ hZ₀ hZ₁ F hN hZ K).homologyMap_eq n

end SymplecticGeometry
