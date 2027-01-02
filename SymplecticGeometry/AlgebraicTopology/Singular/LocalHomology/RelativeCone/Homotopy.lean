/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.RelativeCone.Map
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChainMapHomotopy
import SymplecticGeometry.Topology.Homotopy.RestrictMapsTo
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
singular chains, extended to cochain complexes indexed by `ℤ`
(`TauCeti.localChainKPresheafMapHomotopy`, the prism operator). These commute with the inclusions
of `N` and of `N'`, by the naturality of the prism operator
(`TauCeti.localChainMap_f_comp_localChainMapHomotopy_hom`) and Tau Ceti's
`Homotopy.extend_hom_comm`. The restriction of `F` is `ContinuousMap.Homotopy.restrictMapsTo`.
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
  {N : Set M} {N' : Set M'} {Y : TopCat.{w}} {Z : Compacts Y →o Set M}
  {Z' : Compacts Y →o Set M'} (p : ℤ) (hN₀ : MapsTo g₀ N N') (hN₁ : MapsTo g₁ N N')
  (hZ₀ : ∀ K, g₀ ⁻¹' Z' K ⊆ Z K) (hZ₁ : ∀ K, g₁ ⁻¹' Z' K ⊆ Z K)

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
      (localChainKPresheafMapHomotopy R p (F.restrictMapsTo hN hN₀ hN₁)
        (fun K τ x hx ↦ by
          rw [relativeConeSupportOf_apply, mem_preimage,
            ContinuousMap.Homotopy.coe_restrictMapsTo_apply] at hx
          rw [relativeConeSupportOf_apply, mem_preimage]
          exact hZ K τ x hx) _ _ K)
      (localChainKPresheafMapHomotopy R p F hZ hZ₀ hZ₁ K)
      (fun i j ↦ by
        rw [localChainKPresheafMapHomotopy_hom, localChainKPresheafMapHomotopy_hom,
          relativeConeInclusion_app, relativeConeInclusion_app]
        exact Homotopy.extend_hom_comm _ _ _ _ _
          (localChainMap_f_comp_localChainMapHomotopy_hom R _ _ _ _ _ _ _ _ _ _ _ _
            fun _ _ ↦ by
              rw [ContinuousMap.subtypeVal_apply, ContinuousMap.subtypeVal_apply,
                ContinuousMap.Homotopy.coe_restrictMapsTo_apply]) i j)).trans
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
