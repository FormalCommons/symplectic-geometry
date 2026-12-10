/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
import SymplecticGeometry.Topology.VectorBundle.TotalSpaceHomotopy

/-!
# The cap product of a dual class with the fundamental class

Let `f : Z → X` be a smooth embedding with closed range into a compact manifold `X`, with normal
bundle `π : ν → Z`, and let `oX` be a homological orientation of `X` in its dimension `n`, with
fundamental class `[X] ∈ Hₙ(X; ℤ)`. This file moves the cap product `dualClassOf f u ⌢ [X]` of
the class of `X` given by a class `u ∈ Hᵖ(ν, ν ∖ 0)` into the normal bundle: for the normalized
tube `Φ : ν ≅ W ⊆ X` through which `TauCeti.SmoothEmbedding.relDualClassOf` is defined (the
statement only asserts that some normalized tube has this property),

`dualClassOf f u ⌢ [X] = (f ∘ π)_* (u ⌢ μ_Φ)`,

where `μ_Φ ∈ Hₙ(ν, ν ∖ 0)` is the class `TauCeti.SmoothEmbedding.tubeFundamentalClass` of
the tube: the class that the map of pairs `TauCeti.tubePairMap` of `Φ`, read as a map into `X`,
carries to the fundamental class of `X` along `f(Z)` (Tau Ceti's
`HomologicalOrientation.fundamentalClassOn`).

The proof has three steps.

* The cap product with `[X]` of the image of a relative class `α ∈ Hᵖ(X, X ∖ f(Z))` is the
  relative cap product of `α` with the image of `[X]` in `Hₙ(X, X ∖ f(Z))`
  (Tau Ceti's `TopPair.singularCap_singularCohomologyπ`), and that image is the fundamental class
  of `X` along the compact set `f(Z)` (`HomologicalOrientation.singularHomologyπ_fundamentalClass`).
* That fundamental class is the image of `μ_Φ` under the map of pairs of the tube, which pulls
  the relative class of `u` back to `u`, so naturality of the relative cap product
  (`TopPair.singularCap_naturality`) along that map carries the cap product to the normal bundle.
* The tube, read as a map into `X`, is homotopic to `f ∘ π`, since `Φ` is `f` on the zero
  section and the zero section after `π` is homotopic to the identity of `ν`
  (Tau Ceti's `VectorBundle.totalSpaceHomotopyEquiv`, through
  `TauCeti.VectorBundle.homotopic_comp_zeroSection_proj`), so both maps act alike on homology.

Tau Ceti's `TauCeti.IsFramedTube.singularCap_pontryaginThomCollapse` runs through the same three
steps for a framed tube and its collapse map.

The statement holds for every class `u`, every degree and every coefficient group `L`, so that it
covers the canonical Thom class of a normal orientation and the case of codimension zero.

## Main results

* `TauCeti.SmoothEmbedding.exists_isNormalizedTube_singularCap_dualClassOf_fundamentalClass`: the
  cap product of `dualClassOf f hn hdim hf u` with the fundamental class of `X` is the push-forward
  along `f ∘ π` of the cap product of `u` with `μ_Φ`.
* `TauCeti.SmoothEmbedding.dualClass_cap_fundamentalClass_of_forall_isNormalizedTube`: the same
  for the dual class of a normal orientation `o`: `dualClass f hn hdim hf o hr ⌢ [X] = f_* c` for
  any class `c` that the projection gives from `u ⌢ μ_Φ` for every normalized tube `Φ`, `u` being
  the canonical Thom class of `o`.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §6 (the Poincaré
  dual of a closed submanifold through the Thom class of its normal bundle).
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (naturality of the cap product, fundamental classes along compact sets).
-/

public section

noncomputable section

open Bundle CategoryTheory MonoidalCategory Module Set AlgebraicTopology
open scoped Manifold ContDiff

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace TauCeti.SmoothEmbedding

variable {E H G : Type*} {F : Type} {V P Z X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ V G} [I.Boundaryless] [J.Boundaryless]
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X] [T2Space X]
  [SecondCountableTopology X] [CompactSpace X] [ChartedSpace F X] {n : ℕ}

/-- **The cap product of a dual class with the fundamental class, in the normal bundle.** Let
`f : Z → X` be a smooth embedding with closed range into a compact manifold `X`, with normal
bundle `π : ν → Z`, and let `oX` be a homological orientation of `X` of dimension `n`. There is a
normalized tube `Φ` of `f` onto an open set `W ⊆ X` such that, for every class
`u ∈ Hᵖ(ν, ν ∖ 0; L)` and `p + q = n`,

`dualClassOf f hn hdim hf u ⌢ [X] = (f ∘ π)_* (u ⌢ μ_Φ)` in `H_q(X; L)`,

where `μ_Φ ∈ Hₙ(ν, ν ∖ 0; ℤ)`, the class `tubeFundamentalClass` of `Φ`, is the class that the
map of pairs `tubePairMap` of `Φ` carries to the fundamental class of `X` along `f(Z)`. -/
theorem exists_isNormalizedTube_singularCap_dualClassOf_fundamentalClass
    (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (oX : HomologicalOrientation X F n) (hnX : finrank ℝ F = n) (L : ModuleCat.{0} ℤ) :
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ (W : TopologicalSpace.Opens X)
      (Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
      (hΦ : f.IsNormalizedTube hn hdim Φ), ∀ {p q : ℕ} (h : p + q = n)
        (u : (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology
          (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ L p),
        ((TopCat.of X).singularCap ℤ (ρ_ _).inv (ρ_ L).hom p q n h
            (f.dualClassOf hn hdim hf u)).hom (oX.fundamentalClass hnX) =
          (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
            (TopCat.ofHom ⟨fun v : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ↦ f v.proj,
              f.isEmbedding.continuous.comp (FiberBundle.continuous_proj P _)⟩)).hom
            (((thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCap ℤ (ρ_ _).inv
                (ρ_ L).hom
              p q n h u).hom
              (f.tubeFundamentalClass hn hdim Φ hΦ.apply_zeroSection oX hnX hf.isCompact)) := by
  let := f.normalSpaceFiberBundle hn hdim
  obtain ⟨W, Φ, hΦ, hrel⟩ :=
    f.exists_isNormalizedTube_singularCohomologyMap_tubePairMap_relDualClassOf
      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) hn hdim hf
  refine ⟨W, Φ, hΦ, fun {p q} h u ↦ ?_⟩
  -- The tube, read as a map into `X`, is homotopic to `f ∘ π`, as `Φ` is `f` on the zero section
  -- and the zero section after `π` is homotopic to the identity.
  let := f.normalSpaceVectorBundle hn hdim
  let g := f.tubeMap hn hdim Φ
  have hgf : g.Homotopic ⟨fun v ↦ f v.proj,
      f.isEmbedding.continuous.comp (FiberBundle.continuous_proj P _)⟩ :=
    VectorBundle.homotopic_comp_zeroSection_proj g (f := ⟨f, f.isEmbedding.continuous⟩)
      (f.tubeMap_zeroSection hn hdim Φ hΦ.apply_zeroSection)
  set t := tubePairMap P _ g (f.isOpenEmbedding_tubeMap hn hdim Φ).injective
    (f := ⟨f, f.isEmbedding.continuous⟩) (f.tubeMap_zeroSection hn hdim Φ hΦ.apply_zeroSection)
  -- The map of pairs of the tube carries `μ_Φ` to the fundamental class of `X` along `f(Z)`.
  have hμ := (f.singularHomologyMap_tubePairMap_tubeFundamentalClass hn hdim Φ
    hΦ.apply_zeroSection oX hnX hf.isCompact).symm
  -- Naturality of the relative cap product along the map of pairs of the tube.
  have hnat := TopPair.singularCap_naturality t ℤ (ρ_ _).inv (ρ_ L).hom
    p q n h (f.relDualClassOf hn hdim hf u)
  have hg : tubeHom P _ g = TopCat.ofHom g := TopCat.ext (tubeHom_apply P _)
  rw [hrel p u, tubePairMap_fst, hg] at hnat
  -- The cap product with `[X]` is the relative cap product with the image of `[X]` in
  -- `Hₙ(X, X ∖ f(Z))`.
  rw [dualClassOf_def]
  refine (ConcreteCategory.congr_hom (TopPair.singularCap_singularCohomologyπ
    (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ) ℤ (ρ_ _).inv (ρ_ L).hom p q n h
      (f.relDualClassOf hn hdim hf u)) _).trans ?_
  refine (ConcreteCategory.comp_apply _ _ _).trans ?_
  -- `erw`: the lemmas apply linear maps through `ModuleCat.Hom.hom`, the goal through
  -- `ConcreteCategory.hom`.
  erw [oX.singularHomologyπ_fundamentalClass hnX hf.isCompact, hμ, ← ConcreteCategory.comp_apply,
    ← hnat, ConcreteCategory.comp_apply]
  erw [ContinuousMap.singularHomologyFunctor_map_eq_of_homotopic L q hgf]
  rfl

/-- **The cap product of a dual class with the fundamental class, through any tube.** Let
`f : Z → X` be a smooth embedding with closed range into a compact manifold `X` with a homological
orientation `oX` of dimension `n`, and let `o` be an orientation of the normal bundle `π : ν → Z`,
of rank `r`. If a class `c ∈ H_q(Z; ℤ)`, `r + q = n`, is the push-forward along `π` of the cap
product of the canonical Thom class of `o` with the class `tubeFundamentalClass` of every
normalized tube `Φ`, then the cap product of `dualClass f hn hdim hf o hr` with the fundamental
class of `X` is the push-forward of `c` along `f`. -/
theorem dualClass_cap_fundamentalClass_of_forall_isNormalizedTube (f : SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hf : IsClosed (range f)) {q r : ℕ} (oX : HomologicalOrientation X F n)
    (hnX : finrank ℝ F = n)
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
    (hr : finrank ℝ P = r) (h : r + q = n)
    (c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of Z))
    (hc : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      ∀ (W : TopologicalSpace.Opens X)
        (Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
        (hΦ : f.IsNormalizedTube hn hdim Φ),
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
            (TopCat.ofHom ⟨π P _, FiberBundle.continuous_proj P _⟩)
          (((thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCap ℤ (ρ_ _).inv
              (ρ_ _).hom r q n h (o.canonicalThomClass hr)).hom
            (f.tubeFundamentalClass hn hdim Φ hΦ.apply_zeroSection oX hnX hf.isCompact)) = c) :
    ((TopCat.of X).singularCap ℤ (ρ_ _).inv (ρ_ _).hom r q n h
        (f.dualClass hn hdim hf o hr)).hom (oX.fundamentalClass hnX) =
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
        (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) c := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  obtain ⟨W, Φ, hΦ, hcap⟩ :=
    f.exists_isNormalizedTube_singularCap_dualClassOf_fundamentalClass hn hdim hf oX hnX
      (ModuleCat.of ℤ (ULift.{0} ℤ))
  rw [dualClass_def, hcap, ← hc W Φ hΦ]
  -- The push-forward along `f ∘ π` is that along `π` followed by that along `f`; `f ∘ π` is the
  -- composite `ContinuousMap.comp` of the two maps by definition.
  exact (ConcreteCategory.congr_hom (Functor.map_comp _
    (TopCat.ofHom ⟨π P _, FiberBundle.continuous_proj P _⟩)
    (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩)) _).trans (ConcreteCategory.comp_apply _ _ _)

end TauCeti.SmoothEmbedding

end
