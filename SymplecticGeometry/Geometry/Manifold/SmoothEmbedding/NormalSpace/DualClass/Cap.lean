/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import SymplecticGeometry.Topology.VectorBundle.Thom.TubeCap

/-!
# The cap product of a dual class with the fundamental class

Let `f : Z → X` be a smooth embedding with closed range into a compact manifold `X`, with normal
bundle `π : ν → Z`, and let `oX` be a homological orientation of `X` in its dimension `n`, with
fundamental class `[X] ∈ Hₙ(X; ℤ)`. This file moves the cap product `dualClassOf f u ⌢ [X]` of
the class of `X` given by a class `u ∈ Hᵖ(ν, ν ∖ 0)` into the normal bundle: for the normalized
tube `Φ : ν ≅ W ⊆ X` through which `TauCeti.SmoothEmbedding.relDualClassOf` is defined (the
statement only asserts that some normalized tube has this property),

`dualClassOf f u ⌢ [X] = f_* π_* (u ⌢ μ_Φ)`,

where `μ_Φ ∈ Hₙ(ν, ν ∖ 0)` is the class `TauCeti.SmoothEmbedding.tubeFundamentalClass` of
the tube: the class that the map of pairs `TauCeti.tubePairMap` of `Φ`, read as a map into `X`,
carries to the fundamental class of `X` along `f(Z)` (Tau Ceti's
`HomologicalOrientation.fundamentalClassOn`).

The dual class of `u` is the tubular extension of `u` along that tube, so the theorem is the cap
formula of a tube for the pairing by the right unitor
(`TauCeti.singularCap_tubeExtension_apply_of_singularHomologyπ_eq`, in
`Topology/VectorBundle/Thom/TubeCap.lean`), applied to `[X]` and `μ_Φ`: the image of `[X]` in
`Hₙ(X, X ∖ f(Z))` is the fundamental class of `X` along the compact set `f(Z)`
(`HomologicalOrientation.singularHomologyπ_fundamentalClass`), which the map of pairs of the tube
carries `μ_Φ` to. Tau Ceti's own cap formula of a tube, `TauCeti.singularCap_tubeExtension`, is
stated only for the pairing by the left unitor with cohomology of `K` with values in `K`, while
here the homology has coefficients `ULift ℤ`, as the fundamental class of `X` does, and the
cohomology takes values in any `L`.

The statement holds for every class `u`, every degree and every coefficient group `L`, so that it
covers the canonical Thom class of a normal orientation and the case of codimension zero.

## Main results

* `TauCeti.SmoothEmbedding.exists_isNormalizedTube_singularCap_dualClassOf_fundamentalClass`: the
  cap product of `dualClassOf f hn hdim hf u` with the fundamental class of `X` is the push-forward
  along `π` and then along `f` of the cap product of `u` with `μ_Φ`.
* `TauCeti.SmoothEmbedding.dualClass_cap_fundamentalClass_of_forall_isNormalizedTube`: the same
  for the dual class of a normal orientation `o`: `dualClass f hn hdim hf o hr ⌢ [X] = f_* c` for
  any class `c` that the projection gives from `u ⌢ μ_Φ` for every normalized tube `Φ`, `u` being
  the canonical Thom class of `o`.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §6 (the Poincaré
  dual of a closed submanifold through the Thom class of its normal bundle).
* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (naturality of the cap
  product, fundamental classes along compact sets).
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

`dualClassOf f hn hdim hf u ⌢ [X] = f_* π_* (u ⌢ μ_Φ)` in `H_q(X; L)`,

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
            (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩)).hom
            ((((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).map
              (thomPairProj P _)).hom
              (((thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCap ℤ (ρ_ _).inv
                  (ρ_ L).hom p q n h u).hom
                (f.tubeFundamentalClass hn hdim Φ hΦ.apply_zeroSection oX hnX hf.isCompact))) := by
  let := f.normalSpaceFiberBundle hn hdim
  obtain ⟨W, Φ, hΦ, hrel⟩ :=
    f.exists_isNormalizedTube_singularCohomologyMap_tubePairMap_relDualClassOf
      (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ) (M := L) hn hdim hf
  refine ⟨W, Φ, hΦ, fun {p q} h u ↦ ?_⟩
  let := f.normalSpaceVectorBundle hn hdim
  have hΦf := f.tubeMap_zeroSection hn hdim Φ hΦ.apply_zeroSection
  -- The dual class is the tubular extension of `u` along `Φ`.
  have hd : f.dualClassOf hn hdim hf u = tubeExtension _ ℤ L P _
      (f.isOpenEmbedding_tubeMap hn hdim Φ) (f := ⟨f, f.isEmbedding.continuous⟩) hΦf hf p u := by
    rw [dualClassOf_def]
    conv_rhs => rw [← hrel p u]
    rw [tubeExtension_singularCohomologyMap_tubePairMap]
  rw [hd]
  -- The map of pairs of the tube carries `μ_Φ` to the image of `[X]` in `Hₙ(X, X ∖ f(Z))`.
  exact singularCap_tubeExtension_apply_of_singularHomologyπ_eq P _ ℤ _ hΦf hf _ _ h u
    ((oX.singularHomologyπ_fundamentalClass hnX hf.isCompact).trans
      (f.singularHomologyMap_tubePairMap_tubeFundamentalClass hn hdim Φ hΦ.apply_zeroSection oX
        hnX hf.isCompact).symm)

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
            (thomPairProj P _)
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

end TauCeti.SmoothEmbedding

end
