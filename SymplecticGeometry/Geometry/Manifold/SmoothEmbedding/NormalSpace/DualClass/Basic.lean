/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.TubularNeighborhood.Normalized
public import SymplecticGeometry.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Topology.VectorBundle.Thom.Tube.Basic
public import TauCeti.Topology.VectorBundle.Orientation.EulerClass

/-!
# The dual class of a closed embedded submanifold

Let `f : Z → X` be a smooth embedding of boundaryless manifolds with closed range, `X` Hausdorff
and second countable, and let `ν` be its normal bundle, with model fibre `P`. A tube `Φ` of `f`, a
diffeomorphism of the total space of `ν` onto an open set `W ⊆ X` equal to `f` on the zero
section, is an open embedding `ν → X` (`tubeMap`) that is `f` on the zero section. Tau Ceti's
tube API in `TauCeti/Topology/VectorBundle/Thom/Tube/Basic.lean` applies to it: pulling back along
its map of pairs `TauCeti.tubePairMap` is an isomorphism
`TauCeti.tubeCohomologyIso : Hⁿ(X, X ∖ f(Z)) ≅ Hⁿ(ν, ν ∖ 0)`, by excision, and
`TauCeti.tubeExtension` is its inverse followed by the map to `Hⁿ(X)`.

Through the normalized tube with image in `X` that `exists_isNormalizedTube_subset` gives, a
relative class `u ∈ Hⁿ(ν, ν ∖ 0)` therefore defines a class
`TauCeti.SmoothEmbedding.relDualClassOf f hn hdim hf u ∈ Hⁿ(X, X ∖ f(Z))`, and its image
`dualClassOf f hn hdim hf u ∈ Hⁿ(X)`, its tubular extension. They are linear in `u`. For an
orientation `o` of `ν` and the canonical Thom class `o.canonicalThomClass hr` of
`SymplecticGeometry/Topology/VectorBundle/Orientation/ThomClass.lean`, with coefficients
`ULift ℤ`, these are `relDualClass f hn hdim hf o hr` and the *dual class*
`dualClass f hn hdim hf o hr ∈ Hʳ(X; ℤ)` of the oriented submanifold, `r` its codimension.

The dual class vanishes on `X ∖ f(Z)` (`dualClassOf_restrict_compl`), and its pull-back along `f`
is the Euler class of `u` (`dualClassOf_restrict`): these are Tau Ceti's
`TauCeti.singularCohomologyMap_map_tubeExtension` and `TauCeti.singularCohomologyMap_tubeExtension`.
For the canonical Thom class in positive rank this is the Euler class `o.eulerClass` of the
oriented normal bundle (`dualClass_restrict_eq_eulerClass`). Reversing the orientation negates the
dual class (`dualClass_neg`).

The class is defined through one chosen normalized tube, which
`exists_isNormalizedTube_singularCohomologyMap_tubePairMap_relDualClassOf` records. For `u` in the
degree `r = finrank ℝ P` of the rank, with coefficients `R, M : ModuleCat k` and `R` projective
over `k`, it does not depend on the choice of tube: `relDualClassOf_eq_of_isNormalizedTube`, in
`DualClass/Slice.lean`, where `singularCohomologyMap_tubePairMap_relDualClassOf` states that
property for every normalized tube.

## Main definitions

* `TauCeti.SmoothEmbedding.tubePairIso`: the isomorphism of pairs given by a tube.
* `TauCeti.SmoothEmbedding.relDualClassOf`, `TauCeti.SmoothEmbedding.dualClassOf`: the relative
  and absolute classes of `X` given by a relative class of the Thom pair of the normal bundle.
* `TauCeti.SmoothEmbedding.relDualClass`, `TauCeti.SmoothEmbedding.dualClass`: the same for the
  canonical Thom class of a normal orientation.
* `TauCeti.SmoothEmbedding.tubeFundamentalClass`: the class `μ_Φ ∈ Hₙ(ν, ν ∖ 0; ℤ)` of a tube,
  which its pair isomorphism carries to the fundamental class of `W` along `f(Z)` for a
  homological orientation of `X`.

## Main results

* `TauCeti.SmoothEmbedding.bijective_relDualClassOf`: the relative classes of `X` correspond
  one-to-one to the classes of the Thom pair of the normal bundle.
* `TauCeti.SmoothEmbedding.dualClassOf_restrict_compl`, `dualClass_restrict_compl`: the classes
  vanish off the submanifold.
* `TauCeti.SmoothEmbedding.dualClassOf_restrict`, `dualClass_restrict`,
  `dualClass_restrict_eq_eulerClass`: their restriction to the submanifold is the Euler class.
* `TauCeti.SmoothEmbedding.dualClass_neg`: reversing the normal orientation negates the class.
* `TauCeti.SmoothEmbedding.singularHomologyMap_tubePairIso_hom_tubeFundamentalClass`: the pair
  isomorphism of the tube carries `μ_Φ` to the fundamental class of `W` along `f(Z)`.

## References

* [R. Bott, L. W. Tu, *Differential Forms in Algebraic Topology*][BottTu1982], §6
  (Proposition 6.24, the Poincaré dual of a closed submanifold as the Thom class of its normal
  bundle carried to the manifold by a tubular neighbourhood).
* [A. Hatcher, *Vector Bundles and K-Theory*][Hatcher2017], §3.2 (Thom classes and Euler classes
  over the integers).
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017] (the
  geometric sign convention for the Poincaré dual, which `dualClass` is compared with).
-/

public section

noncomputable section

open Bundle CategoryTheory Module Set
open scoped Manifold ContDiff

universe u v w

namespace TauCeti.SmoothEmbedding

section

variable {E H G : Type*} {V P Z X : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ V G} [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]

section TubePair

/-- **The pair isomorphism of a tube.** A diffeomorphism `Φ` of the total space of the normal
bundle `ν` of `f` onto an open set `W` of `X`, equal to `f` on the zero section, is an isomorphism
of pairs `(ν, ν ∖ 0) ≅ (W, W ∖ f(Z))`: a vector is nonzero exactly when its image is off the range
of `f`. -/
def tubePairIso (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x) :
    letI := f.normalSpaceFiberBundle hn hdim
    thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn) ≅
      TopPair.interPair (X := TopCat.of X) (W : Set X) (range f)ᶜ :=
  letI := f.normalSpaceFiberBundle hn hdim
  TopPair.ofSubsetIso Φ.toHomeomorph fun v ↦ by
    rw [zeroSectionCompl_eq_compl_range]
    exact not_congr (apply_mem_range_iff_of_apply_zeroSection f hn hdim Φ hΦ v).symm

/-- On total spaces, the pair isomorphism of a tube is the tube. -/
@[simp]
theorem tubePairIso_hom_fst_apply (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x)
          (v : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn)) :
    letI := f.normalSpaceFiberBundle hn hdim
    TopPair.Hom.fst (f.tubePairIso hn hdim Φ hΦ).hom v = Φ v := by
  rw [tubePairIso, TopPair.ofSubsetIso_hom]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of
      (TotalSpace P fun x ↦ f.isImmersion.NormalSpace x hn))
    (B := zeroSectionCompl P (fun x ↦ f.isImmersion.NormalSpace x hn)) _ _ v

/-- On ambient spaces, the inverse of the pair isomorphism of a tube is the inverse of the tube. -/
@[simp]
theorem tubePairIso_inv_fst_apply (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x) (y : W) :
    letI := f.normalSpaceFiberBundle hn hdim
    TopPair.Hom.fst (f.tubePairIso hn hdim Φ hΦ).inv y = Φ.symm y := by
  rw [tubePairIso, TopPair.ofSubsetIso_inv]
  exact TopPair.ofSubsetMap_fst_apply (X := TopCat.of W)
    (B := Subtype.val ⁻¹' (range f)ᶜ) _ _ y

end TubePair

section DualClassOf

variable {C : Type u} [Category.{v} C] [Limits.HasCoproducts.{w} C] [Abelian C] {R : C}
  {k : Type*} [Ring k] [Linear k C] {M : C}
  [I.Boundaryless] [J.Boundaryless] [T2Space X] [SecondCountableTopology X]

/-- **The relative class of a submanifold given by a class of its normal bundle.** For a smooth
embedding `f : Z → X` with closed range and a relative class `u ∈ Hⁿ(ν, ν ∖ 0)` of the Thom pair
of its normal bundle, the class of `Hⁿ(X, X ∖ f(Z))` that pulls back to `u` along the map of
pairs `TauCeti.tubePairMap` of a normalized tube `Φ` (read as a map into `X` by `tubeMap`): the
image of `u` under the inverse of Tau Ceti's excision isomorphism `TauCeti.tubeCohomologyIso`.
The tube is one that `exists_isNormalizedTube_subset` gives;
`exists_isNormalizedTube_singularCohomologyMap_tubePairMap_relDualClassOf` states the property of
it that the definition uses. -/
def relDualClassOf (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ}
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology R k M n :=
  let := f.normalSpaceFiberBundle hn hdim
  let h := f.exists_isNormalizedTube_subset (P := P) hdim isOpen_univ (subset_univ _)
  (tubeCohomologyIso R k M P _ (f.isOpenEmbedding_tubeMap hn hdim h.choose_spec.2.choose)
    (f := ⟨f, f.isEmbedding.continuous⟩)
    (f.tubeMap_zeroSection hn hdim _ h.choose_spec.2.choose_spec.apply_zeroSection) hf n).inv u

/-- The relative class `relDualClassOf f hn hdim hf u` is defined through a normalized tube `Φ`:
its pull-back along the map of pairs `TauCeti.tubePairMap` of `Φ`, read as a map into `X`, is
`u`. -/
theorem exists_isNormalizedTube_singularCohomologyMap_tubePairMap_relDualClassOf
    (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) :
    letI := f.normalSpaceFiberBundle hn hdim
    ∃ (W : TopologicalSpace.Opens X)
      (Φ : TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
      (hΦ : f.IsNormalizedTube hn hdim Φ), ∀ (n : ℕ)
        (u : (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n),
        TopPair.singularCohomologyMap
            (tubePairMap P _ (f.tubeMap hn hdim Φ) (f.isOpenEmbedding_tubeMap hn hdim Φ).injective
              (f := ⟨f, f.isEmbedding.continuous⟩)
              (f.tubeMap_zeroSection hn hdim Φ hΦ.apply_zeroSection)) n
            (f.relDualClassOf hn hdim hf u) = u := by
  let := f.normalSpaceFiberBundle hn hdim
  let h := f.exists_isNormalizedTube_subset (P := P) hdim isOpen_univ (subset_univ _)
  refine ⟨h.choose, h.choose_spec.2.choose, h.choose_spec.2.choose_spec, fun n u ↦ ?_⟩
  rw [relDualClassOf, ← tubeCohomologyIso_hom]
  exact Iso.inv_hom_id_apply _ u

/-- **Relative classes of `X` are classes of the normal bundle**: in every degree `n`, the map
`u ↦ relDualClassOf f hn hdim hf u` from `Hⁿ(ν, ν ∖ 0)`, the cohomology of the Thom pair of the
normal bundle, to `Hⁿ(X, X ∖ f(Z))` is bijective. -/
theorem bijective_relDualClassOf (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) (n : ℕ) :
    letI := f.normalSpaceFiberBundle hn hdim
    Function.Bijective fun u : (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)
        ).singularCohomology R k M n ↦ f.relDualClassOf hn hdim hf u :=
  ConcreteCategory.bijective_of_isIso _

/-- The relative class of the zero class is zero. -/
@[simp]
theorem relDualClassOf_zero (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) (n : ℕ) :
    letI := f.normalSpaceFiberBundle hn hdim
    f.relDualClassOf hn hdim hf
      (0 : (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) = 0 :=
  map_zero _

/-- The relative class is additive in the class of the normal bundle. -/
@[simp]
theorem relDualClassOf_add (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ}
    (u u' : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    f.relDualClassOf hn hdim hf (u + u') =
      f.relDualClassOf hn hdim hf u + f.relDualClassOf hn hdim hf u' :=
  map_add _ _ _

/-- The relative class commutes with scalar multiplication by `k`. -/
@[simp]
theorem relDualClassOf_smul (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ} (c : k)
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    f.relDualClassOf hn hdim hf (c • u) = c • f.relDualClassOf hn hdim hf u :=
  map_smul _ _ _

/-- The relative class of the negative is the negative of the relative class. -/
@[simp]
theorem relDualClassOf_neg (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ}
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    f.relDualClassOf hn hdim hf (-u) = -f.relDualClassOf hn hdim hf u :=
  map_neg _ _

omit [Linear k C] in
/-- The relative class commutes with the change of `k`-linear structure of `C`: for an equality
`e : L₁ = L₂` of two structures, the class for `L₂` of the image of `u` under
`TopPair.singularCohomologyLinearCongr e` is the image under it of the class for `L₁` of `u`. -/
theorem relDualClassOf_singularCohomologyLinearCongr {L₁ L₂ : Linear k C} (e : L₁ = L₂)
    (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ}
    (u : letI := L₁
      letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    letI := f.normalSpaceFiberBundle hn hdim
    (letI := L₂; f.relDualClassOf hn hdim hf (TopPair.singularCohomologyLinearCongr e _ R M n u)) =
      TopPair.singularCohomologyLinearCongr e _ R M n
        (letI := L₁; f.relDualClassOf hn hdim hf u) := by
  subst e
  simp only [TopPair.singularCohomologyLinearCongr_refl, LinearEquiv.refl_apply]

/-- **The absolute class of a submanifold given by a class of its normal bundle**: the image of
`u` under Tau Ceti's tubular extension `TauCeti.tubeExtension` along the normalized tube that
defines `relDualClassOf f hn hdim hf u`, that is, the image in `Hⁿ(X)` of that relative class
(`dualClassOf_def`). -/
def dualClassOf (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ}
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    (TopCat.of X).singularCohomology R k M n :=
  let := f.normalSpaceFiberBundle hn hdim
  let h := f.exists_isNormalizedTube_subset (P := P) hdim isOpen_univ (subset_univ _)
  tubeExtension R k M P _ (f.isOpenEmbedding_tubeMap hn hdim h.choose_spec.2.choose)
    (f := ⟨f, f.isEmbedding.continuous⟩)
    (f.tubeMap_zeroSection hn hdim _ h.choose_spec.2.choose_spec.apply_zeroSection) hf n u

/-- The absolute class is the image of the relative class in `Hⁿ(X)`. -/
theorem dualClassOf_def (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ}
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    f.dualClassOf hn hdim hf u =
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ R k M n
        (f.relDualClassOf hn hdim hf u) :=
  tubeExtension_apply ..

/-- The absolute class of the negative is the negative of the absolute class. -/
@[simp]
theorem dualClassOf_neg (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ}
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    f.dualClassOf hn hdim hf (-u) = -f.dualClassOf hn hdim hf u := by
  rw [dualClassOf_def, dualClassOf_def, relDualClassOf_neg]
  exact map_neg _ _

/-- **The class vanishes off the submanifold**: the restriction of `dualClassOf f hn hdim hf u` to
`X ∖ f(Z)` is zero. -/
theorem dualClassOf_restrict_compl (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ}
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    TopCat.singularCohomologyMap (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).map n
      (f.dualClassOf hn hdim hf u) = 0 := by
  let := f.normalSpaceFiberBundle hn hdim
  rw [TopPair.ofSubset_map, dualClassOf]
  exact singularCohomologyMap_map_tubeExtension R k M P _ _
    (f := ⟨f, f.isEmbedding.continuous⟩) _ hf u

/-- **The restriction to the submanifold is the Euler class**: the pull-back along `f` of
`dualClassOf f hn hdim hf u` is the Euler class of `u`, its pull-back along the zero section of
the normal bundle. -/
theorem dualClassOf_restrict (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {n : ℕ}
    (u : letI := f.normalSpaceFiberBundle hn hdim
      (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularCohomology R k M n) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) n
      (f.dualClassOf hn hdim hf u) = eulerClass R k M P (fun x ↦ f.isImmersion.NormalSpace x hn) n
          u :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  singularCohomologyMap_tubeExtension ..

end DualClassOf

section DualClass

variable [I.Boundaryless] [J.Boundaryless] [T2Space X] [SecondCountableTopology X] {r : ℕ}

/-- **The relative dual class of a normally oriented submanifold.** For a smooth embedding
`f : Z → X` with closed range and an orientation `o` of its normal bundle, of rank `r`, the class
`relDualClassOf f hn hdim hf u ∈ Hʳ(X, X ∖ f(Z); ℤ)` of the canonical Thom class
`u = o.canonicalThomClass hr`, with coefficients `ULift ℤ`.

Its sign against McDuff–Salamon's Poincaré dual is explained at `dualClass`: in rank two its
real image `realRelDualClass` (`realRelDualClass_eq_singularCohomologyRealImage`) pairs to `-1`
with a disc that meets `f(Z)` once, transversally at a point `f x`, and whose orientation, read in
the normal space, is `o x`
(`singularKronecker_realRelDualClass_relClass_of_hasFDerivAt_of_eq_comp`). -/
def relDualClass (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomology
      (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) r :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  f.relDualClassOf hn hdim hf (o.canonicalThomClass hr)

/-- The relative dual class, unfolded. -/
theorem relDualClass_def (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.relDualClass hn hdim hf o hr = f.relDualClassOf hn hdim hf (o.canonicalThomClass hr) :=
  (rfl)

/-- The relative dual class through `relDualClassOf` for Mathlib's `ℤ`-linear structure
`ModuleCat.instLinear` of `ModuleCat ℤ`, the one that statements over a general ring `k` take at
`k = ℤ`. The class `relDualClass` itself uses the structure `Linear.preadditiveIntLinear` of the
canonical Thom class; the two structures are equal (`Linear.subsingletonInt`), and
`TopPair.singularCohomologyLinearCongr` carries classes from one to the other. -/
theorem relDualClass_eq_singularCohomologyLinearCongr_relDualClassOf
    (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.relDualClass hn hdim hf o hr =
      TopPair.singularCohomologyLinearCongr
        (Subsingleton.elim (α := Linear ℤ (ModuleCat.{w} ℤ)) ModuleCat.instLinear
          Linear.preadditiveIntLinear) (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ)
        (ModuleCat.of ℤ (ULift.{w} ℤ)) (ModuleCat.of ℤ (ULift.{w} ℤ)) r
        (letI : Linear ℤ (ModuleCat.{w} ℤ) := ModuleCat.instLinear;
          f.relDualClassOf hn hdim hf (TopPair.singularCohomologyLinearCongr
            (Subsingleton.elim (α := Linear ℤ (ModuleCat.{w} ℤ)) Linear.preadditiveIntLinear
              ModuleCat.instLinear) (thomPair P fun x ↦ f.isImmersion.NormalSpace x hn)
            (ModuleCat.of ℤ (ULift.{w} ℤ)) (ModuleCat.of ℤ (ULift.{w} ℤ)) r
            (o.canonicalThomClass hr))) := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rw [relDualClass_def, ← relDualClassOf_singularCohomologyLinearCongr,
    TopPair.singularCohomologyLinearCongr_apply_apply, TopPair.singularCohomologyLinearCongr_refl,
    LinearEquiv.refl_apply]

/-- Pull-backs of the relative dual class from facts about `relDualClassOf` for Mathlib's
`ℤ`-linear structure `ModuleCat.instLinear`. Let `g : A ⟶ (X, X ∖ f(Z))` and `h : A ⟶ B` be maps of
pairs and `c` a class of `B`. Carry the canonical Thom class `u = o.canonicalThomClass hr` and `c`
to `ModuleCat.instLinear` by `TopPair.singularCohomologyLinearCongr`. If there the pull-back along
`g` of `relDualClassOf f hn hdim hf u` is the pull-back of `c` along `h`, then the pull-back of
`relDualClass f hn hdim hf o hr` along `g` is the pull-back of `c` along `h`. The case `g = 𝟙` is
`relDualClass_eq_of_relDualClassOf`. -/
theorem singularCohomologyMap_relDualClass_eq_of_relDualClassOf
    (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
    (hr : finrank ℝ P = r) {A B : TopPair.{w}}
    (g : A ⟶ TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ) (h : A ⟶ B)
    (c : B.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) r)
    (H : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI : Linear ℤ (ModuleCat.{w} ℤ) := ModuleCat.instLinear
      TopPair.singularCohomologyMap g r
          (f.relDualClassOf hn hdim hf (TopPair.singularCohomologyLinearCongr
            (Subsingleton.elim (α := Linear ℤ (ModuleCat.{w} ℤ)) Linear.preadditiveIntLinear
              ModuleCat.instLinear) (thomPair P fun x ↦ f.isImmersion.NormalSpace x hn)
            (ModuleCat.of ℤ (ULift.{w} ℤ)) (ModuleCat.of ℤ (ULift.{w} ℤ)) r
            (o.canonicalThomClass hr))) =
        TopPair.singularCohomologyMap h r (TopPair.singularCohomologyLinearCongr
          (Subsingleton.elim (α := Linear ℤ (ModuleCat.{w} ℤ)) Linear.preadditiveIntLinear
            ModuleCat.instLinear) B (ModuleCat.of ℤ (ULift.{w} ℤ)) (ModuleCat.of ℤ (ULift.{w} ℤ)) r
          c)) :
    TopPair.singularCohomologyMap g r (f.relDualClass hn hdim hf o hr) =
      TopPair.singularCohomologyMap h r c := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rw [relDualClass_eq_singularCohomologyLinearCongr_relDualClassOf,
    ← TopPair.singularCohomologyLinearCongr_naturality, H,
    TopPair.singularCohomologyLinearCongr_naturality,
    TopPair.singularCohomologyLinearCongr_apply_apply, TopPair.singularCohomologyLinearCongr_refl,
    LinearEquiv.refl_apply]

/-- The relative dual class from a fact about `relDualClassOf` for Mathlib's `ℤ`-linear structure
`ModuleCat.instLinear`: the case `g = 𝟙` of
`singularCohomologyMap_relDualClass_eq_of_relDualClassOf`. Let `h : (X, X ∖ f(Z)) ⟶ B` be a map of
pairs and `c` a class of `B`. If, with the canonical Thom class `u = o.canonicalThomClass hr` and
`c` carried to `ModuleCat.instLinear` by `TopPair.singularCohomologyLinearCongr`,
`relDualClassOf f hn hdim hf u` is the pull-back of `c` along `h`, then
`relDualClass f hn hdim hf o hr` is the pull-back of `c` along `h`. -/
theorem relDualClass_eq_of_relDualClassOf
    (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
    (hr : finrank ℝ P = r) {B : TopPair.{w}}
    (h : TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ ⟶ B)
    (c : B.singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{w} ℤ)) r)
    (H : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      letI : Linear ℤ (ModuleCat.{w} ℤ) := ModuleCat.instLinear
      f.relDualClassOf hn hdim hf (TopPair.singularCohomologyLinearCongr
          (Subsingleton.elim (α := Linear ℤ (ModuleCat.{w} ℤ)) Linear.preadditiveIntLinear
            ModuleCat.instLinear) (thomPair P fun x ↦ f.isImmersion.NormalSpace x hn)
          (ModuleCat.of ℤ (ULift.{w} ℤ)) (ModuleCat.of ℤ (ULift.{w} ℤ)) r
          (o.canonicalThomClass hr)) =
        TopPair.singularCohomologyMap h r (TopPair.singularCohomologyLinearCongr
          (Subsingleton.elim (α := Linear ℤ (ModuleCat.{w} ℤ)) Linear.preadditiveIntLinear
            ModuleCat.instLinear) B (ModuleCat.of ℤ (ULift.{w} ℤ)) (ModuleCat.of ℤ (ULift.{w} ℤ)) r
          c)) :
    f.relDualClass hn hdim hf o hr = TopPair.singularCohomologyMap h r c := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  have := singularCohomologyMap_relDualClass_eq_of_relDualClassOf f hn hdim hf o hr (𝟙 _) h c
    (by
      let : Linear ℤ (ModuleCat.{w} ℤ) := ModuleCat.instLinear
      rw [TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply, H])
  rwa [TopPair.singularCohomologyMap_id, ConcreteCategory.id_apply] at this

/-- **The dual class of a normally oriented submanifold.** For a smooth embedding `f : Z → X`
with closed range and an orientation `o` of its normal bundle, of rank `r`, the class
`dualClassOf f hn hdim hf u ∈ Hʳ(X; ℤ)` of the canonical Thom class `u = o.canonicalThomClass hr`,
with coefficients `ULift ℤ`: the image of `relDualClass f hn hdim hf o hr` in absolute
cohomology.

When `X` is compact and `o` is the normal orientation induced by orientations of `X` and `Z`,
it is the Poincaré dual of `f_* [Z]` for the fundamental classes of Tau Ceti's homological
orientations (`bijective_thomMap_and_dualClass_cap_fundamentalClass`). The sign against
McDuff–Salamon concerns only their geometric normalization of the Poincaré dual, by its pairing
with a transverse disc: in rank two, in that normalization, this class is minus the Poincaré dual.
The real relative dual class `realRelDualClass`, the real image of
`relDualClass f hn hdim hf o hr` (`realRelDualClass_eq_singularCohomologyRealImage`), pairs to
`-1` with a disc that meets `f(Z)` once, transversally at a point `f x`, and whose orientation,
read in the normal space, is `o x`
(`singularKronecker_realRelDualClass_relClass_of_hasFDerivAt_of_eq_comp`). Both hold because
the class of a positively oriented simplex is the fundamental class of the homological
orientation of the opposite orientation
(`TauCeti.SmoothSimplex.relativeClass_eq_fundamentalClassOn`). -/
def dualClass (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{w} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{w} ℤ)) r :=
  letI := f.normalSpaceFiberBundle hn hdim
  letI := f.normalSpaceVectorBundle hn hdim
  f.dualClassOf hn hdim hf (o.canonicalThomClass hr)

/-- The dual class, unfolded. -/
theorem dualClass_def (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    f.dualClass hn hdim hf o hr = f.dualClassOf hn hdim hf (o.canonicalThomClass hr) :=
  (rfl)

/-- The dual class is the image of the relative dual class in absolute cohomology. -/
theorem dualClass_eq_singularCohomologyπ_relDualClass (f : SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    f.dualClass hn hdim hf o hr =
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularCohomologyπ _ _ _ r
        (f.relDualClass hn hdim hf o hr) :=
  dualClassOf_def f hn hdim hf _

/-- Reversing the normal orientation negates the relative dual class. -/
@[simp]
theorem relDualClass_neg (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    f.relDualClass hn hdim hf (-o) hr = -f.relDualClass hn hdim hf o hr := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rw [relDualClass_def, relDualClass_def, VectorBundleOrientation.canonicalThomClass_neg,
    relDualClassOf_neg]

/-- Reversing the normal orientation negates the dual class. -/
@[simp]
theorem dualClass_neg (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    f.dualClass hn hdim hf (-o) hr = -f.dualClass hn hdim hf o hr := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rw [dualClass_def, dualClass_def, VectorBundleOrientation.canonicalThomClass_neg,
    dualClassOf_neg]

/-- **The dual class vanishes off the submanifold**: its restriction to `X ∖ f(Z)` is zero. -/
theorem dualClass_restrict_compl (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    TopCat.singularCohomologyMap (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).map r
      (f.dualClass hn hdim hf o hr) = 0 :=
  dualClassOf_restrict_compl f hn hdim hf _

/-- **The restriction of the dual class to the submanifold** is the Euler class of the canonical
Thom class of the normal orientation: its pull-back along the zero section. -/
theorem dualClass_restrict (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f))
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin r))
          (hr : finrank ℝ P = r) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) r
        (f.dualClass hn hdim hf o hr) =
      eulerClass _ _ _ P (fun x ↦ f.isImmersion.NormalSpace x hn) r (o.canonicalThomClass hr) :=
  dualClassOf_restrict f hn hdim hf _

/-- **The restriction of the dual class to the submanifold is the Euler class** of the oriented
normal bundle, in positive codimension `m + 1`. -/
theorem dualClass_restrict_eq_eulerClass (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) (hf : IsClosed (range f)) {m : ℕ}
    (o : letI := f.normalSpaceFiberBundle hn hdim
      letI := f.normalSpaceVectorBundle hn hdim
      VectorBundleOrientation P (fun x ↦ f.isImmersion.NormalSpace x hn) (Fin (m + 1)))
    (hr : finrank ℝ P = m + 1) :
    letI := f.normalSpaceFiberBundle hn hdim
    letI := f.normalSpaceVectorBundle hn hdim
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, f.isEmbedding.continuous⟩) (m + 1)
        (f.dualClass hn hdim hf o hr) = o.eulerClass hr := by
  let := f.normalSpaceFiberBundle hn hdim
  let := f.normalSpaceVectorBundle hn hdim
  rw [dualClass_restrict, VectorBundleOrientation.canonicalThomClass_eq_thomClass,
    VectorBundleOrientation.eulerClass_def]

end DualClass

end

section TubeFundamentalClass

variable {E H G : Type*} {F : Type} {V P Z X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ V G}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X] [T2Space X] {n : ℕ}

/-- **The fundamental class of a tube.** For a tube `Φ` of `f`, a diffeomorphism of the total
space of the normal bundle `ν` onto an open set `W` of `X` that is `f` on the zero section, and a
homological orientation `oX` of `X` of dimension `n`, the class `μ_Φ ∈ Hₙ(ν, ν ∖ 0; ℤ)` that `Φ`
carries to the fundamental class of `W` along `f(Z)`, for the orientation `oX` restricted to `W`.
This is the class of `exists_isNormalizedTube_singularCap_dualClassOf_fundamentalClass`. -/
def tubeFundamentalClass (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x)
    [ChartedSpace F X] (oX : HomologicalOrientation X F n) (hnX : finrank ℝ F = n)
    (hK : IsCompact (Subtype.val ⁻¹' range f : Set W)) :
    letI := f.normalSpaceFiberBundle hn hdim
    (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn)).singularHomology (C := ModuleCat.{0} ℤ)
      (ModuleCat.of ℤ (ULift.{0} ℤ)) n :=
  letI := f.normalSpaceFiberBundle hn hdim
  (TopPair.singularHomologyMap
    (TopPair.ofSubsetMap (X := TopCat.of W) (Y := TopCat.of W)
      (B := (Subtype.val ⁻¹' range f)ᶜ) (B' := Subtype.val ⁻¹' (range f)ᶜ) (𝟙 _)
      (fun _ hx ↦ hx) ≫ (f.tubePairIso hn hdim Φ hΦ).inv)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom
    ((oX.comap W.isOpenEmbedding').fundamentalClassOn hnX hK)

/-- The class `tubeFundamentalClass` is the image of the fundamental class of `W` along `f(Z)`
under the identity of `W` followed by the inverse of the pair isomorphism of the tube. -/
theorem tubeFundamentalClass_def (f : SmoothEmbedding I J ∞ Z X) (hn : (∞ : ℕ∞ω) ≠ 0)
    (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E) {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x)
    [ChartedSpace F X] (oX : HomologicalOrientation X F n) (hnX : finrank ℝ F = n)
    (hK : IsCompact (Subtype.val ⁻¹' range f : Set W)) :
    letI := f.normalSpaceFiberBundle hn hdim
    f.tubeFundamentalClass hn hdim Φ hΦ oX hnX hK =
      (TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (X := TopCat.of W) (Y := TopCat.of W)
          (B := (Subtype.val ⁻¹' range f)ᶜ) (B' := Subtype.val ⁻¹' (range f)ᶜ) (𝟙 _)
          (fun _ hx ↦ hx) ≫ (f.tubePairIso hn hdim Φ hΦ).inv)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom
        ((oX.comap W.isOpenEmbedding').fundamentalClassOn hnX hK) :=
  (rfl)

/-- **The tube carries its fundamental class back to the fundamental class of its image.** The
pair isomorphism `tubePairIso` of the tube sends `tubeFundamentalClass f hn hdim Φ hΦ oX hnX hK`
to the fundamental class of `W` along `f(Z)`, for `oX` restricted to `W`, read in the pair
`(W, W ∖ f(Z))` through the identity of `W`. -/
theorem singularHomologyMap_tubePairIso_hom_tubeFundamentalClass (f : SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x)
    [ChartedSpace F X] (oX : HomologicalOrientation X F n) (hnX : finrank ℝ F = n)
    (hK : IsCompact (Subtype.val ⁻¹' range f : Set W)) :
    letI := f.normalSpaceFiberBundle hn hdim
    (TopPair.singularHomologyMap (f.tubePairIso hn hdim Φ hΦ).hom
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom (f.tubeFundamentalClass hn hdim Φ hΦ oX hnX hK) =
      (TopPair.singularHomologyMap (TopPair.ofSubsetMap (X := TopCat.of W) (Y := TopCat.of W)
          (B := (Subtype.val ⁻¹' range f)ᶜ) (B' := Subtype.val ⁻¹' (range f)ᶜ) (𝟙 _)
          (fun _ hx ↦ hx)) (ModuleCat.of ℤ (ULift.{0} ℤ)) n).hom
        ((oX.comap W.isOpenEmbedding').fundamentalClassOn hnX hK) := by
  rw [tubeFundamentalClass_def, ← LinearMap.comp_apply, ← ModuleCat.hom_comp,
    ← TopPair.singularHomologyMap_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end TubeFundamentalClass

end TauCeti.SmoothEmbedding

end
