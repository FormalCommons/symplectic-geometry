/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.AdjunctionFormula
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.Geometry.Symplectic.Lagrangian.Embedding.Symplectic.Basic
public import TauCeti.Geometry.Symplectic.Manifold.Volume
import SymplecticGeometry.Geometry.Manifold.Orientation.FundamentalClass
import SymplecticGeometry.Geometry.Manifold.Orientation.Reindex
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Submanifold
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.SymplecticSubmanifold
import SymplecticGeometry.Geometry.Symplectic.Manifold.ComplexOrientation
import SymplecticGeometry.Geometry.Symplectic.Manifold.FirstChernClass
import SymplecticGeometry.Geometry.Symplectic.Manifold.Volume

/-!
# The adjunction formula for a symplectic surface

Let `X` be a closed four-manifold with a nondegenerate two-form `σ`, and `i : Z → X` a symplectic
submanifold embedding of a closed connected surface `Z`, modelled on any real plane `E'`. Orient
`X` and `Z` by their symplectic forms, `σ` and the pull-back `i^* σ`, and let
`b ∈ H²(X; ℤ)` be a class with `b ⌢ [X] = i_*[Z]`. Then, for every almost complex structure `J`
tamed by `σ`,

`2 g - 2 = ⟨b ⌣ b, [X]⟩ - ⟨c₁(TX, J), i_*[Z]⟩`,

with `g` the genus of `Z`. This is the adjunction formula
`TauCeti.SmoothEmbedding.adjunction_formula`, stated with the data that a symplectic submanifold
comes with: no almost complex structure preserving its tangent planes, symplectic orientations,
and a class whose cap product with `[X]` is `i_*[Z]` in place of the self-intersection number.

## Main results

* `IsSymplecticSubmanifoldEmbedding.two_mul_surfaceGenus_sub_two`, in the namespace
  `TauCeti.SmoothTwoForm.IsNondegenerate`: the formula above.

## Proof

A compatible structure `J₀` preserves the tangent images of `i`
(`TauCeti.SmoothTwoForm.IsNondegenerate.HasSymplecticTangentImages.exists_compatible_mapsTo`).
Re-model `Z` on `𝓡 2` along a linear isomorphism `E' ≃ ℝ²` (`SymplecticGeometry.Remodel`), and
let `g` be the embedding of the re-modelled surface `M` with the image of `i`. Orient `M` by the
pull-back of `σ` along `g`. The re-modelling diffeomorphism pulls this form back to `i^* σ`, so
the orientation is that of `Z` carried to `M`
(`TauCeti.SmoothTwoForm.IsNondegenerate.volumeOrientation_eq_map`), and `g` and `i` push the two
fundamental classes to the same class
(`TauCeti.Manifold.Orientation.mapFundamentalClass_toHomologicalOrientation_map_comp`). As `J₀`
is tamed by `σ`, these are the orientations that `J₀` gives `X` and `M`
(`TauCeti.SmoothTwoForm.Tames.orientationAt_reindex_volumeOrientation`,
`TauCeti.SmoothTwoForm.Tames.orientationAt_volumeOrientation_restrict` and
`Tames.orientation_eq_orientationAt_volumeOrientation_restrict_of_mfderiv_apply_one_eq`).
So `TauCeti.SmoothEmbedding.adjunction_formula` applies to `g` and `J₀`, and, since
`b ⌢ [X] = i_*[Z] = g_*[M]`, the self-intersection number of `g` is `⟨b ⌣ b, [X]⟩`
(`selfIntersectionNumber_eq_evalFundamentalClass_singularCup_of_singularCap_eq`, in the namespace
`TauCeti.SmoothEmbedding`). Finally `J₀` and `J` have the same first Chern class, that of `σ`
(`TauCeti.SmoothTwoForm.IsNondegenerate.firstChernClass_eq_of_tames`).

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  Example 4.4.5 and §2.5.
* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 3.3 (cap products and Poincaré duality).
-/

public section

open Module CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open SymplecticGeometry

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

variable {E : Type} {H : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] [CompactSpace X] [ChartedSpace E X]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {Z : Type} [TopologicalSpace Z] [ChartedSpace E' Z] [IsManifold 𝓘(ℝ, E') ∞ Z] [T2Space Z]
  [CompactSpace Z] [ConnectedSpace Z]
  {σ : SmoothTwoForm I X} {hσ : σ.IsNondegenerate}

/-- **The adjunction formula for a symplectic surface.** Let `X` be a closed four-manifold with a
nondegenerate two-form `σ`, and `i : Z → X` a symplectic submanifold embedding of a closed
connected surface `Z`. Orient `X` by `σ` and `Z` by the pull-back of `σ`, and let
`b ∈ H²(X; ℤ)` be a class whose cap product with the fundamental class of `X` is the image
`i_*[Z]` of the fundamental class of `Z`. Then for every smooth almost complex structure `J`
tamed by `σ`, and any complex model `G` of its tangent bundle,
`2 g - 2 = ⟨b ⌣ b, [X]⟩ - ⟨c₁(TX, J), i_*[Z]⟩`, where `g` is the genus of `Z`. -/
theorem IsSymplecticSubmanifoldEmbedding.two_mul_surfaceGenus_sub_two (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 2) {i : Z → X} (hi : hσ.IsSymplecticSubmanifoldEmbedding 𝓘(ℝ, E') i)
    {b : (TopCat.of X).singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      (ModuleCat.of ℤ (ULift.{0} ℤ)) 2}
    (hb : ((TopCat.of X).singularCap ℤ (ρ_ _).inv (ρ_ _).hom 2 2 4 rfl b).hom
        (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE).fundamentalClass
          hE) =
      ((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
        (n := 1) hE').mapFundamentalClass hE' ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩)
    {J : SmoothAlmostComplexStructure I X} (hJ : σ.Tames J)
    (G : Type*) [NormedAddCommGroup G] [NormedSpace ℂ G] [FiniteDimensional ℂ G]
    [Fact (finrank ℝ E = 2 * finrank ℂ G)] :
    2 * (surfaceGenus Z : ℤ) - 2 =
      (((hσ.volumeOrientation (n := 2) hE).toHomologicalOrientation (n := 3) hE
        ).evalFundamentalClass hE (ModuleCat.of ℤ (ULift ℤ)) (ContinuousMap.id X)
        ((TopCat.of X).singularCup ℤ integralCoeffComul (ModuleCat.uliftTensorSelfIso ℤ).hom
          2 2 4 rfl b b)).down -
      (((hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE').toHomologicalOrientation
        (n := 1) hE').evalFundamentalClass hE' (ModuleCat.of ℤ (ULift ℤ))
        ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩
        (TauCeti.firstChernClass G (J.toContMDiff ⊤).toContinuousComplexStructure.Fiber)).down := by
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  let f : SmoothEmbedding 𝓘(ℝ, E') I ∞ Z X :=
    SmoothEmbedding.ofIsSmoothEmbedding i hi.isSmoothEmbedding
  have hf : (f : Z → X) = i := SmoothEmbedding.coe_ofIsSmoothEmbedding _ _
  -- A compatible structure `J₀` preserving the tangent images of `i`.
  obtain ⟨J₀, hc, hJ₀⟩ := HasSymplecticTangentImages.exists_compatible_mapsTo (f := f)
    (hn := hn) (hf ▸ hi.hasSymplecticTangentImages)
    (isCompact_range f.isEmbedding.continuous).isClosed
  -- Re-model `Z` on `𝓡 2`.
  let Φ : E' ≃ₘ^∞⟮𝓘(ℝ, E'), 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.ofFinrankEq (hE'.trans finrank_euclideanSpace_fin.symm)).toDiffeomorph
  let e := remodelDiffeomorph Φ Z
  let g := f.compDiffeomorphOfBoundaryless e.symm (by simp)
  have hJg : ∀ x, Set.MapsTo (J₀ (g x)) (g.isImmersion.tangentRange x hn)
      (g.isImmersion.tangentRange x hn) :=
    f.mapsTo_tangentRange_compDiffeomorphOfBoundaryless _ (by simp) (A := (J₀ ·)) hJ₀
  have hge : (g : Remodel Φ Z → X) ∘ e = i := by
    ext x
    simp [g, hf]
  -- The symplectic orientation of `M` is that of `Z`, carried by `e`.
  have hτ := hc.tames.restrict hJg
  set oZ := hi.isNondegenerate_mpullback.volumeOrientation (n := 1) hE'
  set oM := hτ.isNondegenerate.volumeOrientation (n := 1)
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have hoM : oM = oZ.map e hn (by rw [Fintype.card_fin, finrank_euclideanSpace_fin]) :=
    hi.isNondegenerate_mpullback.volumeOrientation_eq_map _ hE' _ e
      (by rw [SmoothForm.mpullback_mpullback]; simp only [hge])
  have hmap : (oM.toHomologicalOrientation (n := 1) finrank_euclideanSpace_fin).mapFundamentalClass
      finrank_euclideanSpace_fin (g : C(Remodel Φ Z, X)) =
      (oZ.toHomologicalOrientation (n := 1) hE').mapFundamentalClass hE'
        ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ := by
    rw [hoM, Manifold.Orientation.mapFundamentalClass_toHomologicalOrientation_map_comp hE']
    congr 1
    ext x
    exact congrFun hge x
  -- `J₀` orients `M` and `X` as the symplectic forms do.
  have ho : ∀ c (v : Basis (Fin 2) ℝ (TangentSpace (𝓡 2) c)),
      mfderiv (𝓡 2) I g c (v 1) = J₀ (g c) (mfderiv (𝓡 2) I g c (v 0)) →
        v.orientation = oM.orientationAt c := fun _ v hv ↦
    hc.tames.orientation_eq_orientationAt_volumeOrientation_restrict_of_mfderiv_apply_one_eq hJg
      finrank_euclideanSpace_fin v hv
  -- The self-intersection number of `g` is `⟨b ⌣ b, [X]⟩`, as `b ⌢ [X] = i_*[Z] = g_*[M]`.
  have h22 : 2 * 2 = 2 + finrank ℝ ℂ := by rw [Complex.finrank_real_complex]
  have hX : ((hσ.volumeOrientation (n := 2) hE).reindex (finCongr h22)).reindex
      (finCongr (by rw [Complex.finrank_real_complex])) = hσ.volumeOrientation (n := 2) hE := by
    rw [← Manifold.Orientation.reindex_trans]
    convert Manifold.Orientation.reindex_refl _
    ext
    simp
  have hself := g.selfIntersectionNumber_eq_evalFundamentalClass_singularCup_of_singularCap_eq hE
    J₀ hJg (oX := (hσ.volumeOrientation (n := 2) hE).reindex (finCongr h22))
    (fun c ↦ hc.tames.orientationAt_reindex_volumeOrientation hE h22 (g c))
    (fun c ↦ hc.tames.orientationAt_volumeOrientation_restrict hJg (n := 1)
      finrank_euclideanSpace_fin c) (b := b) (by rw [hX, hmap, hb])
  rw [hX] at hself
  have hadj := g.adjunction_formula hE G J₀ hJg oM ho
  have hev : ∀ c, (oM.toHomologicalOrientation (n := 1) finrank_euclideanSpace_fin
      ).evalFundamentalClass finrank_euclideanSpace_fin (ModuleCat.of ℤ (ULift ℤ))
        (g : C(Remodel Φ Z, X)) c =
      (oZ.toHomologicalOrientation (n := 1) hE').evalFundamentalClass hE'
        (ModuleCat.of ℤ (ULift ℤ)) ⟨i, hi.isSmoothEmbedding.contMDiff.continuous⟩ c := fun c ↦ by
    rw [HomologicalOrientation.evalFundamentalClass_apply,
      HomologicalOrientation.evalFundamentalClass_apply, hmap]
  rw [hself, ← hσ.firstChernClass_eq_of_tames G hc.tames, hσ.firstChernClass_eq_of_tames G hJ,
    hev] at hadj
  -- `Remodel Φ Z` is `Z` with the same topology, so the two surfaces have the same genus.
  exact hadj

end TauCeti.SmoothTwoForm.IsNondegenerate

end
