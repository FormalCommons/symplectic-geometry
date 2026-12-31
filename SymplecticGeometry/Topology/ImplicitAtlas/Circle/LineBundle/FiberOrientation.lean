/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.ThomCocycle
public import SymplecticGeometry.Topology.ImplicitAtlas.Circle.LineBundle.FiberEquiv

/-!
# The Thom class of the Borel line bundle on the fibre through a point

For a circle pair `P` and a point `v` of $E(Y)$, the fibre map $c \mapsto [v, c]$
(`SymplecticGeometry.circleBorel.fiberEquiv P v`) identifies `ULift ℂ` with the fibre of the Borel
line bundle over the orbit $\pi(v)$, complex linearly. This file shows that it carries the complex
orientation of that fibre (`SymplecticGeometry.circleBorel.lineBundleOrientation`) back to
`Complex.orientation`, carried to `ULift ℂ` along `ContinuousLinearEquiv.ulift`: both are the
canonical real orientations of complex lines (Tau Ceti's `TauCeti.complexOrientation`), which
complex linear isomorphisms preserve (`TauCeti.VectorBundleOrientation.map_complex_same`,
`LinearEquiv.map_complexOrientation`), and on `ℂ` the canonical one is Mathlib's standard
orientation (`TauCeti.reindex_complexOrientation_complex`).

So the map of pairs `SymplecticGeometry.circleBorel.fiberEquivThomPairMap P v` from
$(\mathbb C, \mathbb C \setminus 0)$ into the Thom pair pulls the integral canonical Thom class of
the complex orientation back to the generator of $H^2(\mathbb C, \mathbb C \setminus 0; \mathbb Z)$
selected by `Complex.orientation` (`Orientation.modelThomGenerator`): Tau Ceti's canonical Thom
class restricts so on every fibre read through a linear isomorphism
(`singularCohomologyMap_complZeroPairIso_hom_comp_fiberThomPairMap_canonicalThomClass`, in the
namespace `TauCeti.VectorBundleOrientation`).

## Main results

* `SymplecticGeometry.circleBorel.map_fiberEquiv_symm_lineBundleOrientation`: the fibre map
  through `v` preserves the complex orientations.
* `SymplecticGeometry.circleBorel.singularCohomologyMap_fiberEquivThomPairMap_canonicalThomClass`:
  the canonical Thom class restricted along the fibre map is the generator selected by
  `Complex.orientation`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9 (the Thom class restricted to a fibre) and §14 (the canonical orientation of
  a complex vector space).
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti Module

namespace SymplecticGeometry.circleBorel

-- The zero of the fibres of `lineBundle P` is found through their additive monoid, as in
-- `Circle/ThomCocycle.lean`, so that Tau Ceti's lemmas on Thom pairs apply without unfolding the
-- fibres.
attribute [local instance high] AddZero.toZero AddZeroClass.toAddZero AddMonoid.toAddZeroClass
  AddCommMonoid.toAddMonoid

variable {P : CirclePair.{u}}

/-- **The fibre map preserves the complex orientations**: the inverse of the fibre map
`fiberEquiv P v`, $c \mapsto [v, c]$, carries the complex orientation `lineBundleOrientation P` of
the fibre over the orbit of `v` to `Complex.orientation` carried to `ULift ℂ` along
`ContinuousLinearEquiv.ulift`, reindexed from `Fin 2` to `Fin (finrank ℝ (ULift ℂ))`. -/
theorem map_fiberEquiv_symm_lineBundleOrientation (v : totalSpace P) :
    Orientation.map (Fin (finrank ℝ (ULift.{u} ℂ)))
        (((fiberEquiv P v).symm.restrictScalars ℝ).toLinearEquiv)
        (lineBundleOrientation P (Quotient.mk _ v)) =
      Orientation.reindex ℝ (ULift.{u} ℂ) (finCongr (by simp))
        (Complex.orientation.map (Fin 2)
          (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv) := by
  rw [lineBundleOrientation_def, VectorBundleOrientation.reindex_apply]
  -- The fibres of `lineBundle P` are type synonyms of `ULift ℂ`, so `rw` would build an
  -- ill-typed motive here; the steps are composed with `trans` instead.
  refine (Orientation.map_reindex _ _ _).trans ?_
  -- The fibre map is complex linear, so it carries the canonical orientation of the fibre to that
  -- of `ULift ℂ`, read as the fibre of the trivial bundle over a point.
  have h1 := VectorBundleOrientation.map_complex_same (F := ULift.{u} ℂ)
    (E := Bundle.Trivial PUnit.{u + 1} (ULift.{u} ℂ)) (b := PUnit.unit)
    ((fiberEquiv P v).symm.toLinearEquiv)
  rw [VectorBundleOrientation.complex_trivial, VectorBundleOrientation.trivial_apply] at h1
  refine (congrArg _ h1).trans ?_
  have h2 := ((ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℂ] ℂ).symm.toLinearEquiv
    ).map_complexOrientation
  rw [← reindex_complexOrientation_complex, Orientation.map_reindex]
  -- `erw`: `h2` is stated for the restriction of scalars of the complex linear equivalence,
  -- which is the real one of the goal only after unfolding.
  erw [h2]
  simp only [← Orientation.reindex_trans]
  congr 1

open VectorBundleOrientation in
/-- **The Thom class on the fibre through `v`**: the map of pairs `fiberEquivThomPairMap P v`,
$c \mapsto [v, c]$ from $(\mathbb C, \mathbb C \setminus 0)$ into the Thom pair, pulls the integral
canonical Thom class of the complex orientation `lineBundleOrientation P` back to the generator of
`H²(ULift ℂ, ULift ℂ ∖ {0}; ℤ)` selected by `Complex.orientation`, carried to `ULift ℂ` along
`ContinuousLinearEquiv.ulift` and reindexed to `Fin (finrank ℝ (ULift ℂ))`. -/
theorem singularCohomologyMap_fiberEquivThomPairMap_canonicalThomClass (v : totalSpace P) :
    TopPair.singularCohomologyMap (fiberEquivThomPairMap P v) _
        ((lineBundleOrientation P).canonicalThomClass rfl) =
      Orientation.modelThomGenerator (Orientation.reindex ℝ (ULift.{u} ℂ) (finCongr (by simp))
        (Complex.orientation.map (Fin 2)
          (ContinuousLinearEquiv.ulift : ULift.{u} ℂ ≃L[ℝ] ℂ).symm.toLinearEquiv)) rfl := by
  have hφ : fiberEquivThomPairMap P v =
      ((fiberEquiv P v).restrictScalars ℝ).complZeroPairIso.hom ≫
        fiberThomPairMap (ULift.{u} ℂ) (lineBundle P) (Quotient.mk _ v) := by
    rw [fiberEquivThomPairMap_def]
    congr 1
    -- Both maps of pairs are induced by the same function, `fiberEquiv P v`.
    rw [ContinuousLinearEquiv.complZeroPairIso_hom, ContinuousLinearEquiv.complZeroPairIso_hom]
    rfl
  rw [hφ]
  refine (singularCohomologyMap_complZeroPairIso_hom_comp_fiberThomPairMap_canonicalThomClass
    (lineBundleOrientation P) rfl rfl ((fiberEquiv P v).restrictScalars ℝ)).trans ?_
  exact congrArg (Orientation.modelThomGenerator · rfl)
    (map_fiberEquiv_symm_lineBundleOrientation v)

end SymplecticGeometry.circleBorel

end
