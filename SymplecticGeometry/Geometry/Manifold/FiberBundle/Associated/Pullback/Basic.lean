/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Pullback
public import TauCeti.Topology.VectorBundle.Associated.Pullback
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Pullback

/-!
# The pull-back comparison as a diffeomorphism of the native total spaces

Let `P` be a principal `G`-bundle over `B`, let `G` act on a normed space `F`, and let
`f : B' → B` be a continuous map from a manifold. Tau Ceti compares the two bundles
`AssociatedBundle G (f *ᵖ P) F` and `f *ᵖ AssociatedBundle G P F` over `B'` by the homeomorphism
`TauCeti.AssociatedBundle.pullbackHomeomorph` of total spaces, and makes it a diffeomorphism,
`TauCeti.AssociatedBundle.pullbackDiffeomorph`, of the type copies
`TauCeti.ManifoldTotalSpace` charted through the fibre.

This file transports that diffeomorphism to the total spaces themselves, with Mathlib's charts
`FiberBundle.chartedSpace`, modelled on `ModelProd HB' F`, which are the charts of the manifold
structure of a smooth vector bundle. It conjugates `pullbackDiffeomorph` by the identifications
`TauCeti.ManifoldTotalSpace.homeomorphDiffeomorph` of both total spaces with their copies. No
smoothness of `P`, of the action or of `f` is needed, and no linearity of the action.

When `G` acts linearly, the comparison is fibre by fibre the continuous linear equivalence
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv 𝕜' f`, over any field `𝕜'` for which
the action is linear, which need not be the field of the manifold model. Two theorems
state the smoothness of the maps of total spaces that it and its inverse induce. For a principal
`Circle`-bundle and a weight `k`, they apply with `𝕜' = ℂ` over real manifolds, to the
comparison of `SymplecticGeometry.PowerBundle (f *ᵖ P) k` with
`f *ᵖ SymplecticGeometry.PowerBundle P k`. The last theorem moves a `C^n` section along a `C^n`
map `f` by the inverse comparison, and gets a `C^n` section of the associated bundle of
`f *ᵖ P`.

## Main definitions and results

* `TauCeti.AssociatedBundle.pullbackTotalSpaceDiffeomorph`: the comparison
  `pullbackHomeomorph f` as a `C^n` diffeomorphism for the charts `FiberBundle.chartedSpace`.
* `TauCeti.AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv` and
  `TauCeti.AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm`: the maps
  of total spaces induced by the continuous linear comparison and its inverse are `C^n`.
* `TauCeti.AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply`:
  a `C^n` section along a `C^n` map `f`, moved by the inverse comparison, is a `C^n` section of
  the associated bundle of `f *ᵖ P`.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
  §§10.7 and 10.11.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff

namespace TauCeti.AssociatedBundle

variable {n : ℕ∞ω} {𝕜 B B' G F : Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B]
  {EB' : Type*} [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] {HB' : Type*} [TopologicalSpace HB']
  {IB' : ModelWithCorners 𝕜 EB' HB'} [TopologicalSpace B'] [ChartedSpace HB' B']
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [Group G] [TopologicalSpace G]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, Nonempty (P b)]
  [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {K : Type*} [FunLike K B' B] [ContinuousMapClass K B' B] (f : K)

section MulAction

variable [MulAction G F] [ContinuousSMul G F] [∀ b, Nonempty (AssociatedBundle G P F b)]

variable (n IB') in
/-- The pull-back comparison `pullbackHomeomorph f`, from `AssociatedBundle G (f *ᵖ P) F` to
`f *ᵖ AssociatedBundle G P F`, as a `C^n` diffeomorphism for the charts
`FiberBundle.chartedSpace` of both total spaces. -/
def pullbackTotalSpaceDiffeomorph :
    TotalSpace F (AssociatedBundle G ((f : B' → B) *ᵖ P) F) ≃ₘ^n⟮IB'.prod 𝓘(𝕜, F),
      IB'.prod 𝓘(𝕜, F)⟯ TotalSpace F ((f : B' → B) *ᵖ (AssociatedBundle G P F)) :=
  (ManifoldTotalSpace.homeomorphDiffeomorph n IB' F _).trans
    ((pullbackDiffeomorph f).trans (ManifoldTotalSpace.homeomorphDiffeomorph n IB' F _).symm)

@[simp]
theorem coe_pullbackTotalSpaceDiffeomorph :
    ⇑(pullbackTotalSpaceDiffeomorph n IB' (G := G) (P := P) (F := F) f) =
      pullbackHomeomorph f := by
  funext z
  simp [pullbackTotalSpaceDiffeomorph]

@[simp]
theorem coe_pullbackTotalSpaceDiffeomorph_symm :
    ⇑(pullbackTotalSpaceDiffeomorph n IB' (G := G) (P := P) (F := F) f).symm =
      (pullbackHomeomorph f).symm := by
  funext z
  apply (pullbackTotalSpaceDiffeomorph n IB' f).injective
  simp

end MulAction

section Linear

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedSpace 𝕜' F]
  [DistribMulAction G F] [SMulCommClass G 𝕜' F] [ContinuousSMul G F]
  [∀ b, Nonempty (AssociatedBundle G P F b)]

variable (n IB' 𝕜') in
/-- The map of total spaces induced by the continuous `𝕜'`-linear pull-back comparison
`pullbackContinuousLinearEquiv 𝕜' f`, from `AssociatedBundle G (f *ᵖ P) F` to
`f *ᵖ AssociatedBundle G P F`, is `C^n` for the charts `FiberBundle.chartedSpace`, which are
those of the smooth vector bundle structures on both sides. -/
theorem contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv :
    ContMDiff (IB'.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F)) n
      fun z : TotalSpace F (AssociatedBundle G ((f : B' → B) *ᵖ P) F) ↦
        (⟨z.proj, pullbackContinuousLinearEquiv 𝕜' f z.proj z.snd⟩ :
          TotalSpace F ((f : B' → B) *ᵖ (AssociatedBundle G P F))) :=
  (pullbackTotalSpaceDiffeomorph n IB' f).contMDiff.congr fun z ↦ by
    rw [coe_pullbackTotalSpaceDiffeomorph, pullbackContinuousLinearEquiv_apply,
      pullbackHomeomorph_apply]

variable (n IB' 𝕜') in
/-- The map of total spaces induced by the inverse of the continuous `𝕜'`-linear pull-back
comparison `pullbackContinuousLinearEquiv 𝕜' f`, from `f *ᵖ AssociatedBundle G P F` to
`AssociatedBundle G (f *ᵖ P) F`, is `C^n` for the charts `FiberBundle.chartedSpace`, which are
those of the smooth vector bundle structures on both sides. -/
theorem contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm :
    ContMDiff (IB'.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F)) n
      fun z : TotalSpace F ((f : B' → B) *ᵖ (AssociatedBundle G P F)) ↦
        (⟨z.proj, (pullbackContinuousLinearEquiv 𝕜' f z.proj).symm z.snd⟩ :
          TotalSpace F (AssociatedBundle G ((f : B' → B) *ᵖ P) F)) :=
  (pullbackTotalSpaceDiffeomorph n IB' f).symm.contMDiff.congr fun z ↦ by
    rw [coe_pullbackTotalSpaceDiffeomorph_symm, pullbackContinuousLinearEquiv_symm_apply,
      pullbackHomeomorph_symm_apply]

variable (𝕜') in
variable {EB HB : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [ChartedSpace HB B] in
/-- A `C^n` section `s` of `AssociatedBundle G P F` along a `C^n` map `f`, moved into
`AssociatedBundle G (f *ᵖ P) F` by the inverse of the comparison
`pullbackContinuousLinearEquiv 𝕜' f`, is a `C^n` section of that bundle. -/
theorem contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm_apply
    (hf : ContMDiff IB' IB n f) {s : Π b, AssociatedBundle G P F (f b)}
    (hs : ContMDiff IB' (IB.prod 𝓘(𝕜, F)) n fun b ↦ TotalSpace.mk' F (f b) (s b)) :
    ContMDiff IB' (IB'.prod 𝓘(𝕜, F)) n fun b ↦ TotalSpace.mk' F b
      ((pullbackContinuousLinearEquiv 𝕜' f b).symm (s b) :
        AssociatedBundle G ((f : B' → B) *ᵖ P) F b) :=
  (contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm (n := n) (IB' := IB') (𝕜' := 𝕜')
    f).comp
    ((Bundle.Pullback.contMDiff_iff f hf (q := fun b ↦
      (⟨b, s b⟩ : TotalSpace F ((f : B' → B) *ᵖ (AssociatedBundle G P F))))).2
        ⟨contMDiff_id, hs⟩)

end Linear

end TauCeti.AssociatedBundle

end
