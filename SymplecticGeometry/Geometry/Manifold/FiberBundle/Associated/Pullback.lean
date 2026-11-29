/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Pullback
public import TauCeti.Topology.VectorBundle.Associated.Pullback

/-!
# Smoothness of the pull-back comparison on the native total spaces

Let `P` be a principal `G`-bundle over `B`, let `G` act on a normed space `F`, and let
`f : B' → B` be a continuous map from a manifold. Tau Ceti compares the two bundles
`AssociatedBundle G (f *ᵖ P) F` and `f *ᵖ AssociatedBundle G P F` over `B'` by the homeomorphism
`TauCeti.AssociatedBundle.pullbackHomeomorph` of total spaces, and proves it smooth for the
charts through the fibre, on the type copies `TauCeti.ManifoldTotalSpace`
(`TauCeti.AssociatedBundle.contMDiff_pullbackHomeomorph_iff`, which gives
`TauCeti.AssociatedBundle.pullbackDiffeomorph`).

This file carries that smoothness to the total spaces themselves, with Mathlib's charts
`FiberBundle.chartedSpace`, modelled on `ModelProd HB' F`, which are the charts of the manifold
structure of a smooth vector bundle. Since the fibre is a normed space with its self model, the
identification of a total space with its copy is smooth in both directions
(`TauCeti.ManifoldTotalSpace.contMDiff_homeomorph` and
`TauCeti.ManifoldTotalSpace.contMDiff_homeomorph_symm`), so the comparison and its inverse are
smooth there too. No smoothness of `P`, of the action or of `f` is needed, and no linearity of
the action: the statements are about charts, which exist in this generality.

When `G` acts linearly, the comparison is fibre by fibre the continuous linear equivalence
`TauCeti.AssociatedBundle.pullbackContinuousLinearEquiv`, and the last two theorems state the
smoothness of the map of total spaces that it and its inverse induce. For a principal
`Circle`-bundle and a weight `k`, this is the comparison of
`SymplecticGeometry.PowerBundle (f *ᵖ P) k` with `f *ᵖ SymplecticGeometry.PowerBundle P k`.

## Main results

* `TauCeti.AssociatedBundle.contMDiff_pullbackHomeomorph` and
  `TauCeti.AssociatedBundle.contMDiff_pullbackHomeomorph_symm`: the comparison and its inverse
  are `C^n` for the charts `FiberBundle.chartedSpace`.
* `TauCeti.AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv` and
  `TauCeti.AssociatedBundle.contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm`: the same
  for the maps of total spaces induced by the continuous linear comparison and its inverse.

## References

* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*,
  §§10.7 and 10.11.
-/

public section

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
`f *ᵖ AssociatedBundle G P F`, is `C^n` for the charts `FiberBundle.chartedSpace` of both total
spaces. -/
theorem contMDiff_pullbackHomeomorph :
    ContMDiff (IB'.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F)) n
      (pullbackHomeomorph (G := G) (P := P) (F := F) f) := by
  have h := (contMDiff_pullbackHomeomorph_iff (IM := IB'.prod 𝓘(𝕜, F)) (n := n) (IB' := IB')
    (IF := 𝓘(𝕜, F)) (G := G) (P := P) (F := F) f (q := id)).mp
      (ManifoldTotalSpace.contMDiff_homeomorph n F _ IB')
  exact ((ManifoldTotalSpace.contMDiff_homeomorph_symm n F _ IB').comp h).congr fun z ↦
    ((ManifoldTotalSpace.homeomorph F _).symm_apply_apply _).symm

variable (n IB') in
/-- The inverse of the pull-back comparison `pullbackHomeomorph f`, from
`f *ᵖ AssociatedBundle G P F` to `AssociatedBundle G (f *ᵖ P) F`, is `C^n` for the charts
`FiberBundle.chartedSpace` of both total spaces. -/
theorem contMDiff_pullbackHomeomorph_symm :
    ContMDiff (IB'.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F)) n
      (pullbackHomeomorph (G := G) (P := P) (F := F) f).symm := by
  have h := (contMDiff_pullbackHomeomorph_iff (IM := IB'.prod 𝓘(𝕜, F)) (n := n) (IB' := IB')
    (IF := 𝓘(𝕜, F)) (G := G) (P := P) (F := F) f (q := (pullbackHomeomorph f).symm)).mpr
      ((ManifoldTotalSpace.contMDiff_homeomorph n F _ IB').congr fun z ↦
        congrArg _ ((pullbackHomeomorph f).apply_symm_apply z))
  exact ((ManifoldTotalSpace.contMDiff_homeomorph_symm n F _ IB').comp h).congr fun z ↦
    ((ManifoldTotalSpace.homeomorph F _).symm_apply_apply _).symm

end MulAction

section Linear

variable [DistribMulAction G F] [SMulCommClass G 𝕜 F] [ContinuousSMul G F]
  [∀ b, Nonempty (AssociatedBundle G P F b)]

variable (n IB') in
/-- The map of total spaces induced by the continuous linear pull-back comparison
`pullbackContinuousLinearEquiv 𝕜 f`, from `AssociatedBundle G (f *ᵖ P) F` to
`f *ᵖ AssociatedBundle G P F`, is `C^n` for the charts `FiberBundle.chartedSpace`, which are
those of the smooth vector bundle structures on both sides. -/
theorem contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv :
    ContMDiff (IB'.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F)) n
      fun z : TotalSpace F (AssociatedBundle G ((f : B' → B) *ᵖ P) F) ↦
        (⟨z.proj, pullbackContinuousLinearEquiv 𝕜 f z.proj z.snd⟩ :
          TotalSpace F ((f : B' → B) *ᵖ (AssociatedBundle G P F))) :=
  (contMDiff_pullbackHomeomorph n IB' f).congr fun z ↦ by
    rw [pullbackContinuousLinearEquiv_apply, pullbackHomeomorph_apply]

variable (n IB') in
/-- The map of total spaces induced by the inverse of the continuous linear pull-back comparison
`pullbackContinuousLinearEquiv 𝕜 f`, from `f *ᵖ AssociatedBundle G P F` to
`AssociatedBundle G (f *ᵖ P) F`, is `C^n` for the charts `FiberBundle.chartedSpace`, which are
those of the smooth vector bundle structures on both sides. -/
theorem contMDiff_totalSpaceMk_pullbackContinuousLinearEquiv_symm :
    ContMDiff (IB'.prod 𝓘(𝕜, F)) (IB'.prod 𝓘(𝕜, F)) n
      fun z : TotalSpace F ((f : B' → B) *ᵖ (AssociatedBundle G P F)) ↦
        (⟨z.proj, (pullbackContinuousLinearEquiv 𝕜 f z.proj).symm z.snd⟩ :
          TotalSpace F (AssociatedBundle G ((f : B' → B) *ᵖ P) F)) :=
  (contMDiff_pullbackHomeomorph_symm n IB' f).congr fun z ↦ by
    rw [pullbackContinuousLinearEquiv_symm_apply, pullbackHomeomorph_symm_apply]

end Linear

end TauCeti.AssociatedBundle

end
