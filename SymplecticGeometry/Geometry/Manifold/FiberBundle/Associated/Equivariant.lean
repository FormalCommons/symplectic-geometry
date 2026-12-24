/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.FiberBundle.Associated.Principal
public import SymplecticGeometry.Topology.FiberBundle.Pullback

/-!
# Associated bundles of an equivariant map of principal bundles, over the base

Let `φ : ∀ b, P b → Q b` be a `C^n` map of principal bundles over `B`, equivariant along a group
morphism `ρ : G →* H`, and let `G` act on `F` through `ρ`. Tau Ceti's
`TauCeti.AssociatedBundle.diffeomorphOfEquivariant` is the `C^n` diffeomorphism
`P ×_G F ≃ₘ^n Q ×_H F`, `[p, v] ↦ [φ b p, v]`, between the charted total spaces. This file
records that it sends the fibre over each point `b` of `B` to the fibre over `b`, so that the two
associated bundles are diffeomorphic over `B`. It is the analogue for associated bundles of Tau
Ceti's `TauCeti.PrincipalBundle.diffeomorphOfEquivariant_proj`.

## Main results

* `TauCeti.AssociatedBundle.isOverBase_diffeomorphOfEquivariant`: the diffeomorphism
  `P ×_G F ≃ₘ^n Q ×_H F` given by an equivariant map lies over the base.
* `TauCeti.AssociatedBundle.diffeomorphicOver_of_equivariant`: so `P ×_G F` and `Q ×_H F` are
  `C^n` diffeomorphic over the base.
-/

public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.AssociatedBundle

variable {n : ℕ∞ω} {𝕜 B G H F : Type*} [NontriviallyNormedField 𝕜]
  {EB HB EF HF EG HG EH HH : Type*}
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup EF] [NormedSpace 𝕜 EF] [TopologicalSpace HF]
  {IF : ModelWithCorners 𝕜 EF HF} [TopologicalSpace F] [ChartedSpace HF F]
  [NormedAddCommGroup EG] [NormedSpace 𝕜 EG] [TopologicalSpace HG] {IG : ModelWithCorners 𝕜 EG HG}
  [NormedAddCommGroup EH] [NormedSpace 𝕜 EH] [TopologicalSpace HH] {IH : ModelWithCorners 𝕜 EH HH}
  [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [ChartedSpace HG G] [ChartedSpace HH H]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  {Q : B → Type*} [TopologicalSpace (TotalSpace H Q)] [∀ b, TopologicalSpace (Q b)]
  [FiberBundle H Q] [MulAction G F] [ContinuousSMul G F] [MulAction H F] [ContinuousSMul H F]
  [∀ b, MulAction Hᵐᵒᵖ (Q b)] [PrincipalBundle H Q] [LieGroup IH n H] [ContMDiffSMul IH IF n H F]
  (ρ : G →* H) (φ : ∀ b, P b → Q b)
  (hφ : ∀ b (p : P b) (g : G), φ b (MulOpposite.op g • p) = MulOpposite.op (ρ g) • φ b p)
  (hφc : ContMDiff (IB.prod IG) (IB.prod IH) n
    (fun x : ManifoldTotalSpace G P ↦ ManifoldTotalSpace.homeomorph H Q
      ⟨((ManifoldTotalSpace.homeomorph G P).symm x).proj,
        φ _ ((ManifoldTotalSpace.homeomorph G P).symm x).snd⟩))
  (hF : ∀ (g : G) (v : F), g • v = ρ g • v)

/-- The diffeomorphism `P ×_G F ≃ₘ^n Q ×_H F`, `[p, v] ↦ [φ b p, v]`, given by a `ρ`-equivariant
`C^n` map `φ` of principal bundles, lies over the base: it sends the fibre over `b` to the fibre
over `b`. -/
theorem isOverBase_diffeomorphOfEquivariant :
    ManifoldTotalSpace.IsOverBase (diffeomorphOfEquivariant (IF := IF) ρ φ hφ hφc hF) :=
  ManifoldTotalSpace.isOverBase_iff.2 fun y ↦ by
    obtain ⟨z, rfl⟩ := (ManifoldTotalSpace.homeomorph _ _).surjective y
    rw [diffeomorphOfEquivariant_apply, ManifoldTotalSpace.proj_homeomorph_apply,
      ManifoldTotalSpace.proj_homeomorph_apply]

include ρ φ hφ hφc hF in
/-- A `ρ`-equivariant `C^n` map `φ` of principal bundles over `B`, `ρ : G →* H`, with `G` acting on
`F` through `ρ`, makes the associated bundles `P ×_G F` and `Q ×_H F` `C^n` diffeomorphic over
`B`, by `[p, v] ↦ [φ b p, v]`. -/
theorem diffeomorphicOver_of_equivariant :
    ManifoldTotalSpace.DiffeomorphicOver (IB.prod IF) (IB.prod IF) n
      F (AssociatedBundle G P F) F (AssociatedBundle H Q F) :=
  ManifoldTotalSpace.diffeomorphicOver_iff.2
    ⟨diffeomorphOfEquivariant ρ φ hφ hφc hF, isOverBase_diffeomorphOfEquivariant ρ φ hφ hφc hF⟩

end TauCeti.AssociatedBundle

end
