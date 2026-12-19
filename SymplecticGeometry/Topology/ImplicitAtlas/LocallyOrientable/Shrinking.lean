/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.Shrinking
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Local orientability under shrinking

A shrinking `𝒜' → 𝒜` of implicit atlases
(`TauCeti.ImplicitAtlas.Core.Shrinking`, in
`SymplecticGeometry/Topology/ImplicitAtlas/Shrinking.lean`) consists of equivariant open
embeddings `ι_I : X'_I → X_I` that carry regular zeros of `𝒜'` to regular zeros of `𝒜`. An open
embedding identifies the local homology of `X'_I` at `x` with that of `X_I` at `ι_I x`,
compatibly with the action of the stabilizer, so local orientability passes from `𝒜` to `𝒜'`.
For atlases with boundary, `ι_I` also carries points off `∂X'_I` to points off `∂X_I`, and the
shrinking restricts to one of the boundary atlases
(`TauCeti.ImplicitAtlasWithBoundary.Shrinking.boundaryAtlas`), so the predicate
`TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable` passes to `𝒜'` as well.

The proofs adapt that of Tau Ceti's `TauCeti.ImplicitAtlas.IsLocallyOrientable.restrictThickening`
(in Tau Ceti's `TauCeti/Topology/ImplicitAtlas/LocallyOrientable/Shrinking.lean`), with the
open embedding `ι_I` in place of the inclusion of an open subthickening.

## Main results

* `TauCeti.ImplicitAtlas.Core.Shrinking.localHomologyMap_act_eq_zsmul_id_iff`: an element `g` of
  `Γ_I` fixing `x ∈ X'_I` acts on the local homology of `X_I` at `ι_I x` by an integer exactly when
  it acts by the same integer on the local homology of `X'_I` at `x`.
* `TauCeti.ImplicitAtlas.IsLocallyOrientable.of_shrinking`: a shrinking of a locally orientable
  implicit atlas is locally orientable.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.of_shrinking`: the same for atlases with
  boundary.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.1.2 and
  Section 5.2 [Pardon2016].
-/

public section

open CategoryTheory Set Topology

universe w

namespace TauCeti

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type*} [TopologicalSpace X]

namespace ImplicitAtlas.Core.Shrinking

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}

/-- If `g ∈ Γ_I` fixes `x ∈ X'_I`, it fixes `ι_I x ∈ X_I`. -/
theorem act_thickeningMap_eq (S : 𝒜'.Shrinking 𝒜) {I : Finset A} {g : (α : I) → Γ α}
    {x : T' I} (hg : act' I g x = x) :
    act I g (S.thickeningMap I x) = S.thickeningMap I x := by
  rw [← S.thickeningMap_act, hg]

/-- **A shrinking preserves the action of stabilizers on local homology.** If `g ∈ Γ_I` fixes
`x ∈ X'_I`, then `g` acts on `Hₙ(X_I, X_I ∖ {ι_I x}; ℤ)` as multiplication by an integer `c`
exactly when it acts on `Hₙ(X'_I, X'_I ∖ {x}; ℤ)` as multiplication by `c`. -/
theorem localHomologyMap_act_eq_zsmul_id_iff (S : 𝒜'.Shrinking 𝒜) {I : Finset A}
    {g : (α : I) → Γ α} {x : T' I} (hg : act' I g x = x) (n : ℕ) (c : ℤ) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq (S.act_thickeningMap_eq hg)) n =
        c • 𝟙 _ ↔
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act' I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n = c • 𝟙 _ :=
  localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding _ (S.isOpenEmbedding_thickeningMap I) x
    (fun z ↦ (S.thickeningMap_act I g z).symm) _ _ n c

end ImplicitAtlas.Core.Shrinking

variable {d : ℤ}

/-- **A shrinking of a locally orientable implicit atlas is locally orientable.** The open
embeddings `ι_I` of a shrinking `𝒜' → 𝒜` carry regular zeros of `𝒜'` to regular zeros of `𝒜`
and identify the local homology at them, compatibly with the action of the stabilizers. -/
theorem ImplicitAtlas.IsLocallyOrientable.of_shrinking {𝒜 : ImplicitAtlas Γ E ρ T act X d}
    {𝒜' : ImplicitAtlas Γ E ρ T' act' X d} (h : 𝒜.IsLocallyOrientable)
    (S : 𝒜'.toCore.Shrinking 𝒜.toCore) : 𝒜'.IsLocallyOrientable :=
  isLocallyOrientable_iff.2 fun _ _ hx hx₀ _ hg _ hn ↦
    (S.localHomologyMap_act_eq_zsmul_id_iff hg _ _).1 <|
      h.localHomologyMap_eq (S.regLocus_subset_preimage_regLocus _ hx)
        (S.thickeningMap_mem_kuranishiZeroSet_iff.2 hx₀) (S.act_thickeningMap_eq hg) hn

/-- **A shrinking of a locally orientable implicit atlas with boundary is locally orientable.**
Off the boundary, the condition passes along the open embeddings `ι_I`, which carry points off
`∂X'_I` to points off `∂X_I`; on the boundary atlases, it passes along the shrinking
`TauCeti.ImplicitAtlasWithBoundary.Shrinking.boundaryAtlas` that `ι_I` restricts to. -/
theorem ImplicitAtlasWithBoundary.IsLocallyOrientable.of_shrinking {bd : Set X}
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
    {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (h : 𝒜.IsLocallyOrientable)
    (S : 𝒜'.Shrinking 𝒜) : 𝒜'.IsLocallyOrientable :=
  isLocallyOrientable_iff.2
    ⟨fun _ _ hx hxb hx₀ _ hg _ hn ↦
      (S.localHomologyMap_act_eq_zsmul_id_iff hg _ _).1 <|
        h.localHomologyMap_eq (S.regLocus_subset_preimage_regLocus _ hx)
          (S.thickeningMap_mem_boundary_iff.not.2 hxb)
          (S.thickeningMap_mem_kuranishiZeroSet_iff.2 hx₀) (S.act_thickeningMap_eq hg) hn,
      h.boundaryAtlas.of_shrinking S.boundaryAtlas⟩

end TauCeti

end
