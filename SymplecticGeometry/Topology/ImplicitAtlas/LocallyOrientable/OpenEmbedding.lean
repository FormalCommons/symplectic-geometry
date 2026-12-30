/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.Topology.Maps.Embedding

/-!
# Local orientability along open embeddings of thickenings

Local orientability of an implicit atlas is a condition at each regular zero `x` of a thickening
`X_I`, on the action of the stabilizer of `x` on the local homology `Hₙ(X_I, X_I ∖ {x}; ℤ)`. An
open embedding identifies local homology, so the condition at `x` is the same as the condition at
the image of `x` under an open embedding `f_I : X'_I → X_I` that commutes with the actions of
`Γ_I`. This file states that once, for families of open embeddings of thickenings between two
atlases over possibly different base spaces, with the same groups, obstruction spaces and virtual
dimension, and derives that local orientability passes back along such a family when it carries
regular points to regular points and zeros of the Kuranishi maps to zeros (and, with boundary,
when `f_I⁻¹(∂X_I) = ∂X'_I`).

The results for shrinkings (`LocallyOrientable/Shrinking.lean`) and for the union of two atlases
with one index set (`LocallyOrientable/Union.lean`) are derived from these.

The proofs adapt that of Tau Ceti's `TauCeti.ImplicitAtlas.IsLocallyOrientable.restrictThickening`
(in Tau Ceti's `TauCeti/Topology/ImplicitAtlas/LocallyOrientable/Shrinking.lean`), with an open
embedding `f_I` in place of the inclusion of an open subthickening, through Tau Ceti's
`TauCeti.localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding`.

## Main results

* `TauCeti.ImplicitAtlas.forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding`: the condition
  of local orientability at `f x` is the condition at `x`.
* `TauCeti.ImplicitAtlas.IsLocallyOrientable.of_isOpenEmbedding`: local orientability of an
  implicit atlas passes back along equivariant open embeddings of thickenings that carry regular
  zeros to regular zeros.
* `ImplicitAtlasWithBoundary.forall_localHomologyMap_boundaryAtlas_eq_sign_iff_of_isOpenEmbedding`:
  for atlases with boundary and an embedding with `f⁻¹(∂X_I) = ∂X'_I`, the same on the boundary
  atlases, at a point of `∂X'_I` and its image in `∂X_I`.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.of_isOpenEmbedding`: the same for atlases
  with boundary, along embeddings that also identify the boundaries.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.2 and §5.2.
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
  {X : Type*} [TopologicalSpace X] {X' : Type*} [TopologicalSpace X'] {d : ℤ}

namespace ImplicitAtlas

omit [DecidableEq A] [∀ α, Finite (Γ α)] [∀ α, FiniteDimensional ℝ (E α)]
  [∀ I, T2Space (T' I)] in
variable (ρ d) in
/-- **The condition of local orientability at a point is local.** Let `f : X'_I → X_I` be an open
embedding that commutes with the actions of `Γ_I`. Then every element of `Γ_I` fixing `f x` acts on
`Hₙ(X_I, X_I ∖ {f x}; ℤ)`, `n = d + dim E_I`, by the sign of its determinant on `E_I` exactly when
every element of `Γ_I` fixing `x` acts on `Hₙ(X'_I, X'_I ∖ {x}; ℤ)` by that sign. -/
theorem forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding {I : Finset A} {f : T' I → T I}
    (hf : IsOpenEmbedding f) (hact : ∀ g z, act I g (f z) = f (act' I g z)) (x : T' I) :
    (∀ (g : (α : I) → Γ α) (hg : act I g (f x) = f x) (n : ℕ),
      (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) →
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act I g).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
        (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) •
          𝟙 _) ↔
    ∀ (g : (α : I) → Γ α) (hg : act' I g x = x) (n : ℕ),
      (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) →
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act' I g).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
        (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) •
          𝟙 _ := by
  have hfix (g : (α : I) → Γ α) : act I g (f x) = f x ↔ act' I g x = x := by
    rw [hact, hf.injective.eq_iff]
  have key (g : (α : I) → Γ α) (hg : act' I g x = x) (n : ℕ) (c : ℤ) :=
    localHomologyMap_eq_zsmul_id_iff_of_isOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ)) hf x
      (f := (act' I g).toContinuousMap) (F := (act I g).toContinuousMap) (hact g)
      (Homeomorph.preimage_singleton_subset_of_apply_eq hg)
      (Homeomorph.preimage_singleton_subset_of_apply_eq ((hfix g).2 hg)) n c
  exact ⟨fun h g hg n hn ↦ (key g hg n _).1 (h g ((hfix g).2 hg) n hn),
    fun h g hg n hn ↦ (key g ((hfix g).1 hg) n _).2 (h g ((hfix g).1 hg) n hn)⟩

/-- **Local orientability passes back along open embeddings of thickenings.** Let `𝒜` and `𝒜'` be
implicit atlases with the same groups, obstruction spaces and virtual dimension, over possibly
different base spaces, and let `f_I : X'_I → X_I` be open embeddings that commute with the actions
of `Γ_I` and carry regular points of `𝒜'` to regular points of `𝒜` and zeros of the Kuranishi map
of `𝒜'` to zeros of that of `𝒜`. If `𝒜` is locally orientable, so is `𝒜'`. -/
theorem IsLocallyOrientable.of_isOpenEmbedding {𝒜 : ImplicitAtlas Γ E ρ T act X d}
    {𝒜' : ImplicitAtlas Γ E ρ T' act' X' d} (h : 𝒜.IsLocallyOrientable)
    (f : ∀ I, T' I → T I) (hf : ∀ I, IsOpenEmbedding (f I))
    (hact : ∀ I g z, act I g (f I z) = f I (act' I g z))
    (hreg : ∀ I x, x ∈ 𝒜'.regLocus I → f I x ∈ 𝒜.regLocus I)
    (hzero : ∀ I x, x ∈ kuranishiZeroSet 𝒜'.kuranishi ∅ I →
      f I x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I) :
    𝒜'.IsLocallyOrientable :=
  isLocallyOrientable_iff.2 fun I x hx hx₀ ↦
    (forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding ρ d (hf I) (hact I) x).1 <|
      isLocallyOrientable_iff.1 h I _ (hreg I x hx) (hzero I x hx₀)

end ImplicitAtlas

namespace ImplicitAtlasWithBoundary

variable {bd : Set X} {bd' : Set X'}

/-- **The condition of local orientability at a point of the boundary atlas is local.** Let `𝒜`
and `𝒜'` be implicit atlases with boundary with the same groups, obstruction spaces and virtual
dimension, and let `f : X'_I → X_I` be an open embedding that commutes with the actions of `Γ_I`
and satisfies `f⁻¹(∂X_I) = ∂X'_I`. Then, for a point `x` of `∂X'_I`, every element of `Γ_I` fixing
`f x` acts on `Hₙ(∂X_I, ∂X_I ∖ {f x}; ℤ)`, `n = d - 1 + dim E_I`, by the sign of its determinant on
`E_I` exactly when every element of `Γ_I` fixing `x` acts on `Hₙ(∂X'_I, ∂X'_I ∖ {x}; ℤ)` by that
sign. These are the conditions of local orientability of `𝒜.boundaryAtlas` at `f x` and of
`𝒜'.boundaryAtlas` at `x`. -/
theorem forall_localHomologyMap_boundaryAtlas_eq_sign_iff_of_isOpenEmbedding
    (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d)
    (𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X' bd' d) {I : Finset A} {f : T' I → T I}
    (hf : IsOpenEmbedding f) (hact : ∀ g z, act I g (f z) = f (act' I g z))
    (hbd : ∀ x, f x ∈ 𝒜.boundary I ↔ x ∈ 𝒜'.boundary I) (x : 𝒜'.boundary I) :
    (∀ (g : (α : I) → Γ α)
      (hg : 𝒜.boundaryAct I g ⟨f x, (hbd x).2 x.property⟩ = ⟨f x, (hbd x).2 x.property⟩)
      (n : ℕ),
      (n : ℤ) = d - 1 + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) →
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
          (𝒜.boundaryAct I g).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
        (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) •
          𝟙 _) ↔
    ∀ (g : (α : I) → Γ α)
      (hg : 𝒜'.boundaryAct I g x = x) (n : ℕ),
      (n : ℤ) = d - 1 + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) →
      localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ))
          (𝒜'.boundaryAct I g).toContinuousMap
          (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
        (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) •
          𝟙 _ :=
  -- On the boundaries, `f` restricts to an open embedding `∂X'_I → ∂X_I`.
  ImplicitAtlas.forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding ρ (d - 1)
    (T := fun I ↦ 𝒜.boundary I) (T' := fun I ↦ 𝒜'.boundary I)
    (act := 𝒜.boundaryAct) (act' := 𝒜'.boundaryAct)
    (f := fun x ↦ ⟨f x, (hbd x).2 x.property⟩)
    (hf.restrict_of_mem_iff hbd)
    (fun g z ↦ Subtype.ext <| by simp only [coe_boundaryAct_apply, hact]) x

/-- **Local orientability of atlases with boundary passes back along open embeddings of
thickenings.** Let `𝒜` and `𝒜'` be implicit atlases with boundary with the same groups,
obstruction spaces and virtual dimension, over possibly different base spaces, and let
`f_I : X'_I → X_I` be open embeddings that commute with the actions of `Γ_I`, carry regular points
of `𝒜'` to regular points of `𝒜` and zeros of the Kuranishi map of `𝒜'` to zeros of that of `𝒜`,
and satisfy `f_I⁻¹(∂X_I) = ∂X'_I`. If `𝒜` is locally orientable, so is `𝒜'`. -/
theorem IsLocallyOrientable.of_isOpenEmbedding
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
    {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X' bd' d} (h : 𝒜.IsLocallyOrientable)
    (f : ∀ I, T' I → T I) (hf : ∀ I, IsOpenEmbedding (f I))
    (hact : ∀ I g z, act I g (f I z) = f I (act' I g z))
    (hreg : ∀ I x, x ∈ 𝒜'.regLocus I → f I x ∈ 𝒜.regLocus I)
    (hzero : ∀ I x, x ∈ kuranishiZeroSet 𝒜'.kuranishi ∅ I →
      f I x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I)
    (hbd : ∀ I x, f I x ∈ 𝒜.boundary I ↔ x ∈ 𝒜'.boundary I) :
    𝒜'.IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 ⟨fun I x hx hxb hx₀ ↦
    (ImplicitAtlas.forall_localHomologyMap_eq_sign_iff_of_isOpenEmbedding ρ d (hf I) (hact I)
      x).1 <| (isLocallyOrientable_iff.1 h).1 I _ (hreg I x hx) ((hbd I x).not.2 hxb)
        (hzero I x hx₀),
    ImplicitAtlas.isLocallyOrientable_iff.2 fun I x hx hx₀ ↦ ?_⟩
  have hx' : (⟨f I x, (hbd I x).2 x.property⟩ : 𝒜.boundary I) ∈ 𝒜.boundaryAtlas.regLocus I := by
    rw [regLocus_boundaryAtlas] at hx ⊢
    exact hreg I _ hx
  have hx₀' : (⟨f I x, (hbd I x).2 x.property⟩ : 𝒜.boundary I) ∈
      kuranishiZeroSet 𝒜.boundaryAtlas.kuranishi ∅ I := by
    rw [mem_kuranishiZeroSet_boundaryAtlas] at hx₀ ⊢
    exact hzero I _ hx₀
  -- the boundary atlases act through `ImplicitAtlas.restrictAct`, which `boundaryAct` names
  have key := (forall_localHomologyMap_boundaryAtlas_eq_sign_iff_of_isOpenEmbedding 𝒜 𝒜' (hf I)
    (hact I) (hbd I) x).1 (by
      simpa only [boundaryAct_def] using
        ImplicitAtlas.isLocallyOrientable_iff.1 h.boundaryAtlas I _ hx' hx₀')
  simpa only [boundaryAct_def] using key

end ImplicitAtlasWithBoundary

end TauCeti

end
