/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.Shrinking
public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Basic

/-!
# The deformation spaces of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases on the same space `X`
(`TauCeti.ImplicitAtlas.Core.Shrinking`), with open embeddings `ι_I : X'_I → X_I` of the
thickenings. This file compares the deformation spaces of `𝒜'` and `𝒜` (Pardon's deformation
spaces, `TauCeti.ImplicitAtlas.Core.deformationSpace`). For a point `(e, t, x)` of
`D^{𝒜'}_(I,J,B)`, the point `ι_J x` satisfies the same equations `s_α(ι_J x) = t_α e_α`, since
`s_α ∘ ι_J = s'_α`, and for `P = {α | t_α > 0}` its footprint `ψ_PJ(ι_J x) = ι_P(ψ'_PJ(x))` lies in
`X_P^reg`, since `ι_P` carries `X'^reg_P` into `X_P^reg`. So `(e, t, ι_J x)` is a point of
`D^𝒜_(I,J,B)`, and this is the **embedding of deformation spaces**
`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding`.

* **It is an embedding** (`TauCeti.ImplicitAtlas.Core.Shrinking.isEmbedding_deformationEmbedding`),
  since `ι_J` is one.
* **It keeps the coordinates `(e, t)`**
  (`TauCeti.ImplicitAtlas.Core.Shrinking.val_deformationEmbedding_apply`).
* **It is equivariant** for the actions of `Γ_B`
  (`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding_deformationAction`).
* **It is a map of pairs.** Both atlases live on the same `X`, and `ι_∅` lies over its identity, so
  a point lies in the support `Z_K` of a subset `K ⊆ X` for `𝒜'` exactly when its image lies in
  the support of the same `K` for `𝒜`
  (`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding_mem_deformationSupport_iff`).
* **It commutes with the comparison maps** (`TauCeti.ImplicitAtlas.Core.deformationMap`)
  (`TauCeti.ImplicitAtlas.Core.Shrinking.deformationEmbedding_deformationMap`), since
  `ι_J' ∘ ψ'_J'J = ψ_J'J ∘ ι_J`.

Unlike Tau Ceti's restrictions of an atlas, where the footprint maps of both atlases are the same,
the footprint maps of `𝒜'` and `𝒜` agree only through `ι`
(`TauCeti.ImplicitAtlas.Core.ThickeningMap.thickeningMap_footprintMap_mk`).

The definitions and proofs adapt those of Tau Ceti's inclusion of the deformation spaces of a
restricted atlas: `TauCeti.ImplicitAtlas.Core.mem_deformationSpace_of_mem_restrictRegLocus`,
`TauCeti.ImplicitAtlas.Core.deformationInclusion`,
`TauCeti.ImplicitAtlas.Core.isEmbedding_deformationInclusion`,
`TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationAction`,
`TauCeti.ImplicitAtlas.Core.deformationInclusion_mem_deformationSupport_iff` and
`TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationMap`
(`TauCeti.Topology.ImplicitAtlas.DeformationSpace.Restrict`).

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1 (deformation
  spaces) and Section 5.2 [Pardon2016].
-/

public section

open Set Topology

namespace TauCeti.ImplicitAtlas.Core.Shrinking

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type*} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  (S : 𝒜'.Shrinking 𝒜)

/-- A point `(e, t, x)` of a deformation space `D^{𝒜'}_(I,J,B)` of `𝒜'` goes to the point
`(e, t, ι_J x)` of the same deformation space of `𝒜`. -/
theorem mk_thickeningMap_mem_deformationSpace {I J B : Finset A} {hJB : J ⊆ B}
    {p : ((α : B) → E α) × (B → ℝ) × T' J} (hp : p ∈ 𝒜'.deformationSpace I hJB) :
    (p.1, p.2.1, S.thickeningMap J p.2.2) ∈ 𝒜.deformationSpace I hJB := by
  obtain ⟨ht, htI, hs, h, hx, hreg⟩ := Core.mem_deformationSpace.1 hp
  refine Core.mem_deformationSpace.2 ⟨ht, htI, fun α ↦ ?_, h,
    S.thickeningMap_mem_kuranishiZeroSet_iff.2 hx, ?_⟩
  · rw [S.kuranishi_thickeningMap]
    exact hs α
  · have h' := S.regLocus_subset_preimage_regLocus _ hreg
    rwa [mem_preimage, S.thickeningMap_footprintMap_mk] at h'

/-- **The embedding of deformation spaces** `D^{𝒜'}_(I,J,B) → D^𝒜_(I,J,B)` of a shrinking
`ι : 𝒜' → 𝒜`: `(e, t, x) ↦ (e, t, ι_J x)`. -/
def deformationEmbedding (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    C(𝒜'.deformationSpace I hJB, 𝒜.deformationSpace I hJB) where
  toFun p := ⟨_, S.mk_thickeningMap_mem_deformationSpace p.property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtypeVal.fst.prodMk (continuous_subtypeVal.snd.fst.prodMk
      ((S.isOpenEmbedding_thickeningMap J).continuous.comp continuous_subtypeVal.snd.snd))

/-- The embedding of deformation spaces keeps the coordinates `(e, t)` and applies `ι_J` to the
thickening coordinate. -/
@[simp]
theorem val_deformationEmbedding_apply {I J B : Finset A} {hJB : J ⊆ B}
    (p : 𝒜'.deformationSpace I hJB) :
    (S.deformationEmbedding I hJB p).val = (p.val.1, p.val.2.1, S.thickeningMap J p.val.2.2) :=
  (rfl)

variable (𝒜) in
/-- The embedding of deformation spaces of the identity shrinking is the identity. -/
@[simp]
theorem refl_deformationEmbedding (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (refl 𝒜).deformationEmbedding I hJB = ContinuousMap.id _ := by
  ext p : 2
  simp

/-- The embedding of deformation spaces of a composite of shrinkings is the composite of their
embeddings. -/
@[simp]
theorem trans_deformationEmbedding {T'' : Finset A → Type*} [∀ I, TopologicalSpace (T'' I)]
    [∀ I, T2Space (T'' I)] {act'' : ∀ I : Finset A, ((α : I) → Γ α) →* (T'' I ≃ₜ T'' I)}
    {𝒜'' : ImplicitAtlas.Core Γ E ρ T'' act'' X} (S' : 𝒜''.Shrinking 𝒜') (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    (S'.trans S).deformationEmbedding I hJB =
      (S.deformationEmbedding I hJB).comp (S'.deformationEmbedding I hJB) := by
  ext p : 2
  simp
/-- The embedding of deformation spaces is an embedding. -/
theorem isEmbedding_deformationEmbedding (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    IsEmbedding (S.deformationEmbedding I hJB) := by
  refine (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_
  have h : Subtype.val ∘ S.deformationEmbedding I hJB =
      Prod.map id (Prod.map id (S.thickeningMap J)) ∘ Subtype.val := by
    funext p
    exact S.val_deformationEmbedding_apply p
  rw [h]
  exact (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap
    (S.isOpenEmbedding_thickeningMap J).isEmbedding)).comp IsEmbedding.subtypeVal

/-- The embedding of deformation spaces is injective. -/
theorem deformationEmbedding_injective (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Function.Injective (S.deformationEmbedding I hJB) :=
  (S.isEmbedding_deformationEmbedding I hJB).injective

/-- **The embedding of deformation spaces is equivariant** for the actions of `Γ_B`
(`TauCeti.ImplicitAtlas.Core.deformationAction`), since `ι_J` is `Γ_J`-equivariant. -/
theorem deformationEmbedding_deformationAction {I J B : Finset A} {hJB : J ⊆ B}
    (g : (α : B) → Γ α) (p : 𝒜'.deformationSpace I hJB) :
    S.deformationEmbedding I hJB (𝒜'.deformationAction I hJB g p) =
      𝒜.deformationAction I hJB g (S.deformationEmbedding I hJB p) := by
  refine Subtype.ext ?_
  simp only [val_deformationEmbedding_apply, val_deformationAction_apply, S.thickeningMap_act]

/-- **The embedding of deformation spaces is a map of pairs.** The image of a point `p` lies in the
support `Z_K ⊆ D^𝒜_(I,J,B)` of a subset `K ⊆ X` exactly when `p` lies in the support of the same
`K` in `D^{𝒜'}_(I,J,B)`: both ask for `e = 0` and for the same base point to lie in `K`. -/
@[simp]
theorem deformationEmbedding_mem_deformationSupport_iff {I J B : Finset A} {hJB : J ⊆ B}
    {K : Set X} (p : 𝒜'.deformationSpace I hJB) :
    S.deformationEmbedding I hJB p ∈ 𝒜.deformationSupport I hJB K ↔
      p ∈ 𝒜'.deformationSupport I hJB K := by
  simp only [Core.mem_deformationSupport, val_deformationEmbedding_apply]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hx, hK⟩ ↦ ⟨?_, ?_⟩, fun ⟨hx, hK⟩ ↦ ⟨?_, ?_⟩⟩
  · exact S.thickeningMap_mem_kuranishiZeroSet_iff.1 hx
  · rwa [← S.baseHomeomorph_thickeningMap', S.thickeningMap_footprintMap_mk]
  · exact S.thickeningMap_mem_kuranishiZeroSet_iff.2 hx
  · rwa [← S.baseHomeomorph_thickeningMap', S.thickeningMap_footprintMap_mk] at hK

/-- **The embedding of deformation spaces commutes with the comparison maps**
`D_(I,J,B) × E_(B' \ B) → D_(I',J',B')` (`TauCeti.ImplicitAtlas.Core.deformationMap`), since
`ι_J' ∘ ψ'_J'J = ψ_J'J ∘ ι_J`. For `B = B'` these are the interval arrows of the virtual
complexes. -/
theorem deformationEmbedding_deformationMap {I I' J J' B B' : Finset A} (hII' : I ⊆ I')
    (hIJ' : I ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (hBB' : B ⊆ B')
    (p : 𝒜'.deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    S.deformationEmbedding I' (hJ'J.trans (hJB.trans hBB'))
        (𝒜'.deformationMap hII' hIJ' hJ'J hJB hBB' p e') =
      𝒜.deformationMap hII' hIJ' hJ'J hJB hBB' (S.deformationEmbedding I hJB p) e' := by
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_))
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · simp only [val_deformationEmbedding_apply, val_deformationMap_snd_snd,
      S.thickeningMap_footprintMap_mk]

end TauCeti.ImplicitAtlas.Core.Shrinking

end
