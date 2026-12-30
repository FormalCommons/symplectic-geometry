/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel
public import TauCeti.Topology.ImplicitAtlas.Iso

/-!
# Isomorphisms of cell-like stratified atlases

Let `σ` and `σ'` be cell-like stratifications of implicit atlases with boundary `𝒜` and `𝒜'` on
the same space `X`, indexed by the same set `A`, by posets `S` and `S'` with dimensions `dim`,
`dim'` and boundary faces `∂S`, `∂S'` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`,
Pardon, Definition 6.1.6). An isomorphism `σ ≅ σ'`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso`) is an isomorphism `Φ` of the
underlying atlases (`TauCeti.ImplicitAtlas.Core.Iso`) together with an order isomorphism
`e : S ≃o S'` that keeps the dimensions and the boundary faces, such that every
`Φ_I : X_I ≃ₜ X'_I` carries the stratum `s` of `X_I` to the stratum `e s` of `X'_I`. The posets
may differ, so this is more than an isomorphism of atlases, which forgets the stratifications.

Such an isomorphism carries the boundaries `∂X_I` onto `∂X'_I`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.image_boundary`), and the base
stratifications correspond, `σ'.baseStratum = e ∘ σ.baseStratum`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.baseStratum_eq`).

The isomorphisms form a groupoid (`refl`, `symm`, `trans` and their laws), as Tau Ceti's
isomorphisms of atlases do, and they are carried along the relabelling and the transport of
`SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.relabel`,
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.transport`), over the relabelling
and the transport of isomorphisms of atlases (`TauCeti.ImplicitAtlas.Core.Iso.transport`). Tau
Ceti's `TauCeti.ImplicitAtlas.Core.Iso.relabel` is stated for implicit atlases without boundary
only, so the isomorphism of relabelled atlases
underlying `Iso.relabel` is built here with the same pieces, and its proof adapts that of
`TauCeti.ImplicitAtlas.Core.Iso.relabel` to the relabelling of atlases with boundary
(`TauCeti.ImplicitAtlasWithBoundary.relabel`). The groupoid structure follows
`TauCeti.ImplicitAtlas.Core.Iso.refl`, `TauCeti.ImplicitAtlas.Core.Iso.symm` and
`TauCeti.ImplicitAtlas.Core.Iso.trans`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6 and
  §5.2.
-/

public section

open Set Finset

namespace TauCeti

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {Γ' : A → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
  {E' : A → Type*} [∀ α, NormedAddCommGroup (E' α)] [∀ α, NormedSpace ℝ (E' α)]
  [∀ α, FiniteDimensional ℝ (E' α)] {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}

/-! ### Isomorphisms of cell-like stratifications -/

namespace ImplicitAtlasWithBoundary.CellLikeStratification

universe u u' u'' u'''

variable {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type u'} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
  {Γ'' : A → Type*} [∀ α, Group (Γ'' α)] [∀ α, Finite (Γ'' α)]
  {E'' : A → Type*} [∀ α, NormedAddCommGroup (E'' α)] [∀ α, NormedSpace ℝ (E'' α)]
  [∀ α, FiniteDimensional ℝ (E'' α)] {ρ'' : ∀ α, Representation ℝ (Γ'' α) (E'' α)}
  {T'' : Finset A → Type u''} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ'' α) →* (T'' I ≃ₜ T'' I)}
  {Γ''' : A → Type*} [∀ α, Group (Γ''' α)] [∀ α, Finite (Γ''' α)]
  {E''' : A → Type*} [∀ α, NormedAddCommGroup (E''' α)] [∀ α, NormedSpace ℝ (E''' α)]
  [∀ α, FiniteDimensional ℝ (E''' α)] {ρ''' : ∀ α, Representation ℝ (Γ''' α) (E''' α)}
  {T''' : Finset A → Type u'''} [∀ I, TopologicalSpace (T''' I)] [∀ I, T2Space (T''' I)]
  {act''' : ∀ I : Finset A, ((α : I) → Γ''' α) →* (T''' I ≃ₜ T''' I)}
  {bd bd' bd'' bd''' : Set X} {d d' d'' d''' : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ' E' ρ' T' act' X bd' d'}
  {𝒜'' : ImplicitAtlasWithBoundary Γ'' E'' ρ'' T'' act'' X bd'' d''}
  {𝒜''' : ImplicitAtlasWithBoundary Γ''' E''' ρ''' T''' act''' X bd''' d'''}
  {S S' S'' : Type*} [Preorder S] [Preorder S'] [Preorder S'']
  {dim : S → ℤ} {dim' : S' → ℤ} {dim'' : S'' → ℤ}
  {bdS : LowerSet S} {bdS' : LowerSet S'} {bdS'' : LowerSet S''}

/-- An **isomorphism of cell-like stratified atlases** `σ ≅ σ'`, the atlases being on the same
space `X` and indexed by the same set `A`: an isomorphism `Φ` of the underlying atlases and an
order isomorphism `e : S ≃o S'` of the posets that keeps the dimensions, `dim' ∘ e = dim`, and the
boundary faces, `e⁻¹(∂S') = ∂S`, such that `σ'_I ∘ Φ_I = e ∘ σ_I` on every thickening `X_I`. -/
structure Iso (σ : 𝒜.CellLikeStratification S dim bdS)
    (σ' : 𝒜'.CellLikeStratification S' dim' bdS') where
  /-- The isomorphism of the underlying atlases. -/
  toIso : 𝒜.toCore.Iso 𝒜'.toCore
  /-- The order isomorphism `e : S ≃o S'` of the posets of strata. -/
  orderIso : S ≃o S'
  /-- `e` keeps the dimensions: `dim' ∘ e = dim`. -/
  dim_orderIso (s : S) : dim' (orderIso s) = dim s
  /-- `e` keeps the boundary faces: `e⁻¹(∂S') = ∂S`. -/
  preimage_orderIso_bdS : orderIso ⁻¹' (bdS' : Set S') = bdS
  /-- `σ'_I ∘ Φ_I = e ∘ σ_I`. -/
  stratum_thickeningHomeomorph (I : Finset A) (x : T I) :
    σ'.stratum I (toIso.thickeningHomeomorph I x) = orderIso (σ.stratum I x)

namespace Iso

attribute [simp] stratum_thickeningHomeomorph

variable {σ : 𝒜.CellLikeStratification S dim bdS} {σ' : 𝒜'.CellLikeStratification S' dim' bdS'}
  {σ'' : 𝒜''.CellLikeStratification S'' dim'' bdS''}

@[ext]
theorem ext {Φ Ψ : σ.Iso σ'} (h : Φ.toIso = Ψ.toIso) (h' : Φ.orderIso = Ψ.orderIso) : Φ = Ψ := by
  cases Φ
  cases Ψ
  cases h
  cases h'
  rfl

/-- `e` carries the boundary faces onto the boundary faces: `e s ∈ ∂S' ↔ s ∈ ∂S`. -/
@[simp]
theorem orderIso_mem_bdS_iff (Φ : σ.Iso σ') {s : S} : Φ.orderIso s ∈ bdS' ↔ s ∈ bdS := by
  rw [← SetLike.mem_coe, ← Set.mem_preimage, Φ.preimage_orderIso_bdS, SetLike.mem_coe]

/-- `Φ_I` carries the boundary `∂X_I` onto `∂X'_I`: `Φ_I x ∈ ∂X'_I ↔ x ∈ ∂X_I`. -/
@[simp]
theorem thickeningHomeomorph_mem_boundary_iff (Φ : σ.Iso σ') {I : Finset A} {x : T I} :
    Φ.toIso.thickeningHomeomorph I x ∈ 𝒜'.boundary I ↔ x ∈ 𝒜.boundary I := by
  rw [σ'.mem_boundary_iff, σ.mem_boundary_iff, Φ.stratum_thickeningHomeomorph,
    Φ.orderIso_mem_bdS_iff]

/-- `Φ_I` carries the boundary `∂X_I` onto `∂X'_I`. -/
theorem image_boundary (Φ : σ.Iso σ') (I : Finset A) :
    Φ.toIso.thickeningHomeomorph I '' 𝒜.boundary I = 𝒜'.boundary I := by
  rw [(Φ.toIso.thickeningHomeomorph I).image_eq_preimage_symm]
  ext x'
  rw [Set.mem_preimage, ← Φ.thickeningHomeomorph_mem_boundary_iff, Homeomorph.apply_symm_apply]

/-- The base stratifications correspond: `σ'.baseStratum = e ∘ σ.baseStratum`. -/
theorem baseStratum_eq (Φ : σ.Iso σ') (y : X) :
    σ'.baseStratum y = Φ.orderIso (σ.baseStratum y) := by
  have hy : 𝒜'.baseHomeomorph.symm y =
      Φ.toIso.thickeningHomeomorph ∅ (𝒜.baseHomeomorph.symm y) := by
    rw [Homeomorph.symm_apply_eq, Φ.toIso.baseHomeomorph_thickeningHomeomorph,
      Homeomorph.apply_symm_apply]
  rw [baseStratum_apply, baseStratum_apply, hy, Φ.stratum_thickeningHomeomorph]

variable (σ) in
/-- The identity isomorphism of a cell-like stratified atlas. -/
def refl : σ.Iso σ where
  toIso := ImplicitAtlas.Core.Iso.refl 𝒜.toCore
  orderIso := OrderIso.refl S
  dim_orderIso s := by rw [OrderIso.refl_apply]
  preimage_orderIso_bdS := by rw [OrderIso.coe_refl, preimage_id]
  stratum_thickeningHomeomorph I x := by
    rw [ImplicitAtlas.Core.Iso.refl_thickeningHomeomorph, Homeomorph.refl_apply,
      OrderIso.refl_apply, id_eq]

variable (σ) in
@[simp]
theorem refl_toIso : (refl σ).toIso = ImplicitAtlas.Core.Iso.refl 𝒜.toCore :=
  (rfl)

variable (σ) in
@[simp]
theorem refl_orderIso : (refl σ).orderIso = OrderIso.refl S :=
  (rfl)

/-- The inverse of an isomorphism of cell-like stratified atlases. -/
def symm (Φ : σ.Iso σ') : σ'.Iso σ where
  toIso := Φ.toIso.symm
  orderIso := Φ.orderIso.symm
  dim_orderIso s' := by
    rw [← Φ.dim_orderIso, OrderIso.apply_symm_apply]
  preimage_orderIso_bdS := by
    rw [← Φ.preimage_orderIso_bdS, OrderIso.symm_preimage_preimage]
  stratum_thickeningHomeomorph I x' := Φ.orderIso.injective <| by
    rw [OrderIso.apply_symm_apply, ← Φ.stratum_thickeningHomeomorph,
      ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph, Homeomorph.apply_symm_apply]

@[simp]
theorem symm_toIso (Φ : σ.Iso σ') : Φ.symm.toIso = Φ.toIso.symm :=
  (rfl)

@[simp]
theorem symm_orderIso (Φ : σ.Iso σ') : Φ.symm.orderIso = Φ.orderIso.symm :=
  (rfl)

/-- The composite of two isomorphisms of cell-like stratified atlases. -/
def trans (Φ : σ.Iso σ') (Ψ : σ'.Iso σ'') : σ.Iso σ'' where
  toIso := Φ.toIso.trans Ψ.toIso
  orderIso := Φ.orderIso.trans Ψ.orderIso
  dim_orderIso s := by
    rw [OrderIso.trans_apply, Ψ.dim_orderIso, Φ.dim_orderIso]
  preimage_orderIso_bdS := by
    rw [OrderIso.coe_trans, preimage_comp, Ψ.preimage_orderIso_bdS, Φ.preimage_orderIso_bdS]
  stratum_thickeningHomeomorph I x := by
    rw [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
      Ψ.stratum_thickeningHomeomorph, Φ.stratum_thickeningHomeomorph, OrderIso.trans_apply]

@[simp]
theorem trans_toIso (Φ : σ.Iso σ') (Ψ : σ'.Iso σ'') :
    (Φ.trans Ψ).toIso = Φ.toIso.trans Ψ.toIso :=
  (rfl)

@[simp]
theorem trans_orderIso (Φ : σ.Iso σ') (Ψ : σ'.Iso σ'') :
    (Φ.trans Ψ).orderIso = Φ.orderIso.trans Ψ.orderIso :=
  (rfl)

@[simp]
theorem symm_symm (Φ : σ.Iso σ') : Φ.symm.symm = Φ := by
  ext1 <;> simp

variable (σ) in
@[simp]
theorem refl_symm : (refl σ).symm = refl σ := by
  ext1 <;> simp

@[simp]
theorem refl_trans (Φ : σ.Iso σ') : (refl σ).trans Φ = Φ := by
  ext1 <;> simp

@[simp]
theorem trans_refl (Φ : σ.Iso σ') : Φ.trans (refl σ') = Φ := by
  ext1 <;> simp

theorem trans_assoc {S''' : Type*} [Preorder S'''] {dim''' : S''' → ℤ} {bdS''' : LowerSet S'''}
    {σ''' : 𝒜'''.CellLikeStratification S''' dim''' bdS'''} (Φ : σ.Iso σ') (Ψ : σ'.Iso σ'')
    (Χ : σ''.Iso σ''') :
    (Φ.trans Ψ).trans Χ = Φ.trans (Ψ.trans Χ) := by
  ext1 <;> simp [ImplicitAtlas.Core.Iso.trans_assoc, OrderIso.trans_assoc]

@[simp]
theorem self_trans_symm (Φ : σ.Iso σ') : Φ.trans Φ.symm = refl σ := by
  ext1 <;> simp

@[simp]
theorem symm_trans_self (Φ : σ.Iso σ') : Φ.symm.trans Φ = refl σ' := by
  ext1 <;> simp

/-! ### Relabelling and transport -/

section Relabel

variable {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- An isomorphism `σ ≅ σ'` induces an isomorphism of the relabellings along `f`. Its isomorphism
of relabelled atlases takes the group, obstruction and thickening identifications of `Φ` at `f α`
and `f I`, as Tau Ceti's `TauCeti.ImplicitAtlas.Core.Iso.relabel` does for implicit atlases
without boundary, and its order isomorphism of the posets is that of `Φ`. -/
noncomputable def relabel (Φ : σ.Iso σ') :
    (σ.relabel f hf).Iso (σ'.relabel f (Φ.toIso.iUnion_footprint_eq_univ hf)) where
  toIso :=
    { groupEquiv α := Φ.toIso.groupEquiv (f α)
      obstructionEquiv α := Φ.toIso.obstructionEquiv (f α)
      obstructionEquiv_rep α := Φ.toIso.obstructionEquiv_rep (f α)
      thickeningHomeomorph I := Φ.toIso.thickeningHomeomorph (I.map f)
      thickeningHomeomorph_act I g x := by
        simp only [ImplicitAtlas.relabelAct_apply]
        rw [Φ.toIso.thickeningHomeomorph_act]
        congr 2
        ext ⟨b, hb⟩
        obtain ⟨a, ha, rfl⟩ := mem_map.1 hb
        -- `⟨f a, hb⟩` is `⟨f a, mem_map_of_mem f ha⟩`, by proof irrelevance.
        exact congrArg (Φ.toIso.groupEquiv (f a))
          (MulEquiv.piFinsetMap_apply_mk Γ f I g ⟨a, ha⟩) |>.trans
          (MulEquiv.piFinsetMap_apply_mk Γ' f I
            (fun α ↦ Φ.toIso.groupEquiv (f α) (g α)) ⟨a, ha⟩).symm
      -- `∅.map f` is `∅` by definition, so `Φ_(∅.map f)` is `Φ_∅`.
      baseHomeomorph_thickeningHomeomorph x := by
        rw [baseHomeomorph_relabel, baseHomeomorph_relabel]
        exact Φ.toIso.baseHomeomorph_thickeningHomeomorph x
      kuranishi_thickeningHomeomorph I α x := by
        rw [kuranishi_relabel, kuranishi_relabel, ImplicitAtlas.relabelKuranishi_apply,
          ImplicitAtlas.relabelKuranishi_apply]
        exact Φ.toIso.kuranishi_thickeningHomeomorph (I.map f)
          ⟨f α, mem_map_of_mem f α.property⟩ x
      thickeningHomeomorph_mem_regLocus_iff I x := by
        rw [regLocus_relabel, regLocus_relabel]
        exact Φ.toIso.thickeningHomeomorph_mem_regLocus_iff (I.map f) x
      footprintMap_thickeningHomeomorph I J h x hx := by
        rw [footprintMap_relabel, footprintMap_relabel]
        exact Φ.toIso.footprintMap_thickeningHomeomorph (map_subset_map.2 h)
          ⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf I J ▸ x.property⟩
          (𝒜'.kuranishiZeroSet_relabel f _ I J ▸ hx) }
  orderIso := Φ.orderIso
  dim_orderIso := Φ.dim_orderIso
  preimage_orderIso_bdS := Φ.preimage_orderIso_bdS
  stratum_thickeningHomeomorph I x := by
    rw [stratum_relabel, stratum_relabel]
    exact Φ.stratum_thickeningHomeomorph (I.map f) x

@[simp]
theorem relabel_toIso_groupEquiv (Φ : σ.Iso σ') (α : A') :
    (Φ.relabel f hf).toIso.groupEquiv α = Φ.toIso.groupEquiv (f α) :=
  (rfl)

@[simp]
theorem relabel_toIso_obstructionEquiv (Φ : σ.Iso σ') (α : A') :
    (Φ.relabel f hf).toIso.obstructionEquiv α = Φ.toIso.obstructionEquiv (f α) :=
  (rfl)

@[simp]
theorem relabel_toIso_thickeningHomeomorph (Φ : σ.Iso σ') (I : Finset A') :
    (Φ.relabel f hf).toIso.thickeningHomeomorph I = Φ.toIso.thickeningHomeomorph (I.map f) :=
  (rfl)

@[simp]
theorem relabel_orderIso (Φ : σ.Iso σ') : (Φ.relabel f hf).orderIso = Φ.orderIso :=
  (rfl)

end Relabel

section Transport

variable {X' : Type*} [TopologicalSpace X'] (e : X ≃ₜ X') {bdY bdY' : Set X'}
  (hbd : bd = e ⁻¹' bdY) (hbd' : bd' = e ⁻¹' bdY')

/-- An isomorphism `σ ≅ σ'` is an isomorphism of the transports along `e : X ≃ₜ X'`, with the
transported isomorphism of atlases `TauCeti.ImplicitAtlas.Core.Iso.transport` and the same order
isomorphism of the posets. -/
def transport (Φ : σ.Iso σ') : (σ.transport e hbd).Iso (σ'.transport e hbd') where
  toIso := Φ.toIso.transport e
  orderIso := Φ.orderIso
  dim_orderIso := Φ.dim_orderIso
  preimage_orderIso_bdS := Φ.preimage_orderIso_bdS
  stratum_thickeningHomeomorph I x := by
    rw [stratum_transport, stratum_transport, ImplicitAtlas.Core.Iso.transport_thickeningHomeomorph]
    exact Φ.stratum_thickeningHomeomorph I x

@[simp]
theorem transport_toIso (Φ : σ.Iso σ') :
    (Φ.transport e hbd hbd').toIso = Φ.toIso.transport e :=
  (rfl)

@[simp]
theorem transport_orderIso (Φ : σ.Iso σ') : (Φ.transport e hbd hbd').orderIso = Φ.orderIso :=
  (rfl)

end Transport

end Iso

end ImplicitAtlasWithBoundary.CellLikeStratification

end TauCeti

end
