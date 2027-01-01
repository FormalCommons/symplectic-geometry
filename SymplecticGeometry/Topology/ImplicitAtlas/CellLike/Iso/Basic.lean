/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel.Basic
public import TauCeti.Topology.ImplicitAtlas.Iso
import SymplecticGeometry.Logic.Equiv.Basic
import SymplecticGeometry.Topology.Homeomorph.Cast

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
`SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Relabel.Basic`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.relabel`,
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.transport`), over the relabelling
and the transport of isomorphisms of atlases (`TauCeti.ImplicitAtlas.Core.Iso.relabelCore`,
`TauCeti.ImplicitAtlas.Core.Iso.transport`). The groupoid structure follows
`TauCeti.ImplicitAtlas.Core.Iso.refl`, `TauCeti.ImplicitAtlas.Core.Iso.symm` and
`TauCeti.ImplicitAtlas.Core.Iso.trans`. Over the same poset, dimensions and boundary faces, an
isomorphism of atlases whose pieces keep the strata is an isomorphism with the identity of `S` as
order isomorphism (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.ofToIso`); the
isomorphisms below whose order isomorphism is the identity are built this way. Equal
stratifications, and the transports of one stratification along equal homeomorphisms, are
isomorphic by the identity
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.ofEq`,
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.transportCongr`).

At equal finite sets of indices `I = I'`, which need not be equal by definition, the strata maps
agree along the identification of the thickenings by `Homeomorph.cast`
(`Homeomorph.apply_cast`), as isomorphisms built from such casts need.

Relabelling along the identity gives back `σ`, and relabelling along `f` and then along `g` gives
the relabelling along `g.trans f`, up to isomorphism
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabelReflIso`,
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabelRelabelIso`). Their isomorphisms
of cores are `TauCeti.ImplicitAtlas.Core.relabelReflIso` and
`TauCeti.ImplicitAtlas.Core.relabelRelabelIso`, and their order isomorphism is the identity of `S`.
Relabellings along equal embeddings are isomorphic
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabelCongrIso`, over
`TauCeti.ImplicitAtlas.Core.relabelCongrIso`), and so are the relabellings along the two sides of a
commuting square of embeddings, `g.trans f = g'.trans f'`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabelRelabelCongrIso`).

An isomorphism relates stratifications indexed by the same set, so a stratification `τ` indexed by
`A'` is compared with `σ`, indexed by `A`, along an equivalence `e : A' ≃ A`: relabelling `σ` along
`e` and back along `e.symm` gives `σ` up to isomorphism
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabelRelabelSymmIso`, over
`TauCeti.ImplicitAtlas.Core.relabelRelabelSymmIso`, with the identity of `S`), so an isomorphism
`τ ≅ σ.relabel e` gives one `τ.relabel e.symm ≅ σ`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.relabelSymm`). In particular, for a
commuting square `g.trans f = e.trans f'` whose side `e` is an equivalence, relabelling `σ` along
`f`, then `g`, then back along `e.symm` gives the relabelling along `f'`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabelRelabelRelabelSymmIso`).
These identifications are compatible with isomorphisms: for `Φ : σ.transport φ ≅ τ.relabel i`
and embeddings of index sets that are equivalences and commute with `i`, the isomorphism of the
relabellings induced by `Φ`, relabelled back along the equivalences, is `Φ` up to `Iso.relabelSymm`
of `relabelCongrIso` on both sides
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.relabelSymm_square`).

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

/-- `σ_I ∘ Φ_I⁻¹ = e⁻¹ ∘ σ'_I`. -/
@[simp]
theorem stratum_thickeningHomeomorph_symm (Φ : σ.Iso σ') (I : Finset A) (x' : T' I) :
    σ.stratum I ((Φ.toIso.thickeningHomeomorph I).symm x') = Φ.orderIso.symm (σ'.stratum I x') := by
  simpa using Equiv.symm_apply_comm_of_apply_comm (Φ.toIso.thickeningHomeomorph I).toEquiv
    Φ.orderIso.toEquiv (Φ.stratum_thickeningHomeomorph I) x'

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

section OfToIso

variable {τ : 𝒜'.CellLikeStratification S dim bdS}

/-- An isomorphism `Φ` of the underlying atlases that keeps the strata, `τ_I ∘ Φ_I = σ_I` on every
thickening `X_I`, is an isomorphism `σ ≅ τ` of cell-like stratified atlases over the same poset,
dimensions and boundary faces, whose order isomorphism is the identity of `S`. -/
def ofToIso (Φ : 𝒜.toCore.Iso 𝒜'.toCore)
    (h : ∀ I x, τ.stratum I (Φ.thickeningHomeomorph I x) = σ.stratum I x) : σ.Iso τ where
  toIso := Φ
  orderIso := OrderIso.refl S
  dim_orderIso s := by rw [OrderIso.refl_apply]
  preimage_orderIso_bdS := by rw [OrderIso.coe_refl, preimage_id]
  stratum_thickeningHomeomorph I x := by rw [OrderIso.refl_apply, h]

@[simp]
theorem ofToIso_toIso (Φ : 𝒜.toCore.Iso 𝒜'.toCore)
    (h : ∀ I x, τ.stratum I (Φ.thickeningHomeomorph I x) = σ.stratum I x) :
    (ofToIso Φ h).toIso = Φ :=
  (rfl)

@[simp]
theorem ofToIso_orderIso (Φ : 𝒜.toCore.Iso 𝒜'.toCore)
    (h : ∀ I x, τ.stratum I (Φ.thickeningHomeomorph I x) = σ.stratum I x) :
    (ofToIso Φ h).orderIso = OrderIso.refl S :=
  (rfl)

end OfToIso

variable (σ) in
/-- The identity isomorphism of a cell-like stratified atlas. -/
def refl : σ.Iso σ :=
  ofToIso (ImplicitAtlas.Core.Iso.refl 𝒜.toCore) fun I x => by
    rw [ImplicitAtlas.Core.Iso.refl_thickeningHomeomorph, Homeomorph.refl_apply, id_eq]

variable (σ) in
@[simp]
theorem refl_toIso : (refl σ).toIso = ImplicitAtlas.Core.Iso.refl 𝒜.toCore :=
  ofToIso_toIso ..

variable (σ) in
@[simp]
theorem refl_orderIso : (refl σ).orderIso = OrderIso.refl S :=
  ofToIso_orderIso ..

/-- The inverse of an isomorphism of cell-like stratified atlases. -/
def symm (Φ : σ.Iso σ') : σ'.Iso σ where
  toIso := Φ.toIso.symm
  orderIso := Φ.orderIso.symm
  dim_orderIso s' := by
    rw [← Φ.dim_orderIso, OrderIso.apply_symm_apply]
  preimage_orderIso_bdS := by
    rw [← Φ.preimage_orderIso_bdS, OrderIso.symm_preimage_preimage]
  stratum_thickeningHomeomorph I x' := by
    rw [ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph]
    exact Φ.stratum_thickeningHomeomorph_symm I x'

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

/-- Equal cell-like stratifications are isomorphic, by the identity: the isomorphism `refl σ`
carried along `h : σ = τ`. -/
def ofEq {τ : 𝒜.CellLikeStratification S dim bdS} (h : σ = τ) : σ.Iso τ :=
  ofToIso (ImplicitAtlas.Core.Iso.refl 𝒜.toCore) fun I x => by
    rw [ImplicitAtlas.Core.Iso.refl_thickeningHomeomorph, Homeomorph.refl_apply, id_eq, h]

@[simp]
theorem ofEq_rfl : ofEq (rfl : σ = σ) = refl σ :=
  (rfl)

@[simp]
theorem ofEq_orderIso {τ : 𝒜.CellLikeStratification S dim bdS} (h : σ = τ) :
    (ofEq h).orderIso = OrderIso.refl S :=
  ofToIso_orderIso ..

@[simp]
theorem ofEq_toIso {τ : 𝒜.CellLikeStratification S dim bdS} (h : σ = τ) :
    (ofEq h).toIso = ImplicitAtlas.Core.Iso.refl 𝒜.toCore :=
  ofToIso_toIso ..


/-! ### Relabelling and transport -/

section Relabel

variable {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- An isomorphism `σ ≅ σ'` induces an isomorphism of the relabellings along `f`, with the
isomorphism of relabelled atlases `TauCeti.ImplicitAtlas.Core.Iso.relabelCore` and the same order
isomorphism of the posets. -/
noncomputable def relabel (Φ : σ.Iso σ') :
    (σ.relabel f hf).Iso (σ'.relabel f (Φ.toIso.iUnion_footprint_eq_univ hf)) where
  toIso := Φ.toIso.relabelCore f hf
  orderIso := Φ.orderIso
  dim_orderIso := Φ.dim_orderIso
  preimage_orderIso_bdS := Φ.preimage_orderIso_bdS
  stratum_thickeningHomeomorph I x := by
    rw [stratum_relabel, stratum_relabel, ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
    exact Φ.stratum_thickeningHomeomorph (I.map f) x

@[simp]
theorem relabel_toIso (Φ : σ.Iso σ') : (Φ.relabel f hf).toIso = Φ.toIso.relabelCore f hf :=
  (rfl)

@[simp]
theorem relabel_orderIso (Φ : σ.Iso σ') : (Φ.relabel f hf).orderIso = Φ.orderIso :=
  (rfl)

/-- Equal isomorphisms `Φ = Ψ` have equal relabellings. The type of `Φ.relabel f hf` depends on `Φ`
through a proof that the footprints of the target cover `X`, so `simp` does not rewrite `Φ` inside
it by itself; this congruence lemma lets it do so, as the two types agree by proof irrelevance. -/
@[congr]
theorem relabel_congr {Φ Ψ : σ.Iso σ'} (h : Φ = Ψ) : Φ.relabel f hf = Ψ.relabel f hf := by
  subst h
  rfl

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

variable (σ) in
/-- Transports of `σ` along equal homeomorphisms are isomorphic, by the identity: the isomorphism
`refl` once `e'` is replaced by `e`. -/
def transportCongr {e' : X ≃ₜ X'} (he : e = e') (hbd'' : bd = e' ⁻¹' bdY) :
    (σ.transport e hbd).Iso (σ.transport e' hbd'') :=
  ofToIso (by subst he; exact ImplicitAtlas.Core.Iso.refl _) fun I x => by
    subst he
    rw [ImplicitAtlas.Core.Iso.refl_thickeningHomeomorph, Homeomorph.refl_apply, id_eq,
      stratum_transport]

@[simp]
theorem transportCongr_orderIso {e' : X ≃ₜ X'} (he : e = e') (hbd'' : bd = e' ⁻¹' bdY) :
    (transportCongr σ e hbd he hbd'').orderIso = OrderIso.refl S :=
  ofToIso_orderIso ..

@[simp]
theorem transportCongr_thickeningHomeomorph {e' : X ≃ₜ X'} (he : e = e')
    (hbd'' : bd = e' ⁻¹' bdY) (I : Finset A) :
    (transportCongr σ e hbd he hbd'').toIso.thickeningHomeomorph I = Homeomorph.refl (T I) := by
  subst he
  exact ImplicitAtlas.Core.Iso.refl_thickeningHomeomorph _ I

end Transport

end Iso

section RelabelReflTrans

variable (σ : 𝒜.CellLikeStratification S dim bdS)

/-- **Relabelling along the identity** gives back `σ` up to isomorphism: the isomorphism of cores
`TauCeti.ImplicitAtlas.Core.relabelReflIso`, which identifies `X_(I.map (.refl A))` with `X_I`
by `Homeomorph.cast`, and the identity of `S`. -/
noncomputable def relabelReflIso :
    (σ.relabel (Function.Embedding.refl A)
      (by simpa only [map_refl] using 𝒜.iUnion_footprint)).Iso σ :=
  .ofToIso 𝒜.toCore.relabelReflIso fun I x => by
    rw [ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph, Homeomorph.apply_cast T σ.stratum,
      stratum_relabel]

@[simp]
theorem relabelReflIso_toIso :
    σ.relabelReflIso.toIso = 𝒜.toCore.relabelReflIso :=
  Iso.ofToIso_toIso ..

@[simp]
theorem relabelReflIso_orderIso :
    σ.relabelReflIso.orderIso = OrderIso.refl S :=
  Iso.ofToIso_orderIso ..

variable {A' A'' : Type*} [DecidableEq A'] [DecidableEq A''] (f : A' ↪ A) (g : A'' ↪ A')
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
  (hg : ⋃ I : Finset A'', (𝒜.relabel f hf).footprint (I.map g) = univ)

/-- **Relabellings compose** up to isomorphism: relabelling `σ` along `f` and then along `g` gives
the relabelling along `g.trans f`, through the isomorphism of cores
`TauCeti.ImplicitAtlas.Core.relabelRelabelIso`, which identifies `X_((I.map g).map f)` with
`X_(I.map (g.trans f))` by `Homeomorph.cast`, and the identity of `S`. -/
noncomputable def relabelRelabelIso :
    ((σ.relabel f hf).relabel g hg).Iso (σ.relabel (g.trans f) (by
      simpa only [toCore_relabel, ImplicitAtlas.Core.footprint_relabel, map_map] using hg)) :=
  .ofToIso (𝒜.toCore.relabelRelabelIso f g hf hg) fun I x => by
    rw [ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph f 𝒜.toCore g hf hg I,
      stratum_relabel, Homeomorph.apply_cast T σ.stratum,
      stratum_relabel, stratum_relabel]

@[simp]
theorem relabelRelabelIso_toIso :
    (σ.relabelRelabelIso f g hf hg).toIso = 𝒜.toCore.relabelRelabelIso f g hf hg :=
  Iso.ofToIso_toIso ..

@[simp]
theorem relabelRelabelIso_orderIso :
    (σ.relabelRelabelIso f g hf hg).orderIso = OrderIso.refl S :=
  Iso.ofToIso_orderIso ..

variable {f} in
/-- **Relabellings along equal embeddings** are isomorphic: for `f = f'`, through the isomorphism
of cores `TauCeti.ImplicitAtlas.Core.relabelCongrIso`, which identifies `X_(I.map f)` with
`X_(I.map f')` by `Homeomorph.cast`, and the identity of `S`. -/
noncomputable def relabelCongrIso {f' : A' ↪ A} (h : f = f')
    (hf' : ⋃ I : Finset A', 𝒜.footprint (I.map f') = univ) :
    (σ.relabel f hf).Iso (σ.relabel f' hf') :=
  .ofToIso (𝒜.toCore.relabelCongrIso hf h hf') fun I x => by
    rw [ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph, stratum_relabel,
      Homeomorph.apply_cast T σ.stratum, stratum_relabel]

variable {f} in
@[simp]
theorem relabelCongrIso_toIso {f' : A' ↪ A} (h : f = f')
    (hf' : ⋃ I : Finset A', 𝒜.footprint (I.map f') = univ) :
    (σ.relabelCongrIso hf h hf').toIso = 𝒜.toCore.relabelCongrIso hf h hf' :=
  Iso.ofToIso_toIso ..

variable {f} in
@[simp]
theorem relabelCongrIso_orderIso {f' : A' ↪ A} (h : f = f')
    (hf' : ⋃ I : Finset A', 𝒜.footprint (I.map f') = univ) :
    (σ.relabelCongrIso hf h hf').orderIso = OrderIso.refl S :=
  Iso.ofToIso_orderIso ..

variable {A''' : Type*} [DecidableEq A'''] {f g} {f' : A''' ↪ A} {g' : A'' ↪ A'''}
  (hf' : ⋃ I : Finset A''', 𝒜.footprint (I.map f') = univ)
  (hg' : ⋃ I : Finset A'', (𝒜.relabel f' hf').footprint (I.map g') = univ)

/-- **Relabellings along the two sides of a commuting square** of embeddings,
`g.trans f = g'.trans f'`, are isomorphic: relabelling `σ` along `f` and then `g`, and along `f'`
and then `g'`, both give the relabelling along the common composite (`relabelRelabelIso`,
`relabelCongrIso`). Its order isomorphism is the identity of `S`. -/
noncomputable def relabelRelabelCongrIso (h : g.trans f = g'.trans f') :
    ((σ.relabel f hf).relabel g hg).Iso ((σ.relabel f' hf').relabel g' hg') :=
  (σ.relabelRelabelIso f g hf hg).trans <|
    (σ.relabelCongrIso _ h _).trans (σ.relabelRelabelIso f' g' hf' hg').symm

@[simp]
theorem relabelRelabelCongrIso_toIso (h : g.trans f = g'.trans f') :
    (σ.relabelRelabelCongrIso hf hg hf' hg' h).toIso =
      (𝒜.toCore.relabelRelabelIso f g hf hg).trans
        ((𝒜.toCore.relabelCongrIso _ h _).trans
          (𝒜.toCore.relabelRelabelIso f' g' hf' hg').symm) :=
  (rfl)

@[simp]
theorem relabelRelabelCongrIso_orderIso (h : g.trans f = g'.trans f') :
    (σ.relabelRelabelCongrIso hf hg hf' hg' h).orderIso = OrderIso.refl S := by
  rw [relabelRelabelCongrIso, Iso.trans_orderIso, Iso.trans_orderIso, Iso.symm_orderIso,
    relabelRelabelIso_orderIso, relabelCongrIso_orderIso, relabelRelabelIso_orderIso,
    OrderIso.symm_refl, OrderIso.refl_trans, OrderIso.refl_trans]

end RelabelReflTrans

/-! ### Relabelling along an equivalence of index types -/

section RelabelEquiv

variable (σ : 𝒜.CellLikeStratification S dim bdS) {A' : Type*} [DecidableEq A'] (e : A' ≃ A)

/-- **Relabelling along an equivalence and back** gives back `σ` up to isomorphism: for
`e : A' ≃ A`, relabelling `σ` along `e` and then along `e.symm` gives a stratification indexed by
`A` again, isomorphic to `σ` through the isomorphism of cores
`TauCeti.ImplicitAtlas.Core.relabelRelabelSymmIso`, which identifies `X_((I.map e.symm).map e)`
with `X_I` by `Homeomorph.cast`, and the identity of `S`. -/
noncomputable def relabelRelabelSymmIso :
    ((σ.relabel e.toEmbedding (𝒜.toCore.iUnion_footprint_map_of_surjective _ e.surjective)).relabel
      e.symm.toEmbedding
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective)).Iso σ :=
  (σ.relabelRelabelIso _ _ _ _).trans <|
    (σ.relabelCongrIso _ (Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding e) _).trans
      σ.relabelReflIso

@[simp]
theorem relabelRelabelSymmIso_toIso :
    (σ.relabelRelabelSymmIso e).toIso = 𝒜.toCore.relabelRelabelSymmIso e := by
  rw [relabelRelabelSymmIso, Iso.trans_toIso, Iso.trans_toIso, relabelRelabelIso_toIso,
    relabelCongrIso_toIso, relabelReflIso_toIso, ImplicitAtlas.Core.relabelRelabelSymmIso_def]

@[simp]
theorem relabelRelabelSymmIso_orderIso :
    (σ.relabelRelabelSymmIso e).orderIso = OrderIso.refl S := by
  rw [relabelRelabelSymmIso, Iso.trans_orderIso, Iso.trans_orderIso, relabelRelabelIso_orderIso,
    relabelCongrIso_orderIso, relabelReflIso_orderIso, OrderIso.refl_trans, OrderIso.refl_trans]

variable {σ} {T₀ : Finset A' → Type*} [∀ I, TopologicalSpace (T₀ I)] [∀ I, T2Space (T₀ I)]
  {Γ₀ : A' → Type*} [∀ α, Group (Γ₀ α)] [∀ α, Finite (Γ₀ α)]
  {E₀ : A' → Type*} [∀ α, NormedAddCommGroup (E₀ α)] [∀ α, NormedSpace ℝ (E₀ α)]
  [∀ α, FiniteDimensional ℝ (E₀ α)] {ρ₀ : ∀ α, Representation ℝ (Γ₀ α) (E₀ α)}
  {act₀ : ∀ I : Finset A', ((α : I) → Γ₀ α) →* (T₀ I ≃ₜ T₀ I)} {bd₀ : Set X} {d₀ : ℤ}
  {ℬ : ImplicitAtlasWithBoundary Γ₀ E₀ ρ₀ T₀ act₀ X bd₀ d₀} {S₀ : Type*} [Preorder S₀]
  {dim₀ : S₀ → ℤ} {bdS₀ : LowerSet S₀} {τ : ℬ.CellLikeStratification S₀ dim₀ bdS₀}

/-- An isomorphism `τ ≅ σ.relabel e` from a stratification `τ` indexed by `A'` to the
relabelling of `σ` along `e : A' ≃ A` gives an isomorphism `τ.relabel e.symm ≅ σ` of
stratifications indexed by `A`: the relabelling of `Φ` along `e.symm` (`Iso.relabel`), followed
by `relabelRelabelSymmIso`. Its order isomorphism is that of `Φ`. -/
noncomputable def Iso.relabelSymm
    {h : ⋃ I : Finset A', 𝒜.footprint (I.map e.toEmbedding) = univ}
    (Φ : τ.Iso (σ.relabel e.toEmbedding h)) :
    (τ.relabel e.symm.toEmbedding
      (ℬ.toCore.iUnion_footprint_map_of_surjective _ e.symm.surjective)).Iso σ :=
  (Φ.relabel _ _).trans (σ.relabelRelabelSymmIso e)

@[simp]
theorem Iso.relabelSymm_toIso {h : ⋃ I : Finset A', 𝒜.footprint (I.map e.toEmbedding) = univ}
    (Φ : τ.Iso (σ.relabel e.toEmbedding h)) :
    (Φ.relabelSymm e).toIso =
      (Φ.toIso.relabelCore e.symm.toEmbedding
        (ℬ.toCore.iUnion_footprint_map_of_surjective _ e.symm.surjective)).trans
        (𝒜.toCore.relabelRelabelSymmIso e) := by
  rw [relabelSymm, trans_toIso, relabel_toIso, relabelRelabelSymmIso_toIso]

@[simp]
theorem Iso.relabelSymm_orderIso {h : ⋃ I : Finset A', 𝒜.footprint (I.map e.toEmbedding) = univ}
    (Φ : τ.Iso (σ.relabel e.toEmbedding h)) :
    (Φ.relabelSymm e).orderIso = Φ.orderIso := by
  rw [relabelSymm, trans_orderIso, relabel_orderIso, relabelRelabelSymmIso_orderIso,
    OrderIso.trans_refl]

variable (σ) {A'' A''' : Type*} [DecidableEq A''] [DecidableEq A'''] {f : A' ↪ A} {g : A'' ↪ A'}
  {f' : A''' ↪ A} {e' : A'' ≃ A'''}
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
  (hg : ⋃ I : Finset A'', (𝒜.relabel f hf).footprint (I.map g) = univ)
  (hf' : ⋃ I : Finset A''', 𝒜.footprint (I.map f') = univ)

/-- **Relabellings along the two sides of a commuting square** `g.trans f = e'.trans f'`, one of
whose sides is an equivalence `e' : A'' ≃ A'''`: relabelling `σ` along `f` and then along `g`,
and then back along `e'.symm`, gives the relabelling of `σ` along `f'`, up to isomorphism. It is
`Iso.relabelSymm` of `relabelRelabelCongrIso` against the relabelling along `f'` and then
`e'`. Its order isomorphism is the identity of `S`. -/
noncomputable def relabelRelabelRelabelSymmIso (h : g.trans f = e'.toEmbedding.trans f') :
    (((σ.relabel f hf).relabel g hg).relabel e'.symm.toEmbedding
      (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e'.symm.surjective)).Iso
      (σ.relabel f' hf') :=
  Iso.relabelSymm e' <| σ.relabelRelabelCongrIso hf hg hf'
    (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e'.surjective) h

@[simp]
theorem relabelRelabelRelabelSymmIso_toIso (h : g.trans f = e'.toEmbedding.trans f') :
    (σ.relabelRelabelRelabelSymmIso hf hg hf' h).toIso =
      (ImplicitAtlas.Core.Iso.relabelCore e'.symm.toEmbedding
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e'.symm.surjective)
          (σ.relabelRelabelCongrIso hf hg hf'
            (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e'.surjective)
            h).toIso).trans
        ((𝒜.relabel f' hf').toCore.relabelRelabelSymmIso e') := by
  rw [relabelRelabelRelabelSymmIso, Iso.relabelSymm_toIso]

@[simp]
theorem relabelRelabelRelabelSymmIso_orderIso (h : g.trans f = e'.toEmbedding.trans f') :
    (σ.relabelRelabelRelabelSymmIso hf hg hf' h).orderIso = OrderIso.refl S := by
  rw [relabelRelabelRelabelSymmIso, Iso.relabelSymm_orderIso, relabelRelabelCongrIso_orderIso]

end RelabelEquiv

section RelabelEquivSquare

variable {S₂ : Type*} [Preorder S₂] {dim₂ : S₂ → ℤ} {bdS₂ : LowerSet S₂}
  {A₂ : Type*} [DecidableEq A₂] {Y : Type*} [TopologicalSpace Y]
  {Γ₂ : A₂ → Type*} [∀ α, Group (Γ₂ α)] [∀ α, Finite (Γ₂ α)]
  {E₂ : A₂ → Type*} [∀ α, NormedAddCommGroup (E₂ α)] [∀ α, NormedSpace ℝ (E₂ α)]
  [∀ α, FiniteDimensional ℝ (E₂ α)] {ρ₂ : ∀ α, Representation ℝ (Γ₂ α) (E₂ α)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((α : I) → Γ₂ α) →* (T₂ I ≃ₜ T₂ I)} {bdY : Set Y} {d₂ : ℤ}
  {ℬ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ Y bdY d₂}
  {σ : 𝒜.CellLikeStratification S dim bdS} {τ : ℬ.CellLikeStratification S₂ dim₂ bdS₂}
  {φ : X ≃ₜ Y} {hbd : bd = φ ⁻¹' bdY} {i : A ↪ A₂}
  {hi : ⋃ I : Finset A, ℬ.footprint (I.map i) = univ}
  {A' A₂' : Type*} [DecidableEq A'] [DecidableEq A₂']
  {A'' A₂'' A''' A₂''' : Type*} [DecidableEq A''] [DecidableEq A₂''] [DecidableEq A''']
  [DecidableEq A₂''']

/-- **A square of relabellings along equivalences.** Let `Φ : σ.transport φ ≅ τ.relabel i`, and
let `f : A' ↪ A` and `f₂ : A₂' ↪ A₂` be embeddings of index sets that are equivalences `e` and
`e₂`, with `i'.trans f₂ = f.trans i`. The isomorphism `(σ.relabel f).transport φ ≅
(τ.relabel f₂).relabel i'` induced by `Φ`, relabelled back along `e.symm` and composed with
`relabelRelabelCongrIso` and with the relabelling along `i` of `Iso.relabelSymm` of
`relabelCongrIso` at `τ`, is the transport of `Iso.relabelSymm` of `relabelCongrIso` at `σ`,
followed by `Φ`. -/
theorem Iso.relabelSymm_square (Φ : (σ.transport φ hbd).Iso (τ.relabel i hi)) (e : A' ≃ A)
    (e₂ : A₂' ≃ A₂) (i' : A' ↪ A₂') (f : A' ↪ A) (f₂ : A₂' ↪ A₂) (hf : f = e.toEmbedding)
    (hf₂ : f₂ = e₂.toEmbedding) (hsq : i'.trans f₂ = f.trans i)
    (hsq' : e.symm.toEmbedding.trans i' = i.trans e₂.symm.toEmbedding)
    (h₁ : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
    (h₂ : ⋃ I : Finset A₂', ℬ.footprint (I.map f₂) = univ)
    (h₃ : ⋃ I : Finset A', ((𝒜.transport φ hbd)).footprint (I.map f) = univ)
    (h₄ : ⋃ I : Finset A', (ℬ.relabel i hi).footprint (I.map f) = univ)
    (h₅ : ⋃ I : Finset A', (ℬ.relabel f₂ h₂).footprint (I.map i') = univ)
    (h₆ : ⋃ I : Finset A', 𝒜.footprint (I.map e.toEmbedding) = univ)
    (h₇ : ⋃ I : Finset A₂', ℬ.footprint (I.map e₂.toEmbedding) = univ)
    (h₈ : ⋃ I : Finset A, (𝒜.relabel f h₁).footprint (I.map e.symm.toEmbedding) = univ)
    (h₉ : ⋃ I : Finset A₂, (ℬ.relabel f₂ h₂).footprint (I.map e₂.symm.toEmbedding) = univ)
    (h₁₀ : ⋃ I : Finset A, ((ℬ.relabel f₂ h₂).relabel e₂.symm.toEmbedding h₉).footprint
      (I.map i) = univ)
    (h₁₁ : ⋃ I : Finset A, (((𝒜.relabel f h₁).transport φ hbd)).footprint
      (I.map e.symm.toEmbedding) = univ) :
    (Iso.ofEq (transport_relabel (σ.relabel f h₁) e.symm.toEmbedding h₈ φ hbd)).trans
      ((((Iso.ofEq (transport_relabel σ f h₁ φ hbd)).trans
          ((Φ.relabel f h₃).trans (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm))).relabel
          e.symm.toEmbedding h₁₁).trans
        (((τ.relabel f₂ h₂).relabelRelabelCongrIso h₅ _ h₉ h₁₀ hsq').trans
          ((Iso.relabelSymm e₂ (τ.relabelCongrIso h₂ hf₂ h₇)).relabel i h₁₀))) =
    ((Iso.relabelSymm e (σ.relabelCongrIso h₁ hf h₆)).transport φ hbd hbd).trans Φ := by
  subst hf hf₂
  ext1
  · refine (Iso.trans_toIso _ _).trans ?_
    refine (congrArg (ImplicitAtlas.Core.Iso.trans · _) (Iso.ofEq_toIso _)).trans ?_
    refine (ImplicitAtlas.Core.Iso.refl_trans _).trans ?_
    refine (Iso.trans_toIso _ _).trans ?_
    refine (congrArg (ImplicitAtlas.Core.Iso.trans · _) (Iso.relabel_toIso _ _ _)).trans ?_
    refine (congrArg (fun X => ImplicitAtlas.Core.Iso.trans
      (ImplicitAtlas.Core.Iso.relabelCore _ _ X) _) (Iso.trans_toIso _ _)).trans ?_
    refine (congrArg (fun X => ImplicitAtlas.Core.Iso.trans
      (ImplicitAtlas.Core.Iso.relabelCore _ _ (ImplicitAtlas.Core.Iso.trans X _)) _)
      (Iso.ofEq_toIso _)).trans ?_
    refine (congrArg (fun X => ImplicitAtlas.Core.Iso.trans
      (ImplicitAtlas.Core.Iso.relabelCore _ _ X) _) (ImplicitAtlas.Core.Iso.refl_trans _)).trans ?_
    simp only [Iso.trans_toIso, Iso.relabel_toIso, relabelRelabelCongrIso_toIso,
      Iso.relabelSymm_toIso, relabelCongrIso_toIso, Iso.transport_toIso,
      ImplicitAtlas.Core.Iso.relabelCore_trans]
    ext α g
    · erw [ImplicitAtlas.Core.Iso.trans_groupEquiv (Ψ := Φ.toIso)]
      simp only [ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_groupEquiv, Iso.trans_toIso, Iso.relabel_toIso,
        relabelRelabelCongrIso_toIso, MulEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_groupEquiv,
        ImplicitAtlas.Core.relabelCongrIso_groupEquiv, ImplicitAtlas.Core.relabelReflIso_groupEquiv,
        ImplicitAtlas.Core.Iso.symm_groupEquiv, ImplicitAtlas.Core.Iso.transport_groupEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_groupEquiv]
      have key : ∀ {a b : A} (_ : a = b) (x : Γ a) (y : Γ b), x ≍ y →
          Φ.toIso.groupEquiv a x ≍ Φ.toIso.groupEquiv b y := by
        rintro a b rfl x y ⟨⟩
        rfl
      have H1 : ∀ {ι : Type _} {M : ι → Type _} [∀ i, Mul (M i)] {a b : ι} (hab : a = b) (y : M a),
          ((MulEquiv.refl (M a)).trans ((MulEquiv.cast hab).trans (MulEquiv.refl (M b)))) y ≍
            y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      have H2 : ∀ {ι : Type _} {M : ι → Type _} [∀ i, Mul (M i)] {a b : ι} (hab : a = b) (y : M b),
          ((MulEquiv.refl (M b)).trans ((MulEquiv.cast hab).trans (MulEquiv.refl (M b))).symm) y ≍
            y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      have H0 : ∀ {ι : Type _} {M : ι → Type _} [∀ i, Mul (M i)] {a b : ι} (hab : a = b) (y : M a),
          MulEquiv.cast hab y ≍ y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      have H1Γ : ∀ {a b : A} (hab : a = b) (y : Γ a),
          ((MulEquiv.refl (Γ a)).trans ((MulEquiv.cast hab).trans (MulEquiv.refl (Γ b)))) y ≍
            y := by
        intros _ _ hab _
        subst hab
        simp
      apply eq_of_heq
      refine (H1 _ _).trans ((cast_heq _ _).trans ((H2 (DFunLike.congr_fun hsq _) _).trans ?_))
      refine key (by simp) _ _ ((H0 rfl g).symm.trans ?_)
      apply HEq.symm
      exact H1Γ (congrArg (fun g : A ↪ A ↦ g α)
        (Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding e)) _
    · erw [ImplicitAtlas.Core.Iso.trans_obstructionEquiv (Ψ := Φ.toIso)]
      simp only [ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_obstructionEquiv, Iso.trans_toIso, Iso.relabel_toIso,
        relabelRelabelCongrIso_toIso, LinearEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelCongrIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelReflIso_obstructionEquiv,
        ImplicitAtlas.Core.Iso.symm_obstructionEquiv,
        ImplicitAtlas.Core.Iso.transport_obstructionEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv]
      have key : ∀ {a b : A} (_ : a = b) (x : E a) (y : E b), x ≍ y →
          Φ.toIso.obstructionEquiv a x ≍ Φ.toIso.obstructionEquiv b y := by
        rintro a b rfl x y ⟨⟩
        rfl
      have L1₂ : ∀ {a b : A₂} (hab : a = b) (y : E₂ a), (LinearEquiv.refl ℝ (E₂ a) ≪≫ₗ
          (LinearEquiv.cast hab ≪≫ₗ LinearEquiv.refl ℝ (E₂ b))) y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      have L2₂ : ∀ {a b : A₂} (hab : a = b) (y : E₂ a), (LinearEquiv.refl ℝ (E₂ a) ≪≫ₗ
          (LinearEquiv.cast hab ≪≫ₗ (LinearEquiv.refl ℝ (E₂ b)).symm)) y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      have LC₂ : ∀ {a b : A₂} (hab : a = b) (y : E₂ a), LinearEquiv.cast (R := ℝ) hab y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      have L1 : ∀ {a b : A} (hab : a = b) (y : E a), (LinearEquiv.refl ℝ (E a) ≪≫ₗ
          (LinearEquiv.cast hab ≪≫ₗ LinearEquiv.refl ℝ (E b))) y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      have LC : ∀ {a b : A} (hab : a = b) (y : E a), LinearEquiv.cast (R := ℝ) hab y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      apply eq_of_heq
      refine (L1₂ _ _).trans ((LC₂ _ _).trans
        ((L2₂ (congrArg e₂.toEmbedding (DFunLike.congr_fun hsq' α)) _).trans
        ((L2₂ (DFunLike.congr_fun hsq.symm _) _).trans ?_)))
      refine key (by simp) _ _ ((LC rfl g).symm.trans ?_)
      apply HEq.symm
      exact L1 (congrArg (fun g : A ↪ A ↦ g α)
        (Function.Embedding.equiv_symm_toEmbedding_trans_toEmbedding e)) _
    · erw [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph (Ψ := Φ.toIso)]
      simp only [ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Iso.trans_toIso, Iso.relabel_toIso,
        relabelRelabelCongrIso_toIso, Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.transport_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      have key : ∀ {a b : Finset A} (_ : a = b) (x : T a) (y : T b), x ≍ y →
          Φ.toIso.thickeningHomeomorph a x ≍ Φ.toIso.thickeningHomeomorph b y := by
        rintro a b rfl x y ⟨⟩
        rfl
      have C₂ : ∀ {a b : Finset A₂} (hab : a = b) (y : T₂ a), Homeomorph.cast T₂ hab y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      have S₂ : ∀ {a b : Finset A₂} (hab : a = b) (y : T₂ b),
          (Homeomorph.cast T₂ hab).symm y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      have C₂' : ∀ {a b : Finset A₂'} (hab : a = b) (y : T₂ (a.map e₂.toEmbedding)),
          Homeomorph.cast (fun I ↦ T₂ (I.map e₂.toEmbedding)) hab y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      have S₂' : ∀ {a b : Finset A₂'} (hab : a = b) (y : T₂ (b.map e₂.toEmbedding)),
          (Homeomorph.cast (fun I ↦ T₂ (I.map e₂.toEmbedding)) hab).symm y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      have C : ∀ {a b : Finset A} (hab : a = b) (y : T a), Homeomorph.cast T hab y ≍ y := by
        intros _ _ hab _
        subst hab
        simp
      apply eq_of_heq
      repeat (first | refine (C₂ _ _).trans ?_ | refine (S₂ _ _).trans ?_ |
        refine (C₂' _ _).trans ?_ | refine (S₂' _ _).trans ?_)
      refine key (e.finset_map_map_symm α) _ _ ?_
      apply HEq.symm
      repeat refine (C _ _).trans ?_
      rfl
  · refine (Iso.trans_orderIso _ _).trans ?_
    refine (congrArg (OrderIso.trans · _) (Iso.ofEq_orderIso _)).trans ?_
    refine (OrderIso.refl_trans _).trans ?_
    refine (Iso.trans_orderIso _ _).trans ?_
    refine (congrArg (OrderIso.trans · _) (Iso.relabel_orderIso _ _ _)).trans ?_
    refine (congrArg (OrderIso.trans · _) (Iso.trans_orderIso _ _)).trans ?_
    refine (congrArg (fun X ↦ OrderIso.trans (OrderIso.trans X _) _) (Iso.ofEq_orderIso _)).trans ?_
    simp only [Iso.trans_orderIso, Iso.relabel_orderIso, relabelRelabelCongrIso_orderIso,
      Iso.relabelSymm_orderIso, relabelCongrIso_orderIso, Iso.transport_orderIso,
      OrderIso.refl_trans, OrderIso.trans_refl]

/-- Composing with `ofEq h` on the left does not change the isomorphism of atlases. -/
@[simp]
theorem Iso.ofEq_trans_toIso {S' : Type*} [Preorder S'] {dim' : S' → ℤ} {bdS' : LowerSet S'}
    {σ τ : 𝒜.CellLikeStratification S dim bdS} {σ' : 𝒜'.CellLikeStratification S' dim' bdS'}
    (h : σ = τ) (Ψ : τ.Iso σ') : ((Iso.ofEq h).trans Ψ).toIso = Ψ.toIso := by
  subst h
  simp

/-- Composing with `ofEq h` on the left does not change the order isomorphism. -/
@[simp]
theorem Iso.ofEq_trans_orderIso {S' : Type*} [Preorder S'] {dim' : S' → ℤ} {bdS' : LowerSet S'}
    {σ τ : 𝒜.CellLikeStratification S dim bdS} {σ' : 𝒜'.CellLikeStratification S' dim' bdS'}
    (h : σ = τ) (Ψ : τ.Iso σ') : ((Iso.ofEq h).trans Ψ).orderIso = Ψ.orderIso := by
  subst h
  simp

/-- **A square of two relabellings.** Let `Φ : σ.transport φ ≅ τ.relabel i`, let
`f : A' ↪ A`, `f₂ : A₂' ↪ A₂` and `i'` commute with `i`, let `g : A'' ↪ A'`, `g₂ : A₂'' ↪ A₂'`
and `i''` commute with `i'`, and let `F : A''' ↪ A`, `F₂ : A₂''' ↪ A₂` and `I` commute with
`i`, with equivalences `e : A'' ≃ A'''` and `e₂ : A₂'' ≃ A₂'''` such that `g.trans f = e.trans F`,
`g₂.trans f₂ = e₂.trans F₂` and `e.symm.trans i'' = I.trans e₂.symm`. The isomorphism induced
by `Φ` along `f` and then along `g` (as a double restriction builds its face isomorphisms),
relabelled back along `e.symm` and composed with `relabelRelabelCongrIso` and with the relabelling
along `I` of `relabelRelabelRelabelSymmIso` at `τ`, is the transport of
`relabelRelabelRelabelSymmIso` at `σ`, followed by the isomorphism induced by `Φ` along `F`. -/
theorem Iso.relabelRelabelSymm_square (Φ : (σ.transport φ hbd).Iso (τ.relabel i hi))
    (f : A' ↪ A) (f₂ : A₂' ↪ A₂) (i' : A' ↪ A₂') (hsq : i'.trans f₂ = f.trans i)
    (g : A'' ↪ A') (g₂ : A₂'' ↪ A₂') (i'' : A'' ↪ A₂'') (hsq₂ : i''.trans g₂ = g.trans i')
    (F : A''' ↪ A) (F₂ : A₂''' ↪ A₂) (I : A''' ↪ A₂''') (hsq₃ : I.trans F₂ = F.trans i)
    (e : A'' ≃ A''') (e₂ : A₂'' ≃ A₂''') (hr : g.trans f = e.toEmbedding.trans F)
    (hr₂ : g₂.trans f₂ = e₂.toEmbedding.trans F₂)
    (hsq' : e.symm.toEmbedding.trans i'' = I.trans e₂.symm.toEmbedding)
    (h₁ : ⋃ J : Finset A', 𝒜.footprint (J.map f) = univ)
    (h₂ : ⋃ J : Finset A₂', ℬ.footprint (J.map f₂) = univ)
    (h₃ : ⋃ J : Finset A', (𝒜.transport φ hbd).footprint (J.map f) = univ)
    (h₄ : ⋃ J : Finset A', (ℬ.relabel i hi).footprint (J.map f) = univ)
    (h₅ : ⋃ J : Finset A', (ℬ.relabel f₂ h₂).footprint (J.map i') = univ)
    (hg : ⋃ J : Finset A'', (𝒜.relabel f h₁).footprint (J.map g) = univ)
    (hg₂ : ⋃ J : Finset A₂'', (ℬ.relabel f₂ h₂).footprint (J.map g₂) = univ)
    (hF : ⋃ J : Finset A''', 𝒜.footprint (J.map F) = univ)
    (hF₂ : ⋃ J : Finset A₂''', ℬ.footprint (J.map F₂) = univ)
    (h₆ : ⋃ J : Finset A'', ((𝒜.relabel f h₁).transport φ hbd).footprint (J.map g) = univ)
    (h₇ : ⋃ J : Finset A'', ((ℬ.relabel f₂ h₂).relabel i' h₅).footprint (J.map g) = univ)
    (h₈ : ⋃ J : Finset A'', ((ℬ.relabel f₂ h₂).relabel g₂ hg₂).footprint (J.map i'') = univ)
    (h₉ : ⋃ J : Finset A''', (((ℬ.relabel f₂ h₂).relabel g₂ hg₂).relabel e₂.symm.toEmbedding
      (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e₂.symm.surjective)).footprint
        (J.map I) = univ)
    (h₁₀ : ⋃ J : Finset A''', (𝒜.transport φ hbd).footprint (J.map F) = univ)
    (h₁₁ : ⋃ J : Finset A''', (ℬ.relabel i hi).footprint (J.map F) = univ)
    (h₁₂ : ⋃ J : Finset A''', (ℬ.relabel F₂ hF₂).footprint (J.map I) = univ) :
    (Iso.ofEq (transport_relabel ((σ.relabel f h₁).relabel g hg) e.symm.toEmbedding
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective) φ hbd)).trans
      (((((Iso.ofEq (transport_relabel (σ.relabel f h₁) g hg φ hbd)).trans
          (((((Iso.ofEq (transport_relabel σ f h₁ φ hbd)).trans
            ((Φ.relabel f h₃).trans (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm)))).relabel
              g h₆).trans
            ((τ.relabel f₂ h₂).relabelRelabelCongrIso h₅ h₇ hg₂ h₈ hsq₂.symm)))).relabel
          e.symm.toEmbedding
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective)).trans
        ((((τ.relabel f₂ h₂).relabel g₂ hg₂).relabelRelabelCongrIso h₈
            (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective)
            (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e₂.symm.surjective)
            h₉ hsq').trans
          ((τ.relabelRelabelRelabelSymmIso h₂ hg₂ hF₂ hr₂).relabel I h₉))) =
    ((σ.relabelRelabelRelabelSymmIso h₁ hg hF hr).transport φ hbd hbd).trans
      ((Iso.ofEq (transport_relabel σ F hF φ hbd)).trans
        ((Φ.relabel F h₁₀).trans (τ.relabelRelabelCongrIso hi h₁₁ hF₂ h₁₂ hsq₃.symm))) := by
  ext1
  · refine (Iso.ofEq_trans_toIso _ _).trans ?_
    refine Eq.trans ?_ (congrArg (ImplicitAtlas.Core.Iso.trans _ ·)
      (Iso.ofEq_trans_toIso _ _)).symm
    repeat (first | rw [Iso.trans_toIso] | rw [Iso.relabel_toIso] |
      rw [relabelRelabelCongrIso_toIso] | rw [relabelRelabelRelabelSymmIso_toIso] |
      rw [Iso.transport_toIso] | rw [ImplicitAtlas.Core.Iso.relabelCore_trans])
    refine (congrArg (fun Z =>
      ImplicitAtlas.Core.Iso.trans (ImplicitAtlas.Core.Iso.relabelCore _ _ Z) _)
      (Iso.ofEq_trans_toIso _ _)).trans ?_
    repeat (first | rw [Iso.trans_toIso] | rw [Iso.relabel_toIso] |
      rw [relabelRelabelCongrIso_toIso])
    refine (congrArg (fun Z => ImplicitAtlas.Core.Iso.trans (ImplicitAtlas.Core.Iso.relabelCore _ _
      (ImplicitAtlas.Core.Iso.trans (ImplicitAtlas.Core.Iso.relabelCore _ _ Z) _)) _)
      (Iso.ofEq_trans_toIso _ _)).trans ?_
    repeat (first | rw [Iso.trans_toIso] | rw [Iso.relabel_toIso] |
      rw [relabelRelabelCongrIso_toIso])
    ext α x
    · erw [ImplicitAtlas.Core.Iso.trans_groupEquiv, ImplicitAtlas.Core.Iso.relabelCore_groupEquiv]
      simp only [ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_groupEquiv,
        MulEquiv.trans_apply, ImplicitAtlas.Core.relabelRelabelIso_groupEquiv,
        ImplicitAtlas.Core.relabelCongrIso_groupEquiv,
        ImplicitAtlas.Core.relabelReflIso_groupEquiv, ImplicitAtlas.Core.Iso.symm_groupEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_groupEquiv]
      erw [ImplicitAtlas.Core.Iso.relabelCore_groupEquiv]
      erw [ImplicitAtlas.Core.Iso.trans_groupEquiv]
      erw [ImplicitAtlas.Core.Iso.relabelCore_groupEquiv]
      simp only [ImplicitAtlas.Core.Iso.trans_groupEquiv, MulEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_groupEquiv,
        ImplicitAtlas.Core.relabelCongrIso_groupEquiv, ImplicitAtlas.Core.Iso.symm_groupEquiv]
      erw [ImplicitAtlas.Core.Iso.trans_groupEquiv]
      simp only [ImplicitAtlas.Core.Iso.trans_groupEquiv, MulEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_groupEquiv,
        ImplicitAtlas.Core.relabelCongrIso_groupEquiv,
        ImplicitAtlas.Core.relabelReflIso_groupEquiv, ImplicitAtlas.Core.Iso.symm_groupEquiv,
        ImplicitAtlas.Core.Iso.transport_groupEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_groupEquiv]
      have key : ∀ {a b : A} (_ : a = b) (x : Γ a) (y : Γ b), x ≍ y →
          Φ.toIso.groupEquiv a x ≍ Φ.toIso.groupEquiv b y := by
        rintro a b rfl x y ⟨⟩
        rfl
      have H1 : ∀ {ι : Type _} {M : ι → Type _} [∀ i, Mul (M i)] {a b : ι} (hab : a = b) (y : M a),
          ((MulEquiv.refl (M a)).trans ((MulEquiv.cast hab).trans (MulEquiv.refl (M b)))) y ≍
            y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      have H2 : ∀ {ι : Type _} {M : ι → Type _} [∀ i, Mul (M i)] {a b : ι} (hab : a = b) (y : M b),
          ((MulEquiv.refl (M b)).trans ((MulEquiv.cast hab).trans (MulEquiv.refl (M b))).symm) y ≍
            y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      have H1Γ : ∀ {ι : Type _} {M : ι → Type _} [∀ i, Mul (M i)] {a b : ι} (hab : a = b) (y : M a),
          ((MulEquiv.refl (M a)).trans ((MulEquiv.cast hab).trans (MulEquiv.refl (M b)))) y ≍
            y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      have H2Γ : ∀ {ι : Type _} {M : ι → Type _} [∀ i, Mul (M i)] {a b : ι} (hab : a = b) (y : M b),
          ((MulEquiv.refl (M b)).trans ((MulEquiv.cast hab).trans (MulEquiv.refl (M b))).symm) y ≍
            y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      apply eq_of_heq
      apply HEq.trans (H1 _ _)
      repeat apply HEq.trans (H2 _ _)
      refine HEq.trans ?_ (H2 (DFunLike.congr_fun hsq₃ α) _).symm
      refine key (by simpa using DFunLike.congr_fun hr (e.symm α)) _ _ ?_
      apply HEq.symm
      refine HEq.trans (H1Γ (by simp) _) ?_
      exact H2Γ (DFunLike.congr_fun hr (e.symm α)).symm _
      all_goals first
        | exact DFunLike.congr_fun hsq _
        | exact congrArg f₂ (DFunLike.congr_fun hsq₂ _)
        | exact congrArg (fun a => f₂ (g₂ a)) (DFunLike.congr_fun hsq' α).symm
        | exact (DFunLike.congr_fun hr₂ _).symm
        | simp
    · erw [ImplicitAtlas.Core.Iso.trans_obstructionEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv]
      simp only [ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelCongrIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelReflIso_obstructionEquiv,
        ImplicitAtlas.Core.Iso.symm_obstructionEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv]
      erw [ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv]
      erw [ImplicitAtlas.Core.Iso.trans_obstructionEquiv]
      erw [ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv]
      simp only [ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelCongrIso_obstructionEquiv,
        ImplicitAtlas.Core.Iso.symm_obstructionEquiv]
      erw [ImplicitAtlas.Core.Iso.trans_obstructionEquiv]
      simp only [ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelCongrIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelReflIso_obstructionEquiv,
        ImplicitAtlas.Core.Iso.symm_obstructionEquiv,
        ImplicitAtlas.Core.Iso.transport_obstructionEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv]
      have key : ∀ {a b : A} (_ : a = b) (x : E a) (y : E b), x ≍ y →
          Φ.toIso.obstructionEquiv a x ≍ Φ.toIso.obstructionEquiv b y := by
        rintro a b rfl x y ⟨⟩
        rfl
      have L1 : ∀ {ι : Type _} {M : ι → Type _} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℝ (M i)]
          {a b : ι} (hab : a = b) (y : M a),
          (LinearEquiv.refl ℝ (M a) ≪≫ₗ (LinearEquiv.cast hab ≪≫ₗ LinearEquiv.refl ℝ (M b))) y ≍
            y := by
        intros _ _ _ _ _ _ hab _
        subst hab
        simp
      have L2 : ∀ {ι : Type _} {M : ι → Type _} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℝ (M i)]
          {a b : ι} (hab : a = b) (y : M a),
          (LinearEquiv.refl ℝ (M a) ≪≫ₗ
            (LinearEquiv.cast hab ≪≫ₗ (LinearEquiv.refl ℝ (M b)).symm)) y ≍
            y := by
        intros _ _ _ _ _ _ hab _
        subst hab
        simp
      have L1E : ∀ {ι : Type _} {M : ι → Type _} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℝ (M i)]
          {a b : ι} (hab : a = b) (y : M a),
          (LinearEquiv.refl ℝ (M a) ≪≫ₗ (LinearEquiv.cast hab ≪≫ₗ LinearEquiv.refl ℝ (M b))) y ≍
            y := by
        intros _ _ _ _ _ _ hab _
        subst hab
        simp
      have L2E : ∀ {ι : Type _} {M : ι → Type _} [∀ i, AddCommMonoid (M i)] [∀ i, Module ℝ (M i)]
          {a b : ι} (hab : a = b) (y : M a),
          (LinearEquiv.refl ℝ (M a) ≪≫ₗ
            (LinearEquiv.cast hab ≪≫ₗ (LinearEquiv.refl ℝ (M b)).symm)) y ≍
            y := by
        intros _ _ _ _ _ _ hab _
        subst hab
        simp
      apply eq_of_heq
      apply HEq.trans (L1 _ _)
      repeat apply HEq.trans (L2 _ _)
      refine HEq.trans ?_ (L2 (DFunLike.congr_fun hsq₃ α).symm _).symm
      refine key (by simpa using DFunLike.congr_fun hr (e.symm α)) _ _ ?_
      apply HEq.symm
      refine HEq.trans (L1E (by simp) _) ?_
      exact L2E (DFunLike.congr_fun hr (e.symm α)) _
      all_goals first
        | exact congrArg f₂ (DFunLike.congr_fun hsq₂ _).symm
        | exact congrArg (fun a => f₂ (g₂ a)) (DFunLike.congr_fun hsq' α)
        | simp
    · erw [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      simp only [ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      erw [ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      erw [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph]
      erw [ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      simp only [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph]
      erw [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph]
      simp only [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.transport_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      have key : ∀ {a b : Finset A} (_ : a = b) (x : T a) (y : T b), x ≍ y →
          Φ.toIso.thickeningHomeomorph a x ≍ Φ.toIso.thickeningHomeomorph b y := by
        rintro a b rfl x y ⟨⟩
        rfl
      have C₂ : ∀ {ι : Type _} (M : ι → Type _) [∀ i, TopologicalSpace (M i)] {a b : ι}
          (hab : a = b) (y : M a), Homeomorph.cast M hab y ≍ y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      have S₂ : ∀ {ι : Type _} (M : ι → Type _) [∀ i, TopologicalSpace (M i)] {a b : ι}
          (hab : a = b) (y : M b), (Homeomorph.cast M hab).symm y ≍ y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      have C₁ : ∀ {ι : Type _} (M : ι → Type _) [∀ i, TopologicalSpace (M i)] {a b : ι}
          (hab : a = b) (y : M a), Homeomorph.cast M hab y ≍ y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      have S₁ : ∀ {ι : Type _} (M : ι → Type _) [∀ i, TopologicalSpace (M i)] {a b : ι}
          (hab : a = b) (y : M b), (Homeomorph.cast M hab).symm y ≍ y := by
        intros _ _ _ _ _ hab _
        subst hab
        simp
      apply eq_of_heq
      repeat (first | apply HEq.trans (C₂ _ _ _) | apply HEq.trans (S₂ _ _ _))
      apply HEq.symm
      repeat apply HEq.trans (S₂ _ _ _)
      refine key ?_ _ _ ?_
      swap
      repeat (first | apply HEq.trans (C₁ _ _ _) | apply HEq.trans (S₁ _ _ _))
      rfl
      all_goals try simp only [Finset.map_map]
      all_goals congr 1
      all_goals first | rw [hr] | rw [hsq] | rw [hsq₂] | rw [hsq'] | rw [hr₂] |
        (ext a; simpa using (DFunLike.congr_fun hr (e.symm a)).symm)
  · refine (Iso.ofEq_trans_orderIso _ _).trans ?_
    refine Eq.trans ?_ (congrArg (OrderIso.trans _ ·) (Iso.ofEq_trans_orderIso _ _)).symm
    repeat (first | rw [Iso.trans_orderIso] | rw [Iso.relabel_orderIso] |
      rw [relabelRelabelCongrIso_orderIso] | rw [relabelRelabelRelabelSymmIso_orderIso] |
      rw [Iso.transport_orderIso] | rw [OrderIso.refl_trans] | rw [OrderIso.trans_refl])
    refine (Iso.ofEq_trans_orderIso _ _).trans ?_
    repeat (first | rw [Iso.trans_orderIso] | rw [Iso.relabel_orderIso] |
      rw [relabelRelabelCongrIso_orderIso] | rw [OrderIso.trans_refl])
    exact Iso.ofEq_trans_orderIso _ _

end RelabelEquivSquare

end ImplicitAtlasWithBoundary.CellLikeStratification

end TauCeti

end
