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
  -- The two sides differ only in implicit arguments, `(𝒜.relabel f hf).toCore` on one side and
  -- `𝒜.toCore.relabel f hf` on the other, which are equal by definition (`toCore_relabel`).
  rfl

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
  -- As for `relabelRelabelSymmIso_toIso`, the two sides differ only in implicit arguments that are
  -- equal by definition (`toCore_relabel`).
  rfl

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

end ImplicitAtlasWithBoundary.CellLikeStratification

end TauCeti

end
