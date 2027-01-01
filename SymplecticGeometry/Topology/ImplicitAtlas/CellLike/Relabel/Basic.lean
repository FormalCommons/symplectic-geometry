/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Basic
public import SymplecticGeometry.Topology.ImplicitAtlas.Subatlas
public import SymplecticGeometry.Topology.ImplicitAtlas.Transport
public import SymplecticGeometry.Topology.Stratification.CornerChart
public import TauCeti.Topology.ImplicitAtlas.CellLike.Basic

/-!
# Relabelling and transport of cell-like stratifications

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` on `(X, ∂X)`,
indexed by `A`, by a poset `S` with dimensions `dim` and boundary faces `∂S`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon, Definition 6.1.6). Its
fields mention the atlas only through its thickenings, actions, Kuranishi maps, regular loci,
footprint maps and boundaries `∂X_I`. So it is carried along the two operations of the library
that keep these data:

* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabel`: for an embedding
  `f : A' ↪ A` whose footprints `V_(f I)` cover `X`, the relabelled atlas
  `𝒜.relabel f hf` (`Subatlas.lean`) is cell-like stratified by the same `S`, `dim` and `∂S`,
  with the thickening `X_(f I)` stratified by `σ_(f I)`. Its cell-like local product models at
  `I ⊆ J` are those of `σ` at `f I ⊆ f J`, with the coordinates of `E_(f J ∖ f I)` relabelled by
  `J ∖ I ≃ f J ∖ f I`, as in `TauCeti.ImplicitAtlasWithBoundary.relabel`; the dimension shift
  `m_I = ∑ α ∈ I, dim E_(f α)` is `m_(f I)` (`Finset.sum_map`).
  So the regular locus of the relabelling at `I` has corner charts for its strata exactly when
  that of `𝒜` at `f I` has them for those of `σ` (`isCornerChartedOn_regLocus_relabel_iff`).
* `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.transport`: for a homeomorphism
  `e : X ≃ₜ X'`, the transported atlas `𝒜.transport e hbd` (`Transport.lean`) has the same
  thickenings and data, so `σ` itself is a cell-like stratification of it. Its base stratification
  is `σ.baseStratum ∘ e.symm` (`baseStratum_transport`).

Transport along the identity and along a composite gives back the same stratification
(`transport_refl`, `transport_trans`), as for the atlases, and relabelling commutes with
transport by definition (`transport_relabel`), as for the atlases
(`TauCeti.ImplicitAtlasWithBoundary.transport_relabel`). For relabelling, the laws for the
identity and a composite embedding hold only up to isomorphism: the thickenings `T (I.map f)`
of a relabelled atlas agree with those for the identity or a composite embedding only up to
`Finset.map_refl` and `Finset.map_map`, not by definition. The isomorphisms are
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabelReflIso` and
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.relabelRelabelIso`, in
`SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Basic`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6 and
  §5.2.
-/

public section

open Set Finset

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X X' X'' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X'']
  {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-! ### Relabelling -/

section Relabel

variable {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)

/-- The **relabelling** of a cell-like stratification along an embedding `f : A' ↪ A` of index
types whose footprints `V_(f I)` cover `X`: the cell-like stratification of the relabelled atlas
`𝒜.relabel f hf` by the same poset, dimensions and boundary faces, which stratifies the
thickening `X_(f I)` by `σ_(f I)`. Its cell-like local product models at `I ⊆ J` are those of `σ`
at `f I ⊆ f J`. -/
noncomputable def relabel : (𝒜.relabel f hf).CellLikeStratification S dim bdS where
  stratum I := σ.stratum (I.map f)
  isStratification_stratum I := σ.isStratification_stratum _
  stratum_act I g x := by
    rw [ImplicitAtlas.relabelAct_apply]
    exact σ.stratum_act _ _ x
  boundary_eq_preimage I := by
    rw [boundary_relabel]
    exact σ.boundary_eq_preimage _
  stratum_footprintMap I J h x := by
    rw [footprintMap_relabel]
    exact σ.stratum_footprintMap _ _
  isCellLikeOn_regLocus I := by
    rw [regLocus_relabel]
    convert σ.isCellLikeOn_regLocus (I.map f) using 3 with s
    rw [sum_map]
  exists_openPartialHomeomorph_stratum I J h x hx := by
    let Ψ := Homeomorph.piCongrLeft (Y := fun α : ↥(J.map f \ I.map f) ↦ E α)
      (sdiffMapEquiv f I J)
    rw [footprintMap_relabel, regLocus_relabel] at hx
    obtain ⟨F, _, τ, hτ, e, hxe, he, hστ⟩ := σ.exists_openPartialHomeomorph_stratum
      (map_subset_map.2 h) ⟨x.val, 𝒜.kuranishiZeroSet_relabel f hf I J ▸ x.property⟩ hx
    refine ⟨F, inferInstance, τ, ?_, e.transHomeomorph ((Homeomorph.refl F).prodCongr Ψ.symm),
      hxe, fun y hy ↦ ?_, fun y hy ↦ hστ y hy⟩
    · convert hτ using 3 with s
      rw [sum_map]
    · rw [kuranishi_relabel, ← ImplicitAtlas.piCongrLeft_symm_kuranishiSdiff_relabelKuranishi,
        ← he y hy]
      rw [OpenPartialHomeomorph.transHomeomorph_apply, Function.comp_apply]
      exact congrArg Prod.snd (congrFun (Homeomorph.coe_prodCongr (Homeomorph.refl F) Ψ.symm) _)

@[simp]
theorem stratum_relabel (I : Finset A') (x : T (I.map f)) :
    (σ.relabel f hf).stratum I x = σ.stratum (I.map f) x :=
  (rfl)

/-- The base stratification of the relabelling is that of `σ`. -/
@[simp]
theorem baseStratum_relabel (y : X) : (σ.relabel f hf).baseStratum y = σ.baseStratum y := by
  rw [baseStratum_apply, baseStratum_apply, stratum_relabel, baseHomeomorph_relabel]
  -- `∅.map f` is `∅` by definition; `Finset.map_empty` cannot rewrite the index, on which
  -- the type `T (∅.map f)` of the point depends.
  rfl

/-- The regular locus `X_I^reg` of `𝒜.relabel f hf` has corner charts for the strata of
`σ.relabel f hf`, in its dimension, exactly when the regular locus `X_(f I)^reg` of `𝒜` has them
for the strata of `σ`, in its dimension. -/
theorem isCornerChartedOn_regLocus_relabel_iff (I : Finset A') :
    SymplecticGeometry.IsCornerChartedOn ((σ.relabel f hf).stratum I)
        ((𝒜.relabel f hf).regLocus I) ((𝒜.relabel f hf).regLocusDim I) ↔
      SymplecticGeometry.IsCornerChartedOn (σ.stratum (I.map f)) (𝒜.regLocus (I.map f))
        (𝒜.regLocusDim (I.map f)) := by
  have h : (σ.relabel f hf).stratum I = σ.stratum (I.map f) :=
    funext (σ.stratum_relabel f hf I)
  rw [h, regLocusDim_relabel, regLocus_relabel]

end Relabel

/-! ### Transport -/

section Transport

variable (e : X ≃ₜ X') {bd' : Set X'} (hbd : bd = e ⁻¹' bd')

/-- The **transport** of a cell-like stratification along a homeomorphism `e : X ≃ₜ X'`: the
cell-like stratification of the transported atlas `𝒜.transport e hbd` with the same strata maps
`σ_I`, the transport having the same thickenings, Kuranishi maps, regular loci, footprint maps and
boundaries `∂X_I` as `𝒜`. -/
@[expose] def transport : (𝒜.transport e hbd).CellLikeStratification S dim bdS where
  stratum := σ.stratum
  isStratification_stratum := σ.isStratification_stratum
  stratum_act := σ.stratum_act
  boundary_eq_preimage := σ.boundary_eq_preimage
  stratum_footprintMap := σ.stratum_footprintMap
  isCellLikeOn_regLocus := σ.isCellLikeOn_regLocus
  exists_openPartialHomeomorph_stratum := σ.exists_openPartialHomeomorph_stratum

@[simp]
theorem stratum_transport : (σ.transport e hbd).stratum = σ.stratum :=
  (rfl)

/-- The base stratification of the transport along `e` is `σ.baseStratum ∘ e.symm`. -/
@[simp]
theorem baseStratum_transport (y : X') :
    (σ.transport e hbd).baseStratum y = σ.baseStratum (e.symm y) := by
  rw [baseStratum_apply, baseStratum_apply, stratum_transport, toCore_transport,
    ImplicitAtlas.Core.baseHomeomorph_transport, Homeomorph.symm_trans_apply]

/-- Transport along the identity of `X` gives the same stratification. -/
@[simp]
theorem transport_refl : σ.transport (Homeomorph.refl X) rfl = σ :=
  (rfl)

/-- Transport along `e` and then along `e'` is transport along their composite. -/
theorem transport_trans {bd'' : Set X''} (e' : X' ≃ₜ X'') (hbd' : bd' = e' ⁻¹' bd'') :
    (σ.transport e hbd).transport e' hbd' =
      σ.transport (e.trans e') (hbd.trans (congrArg (e ⁻¹' ·) hbd')) :=
  (rfl)

end Transport

/-! ### Relabelling and transport -/

variable {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
  (e : X ≃ₜ X') {bd' : Set X'} (hbd : bd = e ⁻¹' bd')

/-- **Relabelling commutes with transport.** Relabelling `σ` along `f : A' ↪ A` and then
transporting it along `e : X ≃ₜ X'` gives the same cell-like stratification as transporting it
along `e` and then relabelling it along `f`. The footprints `V_(f I)` of the transported atlas
cover `X'` (`TauCeti.ImplicitAtlasWithBoundary.iUnion_footprint_transport_map`). The two atlases
agree by definition (`TauCeti.ImplicitAtlasWithBoundary.transport_relabel`): both have the
thickenings, data and boundaries of `𝒜` at `f I`, and the base identification `X_∅ ≃ₜ X`
followed by `e`. -/
theorem transport_relabel :
    (σ.relabel f hf).transport e hbd =
      (σ.transport e hbd).relabel f (𝒜.iUnion_footprint_transport_map f hf e hbd) :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification
