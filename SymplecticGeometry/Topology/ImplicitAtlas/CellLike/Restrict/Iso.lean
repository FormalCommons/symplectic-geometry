/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Order.Hom.Set
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Basic
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Restriction to a closed stratum along an isomorphism and along a transport

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon, Definition 6.1.6), and
`s` a stratum. This file shows that restricting `σ` to the closed stratum of `s`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.restrictCellLikeStratification`)
commutes, up to isomorphism, with isomorphisms and with transport along a homeomorphism of the
base.

* For an isomorphism `Φ : σ.Iso τ` with order isomorphism `e : S ≃o S'`, the closed strata
  `X^≤s` of `σ` and `X^≤e s` of `τ` are the same subset of `X`
  (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.preimage_baseStratum_Iic`), and
  the pieces `Φ_I` restrict to homeomorphisms `X_I^≤s ≃ₜ X'_I^≤e s`
  (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.restrictThickeningHomeomorph`).
  With the isomorphisms of isotropy groups and obstruction spaces of `Φ`, they form an isomorphism
  of atlases `TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.restrictAtlas` from the
  restriction of `σ` to `s`, transported along the identity of points of `X^≤s`, to the
  restriction of `τ` to `e s`. With the order isomorphism `Iic s ≃o Iic (e s)` induced by `e`
  (`OrderIso.restrictIic`), it is an isomorphism of cell-like stratified atlases
  (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.restrict`). For a stratum `t`
  of `S'` with a proof of `e s = t`, `Iso.restrictOfEq` is the same isomorphism with target the
  restriction of `τ` to `t`, for use where the two are equal but not by definition.
* For a homeomorphism `e : X ≃ₜ X'`, restricting the transport `σ.transport e hbd` to `s` gives
  the thickenings `X_I^≤s` of `σ`, over the closed stratum `e(X^≤s)` of `X'`. So it is
  isomorphic, by the identity on points, to the transport of the restriction of `σ` along the
  homeomorphism `X^≤s ≃ₜ e(X^≤s)` induced by `e`
  (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.restrictAtlasTransportIso`; with the
  identity of `Iic s` for the stratifications,
  `restrictCellLikeStratificationTransportIso` in the same namespace).

The constructions follow those of
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.restrictRestrictIso` and
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.restrictCellLikeStratificationRelabelIso`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6 and
  §5.2.
-/

public section

open Set

universe u u'

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {bd : Set X} {d : ℤ} {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {S : Type*} [Preorder S] {dim : S → ℤ} {bdS : LowerSet S}

/-! ### Restriction along an isomorphism -/

namespace Iso

variable {Γ' : A → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
  {E' : A → Type*} [∀ α, NormedAddCommGroup (E' α)] [∀ α, NormedSpace ℝ (E' α)]
  [∀ α, FiniteDimensional ℝ (E' α)] {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}
  {T' : Finset A → Type u'} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
  {bd' : Set X} {d' : ℤ} {𝒜' : ImplicitAtlasWithBoundary Γ' E' ρ' T' act' X bd' d'}
  {S' : Type*} [Preorder S'] {dim' : S' → ℤ} {bdS' : LowerSet S'}
  {σ : 𝒜.CellLikeStratification S dim bdS} {τ : 𝒜'.CellLikeStratification S' dim' bdS'}
  (Φ : σ.Iso τ) (s : S)

/-- The closed stratum `X^≤s` of `σ` is the closed stratum `X^≤e s` of `τ`, for the order
isomorphism `e` of `Φ : σ ≅ τ`. -/
theorem preimage_baseStratum_Iic :
    σ.baseStratum ⁻¹' Iic s = τ.baseStratum ⁻¹' Iic (Φ.orderIso s) := by
  ext y
  simp [Φ.baseStratum_eq]

/-- The identity of points `X^≤s → X^≤e s` carries the base boundary `X^<s` of the restriction
of `σ` onto the base boundary `X^<e s` of the restriction of `τ`. -/
theorem preimage_restrictAtlas_boundary :
    Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio s) =
      Homeomorph.setCongr (Φ.preimage_baseStratum_Iic s) ⁻¹'
        (Subtype.val ⁻¹' (τ.baseStratum ⁻¹' Iio (Φ.orderIso s))) := by
  ext y
  simp [Homeomorph.setCongr_apply, Φ.baseStratum_eq]

/-- The piece `Φ_I : X_I ≃ₜ X'_I` of `Φ : σ ≅ τ` restricts to a homeomorphism of the closed
strata `X_I^≤s ≃ₜ X'_I^≤e s`. -/
def restrictThickeningHomeomorph (I : Finset A) :
    σ.stratum I ⁻¹' Iic s ≃ₜ τ.stratum I ⁻¹' Iic (Φ.orderIso s) :=
  (Φ.toIso.thickeningHomeomorph I).subtype fun x ↦ by simp

/-- `restrictThickeningHomeomorph` acts as `Φ_I`. -/
@[simp]
theorem coe_restrictThickeningHomeomorph_apply (I : Finset A) (x : σ.stratum I ⁻¹' Iic s) :
    (Φ.restrictThickeningHomeomorph s I x : T' I) = Φ.toIso.thickeningHomeomorph I x :=
  (rfl)

/-- The inverse of `restrictThickeningHomeomorph` acts as `Φ_I⁻¹`. -/
@[simp]
theorem coe_restrictThickeningHomeomorph_symm_apply (I : Finset A)
    (y : τ.stratum I ⁻¹' Iic (Φ.orderIso s)) :
    ((Φ.restrictThickeningHomeomorph s I).symm y : T I) =
      (Φ.toIso.thickeningHomeomorph I).symm y :=
  (rfl)

variable [Finite S] [Finite S']

/-- **Restriction to a closed stratum along an isomorphism**, for the atlases. An isomorphism
`Φ : σ ≅ τ` with order isomorphism `e` gives an isomorphism from the restriction of `𝒜` to the
closed stratum of `s`, transported along the identity of points `X^≤s = X^≤e s`, to the
restriction of `𝒜'` to the closed stratum of `e s`. Its isomorphisms of isotropy groups and of
obstruction spaces are those of `Φ`, and its pieces are the restrictions
`X_I^≤s ≃ₜ X'_I^≤e s` of those of `Φ`. -/
def restrictAtlas :
    ((σ.restrictAtlas s).transport (Homeomorph.setCongr (Φ.preimage_baseStratum_Iic s))
      (Φ.preimage_restrictAtlas_boundary s)).toCore.Iso
      (τ.restrictAtlas (Φ.orderIso s)).toCore where
  groupEquiv := Φ.toIso.groupEquiv
  obstructionEquiv := Φ.toIso.obstructionEquiv
  obstructionEquiv_rep := Φ.toIso.obstructionEquiv_rep
  thickeningHomeomorph := Φ.restrictThickeningHomeomorph s
  thickeningHomeomorph_act I g x := Subtype.ext <| by simp
  baseHomeomorph_thickeningHomeomorph x := Subtype.ext <| by simp [Homeomorph.setCongr_apply]
  kuranishi_thickeningHomeomorph I α x := by simp
  thickeningHomeomorph_mem_regLocus_iff I x := by simp
  footprintMap_thickeningHomeomorph I J h x hx := Subtype.ext <| by
    refine (coe_footprintMap_restrictAtlas τ (Φ.orderIso s) h _).trans ?_
    refine (Φ.toIso.footprintMap_thickeningHomeomorph h
      ⟨x.val.val, (σ.mem_kuranishiZeroSet_restrictAtlas s).1 x.property⟩ _).trans ?_
    rw [coe_restrictThickeningHomeomorph_apply]
    exact congrArg _ (coe_footprintMap_restrictAtlas σ s h x).symm

@[simp]
theorem restrictAtlas_groupEquiv (α : A) :
    (Φ.restrictAtlas s).groupEquiv α = Φ.toIso.groupEquiv α :=
  (rfl)

@[simp]
theorem restrictAtlas_obstructionEquiv (α : A) :
    (Φ.restrictAtlas s).obstructionEquiv α = Φ.toIso.obstructionEquiv α :=
  (rfl)

@[simp]
theorem restrictAtlas_thickeningHomeomorph (I : Finset A) :
    (Φ.restrictAtlas s).thickeningHomeomorph I = Φ.restrictThickeningHomeomorph s I :=
  (rfl)

/-- **Restriction to a closed stratum along an isomorphism**, for the stratifications. An
isomorphism `Φ : σ ≅ τ` with order isomorphism `e` gives an isomorphism from the restriction of
`σ` to the closed stratum of `s`, transported along the identity of points `X^≤s = X^≤e s`, to
the restriction of `τ` to the closed stratum of `e s`, by `Φ.restrictAtlas s` and the order
isomorphism `Iic s ≃o Iic (e s)` induced by `e`. -/
def restrict :
    ((σ.restrictCellLikeStratification s).transport
      (Homeomorph.setCongr (Φ.preimage_baseStratum_Iic s))
      (Φ.preimage_restrictAtlas_boundary s)).Iso
      (τ.restrictCellLikeStratification (Φ.orderIso s)) where
  toIso := Φ.restrictAtlas s
  orderIso := Φ.orderIso.restrictIic s
  dim_orderIso t := by
    rw [OrderIso.restrictIic_apply_coe, Φ.dim_orderIso]
  preimage_orderIso_bdS := by
    ext t
    simp [← Subtype.coe_lt_coe]
  stratum_thickeningHomeomorph I x := Subtype.ext <| by
    simp [Φ.stratum_thickeningHomeomorph]

@[simp]
theorem restrict_toIso : (Φ.restrict s).toIso = Φ.restrictAtlas s :=
  (rfl)

@[simp]
theorem restrict_orderIso :
    (Φ.restrict s).orderIso = Φ.orderIso.restrictIic s :=
  (rfl)

variable {s} in
omit [Finite S] [Finite S'] in
/-- `preimage_baseStratum_Iic` at a stratum `t` of `S'` equal to `Φ.orderIso s`. -/
theorem preimage_baseStratum_Iic_of_eq {t : S'} (ht : Φ.orderIso s = t) :
    σ.baseStratum ⁻¹' Iic s = τ.baseStratum ⁻¹' Iic t :=
  ht ▸ Φ.preimage_baseStratum_Iic s

variable {s} in
omit [Finite S] [Finite S'] in
/-- `preimage_restrictAtlas_boundary` at a stratum `t` of `S'` equal to `Φ.orderIso s`. -/
theorem preimage_restrictAtlas_boundary_of_eq {t : S'} (ht : Φ.orderIso s = t) :
    Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio s) =
      Homeomorph.setCongr (Φ.preimage_baseStratum_Iic_of_eq ht) ⁻¹'
        (Subtype.val ⁻¹' (τ.baseStratum ⁻¹' Iio t)) := by
  subst ht
  exact Φ.preimage_restrictAtlas_boundary s

variable {s} in
/-- **Restriction to a closed stratum along an isomorphism**, at a stratum `t` of `S'` equal to
the image `Φ.orderIso s` of `s`: `Iso.restrict` with its target the restriction of `τ` to `t`
itself. This is useful where `Φ.orderIso s` and `t` are equal but not by definition. -/
def restrictOfEq {t : S'} (ht : Φ.orderIso s = t) :
    ((σ.restrictCellLikeStratification s).transport
      (Homeomorph.setCongr (Φ.preimage_baseStratum_Iic_of_eq ht))
      (Φ.preimage_restrictAtlas_boundary_of_eq ht)).Iso (τ.restrictCellLikeStratification t) := by
  subst ht
  exact Φ.restrict s

variable {s} in
/-- The order isomorphism of `restrictOfEq` acts as that of `Φ`. -/
@[simp]
theorem coe_restrictOfEq_orderIso_apply {t : S'} (ht : Φ.orderIso s = t) (x : Iic s) :
    ((Φ.restrictOfEq ht).orderIso x : S') = Φ.orderIso x := by
  subst ht
  simp [restrictOfEq]

variable {s} in
/-- The isomorphisms of isotropy groups of `restrictOfEq` are those of `Φ`. -/
@[simp]
theorem restrictOfEq_groupEquiv {t : S'} (ht : Φ.orderIso s = t) (α : A) :
    (Φ.restrictOfEq ht).toIso.groupEquiv α = Φ.toIso.groupEquiv α := by
  subst ht
  rfl

variable {s} in
/-- The isomorphisms of obstruction spaces of `restrictOfEq` are those of `Φ`. -/
@[simp]
theorem restrictOfEq_obstructionEquiv {t : S'} (ht : Φ.orderIso s = t) (α : A) :
    (Φ.restrictOfEq ht).toIso.obstructionEquiv α = Φ.toIso.obstructionEquiv α := by
  subst ht
  rfl

variable {s} in
/-- The pieces of `restrictOfEq` are the restrictions of those of `Φ`. -/
@[simp]
theorem coe_restrictOfEq_thickeningHomeomorph_apply {t : S'} (ht : Φ.orderIso s = t)
    (I : Finset A) (x : σ.stratum I ⁻¹' Iic s) :
    ((Φ.restrictOfEq ht).toIso.thickeningHomeomorph I x : T' I) =
      Φ.toIso.thickeningHomeomorph I x := by
  subst ht
  exact coe_restrictThickeningHomeomorph_apply Φ s I x

end Iso

/-! ### Restriction along a transport -/

section Transport

variable (σ : 𝒜.CellLikeStratification S dim bdS) {X' : Type*} [TopologicalSpace X']
  (e : X ≃ₜ X') {bdY : Set X'} (hbd : bd = e ⁻¹' bdY) (s : S)

/-- The closed stratum `X'^≤s` of the transport of `σ` along `e` is the image under `e` of the
closed stratum `X^≤s` of `σ`. -/
theorem preimage_baseStratum_transport_Iic :
    σ.baseStratum ⁻¹' Iic s = e ⁻¹' ((σ.transport e hbd).baseStratum ⁻¹' Iic s) := by
  ext y
  simp

/-- The homeomorphism `X^≤s ≃ₜ X'^≤s` induced by `e` carries the base boundary `X^<s` of the
restriction of `σ` onto that of the restriction of its transport. -/
theorem preimage_restrictAtlas_transport_boundary :
    Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio s) =
      e.sets (σ.preimage_baseStratum_transport_Iic e hbd s) ⁻¹'
        (Subtype.val ⁻¹' ((σ.transport e hbd).baseStratum ⁻¹' Iio s)) := by
  ext y
  simp

/-- The closed stratum `X_I^≤s` of the thickening at `I` of the transport of `σ` is that of
`σ`. -/
theorem preimage_stratum_transport_Iic (I : Finset A) :
    (σ.transport e hbd).stratum I ⁻¹' Iic s = σ.stratum I ⁻¹' Iic s := by
  rw [stratum_transport]

variable [Finite S]

/-- **Transport commutes with restriction to a closed stratum**, for the atlases. The
restriction to the closed stratum of `s` of the transport of `𝒜` along `e` is isomorphic to the
transport of the restriction of `𝒜` along the homeomorphism `X^≤s ≃ₜ X'^≤s` induced by `e`. The
isomorphism is the identity on the isotropy groups, the obstruction spaces and the points of the
thickenings `X_I^≤s`. -/
noncomputable def restrictAtlasTransportIso :
    ((σ.transport e hbd).restrictAtlas s).toCore.Iso
      ((σ.restrictAtlas s).transport (e.sets (σ.preimage_baseStratum_transport_Iic e hbd s))
        (σ.preimage_restrictAtlas_transport_boundary e hbd s)).toCore :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph
    (fun I ↦ Homeomorph.setCongr (σ.preimage_stratum_transport_Iic e hbd s I))
    (fun I g x ↦ Subtype.ext <| by simp [Homeomorph.setCongr_apply])
    (fun x ↦ Subtype.ext <| by simp [Homeomorph.setCongr_apply])
    (fun I α x ↦ by simp [Homeomorph.setCongr_apply])
    (fun I x ↦ by simp [Homeomorph.setCongr_apply])
    fun I J h x hx ↦ Subtype.ext <| by
      simp only [Homeomorph.setCongr_apply, ImplicitAtlasWithBoundary.footprintMap_transport]
      rw [coe_footprintMap_restrictAtlas]
      exact (coe_footprintMap_restrictAtlas σ s h _).trans
        (𝒜.footprintMap_transport e hbd h _).symm

@[simp]
theorem restrictAtlasTransportIso_groupEquiv (α : A) :
    (σ.restrictAtlasTransportIso e hbd s).groupEquiv α = MulEquiv.refl _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_groupEquiv ..

@[simp]
theorem restrictAtlasTransportIso_obstructionEquiv (α : A) :
    (σ.restrictAtlasTransportIso e hbd s).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_obstructionEquiv ..

/-- The pieces `Φ_I` of `restrictAtlasTransportIso` are the identifications of the equal sets
`X_I^≤s` of the transport and of `σ`. -/
theorem restrictAtlasTransportIso_thickeningHomeomorph (I : Finset A) :
    (σ.restrictAtlasTransportIso e hbd s).thickeningHomeomorph I =
      Homeomorph.setCongr (σ.preimage_stratum_transport_Iic e hbd s I) :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_thickeningHomeomorph ..

/-- The pieces `Φ_I` of `restrictAtlasTransportIso` do not move points. -/
@[simp]
theorem coe_restrictAtlasTransportIso_thickeningHomeomorph_apply (I : Finset A)
    (x : (σ.transport e hbd).stratum I ⁻¹' Iic s) :
    ((σ.restrictAtlasTransportIso e hbd s).thickeningHomeomorph I x : T I) = x := by
  rw [restrictAtlasTransportIso_thickeningHomeomorph, Homeomorph.setCongr_apply]

/-- The inverses of the pieces `Φ_I` of `restrictAtlasTransportIso` do not move points. -/
@[simp]
theorem coe_restrictAtlasTransportIso_thickeningHomeomorph_symm_apply (I : Finset A)
    (y : σ.stratum I ⁻¹' Iic s) :
    (((σ.restrictAtlasTransportIso e hbd s).thickeningHomeomorph I).symm y : T I) = y := by
  rw [restrictAtlasTransportIso_thickeningHomeomorph, Homeomorph.setCongr_symm_apply]

/-- **Transport commutes with restriction to a closed stratum**, for the stratifications. The
restriction to the closed stratum of `s` of the transport of `σ` along `e` is isomorphic to the
transport of the restriction of `σ` along the homeomorphism `X^≤s ≃ₜ X'^≤s` induced by `e`, by
`restrictAtlasTransportIso` and the identity of `Iic s`. -/
noncomputable def restrictCellLikeStratificationTransportIso :
    ((σ.transport e hbd).restrictCellLikeStratification s).Iso
      ((σ.restrictCellLikeStratification s).transport
        (e.sets (σ.preimage_baseStratum_transport_Iic e hbd s))
        (σ.preimage_restrictAtlas_transport_boundary e hbd s)) :=
  .ofToIso (σ.restrictAtlasTransportIso e hbd s) fun I x ↦ Subtype.ext <| by simp

@[simp]
theorem restrictCellLikeStratificationTransportIso_toIso :
    (σ.restrictCellLikeStratificationTransportIso e hbd s).toIso =
      σ.restrictAtlasTransportIso e hbd s :=
  Iso.ofToIso_toIso ..

@[simp]
theorem restrictCellLikeStratificationTransportIso_orderIso :
    (σ.restrictCellLikeStratificationTransportIso e hbd s).orderIso = OrderIso.refl _ :=
  Iso.ofToIso_orderIso ..

end Transport

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
