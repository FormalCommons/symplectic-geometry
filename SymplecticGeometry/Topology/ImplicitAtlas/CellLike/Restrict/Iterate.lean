/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Order.Interval.Set.IicSubtype
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Basic
import SymplecticGeometry.Logic.Equiv.Basic
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# The iterated restriction of a cell-like stratified atlas

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon, Definition 6.1.6), and
`s ≤ t` two strata. Restricting `σ` to the closed stratum of `t` and then to the closed stratum of
`⟨s, h⟩ : Iic t` gives a cell-like stratified atlas on a subspace of `X^≤t`, stratified by
`Iic (⟨s, h⟩ : Iic t)`, while `σ.restrictCellLikeStratification s` lives on `X^≤s` and is
stratified by `Iic s`. Both have, at every `I`, the points of `X_I` of stratum at most `s`, so they
agree up to these identifications:

* `coe_baseHomeomorph_symm_restrictAtlas` and `coe_baseStratum_restrictCellLikeStratification`:
  on points, the inverse base homeomorphism and the base stratification of the restriction to `t`
  are those of `𝒜` and of `σ`.
* `restrictRestrictThickeningHomeomorph h I`: the thickening at `I` of the iterated restriction is
  homeomorphic to `X_I^≤s`, by the identity on points.
* `restrictRestrictBaseHomeomorph h`: its base is homeomorphic to `X^≤s`, by the identity on points,
  and it carries the base boundary `X^<s` of one onto that of the other
  (`preimage_restrictRestrictBaseHomeomorph_boundary`).
* `restrictRestrictIso h`: an isomorphism of cell-like stratified atlases
  (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso`) from the transport of the
  iterated restriction along `restrictRestrictBaseHomeomorph h` to
  `σ.restrictCellLikeStratification s`, with the identities of the isotropy groups and obstruction
  spaces, the homeomorphisms `restrictRestrictThickeningHomeomorph h I` of the thickenings, and the
  order isomorphism `OrderIso.IicIic h : Iic (⟨s, h⟩ : Iic t) ≃o Iic s` of the posets.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6.
-/

public section

open Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

/-- The inverse of the base homeomorphism of `σ.restrictAtlas t`, at a point `y` of `X^≤t`, is the
inverse of the base homeomorphism of `𝒜` at `y`, as points of `T ∅`. -/
@[simp]
theorem coe_baseHomeomorph_symm_restrictAtlas (t : S) (y : σ.baseStratum ⁻¹' Iic t) :
    ((σ.restrictAtlas t).baseHomeomorph.symm y : T ∅) = 𝒜.baseHomeomorph.symm y :=
  Equiv.symm_apply_comm_of_apply_comm _ _ (coe_baseHomeomorph_restrictAtlas σ t) y

/-- The base stratification of the restriction to the closed stratum of `t` is that of `σ`. -/
@[simp]
theorem coe_baseStratum_restrictCellLikeStratification (t : S) (y : σ.baseStratum ⁻¹' Iic t) :
    ((σ.restrictCellLikeStratification t).baseStratum y : S) = σ.baseStratum y := by
  rw [baseStratum_apply, coe_stratum_restrictCellLikeStratification,
    coe_baseHomeomorph_symm_restrictAtlas, baseStratum_apply]

variable {s t : S} (h : s ≤ t)

/-- The closed stratum of `u : Iic t` in the thickening `X_I^≤t` of the restriction to `t`
consists of the points of `X_I^≤t` of stratum at most `u`. -/
theorem preimage_stratum_restrictCellLikeStratification_Iic (I : Finset A) (u : Iic t) :
    (σ.restrictCellLikeStratification t).stratum I ⁻¹' Iic u =
      Subtype.val ⁻¹' (σ.stratum I ⁻¹' Iic (u : S)) := by
  ext x
  simp [← Subtype.coe_le_coe]

/-- The closed stratum of `u : Iic t` in the base `X^≤t` of the restriction to `t` consists of
the points of `X^≤t` of stratum at most `u`. -/
theorem preimage_baseStratum_restrictCellLikeStratification_Iic (u : Iic t) :
    (σ.restrictCellLikeStratification t).baseStratum ⁻¹' Iic u =
      Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iic (u : S)) := by
  ext y
  simp [← Subtype.coe_le_coe]

/-- The thickening at `I` of the iterated restriction, the closed stratum of `⟨s, h⟩` in `X_I^≤t`,
is homeomorphic to `X_I^≤s`, by the identity on points. -/
noncomputable def restrictRestrictThickeningHomeomorph (I : Finset A) :
    (σ.restrictCellLikeStratification t).stratum I ⁻¹' Iic ⟨s, h⟩ ≃ₜ σ.stratum I ⁻¹' Iic s :=
  (Homeomorph.setCongr (σ.preimage_stratum_restrictCellLikeStratification_Iic I ⟨s, h⟩)).trans
    (Homeomorph.Set.preimageVal (preimage_mono (Iic_subset_Iic.2 h)))

/-- `restrictRestrictThickeningHomeomorph` does not move points. -/
@[simp]
theorem coe_restrictRestrictThickeningHomeomorph_apply (I : Finset A)
    (x : (σ.restrictCellLikeStratification t).stratum I ⁻¹' Iic ⟨s, h⟩) :
    (σ.restrictRestrictThickeningHomeomorph h I x : T I) = x.val.val := by
  simp [restrictRestrictThickeningHomeomorph]

/-- The inverse of `restrictRestrictThickeningHomeomorph` does not move points. -/
@[simp]
theorem coe_coe_restrictRestrictThickeningHomeomorph_symm_apply (I : Finset A)
    (x : σ.stratum I ⁻¹' Iic s) :
    (((σ.restrictRestrictThickeningHomeomorph h I).symm x : σ.stratum I ⁻¹' Iic t) : T I) =
      x.val := by
  simp [restrictRestrictThickeningHomeomorph]

/-- The base of the iterated restriction, the closed stratum of `⟨s, h⟩` in `X^≤t`, is
homeomorphic to `X^≤s`, by the identity on points. -/
noncomputable def restrictRestrictBaseHomeomorph :
    (σ.restrictCellLikeStratification t).baseStratum ⁻¹' Iic ⟨s, h⟩ ≃ₜ σ.baseStratum ⁻¹' Iic s :=
  (Homeomorph.setCongr (σ.preimage_baseStratum_restrictCellLikeStratification_Iic ⟨s, h⟩)).trans
    (Homeomorph.Set.preimageVal (preimage_mono (Iic_subset_Iic.2 h)))

/-- `restrictRestrictBaseHomeomorph` does not move points. -/
@[simp]
theorem coe_restrictRestrictBaseHomeomorph_apply
    (y : (σ.restrictCellLikeStratification t).baseStratum ⁻¹' Iic ⟨s, h⟩) :
    (σ.restrictRestrictBaseHomeomorph h y : X) = y.val.val := by
  simp [restrictRestrictBaseHomeomorph]

/-- The inverse of `restrictRestrictBaseHomeomorph` does not move points. -/
@[simp]
theorem coe_coe_restrictRestrictBaseHomeomorph_symm_apply (y : σ.baseStratum ⁻¹' Iic s) :
    (((σ.restrictRestrictBaseHomeomorph h).symm y : σ.baseStratum ⁻¹' Iic t) : X) = y.val := by
  simp [restrictRestrictBaseHomeomorph]

/-- `restrictRestrictBaseHomeomorph` carries the base boundary of the iterated restriction, the
points of stratum below `⟨s, h⟩`, onto the base boundary `X^<s` of the restriction to `s`. -/
theorem preimage_restrictRestrictBaseHomeomorph_boundary :
    Subtype.val ⁻¹' ((σ.restrictCellLikeStratification t).baseStratum ⁻¹' Iio ⟨s, h⟩) =
      σ.restrictRestrictBaseHomeomorph h ⁻¹' (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio s)) := by
  ext y
  simp [← Subtype.coe_lt_coe]

/-- **The iterated restriction is the restriction.** For strata `s ≤ t`, the restriction to
`⟨s, h⟩ : Iic t` of the restriction of `σ` to `t`, transported along
`restrictRestrictBaseHomeomorph h` to `X^≤s`, is isomorphic to the restriction of `σ` to `s`. The
isomorphism is the identity on the isotropy groups and the obstruction spaces, the identity on
points on the thickenings (`restrictRestrictThickeningHomeomorph`), and `OrderIso.IicIic h` on the
posets of strata. -/
noncomputable def restrictRestrictIso :
    (((σ.restrictCellLikeStratification t).restrictCellLikeStratification ⟨s, h⟩).transport
      (σ.restrictRestrictBaseHomeomorph h)
      (σ.preimage_restrictRestrictBaseHomeomorph_boundary h)).Iso
      (σ.restrictCellLikeStratification s) where
  toIso := ImplicitAtlas.Core.Iso.ofThickeningHomeomorph (σ.restrictRestrictThickeningHomeomorph h)
    (fun I g x ↦ Subtype.ext <| by simp) (fun x ↦ Subtype.ext <| by simp) (fun I α x ↦ by simp)
    (fun I x ↦ by simp) fun I J hIJ x hx ↦ Subtype.ext <| by
      have key (y : kuranishiZeroSet
          ((σ.restrictCellLikeStratification t).restrictAtlas ⟨s, h⟩).kuranishi I J) :
          (((σ.restrictCellLikeStratification t).restrictAtlas ⟨s, h⟩).footprintMap hIJ y :
            T I) = 𝒜.footprintMap hIJ ⟨y.val.val, (σ.mem_kuranishiZeroSet_restrictAtlas t).1
              (((σ.restrictCellLikeStratification t).mem_kuranishiZeroSet_restrictAtlas
                ⟨s, h⟩).1 y.property)⟩ := by
        simp
      rw [ImplicitAtlasWithBoundary.footprintMap_transport,
        coe_restrictRestrictThickeningHomeomorph_apply, key x, coe_footprintMap_restrictAtlas]
      simp
  orderIso := OrderIso.IicIic h
  dim_orderIso u := by rw [OrderIso.coe_IicIic_apply]
  preimage_orderIso_bdS := by
    ext u
    simp [← Subtype.coe_lt_coe]
  stratum_thickeningHomeomorph I x := Subtype.ext <| by simp

@[simp]
theorem restrictRestrictIso_toIso_groupEquiv (α : A) :
    (σ.restrictRestrictIso h).toIso.groupEquiv α = MulEquiv.refl _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_groupEquiv ..

@[simp]
theorem restrictRestrictIso_toIso_obstructionEquiv (α : A) :
    (σ.restrictRestrictIso h).toIso.obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_obstructionEquiv ..

@[simp]
theorem restrictRestrictIso_toIso_thickeningHomeomorph (I : Finset A) :
    (σ.restrictRestrictIso h).toIso.thickeningHomeomorph I =
      σ.restrictRestrictThickeningHomeomorph h I :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_thickeningHomeomorph ..

@[simp]
theorem restrictRestrictIso_orderIso : (σ.restrictRestrictIso h).orderIso = OrderIso.IicIic h :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
