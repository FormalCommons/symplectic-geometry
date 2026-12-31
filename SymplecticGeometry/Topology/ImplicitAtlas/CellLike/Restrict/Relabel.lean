/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso
import SymplecticGeometry.Topology.ImplicitAtlas.Iso
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Relabelling commutes with restriction to a closed stratum

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` indexed by `A`, by a
finite preorder `S` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon,
Definition 6.1.6), `f : A' ↪ A` an embedding whose footprints `V_(f I)` cover `X`, and `s` a
stratum. Relabelling `σ` along `f` and then restricting to the closed stratum of `s`, or
restricting first and then relabelling, gives at every finite `I ⊆ A'` the thickening
`X_(f I)^≤s`, with the same Kuranishi maps, regular loci, footprint maps and strata. The two
results are still not equal as terms: their actions are `restrictAct` after `relabelAct` in one
and the reverse in the other, which agree only after unfolding Tau Ceti's definitions, and their
bases `(σ.relabel f hf).baseStratum ⁻¹' Iic s` and `σ.baseStratum ⁻¹' Iic s` are equal sets but
not equal by definition. So this file compares them up to isomorphism:

* `iUnion_footprint_restrictAtlas_map`: the footprints `V_(f I) ∩ X^≤s` of the restricted atlas
  cover `X^≤s`, so the restricted atlas can be relabelled along `f`.
* `restrictAtlasRelabelIso`: an isomorphism of cores
  (`TauCeti.ImplicitAtlas.Core.Iso`) from the restriction of the relabelled atlas, transported
  along the identity of points `(σ.relabel f hf).baseStratum ⁻¹' Iic s ≃ₜ σ.baseStratum ⁻¹' Iic s`,
  to the relabelling of the restricted atlas. It is the identity on the isotropy groups, the
  obstruction spaces and the points of the thickenings.
* `restrictCellLikeStratificationRelabelIso`: the same isomorphism, with the identity of `Iic s`,
  is an isomorphism of cell-like stratified atlases
  (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso`) between the restricted
  stratifications.

The construction follows that of
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.restrictRestrictIso`.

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
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)
  {A' : Type*} [DecidableEq A'] (f : A' ↪ A)
  (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) (s : S)

/-- The closed stratum `X^≤s` of the base of the relabelling is that of `σ`. -/
theorem preimage_baseStratum_relabel_Iic :
    (σ.relabel f hf).baseStratum ⁻¹' Iic s = σ.baseStratum ⁻¹' Iic s := by
  ext y
  simp

/-- The closed stratum `X_I^≤s` of the thickening at `I` of the relabelling is `X_(f I)^≤s`. -/
theorem preimage_stratum_relabel_Iic (I : Finset A') :
    (σ.relabel f hf).stratum I ⁻¹' Iic s = σ.stratum (I.map f) ⁻¹' Iic s := by
  ext x
  simp

/-- The identity of points `X^≤s → X^≤s` carries the base boundary `X^<s` of the restriction of
the relabelling onto that of the restriction of `σ`. -/
theorem preimage_restrictAtlas_relabel_boundary :
    Subtype.val ⁻¹' ((σ.relabel f hf).baseStratum ⁻¹' Iio s) =
      Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f hf s) ⁻¹'
        (Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio s)) := by
  ext y
  simp [Homeomorph.setCongr_apply]

variable [Finite S]

omit [DecidableEq A'] in
include hf in
/-- The regular footprints of the restricted atlas on `X^≤s`, indexed through `f`, cover `X^≤s`
when those of `𝒜` cover `X`. -/
theorem iUnion_footprint_restrictAtlas_map :
    ⋃ I : Finset A', (σ.restrictAtlas s).footprint (I.map f) = univ := by
  simp only [footprint_restrictAtlas, ← preimage_iUnion, hf, preimage_univ]

/-- **Relabelling commutes with restriction to a closed stratum**, for the atlases. The
restriction to the closed stratum of `s` of the relabelling of `𝒜` along `f`, transported along
the identity of points of `X^≤s`, is isomorphic to the relabelling along `f` of the restriction
of `𝒜` to the closed stratum of `s`. The isomorphism is the identity on the isotropy groups, the
obstruction spaces and the points of the thickenings `X_(f I)^≤s`. -/
noncomputable def restrictAtlasRelabelIso :
    (((σ.relabel f hf).restrictAtlas s).transport
      (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f hf s))
      (σ.preimage_restrictAtlas_relabel_boundary f hf s)).toCore.Iso
      ((σ.restrictAtlas s).relabel f (σ.iUnion_footprint_restrictAtlas_map f hf s)).toCore :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph
    (fun I ↦ Homeomorph.setCongr (σ.preimage_stratum_relabel_Iic f hf s I))
    (fun I g x ↦ Subtype.ext <| by simp [Homeomorph.setCongr_apply])
    (fun x ↦ Subtype.ext <| by
      rw [baseHomeomorph_relabel, ImplicitAtlasWithBoundary.toCore_transport,
        ImplicitAtlas.Core.baseHomeomorph_transport, Homeomorph.trans_apply,
        Homeomorph.setCongr_apply]
      exact (coe_baseHomeomorph_restrictAtlas σ s _).trans
        ((coe_baseHomeomorph_restrictAtlas (σ.relabel f hf) s x).trans
          (congrFun (congrArg DFunLike.coe (baseHomeomorph_relabel f 𝒜 hf)) _)).symm)
    (fun I α x ↦ by simp [Homeomorph.setCongr_apply])
    (fun I x ↦ by simp [Homeomorph.setCongr_apply])
    fun I J h x hx ↦ Subtype.ext <| by
      simp only [Homeomorph.setCongr_apply, ImplicitAtlasWithBoundary.footprintMap_transport]
      refine (congrArg Subtype.val (footprintMap_relabel f (σ.restrictAtlas s) _ h _)).trans ?_
      refine (coe_footprintMap_restrictAtlas σ s _ _).trans ?_
      refine Eq.trans ?_ (coe_footprintMap_restrictAtlas (σ.relabel f hf) s h x).symm
      rw [footprintMap_relabel f 𝒜 hf h]

@[simp]
theorem restrictAtlasRelabelIso_groupEquiv (α : A') :
    (σ.restrictAtlasRelabelIso f hf s).groupEquiv α = MulEquiv.refl _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_groupEquiv ..

@[simp]
theorem restrictAtlasRelabelIso_obstructionEquiv (α : A') :
    (σ.restrictAtlasRelabelIso f hf s).obstructionEquiv α = LinearEquiv.refl ℝ _ :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_obstructionEquiv ..

/-- The pieces `Φ_I` of `restrictAtlasRelabelIso` are the identifications of the equal sets
`X_I^≤s = X_(f I)^≤s`. -/
theorem restrictAtlasRelabelIso_thickeningHomeomorph (I : Finset A') :
    (σ.restrictAtlasRelabelIso f hf s).thickeningHomeomorph I =
      Homeomorph.setCongr (σ.preimage_stratum_relabel_Iic f hf s I) :=
  ImplicitAtlas.Core.Iso.ofThickeningHomeomorph_thickeningHomeomorph ..

/-- The pieces `Φ_I` of `restrictAtlasRelabelIso` do not move points. -/
@[simp]
theorem coe_restrictAtlasRelabelIso_thickeningHomeomorph_apply (I : Finset A')
    (x : (σ.relabel f hf).stratum I ⁻¹' Iic s) :
    ((σ.restrictAtlasRelabelIso f hf s).thickeningHomeomorph I x : T (I.map f)) = x := by
  rw [restrictAtlasRelabelIso_thickeningHomeomorph, Homeomorph.setCongr_apply]

/-- The inverses of the pieces `Φ_I` of `restrictAtlasRelabelIso` do not move points. -/
@[simp]
theorem coe_restrictAtlasRelabelIso_thickeningHomeomorph_symm_apply (I : Finset A')
    (y : σ.stratum (I.map f) ⁻¹' Iic s) :
    (((σ.restrictAtlasRelabelIso f hf s).thickeningHomeomorph I).symm y : T (I.map f)) = y := by
  simp [restrictAtlasRelabelIso_thickeningHomeomorph]

/-- **Relabelling commutes with restriction to a closed stratum**, for the stratifications. The
restriction to the closed stratum of `s` of the relabelling of `σ` along `f`, transported along
the identity of points of `X^≤s`, is isomorphic to the relabelling along `f` of the restriction
of `σ` to the closed stratum of `s`, by `restrictAtlasRelabelIso` and the identity of
`Iic s`. -/
noncomputable def restrictCellLikeStratificationRelabelIso :
    (((σ.relabel f hf).restrictCellLikeStratification s).transport
      (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f hf s))
      (σ.preimage_restrictAtlas_relabel_boundary f hf s)).Iso
      ((σ.restrictCellLikeStratification s).relabel f
        (σ.iUnion_footprint_restrictAtlas_map f hf s)) where
  toIso := σ.restrictAtlasRelabelIso f hf s
  orderIso := OrderIso.refl _
  dim_orderIso t := by rw [OrderIso.refl_apply]
  preimage_orderIso_bdS := by rw [OrderIso.coe_refl, preimage_id]
  stratum_thickeningHomeomorph I x := Subtype.ext <| by simp

@[simp]
theorem restrictCellLikeStratificationRelabelIso_toIso :
    (σ.restrictCellLikeStratificationRelabelIso f hf s).toIso = σ.restrictAtlasRelabelIso f hf s :=
  (rfl)

@[simp]
theorem restrictCellLikeStratificationRelabelIso_orderIso :
    (σ.restrictCellLikeStratificationRelabelIso f hf s).orderIso = OrderIso.refl _ :=
  (rfl)

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
