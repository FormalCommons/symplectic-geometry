/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Iso.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.Iso.Basic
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
* `Iso.restrictRelabel`: an isomorphism `Θ` from the restriction of `σ` to the closed stratum of
  `s`, transported, to a relabelling `σ₁.relabel ι`, gives one from the restriction of
  `σ.relabel f hf`, transported, to `(σ₁.relabel g).relabel ι'`, when `f.trans ι = ι'.trans g`;
  its order isomorphism is that of `Θ` (`Iso.restrictRelabel_orderIso`). The first compatibility
  of the restriction of an implicit atlas on a flow category diagram, and that of its pullback,
  are built with it.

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
        (σ.iUnion_footprint_restrictAtlas_map f hf s)) :=
  .ofToIso (σ.restrictAtlasRelabelIso f hf s) fun I x => Subtype.ext <| by simp

@[simp]
theorem restrictCellLikeStratificationRelabelIso_toIso :
    (σ.restrictCellLikeStratificationRelabelIso f hf s).toIso = σ.restrictAtlasRelabelIso f hf s :=
  Iso.ofToIso_toIso ..

@[simp]
theorem restrictCellLikeStratificationRelabelIso_orderIso :
    (σ.restrictCellLikeStratificationRelabelIso f hf s).orderIso = OrderIso.refl _ :=
  Iso.ofToIso_orderIso ..

/-! ### Relabelling an isomorphism out of a restriction -/

section RestrictRelabel

variable {B : Type*} [DecidableEq B] {Γ₁ : B → Type*} [∀ β, Group (Γ₁ β)] [∀ β, Finite (Γ₁ β)]
  {E₁ : B → Type*} [∀ β, NormedAddCommGroup (E₁ β)] [∀ β, NormedSpace ℝ (E₁ β)]
  [∀ β, FiniteDimensional ℝ (E₁ β)] {ρ₁ : ∀ β, Representation ℝ (Γ₁ β) (E₁ β)}
  {T₁ : Finset B → Type*} [∀ I, TopologicalSpace (T₁ I)] [∀ I, T2Space (T₁ I)]
  {act₁ : ∀ I : Finset B, ((β : I) → Γ₁ β) →* (T₁ I ≃ₜ T₁ I)}
  {Y : Type*} [TopologicalSpace Y] {bdY : Set Y} {d₁ : ℤ}
  {𝒜₁ : ImplicitAtlasWithBoundary Γ₁ E₁ ρ₁ T₁ act₁ Y bdY d₁} {S₁ : Type*} [Preorder S₁]
  {dim₁ : S₁ → ℤ} {bdS₁ : LowerSet S₁} {σ₁ : 𝒜₁.CellLikeStratification S₁ dim₁ bdS₁}
  {σ s} {e : σ.baseStratum ⁻¹' Iic s ≃ₜ Y}
  {hbd : Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio s) = e ⁻¹' bdY}
  {ι : A ↪ B} {hι : ⋃ I : Finset A, 𝒜₁.footprint (I.map ι) = univ}
  {B' : Type*} [DecidableEq B'] {g : B' ↪ B}
  (hg : ⋃ I : Finset B', 𝒜₁.footprint (I.map g) = univ) {ι' : A' ↪ B'}
  (hι' : ⋃ I : Finset A', (𝒜₁.relabel g hg).footprint (I.map ι') = univ)

/-- **Relabelling an isomorphism out of a restriction.** Let `Θ` identify the restriction of `σ`
to the closed stratum of `s`, transported along `e`, with the relabelling of `σ₁` along
`ι : A ↪ B`. For embeddings `f : A' ↪ A`, `g : B' ↪ B` and `ι' : A' ↪ B'` with
`f.trans ι = ι'.trans g`, this is the isomorphism from the restriction of the relabelling
`σ.relabel f hf` to the closed stratum of `s`, transported along the identity of the closed strata
followed by `e`, to `(σ₁.relabel g hg).relabel ι' hι'`. It is `Θ` relabelled along `f`, composed
with the isomorphisms that move the relabelling out of the restriction
(`restrictCellLikeStratificationRelabelIso`) and out of the transport (`transport_relabel`), and
with the identification of the two composite relabellings (`relabelRelabelCongrIso`). Its order
isomorphism is that of `Θ` (`Iso.restrictRelabel_orderIso`). -/
noncomputable def Iso.restrictRelabel
    (Θ : ((σ.restrictCellLikeStratification s).transport e hbd).Iso (σ₁.relabel ι hι))
    (hcomp : f.trans ι = ι'.trans g) :
    (((σ.relabel f hf).restrictCellLikeStratification s).transport
      ((Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f hf s)).trans e)
      ((σ.preimage_restrictAtlas_relabel_boundary f hf s).trans
        (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).Iso
      ((σ₁.relabel g hg).relabel ι' hι') :=
  ((σ.restrictCellLikeStratificationRelabelIso f hf s).transport e hbd hbd).trans <|
    (Iso.ofEq (transport_relabel (σ.restrictCellLikeStratification s) f
      (σ.iUnion_footprint_restrictAtlas_map f hf s) e hbd)).trans <|
    (Θ.relabel f ((σ.restrictAtlas s).iUnion_footprint_transport_map f
      (σ.iUnion_footprint_restrictAtlas_map f hf s) e hbd)).trans <|
    σ₁.relabelRelabelCongrIso hι _ hg hι' hcomp

/-- The order isomorphism of `Θ.restrictRelabel f hf hg hι' hcomp` is that of `Θ`. -/
@[simp]
theorem Iso.restrictRelabel_orderIso
    (Θ : ((σ.restrictCellLikeStratification s).transport e hbd).Iso (σ₁.relabel ι hι))
    (hcomp : f.trans ι = ι'.trans g) :
    (Θ.restrictRelabel f hf hg hι' hcomp).orderIso = Θ.orderIso := by
  -- the atlases between the steps agree with the stated ones only up to unfolding, so `rw` cannot
  -- go through the composite and each step is taken with `apply`
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((Iso.transport_orderIso ..).trans
    (restrictCellLikeStratificationRelabelIso_orderIso ..))).trans
  apply (OrderIso.refl_trans _).trans
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (Iso.ofEq_orderIso _)).trans
  apply (OrderIso.refl_trans _).trans
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (Iso.relabel_orderIso ..)).trans
  apply (congrArg (OrderIso.trans _ ·) (relabelRelabelCongrIso_orderIso ..)).trans
  exact OrderIso.trans_refl _

end RestrictRelabel

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
