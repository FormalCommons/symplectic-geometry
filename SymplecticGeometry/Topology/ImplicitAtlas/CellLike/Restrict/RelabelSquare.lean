/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Iso
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Restrict.Relabel
import SymplecticGeometry.Algebra.Group.Equiv.Cast
import SymplecticGeometry.Algebra.Module.Equiv.Cast
import SymplecticGeometry.Logic.Basic
import SymplecticGeometry.Topology.Homeomorph.Cast

/-!
# A square of relabellings through the restriction to a closed stratum

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite
preorder `S` (`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification`, Pardon,
Definition 6.1.6), `r` a stratum, `φ` a homeomorphism from the closed stratum `X^≤r` onto a space
`Y`, and `τ` a stratification of an atlas on `Y` indexed by `A₂`. An isomorphism
`Θ : (σ restricted to r).transport φ ≅ τ.relabel i`, for an embedding `i : A ↪ A₂`, has the
shape of the first compatibility `isoLE` of an implicit atlas of a flow category diagram
(`SymplecticGeometry.FlowCategoryDiagram.ImplicitAtlas`).

Given embeddings `f : A' ↪ A`, `f₂ : A₂' ↪ A₂` and `i' : A' ↪ A₂'` with
`i'.trans f₂ = f.trans i`, the isomorphism `Θ` induces one from the restriction of `σ.relabel f`
to `r`, transported to `Y`, to `(τ.relabel f₂).relabel i'`. It is built in the order in which
the field `isoLE` of `SymplecticGeometry.FlowCategoryDiagram.ImplicitAtlas.restrict` builds it:
`Iso.transportCongr`, then `restrictCellLikeStratificationRelabelIso` transported along `φ`, then
`transportRelabelIso`, then `Θ.relabel f`, then `relabelRelabelCongrIso` along the square of
embeddings.

When `f` and `f₂` are equivalences `e` and `e₂`, this induced isomorphism, relabelled back along
`e.symm`, is `Θ` up to `Iso.relabelSymm` of `relabelCongrIso` on both sides, the one at `σ` being
restricted to the closed stratum of `r` by `Iso.restrictOfEq`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.restrictRelabelSymm_square`).
This is the analogue, through the restriction to a closed stratum, of
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.relabelSymm_square`, and its proof
follows that one, with the same component `≍` lemmas.

Inducing twice, first along `f`, `f₂` and then along `g : A'' ↪ A'`, `g₂ : A₂'' ↪ A₂'`, gives
the same isomorphism as inducing once along `F : A''' ↪ A`, `F₂ : A₂''' ↪ A₂`, when
`g.trans f = e.trans F` and `g₂.trans f₂ = e₂.trans F₂` for equivalences `e` and `e₂`: after
relabelling back along `e.symm`, the two differ by `relabelRelabelRelabelSymmIso` on both sides,
the one at `σ` restricted to the closed stratum of `r` by `Iso.restrictOfEq`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.restrictRelabelRelabelSymm_square`).
This is the analogue, through the restriction to a closed stratum, of
`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Iso.relabelRelabelSymm_square`, and its
proof follows that one. A double restriction of an implicit atlas of a flow category diagram
builds its first compatibility by inducing twice in this way.

The pieces of the composite are typed only up to unfolding: `Iso.transportCongr` lands in the
transport along `Homeomorph.setCongr _ |>.trans φ`, while the next piece starts at the transport
along `Homeomorph.setCongr _` followed by the transport along `φ`. The lemmas
`Iso.transportCongr_trans_restrictRelabel_trans_groupEquiv_heq` and its two neighbours say that
this identification, `Iso.transportCongr` followed by the transport of
`restrictCellLikeStratificationRelabelIso`, does not change the components of the isomorphism
that follows it, up to `≍`, and `Iso.transportCongr_trans_restrictRelabel_trans_orderIso` says
the same of its order isomorphism. Only the component proofs apply `Iso.trans_toIso` and
`ImplicitAtlas.Core.Iso.trans_groupEquiv` and their neighbours by `erw`. Together with the
component lemmas of `transportRelabelIso` and
`Iso.relabel_trans_relabelRelabelCongrIso_groupEquiv_heq`
and its neighbours, they show that the components of the induced isomorphism are those of `Θ` up
to `≍` (`Iso.restrictRelabel_trans_relabelRelabelCongrIso_groupEquiv_heq` and its two
neighbours), and that its order isomorphism is that of `Θ`
(`Iso.restrictRelabel_trans_relabelRelabelCongrIso_orderIso`). The proofs of both squares apply
these to each induced isomorphism they contain, and the lemmas of the identification once more at
`e.symm`, where the isomorphism that follows is not an induced one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.1.6 and
  §5.2.
-/

public section

open Set

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type*} [DecidableEq A] {X : Type*} [TopologicalSpace X]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {bd : Set X} {d : ℤ} {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {S : Type*} [Preorder S] [Finite S] {dim : S → ℤ} {bdS : LowerSet S}
  {σ : 𝒜.CellLikeStratification S dim bdS} {r : S}
  {A₂ : Type*} [DecidableEq A₂] {Y : Type*} [TopologicalSpace Y]
  {Γ₂ : A₂ → Type*} [∀ α, Group (Γ₂ α)] [∀ α, Finite (Γ₂ α)]
  {E₂ : A₂ → Type*} [∀ α, NormedAddCommGroup (E₂ α)] [∀ α, NormedSpace ℝ (E₂ α)]
  [∀ α, FiniteDimensional ℝ (E₂ α)] {ρ₂ : ∀ α, Representation ℝ (Γ₂ α) (E₂ α)}
  {T₂ : Finset A₂ → Type*} [∀ I, TopologicalSpace (T₂ I)] [∀ I, T2Space (T₂ I)]
  {act₂ : ∀ I : Finset A₂, ((α : I) → Γ₂ α) →* (T₂ I ≃ₜ T₂ I)} {bdY : Set Y} {d₂ : ℤ}
  {ℬ : ImplicitAtlasWithBoundary Γ₂ E₂ ρ₂ T₂ act₂ Y bdY d₂}
  {S₂ : Type*} [Preorder S₂] {dim₂ : S₂ → ℤ} {bdS₂ : LowerSet S₂}
  {τ : ℬ.CellLikeStratification S₂ dim₂ bdS₂}
  {φ : σ.baseStratum ⁻¹' Iic r ≃ₜ Y} {hbd : Subtype.val ⁻¹' (σ.baseStratum ⁻¹' Iio r) = φ ⁻¹' bdY}
  {i : A ↪ A₂} {hi : ⋃ I : Finset A, ℬ.footprint (I.map i) = univ}
  {A' A₂' : Type*} [DecidableEq A'] [DecidableEq A₂']

section RestrictRelabelComponents

variable {f : A' ↪ A} (h₁ : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
  {φ' : (σ.relabel f h₁).baseStratum ⁻¹' Iic r ≃ₜ Y}
  (hφ' : φ' = (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f h₁ r)).trans φ)
  (hbd' : Subtype.val ⁻¹' ((σ.relabel f h₁).baseStratum ⁻¹' Iio r) = φ' ⁻¹' bdY)
  {Γ₃ : A' → Type*} [∀ α, Group (Γ₃ α)] [∀ α, Finite (Γ₃ α)]
  {E₃ : A' → Type*} [∀ α, NormedAddCommGroup (E₃ α)] [∀ α, NormedSpace ℝ (E₃ α)]
  [∀ α, FiniteDimensional ℝ (E₃ α)] {ρ₃ : ∀ α, Representation ℝ (Γ₃ α) (E₃ α)}
  {T₃ : Finset A' → Type*} [∀ I, TopologicalSpace (T₃ I)] [∀ I, T2Space (T₃ I)]
  {act₃ : ∀ I : Finset A', ((α : I) → Γ₃ α) →* (T₃ I ≃ₜ T₃ I)} {bdZ : Set Y} {d₃ : ℤ}
  {𝒞 : ImplicitAtlasWithBoundary Γ₃ E₃ ρ₃ T₃ act₃ Y bdZ d₃}
  {S₃ : Type*} [Preorder S₃] {dim₃ : S₃ → ℤ} {bdS₃ : LowerSet S₃}
  {υ : 𝒞.CellLikeStratification S₃ dim₃ bdS₃}
  (Ψ : (((σ.restrictCellLikeStratification r).relabel f
    (σ.iUnion_footprint_restrictAtlas_map f h₁ r)).transport φ hbd).Iso υ)

/-- The isomorphism of isotropy groups at `α` of `Ψ`, preceded by the identification of the
transport along `φ'` of the restriction of `σ.relabel f` to `r` with the transport along `φ` of
the relabelling along `f` of the restriction of `σ` to `r`, sends each `x` to an element `≍` to
its image under that of `Ψ`. -/
theorem Iso.transportCongr_trans_restrictRelabel_trans_groupEquiv_heq (α : A') (x : Γ (f α)) :
    ((Iso.transportCongr _ φ' hbd' hφ'
        ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans
        Ψ).toIso.groupEquiv α x ≍ Ψ.toIso.groupEquiv α x := by
  subst hφ'
  erw [Iso.trans_toIso, Iso.trans_toIso]
  repeat erw [ImplicitAtlas.Core.Iso.trans_groupEquiv, MulEquiv.trans_apply]
  simp only [Iso.transportCongr_groupEquiv, ImplicitAtlas.Core.Iso.transport_groupEquiv,
    Iso.transport_toIso, restrictCellLikeStratificationRelabelIso_toIso,
    restrictAtlasRelabelIso_groupEquiv, MulEquiv.refl_apply]
  rfl

/-- The isomorphism of obstruction spaces at `α` of `Ψ`, preceded by the identification of the
transport along `φ'` of the restriction of `σ.relabel f` to `r` with the transport along `φ` of
the relabelling along `f` of the restriction of `σ` to `r`, sends each `x` to an element `≍` to
its image under that of `Ψ`. -/
theorem Iso.transportCongr_trans_restrictRelabel_trans_obstructionEquiv_heq (α : A')
    (x : E (f α)) :
    ((Iso.transportCongr _ φ' hbd' hφ'
        ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans
        Ψ).toIso.obstructionEquiv α x ≍ Ψ.toIso.obstructionEquiv α x := by
  subst hφ'
  erw [Iso.trans_toIso, Iso.trans_toIso]
  repeat erw [ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply]
  simp only [Iso.transportCongr_obstructionEquiv,
    ImplicitAtlas.Core.Iso.transport_obstructionEquiv, Iso.transport_toIso,
    restrictCellLikeStratificationRelabelIso_toIso, restrictAtlasRelabelIso_obstructionEquiv,
    LinearEquiv.refl_apply]
  rfl

/-- The homeomorphism of thickenings at `J` of `Ψ`, preceded by the identification of the
transport along `φ'` of the restriction of `σ.relabel f` to `r` with the transport along `φ` of
the relabelling along `f` of the restriction of `σ` to `r`, sends each point `x` to a point `≍`
to the image under that of `Ψ` of the same point of `T (J.map f)`. -/
theorem Iso.transportCongr_trans_restrictRelabel_trans_thickeningHomeomorph_heq (J : Finset A')
    (x : (σ.relabel f h₁).stratum J ⁻¹' Iic r) :
    ((Iso.transportCongr _ φ' hbd' hφ'
        ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans
        Ψ).toIso.thickeningHomeomorph J x ≍
      Ψ.toIso.thickeningHomeomorph J
        (Homeomorph.setCongr (σ.preimage_stratum_relabel_Iic f h₁ r J) x) := by
  subst hφ'
  erw [Iso.trans_toIso, Iso.trans_toIso]
  repeat erw [ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply]
  simp only [Iso.transportCongr_thickeningHomeomorph,
    ImplicitAtlas.Core.Iso.transport_thickeningHomeomorph, Iso.transport_toIso,
    restrictCellLikeStratificationRelabelIso_toIso, restrictAtlasRelabelIso_thickeningHomeomorph,
    Homeomorph.refl_apply, id_eq]
  rfl

/-- The order isomorphism of `Ψ`, preceded by the identification of the transport along `φ'` of
the restriction of `σ.relabel f` to `r` with the transport along `φ` of the relabelling along `f`
of the restriction of `σ` to `r`, is that of `Ψ`. -/
theorem Iso.transportCongr_trans_restrictRelabel_trans_orderIso :
    ((Iso.transportCongr _ φ' hbd' hφ'
        ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans
        Ψ).orderIso = Ψ.orderIso := by
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) (transportCongr_orderIso ..)).trans
  apply (OrderIso.refl_trans _).trans
  apply (Iso.trans_orderIso _ _).trans
  apply (congrArg (OrderIso.trans · _) ((Iso.transport_orderIso ..).trans
    (restrictCellLikeStratificationRelabelIso_orderIso ..))).trans
  exact OrderIso.refl_trans _

end RestrictRelabelComponents

section RestrictRelabelChain

variable (Θ : ((σ.restrictCellLikeStratification r).transport φ hbd).Iso (τ.relabel i hi))
  {f : A' ↪ A} {f₂ : A₂' ↪ A₂} {i' : A' ↪ A₂'} (hsq : i'.trans f₂ = f.trans i)
  (h₁ : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
  (h₂ : ⋃ I : Finset A₂', ℬ.footprint (I.map f₂) = univ)
  (h₃ : ⋃ I : Finset A', ((σ.restrictAtlas r).transport φ hbd).footprint (I.map f) = univ)
  (h₄ : ⋃ I : Finset A', (ℬ.relabel i hi).footprint (I.map f) = univ)
  (h₅ : ⋃ I : Finset A', (ℬ.relabel f₂ h₂).footprint (I.map i') = univ)
  {φ' : (σ.relabel f h₁).baseStratum ⁻¹' Iic r ≃ₜ Y}
  (hφ' : φ' = (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f h₁ r)).trans φ)
  (hbd' : Subtype.val ⁻¹' ((σ.relabel f h₁).baseStratum ⁻¹' Iio r) = φ' ⁻¹' bdY)

/-- The isomorphism of isotropy groups at `α` of the isomorphism that `Θ` induces along a square
`i'.trans f₂ = f.trans i`, as the field `isoLE` of a restriction builds it, sends each `x` to an
element `≍` to its image under that of `Θ` at `f α`. -/
theorem Iso.restrictRelabel_trans_relabelRelabelCongrIso_groupEquiv_heq (α : A')
    (x : Γ (f α)) :
    ((Iso.transportCongr _ φ' hbd' hφ'
        ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans <|
      ((σ.restrictCellLikeStratification r).transportRelabelIso f
        (σ.iUnion_footprint_restrictAtlas_map f h₁ r) φ hbd).trans <|
      (Θ.relabel f h₃).trans (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm)).toIso.groupEquiv
        α x ≍ Θ.toIso.groupEquiv (f α) x := by
  refine (Iso.transportCongr_trans_restrictRelabel_trans_groupEquiv_heq h₁ hφ' hbd' _ α x).trans
    (HEq.trans (heq_of_eq ?_)
      (Θ.relabel_trans_relabelRelabelCongrIso_groupEquiv_heq hsq h₂ h₃ h₄ h₅ α x))
  rw [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_groupEquiv, MulEquiv.trans_apply,
    transportRelabelIso_toIso, ImplicitAtlasWithBoundary.transportRelabelIso_groupEquiv,
    MulEquiv.refl_apply]

/-- The isomorphism of obstruction spaces at `α` of the isomorphism that `Θ` induces along a
square `i'.trans f₂ = f.trans i`, as the field `isoLE` of a restriction builds it, sends each `x`
to an element `≍` to its image under that of `Θ` at `f α`. -/
theorem Iso.restrictRelabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq (α : A')
    (x : E (f α)) :
    ((Iso.transportCongr _ φ' hbd' hφ'
        ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans <|
      ((σ.restrictCellLikeStratification r).transportRelabelIso f
        (σ.iUnion_footprint_restrictAtlas_map f h₁ r) φ hbd).trans <|
      (Θ.relabel f h₃).trans
        (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm)).toIso.obstructionEquiv α x ≍
      Θ.toIso.obstructionEquiv (f α) x := by
  refine (Iso.transportCongr_trans_restrictRelabel_trans_obstructionEquiv_heq h₁ hφ' hbd' _ α
    x).trans (HEq.trans (heq_of_eq ?_)
      (Θ.relabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq hsq h₂ h₃ h₄ h₅ α x))
  rw [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply,
    transportRelabelIso_toIso, ImplicitAtlasWithBoundary.transportRelabelIso_obstructionEquiv,
    LinearEquiv.refl_apply]

/-- The homeomorphism of thickenings at `J` of the isomorphism that `Θ` induces along a square
`i'.trans f₂ = f.trans i`, as the field `isoLE` of a restriction builds it, sends each point `x`
to a point `≍` to the image under that of `Θ` at `J.map f` of the same point. -/
theorem Iso.restrictRelabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq
    (J : Finset A') (x : (σ.relabel f h₁).stratum J ⁻¹' Iic r) :
    ((Iso.transportCongr _ φ' hbd' hφ'
        ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans <|
      ((σ.restrictCellLikeStratification r).transportRelabelIso f
        (σ.iUnion_footprint_restrictAtlas_map f h₁ r) φ hbd).trans <|
      (Θ.relabel f h₃).trans
        (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm)).toIso.thickeningHomeomorph J x ≍
      Θ.toIso.thickeningHomeomorph (J.map f)
        (Homeomorph.setCongr (σ.preimage_stratum_relabel_Iic f h₁ r J) x) := by
  refine (Iso.transportCongr_trans_restrictRelabel_trans_thickeningHomeomorph_heq h₁ hφ' hbd' _ J
    x).trans (HEq.trans (heq_of_eq ?_)
      (Θ.relabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq hsq h₂ h₃ h₄ h₅ J _))
  rw [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
    transportRelabelIso_toIso, ImplicitAtlasWithBoundary.transportRelabelIso_thickeningHomeomorph,
    Homeomorph.refl_apply, id_eq]

/-- The order isomorphism of the isomorphism that `Θ` induces along a square
`i'.trans f₂ = f.trans i`, as the field `isoLE` of a restriction builds it, is that of `Θ`. -/
theorem Iso.restrictRelabel_trans_relabelRelabelCongrIso_orderIso :
    ((Iso.transportCongr _ φ' hbd' hφ'
        ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans <|
      ((σ.restrictCellLikeStratification r).transportRelabelIso f
        (σ.iUnion_footprint_restrictAtlas_map f h₁ r) φ hbd).trans <|
      (Θ.relabel f h₃).trans (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm)).orderIso =
      Θ.orderIso := by
  rw [Iso.transportCongr_trans_restrictRelabel_trans_orderIso h₁ hφ' hbd']
  simp only [Iso.trans_orderIso, transportRelabelIso_orderIso, Iso.relabel_orderIso,
    relabelRelabelCongrIso_orderIso, OrderIso.refl_trans, OrderIso.trans_refl]

end RestrictRelabelChain

/-- **A square of relabellings along equivalences, through the restriction to a closed
stratum.** Let `Θ : (σ restricted to r).transport φ ≅ τ.relabel i`, and let `f : A' ↪ A` and
`f₂ : A₂' ↪ A₂` be embeddings of index sets that are equivalences `e` and `e₂`, with
`i'.trans f₂ = f.trans i`. Let `Ψ` be the isomorphism from the restriction of `σ.relabel f` to `r`,
transported to `Y` along `φ'` (the homeomorphism `φ` read on the closed stratum of the
relabelling), to `(τ.relabel f₂).relabel i'` that `Θ` induces, built as the field `isoLE` of
`SymplecticGeometry.FlowCategoryDiagram.ImplicitAtlas.restrict` builds it. Then `Ψ` relabelled
back along `e.symm` (after identifying its source by `Iso.transportCongr`,
`restrictCellLikeStratificationRelabelIso` and `transportRelabelIso`) and composed with
`relabelRelabelCongrIso` and with the relabelling
along `i` of `Iso.relabelSymm` of `relabelCongrIso` at `τ`, is the transport along `φ` of the
restriction to `r` (`Iso.restrictOfEq`) of `Iso.relabelSymm` of `relabelCongrIso` at `σ`, followed
by `Θ`. The square `e.symm.trans i = i'.trans e₂.symm` that `relabelRelabelCongrIso` needs is
derived from `hsq` by `Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm`. The hypothesis
`ht` holds always, and is found by `simp`. -/
theorem Iso.restrictRelabelSymm_square
    (Θ : ((σ.restrictCellLikeStratification r).transport φ hbd).Iso (τ.relabel i hi))
    (e : A' ≃ A) (e₂ : A₂' ≃ A₂) (i' : A' ↪ A₂') (f : A' ↪ A) (f₂ : A₂' ↪ A₂)
    (hf : f = e.toEmbedding) (hf₂ : f₂ = e₂.toEmbedding) (hsq : i'.trans f₂ = f.trans i)
    (h₁ : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ)
    (h₂ : ⋃ I : Finset A₂', ℬ.footprint (I.map f₂) = univ)
    (h₃ : ⋃ I : Finset A', ((σ.restrictAtlas r).transport φ hbd).footprint (I.map f) = univ)
    (h₄ : ⋃ I : Finset A', (ℬ.relabel i hi).footprint (I.map f) = univ)
    (h₅ : ⋃ I : Finset A', (ℬ.relabel f₂ h₂).footprint (I.map i') = univ)
    (h₆ : ⋃ I : Finset A', 𝒜.footprint (I.map e.toEmbedding) = univ)
    (h₇ : ⋃ I : Finset A₂', ℬ.footprint (I.map e₂.toEmbedding) = univ)
    (h₈ : ⋃ I : Finset A, (𝒜.relabel f h₁).footprint (I.map e.symm.toEmbedding) = univ)
    (h₉ : ⋃ I : Finset A₂, (ℬ.relabel f₂ h₂).footprint (I.map e₂.symm.toEmbedding) = univ)
    (h₁₀ : ⋃ I : Finset A, ((ℬ.relabel f₂ h₂).relabel e₂.symm.toEmbedding h₉).footprint
      (I.map i) = univ)
    (φ' : (σ.relabel f h₁).baseStratum ⁻¹' Iic r ≃ₜ Y)
    (hφ' : φ' = (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f h₁ r)).trans φ)
    (hbd' : Subtype.val ⁻¹' ((σ.relabel f h₁).baseStratum ⁻¹' Iio r) = φ' ⁻¹' bdY)
    (h₁₁ : ⋃ I : Finset A, (((σ.relabel f h₁).restrictAtlas r).transport φ' hbd').footprint
      (I.map e.symm.toEmbedding) = univ)
    (ht : (Iso.relabelSymm e (σ.relabelCongrIso h₁ hf h₆)).orderIso r = r := by simp) :
    ((Iso.transportCongr
        (((σ.relabel f h₁).relabel e.symm.toEmbedding h₈).restrictCellLikeStratification r)
        ((Homeomorph.setCongr
          ((Iso.relabelSymm e (σ.relabelCongrIso h₁ hf h₆)).preimage_baseStratum_Iic_of_eq
            ht)).trans φ)
        (((Iso.relabelSymm e (σ.relabelCongrIso h₁ hf h₆)).preimage_restrictAtlas_boundary_of_eq
          ht).trans (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))
        (e' := (Homeomorph.setCongr ((σ.relabel f h₁).preimage_baseStratum_relabel_Iic
          e.symm.toEmbedding h₈ r)).trans φ')
        (by subst hφ'; exact Homeomorph.ext fun _ ↦ rfl)
        (((σ.relabel f h₁).preimage_restrictAtlas_relabel_boundary e.symm.toEmbedding h₈ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd'))).trans <|
      (((σ.relabel f h₁).restrictCellLikeStratificationRelabelIso e.symm.toEmbedding h₈
          r).transport φ' hbd' hbd').trans <|
      (((σ.relabel f h₁).restrictCellLikeStratification r).transportRelabelIso
          e.symm.toEmbedding _ φ' hbd').trans <|
      (((Iso.transportCongr _ φ' hbd' hφ'
            ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
              (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
          ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans <|
          ((σ.restrictCellLikeStratification r).transportRelabelIso f
            (σ.iUnion_footprint_restrictAtlas_map f h₁ r) φ hbd).trans <|
          (Θ.relabel f h₃).trans (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm)).relabel
            e.symm.toEmbedding h₁₁).trans <|
      ((τ.relabel f₂ h₂).relabelRelabelCongrIso h₅ _ h₉ h₁₀
          (Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm (hf ▸ hf₂ ▸ hsq))).trans
        ((Iso.relabelSymm e₂ (τ.relabelCongrIso h₂ hf₂ h₇)).relabel i h₁₀)) =
    (((Iso.relabelSymm e (σ.relabelCongrIso h₁ hf h₆)).restrictOfEq ht).transport φ hbd
      hbd).trans Θ := by
  subst hf hf₂
  ext1
  · have G' := Θ.restrictRelabel_trans_relabelRelabelCongrIso_groupEquiv_heq hsq h₁ h₂ h₃ h₄ h₅
      hφ' hbd'
    have O' := Θ.restrictRelabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq hsq h₁ h₂ h₃
      h₄ h₅ hφ' hbd'
    have H' := Θ.restrictRelabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq hsq h₁ h₂
      h₃ h₄ h₅ hφ' hbd'
    generalize ((Iso.transportCongr _ φ' hbd' hφ'
        ((σ.preimage_restrictAtlas_relabel_boundary e.toEmbedding h₁ r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso e.toEmbedding h₁ r).transport φ hbd hbd).trans <|
      ((σ.restrictCellLikeStratification r).transportRelabelIso e.toEmbedding
        (σ.iUnion_footprint_restrictAtlas_map e.toEmbedding h₁ r) φ hbd).trans <|
      (Θ.relabel _ h₃).trans (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm)) = Ψ'
      at G' O' H' ⊢
    ext α g
    · apply eq_of_heq
      refine (Iso.transportCongr_trans_restrictRelabel_trans_groupEquiv_heq h₈ _ _ _ α g).trans
        (heq_of_eq ?_)
      conv_rhs => rw [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_groupEquiv,
        MulEquiv.trans_apply, Iso.transport_toIso, ImplicitAtlas.Core.Iso.transport_groupEquiv,
        Iso.restrictOfEq_groupEquiv]
      simp only [Iso.trans_toIso, Iso.relabel_toIso, relabelRelabelCongrIso_toIso,
        Iso.relabelSymm_toIso, relabelCongrIso_toIso, transportRelabelIso_toIso,
        ImplicitAtlas.Core.Iso.relabelCore_trans,
        ImplicitAtlasWithBoundary.transportRelabelIso_groupEquiv, MulEquiv.refl_apply,
        ImplicitAtlas.Core.relabelRelabelSymmIso_def, ImplicitAtlas.Core.Iso.trans_groupEquiv,
        MulEquiv.trans_apply, ImplicitAtlas.Core.relabelRelabelIso_groupEquiv,
        ImplicitAtlas.Core.relabelCongrIso_groupEquiv,
        ImplicitAtlas.Core.relabelReflIso_groupEquiv, ImplicitAtlas.Core.Iso.symm_groupEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_groupEquiv]
      apply eq_of_heq
      repeat (first | refine (MulEquiv.cast_apply_heq _ _).trans ?_ |
        refine (MulEquiv.cast_symm_apply_heq _ _).trans ?_)
      refine (G' _ _).trans (congr_arg₂_heq (fun a ↦ Θ.toIso.groupEquiv a) (by simp) ?_)
      apply HEq.symm
      repeat refine (MulEquiv.cast_apply_heq _ _).trans ?_
      rfl
    · apply eq_of_heq
      refine (Iso.transportCongr_trans_restrictRelabel_trans_obstructionEquiv_heq h₈ _ _ _ α
        g).trans (heq_of_eq ?_)
      conv_rhs => rw [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_obstructionEquiv,
        LinearEquiv.trans_apply, Iso.transport_toIso,
        ImplicitAtlas.Core.Iso.transport_obstructionEquiv, Iso.restrictOfEq_obstructionEquiv]
      simp only [Iso.trans_toIso, Iso.relabel_toIso, relabelRelabelCongrIso_toIso,
        Iso.relabelSymm_toIso, relabelCongrIso_toIso, transportRelabelIso_toIso,
        ImplicitAtlas.Core.Iso.relabelCore_trans,
        ImplicitAtlasWithBoundary.transportRelabelIso_obstructionEquiv, LinearEquiv.refl_apply,
        ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelCongrIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelReflIso_obstructionEquiv,
        ImplicitAtlas.Core.Iso.symm_obstructionEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv]
      apply eq_of_heq
      repeat (first | refine (LinearEquiv.cast_apply_heq _ _).trans ?_ |
        refine (LinearEquiv.cast_symm_apply_heq _ _).trans ?_)
      refine (O' _ _).trans (congr_arg₂_heq (fun a ↦ Θ.toIso.obstructionEquiv a) (by simp) ?_)
      apply HEq.symm
      repeat refine (LinearEquiv.cast_apply_heq _ _).trans ?_
      rfl
    · apply eq_of_heq
      refine (Iso.transportCongr_trans_restrictRelabel_trans_thickeningHomeomorph_heq h₈ _ _ _ α
        g).trans (heq_of_eq ?_)
      conv_rhs => rw [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph,
        Homeomorph.trans_apply, Iso.transport_toIso,
        ImplicitAtlas.Core.Iso.transport_thickeningHomeomorph]
      simp only [Iso.trans_toIso, Iso.relabel_toIso, relabelRelabelCongrIso_toIso,
        Iso.relabelSymm_toIso, relabelCongrIso_toIso, transportRelabelIso_toIso,
        ImplicitAtlas.Core.Iso.relabelCore_trans,
        ImplicitAtlasWithBoundary.transportRelabelIso_thickeningHomeomorph,
        Homeomorph.refl_apply, id_eq, ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      apply eq_of_heq
      repeat (first | refine (Homeomorph.cast_apply_heq _ _ _).trans ?_ |
        refine (Homeomorph.cast_symm_apply_heq _ _ _).trans ?_)
      refine (H' _ _).trans ?_
      refine congr_arg₂_heq (fun a ↦ Θ.toIso.thickeningHomeomorph a) (e.finset_map_map_symm α) ?_
      refine (Subtype.heq_iff_coe_heq (congrArg T (e.finset_map_map_symm α))
        (by rw [e.finset_map_map_symm α])).2 ?_
      rw [Iso.coe_restrictOfEq_thickeningHomeomorph_apply]
      simp only [Homeomorph.setCongr_apply, Iso.relabelSymm_toIso, relabelCongrIso_toIso,
        ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      apply HEq.symm
      repeat refine (Homeomorph.cast_apply_heq _ _ _).trans ?_
      rfl
  · apply (Iso.trans_orderIso _ _).trans
    simp only [Iso.trans_orderIso, Iso.relabel_orderIso, relabelRelabelCongrIso_orderIso,
      Iso.relabelSymm_orderIso, relabelCongrIso_orderIso, Iso.transport_orderIso,
      transportRelabelIso_orderIso, transportCongr_orderIso,
      restrictCellLikeStratificationRelabelIso_orderIso, OrderIso.refl_trans,
      OrderIso.trans_refl]
    apply (Iso.trans_orderIso _ _).trans
    simp only [Iso.trans_orderIso, Iso.transport_orderIso, transportCongr_orderIso,
      restrictCellLikeStratificationRelabelIso_orderIso, transportRelabelIso_orderIso,
      Iso.relabel_orderIso, relabelRelabelCongrIso_orderIso, OrderIso.refl_trans,
      OrderIso.trans_refl]
    refine (OrderIso.refl_trans _).symm.trans (congrArg (OrderIso.trans · _) ?_)
    ext x
    simp


/-- The square of `Iso.restrictRelabelRelabelSymm_square`, for any isomorphisms `Ψ` and `Ψ'` in
place of the two induced isomorphisms whose components and order isomorphisms are those of `Θ`:
the step of its proof after these are known. -/
private theorem Iso.restrictRelabelRelabelSymm_square_of_heq
    {A'' A₂'' A''' A₂''' : Type*} [DecidableEq A''] [DecidableEq A₂''] [DecidableEq A''']
    [DecidableEq A₂''']
    (Θ : ((σ.restrictCellLikeStratification r).transport φ hbd).Iso (τ.relabel i hi))
    (f : A' ↪ A) (f₂ : A₂' ↪ A₂) (i' : A' ↪ A₂') (hsq : i'.trans f₂ = f.trans i)
    (g : A'' ↪ A') (g₂ : A₂'' ↪ A₂') (i'' : A'' ↪ A₂'') (hsq₂ : i''.trans g₂ = g.trans i')
    (F : A''' ↪ A) (F₂ : A₂''' ↪ A₂) (I : A''' ↪ A₂''') (hsq₃ : I.trans F₂ = F.trans i)
    (e : A'' ≃ A''') (e₂ : A₂'' ≃ A₂''') (hr : g.trans f = e.toEmbedding.trans F)
    (hr₂ : g₂.trans f₂ = e₂.toEmbedding.trans F₂)
    (h₁ : ⋃ J : Finset A', 𝒜.footprint (J.map f) = univ)
    (h₂ : ⋃ J : Finset A₂', ℬ.footprint (J.map f₂) = univ)
    (φ' : (σ.relabel f h₁).baseStratum ⁻¹' Iic r ≃ₜ Y)
    (hφ' : φ' = (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f h₁ r)).trans φ)
    (hg : ⋃ J : Finset A'', (𝒜.relabel f h₁).footprint (J.map g) = univ)
    (hg₂ : ⋃ J : Finset A₂'', (ℬ.relabel f₂ h₂).footprint (J.map g₂) = univ)
    (h₈ : ⋃ J : Finset A'', ((ℬ.relabel f₂ h₂).relabel g₂ hg₂).footprint (J.map i'') = univ)
    (φ'' : ((σ.relabel f h₁).relabel g hg).baseStratum ⁻¹' Iic r ≃ₜ Y)
    (hφ'' : φ'' = (Homeomorph.setCongr
      ((σ.relabel f h₁).preimage_baseStratum_relabel_Iic g hg r)).trans φ')
    (hbd'' : Subtype.val ⁻¹' (((σ.relabel f h₁).relabel g hg).baseStratum ⁻¹' Iio r) =
      φ'' ⁻¹' bdY)
    (hF : ⋃ J : Finset A''', 𝒜.footprint (J.map F) = univ)
    (hF₂ : ⋃ J : Finset A₂''', ℬ.footprint (J.map F₂) = univ)
    (h₉ : ⋃ J : Finset A''', (((ℬ.relabel f₂ h₂).relabel g₂ hg₂).relabel e₂.symm.toEmbedding
      (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e₂.symm.surjective)).footprint
        (J.map I) = univ)
    (h₁₂ : ⋃ J : Finset A''', (ℬ.relabel F₂ hF₂).footprint (J.map I) = univ)
    (φ''' : (σ.relabel F hF).baseStratum ⁻¹' Iic r ≃ₜ Y)
    (hφ''' : φ''' = (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic F hF r)).trans φ)
    (hbd''' : Subtype.val ⁻¹' ((σ.relabel F hF).baseStratum ⁻¹' Iio r) = φ''' ⁻¹' bdY)
    (ht : (σ.relabelRelabelRelabelSymmIso h₁ hg hF hr).orderIso r = r)
    (Ψ : ((((σ.relabel f h₁).relabel g hg).restrictCellLikeStratification r).transport φ''
      hbd'').Iso (((τ.relabel f₂ h₂).relabel g₂ hg₂).relabel i'' h₈))
    (Ψ' : (((σ.relabel F hF).restrictCellLikeStratification r).transport φ''' hbd''').Iso
      ((τ.relabel F₂ hF₂).relabel I h₁₂))
    (G : ∀ α x, Ψ.toIso.groupEquiv α x ≍ Θ.toIso.groupEquiv (f (g α)) x)
    (G' : ∀ α x, Ψ'.toIso.groupEquiv α x ≍ Θ.toIso.groupEquiv (F α) x)
    (O : ∀ α x, Ψ.toIso.obstructionEquiv α x ≍ Θ.toIso.obstructionEquiv (f (g α)) x)
    (O' : ∀ α x, Ψ'.toIso.obstructionEquiv α x ≍ Θ.toIso.obstructionEquiv (F α) x)
    (H : ∀ J x, Ψ.toIso.thickeningHomeomorph J x ≍
      Θ.toIso.thickeningHomeomorph ((J.map g).map f)
        (Homeomorph.setCongr (σ.preimage_stratum_relabel_Iic f h₁ r (J.map g))
          (Homeomorph.setCongr ((σ.relabel f h₁).preimage_stratum_relabel_Iic g hg r J) x)))
    (H' : ∀ J x, Ψ'.toIso.thickeningHomeomorph J x ≍
      Θ.toIso.thickeningHomeomorph (J.map F)
        (Homeomorph.setCongr (σ.preimage_stratum_relabel_Iic F hF r J) x))
    (R : Ψ.orderIso = Θ.orderIso) (R' : Ψ'.orderIso = Θ.orderIso) :
    ((Iso.transportCongr
        ((((σ.relabel f h₁).relabel g hg).relabel e.symm.toEmbedding
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
            e.symm.surjective)).restrictCellLikeStratification r)
        ((Homeomorph.setCongr
          ((σ.relabelRelabelRelabelSymmIso h₁ hg hF hr).preimage_baseStratum_Iic_of_eq
            ht)).trans φ''')
        (((σ.relabelRelabelRelabelSymmIso h₁ hg hF hr).preimage_restrictAtlas_boundary_of_eq
          ht).trans (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd'''))
        (e' := (Homeomorph.setCongr
          (((σ.relabel f h₁).relabel g hg).preimage_baseStratum_relabel_Iic
            e.symm.toEmbedding _ r)).trans φ'')
        (by subst hφ' hφ'' hφ'''; exact Homeomorph.ext fun _ ↦ rfl)
        ((((σ.relabel f h₁).relabel g hg).preimage_restrictAtlas_relabel_boundary
          e.symm.toEmbedding _ r).trans (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd''))).trans <|
      ((((σ.relabel f h₁).relabel g hg).restrictCellLikeStratificationRelabelIso
          e.symm.toEmbedding _ r).transport φ'' hbd'' hbd'').trans <|
      ((((σ.relabel f h₁).relabel g hg).restrictCellLikeStratification r).transportRelabelIso
          e.symm.toEmbedding _ φ'' hbd'').trans <|
      (Ψ.relabel e.symm.toEmbedding
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective)).trans <|
      ((((τ.relabel f₂ h₂).relabel g₂ hg₂).relabelRelabelCongrIso h₈
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective)
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e₂.symm.surjective)
          h₉ (Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm
            (Function.Embedding.trans_equiv_eq_equiv_trans hsq hsq₂ hsq₃ hr hr₂))).trans
        ((τ.relabelRelabelRelabelSymmIso h₂ hg₂ hF₂ hr₂).relabel I h₉))) =
    ((((σ.relabelRelabelRelabelSymmIso h₁ hg hF hr).restrictOfEq ht).transport φ''' hbd'''
        hbd''').trans Ψ') := by
  ext1
  · -- The three component maps follow one pattern: (1) the identification lemma at `e.symm`
    -- removes the identification step on the left; (2) `simp only` unfolds the remaining steps
    -- through `relabelRelabelSymmIso_def` and the `relabelCore` lemmas, leaving `Ψ` and `Ψ'`
    -- between casts; (3) the casts are peeled off on each side; (4) `G`, `O` or `H` and their
    -- primed forms reduce both sides to `Θ`, at indices that agree by `hr`.
    ext α x
    · -- The isotropy groups. Step (1).
      apply eq_of_heq
      refine (Iso.transportCongr_trans_restrictRelabel_trans_groupEquiv_heq (hbd := hbd'')
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective) _ _ _ α
        x).trans
        (heq_of_eq ?_)
      -- Step (2).
      conv_rhs => rw [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_groupEquiv,
        MulEquiv.trans_apply, Iso.transport_toIso, ImplicitAtlas.Core.Iso.transport_groupEquiv,
        Iso.restrictOfEq_groupEquiv]
      simp only [Iso.trans_toIso, Iso.relabel_toIso, relabelRelabelCongrIso_toIso,
        relabelRelabelRelabelSymmIso_toIso, transportRelabelIso_toIso,
        ImplicitAtlas.Core.Iso.relabelCore_trans,
        ImplicitAtlasWithBoundary.transportRelabelIso_groupEquiv, MulEquiv.refl_apply,
        ImplicitAtlas.Core.relabelRelabelSymmIso_def, ImplicitAtlas.Core.Iso.trans_groupEquiv,
        MulEquiv.trans_apply, ImplicitAtlas.Core.relabelRelabelIso_groupEquiv,
        ImplicitAtlas.Core.relabelCongrIso_groupEquiv,
        ImplicitAtlas.Core.relabelReflIso_groupEquiv, ImplicitAtlas.Core.Iso.symm_groupEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_groupEquiv]
      apply eq_of_heq
      -- Step (3), on the left.
      repeat (first | refine (MulEquiv.cast_apply_heq _ _).trans ?_ |
        refine (MulEquiv.cast_symm_apply_heq _ _).trans ?_)
      -- Step (4), then step (3) on the right.
      refine (G _ _).trans (HEq.trans ?_ (G' _ _).symm)
      refine congr_arg₂_heq (fun a ↦ Θ.toIso.groupEquiv a)
        (by simpa using DFunLike.congr_fun hr (e.symm α)) ?_
      apply HEq.symm
      repeat (first | refine (MulEquiv.cast_apply_heq _ _).trans ?_ |
        refine (MulEquiv.cast_symm_apply_heq _ _).trans ?_)
      rfl
    · -- The obstruction spaces. Step (1).
      apply eq_of_heq
      refine (Iso.transportCongr_trans_restrictRelabel_trans_obstructionEquiv_heq
        (hbd := hbd'')
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective) _ _ _ α
        x).trans (heq_of_eq ?_)
      -- Step (2).
      conv_rhs => rw [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_obstructionEquiv,
        LinearEquiv.trans_apply, Iso.transport_toIso,
        ImplicitAtlas.Core.Iso.transport_obstructionEquiv, Iso.restrictOfEq_obstructionEquiv]
      simp only [Iso.trans_toIso, Iso.relabel_toIso, relabelRelabelCongrIso_toIso,
        relabelRelabelRelabelSymmIso_toIso, transportRelabelIso_toIso,
        ImplicitAtlas.Core.Iso.relabelCore_trans,
        ImplicitAtlasWithBoundary.transportRelabelIso_obstructionEquiv, LinearEquiv.refl_apply,
        ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_obstructionEquiv, LinearEquiv.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelCongrIso_obstructionEquiv,
        ImplicitAtlas.Core.relabelReflIso_obstructionEquiv,
        ImplicitAtlas.Core.Iso.symm_obstructionEquiv,
        ImplicitAtlas.Core.Iso.relabelCore_obstructionEquiv]
      apply eq_of_heq
      -- Step (3), on the left.
      repeat (first | refine (LinearEquiv.cast_apply_heq _ _).trans ?_ |
        refine (LinearEquiv.cast_symm_apply_heq _ _).trans ?_)
      -- Step (4), then step (3) on the right.
      refine (O _ _).trans (HEq.trans ?_ (O' _ _).symm)
      refine congr_arg₂_heq (fun a ↦ Θ.toIso.obstructionEquiv a)
        (by simpa using DFunLike.congr_fun hr (e.symm α)) ?_
      apply HEq.symm
      repeat (first | refine (LinearEquiv.cast_apply_heq _ _).trans ?_ |
        refine (LinearEquiv.cast_symm_apply_heq _ _).trans ?_)
      rfl
    · -- The thickenings. Step (1).
      apply eq_of_heq
      refine (Iso.transportCongr_trans_restrictRelabel_trans_thickeningHomeomorph_heq
        (hbd := hbd'')
        (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective) _ _ _ α
        x).trans (heq_of_eq ?_)
      -- Step (2).
      conv_rhs => rw [Iso.trans_toIso, ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph,
        Homeomorph.trans_apply, Iso.transport_toIso,
        ImplicitAtlas.Core.Iso.transport_thickeningHomeomorph]
      simp only [Iso.trans_toIso, Iso.relabel_toIso, relabelRelabelCongrIso_toIso,
        relabelRelabelRelabelSymmIso_toIso, transportRelabelIso_toIso,
        ImplicitAtlas.Core.Iso.relabelCore_trans,
        ImplicitAtlasWithBoundary.transportRelabelIso_thickeningHomeomorph,
        Homeomorph.refl_apply, id_eq, ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      apply eq_of_heq
      -- Step (3), on the left.
      repeat (first | refine (Homeomorph.cast_apply_heq _ _ _).trans ?_ |
        refine (Homeomorph.cast_symm_apply_heq _ _ _).trans ?_)
      -- Step (4), then step (3) on the right.
      refine (H _ _).trans (HEq.trans ?_ (H' _ _).symm)
      -- Here the indices agree by `hr`, and the points do once `Iso.restrictOfEq` and the
      -- relabelling isomorphisms at `σ` are unfolded on the right.
      have hJ : ((α.map e.symm.toEmbedding).map g).map f = α.map F := by
        simp only [Finset.map_map]
        congr 1
        ext a
        simpa using DFunLike.congr_fun hr (e.symm a)
      refine congr_arg₂_heq (fun a ↦ Θ.toIso.thickeningHomeomorph a) hJ ?_
      refine (Subtype.heq_iff_coe_heq (congrArg T hJ) (by rw [hJ])).2 ?_
      simp only [Homeomorph.setCongr_apply]
      rw [Iso.coe_restrictOfEq_thickeningHomeomorph_apply]
      simp only [relabelRelabelRelabelSymmIso_toIso,
        relabelRelabelCongrIso_toIso, ImplicitAtlas.Core.relabelRelabelSymmIso_def,
        ImplicitAtlas.Core.Iso.trans_thickeningHomeomorph, Homeomorph.trans_apply,
        ImplicitAtlas.Core.relabelRelabelIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelCongrIso_thickeningHomeomorph,
        ImplicitAtlas.Core.relabelReflIso_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.symm_thickeningHomeomorph,
        ImplicitAtlas.Core.Iso.relabelCore_thickeningHomeomorph]
      apply HEq.symm
      repeat (first | refine (Homeomorph.cast_apply_heq _ _ _).trans ?_ |
        refine (Homeomorph.cast_symm_apply_heq _ _ _).trans ?_)
      rfl
  · -- The order isomorphisms. After the identification step, the steps other than `Ψ`, `Ψ'`
    -- and the restriction of `relabelRelabelRelabelSymmIso` at `σ` have identity order maps.
    rw [Iso.transportCongr_trans_restrictRelabel_trans_orderIso
      (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective)]
    apply (Iso.trans_orderIso _ _).trans
    apply (congrArg (OrderIso.trans · _) (transportRelabelIso_orderIso ..)).trans
    apply (OrderIso.refl_trans _).trans
    simp only [Iso.trans_orderIso, Iso.relabel_orderIso, relabelRelabelCongrIso_orderIso,
      relabelRelabelRelabelSymmIso_orderIso, Iso.transport_orderIso, OrderIso.trans_refl, R,
      R']
    refine (OrderIso.refl_trans _).symm.trans (congrArg (OrderIso.trans · _) ?_)
    ext x
    simp

/-- **A square of two relabellings, through the restriction to a closed stratum.** Let
`Θ : (σ restricted to r).transport φ ≅ τ.relabel i`, let `f : A' ↪ A`, `f₂ : A₂' ↪ A₂` and `i'`
commute with `i`, let `g : A'' ↪ A'`, `g₂ : A₂'' ↪ A₂'` and `i''` commute with `i'`, and let
`F : A''' ↪ A`, `F₂ : A₂''' ↪ A₂` and `I` commute with `i`, with equivalences `e : A'' ≃ A'''`
and `e₂ : A₂'' ≃ A₂'''` such that `g.trans f = e.trans F` and `g₂.trans f₂ = e₂.trans F₂`. Build
the isomorphism induced by `Θ` along `f` as the field `isoLE` of
`SymplecticGeometry.FlowCategoryDiagram.ImplicitAtlas.restrict` builds it, then the one that this
induces along `g` in the same way (as a double restriction builds its first compatibility), and
the one induced by `Θ` along `F`; `φ'`, `φ''` and `φ'''` are the homeomorphisms of closed strata
that these need. The second, relabelled back along `e.symm` (after identifying its source by
`Iso.transportCongr`, `restrictCellLikeStratificationRelabelIso` and `transportRelabelIso`) and
composed with `relabelRelabelCongrIso` (along `e.symm.trans i'' = I.trans e₂.symm`, derived from
the other squares by `Function.Embedding.trans_equiv_eq_equiv_trans`) and with the relabelling
along `I` of `relabelRelabelRelabelSymmIso` at `τ`, is the transport along `φ'''` of the
restriction to `r` (`Iso.restrictOfEq`) of `relabelRelabelRelabelSymmIso` at `σ`, followed by the
third. The hypothesis `ht` holds always, and is found by `simp`. -/
theorem Iso.restrictRelabelRelabelSymm_square
    {A'' A₂'' A''' A₂''' : Type*} [DecidableEq A''] [DecidableEq A₂''] [DecidableEq A''']
    [DecidableEq A₂''']
    (Θ : ((σ.restrictCellLikeStratification r).transport φ hbd).Iso (τ.relabel i hi))
    (f : A' ↪ A) (f₂ : A₂' ↪ A₂) (i' : A' ↪ A₂') (hsq : i'.trans f₂ = f.trans i)
    (g : A'' ↪ A') (g₂ : A₂'' ↪ A₂') (i'' : A'' ↪ A₂'') (hsq₂ : i''.trans g₂ = g.trans i')
    (F : A''' ↪ A) (F₂ : A₂''' ↪ A₂) (I : A''' ↪ A₂''') (hsq₃ : I.trans F₂ = F.trans i)
    (e : A'' ≃ A''') (e₂ : A₂'' ≃ A₂''') (hr : g.trans f = e.toEmbedding.trans F)
    (hr₂ : g₂.trans f₂ = e₂.toEmbedding.trans F₂)
    (h₁ : ⋃ J : Finset A', 𝒜.footprint (J.map f) = univ)
    (h₂ : ⋃ J : Finset A₂', ℬ.footprint (J.map f₂) = univ)
    (h₃ : ⋃ J : Finset A', ((σ.restrictAtlas r).transport φ hbd).footprint (J.map f) = univ)
    (h₄ : ⋃ J : Finset A', (ℬ.relabel i hi).footprint (J.map f) = univ)
    (h₅ : ⋃ J : Finset A', (ℬ.relabel f₂ h₂).footprint (J.map i') = univ)
    (φ' : (σ.relabel f h₁).baseStratum ⁻¹' Iic r ≃ₜ Y)
    (hφ' : φ' = (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic f h₁ r)).trans φ)
    (hbd' : Subtype.val ⁻¹' ((σ.relabel f h₁).baseStratum ⁻¹' Iio r) = φ' ⁻¹' bdY)
    (hg : ⋃ J : Finset A'', (𝒜.relabel f h₁).footprint (J.map g) = univ)
    (hg₂ : ⋃ J : Finset A₂'', (ℬ.relabel f₂ h₂).footprint (J.map g₂) = univ)
    (h₆ : ⋃ J : Finset A'',
      (((σ.relabel f h₁).restrictAtlas r).transport φ' hbd').footprint (J.map g) = univ)
    (h₇ : ⋃ J : Finset A'', ((ℬ.relabel f₂ h₂).relabel i' h₅).footprint (J.map g) = univ)
    (h₈ : ⋃ J : Finset A'', ((ℬ.relabel f₂ h₂).relabel g₂ hg₂).footprint (J.map i'') = univ)
    (φ'' : ((σ.relabel f h₁).relabel g hg).baseStratum ⁻¹' Iic r ≃ₜ Y)
    (hφ'' : φ'' = (Homeomorph.setCongr
      ((σ.relabel f h₁).preimage_baseStratum_relabel_Iic g hg r)).trans φ')
    (hbd'' : Subtype.val ⁻¹' (((σ.relabel f h₁).relabel g hg).baseStratum ⁻¹' Iio r) =
      φ'' ⁻¹' bdY)
    (hF : ⋃ J : Finset A''', 𝒜.footprint (J.map F) = univ)
    (hF₂ : ⋃ J : Finset A₂''', ℬ.footprint (J.map F₂) = univ)
    (h₉ : ⋃ J : Finset A''', (((ℬ.relabel f₂ h₂).relabel g₂ hg₂).relabel e₂.symm.toEmbedding
      (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e₂.symm.surjective)).footprint
        (J.map I) = univ)
    (h₁₀ : ⋃ J : Finset A''', ((σ.restrictAtlas r).transport φ hbd).footprint (J.map F) = univ)
    (h₁₁ : ⋃ J : Finset A''', (ℬ.relabel i hi).footprint (J.map F) = univ)
    (h₁₂ : ⋃ J : Finset A''', (ℬ.relabel F₂ hF₂).footprint (J.map I) = univ)
    (φ''' : (σ.relabel F hF).baseStratum ⁻¹' Iic r ≃ₜ Y)
    (hφ''' : φ''' = (Homeomorph.setCongr (σ.preimage_baseStratum_relabel_Iic F hF r)).trans φ)
    (hbd''' : Subtype.val ⁻¹' ((σ.relabel F hF).baseStratum ⁻¹' Iio r) = φ''' ⁻¹' bdY)
    (ht : (σ.relabelRelabelRelabelSymmIso h₁ hg hF hr).orderIso r = r := by simp) :
    ((Iso.transportCongr
        ((((σ.relabel f h₁).relabel g hg).relabel e.symm.toEmbedding
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _
            e.symm.surjective)).restrictCellLikeStratification r)
        ((Homeomorph.setCongr
          ((σ.relabelRelabelRelabelSymmIso h₁ hg hF hr).preimage_baseStratum_Iic_of_eq
            ht)).trans φ''')
        (((σ.relabelRelabelRelabelSymmIso h₁ hg hF hr).preimage_restrictAtlas_boundary_of_eq
          ht).trans (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd'''))
        (e' := (Homeomorph.setCongr
          (((σ.relabel f h₁).relabel g hg).preimage_baseStratum_relabel_Iic
            e.symm.toEmbedding _ r)).trans φ'')
        (by subst hφ' hφ'' hφ'''; exact Homeomorph.ext fun _ ↦ rfl)
        ((((σ.relabel f h₁).relabel g hg).preimage_restrictAtlas_relabel_boundary
          e.symm.toEmbedding _ r).trans (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd''))).trans <|
      ((((σ.relabel f h₁).relabel g hg).restrictCellLikeStratificationRelabelIso
          e.symm.toEmbedding _ r).transport φ'' hbd'' hbd'').trans <|
      ((((σ.relabel f h₁).relabel g hg).restrictCellLikeStratification r).transportRelabelIso
          e.symm.toEmbedding _ φ'' hbd'').trans <|
      (((Iso.transportCongr _ φ'' hbd'' hφ''
            (((σ.relabel f h₁).preimage_restrictAtlas_relabel_boundary g hg r).trans
              (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd'))).trans <|
          (((σ.relabel f h₁).restrictCellLikeStratificationRelabelIso g hg r).transport φ' hbd'
            hbd').trans <|
          (((σ.relabel f h₁).restrictCellLikeStratification r).transportRelabelIso g
            ((σ.relabel f h₁).iUnion_footprint_restrictAtlas_map g hg r) φ' hbd').trans <|
          ((((Iso.transportCongr _ φ' hbd' hφ'
                ((σ.preimage_restrictAtlas_relabel_boundary f h₁ r).trans
                  (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
              ((σ.restrictCellLikeStratificationRelabelIso f h₁ r).transport φ hbd hbd).trans <|
              ((σ.restrictCellLikeStratification r).transportRelabelIso f
                (σ.iUnion_footprint_restrictAtlas_map f h₁ r) φ hbd).trans <|
              (Θ.relabel f h₃).trans (τ.relabelRelabelCongrIso hi h₄ h₂ h₅ hsq.symm)).relabel
                g h₆).trans
            ((τ.relabel f₂ h₂).relabelRelabelCongrIso h₅ h₇ hg₂ h₈ hsq₂.symm))).relabel
          e.symm.toEmbedding
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective)).trans <|
      ((((τ.relabel f₂ h₂).relabel g₂ hg₂).relabelRelabelCongrIso h₈
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e.symm.surjective)
          (ImplicitAtlas.Core.iUnion_footprint_map_of_surjective _ _ e₂.symm.surjective)
          h₉ (Function.Embedding.equiv_symm_trans_eq_trans_equiv_symm
            (Function.Embedding.trans_equiv_eq_equiv_trans hsq hsq₂ hsq₃ hr hr₂))).trans
        ((τ.relabelRelabelRelabelSymmIso h₂ hg₂ hF₂ hr₂).relabel I h₉))) =
    ((((σ.relabelRelabelRelabelSymmIso h₁ hg hF hr).restrictOfEq ht).transport φ''' hbd'''
        hbd''').trans <|
      (Iso.transportCongr _ φ''' hbd''' hφ'''
        ((σ.preimage_restrictAtlas_relabel_boundary F hF r).trans
          (congrArg (Homeomorph.setCongr _ ⁻¹' ·) hbd))).trans <|
      ((σ.restrictCellLikeStratificationRelabelIso F hF r).transport φ hbd hbd).trans <|
      ((σ.restrictCellLikeStratification r).transportRelabelIso F
        (σ.iUnion_footprint_restrictAtlas_map F hF r) φ hbd).trans <|
      (Θ.relabel F h₁₀).trans (τ.relabelRelabelCongrIso hi h₁₁ hF₂ h₁₂ hsq₃.symm)) := by
  have R₁ := Θ.restrictRelabel_trans_relabelRelabelCongrIso_orderIso hsq h₁ h₂ h₃ h₄ h₅ hφ' hbd'
  exact Iso.restrictRelabelRelabelSymm_square_of_heq Θ f f₂ i' hsq g g₂ i'' hsq₂ F F₂ I hsq₃ e e₂
    hr hr₂ h₁ h₂ φ' hφ' hg hg₂ h₈ φ'' hφ'' hbd'' hF hF₂ h₉ h₁₂ φ''' hφ''' hbd''' ht _ _
    (fun α x ↦ (Iso.restrictRelabel_trans_relabelRelabelCongrIso_groupEquiv_heq _ hsq₂ hg hg₂ h₆
      h₇ h₈ hφ'' hbd'' α x).trans
      (Θ.restrictRelabel_trans_relabelRelabelCongrIso_groupEquiv_heq hsq h₁ h₂ h₃ h₄ h₅ hφ'
        hbd' _ _))
    (Θ.restrictRelabel_trans_relabelRelabelCongrIso_groupEquiv_heq hsq₃ hF hF₂ h₁₀ h₁₁ h₁₂ hφ'''
      hbd''')
    (fun α x ↦ (Iso.restrictRelabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq _ hsq₂ hg hg₂
      h₆ h₇ h₈ hφ'' hbd'' α x).trans
      (Θ.restrictRelabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq hsq h₁ h₂ h₃ h₄ h₅ hφ'
        hbd' _ _))
    (Θ.restrictRelabel_trans_relabelRelabelCongrIso_obstructionEquiv_heq hsq₃ hF hF₂ h₁₀ h₁₁ h₁₂
      hφ''' hbd''')
    (fun J x ↦ (Iso.restrictRelabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq _ hsq₂ hg
      hg₂ h₆ h₇ h₈ hφ'' hbd'' J x).trans
      (Θ.restrictRelabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq hsq h₁ h₂ h₃ h₄ h₅
        hφ' hbd' _ _))
    (Θ.restrictRelabel_trans_relabelRelabelCongrIso_thickeningHomeomorph_heq hsq₃ hF hF₂ h₁₀ h₁₁
      h₁₂ hφ''' hbd''')
    ((Iso.restrictRelabel_trans_relabelRelabelCongrIso_orderIso _ hsq₂ hg hg₂ h₆ h₇ h₈ hφ''
      hbd'').trans R₁)
    (Θ.restrictRelabel_trans_relabelRelabelCongrIso_orderIso hsq₃ hF hF₂ h₁₀ h₁₁ h₁₂ hφ''' hbd''')

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
