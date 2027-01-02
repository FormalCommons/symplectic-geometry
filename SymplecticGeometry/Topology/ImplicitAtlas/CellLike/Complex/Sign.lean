/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Complex.LocallyConstant
public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Sign

/-!
# The virtual complex of a top stratum multiplied by its sign

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` by a finite preorder
`S`, and `B` a finite set of indices. The endomorphism
`TauCeti.ImplicitAtlas.Core.virtualComplexLocallyConstantSmul` multiplies the virtual complex of an
atlas by a family of invariant locally constant functions on its deformation spaces that is
compatible with the comparison maps. This file specializes it to the signs of the top strata.

* `Orientation.deformationTopLineSign_family_comap_deformationAction` and
  `Orientation.deformationTopLineSign_family_deformationMap`: the signs
  `Orientation.deformationTopLineSign` form a family that is invariant and compatible with the
  comparison maps, stated in the form that `virtualComplexLocallyConstantSmul` takes.
* `o.virtualComplexTopLineSign k n hdim hΓ B b`: for orientation data `o`, a stratum `t` of full
  dimension `dim t = d` and a generator `b ()` of `o_t`, the multiplication of the virtual complex
  of `σ.restrictAtlas t` by these signs, with `Orientation.virtualComplexTopLineSign_def`, its value
  on the top summand `R_BB` (`Orientation.virtualComplexTopι_comp_virtualComplexTopLineSign`) and
  its compatibility with the inclusions of closed strata
  (`Orientation.virtualComplexIicInclusion_comp_pushforward_map_virtualComplexTopLineSign`, from
  `virtualComplexIicInclusion_comp_pushforward_map_virtualComplexLocallyConstantSmul`).

Pardon's proof of [Pardon2016], Proposition 6.2.3, multiplies the virtual complex of each top
stratum by its sign in this way, to compare the stratified virtual complex with the absolute one.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 6.2.2 and
  the proof of Proposition 6.2.3.
-/

public section

noncomputable section

open CategoryTheory Set TopCat

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} {σ : 𝒜.CellLikeStratification S dim bdS} {s t : S}
  (h : s ≤ t) (k : Type u) [CommRing k] (n : ℤ)
  (o : σ.Orientation k) (hdim : dim t = d) (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
  (B : Finset A) (b : Module.Basis Unit ℤ (o.line t))

variable {k} in
/-- **The signs of a top stratum form an invariant family**: for each interval `I ⊆ J ⊆ B`, the
pullback of `deformationTopLineSign` on `D_(I,J,B)` along the action of each `g ∈ Γ_B` is itself.
This is `deformationTopLineSign_comap_deformationAction`, in the form of the invariance hypothesis
of `TauCeti.ImplicitAtlas.Core.virtualComplexLocallyConstantSmul`. -/
theorem deformationTopLineSign_family_comap_deformationAction (I : Finset A) {J : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α) :
    (o.deformationTopLineSign I hdim hJB b).comap
        ((σ.restrictAtlas t).deformationAction I hJB g).toContinuousMap =
      o.deformationTopLineSign I hdim hJB b :=
  o.deformationTopLineSign_comap_deformationAction I hdim hJB b g

variable {k} in
/-- **The signs of a top stratum form a compatible family**: for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, the sign
on `D_(I',J',B)` at the image of `p ∈ D_(I,J,B)` under the comparison map `deformationMap` (with
no new obstruction coordinates) is the sign on `D_(I,J,B)` at `p`. This is
`deformationTopLineSign_deformationMap` for `B' = B` and `e' = 0`, in the form of the
compatibility hypothesis of `TauCeti.ImplicitAtlas.Core.virtualComplexLocallyConstantSmul`. -/
theorem deformationTopLineSign_family_deformationMap {I I' J J' : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B)
    (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    o.deformationTopLineSign I' hdim (hJ'J.trans hJB) b
        ((σ.restrictAtlas t).deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0) =
      o.deformationTopLineSign I hdim hJB b p :=
  o.deformationTopLineSign_deformationMap _ hdim hJB hII' (hII'.trans hI'J') hJ'J subset_rfl b p 0

/-- **The multiplication of the virtual complex of a top stratum by its sign.** For a stratum `t`
of full dimension `dim t = d`, a generator `b ()` of the line `o_t` and a finite set `B` of
indices, the endomorphism of the virtual complex `C_vir(−; B)` of `σ.restrictAtlas t`, in a
virtual dimension `n`, that multiplies each summand `R_IJ` by the locally constant sign
`deformationTopLineSign` on `D_(I,J,B)`. -/
def virtualComplexTopLineSign :
    (σ.restrictAtlas t).virtualComplex k hΓ n B ⟶ (σ.restrictAtlas t).virtualComplex k hΓ n B :=
  (σ.restrictAtlas t).virtualComplexLocallyConstantSmul k
    (fun I _ hJB ↦ o.deformationTopLineSign I hdim hJB b)
    (o.deformationTopLineSign_family_comap_deformationAction hdim B b)
    (o.deformationTopLineSign_family_deformationMap hdim B b) hΓ n

/-- `virtualComplexTopLineSign` is the multiplication of the virtual complex by the family of
signs `deformationTopLineSign`. -/
theorem virtualComplexTopLineSign_def :
    o.virtualComplexTopLineSign k n hdim hΓ B b =
      (σ.restrictAtlas t).virtualComplexLocallyConstantSmul k
        (fun I _ hJB ↦ o.deformationTopLineSign I hdim hJB b)
        (o.deformationTopLineSign_family_comap_deformationAction hdim B b)
        (o.deformationTopLineSign_family_deformationMap hdim B b) hΓ n :=
  (rfl)

/-- **The sign on the top summand.** On the summand `R_BB` of the virtual complex of
`σ.restrictAtlas t` (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), the multiplication by the
sign of `t` is the multiplication of `R_BB` by `deformationTopLineSign` on `D_(B,B,B)`. -/
@[reassoc]
theorem virtualComplexTopι_comp_virtualComplexTopLineSign :
    (σ.restrictAtlas t).virtualComplexTopι k hΓ n B ≫ o.virtualComplexTopLineSign k n hdim hΓ B b =
      (σ.restrictAtlas t).partialVirtualComplexLocallyConstantSmul k n B (subset_refl B)
          (o.deformationTopLineSign B hdim (subset_refl B) b)
          (o.deformationTopLineSign_comap_deformationAction B hdim (subset_refl B) b) ≫
        (σ.restrictAtlas t).virtualComplexTopι k hΓ n B :=
  ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexLocallyConstantSmul _ _
    (o.deformationTopLineSign_family_deformationMap hdim B b) hΓ n

open KPresheaf in
/-- **The sign of a top stratum and the inclusions of closed strata.** For `s ≤ t`, the inclusion
of closed strata `virtualComplexIicInclusion h` intertwines the multiplication of the virtual
complex of `σ.restrictAtlas s` by the pullback of the sign `deformationTopLineSign` of `t` along
`deformationIicInclusion h` with the multiplication of that of `σ.restrictAtlas t` by the sign of
`t`. -/
@[reassoc]
theorem virtualComplexIicInclusion_comp_pushforward_map_virtualComplexTopLineSign :
    σ.virtualComplexIicInclusion h k hΓ n B ≫
        (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).map
          (o.virtualComplexTopLineSign k n hdim hΓ B b) =
      (pushforward (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic s)))
          (isStratification_iff.1 σ.isStratification_baseStratum s
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas s).virtualComplexLocallyConstantSmul k
            (fun I _ hJB ↦
              (o.deformationTopLineSign I hdim hJB b).comap (σ.deformationIicInclusion h I hJB))
            (σ.comap_deformationIicInclusion_comap_deformationAction_of_invariant h k _
              (o.deformationTopLineSign_family_comap_deformationAction hdim B b))
            (σ.comap_deformationIicInclusion_deformationMap h k
              (fun I _ hJB ↦ o.deformationTopLineSign I hdim hJB b)
              (o.deformationTopLineSign_family_deformationMap hdim B b)) hΓ n) ≫
        σ.virtualComplexIicInclusion h k hΓ n B :=
  σ.virtualComplexIicInclusion_comp_pushforward_map_virtualComplexLocallyConstantSmul h k n _ _
    (o.deformationTopLineSign_family_deformationMap hdim B b) hΓ

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.Orientation

end
