/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationLineSplitting
public import TauCeti.Algebra.Group.Pi.Finset
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Cross.OrientationModule
import SymplecticGeometry.RepresentationTheory.Pi.External
import TauCeti.Algebra.Module.Equiv.Basic

/-!
# Relabelling the orientation line of `E_I` along an embedding of indices

Let `ρ α` be real representations of groups `Γ α` on finite-dimensional normed spaces `E α`,
indexed by `α : A`, and `f : A' ↪ A` an embedding. The relabelling of an implicit atlas along `f`
has, at a finite `I ⊆ A'`, the obstruction space `∏_(α ∈ I) E_(f α)` with the action of
`∏_(α ∈ I) Γ_(f α)`, while the atlas has at `f I` the space `E_(f I) = ∏_(α ∈ f I) E_α` with the
action of `Γ_(f I)`. This file compares their orientation lines.

* `Representation.orientationPiFinsetMap`: the identification
  `k ⊗ o(∏_(α ∈ I) E_(f α)) ≃ k ⊗ o(E_(f I))`, the scalar extension of
  `LinearEquiv.orientationModuleEquiv` along the relabelling of coordinates
  `LinearEquiv.piFinsetMap`. It is an equivalence of representations of
  `∏_(α ∈ I) Γ_(f α)`, acting on the target through the relabelling isomorphism
  `MulEquiv.piFinsetMap Γ f I` onto `Γ_(f I)`: both actions are by the sign of a determinant, and
  the two determinants agree (`Representation.det_externalPi_piFinsetMap`).
* `Representation.orientationSplitting_trans_congr_orientationPiFinsetMap` and
  `Representation.orientationSplittingKoszul_trans_congr_orientationPiFinsetMap`: for `I ⊆ J`,
  the identifications at `I`, at `J ∖ I` and at `J` commute with the splittings
  `Representation.orientationSplitting` and `Representation.orientationSplittingKoszul` of the
  two orientation lines, once `(J ∖ I).map f` is identified with `J.map f ∖ I.map f`
  (`Finset.map_sdiff`) along `LinearEquiv.piFinsetCongr`. The Koszul signs agree since the
  relabelled products have the same dimensions.

The equivariance follows the step on determinants of Tau Ceti's
`TauCeti.ImplicitAtlas.IsLocallyOrientable.relabel`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 4.1.1 (the
  orientation line of a real vector space) and 4.1.3 (the virtual orientation sheaf, twisted by the
  orientation lines of the obstruction spaces `E_I`).
-/

public section

noncomputable section

open Module TauCeti
open scoped TensorProduct

universe w

namespace Representation

variable {A A' : Type w} {Γ : A → Type*} [∀ α, Group (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α)) (k : Type w)
  [CommRing k] (f : A' ↪ A)

/-- **The relabelling of the orientation line of `E_I` along an embedding `f : A' ↪ A`**,
`k ⊗ o(∏_(α ∈ I) E_(f α)) ≃ k ⊗ o(E_(f I))`: the scalar extension of the identification of
orientation lines along the relabelling of coordinates `LinearEquiv.piFinsetMap`. It intertwines
the action of `g ∈ ∏_(α ∈ I) Γ_(f α)` on the source with the action of its relabelling
`MulEquiv.piFinsetMap Γ f I g ∈ Γ_(f I)` on the target. -/
def orientationPiFinsetMap (I : Finset A') :
    ((externalPi fun α : I ↦ ρ (f α)).orientation.baseChange k).Equiv
      (((externalPi fun α : I.map f ↦ ρ α).orientation.baseChange k).comp
        (MulEquiv.piFinsetMap Γ f I).toMonoidHom) :=
  .mk ((LinearEquiv.piFinsetMap ℝ E f I).orientationModuleEquiv.baseChange ℤ k _ _) fun g ↦ by
    refine LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      baseChange_orientation_eq_sign_det_smul, det_externalPi_piFinsetMap ρ f I g,
      LinearMap.smul_apply, LinearMap.id_apply, map_zsmul]

/-- The relabelling of orientation lines, as a linear equivalence, is the scalar extension of the
identification of orientation lines along `LinearEquiv.piFinsetMap`. -/
theorem orientationPiFinsetMap_toLinearEquiv (I : Finset A') :
    (orientationPiFinsetMap ρ k f I).toLinearEquiv =
      (LinearEquiv.piFinsetMap ℝ E f I).orientationModuleEquiv.baseChange ℤ k _ _ :=
  (rfl)

/-- The relabelling of orientation lines is the scalar extension of the identification of
orientation lines along `LinearEquiv.piFinsetMap`. -/
theorem orientationPiFinsetMap_apply (I : Finset A')
    (y : k ⊗[ℤ] orientationModule (∀ α : I, E (f α))) :
    orientationPiFinsetMap ρ k f I y =
      (LinearEquiv.piFinsetMap ℝ E f I).orientationModuleEquiv.baseChange ℤ k _ _ y :=
  (rfl)

variable [DecidableEq A] [DecidableEq A'] {f} {I J : Finset A'}

/-- **The relabelling of orientation lines commutes with their splittings**, for `I ⊆ J`.
Splitting `k ⊗ o(∏_(α ∈ J) E_(f α))` along `I ⊆ J` and relabelling the two factors, with
`(J ∖ I).map f` read as `J.map f ∖ I.map f` along `LinearEquiv.piFinsetCongr`, agrees with
relabelling and then splitting `k ⊗ o(E_(f J))` along `f I ⊆ f J`. -/
theorem orientationSplitting_trans_congr_orientationPiFinsetMap (h : I ⊆ J) :
    (orientationSplitting (fun α ↦ ρ (f α)) k h).toLinearEquiv ≪≫ₗ
        TensorProduct.congr (orientationPiFinsetMap ρ k f I).toLinearEquiv
          ((orientationPiFinsetMap ρ k f (J \ I)).toLinearEquiv ≪≫ₗ
            (LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)
              ).orientationModuleEquiv.baseChange ℤ k _ _) =
      (orientationPiFinsetMap ρ k f J).toLinearEquiv ≪≫ₗ
        (orientationSplitting ρ k (Finset.map_subset_map.2 h)).toLinearEquiv := by
  have hX : (orientationPiFinsetMap ρ k f (J \ I)).toLinearEquiv ≪≫ₗ
      (LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)
        ).orientationModuleEquiv.baseChange ℤ k _ _ =
        (LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
          LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)
          ).orientationModuleEquiv.baseChange ℤ k _ _ := by
    rw [orientationPiFinsetMap_toLinearEquiv, LinearEquiv.orientationModuleEquiv_trans,
      LinearEquiv.baseChange_trans]
  ext y
  have hnat := LinearEquiv.congr_fun (baseChangeOrientationModuleCrossEquiv_symm_trans_congr k
    (LinearEquiv.piFinsetMap ℝ E f I)
    (LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
      LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)))
  simp only [LinearEquiv.trans_apply] at hnat
  rw [hX, orientationPiFinsetMap_toLinearEquiv, LinearEquiv.trans_apply,
    orientationSplitting_toLinearEquiv, LinearEquiv.trans_apply,
    hnat, LinearEquiv.trans_apply, orientationSplitting_toLinearEquiv, LinearEquiv.trans_apply,
    orientationPiFinsetMap_toLinearEquiv]
  congr 1
  rw [← LinearEquiv.trans_apply, ← LinearEquiv.trans_apply, ← LinearEquiv.baseChange_trans,
    ← LinearEquiv.baseChange_trans, ← LinearEquiv.orientationModuleEquiv_trans,
    ← LinearEquiv.orientationModuleEquiv_trans]
  congr 3
  refine LinearEquiv.ext fun x ↦ Prod.ext (funext fun ⟨i, hi⟩ ↦ ?_) (funext fun ⟨i, hi⟩ ↦ ?_)
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    simp [LinearEquiv.piFinsetMap_apply_mk ℝ E f _ _ ha,
      LinearEquiv.piFinsetMap_apply_mk ℝ E f _ _ (h ha)]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 (show i ∈ (J \ I).map f by rwa [Finset.map_sdiff])
    simp [LinearEquiv.piFinsetMap_apply_mk ℝ E f _ _ ha,
      LinearEquiv.piFinsetMap_apply_mk ℝ E f _ _ (Finset.mem_sdiff.1 ha).1]

/-- **The relabelling of orientation lines commutes with their Koszul-signed splittings**, for
`I ⊆ J`. Splitting `k ⊗ o(∏_(α ∈ J) E_(f α))` by `orientationSplittingKoszul` along `I ⊆ J` and
relabelling the two factors, with `(J ∖ I).map f` read as `J.map f ∖ I.map f` along
`LinearEquiv.piFinsetCongr`, agrees with relabelling and then splitting `k ⊗ o(E_(f J))` along
`f I ⊆ f J`. The two signs agree, since relabelling keeps the dimensions of the factors. -/
theorem orientationSplittingKoszul_trans_congr_orientationPiFinsetMap (h : I ⊆ J) :
    (orientationSplittingKoszul (fun α ↦ ρ (f α)) k h).toLinearEquiv ≪≫ₗ
        TensorProduct.congr
          ((orientationPiFinsetMap ρ k f (J \ I)).toLinearEquiv ≪≫ₗ
            (LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)
              ).orientationModuleEquiv.baseChange ℤ k _ _)
          (orientationPiFinsetMap ρ k f I).toLinearEquiv =
      (orientationPiFinsetMap ρ k f J).toLinearEquiv ≪≫ₗ
        (orientationSplittingKoszul ρ k (Finset.map_subset_map.2 h)).toLinearEquiv := by
  have key := LinearEquiv.congr_fun
    (orientationSplitting_trans_congr_orientationPiFinsetMap ρ k (f := f) h)
  have hI := (LinearEquiv.piFinsetMap ℝ E f I).finrank_eq
  have hJI := (LinearEquiv.piFinsetMap ℝ E f (J \ I) ≪≫ₗ
    LinearEquiv.piFinsetCongr ℝ E (Finset.map_sdiff J I)).finrank_eq
  ext y
  simp only [LinearEquiv.trans_apply] at key
  simp only [LinearEquiv.trans_apply, orientationSplittingKoszul_toLinearEquiv,
    LinearEquiv.smulOfUnit_apply, map_smul]
  rw [← key, hI, hJI]
  congr 1
  -- The exchange of the two factors is natural.
  induction (orientationSplitting (fun α ↦ ρ (f α)) k h).toLinearEquiv y using
    TensorProduct.inductionOn with
  | tmul a b => simp only [TensorProduct.comm_tmul, TensorProduct.congr_tmul]
  | add a b ha hb => simp only [map_add, ha, hb]

end Representation
