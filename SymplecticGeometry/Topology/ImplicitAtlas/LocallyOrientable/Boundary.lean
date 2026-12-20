/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.BoundaryStalk
public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.InteriorStalk
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
public import TauCeti.Topology.ImplicitAtlas.Boundary.Basic
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Basic
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Transport
import TauCeti.RepresentationTheory.SignDet

/-!
# Locally orientable implicit atlases with boundary

Tau Ceti's `TauCeti.ImplicitAtlas.IsLocallyOrientable` asks that at every regular zero `x` of
`X_I` each `g ∈ Γ_I` fixing `x` act on the local homology `Hₙ(X_I, X_I ∖ {x}; ℤ)`,
`n = d + dim E_I`, by the sign of the determinant of its action on `E_I`. For an atlas with
boundary this says nothing at a point of `∂X_I`, where that local homology vanishes. Pardon's
condition there concerns the stalk of `j_* o` for the inclusion `j` of the interior, which the
boundary map of the pair identifies, equivariantly, with the local orientation line of `∂X_I`
(the stabilizer preserves the inward direction). So this file defines local orientability of an
atlas with boundary as Tau Ceti's condition at the regular zeros off the boundary, together with
Tau Ceti's predicate for the boundary atlas `𝒜.boundaryAtlas`.

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable`: the predicate, with
  `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_iff`.
* `TauCeti.ImplicitAtlas.isLocallyOrientable_toImplicitAtlasWithBoundary_iff`: an atlas without
  boundary is locally orientable in this sense exactly when it is in Tau Ceti's.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.localHomologyMap_eq`: off the boundary,
  a stabilizer acts on the local orientation line by the sign of its determinant on `E_I`.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.boundaryAtlas`: the boundary atlas of a
  locally orientable atlas is locally orientable.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.stalkMap_eq_sign_smul`: at every
  regular zero, on the boundary or off it, a stabilizer acts on the stalk of the orientation
  sheaf of `X_I^reg`, with coefficients in any commutative ring `k`, by the sign of its
  determinant on `E_I`.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.stalkMap_comp_baseChange_orientation_eq`:
  the stabilizers fix every linear map from the orientation line `k ⊗ o_(E_I)` to such a stalk,
  for the action `φ ↦ σ_g ∘ φ ∘ τ(g⁻¹)` of the twist by the orientation line
  (`SymplecticGeometry.EquivariantStructure.twist`). This is one direction of the comparison of
  the predicate with Pardon's condition on the stalks of `o_(X_I^reg) ⊗ o_(E_I)^∨`, and holds
  over every commutative ring.
* `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_forall_eq_one` and
  `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_subsingleton`: an atlas whose
  stabilizers at regular zeros are trivial, in particular one with trivial isotropy groups, is
  locally orientable.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 4.1.1 and 4.1.2, and §A.6.
-/

public section

open CategoryTheory Set SymplecticGeometry TensorProduct

universe w

namespace TauCeti

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}

namespace ImplicitAtlasWithBoundary

/-- An implicit atlas with boundary is **locally orientable** (Pardon, Definition 4.1.2) when

* at every regular zero `x ∈ X_I^reg ∩ s_I⁻¹(0)` off the boundary `∂X_I`, every `g ∈ Γ_I` fixing
  `x` acts on the local orientation line `Hₙ(X_I, X_I ∖ {x}; ℤ)`, `n = d + dim E_I`, by the sign
  of the determinant of its action on `E_I`, as in Tau Ceti's
  `TauCeti.ImplicitAtlas.IsLocallyOrientable`; and
* the boundary atlas `𝒜.boundaryAtlas` is locally orientable in Tau Ceti's sense.

The predicate takes integral coefficients and does not depend on a ring of coefficients `k`.
Pardon's condition, the triviality of the action of the stabilizers on the stalks of
`o_(X_I^reg) ⊗ o_(E_I)^∨` with coefficients in `k`, agrees with it when `k` is nontrivial and
the orders of the groups `Γ_α` are units in `k`; over the zero ring Pardon's condition always
holds.

Milestone: *Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`), the definition of local
orientability. -/
def IsLocallyOrientable (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) : Prop :=
  (∀ (I : Finset A) (x : T I), x ∈ 𝒜.regLocus I → x ∉ 𝒜.boundary I →
    x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I →
      ∀ (g : (α : I) → Γ α) (hg : act I g x = x) (n : ℕ),
        (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) →
        localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act I g).toContinuousMap
            (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
          (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) :
            ℤ) • 𝟙 _) ∧
    𝒜.boundaryAtlas.IsLocallyOrientable

/-- The defining property of `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable`. -/
theorem isLocallyOrientable_iff {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} :
    𝒜.IsLocallyOrientable ↔
      (∀ (I : Finset A) (x : T I), x ∈ 𝒜.regLocus I → x ∉ 𝒜.boundary I →
        x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I →
          ∀ (g : (α : I) → Γ α) (hg : act I g x = x) (n : ℕ),
            (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) →
            localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act I g).toContinuousMap
                (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
              (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) :
                ℤ) • 𝟙 _) ∧
        𝒜.boundaryAtlas.IsLocallyOrientable :=
  Iff.rfl

/-- In a locally orientable atlas with boundary, an element `g` of `Γ_I` fixing a regular zero `x`
off the boundary `∂X_I` acts on the local orientation line `Hₙ(X_I, X_I ∖ {x}; ℤ)`,
`n = d + dim E_I`, by the sign of the determinant of its action on `E_I`. -/
theorem IsLocallyOrientable.localHomologyMap_eq
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} (h : 𝒜.IsLocallyOrientable) {I : Finset A}
    {x : T I} (hx : x ∈ 𝒜.regLocus I) (hxb : x ∉ 𝒜.boundary I)
    (hx₀ : x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I) {g : (α : I) → Γ α} (hg : act I g x = x)
    {n : ℕ} (hn : (n : ℤ) = d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)) :
    localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (act I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
      (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) •
        𝟙 _ :=
  (isLocallyOrientable_iff.1 h).1 I x hx hxb hx₀ g hg n hn

/-- The boundary atlas of a locally orientable atlas with boundary is locally orientable. -/
theorem IsLocallyOrientable.boundaryAtlas {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
    (h : 𝒜.IsLocallyOrientable) : 𝒜.boundaryAtlas.IsLocallyOrientable :=
  h.2

/-- An atlas with boundary whose stabilizers at regular zeros are trivial is locally orientable:
the identity acts trivially on every orientation line. -/
theorem isLocallyOrientable_of_forall_eq_one {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
    (h : ∀ (I : Finset A) (x : T I), x ∈ 𝒜.regLocus I →
      x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I → ∀ g : (α : I) → Γ α, act I g x = x → g = 1) :
    𝒜.IsLocallyOrientable := by
  refine ⟨fun I x hx _ hx₀ g hg n _ ↦ ?_, ImplicitAtlas.isLocallyOrientable_of_forall_eq_one
    fun I x hx hx₀ g hg ↦
      h I x (by simpa using hx) (𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 hx₀) g ?_⟩
  · obtain rfl := h I x hx hx₀ g hg
    exact (ImplicitAtlas.orientationTransport_eq_id_iff ρ hg n).1
      (ImplicitAtlas.orientationTransport_one ρ hg n)
  · rw [← ImplicitAtlas.coe_restrictAct_apply (hC := 𝒜.act_mem_boundary)]
    exact congrArg Subtype.val hg

/-- An atlas with boundary with trivial isotropy groups is locally orientable. -/
theorem isLocallyOrientable_of_subsingleton [∀ α, Subsingleton (Γ α)]
    (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) : 𝒜.IsLocallyOrientable :=
  isLocallyOrientable_of_forall_eq_one fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _

-- The name of the comparison on the boundary is too long to write on one line in a proof.
open ImplicitAtlasWithBoundary renaming
orientationSheafStalkIsoOfIsHomeomorph_restrictAct_hom_comp_eqToHom_eq_intCast_smul_of_mem_boundary
  → stalkMap_eq_intCast_smul_of_mem_boundary in
/-- **The stabilizer action on the stalks of the orientation sheaf of `X_I^reg`.** In a locally
orientable atlas with boundary, let `x` be a regular zero of `X_I`, on the boundary `∂X_I` or off
it, and `g ∈ Γ_I` an element fixing `x`. Then the endomorphism of the stalk at `x` of the
orientation sheaf of `X_I^reg` (for the charts `regLocusChartedSpace I`, with coefficients in a
commutative ring `k`) given by the homeomorphism by which `g` acts on `X_I^reg`, followed by the
identification of the stalks at `g x = x`, is multiplication by the sign of the determinant of
the action of `g` on `E_I`. -/
theorem IsLocallyOrientable.stalkMap_eq_sign_smul
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} (h : 𝒜.IsLocallyOrientable)
    (k : Type w) [CommRing k] {I : Finset A} (x : 𝒜.regLocus I)
    (hx₀ : (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I) (g : (α : I) → Γ α)
    (hg : act I g x = x) :
    letI := 𝒜.regLocusChartedSpace I
    (orientationSheafStalkIsoOfIsHomeomorph k (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (ImplicitAtlas.restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I g).toContinuousMap
        (Homeomorph.isHomeomorph _) x).hom ≫
      eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
        (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg))) =
      ((SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) :
        k) • 𝟙 _ := by
  by_cases hxb : (x : T I) ∈ 𝒜.boundary I
  · -- on the boundary, through the boundary atlas
    have hxreg : (⟨x, hxb⟩ : 𝒜.boundary I) ∈ 𝒜.boundaryAtlas.regLocus I := by
      rw [regLocus_boundaryAtlas]
      exact x.property
    have hn := 𝒜.boundaryAtlas.nonneg_of_mem_regLocus hxreg
    exact stalkMap_eq_intCast_smul_of_mem_boundary 𝒜 k x hxb g hg
      (n := (d - 1 + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat) (by omega)
      (h.boundaryAtlas.localHomologyMap_eq hxreg (𝒜.mem_kuranishiZeroSet_boundaryAtlas.2 hx₀)
        (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg)) (by omega))
  · -- off the boundary
    have hn := 𝒜.nonneg_of_mem_regLocus x.property
    exact 𝒜.orientationSheafStalkIsoOfIsHomeomorph_restrictAct_hom_comp_eqToHom_eq_intCast_smul
      k x hxb g hg (n := (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat) (by omega)
      (h.localHomologyMap_eq x.property hxb hx₀ hg (by omega))
end ImplicitAtlasWithBoundary

/-- An implicit atlas without boundary is locally orientable as an atlas with (empty) boundary
exactly when it is locally orientable in Tau Ceti's sense: off the empty boundary the two
conditions are the same, and the boundary atlas has empty thickenings. -/
@[simp]
theorem ImplicitAtlas.isLocallyOrientable_toImplicitAtlasWithBoundary_iff
    (𝒜 : ImplicitAtlas Γ E ρ T act X d) :
    𝒜.toImplicitAtlasWithBoundary.IsLocallyOrientable ↔ 𝒜.IsLocallyOrientable := by
  rw [ImplicitAtlasWithBoundary.isLocallyOrientable_iff]
  simp only [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary,
    ImplicitAtlas.boundary_toImplicitAtlasWithBoundary, notMem_empty, not_false_eq_true,
    forall_const]
  refine ⟨fun h ↦ ImplicitAtlas.isLocallyOrientable_iff.2 h.1,
    fun h ↦ ⟨ImplicitAtlas.isLocallyOrientable_iff.1 h, ?_⟩⟩
  exact ImplicitAtlas.isLocallyOrientable_iff.2 fun I x ↦ by simpa using x.property

end TauCeti

namespace TauCeti.ImplicitAtlasWithBoundary

/-! The orientation line `k ⊗ o_(E_I)` and the stalks of the orientation sheaf of `X_I^reg` are
modules in the same universe as `k` only when the index set and the obstruction spaces live there,
as for `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheaf`. -/

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}

/-- **The stabilizers fix the stalks of `o_(X_I^reg) ⊗ o_(E_I)^∨`.** In a locally orientable
atlas with boundary, let `x` be a regular zero of `X_I` and `g ∈ Γ_I` an element fixing `x`. Let
`σ_g` be the endomorphism of the stalk at `x` of the orientation sheaf of `X_I^reg` (for the
charts `regLocusChartedSpace I`, with coefficients in a commutative ring `k`) that `g` induces,
and `τ` the action of `Γ_I` on the orientation line `k ⊗ o_(E_I)` of `E_I`. Then every linear map
`φ` from that orientation line to the stalk satisfies `σ_g ∘ φ ∘ τ(g⁻¹) = φ`: `g` fixes `φ` for
the action of the twist by the orientation line
(`SymplecticGeometry.EquivariantStructure.twist_iso_hom_app_apply`).

This is one direction of the comparison of `IsLocallyOrientable` with Pardon's condition
(Definition 4.1.2), which asks that the stabilizers act trivially on these stalks. It needs no
hypothesis on `k`: `σ_g` and `τ(g⁻¹)` are multiplication by the signs of the determinants of the
actions of `g` and `g⁻¹` on `E_I`, whose product is `1`. -/
theorem IsLocallyOrientable.stalkMap_comp_baseChange_orientation_eq
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} (h : 𝒜.IsLocallyOrientable)
    (k : Type w) [CommRing k] {I : Finset A} (x : 𝒜.regLocus I)
    (hx₀ : (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I) (g : (α : I) → Γ α)
    (hg : act I g x = x)
    (φ : letI := 𝒜.regLocusChartedSpace I
      ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)) ⟶
        (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk x) :
    letI := 𝒜.regLocusChartedSpace I
    (φ ≫ (orientationSheafStalkIsoOfIsHomeomorph k
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (ImplicitAtlas.restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I g).toContinuousMap
        (Homeomorph.isHomeomorph _) x).hom ≫
      eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
        (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg)))).hom ∘ₗ
      ((Representation.externalPi fun α : I ↦ ρ α).orientation).baseChange k g⁻¹ = φ.hom := by
  let := 𝒜.regLocusChartedSpace I
  have hsign : (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g⁻¹)) :
      ℤ) * SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) =
        1 := by
    rw [← Representation.sign_det_mul, inv_mul_cancel, map_one, map_one, sign_one,
      SignType.coe_one]
  rw [h.stalkMap_eq_sign_smul k x hx₀ g hg, Representation.baseChange_orientation_eq_sign_det_smul,
    Linear.comp_smul, Category.comp_id, ModuleCat.hom_smul, LinearMap.comp_smul,
    LinearMap.comp_id, Int.cast_smul_eq_zsmul, smul_smul, hsign, one_smul]

end TauCeti.ImplicitAtlasWithBoundary
