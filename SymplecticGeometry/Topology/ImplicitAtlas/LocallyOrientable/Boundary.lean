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
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.Twist
import SymplecticGeometry.Analysis.InnerProductSpace.PiL2
import SymplecticGeometry.Topology.ImplicitAtlas.Boundary.Basic
import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.TransportPow
import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantGerm
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Stalk
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import TauCeti.GroupTheory.OrderOfElement.Cauchy
import TauCeti.RepresentationTheory.SignDet
import TauCeti.SetTheory.Cardinal.Finite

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
* `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_boundaryAtlas_iff`: local orientability
  of the boundary atlas, stated with the action `boundaryAct` of `Γ_I` on `∂X_I`.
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
* `IsLocallyOrientable.stalkAction_regZeroSetOrientationEquivariantStructure`, in the same
  namespace: the same fact for the equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular
  zero set `Z_I` (`regZeroSetOrientationEquivariantStructure`), whose stalks each stabilizer
  fixes, through `stalkAction_regZeroSetOrientationEquivariantStructure_eq_id_iff`, which reads
  the action of a stabilizer on such a stalk as `φ ↦ σ_g ∘ φ ∘ τ(g⁻¹)` with
  `SymplecticGeometry.EquivariantStructure.twist_stalkAction_eq_id_iff`.
* `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_iff_stalk`: over a nontrivial
  commutative ring `k` in which the orders of the groups `Γ_α` are units, the predicate is
  equivalent to that triviality of the stabilizer action, Pardon's condition. The converse uses
  `Representation.forall_comp_baseChange_orientation_eq_iff` (an endomorphism fixed by the
  orientation twist is a sign) and
  `TauCeti.ImplicitAtlas.orientationTransport_eq_id_of_isUnit_orderOf` (an orientation transport
  that is trivial over `k` is trivial, when the order of the group element is a unit of `k`).
* `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_iff_stalkAction`: under the same
  hypotheses on `k`, the predicate holds exactly when every stabilizer acts by the identity on
  the stalks of the equivariant sheaf `regZeroSetOrientationEquivariantStructure`.
* `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_invariant_section`: under the same
  hypotheses on `k`, an atlas is locally orientable if each of these sheaves has a
  `Γ_I`-invariant section over `Z_I` whose germs span the stalks: the step from the
  orientations of Pardon's Proposition 9.2.6 (iii) to local orientability, in the proof of
  Theorem 9.2.10 there.
* `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_forall_eq_one` and
  `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_of_subsingleton`: an atlas whose
  stabilizers at regular zeros are trivial, in particular one with trivial isotropy groups, is
  locally orientable.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definitions 4.1.1 and 4.1.2, §A.6, Proposition 9.2.6
  and Theorem 9.2.10.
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
the orders of the groups `Γ_α` are units in `k` (`isLocallyOrientable_iff_stalk`); over the zero
ring Pardon's condition always holds.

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

/-- Tau Ceti's local orientability of the boundary atlas `𝒜.boundaryAtlas`, stated with the
action `𝒜.boundaryAct` of `Γ_I` on `∂X_I`: at every regular zero `x ∈ ∂X_I`, each `g ∈ Γ_I`
fixing `x` acts on `Hₙ(∂X_I, ∂X_I ∖ {x}; ℤ)`, `n = d - 1 + dim E_I`, by the sign of the
determinant of its action on `E_I`. -/
theorem isLocallyOrientable_boundaryAtlas_iff
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} :
    𝒜.boundaryAtlas.IsLocallyOrientable ↔
      ∀ (I : Finset A) (x : 𝒜.boundary I), (x : T I) ∈ 𝒜.regLocus I →
        (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I →
        ∀ (g : (α : I) → Γ α) (hg : 𝒜.boundaryAct I g x = x) (n : ℕ),
          (n : ℤ) = d - 1 + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ) →
          localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) (𝒜.boundaryAct I g).toContinuousMap
              (Homeomorph.preimage_singleton_subset_of_apply_eq hg) n =
            (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) :
              ℤ) • 𝟙 _ := by
  simp only [ImplicitAtlas.isLocallyOrientable_iff, regLocus_boundaryAtlas, mem_preimage,
    mem_kuranishiZeroSet_boundaryAtlas, boundaryAct_def]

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
  · exact ImplicitAtlas.restrictAct_apply_eq_self_iff.1 hg

/-- An atlas with boundary with trivial isotropy groups is locally orientable. -/
theorem isLocallyOrientable_of_subsingleton [∀ α, Subsingleton (Γ α)]
    (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) : 𝒜.IsLocallyOrientable :=
  isLocallyOrientable_of_forall_eq_one fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _

/-- **The stabilizer action on the stalks of the orientation sheaf of `X_I^reg`.** In a locally
orientable atlas with boundary, let `x` be a regular zero of `X_I`, on the boundary `∂X_I` or off
it, and `g ∈ Γ_I` an element fixing `x`. Then the endomorphism `regLocusStalkMap k x g hg` of
the stalk at `x` of the orientation sheaf of `X_I^reg` (for the charts `regLocusChartedSpace I`,
with coefficients in a commutative ring `k`) that `g` induces is multiplication by the sign of
the determinant of the action of `g` on `E_I`. -/
theorem IsLocallyOrientable.stalkMap_eq_sign_smul
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} (h : 𝒜.IsLocallyOrientable)
    (k : Type w) [CommRing k] {I : Finset A} (x : 𝒜.regLocus I)
    (hx₀ : (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I) (g : (α : I) → Γ α)
    (hg : act I g x = x) :
    𝒜.regLocusStalkMap k x g hg =
      ((SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ) :
        k) • 𝟙 _ := by
  by_cases hxb : (x : T I) ∈ 𝒜.boundary I
  · -- on the boundary, through the boundary atlas
    have hxreg : (⟨x, hxb⟩ : 𝒜.boundary I) ∈ 𝒜.boundaryAtlas.regLocus I := by
      rw [regLocus_boundaryAtlas]
      exact x.property
    have hn := 𝒜.boundaryAtlas.nonneg_of_mem_regLocus hxreg
    exact 𝒜.regLocusStalkMap_eq_intCast_smul_of_mem_boundary k x hxb g hg
      (n := (d - 1 + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat) (by omega)
      (isLocallyOrientable_boundaryAtlas_iff.1 h.boundaryAtlas I _ x.property hx₀ g
        (𝒜.boundaryAct_apply_eq_self_iff.2 hg) _ (by omega))
  · -- off the boundary
    have hn := 𝒜.nonneg_of_mem_regLocus x.property
    exact 𝒜.regLocusStalkMap_eq_intCast_smul k x hxb g hg
      (n := (d + ∑ α ∈ I, (Module.finrank ℝ (E α) : ℤ)).toNat) (by omega)
      (h.localHomologyMap_eq x.property hxb hx₀ hg (by omega))

/-- **The stabilizers fix the stalks of `o_(X_I^reg) ⊗ o_(E_I)^∨`.** In a locally orientable
atlas with boundary, let `x` be a regular zero of `X_I` and `g ∈ Γ_I` an element fixing `x`. Let
`σ_g = regLocusStalkMap k x g hg` be the endomorphism of the stalk at `x` of the orientation
sheaf of `X_I^reg` (for the charts `regLocusChartedSpace I`, with coefficients in a commutative
ring `k`) that `g` induces, and `τ` the action of `Γ_I` on the orientation line `k ⊗ o_(E_I)` of
`E_I`. Then every `k`-linear map `φ` from that orientation line to the stalk satisfies
`σ_g ∘ φ ∘ τ(g⁻¹) = φ`: `g` fixes `φ` for the action of the twist by the orientation line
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
      k ⊗[ℤ] orientationModule ((α : I) → E α) →ₗ[k]
        (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk x) :
    letI := 𝒜.regLocusChartedSpace I
    (𝒜.regLocusStalkMap k x g hg).hom ∘ₗ φ ∘ₗ
      ((Representation.externalPi fun α : I ↦ ρ α).orientation).baseChange k g⁻¹ = φ := by
  let := 𝒜.regLocusChartedSpace I
  refine (Representation.forall_comp_baseChange_orientation_eq_iff _ _ g).2 ?_ φ
  rw [h.stalkMap_eq_sign_smul k x hx₀ g hg, ModuleCat.hom_smul, ModuleCat.hom_id,
    Int.cast_smul_eq_zsmul]

/-- **Local orientability is Pardon's condition on the stalks.** Let `k` be a nontrivial
commutative ring in which the orders of the groups `Γ_α` are units. An atlas with boundary is
locally orientable if and only if, for every regular zero `x` of `X_I` and every `g ∈ Γ_I` fixing
`x`, every `k`-linear map `φ` from the orientation line `k ⊗ o_(E_I)` to the stalk at `x` of the
orientation sheaf of `X_I^reg` (for the charts `regLocusChartedSpace I`) satisfies
`σ_g ∘ φ ∘ τ(g⁻¹) = φ`, where `σ_g` is the endomorphism of the stalk induced by `g` and `τ` the
action of `Γ_I` on the orientation line. In other words, each stabilizer fixes the stalk at `x`
of `o_(X_I^reg) ⊗ o_(E_I)^∨`: this is Pardon's definition (Definition 4.1.2).

The forward direction holds over every commutative ring
(`IsLocallyOrientable.stalkMap_comp_baseChange_orientation_eq`). The hypotheses on `k` are needed
for the converse: over the zero ring the stalk condition always holds, and over a ring in which
`2 = 0` it cannot tell a sign from its opposite. For the converse, the stalk condition says that
`σ_g` is multiplication by the sign of the determinant
(`Representation.forall_comp_baseChange_orientation_eq_iff`), so that the integer
by which the orientation transport of `g` acts on the integral local homology becomes `1` in
`k`; since the order of `g` is a unit of `k`, that integer is `1`
(`ImplicitAtlas.orientationTransport_eq_id_of_isUnit_orderOf`).

Milestone: *Virtual orientation sheaf* (`2JTFD`, `TRYF2@1`), the definition of local
orientability. -/
theorem isLocallyOrientable_iff_stalk {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
    (k : Type w) [CommRing k] [Nontrivial k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) :
    𝒜.IsLocallyOrientable ↔
      ∀ (I : Finset A) (x : 𝒜.regLocus I), (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I →
        ∀ (g : (α : I) → Γ α) (hg : act I g x = x)
          (φ : letI := 𝒜.regLocusChartedSpace I
            k ⊗[ℤ] orientationModule ((α : I) → E α) →ₗ[k]
              (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk x),
          letI := 𝒜.regLocusChartedSpace I
          (𝒜.regLocusStalkMap k x g hg).hom ∘ₗ φ ∘ₗ
            ((Representation.externalPi fun α : I ↦ ρ α).orientation).baseChange k g⁻¹ = φ := by
  refine ⟨fun h I x hx₀ g hg φ ↦ h.stalkMap_comp_baseChange_orientation_eq k x hx₀ g hg φ,
    fun H ↦ ?_⟩
  -- the order of every element of `Γ_I` is a unit of `k`
  have hord : ∀ {I : Finset A} (g : (α : I) → Γ α), IsUnit (orderOf g : k) := fun {I} g ↦
    TauCeti.isUnit_natCard_iff_forall_isUnit_orderOf.1
      (TauCeti.isUnit_natCard_pi_iff.2 fun α : I ↦ hΓ α) g
  -- if `g` acts on the stalk by the image of `s * t`, `s` the sign of its determinant on `E_I`,
  -- then the stalk condition says that the image of `t` acts trivially
  have key : ∀ {I : Finset A} (x : 𝒜.regLocus I), (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I →
      ∀ (g : (α : I) → Γ α) (hg : act I g x = x) (t : ℤ),
        letI := 𝒜.regLocusChartedSpace I
        𝒜.regLocusStalkMap k x g hg =
          ((SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) *
            t : ℤ) : k) • 𝟙 _ →
        ∀ v : (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk x,
          (t : k) • v = v := by
    intro I x hx₀ g hg t hst v
    let := 𝒜.regLocusChartedSpace I
    set s : ℤ :=
      (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ)
    have hss : s * s = 1 := Representation.sign_det_mul_self _ g
    have hv := LinearMap.congr_fun
      ((Representation.forall_comp_baseChange_orientation_eq_iff _ _ g).1 (H I x hx₀ g hg)) v
    rw [hst, ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
      LinearMap.smul_apply, LinearMap.id_apply] at hv
    calc (t : k) • v = ((s * (s * t) : ℤ) : k) • v := by rw [← mul_assoc, hss, one_mul]
      _ = s • (((s * t : ℤ) : k) • v) := by rw [Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul]
      _ = v := by rw [hv, smul_smul, hss, one_smul]
  refine ⟨fun I x hx hxb hx₀ g hg n hn ↦ ?_,
    ImplicitAtlas.isLocallyOrientable_iff_orientationTransport_eq_id.2
      fun I x hx hx₀ g hg n hn ↦ ?_⟩
  · -- off the boundary, through the manifold interior of `X_I^reg`
    rw [← ImplicitAtlas.orientationTransport_eq_id_iff ρ hg n]
    let := 𝒜.regLocusChartedSpace I
    set 𝓘 := modelWithCornersHalfSpaceOrSelf.{w} (𝒜.regLocusDim I)
    let x' : 𝒜.regLocus I := ⟨x, hx⟩
    have hint : x' ∈ 𝓘.interior (𝒜.regLocus I) := by rw [interior_regLocus]; exact hxb
    let y : 𝓘.interior (𝒜.regLocus I) := ⟨x', hint⟩
    have hemb : Topology.IsOpenEmbedding (fun z : 𝓘.interior (𝒜.regLocus I) ↦ (z.val : T I)) :=
      (𝒜.isOpen_regLocus I).isOpenEmbedding_subtypeVal.comp
        (𝓘.isOpen_interior_of_finiteDimensional _).isOpenEmbedding_subtypeVal
    have hdim : Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin (𝒜.regLocusDim I)))) = n := by
      have := 𝒜.nonneg_of_mem_regLocus hx
      rw [Module.finrank_ulift_euclideanSpace_fin, regLocusDim_def]
      omega
    let i : localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} n ≅ ModuleCat.of ℤ (ULift.{w} ℤ) :=
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ)) hemb y n).symm ≪≫
      localHomologySingletonIso _ (chartAt _ y) (mem_chart_source _ y) hdim
    have := nontrivial_stalk_orientationSheaf_halfSpaceOrSelf k (N := 𝒜.regLocusDim I) x'
    refine ImplicitAtlas.orientationTransport_eq_id_of_isUnit_orderOf ρ hg i (hord g)
      fun t ht ↦ key x' hx₀ g hg t ?_
    refine 𝒜.regLocusStalkMap_eq_intCast_smul k x' hxb g hg hn ?_
    rw [mul_smul, ← ht, ImplicitAtlas.orientationTransport_def, smul_smul,
      Representation.sign_det_mul_self, one_smul]
  · -- on the boundary, through the boundary atlas
    have hreg : (x : T I) ∈ 𝒜.regLocus I := by rw [regLocus_boundaryAtlas] at hx; exact hx
    let x' : 𝒜.regLocus I := ⟨x, hreg⟩
    have hg' : act I g x' = x' :=
      (ImplicitAtlas.restrictAct_apply_eq_self_iff.1 hg :)
    obtain ⟨n', hn', e, hxe⟩ := 𝒜.boundaryAtlas.exists_openPartialHomeomorph_of_mem_regLocus hx
    have hdim : n = Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n'))) := by
      rw [Module.finrank_ulift_euclideanSpace_fin]; omega
    let i : localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} n ≅ ModuleCat.of ℤ (ULift.{w} ℤ) :=
      localHomologySingletonIso _ (e.transHomeomorph Homeomorph.ulift.{w}.symm) hxe hdim.symm
    let := 𝒜.regLocusChartedSpace I
    have := nontrivial_stalk_orientationSheaf_halfSpaceOrSelf k (N := 𝒜.regLocusDim I) x'
    refine ImplicitAtlas.orientationTransport_eq_id_of_isUnit_orderOf ρ hg i (hord g)
      fun t ht ↦ key x' (𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 hx₀) g hg' t ?_
    refine 𝒜.regLocusStalkMap_eq_intCast_smul_of_mem_boundary k x' x.property g hg' hn ?_
    simp only [boundaryAct_def]
    rw [mul_smul, ← ht, ImplicitAtlas.orientationTransport_def, smul_smul,
      Representation.sign_det_mul_self, one_smul]

end ImplicitAtlasWithBoundary

/-- An implicit atlas without boundary is locally orientable as an atlas with (empty) boundary
exactly when it is locally orientable in Tau Ceti's sense: off the empty boundary the two
conditions are the same, and the boundary atlas has empty thickenings. -/
@[simp]
theorem ImplicitAtlas.isLocallyOrientable_toImplicitAtlasWithBoundary_iff
    (𝒜 : ImplicitAtlas Γ E ρ T act X d) :
    𝒜.toImplicitAtlasWithBoundary.IsLocallyOrientable ↔ 𝒜.IsLocallyOrientable := by
  rw [ImplicitAtlasWithBoundary.isLocallyOrientable_iff]
  simp only [ImplicitAtlas.regLocus_toImplicitAtlasWithBoundary,
    ImplicitAtlas.kuranishi_toImplicitAtlasWithBoundary,
    ImplicitAtlas.boundary_toImplicitAtlasWithBoundary, notMem_empty, not_false_eq_true,
    forall_const]
  refine ⟨fun h ↦ ImplicitAtlas.isLocallyOrientable_iff.2 h.1,
    fun h ↦ ⟨ImplicitAtlas.isLocallyOrientable_iff.1 h, ?_⟩⟩
  exact ImplicitAtlas.isLocallyOrientable_iff.2 fun I x ↦ by simpa using x.property

/-! ### The stalks of the equivariant sheaf on the regular zero set

The sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of `regZeroSetOrientationEquivariantStructure` takes its
coefficients in a ring `k` in the universe of `A`, `E` and `X`, so this section fixes that
universe. -/

section RegZeroSet

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}

namespace ImplicitAtlasWithBoundary

/-- **The stabilizer action on the stalks of `o_(X_I^reg) ⊗ o_(E_I)^∨`.** Let `g ∈ Γ_I` fix a
point `z` of the regular zero set `Z_I`. Then `g` acts by the identity on the stalk at `z` of the
equivariant sheaf `regZeroSetOrientationEquivariantStructure 𝒜 k I` if and only if every
`k`-linear map `φ` from the orientation line `k ⊗ o_(E_I)` to the stalk at `z` of the
orientation sheaf of `X_I^reg` satisfies `σ_g ∘ φ ∘ τ(g⁻¹) = φ`, where `σ_g` is the endomorphism
`regLocusStalkMap k z g _` of that stalk induced by `g` and `τ` the action of `Γ_I` on the
orientation line. This holds for every atlas with boundary, over every commutative ring `k`. -/
theorem stalkAction_regZeroSetOrientationEquivariantStructure_eq_id_iff (k : Type w) [CommRing k]
    {I : Finset A} {g : (α : I) → Γ α} {z : TopCat.of (𝒜.regZeroSet I)}
    (hg : TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
      (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) g z = z) :
    (𝒜.regZeroSetOrientationEquivariantStructure k I).stalkAction hg = 𝟙 _ ↔
      ∀ φ : letI := 𝒜.regLocusChartedSpace I
          k ⊗[ℤ] orientationModule ((α : I) → E α) →ₗ[k]
            (orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk z.val,
        letI := 𝒜.regLocusChartedSpace I
        (𝒜.regLocusStalkMap k z.val g (𝒜.regLocusAct_apply_eq_self_iff.1
            (TopCat.restrictAction_apply_eq_self_iff.1 hg))).hom ∘ₗ φ ∘ₗ
          ((Representation.externalPi fun α : I ↦ ρ α).orientation).baseChange k g⁻¹ = φ := by
  let := 𝒜.regLocusChartedSpace I
  have hr := EquivariantStructure.stalkPullbackIso_hom_comp_restrict_stalkAction
    (𝒜.regLocusOrientationSheafEquivariantStructure k I) (𝒜.regZeroSet I)
    (𝒜.mapsTo_regLocusAct_regZeroSet I) hg
  rw [← Iso.eq_inv_comp, stalkAction_regLocusOrientationSheafEquivariantStructure] at hr
  rw [regZeroSetOrientationEquivariantStructure_def]
  refine (EquivariantStructure.twist_stalkAction_eq_id_iff _ _ hg).trans ?_
  set P := TopCat.Sheaf.stalkPullbackIso (ModuleCat.{w} k)
    (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) z
  -- the maps to the stalk of the restricted sheaf are those to the stalk upstairs, through `P`;
  -- the closing terms see the base point `subtypeVal z` of `P` as `z.val`, which `rw` cannot
  refine ⟨fun H φ ↦ ?_, fun H φ ↦ ?_⟩
  · have h := H ((ModuleCat.ofHom φ : ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)) ⟶
      ModuleCat.of k ((orientationSheaf k (𝒜.regLocus I)
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
          (TopCat.ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) z))) ≫ P.hom)
    rw [hr, Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc, ← Category.assoc,
      cancel_mono] at h
    have h' := congrArg ModuleCat.Hom.hom h
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp] at h'
    exact h'
  · have h := H (φ ≫ P.inv).hom
    rw [hr, ← cancel_mono P.inv]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine ModuleCat.hom_ext (Eq.trans ?_ h)
    rw [ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_comp, ModuleCat.hom_ofHom]
    rfl

/-- **Stabilizers fix the stalks of `o_(X_I^reg) ⊗ o_(E_I)^∨`.** In a locally
orientable atlas with boundary, an element `g ∈ Γ_I` that fixes a point `z` of the regular zero
set `Z_I` acts by the identity on the stalk at `z` of the equivariant sheaf
`regZeroSetOrientationEquivariantStructure 𝒜 k I`, over every commutative ring `k`. -/
theorem IsLocallyOrientable.stalkAction_regZeroSetOrientationEquivariantStructure
    (h : 𝒜.IsLocallyOrientable) (k : Type w) [CommRing k] {I : Finset A} {g : (α : I) → Γ α}
    {z : TopCat.of (𝒜.regZeroSet I)}
    (hg : TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
      (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) g z = z) :
    (𝒜.regZeroSetOrientationEquivariantStructure k I).stalkAction hg = 𝟙 _ :=
  (stalkAction_regZeroSetOrientationEquivariantStructure_eq_id_iff k hg).2
    (h.stalkMap_comp_baseChange_orientation_eq k z.val (𝒜.mem_regZeroSet.1 z.property) g _)

/-- **Local orientability is the triviality of the stabilizers on the stalks of
`o_(X_I^reg) ⊗ o_(E_I)^∨`.** Let `k` be a nontrivial commutative ring in which the orders of the
groups `Γ_α` are units. An atlas with boundary is locally orientable if and only if, for every
`I`, every element `g ∈ Γ_I` that fixes a point `z` of the regular zero set `Z_I` acts by the
identity on the stalk at `z` of the equivariant sheaf
`regZeroSetOrientationEquivariantStructure 𝒜 k I`. This is `isLocallyOrientable_iff_stalk` read
on that sheaf, through `stalkAction_regZeroSetOrientationEquivariantStructure_eq_id_iff`. -/
theorem isLocallyOrientable_iff_stalkAction (k : Type w) [CommRing k] [Nontrivial k]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) :
    𝒜.IsLocallyOrientable ↔
      ∀ (I : Finset A) (g : (α : I) → Γ α) (z : TopCat.of (𝒜.regZeroSet I))
        (hg : TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
          (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) g z = z),
        (𝒜.regZeroSetOrientationEquivariantStructure k I).stalkAction hg = 𝟙 _ := by
  refine ⟨fun h I g z hg ↦ h.stalkAction_regZeroSetOrientationEquivariantStructure k hg,
    fun H ↦ (isLocallyOrientable_iff_stalk k hΓ).2 fun I x hx₀ g hg ↦ ?_⟩
  have hgz : TopCat.restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I)
      (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) g ⟨x, 𝒜.mem_regZeroSet.2 hx₀⟩ =
        ⟨x, 𝒜.mem_regZeroSet.2 hx₀⟩ :=
    TopCat.restrictAction_apply_eq_self_iff.2 (𝒜.regLocusAct_apply_eq_self_iff.2 hg)
  exact (stalkAction_regZeroSetOrientationEquivariantStructure_eq_id_iff k hgz).1 (H I g _ hgz)

/-- **Local orientability from invariant generating sections.** Let `k` be a nontrivial
commutative ring in which the orders of the groups `Γ_α` are units. Suppose that for every `I`
the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of `regZeroSetOrientationEquivariantStructure 𝒜 k I` has a
section `s I` over the whole regular zero set `Z_I` (the preimage of the regular footprint `V_I`
under `regZeroSetFootprint I`) that is invariant under `Γ_I` and whose germ at every point of
`Z_I` spans the stalk there. Then the atlas is locally orientable: a stabilizer of a point fixes
the germ of `s I` there, which spans the stalk, so it acts by the identity on the stalk
(`EquivariantStructure.stalkAction_eq_id_of_span_germ_eq_top`), and
`isLocallyOrientable_iff_stalkAction` applies. -/
theorem isLocallyOrientable_of_invariant_section (k : Type w) [CommRing k] [Nontrivial k]
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (s : ∀ I : Finset A, (𝒜.regZeroSetOrientationEquivariantStructure k I).invariantSubmodule
      (TopCat.ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) ⊤)
    (hs : ∀ (I : Finset A) (z : TopCat.of (𝒜.regZeroSet I)),
      (k ∙ TopCat.Presheaf.germ (TopCat.Sheaf.presheaf (𝒜.regZeroSetTwistedOrientationSheaf k I))
          ((TopologicalSpace.Opens.map (TopCat.ofHom (𝒜.regZeroSetFootprint I))).obj ⊤) z trivial
          (s I)) = ⊤) :
    𝒜.IsLocallyOrientable :=
  (isLocallyOrientable_iff_stalkAction k hΓ).2 fun I _ z hg ↦
    (𝒜.regZeroSetOrientationEquivariantStructure k I).stalkAction_eq_id_of_span_germ_eq_top
      (TopCat.ofHom (𝒜.regZeroSetFootprint I)) (𝒜.regZeroSetFootprint_restrictAction I) (V := ⊤) hg
      trivial (s I).property (hs I z)

end ImplicitAtlasWithBoundary

end RegZeroSet

end TauCeti
