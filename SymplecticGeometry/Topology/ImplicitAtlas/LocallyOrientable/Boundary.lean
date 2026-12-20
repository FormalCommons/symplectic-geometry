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
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Boundary.OrientationSheaf
import TauCeti.Algebra.Category.ModuleCat.End
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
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
* `TauCeti.ImplicitAtlasWithBoundary.isLocallyOrientable_iff_stalk`: over a nontrivial
  commutative ring `k` in which the orders of the groups `Γ_α` are units, the predicate is
  equivalent to that triviality of the stabilizer action, Pardon's condition. The converse uses
  `Representation.eq_sign_det_smul_of_forall_comp_baseChange_orientation_eq` (an endomorphism
  fixed by the orientation twist is a sign) and
  `TauCeti.ImplicitAtlas.orientationTransport_eq_id_of_isUnit_orderOf` (an orientation transport
  that is trivial over `k` is trivial, when the order of the group element is a unit of `k`).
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

/-- **An endomorphism fixed by the orientation twist is a sign.** Let `σ` be an endomorphism of a
module `S` over a commutative ring `k`, and `g` an element of a group `G` with a real
representation `ρ` on `V`, of finite dimension. If `σ ∘ φ ∘ τ(g⁻¹) = φ` for every `k`-linear map `φ`
from the orientation line `k ⊗ o_V` to `S`, where `τ` is the action on the orientation line,
then `σ` is multiplication by the sign of the determinant of `g` on `V`. -/
theorem Representation.eq_sign_det_smul_of_forall_comp_baseChange_orientation_eq
    {G : Type*} [Group G] {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (ρ : Representation ℝ G V) {k : Type*} [CommRing k] {S : Type*}
    [AddCommGroup S] [Module k S] (σ : S →ₗ[k] S) (g : G)
    (h : ∀ φ : k ⊗[ℤ] TauCeti.orientationModule V →ₗ[k] S,
      σ ∘ₗ φ ∘ₗ ρ.orientation.baseChange k g⁻¹ = φ) :
    σ = (SignType.sign (LinearMap.det (ρ g)) : ℤ) • LinearMap.id := by
  have hs : (SignType.sign (LinearMap.det (ρ g)) : ℤ) *
      SignType.sign (LinearMap.det (ρ g⁻¹)) = 1 := by
    rw [← Representation.sign_det_mul, mul_inv_cancel]
    simp
  ext v
  -- evaluate at the generator `1 ⊗ o` the map that sends it to `v`
  have hv := LinearMap.congr_fun
    (h (((TauCeti.dualOrientationModuleEquiv V k).symm 1).smulRight v))
    (1 ⊗ₜ TauCeti.orientationModuleBasis V ())
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    Representation.baseChange_orientation_eq_sign_det_smul, LinearMap.smul_apply,
    LinearMap.id_apply, map_zsmul, LinearMap.smulRight_apply,
    TauCeti.dualOrientationModuleEquiv_symm_apply_tmul, one_smul, map_zsmul] at hv
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  conv_rhs => rw [← hv]
  rw [smul_smul, hs, one_smul]

namespace TauCeti

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}

omit [DecidableEq A] [∀ α, FiniteDimensional ℝ (E α)] [∀ I, T2Space (T I)] in
/-- **An orientation transport that is trivial over `k` is trivial.** Let
`g ∈ Γ_I` fix a point `x` of `X_I` at which the integral local homology in degree `n` is a copy
of `ULift ℤ`, so that the orientation transport of `g` is multiplication by an integer `t`. If the
order of `g` is a unit in a commutative ring `k`, and the image of `t` in `k` acts trivially on a
nontrivial `k`-module, then the orientation transport of `g` is the identity.

Indeed `t ^ orderOf g = 1`, so `t = ±1`; if `t = -1`, the order of `g` is even, so `2` is a unit
in `k`, which rules out `-v = v` for `v ≠ 0`. -/
theorem ImplicitAtlas.orientationTransport_eq_id_of_isUnit_orderOf
    {k : Type*} [CommRing k] {M : Type*} [AddCommGroup M] [Module k M] [Nontrivial M]
    {I : Finset A} {g : (α : I) → Γ α} {x : T I} (hg : act I g x = x) {n : ℕ}
    (i : localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} n ≅ ModuleCat.of ℤ (ULift.{w} ℤ))
    (hk : IsUnit (orderOf g : k))
    (h : ∀ t : ℤ, ImplicitAtlas.orientationTransport ρ g hg n = t • 𝟙 _ →
      ∀ v : M, (t : k) • v = v) :
    ImplicitAtlas.orientationTransport ρ g hg n = 𝟙 _ := by
  obtain ⟨t, ht, -⟩ := i.existsUnique_eq_zsmul_id_of_uliftInt
    (ImplicitAtlas.orientationTransport ρ g hg n)
  -- the transport along `g ^ j` is multiplication by `t ^ j`
  have hpow : ∀ j : ℕ, ∃ hj : act I (g ^ j) x = x,
      ImplicitAtlas.orientationTransport ρ (g ^ j) hj n = t ^ j • 𝟙 _ := by
    intro j
    induction j with
    | zero =>
      have h1 : act I 1 x = x := by simp
      exact ⟨(pow_zero g).symm ▸ h1, by
        rw [ImplicitAtlas.orientationTransport_congr ρ (pow_zero g),
          ImplicitAtlas.orientationTransport_one, pow_zero, one_smul]⟩
    | succ j ih =>
      obtain ⟨hj, hj'⟩ := ih
      have hmul := Homeomorph.map_mul_apply_eq hj hg
      refine ⟨(pow_succ' g j).symm ▸ hmul, ?_⟩
      rw [ImplicitAtlas.orientationTransport_congr ρ (pow_succ' g j),
        ← ImplicitAtlas.orientationTransport_comp ρ hj hg, hj', ht, Preadditive.zsmul_comp,
        Category.id_comp, smul_smul, pow_succ]
  obtain ⟨hm, hm'⟩ := hpow (orderOf g)
  rw [ImplicitAtlas.orientationTransport_congr ρ (pow_orderOf_eq_one g),
    ImplicitAtlas.orientationTransport_one] at hm'
  obtain ⟨c, -, hc⟩ := i.existsUnique_eq_zsmul_id_of_uliftInt
    (𝟙 (localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} n))
  have htm : t ^ orderOf g = 1 := by
    rw [hc _ hm', hc 1 (one_smul ℤ _).symm]
  have hunit : IsUnit t := IsUnit.of_mul_eq_one (t ^ (orderOf g - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos g), htm])
  rcases Int.isUnit_iff.1 hunit with rfl | rfl
  · rw [ht, one_smul]
  · -- `t = -1` makes the order of `g` even, so `2` is a unit of `k`
    exfalso
    have h2 : IsUnit (2 : k) := by
      obtain ⟨m, hm⟩ := even_iff_two_dvd.1 ((neg_one_pow_eq_one_iff_even (by decide)).1 htm)
      exact isUnit_of_dvd_unit ⟨(m : k), by rw [hm, Nat.cast_mul, Nat.cast_ofNat]⟩ hk
    obtain ⟨v, hv⟩ := exists_ne (0 : M)
    have hv' := h (-1) ht v
    rw [Int.cast_neg, Int.cast_one, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul k v,
      h2.smul_eq_zero] at hv'
    exact hv hv'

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

/-- **The stabilizers fix the stalks of `o_(X_I^reg) ⊗ o_(E_I)^∨`.** In a locally orientable
atlas with boundary, let `x` be a regular zero of `X_I` and `g ∈ Γ_I` an element fixing `x`. Let
`σ_g` be the endomorphism of the stalk at `x` of the orientation sheaf of `X_I^reg` (for the
charts `regLocusChartedSpace I`, with coefficients in a commutative ring `k`) that `g` induces,
and `τ` the action of `Γ_I` on the orientation line `k ⊗ o_(E_I)` of `E_I`. Then every `k`-linear
map `φ` from that orientation line to the stalk satisfies `σ_g ∘ φ ∘ τ(g⁻¹) = φ`: `g` fixes `φ`
for the action of the twist by the orientation line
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
    ((orientationSheafStalkIsoOfIsHomeomorph k
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
        (ImplicitAtlas.restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I g).toContinuousMap
        (Homeomorph.isHomeomorph _) x).hom ≫
      eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
        (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg)))).hom ∘ₗ φ ∘ₗ
      ((Representation.externalPi fun α : I ↦ ρ α).orientation).baseChange k g⁻¹ = φ := by
  let := 𝒜.regLocusChartedSpace I
  have hsign : (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) :
      ℤ) * SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g⁻¹)) =
        1 := by
    rw [← Representation.sign_det_mul, mul_inv_cancel]
    simp
  rw [h.stalkMap_eq_sign_smul k x hx₀ g hg, Representation.baseChange_orientation_eq_sign_det_smul,
    ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_comp, LinearMap.id_comp,
    LinearMap.comp_smul, LinearMap.comp_id, Int.cast_smul_eq_zsmul, smul_smul, hsign, one_smul]

open ImplicitAtlasWithBoundary renaming
orientationSheafStalkIsoOfIsHomeomorph_restrictAct_hom_comp_eqToHom_eq_intCast_smul_of_mem_boundary
  → stalkMap_eq_intCast_smul_of_mem_boundary in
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
(`Representation.eq_sign_det_smul_of_forall_comp_baseChange_orientation_eq`), so that the integer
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
          ((orientationSheafStalkIsoOfIsHomeomorph k
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
              (ImplicitAtlas.restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I g).toContinuousMap
              (Homeomorph.isHomeomorph _) x).hom ≫
            eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
                (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
              (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg)))).hom ∘ₗ φ ∘ₗ
            ((Representation.externalPi fun α : I ↦ ρ α).orientation).baseChange k g⁻¹ = φ := by
  refine ⟨fun h I x hx₀ g hg φ ↦ h.stalkMap_comp_baseChange_orientation_eq k x hx₀ g hg φ,
    fun H ↦ ?_⟩
  -- the order of every element of `Γ_I` is a unit of `k`
  have hord : ∀ {I : Finset A} (g : (α : I) → Γ α), IsUnit (orderOf g : k) := fun g ↦ by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (orderOf_dvd_natCard g)) ?_
    rw [Nat.card_pi, Nat.cast_prod]
    exact Finset.prod_induction _ IsUnit (fun _ _ ↦ IsUnit.mul) isUnit_one fun α _ ↦ hΓ α
  -- if `g` acts on the stalk by the image of `s * t`, `s` the sign of its determinant on `E_I`,
  -- then the stalk condition says that the image of `t` acts trivially
  have key : ∀ {I : Finset A} (x : 𝒜.regLocus I), (x : T I) ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I →
      ∀ (g : (α : I) → Γ α) (hg : act I g x = x) (t : ℤ),
        letI := 𝒜.regLocusChartedSpace I
        ((orientationSheafStalkIsoOfIsHomeomorph k
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))
            (ImplicitAtlas.restrictAct act 𝒜.regLocus 𝒜.act_mem_regLocus I g).toContinuousMap
            (Homeomorph.isHomeomorph _) x).hom ≫
          eqToHom (congrArg (orientationSheaf k (𝒜.regLocus I)
              (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk
            (Subtype.ext ((ImplicitAtlas.coe_restrictAct_apply _ _).trans hg))) =
          ((SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) *
            t : ℤ) : k) • 𝟙 _) →
        ∀ v : (orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).presheaf.stalk x,
          (t : k) • v = v := by
    intro I x hx₀ g hg t hst v
    let := 𝒜.regLocusChartedSpace I
    set s : ℤ :=
      (SignType.sign (LinearMap.det (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ)
    have hss : s * s = 1 := Representation.sign_det_mul_self _ g
    have hv := LinearMap.congr_fun
      (Representation.eq_sign_det_smul_of_forall_comp_baseChange_orientation_eq _ _ g
        (H I x hx₀ g hg)) v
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
      rw [finrank_ulift, finrank_euclideanSpace_fin, regLocusDim_def]
      omega
    let i : localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} n ≅ ModuleCat.of ℤ (ULift.{w} ℤ) :=
      (localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ)) hemb y n).symm ≪≫
      eqToIso (congrArg (localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {y}) hdim.symm) ≪≫
      singularHomologyComplSingletonFinrankIso _ (chartAt _ y) (mem_chart_source _ y)
    have := nontrivial_stalk_orientationSheaf_halfSpaceOrSelf k (N := 𝒜.regLocusDim I) x'
    refine ImplicitAtlas.orientationTransport_eq_id_of_isUnit_orderOf hg i (hord g)
      fun t ht ↦ key x' hx₀ g hg t ?_
    refine 𝒜.orientationSheafStalkIsoOfIsHomeomorph_restrictAct_hom_comp_eqToHom_eq_intCast_smul
      k x' hxb g hg hn ?_
    rw [mul_smul, ← ht, ImplicitAtlas.orientationTransport_def, smul_smul,
      Representation.sign_det_mul_self, one_smul]
  · -- on the boundary, through the boundary atlas
    have hreg : (x : T I) ∈ 𝒜.regLocus I := by rw [regLocus_boundaryAtlas] at hx; exact hx
    let x' : 𝒜.regLocus I := ⟨x, hreg⟩
    have hg' : act I g x' = x' := by
      rw [← ImplicitAtlas.coe_restrictAct_apply (hC := 𝒜.act_mem_boundary)]
      exact congrArg Subtype.val hg
    obtain ⟨n', hn', e, hxe⟩ := 𝒜.boundaryAtlas.exists_openPartialHomeomorph_of_mem_regLocus hx
    have hdim : n = Module.finrank ℝ (ULift.{w} (EuclideanSpace ℝ (Fin n'))) := by
      rw [finrank_ulift, finrank_euclideanSpace_fin]; omega
    let i : localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x} n ≅ ModuleCat.of ℤ (ULift.{w} ℤ) :=
      eqToIso (congrArg (localHomology (ModuleCat.of ℤ (ULift.{w} ℤ)) {x}) hdim) ≪≫
        singularHomologyComplSingletonFinrankIso _ (e.transHomeomorph Homeomorph.ulift.{w}.symm)
          hxe
    let := 𝒜.regLocusChartedSpace I
    have := nontrivial_stalk_orientationSheaf_halfSpaceOrSelf k (N := 𝒜.regLocusDim I) x'
    refine ImplicitAtlas.orientationTransport_eq_id_of_isUnit_orderOf hg i (hord g)
      fun t ht ↦ key x' (𝒜.mem_kuranishiZeroSet_boundaryAtlas.1 hx₀) g hg' t ?_
    refine stalkMap_eq_intCast_smul_of_mem_boundary 𝒜 k x' x.property g hg' hn ?_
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
  simp only [ImplicitAtlas.toCore_toImplicitAtlasWithBoundary,
    ImplicitAtlas.boundary_toImplicitAtlasWithBoundary, notMem_empty, not_false_eq_true,
    forall_const]
  refine ⟨fun h ↦ ImplicitAtlas.isLocallyOrientable_iff.2 h.1,
    fun h ↦ ⟨ImplicitAtlas.isLocallyOrientable_iff.1 h, ?_⟩⟩
  exact ImplicitAtlas.isLocallyOrientable_iff.2 fun I x ↦ by simpa using x.property

end TauCeti
