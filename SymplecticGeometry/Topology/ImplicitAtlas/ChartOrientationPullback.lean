/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
public import SymplecticGeometry.Topology.Sheaves.Equivariant.PullbackInvariantPushforward
import TauCeti.SetTheory.Cardinal.Finite

/-!
# The chart orientation sheaf pulled back to the regular zeros

Let `𝒜` be an implicit atlas with boundary, `k` a commutative ring and `I` a finite set of
indices. The orientation sheaf `𝓛_I = chartOrientationSheaf 𝒜 k I` of the chart at `I` is the
sheaf on the regular footprint `V_I` of the `Γ_I`-invariant sections of the pushforward, along the
footprint map `p : Z_I → V_I` (`TauCeti.ImplicitAtlas.Core.regZeroSetFootprint`), of the
`Γ_I`-equivariant sheaf `𝓕_I = o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zero set `Z_I`
(`TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure`).

When the atlas is locally orientable and the orders of the groups `Γ_α` are units in `k`, the
pullback `p^* 𝓛_I` is `𝓕_I`. This is the general isomorphism
`SymplecticGeometry.EquivariantStructure.pullbackInvariantPushforwardIso` for the action of
`Γ_I` on `Z_I` and the map `p`, whose hypotheses the atlas gives:

* `p` is open (`TauCeti.ImplicitAtlas.Core.isOpenMap_regZeroSetFootprint`), constant on orbits
  (`regZeroSetFootprint_restrictAction`), and its fibres are orbits
  (`exists_restrictAction_eq_of_regZeroSetFootprint_eq`);
* the order of a stabilizer divides that of `Γ_I`, which is a unit
  (`isUnit_natCard_stabilizer_regZeroSet`);
* a stabilizer acts on the stalks of `𝓕_I` by the identity
  (`IsLocallyOrientable.stalkAction_regZeroSetOrientationEquivariantStructure`, in
  `SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary` with the rest of the
  API of local orientability).

## Main definitions and results

* `TauCeti.ImplicitAtlasWithBoundary.chartOrientationSheafPullbackIso`: the isomorphism
  `p^* 𝓛_I ≅ 𝓕_I`, with `chartOrientationSheafPullbackIso_def` and
  `chartOrientationSheafPullbackIso_hom`;
* `stalkFunctor_map_chartOrientationSheafPullbackIso_hom_stalkPullbackIso_hom_germ`: on germs it
  sends the germ at `p y` of a section `t` of `𝓛_I` to the germ at `y` of `t`, read as an
  invariant section of `𝓕_I` over `p⁻¹ V`;
* `isHom_chartOrientationSheafPullbackIso_hom`: it commutes with the action of `Γ_I`, for the
  structure `SymplecticGeometry.EquivariantStructure.pullbackTrivial` on the pullback.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions
  4.1.1–4.1.3 and A.6.2.
-/

public section

noncomputable section

open CategoryTheory Opposite TopCat TopologicalSpace TensorProduct SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} (k : Type w) [CommRing k]

variable (𝒜)

/-- If the order of every group `Γ_α` is a unit in `k`, then so is the order of the stabilizer
in `Γ_I` of every point of the regular zero set `Z_I`, which divides that of `Γ_I`. -/
theorem isUnit_natCard_stabilizer_regZeroSet (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))
    (I : Finset A) (y : TopCat.of (𝒜.regZeroSet I)) :
    IsUnit (Nat.card {g : (α : I) → Γ α // restrictAction (Y := TopCat.of (𝒜.regLocus I))
      (𝒜.regLocusAct I) (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) g y = y} : k) := by
  let H := (MulAction.stabilizer
    (TopCat.of (𝒜.regZeroSet I) ≃ₜ TopCat.of (𝒜.regZeroSet I)) y).comap
      (restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I))
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast ?_)
    (TauCeti.isUnit_natCard_pi_iff.2 fun α : I ↦ hΓ α)
  -- membership in `H` is `g • y = y` for the action of homeomorphisms by evaluation, which is
  -- the condition of the subtype by definition
  exact Subgroup.card_subgroup_dvd_card H

/-- **The chart orientation sheaf pulled back to the regular zeros.** For a locally orientable
atlas with boundary and a commutative ring `k` in which the order of every group `Γ_α` is a
unit, the pullback of the orientation sheaf `chartOrientationSheaf 𝒜 k I` of the chart at `I`
along the footprint map `Z_I → V_I` is isomorphic to the sheaf
`o_(X_I^reg) ⊗ o_(E_I)^∨` of `regZeroSetOrientationEquivariantStructure 𝒜 k I` on the regular
zero set `Z_I`. Its forward map is the adjoint of the inclusion of the invariant sections into
the pushforward (`chartOrientationSheafPullbackIso_hom`). -/
def chartOrientationSheafPullbackIso (h : 𝒜.IsLocallyOrientable)
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (I : Finset A) :
    (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).obj (𝒜.chartOrientationSheaf k I) ≅
      (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I) :=
  (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso
      (eqToIso (𝒜.chartOrientationSheaf_def k I)) ≪≫
    (𝒜.regZeroSetOrientationEquivariantStructure k I).pullbackInvariantPushforwardIso _
      (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.isOpenMap_regZeroSetFootprint I)
      (fun _ _ hyz ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hyz)
      (𝒜.isUnit_natCard_stabilizer_regZeroSet k hΓ I)
      fun hg ↦ h.stalkAction_regZeroSetOrientationEquivariantStructure k hg

/-- `chartOrientationSheafPullbackIso` is the image under the pullback functor of
`eqToIso (chartOrientationSheaf_def …)`, followed by
`SymplecticGeometry.EquivariantStructure.pullbackInvariantPushforwardIso`. -/
theorem chartOrientationSheafPullbackIso_def (h : 𝒜.IsLocallyOrientable)
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (I : Finset A) :
    𝒜.chartOrientationSheafPullbackIso k h hΓ I =
      (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).mapIso
          (eqToIso (𝒜.chartOrientationSheaf_def k I)) ≪≫
        (𝒜.regZeroSetOrientationEquivariantStructure k I).pullbackInvariantPushforwardIso _
          (𝒜.regZeroSetFootprint_restrictAction I) (𝒜.isOpenMap_regZeroSetFootprint I)
          (fun _ _ hyz ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hyz)
          (𝒜.isUnit_natCard_stabilizer_regZeroSet k hΓ I)
          fun hg ↦ h.stalkAction_regZeroSetOrientationEquivariantStructure k hg :=
  (rfl)

/-- The forward map of `chartOrientationSheafPullbackIso` is the adjoint
`SymplecticGeometry.EquivariantStructure.fromPullbackInvariantPushforward` of the inclusion of the
`Γ_I`-invariant sections into the pushforward, after `chartOrientationSheaf_def`. -/
theorem chartOrientationSheafPullbackIso_hom (h : 𝒜.IsLocallyOrientable)
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (I : Finset A) :
    (𝒜.chartOrientationSheafPullbackIso k h hΓ I).hom =
      (Sheaf.pullback _ (ofHom (𝒜.regZeroSetFootprint I))).map
          (eqToHom (𝒜.chartOrientationSheaf_def k I)) ≫
        (𝒜.regZeroSetOrientationEquivariantStructure k I).fromPullbackInvariantPushforward _
          (𝒜.regZeroSetFootprint_restrictAction I) := by
  rw [chartOrientationSheafPullbackIso_def, Iso.trans_hom,
    EquivariantStructure.pullbackInvariantPushforwardIso_hom, Functor.mapIso_hom, eqToIso.hom]

open EquivariantStructure in
/-- **The chart isomorphism on germs.** Through `TopCat.Sheaf.stalkPullbackIso`, the map of
`chartOrientationSheafPullbackIso` on the stalks at a point `y` of `Z_I` sends the germ at the
footprint `p y` of a section `t` of `chartOrientationSheaf 𝒜 k I` over `V` to the germ at `y` of
`t`, read (`chartOrientationSheaf_def`,
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`) as a `Γ_I`-invariant
section of `o_(X_I^reg) ⊗ o_(E_I)^∨` over `p⁻¹ V`. -/
theorem stalkFunctor_map_chartOrientationSheafPullbackIso_hom_stalkPullbackIso_hom_germ
    (h : 𝒜.IsLocallyOrientable) (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) {I : Finset A}
    (V : Opens (TopCat.of (𝒜.footprint I))) (y : TopCat.of (𝒜.regZeroSet I))
    (hy : ofHom (𝒜.regZeroSetFootprint I) y ∈ V)
    (t : (𝒜.chartOrientationSheaf k I).obj.obj (op V)) :
    (Presheaf.stalkFunctor _ y).map (𝒜.chartOrientationSheafPullbackIso k h hΓ I).hom.hom
        ((Sheaf.stalkPullbackIso (ModuleCat k) (ofHom (𝒜.regZeroSetFootprint I))
          (𝒜.chartOrientationSheaf k I) y).hom
            ((𝒜.chartOrientationSheaf k I).presheaf.germ V _ hy t)) =
      (TopCat.Sheaf.presheaf ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I))).germ
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj V) y (Opens.mem_map.2 hy)
        ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv _
          (𝒜.regZeroSetFootprint_restrictAction I) V
            ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app (op V) t) :
          ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
              (𝒜.regZeroSetOrientationSheaf k I)).obj.obj
            (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj V))) := by
  rw [chartOrientationSheafPullbackIso_hom]
  -- the sheaf `chartOrientationSheaf 𝒜 k I` is the sheaf of invariant sections only through
  -- `chartOrientationSheaf_def`, so generalize it to substitute the equation
  revert t
  generalize 𝒜.chartOrientationSheaf_def k I = e
  revert e
  generalize 𝒜.chartOrientationSheaf k I = F
  rintro rfl t
  simpa using
    stalkFunctor_map_fromPullbackInvariantPushforward_stalkPullbackIso_hom_germ
      (𝒜.regZeroSetOrientationEquivariantStructure k I) _
      (𝒜.regZeroSetFootprint_restrictAction I) V y hy t

/-- **The chart isomorphism is equivariant.** The forward map of
`chartOrientationSheafPullbackIso` commutes with the action of `Γ_I`, for the equivariant
structure `SymplecticGeometry.EquivariantStructure.pullbackTrivial` on the pullback of
`chartOrientationSheaf 𝒜 k I`, which comes from the trivial action on `V_I`, and
`regZeroSetOrientationEquivariantStructure 𝒜 k I` on `Z_I`. The inverse is equivariant by
`SymplecticGeometry.EquivariantStructure.IsHom.inv`. -/
theorem isHom_chartOrientationSheafPullbackIso_hom (h : 𝒜.IsLocallyOrientable)
    (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (I : Finset A) :
    EquivariantStructure.IsHom
      (EquivariantStructure.pullbackTrivial (𝒜.chartOrientationSheaf k I) _
        (𝒜.regZeroSetFootprint_restrictAction I))
      (𝒜.regZeroSetOrientationEquivariantStructure k I)
      (𝒜.chartOrientationSheafPullbackIso k h hΓ I).hom := by
  rw [chartOrientationSheafPullbackIso_hom]
  -- as above, generalize the sheaf to substitute `chartOrientationSheaf_def`
  generalize 𝒜.chartOrientationSheaf_def k I = e
  revert e
  generalize 𝒜.chartOrientationSheaf k I = F
  rintro rfl
  simpa using EquivariantStructure.isHom_fromPullbackInvariantPushforward
    (𝒜.regZeroSetOrientationEquivariantStructure k I) _ (𝒜.regZeroSetFootprint_restrictAction I)

end TauCeti.ImplicitAtlasWithBoundary

end
