/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.BaseChangeIsoUnit
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Slice.LocallyConstant
import SymplecticGeometry.CategoryTheory.Sites.LocallyConstant.Ihom
import SymplecticGeometry.GroupTheory.GroupAction.Hom
import SymplecticGeometry.Topology.Sheaves.Equivariant.InvariantGerm
import SymplecticGeometry.Topology.Sheaves.Equivariant.LocallyConstant
import TauCeti.Algebra.Module.Equiv.SpanSingleton

/-!
# Local constancy and generators of the chart orientation sheaf

Let `𝒜` be an implicit atlas with boundary, `k` a commutative ring and `I` a finite set of
indices. The orientation sheaf `𝓛_I = chartOrientationSheaf 𝒜 k I` of the chart at `I` is the
sheaf on the regular footprint `V_I` of the `Γ_I`-invariant sections of the pushforward, along the
footprint map `p : Z_I → V_I`, of the `Γ_I`-equivariant sheaf `𝓕_I = o_(X_I^reg) ⊗ o_(E_I)^∨` on
the regular zero set `Z_I`. This file shows that `𝓛_I` is locally constant with value `k` when
the atlas is locally orientable:

* the restriction `regZeroSetOrientationSheaf 𝒜 k I` of the orientation sheaf of `X_I^reg` to
  `Z_I` is locally constant with value `k`
  (`SymplecticGeometry.isLocallyConstantIn_pullback_orientationSheaf`);
* the twist by the orientation line `k ⊗ o_(E_I)` keeps this, since that line is isomorphic to
  the unit of `ModuleCat k` (`TauCeti.baseChangeOrientationModuleIsoUnit`,
  `CategoryTheory.Sheaf.IsLocallyConstantIn.sheafCompose_ihom`), so `𝓕_I` is locally constant
  with value `k` for every atlas
  (`isLocallyConstantIn_sheafCompose_ihom_regZeroSetOrientationSheaf`);
* the footprint map is open (`TauCeti.ImplicitAtlas.Core.isOpenMap_regZeroSetFootprint`) and onto
  (`TauCeti.ImplicitAtlas.Core.surjective_regZeroSetFootprint`), its fibres are `Γ_I`-orbits
  (`exists_restrictAction_eq_of_regZeroSetFootprint_eq`), `Z_I` is Hausdorff and `Γ_I` finite,
  and for a locally orientable atlas the stabilizers act on the stalks of `𝓕_I` by the identity
  (`IsLocallyOrientable.stalkAction_regZeroSetOrientationEquivariantStructure`). So the sheaf of
  invariant sections is locally constant
  (`SymplecticGeometry.EquivariantStructure.isLocallyConstantIn_invariantPushforward`).

Without local orientability, a section `t` of `𝓛_I` still freely generates its stalks when,
read as an invariant section of `𝓕_I`, its germs span the stalks of `𝓕_I`
(`bijective_smul_germ_chartOrientationSheaf`). Since the stalks of `𝓕_I` are free of rank one, a
spanning germ is a free generator (`LinearEquiv.bijective_toSpanSingleton_of_span_eq_top`); the
stabilizers fix it, so act on the stalks of `𝓕_I` by the identity
(`SymplecticGeometry.EquivariantStructure.stalkAction_eq_id_of_span_germ_eq_top`), and then the
stalk of `𝓛_I` at `p z` is that of `𝓕_I` at `z`, with the same germ
(`SymplecticGeometry.EquivariantStructure.bijective_smul_germ_invariantPushforward_iff`). This is
the step of Pardon's proof of Theorem 9.2.10 where invariant sections over `Z_I` that generate
the stalks give generators of the chart orientation sheaves.

Nothing is asked of the orders of the groups `Γ_α` in `k`.

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.chartOrientationSheaf_isLocallyConstant`:
  for a locally orientable atlas, the chart orientation sheaf `𝓛_I` is locally constant with
  value `k`.
* `isLocallyConstantIn_sheafCompose_ihom_regZeroSetOrientationSheaf`, in the same namespace: the
  sheaf `𝓕_I` on `Z_I` is locally constant with value `k`, for every atlas.
* `TauCeti.ImplicitAtlasWithBoundary.bijective_smul_germ_chartOrientationSheaf`: a section of
  `𝓛_I` whose germs, read in `𝓕_I`, span the stalks of `𝓕_I` freely generates the stalks of `𝓛_I`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definitions 3.2.1
  (implicit atlases with boundary), 4.1.1 (the orientation line of a real vector space), 4.1.2
  (locally orientable implicit atlases) and 4.1.3 (the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the
  regular zeros of `s_I`, to which the virtual orientation sheaf pulls back), Definition A.6.2
  (the orientation sheaf of a manifold), and the proof of Theorem 9.2.10 (generators of the chart
  orientation sheaves from invariant sections over the regular zeros).
-/

public section

open CategoryTheory Opposite TopCat TopologicalSpace TensorProduct SymplecticGeometry

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type w} [TopologicalSpace X] {bd : Set X} {d : ℤ} (k : Type w) [CommRing k]

/-- **The twisted orientation sheaf on the regular zeros is locally constant.** For an implicit
atlas with boundary `𝒜` and a commutative ring `k`, the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of
`regZeroSetOrientationEquivariantStructure 𝒜 k I` on the regular zero set `Z_I` is locally
constant with value `k`. No local orientability is needed. -/
theorem isLocallyConstantIn_sheafCompose_ihom_regZeroSetOrientationSheaf
    (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (I : Finset A) :
    ((sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
        (𝒜.regZeroSetOrientationSheaf k I)).IsLocallyConstantIn
      (Opens.grothendieckTopology (TopCat.of (𝒜.regZeroSet I)))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  have hZ : (𝒜.regZeroSetOrientationSheaf k I).IsLocallyConstantIn
      (Opens.grothendieckTopology (TopCat.of (𝒜.regZeroSet I)))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
    let := 𝒜.regLocusChartedSpace I
    rw [regZeroSetOrientationSheaf_def]
    exact isLocallyConstantIn_pullback_orientationSheaf k _ (𝒜.regZeroSet I)
  exact hZ.sheafCompose_ihom (baseChangeOrientationModuleIsoUnit ((α : I) → E α) k)

/-- **The chart orientation sheaf is locally constant.** For a locally orientable implicit atlas
with boundary `𝒜` and a commutative ring `k`, the orientation sheaf `chartOrientationSheaf 𝒜 k I`
of the chart at `I`, on the regular footprint `V_I`, is locally constant with value `k`. -/
theorem IsLocallyOrientable.chartOrientationSheaf_isLocallyConstant
    {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} (h : 𝒜.IsLocallyOrientable) (I : Finset A) :
    (𝒜.chartOrientationSheaf k I).IsLocallyConstantIn
      (Opens.grothendieckTopology (TopCat.of (𝒜.footprint I)))
      (ObjectProperty.singleton (ModuleCat.of k k)).isoClosure := by
  rw [chartOrientationSheaf_def]
  exact EquivariantStructure.isLocallyConstantIn_invariantPushforward _ _ _
    (𝒜.isOpenMap_regZeroSetFootprint I) (𝒜.surjective_regZeroSetFootprint I)
    (fun _ _ hyz ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hyz)
    (fun hg ↦ h.stalkAction_regZeroSetOrientationEquivariantStructure k hg)
    (isLocallyConstantIn_sheafCompose_ihom_regZeroSetOrientationSheaf k 𝒜 I)

open EquivariantStructure in
/-- **A section with spanning germs freely generates the stalks of the chart orientation
sheaf.** Let `𝒜` be an implicit atlas with boundary, `k` a commutative ring, `V` open in the
regular footprint `V_I` and `t` a section of `chartOrientationSheaf 𝒜 k I` over `V`. Read `t`
(`chartOrientationSheaf_def`,
`SymplecticGeometry.EquivariantStructure.invariantPushforwardObjEquiv`) as a `Γ_I`-invariant
section of `o_(X_I^reg) ⊗ o_(E_I)^∨` over the preimage `p⁻¹ V` of `V` under the footprint map
`p : Z_I → V_I`, and assume that its germ at every point of `p⁻¹ V` spans the stalk there. Then
at every point `x` of `V`, `c ↦ c • t_x` is a bijection from `k` onto the stalk of
`chartOrientationSheaf 𝒜 k I` at `x`. Neither local orientability nor anything about the orders
of the groups `Γ_α` in `k` is assumed. -/
theorem bijective_smul_germ_chartOrientationSheaf
    (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) {I : Finset A}
    (V : Opens (TopCat.of (𝒜.footprint I))) (t : (𝒜.chartOrientationSheaf k I).obj.obj (op V))
    (ht : ∀ (z : TopCat.of (𝒜.regZeroSet I)) (hz : ofHom (𝒜.regZeroSetFootprint I) z ∈ V),
      (k ∙ (TopCat.Sheaf.presheaf ((sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
            (𝒜.regZeroSetOrientationSheaf k I))).germ
        ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj V) z (Opens.mem_map.2 hz)
        ((𝒜.regZeroSetOrientationEquivariantStructure k I).invariantPushforwardObjEquiv _
          (𝒜.regZeroSetFootprint_restrictAction I) V
            ((eqToHom (𝒜.chartOrientationSheaf_def k I)).hom.app (op V) t) :
          ((sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).obj
              (𝒜.regZeroSetOrientationSheaf k I)).obj.obj
            (op ((Opens.map (ofHom (𝒜.regZeroSetFootprint I))).obj V)))) = ⊤)
    (x : TopCat.of (𝒜.footprint I)) (hx : x ∈ V) :
    Function.Bijective fun c : k ↦ c • (𝒜.chartOrientationSheaf k I).presheaf.germ V x hx t := by
  obtain ⟨z, rfl⟩ := 𝒜.surjective_regZeroSetFootprint I x
  -- upstairs, the stalk at `z` is free of rank one, so the spanning germ is a free generator
  obtain ⟨U, hzU, u, hu⟩ := (Sheaf.isLocallyConstantIn_iff_forall_exists_bijective_smul_germ _).1
    (isLocallyConstantIn_sheafCompose_ihom_regZeroSetOrientationSheaf k 𝒜 I) z
  have hgen := (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ _) (hu z hzU)).symm
    |>.bijective_toSpanSingleton_of_span_eq_top (ht z hx)
  -- the stabilizer of `z` fixes the spanning germ of an invariant section, so acts trivially
  have hstab {g : (α : I) → Γ α}
      (hg : restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I) g z = z) :
      (𝒜.regZeroSetOrientationEquivariantStructure k I).stalkAction hg = 𝟙 _ :=
    (𝒜.regZeroSetOrientationEquivariantStructure k I).stalkAction_eq_id_of_span_germ_eq_top _
      (𝒜.regZeroSetFootprint_restrictAction I) hg (Opens.mem_map.2 hx) (Subtype.property _)
      (ht z hx)
  rw [← Function.Bijective.bijective_smul_map_iff (ConcreteCategory.bijective_of_isIso
      ((Presheaf.stalkFunctor _ (𝒜.regZeroSetFootprint I z)).map
        (eqToHom (𝒜.chartOrientationSheaf_def k I)).hom)),
    Presheaf.stalkFunctor_map_germ_apply]
  -- `exact` and not `rw`: the target has the footprint map and the sheaf of invariant sections
  -- as themselves, the lemma has them through `ofHom` and `TopCat.Sheaf.presheaf`
  exact (bijective_smul_germ_invariantPushforward_iff _ _ _ (𝒜.isOpenMap_regZeroSetFootprint I)
    (fun _ _ hyz ↦ 𝒜.exists_restrictAction_eq_of_regZeroSetFootprint_eq hyz) hstab V hx _).2 hgen

end TauCeti.ImplicitAtlasWithBoundary

end
