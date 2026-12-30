/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Topology.ImplicitAtlas.OrientationSheaf
import SymplecticGeometry.Topology.Sheaves.Equivariant.Twist.Pullback
import SymplecticGeometry.Topology.Sheaves.Pullback.SheafComposeComparison
import SymplecticGeometry.Topology.Sheaves.Pullback.GermFamily
import SymplecticGeometry.Topology.Sheaves.Pullback.Prism
import SymplecticGeometry.Topology.Sheaves.Pullback.Transport

/-!
# The orientation sheaves of the regular zero sets along an equivariant local homeomorphism

Let `𝒜'` and `𝒜` be implicit atlases with boundary that share the index set `A`, the groups
`Γ_α`, the obstruction spaces `E_α` and their representations `ρ_α`, and let `I ⊆ A` be finite.
Suppose given

* a local homeomorphism `φ : X'_I^reg → X_I^reg` of the regular loci, compatible with the actions
  of `Γ_I`, where the two regular loci are charted on models
  `modelWithCornersHalfSpaceOrSelf (regLocusDim I)` of equal dimensions;
* a map `ψ : Z'_I → Z_I` of the regular zero sets that lies over `φ`.

This file compares the orientation sheaves of the regular loci, their restrictions to the regular
zero sets, and the twisted sheaves `o_(X_I^reg) ⊗ o_(E_I)^∨` of
`TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationEquivariantStructure`, each with its
equivariance for `Γ_I`. In each case the pullback of the sheaf of `𝒜` is identified with the sheaf
of `𝒜'`:

* `TauCeti.ImplicitAtlasWithBoundary.regLocusOrientationPullbackIso`: the pullback along `φ` of
  the orientation sheaf of `X_I^reg` is that of `X'_I^reg`, by
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`; its equivariance is
  `isHom_regLocusOrientationPullbackIso_hom`;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationPullbackIso`: the same for the
  restrictions `regZeroSetOrientationSheaf` to the regular zero sets, along `ψ`: the
  identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square of `φ`,
  `ψ` and the inclusions, followed by the restriction of the isomorphism above; its equivariance is
  `isHom_regZeroSetOrientationPullbackIso_hom`. It is the case of
  `regZeroSetOrientationPullbackIsoOfIso` below;
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetTwistedOrientationPullbackIso`: the same for the
  twisted sheaves, along `ψ`: the twist by `k ⊗ o(E_I)`, which is the same for both atlases, moved
  past the pullback (`TopCat.Sheaf.pullbackSheafComposeIso`), followed by the isomorphism above
  inside the twist. It is the case of `regZeroSetTwistedOrientationPullbackIsoOfIso` below with
  the identity change of the twisting line (`regZeroSetTwistedOrientationPullbackIso_eq_ofIso`),
  and so its equivariance `isHom_regZeroSetTwistedOrientationPullbackIso_hom` is a case of
  `isHom_regZeroSetTwistedOrientationPullbackIsoOfIso_hom`.

`TauCeti.ImplicitAtlasWithBoundary`
`.pullback_map_regZeroSetTwistedOrientationPullbackIso_inv_comp_regZeroSetSliceOrientationIso`
says that the last comparisons, at `I ⊆ J`, commute with the isomorphisms
`regZeroSetSliceOrientationIso` of the twisted sheaves on the slices, given a map of the regular
zeros of the slices that fits with `ψ_J` and with the footprint maps, and given the same for the
untwisted slice comparisons `regZeroSetSliceNormalOrientationIso` and
`regZeroSetOrientationPullbackIso`. It applies the transport lemma
`TopCat.Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport`
(`SymplecticGeometry.Topology.Sheaves.Pullback.Transport`) with identity changes of the twisting
lines, as
`pullback_map_regZeroSetRelabelTwistedOrientationIso_inv_comp_regZeroSetSliceOrientationIso`
(`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.SliceOrientation`) does with the
changes of lines of a relabelling.

The steps on the regular zero sets do not depend on how the comparison of the regular loci is
built, nor on the two atlases having the same index set and groups. So they are first carried out
in that generality, for atlases `𝒜'` indexed by `A'` and `𝒜` indexed by `A`, finite `I' ⊆ A'`
and `I ⊆ A`, and a homomorphism `π : Γ'_(I') →* Γ_I` of the groups along which `φ` is
equivariant:

* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetOrientationPullbackIsoOfIso`: from any comparison
  `Φ` of the orientation sheaves of the regular loci along `φ`, the comparison of their
  restrictions to the regular zero sets along `ψ`; it is equivariant along `π` when `Φ` is
  (`isHom_regZeroSetOrientationPullbackIsoOfIso_hom`), and for families `φ t`, `ψ t`, `Φ t`
  over a topological space of parameters, its germs are locally constant in `t` when those of
  `Φ t` are (`eventually_germ_regZeroSetOrientationPullbackIsoOfIso_eq`, from
  `TopCat.Sheaf.eventually_germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_eq`);
* `TauCeti.ImplicitAtlasWithBoundary.regZeroSetTwistedOrientationPullbackIsoOfIso`: from any
  comparison `Ψ` of those restrictions and any isomorphism `L` of the twisting lines that
  intertwines the actions along `π`, the comparison of the twisted sheaves; it is equivariant along
  `π` when `Ψ` is and `ψ` is equivariant along `π`
  (`isHom_regZeroSetTwistedOrientationPullbackIsoOfIso_hom`).

The open embeddings of the regular loci of a summand into those of a union of atlases and of a
shrinking into the atlas it shrinks, both through the maps of thickenings of
`SymplecticGeometry.Topology.ImplicitAtlas.ThickeningMap.Orientation`, are cases of the
comparisons along a local homeomorphism that the library uses. The relabelling of
an atlas (`SymplecticGeometry.Topology.ImplicitAtlas.RegZeroSetRelabel.Orientation`) is a case of
the general ones, with `π` the relabelling `MulEquiv.piFinsetMap` of the groups, `Φ` its own
comparison of the regular loci and `L` the relabelling of the orientation lines.

The three comparisons compose along local homeomorphisms `φ₀ : X''_I^reg → X'_I^reg` and
`φ : X'_I^reg → X_I^reg`, with maps `ψ₀` and `ψ` of the regular zero sets over them: the
comparison along a composite is the identification `TopCat.Sheaf.pullbackCompIsoOfEq` of the
pullback along it with the iterated pullback, followed by the pullback along `φ₀` (or `ψ₀`) of the
comparison along `φ` (or `ψ`) and by the comparison along `φ₀` (or `ψ₀`). Along the identity each
comparison is `TopCat.Sheaf.pullbackIdIso`:

* `regLocusOrientationPullbackIso_comp` and `regLocusOrientationPullbackIso_id`, from those of
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`;
* `regZeroSetOrientationPullbackIso_comp` and `regZeroSetOrientationPullbackIso_id`, through
  `regZeroSetOrientationPullbackIsoOfIso_comp`, the composition law of the restrictions of any
  comparisons of the regular loci;
* `regZeroSetTwistedOrientationPullbackIso_comp` and `regZeroSetTwistedOrientationPullbackIso_id`.

For families `φ_t`, `ψ_t` indexed by a topological space,
`eventually_regZeroSetTwistedOrientationPullbackIso_germ_eq` says, for one section `s` of the
twisted sheaf, that if the germs of the images of the sections `s l` under
`regZeroSetOrientationPullbackIso` along `ψ_t` do not change for `t` near `t₀`, then neither does
that of the image of `s` under `regZeroSetTwistedOrientationPullbackIso`. Its hypothesis has the
shape of the conclusion of `eventually_germ_regZeroSetOrientationPullbackIsoOfIso_eq`, which
comes with a neighbourhood of `t₀` for each section separately. It is a case of
`TopCat.Sheaf.eventually_germ_pullbackSheafComposeComparison_comp_map_ihom_eq`
(`SymplecticGeometry.Topology.Sheaves.Pullback.SheafComposeComparison`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3
  (the `Γ_I`-equivariant sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` on the regular zeros of `s_I`) and
  Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory TopCat SymplecticGeometry
open scoped TensorProduct

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

/-! ### From a comparison of the regular loci, along a homomorphism of the groups

In this section the two atlases may have different index sets and groups: `𝒜'` is indexed by `A'`
and `𝒜` by `A`, and `π : Γ'_(I') →* Γ_I` relates the groups at finite `I' ⊆ A'` and `I ⊆ A`. Any
equivariant comparison `Φ` of the orientation sheaves of the regular loci along `φ`, and any
equivariant change `L` of the twisting lines, give the comparisons of the restrictions to the
regular zero sets and of the twisted sheaves, with their equivariance. -/

section OfIso

variable {A' A : Type w} [DecidableEq A'] [DecidableEq A]
  {Γ' : A' → Type*} [∀ α, Group (Γ' α)] [∀ α, Finite (Γ' α)]
  {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E' : A' → Type w} [∀ α, NormedAddCommGroup (E' α)] [∀ α, NormedSpace ℝ (E' α)]
  [∀ α, FiniteDimensional ℝ (E' α)] {ρ' : ∀ α, Representation ℝ (Γ' α) (E' α)}
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T' : Finset A' → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act' : ∀ I : Finset A', ((α : I) → Γ' α) →* (T' I ≃ₜ T' I)}
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X' X : Type w} [TopologicalSpace X'] [TopologicalSpace X] {bd' : Set X'} {bd : Set X}
  {d' d : ℤ} (𝒜' : ImplicitAtlasWithBoundary Γ' E' ρ' T' act' X' bd' d')
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) [CommRing k]
  {I' : Finset A'} {I : Finset A} {φ : C(𝒜'.regLocus I', 𝒜.regLocus I)}
  {ψ : C(𝒜'.regZeroSet I', 𝒜.regZeroSet I)}
  (hψ : ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I')) ≫ ofHom φ =
    ofHom ψ ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))

/-- **The orientation sheaves of the regular zero sets from a comparison of the regular loci.**
For a map `φ : X'_(I')^reg → X_I^reg` of the regular loci, a map `ψ : Z'_(I') → Z_I` of the
regular zero sets over it (`hψ`), and an isomorphism `Φ : φ^* o_(X_I^reg) ≅ o_(X'_(I')^reg)` of
the orientation sheaves, the pullback along `ψ` of the restriction `regZeroSetOrientationSheaf` to
`Z_I` of the orientation sheaf of `X_I^reg` is isomorphic to the restriction to `Z'_(I')` of that
of `X'_(I')^reg`: the identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around
the square `hψ`, followed by the restriction of `Φ` to `Z'_(I')`. -/
def regZeroSetOrientationPullbackIsoOfIso
    (Φ : letI := 𝒜'.regLocusChartedSpace I'
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom φ)).obj
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
        orientationSheaf k (𝒜'.regLocus I')
          (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I'))) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I' :=
  letI := 𝒜.regLocusChartedSpace I
  (Sheaf.pullbackCompIsoOfComm _ hψ).symm.app
      (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≪≫
    (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I')))).mapIso Φ

theorem regZeroSetOrientationPullbackIsoOfIso_def
    (Φ : letI := 𝒜'.regLocusChartedSpace I'
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom φ)).obj
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
        orientationSheaf k (𝒜'.regLocus I')
          (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I'))) :
    𝒜'.regZeroSetOrientationPullbackIsoOfIso 𝒜 k hψ Φ =
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullbackCompIsoOfComm _ hψ).symm.app
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≪≫
        (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I')))).mapIso Φ :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets from an equivariant
comparison of the regular loci is equivariant.** Let `π : Γ'_(I') →* Γ_I` and let `φ` satisfy
`φ (g • x) = π g • φ x`. If `Φ` is a morphism from the pullback along `φ` of
`regLocusOrientationSheafEquivariantStructure` of `𝒜` at `I`, restricted along `π`, to that of `𝒜'`
at `I'`, then `regZeroSetOrientationPullbackIsoOfIso` is a morphism from the pullback along `ψ`
of the restriction to `Z_I` of the former, restricted along `π`, to the restriction to `Z'_(I')`
of the latter. -/
theorem isHom_regZeroSetOrientationPullbackIsoOfIso_hom
    (π : ((α : I') → Γ' α) →* ((α : I) → Γ α))
    (hφact : ∀ g x, φ (𝒜'.regLocusAct I' g x) = 𝒜.regLocusAct I (π g) (φ x))
    {Φ : letI := 𝒜'.regLocusChartedSpace I'
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom φ)).obj
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
        orientationSheaf k (𝒜'.regLocus I')
          (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I'))}
    (hΦ : EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).comap π).pullback (ofHom φ) hφact)
      (𝒜'.regLocusOrientationSheafEquivariantStructure k I') Φ.hom) :
    EquivariantStructure.IsHom
      ((((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
          (𝒜.mapsTo_regLocusAct_regZeroSet I)).comap π).pullback (ofHom ψ)
        (restrictAction_comp_apply_of_comm hφact
          (𝒜'.mapsTo_regLocusAct_regZeroSet I') (𝒜.mapsTo_regLocusAct_regZeroSet I) hψ))
      ((𝒜'.regLocusOrientationSheafEquivariantStructure k I').restrict (𝒜'.regZeroSet I')
        (𝒜'.mapsTo_regLocusAct_regZeroSet I'))
      (𝒜'.regZeroSetOrientationPullbackIsoOfIso 𝒜 k hψ Φ).hom := by
  rw [regZeroSetOrientationPullbackIsoOfIso_def, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.symm_hom]
  exact (EquivariantStructure.IsHom.restrict_pullbackCompIsoOfComm_inv_app_of_comm hφact
    (𝒜.regLocusOrientationSheafEquivariantStructure k I) (𝒜'.mapsTo_regLocusAct_regZeroSet I')
    (𝒜.mapsTo_regLocusAct_regZeroSet I) hψ).comp
    (hΦ.restrict (𝒜'.regZeroSet I') (𝒜'.mapsTo_regLocusAct_regZeroSet I'))

/-- **Locally constant germs of a family of comparisons of the regular loci survive the
restriction to the regular zero sets.** For `t` in a topological space `P`, let
`φ t : X'_(I')^reg → X_I^reg` be maps of the regular loci, `ψ t : Z'_(I') → Z_I` maps of the
regular zero sets over them (`hψ t`), and `Φ t : (φ t)^* o_(X_I^reg) ≅ o_(X'_(I')^reg)`
isomorphisms whose germs are locally constant in `t`: for a section `r` over an open `V` of
`X_I^reg` and a point `x` with `φ t₀ x ∈ V`, for `t` near `t₀` we have `φ t x ∈ V`, and the germ
at `x` of the image of `r` under the unit of `φ t` and `Φ t` is the one at `t₀`. Then the same
holds for the comparisons `regZeroSetOrientationPullbackIsoOfIso` of the restrictions to the
regular zero sets, for a section `s` of `regZeroSetOrientationSheaf` of `𝒜` over an open `W`
of `Z_I` and a point `z` of `Z'_(I')` with `ψ t₀ z ∈ W`. This is
`TopCat.Sheaf.eventually_germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_eq` for the
inclusions of the regular zero sets. -/
theorem eventually_germ_regZeroSetOrientationPullbackIsoOfIso_eq {P : Type*}
    [TopologicalSpace P] {φ : P → C(𝒜'.regLocus I', 𝒜.regLocus I)}
    {ψ : P → C(𝒜'.regZeroSet I', 𝒜.regZeroSet I)}
    (hψ : ∀ t, ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I')) ≫ ofHom (φ t) =
      ofHom (ψ t) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (Φ : ∀ t, letI := 𝒜'.regLocusChartedSpace I'
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (φ t))).obj
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
        orientationSheaf k (𝒜'.regLocus I')
          (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I')))
    (hΦ : letI := 𝒜'.regLocusChartedSpace I'
      letI := 𝒜.regLocusChartedSpace I
      ∀ (V : TopologicalSpace.Opens (𝒜.regLocus I)) (x : 𝒜'.regLocus I') (t₀ : P)
        (hx : φ t₀ x ∈ V) (r : ToType ((orientationSheaf k (𝒜.regLocus I)
          (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))).obj.obj (Opposite.op V))),
        ∀ᶠ t in nhds t₀, ∃ hxt : φ t x ∈ V,
          (orientationSheaf k (𝒜'.regLocus I')
              (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I'))).presheaf.germ _ x
              (TopologicalSpace.Opens.mem_map.2 hxt)
              ((Φ t).hom.hom.app _ ((Sheaf.pullbackPushforwardUnit (ofHom (φ t)) (orientationSheaf k
                (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))).app
                (Opposite.op V) r)) =
            (orientationSheaf k (𝒜'.regLocus I')
              (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I'))).presheaf.germ _ x
              (TopologicalSpace.Opens.mem_map.2 hx)
              ((Φ t₀).hom.hom.app _ ((Sheaf.pullbackPushforwardUnit (ofHom (φ t₀))
                (orientationSheaf k (𝒜.regLocus I)
                  (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I)))).app
                (Opposite.op V) r)))
    (W : TopologicalSpace.Opens (𝒜.regZeroSet I)) (z : 𝒜'.regZeroSet I') (t₀ : P)
    (hz : ψ t₀ z ∈ W) (s : ToType ((𝒜.regZeroSetOrientationSheaf k I).obj.obj (Opposite.op W))) :
    ∀ᶠ t in nhds t₀, ∃ hzt : ψ t z ∈ W,
      (𝒜'.regZeroSetOrientationSheaf k I').presheaf.germ _ z
          (TopologicalSpace.Opens.mem_map.2 hzt)
          ((𝒜'.regZeroSetOrientationPullbackIsoOfIso 𝒜 k (hψ t) (Φ t)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom (ψ t)) (𝒜.regZeroSetOrientationSheaf k I)).app
              (Opposite.op W) s)) =
        (𝒜'.regZeroSetOrientationSheaf k I').presheaf.germ _ z
          (TopologicalSpace.Opens.mem_map.2 hz)
          ((𝒜'.regZeroSetOrientationPullbackIsoOfIso 𝒜 k (hψ t₀) (Φ t₀)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom (ψ t₀)) (𝒜.regZeroSetOrientationSheaf k I)).app
              (Opposite.op W) s)) := by
  simp only [regZeroSetOrientationPullbackIsoOfIso_def, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  exact Sheaf.eventually_germ_pullbackCompIsoOfComm_inv_app_comp_pullback_map_eq
    Topology.IsInducing.subtypeVal hψ (fun t ↦ (Φ t).hom) hΦ W z t₀ hz s

/-- **The twisted orientation sheaves of the regular zero sets from a comparison of the
untwisted ones.** For a map `ψ : Z'_(I') → Z_I` of the regular zero sets, an isomorphism
`Ψ : ψ^* o_Z ≅ o_(Z')` of the restrictions `regZeroSetOrientationSheaf` of the orientation sheaves,
and an isomorphism `L : k ⊗ o(E'_(I')) ≃ k ⊗ o(E_I)` of the twisting lines, the pullback along `ψ`
of the sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of `𝒜` is isomorphic to the sheaf
`o_(X'_(I')^reg) ⊗ o_(E'_(I'))^∨` of `𝒜'`: the twist moved past the pullback along `ψ`
(`TopCat.Sheaf.pullbackSheafComposeIso`), then the change of the twisting line along `L`, then `Ψ`
inside the twist. -/
def regZeroSetTwistedOrientationPullbackIsoOfIso (π : ((α : I') → Γ' α) →* ((α : I) → Γ α))
    (L : ((Representation.externalPi fun α : I' ↦ ρ' α).orientation.baseChange k).Equiv
      (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp π))
    (Ψ : (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I') :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj (𝒜.regZeroSetTwistedOrientationSheaf k I) ≅
      𝒜'.regZeroSetTwistedOrientationSheaf k I' :=
  (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) (ofHom ψ)).app
      (𝒜.regZeroSetOrientationSheaf k I) ≪≫
    (sheafComposeMapIso _
      (G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
      (G' := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I') → E' α))))
      (MonoidalClosed.internalHom.mapIso L.toLinearEquiv.toModuleIso.op)).app _ ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I') → E' α))))).mapIso Ψ

theorem regZeroSetTwistedOrientationPullbackIsoOfIso_def
    (π : ((α : I') → Γ' α) →* ((α : I) → Γ α))
    (L : ((Representation.externalPi fun α : I' ↦ ρ' α).orientation.baseChange k).Equiv
      (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp π))
    (Ψ : (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I') :
    𝒜'.regZeroSetTwistedOrientationPullbackIsoOfIso 𝒜 k π L Ψ =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) (ofHom ψ)).app
          (𝒜.regZeroSetOrientationSheaf k I) ≪≫
        (sheafComposeMapIso _
          (G := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))
          (G' := ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I') → E' α))))
          (MonoidalClosed.internalHom.mapIso L.toLinearEquiv.toModuleIso.op)).app _ ≪≫
        (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I') → E' α))))).mapIso Ψ :=
  (rfl)

/-- The forward map of `regZeroSetTwistedOrientationPullbackIsoOfIso`, as the composite of the
forward maps of its steps; the change of the twisting line is the precomposition
`CategoryTheory.MonoidalClosed.pre` with `L`. -/
theorem regZeroSetTwistedOrientationPullbackIsoOfIso_hom
    (π : ((α : I') → Γ' α) →* ((α : I) → Γ α))
    (L : ((Representation.externalPi fun α : I' ↦ ρ' α).orientation.baseChange k).Equiv
      (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp π))
    (Ψ : (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I') :
    (𝒜'.regZeroSetTwistedOrientationPullbackIsoOfIso 𝒜 k π L Ψ).hom =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) (ofHom ψ)).hom.app
          (𝒜.regZeroSetOrientationSheaf k I) ≫
        (sheafCompose_map _ (MonoidalClosed.pre
          (ModuleCat.ofHom L.toIntertwiningMap.toLinearMap))).app _ ≫
        (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I') → E' α))))).map Ψ.hom := by
  rw [regZeroSetTwistedOrientationPullbackIsoOfIso_def, Iso.trans_hom, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom, LinearEquiv.toModuleIso_hom,
    Representation.Equiv.toLinearEquiv_toLinearMap]

/-- The inverse map of `regZeroSetTwistedOrientationPullbackIsoOfIso`, as the composite of the
inverse maps of its steps; the change of the twisting line is the precomposition
`CategoryTheory.MonoidalClosed.pre` with the inverse of `L`. -/
theorem regZeroSetTwistedOrientationPullbackIsoOfIso_inv
    (π : ((α : I') → Γ' α) →* ((α : I) → Γ α))
    (L : ((Representation.externalPi fun α : I' ↦ ρ' α).orientation.baseChange k).Equiv
      (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp π))
    (Ψ : (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I') :
    (𝒜'.regZeroSetTwistedOrientationPullbackIsoOfIso 𝒜 k π L Ψ).inv =
      (sheafCompose _
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I') → E' α))))).map Ψ.inv ≫
        (sheafCompose_map _ (MonoidalClosed.pre
          (ModuleCat.ofHom L.symm.toIntertwiningMap.toLinearMap))).app _ ≫
        (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) (ofHom ψ)).inv.app
          (𝒜.regZeroSetOrientationSheaf k I) := by
  rw [regZeroSetTwistedOrientationPullbackIsoOfIso_def, Iso.trans_inv, Iso.trans_inv,
    Functor.mapIso_inv, Iso.app_inv, Iso.app_inv,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_inv, LinearEquiv.toModuleIso_inv,
    Representation.Equiv.toLinearMap_symm, Category.assoc]

/-- **The comparison of the twisted orientation sheaves from equivariant comparisons is
equivariant.** Let `π : Γ'_(I') →* Γ_I`, and let `ψ : Z'_(I') → Z_I` satisfy
`ψ (g • z) = π g • ψ z` for the actions on the regular zero sets restricted from the regular loci
(`hψact`). If `Ψ` is a morphism from the pullback along `ψ` of the restriction to `Z_I` of
`regLocusOrientationSheafEquivariantStructure` of `𝒜` at `I`, restricted along `π`, to the
restriction to `Z'_(I')` of that of `𝒜'` at `I'`, and `L` intertwines the actions on the twisting
lines along `π`, then `regZeroSetTwistedOrientationPullbackIsoOfIso` is a morphism from the
pullback along `ψ` of `regZeroSetOrientationEquivariantStructure` of `𝒜` at `I`, restricted along
`π`, to that of `𝒜'` at `I'`. -/
theorem isHom_regZeroSetTwistedOrientationPullbackIsoOfIso_hom
    (π : ((α : I') → Γ' α) →* ((α : I) → Γ α))
    (hψact : ∀ g z, ofHom ψ
      (restrictAction (Y := TopCat.of (𝒜'.regLocus I')) (𝒜'.regLocusAct I') (𝒜'.regZeroSet I')
        (𝒜'.mapsTo_regLocusAct_regZeroSet I') g z) =
      ((restrictAction (Y := TopCat.of (𝒜.regLocus I)) (𝒜.regLocusAct I) (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I)).comp π) g (ofHom ψ z))
    (L : ((Representation.externalPi fun α : I' ↦ ρ' α).orientation.baseChange k).Equiv
      (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp π))
    {Ψ : (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I'}
    (hΨ : EquivariantStructure.IsHom
      ((((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
          (𝒜.mapsTo_regLocusAct_regZeroSet I)).comap π).pullback (ofHom ψ) hψact)
      ((𝒜'.regLocusOrientationSheafEquivariantStructure k I').restrict (𝒜'.regZeroSet I')
        (𝒜'.mapsTo_regLocusAct_regZeroSet I'))
      Ψ.hom) :
    EquivariantStructure.IsHom
      (((𝒜.regZeroSetOrientationEquivariantStructure k I).comap π).pullback (ofHom ψ) hψact)
      (𝒜'.regZeroSetOrientationEquivariantStructure k I')
      (𝒜'.regZeroSetTwistedOrientationPullbackIsoOfIso 𝒜 k π L Ψ).hom := by
  have hT := EquivariantStructure.IsHom.pullbackSheafComposeIso_hom_app_twist
    (f := ofHom ψ)
    (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
      (𝒜.mapsTo_regLocusAct_regZeroSet I)).comap π)
    (((Representation.externalPi fun α : I ↦ ρ α).orientation.baseChange k).comp π)
    hψact
  rw [← EquivariantStructure.comap_twist] at hT
  have hU := EquivariantStructure.isHom_twist_sheafCompose_map_pre_app
    ((((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
        (𝒜.mapsTo_regLocusAct_regZeroSet I)).comap π).pullback (ofHom ψ) hψact)
    L.toIntertwiningMap
  have hR := hΨ.twist ((Representation.externalPi fun α : I' ↦ ρ' α).orientation.baseChange k)
  rw [regZeroSetOrientationEquivariantStructure_def, regZeroSetOrientationEquivariantStructure_def,
    regZeroSetTwistedOrientationPullbackIsoOfIso_hom]
  exact hT.comp (hU.comp hR)

end OfIso

variable {A : Type w} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type w} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T' T : Finset A → Type w} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X' X : Type w} [TopologicalSpace X'] [TopologicalSpace X] {bd' : Set X'} {bd : Set X}
  {T'' : Finset A → Type w} [∀ I, TopologicalSpace (T'' I)] [∀ I, T2Space (T'' I)]
  {act'' : ∀ I : Finset A, ((α : I) → Γ α) →* (T'' I ≃ₜ T'' I)} {X'' : Type w}
  [TopologicalSpace X''] {bd'' : Set X''} {d'' : ℤ}
  (𝒜'' : ImplicitAtlasWithBoundary Γ E ρ T'' act'' X'' bd'' d'')
  {d' d : ℤ} (𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X' bd' d')
  (𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d) (k : Type w) {I : Finset A}
  (h : 𝒜'.regLocusDim I = 𝒜.regLocusDim I) {φ : C(𝒜'.regLocus I, 𝒜.regLocus I)}

section Ring

variable [Ring k]

/-! ### The regular loci -/

/-- **The orientation sheaves of the regular loci along a local homeomorphism.** For a local
homeomorphism `φ : X'_I^reg → X_I^reg` of the regular loci of two implicit atlases with boundary,
whose models have the same dimension (`h`), the pullback along `φ` of the orientation sheaf of
`X_I^reg` is isomorphic to the orientation sheaf of `X'_I^reg`, each for its charts
`regLocusChartedSpace`. -/
def regLocusOrientationPullbackIso (hφ : IsLocalHomeomorph φ) :
    letI := 𝒜'.regLocusChartedSpace I
    letI := 𝒜.regLocusChartedSpace I
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom φ)).obj
        (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
      orientationSheaf k (𝒜'.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I)) :=
  letI := 𝒜'.regLocusChartedSpace I
  letI := 𝒜.regLocusChartedSpace I
  orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h φ hφ

theorem regLocusOrientationPullbackIso_def (hφ : IsLocalHomeomorph φ) :
    𝒜'.regLocusOrientationPullbackIso 𝒜 k h hφ =
      letI := 𝒜'.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace I
      orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h φ hφ :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular loci is equivariant**: if `φ`
commutes with the actions of `Γ_I`, then `regLocusOrientationPullbackIso` is a morphism from the
pullback along `φ` of `regLocusOrientationSheafEquivariantStructure` of `𝒜` at `I` to that of
`𝒜'` at `I`. -/
theorem isHom_regLocusOrientationPullbackIso_hom (hφ : IsLocalHomeomorph φ)
    (hφact : ∀ g x, φ (𝒜'.regLocusAct I g x) = 𝒜.regLocusAct I g (φ x)) :
    EquivariantStructure.IsHom
      ((𝒜.regLocusOrientationSheafEquivariantStructure k I).pullback (ofHom φ) hφact)
      (𝒜'.regLocusOrientationSheafEquivariantStructure k I)
      (𝒜'.regLocusOrientationPullbackIso 𝒜 k h hφ).hom := by
  let := 𝒜'.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  have h' := isHom_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_hom k h
    (𝒜'.regLocusAct I) (𝒜.regLocusAct I) (MonoidHom.id _) φ hφ hφact
  rw [EquivariantStructure.comap_id] at h'
  rw [regLocusOrientationSheafEquivariantStructure_def,
    regLocusOrientationSheafEquivariantStructure_def, regLocusOrientationPullbackIso_def]
  exact h'

/-- **Composition law of the comparisons of the orientation sheaves of the regular loci.** For
local homeomorphisms `φ₀ : X''_I^reg → X'_I^reg`, `φ : X'_I^reg → X_I^reg` and
`χ : X''_I^reg → X_I^reg` with `φ ∘ φ₀ = χ`, between models of equal dimensions, the comparison
`regLocusOrientationPullbackIso` along `χ` is the identification `χ^* ≅ φ₀^* φ^*` of
`TopCat.Sheaf.pullbackCompIsoOfEq`, followed by `φ₀^*` of the comparison along `φ` and by the
comparison along `φ₀`. -/
theorem regLocusOrientationPullbackIso_comp (h₀ : 𝒜''.regLocusDim I = 𝒜'.regLocusDim I)
    (h' : 𝒜''.regLocusDim I = 𝒜.regLocusDim I) {φ₀ : C(𝒜''.regLocus I, 𝒜'.regLocus I)}
    {χ : C(𝒜''.regLocus I, 𝒜.regLocus I)} (hφ₀ : IsLocalHomeomorph φ₀)
    (hφ : IsLocalHomeomorph φ) (hχ : IsLocalHomeomorph χ) (e : φ.comp φ₀ = χ) :
    𝒜''.regLocusOrientationPullbackIso 𝒜 k h' hχ =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := ofHom φ₀) (g := ofHom φ) (h := ofHom χ)
          (by rw [← e]; rfl)).symm.app _ ≪≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom φ₀)).mapIso
          (𝒜'.regLocusOrientationPullbackIso 𝒜 k h hφ) ≪≫
        𝒜''.regLocusOrientationPullbackIso 𝒜' k h₀ hφ₀ := by
  let := 𝒜''.regLocusChartedSpace I
  let := 𝒜'.regLocusChartedSpace I
  let := 𝒜.regLocusChartedSpace I
  simp only [regLocusOrientationPullbackIso_def]
  exact orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comp k h₀ h h' φ₀ φ χ hφ₀ hφ hχ e

/-- **Identity law of the comparisons of the orientation sheaves of the regular loci.** The
comparison `regLocusOrientationPullbackIso` along the identity of `X_I^reg` is the
identification `TopCat.Sheaf.pullbackIdIso` of the pullback along the identity with the
orientation sheaf itself. -/
theorem regLocusOrientationPullbackIso_id (h : 𝒜.regLocusDim I = 𝒜.regLocusDim I)
    (hid : IsLocalHomeomorph (ContinuousMap.id (𝒜.regLocus I))) :
    𝒜.regLocusOrientationPullbackIso 𝒜 k h hid =
      (Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of (𝒜.regLocus I))).app _ := by
  let := 𝒜.regLocusChartedSpace I
  rw [regLocusOrientationPullbackIso_def]
  exact orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_id k h hid

end Ring

section CommRing

variable [CommRing k] {ψ : C(𝒜'.regZeroSet I, 𝒜.regZeroSet I)}
  (hψ : ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)) ≫ ofHom φ =
    ofHom ψ ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))

/-! ### The regular zero sets -/

/-- **The orientation sheaves of the regular zero sets along a local homeomorphism.** For a local
homeomorphism `φ : X'_I^reg → X_I^reg` as in `regLocusOrientationPullbackIso`, and a map
`ψ : Z'_I → Z_I` of the regular zero sets over it (`hψ`), the pullback along `ψ` of the
restriction `regZeroSetOrientationSheaf` to `Z_I` of the orientation sheaf of `X_I^reg` is
isomorphic to the restriction to `Z'_I` of that of `X'_I^reg`:
`regZeroSetOrientationPullbackIsoOfIso` of `regLocusOrientationPullbackIso`, that is, the
identification `TopCat.Sheaf.pullbackCompIsoOfComm` of the pullbacks around the square `hψ`,
followed by the restriction to `Z'_I` of `regLocusOrientationPullbackIso`. -/
def regZeroSetOrientationPullbackIso (hφ : IsLocalHomeomorph φ) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj (𝒜.regZeroSetOrientationSheaf k I) ≅
      𝒜'.regZeroSetOrientationSheaf k I :=
  𝒜'.regZeroSetOrientationPullbackIsoOfIso 𝒜 k hψ (𝒜'.regLocusOrientationPullbackIso 𝒜 k h hφ)

theorem regZeroSetOrientationPullbackIso_def (hφ : IsLocalHomeomorph φ) :
    𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ =
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullbackCompIsoOfComm _ hψ).symm.app
          (orientationSheaf k (𝒜.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≪≫
        (Sheaf.pullback _ (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)))).mapIso
          (𝒜'.regLocusOrientationPullbackIso 𝒜 k h hφ) :=
  (rfl)

/-- **The comparison of the orientation sheaves of the regular zero sets is equivariant**: if `φ`
commutes with the actions of `Γ_I`, then `regZeroSetOrientationPullbackIso` is a morphism
from the pullback along `ψ` of the restriction to `Z_I` of
`regLocusOrientationSheafEquivariantStructure` of `𝒜` at `I` to the restriction to `Z'_I` of that
of `𝒜'` at `I`. -/
theorem isHom_regZeroSetOrientationPullbackIso_hom (hφ : IsLocalHomeomorph φ)
    (hφact : ∀ g x, φ (𝒜'.regLocusAct I g x) = 𝒜.regLocusAct I g (φ x)) :
    EquivariantStructure.IsHom
      (((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜.regZeroSet I)
          (𝒜.mapsTo_regLocusAct_regZeroSet I)).pullback (ofHom ψ)
        (restrictAction_comp_apply_of_comm (π := MonoidHom.id _) hφact
          (𝒜'.mapsTo_regLocusAct_regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) hψ))
      ((𝒜'.regLocusOrientationSheafEquivariantStructure k I).restrict (𝒜'.regZeroSet I)
        (𝒜'.mapsTo_regLocusAct_regZeroSet I))
      (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ).hom := by
  have hΦ := 𝒜'.isHom_regLocusOrientationPullbackIso_hom 𝒜 k h hφ hφact
  rw [← EquivariantStructure.comap_id (𝒜.regLocusOrientationSheafEquivariantStructure k I)] at hΦ
  have h' := 𝒜'.isHom_regZeroSetOrientationPullbackIsoOfIso_hom 𝒜 k hψ (MonoidHom.id _) hφact hΦ
  rw [EquivariantStructure.comap_id] at h'
  exact h'

/-- **Composition law of the comparisons of the orientation sheaves of the regular zero sets
from comparisons of the regular loci.** Let `φ₀ : X''_I^reg → X'_I^reg`, `φ : X'_I^reg → X_I^reg`
and `χ : X''_I^reg → X_I^reg` be maps with `φ ∘ φ₀ = χ` (`e`), and `ψ₀`, `ψ`, `ψχ` maps of the
regular zero sets over them (`hψ₀`, `hψ`, `hψχ`) with `ψ ∘ ψ₀ = ψχ` (`eψ`). For comparisons
`Φ₀ : φ₀^* o_(X'_I^reg) ≅ o_(X''_I^reg)` and `Φ : φ^* o_(X_I^reg) ≅ o_(X'_I^reg)`,
`regZeroSetOrientationPullbackIsoOfIso` of their composite along `χ` (the identification
`χ^* ≅ φ₀^* φ^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, then `φ₀^* Φ`, then `Φ₀`) is the
identification `ψχ^* ≅ ψ₀^* ψ^*`, followed by `ψ₀^*` of the comparison from `Φ` and by the
comparison from `Φ₀`. -/
theorem regZeroSetOrientationPullbackIsoOfIso_comp {φ₀ : C(𝒜''.regLocus I, 𝒜'.regLocus I)}
    {χ : C(𝒜''.regLocus I, 𝒜.regLocus I)} {ψ₀ : C(𝒜''.regZeroSet I, 𝒜'.regZeroSet I)}
    {ψχ : C(𝒜''.regZeroSet I, 𝒜.regZeroSet I)}
    (hψ₀ : ofHom (ContinuousMap.subtypeVal (𝒜''.regZeroSet I)) ≫ ofHom φ₀ =
      ofHom ψ₀ ≫ ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)))
    (hψχ : ofHom (ContinuousMap.subtypeVal (𝒜''.regZeroSet I)) ≫ ofHom χ =
      ofHom ψχ ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (e : φ.comp φ₀ = χ) (eψ : ψ.comp ψ₀ = ψχ)
    (Φ₀ : letI := 𝒜''.regLocusChartedSpace I
      letI := 𝒜'.regLocusChartedSpace I
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom φ₀)).obj
          (orientationSheaf k (𝒜'.regLocus I)
            (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I))) ≅
        orientationSheaf k (𝒜''.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜''.regLocusDim I)))
    (Φ : letI := 𝒜'.regLocusChartedSpace I
      letI := 𝒜.regLocusChartedSpace I
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom φ)).obj
          (orientationSheaf k (𝒜.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜.regLocusDim I))) ≅
        orientationSheaf k (𝒜'.regLocus I) (modelWithCornersHalfSpaceOrSelf (𝒜'.regLocusDim I))) :
    𝒜''.regZeroSetOrientationPullbackIsoOfIso 𝒜 k hψχ
        ((Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := ofHom φ₀) (g := ofHom φ)
            (h := ofHom χ) (by rw [← e]; rfl)).symm.app _ ≪≫
          (Sheaf.pullback (ModuleCat.{w} k) (ofHom φ₀)).mapIso Φ ≪≫ Φ₀) =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := ofHom ψ₀) (g := ofHom ψ) (h := ofHom ψχ)
          (by rw [← eψ]; rfl)).symm.app _ ≪≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ₀)).mapIso
          (𝒜'.regZeroSetOrientationPullbackIsoOfIso 𝒜 k hψ Φ) ≪≫
        𝒜''.regZeroSetOrientationPullbackIsoOfIso 𝒜' k hψ₀ Φ₀ := by
  rw [regZeroSetOrientationPullbackIsoOfIso_def, regZeroSetOrientationPullbackIsoOfIso_def,
    regZeroSetOrientationPullbackIsoOfIso_def]
  exact Sheaf.pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_comp hψ₀ hψ hψχ
    (by rw [← e]; rfl) (by rw [← eψ]; rfl) Φ₀ Φ

/-- **Composition law of the comparisons of the orientation sheaves of the regular zero sets.**
For local homeomorphisms `φ₀ : X''_I^reg → X'_I^reg`, `φ : X'_I^reg → X_I^reg` and
`χ : X''_I^reg → X_I^reg` with `φ ∘ φ₀ = χ`, between models of equal dimensions, and maps `ψ₀`,
`ψ`, `ψχ` of the regular zero sets over them with `ψ ∘ ψ₀ = ψχ`, the comparison
`regZeroSetOrientationPullbackIso` along `ψχ` is the identification `ψχ^* ≅ ψ₀^* ψ^*` of
`TopCat.Sheaf.pullbackCompIsoOfEq`, followed by `ψ₀^*` of the comparison along `ψ` and by the
comparison along `ψ₀`. -/
theorem regZeroSetOrientationPullbackIso_comp (h₀ : 𝒜''.regLocusDim I = 𝒜'.regLocusDim I)
    (h' : 𝒜''.regLocusDim I = 𝒜.regLocusDim I) {φ₀ : C(𝒜''.regLocus I, 𝒜'.regLocus I)}
    {χ : C(𝒜''.regLocus I, 𝒜.regLocus I)} {ψ₀ : C(𝒜''.regZeroSet I, 𝒜'.regZeroSet I)}
    {ψχ : C(𝒜''.regZeroSet I, 𝒜.regZeroSet I)}
    (hψ₀ : ofHom (ContinuousMap.subtypeVal (𝒜''.regZeroSet I)) ≫ ofHom φ₀ =
      ofHom ψ₀ ≫ ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)))
    (hψχ : ofHom (ContinuousMap.subtypeVal (𝒜''.regZeroSet I)) ≫ ofHom χ =
      ofHom ψχ ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (hφ₀ : IsLocalHomeomorph φ₀) (hφ : IsLocalHomeomorph φ) (hχ : IsLocalHomeomorph χ)
    (e : φ.comp φ₀ = χ) (eψ : ψ.comp ψ₀ = ψχ) :
    𝒜''.regZeroSetOrientationPullbackIso 𝒜 k h' hψχ hχ =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := ofHom ψ₀) (g := ofHom ψ) (h := ofHom ψχ)
          (by rw [← eψ]; rfl)).symm.app _ ≪≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ₀)).mapIso
          (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ) ≪≫
        𝒜''.regZeroSetOrientationPullbackIso 𝒜' k h₀ hψ₀ hφ₀ := by
  rw [regZeroSetOrientationPullbackIso, regZeroSetOrientationPullbackIso,
    regZeroSetOrientationPullbackIso,
    𝒜''.regLocusOrientationPullbackIso_comp 𝒜' 𝒜 k h h₀ h' hφ₀ hφ hχ e]
  exact 𝒜''.regZeroSetOrientationPullbackIsoOfIso_comp 𝒜' 𝒜 k hψ hψ₀ hψχ e eψ _ _

/-- **Identity law of the comparisons of the orientation sheaves of the regular zero sets.** The
comparison `regZeroSetOrientationPullbackIso` along the identities of `X_I^reg` and of `Z_I` is
the identification `TopCat.Sheaf.pullbackIdIso` of the pullback along the identity with the
restriction of the orientation sheaf itself. -/
theorem regZeroSetOrientationPullbackIso_id (h : 𝒜.regLocusDim I = 𝒜.regLocusDim I)
    (hψ : ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) ≫
        ofHom (ContinuousMap.id (𝒜.regLocus I)) =
      ofHom (ContinuousMap.id (𝒜.regZeroSet I)) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (hid : IsLocalHomeomorph (ContinuousMap.id (𝒜.regLocus I))) :
    𝒜.regZeroSetOrientationPullbackIso 𝒜 k h hψ hid =
      (Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of (𝒜.regZeroSet I))).app _ := by
  rw [regZeroSetOrientationPullbackIso, regLocusOrientationPullbackIso_id,
    regZeroSetOrientationPullbackIsoOfIso_def]
  exact Sheaf.pullbackCompIsoOfComm_symm_app_trans_pullback_mapIso_pullbackIdIso hψ _

/-! ### The twisted sheaves on the regular zero sets -/

/-- **The twisted orientation sheaves of the regular zero sets along a local homeomorphism.** For
`φ` and `ψ` as in `regZeroSetOrientationPullbackIso`, the pullback along `ψ : Z'_I → Z_I` of the
sheaf `o_(X_I^reg) ⊗ o_(E_I)^∨` of `𝒜`, the twist of `regZeroSetOrientationSheaf` by
`k ⊗ o(E_I)`, is isomorphic to the sheaf `o_(X'_I^reg) ⊗ o_(E_I)^∨` of `𝒜'`: the twist moved past
the pullback along `ψ` (`TopCat.Sheaf.pullbackSheafComposeIso`), followed by
`regZeroSetOrientationPullbackIso` inside the twist. The twisting line is the same for both
atlases. -/
def regZeroSetTwistedOrientationPullbackIso (hφ : IsLocalHomeomorph φ) :
    (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ)).obj
        (𝒜.regZeroSetTwistedOrientationSheaf k I) ≅
      𝒜'.regZeroSetTwistedOrientationSheaf k I :=
  (Sheaf.pullbackSheafComposeIso
      (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) (ofHom ψ)).app
      (𝒜.regZeroSetOrientationSheaf k I) ≪≫
    (sheafCompose _ (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
      (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ)

theorem regZeroSetTwistedOrientationPullbackIso_def (hφ : IsLocalHomeomorph φ) :
    𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k h hψ hφ =
      (Sheaf.pullbackSheafComposeIso
          (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)))) (ofHom ψ)).app
          (𝒜.regZeroSetOrientationSheaf k I) ≪≫
        (sheafCompose _
            (ihom (ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α))))).mapIso
          (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ) :=
  (rfl)

/-- `regZeroSetTwistedOrientationPullbackIso` is the case of
`regZeroSetTwistedOrientationPullbackIsoOfIso` with the identity homomorphism of `Γ_I`, the
identity change `Representation.Equiv.refl` of the twisting line, and
`regZeroSetOrientationPullbackIso` as the comparison of the untwisted sheaves. -/
theorem regZeroSetTwistedOrientationPullbackIso_eq_ofIso (hφ : IsLocalHomeomorph φ) :
    𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k h hψ hφ =
      𝒜'.regZeroSetTwistedOrientationPullbackIsoOfIso 𝒜 k (MonoidHom.id _)
        (Representation.Equiv.refl _) (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h hψ hφ) := by
  ext : 1
  rw [regZeroSetTwistedOrientationPullbackIsoOfIso_hom, regZeroSetTwistedOrientationPullbackIso_def,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  -- the change of the twisting line along `Representation.Equiv.refl` is the identity
  simp only [Functor.comp_obj, Sheaf.pullbackSheafComposeIso_hom, MonoidHom.comp_id,
    Representation.Equiv.toIntertwiningMap_refl, Representation.IntertwiningMap.toLinearMap_id,
    ModuleCat.ofHom_id, MonoidalClosed.pre_id, sheafCompose_id, NatTrans.id_app, Category.id_comp]

/-- **The comparison of the twisted orientation sheaves of the regular zero sets is
equivariant**: if `φ` commutes with the actions of `Γ_I`, then
`regZeroSetTwistedOrientationPullbackIso` is a morphism from the pullback along `ψ` of
`regZeroSetOrientationEquivariantStructure` of `𝒜` at `I` to that of `𝒜'` at `I`. -/
theorem isHom_regZeroSetTwistedOrientationPullbackIso_hom (hφ : IsLocalHomeomorph φ)
    (hφact : ∀ g x, φ (𝒜'.regLocusAct I g x) = 𝒜.regLocusAct I g (φ x)) :
    EquivariantStructure.IsHom
      ((𝒜.regZeroSetOrientationEquivariantStructure k I).pullback (ofHom ψ)
        (restrictAction_comp_apply_of_comm (π := MonoidHom.id _) hφact
          (𝒜'.mapsTo_regLocusAct_regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) hψ))
      (𝒜'.regZeroSetOrientationEquivariantStructure k I)
      (𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k h hψ hφ).hom := by
  have hΨ := 𝒜'.isHom_regZeroSetOrientationPullbackIso_hom 𝒜 k h hψ hφ hφact
  rw [← EquivariantStructure.comap_id ((𝒜.regLocusOrientationSheafEquivariantStructure k I).restrict
    (𝒜.regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I))] at hΨ
  have h' := 𝒜'.isHom_regZeroSetTwistedOrientationPullbackIsoOfIso_hom 𝒜 k (MonoidHom.id _)
    (restrictAction_comp_apply_of_comm (π := MonoidHom.id _) hφact
      (𝒜'.mapsTo_regLocusAct_regZeroSet I) (𝒜.mapsTo_regLocusAct_regZeroSet I) hψ)
    (Representation.Equiv.refl _) hΨ
  rw [EquivariantStructure.comap_id] at h'
  rw [regZeroSetTwistedOrientationPullbackIso_eq_ofIso]
  exact h'

/-- **Composition law of the comparisons of the twisted orientation sheaves of the regular zero
sets.** For `φ₀`, `φ`, `χ` and `ψ₀`, `ψ`, `ψχ` as in `regZeroSetOrientationPullbackIso_comp`,
the comparison `regZeroSetTwistedOrientationPullbackIso` along `ψχ` is the identification
`ψχ^* ≅ ψ₀^* ψ^*` of `TopCat.Sheaf.pullbackCompIsoOfEq`, followed by `ψ₀^*` of the comparison
along `ψ` and by the comparison along `ψ₀`. -/
theorem regZeroSetTwistedOrientationPullbackIso_comp
    (h₀ : 𝒜''.regLocusDim I = 𝒜'.regLocusDim I) (h' : 𝒜''.regLocusDim I = 𝒜.regLocusDim I)
    {φ₀ : C(𝒜''.regLocus I, 𝒜'.regLocus I)} {χ : C(𝒜''.regLocus I, 𝒜.regLocus I)}
    {ψ₀ : C(𝒜''.regZeroSet I, 𝒜'.regZeroSet I)} {ψχ : C(𝒜''.regZeroSet I, 𝒜.regZeroSet I)}
    (hψ₀ : ofHom (ContinuousMap.subtypeVal (𝒜''.regZeroSet I)) ≫ ofHom φ₀ =
      ofHom ψ₀ ≫ ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)))
    (hψχ : ofHom (ContinuousMap.subtypeVal (𝒜''.regZeroSet I)) ≫ ofHom χ =
      ofHom ψχ ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (hφ₀ : IsLocalHomeomorph φ₀) (hφ : IsLocalHomeomorph φ) (hχ : IsLocalHomeomorph χ)
    (e : φ.comp φ₀ = χ) (eψ : ψ.comp ψ₀ = ψχ) :
    𝒜''.regZeroSetTwistedOrientationPullbackIso 𝒜 k h' hψχ hχ =
      (Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := ofHom ψ₀) (g := ofHom ψ) (h := ofHom ψχ)
          (by rw [← eψ]; rfl)).symm.app _ ≪≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom ψ₀)).mapIso
          (𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k h hψ hφ) ≪≫
        𝒜''.regZeroSetTwistedOrientationPullbackIso 𝒜' k h₀ hψ₀ hφ₀ := by
  rw [regZeroSetTwistedOrientationPullbackIso_def, regZeroSetTwistedOrientationPullbackIso_def,
    regZeroSetTwistedOrientationPullbackIso_def,
    𝒜''.regZeroSetOrientationPullbackIso_comp 𝒜' 𝒜 k h hψ h₀ h' hψ₀ hψχ hφ₀ hφ hχ e eψ]
  exact Sheaf.pullbackSheafComposeIso_app_trans_sheafCompose_mapIso_comp _ _ _ _

/-- **Identity law of the comparisons of the twisted orientation sheaves of the regular zero
sets.** The comparison `regZeroSetTwistedOrientationPullbackIso` along the identities of
`X_I^reg` and of `Z_I` is the identification `TopCat.Sheaf.pullbackIdIso` of the pullback along
the identity with the twisted sheaf itself. -/
theorem regZeroSetTwistedOrientationPullbackIso_id (h : 𝒜.regLocusDim I = 𝒜.regLocusDim I)
    (hψ : ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)) ≫
        ofHom (ContinuousMap.id (𝒜.regLocus I)) =
      ofHom (ContinuousMap.id (𝒜.regZeroSet I)) ≫
        ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (hid : IsLocalHomeomorph (ContinuousMap.id (𝒜.regLocus I))) :
    𝒜.regZeroSetTwistedOrientationPullbackIso 𝒜 k h hψ hid =
      (Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of (𝒜.regZeroSet I))).app _ := by
  ext : 1
  rw [regZeroSetTwistedOrientationPullbackIso_def, regZeroSetOrientationPullbackIso_id,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_hom]
  exact Sheaf.pullbackSheafComposeIso_hom_app_id _ _

open scoped _root_.Topology in
/-- **Locally constant germs of a family of comparisons of the twisted sheaves, one section at a
time.** Let `φ_t` be local homeomorphisms of the regular loci and `ψ_t` maps of the regular zero
sets over them, indexed by `t` in a topological space `P`. Let `V` be an open set of `Z_I`, `x` a
point of `Z'_I`, `t₀` with `ψ_{t₀} x ∈ V`, and `s : k ⊗ o(E_I) ⟶ o_Z(V)` a section of the twisted
sheaf `regZeroSetTwistedOrientationSheaf` over `V`. Suppose that for every `l` in
`k ⊗ o(E_I)`, for `t` near `t₀`, `ψ_t x ∈ V` and the germ at `x` of the image of `s l` under the
unit of the adjunction `ψ_t^* ⊣ ψ_{t*}` for `regZeroSetOrientationSheaf` and
`regZeroSetOrientationPullbackIso` along `ψ_t` is the same as for `t₀`. Then for `t` near `t₀`,
`ψ_t x ∈ V` and the germ at `x` of the image of `s` under the unit for the twisted sheaf and
`regZeroSetTwistedOrientationPullbackIso` along `ψ_t` is the same as for `t₀`. -/
theorem eventually_regZeroSetTwistedOrientationPullbackIso_germ_eq {P : Type*}
    [TopologicalSpace P] {Φ : P → C(𝒜'.regLocus I, 𝒜.regLocus I)}
    {Ψ : P → C(𝒜'.regZeroSet I, 𝒜.regZeroSet I)}
    (hΨ : ∀ t, ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)) ≫ ofHom (Φ t) =
      ofHom (Ψ t) ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (hΦ : ∀ t, IsLocalHomeomorph (Φ t)) (V : TopologicalSpace.Opens (𝒜.regZeroSet I))
    (x : 𝒜'.regZeroSet I) (t₀ : P) (hx : Ψ t₀ x ∈ V)
    (s : ToType ((𝒜.regZeroSetTwistedOrientationSheaf k I).obj.obj (Opposite.op V)))
    (hev : ∀ l : k ⊗[ℤ] orientationModule ((α : I) → E α), ∀ᶠ t in 𝓝 t₀, ∃ hxt : Ψ t x ∈ V,
      (𝒜'.regZeroSetOrientationSheaf k I).presheaf.germ _ x hxt
          ((𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h (hΨ t) (hΦ t)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom (Ψ t)) (𝒜.regZeroSetOrientationSheaf k I)).app
              (Opposite.op V) ((s : ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)) ⟶
                (𝒜.regZeroSetOrientationSheaf k I).obj.obj (Opposite.op V)).hom l))) =
        (𝒜'.regZeroSetOrientationSheaf k I).presheaf.germ _ x hx
          ((𝒜'.regZeroSetOrientationPullbackIso 𝒜 k h (hΨ t₀) (hΦ t₀)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom (Ψ t₀)) (𝒜.regZeroSetOrientationSheaf k I)).app
              (Opposite.op V) ((s : ModuleCat.of k (k ⊗[ℤ] orientationModule ((α : I) → E α)) ⟶
                (𝒜.regZeroSetOrientationSheaf k I).obj.obj (Opposite.op V)).hom l)))) :
    ∀ᶠ t in 𝓝 t₀, ∃ hxt : Ψ t x ∈ V,
      (𝒜'.regZeroSetTwistedOrientationSheaf k I).presheaf.germ _ x hxt
          ((𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k h (hΨ t) (hΦ t)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom (Ψ t))
              (𝒜.regZeroSetTwistedOrientationSheaf k I)).app (Opposite.op V) s)) =
        (𝒜'.regZeroSetTwistedOrientationSheaf k I).presheaf.germ _ x hx
          ((𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k h (hΨ t₀) (hΦ t₀)).hom.hom.app _
            ((Sheaf.pullbackPushforwardUnit (ofHom (Ψ t₀))
              (𝒜.regZeroSetTwistedOrientationSheaf k I)).app (Opposite.op V) s)) := by
  simp only [regZeroSetTwistedOrientationPullbackIso_def, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Sheaf.pullbackSheafComposeIso_hom]
  exact Sheaf.eventually_germ_pullbackSheafComposeComparison_comp_map_ihom_eq _
    (fun t ↦ ofHom (Ψ t)) _ V x t₀ hx s hev

/-! ### The twisted sheaves on the slices -/

/-- **The isomorphisms of the twisted orientation sheaves on the slices commute with the
comparisons along local homeomorphisms.** For finite `I ⊆ J`, let `φ_I`, `φ_J` be local
homeomorphisms of the regular loci of `𝒜'` and `𝒜` at `I` and `J`, between models of equal
dimensions (`hI`, `hJ`), and `ψ_I`, `ψ_J` maps of the regular zero sets over them (`hψI`,
`hψJ`). Let `W'` and `W` be the regular zeros of the slices of `𝒜'` and `𝒜`, `w'`, `w` their
inclusions in the regular zero sets at `J`, `ψ'`, `ψ` their footprint maps, and `g : W' → W` a map
with `w ∘ g = ψ_J ∘ w'` (`hw`) and `ψ ∘ g = ψ_I ∘ ψ'` (`hfp`). Write `R_I`, `R_J` for the
comparisons `regZeroSetTwistedOrientationPullbackIso` along `ψ_I`, `ψ_J`. Suppose that the slice
comparisons `regZeroSetSliceNormalOrientationIso` of `𝒜'` and `𝒜` correspond under `g` and the
comparisons `regZeroSetOrientationPullbackIso` along `ψ_I`, `ψ_J` (`hΦ`). Then two morphisms from
`w'^*` of the twisted sheaf of `𝒜'` at `J` to `ψ'^* ψ_I^*` of the twisted sheaf of `𝒜` at `I`
agree:

* `w'^*` of the inverse of `R_J`, then the identification `w'^* ψ_J^* ≅ g^* w^*` of
  `TopCat.Sheaf.pullbackCompIsoOfComm` for the square `hw`, then `g^*` of
  `regZeroSetSliceOrientationIso` of `𝒜`, then the identification `g^* ψ^* ≅ ψ'^* ψ_I^*` for the
  square `hfp`;
* `regZeroSetSliceOrientationIso` of `𝒜'`, then `ψ'^*` of the inverse of `R_I`. -/
theorem pullback_map_regZeroSetTwistedOrientationPullbackIso_inv_comp_regZeroSetSliceOrientationIso
    {I J : Finset A} (h : I ⊆ J) (hI : 𝒜'.regLocusDim I = 𝒜.regLocusDim I)
    (hJ : 𝒜'.regLocusDim J = 𝒜.regLocusDim J) {φI : C(𝒜'.regLocus I, 𝒜.regLocus I)}
    (hφI : IsLocalHomeomorph φI) {φJ : C(𝒜'.regLocus J, 𝒜.regLocus J)}
    (hφJ : IsLocalHomeomorph φJ) {ψI : C(𝒜'.regZeroSet I, 𝒜.regZeroSet I)}
    {ψJ : C(𝒜'.regZeroSet J, 𝒜.regZeroSet J)}
    (hψI : ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet I)) ≫ ofHom φI =
      ofHom ψI ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet I)))
    (hψJ : ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSet J)) ≫ ofHom φJ =
      ofHom ψJ ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSet J)))
    {g : C(𝒜'.regZeroSetSlice h, 𝒜.regZeroSetSlice h)}
    (hw : ofHom g ≫ ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)) =
      ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)) ≫ ofHom ψJ)
    (hfp : ofHom g ≫ ofHom (𝒜.regZeroSetSliceFootprint h) =
      ofHom (𝒜'.regZeroSetSliceFootprint h) ≫ ofHom ψI)
    (hΦ : (Sheaf.pullback (ModuleCat.{w} k) (ofHom g)).map
          (𝒜.regZeroSetSliceNormalOrientationIso k h).hom ≫
        (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hfp).hom.app
          (𝒜.regZeroSetOrientationSheaf k I) ≫
        (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regZeroSetSliceFootprint h))).map
          (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k hI hψI hφI).hom =
      (Sheaf.pullbackSheafComposeIso (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))
          (ofHom g)).hom.app
          ((Sheaf.pullback (ModuleCat.{w} k)
            (ofHom (ContinuousMap.subtypeVal (𝒜.regZeroSetSlice h)))).obj
            (𝒜.regZeroSetOrientationSheaf k J)) ≫
        (sheafCompose _ (ihom (ModuleCat.of k
          (k ⊗[ℤ] orientationModule ((α : (J \ I : Finset A)) → E α))))).map
          ((Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hw).hom.app
              (𝒜.regZeroSetOrientationSheaf k J) ≫
            (Sheaf.pullback (ModuleCat.{w} k)
              (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)))).map
              (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k hJ hψJ hφJ).hom) ≫
        (𝒜'.regZeroSetSliceNormalOrientationIso k h).hom) :
    (Sheaf.pullback (ModuleCat.{w} k)
        (ofHom (ContinuousMap.subtypeVal (𝒜'.regZeroSetSlice h)))).map
        (𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k hJ hψJ hφJ).inv ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hw).inv.app
        (𝒜.regZeroSetTwistedOrientationSheaf k J) ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom g)).map
        (𝒜.regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hfp).hom.app
        (𝒜.regZeroSetTwistedOrientationSheaf k I) =
    (𝒜'.regZeroSetSliceOrientationIso k h).hom ≫
      (Sheaf.pullback (ModuleCat.{w} k) (ofHom (𝒜'.regZeroSetSliceFootprint h))).map
        (𝒜'.regZeroSetTwistedOrientationPullbackIso 𝒜 k hI hψI hφI).inv := by
  rw [regZeroSetSliceOrientationIso_hom, regZeroSetSliceOrientationIso_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    Sheaf.sheafComposeMapIso_internalHom_mapIso_op_hom,
    regZeroSetTwistedOrientationPullbackIso_def, regZeroSetTwistedOrientationPullbackIso_def]
  -- the orientation lines of `E_I`, `E_J`, `E_(J∖I)` and their splitting are the same for both
  -- atlases, so the changes of twisting lines are identities
  have key := Sheaf.pullbackSheafComposeIso_sheafComposeIhomTensorIso_transport hw hfp
      (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k hJ hψJ hφJ)
      (𝒜'.regZeroSetOrientationPullbackIso 𝒜 k hI hψI hφI)
      (𝟙 _) (𝟙 _) (𝟙 _)
      (MonoidalClosed.pre (Representation.orientationSplittingKoszulIso ρ k h).hom)
      (MonoidalClosed.pre (Representation.orientationSplittingKoszulIso ρ k h).hom)
      (𝒜.regZeroSetSliceNormalOrientationIso k h).hom
      (𝒜'.regZeroSetSliceNormalOrientationIso k h).hom
      (by simpa only [sheafCompose_id, NatTrans.id_app, Category.id_comp] using hΦ)
      (by simp only [sheafCompose_id, NatTrans.id_app, Category.id_comp,
        CategoryTheory.Functor.map_id])
  simp only [sheafCompose_id, NatTrans.id_app, Category.id_comp, Iso.trans_inv, Iso.app_inv,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc] at key ⊢
  exact key

end CommRing

end TauCeti.ImplicitAtlasWithBoundary
