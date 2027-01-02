/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph.Corners
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Pushforward
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Stalk
public import SymplecticGeometry.Topology.Sheaves.Pullback.HomEquiv
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary
public import SymplecticGeometry.Topology.Category.TopCat.IsIso
import SymplecticGeometry.Logic.Equiv.Basic

/-!
# The equivariant structure of the orientation sheaf

Let a monoid `G` act on a Hausdorff space `M`, charted with corners on a finite-dimensional real
normed space, by homeomorphisms `ρ : G →* (M ≃ₜ M)`. Each `ρ g` transports the orientation sheaf
of `M` to itself (`SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph`), and the
transport respects the identity and composition. So these isomorphisms are a `G`-equivariant
structure on `orientationSheaf k M I`, in the sense of `SymplecticGeometry.EquivariantStructure`:
`SymplecticGeometry.orientationSheafEquivariantStructure`. At a point `x` fixed by `ρ g`, the
action of `g` on the stalk at `x` (`SymplecticGeometry.EquivariantStructure.stalkAction`) is the
stalk endomorphism of the homeomorphism `ρ g`
(`SymplecticGeometry.stalkAction_orientationSheafEquivariantStructure`). More generally, at any
point the stalk isomorphism of `g` is that of the transport along `ρ g`
(`SymplecticGeometry.stalkIsoOfPushforwardIso_orientationSheafEquivariantStructure_iso_hom`).

Nothing more is asked of the action: every homeomorphism of `M` maps the manifold interior onto
itself (`IsLocalHomeomorph.preimage_modelWithCorners_interior`), and the transport is
built on the interior.

For groups acting on `M` and `N` through `σ` and `ρ`, a monoid hom `π` between them, and a local
homeomorphism `f : M → N` with `f ∘ σ g = ρ (π g) ∘ f`, the isomorphism `f^* 𝔬_N ≅ 𝔬_M` of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` is equivariant
(`SymplecticGeometry.isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`). By the criterion
`SymplecticGeometry.EquivariantStructure.IsHom.of_pullbackPushforwardUnit_app`, it suffices to
compare the two sides on the images of sections of `𝔬_N` under the unit of the pullback adjunction
along `f`. There the inverse of the transport along a homeomorphism `h` is the unit along `h`
followed by the isomorphism `h^* 𝔬 ≅ 𝔬`, and each side becomes, by the composition law, the unit
along a composite followed by the isomorphism of that composite: of `f ∘ σ g` on one side and of
`ρ (π g) ∘ f` on the other. These maps are equal.

The identification of the orientation sheaves of `M` for two models on vector spaces of the same
dimension with the same interior is equivariant
(`SymplecticGeometry.isHom_eqToHom_orientationSheafEquivariantStructure`), since it commutes with
the transport along homeomorphisms. For a homeomorphism `φ : M ≃ₜ N`, with `M` and `N` charted on
such spaces, `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` identifies `φ^* 𝔬_N` with
`𝔬_M`: it gives `M` the charts of `N` pulled back along `φ`, as
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` does. It is equivariant
for actions that `φ` intertwines
(`SymplecticGeometry.isHom_orientationSheafPullbackIsoOfFinrankEq_hom`).

For an action of a monoid `G` on `M` and `N` and a homeomorphism `φ : M ≃ₜ N` that intertwines
them, the transport `φ_* 𝔬_M ≅ 𝔬_N` is equivariant, from the pushforward along `φ` of the
structure of `𝔬_M` (`SymplecticGeometry.EquivariantStructure.pushforward`) to the structure of
`𝔬_N` (`SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfHomeomorph_hom`). On sections
over `V`, both sides of the square of `g` are the transport along `φ ∘ σ g = ρ g ∘ φ`, by the
composition law `SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph_hom_trans`, up to
the restriction between the preimages of `V` under these two equal maps. Across models of the
same dimension, the change of charts is equivariant, which gives the same for
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`
(`SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom`).

After `TopCat.Sheaf.pullbackInvIsoPushforwardHom`, the transport
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `φ` is the
isomorphism of `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `φ⁻¹`, by
pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom.
Moving the change of charts past the transport with
`SymplecticGeometry.pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`
reduces it to the case of one model on each side,
`pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom`.
For `C ⊆ M` and `D ⊆ N` and a homeomorphism `φ_C : C ≃ₜ D` that agrees with `φ`, combining this
with `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom`
writes the inverse base change isomorphism of the square of `φ`, `φ_C` and the inclusions,
followed by the transport along `φ`, through pullbacks alone
(`baseChangeIso_inv_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom`).

For homeomorphisms `φ : M' ≃ₜ M` and `χ : N' ≃ₜ N` and local homeomorphisms `ψ : M → N` and
`ψ' : M' → N'` with `ψ ∘ φ = χ ∘ ψ'`, the isomorphisms of
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `φ` and `χ` and those of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` along `ψ` and `ψ'` commute
(`orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph`).
Unfolding the isomorphisms along `φ` and `χ` to those of the pulled-back charts, and changing the
models of `ψ'` with
`pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq` of
`OrientationSheaf/LocalHomeomorph/Corners.lean`, both sides become, by the composition law
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq`, the isomorphism
along the common composite.

The same square holds with the pushforward isomorphisms
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `φ` and `χ`, joined
by the base change morphism `ψ^* χ_* ⟶ φ_* ψ'^*` of the square
(`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph`).
Under the adjunction `φ^* ⊣ φ_*`, the morphism of `orientationSheafPullbackIsoOfFinrankEq` along
`φ` corresponds to the inverse of the pushforward isomorphism along `φ`. Read with both sides
as morphisms into the pushforward along `TopCat.ofHom φ.toContinuousMap`, the inverse is followed
by `TopCat.Sheaf.pushforwardEq` for `TopCat.isoOfHomeo_hom`
(`homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom_eq_inv_comp_pushforwardEq`); read with both
sides along `(TopCat.isoOfHomeo φ).hom`, the morphism being put after the `eqToHom` for
`TopCat.isoOfHomeo_hom`, the transpose is the inverse itself
(`SymplecticGeometry.homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom`). The first
form is proved first, through
`SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp`;
the proofs below use it, `TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_eqToHom_comp` and
`pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom_eq`, so
that they need not unfold `TopCat.isoOfHomeo`. The pullback
along `ψ` of the unit of `χ^* ⊣ χ_*`, followed by the base change morphism, is the unit of
`φ^* ⊣ φ_*` followed by the pushforward along `φ` of the identification
`φ^* ψ^* ≅ ψ'^* χ^*`
(`pullback_map_pullbackPushforwardAdjunction_unit_app_comp_pullbackPushforwardBaseChange_app` in
`TopCat.Sheaf`). With these, the square of pushforward isomorphisms is the pushforward along `φ`
of the square of pullback isomorphisms.

## Main declarations

* `SymplecticGeometry.orientationSheafEquivariantStructure`: the equivariant structure, whose
  isomorphism of `g` is the transport along `ρ g`
  (`SymplecticGeometry.orientationSheafEquivariantStructure_iso`, and as a morphism of presheaves
  `SymplecticGeometry.orientationSheafEquivariantStructure_iso_hom` and
  `SymplecticGeometry.orientationSheafEquivariantStructure_iso_inv`), which on germs is the stalk
  isomorphism of `ρ g`
  (`SymplecticGeometry.orientationSheafEquivariantStructure_iso_hom_app_germ`).
* `SymplecticGeometry.stalkAction_orientationSheafEquivariantStructure`: its action on the stalk
  at a fixed point is `SymplecticGeometry.orientationSheafStalkEndOfHomeomorph`.
* `SymplecticGeometry.stalkIsoOfPushforwardIso_orientationSheafEquivariantStructure_iso_hom`: its
  stalk isomorphisms are those of the transports along the homeomorphisms `ρ g`.
* `SymplecticGeometry.orientationSheafEquivariantStructure_iso_hom_app_kRestrict`: for `M`
  without boundary, with its sections read in the orientation K-sheaf through
  `SymplecticGeometry.orientationSheafIsoOfBoundarylessManifold`, `g` acts on components at
  compact sets by the maps of local homology of `ρ g`, from
  `SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict`.
* `SymplecticGeometry.isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`: the isomorphism
  of orientation sheaves along an equivariant local homeomorphism is equivariant.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` and
  `SymplecticGeometry.isHom_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_hom`: the same for
  spaces charted on `HalfSpaceOrSelf m` and `HalfSpaceOrSelf n` with `m = n`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm`: these isomorphisms
  along the four sides of a commutative square of local homeomorphisms agree
  (`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph_comm` after substituting the
  equations of dimensions).
* `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comp` and
  `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_id`: their composition and
  identity laws, from those of `SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph`.
* `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` and
  `SymplecticGeometry.isHom_orientationSheafPullbackIsoOfFinrankEq_hom`: the same along a
  homeomorphism between spaces charted on models of the same dimension.
* `SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfHomeomorph_hom` and
  `SymplecticGeometry.isHom_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom`: the
  transport along a homeomorphism that intertwines two actions is equivariant, from the
  pushforward of the structure of the source.
* `orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph`:
  these isomorphisms and those along local homeomorphisms commute around a commutative square.
* `orientationSheafPullbackIsoOfFinrankEq_comp_of_eq`: the triangle case, where `φ` is followed
  by a local homeomorphism `ψ` and `ψ ∘ φ = ψ'` is again a local homeomorphism.
* `orientationSheafPullbackIsoOfFinrankEq_hom_trans`: the transports along `f : M ≃ₜ N` and
  `g : N ≃ₜ P` compose to the transport along `f.trans g`, the pullback form of
  `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans`.
* `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph`:
  the same square with the pushforward isomorphisms along `φ` and `χ` and the base change morphism.
* The transport along `φ` across models of the same dimension is the pullback isomorphism along
  `φ⁻¹`:
pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom.
* `baseChangeIso_inv_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom`:
  the same after the inverse base change isomorphism along the restriction of `φ` to a subset.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 (the
  `Γ_I`-equivariance of the isomorphisms of the virtual orientation sheaf, which rests on the action
  of `Γ_I` on the orientation sheaf of `X_I^reg`) and Definition A.6.2 (the orientation sheaf of a
  manifold).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Manifold
open TopCat (actionHom)

universe w

variable (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

namespace SymplecticGeometry

/-- **The equivariant structure of the orientation sheaf.** For an action `ρ` of a monoid `G` on
`M` by homeomorphisms, the isomorphism of `g` is the transport
`orientationSheafPushforwardIsoOfHomeomorph` of the orientation sheaf along `ρ g`. -/
def orientationSheafEquivariantStructure {G : Type*} [Monoid G] (ρ : G →* (M ≃ₜ M)) :
    EquivariantStructure (Y := TopCat.of M) ρ (orientationSheaf k M I) where
  iso g := (TopCat.Sheaf.forget _ _).mapIso (orientationSheafPushforwardIsoOfHomeomorph k I I (ρ g))
  iso_one := by
    have key : ∀ (f : C(M, M)) (hf : IsHomeomorph f) (h : TopCat.ofHom f = 𝟙 (TopCat.of M)),
        (TopCat.Sheaf.forget _ _).map
            (orientationSheafPushforwardIsoOfIsHomeomorph k I I f hf).hom =
          (TopCat.Presheaf.pushforwardEq h (orientationSheaf k M I).obj).hom ≫
            (TopCat.Presheaf.Pushforward.id (orientationSheaf k M I).obj).hom := by
      intro f hf h
      obtain rfl : f = ContinuousMap.id M := congrArg TopCat.Hom.hom h
      refine ((congrArg (TopCat.Sheaf.forget _ _).map
        (orientationSheafPushforwardIsoOfIsHomeomorph_hom_id k I hf)).trans
          ((TopCat.Sheaf.forget _ _).map_id _)).trans ?_
      ext U : 2
      simp only [NatTrans.comp_app, TopCat.Presheaf.pushforwardEq_hom_app, eqToHom_refl,
        CategoryTheory.Functor.map_id, TopCat.Presheaf.Pushforward.id_hom_app, NatTrans.id_app]
      -- the identities of objects of the pushforward along `𝟙` and of the orientation sheaf
      -- agree only by unfolding the pushforward
      rfl
    rw [orientationSheafPushforwardIsoOfHomeomorph_def]
    exact key _ _ _
  iso_mul g h := by
    have key : ∀ (f₁ f₂ f₁₂ : C(M, M)) (hf₁ : IsHomeomorph f₁) (hf₂ : IsHomeomorph f₂)
        (hf₁₂ : IsHomeomorph f₁₂) (h : TopCat.ofHom f₁₂ = TopCat.ofHom f₁ ≫ TopCat.ofHom f₂),
        (TopCat.Sheaf.forget _ _).map
            (orientationSheafPushforwardIsoOfIsHomeomorph k I I f₁₂ hf₁₂).hom =
          (TopCat.Presheaf.pushforwardEq h (orientationSheaf k M I).obj).hom ≫
            (TopCat.Presheaf.Pushforward.comp (TopCat.ofHom f₁) (TopCat.ofHom f₂)
              (orientationSheaf k M I).obj).hom ≫
            (TopCat.Presheaf.pushforward _ (TopCat.ofHom f₂)).map ((TopCat.Sheaf.forget _ _).map
              (orientationSheafPushforwardIsoOfIsHomeomorph k I I f₁ hf₁).hom) ≫
            (TopCat.Sheaf.forget _ _).map
              (orientationSheafPushforwardIsoOfIsHomeomorph k I I f₂ hf₂).hom := by
      intro f₁ f₂ f₁₂ hf₁ hf₂ hf₁₂ h
      rw [orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp k I I I f₁ hf₁ f₂ hf₂ f₁₂ hf₁₂
        h.symm, Functor.map_comp, Functor.map_comp]
      ext U : 2
      simp only [NatTrans.comp_app, TopCat.Presheaf.pushforwardEq_hom_app,
        TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app, eqToHom_map, eqToHom_app,
        TopCat.Presheaf.Pushforward.comp_hom_app]
      -- the underlying morphism of presheaves of the pushforward of a morphism of sheaves is the
      -- pushforward of its underlying morphism (`TopCat.Sheaf.pushforward_map`), by definition
      rfl
    simp only [orientationSheafPushforwardIsoOfHomeomorph_def]
    exact key _ _ _ _ _ _ _

/-- The isomorphism of `g` of the equivariant structure of the orientation sheaf is the transport
`orientationSheafPushforwardIsoOfHomeomorph` of the orientation sheaf along the homeomorphism
`ρ g`, whose source is the pushforward along `(TopCat.isoOfHomeo (ρ g)).hom`. -/
theorem orientationSheafEquivariantStructure_iso {G : Type*} [Monoid G] (ρ : G →* (M ≃ₜ M))
    (g : G) :
    (orientationSheafEquivariantStructure k I ρ).iso g =
      (TopCat.Sheaf.forget _ _).mapIso (orientationSheafPushforwardIsoOfHomeomorph k I I (ρ g)) :=
  (rfl)

/-- The isomorphism of `g` of the equivariant structure of the orientation sheaf is, as a morphism
of presheaves, the underlying morphism of presheaves of the transport
`orientationSheafPushforwardIsoOfHomeomorph` of the orientation sheaf along `ρ g`. -/
theorem orientationSheafEquivariantStructure_iso_hom {G : Type*} [Monoid G]
    (ρ : G →* (M ≃ₜ M)) (g : G) :
    ((orientationSheafEquivariantStructure k I ρ).iso g).hom =
      (orientationSheafPushforwardIsoOfHomeomorph k I I (ρ g)).hom.hom := by
  rw [orientationSheafEquivariantStructure_iso, Functor.mapIso_hom]
  -- `TopCat.Sheaf.forget` maps a morphism of sheaves to its underlying morphism of presheaves by
  -- definition; this lemma states that once, so that its uses need no unfolding
  rfl

/-- The inverse of the isomorphism of `g` of the equivariant structure of the orientation sheaf
is, as a morphism of presheaves, the underlying morphism of presheaves of the inverse of the
transport `orientationSheafPushforwardIsoOfHomeomorph` of the orientation sheaf along `ρ g`. -/
theorem orientationSheafEquivariantStructure_iso_inv {G : Type*} [Monoid G]
    (ρ : G →* (M ≃ₜ M)) (g : G) :
    ((orientationSheafEquivariantStructure k I ρ).iso g).inv =
      (orientationSheafPushforwardIsoOfHomeomorph k I I (ρ g)).inv.hom := by
  rw [orientationSheafEquivariantStructure_iso, Functor.mapIso_inv]
  -- `TopCat.Sheaf.forget` maps a morphism of sheaves to its underlying morphism of presheaves by
  -- definition, as in `orientationSheafEquivariantStructure_iso_hom`
  rfl

/-- On germs, the isomorphism of `g` of the equivariant structure of the orientation sheaf is the
stalk isomorphism of `ρ g`: the isomorphism of `g` over `V` followed by the germ at `ρ g y` is
the germ at `y` over `(ρ g)⁻¹ V` followed by `orientationSheafStalkIsoOfHomeomorph` of `ρ g` at
`y`. -/
@[reassoc]
theorem orientationSheafEquivariantStructure_iso_hom_app_germ {G : Type*} [Monoid G]
    (ρ : G →* (M ≃ₜ M)) (g : G) (V : Opens M) (y : M) (hy : ρ g y ∈ V) :
    ((orientationSheafEquivariantStructure k I ρ).iso g).hom.app (Opposite.op V) ≫
        (orientationSheaf k M I).presheaf.germ V (ρ g y) hy =
      (orientationSheaf k M I).presheaf.germ
          ((Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj V) y hy ≫
        (orientationSheafStalkIsoOfHomeomorph k I I (ρ g) y).hom := by
  rw [orientationSheafEquivariantStructure_iso_hom]
  exact (germ_orientationSheafStalkIsoOfHomeomorph_hom k I I (ρ g) V y hy).symm

/-- For `g` fixing `x`, the action of `g` on the stalk at `x` of the orientation sheaf, through
its equivariant structure, is the stalk endomorphism `orientationSheafStalkEndOfHomeomorph` of
the homeomorphism `ρ g` at `x`. -/
theorem stalkAction_orientationSheafEquivariantStructure {G : Type*} [Monoid G]
    (ρ : G →* (M ≃ₜ M)) {g : G} {x : M} (hg : ρ g x = x) :
    (orientationSheafEquivariantStructure k I ρ).stalkAction hg =
      orientationSheafStalkEndOfHomeomorph k I (ρ g) x hg := by
  rw [EquivariantStructure.stalkAction_def, orientationSheafEquivariantStructure_iso,
    orientationSheafStalkEndOfHomeomorph_def, orientationSheafStalkIsoOfHomeomorph_def]
  -- `exact`: `(TopCat.Sheaf.forget _ _).mapIso` gives the presheaf isomorphism that the stalk
  -- isomorphism asks for only by unfolding `TopCat.Sheaf.forget`, so `rw` cannot rewrite it
  exact eq_whisker (TopCat.Sheaf.stalkIsoOfPushforwardIso_hom_eq_stalkIsoOfHomeomorph_hom
    (X := TopCat.of M) (Y := TopCat.of M) (ρ g) (orientationSheafPushforwardIsoOfHomeomorph k I I
      (ρ g)) x) _

/-- On stalks, the isomorphism of `g` of the equivariant structure of the orientation sheaf is the
stalk isomorphism of the transport along `ρ g`: the isomorphism from the stalk at `x` to the stalk
at `ρ g x` that it induces (`TopCat.Presheaf.stalkIsoOfPushforwardIso`) is
`orientationSheafStalkIsoOfFinrankEqOfHomeomorph` of `ρ g` at `x`, for the model `I` on both
sides. -/
theorem stalkIsoOfPushforwardIso_orientationSheafEquivariantStructure_iso_hom {G : Type*}
    [Monoid G] (ρ : G →* (M ≃ₜ M)) (g : G) (x : M) :
    (TopCat.Presheaf.stalkIsoOfPushforwardIso
        (TopCat.isInducing_of_isIso (TopCat.actionHom (Y := TopCat.of M) ρ g))
        ((orientationSheafEquivariantStructure k I ρ).iso g) x).hom =
      (orientationSheafStalkIsoOfFinrankEqOfHomeomorph k I I rfl (ρ g) x).hom := by
  rw [orientationSheafStalkIsoOfFinrankEqOfHomeomorph_def,
orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_eq_orientationSheafPushforwardIsoOfHomeomorph,
    orientationSheafEquivariantStructure_iso]
  exact TopCat.Sheaf.stalkIsoOfPushforwardIso_hom_eq_stalkIsoOfHomeomorph_hom (X := TopCat.of M)
    (Y := TopCat.of M) (ρ g) (orientationSheafPushforwardIsoOfHomeomorph k I I (ρ g)) x

/-- **The action of the equivariant structure of the orientation sheaf on components at compact
sets.** For `M` without boundary, also charted on `E`, read the sections of the orientation sheaf
in the orientation K-sheaf `K ↦ Hₙ(M, M ∖ K; k)`, `n = dim E`, through
`orientationSheafIsoOfBoundarylessManifold`. For `g : G`, an open `V ⊆ M`, a compact `K ⊆ V` and
a compact `L ⊆ (ρ g)⁻¹(V)` that contains `(ρ g)⁻¹(K)`, such as `(ρ g)⁻¹(K)` itself, the
isomorphism of `g` of `orientationSheafEquivariantStructure` over `V`, which maps sections over
`(ρ g)⁻¹(V)` to sections over `V`, followed by the component at `K`, is the component at `L`
followed by the map `Hₙ(M, M ∖ L; k) → Hₙ(M, M ∖ K; k)` of local homology of `ρ g`. -/
-- Not `@[reassoc]`: the map of local homology and the `eqToHom` after it would stay grouped as
-- `(_ ≫ _) ≫ h` in the generated form, as the sources and targets at that junction agree only by
-- unfolding.
theorem orientationSheafEquivariantStructure_iso_hom_app_kRestrict [BoundarylessManifold I M]
    [ChartedSpace E M] {G : Type*} [Monoid G] (ρ : G →* (M ≃ₜ M)) (g : G) (V : Opens M)
    (K : Compacts M) (hK : (K : Set M) ⊆ V) (L : Compacts M)
    (hL : (L : Set M) ⊆ (Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj V)
    (hKL : ρ g ⁻¹' K ⊆ L) :
    haveI := ChartedSpace.locallyCompactSpace E M
    ((orientationSheafEquivariantStructure k I ρ).iso g).hom.app (Opposite.op V) ≫
        (orientationSheafIsoOfBoundarylessManifold k M I).hom.hom.app (Opposite.op V) ≫
        eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) V) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict V K hK =
      (orientationSheafIsoOfBoundarylessManifold k M I).hom.hom.app
          (Opposite.op ((Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj V)) ≫
        eqToHom (TopCat.sheafEquivKSheaf_inverse_obj_obj_obj _ _
          (TauCeti.orientationKSheaf (ModuleCat.of k k) M E) _) ≫
        (TauCeti.orientationKSheaf (ModuleCat.of k k) M E).obj.kRestrict
          ((Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj V) L hL ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op L))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫
        TauCeti.localHomologyMap (ModuleCat.of k k) (ρ g).toContinuousMap hKL
          (Module.finrank ℝ E) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op K))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)).symm := by
  rw [orientationSheafEquivariantStructure_iso_hom]
  -- `exact`: `actionHom ρ g` is `(TopCat.isoOfHomeo (ρ g)).hom` by unfolding, so `rw` cannot match
  -- the preimages of `V` under the two
  exact orientationSheafPushforwardIsoOfHomeomorph_hom_app_kRestrict k I I (ρ g) V K hK L hL hKL

section LocalHomeomorph

variable {N : Type w} [TopologicalSpace N] [T2Space N] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E H') [ChartedSpace H' N]

/-- **The isomorphism of orientation sheaves along an equivariant local homeomorphism is
equivariant.** Let groups `G` and `G'` act on `M` and `N` by homeomorphisms through `σ` and `ρ`,
let `π : G →* G'`, and let `f : M → N` be a local homeomorphism with
`f (σ g x) = ρ (π g) (f x)`. Then the isomorphism `f^* 𝔬_N ≅ 𝔬_M` of
`orientationSheafPullbackIsoOfIsLocalHomeomorph` is equivariant, from the pullback along `f` of
the equivariant structure of `𝔬_N` restricted along `π` to the equivariant structure of
`𝔬_M`. -/
theorem isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom {G G' : Type*} [Group G]
    [Group G'] (σ : G →* (M ≃ₜ M)) (ρ : G' →* (N ≃ₜ N)) (π : G →* G') (f : C(M, N))
    (hf : IsLocalHomeomorph f) (hfσ : ∀ g x, f (σ g x) = ρ (π g) (f x)) :
    EquivariantStructure.IsHom
      (((orientationSheafEquivariantStructure k I' ρ).comap π).pullback (TopCat.ofHom f) hfσ)
      (orientationSheafEquivariantStructure k I σ)
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I I' f hf).hom := by
  refine .of_pullbackPushforwardUnit_app _ _ _ fun g U ↦ ?_
  rw [orientationSheafEquivariantStructure_iso_inv, EquivariantStructure.comap_iso,
    orientationSheafEquivariantStructure_iso_inv]
  rw [orientationSheafPushforwardIsoOfHomeomorph_def,
    orientationSheafPushforwardIsoOfHomeomorph_def,
    ← pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app k
      I I (σ g)]
  -- `refine`: the transport along `ρ (π g)` is followed by a morphism out of the preimage under
  -- `actionHom (ρ.comp π) g`, which is the map of `ρ (π g)` but not reducibly, so `rw` cannot
  -- rewrite it
  refine Eq.trans ?_
    (pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app_assoc
      k I' I' (ρ (π g)) U _)
  refine (orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app k I I I'
    (σ g).toContinuousMap f _ hf U).trans (Eq.trans ?_
      (orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app_assoc k I I' I' f
        (ρ (π g)).toContinuousMap hf _ U _).symm)
  -- the two composites agree by `hfσ`
  exact
    pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app_congr
      k I I' (ContinuousMap.ext (hfσ g)) _ _ U |>.trans (Category.assoc _ _ _)

/-- **The transport along an equivariant homeomorphism is equivariant.** Let a monoid `G` act on
`M` and `N` by homeomorphisms through `σ` and `ρ`, and let `φ : M ≃ₜ N` satisfy
`φ (σ g x) = ρ g (φ x)`. Then the transport `φ_* 𝔬_M ≅ 𝔬_N` of
`orientationSheafPushforwardIsoOfHomeomorph` is equivariant, from the pushforward along `φ` of the
equivariant structure of `𝔬_M` to the equivariant structure of `𝔬_N`. -/
theorem isHom_orientationSheafPushforwardIsoOfHomeomorph_hom {G : Type*} [Monoid G]
    (σ : G →* (M ≃ₜ M)) (ρ : G →* (N ≃ₜ N)) (φ : M ≃ₜ N) (hφ : ∀ g x, φ (σ g x) = ρ g (φ x)) :
    EquivariantStructure.IsHom
      ((orientationSheafEquivariantStructure k I σ).pushforward
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom hφ)
      (orientationSheafEquivariantStructure k I' ρ)
      (orientationSheafPushforwardIsoOfHomeomorph k I I' φ).hom where
  comm g := by
    refine NatTrans.ext (funext fun ⟨V⟩ ↦ ?_)
    -- both sides are the transport along `φ ∘ σ g = ρ g ∘ φ`, by the composition law
    have e₁ := congrArg (fun f ↦ f.hom.app (Opposite.op V))
      (orientationSheafPushforwardIsoOfHomeomorph_hom_trans k I I' I' φ (ρ g))
    have e₂ := congrArg (fun f ↦ f.hom.app (Opposite.op V))
      (orientationSheafPushforwardIsoOfHomeomorph_hom_trans k I I I' (σ g) φ)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app] at e₁ e₂
    -- the identifications of `TopCat.Sheaf.pushforwardCompIsoOfEq` in `e₁` and `e₂`, read on
    -- sections through `TopCat.Sheaf.pushforwardObjObjIso`, are restrictions
    have c₁ :=
      TopCat.Sheaf.pushforwardCompIsoOfEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom
        (C := ModuleCat.{w} k) (TopCat.isoOfHomeo_hom_comp_isoOfHomeo_hom φ (ρ g))
        (orientationSheaf k M I) V
    have c₂ :=
      TopCat.Sheaf.pushforwardCompIsoOfEq_inv_app_hom_app_comp_pushforwardObjObjIso_hom
        (C := ModuleCat.{w} k) (TopCat.isoOfHomeo_hom_comp_isoOfHomeo_hom (σ g) φ)
        (orientationSheaf k M I) V
    rw [← Category.assoc, ← Iso.eq_comp_inv, ← Iso.eq_comp_inv] at c₂
    rw [← Iso.eq_comp_inv] at c₁
    have hφg : φ.trans (ρ g) = (σ g).trans φ := Homeomorph.ext fun x ↦ (hφ g x).symm
    -- along the equal homeomorphisms `φ.trans (ρ g) = (σ g).trans φ`, the transports differ by
    -- the identification `TopCat.Sheaf.pushforwardEq` of the two pushforwards
    have e₃ := orientationSheafPushforwardIsoOfHomeomorph_hom_app_congr k I I' hφg V
    -- `@`: given by name, the action `ρ` is not known when `hφ` is checked against the
    -- equation for `(TopCat.isoOfHomeo φ).hom`
    have e₄ := @EquivariantStructure.pushforward_iso_hom_app G _ (TopCat.of M) (TopCat.of N) σ ρ
      _ _ _ (orientationSheafEquivariantStructure k I σ)
      (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom hφ g V
    -- the identification of `e₁` followed by its inverse is the identity, so `e₁` gives the
    -- composite of the transports along `φ` and `ρ g` as that identification followed by the
    -- transport along `φ.trans (ρ g)`
    have e₅ := congrArg (fun f ↦ f.hom.app (Opposite.op V))
      ((TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
        (TopCat.isoOfHomeo_hom_comp_isoOfHomeo_hom φ (ρ g))).hom_inv_id_app
          (orientationSheaf k M I))
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app] at e₅
    have e₁' := congrArg
      (((TopCat.Sheaf.pushforwardCompIsoOfEq (ModuleCat.{w} k)
        (TopCat.isoOfHomeo_hom_comp_isoOfHomeo_hom φ (ρ g))).hom.app
          (orientationSheaf k M I)).hom.app (Opposite.op V) ≫ ·) e₁
    rw [← Category.assoc, e₅, Category.id_comp] at e₁'
    rw [NatTrans.comp_app, NatTrans.comp_app, orientationSheafEquivariantStructure_iso_hom, e₄,
      orientationSheafEquivariantStructure_iso_hom]
    refine Eq.trans ?_ (e₁'.symm.trans ?_)
    -- `rfl`: the component over `V` of the pushforward of a morphism of sheaves is that of the
    -- underlying morphism of presheaves by definition, and `actionHom ρ g` is an `abbrev` for
    -- `(TopCat.isoOfHomeo (ρ g)).hom`, so the two pushforwards agree reducibly
    · rfl
    rw [c₂, Category.assoc, Category.assoc,
      TopCat.Sheaf.pushforwardObjObjIso_inv_comp_pushforward_map_hom_app_assoc] at e₂
    rw [e₃, e₂, c₁]
    simp only [Category.assoc]
    rw [TopCat.Sheaf.pushforwardEq_hom_app_hom_app_comp_pushforwardObjObjIso_hom_assoc,
      Iso.inv_hom_id_assoc]
    -- the identifications `TopCat.Sheaf.pushforwardObjObjIso` become `eqToHom`s, which merge with
    -- the restrictions from `c₁`, `e₃` and `c₂`
    simp only [TopCat.Sheaf.pushforwardObjObjIso_hom_eq_eqToHom,
      TopCat.Sheaf.pushforwardObjObjIso_inv_eq_eqToHom, eqToHom_map, eqToHom_trans_assoc]
    simp only [Functor.comp_obj, TopCat.Sheaf.pushforward_obj_val,
      TopCat.Presheaf.pushforward_obj_obj, eqToHom_naturality_assoc, eqToHom_refl, Category.id_comp]

/-! ### Local homeomorphisms between spaces charted on `HalfSpaceOrSelf` of equal dimensions

The model `modelWithCornersHalfSpaceOrSelf n` depends on `n`. For dimensions `m` and `n` that are
equal by a proof but not by unfolding, the comparison above is restated for `m = n`. -/

section HalfSpaceOrSelf

variable {m n : ℕ} [ChartedSpace (HalfSpaceOrSelf.{w} m) M]

/-- For `m = n`, spaces `M` and `N` charted on `HalfSpaceOrSelf m` and `HalfSpaceOrSelf n`, and a
local homeomorphism `f : M → N`, the pullback along `f` of the orientation sheaf of `N` is
isomorphic to the orientation sheaf of `M`: `orientationSheafPullbackIsoOfIsLocalHomeomorph` once
`n` is replaced by `m` (`orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl`). -/
def orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq [ChartedSpace (HalfSpaceOrSelf.{w} n) N]
    (h : m = n) (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).obj
        (orientationSheaf k N (modelWithCornersHalfSpaceOrSelf n)) ≅
      orientationSheaf k M (modelWithCornersHalfSpaceOrSelf m) := by
  subst h
  exact orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ f hf

/-- For `m = m`, `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` is
`orientationSheafPullbackIsoOfIsLocalHomeomorph`. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl
    [ChartedSpace (HalfSpaceOrSelf.{w} m) N] (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq (n := m) k rfl f hf =
      orientationSheafPullbackIsoOfIsLocalHomeomorph k _ _ f hf :=
  (rfl)

/-- `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` is equivariant, as
`isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom` says of
`orientationSheafPullbackIsoOfIsLocalHomeomorph`. -/
theorem isHom_orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_hom
    [ChartedSpace (HalfSpaceOrSelf.{w} n) N] {G G' : Type*} [Group G] [Group G'] (h : m = n)
    (σ : G →* (M ≃ₜ M)) (ρ : G' →* (N ≃ₜ N)) (π : G →* G') (f : C(M, N))
    (hf : IsLocalHomeomorph f) (hfσ : ∀ g x, f (σ g x) = ρ (π g) (f x)) :
    EquivariantStructure.IsHom
      (((orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf n) ρ).comap
        π).pullback (TopCat.ofHom f) hfσ)
      (orientationSheafEquivariantStructure k (modelWithCornersHalfSpaceOrSelf m) σ)
      (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h f hf).hom := by
  subst h
  exact isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k _ _ σ ρ π f hf hfσ

/-- **`orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq` around a commutative square.** Let
`M'`, `M`, `N'` and `N` be charted on `HalfSpaceOrSelf m'`, `HalfSpaceOrSelf m`,
`HalfSpaceOrSelf n'` and `HalfSpaceOrSelf n`, with `m' = m`, `n' = n`, `m = n` and `m' = n'`, and
let `φ : M' → M`, `ψ : M → N`, `ψ' : M' → N'` and `χ : N' → N` be local homeomorphisms with
`ψ ∘ φ = χ ∘ ψ'`. Two morphisms `φ^* ψ^* 𝔬_N ⟶ 𝔬_M'` agree:

* `φ^*` of the isomorphism `ψ^* 𝔬_N ≅ 𝔬_M`, then the isomorphism `φ^* 𝔬_M ≅ 𝔬_M'`;
* the identification `φ^* ψ^* ≅ ψ'^* χ^*` of `TopCat.Sheaf.pullbackCompIsoOfComm`, then `ψ'^*` of
  the isomorphism `χ^* 𝔬_N ≅ 𝔬_N'`, then the isomorphism `ψ'^* 𝔬_N' ≅ 𝔬_M'`,

all four isomorphisms being those of `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comm
    [ChartedSpace (HalfSpaceOrSelf.{w} n) N] {M' N' : Type w} [TopologicalSpace M'] [T2Space M']
    [TopologicalSpace N'] [T2Space N'] {m' n' : ℕ} [ChartedSpace (HalfSpaceOrSelf.{w} m') M']
    [ChartedSpace (HalfSpaceOrSelf.{w} n') N'] (hm : m' = m) (hn : n' = n) (hmn : m = n)
    (hmn' : m' = n') (φ : C(M', M)) (ψ : C(M, N)) (ψ' : C(M', N')) (χ : C(N', N))
    (hφ : IsLocalHomeomorph φ) (hψ : IsLocalHomeomorph ψ) (hψ' : IsLocalHomeomorph ψ')
    (hχ : IsLocalHomeomorph χ) (hw : ∀ x, ψ (φ x) = χ (ψ' x)) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hmn ψ hψ).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hm φ hφ).hom =
    (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) (f := TopCat.ofHom φ)
        (g := TopCat.ofHom ψ) (f' := TopCat.ofHom ψ') (g' := TopCat.ofHom χ)
        (by ext x; exact hw x)).hom.app
        (orientationSheaf k N (modelWithCornersHalfSpaceOrSelf n)) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ')).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hn χ hχ).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hmn' ψ' hψ').hom := by
  subst hmn hm hn
  simp only [orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl]
  exact orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k _ _ _ _ φ ψ ψ' χ hφ hψ hψ' hχ hw

/-- **Composition law of `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`.** Let `M`, `N` and
`P` be charted on `HalfSpaceOrSelf m`, `HalfSpaceOrSelf n` and `HalfSpaceOrSelf p`, with `m = n`
and `n = p`, and let `f : M → N`, `g : N → P` and `h : M → P` be local homeomorphisms with
`g ∘ f = h`. The isomorphism `h^* 𝔬_P ≅ 𝔬_M` is the identification `h^* 𝔬_P ≅ f^* g^* 𝔬_P` of
`TopCat.Sheaf.pullbackCompIsoOfEq`, followed by the pullback along `f` of the isomorphism
`g^* 𝔬_P ≅ 𝔬_N` and by the isomorphism `f^* 𝔬_N ≅ 𝔬_M`: the composition law
`orientationSheafPullbackIsoOfIsLocalHomeomorph_comp` after substituting the equations of
dimensions. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_comp
    [ChartedSpace (HalfSpaceOrSelf.{w} n) N] {P : Type w} [TopologicalSpace P] [T2Space P]
    {p : ℕ} [ChartedSpace (HalfSpaceOrSelf.{w} p) P] (hmn : m = n) (hnp : n = p) (hmp : m = p)
    (f : C(M, N)) (g : C(N, P)) (h : C(M, P)) (hf : IsLocalHomeomorph f)
    (hg : IsLocalHomeomorph g) (hh : IsLocalHomeomorph h) (e : g.comp f = h) :
    orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hmp h hh =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom f)
          (g := TopCat.ofHom g) (h := TopCat.ofHom h) (by rw [← e]; rfl)).symm.app
          (orientationSheaf k P (modelWithCornersHalfSpaceOrSelf p)) ≪≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).mapIso
          (orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hnp g hg) ≪≫
        orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k hmn f hf := by
  subst hmn hnp e
  simp only [orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_rfl]
  exact orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k _ _ _ f g hf hg

/-- **Identity law of `orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq`.** For the identity of
a space `M` charted on `HalfSpaceOrSelf m`, the isomorphism `(𝟙 M)^* 𝔬_M ≅ 𝔬_M` is
`TopCat.Sheaf.pullbackIdIso` at `𝔬_M`: the identity law
`orientationSheafPullbackIsoOfIsLocalHomeomorph_id` for any proof of `m = m`. -/
theorem orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq_id (h : m = m)
    (hid : IsLocalHomeomorph (ContinuousMap.id M)) :
    orientationSheafPullbackIsoOfIsLocalHomeomorphOfEq k h (ContinuousMap.id M) hid =
      (TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of M)).app
        (orientationSheaf k M (modelWithCornersHalfSpaceOrSelf m)) :=
  orientationSheafPullbackIsoOfIsLocalHomeomorph_id k _ hid

end HalfSpaceOrSelf

end LocalHomeomorph

section FinrankEq

open Module

variable {N : Type w} [TopologicalSpace N] [T2Space N]
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)

section Equivariant

variable [ChartedSpace H₁ M] [ChartedSpace H₂ M]

/-- **The change of models is equivariant.** For two charted structures on `M`, on models `I₁`
and `I₂` on spaces of the same dimension, with the same interior, and an action `ρ` of a monoid on
`M` by homeomorphisms, the identification of the two orientation sheaves of `M` is equivariant for
their equivariant structures `orientationSheafEquivariantStructure`. -/
theorem isHom_eqToHom_orientationSheafEquivariantStructure {G : Type*} [Monoid G]
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (ρ : G →* (M ≃ₜ M)) :
    EquivariantStructure.IsHom (orientationSheafEquivariantStructure k I₁ ρ)
      (orientationSheafEquivariantStructure k I₂ ρ)
      (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)) where
  comm g := by
    rw [orientationSheafEquivariantStructure_iso_hom, orientationSheafEquivariantStructure_iso_hom]
    -- the square is that of the underlying morphisms of presheaves of the square of sheaves
    exact congrArg (fun φ ↦ φ.hom)
      (pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfHomeomorph_hom k I₁ I₂ I₁ I₂
        hE hM hM (ρ g))

end Equivariant

section Pullback

variable [ChartedSpace H₁ M] [ChartedSpace H₂ N]

/-- **The pullback of the orientation sheaf along a homeomorphism, across models of the same
dimension.** For a homeomorphism `φ : M ≃ₜ N`, with `M` charted with `I₁` on `E₁` and `N` with `I₂`
on `E₂` of the same finite dimension, the pullback along `φ` of the orientation sheaf of `N` is
isomorphic to the orientation sheaf of `M`: through `orientationSheafPullbackIsoOfIsLocalHomeomorph`
for the charts of `N` pulled back to `M` along `φ`, followed by the equality of the orientation
sheaf of `M` for those charts with that for `I₁`. -/
def orientationSheafPullbackIsoOfFinrankEq (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap)).obj
        (orientationSheaf k N I₂) ≅
      orientationSheaf k M I₁ :=
  letI : ChartedSpace H₂ M := φ.symm.chartedSpace
  orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I₂ φ.toContinuousMap φ.isLocalHomeomorph ≪≫
    eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
      (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE)).symm

theorem orientationSheafPullbackIsoOfFinrankEq_def (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : M ≃ₜ N) :
    orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE φ =
      letI : ChartedSpace H₂ M := φ.symm.chartedSpace
      orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I₂ φ.toContinuousMap
          φ.isLocalHomeomorph ≪≫
        eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
          (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE)).symm :=
  (rfl)

/-- **The pullback across models of the same dimension is the adjoint transpose of the
pushforward, along `TopCat.ofHom`.** For a homeomorphism `φ : M ≃ₜ N` with `M`
charted on `E₁` and `N` on `E₂` of the same finite dimension, with both sides read as
morphisms into the pushforward along `TopCat.ofHom φ.toContinuousMap`, the map along which
`orientationSheafPullbackIsoOfFinrankEq` pulls back: the transpose of `φ^* 𝔬_N ⟶ 𝔬_M` is the
inverse `𝔬_N ⟶ φ_* 𝔬_M` of `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`, whose target
is the pushforward along `(TopCat.isoOfHomeo φ).hom`, followed by the identification
`TopCat.Sheaf.pushforwardEq` for `TopCat.isoOfHomeo_hom`. -/
theorem homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom_eq_inv_comp_pushforwardEq
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.ofHom φ.toContinuousMap)).homEquiv _ _
        (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE φ).hom =
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).inv ≫
        (TopCat.Sheaf.pushforwardEq (ModuleCat.{w} k)
          (TopCat.isoOfHomeo_hom (X := TopCat.of M) (Y := TopCat.of N) φ)).hom.app
          (orientationSheaf k M I₁) := by
  -- both are built from the charts of `N` pulled back along `φ`
  let : ChartedSpace H₂ M := φ.symm.chartedSpace
  have hφ : (orientationSheafPushforwardIsoOfHomeomorph k I₂ I₂ φ).inv ≫
      (TopCat.Sheaf.pushforwardEq (ModuleCat.{w} k)
        (TopCat.isoOfHomeo_hom (X := TopCat.of M) (Y := TopCat.of N) φ)).hom.app
        (orientationSheaf k M I₂) =
      (orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂ φ.toContinuousMap
        φ.isHomeomorph).inv := by
    rw [Iso.inv_comp_eq,
      orientationSheafPushforwardIsoOfHomeomorph_hom_eq_pushforwardEq_hom_app_comp, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  rw [orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def, Iso.trans_inv, Functor.mapIso_inv,
    eqToIso.inv, Category.assoc, NatTrans.naturality, reassoc_of% hφ,
    orientationSheafPullbackIsoOfFinrankEq_def, Iso.trans_hom, eqToIso.hom,
    Adjunction.homEquiv_naturality_right]
  -- `exact`, not `rw`: the transport is stated for `φ.isHomeomorph`, whose type names the
  -- coercion of `φ` and not that of `φ.toContinuousMap`
  exact eq_whisker (homEquiv_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k I₂ I₂ _ _) _

/-- **The pullback across models of the same dimension is the adjoint transpose of the
pushforward.** For a homeomorphism `φ : M ≃ₜ N`, with `M` charted on `E₁` and `N` on `E₂` of the
same finite dimension, the adjunction `TopCat.Sheaf.pullbackPushforwardAdjunction` along
`(TopCat.isoOfHomeo φ).hom` sends the morphism `φ^* 𝔬_N ⟶ 𝔬_M` of
`orientationSheafPullbackIsoOfFinrankEq`, read on the pullback along `(TopCat.isoOfHomeo φ).hom`
through the equality `TopCat.isoOfHomeo_hom`, to the inverse `𝔬_N ⟶ φ_* 𝔬_M` of
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`. -/
theorem homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom).homEquiv _ _
        (eqToHom (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
            (orientationSheaf k N I₂))
            (TopCat.isoOfHomeo_hom (X := TopCat.of M) (Y := TopCat.of N) φ)) ≫
          (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE φ).hom) =
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).inv := by
  rw [TopCat.Sheaf.pullbackPushforwardAdjunction_homEquiv_eqToHom_comp (TopCat.isoOfHomeo_hom _),
    homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom_eq_inv_comp_pushforwardEq, Category.assoc,
    Iso.hom_inv_id_app, Category.comp_id]

/-- **The pullback across models of the same dimension is equivariant.** Let groups `G` and `G'`
act on `M` and `N` by homeomorphisms through `σ` and `ρ`, let `π : G →* G'`, and let `φ : M ≃ₜ N`
satisfy `φ (σ g x) = ρ (π g) (φ x)`. Then the isomorphism `φ^* 𝔬_N ≅ 𝔬_M` of
`orientationSheafPullbackIsoOfFinrankEq` is equivariant, from the pullback along `φ` of the
equivariant structure of `𝔬_N` restricted along `π` to the equivariant structure of `𝔬_M`. -/
theorem isHom_orientationSheafPullbackIsoOfFinrankEq_hom {G G' : Type*} [Group G] [Group G']
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (σ : G →* (M ≃ₜ M)) (ρ : G' →* (N ≃ₜ N)) (π : G →* G')
    (φ : M ≃ₜ N) (hφσ : ∀ g x, φ (σ g x) = ρ (π g) (φ x)) :
    EquivariantStructure.IsHom
      (((orientationSheafEquivariantStructure k I₂ ρ).comap π).pullback
        (TopCat.ofHom φ.toContinuousMap) hφσ)
      (orientationSheafEquivariantStructure k I₁ σ)
      (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE φ).hom := by
  let : ChartedSpace H₂ M := φ.symm.chartedSpace
  rw [orientationSheafPullbackIsoOfFinrankEq_def, Iso.trans_hom, eqToIso.hom]
  exact (isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom k I₂ I₂ σ ρ π φ.toContinuousMap
    φ.isLocalHomeomorph hφσ).comp (isHom_eqToHom_orientationSheafEquivariantStructure k I₂ I₁
      hE.symm (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE).symm σ)

/-- **The transport across models of the same dimension is equivariant.** Let a monoid `G` act
on `M` and `N` by homeomorphisms through `σ` and `ρ`, and let `φ : M ≃ₜ N` satisfy
`φ (σ g x) = ρ g (φ x)`. Then the transport `φ_* 𝔬_M ≅ 𝔬_N` of
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` is equivariant, from the pushforward along
`φ` of the equivariant structure of `𝔬_M` to the equivariant structure of `𝔬_N`. -/
theorem isHom_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom {G : Type*} [Monoid G]
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (σ : G →* (M ≃ₜ M)) (ρ : G →* (N ≃ₜ N)) (φ : M ≃ₜ N)
    (hφ : ∀ g x, φ (σ g x) = ρ g (φ x)) :
    EquivariantStructure.IsHom
      ((orientationSheafEquivariantStructure k I₁ σ).pushforward
        (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ).hom hφ)
      (orientationSheafEquivariantStructure k I₂ ρ)
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).hom := by
  let : ChartedSpace H₂ M := φ.symm.chartedSpace
  rw [orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom]
  exact ((isHom_eqToHom_orientationSheafEquivariantStructure k I₁ I₂ hE
    (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE) σ).pushforward _ hφ).comp
    (isHom_orientationSheafPushforwardIsoOfHomeomorph_hom k I₂ I₂ σ ρ φ hφ)

/-- **Across models of the same dimension, the transport along a homeomorphism is the pullback
along its inverse.** Let `M` be charted with `I₁` on `E₁` and `N` with `I₂` on `E₂`, of the same
finite dimension, and let `φ : M ≃ₜ N` be a homeomorphism. The identification
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` of the pullback along `φ⁻¹` of `𝔬_M` with its
pushforward along `φ`, followed by the transport `φ_* 𝔬_M ≅ 𝔬_N` of
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`, is the isomorphism `(φ⁻¹)^* 𝔬_M ≅ 𝔬_N`
of `orientationSheafPullbackIsoOfFinrankEq` for `φ⁻¹`, `𝔬_M` and `𝔬_N` the orientation
sheaves. The pullback along `φ⁻¹` is written `(TopCat.isoOfHomeo φ).inv` on the left and
`TopCat.ofHom φ.symm.toContinuousMap` on the right, joined by the transport `eqToHom` along
`TopCat.isoOfHomeo_inv`. -/
@[reassoc]
theorem
pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) :
    (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ)).hom.app
          (orientationSheaf k M I₁) ≫
        (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).hom =
      eqToHom (congrArg (fun g ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) g).obj
          (orientationSheaf k M I₁))
          (TopCat.isoOfHomeo_inv (X := TopCat.of M) (Y := TopCat.of N) φ)) ≫
        (orientationSheafPullbackIsoOfFinrankEq k I₂ I₁ hE.symm φ.symm).hom := by
  -- the charts of `N` pulled back to `M`, as in the transport, and those of `M` pushed to `N`,
  -- as in the pullback along `φ⁻¹`
  let : ChartedSpace H₂ M := φ.symm.chartedSpace
  let : ChartedSpace H₁ N := φ.symm.symm.chartedSpace
  have hM := φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE
  have hN := φ.symm.modelWithCornersInterior_eq_symm_chartedSpace I₂ I₁ hE.symm
  rw [orientationSheafPullbackIsoOfFinrankEq_def, Iso.trans_hom, eqToIso.hom,
    orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_def, Iso.trans_hom, Functor.mapIso_hom,
    eqToIso.hom, pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfHomeomorph_hom k I₁
      I₂ I₁ I₂ hE hM hN.symm]
  -- the lemma's name is too long to be indented
  exact
pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfHomeomorph_hom_eq_assoc
      k I₁ I₁ φ _

/-- **The inverse base change of the orientation sheaf along a homeomorphism across models.**
Let `φ : M ≃ₜ N` be a homeomorphism, `M` charted on `I₁` on `E₁` and `N` on `I₂` on `E₂` with
`dim E₁ = dim E₂`, and let `φ_C : C ≃ₜ D` agree with `φ` on subsets `C ⊆ M` and `D ⊆ N`, with
inclusions `i'` and `i`. The inverse `(φ_C)_* i'^* 𝔬_M ⟶ i^* φ_* 𝔬_M` of the base change
isomorphism `TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso` of the square
`i ∘ φ_C = φ ∘ i'`, followed by `i^*` of the transport
`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` along `φ`, is the inverse of
`TopCat.Sheaf.pullbackInvIsoPushforwardHom` for `φ_C`, then the identification
`φ_C⁻¹^* i'^* ≅ i^* φ⁻¹^*` of the pullbacks along the two factorizations of `D → M`
(`TopCat.Sheaf.pullbackCompIsoOfEq`), then `i^*` of the comparison
`orientationSheafPullbackIsoOfFinrankEq` along `φ⁻¹`. Here `𝔬_M` is the orientation sheaf of
`M` for `I₁`. In the base change square, `φ` and `φ_C` are written `(TopCat.isoOfHomeo φ).hom` and
`(TopCat.isoOfHomeo φ_C).hom`. In the identification of the pullbacks, the inverse of `φ_C` is
`(TopCat.isoOfHomeo φ_C).inv` and that of `φ` is `TopCat.ofHom φ.symm.toContinuousMap`, the map
along which `orientationSheafPullbackIsoOfFinrankEq` pulls back. -/
theorem baseChangeIso_inv_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom
    {C : Set M} {D : Set N} (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M ≃ₜ N) (φC : C ≃ₜ D)
    (hφC : ∀ x, (φC x : N) = φ x) :
    (TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ)
          (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of D) φC)
          (f' := TopCat.ofHom (ContinuousMap.subtypeVal C))
          (f := TopCat.ofHom (ContinuousMap.subtypeVal D)) (by ext x; simp [hφC])).inv.app
          (orientationSheaf k M I₁) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal D))).map
          (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).hom =
      (TopCat.Sheaf.pullbackInvIsoPushforwardHom (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of D) φC)).inv.app
          ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
            (TopCat.ofHom (ContinuousMap.subtypeVal C))).obj (orientationSheaf k M I₁)) ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of D) φC).inv)
          (g := TopCat.ofHom (ContinuousMap.subtypeVal C))
          (h := TopCat.ofHom (ContinuousMap.subtypeVal D) ≫ TopCat.ofHom φ.symm.toContinuousMap)
          (by
            ext x
            exact Equiv.symm_apply_comm_of_apply_comm φC.toEquiv φ.toEquiv hφC x)
          ).hom.app (orientationSheaf k M I₁) ≫
        (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (f := TopCat.ofHom (ContinuousMap.subtypeVal D))
          (g := TopCat.ofHom φ.symm.toContinuousMap) rfl).inv.app
          (orientationSheaf k M I₁) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal D))).map
          (orientationSheafPullbackIsoOfFinrankEq k I₂ I₁ hE.symm φ.symm).hom := by
  -- the lemma's name is too long to be indented
  have hφ :=
pullbackInvIsoPushforwardHom_hom_app_comp_orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom
      k I₁ I₂ hE φ
  rw [TopCat.Sheaf.pullbackPushforwardBaseChangeIsoOfIso_inv_app_eq_pullbackInvIsoPushforwardHom
      (ModuleCat.{w} k) (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of N) φ)
      (TopCat.isoOfHomeo (X := TopCat.of C) (Y := TopCat.of D) φC),
    Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp,
    TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_pullback_map_eqToHom_assoc _
      (TopCat.isoOfHomeo_inv (X := TopCat.of M) (Y := TopCat.of N) φ)]
  -- what is left are two identifications `φ_C⁻¹^* i'^* ≅ i^* φ⁻¹^*`, through the pullback along
  -- the composite written once with `(TopCat.isoOfHomeo φ).inv` and once with
  -- `TopCat.ofHom φ.symm.toContinuousMap`; they agree since neither depends on how the composite
  -- is written (`TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq`)
  refine whisker_eq _ ?_
  simp only [← Category.assoc]
  refine eq_whisker ?_ _
  simp only [← Iso.app_hom, ← Iso.app_inv]
  rw [Iso.comp_inv_eq, Category.assoc, ← Iso.inv_comp_eq]
  simp only [Iso.app_hom, Iso.app_inv]
  exact TopCat.Sheaf.pullbackCompIsoOfEq_inv_app_comp_hom_app_of_eq _ _ _ _ _

end Pullback

section PullbackRefl

variable [ChartedSpace H₁ M] [ChartedSpace H₂ M]

/-- **The pullback across models of the same dimension along the identity.** For `M` charted
with `I₁` and with `I₂`, on spaces of the same finite dimension, with the same manifold interior
for both, the morphism `refl^* 𝔬_M(I₂) ⟶ 𝔬_M(I₁)` of `orientationSheafPullbackIsoOfFinrankEq`
along `Homeomorph.refl M` is the identification of `refl^*` with `(𝟙 M)^*`, followed by
`TopCat.Sheaf.pullbackIdIso` and the equality of the two orientation sheaves. The first factor
is written out, so that `pullbackIdIso` is used only at the identity of `M`. -/
theorem orientationSheafPullbackIsoOfFinrankEq_refl_hom (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (hM : I₁.interior M = I₂.interior M) :
    (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE (Homeomorph.refl M)).hom =
      eqToHom (congrArg (fun g ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) g).obj
          (orientationSheaf k M I₂))
          (by rw [Homeomorph.toContinuousMap_refl, TopCat.ofHom_id] :
            TopCat.ofHom (Homeomorph.refl M).toContinuousMap = 𝟙 (TopCat.of M))) ≫
        (TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of M)).hom.app
          (orientationSheaf k M I₂) ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM).symm := by
  have hE₂ : finrank ℝ E₂ = finrank ℝ E₂ := rfl
  have hI₂ : I₂.interior M = I₂.interior M := rfl
  -- `@`: the charts of `M` pulled back along the identity are a second instance on `H₂`
  have h :=
    @pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
      k _ M M _ _ _ _ E₂ E₂ _ _ _ _ _ _ H₂ H₂ H₂ H₂ _ _ _ _ I₂ I₂ I₂ I₂
      (Homeomorph.refl M).symm.chartedSpace _ _ _ hE₂
      (by
        exact ((Homeomorph.refl M).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂
          hE).symm.trans hM) hI₂ (Homeomorph.refl M).toContinuousMap
      (Homeomorph.refl M).isLocalHomeomorph
  have hid : orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I₂
      (Homeomorph.refl M).toContinuousMap (Homeomorph.refl M).isLocalHomeomorph =
      (TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of M)).app (orientationSheaf k M I₂) :=
    orientationSheafPullbackIsoOfIsLocalHomeomorph_id k I₂ _
  rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, hid, Iso.app_hom] at h
  -- the statement with `pullbackIdIso` at the site of `refl`, which is `𝟙 M` by definition
  have h₁ : (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE (Homeomorph.refl M)).hom =
      (TopCat.Sheaf.pullbackIdIso (ModuleCat.{w} k) (TopCat.of M)).hom.app
          (orientationSheaf k M I₂) ≫
        eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM).symm := by
    rw [orientationSheafPullbackIsoOfFinrankEq_def, Iso.trans_hom, eqToIso.hom, h]
    simp
  -- the first factor on the right is `eqToHom` between objects equal by definition
  exact h₁.trans (Category.id_comp _).symm

end PullbackRefl

section PullbackTrans

variable {P : Type w} [TopologicalSpace P] [T2Space P]
  {E₃ : Type w} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃] [FiniteDimensional ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] (I₃ : ModelWithCorners ℝ E₃ H₃)
  [ChartedSpace H₁ M] [ChartedSpace H₂ N] [ChartedSpace H₃ P]

/-- **The pullback across models respects composition.** For homeomorphisms `f : M ≃ₜ N` and
`g : N ≃ₜ P`, with `M`, `N`, `P` charted on `E₁`, `E₂`, `E₃` of the same finite dimension, `f^*`
of the transport `g^* 𝔬_P ≅ 𝔬_N` of `orientationSheafPullbackIsoOfFinrankEq`, followed by the
transport `f^* 𝔬_N ≅ 𝔬_M`, is the identification `f^* g^* ≅ (f.trans g)^*` of
`TopCat.Sheaf.pullbackCompIsoOfEq` followed by the transport along `f.trans g`. This is the
pullback form of `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_hom_trans`. -/
theorem orientationSheafPullbackIsoOfFinrankEq_hom_trans (hE₁₂ : finrank ℝ E₁ = finrank ℝ E₂)
    (hE₂₃ : finrank ℝ E₂ = finrank ℝ E₃) (f : M ≃ₜ N) (g : N ≃ₜ P) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f.toContinuousMap)).map
        (orientationSheafPullbackIsoOfFinrankEq k I₂ I₃ hE₂₃ g).hom ≫
      (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE₁₂ f).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom f.toContinuousMap)
        (g := TopCat.ofHom g.toContinuousMap) (h := TopCat.ofHom (f.trans g).toContinuousMap)
        (by ext; rfl)).hom.app (orientationSheaf k P I₃) ≫
      (orientationSheafPullbackIsoOfFinrankEq k I₁ I₃ (hE₁₂.trans hE₂₃) (f.trans g)).hom := by
  -- the charts of `P` pulled back to `N` along `g` and to `M` along `f.trans g`, and those of
  -- `N` pulled back to `M` along `f`
  let cN : ChartedSpace H₃ N := g.symm.chartedSpace
  let cM : ChartedSpace H₃ M := (f.trans g).symm.chartedSpace
  let _ : ChartedSpace H₂ M := f.symm.chartedSpace
  have hN := g.modelWithCornersInterior_eq_symm_chartedSpace I₂ I₃ hE₂₃
  have hM := (f.trans g).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₃ (hE₁₂.trans hE₂₃)
  have hM₂ := f.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE₁₂
  -- the isomorphism along `f` for the charts of `N` pulled back from `P`
  have hch :=
    pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
      k I₃ I₂ I₃ I₂ hE₂₃.symm (hM.symm.trans hM₂) hN.symm f.toContinuousMap f.isLocalHomeomorph
  -- the triangle of the isomorphisms along local homeomorphisms, all charted on `E₃`
  have htri := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k I₃ I₃ I₃
    f.toContinuousMap g.toContinuousMap (f.trans g).toContinuousMap f.isLocalHomeomorph
    g.isLocalHomeomorph (f.trans g).isLocalHomeomorph rfl
  rw [Iso.comp_inv_eq, Category.assoc] at htri
  simp only [orientationSheafPullbackIsoOfFinrankEq_def, Iso.trans_hom, eqToIso.hom,
    Functor.map_comp, Category.assoc]
  rw [reassoc_of% hch, reassoc_of% htri, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]

end PullbackTrans

section ChangeOfModels

variable {M' : Type w} [TopologicalSpace M'] [T2Space M'] {N' : Type w} [TopologicalSpace N']
  [T2Space N'] {H₁' : Type*} [TopologicalSpace H₁'] (J₁ : ModelWithCorners ℝ E₁ H₁')
  {H₂' : Type*} [TopologicalSpace H₂'] (J₂ : ModelWithCorners ℝ E₂ H₂')

/-- **`orientationSheafPullbackIsoOfFinrankEq` and `orientationSheafPullbackIsoOfIsLocalHomeomorph`
around a commutative square.** Let `M'` and `N'` be charted with corners on models `I₁` and `J₁`
on `E₁`, and `M` and `N` on models `I₂` and `J₂` on `E₂`, with `dim E₁ = dim E₂`. Let
`φ : M' ≃ₜ M` and `χ : N' ≃ₜ N` be homeomorphisms and `ψ : M → N`, `ψ' : M' → N'` local
homeomorphisms with `ψ ∘ φ = χ ∘ ψ'`. Two morphisms `φ^* ψ^* 𝔬_N ⟶ 𝔬_M'` agree:

* `φ^*` of the isomorphism `ψ^* 𝔬_N ≅ 𝔬_M` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`,
  then the isomorphism `φ^* 𝔬_M ≅ 𝔬_M'` of `orientationSheafPullbackIsoOfFinrankEq`;
* the identification `φ^* ψ^* ≅ ψ'^* χ^*` of `TopCat.Sheaf.pullbackCompIsoOfComm`, then `ψ'^*` of
  the isomorphism `χ^* 𝔬_N ≅ 𝔬_N'` of `orientationSheafPullbackIsoOfFinrankEq`, then the
  isomorphism `ψ'^* 𝔬_N' ≅ 𝔬_M'` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`. -/
theorem
    orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph
    [ChartedSpace H₁ M'] [ChartedSpace H₁' N'] [ChartedSpace H₂ M] [ChartedSpace H₂' N]
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M' ≃ₜ M) (χ : N' ≃ₜ N) (ψ : C(M, N))
    (ψ' : C(M', N')) (hψ : IsLocalHomeomorph ψ) (hψ' : IsLocalHomeomorph ψ')
    (hw : ∀ x, ψ (φ x) = χ (ψ' x)) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ ψ hψ).hom ≫
      (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE φ).hom =
    (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) (f := TopCat.ofHom φ.toContinuousMap)
        (g := TopCat.ofHom ψ) (f' := TopCat.ofHom ψ') (g' := TopCat.ofHom χ.toContinuousMap)
        (by ext x; exact hw x)).hom.app (orientationSheaf k N J₂) ≫
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ')).map
        (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE χ).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ J₁ ψ' hψ').hom := by
  -- the charts of `M` and `N` pulled back to `M'` and `N'`
  let c₁ : ChartedSpace H₂ M' := φ.symm.chartedSpace
  let c₂ : ChartedSpace H₂' N' := χ.symm.chartedSpace
  have hM' := φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE
  have hN' := χ.modelWithCornersInterior_eq_symm_chartedSpace J₁ J₂ hE
  rw [orientationSheafPullbackIsoOfFinrankEq_def, orientationSheafPullbackIsoOfFinrankEq_def]
  simp only [Iso.trans_hom, eqToIso.hom, Functor.map_comp, Category.assoc]
  -- move the change of models of `N'` past the isomorphism along `ψ'`
  rw [pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
    k I₂ I₁ J₂ J₁ hE.symm hM'.symm hN'.symm ψ' hψ']
  -- what is left is the square of the isomorphisms along the four local homeomorphisms
  rw [reassoc_of% (orientationSheafPullbackIsoOfIsLocalHomeomorph_comm k I₂ J₂ I₂ J₂
    φ.toContinuousMap ψ ψ' χ.toContinuousMap φ.isLocalHomeomorph hψ hψ' χ.isLocalHomeomorph hw)]

/-- **The transport along a homeomorphism after the isomorphism of a local homeomorphism.** Let
`φ : M ≃ₜ N` be a homeomorphism and `ψ : N → P`, `ψ' : M → P` local homeomorphisms with
`ψ ∘ φ = ψ'`, the spaces charted with corners on the same `E`, with models `I₁`, `I₂` and `I'`.
Then `φ^*` of the isomorphism `ψ^* 𝔬_P ≅ 𝔬_N` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`,
followed by the transport `φ^* 𝔬_N ≅ 𝔬_M` of `orientationSheafPullbackIsoOfFinrankEq`, is the
identification `φ^* ψ^* ≅ ψ'^*` of `TopCat.Sheaf.pullbackCompIsoOfEq` followed by the isomorphism
`ψ'^* 𝔬_P ≅ 𝔬_M`. -/
theorem orientationSheafPullbackIsoOfFinrankEq_comp_of_eq (k : Type w) [Ring k] {M N P : Type w}
    [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P] [T2Space M] [T2Space N]
    [T2Space P] {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H₁ H₂ H' : Type*} [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H']
    (I₁ : ModelWithCorners ℝ E H₁) (I₂ : ModelWithCorners ℝ E H₂)
    (I' : ModelWithCorners ℝ E H') [ChartedSpace H₁ M] [ChartedSpace H₂ N] [ChartedSpace H' P]
    (φ : M ≃ₜ N) (ψ : C(N, P)) (ψ' : C(M, P)) (hψ : IsLocalHomeomorph ψ)
    (hψ' : IsLocalHomeomorph ψ') (hw : ∀ x, ψ (φ x) = ψ' x) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom φ.toContinuousMap)).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ I' ψ hψ).hom ≫
      (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ rfl φ).hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom φ.toContinuousMap)
        (g := TopCat.ofHom ψ) (h := TopCat.ofHom ψ') (by ext x; exact hw x)).hom.app
        (orientationSheaf k P I') ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ I' ψ' hψ').hom := by
  -- the charts of `N` pulled back to `M`
  let c : ChartedSpace H₂ M := φ.symm.chartedSpace
  have hc := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k I₂ I₂ I'
    φ.toContinuousMap ψ ψ' φ.isLocalHomeomorph hψ hψ' (ContinuousMap.ext hw)
  rw [Iso.comp_inv_eq, Category.assoc] at hc
  rw [orientationSheafPullbackIsoOfFinrankEq_def, Iso.trans_hom, eqToIso.hom, reassoc_of% hc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_comp_eqToHom]
  exact (φ.modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ rfl).symm

/-- **`orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph` and
`orientationSheafPullbackIsoOfIsLocalHomeomorph` around a commutative square.** With the spaces,
models and maps of
`orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph`, so
`ψ ∘ φ = χ ∘ ψ'`, two morphisms `ψ^* χ_* 𝔬_N' ⟶ 𝔬_M` agree:

* the base change morphism `ψ^* χ_* 𝔬_N' ⟶ φ_* ψ'^* 𝔬_N'` of the square
  (`TopCat.Sheaf.pullbackPushforwardBaseChange`), then `φ_*` of the isomorphism
  `ψ'^* 𝔬_N' ≅ 𝔬_M'` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`, then the isomorphism
  `φ_* 𝔬_M' ≅ 𝔬_M` of `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`;
* `ψ^*` of the isomorphism `χ_* 𝔬_N' ≅ 𝔬_N` of
  `orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph`, then the isomorphism `ψ^* 𝔬_N ≅ 𝔬_M` of
  `orientationSheafPullbackIsoOfIsLocalHomeomorph`.

In `TopCat`, the maps `N' → N` and `M' → M` of the square are written `(TopCat.isoOfHomeo χ).hom`
and `(TopCat.isoOfHomeo φ).hom`, as in the sources of the transports along `χ` and `φ`.

Since `φ` is a homeomorphism, the base change morphism is an isomorphism
(`TopCat.Sheaf.pullbackPushforwardBaseChangeIso`). -/
@[reassoc]
theorem orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph_comm_pullbackIsoOfIsLocalHomeomorph
    [ChartedSpace H₁ M'] [ChartedSpace H₁' N'] [ChartedSpace H₂ M] [ChartedSpace H₂' N]
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : M' ≃ₜ M) (χ : N' ≃ₜ N) (ψ : C(M, N))
    (ψ' : C(M', N')) (hψ : IsLocalHomeomorph ψ) (hψ' : IsLocalHomeomorph ψ')
    (hw : ∀ x, ψ (φ x) = χ (ψ' x)) :
    (TopCat.Sheaf.pullbackPushforwardBaseChange (ModuleCat.{w} k) (f' := TopCat.ofHom ψ')
        (i := (TopCat.isoOfHomeo (X := TopCat.of N') (Y := TopCat.of N) χ).hom)
        (i' := (TopCat.isoOfHomeo (X := TopCat.of M') (Y := TopCat.of M) φ).hom)
        (f := TopCat.ofHom ψ) (by ext x; exact (hw x).symm)).app (orientationSheaf k N' J₁) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.isoOfHomeo (X := TopCat.of M') (Y := TopCat.of M) φ).hom).map
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ J₁ ψ' hψ').hom ≫
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).hom =
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ)).map
        (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k J₁ J₂ hE χ).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ ψ hψ).hom := by
  have hsq : TopCat.ofHom ψ' ≫ (TopCat.isoOfHomeo (X := TopCat.of N') (Y := TopCat.of N) χ).hom =
      (TopCat.isoOfHomeo (X := TopCat.of M') (Y := TopCat.of M) φ).hom ≫ TopCat.ofHom ψ := by
    ext x; exact (hw x).symm
  -- the pushforward isomorphisms along `φ` and `χ` are the adjoint transposes of the pullback ones,
  -- which pull back along `TopCat.ofHom φ.toContinuousMap`, read here through the equality of the
  -- pullbacks along it and along `(TopCat.isoOfHomeo φ).hom` (and the same for `χ`)
  have hφ : (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M') (Y := TopCat.of M) φ).hom).unit.app
          (orientationSheaf k M I₂) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of M') (Y := TopCat.of M) φ).hom).map
          (eqToHom (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
            (orientationSheaf k M I₂))
            (TopCat.isoOfHomeo_hom (X := TopCat.of M') (Y := TopCat.of M) φ)) ≫
          (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE φ).hom) =
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).inv := by
    exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans
      (homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom k I₁ I₂ hE φ)
  have hχ : (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of N') (Y := TopCat.of N) χ).hom).unit.app
          (orientationSheaf k N J₂) ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.isoOfHomeo (X := TopCat.of N') (Y := TopCat.of N) χ).hom).map
          (eqToHom (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
            (orientationSheaf k N J₂))
            (TopCat.isoOfHomeo_hom (X := TopCat.of N') (Y := TopCat.of N) χ)) ≫
          (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE χ).hom) =
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k J₁ J₂ hE χ).inv := by
    exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans
      (homEquiv_orientationSheafPullbackIsoOfFinrankEq_hom k J₁ J₂ hE χ)
  have hbc := TopCat.Sheaf.pullbackPushforwardBaseChange_naturality (ModuleCat.{w} k) hsq
    (eqToHom (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
      (orientationSheaf k N J₂)) (TopCat.isoOfHomeo_hom (X := TopCat.of N') (Y := TopCat.of N) χ)) ≫
      (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE χ).hom)
  have hu := (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{w} k)
    (TopCat.isoOfHomeo (X := TopCat.of M') (Y := TopCat.of M) φ).hom).unit.naturality
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ ψ hψ).hom
  simp only [Functor.comp_map, Functor.id_map] at hu
  rw [← cancel_epi ((TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ)).map
      (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k J₁ J₂ hE χ).inv),
    ← cancel_mono (orientationSheafPushforwardIsoOfFinrankEqOfHomeomorph k I₁ I₂ hE φ).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← Functor.map_comp_assoc,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  -- the units along `χ` and `φ` and the base change morphism
  have hs := (open TopCat.Sheaf in
    pullback_map_pullbackPushforwardAdjunction_unit_app_comp_pullbackPushforwardBaseChange_app
      (ModuleCat.{w} k) hsq (orientationSheaf k N J₂))
  rw [← hφ, ← hχ, Functor.map_comp, Category.assoc, reassoc_of% hbc, reassoc_of% hs,
    reassoc_of% hu]
  simp only [← Functor.map_comp]
  -- what remains is the pushforward along `φ` of the square of pullback isomorphisms, with the
  -- pullbacks along `φ` and `χ` read through their equalities with those along
  -- `TopCat.ofHom φ.toContinuousMap` and `TopCat.ofHom χ.toContinuousMap`, along which the square
  -- is stated
  have key : ∀ (a : TopCat.of M' ⟶ TopCat.of M) (b : TopCat.of N' ⟶ TopCat.of N)
      (ha : a = TopCat.ofHom φ.toContinuousMap) (hb : b = TopCat.ofHom χ.toContinuousMap)
      (hab : a ≫ TopCat.ofHom ψ = TopCat.ofHom ψ' ≫ b),
      (TopCat.Sheaf.pullbackCompIsoOfComm (ModuleCat.{w} k) hab).hom.app
          (orientationSheaf k N J₂) ≫
        (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ')).map
          (eqToHom (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
            (orientationSheaf k N J₂)) hb) ≫
            (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE χ).hom) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ J₁ ψ' hψ').hom =
      (TopCat.Sheaf.pullback (ModuleCat.{w} k) a).map
          (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ ψ hψ).hom ≫
        eqToHom (congrArg (fun f ↦ (TopCat.Sheaf.pullback (ModuleCat.{w} k) f).obj
          (orientationSheaf k M I₂)) ha) ≫
        (orientationSheafPullbackIsoOfFinrankEq k I₁ I₂ hE φ).hom := by
    rintro a b rfl rfl hab
    simp only [eqToHom_refl, Category.id_comp]
    exact
      (orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph
        k I₁ I₂ J₁ J₂ hE φ χ ψ ψ' hψ hψ' hw).symm
  exact whisker_eq _ (congrArg _
    (key _ _ (TopCat.isoOfHomeo_hom _) (TopCat.isoOfHomeo_hom _) hsq.symm))

/-- **`orientationSheafPullbackIsoOfFinrankEq` before a comparison along a composite.** Let `M'`
be charted with corners on models `I₁` on `E₁` and `I₂` on `E₂`, with `dim E₁ = dim E₂` and the
same manifold interior for both, let `N'` be charted on `J₁` and `N` on `J₂`, let `χ : N' ≃ₜ N` be
a homeomorphism and `ψ' : M' → N'`, `ψ : M' → N` local homeomorphisms with `χ ∘ ψ' = ψ`. Then
`ψ'^*` of the inverse of the isomorphism `χ^* 𝔬_N ≅ 𝔬_N'` of
`orientationSheafPullbackIsoOfFinrankEq`, followed by the identification `ψ'^* χ^* ≅ ψ^*` and the
isomorphism `ψ^* 𝔬_N(J₂) ≅ 𝔬_M'(I₂)` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`, is
the isomorphism `ψ'^* 𝔬_N'(J₁) ≅ 𝔬_M'(I₁)` followed by the equality of the two orientation
sheaves of `M'`. -/
theorem pullback_map_orientationSheafPullbackIsoOfFinrankEq_inv_comp_pullbackIsoOfIsLocalHomeomorph
    [ChartedSpace H₁ M'] [ChartedSpace H₂ M'] [ChartedSpace H₁' N'] [ChartedSpace H₂' N]
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M' = I₂.interior M') (χ : N' ≃ₜ N)
    (ψ : C(M', N)) (ψ' : C(M', N')) (hψ : IsLocalHomeomorph ψ) (hψ' : IsLocalHomeomorph ψ')
    (hw : χ.toContinuousMap.comp ψ' = ψ) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ')).map
        (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE χ).inv ≫
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ψ')
        (g := TopCat.ofHom χ.toContinuousMap) (h := TopCat.ofHom ψ) (by rw [← hw]; rfl)).hom.app
        (orientationSheaf k N J₂) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ ψ hψ).hom =
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ J₁ ψ' hψ').hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM) := by
  rw [orientationSheafPullbackIsoOfFinrankEq_def]
  let : ChartedSpace H₂' N' := χ.symm.chartedSpace
  have hc := orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_of_eq k I₂ J₂ J₂ ψ'
    χ.toContinuousMap ψ hψ' χ.isLocalHomeomorph hψ hw
  simp only [Iso.trans_inv, eqToIso.inv, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hc, Iso.inv_hom_id, Category.comp_id]
  exact pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq k
    _ _ _ _ hE hM (χ.modelWithCornersInterior_eq_symm_chartedSpace _ _ hE) ψ' hψ'

/-- **`orientationSheafPullbackIsoOfFinrankEq` before a comparison, in the forward direction.**
In the setting of
`pullback_map_orientationSheafPullbackIsoOfFinrankEq_inv_comp_pullbackIsoOfIsLocalHomeomorph`,
`ψ'^*` of the isomorphism `χ^* 𝔬_N ≅ 𝔬_N'` of `orientationSheafPullbackIsoOfFinrankEq`, followed
by the isomorphism `ψ'^* 𝔬_N'(J₁) ≅ 𝔬_M'(I₁)` of `orientationSheafPullbackIsoOfIsLocalHomeomorph`,
is the identification `ψ'^* χ^* ≅ ψ^*`, followed by the isomorphism `ψ^* 𝔬_N(J₂) ≅ 𝔬_M'(I₂)` and
the equality of the two orientation sheaves of `M'`. -/
theorem pullback_map_orientationSheafPullbackIsoOfFinrankEq_hom_comp_pullbackIsoOfIsLocalHomeomorph
    [ChartedSpace H₁ M'] [ChartedSpace H₂ M'] [ChartedSpace H₁' N'] [ChartedSpace H₂' N]
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M' = I₂.interior M') (χ : N' ≃ₜ N)
    (ψ : C(M', N)) (ψ' : C(M', N')) (hψ : IsLocalHomeomorph ψ) (hψ' : IsLocalHomeomorph ψ')
    (hw : χ.toContinuousMap.comp ψ' = ψ) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom ψ')).map
        (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE χ).hom ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ J₁ ψ' hψ').hom =
    (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) (f := TopCat.ofHom ψ')
        (g := TopCat.ofHom χ.toContinuousMap) (h := TopCat.ofHom ψ) (by rw [← hw]; rfl)).hom.app
        (orientationSheaf k N J₂) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ ψ hψ).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₂ I₁ hE.symm hM.symm) := by
  have key := (Iso.inv_comp_eq ((TopCat.Sheaf.pullback (ModuleCat.{w} k)
    (TopCat.ofHom ψ')).mapIso (orientationSheafPullbackIsoOfFinrankEq k J₁ J₂ hE χ))).1
    (pullback_map_orientationSheafPullbackIsoOfFinrankEq_inv_comp_pullbackIsoOfIsLocalHomeomorph
      k I₁ I₂ J₁ J₂ hE hM χ ψ ψ' hψ hψ' hw)
  rw [reassoc_of% key, Functor.mapIso_hom, eqToHom_trans, eqToHom_refl, Category.comp_id]

end ChangeOfModels

end FinrankEq

end SymplecticGeometry
