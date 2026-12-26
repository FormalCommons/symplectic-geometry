/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Stalk

/-!
# The equivariant structure of the orientation sheaf

Let a monoid `G` act on a Hausdorff space `M`, charted with corners on a finite-dimensional real
normed space, by homeomorphisms `ρ : G →* (M ≃ₜ M)`. Each `ρ g` transports the orientation sheaf
of `M` to itself (`SymplecticGeometry.orientationSheafPushforwardIsoOfIsHomeomorph`), and the
transport respects the identity and composition. So these isomorphisms are a `G`-equivariant
structure on `orientationSheaf k M I`, in the sense of `SymplecticGeometry.EquivariantStructure`:
`SymplecticGeometry.orientationSheafEquivariantStructure`. At a point `x` fixed by `ρ g`, the
action of `g` on the stalk at `x` (`SymplecticGeometry.EquivariantStructure.stalkAction`) is the
stalk endomorphism of the homeomorphism `ρ g`
(`SymplecticGeometry.stalkAction_orientationSheafEquivariantStructure`).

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

## Main declarations

* `SymplecticGeometry.orientationSheafEquivariantStructure`: the equivariant structure, whose
  isomorphism of `g` is the transport along `ρ g`
  (`SymplecticGeometry.orientationSheafEquivariantStructure_iso`), which on germs is the stalk
  isomorphism of `ρ g`
  (`SymplecticGeometry.orientationSheafEquivariantStructure_iso_hom_app_germ`).
* `SymplecticGeometry.stalkAction_orientationSheafEquivariantStructure`: its action on the stalk
  at a fixed point is `SymplecticGeometry.orientationSheafStalkEndOfIsHomeomorph`.
* `SymplecticGeometry.isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`: the isomorphism
  of orientation sheaves along an equivariant local homeomorphism is equivariant.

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
`orientationSheafPushforwardIsoOfIsHomeomorph` of the orientation sheaf along `ρ g`. -/
def orientationSheafEquivariantStructure {G : Type*} [Monoid G] (ρ : G →* (M ≃ₜ M)) :
    EquivariantStructure (Y := TopCat.of M) ρ (orientationSheaf k M I) where
  iso g := (TopCat.Sheaf.forget _ _).mapIso
    (orientationSheafPushforwardIsoOfIsHomeomorph k I I (ρ g).toContinuousMap (ρ g).isHomeomorph)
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
      obtain rfl : f₁₂ = f₂.comp f₁ := congrArg TopCat.Hom.hom h
      refine ((congrArg (TopCat.Sheaf.forget _ _).map
        (orientationSheafPushforwardIsoOfIsHomeomorph_hom_comp k I I I f₁ hf₁ f₂ hf₂)).trans
          ((TopCat.Sheaf.forget _ _).map_comp _ _)).trans ?_
      ext U : 2
      simp only [NatTrans.comp_app, TopCat.Presheaf.pushforwardEq_hom_app, eqToHom_refl,
        CategoryTheory.Functor.map_id, TopCat.Presheaf.Pushforward.comp_hom_app]
      -- the underlying morphism of presheaves of the pushforward of a morphism of sheaves is the
      -- pushforward of its underlying morphism (`TopCat.Sheaf.pushforward_map`), by definition
      rfl
    exact key _ _ _ _ _ _ _

/-- The isomorphism of `g` of the equivariant structure of the orientation sheaf is the transport
of the orientation sheaf along `ρ g`. -/
theorem orientationSheafEquivariantStructure_iso {G : Type*} [Monoid G] (ρ : G →* (M ≃ₜ M))
    (g : G) :
    (orientationSheafEquivariantStructure k I ρ).iso g =
      (TopCat.Sheaf.forget _ _).mapIso (orientationSheafPushforwardIsoOfIsHomeomorph k I I
        (ρ g).toContinuousMap (ρ g).isHomeomorph) :=
  (rfl)

/-- On germs, the isomorphism of `g` of the equivariant structure of the orientation sheaf is the
stalk isomorphism of `ρ g`: the isomorphism of `g` over `V` followed by the germ at `ρ g y` is
the germ at `y` over `(ρ g)⁻¹ V` followed by `orientationSheafStalkIsoOfIsHomeomorph` of `ρ g` at
`y`. -/
@[reassoc]
theorem orientationSheafEquivariantStructure_iso_hom_app_germ {G : Type*} [Monoid G]
    (ρ : G →* (M ≃ₜ M)) (g : G) (V : Opens M) (y : M) (hy : ρ g y ∈ V) :
    ((orientationSheafEquivariantStructure k I ρ).iso g).hom.app (Opposite.op V) ≫
        (orientationSheaf k M I).presheaf.germ V (ρ g y) hy =
      (orientationSheaf k M I).presheaf.germ
          ((Opens.map (actionHom (Y := TopCat.of M) ρ g)).obj V) y hy ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I I (ρ g).toContinuousMap (ρ g).isHomeomorph
          y).hom := by
  rw [orientationSheafEquivariantStructure_iso, Functor.mapIso_hom]
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).map` is that of the sheaf morphism only by
  -- unfolding, and `actionHom ρ g` is `TopCat.ofHom (ρ g).toContinuousMap` by definition
  exact (germ_orientationSheafStalkIsoOfIsHomeomorph_hom k I I (ρ g).toContinuousMap
    (ρ g).isHomeomorph V y hy).symm

/-- For `g` fixing `x`, the action of `g` on the stalk at `x` of the orientation sheaf, through
its equivariant structure, is the stalk endomorphism `orientationSheafStalkEndOfIsHomeomorph` of
the homeomorphism `ρ g` at `x`. -/
theorem stalkAction_orientationSheafEquivariantStructure {G : Type*} [Monoid G]
    (ρ : G →* (M ≃ₜ M)) {g : G} {x : M} (hg : ρ g x = x) :
    (orientationSheafEquivariantStructure k I ρ).stalkAction hg =
      orientationSheafStalkEndOfIsHomeomorph k I (ρ g).toContinuousMap (ρ g).isHomeomorph x
        hg := by
  rw [EquivariantStructure.stalkAction_def, orientationSheafEquivariantStructure_iso]
  refine Eq.symm ((orientationSheafStalkEndOfIsHomeomorph_def k I _ _ x hg).trans ?_)
  -- `exact`: `actionHom ρ g` is `TopCat.ofHom (ρ g).toContinuousMap`, and the proofs that `ρ g` is
  -- a homeomorphism or an inducing map are stated for `⇑(ρ g)`, only up to unfolding
  exact congrArg (fun e : _ ≅ _ ↦ CategoryStruct.comp e.hom _)
    (orientationSheafStalkIsoOfIsHomeomorph_def k I I _ _ x)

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
  rw [orientationSheafEquivariantStructure_iso, EquivariantStructure.comap_iso,
    orientationSheafEquivariantStructure_iso]
  -- `TopCat.Sheaf.forget` is the inclusion `ObjectProperty.ι` of sheaves into presheaves
  simp only [Functor.mapIso_inv, TopCat.Sheaf.forget, ObjectProperty.ι_map]
  rw [← pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app k
      I I (σ g).toContinuousMap (σ g).isHomeomorph,
    ← pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app_assoc
      k I' I' (ρ (π g)).toContinuousMap (ρ (π g)).isHomeomorph,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_comp_unit_app_assoc]
  -- the two composites agree by `hfσ`
  exact
    pullbackPushforwardUnit_app_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_app_congr
      k I I' (ContinuousMap.ext (hfσ g)) _ _ U

end LocalHomeomorph

end SymplecticGeometry
