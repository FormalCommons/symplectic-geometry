/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.HomeomorphFinrank
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.LocalHomeomorph
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Hom
public import SymplecticGeometry.Topology.Sheaves.Equivariant.Stalk
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary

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

The identification of the orientation sheaves of `M` for two models on vector spaces of the same
dimension with the same interior is equivariant
(`SymplecticGeometry.isHom_eqToHom_orientationSheafEquivariantStructure`), since it commutes with
the transport along homeomorphisms. For a homeomorphism `φ : M ≃ₜ N`, with `M` and `N` charted on
such spaces, `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` identifies `φ^* 𝔬_N` with
`𝔬_M`: it gives `M` the charts of `N` pulled back along `φ`, as
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEq` does. It is equivariant for actions
that `φ` intertwines (`SymplecticGeometry.isHom_orientationSheafPullbackIsoOfFinrankEq_hom`).

The isomorphism along a local homeomorphism `f : M → N` does not depend on the models, up to the
identifications of the orientation sheaves for models with the same interior on spaces of the same
dimension
(`pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq`).
For homeomorphisms `φ : M' ≃ₜ M` and `χ : N' ≃ₜ N` and local homeomorphisms `ψ : M → N` and
`ψ' : M' → N'` with `ψ ∘ φ = χ ∘ ψ'`, the isomorphisms of
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` along `φ` and `χ` and those of
`SymplecticGeometry.orientationSheafPullbackIsoOfIsLocalHomeomorph` along `ψ` and `ψ'` commute
(`orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph`).
Unfolding the isomorphisms along `φ` and `χ` to those of the pulled-back charts, both sides become,
by the composition law, the isomorphism along the common composite.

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
* `SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` and
  `SymplecticGeometry.isHom_orientationSheafPullbackIsoOfFinrankEq_hom`: the same along a
  homeomorphism between spaces charted on models of the same dimension.
* `orientationSheafPullbackIsoOfFinrankEq_comm_orientationSheafPullbackIsoOfIsLocalHomeomorph`:
  these isomorphisms and those along local homeomorphisms commute around a commutative square.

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
    rw [orientationSheafEquivariantStructure_iso, orientationSheafEquivariantStructure_iso]
    -- the square is the image under `TopCat.Sheaf.forget` of the square of sheaves
    exact congrArg (fun φ ↦ φ.hom)
      (pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom k I₁ I₂ I₁ I₂
        hE hM hM (ρ g).toContinuousMap (ρ g).isHomeomorph)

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

end Pullback

section ChangeOfModels

variable {M' : Type w} [TopologicalSpace M'] [T2Space M'] {N' : Type w} [TopologicalSpace N']
  [T2Space N'] {H₁' : Type*} [TopologicalSpace H₁'] (J₁ : ModelWithCorners ℝ E₁ H₁')
  {H₂' : Type*} [TopologicalSpace H₂'] (J₂ : ModelWithCorners ℝ E₂ H₂')

/-- **Changing the models of both sides of `orientationSheafPullbackIsoOfIsLocalHomeomorph`.**
Let `M` carry charted structures on models `I₁` on `E₁` and `I₂` on `E₂`, and `N` on models `J₁`
on `E₁` and `J₂` on `E₂`, with `dim E₁ = dim E₂`, such that the two structures on each space have
the same manifold interior. For a local homeomorphism `f : M → N`, the pullback along `f` of the
identification of the orientation sheaf of `N` for `J₁` with that for `J₂`, followed by the
isomorphism `f^* 𝔬_N ≅ 𝔬_M` built from `I₂` and `J₂`, is the isomorphism built from `I₁` and `J₁`,
followed by the identification of the orientation sheaf of `M` for `I₁` with that for `I₂`. -/
@[reassoc]
theorem pullback_map_eqToHom_comp_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom_of_finrank_eq
    [ChartedSpace H₁ M] [ChartedSpace H₂ M] [ChartedSpace H₁' N] [ChartedSpace H₂' N]
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : J₁.interior N = J₂.interior N) (f : C(M, N)) (hf : IsLocalHomeomorph f) :
    (TopCat.Sheaf.pullback (ModuleCat.{w} k) (TopCat.ofHom f)).map
        (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k J₁ J₂ hE hN)) ≫
      (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ f hf).hom =
    (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₁ J₁ f hf).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM) := by
  refine orientationSheaf_hom_ext k M I₂ fun x ↦ ?_
  have hx₁ : x.val ∈ I₁.interior M := hM.symm ▸ x.prop
  -- compare both sides after `stalkPullbackIso` and the local homology isomorphism of `f` at `x`
  refine (cancel_epi (TopCat.Sheaf.stalkPullbackIso _ (TopCat.ofHom f)
    (orientationSheaf k N J₁) x.val).hom).1 ?_
  refine (cancel_mono ((orientationSheafStalkIsoOfMemInterior k M I₂ x).hom ≫
    (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x.val
      (finrank ℝ E₂)).hom)).1 ?_
  -- the local homology isomorphism of `f` commutes with the change of degree along `hE`
  have hdeg : ∀ {n m : ℕ} (h : n = m),
      eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({x.val} : Set M)) h) ≫
        (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x.val m).hom =
      (TauCeti.localHomologyIsoOfIsLocalHomeomorph (ModuleCat.of k k) hf x.val n).hom ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) ({f x.val} : Set N)) h) := by
    rintro n _ rfl
    simp
  simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, Category.assoc]
  rw [← TopCat.Sheaf.stalkPullbackIso_hom_naturality_assoc,
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior,
    TopCat.Sheaf.stalkFunctor_map_eqToHom_hom, TopCat.Sheaf.stalkFunctor_map_eqToHom_hom,
    reassoc_of% (eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE hM
      x.val hx₁ x.prop), hdeg hE]
  rw [
    orientationSheafPullbackIsoOfIsLocalHomeomorph_stalk_orientationSheafStalkIsoOfMemInterior_assoc
      k I₁ J₁ f hf ⟨x.val, hx₁⟩]
  -- `exact`: the images of `x` in the interiors of `N` through the restrictions of `f` are both
  -- `f x`, but only up to unfolding the restrictions
  exact eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k J₁ J₂ hE hN (f x)
    (hf.restrictModelWithCornersInterior I₁ J₁ rfl ⟨x.val, hx₁⟩).prop
    (hf.restrictModelWithCornersInterior I₂ J₂ rfl x).prop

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
  -- both sides are now the isomorphisms along `ψ ∘ φ` and `χ ∘ ψ'`, by the composition law
  have h₁ := congrArg Iso.hom (orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k I₂ I₂ J₂
    φ.toContinuousMap ψ φ.isLocalHomeomorph hψ)
  have h₂ := congrArg Iso.hom (orientationSheafPullbackIsoOfIsLocalHomeomorph_comp k I₂ J₂ J₂
    ψ' χ.toContinuousMap hψ' χ.isLocalHomeomorph)
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, ← Iso.app_inv] at h₁ h₂
  rw [Iso.eq_inv_comp] at h₁ h₂
  rw [← reassoc_of% h₁, ← reassoc_of% h₂, TopCat.Sheaf.pullbackCompIsoOfComm_hom_app]
  simp only [Iso.app_hom, Category.assoc, Iso.inv_hom_id_app_assoc]
  -- the isomorphisms along the equal maps `ψ ∘ φ` and `χ ∘ ψ'` agree
  have key : ∀ (g : C(M', N)) (hg : IsLocalHomeomorph g)
      (e : TopCat.ofHom φ.toContinuousMap ≫ TopCat.ofHom ψ = TopCat.ofHom g),
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k) e).hom.app (orientationSheaf k N J₂) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ g hg).hom =
      (TopCat.Sheaf.pullbackCompIsoOfEq (ModuleCat.{w} k)
          (h := TopCat.ofHom (ψ.comp φ.toContinuousMap)) rfl).hom.app (orientationSheaf k N J₂) ≫
        (orientationSheafPullbackIsoOfIsLocalHomeomorph k I₂ J₂ (ψ.comp φ.toContinuousMap)
          (hψ.comp φ.isLocalHomeomorph)).hom := by
    intro g hg e
    obtain rfl : ψ.comp φ.toContinuousMap = g := congrArg TopCat.Hom.hom e
    rfl
  simp only [← Category.assoc]
  exact eq_whisker (key (χ.toContinuousMap.comp ψ') (χ.isLocalHomeomorph.comp hψ')
    (by ext x; exact hw x)).symm _

end ChangeOfModels

end FinrankEq

end SymplecticGeometry
