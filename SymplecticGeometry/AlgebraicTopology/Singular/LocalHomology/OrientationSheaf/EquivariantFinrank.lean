/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Equivariant
public import SymplecticGeometry.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Equivariance of the orientation sheaf across models of the same dimension

Let `M` carry two charted structures, on models `I₁` and `I₂` whose vector spaces `E₁` and `E₂`
have the same finite dimension, with the same manifold interior, so that the two orientation
sheaves of `M` are equal (`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`).
This file shows that this equality respects the transport along homeomorphisms, and so the
equivariant structures of the orientation sheaf:

* `SymplecticGeometry.eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq`: on
  stalks at interior points, read in local homology through
  `orientationSheafStalkIsoOfMemInterior`, where both stalk isomorphisms are the map of local
  homology of the homeomorphism, up to the change of degree from `dim E₁` to `dim E₂`;
* the same for the transports themselves, by `orientationSheaf_hom_ext`;
* `SymplecticGeometry.isHom_eqToHom_orientationSheafEquivariantStructure`: the identification of
  the two orientation sheaves is equivariant for an action by homeomorphisms.

For a homeomorphism `φ : M ≃ₜ N`, with `M` charted on `E₁` and `N` on `E₂`, the isomorphism
`SymplecticGeometry.orientationSheafPullbackIsoOfFinrankEq` identifies the pullback along `φ` of the
orientation sheaf of `N` with that of `M`: it gives `M` the charts of `N` pulled back along `φ`, as
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEq` does, and applies
`orientationSheafPullbackIsoOfIsLocalHomeomorph` for them. It is equivariant for actions that `φ`
intertwines (`SymplecticGeometry.isHom_orientationSheafPullbackIsoOfFinrankEq_hom`), by the
equivariance above and `isHom_orientationSheafPullbackIsoOfIsLocalHomeomorph_hom`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 4.1.3 and
  Definition A.6.2 (the orientation sheaf of a manifold).
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module TauCeti
open TopCat (actionHom)

universe w

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N]
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁)
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂)

namespace SymplecticGeometry

section ChangeOfModels

variable {H₁' : Type*} [TopologicalSpace H₁'] (I₁' : ModelWithCorners ℝ E₁ H₁')
  {H₂' : Type*} [TopologicalSpace H₂'] (I₂' : ModelWithCorners ℝ E₂ H₂')
  [ChartedSpace H₁ M] [ChartedSpace H₂ M] [ChartedSpace H₁' N] [ChartedSpace H₂' N]

/-- **The stalk isomorphism of a homeomorphism commutes with a change of models.** Let `M` carry
charts on models `I₁` and `I₂` with the same interior, and `N` on models `I₁'` and `I₂'` with the
same interior, `I₁`, `I₁'` on `E₁` and `I₂`, `I₂'` on `E₂` of the same dimension. For a
homeomorphism `a : M → N` and a point `x` of the interior of `M`, the identification of the stalks
at `x` of the two orientation sheaves of `M`, followed by the stalk isomorphism of `a` for `I₂` and
`I₂'`, is the stalk isomorphism of `a` for `I₁` and `I₁'`, followed by the identification of the
stalks at `a x` of the two orientation sheaves of `N`. -/
theorem eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : I₁'.interior N = I₂'.interior N) (a : C(M, N)) (ha : IsHomeomorph a) (x : M)
    (hx : x ∈ I₁.interior M) :
    eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦ F.presheaf.stalk x)
        (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)) ≫
      (orientationSheafStalkIsoOfIsHomeomorph k I₂ I₂' a ha x).hom =
    (orientationSheafStalkIsoOfIsHomeomorph k I₁ I₁' a ha x).hom ≫
      eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of N) ↦
        F.presheaf.stalk (a x))
        (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁' I₂' hE hN)) := by
  have hx₂ : x ∈ I₂.interior M := hM ▸ hx
  have hax₁ : a x ∈ I₁'.interior N :=
    (ha.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₁ I₁' rfl x).2 hx
  have hax₂ : a x ∈ I₂'.interior N := hN ▸ hax₁
  have e1 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₂ I₂' a ha ⟨x, hx₂⟩ (a x) rfl hax₂
  have e2 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₁ I₁' a ha ⟨x, hx⟩ (a x) rfl hax₁
  have e3 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE hM
    x hx hx₂
  have e4 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁' I₂' hE hN
    (a x) hax₁ hax₂
  rw [eqToHom_refl, Category.id_comp] at e1 e2
  -- the change of degree commutes with the map of local homology of `a`
  have e5 := eqToHom_naturality (fun n ↦ localHomologyMap (ModuleCat.of k k) a
    (S := {x}) (T := {a x}) (fun _ hy ↦ ha.injective (Set.mem_singleton_iff.1 hy)) n) hE
  rw [← cancel_mono (orientationSheafStalkIsoOfMemInterior k N I₂' ⟨a x, hax₂⟩).hom]
  simp only [Category.assoc]
  rw [e1, e4, reassoc_of% e2, reassoc_of% e3, e5]

/-- **The transport along a homeomorphism commutes with a change of models.** With the models
of `eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq`, the pushforward along
a homeomorphism `a : M → N` of the identification of the two orientation sheaves of `M`, followed
by the transport along `a` for `I₂` and `I₂'`, is the transport for `I₁` and `I₁'` followed by the
identification of the two orientation sheaves of `N`. -/
@[reassoc]
theorem pushforward_map_eqToHom_comp_orientationSheafPushforwardIsoOfIsHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (hM : I₁.interior M = I₂.interior M)
    (hN : I₁'.interior N = I₂'.interior N) (a : C(M, N)) (ha : IsHomeomorph a) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom a)).map
        (eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)) ≫
      (orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂' a ha).hom =
    (orientationSheafPushforwardIsoOfIsHomeomorph k I₁ I₁' a ha).hom ≫
      eqToHom (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁' I₂' hE hN) := by
  -- an identification of equal sheaves commutes with the germs
  have hgerm : ∀ {P : Type w} [TopologicalSpace P] {F G : TopCat.Sheaf (ModuleCat.{w} k)
      (TopCat.of P)} (h : F = G) (U : Opens P) (z : P) (hz : z ∈ U),
      (eqToHom h).hom.app (Opposite.op U) ≫ G.presheaf.germ U z hz =
        F.presheaf.germ U z hz ≫ eqToHom (congrArg (fun F ↦ F.presheaf.stalk z) h) :=
    fun h U z hz ↦ (TopCat.Presheaf.stalkFunctor_map_germ _ _ _ _).symm.trans
      (by rw [TopCat.Sheaf.stalkFunctor_map_eqToHom_hom])
  refine orientationSheaf_hom_ext k N I₂' fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨x, rfl⟩ := ha.surjective y
  have hx : x ∈ I₁.interior M :=
    (ha.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₁ I₁' rfl x).1
      (hN ▸ hy)
  refine TopCat.Presheaf.stalk_hom_ext _ fun V hV ↦ ?_
  rw [TopCat.Presheaf.stalkFunctor_map_germ, TopCat.Presheaf.stalkFunctor_map_germ]
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, Category.assoc]
  rw [hgerm]
  -- `erw`: the germs of the target appear as germs of the presheaf `obj` of the orientation sheaf,
  -- which is its `presheaf` only by unfolding
  erw [← germ_orientationSheafStalkIsoOfIsHomeomorph_hom_assoc k I₁ I₁' a ha V x hV,
    ← germ_orientationSheafStalkIsoOfIsHomeomorph_hom k I₂ I₂' a ha V x hV]
  rw [← eqToHom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom_of_finrank_eq k I₁ I₂ I₁' I₂' hE hM
    hN a ha x hx]
  -- the component of the pushforward of the identification is the identification over `a⁻¹ V`
  exact (reassoc_of% (hgerm (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE hM)
    ((Opens.map (TopCat.ofHom a)).obj V) x hV)) _

end ChangeOfModels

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

end SymplecticGeometry
