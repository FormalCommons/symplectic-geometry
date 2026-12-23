/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorStalk

/-!
# The orientation sheaf depends on the charts only through the manifold interior

The orientation sheaf `SymplecticGeometry.orientationSheaf k M I` of a Hausdorff space `M` charted
with corners is the pushforward from the manifold interior `M°` of the sheaf of the orientation
K-sheaf of `M°`, which is local homology of `M°` and does not involve the charts. So two charted
structures on `M` with the same manifold interior give the same orientation sheaf
(`SymplecticGeometry.orientationSheaf_eq_of_interior_eq`), and the identification of the stalks
at a point of `M°` with local homology of `M`,
`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`, is the same for both, through that
equality
(`SymplecticGeometry.eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom`).

This is used where one space carries two charted structures picked by choice, such as the charts
`SymplecticGeometry.IsNormalCoordinate.chartedSpace` that two normal coordinates of the same slice
give it.

The orientation K-sheaf of Tau Ceti, `TauCeti.orientationKSheaf`, takes the charts of `M°` only for
the proof that it is a K-sheaf, so it is the same for any two
(`TauCeti.orientationKSheaf_congr_chartedSpace`).
-/

public section

noncomputable section

open CategoryTheory Topology TopologicalSpace Module TauCeti

universe w

namespace TauCeti

variable {Λ : Type w} [Ring Λ] (N : ModuleCat.{w} Λ) (S : Type w) [TopologicalSpace S] [T2Space S]
  (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The orientation K-sheaf of a space charted on `E` does not depend on the charts. -/
theorem orientationKSheaf_congr_chartedSpace (i₁ i₂ : ChartedSpace E S) :
    @orientationKSheaf _ _ N S _ _ E _ _ _ i₁ = @orientationKSheaf _ _ N S _ _ E _ _ _ i₂ := by
  ext1
  exact (@orientationKSheaf_obj _ _ N S _ _ E _ _ _ i₁).trans
    (@orientationKSheaf_obj _ _ N S _ _ E _ _ _ i₂).symm

end TauCeti

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

/-- The pushforward from `S ⊆ M` of the sheaf of the orientation K-sheaf of `S`, for any charts
of `S`, depends only on `S`. -/
private theorem pushforward_orientationKSheaf_congr {S₁ S₂ : Set M} (hS : S₁ = S₂)
    (i₁ : ChartedSpace E S₁) (i₂ : ChartedSpace E S₂) {l₁ : LocallyCompactSpace S₁}
    {l₂ : LocallyCompactSpace S₂} :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S₁))).obj
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of S₁)).inverse.obj
        (@orientationKSheaf _ _ (ModuleCat.of k k) S₁ _ _ E _ _ _ i₁)) =
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S₂))).obj
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of S₂)).inverse.obj
        (@orientationKSheaf _ _ (ModuleCat.of k k) S₂ _ _ E _ _ _ i₂)) := by
  subst hS
  rw [orientationKSheaf_congr_chartedSpace _ _ E i₁ i₂]

/-- **The orientation sheaf depends only on the manifold interior.** Two charted structures on
`M` with the same manifold interior give the same orientation sheaf. -/
theorem orientationSheaf_eq_of_interior_eq (c₁ c₂ : ChartedSpace H M)
    (h : @ModelWithCorners.interior _ _ _ _ _ _ _ I M _ c₁ =
      @ModelWithCorners.interior _ _ _ _ _ _ _ I M _ c₂) :
    @orientationSheaf k _ M _ _ E _ _ _ H _ I c₁ =
      @orientationSheaf k _ M _ _ E _ _ _ H _ I c₂ := by
  rw [@orientationSheaf_def k _ M _ _ E _ _ _ H _ I c₁,
    @orientationSheaf_def k _ M _ _ E _ _ _ H _ I c₂]
  exact pushforward_orientationKSheaf_congr k h _ _

/-- The stalk at `x ∈ S` of the pushforward from `S ⊆ M` of the sheaf of the orientation K-sheaf
of `S`, read as local homology of `M` at `x`: the comparison of stalks along `S → M`, the stalk
isomorphism of the orientation K-sheaf, and the map of local homology of the inclusion. -/
private def pushforwardOrientationKSheafStalkHom (S : Set M) (i : ChartedSpace E S)
    [LocallyCompactSpace S] (x : S) :
    ((TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S))).obj
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of S)).inverse.obj
        (@orientationKSheaf _ _ (ModuleCat.of k k) S _ _ E _ _ _ i))).presheaf.stalk x.val ⟶
      localHomology (ModuleCat.of k k) ({x.val} : Set M) (finrank ℝ E) :=
  (TopCat.Presheaf.stalkPushforwardIso (TopCat.isInducing_ofHom_subtypeVal S)
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of S)).inverse.obj
        (@orientationKSheaf _ _ (ModuleCat.of k k) S _ _ E _ _ _ i)).presheaf x ≪≫
    @orientationKSheafStalkIso k _ S _ _ E _ _ _ i x).hom ≫
    localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal S)
      (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset _

omit [T2Space M] in
private theorem eqToHom_comp_stalkPushforwardIso_hom {S : Set M}
    {G₁ G₂ : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of S)} (hG : G₁ = G₂) (x : S) :
    eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of S) ↦
      ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
        (TopCat.ofHom (ContinuousMap.subtypeVal S))).obj G).presheaf.stalk x.val) hG) ≫
      (TopCat.Presheaf.stalkPushforwardIso (TopCat.isInducing_ofHom_subtypeVal S)
        G₂.presheaf x).hom =
    (TopCat.Presheaf.stalkPushforwardIso (TopCat.isInducing_ofHom_subtypeVal S)
        G₁.presheaf x).hom ≫
      eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of S) ↦
        G.presheaf.stalk x) hG) := by
  subst hG
  rw [eqToHom_refl, eqToHom_refl]
  exact (Category.id_comp _).trans (Category.comp_id _).symm

private theorem eqToHom_comp_orientationKSheafStalkIso_hom {S : Type w} [TopologicalSpace S]
    [T2Space S] (i₁ i₂ : ChartedSpace E S) {l : LocallyCompactSpace S} (x : S) :
    eqToHom (congrArg (fun K ↦ ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
      (TopCat.of S)).inverse.obj K).presheaf.stalk x)
        (orientationKSheaf_congr_chartedSpace (ModuleCat.of k k) S E i₁ i₂)) ≫
      (@orientationKSheafStalkIso k _ S _ _ E _ _ _ i₂ x).hom =
    (@orientationKSheafStalkIso k _ S _ _ E _ _ _ i₁ x).hom := by
  rw [@orientationKSheafStalkIso_def k _ S _ _ E _ _ _ i₁,
    @orientationKSheafStalkIso_def k _ S _ _ E _ _ _ i₂]
  -- the two K-sheaves are equal, and each is local homology by `orientationKSheaf_obj`
  have key : ∀ (K₁ K₂ : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of S)) (hK : K₁ = K₂)
      (h₁ : K₁.obj = localHomologyKPresheaf (ModuleCat.of k k) S (finrank ℝ E))
      (h₂ : K₂.obj = localHomologyKPresheaf (ModuleCat.of k k) S (finrank ℝ E)),
      eqToHom (congrArg (fun K ↦ ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
        (TopCat.of S)).inverse.obj K).presheaf.stalk x) hK) ≫
        (TopCat.KSheaf.sheafStalkIso K₂ x ≪≫
          eqToIso (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of S))))
            h₂)).hom =
      (TopCat.KSheaf.sheafStalkIso K₁ x ≪≫
          eqToIso (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of S))))
            h₁)).hom := by
    rintro K₁ _ rfl h₁ h₂
    simp
  exact key _ _ (orientationKSheaf_congr_chartedSpace (ModuleCat.of k k) S E i₁ i₂)
    (@orientationKSheaf_obj _ _ (ModuleCat.of k k) S _ _ E _ _ _ i₁)
    (@orientationKSheaf_obj _ _ (ModuleCat.of k k) S _ _ E _ _ _ i₂)

private theorem eqToHom_comp_pushforwardOrientationKSheafStalkHom {S₁ S₂ : Set M} (hS : S₁ = S₂)
    (i₁ : ChartedSpace E S₁) (i₂ : ChartedSpace E S₂) {l₁ : LocallyCompactSpace S₁}
    {l₂ : LocallyCompactSpace S₂} (x : M) (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂) :
    eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦ F.presheaf.stalk x)
      (pushforward_orientationKSheaf_congr k hS i₁ i₂)) ≫
        pushforwardOrientationKSheafStalkHom k S₂ i₂ ⟨x, hx₂⟩ =
      pushforwardOrientationKSheafStalkHom k S₁ i₁ ⟨x, hx₁⟩ := by
  subst hS
  have h1 := eqToHom_comp_stalkPushforwardIso_hom k (S := S₁)
    (congrArg (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of S₁)).inverse.obj
      (orientationKSheaf_congr_chartedSpace (ModuleCat.of k k) S₁ E i₁ i₂)) ⟨x, hx₁⟩
  have h2 := eqToHom_comp_orientationKSheafStalkIso_hom k i₁ i₂ (l := l₁) ⟨x, hx₁⟩
  simp only [pushforwardOrientationKSheafStalkHom, Iso.trans_hom]
  exact (Category.assoc _ _ _).symm.trans
    (eq_whisker ((Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ h2)))) _)

/-- **The stalks of the orientation sheaf at interior points, for two charts with the same
interior.** If two charted structures `c₁`, `c₂` on `M` have the same manifold interior, then at
a point `x` of it the identification `orientationSheafStalkIsoOfMemInterior` of the stalk with
local homology of `M` for `c₁` is that for `c₂`, after the identification of the stalks that the
equality `orientationSheaf_eq_of_interior_eq` of the two orientation sheaves gives. -/
theorem eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom (c₁ c₂ : ChartedSpace H M)
    (h : @ModelWithCorners.interior _ _ _ _ _ _ _ I M _ c₁ =
      @ModelWithCorners.interior _ _ _ _ _ _ _ I M _ c₂) (x : M)
    (hx₁ : x ∈ @ModelWithCorners.interior _ _ _ _ _ _ _ I M _ c₁)
    (hx₂ : x ∈ @ModelWithCorners.interior _ _ _ _ _ _ _ I M _ c₂) :
    eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦ F.presheaf.stalk x)
        (orientationSheaf_eq_of_interior_eq k I c₁ c₂ h)) ≫
      (@orientationSheafStalkIsoOfMemInterior k _ M _ _ E _ _ _ H _ I c₂ ⟨x, hx₂⟩).hom =
    (@orientationSheafStalkIsoOfMemInterior k _ M _ _ E _ _ _ H _ I c₁ ⟨x, hx₁⟩).hom := by
  rw [@orientationSheafStalkIsoOfMemInterior_hom k _ M _ _ E _ _ _ H _ I c₁,
    @orientationSheafStalkIsoOfMemInterior_hom k _ M _ _ E _ _ _ H _ I c₂,
    @orientationSheafInteriorStalkIso_def k _ M _ _ E _ _ _ H _ I c₁,
    @orientationSheafInteriorStalkIso_def k _ M _ _ E _ _ _ H _ I c₂]
  have := eqToHom_comp_pushforwardOrientationKSheafStalkHom k (E := E) h
    (letI := c₁; inferInstance) (letI := c₂; inferInstance)
    (l₁ := letI := c₁; ChartedSpace.locallyCompactSpace E _)
    (l₂ := letI := c₂; ChartedSpace.locallyCompactSpace E _) x hx₁ hx₂
  simp only [pushforwardOrientationKSheafStalkHom] at this
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, Category.assoc, Category.assoc,
    eqToHom_trans_assoc]
  exact (eqToHom_trans_assoc _ _ _).symm.trans (whisker_eq _ this)

end SymplecticGeometry
