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
K-sheaf of `M°`, which is local homology of `M°` in the dimension of the model and does not
involve the charts. So two charted structures on `M`, on models whose vector spaces have the same
dimension, with the same manifold interior, give the same orientation sheaf
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`), and at a point of `M°`
the identifications `SymplecticGeometry.orientationSheafStalkIsoOfMemInterior` of the stalks with
local homology of `M` agree through that equality, up to the change of degree between the two
equal dimensions
(`SymplecticGeometry.eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq`).
The models may differ, and so may their vector spaces, as for the charts of a product of a
vector space with a half-space and those of a half-space of the same dimension.

For one model the statements read without the change of degree
(`SymplecticGeometry.orientationSheaf_eq_of_interior_eq`,
`SymplecticGeometry.eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom`). These are used
where one space carries two charted structures picked by choice, such as the charts
`SymplecticGeometry.IsNormalCoordinate.chartedSpace` that two normal coordinates of the same slice
give it.

All rest on `TauCeti.orientationKSheaf_congr_of_finrank_eq`: Tau Ceti's orientation K-sheaf of
`M°` does not depend on the charts of `M°`, nor on the model space beyond its dimension.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory Topology TopologicalSpace Module TauCeti

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]

/-- The pushforward from `S ⊆ M` of the sheaf of the orientation K-sheaf of `S`, for any charts
of `S` on a space of a given dimension, depends only on `S` and that dimension. -/
private theorem pushforward_orientationKSheaf_congr {S₁ S₂ : Set M} (hS : S₁ = S₂)
    (i₁ : ChartedSpace E₁ S₁) (i₂ : ChartedSpace E₂ S₂) {l₁ : LocallyCompactSpace S₁}
    {l₂ : LocallyCompactSpace S₂} (hE : finrank ℝ E₁ = finrank ℝ E₂) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S₁))).obj
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of S₁)).inverse.obj
        (@orientationKSheaf _ _ (ModuleCat.of k k) S₁ _ _ E₁ _ _ _ i₁)) =
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom (ContinuousMap.subtypeVal S₂))).obj
      ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of S₂)).inverse.obj
        (@orientationKSheaf _ _ (ModuleCat.of k k) S₂ _ _ E₂ _ _ _ i₂)) := by
  subst hS
  rw [@orientationKSheaf_congr_of_finrank_eq _ _ (ModuleCat.of k k) S₁ _ _ E₁ E₂ _ _ _ _ _ _ i₁ i₂
    hE]

/-- **The orientation sheaf depends only on the manifold interior and the dimension.** Two
charted structures on `M`, on models `I₁` and `I₂` whose vector spaces have the same dimension,
with the same manifold interior, give the same orientation sheaf. -/
theorem orientationSheaf_eq_of_finrank_eq_of_interior_eq {H₁ H₂ : Type*} [TopologicalSpace H₁]
    [TopologicalSpace H₂] (I₁ : ModelWithCorners ℝ E₁ H₁) (I₂ : ModelWithCorners ℝ E₂ H₂)
    [c₁ : ChartedSpace H₁ M] [c₂ : ChartedSpace H₂ M] (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (h : I₁.interior M = I₂.interior M) :
    orientationSheaf k M I₁ = orientationSheaf k M I₂ := by
  rw [orientationSheaf_def, orientationSheaf_def]
  exact pushforward_orientationKSheaf_congr k h _ _ hE

/-- **The orientation sheaf depends only on the manifold interior.** Two charted structures on
`M` with the same manifold interior give the same orientation sheaf. -/
theorem orientationSheaf_eq_of_interior_eq (c₁ c₂ : ChartedSpace H M)
    (h : @ModelWithCorners.interior _ _ _ _ _ _ _ I M _ c₁ =
      @ModelWithCorners.interior _ _ _ _ _ _ _ I M _ c₂) :
    @orientationSheaf k _ M _ _ E _ _ _ H _ I c₁ =
      @orientationSheaf k _ M _ _ E _ _ _ H _ I c₂ :=
  orientationSheaf_eq_of_finrank_eq_of_interior_eq k I I (c₁ := c₁) (c₂ := c₂) rfl h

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

private theorem eqToHom_comp_orientationKSheafStalkIso_hom {S : Type w} [TopologicalSpace S]
    [T2Space S] (i₁ : ChartedSpace E₁ S) (i₂ : ChartedSpace E₂ S) {l : LocallyCompactSpace S}
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (x : S) :
    eqToHom (congrArg (fun K ↦ ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
      (TopCat.of S)).inverse.obj K).presheaf.stalk x)
        (@orientationKSheaf_congr_of_finrank_eq _ _ (ModuleCat.of k k) S _ _ E₁ E₂ _ _ _ _ _ _ i₁
          i₂ hE)) ≫
      (@orientationKSheafStalkIso k _ S _ _ E₂ _ _ _ i₂ x).hom =
    (@orientationKSheafStalkIso k _ S _ _ E₁ _ _ _ i₁ x).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x} : Set S)) hE) := by
  rw [@orientationKSheafStalkIso_def k _ S _ _ E₁ _ _ _ i₁,
    @orientationKSheafStalkIso_def k _ S _ _ E₂ _ _ _ i₂]
  -- the two K-sheaves are equal, and each is local homology by `orientationKSheaf_obj`
  have key : ∀ (n₁ n₂ : ℕ) (hn : n₁ = n₂) (K₁ K₂ : TopCat.KSheaf (ModuleCat.{w} k) (TopCat.of S))
      (hK : K₁ = K₂) (h₁ : K₁.obj = localHomologyKPresheaf (ModuleCat.of k k) S n₁)
      (h₂ : K₂.obj = localHomologyKPresheaf (ModuleCat.of k k) S n₂),
      eqToHom (congrArg (fun K ↦ ((TopCat.sheafEquivKSheaf (ModuleCat.{w} k)
        (TopCat.of S)).inverse.obj K).presheaf.stalk x) hK) ≫
        (TopCat.KSheaf.sheafStalkIso K₂ x ≪≫
          eqToIso (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of S))))
            h₂)).hom =
      (TopCat.KSheaf.sheafStalkIso K₁ x ≪≫
          eqToIso (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of S))))
            h₁)).hom ≫
        eqToHom (congrArg (fun n ↦ (localHomologyKPresheaf (ModuleCat.of k k) S n).obj
          (Opposite.op ({x} : Compacts (TopCat.of S)))) hn) := by
    rintro n₁ _ rfl K₁ _ rfl h₁ h₂
    simp
  exact key _ _ hE _ _
    (@orientationKSheaf_congr_of_finrank_eq _ _ (ModuleCat.of k k) S _ _ E₁ E₂ _ _ _ _ _ _ i₁ i₂ hE)
    (@orientationKSheaf_obj _ _ (ModuleCat.of k k) S _ _ E₁ _ _ _ i₁)
    (@orientationKSheaf_obj _ _ (ModuleCat.of k k) S _ _ E₂ _ _ _ i₂)

private theorem eqToHom_comp_pushforwardOrientationKSheafStalkHom {S₁ S₂ : Set M} (hS : S₁ = S₂)
    (i₁ : ChartedSpace E₁ S₁) (i₂ : ChartedSpace E₂ S₂) {l₁ : LocallyCompactSpace S₁}
    {l₂ : LocallyCompactSpace S₂} (hE : finrank ℝ E₁ = finrank ℝ E₂) (x : M) (hx₁ : x ∈ S₁)
    (hx₂ : x ∈ S₂) :
    eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦ F.presheaf.stalk x)
      (pushforward_orientationKSheaf_congr k hS i₁ i₂ hE)) ≫
        pushforwardOrientationKSheafStalkHom k S₂ i₂ ⟨x, hx₂⟩ =
      pushforwardOrientationKSheafStalkHom k S₁ i₁ ⟨x, hx₁⟩ ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x} : Set M)) hE) := by
  subst hS
  -- the comparison of stalks along `S₁ → M` for two equal sheaves on `S₁`
  have hpush : ∀ {G₁ G₂ : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of S₁)} (hG : G₁ = G₂) (y : S₁),
      eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of S₁) ↦
        ((TopCat.Sheaf.pushforward (ModuleCat.{w} k)
          (TopCat.ofHom (ContinuousMap.subtypeVal S₁))).obj G).presheaf.stalk y.val) hG) ≫
        (TopCat.Presheaf.stalkPushforwardIso (TopCat.isInducing_ofHom_subtypeVal S₁)
          G₂.presheaf y).hom =
      (TopCat.Presheaf.stalkPushforwardIso (TopCat.isInducing_ofHom_subtypeVal S₁)
          G₁.presheaf y).hom ≫
        eqToHom (congrArg (fun G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of S₁) ↦
          G.presheaf.stalk y) hG) := by
    rintro G₁ _ rfl y
    rw [eqToHom_refl, eqToHom_refl]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  have h1 := hpush
    (congrArg (TopCat.sheafEquivKSheaf (ModuleCat.{w} k) (TopCat.of S₁)).inverse.obj
      (@orientationKSheaf_congr_of_finrank_eq _ _ (ModuleCat.of k k) S₁ _ _ E₁ E₂ _ _ _ _ _ _ i₁
        i₂ hE)) ⟨x, hx₁⟩
  have h2 := eqToHom_comp_orientationKSheafStalkIso_hom k i₁ i₂ (l := l₁) hE ⟨x, hx₁⟩
  have h3 := eqToHom_comp_localHomologyMap (ModuleCat.of k k) (f := ContinuousMap.subtypeVal S₁)
    (Subtype.val_injective.preimage_singleton (⟨x, hx₁⟩ : S₁)).subset hE
  simp only [pushforwardOrientationKSheafStalkHom, Iso.trans_hom]
  -- `Category.assoc` does not rewrite here: the objects of the composites are those of the
  -- K-sheaves and of local homology only up to definitional equality, so the reassociations
  -- are given as terms
  exact (Category.assoc _ _ _).symm.trans ((eq_whisker ((Category.assoc _ _ _).symm.trans
    ((eq_whisker h1 _).trans ((Category.assoc _ _ _).trans (whisker_eq _ h2)))) _).trans
    ((Category.assoc _ _ _).trans ((whisker_eq _ ((Category.assoc _ _ _).trans
      (whisker_eq _ h3))).trans ((whisker_eq _ (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm))))

/-- **The stalks of the orientation sheaf at interior points, for two models of the same
dimension with the same interior.** If two charted structures on `M`, on models `I₁` and `I₂`
whose vector spaces `E₁` and `E₂` have the same dimension, have the same manifold interior, then
at a point `x` of it the identification `orientationSheafStalkIsoOfMemInterior` of the stalk with
local homology of `M` for `I₂`, after the identification of the stalks that the equality
`orientationSheaf_eq_of_finrank_eq_of_interior_eq` of the two orientation sheaves gives, is that
for `I₁` followed by the change of degree from `dim E₁` to `dim E₂`. -/
theorem eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq {H₁ H₂ : Type*}
    [TopologicalSpace H₁] [TopologicalSpace H₂] (I₁ : ModelWithCorners ℝ E₁ H₁)
    (I₂ : ModelWithCorners ℝ E₂ H₂) [c₁ : ChartedSpace H₁ M] [c₂ : ChartedSpace H₂ M]
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (h : I₁.interior M = I₂.interior M) (x : M)
    (hx₁ : x ∈ I₁.interior M) (hx₂ : x ∈ I₂.interior M) :
    eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦ F.presheaf.stalk x)
        (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE h)) ≫
      (orientationSheafStalkIsoOfMemInterior k M I₂ ⟨x, hx₂⟩).hom =
    (orientationSheafStalkIsoOfMemInterior k M I₁ ⟨x, hx₁⟩).hom ≫
      eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x} : Set M)) hE) := by
  rw [orientationSheafStalkIsoOfMemInterior_hom, orientationSheafStalkIsoOfMemInterior_hom,
    orientationSheafInteriorStalkIso_def, orientationSheafInteriorStalkIso_def]
  have := eqToHom_comp_pushforwardOrientationKSheafStalkHom k (E₁ := E₁) (E₂ := E₂) h
    inferInstance inferInstance
    (l₁ := ChartedSpace.locallyCompactSpace E₁ _)
    (l₂ := ChartedSpace.locallyCompactSpace E₂ _) hE x hx₁ hx₂
  simp only [pushforwardOrientationKSheafStalkHom] at this
  rw [Iso.trans_hom, Iso.trans_hom, eqToIso.hom, eqToIso.hom, Category.assoc, Category.assoc,
    eqToHom_trans_assoc]
  exact (eqToHom_trans_assoc _ _ _).symm.trans
    ((whisker_eq _ this).trans (whisker_eq _ (Category.assoc _ _ _)))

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
    (@orientationSheafStalkIsoOfMemInterior k _ M _ _ E _ _ _ H _ I c₁ ⟨x, hx₁⟩).hom :=
  (eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I I (c₁ := c₁)
    (c₂ := c₂) rfl h x hx₁ hx₂).trans (by rw [eqToHom_refl, Category.comp_id])

end SymplecticGeometry
