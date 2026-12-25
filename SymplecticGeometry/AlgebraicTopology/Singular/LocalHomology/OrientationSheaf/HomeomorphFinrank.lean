/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.InteriorEq

/-!
# Transport of orientation sheaves between models on vector spaces of the same dimension

`SymplecticGeometry.orientationSheafPushforwardIsoOfIsHomeomorph` transports the orientation sheaf
along a homeomorphism `φ : M → N` when `M` and `N` are charted on models with the same vector
space `E`. This file allows two vector spaces `E₁` and `E₂` of the same finite dimension: for
`M` charted with `I₁` on `E₁` and `N` charted with `I₂` on `E₂`,
`SymplecticGeometry.orientationSheafPushforwardIsoOfFinrankEq` identifies the
pushforward along `φ` of `orientationSheaf k M I₁` with `orientationSheaf k N I₂`.

The construction gives `M` the charts of `N` pulled back along `φ`, Mathlib's
`Homeomorph.chartedSpace` for the inverse of `φ`. For them the manifold interior of `M` is
`φ ⁻¹' I₂.interior N` (`IsLocalHomeomorph.preimage_modelWithCorners_interior`), which is also
the interior of `M` for `I₁`, since `E₁` and `E₂` have the same dimension
(`Homeomorph.modelWithCornersInterior_eq_symm_chartedSpace`). So the
orientation sheaf of `M` for `I₁` is that for `I₂` and the pulled-back charts
(`SymplecticGeometry.orientationSheaf_eq_of_finrank_eq_of_interior_eq`), and for the latter the
transport with one vector space applies.

At a point `x` of `M` the transport induces the stalk isomorphism
`SymplecticGeometry.orientationSheafStalkIsoOfFinrankEq`, with its germ lemma
`germ_orientationSheafStalkIsoOfFinrankEq_hom`. At a point of the interior of `M`,
read in local homology through `orientationSheafStalkIsoOfMemInterior` on both sides, it is the
change of degree from `dim E₁` to `dim E₂` followed by the map of local homology of `φ`
(`orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfMemInterior_hom`).
From this, for homeomorphisms `a` of `M` and `b` of `N` with `φ ∘ a = b ∘ φ`, the stalk
isomorphisms commute with those of `a` and `b` at points of the interior of `M`
(`orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module TauCeti

universe w

variable (k : Type w) [Ring k] {M N : Type w} [TopologicalSpace M] [TopologicalSpace N]
  [T2Space M] [T2Space N]
  {E₁ : Type w} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  {E₂ : Type w} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  {H₁ : Type*} [TopologicalSpace H₁] (I₁ : ModelWithCorners ℝ E₁ H₁) [ChartedSpace H₁ M]
  {H₂ : Type*} [TopologicalSpace H₂] (I₂ : ModelWithCorners ℝ E₂ H₂) [ChartedSpace H₂ N]

namespace SymplecticGeometry

/-- For a homeomorphism `φ : M → N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, the pushforward along `φ` of the orientation sheaf of `M` is isomorphic to the
orientation sheaf of `N`: through the equality of the orientation sheaf of `M` with that for the
charts of `N` pulled back along `φ`, followed by `orientationSheafPushforwardIsoOfIsHomeomorph`
for those charts. -/
def orientationSheafPushforwardIsoOfFinrankEq (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    (TopCat.Sheaf.pushforward (ModuleCat.{w} k) (TopCat.ofHom φ)).obj (orientationSheaf k M I₁) ≅
      orientationSheaf k N I₂ :=
  letI : ChartedSpace H₂ M := (hφ.homeomorph φ).symm.chartedSpace
  (TopCat.Sheaf.pushforward _ (TopCat.ofHom φ)).mapIso
      (eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
        ((hφ.homeomorph φ).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≪≫
    orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂ φ hφ

theorem orientationSheafPushforwardIsoOfFinrankEq_def
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) :
    orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ hφ =
      letI : ChartedSpace H₂ M := (hφ.homeomorph φ).symm.chartedSpace
      (TopCat.Sheaf.pushforward _ (TopCat.ofHom φ)).mapIso
          (eqToIso (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
            ((hφ.homeomorph φ).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≪≫
        orientationSheafPushforwardIsoOfIsHomeomorph k I₂ I₂ φ hφ :=
  (rfl)

/-- For a homeomorphism `φ : M → N`, with `M` charted on `E₁` and `N` on `E₂` of the same finite
dimension, and a point `x` of `M`, the stalk at `x` of the orientation sheaf of `M` is isomorphic
to the stalk at `φ x` of the orientation sheaf of `N`: this is
`TopCat.Presheaf.stalkIsoOfPushforwardIso` for
`orientationSheafPushforwardIsoOfFinrankEq`. -/
def orientationSheafStalkIsoOfFinrankEq (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : C(M, N)) (hφ : IsHomeomorph φ) (x : M) :
    (orientationSheaf k M I₁).presheaf.stalk x ≅ (orientationSheaf k N I₂).presheaf.stalk (φ x) :=
  TopCat.Presheaf.stalkIsoOfPushforwardIso (f := TopCat.ofHom φ) hφ.isInducing
    ((TopCat.Sheaf.forget _ _).mapIso
      (orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ hφ)) x

theorem orientationSheafStalkIsoOfFinrankEq_def (hE : finrank ℝ E₁ = finrank ℝ E₂)
    (φ : C(M, N)) (hφ : IsHomeomorph φ) (x : M) :
    orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ x =
      TopCat.Presheaf.stalkIsoOfPushforwardIso (f := TopCat.ofHom φ) hφ.isInducing
        ((TopCat.Sheaf.forget _ _).mapIso
          (orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ hφ)) x :=
  (rfl)

/-- `orientationSheafStalkIsoOfFinrankEq` sends the germ at `x` of a section over
the preimage `φ⁻¹ V` of an open set `V` of `N` to the germ at `φ x` of its image over `V` under
`orientationSheafPushforwardIsoOfFinrankEq`. -/
@[reassoc]
theorem germ_orientationSheafStalkIsoOfFinrankEq_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) (V : Opens N) (x : M)
    (hx : φ x ∈ V) :
    (orientationSheaf k M I₁).presheaf.germ ((Opens.map (TopCat.ofHom φ)).obj V) x hx ≫
        (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ x).hom =
      (orientationSheafPushforwardIsoOfFinrankEq k I₁ I₂ hE φ hφ).hom.hom.app
          (Opposite.op V) ≫
        (orientationSheaf k N I₂).presheaf.germ V (φ x) hx := by
  rw [orientationSheafStalkIsoOfFinrankEq_def]
  -- `exact`: the component of `(TopCat.Sheaf.forget _ _).mapIso` is that of the sheaf morphism
  -- only by unfolding
  exact TopCat.Presheaf.germ_stalkIsoOfPushforwardIso_hom (f := TopCat.ofHom φ) _ _ V x hx

omit [T2Space M] [T2Space N] in
/-- The stalk isomorphism of the pushforward along `φ` of an equality `F₁ = F₂` of sheaves on
`M`, followed by an isomorphism `α`, is the identification of the stalks of `F₁` and `F₂`
followed by the stalk isomorphism of `α`. -/
private theorem stalkIsoOfPushforwardIso_mapIso_eqToIso_trans_hom (φ : C(M, N))
    (hφ : IsHomeomorph φ) {F₁ F₂ : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M)} (h : F₁ = F₂)
    {G : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of N)}
    (α : (TopCat.Sheaf.pushforward _ (TopCat.ofHom φ)).obj F₂ ≅ G) (x : M) :
    (TopCat.Presheaf.stalkIsoOfPushforwardIso (f := TopCat.ofHom φ) hφ.isInducing
        ((TopCat.Sheaf.forget _ _).mapIso
          ((TopCat.Sheaf.pushforward _ (TopCat.ofHom φ)).mapIso (eqToIso h) ≪≫ α)) x).hom =
      eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦
          F.presheaf.stalk x) h) ≫
        (TopCat.Presheaf.stalkIsoOfPushforwardIso (f := TopCat.ofHom φ) hφ.isInducing
          ((TopCat.Sheaf.forget _ _).mapIso α) x).hom := by
  subst h
  simp

/-- The stalk isomorphism `orientationSheafStalkIsoOfFinrankEq` is the
identification of the stalks of the two equal orientation sheaves of `M`, for `I₁` and for the
charts of `N` pulled back along `φ`, followed by `orientationSheafStalkIsoOfIsHomeomorph` for the
pulled-back charts. -/
private theorem orientationSheafStalkIsoOfFinrankEq_hom_eq
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) (x : M) :
    letI : ChartedSpace H₂ M := (hφ.homeomorph φ).symm.chartedSpace
    (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ x).hom =
      eqToHom (congrArg (fun F : TopCat.Sheaf (ModuleCat.{w} k) (TopCat.of M) ↦
          F.presheaf.stalk x) (orientationSheaf_eq_of_finrank_eq_of_interior_eq k I₁ I₂ hE
            ((hφ.homeomorph φ).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE))) ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I₂ I₂ φ hφ x).hom := by
  rw [orientationSheafStalkIsoOfFinrankEq_def,
    orientationSheafPushforwardIsoOfFinrankEq_def,
    orientationSheafStalkIsoOfIsHomeomorph_def]
  exact stalkIsoOfPushforwardIso_mapIso_eqToIso_trans_hom k φ hφ _ _ x

/-- At a point `p` of the interior of `M` for `I₁`, and a point `q` of the interior of `N` for
`I₂` equal to `φ p`, the stalk isomorphism `orientationSheafStalkIsoOfFinrankEq` at
`p`, followed by the identification of the stalks at `φ p` and `q`, and read in
`H_{dim E₁}(M, M ∖ {p})` and `H_{dim E₂}(N, N ∖ {q})` through
`orientationSheafStalkIsoOfMemInterior`, is the change of degree from `dim E₁` to `dim E₂`
followed by the map of local homology that `φ` induces. -/
@[reassoc]
theorem
    orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) (p : I₁.interior M)
    (q : N) (hq : φ p = q) (hqI : q ∈ I₂.interior N) :
    (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ p).hom ≫
        eqToHom (congrArg (orientationSheaf k N I₂).presheaf.stalk hq) ≫
        (orientationSheafStalkIsoOfMemInterior k N I₂ ⟨q, hqI⟩).hom =
      (orientationSheafStalkIsoOfMemInterior k M I₁ p).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({p.val} : Set M)) hE) ≫
        localHomologyMap (ModuleCat.of k k) φ (S := {p.val}) (T := {q})
          (fun _ hx ↦ hφ.injective ((Set.mem_singleton_iff.1 hx).trans hq.symm))
          (finrank ℝ E₂) := by
  let : ChartedSpace H₂ M := (hφ.homeomorph φ).symm.chartedSpace
  have hint := (hφ.homeomorph φ).modelWithCornersInterior_eq_symm_chartedSpace I₁ I₂ hE
  have hp₂ : p.val ∈ I₂.interior M := hint ▸ p.property
  have h1 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₂ I₂ φ hφ ⟨p.val, hp₂⟩ q hq hqI
  have h2 := eqToHom_comp_orientationSheafStalkIsoOfMemInterior_hom_of_finrank_eq k I₁ I₂ hE hint
    p.val p.property hp₂
  rw [orientationSheafStalkIsoOfFinrankEq_hom_eq, Category.assoc]
  exact (whisker_eq _ h1).trans ((Category.assoc _ _ _).symm.trans
    ((eq_whisker h2 _).trans (Category.assoc _ _ _)))

/-- **Naturality of the stalk isomorphism.** For homeomorphisms `a : M → M` and `b : N → N` with
`φ ∘ a = b ∘ φ`, and a point `x` of the interior of `M` for `I₁`, the stalk isomorphism
`orientationSheafStalkIsoOfFinrankEq` of `φ` at `x` followed by the stalk isomorphism
`orientationSheafStalkIsoOfIsHomeomorph` of `b` at `φ x` is the stalk isomorphism of `a` at `x`
followed by that of `φ` at `a x` and the identification of the stalks at `φ (a x) = b (φ x)`. -/
@[reassoc]
theorem orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfIsHomeomorph_hom
    (hE : finrank ℝ E₁ = finrank ℝ E₂) (φ : C(M, N)) (hφ : IsHomeomorph φ) (a : C(M, M))
    (ha : IsHomeomorph a) (b : C(N, N)) (hb : IsHomeomorph b) (h : ∀ y, φ (a y) = b (φ y))
    (x : M) (hx : x ∈ I₁.interior M) :
    (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ x).hom ≫
        (orientationSheafStalkIsoOfIsHomeomorph k I₂ I₂ b hb (φ x)).hom =
      (orientationSheafStalkIsoOfIsHomeomorph k I₁ I₁ a ha x).hom ≫
        (orientationSheafStalkIsoOfFinrankEq k I₁ I₂ hE φ hφ (a x)).hom ≫
        eqToHom (congrArg (orientationSheaf k N I₂).presheaf.stalk (h x)) := by
  have hφx : φ x ∈ I₂.interior N :=
    (hφ.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₁ I₂ hE x).2 hx
  have hax : a x ∈ I₁.interior M :=
    (ha.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₁ I₁ rfl x).2 hx
  have hq : b (φ x) ∈ I₂.interior N :=
    (hb.isOpenEmbedding.isLocalHomeomorph.mem_modelWithCorners_interior_iff I₂ I₂ rfl _).2 hφx
  have e1 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₂ I₂ b hb ⟨φ x, hφx⟩ (b (φ x)) rfl hq
  have e2 := orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    k I₁ I₂ hE φ hφ ⟨x, hx⟩ (φ x) rfl hφx
  have e3 :=
    orientationSheafStalkIsoOfIsHomeomorph_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
      k I₁ I₁ a ha ⟨x, hx⟩ (a x) rfl hax
  have e4 := orientationSheafStalkIsoOfFinrankEq_hom_comp_orientationSheafStalkIsoOfMemInterior_hom
    k I₁ I₂ hE φ hφ ⟨a x, hax⟩ (b (φ x)) (h x) hq
  rw [eqToHom_refl, Category.id_comp] at e1 e2 e3
  -- the change of degree commutes with the map of local homology of `a`
  have e5 := eqToHom_naturality (fun n ↦ localHomologyMap (ModuleCat.of k k) a
    (S := {x}) (T := {a x}) (fun _ hy ↦ ha.injective (Set.mem_singleton_iff.1 hy)) n) hE
  -- the maps of local homology of `φ ∘ a` and of `b ∘ φ`
  have e6 : localHomologyMap (ModuleCat.of k k) a (S := {x}) (T := {a x})
        (fun _ hy ↦ ha.injective (Set.mem_singleton_iff.1 hy)) (finrank ℝ E₂) ≫
      localHomologyMap (ModuleCat.of k k) φ (S := {a x}) (T := {b (φ x)})
        (fun _ hy ↦ hφ.injective ((Set.mem_singleton_iff.1 hy).trans (h x).symm))
        (finrank ℝ E₂) =
      localHomologyMap (ModuleCat.of k k) φ (S := {x}) (T := {φ x})
          (fun _ hy ↦ hφ.injective (Set.mem_singleton_iff.1 hy)) (finrank ℝ E₂) ≫
        localHomologyMap (ModuleCat.of k k) b (S := {φ x}) (T := {b (φ x)})
          (fun _ hy ↦ hb.injective (Set.mem_singleton_iff.1 hy)) (finrank ℝ E₂) :=
    (localHomologyMap_comp _ _ _ _ _ _).trans
      ((localHomologyMap_congr _ (ContinuousMap.ext h) _ _).trans
        (localHomologyMap_comp _ _ _ _ _ _).symm)
  rw [← cancel_mono (orientationSheafStalkIsoOfMemInterior k N I₂ ⟨b (φ x), hq⟩).hom]
  simp only [Category.assoc]
  rw [e4, reassoc_of% e3, reassoc_of% e5, e6, e1, reassoc_of% e2]

end SymplecticGeometry
