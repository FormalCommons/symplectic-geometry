/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Homeomorph
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChartComparison
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.LocalHomeomorph.FamilyChartComparison
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Transport of orientation sheaves along a continuous family of homeomorphisms

Let `M` be a Hausdorff space charted with corners on a finite-dimensional real normed space `E`,
with model `I`, let `P` be a topological space and `h : P → (M ≃ₜ M)` a family of homeomorphisms
with `(t, y) ↦ h t y` continuous. A section `s` of the orientation sheaf of `M` over an open set
`U` is transported along `h t` to a section over `(h t)⁻¹ U`, by the inverse of
`SymplecticGeometry.orientationSheafPushforwardIsoOfHomeomorph`. This file shows that at a point
`x` of the interior `M°` with `h t₀ x ∈ U`, the germ at `x` of the transported section does not
change for `t` near `t₀`
(`SymplecticGeometry.eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq`).

The proof reads everything in the local homology of the interior `M°`, which is charted on `E`
without boundary, through `SymplecticGeometry.orientationSheafInteriorStalkIso`:

* the germ at `x` of the section transported along a homeomorphism `φ` is the germ of `s` at
  `φ x` followed by the inverse of the map of local homology of the restriction `φ°` of `φ` to
  the interiors
  (`SymplecticGeometry.germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp`, from
  `SymplecticGeometry.orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom`);
* the germs of `s` at two points of a compact star-convex set `L` of a chart of `M°` inside `U`
  are both restrictions of the component of `s` on `L`, so they correspond under
  `TauCeti.localHomologyChartIso`
  (`SymplecticGeometry.orientationKSheafKRestrictSingleton_comp_localHomologyChartIso_hom`);
* the restrictions `(h t)°` form a continuous family of homeomorphisms of `M°`, whose local
  homology isomorphisms are locally constant once compared through such a chart
  (`ContinuousMap.exists_localHomologyIsoOfIsLocalHomeomorph_curry_hom_comp_localHomologyChartIso`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition 8.3.1,
  which uses this fact.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.2, the local constancy of local
  degrees, and Section 3.3, local homology and orientations.
-/

public section

noncomputable section

open CategoryTheory Topology TopologicalSpace Module TauCeti Filter Metric Set

universe w

namespace SymplecticGeometry

section Boundaryless

variable (k : Type w) [Ring k] {X : Type w} [TopologicalSpace X] [T2Space X]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X]

/-- **Components of a section at two points of a chart ball.** For a section over an open set
`V` of the sheaf of the orientation K-sheaf of a manifold `X` without boundary, and a compact set
`L` of the target of a chart `φ`, star-convex about the chart values of two points `a` and `b`,
with `φ.symm '' L ⊆ V`, the component of the section on `{a}`, followed by the comparison
`TauCeti.localHomologyChartIso` through `L` from `a` to `b`, is its component on `{b}`: both are
restrictions of its component on `φ.symm '' L`. -/
theorem orientationKSheafKRestrictSingleton_comp_localHomologyChartIso_hom
    (φ : OpenPartialHomeomorph X E) {L : Set E} (hLc : IsCompact L) (hLφ : L ⊆ φ.target)
    {a b : X} (ha : a ∈ φ.source) (haL : φ a ∈ L) (hLa : StarConvex ℝ (φ a) L)
    (hb : b ∈ φ.source) (hbL : φ b ∈ L) (hLb : StarConvex ℝ (φ b) L)
    (V : Opens X) (hLV : φ.symm '' L ⊆ V) :
    orientationKSheafKRestrictSingleton k X a V (hLV ⟨φ a, haL, φ.left_inv ha⟩) ≫
        (localHomologyChartIso (ModuleCat.of k k) φ hLc hLφ ha haL hLa hb hbL hLb
          (finrank ℝ E)).hom =
      orientationKSheafKRestrictSingleton k X b V (hLV ⟨φ b, hbL, φ.left_inv hb⟩) := by
  have := ChartedSpace.locallyCompactSpace E X
  have hS : IsCompact (φ.symm '' L) := hLc.image_of_continuousOn
    (φ.continuousOn_symm.mono hLφ)
  let C : Compacts (TopCat.of X) := ⟨φ.symm '' L, hS⟩
  have haS : ({a} : Set X) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ a, haL, φ.left_inv ha⟩
  have hbS : ({b} : Set X) ⊆ φ.symm '' L := singleton_subset_iff.2 ⟨φ b, hbL, φ.left_inv hb⟩
  have haC : ({a} : Compacts (TopCat.of X)) ≤ C := haS
  have hbC : ({b} : Compacts (TopCat.of X)) ≤ C := hbS
  rw [orientationKSheafKRestrictSingleton_def, orientationKSheafKRestrictSingleton_def]
  -- the component on `{a}` is the component on `C` followed by the restriction to `{a}`
  rw [← (orientationKSheaf (ModuleCat.of k k) X E).obj.kRestrict_map V (homOfLE haC).op hLV,
    ← (orientationKSheaf (ModuleCat.of k k) X E).obj.kRestrict_map V (homOfLE hbC).op hLV]
  simp only [Category.assoc]
  congr 2
  -- the restriction maps of the orientation K-sheaf are those of local homology
  rw [Functor.congr_hom (orientationKSheaf_obj (ModuleCat.of k k) X E) (homOfLE haC).op,
    Functor.congr_hom (orientationKSheaf_obj (ModuleCat.of k k) X E) (homOfLE hbC).op]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  congr 1
  -- `change`: the restriction maps of `TauCeti.localHomologyKPresheaf` are those of local
  -- homology, and the remaining `eqToHom`s are identities, by definition
  change localHomologyRestriction (ModuleCat.of k k) haS (finrank ℝ E) ≫ 𝟙 _ ≫ _ =
    localHomologyRestriction (ModuleCat.of k k) hbS (finrank ℝ E) ≫ 𝟙 _
  simp only [Category.id_comp, Category.comp_id]
  exact localHomologyRestriction_comp_localHomologyChartIso_hom (ModuleCat.of k k) φ hLc hLφ ha
    haL hLa hb hbL hLb haS (finrank ℝ E)

end Boundaryless

variable (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- **Germs at two points of a chart ball of the interior.** For a section over an open set `U`
of the orientation sheaf of `M`, and a compact set `L` of the target of a chart `φ` of the
interior `M°`, star-convex about the chart values of two points `a` and `b` of `M°`, whose image
lies in `U`, the germ at `a` read in `Hₙ(M°, M° ∖ {a})` through
`orientationSheafInteriorStalkIso`, followed by `TauCeti.localHomologyChartIso` through `L`
from `a` to `b`, is the germ at `b` read in the same way, `n = dim E`. -/
theorem germ_orientationSheafInteriorStalkIso_hom_comp_localHomologyChartIso_hom
    (φ : OpenPartialHomeomorph (I.interior M) E) {L : Set E} (hLc : IsCompact L)
    (hLφ : L ⊆ φ.target) {a b : I.interior M} (ha : a ∈ φ.source) (haL : φ a ∈ L)
    (hLa : StarConvex ℝ (φ a) L) (hb : b ∈ φ.source) (hbL : φ b ∈ L)
    (hLb : StarConvex ℝ (φ b) L) (U : Opens M) (hLU : Subtype.val '' (φ.symm '' L) ⊆ U) :
    (orientationSheaf k M I).presheaf.germ U a.val
          (hLU ⟨a, ⟨φ a, haL, φ.left_inv ha⟩, rfl⟩) ≫
        (orientationSheafInteriorStalkIso k M I a).hom ≫
        (localHomologyChartIso (ModuleCat.of k k) φ hLc hLφ ha haL hLa hb hbL hLb
          (finrank ℝ E)).hom =
      (orientationSheaf k M I).presheaf.germ U b.val
          (hLU ⟨b, ⟨φ b, hbL, φ.left_inv hb⟩, rfl⟩) ≫
        (orientationSheafInteriorStalkIso k M I b).hom := by
  rw [germ_orientationSheafInteriorStalkIso_hom_assoc, germ_orientationSheafInteriorStalkIso_hom,
    orientationKSheafKRestrictSingleton_comp_localHomologyChartIso_hom k φ hLc hLφ ha haL hLa hb
      hbL hLb _ (fun y hy ↦ hLU ⟨y, hy, rfl⟩)]

/-- **The germ of a transported section at an interior point.** For a homeomorphism
`φ : M ≃ₜ M`, an open set `V` of `M` and a point `x` of the interior `M°` with `φ x ∈ V`, the germ
at `φ x` of a section over `V`, read in `Hₙ(M°, M° ∖ {φ x})` through
`orientationSheafInteriorStalkIso`, is the germ at `x` of the section transported along `φ` to
`φ⁻¹ V`, read in `Hₙ(M°, M° ∖ {x})`, followed by the map of local homology of the restriction
`φ°` of `φ` to `M°`, `n = dim E`. -/
theorem germ_orientationSheafInteriorStalkIso_hom_eq_inv_app_germ_comp (φ : M ≃ₜ M)
    (V : Opens M) (x : I.interior M)
    (hx : x.val ∈ (Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M) φ).hom).obj
      V) :
    (orientationSheaf k M I).presheaf.germ V (φ.restrictModelWithCornersInterior I I rfl x).val
          hx ≫
        (orientationSheafInteriorStalkIso k M I (φ.restrictModelWithCornersInterior I I rfl x)).hom =
      (orientationSheafPushforwardIsoOfHomeomorph k I I φ).inv.hom.app (Opposite.op V) ≫
        (orientationSheaf k M I).presheaf.germ _ x.val hx ≫
        (orientationSheafInteriorStalkIso k M I x).hom ≫
        TauCeti.localHomologyMap (ModuleCat.of k k)
          (φ.restrictModelWithCornersInterior I I rfl).toContinuousMap
          (S := {x}) (T := {φ.restrictModelWithCornersInterior I I rfl x})
          (fun _ h ↦ Homeomorph.injective _ (Set.mem_singleton_iff.1 h))
          (Module.finrank ℝ E) := by
  rw [← orientationSheafStalkIsoOfHomeomorph_hom_comp_orientationSheafInteriorStalkIso_hom]
  have hg := germ_orientationSheafStalkIsoOfHomeomorph_hom_assoc k I I φ V x hx
    (orientationSheafInteriorStalkIso k M I (φ.restrictModelWithCornersInterior I I rfl x)).hom
  -- the transport and its inverse cancel over `V`
  have hinv :
      (orientationSheafPushforwardIsoOfHomeomorph k I I φ).inv.hom.app (Opposite.op V) ≫
        (orientationSheafPushforwardIsoOfHomeomorph k I I φ).hom.hom.app (Opposite.op V) =
      𝟙 _ := by
    rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, Iso.inv_hom_id]
    rfl
  have h := congrArg
    ((orientationSheafPushforwardIsoOfHomeomorph k I I φ).inv.hom.app (Opposite.op V) ≫ ·) hg
  -- a term: the composites are well typed only up to unfolding, since the image of `x` in `M°`
  -- is `φ x` by definition, so `rw` cannot reassociate them
  exact (h.trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) hinv).trans (Category.id_comp _))))).symm

variable {P : Type*} [TopologicalSpace P]

/-- **The germs of the transport along a continuous family of homeomorphisms are locally
constant in the parameter at interior points.** Let `h : P → (M ≃ₜ M)` be a family of
homeomorphisms with `(t, y) ↦ h t y` continuous, `U` an open set of `M`, `x` a point of the
interior `M°` and `t₀ : P` with `h t₀ x ∈ U`. For `t` near `t₀`, `h t x` lies in `U`, and the map
that sends a section of the orientation sheaf over `U` to the germ at `x` of its transport along
`h t` (the inverse of `orientationSheafPushforwardIsoOfHomeomorph`) is the same as for `t₀`. -/
theorem eventually_orientationSheafPushforwardIsoOfHomeomorph_inv_app_germ_eq
    (h : P → (M ≃ₜ M)) (hh : Continuous fun q : P × M ↦ h q.1 q.2) (U : Opens M)
    (x : I.interior M) (t₀ : P)
    (hx : x.val ∈ (Opens.map (TopCat.isoOfHomeo (X := TopCat.of M) (Y := TopCat.of M)
      (h t₀)).hom).obj U) :
    ∀ᶠ t in 𝓝 t₀, ∃ hxt : x.val ∈ (Opens.map (TopCat.isoOfHomeo (X := TopCat.of M)
        (Y := TopCat.of M) (h t)).hom).obj U,
      (orientationSheafPushforwardIsoOfHomeomorph k I I (h t)).inv.hom.app (Opposite.op U) ≫
          (orientationSheaf k M I).presheaf.germ _ x.val hxt =
        (orientationSheafPushforwardIsoOfHomeomorph k I I (h t₀)).inv.hom.app (Opposite.op U) ≫
          (orientationSheaf k M I).presheaf.germ _ x.val hx := by
  sorry

end SymplecticGeometry

end
