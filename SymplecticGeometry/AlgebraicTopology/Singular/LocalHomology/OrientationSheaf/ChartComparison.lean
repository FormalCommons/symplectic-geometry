/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.ChartComparison

/-!
# The orientation sheaf and the comparison of local homology through a chart

The isomorphism `TauCeti.localHomologyChartIso` identifies the local homology groups
`Hₙ(X, X ∖ {a})` and `Hₙ(X, X ∖ {b})` of two points of a compact star-convex set `L` in the target
of a chart `φ`, through the local homology of `φ.symm '' L`. This file shows that sections of the
orientation sheaf are compatible with it.

* `SymplecticGeometry.orientationKSheafKRestrictSingleton_comp_localHomologyChartIso_hom`: for a
  manifold `X` without boundary and a section over an open set containing `φ.symm '' L`, the
  comparison sends its component on `{a}` to its component on `{b}`. Both are restrictions of its
  component on `φ.symm '' L` (`TopCat.KPresheaf.kRestrict_map`), and the comparison is
  characterized on such restrictions by
  `TauCeti.localHomologyRestriction_comp_localHomologyChartIso_hom`.
* `SymplecticGeometry.germ_orientationSheafInteriorStalkIso_hom_comp_localHomologyChartIso_hom`:
  the same for germs of the orientation sheaf of a manifold `M` with corners at two points of its
  interior `M°`, read in the local homology of `M°` through
  `SymplecticGeometry.orientationSheafInteriorStalkIso`, for a chart of `M°`.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3, local homology and orientations.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module TauCeti Set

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
@[reassoc]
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
@[reassoc]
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


end SymplecticGeometry

end
