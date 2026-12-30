/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OrientationSheaf.Basic
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# The trivialization of the orientation sheaf at a point

Let `M` be a Hausdorff space charted on a finite-dimensional real normed space `E`, `n = dim E`,
let `j : M → E` be an open embedding and `ω` an orientation of `E`. The orientation class of `ω`
carried to `M` (`SymplecticGeometry.orientationKSheafSectionOfIsOpenEmbedding`) trivializes the
orientation sheaf of `M` (`SymplecticGeometry.orientationSheafIsoOfIsOpenEmbedding`). This file
describes both at a point `x` of `M`:

* `orientationKSheafSectionOfIsOpenEmbedding_app_comp_localHomologyIsoOfIsOpenEmbedding`:
  the local homology isomorphism `Hₙ(M, M ∖ {x}) ≅ Hₙ(E, E ∖ {j x})` of `j`
  (`TauCeti.localHomologyIsoOfIsOpenEmbedding`) carries the component on `{x}` of the class
  carried to `M` to the component on `{j x}` of the class of `ω`. This is excision
  (`TauCeti.orientationKSheafPullbackIso_hom_hom_app_comp_localHomologyMap`) on `{x}`.
* `SymplecticGeometry.orientationSheafIsoOfIsOpenEmbedding_stalk`: read through evaluation at `x`
  and `SymplecticGeometry.orientationKSheafStalkIso`, the trivialization is on stalks the component
  on `{x}` of the class carried to `M`. It is the case of
  `TopCat.KSheaf.locallyConstantSMulIso_stalk`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2.
* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 3.3: orientations of `ℝⁿ` and of its
  open subsets.
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] {M : Type w} [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E M] {j : C(M, E)} (hj : Topology.IsOpenEmbedding j)
  (ω : Orientation ℝ E (Fin (Module.finrank ℝ E)))

/-- The component on a point `x` of `orientationKSheafSectionOfIsOpenEmbedding`, the orientation
class of `ω` carried to `M`, followed by the local homology isomorphism
`Hₙ(M, M ∖ {x}) ≅ Hₙ(E, E ∖ {j x})` of `j`, `n = dim E`, is the component on `{j x}` of the
orientation class of `ω`. -/
theorem orientationKSheafSectionOfIsOpenEmbedding_app_comp_localHomologyIsoOfIsOpenEmbedding
    (x : M) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (orientationKSheafSectionOfIsOpenEmbedding k hj ω).app (Opposite.op {x}) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫
        (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hj x
          (Module.finrank ℝ E)).hom =
      (Orientation.orientationKSheafSection (ModuleCat.of k k) ω).app
          (Opposite.op ({j x} : Compacts (TopCat.of E))) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({j x} : Compacts (TopCat.of E))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) E E)) := by
  have := ChartedSpace.locallyCompactSpace E M
  have hd : (TauCeti.localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) hj x
      (Module.finrank ℝ E)).hom =
      TauCeti.localHomologyMap (ModuleCat.of k k) j (S := {x}) (T := j '' {x})
          (hj.injective.preimage_image _).subset (Module.finrank ℝ E) ≫
        eqToHom (congrArg (TauCeti.localHomology (ModuleCat.of k k) · (Module.finrank ℝ E))
          (Set.image_singleton (f := j) (a := x))) := by
    rw [TauCeti.localHomologyIsoOfIsOpenEmbedding_hom_continuousMap,
      TauCeti.localHomologyMap_comp_eqToHom _ _ Set.image_singleton]
  have hm := Compacts.map_singleton j.continuous x
  have hσ := eqToHom_naturality
    (fun K : (Compacts (TopCat.of E))ᵒᵖ ↦
      (Orientation.orientationKSheafSection (ModuleCat.of k k) ω).app K)
    (congrArg Opposite.op hm)
  simp only [Functor.const_obj_obj, eqToHom_refl, Category.id_comp] at hσ
  rw [orientationKSheafSectionOfIsOpenEmbedding_app, hd, ← hσ]
  refine (Category.assoc _ _ _).trans ((whisker_eq _
    (TauCeti.orientationKSheafPullbackIso_hom_hom_app_comp_localHomologyMap_assoc
      (ModuleCat.of k k) E hj (Opposite.op {x}) _)).trans ?_)
  rw [Category.assoc]
  exact whisker_eq _ ((eqToHom_trans _ _).trans (eqToHom_trans _ _).symm)


/-- On the stalks at `x`, read as `k` through evaluation at `x` and as `Hₙ(M, M ∖ {x})`,
`n = dim E`, through `orientationKSheafStalkIso`, the isomorphism
`orientationSheafIsoOfIsOpenEmbedding k hj ω` is the component on `{x}` of the orientation class
of `ω` carried to `M`. -/
theorem orientationSheafIsoOfIsOpenEmbedding_stalk (x : M) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (TopCat.locallyConstantModuleCatSheafStalkEquiv (TopCat.of M) k k x).toModuleIso.inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) x).map
          (orientationSheafIsoOfIsOpenEmbedding k hj ω).hom.hom ≫
        (orientationKSheafStalkIso k M x (E := E)).hom =
      (orientationKSheafSectionOfIsOpenEmbedding k hj ω).app (Opposite.op {x}) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) := by
  have := ChartedSpace.locallyCompactSpace E M
  rw [orientationKSheafStalkIso_def, Iso.trans_hom, eqToIso.hom,
    orientationSheafIsoOfIsOpenEmbedding_def]
  refine Eq.trans ?_ (TopCat.KSheaf.locallyConstantSMulIso_stalk_assoc
    (σ := orientationKSheafSectionOfIsOpenEmbedding k hj ω) (fun _ ↦ inferInstance) x _)
  exact whisker_eq _ (Category.assoc _ _ _).symm

/-- `orientationSheafIsoOfIsOpenEmbedding_stalk` composed on the right with a morphism `h`. -/
-- Written out, not generated by `@[reassoc]`: an object at which two of the composites meet is
-- spelled differently on the two sides of the junction, and the spellings agree only by
-- unfolding, so the generated form keeps a composite `(_ ≫ _) ≫ h` on the right side.
theorem orientationSheafIsoOfIsOpenEmbedding_stalk_assoc (x : M) {Z : ModuleCat.{w} k}
    (h : TauCeti.localHomology (ModuleCat.of k k) ({x} : Set M) (Module.finrank ℝ E) ⟶ Z) :
    haveI := ChartedSpace.locallyCompactSpace E M
    (TopCat.locallyConstantModuleCatSheafStalkEquiv (TopCat.of M) k k x).toModuleIso.inv ≫
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{w} k) (X := TopCat.of M) x).map
          (orientationSheafIsoOfIsOpenEmbedding k hj ω).hom.hom ≫
        (orientationKSheafStalkIso k M x (E := E)).hom ≫ h =
      (orientationKSheafSectionOfIsOpenEmbedding k hj ω).app (Opposite.op {x}) ≫
        eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of M))))
          (TauCeti.orientationKSheaf_obj (ModuleCat.of k k) M E)) ≫ h :=
  ((reassoc_of% orientationSheafIsoOfIsOpenEmbedding_stalk k hj ω x) h).trans
    (Category.assoc _ _ _)

end SymplecticGeometry

end
