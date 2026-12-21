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
# The stalk of the orientation sheaf at an interior point

Let `M` be a Hausdorff space charted on `H` with a model with corners `I` on a finite-dimensional
real normed space `E`, and `n = dim E`. At a point `x` of the manifold interior `M°` of `M`, this
file reads the stalk of the orientation sheaf of `M` as the local homology `Hₙ(M, M ∖ {x}; k)` of
`M` itself (`SymplecticGeometry.orientationSheafStalkIsoOfMemInterior`): the isomorphism
`SymplecticGeometry.orientationSheafInteriorStalkIso` to `Hₙ(M°, M° ∖ {x}; k)`, followed by
excision along the open set `M° ⊆ M` (`TauCeti.localHomologyIsoOfIsOpenEmbedding`).
`SymplecticGeometry.germ_orientationSheafStalkIsoOfMemInterior_hom` says what it does to the germ
at `x` of a section over an open `U ∋ x`.

When `M` is charted on a half-space `{x : E | 0 ≤ f x}`, the stalk at `x ∈ M°` of the orientation
sheaf relative to the boundary is `Hₙ(M, M ∖ {x}; k)` too
(`SymplecticGeometry.orientationRelBoundarySheafStalkIso`), and
`SymplecticGeometry.orientationSheafRelBoundaryStalkIso` composes the two isomorphisms, so that
it compares the stalks of the two sheaves through the excision map
`Hₙ(M°, M° ∖ {x}; k) → Hₙ(M, M ∖ {x}; k)`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, Definition A.6.2
  (the orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Topology TopologicalSpace Module TauCeti

universe w

namespace SymplecticGeometry

variable (k : Type w) [Ring k] (M : Type w) [TopologicalSpace M] [T2Space M]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [ChartedSpace H M]

/-- At a point `x` of the manifold interior `M°` of `M`, the stalk of the orientation sheaf of `M`
is the local homology `Hₙ(M, M ∖ {x}; k)` of `M` itself, `n = dim E`: the isomorphism
`SymplecticGeometry.orientationSheafInteriorStalkIso` to `Hₙ(M°, M° ∖ {x}; k)`, followed by the
excision isomorphism `TauCeti.localHomologyIsoOfIsOpenEmbedding` of the inclusion of the open set
`M° ⊆ M`. -/
def orientationSheafStalkIsoOfMemInterior (x : I.interior M) :
    (orientationSheaf k M I).presheaf.stalk x.val ≅
      localHomology (ModuleCat.of k k) ({x.val} : Set M) (finrank ℝ E) :=
  orientationSheafInteriorStalkIso k M I x ≪≫
    localHomologyIsoOfIsOpenEmbedding (ModuleCat.of k k) (I.isOpenEmbedding_subtypeVal_interior M)
      x _

/-- The forward map of `orientationSheafStalkIsoOfMemInterior` is that of
`orientationSheafInteriorStalkIso` followed by the map of local homology induced by the inclusion
`M° → M`. -/
theorem orientationSheafStalkIsoOfMemInterior_hom (x : I.interior M) :
    (orientationSheafStalkIsoOfMemInterior k M I x).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
          (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset
          (finrank ℝ E) := by
  rw [orientationSheafStalkIsoOfMemInterior, Iso.trans_hom,
    localHomologyIsoOfIsOpenEmbedding_hom_subtypeVal]

/-- `orientationSheafStalkIsoOfMemInterior_hom` in a degree `d` equal to `dim E`: the forward
map of `orientationSheafStalkIsoOfMemInterior`, followed by the identification of degree `dim E`
with `d`, is that of `orientationSheafInteriorStalkIso`, followed by the identification of degrees
and the map of local homology in degree `d` induced by the inclusion `M° → M`. -/
theorem orientationSheafStalkIsoOfMemInterior_hom_comp_eqToHom (x : I.interior M) {d : ℕ}
    (h : finrank ℝ E = d) :
    (orientationSheafStalkIsoOfMemInterior k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x.val} : Set M)) h) =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        eqToHom (congrArg (localHomology (ModuleCat.of k k) ({x} : Set (I.interior M))) h) ≫
        localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
          (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset d := by
  subst h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp,
    orientationSheafStalkIsoOfMemInterior_hom]

/-- **`orientationSheafStalkIsoOfMemInterior` on germs.** For a section `s` of the orientation
sheaf of `M` over an open `U` containing the interior point `x`, the image of its germ at `x` in
`Hₙ(M, M ∖ {x}; k)` is the image, under the map of local homology induced by the inclusion
`M° → M`, of the component of `s` at `x` in `Hₙ(M°, M° ∖ {x}; k)`: its restriction to `{x}` as a
section of the orientation K-sheaf of `M°`. -/
@[reassoc]
theorem germ_orientationSheafStalkIsoOfMemInterior_hom (x : I.interior M) (U : Opens M)
    (hx : x.val ∈ U) :
    (orientationSheaf k M I).presheaf.germ U x.val hx ≫
        (orientationSheafStalkIsoOfMemInterior k M I x).hom =
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op U)) (orientationSheaf_presheaf k M I)) ≫
      (orientationKSheaf (ModuleCat.of k k) (I.interior M) E).obj.kRestrict
        ((Opens.map (Opens.inclusion' (X := TopCat.of M) (I.interiorOpens M))).obj U) {x}
        (Set.singleton_subset_iff.2 hx) ≫
      eqToHom (congrArg (fun P ↦ P.obj (Opposite.op ({x} : Compacts (TopCat.of (I.interior M)))))
        (orientationKSheaf_obj (ModuleCat.of k k) (I.interior M) E)) ≫
      localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
        (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset
        (finrank ℝ E) := by
  rw [orientationSheafStalkIsoOfMemInterior_hom, germ_orientationSheafInteriorStalkIso_hom_assoc]
  -- `rw [Category.assoc]` fails here: the K-sheaf restriction and the `eqToHom`s meet only up to
  -- unfolding the pushforward presheaf, which the motive of `rw` does not do
  exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _))

section RelBoundary

variable {f : StrongDual ℝ E} [ChartedSpace {x : E | 0 ≤ f x} M]
  (I : ModelWithCorners ℝ E {x : E | 0 ≤ f x})

/-- At a point `x` of the interior `M°` of `M`, the stalks of the orientation sheaf of `M` and of
the orientation sheaf relative to the boundary are isomorphic: both are `Hₙ(M, M ∖ {x}; k)`, by
`orientationSheafStalkIsoOfMemInterior` and `orientationRelBoundarySheafStalkIso`. -/
def orientationSheafRelBoundaryStalkIso (hf : f ≠ 0) (x : I.interior M) :
    (orientationSheaf k M I).presheaf.stalk x.val ≅
      (orientationRelBoundarySheaf k M hf).presheaf.stalk x.val :=
  orientationSheafStalkIsoOfMemInterior k M I x ≪≫
    (orientationRelBoundarySheafStalkIso k M hf x.val).symm

/-- The isomorphism `orientationSheafRelBoundaryStalkIso` is
`orientationSheafStalkIsoOfMemInterior` followed by the inverse of
`orientationRelBoundarySheafStalkIso`. -/
theorem orientationSheafRelBoundaryStalkIso_def (hf : f ≠ 0) (x : I.interior M) :
    orientationSheafRelBoundaryStalkIso k M I hf x =
      orientationSheafStalkIsoOfMemInterior k M I x ≪≫
        (orientationRelBoundarySheafStalkIso k M hf x.val).symm :=
  (rfl)

/-- The forward map of `orientationSheafRelBoundaryStalkIso` is the map of local homology at `x`
that the inclusion of the interior induces, read through the two stalk isomorphisms. -/
theorem orientationSheafRelBoundaryStalkIso_hom (hf : f ≠ 0) (x : I.interior M) :
    (orientationSheafRelBoundaryStalkIso k M I hf x).hom =
      (orientationSheafInteriorStalkIso k M I x).hom ≫
        localHomologyMap (ModuleCat.of k k) (ContinuousMap.subtypeVal _)
          (S := {x}) (T := {x.val}) (Subtype.val_injective.preimage_singleton x).subset
          (finrank ℝ E) ≫
        (orientationRelBoundarySheafStalkIso k M hf x.val).inv := by
  rw [orientationSheafRelBoundaryStalkIso_def, Iso.trans_hom,
    orientationSheafStalkIsoOfMemInterior_hom, Iso.symm_hom, Category.assoc]

/-- `orientationSheafRelBoundaryStalkIso` followed by `orientationRelBoundarySheafStalkIso` is
`orientationSheafStalkIsoOfMemInterior`. -/
@[reassoc (attr := simp)]
theorem orientationSheafRelBoundaryStalkIso_hom_comp (hf : f ≠ 0) (x : I.interior M) :
    (orientationSheafRelBoundaryStalkIso k M I hf x).hom ≫
        (orientationRelBoundarySheafStalkIso k M hf x.val).hom =
      (orientationSheafStalkIsoOfMemInterior k M I x).hom := by
  rw [orientationSheafRelBoundaryStalkIso_def, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

end RelBoundary

end SymplecticGeometry

end
