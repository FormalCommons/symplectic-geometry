/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Cofibrant.Replacement
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Glue
import SymplecticGeometry.AlgebraicTopology.FlowCategory.Cofibrant.LatchingProjective
import TauCeti.CategoryTheory.Monoidal.EqToHom

/-!
# The cofibrant replacement of a flow module, by recursion over the order of factors

The cofibrant replacement of a flow module `W` of cochain complexes of modules [Pardon2016, §7.4]
is built triple by triple, by well-founded recursion over the order of factors
`FlowModule.factorLT W IsZero`. This file runs that recursion. Since `FlowModule.factorLT` is
transitive (`FlowModule.factorLT_trans`), the triples below `t` are those of
`FlowModule.factorIio W IsZero t` (`Stratum/Boundary.lean`), and the value at a triple `t` of the
support is a partial flow module on `insert t (W.factorIio IsZero t)` with a map to `W`. At `t`,
the values at the triples below `t` are glued (`PartialFlowModule.glue`,
`PartialFlowModule.glueHom`) into a partial flow module on `W.factorIio IsZero t` with a map to
`W`, which is then extended across `t` by the mapping cylinder
(`PartialFlowModule.Hom.extendCylinder`, `PartialFlowModule.Hom.extendCylinderHom`).

The gluing needs the values to agree on the triples below two of them. The recursion does not
carry this agreement: it glues when the values agree, and takes a value of no use otherwise. A
proof by well-founded induction then shows that the value at each triple of the support restricts,
on the triples below it, to the values there (`FlowModule.restrict_replacementStage`), so that
any two values agree (`FlowModule.replacementStage_restrict_inter`), and the first branch is always
taken (`FlowModule.replacementStage_eq_extendCylinder`).

The values at all the triples of the support are then glued into a partial flow module on the
support with a map to `W`, and its extension by zero is the cofibrant replacement
`FlowModule.cofibrantReplacement W hwf`; the map `FlowModule.cofibrantReplacement.π` to `W` is
the glued map, and zero off the support.

## Main definitions and results

* `FlowModule.factorIio_subset_iUnion` and `FlowModule.isDownClosedIn_insert_factorIio`: the
  sets of the triples at or below the triples below `t` cover them, and are closed downward.
* `FlowModule.isNextTriple_factorIio`: the conditions `FlowModule.IsNextTriple` of one step of the
  replacement hold for `W.factorIio IsZero t` and a triple `t` of the support.
* `FlowModule.iUnion_insert_factorIio_support`: the support is the union of the sets of the
  triples at or below each of its triples.
* `FlowModule.PartialOver W S`: a partial flow module on `S` with a map to `W` on `S`, with its
  restriction `FlowModule.PartialOver.restrict`, its gluing `FlowModule.PartialOver.glue`, which
  restricts to each glued value (`FlowModule.PartialOver.restrict_glue`), and its extension
  across a triple `FlowModule.PartialOver.extendCylinder`, which restricts back
  (`FlowModule.PartialOver.restrict_extendCylinder`).
* `FlowModule.replacementGlue W t F hF`: the glued value on `W.factorIio IsZero t`, which
  restricts to each `F i` (`FlowModule.restrict_replacementGlue`).
* `FlowModule.replacementStage W hwf t`: the value of the recursion at `t`, defined by
  `WellFounded.fix` from `FlowModule.replacementStep`; `FlowModule.replacementStage_eq` is its
  unfolding equation, and `FlowModule.replacementStage_eq_extendCylinder` its unfolding at a
  triple of the support as the extension across `t` of the glued values below `t`.
* `FlowModule.restrict_replacementStage` and `FlowModule.replacementStage_restrict_inter`: the
  values restrict to one another, and agree on the triples below two of them.
* `FlowModule.replacementBelow W hwf t`: the gluing of the values below `t`, which the step at
  `t` extends; `FlowModule.replacementStage_obj_self`: the object at `t` of the value at `t` is
  the mapping cylinder of the step.
* `FlowModule.replacementSupport W hwf`: the values glued on the support, which restricts to the
  value at each of its triples (`FlowModule.restrict_replacementSupport`).
* `FlowModule.cofibrantReplacement W hwf` (`Q W`) and `FlowModule.cofibrantReplacement.π`: the
  cofibrant replacement and its map to `W`. `FlowModule.cofibrantReplacement_obj`: at a triple
  `t` of the support, the object of `Q W` is the mapping cylinder of the step at `t`, and
  `FlowModule.cofibrantReplacement.π_app`: `π` is there its projection onto `W.obj t`;
  `FlowModule.isZero_cofibrantReplacement_obj`: off the support, the object of `Q W` is zero.
* `FlowModule.support_cofibrantReplacement`: `Q W` has the support of `W`.
* `FlowModule.cofibrantReplacement.isSplitEpi_π_app` and
  `FlowModule.cofibrantReplacement.quasiIso_π_app`: at every triple, `π` is a split epimorphism,
  hence surjective in each degree, and a quasi-isomorphism.
* `FlowModule.toPartial_cofibrantReplacement_insert_factorIio` and
  `FlowModule.toPartial_cofibrantReplacement_factorIio`: at a triple `t` of the support, `Q W`
  is the value of the recursion at `t` on the triples at or below `t`, and agrees with the
  extension by zero of `FlowModule.replacementBelow W hwf t` on the triples below `t`.
* `FlowModule.cofibrantReplacementBoundaryColimitIso`: so the boundary colimit of `Q W` at `t` is
  that of this extension by zero, the source of the map whose mapping cylinder is the object of
  `Q W` at `t` (`FlowModule.ι_cofibrantReplacementBoundaryColimitIso_hom` gives it on the colimit
  injections); and `FlowModule.boundaryInclusion_cofibrantReplacement`: through this isomorphism
  and `FlowModule.cofibrantReplacement_obj`, the boundary inclusion of `Q W` at `t` is the
  inclusion `CochainComplex.mappingCylinder.ι₀` of the source into the cylinder. It is checked on
  the product and face maps into `t` (`FlowModule.boundaryColimit.hom_ext_of_prod_face`), which
  are `FlowModule.boundaryProd` and `FlowModule.boundaryFace` followed by `ι₀`
  (`PartialFlowModule.Hom.extendCylinder_prod_self`,
  `PartialFlowModule.Hom.extendCylinder_face_self`).
* `FlowModule.isCofibrant_cofibrantReplacement`: when the objects of `W` are projective in each
  degree and its strata at each triple are finitely many, `Q W` is cofibrant. By well-founded
  induction over `FlowModule.factorLT W IsZero`, the boundary colimit of `Q W` at `t` is
  projective in each degree (`FlowModule.projective_boundaryColimit_X`), so its inclusion `ι₀`
  into the cylinder is a monomorphism with projective cokernel in each degree
  (`CochainComplex.mappingCylinder.projective_cokernel_ι₀_f`), and the cylinder is projective in
  each degree (`CochainComplex.mappingCylinder.projective_X`).

## Implementation notes

The boundary colimits of the steps are taken under the hypothesis
`HasColimitsOfSize.{v, v}` on cochain complexes of modules, the boundary strata being indexed by
a type in the universe `v` of the generators; see `FlowCategory/Cofibrant/Basic.lean`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034][Pardon2016]
-/

public section

open CategoryTheory Limits MonoidalCategory

universe w v u

namespace SymplecticGeometry

variable {Z : SemiSSet.{u}} {P : Generators.{v, u} Z}

namespace FlowModule

/-! ### The triples below a triple -/

section FactorIio

variable {C : Type*} [Category C] [MonoidalCategory C] {W : FlowModule P C} {empty : C → Prop}

/-- The triples below `t` are covered by the sets of the triples below or equal to each of them. -/
theorem factorIio_subset_iUnion (t : Triple P) :
    W.factorIio empty t ⊆ ⋃ i : W.factorIio empty t, insert i.val (W.factorIio empty i.val) :=
  fun u hu ↦ Set.mem_iUnion.2 ⟨⟨u, hu⟩, Set.mem_insert u _⟩

theorem iUnion_insert_factorIio_subset_support (t : Triple P) :
    (⋃ i : W.factorIio empty t, insert i.val (W.factorIio empty i.val)) ⊆ W.support empty :=
  Set.iUnion_subset fun i ↦
    insert_factorIio_subset_support (factorIio_subset_support t i.property)

variable (W empty) in
/-- The support is the union of the sets of the triples below or equal to each of its triples. -/
theorem iUnion_insert_factorIio_support :
    ⋃ i : W.support empty, insert i.val (W.factorIio empty i.val) = W.support empty :=
  (Set.iUnion_subset fun i ↦ insert_factorIio_subset_support i.property).antisymm
    fun u hu ↦ Set.mem_iUnion.2 ⟨⟨u, hu⟩, Set.mem_insert u _⟩

/-- The triples below or equal to `t` are closed downward within any set of triples of the
support. -/
theorem isDownClosedIn_insert_factorIio {t : Triple P} {U : Set (Triple P)}
    (hU : U ⊆ W.support empty) : Triple.IsDownClosedIn (insert t (W.factorIio empty t)) U where
  prod h hu h₁ h₂ :=
    ⟨insert_factorIio_subset hu
        (Set.mem_insert_of_mem _ (mem_factorIio.2 (factorLT_of_isProd_left h (hU h₁) (hU h₂)))),
      insert_factorIio_subset hu
        (Set.mem_insert_of_mem _
          (mem_factorIio.2 (factorLT_of_isProd_right h (hU h₁) (hU h₂))))⟩
  face h hu h' := insert_factorIio_subset hu
    (Set.mem_insert_of_mem _ (mem_factorIio.2 (factorLT_of_isFace h (hU h'))))

/-- The triples below a triple `t` of the support, and `t`, satisfy the conditions of one step of
the cofibrant replacement. -/
theorem isNextTriple_factorIio {t : Triple P} (ht : t ∈ W.support IsZero) :
    W.IsNextTriple (W.factorIio IsZero t) t where
  notMem h := factorLT_irrefl W IsZero t (mem_factorIio.1 h)
  mem_support := ht
  subset_support := factorIio_subset_support t
  mem_of_factorLT_of_mem _ h _ h' := mem_factorIio.2 (factorLT_trans h' (mem_factorIio.1 h))
  mem_of_factorLT _ h := mem_factorIio.2 h

end FactorIio

/-! ### Partial flow modules with a map to a flow module -/

section PartialOver

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A partial flow module on a set `S` of triples with a map to the flow module `W` on `S`: the
data that each step of the cofibrant replacement of `W` builds. -/
@[ext]
structure PartialOver (W : FlowModule P C) (S : Set (Triple P)) where
  /-- The partial flow module. -/
  module : PartialFlowModule P C S
  /-- Its map to `W`. -/
  hom : module.Hom (W.toPartial S)

variable {W : FlowModule P C} {S T U : Set (Triple P)}

/-- The restriction of a partial flow module with a map to `W` to a subset. -/
@[expose, simps]
def PartialOver.restrict (X : W.PartialOver S) (h : T ⊆ S) : W.PartialOver T where
  module := X.module.restrict h
  hom := X.hom.restrict h

@[simp]
theorem PartialOver.restrict_rfl (X : W.PartialOver S) : X.restrict subset_rfl = X :=
  (rfl)

@[simp]
theorem PartialOver.restrict_restrict (X : W.PartialOver S) (hTS : T ⊆ S) (hUT : U ⊆ T) :
    (X.restrict hTS).restrict hUT = X.restrict (hUT.trans hTS) :=
  (rfl)

/-- If two partial flow modules with maps to `W` are equal, the components of their maps agree
up to the identification of their objects. -/
theorem PartialOver.hom_app_eq_of_eq {X Y : W.PartialOver S} (h : X = Y) {t : Triple P}
    (ht : t ∈ S) :
    X.hom.app t ht = eqToHom (by rw [h]) ≫ Y.hom.app t ht := by
  subst h
  rw [eqToHom_refl, Category.id_comp]

/-- The gluing of partial flow modules with maps to `W` on sets `S i` of triples, closed downward
in their union, that agree on the overlaps: `PartialFlowModule.glue` with the map
`PartialFlowModule.glueHom`. -/
noncomputable def PartialOver.glue {ι : Type*} {S : ι → Set (Triple P)}
    (F : ∀ i, W.PartialOver (S i))
    (hF : ∀ i j, (F i).restrict Set.inter_subset_left = (F j).restrict Set.inter_subset_right)
    (hS : ∀ i, Triple.IsDownClosedIn (S i) (⋃ j, S j)) : W.PartialOver (⋃ i, S i) where
  module := PartialFlowModule.glue (fun i j ↦ congrArg PartialOver.module (hF i j)) hS
  hom := PartialFlowModule.glueHom _ _ (fun i ↦ (F i).hom)
    fun i j ↦ (PartialOver.ext_iff.1 (hF i j)).2

/-- The gluing restricts to each of the glued partial flow modules with maps to `W`. -/
@[simp]
theorem PartialOver.restrict_glue {ι : Type*} {S : ι → Set (Triple P)}
    (F : ∀ i, W.PartialOver (S i))
    (hF : ∀ i j, (F i).restrict Set.inter_subset_left = (F j).restrict Set.inter_subset_right)
    (hS : ∀ i, Triple.IsDownClosedIn (S i) (⋃ j, S j)) (i : ι) :
    (PartialOver.glue F hF hS).restrict (Set.subset_iUnion S i) = F i :=
  PartialOver.ext (PartialFlowModule.restrict_glue _ hS i)
    (PartialFlowModule.restrict_glueHom _ hS _ (fun i j ↦ (PartialOver.ext_iff.1 (hF i j)).2) i)

end PartialOver

/-! ### One step of the recursion -/

section Recursion

variable {R : Type w} [CommRing R] {W : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ)}

/-- The extension of a partial flow module with a map to `W` across a new triple `t`, by
`PartialFlowModule.Hom.extendCylinder` and `PartialFlowModule.Hom.extendCylinderHom`. -/
@[expose, simps]
noncomputable def PartialOver.extendCylinder {S : Set (Triple P)} (X : W.PartialOver S)
    {t : Triple P} (hT : W.IsNextTriple S t)
    [HasColimit ((X.module.extend hT.isFactorConvex).boundaryDiagram IsZero t)] :
    W.PartialOver (insert t S) where
  module := X.hom.extendCylinder hT
  hom := X.hom.extendCylinderHom hT

/-- The extension across a new triple restricts back to the partial flow module and its map. -/
@[simp]
theorem PartialOver.restrict_extendCylinder {S : Set (Triple P)} (X : W.PartialOver S)
    {t : Triple P} (hT : W.IsNextTriple S t)
    [HasColimit ((X.module.extend hT.isFactorConvex).boundaryDiagram IsZero t)] :
    (X.extendCylinder hT).restrict (Set.subset_insert t S) = X :=
  PartialOver.ext (X.hom.restrict_extendCylinder hT) (X.hom.restrict_extendCylinderHom hT)

variable (W) in
/-- The values at the triples below `t` glued into a partial flow module on
`W.factorIio IsZero t` with a map to `W`, when they agree on the triples below two of them. -/
noncomputable def replacementGlue (t : Triple P)
    (F : ∀ i : W.factorIio IsZero t, W.PartialOver (insert i.val (W.factorIio IsZero i.val)))
    (hF : ∀ i j, (F i).restrict Set.inter_subset_left = (F j).restrict Set.inter_subset_right) :
    W.PartialOver (W.factorIio IsZero t) :=
  (PartialOver.glue F hF fun _ ↦
    isDownClosedIn_insert_factorIio (iUnion_insert_factorIio_subset_support t)).restrict
    (factorIio_subset_iUnion t)

/-- The glued value restricts to the value at each triple below `t`. -/
theorem restrict_replacementGlue {t : Triple P}
    (F : ∀ i : W.factorIio IsZero t, W.PartialOver (insert i.val (W.factorIio IsZero i.val)))
    (hF : ∀ i j, (F i).restrict Set.inter_subset_left = (F j).restrict Set.inter_subset_right)
    (i : W.factorIio IsZero t) :
    (W.replacementGlue t F hF).restrict (insert_factorIio_subset_factorIio i.property) = F i := by
  rw [replacementGlue, PartialOver.restrict_restrict]
  exact PartialOver.restrict_glue F hF _ i

variable [HasColimitsOfSize.{v, v} (CochainComplex (ModuleCat.{w} R) ℤ)]

variable (W) in
open Classical in
/-- One step of the recursion that builds the cofibrant replacement of `W` [Pardon2016, §7.4]:
from the values `F` at the triples below `t`, the extension across `t` of their gluing
`FlowModule.replacementGlue` when `t` lies in the support and the values agree on the triples
below two of them, and otherwise `W` itself with its identity, a value of no use. -/
noncomputable def replacementStep (t : Triple P)
    (F : ∀ i : W.factorIio IsZero t, W.PartialOver (insert i.val (W.factorIio IsZero i.val))) :
    W.PartialOver (insert t (W.factorIio IsZero t)) :=
  if h : t ∈ W.support IsZero ∧
      ∀ i j, (F i).restrict Set.inter_subset_left = (F j).restrict Set.inter_subset_right then
    (W.replacementGlue t F h.2).extendCylinder (isNextTriple_factorIio h.1)
  else
    { module := W.toPartial _
      hom :=
        { app _ _ := 𝟙 _
          prod _ _ _ _ := by simp
          face _ _ _ := by simp } }

theorem replacementStep_of_mem {t : Triple P}
    (F : ∀ i : W.factorIio IsZero t, W.PartialOver (insert i.val (W.factorIio IsZero i.val)))
    (ht : t ∈ W.support IsZero)
    (hF : ∀ i j, (F i).restrict Set.inter_subset_left = (F j).restrict Set.inter_subset_right) :
    W.replacementStep t F =
      (W.replacementGlue t F hF).extendCylinder (isNextTriple_factorIio ht) := by
  rw [replacementStep]
  exact dite_eq_left ⟨ht, hF⟩

variable (W) (hwf : WellFounded (W.factorLT IsZero))

/-- The value at `t` of the recursion that builds the cofibrant replacement of `W`
[Pardon2016, §7.4]: a partial flow module on the triples below or equal to `t`, with a map to
`W`, defined by well-founded recursion over `FlowModule.factorLT W IsZero` from
`FlowModule.replacementStep`. -/
noncomputable def replacementStage (t : Triple P) :
    W.PartialOver (insert t (W.factorIio IsZero t)) :=
  hwf.fix (C := fun t ↦ W.PartialOver (insert t (W.factorIio IsZero t)))
    (fun t F ↦ W.replacementStep t fun i ↦ F i.val (mem_factorIio.1 i.property)) t

/-- The unfolding equation of `FlowModule.replacementStage`. -/
theorem replacementStage_eq (t : Triple P) :
    W.replacementStage hwf t = W.replacementStep t fun i ↦ W.replacementStage hwf i.val :=
  hwf.fix_eq _ t

variable {W hwf}

/-- If the values at `t` and `t'` restrict, on the triples below or equal to each triple below or
equal to them, to the values there, and `t` lies in the support, then they agree on the triples
below or equal to both. -/
private theorem restrict_inter_of_forall_restrict {t t' : Triple P}
    (h : ∀ u (hu : u ∈ insert t (W.factorIio IsZero t)),
      (W.replacementStage hwf t).restrict (insert_factorIio_subset hu) = W.replacementStage hwf u)
    (h' : ∀ u (hu : u ∈ insert t' (W.factorIio IsZero t')),
      (W.replacementStage hwf t').restrict (insert_factorIio_subset hu) =
        W.replacementStage hwf u)
    (ht : t ∈ W.support IsZero) :
    (W.replacementStage hwf t).restrict Set.inter_subset_left =
      (W.replacementStage hwf t').restrict Set.inter_subset_right := by
  have hsupp {u : Triple P} (hu : u ∈ insert t (W.factorIio IsZero t)) :
      u ∈ W.support IsZero :=
    insert_factorIio_subset_support ht hu
  have hmod : ((W.replacementStage hwf t).restrict Set.inter_subset_left).module =
      ((W.replacementStage hwf t').restrict Set.inter_subset_right).module := by
    refine PartialFlowModule.ext (funext fun u ↦ funext fun hu ↦ ?_)
      (fun {v v₁ v₂} hp hu h₁ h₂ ↦ ?_) (fun {v v₁ _} hf hu h₁ ↦ ?_)
    · exact (congrArg (fun X : W.PartialOver _ ↦ X.module.obj u (Set.mem_insert u _))
        (h u hu.1)).trans
        (congrArg (fun X : W.PartialOver _ ↦ X.module.obj u (Set.mem_insert u _))
          (h' u hu.2)).symm
    · have m₁ : v₁ ∈ insert v (W.factorIio IsZero v) := Set.mem_insert_of_mem _
        (mem_factorIio.2 (factorLT_of_isProd_left hp (hsupp h₁.1) (hsupp h₂.1)))
      have m₂ : v₂ ∈ insert v (W.factorIio IsZero v) := Set.mem_insert_of_mem _
        (mem_factorIio.2 (factorLT_of_isProd_right hp (hsupp h₁.1) (hsupp h₂.1)))
      exact (congr_arg_heq (fun X : W.PartialOver _ ↦
          X.module.prod hp (Set.mem_insert _ _) m₁ m₂) (h _ hu.1)).trans
        (congr_arg_heq (fun X : W.PartialOver _ ↦
          X.module.prod hp (Set.mem_insert _ _) m₁ m₂) (h' _ hu.2)).symm
    · have m₁ : v₁ ∈ insert v (W.factorIio IsZero v) :=
        Set.mem_insert_of_mem _ (mem_factorIio.2 (factorLT_of_isFace hf (hsupp h₁.1)))
      exact (congr_arg_heq (fun X : W.PartialOver _ ↦
          X.module.face hf (Set.mem_insert _ _) m₁) (h _ hu.1)).trans
        (congr_arg_heq (fun X : W.PartialOver _ ↦
          X.module.face hf (Set.mem_insert _ _) m₁) (h' _ hu.2)).symm
  refine PartialOver.ext hmod ((PartialFlowModule.Hom.heq_iff_app_heq hmod rfl).2 fun u hu ↦ ?_)
  exact (congr_arg_heq (fun X : W.PartialOver _ ↦ X.hom.app u (Set.mem_insert u _))
      (h u hu.1)).trans
    (congr_arg_heq (fun X : W.PartialOver _ ↦ X.hom.app u (Set.mem_insert u _))
      (h' u hu.2)).symm

/-- The value of the recursion at a triple `t` of the support restricts, on the triples below or
equal to a triple `u` below `t`, to the value at `u`. -/
theorem restrict_replacementStage {t : Triple P} (ht : t ∈ W.support IsZero) {u : Triple P}
    (hu : u ∈ insert t (W.factorIio IsZero t)) :
    (W.replacementStage hwf t).restrict (insert_factorIio_subset hu) =
      W.replacementStage hwf u := by
  induction t using hwf.induction generalizing u with
  | _ t IH =>
  rcases hu with rfl | hu
  · rfl
  have hmem (i : W.factorIio IsZero t) : i.val ∈ W.support IsZero :=
    factorIio_subset_support t i.property
  have hF : ∀ i j : W.factorIio IsZero t,
      (W.replacementStage hwf i.val).restrict Set.inter_subset_left =
        (W.replacementStage hwf j.val).restrict Set.inter_subset_right := fun i j ↦
    restrict_inter_of_forall_restrict (fun _ ↦ IH i.val (mem_factorIio.1 i.property) (hmem i))
      (fun _ ↦ IH j.val (mem_factorIio.1 j.property) (hmem j)) (hmem i)
  rw [replacementStage_eq W hwf t, replacementStep_of_mem _ ht hF,
    ← PartialOver.restrict_restrict _ (Set.subset_insert _ _)
      (insert_factorIio_subset_factorIio hu),
    PartialOver.restrict_extendCylinder]
  exact restrict_replacementGlue _ hF ⟨u, hu⟩

/-- The values of the recursion at two triples of the support agree on the triples below both. -/
theorem replacementStage_restrict_inter {t t' : Triple P} (ht : t ∈ W.support IsZero)
    (ht' : t' ∈ W.support IsZero) :
    (W.replacementStage hwf t).restrict Set.inter_subset_left =
      (W.replacementStage hwf t').restrict Set.inter_subset_right :=
  restrict_inter_of_forall_restrict (fun _ ↦ restrict_replacementStage ht)
    (fun _ ↦ restrict_replacementStage ht') ht

variable (W hwf) in
/-- The values of the recursion at the triples below `t`, glued into a partial flow module on
`W.factorIio IsZero t` with a map to `W`. -/
noncomputable def replacementBelow (t : Triple P) : W.PartialOver (W.factorIio IsZero t) :=
  W.replacementGlue t (fun i ↦ W.replacementStage hwf i.val) fun i j ↦
    replacementStage_restrict_inter (factorIio_subset_support t i.property)
      (factorIio_subset_support t j.property)

/-- At a triple `t` of the support, the value of the recursion is the extension across `t`, by the
mapping cylinder, of the gluing `FlowModule.replacementBelow` of the values at the triples
below `t`. -/
theorem replacementStage_eq_extendCylinder {t : Triple P} (ht : t ∈ W.support IsZero) :
    W.replacementStage hwf t =
      (W.replacementBelow hwf t).extendCylinder (isNextTriple_factorIio ht) := by
  rw [replacementStage_eq W hwf t, replacementStep_of_mem _ ht, replacementBelow]

/-- At a triple `t` of the support, the object at `t` of the value of the recursion is the
mapping cylinder of the map `PartialFlowModule.Hom.boundaryMap` of the gluing of the values
below `t`. -/
theorem replacementStage_obj_self {t : Triple P} (ht : t ∈ W.support IsZero) :
    (W.replacementStage hwf t).module.obj t (Set.mem_insert t _) =
      CochainComplex.mappingCylinder ((W.replacementBelow hwf t).hom.boundaryMap
        (isNextTriple_factorIio ht).isFactorConvex IsZero t
        ((isNextTriple_factorIio ht).mem_of_mem_boundaryStrata
          (isNextTriple_factorIio ht).isFactorConvex)) := by
  rw [replacementStage_eq_extendCylinder ht, PartialOver.extendCylinder_module]
  exact (W.replacementBelow hwf t).hom.extendCylinder_obj_self (isNextTriple_factorIio ht)

/-! ### The cofibrant replacement and its map to `W` -/

variable (W hwf) in
/-- The values of the recursion at all the triples of the support of `W`, glued into a partial
flow module on the support with a map to `W`. -/
noncomputable def replacementSupport : W.PartialOver (W.support IsZero) :=
  (PartialOver.glue (fun i : W.support IsZero ↦ W.replacementStage hwf i.val)
      (fun i j ↦ replacementStage_restrict_inter i.property j.property)
      fun _ ↦ isDownClosedIn_insert_factorIio (iUnion_insert_factorIio_support W IsZero).subset
    ).restrict (iUnion_insert_factorIio_support W IsZero).superset

/-- The glued value on the support restricts, on the triples below or equal to a triple `t` of
the support, to the value of the recursion at `t`. -/
theorem restrict_replacementSupport {t : Triple P} (ht : t ∈ W.support IsZero) :
    (W.replacementSupport hwf).restrict (insert_factorIio_subset_support ht) =
      W.replacementStage hwf t := by
  rw [replacementSupport, PartialOver.restrict_restrict]
  exact PartialOver.restrict_glue _ _ _ (⟨t, ht⟩ : W.support IsZero)

variable (W hwf) in
/-- The cofibrant replacement `Q W` of a flow module `W` of cochain complexes of modules
[Pardon2016, §7.4], when the order of factors `FlowModule.factorLT W IsZero` is well-founded: the
values of the recursion `FlowModule.replacementStage` glued on the support of `W`
(`FlowModule.replacementSupport`) and extended by zero. At a triple `t` of the support its object
is the mapping cylinder of the step at `t` (`FlowModule.cofibrantReplacement_obj`), and off the
support it is zero (`FlowModule.isZero_cofibrantReplacement_obj`). -/
noncomputable def cofibrantReplacement : FlowModule P (CochainComplex (ModuleCat.{w} R) ℤ) :=
  (W.replacementSupport hwf).module.extend (W.isFactorConvex_support IsZero)

theorem cofibrantReplacement_def :
    W.cofibrantReplacement hwf =
      (W.replacementSupport hwf).module.extend (W.isFactorConvex_support IsZero) :=
  (rfl)

/-- Off the support of `W`, the object of the cofibrant replacement is zero. -/
theorem isZero_cofibrantReplacement_obj {t : Triple P} (ht : t ∉ W.support IsZero) :
    IsZero ((W.cofibrantReplacement hwf).obj t) := by
  rw [cofibrantReplacement_def, PartialFlowModule.extend_obj]
  exact PartialFlowModule.isZero_objOr_zero _ ht

/-- At a triple `t` of the support of `W`, the object of the cofibrant replacement is the mapping
cylinder of the map `PartialFlowModule.Hom.boundaryMap` of the step at `t`, from the boundary
colimit at `t` of the gluing `FlowModule.replacementBelow` of the values below `t` to
`W.obj t`. -/
theorem cofibrantReplacement_obj {t : Triple P} (ht : t ∈ W.support IsZero) :
    (W.cofibrantReplacement hwf).obj t =
      CochainComplex.mappingCylinder ((W.replacementBelow hwf t).hom.boundaryMap
        (isNextTriple_factorIio ht).isFactorConvex IsZero t
        ((isNextTriple_factorIio ht).mem_of_mem_boundaryStrata
          (isNextTriple_factorIio ht).isFactorConvex)) := by
  rw [cofibrantReplacement_def, PartialFlowModule.extend_obj, PartialFlowModule.objOr_of_mem _ _ ht,
    ← replacementStage_obj_self ht, ← restrict_replacementSupport (hwf := hwf) ht,
    PartialOver.restrict_module, PartialFlowModule.restrict_obj]

variable (W hwf) in
/-- The map `π : Q W ⟶ W` from the cofibrant replacement to `W` [Pardon2016, §7.4]: on the
support, the glued maps of the values of the recursion (`PartialFlowModule.Hom.extendApp`), and
zero off it. At a triple of the support it is the projection of the mapping cylinder onto
`W.obj t` (`FlowModule.cofibrantReplacement.π_app`). -/
noncomputable def cofibrantReplacement.π : W.cofibrantReplacement hwf ⟶ W :=
  (((W.replacementSupport hwf).hom.isHomOn_extendApp
    (W.isFactorConvex_support IsZero)).univ_of_isZero
      (fun _ ht ↦ PartialFlowModule.isZero_objOr_zero _ ht)
      fun _ ht ↦ W.empty_obj_of_notMem_support IsZero ht).hom

/-- At a triple `t` of the support of `W`, the map `π : Q W ⟶ W` is the projection
`CochainComplex.mappingCylinder.π` of the mapping cylinder of the step at `t` onto `W.obj t`,
through the identification `FlowModule.cofibrantReplacement_obj`. -/
theorem cofibrantReplacement.π_app {t : Triple P} (ht : t ∈ W.support IsZero) :
    (cofibrantReplacement.π W hwf).app t =
      eqToHom (cofibrantReplacement_obj (hwf := hwf) ht) ≫ CochainComplex.mappingCylinder.π _ := by
  have h₁ := PartialOver.hom_app_eq_of_eq (restrict_replacementSupport (hwf := hwf) ht)
    (Set.mem_insert t _)
  rw [PartialOver.restrict_hom, PartialFlowModule.Hom.restrict_app] at h₁
  dsimp only [PartialOver.restrict_module, PartialFlowModule.restrict_obj] at h₁
  have h₂ := PartialOver.hom_app_eq_of_eq (replacementStage_eq_extendCylinder (hwf := hwf) ht)
    (Set.mem_insert t _)
  rw [PartialOver.extendCylinder_hom, PartialFlowModule.Hom.extendCylinderHom_app_self,
    PartialFlowModule.Hom.extendCylinderObjSelfIso_def, eqToIso.hom] at h₂
  dsimp only [PartialOver.extendCylinder_module] at h₂
  rw [cofibrantReplacement.π, IsHomOn.hom_app, PartialFlowModule.Hom.extendApp_of_mem ht,
    PartialFlowModule.extendObjIso_def, PartialFlowModule.objOrIso_hom, h₁, h₂]
  -- The objects between the identifications are those of `replacementSupport` read through
  -- `PartialOver.restrict` and of `replacementStage` read through `PartialOver.extendCylinder`,
  -- equal to the next ones only by definition, so the identifications are merged by `erw`.
  erw [eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_trans_assoc]
  -- Both sides are now one identification followed by the projection, the sources being
  -- `(W.cofibrantReplacement hwf).obj t` and its value `objOr 0 t` by `cofibrantReplacement_def`.
  rfl

namespace cofibrantReplacement

/-- At every triple, the map `π : Q W ⟶ W` is a split epimorphism: on the support it is the
projection of a mapping cylinder onto its target, which `CochainComplex.mappingCylinder.ι₁`
splits, and off the support both objects are zero. In particular it is an epimorphism of
complexes, and a split epimorphism in each degree. -/
instance isSplitEpi_π_app (t : Triple P) : IsSplitEpi ((π W hwf).app t) := by
  by_cases ht : t ∈ W.support IsZero
  · rw [π_app ht]
    infer_instance
  · have := (isZero_cofibrantReplacement_obj (hwf := hwf) ht).isIso
      (W.empty_obj_of_notMem_support IsZero ht) ((π W hwf).app t)
    infer_instance

/-- At every triple, the map `π : Q W ⟶ W` is a quasi-isomorphism: on the support it is the
projection of a mapping cylinder onto its target, a homotopy equivalence
(`CochainComplex.mappingCylinder.homotopyEquiv`), and off the support both objects are zero. -/
instance quasiIso_π_app (t : Triple P) : QuasiIso ((π W hwf).app t) := by
  by_cases ht : t ∈ W.support IsZero
  · rw [π_app ht, ← CochainComplex.mappingCylinder.homotopyEquiv_hom]
    infer_instance
  · have := (isZero_cofibrantReplacement_obj (hwf := hwf) ht).isIso
      (W.empty_obj_of_notMem_support IsZero ht) ((π W hwf).app t)
    infer_instance

end cofibrantReplacement

/-- The cofibrant replacement has the same support as `W`. Off the support of `W` its objects are
zero, and at a triple where `W` is not zero it is not zero either, since `π` maps it onto that
of `W` (`FlowModule.cofibrantReplacement.isSplitEpi_π_app`). -/
theorem support_cofibrantReplacement :
    (W.cofibrantReplacement hwf).support IsZero = W.support IsZero := by
  refine (PartialFlowModule.support_extend_subset _ subset_rfl).antisymm
    (W.support_subset IsZero (fun t ht ↦ ?_) (prod_mem_support _ IsZero)
      (face_mem_support _ IsZero))
  exact subset_support _ IsZero fun h ↦ ht (h.of_epi ((cofibrantReplacement.π W hwf).app t))

/-! ### The boundary inclusion of the cofibrant replacement -/

/-- On the triples at or below a triple `t` of the support, the cofibrant replacement is the value
of the recursion at `t`. -/
theorem toPartial_cofibrantReplacement_insert_factorIio {t : Triple P}
    (ht : t ∈ W.support IsZero) :
    (W.cofibrantReplacement hwf).toPartial (insert t (W.factorIio IsZero t)) =
      (W.replacementStage hwf t).module := by
  rw [cofibrantReplacement_def,
    PartialFlowModule.toPartial_extend _ (insert_factorIio_subset_support ht),
    ← restrict_replacementSupport (hwf := hwf) ht, PartialOver.restrict_module]

/-- On the triples below a triple `t` of the support, the cofibrant replacement agrees with the
extension by zero of the gluing `FlowModule.replacementBelow` of the values below `t`. -/
theorem toPartial_cofibrantReplacement_factorIio {t : Triple P} (ht : t ∈ W.support IsZero) :
    (W.cofibrantReplacement hwf).toPartial (W.factorIio IsZero t) =
      ((W.replacementBelow hwf t).module.extend
        (isNextTriple_factorIio ht).isFactorConvex).toPartial (W.factorIio IsZero t) := by
  have h := congrArg (fun M ↦ M.restrict (Set.subset_insert t (W.factorIio IsZero t)))
    (toPartial_cofibrantReplacement_insert_factorIio (hwf := hwf) ht)
  simp only [FlowModule.toPartial_restrict] at h
  rw [h, PartialFlowModule.toPartial_extend _ subset_rfl, PartialFlowModule.restrict_rfl,
    replacementStage_eq_extendCylinder ht, PartialOver.extendCylinder_module,
    PartialFlowModule.Hom.restrict_extendCylinder]

/-- The triples that precede a triple `t` of the support in the order of factors of the cofibrant
replacement lie below `t`. -/
theorem mem_factorIio_of_factorLT_cofibrantReplacement {t x : Triple P}
    (hx : (W.cofibrantReplacement hwf).factorLT IsZero x t) : x ∈ W.factorIio IsZero t :=
  mem_factorIio.2 (factorLT_of_support_subset
    (PartialFlowModule.support_extend_subset _ subset_rfl) hx)

/-- The triples that precede a triple `t` of the support in the order of factors of the extension
by zero of the gluing of the values below `t` lie below `t`. -/
theorem mem_factorIio_of_factorLT_replacementBelow {t x : Triple P} (ht : t ∈ W.support IsZero)
    (hx : ((W.replacementBelow hwf t).module.extend
      (isNextTriple_factorIio ht).isFactorConvex).factorLT IsZero x t) :
    x ∈ W.factorIio IsZero t :=
  mem_factorIio.2 (factorLT_of_support_subset
    (PartialFlowModule.support_extend_subset _ (factorIio_subset_support t)) hx)

/-- At a triple `t` of the support, the boundary colimit of the cofibrant replacement is the
boundary colimit of the extension by zero of the gluing `FlowModule.replacementBelow` of the
values below `t`, the source of the map whose mapping cylinder is the object of the cofibrant
replacement at `t` (`FlowModule.cofibrantReplacement_obj`). The two flow modules agree on the
triples below `t`, which contain the factors of their boundary strata at `t`, and the
isomorphism is `FlowModule.boundaryColimitIsoOfToPartialEq`. -/
noncomputable def cofibrantReplacementBoundaryColimitIso {t : Triple P}
    (ht : t ∈ W.support IsZero) :
    (W.cofibrantReplacement hwf).boundaryColimit IsZero t ≅
      ((W.replacementBelow hwf t).module.extend
        (isNextTriple_factorIio ht).isFactorConvex).boundaryColimit IsZero t :=
  boundaryColimitIsoOfToPartialEq (toPartial_cofibrantReplacement_factorIio ht)
    (fun _ ↦ mem_factorIio_of_factorLT_cofibrantReplacement)
    (fun _ ↦ mem_factorIio_of_factorLT_replacementBelow ht)

theorem cofibrantReplacementBoundaryColimitIso_def {t : Triple P} (ht : t ∈ W.support IsZero) :
    cofibrantReplacementBoundaryColimitIso (hwf := hwf) ht =
      boundaryColimitIsoOfToPartialEq (toPartial_cofibrantReplacement_factorIio ht)
        (fun _ ↦ mem_factorIio_of_factorLT_cofibrantReplacement)
        (fun _ ↦ mem_factorIio_of_factorLT_replacementBelow ht) :=
  (rfl)

/-- On a boundary stratum `s`, the isomorphism `FlowModule.cofibrantReplacementBoundaryColimitIso`
is the identification of the objects along `s` followed by the colimit injection at `s`. -/
@[reassoc (attr := simp)]
theorem ι_cofibrantReplacementBoundaryColimitIso_hom {t : Triple P} (ht : t ∈ W.support IsZero)
    (s : (W.cofibrantReplacement hwf).boundaryStrata IsZero t) :
    colimit.ι ((W.cofibrantReplacement hwf).boundaryDiagram IsZero t) s ≫
        (cofibrantReplacementBoundaryColimitIso ht).hom =
      totalObjFamilyMap (objMapOfToPartialEq (toPartial_cofibrantReplacement_factorIio ht))
          s.val ≫
        colimit.ι (((W.replacementBelow hwf t).module.extend
          (isNextTriple_factorIio ht).isFactorConvex).boundaryDiagram IsZero t)
          ⟨s.val, boundaryStrata_eq_of_toPartial_eq (toPartial_cofibrantReplacement_factorIio ht)
            (fun _ ↦ mem_factorIio_of_factorLT_cofibrantReplacement)
            (fun _ ↦ mem_factorIio_of_factorLT_replacementBelow ht) ▸ s.property⟩ := by
  rw [cofibrantReplacementBoundaryColimitIso_def, ι_boundaryColimitIsoOfToPartialEq_hom]

/-- At a triple `t` of the support, the boundary inclusion of the cofibrant replacement is the
inclusion `CochainComplex.mappingCylinder.ι₀` of the source into the mapping cylinder of the step
at `t` [Pardon2016, §7.4], through the isomorphism of boundary colimits
`FlowModule.cofibrantReplacementBoundaryColimitIso` and the identification
`FlowModule.cofibrantReplacement_obj` of the object at `t`. -/
theorem boundaryInclusion_cofibrantReplacement {t : Triple P} (ht : t ∈ W.support IsZero) :
    (W.cofibrantReplacement hwf).boundaryInclusion IsZero t =
      (cofibrantReplacementBoundaryColimitIso ht).hom ≫ CochainComplex.mappingCylinder.ι₀ _ ≫
        eqToHom (cofibrantReplacement_obj (hwf := hwf) ht).symm := by
  have hX := toPartial_cofibrantReplacement_insert_factorIio (hwf := hwf) ht
  have hE := replacementStage_eq_extendCylinder (hwf := hwf) ht
  have hU : t ∈ insert t (W.factorIio IsZero t) := Set.mem_insert _ _
  refine boundaryColimit.hom_ext_of_prod_face (fun t₁ t₂ hp h₁ h₂ ↦ ?_) (fun t' k hf h' ↦ ?_)
  · have hT₁ := mem_factorIio_of_factorLT_cofibrantReplacement (factorLT_of_isProd_left hp h₁ h₂)
    have hT₂ := mem_factorIio_of_factorLT_cofibrantReplacement (factorLT_of_isProd_right hp h₁ h₂)
    rw [boundaryProd_comp_boundaryInclusion hp h₁ h₂, cofibrantReplacementBoundaryColimitIso_def,
      boundaryProd_comp_boundaryColimitIsoOfToPartialEq_hom_assoc _ _ _ hp h₁ h₂,
      TauCeti.eqToHom_tensorHom_eqToHom, ← Category.assoc (FlowModule.boundaryProd _ _ hp)]
    refine (conj_eqToHom_iff_heq' _ _ _ _).2 ?_
    refine (congr_arg_heq (fun M ↦ M.prod hp hU (Set.mem_insert_of_mem t hT₁)
      (Set.mem_insert_of_mem t hT₂)) hX).trans ?_
    refine (congr_arg_heq (fun X : W.PartialOver _ ↦ X.module.prod hp hU
      (Set.mem_insert_of_mem t hT₁) (Set.mem_insert_of_mem t hT₂)) hE).trans ?_
    rw [PartialOver.extendCylinder_module,
      (W.replacementBelow hwf t).hom.extendCylinder_prod_self (isNextTriple_factorIio ht) hp hT₁
        hT₂,
      PartialFlowModule.Hom.cylinderProd_def]
    simp only [PartialFlowModule.Hom.extendCylinderObjIso_def,
      PartialFlowModule.Hom.extendCylinderObjSelfIso_def, PartialFlowModule.extendObjIso_def,
      PartialFlowModule.objOrIso_inv, eqToIso.hom, eqToIso.inv]
    rw [TauCeti.eqToHom_tensorHom_eqToHom]
    -- The second tensor product of identifications is not rewritten by
    -- `TauCeti.eqToHom_tensorHom_eqToHom`, as its target is read through `extend_obj`.
    have key {X X' Y Y' Z : CochainComplex (ModuleCat.{w} R) ℤ} (h : X = X') (h' : Y = Y')
        (g : X' ⊗ Y' ⟶ Z) : (eqToHom h ⊗ₘ eqToHom h') ≫ g ≍ g := by
      subst h h'
      simp
    exact (eqToHom_comp_heq _ _).trans ((key _ _ _).trans (comp_eqToHom_heq _ _))
  · have hT' := mem_factorIio_of_factorLT_cofibrantReplacement (factorLT_of_isFace hf h')
    rw [boundaryFace_comp_boundaryInclusion hf h', cofibrantReplacementBoundaryColimitIso_def,
      boundaryFace_comp_boundaryColimitIsoOfToPartialEq_hom_assoc _ _ _ hf h',
      ← Category.assoc (FlowModule.boundaryFace _ _ hf)]
    refine (conj_eqToHom_iff_heq' _ _ _ _).2 ?_
    refine (congr_arg_heq (fun M ↦ M.face hf hU (Set.mem_insert_of_mem t hT')) hX).trans ?_
    refine (congr_arg_heq (fun X : W.PartialOver _ ↦ X.module.face hf hU
      (Set.mem_insert_of_mem t hT')) hE).trans ?_
    rw [PartialOver.extendCylinder_module,
      (W.replacementBelow hwf t).hom.extendCylinder_face_self (isNextTriple_factorIio ht) hf hT',
      PartialFlowModule.Hom.cylinderFace_def]
    simp only [PartialFlowModule.Hom.extendCylinderObjIso_def,
      PartialFlowModule.Hom.extendCylinderObjSelfIso_def, PartialFlowModule.extendObjIso_def,
      PartialFlowModule.objOrIso_inv, eqToIso.hom, eqToIso.inv]
    exact (eqToHom_comp_heq _ _).trans ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _))

/-! ### The cofibrant replacement is cofibrant -/

/-- The cofibrant replacement `Q W` is cofibrant when the objects of `W` are projective in each
degree and `W` has finitely many strata at each triple, the hypotheses of [Pardon2016, §7.4].

The proof is by well-founded induction over `FlowModule.factorLT W IsZero`. Off the support, the
object of `Q W` and its boundary colimit are zero. At a triple `t` of the support, the boundary
inclusion of `Q W` is the inclusion `CochainComplex.mappingCylinder.ι₀` of the source into the
mapping cylinder of the step at `t` (`FlowModule.boundaryInclusion_cofibrantReplacement`). Its
source, the boundary colimit, is projective in each degree since `Q W` is cofibrant at the
triples below `t` (`FlowModule.projective_boundaryColimit_X`), so `ι₀` is in each degree a
monomorphism with projective cokernel, and the cylinder is projective in each degree, as
`W.obj t` is. -/
theorem isCofibrant_cofibrantReplacement (hproj : ∀ t n, Projective ((W.obj t).X n))
    (hfin : ∀ t, (W.strata IsZero t).Finite) : (W.cofibrantReplacement hwf).IsCofibrant := by
  have hsupp := support_cofibrantReplacement (hwf := hwf)
  have key (t : Triple P) :
      (∀ n, Projective (((W.cofibrantReplacement hwf).obj t).X n)) ∧
      (∀ n, Mono (((W.cofibrantReplacement hwf).boundaryInclusion IsZero t).f n)) ∧
      ∀ n, Projective
        (cokernel (((W.cofibrantReplacement hwf).boundaryInclusion IsZero t).f n)) := by
    induction t using hwf.induction with
    | _ t ih =>
    by_cases ht : t ∈ W.support IsZero
    · have hB (n : ℤ) :
          Projective (((W.cofibrantReplacement hwf).boundaryColimit IsZero t).X n) :=
        projective_boundaryColimit_X
          ((hfin t).subset (strata_subset_of_support_subset hsupp.le))
          (fun t' h' ↦ (ih t' (factorLT_of_support_subset hsupp.le h')).2.1)
          (fun t' h' ↦ (ih t' (factorLT_of_support_subset hsupp.le h')).2.2) n
      have hK (n : ℤ) : Projective ((((W.replacementBelow hwf t).module.extend
          (isNextTriple_factorIio ht).isFactorConvex).boundaryColimit IsZero t).X n) :=
        Projective.of_iso ((HomologicalComplex.eval _ _ n).mapIso
          (cofibrantReplacementBoundaryColimitIso ht)) (hB n)
      have hK' (n : ℤ) := hK (n + 1)
      have hL (n : ℤ) := hproj t n
      refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_⟩
      · have := hK n
        have := hK' n
        have := hL n
        exact Projective.of_iso
          (eqToIso (congrArg (·.X n) (cofibrantReplacement_obj (hwf := hwf) ht).symm))
          (CochainComplex.mappingCylinder.projective_X _ n)
      · rw [boundaryInclusion_cofibrantReplacement ht, HomologicalComplex.comp_f,
          HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f]
        infer_instance
      · have := hK' n
        have := hL n
        rw [boundaryInclusion_cofibrantReplacement ht, HomologicalComplex.comp_f,
          HomologicalComplex.comp_f, HomologicalComplex.eqToHom_f]
        exact Projective.of_iso (cokernelCompIsIso _ _ ≪≫ cokernelEpiComp _ _).symm
          (CochainComplex.mappingCylinder.projective_cokernel_ι₀_f _ n)
    · have hO (n : ℤ) : IsZero (((W.cofibrantReplacement hwf).obj t).X n) :=
        (HomologicalComplex.eval _ _ n).map_isZero (isZero_cofibrantReplacement_obj ht)
      have hB (n : ℤ) :
          IsZero (((W.cofibrantReplacement hwf).boundaryColimit IsZero t).X n) := by
        refine (HomologicalComplex.eval _ _ n).map_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
        refine boundaryColimit.hom_ext fun s ↦ ?_
        exact absurd s.property (by simp [boundaryStrata_eq_empty_of_notMem (hsupp ▸ ht)])
      exact ⟨fun n ↦ (hO n).projective, fun n ↦ (hB n).mono _,
        fun n ↦ ((hO n).of_epi (cokernel.π _)).projective⟩
  exact
    { projective_obj t := (key t).1
      mono_boundaryInclusion t := (key t).2.1
      projective_cokernel t := (key t).2.2 }

end Recursion

end FlowModule

end SymplecticGeometry

end
