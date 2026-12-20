/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Cofibrant.Replacement
public import SymplecticGeometry.AlgebraicTopology.FlowCategory.Glue

/-!
# The recursion that builds the cofibrant replacement of a flow module

The cofibrant replacement of a flow module `W` of cochain complexes of modules [Pardon2016, §7.4]
is built triple by triple, by well-founded recursion over the order of factors
`FlowModule.factorLT W IsZero`. This file runs that recursion. Since `FlowModule.factorLT` is
transitive (`FlowModule.factorLT_trans`), the triples below `t` are those of
`FlowModule.factorIio W IsZero t`, and the value at a triple `t` of the support is a partial flow
module on `insert t (W.factorIio IsZero t)` with a map to `W`. At `t`, the values at the triples
below `t` are glued (`PartialFlowModule.glue`, `PartialFlowModule.glueHom`) into a partial flow
module on `W.factorIio IsZero t` with a map to `W`, which is then extended across `t` by the
mapping cylinder (`PartialFlowModule.Hom.extendCylinder`,
`PartialFlowModule.Hom.extendCylinderHom`).

The gluing needs the values to agree on the triples below two of them. The recursion does not
carry this agreement: it glues when the values agree, and takes a value of no use otherwise. A
proof by well-founded induction then shows that the value at each triple of the support restricts,
on the triples below it, to the values there (`FlowModule.restrict_replacementStage`), so that
any two values agree (`FlowModule.replacementStage_restrict_inter`), and the first branch is always
taken (`FlowModule.replacementStage_eq_extendCylinder`).

## Main definitions and results

* `FlowModule.factorIio W empty t`: the triples below `t` in the order of factors.
* `FlowModule.isNextTriple_factorIio`: the conditions `FlowModule.IsNextTriple` of one step of the
  replacement hold for `W.factorIio IsZero t` and a triple `t` of the support.
* `FlowModule.PartialOver W S`: a partial flow module on `S` with a map to `W` on `S`, with its
  restriction `FlowModule.PartialOver.restrict` and its extension across a triple
  `FlowModule.PartialOver.extendCylinder`, which restricts back
  (`FlowModule.PartialOver.restrict_extendCylinder`).
* `FlowModule.replacementGlue W t F hF`: the glued value on `W.factorIio IsZero t`, which
  restricts to each `F i` (`FlowModule.restrict_replacementGlue`).
* `FlowModule.replacementStage W hwf t`: the value of the recursion at `t`, defined by
  `WellFounded.fix` from `FlowModule.replacementStep`; `FlowModule.replacementStage_eq` is its
  unfolding equation, and `FlowModule.replacementStage_eq_extendCylinder` its unfolding at a
  triple of the support as the extension across `t` of the glued values below `t`.
* `FlowModule.restrict_replacementStage` and `FlowModule.replacementStage_restrict_inter`: the
  values restrict to one another, and agree on the triples below two of them.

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

variable {C : Type*} [Category C] [MonoidalCategory C] (W : FlowModule P C) (empty : C → Prop)

/-- The triples below `t` in the order of factors `FlowModule.factorLT W empty`. -/
def factorIio (t : Triple P) : Set (Triple P) :=
  {t' | W.factorLT empty t' t}

variable {W empty}

@[simp]
theorem mem_factorIio {t t' : Triple P} : t' ∈ W.factorIio empty t ↔ W.factorLT empty t' t :=
  Iff.rfl

theorem factorIio_subset_support (t : Triple P) : W.factorIio empty t ⊆ W.support empty :=
  fun _ h ↦ mem_support_of_factorLT (mem_factorIio.1 h)

theorem insert_factorIio_subset_support {t : Triple P} (ht : t ∈ W.support empty) :
    insert t (W.factorIio empty t) ⊆ W.support empty :=
  Set.insert_subset ht (factorIio_subset_support t)

theorem insert_factorIio_subset_factorIio {t u : Triple P} (hu : u ∈ W.factorIio empty t) :
    insert u (W.factorIio empty u) ⊆ W.factorIio empty t :=
  Set.insert_subset hu fun _ h ↦ mem_factorIio.2 (factorLT_trans (mem_factorIio.1 h) hu)

theorem insert_factorIio_subset {t u : Triple P} (hu : u ∈ insert t (W.factorIio empty t)) :
    insert u (W.factorIio empty u) ⊆ insert t (W.factorIio empty t) := by
  rcases hu with rfl | hu
  · exact subset_rfl
  · exact (insert_factorIio_subset_factorIio hu).trans (Set.subset_insert _ _)

/-- The triples below `t` are covered by the sets of the triples below or equal to each of them. -/
theorem factorIio_subset_iUnion (t : Triple P) :
    W.factorIio empty t ⊆ ⋃ i : W.factorIio empty t, insert i.val (W.factorIio empty i.val) :=
  fun u hu ↦ Set.mem_iUnion.2 ⟨⟨u, hu⟩, Set.mem_insert u _⟩

theorem iUnion_insert_factorIio_subset_support (t : Triple P) :
    (⋃ i : W.factorIio empty t, insert i.val (W.factorIio empty i.val)) ⊆ W.support empty :=
  Set.iUnion_subset fun i ↦
    insert_factorIio_subset_support (factorIio_subset_support t i.property)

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
    (X.extendCylinder hT).restrict (Set.subset_insert t S) = X := by
  refine PartialOver.ext (X.hom.restrict_extendCylinder hT) ?_
  refine (PartialFlowModule.Hom.heq_iff_app_heq (X.hom.restrict_extendCylinder hT) rfl).2
    fun u hu ↦ ?_
  rw [PartialOver.restrict_hom, PartialFlowModule.Hom.restrict_app,
    PartialOver.extendCylinder_hom, PartialFlowModule.Hom.extendCylinderHom_app_of_mem,
    PartialFlowModule.Hom.extendCylinderObjIso_def, eqToIso.hom]
  exact eqToHom_comp_heq ..

variable (W) in
/-- The values at the triples below `t` glued into a partial flow module on
`W.factorIio IsZero t` with a map to `W`, when they agree on the triples below two of them. -/
noncomputable def replacementGlue (t : Triple P)
    (F : ∀ i : W.factorIio IsZero t, W.PartialOver (insert i.val (W.factorIio IsZero i.val)))
    (hF : ∀ i j, (F i).restrict Set.inter_subset_left = (F j).restrict Set.inter_subset_right) :
    W.PartialOver (W.factorIio IsZero t) :=
  PartialOver.restrict
    { module := PartialFlowModule.glue (fun i j ↦ congrArg PartialOver.module (hF i j))
        fun _ ↦ isDownClosedIn_insert_factorIio (iUnion_insert_factorIio_subset_support t)
      hom := PartialFlowModule.glueHom _ _ (fun i ↦ (F i).hom)
        fun i j ↦ (PartialOver.ext_iff.1 (hF i j)).2 }
    (factorIio_subset_iUnion t)

/-- The glued value restricts to the value at each triple below `t`. -/
theorem restrict_replacementGlue {t : Triple P}
    (F : ∀ i : W.factorIio IsZero t, W.PartialOver (insert i.val (W.factorIio IsZero i.val)))
    (hF : ∀ i j, (F i).restrict Set.inter_subset_left = (F j).restrict Set.inter_subset_right)
    (i : W.factorIio IsZero t) :
    (W.replacementGlue t F hF).restrict (insert_factorIio_subset_factorIio i.property) = F i := by
  unfold replacementGlue
  have hM (i j : W.factorIio IsZero t) :
      (F i).module.restrict Set.inter_subset_left = (F j).module.restrict Set.inter_subset_right :=
    congrArg PartialOver.module (hF i j)
  have hS (i : W.factorIio IsZero t) :=
    isDownClosedIn_insert_factorIio (W := W) (empty := IsZero) (t := i.val)
      (iUnion_insert_factorIio_subset_support t)
  exact PartialOver.ext (PartialFlowModule.restrict_glue hM hS i)
    (PartialFlowModule.restrict_glueHom hM hS _ (fun i j ↦ (PartialOver.ext_iff.1 (hF i j)).2) i)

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
    (fun t F ↦ W.replacementStep t fun i ↦ F i.val i.property) t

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
    restrict_inter_of_forall_restrict (fun _ ↦ IH i.val i.property (hmem i))
      (fun _ ↦ IH j.val j.property (hmem j)) (hmem i)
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

/-- At a triple `t` of the support, the value of the recursion is the extension across `t`, by the
mapping cylinder, of the gluing of the values at the triples below `t`. -/
theorem replacementStage_eq_extendCylinder {t : Triple P} (ht : t ∈ W.support IsZero) :
    W.replacementStage hwf t =
      (W.replacementGlue t (fun i ↦ W.replacementStage hwf i.val) fun i j ↦
          replacementStage_restrict_inter (factorIio_subset_support t i.property)
            (factorIio_subset_support t j.property)).extendCylinder
        (isNextTriple_factorIio ht) := by
  rw [replacementStage_eq W hwf t, replacementStep_of_mem _ ht]

end Recursion

end FlowModule

end SymplecticGeometry

end
