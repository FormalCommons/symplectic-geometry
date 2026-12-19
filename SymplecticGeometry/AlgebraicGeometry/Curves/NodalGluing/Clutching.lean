/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.Clutching
public import TauCeti.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
public import TauCeti.Combinatorics.Graph.Serre.Between
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.Connected
import SymplecticGeometry.AlgebraicGeometry.Curves.NodalGluing.SerreGraph
import SymplecticGeometry.Combinatorics.Graph.Serre.Tree
import TauCeti.AlgebraicGeometry.Curves.NodalGluing.ComponentCount
import TauCeti.Combinatorics.Graph.Serre.Card
import TauCeti.Combinatorics.Graph.Serre.Reduction

/-!
# The Serre graph of an external clutching

Tau Ceti's external clutching `TauCeti.NodalGluing.FlagPairData.clutch d₁ d₂ m₁ m₂` glues the mark
`none` of `d₁` to the mark `none` of `d₂`. Its Serre graph has the components of both curves, the
branches of both curves, and the two branches `(none, false)` and `(none, true)` of the new node,
from the component of the first glued mark to that of the second and back. The Serre graphs of the
two curves map into it (`TauCeti.NodalGluing.serreGraphInlClutch`,
`TauCeti.NodalGluing.serreGraphInrClutch`).

When the Serre graphs of the two curves are trees, so is the Serre graph of the clutching
(`TauCeti.NodalGluing.isTree_serreGraph_clutch`): it is connected, since the glued curve is
(Tau Ceti's `TauCeti.NodalGluing.connectedSpace_gluedCurve_clutch`), and it has one node more
than the two curves together, so one edge fewer than components
(`TauCeti.SerreGraph.Connected.isTree_of_card_geomEdge_add_one`).

The paths in the clutching are then read off from those of the two curves: between two
components of the first curve, the path in the clutching is the image of the path in the first
curve, and from a component `u` of the first curve to a component `w` of the second, it is the
image of the path from `u` to the first glued mark, then the new node, then the image of the path
from the second glued mark to `w`. So the branches crossed in the clutching are those crossed in
the two curves (`TauCeti.NodalGluing.crosses_serreGraph_clutch_inl_inl_iff`,
`TauCeti.NodalGluing.crosses_serreGraph_clutch_inl_inr_iff` and their mirror images).

## Main definitions

* `TauCeti.NodalGluing.serreGraphInlClutch`, `TauCeti.NodalGluing.serreGraphInrClutch`: the maps
  of the Serre graphs of the two curves into that of their external clutching.

## Main results

* `TauCeti.NodalGluing.isTree_serreGraph_clutch`: the external clutching of two trees of
  components is a tree.
* `TauCeti.NodalGluing.crosses_serreGraph_clutch_inl_inl_iff`,
  `TauCeti.NodalGluing.crosses_serreGraph_clutch_inr_inr_iff`: between components of one curve,
  the clutching crosses the branches that the curve crosses.
* `TauCeti.NodalGluing.crosses_serreGraph_clutch_inl_inr_iff`,
  `TauCeti.NodalGluing.crosses_serreGraph_clutch_inr_inl_iff`: between components of the two
  curves, the clutching crosses the branches towards the glued mark, the new node, and the branches
  from the other glued mark.

## References

* F. F. Knudsen, *The projectivity of the moduli space of stable curves II*, Math. Scand. 52
  (1983), 161–199, for the clutching morphisms.
-/

public section

open Set

namespace TauCeti.NodalGluing

variable {ι₁ ι₂ Flag₁ Flag₂ L₁ L₂ : Type*} {X : ι₁ ⊕ ι₂ → Type*}
  {d₁ : FlagPairData ι₁ Flag₁ fun i ↦ X (.inl i)} {d₂ : FlagPairData ι₂ Flag₂ fun i ↦ X (.inr i)}
  (m₁ : Marking d₁ (Option L₁)) (m₂ : Marking d₂ (Option L₂))

/-! ### The new node and the two curves in the Serre graph -/

/-- The first point of the new node of an external clutching is the mark `none` of the first
curve. -/
theorem flagPoint_clutch_none_false :
    flagPoint (d₁.clutch d₂ m₁ m₂) (none, false) =
      Sigma.map Sum.inl (fun _ ↦ id) (m₁.point none) := by
  rw [flagPoint_false, fstPoint_selfClutch_none, Marking.point_sumClutch_inr_zero]

/-- The second point of the new node of an external clutching is the mark `none` of the second
curve. -/
theorem flagPoint_clutch_none_true :
    flagPoint (d₁.clutch d₂ m₁ m₂) (none, true) =
      Sigma.map Sum.inr (fun _ ↦ id) (m₂.point none) := by
  rw [flagPoint_true, sndPoint_selfClutch_none, Marking.point_sumClutch_inr_one]

/-- A branch of the first curve starts, in the Serre graph of an external clutching, on the image
of its component. -/
theorem serreGraph_src_clutch_some_inl (p : Flag₁ × Bool) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).src (some (.inl p.1), p.2) =
      .inl ((serreGraph d₁).src p) := by
  rw [serreGraph_src, flagPoint_clutch_some_inl]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

/-- A branch of the second curve starts, in the Serre graph of an external clutching, on the image
of its component. -/
theorem serreGraph_src_clutch_some_inr (p : Flag₂ × Bool) :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).src (some (.inr p.1), p.2) =
      .inr ((serreGraph d₂).src p) := by
  rw [serreGraph_src, flagPoint_clutch_some_inr]
  -- The two sides agree once `Sigma.map` is unfolded.
  rfl

variable (d₂) in
/-- **The first curve in the Serre graph of an external clutching**: its component `i` is the
component `.inl i`, and its branch `(f, b)` is the branch `(some (.inl f), b)`. -/
def serreGraphInlClutch : (serreGraph d₁).Hom (serreGraph (d₁.clutch d₂ m₁ m₂)) where
  mapV := Sum.inl
  mapE p := (some (.inl p.1), p.2)
  map_src := serreGraph_src_clutch_some_inl m₁ m₂
  map_rev _ := rfl

variable (d₁) in
/-- **The second curve in the Serre graph of an external clutching**: its component `i` is the
component `.inr i`, and its branch `(f, b)` is the branch `(some (.inr f), b)`. -/
def serreGraphInrClutch : (serreGraph d₂).Hom (serreGraph (d₁.clutch d₂ m₁ m₂)) where
  mapV := Sum.inr
  mapE p := (some (.inr p.1), p.2)
  map_src := serreGraph_src_clutch_some_inr m₁ m₂
  map_rev _ := rfl

/-- The component `i` of the first curve is the component `.inl i`. -/
@[simp]
theorem serreGraphInlClutch_mapV (i : ι₁) : (serreGraphInlClutch d₂ m₁ m₂).mapV i = .inl i :=
  (rfl)

/-- The branch `(f, b)` of the first curve is the branch `(some (.inl f), b)`. -/
@[simp]
theorem serreGraphInlClutch_mapE (p : Flag₁ × Bool) :
    (serreGraphInlClutch d₂ m₁ m₂).mapE p = (some (.inl p.1), p.2) :=
  (rfl)

/-- The component `i` of the second curve is the component `.inr i`. -/
@[simp]
theorem serreGraphInrClutch_mapV (i : ι₂) : (serreGraphInrClutch d₁ m₁ m₂).mapV i = .inr i :=
  (rfl)

/-- The branch `(f, b)` of the second curve is the branch `(some (.inr f), b)`. -/
@[simp]
theorem serreGraphInrClutch_mapE (p : Flag₂ × Bool) :
    (serreGraphInrClutch d₁ m₁ m₂).mapE p = (some (.inr p.1), p.2) :=
  (rfl)

/-- The map of the Serre graph of the first curve is injective on branches. -/
theorem serreGraphInlClutch_mapE_injective :
    Function.Injective (serreGraphInlClutch d₂ m₁ m₂).mapE := fun (f, b) (f', b') h ↦ by
  cases h
  rfl

/-- The map of the Serre graph of the second curve is injective on branches. -/
theorem serreGraphInrClutch_mapE_injective :
    Function.Injective (serreGraphInrClutch d₁ m₁ m₂).mapE := fun (f, b) (f', b') h ↦ by
  cases h
  rfl

/-! ### The tree of an external clutching -/

/-- **The external clutching of two trees of components is a tree.** If the Serre graphs of `d₁`
and `d₂` are trees with finitely many components, and every normalization component is nonempty
and preconnected, then the Serre graph of the external clutching is a tree. -/
theorem isTree_serreGraph_clutch [∀ i, TopologicalSpace (X i)] [∀ i, PreconnectedSpace (X i)]
    [∀ i, Nonempty (X i)] [Finite ι₁] [Finite ι₂] (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) : (serreGraph (d₁.clutch d₂ m₁ m₂)).IsTree := by
  have := connectedSpace_gluedCurve_of_connected h₁.connected
  have := connectedSpace_gluedCurve_of_connected h₂.connected
  have : Finite (Flag₁ × Bool) := h₁.isAcyclic.finite_E
  have : Finite (Flag₂ × Bool) := h₂.isAcyclic.finite_E
  have : Finite Flag₁ := Finite.of_injective (fun f ↦ (f, false)) fun _ _ h ↦ congrArg Prod.fst h
  have : Finite Flag₂ := Finite.of_injective (fun f ↦ (f, false)) fun _ _ h ↦ congrArg Prod.fst h
  have : Finite (serreGraph (d₁.clutch d₂ m₁ m₂)).E :=
    inferInstanceAs (Finite (Option (Flag₁ ⊕ Flag₂) × Bool))
  refine connected_serreGraph_of_connectedSpace.isTree_of_card_geomEdge_add_one ?_
  have hE := (serreGraph (d₁.clutch d₂ m₁ m₂)).card_E_eq_two_mul_card_geomEdge
  have hV : Nat.card (serreGraph (d₁.clutch d₂ m₁ m₂)).V = Nat.card (ι₁ ⊕ ι₂) := rfl
  have hE' : Nat.card (serreGraph (d₁.clutch d₂ m₁ m₂)).E =
      Nat.card (Option (Flag₁ ⊕ Flag₂) × Bool) := rfl
  have c₁ := natCard_add_one_of_isTree h₁
  have c₂ := natCard_add_one_of_isTree h₂
  have := Fintype.ofFinite ι₁
  have := Fintype.ofFinite ι₂
  have := Fintype.ofFinite Flag₁
  have := Fintype.ofFinite Flag₂
  simp only [hE', hV, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_option,
    Fintype.card_sum, Fintype.card_bool] at hE c₁ c₂ ⊢
  omega

/-! ### Paths and crossings in an external clutching -/

section Crosses

variable {m₁ m₂}

/-- Between components of the first curve, the clutching crosses the image of a branch exactly
when the first curve crosses it. -/
theorem crosses_serreGraph_clutch_inl_inl_iff (h₁ : (serreGraph d₁).IsTree)
    (h : (serreGraph (d₁.clutch d₂ m₁ m₂)).IsAcyclic) {u w : ι₁} {e : Flag₁ × Bool} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inl u) (.inl w) (some (.inl e.1), e.2) ↔
      (serreGraph d₁).Crosses u w e := by
  obtain ⟨p⟩ := h₁.nonempty_path u w
  have hp := SerreGraph.Path.isReduced_reduce _ p
  have hq := (serreGraphInlClutch d₂ m₁ m₂).isReduced_mapPath
    (fun _ _ _ h ↦ serreGraphInlClutch_mapE_injective m₁ m₂ h) _ hp
  refine (h.crosses_iff_mem_darts hq).trans
    (Iff.trans ?_ (h₁.isAcyclic.crosses_iff_mem_darts hp).symm)
  rw [SerreGraph.Hom.darts_mapPath (p := SerreGraph.Path.reduce _ p)]
  exact List.mem_map_of_injective (serreGraphInlClutch_mapE_injective m₁ m₂)

/-- Between components of the second curve, the clutching crosses the image of a branch exactly
when the second curve crosses it. -/
theorem crosses_serreGraph_clutch_inr_inr_iff (h₂ : (serreGraph d₂).IsTree)
    (h : (serreGraph (d₁.clutch d₂ m₁ m₂)).IsAcyclic) {u w : ι₂} {e : Flag₂ × Bool} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inr u) (.inr w) (some (.inr e.1), e.2) ↔
      (serreGraph d₂).Crosses u w e := by
  obtain ⟨p⟩ := h₂.nonempty_path u w
  have hp := SerreGraph.Path.isReduced_reduce _ p
  have hq := (serreGraphInrClutch d₁ m₁ m₂).isReduced_mapPath
    (fun _ _ _ h ↦ serreGraphInrClutch_mapE_injective m₁ m₂ h) _ hp
  refine (h.crosses_iff_mem_darts hq).trans
    (Iff.trans ?_ (h₂.isAcyclic.crosses_iff_mem_darts hp).symm)
  rw [SerreGraph.Hom.darts_mapPath (p := SerreGraph.Path.reduce _ p)]
  exact List.mem_map_of_injective (serreGraphInrClutch_mapE_injective m₁ m₂)

/-- A list of darts of the clutching made of images of branches of the first curve, the new
branch `n`, and images of branches of the second curve, has no dart followed by its reverse if
neither image list has one. -/
private theorem isChain_append_append {l₁ l₂ : List (Option (Flag₁ ⊕ Flag₂) × Bool)}
    {n : Option (Flag₁ ⊕ Flag₂) × Bool} (hn : n.1 = none)
    (hl₁ : ∀ e ∈ l₁, e.1 ≠ none) (hl₂ : ∀ e ∈ l₂, e.1 ≠ none)
    (c₁ : l₁.IsChain fun e f ↦ f ≠ (e.1, !e.2)) (c₂ : l₂.IsChain fun e f ↦ f ≠ (e.1, !e.2)) :
    (l₁ ++ [n] ++ l₂).IsChain fun e f ↦ f ≠ (e.1, !e.2) := by
  rw [List.isChain_append, List.isChain_append]
  refine ⟨⟨c₁, List.isChain_singleton _, fun e he f hf ↦ ?_⟩, c₂, fun e he f hf ↦ ?_⟩
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hf
    subst hf
    exact fun h ↦ hl₁ e (List.mem_of_getLast? he) (by rw [← hn, h])
  · simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or,
      Option.mem_def, Option.some.injEq] at he
    subst he
    exact fun h ↦ hl₂ f (List.mem_of_head? hf) (by rw [h, hn])


/-- A path in the clutching made of the image of a path of the first curve, a dart `n` of the new
node and the image of a path of the second curve crosses the images of the darts crossed by the
two paths, and `n`. The vertices are taken in the Serre graphs, so that the paths are seen to be
paths there. -/
private theorem crosses_serreGraph_clutch_iff_of_hom (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) (h : (serreGraph (d₁.clutch d₂ m₁ m₂)).IsAcyclic)
    {u a₁ : (serreGraph d₁).V} {a₂ w : (serreGraph d₂).V}
    (n : Quiver.Hom (V := (serreGraph (d₁.clutch d₂ m₁ m₂)).V)
      ((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.obj a₁)
      ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.obj a₂))
    (hn : n.val.1 = none) {e : (serreGraph (d₁.clutch d₂ m₁ m₂)).E} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses ((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.obj u)
        ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.obj w) e ↔
      (∃ e₁, (serreGraph d₁).Crosses u a₁ e₁ ∧ (serreGraphInlClutch d₂ m₁ m₂).mapE e₁ = e) ∨
        e = n.val ∨
        ∃ e₂, (serreGraph d₂).Crosses a₂ w e₂ ∧ (serreGraphInrClutch d₁ m₁ m₂).mapE e₂ = e := by
  obtain ⟨p₁⟩ := h₁.nonempty_path u a₁
  obtain ⟨p₂⟩ := h₂.nonempty_path a₂ w
  have hp₁ := SerreGraph.Path.isReduced_reduce _ p₁
  have hp₂ := SerreGraph.Path.isReduced_reduce _ p₂
  have c₁ := (SerreGraph.Path.isReduced_iff_isChain _ _).1
    ((serreGraphInlClutch d₂ m₁ m₂).isReduced_mapPath
      (fun _ _ _ h ↦ serreGraphInlClutch_mapE_injective m₁ m₂ h) _ hp₁)
  have c₂ := (SerreGraph.Path.isReduced_iff_isChain _ _).1
    ((serreGraphInrClutch d₁ m₁ m₂).isReduced_mapPath
      (fun _ _ _ h ↦ serreGraphInrClutch_mapE_injective m₁ m₂ h) _ hp₂)
  rw [SerreGraph.Hom.darts_mapPath] at c₁ c₂
  have hq : SerreGraph.Path.IsReduced _ ((((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.mapPath
      (SerreGraph.Path.reduce _ p₁)).cons n).comp
      ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.mapPath (SerreGraph.Path.reduce _ p₂))) := by
    rw [SerreGraph.Path.isReduced_iff_isChain, SerreGraph.Path.darts_comp,
      SerreGraph.Path.darts_cons, SerreGraph.Hom.darts_mapPath,
      SerreGraph.Hom.darts_mapPath]
    exact isChain_append_append hn
      (fun _ he ↦ by obtain ⟨a, -, rfl⟩ := List.mem_map.1 he; exact Option.some_ne_none _)
      (fun _ he ↦ by obtain ⟨a, -, rfl⟩ := List.mem_map.1 he; exact Option.some_ne_none _) c₁ c₂
  rw [h.crosses_iff_mem_darts hq, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons,
    SerreGraph.Hom.darts_mapPath, SerreGraph.Hom.darts_mapPath]
  simp only [List.mem_append, List.mem_singleton, List.mem_map,
    ← h₁.isAcyclic.crosses_iff_mem_darts hp₁, ← h₂.isAcyclic.crosses_iff_mem_darts hp₂, or_assoc]

/-- The first branch of the new node, from the first glued mark to the second. -/
private def newDart :
    Quiver.Hom (V := (serreGraph (d₁.clutch d₂ m₁ m₂)).V)
      ((serreGraphInlClutch d₂ m₁ m₂).toPrefunctor.obj (m₁.point none).1)
      ((serreGraphInrClutch d₁ m₁ m₂).toPrefunctor.obj (m₂.point none).1) :=
  ⟨(none, false), by rw [serreGraph_src, flagPoint_clutch_none_false]; rfl,
    by rw [serreGraph_tgt, Bool.not_false, flagPoint_clutch_none_true]; rfl⟩

/-- From a component `u` of the first curve to a component `w` of the second, the clutching
crosses the image of a branch of the first curve exactly when the first curve crosses it from `u`
to the first glued mark. -/
theorem crosses_serreGraph_clutch_inl_inr_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) (h : (serreGraph (d₁.clutch d₂ m₁ m₂)).IsAcyclic) {u : ι₁}
    {w : ι₂} {e : Flag₁ × Bool} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inl u) (.inr w) (some (.inl e.1), e.2) ↔
      (serreGraph d₁).Crosses u (m₁.point none).1 e := by
  refine (crosses_serreGraph_clutch_iff_of_hom h₁ h₂ h (u := u) (w := w) newDart rfl).trans
    ⟨?_, fun he ↦ .inl ⟨e, he, rfl⟩⟩
  rintro (⟨e₁, he₁, hee⟩ | hn | ⟨e₂, -, hee⟩)
  · exact serreGraphInlClutch_mapE_injective m₁ m₂ hee ▸ he₁
  · exact absurd (congrArg Prod.fst hn) (Option.some_ne_none _)
  · cases hee

/-- From a component of the first curve to a component of the second, the clutching crosses the
new node from the first glued mark to the second. -/
theorem crosses_serreGraph_clutch_inl_inr_none (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) (h : (serreGraph (d₁.clutch d₂ m₁ m₂)).IsAcyclic) (u : ι₁)
    (w : ι₂) : (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inl u) (.inr w) (none, false) :=
  (crosses_serreGraph_clutch_iff_of_hom h₁ h₂ h (u := u) (w := w) newDart rfl).2 (.inr (.inl rfl))

/-- From a component `u` of the second curve to a component `w` of the first, the clutching
crosses the image of a branch of the second curve exactly when the second curve crosses it from
`u` to the second glued mark. -/
theorem crosses_serreGraph_clutch_inr_inl_iff (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) (h : (serreGraph (d₁.clutch d₂ m₁ m₂)).IsAcyclic) {u : ι₂}
    {w : ι₁} {e : Flag₂ × Bool} :
    (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inr u) (.inl w) (some (.inr e.1), e.2) ↔
      (serreGraph d₂).Crosses u (m₂.point none).1 e := by
  refine SerreGraph.crosses_rev.symm.trans <|
    (crosses_serreGraph_clutch_iff_of_hom h₁ h₂ h (u := w) (w := u) newDart rfl).trans
    ⟨?_, fun he ↦ .inr (.inr ⟨(e.1, !e.2), SerreGraph.crosses_rev.2 he, rfl⟩)⟩
  rintro (⟨e₁, -, hee⟩ | hn | ⟨e₂, he₂, hee⟩)
  · cases hee
  · exact absurd (congrArg Prod.fst hn) (Option.some_ne_none _)
  · obtain rfl : e₂ = (e.1, !e.2) :=
      serreGraphInrClutch_mapE_injective m₁ m₂ (a₂ := (e.1, !e.2)) hee
    exact SerreGraph.crosses_rev.1 he₂

/-- From a component of the second curve to a component of the first, the clutching crosses the
new node from the second glued mark to the first. -/
theorem crosses_serreGraph_clutch_inr_inl_none (h₁ : (serreGraph d₁).IsTree)
    (h₂ : (serreGraph d₂).IsTree) (h : (serreGraph (d₁.clutch d₂ m₁ m₂)).IsAcyclic) (u : ι₂)
    (w : ι₁) : (serreGraph (d₁.clutch d₂ m₁ m₂)).Crosses (.inr u) (.inl w) (none, true) :=
  SerreGraph.crosses_rev.2 (crosses_serreGraph_clutch_inl_inr_none h₁ h₂ h w u)

end Crosses

end TauCeti.NodalGluing

end
