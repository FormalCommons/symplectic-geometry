/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicGeometry.Curves.StableCurve.Tree
public import SymplecticGeometry.Topology.Compactification.OnePoint.ScaledInversion
public import TauCeti.Combinatorics.Graph.Serre.SpanningTree
import Mathlib.Analysis.Complex.Polynomial.Basic
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.Quadruple.Coincidence
import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius

/-!
# Smoothing the nodes of a tree of spheres

The nodes of a tree of spheres `C : TreeCurve L` are smoothed here by plumbing, with one complex
parameter `t f ≠ 0` for each node `f : C.Flag`, and the marks are followed in the coordinates of
every component as the parameters of all nodes tend to `0`.

For each branch `e` of the Serre graph of `C`, `TreeCurve.flagChart C e` is a Möbius
transformation of the component of the source of `e` that sends the flag point of `e` to `0`. The
plumbing map `TreeCurve.plumbing C t e` passes from the coordinate of the target of `e` to that of
its source: in the coordinates normalized by the flag charts of `e` and of its reverse, it is the
scaled inversion `u ↦ t f / u` (`OnePoint.scaledInversion`) for the node `f` of `e`, which glues
the two sides of the node by `u v = t f`. A branch and its reverse have the same node, and the
scaled inversion is an involution, so the plumbing map of the reverse branch is the inverse map
(`TreeCurve.plumbing_rev`).

The tree is a spanning tree of itself (Tau Ceti's `TauCeti.SerreGraph.IsTree.spanningTree`), and
the weight of the path in the tree from `v` to `w`, for the plumbing maps of its branches, is the
transition map `TreeCurve.transition C t v w` from the coordinate of `w` to that of `v`. These
maps compose along the tree (`TreeCurve.transition_mul_transition`, from Tau Ceti's
`TauCeti.SerreGraph.SpanningTree.weight_path_mul_weight_path`), and across one branch the
transition map is its plumbing map (`TreeCurve.transition_src_tgt`, from
`TauCeti.SerreGraph.SpanningTree.weight_path_tgt`).

The coordinate `TreeCurve.plumbingCoord C t v i` of the mark of `i` on the component `v` is the
position of the mark on its own component, carried to `v` by the transition map. The coordinates
on two components differ by a transition map (`TreeCurve.plumbingCoord_eq_transition_smul`), so
for each choice of parameters they are the positions of the marks on one sphere, read in different
coordinates.

As the parameters of all nodes tend to `0` (along the filter
`Filter.pi fun _ ↦ comap Units.val (𝓝 0)`), the coordinate of the mark of `i` on `v` tends to its
projection `TreeCurve.pointToward C v i` onto `v` (`TreeCurve.tendsto_plumbingCoord`). The proof is
an induction on the distance from `v` to the component of the mark. If the path starts with the
branch `e` from `v` to `w`, the coordinate on `w` tends to the projection onto `w`, which is not
the flag point of the reverse of `e` (`TreeCurve.pointToward_eq_flagPoint_iff`); so the plumbing
map of `e` carries it to points tending to the flag point of `e`
(`TreeCurve.tendsto_plumbing_smul`, from `OnePoint.tendsto_scaledInversion_smul`), which is the
projection onto `v` (`TreeCurve.pointToward_eq_flagPoint`).

For `t` near `0`, the coordinates of the marks on a component are pairwise distinct
(`TreeCurve.eventually_injective_plumbingCoord`): on the component of the mark of `i`, the limits
of the coordinates of the marks of `i` and of `j ≠ i` are distinct projections
(`TreeCurve.pointToward_ne_of_isBetween`), and the coordinates on two components differ by a
Möbius transformation. So they form a configuration of distinct points on the sphere. Its cross
ratios do not depend on the component, since Möbius transformations preserve cross ratios. On a
component onto which the first three projections of a quadruple are distinct
(`TreeCurve.exists_pairwise_ne_pointToward`), the cross ratio is continuous at the limit
(`OnePoint.continuousAt_crossRatio_of_pairwise_ne`), so the cross ratios of the configurations
tend to `C.crossRatios` (`TreeCurve.tendsto_crossRatio_plumbingCoord`). A stable tree has at
least three labels (`TreeCurve.three_le_card_of_isStable`), and so its cross ratios lie in the
closure `moduliSet L` of the cross-ratio vectors of configurations
(`TreeCurve.crossRatios_mem_moduliSet`), which defines its point `TreeCurve.toModuli C hC` of
`Moduli L`.

## Main definitions

* `SymplecticGeometry.StableCurve.TreeCurve.plumbing`: the plumbing map of a branch.
* `SymplecticGeometry.StableCurve.TreeCurve.transition`: the transition map between the
  coordinates of two components.
* `SymplecticGeometry.StableCurve.TreeCurve.plumbingCoord`: the coordinate of a mark on a
  component of the smoothed curve.
* `SymplecticGeometry.StableCurve.TreeCurve.toModuli`: the point of the space of stable curves of
  a stable tree of spheres.

## Main results

* `SymplecticGeometry.StableCurve.TreeCurve.plumbingCoord_eq_transition_smul`: the coordinates
  on two components differ by the transition map, a Möbius transformation.
* `SymplecticGeometry.StableCurve.TreeCurve.tendsto_plumbingCoord`: as the parameters of all
  nodes tend to `0`, the coordinates of the marks on a component tend to their projections onto it.
* `SymplecticGeometry.StableCurve.TreeCurve.tendsto_crossRatio_plumbingCoord`: the cross ratios
  of the marks of the smoothed curve tend to the cross ratios of the tree.
* `SymplecticGeometry.StableCurve.TreeCurve.crossRatios_mem_moduliSet`: the cross ratios of a
  stable tree of spheres lie in the space of stable curves.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Appendix D.
-/

public noncomputable section

open Set Filter Topology TauCeti NodalGluing OnePoint
open scoped MatrixGroups

namespace SymplecticGeometry.StableCurve

universe u

namespace TreeCurve

variable {L : Type u} (C : TreeCurve L)

/-! ### Plumbing maps and transition maps -/

/-- A Möbius transformation of the component of the source of the branch `e` that sends the flag
point of `e` to `0`. -/
def flagChart (e : (serreGraph C.data).E) : PGL(2, ℂ) :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL
    (MulAction.exists_smul_eq PSL(2, ℂ) (flagPoint C.data e).2 ((0 : ℂ) : OnePoint ℂ)).choose

/-- The flag chart of a branch sends its flag point to `0`. -/
@[simp]
theorem flagChart_smul_flagPoint (e : (serreGraph C.data).E) :
    C.flagChart e • (flagPoint C.data e).2 = ((0 : ℂ) : OnePoint ℂ) := by
  rw [flagChart, Matrix.ProjectiveSpecialLinearGroup.toPGL_smul]
  exact (MulAction.exists_smul_eq PSL(2, ℂ) _ _).choose_spec

/-- The inverse of the flag chart of a branch sends `0` to its flag point. -/
theorem inv_flagChart_smul_zero (e : (serreGraph C.data).E) :
    (C.flagChart e)⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (flagPoint C.data e).2 :=
  inv_smul_eq_iff.2 (C.flagChart_smul_flagPoint e).symm

/-- **The plumbing map of a branch.** For units `t f`, one for each node `f`, and a branch `e`,
which is a node `e.1` with a side, the Möbius transformation from the coordinate of the target of
`e` to that of its source which, after the flag points of the reverse of `e` and of `e` are moved
to `0` by their flag charts, is the scaled inversion `u ↦ t e.1 / u`. -/
def plumbing (t : C.Flag → ℂˣ) (e : (serreGraph C.data).E) : PGL(2, ℂ) :=
  (C.flagChart e)⁻¹ * scaledInversion (t e.1) * C.flagChart ((serreGraph C.data).rev e)

/-- The definition of the plumbing map. -/
theorem plumbing_def (t : C.Flag → ℂˣ) (e : (serreGraph C.data).E) : C.plumbing t e =
    (C.flagChart e)⁻¹ * scaledInversion (t e.1) * C.flagChart ((serreGraph C.data).rev e) :=
  (rfl)

/-- **The plumbing map near the node.** As the units `t x e.1` of the node of the branch `e` tend
to `0`, if points `z x` of the target of `e` tend to a point `b` other than the flag point of the
reverse of `e`, then their images `C.plumbing (t x) e • z x` tend to the flag point of `e`. -/
theorem tendsto_plumbing_smul {α : Type*} {l : Filter α} {t : α → C.Flag → ℂˣ}
    {z : α → OnePoint ℂ} {b : OnePoint ℂ} (e : (serreGraph C.data).E)
    (ht : Tendsto (fun x ↦ t x e.1) l (comap Units.val (𝓝 0)))
    (hz : Tendsto z l (𝓝 b)) (hb : b ≠ (flagPoint C.data ((serreGraph C.data).rev e)).2) :
    Tendsto (fun x ↦ C.plumbing (t x) e • z x) l (𝓝 (flagPoint C.data e).2) := by
  have hb' : C.flagChart ((serreGraph C.data).rev e) • b ≠ ((0 : ℂ) : OnePoint ℂ) := by
    rw [← C.flagChart_smul_flagPoint ((serreGraph C.data).rev e)]
    exact (MulAction.injective _).ne hb
  have h := (tendsto_scaledInversion_smul ht
    (hz.const_smul (C.flagChart ((serreGraph C.data).rev e))) hb').const_smul (C.flagChart e)⁻¹
  rw [inv_flagChart_smul_zero] at h
  simpa [plumbing_def, mul_smul] using h

/-- The plumbing map of the reverse of a branch is the inverse of its plumbing map. -/
theorem plumbing_rev (t : C.Flag → ℂˣ) (e : (serreGraph C.data).E) :
    C.plumbing t ((serreGraph C.data).rev e) = (C.plumbing t e)⁻¹ := by
  -- A branch and its reverse have the same node.
  have h : ((serreGraph C.data).rev e).1 = e.1 := by
    simpa using congrArg Prod.fst (serreGraph_rev (d := C.data) e)
  simp [plumbing_def, mul_assoc, h]

/-- **The transition map between two components.** For units `t f`, one for each node `f`, and
components `v` and `w`, the weight of the path in the tree from `v` to `w` for the plumbing maps
of its branches: the Möbius transformation from the coordinate of `w` to that of `v`. -/
def transition (t : C.Flag → ℂˣ) (v w : C.V) : PGL(2, ℂ) :=
  (C.isTree.spanningTree.path v w).weight
    fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ C.plumbing t e.val

/-- The definition of the transition map. -/
theorem transition_def (t : C.Flag → ℂˣ) (v w : C.V) : C.transition t v w =
    (C.isTree.spanningTree.path v w).weight
    fun {a b : (serreGraph C.data).V} (e : a ⟶ b) ↦ C.plumbing t e.val :=
  (rfl)

/-- Transition maps compose along the tree. -/
@[simp]
theorem transition_mul_transition (t : C.Flag → ℂˣ) (u v w : C.V) :
    C.transition t u v * C.transition t v w = C.transition t u w :=
  C.isTree.spanningTree.weight_path_mul_weight_path (fun e _ ↦ C.plumbing_rev t e) u v w

/-- The transition map from a component to itself is the identity. -/
@[simp]
theorem transition_self (t : C.Flag → ℂˣ) (v : C.V) : C.transition t v v = 1 :=
  mul_eq_right.1 (C.transition_mul_transition t v v v)

/-- The transition map from `w` to `v` is the inverse of the one from `v` to `w`. -/
@[simp]
theorem inv_transition (t : C.Flag → ℂˣ) (v w : C.V) :
    (C.transition t v w)⁻¹ = C.transition t w v :=
  inv_eq_of_mul_eq_one_right <| by rw [transition_mul_transition, transition_self]

/-- Across one branch, the transition map is the plumbing map of the branch. -/
theorem transition_src_tgt (t : C.Flag → ℂˣ) (e : (serreGraph C.data).E) :
    C.transition t ((serreGraph C.data).src e) ((serreGraph C.data).tgt e) = C.plumbing t e := by
  have h := C.isTree.spanningTree.weight_path_tgt (wt := C.plumbing t)
    ((serreGraph C.data).src e) (e := e) (by simp) (C.plumbing_rev t e)
  have h1 := (C.transition_def t ((serreGraph C.data).src e) ((serreGraph C.data).src e)).symm.trans
    (C.transition_self t _)
  rw [h1, one_mul] at h
  exact (C.transition_def t _ _).trans h

/-! ### The coordinates of the marks -/

/-- **The coordinate of a mark on a component of the smoothed curve.** For units `t f`, one for each
node `f`, a component `v` and a label `i`, the position of the mark of `i` on its own component,
carried to the coordinate of `v` by the transition map. -/
def plumbingCoord (t : C.Flag → ℂˣ) (v : C.V) (i : L) : OnePoint ℂ :=
  C.transition t v (C.marking.point i).1 • (C.marking.point i).2

/-- The definition of the coordinate of a mark. -/
theorem plumbingCoord_def (t : C.Flag → ℂˣ) (v : C.V) (i : L) :
    C.plumbingCoord t v i = C.transition t v (C.marking.point i).1 • (C.marking.point i).2 :=
  (rfl)

/-- **The coordinates on two components differ by a Möbius transformation**, the transition map
between them. -/
theorem plumbingCoord_eq_transition_smul (t : C.Flag → ℂˣ) (v w : C.V) (i : L) :
    C.plumbingCoord t v i = C.transition t v w • C.plumbingCoord t w i := by
  rw [plumbingCoord_def, plumbingCoord_def, smul_smul, transition_mul_transition]

/-- On the component of a mark, the coordinate of the mark is its position. -/
@[simp]
theorem plumbingCoord_fst (t : C.Flag → ℂˣ) (i : L) :
    C.plumbingCoord t (C.marking.point i).1 i = (C.marking.point i).2 := by
  rw [plumbingCoord_def, transition_self, one_smul]

/-- **The coordinates of the marks converge to their projections.** As the units `t f` of all
nodes tend to `0`, the coordinate of the mark of `i` on the component `v` tends to the projection
`C.pointToward v i` of that mark onto `v`. -/
theorem tendsto_plumbingCoord (v : C.V) (i : L) :
    Tendsto (fun t ↦ C.plumbingCoord t v i) (Filter.pi fun _ ↦ comap Units.val (𝓝 0))
      (𝓝 (C.pointToward v i)) := by
  induction hn : (serreGraph C.data).dist v (C.marking.point i).1
    using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  by_cases hv : (C.marking.point i).1 = v
  · subst hv
    simp only [plumbingCoord_fst, pointToward_fst]
    exact tendsto_const_nhds
  obtain ⟨e, hes, he⟩ := exists_crosses_of_fst_ne hv
  -- The path from `v` to the mark starts with `e`; its target is closer to the mark.
  have hdist :
      (serreGraph C.data).dist ((serreGraph C.data).tgt e) (C.marking.point i).1 < n := by
    have h1 := he.isBetween_tgt.dist_add_dist
    have h2 := he.dist_tgt
    have h3 := SerreGraph.dist_self (Γ := serreGraph C.data) v
    rw [hes] at h2
    omega
  have hw := ih _ hdist _ rfl
  -- The projection onto the target of `e` is not the flag point of the reverse of `e`.
  have hne : C.pointToward ((serreGraph C.data).tgt e) i ≠
      (flagPoint C.data ((serreGraph C.data).rev e)).2 := by
    rw [Ne, pointToward_eq_flagPoint_iff (SerreGraph.src_rev (serreGraph C.data) e)]
    exact fun h ↦ he.not_crosses_right (SerreGraph.crosses_rev.1 h)
  have hlim := C.tendsto_plumbing_smul e (tendsto_pi.1 tendsto_id e.1) hw hne
  rw [← pointToward_eq_flagPoint hes he] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [C.plumbingCoord_eq_transition_smul t v ((serreGraph C.data).tgt e), ← hes,
    transition_src_tgt, id_eq]

/-! ### The cross ratios of the smoothed curve -/

/-- **The marks of the smoothed curve are distinct.** For units `t f` near `0`, the coordinates
of the marks of distinct labels on a component are distinct. -/
theorem eventually_injective_plumbingCoord [Finite L] (v : C.V) :
    ∀ᶠ t in Filter.pi fun _ ↦ comap Units.val (𝓝 0),
      Function.Injective (C.plumbingCoord t v) := by
  have h (i j : L) : ∀ᶠ t in Filter.pi fun _ ↦ comap Units.val (𝓝 0),
      i ≠ j → C.plumbingCoord t v i ≠ C.plumbingCoord t v j := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ h ↦ absurd hij h
    -- On the component of the mark of `i`, the limits of the two coordinates are distinct.
    set w := (C.marking.point i).1
    have hne := pointToward_ne_of_isBetween hij
      (SerreGraph.isBetween_left (C.isTree.nonempty_path w (C.marking.point j).1))
    filter_upwards [((C.tendsto_plumbingCoord w i).prodMk_nhds (C.tendsto_plumbingCoord w j))
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hne)] with t ht _
    rw [C.plumbingCoord_eq_transition_smul t v w i, C.plumbingCoord_eq_transition_smul t v w j]
    exact (MulAction.injective _).ne ht
  filter_upwards [eventually_all.2 fun i ↦ eventually_all.2 (h i)] with t ht i j hij
  by_contra hne
  exact ht i j hne hij

/-- **The cross ratios of the smoothed curve converge to those of the tree.** As the units
`t f` of all nodes tend to `0`, the cross ratio of the coordinates on any component of the marks of
a quadruple `q` of distinct labels tends to `C.crossRatios q`. -/
theorem tendsto_crossRatio_plumbingCoord (v : C.V) (q : Fin 4 ↪ L) :
    Tendsto (fun t ↦ crossRatio (C.plumbingCoord t v (q 0)) (C.plumbingCoord t v (q 1))
      (C.plumbingCoord t v (q 2)) (C.plumbingCoord t v (q 3)))
      (Filter.pi fun _ ↦ comap Units.val (𝓝 0))
      (𝓝 (C.crossRatios q)) := by
  -- Compute on a component onto which the first three projections are distinct.
  obtain ⟨w, h01, h02, h12⟩ := C.exists_pairwise_ne_pointToward q
  have hlim : Tendsto (fun t k ↦ C.plumbingCoord t w (q k))
      (Filter.pi fun _ ↦ comap Units.val (𝓝 0))
      (𝓝 fun k ↦ C.pointToward w (q k)) :=
    tendsto_pi_nhds.2 fun k ↦ C.tendsto_plumbingCoord w (q k)
  have hc := continuousAt_crossRatio_of_pairwise_ne
    (p := fun k ↦ C.pointToward w (q k)) h01 h02 h12
  rw [crossRatios_eq_crossRatio h01 h02 h12]
  refine (hc.tendsto.comp hlim).congr fun t ↦ ?_
  simp only [Function.comp_apply, C.plumbingCoord_eq_transition_smul t v w, crossRatio_smul]

/-- **The cross ratios of a stable tree of spheres lie in the space of stable curves.** They are
the limit, as the gluing parameters of all nodes tend to `0`, of the cross ratios of the
configurations of the marks of the smoothed curve. -/
theorem crossRatios_mem_moduliSet [Fintype L] (hC : C.IsStable) : C.crossRatios ∈ moduliSet L := by
  rw [moduliSet_def, mem_ofPred_eq]
  refine ⟨C.three_le_card_of_isStable hC, ?_⟩
  obtain ⟨v⟩ := (inferInstance : Nonempty C.V)
  refine mem_closure_of_tendsto (tendsto_pi_nhds.2 (C.tendsto_crossRatio_plumbingCoord v)) ?_
  filter_upwards [C.eventually_injective_plumbingCoord v] with t ht
  refine ⟨⟨C.plumbingCoord t v, ht⟩, ?_⟩
  ext q
  rw [StableCurve.crossRatios_apply, Function.Embedding.coeFn_mk]

/-- **The point of the space of stable curves of a stable tree of spheres**: its cross
ratios. -/
def toModuli [Fintype L] (hC : C.IsStable) : Moduli L :=
  ⟨C.crossRatios, C.crossRatios_mem_moduliSet hC⟩

/-- The coordinates of the point of a stable tree of spheres are its cross ratios. -/
@[simp]
theorem coe_toModuli [Fintype L] (hC : C.IsStable) :
    (C.toModuli hC : (Fin 4 ↪ L) → OnePoint ℂ) = C.crossRatios :=
  (rfl)

/-- Isomorphic stable trees of spheres give the same point of the space of stable curves. -/
theorem toModuli_eq_of_iso [Fintype L] {C' : TreeCurve L} (e : C.Iso C') (hC : C.IsStable)
    (hC' : C'.IsStable) : C.toModuli hC = C'.toModuli hC' :=
  Subtype.ext (crossRatios_eq_of_iso e)

/-- The point of the space of stable curves of the curve of a configuration is the cross-ratio
vector of the configuration. -/
@[simp]
theorem toModuli_ofConfig [Fintype L] (p : L ↪ OnePoint ℂ) (hC : (ofConfig p).IsStable) :
    (ofConfig p).toModuli hC =
      ⟨StableCurve.crossRatios p,
        StableCurve.crossRatios_mem_moduliSet ((isStable_ofConfig_iff p).1 hC) p⟩ :=
  Subtype.ext (crossRatios_ofConfig p)

end TreeCurve

end SymplecticGeometry.StableCurve

end
