/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.AlmostComplexStructure
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.ConstRescaledLevels
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Merge
import SymplecticGeometry.Analysis.Asymptotics.InvSub
import SymplecticGeometry.Combinatorics.ParentForest
import SymplecticGeometry.Geometry.Manifold.Instances.OnePoint.InvChart
import SymplecticGeometry.Order.Filter.Frequently
import TauCeti.Logic.Function.Extend

/-!
# One sphere component's limit, merged with the trees of all its children

`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children` merges a tree of the
limit `L` of a sphere component `a ν` with the trees `S k` of all its children, when the points of
the children on `a ν`, read through `g ν`, eventually lie in the open unit disc of the affine
chart. This file states that merge step in the form in which it is applied again at the parent of
`a ν`: along a subsequence of a given subsequence, with readings of the levels of the tree of `L`
that are those of `L` itself, and with a stable tree unless every sphere is constant.

The tree `R` of `Merge.lean` is stable unless it is a single level whose sphere `L.w₀` is
constant: a root whose sphere is constant with fewer than two children is erased there already
(`SymplecticGeometry.Floer.BubbleLevelTree.exists_root_contraction`). In the remaining case every
sphere of the tree of `L` and of the trees of the children is constant, since their non-constant
spheres are those of `R`; this is stated as an identification of their non-constant spheres with
those of the empty family (`SymplecticGeometry.Floer.hasSameSpheres_of_forall_const`). Otherwise
the root sphere of `R` takes the value `L.w₀ ∞` at `∞`, and `R` is the tree of the data
`Trajectory.SphereBubbleTreeLimit.AllChildrenMerge`. Its non-constant spheres are those of the
tree of `L` and of the trees of all the children, with their maps
(`SymplecticGeometry.Floer.HasSameSpheres`), which gives the sums of functions that vanish on
constant maps (`SymplecticGeometry.Floer.HasSameSpheres.hasSphereSum_sumElim_sigma`). The energy is
one (`SmoothTwoForm.energy_const`), and its sum over the tree of spheres of `L` is
`L.totalEnergy`, the energy of `L.w₀` plus the masses of the bubbling points of `L`
(`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy`). The levels of the tree of `L`, but
perhaps its root when `L.w₀` is constant, and the trees of the children sit in `R` with their
spheres, and every other level of `R` is a constant level of a tree of rescaled differences whose
points are read at one level of the tree of `L`
(`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevel`): these constant levels are the
ghost spheres of the proof of Theorem 5.3.1 of [McDuffSalamon2012]. They have one choice of
witnesses (`SymplecticGeometry.Floer.BubbleLevelTree.IsConstRescaledLevelsAcross`), the one that
`SymplecticGeometry.Floer.BubbleLevelTree.LevelSources.isConstRescaledLevelsAcross_iUnion_range_ιP`
gives for the account of the merged tree, with its points read along `Ψ`.

The merge step takes a strictly increasing `Ψ` and chooses its subsequence inside it. It is
proved by applying `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_children` to
the sequences read along `Ψ`
(`SphereBubbleTreeLimit.compStrictMono`,
`SphereBubbleTreeLimit.IsBubbleLevelTreeOf.compStrictMono`), with the trees of `L` at its
bubbling points read along `Ψ` (`SphereBubbleTreeLimit.IsTreeAt.compStrictMono`). Its readings
at the levels of these trees are those of `L` at the steps of `Ψ`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono`), and they are extended to
every step (`Function.extend`, `Function.extend_mem`) by readings and centres for `L`
itself, which `SymplecticGeometry.Floer.BubbleLevelTree.exists_readingsAndCentres` gives for the
trees of `L` at its bubbling points, since these map jointly injectively into `T` and miss its
root (`Trajectory.SphereBubbleTreeLimit.injective_sumElim_sigma`,
`SymplecticGeometry.Floer.BubbleLevelTree.root_notMem_range_sumElim_sigma`).

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsMergedLevelPoint`: the points of the trees of
  rescaled differences of the merged tree of one component, by source: a level of the tree of its
  limit.
* `SymplecticGeometry.Floer.BubbleLevelTree.mergedLevelPoint`: the point of the Riemann sphere
  that a level of the tree of the limit, with centres, scales and a point of the plane, names
  through its readings; `Trajectory.SphereComponentLimits.ghostLevelPoint` carries it to the
  component.
* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings`: readings and centres of the levels of a tree
  of a limit, given by its trees at the bubbling points, as the merge step gives them.
* `Trajectory.SphereBubbleTreeLimit.AllChildrenMerge`: a stable tree of spheres merging the tree
  of a limit with the trees of all the children, with the readings and centres of the levels of
  the limit's tree, and where each of its levels comes from: the first alternative of the merge
  step.

## Main results

* `Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`: when the
  points of the children stay in the unit disc, along a subsequence `Ψ ∘ φ` of a given
  subsequence `Ψ`, where `φ` depends on a given tree of spheres of `L`, either a stable tree of
  smooth, pseudoholomorphic, attached spheres whose root sphere is `L.w₀`, or has the value
  `L.w₀ ∞` at `∞` when `L.w₀` is constant, whose non-constant spheres are those of the tree of
  `L` and of the trees of all the children, in which the trees of all the children are full
  subtrees, and each level of which is a level of the tree of `L`, a level of the tree of a
  child, or a constant level of a tree of rescaled differences whose points are all read at one
  level of the tree of `L`; or every sphere of these trees is constant. The readings of the
  points and the trees at the bubbling points in this account are those of `L` itself, so that
  merge steps at several components can refine one subsequence in turn.
* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings.compStrictMono`: readings and centres of the
  levels of a tree of `L`, read along a subsequence, are readings and centres for `L` read along
  it.
* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings.eventually_surjective`: for a tree of spheres
  of `L` (`IsBubbleLevelTreeOf`), the readings at each of its levels are eventually onto the
  plane on the points of `ℂ`; so the point that a level names
  (`IsLevelReadings.eventually_mergedLevelPoint`) is eventually a point of `ℂ` with the required
  reading.
* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings.tendsto_of_isBoundedUnder`: for such a tree
  of a limit that does not bubble at `∞`, points of `ℂ` whose readings at a child `c₁` of a
  level `c` stay bounded have readings at `c` that tend to the point `T.w c₁` at which `c₁` is
  found; `IsLevelReadings.tendsto_norm_atTop` gives the contrapositive form, readings at `c₁`
  whose norms tend to infinity when the readings at `c` tend elsewhere, and
  `IsLevelReadings.isBoundedUnder_and_tendsto_of_isAncestor` the iterate from a level below
  `c₁` at which the readings converge.
* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings.tendsto_center`: for such a tree, the centres
  of each level other than the root tend to the point at which that level is found.
* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings.exists_tendsto_norm_atTop_iff`: for such a
  tree and a child `c₁` of `c`, there are eventually positive scales `δ` such that points whose
  readings at `c` tend to the place of `c₁` have readings at `c₁` that tend to infinity exactly
  when their distances at `c` to the centres of `c₁`, divided by `δ`, do; at the root of a tree of
  the chart at `∞` this uses `Asymptotics.isTheta_inv_sub_sub_inv`.
* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings.eventually_ne_of_tendsto`: points of `ℂ` whose
  readings at two distinct levels converge are eventually distinct, unless one of them sits in the
  neck toward a child above the other level without its readings there tending to infinity.
* `Trajectory.SphereBubbleTreeLimit.IsLevelReadings.tendsto_norm_atTop_of_isRescalingTree`: in
  the neck toward a child `c₁` of `c`, take a tree of rescaled differences whose points are the
  centre of `c₁` and readings at `c` of points whose readings at `c₁` tend to infinity. Then the
  points named at a constant level of it, off the places of its children, have readings at `c₁`
  that tend to infinity in norm too.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1 (the bubble tree).
-/

public section

open Filter Function OnePoint Set Topology
open Complex (equivRealProdCLM)
open TauCeti (SmoothTwoForm SmoothAlmostComplexStructure)

namespace SymplecticGeometry.Floer.BubbleLevelTree

variable {w : ℝ × ℝ} {M : Type*} {κ : Type*}

/-- **The points of the merged tree of one component, by source.** Let `T` be a tree with readings
`Rd` and centres `q` of its levels, and let `y k` be the points of the children `k` of the
component. A source is a level `c` of `T`: its points are the readings `Rd c ν (y k ν)` and the
centres `q c'` of the children `c'` of `c` in `T`. -/
def IsMergedLevelPoint (T : BubbleLevelTree w) (y : κ → ℕ → OnePoint ℂ)
    (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : T.ι → ℕ → ℝ × ℝ) (c : T.ι) (z : ℕ → ℝ × ℝ) :
    Prop :=
  (∃ k, z = fun ν ↦ Rd c ν (y k ν)) ∨ ∃ c', T.parent c' = Option.some c ∧ z = q c'

section IsMergedLevelPoint

variable {T : BubbleLevelTree w} {y : κ → ℕ → OnePoint ℂ} {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
  {q : T.ι → ℕ → ℝ × ℝ} {z : ℕ → ℝ × ℝ}

@[simp]
theorem isMergedLevelPoint_iff {c : T.ι} :
    T.IsMergedLevelPoint y Rd q c z ↔
      (∃ k, z = fun ν ↦ Rd c ν (y k ν)) ∨ ∃ c', T.parent c' = Option.some c ∧ z = q c' :=
  Iff.rfl

/-- **The point of the Riemann sphere named by a level of a tree.** For a level `c₀` of `T` with
readings `Rd`, centres `c ν`, scales `ε ν` and a point `w'` of the plane, the point of the
Riemann sphere at step `ν` whose reading `Rd c₀ ν` is the rescaled point `c ν + ε ν • w'`, chosen
by `Function.invFunOn` among the points of `ℂ`; it is an unspecified point when no point of `ℂ`
has that reading. Carried to the component by its reparametrization, it is the point of a ghost
level (`Trajectory.SphereComponentLimits.ghostLevelPoint_mk`). -/
noncomputable def mergedLevelPoint (T : BubbleLevelTree w) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ)
    (c₀ : T.ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w' : ℝ × ℝ) (ν : ℕ) : OnePoint ℂ :=
  Function.invFunOn (Rd c₀ ν) (range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w')

theorem mergedLevelPoint_def (T : BubbleLevelTree w) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ)
    (c₀ : T.ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w' : ℝ × ℝ) (ν : ℕ) :
    T.mergedLevelPoint Rd c₀ c ε w' ν =
      Function.invFunOn (Rd c₀ ν) (range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w') :=
  (rfl)

/-- **The point named by a source level along a subsequence.** Built from the readings, centres
and scales read along `χ`, the point named at step `ν` is the one named at step `χ ν`. -/
theorem mergedLevelPoint_comp (T : BubbleLevelTree w) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ)
    (c₀ : T.ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w' : ℝ × ℝ) (χ : ℕ → ℕ) (ν : ℕ) :
    T.mergedLevelPoint (fun c' ν ↦ Rd c' (χ ν)) c₀ (c ∘ χ) (ε ∘ χ) w' ν =
      T.mergedLevelPoint Rd c₀ c ε w' (χ ν) := by
  simp only [mergedLevelPoint_def, Function.comp_apply]

/-- If some point of `ℂ` has the reading `c ν + ε ν • w'` at the level `c₀`, then the point
named by `c₀` is a point of `ℂ` with that reading. -/
theorem mergedLevelPoint_mem_range_and_apply {T : BubbleLevelTree w}
    {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {c₀ : T.ι} {c : ℕ → ℝ × ℝ} {ε : ℕ → ℝ} {w' : ℝ × ℝ}
    {ν : ℕ} (h : ∃ y : ℂ, Rd c₀ ν y = c ν + ε ν • w') :
    T.mergedLevelPoint Rd c₀ c ε w' ν ∈ range ((↑) : ℂ → OnePoint ℂ) ∧
      Rd c₀ ν (T.mergedLevelPoint Rd c₀ c ε w' ν) = c ν + ε ν • w' := by
  obtain ⟨y, hy⟩ := h
  rw [mergedLevelPoint_def]
  exact Function.invFunOn_pos ⟨y, mem_range_self y, hy⟩

end IsMergedLevelPoint

end SymplecticGeometry.Floer.BubbleLevelTree

namespace SymplecticGeometry.Floer.Trajectory

open TauCeti NodalGluing BubbleLevelTree
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

omit [I.Boundaryless] [CompactSpace M] [NormedSpace ℝ F] in
/-- **Readings along a subsequence, extended to every step.** Let `SA z` and `SB z` be trees of
`L` at its bubbling points in the two charts, embedded in `T` by `fA z` and `fB z`, and let `D₀`
be readings and centres of the levels of `T` for them (`BubbleLevelTree.ReadingsAndCentres`). Let
`D'` be readings and centres for the same trees read along a strictly increasing `Ψ`. Then there
are readings and centres `D` for the trees `SA z` and `SB z` that are those of `D'` at the steps
of `Ψ`. -/
private theorem exists_readings_extend {e : M → F} {x : ℕ → Trajectory σ γx γy β}
    {a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}}
    {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ} {δ η : ℝ}
    {L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy) (β := fun _ ↦ β) e δ η x a g}
    {T : BubbleLevelTree 0}
    {SA : (z : L.affine.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val)}
    {fA : ∀ z, (SA z).ι ↪ T.ι}
    {SB : (z : L.atInfty.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun ν y ↦ (x ν).sphereMap (a ν).property (g ν (invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val)}
    {fB : ∀ z, (SB z).ι ↪ T.ι}
    (D₀ : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
      (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z))
    {Ψ : ℕ → ℕ} (hΨ : StrictMono Ψ)
    (D' : T.ReadingsAndCentres
      (fun z ↦ ((SA z).compStrictMono hΨ (IsConvergentRoot.comp_strictMono hΨ)).toBubbleTreeLevels)
      (fun z ↦ fA z)
      (fun z ↦ ((SB z).compStrictMono hΨ (IsConvergentRoot.comp_strictMono hΨ)).toBubbleTreeLevels)
      (fun z ↦ fB z)) :
    ∃ D : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
        (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z),
      (∀ c m, D.R c (Ψ m) = D'.R c m) ∧ ∀ c m, D.p c (Ψ m) = D'.p c m := by
  classical
  obtain ⟨Rd₀, p₀, hR₀, hRA₀, hRB₀, hpA₀, hpA₀₀, hpB₀, hpB₀₀⟩ := D₀
  obtain ⟨Rd', p', hR', hRA', hRB', hpA', hpA₀', hpB', hpB₀'⟩ := D'
  have hP (z : ℝ × ℝ) := IsConvergentRoot.comp_strictMono (c₀ := z) hΨ
  -- The equations of the readings and centres along `Ψ`, for the trees of `L` read along `Ψ`.
  have hRdA (z : L.affine.bubblingZ) (i : (SA z).ι) (m : ℕ) (w : OnePoint ℂ) :
      Rd' (fA z i) m w = (SA z).levelCoord i (Ψ m) (equivRealProdCLM (affineChart w)) :=
    (hRA' z i m w).trans (SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono
      (SA z).toBubbleTreeLevels hΨ (hP z.val) i m _)
  have hRdB (z : L.atInfty.bubblingZ) (i : (SB z).ι) (m : ℕ) (w : OnePoint ℂ) :
      Rd' (fB z i) m w = (SB z).levelCoord i (Ψ m) (equivRealProdCLM (invChart w)) :=
    (hRB' z i m w).trans (SmoothTwoForm.BubbleTreeLevels.levelCoord_compStrictMono
      (SB z).toBubbleTreeLevels hΨ (hP z.val) i m _)
  have hpA'' (z : L.affine.bubblingZ) (j : (SA z).ι) (hj : j ≠ (SA z).root) (m : ℕ) :
      p' (fA z j) m = (SA z).s' j (Ψ m) :=
    (congrFun (hpA' z j hj) m).trans (congrFun
      (SmoothTwoForm.BubbleTreeLevels.compStrictMono_s' (SA z).toBubbleTreeLevels hΨ (hP z.val) j)
      m)
  have hpB'' (z : L.atInfty.bubblingZ) (j : (SB z).ι) (hj : j ≠ (SB z).root) (m : ℕ) :
      p' (fB z j) m = (SB z).s' j (Ψ m) :=
    (congrFun (hpB' z j hj) m).trans (congrFun
      (SmoothTwoForm.BubbleTreeLevels.compStrictMono_s' (SB z).toBubbleTreeLevels hΨ (hP z.val) j)
      m)
  have hpA₀'' (z : L.affine.bubblingZ) (m : ℕ) : p' (fA z (SA z).root) m =
      (SA z).s (SA z).root (Ψ m) + (SA z).ε (SA z).root (Ψ m) • (SA z).s' (SA z).root (Ψ m) :=
    hpA₀' z m
  have hpB₀'' (z : L.atInfty.bubblingZ) (m : ℕ) : p' (fB z (SB z).root) m =
      equivRealProdCLM (equivRealProdCLM.symm ((SB z).s (SB z).root (Ψ m) +
        (SB z).ε (SB z).root (Ψ m) • (SB z).s' (SB z).root (Ψ m)))⁻¹ :=
    hpB₀' z m
  -- The readings and centres of `L`: those along `Ψ` at the steps of `Ψ`, and those for `L`
  -- itself at the other steps.
  set Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ := fun c ↦ extend Ψ (Rd' c) (Rd₀ c)
  set p : T.ι → ℕ → ℝ × ℝ := fun c ↦ extend Ψ (p' c) (p₀ c)
  have hRdΨ (c : T.ι) (m : ℕ) : Rd c (Ψ m) = Rd' c m := hΨ.injective.extend_apply _ _ m
  have hpΨ (c : T.ι) (m : ℕ) : p c (Ψ m) = p' c m := hΨ.injective.extend_apply _ _ m
  have hR (n : ℕ) (w : OnePoint ℂ) : Rd T.root n w = equivRealProdCLM (affineChart w) :=
    extend_mem Ψ (u := Rd' T.root) (v := Rd₀ T.root)
      (S := fun _ ↦ {f | ∀ w, f w = equivRealProdCLM (affineChart w)})
      hR' hR₀ n w
  have hRA (z : L.affine.bubblingZ) (i : (SA z).ι) (n : ℕ) (w : OnePoint ℂ) :
      Rd (fA z i) n w = (SA z).levelCoord i n (equivRealProdCLM (affineChart w)) :=
    extend_mem Ψ (u := Rd' (fA z i)) (v := Rd₀ (fA z i))
      (S := fun n ↦ {f | ∀ w, f w = (SA z).levelCoord i n (equivRealProdCLM (affineChart w))})
      (hRdA z i) (hRA₀ z i) n w
  have hRB (z : L.atInfty.bubblingZ) (i : (SB z).ι) (n : ℕ) (w : OnePoint ℂ) :
      Rd (fB z i) n w = (SB z).levelCoord i n (equivRealProdCLM (invChart w)) :=
    extend_mem Ψ (u := Rd' (fB z i)) (v := Rd₀ (fB z i))
      (S := fun n ↦ {f | ∀ w, f w = (SB z).levelCoord i n (equivRealProdCLM (invChart w))})
      (hRdB z i) (hRB₀ z i) n w
  have hpA (z : L.affine.bubblingZ) (j : (SA z).ι) (hj : j ≠ (SA z).root) :
      p (fA z j) = (SA z).s' j :=
    funext <| extend_mem Ψ (u := p' (fA z j)) (v := p₀ (fA z j))
      (S := fun n ↦ {w | w = (SA z).s' j n})
      (hpA'' z j hj) (congrFun (hpA₀ z j hj))
  have hpA₀ (z : L.affine.bubblingZ) (ν : ℕ) : p (fA z (SA z).root) ν =
      (SA z).s (SA z).root ν + (SA z).ε (SA z).root ν • (SA z).s' (SA z).root ν :=
    extend_mem Ψ (u := p' (fA z (SA z).root)) (v := p₀ (fA z (SA z).root))
      (S := fun n ↦ {w |
        w = (SA z).s (SA z).root n + (SA z).ε (SA z).root n • (SA z).s' (SA z).root n})
      (hpA₀'' z) (hpA₀₀ z) ν
  have hpB (z : L.atInfty.bubblingZ) (j : (SB z).ι) (hj : j ≠ (SB z).root) :
      p (fB z j) = (SB z).s' j :=
    funext <| extend_mem Ψ (u := p' (fB z j)) (v := p₀ (fB z j))
      (S := fun n ↦ {w | w = (SB z).s' j n})
      (hpB'' z j hj) (congrFun (hpB₀ z j hj))
  have hpB₀ (z : L.atInfty.bubblingZ) (ν : ℕ) : p (fB z (SB z).root) ν =
      equivRealProdCLM (equivRealProdCLM.symm
        ((SB z).s (SB z).root ν + (SB z).ε (SB z).root ν • (SB z).s' (SB z).root ν))⁻¹ :=
    extend_mem Ψ (u := p' (fB z (SB z).root)) (v := p₀ (fB z (SB z).root))
      (S := fun n ↦ {w | w = equivRealProdCLM (equivRealProdCLM.symm
        ((SB z).s (SB z).root n + (SB z).ε (SB z).root n • (SB z).s' (SB z).root n))⁻¹})
      (hpB₀'' z) (hpB₀₀ z) ν
  exact ⟨⟨Rd, p, hR, hRA, hRB, hpA, hpA₀, hpB, hpB₀⟩, hRdΨ, hpΨ⟩

end SymplecticGeometry.Floer.Trajectory

namespace SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

open TauCeti NodalGluing BubbleLevelTree
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] {σ : JHSimplex ω n}
  {γx : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : ℕ → periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : ∀ k, CylinderClass (periodicSolutionLoop (γy k)) (periodicSolutionLoop (γx k))}
  {e : M → F} {δ η : ℝ} {x : ∀ k, Trajectory σ (γx k) (γy k) (β k)}
  {v : ∀ k, {v // v ∉ range (x k).domain.cylinders}}
  {g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ}

/-- **Readings and centres of the levels of a tree of a limit.** Let `T`, with spheres `u`, be a
tree of the limit `L`. Functions `Rd` and `q` on the levels of `T` are readings and centres of
its levels if there are trees `SA z` and `SB z` of `L` at its bubbling points in the affine chart
and in the chart at `∞`, embedded in `T` by `fA z` and `fB z` (`SphereBubbleTreeLimit.IsTreeAt`),
for which `Rd` and `q` are the readings and the centres of some `BubbleLevelTree.ReadingsAndCentres`
of the levels of `T`: `Rd c ν` reads a point of the domain in the affine chart at the root of `T`
and in the coordinates `SmoothTwoForm.BubbleTreeLevels.levelCoord` of `SA z` and `SB z` at their
levels (in the affine chart and in the chart at `∞` respectively), and `q c` is the centre `s'`
of each level `c` of these trees other than their roots, and, at their roots, the point
`s + ε • s'`, read back in the chart at `∞` for `SB z`.

These are the data of the trees of rescaled differences that
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const` builds at the
levels of `T`. -/
def IsLevelReadings (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : T.ι → ℕ → ℝ × ℝ) :
    Prop :=
  ∃ (SA : (z : L.affine.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun ν y ↦ (x ν).sphereMap (v ν).property (g ν (equivRealProdCLM.symm y)))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
    (fA : ∀ z, (SA z).ι ↪ T.ι), (∀ z, L.IsTreeAt T u (↑) z.val (SA z) (fA z)) ∧
  ∃ (SB : (z : L.atInfty.bubblingZ) →
      SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
        (fun ν y ↦ (x ν).sphereMap (v ν).property
          (g ν (invChart.symm (equivRealProdCLM.symm y))))
        (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
    (fB : ∀ z, (SB z).ι ↪ T.ι),
    (∀ z, L.IsTreeAt T u invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
      (SB z) (fB z)) ∧
    ∃ D : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
      (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z), D.R = Rd ∧ D.p = q

theorem isLevelReadings_def (L : SphereBubbleTreeLimit e δ η x v g) (T : BubbleLevelTree 0)
    (u : T.ι → OnePoint ℂ → M) (Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : T.ι → ℕ → ℝ × ℝ) :
    L.IsLevelReadings T u Rd q ↔
    ∃ (SA : (z : L.affine.bubblingZ) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (v ν).property (g ν (equivRealProdCLM.symm y)))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.affine.m z.val))
      (fA : ∀ z, (SA z).ι ↪ T.ι), (∀ z, L.IsTreeAt T u (↑) z.val (SA z) (fA z)) ∧
    ∃ (SB : (z : L.atInfty.bubblingZ) →
        SmoothTwoForm.BubbleTreeSpheres ω (fun _ _ _ ↦ 0) (fun _ _ _ ↦ 0) (σ.J L.b₀) e
          (fun ν y ↦ (x ν).sphereMap (v ν).property
            (g ν (invChart.symm (equivRealProdCLM.symm y))))
          (IsConvergentRoot z.val) (fun _ ↦ 0) (fun _ ↦ 1) z.val (L.atInfty.m z.val))
      (fB : ∀ z, (SB z).ι ↪ T.ι),
      (∀ z, L.IsTreeAt T u invChart.symm (equivRealProdCLM (equivRealProdCLM.symm z.val)⁻¹)
        (SB z) (fB z)) ∧
      ∃ D : T.ReadingsAndCentres (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ fA z)
        (fun z ↦ (SB z).toBubbleTreeLevels) (fun z ↦ fB z), D.R = Rd ∧ D.p = q :=
  Iff.rfl

/-- **Readings and centres of the levels of a tree along a subsequence.** If `Rd` and `q` are
readings and centres of the levels of a tree `T` of `L` (`SphereBubbleTreeLimit.IsLevelReadings`),
then, for a strictly increasing `χ`, the readings `Rd c (χ ν)` and the centres `q c (χ ν)` are
readings and centres of the levels of `T` as a tree of `L` taken along `χ`
(`SphereBubbleTreeLimit.compStrictMono`). The trees at the bubbling points are those of `L` read
along `χ` (`SphereBubbleTreeLimit.IsTreeAt.compStrictMono`), with the same embeddings
(`BubbleLevelTree.ReadingsAndCentres.compStrictMono`). -/
theorem IsLevelReadings.compStrictMono {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : T.ι → ℕ → ℝ × ℝ} (h : L.IsLevelReadings T u Rd q) {χ : ℕ → ℕ} (hχ : StrictMono χ) :
    (L.compStrictMono hχ).IsLevelReadings T u (fun c ν ↦ Rd c (χ ν)) (fun c ν ↦ q c (χ ν)) := by
  obtain ⟨SA, fA, hA, SB, fB, hB, D, rfl, rfl⟩ := h
  -- The limit along `χ` has the bubbling points of `L`; the trees at them are indexed by these
  -- points, so the index is carried over by an equivalence rather than by a rewrite.
  let eA := Finset.equivOfEq (L.affine.compStrictMono_bubblingZ hχ)
  let eB := Finset.equivOfEq (L.atInfty.compStrictMono_bubblingZ hχ)
  have hP (z : ℝ × ℝ) := IsConvergentRoot.comp_strictMono (c₀ := z) hχ
  exact ⟨fun z ↦ (SA (eA z)).compStrictMono hχ (hP z.val), fun z ↦ fA (eA z),
    fun z ↦ (hA (eA z)).compStrictMono hχ,
    fun z ↦ (SB (eB z)).compStrictMono hχ (hP z.val), fun z ↦ fB (eB z),
    fun z ↦ (hB (eB z)).compStrictMono hχ,
    (D.compStrictMono hχ (fun z ↦ hP z.val) fun z ↦ hP z.val).comp eA eB,
    (ReadingsAndCentres.comp_R _ _ _).trans (D.compStrictMono_R hχ _ _),
    (ReadingsAndCentres.comp_p _ _ _).trans (D.compStrictMono_p hχ _ _)⟩

/-- **The readings of the levels of a tree of a limit are eventually onto the plane.** Let `T`,
with spheres `u`, be a tree of spheres of `L` with its trees at the bubbling points
(`IsBubbleLevelTreeOf`), and `Rd`, `q` readings and centres of its levels (`IsLevelReadings`).
Then at every level `c` of `T`, eventually every point of the plane is the reading `Rd c ν` of a
point of `ℂ`.

Every level of `T` is its root or lies in one of the trees at the bubbling points that the
readings come with (`IsBubbleLevelTreeOf.eq_root_or_mem_range`). The reading there is the
affine chart, or the level coordinates of a reading in one of the two charts, onto the plane once
the scales of the level are nonzero. -/
theorem IsLevelReadings.eventually_surjective {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : T.ι → ℕ → ℝ × ℝ} (hT : L.IsBubbleLevelTreeOf T u) (h : L.IsLevelReadings T u Rd q)
    (c : T.ι) : ∀ᶠ ν in atTop, Function.Surjective fun y : ℂ ↦ Rd c ν y := by
  obtain ⟨SA, fA, hA, SB, fB, hB, D, rfl, -⟩ := h
  rcases hT.eq_root_or_mem_range hA hB c with rfl | ⟨z, i, rfl⟩ | ⟨z, i, rfl⟩
  · exact .of_forall D.surjective_R_root
  · exact ((SA z).eventually_ε_mul_ε'_ne_zero
      ((SA z).eventually_ε_ne_zero_of_isConvergentRoot i)).mono fun _ hn ↦
        D.surjective_R_fA z i hn
  · exact ((SB z).eventually_ε_mul_ε'_ne_zero
      ((SB z).eventually_ε_ne_zero_of_isConvergentRoot i)).mono fun _ hn ↦
        D.surjective_R_fB z i hn

/-- **The point named by a level of a tree of a limit is eventually a point with its reading.**
For a tree `T` of spheres of `L` (`IsBubbleLevelTreeOf`) with readings `Rd` and centres `q` of its
levels (`IsLevelReadings`), a level `c₀`, centres `c`, scales `ε` and a point `w` of the plane,
eventually the point that `c₀` names (`BubbleLevelTree.mergedLevelPoint`) is a point of `ℂ` whose
reading `Rd c₀ ν` is `c ν + ε ν • w`, since the readings are eventually onto the plane on `ℂ`
(`IsLevelReadings.eventually_surjective`). -/
theorem IsLevelReadings.eventually_mergedLevelPoint {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : T.ι → ℕ → ℝ × ℝ} (hT : L.IsBubbleLevelTreeOf T u) (h : L.IsLevelReadings T u Rd q)
    (c₀ : T.ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ) :
    ∀ᶠ ν in atTop, T.mergedLevelPoint Rd c₀ c ε w ν ∈ range ((↑) : ℂ → OnePoint ℂ) ∧
      Rd c₀ ν (T.mergedLevelPoint Rd c₀ c ε w ν) = c ν + ε ν • w :=
  (h.eventually_surjective hT c₀).mono fun ν hν ↦
    mergedLevelPoint_mem_range_and_apply (hν (c ν + ε ν • w))

/-- **A point with bounded readings at a child level tends, at the parent, to the place of the
child.** Let `T`, with spheres `u`, be a tree of spheres of a limit `L` that does not bubble at
`∞` (`IsBubbleLevelTreeOf`), and `Rd`, `q` readings and centres of its levels
(`IsLevelReadings`). Let `c₁` be a child of `c` in `T`, and `l` a filter finer than `atTop`. If
the readings `Rd c₁ ν (p ν)` of points `p ν` of `ℂ` stay bounded along `l`, then their readings
`Rd c ν (p ν)` at `c` tend along `l` to the point `T.w c₁` at which `c₁` is found.

Below the root, `c` and `c₁` are the images of a level and its child in one tree of `L` at a
bubbling point, and this is
`TauCeti.SmoothTwoForm.BubbleTreeLevels.tendsto_levelCoord_of_parent_eq_some_of_isBoundedUnder`.
When `c` is the root, the points `p ν`, read in the chart of the tree at `c₁`, tend to its
bubbling point (`TauCeti.SmoothTwoForm.BubbleTreeLevels.tendsto_of_isBoundedUnder_levelCoord`);
for the chart at `∞` this bubbling point is not `0`, since `L` does not bubble at `∞`, and its
inverse is `T.w c₁`. Without that hypothesis the statement fails at a bubbling point `0` of the
chart at `∞`, where `T.w c₁` is `0` while the points tend to `∞`. -/
theorem IsLevelReadings.tendsto_of_isBoundedUnder {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : T.ι → ℕ → ℝ × ℝ} (hT : L.IsBubbleLevelTreeOf T u) (h : L.IsLevelReadings T u Rd q)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) {c c₁ : T.ι} (hc : T.parent c₁ = Option.some c) {l : Filter ℕ}
    (hl : l ≤ atTop) {p : ℕ → ℂ} (hp : IsBoundedUnder (· ≤ ·) l fun ν ↦ ‖Rd c₁ ν (p ν)‖) :
    Tendsto (fun ν ↦ Rd c ν (p ν)) l (𝓝 (T.w c₁)) := by
  obtain ⟨SA, fA, hA, SB, fB, hB, D, rfl, -⟩ := h
  rcases hT.eq_root_or_mem_range hA hB c₁ with rfl | ⟨z, j, rfl⟩ | ⟨z, j, rfl⟩
  · simp [T.parent_root] at hc
  · simp only [D.R_fA] at hp
    by_cases hj : j = (SA z).root
    · subst hj
      obtain rfl : c = T.root := Option.some_injective _ (hc.symm.trans (hA z).parent_root)
      rw [(hA z).w_root]
      simpa only [D.R_root] using (SA z).tendsto_of_isBoundedUnder_levelCoord _ hl hp
    · obtain ⟨i, hi⟩ := (SA z).exists_parent_eq_some hj
      obtain rfl : c = fA z i := Option.some_injective _
        (hc.symm.trans ((hA z).isFullSubtreeEmbedding.parent_eq j i hi))
      rw [(hA z).isFullSubtreeEmbedding.w_eq j hj]
      simpa only [D.R_fA] using (SA z).tendsto_levelCoord_of_parent_eq_some_of_isBoundedUnder hi
        ((SA z).eventually_ε_ne_zero_of_isConvergentRoot i) hl hp
  · simp only [D.R_fB] at hp
    by_cases hj : j = (SB z).root
    · subst hj
      obtain rfl : c = T.root := Option.some_injective _ (hc.symm.trans (hB z).parent_root)
      rw [(hB z).w_root]
      -- The points `p ν` read in the chart at `∞` tend to the bubbling point, which is not `0`.
      have ht : Tendsto (fun ν ↦ (p ν)⁻¹) l (𝓝 (equivRealProdCLM.symm z.val)) := by
        simpa only [invChart_coe, Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
          (equivRealProdCLM.symm.continuous.tendsto _).comp
            ((SB z).tendsto_of_isBoundedUnder_levelCoord _ hl hp)
      have ht' := (equivRealProdCLM.continuous.tendsto _).comp
        (ht.inv₀ (equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ hL z.property))
      simpa only [D.R_root, affineChart_coe, Function.comp_def, inv_inv] using ht'
    · obtain ⟨i, hi⟩ := (SB z).exists_parent_eq_some hj
      obtain rfl : c = fB z i := Option.some_injective _
        (hc.symm.trans ((hB z).isFullSubtreeEmbedding.parent_eq j i hi))
      rw [(hB z).isFullSubtreeEmbedding.w_eq j hj]
      simpa only [D.R_fB] using (SB z).tendsto_levelCoord_of_parent_eq_some_of_isBoundedUnder hi
        ((SB z).eventually_ε_ne_zero_of_isConvergentRoot i) hl hp

/-- **A point whose reading at the parent tends elsewhere has readings at the child that tend to
infinity.** Let `T`, with spheres `u`, be a tree of spheres of a limit `L` that does not bubble at
`∞` (`IsBubbleLevelTreeOf`), `Rd`, `q` readings and centres of its levels (`IsLevelReadings`),
and `c₁` a child of `c` in `T`. If the readings `Rd c ν (p ν)` of points `p ν` of `ℂ` tend to a
point `a` other than the point `T.w c₁` at which `c₁` is found, then the norms of their readings
`Rd c₁ ν (p ν)` tend to infinity: along the steps where these norms stay below a bound, the
readings at `c` would tend to `T.w c₁` (`IsLevelReadings.tendsto_of_isBoundedUnder`). -/
theorem IsLevelReadings.tendsto_norm_atTop {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : T.ι → ℕ → ℝ × ℝ} (hT : L.IsBubbleLevelTreeOf T u) (h : L.IsLevelReadings T u Rd q)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) {c c₁ : T.ι} (hc : T.parent c₁ = Option.some c) {p : ℕ → ℂ}
    {a : ℝ × ℝ} (hp : Tendsto (fun ν ↦ Rd c ν (p ν)) atTop (𝓝 a)) (ha : a ≠ T.w c₁) :
    Tendsto (fun ν ↦ ‖Rd c₁ ν (p ν)‖) atTop atTop := by
  refine tendsto_atTop.2 fun C ↦ by_contra fun hC ↦ ?_
  obtain ⟨l, hl, _, hb⟩ := (not_eventually.1 hC).exists_le_eventually
  exact ha (tendsto_nhds_unique (hp.mono_left hl) (h.tendsto_of_isBoundedUnder hT hL hc hl
    (isBoundedUnder_of_eventually_le (hb.mono fun _ hν ↦ (not_le.1 hν).le))))

/-- **The centres of the levels of a tree of a limit tend to their places.** Let `T`, with spheres
`u`, be a tree of spheres of a limit `L` that does not bubble at `∞` (`IsBubbleLevelTreeOf`), and
`Rd`, `q` readings and centres of its levels (`IsLevelReadings`). Then at every level `c₁` of `T`
other than its root, the centres `q c₁ ν` tend to the point `T.w c₁` at which `c₁` is found.

Every such level is the image of a level of a tree of `L` at a bubbling point
(`IsBubbleLevelTreeOf.eq_root_or_mem_range`). Below the root of that tree its centres tend to its
point (`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_center`); at the root they are the composed
centres, which tend to the bubbling point
(`TauCeti.SmoothTwoForm.IsBubbleLevel.tendsto_mul_scale_and_tendsto_add_smul`), read back through
`1 / ·` for the chart at `∞`. There the bubbling point is not `0`, since `L` does not bubble at
`∞`, and its inverse is `T.w c₁`. -/
theorem IsLevelReadings.tendsto_center {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : T.ι → ℕ → ℝ × ℝ} (hT : L.IsBubbleLevelTreeOf T u) (h : L.IsLevelReadings T u Rd q)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) {c₁ : T.ι} (hc₁ : c₁ ≠ T.root) :
    Tendsto (q c₁) atTop (𝓝 (T.w c₁)) := by
  obtain ⟨SA, fA, hA, SB, fB, hB, D, -, rfl⟩ := h
  rcases hT.eq_root_or_mem_range hA hB c₁ with rfl | ⟨z, j, rfl⟩ | ⟨z, j, rfl⟩
  · exact absurd rfl hc₁
  · by_cases hj : j = (SA z).root
    · subst hj
      rw [(hA z).w_root]
      exact (((SA z).isBubbleLevel (SA z).root).tendsto_mul_scale_and_tendsto_add_smul
        ((SA z).prop (SA z).root)).2.congr fun ν ↦ (D.p_fA_root z ν).symm
    · rw [D.p_fA z j hj, (hA z).isFullSubtreeEmbedding.w_eq j hj]
      exact ((SA z).isBubbleLevel j).tendsto_center
  · by_cases hj : j = (SB z).root
    · subst hj
      rw [(hB z).w_root]
      have ht := (((SB z).isBubbleLevel (SB z).root).tendsto_mul_scale_and_tendsto_add_smul
        ((SB z).prop (SB z).root)).2
      exact ((equivRealProdCLM.continuous.tendsto _).comp
        (((equivRealProdCLM.symm.continuous.tendsto _).comp ht).inv₀
          (equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ hL z.property))).congr
        fun ν ↦ (D.p_fB_root z ν).symm
    · rw [D.p_fB z j hj, (hB z).isFullSubtreeEmbedding.w_eq j hj]
      exact ((SB z).isBubbleLevel j).tendsto_center

/-- **Readings at a child against recentred readings at the parent.** Let `T`, with spheres `u`,
be a tree of spheres of a limit `L` that does not bubble at `∞` (`IsBubbleLevelTreeOf`), `Rd`,
`q` readings and centres of its levels (`IsLevelReadings`), and `c₁` a child of `c` in `T`. Then
there are eventually positive scales `δ ν` such that, for every filter `l` finer than `atTop`
and points `p ν` of `ℂ` whose readings `Rd c ν (p ν)` at `c` tend to the point `T.w c₁` at which
`c₁` is found along `l`, the norms of the readings `Rd c₁ ν (p ν)` at `c₁` tend to infinity along
`l` if and only if the distances `‖Rd c ν (p ν) - q c₁ ν‖ / δ ν` to the centres of `c₁`,
divided by these scales, do.

Unless `c₁` is the root of a tree of `L` at a bubbling point of the chart at `∞`, the reading at
`c₁` is the reading at `c` recentred at `q c₁ ν` and divided by `δ ν`
(`BubbleLevelTree.ReadingsAndCentres.R_fA_of_parent_eq_some`,
`BubbleLevelTree.ReadingsAndCentres.R_fB_of_parent_eq_some`, and the level coordinates at the
root of a tree of the affine chart), so the two norms agree. At the root of a tree of the chart
at `∞`, the reading at `c₁` passes through `1 / ·`; near the point `T.w c₁`, which is not `0`
since `L` does not bubble at `∞`, this inversion changes distances by a factor that stays
between two positive constants. -/
theorem IsLevelReadings.exists_tendsto_norm_atTop_iff {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : T.ι → ℕ → ℝ × ℝ} (hT : L.IsBubbleLevelTreeOf T u) (h : L.IsLevelReadings T u Rd q)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) {c c₁ : T.ι} (hc : T.parent c₁ = Option.some c) :
    ∃ δ : ℕ → ℝ, (∀ᶠ ν in atTop, 0 < δ ν) ∧ ∀ {l : Filter ℕ}, l ≤ atTop → ∀ {p : ℕ → ℂ},
      Tendsto (fun ν ↦ Rd c ν (p ν)) l (𝓝 (T.w c₁)) →
      (Tendsto (fun ν ↦ ‖Rd c₁ ν (p ν)‖) l atTop ↔
        Tendsto (fun ν ↦ ‖Rd c ν (p ν) - q c₁ ν‖ / δ ν) l atTop) := by
  obtain ⟨SA, fA, hA, SB, fB, hB, D, rfl, rfl⟩ := h
  -- Where the reading at `c₁` is the reading at `c` recentred and divided by a positive scale,
  -- the two sides agree.
  have hlin (δ : ℕ → ℝ) (hδ : ∀ᶠ ν in atTop, 0 < δ ν)
      (hR : ∀ᶠ ν in atTop, ∀ y, D.R c₁ ν y = (δ ν)⁻¹ • (D.R c ν y - D.p c₁ ν)) :
      ∃ δ : ℕ → ℝ, (∀ᶠ ν in atTop, 0 < δ ν) ∧ ∀ {l : Filter ℕ}, l ≤ atTop → ∀ {p : ℕ → ℂ},
        Tendsto (fun ν ↦ D.R c ν (p ν)) l (𝓝 (T.w c₁)) →
        (Tendsto (fun ν ↦ ‖D.R c₁ ν (p ν)‖) l atTop ↔
          Tendsto (fun ν ↦ ‖D.R c ν (p ν) - D.p c₁ ν‖ / δ ν) l atTop) :=
    ⟨δ, hδ, fun hl _ _ ↦ tendsto_congr' <| Eventually.mono (hl (hδ.and hR)) fun ν hν ↦ by
      dsimp only
      rw [hν.2, norm_smul, norm_inv, Real.norm_of_nonneg hν.1.le, inv_mul_eq_div]⟩
  rcases hT.eq_root_or_mem_range hA hB c₁ with rfl | ⟨z, j, rfl⟩ | ⟨z, j, rfl⟩
  · simp [T.parent_root] at hc
  · by_cases hj : j = (SA z).root
    · subst hj
      obtain rfl : c = T.root := Option.some_injective _ (hc.symm.trans (hA z).parent_root)
      have ht := ((SA z).isBubbleLevel (SA z).root).tendsto_mul_scale_and_tendsto_add_smul
        ((SA z).prop (SA z).root)
      refine hlin (fun ν ↦ (SA z).ε (SA z).root ν * (SA z).ε' (SA z).root ν)
        (ht.1.eventually self_mem_nhdsWithin) (.of_forall fun ν y ↦ ?_)
      rw [D.R_fA, D.R_root, D.p_fA_root, SmoothTwoForm.BubbleTreeLevels.levelCoord_def]
    · obtain ⟨i, hi⟩ := (SA z).exists_parent_eq_some hj
      obtain rfl : c = fA z i := Option.some_injective _
        (hc.symm.trans ((hA z).isFullSubtreeEmbedding.parent_eq j i hi))
      exact hlin _ (((SA z).isBubbleLevel j).tendsto_scale.eventually self_mem_nhdsWithin)
        (((SA z).eventually_ε_mul_ε'_ne_zero
          ((SA z).eventually_ε_ne_zero_of_isConvergentRoot i)).mono fun _ hν ↦
            D.R_fA_of_parent_eq_some hi hν)
  · by_cases hj : j = (SB z).root
    · subst hj
      obtain rfl : c = T.root := Option.some_injective _ (hc.symm.trans (hB z).parent_root)
      have ht := ((SB z).isBubbleLevel (SB z).root).tendsto_mul_scale_and_tendsto_add_smul
        ((SB z).prop (SB z).root)
      have hδ := ht.1.eventually self_mem_nhdsWithin
      refine ⟨fun ν ↦ (SB z).ε (SB z).root ν * (SB z).ε' (SB z).root ν, hδ,
        fun {l} hl {p} hp ↦ ?_⟩
      -- In `ℂ`, the points `p ν` tend to the inverse of the bubbling point.
      have hp' : Tendsto p l (𝓝 (equivRealProdCLM.symm z.val)⁻¹) := by
        have h := (equivRealProdCLM.symm.continuous.tendsto _).comp hp
        simpa only [Function.comp_def, D.R_root, affineChart_coe, (hB z).w_root,
          ContinuousLinearEquiv.symm_apply_apply] using h
      -- Near the bubbling point, which is not `0`, inversion keeps differences of the same
      -- order; so do the real coordinates, and the division by the scales.
      have hΘ := (Asymptotics.isTheta_refl
        (fun ν ↦ ((SB z).ε (SB z).root ν * (SB z).ε' (SB z).root ν)⁻¹) l).smul
          ((((equivRealProdCLM.isBigO_comp _ _).antisymm
            (equivRealProdCLM.isBigO_comp_rev _ _)).trans (Asymptotics.isTheta_inv_sub_sub_inv
              (equivRealProdCLM_symm_ne_zero_of_mem_atInfty_bubblingZ hL z.property) hp'
              (((equivRealProdCLM.symm.continuous.tendsto _).comp ht.2).mono_left hl))).trans
            ((equivRealProdCLM.isBigO_comp_rev _ _).antisymm (equivRealProdCLM.isBigO_comp _ _)))
      refine (tendsto_congr fun ν ↦ ?_).trans
        (hΘ.tendsto_norm_atTop_iff.trans (tendsto_congr' ?_))
      · rw [D.R_fB, SmoothTwoForm.BubbleTreeLevels.levelCoord_def, invChart_coe]
        simp only [Function.comp_apply, map_sub, ContinuousLinearEquiv.apply_symm_apply]
      · filter_upwards [hl hδ] with ν hν
        rw [Function.comp_apply, norm_smul, norm_inv, Real.norm_of_nonneg hν.le, inv_mul_eq_div,
          D.R_root, D.p_fB_root, affineChart_coe, Function.comp_apply, map_sub]
    · obtain ⟨i, hi⟩ := (SB z).exists_parent_eq_some hj
      obtain rfl : c = fB z i := Option.some_injective _
        (hc.symm.trans ((hB z).isFullSubtreeEmbedding.parent_eq j i hi))
      exact hlin _ (((SB z).isBubbleLevel j).tendsto_scale.eventually self_mem_nhdsWithin)
        (((SB z).eventually_ε_mul_ε'_ne_zero
          ((SB z).eventually_ε_ne_zero_of_isConvergentRoot i)).mono fun _ hν ↦
            D.R_fB_of_parent_eq_some hi hν)

/-- **A point whose readings converge below a child.** Let `T`, with spheres `u`, be a tree of
spheres of a limit `L` that does not bubble at `∞` (`IsBubbleLevelTreeOf`), `Rd`, `q` readings
and centres of its levels (`IsLevelReadings`), `c₁` a child of `c` in `T`, `c'` a descendant
of `c₁`, or `c₁` itself, and `l` a filter finer than `atTop`. If the readings `Rd c' ν (p ν)` of
points `p ν` of `ℂ` converge along `l`, then their readings `Rd c₁ ν (p ν)` stay bounded along
`l`, and their readings `Rd c ν (p ν)` tend along `l` to the point `T.w c₁` at which `c₁` is
found: along the path from `c₁` down to `c'`, the readings at each level converge
(`BubbleLevelTree.tendsto_of_isAncestor`), by `IsLevelReadings.tendsto_of_isBoundedUnder` at
each step. -/
theorem IsLevelReadings.isBoundedUnder_and_tendsto_of_isAncestor
    {L : SphereBubbleTreeLimit e δ η x v g} {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M}
    {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {q : T.ι → ℕ → ℝ × ℝ} (hT : L.IsBubbleLevelTreeOf T u)
    (h : L.IsLevelReadings T u Rd q) (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) {c c₁ c' : T.ι}
    (hc : T.parent c₁ = Option.some c) (hc' : IsAncestor T.parent c₁ c') {l : Filter ℕ}
    (hl : l ≤ atTop) {p : ℕ → ℂ} {y : ℝ × ℝ} (hp : Tendsto (fun ν ↦ Rd c' ν (p ν)) l (𝓝 y)) :
    IsBoundedUnder (· ≤ ·) l (fun ν ↦ ‖Rd c₁ ν (p ν)‖) ∧
      Tendsto (fun ν ↦ Rd c ν (p ν)) l (𝓝 (T.w c₁)) := by
  have hstep (a b : T.ι) (hb : T.parent b = Option.some a) (x : ℝ × ℝ)
      (hx : Tendsto (fun ν ↦ Rd b ν (p ν)) l (𝓝 x)) :
      Tendsto (fun ν ↦ Rd a ν (p ν)) l (𝓝 (T.w b)) :=
    h.tendsto_of_isBoundedUnder hT hL hb hl hx.norm.isBoundedUnder_le
  obtain ⟨x, hx⟩ : ∃ x, Tendsto (fun ν ↦ Rd c₁ ν (p ν)) l (𝓝 x) := by
    rcases isAncestor_iff_eq_or_exists_parent_eq_some.1 hc' with rfl | ⟨d, hd, hdc'⟩
    · exact ⟨y, hp⟩
    · exact ⟨_, T.tendsto_of_isAncestor (R := fun a ν ↦ Rd a ν (p ν)) hd hdc'
        (fun a b hb _ _ ↦ hstep a b hb) hp⟩
  exact ⟨hx.norm.isBoundedUnder_le, hstep c c₁ hc x hx⟩

/-- **Points with converging readings at two distinct levels are eventually distinct, outside
the neck.** Let `T`, with spheres `u`, be a tree of spheres of a limit `L` that does not bubble at
`∞` (`IsBubbleLevelTreeOf`), `Rd`, `q` readings and centres of its levels (`IsLevelReadings`),
`c ≠ c'` two levels of `T`, and `l` a filter finer than `atTop`. Let `p ν` and `p' ν` be points
of `ℂ` whose readings `Rd c ν (p ν)` and `Rd c' ν (p' ν)` tend along `l` to `a` and `a'`.
Suppose that for every child `c₁` of `c` that is `c'` or an ancestor of `c'` and is found at
`T.w c₁ = a`, the norms of the readings `Rd c₁ ν (p ν)` tend to infinity along `l`, and the same
with `(c, p, a)` and `(c', p', a')` exchanged. Then eventually along `l`, `p ν ≠ p' ν`.

If such a child `c₁` exists, the readings of `p'` at `c₁` stay bounded
(`IsLevelReadings.isBoundedUnder_and_tendsto_of_isAncestor`) while those of `p` do not, so the
readings at `c₁` eventually differ. Otherwise the readings of `p` and `p'` eventually differ at
one level (`BubbleLevelTree.exists_eventually_ne_of_tendsto`), with the descents of
`IsLevelReadings.isBoundedUnder_and_tendsto_of_isAncestor`. This separates the points named
from distinct levels in the proof of Theorem 5.3.1 of [McDuffSalamon2012]. -/
theorem IsLevelReadings.eventually_ne_of_tendsto {L : SphereBubbleTreeLimit e δ η x v g}
    {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M} {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ}
    {q : T.ι → ℕ → ℝ × ℝ} (hT : L.IsBubbleLevelTreeOf T u) (h : L.IsLevelReadings T u Rd q)
    (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) {l : Filter ℕ} (hl : l ≤ atTop) {c c' : T.ι}
    (hcc : c ≠ c') {p p' : ℕ → ℂ} {a a' : ℝ × ℝ}
    (hp : Tendsto (fun ν ↦ Rd c ν (p ν)) l (𝓝 a)) (hp' : Tendsto (fun ν ↦ Rd c' ν (p' ν)) l (𝓝 a'))
    (hn : ∀ c₁, T.parent c₁ = Option.some c → IsAncestor T.parent c₁ c' → T.w c₁ = a →
      Tendsto (fun ν ↦ ‖Rd c₁ ν (p ν)‖) l atTop)
    (hn' : ∀ c₁, T.parent c₁ = Option.some c' → IsAncestor T.parent c₁ c → T.w c₁ = a' →
      Tendsto (fun ν ↦ ‖Rd c₁ ν (p' ν)‖) l atTop) :
    ∀ᶠ ν in l, p ν ≠ p' ν := by
  -- In the neck, the readings at `c₁` of the point that tends to infinity there eventually
  -- exceed the bound of the readings of the other point.
  have neck {d d' : T.ι} {r r' : ℕ → ℂ} {b : ℝ × ℝ} {c₁ : T.ι}
      (hc₁ : T.parent c₁ = Option.some d) (hc₁' : IsAncestor T.parent c₁ d')
      (hr' : Tendsto (fun ν ↦ Rd d' ν (r' ν)) l (𝓝 b))
      (hr : Tendsto (fun ν ↦ ‖Rd c₁ ν (r ν)‖) l atTop) : ∀ᶠ ν in l, r ν ≠ r' ν := by
    obtain ⟨C, hC⟩ := (h.isBoundedUnder_and_tendsto_of_isAncestor hT hL hc₁ hc₁' hl hr').1
    exact ((hr.eventually_gt_atTop C).and (eventually_map.1 hC)).mono
      fun ν ⟨h₁, h₂⟩ e ↦ (h₂.trans_lt (e ▸ h₁)).false
  by_cases hq : ∃ c₁, T.parent c₁ = Option.some c ∧ IsAncestor T.parent c₁ c' ∧ T.w c₁ = a
  · obtain ⟨c₁, hc₁, hc₁', hw⟩ := hq
    exact neck hc₁ hc₁' hp' (hn c₁ hc₁ hc₁' hw)
  by_cases hq' : ∃ c₁, T.parent c₁ = Option.some c' ∧ IsAncestor T.parent c₁ c ∧ T.w c₁ = a'
  · obtain ⟨c₁, hc₁, hc₁', hw⟩ := hq'
    exact (neck hc₁ hc₁' hp (hn' c₁ hc₁ hc₁' hw)).mono fun _ h e ↦ h e.symm
  push Not at hq hq'
  obtain ⟨b, hb⟩ := T.exists_eventually_ne_of_tendsto
    (R := fun b ν ↦ Rd b ν (p ν)) (R' := fun b ν ↦ Rd b ν (p' ν))
    (fun _ _ hb hbc ↦ (h.isBoundedUnder_and_tendsto_of_isAncestor hT hL hb hbc hl hp).2)
    (fun _ _ hb hbc ↦ (h.isBoundedUnder_and_tendsto_of_isAncestor hT hL hb hbc hl hp').2)
    hp hp' (fun e ↦ absurd e hcc) hq hq'
  exact hb.mono fun ν hν e ↦ hν (by rw [e])

/-- **In the neck toward a child, the points named at a constant level of a tree of rescaled
differences have readings at the child that tend to infinity.** Let `T`, with spheres `u`, be a
tree of spheres of a limit `L` that does not bubble at `∞` (`IsBubbleLevelTreeOf`), `Rd`, `q`
readings and centres of its levels (`IsLevelReadings`), and `c₁` a child of `c` in `T`. Let
`χ ∘ φ` be strictly increasing, and `P` a tree of rescaled differences along `φ` of points `zP i`
tending to the place `T.w c₁` of `c₁` (`BubbleLevelTree.IsRescalingTree`), read at the steps
`χ ν`: one of them, `zP i₀`, is the centre `q c₁ (χ ν)` of `c₁`, and every other one is the
reading `Rd c (χ ν) (p i ν)` at `c` of points `p i ν` of `ℂ` whose readings
`Rd c₁ (χ (φ ν)) (p i (φ ν))` at `c₁` tend to infinity in norm. Let `y` be a constant level of
`P`, `w ν → w'` with `w'` not the place `P.w b` of a child `b` of `y`, and `r ν` points of `ℂ`
whose readings `Rd c (χ (φ ν)) (r ν)` at `c` are eventually `cP y (φ ν) + εP y (φ ν) • w ν`.
Then the norms of their readings `Rd c₁ (χ (φ ν)) (r ν)` at `c₁` tend to infinity.

With the scales `δ'` of `IsLevelReadings.exists_tendsto_norm_atTop_iff`, the other points are far
from `zP i₀` at the scale `δ' ∘ χ`, so the points `cP y + εP y • w` are too
(`BubbleLevelTree.IsRescalingTree.tendsto_norm_smul_center_add_smul_sub_apply`); they tend to
`T.w c₁` (`BubbleLevelTree.IsRescalingTree.tendsto_center_add_smul`), and the same equivalence
carries this back to the readings at `c₁`. The argument is that of
`ChainLimit.tendsto_norm_levelCoord_levelRescale_center_add_smul`, for the trees of the limit of
one sphere component; it separates the points named in a neck in the proof of Theorem 5.3.1 of
[McDuffSalamon2012]. -/
theorem IsLevelReadings.tendsto_norm_atTop_of_isRescalingTree
    {L : SphereBubbleTreeLimit e δ η x v g} {T : BubbleLevelTree 0} {u : T.ι → OnePoint ℂ → M}
    {Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ} {q : T.ι → ℕ → ℝ × ℝ} (hT : L.IsBubbleLevelTreeOf T u)
    (h : L.IsLevelReadings T u Rd q) (hL : (0 : ℝ × ℝ) ∉ L.atInfty.Z) {c c₁ : T.ι}
    (hc : T.parent c₁ = Option.some c) {χ φ : ℕ → ℕ} (hχφ : StrictMono (χ ∘ φ)) {w₀ : ℝ × ℝ}
    {P : BubbleLevelTree w₀} {s : Type*} {zP : s → ℕ → ℝ × ℝ} {eP : s ↪ P.ι}
    {cP : P.ι → ℕ → ℝ × ℝ} {εP : P.ι → ℕ → ℝ} (hP : P.IsRescalingTree zP (T.w c₁) φ eP cP εP)
    {i₀ : s} (hi₀ : zP i₀ = fun ν ↦ q c₁ (χ ν)) {p : s → ℕ → ℂ}
    (hzP : ∀ i ≠ i₀, zP i = fun ν ↦ Rd c (χ ν) (p i ν))
    (hp : ∀ i ≠ i₀, Tendsto (fun ν ↦ ‖Rd c₁ (χ (φ ν)) (p i (φ ν))‖) atTop atTop)
    {y : P.ι} (hy : y ∉ range eP) {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : ∀ b, P.parent b = Option.some y → P.w b ≠ w') {r : ℕ → ℂ}
    (hr : ∀ᶠ ν in atTop, Rd c (χ (φ ν)) (r ν) = cP y (φ ν) + εP y (φ ν) • w ν) :
    Tendsto (fun ν ↦ ‖Rd c₁ (χ (φ ν)) (r ν)‖) atTop atTop := by
  obtain ⟨δ', hδ', hiff⟩ := h.exists_tendsto_norm_atTop_iff hT hL hc
  have hδ'' : ∀ᶠ ν in atTop, 0 < δ' (χ (φ ν)) := hχφ.tendsto_atTop.eventually hδ'
  -- Along `χ ∘ φ`, the equivalence of `exists_tendsto_norm_atTop_iff`, for points indexed by the
  -- steps of the subsequence and extended to all steps.
  have key (t : ℕ → ℂ) (ht : Tendsto (fun ν ↦ Rd c (χ (φ ν)) (t ν)) atTop (𝓝 (T.w c₁))) :
      Tendsto (fun ν ↦ ‖Rd c₁ (χ (φ ν)) (t ν)‖) atTop atTop ↔
        Tendsto (fun ν ↦ ‖(δ' (χ (φ ν)))⁻¹ • (Rd c (χ (φ ν)) (t ν) - q c₁ (χ (φ ν)))‖) atTop
          atTop := by
    have hext (ν : ℕ) : extend (fun ν ↦ χ (φ ν)) t (fun _ ↦ 0) (χ (φ ν)) = t ν :=
      hχφ.injective.extend_apply t _ ν
    have H := hiff (l := map (fun ν ↦ χ (φ ν)) atTop) hχφ.tendsto_atTop
      (p := extend (fun ν ↦ χ (φ ν)) t (fun _ ↦ 0))
      (by simpa only [tendsto_map'_iff, comp_def, hext] using ht)
    simp only [tendsto_map'_iff, comp_def, hext] at H
    refine H.trans (tendsto_congr' (hδ''.mono fun ν hν ↦ ?_))
    dsimp only
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hν.le, inv_mul_eq_div]
  -- The points other than `zP i₀` are far from it at the scale `δ' ∘ χ`.
  have hδ (i : s) (hi : i ≠ i₀) :
      Tendsto (fun ν ↦ ‖((δ' ∘ χ) (φ ν))⁻¹ • (zP i (φ ν) - zP i₀ (φ ν))‖) atTop atTop := by
    have ht := hP.tendsto_apply i
    rw [hzP i hi] at ht
    simpa only [hzP i hi, hi₀, comp_apply] using (key _ ht).1 (hp i hi)
  have hfar := hP.tendsto_norm_smul_center_add_smul_sub_apply hδ hy hw hw'
  refine (key r ((hP.tendsto_center_add_smul hy hw).congr' (hr.mono fun ν hν ↦ hν.symm))).2
    (hfar.congr' (hr.mono fun ν hν ↦ ?_))
  simp only [hν, hi₀, comp_apply]

/-- **The merge step at a sphere component, with all its children.** Let `L` be a limit of the
components `v ν`, let the children `k` of `v ν` have points `y k ν` on `v ν`, read through `g ν`,
and trees `S k` with spheres `V k`, let `T`, with spheres `u`, be a tree of `L`, and let `Φ` be a
sequence of indices. These are the data of the first alternative of
`Trajectory.exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const`, along `Φ`:

* a tree `R` with spheres `U` that are attached, smooth and `σ.J L.b₀`-holomorphic, whose root
  sphere is `L.w₀`, or, when `L.w₀` is constant, takes its value `L.w₀ ∞` at `∞` (so that it
  takes that value at `∞` in either case), on which every level with a constant sphere has at
  least two children, and whose non-constant spheres correspond one to one, with the same maps,
  to the non-constant spheres `u` and those of all the trees `S k`;
* readings `Rd` and centres `q` of the levels of `T`, given by trees of `L` at its bubbling
  points in the two charts (`SphereBubbleTreeLimit.IsLevelReadings`);
* a set `D` of levels of `T` that go into `R` through `ιT` with their spheres, a level of `T`
  outside `D` being its root and `L.w₀` then being constant, and embeddings `ιK k` through which
  every tree `S k` is a full subtree of `R` with its spheres
  (`BubbleLevelTree.IsFullSubtreeEmbedding`), such that every level of `R` is `ιT c`, `ιK k j`,
  or lies in a set `G` of constant levels with one choice of witnesses along `Φ`
  (`BubbleLevelTree.IsConstRescaledLevelsAcross`, relating distinct sources by the relation that
  always holds): each level of `G` is the image of a level other than a leaf of a tree `Q` of
  rescaled differences, whose levels other than its leaves go into `R` with their parents and a
  constant sphere, and whose points come from one source (`BubbleLevelTree.IsMergedLevelPoint`):
  a level `c` of `T`, the points being the readings `Rd c ν (y k ν)` and the centres `q c'` of
  the children `c'` of `c`. -/
structure AllChildrenMerge (L : SphereBubbleTreeLimit e δ η x v g) {κ : Type}
    (y : κ → ℕ → OnePoint ℂ) (S : κ → BubbleLevelTree 0) (V : ∀ k, (S k).ι → OnePoint ℂ → M)
    (T : BubbleLevelTree 0) (u : T.ι → OnePoint ℂ → M) (Φ : ℕ → ℕ) where
  /-- The merged tree. -/
  R : BubbleLevelTree 0
  /-- The spheres of the merged tree. -/
  U : R.ι → OnePoint ℂ → M
  root_U : U R.root = L.w₀ ∨ (∀ z z', L.w₀ z = L.w₀ z') ∧ U R.root ∞ = L.w₀ ∞
  isStablePseudoholomorphic : R.IsStablePseudoholomorphic (σ.J L.b₀) U (L.w₀ ∞)
  hasSameSpheres : HasSameSpheres U (Sum.elim u (Sigma.uncurry V))
  /-- The readings of the levels of `T`. -/
  Rd : T.ι → ℕ → OnePoint ℂ → ℝ × ℝ
  /-- The centres of the levels of `T`. -/
  q : T.ι → ℕ → ℝ × ℝ
  isLevelReadings : L.IsLevelReadings T u Rd q
  /-- The levels of `T` that go into the merged tree. -/
  D : Set T.ι
  /-- The embedding of the levels of `D` into the merged tree. -/
  ιT : D ↪ R.ι
  /-- The embeddings of the trees of all the children into the merged tree. -/
  ιK : ∀ k, (S k).ι ↪ R.ι
  U_ιT : ∀ c, U (ιT c) = u c
  of_notMem_D : ∀ c ∉ D, c = T.root ∧ ∀ z z', L.w₀ z = L.w₀ z'
  isFullSubtreeEmbedding_ιK : ∀ k, R.IsFullSubtreeEmbedding U (S k) (V k) (ιK k)
  /-- The constant levels of the merged tree. -/
  G : Set R.ι
  /-- Every level of the merged tree is a level of `T`, of a tree `S k`, or in `G`. -/
  levels : ∀ X, (∃ c, ιT c = X) ∨ (∃ k j, ιK k j = X) ∨ X ∈ G
  /-- One choice of witnesses for the levels of `G`, whose points come from the levels of `T`. -/
  isConstRescaledLevelsAcross : R.IsConstRescaledLevelsAcross U Φ (T.IsMergedLevelPoint y Rd q)
    (fun _ _ _ ↦ True) (fun _ _ _ _ _ _ _ _ ↦ True) G

end SymplecticGeometry.Floer.Trajectory.SphereBubbleTreeLimit

namespace SymplecticGeometry.Floer.Trajectory

open TauCeti NodalGluing BubbleLevelTree
open scoped Manifold TauCeti.ComplexManifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  {ω : SmoothTwoForm I M} {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (σ : JHSimplex ω n)
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)}

/-- **A sphere component's limit, merged with the trees of all its children.** There is a
positive function `δ₀` on the simplex with the following property. Let `x ν` be trajectories,
`a ν` a sphere component with distinct children `b k ν`, for `k` in a finite type, `g ν` Möbius
maps, `g' k ν` parametrizations of the children sending `∞` to their nodes toward `a ν`, along
which the children tend to `v k` at these nodes, and `L` a limit of the reparametrized components
`a ν`, for `η < δ₀ L.b₀`, that does not bubble at `∞`. Let `y k ν` be the point of the child
`b k ν` on `a ν`, read through `g ν`, which eventually lies in the open unit disc of the affine
chart, and let each child `k` come with a tree `S k` of attached spheres `V k` whose root sphere
takes the value `v k` at `∞`, on which every level with a constant sphere has at least two
children, and whose spheres are smooth and `σ.J L.b₀`-holomorphic. Let `T`, with spheres `u`, be a
tree of `L` with its trees at the bubbling points (`SphereBubbleTreeLimit.IsBubbleLevelTreeOf`),
and let `Ψ` be a strictly increasing sequence of indices.

Then, along a subsequence `Ψ ∘ φ` of `Ψ`, one of the following holds:

* the data `SphereBubbleTreeLimit.AllChildrenMerge` of the merge step along `Ψ ∘ φ`: a tree `R`
  of attached, smooth and `σ.J L.b₀`-holomorphic spheres `U`, whose root sphere takes the value
  `L.w₀ ∞` at `∞`, on which every level with a constant sphere has at least two children, whose
  non-constant spheres correspond one to one, with the same maps, to the non-constant spheres `u`
  and those of all the trees `S k`, with an account of where each level of `R` comes from. So,
  for every function `f` on maps `OnePoint ℂ → M`, with values in an additive commutative monoid,
  that vanishes on constant maps, the sum of `f` over the spheres `U` is its sum over the spheres
  `u` plus its sum over the spheres of all the trees `S k`;
* every sphere `u c` and every sphere of every tree `S k` is constant, and so, for every such
  `f`, its sum over the spheres `u` plus its sum over the spheres of all the trees `S k` is
  `0`.

All of this is about the given sequences: the readings and centres `Rd`, `q` of these data are
given by trees of `L` itself at its bubbling points, and only the subsequence `Ψ ∘ φ` of `Ψ`
along which the trees of rescaled differences are taken is new. So a merge step for one component
can refine the subsequence chosen for another (`Ψ = id` gives a subsequence of the whole sequence).

For the energy, `SphereBubbleTreeLimit.IsBubbleLevelTreeOf.sum_energy` turns the sum over the
spheres `u` into `L.totalEnergy`, the energy of `L.w₀` plus the masses of the bubbling points
of both charts of `L`. -/
theorem exists_pos_forall_exists_strictMono_bubbleLevelTree_or_forall_const {e : M → F}
    (he : ContMDiff I 𝓘(ℝ, F) 1 e) (he_inj : Injective e) :
    ∃ δ₀ : orderPolytope (Fin n) → ℝ, (∀ b, 0 < δ₀ b) ∧
      ∀ ⦃x : ℕ → Trajectory σ γx γy β⦄ ⦃a : ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄
      ⦃κ : Type⦄ [Fintype κ] ⦃b : κ → ∀ ν, {v // v ∉ range (x ν).domain.cylinders}⦄,
      (∀ ν, Injective (b · ν)) →
      (∀ k ν, (x ν).domain.parent (b k ν) = Option.some (a ν)) →
      ∀ ⦃g : ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ ν, IsPseudoholomorphic OnePoint.almostComplexStructure
        OnePoint.almostComplexStructure (g ν)) →
      ∀ ⦃g' : κ → ℕ → OnePoint ℂ ≃ₘ^(⊤ : ℕ∞)⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ OnePoint ℂ⦄,
      (∀ k ν, g' k ν ∞ = (flagPoint (x ν).domain.data ((x ν).domain.parentDart (b k ν))).2) →
      ∀ ⦃v : κ → M⦄, (∀ k, Tendsto (fun ν ↦ (x ν).sphereMap (b k ν).property (g' k ν ∞)) atTop
        (𝓝 (v k))) →
      ∀ ⦃δ η : ℝ⦄ (L : SphereBubbleTreeLimit (γx := fun _ ↦ γx) (γy := fun _ ↦ γy)
        (β := fun _ ↦ β) e δ η x a g), η < δ₀ L.b₀ → (0 : ℝ × ℝ) ∉ L.atInfty.Z →
      ∀ ⦃y : κ → ℕ → OnePoint ℂ⦄,
      (∀ k, ∀ᶠ ν in atTop, g ν (y k ν) = (x ν).domain.flagPointToward (a ν) (b k ν)) →
      (∀ k, ∀ᶠ ν in atTop, ∃ z : ℂ, ‖z‖ < 1 ∧ y k ν = z) →
      ∀ ⦃S : κ → BubbleLevelTree 0⦄ ⦃V : ∀ k, (S k).ι → OnePoint ℂ → M⦄,
      (∀ k, (S k).IsStablePseudoholomorphic (σ.J L.b₀) (V k) (v k)) →
      ∀ ⦃T : BubbleLevelTree 0⦄ ⦃u : T.ι → OnePoint ℂ → M⦄, L.IsBubbleLevelTreeOf T u →
      ∀ ⦃Ψ : ℕ → ℕ⦄, StrictMono Ψ →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        (Nonempty (L.AllChildrenMerge y S V T u (Ψ ∘ φ)) ∨
          HasSameSpheres (Empty.elim : Empty → OnePoint ℂ → M) (Sum.elim u (Sigma.uncurry V))) := by
  classical
  obtain ⟨δ₀, hδ₀, H⟩ := exists_pos_forall_exists_strictMono_bubbleLevelTree_children σ
    (γx := γx) (γy := γy) (β := β) he he_inj
  refine ⟨δ₀, hδ₀, fun x a κ _ b hb hab g hg g' hg' v hv δ η L hη hL0 y hy hdisc S V hV
    T u hT Ψ hΨ ↦ ?_⟩
  -- Trees of `L` at its bubbling points.
  choose SA fA hTA using fun z : L.affine.bubblingZ ↦ hT.exists_affine z.val z.property
  choose SB fB hTB using fun z : L.atInfty.bubblingZ ↦ hT.exists_atInfty z.val z.property
  -- Readings and centres of the levels of `T` for `L` itself, at every step.
  obtain ⟨Rd₀, -⟩ := T.exists_readingsAndCentres (zA := Subtype.val) (zB := Subtype.val)
    (fun z ↦ (SA z).toBubbleTreeLevels) (fun z ↦ (SB z).toBubbleTreeLevels)
    (L.injective_sumElim_sigma hL0 (SA := fun z ↦ (SA z).toBubbleLevelTree)
      (SB := fun z ↦ (SB z).toBubbleLevelTree) (fun z ↦ (fA z).injective)
      (fun z ↦ (fB z).injective) (fun z ↦ (hTA z).isFullSubtreeEmbedding.parent_eq)
      (fun z ↦ (hTB z).isFullSubtreeEmbedding.parent_eq) (fun z ↦ (hTA z).parent_root)
      (fun z ↦ (hTB z).parent_root) (fun z ↦ (hTA z).w_root) fun z ↦ (hTB z).w_root)
    (T.root_notMem_range_sumElim_sigma (S := fun z ↦ (SA z).toBubbleLevelTree)
      (S' := fun z ↦ (SB z).toBubbleLevelTree)
      (fun z ↦ (hTA z).isFullSubtreeEmbedding.parent_eq)
      (fun z ↦ (hTB z).isFullSubtreeEmbedding.parent_eq) (fun z ↦ ⟨_, (hTA z).parent_root⟩)
      fun z ↦ ⟨_, (hTB z).parent_root⟩)
    (fun z ↦ (hTA z).w_root) (fun z ↦ (hTA z).isFullSubtreeEmbedding.w_eq)
    fun z ↦ (hTB z).isFullSubtreeEmbedding.w_eq
  -- The limit along `Ψ` has the same bubbling points, and its trees are those of `L` read along
  -- `Ψ`.
  let eA := Finset.equivOfEq (L.affine.compStrictMono_bubblingZ hΨ)
  let eB := Finset.equivOfEq (L.atInfty.compStrictMono_bubblingZ hΨ)
  have hP (z : ℝ × ℝ) := IsConvergentRoot.comp_strictMono (c₀ := z) hΨ
  -- The merge of `T` and the trees of the children for the sequences read along `Ψ`, with the
  -- trees of `L` read along `Ψ`. The types of these trees depend on the limit along `Ψ`, whose
  -- data are those of `L` by definition (`SphereBubbleTreeLimit.compStrictMono`), so they are
  -- given as they are.
  obtain ⟨φ, hφ, R, U, hroot, hUs, hUJ, hUA, hstab, ι, hι, hsame, Rd', φ₁, ψ₁, hφ₁, -,
    hφeq, C, hCD, -⟩ :=
    H (x := fun ν ↦ x (Ψ ν)) (a := fun ν ↦ a (Ψ ν)) (b := fun k ν ↦ b k (Ψ ν))
      (fun ν ↦ hb (Ψ ν)) (fun k ν ↦ hab k (Ψ ν)) (g := fun ν ↦ g (Ψ ν)) (fun ν ↦ hg (Ψ ν))
      (g' := fun k ν ↦ g' k (Ψ ν)) (fun k ν ↦ hg' k (Ψ ν))
      (fun k ↦ (hv k).comp hΨ.tendsto_atTop) (L.compStrictMono hΨ)
      (by rwa [SphereBubbleTreeLimit.compStrictMono_b₀])
      (by rwa [SphereBubbleTreeLimit.compStrictMono_atInfty,
        ChartBubbleTreeLimit.compStrictMono_Z])
      (y := fun k ν ↦ y k (Ψ ν)) (fun k ↦ hΨ.tendsto_atTop.eventually (hy k))
      (fun k ↦ hΨ.tendsto_atTop.eventually (hdisc k))
      (by rwa [SphereBubbleTreeLimit.compStrictMono_b₀]) (hT.compStrictMono hΨ)
      (SA := fun z ↦ (SA (eA z)).compStrictMono hΨ (hP z.val))
      (fA := fun z ↦ fA (eA z)) (fun z ↦ (hTA (eA z)).compStrictMono hΨ)
      (SB := fun z ↦ (SB (eB z)).compStrictMono hΨ (hP z.val))
      (fB := fun z ↦ fB (eB z)) (fun z ↦ (hTB (eB z)).compStrictMono hΨ)
  simp only [SphereBubbleTreeLimit.compStrictMono_w₀, SphereBubbleTreeLimit.compStrictMono_b₀]
    at hroot hUJ hstab hCD
  rcases hstab with hstab | ⟨hone, hW, hc⟩
  · -- The readings and centres of `L`: those along `Ψ` at the steps of `Ψ`, and those for `L`
    -- itself at the other steps.
    obtain ⟨Rd, hRdΨ, hpΨ⟩ := exists_readings_extend σ Rd₀ hΨ (Rd'.comp eA.symm eB.symm)
    replace hRdΨ (c : T.ι) (m : ℕ) : Rd.R c (Ψ m) = Rd'.R c m :=
      (hRdΨ c m).trans (congrFun₂ (Rd'.comp_R _ _) c m)
    replace hpΨ (c : T.ι) (m : ℕ) : Rd.p c (Ψ m) = Rd'.p c m :=
      (hpΨ c m).trans (congrFun₂ (Rd'.comp_p _ _) c m)
    -- The points of the trees of rescaled differences of `C`, read along `Ψ ∘ φ₁`, are points
    -- at a level of `T`.
    have hZ (c : T.ι) (z : ℕ → ℝ × ℝ)
        (hz : z ∈ {z | (∃ j, z = fun ν ↦ Rd'.R c (φ₁ ν) (y j (Ψ (φ₁ ν)))) ∨
          ∃ c', T.parent c' = Option.some c ∧ z = fun ν ↦ Rd'.p c' (φ₁ ν)}) :
        ∃ z', z = (fun ν ↦ z' ((Ψ ∘ φ₁) ν)) ∧
          T.IsMergedLevelPoint y Rd.R Rd.p c z' :=
      hz.elim
        (fun ⟨j, h⟩ ↦ ⟨fun m ↦ Rd.R c m (y j m),
          h.trans (funext fun ν ↦ (congrFun (hRdΨ c (φ₁ ν)) _).symm),
          isMergedLevelPoint_iff.2 (.inl ⟨j, rfl⟩)⟩)
        fun ⟨c', hc', h⟩ ↦ ⟨Rd.p c', h.trans (funext fun ν ↦ (hpΨ c' (φ₁ ν)).symm),
          isMergedLevelPoint_iff.2 (.inr ⟨c', hc', rfl⟩)⟩
    refine ⟨φ, hφ, .inl ⟨{
      R := R
      U := U
      root_U := hroot
      isStablePseudoholomorphic := isStablePseudoholomorphic_iff.2
        ⟨⟨hUA, hroot.elim (fun h ↦ by rw [h]) And.right, ⟨hstab⟩⟩, fun X ↦ ⟨hUs X, hUJ X⟩⟩
      hasSameSpheres := hsame
      Rd := Rd.R
      q := Rd.p
      isLevelReadings := (SphereBubbleTreeLimit.isLevelReadings_def ..).2
        ⟨SA, fA, hTA, SB, fB, hTB, Rd, rfl, rfl⟩
      D := C.D
      ιT := C.ιT
      ιK := ι
      U_ιT := C.sphere_ιT
      of_notMem_D := hCD
      isFullSubtreeEmbedding_ιK := hι
      G := ⋃ k, range (C.ιP k)
      levels := fun X ↦ ?_
      isConstRescaledLevelsAcross := ?_ }⟩⟩
    · -- Each level of `R` is a level of `T`, of a tree `S k`, or a constant level of a tree of
      -- rescaled differences of `C`.
      rcases C.exists_eq X with ⟨c, rfl⟩ | ⟨k, j, rfl⟩ | ⟨k, x, rfl⟩
      · exact .inl ⟨c, rfl⟩
      · exact .inr (.inl ⟨k, j, rfl⟩)
      · exact .inr (.inr (mem_iUnion.2 ⟨k, x, rfl⟩))
    · -- The one choice of witnesses of `C` for these levels, whose points are read along
      -- `Ψ ∘ φ₁`; `hZ` lifts each of these points. The relation is `True`, so the simpler
      -- predicate suffices.
      subst hφeq
      exact isConstRescaledLevelsAcross_true_iff.2
        (C.isConstRescaledLevelsAcross_iUnion_range_ιP.isConstRescaledLevels.of_comp
          (hΨ.comp hφ₁).injective injective_id hZ fun _ _ _ _ ↦ trivial)
  · -- The merged tree is a single level with the constant sphere `L.w₀`, so every sphere is
    -- constant.
    refine ⟨φ, hφ, .inr ((hasSameSpheres_of_forall_const isEmptyElim fun X ↦
      ⟨L.w₀ ∞, ?_⟩).trans hsame)⟩
    rw [hone X, hW]
    exact funext fun z ↦ hc z ∞

end SymplecticGeometry.Floer.Trajectory

end
