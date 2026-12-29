/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.BubblingLimit.LevelPoint
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.MovingPoint
import SymplecticGeometry.Topology.Instances.AddCircle.Lift

/-!
# The points of a sequence of trajectories on the trees at the bubbling points of a limit

Let `h : B.ChainLimit e E₀ y hL c` exhibit the bubbling limit `B` as the limit of the trajectories
`y ν` along the levels given by the shifts `c r j ν`. At a bubbling point `z ∈ h.Z i` of a level
`i` of `B`, the shifted cylinders of the level carry the tree of spheres `h.T i z`. A level `j` of
this tree and a point `w` of the plane name, at step `ν`, the point
`(h.T i z).levelRescale j ν w` of the cylinder of the level `i`
(`TauCeti.SmoothTwoForm.BubbleTreeLevels.levelRescale`), and through
`ChainLimit.levelPoint` a point of the punctured domain of `y ν`: this is
`ChainLimit.treePoint h i z j w ν`. Since it lies in the punctured domain, it is never a
puncture.

The maps of `y ν` at these points converge to the sphere of the level `j` of the tree, off the
bubbling points of that level, both along points `w ν` that move to a limit off those bubbling
points and locally uniformly in `w` after `e`.
The maps of the tree `h.T i z` are those of `y ν` at the points of the level `i`
(`ChainLimit.u_levelPoint`), so both statements are those of `MovingPoint.lean` for this tree:
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendsto_apply_levelRescale` and
`TauCeti.SmoothTwoForm.BubbleTreeSpheres.tendstoLocallyUniformlyOn_levelRescale`.

The limits are the spheres of the trees `h.T i z`; the field `ChainLimit.hasSameSpheres_of_mem_Z`
matches the non-constant ones among them with spheres of the trees of `B`.

Off the bubbling points of their levels, these points are eventually distinct from each other and
from the points `ChainLimit.levelPoint` of the levels of `B` off their points of attachment.
On one tree this is `TauCeti.SmoothTwoForm.BubbleTreeLevels.eventually_levelRescale_ne`, since
the scales of the levels are positive from some step on. The points of a tree at `z` tend to
`z` (`TauCeti.SmoothTwoForm.BubbleTreeLevels.tendsto_levelRescale_of_isConvergentRoot`), and the
bubbling points lie in the strip `ℝ × [0, 1)`, so the points of trees at distinct bubbling points
of one level tend to distinct points of `ℝ × ℝ/ℤ`, and so do a point of a tree and the point of a
level at a point that is not a point of attachment. On distinct levels of `B`, the points are
told apart by `ChainLimit.eventually_levelPoint_ne_of_tendsto`, when the shifts of the levels of
each cylinder drift apart.

The same separation shows that a point `w` of a level `j` of a tree, off the bubbling points of
`j`, is eventually not a node of the domain of `y ν`, when no root sphere component attached at
`z` is seen at `j` at the point `w`. A node on a cylinder is the point of attachment of a root
(`ChainLimit.eventually_levelPoint_notMem_nodeSet_of_eventually_ne`). Roots on other levels of
the cylinder, or attached near points other than `z`, stay away
(`ChainLimit.eventually_cylinderCoord_attachmentPoint_ne_of_tendsto`), and the roots attached at
`z` are placed in the tree (`ChainLimit.isLevelOrNeckLimit_T`), where
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.eventually_ne_levelRescale` keeps
them away from the rescalings of `w`.

## Main definitions

* `SymplecticGeometry.Floer.BubblingLimit.ChainLimit.treePoint`: the point of `y ν` that
  corresponds to the point `w` on the sphere of the level `j` of the tree at the bubbling point
  `z` of the level `i` of `B`.

## Main results

* `ChainLimit.tendsto_u_treePoint`: for points `w ν → w'` with `w'` off the bubbling points of
  the level `j`, the maps of the `y ν` at the points of `w ν` tend to the sphere of the level `j`
  at `w'`.
* `ChainLimit.tendstoLocallyUniformlyOn_u_treePoint`: after `e`, they do so locally uniformly in
  `w` off those bubbling points.
* `ChainLimit.eventually_treePoint_ne_treePoint`: the points of distinct levels and points of one
  tree, off the bubbling points of their levels, are eventually distinct.
* `ChainLimit.eventually_treePoint_ne_treePoint_of_ne`,
  `ChainLimit.eventually_treePoint_ne_treePoint_of_level_ne`: the points of the trees at distinct
  bubbling points of one level, or on distinct levels of `B`, are eventually distinct.
* `ChainLimit.eventually_treePoint_ne_levelPoint`,
  `ChainLimit.eventually_treePoint_ne_levelPoint_of_level_ne`: the points of a tree are eventually
  not the points of the level off its points of attachment, nor those of another level.
* `ChainLimit.eventually_treePoint_notMem_nodeSet`: the point of `w` on a level `j` of a tree,
  off the bubbling points of `j` and the points where roots attached at `z` are seen at `j`, is
  eventually not a node.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the rescalings attached to the components of a limit stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open Filter OnePoint Topology TauCeti NodalGluing
open Complex (equivRealProdCLM)

namespace SymplecticGeometry.Floer.BubblingLimit.ChainLimit

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M]
  {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {F : Type*}
  [NormedAddCommGroup F] {e : M → F} {E₀ : ℝ} {y : ℕ → Trajectory σ γx γy β} {L : ℕ}
  {hL : ∀ ν, (y ν).domain.length = L} {K : Fin (L + 1) → ℕ} {c : ∀ r, Fin (K r + 1) → ℕ → ℝ}
  {B : BubblingLimit σ γx γy β}

/-- The point of the trajectory `y ν` that corresponds to the point `w` on the sphere of the level
`j` of the tree `h.T i z` at the bubbling point `z` of the level `i` of `B`: the point of the
level `i` (`ChainLimit.levelPoint`) at the rescaling `(h.T i z).levelRescale j ν w` of `w`. It is
a point of the punctured domain of `y ν`. -/
noncomputable def treePoint (h : B.ChainLimit e E₀ y hL c) (i : Fin (B.k + 1)) (z : h.Z i)
    (j : (h.T i z).ι) (w : ℝ × ℝ) (ν : ℕ) : (y ν).domain.punctured :=
  h.levelPoint i ((h.T i z).levelRescale j ν w) ν

variable (h : B.ChainLimit e E₀ y hL c)

theorem treePoint_def (i : Fin (B.k + 1)) (z : h.Z i) (j : (h.T i z).ι) (w : ℝ × ℝ) (ν : ℕ) :
    h.treePoint i z j w ν = h.levelPoint i ((h.T i z).levelRescale j ν w) ν :=
  (rfl)

/-- The cylindrical coordinates of the point of `w` on the level `j` of the tree at `z` are those
of the rescaled point `(h.T i z).levelRescale j ν w`, shifted by `c (lev i) ν` in `s`. -/
@[simp]
theorem cylinderCoord_treePoint (i : Fin (B.k + 1)) (z : h.Z i) (j : (h.T i z).ι) (w : ℝ × ℝ)
    (ν : ℕ) :
    (y ν).domain.cylinderCoord (h.treePoint i z j w ν) =
      (c (h.lev i).1 (h.lev i).2 ν + ((h.T i z).levelRescale j ν w).1,
        (((h.T i z).levelRescale j ν w).2 : AddCircle (1 : ℝ))) := by
  rw [treePoint_def, cylinderCoord_levelPoint]

/-- At the point of `w` on the level `j` of the tree at `z`, a family of curves read along the
cylinders of `y ν` takes the value of the curve of the cylinder that carries the level `lev i`,
at the shifted coordinate `c (lev i) ν + ((h.T i z).levelRescale j ν w).1`. -/
@[simp]
theorem alongCylinders_treePoint {X : Type*} {ν : ℕ}
    (f : Fin ((y ν).domain.length + 1) → ℝ → X) (i : Fin (B.k + 1)) (z : h.Z i)
    (j : (h.T i z).ι) (w : ℝ × ℝ) :
    (y ν).domain.alongCylinders f (h.treePoint i z j w ν) =
      f (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
        (c (h.lev i).1 (h.lev i).2 ν + ((h.T i z).levelRescale j ν w).1) := by
  rw [treePoint_def, alongCylinders_levelPoint]

/-- The map of `y ν` at the point of `w` on the level `j` of the tree at `z` is the map of the
cylinder of the level `lev i` at the shifted rescaled point. -/
@[simp]
theorem u_treePoint (i : Fin (B.k + 1)) (z : h.Z i) (j : (h.T i z).ι) (w : ℝ × ℝ) (ν : ℕ) :
    (y ν).u (h.treePoint i z j w ν) =
      (y ν).cylinderMap (Fin.cast (congrArg (· + 1) (hL ν).symm) (h.lev i).1)
        (c (h.lev i).1 (h.lev i).2 ν + ((h.T i z).levelRescale j ν w).1,
          ((h.T i z).levelRescale j ν w).2) := by
  rw [treePoint_def, u_levelPoint]

/-- **The maps converge at moving points of a level of a tree.** Let `e` be inducing, and let
`w ν → w'` be points of the plane with `w'` not a bubbling point of the level `j` of the tree
`h.T i z` at the bubbling point `z` of the level `i` of `B`. Then the maps of the `y ν` at the
points of `w ν` on the level `j` tend to the sphere of the level `j` at `w'`, read in `ℂ` through
`Complex.equivRealProdCLM`. -/
theorem tendsto_u_treePoint (he : IsInducing e) {i : Fin (B.k + 1)} {z : h.Z i}
    {j : (h.T i z).ι} {w : ℕ → ℝ × ℝ} {w' : ℝ × ℝ} (hw : Tendsto w atTop (𝓝 w'))
    (hw' : w' ∉ (h.T i z).Z j) :
    Tendsto (fun ν ↦ (y ν).u (h.treePoint i z j (w ν) ν)) atTop
      (𝓝 ((h.T i z).sphere j (equivRealProdCLM.symm w'))) := by
  simp only [u_treePoint]
  exact (h.T i z).tendsto_apply_levelRescale he j hw hw'

/-- **The maps converge locally uniformly on a level of a tree.** After `e`, the maps
`w ↦ (y ν).u (h.treePoint i z j w ν)` converge to the sphere `w ↦ (h.T i z).sphere j w` of the
level `j` of the tree at `z`, `w` read in `ℂ` through `Complex.equivRealProdCLM`, locally
uniformly off the bubbling points of the level `j`. -/
theorem tendstoLocallyUniformlyOn_u_treePoint (i : Fin (B.k + 1)) (z : h.Z i)
    (j : (h.T i z).ι) :
    TendstoLocallyUniformlyOn (fun ν w ↦ e ((y ν).u (h.treePoint i z j w ν)))
      (fun w ↦ e ((h.T i z).sphere j (equivRealProdCLM.symm w))) atTop (↑((h.T i z).Z j))ᶜ := by
  simp only [u_treePoint]
  exact (h.T i z).tendstoLocallyUniformlyOn_levelRescale j

/-! ### The points of the trees are eventually distinct -/

/-- **The points of one tree are eventually distinct.** For distinct pairs `(j, w)` and
`(j', w')` of a level of the tree `h.T i z` and a point that is not a bubbling point of that
level, the points of `w` on the level `j` and of `w'` on the level `j'` are eventually
distinct. -/
theorem eventually_treePoint_ne_treePoint {i : Fin (B.k + 1)} {z : h.Z i} {j j' : (h.T i z).ι}
    {w w' : ℝ × ℝ} (hne : (j, w) ≠ (j', w')) (hw : w ∉ (h.T i z).Z j)
    (hw' : w' ∉ (h.T i z).Z j') :
    ∀ᶠ ν in atTop, h.treePoint i z j w ν ≠ h.treePoint i z j' w' ν :=
  h.eventually_levelPoint_ne_levelPoint_of_eventually_ne
    ((h.T i z).tendsto_levelRescale_of_isConvergentRoot j w)
    ((h.T i z).tendsto_levelRescale_of_isConvergentRoot j' w')
    ((h.T i z).eventually_levelRescale_ne
      (fun k ↦ ((h.T i z).prop k).eventually_pos.mono fun _ hε ↦ hε.ne') hne hw hw')

/-- **The points of the trees at distinct bubbling points of one level are eventually
distinct.** For distinct bubbling points `z ≠ z'` of the level `i` of `B`, levels `j` of the tree
at `z` and `j'` of the tree at `z'`, and all points `w` and `w'`, the point of `w` on the level
`j` and that of `w'` on the level `j'` are eventually distinct: they tend to `z` and `z'`, which
lie in the strip `ℝ × [0, 1)` and so differ in `ℝ × ℝ/ℤ`. -/
theorem eventually_treePoint_ne_treePoint_of_ne {i : Fin (B.k + 1)} {z z' : h.Z i}
    (hzz' : z ≠ z') (j : (h.T i z).ι) (j' : (h.T i z').ι) (w w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.treePoint i z j w ν ≠ h.treePoint i z' j' w' ν := by
  refine h.eventually_levelPoint_ne_levelPoint_of_tendsto
    ((h.T i z).tendsto_levelRescale_of_isConvergentRoot j w)
    ((h.T i z').tendsto_levelRescale_of_isConvergentRoot j' w') fun e ↦ hzz' (Subtype.ext ?_)
  have hI : ∀ x : h.Z i, x.val.2 ∈ Set.Ico (0 : ℝ) (0 + 1) := fun x ↦ by
    rw [zero_add]
    exact (Set.mem_prod.1 (h.subset_univ_prod_Ico i (Finset.mem_union_left _ x.property))).2
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
  exact Prod.ext h₁ ((AddCircle.coe_eq_coe_iff_of_mem_Ico (hI z) (hI z')).1 h₂)

/-- **The points of a tree are eventually not those of the level.** If the image of `p` in
`ℝ × ℝ/ℤ` is not a point of attachment of the level `i` of `B`, then for every level `j` of the
tree at a bubbling point `z` of the level `i` and every point `w`, the point of `w` on the level
`j` and the point of `p` on the level `i` are eventually distinct: the first tends to `z`, whose
image in `ℝ × ℝ/ℤ` is a point of attachment. -/
theorem eventually_treePoint_ne_levelPoint {i : Fin (B.k + 1)} {p : ℝ × ℝ}
    (hp : (p.1, (p.2 : AddCircle (1 : ℝ))) ∉ B.Z i) (z : h.Z i) (j : (h.T i z).ι)
    (w : ℝ × ℝ) : ∀ᶠ ν in atTop, h.treePoint i z j w ν ≠ h.levelPoint i p ν := by
  refine h.eventually_levelPoint_ne_levelPoint_of_tendsto
    ((h.T i z).tendsto_levelRescale_of_isConvergentRoot j w)
    (tendsto_const_nhds (x := p)) fun e ↦ hp ?_
  rw [← e, h.Z_eq i]
  exact Finset.mem_image_of_mem _ (Finset.mem_union_left _ z.property)

/-- **The points of trees on distinct levels are eventually distinct.** If on each cylinder the
shifts of the levels drift apart, then for distinct levels `i ≠ i'` of `B`, bubbling points `z`
of `i` and `z'` of `i'`, levels `j` and `j'` of the trees at `z` and `z'`, and all points `w` and
`w'`, the point of `w` on the level `j` and that of `w'` on the level `j'` are eventually
distinct. -/
theorem eventually_treePoint_ne_treePoint_of_level_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i i' : Fin (B.k + 1)} (hii' : i ≠ i') (z : h.Z i) (z' : h.Z i') (j : (h.T i z).ι)
    (j' : (h.T i' z').ι) (w w' : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.treePoint i z j w ν ≠ h.treePoint i' z' j' w' ν :=
  h.eventually_levelPoint_ne_of_tendsto hc hii'
    ((h.T i z).tendsto_levelRescale_of_isConvergentRoot j w)
    ((h.T i' z').tendsto_levelRescale_of_isConvergentRoot j' w')

/-- **The points of a tree are eventually not those of another level.** If on each cylinder the
shifts of the levels drift apart, then for distinct levels `i ≠ i'` of `B`, every level `j` of
the tree at a bubbling point `z` of `i`, and all points `w` and `p`, the point of `w` on the
level `j` and the point of `p` on the level `i'` are eventually distinct. -/
theorem eventually_treePoint_ne_levelPoint_of_level_ne
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i i' : Fin (B.k + 1)} (hii' : i ≠ i') (z : h.Z i) (j : (h.T i z).ι) (w p : ℝ × ℝ) :
    ∀ᶠ ν in atTop, h.treePoint i z j w ν ≠ h.levelPoint i' p ν :=
  h.eventually_levelPoint_ne_of_tendsto hc hii'
    ((h.T i z).tendsto_levelRescale_of_isConvergentRoot j w)
    tendsto_const_nhds

/-! ### The points of the trees are eventually not nodes -/

/-- **The points of a level of a tree are eventually not nodes.** Let the shifts of the levels
drift apart on each cylinder. Let `w` be a point of a level `j` of the tree `h.T i z` at a
bubbling point `z` of the level `i` of `B`, not a bubbling point of `j`, and let no root sphere
component attached at `z` be seen at `j` at the point `w`: for every root `a` on the level `i`
and all points `Y ν → z` that give the shifted coordinates of its point of attachment, it is not
the case that the readings of `Y ν` at `j` tend to `w` and that the value at `∞` of the limit of
`a` is the value at `w` of the sphere of `j`. Then eventually the point of `w` on the level `j`
is not a node of the domain of `y ν`.

A node on the cylinder of the level `i` is the point of attachment of a root. The roots on other
levels, or attached near other points, stay away since the points of the tree tend to `z`; the
roots attached at `z` are placed in the tree (`ChainLimit.isLevelOrNeckLimit_T`), and
`TauCeti.SmoothTwoForm.BubbleTreeLevels.IsLevelOrNeckLimit.eventually_ne_levelRescale` keeps
them away from the rescalings of `w`. -/
theorem eventually_treePoint_notMem_nodeSet
    (hc : ∀ r (j j' : Fin (K r + 1)), j < j' → Tendsto (fun ν ↦ c r j' ν - c r j ν) atTop atTop)
    {i : Fin (B.k + 1)} {z : h.Z i} {j : (h.T i z).ι} {w : ℝ × ℝ} (hw : w ∉ (h.T i z).Z j)
    (hroot : ∀ a : Fin h.spheres.k, h.spheres.p a = none → h.spheres.i a = i →
      ∀ Y : ℕ → ℝ × ℝ,
        (∀ ν, OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (h.spheres.f ν a)) =
          (c (h.lev i).1 (h.lev i).2 ν + (Y ν).1, ((Y ν).2 : AddCircle (1 : ℝ)))) →
        Tendsto Y atTop (𝓝 z.val) →
        ¬ (Tendsto (fun ν ↦ (h.T i z).levelCoord j ν (Y ν)) atTop (𝓝 w) ∧
          (h.spheres.L a).w₀ ∞ = (h.T i z).sphere j (equivRealProdCLM.symm w))) :
    ∀ᶠ ν in atTop, (h.treePoint i z j w ν : GluedCurve (y ν).domain.data) ∉
      nodeSet (y ν).domain.data := by
  have hlr := (h.T i z).tendsto_levelRescale_of_isConvergentRoot j w
  simp only [treePoint_def]
  refine h.eventually_levelPoint_notMem_nodeSet_of_eventually_ne fun a ha hr ↦ ?_
  by_cases hz : h.spheres.i a = i ∧
      (h.spheres.s₀ a, h.spheres.t₀ a) = (z.val.1, (z.val.2 : AddCircle (1 : ℝ)))
  · -- A root attached at `z` is placed in the tree, away from the rescalings of `w`.
    obtain ⟨hai, hst⟩ := hz
    obtain ⟨hs, ht⟩ := Prod.mk_inj.1 hst
    have hfst : Tendsto (fun ν ↦ (OnePoint.cylinderCoord
        ((y ν).domain.attachmentPoint (h.spheres.f ν a))).1 - c (h.lev i).1 (h.lev i).2 ν)
        atTop (𝓝 z.val.1) := by
      rw [← hs, ← hai]
      exact h.spheres.tendsto_attachmentPoint_fst a
    have hsnd := h.spheres.tendsto_attachmentPoint_snd a
    rw [ht] at hsnd
    obtain ⟨τ, hτ, hτz⟩ := AddCircle.exists_coe_eq_tendsto_of_tendsto hsnd
    set Y : ℕ → ℝ × ℝ := fun ν ↦ ((OnePoint.cylinderCoord
      ((y ν).domain.attachmentPoint (h.spheres.f ν a))).1 - c (h.lev i).1 (h.lev i).2 ν, τ ν)
    have hY (ν : ℕ) : OnePoint.cylinderCoord ((y ν).domain.attachmentPoint (h.spheres.f ν a)) =
        (c (h.lev i).1 (h.lev i).2 ν + (Y ν).1, ((Y ν).2 : AddCircle (1 : ℝ))) :=
      Prod.ext (by simp only [Y]; ring) (hτ ν).symm
    have hYz : Tendsto Y atTop (𝓝 z.val) := hfst.prodMk_nhds hτz
    have hne := (h.isLevelOrNeckLimit_T i z a ha hai Y hY hYz).eventually_ne_levelRescale
      (fun k ↦ ((h.T i z).prop k).eventually_pos.mono fun _ hε ↦ hε.ne') hw
      (hroot a ha hai Y hY hYz)
    filter_upwards [h.eventually_levelPoint_ne_levelPoint_of_eventually_ne (i := i) hYz hlr hne]
      with ν hν heq
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ((hY ν).symm.trans heq)
    exact hν (h.levelPoint_eq_levelPoint_iff.2 ⟨add_left_cancel h₁, h₂⟩)
  · -- Any other root on the cylinder is attached away from `z` or on another level.
    exact h.eventually_cylinderCoord_attachmentPoint_ne_of_tendsto hc hlr hr
      fun hai hst ↦ hz ⟨hai, hst⟩

end SymplecticGeometry.Floer.BubblingLimit.ChainLimit

end
