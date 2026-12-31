/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.Forest
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereBubbleTree.ReadingsAndCentres
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.SphereComponentTrees

/-!
# The points of the sphere components on the ghost levels

Let `S : SymplecticGeometry.Floer.Trajectory.SphereComponentLimits e δ y c τ` be the limits of the
sphere components of the trajectories `y ν`, with trees of levels `S.S d`. A ghost level of a
merged tree (`BubbleLevelTree.IsConstRescaledLevel`) is read through a source
`⟨d, s⟩ : Trajectory.MergedTreeSource S.S` and through centres `c ν` and scales `ε ν` of the
level, which that predicate gives only as existentials and which are therefore taken here as
arguments. A point `w` of the plane names, at step `ν`, the rescaled point `c ν + ε ν • w`, and
through it a point of the component `S.f ν d`, `S.ghostLevelPoint ⟨d, s⟩ c ε w ν`:

* for `s = none`, the rescaled point is read in the chart at `∞` and carried to the component by
  `S.g ν d`;
* for `s = some (c₀, Rd, q)`, the source carries only the readings `Rd c₀ ν` of the level `c₀`
  (`Trajectory.MergedTreeSource`), so the point of the Riemann sphere is a point of `ℂ` whose
  reading `Rd c₀ ν` is the rescaled point, chosen by `Function.invFunOn`, and carried to the
  component by `S.g ν d`.

For the readings of a `BubbleLevelTree.ReadingsAndCentres` of `S.S d`, such as those that
`SphereBubbleTreeLimit.IsLevelReadings` allows, the chosen point is explicit: at the root of
`S.S d` the reading is the affine chart, at the image `fA z i` of a level of a tree at a bubbling
point of the affine chart it is the level coordinate of the affine chart, and at an image
`fB z i` for the chart at `∞` the level coordinate of the chart at `∞`. So the point is the
rescaled point itself, its rescaling `levelRescale` at `i`, or the inverse of that rescaling,
which is the rescaling read in the chart at `∞`, as in `SphereComponentTreePoints.lean`, when it
is not `0`.

## Main results

* `SphereComponentLimits.ghostLevelPoint`: the point of a ghost level, with its unfolding lemmas
  `ghostLevelPoint_none` and `ghostLevelPoint_some`.
* `SphereComponentLimits.apply_symm_ghostLevelPoint_some`: for `s = some (c₀, Rd, q)`, the
  reading of the point is the rescaled point, whenever that is the reading of a point of `ℂ`.
* `SphereComponentLimits.ghostLevelPoint_some_eq`: the point for readings injective on `ℂ`.
* `SphereComponentLimits.ghostLevelPoint_some_root`, `ghostLevelPoint_some_fA`,
  `ghostLevelPoint_some_fB` and `ghostLevelPoint_some_fB_of_ne_zero`: the point for the readings
  of a `ReadingsAndCentres`.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  Chapter 5, the Möbius transformations attached to the components of a limit stable map.
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10, for Floer trajectories and their limits.
-/

public section

open TauCeti
open Complex (equivRealProdCLM)
open OnePoint (invChart affineChart)
open scoped Manifold OnePoint

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [NormedAddCommGroup F]

namespace SymplecticGeometry.Floer.Trajectory.SphereComponentLimits

variable [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M} {n : ℕ} {σ : JHSimplex ω n}
  {γx : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH 0 t)) 1}
  {γy : periodicSolutions (fun t ↦ ω.hamiltonianVectorField (-σ.vertexH (Fin.last n) t)) 1}
  {β : CylinderClass (periodicSolutionLoop γy) (periodicSolutionLoop γx)} {e : M → F} {δ : ℝ}
  {y : ℕ → Trajectory σ γx γy β} {N : ℕ} {c : ∀ ν, Fin N → Fin ((y ν).domain.length + 1)}
  {τ : ℕ → Fin N → ℝ} (S : SphereComponentLimits e δ y c τ)

/-- **The point of a ghost level.** For a source `⟨d, s⟩` of the points of the merged trees of
the trees `S.S`, centres `c ν` and scales `ε ν` of a level, and a point `w` of the plane, the point
of the component `S.f ν d` at step `ν` named by the rescaled point `c ν + ε ν • w`: through
`S.g ν d`, the point of the Riemann sphere that the rescaled point is in the chart at `∞` if
`s = none`, and, if `s = some (c₀, Rd, q)`, a point of `ℂ` whose reading `Rd c₀ ν` is the
rescaled point when there is one, chosen by `Function.invFunOn` on the points of `ℂ`.

The choice for `s = some (c₀, Rd, q)` never takes `∞` when a point of `ℂ` has the same reading.
So for the readings of a `BubbleLevelTree.ReadingsAndCentres` at an image `fB z i` of a level of a
tree at a bubbling point of the chart at `∞`, where the reading sends `↑0` and `∞` to the same
point, at a step at which the rescaling at `i` of the rescaled point is `0` the point is `↑0`, not
the node `∞` (`ghostLevelPoint_some_fB`). -/
noncomputable def ghostLevelPoint (s : MergedTreeSource S.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) : OnePoint ℂ :=
  S.g ν s.1 (s.2.elim (invChart.symm (equivRealProdCLM.symm (c ν + ε ν • w))) fun r ↦
    Function.invFunOn (r.2.1 r.1 ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w))

theorem ghostLevelPoint_def (s : MergedTreeSource S.S) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ)
    (w : ℝ × ℝ) (ν : ℕ) :
    S.ghostLevelPoint s c ε w ν =
      S.g ν s.1 (s.2.elim (invChart.symm (equivRealProdCLM.symm (c ν + ε ν • w))) fun r ↦
        Function.invFunOn (r.2.1 r.1 ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w)) :=
  (rfl)

/-- For the source `⟨d, none⟩`, the point of a ghost level is the rescaled point `c ν + ε ν • w`,
read in the chart at `∞` and carried to `S.f ν d` by `S.g ν d`. -/
@[simp]
theorem ghostLevelPoint_none (d : Fin S.k) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    S.ghostLevelPoint ⟨d, none⟩ c ε w ν =
      S.g ν d (invChart.symm (equivRealProdCLM.symm (c ν + ε ν • w))) :=
  (rfl)

/-- For the source `⟨d, some (c₀, Rd, q)⟩`, the point of a ghost level is `S.g ν d` of the point
that `Function.invFunOn` picks on the points of `ℂ` for the reading `Rd c₀ ν` at the rescaled
point `c ν + ε ν • w`. -/
@[simp]
theorem ghostLevelPoint_some (d : Fin S.k) (c₀ : (S.S d).ι)
    (Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ) (q : (S.S d).ι → ℕ → ℝ × ℝ) (c : ℕ → ℝ × ℝ)
    (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ c ε w ν =
      S.g ν d (Function.invFunOn (Rd c₀ ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) (c ν + ε ν • w)) :=
  (rfl)

/-- **The reading of the point of a ghost level.** For the source `⟨d, some (c₀, Rd, q)⟩`, if the
rescaled point `c ν + ε ν • w` is the reading `Rd c₀ ν` of some point of `ℂ`, then it is the
reading of the point of the ghost level, taken back to the Riemann sphere by `(S.g ν d).symm`. -/
theorem apply_symm_ghostLevelPoint_some {d : Fin S.k} {c₀ : (S.S d).ι}
    {Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} (q : (S.S d).ι → ℕ → ℝ × ℝ) {c : ℕ → ℝ × ℝ}
    {ε : ℕ → ℝ} {w : ℝ × ℝ} {ν : ℕ} (h : ∃ y : ℂ, Rd c₀ ν y = c ν + ε ν • w) :
    Rd c₀ ν ((S.g ν d).symm (S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ c ε w ν)) =
      c ν + ε ν • w := by
  obtain ⟨y, hy⟩ := h
  rw [ghostLevelPoint_some, Diffeomorph.symm_apply_apply]
  exact Function.invFunOn_eq ⟨y, Set.mem_range_self y, hy⟩

/-- **The point of a ghost level for readings injective on `ℂ`.** For the source
`⟨d, some (c₀, Rd, q)⟩`, if the reading `Rd c₀ ν` is injective on the points of `ℂ` and sends
`x : ℂ` to the rescaled point `c ν + ε ν • w`, then the point of the ghost level is `S.g ν d x`,
whatever the reading of `∞` is. -/
theorem ghostLevelPoint_some_eq {d : Fin S.k} {c₀ : (S.S d).ι}
    {Rd : (S.S d).ι → ℕ → OnePoint ℂ → ℝ × ℝ} (q : (S.S d).ι → ℕ → ℝ × ℝ) {c : ℕ → ℝ × ℝ}
    {ε : ℕ → ℝ} {w : ℝ × ℝ} {ν : ℕ} (hinj : Function.Injective fun x : ℂ ↦ Rd c₀ ν x) {x : ℂ}
    (h : Rd c₀ ν x = c ν + ε ν • w) :
    S.ghostLevelPoint ⟨d, some (c₀, Rd, q)⟩ c ε w ν = S.g ν d x := by
  have hinj' : Set.InjOn (Rd c₀ ν) (Set.range ((↑) : ℂ → OnePoint ℂ)) := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    exact congrArg _ (hinj hab)
  rw [ghostLevelPoint_some, ← h, hinj'.leftInvOn_invFunOn (Set.mem_range_self x)]

/-! ### The points of the ghost levels for readings and centres -/

variable {A B : Type*} {Ks Kt : ℕ → ℝ × ℝ → M → ℝ} {J₀ : SmoothAlmostComplexStructure I M}
  {uA uB : ℕ → ℝ × ℝ → M} {zA : A → ℝ × ℝ} {zB : B → ℝ × ℝ}
  {PA : A → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop} {PB : B → (ℕ → ℝ × ℝ) → (ℕ → ℝ) → ℝ × ℝ → Prop}
  {s₀A : A → ℕ → ℝ × ℝ} {ε₀A : A → ℕ → ℝ} {s₀B : B → ℕ → ℝ × ℝ} {ε₀B : B → ℕ → ℝ}
  {mA : A → ℝ} {mB : B → ℝ} {d : Fin S.k}
  {SA : (z : A) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uA (PA z) (s₀A z) (ε₀A z) (zA z)
    (mA z)}
  {fA : ∀ z, (SA z).ι → (S.S d).ι}
  {SB : (z : B) → SmoothTwoForm.BubbleTreeLevels ω Ks Kt J₀ e uB (PB z) (s₀B z) (ε₀B z) (zB z)
    (mB z)}
  {fB : ∀ z, (SB z).ι → (S.S d).ι}

/-- **The point of a ghost level at the root.** For readings `D.R` of a
`BubbleLevelTree.ReadingsAndCentres` of the tree `S.S d`, such as those that
`SphereBubbleTreeLimit.IsLevelReadings` allows, and the source at the root of `S.S d`, the point
of a ghost level is the rescaled point `c ν + ε ν • w` itself, as a point of `ℂ`, carried to
`S.f ν d` by `S.g ν d`: the reading at the root is the affine chart. -/
theorem ghostLevelPoint_some_root (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ) (ν : ℕ) :
    S.ghostLevelPoint ⟨d, some ((S.S d).root, D.R, q)⟩ c ε w ν =
      S.g ν d (equivRealProdCLM.symm (c ν + ε ν • w)) := by
  refine S.ghostLevelPoint_some_eq q (fun z z' h ↦ ?_) ?_
  · simp only [D.R_root, OnePoint.affineChart_coe] at h
    exact equivRealProdCLM.injective h
  · rw [D.R_root, OnePoint.affineChart_coe, ContinuousLinearEquiv.apply_symm_apply]

/-- **The point of a ghost level at a level of a tree at a bubbling point of the affine chart.**
For readings `D.R` of a `BubbleLevelTree.ReadingsAndCentres` of the tree `S.S d`, and the source
at the image `fA z i` of a level `i` of the tree `SA z`, at a step `ν` at which the composed scale
of `i` is not zero, the point of a ghost level is the rescaling at `i`
(`SmoothTwoForm.BubbleTreeLevels.levelRescale`) of the rescaled point `c ν + ε ν • w`, as a point
of `ℂ`, carried to `S.f ν d` by `S.g ν d`. -/
theorem ghostLevelPoint_some_fA (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : A) (i : (SA z).ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    {ν : ℕ} (hn : (SA z).ε i ν * (SA z).ε' i ν ≠ 0) :
    S.ghostLevelPoint ⟨d, some (fA z i, D.R, q)⟩ c ε w ν =
      S.g ν d (equivRealProdCLM.symm ((SA z).levelRescale i ν (c ν + ε ν • w))) := by
  refine S.ghostLevelPoint_some_eq q (fun x x' h ↦ ?_) ?_
  · simp only [D.R_fA, OnePoint.affineChart_coe] at h
    exact equivRealProdCLM.injective ((SA z).levelCoord_injective hn h)
  · rw [D.R_fA, OnePoint.affineChart_coe, ContinuousLinearEquiv.apply_symm_apply,
      (SA z).levelCoord_levelRescale hn]

/-- **The point of a ghost level at a level of a tree at a bubbling point of the chart at `∞`.**
For readings `D.R` of a `BubbleLevelTree.ReadingsAndCentres` of the tree `S.S d`, and the source
at the image `fB z i` of a level `i` of the tree `SB z`, at a step `ν` at which the composed scale
of `i` is not zero, the point of a ghost level is the inverse in `ℂ` of the rescaling at `i` of
the rescaled point `c ν + ε ν • w`, carried to `S.f ν d` by `S.g ν d`. Where that rescaling is
`0`, this is the point `↑0`, with the convention `0⁻¹ = 0`, and not the node `∞`. -/
theorem ghostLevelPoint_some_fB (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : B) (i : (SB z).ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    {ν : ℕ} (hn : (SB z).ε i ν * (SB z).ε' i ν ≠ 0) :
    S.ghostLevelPoint ⟨d, some (fB z i, D.R, q)⟩ c ε w ν =
      S.g ν d ↑(equivRealProdCLM.symm ((SB z).levelRescale i ν (c ν + ε ν • w)))⁻¹ := by
  refine S.ghostLevelPoint_some_eq q (fun x x' h ↦ ?_) ?_
  · simp only [D.R_fB, OnePoint.invChart_coe] at h
    exact inv_injective (equivRealProdCLM.injective ((SB z).levelCoord_injective hn h))
  · rw [D.R_fB, OnePoint.invChart_coe, inv_inv, ContinuousLinearEquiv.apply_symm_apply,
      (SB z).levelCoord_levelRescale hn]

/-- **The point of a ghost level at a level of a tree at a bubbling point of the chart at `∞`,
read in that chart.** For readings `D.R` of a `BubbleLevelTree.ReadingsAndCentres` of the tree
`S.S d`, and the source at the image `fB z i` of a level `i` of the tree `SB z`, at a step `ν` at
which the composed scale of `i` is not zero and the rescaling at `i` of the rescaled point
`c ν + ε ν • w` is not `0`, the point of a ghost level is that rescaling read in the chart at `∞`,
carried to `S.f ν d` by `S.g ν d`. -/
theorem ghostLevelPoint_some_fB_of_ne_zero (D : (S.S d).ReadingsAndCentres SA fA SB fB)
    (q : (S.S d).ι → ℕ → ℝ × ℝ) (z : B) (i : (SB z).ι) (c : ℕ → ℝ × ℝ) (ε : ℕ → ℝ) (w : ℝ × ℝ)
    {ν : ℕ} (hn : (SB z).ε i ν * (SB z).ε' i ν ≠ 0)
    (h0 : (SB z).levelRescale i ν (c ν + ε ν • w) ≠ 0) :
    S.ghostLevelPoint ⟨d, some (fB z i, D.R, q)⟩ c ε w ν =
      S.g ν d
        (invChart.symm (equivRealProdCLM.symm ((SB z).levelRescale i ν (c ν + ε ν • w)))) := by
  have h0' : equivRealProdCLM.symm ((SB z).levelRescale i ν (c ν + ε ν • w)) ≠ 0 :=
    (map_ne_zero_iff _ equivRealProdCLM.symm.injective).2 h0
  rw [OnePoint.invChart_symm_of_ne_zero h0', S.ghostLevelPoint_some_fB D q z i c ε w hn]

end SymplecticGeometry.Floer.Trajectory.SphereComponentLimits

end
