/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.DoubleDisc
public import SymplecticGeometry.AlgebraicTopology.Homotopy.Hurewicz.RiemannSphere
public import SymplecticGeometry.AlgebraicTopology.Singular.Cubical.CubePair
public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.SquareClass
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.SquarePairSphere
import SymplecticGeometry.Topology.Compactification.OnePoint.Inversion

/-!
# The class of two squares that agree off a disc

Read the unit square `I × I` as the square `[0, 1] × [0, 1]` of `ℂ` through `(s, t) ↦ s + t i`
(`SymplecticGeometry.complexUnitSquare`). Let `c c' : SingularCube X 2` agree off a closed disc
`closedBall z r` that lies in the open unit square, and let `f f' : ℂ → X` be continuous on the
disc, with `c = f ∘ (s, t) ↦ s + t i` and `c' = f' ∘ (s, t) ↦ s + t i` over the disc. The two
squares agree on the boundary of `I²`, so `orderedChain c - orderedChain c'` is a cycle, with class
`SymplecticGeometry.cubePairHomologyClass c c'` in `H₂(X; ℤ)`. This file shows that this class
is a spherical class: that of the doubled disc `SymplecticGeometry.doubledDisc` of `f'` and `f`,
with `c'` on the disc and `c` on its image under the inversion in the circle
(`SymplecticGeometry.cubePairHomologyClass_eq_sphericalClass_doubledDisc`). Equivalently it is
minus the spherical class of the doubled disc of `f` and `f'`
(`SymplecticGeometry.cubePairHomologyClass_eq_neg_sphericalClass_doubledDisc`). For squares that
agree off finitely many pairwise disjoint closed discs, the class is the sum of the spherical
classes of the doubled discs
(`SymplecticGeometry.cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc`).

**Proof.** Extend `c` and `c'` to maps `F F' : ℂ → X` by projecting `ℂ` onto the closed square;
they agree off the disc. Let `v` be the doubled disc of `F` and `F'`, and let
`ι : ℂ → OnePoint ℂ` be the inversion in the circle on the disc, sending `z` to `∞`, and the
identity off it; on the disc it is the inversion of the Riemann sphere in that circle
(`SymplecticGeometry.onePointInversion`), so it is continuous. Off the open disc, push the point
`p` along the segment (`AffineMap.lineMap`) to its inverse in both squares, and keep `F`
(resp. `F'`) on the disc. This homotopy keeps the two squares equal on the boundary of `I²`, and
ends at `v ∘ j ∘ (s, t) ↦ s + t i` and `v ∘ ι ∘ (s, t) ↦ s + t i`, where `j` is the inclusion
`ℂ → OnePoint ℂ`; so the two pairs have the same class
(`SymplecticGeometry.cubePairHomologyClass_eq_of_homotopy`). By naturality
(`SymplecticGeometry.singularHomologyMap_cubePairHomologyClass`) the class of the end pair is the
image under `v` of the class of `(j ∘ ·, ι ∘ ·)` in the Riemann sphere. The second square misses
`z`, so that class is minus the fundamental class
(`SymplecticGeometry.cubePairHomologyClass_comp_complexUnitSquare_eq_neg_complexFundamentalClass`),
whose image under `v` is the spherical class of `v`
(`SymplecticGeometry.coe_sphericalClass_eq_mapFundamentalClass`). Exchanging the two squares gives
the form with `c'` on the disc. For finitely many discs, change `c` into `c'` one disc at a
time, and add up the classes of the consecutive pairs
(`SymplecticGeometry.cubePairHomologyClass_add_cubePairHomologyClass`).

**Sign.** The square `(s, t) ↦ s + t i` preserves the orientation and the inversion reverses it,
so in the doubled disc of `f` and `f'` the square `c'` carries the opposite orientation. Even so,
the class of the pair is minus the class of that sphere, because of Tau Ceti's orientation
convention for cubes, which `SymplecticGeometry.homologyπ_orderedCycleOfCube_complexUnitSquare`
explains. So the class of `(c, c')` is a spherical class with no sign only when `c'` is on the
disc.

## Main results

* `SymplecticGeometry.cubePairHomologyClass_eq_neg_sphericalClass_doubledDisc`: the class of
  `(c, c')` is minus the spherical class of the doubled disc with `c` on the disc.
* `SymplecticGeometry.cubePairHomologyClass_eq_sphericalClass_doubledDisc`: it is the spherical
  class of the doubled disc with `c'` on the disc.
* `SymplecticGeometry.cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc`: for squares that
  agree off finitely many disjoint discs, the class is the sum of the spherical classes of the
  doubled discs, each with `c'` on its disc.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (homotopy invariance) and
  Section 3.3 (fundamental classes).
-/

public section

noncomputable section

open AlgebraicTopology CategoryTheory EuclideanGeometry Metric OnePoint Set TauCeti
open scoped Topology unitInterval

namespace SymplecticGeometry

variable {X : Type} [TopologicalSpace X]

/-! ### Extending a square to `ℂ` -/

/-- The projection of `ℂ` onto the closed unit square, read as a point of `I²`: real and
imaginary parts clamped to `[0, 1]`. -/
private def squareProj (p : ℂ) : I^(Fin 2) :=
  fun i ↦ projIcc 0 1 zero_le_one (if i = 0 then p.re else p.im)

private theorem continuous_squareProj : Continuous squareProj := by
  refine continuous_pi fun i ↦ continuous_projIcc.comp ?_
  by_cases hi : i = 0 <;> simp only [hi, ↓reduceIte] <;> fun_prop

private theorem squareProj_complexUnitSquare (v : I^(Fin 2)) :
    squareProj (complexUnitSquare v) = v := by
  funext i
  rw [squareProj, complexUnitSquare_apply]
  fin_cases i <;> simp

/-- The projection is the identity on the open unit square. -/
private theorem complexUnitSquare_squareProj {p : ℂ} (hp : p ∈ openSquare) :
    complexUnitSquare (squareProj p) = p := by
  rw [mem_openSquare_iff] at hp
  rw [complexUnitSquare_apply]
  apply Complex.ext <;>
    simp [squareProj, projIcc_of_mem _ ⟨hp.1.1.le, hp.1.2.le⟩,
      projIcc_of_mem _ ⟨hp.2.1.le, hp.2.2.le⟩]

/-- Off the open unit square, the projection lands on the boundary of `I²`. -/
private theorem squareProj_mem_boundary {p : ℂ} (hp : p ∉ openSquare) :
    squareProj p ∈ Cube.boundary (Fin 2) := by
  rw [mem_openSquare_iff] at hp
  have key : ∀ x : ℝ, ¬(0 < x ∧ x < 1) →
      projIcc (0 : ℝ) 1 zero_le_one x = 0 ∨ projIcc (0 : ℝ) 1 zero_le_one x = 1 := fun x hx ↦ by
    rcases le_or_gt x 0 with h | h
    · exact Or.inl (projIcc_of_le_left _ h)
    · exact Or.inr (projIcc_of_right_le _ (not_lt.1 fun h' ↦ hx ⟨h, h'⟩))
  by_cases hre : 0 < p.re ∧ p.re < 1
  · exact ⟨1, by simpa [squareProj] using key _ fun h ↦ hp ⟨hre, h⟩⟩
  · exact ⟨0, by simpa [squareProj] using key _ hre⟩

/-- A point of the square `(s, t) ↦ s + t i` at the projection of `p` lies off a closed set of
the open square whenever `p` does. -/
private theorem complexUnitSquare_squareProj_notMem {D : Set ℂ} (hD : D ⊆ openSquare) {p : ℂ}
    (hp : p ∉ D) : complexUnitSquare (squareProj p) ∉ D := by
  by_cases hpo : p ∈ openSquare
  · rwa [complexUnitSquare_squareProj hpo]
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, q ∈ openSquare ∧ complexUnitSquare (squareProj p) = q := ⟨_, hD h, rfl⟩
    exact complexUnitSquare_ne_of_mem_boundary hq.1 (squareProj_mem_boundary hpo) hq.2

/-! ### The deformation and the inversion of the disc -/

/-- At the time `t`, the map that is `A` on the closed disc `closedBall z r` and, off it, `B` at
the point moved the fraction `t` of the way along the segment to its inverse in the circle
`sphere z r`. -/
private def glue (z : ℂ) (r : ℝ) (A B : ℂ → X) (x : I × ℂ) : X :=
  if dist x.2 z ≤ r then A x.2 else B (AffineMap.lineMap x.2 (inversion z r x.2) (x.1 : ℝ))

private theorem continuous_glue {z : ℂ} {r : ℝ} (hr : 0 < r) {A B : ℂ → X} (hA : Continuous A)
    (hB : Continuous B) (hAB : EqOn A B (sphere z r)) : Continuous (glue z r A B) := by
  unfold glue
  refine continuous_if_le (by fun_prop) continuous_const (hA.comp continuous_snd).continuousOn
    ?_ ?_
  · rintro ⟨t, p⟩ hp
    have hpz : p ≠ z := dist_pos.1 (hr.trans_le hp)
    exact (hB.continuousAt.comp (continuousAt_snd.lineMap
      (continuousAt_const.inversion continuousAt_const continuousAt_snd hpz)
      (continuous_subtypeVal.comp continuous_fst).continuousAt)).continuousWithinAt
  · rintro ⟨t, p⟩ hp
    have hs : p ∈ sphere z r := mem_sphere.2 hp
    simp only [inversion_of_mem_sphere hs, AffineMap.lineMap_same_apply]
    exact hAB hs

omit [TopologicalSpace X] in
private theorem glue_zero (z : ℂ) (r : ℝ) (A B : ℂ → X) (p : ℂ) :
    glue z r A B (0, p) = if dist p z ≤ r then A p else B p := by
  simp [glue]

omit [TopologicalSpace X] in
private theorem glue_one (z : ℂ) (r : ℝ) (A B : ℂ → X) (p : ℂ) :
    glue z r A B (1, p) = if dist p z ≤ r then A p else B (inversion z r p) := by
  simp [glue]

omit [TopologicalSpace X] in
private theorem glue_of_lt (z : ℂ) {r : ℝ} (A B : ℂ → X) (t : I) {p : ℂ} (hp : r < dist p z) :
    glue z r A B (t, p) = B (AffineMap.lineMap p (inversion z r p) (t : ℝ)) := by
  simp [glue, hp.not_ge]

/-- The homotopy of squares `(t, w) ↦ glue z r A B (t, s + t i)`, from `c` to `e`. -/
private def glueHomotopy {z : ℂ} {r : ℝ} (hr : 0 < r) {A B : ℂ → X} (hA : Continuous A)
    (hB : Continuous B) (hAB : EqOn A B (sphere z r)) {c e : SingularCube X 2}
    (h₀ : ∀ w, glue z r A B (0, complexUnitSquare w) = c w)
    (h₁ : ∀ w, glue z r A B (1, complexUnitSquare w) = e w) : ContinuousMap.Homotopy c e where
  toFun x := glue z r A B (x.1, complexUnitSquare x.2)
  continuous_toFun := (continuous_glue hr hA hB hAB).comp
    (continuous_fst.prodMk (complexUnitSquare.continuous.comp continuous_snd))
  map_zero_left := h₀
  map_one_left := h₁

private theorem glueHomotopy_curry {z : ℂ} {r : ℝ} (hr : 0 < r) {A B : ℂ → X}
    (hA : Continuous A) (hB : Continuous B) (hAB : EqOn A B (sphere z r)) {c e : SingularCube X 2}
    (h₀ : ∀ w, glue z r A B (0, complexUnitSquare w) = c w)
    (h₁ : ∀ w, glue z r A B (1, complexUnitSquare w) = e w) (t : I) (w : I^(Fin 2)) :
    (glueHomotopy hr hA hB hAB h₀ h₁).curry t w = glue z r A B (t, complexUnitSquare w) :=
  (rfl)

/-- The map `ι : ℂ → OnePoint ℂ` that is the inversion in the circle `sphere z r` on the closed
disc, with `z ↦ ∞`, and the inclusion off the disc. -/
private def discInv (z : ℂ) {r : ℝ} (hr : 0 < r) : C(ℂ, OnePoint ℂ) :=
  ⟨fun p ↦ if dist p z ≤ r then onePointInversion z hr.ne' p else (p : OnePoint ℂ),
    continuous_if_le (by fun_prop) continuous_const
      ((onePointInversion z hr.ne').continuous.comp continuous_coe).continuousOn
      continuous_coe.continuousOn fun p hp ↦
        onePointInversion_coe_of_mem_sphere z hr.ne' (mem_sphere.2 hp)⟩

private theorem discInv_apply (z : ℂ) {r : ℝ} (hr : 0 < r) (p : ℂ) :
    discInv z hr p = if dist p z ≤ r then onePointInversion z hr.ne' p else (p : OnePoint ℂ) :=
  (rfl)

/-- The map `ι` never takes the value `z`. -/
private theorem discInv_ne_center (z : ℂ) {r : ℝ} (hr : 0 < r) (p : ℂ) :
    discInv z hr p ≠ z := by
  rw [discInv_apply]
  split_ifs with hp
  · rw [Ne, onePointInversion_eq_coe_self_iff]
    exact coe_ne_infty p
  · rw [Ne, coe_eq_coe]
    rintro rfl
    exact hp (by rw [dist_self]; exact hr.le)

/-- The doubled disc of `F` and `F'` after `ι` is `F'` on the closed disc and `F'` after the
inversion off it. -/
private theorem doubledDisc_discInv {z : ℂ} {r : ℝ} (hr : 0 < r) {F F' : ℂ → X}
    (hF : ContinuousOn F (closedBall z r)) (hF' : ContinuousOn F' (closedBall z r))
    (hFF' : EqOn F F' (sphere z r)) (p : ℂ) :
    doubledDisc z hr F F' hF hF' hFF' (discInv z hr p) =
      if dist p z ≤ r then F' p else F' (inversion z r p) := by
  rw [discInv_apply]
  split_ifs with hp
  · by_cases hpz : p = z
    · rw [hpz, onePointInversion_coe_self, doubledDisc_infty]
    · rw [onePointInversion_coe_of_ne z hr.ne' hpz, doubledDisc_coe]
      split_ifs with hq
      · have hs : p ∈ sphere z r :=
          mem_sphere.2 (le_antisymm hp ((dist_inversion_center_le_iff hr hpz).1 hq))
        rw [inversion_of_mem_sphere hs]
        exact hFF' hs
      · rw [inversion_inversion z hr.ne']
  · rw [doubledDisc_coe, ite_eq_right hp]

/-! ### The class -/

/-- The inclusion `ℂ → OnePoint ℂ`, in the form that
`cubePairHomologyClass_comp_complexUnitSquare_eq_neg_complexFundamentalClass` states. -/
private abbrev coeMap : C(ℂ, OnePoint ℂ) := ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩

private theorem coeMap_apply (p : ℂ) : coeMap p = (p : OnePoint ℂ) :=
  (rfl)

/-- The main computation, for the extensions `F F'` of the two squares to `ℂ`. -/
private theorem cubePairHomologyClass_eq_neg_aux {c c' : SingularCube X 2} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hD : closedBall z r ⊆ openSquare)
    (h : ∀ v, complexUnitSquare v ∉ closedBall z r → c v = c' v)
    (hb : EqOn c c' (Cube.boundary (Fin 2)))
    (hFF' : EqOn (c ∘ squareProj) (c' ∘ squareProj) (sphere z r)) :
    cubePairHomologyClass c c' hb =
      -(sphericalClass (doubledDisc z hr (c ∘ squareProj) (c' ∘ squareProj)
        (c.continuous.comp continuous_squareProj).continuousOn
        (c'.continuous.comp continuous_squareProj).continuousOn hFF') : _) := by
  set F : ℂ → X := c ∘ squareProj
  set F' : ℂ → X := c' ∘ squareProj
  have hF : Continuous F := c.continuous.comp continuous_squareProj
  have hF' : Continuous F' := c'.continuous.comp continuous_squareProj
  set v := doubledDisc z hr F F' hF.continuousOn hF'.continuousOn hFF'
  set sq : C(I^(Fin 2), ℂ) := complexUnitSquare
  have hsq : ∀ w, F (sq w) = c w := fun w ↦ congrArg c (squareProj_complexUnitSquare w)
  have hsq' : ∀ w, F' (sq w) = c' w := fun w ↦ congrArg c' (squareProj_complexUnitSquare w)
  -- `F` and `F'` agree off the closed disc, which the boundary of the square stays off.
  have hoff : ∀ p, r < dist p z → F p = F' p := fun p hp ↦
    h _ (complexUnitSquare_squareProj_notMem hD (fun h' ↦ (mem_closedBall.1 h').not_gt hp))
  have hbd : ∀ w ∈ Cube.boundary (Fin 2), r < dist (sq w) z := fun w hw ↦
    not_le.1 fun h' ↦ complexUnitSquare_ne_of_mem_boundary
      (mem_of_subset_of_mem hD (mem_closedBall.2 h')) hw rfl
  -- Both squares are deformed off the disc, along the segment to the inverse point.
  let H : ContinuousMap.Homotopy c (v.comp (coeMap.comp sq)) :=
    glueHomotopy hr hF hF' hFF' (fun w ↦ by
        rw [glue_zero]
        split_ifs with hw
        · exact hsq w
        · rw [← hoff _ (not_le.1 hw), hsq])
      fun w ↦ by rw [glue_one, ContinuousMap.comp_apply, ContinuousMap.comp_apply, coeMap_apply,
        doubledDisc_coe]
  let H' : ContinuousMap.Homotopy c' (v.comp ((discInv z hr).comp sq)) :=
    glueHomotopy hr hF' hF' (eqOn_refl F' _) (fun w ↦ by rw [glue_zero, ite_self, hsq'])
      fun w ↦ by rw [glue_one, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        doubledDisc_discInv]
  have hbdry : ∀ t, EqOn (H.curry t) (H'.curry t) (Cube.boundary (Fin 2)) := fun t w hw ↦ by
    simp only [H, H', glueHomotopy_curry]
    rw [glue_of_lt z _ _ t (hbd w hw), glue_of_lt z _ _ t (hbd w hw)]
  have hβ : EqOn (coeMap.comp sq) ((discInv z hr).comp sq) (Cube.boundary (Fin 2)) :=
    fun w hw ↦ by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, coeMap_apply, discInv_apply,
        ite_eq_right (hbd w hw).not_ge]
  have hβz : (z : OnePoint ℂ) ∉ range ((discInv z hr).comp sq) := by
    rintro ⟨w, hw⟩
    rw [ContinuousMap.comp_apply] at hw
    exact discInv_ne_center z hr _ hw
  have hz : z ∈ openSquare := mem_of_subset_of_mem hD (mem_closedBall_self hr.le)
  rw [cubePairHomologyClass_eq_of_homotopy H H' hbdry,
    ← singularHomologyMap_cubePairHomologyClass v hβ,
    cubePairHomologyClass_comp_complexUnitSquare_eq_neg_complexFundamentalClass hβ hz hβz,
    map_neg, coe_sphericalClass_eq_mapFundamentalClass,
    HomologicalOrientation.mapFundamentalClass_def, complexFundamentalClass_def]
  exact congrArg Neg.neg (ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).naturality
      (TopCat.ofHom v)) _).symm

/-- **Two squares that agree off a disc differ by minus the class of the doubled disc.** Read
`I²` as the unit square of `ℂ` through `(s, t) ↦ s + t i`. Let `c c' : SingularCube X 2` agree off
a closed disc `closedBall z r`, with `0 < r`, that lies in the open unit square, and let
`f f' : ℂ → X` be continuous on the disc with `c v = f (s + t i)` and `c' v = f' (s + t i)` at the
points `v = (s, t)` over the disc. Then the class in `H₂(X; ℤ)` of the cycle
`orderedChain c - orderedChain c'` is minus the spherical class of the doubled disc with `f` on the
disc and `f'` on its image under the inversion in the circle. The minus sign is Tau Ceti's
orientation convention for cubes; with `c'` on the disc the sign disappears
(`SymplecticGeometry.cubePairHomologyClass_eq_sphericalClass_doubledDisc`). -/
theorem cubePairHomologyClass_eq_neg_sphericalClass_doubledDisc {c c' : SingularCube X 2}
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hD : closedBall z r ⊆ openSquare)
    (h : ∀ v, complexUnitSquare v ∉ closedBall z r → c v = c' v)
    {f f' : ℂ → X} (hf : ContinuousOn f (closedBall z r)) (hf' : ContinuousOn f' (closedBall z r))
    (hff' : EqOn f f' (sphere z r))
    (hc : ∀ v, complexUnitSquare v ∈ closedBall z r → c v = f (complexUnitSquare v))
    (hc' : ∀ v, complexUnitSquare v ∈ closedBall z r → c' v = f' (complexUnitSquare v)) :
    cubePairHomologyClass c c' (fun w hw ↦ h w fun h' ↦
        complexUnitSquare_ne_of_mem_boundary (mem_of_subset_of_mem hD h') hw rfl) =
      -(sphericalClass (doubledDisc z hr f f' hf hf' hff') : _) := by
  have hE : ∀ p ∈ closedBall z r, complexUnitSquare (squareProj p) = p := fun p hp ↦
    complexUnitSquare_squareProj (mem_of_subset_of_mem hD hp)
  have hFf : EqOn (c ∘ squareProj) f (closedBall z r) := fun p hp ↦ by
    simpa [hE p hp] using hc (squareProj p) (by rwa [hE p hp])
  have hF'f' : EqOn (c' ∘ squareProj) f' (closedBall z r) := fun p hp ↦ by
    simpa [hE p hp] using hc' (squareProj p) (by rwa [hE p hp])
  have hFF' : EqOn (c ∘ squareProj) (c' ∘ squareProj) (sphere z r) := fun p hp ↦
    (hFf (sphere_subset_closedBall hp)).trans
      ((hff' hp).trans (hF'f' (sphere_subset_closedBall hp)).symm)
  refine (cubePairHomologyClass_eq_neg_aux hr hD h _ hFF').trans ?_
  rw [doubledDisc_congr z hr _ _ _ hf hf' hff' hFf hF'f']

/-- **Two squares that agree off a disc differ by the class of the doubled disc.** Read `I²` as
the unit square of `ℂ` through `(s, t) ↦ s + t i`. Let `c c' : SingularCube X 2` agree off a
closed disc `closedBall z r`, with `0 < r`, that lies in the open unit square, and let
`f f' : ℂ → X` be continuous on the disc with `c v = f (s + t i)` and `c' v = f' (s + t i)` at the
points `v = (s, t)` over the disc. Then the class in `H₂(X; ℤ)` of the cycle
`orderedChain c - orderedChain c'` is the spherical class of the doubled disc with `f'` on the
disc and `f` on its image under the inversion in the circle. -/
theorem cubePairHomologyClass_eq_sphericalClass_doubledDisc {c c' : SingularCube X 2}
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hD : closedBall z r ⊆ openSquare)
    (h : ∀ v, complexUnitSquare v ∉ closedBall z r → c v = c' v)
    {f f' : ℂ → X} (hf : ContinuousOn f (closedBall z r)) (hf' : ContinuousOn f' (closedBall z r))
    (hff' : EqOn f f' (sphere z r))
    (hc : ∀ v, complexUnitSquare v ∈ closedBall z r → c v = f (complexUnitSquare v))
    (hc' : ∀ v, complexUnitSquare v ∈ closedBall z r → c' v = f' (complexUnitSquare v)) :
    cubePairHomologyClass c c' (fun w hw ↦ h w fun h' ↦
        complexUnitSquare_ne_of_mem_boundary (mem_of_subset_of_mem hD h') hw rfl) =
      (sphericalClass (doubledDisc z hr f' f hf' hf hff'.symm) : _) := by
  refine neg_injective ((cubePairHomologyClass_swap _).symm.trans ?_)
  exact cubePairHomologyClass_eq_neg_sphericalClass_doubledDisc hr hD (fun v hv ↦ (h v hv).symm)
    hf' hf hff'.symm hc' hc

/-! ### Finitely many discs -/

open scoped Classical in
/-- The square that is `c'` over the closed disc `closedBall z r` and `c` off it. -/
private def replaceOnDisc (c c' : SingularCube X 2) (z : ℂ) (r : ℝ)
    (h : ∀ v, complexUnitSquare v ∈ sphere z r → c' v = c v) : SingularCube X 2 :=
  ⟨fun v ↦ if complexUnitSquare v ∈ closedBall z r then c' v else c v,
    Continuous.if (fun v hv ↦ h v (frontier_closedBall_subset_sphere
      (complexUnitSquare.continuous.frontier_preimage_subset _ hv)))
      c'.continuous c.continuous⟩

private theorem replaceOnDisc_of_mem {c c' : SingularCube X 2} {z : ℂ} {r : ℝ}
    {h : ∀ v, complexUnitSquare v ∈ sphere z r → c' v = c v} {v : I^(Fin 2)}
    (hv : complexUnitSquare v ∈ closedBall z r) : replaceOnDisc c c' z r h v = c' v := by
  simp only [replaceOnDisc, ContinuousMap.coe_mk, hv, ↓reduceIte]

private theorem replaceOnDisc_of_notMem {c c' : SingularCube X 2} {z : ℂ} {r : ℝ}
    {h : ∀ v, complexUnitSquare v ∈ sphere z r → c' v = c v} {v : I^(Fin 2)}
    (hv : complexUnitSquare v ∉ closedBall z r) : replaceOnDisc c c' z r h v = c v := by
  simp only [replaceOnDisc, ContinuousMap.coe_mk, hv, ↓reduceIte]

private theorem cubePairHomologyClass_eq_sum_aux {ι : Type*} {z : ι → ℂ}
    {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hD : ∀ i, closedBall (z i) (r i) ⊆ openSquare)
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    {f f' : ι → ℂ → X} (hf : ∀ i, ContinuousOn (f i) (closedBall (z i) (r i)))
    (hf' : ∀ i, ContinuousOn (f' i) (closedBall (z i) (r i)))
    (hff' : ∀ i, EqOn (f i) (f' i) (sphere (z i) (r i))) {c' : SingularCube X 2}
    (hc' : ∀ i v, complexUnitSquare v ∈ closedBall (z i) (r i) →
      c' v = f' i (complexUnitSquare v))
    (s : Finset ι) : ∀ (c : SingularCube X 2)
    (h : ∀ v, (∀ i ∈ s, complexUnitSquare v ∉ closedBall (z i) (r i)) → c v = c' v)
    (_ : ∀ i ∈ s, ∀ v, complexUnitSquare v ∈ closedBall (z i) (r i) →
      c v = f i (complexUnitSquare v)),
    cubePairHomologyClass c c' (fun w hw ↦ h w fun i _ h' ↦
        complexUnitSquare_ne_of_mem_boundary (mem_of_subset_of_mem (hD i) h') hw rfl) =
      ∑ i ∈ s, (sphericalClass
        (doubledDisc (z i) (hr i) (f' i) (f i) (hf' i) (hf i) (hff' i).symm) : _) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro c h _
    obtain rfl : c = c' := ContinuousMap.ext fun v ↦ h v (by simp)
    simp
  | insert j s hj ih =>
    intro c h hc
    have hS : ∀ v, complexUnitSquare v ∈ sphere (z j) (r j) → c' v = c v := fun v hv ↦ by
      have hv' := sphere_subset_closedBall hv
      rw [hc' j v hv', hc j (Finset.mem_insert_self j s) v hv', hff' j hv]
    have h₁ : ∀ v, (∀ i ∈ s, complexUnitSquare v ∉ closedBall (z i) (r i)) →
        replaceOnDisc c c' (z j) (r j) hS v = c' v := fun v hv ↦ by
      by_cases hvj : complexUnitSquare v ∈ closedBall (z j) (r j)
      · exact replaceOnDisc_of_mem hvj
      · rw [replaceOnDisc_of_notMem hvj]
        exact h v fun i hi ↦ by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hvj
          · exact hv i hi
    have hc₁ : ∀ i ∈ s, ∀ v, complexUnitSquare v ∈ closedBall (z i) (r i) →
        replaceOnDisc c c' (z j) (r j) hS v = f i (complexUnitSquare v) := fun i hi v hv ↦ by
      have hij : i ≠ j := fun hij ↦ hj (hij ▸ hi)
      rw [replaceOnDisc_of_notMem fun hvj ↦ (hdisj hij).ne_of_mem hv hvj rfl]
      exact hc i (Finset.mem_insert_of_mem hi) v hv
    have hdisc := cubePairHomologyClass_eq_sphericalClass_doubledDisc
      (c' := replaceOnDisc c c' (z j) (r j) hS) (hr j) (hD j)
      (fun v hv ↦ (replaceOnDisc_of_notMem hv).symm) (hf j) (hf' j) (hff' j)
      (hc j (Finset.mem_insert_self j s)) fun v hv ↦ by rw [replaceOnDisc_of_mem hv, hc' j v hv]
    rw [Finset.sum_insert hj, AddMemClass.coe_add, ← hdisc, ← ih _ h₁ hc₁]
    exact (cubePairHomologyClass_add_cubePairHomologyClass _ _).symm

/-- **Two squares that agree off finitely many disjoint discs differ by the sum of the classes of
the doubled discs.** Read `I²` as the unit square of `ℂ` through `(s, t) ↦ s + t i`. Let
`c c' : SingularCube X 2` agree off a finite family of pairwise disjoint closed discs
`closedBall (z i) (r i)`, with `0 < r i`, that lie in the open unit square, and let
`f i, f' i : ℂ → X` be continuous on the disc `i` with `c v = f i (s + t i)` and
`c' v = f' i (s + t i)` at the points `v = (s, t)` over it. Then the class in `H₂(X; ℤ)` of the
cycle `orderedChain c - orderedChain c'` is the sum over `i` of the spherical classes of the
doubled discs with `f' i` on the disc and `f i` on its image under the inversion in the circle. -/
theorem cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc {ι : Type*} [Fintype ι]
    {c c' : SingularCube X 2} {z : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hD : ∀ i, closedBall (z i) (r i) ⊆ openSquare)
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (h : ∀ v, (∀ i, complexUnitSquare v ∉ closedBall (z i) (r i)) → c v = c' v)
    {f f' : ι → ℂ → X} (hf : ∀ i, ContinuousOn (f i) (closedBall (z i) (r i)))
    (hf' : ∀ i, ContinuousOn (f' i) (closedBall (z i) (r i)))
    (hff' : ∀ i, EqOn (f i) (f' i) (sphere (z i) (r i)))
    (hc : ∀ i v, complexUnitSquare v ∈ closedBall (z i) (r i) → c v = f i (complexUnitSquare v))
    (hc' : ∀ i v, complexUnitSquare v ∈ closedBall (z i) (r i) →
      c' v = f' i (complexUnitSquare v)) :
    cubePairHomologyClass c c' (fun w hw ↦ h w fun i h' ↦
        complexUnitSquare_ne_of_mem_boundary (mem_of_subset_of_mem (hD i) h') hw rfl) =
      (∑ i, sphericalClass
        (doubledDisc (z i) (hr i) (f' i) (f i) (hf' i) (hf i) (hff' i).symm) : _) := by
  classical
  exact cubePairHomologyClass_eq_sum_aux hr hD hdisj hf hf' hff' hc' Finset.univ c
    (fun v hv ↦ h v fun i ↦ hv i (Finset.mem_univ i)) fun i _ ↦ hc i

end SymplecticGeometry

end
