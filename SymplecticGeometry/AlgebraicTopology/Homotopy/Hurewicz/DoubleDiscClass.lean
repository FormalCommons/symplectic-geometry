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
public import SymplecticGeometry.Topology.Compactification.OnePoint.Affine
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

The same holds, with the same signs, when `I × I` is read as the rectangle `u + [0, L] × [0, 1]`
of `ℂ`, for `L > 0`, through `(s, t) ↦ u + L s + t i` (`SymplecticGeometry.complexRectangle`),
and the discs lie in the open rectangle: the theorems with the suffix `_complexRectangle`. The
discs stay round in the coordinates of `ℂ`, so they are ellipses in those of `I × I` when
`L ≠ 1`, and the unit-square statements do not apply to them. The unit-square theorems are the
case `u = 0`, `L = 1`.

**Proof.** The rectangle square is `A ∘ (s, t) ↦ s + t i` for the affine homeomorphism
`A : p ↦ u + L re p + (im p) i` of `ℂ` (`SymplecticGeometry.complexReStretch`). Extend `c` and
`c'` to maps `F F' : ℂ → X` through `A⁻¹` and the clamp of `ℂ` onto the closed unit square
(`SymplecticGeometry.projUnitSquare`); they agree off the disc. Let `v` be the doubled disc of
`F` and `F'`, and let
`ι : ℂ → OnePoint ℂ` be the inversion in the circle on the disc, sending `z` to `∞`, and the
identity off it; on the disc it is the inversion of the Riemann sphere in that circle
(`SymplecticGeometry.onePointInversion`), so it is continuous. Off the open disc, push the point
`p` along the segment (`AffineMap.lineMap`) to its inverse in both squares, and keep `F`
(resp. `F'`) on the disc. This homotopy keeps the two squares equal on the boundary of `I²`, and
ends at `v ∘ j ∘ A ∘ (s, t) ↦ s + t i` and `v ∘ ι ∘ A ∘ (s, t) ↦ s + t i`, where `j` is the
inclusion `ℂ → OnePoint ℂ`; so the two pairs have the same class
(`SymplecticGeometry.cubePairHomologyClass_eq_of_homotopy`). Write `Φ` for the extension of `A`
to the Riemann sphere, so that `j ∘ A = Φ ∘ j`. By naturality
(`SymplecticGeometry.singularHomologyMap_cubePairHomologyClass`) the class of the end pair is the
image under `v ∘ Φ` of the class of `(j ∘ ·, Φ⁻¹ ∘ ι ∘ A ∘ ·)` in the Riemann sphere. The second
square misses `A⁻¹ z`, so that class is minus the fundamental class
(`SymplecticGeometry.cubePairHomologyClass_comp_complexUnitSquare_eq_neg_complexFundamentalClass`),
whose image under `v ∘ Φ` is the spherical class of `v ∘ Φ`
(`SymplecticGeometry.coe_sphericalClass_eq_mapFundamentalClass`). Since `Φ` is homotopic to the
identity (`SymplecticGeometry.homotopicRel_onePointCongr_complexReStretch`), this is the
spherical class of `v` (`SymplecticGeometry.sphericalClass_comp_of_homotopic_id`). Exchanging the
two squares gives the form with `c'` on the disc. For finitely many discs, change `c` into `c'`
one disc at a time, and add up the classes of the consecutive pairs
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
* `SymplecticGeometry.cubePairHomologyClass_eq_neg_sphericalClass_doubledDisc_complexRectangle`,
  `SymplecticGeometry.cubePairHomologyClass_eq_sphericalClass_doubledDisc_complexRectangle`,
  `SymplecticGeometry.cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc_complexRectangle`:
  the same for squares read through the rectangle `(s, t) ↦ u + L s + t i`.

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

/-! ### The rectangle square -/

/-- The singular square `(s, t) ↦ u + L s + t i` of `ℂ`, which reads `I × I` as the rectangle
`u + [0, L] × [0, 1]` of `ℂ`, with the first coordinate along the real axis. -/
def complexRectangle (u : ℂ) (L : ℝ) : SingularCube (TopCat.of ℂ) 2 :=
  ⟨fun v ↦ u + ((L * v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I, by fun_prop⟩

@[simp]
theorem complexRectangle_apply (u : ℂ) (L : ℝ) (v : I^(Fin 2)) :
    complexRectangle u L v = u + ((L * v 0 : ℝ) : ℂ) + ((v 1 : ℝ) : ℂ) * Complex.I :=
  (rfl)

/-- The rectangle `u + [0, 1] × [0, 1]` for `u = 0` is the unit square. -/
@[simp]
theorem complexRectangle_zero_one : complexRectangle 0 1 = complexUnitSquare := by
  ext v
  rw [complexRectangle_apply, complexUnitSquare_apply]
  simp

/-- The rectangle square is the unit square followed by the stretch `p ↦ u + L re p + (im p) i`. -/
theorem complexReStretch_complexUnitSquare (u : ℂ) {L : ℝ} (hL : L ≠ 0) (v : I^(Fin 2)) :
    complexReStretch u hL (complexUnitSquare v) = complexRectangle u L v := by
  rw [complexReStretch_apply, complexUnitSquare_apply, complexRectangle_apply]
  simp

/-- For `L > 0`, the square `(s, t) ↦ u + L s + t i` sends the boundary of `I²` off every point
of the open rectangle `(re u, re u + L) × (im u, im u + 1)`. -/
theorem complexRectangle_ne_of_mem_boundary (u : ℂ) {L : ℝ} (hL : 0 < L) {p : ℂ}
    (hp : p ∈ Ioo u.re (u.re + L) ×ℂ Ioo u.im (u.im + 1)) {v : I^(Fin 2)}
    (hv : v ∈ Cube.boundary (Fin 2)) : complexRectangle u L v ≠ p := by
  rintro rfl
  rw [← complexReStretch_complexUnitSquare u hL.ne', ← mem_preimage,
    preimage_complexReStretch_reProdIm u hL, ← coe_openSquare, SetLike.mem_coe] at hp
  exact complexUnitSquare_ne_of_mem_boundary hp hv rfl

/-! ### Extending a square to `ℂ` -/

/-- A point of the square `(s, t) ↦ s + t i` at the projection of `p` lies off a closed set of
the open square whenever `p` does. -/
private theorem complexUnitSquare_projUnitSquare_notMem {D : Set ℂ} (hD : D ⊆ openSquare) {p : ℂ}
    (hp : p ∉ D) : complexUnitSquare (projUnitSquare p) ∉ D := by
  by_cases hpo : p ∈ openSquare
  · rwa [complexUnitSquare_projUnitSquare_of_mem_openSquare hpo]
  · intro h
    obtain ⟨q, hq⟩ : ∃ q, q ∈ openSquare ∧ complexUnitSquare (projUnitSquare p) = q :=
      ⟨_, hD h, rfl⟩
    exact complexUnitSquare_ne_of_mem_boundary hq.1 (projUnitSquare_mem_boundary hpo) hq.2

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

/-- The homotopy of squares `(t, w) ↦ glue z r A B (t, sq w)`, from `c` to `e`. -/
private def glueHomotopy {z : ℂ} {r : ℝ} (hr : 0 < r) {A B : ℂ → X} (hA : Continuous A)
    (hB : Continuous B) (hAB : EqOn A B (sphere z r)) (sq : C(I^(Fin 2), ℂ))
    {c e : SingularCube X 2} (h₀ : ∀ w, glue z r A B (0, sq w) = c w)
    (h₁ : ∀ w, glue z r A B (1, sq w) = e w) : ContinuousMap.Homotopy c e where
  toFun x := glue z r A B (x.1, sq x.2)
  continuous_toFun := (continuous_glue hr hA hB hAB).comp
    (continuous_fst.prodMk (sq.continuous.comp continuous_snd))
  map_zero_left := h₀
  map_one_left := h₁

private theorem glueHomotopy_curry {z : ℂ} {r : ℝ} (hr : 0 < r) {A B : ℂ → X}
    (hA : Continuous A) (hB : Continuous B) (hAB : EqOn A B (sphere z r)) (sq : C(I^(Fin 2), ℂ))
    {c e : SingularCube X 2} (h₀ : ∀ w, glue z r A B (0, sq w) = c w)
    (h₁ : ∀ w, glue z r A B (1, sq w) = e w) (t : I) (w : I^(Fin 2)) :
    (glueHomotopy hr hA hB hAB sq h₀ h₁).curry t w = glue z r A B (t, sq w) :=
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

omit [TopologicalSpace X] in
/-- The extension of a square to `ℂ` through `e⁻¹` and the clamp gives back the square on
`e ∘ (s, t) ↦ s + t i`. -/
private theorem comp_projUnitSquare_symm_apply (e : ℂ ≃ₜ ℂ) (c : (I^(Fin 2)) → X)
    (w : I^(Fin 2)) : (c ∘ projUnitSquare ∘ e.symm) (e (complexUnitSquare w)) = c w := by
  rw [Function.comp_apply, Function.comp_apply, Homeomorph.symm_apply_apply,
    projUnitSquare_complexUnitSquare]

/-- The boundary of the square `e ∘ (s, t) ↦ s + t i` stays off a closed disc whose preimage
under `e` lies in the open unit square. -/
private theorem lt_dist_of_mem_boundary (e : ℂ ≃ₜ ℂ) {z : ℂ} {r : ℝ}
    (hD : e ⁻¹' closedBall z r ⊆ openSquare) {w : I^(Fin 2)} (hw : w ∈ Cube.boundary (Fin 2)) :
    r < dist (e (complexUnitSquare w)) z :=
  not_le.1 fun h' ↦ complexUnitSquare_ne_of_mem_boundary
    (mem_of_subset_of_mem hD (mem_closedBall.2 h')) hw rfl

/-- The class of the end pair of the deformation: under `v ∘ Φ`, where `Φ` extends `e` to the
Riemann sphere, the pair of `I² → ℂ → OnePoint ℂ` and of `Φ⁻¹ ∘ ι ∘ e ∘ (s, t) ↦ s + t i` has
class minus the spherical class of `v`. -/
private theorem cubePairHomologyClass_comp_discInv (e : ℂ ≃ₜ ℂ)
    (he : e.onePointCongr.toContinuousMap.Homotopic (ContinuousMap.id _))
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hD : e ⁻¹' closedBall z r ⊆ openSquare) (v : C(OnePoint ℂ, X))
    (hb : EqOn ((v.comp e.onePointCongr.toContinuousMap).comp
        ((coeContinuousMap ℂ).comp complexUnitSquare))
      ((v.comp e.onePointCongr.toContinuousMap).comp
        ((e.onePointCongr.symm.toContinuousMap.comp (discInv z hr)).comp
          (e.toContinuousMap.comp complexUnitSquare))) (Cube.boundary (Fin 2))) :
    cubePairHomologyClass ℤ (Y := TopCat.of X) _ _ hb = -(sphericalClass v : _) := by
  set Φ := e.onePointCongr
  have hΦ : ∀ p : ℂ, Φ p = (e p : OnePoint ℂ) := fun p ↦ by
    simp only [Φ, Homeomorph.onePointCongr_apply, map_some]
  set β : SingularCube (OnePoint ℂ) 2 :=
    (Φ.symm.toContinuousMap.comp (discInv z hr)).comp (e.toContinuousMap.comp complexUnitSquare)
  have hβ : EqOn ((coeContinuousMap ℂ).comp complexUnitSquare) β (Cube.boundary (Fin 2)) :=
    fun w hw ↦ by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, ContinuousMap.comp_apply,
        coeContinuousMap_apply, Homeomorph.coe_toContinuousMap, discInv_apply,
        ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
        ite_eq_right (lt_dist_of_mem_boundary e hD hw).not_ge, eq_comm,
        Homeomorph.symm_apply_eq, hΦ]
  have hz : e.symm z ∈ openSquare := mem_of_subset_of_mem hD (by
    rw [mem_preimage, Homeomorph.apply_symm_apply]
    exact mem_closedBall_self hr.le)
  have hβz : ((e.symm z : ℂ) : OnePoint ℂ) ∉ range β := by
    rintro ⟨w, hw⟩
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      Homeomorph.symm_apply_eq, hΦ, Homeomorph.apply_symm_apply] at hw
    exact discInv_ne_center z hr _ hw
  rw [← singularHomologyMap_cubePairHomologyClass ℤ (Y := TopCat.of (OnePoint ℂ))
      (Z := TopCat.of X) (v.comp Φ.toContinuousMap) hβ,
    cubePairHomologyClass_comp_complexUnitSquare_eq_neg_complexFundamentalClass hβ hz hβz,
    map_neg, ← sphericalClass_comp_of_homotopic_id v he,
    coe_sphericalClass_eq_mapFundamentalClass,
    HomologicalOrientation.mapFundamentalClass_def, complexFundamentalClass_def]
  exact congrArg Neg.neg (ConcreteCategory.congr_hom
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).map uliftIntIso.hom).naturality
      (TopCat.ofHom (v.comp Φ.toContinuousMap))) _).symm

/-- The main computation, for squares read through `e ∘ (s, t) ↦ s + t i`, where `e` is a
homeomorphism of `ℂ` whose extension to the Riemann sphere is homotopic to the identity, and for
the extensions `F F'` of the two squares to `ℂ` through `e⁻¹` and the clamp onto the unit
square. -/
private theorem cubePairHomologyClass_eq_neg_aux (e : ℂ ≃ₜ ℂ)
    (he : e.onePointCongr.toContinuousMap.Homotopic (ContinuousMap.id _))
    {c c' : SingularCube X 2} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hD : e ⁻¹' closedBall z r ⊆ openSquare)
    (h : ∀ v, e (complexUnitSquare v) ∉ closedBall z r → c v = c' v)
    (hb : EqOn c c' (Cube.boundary (Fin 2)))
    (hFF' : EqOn (c ∘ projUnitSquare ∘ e.symm) (c' ∘ projUnitSquare ∘ e.symm) (sphere z r)) :
    cubePairHomologyClass ℤ (Y := TopCat.of X) c c' hb =
      -(sphericalClass (doubledDisc z hr (c ∘ projUnitSquare ∘ e.symm)
        (c' ∘ projUnitSquare ∘ e.symm)
        (c.continuous.comp (continuous_projUnitSquare.comp e.symm.continuous)).continuousOn
        (c'.continuous.comp (continuous_projUnitSquare.comp e.symm.continuous)).continuousOn
        hFF') : _) := by
  set F : ℂ → X := c ∘ projUnitSquare ∘ e.symm
  set F' : ℂ → X := c' ∘ projUnitSquare ∘ e.symm
  have hF : Continuous F := c.continuous.comp (continuous_projUnitSquare.comp e.symm.continuous)
  have hF' : Continuous F' :=
    c'.continuous.comp (continuous_projUnitSquare.comp e.symm.continuous)
  set v := doubledDisc z hr F F' hF.continuousOn hF'.continuousOn hFF'
  set Φ := e.onePointCongr
  have hΦ : ∀ p : ℂ, Φ p = (e p : OnePoint ℂ) := fun p ↦ by
    simp only [Φ, Homeomorph.onePointCongr_apply, map_some]
  set sq : C(I^(Fin 2), ℂ) := e.toContinuousMap.comp complexUnitSquare
  have hsq₀ : ∀ w, sq w = e (complexUnitSquare w) := fun _ ↦ rfl
  have hsq : ∀ w, F (sq w) = c w := fun w ↦ by
    rw [hsq₀]; exact comp_projUnitSquare_symm_apply e c w
  have hsq' : ∀ w, F' (sq w) = c' w := fun w ↦ by
    rw [hsq₀]; exact comp_projUnitSquare_symm_apply e c' w
  -- `F` and `F'` agree off the closed disc, which the boundary of the square stays off.
  have hoff : ∀ p, r < dist p z → F p = F' p := fun p hp ↦
    h _ (complexUnitSquare_projUnitSquare_notMem hD (by
      rw [mem_preimage, Homeomorph.apply_symm_apply]
      exact fun h' ↦ (mem_closedBall.1 h').not_gt hp))
  -- Both squares are deformed off the disc, along the segment to the inverse point.
  let H : ContinuousMap.Homotopy c ((v.comp Φ.toContinuousMap).comp
      ((coeContinuousMap ℂ).comp complexUnitSquare)) :=
    glueHomotopy hr hF hF' hFF' sq (fun w ↦ by
        rw [glue_zero]
        split_ifs with hw
        · exact hsq w
        · rw [← hoff _ (not_le.1 hw), hsq])
      fun w ↦ by
        simp only [glue_one, ContinuousMap.comp_apply, coeContinuousMap_apply,
          Homeomorph.coe_toContinuousMap]
        rw [hΦ, doubledDisc_coe, hsq₀]
  let H' : ContinuousMap.Homotopy c' ((v.comp Φ.toContinuousMap).comp
      ((Φ.symm.toContinuousMap.comp (discInv z hr)).comp sq)) :=
    glueHomotopy hr hF' hF' (eqOn_refl F' _) sq (fun w ↦ by rw [glue_zero, ite_self, hsq'])
      fun w ↦ by
        simp only [glue_one, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
          Homeomorph.apply_symm_apply]
        rw [doubledDisc_discInv]
  have hbdry : ∀ t, EqOn (H.curry t) (H'.curry t) (Cube.boundary (Fin 2)) := fun t w hw ↦ by
    simp only [H, H', glueHomotopy_curry]
    rw [hsq₀, glue_of_lt z _ _ t (lt_dist_of_mem_boundary e hD hw),
      glue_of_lt z _ _ t (lt_dist_of_mem_boundary e hD hw)]
  rw [cubePairHomologyClass_eq_of_homotopy ℤ H H' hbdry]
  exact cubePairHomologyClass_comp_discInv e he hr hD v _

/-- **Two squares read through a rectangle that agree off a disc differ by minus the class of the
doubled disc.** Read `I²` as the rectangle `u + [0, L] × [0, 1]` of `ℂ`, for `L > 0`, through
`(s, t) ↦ u + L s + t i`. Let `c c' : SingularCube X 2` agree off a closed disc `closedBall z r`,
with `0 < r`, that lies in the open rectangle, and let `f f' : ℂ → X` be continuous on the disc
with `c v = f (u + L s + t i)` and `c' v = f' (u + L s + t i)` at the points `v = (s, t)` over the
disc. Then the class in `H₂(X; ℤ)` of the cycle `orderedChain c - orderedChain c'` is minus the
spherical class of the doubled disc with `f` on the disc and `f'` on its image under the
inversion in the circle. -/
theorem cubePairHomologyClass_eq_neg_sphericalClass_doubledDisc_complexRectangle
    {c c' : SingularCube X 2} {u : ℂ} {L : ℝ} (hL : 0 < L) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hD : closedBall z r ⊆ Ioo u.re (u.re + L) ×ℂ Ioo u.im (u.im + 1))
    (h : ∀ v, complexRectangle u L v ∉ closedBall z r → c v = c' v)
    {f f' : ℂ → X} (hf : ContinuousOn f (closedBall z r)) (hf' : ContinuousOn f' (closedBall z r))
    (hff' : EqOn f f' (sphere z r))
    (hc : ∀ v, complexRectangle u L v ∈ closedBall z r → c v = f (complexRectangle u L v))
    (hc' : ∀ v, complexRectangle u L v ∈ closedBall z r → c' v = f' (complexRectangle u L v)) :
    cubePairHomologyClass ℤ (Y := TopCat.of X) c c' (fun w hw ↦ h w fun h' ↦
        complexRectangle_ne_of_mem_boundary u hL (hD h') hw rfl) =
      -(sphericalClass (doubledDisc z hr f f' hf hf' hff') : _) := by
  set e := complexReStretch u hL.ne'
  have he : ∀ v, e (complexUnitSquare v) = complexRectangle u L v :=
    complexReStretch_complexUnitSquare u hL.ne'
  have hD' : e ⁻¹' closedBall z r ⊆ openSquare := fun p hp ↦ by
    rw [coe_openSquare, ← preimage_complexReStretch_reProdIm u hL]
    exact hD hp
  -- On the disc, the rectangle square undoes `projUnitSquare ∘ e⁻¹`.
  have hE : ∀ p ∈ closedBall z r, complexRectangle u L (projUnitSquare (e.symm p)) = p :=
    fun p hp ↦ by
      rw [← he, complexUnitSquare_projUnitSquare_of_mem_openSquare
        (hD' (by rwa [mem_preimage, Homeomorph.apply_symm_apply])), Homeomorph.apply_symm_apply]
  have hFf : EqOn (c ∘ projUnitSquare ∘ e.symm) f (closedBall z r) := fun p hp ↦ by
    simpa [hE p hp] using hc (projUnitSquare (e.symm p)) (by rwa [hE p hp])
  have hF'f' : EqOn (c' ∘ projUnitSquare ∘ e.symm) f' (closedBall z r) := fun p hp ↦ by
    simpa [hE p hp] using hc' (projUnitSquare (e.symm p)) (by rwa [hE p hp])
  have hFF' : EqOn (c ∘ projUnitSquare ∘ e.symm) (c' ∘ projUnitSquare ∘ e.symm) (sphere z r) :=
    fun p hp ↦ (hFf (sphere_subset_closedBall hp)).trans
      ((hff' hp).trans (hF'f' (sphere_subset_closedBall hp)).symm)
  refine (cubePairHomologyClass_eq_neg_aux e
    (homotopicRel_onePointCongr_complexReStretch u hL).homotopic hr hD'
    (fun v hv ↦ h v (he v ▸ hv)) _ hFF').trans ?_
  rw [doubledDisc_congr z hr _ _ _ hf hf' hff' hFf hF'f']

/-- **Two squares read through a rectangle that agree off a disc differ by the class of the
doubled disc.** Read `I²` as the rectangle `u + [0, L] × [0, 1]` of `ℂ`, for `L > 0`, through
`(s, t) ↦ u + L s + t i`. Let `c c' : SingularCube X 2` agree off a closed disc `closedBall z r`,
with `0 < r`, that lies in the open rectangle, and let `f f' : ℂ → X` be continuous on the disc
with `c v = f (u + L s + t i)` and `c' v = f' (u + L s + t i)` at the points `v = (s, t)` over the
disc. Then the class in `H₂(X; ℤ)` of the cycle `orderedChain c - orderedChain c'` is the
spherical class of the doubled disc with `f'` on the disc and `f` on its image under the
inversion in the circle. -/
theorem cubePairHomologyClass_eq_sphericalClass_doubledDisc_complexRectangle
    {c c' : SingularCube X 2} {u : ℂ} {L : ℝ} (hL : 0 < L) {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hD : closedBall z r ⊆ Ioo u.re (u.re + L) ×ℂ Ioo u.im (u.im + 1))
    (h : ∀ v, complexRectangle u L v ∉ closedBall z r → c v = c' v)
    {f f' : ℂ → X} (hf : ContinuousOn f (closedBall z r)) (hf' : ContinuousOn f' (closedBall z r))
    (hff' : EqOn f f' (sphere z r))
    (hc : ∀ v, complexRectangle u L v ∈ closedBall z r → c v = f (complexRectangle u L v))
    (hc' : ∀ v, complexRectangle u L v ∈ closedBall z r → c' v = f' (complexRectangle u L v)) :
    cubePairHomologyClass ℤ (Y := TopCat.of X) c c' (fun w hw ↦ h w fun h' ↦
        complexRectangle_ne_of_mem_boundary u hL (hD h') hw rfl) =
      (sphericalClass (doubledDisc z hr f' f hf' hf hff'.symm) : _) := by
  refine neg_injective ((cubePairHomologyClass_swap ℤ _).symm.trans ?_)
  exact cubePairHomologyClass_eq_neg_sphericalClass_doubledDisc_complexRectangle hL hr hD
    (fun v hv ↦ (h v hv).symm) hf' hf hff'.symm hc' hc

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
    cubePairHomologyClass ℤ (Y := TopCat.of X) c c' (fun w hw ↦ h w fun h' ↦
        complexUnitSquare_ne_of_mem_boundary (mem_of_subset_of_mem hD h') hw rfl) =
      -(sphericalClass (doubledDisc z hr f f' hf hf' hff') : _) := by
  rw [← complexRectangle_zero_one] at h hc hc'
  exact cubePairHomologyClass_eq_neg_sphericalClass_doubledDisc_complexRectangle one_pos hr
    (by simpa [coe_openSquare] using hD) h hf hf' hff' hc hc'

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
    cubePairHomologyClass ℤ (Y := TopCat.of X) c c' (fun w hw ↦ h w fun h' ↦
        complexUnitSquare_ne_of_mem_boundary (mem_of_subset_of_mem hD h') hw rfl) =
      (sphericalClass (doubledDisc z hr f' f hf' hf hff'.symm) : _) := by
  rw [← complexRectangle_zero_one] at h hc hc'
  exact cubePairHomologyClass_eq_sphericalClass_doubledDisc_complexRectangle one_pos hr
    (by simpa [coe_openSquare] using hD) h hf hf' hff' hc hc'

/-! ### Finitely many discs -/

open scoped Classical in
/-- The square that is `c'` over the closed disc `closedBall z r` and `c` off it, reading `I²` in
`ℂ` through `sq`. -/
private def replaceOnDisc (sq : C(I^(Fin 2), ℂ)) (c c' : SingularCube X 2) (z : ℂ) (r : ℝ)
    (h : ∀ v, sq v ∈ sphere z r → c' v = c v) : SingularCube X 2 :=
  ⟨fun v ↦ if sq v ∈ closedBall z r then c' v else c v,
    Continuous.if (fun v hv ↦ h v (frontier_closedBall_subset_sphere
      (sq.continuous.frontier_preimage_subset _ hv)))
      c'.continuous c.continuous⟩

private theorem replaceOnDisc_of_mem {sq : C(I^(Fin 2), ℂ)} {c c' : SingularCube X 2} {z : ℂ}
    {r : ℝ} {h : ∀ v, sq v ∈ sphere z r → c' v = c v} {v : I^(Fin 2)}
    (hv : sq v ∈ closedBall z r) : replaceOnDisc sq c c' z r h v = c' v := by
  simp only [replaceOnDisc, ContinuousMap.coe_mk, hv, ↓reduceIte]

private theorem replaceOnDisc_of_notMem {sq : C(I^(Fin 2), ℂ)} {c c' : SingularCube X 2} {z : ℂ}
    {r : ℝ} {h : ∀ v, sq v ∈ sphere z r → c' v = c v} {v : I^(Fin 2)}
    (hv : sq v ∉ closedBall z r) : replaceOnDisc sq c c' z r h v = c v := by
  simp only [replaceOnDisc, ContinuousMap.coe_mk, hv, ↓reduceIte]

private theorem cubePairHomologyClass_eq_sum_aux {u : ℂ} {L : ℝ} (hL : 0 < L) {ι : Type*}
    {z : ι → ℂ} {r : ι → ℝ} (hr : ∀ i, 0 < r i)
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Ioo u.re (u.re + L) ×ℂ Ioo u.im (u.im + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    {f f' : ι → ℂ → X} (hf : ∀ i, ContinuousOn (f i) (closedBall (z i) (r i)))
    (hf' : ∀ i, ContinuousOn (f' i) (closedBall (z i) (r i)))
    (hff' : ∀ i, EqOn (f i) (f' i) (sphere (z i) (r i))) {c' : SingularCube X 2}
    (hc' : ∀ i v, complexRectangle u L v ∈ closedBall (z i) (r i) →
      c' v = f' i (complexRectangle u L v))
    (s : Finset ι) : ∀ (c : SingularCube X 2)
    (h : ∀ v, (∀ i ∈ s, complexRectangle u L v ∉ closedBall (z i) (r i)) → c v = c' v)
    (_ : ∀ i ∈ s, ∀ v, complexRectangle u L v ∈ closedBall (z i) (r i) →
      c v = f i (complexRectangle u L v)),
    cubePairHomologyClass ℤ (Y := TopCat.of X) c c' (fun w hw ↦ h w fun i _ h' ↦
        complexRectangle_ne_of_mem_boundary u hL (hD i h') hw rfl) =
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
    have hS : ∀ v, complexRectangle u L v ∈ sphere (z j) (r j) → c' v = c v := fun v hv ↦ by
      have hv' := sphere_subset_closedBall hv
      rw [hc' j v hv', hc j (Finset.mem_insert_self j s) v hv', hff' j hv]
    have h₁ : ∀ v, (∀ i ∈ s, complexRectangle u L v ∉ closedBall (z i) (r i)) →
        replaceOnDisc (complexRectangle u L) c c' (z j) (r j) hS v = c' v := fun v hv ↦ by
      by_cases hvj : complexRectangle u L v ∈ closedBall (z j) (r j)
      · exact replaceOnDisc_of_mem hvj
      · rw [replaceOnDisc_of_notMem hvj]
        exact h v fun i hi ↦ by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hvj
          · exact hv i hi
    have hc₁ : ∀ i ∈ s, ∀ v, complexRectangle u L v ∈ closedBall (z i) (r i) →
        replaceOnDisc (complexRectangle u L) c c' (z j) (r j) hS v =
          f i (complexRectangle u L v) := fun i hi v hv ↦ by
      have hij : i ≠ j := fun hij ↦ hj (hij ▸ hi)
      rw [replaceOnDisc_of_notMem fun hvj ↦ (hdisj hij).ne_of_mem hv hvj rfl]
      exact hc i (Finset.mem_insert_of_mem hi) v hv
    have hdisc := cubePairHomologyClass_eq_sphericalClass_doubledDisc_complexRectangle
      (c' := replaceOnDisc (complexRectangle u L) c c' (z j) (r j) hS) hL (hr j) (hD j)
      (fun v hv ↦ (replaceOnDisc_of_notMem hv).symm) (hf j) (hf' j) (hff' j)
      (hc j (Finset.mem_insert_self j s)) fun v hv ↦ by rw [replaceOnDisc_of_mem hv, hc' j v hv]
    rw [Finset.sum_insert hj, AddMemClass.coe_add, ← hdisc, ← ih _ h₁ hc₁]
    exact (cubePairHomologyClass_add_cubePairHomologyClass ℤ _ _).symm

/-- **Two squares read through a rectangle that agree off finitely many disjoint discs differ by
the sum of the classes of the doubled discs.** Read `I²` as the rectangle `u + [0, L] × [0, 1]`
of `ℂ`, for `L > 0`, through `(s, t) ↦ u + L s + t i`. Let `c c' : SingularCube X 2` agree off a
finite family of pairwise disjoint closed discs `closedBall (z i) (r i)`, with `0 < r i`, that lie
in the open rectangle, and let `f i, f' i : ℂ → X` be continuous on the disc `i` with
`c v = f i (u + L s + t i)` and `c' v = f' i (u + L s + t i)` at the points `v = (s, t)` over it.
Then the class in `H₂(X; ℤ)` of the cycle `orderedChain c - orderedChain c'` is the sum over `i`
of the spherical classes of the doubled discs with `f' i` on the disc and `f i` on its image
under the inversion in the circle. -/
theorem cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc_complexRectangle {ι : Type*}
    [Fintype ι] {c c' : SingularCube X 2} {u : ℂ} {L : ℝ} (hL : 0 < L) {z : ι → ℂ} {r : ι → ℝ}
    (hr : ∀ i, 0 < r i)
    (hD : ∀ i, closedBall (z i) (r i) ⊆ Ioo u.re (u.re + L) ×ℂ Ioo u.im (u.im + 1))
    (hdisj : Pairwise fun i j ↦ Disjoint (closedBall (z i) (r i)) (closedBall (z j) (r j)))
    (h : ∀ v, (∀ i, complexRectangle u L v ∉ closedBall (z i) (r i)) → c v = c' v)
    {f f' : ι → ℂ → X} (hf : ∀ i, ContinuousOn (f i) (closedBall (z i) (r i)))
    (hf' : ∀ i, ContinuousOn (f' i) (closedBall (z i) (r i)))
    (hff' : ∀ i, EqOn (f i) (f' i) (sphere (z i) (r i)))
    (hc : ∀ i v, complexRectangle u L v ∈ closedBall (z i) (r i) →
      c v = f i (complexRectangle u L v))
    (hc' : ∀ i v, complexRectangle u L v ∈ closedBall (z i) (r i) →
      c' v = f' i (complexRectangle u L v)) :
    cubePairHomologyClass ℤ (Y := TopCat.of X) c c' (fun w hw ↦ h w fun i h' ↦
        complexRectangle_ne_of_mem_boundary u hL (hD i h') hw rfl) =
      (∑ i, sphericalClass
        (doubledDisc (z i) (hr i) (f' i) (f i) (hf' i) (hf i) (hff' i).symm) : _) := by
  classical
  exact cubePairHomologyClass_eq_sum_aux hL hr hD hdisj hf hf' hff' hc' Finset.univ c
    (fun v hv ↦ h v fun i ↦ hv i (Finset.mem_univ i)) fun i _ ↦ hc i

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
    cubePairHomologyClass ℤ (Y := TopCat.of X) c c' (fun w hw ↦ h w fun i h' ↦
        complexUnitSquare_ne_of_mem_boundary (mem_of_subset_of_mem (hD i) h') hw rfl) =
      (∑ i, sphericalClass
        (doubledDisc (z i) (hr i) (f' i) (f i) (hf' i) (hf i) (hff' i).symm) : _) := by
  rw [← complexRectangle_zero_one] at h hc hc'
  exact cubePairHomologyClass_eq_sum_sphericalClass_doubledDisc_complexRectangle one_pos hr
    (fun i ↦ by simpa [coe_openSquare] using hD i) hdisj h hf hf' hff' hc hc'

end SymplecticGeometry

end
