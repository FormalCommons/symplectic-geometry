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
import TauCeti.Geometry.Euclidean.Inversion
import TauCeti.Topology.Compactification.OnePoint.UnitCircleInversion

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
(`SymplecticGeometry.cubePairHomologyClass_eq_neg_sphericalClass_doubledDisc`).

**Proof.** Extend `c` and `c'` to maps `F F' : ℂ → X` by projecting `ℂ` onto the closed square;
they agree off the disc. Let `v` be the doubled disc of `F` and `F'`, and let
`ι : ℂ → OnePoint ℂ` be the inversion in the circle on the disc, sending `z` to `∞`, and the
identity off it; on the disc it is Tau Ceti's `OnePoint.unitCircleInversion` conjugated by
`w ↦ z + r w`, so it is continuous. Off the open disc, push the point `p` along the segment to
its inverse in both squares, and keep `F` (resp. `F'`) on the disc. This homotopy keeps the two
squares equal on the boundary of `I²`, and ends at `v ∘ j ∘ (s, t) ↦ s + t i` and
`v ∘ ι ∘ (s, t) ↦ s + t i`, where `j` is the inclusion `ℂ → OnePoint ℂ`; so the two pairs have
the same class
(`SymplecticGeometry.cubePairHomologyClass_eq_of_homotopy`). By naturality
(`SymplecticGeometry.singularHomologyMap_cubePairHomologyClass`) the class of the end pair is the
image under `v` of the class of `(j ∘ ·, ι ∘ ·)` in the Riemann sphere. The second square misses
`z`, so that class is minus the fundamental class
(`SymplecticGeometry.cubePairHomologyClass_comp_complexUnitSquare_eq_neg_complexFundamentalClass`),
whose image under `v` is the spherical class of `v`
(`SymplecticGeometry.coe_sphericalClass_eq_mapFundamentalClass`). Exchanging the two squares gives
the form with `c'` on the disc.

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

/-- The point `p` pushed a time `t` along the segment from `p` to its inverse in the circle
`sphere z r`. -/
private def pushInv (z : ℂ) (r : ℝ) (t : I) (p : ℂ) : ℂ :=
  p + (t : ℂ) * (inversion z r p - p)

private theorem pushInv_zero (z : ℂ) (r : ℝ) (p : ℂ) : pushInv z r 0 p = p := by
  simp [pushInv]

private theorem pushInv_one (z : ℂ) (r : ℝ) (p : ℂ) : pushInv z r 1 p = inversion z r p := by
  simp [pushInv]

/-- `A` on the closed disc and `B` composed with the pushed point off it: continuous in the time
and the point when `A` and `B` agree on the circle. -/
private theorem continuous_glue {z : ℂ} {r : ℝ} (hr : 0 < r) {A B : ℂ → X} (hA : Continuous A)
    (hB : Continuous B) (hAB : EqOn A B (sphere z r)) :
    Continuous fun x : I × ℂ ↦ if dist x.2 z ≤ r then A x.2 else B (pushInv z r x.1 x.2) := by
  refine continuous_if_le (by fun_prop) continuous_const (hA.comp continuous_snd).continuousOn
    ?_ ?_
  · rintro ⟨t, p⟩ hp
    have hpz : p ≠ z := dist_pos.1 (hr.trans_le hp)
    refine (hB.continuousAt.comp ?_).continuousWithinAt
    unfold pushInv
    have hinv : ContinuousAt (fun x : I × ℂ ↦ inversion z r x.2) (t, p) :=
      continuousAt_const.inversion continuousAt_const continuous_snd.continuousAt hpz
    fun_prop
  · rintro ⟨t, p⟩ hp
    have hs : p ∈ sphere z r := mem_sphere.2 hp
    simp only [pushInv, inversion_of_mem_sphere hs, sub_self, mul_zero, add_zero]
    exact hAB hs

/-- The inversion in the circle `sphere z r` as a map from `ℂ` to the Riemann sphere, sending the
centre to `∞`: Tau Ceti's inversion `OnePoint.unitCircleInversion` in the unit circle, conjugated
by `w ↦ z + r w`. -/
private def sphereInv (z : ℂ) {r : ℝ} (hr : r ≠ 0) : C(ℂ, OnePoint ℂ) :=
  ⟨fun p ↦ OnePoint.map (fun w ↦ z + r * w) (unitCircleInversion ((p - z) / r : ℂ)),
    (((Homeomorph.mulLeft₀ (r : ℂ) (Complex.ofReal_ne_zero.2 hr)).trans
      (Homeomorph.addLeft z)).onePointCongr.continuous.comp
      (unitCircleInversion.continuous.comp (continuous_coe.comp
        (show Continuous fun p : ℂ ↦ (p - z) / r by fun_prop))) :)⟩

private theorem sphereInv_apply (z : ℂ) {r : ℝ} (hr : r ≠ 0) (p : ℂ) :
    sphereInv z hr p =
      OnePoint.map (fun w ↦ z + r * w) (unitCircleInversion ((p - z) / r : ℂ)) :=
  (rfl)

private theorem sphereInv_self (z : ℂ) {r : ℝ} (hr : r ≠ 0) : sphereInv z hr z = ∞ := by
  rw [sphereInv_apply, sub_self, zero_div, unitCircleInversion_zero, map_infty]

private theorem sphereInv_of_ne (z : ℂ) {r : ℝ} (hr : r ≠ 0) {p : ℂ} (hp : p ≠ z) :
    sphereInv z hr p = ((inversion z r p : ℂ) : OnePoint ℂ) := by
  have hpz : (p - z) / r ≠ 0 := div_ne_zero (sub_ne_zero.2 hp) (Complex.ofReal_ne_zero.2 hr)
  have h := TauCeti.inversion_eq_conj_reciprocal z r p
  rw [RCLike.ofReal_eq_complex_ofReal] at h
  rw [sphereInv_apply, unitCircleInversion_coe hpz, map_some, h, map_div₀,
    Complex.conj_ofReal, inv_div]
  ring_nf

/-- The map `ι : ℂ → OnePoint ℂ` that is the inversion in the circle `sphere z r` on the closed
disc, with `z ↦ ∞`, and the inclusion off the disc. -/
private def discInv (z : ℂ) {r : ℝ} (hr : 0 < r) : C(ℂ, OnePoint ℂ) :=
  ⟨fun p ↦ if dist p z ≤ r then sphereInv z hr.ne' p else (p : OnePoint ℂ),
    continuous_if_le (by fun_prop) continuous_const (sphereInv z hr.ne').continuous.continuousOn
      continuous_coe.continuousOn fun p hp ↦ by
        have hs : p ∈ sphere z r := mem_sphere.2 hp
        rw [sphereInv_of_ne z hr.ne' (ne_of_mem_sphere hs hr.ne'), inversion_of_mem_sphere hs]⟩

private theorem discInv_apply (z : ℂ) {r : ℝ} (hr : 0 < r) (p : ℂ) :
    discInv z hr p = if dist p z ≤ r then sphereInv z hr.ne' p else (p : OnePoint ℂ) :=
  (rfl)

/-! ### The class -/

/-- The inclusion `ℂ → OnePoint ℂ`. -/
private abbrev coeMap : C(ℂ, OnePoint ℂ) := ⟨((↑) : ℂ → OnePoint ℂ), continuous_coe⟩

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
  -- `F` and `F'` agree off the closed disc.
  have hoff : ∀ p, r < dist p z → F p = F' p := fun p hp ↦
    h _ (complexUnitSquare_squareProj_notMem hD (fun h' ↦ (mem_closedBall.1 h').not_gt hp))
  set v := doubledDisc z hr F F' hF.continuousOn hF'.continuousOn hFF'
  have hz : z ∈ openSquare := mem_of_subset_of_mem hD (mem_closedBall_self hr.le)
  -- The boundary of the square stays off the closed disc.
  have hbd : ∀ w ∈ Cube.boundary (Fin 2), r < dist (complexUnitSquare w) z := fun w hw ↦
    not_le.1 fun h' ↦ complexUnitSquare_ne_of_mem_boundary
      (mem_of_subset_of_mem hD (mem_closedBall.2 h')) hw rfl
  set sq : C(I^(Fin 2), ℂ) := complexUnitSquare
  let G : C(I × ℂ, X) := ⟨_, continuous_glue (z := z) hr hF hF' hFF'⟩
  let G' : C(I × ℂ, X) := ⟨_, continuous_glue (z := z) hr hF' hF' fun _ _ ↦ rfl⟩
  have hsq : ∀ w, F (sq w) = c w := fun w ↦
    congrArg c (squareProj_complexUnitSquare w)
  have hsq' : ∀ w, F' (sq w) = c' w := fun w ↦
    congrArg c' (squareProj_complexUnitSquare w)
  let H : ContinuousMap.Homotopy c (v.comp (coeMap.comp sq)) :=
    { toContinuousMap := G.comp ((ContinuousMap.id I).prodMap sq)
      map_zero_left := fun w ↦ by
        change (if dist (sq w) z ≤ r then F (sq w) else F' (pushInv z r 0 (sq w))) = c w
        rw [pushInv_zero]
        split_ifs with hw
        · exact hsq w
        · rw [← hoff _ (not_le.1 hw)]; exact hsq w
      map_one_left := fun w ↦ by
        change (if dist (sq w) z ≤ r then F (sq w) else F' (pushInv z r 1 (sq w))) = v (sq w)
        rw [pushInv_one, doubledDisc_coe] }
  let H' : ContinuousMap.Homotopy c' (v.comp ((discInv z hr).comp sq)) :=
    { toContinuousMap := G'.comp ((ContinuousMap.id I).prodMap sq)
      map_zero_left := fun w ↦ by
        change (if dist (sq w) z ≤ r then F' (sq w) else F' (pushInv z r 0 (sq w))) = c' w
        rw [pushInv_zero, ite_self]
        exact hsq' w
      map_one_left := fun w ↦ by
        change (if dist (sq w) z ≤ r then F' (sq w) else F' (pushInv z r 1 (sq w))) =
          v (discInv z hr (sq w))
        rw [pushInv_one, discInv_apply]
        set p := sq w
        split_ifs with hp
        · by_cases hpz : p = z
          · rw [hpz, sphereInv_self, doubledDisc_infty]
          · rw [sphereInv_of_ne z hr.ne' hpz, doubledDisc_coe]
            split_ifs with hq
            · have hs : p ∈ sphere z r := mem_sphere.2
                (le_antisymm hp ((dist_inversion_center_le_iff hr hpz).1 hq))
              rw [inversion_of_mem_sphere hs]
              exact (hFF' hs).symm
            · rw [inversion_inversion z hr.ne']
        · rw [doubledDisc_coe, ite_eq_right hp] }
  have hbdry : ∀ t, EqOn (H.curry t) (H'.curry t) (Cube.boundary (Fin 2)) := fun t w hw ↦ by
    change (if dist (sq w) z ≤ r then F (sq w) else F' (pushInv z r t (sq w))) =
      (if dist (sq w) z ≤ r then F' (sq w) else F' (pushInv z r t (sq w)))
    rw [ite_eq_right (hbd w hw).not_ge, ite_eq_right (hbd w hw).not_ge]
  have hβ : EqOn (coeMap.comp sq) ((discInv z hr).comp sq) (Cube.boundary (Fin 2)) :=
    fun w hw ↦ by
      change ((sq w : ℂ) : OnePoint ℂ) = discInv z hr (sq w)
      rw [discInv_apply, ite_eq_right (hbd w hw).not_ge]
  have hβz : (z : OnePoint ℂ) ∉ range ((discInv z hr).comp sq) := by
    rintro ⟨w, hw⟩
    change discInv z hr (sq w) = z at hw
    rw [discInv_apply] at hw
    split_ifs at hw with hp
    · by_cases hpz : sq w = z
      · rw [hpz, sphereInv_self] at hw
        exact infty_ne_coe z hw
      · rw [sphereInv_of_ne z hr.ne' hpz] at hw
        exact hpz ((inversion_eq_center hr.ne').1 (coe_injective hw))
    · exact hp (by rw [coe_injective hw, dist_self]; exact hr.le)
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

end SymplecticGeometry

end
