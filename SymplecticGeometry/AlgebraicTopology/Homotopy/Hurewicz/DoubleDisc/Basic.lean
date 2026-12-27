/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Homotopy.Basic
public import SymplecticGeometry.Geometry.Euclidean.Inversion
import Mathlib.Analysis.Convex.Contractible
import TauCeti.Topology.Homotopy.Contractible

/-!
# The doubled disc

Two maps `f g : ℂ → X` that are continuous on the closed disc `closedBall z r`, with `0 < r`, and
agree on its boundary circle `sphere z r` glue to a map from the Riemann sphere,
`doubledDisc z hr f g hf hg hfg : C(OnePoint ℂ, X)`. It is `f` on the closed disc, and outside the
open disc it is `g` composed with the inversion in the circle, `p ↦ z + r ^ 2 / conj (p - z)`,
which maps the outside of the open disc onto the closed disc minus its centre; it sends `∞` to
`g z`. So the Riemann sphere is seen as two copies of the closed disc glued along their boundary,
with `f` on one copy and `g` on the other.

The inversion is Mathlib's `EuclideanGeometry.inversion z r`, which on `ℂ` is given by the formula
above (Tau Ceti's `TauCeti.inversion_eq_conj_reciprocal`). It reverses the orientation, so the
copy of `g` enters the sphere with the opposite orientation.

## Main definitions

* `SymplecticGeometry.doubledDisc`: the doubled disc of `f` and `g`.

## Main results

* `SymplecticGeometry.doubledDisc_coe_of_mem_closedBall`: on the closed disc it is `f`.
* `SymplecticGeometry.doubledDisc_coe_of_notMem_ball`: outside the open disc it is
  `p ↦ g (z + r ^ 2 / conj (p - z))`.
* `SymplecticGeometry.doubledDisc_infty`: it sends `∞` to `g z`.
* `SymplecticGeometry.doubledDisc_congr`: it depends only on `f` and `g` on the closed disc.
* `SymplecticGeometry.doubledDisc_comp`: naturality under continuous maps `X → Y`.
* `SymplecticGeometry.doubledDisc_homotopic`: two families of paths `Φ Ψ : ℂ → C(I, X)` that are
  continuous on the closed disc and equal on its circle give a homotopy from the doubled disc of
  their values at time `0` to that of their values at time `1`. Their doubled disc is a map to
  `C(I, X)`, which is uncurried.
* `SymplecticGeometry.doubledDisc_self_homotopic_const`: the doubled disc of `g` with itself is
  homotopic to the constant map at `g z`, since it is `g` after a map to the closed disc, which is
  contractible (Tau Ceti's `ContinuousMap.homotopic_of_contractibleSpace`).

The homotopy of `SymplecticGeometry.doubledDisc_homotopic` is glued as Tau Ceti glues homotopies
on a pushout in `CategoryTheory.IsPushout.cylinderDesc`: the pieces are curried to maps into
`C(I, X)`, glued there, and the glued map is uncurried, which needs `I` to be locally compact.
-/

public section

noncomputable section

open ComplexConjugate EuclideanGeometry Filter Metric OnePoint Set unitInterval
open scoped Topology

namespace SymplecticGeometry

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The gluing of `f` on the closed disc and `g ∘ inversion` outside it is continuous on `ℂ`. -/
private theorem continuous_ite_inversion {z : ℂ} {r : ℝ} (hr : 0 < r) {f g : ℂ → X}
    (hf : ContinuousOn f (closedBall z r)) (hg : ContinuousOn g (closedBall z r))
    (hfg : EqOn f g (sphere z r)) :
    Continuous fun p : ℂ ↦ if dist p z ≤ r then f p else g (inversion z r p) := by
  rw [← continuousOn_univ]
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro p ⟨-, hp⟩
    have hp : p ∈ sphere z r := frontier_closedBall_subset_sphere hp
    rw [inversion_of_mem_sphere hp]
    exact hfg hp
  · rw [univ_inter]
    exact hf.mono (closure_minimal subset_rfl isClosed_closedBall)
  · rw [univ_inter]
    have hinv : ContinuousOn (inversion z r) {p | r ≤ dist p z} := fun p hp ↦
      (continuousAt_const.inversion continuousAt_const continuousAt_id
        (dist_pos.1 (hr.trans_le hp))).continuousWithinAt
    refine (hg.comp hinv fun p hp ↦
      (dist_inversion_center_le_iff hr (dist_pos.1 (hr.trans_le hp))).2 hp).mono ?_
    exact closure_minimal (fun p hp ↦ (not_le.1 hp).le)
      (isClosed_le continuous_const (continuous_id.dist continuous_const))

/-- The **doubled disc** of two maps `f g : ℂ → X` that are continuous on the closed disc
`closedBall z r`, with `0 < r`, and agree on the circle `sphere z r`: the map from the Riemann
sphere that is `f` on the closed disc, `p ↦ g (z + r ^ 2 / conj (p - z))` outside the open disc
(the inversion in the circle), and `g z` at `∞`. -/
def doubledDisc (z : ℂ) {r : ℝ} (hr : 0 < r) (f g : ℂ → X) (hf : ContinuousOn f (closedBall z r))
    (hg : ContinuousOn g (closedBall z r)) (hfg : EqOn f g (sphere z r)) : C(OnePoint ℂ, X) :=
  continuousMapMk ⟨fun p ↦ if dist p z ≤ r then f p else g (inversion z r p),
    continuous_ite_inversion hr hf hg hfg⟩ (g z) <| by
    rw [coclosedCompact_eq_cocompact, ← cobounded_eq_cocompact]
    have hev : ∀ᶠ p in Bornology.cobounded ℂ, r < dist p z :=
      (tendsto_dist_right_cobounded_atTop z).eventually_gt_atTop r
    have hlim : Tendsto (inversion z r) (Bornology.cobounded ℂ) (𝓝[closedBall z r] z) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_inversion_cobounded_nhds_center z r, hev.mono fun p hp ↦
        (dist_inversion_center_le_iff hr (dist_pos.1 (hr.trans hp))).2 hp.le⟩
    refine ((hg z (mem_closedBall_self hr.le)).tendsto.comp hlim).congr' ?_
    filter_upwards [hev] with p hp
    simp [hp.not_ge]

variable (z : ℂ) {r : ℝ} (hr : 0 < r) {f g : ℂ → X} (hf : ContinuousOn f (closedBall z r))
  (hg : ContinuousOn g (closedBall z r)) (hfg : EqOn f g (sphere z r))

/-- At a point of `ℂ`, the doubled disc is `f` on the closed disc and `g` composed with the
inversion in the circle `sphere z r` outside it. -/
theorem doubledDisc_coe (p : ℂ) :
    doubledDisc z hr f g hf hg hfg p = if dist p z ≤ r then f p else g (inversion z r p) :=
  (rfl)

/-- The doubled disc sends `∞` to `g z`, the value of `g` at the centre of the disc. -/
@[simp]
theorem doubledDisc_infty : doubledDisc z hr f g hf hg hfg ∞ = g z :=
  (rfl)

/-- On the closed disc `closedBall z r`, the doubled disc is `f`. -/
theorem doubledDisc_coe_of_mem_closedBall {p : ℂ} (hp : p ∈ closedBall z r) :
    doubledDisc z hr f g hf hg hfg p = f p := by
  simp [doubledDisc_coe, mem_closedBall.1 hp]

/-- Outside the open disc `ball z r`, the doubled disc is `g` composed with the inversion in the
circle `sphere z r`, `p ↦ z + r ^ 2 / conj (p - z)`. -/
theorem doubledDisc_coe_of_notMem_ball {p : ℂ} (hp : p ∉ ball z r) :
    doubledDisc z hr f g hf hg hfg p = g (z + r ^ 2 / conj (p - z)) := by
  have hinv := TauCeti.inversion_eq_conj_reciprocal z r p
  rw [RCLike.ofReal_eq_complex_ofReal] at hinv
  rw [← hinv]
  rcases (not_lt.1 (mt mem_ball.2 hp)).eq_or_lt with h | h
  · have hs : p ∈ sphere z r := mem_sphere.2 h.symm
    rw [doubledDisc_coe_of_mem_closedBall z hr hf hg hfg (sphere_subset_closedBall hs),
      inversion_of_mem_sphere hs, hfg hs]
  · simp [doubledDisc_coe, h.not_ge]

/-- The doubled disc depends only on the values of `f` and `g` on the closed disc
`closedBall z r`. -/
theorem doubledDisc_congr {f' g' : ℂ → X} (hf' : ContinuousOn f' (closedBall z r))
    (hg' : ContinuousOn g' (closedBall z r)) (hfg' : EqOn f' g' (sphere z r))
    (hff' : EqOn f f' (closedBall z r)) (hgg' : EqOn g g' (closedBall z r)) :
    doubledDisc z hr f g hf hg hfg = doubledDisc z hr f' g' hf' hg' hfg' := by
  ext x
  induction x using OnePoint.rec with
  | infty => simpa using hgg' (mem_closedBall_self hr.le)
  | coe p =>
    rw [doubledDisc_coe, doubledDisc_coe]
    split_ifs with h
    · exact hff' (mem_closedBall.2 h)
    · have hpz : p ≠ z := fun hpz ↦ h (by rw [hpz, dist_self]; exact hr.le)
      exact hgg' (mem_closedBall.2 ((dist_inversion_center_le_iff hr hpz).2 (not_le.1 h).le))

/-- **Naturality of the doubled disc**: for `h : C(X, Y)`, the doubled disc of `h ∘ f` and
`h ∘ g` is `h` composed with the doubled disc of `f` and `g`. -/
theorem doubledDisc_comp (h : C(X, Y)) :
    doubledDisc z hr (h ∘ f) (h ∘ g) (h.continuous.comp_continuousOn hf)
      (h.continuous.comp_continuousOn hg) (hfg.comp_left (g := h)) =
      h.comp (doubledDisc z hr f g hf hg hfg) := by
  ext x
  induction x using OnePoint.rec with
  | infty => simp
  | coe p =>
    rw [ContinuousMap.comp_apply, doubledDisc_coe, doubledDisc_coe]
    split_ifs <;> rfl

/-- **Homotopies of doubled discs.** Let `Φ Ψ : ℂ → C(I, X)` be continuous on the closed disc
`closedBall z r` and equal on the circle `sphere z r`, so that at each time `t` the maps
`y ↦ Φ y t` and `y ↦ Ψ y t` have a doubled disc. If on the closed disc they are `f` and `g` at
time `0`, and `f'` and `g'` at time `1`, then the doubled disc of `f` and `g` is homotopic to that
of `f'` and `g'`. -/
theorem doubledDisc_homotopic {f' g' : ℂ → X} (hf' : ContinuousOn f' (closedBall z r))
    (hg' : ContinuousOn g' (closedBall z r)) (hfg' : EqOn f' g' (sphere z r)) {Φ Ψ : ℂ → C(I, X)}
    (hΦ : ContinuousOn Φ (closedBall z r)) (hΨ : ContinuousOn Ψ (closedBall z r))
    (hΦΨ : EqOn Φ Ψ (sphere z r)) (hΦ₀ : ∀ y ∈ closedBall z r, Φ y 0 = f y)
    (hΨ₀ : ∀ y ∈ closedBall z r, Ψ y 0 = g y) (hΦ₁ : ∀ y ∈ closedBall z r, Φ y 1 = f' y)
    (hΨ₁ : ∀ y ∈ closedBall z r, Ψ y 1 = g' y) :
    (doubledDisc z hr f g hf hg hfg).Homotopic (doubledDisc z hr f' g' hf' hg' hfg') := by
  set D := doubledDisc z hr Φ Ψ hΦ hΨ hΦΨ
  -- the doubled disc of `Φ` and `Ψ`, evaluated at the time `t`, is that of their values at `t`
  have hD : ∀ (t : I) (p : OnePoint ℂ),
      D p t = doubledDisc z hr (fun y ↦ Φ y t) (fun y ↦ Ψ y t)
        ((continuous_eval_const t).comp_continuousOn hΦ)
        ((continuous_eval_const t).comp_continuousOn hΨ)
        (fun y hy ↦ by simp only [hΦΨ hy]) p := fun t p ↦
    (DFunLike.congr_fun (doubledDisc_comp z hr hΦ hΨ hΦΨ
      ⟨fun φ : C(I, X) ↦ φ t, continuous_eval_const t⟩) p).symm
  exact ⟨{
    toContinuousMap := D.uncurry.comp ContinuousMap.prodSwap
    map_zero_left p := by
      simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply,
        ContinuousMap.prodSwap_apply, ContinuousMap.uncurry_apply, hD]
      exact DFunLike.congr_fun (doubledDisc_congr z hr _ _ _ _ _ _ hΦ₀ hΨ₀) p
    map_one_left p := by
      simp only [ContinuousMap.toFun_eq_coe, ContinuousMap.comp_apply,
        ContinuousMap.prodSwap_apply, ContinuousMap.uncurry_apply, hD]
      exact DFunLike.congr_fun (doubledDisc_congr z hr _ _ _ _ _ _ hΦ₁ hΨ₁) p }⟩

/-- The doubled disc of `g` with itself is `g` after the doubled disc of the identity. -/
private theorem doubledDisc_self_apply {g : ℂ → X} (hg : ContinuousOn g (closedBall z r))
    (p : OnePoint ℂ) :
    doubledDisc z hr g g hg hg (eqOn_refl _ _) p =
      g (doubledDisc z hr id id continuousOn_id continuousOn_id (eqOn_refl _ _) p) := by
  induction p using OnePoint.rec with
  | infty => simp
  | coe p =>
    rw [doubledDisc_coe, doubledDisc_coe]
    split_ifs <;> rfl

/-- The doubled disc of the identity takes its values in the closed disc. -/
private theorem doubledDisc_id_mem_closedBall (p : OnePoint ℂ) :
    doubledDisc z hr id id continuousOn_id continuousOn_id (eqOn_refl _ _) p ∈
      closedBall z r := by
  induction p using OnePoint.rec with
  | infty => simpa using hr.le
  | coe p =>
    rw [doubledDisc_coe]
    split_ifs with hp
    · exact mem_closedBall.2 hp
    · have hpz : p ≠ z := fun hpz ↦ hp (by rw [hpz, dist_self]; exact hr.le)
      exact mem_closedBall.2 ((dist_inversion_center_le_iff hr hpz).2 (not_le.1 hp).le)

/-- **A doubled disc of a map with itself is null-homotopic.** For `g` continuous on the closed
disc `closedBall z r`, the doubled disc of `g` and `g` is homotopic to the constant map at `g z`:
it is `g` after a map from the Riemann sphere to the closed disc, which is convex. -/
theorem doubledDisc_self_homotopic_const {g : ℂ → X} (hg : ContinuousOn g (closedBall z r)) :
    (doubledDisc z hr g g hg hg (eqOn_refl _ _)).Homotopic (ContinuousMap.const _ (g z)) := by
  have hz : z ∈ closedBall z r := mem_closedBall_self hr.le
  have := (convex_closedBall z r).contractibleSpace ⟨z, hz⟩
  set e := doubledDisc z hr id id continuousOn_id continuousOn_id (eqOn_refl _ _)
  -- `g` on the closed disc, and `e` read as a map to the closed disc
  let G : C(closedBall z r, X) := ⟨(closedBall z r).domRestrict g, hg.domRestrict⟩
  let e' : C(OnePoint ℂ, closedBall z r) :=
    ⟨fun p ↦ ⟨e p, doubledDisc_id_mem_closedBall z hr p⟩, e.continuous.subtype_mk _⟩
  have he : doubledDisc z hr g g hg hg (eqOn_refl _ _) = G.comp e' := by
    ext p
    simpa only [G, e', ContinuousMap.comp_apply, ContinuousMap.coe_mk, Set.domRestrict_apply] using
      doubledDisc_self_apply z hr hg p
  have h := (ContinuousMap.Homotopic.refl G).comp
    (ContinuousMap.homotopic_of_contractibleSpace e' (ContinuousMap.const _ ⟨z, hz⟩))
  rw [← he, ContinuousMap.comp_const] at h
  simpa only [G, ContinuousMap.coe_mk, Set.domRestrict_apply] using h

end SymplecticGeometry

end
