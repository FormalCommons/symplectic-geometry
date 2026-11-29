/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.CoordinateDisc.Chart
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
public import TauCeti.Geometry.Diffeomorphism.Group
public import Mathlib.Topology.FiberBundle.Trivialization
public import TauCeti.Geometry.Manifold.Instances.AddCircle
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.Instances.Icc.CollaredSmoothTransition
import TauCeti.Geometry.Manifold.Instances.AddCircle.Circle
import SymplecticGeometry.Analysis.Calculus.BumpFunction.Radial
import SymplecticGeometry.Geometry.Manifold.FiberBundle.FiberwiseGluing
import SymplecticGeometry.Geometry.Diffeomorphism.SmoothFamily
import SymplecticGeometry.Geometry.Manifold.Instances.AddCircle
import SymplecticGeometry.Geometry.Manifold.Instances.Sphere

/-!
# Bundles with homotopic clutching maps are isomorphic

Let `π : P → M` and `π' : P' → M` have fibre `F`, with trivializations over an open set `U`
and over finitely many disjoint coordinate discs of `M` (`SymplecticGeometry.CoordinateDisc`)
that cover `M`. On the collar of each disc, the image `A` of an annulus `a < ‖z‖ < b`, the
coordinate changes are maps into a subgroup `K` of the group `TauCeti.Diff IF F N` of
diffeomorphisms of `F`. This file shows that if, for each disc, the coordinate changes of the two
bundles are joined by a smooth homotopy of `K`-valued maps on the collar, then the bundles are
isomorphic over `M` (`SymplecticGeometry.exists_diffeomorph_of_homotopic_clutching`).

The step towards it is a cut-off of the homotopy along the collar
(`SymplecticGeometry.CoordinateDisc.exists_contMDiffOn_cutoff_homotopy`). Let the coordinate
`φ.coord` of a coordinate disc `φ` be `Cⁿ` on the range of `φ`, as it is for the coordinate disc
of a chart of the maximal atlas (`CoordinateDisc.contMDiffOn_coord_ofChart`), and let
`h : ℝ → M → K` be a family whose uncurried maps `(t, x, v) ↦ h t x v` and
`(t, x, v) ↦ (h t x)⁻¹ v` are `Cⁿ` on `[0, 1] × A × F`. For radii `0 ≤ a'` and `a < a' < b'`
chosen in advance, it gives `k : M → K` whose uncurried map and that of its inverse are `Cⁿ` on
the image of the disc `‖z‖ < b`, which is `1` off the image of the annulus `a' < ‖z‖ < b`, and
which is `h 1 * (h 0)⁻¹` on the image of `b' ≤ ‖z‖ < b`. On `A` it is
`k x = h (χ x) x * (h 0 x)⁻¹`, where `χ` is a smooth function of the radius `‖φ.coord x‖` that
rises from `0` to `1` between `a'` and `b'`; it comes from the radial cut-off
`SymplecticGeometry.exists_contDiff_norm_cutoff`. If the charts of a bundle over the disc and
over its complement differ on `A` by `h 0`, then composing the chart over the disc with `k`
leaves it unchanged near the centre and makes the two charts differ by `h 1` near the outer edge
of `A`. The file `ChernNumber/Gluing.lean` does the same for families of symplectic matrices
(`exists_extend_of_maslovIndex_eq_zero`), with an extension over the disc in place of the
cut-off.

The isomorphism then reads as the identity in the two trivializations over the complement of the
closed discs of a radius inside the collar, and as the cut-off `k` over each disc. The pieces
agree on the overlaps, and `Bundle.Trivialization.glueFiberwiseDiffeomorph`
(`FiberBundle/FiberwiseGluing.lean`) glues them to a diffeomorphism over `M`.

To compare a coordinate change `g : M → K` on the collar with a loop in `K`, the file deforms
`g` radially (`SymplecticGeometry.CoordinateDisc.exists_contMDiffOn_radial_homotopy`): for a
radius `r₀` of the annulus, `h t (φ z) = g (φ (((1 - s t) + s t r₀ / ‖z‖) • z))`, where `s` is
Tau Ceti's smooth step `TauCeti.collaredSmoothTransition`, `0` up to `t = 1 / 4` and `1` from
`t = 3 / 4` on. The new point stays in
the annulus, since its radius `(1 - s t) ‖z‖ + s t r₀` lies between `‖z‖` and `r₀`, and it
depends smoothly on `z ≠ 0`, so `h` is smooth when `φ` is, and not only its coordinate. At
`t = 1` it is `g` read on the circle of radius `r₀` through the phase of `x`. It is the
straight-line homotopy of Tau Ceti's `StarConvex.radialHomotopy`, there a continuous homotopy
onto a sphere, run here in the coordinate with a smooth step in time. The loop
`θ ↦ g (φ (r₀ • AddCircle.toCircle θ))` on `AddCircle 1` is smooth
(`SymplecticGeometry.CoordinateDisc.contMDiff_loop_of_eq_smul_toCircle`), and so is the angle
`SymplecticGeometry.CoordinateDisc.angle` of the phase in `AddCircle 1`, through Tau Ceti's
diffeomorphism `AddCircle.diffeomorphCircle`
(`SymplecticGeometry.CoordinateDisc.contMDiffOn_angle`).

## Main results

* `SymplecticGeometry.CoordinateDisc.exists_contMDiffOn_cutoff_homotopy`: the cut-off of a
  homotopy of `K`-valued maps along the collar of a coordinate disc.
* `SymplecticGeometry.CoordinateDisc.exists_contMDiffOn_radial_homotopy`: a `K`-valued map on
  the collar is smoothly homotopic to the map that reads it on one circle through the phase.
* `SymplecticGeometry.CoordinateDisc.contMDiff_loop_of_eq_smul_toCircle`: that map, read on a
  circle of the collar, is a smooth loop.
* `SymplecticGeometry.CoordinateDisc.angle`: the phase of a coordinate disc as a point of
  `AddCircle 1`, sent to the phase by `AddCircle.toCircle`
  (`SymplecticGeometry.CoordinateDisc.toCircle_angle`).
* `SymplecticGeometry.CoordinateDisc.contMDiffOn_angle`: the phase, as an angle in
  `AddCircle 1`, is smooth away from the centre.
* `SymplecticGeometry.exists_diffeomorph_of_homotopic_clutching`: smoothly homotopic clutching
  maps along the collars of disjoint coordinate discs give bundles that are isomorphic over the
  base.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2, where sphere bundles over surfaces are classified by clutching.
-/

public section

open Set
open scoped Manifold ContDiff

namespace SymplecticGeometry

namespace CoordinateDisc

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {o : TauCeti.HomologicalOrientation M E 2}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {N : ℕ∞ω} {K : Subgroup (TauCeti.Diff IF F N)} {n : ℕ∞}

/-- **Cutting off a homotopy along the collar of a coordinate disc.** Let `φ` be a coordinate
disc whose coordinate is `Cⁿ` on the range of `φ`, let `0 ≤ a'` and `a < a' < b'`, and let
`h : ℝ → M → K` be a family of maps into a subgroup `K` of the diffeomorphisms of `F` whose
uncurried maps `(t, x, v) ↦ h t x v` and `(t, x, v) ↦ (h t x)⁻¹ v` are `Cⁿ` on `[0, 1] × A × F`,
for the image `A` of the annulus `a < ‖z‖ < b`. Then some `k : M → K` has `Cⁿ` uncurried maps
`(x, v) ↦ k x v` and `(x, v) ↦ (k x)⁻¹ v` on the image of the disc `‖z‖ < b` times `F`, is `1`
off the image of the annulus `a' < ‖z‖ < b`, and is `h 1 * (h 0)⁻¹` on the image of
`b' ≤ ‖z‖ < b`. -/
theorem exists_contMDiffOn_cutoff_homotopy (φ : CoordinateDisc o)
    (hφ : ContMDiffOn I 𝓘(ℝ, ℂ) n φ.coord (range φ)) {a a' b' b : ℝ} (ha' : 0 ≤ a')
    (haa' : a < a') (hab : a' < b') {h : ℝ → M → K}
    (hh : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod IF) IF n
      (fun p : (ℝ × M) × F ↦ (h p.1.1 p.1.2 : TauCeti.Diff IF F N) p.2)
      ((Icc 0 1 ×ˢ (φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b})) ×ˢ univ))
    (hh' : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod IF) IF n
      (fun p : (ℝ × M) × F ↦ ((h p.1.1 p.1.2)⁻¹ : TauCeti.Diff IF F N) p.2)
      ((Icc 0 1 ×ˢ (φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b})) ×ˢ univ)) :
    ∃ k : M → K,
      ContMDiffOn (I.prod IF) IF n (fun p : M × F ↦ (k p.1 : TauCeti.Diff IF F N) p.2)
        ((φ '' {z | ‖(z : ℂ)‖ < b}) ×ˢ univ) ∧
      ContMDiffOn (I.prod IF) IF n (fun p : M × F ↦ ((k p.1)⁻¹ : TauCeti.Diff IF F N) p.2)
        ((φ '' {z | ‖(z : ℂ)‖ < b}) ×ˢ univ) ∧
      (∀ x ∉ φ '' {z | a' < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}, k x = 1) ∧
      ∀ z : ball, b' ≤ ‖(z : ℂ)‖ → ‖(z : ℂ)‖ < b → k (φ z) = h 1 (φ z) * (h 0 (φ z))⁻¹ := by
  classical
  set A := φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}
  set A' := φ '' {z | a' < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}
  have hAr : A ⊆ range φ := image_subset_range _ _
  -- The cut-off `χ = 1 - ψ (‖φ.coord x‖)`, for a radial cut-off `ψ` that is `1` up to `a'` and `0`
  -- beyond `(a' + b') / 2`.
  obtain ⟨ψ, hψ, hψ01, hψ1, hψ0⟩ :=
    exists_contDiff_norm_cutoff ℂ ha' (show a' < (a' + b') / 2 by linarith)
  set χ : M → ℝ := fun x ↦ 1 - ψ ‖φ.coord x‖
  have hχ : ContMDiffOn I 𝓘(ℝ, ℝ) n χ (range φ) :=
    (contDiff_const.sub (hψ.of_le (WithTop.coe_le_coe.2 le_top))).contMDiff.comp_contMDiffOn hφ
  have hχ01 (x : M) : χ x ∈ Icc 0 1 := by
    obtain ⟨h₀, h₁⟩ := hψ01 ‖φ.coord x‖
    exact ⟨sub_nonneg.2 h₁, sub_le_self _ h₀⟩
  have hχz (z : ball) : χ (φ z) = 1 - ψ ‖(z : ℂ)‖ := by simp only [χ, coord_apply]
  have hχ0 (z : ball) (hz : ‖(z : ℂ)‖ ≤ a') : χ (φ z) = 0 := by
    rw [hχz, hψ1 _ (by rwa [abs_norm]), sub_self]
  have hχ1 (z : ball) (hz : b' ≤ ‖(z : ℂ)‖) : χ (φ z) = 1 := by
    rw [hχz, hψ0 _ (by rw [abs_norm]; linarith), sub_zero]
  -- The families `x ↦ h (c x) x` and their inverses, for a smooth `c : M → [0, 1]`.
  have hfam {c : M → ℝ} (hc : ContMDiffOn I 𝓘(ℝ, ℝ) n c A) (hc01 : ∀ x, c x ∈ Icc 0 1) :
      ContMDiffOn (I.prod IF) IF n
          (fun p : M × F ↦ (h (c p.1) p.1 : TauCeti.Diff IF F N) p.2) (A ×ˢ univ) ∧
        ContMDiffOn (I.prod IF) IF n
          (fun p : M × F ↦ ((h (c p.1) p.1)⁻¹ : TauCeti.Diff IF F N) p.2) (A ×ˢ univ) := by
    have hg : ContMDiffOn (I.prod IF) ((𝓘(ℝ, ℝ).prod I).prod IF) n
        (fun p : M × F ↦ ((c p.1, p.1), p.2)) (A ×ˢ univ) :=
      ((hc.comp contMDiffOn_fst fun p (hp : p ∈ A ×ˢ univ) ↦ hp.1).prodMk
        contMDiffOn_fst).prodMk contMDiffOn_snd
    have hmaps : MapsTo (fun p : M × F ↦ ((c p.1, p.1), p.2)) (A ×ˢ univ)
        ((Icc 0 1 ×ˢ A) ×ˢ univ) := fun p hp ↦ ⟨⟨hc01 _, hp.1⟩, trivial⟩
    exact ⟨hh.comp hg hmaps, hh'.comp hg hmaps⟩
  obtain ⟨hχs, hχs'⟩ := hfam (hχ.mono hAr) hχ01
  obtain ⟨h0s, h0s'⟩ := hfam (c := fun _ ↦ 0) contMDiffOn_const fun _ ↦ ⟨le_rfl, zero_le_one⟩
  -- The map `k`: `h (χ x) x * (h 0 x)⁻¹` on `A'`, and `1` elsewhere.
  set k : M → K := fun x ↦ if x ∈ A' then h (χ x) x * (h 0 x)⁻¹ else 1
  have hkA (x : M) (hx : x ∈ A) : k x = h (χ x) x * (h 0 x)⁻¹ := by
    by_cases hx' : x ∈ A'
    · simp only [k, hx', ite_true]
    · obtain ⟨z, hz, rfl⟩ := hx
      have hza : ‖(z : ℂ)‖ ≤ a' := not_lt.1 fun h' ↦ hx' ⟨z, ⟨h', hz.2⟩, rfl⟩
      simp only [k, hx', ite_false, hχ0 z hza, mul_inv_cancel]
  have hk1 (x : M) (hx : x ∉ A') : k x = 1 := by simp only [k, hx, ite_false]
  -- Near the centre, `k` is `1`.
  set U := φ '' {z | ‖(z : ℂ)‖ < a'}
  have hkU (x : M) (hx : x ∈ U) : k x = 1 := by
    refine hk1 x ?_
    rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hw, hwz⟩ := hx
    rw [φ.injective hwz] at hw
    exact absurd hz.1 (not_lt.2 (le_of_lt hw))
  have hAo : IsOpen A := φ.isOpenEmbedding.isOpenMap _
    ((isOpen_lt continuous_const continuous_subtypeVal.norm).inter
      (isOpen_lt continuous_subtypeVal.norm continuous_const))
  have hUo : IsOpen U := φ.isOpen_image_ball a'
  -- Smoothness on the disc, from smoothness on the open sets `U` and `A`, which cover it.
  have hcover : (φ '' {z | ‖(z : ℂ)‖ < b}) ×ˢ (univ : Set F) ⊆ U ×ˢ univ ∪ A ×ˢ univ := by
    rintro ⟨_, v⟩ ⟨⟨z, hz, rfl⟩, -⟩
    by_cases hza : ‖(z : ℂ)‖ < a'
    · exact Or.inl ⟨⟨z, hza, rfl⟩, trivial⟩
    · exact Or.inr ⟨⟨z, ⟨by linarith [not_lt.1 hza], hz⟩, rfl⟩, trivial⟩
  have hlocal {G : M → TauCeti.Diff IF F N} (hGU : EqOn G 1 U)
      (hGA : ContMDiffOn (I.prod IF) IF n (fun p : M × F ↦ G p.1 p.2) (A ×ˢ univ)) :
      ContMDiffOn (I.prod IF) IF n (fun p : M × F ↦ G p.1 p.2)
        ((φ '' {z | ‖(z : ℂ)‖ < b}) ×ˢ univ) :=
    ((Diffeomorph.contMDiffOn_apply_of_eqOn_one hGU).union_of_isOpen hGA
      (hUo.prod isOpen_univ) (hAo.prod isOpen_univ)).mono hcover
  refine ⟨k, hlocal (G := fun x ↦ k x)
      (fun x hx ↦ by simp only [hkU x hx, Subgroup.coe_one, Pi.one_apply]) ?_,
    hlocal (G := fun x ↦ ((k x)⁻¹ : K))
      (fun x hx ↦ by simp only [hkU x hx, inv_one, Subgroup.coe_one, Pi.one_apply]) ?_, hk1,
    fun z hz₁ hz₂ ↦ ?_⟩
  · refine (Diffeomorph.contMDiffOn_mul_apply (f := fun x ↦ h (χ x) x)
      (g := fun x ↦ (h 0 x : TauCeti.Diff IF F N)⁻¹) hχs h0s').congr fun q hq ↦ ?_
    rw [hkA q.1 hq.1, Subgroup.coe_mul, Subgroup.coe_inv]
  · refine (Diffeomorph.contMDiffOn_mul_apply (f := fun x ↦ h 0 x)
      (g := fun x ↦ (h (χ x) x : TauCeti.Diff IF F N)⁻¹) h0s hχs').congr fun q hq ↦ ?_
    rw [hkA q.1 hq.1, mul_inv_rev, inv_inv, Subgroup.coe_mul, Subgroup.coe_inv]
  · rw [hkA _ ⟨z, ⟨by linarith, hz₂⟩, rfl⟩, hχ1 z hz₁]

/-! ### Reading a map on the collar as a loop -/

/-- **A map on the collar is homotopic to a loop read through the phase.** Let `φ` be a
coordinate disc that is `Cⁿ`, with a `Cⁿ` coordinate on its range, let `0 ≤ a < r₀ < b` with
`r₀ < 2`, and let `g : M → K` be a map into a subgroup `K` of the diffeomorphisms of `F` whose
uncurried maps `(x, v) ↦ g x v` and `(x, v) ↦ (g x)⁻¹ v` are `Cⁿ` on `A × F`, for the image `A`
of the annulus `a < ‖z‖ < b`. Then some `h : ℝ → M → K` has `Cⁿ` uncurried maps
`(t, x, v) ↦ h t x v` and `(t, x, v) ↦ (h t x)⁻¹ v` on `ℝ × A × F`, is constant in `t` for
`t ≤ 1 / 4` and for `3 / 4 ≤ t`, and on `A` is `g` at `t = 0` and, at `t = 1`, is `g` at the
point `φ w` of radius `r₀` with the phase of `x`: `w = r₀ • φ.phase x`. -/
theorem exists_contMDiffOn_radial_homotopy (φ : CoordinateDisc o)
    (hφ : ContMDiffOn I 𝓘(ℝ, ℂ) n φ.coord (range φ)) (hφ' : ContMDiff 𝓘(ℝ, ℂ) I n φ)
    {a r₀ b : ℝ} (ha : 0 ≤ a) (har : a < r₀) (hrb : r₀ < b) (hr₀ : r₀ < 2) {g : M → K}
    (hg : ContMDiffOn (I.prod IF) IF n (fun p : M × F ↦ (g p.1 : TauCeti.Diff IF F N) p.2)
      ((φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}) ×ˢ univ))
    (hg' : ContMDiffOn (I.prod IF) IF n
      (fun p : M × F ↦ ((g p.1)⁻¹ : TauCeti.Diff IF F N) p.2)
      ((φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}) ×ˢ univ)) :
    ∃ h : ℝ → M → K,
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod IF) IF n
        (fun p : (ℝ × M) × F ↦ (h p.1.1 p.1.2 : TauCeti.Diff IF F N) p.2)
        ((univ ×ˢ (φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b})) ×ˢ univ) ∧
      ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod IF) IF n
        (fun p : (ℝ × M) × F ↦ ((h p.1.1 p.1.2)⁻¹ : TauCeti.Diff IF F N) p.2)
        ((univ ×ˢ (φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b})) ×ˢ univ) ∧
      (∀ t ≤ 1 / 4, h t = h 0) ∧ (∀ t, 3 / 4 ≤ t → h t = h 1) ∧
      (∀ x ∈ φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}, h 0 x = g x) ∧
      ∀ x ∈ φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}, ∀ w : ball,
        (w : ℂ) = r₀ • (φ.phase x : ℂ) → h 1 x = g (φ w) := by
  set A := φ '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}
  have hAr : A ⊆ range φ := image_subset_range _ _
  have hr₀0 : 0 ≤ r₀ := ha.trans har.le
  -- `φ`, extended to `ℂ`, is `Cⁿ` on the ball.
  set Φ : ℂ → M := Subtype.val.extend φ fun _ ↦ φ 0
  have hΦ (z : ball) : Φ z = φ z := Subtype.val_injective.extend_apply _ _ z
  have hΦs : ContMDiffOn 𝓘(ℝ, ℂ) I n Φ ball := fun z hz ↦
    ((hφ' ⟨z, hz⟩).extend_subtypeVal _).contMDiffWithinAt
  -- The time, reparametrized by a smooth step that is `0` up to `1 / 4` and `1` from `3 / 4` on.
  set s : ℝ → ℝ := TauCeti.collaredSmoothTransition
  have hs : ContDiff ℝ n s := TauCeti.contDiff_collaredSmoothTransition (by exact_mod_cast le_top)
  have hs01 (t : ℝ) : s t ∈ Icc (0 : ℝ) 1 := TauCeti.collaredSmoothTransition_mem t
  have hs0 {t : ℝ} (ht : t ≤ 1 / 4) : s t = 0 := TauCeti.collaredSmoothTransition_eq_zero_of_le ht
  have hs1 {t : ℝ} (ht : 3 / 4 ≤ t) : s t = 1 := TauCeti.collaredSmoothTransition_eq_one_of_ge ht
  -- The radial deformation in the coordinate.
  set q : ℝ × ℂ → ℂ := fun p ↦ ((1 - s p.1) + s p.1 * (r₀ / ‖p.2‖)) • p.2
  have hq : ContDiffOn ℝ n q (univ ×ˢ {0}ᶜ) := fun p hp ↦ by
    have hp0 : p.2 ≠ 0 := hp.2
    have hn : ContDiffAt ℝ n (fun p : ℝ × ℂ ↦ ‖p.2‖) p :=
      (contDiffAt_norm ℝ hp0).comp _ contDiffAt_snd
    exact (((contDiffAt_const.sub (hs.contDiffAt.comp _ contDiffAt_fst)).add
      ((hs.contDiffAt.comp _ contDiffAt_fst).mul (contDiffAt_const.div hn
        (norm_ne_zero_iff.2 hp0)))).smul contDiffAt_snd).contDiffWithinAt
  set y : ℝ → M → ℂ := fun t x ↦ q (t, φ.coord x)
  have hyz (t : ℝ) (z : ball) (hz : z ∈ {z : ball | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}) :
      ∃ w : ball, (w : ℂ) = y t (φ z) ∧ w ∈ {z : ball | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b} := by
    have hz0 : (z : ℂ) ≠ 0 := norm_pos_iff.1 (ha.trans_lt hz.1)
    obtain ⟨h₀, h₁⟩ := hs01 t
    have hz0' : 0 < ‖(z : ℂ)‖ := norm_pos_iff.2 hz0
    have hnorm : ‖y t (φ z)‖ = (1 - s t) * ‖(z : ℂ)‖ + s t * r₀ := by
      have hc : 0 ≤ (1 - s t) + s t * (r₀ / ‖(z : ℂ)‖) :=
        add_nonneg (sub_nonneg.2 h₁) (mul_nonneg h₀ (div_nonneg hr₀0 hz0'.le))
      simp only [y, q, coord_apply, norm_smul, Real.norm_of_nonneg hc]
      field_simp
    have hz2 : ‖(z : ℂ)‖ < 2 := mem_ball_iff.1 z.property
    -- The new radius lies between `‖z‖` and `r₀`.
    have hlo : min ‖(z : ℂ)‖ r₀ ≤ ‖y t (φ z)‖ := by
      rw [hnorm]
      nlinarith [mul_le_mul_of_nonneg_left (min_le_left ‖(z : ℂ)‖ r₀) (sub_nonneg.2 h₁),
        mul_le_mul_of_nonneg_left (min_le_right ‖(z : ℂ)‖ r₀) h₀]
    have hhi : ‖y t (φ z)‖ ≤ max ‖(z : ℂ)‖ r₀ := by
      rw [hnorm]
      nlinarith [mul_le_mul_of_nonneg_left (le_max_left ‖(z : ℂ)‖ r₀) (sub_nonneg.2 h₁),
        mul_le_mul_of_nonneg_left (le_max_right ‖(z : ℂ)‖ r₀) h₀]
    exact ⟨⟨y t (φ z), mem_ball_iff.2 (hhi.trans_lt (max_lt hz2 hr₀))⟩, rfl,
      (lt_min hz.1 har).trans_le hlo, hhi.trans_lt (max_lt hz.2 hrb)⟩
  have hhA (t : ℝ) (x : M) (hx : x ∈ A) :
      ∃ w : ball, (w : ℂ) = y t x ∧ φ w ∈ A := by
    obtain ⟨z, hz, rfl⟩ := hx
    obtain ⟨w, hw, hwA⟩ := hyz t z hz
    exact ⟨w, hw, mem_image_of_mem _ hwA⟩
  have hY : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I n (fun p : ℝ × M ↦ Φ (y p.1 p.2)) (univ ×ˢ A) := by
    refine hΦs.comp (hq.contMDiffOn.comp (contMDiffOn_fst.prodMk_space
      (hφ.comp contMDiffOn_snd fun p (hp : p ∈ univ ×ˢ A) ↦ hAr hp.2)) fun p hp ↦ ⟨trivial, ?_⟩)
      fun p hp ↦ ?_
    · obtain ⟨z, hz, hzp⟩ := hp.2
      simp only [mem_compl_singleton_iff, ← hzp, coord_apply]
      exact norm_pos_iff.1 (ha.trans_lt hz.1)
    · obtain ⟨w, hw, -⟩ := hhA p.1 p.2 hp.2
      rw [mem_preimage, ← hw]
      exact w.property
  have hYA (p : ℝ × M) (hp : p ∈ univ ×ˢ A) : Φ (y p.1 p.2) ∈ A := by
    obtain ⟨w, hw, hwA⟩ := hhA p.1 p.2 hp.2
    rwa [← hw, hΦ]
  have hcomp : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod IF) (I.prod IF) n
      (fun p : (ℝ × M) × F ↦ (Φ (y p.1.1 p.1.2), p.2)) ((univ ×ˢ A) ×ˢ univ) :=
    (hY.comp contMDiffOn_fst fun p (hp : p ∈ (univ ×ˢ A) ×ˢ univ) ↦ hp.1).prodMk contMDiffOn_snd
  have hmaps : MapsTo (fun p : (ℝ × M) × F ↦ (Φ (y p.1.1 p.1.2), p.2)) ((univ ×ˢ A) ×ˢ univ)
      (A ×ˢ univ) := fun p hp ↦ ⟨hYA p.1 hp.1, trivial⟩
  -- The family `h t x = g (φ (y t x))`.
  set h : ℝ → M → K := fun t x ↦ g (Φ (y t x))
  have hyc {t t' : ℝ} (htt' : s t = s t') : h t = h t' := by
    simp only [h, y, q, htt']
  refine ⟨h, hg.comp hcomp hmaps, hg'.comp hcomp hmaps, fun t ht ↦ hyc (by rw [hs0 ht,
    hs0 (by norm_num)]), fun t ht ↦ hyc (by rw [hs1 ht, hs1 (by norm_num)]), ?_, ?_⟩
  · rintro _ ⟨z, -, rfl⟩
    simp only [h, y, q, hs0 (show (0 : ℝ) ≤ 1 / 4 by norm_num), coord_apply, sub_zero, zero_mul,
      add_zero, one_smul, hΦ]
  · rintro _ ⟨z, hz, rfl⟩ w hw
    have hz0 : (z : ℂ) ≠ 0 := norm_pos_iff.1 (ha.trans_lt hz.1)
    have hwz : (w : ℂ) = y 1 (φ z) := by
      rw [hw, coe_phase_apply φ hz0]
      simp only [y, q, hs1 (show (3 / 4 : ℝ) ≤ 1 by norm_num), coord_apply, sub_self, zero_add,
        one_mul, Complex.real_smul, Complex.ofReal_div]
      ring
    simp only [h, ← hwz, hΦ]

/-- **The loop read on a circle of the collar is smooth.** Let `φ` be a `Cⁿ` coordinate disc,
let `0 ≤ r₀ < 2`, and let `g : M → K` have `Cⁿ` uncurried maps `(x, v) ↦ g x v` and
`(x, v) ↦ (g x)⁻¹ v` on `C × F`, for the image `C` of the circle `‖z‖ = r₀`. If
`γ : AddCircle 1 → K` is `g` on that circle,
`γ θ = g (φ (r₀ • AddCircle.toCircle θ))`, then the uncurried maps `(θ, v) ↦ γ θ v` and
`(θ, v) ↦ (γ θ)⁻¹ v` are `Cⁿ`. -/
theorem contMDiff_loop_of_eq_smul_toCircle (φ : CoordinateDisc o)
    (hφ' : ContMDiff 𝓘(ℝ, ℂ) I n φ) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hr₂ : r₀ < 2) {g : M → K}
    (hg : ContMDiffOn (I.prod IF) IF n (fun p : M × F ↦ (g p.1 : TauCeti.Diff IF F N) p.2)
      ((φ '' {z | ‖(z : ℂ)‖ = r₀}) ×ˢ univ))
    (hg' : ContMDiffOn (I.prod IF) IF n
      (fun p : M × F ↦ ((g p.1)⁻¹ : TauCeti.Diff IF F N) p.2)
      ((φ '' {z | ‖(z : ℂ)‖ = r₀}) ×ˢ univ))
    {γ : AddCircle (1 : ℝ) → K}
    (hγ : ∀ θ (w : ball), (w : ℂ) = r₀ • (AddCircle.toCircle θ : ℂ) → γ θ = g (φ w)) :
    ContMDiff (𝓘(ℝ).prod IF) IF n
        (fun p : AddCircle (1 : ℝ) × F ↦ (γ p.1 : TauCeti.Diff IF F N) p.2) ∧
      ContMDiff (𝓘(ℝ).prod IF) IF n
        (fun p : AddCircle (1 : ℝ) × F ↦ ((γ p.1)⁻¹ : TauCeti.Diff IF F N) p.2) := by
  -- The circle of radius `r₀`, as a map to the ball.
  have hnorm (θ : AddCircle (1 : ℝ)) : ‖r₀ • (AddCircle.toCircle θ : ℂ)‖ = r₀ := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr₀]
  set c : AddCircle (1 : ℝ) → ball := fun θ ↦ ⟨_, mem_ball_iff.2 ((hnorm θ).trans_lt hr₂)⟩
  have hc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) n c := (TauCeti.ContMDiff.subtypeVal_comp_iff ball c).1
    ((contDiff_const_smul r₀).comp_contMDiff (AddCircle.contMDiff_coe_toCircle n))
  have hcomp : ContMDiff (𝓘(ℝ).prod IF) (I.prod IF) n
      (fun p : AddCircle (1 : ℝ) × F ↦ (φ (c p.1), p.2)) :=
    ((hφ'.comp hc).comp contMDiff_fst).prodMk contMDiff_snd
  have hmaps : MapsTo (fun p : AddCircle (1 : ℝ) × F ↦ (φ (c p.1), p.2)) univ
      ((φ '' {z | ‖(z : ℂ)‖ = r₀}) ×ˢ univ) := fun p _ ↦ ⟨⟨c p.1, hnorm p.1, rfl⟩, trivial⟩
  have hγc (θ : AddCircle (1 : ℝ)) : γ θ = g (φ (c θ)) := hγ θ (c θ) rfl
  refine ⟨contMDiffOn_univ.1 ((hg.comp hcomp.contMDiffOn hmaps).congr fun p _ ↦ ?_),
    contMDiffOn_univ.1 ((hg'.comp hcomp.contMDiffOn hmaps).congr fun p _ ↦ ?_)⟩ <;>
    simp only [hγc, Function.comp_apply]

/-- The angular coordinate of a coordinate disc, as a point of `AddCircle 1`: the point that
`AddCircle.toCircle` sends to `φ.phase x` (`toCircle_angle`). -/
noncomputable def angle (φ : CoordinateDisc o) (x : M) : AddCircle (1 : ℝ) :=
  (AddCircle.homeomorphCircle one_ne_zero).symm (φ.phase x)

theorem angle_def (φ : CoordinateDisc o) (x : M) :
    φ.angle x = (AddCircle.homeomorphCircle one_ne_zero).symm (φ.phase x) :=
  (rfl)

/-- `AddCircle.toCircle` sends the angle of a coordinate disc to its phase. -/
@[simp]
theorem toCircle_angle (φ : CoordinateDisc o) (x : M) :
    AddCircle.toCircle (φ.angle x) = φ.phase x := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero, angle_def, Homeomorph.apply_symm_apply]

/-- **A smooth angle on the collar.** If the coordinate of a coordinate disc `φ` is `Cⁿ` on the
range of `φ`, then its angle `φ.angle` in `AddCircle 1`, which `AddCircle.toCircle` sends to
`φ.phase`, is `Cⁿ` on the points of that range where the coordinate does not vanish. -/
theorem contMDiffOn_angle (φ : CoordinateDisc o)
    (hφ : ContMDiffOn I 𝓘(ℝ, ℂ) n φ.coord (range φ)) :
    ContMDiffOn I 𝓘(ℝ) n φ.angle {x ∈ range φ | φ.coord x ≠ 0} := by
  have h := (AddCircle.diffeomorphCircle (1 : ℝ) n).symm.contMDiff.comp_contMDiffOn
    ((Circle.contMDiffOn_exp_arg (n := n)).comp (hφ.mono (sep_subset _ _)) fun _ hx ↦ hx.2)
  exact h.congr fun x _ ↦ by
    simp only [Function.comp_apply, AddCircle.coe_diffeomorphCircle_symm, angle_def, phase_def]

end CoordinateDisc

section Clutching

variable {M : Type} [TopologicalSpace M] [T2Space M] {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ChartedSpace E M]
  {o : TauCeti.HomologicalOrientation M E 2}
  {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {I : ModelWithCorners ℝ EM HM} [ChartedSpace HM M]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] {HF : Type*} [TopologicalSpace HF]
  {IF : ModelWithCorners ℝ EF HF} {F : Type*} [TopologicalSpace F] [ChartedSpace HF F]
  {N : ℕ∞ω} {K : Subgroup (TauCeti.Diff IF F N)} {n : ℕ∞}
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  {EP' : Type*} [NormedAddCommGroup EP'] [NormedSpace ℝ EP'] {HP' : Type*}
  [TopologicalSpace HP'] {IP' : ModelWithCorners ℝ EP' HP'} {P' : Type*} [TopologicalSpace P']
  [ChartedSpace HP' P'] {π : P → M} {π' : P' → M}

/-- **Homotopic clutching maps give isomorphic bundles.** Let `π : P → M` and `π' : P' → M` be
maps to a surface `M` with fibre `F`, let `U` be open, and let `φ i`, for finitely many `i`, be
coordinate discs of `M` whose coordinates are `Cⁿ`. For radii `0 ≤ a < b ≤ 2`, suppose that
`U` and the images `D i` of the discs `‖z‖ < b` cover `M`, with the `D i` pairwise disjoint.
Let `e₀`, `e₀'` be trivializations of `π`, `π'` over `U`, and `e i`, `e' i` trivializations
over `D i`, all `Cⁿ` with `Cⁿ` inverses. Suppose that `h i : ℝ → M → K`, for a subgroup `K` of
the diffeomorphisms of `F`, has `Cⁿ` uncurried maps `(t, x, v) ↦ h i t x v` and
`(t, x, v) ↦ (h i t x)⁻¹ v` on `[0, 1] × A i × F`, for the image `A i` of the annulus
`a < ‖z‖ < b`, and that on `U ∩ A i` it is a homotopy from the coordinate change of `e₀` and
`e i` to that of `e₀'` and `e' i`. Then some `Cⁿ` diffeomorphism `Φ : P ≃ P'` lies over `M`:
`π' ∘ Φ = π`. -/
theorem exists_diffeomorph_of_homotopic_clutching {ι : Type*} [Finite ι] {U : Set M}
    (hU : IsOpen U) (φ : ι → CoordinateDisc o)
    (hφ : ∀ i, ContMDiffOn I 𝓘(ℝ, ℂ) n (φ i).coord (range (φ i))) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) (hb : b ≤ 2)
    (hcover : ∀ x, x ∈ U ∨ ∃ i, x ∈ φ i '' {z | ‖(z : ℂ)‖ < b})
    (hdisj : Pairwise fun i j ↦
      Disjoint (φ i '' {z | ‖(z : ℂ)‖ < b}) (φ j '' {z | ‖(z : ℂ)‖ < b}))
    {e₀ : Bundle.Trivialization F π} {e : ι → Bundle.Trivialization F π}
    {e₀' : Bundle.Trivialization F π'} {e' : ι → Bundle.Trivialization F π'} (he₀U : U ⊆ e₀.baseSet)
    (heD : ∀ i, φ i '' {z | ‖(z : ℂ)‖ < b} ⊆ (e i).baseSet) (he₀'U : U ⊆ e₀'.baseSet)
    (he'D : ∀ i, φ i '' {z | ‖(z : ℂ)‖ < b} ⊆ (e' i).baseSet)
    (he₀ : e₀.IsContMDiff n I IF IP) (he : ∀ i, (e i).IsContMDiff n I IF IP)
    (he₀' : e₀'.IsContMDiff n I IF IP') (he' : ∀ i, (e' i).IsContMDiff n I IF IP')
    {h : ι → ℝ → M → K}
    (hh : ∀ i, ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod IF) IF n
      (fun p : (ℝ × M) × F ↦ (h i p.1.1 p.1.2 : TauCeti.Diff IF F N) p.2)
      ((Icc 0 1 ×ˢ (φ i '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b})) ×ˢ univ))
    (hh' : ∀ i, ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod IF) IF n
      (fun p : (ℝ × M) × F ↦ ((h i p.1.1 p.1.2)⁻¹ : TauCeti.Diff IF F N) p.2)
      ((Icc 0 1 ×ˢ (φ i '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b})) ×ˢ univ))
    (hh₀ : ∀ i, ∀ x ∈ U ∩ φ i '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}, ∀ v,
      e₀.coordChange (e i) x v = (h i 0 x : TauCeti.Diff IF F N) v)
    (hh₁ : ∀ i, ∀ x ∈ U ∩ φ i '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b}, ∀ v,
      e₀'.coordChange (e' i) x v = (h i 1 x : TauCeti.Diff IF F N) v) :
    ∃ Φ : P ≃ₘ^n⟮IP, IP'⟯ P', ∀ p, π' (Φ p) = π p := by
  classical
  -- Radii `a < a' < b' < b` for the cut-off.
  obtain ⟨a', b', ha', haa', hab', hb'b⟩ : ∃ a' b' : ℝ, 0 ≤ a' ∧ a < a' ∧ a' < b' ∧ b' < b :=
    ⟨(2 * a + b) / 3, (a + 2 * b) / 3, by linarith, by linarith, by linarith, by linarith⟩
  set D : ι → Set M := fun i ↦ φ i '' {z | ‖(z : ℂ)‖ < b}
  choose k hks hks' hk1 hkh using fun i ↦ (φ i).exists_contMDiffOn_cutoff_homotopy (hφ i) ha'
    haa' hab' (hh i) (hh' i)
  clear hk1
  -- The cover: `U` minus the closed discs of radius `b'`, and the discs `D i`.
  set C : Set M := ⋃ i, φ i '' {z | ‖(z : ℂ)‖ ≤ b'}
  have hCc : IsClosed C := isClosed_iUnion_of_finite fun i ↦
    ((φ i).isCompact_image_closedBall (show b' < 2 by linarith)).isClosed
  have hV (x : M) : x ∈ U \ C ∨ ∃ i, x ∈ D i := by
    rcases hcover x with hx | hx
    · by_cases hxC : x ∈ C
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hxC
        have hzb : ‖(z : ℂ)‖ < b := by simp only [mem_ofPred_eq] at hz; linarith
        exact Or.inr ⟨i, z, hzb, rfl⟩
      · exact Or.inl ⟨hx, hxC⟩
    · exact Or.inr hx
  -- On `U \ C`, a point of `D i` lies where the cut-off is `h i 1 * (h i 0)⁻¹`.
  have hkU (i : ι) (x : M) (hx : x ∈ (U \ C) ∩ D i) (v : F) :
      e₀'.coordChange (e' i) x v =
        (k i x : TauCeti.Diff IF F N) (e₀.coordChange (e i) x v) := by
    obtain ⟨⟨hxU, hxC⟩, z, hz, rfl⟩ := hx
    have hzb' : b' ≤ ‖(z : ℂ)‖ :=
      le_of_lt (not_le.1 fun h' ↦ hxC (mem_iUnion.2 ⟨i, z, h', rfl⟩))
    have hxA : φ i z ∈ U ∩ φ i '' {z | a < ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ < b} :=
      ⟨hxU, z, ⟨by linarith, hz⟩, rfl⟩
    rw [hkh i z hzb' hz, hh₀ i _ hxA, hh₁ i _ hxA,
      Subgroup.coe_mul, Subgroup.coe_inv, Diffeomorph.mul_apply, Diffeomorph.inv_apply,
      Diffeomorph.symm_apply_apply]
  obtain ⟨Φ, hΦ, -⟩ := Bundle.Trivialization.exists_diffeomorph_of_disjoint_cover (hU.sdiff hCc)
    (fun i ↦ (φ i).isOpen_image_ball b)
    hV hdisj (sdiff_subset.trans he₀U) heD (sdiff_subset.trans he₀'U) he'D he₀ he he₀' he'
    (k := fun i x ↦ (k i x : TauCeti.Diff IF F N).toEquiv)
    hks (fun i ↦ (hks' i).congr fun q _ ↦ by
      simp only [Diffeomorph.toEquiv_coe_symm, Diffeomorph.inv_apply]) hkU
  exact ⟨Φ, hΦ⟩

end Clutching

end SymplecticGeometry

end
