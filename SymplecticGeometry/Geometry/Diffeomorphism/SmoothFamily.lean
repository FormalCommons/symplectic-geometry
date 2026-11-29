/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import SymplecticGeometry.Geometry.Manifold.IsManifold.ChartBall
public import TauCeti.Geometry.Diffeomorphism.Group
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import TauCeti.Geometry.Manifold.Diffeomorph.Family

/-!
# Families of self-diffeomorphisms that are jointly smooth on a set

A family `f : P → TauCeti.Diff I M n` of self-diffeomorphisms of `M` is jointly `C^m` on `s ⊆ P`
when its uncurried map `(x, v) ↦ f x v` is `C^m` on `s ×ˢ univ`. Tau Ceti's
`TauCeti/Geometry/Diffeomorphism/Group.lean` treats families that are jointly smooth on all of
`P`; this file gives the forms of two of its facts on a set, and the form on an open set of
Tau Ceti's `Diffeomorph.contMDiff_symm_family`
(`TauCeti/Geometry/Manifold/Diffeomorph/Family.lean`), which says that the inverses of a jointly
smooth family form one. It also cuts a family that is jointly smooth only on a set containing a
chart ball down to one that is jointly smooth on the whole parameter space and trivial outside
that ball.

## Main results

* `Diffeomorph.contMDiffOn_mul_apply`: the pointwise product of two families that are jointly
  `C^m` on `s` is jointly `C^m` on `s`. It is `Diffeomorph.contMDiff_mul_apply` on a set, with
  the same proof.
* `Diffeomorph.contMDiffOn_apply_of_eqOn_one`: a family equal to `1` on `s` is jointly `C^m` on
  `s`.
* `Diffeomorph.contMDiff_toList_prod_apply`, `Diffeomorph.contMDiff_toList_prod_inv_apply`: the
  pointwise product of finitely many jointly `C^m` families, taken in the order of
  `Finset.toList`, is jointly `C^m`, and so are its inverses when those of the factors are. They
  are Tau Ceti's `Diffeomorph.contMDiff_list_prod_apply` for the list `s.toList`, and for its
  reverse with the inverse families.
* `Diffeomorph.contMDiffOn_inv_apply_of_isOpen`: over a real or complex field, the inverses of a
  family that is jointly `C^n` on an open set `s`, `1 ≤ n`, of a boundaryless `P` are jointly
  `C^n` on `s`, when `M` is boundaryless and the model spaces are complete. It is
  `Diffeomorph.contMDiff_symm_family` applied to the family over `s`, read as a manifold.
* `Diffeomorph.exists_contMDiff_family_eqOn_mul_inv_chartBall`: a family `g` in a subgroup of
  the diffeomorphisms of `Z` that, with its pointwise inverse, is jointly smooth on a set
  containing `chartBall J q (2 * r)` gives a family in the subgroup that, with its pointwise
  inverse, is jointly smooth everywhere, equal to `g x * (g q)⁻¹` on `chartBall J q r` and to `1`
  outside `chartBall J q (2 * r)`. It composes `g` with the map of
  `SymplecticGeometry.exists_contMDiff_eqOn_id_chartBall`.
-/

public section

open Set
open scoped Manifold ContDiff

namespace Diffeomorph

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P] {m : ℕ∞ω} {s : Set P}

/-- The pointwise product of two families of self-diffeomorphisms that are jointly `C^m` on
`s ×ˢ univ` is jointly `C^m` on `s ×ˢ univ`. -/
theorem contMDiffOn_mul_apply {f g : P → M ≃ₘ^n⟮I, I⟯ M}
    (hf : ContMDiffOn (I'.prod I) I m (fun q : P × M ↦ f q.1 q.2) (s ×ˢ univ))
    (hg : ContMDiffOn (I'.prod I) I m (fun q : P × M ↦ g q.1 q.2) (s ×ˢ univ)) :
    ContMDiffOn (I'.prod I) I m (fun q : P × M ↦ (f q.1 * g q.1) q.2) (s ×ˢ univ) :=
  hf.comp (contMDiffOn_fst.prodMk hg) fun _ hq ↦ ⟨hq.1, trivial⟩

/-- A family of self-diffeomorphisms that is `1` on `s` is jointly `C^m` on `s ×ˢ univ`. -/
theorem contMDiffOn_apply_of_eqOn_one {f : P → M ≃ₘ^n⟮I, I⟯ M} (hf : EqOn f 1 s) :
    ContMDiffOn (I'.prod I) I m (fun q : P × M ↦ f q.1 q.2) (s ×ˢ univ) :=
  contMDiffOn_snd.congr fun q hq ↦ by rw [hf hq.1, Pi.one_apply, one_apply]

section ToList

variable {ι : Type*} {s : Finset ι} {φ : ι → P → M ≃ₘ^n⟮I, I⟯ M}

/-- The pointwise product, in the order of `s.toList`, of jointly `C^m` families `φ i` of
self-diffeomorphisms, `i ∈ s`, is jointly `C^m`. -/
theorem contMDiff_toList_prod_apply
    (hφ : ∀ i ∈ s, ContMDiff (I'.prod I) I m fun q : P × M ↦ φ i q.1 q.2) :
    ContMDiff (I'.prod I) I m fun q : P × M ↦ (s.toList.map (φ · q.1)).prod q.2 :=
  (contMDiff_list_prod_apply (s.toList.map φ) (by simpa using hφ)).congr fun q ↦ by
    simp [List.map_map, Function.comp_def]

/-- The inverses of the pointwise product, in the order of `s.toList`, of families `φ i` of
self-diffeomorphisms, `i ∈ s`, are jointly `C^m` when the inverses of each `φ i` are. -/
theorem contMDiff_toList_prod_inv_apply
    (hφ : ∀ i ∈ s, ContMDiff (I'.prod I) I m fun q : P × M ↦ (φ i q.1)⁻¹ q.2) :
    ContMDiff (I'.prod I) I m fun q : P × M ↦ (s.toList.map (φ · q.1)).prod⁻¹ q.2 :=
  (contMDiff_list_prod_apply (s.toList.map fun i x ↦ (φ i x)⁻¹).reverse
    (by simpa using hφ)).congr fun q ↦ by
    simp [List.prod_inv_reverse, List.map_reverse, List.map_map, Function.comp_def]

end ToList

section Inv

variable {𝕂 : Type*} [RCLike 𝕂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕂 E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕂 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕂 E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners 𝕂 E' H'} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H' P] {n : ℕ∞ω} [IsManifold I n M] [BoundarylessManifold I M]
  [IsManifold I' n P] [BoundarylessManifold I' P] {s : Set P}

/-- The inverses of a family of self-diffeomorphisms that is jointly `C^n` on `s ×ˢ univ`, for an
open set `s` and `1 ≤ n`, are jointly `C^n` on `s ×ˢ univ`. -/
theorem contMDiffOn_inv_apply_of_isOpen {f : P → M ≃ₘ^n⟮I, I⟯ M} (hs : IsOpen s) (hn : 1 ≤ n)
    (hf : ContMDiffOn (I'.prod I) I n (fun q : P × M ↦ f q.1 q.2) (s ×ˢ univ)) :
    ContMDiffOn (I'.prod I) I n (fun q : P × M ↦ (f q.1)⁻¹ q.2) (s ×ˢ univ) := by
  let U : TopologicalSpace.Opens P := ⟨s, hs⟩
  let W : TopologicalSpace.Opens (P × M) := ⟨s ×ˢ univ, hs.prod isOpen_univ⟩
  have hU : ContMDiff (I'.prod I) I n fun z : U × M ↦ f z.1 z.2 :=
    hf.comp_contMDiff ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)
      fun z ↦ ⟨z.1.property, mem_univ _⟩
  -- The first coordinate of a point of `W = s ×ˢ univ`, as a point of `U`.
  have hWU : ContMDiff (I'.prod I) I' n fun z : W ↦ (⟨(z : P × M).1, z.property.1⟩ : U) :=
    contMDiff_fst.restrict_opens fun _ ↦ rfl
  refine contMDiff_subtype_iff (U := W) (f := fun q : P × M ↦ (f q.1)⁻¹ q.2) |>.1 ?_
  exact ((contMDiff_symm_family (f := fun x : U ↦ f x) hU hn).comp
    (hWU.prodMk (contMDiff_snd.comp contMDiff_subtypeVal))).congr fun _ ↦ by simp

end Inv

section ChartBall

open SymplecticGeometry

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [T2Space B] [IsManifold J ∞ B]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] {K : Subgroup (Z ≃ₘ⟮IZ, IZ⟯ Z)}

/-- **Cutting a family in a subgroup of diffeomorphisms down to a chart ball.** Let `g : B → K`
be a family such that `(x, v) ↦ g x v` and `(x, v) ↦ (g x)⁻¹ v` are smooth on `U ×ˢ univ`, and
let the ball of radius `2 * r > 0` about the chart point of `q` lie in the target of
`extChartAt J q`, with `chartBall J q (2 * r) ⊆ U`. Then there is a family `g' : B → K` with
`(x, v) ↦ g' x v` and `(x, v) ↦ (g' x)⁻¹ v` smooth on all of `B × Z`, equal to `g x * (g q)⁻¹`
on `chartBall J q r` and to `1` outside `chartBall J q (2 * r)`. -/
theorem exists_contMDiff_family_eqOn_mul_inv_chartBall {U : Set B} (g : B → K)
    (hg : ContMDiffOn (J.prod IZ) IZ ∞ (fun x : B × Z ↦ (g x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) x.2) (U ×ˢ univ))
    (hg_inv : ContMDiffOn (J.prod IZ) IZ ∞
      (fun x : B × Z ↦ (g x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ x.2) (U ×ˢ univ))
    {q : B} {r : ℝ} (hr : 0 < r)
    (h2r : Metric.ball (extChartAt J q q) (2 * r) ⊆ (extChartAt J q).target)
    (hU : (chartBall J q (2 * r) : Set B) ⊆ U) :
    ∃ g' : B → K,
      ContMDiff (J.prod IZ) IZ ∞ (fun x : B × Z ↦ (g' x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z) x.2) ∧
      ContMDiff (J.prod IZ) IZ ∞ (fun x : B × Z ↦ (g' x.1 : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹ x.2) ∧
      EqOn g' (fun x ↦ g x * (g q)⁻¹) (chartBall J q r) ∧
      ∀ x ∉ chartBall J q (2 * r), g' x = 1 := by
  obtain ⟨ρ, hρ, hρr, hρ2r, hρmem⟩ := exists_contMDiff_eqOn_id_chartBall (n := ⊤) hr h2r
  have hρU (x : B × Z) : (ρ x.1, x.2) ∈ U ×ˢ (univ : Set Z) := ⟨hU (hρmem x.1), mem_univ _⟩
  refine ⟨fun x ↦ g (ρ x) * (g q)⁻¹, ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · -- `g' x v = g (ρ x) ((g q)⁻¹ v)`.
    exact hg.comp_contMDiff ((hρ.comp contMDiff_fst).prodMk
      (((g q : Z ≃ₘ⟮IZ, IZ⟯ Z)⁻¹).contMDiff.comp contMDiff_snd)) fun x ↦ hρU _
  · -- `(g' x)⁻¹ v = g q ((g (ρ x))⁻¹ v)`.
    refine ((g q : Z ≃ₘ⟮IZ, IZ⟯ Z).contMDiff.comp (hg_inv.comp_contMDiff
      ((hρ.comp contMDiff_fst).prodMk contMDiff_snd) hρU)).congr fun x ↦ ?_
    simp [mul_apply, inv_apply]
  · simp [hρr hx]
  · simp [hρ2r x hx]

end ChartBall

end Diffeomorph

end
