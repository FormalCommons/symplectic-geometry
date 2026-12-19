/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import SymplecticGeometry.Geometry.Manifold.Diffeomorph.RestrictScalars
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import TauCeti.Geometry.Manifold.Morse.ScalarComposition
import TauCeti.Geometry.Manifold.RegularValue.Open
import TauCeti.Order.Interval.Finite

/-!
# The critical set of a map between manifolds

The critical set `criticalSet I I' f` of a map `f : M → N` between manifolds over a nontrivially
normed field is the set of points at which `f` is not a regular point in the sense of Tau Ceti's
`TauCeti.IsRegularPoint`, that is, at which the manifold derivative of `f` is not surjective.
Tau Ceti's own `criticalPoints` is the corresponding notion for real-valued functions only, and
`SymplecticGeometry.criticalSet_eq_criticalPoints` identifies the two for maps into `ℝ`.

## Main results

* `SymplecticGeometry.mem_criticalSet_iff`, `SymplecticGeometry.notMem_criticalSet_iff` and
  `SymplecticGeometry.compl_criticalSet`: the critical set is the complement of the regular points.
* `TauCeti.IsRegularValue.notMem_criticalSet` and
  `TauCeti.IsRegularValue.apply_ne_of_mem_criticalSet`: no point of the critical set lies over a
  regular value, one direction of Tau Ceti's `TauCeti.isRegularValue_iff_notMem_image`.
* `TauCeti.IsRegularValue.of_eqOn_compl`: changing a map on a closed set keeps a regular value
  that the new map does not take there, since regularity depends only on the germ
  (`TauCeti.IsRegularPoint.congr_of_eventuallyEq`).
* `TauCeti.IsRegularValue.of_eqOn_of_le` and `TauCeti.IsRegularValue.of_eqOn_nhdsSet_of_lt`:
  the two barriers for a real-valued `g` that agrees with `f` off a band. A regular value of `f`
  above a level `c` stays regular for a `g` equal to `f` above `c` and at most `c` below it; one
  at most `a` stays regular for a `g` equal to `f` near `{f ≤ a}` and above `a` elsewhere.
* `TauCeti.IsRegularValue.of_image_criticalSet_subset`: a map whose critical values are all
  critical values of another map has each regular value of that map as a regular value.
* `SymplecticGeometry.exists_isRegularValue_criticalPoints_inter_preimage_Ioc_eq_singleton`: the
  lowest of finitely many critical points above a level, with distinct values, is the only one
  below some regular value.
* `IsLocalDiffeomorph.criticalSet_comp`: precomposing a map with a local diffeomorphism pulls
  its critical set back, by Tau Ceti's `IsLocalDiffeomorphAt.isRegularPoint_comp_iff`.
* `SymplecticGeometry.isRegularPoint_comp_val_iff` and
  `SymplecticGeometry.isRegularValue_comp_val_iff`: the regular points and the regular values of
  the restriction of a map to an open subset, in terms of the map itself.
* `SymplecticGeometry.criticalSet_comp_val`: the critical set of the restriction of a map to an
  open subset is the preimage of the critical set of the map.
* `SymplecticGeometry.image_val_criticalSet_comp_val`: the critical points of the restriction of
  a map to an open subset are those of the map that lie in the subset.
* `SymplecticGeometry.isClosed_criticalSet`: the critical set of a `C¹` map into a
  finite-dimensional manifold is closed, by Tau Ceti's `TauCeti.isOpen_setOf_isRegularPoint`.
* `Diffeomorph.comp_isRegularPoint_iff`, `Diffeomorph.comp_isRegularValue_iff` and
  `Diffeomorph.criticalSet_comp`: postcomposing with a diffeomorphism changes neither the regular
  points, nor the regular values (moved by the diffeomorphism), nor the critical set. This is the
  counterpart, for the target, of Tau Ceti's `Diffeomorph.isRegularPoint_comp_iff`.
* `Diffeomorph.comp_isRegularPoint_iff_restrictScalars'`,
  `Diffeomorph.comp_isRegularValue_iff_restrictScalars'` and
  `Diffeomorph.criticalSet_comp_restrictScalars'`: the same for a diffeomorphism over a larger
  field, such as a biholomorphism, seen over the smaller field by `Diffeomorph.restrictScalars'`.
* `TauCeti.IsRegularPoint.restrictScalars'`: a map differentiable over a larger field and regular
  for its self models is regular for the self models over the smaller field.
* `TauCeti.isRegularValue_add_const_iff` and `TauCeti.isRegularValue_sub_const_iff`: adding a
  constant to a map into a normed space, or subtracting one, moves its regular values by that
  constant, by Tau Ceti's `TauCeti.mvfderiv_add_const`.
* `SymplecticGeometry.criticalSet_eq_criticalPoints`: for a real-valued function the critical
  set is Tau Ceti's `TauCeti.criticalPoints`, by
  `TauCeti.isRegularPoint_iff_notMem_criticalPoints`.
* `TauCeti.isRegularValue_of_forall_notMem_Icc`: the lower end of an interval `[d, c]` that holds
  no critical value of a real-valued function is a regular value of it.
* `TauCeti.IsRegularValue.scalar_comp`: postcomposing a real-valued function with an injective
  `φ : ℝ → ℝ` whose derivative does not vanish at its values moves its regular values by `φ`,
  since it keeps its critical points (`TauCeti.mem_criticalPoints_scalar_comp_iff`).
-/

public section

open TauCeti
open scoped Manifold Topology

namespace SymplecticGeometry

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners 𝕜 E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] (I' : ModelWithCorners 𝕜 E' H')
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The critical set of a map `f : M → N` between manifolds: the points at which the manifold
derivative of `f` is not surjective, the complement of the regular points of Tau Ceti's
`IsRegularPoint`. -/
def criticalSet (f : M → N) : Set M :=
  {x | ¬ IsRegularPoint I I' f x}

theorem criticalSet_def (f : M → N) : criticalSet I I' f = {x | ¬ IsRegularPoint I I' f x} :=
  (rfl)

variable {I I'}

@[simp]
theorem mem_criticalSet_iff {f : M → N} {x : M} :
    x ∈ criticalSet I I' f ↔ ¬ IsRegularPoint I I' f x := by
  rw [criticalSet_def, Set.mem_ofPred_eq]

/-- A point lies outside the critical set of `f` exactly when it is a regular point of `f`. -/
theorem notMem_criticalSet_iff {f : M → N} {x : M} :
    x ∉ criticalSet I I' f ↔ IsRegularPoint I I' f x := by
  rw [mem_criticalSet_iff, not_not]

/-- The complement of the critical set is the set of regular points. -/
theorem compl_criticalSet (f : M → N) :
    (criticalSet I I' f)ᶜ = {x | IsRegularPoint I I' f x} := by
  ext x
  simp

/-- A point of the fibre of `f` over a regular value is not in the critical set of `f`. -/
theorem _root_.TauCeti.IsRegularValue.notMem_criticalSet {f : M → N} {x : M} {y : N}
    (hy : IsRegularValue I I' f y) (hx : f x = y) : x ∉ criticalSet I I' f :=
  fun hc ↦ mem_criticalSet_iff.1 hc (hy.isRegularPoint hx)

/-- A critical point of `f` is never mapped to a regular value of `f`. -/
theorem _root_.TauCeti.IsRegularValue.apply_ne_of_mem_criticalSet {f : M → N} {x : M} {y : N}
    (hy : IsRegularValue I I' f y) (hx : x ∈ criticalSet I I' f) : f x ≠ y :=
  fun h ↦ hy.notMem_criticalSet h hx

/-- Let `g` agree with `f` off a closed set `K`. Then a regular value of `f` that `g` does not take
on `K` is a regular value of `g`. -/
theorem _root_.TauCeti.IsRegularValue.of_eqOn_compl {f g : M → N} {K : Set M} {y : N}
    (hy : IsRegularValue I I' f y) (hK : IsClosed K) (hfg : Set.EqOn g f Kᶜ)
    (hyK : y ∉ g '' K) : IsRegularValue I I' g y := isRegularValue_iff.2 fun x hx ↦ by
  have hxK : x ∉ K := fun h ↦ hyK ⟨x, h, hx⟩
  exact (hy.isRegularPoint ((hfg hxK).symm.trans hx)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds hxK) hfg)

/-- Let `g` be a real-valued function that agrees with `f` above a level `c` and stays at most
`c` where `f ≤ c`. Then every regular value `v > c` of `f` is a regular value of `g`. -/
theorem _root_.TauCeti.IsRegularValue.of_eqOn_of_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℝ} {c v : ℝ}
    (hv : IsRegularValue I 𝓘(ℝ) f v) (hcv : c < v) (hgf : Set.EqOn g f (f ⁻¹' Set.Ioi c))
    (hg : ∀ x, f x ≤ c → g x ≤ c) : IsRegularValue I 𝓘(ℝ) g v := by
  refine isRegularValue_iff.2 fun x hx ↦ ?_
  have hfx : c < f x := lt_of_not_ge fun h ↦ (hx ▸ hg x h).not_gt hcv
  have hr := hv.isRegularPoint ((hgf hfx).symm.trans hx)
  exact hr.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    (hr.mdifferentiableAt.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hfx)) hgf)

/-- Let `g` be a real-valued function that agrees with `f` on a neighbourhood `U` of the
sublevel set `{f ≤ a}` and stays above `a` where `f > a`. Then every regular value `v ≤ a` of `f`
is a regular value of `g`. -/
theorem _root_.TauCeti.IsRegularValue.of_eqOn_nhdsSet_of_lt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f g : M → ℝ} {a v : ℝ}
    (hv : IsRegularValue I 𝓘(ℝ) f v) (hva : v ≤ a) {U : Set M}
    (hU : U ∈ 𝓝ˢ (f ⁻¹' Set.Iic a)) (hgf : Set.EqOn g f U)
    (hg : ∀ x, a < f x → a < g x) : IsRegularValue I 𝓘(ℝ) g v := by
  refine hv.of_eqOn_compl isOpen_interior.isClosed_compl
    (fun x hx ↦ hgf (interior_subset (not_not.1 hx))) ?_
  rintro ⟨x, hx, rfl⟩
  exact (hg x (lt_of_not_ge fun h ↦ hx (subset_interior_iff_mem_nhdsSet.2 hU h))).not_ge hva

/-- Let `g : M₂ → N` and `f : M → N` be maps such that every critical value of `g` is a critical
value of `f`. Then every regular value of `f` is a regular value of `g`. -/
theorem _root_.TauCeti.IsRegularValue.of_image_criticalSet_subset
    {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners 𝕜 E₂ H₂}
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] {f : M → N} {g : M₂ → N} {y : N}
    (h : g '' criticalSet I₂ I' g ⊆ f '' criticalSet I I' f) (hy : IsRegularValue I I' f y) :
    IsRegularValue I₂ I' g y := isRegularValue_iff.2 fun x hx ↦ by
  by_contra hreg
  obtain ⟨z, hz, hzx⟩ := h ⟨x, mem_criticalSet_iff.2 hreg, rfl⟩
  exact hy.notMem_criticalSet (hzx.trans hx) hz

/-- The critical set of a `C¹` map into a finite-dimensional manifold is closed. -/
theorem isClosed_criticalSet [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E'] [IsManifold I 1 M]
    [IsManifold I' 1 N] {f : M → N} {n : WithTop ℕ∞} (hf : ContMDiff I I' n f) (hn : 1 ≤ n) :
    IsClosed (criticalSet I I' f) := by
  rw [← isOpen_compl_iff, compl_criticalSet]
  exact isOpen_setOf_isRegularPoint hf hn

/-- Precomposing a map `f` with a `C^n` local diffeomorphism `φ` (`n ≠ 0`) pulls the critical
set of `f` back by `φ`. -/
theorem _root_.IsLocalDiffeomorph.criticalSet_comp {n : WithTop ℕ∞}
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners 𝕜 E'' H''} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H'' M']
    {φ : M' → M} (hφ : IsLocalDiffeomorph I'' I n φ) (hn : n ≠ 0) (f : M → N) :
    criticalSet I'' I' (f ∘ φ) = φ ⁻¹' criticalSet I I' f := by
  ext x
  simp [mem_criticalSet_iff, (hφ x).isRegularPoint_comp_iff hn]

/-- A point of an open subset `U` is a regular point of the restriction of `f` to `U` exactly
when it is a regular point of `f`. -/
theorem isRegularPoint_comp_val_iff (U : TopologicalSpace.Opens M) {f : M → N} {x : U} :
    IsRegularPoint I I' (fun y : U ↦ f y) x ↔ IsRegularPoint I I' f x :=
  (isLocalDiffeomorph_subtype_val (I := I) (U := U) (n := 1) x).isRegularPoint_comp_iff
    one_ne_zero

/-- A value `y` is a regular value of the restriction of `f` to an open subset `U` exactly when
every point of `U` over `y` is a regular point of `f`. -/
theorem isRegularValue_comp_val_iff (U : TopologicalSpace.Opens M) {f : M → N} {y : N} :
    IsRegularValue I I' (fun x : U ↦ f x) y ↔ ∀ x ∈ U, f x = y → IsRegularPoint I I' f x := by
  simp only [isRegularValue_iff, isRegularPoint_comp_val_iff, Subtype.forall]

/-- A point of an open subset `U` is a critical point of the restriction of `f` to `U` exactly
when it is a critical point of `f`. -/
theorem criticalSet_comp_val (U : TopologicalSpace.Opens M) (f : M → N) :
    criticalSet I I' (fun x : U ↦ f x) = Subtype.val ⁻¹' criticalSet I I' f :=
  (isLocalDiffeomorph_subtype_val (I := I) (U := U) (n := 1)).criticalSet_comp one_ne_zero f

/-- The critical points of the restriction of `f` to an open subset `U` are, as points of `M`,
the critical points of `f` that lie in `U`. -/
theorem image_val_criticalSet_comp_val (U : TopologicalSpace.Opens M) (f : M → N) :
    Subtype.val '' criticalSet I I' (fun x : U ↦ f x) = criticalSet I I' f ∩ U := by
  rw [criticalSet_comp_val, Set.image_preimage_eq_inter_range, Subtype.range_val]

/-- Postcomposing a map with a `C^n` diffeomorphism (`n ≠ 0`) preserves regular points. -/
theorem _root_.Diffeomorph.comp_isRegularPoint_iff {n : WithTop ℕ∞}
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners 𝕜 E'' H''} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N']
    (Φ : N ≃ₘ^n⟮I', I''⟯ N') (hn : n ≠ 0) {f : M → N} {x : M} :
    IsRegularPoint I I'' (Φ ∘ f) x ↔ IsRegularPoint I I' f x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ((Φ.isLocalDiffeomorph _).isRegularPoint hn).comp h⟩
  have := ((Φ.symm.isLocalDiffeomorph _).isRegularPoint hn).comp h
  rwa [← Function.comp_assoc, ← Diffeomorph.coe_trans, Diffeomorph.self_trans_symm,
    Diffeomorph.coe_refl, Function.id_comp] at this

/-- Postcomposing a map with a `C^n` diffeomorphism `Φ` (`n ≠ 0`) preserves regular values:
`Φ y` is a regular value of `Φ ∘ f` exactly when `y` is one of `f`. -/
theorem _root_.Diffeomorph.comp_isRegularValue_iff {n : WithTop ℕ∞}
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners 𝕜 E'' H''} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N']
    (Φ : N ≃ₘ^n⟮I', I''⟯ N') (hn : n ≠ 0) {f : M → N} {y : N} :
    IsRegularValue I I'' (Φ ∘ f) (Φ y) ↔ IsRegularValue I I' f y := by
  simp only [isRegularValue_iff, Function.comp_apply, EmbeddingLike.apply_eq_iff_eq,
    Φ.comp_isRegularPoint_iff hn]

/-- Postcomposing a map with a `C^n` diffeomorphism (`n ≠ 0`) does not change its critical set. -/
theorem _root_.Diffeomorph.criticalSet_comp {n : WithTop ℕ∞}
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners 𝕜 E'' H''} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H'' N']
    (Φ : N ≃ₘ^n⟮I', I''⟯ N') (hn : n ≠ 0) (f : M → N) :
    criticalSet I I'' (Φ ∘ f) = criticalSet I I' f := by
  ext x
  simp [Φ.comp_isRegularPoint_iff hn]

/-- A value `v` is regular for `f + c` exactly when `v - c` is regular for `f`, for a map `f`
into a normed space and a constant `c` of that space. -/
@[simp]
theorem _root_.TauCeti.isRegularValue_add_const_iff {f : M → E'} (c : E') {v : E'} :
    IsRegularValue I 𝓘(𝕜, E') (fun y ↦ f y + c) v ↔ IsRegularValue I 𝓘(𝕜, E') f (v - c) := by
  simp only [isRegularValue_iff, isRegularPoint_iff_surjective_mvfderiv, mvfderiv_add_const,
    eq_sub_iff_add_eq]

/-- A value `v` is regular for `f - c` exactly when `v + c` is regular for `f`, for a map `f`
into a normed space and a constant `c` of that space. -/
@[simp]
theorem _root_.TauCeti.isRegularValue_sub_const_iff {f : M → E'} (c : E') {v : E'} :
    IsRegularValue I 𝓘(𝕜, E') (fun y ↦ f y - c) v ↔ IsRegularValue I 𝓘(𝕜, E') f (v + c) := by
  simp only [sub_eq_add_neg, isRegularValue_add_const_iff, neg_neg]

section RestrictScalars

variable {𝕜' : Type*} [NontriviallyNormedField 𝕜'] [NormedAlgebra 𝕜 𝕜']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace 𝕜' F] [IsScalarTower 𝕜 𝕜' F]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] [NormedSpace 𝕜' F']
  [IsScalarTower 𝕜 𝕜' F'] {P : Type*} [TopologicalSpace P] [ChartedSpace F P]
  {P' : Type*} [TopologicalSpace P'] [ChartedSpace F' P'] {n : WithTop ℕ∞}

/-- Postcomposing a map with a `C^n` diffeomorphism over a larger field `𝕜'` (`n ≠ 0`), such as a
biholomorphism, does not change its regular points over `𝕜`. -/
theorem _root_.Diffeomorph.comp_isRegularPoint_iff_restrictScalars'
    (Ψ : P ≃ₘ^n⟮𝓘(𝕜', F), 𝓘(𝕜', F')⟯ P') (hn : n ≠ 0) {f : M → P} {x : M} :
    IsRegularPoint I 𝓘(𝕜, F') (Ψ ∘ f) x ↔ IsRegularPoint I 𝓘(𝕜, F) f x := by
  rw [← Diffeomorph.coe_restrictScalars' 𝕜 Ψ, Diffeomorph.comp_isRegularPoint_iff _ hn]

/-- Postcomposing a map with a `C^n` diffeomorphism `Ψ` over a larger field `𝕜'` (`n ≠ 0`), such
as a biholomorphism, moves its regular values over `𝕜` by `Ψ`: `Ψ y` is a regular value of `Ψ ∘ f`
exactly when `y` is one of `f`. -/
theorem _root_.Diffeomorph.comp_isRegularValue_iff_restrictScalars'
    (Ψ : P ≃ₘ^n⟮𝓘(𝕜', F), 𝓘(𝕜', F')⟯ P') (hn : n ≠ 0) {f : M → P} {y : P} :
    IsRegularValue I 𝓘(𝕜, F') (Ψ ∘ f) (Ψ y) ↔ IsRegularValue I 𝓘(𝕜, F) f y := by
  rw [← Diffeomorph.coe_restrictScalars' 𝕜 Ψ, Diffeomorph.comp_isRegularValue_iff _ hn]

/-- Postcomposing a map with a `C^n` diffeomorphism over a larger field `𝕜'` (`n ≠ 0`), such as a
biholomorphism, does not change its critical set over `𝕜`. -/
theorem _root_.Diffeomorph.criticalSet_comp_restrictScalars'
    (Ψ : P ≃ₘ^n⟮𝓘(𝕜', F), 𝓘(𝕜', F')⟯ P') (hn : n ≠ 0) (f : M → P) :
    criticalSet I 𝓘(𝕜, F') (Ψ ∘ f) = criticalSet I 𝓘(𝕜, F) f := by
  rw [← Diffeomorph.coe_restrictScalars' 𝕜 Ψ, Diffeomorph.criticalSet_comp _ hn]

/-- A map that is differentiable over a larger field `𝕜'` at `x`, such as a holomorphic map, and
regular at `x` for the self models over `𝕜'`, is regular at `x` for the self models over `𝕜`. -/
theorem _root_.TauCeti.IsRegularPoint.restrictScalars' {f : P → P'} {x : P}
    (h : IsRegularPoint 𝓘(𝕜', F) 𝓘(𝕜', F') f x) (hf : MDifferentiableAt 𝓘(𝕜', F) 𝓘(𝕜', F') f x) :
    IsRegularPoint 𝓘(𝕜, F) 𝓘(𝕜, F') f x := by
  refine isRegularPoint_iff.2 fun c ↦ ?_
  obtain ⟨u, hu⟩ := isRegularPoint_iff.1 h c
  exact ⟨u, (hf.mfderiv_modelWithCornersSelf_restrictScalars_apply 𝕜 u).trans hu⟩

end RestrictScalars

/-- For a real-valued function, the critical set is Tau Ceti's `criticalPoints`, the set of points
where the manifold derivative vanishes. -/
theorem criticalSet_eq_criticalPoints {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (f : M → ℝ) :
    criticalSet I 𝓘(ℝ) f = criticalPoints I f := by
  ext x
  rw [mem_criticalSet_iff, isRegularPoint_iff_notMem_criticalPoints, not_not]

/-- If no critical value of a real-valued function `f` lies in `[d, c]`, where `d ≤ c`, then the
lower endpoint `d` is a regular value of `f`. -/
theorem _root_.TauCeti.isRegularValue_of_forall_notMem_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {c d : ℝ} (hdc : d ≤ c)
    (hgap : ∀ q ∈ criticalPoints I f, f q ∉ Set.Icc d c) : IsRegularValue I 𝓘(ℝ) f d :=
  isRegularValue_iff_notMem_image_criticalPoints.2 fun ⟨q, hq, hqd⟩ ↦
    hgap q hq ⟨hqd.ge, hqd ▸ hdc⟩

/-- Post-composing with an injective `φ : ℝ → ℝ` whose derivative does not vanish at the values of
a differentiable `f` keeps regular values: if `c` is a regular value of `f`, then `φ c` is one of
`φ ∘ f`. -/
theorem _root_.TauCeti.IsRegularValue.scalar_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {φ : ℝ → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) f) (hinj : Function.Injective φ) (hφ : ∀ x, deriv φ (f x) ≠ 0)
    {c : ℝ} (hc : IsRegularValue I 𝓘(ℝ) f c) : IsRegularValue I 𝓘(ℝ) (φ ∘ f) (φ c) := by
  rw [isRegularValue_iff_notMem_image_criticalPoints] at hc ⊢
  rintro ⟨x, hx, hxc⟩
  rw [mem_criticalPoints_scalar_comp_iff (hf x) (hφ x)] at hx
  exact hc ⟨x, hx, hinj hxc⟩

/-- Conversely, if `φ c` is a regular value of `φ ∘ f`, for a differentiable `f` and a
`φ : ℝ → ℝ` whose derivative does not vanish at `c`, then `c` is a regular value of `f`. -/
theorem _root_.TauCeti.IsRegularValue.of_scalar_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {φ : ℝ → ℝ}
    (hf : MDifferentiable I 𝓘(ℝ) f) {c : ℝ} (hφ : deriv φ c ≠ 0)
    (hc : IsRegularValue I 𝓘(ℝ) (φ ∘ f) (φ c)) : IsRegularValue I 𝓘(ℝ) f c := by
  rw [isRegularValue_iff_notMem_image_criticalPoints] at hc ⊢
  rintro ⟨x, hx, hxc⟩
  exact hc ⟨x, (mem_criticalPoints_scalar_comp_iff (hf x) (hxc ▸ hφ)).2 hx, by
    rw [Function.comp_apply, hxc]⟩

/-- **The lowest critical level above a level, isolated by a regular value.** Let `f` be a
real-valued function on a manifold whose critical points with value above `a` are finitely many,
not none, have pairwise distinct values, and have values below `c`. Then the lowest of them, `p`,
is the only critical point of `f` with value in `(a, b]`, for some regular value `b < c` of `f`. -/
theorem exists_isRegularValue_criticalPoints_inter_preimage_Ioc_eq_singleton {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {a c : ℝ}
    (hfin : (criticalPoints I f ∩ f ⁻¹' Set.Ioi a).Finite)
    (hne : (criticalPoints I f ∩ f ⁻¹' Set.Ioi a).Nonempty)
    (hcrit : criticalPoints I f ∩ f ⁻¹' Set.Ioi a ⊆ f ⁻¹' Set.Iio c)
    (hinj : Set.InjOn f (criticalPoints I f ∩ f ⁻¹' Set.Ioi a)) :
    ∃ p ∈ criticalPoints I f ∩ f ⁻¹' Set.Ioi a, ∃ b < c, IsRegularValue I 𝓘(ℝ) f b ∧
      criticalPoints I f ∩ f ⁻¹' Set.Ioc a b = {p} := by
  set C := criticalPoints I f ∩ f ⁻¹' Set.Ioi a
  obtain ⟨p, hp, hpmin⟩ := Set.exists_min_image _ f hfin hne
  have hpc : f p < c := hcrit hp
  have hap : a < f p := hp.2
  obtain ⟨d, hpd, hd⟩ :=
    exists_lt_forall_le_of_finite_inter_Ioo hpc ((hfin.image f).inter_of_left (Set.Ioo (f p) c))
  have hmin : f p < min d c := lt_min hpd hpc
  -- Every critical point above `a` has value at most `f p` or more than `b`.
  have hgap (q : M) (hq : q ∈ C) : f q ≤ f p ∨ (f p + min d c) / 2 < f q := by
    refine (le_or_gt (f q) (f p)).imp_right fun h ↦ ?_
    have := hd _ (Set.mem_image_of_mem f hq) h
    linarith [min_le_left d c]
  refine ⟨p, hp, (f p + min d c) / 2, by linarith [min_le_right d c], ?_, ?_⟩
  · refine isRegularValue_iff_notMem_image_criticalPoints.2 ?_
    rintro ⟨q, hq, hqb⟩
    have hqa : a < f q := by linarith
    rcases hgap q ⟨hq, hqa⟩ with h | h <;> linarith
  · refine Set.Subset.antisymm (fun q ⟨hq, hqa, hqb⟩ ↦ ?_)
      (Set.singleton_subset_iff.2 ⟨hp.1, hp.2, by linarith⟩)
    exact hinj ⟨hq, hqa⟩ hp
      (le_antisymm ((hgap q ⟨hq, hqa⟩).resolve_right hqb.not_gt) (hpmin q ⟨hq, hqa⟩))
end SymplecticGeometry

end
