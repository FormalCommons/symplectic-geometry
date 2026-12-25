/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Trivial
import TauCeti.Geometry.Manifold.Diffeomorph.Basic
import TauCeti.Geometry.Manifold.VectorBundle.FrameTrivialization
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# Fibrewise linear maps as sections of hom bundles

Let `Φ x : V₁ x ≃L V₂ x` be fibrewise equivalences of vector bundles whose map of total spaces is
`C^n`, with `V₁` of finite rank. Then the fibrewise inverses `(Φ x)⁻¹` form a `C^n` section of the
bundle of continuous linear maps `V₂ x →L V₁ x` (`contMDiff_hom_bundle_symm`). The forward maps
`Φ x` form a `C^n` section by Tau Ceti's `TauCeti.contMDiff_hom_bundle_iff`, and so do their
inverses by Tau Ceti's `ContMDiff.clm_bundle_equiv_symm`. As in
`TauCeti.contMDiff_bundle_symm`, only the source bundle `V₁` needs finite rank. Conversely, a
`C^n` section of the endomorphism bundle of `V₁` that is invertible in every fibre comes from
fibrewise equivalences whose map of total spaces is `C^n`
(`ContMDiff.exists_bundleEquiv_of_isUnit`).

A map `g` out of the total space of the trivial bundle with fibre `W` over `M` is `C^n` (at a
point, within a set, on a set) exactly when `(x, v) ↦ g ⟨x, v⟩` is, as a map on `M × W`
(`Bundle.Trivial.contMDiff_comp_mk_iff` and its `At`, `WithinAt` and `On` forms). These are
Mathlib's `Diffeomorph.contMDiff_comp_diffeomorph_iff` and its variants, applied to the inverse of
Tau Ceti's `Bundle.Trivial.diffeomorphProd`, with the composite written out.

For a family `Φ x : W →L V x` out of a fixed space `W` of finite dimension, the file also reads
the smoothness of `Φ` as a section of the hom bundle from the trivial bundle with fibre `W` on the
product `M × W` (`contMDiffAt_hom_trivial_iff`, and `contMDiffOn_hom_trivial_iff` over an open
set), through
`TauCeti.contMDiffAt_hom_bundle_iff` and `Bundle.Trivial.contMDiffAt_comp_mk_iff` above.

A family `A x : V x →L V' x` can be tested on a `C^n` local frame `s` of `V` on an open set
`u`: if each `x ↦ A x (s i x)` is `C^n` on `u`, then `A` is a `C^n` section of the hom bundle
on `u` (`IsLocalFrameOn.contMDiffOn_hom_bundle`), and its map of total spaces is `C^n` over `u`
(`IsLocalFrameOn.contMDiffOn_bundleMap`). Near a point, each vector of the local frame of a
trivialization is a combination of the `s i` whose coefficients are `C^n` by Tau Ceti's
`IsLocalFrameOn.contMDiffOn_coeff`, so `A` is `C^n` on that frame, and Tau Ceti's
`TauCeti.Manifold.contMDiffOn_hom_of_localFrame` and `TauCeti.contMDiffAt_hom_bundle_iff`
conclude. Out of a bundle whose model fibre has dimension one, it is enough to test `A` on one
section that is `C^n` and nowhere zero on `u` (`ContMDiffOn.hom_bundle_of_finrank_eq_one` and
`ContMDiffOn.bundleMap_of_finrank_eq_one`), since such a section is a local frame by Tau Ceti's
`IsLocalFrameOn.of_finrank_eq_one`.

A family of bilinear maps `A x : V x →L V x →L V' x` with values in a vector bundle `V'` is a
`C^n` section on a subset of the base set of a trivialization `e` of `V` as soon as its values
`A x (e.localFrame b i x) (e.localFrame b j x)` on pairs of local-frame vectors of `e` are `C^n`
there (`TauCeti.Manifold.contMDiffOn_bilinear_bundle_of_localFrame`). Tau Ceti's
`TauCeti.Manifold.contMDiffOn_bilinear_of_localFrame` proves this for values in a fixed normed
space, and along a map into the base; the proof here follows that one: near each point, over the
base set of the trivialization of `V'` at that point, Tau Ceti's
`TauCeti.Manifold.contMDiffOn_hom_of_localFrame` tests the outer and then the inner linear maps
on the local frame.

Multiplying a field `A y : V (b y) →L W (b y)` of linear maps along a map `b` by a constant
scalar keeps it `C^n` (`ContMDiff.clm_bundle_const_smul` and its `At` form), as Tau Ceti's
`ContMDiff.clm_bundle_neg` does for negation.
-/

public section

open Bundle
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  [TopologicalSpace HB] {I : ModelWithCorners 𝕜 EB HB}
  [TopologicalSpace M] [ChartedSpace HB M]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {V₁ V₂ : M → Type*} [∀ x, AddCommGroup (V₁ x)] [∀ x, Module 𝕜 (V₁ x)]
  [∀ x, TopologicalSpace (V₁ x)] [∀ x, IsTopologicalAddGroup (V₁ x)]
  [∀ x, ContinuousSMul 𝕜 (V₁ x)] [TopologicalSpace (TotalSpace F₁ V₁)]
  [FiberBundle F₁ V₁] [VectorBundle 𝕜 F₁ V₁]
  [∀ x, AddCommGroup (V₂ x)] [∀ x, Module 𝕜 (V₂ x)]
  [∀ x, TopologicalSpace (V₂ x)] [∀ x, IsTopologicalAddGroup (V₂ x)]
  [∀ x, ContinuousSMul 𝕜 (V₂ x)] [TopologicalSpace (TotalSpace F₂ V₂)]
  [FiberBundle F₂ V₂] [VectorBundle 𝕜 F₂ V₂] {n : WithTop ℕ∞}

namespace SymplecticGeometry

/-- The fibrewise inverses of fibrewise equivalences `Φ x : V₁ x ≃L V₂ x` whose map of total
spaces is `C^n` form a `C^n` section of the bundle of continuous linear maps `V₂ x →L V₁ x`, when
`V₁` has finite rank. -/
theorem contMDiff_hom_bundle_symm (Φ : ∀ x, V₁ x ≃L[𝕜] V₂ x)
    (hΦ : ContMDiff (I.prod 𝓘(𝕜, F₁)) (I.prod 𝓘(𝕜, F₂)) n
      (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₂ p.proj (Φ p.proj p.snd))) :
    ContMDiff I (I.prod 𝓘(𝕜, F₂ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F₂ →L[𝕜] F₁) (E := fun x ↦ V₂ x →L[𝕜] V₁ x) x
        ((Φ x).symm : V₂ x →L[𝕜] V₁ x)) := by
  have := FiniteDimensional.completeSpace 𝕜 F₁
  exact ((TauCeti.contMDiff_hom_bundle_iff fun x ↦ (Φ x : V₁ x →L[𝕜] V₂ x)).2
    hΦ).clm_bundle_equiv_symm

end SymplecticGeometry

/-- **A `C^n` section of fibrewise automorphisms.** Let `P` be a `C^n` section of the
endomorphism bundle of `V₁`, of finite rank, whose value `P x` is invertible in every fibre. Then
`P` comes from fibrewise continuous linear equivalences `Ψ x : V₁ x ≃L V₁ x` whose map of total
spaces is `C^n`. -/
theorem ContMDiff.exists_bundleEquiv_of_isUnit {P : ∀ x, V₁ x →L[𝕜] V₁ x}
    (hP : ContMDiff I (I.prod 𝓘(𝕜, F₁ →L[𝕜] F₁)) n
      (fun x ↦ TotalSpace.mk' (F₁ →L[𝕜] F₁) (E := fun x ↦ V₁ x →L[𝕜] V₁ x) x (P x)))
    (hu : ∀ x, IsUnit (P x)) :
    ∃ Ψ : ∀ x, V₁ x ≃L[𝕜] V₁ x, (∀ x v, Ψ x v = P x v) ∧
      ContMDiff (I.prod 𝓘(𝕜, F₁)) (I.prod 𝓘(𝕜, F₁)) n
        (fun p : TotalSpace F₁ V₁ ↦ TotalSpace.mk' F₁ p.proj (Ψ p.proj p.snd)) := by
  let Ψ x := ContinuousLinearEquiv.unitsEquiv 𝕜 (V₁ x) (hu x).unit
  have hΨ (x : M) (v : V₁ x) : Ψ x v = P x v := by
    simp [Ψ, ContinuousLinearEquiv.unitsEquiv_apply]
  have hΨ' (x : M) : (Ψ x : V₁ x →L[𝕜] V₁ x) = P x := ContinuousLinearMap.ext (hΨ x)
  exact ⟨Ψ, hΨ, (TauCeti.contMDiff_hom_bundle_iff fun x ↦ (Ψ x : V₁ x →L[𝕜] V₁ x)).1 <| by
    simpa only [hΨ'] using hP⟩

section Trivial

omit [FiniteDimensional 𝕜 F₁]

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] [FiniteDimensional 𝕜 W]

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 W] in
/-- A map `g` out of the total space of the trivial bundle with fibre `W` is `C^n` within
`(fun p ↦ (p.proj, p.snd)) ⁻¹' s` at `⟨x, v⟩` exactly when `(y, w) ↦ g ⟨y, w⟩`, as a map on
`M × W`, is `C^n` within `s` at `(x, v)`. -/
theorem Bundle.Trivial.contMDiffWithinAt_comp_mk_iff {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace 𝕜 EN] [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {g : TotalSpace W (Trivial M W) → N} {s : Set (M × W)} {x : M} {v : W} :
    ContMDiffWithinAt (I.prod 𝓘(𝕜, W)) J n (fun p : M × W ↦ g ⟨p.1, p.2⟩) s (x, v) ↔
      ContMDiffWithinAt (I.prod 𝓘(𝕜, W)) J n g
        ((fun p : TotalSpace W (Trivial M W) ↦ (p.proj, p.snd)) ⁻¹' s) ⟨x, v⟩ := by
  simpa only [Function.comp_def, diffeomorphProd_symm_apply, Diffeomorph.symm_symm,
    funext (diffeomorphProd_apply I M W n)] using
    (diffeomorphProd I M W n).symm.contMDiffWithinAt_comp_diffeomorph_iff le_rfl

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 W] in
/-- A map `g` out of the total space of the trivial bundle with fibre `W` is `C^n` at `⟨x, v⟩`
exactly when `(y, w) ↦ g ⟨y, w⟩`, as a map on `M × W`, is `C^n` at `(x, v)`. -/
theorem Bundle.Trivial.contMDiffAt_comp_mk_iff {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace 𝕜 EN] [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {g : TotalSpace W (Trivial M W) → N} {x : M} {v : W} :
    ContMDiffAt (I.prod 𝓘(𝕜, W)) J n (fun p : M × W ↦ g ⟨p.1, p.2⟩) (x, v) ↔
      ContMDiffAt (I.prod 𝓘(𝕜, W)) J n g ⟨x, v⟩ := by
  simpa only [Function.comp_def, diffeomorphProd_symm_apply] using
    (diffeomorphProd I M W n).symm.contMDiffAt_comp_diffeomorph_iff le_rfl

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 W] in
/-- A map `g` out of the total space of the trivial bundle with fibre `W` is `C^n` on
`(fun p ↦ (p.proj, p.snd)) ⁻¹' s` exactly when `(y, w) ↦ g ⟨y, w⟩`, as a map on `M × W`, is
`C^n` on `s`. -/
theorem Bundle.Trivial.contMDiffOn_comp_mk_iff {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace 𝕜 EN] [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {g : TotalSpace W (Trivial M W) → N} {s : Set (M × W)} :
    ContMDiffOn (I.prod 𝓘(𝕜, W)) J n (fun p : M × W ↦ g ⟨p.1, p.2⟩) s ↔
      ContMDiffOn (I.prod 𝓘(𝕜, W)) J n g
        ((fun p : TotalSpace W (Trivial M W) ↦ (p.proj, p.snd)) ⁻¹' s) :=
  ⟨fun h p hp ↦ contMDiffWithinAt_comp_mk_iff.1 (h (p.proj, p.snd) hp),
    fun h q hq ↦ contMDiffWithinAt_comp_mk_iff.2 (h ⟨q.1, q.2⟩ hq)⟩

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 W] in
/-- A map `g` out of the total space of the trivial bundle with fibre `W` is `C^n` exactly when
`(y, w) ↦ g ⟨y, w⟩`, as a map on `M × W`, is `C^n`. -/
theorem Bundle.Trivial.contMDiff_comp_mk_iff {EN HN N : Type*} [NormedAddCommGroup EN]
    [NormedSpace 𝕜 EN] [TopologicalSpace HN] {J : ModelWithCorners 𝕜 EN HN} [TopologicalSpace N]
    [ChartedSpace HN N] {g : TotalSpace W (Trivial M W) → N} :
    ContMDiff (I.prod 𝓘(𝕜, W)) J n (fun p : M × W ↦ g ⟨p.1, p.2⟩) ↔
      ContMDiff (I.prod 𝓘(𝕜, W)) J n g := by
  simpa only [Function.comp_def, diffeomorphProd_symm_apply] using
    (diffeomorphProd I M W n).symm.contMDiff_comp_diffeomorph_iff le_rfl

namespace SymplecticGeometry

/-- A family of continuous linear maps `Φ x : W →L V₂ x` from a fixed space `W` of finite
dimension is a `C^n` section at `x` of the bundle of continuous linear maps from the trivial bundle
with fibre `W` to `V₂` exactly when `(y, v) ↦ Φ y v`, as a map from `M × W` to the total space of
`V₂`, is `C^n` at `(x, v)` for every `v`. -/
theorem contMDiffAt_hom_trivial_iff (Φ : ∀ x, W →L[𝕜] V₂ x) (x : M) :
    ContMDiffAt I (I.prod 𝓘(𝕜, W →L[𝕜] F₂)) n
        (fun y ↦ TotalSpace.mk' (W →L[𝕜] F₂) (E := fun y ↦ Trivial M W y →L[𝕜] V₂ y) y
          (Φ y : W →L[𝕜] V₂ y)) x ↔
      ∀ v : W, ContMDiffAt (I.prod 𝓘(𝕜, W)) (I.prod 𝓘(𝕜, F₂)) n
        (fun p : M × W ↦ TotalSpace.mk' F₂ p.1 (Φ p.1 p.2)) (x, v) := by
  rw [TauCeti.contMDiffAt_hom_bundle_iff]
  exact forall_congr' fun v ↦ Trivial.contMDiffAt_comp_mk_iff.symm

/-- A family of continuous linear maps `Φ x : W →L V₂ x` from a fixed space `W` of finite
dimension is a `C^n` section on an open set `U` of the bundle of continuous linear maps from the
trivial bundle with fibre `W` to `V₂` exactly when `(y, v) ↦ Φ y v`, as a map from `M × W` to the
total space of `V₂`, is `C^n` on `U ×ˢ univ`. -/
theorem contMDiffOn_hom_trivial_iff (Φ : ∀ x, W →L[𝕜] V₂ x) {U : Set M} (hU : IsOpen U) :
    ContMDiffOn I (I.prod 𝓘(𝕜, W →L[𝕜] F₂)) n
        (fun y ↦ TotalSpace.mk' (W →L[𝕜] F₂) (E := fun y ↦ Trivial M W y →L[𝕜] V₂ y) y
          (Φ y : W →L[𝕜] V₂ y)) U ↔
      ContMDiffOn (I.prod 𝓘(𝕜, W)) (I.prod 𝓘(𝕜, F₂)) n
        (fun p : M × W ↦ TotalSpace.mk' F₂ p.1 (Φ p.1 p.2)) (U ×ˢ Set.univ) := by
  refine ⟨fun h p hp ↦ ?_, fun h x hx ↦ ?_⟩
  · exact ((contMDiffAt_hom_trivial_iff Φ p.1).1 (h.contMDiffAt (hU.mem_nhds hp.1))
      p.2).contMDiffWithinAt
  · exact ((contMDiffAt_hom_trivial_iff Φ x).2 fun v ↦
      h.contMDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hx, Set.mem_univ v⟩)).contMDiffWithinAt

end SymplecticGeometry

end Trivial

section LineBundle

variable {𝕜 B EB HB F F' : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {V' : B → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)]
  [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
  [∀ x, ContinuousSMul 𝕜 (V' x)] [TopologicalSpace (TotalSpace F' V')]
  [FiberBundle F' V'] [VectorBundle 𝕜 F' V'] {n : WithTop ℕ∞}
  [ContMDiffVectorBundle n F V IB] [ContMDiffVectorBundle n F' V' IB]

/-- **Testing a hom-bundle section on a local frame.** Let `s` be a `C^n` local frame of `V` on
an open set `u`. A family `A x : V x →L V' x` is a `C^n` section of the hom bundle on `u` as
soon as `x ↦ A x (s i x)` is `C^n` on `u` for every `i`. -/
theorem IsLocalFrameOn.contMDiffOn_hom_bundle [FiniteDimensional 𝕜 F] {ι : Type*}
    {u : Set B} {s : ι → ∀ x, V x} (hs : IsLocalFrameOn IB F n s u) (hu : IsOpen u)
    {A : ∀ x, V x →L[𝕜] V' x}
    (hA : ∀ i, ContMDiffOn IB (IB.prod 𝓘(𝕜, F')) n
      (fun x ↦ TotalSpace.mk' F' x (A x (s i x))) u) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F →L[𝕜] F')) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ V x →L[𝕜] V' x) x (A x)) u := by
  intro x hx
  let := hs.fintypeOfFiniteDimensional hx
  let e := trivializationAt F V x
  let e' := trivializationAt F' V' x
  let b := Module.finBasis 𝕜 F
  set W := u ∩ e.baseSet ∩ e'.baseSet
  have hW : IsOpen W := (hu.inter e.open_baseSet).inter e'.open_baseSet
  have hxW : x ∈ W := ⟨⟨hx, FiberBundle.mem_baseSet_trivializationAt' x⟩,
    FiberBundle.mem_baseSet_trivializationAt' x⟩
  refine ((TauCeti.Manifold.contMDiffOn_hom_of_localFrame b (e' := e') (f := id) (u := W)
    contMDiffOn_id (fun y hy ↦ ⟨hy.1.2, hy.2⟩) fun j ↦ ?_).contMDiffAt
      (hW.mem_nhds hxW)).contMDiffWithinAt
  -- On `W`, the frame vector of `e` is the sum of its coefficients in `s` times the `s i`, so `A`
  -- sends it to the sum of those coefficients times the `A (s i y)`.
  have hsU := hs.mono (Set.inter_subset_left (t := e.baseSet))
  have hc (i : ι) : ContMDiffOn IB 𝓘(𝕜) n (fun y ↦ hsU.coeff i y (e.localFrame b j y))
      (u ∩ e.baseSet) :=
    hsU.contMDiffOn_coeff (hu.inter e.open_baseSet) le_rfl
      ((e.contMDiffOn_localFrame_baseSet n b j).mono Set.inter_subset_right) i
  refine (ContMDiffOn.sum_section (s := Finset.univ) fun i _ ↦
    ((hc i).mono fun y (hy : y ∈ W) ↦ hy.1).smul_section
      ((hA i).mono fun y (hy : y ∈ W) ↦ hy.1.1)).congr fun y hy ↦ ?_
  simp only [id]
  nth_rw 1 [hsU.coeff_sum_eq (e.localFrame b j) hy.1]
  simp [map_sum, map_smul]

/-- **Testing a map out of a bundle on a local frame.** Let `s` be a `C^n` local frame of `V` on
an open set `u`. For a family `A x : V x →L V' x` such that `x ↦ A x (s i x)` is `C^n` on `u`
for every `i`, the map of total spaces `⟨x, v⟩ ↦ ⟨x, A x v⟩` is `C^n` over `u`. -/
theorem IsLocalFrameOn.contMDiffOn_bundleMap [FiniteDimensional 𝕜 F] {ι : Type*}
    {u : Set B} {s : ι → ∀ x, V x} (hs : IsLocalFrameOn IB F n s u) (hu : IsOpen u)
    {A : ∀ x, V x →L[𝕜] V' x}
    (hA : ∀ i, ContMDiffOn IB (IB.prod 𝓘(𝕜, F')) n
      (fun x ↦ TotalSpace.mk' F' x (A x (s i x))) u) :
    ContMDiffOn (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F')) n
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (A p.proj p.snd))
      (TotalSpace.proj ⁻¹' u) := fun p hp ↦
  ((TauCeti.contMDiffAt_hom_bundle_iff A p.proj).1
    ((hs.contMDiffOn_hom_bundle hu hA).contMDiffAt (hu.mem_nhds hp)) p.snd).contMDiffWithinAt

/-- **Testing a hom-bundle section out of a line bundle on one section.** Let `V` have model
fibre `F` of dimension one, and let `s` be a section of `V` that is `C^n` and nowhere zero on an
open set `u`. A family `A x : V x →L V' x` is a `C^n` section of the hom bundle on `u` as soon as
`x ↦ A x (s x)` is `C^n` on `u`. -/
theorem ContMDiffOn.hom_bundle_of_finrank_eq_one (hF : Module.finrank 𝕜 F = 1)
    {u : Set B} (hu : IsOpen u) {s : ∀ x, V x}
    (hs : ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) u)
    (hs₀ : ∀ x ∈ u, s x ≠ 0) {A : ∀ x, V x →L[𝕜] V' x}
    (hA : ContMDiffOn IB (IB.prod 𝓘(𝕜, F')) n (fun x ↦ TotalSpace.mk' F' x (A x (s x))) u) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F →L[𝕜] F')) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F') (E := fun x ↦ V x →L[𝕜] V' x) x (A x)) u :=
  have : FiniteDimensional 𝕜 F := Module.finite_of_finrank_eq_succ hF
  (IsLocalFrameOn.of_finrank_eq_one (ι := Unit) hF hs hs₀).contMDiffOn_hom_bundle hu fun _ ↦ hA

/-- **Testing a map out of a line bundle on one section.** Let `V` have model fibre `F` of
dimension one, and let `s` be a section of `V` that is `C^n` and nowhere zero on an open set `u`.
For a family `A x : V x →L V' x` such that `x ↦ A x (s x)` is `C^n` on `u`, the map of total spaces
`⟨x, v⟩ ↦ ⟨x, A x v⟩` is `C^n` over `u`. -/
theorem ContMDiffOn.bundleMap_of_finrank_eq_one (hF : Module.finrank 𝕜 F = 1)
    {u : Set B} (hu : IsOpen u) {s : ∀ x, V x}
    (hs : ContMDiffOn IB (IB.prod 𝓘(𝕜, F)) n (fun x ↦ TotalSpace.mk' F x (s x)) u)
    (hs₀ : ∀ x ∈ u, s x ≠ 0) {A : ∀ x, V x →L[𝕜] V' x}
    (hA : ContMDiffOn IB (IB.prod 𝓘(𝕜, F')) n (fun x ↦ TotalSpace.mk' F' x (A x (s x))) u) :
    ContMDiffOn (IB.prod 𝓘(𝕜, F)) (IB.prod 𝓘(𝕜, F')) n
      (fun p : TotalSpace F V ↦ TotalSpace.mk' F' p.proj (A p.proj p.snd))
      (TotalSpace.proj ⁻¹' u) :=
  have : FiniteDimensional 𝕜 F := Module.finite_of_finrank_eq_succ hF
  (IsLocalFrameOn.of_finrank_eq_one (ι := Unit) hF hs hs₀).contMDiffOn_bundleMap hu fun _ ↦ hA

end LineBundle

section Bilinear

variable {𝕜 B EB HB F F' : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B] [ChartedSpace HB B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [FiniteDimensional 𝕜 F]
  [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  {V' : B → Type*} [∀ x, AddCommGroup (V' x)] [∀ x, Module 𝕜 (V' x)]
  [∀ x, TopologicalSpace (V' x)] [∀ x, IsTopologicalAddGroup (V' x)]
  [∀ x, ContinuousSMul 𝕜 (V' x)] [TopologicalSpace (TotalSpace F' V')]
  [FiberBundle F' V'] [VectorBundle 𝕜 F' V'] {n : WithTop ℕ∞}
  [ContMDiffVectorBundle n F V IB] [ContMDiffVectorBundle n F' V' IB]

/-- **A bundle-valued bilinear section is tested on pairs of local-frame vectors.** Let `e` be a
trivialization of `V` and `b` a basis of the model fibre of `V`. A family of continuous bilinear
maps `A x : V x →L V x →L V' x` is a `C^n` section of the bundle of bilinear maps on a subset `u`
of `e.baseSet` as soon as each value `A x (e.localFrame b i x) (e.localFrame b j x)` on two
local-frame vectors of `e` is a `C^n` section of `V'` on `u`. -/
theorem TauCeti.Manifold.contMDiffOn_bilinear_bundle_of_localFrame {ι : Type*}
    (b : Module.Basis ι 𝕜 F)
    {e : Trivialization F (TotalSpace.proj : TotalSpace F V → B)} [MemTrivializationAtlas e]
    {u : Set B} (hu : u ⊆ e.baseSet) {A : ∀ x, V x →L[𝕜] V x →L[𝕜] V' x}
    (hA : ∀ i j : ι, ContMDiffOn IB (IB.prod 𝓘(𝕜, F')) n
      (fun x ↦ TotalSpace.mk' F' x (A x (e.localFrame b i x) (e.localFrame b j x))) u) :
    ContMDiffOn IB (IB.prod 𝓘(𝕜, F →L[𝕜] F →L[𝕜] F')) n
      (fun x ↦ TotalSpace.mk' (F →L[𝕜] F →L[𝕜] F')
        (E := fun x ↦ V x →L[𝕜] V x →L[𝕜] V' x) x (A x)) u := by
  intro x hx
  let e' := trivializationAt F' V' x
  have hx' : x ∈ e'.baseSet := mem_baseSet_trivializationAt F' V' x
  have hu' : u ∩ e'.baseSet ⊆ e.baseSet ∩ e'.baseSet := Set.inter_subset_inter_left _ hu
  -- On `u ∩ e'.baseSet`, test the outer and then the inner linear maps on the local frame of `e`.
  have h := contMDiffOn_hom_of_localFrame (V' := fun x ↦ V x →L[𝕜] V' x)
    (e' := e.continuousLinearMap (RingHom.id 𝕜) e') b (f := id) contMDiffOn_id
    (fun y hy ↦ ⟨(hu' hy).1, (hu' hy).1, (hu' hy).2⟩) fun i ↦
    contMDiffOn_hom_of_localFrame (e' := e') b (f := id) contMDiffOn_id hu'
      fun j ↦ (hA i j).mono Set.inter_subset_left
  exact (contMDiffWithinAt_inter (e'.open_baseSet.mem_nhds hx')).1 (h x ⟨hx, hx'⟩)

end Bilinear

section ConstSMul

variable {𝕜 B M F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  {EB HB EM HM : Type*} [NormedAddCommGroup EB] [NormedSpace 𝕜 EB]
  [TopologicalSpace HB] {IB : ModelWithCorners 𝕜 EB HB} [TopologicalSpace B]
  [ChartedSpace HB B] [NormedAddCommGroup EM] [NormedSpace 𝕜 EM]
  [TopologicalSpace HM] {IM : ModelWithCorners 𝕜 EM HM} [TopologicalSpace M]
  [ChartedSpace HM M] [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {V : B → Type*} {W : B → Type*}
  [∀ b, AddCommGroup (V b)] [∀ b, Module 𝕜 (V b)] [∀ b, TopologicalSpace (V b)]
  [∀ b, AddCommGroup (W b)] [∀ b, Module 𝕜 (W b)] [∀ b, TopologicalSpace (W b)]
  [∀ b, IsTopologicalAddGroup (W b)] [∀ b, ContinuousSMul 𝕜 (W b)]
  [TopologicalSpace (TotalSpace F₁ V)] [FiberBundle F₁ V] [VectorBundle 𝕜 F₁ V]
  [TopologicalSpace (TotalSpace F₂ W)] [FiberBundle F₂ W] [VectorBundle 𝕜 F₂ W]
  {n : WithTop ℕ∞} {b : M → B} {A : ∀ y, V (b y) →L[𝕜] W (b y)}

/-- Multiplying a hom-bundle field along a map by a constant scalar preserves its regularity at a
point. -/
theorem ContMDiffAt.clm_bundle_const_smul (c : 𝕜) {x : M}
    (hA : ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V z →L[𝕜] W z) (b y) (A y)) x) :
    ContMDiffAt IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V z →L[𝕜] W z) (b y) (c • A y)) x := by
  rw [contMDiffAt_hom_bundle] at hA ⊢
  refine ⟨hA.1, ?_⟩
  exact ((c • ContinuousLinearMap.id 𝕜 (F₁ →L[𝕜] F₂)).contMDiff.contMDiffAt.comp x
    hA.2).congr_of_eventuallyEq
    (.of_forall fun y ↦ by simp [ContinuousLinearMap.inCoordinates_smul])

/-- Multiplying a hom-bundle field along a map by a constant scalar preserves its regularity. -/
theorem ContMDiff.clm_bundle_const_smul (c : 𝕜)
    (hA : ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V z →L[𝕜] W z) (b y) (A y))) :
    ContMDiff IM (IB.prod 𝓘(𝕜, F₁ →L[𝕜] F₂)) n
      (fun y ↦ TotalSpace.mk' (F₁ →L[𝕜] F₂) (E := fun z ↦ V z →L[𝕜] W z) (b y) (c • A y)) :=
  fun x ↦ (hA x).clm_bundle_const_smul c

end ConstSMul

end
