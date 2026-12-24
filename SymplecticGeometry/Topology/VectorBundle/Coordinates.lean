/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.Topology.VectorBundle.Hom
public import SymplecticGeometry.Topology.Algebra.Module.BilinearForm

import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod
import TauCeti.Topology.VectorBundle.Coordinates
import SymplecticGeometry.Topology.FiberBundle.Basic

/-!
# Coordinate expressions on vector bundles

Let `V` be a topological vector bundle over `B` with model fibre `F`. A continuous bilinear form
`σ : V x →L[𝕜] V x →L[𝕜] 𝕜` is a point of the bundle of continuous bilinear forms on `V`, the hom
bundle from `V` to the hom bundle from `V` to `Bundle.Trivial B 𝕜`. This file shows that its
coordinate expression in the trivialization at `x₀`, wherever `x` lies in its base set, is `σ`
carried in both arguments along the fibre equivalence of that trivialization
(`ContinuousLinearMap.inCoordinates_eq_bilinearCongr`).

It is the counterpart for bilinear forms of Tau Ceti's
`ContinuousLinearMap.inCoordinates_eq_conjContinuousAlgEquiv`, for endomorphisms.

The file also gives ways to compute the coordinate expression of any fibrewise continuous
linear map `ϕ : E₁ x →L[𝕜] E₂ y`. At each vector of `F₁` it is `ϕ` between the continuous linear
maps of the two trivializations, wherever `x` and `y` lie
(`ContinuousLinearMap.inCoordinates_apply`). It is `c : F₁ →L[𝕜] F₂` as soon as `ϕ` takes each
vector with coordinate `w` to one with coordinate `c w`
(`ContinuousLinearMap.inCoordinates_eq_of_forall_apply`). Conversely, inside the two base sets,
the coordinate expression of `ϕ` takes the coordinate of each vector `v` to the coordinate of
`ϕ v` (`ContinuousLinearMap.inCoordinates_apply_trivializationAt`). For a field of linear maps
`Φ y : E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)` along maps `b₁`, `b₂` continuous at `x`, this holds near `x`
in the trivializations at `b₁ x` and `b₂ x`
(`ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt`). Inside the two base
sets, the coordinate expression of `ϕ` is onto exactly when `ϕ` is
(`ContinuousLinearMap.surjective_inCoordinates_iff`). So when the target fibre is
finite-dimensional and the coordinate expression of a field `Φ` is continuous at `x`,
surjectivity of `Φ x` persists near `x` (`ContinuousAt.eventually_surjective_of_inCoordinates`),
as surjectivity onto a finite-dimensional space is an open condition (Tau Ceti's
`TauCeti.isOpen_setOf_surjective`). Of two maps into the same fibre, read in coordinates, the
map `(a, b) ↦ ϕ' a + ψ' b` is onto exactly when the ranges of the two maps span that fibre
(`ContinuousLinearMap.surjective_coprod_inCoordinates_iff`), by Tau Ceti's
`ContinuousLinearMap.range_inCoordinates`. Let
`L x : E₁ x →L[𝕜] E₂ (g x)` be a field of linear maps that is continuous as a map of total spaces
over a set `K`. Then `g` is continuous on `K` (`ContinuousOn.continuousOn_of_totalSpace_mk'`),
and `L`, read in the trivializations at `x₀ ∈ K` and at `g x₀`, is continuous within `K` at `x₀`
(`ContinuousOn.continuousWithinAt_inCoordinates`). Its proof follows that of Tau Ceti's
`TauCeti.continuousOn_continuousLinearMapAt_comp_symmL`, which asks for continuity on the whole
total space. Finally, reading linear maps in coordinates commutes with addition, negation and
subtraction and sends zero to zero (`ContinuousLinearMap.inCoordinates_add`,
`ContinuousLinearMap.inCoordinates_neg`, `ContinuousLinearMap.inCoordinates_sub`,
`ContinuousLinearMap.inCoordinates_zero`), as Tau Ceti's `ContinuousLinearMap.inCoordinates_smul`
does with scalar multiplication. For fixed base points, reading in coordinates is itself a
continuous linear map `(V x →L[𝕜] W y) →L[𝕜] F →L[𝕜] F'`
(`ContinuousLinearMap.inCoordinatesL`), built from Mathlib's `ContinuousLinearMap.precomp` and
`ContinuousLinearMap.postcomp`.
-/

public section

open Bundle
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B : Type*} [TopologicalSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- A continuous bilinear form on `V x`, read in the trivialization at `x₀` whose base set
contains `x`, is the form carried in both arguments along the fibre equivalence of that
trivialization. -/
theorem ContinuousLinearMap.inCoordinates_eq_bilinearCongr {x₀ x : B}
    (hx : x ∈ (trivializationAt F V x₀).baseSet) (σ : V x →L[𝕜] V x →L[𝕜] 𝕜) :
    ContinuousLinearMap.inCoordinates F V (F →L[𝕜] 𝕜) (fun y ↦ V y →L[𝕜] Trivial B 𝕜 y)
        x₀ x x₀ x σ =
      ((trivializationAt F V x₀).continuousLinearEquivAt 𝕜 x hx).bilinearCongr σ := by
  ext v w
  rw [inCoordinates_apply_eq₂ (E₃ := Trivial B 𝕜) hx hx (Set.mem_univ _)]
  simp

section OfForallApply

variable {B' : Type*} [TopologicalSpace B']
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, AddCommMonoid (E₁ x)] [∀ x, Module 𝕜 (E₁ x)]
  [∀ x, TopologicalSpace (E₁ x)] [TopologicalSpace (TotalSpace F₁ E₁)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  {E₂ : B' → Type*} [∀ x, AddCommMonoid (E₂ x)] [∀ x, Module 𝕜 (E₂ x)]
  [∀ x, TopologicalSpace (E₂ x)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]

/-- Let `x` lie in the base set of the trivialization of `E₁` at `x₀`, and `y` in that of the
trivialization of `E₂` at `y₀`. If a continuous linear map `ϕ : E₁ x →L[𝕜] E₂ y` sends each
vector to one whose coordinate at `y₀` is the image under `c` of its coordinate at `x₀`, then
`ϕ` read in these trivializations is `c`. -/
theorem ContinuousLinearMap.inCoordinates_eq_of_forall_apply {x₀ x : B} {y₀ y : B'}
    {ϕ : E₁ x →L[𝕜] E₂ y} {c : F₁ →L[𝕜] F₂}
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet)
    (h : ∀ v : E₁ x,
      (trivializationAt F₂ E₂ y₀ ⟨y, ϕ v⟩).2 = c (trivializationAt F₁ E₁ x₀ ⟨x, v⟩).2) :
    ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ = c := by
  ext w
  simp only [inCoordinates, comp_apply, Trivialization.symmL_apply _ hx,
    Trivialization.continuousLinearMapAt_apply_of_mem _ _ hy, h,
    Trivialization.apply_mk_symm _ hx]

/-- A continuous linear map `ϕ : E₁ x →L[𝕜] E₂ y` read in the trivializations at `x₀` and `y₀`
sends `v` to the coordinate at `y₀` of `ϕ` applied to the vector over `x` with coordinate `v` at
`x₀`, both taken through the continuous linear maps of the trivializations, wherever `x` and `y`
lie. -/
theorem ContinuousLinearMap.inCoordinates_apply (x₀ x : B) (y₀ y : B') (ϕ : E₁ x →L[𝕜] E₂ y)
    (v : F₁) :
    ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ v =
      (trivializationAt F₂ E₂ y₀).continuousLinearMapAt 𝕜 y
        (ϕ ((trivializationAt F₁ E₁ x₀).symmL 𝕜 x v)) :=
  (rfl)

/-- Let `x` lie in the base set of the trivialization of `E₁` at `x₀`, and `y` in that of the
trivialization of `E₂` at `y₀`. Then a continuous linear map `ϕ : E₁ x →L[𝕜] E₂ y` read in these
trivializations takes the coordinate of `v` at `x₀` to the coordinate of `ϕ v` at `y₀`. -/
theorem ContinuousLinearMap.inCoordinates_apply_trivializationAt {x₀ x : B} {y₀ y : B'}
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet) (ϕ : E₁ x →L[𝕜] E₂ y) (v : E₁ x) :
    ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ
        (trivializationAt F₁ E₁ x₀ ⟨x, v⟩).2 =
      (trivializationAt F₂ E₂ y₀ ⟨y, ϕ v⟩).2 := by
  rw [inCoordinates_eq hx hy]
  simp only [comp_apply, ContinuousLinearEquiv.coe_coe,
    Trivialization.continuousLinearEquivAt_apply,
    Trivialization.continuousLinearEquivAt_symm_apply, Trivialization.symm_apply_apply_mk _ hx]

/-- Let `b₁ : X → B` and `b₂ : X → B'` be continuous at `x`, let
`Φ y : E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)` be a field of continuous linear maps, and let `t` be a section
of `E₁` along `b₁`. Near `x`, the field `Φ` read in the trivializations at `b₁ x` and `b₂ x`,
applied to the coordinate of `t y` at `b₁ x`, is the coordinate of `Φ y (t y)` at `b₂ x`. -/
theorem ContinuousLinearMap.eventuallyEq_inCoordinates_apply_trivializationAt
    {X : Type*} [TopologicalSpace X] {b₁ : X → B} {b₂ : X → B'} {x : X}
    (hb₁ : ContinuousAt b₁ x) (hb₂ : ContinuousAt b₂ x)
    (Φ : ∀ y, E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)) (t : ∀ y, E₁ (b₁ y)) :
    (fun y ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ (b₁ x) (b₁ y) (b₂ x) (b₂ y)
      (Φ y) ((trivializationAt F₁ E₁ (b₁ x) ⟨b₁ y, t y⟩).2)) =ᶠ[𝓝 x]
      fun y ↦ (trivializationAt F₂ E₂ (b₂ x) ⟨b₂ y, Φ y (t y)⟩).2 := by
  filter_upwards [hb₁.eventually_mem_baseSet_trivializationAt F₁ E₁,
    hb₂.eventually_mem_baseSet_trivializationAt F₂ E₂] with y hy₁ hy₂
  exact inCoordinates_apply_trivializationAt hy₁ hy₂ (Φ y) (t y)

/-- Let `x` lie in the base set of the trivialization of `E₁` at `x₀`, and `y` in that of the
trivialization of `E₂` at `y₀`. Then a continuous linear map `ϕ : E₁ x →L[𝕜] E₂ y` read in these
trivializations is onto exactly when `ϕ` is. -/
theorem ContinuousLinearMap.surjective_inCoordinates_iff {x₀ x : B} {y₀ y : B'}
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet)
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet) {ϕ : E₁ x →L[𝕜] E₂ y} :
    Function.Surjective (ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ) ↔
      Function.Surjective ϕ := by
  rw [inCoordinates_eq hx hy, coe_comp, coe_comp, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.coe_coe, EquivLike.comp_surjective, EquivLike.surjective_comp]

/-- Let `b₁ : X → B` and `b₂ : X → B'` be continuous at `x`, and let
`Φ y : E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)` be a field of continuous linear maps, with `F₂`
finite-dimensional, whose coordinate expression in the trivializations at `b₁ x` and `b₂ x` is
continuous at `x`. If `Φ x` is onto, then so is `Φ y` for every `y` near `x`. -/
theorem ContinuousAt.eventually_surjective_of_inCoordinates [CompleteSpace 𝕜]
    [FiniteDimensional 𝕜 F₂] {X : Type*} [TopologicalSpace X] {b₁ : X → B} {b₂ : X → B'}
    {x : X} {Φ : ∀ y, E₁ (b₁ y) →L[𝕜] E₂ (b₂ y)}
    (hΦ : ContinuousAt (fun y ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ (b₁ x) (b₁ y)
      (b₂ x) (b₂ y) (Φ y)) x)
    (hb₁ : ContinuousAt b₁ x) (hb₂ : ContinuousAt b₂ x) (h : Function.Surjective (Φ x)) :
    ∀ᶠ y in 𝓝 x, Function.Surjective (Φ y) := by
  have h₀ := (ContinuousLinearMap.surjective_inCoordinates_iff
    (FiberBundle.mem_baseSet_trivializationAt F₁ E₁ (b₁ x))
    (FiberBundle.mem_baseSet_trivializationAt F₂ E₂ (b₂ x))).2 h
  filter_upwards [hΦ.eventually_mem (TauCeti.isOpen_setOf_surjective.mem_nhds h₀),
    hb₁.eventually_mem_baseSet_trivializationAt F₁ E₁,
    hb₂.eventually_mem_baseSet_trivializationAt F₂ E₂] with y hy hy₁ hy₂
  exact (ContinuousLinearMap.surjective_inCoordinates_iff hy₁ hy₂).1 hy

section Coprod

variable {B'' : Type*} [TopologicalSpace B'']
  {F₃ : Type*} [NormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]
  {E₃ : B'' → Type*} [∀ x, AddCommMonoid (E₃ x)] [∀ x, Module 𝕜 (E₃ x)]
  [∀ x, TopologicalSpace (E₃ x)] [TopologicalSpace (TotalSpace F₃ E₃)]
  [FiberBundle F₃ E₃] [VectorBundle 𝕜 F₃ E₃]

/-- Let `ϕ : E₁ x →L[𝕜] E₂ y` and `ψ : E₃ z →L[𝕜] E₂ y` be continuous linear maps into the same
fibre, and let `x`, `z` and `y` lie in the base sets of the trivializations at `x₀`, `z₀` and
`y₀`. Then the map `(a, b) ↦ ϕ' a + ψ' b`, where `ϕ'` and `ψ'` are `ϕ` and `ψ` read in these
trivializations, is onto exactly when the ranges of `ϕ` and `ψ` span `E₂ y`. -/
theorem ContinuousLinearMap.surjective_coprod_inCoordinates_iff
    {x₀ x : B} {z₀ z : B''} {y₀ y : B'}
    (hx : x ∈ (trivializationAt F₁ E₁ x₀).baseSet) (hz : z ∈ (trivializationAt F₃ E₃ z₀).baseSet)
    (hy : y ∈ (trivializationAt F₂ E₂ y₀).baseSet) {ϕ : E₁ x →L[𝕜] E₂ y} {ψ : E₃ z →L[𝕜] E₂ y} :
    Function.Surjective ((ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x y₀ y ϕ).coprod
        (ContinuousLinearMap.inCoordinates F₃ E₃ F₂ E₂ z₀ z y₀ y ψ)) ↔
      LinearMap.range (ϕ : E₁ x →ₗ[𝕜] E₂ y) ⊔ LinearMap.range (ψ : E₃ z →ₗ[𝕜] E₂ y) = ⊤ := by
  rw [surjective_coprod_iff, range_inCoordinates hx hy, range_inCoordinates hz hy,
    ← Submodule.map_sup, Submodule.map_eq_top_iff]

end Coprod

omit [NormedSpace 𝕜 F₂] [VectorBundle 𝕜 F₂ E₂] in
/-- Let `L x : E₁ x →L[𝕜] E₂ (g x)` be a field of linear maps over a map `g` of the bases, such
that `v ↦ L v.proj v.snd` is continuous, as a map of total spaces, over a set `K`. Then `g` is
continuous on `K`: it is the projection of `L` along the zero section of `E₁`. -/
theorem ContinuousOn.continuousOn_of_totalSpace_mk' {K : Set B} {g : B → B'}
    {L : ∀ x, E₁ x →L[𝕜] E₂ (g x)}
    (hL : ContinuousOn (fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (g v.proj) (L v.proj v.snd))
      (TotalSpace.proj ⁻¹' K)) :
    ContinuousOn g K :=
  (FiberBundle.continuous_proj F₂ E₂).comp_continuousOn
    (hL.comp (Trivialization.continuous_zeroSection 𝕜).continuousOn fun _ hx ↦ hx)

/-- Let `L x : E₁ x →L[𝕜] E₂ (g x)` be a field of continuous linear maps over a map `g` of the
bases, such that `v ↦ L v.proj v.snd` is continuous, as a map of total spaces, over a set `K`.
Then `L` read in the trivializations at `x₀ ∈ K` and at `g x₀` is continuous within `K` at `x₀`,
as a map to `F₁ →L[𝕜] F₂`. -/
theorem ContinuousOn.continuousWithinAt_inCoordinates [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F₁]
    {K : Set B} {x₀ : B} {g : B → B'} {L : ∀ x, E₁ x →L[𝕜] E₂ (g x)}
    (hL : ContinuousOn (fun v : TotalSpace F₁ E₁ ↦ TotalSpace.mk' F₂ (g v.proj) (L v.proj v.snd))
      (TotalSpace.proj ⁻¹' K))
    (hx₀ : x₀ ∈ K) :
    ContinuousWithinAt
      (fun x ↦ ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ x (g x₀) (g x) (L x)) K x₀ := by
  have hg : ContinuousWithinAt g K x₀ := hL.continuousOn_of_totalSpace_mk' x₀ hx₀
  set e₁ := trivializationAt F₁ E₁ x₀
  set e₂ := trivializationAt F₂ E₂ (g x₀)
  have he₁ : x₀ ∈ e₁.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have he₂ : g x₀ ∈ e₂.baseSet := FiberBundle.mem_baseSet_trivializationAt' (g x₀)
  set t := e₁.baseSet ∩ g ⁻¹' e₂.baseSet
  have ht : t ∈ 𝓝[K] x₀ := Filter.inter_mem (mem_nhdsWithin_of_mem_nhds
    (FiberBundle.eventually_mem_baseSet_trivializationAt F₁ E₁ x₀))
    (hg.eventually_mem_baseSet_trivializationAt F₂ E₂)
  rw [← continuousWithinAt_inter' ht]
  refine continuousWithinAt_clm_apply.2 fun u ↦ ?_
  -- Applied to `u`, the field is the coordinate of `L x` applied to the vector of coordinate `u`.
  have hsec : ContinuousOn (fun x ↦ TotalSpace.mk' F₁ x (e₁.symm x u)) e₁.baseSet :=
    e₁.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx ↦ ⟨hx, Set.mem_univ _⟩
  have hLsec : ContinuousWithinAt
      (fun x ↦ TotalSpace.mk' F₂ (g x) (L x (e₁.symm x u))) (K ∩ t) x₀ :=
    (hL.comp (hsec.mono fun x (hx : x ∈ K ∩ t) ↦ hx.2.1) fun x (hx : x ∈ K ∩ t) ↦ hx.1) x₀
      ⟨hx₀, he₁, he₂⟩
  have he : ContinuousWithinAt (fun x ↦ (e₂ ⟨g x, L x (e₁.symm x u)⟩).2) (K ∩ t) x₀ :=
    continuous_snd.continuousAt.comp_continuousWithinAt
      ((e₂.continuousOn.continuousWithinAt (e₂.mem_source.2 he₂)).comp hLsec
        fun x hx ↦ e₂.mem_source.2 hx.2.2)
  refine he.congr (fun x hx ↦ ?_) ?_
  · rw [← ContinuousLinearMap.inCoordinates_apply_trivializationAt hx.2.1 hx.2.2,
      e₁.apply_mk_symm hx.2.1]
  · rw [← ContinuousLinearMap.inCoordinates_apply_trivializationAt he₁ he₂, e₁.apply_mk_symm he₁]

end OfForallApply

section Sub

variable {B' : Type*} [TopologicalSpace B']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {W : B' → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace F' W)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [∀ x, IsTopologicalAddGroup (W x)]

/-- Reading continuous linear maps `V x →L[𝕜] W y` in the trivializations at `x₀` and `y₀`
commutes with subtraction. -/
theorem ContinuousLinearMap.inCoordinates_sub {x₀ x : B} {y₀ y : B'} (ϕ ψ : V x →L[𝕜] W y) :
    inCoordinates F V F' W x₀ x y₀ y (ϕ - ψ) =
      inCoordinates F V F' W x₀ x y₀ y ϕ - inCoordinates F V F' W x₀ x y₀ y ψ := by
  simp only [inCoordinates, comp_sub, sub_comp]

/-- Reading continuous linear maps `V x →L[𝕜] W y` in the trivializations at `x₀` and `y₀`
commutes with addition. -/
@[simp]
theorem ContinuousLinearMap.inCoordinates_add {x₀ x : B} {y₀ y : B'} (ϕ ψ : V x →L[𝕜] W y) :
    inCoordinates F V F' W x₀ x y₀ y (ϕ + ψ) =
      inCoordinates F V F' W x₀ x y₀ y ϕ + inCoordinates F V F' W x₀ x y₀ y ψ := by
  simp only [inCoordinates, comp_add, add_comp]

/-- Reading continuous linear maps `V x →L[𝕜] W y` in the trivializations at `x₀` and `y₀`
commutes with negation. -/
@[simp]
theorem ContinuousLinearMap.inCoordinates_neg {x₀ x : B} {y₀ y : B'} (ϕ : V x →L[𝕜] W y) :
    inCoordinates F V F' W x₀ x y₀ y (-ϕ) = -inCoordinates F V F' W x₀ x y₀ y ϕ := by
  simp only [inCoordinates, comp_neg, neg_comp]

omit [∀ x, IsTopologicalAddGroup (W x)] in
/-- The zero map reads as zero in the trivializations at any points. -/
@[simp]
theorem ContinuousLinearMap.inCoordinates_zero {x₀ x : B} {y₀ y : B'} :
    inCoordinates F V F' W x₀ x y₀ y (0 : V x →L[𝕜] W y) = 0 := by
  simp only [inCoordinates, comp_zero, zero_comp]

section Bundled

variable (F V F' W) [∀ x, ContinuousConstSMul 𝕜 (W x)]

/-- Reading continuous linear maps `V x →L[𝕜] W y` in the trivializations at `x₀` and `y₀`, as a
continuous linear map to `F →L[𝕜] F'`: precomposition with the inverse of the trivialization at
`x₀` over `x`, followed by postcomposition with the trivialization at `y₀` over `y`. -/
noncomputable def ContinuousLinearMap.inCoordinatesL (x₀ x : B) (y₀ y : B') :
    (V x →L[𝕜] W y) →L[𝕜] F →L[𝕜] F' :=
  postcomp F ((trivializationAt F' W y₀).continuousLinearMapAt 𝕜 y) ∘L
    precomp (W y) ((trivializationAt F V x₀).symmL 𝕜 x)

theorem ContinuousLinearMap.inCoordinatesL_def (x₀ x : B) (y₀ y : B') :
    inCoordinatesL F V F' W x₀ x y₀ y =
      postcomp F ((trivializationAt F' W y₀).continuousLinearMapAt 𝕜 y) ∘L
        precomp (W y) ((trivializationAt F V x₀).symmL 𝕜 x) :=
  (rfl)

@[simp]
theorem ContinuousLinearMap.inCoordinatesL_apply (x₀ x : B) (y₀ y : B') (ϕ : V x →L[𝕜] W y) :
    inCoordinatesL F V F' W x₀ x y₀ y ϕ = inCoordinates F V F' W x₀ x y₀ y ϕ :=
  (rfl)

end Bundled

end Sub

end
