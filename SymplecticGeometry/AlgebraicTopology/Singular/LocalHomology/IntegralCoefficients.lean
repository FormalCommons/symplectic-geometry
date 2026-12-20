/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.LocalHomology.System
public import TauCeti.Topology.Homeomorph.Action
import SymplecticGeometry.AlgebraicTopology.Singular.RelativeMapCoefficients
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.TopDegreeCoefficients
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import TauCeti.CategoryTheory.Preadditive.NSMul

/-!
# Integral and ring coefficients of the local homology at a point

Let `φ : M ⇀ E` be a chart at a point `x` of a space `M`, into a real normed space `E` of
dimension `n`, and let `f : M → M` be a continuous map for which `x` is the only preimage of
itself. Tau Ceti records local orientations, and the local orientability of implicit atlases,
with the integral coefficients `ULift ℤ`, while orientation sheaves take their coefficients in a
commutative ring `k`. This file compares the action of `f` on the local homology
`Hₙ(M, M ∖ {x})` with the two kinds of coefficients:

* with nontrivial coefficients, `Hₙ(M, M ∖ {x})` is nontrivial
  (`TauCeti.nontrivial_localHomology_singleton`);
* `f` acts on `Hₙ(M, M ∖ {x}; ULift ℤ)` as multiplication by an integer
  (`TauCeti.exists_localHomologyMap_uliftInt_eq_zsmul`);
* if `f` acts on `Hₙ(M, M ∖ {x}; ULift ℤ)` as multiplication by an integer `u`, it acts as
  multiplication by `u` on `Hₙ(M, M ∖ {x}; N)` for every abelian group `N`
  (`TauCeti.localHomologyMap_eq_zsmul_of_uliftInt`), and on `Hₙ(M, M ∖ {x}; N)` for every
  module `N` over a ring `k` (`TauCeti.localHomologyMap_eq_zsmul_of_uliftInt_of_ring`); with
  coefficients a commutative ring `k`, it acts as multiplication by the image of `u` in `k`
  (`TauCeti.localHomologyMap_eq_intCast_smul_of_uliftInt`);
* for a homeomorphism `f` fixing `x`, such an integer is `1` or `-1`
  (`TauCeti.eq_one_or_eq_neg_one_of_localHomologyMap_uliftInt_eq_zsmul`).

The statement for abelian groups holds because the identification `Hₙ(M, M ∖ {x}; N) ≅ N`
given by the chart, `TauCeti.singularHomologyComplSingletonFinrankIso`, is natural in the
coefficients `N` (`TauCeti.singularHomologyComplSingletonFinrankIso_hom_coefficient_naturality`),
so the action of `f` on it is determined by its value on the generator with coefficients
`ULift ℤ`.
The statement for modules over a ring `k` follows from it by restricting scalars from `k` to
`ℤ`, which commutes with relative singular homology
(`TopPair.singularHomologyMapCoefficientsIso`). No flatness of `k` over `ℤ` is needed, unlike
for the flat base change `TauCeti.singularHomologyTensorIso`.
The nontriviality of the local homology transports that of the coefficients along the same
identification, as in a step of the proof of Tau Ceti's
`TauCeti.IsFundamentalClass.singularHomologyToLocalHomology_ne_zero`, here for any chart.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002]
  ([free copy](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)), Section 3.3 (local orientations
  with coefficients in a commutative ring).
* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.2 (local orientability, on stalks with
  coefficients in a ring).
-/

public section

noncomputable section

open CategoryTheory Limits Module

universe w

namespace TauCeti

variable {M : Type w} [TopologicalSpace M] [T1Space M] {E : Type w} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Integral coefficients determine all abelian coefficients.** Let `x` be a point with a chart
to a real normed space of dimension `n`, and let `f` be a continuous self-map for which `x` is the
only preimage of itself. If `f` acts on `Hₙ(M, M ∖ {x}; ULift ℤ)` as multiplication by `u`, it
acts on `Hₙ(M, M ∖ {x}; N)` as multiplication by `u` for every abelian group `N`. -/
theorem localHomologyMap_eq_zsmul_of_uliftInt (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n) {f : C(M, M)} (hf : f ⁻¹' {x} ⊆ {x})
    {u : ℤ} (h : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) f hf n = u • 𝟙 _)
    (N : ModuleCat.{w} ℤ) : localHomologyMap N f hf n = u • 𝟙 _ := by
  subst hn
  let θ (N : ModuleCat.{w} ℤ) := singularHomologyComplSingletonFinrankIso N φ hx
  -- The action of `f`, read through `θ`, is natural in the coefficients.
  have hnat : ∀ (N N' : ModuleCat.{w} ℤ) (ψ : N ⟶ N'),
      ψ ≫ (θ N').inv ≫ localHomologyMap N' f hf _ ≫ (θ N').hom =
        ((θ N).inv ≫ localHomologyMap N f hf _ ≫ (θ N).hom) ≫ ψ := by
    intro N N' ψ
    rw [← Category.assoc, ← singularHomologyComplSingletonFinrankIso_inv_coefficient_naturality,
      Category.assoc, Category.assoc, Category.assoc, localHomologyMap_def,
      ← TopPair.singularHomologyMap_singularHomologyCoefficientMap_assoc,
      singularHomologyComplSingletonFinrankIso_hom_coefficient_naturality, localHomologyMap_def]
  -- `f` acts as `u • 𝟙` exactly when its conjugate by `θ` does.
  have hc (N : ModuleCat.{w} ℤ) := (θ N).eq_zsmul_id_iff_of_comp_hom_eq_hom_comp
    (g := (θ N).inv ≫ localHomologyMap N f hf _ ≫ (θ N).hom) (by rw [Iso.hom_inv_id_assoc]) u
  rw [hc] at h ⊢
  ext r
  -- The coefficient map `ULift ℤ → N` sending `1` to `r`.
  let ψ : ModuleCat.of ℤ (ULift.{w} ℤ) ⟶ N :=
    ModuleCat.ofHom ((LinearMap.toSpanSingleton ℤ N r).comp ULift.moduleEquiv.toLinearMap)
  have hψ : ψ.hom (ULift.up 1) = r := by
    simp only [ψ, ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      ULift.moduleEquiv_apply, LinearMap.toSpanSingleton_apply]
    exact @one_smul ℤ N _ Module.toDistribMulAction.toMulAction r
  have key := congrArg (fun g ↦ g.hom (ULift.up 1)) (hnat _ N ψ)
  rw [h] at key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hψ] at key
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  rw [key]
  simp only [ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_id, LinearMap.id_apply,
    map_zsmul, hψ]
  simp

/-- **Integral coefficients determine module coefficients.** Let `x` be a point with a chart to a
real normed space of dimension `n`, and let `f` be a continuous self-map for which `x` is the only
preimage of itself. If `f` acts on `Hₙ(M, M ∖ {x}; ULift ℤ)` as multiplication by `u`, it acts on
`Hₙ(M, M ∖ {x}; N)` as multiplication by `u` for every module `N` over a ring `k`. -/
theorem localHomologyMap_eq_zsmul_of_uliftInt_of_ring (k : Type w) [Ring k]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n)
    {f : C(M, M)} (hf : f ⁻¹' {x} ⊆ {x}) {u : ℤ}
    (h : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) f hf n = u • 𝟙 _)
    (N : ModuleCat.{w} k) : localHomologyMap N f hf n = u • 𝟙 _ := by
  let G := ModuleCat.restrictScalars.{w} (Int.castRingHom k)
  refine G.map_injective ?_
  have hG := TopPair.singularHomologyMapCoefficientsIso_hom_naturality G N
    (P := TopPair.ofSubset ({x}ᶜ : Set (TopCat.of M)))
    (TopPair.ofSubsetMap (X := TopCat.of M) (Y := TopCat.of M) (B := {x}ᶜ) (B' := {x}ᶜ)
      (TopCat.ofHom f) (fun _ hy hfy ↦ hy (hf hfy))) n
  rw [← localHomologyMap_def (G.obj N) f hf n, ← localHomologyMap_def N f hf n,
    localHomologyMap_eq_zsmul_of_uliftInt φ hx hn hf h, ← Iso.eq_comp_inv] at hG
  rw [hG, Functor.map_zsmul, CategoryTheory.Functor.map_id]
  simp

/-- **Integral coefficients determine ring coefficients.** Let `x` be a point with a chart to a
real normed space of dimension `n`, and let `f` be a continuous self-map for which `x` is the only
preimage of itself. If `f` acts on `Hₙ(M, M ∖ {x}; ULift ℤ)` as multiplication by `u`, it acts on
`Hₙ(M, M ∖ {x}; k)` as multiplication by the image of `u` in `k`, for every commutative ring
`k`. -/
theorem localHomologyMap_eq_intCast_smul_of_uliftInt (k : Type w) [CommRing k]
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n)
    {f : C(M, M)} (hf : f ⁻¹' {x} ⊆ {x}) {u : ℤ}
    (h : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) f hf n = u • 𝟙 _) :
    localHomologyMap (ModuleCat.of k k) f hf n = (u : k) • 𝟙 _ := by
  rw [Int.cast_smul_eq_zsmul]
  exact localHomologyMap_eq_zsmul_of_uliftInt_of_ring k φ hx hn hf h _

/-- **The local homology at a point with a chart is nontrivial** in the top degree `n`, with
nontrivial coefficients: through the chart, `Hₙ(M, M ∖ {x}; N)` is a copy of `N`. -/
theorem nontrivial_localHomology_singleton {R : Type*} [Ring R] (N : ModuleCat.{w} R)
    [Nontrivial N] (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ}
    (hn : finrank ℝ E = n) : Nontrivial (localHomology N ({x} : Set M) n : ModuleCat.{w} R) := by
  subst hn
  exact (singularHomologyComplSingletonFinrankIso N φ hx).toLinearEquiv.toEquiv.nontrivial

/-- **A self-map acts on integral local homology by an integer.** Let `x` be a point with a chart
to a real normed space of dimension `n`, and let `f` be a continuous self-map for which `x` is the
only preimage of itself. Then `f` acts on `Hₙ(M, M ∖ {x}; ULift ℤ)` as multiplication by an
integer: through the chart this module is `ULift ℤ`, on which every endomorphism is multiplication
by its value at `1`. -/
theorem exists_localHomologyMap_uliftInt_eq_zsmul (φ : OpenPartialHomeomorph M E) {x : M}
    (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n) (f : C(M, M)) (hf : f ⁻¹' {x} ⊆ {x}) :
    ∃ u : ℤ, localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) f hf n = u • 𝟙 _ := by
  subst hn
  let θ := singularHomologyComplSingletonFinrankIso (ModuleCat.of ℤ (ULift.{w} ℤ)) φ hx
  let g := θ.inv ≫ localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) f hf _ ≫ θ.hom
  refine ⟨(g.hom (ULift.up 1)).down, (θ.eq_zsmul_id_iff_of_comp_hom_eq_hom_comp
    (g := g) (by rw [Iso.hom_inv_id_assoc]) _).2 ?_⟩
  ext ⟨r⟩
  have hr : (ULift.up r : ULift.{w} ℤ) = r • ULift.up 1 := by ext; simp
  rw [hr, map_zsmul]
  simp [mul_comm]

/-- **The integral action of a homeomorphism at a fixed point is `±1`.** Let `x` be a point with a
chart to a real normed space of dimension `n`, and let `f` be a homeomorphism fixing `x`. If `f`
acts on `Hₙ(M, M ∖ {x}; ULift ℤ)` as multiplication by an integer `u`, then `u = 1` or
`u = -1`. -/
theorem eq_one_or_eq_neg_one_of_localHomologyMap_uliftInt_eq_zsmul
    (φ : OpenPartialHomeomorph M E) {x : M} (hx : x ∈ φ.source) {n : ℕ} (hn : finrank ℝ E = n)
    {f : M ≃ₜ M} (hfx : f x = x) {u : ℤ}
    (h : localHomologyMap (ModuleCat.of ℤ (ULift.{w} ℤ)) f.toContinuousMap
      (Homeomorph.preimage_singleton_subset_of_apply_eq hfx) n = u • 𝟙 _) :
    u = 1 ∨ u = -1 := by
  subst hn
  let θ (N : ModuleCat.{w} ℤ) := singularHomologyComplSingletonFinrankIso N φ hx
  let U := ModuleCat.of ℤ (ULift.{w} ℤ)
  have hsymm : f.symm x = x := f.symm_apply_eq.2 hfx.symm
  have hiso := isIso_localHomologyMap_homeomorph U f
    (Homeomorph.preimage_singleton_subset_of_apply_eq hfx)
    (Homeomorph.preimage_singleton_subset_of_apply_eq hsymm) (finrank ℝ E)
  rw [h] at hiso
  -- Read through `θ`, multiplication by `u` is invertible on `ULift ℤ`.
  have hconj : (θ U).inv ≫ (u • 𝟙 _) ≫ (θ U).hom = u • 𝟙 U := by simp
  have : IsIso (u • 𝟙 U) := hconj ▸ inferInstance
  have h1 := congrArg (fun g ↦ (g.hom (ULift.up (1 : ℤ))).down) (IsIso.hom_inv_id (u • 𝟙 U))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_apply,
    ModuleCat.hom_zsmul, LinearMap.smul_apply] at h1
  rw [map_zsmul, ULift.smul_down, smul_eq_mul] at h1
  exact Int.eq_one_or_neg_one_of_mul_eq_one h1

end TauCeti
