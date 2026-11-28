/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.Smooth
public import SymplecticGeometry.Geometry.Manifold.FiberBundle.StructureGroup
public import TauCeti.Geometry.Diffeomorphism.Topology
import SymplecticGeometry.Topology.Connected.Clopen

/-!
# Parallel transport and clopen structure groups

Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of
finite-dimensional boundaryless Hausdorff manifolds, with compact fibre `Z`, and `γ` a `C^(n+1)`
curve in `B`. This file shows that parallel transport along `γ`, read in two charts of a `C^n`
atlas `A` of `f` (`TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph`), lies in every
structure group `H` of `A` that is open and closed for Tau Ceti's weak Whitney topology on the
diffeomorphisms of `Z`. For instance, `H` may be the orientation-preserving diffeomorphisms of `Z`
(`Diffeomorph.isClopen_orientationPreservingSubgroup`), such as `SymplecticGeometry.diffPlus` for
the Riemann sphere (`SymplecticGeometry.isClopen_diffPlus`).

Transport from `s` to `t` along `γ ∘ φ`, read in two trivializations, is transport from `φ s` to
`φ t` along `γ` (`TauCeti.IsEhresmannConnection.parallelTransportIn_comp`). Hence transport from
`s` to `u` along `γ` is transport from `0` to `1` along the family of curves
`r ↦ γ (s + (u - s) * r)` with parameter `u`, which is smooth in `u` and the point of `Z`
(`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_param`). So, as a diffeomorphism,
it depends continuously on `u` for the weak Whitney topology, by Tau Ceti's
`ContMDiff.continuous_diffeomorphWeakWhitney`, as long as `γ u` stays in the base set of the
second trivialization (`TauCeti.IsEhresmannConnection.continuous_parallelTransportInDiffeomorph`).

Over an interval that `γ` maps into the base set of one chart, transport from `s` to `u` read
twice in that chart is the identity at `u = s` and moves continuously with `u`, so it stays in
the clopen set `H`. A change of charts conjugates the reading by coordinate changes
(`TauCeti.IsEhresmannConnection.parallelTransportIn_coordChange`), which lie in `H`, and transport
composes (`TauCeti.IsEhresmannConnection.parallelTransportIn_parallelTransportIn`), so the
relation between two times that every reading of transport between them lies in `H` is
transitive and holds on such intervals. It then holds between any two times, by
`Continuous.induction₂_of_mapsTo_nhds`, as in the proof of
`TauCeti.IsEhresmannConnection.exists_diffeomorph_eqOn_parallelTransport`.

## Main results

* `TauCeti.IsEhresmannConnection.parallelTransportIn_comp`: transport read in trivializations
  along a reparametrized curve.
* `TauCeti.IsEhresmannConnection.continuous_parallelTransportInDiffeomorph`: transport read in
  trivializations is continuous in its final time for the weak Whitney topology.
* `TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_mem`: transport read in two
  charts of an atlas with a clopen structure group `H` lies in `H`.

## References

* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §6.3.
* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Graduate Texts in Mathematics 33,
  Springer, 1976, Chapter 2, §1 (the weak topology).
-/

public section

noncomputable section

open Function Bundle Set Filter
open scoped ContDiff Manifold Topology TauCeti.DiffeomorphWeakWhitney

namespace TauCeti

namespace IsEhresmannConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] [I.Boundaryless]
  [T2Space P]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B] [J.Boundaryless]
  [T2Space B]
  {n : ℕ∞} {f : P → B} {D : Π x : P, Submodule ℝ (TangentSpace I x)}
  (hD : IsEhresmannConnection I J n f D)
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z]

/-- Transport from `s` to `t` along a reparametrization `γ ∘ φ`, read in two trivializations, is
transport from `φ s` to `φ t` along `γ`, read in the same trivializations. -/
theorem parallelTransportIn_comp (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (e e' : Trivialization Z f) (s t : ℝ) :
    hD.parallelTransportIn e e' (γ ∘ φ) s t = hD.parallelTransportIn e e' γ (φ s) (φ t) := by
  funext v
  rw [parallelTransportIn_def, parallelTransportIn_def, hD.parallelTransport_comp hn hf hfp hγ hφ,
    comp_apply]

variable [CompactSpace Z] [IsManifold IZ n Z]

/-- **Transport in trivializations is continuous in its final time.** Let `D` be a `C^n`
Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, `γ` a `C^(n+1)` curve in `B`, and `e`, `e'` trivializations of
`f` with compact fibre `Z`, each `C^n` on its source with a `C^n` inverse on its target. If
`γ s ∈ e.baseSet`, then on the open set `W` of times `u` with `γ u ∈ e'.baseSet`, the
diffeomorphism of `Z` given by transport from `s` to `u` read in `e` and `e'` depends continuously
on `u` for the weak Whitney topology. -/
theorem continuous_parallelTransportInDiffeomorph (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    {e e' : Trivialization Z f} (he : ContMDiffOn I (J.prod IZ) n e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source)
    (he'_symm : ContMDiffOn (J.prod IZ) I n e'.toOpenPartialHomeomorph.symm e'.target)
    {s : ℝ} (hs : γ s ∈ e.baseSet) (W : TopologicalSpace.Opens ℝ)
    (hW : ∀ u ∈ W, γ u ∈ e'.baseSet) :
    Continuous fun u : W ↦ hD.parallelTransportInDiffeomorph e e' γ s u hn hf hfp hγ he he_symm
      he' he'_symm hs (hW u u.property) := by
  -- Transport from `s` to `u` is transport from `0` to `1` along `r ↦ γ (s + (u - s) * r)`.
  let φ : ℝ × ℝ → ℝ := fun p ↦ s + (p.1 - s) * p.2
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (n + 1) φ :=
    contMDiff_const.add ((contMDiff_fst.sub contMDiff_const).smul contMDiff_snd)
  have hT := hD.contMDiffOn_parallelTransportIn_param hn hf hfp isOpen_univ
    (hγ.comp hφ).contMDiffOn he_symm he' 0 1
  refine ContMDiff.continuous_diffeomorphWeakWhitney (I' := 𝓘(ℝ, ℝ)) ?_
  refine (hT.comp_contMDiff ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)
    fun p ↦ ⟨mem_univ _, by simpa [φ] using hs, by simpa [φ] using hW _ p.1.property⟩).congr
    fun p ↦ ?_
  have h := hD.parallelTransportIn_comp hn hf hfp hγ (φ := fun r ↦ s + ((p.1 : ℝ) - s) * r)
    (by fun_prop) e e' 0 1
  simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at h
  simp only [coe_parallelTransportInDiffeomorph, comp_apply, ← h]
  -- The two sides differ only in how the curve `r ↦ γ (s + (u - s) * r)` is written.
  rfl

variable {A : MapFiber.Atlas Z f} (hA : A.IsContMDiff n J IZ I)
  {K : Subgroup (Z ≃ₘ^n⟮IZ, IZ⟯ Z)}

include hA in
/-- The local step of `TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_mem`: over an
interval that `γ` maps into the base set of the chart `A.trivAt b`, transport read twice in that
chart lies in every clopen subgroup `K`. -/
private theorem parallelTransportInDiffeomorph_mem_of_mapsTo_baseSet (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (hK : IsClopen (K : Set (Z ≃ₘ^n⟮IZ, IZ⟯ Z))) {b : B}
    {a c : ℝ} (hmaps : MapsTo γ (Icc a c) (A.trivAt b).baseSet) {s t : ℝ} (hs : s ∈ Icc a c)
    (ht : t ∈ Icc a c) :
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ s t hn hf hfp hγ
      (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b)
      (hA.contMDiffOn_trivAt_symm b) (hmaps hs) (hmaps ht) ∈ K := by
  let W : TopologicalSpace.Opens ℝ :=
    ⟨γ ⁻¹' (A.trivAt b).baseSet, (A.trivAt b).open_baseSet.preimage hγ.continuous⟩
  have hW : ∀ u ∈ W, γ u ∈ (A.trivAt b).baseSet := fun _ hu ↦ hu
  have hcont := hD.continuous_parallelTransportInDiffeomorph hn hf hfp hγ
    (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b)
    (hA.contMDiffOn_trivAt_symm b) (hmaps hs) W hW
  -- The times of `[a, c]`, as a preconnected subset of `W`.
  have hpre : IsPreconnected (((↑) : W → ℝ) ⁻¹' Icc a c) := by
    refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
    convert isPreconnected_Icc (a := a) (b := c)
    exact image_preimage_eq_of_subset fun u hu ↦ ⟨⟨u, hmaps hu⟩, rfl⟩
  have hsub := hpre.subset_isClopen (hK.preimage hcont) ⟨⟨s, hmaps hs⟩, hs, ?_⟩
  · exact hsub (a := ⟨t, hmaps ht⟩) ht
  -- At `u = s`, transport is the identity.
  rw [mem_preimage, SetLike.mem_coe]
  convert K.one_mem
  ext v
  simp [parallelTransportIn_self _ (hmaps hs)]

include hA in
/-- **Parallel transport stays in a clopen structure group.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless
Hausdorff manifolds, `γ` a `C^(n+1)` curve in `B`, and `A` a `C^n` atlas of `f` with compact
fibre `Z` and structure group `K`, a subgroup of the `C^n` diffeomorphisms of `Z` that is open and
closed for the weak Whitney topology. If `γ s` and `γ t` lie in the base sets of the charts
`A.trivAt b` and `A.trivAt b'`, transport along `γ` from `s` to `t`, read in these charts, is an
element of `K`. -/
theorem parallelTransportInDiffeomorph_mem (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    (hAK : A.HasStructureGroup K) (hK : IsClopen (K : Set (Z ≃ₘ^n⟮IZ, IZ⟯ Z))) {b b' : B}
    {s t : ℝ} (hs : γ s ∈ (A.trivAt b).baseSet) (ht : γ t ∈ (A.trivAt b').baseSet) :
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b') γ s t hn hf hfp hγ
      (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b')
      (hA.contMDiffOn_trivAt_symm b') hs ht ∈ K := by
  -- Times between which transport, read in any two charts, lies in `K`.
  let R : ℝ → ℝ → Prop := fun s t ↦ ∀ (b b' : B) (hs : γ s ∈ (A.trivAt b).baseSet)
    (ht : γ t ∈ (A.trivAt b').baseSet), hD.parallelTransportInDiffeomorph (A.trivAt b)
      (A.trivAt b') γ s t hn hf hfp hγ (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b)
      (hA.contMDiffOn_trivAt b') (hA.contMDiffOn_trivAt_symm b') hs ht ∈ K
  -- The relation is transitive: transport composes, through the chart at the middle point.
  have htrans : IsTrans ℝ R := ⟨fun s t u h₁ h₂ b b'' hs hu ↦ by
    have ht := A.mem_baseSet_trivAt (γ t)
    convert mul_mem (h₂ _ b'' ht hu) (h₁ b _ hs ht) using 1
    ext v
    simp only [coe_parallelTransportInDiffeomorph, Diffeomorph.mul_apply,
      hD.parallelTransportIn_parallelTransportIn hn hf hfp hγ _ hs ht]⟩
  refine hγ.continuous.induction₂_of_mapsTo_nhds
    (fun b ↦ (A.trivAt b).open_baseSet.mem_nhds (A.mem_baseSet_trivAt b)) R
    (fun b₀ a c hmaps s hs' t ht' b b' hs ht ↦ ?_) s t b b' hs ht
  -- Over an interval in the base set of `A.trivAt b₀`, change the charts to that one: the
  -- coordinate changes lie in `K`.
  obtain ⟨φ, hφK, hφ⟩ := MapFiber.Atlas.hasStructureGroup_iff.1 hAK b b₀ (γ s) hs (hmaps hs')
  obtain ⟨φ', hφ'K, hφ'⟩ := MapFiber.Atlas.hasStructureGroup_iff.1 hAK b₀ b' (γ t) (hmaps ht') ht
  convert mul_mem (mul_mem hφ'K (hD.parallelTransportInDiffeomorph_mem_of_mapsTo_baseSet hA hn
    hf hfp hγ hK hmaps hs' ht')) hφK using 1
  ext v
  simp only [coe_parallelTransportInDiffeomorph, Diffeomorph.mul_apply, hφ, hφ',
    hD.parallelTransportIn_coordChange hn hf hfp hγ (hmaps hs') hs (hmaps ht')]

end IsEhresmannConnection

end TauCeti

end
