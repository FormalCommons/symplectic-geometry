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
# Parallel transport and open structure groups

Let `D` be a `C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of
finite-dimensional boundaryless Hausdorff manifolds, with compact fibre `Z`, and `γ` a `C^(n+1)`
curve in `B`. This file shows that parallel transport along `γ`, read in two charts of a `C^n`
atlas `A` of `f` (`TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph`), lies in every
structure group `H` of `A` that is open for Tau Ceti's weak Whitney topology on the
diffeomorphisms of `Z`. For instance, `H` may be the orientation-preserving diffeomorphisms of `Z`
(`Diffeomorph.isClopen_orientationPreservingSubgroup`), such as `SymplecticGeometry.diffPlus` for
the Riemann sphere (`SymplecticGeometry.isClopen_diffPlus`).

Transport from `s` to `u` along `γ`, read in two trivializations, is smooth in the final time `u`
and the point of `Z` (`TauCeti.IsEhresmannConnection.contMDiffOn_parallelTransportIn_endTime`).
So, as a diffeomorphism, it depends continuously on `u` for the weak Whitney topology, by Tau
Ceti's `ContMDiff.continuous_diffeomorphWeakWhitney`, as long as `γ u` stays in the base set of
the second trivialization
(`TauCeti.IsEhresmannConnection.continuous_parallelTransportInDiffeomorph`).

Over an interval that `γ` maps into the base set of one chart, read transport twice in that
chart. Near any time `u₀`, transport from `u₀` is continuous and equal to `1` at `u₀`, so it lies
in the open set `H`; since transport composes
(`TauCeti.IsEhresmannConnection.parallelTransportIn_parallelTransportIn`), whether transport from
`s` to `u` lies in `H` is then locally constant in `u`, and it does at `u = s`. A change of
charts conjugates the reading by coordinate changes
(`TauCeti.IsEhresmannConnection.parallelTransportIn_coordChange`), which lie in `H`, so the
relation between two times that every reading of transport between them lies in `H` is
transitive and holds on such intervals. It then holds between any two times, by
`Continuous.induction₂_of_mapsTo_nhds`, as in the proof of
`TauCeti.IsEhresmannConnection.exists_diffeomorph_eqOn_parallelTransport`.

Only the step over one interval uses that `H` is open. So the argument is stated for any
structure group, with that step as a hypothesis
(`TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_mem_of_forall_mapsTo`); this is
what a structure group that is not open, such as a group of Hamiltonian diffeomorphisms, needs.

## Main results

* `TauCeti.IsEhresmannConnection.continuous_parallelTransportInDiffeomorph`: transport read in
  trivializations is continuous in its final time for the weak Whitney topology.
* `TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_mem_of_forall_mapsTo`: transport
  read in two charts of an atlas with structure group `H` lies in `H` if it does over every
  interval that `γ` maps into the base set of one chart, read in that chart.
* `TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_mem`: transport read in two
  charts of an atlas with an open structure group `H` lies in `H`.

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
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [CompactSpace Z] [IsManifold IZ n Z]

/-- **Transport in trivializations is continuous in its final time.** Let `D` be a `C^n`
Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, `γ` a `C^(n+1)` curve in `B`, and `e`, `e'` trivializations of
`f` with compact fibre `Z`, each `C^n` on its source with a `C^n` inverse on its target. If
`γ s ∈ e.baseSet`, then on the times `u` with `γ u ∈ e'.baseSet`, the diffeomorphism of `Z` given
by transport from `s` to `u` read in `e` and `e'` depends continuously on `u` for the weak
Whitney topology. -/
theorem continuous_parallelTransportInDiffeomorph (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    {e e' : Trivialization Z f} (he : ContMDiffOn I (J.prod IZ) n e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I n e.toOpenPartialHomeomorph.symm e.target)
    (he' : ContMDiffOn I (J.prod IZ) n e' e'.source)
    (he'_symm : ContMDiffOn (J.prod IZ) I n e'.toOpenPartialHomeomorph.symm e'.target)
    {s : ℝ} (hs : γ s ∈ e.baseSet) :
    Continuous fun u : {u // γ u ∈ e'.baseSet} ↦ hD.parallelTransportInDiffeomorph e e' γ s u
      hn hf hfp hγ he he_symm he' he'_symm hs u.property := by
  -- The times `u` with `γ u ∈ e'.baseSet`, as an open subset of `ℝ`.
  let W : TopologicalSpace.Opens ℝ := ⟨γ ⁻¹' e'.baseSet, e'.open_baseSet.preimage hγ.continuous⟩
  have hW (u : W) : γ u ∈ e'.baseSet := u.property
  -- Transport from `s`, read in `e` and `e'`, is smooth in its final time and the point of `Z`.
  have hT := hD.contMDiffOn_parallelTransportIn_endTime hn hf hfp hγ he_symm he' hs
  -- State the goal on `W`, which is the same type as the domain but carries the manifold
  -- structure of an open subset of `ℝ` that `continuous_diffeomorphWeakWhitney` needs.
  change Continuous fun u : W ↦ hD.parallelTransportInDiffeomorph e e' γ s u hn hf hfp hγ he he_symm
    he' he'_symm hs u.property
  refine ContMDiff.continuous_diffeomorphWeakWhitney (I' := 𝓘(ℝ, ℝ)) ?_
  refine (hT.comp_contMDiff ((contMDiff_subtypeVal.comp contMDiff_fst).prodMk contMDiff_snd)
    fun p ↦ hW p.1).congr fun p ↦ ?_
  simp only [coe_parallelTransportInDiffeomorph, comp_apply]

variable {A : MapFiber.Atlas Z f} (hA : A.IsContMDiff n J IZ I)
  {K : Subgroup (Z ≃ₘ^n⟮IZ, IZ⟯ Z)}

/-- The local step of `TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_mem`: over an
interval that `γ` maps into the base set of the chart `A.trivAt b`, transport read twice in that
chart lies in every open subgroup `K`. -/
private theorem parallelTransportInDiffeomorph_mem_of_mapsTo_baseSet (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (hK : IsOpen (K : Set (Z ≃ₘ^n⟮IZ, IZ⟯ Z))) {b : B}
    {a c : ℝ} (hmaps : MapsTo γ (Icc a c) (A.trivAt b).baseSet) {s t : ℝ} (hs : s ∈ Icc a c)
    (ht : t ∈ Icc a c) :
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ s t hn hf hfp hγ
      (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b)
      (hA.contMDiffOn_trivAt_symm b) (hmaps hs) (hmaps ht) ∈ K := by
  -- Transport read twice in `A.trivAt b`, from `r` to `u`.
  let T (r u : {u // γ u ∈ (A.trivAt b).baseSet}) : Z ≃ₘ^n⟮IZ, IZ⟯ Z :=
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b) γ r u hn hf hfp hγ
      (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b)
      (hA.contMDiffOn_trivAt_symm b) r.property u.property
  have hT (r : {u // γ u ∈ (A.trivAt b).baseSet}) :
      Continuous (T r) := hD.continuous_parallelTransportInDiffeomorph hn hf hfp hγ
    (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b)
    (hA.contMDiffOn_trivAt_symm b) r.property
  have hTr (r : {u // γ u ∈ (A.trivAt b).baseSet}) : T r r = 1 :=
    hD.parallelTransportInDiffeomorph_self _ _ _ hn hf hfp hγ _ _ r.property
  have hTT (r u w : {u // γ u ∈ (A.trivAt b).baseSet}) : T u w * T r u = T r w :=
    hD.parallelTransportInDiffeomorph_mul_parallelTransportInDiffeomorph _ _ _ _ _ _ _ hn hf hfp
      hγ _ _ _ _ _ _ r.property u.property w.property
  -- Whether transport from `s` lies in `K` is locally constant: near `u₀`, transport from `u₀`
  -- lies in the open `K`, since it is continuous and is `1` at `u₀`.
  have hloc : IsLocallyConstant fun u ↦ T ⟨s, hmaps hs⟩ u ∈ K := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun u₀ ↦ ?_
    filter_upwards [(hT u₀).continuousAt.preimage_mem_nhds
      (hK.mem_nhds (by simp [hTr]))] with u hu
    rw [← hTT _ u₀ u]
    exact propext (K.mul_mem_cancel_left hu)
  -- The times of `[a, c]`, as a preconnected set of such times.
  have hpre : IsPreconnected (((↑) : {u // γ u ∈ (A.trivAt b).baseSet} → ℝ) ⁻¹' Icc a c) := by
    refine (Topology.IsInducing.subtypeVal
      (t := γ ⁻¹' (A.trivAt b).baseSet)).isPreconnected_image.1 ?_
    convert isPreconnected_Icc (a := a) (b := c)
    exact image_preimage_eq_of_subset fun u hu ↦ ⟨⟨u, hmaps hu⟩, rfl⟩
  have h := hloc.apply_eq_of_isPreconnected hpre (x := ⟨s, hmaps hs⟩) (y := ⟨t, hmaps ht⟩) hs ht
  exact (eq_iff_iff.1 h).1 (by simp [hTr])

omit [CompactSpace Z] [IsManifold IZ n Z] in
/-- **Parallel transport stays in a structure group, from a local hypothesis.** Let `D` be a
`C^n` Ehresmann connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional
boundaryless Hausdorff manifolds, `γ` a `C^(n+1)` curve in `B`, and `A` a `C^n` atlas of `f` with
fibre `Z` and structure group `K`, any subgroup of the `C^n` diffeomorphisms of `Z`.
Suppose that whenever `γ` maps an interval `[a, c]` into the base set of a chart `A.trivAt b₀`,
transport along `γ` between any two times of `[a, c]`, read in `A.trivAt b₀` at both ends, lies in
`K`. If `γ s` and `γ t` lie in the base sets of the charts `A.trivAt b` and `A.trivAt b'`,
transport along `γ` from `s` to `t`, read in these charts, is then an element of `K`. -/
theorem parallelTransportInDiffeomorph_mem_of_forall_mapsTo (hn : 1 ≤ n)
    (hf : ContMDiff I J (n + 1) f) (hfp : IsProperMap f) {γ : ℝ → B}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ) (hAK : A.HasStructureGroup K)
    (hloc : ∀ (b₀ : B) (a c : ℝ) (hmaps : MapsTo γ (Icc a c) (A.trivAt b₀).baseSet) (s t : ℝ)
      (hs : s ∈ Icc a c) (ht : t ∈ Icc a c),
      hD.parallelTransportInDiffeomorph (A.trivAt b₀) (A.trivAt b₀) γ s t hn hf hfp hγ
        (hA.contMDiffOn_trivAt b₀) (hA.contMDiffOn_trivAt_symm b₀) (hA.contMDiffOn_trivAt b₀)
        (hA.contMDiffOn_trivAt_symm b₀) (hmaps hs) (hmaps ht) ∈ K)
    {b b' : B} {s t : ℝ} (hs : γ s ∈ (A.trivAt b).baseSet) (ht : γ t ∈ (A.trivAt b').baseSet) :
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
    rw [← hD.parallelTransportInDiffeomorph_mul_parallelTransportInDiffeomorph _ _ _ _ s t u hn hf
      hfp hγ _ _ (hA.contMDiffOn_trivAt _) (hA.contMDiffOn_trivAt_symm _) _ _ hs ht hu]
    exact mul_mem (h₂ _ b'' ht hu) (h₁ b _ hs ht)⟩
  refine hγ.continuous.induction₂_of_mapsTo_nhds
    (fun b ↦ (A.trivAt b).open_baseSet.mem_nhds (A.mem_baseSet_trivAt b)) R
    (fun b₀ a c hmaps s hs' t ht' b b' hs ht ↦ ?_) s t b b' hs ht
  -- Over an interval in the base set of `A.trivAt b₀`, change the charts to that one: the
  -- coordinate changes lie in `K`.
  obtain ⟨φ, hφK, hφ⟩ := MapFiber.Atlas.hasStructureGroup_iff.1 hAK b b₀ (γ s) hs (hmaps hs')
  obtain ⟨φ', hφ'K, hφ'⟩ := MapFiber.Atlas.hasStructureGroup_iff.1 hAK b₀ b' (γ t) (hmaps ht') ht
  convert mul_mem (mul_mem hφ'K (hloc b₀ a c hmaps s t hs' ht')) hφK using 1
  ext v
  simp only [coe_parallelTransportInDiffeomorph, Diffeomorph.mul_apply, hφ, hφ',
    hD.parallelTransportIn_coordChange hn hf hfp hγ (hmaps hs') hs (hmaps ht')]

/-- **Parallel transport stays in an open structure group.** Let `D` be a `C^n` Ehresmann
connection, `1 ≤ n`, on a proper `C^(n+1)` map `f : P → B` of finite-dimensional boundaryless
Hausdorff manifolds, `γ` a `C^(n+1)` curve in `B`, and `A` a `C^n` atlas of `f` with compact
fibre `Z` and structure group `K`, a subgroup of the `C^n` diffeomorphisms of `Z` that is open
for the weak Whitney topology. If `γ s` and `γ t` lie in the base sets of the charts
`A.trivAt b` and `A.trivAt b'`, transport along `γ` from `s` to `t`, read in these charts, is an
element of `K`. -/
theorem parallelTransportInDiffeomorph_mem (hn : 1 ≤ n) (hf : ContMDiff I J (n + 1) f)
    (hfp : IsProperMap f) {γ : ℝ → B} (hγ : ContMDiff 𝓘(ℝ, ℝ) J (n + 1) γ)
    (hAK : A.HasStructureGroup K) (hK : IsOpen (K : Set (Z ≃ₘ^n⟮IZ, IZ⟯ Z))) {b b' : B}
    {s t : ℝ} (hs : γ s ∈ (A.trivAt b).baseSet) (ht : γ t ∈ (A.trivAt b').baseSet) :
    hD.parallelTransportInDiffeomorph (A.trivAt b) (A.trivAt b') γ s t hn hf hfp hγ
      (hA.contMDiffOn_trivAt b) (hA.contMDiffOn_trivAt_symm b) (hA.contMDiffOn_trivAt b')
      (hA.contMDiffOn_trivAt_symm b') hs ht ∈ K :=
  hD.parallelTransportInDiffeomorph_mem_of_forall_mapsTo hA hn hf hfp hγ hAK
    (fun _ _ _ hmaps _ _ hs ht ↦
      hD.parallelTransportInDiffeomorph_mem_of_mapsTo_baseSet hA hn hf hfp hγ hK hmaps hs ht)
    hs ht

end IsEhresmannConnection

end TauCeti

end
