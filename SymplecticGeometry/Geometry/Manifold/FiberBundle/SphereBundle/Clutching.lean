/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.StructureGroup
import SymplecticGeometry.Topology.FiberBundle.Trivialization
import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
import SymplecticGeometry.Geometry.Manifold.Morse.BandFlow
import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Basic
import TauCeti.Topology.FiberBundle.Proper

/-!
# Trivializations of bundles across bands of a function

Let `p : M → B` be a map with a smooth atlas `A` whose fibre `Z` is compact and whose structure
group `K` is open for the weak Whitney topology, such as `SymplecticGeometry.diffPlus` for an
oriented $S^2$-bundle (`SymplecticGeometry.isClopen_diffPlus`). This file proves the band step of
Milnor's handle induction for such bundles: a trivialization over a neighbourhood of the part
`{f ≤ a} \ ⋃ i, D i` of a sublevel set of a function `f` on a compact base extends to one over a
neighbourhood of `{f ≤ b} \ ⋃ i, D i`, as long as `f` has no critical point in
`f⁻¹[a, b] \ ⋃ i, D i`. The sets `D i`, such as small discs around the local maxima of a Morse
function, are open, `f` exceeds a value `c i` on `D i` and is at most `c i` on its frontier. A
band that reaches the level of a local maximum has a critical value, inside the disc around that
maximum, so the hypothesis asks for no critical point outside the discs rather than for no
critical value.

The trivializations live on open subsets of `B` with the smooth structure of `B`: each is smooth
on its source with a smooth inverse on its target, and its coordinate changes with the charts of
`A` lie in `K`.

The proof takes the flow `φ` of `SymplecticGeometry.exists_flow_mapsTo_sublevel_diff`, whose
time-`(b - a)` map pushes `{f ≤ b} \ ⋃ i, D i` into `{f ≤ a} \ ⋃ i, D i`, and lifts it to a
diffeomorphism `Φ` of `M` by parallel transport along its trajectories, for an Ehresmann
connection of `p` (Tau Ceti's `Manifold.IsSubmersion.exists_isEhresmannConnection` and
`TauCeti.IsEhresmannConnection.flowLiftDiffeomorph`). The trivialization over the lower piece,
pulled back along `Φ` (`Bundle.Trivialization.compHomeomorphOver`), is the one over the upper
piece. Its coordinate change with a chart of `A` is the coordinate change of the original
trivialization with a chart, followed by parallel transport read in two charts, and this transport
lies in `K` by `TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_mem`. This general
step, for any flow, is `SymplecticGeometry.exists_trivialization_flow_preimage`.

## Main results

* `SymplecticGeometry.exists_trivialization_flow_preimage`: a trivialization with base set `U`
  gives one with base set `(φ T)⁻¹' U`, for a smooth flow `φ` of the base, keeping smoothness and
  the coordinate changes in `K`.
* `SymplecticGeometry.exists_trivialization_sublevel_diff`: the band step.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3 (Theorem 3.1).
* [D. McDuff, D. Salamon, *Introduction to Symplectic Topology*, 3rd ed.][McDuffSalamon2017],
  §6.2, where sphere bundles over surfaces are classified.
-/

public section

open Function Set Bundle
open scoped ContDiff Manifold TauCeti.DiffeomorphWeakWhitney

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {B : Type*} [TopologicalSpace B] [ChartedSpace G B] [IsManifold J ∞ B] [J.Boundaryless]
  [T2Space B]
  {EZ : Type*} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ]
  {HZ : Type*} [TopologicalSpace HZ] {IZ : ModelWithCorners ℝ EZ HZ}
  {Z : Type*} [TopologicalSpace Z] [ChartedSpace HZ Z] [CompactSpace Z] [IsManifold IZ ∞ Z]
  {p : M → B} {A : TauCeti.MapFiber.Atlas Z p} {K : Subgroup (Z ≃ₘ⟮IZ, IZ⟯ Z)}

/-- **Moving a trivialization along a flow of the base.** Let `p : M → B` have a smooth atlas `A`
with compact fibre `Z` and a structure group `K` that is open for the weak Whitney topology, with
`M` σ-compact, and let `φ` be a flow of `B`, jointly smooth in the time and the point. For a
trivialization `e` of `p`, smooth with a smooth inverse, whose coordinate changes with the charts
of `A` lie in `K`, and a time `T`, there is a trivialization `e'` with the same properties and
base set `(φ T)⁻¹' e.baseSet`. -/
theorem exists_trivialization_flow_preimage [SigmaCompactSpace M] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) (hK : IsOpen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) (φ : Flow ℝ B)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × B ↦ φ p.1 p.2)) (T : ℝ)
    (e : Trivialization Z p) (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : ∀ b, ∀ x ∈ e.baseSet, x ∈ (A.trivAt b).baseSet →
      ∃ g ∈ K, ⇑g = e.coordChange (A.trivAt b) x) :
    ∃ e' : Trivialization Z p, e'.baseSet = φ T ⁻¹' e.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      ∀ b, ∀ x ∈ e'.baseSet, x ∈ (A.trivAt b).baseSet →
        ∃ g ∈ K, ⇑g = e'.coordChange (A.trivAt b) x := by
  have hfp : IsProperMap p :=
    TauCeti.isProperMap_of_forall_exists_trivialization fun b ↦ ⟨A.trivAt b, A.mem_baseSet_trivAt b⟩
  obtain ⟨D, hD⟩ := (hA.isSubmersion (by exact_mod_cast le_top)).exists_isEhresmannConnection
    (m := ⊤) (by exact_mod_cast le_rfl)
  have hn : (1 : ℕ∞) ≤ ⊤ := le_top
  have hp : ContMDiff I J ((⊤ : ℕ∞) + 1) p := by simpa using hA.contMDiff_proj
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod J) J ((⊤ : ℕ∞) + 1) (fun p : ℝ × B ↦ φ p.1 p.2) := by
    simpa using hφ
  let Φ := hD.flowLiftDiffeomorph φ T hn hp hfp hφ'
  have hΦ (q : M) : p (Φ q) = φ.toHomeomorph T (p q) := hD.apply_flowLiftDiffeomorph _ _ _ _ _ _ q
  let e' := e.compHomeomorphOver Φ.toHomeomorph (φ.toHomeomorph T) hΦ
  have hψ_symm : ContMDiff J J ∞ (φ.toHomeomorph T).symm :=
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hψ : ContMDiff J J ∞ (φ.toHomeomorph T) := hφ.comp (contMDiff_const.prodMk contMDiff_id)
  refine ⟨e', e.compHomeomorphOver_baseSet _ _ hΦ,
    e.contMDiffOn_compHomeomorphOver hΦ he Φ.contMDiff hψ_symm,
    e.contMDiffOn_compHomeomorphOver_symm hΦ he_symm Φ.symm.contMDiff hψ, fun b x hx hxb ↦ ?_⟩
  -- The trajectory through `φ T x`, which reaches `x` at time `-T`.
  rw [e.compHomeomorphOver_baseSet _ _ hΦ] at hx
  -- The trajectory through `φ T x`, which reaches `x` at time `-T`.
  set γ : ℝ → B := fun u ↦ φ u (φ T x)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) J ((⊤ : ℕ∞) + 1) γ :=
    hφ'.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ0 : γ 0 = φ T x := φ.map_zero_apply _
  have hγT : γ (-T) = x := by simp [γ, ← Flow.map_add]
  have hx' : γ 0 ∈ e.baseSet := hγ0 ▸ hx
  have hy : γ 0 ∈ (A.trivAt (γ 0)).baseSet := A.mem_baseSet_trivAt _
  have hxb' : γ (-T) ∈ (A.trivAt b).baseSet := hγT ▸ hxb
  obtain ⟨g₀, hg₀K, hg₀⟩ := heK (γ 0) (γ 0) hx' hy
  refine ⟨hD.parallelTransportInDiffeomorph (A.trivAt (γ 0)) (A.trivAt b) γ 0 (-T) hn hp hfp hγ
      (hA.contMDiffOn_trivAt _) (hA.contMDiffOn_trivAt_symm _) (hA.contMDiffOn_trivAt b)
      (hA.contMDiffOn_trivAt_symm b) hy hxb' * g₀,
    mul_mem (hD.parallelTransportInDiffeomorph_mem hA hn hp hfp hγ hAK hK hy hxb') hg₀K, ?_⟩
  ext v
  have h := hD.parallelTransportIn_coordChange hn hp hfp hγ (e₂' := A.trivAt b) hy hx' hxb' v
  rw [(A.trivAt b).coordChange_same_apply hxb'] at h
  rw [show e'.coordChange (A.trivAt b) x v = _ from
      e.coordChange_compHomeomorphOver_left Φ.toHomeomorph _ hΦ _ _ _,
    Diffeomorph.mul_apply, hg₀, TauCeti.IsEhresmannConnection.coe_parallelTransportInDiffeomorph,
    ← h, hD.parallelTransportIn_def, Diffeomorph.coe_toHomeomorph_symm,
    hD.flowLiftDiffeomorph_symm_apply, e.proj_symm_apply' hx, Flow.toHomeomorph_apply, hγ0]

/-- **The band step.** Let `p : M → B` have a smooth atlas `A` with compact fibre `Z` and a
structure group `K` that is open for the weak Whitney topology, over a compact base `B`. Let
`f : B → ℝ` be smooth and `D i` open sets with `c i < f` on `D i` and `f ≤ c i` on the frontier of
`D i`, and suppose that `f` has no critical point in `f⁻¹[a, b] \ ⋃ i, D i`, for `a ≤ b`. Then
a trivialization of `p` over a set containing `{f ≤ a} \ ⋃ i, D i`, smooth with a smooth
inverse and with coordinate changes with the charts of `A` in `K`, gives one with the same
properties over a set containing `{f ≤ b} \ ⋃ i, D i`. -/
theorem exists_trivialization_sublevel_diff [CompactSpace B] (hA : A.IsContMDiff ∞ J IZ I)
    (hAK : A.HasStructureGroup K) (hK : IsOpen (K : Set (Z ≃ₘ⟮IZ, IZ⟯ Z))) {f : B → ℝ}
    (hf : ContMDiff J 𝓘(ℝ) ∞ f) {ι : Type*} {D : ι → Set B} {c : ι → ℝ}
    (hD : ∀ i, IsOpen (D i)) (hDc : ∀ i, ∀ y ∈ D i, c i < f y)
    (hDfr : ∀ i, ∀ z ∈ frontier (D i), f z ≤ c i) {a b : ℝ} (hab : a ≤ b)
    (hreg : ∀ x ∉ ⋃ i, D i, a ≤ f x → f x ≤ b → mfderiv J 𝓘(ℝ) f x ≠ 0)
    (e : Trivialization Z p) (hae : f ⁻¹' Iic a \ ⋃ i, D i ⊆ e.baseSet)
    (he : ContMDiffOn I (J.prod IZ) ∞ e e.source)
    (he_symm : ContMDiffOn (J.prod IZ) I ∞ e.toOpenPartialHomeomorph.symm e.target)
    (heK : ∀ b, ∀ x ∈ e.baseSet, x ∈ (A.trivAt b).baseSet →
      ∃ g ∈ K, ⇑g = e.coordChange (A.trivAt b) x) :
    ∃ e' : Trivialization Z p, f ⁻¹' Iic b \ ⋃ i, D i ⊆ e'.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      ∀ b, ∀ x ∈ e'.baseSet, x ∈ (A.trivAt b).baseSet →
        ∃ g ∈ K, ⇑g = e'.coordChange (A.trivAt b) x := by
  have hfp : IsProperMap p :=
    TauCeti.isProperMap_of_forall_exists_trivialization fun b ↦ ⟨A.trivAt b, A.mem_baseSet_trivAt b⟩
  have : CompactSpace M := ⟨by simpa using hfp.isCompact_preimage (isCompact_univ (X := B))⟩
  have hW (y : B) (hy : y ∈ ⋃ i, D i) :
      ∃ D' ⊆ ⋃ i, D i, y ∈ D' ∧ ∀ z ∈ frontier D', f z < f y := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨D i, subset_iUnion D i, hi, fun z hz ↦ (hDfr i z hz).trans_lt (hDc i y hi)⟩
  have hcompact : IsCompact (f ⁻¹' Icc a b \ ⋃ i, D i) :=
    ((isClosed_Icc.preimage hf.continuous).sdiff (isOpen_iUnion hD)).isCompact
  obtain ⟨φ, hφ, -, -, hmaps⟩ := exists_flow_mapsTo_sublevel_diff hf hab hW hcompact hreg
  obtain ⟨e', he'base, he', he'_symm, he'K⟩ :=
    exists_trivialization_flow_preimage hA hAK hK φ hφ (b - a) e he he_symm heK
  exact ⟨e', fun x hx ↦ he'base ▸ hae (hmaps hx), he', he'_symm, he'K⟩

end SymplecticGeometry

end
