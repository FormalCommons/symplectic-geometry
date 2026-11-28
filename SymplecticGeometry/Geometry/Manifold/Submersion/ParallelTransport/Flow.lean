/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Submersion.ParallelTransport.StructureGroup
import SymplecticGeometry.Topology.FiberBundle.Trivialization
import SymplecticGeometry.Geometry.Manifold.FiberBundle.MapFiber
import TauCeti.Geometry.Manifold.Submersion.EhresmannConnection.Basic
import TauCeti.Topology.FiberBundle.Proper

/-!
# Moving trivializations along a flow of the base

Let `p : M → B` be a map with a smooth atlas `A` whose fibre `Z` is compact and whose structure
group `K` is open for the weak Whitney topology, and let `φ` be a flow of `B` that is jointly
smooth in the time and the point. This file shows that a trivialization `e` of `p`, smooth with a
smooth inverse and with coordinate changes with the charts of `A` in `K`, gives one with the same
properties whose base set is the preimage of that of `e` under the time-`T` map of `φ`.

The proof takes an Ehresmann connection of `p` (Tau Ceti's
`Manifold.IsSubmersion.exists_isEhresmannConnection`) and lifts the time-`T` map of `φ` to a
diffeomorphism `Φ` of `M` by parallel transport along the trajectories of `φ`
(`TauCeti.IsEhresmannConnection.flowLiftDiffeomorph`). The new trivialization is `e` pulled back
along `Φ` (`Bundle.Trivialization.compHomeomorphOver`). Its coordinate change with a chart of `A`
at `x` is a coordinate change of `e` at `φ T x`, followed by parallel transport read in two charts
(`TauCeti.IsEhresmannConnection.parallelTransportIn_coordChange`), and that transport lies in `K`
by `TauCeti.IsEhresmannConnection.parallelTransportInDiffeomorph_mem`.

## Main results

* `SymplecticGeometry.exists_trivialization_flow_preimage`: a trivialization with base set `U`
  gives one with base set `(φ T)⁻¹' U`, keeping smoothness and the coordinate changes in `K`.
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
    (heK : ∀ y, ∀ x ∈ e.baseSet, x ∈ (A.trivAt y).baseSet →
      ∃ g ∈ K, ⇑g = e.coordChange (A.trivAt y) x) :
    ∃ e' : Trivialization Z p, e'.baseSet = φ T ⁻¹' e.baseSet ∧
      ContMDiffOn I (J.prod IZ) ∞ e' e'.source ∧
      ContMDiffOn (J.prod IZ) I ∞ e'.toOpenPartialHomeomorph.symm e'.target ∧
      ∀ y, ∀ x ∈ e'.baseSet, x ∈ (A.trivAt y).baseSet →
        ∃ g ∈ K, ⇑g = e'.coordChange (A.trivAt y) x := by
  have hfp : IsProperMap p :=
    TauCeti.isProperMap_of_forall_exists_trivialization fun y ↦ ⟨A.trivAt y, A.mem_baseSet_trivAt y⟩
  obtain ⟨D, hD⟩ := (hA.isSubmersion (by exact_mod_cast le_top)).exists_isEhresmannConnection
    (m := ⊤) (by exact_mod_cast le_rfl)
  have hn : (1 : ℕ∞) ≤ ⊤ := le_top
  have hp : ContMDiff I J ((⊤ : ℕ∞) + 1) p := by simpa using hA.contMDiff_proj
  have hφ' : ContMDiff (𝓘(ℝ, ℝ).prod J) J ((⊤ : ℕ∞) + 1) (fun p : ℝ × B ↦ φ p.1 p.2) := by
    simpa using hφ
  let Φ := hD.flowLiftDiffeomorph φ T hn hp hfp hφ'
  have hΦ (q : M) : p (Φ q) = φ.toHomeomorph T (p q) := hD.apply_flowLiftDiffeomorph _ _ _ _ _ _ q
  let e' := e.compHomeomorphOver Φ.toHomeomorph (φ.toHomeomorph T) hΦ
  have hψ_symm : ContMDiff J J ∞ (φ.toHomeomorph T).symm := by
    convert hφ.comp ((contMDiff_const (c := -T)).prodMk contMDiff_id) using 1
    ext x
    exact φ.toHomeomorph_symm_apply T x
  have hψ : ContMDiff J J ∞ (φ.toHomeomorph T) := by
    convert hφ.comp ((contMDiff_const (c := T)).prodMk contMDiff_id) using 1
    ext x
    exact φ.toHomeomorph_apply T x
  refine ⟨e', e.compHomeomorphOver_baseSet _ _ hΦ,
    e.contMDiffOn_compHomeomorphOver hΦ he Φ.contMDiff hψ_symm,
    e.contMDiffOn_compHomeomorphOver_symm hΦ he_symm Φ.symm.contMDiff hψ, fun y x hx hxy ↦ ?_⟩
  rw [e.compHomeomorphOver_baseSet _ _ hΦ] at hx
  -- The trajectory through `φ T x`, which reaches `x` at time `-T`.
  set γ : ℝ → B := fun u ↦ φ u (φ T x)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) J ((⊤ : ℕ∞) + 1) γ :=
    hφ'.comp (contMDiff_id.prodMk contMDiff_const)
  have hγ0 : γ 0 = φ T x := φ.map_zero_apply _
  have hγT : γ (-T) = x := by simp [γ, ← Flow.map_add]
  have hx' : γ 0 ∈ e.baseSet := hγ0 ▸ hx
  have h0 : γ 0 ∈ (A.trivAt (γ 0)).baseSet := A.mem_baseSet_trivAt _
  have hxy' : γ (-T) ∈ (A.trivAt y).baseSet := hγT ▸ hxy
  obtain ⟨g₀, hg₀K, hg₀⟩ := heK (γ 0) (γ 0) hx' h0
  refine ⟨hD.parallelTransportInDiffeomorph (A.trivAt (γ 0)) (A.trivAt y) γ 0 (-T) hn hp hfp hγ
      (hA.contMDiffOn_trivAt _) (hA.contMDiffOn_trivAt_symm _) (hA.contMDiffOn_trivAt y)
      (hA.contMDiffOn_trivAt_symm y) h0 hxy' * g₀,
    mul_mem (hD.parallelTransportInDiffeomorph_mem hA hn hp hfp hγ hAK hK h0 hxy') hg₀K, ?_⟩
  ext v
  have h := hD.parallelTransportIn_coordChange hn hp hfp hγ (e₂' := A.trivAt y) h0 hx' hxy' v
  rw [(A.trivAt y).coordChange_same_apply hxy'] at h
  rw [show e'.coordChange (A.trivAt y) x v = _ from
      e.coordChange_compHomeomorphOver_left Φ.toHomeomorph _ hΦ _ _ _,
    Diffeomorph.mul_apply, hg₀, TauCeti.IsEhresmannConnection.coe_parallelTransportInDiffeomorph,
    ← h, hD.parallelTransportIn_def, Diffeomorph.coe_toHomeomorph_symm,
    hD.flowLiftDiffeomorph_symm_apply, e.proj_symm_apply' hx, Flow.toHomeomorph_apply, hγ0]

end SymplecticGeometry

end
