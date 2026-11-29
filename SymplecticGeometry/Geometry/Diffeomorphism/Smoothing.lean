/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Topology
public import SymplecticGeometry.Geometry.Diffeomorphism.Sphere.ComplexStructure
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Comp
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.WithSeminorms
import TauCeti.Geometry.Manifold.Diffeomorph.Family
import TauCeti.Geometry.Manifold.SmoothEmbedding.Euclidean
import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.Homotopy.Homotopic.PathComponent
import TauCeti.Topology.PathComponent
import SymplecticGeometry.Geometry.Diffeomorphism.Orientation
import SymplecticGeometry.Geometry.Diffeomorphism.Topology
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Chart.CodRestrict
import SymplecticGeometry.Geometry.Manifold.ContMDiffMap.Chart.FamilySmoothing
import SymplecticGeometry.Topology.Connected.PathConnected

/-!
# Smoothing families of diffeomorphisms

This file is about continuous families of diffeomorphisms of a compact manifold, for the weak
Whitney topology `Diffeomorph.weakWhitneyTopology` of Tau Ceti.

## Smoothing a family of diffeomorphisms

`ContinuousMap.exists_contMDiff_uncurry_homotopyRel_diff`: let `F` be a compact Hausdorff
manifold with a boundaryless finite-dimensional model and `K` a σ-compact Hausdorff manifold
with corners. A continuous family `γ : C(K, TauCeti.Diff IF F ∞)` whose uncurried map `K × F → F` is
smooth near a closed set `C ⊆ K` is homotopic relative to `C`, through diffeomorphisms, to a
family whose uncurried map is smooth.

`ContinuousMap.exists_contMDiff_uncurry_mem_eqOn` reads off what this gives when `K` has no
boundary and `γ` lies in a clopen set `S` of diffeomorphisms: a smooth family in `S` that agrees
with `γ` on `C` and whose inverses are smooth too (Tau Ceti's `Diffeomorph.contMDiff_symm_family`).

The proof embeds `F` by `e` in a Euclidean space `V` (Tau Ceti's
`TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact`) and takes a smooth retraction
`r` of an open neighbourhood `W` of the image onto `F` (Tau Ceti's
`TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction`). The maps `F → V` with values in `W`
form an open set, since `F` is compact (Tau Ceti's `TauCeti.isOpen_forall_prodMk_mem`), and on it
`h ↦ r ∘ h` is continuous for the weak Whitney topologies
(`ContMDiffMap.continuous_codRestrict_manifoldWeakWhitney` and Tau Ceti's
`ContMDiffMap.continuous_postcomp_manifoldWeakWhitney`). The maps `h` for which `r ∘ h` is a
diffeomorphism are therefore open (`Diffeomorph.isOpen_range_toContMDiffMap`). The family
`k ↦ e ∘ γ k` lies in that open set, and the parameter smoothing
`ContinuousMap.exists_contMDiff_uncurry_approx_manifoldWeakWhitney` gives a jointly smooth
family `g`, equal to `e ∘ γ` near `C`, such that every segment from `e ∘ γ k` to `g k` stays in
it. The homotopy is `(t, k) ↦ r ∘ (e ∘ γ k + t • (g k - e ∘ γ k))`, read as a family of
diffeomorphisms through the embedding `Diffeomorph.isEmbedding_toContMDiffMap`; its end
`r ∘ g` is jointly smooth, and is bundled by `Diffeomorph.ofSmoothFamily`.

This adapts the proof of Tau Ceti's `TauCeti.SmoothEmbedding.exists_contMDiff_homotopyRel`
from maps into an embedded manifold to families of diffeomorphisms: the straight-line homotopy
is taken in the space of maps `F → V` with its weak Whitney topology, rather than in `V`, so
that each stage stays a diffeomorphism.

## Orientation-preserving diffeomorphisms of the sphere

`SymplecticGeometry.isClopen_diffPlus`: `Diff⁺(S²)`, `SymplecticGeometry.diffPlus`, is open and
closed in the diffeomorphisms of the Riemann sphere. It is the case of the sphere of
`Diffeomorph.isClopen_orientationPreservingSubgroup`.

A clopen set contains the path component of each of its points (Tau Ceti's
`IsClopen.pathComponent_subset`), so a homotopy of maps into the diffeomorphisms that starts in
`diffPlus` stays in `diffPlus` (Tau Ceti's `ContinuousMap.Homotopy.apply_mem`) and is a
homotopy of maps into `diffPlus` (`ContinuousMap.Homotopy.codRestrict`).

## Extending a smooth family across a band

`Diffeomorph.exists_contMDiff_uncurry_eventuallyEq_nhdsSet_ends`: let `S` be a path-connected
clopen set of diffeomorphisms of `F`, such as `diffPlus`, and `g` a family over the plane that lies
in `S` and is jointly smooth near the two ends `{±1} × [-1, 1]` of the square. Then `g` agrees near
the ends with a family in `S` over the whole plane whose uncurried map and that of its inverses
are smooth. A family that is jointly smooth on an open set is continuous there
(`ContMDiffOn.continuousOn_diffeomorphWeakWhitney`), so
`IsPathConnected.exists_continuous_eventuallyEq_nhdsSet_ends` extends it continuously, and
`ContinuousMap.exists_contMDiff_uncurry_homotopyRel_diff` smooths the extension relative to a
closed neighbourhood of the ends. The smoothing homotopy starts in `S` and `S` is clopen, so it
ends in `S`. The inverses are smooth by Tau Ceti's `Diffeomorph.contMDiff_symm_family`. This is
the step of attaching a handle of index one in Milnor's handle induction.

## References

* [M. W. Hirsch, *Differential Topology*][Hirsch1976], Graduate Texts in Mathematics 33,
  Springer, 1976, Chapter 2, §1 (the weak topology).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., GTM 218, Springer, 2013,
  Theorem 6.26 (Whitney approximation, whose proof is adapted here).
* J. Milnor, *Morse theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3 (attaching a handle).
-/

public section

open Set Topology TopologicalSpace
open scoped Manifold ContDiff TauCeti.ComplexManifold TauCeti.DiffeomorphWeakWhitney
  TauCeti.ManifoldWeakWhitney

namespace SymplecticGeometry

/-- `Diff⁺(S²)` is open and closed in the smooth diffeomorphisms of the Riemann sphere, for the
weak Whitney topology. -/
theorem isClopen_diffPlus :
    IsClopen (diffPlus : Set (TauCeti.Diff 𝓘(ℝ, ℂ) (OnePoint ℂ) ∞)) := by
  rw [diffPlus_def]
  exact Diffeomorph.isClopen_orientationPreservingSubgroup _ _

end SymplecticGeometry

namespace ContinuousMap

variable {EK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  {HK : Type*} [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  {K : Type*} [TopologicalSpace K] [ChartedSpace HK K] [IsManifold IK ∞ K] [T2Space K]
  [SigmaCompactSpace K]
  {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F]

/-- **Smoothing a continuous family of diffeomorphisms.** Let `F` be a compact Hausdorff manifold
with a boundaryless finite-dimensional model, `K` a σ-compact Hausdorff manifold with corners over
a finite-dimensional model, and `γ : C(K, TauCeti.Diff IF F ∞)` continuous for the weak Whitney
topology, whose uncurried map `K × F → F` is smooth on `U ×ˢ univ` for a neighbourhood `U` of a
closed set `C`. Then `γ` is homotopic relative to `C` to a family `γ'` of diffeomorphisms whose
uncurried map is smooth. -/
theorem exists_contMDiff_uncurry_homotopyRel_diff (γ : C(K, TauCeti.Diff IF F ∞)) {C U : Set K}
    (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C)
    (hγU : ContMDiffOn (IK.prod IF) IF ∞ (fun p : K × F ↦ γ p.1 p.2) (U ×ˢ univ)) :
    ∃ γ' : C(K, TauCeti.Diff IF F ∞),
      ContMDiff (IK.prod IF) IF ∞ (fun p : K × F ↦ γ' p.1 p.2) ∧ Nonempty (γ.HomotopyRel γ' C) := by
  rcases isEmpty_or_nonempty F with hF | hF
  · exact ⟨γ, fun p ↦ isEmptyElim p.2, ⟨.refl γ C⟩⟩
  -- A smooth embedding `e` of `F` in a Euclidean space, and a retraction `r` onto its image,
  -- smooth on an open neighbourhood `W` of the image.
  obtain ⟨d, ⟨e⟩⟩ := TauCeti.SmoothEmbedding.exists_nonempty_euclidean_of_compact (I := IF)
    (M := F)
  set V := EuclideanSpace ℝ (Fin d)
  obtain ⟨W, hW, heW, -, r, hr, hre⟩ := e.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let Wo : Opens V := ⟨W, hW⟩
  let rW : C^∞⟮𝓘(ℝ, V), Wo; IF, F⟯ := ⟨fun w ↦ r w, fun w ↦
    contMDiffAt_subtype_iff.2 ((hr w w.property).contMDiffAt (hW.mem_nhds w.property))⟩
  -- `Φ` retracts the maps `F → V` with values in `W` to maps `F → F`.
  let S : Set C^∞⟮IF, F; 𝓘(ℝ, V), V⟯ := {h | ∀ x, h x ∈ W}
  have hSo : IsOpen S := by
    exact TauCeti.isOpen_forall_prodMk_mem (ι := id) continuous_id (hW.preimage continuous_eval)
  let Φ : S → C^∞⟮IF, F; IF, F⟯ := fun h ↦ rW.comp (h.val.codRestrict Wo h.property)
  have hΦ : Continuous Φ := (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney rW).comp
    (ContMDiffMap.continuous_codRestrict_manifoldWeakWhitney Wo)
  have hΦ_apply (h : S) (x : F) : Φ h x = r (h.val x) :=
    congrArg r (ContMDiffMap.coe_codRestrict_apply h.val Wo h.property x)
  let R := range (Diffeomorph.toContMDiffMap : TauCeti.Diff IF F ∞ → C^∞⟮IF, F; IF, F⟯)
  have hemb := Diffeomorph.isEmbedding_toContMDiffMap (I := IF) (J := IF) (M := F) (N := F)
    (n := ∞)
  -- The open set of pairs `(k, h)` with `h` in `S` and `Φ h` a diffeomorphism.
  let O : Set (K × C^∞⟮IF, F; 𝓘(ℝ, V), V⟯) := {p | ∃ hS : p.2 ∈ S, Φ ⟨p.2, hS⟩ ∈ R}
  have hO : IsOpen O := by
    have : O = univ ×ˢ (Subtype.val '' (Φ ⁻¹' R)) := by
      ext ⟨k, h⟩
      simp only [O, mem_ofPred_eq, mem_prod, mem_univ, true_and, mem_image, mem_preimage,
        Subtype.exists, exists_and_right, exists_eq_right]
    rw [this]
    exact isOpen_univ.prod (hSo.isOpenMap_subtypeVal _
      ((Diffeomorph.isOpen_range_toContMDiffMap (by simp)).preimage hΦ))
  -- The family `e ∘ γ k` of maps into `V`.
  let eC : C^∞⟮IF, F; 𝓘(ℝ, V), V⟯ := e.toContMDiffMap
  let f : C(K, C^∞⟮IF, F; 𝓘(ℝ, V), V⟯) := ⟨fun k ↦ eC.comp (γ k).toContMDiffMap,
    (ContMDiffMap.continuous_postcomp_manifoldWeakWhitney eC).comp
      (Diffeomorph.continuous_toContMDiffMap.comp γ.continuous)⟩
  have hf_apply (k : K) (x : F) : f k x = e (γ k x) := by
    simp [f, eC, ContMDiffMap.comp_apply]
  have hfS (k : K) : f k ∈ S := fun x ↦ heW (mem_range_self _)
  have hΦf (k : K) : Φ ⟨f k, hfS k⟩ = (γ k).toContMDiffMap := by
    ext x
    rw [hΦ_apply, hf_apply, hre, Diffeomorph.coe_toContMDiffMap]
  have hfO (k : K) : (k, f k) ∈ O := ⟨hfS k, by rw [hΦf]; exact mem_range_self _⟩
  obtain ⟨g, hg, hgC, hgO⟩ := f.exists_contMDiff_uncurry_approx_manifoldWeakWhitney hC hU
    (e.contMDiff.comp_contMDiffOn hγU) hO hfO
  -- The straight-line homotopy from `f` to `g`, retracted to `F`.
  have := ContMDiffMap.isTopologicalAddGroup_manifoldWeakWhitney (𝕜 := ℝ) (I := IF) (M := F)
    (F := V) (n := ∞)
  have := ContMDiffMap.polynormableSpace_manifoldWeakWhitney (𝕜 := ℝ) (I := IF) (M := F)
    (F := V) (n := ∞)
  let seg : unitInterval × K → C^∞⟮IF, F; 𝓘(ℝ, V), V⟯ :=
    fun p ↦ f p.2 + (p.1 : ℝ) • (g p.2 - f p.2)
  have hseg : Continuous seg := by fun_prop
  have hsegO (p : unitInterval × K) : (p.2, seg p) ∈ O := hgO p.2 p.1 p.1.property
  let H : unitInterval × K → TauCeti.Diff IF F ∞ :=
    fun p ↦ hemb.toHomeomorph.symm ⟨Φ ⟨seg p, (hsegO p).1⟩, (hsegO p).2⟩
  have hH : Continuous H := hemb.toHomeomorph.symm.continuous.comp
    ((hΦ.comp (hseg.subtype_mk _)).subtype_mk _)
  have hH_apply (p : unitInterval × K) (x : F) : H p x = r (seg p x) := by
    rw [← Diffeomorph.coe_toContMDiffMap, ← hΦ_apply ⟨seg p, (hsegO p).1⟩]
    exact congrArg (fun φ : C^∞⟮IF, F; IF, F⟯ ↦ φ x)
      (congrArg Subtype.val (hemb.toHomeomorph.apply_symm_apply _))
  have hH_eq {p : unitInterval × K} (hp : seg p = f p.2) : H p = γ p.2 := by
    ext x
    rw [hH_apply, hp, hf_apply, hre]
  -- The end of the homotopy is the smooth family `r ∘ g`.
  have hsmooth : ContMDiff (IK.prod IF) IF ∞ (fun q : K × F ↦ H (1, q.1) q.2) := by
    have hgW (q : K × F) : g q.1 q.2 ∈ W := by simpa [seg] using (hsegO (1, q.1)).1 q.2
    refine (hr.comp_contMDiff hg hgW).congr fun q ↦ ?_
    simp [hH_apply, seg]
  let γ' := Diffeomorph.ofSmoothFamily (fun k ↦ H (1, k)) hsmooth
  refine ⟨γ', by simpa only [γ', Diffeomorph.ofSmoothFamily_apply] using hsmooth, ⟨{
    toFun := H
    continuous_toFun := hH
    map_zero_left := fun k ↦ hH_eq (by simp [seg])
    map_one_left := fun k ↦ by simp only [γ', Diffeomorph.ofSmoothFamily_apply]
    prop' := fun _ k hk ↦ hH_eq (by simp [seg, hgC.self_of_nhdsSet k hk]) }⟩⟩

/-- **Smoothing a family of diffeomorphisms inside a clopen set.** Let `F` be a compact Hausdorff
manifold with a boundaryless finite-dimensional model, `K` a σ-compact Hausdorff manifold without
boundary over a finite-dimensional model, and `S` a clopen set of diffeomorphisms of `F`. Let
`γ : C(K, TauCeti.Diff IF F ∞)` take values in `S`, with uncurried map `K × F → F` smooth on
`U ×ˢ univ` for a neighbourhood `U` of a closed set `C`. Then some continuous family `γ'` with
values in `S` agrees with `γ` on `C`, and the uncurried maps `(k, x) ↦ γ' k x` and
`(k, x) ↦ (γ' k).symm x` are smooth. -/
theorem exists_contMDiff_uncurry_mem_eqOn [BoundarylessManifold IK K]
    (γ : C(K, TauCeti.Diff IF F ∞)) {S : Set (TauCeti.Diff IF F ∞)} (hS : IsClopen S)
    (hγS : ∀ k, γ k ∈ S) {C U : Set K} (hC : IsClosed C) (hU : U ∈ 𝓝ˢ C)
    (hγU : ContMDiffOn (IK.prod IF) IF ∞ (fun p : K × F ↦ γ p.1 p.2) (U ×ˢ univ)) :
    ∃ γ' : C(K, TauCeti.Diff IF F ∞),
      ContMDiff (IK.prod IF) IF ∞ (fun p : K × F ↦ γ' p.1 p.2) ∧
      ContMDiff (IK.prod IF) IF ∞ (fun p : K × F ↦ (γ' p.1).symm p.2) ∧
      (∀ k, γ' k ∈ S) ∧ EqOn γ' γ C := by
  obtain ⟨γ', hγ', ⟨H⟩⟩ := γ.exists_contMDiff_uncurry_homotopyRel_diff hC hU hγU
  -- `γ' k` is joined to `γ k ∈ S` by a path, and `S` is clopen.
  exact ⟨γ', hγ', Diffeomorph.contMDiff_symm_family hγ' (by simp),
    fun k ↦ by simpa using H.toHomotopy.apply_mem hS.pathComponent_subset (hγS k) 1,
    fun k hk ↦ (H.fst_eq_snd hk).symm⟩

end ContinuousMap

namespace Diffeomorph

variable {EF : Type*} [NormedAddCommGroup EF] [NormedSpace ℝ EF] [FiniteDimensional ℝ EF]
  {HF : Type*} [TopologicalSpace HF] {IF : ModelWithCorners ℝ EF HF} [IF.Boundaryless]
  {F : Type*} [TopologicalSpace F] [ChartedSpace HF F] [IsManifold IF ∞ F] [T2Space F]
  [CompactSpace F]

/-- **Extending a smooth family of diffeomorphisms across a band.** Let `F` be a compact Hausdorff
manifold with a boundaryless finite-dimensional model and `S` a path-connected clopen set of
diffeomorphisms of `F`, such as `diffPlus`. Let `g : ℝ × ℝ → TauCeti.Diff IF F ∞` send an open set
`V` containing the two ends `{±1} × [-1, 1]` of the square `[-1, 1]²` into `S`, with uncurried map
`(x, v) ↦ g x v` smooth on `V × F`. Then some family `g'` of elements of `S`, defined on the whole
plane, has smooth uncurried map, has smooth uncurried inverse `(x, v) ↦ (g' x).symm v`, and agrees
with `g` on a neighbourhood of the two ends. -/
theorem exists_contMDiff_uncurry_eventuallyEq_nhdsSet_ends {S : Set (TauCeti.Diff IF F ∞)}
    (hS : IsClopen S) (hS' : IsPathConnected S) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hends : ({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1 ⊆ V) {g : ℝ × ℝ → TauCeti.Diff IF F ∞}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod IF) IF ∞ (fun q : (ℝ × ℝ) × F ↦ g q.1 q.2) (V ×ˢ univ))
    (hgS : MapsTo g V S) :
    ∃ g' : ℝ × ℝ → TauCeti.Diff IF F ∞,
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod IF) IF ∞ (fun q : (ℝ × ℝ) × F ↦ g' q.1 q.2) ∧
      ContMDiff (𝓘(ℝ, ℝ × ℝ).prod IF) IF ∞ (fun q : (ℝ × ℝ) × F ↦ (g' q.1).symm q.2) ∧
      (∀ x, g' x ∈ S) ∧ g' =ᶠ[𝓝ˢ (({-1, 1} : Set ℝ) ×ˢ Icc (-1 : ℝ) 1)] g := by
  -- A continuous family `γ` in `S`, equal to `g` on an open set `U ⊆ V` around the ends.
  obtain ⟨γ, hγS, hγg⟩ := hS'.exists_continuous_eventuallyEq_nhdsSet_ends hV hends
    (hg.continuousOn_diffeomorphWeakWhitney hV) hgS
  obtain ⟨U, hUo, hQU, hUγ⟩ := mem_nhdsSet_iff_exists.1 (hγg.and (hV.mem_nhdsSet.2 hends))
  -- An open `O` around the ends with closure in `U`; smooth `γ` relative to that closure.
  obtain ⟨O, hOo, hQO, hOU, -⟩ := exists_open_between_and_isCompact_closure
    ((Set.toFinite ({-1, 1} : Set ℝ)).isCompact.prod isCompact_Icc) hUo hQU
  have hsm : ContMDiffOn (𝓘(ℝ, ℝ × ℝ).prod IF) IF ∞ (fun q : (ℝ × ℝ) × F ↦ γ q.1 q.2)
      (U ×ˢ univ) :=
    (hg.mono (prod_mono (fun x hx ↦ (hUγ hx).2) subset_rfl)).congr fun q hq ↦ by
      rw [(hUγ hq.1).1]
  obtain ⟨γ', hγ', ⟨H⟩⟩ := γ.exists_contMDiff_uncurry_homotopyRel_diff isClosed_closure
    (hUo.mem_nhdsSet.2 hOU) hsm
  refine ⟨γ', hγ', contMDiff_symm_family hγ' (by simp), fun x ↦ ?_, ?_⟩
  · -- `γ' x` is joined to `γ x ∈ S` by a path, and `S` is clopen.
    simpa using H.toHomotopy.apply_mem hS.pathComponent_subset (hγS x) 1
  · filter_upwards [hOo.mem_nhdsSet.2 hQO] with x hx
    rw [← H.fst_eq_snd (subset_closure hx), (hUγ (hOU (subset_closure hx))).1]

end Diffeomorph

end
