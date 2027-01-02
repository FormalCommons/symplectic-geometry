/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import TauCeti.Geometry.Manifold.RegularValue
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Extension
import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.SmoothEmbedding

/-!
# Functions smooth or differentiable near a set

A function is smooth near a set `V` of a manifold `M` when it is smooth on some open set
containing `V`. For a domain of a boundaryless manifold, a closed set `V : Set M` (see
`SymplecticGeometry.Geometry.Manifold.Domain.Basic`), a smooth function on `V` is the germ
along `V` of such a function. This file defines

* `SymplecticGeometry.ContMDiffNear I I' n f V`: `f` is `C^n` on some open set containing `V`;
* `SymplecticGeometry.MDifferentiableNear I I' f V`: `f` is differentiable on some open set
  containing `V`. Over `ℂ`, this is what a holomorphic function on `V` is.

Both come with the same API: the unfolding and the form through `𝓝ˢ V`, restriction to a smaller
set, the value at each point of `V` (`ContMDiffNear.contMDiffAt`,
`MDifferentiableNear.mdifferentiableAt`), `congr` along functions equal near `V`, sums,
products, scalar multiples and composition with a map that is smooth on the target.

## Main results

* `SymplecticGeometry.ContMDiffNear.exists_contMDiff_eventuallyEq`: on a `σ`-compact Hausdorff
  real manifold, a function `C^n` near a closed set agrees near it with a `C^n` function on the
  whole manifold. This is Tau Ceti's `IsClosed.exists_contMDiffMap_eqOn`, applied to the closure of
  a smaller neighbourhood.
* `Manifold.IsSmoothEmbedding.exists_contMDiffNear_comp_eq_iff`: let `e : W → M` be a smooth
  embedding of a manifold with boundary onto a regular sublevel `{ρ ≤ 0}`. A function on `W` is
  `C^k` exactly when it is `f ∘ e` for some `f` that is `C^k` near the sublevel. So functions
  smooth near a regular sublevel are the smooth functions of the manifold with boundary that it
  is. The proof transports the function to the sublevel by Tau Ceti's
  `Manifold.IsSmoothEmbedding.scalarRegularSublevelDiffeomorph` and extends it by Tau Ceti's
  `TauCeti.exists_contMDiff_extension_scalarRegularSublevel`.

## References

* [J. M. Lee, *Introduction to Smooth Manifolds*][Lee2013], 2nd ed., Springer GTM 218 (2013),
  Proposition 5.47 and Lemma 2.26.
-/

public section

open Filter Function Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace SymplecticGeometry

section Defs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  (I : ModelWithCorners 𝕜 E H) [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  (I' : ModelWithCorners 𝕜 E' H') [TopologicalSpace M'] [ChartedSpace H' M']

/-- `f` is `C^n` near `V`: on some open set containing `V`. -/
def ContMDiffNear (n : ℕ∞ω) (f : M → M') (V : Set M) : Prop :=
  ∃ U, IsOpen U ∧ V ⊆ U ∧ ContMDiffOn I I' n f U

/-- `f` is differentiable near `V`: on some open set containing `V`. Over `ℂ`, a function
holomorphic on `V` is one that is differentiable near `V`. -/
def MDifferentiableNear (f : M → M') (V : Set M) : Prop :=
  ∃ U, IsOpen U ∧ V ⊆ U ∧ MDifferentiableOn I I' f U

end Defs

section ContMDiffNear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  {m n : ℕ∞ω} {f g : M → M'} {V W : Set M} {x : M}

/-- Unfolds `SymplecticGeometry.ContMDiffNear`. -/
theorem contMDiffNear_iff :
    ContMDiffNear I I' n f V ↔ ∃ U, IsOpen U ∧ V ⊆ U ∧ ContMDiffOn I I' n f U :=
  Iff.rfl

/-- A function is `C^n` near `V` exactly when it is `C^n` on a neighbourhood of `V`. -/
theorem contMDiffNear_iff_nhdsSet :
    ContMDiffNear I I' n f V ↔ ∃ U ∈ 𝓝ˢ V, ContMDiffOn I I' n f U :=
  contMDiffNear_iff.trans <| (exists_congr fun _ ↦ and_assoc.symm).trans
    ((hasBasis_nhdsSet V).exists_iff fun _ _ hst hf ↦ hf.mono hst).symm

/-- A function `C^n` near `V` is `C^n` near any smaller set. -/
theorem ContMDiffNear.mono (hf : ContMDiffNear I I' n f V) (hWV : W ⊆ V) :
    ContMDiffNear I I' n f W :=
  let ⟨U, hU, hVU, hf⟩ := hf
  ⟨U, hU, hWV.trans hVU, hf⟩

/-- A function `C^n` near `V` is `C^m` near `V` for `m ≤ n`. -/
theorem ContMDiffNear.of_le (hf : ContMDiffNear I I' n f V) (hmn : m ≤ n) :
    ContMDiffNear I I' m f V :=
  let ⟨U, hU, hVU, hf⟩ := hf
  ⟨U, hU, hVU, hf.of_le hmn⟩

/-- A function `C^n` near `V` is `C^n` on `V`. -/
theorem ContMDiffNear.contMDiffOn (hf : ContMDiffNear I I' n f V) : ContMDiffOn I I' n f V :=
  let ⟨_, _, hVU, hf⟩ := hf
  hf.mono hVU

/-- A function `C^n` near `V` is `C^n` at each point of `V`. -/
theorem ContMDiffNear.contMDiffAt (hf : ContMDiffNear I I' n f V) (hx : x ∈ V) :
    ContMDiffAt I I' n f x :=
  let ⟨_, hU, hVU, hf⟩ := hf
  hf.contMDiffAt (hU.mem_nhds (hVU hx))

/-- A function `C^n` near `V` is differentiable near `V` when `n ≠ 0`. -/
theorem ContMDiffNear.mdifferentiableNear (hf : ContMDiffNear I I' n f V) (hn : n ≠ 0) :
    MDifferentiableNear I I' f V :=
  let ⟨U, hU, hVU, hf⟩ := hf
  ⟨U, hU, hVU, hf.mdifferentiableOn hn⟩

/-- A `C^n` function is `C^n` near every set. -/
theorem _root_.ContMDiff.contMDiffNear (hf : ContMDiff I I' n f) : ContMDiffNear I I' n f V :=
  ⟨univ, isOpen_univ, subset_univ V, hf.contMDiffOn⟩

/-- A function equal near `V` to a function `C^n` near `V` is `C^n` near `V`. -/
theorem ContMDiffNear.congr (hf : ContMDiffNear I I' n f V) (hfg : f =ᶠ[𝓝ˢ V] g) :
    ContMDiffNear I I' n g V := by
  obtain ⟨U, hU, hf⟩ := contMDiffNear_iff_nhdsSet.1 hf
  exact contMDiffNear_iff_nhdsSet.2
    ⟨U ∩ {x | f x = g x}, inter_mem hU hfg, hf.congr_mono (fun x hx ↦ hx.2.symm)
      inter_subset_left⟩

/-- The sum of two functions `C^n` near `V` is `C^n` near `V`. -/
theorem ContMDiffNear.add {f g : M → F} (hf : ContMDiffNear I 𝓘(𝕜, F) n f V)
    (hg : ContMDiffNear I 𝓘(𝕜, F) n g V) : ContMDiffNear I 𝓘(𝕜, F) n (f + g) V :=
  let ⟨U, hU, hVU, hf⟩ := hf
  let ⟨U', hU', hVU', hg⟩ := hg
  ⟨U ∩ U', hU.inter hU', subset_inter hVU hVU',
    (hf.mono inter_subset_left).add (hg.mono inter_subset_right)⟩

/-- The product of two functions `C^n` near `V` with values in a normed algebra is `C^n` near
`V`. -/
theorem ContMDiffNear.mul {f g : M → R} (hf : ContMDiffNear I 𝓘(𝕜, R) n f V)
    (hg : ContMDiffNear I 𝓘(𝕜, R) n g V) : ContMDiffNear I 𝓘(𝕜, R) n (f * g) V :=
  let ⟨U, hU, hVU, hf⟩ := hf
  let ⟨U', hU', hVU', hg⟩ := hg
  ⟨U ∩ U', hU.inter hU', subset_inter hVU hVU', contDiff_mul.contMDiff.comp_contMDiffOn
    ((hf.mono inter_subset_left).prodMk_space (hg.mono inter_subset_right))⟩

/-- The scalar multiple of a function `C^n` near `V` by a scalar function `C^n` near `V` is
`C^n` near `V`. -/
theorem ContMDiffNear.smul {c : M → 𝕜} {f : M → F} (hc : ContMDiffNear I 𝓘(𝕜) n c V)
    (hf : ContMDiffNear I 𝓘(𝕜, F) n f V) : ContMDiffNear I 𝓘(𝕜, F) n (c • f) V :=
  let ⟨U, hU, hVU, hc⟩ := hc
  let ⟨U', hU', hVU', hf⟩ := hf
  ⟨U ∩ U', hU.inter hU', subset_inter hVU hVU',
    (hc.mono inter_subset_left).smul (hf.mono inter_subset_right)⟩

/-- A `C^n` map composed with a function `C^n` near `V` is `C^n` near `V`. -/
theorem _root_.ContMDiff.comp_contMDiffNear {g : M' → M''} (hg : ContMDiff I' I'' n g)
    (hf : ContMDiffNear I I' n f V) : ContMDiffNear I I'' n (g ∘ f) V :=
  let ⟨U, hU, hVU, hf⟩ := hf
  ⟨U, hU, hVU, hg.comp_contMDiffOn hf⟩

end ContMDiffNear

section MDifferentiableNear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E H M : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} [TopologicalSpace M] [ChartedSpace H M]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {E'' H'' M'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] [TopologicalSpace H'']
  {I'' : ModelWithCorners 𝕜 E'' H''} [TopologicalSpace M''] [ChartedSpace H'' M'']
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {R : Type*} [NormedRing R] [NormedAlgebra 𝕜 R]
  {f g : M → M'} {V W : Set M} {x : M}

/-- Unfolds `SymplecticGeometry.MDifferentiableNear`. -/
theorem mdifferentiableNear_iff :
    MDifferentiableNear I I' f V ↔ ∃ U, IsOpen U ∧ V ⊆ U ∧ MDifferentiableOn I I' f U :=
  Iff.rfl

/-- A function is differentiable near `V` exactly when it is differentiable on a neighbourhood
of `V`. -/
theorem mdifferentiableNear_iff_nhdsSet :
    MDifferentiableNear I I' f V ↔ ∃ U ∈ 𝓝ˢ V, MDifferentiableOn I I' f U :=
  mdifferentiableNear_iff.trans <| (exists_congr fun _ ↦ and_assoc.symm).trans
    ((hasBasis_nhdsSet V).exists_iff fun _ _ hst hf ↦ hf.mono hst).symm

/-- A function differentiable near `V` is differentiable near any smaller set. -/
theorem MDifferentiableNear.mono (hf : MDifferentiableNear I I' f V) (hWV : W ⊆ V) :
    MDifferentiableNear I I' f W :=
  let ⟨U, hU, hVU, hf⟩ := hf
  ⟨U, hU, hWV.trans hVU, hf⟩

/-- A function differentiable near `V` is differentiable on `V`. -/
theorem MDifferentiableNear.mdifferentiableOn (hf : MDifferentiableNear I I' f V) :
    MDifferentiableOn I I' f V :=
  let ⟨_, _, hVU, hf⟩ := hf
  hf.mono hVU

/-- A function differentiable near `V` is differentiable at each point of `V`. -/
theorem MDifferentiableNear.mdifferentiableAt (hf : MDifferentiableNear I I' f V) (hx : x ∈ V) :
    MDifferentiableAt I I' f x :=
  let ⟨_, hU, hVU, hf⟩ := hf
  hf.mdifferentiableAt (hU.mem_nhds (hVU hx))

/-- A differentiable function is differentiable near every set. -/
theorem _root_.MDifferentiable.mdifferentiableNear (hf : MDifferentiable I I' f) :
    MDifferentiableNear I I' f V :=
  ⟨univ, isOpen_univ, subset_univ V, hf.mdifferentiableOn⟩

/-- A function equal near `V` to a function differentiable near `V` is differentiable near
`V`. -/
theorem MDifferentiableNear.congr (hf : MDifferentiableNear I I' f V) (hfg : f =ᶠ[𝓝ˢ V] g) :
    MDifferentiableNear I I' g V := by
  obtain ⟨U, hU, hf⟩ := mdifferentiableNear_iff_nhdsSet.1 hf
  exact mdifferentiableNear_iff_nhdsSet.2
    ⟨U ∩ {x | f x = g x}, inter_mem hU hfg, hf.congr_mono (fun x hx ↦ hx.2.symm)
      inter_subset_left⟩

/-- The sum of two functions differentiable near `V` is differentiable near `V`. -/
theorem MDifferentiableNear.add {f g : M → F} (hf : MDifferentiableNear I 𝓘(𝕜, F) f V)
    (hg : MDifferentiableNear I 𝓘(𝕜, F) g V) : MDifferentiableNear I 𝓘(𝕜, F) (f + g) V :=
  let ⟨U, hU, hVU, hf⟩ := hf
  let ⟨U', hU', hVU', hg⟩ := hg
  ⟨U ∩ U', hU.inter hU', subset_inter hVU hVU',
    (hf.mono inter_subset_left).add (hg.mono inter_subset_right)⟩

/-- The product of two functions differentiable near `V` with values in a normed algebra is
differentiable near `V`. -/
theorem MDifferentiableNear.mul {f g : M → R} (hf : MDifferentiableNear I 𝓘(𝕜, R) f V)
    (hg : MDifferentiableNear I 𝓘(𝕜, R) g V) : MDifferentiableNear I 𝓘(𝕜, R) (f * g) V :=
  let ⟨U, hU, hVU, hf⟩ := hf
  let ⟨U', hU', hVU', hg⟩ := hg
  ⟨U ∩ U', hU.inter hU', subset_inter hVU hVU',
    (hf.mono inter_subset_left).mul (hg.mono inter_subset_right)⟩

/-- The scalar multiple of a function differentiable near `V` by a scalar function
differentiable near `V` is differentiable near `V`. -/
theorem MDifferentiableNear.smul {c : M → 𝕜} {f : M → F} (hc : MDifferentiableNear I 𝓘(𝕜) c V)
    (hf : MDifferentiableNear I 𝓘(𝕜, F) f V) : MDifferentiableNear I 𝓘(𝕜, F) (c • f) V :=
  let ⟨U, hU, hVU, hc⟩ := hc
  let ⟨U', hU', hVU', hf⟩ := hf
  ⟨U ∩ U', hU.inter hU', subset_inter hVU hVU',
    (hc.mono inter_subset_left).smul (hf.mono inter_subset_right)⟩

/-- A differentiable map composed with a function differentiable near `V` is differentiable
near `V`. -/
theorem _root_.MDifferentiable.comp_mdifferentiableNear {g : M' → M''}
    (hg : MDifferentiable I' I'' g) (hf : MDifferentiableNear I I' f V) :
    MDifferentiableNear I I'' (g ∘ f) V :=
  let ⟨U, hU, hVU, hf⟩ := hf
  ⟨U, hU, hVU, hg.comp_mdifferentiableOn hf⟩

end MDifferentiableNear

section Extension

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : M → F} {V : Set M}

/-- On a `σ`-compact Hausdorff manifold, a function `C^n` near a closed set `V` agrees near `V`
with a `C^n` function on the whole manifold. -/
theorem ContMDiffNear.exists_contMDiff_eventuallyEq (hf : ContMDiffNear I 𝓘(ℝ, F) n f V)
    (hV : IsClosed V) : ∃ g : M → F, ContMDiff I 𝓘(ℝ, F) n g ∧ g =ᶠ[𝓝ˢ V] f := by
  obtain ⟨U, hU, hVU, hf⟩ := hf
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨W, hW, hVW, hWU⟩ := normal_exists_closure_subset hV hU hVU
  obtain ⟨G, hG, -⟩ := isClosed_closure.exists_contMDiffMap_eqOn (I := I) (n := n) hU hWU
    fun x hx ↦ ⟨U, hU.mem_nhds (hWU hx), f, hf, fun _ _ ↦ rfl⟩
  exact ⟨G, G.contMDiff, mem_of_superset (hW.mem_nhdsSet.2 hVW) fun x hx ↦ hG (subset_closure hx)⟩

end Extension

end SymplecticGeometry

section SmoothEmbedding

open SymplecticGeometry

namespace Manifold.IsSmoothEmbedding

variable {n : ℕ} {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {ρ : M → ℝ}
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (n + 1)) W] {e : W → M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {k : ℕ∞}

/-- **Smooth functions on a regular sublevel.** Let `ρ` be a smooth function with regular value
`0` on a `σ`-compact Hausdorff manifold `M` of dimension `n + 1`, and `e : W → M` a smooth
embedding of a manifold with boundary with range `{ρ ≤ 0}`. A function `g` on `W` with values in
a real Banach space is `C^k` exactly when it is `f ∘ e` for some `f` that is `C^k` near
`{ρ ≤ 0}`. -/
theorem exists_contMDiffNear_comp_eq_iff (he : IsSmoothEmbedding (𝓡∂ (n + 1)) I ∞ e)
    (hrange : range e = {x | ρ x ≤ 0}) (hreg : IsRegularValue I 𝓘(ℝ) ρ 0)
    (hn : finrank ℝ E = n + 1) (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ) {g : W → F} :
    (∃ f : M → F, ContMDiffNear I 𝓘(ℝ, F) k f {x | ρ x ≤ 0} ∧ f ∘ e = g) ↔
      ContMDiff (𝓡∂ (n + 1)) 𝓘(ℝ, F) k g := by
  refine ⟨fun ⟨f, ⟨U, _, hVU, hf⟩, hfg⟩ ↦ hfg ▸ hf.comp_contMDiff
    (he.isImmersion.contMDiff.of_le (by exact_mod_cast le_top))
    fun x ↦ hVU (hrange ▸ mem_range_self x), fun hg ↦ ?_⟩
  have hm : (1 : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  let φ := he.scalarRegularSublevelDiffeomorph hrange hreg hn hm hρ
  let := scalarRegularSublevelChartedSpace (hρ.of_le hm) hreg hn
  obtain ⟨G, hG, hGg⟩ := exists_contMDiff_extension_scalarRegularSublevel hm hρ hreg hn
    (by exact_mod_cast le_top) (hg.comp (φ.symm.contMDiff.of_le (by exact_mod_cast le_top)))
  refine ⟨G, hG.contMDiffNear, funext fun x ↦ ?_⟩
  have := congrFun hGg (φ x)
  simp only [comp_apply, Diffeomorph.symm_apply_apply] at this
  rw [comp_apply, ← this, he.coe_scalarRegularSublevelDiffeomorph_apply hrange hreg hn hm hρ]

end Manifold.IsSmoothEmbedding

end SmoothEmbedding

end
