/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TangentSpace
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import SymplecticGeometry.Geometry.Manifold.Morse.Stable.LevelTransversality

/-!
# The pushed-down attaching sphere is transverse to the stable manifold

Let `X` be a Morse–Smale pseudo-gradient adapted to the Morse function `f` on a compact
boundaryless manifold `M`, `φ` a Morse chart of `f` at a critical point `p` of index `k` in which
`X` is linear, `ψ` its normalized chart and `ε > 0` as in
`SymplecticGeometry.Geometry.Manifold.Morse.SublevelBoundary.TangentSpace`, and `d ≤ f p - ε` a
level with no critical value of `f` in `[d, f p - ε]`. Let

`F w = hX.levelPoint d (ψ⁻¹(√ε • (w, 0)))`

be the attaching sphere of `p` pushed down to the level `d`. At a point `w` of the unit sphere
whose image `y = F w` lies in the stable set `W^s(q)` of a point `q`, the differential of `F`
maps the tangent space `(ℝ ∙ w)ᗮ` of the sphere onto the tangent space at `y` of the slice
`W^u(p) ∩ {f = d}`
(`TauCeti.IsAdaptedPseudoGradient.map_mfderiv_levelPoint_morseCellMap_orthogonal`), and the
Morse–Smale condition says that this slice and the slice `W^s(q) ∩ {f = d}` span the tangent space
`ker df_y` of the level
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.span_mtangentConeAt_inf_ker_sup_eq_ker`). So the
image of `(ℝ ∙ w)ᗮ` and the tangent space of `W^s(q) ∩ {f = d}` span `ker df_y`: the pushed-down
sphere, an immersed sphere of dimension `k - 1` in the level, is transverse there to `W^s(q)`.

The local index of the pushed-down sphere at such a point is read through a linear map `L` on the
tangent space at `y`, such as the differential of normal coordinates of `W^s(q)`, that vanishes on
the tangent space of `W^s(q) ∩ {f = d}` and maps `ker df_y` onto a space `V` of dimension `k - 1`.
Transversality makes `L ∘ dF` map `(ℝ ∙ w)ᗮ` onto `V`, hence bijectively: its determinant in any
bases is nonzero. The local index is its sign only for bases that agree with chosen orientations
of `(ℝ ∙ w)ᗮ`, as the boundary of the disc, and of `V`.

## Main results

* `TauCeti.IsAdaptedPseudoGradient.sup_map_mfderiv_levelPoint_morseCellMap_orthogonal_eq_ker`:
  the image of the tangent space of the sphere and the tangent space of `W^s(q) ∩ {f = d}` span
  the tangent space of the level.
* `TauCeti.IsAdaptedPseudoGradient.map_comp_mfderiv_levelPoint_morseCellMap_orthogonal_eq_top`
  and `TauCeti.IsAdaptedPseudoGradient.bijective_comp_mfderiv_levelPoint_morseCellMap_subtype`:
  a linear map that vanishes on the tangent space of `W^s(q) ∩ {f = d}` and maps `ker df_y` onto
  `V` maps the image of `(ℝ ∙ w)ᗮ` onto `V`, bijectively when `V` has dimension `k - 1`.

## References

* [J. Milnor, *Lectures on the h-cobordism theorem*][Milnor1965], §§5 and 7.
* [A. Banyaga and D. Hurtubise, *Lectures on Morse Homology*][BanyagaHurtubise2004].
-/

public section

open Function Metric Set
open scoped ContDiff Manifold RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]

variable [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient f X)

variable {p : M} (φ : MorseChart E f p)
  (hφ : ∀ y ∈ φ.toChart.source, φ.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ.toChart y (X y)) =
    fun i ↦ -(φ.weight i * φ.coord (φ.toChart y) i))
  {k : ℕ} (hk : k ≤ Module.finrank ℝ E) (hkp : manifoldMorseIndex 𝓘(ℝ, E) f p = k) {ε : ℝ}
  (hε : 0 < ε)
  (hdisc : closedBall 0 √ε ∩ {y | ∀ j : Fin (Module.finrank ℝ E), k ≤ j.val → y j = 0} ⊆
    φ.normalizedChart.toOpenPartialHomeomorph.target)
  {d : ℝ} (hd : d ≤ f p - ε)
  (hgap : ∀ q ∈ criticalPoints 𝓘(ℝ, E) f, f q ∉ Icc d (f p - ε))
  {w : EuclideanSpace ℝ (Fin k)} {q : M}

include hφ hkp hε hdisc hd hgap in
/-- **The pushed-down attaching sphere is transverse to the stable manifold.** Under the
hypotheses of `TauCeti.IsAdaptedPseudoGradient.contMDiffAt_levelPoint_morseCellMap`, let `X` be
Morse–Smale and `F` send `w` to the point on the level `d` of the orbit of `ψ⁻¹(√ε • (w, 0))`. If
a point `w` of the unit sphere has `F w` in the stable set of `q`, then the image under the
differential of `F` of the tangent space `(ℝ ∙ w)ᗮ` of the sphere, together with the intersection
of the span of the tangent cone of `W^s(q)` at `F w` with the kernel of `df (F w)`, spans that
kernel. -/
theorem sup_map_mfderiv_levelPoint_morseCellMap_orthogonal_eq_ker (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1)
    (hq : hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) ∈
      hX.flow.stableSet q) :
    Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q)
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))) ⊓
      (mvfderiv 𝓘(ℝ, E) f
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))).ker ⊔
      (ℝ ∙ w)ᗮ.map ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
        (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
        w).toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E) =
      (mvfderiv 𝓘(ℝ, E) f
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))).ker := by
  have hu := (hX.levelPoint_mem_unstableSet_iff d).2
    (hX.mapsTo_morseCellMap_closedBall_unstableSet φ hφ hk hkp hε hdisc
      (mem_closedBall_zero_iff.2 hw.le))
  -- The image of the sphere's tangent space is the tangent space of the unstable slice.
  have himg :=
    hX.map_mfderiv_levelPoint_morseCellMap_orthogonal φ hφ hk hkp hε hdisc hd hgap hf hw
  exact (sup_comm _ _).trans <|
    (congrArg (· ⊔ _) himg).trans (h.span_mtangentConeAt_inf_ker_sup_eq_ker ⟨hu, hq⟩)

include hφ hkp hε hdisc hd hgap in
/-- **A normal map of the stable manifold is onto along the pushed-down sphere.** Under the
hypotheses of
`TauCeti.IsAdaptedPseudoGradient.sup_map_mfderiv_levelPoint_morseCellMap_orthogonal_eq_ker`, let
`L` be a linear map on the tangent space at `F w` that vanishes on the intersection of the span of
the tangent cone of `W^s(q)` with the kernel of `df (F w)`, and maps that kernel onto `V`. Then `L`
after the differential of `F` maps the tangent space `(ℝ ∙ w)ᗮ` of the sphere onto `V`. -/
theorem map_comp_mfderiv_levelPoint_morseCellMap_orthogonal_eq_top (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1)
    (hq : hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) ∈
      hX.flow.stableSet q)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (L : E →ₗ[ℝ] V)
    (hL : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q)
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))) ⊓
      (mvfderiv 𝓘(ℝ, E) f
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))).ker ≤
      LinearMap.ker L)
    (hLsurj : ((mvfderiv 𝓘(ℝ, E) f
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))).ker :
      Submodule ℝ E).map L = ⊤) :
    (ℝ ∙ w)ᗮ.map (L ∘ₗ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      w).toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E)) = ⊤ := by
  refine (Submodule.map_comp (f := ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      w).toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E)) (g := L) _).trans ?_
  have hsup := congrArg (Submodule.map L)
    (hX.sup_map_mfderiv_levelPoint_morseCellMap_orthogonal_eq_ker φ hφ hk hkp hε hdisc hd hgap h
      hf hw hq)
  rw [Submodule.map_sup, LinearMap.le_ker_iff_map.1 hL, bot_sup_eq, hLsurj] at hsup
  -- The two sides differ only in reading the tangent space at `F w` as `E`.
  exact hsup

include hφ hkp hε hdisc hd hgap in
/-- **A normal map of the stable manifold is bijective along the pushed-down sphere.** Under the
hypotheses of
`TauCeti.IsAdaptedPseudoGradient.map_comp_mfderiv_levelPoint_morseCellMap_orthogonal_eq_top`, if
`V` has dimension `k - 1`, then `L` after the differential of `F` is a bijection from the tangent
space `(ℝ ∙ w)ᗮ` of the sphere onto `V`. -/
theorem bijective_comp_mfderiv_levelPoint_morseCellMap_subtype (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hw : ‖w‖ = 1)
    (hq : hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w) ∈
      hX.flow.stableSet q)
    {V : Type*} [AddCommGroup V] [Module ℝ V] (L : E →ₗ[ℝ] V)
    (hL : Submodule.span ℝ (mtangentConeAt 𝓘(ℝ, E) (hX.flow.stableSet q)
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))) ⊓
      (mvfderiv 𝓘(ℝ, E) f
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))).ker ≤
      LinearMap.ker L)
    (hLsurj : ((mvfderiv 𝓘(ℝ, E) f
        (hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))).ker :
      Submodule ℝ E).map L = ⊤)
    (hV : Module.finrank ℝ V + 1 = k) :
    Bijective (L ∘ₗ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) 𝓘(ℝ, E)
      (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk ε w))
      w).toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E) ∘ₗ (ℝ ∙ w)ᗮ.subtype) := by
  set D : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V := L ∘ₗ ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
    𝓘(ℝ, E) (fun w ↦ hX.levelPoint d (φ.normalizedChart.toOpenPartialHomeomorph.morseCellMap hk
      ε w)) w).toLinearMap : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E)
  have hsurj : Surjective (D ∘ₗ (ℝ ∙ w)ᗮ.subtype) := by
    rw [← LinearMap.range_eq_top, LinearMap.range_comp, Submodule.range_subtype]
    exact hX.map_comp_mfderiv_levelPoint_morseCellMap_orthogonal_eq_top φ hφ hk hkp hε hdisc hd
      hgap h hf hw hq L hL hLsurj
  have : FiniteDimensional ℝ V := Module.Finite.of_surjective _ hsurj
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = Module.finrank ℝ V + 1) :=
    ⟨by simp [hV]⟩
  have hdim : Module.finrank ℝ (ℝ ∙ w)ᗮ = Module.finrank ℝ V :=
    Submodule.finrank_orthogonal_span_singleton (norm_ne_zero_iff.1 (by simp [hw]))
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩

end IsAdaptedPseudoGradient

end TauCeti

end
