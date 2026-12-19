/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Basic
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Extension
import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Simplex.Vertex
import TauCeti.AlgebraicTopology.SimplicialSet.BoundaryColimits

/-!
# Extending maps from the boundary of a simplex into the simplicial set of Floer data

For a nondegenerate two-form `ω` on a compact boundaryless Hausdorff manifold, every map
`∂Δ[n] ⟶ Floer.jh ω` extends to `Δ[n]` (`SymplecticGeometry.Floer.jh_exists_extension`).

For `n = 0` the boundary is empty, and any `0`-simplex extends it; one exists by
`SymplecticGeometry.Floer.JHSimplex.nonempty`. For `n + 1`, a map `f` out of `∂Δ[n + 1]` is the
family of its faces `σ i : JHSimplex ω n`, which satisfy the simplicial identities (Tau Ceti's
`SSet.boundary.IsCompatible.of_hom`), and an extension of `f` is a simplex whose faces are the
`σ i` (Tau Ceti's `SSet.boundary.eq_ι_comp_iff`). The simplicial identities say that the data of
the `σ i` agree where two faces meet
(`SymplecticGeometry.apply_eq_apply_of_simplexCoordsMap_succAbove_eq`). The data of the faces then
extend to the simplex (`SymplecticGeometry.Floer.JHSimplex.exists_extension_H`,
`SymplecticGeometry.Floer.JHSimplex.exists_extension_J`), and are made constant near the vertices
to give a simplex with faces `σ i`
(`SymplecticGeometry.Floer.JHSimplex.exists_forall_pullback_δ_eq`).

## Main results

* `SymplecticGeometry.Floer.jh_exists_extension`: every map `∂Δ[n] ⟶ Floer.jh ω` extends
  to `Δ[n]`.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], §10.1, where the simplicial set of Floer data has
  this extension property; Pardon states it for semisimplicial simplices, which comes to the
  same, since a map out of `∂Δ[n]` is determined by its faces.
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017],
  Section 2.5 (the Cayley transform of linear complex structures, used for the extension of
  the almost complex structures).
-/

public section

open CategoryTheory Opposite Simplicial SSet TauCeti

namespace SymplecticGeometry.Floer

universe uE uH uM

variable {E : Type uE} {H : Type uH} {M : Type uM} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}

/-- The data `d` of the faces of a map `f : ∂Δ[n + 1] ⟶ jh ω` agree where two faces of the
simplex meet, for data `d` on which pullbacks act by precomposition, such as the almost complex
structures or the Hamiltonians. -/
private theorem faces_apply_eq_apply {X : Type*} {n : ℕ} (f : (∂Δ[n + 1] : SSet) ⟶ jh ω)
    (d : ∀ {m : ℕ}, JHSimplex ω m → orderPolytope (Fin m) → X)
    (hd : ∀ {m p : ℕ} (g : SimplexCategory.mk m ⟶ SimplexCategory.mk p) (τ : JHSimplex ω p) x,
      d (τ.pullback g) x = d τ (simplexCoordsRestrict g.toOrderHom x))
    {a b : Fin (n + 2)} {y z : orderPolytope (Fin n)}
    (h : simplexCoordsMap a.succAbove y = simplexCoordsMap b.succAbove z) :
    d (jhObjEquiv ω n (yonedaEquiv (boundary.ι a ≫ f))) y =
      d (jhObjEquiv ω n (yonedaEquiv (boundary.ι b ≫ f))) z := by
  refine apply_eq_apply_of_simplexCoordsMap_succAbove_eq
    (g := fun i ↦ d (jhObjEquiv ω n (yonedaEquiv (boundary.ι i ≫ f)))) ?_ h
  obtain _ | m := n
  · trivial
  intro a b hab w
  -- the simplicial identity between the faces `a` and `b`, read through `yonedaEquiv`
  have hf := congrArg yonedaEquiv ((boundary.IsCompatible.of_hom f).δ_pred_comp a b hab)
  rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp, SimplicialObject.δ_def,
    SimplicialObject.δ_def] at hf
  have := congrArg (fun τ ↦ d τ w) (congrArg (jhObjEquiv ω m) hf)
  simp only [jhObjEquiv_map_apply, hd] at this
  -- `⇑(δ k).toOrderHom` is `k.succAbove` by definition (`SimplexCategory.coe_δ`); the instance
  -- arguments of `coe_δ` differ syntactically from those here, so it does not rewrite
  exact this

/-- **Maps from the boundary of a simplex into the simplicial set of Floer data extend to the
simplex.** For a nondegenerate two-form `ω` on a compact boundaryless Hausdorff manifold `M`,
every map `f : ∂Δ[n] ⟶ jh ω` is the restriction of a map `g : Δ[n] ⟶ jh ω`.

Milestone: *Thickened moduli spaces of Floer trajectories* (`4CBV7`, `D7YBY@4`), the extension
property of the simplicial set of Floer data. -/
theorem jh_exists_extension [I.Boundaryless] [T2Space M] [CompactSpace M]
    (hω : ω.IsNondegenerate) {n : ℕ} (f : (∂Δ[n] : SSet) ⟶ jh ω) :
    ∃ g : Δ[n] ⟶ jh ω, ∂Δ[n].ι ≫ g = f := by
  obtain _ | n := n
  · -- the boundary of `Δ[0]` is empty
    obtain ⟨τ⟩ := JHSimplex.nonempty hω 0
    exact ⟨yonedaEquiv.symm ((jhObjEquiv ω 0).symm τ), by ext⟩
  set σ : Fin (n + 2) → JHSimplex ω n := fun i ↦ jhObjEquiv ω n (yonedaEquiv (boundary.ι i ≫ f))
  obtain ⟨H', hper, hH', hHσ⟩ := JHSimplex.exists_extension_H σ
    fun _ _ _ _ ↦ faces_apply_eq_apply f (fun τ ↦ τ.H) JHSimplex.pullback_H
  obtain ⟨J, J', hJt, hJJ', hJs, hJσ⟩ := JHSimplex.exists_extension_J σ
    fun _ _ _ _ ↦ faces_apply_eq_apply f (fun τ ↦ τ.J) JHSimplex.pullback_J
  obtain ⟨τ, hτ⟩ := JHSimplex.exists_forall_pullback_δ_eq σ H' hper hH' hHσ hJt
    ⟨J', hJJ', hJs⟩ hJσ
  refine ⟨yonedaEquiv.symm ((jhObjEquiv ω (n + 1)).symm τ),
    ((boundary.eq_ι_comp_iff _ _).2 fun j ↦ ?_).symm⟩
  apply (jhObjEquiv ω n).injective
  rw [SimplicialObject.δ_def, jhObjEquiv_map_apply, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply, hτ]

end SymplecticGeometry.Floer

end
