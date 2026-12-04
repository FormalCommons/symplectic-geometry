/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Weinstein.OfStein
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable
import SymplecticGeometry.Geometry.Manifold.LocalDiffeomorph.Basic
import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Submanifold

/-!
# Stein structures on the empty set and on unions of open sets

Being a Stein structure on an open set (`SymplecticGeometry.IsSteinStructureOn`) is a local
condition. This file proves that it holds on the empty open set and passes to unions:

* `SymplecticGeometry.IsSteinStructureOn.iSup`: a Stein structure on each `O i` is a Stein
  structure on `⨆ i, O i`.
* `SymplecticGeometry.isSteinStructureOn_bot`: any data form a Stein structure on `⊥`, the union
  of the empty family.

Integrability on the union is `isIntegrable_restrictOpen_iSup`, and smoothness of the function is
local. A point `p` of the complex manifold `N` of `J` on the union lies over some `O i`, so it is
the image of a point of the complex manifold `N i` of `J` on `O i` under the holomorphic map
`N i → N` that the identity induces, and the conditions at `p` follow from those on `N i` by
`SymplecticGeometry.isManifoldStrictlyPlurisubharmonicAt_map_and_iff`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012]
-/

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace SymplecticGeometry

open TopologicalSpace TauCeti TauCeti.Manifold TauCeti.SmoothAlmostComplexStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {J : SmoothAlmostComplexStructure 𝓘(ℝ, E) M} {σ : SmoothTwoForm 𝓘(ℝ, E) M}
  {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {f : M → ℝ}

/-- **Stein structures glue over unions.** If `(J, σ, X, f)` is a Stein structure on each open set
`O i` of a family, then it is a Stein structure on their union `⨆ i, O i`. -/
theorem IsSteinStructureOn.iSup {ι : Sort*} {O : ι → Opens M}
    (h : ∀ i, IsSteinStructureOn J σ X f (O i)) : IsSteinStructureOn J σ X f (⨆ i, O i) := by
  have hK := J.isIntegrable_restrictOpen_iSup fun i ↦ (h i).isIntegrable
  have hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ) ∞ f (⨆ i, O i : Opens M) := fun x hx ↦ by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hx
    exact ((h i).contMDiffOn.contMDiffAt ((O i).isOpen.mem_nhds hi)).contMDiffWithinAt
  -- Each point `p` is `ι q` for the map `ι` from the complex manifold of `J` on some `O i`.
  have hpt (p : (J.restrictOpen (⨆ i, O i)).IntegrableModel hK) : ∃ (i : ι)
      (hO : Set.MapsTo id (O i : Set M) (⨆ i, O i : Opens M)) (q : _),
      IntegrableModel.map (h i).isIntegrable hK hO q = p := by
    obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (IntegrableModel.val_mem hK p)
    have hO : Set.MapsTo id (O i : Set M) (⨆ i, O i : Opens M) :=
      fun _ hx ↦ Opens.mem_iSup.2 ⟨i, hx⟩
    exact ⟨i, hO, IntegrableModel.exists_map_id_eq hK (h i).isIntegrable hO hi⟩
  -- The conditions at `p = ι q` follow from those at `q` on the complex manifold of `J` on `O i`.
  have H (i : ι) (hO : Set.MapsTo id (O i : Set M) (⨆ i, O i : Opens M)) (q) :=
    (isManifoldStrictlyPlurisubharmonicAt_map_and_iff (h i).isIntegrable hK hO
      ((isLocalDiffeomorph_id (I := 𝓘(ℝ, E)) (n := ∞)).isLocalDiffeomorphOn _)
      (((isPseudoholomorphic_id J).isPseudoholomorphicOn _).mapsToRestrict hO) hc
      (h i).contMDiffOn (Function.comp_id f) (IntegrableModel.contMDiff_val _)
      (Function.id_comp _) σ q
      (X (IntegrableModel.val hK (IntegrableModel.map (h i).isIntegrable hK hO q)))).2
    ⟨(h i).isStrictlyPlurisubharmonic q, congrFun (congrArg Subtype.val (h i).mpullback_eq) q,
      ((h i).mfderiv_dCLiouvilleField q).trans (by rw [IntegrableModel.val_map, id_eq])⟩
  refine ⟨hK, hc, fun p ↦ ?_, Subtype.ext (funext fun p ↦ ?_), fun p ↦ ?_⟩ <;>
    obtain ⟨i, hO, q, rfl⟩ := hpt p
  · exact (H i hO q).1
  · exact (H i hO q).2.1
  · exact (H i hO q).2.2

/-- **Stein structures on the empty set.** Any almost complex structure, form, vector field and
function form a Stein structure on the empty open set `⊥`. -/
theorem isSteinStructureOn_bot : IsSteinStructureOn J σ X f ⊥ := by
  simpa using IsSteinStructureOn.iSup (J := J) (σ := σ) (X := X) (f := f)
    (O := fun i : Empty ↦ i.elim) fun i ↦ i.elim

end SymplecticGeometry

end
