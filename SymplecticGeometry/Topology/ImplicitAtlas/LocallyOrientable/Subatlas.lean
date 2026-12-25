/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.Boundary
public import SymplecticGeometry.Topology.ImplicitAtlas.Subatlas
import SymplecticGeometry.RepresentationTheory.Pi.External
import SymplecticGeometry.Topology.ImplicitAtlas.LocallyOrientable.OpenEmbedding
import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Subatlas

/-!
# Local orientability of relabelled atlases and subatlases with boundary

Let `𝒜` be an implicit atlas with boundary indexed by `A`, `f : A' ↪ A` an embedding of index
types whose regular footprints `V_(f I)` cover `X`, and `𝒜.relabel f hf` the relabelling
(`TauCeti.ImplicitAtlasWithBoundary.relabel`). This file proves that the relabelling, and in
particular the subatlas `𝒜.restrict S hS` on a set `S ⊆ A` of indices, is locally orientable in
the sense of `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable` when `𝒜` is.

The predicate has two halves, checked separately.

* **Off the boundary.** At a finite `I ⊆ A'`, the relabelling has the thickening `X_(f I)`, the
  same regular locus, boundary and zero set, and `g ∈ ∏_(α ∈ I) Γ_(f α)` acts as its relabelling
  `MulEquiv.piFinsetMap Γ f I g ∈ Γ_(f I)`, with the same determinant on the obstruction space
  (`Representation.det_externalPi_piFinsetMap`). So the condition for the relabelling at `I` is
  that of `𝒜` at `f I`. This is the argument of Tau Ceti's
  `TauCeti.ImplicitAtlas.IsLocallyOrientable.relabel`, for an atlas with boundary.
* **On the boundary atlas.** The relabelling of the boundary atlas of `𝒜` is locally orientable
  by Tau Ceti's `TauCeti.ImplicitAtlas.IsLocallyOrientable.relabel`. The boundary atlas of the
  relabelling is isomorphic to it by
  `TauCeti.ImplicitAtlasWithBoundary.boundaryAtlasRelabelIso`, whose group isomorphisms are
  identities and whose homeomorphisms of thickenings preserve regular points and zeros. So local
  orientability passes back along these homeomorphisms
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.of_isOpenEmbedding`).

## Main results

* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.relabel`: the relabelling of a locally
  orientable atlas with boundary is locally orientable.
* `TauCeti.ImplicitAtlasWithBoundary.IsLocallyOrientable.restrict`: a subatlas of a locally
  orientable atlas with boundary is locally orientable.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Definition 4.1.2 and §5.2.
-/

public section

open CategoryTheory Set
open Finset hiding range

universe w

namespace TauCeti.ImplicitAtlasWithBoundary

variable {A A' : Type*} [DecidableEq A] [DecidableEq A'] {Γ : A → Type*} [∀ α, Group (Γ α)]
  [∀ α, Finite (Γ α)] {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}

/-- **Local orientability of relabelled atlases with boundary.** The relabelling of a locally
orientable implicit atlas with boundary along an embedding `f : A' ↪ A` of index types, whose
regular footprints `V_(f I)` cover `X`, is locally orientable: its conditions at a finite
`I ⊆ A'` are those of `𝒜` at `f I`. -/
theorem IsLocallyOrientable.relabel (h : 𝒜.IsLocallyOrientable) (f : A' ↪ A)
    (hf : ⋃ I : Finset A', 𝒜.footprint (I.map f) = univ) :
    (𝒜.relabel f hf).IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 ⟨fun I x hx hxb hx₀ g hg n hn ↦ ?_, ?_⟩
  · -- Off the boundary: `g` acts on `X_(f I)` as its relabelling in `Γ_(f I)`.
    rw [regLocus_relabel] at hx
    rw [boundary_relabel] at hxb
    have hg' : act (I.map f) (MulEquiv.piFinsetMap Γ f I g) x = x := by
      rwa [ImplicitAtlas.relabelAct_apply] at hg
    rw [localHomologyMap_congr _ (congrArg (fun φ : T (I.map f) ≃ₜ T (I.map f) ↦
      φ.toContinuousMap) (ImplicitAtlas.relabelAct_apply f act I g)) _ n,
      Representation.det_externalPi_piFinsetMap]
    exact h.localHomologyMap_eq hx hxb ((𝒜.kuranishiZeroSet_relabel f hf ∅ I) ▸ hx₀) hg'
      (by rw [hn, sum_map])
  · -- On the boundary atlas: it is isomorphic to the relabelling of the boundary atlas of `𝒜`,
    -- by an isomorphism with identity groups, so local orientability passes along it.
    let Φ := 𝒜.boundaryAtlasRelabelIso f hf
    have h' := h.boundaryAtlas.relabel f (𝒜.iUnion_footprint_boundaryAtlas_map f hf)
    exact h'.of_isOpenEmbedding
      (fun I ↦ Φ.thickeningHomeomorph I) (fun I ↦ (Φ.thickeningHomeomorph I).isOpenEmbedding)
      (fun I g z ↦ by simp [Φ])
      (fun I x hx ↦ (Φ.thickeningHomeomorph_mem_regLocus_iff I x).2 hx)
      (fun I x hx₀ ↦ Φ.thickeningHomeomorph_mem_kuranishiZeroSet_iff.2 hx₀)

/-- **Local orientability of subatlases with boundary.** The subatlas of a locally orientable
implicit atlas with boundary on a set `S` of indices, whose regular footprints `V_I` with `I ⊆ S`
cover `X`, is locally orientable. -/
theorem IsLocallyOrientable.restrict (h : 𝒜.IsLocallyOrientable) (S : Set A)
    (hS : ⋃ (I : Finset A) (_ : (I : Set A) ⊆ S), 𝒜.footprint I = univ) :
    (𝒜.restrict S hS).IsLocallyOrientable := by
  rw [restrict_eq_relabel 𝒜 S hS (𝒜.toCore.iUnion_footprint_map_subtype_eq_univ hS)]
  exact h.relabel _ _

end TauCeti.ImplicitAtlasWithBoundary

end
