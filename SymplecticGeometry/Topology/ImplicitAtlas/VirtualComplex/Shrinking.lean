/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.PartialComplex.Shrinking
public import SymplecticGeometry.Topology.Sheaves.KSheaf.IntervalDiagram.Vertex
public import TauCeti.Topology.ImplicitAtlas.VirtualComplex.Absolute
import SymplecticGeometry.Topology.ImplicitAtlas.VirtualComplex.Cone

/-!
# The virtual cochain complexes of a shrinking

Let `S : 𝒜'.Shrinking 𝒜` be a shrinking of implicit atlases on the same space `X`
(`TauCeti.ImplicitAtlas.Core.Shrinking`). Its maps of partial virtual complexes
`R^{𝒜'}_IJ ⟶ R^𝒜_IJ` (`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualComplexHom`) commute
with the weighted interval arrows. This file assembles them into a map of the virtual cochain
complexes, the flag totals of the partial complexes (`TauCeti.ImplicitAtlas.Core.virtualComplex`).

* **The diagrams.** The maps of partial complexes form a map of interval diagrams from the
  partial virtual complexes of `𝒜'` to those of `𝒜`
  (`TauCeti.ImplicitAtlas.Core.Shrinking.partialVirtualDiagramHom`).
* **The virtual complexes.** Its map of flag totals in chain degrees, extended to cochain degrees
  (Tau Ceti's `TopCat.KPresheaf.intervalDiagramTotalMap`), is a map of K-presheaves on `X`
  `C_vir^{𝒜'}(−; B) ⟶ C_vir^𝒜(−; B)` (`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking`). It
  restricts on the top partial complexes `R_BB` to their map
  (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_comp_virtualComplexShrinking`): Tau Ceti's
  inclusion of `R_BB` is the inclusion of the vertex `⊤` into the flag total
  (`TauCeti.ImplicitAtlas.Core.virtualComplexTopι_eq_intervalDiagramTotalVertexι`), so this is the
  naturality of that inclusion
  (`TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap`). Its commutation
  with the global traces is in `SymplecticGeometry.Topology.ImplicitAtlas.Trace.Shrinking`.
* **The absolute virtual complexes.** For a shrinking of atlases with boundary
  (`TauCeti.ImplicitAtlasWithBoundary.Shrinking`), the maps of absolute partial complexes
  `cone (i_*)^{𝒜'}_IJ ⟶ cone (i_*)^𝒜_IJ`
  (`TauCeti.ImplicitAtlasWithBoundary.Shrinking.absolutePartialVirtualComplexHom`) form a map of
  interval diagrams, and their flag totals a map of K-presheaves from the absolute virtual complex
  of `𝒜'` to that of `𝒜` (Tau Ceti's `absoluteVirtualComplex`,
  `TauCeti.ImplicitAtlasWithBoundary.absoluteVirtualComplexShrinking`). It commutes with the
  restrictions from the relative to the absolute virtual complexes
  (`TauCeti.ImplicitAtlasWithBoundary.virtualComplexShrinking_comp_virtualComplexToAbsolute`).

Both virtual complexes are formed with the same virtual dimension `d`. Since both atlases live on
the same space, no pullback of K-presheaves enters, and the component at `⊤` of the map of
K-presheaves is the map of the virtual complexes of the whole space.

The map of virtual complexes and its restriction to the top partial complexes adapt Tau Ceti's
inclusion of the virtual complexes of a restricted atlas, in the namespace
`TauCeti.ImplicitAtlas.Core` of `TauCeti.Topology.ImplicitAtlas.VirtualComplex.Restrict`:
`virtualComplexInclusion` and `virtualComplexTopι_comp_virtualComplexInclusion`. It is
`virtualComplexInclusion` that is adapted, not `virtualComplexInclusionTop`: with a common base,
the component at `⊤` of the map of K-presheaves plays the role of the latter. The maps of diagrams
of partial and of absolute partial complexes follow Tau Ceti's `partialVirtualDiagramToAbsolute`
(`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`), and the maps of virtual and of absolute
virtual complexes, as maps of flag totals, and the commutation with the restrictions follow
`virtualComplexToAbsolute` (`TauCeti.Topology.ImplicitAtlas.VirtualComplex.Absolute`), both in the
namespace `TauCeti.ImplicitAtlasWithBoundary`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.6 (the virtual
  cochain complexes) and Section 5.2 [Pardon2016].
-/

public section

noncomputable section

open CategoryTheory TopologicalSpace Module

universe u

namespace TauCeti.ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type u} [TopologicalSpace X]
  {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {𝒜' : ImplicitAtlas.Core Γ E ρ T' act' X}
  (S : 𝒜'.Shrinking 𝒜) (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-! ### The diagrams of partial virtual complexes -/

/-- **The map of interval diagrams of partial virtual complexes** of a shrinking, for a finite set
`B` of indices: the map of partial virtual complexes `R^{𝒜'}_IJ ⟶ R^𝒜_IJ` on each interval
`I ⊆ J ⊆ B`, which commutes with the weighted interval arrows. -/
def Shrinking.partialVirtualDiagramHom (B : Finset A) :
    𝒜'.partialVirtualDiagram k hΓ d B ⟶ 𝒜.partialVirtualDiagram k hΓ d B where
  app x := S.partialVirtualComplexHom k d x.unop.fst.val x.unop.snd.property
  naturality _ _ _ := (S.partialVirtualComplexHom_comp_partialVirtualComplexArrow hΓ _ _ _ _).symm

variable {k hΓ d}

/-- The component of the map of interval diagrams at an interval `I ⊆ J` is the map of partial
virtual complexes. -/
@[simp]
theorem Shrinking.partialVirtualDiagramHom_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (S.partialVirtualDiagramHom k hΓ d B).app x =
      S.partialVirtualComplexHom k d x.unop.fst.val x.unop.snd.property :=
  (rfl)

variable (k hΓ d)

/-! ### The virtual cochain complexes -/

/-- **The map of virtual cochain complexes** `C_vir^{𝒜'}(K; B) ⟶ C_vir^𝒜(K; B)` of a shrinking
`S : 𝒜'.Shrinking 𝒜`, for a finite set `B` of indices, as a map of K-presheaves on `X`: the map of
flag totals in chain degrees induced by the map of interval diagrams of partial virtual
complexes `R^{𝒜'}_IJ(K) ⟶ R^𝒜_IJ(K)`, extended to cochain degrees. Both complexes are formed
with the same virtual dimension `d`. -/
def virtualComplexShrinking (B : Finset A) :
    𝒜'.virtualComplex k hΓ d B ⟶ 𝒜.virtualComplex k hΓ d B :=
  TopCat.KPresheaf.intervalDiagramTotalMap _ (S.partialVirtualDiagramHom k hΓ d B)

variable {k hΓ d}

/-- The map of virtual cochain complexes of a shrinking is the map of flag totals induced by the
map of interval diagrams of partial virtual complexes. -/
theorem virtualComplexShrinking_def (B : Finset A) :
    virtualComplexShrinking S k hΓ d B =
      TopCat.KPresheaf.intervalDiagramTotalMap _ (S.partialVirtualDiagramHom k hΓ d B) :=
  (rfl)

/-- The component at `K` of the map of virtual cochain complexes of a shrinking is the extension to
cochain degrees of the map of flag totals induced by the map of the diagrams of partial virtual
complexes of `K`, restricted to chain degrees. -/
theorem virtualComplexShrinking_app (B : Finset A) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (virtualComplexShrinking S k hΓ d B).app K =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((TopCat.KPresheaf.intervalDiagramRestrictionMap
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (S.partialVirtualDiagramHom k hΓ d B)).app K))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) := by
  rw [virtualComplexShrinking_def]
  exact TopCat.KPresheaf.intervalDiagramTotalMap_app _ _ K

/-- Tau Ceti's inclusion of the top partial complex `R_BB` into the virtual cochain complex
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`) is the inclusion of the vertex `⊤ = B` into the
flag total of the interval diagram of partial virtual complexes. -/
theorem virtualComplexTopι_eq_intervalDiagramTotalVertexι (B : Finset A) :
    𝒜.virtualComplexTopι k hΓ d B =
      TopCat.KPresheaf.intervalDiagramTotalVertexι (𝒜.partialVirtualDiagram k hΓ d B)
        (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) ⊤ := by
  ext K : 2
  rw [virtualComplexTopι_app, TopCat.KPresheaf.intervalDiagramTotalVertexι_app]
  -- Tau Ceti exposes `partialVirtualChainDiagram` as this restriction, and the value of the
  -- diagram at `[⊤, ⊤]` is `R_BB` by `partialVirtualDiagram_obj`, a `rfl` lemma. Both occur in
  -- the types of the two composites, so `rw` cannot change them.
  rfl

/-- **The map of virtual cochain complexes of a shrinking restricts to the map of the top partial
complexes**: on the summand `R^{𝒜'}_BB` of the one-vertex flag `(B)`
(`TauCeti.ImplicitAtlas.Core.virtualComplexTopι`), it is the map of partial virtual complexes
`R^{𝒜'}_BB ⟶ R^𝒜_BB` followed by the summand `R^𝒜_BB` of `C_vir^𝒜(−; B)`. -/
@[reassoc]
theorem virtualComplexTopι_comp_virtualComplexShrinking (B : Finset A) :
    𝒜'.virtualComplexTopι k hΓ d B ≫ virtualComplexShrinking S k hΓ d B =
      S.partialVirtualComplexHom k d B (subset_refl B) ≫ 𝒜.virtualComplexTopι k hΓ d B := by
  rw [virtualComplexTopι_eq_intervalDiagramTotalVertexι,
    virtualComplexTopι_eq_intervalDiagramTotalVertexι,
    virtualComplexShrinking_def]
  -- The component at `[⊤, ⊤]` of the map of diagrams is `partialVirtualComplexHom` by
  -- `Shrinking.partialVirtualDiagramHom_app`, a `rfl` lemma that `rw` cannot use under the
  -- dependent types of the composites.
  exact TopCat.KPresheaf.intervalDiagramTotalVertexι_comp_intervalDiagramTotalMap _ ⊤
    (S.partialVirtualDiagramHom k hΓ d B)

end TauCeti.ImplicitAtlas.Core

/-! ### The absolute virtual cochain complexes -/

namespace TauCeti.ImplicitAtlasWithBoundary

open ImplicitAtlas ImplicitAtlas.Core

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {T' : Finset A → Type u} [∀ I, TopologicalSpace (T' I)] [∀ I, T2Space (T' I)]
  {act' : ∀ I : Finset A, ((α : I) → Γ α) →* (T' I ≃ₜ T' I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d}
  {𝒜' : ImplicitAtlasWithBoundary Γ E ρ T' act' X bd d} (S : 𝒜'.Shrinking 𝒜)
  (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k))

/-- **The map of interval diagrams of absolute partial virtual complexes** of a shrinking of
atlases with boundary, for a finite set `B` of indices: the map of absolute partial complexes
`cone (i_*)^{𝒜'}_IJ ⟶ cone (i_*)^𝒜_IJ` on each interval `I ⊆ J ⊆ B`, which commutes with the
weighted interval arrows. -/
def Shrinking.absolutePartialVirtualDiagramHom (B : Finset A) :
    𝒜'.absolutePartialVirtualDiagram k hΓ B ⟶ 𝒜.absolutePartialVirtualDiagram k hΓ B where
  app x := S.absolutePartialVirtualComplexHom k x.unop.fst.val x.unop.snd.property
  naturality _ _ _ :=
    (S.absolutePartialVirtualComplexHom_comp_absolutePartialVirtualComplexArrow hΓ _ _ _ _).symm

variable {k hΓ}

/-- The component of the map of interval diagrams of absolute partial complexes at an interval
`I ⊆ J` is the map of absolute partial virtual complexes. -/
@[simp]
theorem Shrinking.absolutePartialVirtualDiagramHom_app (B : Finset A)
    (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (S.absolutePartialVirtualDiagramHom k hΓ B).app x =
      S.absolutePartialVirtualComplexHom k x.unop.fst.val x.unop.snd.property :=
  (rfl)

/-- **The maps of interval diagrams of a shrinking commute with the restriction from the relative
to the absolute partial complexes**
(`TauCeti.ImplicitAtlasWithBoundary.partialVirtualDiagramToAbsolute`). -/
@[reassoc]
theorem Shrinking.partialVirtualDiagramHom_comp_partialVirtualDiagramToAbsolute (B : Finset A) :
    S.partialVirtualDiagramHom k hΓ d B ≫ 𝒜.partialVirtualDiagramToAbsolute k hΓ B =
      𝒜'.partialVirtualDiagramToAbsolute k hΓ B ≫ S.absolutePartialVirtualDiagramHom k hΓ B :=
  NatTrans.ext (funext fun x ↦ by
    rw [NatTrans.comp_app, NatTrans.comp_app, Core.Shrinking.partialVirtualDiagramHom_app,
      partialVirtualDiagramToAbsolute_app, partialVirtualDiagramToAbsolute_app,
      absolutePartialVirtualDiagramHom_app]
    exact S.partialVirtualComplexHom_comp_partialVirtualComplexToAbsolute _ _)

variable (k hΓ)

/-- **The map of absolute virtual cochain complexes** `C_vir^{𝒜'}(K; B) ⟶ C_vir^𝒜(K; B)` of a
shrinking `S : 𝒜'.Shrinking 𝒜` of atlases with boundary, for a finite set `B` of indices, as a map
of K-presheaves on `X`: the map of flag totals induced by the maps of the absolute partial virtual
complexes `cone (i_*)^{𝒜'}_IJ(K) ⟶ cone (i_*)^𝒜_IJ(K)`. -/
def absoluteVirtualComplexShrinking (B : Finset A) :
    𝒜'.absoluteVirtualComplex k hΓ B ⟶ 𝒜.absoluteVirtualComplex k hΓ B :=
  TopCat.KPresheaf.intervalDiagramTotalMap _ (S.absolutePartialVirtualDiagramHom k hΓ B)

variable {k hΓ}

/-- The map of absolute virtual cochain complexes of a shrinking is the map of flag totals induced
by the map of interval diagrams of absolute partial virtual complexes. -/
theorem absoluteVirtualComplexShrinking_def (B : Finset A) :
    absoluteVirtualComplexShrinking S k hΓ B =
      TopCat.KPresheaf.intervalDiagramTotalMap _ (S.absolutePartialVirtualDiagramHom k hΓ B) :=
  (rfl)

/-- On a compact set `K`, the map of absolute virtual cochain complexes of a shrinking is the map of
extended totals induced by the maps of the absolute partial complexes of `K`. -/
theorem absoluteVirtualComplexShrinking_app (B : Finset A) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (absoluteVirtualComplexShrinking S k hΓ B).app K =
      HomologicalComplex.extendMap
        (IntervalDiagram.totalMap ((TopCat.KPresheaf.intervalDiagramRestrictionMap
          (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)) (S.absolutePartialVirtualDiagramHom k hΓ B)).app K))
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) := by
  rw [absoluteVirtualComplexShrinking_def]
  exact TopCat.KPresheaf.intervalDiagramTotalMap_app _ _ K

/-- **The maps of virtual cochain complexes of a shrinking commute with the restriction from the
relative to the absolute virtual complex**
(`TauCeti.ImplicitAtlasWithBoundary.virtualComplexToAbsolute`): the map of relative virtual
complexes (`TauCeti.ImplicitAtlas.Core.virtualComplexShrinking`) followed by the restriction for
`𝒜` is the restriction for `𝒜'` followed by the map of absolute virtual complexes. -/
@[reassoc]
theorem virtualComplexShrinking_comp_virtualComplexToAbsolute (B : Finset A) :
    virtualComplexShrinking S.toShrinking k hΓ d B ≫ 𝒜.virtualComplexToAbsolute k hΓ B =
      𝒜'.virtualComplexToAbsolute k hΓ B ≫ absoluteVirtualComplexShrinking S k hΓ B := by
  -- Both composites are maps of flag totals, of the two sides of the square of interval diagrams.
  let N := d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ)
  have h : TopCat.KPresheaf.intervalDiagramTotalMap N (S.partialVirtualDiagramHom k hΓ d B) ≫
        TopCat.KPresheaf.intervalDiagramTotalMap N (𝒜.partialVirtualDiagramToAbsolute k hΓ B) =
      TopCat.KPresheaf.intervalDiagramTotalMap N (𝒜'.partialVirtualDiagramToAbsolute k hΓ B) ≫
        TopCat.KPresheaf.intervalDiagramTotalMap N (S.absolutePartialVirtualDiagramHom k hΓ B) := by
    rw [← TopCat.KPresheaf.intervalDiagramTotalMap_comp,
      ← TopCat.KPresheaf.intervalDiagramTotalMap_comp,
      Shrinking.partialVirtualDiagramHom_comp_partialVirtualDiagramToAbsolute]
  -- The relative and absolute virtual complexes are flag totals only by their exposed definitions,
  -- so the composites are compared as terms rather than rewritten.
  exact (congrArg₂ (· ≫ ·) (virtualComplexShrinking_def S.toShrinking B)
    (𝒜.virtualComplexToAbsolute_eq_intervalDiagramTotalMap k hΓ B)).trans
    (h.trans (congrArg₂ (· ≫ ·)
      (𝒜'.virtualComplexToAbsolute_eq_intervalDiagramTotalMap k hΓ B).symm
      (absoluteVirtualComplexShrinking_def S B).symm))

end TauCeti.ImplicitAtlasWithBoundary

end
