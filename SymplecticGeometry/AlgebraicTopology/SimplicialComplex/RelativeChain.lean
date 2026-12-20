/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.Basic
import SymplecticGeometry.AlgebraicTopology.SimplicialComplex.InducedChainMap

/-!
# Relative ordered simplicial chains of a pair of subcomplexes

Let `K` be a simplicial complex with linearly ordered vertices, and let `M` be a family of faces
closed under taking nonempty subsets (a `PreAbstractSimplicialComplex`), typically a subcomplex
of `K`. The ordered simplicial chains of `K` (Tau Ceti's `TauCeti.orderedSimplicialChainComplex`)
whose support consists of cells of `M` form a subcomplex, since every face of a cell of `M` lies
in `M`. For a second such family `L`, the relative chains of the pair `(M, L)` are the chains
supported on `M` modulo those supported on `L`. When `L ≤ M` these fit in a short exact sequence
of chain complexes `0 → C(L) → C(M) → C(M, L) → 0`, to which Mathlib's long exact sequence in
homology applies.

The families are taken inside one ambient complex `K` rather than made into complexes of their
own: Mathlib's `PreAbstractSimplicialComplex.addSingletons` adds every singleton of the vertex
type, so the pair of complexes it gives would not have the relative homology of the pair of
polyhedra in low degrees.

The chains supported on `M` are a submodule of Mathlib's `Finsupp`, and instance search does
not find Mathlib's `Submodule.addCommGroup` on it, which the quotient by the chains supported
on `L` needs; so this file states that instance for these submodules.

Tau Ceti builds relative cubical singular chains the same way, as a quotient by the chains
supported in a subspace (`TauCeti.NormalizedCubicalChain.supportedIn`,
`TauCeti.RelativeCubicalChain`); this file does the same for ordered simplicial chains, with
the quotient taken inside the chains supported on `M`.

## Main definitions

* `TauCeti.OrderedSimplicialChain.supportedOn K R M n`: the `n`-chains of `K` supported on the
  cells of `M`, as a submodule.
* `TauCeti.orderedSimplicialChainComplexOn K R M`: the chain complex of these chains, with the
  restricted boundary.
* `TauCeti.orderedSimplicialChainComplexOnInclusion`, `TauCeti.orderedSimplicialChainComplexOnι`:
  the inclusions `C(L) ⟶ C(M)` for `L ≤ M`, and `C(M) ⟶ C(K)`.
* `TauCeti.RelativeOrderedSimplicialChain K R M L n`: the relative `n`-chains of the pair
  `(M, L)`, the chains supported on `M` modulo those supported on `L`, with their boundary
  `TauCeti.OrderedSimplicialChain.relativeBoundary`.
* `TauCeti.relativeOrderedSimplicialChainComplex K R M L`: the relative chain complex of the
  pair `(M, L)`.
* `TauCeti.relativeOrderedSimplicialChainComplexπ`: the quotient map `C(M) ⟶ C(M, L)`.
* `TauCeti.relativeOrderedSimplicialChainComplexMap`: the map `C(M, L) ⟶ C(M', L')` for
  `M ≤ M'` and `L ≤ L'`.
* `TauCeti.relativeOrderedSimplicialChainComplexShortComplex`: the short complex
  `C(L) ⟶ C(M) ⟶ C(M, L)`.

## Main results

* `TauCeti.relativeOrderedSimplicialChainComplexShortComplex_shortExact`: for `L ≤ M` the short
  complex `C(L) ⟶ C(M) ⟶ C(M, L)` is short exact.
* `TauCeti.OrderedSimplicialChain.map_inclusion_mem_supportedOn_iff`,
  `TauCeti.OrderedSimplicialChain.map_inclusion_supportedOn`: for `K` inside a larger complex `A`
  and `M` a family of faces of `K`, the inclusion of chains `K → A` (Tau Ceti's
  `TauCeti.OrderedSimplicialChain.map` of the inclusion) keeps and reflects being supported on
  `M`, and its image of the chains of `K` supported on `M` is all chains of `A` supported on `M`.
* `TauCeti.OrderedSimplicialChain.supportedOn_eq_bot`: no nonzero `n`-chain is supported on a
  family without faces of `n + 1` vertices.
* `TauCeti.OrderedSimplicialChain.map_inclusion_injective`: the inclusion of chains `K → A` is
  injective.
* `TauCeti.relativeOrderedSimplicialChainComplex_d_succ_eq_zero`: the differential of `C(M, L)`
  into degree `n` vanishes when `M` has no face of `n + 2` vertices.

## References

* [A. Hatcher, *Algebraic Topology*][Hatcher2002], Section 2.1 (relative groups).
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u v

namespace TauCeti

variable {ι : Type u} [LinearOrder ι] (K : AbstractSimplicialComplex ι)

namespace OrderedSimplicialChain

section Supported

variable (R : Type v) [Semiring R]

/-- The ordered simplicial `n`-chains of `K` supported on the cells that are faces of `M`. -/
def supportedOn (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    Submodule R (OrderedSimplicialChain K R n) :=
  Finsupp.supported R R {c | c.val.val ∈ M}

variable {K R}

omit [LinearOrder ι] in
/-- The chains supported on `M` are `Finsupp.supported` on the cells whose vertex set lies in
`M`. -/
theorem supportedOn_def (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    supportedOn K R M n = Finsupp.supported R R {c | c.val.val ∈ M} :=
  (rfl)

omit [LinearOrder ι] in
/-- A chain is supported on `M` exactly when every cell in its support is a face of `M`. -/
theorem mem_supportedOn_iff {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    {x : OrderedSimplicialChain K R n} :
    x ∈ supportedOn K R M n ↔ ∀ c ∈ x.support, c.val.val ∈ M :=
  Finsupp.mem_supported' R x |>.trans <| by simp [not_imp_comm]

omit [LinearOrder ι] in
/-- A multiple of a cell of `M` is supported on `M`. -/
theorem single_mem_supportedOn {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    {c : AbstractSimplicialComplex.RealizationCell K n} (hc : c.val.val ∈ M) (r : R) :
    single c r ∈ supportedOn K R M n :=
  Finsupp.single_mem_supported R r hc

omit [LinearOrder ι] in
/-- A chain supported on `L` is supported on any `M` containing `L`. -/
theorem supportedOn_mono {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) (n : ℕ) :
    supportedOn K R L n ≤ supportedOn K R M n :=
  Finsupp.supported_mono fun _ hc ↦ h hc

omit [LinearOrder ι] in
/-- Every chain of `K` is supported on a family that contains all faces of `K`. -/
theorem supportedOn_eq_top {M : PreAbstractSimplicialComplex ι}
    (h : K.toPreAbstractSimplicialComplex ≤ M) (n : ℕ) : supportedOn K R M n = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_supportedOn_iff.mpr fun c _ ↦ h c.val.property

omit [LinearOrder ι] in
/-- Only the zero chain is supported on a family with no face of `n + 1` vertices. -/
theorem supportedOn_eq_bot {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    (h : ∀ σ ∈ M, σ.card ≠ n + 1) : supportedOn K R M n = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ (Submodule.mem_bot R).mpr <| Finsupp.support_eq_empty.mp <|
    Finset.eq_empty_of_forall_notMem fun c hc ↦ h _ (mem_supportedOn_iff.mp hx c hc) c.property

omit [LinearOrder ι] in
/-- Only the zero chain is supported on the empty family. -/
@[simp]
theorem supportedOn_bot (n : ℕ) : supportedOn K R ⊥ n = ⊥ :=
  supportedOn_eq_bot fun _ hσ ↦ absurd hσ PreAbstractSimplicialComplex.notMem_bot

omit [LinearOrder ι] in
/-- In positive degree every chain of `addSingletons ι M` is supported on `M`: the singletons
that `addSingletons` adds carry only cells of degree `0`. -/
@[simp]
theorem supportedOn_addSingletons_eq_top (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    supportedOn (PreAbstractSimplicialComplex.addSingletons ι M) R M (n + 1) = ⊤ :=
  eq_top_iff.mpr fun _ _ ↦ mem_supportedOn_iff.mpr fun c _ ↦
    PreAbstractSimplicialComplex.val_val_mem_of_realizationCell_addSingletons c

end Supported

section Boundary

variable (R : Type v) [Ring R]

omit [LinearOrder ι] in
/-- The additive group of the chains supported on `M`, stated for this type so that instance
search finds it: Mathlib's `Submodule.addCommGroup` is not found by unification on a submodule of
`Finsupp`, and the quotients below need it. -/
instance (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    AddCommGroup (supportedOn K R M n) :=
  Submodule.addCommGroup _

variable {K R}

/-- The boundary of a chain supported on a family closed under nonempty subsets is supported on
it. -/
theorem boundary_mem_supportedOn {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    {x : OrderedSimplicialChain K R (n + 1)} (hx : x ∈ supportedOn K R M (n + 1)) :
    boundary R n x ∈ supportedOn K R M n := by
  rw [← x.sum_single, map_finsuppSum]
  refine Submodule.sum_mem _ fun c hc ↦ ?_
  dsimp only
  rw [boundary_single]
  refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (single_mem_supportedOn ?_ _)
  exact (M.isRelLowerSet_faces (mem_supportedOn_iff.mp hx c hc)).2 (c.face_val_subset j)
    ((c.face j).val.val.card_pos.mp (by rw [(c.face j).property]; omega))

/-- The boundary restricted to the chains supported on `M`. -/
def boundaryOn (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    supportedOn K R M (n + 1) →ₗ[R] supportedOn K R M n :=
  (boundary R n).restrict fun _ ↦ boundary_mem_supportedOn

/-- The restricted boundary is the boundary of the underlying chain. -/
@[simp]
theorem coe_boundaryOn_apply (M : PreAbstractSimplicialComplex ι) (n : ℕ)
    (x : supportedOn K R M (n + 1)) : (boundaryOn M n x : OrderedSimplicialChain K R n) =
      boundary R n x :=
  (rfl)

/-- The restricted boundary squares to zero. -/
theorem boundaryOn_comp_boundaryOn (M : PreAbstractSimplicialComplex ι) (n : ℕ) :
    boundaryOn (K := K) (R := R) M n ∘ₗ boundaryOn M (n + 1) = 0 := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  simpa using LinearMap.congr_fun (boundary_boundary (K := K) R n) x

variable (K R) in
/-- The relative ordered simplicial `n`-chains of the pair `(M, L)`: the chains of `K` supported
on `M` modulo those supported on `L`. -/
abbrev _root_.TauCeti.RelativeOrderedSimplicialChain (M L : PreAbstractSimplicialComplex ι)
    (n : ℕ) :=
  supportedOn K R M n ⧸ (supportedOn K R L n).comap (supportedOn K R M n).subtype

/-- The boundary of relative chains, induced by the boundary of chains supported on `M`. -/
def relativeBoundary (M L : PreAbstractSimplicialComplex ι) (n : ℕ) :
    RelativeOrderedSimplicialChain K R M L (n + 1) →ₗ[R] RelativeOrderedSimplicialChain K R M L n :=
  Submodule.mapQ _ _ (boundaryOn M n) fun _ hx ↦ boundary_mem_supportedOn hx

/-- The relative boundary of the class of a chain is the class of its boundary. -/
@[simp]
theorem relativeBoundary_mk (M L : PreAbstractSimplicialComplex ι) (n : ℕ)
    (x : supportedOn K R M (n + 1)) :
    relativeBoundary M L n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (boundaryOn M n x) :=
  (rfl)

/-- The relative boundary squares to zero. -/
theorem relativeBoundary_comp_relativeBoundary (M L : PreAbstractSimplicialComplex ι)
    (n : ℕ) :
    relativeBoundary (K := K) (R := R) M L n ∘ₗ relativeBoundary M L (n + 1) = 0 := by
  refine Submodule.linearMap_qext
    ((supportedOn K R L (n + 2)).comap (supportedOn K R M (n + 2)).subtype)
    (LinearMap.ext fun x ↦ ?_)
  simpa using congrArg (Submodule.Quotient.mk (p := (supportedOn K R L n).comap
    (supportedOn K R M n).subtype))
    (LinearMap.congr_fun (boundaryOn_comp_boundaryOn (K := K) (R := R) M n) x)

end Boundary

section Inclusion

/-! ### Chains supported on `M` in a larger complex -/

variable {R : Type v} [Ring R] {K} {A : AbstractSimplicialComplex ι}
  (h : K.toPreAbstractSimplicialComplex ≤ A.toPreAbstractSimplicialComplex)

/-- Under the inclusion of `K` into a larger complex `A`, a chain of `K` is supported on `M`
exactly when its image is. -/
theorem map_inclusion_mem_supportedOn_iff {M : PreAbstractSimplicialComplex ι} {n : ℕ}
    {x : OrderedSimplicialChain K R n} :
    map R (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) n x ∈ supportedOn A R M n ↔
      x ∈ supportedOn K R M n := by
  rw [mem_supportedOn_iff, mem_supportedOn_iff,
    support_map_of_injective (PreAbstractSimplicialComplex.SimplicialMap.inclusion_injective h),
    Finset.forall_mem_image]
  simp only [AbstractSimplicialComplex.RealizationCell.val_val_map_inclusion]

/-- The inclusion of `K` into a larger complex `A` is injective on chains. -/
theorem map_inclusion_injective (n : ℕ) :
    Function.Injective (map R (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) n) := by
  rw [map_inclusion_eq_lmapDomain]
  exact Finsupp.mapDomain_injective (AbstractSimplicialComplex.RealizationCell.map_injective
    (PreAbstractSimplicialComplex.SimplicialMap.inclusion_injective h))

/-- The chains of a larger complex `A` supported on a family `M` of faces of `K` are the images of
the chains of `K` supported on `M`. -/
theorem map_inclusion_supportedOn {M : PreAbstractSimplicialComplex ι}
    (hM : M ≤ K.toPreAbstractSimplicialComplex) (n : ℕ) :
    (supportedOn K R M n).map (map R (PreAbstractSimplicialComplex.SimplicialMap.inclusion h) n) =
      supportedOn A R M n := by
  rw [map_inclusion_eq_lmapDomain, supportedOn_def, lmapDomain_supported, supportedOn_def]
  congr 1
  ext d
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨c, hc, rfl⟩
    rwa [AbstractSimplicialComplex.RealizationCell.val_val_map_inclusion]
  · intro hd
    exact ⟨⟨⟨d.val.val, hM hd⟩, d.property⟩, hd, AbstractSimplicialComplex.RealizationCell.ext
      (AbstractSimplicialComplex.RealizationCell.val_val_map_inclusion _ h)⟩

end Inclusion

end OrderedSimplicialChain

open OrderedSimplicialChain

variable (R : Type v) [Ring R]

section Absolute

variable (M : PreAbstractSimplicialComplex ι)

/-- The ordered simplicial chain complex of the chains of `K` supported on the faces of `M`. -/
@[expose] def orderedSimplicialChainComplexOn : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (supportedOn K R M n))
    (fun n ↦ ModuleCat.ofHom (boundaryOn M n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, boundaryOn_comp_boundaryOn]
      rfl

variable {K}

/-- The object in degree `n` is the module of `n`-chains supported on `M`. -/
@[simp]
theorem orderedSimplicialChainComplexOn_X (n : ℕ) :
    (orderedSimplicialChainComplexOn K R M).X n = ModuleCat.of R (supportedOn K R M n) :=
  (rfl)

/-- The differential is the boundary restricted to the chains supported on `M`. -/
@[simp]
theorem orderedSimplicialChainComplexOn_d (n : ℕ) :
    (orderedSimplicialChainComplexOn K R M).d (n + 1) n = ModuleCat.ofHom (boundaryOn M n) := by
  simp [orderedSimplicialChainComplexOn]

/-- The inclusion of the chains supported on `L` into those supported on `M`, for `L ≤ M`. -/
def orderedSimplicialChainComplexOnInclusion {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) :
    orderedSimplicialChainComplexOn K R L ⟶ orderedSimplicialChainComplexOn K R M where
  f n := ModuleCat.ofHom (Submodule.inclusion (supportedOn_mono h n))
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [orderedSimplicialChainComplexOn_d, orderedSimplicialChainComplexOn_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun x ↦ Subtype.ext rfl)

/-- In degree `n` the inclusion `C(L) ⟶ C(M)` is `Submodule.inclusion`. -/
@[simp]
theorem orderedSimplicialChainComplexOnInclusion_f {L M : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) (n : ℕ) :
    (orderedSimplicialChainComplexOnInclusion R h).f n =
      ModuleCat.ofHom (Submodule.inclusion (supportedOn_mono (K := K) h n)) :=
  (rfl)

/-- The inclusion of `C(M)` into itself is the identity. -/
@[simp]
theorem orderedSimplicialChainComplexOnInclusion_refl :
    orderedSimplicialChainComplexOnInclusion (K := K) R (le_refl M) = 𝟙 _ := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- Inclusions compose: `C(L) ⟶ C(M) ⟶ C(N)` is `C(L) ⟶ C(N)`. -/
@[reassoc (attr := simp)]
theorem orderedSimplicialChainComplexOnInclusion_comp
    {L M N : PreAbstractSimplicialComplex ι}
    (h : L ≤ M) (h' : M ≤ N) :
    orderedSimplicialChainComplexOnInclusion (K := K) R h ≫
        orderedSimplicialChainComplexOnInclusion R h' =
      orderedSimplicialChainComplexOnInclusion R (h.trans h') := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

instance {L M : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    Mono (orderedSimplicialChainComplexOnInclusion (K := K) R h) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).mpr
    (Submodule.inclusion_injective (supportedOn_mono h n))

/-- The inclusion of the chains supported on `M` into all ordered simplicial chains of `K`. -/
def orderedSimplicialChainComplexOnι :
    orderedSimplicialChainComplexOn K R M ⟶ orderedSimplicialChainComplex K R where
  f n := eqToHom (orderedSimplicialChainComplexOn_X R M n) ≫
    ModuleCat.ofHom (supportedOn K R M n).subtype ≫
      eqToHom (orderedSimplicialChainComplex_X R n).symm
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [orderedSimplicialChainComplex_d, orderedSimplicialChainComplexOn_d]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    simp only [← Category.assoc]
    exact congrArg (· ≫ eqToHom (orderedSimplicialChainComplex_X R j).symm)
      (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))

/-- In degree `n` the inclusion `C(M) ⟶ C(K)` is the inclusion of the submodule of chains supported
on `M`, up to the identifications of the objects with modules of chains. -/
theorem orderedSimplicialChainComplexOnι_f (n : ℕ) :
    (orderedSimplicialChainComplexOnι R M).f n =
      eqToHom (orderedSimplicialChainComplexOn_X R M n) ≫
        ModuleCat.ofHom (supportedOn K R M n).subtype ≫
          eqToHom (orderedSimplicialChainComplex_X R n).symm :=
  (rfl)

/-- The inclusion `C(L) ⟶ C(M)` followed by `C(M) ⟶ C(K)` is `C(L) ⟶ C(K)`. -/
@[reassoc (attr := simp)]
theorem orderedSimplicialChainComplexOnInclusion_comp_ι
    {L : PreAbstractSimplicialComplex ι} (h : L ≤ M) :
    orderedSimplicialChainComplexOnInclusion (K := K) R h ≫ orderedSimplicialChainComplexOnι R M =
      orderedSimplicialChainComplexOnι R L := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, orderedSimplicialChainComplexOnι_f, ← Category.assoc]
  congr 1

instance : Mono (orderedSimplicialChainComplexOnι (K := K) R M) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ by
    have : Mono (eqToHom (orderedSimplicialChainComplexOn_X R M n) ≫
        ModuleCat.ofHom (supportedOn K R M n).subtype) :=
      (ModuleCat.mono_iff_injective _).mpr (Submodule.injective_subtype _)
    rw [orderedSimplicialChainComplexOnι_f, ← Category.assoc]
    exact mono_comp _ _

end Absolute

section Relative

variable (M L : PreAbstractSimplicialComplex ι)

/-- The relative ordered simplicial chain complex of the pair `(M, L)`: in each degree, the chains
of `K` supported on `M` modulo those supported on `L`. -/
@[expose] def relativeOrderedSimplicialChainComplex : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (RelativeOrderedSimplicialChain K R M L n))
    (fun n ↦ ModuleCat.ofHom (relativeBoundary M L n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, relativeBoundary_comp_relativeBoundary]
      rfl

variable {K}

/-- The object in degree `n` is the module of relative `n`-chains of `(M, L)`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplex_X (n : ℕ) :
    (relativeOrderedSimplicialChainComplex K R M L).X n =
      ModuleCat.of R (RelativeOrderedSimplicialChain K R M L n) :=
  (rfl)

/-- The differential is the relative boundary. -/
@[simp]
theorem relativeOrderedSimplicialChainComplex_d (n : ℕ) :
    (relativeOrderedSimplicialChainComplex K R M L).d (n + 1) n =
      ModuleCat.ofHom (relativeBoundary M L n) := by
  simp [relativeOrderedSimplicialChainComplex]

/-- The differential applied to a relative chain is its relative boundary. -/
theorem relativeOrderedSimplicialChainComplex_d_hom_apply (n : ℕ)
    (y : RelativeOrderedSimplicialChain K R M L (n + 1)) :
    ((relativeOrderedSimplicialChainComplex K R M L).d (n + 1) n).hom y =
      relativeBoundary M L n y :=
  congrArg (fun f ↦ ModuleCat.Hom.hom f y) (relativeOrderedSimplicialChainComplex_d R M L n)

/-- The differential of the relative chain complex of `(M, L)` into degree `n` vanishes when `M`
has no face of `n + 2` vertices, since then no nonzero `(n + 1)`-chain is supported on `M`. -/
theorem relativeOrderedSimplicialChainComplex_d_succ_eq_zero {n : ℕ}
    (h : ∀ σ ∈ M, σ.card ≠ n + 2) :
    (relativeOrderedSimplicialChainComplex K R M L).d (n + 1) n = 0 := by
  rw [relativeOrderedSimplicialChainComplex_d]
  refine ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun x ↦ ?_))
  have hx : x = 0 := Subtype.ext <| (Submodule.mem_bot R).mp <|
    supportedOn_eq_bot (K := K) (R := R) (M := M) (n := n + 1) h ▸ x.property
  simp [hx]

/-- The quotient map from the chains supported on `M` to the relative chains of `(M, L)`. -/
def relativeOrderedSimplicialChainComplexπ :
    orderedSimplicialChainComplexOn K R M ⟶ relativeOrderedSimplicialChainComplex K R M L where
  f n := ModuleCat.ofHom (Submodule.mkQ _)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [orderedSimplicialChainComplexOn_d, relativeOrderedSimplicialChainComplex_d]
    exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

/-- In degree `n` the quotient map is `Submodule.mkQ`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexπ_f (n : ℕ) :
    (relativeOrderedSimplicialChainComplexπ (K := K) R M L).f n =
      ModuleCat.ofHom (Submodule.mkQ _) :=
  (rfl)

instance : Epi (relativeOrderedSimplicialChainComplexπ (K := K) R M L) :=
  HomologicalComplex.epi_of_epi_f _ fun _ ↦ (ModuleCat.epi_iff_surjective _).mpr
    (Submodule.mkQ_surjective _)

variable {M L} in
/-- The map of relative chains `C(M, L) ⟶ C(M', L')` induced by the inclusions, for `M ≤ M'` and
`L ≤ L'`. -/
def relativeOrderedSimplicialChainComplexMap {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M ≤ M') (hL : L ≤ L') :
    relativeOrderedSimplicialChainComplex K R M L ⟶
      relativeOrderedSimplicialChainComplex K R M' L' where
  f n := ModuleCat.ofHom (Submodule.mapQ _ _ (Submodule.inclusion (supportedOn_mono hM n))
    fun _ hx ↦ supportedOn_mono hL n hx)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    rw [relativeOrderedSimplicialChainComplex_d, relativeOrderedSimplicialChainComplex_d]
    exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

variable {M L} in
/-- The map of relative chains sends the class of a chain on `M` to its class for `(M', L')`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexMap_f_mk
    {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M ≤ M') (hL : L ≤ L') (n : ℕ) (x : supportedOn K R M n) :
    (relativeOrderedSimplicialChainComplexMap R hM hL).f n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (Submodule.inclusion (supportedOn_mono hM n) x) :=
  (rfl)

/-- The map of relative chains of `(M, L)` to itself is the identity. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexMap_refl :
    relativeOrderedSimplicialChainComplexMap (K := K) R (le_refl M) (le_refl L) = 𝟙 _ := by
  ext n : 1
  exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

variable {M L} in
/-- Maps of relative chains compose. -/
@[reassoc (attr := simp)]
theorem relativeOrderedSimplicialChainComplexMap_comp
    {M' L' M'' L'' : PreAbstractSimplicialComplex ι} (hM : M ≤ M') (hL : L ≤ L')
    (hM' : M' ≤ M'') (hL' : L' ≤ L'') :
    relativeOrderedSimplicialChainComplexMap (K := K) R hM hL ≫
        relativeOrderedSimplicialChainComplexMap R hM' hL' =
      relativeOrderedSimplicialChainComplexMap R (hM.trans hM') (hL.trans hL') := by
  ext n : 1
  exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun _ ↦ rfl))

variable {M L} in
/-- The quotient maps commute with the inclusions and the maps of relative chains. -/
@[reassoc (attr := simp)]
theorem orderedSimplicialChainComplexOnInclusion_comp_π
    {M' L' : PreAbstractSimplicialComplex ι}
    (hM : M ≤ M') (hL : L ≤ L') :
    orderedSimplicialChainComplexOnInclusion (K := K) R hM ≫
        relativeOrderedSimplicialChainComplexπ R M' L' =
      relativeOrderedSimplicialChainComplexπ R M L ≫
        relativeOrderedSimplicialChainComplexMap R hM hL := by
  ext n : 1
  exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)

variable {M L}

/-- The short complex `C(L) ⟶ C(M) ⟶ C(M, L)` of ordered simplicial chain complexes, for
`L ≤ M`. -/
@[expose] def relativeOrderedSimplicialChainComplexShortComplex (h : L ≤ M) :
    ShortComplex (ChainComplex (ModuleCat.{max u v} R) ℕ) :=
  ShortComplex.mk (orderedSimplicialChainComplexOnInclusion (K := K) R h)
    (relativeOrderedSimplicialChainComplexπ R M L) (by
      ext n : 1
      exact ModuleCat.hom_ext (LinearMap.ext fun x ↦
        (Submodule.Quotient.mk_eq_zero _).mpr x.property))

/-- The first map of the short complex is the inclusion `C(L) ⟶ C(M)`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexShortComplex_f (h : L ≤ M) :
    (relativeOrderedSimplicialChainComplexShortComplex (K := K) R h).f =
      orderedSimplicialChainComplexOnInclusion R h :=
  (rfl)

/-- The second map of the short complex is the quotient map `C(M) ⟶ C(M, L)`. -/
@[simp]
theorem relativeOrderedSimplicialChainComplexShortComplex_g (h : L ≤ M) :
    (relativeOrderedSimplicialChainComplexShortComplex (K := K) R h).g =
      relativeOrderedSimplicialChainComplexπ R M L :=
  (rfl)

/-- For `L ≤ M`, the sequence `0 → C(L) → C(M) → C(M, L) → 0` of ordered simplicial chain
complexes is short exact. -/
theorem relativeOrderedSimplicialChainComplexShortComplex_shortExact (h : L ≤ M) :
    (relativeOrderedSimplicialChainComplexShortComplex (K := K) R h).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ModuleCat.shortComplex_shortExact _ (fun x ↦ ⟨fun hx ↦ ?_, ?_⟩)
      (Submodule.inclusion_injective (supportedOn_mono h n)) (Submodule.mkQ_surjective _)
  · exact ⟨⟨_, Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp hx)⟩, rfl⟩
  · rintro ⟨y, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr y.property

end Relative

end TauCeti

end
