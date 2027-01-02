/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Topology.ImplicitAtlas.CellLike.Complex.Basic
import all TauCeti.Topology.ImplicitAtlas.CellLike.Basic
import all TauCeti.Topology.ImplicitAtlas.Shrinking

/-!
# The virtual complex of a closed stratum mapped into the relative virtual complex

Let `σ` be a cell-like stratification of an implicit atlas with boundary `𝒜` on `(X, ∂X)` by a
finite preorder `S`, and `t : S` a stratum. Tau Ceti's `σ.restrictAtlas t` is, by definition, the
restriction of `𝒜` to the subthickening of the closed strata `X_I^≤t`
(`TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification.isSubthickening_preimage_Iic`), over the
closed stratum `X^≤t` of the base, with the same regular loci. Following Pardon [Pardon2016], §6.2,
this file maps the virtual complex of `σ.restrictAtlas t` into the relative virtual complex of
`𝒜`, and shows that these maps are compatible with the inclusions of closed strata.

* `deformationTopInclusion t I hJB`: the inclusion `D^t_(I,J,B) → D_(I,J,B)` of the deformation
  spaces of `σ.restrictAtlas t` in those of `𝒜`, Tau Ceti's
  `TauCeti.ImplicitAtlas.Core.deformationInclusion` for that subthickening. It keeps each point
  (`val_deformationTopInclusion_apply`), is equivariant, is a map of pairs and commutes with the
  comparison maps of deformation spaces. For `s ≤ t`, the inclusion `deformationIicInclusion` of
  nested closed strata followed by it is the inclusion of `s`
  (`deformationTopInclusion_comp_deformationIicInclusion`).
* `partialVirtualComplexTopInclusion t k n I hJB`: for intervals `I ⊆ J ⊆ B`, the map from the
  pushforward along `X^≤t → X` of the partial virtual complex of `σ.restrictAtlas t` to that of
  `𝒜`, given on each compact set by the invariant chains of the map of deformation pairs of
  `deformationTopInclusion t` (`partialVirtualComplexTopInclusion_app`). It is the library's
  `TauCeti.ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion` for that subthickening.
* `partialVirtualDiagramTopInclusion t k hΓ n B`: the map from the pushforward along
  `X^≤t → X` of the interval diagram of partial virtual complexes of `σ.restrictAtlas t` to that
  of `𝒜`. It is the library's `TauCeti.ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion`
  for that subthickening, and its component at each interval is
  `partialVirtualComplexTopInclusion` (`partialVirtualDiagramTopInclusion_app`).
* `virtualComplexTopInclusion t k hΓ n B`: the map of K-presheaves on `X` from the pushforward
  along `X^≤t → X` of the virtual complex `C_vir(−; B)` of `σ.restrictAtlas t` to the relative
  virtual complex `C_vir(− rel ∂; B)` of `𝒜`, both formed with the virtual dimension `n`. It is
  `TauCeti.ImplicitAtlas.Core.virtualComplexPushforwardInclusion` for that subthickening, and it
  is the map of flag totals of `partialVirtualDiagramTopInclusion`
  (`virtualComplexTopInclusion_eq_intervalDiagramTotalMap`). For a stratum `t` with `dim t = d`,
  the virtual dimension `n = d` is that of both `σ.restrictAtlas t` and `𝒜`.
* For `n + m = n'`, the three maps commute with Tau Ceti's reindexings of the virtual dimension,
  those of `σ.restrictAtlas t` pushed forward to `X`: the map formed in dimension `n'` is carried
  to the shift by `-m` of the one formed in dimension `n`
  (`partialVirtualComplexTopInclusion_comp_partialVirtualComplexReindexIso_hom`,
  `partialVirtualDiagramTopInclusion_comp_partialVirtualDiagramReindexIso_hom` and
  `virtualComplexTopInclusion_comp_virtualComplexReindexIso_hom`). The last has no sign, since
  both reindexings of virtual complexes carry the sign `(-1)^(m n)`, which does not depend on the
  atlas. The statements and proofs follow those for the inclusions of closed strata,
  `partialVirtualComplexIicInclusion_comp_pushforward_map_partialVirtualComplexReindexIso_hom`,
  `partialVirtualDiagramIicInclusion_comp_whiskerRight_partialVirtualDiagramReindexIso_hom` and
  `virtualComplexIicInclusion_comp_virtualComplexReindexIso_hom`.
* For `s ≤ t`, the inclusion of closed strata `virtualComplexIicInclusion`
  (`CellLike/Complex/Basic.lean`) followed by the map of `t` is the map of `s`
  (`virtualComplexIicInclusion_comp_virtualComplexTopInclusion`, and in each degree
  `virtualComplexIicInclusion_app_f_comp_virtualComplexTopInclusion_app_f`). It holds already for
  the maps of interval diagrams
  (`partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramTopInclusion`) and of partial
  virtual complexes
  (`partialVirtualComplexIicInclusion_comp_partialVirtualComplexTopInclusion`), as both sides are
  induced by the inclusions of deformation spaces, which send a point to itself.

As in `CellLike/StratumInclusion.lean`, `σ.restrictAtlas t` is Tau Ceti's restriction of `𝒜` to a
subthickening, and shrinking it to its own regular loci gives it back, only by definition. This
file therefore imports with `import all` the modules of Tau Ceti that define `restrictAtlas` and
`ImplicitAtlas.Core.restrictRegLocus`, and the two definitions have no public `_def` lemma. Other
files use the maps of this file through the lemmas above: the `val` lemma of
`deformationTopInclusion`, the components of the maps of partial virtual complexes and of interval
diagrams, the flag total form and the compatibility with the inclusions of closed strata.

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*][Pardon2016], Geom. Topol. 20 (2016), 779–1034, §6.2.
-/

public section

noncomputable section

open CategoryTheory Set Topology Module TopCat

universe u

namespace TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {bd : Set X} {d : ℤ}
  {𝒜 : ImplicitAtlasWithBoundary Γ E ρ T act X bd d} {S : Type*} [Preorder S] [Finite S]
  {dim : S → ℤ} {bdS : LowerSet S} (σ : 𝒜.CellLikeStratification S dim bdS)

section TopInclusion

variable (t : S)

/-- **The inclusion of deformation spaces of a closed stratum in those of the atlas.** For a
stratum `t`, the continuous map `D^t_(I,J,B) → D_(I,J,B)` from the deformation spaces of
`σ.restrictAtlas t` to those of `𝒜`. It is the inclusion of deformation spaces
`TauCeti.ImplicitAtlas.Core.deformationInclusion` of the restriction of `𝒜` to the subthickening of
the closed strata `X_I^≤t`. -/
def deformationTopInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    C((σ.restrictAtlas t).deformationSpace I hJB, 𝒜.deformationSpace I hJB) :=
  -- `σ.restrictAtlas t` is, by definition, Tau Ceti's restriction of `𝒜` to a subthickening, and
  -- shrinking it to its own regular loci gives it back
  ImplicitAtlas.Core.deformationInclusion (𝒜 := 𝒜.toCore)
    (hC := σ.isSubthickening_preimage_Iic t) (hY := σ.preimage_stratum_empty_Iic t)
    (σ.restrictAtlas t).toCore.isRegLocusShrinking_regLocus I hJB

/-- The inclusion of deformation spaces of a closed stratum in those of the atlas is
`(e, t, x) ↦ (e, t, x)`: it sends a point `x` of the thickening of `σ.restrictAtlas t` at `J` to
the same point of the thickening of `𝒜`. -/
@[simp]
theorem val_deformationTopInclusion_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    (σ.deformationTopInclusion t I hJB p).val = (p.val.1, p.val.2.1, (p.val.2.2 : T J)) :=
  ImplicitAtlas.Core.val_deformationInclusion_apply _ p

/-- The inclusion of deformation spaces of a closed stratum in those of the atlas is equivariant
for `Γ_B`. -/
theorem deformationTopInclusion_deformationAction (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (g : (α : B) → Γ α) (p : (σ.restrictAtlas t).deformationSpace I hJB) :
    σ.deformationTopInclusion t I hJB ((σ.restrictAtlas t).deformationAction I hJB g p) =
      𝒜.deformationAction I hJB g (σ.deformationTopInclusion t I hJB p) :=
  ImplicitAtlas.Core.deformationInclusion_deformationAction _ g p

/-- The inclusion of deformation spaces of a closed stratum in those of the atlas maps the
complement of the support of `K' ⊆ X^≤t` into the complement of the support of `K ⊆ X`, when
every point of `X^≤t` in `K` lies in `K'`. -/
theorem mapsTo_deformationTopInclusion_compl_deformationSupport (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) {K' : Set (σ.baseStratum ⁻¹' Iic t)} {K : Set X} (hK : Subtype.val ⁻¹' K ⊆ K') :
    MapsTo (σ.deformationTopInclusion t I hJB) ((σ.restrictAtlas t).deformationSupport I hJB K')ᶜ
      (𝒜.deformationSupport I hJB K)ᶜ :=
  fun p hp hpK ↦ hp (ImplicitAtlas.Core.deformationSupport_mono hK
    ((ImplicitAtlas.Core.deformationInclusion_mem_deformationSupport_iff _ p).1 hpK))

/-- The inclusion of deformation spaces of a closed stratum in those of the atlas commutes with
the comparison maps `D_(I,J,B) × E_(B' \ B) → D_(I',J',B')`
(`TauCeti.ImplicitAtlas.Core.deformationMap`). -/
theorem deformationTopInclusion_deformationMap {I I' J J' B B' : Finset A} (hII' : I ⊆ I')
    (hIJ' : I ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (hBB' : B ⊆ B')
    (p : (σ.restrictAtlas t).deformationSpace I hJB) (e' : (α : ↥(B' \ B)) → E α) :
    σ.deformationTopInclusion t I' (hJ'J.trans (hJB.trans hBB'))
        ((σ.restrictAtlas t).deformationMap hII' hIJ' hJ'J hJB hBB' p e') =
      𝒜.deformationMap hII' hIJ' hJ'J hJB hBB' (σ.deformationTopInclusion t I hJB p) e' :=
  ImplicitAtlas.Core.deformationInclusion_deformationMap _ hII' hIJ' hJ'J hJB hBB' p e'

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ)

/-- **The map of partial virtual complexes from a closed stratum to the atlas.** For a stratum
`t`, intervals `I ⊆ J ⊆ B` and a virtual dimension `n`, the map of K-presheaves on `X` from the
pushforward along `X^≤t → X` of the partial virtual complex `R_IJ` of `σ.restrictAtlas t` to that
of `𝒜`. On a compact set `K ⊆ X` it is the map of invariant relative chains induced by the
inclusion of deformation spaces `deformationTopInclusion t`, through the map of deformation pairs
`TauCeti.ImplicitAtlas.Core.deformationPairPresheafHom` along the proper preimage `K ↦ K ∩ X^≤t`
and the identity (`partialVirtualComplexTopInclusion_app`). It is
`TauCeti.ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion` for the subthickening of
the closed strata `X_I^≤t`. -/
def partialVirtualComplexTopInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas t).partialVirtualComplex k n I hJB) ⟶
    𝒜.partialVirtualComplex k n I hJB :=
  -- as in `deformationTopInclusion`
  ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion (𝒜 := 𝒜.toCore)
    (hC := σ.isSubthickening_preimage_Iic t) (hY := σ.preimage_stratum_empty_Iic t)
    (σ.restrictAtlas t).toCore.isRegLocusShrinking_regLocus
    (isStratification_iff.1 σ.isStratification_baseStratum t) k n I hJB

variable {k n}

/-- The component at `K` of the map of partial virtual complexes from a closed stratum to the
atlas is the map of invariant relative chains induced by the map of deformation pairs of the
inclusion of deformation spaces, from the deformation pair of `K ∩ X^≤t` for `σ.restrictAtlas t`
to that of `K` for `𝒜`. -/
theorem partialVirtualComplexTopInclusion_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) :
    (σ.partialVirtualComplexTopInclusion t k n I hJB).app K =
      (ImplicitAtlas.invariantChainsFunctor ρ k B _).map
        ((ImplicitAtlas.Core.deformationPairPresheafHom
          (TopologicalSpace.Compacts.properPreimageOrderHom
            (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal)
          OrderHom.id I hJB (σ.deformationTopInclusion t I hJB)
          (σ.deformationTopInclusion_deformationAction t I hJB)
          fun _ ↦ σ.mapsTo_deformationTopInclusion_compl_deformationSupport t I hJB
            fun _ hx ↦ by simpa using hx).app K) :=
  -- `σ.restrictAtlas t` and `deformationTopInclusion` are Tau Ceti's restriction of `𝒜` and its
  -- inclusion of deformation spaces only by definition, which cannot be stated publicly (see the
  -- module docstring), so `rw` cannot match them and the two lemmas are applied as terms
  (congrArg (NatTrans.app · K)
    (ImplicitAtlas.Core.partialVirtualComplexPushforwardInclusion_def _ I hJB)).trans
    (Functor.whiskerRight_app _ _ K)

variable (k n) (B : Finset A)

/-- **The map of interval diagrams from a closed stratum to the atlas.** For a stratum `t`, a
finite set `B` of indices and a virtual dimension `n`, the map from the pushforward along
`X^≤t → X` of the interval diagram of partial virtual complexes of `σ.restrictAtlas t` to that of
`𝒜`: on each interval `I ⊆ J ⊆ B`, the map of invariant relative chains induced by the inclusion
of the deformation spaces of `σ.restrictAtlas t` in those of `𝒜`. It is
`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion` for the subthickening of the
closed strata `X_I^≤t`. -/
def partialVirtualDiagramTopInclusion :
    (σ.restrictAtlas t).partialVirtualDiagram k hΓ n B ⋙
        KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal ⟶
      𝒜.partialVirtualDiagram k hΓ n B :=
  -- `σ.restrictAtlas t` is, by definition, Tau Ceti's restriction of `𝒜` to a subthickening, and
  -- shrinking it to its own regular loci gives it back
  ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion (𝒜 := 𝒜.toCore)
    (hC := σ.isSubthickening_preimage_Iic t) (hY := σ.preimage_stratum_empty_Iic t)
    (σ.restrictAtlas t).toCore.isRegLocusShrinking_regLocus
    (isStratification_iff.1 σ.isStratification_baseStratum t) k hΓ n B

variable {k hΓ n B} in
-- Not `@[simp]`, for the reason given at `TauCeti.ImplicitAtlas.Core.Shrinking.
-- partialVirtualDiagramHom_app`.
/-- The component at an interval `I ⊆ J` of the map of interval diagrams from a closed stratum to
the atlas is the map of partial virtual complexes `partialVirtualComplexTopInclusion`. -/
theorem partialVirtualDiagramTopInclusion_app (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    Eq (α := (KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).obj
        ((σ.restrictAtlas t).partialVirtualComplex k n x.unop.fst.val x.unop.snd.property) ⟶
      𝒜.partialVirtualComplex k n x.unop.fst.val x.unop.snd.property)
      ((σ.partialVirtualDiagramTopInclusion t k hΓ n B).app x)
      (σ.partialVirtualComplexTopInclusion t k n x.unop.fst.val x.unop.snd.property) := by
  -- both maps are the library's constructions for Tau Ceti's restriction of `𝒜`, which is
  -- `σ.restrictAtlas t` only by definition (see the module docstring)
  rw [partialVirtualDiagramTopInclusion, partialVirtualComplexTopInclusion]
  exact ImplicitAtlas.Core.partialVirtualDiagramPushforwardInclusion_app _ B x

/-- **The map from the virtual complex of a closed stratum to the relative virtual complex.** For
a stratum `t`, a finite set `B` of indices and a virtual dimension `n`, the map of K-presheaves of
cochain complexes on `X` from the pushforward along `X^≤t → X` of the virtual complex
`C_vir(−; B)` of `σ.restrictAtlas t` to the relative virtual complex `C_vir(− rel ∂; B)` of `𝒜`,
both formed with the virtual dimension `n`. It is
`TauCeti.ImplicitAtlas.Core.virtualComplexPushforwardInclusion` for the subthickening of the
closed strata `X_I^≤t`: the identification of the pushforward of the flag total with the flag
total of the pushed-forward diagram, followed by the map of flag totals of
`partialVirtualDiagramTopInclusion` (`virtualComplexTopInclusion_eq_intervalDiagramTotalMap`). -/
def virtualComplexTopInclusion :
    (KPresheaf.pushforward
        (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
        (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal).obj
      ((σ.restrictAtlas t).virtualComplex k hΓ n B) ⟶
    𝒜.virtualComplex k hΓ n B :=
  -- as in `partialVirtualDiagramTopInclusion`
  ImplicitAtlas.Core.virtualComplexPushforwardInclusion (𝒜 := 𝒜.toCore)
    (hC := σ.isSubthickening_preimage_Iic t) (hY := σ.preimage_stratum_empty_Iic t)
    (σ.restrictAtlas t).toCore.isRegLocusShrinking_regLocus
    (isStratification_iff.1 σ.isStratification_baseStratum t) k hΓ n B

/-- **The map from a closed stratum to the atlas as a map of flag totals.** The map
`virtualComplexTopInclusion t k hΓ n B` is the inverse of the identification of the flag total of
the pushed-forward interval diagram of `σ.restrictAtlas t` with the pushforward of its flag total
(`TopCat.KPresheaf.intervalDiagramTotalPushforwardIso`), followed by the map of flag totals of
`partialVirtualDiagramTopInclusion t k hΓ n B`. -/
theorem virtualComplexTopInclusion_eq_intervalDiagramTotalMap :
    σ.virtualComplexTopInclusion t k hΓ n B =
      (KPresheaf.intervalDiagramTotalPushforwardIso
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal
          ((σ.restrictAtlas t).partialVirtualDiagram k hΓ n B)
          (n + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))).inv ≫
        KPresheaf.intervalDiagramTotalMap _ (σ.partialVirtualDiagramTopInclusion t k hΓ n B) :=
  ImplicitAtlas.Core.virtualComplexPushforwardInclusion_def _ B

variable {k}

/-- **The map of partial virtual complexes from a closed stratum to the atlas commutes with the
reindexing along the virtual dimension**: for `n + m = n'`, the reindexings `R_IJ^(n') ≅ R_IJ^n[-m]`
of `σ.restrictAtlas t`, pushed forward to `X`, and of `𝒜`
(`TauCeti.ImplicitAtlas.Core.partialVirtualComplexReindexIso`) carry the map formed in dimension
`n'` to the shift by `-m` of the one formed in dimension `n`. -/
@[reassoc]
theorem partialVirtualComplexTopInclusion_comp_partialVirtualComplexReindexIso_hom
    (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) {n n' : ℤ} (m : ℤ) (hn : n + m = n') :
    σ.partialVirtualComplexTopInclusion t k n' I hJB ≫
        (𝒜.partialVirtualComplexReindexIso k I hJB m hn).hom =
      (KPresheaf.pushforward
          (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
          (isStratification_iff.1 σ.isStratification_baseStratum t
            |>.isProperMap_ofHom_subtypeVal)).map
          ((σ.restrictAtlas t).partialVirtualComplexReindexIso k I hJB m hn).hom ≫
        Functor.whiskerRight (σ.partialVirtualComplexTopInclusion t k n I hJB)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-m)) := by
  ext K : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, KPresheaf.pushforward_map_app,
    Functor.whiskerRight_app, partialVirtualComplexTopInclusion_app,
    partialVirtualComplexTopInclusion_app, ← Functor.whiskerRight_app, ← Functor.whiskerRight_app]
  -- the map of deformation pairs of the inclusion, for the proper preimage and the identity
  open ImplicitAtlas.Core in
  exact whiskerRight_deformationPairPresheafHom_app_comp_partialVirtualComplexReindexIso_hom_app
    (φ₁ := TopologicalSpace.Compacts.properPreimageOrderHom
      (isStratification_iff.1 σ.isStratification_baseStratum t).isProperMap_ofHom_subtypeVal)
    (φ₂ := OrderHom.id) k I hJB _ _ _ m hn K

variable {hΓ}

/-- **The map of interval diagrams from a closed stratum to the atlas commutes with the reindexing
along the virtual dimension**: for `n + m = n'`, the reindexings of the interval diagrams of
`σ.restrictAtlas t`, pushed forward to `X`, and of `𝒜`
(`TauCeti.ImplicitAtlas.Core.partialVirtualDiagramReindexIso`) carry the map formed in dimension
`n'` to the shift by `-m` of the one formed in dimension `n`. -/
@[reassoc]
theorem partialVirtualDiagramTopInclusion_comp_partialVirtualDiagramReindexIso_hom {n n' : ℤ}
    (m : ℤ) (hn : n + m = n') :
    σ.partialVirtualDiagramTopInclusion t k hΓ n' B ≫
        (𝒜.partialVirtualDiagramReindexIso k hΓ B m hn).hom =
      Functor.whiskerRight ((σ.restrictAtlas t).partialVirtualDiagramReindexIso k hΓ B m hn).hom
          (KPresheaf.pushforward
            (TopCat.ofHom (ContinuousMap.subtypeVal (σ.baseStratum ⁻¹' Iic t)))
            (isStratification_iff.1 σ.isStratification_baseStratum t
              |>.isProperMap_ofHom_subtypeVal)) ≫
        Functor.whiskerRight (σ.partialVirtualDiagramTopInclusion t k hΓ n B)
          ((Functor.whiskeringRight _ _ _).obj
            (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-m))) := by
  ext x : 2
  rw [NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerRight_app,
    Functor.whiskeringRight_obj_map, partialVirtualDiagramTopInclusion_app,
    partialVirtualDiagramTopInclusion_app,
    ImplicitAtlas.Core.partialVirtualDiagramReindexIso_hom_app,
    ImplicitAtlas.Core.partialVirtualDiagramReindexIso_hom_app]
  exact σ.partialVirtualComplexTopInclusion_comp_partialVirtualComplexReindexIso_hom t _ _ m hn

open KPresheaf in
/-- **The map from a closed stratum to the atlas commutes with the reindexing.** For
`n + m = n'`, the map `virtualComplexTopInclusion t` in the virtual dimension `n'`, followed by
Tau Ceti's reindexing `virtualComplexReindexIso` of `𝒜` from `n'` to `n`, is the pushforward of the
reindexing of `σ.restrictAtlas t` followed by the shift by `-m` of the map in the virtual dimension
`n`. There is no sign: both reindexings carry the same sign `(-1)^(m n)`
(`TauCeti.ImplicitAtlas.Core.virtualComplexReindexIso_hom_eq`). -/
@[reassoc]
theorem virtualComplexTopInclusion_comp_virtualComplexReindexIso_hom {n n' : ℤ} (m : ℤ)
    (hn : n + m = n') :
    σ.virtualComplexTopInclusion t k hΓ n' B ≫ (𝒜.virtualComplexReindexIso k hΓ B m hn).hom =
      (pushforward _ _).map ((σ.restrictAtlas t).virtualComplexReindexIso k hΓ B m hn).hom ≫
        Functor.whiskerRight (σ.virtualComplexTopInclusion t k hΓ n B)
          (shiftFunctor (CochainComplex (ModuleCat.{u} k) ℤ) (-m)) := by
  -- the sign `(-1)^(m n)` of both reindexings, moved out of the pushforward; stated for arbitrary
  -- K-presheaves, so that the virtual complexes are matched with flag totals by unification
  have key : ∀ {Y Z : TopCat.{u}} (f : Y ⟶ Z) (pf : IsProperMap f)
      {P P' : KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Y}
      {Q Q' : KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) Z}
      (a : (pushforward f pf).obj P ⟶ Q) (x : Q ⟶ Q') (y : P ⟶ P')
      (b : (pushforward f pf).obj P' ⟶ Q') (c : ℤˣ),
      a ≫ x = (pushforward f pf).map y ≫ b → a ≫ (c • x) = (pushforward f pf).map (c • y) ≫ b := by
    intro _ _ _ _ _ _ _ _ a x y b c H
    rw [Units.smul_def, Units.smul_def, pushforward_map_smul, Preadditive.comp_zsmul,
      Preadditive.zsmul_comp, H]
  rw [virtualComplexTopInclusion_eq_intervalDiagramTotalMap,
    virtualComplexTopInclusion_eq_intervalDiagramTotalMap,
    ImplicitAtlas.Core.virtualComplexReindexIso_hom_eq,
    ImplicitAtlas.Core.virtualComplexReindexIso_hom_eq]
  exact key _ _ _ _ _ _ _
    ((Category.assoc _ _ _).trans
      (intervalDiagramTotalPushforwardIso_inv_comp_intervalDiagramTotalMap_comp_shiftIso_hom m _
        (σ.partialVirtualDiagramTopInclusion_comp_partialVirtualDiagramReindexIso_hom t B m hn)))

end TopInclusion

section IicInclusion

variable {s t : S} (h : s ≤ t)

/-- For `s ≤ t`, applying the inclusion of deformation spaces of nested closed strata and then the
inclusion of those of `t` in those of the atlas to a point gives its image under the inclusion of
those of `s`. -/
@[simp]
theorem deformationTopInclusion_deformationIicInclusion (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) (p : (σ.restrictAtlas s).deformationSpace I hJB) :
    σ.deformationTopInclusion t I hJB (σ.deformationIicInclusion h I hJB p) =
      σ.deformationTopInclusion s I hJB p :=
  Subtype.ext (by simp)

/-- For `s ≤ t`, the inclusion of deformation spaces of nested closed strata followed by the
inclusion of those of `t` in those of the atlas is the inclusion of those of `s`. -/
theorem deformationTopInclusion_comp_deformationIicInclusion (I : Finset A) {J B : Finset A}
    (hJB : J ⊆ B) :
    (σ.deformationTopInclusion t I hJB).comp (σ.deformationIicInclusion h I hJB) =
      σ.deformationTopInclusion s I hJB :=
  ContinuousMap.ext (σ.deformationTopInclusion_deformationIicInclusion h I hJB)

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (n : ℤ)

/-- **The maps of partial virtual complexes from closed strata to the atlas are compatible with
the inclusions of closed strata.** For `s ≤ t` and intervals `I ⊆ J ⊆ B`, the inclusion of partial
virtual complexes `partialVirtualComplexIicInclusion h` followed by
`partialVirtualComplexTopInclusion t` is `partialVirtualComplexTopInclusion s`. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexIicInclusion_comp_partialVirtualComplexTopInclusion (I : Finset A)
    {J B : Finset A} (hJB : J ⊆ B) :
    σ.partialVirtualComplexIicInclusion h k n I hJB ≫
        σ.partialVirtualComplexTopInclusion t k n I hJB =
      σ.partialVirtualComplexTopInclusion s k n I hJB := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [NatTrans.comp_app, partialVirtualComplexIicInclusion_app,
    partialVirtualComplexTopInclusion_app, partialVirtualComplexTopInclusion_app]
  -- both sides are the invariant chains of maps of deformation pairs, and the inclusions of
  -- deformation spaces compose
  exact (Functor.map_comp _ _ _).symm.trans
    (congrArg (ImplicitAtlas.invariantChainsFunctor ρ k B _).map
      ((NatTrans.comp_app _ _ _).symm.trans (NatTrans.congr_app
        (ImplicitAtlas.Core.deformationPairPresheafHom_comp_deformationPairPresheafHom_of_comp_eq
          (σ.deformationTopInclusion_comp_deformationIicInclusion h I hJB)) K)))

variable (B : Finset A)

/-- **The maps of interval diagrams from closed strata to the atlas are compatible with the
inclusions of closed strata.** For `s ≤ t`, the map of pushed-forward interval diagrams
`partialVirtualDiagramIicInclusion h` followed by `partialVirtualDiagramTopInclusion t` is
`partialVirtualDiagramTopInclusion s`. -/
@[reassoc (attr := simp)]
theorem partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramTopInclusion :
    σ.partialVirtualDiagramIicInclusion h k hΓ n B ≫
        σ.partialVirtualDiagramTopInclusion t k hΓ n B =
      σ.partialVirtualDiagramTopInclusion s k hΓ n B := by
  refine NatTrans.ext (funext fun x ↦ ?_)
  rw [NatTrans.comp_app, partialVirtualDiagramIicInclusion_app,
    partialVirtualDiagramTopInclusion_app, partialVirtualDiagramTopInclusion_app]
  exact σ.partialVirtualComplexIicInclusion_comp_partialVirtualComplexTopInclusion h _ _ _ _

/-- **The maps from closed strata to the atlas are compatible with the inclusions of closed
strata.** For `s ≤ t`, the inclusion of closed strata `virtualComplexIicInclusion h` followed by
the map `virtualComplexTopInclusion t` of the virtual complex of `σ.restrictAtlas t` to the relative
virtual complex of `𝒜` is the map `virtualComplexTopInclusion s`. -/
@[reassoc (attr := simp)]
theorem virtualComplexIicInclusion_comp_virtualComplexTopInclusion :
    σ.virtualComplexIicInclusion h k hΓ n B ≫ σ.virtualComplexTopInclusion t k hΓ n B =
      σ.virtualComplexTopInclusion s k hΓ n B := by
  rw [virtualComplexIicInclusion_def, virtualComplexTopInclusion_eq_intervalDiagramTotalMap,
    virtualComplexTopInclusion_eq_intervalDiagramTotalMap,
    KPresheaf.intervalDiagramTotalPushforwardMap_def,
    ← σ.partialVirtualDiagramIicInclusion_comp_partialVirtualDiagramTopInclusion h k hΓ n B,
    KPresheaf.intervalDiagramTotalMap_comp]
  -- the source of the map of `t` is the pushforward of the flag total only by definition, so
  -- `rw` cannot reassociate the composite, and it is done by unification
  have key : ∀ {a b c c' e : KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)}
      (x : a ⟶ b) (y : b ⟶ c) (j : c ≅ c') (w : c ⟶ e), (x ≫ y ≫ j.hom) ≫ j.inv ≫ w = x ≫ y ≫ w :=
    fun _ _ _ _ ↦ by simp
  exact key _ _ _ _

/-- **The compatibility of the maps from closed strata to the atlas, in each degree.** For
`s ≤ t`, a compact set `K ⊆ X` and a degree `q`, the component of the inclusion of closed strata
`virtualComplexIicInclusion h` followed by that of `virtualComplexTopInclusion t` is the component
of `virtualComplexTopInclusion s`. -/
@[reassoc (attr := simp)]
theorem virtualComplexIicInclusion_app_f_comp_virtualComplexTopInclusion_app_f
    (K : (TopologicalSpace.Compacts (TopCat.of X))ᵒᵖ) (q : ℤ) :
    ((σ.virtualComplexIicInclusion h k hΓ n B).app K).f q ≫
        ((σ.virtualComplexTopInclusion t k hΓ n B).app K).f q =
      ((σ.virtualComplexTopInclusion s k hΓ n B).app K).f q := by
  rw [← HomologicalComplex.comp_f, ← NatTrans.comp_app,
    virtualComplexIicInclusion_comp_virtualComplexTopInclusion]

end IicInclusion

end TauCeti.ImplicitAtlasWithBoundary.CellLikeStratification

end
