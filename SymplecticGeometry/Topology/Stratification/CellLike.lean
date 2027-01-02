/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Topology.Stratification.CellLike
import SymplecticGeometry.Topology.Stratification.ManifoldBoundaryPair
import TauCeti.Topology.Stratification.Dimension

/-!
# Strata of codimension one and two in a cell-like stratification

Let `σ : X → S` be a stratification by a finite poset, cell-like on a part `U` of `X` with
dimension function `dim` (`TauCeti.IsCellLikeOn`, Pardon, Definition 6.1.2).

* **Empty strata.** The closed stratum `U ∩ X^≤s` is empty as soon as the stratum `U ∩ σ⁻¹{s}`
  is, since the interior `U ∩ σ⁻¹{s}` of a manifold with boundary is dense in it
  (`TauCeti.IsCellLikeOn.inter_preimage_singleton_nonempty_iff`).
* **The diamond property.** If `x ∈ U` and `σ x < u` with `dim u = dim (σ x) + 2`, then exactly
  two strata `t` lie strictly between `σ x` and `u`
  (`TauCeti.IsCellLikeOn.ncard_Ioo_eq_two`), and each has dimension `dim (σ x) + 1`
  (`TauCeti.IsCellLikeOn.dim_eq_add_one_of_mem_Ioo`), so neither lies below the other
  (`TauCeti.IsCellLikeOn.not_le_of_mem_Ioo`, which holds for a preorder too;
  `TauCeti.IsCellLikeOn.exists_Ioo_eq_pair` gives the two explicitly).

The dimension half of the diamond property holds for a preorder `S` too, as Tau Ceti allows. In
a preorder the stratum of `s` may be empty even where its closed stratum meets `U`; but some point
of `U` lies in a stratum equivalent to `s` (`TauCeti.IsCellLikeOn.exists_mem_antisymmRel_of_le`),
and one does in every neighbourhood within `U` of a point of `U` in the closed stratum
(`TauCeti.IsCellLikeOn.exists_mem_antisymmRel_of_le_of_mem_nhdsWithin`); equivalent strata
whose closed stratum meets `U` have the same dimension, by invariance of dimension
(`TauCeti.IsCellLikeOn.dim_eq_of_antisymmRel`); so if `dim t ≤ dim t'`, the closed
stratum of `t'` meets `U` and `t` does not lie below `t'`, then `t'` does not lie below `t`
either (`TauCeti.IsCellLikeOn.not_le_of_dim_le`). The counting half for a preorder,
up to equivalence, is in `SymplecticGeometry/Topology/Stratification/Antisymmetrization.lean`.

For the count, restrict `σ` to the boundary `X^<u` of the closed stratum of `u`, stratified by
`Iio u` (`TauCeti.IsCellLikeOn.restrictPreimage`). This boundary is a manifold of dimension
`dim u - 1` without boundary
(`TauCeti.IsCellLikeOn.isManifoldBoundaryPair_preimage_Iio`, from
`TauCeti.IsManifoldBoundaryPair.boundary`), in which the stratum of `x`
has codimension one, so Tau Ceti's `TauCeti.IsCellLikeOn.ncard_Ioi_eq_two` (Pardon, Lemma 6.1.5)
counts the strata above it. The same statements hold for a cell-like stratification of the whole
space (`TauCeti.IsCellLike.ncard_Ioo_eq_two` and its companions).

**Codimension one near an interior point.** For a stratification cell-like on a manifold with
boundary `(U, B)` of dimension `n` and a point `x ∈ U \ B` in the closed stratum of `s`, the
stratum of `s` has a point of `U` off `B`
(`TauCeti.IsCellLikeOn.exists_mem_preimage_singleton_notMem`); so if `dim s = n - 1`, exactly two
strata lie above `s` (`TauCeti.IsCellLikeOn.ncard_Ioi_eq_two_of_le`), and each has dimension `n`
(`TauCeti.IsCellLikeOn.dim_eq_of_le_of_lt`), which holds for a preorder `S` and any `x ∈ U`;
so if a stratum above `s` does not lie below another one, the second does not lie below the
first either (`TauCeti.IsCellLikeOn.not_le_of_lt_of_dim_add_one_eq`).
Each has a companion for a cell-like stratification of the whole space, under
`TauCeti.IsCellLike`. For such a stratification of a manifold with
boundary of dimension `n`, the closed stratum of a point whose stratum has dimension `n` is a
neighbourhood of that point (`TauCeti.IsCellLike.preimage_Iic_mem_nhds_of_dim_eq`), by Tau Ceti's
`TauCeti.IsCellLikeOn.dim_eq_iff_preimage_singleton_mem_nhdsWithin`. Every point lies in the
closed stratum of some stratum of dimension `n` (`TauCeti.IsCellLike.exists_le_and_dim_eq`): a
stratum maximal among those above the stratum of the point has an open preimage, that of the
upper set it generates, so it has dimension `n` by the same lemma of Tau Ceti.

**Boundary faces.** Call a stratum of dimension `n - 1` with a point in `B` a boundary face (the
strata of Pardon's `∂S`), for a stratification by a finite poset cell-like on a manifold with
boundary `(U, B)` of dimension `n`.

* The points of `U` in one stratum of dimension `n - 1` all lie in `B` or all lie off it
  (`TauCeti.IsCellLikeOn.mem_iff_mem_of_dim_add_one_eq`), since Tau Ceti counts one stratum above
  such a point in `B` (`TauCeti.IsCellLikeOn.ncard_Ioi_eq_one`) and two above one off `B`.
* The closed stratum of a boundary face lies in `B`
  (`TauCeti.IsCellLikeOn.inter_preimage_Iic_subset_of_mem`), so no point of `U` off `B` lies in it
  (`TauCeti.IsCellLikeOn.not_le_of_notMem`). Conversely every point of `B` lies in the closed
  stratum of a boundary face (`TauCeti.IsCellLikeOn.exists_mem_le_of_mem`): otherwise a point of
  `B` whose stratum is maximal among the uncovered ones has a neighbourhood in `B` inside its
  closed stratum, whose dimension is then at least `dim B = n - 1`
  (`TauCeti.IsManifoldBoundaryPair.le_of_mem_nhdsWithin`).
* So `B` is the part of `U` over the lower closure of the boundary faces
  (`TauCeti.IsCellLikeOn.inter_preimage_lowerClosure_eq`), a manifold of dimension `n - 1` without
  boundary (`TauCeti.IsCellLikeOn.isManifoldBoundaryPair_preimage_lowerClosure`), cell-like
  stratified by that lower set (`TauCeti.IsCellLikeOn.restrictPreimage`). Counting there, a
  point of `B` in a stratum of dimension `n - 2` lies below exactly two boundary faces
  (`TauCeti.IsCellLikeOn.ncard_setOfPred_lt_dim_add_one_eq_mem_eq_two`).

These are the facts on boundary faces that Pardon uses in Lemma 6.1.5 and in the proof of
Proposition 6.2.3. Each has a companion under `TauCeti.IsCellLike`. The stratification also gives
open preimages of upper sets (`TauCeti.IsStratification.isOpen_preimage`); conversely, a map to
any poset with open upper preimages `X^≥s` is a stratification
(`TauCeti.IsStratification.of_isOpen_preimage_Ici`). So for a finite poset Tau Ceti's notion
agrees with that of Pardon, Definition 6.1.1 (`TauCeti.isStratification_iff_isOpen_preimage_Ici`).

## References

* [J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Section 6.1, Definition 6.1.1, Lemma 6.1.5,
  and the proof of Proposition 6.2.3][Pardon2016]
-/

public section

open Set Topology

namespace TauCeti

variable {X S : Type*} [TopologicalSpace X] {σ : X → S}

section Preorder

variable [Preorder S]

/-- For a stratification by a finite preorder, the preimage of every upper set is open: its
complement is the preimage of a lower set. -/
theorem IsStratification.isOpen_preimage [Finite S] (hσ : IsStratification σ) {L : Set S}
    (hL : IsUpperSet L) : IsOpen (σ ⁻¹' L) := by
  simpa using (hσ.isClosed_preimage hL.compl).isOpen_compl

/-- A map to any preorder whose upper preimages `X^≥s = σ⁻¹(Ici s)` are all open is a
stratification: the complement of the closed stratum `X^≤s` is the union of the open sets
`X^≥t` over the `t` not below `s`. -/
theorem IsStratification.of_isOpen_preimage_Ici (h : ∀ s, IsOpen (σ ⁻¹' Ici s)) :
    IsStratification σ := by
  refine isStratification_iff.2 fun s ↦ ?_
  have : (σ ⁻¹' Iic s)ᶜ = ⋃ t ∈ {t | ¬t ≤ s}, σ ⁻¹' Ici t := by
    ext x
    simp only [mem_compl_iff, mem_preimage, mem_Iic, mem_iUnion₂, mem_ofPred_eq, mem_Ici]
    exact ⟨fun hx ↦ ⟨σ x, hx, le_rfl⟩, fun ⟨t, hts, htx⟩ hxs ↦ hts (htx.trans hxs)⟩
  rw [← isOpen_compl_iff, this]
  exact isOpen_biUnion fun t _ ↦ h t

/-- A map to a finite preorder is a stratification, every closed stratum `X^≤s` being closed,
if and only if every upper preimage `X^≥s = σ⁻¹(Ici s)` is open, which is how Pardon,
Definition 6.1.1, states it. Finiteness is used only to show that a stratification has open upper
preimages; the converse holds for every preorder
(`TauCeti.IsStratification.of_isOpen_preimage_Ici`). -/
theorem isStratification_iff_isOpen_preimage_Ici [Finite S] :
    IsStratification σ ↔ ∀ s, IsOpen (σ ⁻¹' Ici s) :=
  ⟨fun hσ s ↦ hσ.isOpen_preimage (IsUpperSet.Ici s), IsStratification.of_isOpen_preimage_Ici⟩

/-- For a stratification by a finite preorder, the points whose stratum is at least `s` form a
neighbourhood of each of them. -/
theorem IsStratification.preimage_Ici_mem_nhds [Finite S] (hσ : IsStratification σ) {s : S}
    {x : X} (hx : s ≤ σ x) : σ ⁻¹' Ici s ∈ 𝓝 x :=
  (hσ.isOpen_preimage (IsUpperSet.Ici s)).mem_nhds hx

namespace IsCellLikeOn

variable {U : Set X} {dim : S → ℤ} {x : X} {t t' u : S}

/-- In a cell-like stratification by a preorder on `U`, if the closed stratum of `s` contains a
point `x ∈ U`, then every neighbourhood of `x` within `U` contains a point of `U` in a stratum
equivalent to `s`. -/
theorem exists_mem_antisymmRel_of_le_of_mem_nhdsWithin (h : IsCellLikeOn σ U dim)
    (hx : x ∈ U) {O : Set X} (hO : O ∈ 𝓝[U] x) {s : S} (hs : σ x ≤ s) :
    ∃ z ∈ U ∩ O, AntisymmRel (· ≤ ·) (σ z) s := by
  -- The part of the closed stratum off its boundary `X^<s` is dense in it.
  obtain ⟨O', hO', hxO', hO'O⟩ := mem_nhdsWithin.1 hO
  obtain ⟨z, ⟨hzO, hzU, hzs⟩, hz⟩ :=
    (isCellLikeOn_iff.1 h s).inter_diff_nonempty ⟨hx, hs⟩ hO' hxO'
  exact ⟨z, ⟨hzU, hO'O ⟨hzO, hzU⟩⟩, mem_Iic.1 hzs,
    not_lt_iff_le_imp_ge.1 (fun hlt ↦ hz ⟨hzU, hlt⟩) hzs⟩

/-- In a cell-like stratification by a preorder on `U`, if the closed stratum of `s` contains a
point of `U`, then some point of `U` lies in a stratum equivalent to `s`. For a poset this gives
`TauCeti.IsCellLikeOn.inter_preimage_singleton_nonempty_iff`; in a preorder the stratum of `s`
itself may be empty. -/
theorem exists_mem_antisymmRel_of_le (h : IsCellLikeOn σ U dim) (hx : x ∈ U) {s : S}
    (hs : σ x ≤ s) : ∃ z ∈ U, AntisymmRel (· ≤ ·) (σ z) s := by
  obtain ⟨z, ⟨hzU, -⟩, hz⟩ := h.exists_mem_antisymmRel_of_le_of_mem_nhdsWithin hx
    Filter.univ_mem hs
  exact ⟨z, hzU, hz⟩

/-- In a stratification by a preorder, cell-like on `U` for `dim`, two equivalent strata `r` and
`r'` (`r ≤ r'` and `r' ≤ r`) have the same dimension as soon as their common closed stratum
meets `U`. -/
theorem dim_eq_of_antisymmRel (h : IsCellLikeOn σ U dim) (hx : x ∈ U) {r r' : S}
    (hxr : σ x ≤ r) (hr : AntisymmRel (· ≤ ·) r r') : dim r = dim r' := by
  have h₁ := isCellLikeOn_iff.1 h r
  have h₂ : IsManifoldBoundaryPair (U ∩ σ ⁻¹' Iic r) (U ∩ σ ⁻¹' Iio r) (dim r') := by
    have hIic : σ ⁻¹' Iic r = σ ⁻¹' Iic r' := by ext; simp [hr.le_congr_right]
    have hIio : σ ⁻¹' Iio r = σ ⁻¹' Iio r' := by ext; simp [hr.lt_congr_right]
    rw [hIic, hIio]
    exact isCellLikeOn_iff.1 h r'
  have hxY : x ∈ U ∩ σ ⁻¹' Iic r := ⟨hx, hxr⟩
  exact le_antisymm (h₁.le_of_mem_nhdsWithin h₂ hxY self_mem_nhdsWithin)
    (h₂.le_of_mem_nhdsWithin h₁ hxY self_mem_nhdsWithin)

/-- **Dimensions in a diamond.** In a cell-like stratification by a preorder on `U`, let `x ∈ U`
and let `u` lie above `σ x` with `dim u = dim (σ x) + 2`. Then every stratum strictly between
`σ x` and `u` has dimension `dim (σ x) + 1`. -/
theorem dim_eq_add_one_of_mem_Ioo (h : IsCellLikeOn σ U dim) (hx : x ∈ U)
    (ht : t ∈ Ioo (σ x) u) (hdim : dim u = dim (σ x) + 2) : dim t = dim (σ x) + 1 := by
  -- A point `y` of `U` lies in a stratum equivalent to `t`, as `x` lies in its closed stratum.
  obtain ⟨y, hyU, hy⟩ := h.exists_mem_antisymmRel_of_le hx ht.1.le
  have h₁ := h.dim_lt_of_lt hx ht.1
  have h₂ := h.dim_lt_of_lt hyU (hy.le.trans_lt ht.2)
  rw [h.dim_eq_of_antisymmRel hyU le_rfl hy] at h₂
  omega

/-- In a stratification by a preorder, cell-like on `U` for `dim`, let the closed stratum of `t'`
contain a point `x ∈ U`, and let `¬ t ≤ t'` and `dim t ≤ dim t'`. Then `¬ t' ≤ t` as well: else
`t'` would lie strictly below `t`, and so have a smaller dimension. -/
theorem not_le_of_dim_le (h : IsCellLikeOn σ U dim) (hx : x ∈ U) (hxt' : σ x ≤ t')
    (htt' : ¬t ≤ t') (hdim : dim t ≤ dim t') : ¬t' ≤ t := by
  intro hle
  -- A point `z` of `U` in a stratum equivalent to `t'` gives `dim t' < dim t`.
  obtain ⟨z, hzU, hzt'⟩ := h.exists_mem_antisymmRel_of_le hx hxt'
  have hlt := h.dim_lt_of_lt hzU (hzt'.le.trans_lt (lt_of_le_not_ge hle htt'))
  rw [h.dim_eq_of_antisymmRel hzU le_rfl hzt'] at hlt
  exact hlt.not_ge hdim

/-- In a stratification by a preorder, cell-like on `U` for `dim`, let `x ∈ U`, let `u`
lie above `σ x` with `dim u = dim (σ x) + 2`, and let `t` and `t'` lie strictly between `σ x`
and `u` with `¬ t ≤ t'`. Then `¬ t' ≤ t` as well: both have dimension `dim (σ x) + 1`. -/
theorem not_le_of_mem_Ioo (h : IsCellLikeOn σ U dim) (hx : x ∈ U) (ht : t ∈ Ioo (σ x) u)
    (ht' : t' ∈ Ioo (σ x) u) (htt' : ¬t ≤ t') (hdim : dim u = dim (σ x) + 2) : ¬t' ≤ t :=
  h.not_le_of_dim_le hx ht'.1.le htt'
    (by rw [h.dim_eq_add_one_of_mem_Ioo hx ht hdim, h.dim_eq_add_one_of_mem_Ioo hx ht' hdim])

/-- In a cell-like stratification by a preorder on a manifold with boundary `(U, B)` of
dimension `n`, let `s` have dimension `n - 1`, and let its closed stratum contain a point `x ∈ U`.
Then every stratum above `s` has dimension `n`. -/
theorem dim_eq_of_le_of_lt (h : IsCellLikeOn σ U dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair U B n) (hx : x ∈ U) {s : S} (hs : σ x ≤ s)
    (hdim : dim s + 1 = n) (ht : s < t) : dim t = n := by
  -- A point `z` of `U` lies in a stratum equivalent to `s`, so of the same dimension.
  obtain ⟨z, hzU, hz⟩ := h.exists_mem_antisymmRel_of_le hx hs
  exact h.dim_eq_of_lt hM hzU (h.dim_eq_of_antisymmRel hzU le_rfl hz ▸ hdim) (hz.le.trans_lt ht)

/-- In a cell-like stratification by a preorder on a manifold with boundary `(U, B)` of
dimension `n`, let `s` have dimension `n - 1`, let its closed stratum contain a point `x ∈ U`, and
let `t` and `t'` lie above `s` with `¬ t ≤ t'`. Then `¬ t' ≤ t` as well: both strata have
dimension `n`. -/
theorem not_le_of_lt_of_dim_add_one_eq (h : IsCellLikeOn σ U dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair U B n) (hx : x ∈ U) {s : S} (hs : σ x ≤ s)
    (hdim : dim s + 1 = n) (ht : s < t) (ht' : s < t') (htt' : ¬t ≤ t') : ¬t' ≤ t :=
  h.not_le_of_dim_le hx (hs.trans ht'.le) htt'
    (by rw [h.dim_eq_of_le_of_lt hM hx hs hdim ht, h.dim_eq_of_le_of_lt hM hx hs hdim ht'])

end IsCellLikeOn

/-- **Dimensions in a diamond.** In a cell-like stratification by a preorder, if
`σ x < t < u` and `dim u = dim (σ x) + 2`, then `dim t = dim (σ x) + 1`. -/
theorem IsCellLike.dim_eq_add_one_of_mem_Ioo {dim : S → ℤ} {t u : S} (h : IsCellLike σ dim)
    {x : X} (ht : t ∈ Ioo (σ x) u) (hdim : dim u = dim (σ x) + 2) : dim t = dim (σ x) + 1 :=
  h.isCellLikeOn_univ.dim_eq_add_one_of_mem_Ioo (mem_univ x) ht hdim

/-- In a cell-like stratification by a preorder of a manifold with boundary `(X, B)` of dimension
`n`, let `s` have dimension `n - 1`, and let its closed stratum contain a point `x`. Then every
stratum above `s` has dimension `n`. -/
theorem IsCellLike.dim_eq_of_le_of_lt {dim : S → ℤ} {t : S} (h : IsCellLike σ dim) {B : Set X}
    {n : ℤ} (hM : IsManifoldBoundaryPair univ B n) {x : X} {s : S} (hs : σ x ≤ s)
    (hdim : dim s + 1 = n) (ht : s < t) : dim t = n :=
  h.isCellLikeOn_univ.dim_eq_of_le_of_lt hM (mem_univ x) hs hdim ht

end Preorder

variable [PartialOrder S] {dim : S → ℤ}

namespace IsCellLikeOn

variable {U : Set X} {x : X} {t u : S}

/-- **The boundary of a closed stratum as a manifold without boundary.** In a cell-like
stratification on `U`, the part of `U` in the boundary `X^<u` of the closed stratum of `u`, read
in `X^<u` as a space of its own, is a manifold of dimension `dim u - 1` with empty boundary. -/
theorem isManifoldBoundaryPair_preimage_Iio (h : IsCellLikeOn σ U dim) (u : S) :
    IsManifoldBoundaryPair (Subtype.val ⁻¹' U : Set (σ ⁻¹' Iio u)) ∅ (dim u - 1) := by
  simpa using ((isCellLikeOn_iff.1 h u).boundary).preimage_subtypeVal
    (Z := σ ⁻¹' Iio u) inter_subset_right

/-- In a cell-like stratification on `U`, the closed stratum `U ∩ X^≤s` is nonempty exactly when
the stratum `U ∩ σ⁻¹{s}` is. -/
theorem inter_preimage_singleton_nonempty_iff (h : IsCellLikeOn σ U dim) {s : S} :
    (U ∩ σ ⁻¹' {s}).Nonempty ↔ (U ∩ σ ⁻¹' Iic s).Nonempty := by
  refine ⟨fun ⟨y, hyU, hy⟩ ↦ ⟨y, hyU, (mem_singleton_iff.1 hy).le⟩, fun ⟨y, hyU, hy⟩ ↦ ?_⟩
  obtain ⟨z, hzU, hz⟩ := h.exists_mem_antisymmRel_of_le hyU hy
  exact ⟨z, hzU, hz.eq⟩

/-- **The diamond property.** In a cell-like stratification `σ` by a finite
poset on `U`, let `x ∈ U` and let `u` lie above `σ x` with `dim u = dim (σ x) + 2`. Then exactly
two strata lie strictly between `σ x` and `u`. -/
theorem ncard_Ioo_eq_two [Finite S] (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hx : x ∈ U) (hu : σ x < u) (hdim : dim u = dim (σ x) + 2) :
    (Ioo (σ x) u).ncard = 2 := by
  -- Restrict to the boundary `X^<u` of the closed stratum of `u`, stratified by `Iio u`.
  let x' : σ ⁻¹' Iio u := ⟨x, hu⟩
  have hcount := (h.restrictPreimage (IsLowerSet.Iio u)).ncard_Ioi_eq_two
    (hσ.restrictPreimage (Iio u)) (h.isManifoldBoundaryPair_preimage_Iio u) (x := x') hx
    (notMem_empty _) (by simp [x']; omega)
  -- The strata above `σ x` in `Iio u` are those strictly between `σ x` and `u`.
  have himage : Subtype.val '' Ioi ((Iio u).restrictPreimage σ x') = Ioo (σ x) u :=
    image_subtype_val_Iio_Ioi _
  rw [← himage, ncard_image_of_injective _ Subtype.val_injective, hcount]

/-- **The diamond property, explicitly.** In a cell-like stratification `σ` by a finite poset on
`U`, let `x ∈ U` and let `u` lie above `σ x` with `dim u = dim (σ x) + 2`. Then the strata
strictly between `σ x` and `u` are two distinct strata `a` and `b`, both of dimension
`dim (σ x) + 1`, with `¬ a ≤ b`. -/
theorem exists_Ioo_eq_pair [Finite S] (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hx : x ∈ U) (hu : σ x < u) (hdim : dim u = dim (σ x) + 2) :
    ∃ a b, a ≠ b ∧ Ioo (σ x) u = {a, b} ∧ dim a = dim (σ x) + 1 ∧ dim b = dim (σ x) + 1 ∧
      ¬a ≤ b := by
  obtain ⟨a, b, hab, hIoo⟩ := ncard_eq_two.1 (h.ncard_Ioo_eq_two hσ hx hu hdim)
  have ha : a ∈ Ioo (σ x) u := hIoo ▸ mem_insert a {b}
  have hb : b ∈ Ioo (σ x) u := hIoo ▸ mem_insert_of_mem a rfl
  have hda := h.dim_eq_add_one_of_mem_Ioo hx ha hdim
  have hdb := h.dim_eq_add_one_of_mem_Ioo hx hb hdim
  exact ⟨a, b, hab, hIoo, hda, hdb,
    fun hle ↦ h.not_le_of_mem_Ioo hx hb ha (lt_of_le_of_ne hle hab).not_ge hdim hle⟩

/-- In a cell-like stratification on a manifold with boundary `(U, B)`, let `x ∈ U \ B` lie in
the closed stratum of `s`. Then the stratum of `s` has a point of `U` off `B`. -/
theorem exists_mem_preimage_singleton_notMem (h : IsCellLikeOn σ U dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (hxB : x ∉ B) {s : S} (hs : σ x ≤ s) :
    ∃ z ∈ U, σ z = s ∧ z ∉ B := by
  -- A chart at `x` missing `B` meets the stratum of `s`.
  obtain ⟨m, -, c, hxc, hcB⟩ := hM.exists_openPartialHomeomorph_of_notMem hx hxB
  obtain ⟨O, hO, hOc⟩ := isOpen_induced_iff.1 c.open_source
  obtain ⟨z, ⟨hzU, hzO⟩, hz⟩ := h.exists_mem_antisymmRel_of_le_of_mem_nhdsWithin hx
    (mem_nhdsWithin_of_mem_nhds
      (hO.mem_nhds (mem_preimage.1 (hOc ▸ hxc : (⟨x, hx⟩ : U) ∈ Subtype.val ⁻¹' O)))) hs
  exact ⟨z, hzU, hz.eq, hcB ⟨z, hzU⟩ (hOc ▸ mem_preimage.2 hzO)⟩

/-- In a cell-like stratification by a finite poset on a manifold with boundary `(U, B)` of
dimension `n`, let `s` have dimension `n - 1`, and let its closed stratum contain a point
`x ∈ U \ B`. Then exactly two strata lie above `s`. -/
theorem ncard_Ioi_eq_two_of_le [Finite S] (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    {B : Set X} {n : ℤ} (hM : IsManifoldBoundaryPair U B n) (hx : x ∈ U) (hxB : x ∉ B) {s : S}
    (hs : σ x ≤ s) (hdim : dim s + 1 = n) : (Ioi s).ncard = 2 := by
  obtain ⟨z, hzU, rfl, hzB⟩ := h.exists_mem_preimage_singleton_notMem hM hx hxB hs
  exact h.ncard_Ioi_eq_two hσ hM hzU hzB hdim

section BoundaryFace

variable [Finite S] {B : Set X} {n : ℤ}

/-- **Faces of codimension one lie on one side of the boundary.** In a cell-like stratification
by a finite poset on a manifold with boundary `(U, B)` of dimension `n`, let `x, y ∈ U` lie in the
same stratum, of dimension `n - 1`. Then `x ∈ B` exactly when `y ∈ B`: a point of such a stratum
lies below one stratum if it is in `B` and below two if it is not. -/
theorem mem_iff_mem_of_dim_add_one_eq (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hM : IsManifoldBoundaryPair U B n) {y : X} (hx : x ∈ U) (hy : y ∈ U) (hxy : σ x = σ y)
    (hdim : dim (σ x) + 1 = n) : x ∈ B ↔ y ∈ B := by
  have key : ∀ {x y : X}, y ∈ U → σ x = σ y → dim (σ x) + 1 = n → x ∈ B → y ∈ B :=
    fun {x y} hy hxy hdim hxB ↦ by_contra fun hyB ↦ by
      have h₁ := h.ncard_Ioi_eq_one hσ hM hxB hdim
      have h₂ := h.ncard_Ioi_eq_two hσ hM hy hyB (hxy ▸ hdim)
      rw [hxy] at h₁
      omega
  exact ⟨key hy hxy hdim, key hx hxy.symm (hxy ▸ hdim)⟩

/-- **The closed stratum of a boundary face lies in the boundary.** In a cell-like stratification
by a finite poset on a manifold with boundary `(U, B)` of dimension `n`, let `z ∈ B` lie in a
stratum of dimension `n - 1`. Then the closed stratum `U ∩ X^≤σ z` lies in `B`. -/
theorem inter_preimage_Iic_subset_of_mem (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hM : IsManifoldBoundaryPair U B n) {z : X} (hzB : z ∈ B) (hdim : dim (σ z) + 1 = n) :
    U ∩ σ ⁻¹' Iic (σ z) ⊆ B := by
  rintro y ⟨hyU, hyz⟩
  -- A point of the closed stratum off `B` gives a point of the open stratum off `B`.
  refine by_contra fun hyB ↦ ?_
  obtain ⟨w, hwU, hw, hwB⟩ := h.exists_mem_preimage_singleton_notMem hM hyU hyB hyz
  exact hwB ((h.mem_iff_mem_of_dim_add_one_eq hσ hM (hM.subset hzB) hwU hw.symm hdim).1 hzB)

/-- In a cell-like stratification by a finite poset on a manifold with boundary `(U, B)` of
dimension `n`, let `z ∈ B` lie in a stratum of dimension `n - 1`. Then no point of `U` off `B` lies
in the closed stratum of `z`. -/
theorem not_le_of_notMem (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hM : IsManifoldBoundaryPair U B n) {y z : X} (hzB : z ∈ B) (hdim : dim (σ z) + 1 = n)
    (hy : y ∈ U) (hyB : y ∉ B) : ¬σ y ≤ σ z :=
  fun hyz ↦ hyB (h.inter_preimage_Iic_subset_of_mem hσ hM hzB hdim ⟨hy, hyz⟩)

/-- **The boundary is covered by the closed strata of the boundary faces.** In a cell-like
stratification by a finite poset on a manifold with boundary `(U, B)` of dimension `n`, every
point `y ∈ B` lies in the closed stratum of some `z ∈ B` whose stratum has dimension `n - 1`. -/
theorem exists_mem_le_of_mem (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hM : IsManifoldBoundaryPair U B n) {y : X} (hyB : y ∈ B) :
    ∃ z ∈ B, dim (σ z) + 1 = n ∧ σ y ≤ σ z := by
  let L : Set S := lowerClosure (σ '' {z ∈ B | dim (σ z) + 1 = n})
  have hL : IsLowerSet L := (lowerClosure _).lower
  have hmem {r : S} : r ∈ L ↔ ∃ z ∈ B, dim (σ z) + 1 = n ∧ r ≤ σ z := by simp [L, and_assoc]
  refine by_contra fun hy ↦ ?_
  -- Take a point `w` of `B` off `σ⁻¹ L` whose stratum is maximal among such points.
  obtain ⟨w, ⟨hwB, hwL⟩, hmax⟩ := Finite.exists_maximalFor' σ (B \ σ ⁻¹' L) (toFinite _)
    ⟨y, hyB, fun hyL ↦ hy (hmem.1 hyL)⟩
  -- Near `w`, every point of `B` lies off `σ⁻¹ L` and above `σ w`, so in the stratum of `w`.
  have hO : IsOpen ((σ ⁻¹' L)ᶜ ∩ σ ⁻¹' Ici (σ w)) :=
    (hσ.isClosed_preimage hL).isOpen_compl.inter (hσ.isOpen_preimage (IsUpperSet.Ici _))
  have hnhds : U ∩ σ ⁻¹' Iic (σ w) ∈ 𝓝[B] w :=
    mem_nhdsWithin.2 ⟨_, hO, ⟨hwL, mem_Ici.2 le_rfl⟩, fun v ⟨⟨hvL, hwv⟩, hvB⟩ ↦
      ⟨hM.subset hvB, hmax ⟨hvB, hvL⟩ hwv⟩⟩
  -- So the stratum of `w` has dimension at least `n - 1`, and at most `n - 1` as `w ∈ B`.
  have hw := hM.subset hwB
  have h₁ := hM.boundary.le_of_mem_nhdsWithin (isCellLikeOn_iff.1 h (σ w)) hwB hnhds
  have h₂ := h.dim_le_of_isManifoldBoundaryPair hM hw le_rfl
  have h₃ : dim (σ w) ≠ n := fun he ↦ h.notMem_of_dim_eq hM hw he hwB
  exact hwL (hmem.2 ⟨w, hwB, by omega, le_rfl⟩)

/-- **The boundary lies over the strata below the boundary faces.** In a cell-like stratification
by a finite poset on a manifold with boundary `(U, B)` of dimension `n`, `B` is the part of `U`
lying over the lower closure of the strata of dimension `n - 1` that meet `B`. -/
theorem inter_preimage_lowerClosure_eq (h : IsCellLikeOn σ U dim) (hσ : IsStratification σ)
    (hM : IsManifoldBoundaryPair U B n) :
    U ∩ σ ⁻¹' lowerClosure (σ '' {z ∈ B | dim (σ z) + 1 = n}) = B := by
  ext y
  simp only [mem_inter_iff, mem_preimage, SetLike.mem_coe, mem_lowerClosure, exists_mem_image,
    mem_sep_iff, and_assoc]
  exact ⟨fun ⟨hyU, z, hzB, hd, hyz⟩ ↦ h.inter_preimage_Iic_subset_of_mem hσ hM hzB hd ⟨hyU, hyz⟩,
    fun hyB ↦ ⟨hM.subset hyB, h.exists_mem_le_of_mem hσ hM hyB⟩⟩

/-- **The boundary as a manifold without boundary over a lower set of strata.** In a cell-like
stratification by a finite poset on a manifold with boundary `(U, B)` of dimension `n`, let `T` be
the lower closure of the strata of dimension `n - 1` that meet `B`. Then the part of `U` in
`σ ⁻¹' T`, read in `σ ⁻¹' T` as a space of its own, is a manifold of dimension `n - 1` with empty
boundary: it is `B`, by `TauCeti.IsCellLikeOn.inter_preimage_lowerClosure_eq`. -/
theorem isManifoldBoundaryPair_preimage_lowerClosure (h : IsCellLikeOn σ U dim)
    (hσ : IsStratification σ) (hM : IsManifoldBoundaryPair U B n) :
    IsManifoldBoundaryPair
      (Subtype.val ⁻¹' U : Set (σ ⁻¹' lowerClosure (σ '' {z ∈ B | dim (σ z) + 1 = n}))) ∅
      (n - 1) := by
  have := ((h.inter_preimage_lowerClosure_eq hσ hM).symm ▸ hM.boundary).preimage_subtypeVal
    (Z := σ ⁻¹' lowerClosure (σ '' {z ∈ B | dim (σ z) + 1 = n})) inter_subset_right
  rwa [preimage_inter, Subtype.coe_preimage_self, inter_univ, preimage_empty] at this

/-- **Two boundary faces above a stratum of codimension two in the boundary.** In a cell-like
stratification by a finite poset on a manifold with boundary `(U, B)` of dimension `n`, let
`x ∈ B` lie in a stratum of dimension `n - 2`. Then exactly two strata `t` above `σ x` have
dimension `n - 1` and a point in `B`.

As `TauCeti.IsManifoldBoundaryPair.boundary` shows, `B` has dimension `n - 1` and empty boundary
itself, and it is the part of `U` lying over the lower closure of such boundary faces
(`TauCeti.IsCellLikeOn.inter_preimage_lowerClosure_eq`). Restricted to it, the stratification stays
cell-like (`TauCeti.IsCellLikeOn.restrictPreimage`), so `TauCeti.IsCellLikeOn.ncard_Ioi_eq_two`
(Pardon, Lemma 6.1.5) counts the strata above `σ x` there. -/
theorem ncard_setOfPred_lt_dim_add_one_eq_mem_eq_two (h : IsCellLikeOn σ U dim)
    (hσ : IsStratification σ) (hM : IsManifoldBoundaryPair U B n) (hxB : x ∈ B)
    (hdim : dim (σ x) + 2 = n) :
    {t | σ x < t ∧ dim t + 1 = n ∧ ∃ z ∈ B, σ z = t}.ncard = 2 := by
  let L : Set S := lowerClosure (σ '' {z ∈ B | dim (σ z) + 1 = n})
  have hL : IsLowerSet L := (lowerClosure _).lower
  have hmem {r : S} : r ∈ L ↔ ∃ z ∈ B, dim (σ z) + 1 = n ∧ r ≤ σ z := by simp [L, and_assoc]
  have hx := hM.subset hxB
  -- The boundary `B` is the part of `U` lying over `L`.
  have hBL : U ∩ σ ⁻¹' L = B := h.inter_preimage_lowerClosure_eq hσ hM
  let x' : σ ⁻¹' L := ⟨x, (hBL.symm ▸ hxB : x ∈ U ∩ σ ⁻¹' L).2⟩
  have hcount := (h.restrictPreimage hL).ncard_Ioi_eq_two (hσ.restrictPreimage L)
    (h.isManifoldBoundaryPair_preimage_lowerClosure hσ hM) (x := x')
    hx (notMem_empty _) (by simp [x']; omega)
  -- The strata of `L` above `σ x` are the boundary faces above `σ x`.
  have himage : Subtype.val '' Ioi (L.restrictPreimage σ x') =
      {t | σ x < t ∧ dim t + 1 = n ∧ ∃ z ∈ B, σ z = t} := by
    ext t
    refine ⟨?_, fun ⟨hlt, hd, z, hzB, hzt⟩ ↦
      ⟨⟨t, hmem.2 ⟨z, hzB, hzt ▸ hd, hzt.ge⟩⟩, by simpa [x'], rfl⟩⟩
    rintro ⟨⟨t, htL⟩, hlt, rfl⟩
    obtain ⟨z, hzB, hd, htz⟩ := hmem.1 htL
    have hlt : σ x < t := by simpa [x'] using hlt
    obtain ⟨y, hyU, hy⟩ := h.inter_preimage_singleton_nonempty_iff.2 ⟨x, hx, hlt.le⟩
    rw [mem_preimage, mem_singleton_iff] at hy
    subst hy
    have := h.dim_lt_of_lt hx hlt
    have hyz : σ y = σ z := h.eq_of_le_of_dim_le hyU htz (by omega)
    simp only [mem_ofPred_eq]
    exact ⟨hlt, by rw [hyz]; omega, z, hzB, hyz.symm⟩
  rw [← himage, ncard_image_of_injective _ Subtype.val_injective, hcount]

end BoundaryFace

end IsCellLikeOn

namespace IsCellLike

variable {t u : S}

/-- **The boundary of a closed stratum as a manifold without boundary.** In a cell-like
stratification, the boundary `X^<u` of the closed stratum of `u`, as a space of its own, is a
manifold of dimension `dim u - 1` with empty boundary. -/
theorem isManifoldBoundaryPair_univ_preimage_Iio (h : IsCellLike σ dim) (u : S) :
    IsManifoldBoundaryPair (univ : Set (σ ⁻¹' Iio u)) ∅ (dim u - 1) := by
  simpa using h.isCellLikeOn_univ.isManifoldBoundaryPair_preimage_Iio u

/-- In a cell-like stratification, the closed stratum `X^≤s` is empty exactly when the stratum
`σ⁻¹{s}` is. -/
theorem preimage_Iic_eq_empty_iff (h : IsCellLike σ dim) {s : S} :
    σ ⁻¹' Iic s = ∅ ↔ σ ⁻¹' {s} = ∅ := by
  simpa [not_nonempty_iff_eq_empty] using
    (h.isCellLikeOn_univ.inter_preimage_singleton_nonempty_iff (s := s)).not.symm

/-- In a cell-like stratification, a stratum `s` strictly below a stratum `t` with
`dim t ≤ dim s` is empty: the dimension increases strictly along the strata above a point. -/
theorem preimage_singleton_eq_empty_of_lt_of_dim_le (h : IsCellLike σ dim) {s : S} (hst : s < t)
    (hd : dim t ≤ dim s) : σ ⁻¹' {s} = ∅ :=
  eq_empty_of_forall_notMem fun x hx ↦ by
    rw [mem_preimage, mem_singleton_iff] at hx
    subst hx
    exact (h.dim_lt_of_lt hst).not_ge hd

/-- In a cell-like stratification, the closed stratum `X^≤s` of a stratum `s` strictly below a
stratum `t` with `dim t ≤ dim s` is empty. -/
theorem preimage_Iic_eq_empty_of_lt_of_dim_le (h : IsCellLike σ dim) {s : S} (hst : s < t)
    (hd : dim t ≤ dim s) : σ ⁻¹' Iic s = ∅ :=
  h.preimage_Iic_eq_empty_iff.2 (h.preimage_singleton_eq_empty_of_lt_of_dim_le hst hd)

/-- **The diamond property.** In a cell-like stratification by a finite
poset, if `σ x < u` and `dim u = dim (σ x) + 2`, then exactly two strata lie strictly between
`σ x` and `u`. -/
theorem ncard_Ioo_eq_two [Finite S] (h : IsCellLike σ dim) {x : X} (hu : σ x < u)
    (hdim : dim u = dim (σ x) + 2) : (Ioo (σ x) u).ncard = 2 :=
  h.isCellLikeOn_univ.ncard_Ioo_eq_two h.isStratification (mem_univ x) hu hdim

/-- **The diamond property, explicitly.** In a cell-like stratification by a finite poset, if
`σ x < u` and `dim u = dim (σ x) + 2`, then the strata strictly between `σ x` and `u` are two
distinct strata `a` and `b`, both of dimension `dim (σ x) + 1`, with `¬ a ≤ b`. -/
theorem exists_Ioo_eq_pair [Finite S] (h : IsCellLike σ dim) {x : X} (hu : σ x < u)
    (hdim : dim u = dim (σ x) + 2) :
    ∃ a b, a ≠ b ∧ Ioo (σ x) u = {a, b} ∧ dim a = dim (σ x) + 1 ∧ dim b = dim (σ x) + 1 ∧
      ¬a ≤ b :=
  h.isCellLikeOn_univ.exists_Ioo_eq_pair h.isStratification (mem_univ x) hu hdim

/-- In a cell-like stratification of a manifold with boundary `(X, B)`, let `x ∉ B` lie in the
closed stratum of `s`. Then the stratum of `s` has a point off `B`. -/
theorem exists_preimage_singleton_notMem (h : IsCellLike σ dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair univ B n) {x : X} (hxB : x ∉ B) {s : S} (hs : σ x ≤ s) :
    ∃ z, σ z = s ∧ z ∉ B := by
  obtain ⟨z, -, hz⟩ :=
    h.isCellLikeOn_univ.exists_mem_preimage_singleton_notMem hM (mem_univ x) hxB hs
  exact ⟨z, hz⟩

/-- In a cell-like stratification by a finite poset of a manifold with boundary `(X, B)` of
dimension `n`, let `s` have dimension `n - 1`, and let its closed stratum contain a point `x ∉ B`.
Then exactly two strata lie above `s`. -/
theorem ncard_Ioi_eq_two_of_le [Finite S] (h : IsCellLike σ dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair univ B n) {x : X} (hxB : x ∉ B) {s : S} (hs : σ x ≤ s)
    (hdim : dim s + 1 = n) : (Ioi s).ncard = 2 :=
  h.isCellLikeOn_univ.ncard_Ioi_eq_two_of_le h.isStratification hM (mem_univ x) hxB hs hdim

/-- **The closed stratum of a point of a top stratum is a neighbourhood of it.** In a cell-like
stratification of a manifold with boundary `(X, B)` of dimension `n`, if the stratum of `x` has
dimension `n`, then the closed stratum `X^{≤σ x}` is a neighbourhood of `x`. -/
theorem preimage_Iic_mem_nhds_of_dim_eq (h : IsCellLike σ dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair univ B n) {x : X} (hdim : dim (σ x) = n) :
    σ ⁻¹' Iic (σ x) ∈ 𝓝 x := by
  have hx := (h.isCellLikeOn_univ.dim_eq_iff_preimage_singleton_mem_nhdsWithin hM
    (mem_univ x)).1 hdim
  rw [nhdsWithin_univ] at hx
  exact Filter.mem_of_superset hx fun _ hy ↦ (mem_singleton_iff.1 hy).le

/-- **A top stratum above every point.** In a cell-like stratification by a finite poset of a
manifold with boundary `(X, B)` of dimension `n`, every point `x` lies in the closed stratum of a
stratum of dimension `n`. -/
theorem exists_le_and_dim_eq [Finite S] (h : IsCellLike σ dim) {B : Set X} {n : ℤ}
    (hM : IsManifoldBoundaryPair univ B n) (x : X) : ∃ t, σ x ≤ t ∧ dim t = n := by
  -- A stratum maximal among those above `σ x` has an open preimage, so it has dimension `n`.
  obtain ⟨_, ⟨y, hy, rfl⟩, hmax⟩ := (toFinite (σ '' (σ ⁻¹' Ici (σ x)))).exists_maximal
    ⟨σ x, x, le_refl (σ x), rfl⟩
  refine ⟨σ y, hy, (h.isCellLikeOn_univ.dim_eq_iff_preimage_singleton_mem_nhdsWithin hM
    (mem_univ y)).2 ?_⟩
  rw [nhdsWithin_univ]
  refine Filter.mem_of_superset (h.isStratification.preimage_Ici_mem_nhds le_rfl) fun z hz ↦ ?_
  exact (hmax ⟨z, le_trans hy hz, rfl⟩ hz).antisymm hz

section BoundaryFace

variable [Finite S] {B : Set X} {n : ℤ}

/-- **Faces of codimension one lie on one side of the boundary.** In a cell-like stratification
by a finite poset of a manifold with boundary `(X, B)` of dimension `n`, two points of the same
stratum, of dimension `n - 1`, are both in `B` or both off it. -/
theorem mem_iff_mem_of_dim_add_one_eq (h : IsCellLike σ dim)
    (hM : IsManifoldBoundaryPair univ B n) {x y : X} (hxy : σ x = σ y)
    (hdim : dim (σ x) + 1 = n) : x ∈ B ↔ y ∈ B :=
  h.isCellLikeOn_univ.mem_iff_mem_of_dim_add_one_eq h.isStratification hM (mem_univ x)
    (mem_univ y) hxy hdim

/-- **The closed stratum of a boundary face lies in the boundary.** In a cell-like stratification
by a finite poset of a manifold with boundary `(X, B)` of dimension `n`, let `z ∈ B` lie in a
stratum of dimension `n - 1`. Then the closed stratum `X^≤σ z` lies in `B`. -/
theorem preimage_Iic_subset_of_mem (h : IsCellLike σ dim) (hM : IsManifoldBoundaryPair univ B n)
    {z : X} (hzB : z ∈ B) (hdim : dim (σ z) + 1 = n) : σ ⁻¹' Iic (σ z) ⊆ B := by
  simpa using h.isCellLikeOn_univ.inter_preimage_Iic_subset_of_mem h.isStratification hM hzB hdim

/-- In a cell-like stratification by a finite poset of a manifold with boundary `(X, B)` of
dimension `n`, the closed stratum `X^≤s` of a stratum `s` of dimension `n - 1` with a point in
`B` lies in `B`. -/
theorem preimage_Iic_subset_of_exists_mem (h : IsCellLike σ dim)
    (hM : IsManifoldBoundaryPair univ B n) {s : S} (hs : ∃ z ∈ B, σ z = s)
    (hdim : dim s + 1 = n) : σ ⁻¹' Iic s ⊆ B := by
  obtain ⟨z, hzB, rfl⟩ := hs
  exact h.preimage_Iic_subset_of_mem hM hzB hdim

/-- In a cell-like stratification by a finite poset of a manifold with boundary `(X, B)` of
dimension `n`, let `z ∈ B` lie in a stratum of dimension `n - 1`. Then no point off `B` lies in the
closed stratum of `z`. -/
theorem not_le_of_notMem (h : IsCellLike σ dim) (hM : IsManifoldBoundaryPair univ B n)
    {y z : X} (hzB : z ∈ B) (hdim : dim (σ z) + 1 = n) (hyB : y ∉ B) : ¬σ y ≤ σ z :=
  h.isCellLikeOn_univ.not_le_of_notMem h.isStratification hM hzB hdim (mem_univ y) hyB

/-- **The boundary is covered by the closed strata of the boundary faces.** In a cell-like
stratification by a finite poset of a manifold with boundary `(X, B)` of dimension `n`, every
point `y ∈ B` lies in the closed stratum of some `z ∈ B` whose stratum has dimension `n - 1`. -/
theorem exists_mem_le_of_mem (h : IsCellLike σ dim) (hM : IsManifoldBoundaryPair univ B n)
    {y : X} (hyB : y ∈ B) : ∃ z ∈ B, dim (σ z) + 1 = n ∧ σ y ≤ σ z :=
  h.isCellLikeOn_univ.exists_mem_le_of_mem h.isStratification hM hyB

/-- **The boundary lies over the strata below the boundary faces.** In a cell-like stratification
by a finite poset of a manifold with boundary `(X, B)` of dimension `n`, `B` is the preimage of the
lower closure of the strata of dimension `n - 1` that meet `B`. -/
theorem preimage_lowerClosure_eq (h : IsCellLike σ dim) (hM : IsManifoldBoundaryPair univ B n) :
    σ ⁻¹' lowerClosure (σ '' {z ∈ B | dim (σ z) + 1 = n}) = B := by
  simpa using h.isCellLikeOn_univ.inter_preimage_lowerClosure_eq h.isStratification hM

/-- **The boundary as a manifold without boundary over a lower set of strata.** In a cell-like
stratification by a finite poset of a manifold with boundary `(X, B)` of dimension `n`, let `T` be
the lower closure of the strata of dimension `n - 1` that meet `B`. Then `σ ⁻¹' T`, which is `B`
(`TauCeti.IsCellLike.preimage_lowerClosure_eq`), is as a space of its own a manifold of dimension
`n - 1` with empty boundary. -/
theorem isManifoldBoundaryPair_univ_preimage_lowerClosure (h : IsCellLike σ dim)
    (hM : IsManifoldBoundaryPair univ B n) :
    IsManifoldBoundaryPair
      (univ : Set (σ ⁻¹' lowerClosure (σ '' {z ∈ B | dim (σ z) + 1 = n}))) ∅ (n - 1) := by
  simpa using h.isCellLikeOn_univ.isManifoldBoundaryPair_preimage_lowerClosure
    h.isStratification hM

/-- **Two boundary faces above a stratum of codimension two in the boundary.** In a cell-like
stratification by a finite poset of a manifold with boundary `(X, B)` of dimension `n`, let
`x ∈ B` lie in a stratum of dimension `n - 2`. Then exactly two strata `t` above `σ x` have
dimension `n - 1` and a point in `B`. -/
theorem ncard_setOfPred_lt_dim_add_one_eq_mem_eq_two (h : IsCellLike σ dim)
    (hM : IsManifoldBoundaryPair univ B n) {x : X} (hxB : x ∈ B) (hdim : dim (σ x) + 2 = n) :
    {t | σ x < t ∧ dim t + 1 = n ∧ ∃ z ∈ B, σ z = t}.ncard = 2 :=
  h.isCellLikeOn_univ.ncard_setOfPred_lt_dim_add_one_eq_mem_eq_two h.isStratification hM hxB hdim

end BoundaryFace

end IsCellLike

end TauCeti
