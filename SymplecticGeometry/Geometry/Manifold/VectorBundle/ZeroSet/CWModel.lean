/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import SymplecticGeometry.Geometry.Manifold.Morse.ComplexNegativity
public import SymplecticGeometry.Geometry.Manifold.VectorBundle.Riemannian.Norm
public import TauCeti.Geometry.Manifold.Morse.CWModel
public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.Morse.Hessian
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Restriction
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.MorseBott
import SymplecticGeometry.Geometry.Manifold.VectorBundle.ZeroSet.Tube
import SymplecticGeometry.Topology.Category.TopCat.Pushout
import SymplecticGeometry.Topology.CWComplex.Gluing
import TauCeti.Geometry.Manifold.ContMDiff.Log
import TauCeti.Geometry.Manifold.Morse.Deformation.Cofibration
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Basic
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# A relative CW model of a manifold over the zero set of a section

Let `s` be a smooth section of a smooth real vector bundle `E' → M` with a smooth bundle metric,
over a boundaryless manifold `M` with a smooth almost complex structure `J`. Suppose that the
critical Hessian of `y ↦ log ‖s y‖²` is negative in complex directions
(`SmoothAlmostComplexStructure.IsComplexNegativeAt`) at each of its critical points off the zero
set. This file shows that `M` is then built from the zero set by attaching cells of dimension at
least `dim M / 2`, up to homotopy.

* `SymplecticGeometry.isComplexNegativeAt_logNormSq_of_isComplexNegativeAt`: the hypothesis on
  `log ‖s‖²` passes to `Bundle.logNormSq`, its restriction to the open set
  `Bundle.nonzeroOpens` where `s` does not vanish.
* `SymplecticGeometry.exists_isMorse_eqOn_logNormSq_of_isComplexNegativeAt`: on a compact
  Hausdorff manifold, for `ε > 0` such that `log ‖s‖²` has no critical point in
  `{0 < ‖s‖² ≤ ε}`, a Morse perturbation `g` of `log ‖s‖²` on `{s ≠ 0}`, supported away from
  `{‖s‖² ≤ ε}`, whose critical points all have index at least `dim M / 2`
  (`TauCeti.SmoothAlmostComplexStructure.exists_isMorse_eqOn_preimage_Iic`).
* `SymplecticGeometry.exists_relCWComplex_homotopyEquiv_nonzeroOpens_of_isComplexNegativeAt`:
  the Morse theory of `g`
  (`TauCeti.IsMorse.exists_relCWComplex_extension_homotopyEquiv_sublevel`) makes `{s ≠ 0}` a
  relative CW complex over `{0 < ‖s‖² ≤ ε}` up to homotopy, with no cell of dimension below
  `dim M / 2`.
* `SymplecticGeometry.exists_relCWComplex_homotopyEquiv_zeroSet_of_isComplexNegativeAt`: if `s`
  is moreover transverse to the zero section, `M` is homotopy equivalent to a relative CW complex
  over the zero set `Z = {s = 0}` with no cell of dimension below `dim M / 2`. Choose `ε` below
  the thresholds of the tube retraction
  `SymplecticGeometry.exists_pos_forall_retraction_sublevel_norm_sq` and of
  `SymplecticGeometry.exists_pos_forall_notMem_criticalPoints_log_norm_sq`. The interiors
  of the tube `T = {‖s‖² ≤ ε}` and of `W = {s ≠ 0}` cover `M`, so `M` is the pushout of `T` and
  `W` along `T ∩ W` (`CategoryTheory.IsPushout.of_interior_union_interior_eq_univ`); gluing the
  model of `W` to `T` and moving the base to its deformation retract `Z`
  (`SymplecticGeometry.exists_relCWComplex_homotopyEquiv_of_isPushout`) adds no cells.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, Princeton University Press, 1963,
  §3
* [D. Auroux, *Asymptotically holomorphic families of symplectic submanifolds*][Auroux1997], §5.1
* [S. K. Donaldson, *Symplectic submanifolds and almost-complex geometry*][Donaldson1996]
-/

public section

open scoped Manifold ContDiff ContinuousMap
open TauCeti Bundle Topology

namespace SymplecticGeometry

universe u

variable {V G : Type*} {M : Type u} {F' : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace G] {I : ModelWithCorners ℝ V G} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace G M] [IsManifold I ∞ M]
  [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {E' : M → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ x, NormedAddCommGroup (E' x)]
  [∀ x, InnerProductSpace ℝ (E' x)] [FiberBundle F' E'] [VectorBundle ℝ F' E']
  [IsContMDiffRiemannianBundle I ∞ F' E']
  {J : SmoothAlmostComplexStructure I M} {s : Π x, E' x}

/-- **Complex negativity passes to `{s ≠ 0}`.** On a boundaryless manifold, let `s` be a smooth
section of `E'` (`hsm`) such that `y ↦ log (‖s y‖ ^ 2)` is complex negative for `J`
at each of its critical points where `s` does not vanish. Then `g = logNormSq hsm` is complex
negative for `J.restrictOpen (nonzeroOpens hsm)` at each of its critical points. -/
theorem isComplexNegativeAt_logNormSq_of_isComplexNegativeAt
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, F')) ∞ fun y ↦ TotalSpace.mk' F' y (s y))
    (hneg : ∀ x, s x ≠ 0 → x ∈ criticalPoints I (fun y ↦ Real.log (‖s y‖ ^ 2)) →
      J.IsComplexNegativeAt (fun y ↦ Real.log (‖s y‖ ^ 2)) x) :
    ∀ x ∈ criticalPoints I (logNormSq hsm),
      (J.restrictOpen (nonzeroOpens hsm)).IsComplexNegativeAt (logNormSq hsm) x := by
  intro x hx
  rw [coe_logNormSq] at hx ⊢
  have hcrit := mem_criticalPoints_comp_subtypeVal.1 hx
  have hs0 : s x ≠ 0 := mem_nonzeroOpens.1 x.property
  have hf := ((contMDiff_norm_sq_bundle I ∞ F' E').comp
    hsm).contMDiffAt.log (pow_ne_zero 2 (norm_ne_zero_iff.2 hs0))
  exact (hneg x hs0 hcrit).comp_subtypeVal (hf.of_le (by simp)) hcrit

variable [FiniteDimensional ℝ V]

/-- **A Morse perturbation of `log ‖s‖²` on `{s ≠ 0}` with index at least half the
dimension.** On a compact Hausdorff boundaryless manifold, let `s` be a smooth section of
`E'` (`hsm`) such that `f = logNormSq hsm` is complex negative for
`J.restrictOpen (nonzeroOpens hsm)` at each of its critical points, and let `ε > 0` be such that
`y ↦ log ‖s y‖²` has no critical point `x` with `0 < ‖s x‖² ≤ ε`. Then there is a Morse function
`g` on `U = nonzeroOpens hsm` which agrees with `f` where `‖s‖² ≤ ε` and whose sublevel set
`{g ≤ log ε}` is `{‖s‖² ≤ ε}`, such that `g - f` has compact support, whose Morse index at each
critical point is at least `dim M / 2`, for which `log ε` is a regular value, such that each band
`g⁻¹[log ε, b]` is compact, and which has a regular value `b > log ε` with `{g ≤ b}` all of
`U`. -/
theorem exists_isMorse_eqOn_logNormSq_of_isComplexNegativeAt [CompactSpace M] [T2Space M]
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, F')) ∞ fun y ↦ TotalSpace.mk' F' y (s y))
    (hneg : ∀ x ∈ criticalPoints I (logNormSq hsm),
      (J.restrictOpen (nonzeroOpens hsm)).IsComplexNegativeAt (logNormSq hsm) x)
    {ε : ℝ} (hε : 0 < ε)
    (hcrit : ∀ x : M, 0 < ‖s x‖ ^ 2 → ‖s x‖ ^ 2 ≤ ε →
      x ∉ criticalPoints I (fun y ↦ Real.log (‖s y‖ ^ 2))) :
    ∃ g : C^∞⟮I, nonzeroOpens hsm; 𝓘(ℝ), ℝ⟯, IsMorse I g ∧
      (∀ x : nonzeroOpens hsm, ‖s x‖ ^ 2 ≤ ε → g x = logNormSq hsm x) ∧
      (∀ x : nonzeroOpens hsm, g x ≤ Real.log ε ↔ ‖s x‖ ^ 2 ≤ ε) ∧
      HasCompactSupport (fun x ↦ g x - logNormSq hsm x) ∧
      (∀ x ∈ criticalPoints I g, Module.finrank ℝ V / 2 ≤ manifoldMorseIndex I g x) ∧
      IsRegularValue I 𝓘(ℝ) g (Real.log ε) ∧
      (∀ b, IsCompact (g ⁻¹' Set.Icc (Real.log ε) b)) ∧
      ∃ b, Real.log ε < b ∧ IsRegularValue I 𝓘(ℝ) g b ∧ {x | g x ≤ b} = Set.univ := by
  have hpos (x : nonzeroOpens hsm) : 0 < ‖s x‖ ^ 2 :=
    pow_pos (norm_pos_iff.2 (mem_nonzeroOpens.1 x.property)) 2
  have hle (x : nonzeroOpens hsm) :
      Real.log ε ≤ logNormSq hsm x ↔ ε ≤ ‖s x‖ ^ 2 := by
    rw [logNormSq_apply, Real.log_le_log_iff hε (hpos x)]
  -- The superlevel set `{log ε ≤ f}` is `{ε ≤ ‖s‖²}`, a compact subset of `M` inside `U`.
  have hS : IsCompact {y : M | ε ≤ ‖s y‖ ^ 2} :=
    (isClosed_le continuous_const
      ((contMDiff_norm_sq_bundle I ∞ F' E').comp hsm).continuous).isCompact
  have hSU : {y : M | ε ≤ ‖s y‖ ^ 2} ⊆ nonzeroOpens hsm := fun y hy ↦
    mem_nonzeroOpens.2 fun h ↦ by simp [h] at hy; linarith
  have hK : IsCompact (logNormSq hsm ⁻¹' Set.Ici (Real.log ε)) := by
    have he : logNormSq hsm ⁻¹' Set.Ici (Real.log ε) =
        Subtype.val ⁻¹' {y : M | ε ≤ ‖s y‖ ^ 2} := Set.ext fun x ↦ hle x
    rw [he, Subtype.isCompact_iff, Set.image_preimage_eq_inter_range, Subtype.range_coe,
      Set.inter_eq_left.2 hSU]
    exact hS
  have hcrit' (x : nonzeroOpens hsm) (hx : x ∈ criticalPoints I (logNormSq hsm)) :
      Real.log ε < logNormSq hsm x := by
    rw [coe_logNormSq, mem_criticalPoints_comp_subtypeVal] at hx
    refine lt_of_not_ge fun h ↦ hcrit x (hpos x) ?_ hx
    rwa [logNormSq_apply, Real.log_le_log_iff (hpos x) hε] at h
  obtain ⟨g, -, hgM, hgf, hIic, hgc, hgi, hreg, hgK, b, hεb, hb, hgb⟩ :=
    (J.restrictOpen (nonzeroOpens hsm)).exists_isMorse_eqOn_preimage_Iic hK hcrit' hneg
      Filter.univ_mem
  have hgle (x : nonzeroOpens hsm) : g x ≤ Real.log ε ↔ ‖s x‖ ^ 2 ≤ ε := by
    have h := Set.ext_iff.1 hIic x
    simp only [Set.mem_preimage, Set.mem_Iic] at h
    rw [h, logNormSq_apply, Real.log_le_log_iff (hpos x) hε]
  refine ⟨g, hgM, fun x hx ↦ hgf ?_, hgle, hgc, hgi, hreg,
    fun b ↦ hgK.of_isClosed_subset (isClosed_Icc.preimage (map_continuous g))
      (Set.preimage_mono Set.Icc_subset_Ici_self),
    b, hεb, hb, Set.eq_univ_of_forall fun x ↦ (hgb x).le⟩
  rw [Set.mem_preimage, Set.mem_Iic, logNormSq_apply]
  exact Real.log_le_log (hpos x) hx

/-- **A relative CW model of `{s ≠ 0}` over `{0 < ‖s‖² ≤ ε}`.** In the setting of
`SymplecticGeometry.exists_isMorse_eqOn_logNormSq_of_isComplexNegativeAt`, write
`A = {x | 0 < ‖s x‖² ≤ ε}` and `W = {x | s x ≠ 0}`, the set of `nonzeroOpens hsm`. Then `A` has
the homotopy extension property in `W`, and `W` is homotopy equivalent to a Hausdorff relative CW
complex `X`, in the universe of `M`, over the image of a closed embedding `j : A → X`, with no
cell of dimension less than `dim M / 2`, by a homotopy equivalence `h` with `h (j a) = a`. -/
theorem exists_relCWComplex_homotopyEquiv_nonzeroOpens_of_isComplexNegativeAt
    [CompactSpace M] [T2Space M]
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, F')) ∞ fun y ↦ TotalSpace.mk' F' y (s y))
    (hneg : ∀ x ∈ criticalPoints I (logNormSq hsm),
      (J.restrictOpen (nonzeroOpens hsm)).IsComplexNegativeAt (logNormSq hsm) x)
    {ε : ℝ} (hε : 0 < ε)
    (hcrit : ∀ x : M, 0 < ‖s x‖ ^ 2 → ‖s x‖ ^ 2 ≤ ε →
      x ∉ criticalPoints I (fun y ↦ Real.log (‖s y‖ ^ 2))) :
    (∀ hAW : {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε} ⊆ (nonzeroOpens hsm : Set M),
      HasHomotopyExtensionProperty (Set.range (ContinuousMap.inclusion hAW))) ∧
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X)
      (j : C({x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε}, X))
      (_ : RelCWComplex (Set.univ : Set X) (Set.range j))
      (h : X ≃ₕ (nonzeroOpens hsm : Set M)),
      IsClosedEmbedding j ∧ (∀ a, (h (j a) : M) = a) ∧
      ∀ m < Module.finrank ℝ V / 2, IsEmpty (RelCWComplex.cell (Set.univ : Set X) m) := by
  set U := nonzeroOpens hsm
  set A : Set M := {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε}
  obtain ⟨g, hgM, -, hgle, -, hgi, hreg, hgK, b, hεb, hb, hgb⟩ :=
    exists_isMorse_eqOn_logNormSq_of_isComplexNegativeAt hsm hneg hε hcrit
  have hpos (x : U) : 0 < ‖s x‖ ^ 2 := pow_pos (norm_pos_iff.2 (mem_nonzeroOpens.1 x.property)) 2
  have hAU : A ⊆ (U : Set M) := fun x hx ↦ mem_nonzeroOpens.2 fun h ↦ by simp [A, h] at hx
  -- `A` is the sublevel set `{g ≤ log ε}`, read in `M`.
  have hset : {x : U | g x ≤ Real.log ε} = Subtype.val ⁻¹' A := by
    ext x
    exact (hgle x).trans ⟨fun hx ↦ ⟨hpos x, hx⟩, And.right⟩
  let eA : A ≃ₜ {x : U | g x ≤ Real.log ε} :=
    (Homeomorph.Set.preimageVal hAU).symm.trans (Homeomorph.setCongr hset.symm)
  let eW : {x : U | g x ≤ b} ≃ₜ (U : Set M) :=
    (Homeomorph.setCongr hgb).trans (Homeomorph.Set.univ U)
  have heA (a : A) : ((eA a : U) : M) = a := by
    simp only [eA, Homeomorph.trans_apply, Homeomorph.Set.preimageVal_symm_apply,
      Homeomorph.setCongr_apply]
  have heW (y : {x : U | g x ≤ b}) : (eW y : M) = (y : U) := rfl
  refine ⟨fun hAW ↦ ?_, ?_⟩
  · have hA := hasHomotopyExtensionProperty_sublevel_of_isRegularValue g.contMDiff hεb (hgK b) hreg
    -- Mathlib states no coercion lemma for `ContinuousMap.inclusion`, whose underlying map is
    -- `Set.inclusion` by definition.
    have hr : Set.range (ContinuousMap.inclusion hAW) = {x : U | g x ≤ Real.log ε} :=
      (Set.range_inclusion hAW).trans hset.symm
    -- The subtype of `U` as a set of `M` is the subtype of `U` itself.
    rw [hr]
    exact hA
  -- Start from `A`, a CW complex relative to itself with no cells.
  let := relCWComplexSelf (Set.univ : Set A) isClosed_univ
  obtain ⟨X, _, _, j, D', _, h, hD', hj, -, hh, e, -⟩ :=
    hgM.exists_relCWComplex_extension_homotopyEquiv_sublevel hεb.le (hgK b) hreg hb A Set.univ
      eA.toHomotopyEquiv
  rw [Set.image_univ] at hD'
  subst hD'
  refine ⟨X, _, ‹_›, j, ‹_›, h.trans eW.toHomotopyEquiv, hj, fun a ↦ ?_, fun m hm ↦ ?_⟩
  · rw [ContinuousMap.HomotopyEquiv.trans_apply, Homeomorph.coe_toHomotopyEquiv, heW, hh,
      Homeomorph.coe_toHomotopyEquiv, heA]
  -- The new cells are indexed by critical points, of index at least `dim M / 2`.
  have : IsEmpty {x ∈ criticalPoints I g ∩ g ⁻¹' Set.Ioc (Real.log ε) b |
      manifoldMorseIndex I g x = m} :=
    ⟨fun ⟨x, ⟨hx, _⟩, hxm⟩ ↦ absurd (hgi x hx) (by omega)⟩
  exact (e m).isEmpty

variable [FiniteDimensional ℝ F'] [ContMDiffVectorBundle ∞ F' E' I]

/-- **A relative CW model of `M` over the zero set.** On a compact Hausdorff boundaryless
manifold, let `s` be a smooth section (`hsm`) of the finite-rank bundle `E'` whose
linearization is surjective at each zero, and such that `logNormSq hsm` is complex negative for
`J.restrictOpen (nonzeroOpens hsm)` at each of its critical points. Then `M` is homotopy
equivalent to a Hausdorff relative CW complex `X`, in the universe of `M`, over the image of a
closed embedding `j` of the zero set `Z = {x | s x = 0}`, with no cell of dimension less than
`dim M / 2`, by a homotopy equivalence `h` with `h (j z) = z`. -/
theorem exists_relCWComplex_homotopyEquiv_zeroSet_of_isComplexNegativeAt
    [CompactSpace M] [T2Space M]
    (hsm : ContMDiff I (I.prod 𝓘(ℝ, F')) ∞ fun y ↦ TotalSpace.mk' F' y (s y))
    (hsurj : ∀ x, s x = 0 →
      Function.Surjective (sectionLinearization (F := F') I id s x))
    (hneg : ∀ x ∈ criticalPoints I (logNormSq hsm),
      (J.restrictOpen (nonzeroOpens hsm)).IsComplexNegativeAt (logNormSq hsm) x) :
    ∃ (X : Type u) (_ : TopologicalSpace X) (_ : T2Space X) (j : C({x : M | s x = 0}, X))
      (_ : RelCWComplex (Set.univ : Set X) (Set.range j)) (h : X ≃ₕ M),
      IsClosedEmbedding j ∧ (∀ z, h (j z) = z) ∧
      ∀ m < Module.finrank ℝ V / 2, IsEmpty (RelCWComplex.cell (Set.univ : Set X) m) := by
  -- A compact manifold is second countable, as the tube retraction asks.
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact G M
  have hcont : Continuous fun y ↦ ‖s y‖ ^ 2 :=
    ((contMDiff_norm_sq_bundle I ∞ F' E').comp hsm).continuous
  -- Choose `ε` below the thresholds of the tube retraction and of the critical points.
  obtain ⟨ε₁, hε₁, hret⟩ := exists_pos_forall_retraction_sublevel_norm_sq hsm hsurj
  obtain ⟨ε₂, hε₂, hcrit⟩ :=
    exists_pos_forall_notMem_criticalPoints_log_norm_sq hsm hsurj (by simp)
  set ε := min ε₁ ε₂
  have hε : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨hZT, r, hr, hr'⟩ := hret ε hε (min_le_left _ _)
  obtain ⟨hHEP, X, _, _, j, _, h, hj, hh, hcell⟩ :=
    exists_relCWComplex_homotopyEquiv_nonzeroOpens_of_isComplexNegativeAt hsm hneg hε
      fun x h0 h1 ↦ hcrit x h0 (h1.trans (min_le_right _ _))
  -- `M` is the pushout of the tube `T = {‖s‖² ≤ ε}` and `W = {s ≠ 0}` along `T ∩ W`.
  have hAT : {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε} ⊆ {x | ‖s x‖ ^ 2 ≤ ε} :=
    fun _ hx ↦ hx.2
  have hAW : {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε} ⊆ (nonzeroOpens hsm : Set M) :=
    fun x hx ↦ mem_nonzeroOpens.2 fun h0 ↦ by simp [h0] at hx
  have hWT : (nonzeroOpens hsm : Set M) ∩ {x : M | ‖s x‖ ^ 2 ≤ ε} ⊆
      {x : M | 0 < ‖s x‖ ^ 2 ∧ ‖s x‖ ^ 2 ≤ ε} :=
    fun x ⟨hx', hx⟩ ↦ ⟨pow_pos (norm_pos_iff.2 (mem_nonzeroOpens.1 hx')) 2, hx⟩
  have hcover : interior (nonzeroOpens hsm : Set M) ∪
      interior {x : M | ‖s x‖ ^ 2 ≤ ε} = Set.univ := by
    rw [(nonzeroOpens hsm).isOpen.interior_eq]
    refine Set.eq_univ_of_forall fun x ↦ ?_
    by_cases hx : s x = 0
    · exact Or.inr (interior_maximal (t := {y | ‖s y‖ ^ 2 < ε})
        (Set.ofPred_subset_ofPred.2 fun _ ↦ le_of_lt)
        (isOpen_lt hcont continuous_const) (by simp [hx, hε]))
    · exact Or.inl (mem_nonzeroOpens.2 hx)
  obtain ⟨X', _, _, j', _, h', hj', hh', ⟨e⟩⟩ := exists_relCWComplex_homotopyEquiv_of_isPushout
    (CategoryTheory.IsPushout.of_interior_union_interior_eq_univ hAW hAT hWT hcover) (hHEP hAW)
    hZT r hr hr'.homotopic hj.isEmbedding h hh
  refine ⟨X', _, ‹_›, j', ‹_›, h', hj', hh', fun m hm ↦ ?_⟩
  have := hcell m hm
  exact (e m).isEmpty


end SymplecticGeometry

end
