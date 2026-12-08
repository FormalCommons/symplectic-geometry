/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.Basic
public import TauCeti.Geometry.Manifold.SmoothEmbedding.LocalDiffeomorph
public import TauCeti.Geometry.Manifold.TubularNeighborhood.RelativePoincare
import SymplecticGeometry.Geometry.Manifold.ContMDiff.Opens
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Opens
import SymplecticGeometry.Geometry.Manifold.MFDeriv.Opens
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.Smooth
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.SmoothFamily.Poincare
import SymplecticGeometry.Geometry.Manifold.DifferentialForm.ExtDeriv
import SymplecticGeometry.Geometry.Manifold.PartitionOfUnity
import SymplecticGeometry.Geometry.Manifold.IsManifold.SecondCountable
import SymplecticGeometry.Topology.MetricSpace.Tube

/-!
# Relative primitives near an embedded submanifold

This file derives, from Tau Ceti's relative Poincaré lemma
`TauCeti.SmoothEmbedding.exists_isSmoothForm_relative_primitive`, two kinds of primitives of
closed forms near the image of a smooth embedding, a primitive of a form that is closed only
on an open set, and a primitive of a difference of closed forms that vanishes near a closed set
on which the two forms agree.

**The difference of two closed forms.** Let `f : Q → M` be an embedding into a boundaryless
Hausdorff second-countable manifold, and let `η₀`, `η₁` be closed smooth `(k + 1)`-forms on `M`
with the same pullback to `Q`. Then on a tube `W` around `f(Q)`, inside any given open set
containing `f(Q)`, there is a smooth `k`-form `β` with `dβ = η₁ - η₀` on `W` that vanishes along
`f(Q)`. Its coordinate expressions have zero derivative at each point `f q` at which `η₁` and `η₀`
agree as forms on `T_{f q} M`. This is the first step of the relative Moser theorems
([McDuffSalamon2017], Lemma 3.2.1 and Exercise 3.2.6; [CannasdaSilva2001Lectures], Theorem 7.4). The
proof applies the relative Poincaré lemma to `η₁ - η₀` and bundles the primitive as a smooth form
on the tube, as Tau Ceti's
`TauCeti.SmoothTwoForm.exists_diffeomorph_fix_embedding_eventually_mpullback_eq` does inside its
proof.

**A form closed on an open set.** Let `θ` be a smooth `(k + 1)`-form on `M` and `U` an open set
on which `θ` is closed and at whose points `f q` it vanishes. Then on an open set `W` with
`f(Q) ∩ U ⊆ W ⊆ U`, `θ` has a smooth primitive that vanishes at each point `f q` of `W` and whose
coordinate expressions have zero derivative there. The proof applies the relative Poincaré lemma
on the open submanifold `U` to the restriction `f⁻¹(U) → U` of `f`, and pulls the primitive
back from the tube in `U` to its image `W` in `M` along the diffeomorphism
`TopologicalSpace.Opens.diffeomorphImageVal`;
`TauCeti.SmoothForm.mextDeriv_mpullback_diffeomorphImageVal_symm_eq` gives its exterior
derivative, and `TauCeti.hasFDerivAt_inChartAt_mpullback_of_apply_eq_zero`, the form of Tau
Ceti's `TauCeti.hasFDerivWithinAt_inChartAt_mpullback_of_apply_eq_zero` for a boundaryless
source model, shows that this pullback keeps the zero first jet at the points `f q`.

**One neighbourhood for all closed forms.** For a smooth embedding `j : Q → U` into an open
set `U ⊆ M`, there is one open set `V` of `M` with `j(Q) ⊆ V ⊆ U` on which every closed real
`(k + 1)`-form on `U` with zero pullback along `j` is exact
(`TauCeti.SmoothEmbedding.exists_forall_mem_exactForms`). Tau Ceti's lemma gives a tube in `U`
that does not depend on the form, and the primitive moves from the tube to its image in `M` by
`TauCeti.SmoothForm.mextDeriv_mpullback_diffeomorphImageVal_symm_eq`.

**Vanishing near a set where the forms agree.** Let `f`, `η₀` and `η₁` be as in the first
theorem, of degree `k + 2`, let `O₁` be an open set on which `η₁ = η₀`, and `L ⊆ O₁` closed.
Then the primitive `β` of `η₁ - η₀` can be chosen to vanish along `f(Q)` and on an open set
`O' ⊇ L`, on an open set `W` that contains `f(Q)` and `O'` and lies in `O ∪ O'` for any given
open `O ⊇ f(Q)`. The proof corrects the primitive `β₀` of the first theorem: on `O₁` it is
closed, so the second theorem, applied on the tube of `β₀`, gives a primitive `φ` of `β₀` near
`f(Q) ∩ O₁` with a zero first jet along `f(Q)`, which is moved from that open subset of the
tube to its image in `M` along `TopologicalSpace.Opens.diffeomorphImageVal`. For a cut-off `χ`
equal to `1` near `L` and supported in `O₁`
(`IsClosed.exists_contMDiffMap_tsupport_subset_eventually_eq_one`), the form `β₀ - d(χ φ)`
vanishes where `χ = 1`, and still at the points `f q` (`TauCeti.mextDeriv_fun_smul_apply_eq_zero`);
it is glued with `0` near `L` (`TauCeti.RoughForm.exists_eq_sub_mextDeriv_and_eq_zero`, in
`DifferentialForm/ExtDeriv.lean`). The cut-off step follows that of Tau Ceti's
`TauCeti.exists_eventuallyEq_mextDerivₗ`, for forms with values in `F` and with control at the
points `f q`.

**Prescribed pullback.** Let `f : Q → M` be a smooth embedding of boundaryless
finite-dimensional manifolds, with `M` Hausdorff and second countable, let `θ` be a closed smooth
`(k + 1)`-form on `M`, and let `β` be a smooth `k`-form on `Q` with `dβ = f^* θ`. Then on an open
neighbourhood of `f(Q)`, `θ` has a smooth primitive whose pullback along `f` is `β`.
For `β = 0` its conclusion `f^* γ = 0` is weaker than that of the relative Poincaré lemma, whose
primitive vanishes along the image as an ambient tensor and has a first-jet property there; the
theorem generalizes the pullback condition to an arbitrary `β`. The proof follows the converse
half of McDuff–Salamon's Proposition 3.5.31 ([McDuffSalamon2017]):

* `TauCeti.SmoothEmbedding.exists_mextDerivₗ_eq_and_mpullback_eq_of_leftInverse`: the theorem for
  an embedding with a smooth left inverse `ρ`. The closed forms `θ` and `d(ρ^* β)` both pull back
  to `dβ` along `f`, so the primitive of their difference from the first theorem gives a form `μ`
  vanishing along `f`, and `ρ^* β + μ` is the primitive sought.
The theorem itself applies the case of a left inverse on the open neighbourhood where the smooth
retraction of `TauCeti.SmoothEmbedding.exists_contMDiffOn_retraction` is defined, and extends the
primitive to `M` with the restriction lemmas `TauCeti.mpullback_subtypeVal_surjective`,
`TauCeti.contMDiffAt_mpullback_subtypeVal_iff` and `TauCeti.mpullback_subtypeVal_mextDeriv`.

**Primitives of `1`-forms vanishing on a star-shaped set.** The file also combines the second
kind with the radial primitives on star-shaped sets. Let `f : B → M` be a smooth embedding
of an open subset of a finite-dimensional normed space, star-convex about `c`, and let `θ` be a
closed smooth `1`-form on `M` that vanishes at the points `f z` with `z` in a set `t`, also
star-convex about `c`. Then near `f(B)` the form `θ` is `dK` for a function `K` that vanishes on
`f(t)` (`TauCeti.SmoothEmbedding.exists_mextDeriv_ofFunction_eq_and_eq_zero_of_starConvex`). The
radial primitive of `f^* θ` on `B`,
`SymplecticGeometry.exists_isSmoothFamily_mextDerivₗ_eq_of_starConvex` for a constant family,
vanishes on `t`, and the previous theorem extends it to a primitive of `θ` near `f(B)`.

**Functions with prescribed differential near a slice.** For a compact `Q`, an open set
`W ⊆ Q × ℝ` containing the slice `Q × {0}`, and a closed `1`-form `θ` on `W` that pulls back to
zero along the slice, `θ` is the differential of a function on a whole band `|t| < r` that
vanishes on the slice (`TauCeti.SmoothEmbedding.exists_pos_mfderiv_eq_of_mpullback_eq_zero`).
The prescribed pullback theorem with `β = 0` gives a primitive near the slice, a `0`-form, that
is a function vanishing on the slice; it is extended by zero to `Q × ℝ`, and the tube lemma
`IsCompact.exists_prod_ball_subset` over the compact `Q` puts a band inside the open set where
it is a primitive.

## Main results

* `TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_sub`: the primitive of `η₁ - η₀`
  on a tube around `f(Q)`.
* `TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_of_isOpen`: a primitive, near
  `f(Q) ∩ U`, of a form closed on an open set `U` and vanishing at the points `f q` of `U`.
* `TauCeti.SmoothEmbedding.exists_forall_mem_exactForms`: an open `V` with `j(Q) ⊆ V ⊆ U` on
  which every closed real form on `U` with zero pullback along `j` is exact.
* `TauCeti.SmoothEmbedding.exists_smoothForm_relative_primitive_sub_eq_zero_of_eqOn`: the
  primitive of `η₁ - η₀`, vanishing along `f(Q)` and near a closed set where `η₁ = η₀`.
* `TauCeti.SmoothEmbedding.exists_mextDeriv_eq_and_mpullback_eq`: a primitive of `θ` near
  `f(Q)` whose pullback along `f` is `β`.
* `TauCeti.SmoothEmbedding.exists_mextDeriv_ofFunction_eq_and_eq_zero_of_starConvex`: a
  primitive of a closed `1`-form near `f(B)`, for `B` star-shaped, that vanishes on `f(t)`.
* `TauCeti.SmoothEmbedding.exists_pos_mfderiv_eq_of_mpullback_eq_zero`: a function whose
  differential is a given closed `1`-form, with zero pullback to the slice, on a band around the
  slice `Q × {0}` of `Q × ℝ`, for `Q` compact, and that vanishes on the slice.

## References

* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017]
* [A. Cannas da Silva, *Lectures on Symplectic Geometry*][CannasdaSilva2001Lectures]
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

namespace TauCeti

namespace SmoothEmbedding


variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {E' H' Q : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

open TopologicalSpace in
/-- **A relative primitive of a difference of closed forms on a tube.** Let `f : Q → M` be a
smooth embedding and let `η₀`, `η₁` be closed smooth `(k + 1)`-forms on `M` with
`f^* η₁ = f^* η₀`. For every open set `O ⊇ f(Q)` there are an open set `W` with
`f(Q) ⊆ W ⊆ O` and a smooth `k`-form `β` on `W` with `dβ = η₁|_W - η₀|_W`, such that `β`
vanishes at every point `f q`, and the chart expression of `β` at `f q` has zero derivative
whenever `η₁` and `η₀` agree at `f q`. -/
theorem exists_smoothForm_relative_primitive_sub (f : SmoothEmbedding J I ∞ Q M) {k : ℕ}
    {η₀ η₁ : SmoothForm I M F (k + 1)} (h₀ : η₀.IsClosed) (h₁ : η₁.IsClosed)
    (hf : SmoothForm.mpullback f f.contMDiff η₁ = SmoothForm.mpullback f f.contMDiff η₀)
    {O : Set M} (hO : IsOpen O) (hfO : range f ⊆ O) :
    ∃ (W : Opens M) (_ : (W : Set M) ⊆ O) (hfW : range f ⊆ W) (β : SmoothForm I W F k),
      mextDeriv β.val =
        (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal η₁ -
          SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal η₀).val ∧
      (∀ q, β.val ⟨f q, hfW (mem_range_self q)⟩ = 0) ∧
      ∀ q, η₁.val (f q) = η₀.val (f q) →
        HasFDerivAt (RoughForm.inChartAt β.val ⟨f q, hfW (mem_range_self q)⟩)
          (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F)
          (extChartAt I (⟨f q, hfW (mem_range_self q)⟩ : W) ⟨f q, hfW (mem_range_self q)⟩) := by
  have hf0 : mpullback (F := F) J I f (η₁ - η₀).val = 0 := by
    have h := (SmoothForm.mpullback_eq_iff f.contMDiff (φ := η₁ - η₀) (ψ := 0)).1 <| by
      rw [map_sub, sub_eq_zero.2 hf]
    rwa [ZeroMemClass.coe_zero] at h
  obtain ⟨W, hWO, hfW, hprim⟩ := f.exists_isSmoothForm_relative_primitive (F := F) hO hfO
  obtain ⟨β, hβ, hdβ, hβ0, hβ1⟩ := hprim (r := ⊤) le_top (η₁ - η₀).isSmoothForm
    ((SmoothForm.isClosed_def _).1 (h₁.sub h₀)) hf0
  refine ⟨W, hWO, hfW, ⟨β, hβ.mem_smoothBundleForms⟩, ?_, hβ0, fun q hq ↦ hβ1 q ?_⟩
  · rw [hdβ, ← map_sub]
    exact (SmoothForm.coe_mpullback _ _ _).symm
  · rw [SmoothBundleForm.sub_apply, hq, sub_self]

open TopologicalSpace in
/-- **A relative primitive of a form closed on an open set.** Let `f : Q → M` be a smooth
embedding, `U ⊆ M` open, and `θ` a smooth `(k + 1)`-form on `M` that is closed at every point of
`U` and vanishes at every point `f q` in `U`. Then there are an open set `W` with
`f(Q) ∩ U ⊆ W ⊆ U` and a smooth `k`-form `φ` on `W` with `dφ = θ|_W`, such that `φ` vanishes at
every point `f q` of `W` and its chart expression at each such point has zero derivative. -/
theorem exists_smoothForm_relative_primitive_of_isOpen (f : SmoothEmbedding J I ∞ Q M) {k : ℕ}
    {θ : SmoothForm I M F (k + 1)} {U : Set M} (hU : IsOpen U)
    (hθU : ∀ x ∈ U, mextDeriv θ.val x = 0) (hθf : ∀ q, f q ∈ U → θ.val (f q) = 0) :
    ∃ (W : Opens M) (_ : (W : Set M) ⊆ U) (hfW : range f ∩ U ⊆ W) (φ : SmoothForm I W F k),
      mextDeriv φ.val = (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal θ).val ∧
      (∀ q (hq : f q ∈ U), φ.val ⟨f q, hfW ⟨mem_range_self q, hq⟩⟩ = 0) ∧
      ∀ q (hq : f q ∈ U),
        HasFDerivAt (RoughForm.inChartAt φ.val ⟨f q, hfW ⟨mem_range_self q, hq⟩⟩)
          (0 : E →L[ℝ] E [⋀^Fin k]→L[ℝ] F)
          (extChartAt I (⟨f q, hfW ⟨mem_range_self q, hq⟩⟩ : W)
            ⟨f q, hfW ⟨mem_range_self q, hq⟩⟩) := by
  -- The restriction `g : f⁻¹(U) → U` of `f`, and the restriction `η` of `θ` to `U`.
  let V : Opens M := ⟨U, hU⟩
  let P : Opens Q := ⟨f ⁻¹' U, hU.preimage f.contMDiff.continuous⟩
  let g : SmoothEmbedding J I ∞ P V :=
    (f.compLocalDiffeomorph Subtype.val isLocalDiffeomorph_subtype_val
      Topology.IsEmbedding.subtypeVal).codRestrict V fun p ↦ by
        rw [compLocalDiffeomorph_apply]
        exact p.property
  have hg (p : P) : (g p : M) = f p := by
    rw [val_codRestrict_apply, compLocalDiffeomorph_apply]
  let η := mpullback (F := F) I I (Subtype.val : V → M) θ.val
  have hηx (x : V) : η x = θ.val x := mpullback_subtype_val_apply _ x
  have hη : IsSmoothForm I ∞ η := by
    simpa only [SmoothForm.coe_mpullback] using
      (SmoothForm.mpullback (Subtype.val : V → M) contMDiff_subtypeVal θ).isSmoothForm
  have hdη : mextDeriv η = 0 := by
    rw [← mpullback_subtypeVal_mextDeriv]
    funext x
    rw [mpullback_subtype_val_apply, hθU x x.property]
    -- `0 x` and `0` are the zero of the fibre, reached through two instances of `Zero`.
    rfl
  have hgη : mpullback J I g η = 0 :=
    funext fun p ↦ mpullback_apply_eq_zero (by rw [hηx, hg]; exact hθf p p.property)
  -- A relative primitive `β` of `η` on a tube `T` in `U`.
  obtain ⟨T, -, hgT, hprim⟩ := g.exists_isSmoothForm_relative_primitive (F := F) isOpen_univ
    (subset_univ _)
  obtain ⟨β, hβ, hdβ, hβ0, hβ1⟩ := hprim (r := ⊤) le_top hη hdη hgη
  have hfT (q : Q) (hq : f q ∈ U) : (⟨f q, hq⟩ : V) ∈ T := by
    have h := hgT (mem_range_self (⟨q, hq⟩ : P))
    rwa [show g ⟨q, hq⟩ = ⟨f q, hq⟩ from Subtype.ext (hg _)] at h
  -- `φ` is the transport of `β` from `T` to its image `W` in `M`.
  let W := Opens.imageVal T
  let e := Opens.diffeomorphImageVal (I := I) (n := ∞) T
  have hfW : range f ∩ U ⊆ W := by
    rintro _ ⟨⟨q, rfl⟩, hq⟩
    exact Opens.mem_imageVal.2 ⟨hq, hfT q hq⟩
  have he (q : Q) (hq : f q ∈ U) :
      e.symm ⟨f q, hfW ⟨mem_range_self q, hq⟩⟩ = ⟨g ⟨q, hq⟩, hgT (mem_range_self _)⟩ :=
    Subtype.ext (Subtype.ext (by
      rw [Opens.coe_diffeomorphImageVal_symm_apply]; exact (hg ⟨q, hq⟩).symm))
  let β' : SmoothForm I T F k := ⟨β, hβ.mem_smoothBundleForms⟩
  refine ⟨W, Opens.imageVal_le T, hfW, SmoothForm.mpullback e.symm e.symm.contMDiff β', ?_,
    fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · rw [SmoothForm.mextDeriv_mpullback_diffeomorphImageVal_symm_eq (η := SmoothForm.mpullback
        (Subtype.val : V → M) contMDiff_subtypeVal θ)
        (by rw [SmoothForm.coe_mpullback, SmoothForm.coe_mpullback]; exact hdβ),
      SmoothForm.mpullback_inclusion_mpullback_subtypeVal]
  · rw [SmoothForm.coe_mpullback]
    exact mpullback_apply_eq_zero (by rw [he]; exact hβ0 ⟨q, hq⟩)
  · rw [SmoothForm.coe_mpullback]
    refine hasFDerivAt_inChartAt_mpullback_of_apply_eq_zero
      (e.symm.contMDiff.contMDiffAt.of_le (by simp)) (by rw [he]; exact hβ0 ⟨q, hq⟩) ?_
    rw [he]
    exact (hβ1 ⟨q, hq⟩ (by rw [hηx, hg]; exact hθf q hq)).hasFDerivWithinAt

open TopologicalSpace in
/-- **A neighbourhood of the image on which closed forms with zero pullback are exact.** Let
`U ⊆ M` be open and `j : Q → U` a smooth embedding. Then there is an open set `V ⊆ U` of `M`
containing every point `j q` such that every closed smooth real `(k + 1)`-form on `U` whose
pullback along `j` vanishes is exact on `V`. The set `V` does not depend on the form or on
`k`. -/
theorem exists_forall_mem_exactForms {U : Opens M} (j : SmoothEmbedding J I ∞ Q U) :
    ∃ (V : Opens M) (hVU : V ≤ U), (∀ q, (j q : M) ∈ V) ∧
      ∀ {k : ℕ} (α : SmoothForm I U ℝ (k + 1)), mextDeriv α.val = 0 →
        SmoothForm.mpullback j j.contMDiff α = 0 →
        SmoothForm.mpullback (Opens.inclusion hVU) (contMDiff_inclusion hVU) α ∈
          exactForms I V (k + 1) := by
  obtain ⟨W, -, hjW, hW⟩ := j.exists_isSmoothForm_relative_primitive (F := ℝ) isOpen_univ
    (subset_univ _)
  refine ⟨Opens.imageVal W, Opens.imageVal_le W,
    fun q ↦ Opens.mem_imageVal.2 ⟨(j q).property, hjW ⟨q, rfl⟩⟩, fun {k} α hdα hjα ↦ ?_⟩
  obtain ⟨β, hβ, hdβ, -⟩ := hW (k := k) (r := ⊤) le_top α.isSmoothForm hdα
    (by rw [← SmoothForm.coe_mpullback _ j.contMDiff, hjα, ZeroMemClass.coe_zero])
  refine (exactForms_succ (I := I) (M := Opens.imageVal W) k).symm ▸
    ⟨SmoothForm.mpullback _ (Opens.diffeomorphImageVal (I := I) (n := ∞) W).symm.contMDiff
      ⟨β, hβ.mem_smoothBundleForms⟩, Subtype.ext ?_⟩
  rw [mextDerivₗ_apply]
  exact SmoothForm.mextDeriv_mpullback_diffeomorphImageVal_symm_eq
    (by rw [SmoothForm.coe_mpullback]; exact hdβ)

open TopologicalSpace Filter Topology in
/-- **A relative primitive vanishing near a set where the forms agree.** Let `f : Q → M` be a
smooth embedding and let `η₀`, `η₁` be closed smooth `(k + 2)`-forms on `M` with
`f^* η₁ = f^* η₀`. Let `O ⊇ f(Q)` be open, `O₁` an open set on which `η₁ = η₀`, and `L ⊆ O₁`
closed. Then there are open sets `W` and `O'` with `f(Q) ⊆ W`, `L ⊆ O' ⊆ O₁ ∩ W` and
`W ⊆ O ∪ O'`, and a smooth `(k + 1)`-form `β` on `W` with `dβ = η₁|_W - η₀|_W`, such that `β`
vanishes at every point `f q` and at every point of `O'`. -/
theorem exists_smoothForm_relative_primitive_sub_eq_zero_of_eqOn
    (f : SmoothEmbedding J I ∞ Q M) {k : ℕ} {η₀ η₁ : SmoothForm I M F (k + 2)}
    (h₀ : η₀.IsClosed) (h₁ : η₁.IsClosed)
    (hf : SmoothForm.mpullback f f.contMDiff η₁ = SmoothForm.mpullback f f.contMDiff η₀)
    {O O₁ L : Set M} (hO : IsOpen O) (hfO : range f ⊆ O) (hO₁ : IsOpen O₁)
    (hη : ∀ x ∈ O₁, η₁.val x = η₀.val x) (hL : IsClosed L) (hLO₁ : L ⊆ O₁) :
    ∃ (W : Opens M) (O' : Set M), IsOpen O' ∧ L ⊆ O' ∧ O' ⊆ O₁ ∩ W ∧ (W : Set M) ⊆ O ∪ O' ∧
      ∃ (hfW : range f ⊆ W) (β : SmoothForm I W F (k + 1)),
        mextDeriv β.val =
          (SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal η₁ -
            SmoothForm.mpullback (Subtype.val : W → M) contMDiff_subtypeVal η₀).val ∧
        (∀ q, β.val ⟨f q, hfW (mem_range_self q)⟩ = 0) ∧
        ∀ x : W, (x : M) ∈ O' → β.val x = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  -- A relative primitive `β₀` of `η₁ - η₀` on a tube `W₀`.
  obtain ⟨W₀, hW₀O, hfW₀, β₀, hdβ₀, hβ₀f, -⟩ :=
    f.exists_smoothForm_relative_primitive_sub (F := F) h₀ h₁ hf hO hfO
  have hdβ₀x (x : W₀) : mextDeriv β₀.val x = η₁.val x - η₀.val x := by
    rw [hdβ₀, ← map_sub, SmoothForm.coe_mpullback, mpullback_subtype_val_apply,
      SmoothBundleForm.sub_apply]
  -- On `W₀ ∩ O₁` the form `β₀` is closed, so it has a relative primitive `φ` there.
  let f₀ : SmoothEmbedding J I ∞ Q W₀ := f.codRestrict W₀ fun q ↦ hfW₀ (mem_range_self q)
  have hf₀ (q : Q) : ((f₀ q : W₀) : M) = f q := f.val_codRestrict_apply _ _ q
  have hf₀q (q : Q) : f₀ q = ⟨f q, hfW₀ (mem_range_self q)⟩ := Subtype.ext (hf₀ q)
  let U : Set W₀ := Subtype.val ⁻¹' O₁
  obtain ⟨W₁', -, hfW₁', φ, hdφ, hφf, hφf'⟩ :=
    f₀.exists_smoothForm_relative_primitive_of_isOpen (θ := β₀)
      (hO₁.preimage continuous_subtypeVal) (U := U)
      (fun x hx ↦ by
        rw [hdβ₀, ← map_sub, SmoothForm.coe_mpullback]
        exact mpullback_apply_eq_zero (by rw [SmoothBundleForm.sub_apply, hη x hx, sub_self]))
      (fun q _ ↦ by rw [hf₀q]; exact hβ₀f q)
  -- A cut-off `χ` equal to `1` near `L` and supported in `O₁`.
  obtain ⟨χ, hχO₁, hχ1, -⟩ := hL.exists_contMDiffMap_tsupport_subset_eventually_eq_one I hO₁ hLO₁
  let O' : Set M := interior {x | χ x = 1}
  have hχO' (x : M) (hx : x ∈ O') : χ x = 1 := interior_subset hx
  have hO'χ : O' ⊆ tsupport χ := fun x hx ↦ subset_tsupport _ (by simp [hχO' x hx])
  -- The open sets `W₁ ⊆ W₂ ⊆ W`.
  let W₁ : Opens M := Opens.imageVal W₁'
  have hW₁W₀ : (W₁ : Set M) ⊆ W₀ := Opens.imageVal_le W₁'
  let W₂ : Set M := (W₀ ∩ (tsupport χ)ᶜ) ∪ W₁
  have hW₂ : IsOpen W₂ := (W₀.isOpen.inter (isClosed_tsupport _).isOpen_compl).union W₁.isOpen
  have hW₂W₀ : W₂ ⊆ W₀ := union_subset inter_subset_left hW₁W₀
  have hfU (q : Q) (hq : f q ∈ O₁) : f₀ q ∈ U := show ((f₀ q : W₀) : M) ∈ O₁ by rw [hf₀]; exact hq
  have hfW₁ (q : Q) (hq : f q ∈ O₁) : f q ∈ W₁ := by
    have h := hfW₁' ⟨mem_range_self q, hfU q hq⟩
    exact Opens.mem_imageVal.2 ⟨hfW₀ (mem_range_self q), by rwa [hf₀q] at h⟩
  have hfW₂ : range f ⊆ W₂ := by
    rintro _ ⟨q, rfl⟩
    by_cases hq : f q ∈ tsupport χ
    · exact Or.inr (hfW₁ q (hχO₁ hq))
    · exact Or.inl ⟨hfW₀ (mem_range_self q), hq⟩
  let W : Opens M := ⟨W₂ ∪ O', hW₂.union isOpen_interior⟩
  -- The forms `b₀ = β₀` on `M` and `φ₁ = φ` on `W₁`, transported along `W₁' ≃ W₁`.
  let b₀ : RoughForm I M F (k + 1) := RoughForm.extendByZeroOfOpens β₀.val
  let e := Opens.diffeomorphImageVal (I := I) (n := ∞) W₁'
  have he (q : Q) (hq : f q ∈ O₁) :
      e.symm ⟨f q, hfW₁ q hq⟩ = ⟨f₀ q, hfW₁' ⟨mem_range_self q, hfU q hq⟩⟩ :=
    Subtype.ext (Subtype.ext (by rw [Opens.coe_diffeomorphImageVal_symm_apply, hf₀]))
  let φ₁ : SmoothForm I W₁ F k := SmoothForm.mpullback e.symm e.symm.contMDiff φ
  have hdφ₁ : mextDeriv φ₁.val = mpullback I I (Subtype.val : W₁ → M) b₀ := by
    rw [SmoothForm.mextDeriv_mpullback_diffeomorphImageVal_symm_eq hdφ, SmoothForm.coe_mpullback,
      ← mpullback_inclusion_mpullback_subtype_val (Opens.imageVal_le W₁') b₀]
    exact congrArg _ (RoughForm.mpullback_subtypeVal_extendByZeroOfOpens β₀.val).symm
  let φ' : RoughForm I M F k := RoughForm.extendByZeroOfOpens φ₁.val
  let c : RoughForm I M F k := fun x ↦ χ x • φ' x
  have hb₀ : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin (k + 1)]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin (k + 1)]→L[ℝ] F) y (b₀ y)) W₂ := fun x hx ↦
    ((contMDiffAt_mpullback_subtypeVal_iff (U := W₀) b₀ ⟨x, hW₂W₀ hx⟩).1 (by
      rw [RoughForm.mpullback_subtypeVal_extendByZeroOfOpens]
      exact β₀.contMDiff _)).contMDiffWithinAt
  have hc : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (c y)) W₂ := by
    intro x hx
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hx with ⟨-, hx⟩ | hx
    · refine ((IsSmoothForm.zero (I := I) (M := M) (F := F) (k := k) ∞).contMDiff x)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
      simp only [c, hy, Pi.zero_apply, zero_smul]
    · refine (χ.contMDiff.of_le (mod_cast le_top) x).smul_section
        ((contMDiffAt_mpullback_subtypeVal_iff (U := W₁) φ' ⟨x, hx⟩).1 ?_)
      rw [RoughForm.mpullback_subtypeVal_extendByZeroOfOpens]
      exact φ₁.contMDiff _
  -- On `O' ∩ W₂ ⊆ W₁`, `χ = 1`, so `dc = dφ' = b₀`; `B = b₀ - dc` glued with `0` on `O'`.
  have hcb (z : M) (hz : z ∈ W₂ ∩ O') : mextDeriv c z = b₀ z := by
    have hz₁ : z ∈ W₁ := hz.1.resolve_left fun h ↦ h.2 (hO'χ hz.2)
    refine (mextDeriv_congr_of_eventuallyEq ?_).trans
      ((RoughForm.mextDeriv_extendByZeroOfOpens_coe φ₁.val ⟨z, hz₁⟩).trans ?_)
    · filter_upwards [isOpen_interior.mem_nhds hz.2] with y hy
      simp only [c, φ', hχO' y hy, one_smul]
    · rw [hdφ₁, mpullback_subtype_val_apply]
  obtain ⟨B, hB, hBO', hBW⟩ := RoughForm.exists_eq_sub_mextDeriv_and_eq_zero
    (θ := η₁.val - η₀.val) hW₂ isOpen_interior hb₀ hc hcb
    (fun x hx ↦ (RoughForm.mextDeriv_extendByZeroOfOpens_coe (U := W₀) _ ⟨x, hW₂W₀ hx⟩).trans
      (hdβ₀x _))
    (fun x hx ↦ by rw [Pi.sub_apply, hη x (hχO₁ (hO'χ hx)), sub_self])
  -- `dc` vanishes at the points `f q`.
  have hdcf (q : Q) : mextDeriv c (f q) = 0 := by
    by_cases hq : f q ∈ tsupport χ
    · have hqO := hχO₁ hq
      have hqU := hfU q hqO
      have hφ₁f : φ₁.val ⟨f q, hfW₁ q hqO⟩ = 0 := by
        rw [SmoothForm.coe_mpullback]
        exact mpullback_apply_eq_zero (by rw [he q hqO]; exact hφf q hqU)
      have hφ₁f' := hasFDerivWithinAt_inChartAt_mpullback_of_apply_eq_zero
        (e.symm.contMDiff.contMDiffAt.of_le (by simp)) (φ := φ.val)
        (x := ⟨f q, hfW₁ q hqO⟩) (by rw [he q hqO]; exact hφf q hqU)
        (by rw [he q hqO]; exact (hφf' q hqU).hasFDerivWithinAt)
      rw [← SmoothForm.coe_mpullback _ e.symm.contMDiff] at hφ₁f'
      have hc' : c = RoughForm.extendByZeroOfOpens (fun y : W₁ ↦ χ y • φ₁.val y) :=
        (RoughForm.extendByZeroOfOpens_fun_smul _ _).symm
      rw [hc']
      exact (RoughForm.mextDeriv_extendByZeroOfOpens_coe _ ⟨f q, hfW₁ q hqO⟩).trans
        (mextDeriv_fun_smul_apply_eq_zero hφ₁f hφ₁f'
          ((χ.contMDiff.mdifferentiable (by simp)).comp mdifferentiable_subtypeVal _))
    · exact mextDeriv_apply_eq_zero_of_eventuallyEq_zero (by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hq] with y hy
        simp only [c, hy, Pi.zero_apply, zero_smul])
  -- `β` is the restriction of `B` to `W`.
  obtain ⟨β, hβ⟩ : ∃ β : SmoothForm I W F (k + 1),
      β.val = mpullback I I (Subtype.val : W → M) B :=
    ⟨⟨_, (isSmoothForm_mpullback_subtypeVal_of_contMDiffOn
      fun x hx ↦ (hBW x hx).1.contMDiffWithinAt).mem_smoothBundleForms⟩, rfl⟩
  refine ⟨W, O', isOpen_interior, subset_interior_iff_mem_nhdsSet.2 hχ1,
    fun x hx ↦ ⟨hχO₁ (hO'χ hx), Or.inr hx⟩,
    fun x hx ↦ hx.elim (fun h ↦ Or.inl (hW₀O (hW₂W₀ h))) Or.inr,
    fun x hx ↦ Or.inl (hfW₂ hx), β, ?_, fun q ↦ ?_, fun x hx ↦ ?_⟩
  · rw [hβ, ← mpullback_subtypeVal_mextDeriv]
    funext x
    rw [← map_sub, SmoothForm.coe_mpullback, mpullback_subtype_val_apply,
      mpullback_subtype_val_apply, (hBW x x.property).2, Pi.sub_apply, SmoothBundleForm.sub_apply]
  · rw [hβ, mpullback_subtype_val_apply, hB (f q) (hfW₂ (mem_range_self q)), hdcf q, sub_zero]
    exact (RoughForm.extendByZeroOfOpens_apply_of_mem _ _).trans (hβ₀f q)
  · rw [hβ, mpullback_subtype_val_apply]
    exact hBO' x hx

/-- **Primitives with prescribed pullback, given a smooth retraction.** Let `f : Q → M` be a
smooth embedding with a smooth left inverse `ρ : M → Q`, `θ` a closed smooth `(k + 1)`-form on `M`
and `β` a smooth `k`-form on `Q` with `dβ = f^* θ`. Then on some open neighbourhood `W` of the
image of `f`, `θ` has a smooth primitive `ξ` whose pullback along `f` is `β`. -/
theorem exists_mextDerivₗ_eq_and_mpullback_eq_of_leftInverse (f : SmoothEmbedding J I ∞ Q M)
    {ρ : M → Q} (hρ : ContMDiff I J ∞ ρ) (hρf : ρ ∘ f = _root_.id) {k : ℕ}
    {θ : SmoothForm I M F (k + 1)} (hθ : θ.IsClosed) {β : SmoothForm J Q F k}
    (hβ : mextDerivₗ J k β = SmoothForm.mpullback f f.contMDiff θ) :
    ∃ W : TopologicalSpace.Opens M, ∃ hfW : ∀ x, f x ∈ W, ∃ ξ : SmoothForm I W F k,
      mextDerivₗ I k ξ = SmoothForm.mpullback Subtype.val contMDiff_subtypeVal θ ∧
      SmoothForm.mpullback (f.codRestrict W hfW) (f.codRestrict W hfW).contMDiff ξ = β := by
  let βM := SmoothForm.mpullback ρ hρ β
  have hfβM : SmoothForm.mpullback f f.contMDiff βM = β := by
    rw [SmoothForm.mpullback_mpullback, SmoothForm.mpullback_eq_self_of_eq_id _ hρf]
  -- The closed forms `θ` and `d(ρ^* β)` have the same pullback `dβ` along `f`, so on a tube `W`
  -- their difference has a primitive `μ` vanishing along `f`.
  obtain ⟨W, -, hfW, μ, hdμ, hμ0, -⟩ := f.exists_smoothForm_relative_primitive_sub
    (SmoothForm.isClosed_mextDerivₗ βM) hθ
    (by rw [← SmoothForm.mextDerivₗ_mpullback, hfβM, hβ]) isOpen_univ (subset_univ _)
  have hval : ContMDiff I I ∞ (Subtype.val : W → M) := contMDiff_subtypeVal
  have hf' : ∀ x, f x ∈ W := fun x ↦ hfW (mem_range_self x)
  -- The primitive is `ρ^* β + μ`.
  refine ⟨W, hf', SmoothForm.mpullback Subtype.val hval βM + μ, ?_, ?_⟩
  · rw [map_add, SmoothForm.mextDerivₗ_mpullback,
      show mextDerivₗ I k μ = _ from Subtype.ext ((mextDerivₗ_apply ..).trans hdμ),
      add_sub_cancel]
  · rw [map_add, SmoothForm.mpullback_mpullback]
    simp only [f.val_comp_codRestrict W hf']
    rw [hfβM, add_eq_left]
    refine (SmoothForm.mpullback_eq_iff _).2 (funext fun x ↦ mpullback_apply_eq_zero ?_)
    rw [show f.codRestrict W hf' x = ⟨f x, hf' x⟩ from Subtype.ext (f.val_codRestrict_apply ..),
      hμ0]

/-- **Primitives with prescribed pullback near an embedded submanifold.** Let `f : Q → M` be a
smooth embedding, `θ` a closed smooth `(k + 1)`-form on `M` and `β` a smooth `k`-form on `Q` with
`dβ = f^* θ`. Then there are an open neighbourhood `U` of the image of `f` and a `k`-form `γ` on
`M`, smooth at every point of `U`, with `dγ = θ` on `U` and `f^* γ = β`. -/
theorem exists_mextDeriv_eq_and_mpullback_eq (f : SmoothEmbedding J I ∞ Q M) {k : ℕ}
    {θ : SmoothForm I M F (k + 1)} (hθ : θ.IsClosed) {β : SmoothForm J Q F k}
    (hβ : mextDerivₗ J k β = SmoothForm.mpullback f f.contMDiff θ) :
    ∃ U : Set M, IsOpen U ∧ range f ⊆ U ∧ ∃ γ : RoughForm I M F k,
      (∀ x ∈ U, ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (γ y)) x) ∧
      (∀ x ∈ U, mextDeriv γ x = θ.val x) ∧ mpullback J I f γ = β.val := by
  rcases isEmpty_or_nonempty Q with hM | hM
  · exact ⟨∅, isOpen_empty, by simp [range_eq_empty], 0, by simp, by simp,
      funext fun x ↦ isEmptyElim x⟩
  obtain ⟨W, hW, hfW, -, r, hr, hrf⟩ := f.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  -- On the open submanifold `T = W`, the map `r` is a smooth retraction.
  let T : TopologicalSpace.Opens M := ⟨W, hW⟩
  have hval : ContMDiff I I ∞ (Subtype.val : T → M) := contMDiff_subtypeVal
  have hρ : ContMDiff I J ∞ (fun y : T ↦ r y) := contMDiff_subtype_iff.2 hr
  have hfT : ∀ x, f x ∈ T := fun x ↦ hfW (mem_range_self x)
  let j := f.codRestrict T hfT
  have hvj : Subtype.val ∘ j = f := f.val_comp_codRestrict T hfT
  obtain ⟨W', hjW', ξ, hdξ, hjξ⟩ := j.exists_mextDerivₗ_eq_and_mpullback_eq_of_leftInverse hρ
    (funext fun x ↦ (congrArg r (f.val_codRestrict_apply T hfT x)).trans (hrf x))
    (hθ.mpullback _ hval) (by rw [hβ, SmoothForm.mpullback_mpullback]; simp only [hvj])
  -- Extend `ξ` from `W'` to `T`, then to `M`; both extensions are smooth at the points of `W'`.
  obtain ⟨γ', hγ'⟩ := mpullback_subtypeVal_surjective W' ξ.val
  obtain ⟨γ, hγ⟩ := mpullback_subtypeVal_surjective T γ'
  have hγs (w : W') :
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (γ' y)) (w : T) ∧
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] F)) ∞
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin k]→L[ℝ] F) y (γ y)) ((w : T) : M) := by
    have h₁ := (contMDiffAt_mpullback_subtypeVal_iff γ' w).1 (hγ' ▸ ξ.contMDiff w)
    exact ⟨h₁, (contMDiffAt_mpullback_subtypeVal_iff γ (w : T)).1 (hγ ▸ h₁)⟩
  refine ⟨TopologicalSpace.Opens.imageVal W',
    (TopologicalSpace.Opens.imageVal W').isOpen, ?_⟩
  rw [TopologicalSpace.Opens.coe_imageVal]
  refine ⟨fun _ ⟨x, hx⟩ ↦ ⟨j x, hjW' x, hx ▸ congrFun hvj x⟩, γ,
    fun _ ⟨t, ht, h⟩ ↦ h ▸ (hγs ⟨t, ht⟩).2, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have e := congrFun (mpullback_subtypeVal_mextDeriv (U := W') γ') ⟨t, ht⟩
    rw [hγ', ← mextDerivₗ_apply, hdξ, SmoothForm.coe_mpullback, mpullback_subtype_val_apply,
      SmoothForm.coe_mpullback, mpullback_subtype_val_apply, mpullback_subtype_val_apply] at e
    rw [← e, ← hγ, ← mpullback_subtypeVal_mextDeriv, mpullback_subtype_val_apply]
  · let j' := j.codRestrict W' hjW'
    have hf' : f = (Subtype.val ∘ Subtype.val) ∘ j' := by
      rw [Function.comp_assoc, j.val_comp_codRestrict W' hjW', hvj]
    rw [hf', mpullback_comp (j'.contMDiff.mdifferentiable (by simp))
      (mdifferentiable_subtypeVal.comp
        mdifferentiable_subtypeVal),
      mpullback_comp mdifferentiable_subtypeVal
        mdifferentiable_subtypeVal, hγ, hγ',
      ← SmoothForm.coe_mpullback _ j'.contMDiff, hjξ]

open TopologicalSpace in
/-- **Primitives vanishing on a star-shaped set, near an embedded star-shaped open set.** Let `B`
be an open subset of a finite-dimensional real normed space `V`, star-convex about `c`, let
`f : B → M` be a smooth embedding, and let `θ` be a closed smooth `1`-form on `M` that vanishes at
the points `f z` with `z` in a set `t`, also star-convex about `c`. Then there are an open
neighbourhood `U` of the image of `f` and a function `K : M → F`, smooth at every point of `U`,
with `dK = θ` on `U` and `K (f z) = 0` for every `z ∈ t`. -/
theorem exists_mextDeriv_ofFunction_eq_and_eq_zero_of_starConvex {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {B : Opens V} {c : V}
    (hB : StarConvex ℝ c (B : Set V)) {t : Set V} (ht : StarConvex ℝ c t)
    (f : SmoothEmbedding 𝓘(ℝ, V) I ∞ B M) {θ : SmoothForm I M F 1} (hθ : θ.IsClosed)
    (hθt : ∀ z : B, (z : V) ∈ t → θ.val (f z) = 0) :
    ∃ U : Set M, IsOpen U ∧ range f ⊆ U ∧ ∃ K : M → F,
      (∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, F) ∞ K x) ∧
      (∀ x ∈ U, mextDeriv (RoughForm.ofFunction I K) x = θ.val x) ∧
      ∀ z : B, (z : V) ∈ t → K (f z) = 0 := by
  -- The radial primitive `β` of `f^* θ` on `B`, which vanishes on `t`.
  obtain ⟨β, -, hdβ, hβ0, -⟩ := SymplecticGeometry.exists_isSmoothFamily_mextDerivₗ_eq_of_starConvex
    (N := ℝ) (J := 𝓘(ℝ, ℝ)) (k := 0) hB
    (SymplecticGeometry.isSmoothFamily_const (SmoothForm.mpullback f f.contMDiff θ))
    fun _ ↦ (SmoothForm.isClosed_iff_mextDerivₗ_eq_zero _).1 (hθ.mpullback _ f.contMDiff)
  have hβt (z : B) (hz : (z : V) ∈ t) : (β 0).val z = 0 := by
    refine hβ0 0 z fun y hy ↦ ?_
    rw [SmoothForm.coe_mpullback]
    ext w
    rw [mpullback_apply, hθt y (ht.segment_subset hz hy)]
    simp only [ContinuousAlternatingMap.coe_zero, Pi.zero_apply]
  -- Its extension near the image of `f`, by the relative Poincaré lemma.
  obtain ⟨U, hU, hfU, γ, hγs, hdγ, hγf⟩ := f.exists_mextDeriv_eq_and_mpullback_eq hθ (hdβ 0)
  rw [RoughForm.eq_ofFunction γ] at hγs hdγ hγf
  refine ⟨U, hU, hfU, fun x ↦ γ x 0, fun x hx ↦ contMDiffAt_ofFunction_iff.1 (hγs x hx), hdγ,
    fun z hz ↦ ?_⟩
  have h := congrArg (fun φ ↦ φ z 0) hγf
  simp only [mpullback_apply, RoughForm.ofFunction_apply] at h
  exact h.trans (by rw [hβt z hz, ContinuousAlternatingMap.coe_zero, Pi.zero_apply])

open TopologicalSpace in
/-- **Primitives near the slice `t = 0` of `Q × ℝ`.** Let `Q` be compact, `W` an open subset of
`Q × ℝ`, `f : Q → W` a smooth embedding with `f x = (x, 0)`, and `θ` a closed smooth `1`-form on
`W` whose pullback along `f` is zero. Then there are `r > 0`, with the band `|t| < r` inside
`W`, and a function `g : Q × ℝ → F`, smooth on that band, whose differential at each point of
the band is `θ`, and which vanishes on the slice `t = 0`. -/
theorem exists_pos_mfderiv_eq_of_mpullback_eq_zero [CompactSpace Q] [T2Space Q]
    {W : Opens (Q × ℝ)}
    (f : SmoothEmbedding J (J.prod 𝓘(ℝ)) ∞ Q W) (hf : ∀ x, (f x : Q × ℝ) = (x, 0))
    {θ : SmoothForm (J.prod 𝓘(ℝ)) W F 1} (hθ : θ.IsClosed)
    (hfθ : SmoothForm.mpullback f f.contMDiff θ = 0) :
    ∃ r : ℝ, 0 < r ∧ {p : Q × ℝ | |p.2| < r} ⊆ W ∧ ∃ g : Q × ℝ → F,
      ContMDiffOn (J.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ g {p | |p.2| < r} ∧
      (∀ p : W, |(p : Q × ℝ).2| < r → ∀ v : TangentSpace (J.prod 𝓘(ℝ)) p,
        mfderiv (J.prod 𝓘(ℝ)) 𝓘(ℝ, F) g p v = θ.val p ![v]) ∧
      ∀ x, g (x, 0) = 0 := by
  classical
  have := J.secondCountableTopology_of_sigmaCompact Q
  -- A primitive `γ` of `θ` on an open neighbourhood `U` of the image of `f`, zero along `f`.
  obtain ⟨U, hU, hfU, γ, hγs, hdγ, hγf⟩ :=
    f.exists_mextDeriv_eq_and_mpullback_eq hθ (β := 0) (by rw [map_zero, hfθ])
  rw [RoughForm.eq_ofFunction γ] at hγs hdγ hγf
  -- The function `g` extends `x ↦ γ x 0` from `W` by zero.
  let g : Q × ℝ → F := fun p ↦ if h : p ∈ W then γ ⟨p, h⟩ 0 else 0
  have hg : g ∘ Subtype.val = fun x : W ↦ γ x 0 := funext fun x ↦ by simp [g, x.property]
  -- By the tube lemma, a band `|t| < r` lies in the image of `U` in `Q × ℝ`.
  have hsub : (univ : Set Q) ×ˢ ({0} : Set ℝ) ⊆ (↑) '' U := by
    rintro ⟨x, t⟩ ⟨-, ht⟩
    obtain rfl : t = 0 := ht
    exact ⟨f x, hfU (mem_range_self x), hf x⟩
  obtain ⟨r, hr, hrU⟩ :=
    isCompact_univ.exists_prod_ball_subset (W.isOpen.isOpenMap_subtypeVal U hU) hsub
  have hband (p : Q × ℝ) (hp : |p.2| < r) : ∃ x ∈ U, (x : Q × ℝ) = p :=
    hrU ⟨mem_univ _, by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]⟩
  refine ⟨r, hr, fun p hp ↦ ?_, g, fun p hp ↦ ?_, fun p hp w ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨x, -, rfl⟩ := hband p hp
    exact x.property
  · obtain ⟨x, hx, rfl⟩ := hband p hp
    have h : ContMDiffAt (J.prod 𝓘(ℝ)) 𝓘(ℝ, F) ∞ (g ∘ Subtype.val) x :=
      hg ▸ contMDiffAt_ofFunction_iff.1 (hγs x hx)
    exact (contMDiffAt_subtype_iff.1 h).contMDiffWithinAt
  · obtain ⟨x, hx, hxp⟩ := hband p hp
    obtain rfl : x = p := Subtype.ext hxp
    rw [← Manifold.mfderiv_comp_subtype_val_apply, hg, ← mextDeriv_ofFunction_apply, hdγ x hx]
  · -- The point `(x, 0)` of `W` is `f x`, where `γ` vanishes.
    have h := congrArg (fun φ ↦ φ x 0) hγf
    simp only [mpullback_apply, RoughForm.ofFunction_apply] at h
    simp only [g, ← hf x, (f x).property, ↓reduceDIte]
    exact h.trans (by simp)

end SmoothEmbedding

end TauCeti

end
