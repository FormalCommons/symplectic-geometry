/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Lefschetz.Transversality.Derivative.Basic
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import SymplecticGeometry.Analysis.InnerProductSpace.Basic
import SymplecticGeometry.Geometry.Manifold.Projectivization.Action
import TauCeti.LinearAlgebra.Projectivization.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import SymplecticGeometry.Geometry.Manifold.VectorBundle.CauchyRiemann.OneZeroPart
import SymplecticGeometry.LinearAlgebra.Complex.DominantLinearPart.Symplectic

/-!
# The pencil map of a pair of sections

A pair `s = (s⁰, s¹)` of sections of the line bundle `PowerBundle P k` defines Donaldson's
pencil map `y ↦ [s⁰ y : s¹ y]` to the projective line `ℙ ℂ (Fin 2 → ℂ)`, away from the base
locus where both components vanish. Since a fibre of `PowerBundle P k` is a complex line and not
`ℂ`, the homogeneous coordinates are taken against a nonzero vector `e` of the fibre: the point is
`[⟪e, s⁰ y⟫ : ⟪e, s¹ y⟫]`, and changing `e` multiplies both coordinates by the same nonzero
scalar.

## Main definitions

* `SymplecticGeometry.pencilMap k s`: the map `M → ℙ ℂ (Fin 2 → ℂ)` sending `y` to
  `[⟪e, (s y).1⟫ : ⟪e, (s y).2⟫]` for `e` the first nonzero component of `s y`, and to `[1 : 0]`
  where `s y = 0`.

## Main results

* `SymplecticGeometry.pencilMap_eq_mk_inner`: the characteristic property, for any vector `e` of
  the fibre whose two coordinates do not both vanish; since the fibre is a complex line, these
  are the nonzero `e`, when `s y ≠ 0` (`vecCons_inner_ne_zero_iff_of_finrank_eq_one`).
* `SymplecticGeometry.pencilMap_eq_mk_iff`: where `s y ≠ 0`, the pencil map takes the value
  `[α : β]` exactly where `β • (s y).1 - α • (s y).2 = 0`.
* `SymplecticGeometry.pencilMap_mem_affineOpen` and `SymplecticGeometry.affineChart_pencilMap`:
  where `(s y).1 ≠ 0`, the pencil map lies in the standard affine open `affineOpen 0`, and its
  affine coordinate there is the pencil quotient `SymplecticGeometry.pencilQuotient k s y`;
  `SymplecticGeometry.pencilMap_mem_affineOpen_one` and
  `SymplecticGeometry.affineChart_one_pencilMap` are the same where `(s y).2 ≠ 0`, for the
  quotient of the swapped pair.
* `SymplecticGeometry.RescaledUnitaryCharts.pencilMap_chart_symm`: at the point
  `(D.chart k x).symm z`, the pencil map is the line spanned by the readings of the two components
  at `z`, when these do not both vanish, since both are read in the same unitary frame
  (`SymplecticGeometry.RescaledUnitaryCharts.apply_chart_symm_eq_mk`).
* `SymplecticGeometry.RescaledUnitaryCharts.contMDiffAt_pencilMap` and
  `SymplecticGeometry.RescaledUnitaryCharts.contMDiffOn_pencilMap`: off the base locus, the pencil
  map is as smooth as the readings of the components at the centres of the charts, for the real
  structure `𝓘(ℝ, Fin 1 → ℂ)` of the projective line. In the chart it is given by the readings as
  homogeneous coordinates, so this follows from
  `Projectivization.contMDiffAt_of_eventually_eq_mk_restrictScalars`, through the chart, which
  is a local diffeomorphism (Tau Ceti's `IsLocalDiffeomorphAt.contMDiffAt_comp_iff`).
* `SymplecticGeometry.mvfderiv_pencilQuotient_eq_comp` and
  `SymplecticGeometry.mvfderiv_pencilQuotient_swap_eq_comp`: where the pencil map is
  differentiable and the first (second) component of the pair does not vanish, the derivative of
  the pencil quotient (of the swapped pair) is the differential of the pencil map followed by the
  injective differential of the affine chart `affineChart 0` (`affineChart 1`) and the coordinate
  of `Fin 1 → ℂ`.
* `SymplecticGeometry.isRegularPoint_pencilMap_of_norm_dbarFunction_lt` and
  `SymplecticGeometry.isNondegenerate_ker_pencilMap_of_norm_dbarFunction_lt`: at such a point,
  if `‖∂̄f y‖ < ‖∂f y‖` for the pencil quotient `f`, the pencil map is regular at `y`, and, for
  `σ` compatible with `J` and the metric `σ(·, J ·)` on `T_y M`, `σ` is nondegenerate on the
  kernel of its differential; the `_swap_lt` forms are the same for the swapped pair, where the
  second component does not vanish. By the first item, the surjectivity and the kernel are those
  of the derivative of `f`, to which the linear-algebra statements
  `TauCeti.AlmostComplexStructure.surjective_of_norm_complexAntilinearPart_lt` and
  `TauCeti.SymplecticForm.isSymplectic_ker_of_norm_complexAntilinearPart_lt` apply, as in
  `SymplecticGeometry.Geometry.Symplectic.AsymptoticallyHolomorphic.ZeroSet`.

## References

* [S. K. Donaldson, *Lefschetz pencils on symplectic manifolds*][Donaldson1999]
* [D. McDuff and D. Salamon, *Introduction to Symplectic Topology*][McDuffSalamon2017], §7.4
-/

public section

open Bundle TauCeti Projectivization
open scoped Manifold ContDiff Topology LinearAlgebra.Projectivization

namespace SymplecticGeometry

variable {M : Type*} [TopologicalSpace M] {P : M → Type*}
  [TopologicalSpace (TotalSpace Circle P)] [∀ y, TopologicalSpace (P y)] [FiberBundle Circle P]
  [∀ y, MulAction Circleᵐᵒᵖ (P y)] [PrincipalBundle Circle P]

variable {k : ℤ} {y : M}

open Classical in
/-- The **pencil map** of a pair `s = (s⁰, s¹)` of sections of `PowerBundle P k`: the point
`[⟪e, s⁰ y⟫ : ⟪e, s¹ y⟫]` of the projective line, for `e` the first nonzero component of `s y`,
and `[1 : 0]` where `s y = 0`. Where `s y ≠ 0`, any nonzero vector `e` of the fibre gives the
same point (`SymplecticGeometry.pencilMap_eq_mk_inner`). -/
noncomputable def pencilMap (k : ℤ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (y : M) :
    ℙ ℂ (Fin 2 → ℂ) :=
  let e := if (s y).1 = 0 then (s y).2 else (s y).1
  if h : ![inner ℂ e (s y).1, inner ℂ e (s y).2] = 0 then mk ℂ ![1, 0] (by simp) else mk ℂ _ h

open Classical in
theorem pencilMap_def (k : ℤ) (s : Π y, PowerBundle P k y × PowerBundle P k y) (y : M) :
    pencilMap k s y =
      let e := if (s y).1 = 0 then (s y).2 else (s y).1
      if h : ![inner ℂ e (s y).1, inner ℂ e (s y).2] = 0 then mk ℂ ![1, 0] (by simp)
      else mk ℂ _ h :=
  (rfl)

variable {s : Π y, PowerBundle P k y × PowerBundle P k y}

/-- Where both components of the pair vanish, the pencil map is `[1 : 0]`. -/
theorem pencilMap_of_eq_zero (h : s y = 0) : pencilMap k s y = mk ℂ ![1, 0] (by simp) := by
  rw [pencilMap_def]
  simp [h]

/-- **The pencil map in homogeneous coordinates.** For any vector `e` of the fibre at `y` whose
coordinates `⟪e, (s y).1⟫` and `⟪e, (s y).2⟫` do not both vanish, the pencil map at `y` is the
point with these homogeneous coordinates. -/
theorem pencilMap_eq_mk_inner {e : PowerBundle P k y}
    (h : ![inner ℂ e (s y).1, inner ℂ e (s y).2] ≠ 0) :
    pencilMap k s y = mk ℂ _ h := by
  have he : e ≠ 0 := by
    rintro rfl
    simp at h
  have hV := PowerBundle.finrank_eq_one P k y
  have hs : s y ≠ 0 := (vecCons_inner_ne_zero_iff_of_finrank_eq_one hV he).1 h
  classical
  set e₀ := if (s y).1 = 0 then (s y).2 else (s y).1 with he₀_def
  have he₀ : e₀ ≠ 0 := by
    rw [he₀_def]
    split_ifs with h₁
    · exact fun h₂ ↦ hs (Prod.ext h₁ h₂)
    · exact h₁
  have h₀ : ![inner ℂ e₀ (s y).1, inner ℂ e₀ (s y).2] ≠ 0 :=
    (vecCons_inner_ne_zero_iff_of_finrank_eq_one hV he₀).2 hs
  rw [pencilMap_def]
  simp only [← he₀_def]
  rw [dite_eq_right_of_eq_false (eq_false h₀)]
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_ne_zero' e₀ he₀).1 hV e
  rw [eq_comm, mk_eq_mk_iff']
  exact ⟨starRingEnd ℂ c, funext (Fin.forall_fin_two.2 ⟨by simp [inner_smul_left],
    by simp [inner_smul_left]⟩)⟩

/-- **The fibres of the pencil map.** Where `s y ≠ 0`, the pencil map takes the value `[α : β]`
at `y` exactly when `β • (s y).1 - α • (s y).2 = 0`. -/
theorem pencilMap_eq_mk_iff (hs : s y ≠ 0) {α β : ℂ} (h : ![α, β] ≠ 0) :
    pencilMap k s y = mk ℂ ![α, β] h ↔ β • (s y).1 - α • (s y).2 = 0 := by
  have hV := PowerBundle.finrank_eq_one P k y
  have : Nontrivial (PowerBundle P k y) := Module.nontrivial_of_finrank_eq_succ hV
  obtain ⟨e, he⟩ := exists_ne (0 : PowerBundle P k y)
  have h₀ := (vecCons_inner_ne_zero_iff_of_finrank_eq_one hV he).2 hs
  rw [pencilMap_eq_mk_inner h₀, mk_eq_mk_iff_det_eq_zero, Matrix.det_fin_two_of, ←
    inner_eq_zero_iff_of_finrank_eq_one hV he, inner_sub_right, inner_smul_right,
    inner_smul_right]
  constructor <;> intro h' <;> linear_combination h'

/-- Where the first component of the pair does not vanish, the pencil map lies in the standard
affine open `affineOpen 0` of the projective line. -/
theorem pencilMap_mem_affineOpen (h : (s y).1 ≠ 0) : pencilMap k s y ∈ affineOpen 0 := by
  have h₀ := (vecCons_inner_ne_zero_iff_of_finrank_eq_one
    (PowerBundle.finrank_eq_one P k y) (w := s y) h).2 fun hs ↦ h (congrArg Prod.fst hs)
  rw [pencilMap_eq_mk_inner h₀, mk_mem_affineOpen_iff]
  simpa using h

/-- Where the first component of the pair does not vanish, the affine coordinate of the pencil map
in the standard affine chart `affineChart 0` is the pencil quotient. -/
theorem affineChart_pencilMap (h : (s y).1 ≠ 0) :
    affineChart 0 (pencilMap k s y) = fun _ ↦ pencilQuotient k s y := by
  have h₀ := (vecCons_inner_ne_zero_iff_of_finrank_eq_one
    (PowerBundle.finrank_eq_one P k y) (w := s y) h).2 fun hs ↦ h (congrArg Prod.fst hs)
  rw [pencilMap_eq_mk_inner h₀, affineChart_mk, pencilQuotient_def]
  funext j
  simp [inner_self_eq_norm_sq_to_K]

/-- Where the second component of the pair does not vanish, the pencil map lies in the standard
affine open `affineOpen 1` of the projective line. -/
theorem pencilMap_mem_affineOpen_one (h : (s y).2 ≠ 0) : pencilMap k s y ∈ affineOpen 1 := by
  have h₀ := (vecCons_inner_ne_zero_iff_of_finrank_eq_one
    (PowerBundle.finrank_eq_one P k y) (w := s y) h).2 fun hs ↦ h (congrArg Prod.snd hs)
  rw [pencilMap_eq_mk_inner h₀, mk_mem_affineOpen_iff]
  simpa using h

/-- Where the second component of the pair does not vanish, the affine coordinate of the pencil
map in the standard affine chart `affineChart 1` is the pencil quotient of the swapped pair. -/
theorem affineChart_one_pencilMap (h : (s y).2 ≠ 0) :
    affineChart 1 (pencilMap k s y) = fun _ ↦ pencilQuotient k (fun y ↦ (s y).swap) y := by
  have h₀ := (vecCons_inner_ne_zero_iff_of_finrank_eq_one
    (PowerBundle.finrank_eq_one P k y) (w := s y) h).2 fun hs ↦ h (congrArg Prod.snd hs)
  rw [pencilMap_eq_mk_inner h₀, affineChart_mk, pencilQuotient_def]
  funext j
  simp [inner_self_eq_norm_sq_to_K, Subsingleton.elim j 0]

namespace RescaledUnitaryCharts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {ι : Type*} [Fintype ι]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ x, TopologicalSpace (P x)]
  [FiberBundle Circle P] [∀ x, MulAction Circleᵐᵒᵖ (P x)] [PrincipalBundle Circle P]
  [ContMDiffFiberBundle ∞ Circle P I (𝓡 1)]
  {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {α : SmoothForm (I.prod (𝓡 1)) (ManifoldTotalSpace Circle P) ℝ 1} {k₀ : ℕ} {ρ₀ : ℝ}
  (D : RescaledUnitaryCharts P σ J α ι k₀ ρ₀)

/-- **The pencil map in a chart.** At the point `(D.chart k x).symm z`, the pencil map is the
point of the projective line whose homogeneous coordinates are the readings at `z` of the two
components of the pair, when these do not both vanish: the unitary frame in which both are read
cancels. -/
theorem pencilMap_chart_symm (k : ℕ) (x : M) (s : Π y, PowerBundle P k y × PowerBundle P k y)
    (z : StdSpace ι)
    (h : ![D.reading k x (fun y ↦ (s y).1) z, D.reading k x (fun y ↦ (s y).2) z] ≠ 0) :
    pencilMap k s ((D.chart k x).symm z) = Projectivization.mk ℂ _ h := by
  set y := (D.chart k x).symm z
  -- The coordinate in the frame, as a linear isometry of the fibre onto `ℂ`.
  set L : PowerBundle P k y ≃ₗᵢ[ℂ] ℂ :=
    (AssociatedBundle.mkLinearIsometryEquiv ℂ Circle (D.frame k x y)).symm.trans
      PowerModel.toComplex
  have hL (t : Π y, PowerBundle P k y) : L (t y) = D.reading k x t z := by
    rw [reading_def, LinearIsometryEquiv.trans_apply]
  have hinner (v : PowerBundle P k y) : inner ℂ (L.symm 1) v = L v := by
    rw [← L.inner_map_map, LinearIsometryEquiv.apply_symm_apply]
    simp
  have hcoords : ![inner ℂ (L.symm 1) (s y).1, inner ℂ (L.symm 1) (s y).2] =
      ![D.reading k x (fun y ↦ (s y).1) z, D.reading k x (fun y ↦ (s y).2) z] := by
    rw [hinner, hinner, ← hL (fun y ↦ (s y).1), ← hL (fun y ↦ (s y).2)]
  rw [pencilMap_eq_mk_inner (hcoords ▸ h)]
  simp only [hcoords]

/-- **The pencil map is smooth off the base locus.** For `k₀ ≤ k`, if the readings of both
components of the pair in the chart centred at `y` are `C^n` at `0` and `s y ≠ 0`, then the pencil
map is `C^n` at `y`, for the real structure of the projective line. -/
theorem contMDiffAt_pencilMap {n : ℕ∞} {k : ℕ} (hk : k₀ ≤ k)
    {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M}
    (h₀ : ContDiffAt ℝ n (D.reading k y (fun y ↦ (s y).1)) 0)
    (h₁ : ContDiffAt ℝ n (D.reading k y (fun y ↦ (s y).2)) 0) (hs : s y ≠ 0) :
    ContMDiffAt I 𝓘(ℝ, Fin 1 → ℂ) n (pencilMap k s) y := by
  set F : StdSpace ι → Fin 2 → ℂ :=
    fun z ↦ ![D.reading k y (fun y ↦ (s y).1) z, D.reading k y (fun y ↦ (s y).2) z]
  have hF : ContDiffAt ℝ n F 0 :=
    contDiffAt_pi.2 (Fin.forall_fin_two.2 ⟨by simpa [F] using h₀, by simpa [F] using h₁⟩)
  have hF0 : F 0 ≠ 0 := by
    intro h0
    apply hs
    have h0' := congrFun h0
    simp only [F, Fin.forall_fin_two, Pi.zero_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0'
    rw [reading_eq_zero_iff, D.chart_symm_zero hk, reading_eq_zero_iff, D.chart_symm_zero hk] at h0'
    exact Prod.ext h0'.1 h0'.2
  have hf : ∀ᶠ z in 𝓝 0, ∃ hz : F z ≠ 0,
      (pencilMap k s ∘ (D.chart k y).symm) z = Projectivization.mk ℂ (F z) hz := by
    filter_upwards [hF.continuousAt.eventually_ne hF0] with z hz
    exact ⟨hz, D.pencilMap_chart_symm k y s z hz⟩
  have hg := contMDiffAt_of_eventually_eq_mk_restrictScalars hF.contMDiffAt hf
  have hloc := (D.chart k y).symm.isLocalDiffeomorphAt _ _ _ (D.zero_mem_chart_target hk y)
  rw [hloc.contMDiffAt_comp_iff (by exact_mod_cast le_top)] at hg
  rwa [D.chart_symm_zero hk y] at hg

/-- **The pencil map is smooth off the base locus.** For `k₀ ≤ k`, if the readings of both
components of the pair are `C^n` at the centre of the chart centred at every point, then the
pencil map is `C^n` on the set where `s y ≠ 0`, for the real structure of the projective line. -/
theorem contMDiffOn_pencilMap {n : ℕ∞} {k : ℕ} (hk : k₀ ≤ k)
    {s : Π y, PowerBundle P k y × PowerBundle P k y}
    (h₀ : ∀ y, ContDiffAt ℝ n (D.reading k y (fun y ↦ (s y).1)) 0)
    (h₁ : ∀ y, ContDiffAt ℝ n (D.reading k y (fun y ↦ (s y).2)) 0) :
    ContMDiffOn I 𝓘(ℝ, Fin 1 → ℂ) n (pencilMap k s) {y | s y ≠ 0} := fun y hy ↦
  (D.contMDiffAt_pencilMap hk (h₀ y) (h₁ y) hy).contMDiffWithinAt

end RescaledUnitaryCharts

section Regular

open scoped InnerProductSpace

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {P : M → Type*} [TopologicalSpace (TotalSpace Circle P)] [∀ y, TopologicalSpace (P y)]
  [FiberBundle Circle P] [∀ y, MulAction Circleᵐᵒᵖ (P y)] [PrincipalBundle Circle P]
  {k : ℤ} {s : Π y, PowerBundle P k y × PowerBundle P k y} {y : M}

/-- Where the pencil map lies in the affine open `affineOpen 0`, its affine coordinate is the
pencil quotient: either the first component of the pair does not vanish
(`SymplecticGeometry.affineChart_pencilMap`), or both vanish and both sides are `0`. -/
theorem affineChart_pencilMap_of_mem_affineOpen (h : pencilMap k s y ∈ affineOpen 0) :
    affineChart 0 (pencilMap k s y) = fun _ ↦ pencilQuotient k s y := by
  by_cases h₁ : (s y).1 = 0
  · by_cases h₂ : (s y).2 = 0
    · have hs : s y = 0 := Prod.ext h₁ h₂
      rw [pencilMap_of_eq_zero hs, pencilQuotient_eq_zero_of_fst_eq_zero h₁, affineChart_mk]
      simp
    · have h₀ := (vecCons_inner_ne_zero_iff_of_finrank_eq_one
        (PowerBundle.finrank_eq_one P k y) (w := s y) h₂).2 fun hs ↦ h₂ (congrArg Prod.snd hs)
      rw [pencilMap_eq_mk_inner h₀, mk_mem_affineOpen_iff] at h
      simp [h₁] at h
  · exact affineChart_pencilMap h₁

/-- Where the pencil map lies in the affine open `affineOpen 1`, the second component of the pair
does not vanish. -/
theorem snd_ne_zero_of_pencilMap_mem_affineOpen_one (h : pencilMap k s y ∈ affineOpen 1) :
    (s y).2 ≠ 0 := by
  intro h₂
  by_cases h₁ : (s y).1 = 0
  · rw [pencilMap_of_eq_zero (Prod.ext h₁ h₂), mk_mem_affineOpen_iff] at h
    simp at h
  · have h₀ := (vecCons_inner_ne_zero_iff_of_finrank_eq_one
      (PowerBundle.finrank_eq_one P k y) (w := s y) h₁).2 fun hs ↦ h₁ (congrArg Prod.fst hs)
    rw [pencilMap_eq_mk_inner h₀, mk_mem_affineOpen_iff] at h
    simp [h₂] at h

/-- The standard affine chart `i` of the projective line, for its real structure, followed by the
coordinate of `Fin 1 → ℂ`, has an injective differential on the affine open `affineOpen i`. -/
private theorem injective_proj_comp_mvfderiv_affineChart {i : Fin 2} {p : ℙ ℂ (Fin 2 → ℂ)}
    (hp : p ∈ affineOpen i) :
    Function.Injective (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0 ∘L
      mvfderiv 𝓘(ℝ, Fin 1 → ℂ) (affineChart i) p) := by
  have h := (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, Fin 1 → ℂ))
    (affineOpenPartialHomeomorph_mem_atlas (𝕜 := ℂ) i)).mfderiv_bijective (by simpa using hp)
  rw [coe_affineOpenPartialHomeomorph] at h
  refine fun a b hab ↦ h.1 (funext fun j ↦ ?_)
  rw [Subsingleton.elim j 0]
  simp only [ContinuousLinearMap.comp_apply, mvfderiv_apply_eq_mfderiv_apply] at hab
  -- A tangent vector of the model space `Fin 1 → ℂ` is a vector of it, to which `proj 0` applies.
  exact (ContinuousLinearMap.proj_apply (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0 _).symm.trans
    (hab.trans (ContinuousLinearMap.proj_apply (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0 _))

/-- The chain rule through an affine chart: if `g` is the affine coordinate of the pencil map
wherever this lies in `affineOpen i`, then at a point where the pencil map lies in `affineOpen i`
and is differentiable, the derivative of `g` is that of the pencil map followed by the
differential of the chart and the coordinate of `Fin 1 → ℂ`. -/
private theorem mvfderiv_eq_comp_mfderiv_pencilMap {i : Fin 2} {g : M → ℂ}
    (hg : ∀ y', pencilMap k s y' ∈ affineOpen i → affineChart i (pencilMap k s y') = fun _ ↦ g y')
    (hy : pencilMap k s y ∈ affineOpen i)
    (hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y) :
    mvfderiv I g y = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0 ∘L
      mvfderiv 𝓘(ℝ, Fin 1 → ℂ) (affineChart i) (pencilMap k s y)) ∘L
        mfderiv I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y := by
  have hev : g =ᶠ[𝓝 y] (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0 :
      (Fin 1 → ℂ) → ℂ) ∘ (affineChart i ∘ pencilMap k s) := by
    filter_upwards [hp.continuousAt.preimage_mem_nhds ((isOpen_affineOpen i).mem_nhds hy)]
      with y' hy'
    simp [hg y' hy']
  have hc : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (affineChart i)
      (pencilMap k s y) := by
    have h := (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, Fin 1 → ℂ))
      (affineOpenPartialHomeomorph_mem_atlas (𝕜 := ℂ) i)).mdifferentiableAt
      (by simpa using hy)
    rwa [coe_affineOpenPartialHomeomorph] at h
  ext v
  rw [hev.mvfderiv_eq, mvfderiv_comp_apply_of_differentiableAt
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0).differentiableAt
    (hc.comp y hp), mvfderiv_apply_eq_mfderiv_apply, mfderiv_comp y hc hp]
  simp

/-- **The derivative of the pencil quotient through the pencil map.** Where the first component
of the pair does not vanish and the pencil map is differentiable, the derivative of the pencil
quotient is that of the pencil map, followed by the differential of the affine chart
`affineChart 0` and the coordinate of `Fin 1 → ℂ`. -/
theorem mvfderiv_pencilQuotient_eq_comp (h : (s y).1 ≠ 0)
    (hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y) :
    mvfderiv I (pencilQuotient k s) y =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0 ∘L
        mvfderiv 𝓘(ℝ, Fin 1 → ℂ) (affineChart 0) (pencilMap k s y)) ∘L
          mfderiv I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y :=
  mvfderiv_eq_comp_mfderiv_pencilMap (fun _ ↦ affineChart_pencilMap_of_mem_affineOpen)
    (pencilMap_mem_affineOpen h) hp

/-- **The derivative of the swapped pencil quotient through the pencil map.** Where the second
component of the pair does not vanish and the pencil map is differentiable, the derivative of the
pencil quotient of the swapped pair is that of the pencil map, followed by the differential of
the affine chart `affineChart 1` and the coordinate of `Fin 1 → ℂ`. -/
theorem mvfderiv_pencilQuotient_swap_eq_comp (h : (s y).2 ≠ 0)
    (hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y) :
    mvfderiv I (pencilQuotient k (fun y ↦ (s y).swap)) y =
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℂ) 0 ∘L
        mvfderiv 𝓘(ℝ, Fin 1 → ℂ) (affineChart 1) (pencilMap k s y)) ∘L
          mfderiv I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y :=
  mvfderiv_eq_comp_mfderiv_pencilMap
    (fun _ hy' ↦ affineChart_one_pencilMap (snd_ne_zero_of_pencilMap_mem_affineOpen_one hy'))
    (pencilMap_mem_affineOpen_one h) hp

/-- If `g` is the affine coordinate of the pencil map wherever this lies in `affineOpen i`, then at
a point of `affineOpen i` where the pencil map is differentiable, the kernel of its differential
is that of the derivative of `g`. -/
private theorem ker_mfderiv_pencilMap_eq {i : Fin 2} {g : M → ℂ}
    (hg : ∀ y', pencilMap k s y' ∈ affineOpen i → affineChart i (pencilMap k s y') = fun _ ↦ g y')
    (hy : pencilMap k s y ∈ affineOpen i)
    (hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y) :
    (mfderiv I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y).ker = (mvfderiv I g y).ker := by
  ext v
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    mvfderiv_eq_comp_mfderiv_pencilMap hg hy hp, ContinuousLinearMap.comp_apply]
  exact (map_eq_zero_iff _ (injective_proj_comp_mvfderiv_affineChart hy)).symm

/-- If `g` is the affine coordinate of the pencil map wherever this lies in `affineOpen i`, then at
a point of `affineOpen i` where the pencil map is differentiable and `g` has a surjective
derivative, the pencil map is regular. -/
private theorem isRegularPoint_pencilMap_of_surjective {i : Fin 2} {g : M → ℂ}
    (hg : ∀ y', pencilMap k s y' ∈ affineOpen i → affineChart i (pencilMap k s y') = fun _ ↦ g y')
    (hy : pencilMap k s y ∈ affineOpen i)
    (hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y)
    (h : Function.Surjective (mvfderiv I g y)) :
    IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y := by
  rw [mvfderiv_eq_comp_mfderiv_pencilMap hg hy hp, ContinuousLinearMap.coe_comp] at h
  exact isRegularPoint_iff.2 (h.of_comp_left (injective_proj_comp_mvfderiv_affineChart hy))

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {J : SmoothAlmostComplexStructure I M}

/-- A function to `ℂ` whose `∂bar` has smaller operator norm than its `∂` at `y`, for any metric
on `T_y M`, has a surjective derivative at `y`. -/
private theorem surjective_mvfderiv_of_norm_dbarFunction_lt {g : M → ℂ}
    (h : ‖J.dbarFunction g y‖ < ‖J.delFunction g y‖) : Function.Surjective (mvfderiv I g y) := by
  refine AlmostComplexStructure.surjective_of_norm_complexAntilinearPart_lt
    (J := J.almostComplexStructureAt y) (Module.finrank_self ℂ) ?_
  rwa [J.toContinuousLinearMap_almostComplexStructureAt,
    ← J.dbarFunction_eq_complexAntilinearPartContinuousLinearMap,
    ← J.delFunction_eq_complexLinearPartContinuousLinearMap]

/-- For `σ` compatible with `J` and the metric `⟪v, w⟫ = σ(v, J w)` on `T_y M`, a function to `ℂ`
whose `∂bar` has smaller operator norm than its `∂` at `y` has a kernel of its derivative at `y`
on which `σ` is nondegenerate. -/
private theorem nondegenerate_restrict_ker_mvfderiv_of_norm_dbarFunction_lt
    {σ : SmoothTwoForm I M} (hc : σ.Compatible J)
    (hgJ : ∀ v w : TangentSpace I y, ⟪v, w⟫_ℝ = σ.eval₂ y v (J y w)) {g : M → ℂ}
    (h : ‖J.dbarFunction g y‖ < ‖J.delFunction g y‖) :
    ((σ.bilinFormAt y).restrict
      (mvfderiv I g y).ker).Nondegenerate := by
  have hω (v w : TangentSpace I y) :
      hc.isNondegenerate.symplecticFormAt y v (J.almostComplexStructureAt y w) = ⟪v, w⟫_ℝ := by
    rw [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
      SmoothAlmostComplexStructure.almostComplexStructureAt_apply, hgJ]
  rw [← hc.isNondegenerate.toBilinForm_symplecticFormAt]
  refine (SymplecticForm.isSymplectic_ker_of_norm_complexAntilinearPart_lt hω
    (Module.finrank_self ℂ) ?_).nondegenerate_restrict
  rwa [J.toContinuousLinearMap_almostComplexStructureAt,
      ← J.dbarFunction_eq_complexAntilinearPartContinuousLinearMap,
      ← J.delFunction_eq_complexLinearPartContinuousLinearMap]

/-- **The pencil map is regular where `∂` of the pencil quotient dominates.** Where the first
component of the pair does not vanish, the pencil map is differentiable, and `∂bar` of the pencil
quotient has smaller operator norm than its `∂`, for any metric on `T_y M`, the pencil map is
regular at `y`. -/
theorem isRegularPoint_pencilMap_of_norm_dbarFunction_lt (h₁ : (s y).1 ≠ 0)
    (hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y)
    (h : ‖J.dbarFunction (pencilQuotient k s) y‖ < ‖J.delFunction (pencilQuotient k s) y‖) :
    IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y :=
  isRegularPoint_pencilMap_of_surjective (fun _ ↦ affineChart_pencilMap_of_mem_affineOpen)
    (pencilMap_mem_affineOpen h₁) hp (surjective_mvfderiv_of_norm_dbarFunction_lt h)

/-- **The pencil map is regular where `∂` of the swapped pencil quotient dominates.** Where the
second component of the pair does not vanish, the pencil map is differentiable, and `∂bar` of the
pencil quotient of the swapped pair has smaller operator norm than its `∂`, for any metric on
`T_y M`, the pencil map is regular at `y`. -/
theorem isRegularPoint_pencilMap_of_norm_dbarFunction_swap_lt (h₂ : (s y).2 ≠ 0)
    (hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y)
    (h : ‖J.dbarFunction (pencilQuotient k (fun y ↦ (s y).swap)) y‖ <
      ‖J.delFunction (pencilQuotient k (fun y ↦ (s y).swap)) y‖) :
    IsRegularPoint I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y :=
  isRegularPoint_pencilMap_of_surjective
    (fun _ hy' ↦ affineChart_one_pencilMap (snd_ne_zero_of_pencilMap_mem_affineOpen_one hy'))
    (pencilMap_mem_affineOpen_one h₂) hp (surjective_mvfderiv_of_norm_dbarFunction_lt h)

/-- **The kernel of the pencil map is symplectic where `∂` of the pencil quotient dominates.** Let
`σ` be compatible with `J`, and let the metric on `T_y M` be `⟪v, w⟫ = σ(v, J w)`. Where the first
component of the pair does not vanish, the pencil map is differentiable, and `∂bar` of the pencil
quotient has smaller operator norm than its `∂`, `σ` is nondegenerate on the kernel of the
differential of the pencil map at `y`. -/
theorem isNondegenerate_ker_pencilMap_of_norm_dbarFunction_lt {σ : SmoothTwoForm I M}
    (hc : σ.Compatible J) (hgJ : ∀ v w : TangentSpace I y, ⟪v, w⟫_ℝ = σ.eval₂ y v (J y w))
    (h₁ : (s y).1 ≠ 0) (hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y)
    (h : ‖J.dbarFunction (pencilQuotient k s) y‖ < ‖J.delFunction (pencilQuotient k s) y‖) :
    ((σ.bilinFormAt y).restrict
      (mfderiv I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y).ker).Nondegenerate := by
  rw [ker_mfderiv_pencilMap_eq (fun _ ↦ affineChart_pencilMap_of_mem_affineOpen)
    (pencilMap_mem_affineOpen h₁) hp]
  exact nondegenerate_restrict_ker_mvfderiv_of_norm_dbarFunction_lt hc hgJ h

/-- **The kernel of the pencil map is symplectic where `∂` of the swapped pencil quotient
dominates.** Let `σ` be compatible with `J`, and let the metric on `T_y M` be
`⟪v, w⟫ = σ(v, J w)`. Where the second component of the pair does not vanish, the pencil map is
differentiable, and `∂bar` of the pencil quotient of the swapped pair has smaller operator norm
than its `∂`, `σ` is nondegenerate on the kernel of the differential of the pencil map at `y`. -/
theorem isNondegenerate_ker_pencilMap_of_norm_dbarFunction_swap_lt {σ : SmoothTwoForm I M}
    (hc : σ.Compatible J) (hgJ : ∀ v w : TangentSpace I y, ⟪v, w⟫_ℝ = σ.eval₂ y v (J y w))
    (h₂ : (s y).2 ≠ 0) (hp : MDifferentiableAt I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y)
    (h : ‖J.dbarFunction (pencilQuotient k (fun y ↦ (s y).swap)) y‖ <
      ‖J.delFunction (pencilQuotient k (fun y ↦ (s y).swap)) y‖) :
    ((σ.bilinFormAt y).restrict
      (mfderiv I 𝓘(ℝ, Fin 1 → ℂ) (pencilMap k s) y).ker).Nondegenerate := by
  rw [ker_mfderiv_pencilMap_eq
    (fun _ hy' ↦ affineChart_one_pencilMap (snd_ne_zero_of_pencilMap_mem_affineOpen_one hy'))
    (pencilMap_mem_affineOpen_one h₂) hp]
  exact nondegenerate_restrict_ker_mvfderiv_of_norm_dbarFunction_lt hc hgJ h

end Regular

end SymplecticGeometry

end
