/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.LeviForm
import SymplecticGeometry.Geometry.Manifold.Complex.LeviForm
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# A relatively compact sublevel domain of a strictly plurisubharmonic function

Let `M` be a Hausdorff complex manifold, `ρ₀ ≥ 0` a real `Cⁿ` function, `n ≥ 2`, strictly
plurisubharmonic on an open set `V`, and `P ⊆ V` a compact set on which `ρ₀` vanishes.
`SymplecticGeometry.exists_isOpen_eqOn_frontier_of_isManifoldStrictlyPlurisubharmonicAt`
modifies `ρ₀` away from `P` into a `Cⁿ` function `ρ ≥ ρ₀` and finds an open `Ω ⊇ P` with compact
closure in `V` and a level `c > 0` such that `ρ < c` on `Ω`, `ρ = c` on the frontier of `Ω`, and
`ρ` is strictly plurisubharmonic on the closure of `Ω`. Such a domain carries the weights
`e^{-tρ}` of Hörmander's `L²` method for `∂̄`, as used by Harvey and Wells.

The sublevel sets of `ρ₀` itself need not do: near `P` its zero set may reach the frontier of
every relatively compact neighbourhood of `P`. The proof takes an open `W ⊇ P` with compact
closure in `V`, a smooth cutoff `χ ∈ [0, 1]` that is `0` near `P` and `1` near the zeros of `ρ₀`
on the frontier of `W` (Tau Ceti's `IsCompact.exists_contMDiff_one_nhds_tsupport_subset`), and
`ρ = ρ₀ + ε • χ` with `ε > 0` so small that strict plurisubharmonicity survives on the closure
of `W` (`TauCeti.IsManifoldStrictlyPlurisubharmonicAt.eventually_add_smul` and compactness). Then
`ρ > 0` on the frontier of `W`, a level `c` below its minimum there is chosen, and
`Ω = W ∩ {ρ < c}`.

## References

* [K. Cieliebak, Y. Eliashberg, *From Stein to Weinstein and Back*][CieliebakEliashberg2012],
  Chapter 5.
* R. Harvey, R. O. Wells, *Holomorphic approximation and hyperfunction theory on a `C¹` totally
  real submanifold of a complex manifold*, Math. Ann. 197 (1972).
* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Chapter IV.
-/

public section

open Set Filter Topology TauCeti
open scoped Manifold ContDiff

namespace SymplecticGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M]

/-- **A relatively compact domain with a strictly plurisubharmonic defining function.** Let
`ρ₀ ≥ 0` be a real `Cⁿ` function, `2 ≤ n`, strictly plurisubharmonic at every point of an open
set `V`, and let `P ⊆ V` be compact with `ρ₀ = 0` on `P`. Then there are a `Cⁿ` function `ρ`, an
open set `Ω` and `c > 0` such that `ρ₀ ≤ ρ`, `ρ = ρ₀` near `P`, `P ⊆ Ω`, the closure of `Ω` is
compact and contained in `V`, `ρ < c` on `Ω`, `ρ = c` on the frontier of `Ω`, and `ρ` is
strictly plurisubharmonic at every point of the closure of `Ω`. -/
theorem exists_isOpen_eqOn_frontier_of_isManifoldStrictlyPlurisubharmonicAt
    {n : ℕ∞} (hn : 2 ≤ n) {ρ₀ : M → ℝ} (hρ₀ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n ρ₀)
    (hρ₀_nonneg : ∀ x, 0 ≤ ρ₀ x) {V : Set M} (hV : IsOpen V)
    (hρ₀V : ∀ x ∈ V, IsManifoldStrictlyPlurisubharmonicAt E ρ₀ x) {P : Set M}
    (hP : IsCompact P) (hPV : P ⊆ V) (hρ₀P : ∀ x ∈ P, ρ₀ x = 0) :
    ∃ ρ : M → ℝ, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n ρ ∧ (∀ x, ρ₀ x ≤ ρ x) ∧ ρ =ᶠ[𝓝ˢ P] ρ₀ ∧
      ∃ Ω : Set M, IsOpen Ω ∧ P ⊆ Ω ∧ IsCompact (closure Ω) ∧ closure Ω ⊆ V ∧
        ∃ c > 0, (∀ x ∈ Ω, ρ x < c) ∧ EqOn ρ (fun _ ↦ c) (frontier Ω) ∧
          ∀ x ∈ closure Ω, IsManifoldStrictlyPlurisubharmonicAt E ρ x := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  have : IsManifold 𝓘(ℝ, E) ∞ M :=
    IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ M)
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hρ₀2 : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) 2 ρ₀ := hρ₀.of_le (WithTop.coe_le_coe.2 hn)
  -- An open `W ⊇ P` with compact closure in `V`.
  obtain ⟨W, hW, hPW, hWV, hWc⟩ := exists_open_between_and_isCompact_closure hP hV hPV
  have hfrW : IsCompact (frontier W) :=
    hWc.of_isClosed_subset isClosed_frontier frontier_subset_closure
  -- The zeros `Z` of `ρ₀` on the frontier of `W`, a compact set disjoint from `P`.
  set Z := frontier W ∩ {x | ρ₀ x = 0}
  have hZ : IsCompact Z := hfrW.inter_right (isClosed_eq hρ₀.continuous continuous_const)
  have hZP : Z ⊆ Pᶜ := fun x hx hxP ↦
    hx.1.2 (by rw [hW.interior_eq]; exact hPW hxP)
  -- A cutoff `χ ∈ [0, 1]`, equal to `1` near `Z`, whose support avoids `P`.
  obtain ⟨χ, hχ, hχ1, -, hχP, hχ01⟩ :=
    hZ.exists_contMDiff_one_nhds_tsupport_subset 𝓘(ℝ, E) hP.isClosed.isOpen_compl hZP
  have hχ0 : χ =ᶠ[𝓝ˢ P] 0 := by
    refine eventually_of_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhdsSet.2
      fun x hx hxχ ↦ hχP hxχ hx) fun x hx ↦ image_eq_zero_of_notMem_tsupport hx
  -- A small `ε > 0` for which `ρ₀ + ε • χ` is strictly plurisubharmonic on the closure of `W`.
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ closure W,
      IsManifoldStrictlyPlurisubharmonicAt E (ρ₀ + t • χ) x :=
    hWc.eventually_forall_of_forall_eventually fun x hx ↦
      (hρ₀V x (hWV hx)).eventually_add_smul (hρ₀2 x) ((hχ.of_le (by simp)) x)
  obtain ⟨ε, hεW, hε⟩ := (hev.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.exists
    (f := 𝓝[>] (0 : ℝ))
  set ρ := ρ₀ + ε • χ
  have hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n ρ :=
    hρ₀.add ((contMDiff_const (I' := 𝓘(ℝ)) (c := ε)).smul (hχ.of_le (WithTop.coe_le_coe.2 le_top)))
  have hρ_apply (x : M) : ρ x = ρ₀ x + ε * χ x := rfl
  have hρ₀ρ (x : M) : ρ₀ x ≤ ρ x := by
    rw [hρ_apply]
    nlinarith [(hχ01 x).1, mem_Ioi.1 hε]
  -- `ρ` is positive on the frontier of `W`, so it has a positive lower bound `b` there.
  have hpos : ∀ x ∈ frontier W, 0 < ρ x := fun x hx ↦ by
    rcases (hρ₀_nonneg x).lt_or_eq with h | h
    · exact h.trans_le (hρ₀ρ x)
    · rw [hρ_apply, ← h, (hχ1.self_of_nhdsSet x ⟨hx, h.symm⟩ : χ x = 1)]
      simpa using mem_Ioi.1 hε
  obtain ⟨b, hb, hbW⟩ := hfrW.exists_forall_le' hρ.continuous.continuousOn hpos
  refine ⟨ρ, hρ, hρ₀ρ, ?_, W ∩ {x | ρ x < b / 2}, ?_⟩
  · filter_upwards [hχ0] with x hx
    rw [hρ_apply, hx, Pi.zero_apply, mul_zero, add_zero]
  have hΩ : IsOpen (W ∩ {x | ρ x < b / 2}) := hW.inter (isOpen_lt hρ.continuous continuous_const)
  have hcl : closure (W ∩ {x | ρ x < b / 2}) ⊆ closure W ∩ {x | ρ x ≤ b / 2} :=
    (closure_inter_subset_inter_closure _ _).trans
      (inter_subset_inter_right _ (closure_lt_subset_le hρ.continuous continuous_const))
  have hclW := hcl.trans inter_subset_left
  refine ⟨hΩ, fun x hx ↦ ⟨hPW hx, ?_⟩, hWc.of_isClosed_subset isClosed_closure hclW,
    hclW.trans hWV, b / 2, by positivity, fun x hx ↦ hx.2, fun x hx ↦ ?_,
    fun x hx ↦ hεW x (hclW hx)⟩
  · rw [mem_ofPred_eq, hρ_apply, hρ₀P x hx, (hχ0.self_of_nhdsSet hx : χ x = 0)]
    simpa using hb
  · -- A frontier point of `Ω` lies in `W`, since `ρ ≥ b` on the frontier of `W`.
    rw [hΩ.frontier_eq] at hx
    obtain ⟨hxW, hxb⟩ := hcl hx.1
    have hxW' : x ∈ W := by
      by_contra h
      have := hbW x (by rw [hW.frontier_eq]; exact ⟨hxW, h⟩)
      linarith [mem_ofPred_eq ▸ hxb]
    exact le_antisymm hxb (not_lt.1 fun h ↦ hx.2 ⟨hxW', h⟩)

end SymplecticGeometry

end
