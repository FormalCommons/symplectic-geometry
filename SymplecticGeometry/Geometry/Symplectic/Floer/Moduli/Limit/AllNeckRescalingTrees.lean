/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.AllNeckTreeSpheres
public import SymplecticGeometry.Geometry.Symplectic.Floer.Moduli.Limit.GhostClusterTree

/-!
# Trees of components in all necks of a tree, along one subsequence

Let `T : BubbleLevelTree w₀` carry attached spheres `u`, and let `n : s → T.ι` send each
component `a` of a finite type `s` to the level `n a` above whose neck it falls. In the
coordinates of the level above `n a`, the centre `p (n a) ν` of the level `n a` and the points
`y a ν` of the components in its neck are pairwise distinct and tend to `T.w (n a)`.

`SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`
finds one subsequence along which every neck `j` in the range of `n` has a tree `R j` of rescaled
differences of these points, and shows that
the tree `T.spliceAllNeckTrees n _ S` built from them (`AllNeckTrees.lean`) has attached
spheres, each constant or a sphere of `T` or of some `S a`, stable inserted levels, and the sum
of energies of `T` and of the trees `S a`.

The trees of the necks in the range of `n` come along one subsequence from
`SymplecticGeometry.Floer.exists_strictMono_forall_bubbleLevelTree_of_tendsto`
(`GhostClusterTree.lean`), with the points of the neck of `j` indexed by
`Option {a // n a = j}`. The construction asks for these trees only at the levels in the range
of `n`, indexed by `j : range n`.

## Main definitions

* `SymplecticGeometry.Floer.BubbleLevelTree.IsNeckData`: these data of the centres `p` and the
  points `y a` in the necks above the levels `n a`; it is kept along a reindexing that tends to
  `∞` (`IsNeckData.comp`) and along an injective map of the levels of `T` into those of a tree
  that keeps their bubbling points (`IsNeckData.map`). Two families above levels that never
  meet form one family (`IsNeckData.sum`), and so do distinct points above a single level
  (`isNeckData_const`).

## Main results

* `SymplecticGeometry.Floer.BubbleLevelTree.exists_strictMono_isRescalingTree_spliceAllNeckTrees`:
  along one subsequence, with `R j` the trees of rescaled differences in the necks, the tree with
  the trees of components hung in all necks has attached spheres, stable inserted levels and the
  sum of the energies.

## References

* [D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*][McDuffSalamon2012],
  the proof of Theorem 5.3.1.
-/

public noncomputable section

open Filter Function Set Topology
open scoped OnePoint

namespace SymplecticGeometry.Floer.BubbleLevelTree

section Data

variable {w₀ : ℝ × ℝ} {T : BubbleLevelTree w₀}

/-- **Points in necks of a tree.** Each `a` of `t` lies in the neck above the level `n a` of `T`:
for every level `j` and every `ν`, the centre `p j ν` and the points `z a ν` with `n a = j` are
pairwise distinct; and the centres `p (n a)` and the points `z a` tend to `T.w (n a)`. -/
structure IsNeckData (T : BubbleLevelTree w₀) {t : Type*}
    (n : t → T.ι) (p : T.ι → ℕ → ℝ × ℝ) (z : t → ℕ → ℝ × ℝ) : Prop where
  injective : ∀ j ν, Injective fun x : Option {a // n a = j} ↦ x.elim (p j ν) (z · ν)
  tendsto_centre : ∀ a, Tendsto (p (n a)) atTop (𝓝 (T.w (n a)))
  tendsto : ∀ a, Tendsto (z a) atTop (𝓝 (T.w (n a)))

/-- Neck data stay neck data along a reindexing `ψ` that tends to `∞`. -/
theorem IsNeckData.comp {t : Type*} {n : t → T.ι} {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}
    (h : T.IsNeckData n p z) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    T.IsNeckData n (fun j ν ↦ p j (ψ ν)) (fun a ν ↦ z a (ψ ν)) where
  injective j ν := h.injective j (ψ ν)
  tendsto_centre a := (h.tendsto_centre a).comp hψ
  tendsto a := (h.tendsto a).comp hψ

/-- Neck data stay neck data along an injective map `f` into their index type. -/
theorem IsNeckData.comp_injective {t : Type*} {n : t → T.ι} {p : T.ι → ℕ → ℝ × ℝ}
    {z : t → ℕ → ℝ × ℝ} (h : T.IsNeckData n p z) {t' : Type*} {f : t' → t} (hf : Injective f) :
    T.IsNeckData (fun a ↦ n (f a)) p (fun a ↦ z (f a)) where
  injective j ν := by
    let σ : {a // n (f a) = j} → {a // n a = j} := fun a ↦ ⟨f a.val, a.property⟩
    have hσ : Injective σ := fun a a' h ↦ Subtype.ext (hf (Subtype.ext_iff.1 h))
    convert (h.injective j ν).comp (Option.map_injective hσ) using 1
    funext x
    cases x <;> rfl
  tendsto_centre a := h.tendsto_centre (f a)
  tendsto a := h.tendsto (f a)

/-- Neck data stay neck data along an injective map `ι` of the levels of `T` into those of a
tree `R` that keeps the bubbling points of the levels of `T`: the components lie in the necks
above the levels `ι (n a)`, for any centres `p'` of the levels of `R` that agree with the
centres `p` of `T` along `ι`. -/
theorem IsNeckData.map {t : Type*} {n : t → T.ι} {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}
    (h : T.IsNeckData n p z) {w₁ : ℝ × ℝ} {R : BubbleLevelTree w₁} {ι : T.ι → R.ι}
    (hι : Injective ι) (hw : ∀ a, R.w (ι a) = T.w a) {p' : R.ι → ℕ → ℝ × ℝ}
    (hp : ∀ a, p' (ι a) = p a) : R.IsNeckData (fun a ↦ ι (n a)) p' z where
  injective r ν := by
    by_cases hr : r ∈ range ι
    · obtain ⟨j, rfl⟩ := hr
      let σ : {a // ι (n a) = ι j} → {a // n a = j} := fun a ↦ ⟨a.val, hι a.property⟩
      have hσ : Injective σ := fun a a' h ↦ Subtype.ext (Subtype.ext_iff.1 h :)
      convert (h.injective j ν).comp (Option.map_injective hσ) using 1
      funext x
      cases x <;> simp [hp, σ]
    · have : IsEmpty {a // ι (n a) = r} := ⟨fun a ↦ hr ⟨n a.val, a.property⟩⟩
      exact injective_of_subsingleton _
  tendsto_centre a := by rw [hp, hw]; exact h.tendsto_centre a
  tendsto a := by rw [hw]; exact h.tendsto a

/-- Two families of neck data on `T` with the same centres `p`, whose levels never meet, form
one family of neck data indexed by `t ⊕ r`. -/
theorem IsNeckData.sum {t r : Type*} {n : t → T.ι} {n' : r → T.ι} {p : T.ι → ℕ → ℝ × ℝ}
    {z : t → ℕ → ℝ × ℝ} {z' : r → ℕ → ℝ × ℝ} (h : T.IsNeckData n p z)
    (h' : T.IsNeckData n' p z') (hd : ∀ a b, n a ≠ n' b) :
    T.IsNeckData (Sum.elim n n') p (Sum.elim z z') where
  injective j ν := by
    rintro (_ | ⟨a | a, ha⟩) (_ | ⟨b | b, hb⟩) hab
    · rfl
    · simpa using h.injective j ν (a₁ := none) (a₂ := some ⟨b, hb⟩) hab
    · simpa using h'.injective j ν (a₁ := none) (a₂ := some ⟨b, hb⟩) hab
    · simpa using h.injective j ν (a₁ := some ⟨a, ha⟩) (a₂ := none) hab
    · simpa [Subtype.ext_iff] using
        h.injective j ν (a₁ := some ⟨a, ha⟩) (a₂ := some ⟨b, hb⟩) hab
    · exact absurd (ha.trans hb.symm) (hd a b)
    · simpa using h'.injective j ν (a₁ := some ⟨a, ha⟩) (a₂ := none) hab
    · exact absurd (hb.trans ha.symm) (hd b a)
    · simpa [Subtype.ext_iff] using
        h'.injective j ν (a₁ := some ⟨a, ha⟩) (a₂ := some ⟨b, hb⟩) hab
  tendsto_centre := Sum.rec h.tendsto_centre h'.tendsto_centre
  tendsto := Sum.rec h.tendsto h'.tendsto

/-- Points `z a`, all in the neck above one level `j`, are neck data when, for each `ν`, they are
pairwise distinct and distinct from the centre `p j ν`, and both they and `p j` tend to
`T.w j`. -/
theorem isNeckData_const {t : Type*} {j : T.ι} {p : T.ι → ℕ → ℝ × ℝ} {z : t → ℕ → ℝ × ℝ}
    (hinj : ∀ ν, Injective (z · ν)) (hne : ∀ a ν, z a ν ≠ p j ν)
    (hp : Tendsto (p j) atTop (𝓝 (T.w j))) (hz : ∀ a, Tendsto (z a) atTop (𝓝 (T.w j))) :
    T.IsNeckData (fun _ ↦ j) p z where
  injective k ν := by
    rintro (_ | ⟨a, ha⟩) (_ | ⟨b, hb⟩) hab
    · rfl
    · cases hb; exact absurd hab.symm (hne b ν)
    · cases ha; exact absurd hab (hne a ν)
    · simpa [Subtype.ext_iff] using hinj ν hab
  tendsto_centre _ := hp
  tendsto := hz

end Data

/-- **The trees of components hung in all necks of a tree, along one subsequence.** Let
`T : BubbleLevelTree w₀`, and let `n : s → T.ι`, for a finite type `s`, send each component `a`
to the level `n a` above whose neck it falls. Let `p j ν` be the centre of the level `j` and
`y a ν` the point of the component `a`, read in the coordinates of the level above `n a`. For
every `ν` and every level `j`, let `p j ν` and the points `y a ν` with `n a = j` be pairwise
distinct, and let `p (n a)` and `y a` tend to `T.w (n a)` (`IsNeckData`).

Then along one subsequence `φ` there are, for each level `j` in the range of `n`, a tree `R j`
pinned at `T.w j` with an embedding `e j` of `Option {a // n a = j}` (`none` for the centre of
`j`) whose image consists of leaves, and centres `c j` and scales `ε j` of its levels, that
form a tree of rescaled differences of the centre of `j` and the points of the components in its
neck (`IsRescalingTree`). For trees `S a` with
attached spheres `V a` whose roots take at `∞` the value at `∞` of attached spheres `u` of `T` on
`n a`, the tree `T.spliceAllNeckTrees n _ S`, which puts `R j` into the neck above each `j` in
the range of `n` and hangs `S a` at the leaf of the component `a`, has the following properties
for the spheres `replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V`
(those of `T` on the levels of `T`, those of `S a` on the levels of `S a`, and the constant map
at `u j ∞` on the other levels of `R j`):

* they are attached;
* every inserted constant level has at least two children;
* a level `x` with a constant sphere has at least two children when this holds on every `S a`
  and, if `x` is the image of a level of `T`, at that level of `T`;
* each of them is constant, a sphere of `T` or a sphere of some `S a`;
* the sum over them of a function `f` of the spheres that vanishes on the constant map at
  `u j ∞` for each `j` in the range of `n` is the sum over the spheres of `T` plus the sums over
  the spheres of the `S a`.

That `T` and every `S a` are subtrees of the new tree, with their spheres, is the API of
`spliceAllNeckTrees` (`spliceAllNeckTrees_parent_spliceAllNeckTreesInl_of_notMem` and the lemmas
around it). -/
theorem exists_strictMono_isRescalingTree_spliceAllNeckTrees {w₀ : ℝ × ℝ} {s : Type} [Fintype s]
    (T : BubbleLevelTree w₀) (n : s → T.ι) {p : T.ι → ℕ → ℝ × ℝ} {y : s → ℕ → ℝ × ℝ}
    (hn : T.IsNeckData n p y) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (R : (j : range n) → BubbleLevelTree (T.w j))
      (e : (j : range n) → Option {a // n a = j} ↪ (R j).ι)
      (c : (j : range n) → (R j).ι → ℕ → ℝ × ℝ) (ε : (j : range n) → (R j).ι → ℕ → ℝ)
      (hleaf : ∀ j x r, (R j).parent r ≠ some (e j x)),
      (∀ j, (R j).IsRescalingTree (fun x ν ↦ x.elim (p j ν) (y · ν)) (T.w j) φ (e j)
        (c j) (ε j)) ∧
      ∀ {w₁ : ℝ × ℝ} (S : s → BubbleLevelTree w₁) {M : Type*} {u : T.ι → OnePoint ℂ → M}
        {V : (a : s) → (S a).ι → OnePoint ℂ → M}, T.IsAttached u →
        (∀ a, (S a).IsAttached (V a)) → (∀ a, V a (S a).root ∞ = u (n a) ∞) →
        (T.spliceAllNeckTrees n hleaf S).IsAttached
            (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V) ∧
          (∀ j r hr, 2 ≤ Nat.card {x //
            (T.spliceAllNeckTrees n hleaf S).parent x =
              some (T.spliceAllNeckTreesNeck n hleaf S j r hr)}) ∧
          ((∀ a k, (∀ z z', V a k z = V a k z') →
              2 ≤ Nat.card {b // (S a).parent b = some k}) →
            ∀ x, (∀ i, T.spliceAllNeckTreesInl n hleaf S i = x → (∀ z z', u i z = u i z') →
              2 ≤ Nat.card {b // T.parent b = some i}) →
            (∀ z z',
              replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x z =
                replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x z') →
            2 ≤ Nat.card {b // (T.spliceAllNeckTrees n hleaf S).parent b = some x}) ∧
          (∀ x : (T.spliceAllNeckTrees n hleaf S).ι,
              (∃ m, replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x =
                fun _ ↦ m) ∨
              (∃ i, replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x =
                u i) ∨
              ∃ a k, replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x =
                V a k) ∧
          ∀ {β : Type*} [AddCommMonoid β] (f : (OnePoint ℂ → M) → β),
            (∀ j ∈ range n, f (fun _ ↦ u j ∞) = 0) →
            ∑ x : (T.spliceAllNeckTrees n hleaf S).ι,
                f (replaceLeavesSphere (spliceNecksSphere u fun (j : range n) _ _ ↦ u j ∞) V x) =
              ∑ i, f (u i) + ∑ a, ∑ k, f (V a k) := by
  classical
  -- One subsequence along which every neck in the range of `n` has its tree.
  have : ∀ j : range n, Nonempty {a // n a = j.val} := fun ⟨_, a, ha⟩ ↦ ⟨⟨a, ha⟩⟩
  obtain ⟨φ, hφ, hP⟩ := exists_strictMono_forall_bubbleLevelTree_of_tendsto (κ := range n)
    (α := fun j ↦ Option {a // n a = j.val})
    (z := fun j x ν ↦ x.elim (p j ν) fun a ↦ y a ν) (q := fun j ↦ T.w j)
    (fun j ν ↦ hn.injective j ν) fun ⟨_, a, ha⟩ x ↦ by
      subst ha
      cases x with
      | none => exact hn.tendsto_centre a
      | some b => simpa only [Option.elim_some, b.property] using hn.tendsto b.val
  choose R e c ε hR using hP
  refine ⟨φ, hφ, R, e, c, ε, fun j ↦ (hR j).parent_ne_some_apply, hR, fun S _ u V hu hV hVroot ↦
    ⟨isAttached_spliceAllNeckTrees hu hV hVroot,
      fun j r hr ↦ two_le_natCard_spliceAllNeckTrees_neck (fun _ ↦ (hR j).two_le_natCard) r hr,
      fun hS x hT ↦ two_le_natCard_spliceAllNeckTrees_of_forall_eq
        (fun j _ ↦ (hR j).two_le_natCard) x hT hS, fun x ↦ ?_,
      fun f hf ↦ sum_spliceAllNeckTrees f u V hf⟩⟩
  -- A level of the new tree is a level of `T`, of some `R j` or of some `S a`.
  induction x using spliceAllNeckTrees_induction with
  | inl i => exact .inr (.inl ⟨i, replaceLeavesSphere_spliceAllNeckTreesInl u V i⟩)
  | neck j r hr => exact .inl ⟨_, replaceLeavesSphere_spliceAllNeckTreesNeck u V j r hr⟩
  | inr a k => exact .inr (.inr ⟨a, k, replaceLeavesSphere_replaceLeavesInr ..⟩)

end SymplecticGeometry.Floer.BubbleLevelTree

end
