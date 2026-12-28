/-
Copyright (c) 2026 The FormalCommons contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FormalCommons contributors
-/
module

public import SymplecticGeometry.AlgebraicTopology.Singular.CylinderClass.Basic
import Batteries.Data.Fin.Fold
import TauCeti.Data.Fin.Fold

/-!
# Classes of cylinders along a chain of loops

For loops `f 0, …, f k` in `X` and classes of cylinders `c i` from `f i` to `f (i + 1)`, this file
defines their concatenation `SymplecticGeometry.CylinderClass.chain f c`, a class of cylinders from
`f 0` to `f k`, and the transport `SymplecticGeometry.CylinderClass.cast` of a class along
equalities of its two loops. The levels of a Floer trajectory are such a chain: the class of a
trajectory is the concatenation of the classes of its levels.

## Main definitions

* `SymplecticGeometry.CylinderClass.cast`: a class from `x` to `y` read as a class from `x'` to
  `y'`, for `x = x'` and `y = y'`; it is concatenation with the classes `CylinderClass.ofEq` of
  the constant cylinders (`cast_eq_trans_ofEq`), and it commutes with concatenation
  (`cast_trans`).
* `SymplecticGeometry.CylinderClass.chain`: the concatenation `c 0 + ⋯ + c (k - 1)` of the classes
  along a chain of `k + 1` loops, with `chain_zero` for a chain of one loop, `chain_succ` for
  the concatenation with one more class at the end, and the induction principle `chain_induction`
  built on them.

## Main results

* `SymplecticGeometry.CylinderClass.cast_chain_eq_of_finCast`: the concatenation does not change
  when the chain is reindexed along an equality `m = k` of its lengths.
* `SymplecticGeometry.CylinderClass.chain_append`: the concatenation along `a + b + 1` loops is
  that along the first `a + 1` loops followed by that along the last `b + 1`, from Tau Ceti's
  `Fin.dfoldl_add`; `chain_eq_trans_cast_chain` splits a chain at any loop `m ≤ N`.
* `SymplecticGeometry.CylinderClass.chain_eq_cast_chain_cast_chain`: for a monotone choice of
  loops `p 0 = 0 ≤ ⋯ ≤ p (L + 1) = N` cutting the chain into blocks, the concatenation along the
  chain is the concatenation, along the loops `f (p j)`, of the concatenations along the blocks.
* `SymplecticGeometry.CylinderClass.chain_trans_trans_symm`: replacing each class `c i` of a chain
  by `e i`, then `c i`, then the reverse of `e (i + 1)`, for classes `e j` from other loops `g j`
  to the loops of the chain, gives the chain along `g` whose concatenation is `chain f c` between
  `e 0` and the reverse of the last `e`.
-/

public noncomputable section

namespace SymplecticGeometry.CylinderClass

variable {X : Type} [TopologicalSpace X] {x x' x'' y y' y'' : C(AddCircle (1 : ℝ), X)}

/-! ### Transport along equalities of loops -/

/-- A class of cylinders from `x` to `y`, read as a class from `x'` to `y'` along equalities
`x = x'` and `y = y'`. -/
def cast (hx : x = x') (hy : y = y') (c : CylinderClass x y) : CylinderClass x' y' :=
  hx ▸ hy ▸ c

/-- Transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl (c : CylinderClass x y) : c.cast rfl rfl = c :=
  (rfl)

/-- Two transports in a row are one transport. -/
@[simp]
theorem cast_cast (hx : x = x') (hy : y = y') (hx' : x' = x'') (hy' : y' = y'')
    (c : CylinderClass x y) : (c.cast hx hy).cast hx' hy' = c.cast (hx.trans hx') (hy.trans hy') :=
  by subst hx hy hx' hy'; rfl

/-- The class of a homotopy read between equal loops (`ContinuousMap.Homotopy.cast`) is the class
of the homotopy, transported along the same equalities. -/
@[simp]
theorem mk_cast (w : ContinuousMap.Homotopy x y) (hx : x = x') (hy : y = y') :
    mk (w.cast hx hy) = (mk w).cast hx hy := by
  subst hx hy
  rfl

/-- Transport along `x = x'` and `y = y'` is concatenation with the classes `CylinderClass.ofEq`
of the constant cylinders: `ofEq hx.symm` from `x'` to `x` before `c`, and `ofEq hy` from `y` to
`y'` after it. -/
theorem cast_eq_trans_ofEq (hx : x = x') (hy : y = y') (c : CylinderClass x y) :
    c.cast hx hy = (ofEq hx.symm).trans (c.trans (ofEq hy)) := by
  subst hx hy
  simp

/-- Transport commutes with concatenation: transporting `c.trans c'` along `x = x'` and `z = z'`
is concatenating the transports of `c` along `x = x'`, `y = y'` and of `c'` along `y = y'`,
`z = z'`. -/
theorem cast_trans {z z' : C(AddCircle (1 : ℝ), X)} (hx : x = x') (hy : y = y') (hz : z = z')
    (c : CylinderClass x y) (c' : CylinderClass y z) :
    (c.trans c').cast hx hz = (c.cast hx hy).trans (c'.cast hy hz) := by
  subst hx hy hz
  simp only [cast_rfl]

/-! ### Concatenation along a chain of loops -/

/-- **The concatenation of classes of cylinders along a chain of loops.** For loops
`f 0, …, f k` and classes `c i` from `f i` to `f (i + 1)`, the class `c 0 + ⋯ + c (k - 1)` from
`f 0` to `f k`, the class `refl (f 0)` for `k = 0`: the dependent left fold `Fin.dfoldl` of
`CylinderClass.trans` along the chain. -/
def chain {k : ℕ} (f : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)) :
    CylinderClass (f 0) (f (Fin.last k)) :=
  Fin.dfoldl k (fun i ↦ CylinderClass (f 0) (f i)) (fun i b ↦ b.trans (c i)) (refl (f 0))

/-- The concatenation along a chain of one loop is the class of the constant cylinder. -/
@[simp]
theorem chain_zero (f : Fin 1 → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin 0, CylinderClass (f i.castSucc) (f i.succ)) : chain f c = refl (f 0) :=
  Fin.dfoldl_zero _ _

/-- The concatenation along a chain of `k + 2` loops is the concatenation along its first `k + 1`
loops, followed by the last class. -/
theorem chain_succ {k : ℕ} (f : Fin (k + 2) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin (k + 1), CylinderClass (f i.castSucc) (f i.succ)) :
    chain f c =
      (chain (fun i : Fin (k + 1) ↦ f i.castSucc) fun i ↦ c i.castSucc).trans (c (Fin.last k)) :=
  Fin.dfoldl_succ_last _ _

/-- **Induction along a chain.** A property `motive k f c (chain f c)` of the concatenations holds
for every chain if it holds for `refl (f 0)` on each chain of one loop, and if, for each chain `f`
of `k + 2` loops, it passes from any class `b` from `f 0` to `f (Fin.last k).castSucc`, taken on
the chain of the first `k + 1` loops, to `b` followed by `c (Fin.last k)`, taken on `f`.

Unlike `chain_succ`, the step gives the shorter concatenation as a class `b` from `f 0`, not from
`f (Fin.castSucc 0)`, so that lemmas about `trans` rewrite it; in the induction hypothesis,
`dsimp only [Fin.castSucc_zero]` puts `f 0` in place of `f (Fin.castSucc 0)`. -/
@[elab_as_elim]
theorem chain_induction
    {motive : ∀ (k : ℕ) (f : Fin (k + 1) → C(AddCircle (1 : ℝ), X)),
      (∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)) →
        CylinderClass (f 0) (f (Fin.last k)) → Prop}
    (zero : ∀ f c, motive 0 f c (refl (f 0)))
    (succ : ∀ k f c (b : CylinderClass (f 0) (f (Fin.last k).castSucc)),
      motive k (fun i ↦ f i.castSucc) (fun i ↦ c i.castSucc) b →
        motive (k + 1) f c (b.trans (c (Fin.last k))))
    {k : ℕ} (f : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)) : motive k f c (chain f c) := by
  induction k with
  | zero => exact chain_zero f c ▸ zero f c
  | succ k ih => exact chain_succ f c ▸ succ k f c _ (ih _ _)

/-- The concatenation along a chain of two loops is the one class between them. -/
@[simp]
theorem chain_one (f : Fin 2 → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin 1, CylinderClass (f i.castSucc) (f i.succ)) : chain f c = c 0 := by
  rw [chain_succ, chain_zero]
  exact refl_trans _

/-- **Conjugating the classes of a chain at its loops telescopes.** For loops `f 0, …, f k` and
`g 0, …, g k`, classes `c i` of cylinders from `f i` to `f (i + 1)` and classes `e j` from `g j`
to `f j`, the concatenation along `g` of the classes `e i` followed by `c i` and by the reverse of
`e (i + 1)` is `e 0` followed by `chain f c` and by the reverse of `e k`: the classes `e j` at the
inner loops cancel. -/
theorem chain_trans_trans_symm {k : ℕ} (f g : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ))
    (e : ∀ j, CylinderClass (g j) (f j)) :
    chain g (fun i ↦ (e i.castSucc).trans ((c i).trans (e i.succ).symm)) =
      (e 0).trans ((chain f c).trans (e (Fin.last k)).symm) := by
  revert g e
  refine chain_induction (fun f c g e ↦ ?_) (fun k f c b ih g e ↦ ?_) f c
  · rw [chain_zero, refl_trans]
    exact (trans_symm _).symm
  · have h := ih (fun j ↦ g j.castSucc) fun j ↦ e j.castSucc
    dsimp only [Fin.castSucc_zero, Fin.castSucc_succ] at h
    rw [chain_succ]
    -- the shorter chain along `g` that `chain_succ` splits off runs from `g (Fin.castSucc 0)`, and
    -- the last class ends at `g (Fin.last k).succ`; `dsimp` puts `g 0` and `g (Fin.last (k + 1))`
    -- in their place
    dsimp only [Fin.castSucc_zero, Fin.succ_last]
    rw [h]
    simp only [trans_assoc, symm_trans_trans]

/-- **Reindexing a chain along `m = k`.** For loops `f' j` equal to `f (Fin.cast _ j)` and classes
`c' i` that are the classes `c (Fin.cast h i)` read between these loops, the concatenation along
`f'` and that along `f` agree, once both are read between the same two loops. -/
theorem cast_chain_eq_of_finCast {k m : ℕ} (h : m = k) {f : Fin (k + 1) → C(AddCircle (1 : ℝ), X)}
    {c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)}
    {f' : Fin (m + 1) → C(AddCircle (1 : ℝ), X)}
    (hf : ∀ j, f' j = f (Fin.cast (congrArg (· + 1) h) j))
    {c' : ∀ i : Fin m, CylinderClass (f' i.castSucc) (f' i.succ)}
    (hc : ∀ i, c' i = (c (Fin.cast h i)).cast (by rw [hf]; exact congrArg f (Fin.ext rfl))
      (by rw [hf]; exact congrArg f (Fin.ext rfl)))
    (hx : f' 0 = x) (hy : f' (Fin.last m) = y) (hx' : f 0 = x) (hy' : f (Fin.last k) = y) :
    (chain f' c').cast hx hy = (chain f c).cast hx' hy' := by
  subst h
  obtain rfl : f' = f := funext hf
  obtain rfl : c' = c := funext fun i ↦ (hc i).trans (cast_rfl _)
  rfl

/-! ### Splitting a chain into consecutive chains -/

/-- The left fold of concatenation along a chain, started at a class `b` from `x` to `f 0` instead
of at `refl (f 0)`, is `b` followed by the concatenation `chain f c`. -/
theorem dfoldl_trans_eq_trans_chain {k : ℕ} (f : Fin (k + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin k, CylinderClass (f i.castSucc) (f i.succ)) (b : CylinderClass x (f 0)) :
    Fin.dfoldl k (fun i ↦ CylinderClass x (f i)) (fun i b ↦ b.trans (c i)) b =
      b.trans (chain f c) := by
  induction k with
  | zero => rw [Fin.dfoldl_zero, chain_zero, trans_refl]
  | succ k ih =>
    refine (Fin.dfoldl_succ_last _ _).trans ?_
    refine (congrArg (·.trans (c (Fin.last k)))
      (ih (fun i ↦ f i.castSucc) (fun i ↦ c i.castSucc) b)).trans ?_
    exact (trans_assoc _ _ _).trans (congrArg b.trans (chain_succ f c).symm)

/-- **A chain of `a + b + 1` loops is the concatenation of two chains.** The concatenation along
`f 0, …, f (a + b)` is that along its first `a + 1` loops `f 0, …, f a`, followed by that along its
last `b + 1` loops `f a, …, f (a + b)`. -/
theorem chain_append {a b : ℕ} (f : Fin (a + b + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin (a + b), CylinderClass (f i.castSucc) (f i.succ)) :
    chain f c =
      (chain (fun i : Fin (a + 1) ↦ f (i.castLE (by omega))) fun i ↦ c (i.castAdd b)).trans
        (chain (fun i : Fin (b + 1) ↦ f (i.natAdd a)) fun i ↦ c (i.natAdd a)) := by
  rw [chain, Fin.dfoldl_add]
  exact dfoldl_trans_eq_trans_chain (fun i : Fin (b + 1) ↦ f (i.natAdd a))
    (fun i ↦ c (i.natAdd a)) _

/-- **A chain splits at any of its loops.** For `m ≤ N`, the concatenation along
`f 0, …, f N` is that along `f 0, …, f m`, followed by that along `f m, …, f N`; the latter
is indexed by `Fin (N - m + 1)`, and read between `f m` and `f N` through `cast`. -/
theorem chain_eq_trans_cast_chain {N : ℕ} (f : Fin (N + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin N, CylinderClass (f i.castSucc) (f i.succ)) (m : ℕ) (hm : m ≤ N) :
    chain f c =
      (chain (fun i : Fin (m + 1) ↦ f (i.castLE (by omega))) fun i ↦ c (i.castLE hm)).trans
        ((chain (fun i : Fin (N - m + 1) ↦ f ⟨m + i, by omega⟩) fun i ↦ c ⟨m + i, by omega⟩).cast
          (congrArg f (Fin.ext (by simp))) (congrArg f (Fin.ext (by simp; omega)))) := by
  obtain ⟨b, rfl⟩ : ∃ b, N = m + b := ⟨N - m, by omega⟩
  rw [chain_append]
  congr 1
  -- the loops and classes of the two chains have equal indices, `m + j` and `Fin.natAdd m j`
  exact (cast_chain_eq_of_finCast (Nat.add_sub_cancel_left m b)
    (f := fun i : Fin (b + 1) ↦ f (i.natAdd m)) (c := fun i ↦ c (i.natAdd m))
    (f' := fun i : Fin (m + b - m + 1) ↦ f ⟨m + i, by omega⟩)
    (c' := fun i ↦ c ⟨m + i, by omega⟩) (fun j ↦ rfl) (fun i ↦ (cast_rfl _).symm) _ _ rfl rfl).symm

/-- **A chain is the chain of the chains of its blocks.** Let `p 0 ≤ p 1 ≤ ⋯ ≤ p (L + 1)` be
indices of the loops `f 0, …, f N`, with `p 0 = 0` and `p (L + 1) = N`, cutting the chain into
`L + 1` consecutive blocks `f (p j), …, f (p (j + 1))`. Then the concatenation along `f` is the
concatenation, along the loops `f (p 0), …, f (p (L + 1))`, of the concatenations along the
blocks, each read between `f (p j)` and `f (p (j + 1))`, and the whole read between `f 0` and
`f N`, through `cast`. -/
theorem chain_eq_cast_chain_cast_chain {N L : ℕ} (f : Fin (N + 1) → C(AddCircle (1 : ℝ), X))
    (c : ∀ i : Fin N, CylinderClass (f i.castSucc) (f i.succ)) (p : Fin (L + 2) → Fin (N + 1))
    (hp : Monotone p) (h0 : p 0 = 0) (hL : p (Fin.last (L + 1)) = Fin.last N) :
    chain f c =
      (chain (fun j ↦ f (p j)) fun j ↦
        (chain (fun i : Fin (p j.succ - p j.castSucc + 1) ↦ f ⟨p j.castSucc + i, by omega⟩)
          fun i ↦ c ⟨p j.castSucc + i, by omega⟩).cast (congrArg f (Fin.ext (by simp)))
          (congrArg f (Fin.ext (by
            have := Fin.le_iff_val_le_val.1 (hp j.castSucc_le_succ)
            simp only [Fin.val_last]
            omega)))).cast
        (congrArg f h0) (congrArg f hL) := by
  induction L generalizing N with
  | zero =>
    have hc : ∀ {i i' : Fin N} (h : i = i'), c i = (c i').cast (by rw [h]) (by rw [h]) := by
      rintro i _ rfl
      exact (cast_rfl _).symm
    rw [chain_one, cast_cast]
    have h : (p 1 : ℕ) - p 0 = N := by simpa [h0] using congrArg Fin.val hL
    refine ((cast_chain_eq_of_finCast h (f := f) (c := c)
      (fun j ↦ congrArg f (Fin.ext (by simp [h0]))) (fun i ↦ hc (Fin.ext (by simp [h0])))
      _ _ rfl rfl).trans (cast_rfl _)).symm
  | succ L ih =>
    have hm : (p (Fin.last (L + 1)).castSucc : ℕ) ≤ N := Nat.le_of_lt_succ (p _).isLt
    rw [chain_eq_trans_cast_chain f c _ hm, chain_succ (fun j ↦ f (p j))]
    refine Eq.trans ?_ (cast_trans (congrArg f h0) rfl (congrArg f hL) _ _).symm
    congr 1
    · exact ih (fun i : Fin (p (Fin.last (L + 1)).castSucc + 1) ↦ f (i.castLE (by omega)))
        (fun i ↦ c (i.castLE hm)) (fun j ↦ ⟨p j.castSucc, Nat.lt_succ_of_le
          (Fin.le_iff_val_le_val.1 (hp (Fin.castSucc_le_castSucc_iff.2 (Fin.le_last j))))⟩)
        (fun j j' h ↦ Fin.le_iff_val_le_val.1 (hp (Fin.castSucc_le_castSucc_iff.2 h)))
        (Fin.ext (by simp [h0])) (Fin.ext (by simp))
    · rw [cast_cast]
      have h : (p (Fin.last (L + 1)).succ : ℕ) - p (Fin.last (L + 1)).castSucc =
          N - p (Fin.last (L + 1)).castSucc := by
        rw [Fin.succ_last, hL, Fin.val_last]
      set m : ℕ := (p (Fin.last (L + 1)).castSucc : ℕ)
      symm
      -- the loops and classes of the two chains have the same indices `m + j`
      exact cast_chain_eq_of_finCast h
        (f := fun i : Fin (N - m + 1) ↦ f ⟨m + i, by omega⟩) (c := fun i ↦ c ⟨m + i, by omega⟩)
        (fun j ↦ rfl) (fun i ↦ (cast_rfl _).symm) _ _ _ _

end SymplecticGeometry.CylinderClass

end
