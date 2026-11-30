/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubicGonalityGap45.CoreTheory

/-!
# Structural Properties and Upper Bounds (`gon ≤ 4`, `mfgon ≤ 5`) for `W_t` and `X_t`

Pure core Lean 4 (zero Mathlib) proofs establishing unconditionally for every `t : Nat`:
* Exact 3-neighbor tables, `IsCubic`, and `IsConnected` for `graphW t` and `graphX t`.
* Generic diamond-chain fold-class equivalences (Moves S1, S2, repaired fold move S3, and
  chain-block move S4) proving all `2k + 1` chain fold divisors lie in a single equivalence
  class covering every chain vertex and both ports.
* Core fold-class moves for `H_W` and `H_X` covering every core vertex (`gon ≤ 4`).
* Uniform explicit multiplicity-free degree-5 positive-rank divisors (`mfgon ≤ 5`).
-/

@[expose] public section

namespace CubicGonalityGap45

/-! ### Generic Diamond-Chain Adjacency Helpers -/

theorem anyBelow_eq_true {k : Nat} {p : Nat → Bool} :
    anyBelow k p = true ↔ ∃ i : Nat, i < k ∧ p i = true := by
  induction k with
  | zero =>
    simp [anyBelow]
  | succ k' ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (hp | ⟨i, hi, hp⟩)
      · exact ⟨k', Nat.lt_succ_self k', hp⟩
      · exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self k'), hp⟩
    · rintro ⟨i, hi, hp⟩
      by_cases heq : i = k'
      · left; rwa [← heq]
      · right; exact ⟨i, by omega, hp⟩

/-- Helper to evaluate `laplacian` at a vertex `v` knowing its exact 3 distinct neighbors. -/
theorem laplacian_of_triple {n : Nat} (G : SimpleGraph n) (f : Fin n → Int) (v a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAdj : ∀ u : Fin n, G.adj v u = true ↔ u = a ∨ u = b ∨ u = c) :
    laplacian G f v = 3 * f v - f a - f b - f c := by
  simp only [laplacian]
  have hzero : ∀ u : Fin n, u ≠ a → u ≠ b → u ≠ c →
      (if G.adj v u = true then f v - f u else 0) = 0 := by
    intro u ha hb hc
    have hnf : G.adj v u ≠ true := by
      intro ht; rcases (hAdj u).mp ht with rfl | rfl | rfl <;> contradiction
    simp [hnf]
  rw [sumFinInt_of_triple a b c hab hac hbc hzero]
  have ha : G.adj v a = true := (hAdj a).mpr (Or.inl rfl)
  have hb : G.adj v b = true := (hAdj b).mpr (Or.inr (Or.inl rfl))
  have hc : G.adj v c = true := (hAdj c).mpr (Or.inr (Or.inr rfl))
  simp only [ha, hb, hc, ite_true]
  omega

/-- Helper to prove `deg G v = 3` knowing the exact 3 distinct neighbors of `v`. -/
theorem deg_of_triple {n : Nat} (G : SimpleGraph n) (v a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hAdj : ∀ u : Fin n, G.adj v u = true ↔ u = a ∨ u = b ∨ u = c) :
    deg G v = 3 := by
  simp only [deg]
  apply sumFin_of_triple a b c hab hac hbc
  intro u
  by_cases hu : u = a ∨ u = b ∨ u = c
  · have ht : G.adj v u = true := (hAdj u).mpr hu
    simp [ht, hu]
  · have hf : G.adj v u = false := by
      cases h : G.adj v u
      · rfl
      · exact absurd ((hAdj u).mp h) hu
    simp [hf, hu]

/-- Single-chip indicator divisor `(u)`. -/
def chip {n : Nat} (u : Fin n) (v : Fin n) : Int :=
  if v = u then 1 else 0

theorem chip_val_eq {n : Nat} (u v : Fin n) :
    chip u v = if v.val = u.val then 1 else 0 := by
  simp only [chip]
  by_cases h : v.val = u.val
  · have heq : v = u := Fin.ext h
    simp [heq]
  · have hne : v ≠ u := fun heq => h (congrArg Fin.val heq)
    simp [hne, h]

/-! ### Generic Core + `k`-Diamond Chain (`k ≥ 1`) -/

/-- Specification of a core graph with `base` vertices and two distinct ports `p, q < base`. -/
structure ChainCore where
  base : Nat
  p : Nat
  q : Nat
  hp : p < base
  hq : q < base
  hpq : p ≠ q
  coreRaw : Nat → Nat → Bool
  coreBounded : ∀ u v, coreRaw u v = true → u < base ∧ v < base

/-- The `k`-diamond chain graph on `n` vertices (used with `hn : n = C.base + 4 * k`). -/
def chainGraph (C : ChainCore) (k n : Nat) : SimpleGraph n :=
  mkSimpleGraph n (fun a b => C.coreRaw a b || diamondChainRaw C.base C.p C.q k a b)

/-- Characterization of `diamondChainRaw base p q (k' + 1) u v = true`. -/
theorem diamondChainRaw_succ_iff (base p q k' u v : Nat) :
    diamondChainRaw base p q (k' + 1) u v = true ↔
      (u = p ∧ v = base) ∨
      (u = base + 4 * k' + 3 ∧ v = q) ∨
      (∃ i, i < k' + 1 ∧
        ((u = base + 4 * i ∧ v = base + 4 * i + 1) ∨
         (u = base + 4 * i ∧ v = base + 4 * i + 2) ∨
         (u = base + 4 * i + 1 ∧ v = base + 4 * i + 2) ∨
         (u = base + 4 * i + 1 ∧ v = base + 4 * i + 3) ∨
         (u = base + 4 * i + 2 ∧ v = base + 4 * i + 3))) ∨
      (∃ i, i < k' ∧ u = base + 4 * i + 3 ∧ v = base + 4 * (i + 1)) := by
  simp only [diamondChainRaw, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, anyBelow_eq_true]
  constructor
  · rintro (((h1 | h2) | h3) | h4)
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · rcases h3 with ⟨i, hi, (((h | h) | h) | h) | h⟩
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl h⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl h)⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inl h))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩))
    · exact Or.inr (Or.inr (Or.inr h4))
  · rintro (h1 | h2 | ⟨i, hi, h3⟩ | h4)
    · exact Or.inl (Or.inl (Or.inl h1))
    · exact Or.inl (Or.inl (Or.inr h2))
    · rcases h3 with h | h | h | h | h
      · exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inl (Or.inl (Or.inl h)))⟩)
      · exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inl (Or.inl (Or.inr h)))⟩)
      · exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inl (Or.inr h))⟩)
      · exact Or.inl (Or.inr ⟨i, hi, Or.inl (Or.inr h)⟩)
      · exact Or.inl (Or.inr ⟨i, hi, Or.inr h⟩)
    · exact Or.inr h4

/-- Adjacency characterization for `chainGraph C (k' + 1) n`. -/
theorem chainGraph_adj_iff (C : ChainCore) (k' n : Nat) (u v : Fin n) :
    (chainGraph C (k' + 1) n).adj u v = true ↔
      u.val ≠ v.val ∧
        (C.coreRaw u.val v.val = true ∨ C.coreRaw v.val u.val = true ∨
         diamondChainRaw C.base C.p C.q (k' + 1) u.val v.val = true ∨
         diamondChainRaw C.base C.p C.q (k' + 1) v.val u.val = true) := by
  simp only [chainGraph, mkSimpleGraph, symIrrefl]
  by_cases heq : u.val = v.val
  · simp [heq]
  · simp only [heq, ↓reduceIte, Bool.or_eq_true]
    constructor
    · rintro ((h | h) | (h | h))
      · exact ⟨heq, Or.inl h⟩
      · exact ⟨heq, Or.inr (Or.inr (Or.inl h))⟩
      · exact ⟨heq, Or.inr (Or.inl h)⟩
      · exact ⟨heq, Or.inr (Or.inr (Or.inr h))⟩
    · rintro ⟨_, h | h | h | h⟩
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)

/-- Vertex `a_i` (`0 ≤ i ≤ k'`, with `chA (k'+1) = q`). -/
def chA (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (i : Nat) (hi : i ≤ k' + 1) : Fin n :=
  if h : i < k' + 1 then ⟨C.base + 4 * i, by omega⟩ else ⟨C.q, by have := C.hq; omega⟩

/-- Vertex `x_i` (`0 ≤ i < k' + 1`). -/
def chX (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (i : Nat) (hi : i < k' + 1) : Fin n :=
  ⟨C.base + 4 * i + 1, by omega⟩

/-- Vertex `y_i` (`0 ≤ i < k' + 1`). -/
def chY (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (i : Nat) (hi : i < k' + 1) : Fin n :=
  ⟨C.base + 4 * i + 2, by omega⟩

/-- Vertex `b_{j-1}` for `1 ≤ j ≤ k'+1`, and `p` for `j = 0`. -/
def chB (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) : (j : Nat) → j ≤ k' + 1 → Fin n
  | 0, _ => ⟨C.p, by have := C.hp; omega⟩
  | j + 1, hj => ⟨C.base + 4 * j + 3, by omega⟩

theorem chA_val (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (i : Nat) (hi : i ≤ k' + 1) :
    (chA C k' n hn i hi).val = if i < k' + 1 then C.base + 4 * i else C.q := by
  simp only [chA]; split <;> rfl

theorem chX_val (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (i : Nat) (hi : i < k' + 1) :
    (chX C k' n hn i hi).val = C.base + 4 * i + 1 := rfl

theorem chY_val (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (i : Nat) (hi : i < k' + 1) :
    (chY C k' n hn i hi).val = C.base + 4 * i + 2 := rfl

theorem chB_val (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (j : Nat) (hj : j ≤ k' + 1) :
    (chB C k' n hn j hj).val = if j = 0 then C.p else C.base + 4 * (j - 1) + 3 := by
  cases j with
  | zero => rfl
  | succ j' => simp [chB]

theorem chainGraph_adj_a (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (i : Nat) (hi : i < k' + 1) (u : Fin n) :
    (chainGraph C (k' + 1) n).adj (chA C k' n hn i (Nat.le_of_lt hi)) u = true ↔
      u = chB C k' n hn i (Nat.le_of_lt hi) ∨ u = chX C k' n hn i hi ∨ u = chY C k' n hn i hi := by
  have hp := C.hp; have hq := C.hq
  rw [chainGraph_adj_iff, chA_val, ite_eq_left hi, diamondChainRaw_succ_iff, diamondChainRaw_succ_iff]
  constructor
  · rintro ⟨_, hc1 | hc2 | hd1 | hd2⟩
    · exfalso; have := (C.coreBounded _ _ hc1).1; omega
    · exfalso; have := (C.coreBounded _ _ hc2).2; omega
    · rcases hd1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, _, hcase⟩ | ⟨j, _, h1, _⟩
      · omega
      · omega
      · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
        · right; left; exact Fin.ext (by rw [chX_val]; omega)
        · right; right; exact Fin.ext (by rw [chY_val]; omega)
        · omega
        · omega
        · omega
      · omega
    · rcases hd2 with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨j, _, hcase⟩ | ⟨j, _, h1, h2⟩
      · left; exact Fin.ext (by rw [chB_val]; cases i <;> simp_all <;> omega)
      · omega
      · rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      · left; exact Fin.ext (by rw [chB_val]; cases i <;> simp_all <;> omega)
  · rintro (rfl | rfl | rfl)
    · rw [chB_val]
      cases i with
      | zero =>
        simp only [↓reduceIte]
        exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inl ⟨trivial, by omega⟩)))⟩
      | succ i' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i', by omega, rfl, by omega⟩)))))⟩
    · rw [chX_val]
      exact ⟨by omega, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)))))⟩
    · rw [chY_val]
      exact ⟨by omega, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))))⟩

theorem chainGraph_adj_x (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (i : Nat) (hi : i < k' + 1) (u : Fin n) :
    (chainGraph C (k' + 1) n).adj (chX C k' n hn i hi) u = true ↔
      u = chA C k' n hn i (Nat.le_of_lt hi) ∨ u = chY C k' n hn i hi ∨ u = chB C k' n hn (i + 1) hi := by
  have hp := C.hp; have hq := C.hq
  rw [chainGraph_adj_iff, chX_val, diamondChainRaw_succ_iff, diamondChainRaw_succ_iff]
  constructor
  · rintro ⟨_, hc1 | hc2 | hd1 | hd2⟩
    · exfalso; have := (C.coreBounded _ _ hc1).1; omega
    · exfalso; have := (C.coreBounded _ _ hc2).2; omega
    · rcases hd1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, _, hcase⟩ | ⟨j, _, h1, _⟩
      · omega
      · omega
      · rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
        · omega
        · omega
        · right; left; exact Fin.ext (by rw [chY_val]; omega)
        · right; right; exact Fin.ext (by rw [chB_val]; simp; omega)
        · omega
      · omega
    · rcases hd2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨j, _, hcase⟩ | ⟨j, _, _, h2⟩
      · omega
      · omega
      · rcases hcase with ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · left; exact Fin.ext (by rw [chA_val, ite_eq_left hi]; omega)
        · omega
        · omega
        · omega
        · omega
      · omega
  · rintro (rfl | rfl | rfl)
    · rw [chA_val, ite_eq_left hi]
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩)))))⟩
    · rw [chY_val]
      exact ⟨by omega, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))))⟩
    · rw [chB_val]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨by omega, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)))))⟩

theorem chainGraph_adj_y (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (i : Nat) (hi : i < k' + 1) (u : Fin n) :
    (chainGraph C (k' + 1) n).adj (chY C k' n hn i hi) u = true ↔
      u = chA C k' n hn i (Nat.le_of_lt hi) ∨ u = chX C k' n hn i hi ∨ u = chB C k' n hn (i + 1) hi := by
  have hp := C.hp; have hq := C.hq
  rw [chainGraph_adj_iff, chY_val, diamondChainRaw_succ_iff, diamondChainRaw_succ_iff]
  constructor
  · rintro ⟨_, hc1 | hc2 | hd1 | hd2⟩
    · exfalso; have := (C.coreBounded _ _ hc1).1; omega
    · exfalso; have := (C.coreBounded _ _ hc2).2; omega
    · rcases hd1 with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨j, _, hcase⟩ | ⟨j, _, h1, _⟩
      · omega
      · omega
      · rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
        · omega
        · omega
        · omega
        · omega
        · right; right; exact Fin.ext (by rw [chB_val]; simp; omega)
      · omega
    · rcases hd2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨j, _, hcase⟩ | ⟨j, _, _, h2⟩
      · omega
      · omega
      · rcases hcase with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
        · omega
        · left; exact Fin.ext (by rw [chA_val, ite_eq_left hi]; omega)
        · right; left; exact Fin.ext (by rw [chX_val]; omega)
        · omega
        · omega
      · omega
  · rintro (rfl | rfl | rfl)
    · rw [chA_val, ite_eq_left hi]
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))))⟩
    · rw [chX_val]
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)))))⟩
    · rw [chB_val]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      exact ⟨by omega, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩)))))⟩

theorem chainGraph_adj_b (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (i : Nat) (hi : i < k' + 1) (u : Fin n) :
    (chainGraph C (k' + 1) n).adj (chB C k' n hn (i + 1) hi) u = true ↔
      u = chX C k' n hn i hi ∨ u = chY C k' n hn i hi ∨ u = chA C k' n hn (i + 1) hi := by
  have hp := C.hp; have hq := C.hq
  rw [chainGraph_adj_iff, chB_val]
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, diamondChainRaw_succ_iff]
  constructor
  · rintro ⟨_, hc1 | hc2 | hd1 | hd2⟩
    · exfalso; have := (C.coreBounded _ _ hc1).1; omega
    · exfalso; have := (C.coreBounded _ _ hc2).2; omega
    · rcases hd1 with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨j, _, hcase⟩ | ⟨j, hj, h1, h2⟩
      · omega
      · right; right; apply Fin.ext
        rw [chA_val]; have hlt : ¬ (i + 1 < k' + 1) := by omega
        rw [ite_eq_right hlt]; exact h2
      · rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · right; right; apply Fin.ext
        rw [chA_val]; have hlt : i + 1 < k' + 1 := by omega
        rw [ite_eq_left hlt]; omega
    · rcases hd2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨j, _, hcase⟩ | ⟨j, _, _, h2⟩
      · omega
      · omega
      · rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · omega
        · omega
        · left; exact Fin.ext (by rw [chX_val]; omega)
        · right; left; exact Fin.ext (by rw [chY_val]; omega)
      · omega
  · rintro (rfl | rfl | rfl)
    · rw [chX_val]
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)))))⟩
    · rw [chY_val]
      exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))⟩)))))⟩
    · rw [chA_val]
      by_cases hlt : i + 1 < k' + 1
      · simp only [hlt, ↓reduceIte]
        exact ⟨by omega, Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr ⟨i, by omega, rfl, rfl⟩)))))⟩
      · simp only [hlt, ↓reduceIte]
        have heq : i = k' := by omega
        subst heq
        exact ⟨by omega, Or.inr (Or.inr (Or.inl (Or.inr (Or.inl ⟨rfl, trivial⟩))))⟩

/-- Adjacency for a core vertex `v < base` in `chainGraph C (k' + 1) n`. -/
theorem chainGraph_adj_core (C : ChainCore) (k' n : Nat) (v u : Fin n) (hv : v.val < C.base) :
    (chainGraph C (k' + 1) n).adj v u = true ↔
      (v.val ≠ u.val ∧ (C.coreRaw v.val u.val = true ∨ C.coreRaw u.val v.val = true)) ∨
      (v.val = C.p ∧ u.val = C.base) ∨
      (v.val = C.q ∧ u.val = C.base + 4 * k' + 3) := by
  have hp := C.hp; have hq := C.hq
  rw [chainGraph_adj_iff, diamondChainRaw_succ_iff, diamondChainRaw_succ_iff]
  constructor
  · rintro ⟨hne, hc1 | hc2 | hd1 | hd2⟩
    · exact Or.inl ⟨hne, Or.inl hc1⟩
    · exact Or.inl ⟨hne, Or.inr hc2⟩
    · rcases hd1 with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨j, _, hcase⟩ | ⟨j, _, h1, _⟩
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · omega
      · rcases hcase with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      · omega
    · rcases hd2 with ⟨_, h2⟩ | ⟨h1, h2⟩ | ⟨j, _, hcase⟩ | ⟨j, _, _, h2⟩
      · omega
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
      · rcases hcase with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      · omega
  · rintro (⟨hne, hc1 | hc2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨hne, Or.inl hc1⟩
    · exact ⟨hne, Or.inr (Or.inl hc2)⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inl (Or.inl ⟨h1, h2⟩)))⟩
    · exact ⟨by omega, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))⟩

/-- Every chain vertex `v ≥ base` has degree 3 in `chainGraph C (k' + 1) n`. -/
theorem chainGraph_deg_chain (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (v : Fin n) (hv : C.base ≤ v.val) :
    deg (chainGraph C (k' + 1) n) v = 3 := by
  have hp := C.hp; have hq := C.hq
  have hi : (v.val - C.base) / 4 < k' + 1 := by omega
  have h4 : (v.val - C.base) % 4 = 0 ∨ (v.val - C.base) % 4 = 1 ∨
            (v.val - C.base) % 4 = 2 ∨ (v.val - C.base) % 4 = 3 := by omega
  rcases h4 with hr | hr | hr | hr
  · have hveq : v = chA C k' n hn ((v.val - C.base) / 4) (Nat.le_of_lt hi) :=
      Fin.ext (by rw [chA_val, ite_eq_left hi]; omega)
    rw [hveq]
    apply deg_of_triple _ _ (chB C k' n hn _ (Nat.le_of_lt hi)) (chX C k' n hn _ hi) (chY C k' n hn _ hi)
    · intro h; have hv' := congrArg Fin.val h; rw [chB_val, chX_val] at hv'; split at hv' <;> omega
    · intro h; have hv' := congrArg Fin.val h; rw [chB_val, chY_val] at hv'; split at hv' <;> omega
    · intro h; have hv' := congrArg Fin.val h; rw [chX_val, chY_val] at hv'; omega
    · exact chainGraph_adj_a C k' n hn _ hi
  · have hveq : v = chX C k' n hn ((v.val - C.base) / 4) hi := Fin.ext (by rw [chX_val]; omega)
    rw [hveq]
    apply deg_of_triple _ _ (chA C k' n hn _ (Nat.le_of_lt hi)) (chY C k' n hn _ hi) (chB C k' n hn _ hi)
    · intro h; have hv' := congrArg Fin.val h; rw [chA_val, ite_eq_left hi, chY_val] at hv'; omega
    · intro h; have hv' := congrArg Fin.val h; rw [chA_val, ite_eq_left hi, chB_val] at hv'; simp at hv'
    · intro h; have hv' := congrArg Fin.val h; rw [chY_val, chB_val] at hv'; simp at hv'
    · exact chainGraph_adj_x C k' n hn _ hi
  · have hveq : v = chY C k' n hn ((v.val - C.base) / 4) hi := Fin.ext (by rw [chY_val]; omega)
    rw [hveq]
    apply deg_of_triple _ _ (chA C k' n hn _ (Nat.le_of_lt hi)) (chX C k' n hn _ hi) (chB C k' n hn _ hi)
    · intro h; have hv' := congrArg Fin.val h; rw [chA_val, ite_eq_left hi, chX_val] at hv'; omega
    · intro h; have hv' := congrArg Fin.val h; rw [chA_val, ite_eq_left hi, chB_val] at hv'; simp at hv'
    · intro h; have hv' := congrArg Fin.val h; rw [chX_val, chB_val] at hv'; simp at hv'
    · exact chainGraph_adj_y C k' n hn _ hi
  · have hveq : v = chB C k' n hn ((v.val - C.base) / 4 + 1) hi := Fin.ext (by rw [chB_val]; simp; omega)
    rw [hveq]
    apply deg_of_triple _ _ (chX C k' n hn _ hi) (chY C k' n hn _ hi) (chA C k' n hn _ hi)
    · intro h; have hv' := congrArg Fin.val h; rw [chX_val, chY_val] at hv'; omega
    · intro h; have hv' := congrArg Fin.val h; rw [chX_val, chA_val] at hv'; split at hv' <;> omega
    · intro h; have hv' := congrArg Fin.val h; rw [chY_val, chA_val] at hv'; split at hv' <;> omega
    · exact chainGraph_adj_b C k' n hn _ hi

/-- Every chain vertex is reachable from port `p` in `chainGraph C (k' + 1) n`. -/
theorem chainGraph_reach_chain (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) :
    ∀ i (hi : i < k' + 1),
      Reachable (chainGraph C (k' + 1) n) ⟨C.p, by have := C.hp; omega⟩ (chA C k' n hn i (Nat.le_of_lt hi)) ∧
      Reachable (chainGraph C (k' + 1) n) ⟨C.p, by have := C.hp; omega⟩ (chX C k' n hn i hi) ∧
      Reachable (chainGraph C (k' + 1) n) ⟨C.p, by have := C.hp; omega⟩ (chY C k' n hn i hi) ∧
      Reachable (chainGraph C (k' + 1) n) ⟨C.p, by have := C.hp; omega⟩ (chB C k' n hn (i + 1) hi) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have hpa : (chainGraph C (k' + 1) n).adj ⟨C.p, by have := C.hp; omega⟩ (chA C k' n hn 0 (Nat.le_of_lt hi)) = true := by
      rw [(chainGraph C (k' + 1) n).symm]
      exact (chainGraph_adj_a C k' n hn 0 hi _).mpr (Or.inl rfl)
    have hax : (chainGraph C (k' + 1) n).adj (chA C k' n hn 0 (Nat.le_of_lt hi)) (chX C k' n hn 0 hi) = true :=
      (chainGraph_adj_a C k' n hn 0 hi _).mpr (Or.inr (Or.inl rfl))
    have hay : (chainGraph C (k' + 1) n).adj (chA C k' n hn 0 (Nat.le_of_lt hi)) (chY C k' n hn 0 hi) = true :=
      (chainGraph_adj_a C k' n hn 0 hi _).mpr (Or.inr (Or.inr rfl))
    have hxb : (chainGraph C (k' + 1) n).adj (chX C k' n hn 0 hi) (chB C k' n hn 1 hi) = true :=
      (chainGraph_adj_x C k' n hn 0 hi _).mpr (Or.inr (Or.inr rfl))
    have ra := Reachable.step hpa (Reachable.refl _)
    have rx := ra.trans (Reachable.step hax (Reachable.refl _))
    have ry := ra.trans (Reachable.step hay (Reachable.refl _))
    have rb := rx.trans (Reachable.step hxb (Reachable.refl _))
    exact ⟨ra, rx, ry, rb⟩
  | succ i' ih =>
    intro hi
    have hi' : i' < k' + 1 := by omega
    obtain ⟨_, _, _, rb'⟩ := ih hi'
    have hba : (chainGraph C (k' + 1) n).adj (chB C k' n hn (i' + 1) hi') (chA C k' n hn (i' + 1) (Nat.le_of_lt hi)) = true :=
      (chainGraph_adj_b C k' n hn i' hi' _).mpr (Or.inr (Or.inr rfl))
    have hax : (chainGraph C (k' + 1) n).adj (chA C k' n hn (i' + 1) (Nat.le_of_lt hi)) (chX C k' n hn (i' + 1) hi) = true :=
      (chainGraph_adj_a C k' n hn (i' + 1) hi _).mpr (Or.inr (Or.inl rfl))
    have hay : (chainGraph C (k' + 1) n).adj (chA C k' n hn (i' + 1) (Nat.le_of_lt hi)) (chY C k' n hn (i' + 1) hi) = true :=
      (chainGraph_adj_a C k' n hn (i' + 1) hi _).mpr (Or.inr (Or.inr rfl))
    have hxb : (chainGraph C (k' + 1) n).adj (chX C k' n hn (i' + 1) hi) (chB C k' n hn (i' + 2) hi) = true :=
      (chainGraph_adj_x C k' n hn (i' + 1) hi _).mpr (Or.inr (Or.inr rfl))
    have ra := rb'.trans (Reachable.step hba (Reachable.refl _))
    have rx := ra.trans (Reachable.step hax (Reachable.refl _))
    have ry := ra.trans (Reachable.step hay (Reachable.refl _))
    have rb := rx.trans (Reachable.step hxb (Reachable.refl _))
    exact ⟨ra, rx, ry, rb⟩

/-! ### Generic Chain Fold Class (`foldDX` and `foldDY`) & Moves S1–S4 -/

/-- Position along the linear chain: `0` on core, `4*i + 1` on `a_i`, `4*i + 2` on `x_i, y_i`, `4*i + 3` on `b_i`. -/
def chainPos (C : ChainCore) (v : Nat) : Nat :=
  if v < C.base then 0
  else
    let i := (v - C.base) / 4
    let r := (v - C.base) % 4
    if r = 0 then 4 * i + 1
    else if r = 3 then 4 * i + 3
    else 4 * i + 2

/-- Chain fold divisor `DX(i) = (x_i) + (y_i) + 2(vB (k' + 1 - i))`. -/
def foldDX (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (i : Nat) (hi : i < k' + 1) : Fin n → Int :=
  fun v =>
    chip (chX C k' n hn i hi) v + chip (chY C k' n hn i hi) v +
    2 * chip (chB C k' n hn (k' + 1 - i) (by omega)) v

/-- Chain fold divisor `DY(j) = (vB j) + (vA j) + 2(vA (k' + 1 - j))`. -/
def foldDY (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (j : Nat) (hj : j ≤ k' + 1) : Fin n → Int :=
  fun v =>
    chip (chB C k' n hn j hj) v + chip (chA C k' n hn j hj) v +
    2 * chip (chA C k' n hn (k' + 1 - j) (by omega)) v

theorem foldDX_isEffective (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (i : Nat) (hi : i < k' + 1) :
    IsEffective (foldDX C k' n hn i hi) := by
  intro v; simp only [foldDX, chip]; split <;> split <;> split <;> omega

theorem foldDY_isEffective (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (j : Nat) (hj : j ≤ k' + 1) :
    IsEffective (foldDY C k' n hn j hj) := by
  intro v; simp only [foldDY, chip]; split <;> split <;> split <;> omega

theorem foldDY_divDeg (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (j : Nat) (hj : j ≤ k' + 1) :
    divDeg (foldDY C k' n hn j hj) = 4 := by
  unfold divDeg foldDY chip
  rw [sumFinInt_add, sumFinInt_add, sumFinInt_single, sumFinInt_single, sumFinInt_mul_left, sumFinInt_single]
  omega

/-- If `S : Fin n → Bool` is constant on the core (`∀ u < base, S u = c`), then for any
core vertex `v < base`, `laplacian (chainGraph C (k'+1) n) (subsetIndicator S) v` only
sees the port edges `p — a_0` and `q — b_{k'}`. -/
theorem chainGraph_laplacian_core_const (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (S : Fin n → Bool) (c : Bool)
    (hCore : ∀ u : Fin n, u.val < C.base → S u = c)
    (v : Fin n) (hv : v.val < C.base) :
    laplacian (chainGraph C (k' + 1) n) (subsetIndicator S) v =
      (if v.val = C.p then subsetIndicator S v - subsetIndicator S (chA C k' n hn 0 (by omega)) else 0) +
      (if v.val = C.q then subsetIndicator S v - subsetIndicator S (chB C k' n hn (k' + 1) (by omega)) else 0) := by
  have hp := C.hp; have hq := C.hq
  simp only [laplacian]
  let a0 := chA C k' n hn 0 (by omega)
  let bk := chB C k' n hn (k' + 1) (by omega)
  have ha0v : a0.val = C.base := by simp [a0, chA_val]
  have hbkv : bk.val = C.base + 4 * k' + 3 := by simp [bk, chB_val]
  have hpt : ∀ u : Fin n,
      (if (chainGraph C (k' + 1) n).adj v u = true then subsetIndicator S v - subsetIndicator S u else 0) =
      (if u = a0 then (if v.val = C.p then subsetIndicator S v - subsetIndicator S a0 else 0) else 0) +
      (if u = bk then (if v.val = C.q then subsetIndicator S v - subsetIndicator S bk else 0) else 0) := by
    intro u
    by_cases hu : u.val < C.base
    · have hneA : u ≠ a0 := fun h => by have := congrArg Fin.val h; omega
      have hneB : u ≠ bk := fun h => by have := congrArg Fin.val h; omega
      rw [ite_eq_right hneA, ite_eq_right hneB]
      simp only [subsetIndicator, hCore v hv, hCore u hu]
      split <;> omega
    · by_cases huA : u = a0
      · subst huA
        have hneB : a0 ≠ bk := fun h => by have := congrArg Fin.val h; omega
        rw [ite_eq_left rfl, ite_eq_right hneB, Int.add_zero]
        have hadj : (chainGraph C (k' + 1) n).adj v a0 = true ↔ v.val = C.p := by
          rw [chainGraph_adj_core C k' n v a0 hv, ha0v]
          constructor
          · rintro (⟨_, hc1 | hc2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
            · exfalso; have := (C.coreBounded _ _ hc1).2; omega
            · exfalso; have := (C.coreBounded _ _ hc2).1; omega
            · exact h1
            · omega
          · intro hvp; exact Or.inr (Or.inl ⟨hvp, rfl⟩)
        by_cases hvp : v.val = C.p
        · simp [hadj.mpr hvp, hvp]
        · have hnf : (chainGraph C (k' + 1) n).adj v a0 ≠ true := fun ht => hvp (hadj.mp ht)
          simp [hnf, hvp]
      · by_cases huB : u = bk
        · subst huB
          rw [ite_eq_right huA, ite_eq_left rfl, Int.zero_add]
          have hadj : (chainGraph C (k' + 1) n).adj v bk = true ↔ v.val = C.q := by
            rw [chainGraph_adj_core C k' n v bk hv, hbkv]
            constructor
            · rintro (⟨_, hc1 | hc2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
              · exfalso; have := (C.coreBounded _ _ hc1).2; omega
              · exfalso; have := (C.coreBounded _ _ hc2).1; omega
              · omega
              · exact h1
            · intro hvq; exact Or.inr (Or.inr ⟨hvq, rfl⟩)
          by_cases hvq : v.val = C.q
          · simp [hadj.mpr hvq, hvq]
          · have hnf : (chainGraph C (k' + 1) n).adj v bk ≠ true := fun ht => hvq (hadj.mp ht)
            simp [hnf, hvq]
        · rw [ite_eq_right huA, ite_eq_right huB]
          have hnf : (chainGraph C (k' + 1) n).adj v u ≠ true := by
            intro ht
            rw [chainGraph_adj_core C k' n v u hv] at ht
            rcases ht with ⟨_, hc1 | hc2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · have := (C.coreBounded _ _ hc1).2; omega
            · have := (C.coreBounded _ _ hc2).1; omega
            · exact huA (Fin.ext (by omega))
            · exact huB (Fin.ext (by omega))
          simp [hnf]
  rw [sumFinInt_congr hpt, sumFinInt_add, sumFinInt_single, sumFinInt_single]

/-- Laplacian of any function `f` at a chain vertex `v ≥ base` in `chainGraph C (k' + 1) n`. -/
theorem laplacian_chain_vertex (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (f : Fin n → Int) (v : Fin n) (hv : C.base ≤ v.val) (hi : (v.val - C.base) / 4 < k' + 1) :
    ((v.val - C.base) % 4 = 0 → laplacian (chainGraph C (k' + 1) n) f v =
      3 * f v - f (chB C k' n hn ((v.val - C.base) / 4) (Nat.le_of_lt hi)) -
      f (chX C k' n hn ((v.val - C.base) / 4) hi) - f (chY C k' n hn ((v.val - C.base) / 4) hi)) ∧
    ((v.val - C.base) % 4 = 1 → laplacian (chainGraph C (k' + 1) n) f v =
      3 * f v - f (chA C k' n hn ((v.val - C.base) / 4) (Nat.le_of_lt hi)) -
      f (chY C k' n hn ((v.val - C.base) / 4) hi) - f (chB C k' n hn ((v.val - C.base) / 4 + 1) hi)) ∧
    ((v.val - C.base) % 4 = 2 → laplacian (chainGraph C (k' + 1) n) f v =
      3 * f v - f (chA C k' n hn ((v.val - C.base) / 4) (Nat.le_of_lt hi)) -
      f (chX C k' n hn ((v.val - C.base) / 4) hi) - f (chB C k' n hn ((v.val - C.base) / 4 + 1) hi)) ∧
    ((v.val - C.base) % 4 = 3 → laplacian (chainGraph C (k' + 1) n) f v =
      3 * f v - f (chX C k' n hn ((v.val - C.base) / 4) hi) -
      f (chY C k' n hn ((v.val - C.base) / 4) hi) - f (chA C k' n hn ((v.val - C.base) / 4 + 1) hi)) := by
  have hp := C.hp; have hq := C.hq
  generalize hd : (v.val - C.base) / 4 = d at hi ⊢
  refine ⟨fun hr0 => ?_, fun hr1 => ?_, fun hr2 => ?_, fun hr3 => ?_⟩
  · have hveq : v = chA C k' n hn d (Nat.le_of_lt hi) :=
      Fin.ext (by rw [chA_val, ite_eq_left hi]; omega)
    rw [hveq]
    apply laplacian_of_triple _ f _ (chB C k' n hn d (Nat.le_of_lt hi)) (chX C k' n hn d hi) (chY C k' n hn d hi)
    · intro h; have hv' := congrArg Fin.val h; rw [chB_val, chX_val] at hv'; split at hv' <;> omega
    · intro h; have hv' := congrArg Fin.val h; rw [chB_val, chY_val] at hv'; split at hv' <;> omega
    · intro h; have hv' := congrArg Fin.val h; rw [chX_val, chY_val] at hv'; omega
    · exact chainGraph_adj_a C k' n hn d hi
  · have hveq : v = chX C k' n hn d hi := Fin.ext (by rw [chX_val]; omega)
    rw [hveq]
    apply laplacian_of_triple _ f _ (chA C k' n hn d (Nat.le_of_lt hi)) (chY C k' n hn d hi) (chB C k' n hn (d + 1) hi)
    · intro h; have hv' := congrArg Fin.val h; rw [chA_val, ite_eq_left hi, chY_val] at hv'; omega
    · intro h; have hv' := congrArg Fin.val h; rw [chA_val, ite_eq_left hi, chB_val] at hv'; simp at hv'
    · intro h; have hv' := congrArg Fin.val h; rw [chY_val, chB_val] at hv'; simp at hv'
    · exact chainGraph_adj_x C k' n hn d hi
  · have hveq : v = chY C k' n hn d hi := Fin.ext (by rw [chY_val]; omega)
    rw [hveq]
    apply laplacian_of_triple _ f _ (chA C k' n hn d (Nat.le_of_lt hi)) (chX C k' n hn d hi) (chB C k' n hn (d + 1) hi)
    · intro h; have hv' := congrArg Fin.val h; rw [chA_val, ite_eq_left hi, chX_val] at hv'; omega
    · intro h; have hv' := congrArg Fin.val h; rw [chA_val, ite_eq_left hi, chB_val] at hv'; simp at hv'
    · intro h; have hv' := congrArg Fin.val h; rw [chX_val, chB_val] at hv'; simp at hv'
    · exact chainGraph_adj_y C k' n hn d hi
  · have hveq : v = chB C k' n hn (d + 1) hi := Fin.ext (by rw [chB_val]; simp; omega)
    rw [hveq]
    apply laplacian_of_triple _ f _ (chX C k' n hn d hi) (chY C k' n hn d hi) (chA C k' n hn (d + 1) hi)
    · intro h; have hv' := congrArg Fin.val h; rw [chX_val, chY_val] at hv'; omega
    · intro h; have hv' := congrArg Fin.val h; rw [chX_val, chA_val] at hv'; split at hv' <;> omega
    · intro h; have hv' := congrArg Fin.val h; rw [chY_val, chA_val] at hv'; split at hv' <;> omega
    · exact chainGraph_adj_b C k' n hn d hi

/-- Laplacian of a chain-constant function `f` (`∀ u ≥ C.base, f u = sc`) on chain vertices. -/
theorem chainGraph_laplacian_chain_const (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (f : Fin n → Int) (sc : Int)
    (hChain : ∀ u : Fin n, C.base ≤ u.val → f u = sc)
    (v : Fin n) (hv : C.base ≤ v.val) :
    laplacian (chainGraph C (k' + 1) n) f v =
      (if v.val = C.base then sc - f ⟨C.p, by have := C.hp; omega⟩ else 0) +
      (if v.val = C.base + 4 * k' + 3 then sc - f ⟨C.q, by have := C.hq; omega⟩ else 0) := by
  have hp := C.hp; have hq := C.hq
  have hi : (v.val - C.base) / 4 < k' + 1 := by omega
  have hlap := laplacian_chain_vertex C k' n hn f v hv hi
  have h4 : (v.val - C.base) % 4 = 0 ∨ (v.val - C.base) % 4 = 1 ∨
            (v.val - C.base) % 4 = 2 ∨ (v.val - C.base) % 4 = 3 := by omega
  generalize hdeq : (v.val - C.base) / 4 = d at hi hlap
  rcases h4 with hr | hr | hr | hr
  · rw [hlap.1 hr, hChain v hv,
        hChain (chX C k' n hn d hi) (by rw [chX_val]; omega),
        hChain (chY C k' n hn d hi) (by rw [chY_val]; omega)]
    by_cases h0 : d = 0
    · have hv0 : v.val = C.base := by omega
      have hB : chB C k' n hn d (Nat.le_of_lt hi) = ⟨C.p, by omega⟩ :=
        Fin.ext (by rw [chB_val, ite_eq_left h0])
      rw [hB, ite_eq_left hv0, ite_eq_right (by omega : v.val ≠ C.base + 4 * k' + 3)]; omega
    · have hBge : C.base ≤ (chB C k' n hn d (Nat.le_of_lt hi)).val := by
        rw [chB_val, ite_eq_right h0]; omega
      rw [hChain (chB C k' n hn d (Nat.le_of_lt hi)) hBge, ite_eq_right (by omega : v.val ≠ C.base),
          ite_eq_right (by omega : v.val ≠ C.base + 4 * k' + 3)]; omega
  · rw [hlap.2.1 hr, hChain v hv,
        hChain (chA C k' n hn d (Nat.le_of_lt hi)) (by rw [chA_val, ite_eq_left hi]; omega),
        hChain (chY C k' n hn d hi) (by rw [chY_val]; omega),
        hChain (chB C k' n hn (d + 1) hi) (by rw [chB_val]; simp; omega),
        ite_eq_right (by omega : v.val ≠ C.base),
        ite_eq_right (by omega : v.val ≠ C.base + 4 * k' + 3)]; omega
  · rw [hlap.2.2.1 hr, hChain v hv,
        hChain (chA C k' n hn d (Nat.le_of_lt hi)) (by rw [chA_val, ite_eq_left hi]; omega),
        hChain (chX C k' n hn d hi) (by rw [chX_val]; omega),
        hChain (chB C k' n hn (d + 1) hi) (by rw [chB_val]; simp; omega),
        ite_eq_right (by omega : v.val ≠ C.base),
        ite_eq_right (by omega : v.val ≠ C.base + 4 * k' + 3)]; omega
  · rw [hlap.2.2.2 hr, hChain v hv,
        hChain (chX C k' n hn d hi) (by rw [chX_val]; omega),
        hChain (chY C k' n hn d hi) (by rw [chY_val]; omega)]
    by_cases hlast : d + 1 < k' + 1
    · have hAge : C.base ≤ (chA C k' n hn (d + 1) hi).val := by
        rw [chA_val, ite_eq_left hlast]; omega
      rw [hChain (chA C k' n hn (d + 1) hi) hAge, ite_eq_right (by omega : v.val ≠ C.base),
          ite_eq_right (by omega : v.val ≠ C.base + 4 * k' + 3)]; omega
    · have hve : v.val = C.base + 4 * k' + 3 := by omega
      have hA : chA C k' n hn (d + 1) hi = ⟨C.q, by omega⟩ :=
        Fin.ext (by rw [chA_val, ite_eq_right hlast])
      rw [hA, ite_eq_right (by omega : v.val ≠ C.base), ite_eq_left hve]; omega

/-- Universal evaluator of `laplacian (chainGraph C (k'+1) n) (subsetIndicator S) v` when
`S u = P (chainPos C u.val)`. -/
private theorem eval_pos_subset (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (P : Nat → Bool) (v : Fin n) :
    let S : Fin n → Bool := fun u => P (chainPos C u.val)
    let pI (x : Nat) : Int := if P x then 1 else 0
    (v.val < C.base →
      laplacian (chainGraph C (k' + 1) n) (subsetIndicator S) v =
        (if v.val = C.p then pI 0 - pI 1 else 0) +
        (if v.val = C.q then pI 0 - pI (4 * k' + 3) else 0)) ∧
    (C.base ≤ v.val →
      let i := (v.val - C.base) / 4
      let r := (v.val - C.base) % 4
      (r = 0 → laplacian (chainGraph C (k' + 1) n) (subsetIndicator S) v =
        3 * pI (4 * i + 1) - pI (if i = 0 then 0 else 4 * (i - 1) + 3) - 2 * pI (4 * i + 2)) ∧
      (r = 1 ∨ r = 2 → laplacian (chainGraph C (k' + 1) n) (subsetIndicator S) v =
        2 * pI (4 * i + 2) - pI (4 * i + 1) - pI (4 * i + 3)) ∧
      (r = 3 → laplacian (chainGraph C (k' + 1) n) (subsetIndicator S) v =
        3 * pI (4 * i + 3) - 2 * pI (4 * i + 2) - pI (if i + 1 < k' + 1 then 4 * (i + 1) + 1 else 0))) := by
  have hp := C.hp; have hq := C.hq
  intro S pI
  have hpos_core : ∀ u : Fin n, u.val < C.base → chainPos C u.val = 0 := fun u hu => by simp [chainPos, hu]
  have hpos_a : ∀ idx (hidx : idx < k' + 1), chainPos C (chA C k' n hn idx (Nat.le_of_lt hidx)).val = 4 * idx + 1 := by
    intro idx hidx; rw [chA_val, ite_eq_left hidx]; simp only [chainPos]
    have h1 : ¬ (C.base + 4 * idx < C.base) := by omega
    simp [h1]
  have hpos_x : ∀ idx (hidx : idx < k' + 1), chainPos C (chX C k' n hn idx hidx).val = 4 * idx + 2 := by
    intro idx hidx; rw [chX_val]; simp only [chainPos]
    have h1 : ¬ (C.base + 4 * idx + 1 < C.base) := by omega
    have h2 : (C.base + 4 * idx + 1 - C.base) / 4 = idx := by omega
    have h3 : (C.base + 4 * idx + 1 - C.base) % 4 = 1 := by omega
    simp [h1, h2, h3]
  have hpos_y : ∀ idx (hidx : idx < k' + 1), chainPos C (chY C k' n hn idx hidx).val = 4 * idx + 2 := by
    intro idx hidx; rw [chY_val]; simp only [chainPos]
    have h1 : ¬ (C.base + 4 * idx + 2 < C.base) := by omega
    have h2 : (C.base + 4 * idx + 2 - C.base) / 4 = idx := by omega
    have h3 : (C.base + 4 * idx + 2 - C.base) % 4 = 2 := by omega
    simp [h1, h2, h3]
  have hpos_b : ∀ idx (hidx : idx < k' + 1), chainPos C (chB C k' n hn (idx + 1) hidx).val = 4 * idx + 3 := by
    intro idx hidx; rw [chB_val]; simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, chainPos]
    have h1 : ¬ (C.base + 4 * idx + 3 < C.base) := by omega
    have h2 : (C.base + 4 * idx + 3 - C.base) / 4 = idx := by omega
    have h3 : (C.base + 4 * idx + 3 - C.base) % 4 = 3 := by omega
    simp [h1, h2, h3]
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have hCore : ∀ u : Fin n, u.val < C.base → S u = P 0 := fun u hu => by simp [S, hpos_core u hu]
    rw [chainGraph_laplacian_core_const C k' n hn S (P 0) hCore v hv]
    simp only [subsetIndicator, S, hpos_core v hv, hpos_a 0 (Nat.zero_lt_succ k'),
               hpos_b k' (Nat.lt_succ_self k'), pI, Nat.mul_zero, Nat.zero_add]
  · have hi : (v.val - C.base) / 4 < k' + 1 := by omega
    have hlap := laplacian_chain_vertex C k' n hn (subsetIndicator S) v hv hi
    have hnotlt : ¬ (v.val < C.base) := by omega
    refine ⟨fun hr0 => ?_, fun hr12 => ?_, fun hr3 => ?_⟩
    · rw [hlap.1 hr0]
      have hposv : chainPos C v.val = 4 * ((v.val - C.base) / 4) + 1 := by simp [chainPos, hnotlt, hr0]
      have hposB : chainPos C (chB C k' n hn ((v.val - C.base) / 4) (Nat.le_of_lt hi)).val =
          if (v.val - C.base) / 4 = 0 then 0 else 4 * ((v.val - C.base) / 4 - 1) + 3 := by
        rw [chB_val]
        by_cases h0 : (v.val - C.base) / 4 = 0
        · simp [h0, chainPos, hp]
        · simp only [h0, ↓reduceIte, chainPos]
          have h1 : ¬ (C.base + 4 * ((v.val - C.base) / 4 - 1) + 3 < C.base) := by omega
          have h2 : (C.base + 4 * ((v.val - C.base) / 4 - 1) + 3 - C.base) / 4 = (v.val - C.base) / 4 - 1 := by omega
          have h3 : (C.base + 4 * ((v.val - C.base) / 4 - 1) + 3 - C.base) % 4 = 3 := by omega
          simp [h1, h2, h3]
      simp only [subsetIndicator, S, hposv, hposB, hpos_x _ hi, hpos_y _ hi, pI]
      omega
    · rcases hr12 with hr1 | hr2
      · rw [hlap.2.1 hr1]
        have hposv : chainPos C v.val = 4 * ((v.val - C.base) / 4) + 2 := by simp [chainPos, hnotlt, hr1]
        simp only [subsetIndicator, S, hposv, hpos_a _ hi, hpos_y _ hi, hpos_b _ hi, pI]
        omega
      · rw [hlap.2.2.1 hr2]
        have hposv : chainPos C v.val = 4 * ((v.val - C.base) / 4) + 2 := by simp [chainPos, hnotlt, hr2]
        simp only [subsetIndicator, S, hposv, hpos_a _ hi, hpos_x _ hi, hpos_b _ hi, pI]
        omega
    · rw [hlap.2.2.2 hr3]
      have hposv : chainPos C v.val = 4 * ((v.val - C.base) / 4) + 3 := by simp [chainPos, hnotlt, hr3]
      have hposA : chainPos C (chA C k' n hn ((v.val - C.base) / 4 + 1) hi).val =
          if (v.val - C.base) / 4 + 1 < k' + 1 then 4 * ((v.val - C.base) / 4 + 1) + 1 else 0 := by
        rw [chA_val]
        by_cases hlt : (v.val - C.base) / 4 + 1 < k' + 1
        · simp only [hlt, ↓reduceIte, chainPos]
          have h1 : ¬ (C.base + 4 * ((v.val - C.base) / 4 + 1) < C.base) := by omega
          simp [h1]
        · simp [hlt, chainPos, hq]
      simp only [subsetIndicator, S, hposv, hpos_x _ hi, hpos_y _ hi, hposA, pI]
      omega

/-- Helper: integer indicator of a decidable proposition (`if P then 1 else 0`). -/
private theorem if_decide_eq (P : Prop) [Decidable P] :
    (if decide P = true then (1 : Int) else 0) = if P then 1 else 0 := by
  by_cases h : P <;> simp [h]

/-- **Generic Chain Move S4:** `DY(k'+1) ~ DY(0)` by firing all chain vertices (`pos > 0`). -/
theorem chain_move_S4 (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) :
    LinEquiv (chainGraph C (k' + 1) n)
      (foldDY C k' n hn (k' + 1) (Nat.le_refl _))
      (foldDY C k' n hn 0 (Nat.zero_le _)) := by
  have hp := C.hp; have hq := C.hq; have hpq := C.hpq
  let P : Nat → Bool := fun x => decide (1 ≤ x)
  apply linEquiv_fireSubset (chainGraph C (k' + 1) n) (fun u => P (chainPos C u.val))
  intro v
  have hev := eval_pos_subset C k' n hn P v
  simp only [foldDY, chip_val_eq, chA_val, chB_val, Nat.sub_self, Nat.sub_zero,
             Nat.zero_lt_succ, Nat.lt_irrefl, Nat.succ_ne_zero, Nat.add_sub_cancel,
             Nat.mul_zero, Nat.add_zero, ↓reduceIte]
  by_cases hv : v.val < C.base
  · rw [hev.1 hv]; dsimp only [P]
    simp only [if_decide_eq]
    by_cases h1 : v.val = C.p <;> by_cases h2 : v.val = C.q <;> simp_all <;> omega
  · have hge : C.base ≤ v.val := by omega
    have h4 : (v.val - C.base) % 4 = 0 ∨ (v.val - C.base) % 4 = 1 ∨
              (v.val - C.base) % 4 = 2 ∨ (v.val - C.base) % 4 = 3 := by omega
    have hd : (v.val - C.base) / 4 < k' + 1 := by omega
    generalize hdeq : (v.val - C.base) / 4 = d at hd
    have h1 : v.val ≠ C.p := by omega
    have h2 : v.val ≠ C.q := by omega
    rw [ite_eq_right h1, ite_eq_right h2]
    rcases h4 with hr | hr | hr | hr
    · have hlap := (hev.2 hge).1 hr; rw [hdeq] at hlap; rw [hlap]; dsimp only [P]; simp only [if_decide_eq]
      rw [ite_eq_right (by omega : v.val ≠ C.base + 4 * k' + 3)]
      by_cases h0 : d = 0
      · rw [ite_eq_left h0, ite_eq_left (by omega : v.val = C.base)]; split <;> split <;> omega
      · rw [ite_eq_right h0, ite_eq_right (by omega : v.val ≠ C.base)]; split <;> split <;> split <;> omega
    · have hlap := (hev.2 hge).2.1 (Or.inl hr); rw [hdeq] at hlap; rw [hlap]; dsimp only [P]; simp only [if_decide_eq]
      rw [ite_eq_right (by omega : v.val ≠ C.base), ite_eq_right (by omega : v.val ≠ C.base + 4 * k' + 3)]
      split <;> split <;> split <;> omega
    · have hlap := (hev.2 hge).2.1 (Or.inr hr); rw [hdeq] at hlap; rw [hlap]; dsimp only [P]; simp only [if_decide_eq]
      rw [ite_eq_right (by omega : v.val ≠ C.base), ite_eq_right (by omega : v.val ≠ C.base + 4 * k' + 3)]
      split <;> split <;> split <;> omega
    · have hlap := (hev.2 hge).2.2 hr; rw [hdeq] at hlap; rw [hlap]; dsimp only [P]; simp only [if_decide_eq]
      rw [ite_eq_right (by omega : v.val ≠ C.base)]
      by_cases hlast : d + 1 < k' + 1
      · rw [ite_eq_left hlast, ite_eq_right (by omega : v.val ≠ C.base + 4 * k' + 3)]; split <;> split <;> split <;> omega
      · rw [ite_eq_right hlast, ite_eq_left (by omega : v.val = C.base + 4 * k' + 3)]; split <;> split <;> omega

/-- **Generic Chain Move S1:** `DX(i) ~ DY(k' + 1 - i)` for every `0 ≤ i < k' + 1`. -/
theorem chain_move_S1 (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (i : Nat) (hi : i < k' + 1) :
    LinEquiv (chainGraph C (k' + 1) n)
      (foldDX C k' n hn i hi)
      (foldDY C k' n hn (k' + 1 - i) (by omega)) := by
  have hp := C.hp; have hq := C.hq; have hpq := C.hpq
  let j := k' - i
  let P : Nat → Bool :=
    if i ≤ j then fun x => decide (4 * i + 2 ≤ x ∧ x ≤ 4 * j + 3)
    else fun x => decide (x ≤ 4 * j + 3 ∨ 4 * i + 2 ≤ x)
  apply linEquiv_fireSubset (chainGraph C (k' + 1) n) (fun u => P (chainPos C u.val))
  intro v
  have hev := eval_pos_subset C k' n hn P v
  have hki : k' + 1 - i = j + 1 := by omega
  have hki2 : k' + 1 - (j + 1) = i := by omega
  have hRHS : foldDX C k' n hn i hi v =
      (if v.val = C.base + 4 * i + 1 then 1 else 0) +
      (if v.val = C.base + 4 * i + 2 then 1 else 0) +
      2 * (if v.val = C.base + 4 * j + 3 then 1 else 0) := by
    simp only [foldDX, chip_val_eq, chX_val, chY_val, chB_val, hki,
               Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rfl
  have hLHS : foldDY C k' n hn (k' + 1 - i) (by omega) v =
      (if v.val = C.base + 4 * j + 3 then 1 else 0) +
      (if v.val = (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) then 1 else 0) +
      2 * (if v.val = C.base + 4 * i then 1 else 0) := by
    simp only [foldDY, chip_val_eq, chA_val, chB_val, hki, hki2, hi,
               Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [hLHS, hRHS]
  -- Key property of P(x) on chain positions:
  -- P(0) = P(1) = false iff i ≤ j; P(4*k'+3) = true iff j = k' (when i ≤ j) or always (when j < i).
  have hP0 : (if P 0 = true then (1 : Int) else 0) = if i ≤ j then 0 else 1 := by
    by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega)
  have hP1 : (if P 1 = true then (1 : Int) else 0) = if i ≤ j then 0 else 1 := by
    by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega)
  have hPk : (if P (4 * k' + 3) = true then (1 : Int) else 0) = if i ≤ j then (if j = k' then 1 else 0) else 1 := by
    by_cases hij : i ≤ j
    · by_cases hjk : j = k'
      · rw [ite_eq_left hij, ite_eq_left hjk]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega
      · rw [ite_eq_left hij, ite_eq_right hjk]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega
    · rw [ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega
  -- Key property on diamond d:
  -- For r=0 (pos 4d+1): 3*P(4d+1) - P(prev) - 2*P(4d+2) = -2*[d=i] - [d=j+1]
  have hL0 : ∀ d : Nat, d < k' + 1 →
      3 * (if P (4 * d + 1) = true then (1 : Int) else 0) -
      (if P (if d = 0 then 0 else 4 * (d - 1) + 3) = true then 1 else 0) -
      2 * (if P (4 * d + 2) = true then 1 else 0) =
      -2 * (if d = i then 1 else 0) - (if d = j + 1 then 1 else 0) := by
    intro d hd
    have hPa : (if P (4 * d + 1) = true then (1 : Int) else 0) =
        if i ≤ j then (if i < d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i < d then 1 else 0) := by
      by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
    have hPx : (if P (4 * d + 2) = true then (1 : Int) else 0) =
        if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
      by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
    have hPp : (if P (if d = 0 then 0 else 4 * (d - 1) + 3) = true then (1 : Int) else 0) =
        if i ≤ j then (if d ≠ 0 ∧ i < d ∧ d ≤ j + 1 then 1 else 0) else (if d = 0 ∨ d ≤ j + 1 ∨ i < d then 1 else 0) := by
      by_cases hij : i ≤ j <;> by_cases hd0 : d = 0
      · rw [ite_eq_left hd0, ite_eq_left hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
      · rw [ite_eq_right hd0, ite_eq_left hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
      · rw [ite_eq_left hd0, ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
      · rw [ite_eq_right hd0, ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
    rw [hPa, hPx, hPp]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]
      split <;> split <;> split <;> split <;> split <;> omega
    · simp only [hij, ↓reduceIte]
      split <;> split <;> split <;> split <;> split <;> omega
  -- For r=1,2 (pos 4d+2): 2*P(4d+2) - P(4d+1) - P(4d+3) = [d=i]
  have hL12 : ∀ d : Nat, d < k' + 1 →
      2 * (if P (4 * d + 2) = true then (1 : Int) else 0) -
      (if P (4 * d + 1) = true then 1 else 0) -
      (if P (4 * d + 3) = true then 1 else 0) =
      if d = i then 1 else 0 := by
    intro d hd
    have hPa : (if P (4 * d + 1) = true then (1 : Int) else 0) =
        if i ≤ j then (if i < d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i < d then 1 else 0) := by
      by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
    have hPx : (if P (4 * d + 2) = true then (1 : Int) else 0) =
        if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
      by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
    have hPb : (if P (4 * d + 3) = true then (1 : Int) else 0) =
        if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
      by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
    rw [hPa, hPx, hPb]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]; split <;> split <;> split <;> omega
    · simp only [hij, ↓reduceIte]; split <;> split <;> split <;> omega
  -- For r=3 (pos 4d+3): 3*P(4d+3) - 2*P(4d+2) - P(next) = [d=j]
  have hL3 : ∀ d : Nat, d < k' + 1 →
      3 * (if P (4 * d + 3) = true then (1 : Int) else 0) -
      2 * (if P (4 * d + 2) = true then 1 else 0) -
      (if P (if d + 1 < k' + 1 then 4 * (d + 1) + 1 else 0) = true then 1 else 0) =
      if d = j then 1 else 0 := by
    intro d hd
    have hPx : (if P (4 * d + 2) = true then (1 : Int) else 0) =
        if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
      by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
    have hPb : (if P (4 * d + 3) = true then (1 : Int) else 0) =
        if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
      by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
    have hPn : (if P (if d + 1 < k' + 1 then 4 * (d + 1) + 1 else 0) = true then (1 : Int) else 0) =
        if i ≤ j then (if d + 1 < k' + 1 ∧ i ≤ d ∧ d < j then 1 else 0)
        else (if d + 1 = k' + 1 ∨ d < j ∨ i ≤ d then 1 else 0) := by
      by_cases hij : i ≤ j <;> by_cases hlt : d + 1 < k' + 1
      · rw [ite_eq_left hlt, ite_eq_left hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
      · rw [ite_eq_right hlt, ite_eq_left hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
      · rw [ite_eq_left hlt, ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
      · rw [ite_eq_right hlt, ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
    rw [hPx, hPb, hPn]
    by_cases hij : i ≤ j
    · simp only [hij, ↓reduceIte]; split <;> split <;> split <;> omega
    · simp only [hij, ↓reduceIte]; split <;> split <;> split <;> omega
  by_cases hv : v.val < C.base
  · rw [hev.1 hv]; dsimp only []; rw [hP0, hP1, hPk]
    have hne : v.val ≠ C.base + 4 * j + 3 ∧ v.val ≠ C.base + 4 * i ∧
               v.val ≠ C.base + 4 * i + 1 ∧ v.val ≠ C.base + 4 * i + 2 := by omega
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, ↓reduceIte]
    have hqeq : (if v.val = (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) then (1 : Int) else 0) =
        if v.val = C.q ∧ j = k' then 1 else 0 := by
      by_cases hlt : j + 1 < k' + 1 <;> simp only [hlt, ↓reduceIte] <;> (split <;> split <;> omega)
    rw [hqeq]
    by_cases hij : i ≤ j <;> simp only [hij, ↓reduceIte] <;>
      (by_cases hvq : v.val = C.q <;> by_cases hjk : j = k' <;> simp [hvq, hjk] <;> omega)
  · have hge : C.base ≤ v.val := by omega
    have h4 : (v.val - C.base) % 4 = 0 ∨ (v.val - C.base) % 4 = 1 ∨
              (v.val - C.base) % 4 = 2 ∨ (v.val - C.base) % 4 = 3 := by omega
    have hd : (v.val - C.base) / 4 < k' + 1 := by omega
    generalize hdeq : (v.val - C.base) / 4 = d at hd
    rcases h4 with hr | hr | hr | hr
    · have hlap := (hev.2 hge).1 hr; rw [hdeq] at hlap; rw [hlap, hL0 d hd]
      have hvv : v.val = C.base + 4 * d := by omega
      have hne1 : v.val ≠ C.base + 4 * i + 1 := by omega
      have hne2 : v.val ≠ C.base + 4 * i + 2 := by omega
      have hne3 : v.val ≠ C.base + 4 * j + 3 := by omega
      have hA1 : (v.val = C.base + 4 * i) ↔ d = i := by omega
      have hA2 : (v.val = if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) ↔ d = j + 1 := by
        by_cases hlt : j + 1 < k' + 1 <;> simp [hlt] <;> omega
      simp only [hne1, hne2, hne3, hA1, hA2, ↓reduceIte]; omega
    · have hlap := (hev.2 hge).2.1 (Or.inl hr); rw [hdeq] at hlap; rw [hlap, hL12 d hd]
      have hvv : v.val = C.base + 4 * d + 1 := by omega
      have hne0 : v.val ≠ C.base + 4 * i := by omega
      have hne2 : v.val ≠ C.base + 4 * i + 2 := by omega
      have hne3 : v.val ≠ C.base + 4 * j + 3 := by omega
      have hneA : v.val ≠ (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) := by
        by_cases hlt : j + 1 < k' + 1 <;> simp [hlt] <;> omega
      have hX1 : (v.val = C.base + 4 * i + 1) ↔ d = i := by omega
      simp only [hne0, hne2, hne3, hneA, hX1, ↓reduceIte]; omega
    · have hlap := (hev.2 hge).2.1 (Or.inr hr); rw [hdeq] at hlap; rw [hlap, hL12 d hd]
      have hvv : v.val = C.base + 4 * d + 2 := by omega
      have hne0 : v.val ≠ C.base + 4 * i := by omega
      have hne1 : v.val ≠ C.base + 4 * i + 1 := by omega
      have hne3 : v.val ≠ C.base + 4 * j + 3 := by omega
      have hneA : v.val ≠ (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) := by
        by_cases hlt : j + 1 < k' + 1 <;> simp [hlt] <;> omega
      have hY1 : (v.val = C.base + 4 * i + 2) ↔ d = i := by omega
      simp only [hne0, hne1, hne3, hneA, hY1, ↓reduceIte]; omega
    · have hlap := (hev.2 hge).2.2 hr; rw [hdeq] at hlap; rw [hlap, hL3 d hd]
      have hvv : v.val = C.base + 4 * d + 3 := by omega
      have hne0 : v.val ≠ C.base + 4 * i := by omega
      have hne1 : v.val ≠ C.base + 4 * i + 1 := by omega
      have hne2 : v.val ≠ C.base + 4 * i + 2 := by omega
      have hneA : v.val ≠ (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) := by
        by_cases hlt : j + 1 < k' + 1 <;> simp [hlt] <;> omega
      have hB1 : (v.val = C.base + 4 * j + 3) ↔ d = j := by omega
      simp only [hne0, hne1, hne2, hneA, hB1, ↓reduceIte]; omega

/-- **Generic Chain Move S2:** `DY(k' + 1 - i) ~ DY(i)` for every `0 ≤ i < k' + 1`. -/
theorem chain_move_S2 (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (i : Nat) (hi : i < k' + 1) :
    LinEquiv (chainGraph C (k' + 1) n)
      (foldDY C k' n hn (k' + 1 - i) (by omega))
      (foldDY C k' n hn i (Nat.le_of_lt hi)) := by
  have hp := C.hp; have hq := C.hq; have hpq := C.hpq
  let j := k' - i
  by_cases hself : j + 1 = i
  · have heq : k' + 1 - i = i := by omega
    have hfn : foldDY C k' n hn (k' + 1 - i) (by omega) = foldDY C k' n hn i (Nat.le_of_lt hi) := by
      funext v; simp [foldDY, heq]
    rw [hfn]; exact LinEquiv.refl _ _
  · let P : Nat → Bool :=
      if i ≤ j then fun x => decide (4 * i + 1 ≤ x ∧ x ≤ 4 * j + 3)
      else fun x => decide (x ≤ 4 * j + 3 ∨ 4 * i + 1 ≤ x)
    apply linEquiv_fireSubset (chainGraph C (k' + 1) n) (fun u => P (chainPos C u.val))
    intro v
    have hev := eval_pos_subset C k' n hn P v
    have hki : k' + 1 - i = j + 1 := by omega
    have hki2 : k' + 1 - (j + 1) = i := by omega
    have hRHS : foldDY C k' n hn (k' + 1 - i) (by omega) v =
        (if v.val = C.base + 4 * j + 3 then 1 else 0) +
        (if v.val = (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) then 1 else 0) +
        2 * (if v.val = C.base + 4 * i then 1 else 0) := by
      simp only [foldDY, chip_val_eq, chA_val, chB_val, hki, hki2, hi,
                 Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hLHS : foldDY C k' n hn i (Nat.le_of_lt hi) v =
        (if v.val = (if i = 0 then C.p else C.base + 4 * (i - 1) + 3) then 1 else 0) +
        (if v.val = C.base + 4 * i then 1 else 0) +
        2 * (if v.val = (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) then 1 else 0) := by
      simp only [foldDY, chip_val_eq, chA_val, chB_val, hki, hi, ↓reduceIte]
    rw [hLHS, hRHS]
    have hP0 : (if P 0 = true then (1 : Int) else 0) = if i ≤ j then 0 else 1 := by
      by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega)
    have hP1 : (if P 1 = true then (1 : Int) else 0) = if i ≤ j then (if i = 0 then 1 else 0) else 1 := by
      by_cases hij : i ≤ j
      · by_cases hi0 : i = 0
        · rw [ite_eq_left hij, ite_eq_left hi0]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega
        · rw [ite_eq_left hij, ite_eq_right hi0]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega
      · rw [ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega
    have hPk : (if P (4 * k' + 3) = true then (1 : Int) else 0) = if i ≤ j then (if j = k' then 1 else 0) else 1 := by
      by_cases hij : i ≤ j
      · by_cases hjk : j = k'
        · rw [ite_eq_left hij, ite_eq_left hjk]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega
        · rw [ite_eq_left hij, ite_eq_right hjk]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega
      · rw [ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> omega
    have hL0 : ∀ d : Nat, d < k' + 1 →
        3 * (if P (4 * d + 1) = true then (1 : Int) else 0) -
        (if P (if d = 0 then 0 else 4 * (d - 1) + 3) = true then 1 else 0) -
        2 * (if P (4 * d + 2) = true then 1 else 0) =
        (if d = i then 1 else 0) - (if d = j + 1 then 1 else 0) := by
      intro d hd
      have hPa : (if P (4 * d + 1) = true then (1 : Int) else 0) =
          if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
        by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
      have hPx : (if P (4 * d + 2) = true then (1 : Int) else 0) =
          if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
        by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
      have hPp : (if P (if d = 0 then 0 else 4 * (d - 1) + 3) = true then (1 : Int) else 0) =
          if i ≤ j then (if d ≠ 0 ∧ i < d ∧ d ≤ j + 1 then 1 else 0) else (if d = 0 ∨ d ≤ j + 1 ∨ i < d then 1 else 0) := by
        by_cases hij : i ≤ j <;> by_cases hd0 : d = 0
        · rw [ite_eq_left hd0, ite_eq_left hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
        · rw [ite_eq_right hd0, ite_eq_left hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
        · rw [ite_eq_left hd0, ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
        · rw [ite_eq_right hd0, ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
      rw [hPa, hPx, hPp]
      by_cases hij : i ≤ j
      · simp only [hij, ↓reduceIte]; split <;> split <;> split <;> split <;> omega
      · simp only [hij, ↓reduceIte]; split <;> split <;> split <;> split <;> omega
    have hL12 : ∀ d : Nat, d < k' + 1 →
        2 * (if P (4 * d + 2) = true then (1 : Int) else 0) -
        (if P (4 * d + 1) = true then 1 else 0) -
        (if P (4 * d + 3) = true then 1 else 0) = 0 := by
      intro d hd
      have hPa : (if P (4 * d + 1) = true then (1 : Int) else 0) =
          if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
        by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
      have hPx : (if P (4 * d + 2) = true then (1 : Int) else 0) =
          if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
        by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
      have hPb : (if P (4 * d + 3) = true then (1 : Int) else 0) =
          if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
        by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
      rw [hPa, hPx, hPb]; omega
    have hL3 : ∀ d : Nat, d < k' + 1 →
        3 * (if P (4 * d + 3) = true then (1 : Int) else 0) -
        2 * (if P (4 * d + 2) = true then 1 else 0) -
        (if P (if d + 1 < k' + 1 then 4 * (d + 1) + 1 else 0) = true then 1 else 0) =
        (if d = j then 1 else 0) - (if i ≠ 0 ∧ d + 1 = i then 1 else 0) := by
      intro d hd
      have hPx : (if P (4 * d + 2) = true then (1 : Int) else 0) =
          if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
        by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
      have hPb : (if P (4 * d + 3) = true then (1 : Int) else 0) =
          if i ≤ j then (if i ≤ d ∧ d ≤ j then 1 else 0) else (if d ≤ j ∨ i ≤ d then 1 else 0) := by
        by_cases hij : i ≤ j <;> (simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega)
      have hPn : (if P (if d + 1 < k' + 1 then 4 * (d + 1) + 1 else 0) = true then (1 : Int) else 0) =
          if i ≤ j then (if d + 1 < k' + 1 ∧ i ≤ d + 1 ∧ d < j then 1 else 0)
          else (if d + 1 = k' + 1 ∨ d < j ∨ i ≤ d + 1 then 1 else 0) := by
        by_cases hij : i ≤ j <;> by_cases hlt : d + 1 < k' + 1
        · rw [ite_eq_left hlt, ite_eq_left hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
        · rw [ite_eq_right hlt, ite_eq_left hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
        · rw [ite_eq_left hlt, ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
        · rw [ite_eq_right hlt, ite_eq_right hij]; simp only [P, hij, ↓reduceIte, decide_eq_true_eq]; split <;> split <;> omega
      rw [hPx, hPb, hPn]
      by_cases hij : i ≤ j
      · simp only [hij, ↓reduceIte]; split <;> split <;> split <;> split <;> omega
      · simp only [hij, ↓reduceIte]; split <;> split <;> split <;> split <;> omega
    by_cases hv : v.val < C.base
    · rw [hev.1 hv]; dsimp only []; rw [hP0, hP1, hPk]
      have hne : v.val ≠ C.base + 4 * j + 3 ∧ v.val ≠ C.base + 4 * i := by omega
      simp only [hne.1, hne.2, ↓reduceIte]
      have hpeq : (if v.val = (if i = 0 then C.p else C.base + 4 * (i - 1) + 3) then (1 : Int) else 0) =
          if v.val = C.p ∧ i = 0 then 1 else 0 := by
        by_cases hi0 : i = 0
        · rw [ite_eq_left hi0]; split <;> split <;> omega
        · rw [ite_eq_right hi0]; split <;> split <;> omega
      have hqeq : (if v.val = (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) then (1 : Int) else 0) =
          if v.val = C.q ∧ j = k' then 1 else 0 := by
        by_cases hlt : j + 1 < k' + 1
        · rw [ite_eq_left hlt]; split <;> split <;> omega
        · rw [ite_eq_right hlt]; split <;> split <;> omega
      rw [hpeq, hqeq]
      by_cases hij : i ≤ j
      · rw [ite_eq_left hij, ite_eq_left hij, ite_eq_left hij]
        by_cases hvp : v.val = C.p <;> by_cases hvq : v.val = C.q <;>
          by_cases hi0 : i = 0 <;> by_cases hjk : j = k' <;>
          simp [hvp, hvq, hi0, hjk] <;> omega
      · have hi0 : i ≠ 0 := by omega
        have hjk : j ≠ k' := by omega
        simp [hij, hi0, hjk]
    · have hge : C.base ≤ v.val := by omega
      have h4 : (v.val - C.base) % 4 = 0 ∨ (v.val - C.base) % 4 = 1 ∨
                (v.val - C.base) % 4 = 2 ∨ (v.val - C.base) % 4 = 3 := by omega
      have hd : (v.val - C.base) / 4 < k' + 1 := by omega
      generalize hdeq : (v.val - C.base) / 4 = d at hd
      rcases h4 with hr | hr | hr | hr
      · have hlap := (hev.2 hge).1 hr; rw [hdeq] at hlap; rw [hlap, hL0 d hd]
        have hvv : v.val = C.base + 4 * d := by omega
        have hne3 : v.val ≠ C.base + 4 * j + 3 := by omega
        have hneB : v.val ≠ (if i = 0 then C.p else C.base + 4 * (i - 1) + 3) := by
          by_cases hi0 : i = 0 <;> simp [hi0] <;> omega
        have hA1 : (v.val = C.base + 4 * i) ↔ d = i := by omega
        have hA2 : (v.val = if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) ↔ d = j + 1 := by
          by_cases hlt : j + 1 < k' + 1 <;> simp [hlt] <;> omega
        simp only [hne3, hneB, hA1, hA2, ↓reduceIte]; omega
      · have hlap := (hev.2 hge).2.1 (Or.inl hr); rw [hdeq] at hlap; rw [hlap, hL12 d hd]
        have hvv : v.val = C.base + 4 * d + 1 := by omega
        have hne0 : v.val ≠ C.base + 4 * i := by omega
        have hne3 : v.val ≠ C.base + 4 * j + 3 := by omega
        have hneB : v.val ≠ (if i = 0 then C.p else C.base + 4 * (i - 1) + 3) := by
          by_cases hi0 : i = 0 <;> simp [hi0] <;> omega
        have hneA : v.val ≠ (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) := by
          by_cases hlt : j + 1 < k' + 1 <;> simp [hlt] <;> omega
        simp only [hne0, hne3, hneB, hneA, ↓reduceIte]; omega
      · have hlap := (hev.2 hge).2.1 (Or.inr hr); rw [hdeq] at hlap; rw [hlap, hL12 d hd]
        have hvv : v.val = C.base + 4 * d + 2 := by omega
        have hne0 : v.val ≠ C.base + 4 * i := by omega
        have hne3 : v.val ≠ C.base + 4 * j + 3 := by omega
        have hneB : v.val ≠ (if i = 0 then C.p else C.base + 4 * (i - 1) + 3) := by
          by_cases hi0 : i = 0 <;> simp [hi0] <;> omega
        have hneA : v.val ≠ (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) := by
          by_cases hlt : j + 1 < k' + 1 <;> simp [hlt] <;> omega
        simp only [hne0, hne3, hneB, hneA, ↓reduceIte]; omega
      · have hlap := (hev.2 hge).2.2 hr; rw [hdeq] at hlap; rw [hlap, hL3 d hd]
        have hvv : v.val = C.base + 4 * d + 3 := by omega
        have hne0 : v.val ≠ C.base + 4 * i := by omega
        have hneA : v.val ≠ (if j + 1 < k' + 1 then C.base + 4 * (j + 1) else C.q) := by
          by_cases hlt : j + 1 < k' + 1 <;> simp [hlt] <;> omega
        have hB1 : (v.val = C.base + 4 * j + 3) ↔ d = j := by omega
        have hB2 : (v.val = if i = 0 then C.p else C.base + 4 * (i - 1) + 3) ↔ (i ≠ 0 ∧ d + 1 = i) := by
          by_cases hi0 : i = 0 <;> simp [hi0] <;> omega
        simp only [hne0, hneA, hB1, hB2, ↓reduceIte]; omega

/-- **Generic Repaired Fold Move S3:** for `i < j = k' - i`, `DX(i) ~ DX(j)`. -/
theorem chain_move_S3 (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (i : Nat) (hi : i < k' + 1) (hij : i < k' - i) :
    LinEquiv (chainGraph C (k' + 1) n)
      (foldDX C k' n hn i hi)
      (foldDX C k' n hn (k' - i) (by omega)) := by
  have hp := C.hp; have hq := C.hq
  let j := k' - i
  let P : Nat → Bool := fun x => decide (x ≤ 4 * i + 2 ∨ 4 * j + 3 ≤ x)
  apply linEquiv_fireSubset (chainGraph C (k' + 1) n) (fun u => P (chainPos C u.val))
  intro v
  have hev := eval_pos_subset C k' n hn P v
  have h1 : k' + 1 - i = j + 1 := by omega
  have h2 : k' + 1 - j = i + 1 := by omega
  have hRHS : foldDX C k' n hn i hi v =
      (if v.val = C.base + 4 * i + 1 then 1 else 0) +
      (if v.val = C.base + 4 * i + 2 then 1 else 0) +
      2 * (if v.val = C.base + 4 * j + 3 then 1 else 0) := by
    simp only [foldDX, chip_val_eq, chX_val, chY_val, chB_val, h1,
               Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rfl
  have hLHS : foldDX C k' n hn j (by omega) v =
      (if v.val = C.base + 4 * j + 1 then 1 else 0) +
      (if v.val = C.base + 4 * j + 2 then 1 else 0) +
      2 * (if v.val = C.base + 4 * i + 3 then 1 else 0) := by
    simp only [foldDX, chip_val_eq, chX_val, chY_val, chB_val, h2,
               Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rfl
  rw [hLHS, hRHS]
  have hL0 : ∀ d : Nat, d < k' + 1 →
      3 * (if P (4 * d + 1) = true then (1 : Int) else 0) -
      (if P (if d = 0 then 0 else 4 * (d - 1) + 3) = true then 1 else 0) -
      2 * (if P (4 * d + 2) = true then 1 else 0) = 0 := by
    intro d hd
    have hPa : (if P (4 * d + 1) = true then (1 : Int) else 0) = if d ≤ i ∨ j < d then 1 else 0 := by
      simp only [P, if_decide_eq]; split <;> split <;> omega
    have hPx : (if P (4 * d + 2) = true then (1 : Int) else 0) = if d ≤ i ∨ j < d then 1 else 0 := by
      simp only [P, if_decide_eq]; split <;> split <;> omega
    have hPp : (if P (if d = 0 then 0 else 4 * (d - 1) + 3) = true then (1 : Int) else 0) = if d ≤ i ∨ j < d then 1 else 0 := by
      by_cases hd0 : d = 0 <;> (simp only [P, hd0, ↓reduceIte, if_decide_eq]; split <;> split <;> omega)
    rw [hPa, hPx, hPp]; omega
  have hL12 : ∀ d : Nat, d < k' + 1 →
      2 * (if P (4 * d + 2) = true then (1 : Int) else 0) -
      (if P (4 * d + 1) = true then 1 else 0) -
      (if P (4 * d + 3) = true then 1 else 0) =
      (if d = i then 1 else 0) - (if d = j then 1 else 0) := by
    intro d hd
    have hPa : (if P (4 * d + 1) = true then (1 : Int) else 0) = if d ≤ i ∨ j < d then 1 else 0 := by
      simp only [P, if_decide_eq]; split <;> split <;> omega
    have hPx : (if P (4 * d + 2) = true then (1 : Int) else 0) = if d ≤ i ∨ j < d then 1 else 0 := by
      simp only [P, if_decide_eq]; split <;> split <;> omega
    have hPb : (if P (4 * d + 3) = true then (1 : Int) else 0) = if d < i ∨ j ≤ d then 1 else 0 := by
      simp only [P, if_decide_eq]; split <;> split <;> omega
    rw [hPa, hPx, hPb]; split <;> split <;> split <;> split <;> omega
  have hL3 : ∀ d : Nat, d < k' + 1 →
      3 * (if P (4 * d + 3) = true then (1 : Int) else 0) -
      2 * (if P (4 * d + 2) = true then 1 else 0) -
      (if P (if d + 1 < k' + 1 then 4 * (d + 1) + 1 else 0) = true then 1 else 0) =
      2 * (if d = j then 1 else 0) - 2 * (if d = i then 1 else 0) := by
    intro d hd
    have hPx : (if P (4 * d + 2) = true then (1 : Int) else 0) = if d ≤ i ∨ j < d then 1 else 0 := by
      simp only [P, if_decide_eq]; split <;> split <;> omega
    have hPb : (if P (4 * d + 3) = true then (1 : Int) else 0) = if d < i ∨ j ≤ d then 1 else 0 := by
      simp only [P, if_decide_eq]; split <;> split <;> omega
    have hPn : (if P (if d + 1 < k' + 1 then 4 * (d + 1) + 1 else 0) = true then (1 : Int) else 0) =
        if d < i ∨ j ≤ d then 1 else 0 := by
      by_cases hlt : d + 1 < k' + 1 <;> (simp only [P, hlt, ↓reduceIte, if_decide_eq]; split <;> split <;> omega)
    rw [hPx, hPb, hPn]; split <;> split <;> split <;> split <;> omega
  by_cases hv : v.val < C.base
  · have hP0 : P 0 = true := by simp only [P, decide_eq_true_eq]; left; omega
    have hP1 : P 1 = true := by simp only [P, decide_eq_true_eq]; left; omega
    have hPk : P (4 * k' + 3) = true := by simp only [P, decide_eq_true_eq]; right; omega
    rw [hev.1 hv]; dsimp only []; rw [hP0, hP1, hPk]
    have hne : v.val ≠ C.base + 4 * i + 1 ∧ v.val ≠ C.base + 4 * i + 2 ∧ v.val ≠ C.base + 4 * j + 3 ∧
               v.val ≠ C.base + 4 * j + 1 ∧ v.val ≠ C.base + 4 * j + 2 ∧ v.val ≠ C.base + 4 * i + 3 := by omega
    simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2, ↓reduceIte]
    omega
  · have hge : C.base ≤ v.val := by omega
    have h4 : (v.val - C.base) % 4 = 0 ∨ (v.val - C.base) % 4 = 1 ∨
              (v.val - C.base) % 4 = 2 ∨ (v.val - C.base) % 4 = 3 := by omega
    have hd : (v.val - C.base) / 4 < k' + 1 := by omega
    generalize hdeq : (v.val - C.base) / 4 = d at hd
    rcases h4 with hr | hr | hr | hr
    · have hlap := (hev.2 hge).1 hr; rw [hdeq] at hlap; rw [hlap, hL0 d hd]
      have hvv : v.val = C.base + 4 * d := by omega
      have hne : v.val ≠ C.base + 4 * i + 1 ∧ v.val ≠ C.base + 4 * i + 2 ∧ v.val ≠ C.base + 4 * j + 3 ∧
                 v.val ≠ C.base + 4 * j + 1 ∧ v.val ≠ C.base + 4 * j + 2 ∧ v.val ≠ C.base + 4 * i + 3 := by omega
      simp [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
    · have hlap := (hev.2 hge).2.1 (Or.inl hr); rw [hdeq] at hlap; rw [hlap, hL12 d hd]
      have hvv : v.val = C.base + 4 * d + 1 := by omega
      have hne : v.val ≠ C.base + 4 * i + 2 ∧ v.val ≠ C.base + 4 * j + 3 ∧
                 v.val ≠ C.base + 4 * j + 2 ∧ v.val ≠ C.base + 4 * i + 3 := by omega
      have hi1 : (v.val = C.base + 4 * i + 1) ↔ d = i := by omega
      have hj1 : (v.val = C.base + 4 * j + 1) ↔ d = j := by omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hi1, hj1, ↓reduceIte]; omega
    · have hlap := (hev.2 hge).2.1 (Or.inr hr); rw [hdeq] at hlap; rw [hlap, hL12 d hd]
      have hvv : v.val = C.base + 4 * d + 2 := by omega
      have hne : v.val ≠ C.base + 4 * i + 1 ∧ v.val ≠ C.base + 4 * j + 3 ∧
                 v.val ≠ C.base + 4 * j + 1 ∧ v.val ≠ C.base + 4 * i + 3 := by omega
      have hi2 : (v.val = C.base + 4 * i + 2) ↔ d = i := by omega
      have hj2 : (v.val = C.base + 4 * j + 2) ↔ d = j := by omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hi2, hj2, ↓reduceIte]; omega
    · have hlap := (hev.2 hge).2.2 hr; rw [hdeq] at hlap; rw [hlap, hL3 d hd]
      have hvv : v.val = C.base + 4 * d + 3 := by omega
      have hne : v.val ≠ C.base + 4 * i + 1 ∧ v.val ≠ C.base + 4 * i + 2 ∧
                 v.val ≠ C.base + 4 * j + 1 ∧ v.val ≠ C.base + 4 * j + 2 := by omega
      have hi3 : (v.val = C.base + 4 * i + 3) ↔ d = i := by omega
      have hj3 : (v.val = C.base + 4 * j + 3) ↔ d = j := by omega
      simp only [hne.1, hne.2.1, hne.2.2.1, hne.2.2.2, hi3, hj3, ↓reduceIte]; omega

private theorem foldDX_congr (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    {i₁ i₂ : Nat} (hi₁ : i₁ < k' + 1) (hi₂ : i₂ < k' + 1) (heq : i₁ = i₂) :
    foldDX C k' n hn i₁ hi₁ = foldDX C k' n hn i₂ hi₂ := by
  subst heq; rfl

/-- Symmetric form of S3: for ANY `i < k' + 1`, `DX(i) ~ DX(k' - i)`. -/
theorem chain_move_S3_any (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (i : Nat) (hi : i < k' + 1) :
    LinEquiv (chainGraph C (k' + 1) n)
      (foldDX C k' n hn i hi)
      (foldDX C k' n hn (k' - i) (by omega)) := by
  by_cases hlt : i < k' - i
  · exact chain_move_S3 C k' n hn i hi hlt
  · by_cases heq : i = k' - i
    · rw [foldDX_congr C k' n hn hi (by omega) heq]; exact LinEquiv.refl _ _
    · have hsub := chain_move_S3 C k' n hn (k' - i) (by omega) (by omega)
      have hkk : k' - (k' - i) = i := by omega
      rw [foldDX_congr C k' n hn (by omega) hi hkk] at hsub
      exact hsub.symm

/-- **Master Chain Connectivity Theorem:** every `DX(i)` (`0 ≤ i < k' + 1`) and every
`DY(j)` (`0 ≤ j ≤ k' + 1`) is linearly equivalent to `DY(0) = (p) + (a_0) + 2(q)`. -/
theorem chain_fold_all_equiv (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) :
    (∀ i (hi : i < k' + 1), LinEquiv (chainGraph C (k' + 1) n) (foldDY C k' n hn 0 (Nat.zero_le _)) (foldDX C k' n hn i hi)) ∧
    (∀ j (hj : j ≤ k' + 1), LinEquiv (chainGraph C (k' + 1) n) (foldDY C k' n hn 0 (Nat.zero_le _)) (foldDY C k' n hn j hj)) := by
  have hstep : ∀ i (hi : i < k' + 1),
      LinEquiv (chainGraph C (k' + 1) n) (foldDY C k' n hn 0 (Nat.zero_le _)) (foldDX C k' n hn i hi) := by
    intro i
    induction i with
    | zero =>
      intro hi
      have h4 := (chain_move_S4 C k' n hn).symm
      have h1 := (chain_move_S1 C k' n hn 0 hi).symm
      have hsub : k' + 1 - 0 = k' + 1 := by omega
      have hfn : foldDY C k' n hn (k' + 1 - 0) (by omega) = foldDY C k' n hn (k' + 1) (Nat.le_refl _) := by
        funext v; simp [foldDY, hsub]
      rw [hfn] at h1
      exact h4.trans h1
    | succ i' ih =>
      intro hi
      have hi' : i' < k' + 1 := by omega
      have h0 := ih hi'
      let j := k' - i'
      have hj : j < k' + 1 := by omega
      have h3 := chain_move_S3_any C k' n hn i' hi'
      have h1j := chain_move_S1 C k' n hn j hj
      have h2j := chain_move_S2 C k' n hn j hj
      have h1n := (chain_move_S1 C k' n hn (i' + 1) hi).symm
      have hkj : k' + 1 - (i' + 1) = j := by omega
      have hfn : foldDY C k' n hn (k' + 1 - (i' + 1)) (by omega) = foldDY C k' n hn j (Nat.le_of_lt hj) := by
        funext v; simp [foldDY, hkj]
      rw [hfn] at h1n
      exact (((h0.trans h3).trans h1j).trans h2j).trans h1n
  refine ⟨hstep, fun j hj => ?_⟩
  by_cases hj0 : j = 0
  · subst hj0; exact LinEquiv.refl _ _
  · have hi : k' + 1 - j < k' + 1 := by omega
    have h0 := hstep (k' + 1 - j) hi
    have h1 := chain_move_S1 C k' n hn (k' + 1 - j) hi
    have hkk : k' + 1 - (k' + 1 - j) = j := by omega
    have hfn : foldDY C k' n hn (k' + 1 - (k' + 1 - j)) (by omega) = foldDY C k' n hn j hj := by
      funext v; simp [foldDY, hkk]
    rw [hfn] at h1
    exact h0.trans h1

/-- Every chain vertex `v ≥ base` is covered by an effective divisor linearly equivalent to `DY(0)`. -/
theorem chain_fold_covers_chain (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (v : Fin n) (hv : C.base ≤ v.val) :
    ∃ D', LinEquiv (chainGraph C (k' + 1) n) (foldDY C k' n hn 0 (Nat.zero_le _)) D' ∧
      IsEffective D' ∧ 1 ≤ D' v := by
  have ⟨hDX, hDY⟩ := chain_fold_all_equiv C k' n hn
  let i := (v.val - C.base) / 4
  have hi : i < k' + 1 := by omega
  have h4 : (v.val - C.base) % 4 = 0 ∨ (v.val - C.base) % 4 = 1 ∨
            (v.val - C.base) % 4 = 2 ∨ (v.val - C.base) % 4 = 3 := by omega
  rcases h4 with hr | hr | hr | hr
  · refine ⟨foldDY C k' n hn i (Nat.le_of_lt hi), hDY i (Nat.le_of_lt hi), foldDY_isEffective _ _ _ _ _ _, ?_⟩
    have hveq : v = chA C k' n hn i (Nat.le_of_lt hi) := Fin.ext (by rw [chA_val, ite_eq_left hi]; omega)
    rw [hveq]; simp only [foldDY, chip, ↓reduceIte]; split <;> split <;> omega
  · refine ⟨foldDX C k' n hn i hi, hDX i hi, foldDX_isEffective _ _ _ _ _ _, ?_⟩
    have hveq : v = chX C k' n hn i hi := Fin.ext (by rw [chX_val]; omega)
    rw [hveq]; simp only [foldDX, chip, ↓reduceIte]; split <;> split <;> omega
  · refine ⟨foldDX C k' n hn i hi, hDX i hi, foldDX_isEffective _ _ _ _ _ _, ?_⟩
    have hveq : v = chY C k' n hn i hi := Fin.ext (by rw [chY_val]; omega)
    rw [hveq]; simp only [foldDX, chip, ↓reduceIte]; split <;> split <;> omega
  · refine ⟨foldDY C k' n hn (i + 1) hi, hDY (i + 1) hi, foldDY_isEffective _ _ _ _ _ _, ?_⟩
    have hveq : v = chB C k' n hn (i + 1) hi := Fin.ext (by rw [chB_val]; simp; omega)
    rw [hveq]; simp only [foldDY, chip, ↓reduceIte]; split <;> split <;> omega

/-! ### Core `W` (`graphW t`) Structure and Upper Bounds -/

def coreW : ChainCore where
  base := 8
  p := 2
  q := 0
  hp := by omega
  hq := by omega
  hpq := by omega
  coreRaw := coreWRaw
  coreBounded := by
    intro u v h
    simp only [coreWRaw, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ((((((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> omega

theorem graphW_eq_chainGraph (t : Nat) :
    graphW t = chainGraph coreW (t + 1) (12 + 4 * t) := rfl

theorem hnW (t : Nat) : 12 + 4 * t = coreW.base + 4 * (t + 1) := by
  dsimp only [coreW]; omega

theorem graphW_isCubic (t : Nat) : IsCubic (graphW t) := by
  intro v
  rw [graphW_eq_chainGraph t]
  by_cases hv : v.val < 8
  · have htri : ∀ (a b c : Nat) (ha : a < 12 + 4 * t) (hb : b < 12 + 4 * t) (hc : c < 12 + 4 * t),
        a ≠ b → a ≠ c → b ≠ c →
        (∀ u : Fin (12 + 4 * t), (chainGraph coreW (t + 1) (12 + 4 * t)).adj v u = true ↔
          u.val = a ∨ u.val = b ∨ u.val = c) →
        deg (chainGraph coreW (t + 1) (12 + 4 * t)) v = 3 := by
      intro a b c ha hb hc hab hac hbc hAdj
      exact deg_of_triple _ _ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
        (fun h => hab (congrArg Fin.val h)) (fun h => hac (congrArg Fin.val h))
        (fun h => hbc (congrArg Fin.val h))
        (fun u => (hAdj u).trans (by simp [Fin.ext_iff]))
    have h8 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨
              v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 := by omega
    rcases h8 with h | h | h | h | h | h | h | h
    · exact htri 3 5 (8 + 4 * t + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun u => by rw [chainGraph_adj_core coreW t _ v u hv]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw, h]; omega)
    · exact htri 4 5 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun u => by rw [chainGraph_adj_core coreW t _ v u hv]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw, h]; omega)
    · exact htri 6 7 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun u => by rw [chainGraph_adj_core coreW t _ v u hv]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw, h]; omega)
    · exact htri 0 5 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun u => by rw [chainGraph_adj_core coreW t _ v u hv]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw, h]; omega)
    · exact htri 1 6 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun u => by rw [chainGraph_adj_core coreW t _ v u hv]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw, h]; omega)
    · exact htri 0 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun u => by rw [chainGraph_adj_core coreW t _ v u hv]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw, h]; omega)
    · exact htri 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun u => by rw [chainGraph_adj_core coreW t _ v u hv]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw, h]; omega)
    · exact htri 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun u => by rw [chainGraph_adj_core coreW t _ v u hv]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw, h]; omega)
  · exact chainGraph_deg_chain coreW t (12 + 4 * t) (hnW t) v (by dsimp [coreW]; omega)

theorem graphW_isConnected (t : Nat) : IsConnected (graphW t) := by
  rw [graphW_eq_chainGraph t]
  let G := chainGraph coreW (t + 1) (12 + 4 * t)
  change IsConnected G
  apply isConnected_of_root G ⟨2, by omega⟩
  have hEdge : ∀ (a b : Nat) (ha : a < 12 + 4 * t) (hb : b < 12 + 4 * t),
      a ≠ b → (coreWRaw a b = true ∨ coreWRaw b a = true) →
      G.adj ⟨a, ha⟩ ⟨b, hb⟩ = true := by
    intro a b ha hb hne hor
    simp only [G, chainGraph, mkSimpleGraph, symIrrefl, hne, ↓reduceIte, Bool.or_eq_true]
    rcases hor with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)
  have r2 : Reachable G ⟨2, by omega⟩ ⟨2, by omega⟩ := Reachable.refl _
  have r6 : Reachable G ⟨2, by omega⟩ ⟨6, by omega⟩ :=
    Reachable.step (hEdge 2 6 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _)
  have r7 : Reachable G ⟨2, by omega⟩ ⟨7, by omega⟩ :=
    Reachable.step (hEdge 2 7 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _)
  have r3 : Reachable G ⟨2, by omega⟩ ⟨3, by omega⟩ :=
    r6.trans (Reachable.step (hEdge 6 3 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  have r4 : Reachable G ⟨2, by omega⟩ ⟨4, by omega⟩ :=
    r6.trans (Reachable.step (hEdge 6 4 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  have r0 : Reachable G ⟨2, by omega⟩ ⟨0, by omega⟩ :=
    r3.trans (Reachable.step (hEdge 3 0 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  have r5 : Reachable G ⟨2, by omega⟩ ⟨5, by omega⟩ :=
    r3.trans (Reachable.step (hEdge 3 5 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _))
  have r1 : Reachable G ⟨2, by omega⟩ ⟨1, by omega⟩ :=
    r4.trans (Reachable.step (hEdge 4 1 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  intro v
  by_cases hv : v.val < 8
  · have h8 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨
              v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 := by omega
    rcases h8 with h | h | h | h | h | h | h | h
    · exact (Fin.ext h : v = ⟨0, by omega⟩) ▸ r0
    · exact (Fin.ext h : v = ⟨1, by omega⟩) ▸ r1
    · exact (Fin.ext h : v = ⟨2, by omega⟩) ▸ r2
    · exact (Fin.ext h : v = ⟨3, by omega⟩) ▸ r3
    · exact (Fin.ext h : v = ⟨4, by omega⟩) ▸ r4
    · exact (Fin.ext h : v = ⟨5, by omega⟩) ▸ r5
    · exact (Fin.ext h : v = ⟨6, by omega⟩) ▸ r6
    · exact (Fin.ext h : v = ⟨7, by omega⟩) ▸ r7
  · let i := (v.val - 8) / 4
    have hi : i < t + 1 := by omega
    obtain ⟨ra, rx, ry, rb⟩ := chainGraph_reach_chain coreW t (12 + 4 * t) (hnW t) i hi
    have h4 : (v.val - 8) % 4 = 0 ∨ (v.val - 8) % 4 = 1 ∨ (v.val - 8) % 4 = 2 ∨ (v.val - 8) % 4 = 3 := by omega
    rcases h4 with hr | hr | hr | hr
    · have : v = chA coreW t (12 + 4 * t) (hnW t) i (Nat.le_of_lt hi) := Fin.ext (by rw [chA_val, ite_eq_left hi]; dsimp [coreW]; omega)
      rw [this]; exact ra
    · have : v = chX coreW t (12 + 4 * t) (hnW t) i hi := Fin.ext (by rw [chX_val]; dsimp [coreW]; omega)
      rw [this]; exact rx
    · have : v = chY coreW t (12 + 4 * t) (hnW t) i hi := Fin.ext (by rw [chY_val]; dsimp [coreW]; omega)
      rw [this]; exact ry
    · have : v = chB coreW t (12 + 4 * t) (hnW t) (i + 1) hi := Fin.ext (by rw [chB_val]; simp [coreW]; omega)
      rw [this]; exact rb

/-- Laplacian of ANY function `f : Fin (12 + 4 * t) → Int` on core vertices of `graphW t`. -/
theorem graphW_laplacian_core (t : Nat) (f : Fin (12 + 4 * t) → Int) (v : Fin (12 + 4 * t)) :
    (v.val = 0 → laplacian (graphW t) f v = 3 * f ⟨0, by omega⟩ - f ⟨3, by omega⟩ - f ⟨5, by omega⟩ - f ⟨8 + 4 * t + 3, by omega⟩) ∧
    (v.val = 1 → laplacian (graphW t) f v = 3 * f ⟨1, by omega⟩ - f ⟨4, by omega⟩ - f ⟨5, by omega⟩ - f ⟨7, by omega⟩) ∧
    (v.val = 2 → laplacian (graphW t) f v = 3 * f ⟨2, by omega⟩ - f ⟨6, by omega⟩ - f ⟨7, by omega⟩ - f ⟨8, by omega⟩) ∧
    (v.val = 3 → laplacian (graphW t) f v = 3 * f ⟨3, by omega⟩ - f ⟨0, by omega⟩ - f ⟨5, by omega⟩ - f ⟨6, by omega⟩) ∧
    (v.val = 4 → laplacian (graphW t) f v = 3 * f ⟨4, by omega⟩ - f ⟨1, by omega⟩ - f ⟨6, by omega⟩ - f ⟨7, by omega⟩) ∧
    (v.val = 5 → laplacian (graphW t) f v = 3 * f ⟨5, by omega⟩ - f ⟨0, by omega⟩ - f ⟨1, by omega⟩ - f ⟨3, by omega⟩) ∧
    (v.val = 6 → laplacian (graphW t) f v = 3 * f ⟨6, by omega⟩ - f ⟨2, by omega⟩ - f ⟨3, by omega⟩ - f ⟨4, by omega⟩) ∧
    (v.val = 7 → laplacian (graphW t) f v = 3 * f ⟨7, by omega⟩ - f ⟨1, by omega⟩ - f ⟨2, by omega⟩ - f ⟨4, by omega⟩) := by
  have htri : ∀ (w a b c : Nat) (hw : w < 12 + 4 * t) (ha : a < 12 + 4 * t) (hb : b < 12 + 4 * t) (hc : c < 12 + 4 * t),
      a ≠ b → a ≠ c → b ≠ c →
      (∀ u : Fin (12 + 4 * t), (graphW t).adj ⟨w, hw⟩ u = true ↔ u.val = a ∨ u.val = b ∨ u.val = c) →
      laplacian (graphW t) f ⟨w, hw⟩ = 3 * f ⟨w, hw⟩ - f ⟨a, ha⟩ - f ⟨b, hb⟩ - f ⟨c, hc⟩ := by
    intro w a b c hw ha hb hc hab hac hbc hA
    exact laplacian_of_triple _ f ⟨w, hw⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
      (fun h => hab (congrArg Fin.val h)) (fun h => hac (congrArg Fin.val h))
      (fun h => hbc (congrArg Fin.val h)) (fun u => (hA u).trans (by simp [Fin.ext_iff]))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hv0 : v = ⟨0, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 0 3 5 (8 + 4 * t + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphW_eq_chainGraph, chainGraph_adj_core coreW t _ _ u (by dsimp [coreW]; omega)]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw]; omega)
  · have hv0 : v = ⟨1, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 1 4 5 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphW_eq_chainGraph, chainGraph_adj_core coreW t _ _ u (by dsimp [coreW]; omega)]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw]; omega)
  · have hv0 : v = ⟨2, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 2 6 7 8 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphW_eq_chainGraph, chainGraph_adj_core coreW t _ _ u (by dsimp [coreW]; omega)]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw]; omega)
  · have hv0 : v = ⟨3, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 3 0 5 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphW_eq_chainGraph, chainGraph_adj_core coreW t _ _ u (by dsimp [coreW]; omega)]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw]; omega)
  · have hv0 : v = ⟨4, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 4 1 6 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphW_eq_chainGraph, chainGraph_adj_core coreW t _ _ u (by dsimp [coreW]; omega)]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw]; omega)
  · have hv0 : v = ⟨5, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 5 0 1 3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphW_eq_chainGraph, chainGraph_adj_core coreW t _ _ u (by dsimp [coreW]; omega)]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw]; omega)
  · have hv0 : v = ⟨6, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 6 2 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphW_eq_chainGraph, chainGraph_adj_core coreW t _ _ u (by dsimp [coreW]; omega)]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw]; omega)
  · have hv0 : v = ⟨7, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 7 1 2 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphW_eq_chainGraph, chainGraph_adj_core coreW t _ _ u (by dsimp [coreW]; omega)]; simp [-Fin.val_eq_zero_iff, coreW, coreWRaw]; omega)

/-- Laplacian of a chain-constant function `f` (`∀ u ≥ 8, f u = sc`) on chain vertices of `graphW t`. -/
theorem graphW_laplacian_chain_const (t : Nat) (f : Fin (12 + 4 * t) → Int) (sc : Int)
    (hChain : ∀ u : Fin (12 + 4 * t), 8 ≤ u.val → f u = sc)
    (v : Fin (12 + 4 * t)) (hv : 8 ≤ v.val) :
    laplacian (graphW t) f v =
      (if v.val = 8 then sc - f ⟨2, by omega⟩ else 0) +
      (if v.val = 8 + 4 * t + 3 then sc - f ⟨0, by omega⟩ else 0) :=
  chainGraph_laplacian_chain_const coreW t (12 + 4 * t) (hnW t) f sc hChain v hv

/-- Pure core-8 Laplacian table for `coreW` with constant chain value `sc`. -/
def coreWLap8 (s : Fin 8 → Int) (sc : Int) (j : Fin 8) : Int :=
  match j.val with
  | 0 => 3 * s ⟨0, by omega⟩ - s ⟨3, by omega⟩ - s ⟨5, by omega⟩ - sc
  | 1 => 3 * s ⟨1, by omega⟩ - s ⟨4, by omega⟩ - s ⟨5, by omega⟩ - s ⟨7, by omega⟩
  | 2 => 3 * s ⟨2, by omega⟩ - s ⟨6, by omega⟩ - s ⟨7, by omega⟩ - sc
  | 3 => 3 * s ⟨3, by omega⟩ - s ⟨0, by omega⟩ - s ⟨5, by omega⟩ - s ⟨6, by omega⟩
  | 4 => 3 * s ⟨4, by omega⟩ - s ⟨1, by omega⟩ - s ⟨6, by omega⟩ - s ⟨7, by omega⟩
  | 5 => 3 * s ⟨5, by omega⟩ - s ⟨0, by omega⟩ - s ⟨1, by omega⟩ - s ⟨3, by omega⟩
  | 6 => 3 * s ⟨6, by omega⟩ - s ⟨2, by omega⟩ - s ⟨3, by omega⟩ - s ⟨4, by omega⟩
  | _ => 3 * s ⟨7, by omega⟩ - s ⟨1, by omega⟩ - s ⟨2, by omega⟩ - s ⟨4, by omega⟩

private theorem graphW_core_move_of_profile (t : Nat)
    (D1 D2 : Fin (12 + 4 * t) → Int)
    (d1 d2 s : Fin 8 → Int) (sc : Int)
    (hD1c : ∀ j : Fin 8, D1 ⟨j.val, by omega⟩ = d1 j)
    (hD2c : ∀ j : Fin 8, D2 ⟨j.val, by omega⟩ = d2 j)
    (hCheck8 : ∀ j : Fin 8, d2 j = d1 j - coreWLap8 s sc j)
    (hTail : ∀ v : Fin (12 + 4 * t), 8 ≤ v.val →
      D2 v = D1 v - ((if v.val = 8 then sc - s ⟨2, by omega⟩ else 0) +
                     (if v.val = 8 + 4 * t + 3 then sc - s ⟨0, by omega⟩ else 0))) :
    LinEquiv (graphW t) D1 D2 := by
  let f : Fin (12 + 4 * t) → Int := fun u => if h : u.val < 8 then s ⟨u.val, h⟩ else sc
  have hfCore : ∀ (m : Nat) (hm : m < 8) (hm' : m < 12 + 4 * t), f ⟨m, hm'⟩ = s ⟨m, hm⟩ := fun m hm _ => by
    dsimp only [f]; exact dite_eq_left hm
  have hfChain : ∀ u : Fin (12 + 4 * t), 8 ≤ u.val → f u = sc := fun u hu => by
    dsimp only [f]; exact dite_eq_right (by omega : ¬ u.val < 8)
  refine ⟨f, fun v => ?_⟩
  by_cases hv : v.val < 8
  · let j : Fin 8 := ⟨v.val, hv⟩
    have hvj : v = ⟨j.val, by omega⟩ := Fin.ext rfl
    rw [hvj, hD1c j, hD2c j]
    have hL := graphW_laplacian_core t f ⟨j.val, by omega⟩
    have h8 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨
              j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 := by omega
    have hLapEq : laplacian (graphW t) f ⟨j.val, by omega⟩ = coreWLap8 s sc j := by
      rcases h8 with h | h | h | h | h | h | h | h
      · rw [hL.1 h, hfChain ⟨8 + 4 * t + 3, by omega⟩ (by dsimp; omega)]; simp [coreWLap8, h, f]
      · rw [hL.2.1 h]; simp [coreWLap8, h, f]
      · rw [hL.2.2.1 h, hfChain ⟨8, by omega⟩ (by dsimp; omega)]; simp [coreWLap8, h, f]
      · rw [hL.2.2.2.1 h]; simp [coreWLap8, h, f]
      · rw [hL.2.2.2.2.1 h]; simp [coreWLap8, h, f]
      · rw [hL.2.2.2.2.2.1 h]; simp [coreWLap8, h, f]
      · rw [hL.2.2.2.2.2.2.1 h]; simp [coreWLap8, h, f]
      · rw [hL.2.2.2.2.2.2.2 h]; simp [coreWLap8, h, f]
    rw [hLapEq]; exact hCheck8 j
  · rw [graphW_laplacian_chain_const t f sc hfChain v (by omega), hfCore 2 (by omega), hfCore 0 (by omega)]
    exact hTail v (by omega)

/-- The fold base divisor `DY(0) = (2) + (8) + 2(0)` on `graphW t`. -/
def foldBaseW (t : Nat) : Fin (12 + 4 * t) → Int :=
  foldDY coreW t (12 + 4 * t) (hnW t) 0 (Nat.zero_le _)

/-- Upper bound `gon(W_t) ≤ 4` (with explicit fold divisor `foldBaseW t`) for every `t : Nat`. -/
theorem graphW_foldBase_posRank (t : Nat) :
    IsEffective (foldBaseW t) ∧ divDeg (foldBaseW t) = 4 ∧ HasPosRank (graphW t) (foldBaseW t) := by
  refine ⟨foldDY_isEffective coreW t (12 + 4 * t) (hnW t) 0 (Nat.zero_le _),
          foldDY_divDeg coreW t (12 + 4 * t) (hnW t) 0 (Nat.zero_le _), ?_⟩
  let dBase : Fin 8 → Int := fun j => (if j.val = 2 then 1 else 0) + 2 * (if j.val = 0 then 1 else 0)
  let d1 : Fin 8 → Int := fun j => 2 * (if j.val = 2 then 1 else 0) + (if j.val = 3 then 1 else 0) + (if j.val = 5 then 1 else 0)
  let d2 : Fin 8 → Int := fun j => (if j.val = 1 then 1 else 0) + 2 * (if j.val = 6 then 1 else 0) + (if j.val = 7 then 1 else 0)
  let d3 : Fin 8 → Int := fun j => 3 * (if j.val = 4 then 1 else 0) + (if j.val = 6 then 1 else 0)
  let E1 : Fin (12 + 4 * t) → Int := fun v => if h : v.val < 8 then d1 ⟨v.val, h⟩ else 0
  let E2 : Fin (12 + 4 * t) → Int := fun v => if h : v.val < 8 then d2 ⟨v.val, h⟩ else 0
  let E3 : Fin (12 + 4 * t) → Int := fun v => if h : v.val < 8 then d3 ⟨v.val, h⟩ else 0
  have hBaseVal : ∀ v : Fin (12 + 4 * t), foldBaseW t v =
      (if v.val = 2 then 1 else 0) + (if v.val = 8 then 1 else 0) + 2 * (if v.val = 0 then 1 else 0) := by
    intro v
    simp only [foldBaseW, foldDY, chip_val_eq, chA_val, chB_val, coreW, Nat.sub_zero,
               Nat.zero_lt_succ, Nat.lt_irrefl, ↓reduceIte]
  have h1 : LinEquiv (graphW t) (foldBaseW t) E1 := by
    apply graphW_core_move_of_profile t (foldBaseW t) E1 dBase d1 (fun j => if j.val = 0 then 1 else 0) 1
    · intro j; rw [hBaseVal]; dsimp only [dBase]
      have h8 : j.val ≠ 8 := by omega
      simp [h8]
    · intro j; simp [E1, j.isLt]
    · decide
    · intro v hv
      rw [hBaseVal]; simp only [E1, show ¬ v.val < 8 by omega, ↓reduceDIte]
      have h0 : v.val ≠ 0 := by omega
      have h2 : v.val ≠ 2 := by omega
      simp only [h0, h2, ↓reduceIte]
      by_cases hv8 : v.val = 8 <;> by_cases hve : v.val = 8 + 4 * t + 3 <;> simp [hv8, hve] <;> omega
  have h2 : LinEquiv (graphW t) E2 E1 := by
    apply graphW_core_move_of_profile t E2 E1 d2 d1
      (fun j => if j.val = 1 ∨ j.val = 4 ∨ j.val = 6 ∨ j.val = 7 then 1 else 0) 0
    · intro j; simp [E2, j.isLt]
    · intro j; simp [E1, j.isLt]
    · decide
    · intro v hv; simp [E1, E2, show ¬ v.val < 8 by omega]
  have h3 : LinEquiv (graphW t) E3 E2 := by
    apply graphW_core_move_of_profile t E3 E2 d3 d2 (fun j => if j.val = 4 then 1 else 0) 0
    · intro j; simp [E3, j.isLt]
    · intro j; simp [E2, j.isLt]
    · decide
    · intro v hv; simp [E2, E3, show ¬ v.val < 8 by omega]
  have hEff1 : IsEffective E1 := fun v => by simp only [E1]; split; exact (by decide : ∀ j : Fin 8, 0 ≤ d1 j) _; exact Int.le_refl 0
  have hEff2 : IsEffective E2 := fun v => by simp only [E2]; split; exact (by decide : ∀ j : Fin 8, 0 ≤ d2 j) _; exact Int.le_refl 0
  have hEff3 : IsEffective E3 := fun v => by simp only [E3]; split; exact (by decide : ∀ j : Fin 8, 0 ≤ d3 j) _; exact Int.le_refl 0
  intro v
  by_cases hv : v.val < 8
  · have h8 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨
              v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 := by omega
    rcases h8 with h | h | h | h | h | h | h | h
    · refine ⟨foldBaseW t, LinEquiv.refl _ _, foldDY_isEffective _ _ _ _ _ _, ?_⟩
      rw [hBaseVal v]; simp [h]
    · exact ⟨E2, h1.trans h2.symm, hEff2, by simp [E2, d2, h]⟩
    · refine ⟨foldBaseW t, LinEquiv.refl _ _, foldDY_isEffective _ _ _ _ _ _, ?_⟩
      rw [hBaseVal v]; simp [h]
    · exact ⟨E1, h1, hEff1, by simp [E1, d1, h]⟩
    · exact ⟨E3, (h1.trans h2.symm).trans h3.symm, hEff3, by simp [E3, d3, h]⟩
    · exact ⟨E1, h1, hEff1, by simp [E1, d1, h]⟩
    · exact ⟨E2, h1.trans h2.symm, hEff2, by simp [E2, d2, h]⟩
    · exact ⟨E2, h1.trans h2.symm, hEff2, by simp [E2, d2, h]⟩
  · exact chain_fold_covers_chain coreW t (12 + 4 * t) (hnW t) v (by dsimp [coreW]; omega)

/-- Upper bound `mfgon(W_t) ≤ 5` uniformly for every `t : Nat`. -/
theorem graphW_mfgon_le_5 (t : Nat) :
    ∃ D : Fin (12 + 4 * t) → Int, IsMultFree D ∧ divDeg D = 5 ∧ HasPosRank (graphW t) D := by
  let D5 : Fin (12 + 4 * t) → Int := fun v =>
    chip ⟨2, by omega⟩ v + chip ⟨3, by omega⟩ v + chip ⟨5, by omega⟩ v +
    chip ⟨8, by omega⟩ v + chip ⟨8 + 4 * t + 3, by omega⟩ v
  have hPrePos : HasPosRank (graphW t) (fun v => foldBaseW t v + chip ⟨0, by omega⟩ v) :=
    (graphW_foldBase_posRank t).2.2.add_effective (fun v => by simp [chip]; split <;> omega)
  have hBaseVal : ∀ v : Fin (12 + 4 * t), foldBaseW t v =
      (if v.val = 2 then 1 else 0) + (if v.val = 8 then 1 else 0) + 2 * (if v.val = 0 then 1 else 0) := by
    intro v
    simp only [foldBaseW, foldDY, chip_val_eq, chA_val, chB_val, coreW, Nat.sub_zero,
               Nat.zero_lt_succ, Nat.lt_irrefl, ↓reduceIte]
  let dPre : Fin 8 → Int := fun j => (if j.val = 2 then 1 else 0) + 3 * (if j.val = 0 then 1 else 0)
  let dPost : Fin 8 → Int := fun j => (if j.val = 2 then 1 else 0) + (if j.val = 3 then 1 else 0) + (if j.val = 5 then 1 else 0)
  have hEq : LinEquiv (graphW t) (fun v => foldBaseW t v + chip ⟨0, by omega⟩ v) D5 := by
    apply graphW_core_move_of_profile t _ D5 dPre dPost (fun j => if j.val = 0 then 1 else 0) 0
    · intro j; rw [hBaseVal]; simp only [chip_val_eq, dPre]
      have h8 : j.val ≠ 8 := by omega
      simp only [h8, ↓reduceIte]; omega
    · intro j; simp only [D5, chip_val_eq, dPost]
      have h8 : j.val ≠ 8 := by omega
      have he : j.val ≠ 8 + 4 * t + 3 := by omega
      simp [h8, he]
    · decide
    · intro v hv
      rw [hBaseVal]; simp only [D5, chip_val_eq]
      have hc : v.val ≠ 0 ∧ v.val ≠ 2 ∧ v.val ≠ 3 ∧ v.val ≠ 5 := by omega
      simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ↓reduceIte]
      by_cases hv8 : v.val = 8 <;> by_cases hve : v.val = 8 + 4 * t + 3 <;> simp [hv8, hve] <;> omega
  refine ⟨D5, fun v => ?_, ?_, (hEq.hasPosRank_iff).mp hPrePos⟩
  · simp only [D5, chip_val_eq]
    by_cases h2 : v.val = 2 <;> by_cases h3 : v.val = 3 <;> by_cases h5 : v.val = 5 <;>
      by_cases h8 : v.val = 8 <;> by_cases he : v.val = 8 + 4 * t + 3 <;> simp_all <;> omega
  · unfold divDeg
    simp only [D5, chip]
    rw [sumFinInt_add, sumFinInt_add, sumFinInt_add, sumFinInt_add,
        sumFinInt_single, sumFinInt_single, sumFinInt_single, sumFinInt_single, sumFinInt_single]
    omega

/-! ### Core `X` (`graphX t`) Structure and Upper Bounds -/

def coreX : ChainCore where
  base := 14
  p := 2
  q := 13
  hp := by omega
  hq := by omega
  hpq := by omega
  coreRaw := coreXRaw
  coreBounded := by
    intro u v h
    simp only [coreXRaw, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (((((((((((((((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) <;> omega

theorem graphX_succ_eq_chainGraph (k' : Nat) :
    graphX (k' + 1) = chainGraph coreX (k' + 1) (14 + 4 * (k' + 1)) := rfl

theorem hnX (k' : Nat) : 14 + 4 * (k' + 1) = coreX.base + 4 * (k' + 1) := rfl

private theorem graphX_succ_core_adj (k' : Nat) (v u : Fin (14 + 4 * (k' + 1))) (hv : v.val < 14) :
    (graphX (k' + 1)).adj v u = true ↔
      (v.val ≠ u.val ∧ (coreXRaw v.val u.val = true ∨ coreXRaw u.val v.val = true)) ∨
      (v.val = 2 ∧ u.val = 14) ∨
      (v.val = 13 ∧ u.val = 14 + 4 * k' + 3) :=
  chainGraph_adj_core coreX k' (14 + 4 * (k' + 1)) v u hv

theorem graphX_isCubic (t : Nat) : IsCubic (graphX t) := by
  cases t with
  | zero =>
    intro v
    have : ∀ u : Fin 14, deg (graphX 0) u = 3 := by decide
    exact this v
  | succ k' =>
    intro v
    rw [graphX_succ_eq_chainGraph k']
    by_cases hv : v.val < 14
    · have htri : ∀ (a b c : Nat) (ha : a < 14 + 4 * (k' + 1)) (hb : b < 14 + 4 * (k' + 1)) (hc : c < 14 + 4 * (k' + 1)),
          a ≠ b → a ≠ c → b ≠ c →
          (∀ u : Fin (14 + 4 * (k' + 1)), (graphX (k' + 1)).adj v u = true ↔ u.val = a ∨ u.val = b ∨ u.val = c) →
          deg (chainGraph coreX (k' + 1) (14 + 4 * (k' + 1))) v = 3 := by
        intro a b c ha hb hc hab hac hbc hAdj
        exact deg_of_triple _ _ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
          (fun h => hab (congrArg Fin.val h)) (fun h => hac (congrArg Fin.val h))
          (fun h => hbc (congrArg Fin.val h)) (fun u => (hAdj u).trans (by simp [Fin.ext_iff]))
      have h14 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨
                 v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 := by omega
      rcases h14 with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact htri 6 11 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 7 10 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 7 12 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 8 9 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 8 9 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 8 9 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 0 12 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 1 2 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 3 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 3 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 0 1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 2 5 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
      · exact htri 0 6 (14 + 4 * k' + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (fun u => by rw [graphX_succ_core_adj k' v u hv]; simp [-Fin.val_eq_zero_iff, coreXRaw, h]; omega)
    · exact chainGraph_deg_chain coreX k' (14 + 4 * (k' + 1)) (hnX k') v (by dsimp [coreX]; omega)

theorem graphX_isConnected (t : Nat) : IsConnected (graphX t) := by
  let G := graphX t
  change IsConnected G
  apply isConnected_of_root G ⟨2, by omega⟩
  have hEdge : ∀ (a b : Nat) (ha : a < 14 + 4 * t) (hb : b < 14 + 4 * t),
      a ≠ b → (coreXRaw a b = true ∨ coreXRaw b a = true) →
      G.adj ⟨a, ha⟩ ⟨b, hb⟩ = true := by
    intro a b ha hb hne hor
    simp only [G, graphX, mkSimpleGraph, symIrrefl, hne, ↓reduceIte, Bool.or_eq_true]
    rcases hor with h1 | h2
    · exact Or.inl (Or.inl h1)
    · exact Or.inr (Or.inl h2)
  have r2  : Reachable G ⟨2, by omega⟩ ⟨2, by omega⟩  := Reachable.refl _
  have r7  : Reachable G ⟨2, by omega⟩ ⟨7, by omega⟩  := Reachable.step (hEdge 2 7 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _)
  have r12 : Reachable G ⟨2, by omega⟩ ⟨12, by omega⟩ := Reachable.step (hEdge 2 12 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _)
  have r1  : Reachable G ⟨2, by omega⟩ ⟨1, by omega⟩  := r7.trans (Reachable.step (hEdge 7 1 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  have r11 : Reachable G ⟨2, by omega⟩ ⟨11, by omega⟩ := r7.trans (Reachable.step (hEdge 7 11 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _))
  have r5  : Reachable G ⟨2, by omega⟩ ⟨5, by omega⟩  := r12.trans (Reachable.step (hEdge 12 5 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  have r6  : Reachable G ⟨2, by omega⟩ ⟨6, by omega⟩  := r12.trans (Reachable.step (hEdge 12 6 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  have r0  : Reachable G ⟨2, by omega⟩ ⟨0, by omega⟩  := r6.trans (Reachable.step (hEdge 6 0 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  have r13 : Reachable G ⟨2, by omega⟩ ⟨13, by omega⟩ := r6.trans (Reachable.step (hEdge 6 13 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _))
  have r10 : Reachable G ⟨2, by omega⟩ ⟨10, by omega⟩ := r1.trans (Reachable.step (hEdge 1 10 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _))
  have r3  : Reachable G ⟨2, by omega⟩ ⟨3, by omega⟩  := r10.trans (Reachable.step (hEdge 10 3 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  have r4  : Reachable G ⟨2, by omega⟩ ⟨4, by omega⟩  := r10.trans (Reachable.step (hEdge 10 4 (by omega) (by omega) (by omega) (Or.inr rfl)) (Reachable.refl _))
  have r8  : Reachable G ⟨2, by omega⟩ ⟨8, by omega⟩  := r3.trans (Reachable.step (hEdge 3 8 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _))
  have r9  : Reachable G ⟨2, by omega⟩ ⟨9, by omega⟩  := r3.trans (Reachable.step (hEdge 3 9 (by omega) (by omega) (by omega) (Or.inl rfl)) (Reachable.refl _))
  intro v
  by_cases hv : v.val < 14
  · have h14 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨
               v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 := by omega
    rcases h14 with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact (Fin.ext h : v = ⟨0, by omega⟩) ▸ r0
    · exact (Fin.ext h : v = ⟨1, by omega⟩) ▸ r1
    · exact (Fin.ext h : v = ⟨2, by omega⟩) ▸ r2
    · exact (Fin.ext h : v = ⟨3, by omega⟩) ▸ r3
    · exact (Fin.ext h : v = ⟨4, by omega⟩) ▸ r4
    · exact (Fin.ext h : v = ⟨5, by omega⟩) ▸ r5
    · exact (Fin.ext h : v = ⟨6, by omega⟩) ▸ r6
    · exact (Fin.ext h : v = ⟨7, by omega⟩) ▸ r7
    · exact (Fin.ext h : v = ⟨8, by omega⟩) ▸ r8
    · exact (Fin.ext h : v = ⟨9, by omega⟩) ▸ r9
    · exact (Fin.ext h : v = ⟨10, by omega⟩) ▸ r10
    · exact (Fin.ext h : v = ⟨11, by omega⟩) ▸ r11
    · exact (Fin.ext h : v = ⟨12, by omega⟩) ▸ r12
    · exact (Fin.ext h : v = ⟨13, by omega⟩) ▸ r13
  · cases t with
    | zero => omega
    | succ k' =>
      let i := (v.val - 14) / 4
      have hi : i < k' + 1 := by omega
      obtain ⟨ra, rx, ry, rb⟩ := chainGraph_reach_chain coreX k' (14 + 4 * (k' + 1)) (hnX k') i hi
      have h4 : (v.val - 14) % 4 = 0 ∨ (v.val - 14) % 4 = 1 ∨ (v.val - 14) % 4 = 2 ∨ (v.val - 14) % 4 = 3 := by omega
      rcases h4 with hr | hr | hr | hr
      · have : v = chA coreX k' (14 + 4 * (k' + 1)) (hnX k') i (Nat.le_of_lt hi) := Fin.ext (by rw [chA_val, ite_eq_left hi]; dsimp [coreX]; omega)
        rw [this]; exact ra
      · have : v = chX coreX k' (14 + 4 * (k' + 1)) (hnX k') i hi := Fin.ext (by rw [chX_val]; dsimp [coreX]; omega)
        rw [this]; exact rx
      · have : v = chY coreX k' (14 + 4 * (k' + 1)) (hnX k') i hi := Fin.ext (by rw [chY_val]; dsimp [coreX]; omega)
        rw [this]; exact ry
      · have : v = chB coreX k' (14 + 4 * (k' + 1)) (hnX k') (i + 1) hi := Fin.ext (by rw [chB_val]; simp [coreX]; omega)
        rw [this]; exact rb

/-- Laplacian of ANY function `f : Fin (14 + 4 * (k' + 1)) → Int` on core vertices of `graphX (k' + 1)`. -/
theorem graphX_succ_laplacian_core (k' : Nat) (f : Fin (14 + 4 * (k' + 1)) → Int)
    (v : Fin (14 + 4 * (k' + 1))) :
    (v.val = 0  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨0, by omega⟩ - f ⟨6, by omega⟩ - f ⟨11, by omega⟩ - f ⟨13, by omega⟩) ∧
    (v.val = 1  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨1, by omega⟩ - f ⟨7, by omega⟩ - f ⟨10, by omega⟩ - f ⟨11, by omega⟩) ∧
    (v.val = 2  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨2, by omega⟩ - f ⟨7, by omega⟩ - f ⟨12, by omega⟩ - f ⟨14, by omega⟩) ∧
    (v.val = 3  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨3, by omega⟩ - f ⟨8, by omega⟩ - f ⟨9, by omega⟩ - f ⟨10, by omega⟩) ∧
    (v.val = 4  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨4, by omega⟩ - f ⟨8, by omega⟩ - f ⟨9, by omega⟩ - f ⟨10, by omega⟩) ∧
    (v.val = 5  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨5, by omega⟩ - f ⟨8, by omega⟩ - f ⟨9, by omega⟩ - f ⟨12, by omega⟩) ∧
    (v.val = 6  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨6, by omega⟩ - f ⟨0, by omega⟩ - f ⟨12, by omega⟩ - f ⟨13, by omega⟩) ∧
    (v.val = 7  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨7, by omega⟩ - f ⟨1, by omega⟩ - f ⟨2, by omega⟩ - f ⟨11, by omega⟩) ∧
    (v.val = 8  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨8, by omega⟩ - f ⟨3, by omega⟩ - f ⟨4, by omega⟩ - f ⟨5, by omega⟩) ∧
    (v.val = 9  → laplacian (graphX (k' + 1)) f v = 3 * f ⟨9, by omega⟩ - f ⟨3, by omega⟩ - f ⟨4, by omega⟩ - f ⟨5, by omega⟩) ∧
    (v.val = 10 → laplacian (graphX (k' + 1)) f v = 3 * f ⟨10, by omega⟩ - f ⟨1, by omega⟩ - f ⟨3, by omega⟩ - f ⟨4, by omega⟩) ∧
    (v.val = 11 → laplacian (graphX (k' + 1)) f v = 3 * f ⟨11, by omega⟩ - f ⟨0, by omega⟩ - f ⟨1, by omega⟩ - f ⟨7, by omega⟩) ∧
    (v.val = 12 → laplacian (graphX (k' + 1)) f v = 3 * f ⟨12, by omega⟩ - f ⟨2, by omega⟩ - f ⟨5, by omega⟩ - f ⟨6, by omega⟩) ∧
    (v.val = 13 → laplacian (graphX (k' + 1)) f v = 3 * f ⟨13, by omega⟩ - f ⟨0, by omega⟩ - f ⟨6, by omega⟩ - f ⟨14 + 4 * k' + 3, by omega⟩) := by
  have htri : ∀ (w a b c : Nat) (hw : w < 14 + 4 * (k' + 1)) (ha : a < 14 + 4 * (k' + 1)) (hb : b < 14 + 4 * (k' + 1)) (hc : c < 14 + 4 * (k' + 1)),
      a ≠ b → a ≠ c → b ≠ c →
      (∀ u : Fin (14 + 4 * (k' + 1)), (graphX (k' + 1)).adj ⟨w, hw⟩ u = true ↔ u.val = a ∨ u.val = b ∨ u.val = c) →
      laplacian (graphX (k' + 1)) f ⟨w, hw⟩ = 3 * f ⟨w, hw⟩ - f ⟨a, ha⟩ - f ⟨b, hb⟩ - f ⟨c, hc⟩ := by
    intro w a b c hw ha hb hc hab hac hbc hA
    exact laplacian_of_triple _ f ⟨w, hw⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
      (fun h => hab (congrArg Fin.val h)) (fun h => hac (congrArg Fin.val h))
      (fun h => hbc (congrArg Fin.val h)) (fun u => (hA u).trans (by simp [Fin.ext_iff]))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
          fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hv0 : v = ⟨0, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 0 6 11 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨1, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 1 7 10 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨2, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 2 7 12 14 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨3, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 3 8 9 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨4, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 4 8 9 10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨5, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 5 8 9 12 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨6, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 6 0 12 13 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨7, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 7 1 2 11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨8, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 8 3 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨9, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 9 3 4 5 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨10, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 10 1 3 4 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨11, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 11 0 1 7 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨12, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 12 2 5 6 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)
  · have hv0 : v = ⟨13, by omega⟩ := Fin.ext h; rw [hv0]
    exact htri 13 0 6 (14 + 4 * k' + 3) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (fun u => by rw [graphX_succ_core_adj k' _ u (by dsimp; omega)]; simp [-Fin.val_eq_zero_iff, coreXRaw]; omega)

/-- Laplacian of a chain-constant function `f` (`∀ u ≥ 14, f u = sc`) on chain vertices of `graphX (k' + 1)`. -/
theorem graphX_succ_laplacian_chain_const (k' : Nat) (f : Fin (14 + 4 * (k' + 1)) → Int) (sc : Int)
    (hChain : ∀ u : Fin (14 + 4 * (k' + 1)), 14 ≤ u.val → f u = sc)
    (v : Fin (14 + 4 * (k' + 1))) (hv : 14 ≤ v.val) :
    laplacian (graphX (k' + 1)) f v =
      (if v.val = 14 then sc - f ⟨2, by omega⟩ else 0) +
      (if v.val = 14 + 4 * k' + 3 then sc - f ⟨13, by omega⟩ else 0) :=
  chainGraph_laplacian_chain_const coreX k' (14 + 4 * (k' + 1)) (hnX k') f sc hChain v hv

/-- Pure core-14 Laplacian table for `coreX` with constant chain value `sc`. -/
def coreXLap14 (s : Fin 14 → Int) (sc : Int) (j : Fin 14) : Int :=
  match j.val with
  | 0  => 3 * s ⟨0, by omega⟩ - s ⟨6, by omega⟩ - s ⟨11, by omega⟩ - s ⟨13, by omega⟩
  | 1  => 3 * s ⟨1, by omega⟩ - s ⟨7, by omega⟩ - s ⟨10, by omega⟩ - s ⟨11, by omega⟩
  | 2  => 3 * s ⟨2, by omega⟩ - s ⟨7, by omega⟩ - s ⟨12, by omega⟩ - sc
  | 3  => 3 * s ⟨3, by omega⟩ - s ⟨8, by omega⟩ - s ⟨9, by omega⟩ - s ⟨10, by omega⟩
  | 4  => 3 * s ⟨4, by omega⟩ - s ⟨8, by omega⟩ - s ⟨9, by omega⟩ - s ⟨10, by omega⟩
  | 5  => 3 * s ⟨5, by omega⟩ - s ⟨8, by omega⟩ - s ⟨9, by omega⟩ - s ⟨12, by omega⟩
  | 6  => 3 * s ⟨6, by omega⟩ - s ⟨0, by omega⟩ - s ⟨12, by omega⟩ - s ⟨13, by omega⟩
  | 7  => 3 * s ⟨7, by omega⟩ - s ⟨1, by omega⟩ - s ⟨2, by omega⟩ - s ⟨11, by omega⟩
  | 8  => 3 * s ⟨8, by omega⟩ - s ⟨3, by omega⟩ - s ⟨4, by omega⟩ - s ⟨5, by omega⟩
  | 9  => 3 * s ⟨9, by omega⟩ - s ⟨3, by omega⟩ - s ⟨4, by omega⟩ - s ⟨5, by omega⟩
  | 10 => 3 * s ⟨10, by omega⟩ - s ⟨1, by omega⟩ - s ⟨3, by omega⟩ - s ⟨4, by omega⟩
  | 11 => 3 * s ⟨11, by omega⟩ - s ⟨0, by omega⟩ - s ⟨1, by omega⟩ - s ⟨7, by omega⟩
  | 12 => 3 * s ⟨12, by omega⟩ - s ⟨2, by omega⟩ - s ⟨5, by omega⟩ - s ⟨6, by omega⟩
  | _  => 3 * s ⟨13, by omega⟩ - s ⟨0, by omega⟩ - s ⟨6, by omega⟩ - sc

/-- Soundness of `coreXLap14`: if `D1, D2, f` agree with finite 14-vertex profiles on the core
and `f` is constant `sc` on the chain, a single `decide` on `Fin 14` verifies `LinEquiv` for ALL `k'`! -/
private theorem graphX_core_move_of_profile (k' : Nat)
    (D1 D2 : Fin (14 + 4 * (k' + 1)) → Int)
    (d1 d2 s : Fin 14 → Int) (sc : Int)
    (hD1c : ∀ j : Fin 14, D1 ⟨j.val, by omega⟩ = d1 j)
    (hD2c : ∀ j : Fin 14, D2 ⟨j.val, by omega⟩ = d2 j)
    (hCheck14 : ∀ j : Fin 14, d2 j = d1 j - coreXLap14 s sc j)
    (hTail : ∀ v : Fin (14 + 4 * (k' + 1)), 14 ≤ v.val →
      D2 v = D1 v - ((if v.val = 14 then sc - s ⟨2, by omega⟩ else 0) +
                     (if v.val = 14 + 4 * k' + 3 then sc - s ⟨13, by omega⟩ else 0))) :
    LinEquiv (graphX (k' + 1)) D1 D2 := by
  let f : Fin (14 + 4 * (k' + 1)) → Int := fun u => if h : u.val < 14 then s ⟨u.val, h⟩ else sc
  have hfCore : ∀ (m : Nat) (hm : m < 14) (hm' : m < 14 + 4 * (k' + 1)), f ⟨m, hm'⟩ = s ⟨m, hm⟩ := fun m hm _ => by
    dsimp only [f]; exact dite_eq_left hm
  have hfChain : ∀ u : Fin (14 + 4 * (k' + 1)), 14 ≤ u.val → f u = sc := fun u hu => by
    dsimp only [f]; exact dite_eq_right (by omega : ¬ u.val < 14)
  refine ⟨f, fun v => ?_⟩
  by_cases hv : v.val < 14
  · let j : Fin 14 := ⟨v.val, hv⟩
    have hvj : v = ⟨j.val, by omega⟩ := Fin.ext rfl
    rw [hvj, hD1c j, hD2c j]
    have hL := graphX_succ_laplacian_core k' f ⟨j.val, by omega⟩
    have h14 : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨ j.val = 6 ∨
               j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 := by omega
    have hLapEq : laplacian (graphX (k' + 1)) f ⟨j.val, by omega⟩ = coreXLap14 s sc j := by
      rcases h14 with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · rw [hL.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.1 h, hfChain ⟨14, by omega⟩ (by dsimp; omega)]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.2.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.2.2.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.2.2.2.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.2.2.2.2.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.2.2.2.2.2.2.2.2.1 h]; simp [coreXLap14, h, f]
      · rw [hL.2.2.2.2.2.2.2.2.2.2.2.2.2 h, hfChain ⟨14 + 4 * k' + 3, by omega⟩ (by dsimp; omega)]; simp [coreXLap14, h, f]
    rw [hLapEq]
    exact hCheck14 j
  · rw [graphX_succ_laplacian_chain_const k' f sc hfChain v (by omega), hfCore 2 (by omega), hfCore 13 (by omega)]
    exact hTail v (by omega)

/-- Pure 14-vertex Laplacian table for `graphX 0` (where port `2` connects directly to port `13`). -/
def coreXLap14Zero (s : Fin 14 → Int) (j : Fin 14) : Int :=
  match j.val with
  | 0  => 3 * s ⟨0, by omega⟩ - s ⟨6, by omega⟩ - s ⟨11, by omega⟩ - s ⟨13, by omega⟩
  | 1  => 3 * s ⟨1, by omega⟩ - s ⟨7, by omega⟩ - s ⟨10, by omega⟩ - s ⟨11, by omega⟩
  | 2  => 3 * s ⟨2, by omega⟩ - s ⟨7, by omega⟩ - s ⟨12, by omega⟩ - s ⟨13, by omega⟩
  | 3  => 3 * s ⟨3, by omega⟩ - s ⟨8, by omega⟩ - s ⟨9, by omega⟩ - s ⟨10, by omega⟩
  | 4  => 3 * s ⟨4, by omega⟩ - s ⟨8, by omega⟩ - s ⟨9, by omega⟩ - s ⟨10, by omega⟩
  | 5  => 3 * s ⟨5, by omega⟩ - s ⟨8, by omega⟩ - s ⟨9, by omega⟩ - s ⟨12, by omega⟩
  | 6  => 3 * s ⟨6, by omega⟩ - s ⟨0, by omega⟩ - s ⟨12, by omega⟩ - s ⟨13, by omega⟩
  | 7  => 3 * s ⟨7, by omega⟩ - s ⟨1, by omega⟩ - s ⟨2, by omega⟩ - s ⟨11, by omega⟩
  | 8  => 3 * s ⟨8, by omega⟩ - s ⟨3, by omega⟩ - s ⟨4, by omega⟩ - s ⟨5, by omega⟩
  | 9  => 3 * s ⟨9, by omega⟩ - s ⟨3, by omega⟩ - s ⟨4, by omega⟩ - s ⟨5, by omega⟩
  | 10 => 3 * s ⟨10, by omega⟩ - s ⟨1, by omega⟩ - s ⟨3, by omega⟩ - s ⟨4, by omega⟩
  | 11 => 3 * s ⟨11, by omega⟩ - s ⟨0, by omega⟩ - s ⟨1, by omega⟩ - s ⟨7, by omega⟩
  | 12 => 3 * s ⟨12, by omega⟩ - s ⟨2, by omega⟩ - s ⟨5, by omega⟩ - s ⟨6, by omega⟩
  | _  => 3 * s ⟨13, by omega⟩ - s ⟨0, by omega⟩ - s ⟨2, by omega⟩ - s ⟨6, by omega⟩

private theorem graphX_zero_laplacian (f : Fin 14 → Int) (v : Fin 14) :
    laplacian (graphX 0) f v = coreXLap14Zero f v := by
  have htri : ∀ (w a b c : Fin 14), a ≠ b → a ≠ c → b ≠ c →
      (∀ u : Fin 14, (graphX 0).adj w u = true ↔ u = a ∨ u = b ∨ u = c) →
      laplacian (graphX 0) f w = 3 * f w - f a - f b - f c :=
    fun w a b c hab hac hbc hA => laplacian_of_triple (graphX 0) f w a b c hab hac hbc hA
  have h14 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨
             v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 := by omega
  rcases h14 with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have hv0 : v = ⟨0, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨0, by decide⟩ ⟨6, by decide⟩ ⟨11, by decide⟩ ⟨13, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨1, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨1, by decide⟩ ⟨7, by decide⟩ ⟨10, by decide⟩ ⟨11, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨2, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨2, by decide⟩ ⟨7, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨3, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨3, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨4, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨4, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨10, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨5, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨5, by decide⟩ ⟨8, by decide⟩ ⟨9, by decide⟩ ⟨12, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨6, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨6, by decide⟩ ⟨0, by decide⟩ ⟨12, by decide⟩ ⟨13, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨7, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨7, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨11, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨8, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨8, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨9, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨9, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨10, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨10, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨4, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨11, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨11, by decide⟩ ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨7, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨12, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨12, by decide⟩ ⟨2, by decide⟩ ⟨5, by decide⟩ ⟨6, by decide⟩ (by decide) (by decide) (by decide) (by decide)
  · have hv0 : v = ⟨13, by decide⟩ := Fin.ext h; rw [hv0]; exact htri ⟨13, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide) (by decide) (by decide) (by decide)

private theorem graphX_zero_move (D1 D2 s : Fin 14 → Int)
    (hCheck : ∀ j : Fin 14, D2 j = D1 j - coreXLap14Zero s j) :
    LinEquiv (graphX 0) D1 D2 :=
  ⟨s, fun v => by rw [graphX_zero_laplacian]; exact hCheck v⟩

/-- The fold base divisor `M0 = (0) + 2(2) + (6)` on `graphX t` (works for EVERY `t : Nat`). -/
def foldBaseX (t : Nat) : Fin (14 + 4 * t) → Int :=
  fun v => chip ⟨0, by omega⟩ v + 2 * chip ⟨2, by omega⟩ v + chip ⟨6, by omega⟩ v

/-- Lift a 14-vertex core divisor profile `d` to `Fin (14 + 4 * (k' + 1))` (0 on chain). -/
def liftCoreX (k' : Nat) (d : Fin 14 → Int) (v : Fin (14 + 4 * (k' + 1))) : Int :=
  if h : v.val < 14 then d ⟨v.val, h⟩ else 0

/-- Upper bound `gon(X_t) ≤ 4` (with explicit fold divisor `foldBaseX t`) for every `t : Nat`. -/
theorem graphX_foldBase_posRank (t : Nat) :
    IsEffective (foldBaseX t) ∧ divDeg (foldBaseX t) = 4 ∧ HasPosRank (graphX t) (foldBaseX t) := by
  have hEff0 : IsEffective (foldBaseX t) := fun v => by simp [foldBaseX, chip]; split <;> split <;> split <;> omega
  have hDeg0 : divDeg (foldBaseX t) = 4 := by
    unfold divDeg foldBaseX chip
    rw [sumFinInt_add, sumFinInt_add, sumFinInt_single, sumFinInt_mul_left, sumFinInt_single, sumFinInt_single]
    omega
  refine ⟨hEff0, hDeg0, ?_⟩
  cases t with
  | zero =>
    let d13 : Fin 14 → Int := fun j => (if j.val = 2 then 1 else 0) + 3 * (if j.val = 13 then 1 else 0)
    let d1  : Fin 14 → Int := fun j => (if j.val = 7 then 1 else 0) + (if j.val = 11 then 1 else 0) + 2 * (if j.val = 12 then 1 else 0)
    let d2  : Fin 14 → Int := fun j => 2 * (if j.val = 1 then 1 else 0) + (if j.val = 5 then 1 else 0) + (if j.val = 12 then 1 else 0)
    let d3  : Fin 14 → Int := fun j => (if j.val = 1 then 1 else 0) + 2 * (if j.val = 5 then 1 else 0) + (if j.val = 10 then 1 else 0)
    let d4  : Fin 14 → Int := fun j => (if j.val = 8 then 1 else 0) + (if j.val = 9 then 1 else 0) + 2 * (if j.val = 10 then 1 else 0)
    let d5  : Fin 14 → Int := fun j => 3 * (if j.val = 3 then 1 else 0) + (if j.val = 10 then 1 else 0)
    let d6  : Fin 14 → Int := fun j => 3 * (if j.val = 4 then 1 else 0) + (if j.val = 10 then 1 else 0)
    have h0_13 : LinEquiv (graphX 0) (foldBaseX 0) d13 :=
      graphX_zero_move _ _ (fun j => if j.val = 13 then -1 else 0) (by decide)
    have h0_1 : LinEquiv (graphX 0) (foldBaseX 0) d1 :=
      graphX_zero_move _ _ (fun j => if j.val = 0 ∨ j.val = 2 ∨ j.val = 6 ∨ j.val = 13 then 1 else 0) (by decide)
    have h1_2 : LinEquiv (graphX 0) d1 d2 :=
      graphX_zero_move _ _ (fun j => if j.val = 0 ∨ j.val = 2 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 then 1 else 0) (by decide)
    have h2_3 : LinEquiv (graphX 0) d2 d3 :=
      graphX_zero_move _ _ (fun j => if j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 then 1 else 0) (by decide)
    have h3_4 : LinEquiv (graphX 0) d3 d4 :=
      graphX_zero_move _ _ (fun j => if j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 then 1 else 0) (by decide)
    have h5_4 : LinEquiv (graphX 0) d5 d4 :=
      graphX_zero_move _ _ (fun j => if j.val = 3 then 1 else 0) (by decide)
    have h6_4 : LinEquiv (graphX 0) d6 d4 :=
      graphX_zero_move _ _ (fun j => if j.val = 4 then 1 else 0) (by decide)
    have hE13 : IsEffective d13 := by unfold IsEffective; decide
    have hE1  : IsEffective d1  := by unfold IsEffective; decide
    have hE2  : IsEffective d2  := by unfold IsEffective; decide
    have hE3  : IsEffective d3  := by unfold IsEffective; decide
    have hE4  : IsEffective d4  := by unfold IsEffective; decide
    have hE5  : IsEffective d5  := by unfold IsEffective; decide
    have hE6  : IsEffective d6  := by unfold IsEffective; decide
    intro v
    have h14 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨
               v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 := by omega
    rcases h14 with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨foldBaseX 0, LinEquiv.refl _ _, hEff0, by simp only [foldBaseX, chip_val_eq, h]; decide⟩
    · exact ⟨d2, h0_1.trans h1_2, hE2, by simp [d2, h]⟩
    · exact ⟨foldBaseX 0, LinEquiv.refl _ _, hEff0, by simp only [foldBaseX, chip_val_eq, h]; decide⟩
    · exact ⟨d5, (((h0_1.trans h1_2).trans h2_3).trans h3_4).trans h5_4.symm, hE5, by simp [d5, h]⟩
    · exact ⟨d6, (((h0_1.trans h1_2).trans h2_3).trans h3_4).trans h6_4.symm, hE6, by simp [d6, h]⟩
    · exact ⟨d2, h0_1.trans h1_2, hE2, by simp [d2, h]⟩
    · exact ⟨foldBaseX 0, LinEquiv.refl _ _, hEff0, by simp only [foldBaseX, chip_val_eq, h]; decide⟩
    · exact ⟨d1, h0_1, hE1, by simp [d1, h]⟩
    · exact ⟨d4, ((h0_1.trans h1_2).trans h2_3).trans h3_4, hE4, by simp [d4, h]⟩
    · exact ⟨d4, ((h0_1.trans h1_2).trans h2_3).trans h3_4, hE4, by simp [d4, h]⟩
    · exact ⟨d3, (h0_1.trans h1_2).trans h2_3, hE3, by simp [d3, h]⟩
    · exact ⟨d1, h0_1, hE1, by simp [d1, h]⟩
    · exact ⟨d1, h0_1, hE1, by simp [d1, h]⟩
    · exact ⟨d13, h0_13, hE13, by simp [d13, h]⟩
  | succ k' =>
    let dY0 : Fin 14 → Int := fun j => (if j.val = 2 then 1 else 0) + 2 * (if j.val = 13 then 1 else 0)
    let d0  : Fin 14 → Int := fun j => (if j.val = 0 then 1 else 0) + 2 * (if j.val = 2 then 1 else 0) + (if j.val = 6 then 1 else 0)
    let d1  : Fin 14 → Int := fun j => (if j.val = 7 then 1 else 0) + (if j.val = 11 then 1 else 0) + 2 * (if j.val = 12 then 1 else 0)
    let d2  : Fin 14 → Int := fun j => 2 * (if j.val = 1 then 1 else 0) + (if j.val = 5 then 1 else 0) + (if j.val = 12 then 1 else 0)
    let d3  : Fin 14 → Int := fun j => (if j.val = 1 then 1 else 0) + 2 * (if j.val = 5 then 1 else 0) + (if j.val = 10 then 1 else 0)
    let d4  : Fin 14 → Int := fun j => (if j.val = 8 then 1 else 0) + (if j.val = 9 then 1 else 0) + 2 * (if j.val = 10 then 1 else 0)
    let d5  : Fin 14 → Int := fun j => 3 * (if j.val = 3 then 1 else 0) + (if j.val = 10 then 1 else 0)
    let d6  : Fin 14 → Int := fun j => 3 * (if j.val = 4 then 1 else 0) + (if j.val = 10 then 1 else 0)
    let DY0 := foldDY coreX k' (14 + 4 * (k' + 1)) (hnX k') 0 (Nat.zero_le _)
    let M0  := foldBaseX (k' + 1)
    let M1  := liftCoreX k' d1
    let M2  := liftCoreX k' d2
    let M3  := liftCoreX k' d3
    let M4  := liftCoreX k' d4
    let M5  := liftCoreX k' d5
    let M6  := liftCoreX k' d6
    have hDY0Val : ∀ v : Fin (14 + 4 * (k' + 1)), DY0 v =
        (if v.val = 2 then 1 else 0) + (if v.val = 14 then 1 else 0) + 2 * (if v.val = 13 then 1 else 0) := by
      intro v
      dsimp only [DY0, foldDY]
      simp only [chip_val_eq, chA_val, chB_val, Nat.sub_zero, Nat.zero_lt_succ, Nat.lt_irrefl, ↓reduceIte]
      rfl
    have hM0c : ∀ j : Fin 14, M0 ⟨j.val, by omega⟩ = d0 j := fun j => by
      simp only [M0, foldBaseX, d0, chip_val_eq]
    have hDY0_M0 : LinEquiv (graphX (k' + 1)) DY0 M0 := by
      apply graphX_core_move_of_profile k' DY0 M0 dY0 d0 (fun j => if j.val = 13 then 1 else 0) 1
      · intro j; rw [hDY0Val]; dsimp only [dY0]
        have hne : j.val ≠ 14 := by omega
        simp [hne]
      · exact hM0c
      · decide
      · intro v hv
        rw [hDY0Val]; simp only [M0, foldBaseX, chip_val_eq]
        have h0 : v.val ≠ 0 := by omega
        have h2 : v.val ≠ 2 := by omega
        have h6 : v.val ≠ 6 := by omega
        have h13 : v.val ≠ 13 := by omega
        simp only [h0, h2, h6, h13, ↓reduceIte]
        by_cases hv14 : v.val = 14 <;> by_cases hve : v.val = 14 + 4 * k' + 3 <;> simp [hv14, hve] <;> omega
    have hM0_M1 : LinEquiv (graphX (k' + 1)) M0 M1 := by
      apply graphX_core_move_of_profile k' M0 M1 d0 d1
        (fun j => if j.val = 0 ∨ j.val = 2 ∨ j.val = 6 ∨ j.val = 13 then 1 else 0) 1
      · exact hM0c
      · intro j; simp [M1, liftCoreX, j.isLt]
      · decide
      · intro v hv; simp only [M0, foldBaseX, M1, liftCoreX, chip_val_eq, show ¬ v.val < 14 by omega, ↓reduceDIte]
        have h0 : v.val ≠ 0 := by omega
        have h2 : v.val ≠ 2 := by omega
        have h6 : v.val ≠ 6 := by omega
        simp [h0, h2, h6]
    have hM1_M2 : LinEquiv (graphX (k' + 1)) M1 M2 := by
      apply graphX_core_move_of_profile k' M1 M2 d1 d2
        (fun j => if j.val = 0 ∨ j.val = 2 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 then 1 else 0) 1
      · intro j; simp [M1, liftCoreX, j.isLt]
      · intro j; simp [M2, liftCoreX, j.isLt]
      · decide
      · intro v hv; simp [M1, M2, liftCoreX, show ¬ v.val < 14 by omega]
    have hM2_M3 : LinEquiv (graphX (k' + 1)) M2 M3 := by
      apply graphX_core_move_of_profile k' M2 M3 d2 d3
        (fun j => if j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 then 1 else 0) 1
      · intro j; simp [M2, liftCoreX, j.isLt]
      · intro j; simp [M3, liftCoreX, j.isLt]
      · decide
      · intro v hv; simp [M2, M3, liftCoreX, show ¬ v.val < 14 by omega]
    have hM3_M4 : LinEquiv (graphX (k' + 1)) M3 M4 := by
      apply graphX_core_move_of_profile k' M3 M4 d3 d4
        (fun j => if j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 5 ∨ j.val = 6 ∨ j.val = 7 ∨ j.val = 11 ∨ j.val = 12 ∨ j.val = 13 then 1 else 0) 1
      · intro j; simp [M3, liftCoreX, j.isLt]
      · intro j; simp [M4, liftCoreX, j.isLt]
      · decide
      · intro v hv; simp [M3, M4, liftCoreX, show ¬ v.val < 14 by omega]
    have hM5_M4 : LinEquiv (graphX (k' + 1)) M5 M4 := by
      apply graphX_core_move_of_profile k' M5 M4 d5 d4 (fun j => if j.val = 3 then 1 else 0) 0
      · intro j; simp [M5, liftCoreX, j.isLt]
      · intro j; simp [M4, liftCoreX, j.isLt]
      · decide
      · intro v hv; simp [M5, M4, liftCoreX, show ¬ v.val < 14 by omega]
    have hM6_M4 : LinEquiv (graphX (k' + 1)) M6 M4 := by
      apply graphX_core_move_of_profile k' M6 M4 d6 d4 (fun j => if j.val = 4 then 1 else 0) 0
      · intro j; simp [M6, liftCoreX, j.isLt]
      · intro j; simp [M4, liftCoreX, j.isLt]
      · decide
      · intro v hv; simp [M6, M4, liftCoreX, show ¬ v.val < 14 by omega]
    have hLiftEff : ∀ d : Fin 14 → Int, (∀ j, 0 ≤ d j) → IsEffective (liftCoreX k' d) := fun d hd v => by
      simp only [liftCoreX]; split; exact hd _; exact Int.le_refl 0
    have hE1 : IsEffective M1 := hLiftEff d1 (by decide)
    have hE2 : IsEffective M2 := hLiftEff d2 (by decide)
    have hE3 : IsEffective M3 := hLiftEff d3 (by decide)
    have hE4 : IsEffective M4 := hLiftEff d4 (by decide)
    have hE5 : IsEffective M5 := hLiftEff d5 (by decide)
    have hE6 : IsEffective M6 := hLiftEff d6 (by decide)
    intro v
    by_cases hv : v.val < 14
    · have h14 : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨
                 v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 := by omega
      rcases h14 with h | h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact ⟨M0, LinEquiv.refl _ _, hEff0, by simp [M0, foldBaseX, chip_val_eq, h]⟩
      · exact ⟨M2, hM0_M1.trans hM1_M2, hE2, by simp [M2, liftCoreX, d2, h]⟩
      · exact ⟨M0, LinEquiv.refl _ _, hEff0, by simp [M0, foldBaseX, chip_val_eq, h]⟩
      · exact ⟨M5, (((hM0_M1.trans hM1_M2).trans hM2_M3).trans hM3_M4).trans hM5_M4.symm, hE5, by simp [M5, liftCoreX, d5, h]⟩
      · exact ⟨M6, (((hM0_M1.trans hM1_M2).trans hM2_M3).trans hM3_M4).trans hM6_M4.symm, hE6, by simp [M6, liftCoreX, d6, h]⟩
      · exact ⟨M2, hM0_M1.trans hM1_M2, hE2, by simp [M2, liftCoreX, d2, h]⟩
      · exact ⟨M0, LinEquiv.refl _ _, hEff0, by simp [M0, foldBaseX, chip_val_eq, h]⟩
      · exact ⟨M1, hM0_M1, hE1, by simp [M1, liftCoreX, d1, h]⟩
      · exact ⟨M4, ((hM0_M1.trans hM1_M2).trans hM2_M3).trans hM3_M4, hE4, by simp [M4, liftCoreX, d4, h]⟩
      · exact ⟨M4, ((hM0_M1.trans hM1_M2).trans hM2_M3).trans hM3_M4, hE4, by simp [M4, liftCoreX, d4, h]⟩
      · exact ⟨M3, (hM0_M1.trans hM1_M2).trans hM2_M3, hE3, by simp [M3, liftCoreX, d3, h]⟩
      · exact ⟨M1, hM0_M1, hE1, by simp [M1, liftCoreX, d1, h]⟩
      · exact ⟨M1, hM0_M1, hE1, by simp [M1, liftCoreX, d1, h]⟩
      · refine ⟨DY0, hDY0_M0.symm, foldDY_isEffective _ _ _ _ _ _, ?_⟩
        rw [hDY0Val]; simp [h]
    · obtain ⟨D', hEq', hEff', hcov'⟩ := chain_fold_covers_chain coreX k' (14 + 4 * (k' + 1)) (hnX k') v (by dsimp [coreX]; omega)
      exact ⟨D', hDY0_M0.symm.trans hEq', hEff', hcov'⟩

/-- Upper bound `mfgon(X_t) ≤ 5` uniformly for every `t : Nat` by firing `{2}` on `foldBaseX t + (2)`. -/
theorem graphX_mfgon_le_5 (t : Nat) :
    ∃ D : Fin (14 + 4 * t) → Int, IsMultFree D ∧ divDeg D = 5 ∧ HasPosRank (graphX t) D := by
  have hPrePos : HasPosRank (graphX t) (fun v => foldBaseX t v + chip ⟨2, by omega⟩ v) :=
    (graphX_foldBase_posRank t).2.2.add_effective (fun v => by simp [chip]; split <;> omega)
  cases t with
  | zero =>
    let D5 : Fin 14 → Int := fun v =>
      chip ⟨0, by omega⟩ v + chip ⟨6, by omega⟩ v + chip ⟨7, by omega⟩ v +
      chip ⟨12, by omega⟩ v + chip ⟨13, by omega⟩ v
    have hEq : LinEquiv (graphX 0) (fun v => foldBaseX 0 v + chip ⟨2, by omega⟩ v) D5 :=
      graphX_zero_move _ _ (fun j => if j.val = 2 then 1 else 0) (by decide)
    refine ⟨D5, by unfold IsMultFree; decide, by decide, (hEq.hasPosRank_iff).mp hPrePos⟩
  | succ k' =>
    let D5 : Fin (14 + 4 * (k' + 1)) → Int := fun v =>
      chip ⟨0, by omega⟩ v + chip ⟨6, by omega⟩ v + chip ⟨7, by omega⟩ v +
      chip ⟨12, by omega⟩ v + chip ⟨14, by omega⟩ v
    let dPre : Fin 14 → Int := fun j => (if j.val = 0 then 1 else 0) + 3 * (if j.val = 2 then 1 else 0) + (if j.val = 6 then 1 else 0)
    let dPost : Fin 14 → Int := fun j => (if j.val = 0 then 1 else 0) + (if j.val = 6 then 1 else 0) + (if j.val = 7 then 1 else 0) + (if j.val = 12 then 1 else 0)
    have hEq : LinEquiv (graphX (k' + 1)) (fun v => foldBaseX (k' + 1) v + chip ⟨2, by omega⟩ v) D5 := by
      apply graphX_core_move_of_profile k' _ D5 dPre dPost (fun j => if j.val = 2 then 1 else 0) 0
      · intro j; simp only [foldBaseX, dPre, chip_val_eq]; omega
      · intro j; simp only [D5, dPost, chip_val_eq]
        have h14 : j.val ≠ 14 := by omega
        simp [h14]
      · decide
      · intro v hv
        simp only [foldBaseX, D5, chip_val_eq]
        have h0 : v.val ≠ 0 := by omega
        have h2 : v.val ≠ 2 := by omega
        have h6 : v.val ≠ 6 := by omega
        have h7 : v.val ≠ 7 := by omega
        have h12 : v.val ≠ 12 := by omega
        simp only [h0, h2, h6, h7, h12, ↓reduceIte]
        by_cases hv14 : v.val = 14 <;> by_cases hve : v.val = 14 + 4 * k' + 3 <;> simp [hv14, hve] <;> omega
    refine ⟨D5, fun v => ?_, ?_, (hEq.hasPosRank_iff).mp hPrePos⟩
    · simp only [D5, chip_val_eq]
      by_cases h0 : v.val = 0 <;> by_cases h6 : v.val = 6 <;> by_cases h7 : v.val = 7 <;>
        by_cases h12 : v.val = 12 <;> by_cases h14 : v.val = 14 <;> simp_all <;> omega
    · simp only [divDeg, D5, chip]
      rw [sumFinInt_add, sumFinInt_add, sumFinInt_add, sumFinInt_add,
          sumFinInt_single, sumFinInt_single, sumFinInt_single, sumFinInt_single, sumFinInt_single]
      omega

end CubicGonalityGap45
