/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubicGonalityGap45.ChainUpper

/-!
# Generic Diamond-Chain Harmonic Characters and Chip-List Decomposition

Pure core Lean 4 (zero Mathlib) foundation for the symbolic lower bounds (`gon ≥ 4`,
`mfgon ≥ 5`) on arbitrary core-plus-diamond-chain graphs `chainGraph C (k' + 1) n`:
* Decomposition of effective degree-`d` divisors into explicit vertex lists (`d = 3, 4`).
* Universal 2-step and 3-step window contradiction lemmas (`omega`-pure).
* Local diamond characters `charJ` (mod 4) and connector characters `charK` (mod 8)
  proved harmonic for every `ChainCore` and `k' ≥ 1`.
* Abstract `ChainCharSpec` packaging a circulation potential `Hv`, proving generic
  harmonicity of `charG` (mod `N = 4*s*k + c0`) and `charG1` (mod `8*N`), the
  Comparison Lemma (`|m| ≤ 3`), and the Separation Lemma (`0 < d < k → ¬ N ∣ 8*s*d`).
-/

@[expose] public section

namespace CubicGonalityGap45

/-! ### Harmonic Predicate and List-Chip Decomposition of Effective Divisors -/

/-- `h` is harmonic modulo `M` on `G` if `M ∣ (L h)(v)` at every vertex `v`. -/
def IsHarmonicMod {n : Nat} (G : SimpleGraph n) (M : Int) (h : Fin n → Int) : Prop :=
  ∀ v : Fin n, M ∣ laplacian G h v

/-- Sum of an `Int` list. -/
def listSumInt : List Int → Int
  | [] => 0
  | x :: xs => x + listSumInt xs

/-- Sum of `f` over a `List α`. -/
def listSumBy {α : Type} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + listSumBy f xs

/-- Count occurrences of `v` in a `List (Fin n)` as an `Int`. -/
def listCountInt {n : Nat} (v : Fin n) : List (Fin n) → Int
  | [] => 0
  | x :: xs => (if v = x then 1 else 0) + listCountInt v xs

theorem listCountInt_nonneg {n : Nat} (v : Fin n) (L : List (Fin n)) :
    0 ≤ listCountInt v L := by
  induction L with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
    simp only [listCountInt]
    split <;> omega

theorem sumFinInt_eq_zero_of_nonneg {n : Nat} {f : Fin n → Int}
    (hf : ∀ v, 0 ≤ f v) (hsum : sumFinInt n f = 0) :
    ∀ v : Fin n, f v = 0 := by
  intro v
  have h1 : 0 ≤ f v := hf v
  have hle : f v ≤ sumFinInt n f := sumFinInt_of_nonneg_ge hf v
  omega

theorem exists_pos_of_sumFinInt_pos {n : Nat} {f : Fin n → Int}
    (hf : ∀ v, 0 ≤ f v) (hpos : 0 < sumFinInt n f) :
    ∃ v : Fin n, 1 ≤ f v := by
  induction n with
  | zero => simp [sumFinInt] at hpos
  | succ k ih =>
    simp only [sumFinInt] at hpos
    have hge := hf ⟨k, Nat.lt_succ_self k⟩
    by_cases h1 : 1 ≤ f ⟨k, Nat.lt_succ_self k⟩
    · exact ⟨⟨k, Nat.lt_succ_self k⟩, h1⟩
    · have h0 : f ⟨k, Nat.lt_succ_self k⟩ = 0 := by omega
      rw [h0, Int.zero_add] at hpos
      obtain ⟨u, hu⟩ := ih (fun i => hf ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) hpos
      exact ⟨⟨u.val, Nat.lt_trans u.isLt (Nat.lt_succ_self k)⟩, hu⟩

theorem evalChar_of_listCount {n : Nat} (h : Fin n → Int) (D : Fin n → Int) (L : List (Fin n))
    (hL : ∀ v : Fin n, D v = listCountInt v L) :
    evalChar h D = listSumBy h L := by
  have hcongr : evalChar h D = sumFinInt n (fun v => listCountInt v L * h v) := by
    unfold evalChar
    apply sumFinInt_congr
    intro v; rw [hL v]
  rw [hcongr]
  clear hcongr hL D
  induction L with
  | nil =>
    simp only [listCountInt, listSumBy]
    have : sumFinInt n (fun v : Fin n => (0 : Int) * h v) = sumFinInt n (fun _ : Fin n => (0 : Int)) := by
      apply sumFinInt_congr; intro v; omega
    rw [this, sumFinInt_zero]
  | cons x xs ih =>
    simp only [listCountInt, listSumBy]
    have hsplit : sumFinInt n (fun v : Fin n => ((if v = x then (1 : Int) else 0) + listCountInt v xs) * h v) =
        sumFinInt n (fun v : Fin n => (if v = x then h x else 0) + listCountInt v xs * h v) := by
      apply sumFinInt_congr
      intro v
      by_cases hv : v = x
      · subst hv; rw [ite_eq_left rfl, ite_eq_left rfl, Int.add_mul, Int.one_mul]
      · rw [ite_eq_right hv, ite_eq_right hv, Int.zero_add, Int.zero_add]
    rw [hsplit, sumFinInt_add, sumFinInt_single, ih]

theorem effective_eq_listCount {n : Nat} :
    ∀ (d : Nat) (D : Fin n → Int), IsEffective D → divDeg D = (d : Int) →
      ∃ L : List (Fin n), L.length = d ∧ ∀ v : Fin n, D v = listCountInt v L := by
  intro d
  induction d with
  | zero =>
    intro D hEff hDeg
    refine ⟨[], rfl, fun v => ?_⟩
    exact sumFinInt_eq_zero_of_nonneg hEff hDeg v
  | succ d' ih =>
    intro D hEff hDeg
    obtain ⟨w, hw⟩ := exists_pos_of_sumFinInt_pos hEff (by unfold divDeg at hDeg; omega)
    let D' : Fin n → Int := fun v => D v - (if v = w then 1 else 0)
    have hEff' : IsEffective D' := fun v => by
      dsimp only [D']; by_cases h : v = w
      · subst h; rw [ite_eq_left rfl]; omega
      · rw [ite_eq_right h]; have := hEff v; omega
    have hDeg' : divDeg D' = (d' : Int) := by
      have : divDeg D' = divDeg D - 1 := by
        unfold divDeg
        have hrew : D' = fun v => D v + (if v = w then (-1 : Int) else 0) := by
          funext v; dsimp only [D']; split <;> omega
        rw [hrew, sumFinInt_add, sumFinInt_single]; omega
      omega
    obtain ⟨L', hlen', hL'⟩ := ih D' hEff' hDeg'
    refine ⟨w :: L', by simp [hlen'], fun v => ?_⟩
    have hv' := hL' v
    dsimp only [D'] at hv'
    simp only [listCountInt]
    omega

theorem effective_sub_chip {n : Nat} {D : Fin n → Int} {w : Fin n}
    (hEff : IsEffective D) (hw : 1 ≤ D w) :
    IsEffective (fun v => D v - chip w v) ∧ divDeg (fun v => D v - chip w v) = divDeg D - 1 := by
  refine ⟨fun v => ?_, ?_⟩
  · simp only [chip]; by_cases h : v = w
    · subst h; rw [ite_eq_left rfl]; omega
    · rw [ite_eq_right h]; have := hEff v; omega
  · unfold divDeg
    have hrew : (fun v => D v - chip w v) = (fun v => D v + (if v = w then (-1 : Int) else 0)) := by
      funext v; simp only [chip]; split <;> omega
    rw [hrew, sumFinInt_add, sumFinInt_single]; omega

theorem effective_deg3_at {n : Nat} {D : Fin n → Int} {w : Fin n}
    (hEff : IsEffective D) (hDeg : divDeg D = 3) (hw : 1 ≤ D w) :
    ∃ u1 u2 : Fin n, ∀ v : Fin n, D v = listCountInt v [w, u1, u2] := by
  obtain ⟨hEff', hDeg'⟩ := effective_sub_chip hEff hw
  obtain ⟨L, hlen, hL⟩ := effective_eq_listCount 2 _ hEff' (by omega)
  match L, hlen with
  | [u1, u2], _ =>
    refine ⟨u1, u2, fun v => ?_⟩
    have hv := hL v
    simp only [chip, listCountInt] at hv ⊢
    omega

theorem effective_deg4_at {n : Nat} {D : Fin n → Int} {w : Fin n}
    (hEff : IsEffective D) (hDeg : divDeg D = 4) (hw : 1 ≤ D w) :
    ∃ u1 u2 u3 : Fin n, ∀ v : Fin n, D v = listCountInt v [w, u1, u2, u3] := by
  obtain ⟨hEff', hDeg'⟩ := effective_sub_chip hEff hw
  obtain ⟨L, hlen, hL⟩ := effective_eq_listCount 3 _ hEff' (by omega)
  match L, hlen with
  | [u1, u2, u3], _ =>
    refine ⟨u1, u2, u3, fun v => ?_⟩
    have hv := hL v
    simp only [chip, listCountInt] at hv ⊢
    omega

theorem effective_deg4_chips {n : Nat} {D : Fin n → Int}
    (hEff : IsEffective D) (hDeg : divDeg D = 4) :
    ∃ u1 u2 u3 u4 : Fin n, ∀ v : Fin n, D v = listCountInt v [u1, u2, u3, u4] := by
  obtain ⟨L, hlen, hL⟩ := effective_eq_listCount 4 D hEff hDeg
  match L, hlen with
  | [u1, u2, u3, u4], _ => exact ⟨u1, u2, u3, u4, hL⟩

theorem multFree_deg4_chips {n : Nat} {D : Fin n → Int}
    (hMF : IsMultFree D) (hDeg : divDeg D = 4) :
    ∃ u1 u2 u3 u4 : Fin n,
      u1 ≠ u2 ∧ u1 ≠ u3 ∧ u1 ≠ u4 ∧ u2 ≠ u3 ∧ u2 ≠ u4 ∧ u3 ≠ u4 ∧
      ∀ v : Fin n, D v = listCountInt v [u1, u2, u3, u4] := by
  obtain ⟨u1, u2, u3, u4, hD⟩ := effective_deg4_chips hMF.isEffective hDeg
  have hle1 : ∀ v, D v ≤ 1 := fun v => by rcases hMF v with h0 | h1 <;> omega
  refine ⟨u1, u2, u3, u4, ?_, ?_, ?_, ?_, ?_, ?_, hD⟩
  · intro h; subst h; have hle := hle1 u1; rw [hD u1] at hle; simp only [listCountInt, ↓reduceIte] at hle; split at hle <;> split at hle <;> omega
  · intro h; subst h; have hle := hle1 u1; rw [hD u1] at hle; simp only [listCountInt, ↓reduceIte] at hle; split at hle <;> split at hle <;> omega
  · intro h; subst h; have hle := hle1 u1; rw [hD u1] at hle; simp only [listCountInt, ↓reduceIte] at hle; split at hle <;> split at hle <;> omega
  · intro h; subst h; have hle := hle1 u2; rw [hD u2] at hle; simp only [listCountInt, ↓reduceIte] at hle; split at hle <;> split at hle <;> omega
  · intro h; subst h; have hle := hle1 u2; rw [hD u2] at hle; simp only [listCountInt, ↓reduceIte] at hle; split at hle <;> split at hle <;> omega
  · intro h; subst h; have hle := hle1 u3; rw [hD u3] at hle; simp only [listCountInt, ↓reduceIte] at hle; split at hle <;> split at hle <;> omega

/-- If `D` has effective degree `d ≤ 3` and positive rank, there is an effective degree-3
divisor with positive rank (simply add `3 - d` chips at vertex `0`). -/
theorem posRank_deg_le3_to_eq3 {n : Nat} (hn : 0 < n) (G : SimpleGraph n) (D : Fin n → Int)
    (hEff : IsEffective D) (hPos : HasPosRank G D) (hLe : divDeg D ≤ 3) :
    ∃ E : Fin n → Int, IsEffective E ∧ divDeg E = 3 ∧ HasPosRank G E := by
  have hge0 : 0 ≤ divDeg D := sumFinInt_nonneg hEff
  let r : Int := 3 - divDeg D
  let E : Fin n → Int := fun v => D v + (if v = ⟨0, hn⟩ then r else 0)
  have hAddEff : IsEffective (fun v => if v = ⟨0, hn⟩ then r else 0) := fun v => by
    dsimp only; split <;> omega
  refine ⟨E, fun v => by have := hEff v; have := hAddEff v; dsimp only [E]; omega, ?_, hPos.add_effective hAddEff⟩
  unfold divDeg
  change sumFinInt n (fun v => D v + (if v = ⟨0, hn⟩ then r else 0)) = 3
  rw [sumFinInt_add, sumFinInt_single]
  dsimp only [r, divDeg]
  omega

/-! ### Universal Window Contradiction Lemmas -/

theorem int_eq_zero_of_dvd_of_bounds {N a : Int} (hN : 0 < N)
    (hdvd : N ∣ a) (hlo : -N < a) (hhi : a < N) : a = 0 := by
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by
    by_cases hp : 1 ≤ q
    · have : N * 1 ≤ N * q := Int.mul_le_mul_of_nonneg_left hp (by omega)
      omega
    · by_cases hm : q ≤ -1
      · have : N * q ≤ N * (-1) := Int.mul_le_mul_of_nonneg_left hm (by omega)
        omega
      · omega
  rw [hq, hq0]; omega

/-- 2-step window contradiction: if `u0, u1 ∈ [lo, hi]` with `hi - lo < 8*s` and
`8*s + (hi - lo) < N`, and `N ∣ (8*s + u1 - u0)`, then `False`. -/
theorem two_step_window_absurd {s N lo hi u0 u1 : Int}
    (_hs : 0 < s) (hN : 0 < N)
    (h0 : lo ≤ u0 ∧ u0 ≤ hi) (h1 : lo ≤ u1 ∧ u1 ≤ hi)
    (hw1 : hi - lo < 8 * s) (hw2 : 8 * s + (hi - lo) < N)
    (hd : N ∣ (8 * s + u1 - u0)) : False := by
  have hz := int_eq_zero_of_dvd_of_bounds hN hd (by omega) (by omega)
  omega

/-- 3-step window contradiction: if `u0, u1, u2 ∈ [lo, hi]` with `hi - lo < 16*s` and
`8*s + (hi - lo) < N`, and `N ∣ (8*s + u1 - u0)` and `N ∣ (8*s + u2 - u1)`, then `False`. -/
theorem three_step_window_absurd {s N lo hi u0 u1 u2 : Int}
    (_hs : 0 < s) (hN : 0 < N)
    (h0 : lo ≤ u0 ∧ u0 ≤ hi) (h1 : lo ≤ u1 ∧ u1 ≤ hi) (h2 : lo ≤ u2 ∧ u2 ≤ hi)
    (hw1 : hi - lo < 16 * s) (hw2 : 8 * s + (hi - lo) < N)
    (hd1 : N ∣ (8 * s + u1 - u0)) (hd2 : N ∣ (8 * s + u2 - u1)) : False := by
  have hz1 := int_eq_zero_of_dvd_of_bounds hN hd1 (by omega) (by omega)
  have hz2 := int_eq_zero_of_dvd_of_bounds hN hd2 (by omega) (by omega)
  omega

/-! ### Generic Chain Coordinates and Local Characters `J_j` (mod 4) and `K_i` (mod 8) -/

/-- Chain coordinate `C(v)`: `0` on core, `4*i + 2` on `a_i`, `4*i + 3` on `x_i, y_i`, `4*i + 4` on `b_i`. -/
def chainC (C : ChainCore) (v : Nat) : Int :=
  if v < C.base then 0
  else
    let i := (v - C.base) / 4
    let r := (v - C.base) % 4
    if r = 0 then (4 * i + 2 : Int)
    else if r = 3 then (4 * i + 4 : Int)
    else (4 * i + 3 : Int)

theorem chainC_core (C : ChainCore) {v : Nat} (hv : v < C.base) : chainC C v = 0 := by
  simp [chainC, hv]

theorem chainC_a (C : ChainCore) (i : Nat) : chainC C (C.base + 4 * i) = 4 * (i : Int) + 2 := by
  simp only [chainC, show ¬ (C.base + 4 * i < C.base) by omega, ↓reduceIte]
  have h1 : (C.base + 4 * i - C.base) / 4 = i := by omega
  have h2 : (C.base + 4 * i - C.base) % 4 = 0 := by omega
  rw [h1, h2]; simp

theorem chainC_x (C : ChainCore) (i : Nat) : chainC C (C.base + 4 * i + 1) = 4 * (i : Int) + 3 := by
  simp only [chainC, show ¬ (C.base + 4 * i + 1 < C.base) by omega, ↓reduceIte]
  have h1 : (C.base + 4 * i + 1 - C.base) / 4 = i := by omega
  have h2 : (C.base + 4 * i + 1 - C.base) % 4 = 1 := by omega
  rw [h1, h2]; simp

theorem chainC_y (C : ChainCore) (i : Nat) : chainC C (C.base + 4 * i + 2) = 4 * (i : Int) + 3 := by
  simp only [chainC, show ¬ (C.base + 4 * i + 2 < C.base) by omega, ↓reduceIte]
  have h1 : (C.base + 4 * i + 2 - C.base) / 4 = i := by omega
  have h2 : (C.base + 4 * i + 2 - C.base) % 4 = 2 := by omega
  rw [h1, h2]; simp

theorem chainC_b (C : ChainCore) (i : Nat) : chainC C (C.base + 4 * i + 3) = 4 * (i : Int) + 4 := by
  simp only [chainC, show ¬ (C.base + 4 * i + 3 < C.base) by omega, ↓reduceIte]
  have h1 : (C.base + 4 * i + 3 - C.base) / 4 = i := by omega
  have h2 : (C.base + 4 * i + 3 - C.base) % 4 = 3 := by omega
  rw [h1, h2]; simp

theorem chainC_bounds (C : ChainCore) {k n : Nat} (hn : n = C.base + 4 * k) (v : Fin n) :
    0 ≤ chainC C v.val ∧ chainC C v.val ≤ 4 * (k : Int) := by
  unfold chainC
  split
  · omega
  · dsimp only
    have hlt : (v.val - C.base) / 4 < k := by omega
    split <;> (try split) <;> omega

/-- Value-level local diamond character `J_j` (mod 4). -/
def charJVal (C : ChainCore) (j u : Nat) : Int :=
  if u = C.base + 4 * j + 1 then 1
  else if u = C.base + 4 * j + 2 then -1
  else 0

/-- Local diamond character `J_j` (mod 4): `+1` at `x_j`, `-1` at `y_j`, `0` elsewhere. -/
def charJ (C : ChainCore) (j : Nat) {n : Nat} (v : Fin n) : Int :=
  charJVal C j v.val

theorem charJ_harmonic (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (j : Nat) (_hj : j < k' + 1) :
    IsHarmonicMod (chainGraph C (k' + 1) n) 4 (charJ C j) := by
  have hp := C.hp; have hq := C.hq
  intro v
  by_cases hv : v.val < C.base
  · have hzero : ∀ u : Fin n, u.val < C.base → charJ C j u = 0 := fun u hu => by
      simp only [charJ, charJVal, show u.val ≠ C.base + 4 * j + 1 by omega,
                 show u.val ≠ C.base + 4 * j + 2 by omega, ↓reduceIte]
    have hlap0 : laplacian (chainGraph C (k' + 1) n) (charJ C j) v = 0 := by
      simp only [laplacian]
      apply Eq.trans (sumFinInt_congr (fun u => ?_)) (sumFinInt_zero n)
      by_cases hu : u.val < C.base
      · rw [hzero v hv, hzero u hu]; split <;> omega
      · have hne : (chainGraph C (k' + 1) n).adj v u = true → charJ C j u = 0 := by
          intro hadj
          rw [chainGraph_adj_core C k' n v u hv] at hadj
          rcases hadj with ⟨_, hc1 | hc2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · exfalso; have := (C.coreBounded _ _ hc1).2; omega
          · exfalso; have := (C.coreBounded _ _ hc2).1; omega
          · simp only [charJ, charJVal, show u.val ≠ C.base + 4 * j + 1 by omega,
                       show u.val ≠ C.base + 4 * j + 2 by omega, ↓reduceIte]
          · simp only [charJ, charJVal, show u.val ≠ C.base + 4 * j + 1 by omega,
                       show u.val ≠ C.base + 4 * j + 2 by omega, ↓reduceIte]
        by_cases hadj : (chainGraph C (k' + 1) n).adj v u = true
        · rw [ite_eq_left hadj, hzero v hv, hne hadj]; omega
        · rw [ite_eq_right hadj]
    rw [hlap0]; exact ⟨0, by omega⟩
  · have hge : C.base ≤ v.val := by omega
    have hi : (v.val - C.base) / 4 < k' + 1 := by omega
    have hlap := laplacian_chain_vertex C k' n hn (charJ C j) v hge hi
    have h4 : (v.val - C.base) % 4 = 0 ∨ (v.val - C.base) % 4 = 1 ∨
              (v.val - C.base) % 4 = 2 ∨ (v.val - C.base) % 4 = 3 := by omega
    generalize hdeq : (v.val - C.base) / 4 = d at hi hlap
    have hJa : ∀ m (hm : m ≤ k' + 1), charJ C j (chA C k' n hn m hm) = 0 := by
      intro m hm; simp only [charJ]; rw [chA_val]; simp only [charJVal]
      by_cases hlt : m < k' + 1
      · rw [ite_eq_left hlt, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hJx : ∀ m (hm : m < k' + 1), charJ C j (chX C k' n hn m hm) = if m = j then 1 else 0 := by
      intro m hm; simp only [charJ]; rw [chX_val]; simp only [charJVal]
      rw [ite_eq_right (by omega : C.base + 4 * m + 1 ≠ C.base + 4 * j + 2)]
      by_cases hmj : m = j
      · subst hmj; simp
      · rw [ite_eq_right (by omega), ite_eq_right hmj]
    have hJy : ∀ m (hm : m < k' + 1), charJ C j (chY C k' n hn m hm) = if m = j then -1 else 0 := by
      intro m hm; simp only [charJ]; rw [chY_val]; simp only [charJVal]
      rw [ite_eq_right (by omega : C.base + 4 * m + 2 ≠ C.base + 4 * j + 1)]
      by_cases hmj : m = j
      · subst hmj; simp
      · rw [ite_eq_right (by omega), ite_eq_right hmj]
    have hJb : ∀ m (hm : m ≤ k' + 1), charJ C j (chB C k' n hn m hm) = 0 := by
      intro m hm; simp only [charJ]; rw [chB_val]; simp only [charJVal]
      by_cases h0 : m = 0
      · rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega)]
    rcases h4 with hr | hr | hr | hr
    · have hveq : v = chA C k' n hn d (Nat.le_of_lt hi) := Fin.ext (by rw [chA_val, ite_eq_left hi]; omega)
      rw [hlap.1 hr, hveq, hJa, hJb, hJx, hJy]
      by_cases hdj : d = j <;> simp [hdj]
    · have hveq : v = chX C k' n hn d hi := Fin.ext (by rw [chX_val]; omega)
      rw [hlap.2.1 hr, hveq, hJx, hJa, hJy, hJb]
      by_cases hdj : d = j <;> simp [hdj]
    · have hveq : v = chY C k' n hn d hi := Fin.ext (by rw [chY_val]; omega)
      rw [hlap.2.2.1 hr, hveq, hJy, hJa, hJx, hJb]
      by_cases hdj : d = j <;> simp [hdj]
    · have hveq : v = chB C k' n hn (d + 1) hi := Fin.ext (by rw [chB_val]; simp; omega)
      rw [hlap.2.2.2 hr, hveq, hJb, hJx, hJy, hJa]
      by_cases hdj : d = j <;> simp [hdj]

/-- Value-level local connector character `K_i` (mod 8). -/
def charKVal (C : ChainCore) (i u : Nat) : Int :=
  charJVal C i u + charJVal C (i + 1) u +
  (if u = C.base + 4 * i + 3 then 4 else 0) +
  (if u = C.base + 4 * (i + 1) then 4 else 0)

/-- Local connector character `K_i` (mod 8) for `0 ≤ i < k - 1`:
`+1` on `x_i, x_{i+1}`, `-1` on `y_i, y_{i+1}`, `+4` on `b_i, a_{i+1}`, `0` elsewhere. -/
def charK (C : ChainCore) (i : Nat) {n : Nat} (v : Fin n) : Int :=
  charKVal C i v.val

theorem charK_harmonic (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (i : Nat) (_hi : i + 1 < k' + 1) :
    IsHarmonicMod (chainGraph C (k' + 1) n) 8 (charK C i) := by
  have hp := C.hp; have hq := C.hq
  intro v
  by_cases hv : v.val < C.base
  · have hzero : ∀ u : Fin n, u.val < C.base → charK C i u = 0 := fun u hu => by
      simp only [charK, charKVal, charJVal]
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
    have hlap0 : laplacian (chainGraph C (k' + 1) n) (charK C i) v = 0 := by
      simp only [laplacian]
      apply Eq.trans (sumFinInt_congr (fun u => ?_)) (sumFinInt_zero n)
      by_cases hu : u.val < C.base
      · rw [hzero v hv, hzero u hu]; split <;> omega
      · by_cases hadj : (chainGraph C (k' + 1) n).adj v u = true
        · rw [ite_eq_left hadj, hzero v hv]
          rw [chainGraph_adj_core C k' n v u hv] at hadj
          have huK : charK C i u = 0 := by
            rcases hadj with ⟨_, hc1 | hc2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
            · exfalso; have := (C.coreBounded _ _ hc1).2; omega
            · exfalso; have := (C.coreBounded _ _ hc2).1; omega
            · simp only [charK, charKVal, charJVal]
              rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)]
              omega
            · simp only [charK, charKVal, charJVal]
              rw [ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega),
                  ite_eq_right (by omega), ite_eq_right (by omega)]
              omega
          rw [huK]; omega
        · rw [ite_eq_right hadj]
    rw [hlap0]; exact ⟨0, by omega⟩
  · have hge : C.base ≤ v.val := by omega
    have hdlt : (v.val - C.base) / 4 < k' + 1 := by omega
    have hlap := laplacian_chain_vertex C k' n hn (charK C i) v hge hdlt
    have h4 : (v.val - C.base) % 4 = 0 ∨ (v.val - C.base) % 4 = 1 ∨
              (v.val - C.base) % 4 = 2 ∨ (v.val - C.base) % 4 = 3 := by omega
    generalize hdeq : (v.val - C.base) / 4 = d at hdlt hlap
    have hKa : ∀ m (hm : m ≤ k' + 1), charK C i (chA C k' n hn m hm) = if m = i + 1 then 4 else 0 := by
      intro m hm
      simp only [charK]; rw [chA_val]; simp only [charKVal, charJVal]
      by_cases hlt : m < k' + 1
      · rw [ite_eq_left hlt]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega)]
        by_cases hm' : m = i + 1
        · subst hm'; simp
        · rw [ite_eq_right (by omega), ite_eq_right hm']; omega
      · rw [ite_eq_right hlt]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [ite_eq_right (by omega : m ≠ i + 1)]; omega
    have hKx : ∀ m (hm : m < k' + 1), charK C i (chX C k' n hn m hm) = if m = i ∨ m = i + 1 then 1 else 0 := by
      intro m hm
      simp only [charK]; rw [chX_val]; simp only [charKVal, charJVal]
      rw [ite_eq_right (by omega : C.base + 4 * m + 1 ≠ C.base + 4 * i + 2),
          ite_eq_right (by omega : C.base + 4 * m + 1 ≠ C.base + 4 * (i + 1) + 2),
          ite_eq_right (by omega : C.base + 4 * m + 1 ≠ C.base + 4 * i + 3),
          ite_eq_right (by omega : C.base + 4 * m + 1 ≠ C.base + 4 * (i + 1))]
      by_cases h1 : m = i
      · subst h1; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (Or.inl rfl)]; omega
      · by_cases h2 : m = i + 1
        · subst h2; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (Or.inr rfl)]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hKy : ∀ m (hm : m < k' + 1), charK C i (chY C k' n hn m hm) = if m = i ∨ m = i + 1 then -1 else 0 := by
      intro m hm
      simp only [charK]; rw [chY_val]; simp only [charKVal, charJVal]
      rw [ite_eq_right (by omega : C.base + 4 * m + 2 ≠ C.base + 4 * i + 1),
          ite_eq_right (by omega : C.base + 4 * m + 2 ≠ C.base + 4 * (i + 1) + 1),
          ite_eq_right (by omega : C.base + 4 * m + 2 ≠ C.base + 4 * i + 3),
          ite_eq_right (by omega : C.base + 4 * m + 2 ≠ C.base + 4 * (i + 1))]
      by_cases h1 : m = i
      · subst h1; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (Or.inl rfl)]; omega
      · by_cases h2 : m = i + 1
        · subst h2; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (Or.inr rfl)]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    have hKb : ∀ m (hm : m ≤ k' + 1), charK C i (chB C k' n hn m hm) = if m = i + 1 then 4 else 0 := by
      intro m hm
      simp only [charK]; rw [chB_val]; simp only [charKVal, charJVal]
      by_cases h0 : m = 0
      · rw [ite_eq_left h0]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega : m ≠ i + 1)]; omega
      · rw [ite_eq_right h0]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega : C.base + 4 * (m - 1) + 3 ≠ C.base + 4 * (i + 1))]
        by_cases hm' : m = i + 1
        · subst hm'; simp only [Nat.add_sub_cancel, ↓reduceIte]; omega
        · rw [ite_eq_right (by omega : C.base + 4 * (m - 1) + 3 ≠ C.base + 4 * i + 3),
              ite_eq_right hm']; omega
    rcases h4 with hr | hr | hr | hr
    · have hveq : v = chA C k' n hn d (Nat.le_of_lt hdlt) := Fin.ext (by rw [chA_val, ite_eq_left hdlt]; omega)
      rw [hlap.1 hr, hveq, hKa, hKb, hKx, hKy]
      by_cases h1 : d = i
      · subst h1; simp
      · by_cases h2 : d = i + 1
        · subst h2; simp
        · simp [h1, h2]
    · have hveq : v = chX C k' n hn d hdlt := Fin.ext (by rw [chX_val]; omega)
      rw [hlap.2.1 hr, hveq, hKx, hKa, hKy, hKb]
      by_cases h1 : d = i
      · subst h1; simp
      · by_cases h2 : d = i + 1
        · subst h2; simp
        · simp [h1, h2]
    · have hveq : v = chY C k' n hn d hdlt := Fin.ext (by rw [chY_val]; omega)
      rw [hlap.2.2.1 hr, hveq, hKy, hKa, hKx, hKb]
      by_cases h1 : d = i
      · subst h1; simp
      · by_cases h2 : d = i + 1
        · subst h2; simp
        · simp [h1, h2]
    · have hveq : v = chB C k' n hn (d + 1) hdlt := Fin.ext (by rw [chB_val]; simp; omega)
      rw [hlap.2.2.2 hr, hveq, hKb, hKx, hKy, hKa]
      by_cases h1 : d = i
      · subst h1; simp
      · by_cases h2 : d = i + 1
        · subst h2; simp
        · simp [h1, h2]

/-! ### Abstract Circulation Potential Specification (`ChainCharSpec`) -/

/-- Specification of a core circulation potential `Hv` inducing harmonic characters
`charG` (mod `N = 4*s*k + c0`) and `charG1` (mod `8*N`) on `chainGraph core (k'+1) n`. -/
structure ChainCharSpec where
  core : ChainCore
  vstar : Fin core.base
  s : Int
  c0 : Int
  hs : 0 < s
  hc0_lo : 2 * s < c0
  hc0_hi : c0 < 6 * s
  hc0_ndvd : ¬ (4 * s ∣ c0)
  Hv : Fin core.base → Int
  hHv_p : Hv ⟨core.p, core.hp⟩ = 0
  hHv_q : Hv ⟨core.q, core.hq⟩ = 2 * s - c0
  hHv_range : ∀ u : Fin core.base, -c0 < Hv u ∧ Hv u ≤ 0
  hm_inj : ∀ m1 m2 : Int, -3 ≤ m1 → m1 ≤ 3 → -3 ≤ m2 → m2 ≤ 3 →
    (c0 * m1) % s = (c0 * m2) % s → m1 = m2
  /-- Core port `p` and `q` are non-adjacent in the core. -/
  hpq_nonadj : core.coreRaw core.p core.q = false ∧ core.coreRaw core.q core.p = false
  /-- Port `p` has degree `3` in `chainGraph core (k' + 1) n`. -/
  hDegP : ∀ (k' n : Nat) (hn : n = core.base + 4 * (k' + 1)),
    deg (chainGraph core (k' + 1) n) ⟨core.p, by have := core.hp; omega⟩ = 3
  /-- Exact core Laplacian identity for `charG`: `+N` at core neighbors of `p`, `-2N` at `p`, `0` elsewhere. -/
  hCoreLap : ∀ (k' n : Nat) (hn : n = core.base + 4 * (k' + 1)) (v : Fin n),
    v.val < core.base →
    let N := 4 * s * (k' + 1 : Int) + c0
    let gFn : Fin n → Int := fun u =>
      if h : u.val < core.base then
        if u.val = core.p then 0 else N + Hv ⟨u.val, h⟩
      else s * chainC core u.val
    laplacian (chainGraph core (k' + 1) n) gFn v =
      if v.val = core.p then -2 * N
      else if (chainGraph core (k' + 1) n).adj v ⟨core.p, by have := core.hp; omega⟩ = true then N
      else 0

/-- Effective coordinate sum `C(E)` for a divisor `E`. -/
def divC (C : ChainCore) {n : Nat} (E : Fin n → Int) : Int :=
  evalChar (fun v => chainC C v.val) E

namespace ChainCharSpec

/-- Modulus `N(k) = 4 * s * (k' + 1) + c0`. -/
def specN (S : ChainCharSpec) (k' : Nat) : Int :=
  4 * S.s * (k' + 1 : Int) + S.c0

theorem specN_pos (S : ChainCharSpec) (k' : Nat) : 0 < S.specN k' := by
  have hs := S.hs; have hc0 := S.hc0_lo
  have h1 : 0 ≤ 4 * S.s * (k' + 1 : Int) := Int.mul_nonneg (by omega) (by omega)
  unfold specN; omega

/-- Core potential `Hv` extended by `0` on chain vertices (on `Nat`). -/
def specHvVal (S : ChainCharSpec) (u : Nat) : Int :=
  if h : u < S.core.base then S.Hv ⟨u, h⟩ else 0

/-- Core potential `Hv` extended by `0` on chain vertices. -/
def specHvExt (S : ChainCharSpec) {n : Nat} (v : Fin n) : Int :=
  S.specHvVal v.val

/-- Exact integer representative of `g` on `Nat`. -/
def specGVal (S : ChainCharSpec) (k' u : Nat) : Int :=
  if h : u < S.core.base then
    if u = S.core.p then 0 else S.specN k' + S.Hv ⟨u, h⟩
  else S.s * chainC S.core u

/-- Exact integer representative of the circulation character `g` (mod `N`):
`0` at `p`, `N + Hv(v)` on other core vertices, `s * chainC(v)` on chain vertices. -/
def specG (S : ChainCharSpec) (k' n : Nat) (v : Fin n) : Int :=
  S.specGVal k' v.val

/-- Congruence `specG v ≡ s * chainC v + specHvExt v (mod N)` for every vertex `v`. -/
theorem specG_mod_coord (S : ChainCharSpec) (k' n : Nat) (v : Fin n) :
    S.specN k' ∣ (S.specG k' n v - (S.s * chainC S.core v.val + S.specHvExt v)) := by
  simp only [specG, specGVal, specHvExt, specHvVal]
  by_cases hv : v.val < S.core.base
  · rw [dite_eq_left hv, dite_eq_left hv, chainC_core S.core hv]
    by_cases hvp : v.val = S.core.p
    · rw [ite_eq_left hvp]
      have hpeq : (⟨v.val, hv⟩ : Fin S.core.base) = ⟨S.core.p, S.core.hp⟩ := Fin.ext hvp
      rw [hpeq, S.hHv_p]; exact ⟨0, by omega⟩
    · rw [ite_eq_right hvp]; exact ⟨1, by omega⟩
  · rw [dite_eq_right hv, dite_eq_right hv]; exact ⟨0, by omega⟩

private theorem mul_lin3_zero (s a b c d : Int) (h : 3 * a - b - c - d = 0) :
    3 * (s * a) - s * b - s * c - s * d = 0 := by
  have h1 : 3 * (s * a) = s * (3 * a) := by rw [Int.mul_left_comm]
  rw [h1, ← Int.mul_sub, ← Int.mul_sub, ← Int.mul_sub, h, Int.mul_zero]

/-- On every chain vertex (`v.val ≥ base`), `(L specG)(v) = 0` identically. -/
theorem specG_laplacian_chain_zero (S : ChainCharSpec) (k' n : Nat)
    (hn : n = S.core.base + 4 * (k' + 1)) (v : Fin n) (hge : S.core.base ≤ v.val) :
    laplacian (chainGraph S.core (k' + 1) n) (S.specG k' n) v = 0 := by
  have hp := S.core.hp; have hq := S.core.hq; have hpq := S.core.hpq
  have hi : (v.val - S.core.base) / 4 < k' + 1 := by omega
  have hlap := laplacian_chain_vertex S.core k' n hn (S.specG k' n) v hge hi
  have h4 : (v.val - S.core.base) % 4 = 0 ∨ (v.val - S.core.base) % 4 = 1 ∨
            (v.val - S.core.base) % 4 = 2 ∨ (v.val - S.core.base) % 4 = 3 := by omega
  generalize hdeq : (v.val - S.core.base) / 4 = d at hi hlap
  have hGa : ∀ m (hm : m ≤ k' + 1), S.specG k' n (chA S.core k' n hn m hm) =
      if m < k' + 1 then S.s * (4 * (m : Int) + 2) else S.specN k' + (2 * S.s - S.c0) := by
    intro m hm
    simp only [specG]; rw [chA_val]; simp only [specGVal]
    by_cases hlt : m < k' + 1
    · rw [ite_eq_left hlt, dite_eq_right (by omega), chainC_a, ite_eq_left hlt]
    · rw [ite_eq_right hlt, dite_eq_left hq, ite_eq_right hpq.symm, S.hHv_q, ite_eq_right hlt]
  have hGx : ∀ m (hm : m < k' + 1), S.specG k' n (chX S.core k' n hn m hm) = S.s * (4 * (m : Int) + 3) := by
    intro m hm; simp only [specG]; rw [chX_val]; simp only [specGVal]; rw [dite_eq_right (by omega), chainC_x]
  have hGy : ∀ m (hm : m < k' + 1), S.specG k' n (chY S.core k' n hn m hm) = S.s * (4 * (m : Int) + 3) := by
    intro m hm; simp only [specG]; rw [chY_val]; simp only [specGVal]; rw [dite_eq_right (by omega), chainC_y]
  have hGb : ∀ m (hm : m ≤ k' + 1), S.specG k' n (chB S.core k' n hn m hm) =
      if m = 0 then 0 else S.s * (4 * ((m - 1 : Nat) : Int) + 4) := by
    intro m hm
    simp only [specG]; rw [chB_val]; simp only [specGVal]
    by_cases h0 : m = 0
    · rw [ite_eq_left h0, dite_eq_left hp, ite_eq_left rfl, ite_eq_left h0]
    · rw [ite_eq_right h0, dite_eq_right (by omega), chainC_b, ite_eq_right h0]
  rcases h4 with hr | hr | hr | hr
  · have hveq : v = chA S.core k' n hn d (Nat.le_of_lt hi) := Fin.ext (by rw [chA_val, ite_eq_left hi]; omega)
    rw [hlap.1 hr, hveq, hGa, hGb, hGx, hGy, ite_eq_left hi]
    by_cases h0 : d = 0
    · subst h0; rw [ite_eq_left rfl]; simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add]
      have hsub : 3 * (S.s * 2) - 0 - S.s * 3 - S.s * 3 = 3 * (S.s * 2) - S.s * 0 - S.s * 3 - S.s * 3 := by
        rw [Int.mul_zero]
      rw [hsub]; exact mul_lin3_zero S.s 2 0 3 3 (by omega)
    · rw [ite_eq_right h0]
      have hsub : ((d - 1 : Nat) : Int) = (d : Int) - 1 := by omega
      rw [hsub]
      exact mul_lin3_zero S.s _ _ _ _ (by omega)
  · have hveq : v = chX S.core k' n hn d hi := Fin.ext (by rw [chX_val]; omega)
    rw [hlap.2.1 hr, hveq, hGx, hGa, hGy, hGb, ite_eq_left hi, ite_eq_right (Nat.succ_ne_zero d)]
    simp only [Nat.add_sub_cancel]
    exact mul_lin3_zero S.s _ _ _ _ (by omega)
  · have hveq : v = chY S.core k' n hn d hi := Fin.ext (by rw [chY_val]; omega)
    rw [hlap.2.2.1 hr, hveq, hGy, hGa, hGx, hGb, ite_eq_left hi, ite_eq_right (Nat.succ_ne_zero d)]
    simp only [Nat.add_sub_cancel]
    exact mul_lin3_zero S.s _ _ _ _ (by omega)
  · have hveq : v = chB S.core k' n hn (d + 1) hi := Fin.ext (by rw [chB_val]; simp; omega)
    rw [hlap.2.2.2 hr, hveq, hGb, hGx, hGy, hGa, ite_eq_right (Nat.succ_ne_zero d)]
    simp only [Nat.add_sub_cancel]
    by_cases hlt : d + 1 < k' + 1
    · rw [ite_eq_left hlt]
      have hcast : ((d + 1 : Nat) : Int) = (d : Int) + 1 := by omega
      rw [hcast]
      exact mul_lin3_zero S.s _ _ _ _ (by omega)
    · rw [ite_eq_right hlt]
      have hdk : (d : Int) = (k' : Int) := by omega
      have htail : S.specN k' + (2 * S.s - S.c0) = S.s * (4 * (d : Int) + 6) := by
        unfold specN
        rw [hdk]
        have h1 : 4 * S.s * ((k' : Int) + 1) = S.s * (4 * (k' : Int) + 4) := by
          rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_comm 4 S.s, Int.mul_assoc, Int.mul_left_comm S.s 4 (k' : Int)]
        have h2 : S.s * (4 * (k' : Int) + 6) = S.s * (4 * (k' : Int) + 4) + 2 * S.s := by
          have : (4 * (k' : Int) + 6) = (4 * (k' : Int) + 4) + 2 := by omega
          rw [this, Int.mul_add, Int.mul_comm S.s 2]
        omega
      rw [htail]
      exact mul_lin3_zero S.s _ _ _ _ (by omega)

/-- Generic harmonicity of `specG` mod `N = 4*s*k + c0` for EVERY `k' : Nat` (`k ≥ 1`). -/
theorem specG_harmonic (S : ChainCharSpec) (k' n : Nat) (hn : n = S.core.base + 4 * (k' + 1)) :
    IsHarmonicMod (chainGraph S.core (k' + 1) n) (S.specN k') (S.specG k' n) := by
  intro v
  by_cases hv : v.val < S.core.base
  · have hc := S.hCoreLap k' n hn v hv
    change laplacian (chainGraph S.core (k' + 1) n) (S.specG k' n) v =
      if v.val = S.core.p then -2 * S.specN k'
      else if (chainGraph S.core (k' + 1) n).adj v ⟨S.core.p, by have := S.core.hp; omega⟩ = true then S.specN k'
      else 0 at hc
    rw [hc]
    split
    · exact ⟨-2, by omega⟩
    · split
      · exact ⟨1, by omega⟩
      · exact ⟨0, by omega⟩
  · rw [S.specG_laplacian_chain_zero k' n hn v (by omega)]
    exact ⟨0, by omega⟩

/-- The parity-lift character `G1 = 4*g + N*j_0 + 4*N*[v ∈ {p, a_0, x_0}]` (mod `8*N`),
where `j_0(x_0) = 1`, `j_0(y_0) = 3` (works identically for every `ChainCharSpec` with `k' ≥ 1`). -/
def specG1 (S : ChainCharSpec) (k' n : Nat) (v : Fin n) : Int :=
  let N := S.specN k'
  4 * S.specG k' n v +
  N * (if v.val = S.core.base + 1 then 1 else if v.val = S.core.base + 2 then 3 else 0) +
  4 * N * (if v.val = S.core.p ∨ v.val = S.core.base ∨ v.val = S.core.base + 1 then 1 else 0)

/-- Generic harmonicity of `specG1` mod `8*N` for every `k' ≥ 1` (`k ≥ 2`). -/
theorem specG1_harmonic (S : ChainCharSpec) (k' n : Nat) (_hk' : 1 ≤ k')
    (hn : n = S.core.base + 4 * (k' + 1)) :
    IsHarmonicMod (chainGraph S.core (k' + 1) n) (8 * S.specN k') (S.specG1 k' n) := by
  have hp := S.core.hp; have hq := S.core.hq; have hpq := S.core.hpq
  let N := S.specN k'
  let j0Val : Nat → Int := fun u => if u = S.core.base + 1 then 1 else if u = S.core.base + 2 then 3 else 0
  let s0Val : Nat → Int := fun u => if u = S.core.p ∨ u = S.core.base ∨ u = S.core.base + 1 then 1 else 0
  let j0 : Fin n → Int := fun v => j0Val v.val
  let s0 : Fin n → Int := fun v => s0Val v.val
  have hG1eq : S.specG1 k' n = fun v => 4 * S.specG k' n v + N * j0 v + 4 * N * s0 v := rfl
  have hLapLin : ∀ v : Fin n,
      laplacian (chainGraph S.core (k' + 1) n) (S.specG1 k' n) v =
        4 * laplacian (chainGraph S.core (k' + 1) n) (S.specG k' n) v +
        N * laplacian (chainGraph S.core (k' + 1) n) j0 v +
        4 * N * laplacian (chainGraph S.core (k' + 1) n) s0 v := by
    intro v
    simp only [laplacian, hG1eq]
    have hpt : ∀ u : Fin n,
        (if (chainGraph S.core (k' + 1) n).adj v u = true then
          (4 * S.specG k' n v + N * j0 v + 4 * N * s0 v) - (4 * S.specG k' n u + N * j0 u + 4 * N * s0 u) else 0) =
        (4 * (if (chainGraph S.core (k' + 1) n).adj v u = true then S.specG k' n v - S.specG k' n u else 0) +
         N * (if (chainGraph S.core (k' + 1) n).adj v u = true then j0 v - j0 u else 0)) +
        4 * N * (if (chainGraph S.core (k' + 1) n).adj v u = true then s0 v - s0 u else 0) := by
      intro u
      by_cases hadj : (chainGraph S.core (k' + 1) n).adj v u = true
      · rw [ite_eq_left hadj, ite_eq_left hadj, ite_eq_left hadj, ite_eq_left hadj]
        rw [Int.mul_sub, Int.mul_sub, Int.mul_sub]
        omega
      · rw [ite_eq_right hadj, ite_eq_right hadj, ite_eq_right hadj, ite_eq_right hadj]
        simp only [Int.mul_zero, Int.add_zero]
    rw [sumFinInt_congr hpt, sumFinInt_add, sumFinInt_add, sumFinInt_mul_left, sumFinInt_mul_left, sumFinInt_mul_left]
  intro v
  rw [hLapLin v]
  by_cases hv : v.val < S.core.base
  · have hg := S.hCoreLap k' n hn v hv
    change laplacian (chainGraph S.core (k' + 1) n) (S.specG k' n) v =
      if v.val = S.core.p then -2 * N
      else if (chainGraph S.core (k' + 1) n).adj v ⟨S.core.p, by omega⟩ = true then N
      else 0 at hg
    have hj0v : laplacian (chainGraph S.core (k' + 1) n) j0 v = 0 := by
      simp only [laplacian]
      apply Eq.trans (sumFinInt_congr (fun u => ?_)) (sumFinInt_zero n)
      have hv0 : j0 v = 0 := by simp only [j0, j0Val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hadj : (chainGraph S.core (k' + 1) n).adj v u = true
      · rw [ite_eq_left hadj, hv0]
        rw [chainGraph_adj_core S.core k' n v u hv] at hadj
        have hu0 : j0 u = 0 := by
          rcases hadj with ⟨_, hc1 | hc2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
          · have := (S.core.coreBounded _ _ hc1).2; simp only [j0, j0Val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          · have := (S.core.coreBounded _ _ hc2).1; simp only [j0, j0Val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          · simp only [j0, j0Val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          · simp only [j0, j0Val]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [hu0]; omega
      · rw [ite_eq_right hadj]
    have hs0v : laplacian (chainGraph S.core (k' + 1) n) s0 v =
        if v.val = S.core.p then 2
        else if (chainGraph S.core (k' + 1) n).adj v ⟨S.core.p, by omega⟩ = true then -1
        else 0 := by
      by_cases hvp : v.val = S.core.p
      · rw [ite_eq_left hvp]
        have hveq : v = ⟨S.core.p, by omega⟩ := Fin.ext hvp
        rw [hveq]
        have hdeg : deg (chainGraph S.core (k' + 1) n) ⟨S.core.p, by omega⟩ = 3 := S.hDegP k' n hn
        have hdegInt : sumFinInt n (fun u => if (chainGraph S.core (k' + 1) n).adj ⟨S.core.p, by omega⟩ u = true then (1 : Int) else 0) = 3 := by
          have hnat := sumFinInt_of_nat (fun u => if (chainGraph S.core (k' + 1) n).adj ⟨S.core.p, by omega⟩ u = true then 1 else 0)
          have hrew : (fun u : Fin n => ((if (chainGraph S.core (k' + 1) n).adj ⟨S.core.p, by omega⟩ u = true then 1 else 0 : Nat) : Int)) =
              (fun u : Fin n => if (chainGraph S.core (k' + 1) n).adj ⟨S.core.p, by omega⟩ u = true then (1 : Int) else 0) := by
            funext u; split <;> rfl
          rw [hrew] at hnat
          simp only [deg] at hdeg
          omega
        let a0 : Fin n := ⟨S.core.base, by omega⟩
        have hsp : s0 ⟨S.core.p, by omega⟩ = 1 := by simp only [s0, s0Val, true_or, ↓reduceIte]
        have ha0Adj : (chainGraph S.core (k' + 1) n).adj ⟨S.core.p, by omega⟩ a0 = true := by
          rw [chainGraph_adj_core S.core k' n ⟨S.core.p, by omega⟩ a0 hp]
          exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        have hpt : ∀ u : Fin n,
            (if (chainGraph S.core (k' + 1) n).adj ⟨S.core.p, by omega⟩ u = true then s0 ⟨S.core.p, by omega⟩ - s0 u else 0) =
            (if (chainGraph S.core (k' + 1) n).adj ⟨S.core.p, by omega⟩ u = true then (1 : Int) else 0) -
            (if u = a0 then 1 else 0) := by
          intro u
          by_cases hua : u = a0
          · subst hua
            have hsa0 : s0 a0 = 1 := by simp only [s0, s0Val, a0, true_or, or_true, ↓reduceIte]
            simp only [ha0Adj, hsp, hsa0, ↓reduceIte]
          · rw [ite_eq_right hua]
            by_cases hadj : (chainGraph S.core (k' + 1) n).adj ⟨S.core.p, by omega⟩ u = true
            · have hneP : u.val ≠ S.core.p := by
                intro heq
                have huP : u = ⟨S.core.p, by omega⟩ := Fin.ext heq
                rw [huP, (chainGraph S.core (k' + 1) n).loopless] at hadj
                cases hadj
              have hneA0 : u.val ≠ S.core.base := fun h => hua (Fin.ext h)
              have hu0 : s0 u = 0 := by
                rw [chainGraph_adj_core S.core k' n ⟨S.core.p, by omega⟩ u hp] at hadj
                rcases hadj with ⟨_, hc1 | hc2⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
                · have := (S.core.coreBounded _ _ hc1).2; simp only [s0, s0Val]; rw [ite_eq_right (by omega)]
                · have := (S.core.coreBounded _ _ hc2).1; simp only [s0, s0Val]; rw [ite_eq_right (by omega)]
                · exact absurd h2 hneA0
                · exact absurd h1 hpq
              simp only [hadj, hsp, hu0, ↓reduceIte]
            · simp [hadj]
        simp only [laplacian]
        rw [sumFinInt_congr hpt, sumFinInt_sub, hdegInt, sumFinInt_single]
        omega
      · rw [ite_eq_right hvp]
        simp only [laplacian]
        have hv0 : s0 v = 0 := by simp only [s0, s0Val]; rw [ite_eq_right (by omega)]
        have hpt : ∀ u : Fin n,
            (if (chainGraph S.core (k' + 1) n).adj v u = true then s0 v - s0 u else 0) =
            if u = ⟨S.core.p, by omega⟩ then
              (if (chainGraph S.core (k' + 1) n).adj v ⟨S.core.p, by omega⟩ = true then -1 else 0)
            else 0 := by
          intro u
          by_cases hup : u = ⟨S.core.p, by omega⟩
          · subst hup
            rw [ite_eq_left rfl, hv0]
            have hsp : s0 ⟨S.core.p, by omega⟩ = 1 := by simp only [s0, s0Val, true_or, ↓reduceIte]
            rw [hsp]; split <;> omega
          · rw [ite_eq_right hup, hv0]
            by_cases hadj : (chainGraph S.core (k' + 1) n).adj v u = true
            · rw [ite_eq_left hadj]
              rw [chainGraph_adj_core S.core k' n v u hv] at hadj
              have hu0 : s0 u = 0 := by
                have hneP : u.val ≠ S.core.p := fun h => hup (Fin.ext h)
                rcases hadj with ⟨_, hc1 | hc2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩
                · have := (S.core.coreBounded _ _ hc1).2; simp only [s0, s0Val]; rw [ite_eq_right (by omega)]
                · have := (S.core.coreBounded _ _ hc2).1; simp only [s0, s0Val]; rw [ite_eq_right (by omega)]
                · exact absurd h1 hvp
                · simp only [s0, s0Val]; rw [ite_eq_right (by omega)]
              rw [hu0]; omega
            · rw [ite_eq_right hadj]
        rw [sumFinInt_congr hpt, sumFinInt_single]
    rw [hg, hj0v, hs0v]
    split
    · exact ⟨0, by omega⟩
    · split
      · exact ⟨0, by omega⟩
      · exact ⟨0, by omega⟩
  · have hge : S.core.base ≤ v.val := by omega
    have hi : (v.val - S.core.base) / 4 < k' + 1 := by omega
    have h4 : (v.val - S.core.base) % 4 = 0 ∨ (v.val - S.core.base) % 4 = 1 ∨
              (v.val - S.core.base) % 4 = 2 ∨ (v.val - S.core.base) % 4 = 3 := by omega
    rw [S.specG_laplacian_chain_zero k' n hn v hge]
    have hlj := laplacian_chain_vertex S.core k' n hn j0 v hge hi
    have hls := laplacian_chain_vertex S.core k' n hn s0 v hge hi
    generalize hdeq : (v.val - S.core.base) / 4 = d at hi hlj hls
    have hja : ∀ m (hm : m ≤ k' + 1), j0 (chA S.core k' n hn m hm) = 0 := by
      intro m hm; simp only [j0]; rw [chA_val]; simp only [j0Val]
      by_cases hlt : m < k' + 1
      · rw [ite_eq_left hlt, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right hlt, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hjx : ∀ m (hm : m < k' + 1), j0 (chX S.core k' n hn m hm) = if m = 0 then 1 else 0 := by
      intro m hm; simp only [j0]; rw [chX_val]; simp only [j0Val]
      rw [ite_eq_right (by omega : S.core.base + 4 * m + 1 ≠ S.core.base + 2)]
      by_cases h0 : m = 0
      · subst h0; simp
      · rw [ite_eq_right (by omega), ite_eq_right h0]
    have hjy : ∀ m (hm : m < k' + 1), j0 (chY S.core k' n hn m hm) = if m = 0 then 3 else 0 := by
      intro m hm; simp only [j0]; rw [chY_val]; simp only [j0Val]
      rw [ite_eq_right (by omega : S.core.base + 4 * m + 2 ≠ S.core.base + 1)]
      by_cases h0 : m = 0
      · subst h0; simp
      · rw [ite_eq_right (by omega), ite_eq_right h0]
    have hjb : ∀ m (hm : m ≤ k' + 1), j0 (chB S.core k' n hn m hm) = 0 := by
      intro m hm; simp only [j0]; rw [chB_val]; simp only [j0Val]
      by_cases h0 : m = 0
      · rw [ite_eq_left h0, ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right (by omega)]
    have hsa : ∀ m (hm : m ≤ k' + 1), s0 (chA S.core k' n hn m hm) = if m = 0 then 1 else 0 := by
      intro m hm; simp only [s0]; rw [chA_val]; simp only [s0Val]
      by_cases hlt : m < k' + 1
      · rw [ite_eq_left hlt]
        by_cases h0 : m = 0
        · subst h0; simp
        · rw [ite_eq_right (by omega), ite_eq_right h0]
      · rw [ite_eq_right hlt, ite_eq_right (by omega), ite_eq_right (by omega : m ≠ 0)]
    have hsx : ∀ m (hm : m < k' + 1), s0 (chX S.core k' n hn m hm) = if m = 0 then 1 else 0 := by
      intro m hm; simp only [s0]; rw [chX_val]; simp only [s0Val]
      by_cases h0 : m = 0
      · subst h0; simp
      · rw [ite_eq_right (by omega), ite_eq_right h0]
    have hsy : ∀ m (hm : m < k' + 1), s0 (chY S.core k' n hn m hm) = 0 := by
      intro m hm; simp only [s0]; rw [chY_val]; simp only [s0Val]; rw [ite_eq_right (by omega)]
    have hsb : ∀ m (hm : m ≤ k' + 1), s0 (chB S.core k' n hn m hm) = if m = 0 then 1 else 0 := by
      intro m hm; simp only [s0]; rw [chB_val]; simp only [s0Val]
      by_cases h0 : m = 0
      · rw [ite_eq_left h0, ite_eq_left (Or.inl rfl), ite_eq_left h0]
      · rw [ite_eq_right h0, ite_eq_right (by omega), ite_eq_right h0]
    rcases h4 with hr | hr | hr | hr
    · have hveq : v = chA S.core k' n hn d (Nat.le_of_lt hi) := Fin.ext (by rw [chA_val, ite_eq_left hi]; omega)
      rw [hlj.1 hr, hls.1 hr, hveq, hja, hjb, hjx, hjy, hsa, hsb, hsx, hsy]
      by_cases h0 : d = 0 <;> simp [h0]
      · exact ⟨0, by dsimp only [N]; omega⟩
    · have hveq : v = chX S.core k' n hn d hi := Fin.ext (by rw [chX_val]; omega)
      rw [hlj.2.1 hr, hls.2.1 hr, hveq, hjx, hja, hjy, hjb, hsx, hsa, hsy, hsb]
      by_cases h0 : d = 0 <;> simp [h0]
      · exact ⟨1, by omega⟩
    · have hveq : v = chY S.core k' n hn d hi := Fin.ext (by rw [chY_val]; omega)
      rw [hlj.2.2.1 hr, hls.2.2.1 hr, hveq, hjy, hja, hjx, hjb, hsy, hsa, hsx, hsb]
      by_cases h0 : d = 0 <;> simp [h0]
      · exact ⟨0, by dsimp only [N]; omega⟩
    · have hveq : v = chB S.core k' n hn (d + 1) hi := Fin.ext (by rw [chB_val]; simp; omega)
      rw [hlj.2.2.2 hr, hls.2.2.2 hr, hveq, hjb, hjx, hjy, hja, hsb, hsx, hsy, hsa]
      by_cases h0 : d = 0 <;> simp [h0]
      · exact ⟨-1, by dsimp only [N]; omega⟩

/-! ### Comparison Lemma (`|m| ≤ 3`) and Separation Lemma -/

def divHv (S : ChainCharSpec) {n : Nat} (E : Fin n → Int) : Int :=
  evalChar S.specHvExt E

theorem specG_eval_mod_coord (S : ChainCharSpec) (k' n : Nat) (E : Fin n → Int) :
    S.specN k' ∣ (evalChar (S.specG k' n) E - (S.s * divC S.core E + S.divHv E)) := by
  unfold divC divHv
  unfold evalChar
  have hrew : sumFinInt n (fun v => E v * S.specG k' n v) -
      (S.s * sumFinInt n (fun v => E v * chainC S.core v.val) + sumFinInt n (fun v => E v * S.specHvExt v)) =
      sumFinInt n (fun v => E v * (S.specG k' n v - (S.s * chainC S.core v.val + S.specHvExt v))) := by
    rw [← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_sub]
    apply sumFinInt_congr
    intro v
    rw [Int.mul_sub, Int.mul_add, Int.mul_left_comm (E v) S.s (chainC S.core v.val)]
  rw [hrew]
  exact sumFinInt_dvd (fun v => Int.dvd_mul_of_dvd_right (S.specG_mod_coord k' n v))

/-- Bounds on `s * C(E) + Hv(E)` for an effective divisor of degree `≤ 4`. -/
theorem coord_bounds_deg_le4 (S : ChainCharSpec) (k' n : Nat)
    (hn : n = S.core.base + 4 * (k' + 1)) {E : Fin n → Int}
    (hEff : IsEffective E) (hDeg : divDeg E ≤ 4) :
    -4 * S.c0 < S.s * divC S.core E + S.divHv E ∧
    S.s * divC S.core E + S.divHv E ≤ 16 * S.s * (k' + 1 : Int) := by
  have hs := S.hs; have hc0 := S.hc0_lo
  have hge0 : 0 ≤ divDeg E := sumFinInt_nonneg hEff
  obtain ⟨L, hlen, hL⟩ := effective_eq_listCount (divDeg E).toNat E hEff (by omega)
  have hC := evalChar_of_listCount (fun v : Fin n => chainC S.core v.val) E L hL
  have hH := evalChar_of_listCount S.specHvExt E L hL
  change divC S.core E = listSumBy (fun v : Fin n => chainC S.core v.val) L at hC
  change S.divHv E = listSumBy S.specHvExt L at hH
  have hLlen : L.length ≤ 4 := by omega
  let K : Int := 4 * S.s * (k' + 1 : Int)
  have hK_nonneg : 0 ≤ K := Int.mul_nonneg (by omega) (by omega)
  have hstep : ∀ M : List (Fin n),
      -(M.length : Int) * S.c0 ≤ S.s * listSumBy (fun v : Fin n => chainC S.core v.val) M + listSumBy S.specHvExt M ∧
      (M ≠ [] → -(M.length : Int) * S.c0 < S.s * listSumBy (fun v : Fin n => chainC S.core v.val) M + listSumBy S.specHvExt M) ∧
      S.s * listSumBy (fun v : Fin n => chainC S.core v.val) M + listSumBy S.specHvExt M ≤ (M.length : Int) * K := by
    intro M
    induction M with
    | nil =>
      simp only [List.length_nil, listSumBy, Int.natCast_zero, Int.mul_zero, Int.add_zero, Int.neg_zero, Int.zero_mul]
      exact ⟨Int.le_refl 0, fun h => absurd rfl h, Int.le_refl 0⟩
    | cons x xs ih =>
      simp only [List.length_cons, listSumBy]
      have hcb := chainC_bounds S.core hn x
      have hhv : -S.c0 < S.specHvExt x ∧ S.specHvExt x ≤ 0 := by
        simp only [specHvExt, specHvVal]
        by_cases hx : x.val < S.core.base
        · rw [dite_eq_left hx]; exact S.hHv_range ⟨x.val, hx⟩
        · rw [dite_eq_right hx]; omega
      have hsc_lo : 0 ≤ S.s * chainC S.core x.val := Int.mul_nonneg (by omega) hcb.1
      have hsc_hi : S.s * chainC S.core x.val ≤ K := by
        have h1 := Int.mul_le_mul_of_nonneg_left hcb.2 (by omega : 0 ≤ S.s)
        have h2 : S.s * (4 * ((k' + 1 : Nat) : Int)) = K := by
          dsimp only [K]
          have hcast : ((k' + 1 : Nat) : Int) = (k' : Int) + 1 := by omega
          rw [hcast, ← Int.mul_assoc, Int.mul_comm S.s 4]
        omega
      have ih1 := ih.1; have ih3 := ih.2.2
      have hcast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
      have hmul_c0 : -((xs.length : Int) + 1) * S.c0 = -(xs.length : Int) * S.c0 + (-S.c0) := by
        have h1 : -((xs.length : Int) + 1) = -(xs.length : Int) + (-1) := by omega
        rw [h1, Int.add_mul]; omega
      have hmul_K : ((xs.length : Int) + 1) * K = (xs.length : Int) * K + K := by
        rw [Int.add_mul, Int.one_mul]
      rw [Int.mul_add, hcast, hmul_c0, hmul_K]
      exact ⟨by omega, fun _ => by omega, by omega⟩
  have hM := hstep L
  rw [hC, hH]
  have hlenI : (L.length : Int) ≤ 4 := by omega
  have hupper : (L.length : Int) * K ≤ 16 * S.s * (k' + 1 : Int) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hlenI hK_nonneg
    have h2 : 4 * K = 16 * S.s * (k' + 1 : Int) := by
      dsimp only [K]; rw [← Int.mul_assoc, ← Int.mul_assoc, show (4 : Int) * 4 = 16 from rfl]
    omega
  refine ⟨?_, by omega⟩
  cases L with
  | nil =>
    simp only [listSumBy, Int.mul_zero, Int.add_zero]; omega
  | cons x xs =>
    have hlt := hM.2.1 (by simp)
    have hneg : -4 * S.c0 ≤ -((x :: xs).length : Int) * S.c0 := by
      exact Int.mul_le_mul_of_nonneg_right (by omega : (-4 : Int) ≤ -((x :: xs).length : Int)) (by omega : 0 ≤ S.c0)
    omega

/-- **Comparison Lemma (`|m| ≤ 3`):** If `E ~ E'` are effective of degree `≤ 4`, there is a
UNIQUE integer `m` with `-3 ≤ m ≤ 3` such that
`s * (C(E) - C(E')) + (Hv(E) - Hv(E')) = m * N` (hence `(Hv(E) - Hv(E')) % s = (c0 * m) % s`
and `s * (C(E) - C(E')) = 4*s*m*k + (c0*m - (Hv(E) - Hv(E')))`). -/
theorem spec_comparison (S : ChainCharSpec) (k' n : Nat)
    (hn : n = S.core.base + 4 * (k' + 1)) {E E' : Fin n → Int}
    (hEq : LinEquiv (chainGraph S.core (k' + 1) n) E E')
    (hEff : IsEffective E) (hDeg : divDeg E ≤ 4)
    (hEff' : IsEffective E') (hDeg' : divDeg E' ≤ 4) :
    ∃ m : Int, -3 ≤ m ∧ m ≤ 3 ∧
      S.s * (divC S.core E - divC S.core E') + (S.divHv E - S.divHv E') = m * S.specN k' ∧
      (S.divHv E - S.divHv E') % S.s = (S.c0 * m) % S.s := by
  have hGeq : S.specN k' ∣ (evalChar (S.specG k' n) E - evalChar (S.specG k' n) E') :=
    harmonic_char_invariant _ _ _ (S.specG_harmonic k' n hn) hEq
  have hc1 := S.specG_eval_mod_coord k' n E
  have hc2 := S.specG_eval_mod_coord k' n E'
  have hdvd : S.specN k' ∣ (S.s * (divC S.core E - divC S.core E') + (S.divHv E - S.divHv E')) := by
    have hcomb := Int.dvd_sub (Int.dvd_sub hGeq hc1) (Int.dvd_neg.mpr hc2)
    have hrew : (evalChar (S.specG k' n) E - evalChar (S.specG k' n) E' -
        (evalChar (S.specG k' n) E - (S.s * divC S.core E + S.divHv E))) -
        -(evalChar (S.specG k' n) E' - (S.s * divC S.core E' + S.divHv E')) =
        S.s * (divC S.core E - divC S.core E') + (S.divHv E - S.divHv E') := by
      rw [Int.mul_sub]; omega
    rwa [hrew] at hcomb
  obtain ⟨m, hm⟩ := hdvd
  have hN := S.specN_pos k'
  have hb1 := S.coord_bounds_deg_le4 k' n hn hEff hDeg
  have hb2 := S.coord_bounds_deg_le4 k' n hn hEff' hDeg'
  have h4N : 4 * S.specN k' = 16 * S.s * (k' + 1 : Int) + 4 * S.c0 := by
    unfold specN
    rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, show (4 : Int) * 4 = 16 from rfl]
  have hdiff_sub : S.s * (divC S.core E - divC S.core E') + (S.divHv E - S.divHv E') =
      (S.s * divC S.core E + S.divHv E) - (S.s * divC S.core E' + S.divHv E') := by
    rw [Int.mul_sub]; omega
  have hdiff_lo : -4 * S.specN k' < S.s * (divC S.core E - divC S.core E') + (S.divHv E - S.divHv E') := by
    rw [hdiff_sub]; omega
  have hdiff_hi : S.s * (divC S.core E - divC S.core E') + (S.divHv E - S.divHv E') < 4 * S.specN k' := by
    rw [hdiff_sub]; omega
  have hm_lo : -3 ≤ m := by
    by_cases h : m ≤ -4
    · have : S.specN k' * m ≤ S.specN k' * (-4) := Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    · omega
  have hm_hi : m ≤ 3 := by
    by_cases h : 4 ≤ m
    · have : S.specN k' * 4 ≤ S.specN k' * m := Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    · omega
  have hmul : S.s * (divC S.core E - divC S.core E') + (S.divHv E - S.divHv E') = m * S.specN k' := by
    rw [hm, Int.mul_comm]
  have hmod : (S.divHv E - S.divHv E') % S.s = (S.c0 * m) % S.s := by
    have heq : S.divHv E - S.divHv E' = S.c0 * m + S.s * (4 * m * (k' + 1 : Int) - (divC S.core E - divC S.core E')) := by
      have h1 : m * S.specN k' = S.s * (4 * m * (k' + 1 : Int)) + S.c0 * m := by
        unfold specN
        rw [Int.mul_add, Int.mul_comm m S.c0]
        have h2 : m * (4 * S.s * (k' + 1 : Int)) = S.s * (4 * m * (k' + 1 : Int)) := by
          have h3 : m * (4 * S.s) = S.s * (4 * m) := by
            rw [Int.mul_comm m (4 * S.s), Int.mul_assoc 4 S.s m, Int.mul_comm 4 (S.s * m),
                Int.mul_assoc S.s m 4, Int.mul_comm m 4]
          rw [← Int.mul_assoc, h3, Int.mul_assoc]
        omega
      rw [h1] at hmul
      rw [Int.mul_sub]
      omega
    rw [heq, Int.add_mul_emod_self_left]
  exact ⟨m, hm_lo, hm_hi, hmul, hmod⟩

/-- **Separation Lemma:** For `0 < d < k' + 1`, `N = 4*s*(k' + 1) + c0` does NOT divide `8*s*d`. -/
theorem spec_separation (S : ChainCharSpec) (k' : Nat) {d : Nat}
    (hd0 : 0 < d) (hdk : d < k' + 1) :
    ¬ (S.specN k' ∣ 8 * S.s * (d : Int)) := by
  intro ⟨q, hq⟩
  have hs := S.hs; have hc0 := S.hc0_lo
  have hN := S.specN_pos k'
  have hpos : 0 < 8 * S.s * (d : Int) := Int.mul_pos (by omega) (by omega)
  have hlt2N : 8 * S.s * (d : Int) < 2 * S.specN k' := by
    have hle : 8 * S.s * (d : Int) ≤ 8 * S.s * (k' + 1 : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2N : 2 * S.specN k' = 8 * S.s * (k' + 1 : Int) + 2 * S.c0 := by
      unfold specN
      rw [Int.mul_add, ← Int.mul_assoc, ← Int.mul_assoc, show (2 : Int) * 4 = 8 from rfl]
    omega
  have hq1 : q = 1 := by
    by_cases h0 : q ≤ 0
    · have : S.specN k' * q ≤ S.specN k' * 0 := Int.mul_le_mul_of_nonneg_left h0 (by omega)
      omega
    · by_cases h2 : 2 ≤ q
      · have : S.specN k' * 2 ≤ S.specN k' * q := Int.mul_le_mul_of_nonneg_left h2 (by omega)
        omega
      · omega
  rw [hq1, Int.mul_one] at hq
  unfold specN at hq
  apply S.hc0_ndvd
  refine ⟨2 * (d : Int) - (k' + 1 : Int), ?_⟩
  have hfac : 4 * S.s * (2 * (d : Int) - (k' + 1 : Int)) = 8 * S.s * (d : Int) - 4 * S.s * (k' + 1 : Int) := by
    rw [Int.mul_sub]
    have h8 : 4 * S.s * (2 * (d : Int)) = 8 * S.s * (d : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm (4 * S.s) 2, ← Int.mul_assoc, show (2 : Int) * 4 = 8 from rfl]
    omega
  omega

end ChainCharSpec

end CubicGonalityGap45
