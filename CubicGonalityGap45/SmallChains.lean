/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubicGonalityGap45.ChainLower

@[expose] public section

namespace CubicGonalityGap45

/-!
# Small Chain Base Cases (`W_0..W_2` and `X_0..X_3`) and Reusable Pure-Kernel Cubic Dhar Engine

This module provides:
1. A pure-kernel GMP-strict bitmask Dhar engine (`burnSweep4`, `burnLoop4`, `fireList4`,
   `dharNoPosRank4`, `dharHasPosRank4`) together with soundness theorems for BOTH
   non-positive rank (`¬ HasPosRank`) and positive rank (`HasPosRank`), shared with `SmallCubic`.
2. Unconditional lower bounds `gon(W_t) ≥ 4` (`t < 2`), `mfgon(W_t) ≥ 5` (`t < 3`),
   `gon(X_t) ≥ 4` (`t < 3`), and `mfgon(X_t) ≥ 5` (`t < 4`), completing all base cases
   not covered by the asymptotic `k ≥ 4` theorem in `ChainLower`.
-/

/-! ### Part 1: Strict Bitmask Arithmetic Lemmas -/

@[inline] def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

/-- Extract bit `p = 2^v` from bitmask `m` using GMP-native `Nat.div` and `Nat.mod`. -/
def bitOnP (m p : Nat) : Nat := (m / p) % 2

theorem bitOnP_zero (i : Nat) : bitOnP 0 (2 ^ i) = 0 := by
  simp [bitOnP]

theorem bitOnP_lt_two (m p : Nat) : bitOnP m p = 0 ∨ bitOnP m p = 1 := by
  unfold bitOnP; omega

theorem bitOnP_two_pow (q i : Nat) : bitOnP (2 ^ q) (2 ^ i) = if i = q then 1 else 0 := by
  unfold bitOnP
  by_cases h : i = q
  · subst h
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    rw [Nat.div_self hpos, ite_eq_left rfl]
  · rw [ite_eq_right h]
    by_cases hlt : q < i
    · have hpow : 2 ^ q < 2 ^ i := Nat.pow_lt_pow_right (by decide) hlt
      rw [Nat.div_eq_of_lt hpow]
    · have hge : i + 1 ≤ q := by omega
      have hsplit : 2 ^ q = 2 ^ i * (2 * 2 ^ (q - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add, show i + (q - i - 1 + 1) = q by omega]
      rw [hsplit, Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))]
      omega

theorem bitOnP_add_two_pow (m v i : Nat) (h0 : bitOnP m (2 ^ v) = 0) :
    bitOnP (m + 2 ^ v) (2 ^ i) = if i = v then 1 else bitOnP m (2 ^ i) := by
  unfold bitOnP at h0 ⊢
  by_cases h : i = v
  · subst h
    have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
    rw [ite_eq_left rfl, Nat.add_div_right _ hpos]; omega
  · rw [ite_eq_right h]
    by_cases hlt : i < v
    · have hsplit : 2 ^ v = 2 ^ i * (2 * 2 ^ (v - i - 1)) := by
        rw [← Nat.pow_succ', ← Nat.pow_add, show i + (v - i - 1 + 1) = v by omega]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by decide)
      rw [hsplit, Nat.mul_comm (2 ^ i), Nat.add_mul_div_right _ _ hpos]
      omega
    · have hgt : v < i := by omega
      have hpi : 0 < 2 ^ i := Nat.pow_pos (by decide)
      have hpv : 0 < 2 ^ v := Nat.pow_pos (by decide)
      have hsplit : 2 ^ i = 2 ^ v * 2 ^ (i - v) := by
        rw [← Nat.pow_add, show v + (i - v) = i by omega]
      have heven : 2 ∣ 2 ^ (i - v) := by
        have : 2 ^ (i - v) = 2 * 2 ^ (i - v - 1) := by
          rw [← Nat.pow_succ', show (i - v - 1).succ = i - v by omega]
        rw [this]; exact ⟨2 ^ (i - v - 1), rfl⟩
      let q := m / 2 ^ i
      let r := m % 2 ^ i
      have hmr : m = 2 ^ i * q + r := (Nat.div_add_mod m (2 ^ i)).symm
      have hrlt : r < 2 ^ i := Nat.mod_lt m hpi
      have hrbit : (r / 2 ^ v) % 2 = 0 := by
        have hrew : m = 2 ^ v * (2 ^ (i - v) * q) + r := by rw [hmr, hsplit, Nat.mul_assoc]
        have h1 : m / 2 ^ v = 2 ^ (i - v) * q + r / 2 ^ v := by rw [hrew, Nat.mul_add_div hpv]
        obtain ⟨k, hk⟩ := heven
        rw [h1, hk, Nat.mul_assoc] at h0; omega
      have hrdiv_lt : r / 2 ^ v < 2 ^ (i - v) := by
        rw [Nat.div_lt_iff_lt_mul hpv, Nat.mul_comm, ← hsplit]; exact hrlt
      have hradd_lt : r + 2 ^ v < 2 ^ i := by
        obtain ⟨k, hk⟩ := heven
        have hle : r / 2 ^ v + 2 ≤ 2 ^ (i - v) := by omega
        have hdm : 2 ^ v * (r / 2 ^ v) + r % 2 ^ v = r := Nat.div_add_mod r (2 ^ v)
        have hmodlt : r % 2 ^ v < 2 ^ v := Nat.mod_lt r hpv
        have hmul : 2 ^ v * (r / 2 ^ v + 2) ≤ 2 ^ v * 2 ^ (i - v) := Nat.mul_le_mul_left _ hle
        rw [← hsplit, Nat.mul_add] at hmul
        omega
      have hdiv_eq : (m + 2 ^ v) / 2 ^ i = q := by
        rw [hmr, Nat.add_assoc, Nat.mul_add_div hpi, Nat.div_eq_of_lt hradd_lt, Nat.add_zero]
      rw [hdiv_eq]

theorem bitOnP_allMask (n i : Nat) (hi : i < n) : bitOnP (2 ^ n - 1) (2 ^ i) = 1 := by
  unfold bitOnP
  have hpi : 0 < 2 ^ i := Nat.pow_pos (by decide)
  have hsplit : 2 ^ n = 2 ^ i * 2 ^ (n - i) := by
    rw [← Nat.pow_add, show i + (n - i) = n by omega]
  have hge1 : 1 ≤ 2 ^ (n - i) := Nat.pow_pos (by decide)
  have hrew : 2 ^ n - 1 = 2 ^ i * (2 ^ (n - i) - 1) + (2 ^ i - 1) := by
    rw [hsplit, Nat.mul_sub_left_distrib, Nat.mul_one]
    have hmulge : 2 ^ i ≤ 2 ^ i * 2 ^ (n - i) := Nat.le_mul_of_pos_right _ hge1
    omega
  rw [hrew, Nat.mul_add_div hpi, Nat.div_eq_of_lt (by omega : 2 ^ i - 1 < 2 ^ i), Nat.add_zero]
  have hev : 2 ^ (n - i) = 2 * 2 ^ (n - i - 1) := by
    rw [← Nat.pow_succ', show (n - i - 1).succ = n - i by omega]
  have hpos2 : 0 < 2 ^ (n - i - 1) := Nat.pow_pos (by decide)
  omega

/-! ### Part 2: Pure-Kernel Cubic Dhar Engine (Both `¬ HasPosRank` and `HasPosRank`) -/

/-- Direct 4-slot chip count at vertex `v` (use `c = n` as an inert dummy slot for degree `< 4`). -/
def cnt4 (c0 c1 c2 c3 v : Nat) : Nat :=
  (if v == c0 then 1 else 0) + (if v == c1 then 1 else 0) +
  (if v == c2 then 1 else 0) + (if v == c3 then 1 else 0)

/-- Divisor on `Fin n` represented by 4 slots `(c0, c1, c2, c3)` (slots `≥ n` contribute 0). -/
def div4 (n c0 c1 c2 c3 : Nat) : Fin n → Int :=
  fun v => (cnt4 c0 c1 c2 c3 v.val : Int)

theorem div4_effective (n c0 c1 c2 c3 : Nat) : IsEffective (div4 n c0 c1 c2 c3) :=
  fun _ => Int.natCast_nonneg _

/-- Entry format of precomputed cubic adjacency lists: `(v, 2^v, u1, 2^u1, u2, 2^u2, u3, 2^u3)`. -/
abbrev AdjEntry := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- Strip `(v, u1, u2, u3)` pairs to verify a precomputed `AdjEntry` list against `G`. -/
def checkEntry {n : Nat} (G : SimpleGraph n) (k : Nat) (e : AdjEntry) : Bool :=
  let (v, pv, u1, p1, u2, p2, u3, p3) := e
  v == k && pv == 2 ^ v && u1 < u2 && u2 < u3 && u3 < n &&
  p1 == 2 ^ u1 && p2 == 2 ^ u2 && p3 == 2 ^ u3 &&
  if hv : v < n then
    allNatBelow n (fun w =>
      if hw : w < n then
        G.adj ⟨v, hv⟩ ⟨w, hw⟩ == (w == u1 || w == u2 || w == u3)
      else true)
  else false

def checkAdjListAux {n : Nat} (G : SimpleGraph n) : Nat → List AdjEntry → Bool
  | _, [] => true
  | k, e :: rest => checkEntry G k e && checkAdjListAux G (k + 1) rest

/-- Complete pure-kernel verifier that `adjL` lists vertices `0..n-1` in order with their exact
3 neighbors in `G` and exact `2^v` masks. -/
def AdjListValid {n : Nat} (G : SimpleGraph n) (adjL : List AdjEntry) : Bool :=
  adjL.length == n && checkAdjListAux G 0 adjL

/-- Entry-level semantic validity extracted from `AdjListValid`. -/
def EntryValid {n : Nat} (G : SimpleGraph n) (e : AdjEntry) : Prop :=
  let (v, pv, u1, p1, u2, p2, u3, p3) := e
  ∃ (hv : v < n), pv = 2 ^ v ∧ u1 < u2 ∧ u2 < u3 ∧ u3 < n ∧
    p1 = 2 ^ u1 ∧ p2 = 2 ^ u2 ∧ p3 = 2 ^ u3 ∧
    ∀ w : Fin n, G.adj ⟨v, hv⟩ w = true ↔ (w.val = u1 ∨ w.val = u2 ∨ w.val = u3)

theorem checkEntry_valid {n : Nat} (G : SimpleGraph n) (k : Nat) (e : AdjEntry)
    (h : checkEntry G k e = true) : e.1 = k ∧ EntryValid G e := by
  rcases e with ⟨v, pv, u1, p1, u2, p2, u3, p3⟩
  unfold checkEntry at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hvk, hpv⟩, h12⟩, h23⟩, h3n⟩, hp1⟩, hp2⟩, hp3⟩, hall⟩ := h
  have hv : v < n := by
    by_cases hlt : v < n
    · exact hlt
    · rw [dite_eq_right hlt] at hall; cases hall
  rw [dite_eq_left hv] at hall
  refine ⟨hvk, hv, hpv, h12, h23, h3n, hp1, hp2, hp3, fun w => ?_⟩
  have hw := allNatBelow_iff.mp hall w.val w.isLt
  rw [dite_eq_left w.isLt] at hw
  have hbeq := beq_iff_eq.mp hw
  simp only [hbeq, Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem adjListValid_all {n : Nat} (G : SimpleGraph n) (adjL : List AdjEntry)
    (h : AdjListValid G adjL = true) :
    adjL.length = n ∧ ∀ e ∈ adjL, EntryValid G e := by
  unfold AdjListValid at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, haux⟩ := h
  refine ⟨hlen, ?_⟩
  have go : ∀ k L, checkAdjListAux G k L = true → ∀ e ∈ L, EntryValid G e := by
    intro k L
    induction L generalizing k with
    | nil => intro _ _ hmem; cases hmem
    | cons x xs ih =>
      intro hc e hmem
      simp only [checkAdjListAux, Bool.and_eq_true] at hc
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact (checkEntry_valid G k e hc.1).2
      · exact ih (k + 1) hc.2 e hrest
  exact go 0 adjL haux

/-- One Gauss-Seidel Dhar burning sweep using strict `forceNat` GMP bitmask updates. -/
def burnSweep4 (adjL : List AdjEntry) (c0 c1 c2 c3 : Nat) (burnt : Nat) : Nat :=
  match adjL with
  | [] => burnt
  | (v, pv, _, p1, _, p2, _, p3) :: rest =>
      if bitOnP burnt pv == 1 then burnSweep4 rest c0 c1 c2 c3 burnt
      else
        let b := bitOnP burnt p1 + bitOnP burnt p2 + bitOnP burnt p3
        if cnt4 c0 c1 c2 c3 v < b then
          forceNat (burnt + pv) (burnSweep4 rest c0 c1 c2 c3)
        else burnSweep4 rest c0 c1 c2 c3 burnt

def burnLoop4 (adjL : List AdjEntry) (allMask c0 c1 c2 c3 : Nat) : Nat → Nat → Nat
  | 0, burnt => burnt
  | s + 1, burnt =>
      if burnt == allMask then burnt
      else
        forceNat (burnSweep4 adjL c0 c1 c2 c3 burnt) (fun burnt' =>
          if burnt' == burnt then burnt else burnLoop4 adjL allMask c0 c1 c2 c3 s burnt')

/-- Helper: count out-degree of a vertex `v` with exact 3 distinct neighbors `(u1, u2, u3)`. -/
theorem outDeg_of_three_nbrs {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool)
    (v : Fin n) (u1 u2 u3 : Fin n) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (hAdj : ∀ w : Fin n, G.adj v w = true ↔ w = u1 ∨ w = u2 ∨ w = u3) :
    outDeg G S v = (if S u1 = false then 1 else 0) + (if S u2 = false then 1 else 0) +
      (if S u3 = false then 1 else 0) := by
  unfold outDeg
  have hsplit : ∀ w : Fin n,
      (if G.adj v w && !S w then (1 : Int) else 0) =
      (if w = u1 then (if S u1 = false then 1 else 0) else 0) +
      (if w = u2 then (if S u2 = false then 1 else 0) else 0) +
      (if w = u3 then (if S u3 = false then 1 else 0) else 0) := by
    intro w
    by_cases hw1 : w = u1
    · subst hw1
      have ha : G.adj v w = true := (hAdj w).mpr (Or.inl rfl)
      rw [ite_eq_left rfl, ite_eq_right h12, ite_eq_right h13, ha]
      cases S w <;> simp
    · by_cases hw2 : w = u2
      · subst hw2
        have ha : G.adj v w = true := (hAdj w).mpr (Or.inr (Or.inl rfl))
        rw [ite_eq_right hw1, ite_eq_left rfl, ite_eq_right h23, ha]
        cases S w <;> simp
      · by_cases hw3 : w = u3
        · subst hw3
          have ha : G.adj v w = true := (hAdj w).mpr (Or.inr (Or.inr rfl))
          rw [ite_eq_right hw1, ite_eq_right hw2, ite_eq_left rfl, ha]
          cases S w <;> simp
        · have hna : G.adj v w = false := by
            cases h : G.adj v w
            · rfl
            · rcases (hAdj w).mp h with rfl | rfl | rfl <;> contradiction
          rw [ite_eq_right hw1, ite_eq_right hw2, ite_eq_right hw3, hna]; simp
  rw [sumFinInt_congr hsplit, sumFinInt_add, sumFinInt_add,
      sumFinInt_single, sumFinInt_single, sumFinInt_single]

/-- Soundness of one Gauss-Seidel sweep: if `S` is disjoint from `burnt`, then either `S`
remains disjoint from `burnSweep4 ... burnt` OR some `v ∈ S` has `D v < outDeg G S v`. -/
theorem burnSweep4_sound {n : Nat} (G : SimpleGraph n) (c0 c1 c2 c3 : Nat) (S : Fin n → Bool)
    (L : List AdjEntry) (hVal : ∀ e ∈ L, EntryValid G e) :
    ∀ burnt : Nat, (∀ u : Fin n, bitOnP burnt (2 ^ u.val) = 1 → S u = false) →
      (∀ u : Fin n, bitOnP (burnSweep4 L c0 c1 c2 c3 burnt) (2 ^ u.val) = 1 → S u = false) ∨
      (∃ v : Fin n, S v = true ∧ div4 n c0 c1 c2 c3 v < outDeg G S v) := by
  induction L with
  | nil => intro burnt hdisj; exact Or.inl hdisj
  | cons e rest ih =>
    intro burnt hdisj
    have he := hVal e (List.mem_cons_self ..)
    have hrest : ∀ x ∈ rest, EntryValid G x := fun x hx => hVal x (List.mem_cons_of_mem e hx)
    rcases e with ⟨v, pv, u1, p1, u2, p2, u3, p3⟩
    rcases he with ⟨hv, hpv, h12, h23, h3n, hp1, hp2, hp3, hAdj⟩
    simp only [burnSweep4]
    by_cases hb : (bitOnP burnt pv == 1) = true
    · rw [ite_eq_left hb]; exact ih hrest burnt hdisj
    · rw [ite_eq_right hb]
      have hbv0 : bitOnP burnt (2 ^ v) = 0 := by
        rw [hpv] at hb
        rcases bitOnP_lt_two burnt (2 ^ v) with h0 | h1
        · exact h0
        · exfalso; exact hb (beq_iff_eq.mpr h1)
      by_cases hlt : cnt4 c0 c1 c2 c3 v < bitOnP burnt p1 + bitOnP burnt p2 + bitOnP burnt p3
      · rw [ite_eq_left hlt, forceNat_eq]
        by_cases hSv : S ⟨v, hv⟩ = true
        · right
          refine ⟨⟨v, hv⟩, hSv, ?_⟩
          let fu1 : Fin n := ⟨u1, by omega⟩
          let fu2 : Fin n := ⟨u2, by omega⟩
          let fu3 : Fin n := ⟨u3, by omega⟩
          have hAdjF : ∀ w : Fin n, G.adj ⟨v, hv⟩ w = true ↔ w = fu1 ∨ w = fu2 ∨ w = fu3 := by
            intro w; rw [hAdj w]
            exact ⟨fun h => by
                    rcases h with h | h | h
                    · exact Or.inl (Fin.ext h)
                    · exact Or.inr (Or.inl (Fin.ext h))
                    · exact Or.inr (Or.inr (Fin.ext h)),
                   fun h => by rcases h with rfl | rfl | rfl <;> simp [fu1, fu2, fu3]⟩
          rw [outDeg_of_three_nbrs G S ⟨v, hv⟩ fu1 fu2 fu3
                (fun h => by have := congrArg Fin.val h; dsimp [fu1, fu2] at this; omega)
                (fun h => by have := congrArg Fin.val h; dsimp [fu1, fu3] at this; omega)
                (fun h => by have := congrArg Fin.val h; dsimp [fu2, fu3] at this; omega)
                hAdjF]
          have hle1 : (bitOnP burnt p1 : Int) ≤ if S fu1 = false then 1 else 0 := by
            rw [hp1]
            rcases bitOnP_lt_two burnt (2 ^ u1) with h0 | h1
            · rw [h0]; split <;> omega
            · rw [h1, ite_eq_left (hdisj fu1 h1)]; omega
          have hle2 : (bitOnP burnt p2 : Int) ≤ if S fu2 = false then 1 else 0 := by
            rw [hp2]
            rcases bitOnP_lt_two burnt (2 ^ u2) with h0 | h1
            · rw [h0]; split <;> omega
            · rw [h1, ite_eq_left (hdisj fu2 h1)]; omega
          have hle3 : (bitOnP burnt p3 : Int) ≤ if S fu3 = false then 1 else 0 := by
            rw [hp3]
            rcases bitOnP_lt_two burnt (2 ^ u3) with h0 | h1
            · rw [h0]; split <;> omega
            · rw [h1, ite_eq_left (hdisj fu3 h1)]; omega
          dsimp only [div4]; omega
        · have hSvF : S ⟨v, hv⟩ = false := by cases h : S ⟨v, hv⟩ <;> simp_all
          apply ih hrest (burnt + pv)
          intro u hu
          rw [hpv, bitOnP_add_two_pow burnt v u.val hbv0] at hu
          by_cases huv : u.val = v
          · have : u = ⟨v, hv⟩ := Fin.ext huv; rw [this]; exact hSvF
          · rw [ite_eq_right huv] at hu; exact hdisj u hu
      · rw [ite_eq_right hlt]; exact ih hrest burnt hdisj

theorem burnLoop4_sound {n : Nat} (G : SimpleGraph n) (adjL : List AdjEntry)
    (hVal : ∀ e ∈ adjL, EntryValid G e) (c0 c1 c2 c3 : Nat) (S : Fin n → Bool) (steps : Nat) :
    ∀ burnt : Nat, (∀ u : Fin n, bitOnP burnt (2 ^ u.val) = 1 → S u = false) →
      (∀ u : Fin n, bitOnP (burnLoop4 adjL (2 ^ n - 1) c0 c1 c2 c3 steps burnt) (2 ^ u.val) = 1 → S u = false) ∨
      (∃ v : Fin n, S v = true ∧ div4 n c0 c1 c2 c3 v < outDeg G S v) := by
  induction steps with
  | zero => intro burnt hdisj; exact Or.inl hdisj
  | succ s ih =>
    intro burnt hdisj
    simp only [burnLoop4]
    by_cases hall : (burnt == 2 ^ n - 1) = true
    · rw [ite_eq_left hall]; exact Or.inl hdisj
    · rw [ite_eq_right hall, forceNat_eq]
      rcases burnSweep4_sound G c0 c1 c2 c3 S adjL hVal burnt hdisj with hdisj' | hwin
      · by_cases heq : (burnSweep4 adjL c0 c1 c2 c3 burnt == burnt) = true
        · rw [ite_eq_left heq]; exact Or.inl hdisj
        · rw [ite_eq_right heq]; exact ih _ hdisj'
      · exact Or.inr hwin

/-- Emit `k` copies of `v` onto `acc`. -/
def emitCopies (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc => v :: emitCopies v k acc

/-- Fire the unburnt subset `S = V \ burnt` from `(c0, c1, c2, c3)`, returning the new chip list
(or `none` if any unburnt vertex would go negative). -/
def fireListAux (c0 c1 c2 c3 burnt : Nat) : List AdjEntry → Option (List Nat)
  | [] => some []
  | (v, pv, _, p1, _, p2, _, p3) :: rest =>
      match fireListAux c0 c1 c2 c3 burnt rest with
      | none => none
      | some acc =>
          let c := cnt4 c0 c1 c2 c3 v
          if bitOnP burnt pv == 1 then
            let unb := (1 - bitOnP burnt p1) + (1 - bitOnP burnt p2) + (1 - bitOnP burnt p3)
            some (emitCopies v (c + unb) acc)
          else
            let bnd := bitOnP burnt p1 + bitOnP burnt p2 + bitOnP burnt p3
            if bnd <= c then some (emitCopies v (c - bnd) acc)
            else none

def listCountNat (v : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => (if x == v then 1 else 0) + listCountNat v xs

theorem listCountNat_emitCopies (v w k : Nat) (acc : List Nat) :
    listCountNat w (emitCopies v k acc) = (if v == w then k else 0) + listCountNat w acc := by
  induction k with
  | zero => simp [emitCopies]
  | succ k ih =>
    simp only [emitCopies, listCountNat, ih]
    by_cases h : v = w
    · subst h; simp; omega
    · have hb : (v == w) = false := beq_false_of_ne h
      simp [hb]

theorem fireListAux_count (c0 c1 c2 c3 burnt : Nat) (L : List AdjEntry) (res : List Nat)
    (h : fireListAux c0 c1 c2 c3 burnt L = some res) :
    ∀ k, (∀ e ∈ L, k ≤ e.1) →
      ∀ v, v < k → listCountNat v res = 0 := by
  induction L generalizing res with
  | nil =>
    simp only [fireListAux, Option.some.injEq] at h
    subst h; intro _ _ _ _; rfl
  | cons e rest ih =>
    rcases e with ⟨ve, pv, u1, p1, u2, p2, u3, p3⟩
    simp only [fireListAux] at h
    cases hr : fireListAux c0 c1 c2 c3 burnt rest with
    | none => rw [hr] at h; cases h
    | some acc =>
      rw [hr] at h; dsimp only at h
      intro k hk v hvk
      have hve : k ≤ ve := hk _ (List.mem_cons_self ..)
      have hacc := ih acc hr k (fun x hx => hk x (List.mem_cons_of_mem _ hx)) v hvk
      by_cases hb : (bitOnP burnt pv == 1) = true
      · rw [ite_eq_left hb] at h; cases h
        rw [listCountNat_emitCopies, ite_eq_right (by intro he; have := beq_iff_eq.mp he; omega), hacc]
      · rw [ite_eq_right hb] at h
        by_cases hle : bitOnP burnt p1 + bitOnP burnt p2 + bitOnP burnt p3 ≤ cnt4 c0 c1 c2 c3 ve
        · rw [ite_eq_left hle] at h; cases h
          rw [listCountNat_emitCopies, ite_eq_right (by intro he; have := beq_iff_eq.mp he; omega), hacc]
        · rw [ite_eq_right hle] at h; cases h

theorem fireListAux_linEquiv {n : Nat} (G : SimpleGraph n) (adjL : List AdjEntry)
    (hVal : AdjListValid G adjL = true) (c0 c1 c2 c3 burnt : Nat) (res : List Nat)
    (h : fireListAux c0 c1 c2 c3 burnt adjL = some res) :
    LinEquiv G (div4 n c0 c1 c2 c3) (fun v => (listCountNat v.val res : Int)) := by
  let S : Fin n → Bool := fun v => decide (bitOnP burnt (2 ^ v.val) = 0)
  apply linEquiv_fireSubset G S
  unfold AdjListValid at hVal
  simp only [Bool.and_eq_true, beq_iff_eq] at hVal
  obtain ⟨hlen, haux⟩ := hVal
  have hgo : ∀ (k : Nat) (L : List AdjEntry) (acc : List Nat),
      checkAdjListAux G k L = true →
      fireListAux c0 c1 c2 c3 burnt L = some acc →
      ∀ v : Fin n, k ≤ v.val → v.val < k + L.length →
        (listCountNat v.val acc : Int) = div4 n c0 c1 c2 c3 v - laplacian G (subsetIndicator S) v := by
    intro k L
    induction L generalizing k with
    | nil => intro acc _ _ v h1 h2; simp at h2; omega
    | cons e rest ih =>
      intro acc hchk hfl v hlo hhi
      simp only [checkAdjListAux, Bool.and_eq_true] at hchk
      obtain ⟨hvk, hev⟩ := checkEntry_valid G k e hchk.1
      rcases e with ⟨ve, pv, u1, p1, u2, p2, u3, p3⟩
      dsimp only at hvk
      subst hvk
      rcases hev with ⟨hvn, hpv, h12, h23, h3n, hp1, hp2, hp3, hAdj⟩
      simp only [fireListAux] at hfl
      cases hr : fireListAux c0 c1 c2 c3 burnt rest with
      | none => rw [hr] at hfl; cases hfl
      | some restAcc =>
        rw [hr] at hfl; dsimp only at hfl
        have hRestGe : ∀ x ∈ rest, ve + 1 ≤ x.1 := by
          have go2 : ∀ m M, checkAdjListAux G m M = true → ∀ x ∈ M, m ≤ x.1 := by
            intro m M
            induction M generalizing m with
            | nil => intro _ _ hm; cases hm
            | cons y ys ih2 =>
              intro hc x hm
              simp only [checkAdjListAux, Bool.and_eq_true] at hc
              rcases List.mem_cons.mp hm with rfl | hrest'
              · have := (checkEntry_valid G m x hc.1).1; omega
              · have := ih2 (m + 1) hc.2 x hrest'; omega
          exact go2 (ve + 1) rest hchk.2
        by_cases hveq : v.val = ve
        · have hvfin : v = ⟨ve, hvn⟩ := Fin.ext hveq
          subst hvfin
          have hRestZero : listCountNat ve restAcc = 0 :=
            fireListAux_count c0 c1 c2 c3 burnt rest restAcc hr (ve + 1) hRestGe ve (by omega)
          let fu1 : Fin n := ⟨u1, by omega⟩
          let fu2 : Fin n := ⟨u2, by omega⟩
          let fu3 : Fin n := ⟨u3, by omega⟩
          have hAdjF : ∀ w : Fin n, G.adj ⟨ve, hvn⟩ w = true ↔ w = fu1 ∨ w = fu2 ∨ w = fu3 := by
            intro w; rw [hAdj w]
            exact ⟨fun h => by
                    rcases h with h | h | h
                    · exact Or.inl (Fin.ext h)
                    · exact Or.inr (Or.inl (Fin.ext h))
                    · exact Or.inr (Or.inr (Fin.ext h)),
                   fun h => by rcases h with rfl | rfl | rfl <;> simp [fu1, fu2, fu3]⟩
          have hLap : laplacian G (subsetIndicator S) ⟨ve, hvn⟩ =
              3 * subsetIndicator S ⟨ve, hvn⟩ - subsetIndicator S fu1 - subsetIndicator S fu2 - subsetIndicator S fu3 := by
            unfold laplacian
            have hpt : ∀ w : Fin n,
                (if G.adj ⟨ve, hvn⟩ w then subsetIndicator S ⟨ve, hvn⟩ - subsetIndicator S w else 0) =
                (if w = fu1 then subsetIndicator S ⟨ve, hvn⟩ - subsetIndicator S fu1 else 0) +
                (if w = fu2 then subsetIndicator S ⟨ve, hvn⟩ - subsetIndicator S fu2 else 0) +
                (if w = fu3 then subsetIndicator S ⟨ve, hvn⟩ - subsetIndicator S fu3 else 0) := by
              intro w
              by_cases hw1 : w = fu1
              · subst hw1; rw [ite_eq_left ((hAdjF fu1).mpr (Or.inl rfl)), ite_eq_left rfl,
                    ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [fu1, fu2] at this; omega),
                    ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [fu1, fu3] at this; omega)]; omega
              · by_cases hw2 : w = fu2
                · subst hw2; rw [ite_eq_left ((hAdjF fu2).mpr (Or.inr (Or.inl rfl))), ite_eq_right hw1, ite_eq_left rfl,
                      ite_eq_right (fun h => by have := congrArg Fin.val h; dsimp [fu2, fu3] at this; omega)]; omega
                · by_cases hw3 : w = fu3
                  · subst hw3; rw [ite_eq_left ((hAdjF fu3).mpr (Or.inr (Or.inr rfl))), ite_eq_right hw1, ite_eq_right hw2, ite_eq_left rfl]; omega
                  · have hna : G.adj ⟨ve, hvn⟩ w = false := by
                      cases ha : G.adj ⟨ve, hvn⟩ w
                      · rfl
                      · rcases (hAdjF w).mp ha with rfl | rfl | rfl <;> contradiction
                    rw [hna, ite_eq_right hw1, ite_eq_right hw2, ite_eq_right hw3]; simp
            rw [sumFinInt_congr hpt, sumFinInt_add, sumFinInt_add, sumFinInt_single, sumFinInt_single, sumFinInt_single]; omega
          have hSubVal : ∀ u : Fin n, subsetIndicator S u = 1 - (bitOnP burnt (2 ^ u.val) : Int) := by
            intro u; unfold subsetIndicator; dsimp only [S]
            rcases bitOnP_lt_two burnt (2 ^ u.val) with h0 | h1
            · simp [h0]
            · simp [h1]
          rw [hLap, hSubVal ⟨ve, hvn⟩, hSubVal fu1, hSubVal fu2, hSubVal fu3]
          dsimp only [fu1, fu2, fu3, div4]
          have b1lt := bitOnP_lt_two burnt (2 ^ u1)
          have b2lt := bitOnP_lt_two burnt (2 ^ u2)
          have b3lt := bitOnP_lt_two burnt (2 ^ u3)
          by_cases hb : (bitOnP burnt pv == 1) = true
          · rw [ite_eq_left hb] at hfl; cases hfl
            have hbv1 : bitOnP burnt (2 ^ ve) = 1 := by rw [← hpv]; exact beq_iff_eq.mp hb
            rw [listCountNat_emitCopies, ite_eq_left (beq_iff_eq.mpr rfl), hRestZero, hp1, hp2, hp3, hbv1]
            omega
          · rw [ite_eq_right hb] at hfl
            have hbv0 : bitOnP burnt (2 ^ ve) = 0 := by
              rw [hpv] at hb
              rcases bitOnP_lt_two burnt (2 ^ ve) with h0 | h1
              · exact h0
              · exfalso; exact hb (beq_iff_eq.mpr h1)
            by_cases hle : bitOnP burnt p1 + bitOnP burnt p2 + bitOnP burnt p3 ≤ cnt4 c0 c1 c2 c3 ve
            · rw [ite_eq_left hle] at hfl; cases hfl
              rw [listCountNat_emitCopies, ite_eq_left (beq_iff_eq.mpr rfl), hRestZero, hp1, hp2, hp3, hbv0]
              rw [hp1, hp2, hp3] at hle
              omega
            · rw [ite_eq_right hle] at hfl; cases hfl
        · -- v.val > ve: strip ve's copies and recurse into rest
          have hne : (ve == v.val) = false := beq_false_of_ne (by omega)
          have hStep := ih (ve + 1) restAcc hchk.2 hr v (by omega) (by simp at hhi; omega)
          by_cases hb : (bitOnP burnt pv == 1) = true
          · rw [ite_eq_left hb] at hfl; cases hfl
            rw [listCountNat_emitCopies, hne]; simpa using hStep
          · rw [ite_eq_right hb] at hfl
            by_cases hle : bitOnP burnt p1 + bitOnP burnt p2 + bitOnP burnt p3 ≤ cnt4 c0 c1 c2 c3 ve
            · rw [ite_eq_left hle] at hfl; cases hfl
              rw [listCountNat_emitCopies, hne]; simpa using hStep
            · rw [ite_eq_right hle] at hfl; cases hfl
  intro v
  exact hgo 0 adjL res haux h v (Nat.zero_le _) (by rw [Nat.zero_add, hlen]; exact v.isLt)

theorem nat_beq_comm (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]

/-- Multi-step Dhar non-positive-rank verifier for up to 4 chips (set unused slots to `n`). -/
def dharNoPosRank (adjL : List AdjEntry) (n allMask : Nat) (q pq : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, c0, c1, c2, c3 =>
      if cnt4 c0 c1 c2 c3 q == 0 then
        forceNat (burnLoop4 adjL allMask c0 c1 c2 c3 n pq) (fun burnt =>
          if burnt == allMask then true
          else
            match fireListAux c0 c1 c2 c3 burnt adjL with
            | some [d0, d1, d2, d3] => dharNoPosRank adjL n allMask q pq fuel d0 d1 d2 d3
            | some [d0, d1, d2] => dharNoPosRank adjL n allMask q pq fuel d0 d1 d2 n
            | some [d0, d1] => dharNoPosRank adjL n allMask q pq fuel d0 d1 n n
            | some [d0] => dharNoPosRank adjL n allMask q pq fuel d0 n n n
            | _ => false)
      else false

/-- Soundness of `dharNoPosRank`: returning `true` certifies `¬ HasPosRank G (div4 n c0 c1 c2 c3)`. -/
theorem dharNoPosRank_sound {n : Nat} (G : SimpleGraph n) (adjL : List AdjEntry)
    (hVal : AdjListValid G adjL = true) (q : Nat) (hq : q < n) (fuel : Nat) :
    ∀ c0 c1 c2 c3 : Nat,
      dharNoPosRank adjL n (2 ^ n - 1) q (2 ^ q) fuel c0 c1 c2 c3 = true →
      ¬ HasPosRank G (div4 n c0 c1 c2 c3) := by
  have hEntries := (adjListValid_all G adjL hVal).2
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel' ih =>
    intro c0 c1 c2 c3 h
    simp only [dharNoPosRank] at h
    by_cases hz : (cnt4 c0 c1 c2 c3 q == 0) = true
    · rw [ite_eq_left hz, forceNat_eq] at h
      have hZero : div4 n c0 c1 c2 c3 ⟨q, hq⟩ = 0 := by
        unfold div4; rw [beq_iff_eq.mp hz]; rfl
      by_cases hall : (burnLoop4 adjL (2 ^ n - 1) c0 c1 c2 c3 n (2 ^ q) == 2 ^ n - 1) = true
      · -- All vertices burnt from q with D q = 0 ⇒ q-reduced ⇒ ¬ HasPosRank!
        apply not_posRank_of_qReduced G (div4 n c0 c1 c2 c3) ⟨q, hq⟩ hZero
        intro S hSq ⟨v0, hv0⟩
        have hinit : ∀ u : Fin n, bitOnP (2 ^ q) (2 ^ u.val) = 1 → S u = false := by
          intro u hu
          rw [bitOnP_two_pow] at hu
          by_cases huq : u.val = q
          · have : u = ⟨q, hq⟩ := Fin.ext huq; rw [this]; exact hSq
          · rw [ite_eq_right huq] at hu; cases hu
        rcases burnLoop4_sound G adjL hEntries c0 c1 c2 c3 S n (2 ^ q) hinit with hdisj | hwin
        · exfalso
          have hb0 : bitOnP (burnLoop4 adjL (2 ^ n - 1) c0 c1 c2 c3 n (2 ^ q)) (2 ^ v0.val) = 1 := by
            rw [beq_iff_eq.mp hall]; exact bitOnP_allMask n v0.val v0.isLt
          have := hdisj v0 hb0; rw [hv0] at this; cases this
        · exact hwin
      · rw [ite_eq_right hall] at h
        cases hfl : fireListAux c0 c1 c2 c3 (burnLoop4 adjL (2 ^ n - 1) c0 c1 c2 c3 n (2 ^ q)) adjL with
        | none => rw [hfl] at h; cases h
        | some res =>
          rw [hfl] at h
          have hEq := fireListAux_linEquiv G adjL hVal c0 c1 c2 c3 _ res hfl
          have hstep : ∀ d0 d1 d2 d3 : Nat,
              (∀ v : Fin n, listCountNat v.val res = cnt4 d0 d1 d2 d3 v.val) →
              dharNoPosRank adjL n (2 ^ n - 1) q (2 ^ q) fuel' d0 d1 d2 d3 = true →
              ¬ HasPosRank G (div4 n c0 c1 c2 c3) := by
            intro d0 d1 d2 d3 hcnt hrec hPos
            have hEq' : LinEquiv G (div4 n c0 c1 c2 c3) (div4 n d0 d1 d2 d3) := by
              obtain ⟨f, hf⟩ := hEq
              exact ⟨f, fun v => by unfold div4; rw [← hcnt v]; exact hf v⟩
            exact ih d0 d1 d2 d3 hrec (hEq'.hasPosRank_iff.mp hPos)
          rcases res with _ | ⟨d0, r1⟩
          · cases h
          · rcases r1 with _ | ⟨d1, r2⟩
            · exact hstep d0 n n n (fun v => by
                have := v.isLt
                simp only [listCountNat, cnt4, nat_beq_comm d0, beq_false_of_ne (by omega : v.val ≠ n), Bool.false_eq_true, ↓reduceIte, Nat.add_zero]) h
            · rcases r2 with _ | ⟨d2, r3⟩
              · exact hstep d0 d1 n n (fun v => by
                  have := v.isLt
                  simp only [listCountNat, cnt4, nat_beq_comm d0, nat_beq_comm d1, beq_false_of_ne (by omega : v.val ≠ n), Bool.false_eq_true, ↓reduceIte]; omega) h
              · rcases r3 with _ | ⟨d3, r4⟩
                · exact hstep d0 d1 d2 n (fun v => by
                    have := v.isLt
                    simp only [listCountNat, cnt4, nat_beq_comm d0, nat_beq_comm d1, nat_beq_comm d2, beq_false_of_ne (by omega : v.val ≠ n), Bool.false_eq_true, ↓reduceIte]; omega) h
                · rcases r4 with _ | ⟨_, _⟩
                  · exact hstep d0 d1 d2 d3 (fun v => by
                      simp only [listCountNat, cnt4, nat_beq_comm d0, nat_beq_comm d1, nat_beq_comm d2, nat_beq_comm d3]; omega) h
                  · cases h
    · rw [ite_eq_right hz] at h; cases h

/-- Multi-step Dhar positive-rank witness checker for target `q`: reaches `D' q ≥ 1` via legal
unburnt-set firings. Used by `SmallCubic` to certify `HasPosRank` with zero stored scripts! -/
def dharReachQ (adjL : List AdjEntry) (n allMask : Nat) (q pq : Nat) :
    Nat → Nat → Nat → Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, c0, c1, c2, c3 =>
      if 0 < cnt4 c0 c1 c2 c3 q then true
      else
        forceNat (burnLoop4 adjL allMask c0 c1 c2 c3 n pq) (fun burnt =>
          if burnt == allMask then false
          else
            match fireListAux c0 c1 c2 c3 burnt adjL with
            | some [d0, d1, d2, d3] => dharReachQ adjL n allMask q pq fuel d0 d1 d2 d3
            | some [d0, d1, d2] => dharReachQ adjL n allMask q pq fuel d0 d1 d2 n
            | some [d0, d1] => dharReachQ adjL n allMask q pq fuel d0 d1 n n
            | some [d0] => dharReachQ adjL n allMask q pq fuel d0 n n n
            | _ => false)

theorem dharReachQ_sound {n : Nat} (G : SimpleGraph n) (adjL : List AdjEntry)
    (hVal : AdjListValid G adjL = true) (q : Nat) (hq : q < n) (fuel : Nat) :
    ∀ c0 c1 c2 c3 : Nat,
      dharReachQ adjL n (2 ^ n - 1) q (2 ^ q) fuel c0 c1 c2 c3 = true →
      ∃ D' : Fin n → Int, LinEquiv G (div4 n c0 c1 c2 c3) D' ∧ IsEffective D' ∧ 1 ≤ D' ⟨q, hq⟩ := by
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel' ih =>
    intro c0 c1 c2 c3 h
    simp only [dharReachQ] at h
    by_cases hpos : 0 < cnt4 c0 c1 c2 c3 q
    · exact ⟨div4 n c0 c1 c2 c3, LinEquiv.refl G _, div4_effective n c0 c1 c2 c3, by dsimp only [div4]; omega⟩
    · rw [ite_eq_right hpos, forceNat_eq] at h
      by_cases hall : (burnLoop4 adjL (2 ^ n - 1) c0 c1 c2 c3 n (2 ^ q) == 2 ^ n - 1) = true
      · rw [ite_eq_left hall] at h; cases h
      · rw [ite_eq_right hall] at h
        cases hfl : fireListAux c0 c1 c2 c3 (burnLoop4 adjL (2 ^ n - 1) c0 c1 c2 c3 n (2 ^ q)) adjL with
        | none => rw [hfl] at h; cases h
        | some res =>
          rw [hfl] at h
          have hEq := fireListAux_linEquiv G adjL hVal c0 c1 c2 c3 _ res hfl
          have hstep : ∀ d0 d1 d2 d3 : Nat,
              (∀ v : Fin n, listCountNat v.val res = cnt4 d0 d1 d2 d3 v.val) →
              dharReachQ adjL n (2 ^ n - 1) q (2 ^ q) fuel' d0 d1 d2 d3 = true →
              ∃ D' : Fin n → Int, LinEquiv G (div4 n c0 c1 c2 c3) D' ∧ IsEffective D' ∧ 1 ≤ D' ⟨q, hq⟩ := by
            intro d0 d1 d2 d3 hcnt hrec
            have hEq' : LinEquiv G (div4 n c0 c1 c2 c3) (div4 n d0 d1 d2 d3) := by
              obtain ⟨f, hf⟩ := hEq
              exact ⟨f, fun v => by unfold div4; rw [← hcnt v]; exact hf v⟩
            obtain ⟨D', hEq2, hEff, hq'⟩ := ih d0 d1 d2 d3 hrec
            exact ⟨D', hEq'.trans hEq2, hEff, hq'⟩
          rcases res with _ | ⟨d0, r1⟩
          · cases h
          · rcases r1 with _ | ⟨d1, r2⟩
            · exact hstep d0 n n n (fun v => by
                have := v.isLt
                simp only [listCountNat, cnt4, nat_beq_comm d0, beq_false_of_ne (by omega : v.val ≠ n), Bool.false_eq_true, ↓reduceIte, Nat.add_zero]) h
            · rcases r2 with _ | ⟨d2, r3⟩
              · exact hstep d0 d1 n n (fun v => by
                  have := v.isLt
                  simp only [listCountNat, cnt4, nat_beq_comm d0, nat_beq_comm d1, beq_false_of_ne (by omega : v.val ≠ n), Bool.false_eq_true, ↓reduceIte]; omega) h
              · rcases r3 with _ | ⟨d3, r4⟩
                · exact hstep d0 d1 d2 n (fun v => by
                    have := v.isLt
                    simp only [listCountNat, cnt4, nat_beq_comm d0, nat_beq_comm d1, nat_beq_comm d2, beq_false_of_ne (by omega : v.val ≠ n), Bool.false_eq_true, ↓reduceIte]; omega) h
                · rcases r4 with _ | ⟨_, _⟩
                  · exact hstep d0 d1 d2 d3 (fun v => by
                      simp only [listCountNat, cnt4, nat_beq_comm d0, nat_beq_comm d1, nat_beq_comm d2, nat_beq_comm d3]; omega) h
                  · cases h

/-- Fast multi-root Dhar killer: tries 0-step burn across `roots`, then `fuel`-step Dhar across `roots`. -/
def killAnyRoot (adjL : List AdjEntry) (n allMask : Nat) (roots : List (Nat × Nat))
    (fuel c0 c1 c2 c3 : Nat) : Bool :=
  roots.any (fun (q, pq) => dharNoPosRank adjL n allMask q pq 1 c0 c1 c2 c3) ||
  roots.any (fun (q, pq) => dharNoPosRank adjL n allMask q pq fuel c0 c1 c2 c3)

theorem killAnyRoot_sound {n : Nat} (G : SimpleGraph n) (adjL : List AdjEntry)
    (hVal : AdjListValid G adjL = true) (roots : List (Nat × Nat))
    (hRoots : ∀ p ∈ roots, p.1 < n ∧ p.2 = 2 ^ p.1) (fuel c0 c1 c2 c3 : Nat)
    (h : killAnyRoot adjL n (2 ^ n - 1) roots fuel c0 c1 c2 c3 = true) :
    ¬ HasPosRank G (div4 n c0 c1 c2 c3) := by
  unfold killAnyRoot at h
  simp only [Bool.or_eq_true, List.any_eq_true] at h
  rcases h with ⟨⟨q, pq⟩, hmem, hok⟩ | ⟨⟨q, pq⟩, hmem, hok⟩
  · obtain ⟨hq, hpq⟩ := hRoots (q, pq) hmem
    dsimp only at hq hpq; subst hpq
    exact dharNoPosRank_sound G adjL hVal q hq 1 c0 c1 c2 c3 hok
  · obtain ⟨hq, hpq⟩ := hRoots (q, pq) hmem
    dsimp only at hq hpq; subst hpq
    exact dharNoPosRank_sound G adjL hVal q hq fuel c0 c1 c2 c3 hok

/-! ### Part 3: Helper Lemmas (Twin/Diamond Swap Symmetry & Degree-3 From Unique Degree-4 Class) -/

/-- Swap two vertices `a` and `b` in `Fin n`. -/
def swapFin {n : Nat} (a b : Nat) (ha : a < n) (hb : b < n) (v : Fin n) : Fin n :=
  if v.val = a then ⟨b, hb⟩ else if v.val = b then ⟨a, ha⟩ else v

theorem swapFin_invol {n : Nat} (a b : Nat) (ha : a < n) (hb : b < n) (v : Fin n) :
    swapFin a b ha hb (swapFin a b ha hb v) = v := by
  unfold swapFin
  by_cases h1 : v.val = a
  · rw [ite_eq_left h1]
    by_cases hab : b = a
    · subst hab; rw [ite_eq_left rfl]; exact Fin.ext h1.symm
    · rw [ite_eq_right hab, ite_eq_left rfl]; exact Fin.ext h1.symm
  · rw [ite_eq_right h1]
    by_cases h2 : v.val = b
    · rw [ite_eq_left h2, ite_eq_left rfl]; exact Fin.ext h2.symm
    · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

/-- Checking adjacency preservation of a swap via `allNatBelow` for fast `decide`. -/
def checkSwap {n : Nat} (G : SimpleGraph n) (a b : Nat) : Bool :=
  allNatBelow n (fun u =>
    if hu : u < n then
      allNatBelow n (fun v =>
        if hv : v < n then
          let su := if u == a then b else if u == b then a else u
          let sv := if v == a then b else if v == b then a else v
          if hsu : su < n then
            if hsv : sv < n then
              G.adj ⟨su, hsu⟩ ⟨sv, hsv⟩ == G.adj ⟨u, hu⟩ ⟨v, hv⟩
            else false
          else false
        else true)
    else true)

theorem checkSwap_sound {n : Nat} (G : SimpleGraph n) (a b : Nat) (ha : a < n) (hb : b < n)
    (h : checkSwap G a b = true) :
    ∀ u v : Fin n, G.adj u v = G.adj (swapFin a b ha hb u) (swapFin a b ha hb v) := by
  intro u v
  have h1 := allNatBelow_iff.mp h u.val u.isLt
  rw [dite_eq_left u.isLt] at h1
  have h2 := allNatBelow_iff.mp h1 v.val v.isLt
  rw [dite_eq_left v.isLt] at h2
  dsimp only at h2
  have hsu : (if u.val == a then b else if u.val == b then a else u.val) = (swapFin a b ha hb u).val := by
    unfold swapFin
    by_cases h1 : u.val = a
    · rw [ite_eq_left h1, beq_iff_eq.mpr h1]; rfl
    · rw [ite_eq_right h1, beq_false_of_ne h1]
      by_cases h2 : u.val = b
      · rw [ite_eq_left h2, beq_iff_eq.mpr h2]; rfl
      · rw [ite_eq_right h2, beq_false_of_ne h2]; rfl
  have hsv : (if v.val == a then b else if v.val == b then a else v.val) = (swapFin a b ha hb v).val := by
    unfold swapFin
    by_cases h1 : v.val = a
    · rw [ite_eq_left h1, beq_iff_eq.mpr h1]; rfl
    · rw [ite_eq_right h1, beq_false_of_ne h1]
      by_cases h2 : v.val = b
      · rw [ite_eq_left h2, beq_iff_eq.mpr h2]; rfl
      · rw [ite_eq_right h2, beq_false_of_ne h2]; rfl
  have hsuLt : (if u.val == a then b else if u.val == b then a else u.val) < n := by rw [hsu]; exact (swapFin a b ha hb u).isLt
  have hsvLt : (if v.val == a then b else if v.val == b then a else v.val) < n := by rw [hsv]; exact (swapFin a b ha hb v).isLt
  rw [dite_eq_left hsuLt, dite_eq_left hsvLt] at h2
  have heq := beq_iff_eq.mp h2
  have huEq : (⟨_, hsuLt⟩ : Fin n) = swapFin a b ha hb u := Fin.ext hsu
  have hvEq : (⟨_, hsvLt⟩ : Fin n) = swapFin a b ha hb v := Fin.ext hsv
  rw [← huEq, ← hvEq]; exact heq.symm

/-- Bridge between `listCountInt v [c0, c1, c2, c3]` and `div4 n c0.val c1.val c2.val c3.val v`. -/
theorem div4_eq_listCount {n : Nat} (c0 c1 c2 c3 : Fin n) :
    div4 n c0.val c1.val c2.val c3.val = fun v => listCountInt v [c0, c1, c2, c3] := by
  funext v
  unfold div4 cnt4
  simp only [listCountInt, Int.add_zero]
  have heq : ∀ x : Fin n, ((if v.val == x.val then 1 else 0 : Nat) : Int) = if v = x then 1 else 0 := by
    intro x
    by_cases h : v = x
    · subst h; simp
    · have hv : v.val ≠ x.val := fun hv => h (Fin.ext hv)
      simp [h, beq_false_of_ne hv]
  simp only [Int.natCast_add]
  rw [heq c0, heq c1, heq c2, heq c3]; omega

/-- **Degree-3 Freebie Lemma:** If every effective degree-4 positive-rank divisor on `G` is
equivalent to a fixed divisor `F`, and some harmonic character `χ` mod `M` separates vertices
`0` and `1` (`¬ M ∣ (χ 0 - χ 1)`), then `G` has NO effective positive-rank divisor of degree `≤ 3`! -/
theorem gon_ge_4_of_unique_deg4 {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    (F : Fin n → Int)
    (hUnique : ∀ D : Fin n → Int, IsEffective D → divDeg D = 4 → HasPosRank G D → LinEquiv G D F)
    (χ : Fin n → Int) (M : Int) (hHarm : IsHarmonicMod G M χ)
    (hSep : ¬ M ∣ (χ ⟨0, by omega⟩ - χ ⟨1, by omega⟩)) :
    ∀ D : Fin n → Int, IsEffective D → HasPosRank G D → 4 ≤ divDeg D := by
  intro D hEff hPos
  apply Classical.byContradiction; intro hlt
  obtain ⟨D0, hEff0, hDeg0, hPos0⟩ := posRank_deg_le3_to_eq3 (by omega : 0 < n) G D hEff hPos (by omega)
  let addChip (w : Fin n) : Fin n → Int := fun v => D0 v + if v = w then 1 else 0
  have hAdd : ∀ w : Fin n, LinEquiv G (addChip w) F := fun w => by
    apply hUnique (addChip w)
    · intro v; dsimp only [addChip]; have := hEff0 v; split <;> omega
    · unfold divDeg; dsimp only [addChip]
      rw [sumFinInt_add, sumFinInt_single]; exact by unfold divDeg at hDeg0; omega
    · intro q
      obtain ⟨E, ⟨f, hf⟩, hEffE, hqE⟩ := hPos0 q
      refine ⟨fun v => E v + if v = w then 1 else 0, ⟨f, fun v => ?_⟩,
              fun v => by dsimp only; have := hEffE v; split <;> omega,
              by dsimp only; split <;> omega⟩
      dsimp only [addChip]; have := hf v; omega
  have h01 : LinEquiv G (addChip ⟨0, by omega⟩) (addChip ⟨1, by omega⟩) :=
    (hAdd ⟨0, by omega⟩).trans (hAdd ⟨1, by omega⟩).symm
  have hdvd := harmonic_char_invariant G χ M hHarm h01
  have hEval : ∀ w : Fin n, evalChar χ (addChip w) = evalChar χ D0 + χ w := fun w => by
    unfold evalChar; dsimp only [addChip]
    have hpt : ∀ v : Fin n, (D0 v + if v = w then 1 else 0) * χ v = D0 v * χ v + if v = w then χ w else 0 := by
      intro v; by_cases h : v = w <;> simp [h, Int.add_mul]
    rw [sumFinInt_congr hpt, sumFinInt_add, sumFinInt_single]
  rw [hEval ⟨0, by omega⟩, hEval ⟨1, by omega⟩] at hdvd
  have hsub : evalChar χ D0 + χ ⟨0, by omega⟩ - (evalChar χ D0 + χ ⟨1, by omega⟩) =
      χ ⟨0, by omega⟩ - χ ⟨1, by omega⟩ := by omega
  rw [hsub] at hdvd
  exact hSep hdvd

/-- Transport `HasPosRank` along an involutive swap automorphism `swapFin a b`. -/
theorem swap_hasPosRank {n : Nat} (G : SimpleGraph n) (a b : Nat) (ha : a < n) (hb : b < n)
    (hAdj : ∀ u v : Fin n, G.adj u v = G.adj (swapFin a b ha hb u) (swapFin a b ha hb v))
    (c0 c1 c2 c3 : Fin n) (hPos : HasPosRank G (div4 n c0.val c1.val c2.val c3.val)) :
    HasPosRank G (div4 n (swapFin a b ha hb c0).val (swapFin a b ha hb c1).val
                         (swapFin a b ha hb c2).val (swapFin a b ha hb c3).val) := by
  let σ := swapFin a b ha hb
  have hInv : ∀ v, σ (σ v) = v := swapFin_invol a b ha hb
  apply iso_hasPosRank σ σ hInv hInv hAdj
  have heq : (fun u => div4 n (σ c0).val (σ c1).val (σ c2).val (σ c3).val (σ u)) =
      div4 n c0.val c1.val c2.val c3.val := by
    funext u
    rw [div4_eq_listCount (σ c0) (σ c1) (σ c2) (σ c3), div4_eq_listCount c0 c1 c2 c3]
    simp only [listCountInt]
    have e : ∀ x : Fin n, (σ u = σ x) ↔ (u = x) :=
      fun x => ⟨fun h => by rw [← hInv u, ← hInv x, h], fun h => by rw [h]⟩
    simp only [e]
  rwa [heq]

theorem extract_nondiv_pair {n : Nat} (G : SimpleGraph n)
    (w a b : Fin n) (hwa : w ≠ a) (hwb : w ≠ b)
    (hAdj : ∀ u v : Fin n, G.adj u v = G.adj (swapFin a.val b.val a.isLt b.isLt u) (swapFin a.val b.val a.isLt b.isLt v))
    (χ : Fin n → Int) (M : Int) (hHarm : IsHarmonicMod G M χ)
    (hSupp : ∀ v : Fin n, v ≠ a → v ≠ b → χ v = 0)
    {D : Fin n → Int} (hDeg : divDeg D = 4) (hPos : HasPosRank G D)
    (hndvd : ¬ M ∣ evalChar χ D) :
    ∃ u1 u2 : Nat, u1 ≤ u2 ∧ u2 < n ∧ HasPosRank G (div4 n w.val a.val u1 u2) := by
  obtain ⟨E, hEq, hEffE, hEw⟩ := hPos w
  have hDegE : divDeg E = 4 := by rw [hEq.divDeg_eq, hDeg]
  have hPosE : HasPosRank G E := hEq.hasPosRank_iff.mp hPos
  have hndvdE : ¬ M ∣ evalChar χ E := by
    intro hd
    have hinv := harmonic_char_invariant G χ M hHarm hEq
    have hsum := Int.dvd_add hinv hd
    exact hndvd (by rwa [show evalChar χ D - evalChar χ E + evalChar χ E = evalChar χ D by omega] at hsum)
  obtain ⟨x1, x2, x3, hL⟩ := effective_deg4_at hEffE hDegE hEw
  have hHit : x1 = a ∨ x1 = b ∨ x2 = a ∨ x2 = b ∨ x3 = a ∨ x3 = b := by
    apply Classical.byContradiction; intro hno
    have h1a : x1 ≠ a := fun h => hno (Or.inl h)
    have h1b : x1 ≠ b := fun h => hno (Or.inr (Or.inl h))
    have h2a : x2 ≠ a := fun h => hno (Or.inr (Or.inr (Or.inl h)))
    have h2b : x2 ≠ b := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inl h))))
    have h3a : x3 ≠ a := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    have h3b : x3 ≠ b := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    apply hndvdE
    rw [evalChar_of_listCount χ E [w, x1, x2, x3] hL]
    simp only [listSumBy, Int.add_zero]
    rw [hSupp w hwa hwb, hSupp x1 h1a h1b, hSupp x2 h2a h2b, hSupp x3 h3a h3b]
    exact ⟨0, by omega⟩
  have mkOrd : ∀ p q : Fin n, HasPosRank G (div4 n w.val a.val p.val q.val) →
      ∃ u1 u2 : Nat, u1 ≤ u2 ∧ u2 < n ∧ HasPosRank G (div4 n w.val a.val u1 u2) := by
    intro p q hp
    by_cases hle : p.val ≤ q.val
    · exact ⟨p.val, q.val, hle, q.isLt, hp⟩
    · refine ⟨q.val, p.val, by omega, p.isLt, ?_⟩
      have hsame : div4 n w.val a.val q.val p.val = div4 n w.val a.val p.val q.val := by
        funext v; unfold div4 cnt4; omega
      rwa [hsame]
  have hSwapW : swapFin a.val b.val a.isLt b.isLt w = w := by
    unfold swapFin
    rw [ite_eq_right (fun h => hwa (Fin.ext h)), ite_eq_right (fun h => hwb (Fin.ext h))]
  have hSwapB : swapFin a.val b.val a.isLt b.isLt b = a := by
    unfold swapFin
    by_cases hab : b.val = a.val
    · rw [ite_eq_left hab]; exact Fin.ext hab
    · rw [ite_eq_right hab, ite_eq_left rfl]
  have mkSwap : ∀ p q : Fin n, HasPosRank G (div4 n w.val b.val p.val q.val) →
      ∃ u1 u2 : Nat, u1 ≤ u2 ∧ u2 < n ∧ HasPosRank G (div4 n w.val a.val u1 u2) := by
    intro p q hp
    have hp' := swap_hasPosRank G a.val b.val a.isLt b.isLt hAdj w b p q hp
    rw [hSwapW, hSwapB] at hp'
    exact mkOrd _ _ hp'
  have hFromPerm : ∀ y1 y2 y3 : Fin n, (∀ v, E v = listCountInt v [w, y1, y2, y3]) →
      y1 = a ∨ y1 = b →
      ∃ u1 u2 : Nat, u1 ≤ u2 ∧ u2 < n ∧ HasPosRank G (div4 n w.val a.val u1 u2) := by
    intro y1 y2 y3 hLy hy
    have hEeq : E = div4 n w.val y1.val y2.val y3.val := by
      funext v; rw [hLy v, div4_eq_listCount w y1 y2 y3]
    rw [hEeq] at hPosE
    rcases hy with rfl | rfl
    · exact mkOrd y2 y3 hPosE
    · exact mkSwap y2 y3 hPosE
  rcases hHit with h | h | h | h | h | h
  · exact hFromPerm x1 x2 x3 hL (Or.inl h)
  · exact hFromPerm x1 x2 x3 hL (Or.inr h)
  · exact hFromPerm x2 x1 x3 (fun v => by rw [hL v]; simp only [listCountInt]; omega) (Or.inl h)
  · exact hFromPerm x2 x1 x3 (fun v => by rw [hL v]; simp only [listCountInt]; omega) (Or.inr h)
  · exact hFromPerm x3 x1 x2 (fun v => by rw [hL v]; simp only [listCountInt]; omega) (Or.inl h)
  · exact hFromPerm x3 x1 x2 (fun v => by rw [hL v]; simp only [listCountInt]; omega) (Or.inr h)

/-- Two disjoint non-divisible twin/diamond characters reduce `HasPosRank G D` (deg 4) through
a disjoint vertex `w` to `n` single-parameter divisors `div4 n w a1 a2 u`. -/
theorem extract_two_nondiv {n : Nat} (G : SimpleGraph n)
    (w a1 b1 a2 b2 : Fin n)
    (hdisj : w ≠ a1 ∧ w ≠ b1 ∧ w ≠ a2 ∧ w ≠ b2 ∧ a1 ≠ a2 ∧ a1 ≠ b2 ∧ b1 ≠ a2 ∧ b1 ≠ b2)
    (hAdj1 : ∀ u v : Fin n, G.adj u v = G.adj (swapFin a1.val b1.val a1.isLt b1.isLt u) (swapFin a1.val b1.val a1.isLt b1.isLt v))
    (hAdj2 : ∀ u v : Fin n, G.adj u v = G.adj (swapFin a2.val b2.val a2.isLt b2.isLt u) (swapFin a2.val b2.val a2.isLt b2.isLt v))
    (χ1 χ2 : Fin n → Int) (M1 M2 : Int)
    (hHarm1 : IsHarmonicMod G M1 χ1) (hHarm2 : IsHarmonicMod G M2 χ2)
    (hSupp1 : ∀ v : Fin n, v ≠ a1 → v ≠ b1 → χ1 v = 0)
    (hSupp2 : ∀ v : Fin n, v ≠ a2 → v ≠ b2 → χ2 v = 0)
    {D : Fin n → Int} (hDeg : divDeg D = 4) (hPos : HasPosRank G D)
    (hn1 : ¬ M1 ∣ evalChar χ1 D) (hn2 : ¬ M2 ∣ evalChar χ2 D) :
    ∃ u : Nat, u < n ∧ HasPosRank G (div4 n w.val a1.val a2.val u) := by
  obtain ⟨E, hEq, hEffE, hEw⟩ := hPos w
  have hDegE : divDeg E = 4 := by rw [hEq.divDeg_eq, hDeg]
  have hPosE : HasPosRank G E := hEq.hasPosRank_iff.mp hPos
  have hn1E : ¬ M1 ∣ evalChar χ1 E := fun hd =>
    hn1 (by have h := Int.dvd_add (harmonic_char_invariant G χ1 M1 hHarm1 hEq) hd
            rwa [show evalChar χ1 D - evalChar χ1 E + evalChar χ1 E = evalChar χ1 D by omega] at h)
  have hn2E : ¬ M2 ∣ evalChar χ2 E := fun hd =>
    hn2 (by have h := Int.dvd_add (harmonic_char_invariant G χ2 M2 hHarm2 hEq) hd
            rwa [show evalChar χ2 D - evalChar χ2 E + evalChar χ2 E = evalChar χ2 D by omega] at h)
  obtain ⟨x1, x2, x3, hL⟩ := effective_deg4_at hEffE hDegE hEw
  have hitOf : ∀ (a b : Fin n) (χ : Fin n → Int) (M : Int),
      w ≠ a → w ≠ b → (∀ v, v ≠ a → v ≠ b → χ v = 0) → ¬ M ∣ evalChar χ E →
      (x1 = a ∨ x1 = b) ∨ (x2 = a ∨ x2 = b) ∨ (x3 = a ∨ x3 = b) := by
    intro a b χ M hwa hwb hS hnd
    apply Classical.byContradiction; intro hno
    apply hnd; rw [evalChar_of_listCount χ E [w, x1, x2, x3] hL]; simp only [listSumBy, Int.add_zero]
    rw [hS w hwa hwb,
        hS x1 (fun h => hno (Or.inl (Or.inl h))) (fun h => hno (Or.inl (Or.inr h))),
        hS x2 (fun h => hno (Or.inr (Or.inl (Or.inl h)))) (fun h => hno (Or.inr (Or.inl (Or.inr h)))),
        hS x3 (fun h => hno (Or.inr (Or.inr (Or.inl h)))) (fun h => hno (Or.inr (Or.inr (Or.inr h))))]
    exact ⟨0, by omega⟩
  have h1 := hitOf a1 b1 χ1 M1 hdisj.1 hdisj.2.1 hSupp1 hn1E
  have h2 := hitOf a2 b2 χ2 M2 hdisj.2.2.1 hdisj.2.2.2.1 hSupp2 hn2E
  have hFin : ∀ p q r : Fin n, (∀ v, E v = listCountInt v [w, p, q, r]) →
      (p = a1 ∨ p = b1) → (q = a2 ∨ q = b2) →
      ∃ u : Nat, u < n ∧ HasPosRank G (div4 n w.val a1.val a2.val u) := by
    intro p q r hLp hp hq
    have hEeq : E = div4 n w.val p.val q.val r.val := by funext v; rw [hLp v, div4_eq_listCount]
    rw [hEeq] at hPosE
    have hFix1 : ∀ z : Fin n, z ≠ a1 → z ≠ b1 → swapFin a1.val b1.val a1.isLt b1.isLt z = z := fun z hza hzb => by
      unfold swapFin; rw [ite_eq_right (fun h => hza (Fin.ext h)), ite_eq_right (fun h => hzb (Fin.ext h))]
    have hFix2 : ∀ z : Fin n, z ≠ a2 → z ≠ b2 → swapFin a2.val b2.val a2.isLt b2.isLt z = z := fun z hza hzb => by
      unfold swapFin; rw [ite_eq_right (fun h => hza (Fin.ext h)), ite_eq_right (fun h => hzb (Fin.ext h))]
    have hSw1 : swapFin a1.val b1.val a1.isLt b1.isLt b1 = a1 := by
      unfold swapFin; by_cases h : b1.val = a1.val
      · rw [ite_eq_left h]; exact Fin.ext h
      · rw [ite_eq_right h, ite_eq_left rfl]
    have hSw2 : swapFin a2.val b2.val a2.isLt b2.isLt b2 = a2 := by
      unfold swapFin; by_cases h : b2.val = a2.val
      · rw [ite_eq_left h]; exact Fin.ext h
      · rw [ite_eq_right h, ite_eq_left rfl]
    -- Step 1: normalize p -> a1 (preserving w and q)
    have hNorm1 : ∃ r1 : Fin n, HasPosRank G (div4 n w.val a1.val q.val r1.val) := by
      rcases hp with hpeq | hpeq
      · rw [hpeq] at hPosE; exact ⟨r, hPosE⟩
      · rw [hpeq] at hPosE
        have hp' := swap_hasPosRank G a1.val b1.val a1.isLt b1.isLt hAdj1 w b1 q r hPosE
        have hqfix : swapFin a1.val b1.val a1.isLt b1.isLt q = q := by
          rcases hq with hqeq | hqeq
          · rw [hqeq]; exact hFix1 a2 hdisj.2.2.2.2.1.symm hdisj.2.2.2.2.2.2.1.symm
          · rw [hqeq]; exact hFix1 b2 hdisj.2.2.2.2.2.1.symm hdisj.2.2.2.2.2.2.2.symm
        rw [hFix1 w hdisj.1 hdisj.2.1, hSw1, hqfix] at hp'
        exact ⟨_, hp'⟩
    obtain ⟨r1, hr1⟩ := hNorm1
    -- Step 2: normalize q -> a2 (preserving w and a1)
    rcases hq with hqeq | hqeq
    · rw [hqeq] at hr1; exact ⟨r1.val, r1.isLt, hr1⟩
    · rw [hqeq] at hr1
      have hp' := swap_hasPosRank G a2.val b2.val a2.isLt b2.isLt hAdj2 w a1 b2 r1 hr1
      rw [hFix2 w hdisj.2.2.1 hdisj.2.2.2.1, hFix2 a1 hdisj.2.2.2.2.1 hdisj.2.2.2.2.2.1, hSw2] at hp'
      exact ⟨_, (swapFin a2.val b2.val a2.isLt b2.isLt r1).isLt, hp'⟩
  have hNeq : ∀ z : Fin n, (z = a1 ∨ z = b1) → (z = a2 ∨ z = b2) → False := by
    intro z h1z h2z
    rcases h1z with rfl | rfl <;> rcases h2z with h | h <;>
      first | exact hdisj.2.2.2.2.1 h | exact hdisj.2.2.2.2.2.1 h | exact hdisj.2.2.2.2.2.2.1 h | exact hdisj.2.2.2.2.2.2.2 h
  rcases h1 with p1 | p2 | p3 <;> rcases h2 with q1 | q2 | q3
  · exact absurd q1 (hNeq x1 p1)
  · exact hFin x1 x2 x3 hL p1 q2
  · exact hFin x1 x3 x2 (fun v => by rw [hL v]; simp only [listCountInt]; omega) p1 q3
  · exact hFin x2 x1 x3 (fun v => by rw [hL v]; simp only [listCountInt]; omega) p2 q1
  · exact absurd q2 (hNeq x2 p2)
  · exact hFin x2 x3 x1 (fun v => by rw [hL v]; simp only [listCountInt]; omega) p2 q3
  · exact hFin x3 x1 x2 (fun v => by rw [hL v]; simp only [listCountInt]; omega) p3 q1
  · exact hFin x3 x2 x1 (fun v => by rw [hL v]; simp only [listCountInt]; omega) p3 q2
  · exact absurd q3 (hNeq x3 p3)

/-- When `4 ∣ J_j(D)` on diamond `j` (`x, y = base + 4*j + 1, +2`), applying `HasPosRank` at `x`
yields either `[x, x, x, x]` or `[x, y, u1, u2]` with `u1 ≤ u2` linearly equivalent to `D`. -/
theorem extract_diamond_div {n : Nat} (C : ChainCore) (k' j : Nat) (hn : n = C.base + 4 * (k' + 1))
    (hj : j < k' + 1) {D : Fin n → Int} (hDeg : divDeg D = 4)
    (hPos : HasPosRank (chainGraph C (k' + 1) n) D)
    (hJ : (4 : Int) ∣ evalChar (charJ C j) D) :
    let x := C.base + 4 * j + 1
    let y := C.base + 4 * j + 2
    HasPosRank (chainGraph C (k' + 1) n) (div4 n x x x x) ∨
    ∃ u1 u2 : Nat, u1 ≤ u2 ∧ u2 < n ∧
      LinEquiv (chainGraph C (k' + 1) n) D (div4 n x y u1 u2) ∧
      HasPosRank (chainGraph C (k' + 1) n) (div4 n x y u1 u2) := by
  let G := chainGraph C (k' + 1) n
  let xF : Fin n := ⟨C.base + 4 * j + 1, by omega⟩
  let yF : Fin n := ⟨C.base + 4 * j + 2, by omega⟩
  obtain ⟨E, hEq, hEffE, hEx⟩ := hPos xF
  have hDegE : divDeg E = 4 := by rw [hEq.divDeg_eq, hDeg]
  have hPosE : HasPosRank G E := hEq.hasPosRank_iff.mp hPos
  have hJE : (4 : Int) ∣ evalChar (charJ C j) E := by
    have hinv := harmonic_char_invariant G (charJ C j) 4 (charJ_harmonic C k' n hn j hj) hEq
    have hsub := Int.dvd_sub hJ hinv
    rwa [show evalChar (charJ C j) D - (evalChar (charJ C j) D - evalChar (charJ C j) E) =
      evalChar (charJ C j) E by omega] at hsub
  obtain ⟨a, b, c, hL⟩ := effective_deg4_at hEffE hDegE hEx
  rw [evalChar_of_listCount _ _ _ hL] at hJE; simp only [listSumBy, Int.add_zero] at hJE
  have hjx : charJ C j xF = 1 := (charJ_eq_one_iff C j xF).mpr rfl
  have mkPair : ∀ p q : Fin n, (∀ v, E v = listCountInt v [xF, yF, p, q]) →
      ∃ u1 u2 : Nat, u1 ≤ u2 ∧ u2 < n ∧ LinEquiv G D (div4 n xF.val yF.val u1 u2) ∧
        HasPosRank G (div4 n xF.val yF.val u1 u2) := by
    intro p q hLp
    have hEeq : E = div4 n xF.val yF.val p.val q.val := by funext v; rw [hLp v, div4_eq_listCount]
    rw [hEeq] at hEq hPosE
    by_cases hle : p.val ≤ q.val
    · exact ⟨p.val, q.val, hle, q.isLt, hEq, hPosE⟩
    · have hsame : div4 n xF.val yF.val q.val p.val = div4 n xF.val yF.val p.val q.val := by
        funext v; unfold div4 cnt4; omega
      rw [← hsame] at hEq hPosE
      exact ⟨q.val, p.val, by omega, p.isLt, hEq, hPosE⟩
  rcases charJ_bounds C j a with ha | ha | ha <;>
  rcases charJ_bounds C j b with hb | hb | hb <;>
  rcases charJ_bounds C j c with hc | hc | hc
  · left
    have h1 : a = xF := Fin.ext ((charJ_eq_one_iff C j a).mp ha)
    have h2 : b = xF := Fin.ext ((charJ_eq_one_iff C j b).mp hb)
    have h3 : c = xF := Fin.ext ((charJ_eq_one_iff C j c).mp hc)
    subst h1 h2 h3
    have hEeq : E = div4 n xF.val xF.val xF.val xF.val := by funext v; rw [hL v, div4_eq_listCount]
    rwa [← hEeq]
  · right; have hy : c = yF := Fin.ext ((charJ_eq_neg_one_iff C j c).mp hc); subst hy
    exact mkPair a b (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · rw [hjx, ha, hb, hc] at hJE; obtain ⟨q, hq⟩ := hJE; omega
  · right; have hy : b = yF := Fin.ext ((charJ_eq_neg_one_iff C j b).mp hb); subst hy
    exact mkPair a c (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · right; have hy : b = yF := Fin.ext ((charJ_eq_neg_one_iff C j b).mp hb); subst hy
    exact mkPair a c (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · right; have hy : b = yF := Fin.ext ((charJ_eq_neg_one_iff C j b).mp hb); subst hy
    exact mkPair a c (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · rw [hjx, ha, hb, hc] at hJE; obtain ⟨q, hq⟩ := hJE; omega
  · right; have hy : c = yF := Fin.ext ((charJ_eq_neg_one_iff C j c).mp hc); subst hy
    exact mkPair a b (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · rw [hjx, ha, hb, hc] at hJE; obtain ⟨q, hq⟩ := hJE; omega
  · right; have hy : a = yF := Fin.ext ((charJ_eq_neg_one_iff C j a).mp ha); subst hy
    exact mkPair b c hL
  · right; have hy : a = yF := Fin.ext ((charJ_eq_neg_one_iff C j a).mp ha); subst hy
    exact mkPair b c hL
  · right; have hy : a = yF := Fin.ext ((charJ_eq_neg_one_iff C j a).mp ha); subst hy
    exact mkPair b c hL
  · right; have hy : a = yF := Fin.ext ((charJ_eq_neg_one_iff C j a).mp ha); subst hy
    exact mkPair b c hL
  · right; have hy : a = yF := Fin.ext ((charJ_eq_neg_one_iff C j a).mp ha); subst hy
    exact mkPair b c hL
  · right; have hy : a = yF := Fin.ext ((charJ_eq_neg_one_iff C j a).mp ha); subst hy
    exact mkPair b c hL
  · right; have hy : a = yF := Fin.ext ((charJ_eq_neg_one_iff C j a).mp ha); subst hy
    exact mkPair b c hL
  · right; have hy : a = yF := Fin.ext ((charJ_eq_neg_one_iff C j a).mp ha); subst hy
    exact mkPair b c hL
  · right; have hy : a = yF := Fin.ext ((charJ_eq_neg_one_iff C j a).mp ha); subst hy
    exact mkPair b c hL
  · rw [hjx, ha, hb, hc] at hJE; obtain ⟨q, hq⟩ := hJE; omega
  · right; have hy : c = yF := Fin.ext ((charJ_eq_neg_one_iff C j c).mp hc); subst hy
    exact mkPair a b (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · rw [hjx, ha, hb, hc] at hJE; obtain ⟨q, hq⟩ := hJE; omega
  · right; have hy : b = yF := Fin.ext ((charJ_eq_neg_one_iff C j b).mp hb); subst hy
    exact mkPair a c (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · right; have hy : b = yF := Fin.ext ((charJ_eq_neg_one_iff C j b).mp hb); subst hy
    exact mkPair a c (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · right; have hy : b = yF := Fin.ext ((charJ_eq_neg_one_iff C j b).mp hb); subst hy
    exact mkPair a c (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · rw [hjx, ha, hb, hc] at hJE; obtain ⟨q, hq⟩ := hJE; omega
  · right; have hy : c = yF := Fin.ext ((charJ_eq_neg_one_iff C j c).mp hc); subst hy
    exact mkPair a b (fun v => by rw [hL v]; simp only [listCountInt]; omega)
  · rw [hjx, ha, hb, hc] at hJE; obtain ⟨q, hq⟩ := hJE; omega

/-- If `4 ∣ J_j(D)` AND `¬ M' ∣ χ'(D)` (where `χ'` is supported on a disjoint swappable pair `{a', b'}`),
then `HasPosRank` yields a 1-parameter divisor `div4 n x_j y_j a' u`! -/
theorem extract_diamond_nondiv {n : Nat} (C : ChainCore) (k' j : Nat) (hn : n = C.base + 4 * (k' + 1))
    (hj : j < k' + 1) (a' b' : Fin n)
    (hdisj : a'.val ≠ C.base + 4 * j + 1 ∧ a'.val ≠ C.base + 4 * j + 2 ∧
             b'.val ≠ C.base + 4 * j + 1 ∧ b'.val ≠ C.base + 4 * j + 2)
    (hAdj' : ∀ u v : Fin n, (chainGraph C (k' + 1) n).adj u v =
      (chainGraph C (k' + 1) n).adj (swapFin a'.val b'.val a'.isLt b'.isLt u) (swapFin a'.val b'.val a'.isLt b'.isLt v))
    (χ' : Fin n → Int) (M' : Int) (hHarm' : IsHarmonicMod (chainGraph C (k' + 1) n) M' χ')
    (hSupp' : ∀ v : Fin n, v ≠ a' → v ≠ b' → χ' v = 0)
    {D : Fin n → Int} (hDeg : divDeg D = 4) (hPos : HasPosRank (chainGraph C (k' + 1) n) D)
    (hJ : (4 : Int) ∣ evalChar (charJ C j) D) (hndvd' : ¬ M' ∣ evalChar χ' D)
    (hKill4x : ¬ HasPosRank (chainGraph C (k' + 1) n) (div4 n (C.base + 4 * j + 1) (C.base + 4 * j + 1) (C.base + 4 * j + 1) (C.base + 4 * j + 1))) :
    ∃ u : Nat, u < n ∧ HasPosRank (chainGraph C (k' + 1) n) (div4 n (C.base + 4 * j + 1) (C.base + 4 * j + 2) a'.val u) := by
  let G := chainGraph C (k' + 1) n
  let xF : Fin n := ⟨C.base + 4 * j + 1, by omega⟩
  let yF : Fin n := ⟨C.base + 4 * j + 2, by omega⟩
  rcases extract_diamond_div C k' j hn hj hDeg hPos hJ with h4x | ⟨u1, u2, _, hu2, hEq, hPosE⟩
  · exact absurd h4x hKill4x
  · let fu1 : Fin n := ⟨u1, by omega⟩
    let fu2 : Fin n := ⟨u2, hu2⟩
    have hndvdE : ¬ M' ∣ evalChar χ' (div4 n xF.val yF.val fu1.val fu2.val) := fun hd =>
      hndvd' (by have h := Int.dvd_add (harmonic_char_invariant G χ' M' hHarm' hEq) hd
                 rwa [show evalChar χ' D - evalChar χ' (div4 n xF.val yF.val fu1.val fu2.val) +
                   evalChar χ' (div4 n xF.val yF.val fu1.val fu2.val) = evalChar χ' D by omega] at h)
    have hHit : fu1 = a' ∨ fu1 = b' ∨ fu2 = a' ∨ fu2 = b' := by
      apply Classical.byContradiction; intro hno
      apply hndvdE
      rw [div4_eq_listCount xF yF fu1 fu2, evalChar_of_listCount χ' _ [xF, yF, fu1, fu2] (fun _ => rfl)]
      simp only [listSumBy, Int.add_zero]
      rw [hSupp' xF (fun h => hdisj.1 (congrArg Fin.val h).symm) (fun h => hdisj.2.2.1 (congrArg Fin.val h).symm),
          hSupp' yF (fun h => hdisj.2.1 (congrArg Fin.val h).symm) (fun h => hdisj.2.2.2 (congrArg Fin.val h).symm),
          hSupp' fu1 (fun h => hno (Or.inl h)) (fun h => hno (Or.inr (Or.inl h))),
          hSupp' fu2 (fun h => hno (Or.inr (Or.inr (Or.inl h)))) (fun h => hno (Or.inr (Or.inr (Or.inr h))))]
      exact ⟨0, by omega⟩
    have hFix : ∀ z : Fin n, z.val ≠ a'.val → z.val ≠ b'.val → swapFin a'.val b'.val a'.isLt b'.isLt z = z := fun z h1 h2 => by
      unfold swapFin; rw [ite_eq_right h1, ite_eq_right h2]
    have hSw : swapFin a'.val b'.val a'.isLt b'.isLt b' = a' := by
      unfold swapFin; by_cases h : b'.val = a'.val
      · rw [ite_eq_left h]; exact Fin.ext h
      · rw [ite_eq_right h, ite_eq_left rfl]
    have hSwapComm : ∀ p q : Fin n, HasPosRank G (div4 n xF.val yF.val p.val q.val) →
        HasPosRank G (div4 n xF.val yF.val q.val p.val) := fun p q hp => by
      have heq : div4 n xF.val yF.val q.val p.val = div4 n xF.val yF.val p.val q.val := by
        funext v; unfold div4 cnt4; omega
      rwa [heq]
    have hMkB : ∀ q : Fin n, HasPosRank G (div4 n xF.val yF.val b'.val q.val) →
        ∃ u : Nat, u < n ∧ HasPosRank G (div4 n xF.val yF.val a'.val u) := fun q hp => by
      have hp' := swap_hasPosRank G a'.val b'.val a'.isLt b'.isLt hAdj' xF yF b' q hp
      rw [hFix xF hdisj.1.symm hdisj.2.2.1.symm, hFix yF hdisj.2.1.symm hdisj.2.2.2.symm, hSw] at hp'
      exact ⟨_, (swapFin a'.val b'.val a'.isLt b'.isLt q).isLt, hp'⟩
    rcases hHit with h | h | h | h
    · have hv : u1 = a'.val := congrArg Fin.val h; rw [hv] at hPosE; exact ⟨fu2.val, fu2.isLt, hPosE⟩
    · have hv : u1 = b'.val := congrArg Fin.val h; rw [hv] at hPosE; exact hMkB fu2 hPosE
    · have hp := hSwapComm fu1 fu2 hPosE; have hv : u2 = a'.val := congrArg Fin.val h; dsimp only [fu2] at hp; rw [hv] at hp; exact ⟨fu1.val, fu1.isLt, hp⟩
    · have hp := hSwapComm fu1 fu2 hPosE; have hv : u2 = b'.val := congrArg Fin.val h; dsimp only [fu2] at hp; rw [hv] at hp; exact hMkB fu1 hp

/-- Extraction for `3 ∣ haX(D)` on twins `{3, 4}` (for `X_0..X_3`): applying `HasPosRank` at `3`
yields either `[3, 3, 3, u]` or `[3, 4, u1, u2]` with `u1 ≤ u2` linearly equivalent to `D`. -/
theorem extract_twin3_div {n : Nat} (hn : 5 ≤ n) (G : SimpleGraph n)
    (hHarm : IsHarmonicMod G 3 (fun v => haX v.val))
    {D : Fin n → Int} (hDeg : divDeg D = 4) (hPos : HasPosRank G D)
    (h3 : (3 : Int) ∣ evalChar (fun v => haX v.val) D) :
    (∃ u : Nat, u < n ∧ LinEquiv G D (div4 n 3 3 3 u) ∧ HasPosRank G (div4 n 3 3 3 u)) ∨
    (∃ u1 u2 : Nat, u1 ≤ u2 ∧ u2 < n ∧ LinEquiv G D (div4 n 3 4 u1 u2) ∧ HasPosRank G (div4 n 3 4 u1 u2)) := by
  let v3 : Fin n := ⟨3, by omega⟩
  let v4 : Fin n := ⟨4, by omega⟩
  obtain ⟨E, hEq, hEffE, hE3⟩ := hPos v3
  have hDegE : divDeg E = 4 := by rw [hEq.divDeg_eq, hDeg]
  have hPosE : HasPosRank G E := hEq.hasPosRank_iff.mp hPos
  have h3E : (3 : Int) ∣ evalChar (fun v => haX v.val) E := by
    have hinv := harmonic_char_invariant G (fun v => haX v.val) 3 hHarm hEq
    have hsub := Int.dvd_sub h3 hinv
    rwa [show evalChar (fun v => haX v.val) D - (evalChar (fun v => haX v.val) D - evalChar (fun v => haX v.val) E) =
      evalChar (fun v => haX v.val) E by omega] at hsub
  obtain ⟨a, b, c, hL⟩ := effective_deg4_at hEffE hDegE hE3
  rw [evalChar_of_listCount _ _ _ hL] at h3E; simp only [listSumBy, Int.add_zero] at h3E
  have hha : ∀ x : Fin n, (x = v3 ∧ haX x.val = 1) ∨ (x = v4 ∧ haX x.val = 2) ∨ (x ≠ v3 ∧ x ≠ v4 ∧ haX x.val = 0) := by
    intro x; unfold haX
    by_cases h1 : x.val = 3
    · left; exact ⟨Fin.ext h1, by rw [ite_eq_left h1]⟩
    · by_cases h2 : x.val = 4
      · right; left; exact ⟨Fin.ext h2, by rw [ite_eq_right h1, ite_eq_left h2]⟩
      · right; right; exact ⟨fun h => h1 (congrArg Fin.val h), fun h => h2 (congrArg Fin.val h), by rw [ite_eq_right h1, ite_eq_right h2]⟩
  have hv3 : haX v3.val = 1 := rfl
  have mk333 : ∀ p : Fin n, (∀ v, E v = listCountInt v [v3, v3, v3, p]) →
      (∃ u : Nat, u < n ∧ LinEquiv G D (div4 n 3 3 3 u) ∧ HasPosRank G (div4 n 3 3 3 u)) := by
    intro p hLp
    have hEeq : E = div4 n 3 3 3 p.val := by funext v; rw [hLp v, div4_eq_listCount v3 v3 v3 p]
    rw [hEeq] at hEq hPosE; exact ⟨p.val, p.isLt, hEq, hPosE⟩
  have mk34 : ∀ p q : Fin n, (∀ v, E v = listCountInt v [v3, v4, p, q]) →
      (∃ u1 u2 : Nat, u1 ≤ u2 ∧ u2 < n ∧ LinEquiv G D (div4 n 3 4 u1 u2) ∧ HasPosRank G (div4 n 3 4 u1 u2)) := by
    intro p q hLp
    have hEeq : E = div4 n 3 4 p.val q.val := by funext v; rw [hLp v, div4_eq_listCount v3 v4 p q]
    rw [hEeq] at hEq hPosE
    by_cases hle : p.val ≤ q.val
    · exact ⟨p.val, q.val, hle, q.isLt, hEq, hPosE⟩
    · have hsame : div4 n 3 4 q.val p.val = div4 n 3 4 p.val q.val := by funext v; unfold div4 cnt4; omega
      rw [← hsame] at hEq hPosE
      exact ⟨q.val, p.val, by omega, p.isLt, hEq, hPosE⟩
  rcases hha a with ⟨ha_eq, ha⟩ | ⟨ha_eq, ha⟩ | ⟨_, _, ha⟩ <;>
  rcases hha b with ⟨hb_eq, hb⟩ | ⟨hb_eq, hb⟩ | ⟨_, _, hb⟩ <;>
  rcases hha c with ⟨hc_eq, hc⟩ | ⟨hc_eq, hc⟩ | ⟨_, _, hc⟩ <;>
  first
  | (rw [hv3, ha, hb, hc] at h3E; obtain ⟨q, hq⟩ := h3E; omega)
  | (have h1 : a = v3 := ha_eq; have h2 : b = v3 := hb_eq; exact Or.inl (mk333 c (fun v => by rw [hL v, h1, h2])))
  | (have h1 : a = v3 := ha_eq; have h2 : c = v3 := hc_eq; exact Or.inl (mk333 b (fun v => by rw [hL v, h1, h2]; simp only [listCountInt]; omega)))
  | (have h1 : b = v3 := hb_eq; have h2 : c = v3 := hc_eq; exact Or.inl (mk333 a (fun v => by rw [hL v, h1, h2]; simp only [listCountInt]; omega)))
  | (have h1 : a = v4 := ha_eq; exact Or.inr (mk34 b c (fun v => by rw [hL v, h1])))
  | (have h1 : b = v4 := hb_eq; exact Or.inr (mk34 a c (fun v => by rw [hL v, h1]; simp only [listCountInt]; omega)))
  | (have h1 : c = v4 := hc_eq; exact Or.inr (mk34 a b (fun v => by rw [hL v, h1]; simp only [listCountInt]; omega)))

/-- Generic Step B: once every effective degree-4 positive-rank divisor on `G` is equivalent to `F`,
any 0/1 degree-4 divisor `D = {u1 < u2 < u3 < u4}` must match `F` on every harmonic character. -/
theorem mfgon_ge_5_from_unique {n : Nat} (_hn : 2 ≤ n) (G : SimpleGraph n)
    (F : Fin n → Int)
    (hUnique : ∀ D : Fin n → Int, IsEffective D → divDeg D = 4 → HasPosRank G D → LinEquiv G D F)
    (hGon4 : ∀ D : Fin n → Int, IsEffective D → HasPosRank G D → 4 ≤ divDeg D)
    (hNoMF : ∀ u1 u2 u3 u4 : Fin n, u1.val < u2.val → u2.val < u3.val → u3.val < u4.val →
      LinEquiv G (div4 n u1.val u2.val u3.val u4.val) F →
      HasPosRank G (div4 n u1.val u2.val u3.val u4.val) → False) :
    ∀ D : Fin n → Int, IsMultFree D → HasPosRank G D → 5 ≤ divDeg D := by
  intro D hMF hPos
  have hge4 := hGon4 D hMF.isEffective hPos
  apply Classical.byContradiction; intro hlt
  have hDeg : divDeg D = 4 := by omega
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hLD⟩ := multFree_deg4_chips hMF hDeg
  -- Sort the 4 distinct Fin n vertices by `.val`!
  have hSort : ∃ u1 u2 u3 u4 : Fin n, u1.val < u2.val ∧ u2.val < u3.val ∧ u3.val < u4.val ∧
      D = div4 n u1.val u2.val u3.val u4.val := by
    have hP1 : ∃ a1 a2 : Fin n, a1.val < a2.val ∧ (∀ v, D v = listCountInt v [a1, a2, c, d]) ∧
        (a1 = a ∧ a2 = b ∨ a1 = b ∧ a2 = a) := by
      by_cases h : a.val < b.val
      · exact ⟨a, b, h, hLD, Or.inl ⟨rfl, rfl⟩⟩
      · have hne : a.val ≠ b.val := fun hv => hab (Fin.ext hv)
        exact ⟨b, a, by omega, fun v => by rw [hLD v]; simp only [listCountInt]; omega, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨a1, a2, ha12, hLa, haEq⟩ := hP1
    have hP2 : ∃ b1 b2 : Fin n, b1.val < b2.val ∧ (∀ v, D v = listCountInt v [a1, a2, b1, b2]) ∧
        (b1 = c ∧ b2 = d ∨ b1 = d ∧ b2 = c) := by
      by_cases h : c.val < d.val
      · exact ⟨c, d, h, hLa, Or.inl ⟨rfl, rfl⟩⟩
      · have hne : c.val ≠ d.val := fun hv => hcd (Fin.ext hv)
        exact ⟨d, c, by omega, fun v => by rw [hLa v]; simp only [listCountInt]; omega, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨b1, b2, hb12, hLab, hbEq⟩ := hP2
    have hdisj : a1.val ≠ b1.val ∧ a1.val ≠ b2.val ∧ a2.val ≠ b1.val ∧ a2.val ≠ b2.val := by
      have f : ∀ x y : Fin n, x ≠ y → x.val ≠ y.val := fun x y h hv => h (Fin.ext hv)
      rcases haEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact ⟨f _ _ (by assumption), f _ _ (by assumption), f _ _ (by assumption), f _ _ (by assumption)⟩
    have mk : ∀ x1 x2 x3 x4 : Fin n, x1.val < x2.val → x2.val < x3.val → x3.val < x4.val →
        (∀ v, D v = listCountInt v [x1, x2, x3, x4]) →
        ∃ u1 u2 u3 u4 : Fin n, u1.val < u2.val ∧ u2.val < u3.val ∧ u3.val < u4.val ∧
          D = div4 n u1.val u2.val u3.val u4.val :=
      fun x1 x2 x3 x4 h1 h2 h3 hL => ⟨x1, x2, x3, x4, h1, h2, h3, by funext v; rw [hL v, div4_eq_listCount]⟩
    by_cases c1 : a1.val < b1.val
    · by_cases c2 : a2.val < b1.val
      · exact mk a1 a2 b1 b2 ha12 c2 hb12 hLab
      · by_cases c3 : a2.val < b2.val
        · exact mk a1 b1 a2 b2 c1 (by omega) c3 (fun v => by rw [hLab v]; simp only [listCountInt]; omega)
        · exact mk a1 b1 b2 a2 c1 hb12 (by omega) (fun v => by rw [hLab v]; simp only [listCountInt]; omega)
    · by_cases c2 : b2.val < a1.val
      · exact mk b1 b2 a1 a2 hb12 c2 ha12 (fun v => by rw [hLab v]; simp only [listCountInt]; omega)
      · by_cases c3 : b2.val < a2.val
        · exact mk b1 a1 b2 a2 (by omega) (by omega) c3 (fun v => by rw [hLab v]; simp only [listCountInt]; omega)
        · exact mk b1 a1 a2 b2 (by omega) ha12 (by omega) (fun v => by rw [hLab v]; simp only [listCountInt]; omega)
  obtain ⟨u1, u2, u3, u4, h12, h23, h34, hDeq⟩ := hSort
  rw [hDeq] at hPos
  exact hNoMF u1 u2 u3 u4 h12 h23 h34 (hUnique _ (div4_effective n _ _ _ _) (by rw [← hDeq]; exact hDeg) hPos) hPos

/-! ### Part 4: Concrete Adjacency Tables & Pure-Kernel Certificates for `W_0..W_2` and `X_0..X_3` -/

/-- Pure-`Nat` value function matching `ChainCharSpec.specG1` definitionally (`S.specG1 k' n v = specG1Val S k' v.val`). -/
def specG1Val (S : ChainCharSpec) (k' : Nat) (u : Nat) : Int :=
  let N := S.specN k'
  4 * S.specGVal k' u +
  N * (if u = S.core.base + 1 then 1 else if u = S.core.base + 2 then 3 else 0) +
  4 * N * (if u = S.core.p ∨ u = S.core.base ∨ u = S.core.base + 1 then 1 else 0)

/-- Pure-`Nat` value function for `HvX` on `X_0`. -/
def hvXVal (u : Nat) : Int :=
  if hu : u < 14 then HvX ⟨u, hu⟩ else 0

/-- Helper: inequality of `Fin n` literals from `Nat` inequality. -/
theorem finNe {n a b : Nat} {ha : a < n} {hb : b < n} (h : a ≠ b) : (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
  fun heq => h (congrArg Fin.val heq)

/-- Helper: integer congruence `a % M = b % M` from `M ∣ (a - b)` when `0 < M`. -/
theorem emod_eq_of_dvd_sub {a b M : Int} (hM : 0 < M) (h : M ∣ (a - b)) : a % M = b % M := by
  have hsub := Int.emod_eq_zero_of_dvd h
  have h3 := Int.sub_emod a b M
  rw [hsub] at h3
  have ha1 := Int.emod_nonneg a (by omega : M ≠ 0)
  have ha2 := Int.emod_lt_of_pos a hM
  have hb1 := Int.emod_nonneg b (by omega : M ≠ 0)
  have hb2 := Int.emod_lt_of_pos b hM
  exact Int.eq_of_sub_eq_zero (int_eq_zero_of_dvd_of_bounds hM (Int.dvd_of_emod_eq_zero h3.symm) (by omega) (by omega))

/-- Helper: harmonic character `f` mod `M` takes the same residue on linearly equivalent `div4` divisors. -/
theorem div4_char_emod_eq {n : Nat} {G : SimpleGraph n} (f : Nat → Int) (M : Int) (hM : 0 < M)
    (hHarm : IsHarmonicMod G M (fun v => f v.val))
    {a1 a2 a3 a4 b1 b2 b3 b4 : Nat}
    (ha1 : a1 < n) (ha2 : a2 < n) (ha3 : a3 < n) (ha4 : a4 < n)
    (hb1 : b1 < n) (hb2 : b2 < n) (hb3 : b3 < n) (hb4 : b4 < n)
    (hEq : LinEquiv G (div4 n a1 a2 a3 a4) (div4 n b1 b2 b3 b4)) :
    (f a1 + f a2 + f a3 + f a4) % M = (f b1 + f b2 + f b3 + f b4) % M := by
  have hinv := harmonic_char_invariant G (fun v => f v.val) M hHarm hEq
  rw [div4_eq_listCount ⟨a1, ha1⟩ ⟨a2, ha2⟩ ⟨a3, ha3⟩ ⟨a4, ha4⟩,
      div4_eq_listCount ⟨b1, hb1⟩ ⟨b2, hb2⟩ ⟨b3, hb3⟩ ⟨b4, hb4⟩,
      evalChar_of_listCount _ _ _ (fun _ => rfl),
      evalChar_of_listCount _ _ _ (fun _ => rfl)] at hinv
  simp only [listSumBy, Int.add_zero] at hinv
  have hrew : (f a1 + (f a2 + (f a3 + f a4))) - (f b1 + (f b2 + (f b3 + f b4))) =
      (f a1 + f a2 + f a3 + f a4) - (f b1 + f b2 + f b3 + f b4) := by omega
  rw [hrew] at hinv
  exact emod_eq_of_dvd_sub hM hinv

/-- Helper: harmonic character `f` mod `M` vanishes mod `M` on `div4 a` when it vanishes on equivalent `div4 b`. -/
theorem div4_char_emod_zero {n : Nat} {G : SimpleGraph n} (f : Nat → Int) (M : Int) (hM : 0 < M)
    (hHarm : IsHarmonicMod G M (fun v => f v.val))
    {a1 a2 a3 a4 b1 b2 b3 b4 : Nat}
    (ha1 : a1 < n) (ha2 : a2 < n) (ha3 : a3 < n) (ha4 : a4 < n)
    (hb1 : b1 < n) (hb2 : b2 < n) (hb3 : b3 < n) (hb4 : b4 < n)
    (hEq : LinEquiv G (div4 n a1 a2 a3 a4) (div4 n b1 b2 b3 b4))
    (hb0 : (f b1 + f b2 + f b3 + f b4) % M = 0) :
    (f a1 + f a2 + f a3 + f a4) % M = 0 := by
  rw [div4_char_emod_eq f M hM hHarm ha1 ha2 ha3 ha4 hb1 hb2 hb3 hb4 hEq, hb0]

/-- Helper: if `M ∣ χ(D)`, `D ~ div4 n c1 c2 u1 u2`, and `(f c1 + f c2) % M = 0`, then `(f u1 + f u2) % M = 0`. -/
theorem div4_pair_emod_zero {n : Nat} {G : SimpleGraph n} (f : Nat → Int) (M : Int)
    (hHarm : IsHarmonicMod G M (fun v => f v.val))
    {D : Fin n → Int} (hD : M ∣ evalChar (fun v => f v.val) D)
    {c1 c2 u1 u2 : Nat} (hc1 : c1 < n) (hc2 : c2 < n) (hu1 : u1 < n) (hu2 : u2 < n)
    (hEq : LinEquiv G D (div4 n c1 c2 u1 u2))
    (hc0 : M ∣ (f c1 + f c2)) :
    (f u1 + f u2) % M = 0 := by
  have hinv := harmonic_char_invariant G (fun v => f v.val) M hHarm hEq
  have hDiv : M ∣ evalChar (fun v => f v.val) (div4 n c1 c2 u1 u2) := by
    have hs := Int.dvd_sub hD hinv
    rwa [show evalChar (fun v => f v.val) D -
      (evalChar (fun v => f v.val) D - evalChar (fun v => f v.val) (div4 n c1 c2 u1 u2)) =
      evalChar (fun v => f v.val) (div4 n c1 c2 u1 u2) by omega] at hs
  rw [div4_eq_listCount ⟨c1, hc1⟩ ⟨c2, hc2⟩ ⟨u1, hu1⟩ ⟨u2, hu2⟩,
      evalChar_of_listCount _ _ _ (fun _ => rfl)] at hDiv
  simp only [listSumBy, Int.add_zero] at hDiv
  have hsub := Int.dvd_sub hDiv hc0
  have hrew : f c1 + (f c2 + (f u1 + f u2)) - (f c1 + f c2) = f u1 + f u2 := by omega
  rw [hrew] at hsub
  exact Int.emod_eq_zero_of_dvd hsub

def adjW0 : List AdjEntry := [(0,1,3,8,5,32,11,2048),(1,2,4,16,5,32,7,128),(2,4,6,64,7,128,8,256),(3,8,0,1,5,32,6,64),(4,16,1,2,6,64,7,128),(5,32,0,1,1,2,3,8),(6,64,2,4,3,8,4,16),(7,128,1,2,2,4,4,16),(8,256,2,4,9,512,10,1024),(9,512,8,256,10,1024,11,2048),(10,1024,8,256,9,512,11,2048),(11,2048,0,1,9,512,10,1024)]
def adjW1 : List AdjEntry := [(0,1,3,8,5,32,15,32768),(1,2,4,16,5,32,7,128),(2,4,6,64,7,128,8,256),(3,8,0,1,5,32,6,64),(4,16,1,2,6,64,7,128),(5,32,0,1,1,2,3,8),(6,64,2,4,3,8,4,16),(7,128,1,2,2,4,4,16),(8,256,2,4,9,512,10,1024),(9,512,8,256,10,1024,11,2048),(10,1024,8,256,9,512,11,2048),(11,2048,9,512,10,1024,12,4096),(12,4096,11,2048,13,8192,14,16384),(13,8192,12,4096,14,16384,15,32768),(14,16384,12,4096,13,8192,15,32768),(15,32768,0,1,13,8192,14,16384)]
def adjW2 : List AdjEntry := [(0,1,3,8,5,32,19,524288),(1,2,4,16,5,32,7,128),(2,4,6,64,7,128,8,256),(3,8,0,1,5,32,6,64),(4,16,1,2,6,64,7,128),(5,32,0,1,1,2,3,8),(6,64,2,4,3,8,4,16),(7,128,1,2,2,4,4,16),(8,256,2,4,9,512,10,1024),(9,512,8,256,10,1024,11,2048),(10,1024,8,256,9,512,11,2048),(11,2048,9,512,10,1024,12,4096),(12,4096,11,2048,13,8192,14,16384),(13,8192,12,4096,14,16384,15,32768),(14,16384,12,4096,13,8192,15,32768),(15,32768,13,8192,14,16384,16,65536),(16,65536,15,32768,17,131072,18,262144),(17,131072,16,65536,18,262144,19,524288),(18,262144,16,65536,17,131072,19,524288),(19,524288,0,1,17,131072,18,262144)]
def adjX0 : List AdjEntry := [(0,1,6,64,11,2048,13,8192),(1,2,7,128,10,1024,11,2048),(2,4,7,128,12,4096,13,8192),(3,8,8,256,9,512,10,1024),(4,16,8,256,9,512,10,1024),(5,32,8,256,9,512,12,4096),(6,64,0,1,12,4096,13,8192),(7,128,1,2,2,4,11,2048),(8,256,3,8,4,16,5,32),(9,512,3,8,4,16,5,32),(10,1024,1,2,3,8,4,16),(11,2048,0,1,1,2,7,128),(12,4096,2,4,5,32,6,64),(13,8192,0,1,2,4,6,64)]
def adjX1 : List AdjEntry := [(0,1,6,64,11,2048,13,8192),(1,2,7,128,10,1024,11,2048),(2,4,7,128,12,4096,14,16384),(3,8,8,256,9,512,10,1024),(4,16,8,256,9,512,10,1024),(5,32,8,256,9,512,12,4096),(6,64,0,1,12,4096,13,8192),(7,128,1,2,2,4,11,2048),(8,256,3,8,4,16,5,32),(9,512,3,8,4,16,5,32),(10,1024,1,2,3,8,4,16),(11,2048,0,1,1,2,7,128),(12,4096,2,4,5,32,6,64),(13,8192,0,1,6,64,17,131072),(14,16384,2,4,15,32768,16,65536),(15,32768,14,16384,16,65536,17,131072),(16,65536,14,16384,15,32768,17,131072),(17,131072,13,8192,15,32768,16,65536)]
def adjX2 : List AdjEntry := [(0,1,6,64,11,2048,13,8192),(1,2,7,128,10,1024,11,2048),(2,4,7,128,12,4096,14,16384),(3,8,8,256,9,512,10,1024),(4,16,8,256,9,512,10,1024),(5,32,8,256,9,512,12,4096),(6,64,0,1,12,4096,13,8192),(7,128,1,2,2,4,11,2048),(8,256,3,8,4,16,5,32),(9,512,3,8,4,16,5,32),(10,1024,1,2,3,8,4,16),(11,2048,0,1,1,2,7,128),(12,4096,2,4,5,32,6,64),(13,8192,0,1,6,64,21,2097152),(14,16384,2,4,15,32768,16,65536),(15,32768,14,16384,16,65536,17,131072),(16,65536,14,16384,15,32768,17,131072),(17,131072,15,32768,16,65536,18,262144),(18,262144,17,131072,19,524288,20,1048576),(19,524288,18,262144,20,1048576,21,2097152),(20,1048576,18,262144,19,524288,21,2097152),(21,2097152,13,8192,19,524288,20,1048576)]
def adjX3 : List AdjEntry := [(0,1,6,64,11,2048,13,8192),(1,2,7,128,10,1024,11,2048),(2,4,7,128,12,4096,14,16384),(3,8,8,256,9,512,10,1024),(4,16,8,256,9,512,10,1024),(5,32,8,256,9,512,12,4096),(6,64,0,1,12,4096,13,8192),(7,128,1,2,2,4,11,2048),(8,256,3,8,4,16,5,32),(9,512,3,8,4,16,5,32),(10,1024,1,2,3,8,4,16),(11,2048,0,1,1,2,7,128),(12,4096,2,4,5,32,6,64),(13,8192,0,1,6,64,25,33554432),(14,16384,2,4,15,32768,16,65536),(15,32768,14,16384,16,65536,17,131072),(16,65536,14,16384,15,32768,17,131072),(17,131072,15,32768,16,65536,18,262144),(18,262144,17,131072,19,524288,20,1048576),(19,524288,18,262144,20,1048576,21,2097152),(20,1048576,18,262144,19,524288,21,2097152),(21,2097152,19,524288,20,1048576,22,4194304),(22,4194304,21,2097152,23,8388608,24,16777216),(23,8388608,22,4194304,24,16777216,25,33554432),(24,16777216,22,4194304,23,8388608,25,33554432),(25,33554432,13,8192,23,8388608,24,16777216)]

private theorem adjW0_ok : AdjListValid (graphW 0) adjW0 = true := by decide
private theorem adjW1_ok : AdjListValid (graphW 1) adjW1 = true := by decide
private theorem adjW2_ok : AdjListValid (graphW 2) adjW2 = true := by decide
private theorem adjX0_ok : AdjListValid (graphX 0) adjX0 = true := by decide
private theorem adjX1_ok : AdjListValid (graphX 1) adjX1 = true := by decide
private theorem adjX2_ok : AdjListValid (graphX 2) adjX2 = true := by decide
private theorem adjX3_ok : AdjListValid (graphX 3) adjX3 = true := by decide

private theorem swapW0_0 : checkSwap (graphW 0) 9 10 = true := by decide
private theorem swapW1_0 : checkSwap (graphW 1) 9 10 = true := by decide
private theorem swapW1_1 : checkSwap (graphW 1) 13 14 = true := by decide
private theorem swapW2_0 : checkSwap (graphW 2) 9 10 = true := by decide
private theorem swapW2_1 : checkSwap (graphW 2) 13 14 = true := by decide
private theorem swapW2_2 : checkSwap (graphW 2) 17 18 = true := by decide
private theorem swapX0_t : checkSwap (graphX 0) 3 4 = true := by decide
private theorem swapX1_t : checkSwap (graphX 1) 3 4 = true := by decide
private theorem swapX1_0 : checkSwap (graphX 1) 15 16 = true := by decide
private theorem swapX2_t : checkSwap (graphX 2) 3 4 = true := by decide
private theorem swapX2_0 : checkSwap (graphX 2) 15 16 = true := by decide
private theorem swapX2_1 : checkSwap (graphX 2) 19 20 = true := by decide
private theorem swapX3_t : checkSwap (graphX 3) 3 4 = true := by decide
private theorem swapX3_0 : checkSwap (graphX 3) 15 16 = true := by decide
private theorem swapX3_1 : checkSwap (graphX 3) 19 20 = true := by decide
private theorem swapX3_2 : checkSwap (graphX 3) 23 24 = true := by decide

/-! #### `W_0` (`n = 12`): Unique Class `[9, 10, 11, 11]`, `gon ≥ 4`, `mfgon ≥ 5` -/

private theorem certW0_stepA :
    allNatBelow 12 (fun b => allNatBelow (b + 1) (fun a =>
      killAnyRoot adjW0 12 4095 [(4,16),(3,8),(0,1)] 5 1 9 a b &&
      if a == 11 && b == 11 then true
      else killAnyRoot adjW0 12 4095 [(4,16),(3,8),(0,1)] 5 9 10 a b)) &&
    killAnyRoot adjW0 12 4095 [(4,16),(3,8),(0,1)] 5 9 9 9 9 = true := by
  decide

private theorem certW0_stepB :
    let g := specW.specGVal 0
    let N := specW.specN 0
    let tG := (g 9 + g 10 + g 11 + g 11) % N
    allNatBelow 12 (fun u4 => allNatBelow u4 (fun u3 => allNatBelow u3 (fun u2 => allNatBelow u2 (fun u1 =>
      decide ((charJVal coreW 0 u1 + charJVal coreW 0 u2 + charJVal coreW 0 u3 + charJVal coreW 0 u4) % 4 ≠ 0) ||
      decide ((g u1 + g u2 + g u3 + g u4) % N ≠ tG) ||
      dharNoPosRank adjW0 12 4095 1 2 2 u1 u2 u3 u4)))) = true := by
  decide

theorem graphW0_unique_deg4 : ∀ D : Fin 12 → Int, IsEffective D → divDeg D = 4 → HasPosRank (graphW 0) D →
    LinEquiv (graphW 0) D (div4 12 9 10 11 11) := by
  intro D _ hDeg hPos
  have hRoots : ∀ p ∈ ([(4,16),(3,8),(0,1)] : List (Nat × Nat)), p.1 < 12 ∧ p.2 = 2 ^ p.1 := by decide
  have hA := Bool.and_eq_true _ _ |>.mp certW0_stepA
  rw [graphW_eq_chainGraph 0] at hPos ⊢
  by_cases hJ0 : (4 : Int) ∣ evalChar (charJ coreW 0) D
  · rcases extract_diamond_div coreW 0 0 (hnW 0) (by omega) hDeg hPos hJ0 with h4x | ⟨u1, u2, h12, hu2, hEq, hPosE⟩
    · exfalso
      have hkill := killAnyRoot_sound (graphW 0) adjW0 adjW0_ok _ hRoots 5 9 9 9 9 hA.2
      rw [graphW_eq_chainGraph 0] at hkill; exact hkill h4x
    · by_cases h11 : u1 = 11 ∧ u2 = 11
      · rcases h11 with ⟨rfl, rfl⟩; exact hEq
      · exfalso
        have hrow := Bool.and_eq_true _ _ |>.mp (allNatBelow_iff.mp (allNatBelow_iff.mp hA.1 u2 hu2) u1 (by omega))
        have hnot : (u1 == 11 && u2 == 11) = false := by
          by_cases ha : u1 = 11 <;> by_cases hb : u2 = 11 <;> simp [ha, hb] at h11 ⊢
        have hok := hrow.2; simp only [hnot, Bool.false_eq_true, ↓reduceIte] at hok
        have hkill := killAnyRoot_sound (graphW 0) adjW0 adjW0_ok _ hRoots 5 9 10 u1 u2 hok
        rw [graphW_eq_chainGraph 0] at hkill; exact hkill hPosE
  · exfalso
    have hSw := checkSwap_sound (graphW 0) 9 10 (by omega) (by omega) swapW0_0
    rw [graphW_eq_chainGraph 0] at hSw
    obtain ⟨u1, u2, h12, hu2, hPosE⟩ := extract_nondiv_pair (chainGraph coreW 1 12)
      ⟨1, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩ (finNe (by omega)) (finNe (by omega)) hSw
      (charJ coreW 0) 4 (charJ_harmonic coreW 0 12 (hnW 0) 0 (by omega))
      (fun v h1 h2 => charJ_eq_zero_of_not_interior coreW 0 v (by
        unfold isInteriorOf; intro h; rcases h with p | p
        · exact h1 (Fin.ext p)
        · exact h2 (Fin.ext p)))
      hDeg hPos hJ0
    have hrow := Bool.and_eq_true _ _ |>.mp (allNatBelow_iff.mp (allNatBelow_iff.mp hA.1 u2 hu2) u1 (by omega))
    have hkill := killAnyRoot_sound (graphW 0) adjW0 adjW0_ok _ hRoots 5 1 9 u1 u2 hrow.1
    rw [graphW_eq_chainGraph 0] at hkill; exact hkill hPosE

theorem graphW0_gon_ge_4 : ∀ D : Fin 12 → Int, IsEffective D → HasPosRank (graphW 0) D → 4 ≤ divDeg D := by
  have hH : IsHarmonicMod (graphW 0) (specW.specN 0) (specW.specG 0 12) := by
    rw [graphW_eq_chainGraph 0]; exact specW.specG_harmonic 0 12 (hnW 0)
  exact gon_ge_4_of_unique_deg4 (by omega) (graphW 0) (div4 12 9 10 11 11) graphW0_unique_deg4
    (specW.specG 0 12) (specW.specN 0) hH (by decide)

theorem graphW0_mfgon_ge_5 : ∀ D : Fin 12 → Int, IsMultFree D → HasPosRank (graphW 0) D → 5 ≤ divDeg D := by
  apply mfgon_ge_5_from_unique (by omega) (graphW 0) (div4 12 9 10 11 11) graphW0_unique_deg4 graphW0_gon_ge_4
  intro u1 u2 u3 u4 h12 h23 h34 hEq hPos
  have hB := allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certW0_stepB u4.val u4.isLt) u3.val h34) u2.val h23) u1.val h12
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hB
  have hEq' := hEq; rw [graphW_eq_chainGraph 0] at hEq'
  rcases hB with (h1 | h2) | h3
  · exact h1 (div4_char_emod_zero (charJVal coreW 0) 4 (by omega) (charJ_harmonic coreW 0 12 (hnW 0) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq' (by decide))
  · exact h2 (div4_char_emod_eq (specW.specGVal 0) (specW.specN 0) (specW.specN_pos 0) (specW.specG_harmonic 0 12 (hnW 0))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq')
  · exact dharNoPosRank_sound (graphW 0) adjW0 adjW0_ok 1 (by omega) 2 u1.val u2.val u3.val u4.val h3 hPos

/-! #### `W_1` (`n = 16`): Unique Class `[9, 10, 15, 15]`, `gon ≥ 4`, `mfgon ≥ 5` -/

private theorem certW1_stepA :
    let r : List (Nat × Nat) := [(4,16),(3,8),(0,1)]
    allNatBelow 16 (fun a =>
      killAnyRoot adjW1 16 65535 r 5 1 9 13 a &&
      killAnyRoot adjW1 16 65535 r 5 13 14 9 a &&
      killAnyRoot adjW1 16 65535 r 5 9 10 13 a) &&
    allNatBelow 16 (fun b => allNatBelow (b + 1) (fun a =>
      if (a == 15 && b == 15) ||
         ((charJVal coreW 0 a + charJVal coreW 0 b) % 4 != 0) ||
         ((charJVal coreW 1 a + charJVal coreW 1 b) % 4 != 0) then true
      else killAnyRoot adjW1 16 65535 r 5 9 10 a b)) &&
    killAnyRoot adjW1 16 65535 r 5 9 9 9 9 &&
    killAnyRoot adjW1 16 65535 r 5 13 13 13 13 = true := by
  decide

private theorem certW1_stepB :
    let g1 := specG1Val specW 1
    let M := 8 * specW.specN 1
    let tG := (g1 9 + g1 10 + g1 15 + g1 15) % M
    allNatBelow 16 (fun u4 => allNatBelow u4 (fun u3 => allNatBelow u3 (fun u2 => allNatBelow u2 (fun u1 =>
      decide ((charJVal coreW 0 u1 + charJVal coreW 0 u2 + charJVal coreW 0 u3 + charJVal coreW 0 u4) % 4 ≠ 0) ||
      decide ((charJVal coreW 1 u1 + charJVal coreW 1 u2 + charJVal coreW 1 u3 + charJVal coreW 1 u4) % 4 ≠ 0) ||
      decide ((charKVal coreW 0 u1 + charKVal coreW 0 u2 + charKVal coreW 0 u3 + charKVal coreW 0 u4) % 8 ≠ 0) ||
      decide ((g1 u1 + g1 u2 + g1 u3 + g1 u4) % M ≠ tG))))) = true := by
  decide

theorem graphW1_unique_deg4 : ∀ D : Fin 16 → Int, IsEffective D → divDeg D = 4 → HasPosRank (graphW 1) D →
    LinEquiv (graphW 1) D (div4 16 9 10 15 15) := by
  intro D _ hDeg hPos
  have hRoots : ∀ p ∈ ([(4,16),(3,8),(0,1)] : List (Nat × Nat)), p.1 < 16 ∧ p.2 = 2 ^ p.1 := by decide
  have hA := certW1_stepA
  simp only [Bool.and_eq_true] at hA
  obtain ⟨⟨⟨hA1, hA2⟩, hK9⟩, hK13⟩ := hA
  have hSw0 := checkSwap_sound (graphW 1) 9 10 (by omega) (by omega) swapW1_0
  have hSw1 := checkSwap_sound (graphW 1) 13 14 (by omega) (by omega) swapW1_1
  rw [graphW_eq_chainGraph 1] at hPos hSw0 hSw1 ⊢
  have hKill : ∀ c0 c1 c2 c3, killAnyRoot adjW1 16 65535 [(4,16),(3,8),(0,1)] 5 c0 c1 c2 c3 = true →
      ¬ HasPosRank (chainGraph coreW 2 16) (div4 16 c0 c1 c2 c3) := fun c0 c1 c2 c3 h => by
    have hk := killAnyRoot_sound (graphW 1) adjW1 adjW1_ok _ hRoots 5 c0 c1 c2 c3 h
    rwa [graphW_eq_chainGraph 1] at hk
  have hSuppJ : ∀ j (hj : j < 2) (v : Fin 16), v ≠ ⟨8 + 4 * j + 1, by omega⟩ → v ≠ ⟨8 + 4 * j + 2, by omega⟩ → charJ coreW j v = 0 :=
    fun j _ v h1 h2 => charJ_eq_zero_of_not_interior coreW j v (fun h => by rcases h with p | p <;> first | exact h1 (Fin.ext p) | exact h2 (Fin.ext p))
  by_cases hJ0 : (4 : Int) ∣ evalChar (charJ coreW 0) D
  · by_cases hJ1 : (4 : Int) ∣ evalChar (charJ coreW 1) D
    · rcases extract_diamond_div coreW 1 0 (hnW 1) (by omega) hDeg hPos hJ0 with h4x | ⟨u1, u2, h12, hu2, hEq, hPosE⟩
      · exact absurd h4x (hKill 9 9 9 9 hK9)
      · by_cases h15 : u1 = 15 ∧ u2 = 15
        · rcases h15 with ⟨rfl, rfl⟩; exact hEq
        · exfalso
          have hm0 := div4_pair_emod_zero (charJVal coreW 0) 4 (charJ_harmonic coreW 1 16 (hnW 1) 0 (by omega)) hJ0
            (by dsimp [coreW]; omega) (by dsimp [coreW]; omega) (by omega) hu2 hEq (by decide)
          have hm1 := div4_pair_emod_zero (charJVal coreW 1) 4 (charJ_harmonic coreW 1 16 (hnW 1) 1 (by omega)) hJ1
            (by dsimp [coreW]; omega) (by dsimp [coreW]; omega) (by omega) hu2 hEq (by decide)
          have hrow := allNatBelow_iff.mp (allNatBelow_iff.mp hA2 u2 hu2) u1 (by omega)
          have hskip : ((u1 == 15 && u2 == 15) || ((charJVal coreW 0 u1 + charJVal coreW 0 u2) % 4 != 0) ||
              ((charJVal coreW 1 u1 + charJVal coreW 1 u2) % 4 != 0)) = false := by
            have h1 : (u1 == 15 && u2 == 15) = false := by
              by_cases ha : u1 = 15 <;> by_cases hb : u2 = 15 <;> simp [ha, hb] at h15 ⊢
            simp [h1, hm0, hm1]
          simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrow
          exact hKill 9 10 u1 u2 hrow hPosE
    · exfalso
      obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreW 1 0 (hnW 1) (by omega)
        ⟨13, by omega⟩ ⟨14, by omega⟩ (by dsimp [coreW]; omega) hSw1 (charJ coreW 1) 4
        (charJ_harmonic coreW 1 16 (hnW 1) 1 (by omega)) (hSuppJ 1 (by omega)) hDeg hPos hJ0 hJ1 (hKill 9 9 9 9 hK9)
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 9 10 13 u hrow.2 hPosE
  · exfalso
    by_cases hJ1 : (4 : Int) ∣ evalChar (charJ coreW 1) D
    · obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreW 1 1 (hnW 1) (by omega)
        ⟨9, by omega⟩ ⟨10, by omega⟩ (by dsimp [coreW]; omega) hSw0 (charJ coreW 0) 4
        (charJ_harmonic coreW 1 16 (hnW 1) 0 (by omega)) (hSuppJ 0 (by omega)) hDeg hPos hJ1 hJ0 (hKill 13 13 13 13 hK13)
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 13 14 9 u hrow.1.2 hPosE
    · obtain ⟨u, hu, hPosE⟩ := extract_two_nondiv (chainGraph coreW 2 16)
        ⟨1, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩ ⟨13, by omega⟩ ⟨14, by omega⟩
        ⟨finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega),
         finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega)⟩
        hSw0 hSw1 (charJ coreW 0) (charJ coreW 1) 4 4
        (charJ_harmonic coreW 1 16 (hnW 1) 0 (by omega)) (charJ_harmonic coreW 1 16 (hnW 1) 1 (by omega))
        (hSuppJ 0 (by omega)) (hSuppJ 1 (by omega)) hDeg hPos hJ0 hJ1
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 1 9 13 u hrow.1.1 hPosE

theorem graphW1_gon_ge_4 : ∀ D : Fin 16 → Int, IsEffective D → HasPosRank (graphW 1) D → 4 ≤ divDeg D := by
  have hH : IsHarmonicMod (graphW 1) (specW.specN 1) (specW.specG 1 16) := by
    rw [graphW_eq_chainGraph 1]; exact specW.specG_harmonic 1 16 (hnW 1)
  exact gon_ge_4_of_unique_deg4 (by omega) (graphW 1) (div4 16 9 10 15 15) graphW1_unique_deg4
    (specW.specG 1 16) (specW.specN 1) hH (by decide)

theorem graphW1_mfgon_ge_5 : ∀ D : Fin 16 → Int, IsMultFree D → HasPosRank (graphW 1) D → 5 ≤ divDeg D := by
  apply mfgon_ge_5_from_unique (by omega) (graphW 1) (div4 16 9 10 15 15) graphW1_unique_deg4 graphW1_gon_ge_4
  intro u1 u2 u3 u4 h12 h23 h34 hEq _
  have hB := allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certW1_stepB u4.val u4.isLt) u3.val h34) u2.val h23) u1.val h12
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hB
  rw [graphW_eq_chainGraph 1] at hEq
  rcases hB with ((h1 | h2) | h3) | h4
  · exact h1 (div4_char_emod_zero (charJVal coreW 0) 4 (by omega) (charJ_harmonic coreW 1 16 (hnW 1) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h2 (div4_char_emod_zero (charJVal coreW 1) 4 (by omega) (charJ_harmonic coreW 1 16 (hnW 1) 1 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h3 (div4_char_emod_zero (charKVal coreW 0) 8 (by omega) (charK_harmonic coreW 1 16 (hnW 1) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · have hMpos : 0 < 8 * specW.specN 1 := by have := specW.specN_pos 1; omega
    exact h4 (div4_char_emod_eq (specG1Val specW 1) (8 * specW.specN 1) hMpos (specW.specG1_harmonic 1 16 (by omega) (hnW 1))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq)

/-! #### `W_2` (`n = 20`): Unique Class `[9, 10, 19, 19]`, `mfgon ≥ 5` (`gon ≥ 4` already in `ChainLower`) -/

private theorem certW2_stepA :
    let r : List (Nat × Nat) := [(18,262144),(4,16)]
    allNatBelow 20 (fun a =>
      killAnyRoot adjW2 20 1048575 r 5 1 9 13 a &&
      killAnyRoot adjW2 20 1048575 r 5 13 14 9 a &&
      killAnyRoot adjW2 20 1048575 r 5 9 10 13 a &&
      killAnyRoot adjW2 20 1048575 r 5 9 10 17 a) &&
    allNatBelow 20 (fun b => allNatBelow (b + 1) (fun a =>
      if (a == 19 && b == 19) ||
         ((charJVal coreW 0 a + charJVal coreW 0 b) % 4 != 0) ||
         ((charJVal coreW 1 a + charJVal coreW 1 b) % 4 != 0) ||
         ((charJVal coreW 2 a + charJVal coreW 2 b) % 4 != 0) then true
      else killAnyRoot adjW2 20 1048575 r 5 9 10 a b)) &&
    killAnyRoot adjW2 20 1048575 r 5 9 9 9 9 &&
    killAnyRoot adjW2 20 1048575 r 5 13 13 13 13 = true := by
  decide

private theorem certW2_stepB :
    let g1 := specG1Val specW 2
    let M := 8 * specW.specN 2
    let tG := (g1 9 + g1 10 + g1 19 + g1 19) % M
    allNatBelow 20 (fun u4 => allNatBelow u4 (fun u3 => allNatBelow u3 (fun u2 => allNatBelow u2 (fun u1 =>
      decide ((charJVal coreW 0 u1 + charJVal coreW 0 u2 + charJVal coreW 0 u3 + charJVal coreW 0 u4) % 4 ≠ 0) ||
      decide ((charJVal coreW 1 u1 + charJVal coreW 1 u2 + charJVal coreW 1 u3 + charJVal coreW 1 u4) % 4 ≠ 0) ||
      decide ((charJVal coreW 2 u1 + charJVal coreW 2 u2 + charJVal coreW 2 u3 + charJVal coreW 2 u4) % 4 ≠ 0) ||
      decide ((charKVal coreW 0 u1 + charKVal coreW 0 u2 + charKVal coreW 0 u3 + charKVal coreW 0 u4) % 8 ≠ 0) ||
      decide ((charKVal coreW 1 u1 + charKVal coreW 1 u2 + charKVal coreW 1 u3 + charKVal coreW 1 u4) % 8 ≠ 0) ||
      decide ((g1 u1 + g1 u2 + g1 u3 + g1 u4) % M ≠ tG))))) = true := by
  decide

theorem graphW2_unique_deg4 : ∀ D : Fin 20 → Int, IsEffective D → divDeg D = 4 → HasPosRank (graphW 2) D →
    LinEquiv (graphW 2) D (div4 20 9 10 19 19) := by
  intro D _ hDeg hPos
  have hRoots : ∀ p ∈ ([(18,262144),(4,16)] : List (Nat × Nat)), p.1 < 20 ∧ p.2 = 2 ^ p.1 := by decide
  have hA := certW2_stepA; simp only [Bool.and_eq_true] at hA
  obtain ⟨⟨⟨hA1, hA2⟩, hK9⟩, hK13⟩ := hA
  have hSw0 := checkSwap_sound (graphW 2) 9 10 (by omega) (by omega) swapW2_0
  have hSw1 := checkSwap_sound (graphW 2) 13 14 (by omega) (by omega) swapW2_1
  have hSw2 := checkSwap_sound (graphW 2) 17 18 (by omega) (by omega) swapW2_2
  rw [graphW_eq_chainGraph 2] at hPos hSw0 hSw1 hSw2 ⊢
  have hKill : ∀ c0 c1 c2 c3, killAnyRoot adjW2 20 1048575 [(18,262144),(4,16)] 5 c0 c1 c2 c3 = true →
      ¬ HasPosRank (chainGraph coreW 3 20) (div4 20 c0 c1 c2 c3) := fun c0 c1 c2 c3 h => by
    have hk := killAnyRoot_sound (graphW 2) adjW2 adjW2_ok _ hRoots 5 c0 c1 c2 c3 h
    rwa [graphW_eq_chainGraph 2] at hk
  have hSuppJ : ∀ j (hj : j < 3) (v : Fin 20), v ≠ ⟨8 + 4 * j + 1, by omega⟩ → v ≠ ⟨8 + 4 * j + 2, by omega⟩ → charJ coreW j v = 0 :=
    fun j _ v h1 h2 => charJ_eq_zero_of_not_interior coreW j v (fun h => by rcases h with p | p <;> first | exact h1 (Fin.ext p) | exact h2 (Fin.ext p))
  by_cases hJ0 : (4 : Int) ∣ evalChar (charJ coreW 0) D
  · by_cases hJ1 : (4 : Int) ∣ evalChar (charJ coreW 1) D
    · by_cases hJ2 : (4 : Int) ∣ evalChar (charJ coreW 2) D
      · rcases extract_diamond_div coreW 2 0 (hnW 2) (by omega) hDeg hPos hJ0 with h4x | ⟨u1, u2, h12, hu2, hEq, hPosE⟩
        · exact absurd h4x (hKill 9 9 9 9 hK9)
        · by_cases h19 : u1 = 19 ∧ u2 = 19
          · rcases h19 with ⟨rfl, rfl⟩; exact hEq
          · exfalso
            have hm0 := div4_pair_emod_zero (charJVal coreW 0) 4 (charJ_harmonic coreW 2 20 (hnW 2) 0 (by omega)) hJ0
              (by dsimp [coreW]; omega) (by dsimp [coreW]; omega) (by omega) hu2 hEq (by decide)
            have hm1 := div4_pair_emod_zero (charJVal coreW 1) 4 (charJ_harmonic coreW 2 20 (hnW 2) 1 (by omega)) hJ1
              (by dsimp [coreW]; omega) (by dsimp [coreW]; omega) (by omega) hu2 hEq (by decide)
            have hm2 := div4_pair_emod_zero (charJVal coreW 2) 4 (charJ_harmonic coreW 2 20 (hnW 2) 2 (by omega)) hJ2
              (by dsimp [coreW]; omega) (by dsimp [coreW]; omega) (by omega) hu2 hEq (by decide)
            have hrow := allNatBelow_iff.mp (allNatBelow_iff.mp hA2 u2 hu2) u1 (by omega)
            have h1 : (u1 == 19 && u2 == 19) = false := by
              by_cases ha : u1 = 19 <;> by_cases hb : u2 = 19 <;> simp [ha, hb] at h19 ⊢
            have hskip : ((u1 == 19 && u2 == 19) || ((charJVal coreW 0 u1 + charJVal coreW 0 u2) % 4 != 0) ||
                ((charJVal coreW 1 u1 + charJVal coreW 1 u2) % 4 != 0) ||
                ((charJVal coreW 2 u1 + charJVal coreW 2 u2) % 4 != 0)) = false := by simp [h1, hm0, hm1, hm2]
            simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrow
            exact hKill 9 10 u1 u2 hrow hPosE
      · exfalso
        obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreW 2 0 (hnW 2) (by omega)
          ⟨17, by omega⟩ ⟨18, by omega⟩ (by dsimp [coreW]; omega) hSw2 (charJ coreW 2) 4
          (charJ_harmonic coreW 2 20 (hnW 2) 2 (by omega)) (hSuppJ 2 (by omega)) hDeg hPos hJ0 hJ2 (hKill 9 9 9 9 hK9)
        have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
        exact hKill 9 10 17 u hrow.2 hPosE
    · exfalso
      obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreW 2 0 (hnW 2) (by omega)
        ⟨13, by omega⟩ ⟨14, by omega⟩ (by dsimp [coreW]; omega) hSw1 (charJ coreW 1) 4
        (charJ_harmonic coreW 2 20 (hnW 2) 1 (by omega)) (hSuppJ 1 (by omega)) hDeg hPos hJ0 hJ1 (hKill 9 9 9 9 hK9)
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 9 10 13 u hrow.1.2 hPosE
  · exfalso
    by_cases hJ1 : (4 : Int) ∣ evalChar (charJ coreW 1) D
    · obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreW 2 1 (hnW 2) (by omega)
        ⟨9, by omega⟩ ⟨10, by omega⟩ (by dsimp [coreW]; omega) hSw0 (charJ coreW 0) 4
        (charJ_harmonic coreW 2 20 (hnW 2) 0 (by omega)) (hSuppJ 0 (by omega)) hDeg hPos hJ1 hJ0 (hKill 13 13 13 13 hK13)
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 13 14 9 u hrow.1.1.2 hPosE
    · obtain ⟨u, hu, hPosE⟩ := extract_two_nondiv (chainGraph coreW 3 20)
        ⟨1, by omega⟩ ⟨9, by omega⟩ ⟨10, by omega⟩ ⟨13, by omega⟩ ⟨14, by omega⟩
        ⟨finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega),
         finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega)⟩
        hSw0 hSw1 (charJ coreW 0) (charJ coreW 1) 4 4
        (charJ_harmonic coreW 2 20 (hnW 2) 0 (by omega)) (charJ_harmonic coreW 2 20 (hnW 2) 1 (by omega))
        (hSuppJ 0 (by omega)) (hSuppJ 1 (by omega)) hDeg hPos hJ0 hJ1
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 1 9 13 u hrow.1.1.1 hPosE

theorem graphW2_mfgon_ge_5 : ∀ D : Fin 20 → Int, IsMultFree D → HasPosRank (graphW 2) D → 5 ≤ divDeg D := by
  apply mfgon_ge_5_from_unique (by omega) (graphW 2) (div4 20 9 10 19 19) graphW2_unique_deg4 (graphW_gon_ge_4_ge2 2 (by omega))
  intro u1 u2 u3 u4 h12 h23 h34 hEq _
  have hB := allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certW2_stepB u4.val u4.isLt) u3.val h34) u2.val h23) u1.val h12
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hB
  rw [graphW_eq_chainGraph 2] at hEq
  rcases hB with ((((h1 | h2) | h3) | h4) | h5) | h6
  · exact h1 (div4_char_emod_zero (charJVal coreW 0) 4 (by omega) (charJ_harmonic coreW 2 20 (hnW 2) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h2 (div4_char_emod_zero (charJVal coreW 1) 4 (by omega) (charJ_harmonic coreW 2 20 (hnW 2) 1 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h3 (div4_char_emod_zero (charJVal coreW 2) 4 (by omega) (charJ_harmonic coreW 2 20 (hnW 2) 2 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h4 (div4_char_emod_zero (charKVal coreW 0) 8 (by omega) (charK_harmonic coreW 2 20 (hnW 2) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h5 (div4_char_emod_zero (charKVal coreW 1) 8 (by omega) (charK_harmonic coreW 2 20 (hnW 2) 1 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · have hMpos : 0 < 8 * specW.specN 2 := by have := specW.specN_pos 2; omega
    exact h6 (div4_char_emod_eq (specG1Val specW 2) (8 * specW.specN 2) hMpos (specW.specG1_harmonic 2 20 (by omega) (hnW 2))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq)

/-! #### `X_0` (`n = 14`): Unique Class `[3, 3, 3, 10]`, `gon ≥ 4`, `mfgon ≥ 5` -/

private theorem hvX_harm_X0_ok :
    allNatBelow 14 (fun v => if hv : v < 14 then decide ((2487 : Int) ∣ laplacian (graphX 0) HvX ⟨v, hv⟩) else true) = true := by
  decide

private theorem haX_harm_X0_ok :
    allNatBelow 14 (fun v => if hv : v < 14 then decide ((3 : Int) ∣ laplacian (graphX 0) (fun u => haX u.val) ⟨v, hv⟩) else true) = true := by
  decide

private theorem certX0_stepA :
    let r : List (Nat × Nat) := [(13,8192),(0,1),(2,4)]
    allNatBelow 14 (fun b => allNatBelow (b + 1) (fun a =>
      killAnyRoot adjX0 14 16383 r 5 1 3 a b &&
      killAnyRoot adjX0 14 16383 r 5 3 4 a b)) &&
    allNatBelow 14 (fun a => if a == 10 then true else killAnyRoot adjX0 14 16383 r 5 3 3 3 a) = true := by
  decide

private theorem certX0_stepB :
    let tH := (hvXVal 3 + hvXVal 3 + hvXVal 3 + hvXVal 10) % 2487
    allNatBelow 14 (fun u4 => allNatBelow u4 (fun u3 => allNatBelow u3 (fun u2 => allNatBelow u2 (fun u1 =>
      decide ((haX u1 + haX u2 + haX u3 + haX u4) % 3 ≠ 0) ||
      decide ((hvXVal u1 + hvXVal u2 + hvXVal u3 + hvXVal u4) % 2487 ≠ tH))))) = true := by
  decide

theorem graphX0_unique_deg4 : ∀ D : Fin 14 → Int, IsEffective D → divDeg D = 4 → HasPosRank (graphX 0) D →
    LinEquiv (graphX 0) D (div4 14 3 3 3 10) := by
  intro D _ hDeg hPos
  have hRoots : ∀ p ∈ ([(13,8192),(0,1),(2,4)] : List (Nat × Nat)), p.1 < 14 ∧ p.2 = 2 ^ p.1 := by decide
  have hA := Bool.and_eq_true _ _ |>.mp certX0_stepA
  have hHa : IsHarmonicMod (graphX 0) 3 (fun u => haX u.val) := fun v => by
    have h := allNatBelow_iff.mp haX_harm_X0_ok v.val v.isLt; rw [dite_eq_left v.isLt] at h; exact of_decide_eq_true h
  have hSw := checkSwap_sound (graphX 0) 3 4 (by omega) (by omega) swapX0_t
  by_cases h3 : (3 : Int) ∣ evalChar (fun u => haX u.val) D
  · rcases extract_twin3_div (by omega) (graphX 0) hHa hDeg hPos h3 with ⟨u, hu, hEq, hPosE⟩ | ⟨u1, u2, h12, hu2, _, hPosE⟩
    · by_cases h10 : u = 10
      · subst h10; exact hEq
      · exfalso
        have hrow := allNatBelow_iff.mp hA.2 u hu
        rw [ite_eq_right (by intro he; exact h10 (beq_iff_eq.mp he))] at hrow
        exact killAnyRoot_sound (graphX 0) adjX0 adjX0_ok _ hRoots 5 3 3 3 u hrow hPosE
    · exfalso
      have hrow := Bool.and_eq_true _ _ |>.mp (allNatBelow_iff.mp (allNatBelow_iff.mp hA.1 u2 hu2) u1 (by omega))
      exact killAnyRoot_sound (graphX 0) adjX0 adjX0_ok _ hRoots 5 3 4 u1 u2 hrow.2 hPosE
  · exfalso
    obtain ⟨u1, u2, h12, hu2, hPosE⟩ := extract_nondiv_pair (graphX 0)
      ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ (finNe (by omega)) (finNe (by omega)) hSw
      (fun u => haX u.val) 3 hHa
      (fun v h1 h2 => by unfold haX; rw [ite_eq_right (fun h => h1 (Fin.ext h)), ite_eq_right (fun h => h2 (Fin.ext h))])
      hDeg hPos h3
    have hrow := Bool.and_eq_true _ _ |>.mp (allNatBelow_iff.mp (allNatBelow_iff.mp hA.1 u2 hu2) u1 (by omega))
    exact killAnyRoot_sound (graphX 0) adjX0 adjX0_ok _ hRoots 5 1 3 u1 u2 hrow.1 hPosE

theorem graphX0_gon_ge_4 : ∀ D : Fin 14 → Int, IsEffective D → HasPosRank (graphX 0) D → 4 ≤ divDeg D := by
  have hH : IsHarmonicMod (graphX 0) 2487 HvX := fun v => by
    have h := allNatBelow_iff.mp hvX_harm_X0_ok v.val v.isLt; rw [dite_eq_left v.isLt] at h; exact of_decide_eq_true h
  exact gon_ge_4_of_unique_deg4 (by omega) (graphX 0) (div4 14 3 3 3 10) graphX0_unique_deg4 HvX 2487 hH (by decide)

theorem graphX0_mfgon_ge_5 : ∀ D : Fin 14 → Int, IsMultFree D → HasPosRank (graphX 0) D → 5 ≤ divDeg D := by
  apply mfgon_ge_5_from_unique (by omega) (graphX 0) (div4 14 3 3 3 10) graphX0_unique_deg4 graphX0_gon_ge_4
  intro u1 u2 u3 u4 h12 h23 h34 hEq _
  have hB := allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certX0_stepB u4.val u4.isLt) u3.val h34) u2.val h23) u1.val h12
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hB
  have hHa : IsHarmonicMod (graphX 0) 3 (fun u => haX u.val) := fun v => by
    have h := allNatBelow_iff.mp haX_harm_X0_ok v.val v.isLt; rw [dite_eq_left v.isLt] at h; exact of_decide_eq_true h
  have hHv : IsHarmonicMod (graphX 0) 2487 (fun u => hvXVal u.val) := by
    have hfun : (fun u : Fin 14 => hvXVal u.val) = HvX := funext (fun u => by unfold hvXVal; rw [dite_eq_left u.isLt])
    rw [hfun]; intro v
    have h := allNatBelow_iff.mp hvX_harm_X0_ok v.val v.isLt; rw [dite_eq_left v.isLt] at h; exact of_decide_eq_true h
  rcases hB with h1 | h2
  · exact h1 (div4_char_emod_zero haX 3 (by omega) hHa
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h2 (div4_char_emod_eq hvXVal 2487 (by omega) hHv
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq)

/-! #### `X_1`, `X_2`, `X_3` (`n = 18, 22, 26`): Unique Class `[15, 16, n-1, n-1]` -/

/-- Helper for `3 ∣ haX(D)` AND `¬ 4 ∣ J_0(D)` on `X_{k'+1}` (`k' = 0, 1, 2`):
extracts either `[3, 3, 3, 15]` or `[3, 4, 15, u]`. -/
theorem extract_twin3_nondivJ0 (k' : Nat) (n : Nat) (hn : n = coreX.base + 4 * (k' + 1))
    (hSw0 : ∀ u v : Fin n, (chainGraph coreX (k' + 1) n).adj u v =
      (chainGraph coreX (k' + 1) n).adj (swapFin 15 16 (by dsimp [coreX] at hn; omega) (by dsimp [coreX] at hn; omega) u)
                                        (swapFin 15 16 (by dsimp [coreX] at hn; omega) (by dsimp [coreX] at hn; omega) v))
    {D : Fin n → Int} (hDeg : divDeg D = 4) (hPos : HasPosRank (chainGraph coreX (k' + 1) n) D)
    (h3 : (3 : Int) ∣ evalChar (fun v => haX v.val) D)
    (hndvd0 : ¬ (4 : Int) ∣ evalChar (charJ coreX 0) D) :
    HasPosRank (chainGraph coreX (k' + 1) n) (div4 n 3 3 3 15) ∨
    ∃ u : Nat, u < n ∧ HasPosRank (chainGraph coreX (k' + 1) n) (div4 n 3 4 15 u) := by
  have hn' : n = 14 + 4 * (k' + 1) := hn
  let G := chainGraph coreX (k' + 1) n
  let x0 : Fin n := ⟨15, by omega⟩
  let y0 : Fin n := ⟨16, by omega⟩
  have hSupp0 : ∀ v : Fin n, v ≠ x0 → v ≠ y0 → charJ coreX 0 v = 0 := fun v h1 h2 =>
    charJ_eq_zero_of_not_interior coreX 0 v (fun h => by
      dsimp [isInteriorOf, coreX] at h
      rcases h with p | p
      · exact h1 (Fin.ext p)
      · exact h2 (Fin.ext p))
  have hFix : ∀ z : Fin n, z.val ≠ 15 → z.val ≠ 16 → swapFin 15 16 (by omega) (by omega) z = z := fun z h1 h2 => by
    unfold swapFin; rw [ite_eq_right h1, ite_eq_right h2]
  have hSw : swapFin 15 16 (by omega) (by omega) y0 = x0 := by unfold swapFin; rfl
  rcases extract_twin3_div (by omega) G (haX_harmonic k' n hn) hDeg hPos h3 with ⟨u, hu, hEq, hPosE⟩ | ⟨u1, u2, _, hu2, hEq, hPosE⟩
  · left
    let fu : Fin n := ⟨u, hu⟩
    have hndvdE : ¬ (4 : Int) ∣ evalChar (charJ coreX 0) (div4 n 3 3 3 fu.val) := fun hd =>
      hndvd0 (by have h := Int.dvd_add (harmonic_char_invariant G (charJ coreX 0) 4 (charJ_harmonic coreX k' n hn 0 (by omega)) hEq) hd
                 rwa [show evalChar (charJ coreX 0) D - evalChar (charJ coreX 0) (div4 n 3 3 3 fu.val) +
                   evalChar (charJ coreX 0) (div4 n 3 3 3 fu.val) = evalChar (charJ coreX 0) D by omega] at h)
    have hhit : fu = x0 ∨ fu = y0 := by
      apply Classical.byContradiction; intro hno; apply hndvdE
      rw [div4_eq_listCount ⟨3, by omega⟩ ⟨3, by omega⟩ ⟨3, by omega⟩ fu, evalChar_of_listCount _ _ _ (fun _ => rfl)]
      simp only [listSumBy, Int.add_zero]
      rw [hSupp0 ⟨3, by omega⟩ (finNe (by omega)) (finNe (by omega)),
          hSupp0 fu (fun h => hno (Or.inl h)) (fun h => hno (Or.inr h))]
      exact ⟨0, by omega⟩
    rcases hhit with h | h
    · have hv : u = 15 := congrArg Fin.val h; rw [hv] at hPosE; exact hPosE
    · have hv : u = 16 := congrArg Fin.val h; rw [hv] at hPosE
      have hp' := swap_hasPosRank G 15 16 (by omega) (by omega) hSw0 ⟨3, by omega⟩ ⟨3, by omega⟩ ⟨3, by omega⟩ y0 hPosE
      rw [hFix ⟨3, by omega⟩ (show (3 : Nat) ≠ 15 by omega) (show (3 : Nat) ≠ 16 by omega), hSw] at hp'; exact hp'
  · right
    let fu1 : Fin n := ⟨u1, by omega⟩
    let fu2 : Fin n := ⟨u2, hu2⟩
    have hndvdE : ¬ (4 : Int) ∣ evalChar (charJ coreX 0) (div4 n 3 4 fu1.val fu2.val) := fun hd =>
      hndvd0 (by have h := Int.dvd_add (harmonic_char_invariant G (charJ coreX 0) 4 (charJ_harmonic coreX k' n hn 0 (by omega)) hEq) hd
                 rwa [show evalChar (charJ coreX 0) D - evalChar (charJ coreX 0) (div4 n 3 4 fu1.val fu2.val) +
                   evalChar (charJ coreX 0) (div4 n 3 4 fu1.val fu2.val) = evalChar (charJ coreX 0) D by omega] at h)
    have hhit : fu1 = x0 ∨ fu1 = y0 ∨ fu2 = x0 ∨ fu2 = y0 := by
      apply Classical.byContradiction; intro hno; apply hndvdE
      rw [div4_eq_listCount ⟨3, by omega⟩ ⟨4, by omega⟩ fu1 fu2, evalChar_of_listCount _ _ _ (fun _ => rfl)]
      simp only [listSumBy, Int.add_zero]
      rw [hSupp0 ⟨3, by omega⟩ (finNe (by omega)) (finNe (by omega)),
          hSupp0 ⟨4, by omega⟩ (finNe (by omega)) (finNe (by omega)),
          hSupp0 fu1 (fun h => hno (Or.inl h)) (fun h => hno (Or.inr (Or.inl h))),
          hSupp0 fu2 (fun h => hno (Or.inr (Or.inr (Or.inl h)))) (fun h => hno (Or.inr (Or.inr (Or.inr h))))]
      exact ⟨0, by omega⟩
    have hComm : ∀ p q : Fin n, HasPosRank G (div4 n 3 4 p.val q.val) → HasPosRank G (div4 n 3 4 q.val p.val) := fun p q hp => by
      have heq : div4 n 3 4 q.val p.val = div4 n 3 4 p.val q.val := by funext v; unfold div4 cnt4; omega
      rwa [heq]
    have hMkY : ∀ q : Fin n, HasPosRank G (div4 n 3 4 16 q.val) → ∃ u : Nat, u < n ∧ HasPosRank G (div4 n 3 4 15 u) := fun q hp => by
      have hp' := swap_hasPosRank G 15 16 (by omega) (by omega) hSw0 ⟨3, by omega⟩ ⟨4, by omega⟩ y0 q hp
      rw [hFix ⟨3, by omega⟩ (show (3 : Nat) ≠ 15 by omega) (show (3 : Nat) ≠ 16 by omega),
          hFix ⟨4, by omega⟩ (show (4 : Nat) ≠ 15 by omega) (show (4 : Nat) ≠ 16 by omega), hSw] at hp'
      exact ⟨_, (swapFin 15 16 (by omega) (by omega) q).isLt, hp'⟩
    rcases hhit with h | h | h | h
    · have hv : u1 = 15 := congrArg Fin.val h; rw [hv] at hPosE; exact ⟨fu2.val, fu2.isLt, hPosE⟩
    · have hv : u1 = 16 := congrArg Fin.val h; rw [hv] at hPosE; exact hMkY fu2 hPosE
    · have hp := hComm fu1 fu2 hPosE; have hv : u2 = 15 := congrArg Fin.val h; dsimp only [fu2] at hp; rw [hv] at hp; exact ⟨fu1.val, fu1.isLt, hp⟩
    · have hp := hComm fu1 fu2 hPosE; have hv : u2 = 16 := congrArg Fin.val h; dsimp only [fu2] at hp; rw [hv] at hp; exact hMkY fu1 hp

private theorem certX1_stepA :
    let r : List (Nat × Nat) := [(8,256),(0,1),(1,2)]
    allNatBelow 18 (fun a =>
      killAnyRoot adjX1 18 262143 r 5 1 3 15 a &&
      killAnyRoot adjX1 18 262143 r 5 15 16 3 a &&
      killAnyRoot adjX1 18 262143 r 5 3 4 15 a) &&
    allNatBelow 18 (fun b => allNatBelow (b + 1) (fun a =>
      if (a == 17 && b == 17) ||
         ((haX a + haX b) % 3 != 0) ||
         ((charJVal coreX 0 a + charJVal coreX 0 b) % 4 != 0) then true
      else killAnyRoot adjX1 18 262143 r 5 15 16 a b)) &&
    killAnyRoot adjX1 18 262143 r 5 15 15 15 15 &&
    killAnyRoot adjX1 18 262143 r 5 3 3 3 15 = true := by
  decide

private theorem certX1_stepB :
    let g := specX.specGVal 0
    let N := specX.specN 0
    let tG := (g 15 + g 16 + g 17 + g 17) % N
    allNatBelow 18 (fun u4 => allNatBelow u4 (fun u3 => allNatBelow u3 (fun u2 => allNatBelow u2 (fun u1 =>
      decide ((charJVal coreX 0 u1 + charJVal coreX 0 u2 + charJVal coreX 0 u3 + charJVal coreX 0 u4) % 4 ≠ 0) ||
      decide ((haX u1 + haX u2 + haX u3 + haX u4) % 3 ≠ 0) ||
      decide ((g u1 + g u2 + g u3 + g u4) % N ≠ tG) ||
      dharNoPosRank adjX1 18 262143 0 1 2 u1 u2 u3 u4)))) = true := by
  decide

theorem graphX1_unique_deg4 : ∀ D : Fin 18 → Int, IsEffective D → divDeg D = 4 → HasPosRank (graphX 1) D →
    LinEquiv (graphX 1) D (div4 18 15 16 17 17) := by
  intro D _ hDeg hPos
  have hRoots : ∀ p ∈ ([(8,256),(0,1),(1,2)] : List (Nat × Nat)), p.1 < 18 ∧ p.2 = 2 ^ p.1 := by decide
  have hA := certX1_stepA; simp only [Bool.and_eq_true] at hA
  obtain ⟨⟨⟨hA1, hA2⟩, hK15⟩, hK333⟩ := hA
  have hSwT := checkSwap_sound (graphX 1) 3 4 (by omega) (by omega) swapX1_t
  have hSw0 := checkSwap_sound (graphX 1) 15 16 (by omega) (by omega) swapX1_0
  rw [graphX_succ_eq_chainGraph 0] at hPos hSwT hSw0 ⊢
  have hKill : ∀ c0 c1 c2 c3, killAnyRoot adjX1 18 262143 [(8,256),(0,1),(1,2)] 5 c0 c1 c2 c3 = true →
      ¬ HasPosRank (chainGraph coreX 1 18) (div4 18 c0 c1 c2 c3) := fun c0 c1 c2 c3 h => by
    have hk := killAnyRoot_sound (graphX 1) adjX1 adjX1_ok _ hRoots 5 c0 c1 c2 c3 h
    rwa [graphX_succ_eq_chainGraph 0] at hk
  have hSuppT : ∀ v : Fin 18, v ≠ ⟨3, by omega⟩ → v ≠ ⟨4, by omega⟩ → haX v.val = 0 := fun v h1 h2 => by
    unfold haX; rw [ite_eq_right (fun h => h1 (Fin.ext h)), ite_eq_right (fun h => h2 (Fin.ext h))]
  have hSupp0 : ∀ v : Fin 18, v ≠ ⟨15, by omega⟩ → v ≠ ⟨16, by omega⟩ → charJ coreX 0 v = 0 := fun v h1 h2 =>
    charJ_eq_zero_of_not_interior coreX 0 v (fun h => by dsimp [isInteriorOf, coreX] at h; rcases h with p | p <;> first | exact h1 (Fin.ext p) | exact h2 (Fin.ext p))
  by_cases h3 : (3 : Int) ∣ evalChar (fun u => haX u.val) D
  · by_cases hJ0 : (4 : Int) ∣ evalChar (charJ coreX 0) D
    · rcases extract_diamond_div coreX 0 0 (hnX 0) (by omega) hDeg hPos hJ0 with h4x | ⟨u1, u2, h12, hu2, hEq, hPosE⟩
      · exact absurd h4x (hKill 15 15 15 15 hK15)
      · by_cases h17 : u1 = 17 ∧ u2 = 17
        · rcases h17 with ⟨rfl, rfl⟩; exact hEq
        · exfalso
          have hm3 := div4_pair_emod_zero haX 3 (haX_harmonic 0 18 (hnX 0)) h3
            (by dsimp [coreX]; omega) (by dsimp [coreX]; omega) (by omega) hu2 hEq (by decide)
          have hm0 := div4_pair_emod_zero (charJVal coreX 0) 4 (charJ_harmonic coreX 0 18 (hnX 0) 0 (by omega)) hJ0
            (by dsimp [coreX]; omega) (by dsimp [coreX]; omega) (by omega) hu2 hEq (by decide)
          have hrow := allNatBelow_iff.mp (allNatBelow_iff.mp hA2 u2 hu2) u1 (by omega)
          have h1 : (u1 == 17 && u2 == 17) = false := by
            by_cases ha : u1 = 17 <;> by_cases hb : u2 = 17 <;> simp [ha, hb] at h17 ⊢
          have hskip : ((u1 == 17 && u2 == 17) || ((haX u1 + haX u2) % 3 != 0) ||
              ((charJVal coreX 0 u1 + charJVal coreX 0 u2) % 4 != 0)) = false := by simp [h1, hm3, hm0]
          simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrow
          exact hKill 15 16 u1 u2 hrow hPosE
    · exfalso
      rcases extract_twin3_nondivJ0 0 18 (hnX 0) hSw0 hDeg hPos h3 hJ0 with h333 | ⟨u, hu, hPosE⟩
      · exact hKill 3 3 3 15 hK333 h333
      · have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
        exact hKill 3 4 15 u hrow.2 hPosE
  · exfalso
    by_cases hJ0 : (4 : Int) ∣ evalChar (charJ coreX 0) D
    · obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreX 0 0 (hnX 0) (by omega)
        ⟨3, by omega⟩ ⟨4, by omega⟩ (by dsimp [coreX]; omega) hSwT (fun u => haX u.val) 3
        (haX_harmonic 0 18 (hnX 0)) hSuppT hDeg hPos hJ0 h3 (hKill 15 15 15 15 hK15)
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 15 16 3 u hrow.1.2 hPosE
    · obtain ⟨u, hu, hPosE⟩ := extract_two_nondiv (chainGraph coreX 1 18)
        ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨15, by omega⟩ ⟨16, by omega⟩
        ⟨finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega),
         finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega)⟩
        hSwT hSw0 (fun u => haX u.val) (charJ coreX 0) 3 4
        (haX_harmonic 0 18 (hnX 0)) (charJ_harmonic coreX 0 18 (hnX 0) 0 (by omega))
        hSuppT hSupp0 hDeg hPos h3 hJ0
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 1 3 15 u hrow.1.1 hPosE

theorem graphX1_gon_ge_4 : ∀ D : Fin 18 → Int, IsEffective D → HasPosRank (graphX 1) D → 4 ≤ divDeg D := by
  have hH : IsHarmonicMod (graphX 1) (specX.specN 0) (specX.specG 0 18) := by
    rw [graphX_succ_eq_chainGraph 0]; exact specX.specG_harmonic 0 18 (hnX 0)
  exact gon_ge_4_of_unique_deg4 (by omega) (graphX 1) (div4 18 15 16 17 17) graphX1_unique_deg4
    (specX.specG 0 18) (specX.specN 0) hH (by decide)

theorem graphX1_mfgon_ge_5 : ∀ D : Fin 18 → Int, IsMultFree D → HasPosRank (graphX 1) D → 5 ≤ divDeg D := by
  apply mfgon_ge_5_from_unique (by omega) (graphX 1) (div4 18 15 16 17 17) graphX1_unique_deg4 graphX1_gon_ge_4
  intro u1 u2 u3 u4 h12 h23 h34 hEq hPos
  have hB := allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certX1_stepB u4.val u4.isLt) u3.val h34) u2.val h23) u1.val h12
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hB
  have hEq' := hEq; rw [graphX_succ_eq_chainGraph 0] at hEq'
  rcases hB with ((h1 | h2) | h3) | h4
  · exact h1 (div4_char_emod_zero (charJVal coreX 0) 4 (by omega) (charJ_harmonic coreX 0 18 (hnX 0) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq' (by decide))
  · exact h2 (div4_char_emod_zero haX 3 (by omega) (haX_harmonic 0 18 (hnX 0))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq' (by decide))
  · exact h3 (div4_char_emod_eq (specX.specGVal 0) (specX.specN 0) (specX.specN_pos 0) (specX.specG_harmonic 0 18 (hnX 0))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq')
  · exact dharNoPosRank_sound (graphX 1) adjX1 adjX1_ok 0 (by omega) 2 u1.val u2.val u3.val u4.val h4 hPos

private theorem certX2_stepA :
    let r : List (Nat × Nat) := [(20,1048576),(5,32)]
    allNatBelow 22 (fun a =>
      killAnyRoot adjX2 22 4194303 r 5 1 3 15 a &&
      killAnyRoot adjX2 22 4194303 r 5 15 16 3 a &&
      killAnyRoot adjX2 22 4194303 r 5 3 4 15 a &&
      killAnyRoot adjX2 22 4194303 r 5 15 16 19 a) &&
    allNatBelow 22 (fun b => allNatBelow (b + 1) (fun a =>
      if (a == 21 && b == 21) ||
         ((haX a + haX b) % 3 != 0) ||
         ((charJVal coreX 0 a + charJVal coreX 0 b) % 4 != 0) ||
         ((charJVal coreX 1 a + charJVal coreX 1 b) % 4 != 0) then true
      else killAnyRoot adjX2 22 4194303 r 5 15 16 a b)) &&
    killAnyRoot adjX2 22 4194303 r 5 15 15 15 15 &&
    killAnyRoot adjX2 22 4194303 r 5 3 3 3 15 = true := by
  decide

private theorem certX2_stepB :
    let g1 := specG1Val specX 1
    let M := 8 * specX.specN 1
    let tG := (g1 15 + g1 16 + g1 21 + g1 21) % M
    allNatBelow 22 (fun u4 => allNatBelow u4 (fun u3 => allNatBelow u3 (fun u2 => allNatBelow u2 (fun u1 =>
      decide ((charJVal coreX 0 u1 + charJVal coreX 0 u2 + charJVal coreX 0 u3 + charJVal coreX 0 u4) % 4 ≠ 0) ||
      decide ((charJVal coreX 1 u1 + charJVal coreX 1 u2 + charJVal coreX 1 u3 + charJVal coreX 1 u4) % 4 ≠ 0) ||
      decide ((charKVal coreX 0 u1 + charKVal coreX 0 u2 + charKVal coreX 0 u3 + charKVal coreX 0 u4) % 8 ≠ 0) ||
      decide ((haX u1 + haX u2 + haX u3 + haX u4) % 3 ≠ 0) ||
      decide ((g1 u1 + g1 u2 + g1 u3 + g1 u4) % M ≠ tG))))) = true := by
  decide

theorem graphX2_unique_deg4 : ∀ D : Fin 22 → Int, IsEffective D → divDeg D = 4 → HasPosRank (graphX 2) D →
    LinEquiv (graphX 2) D (div4 22 15 16 21 21) := by
  intro D _ hDeg hPos
  have hRoots : ∀ p ∈ ([(20,1048576),(5,32)] : List (Nat × Nat)), p.1 < 22 ∧ p.2 = 2 ^ p.1 := by decide
  have hA := certX2_stepA; simp only [Bool.and_eq_true] at hA
  obtain ⟨⟨⟨hA1, hA2⟩, hK15⟩, hK333⟩ := hA
  have hSwT := checkSwap_sound (graphX 2) 3 4 (by omega) (by omega) swapX2_t
  have hSw0 := checkSwap_sound (graphX 2) 15 16 (by omega) (by omega) swapX2_0
  have hSw1 := checkSwap_sound (graphX 2) 19 20 (by omega) (by omega) swapX2_1
  rw [graphX_succ_eq_chainGraph 1] at hPos hSwT hSw0 hSw1 ⊢
  have hKill : ∀ c0 c1 c2 c3, killAnyRoot adjX2 22 4194303 [(20,1048576),(5,32)] 5 c0 c1 c2 c3 = true →
      ¬ HasPosRank (chainGraph coreX 2 22) (div4 22 c0 c1 c2 c3) := fun c0 c1 c2 c3 h => by
    have hk := killAnyRoot_sound (graphX 2) adjX2 adjX2_ok _ hRoots 5 c0 c1 c2 c3 h
    rwa [graphX_succ_eq_chainGraph 1] at hk
  have hSuppT : ∀ v : Fin 22, v ≠ ⟨3, by omega⟩ → v ≠ ⟨4, by omega⟩ → haX v.val = 0 := fun v h1 h2 => by
    unfold haX; rw [ite_eq_right (fun h => h1 (Fin.ext h)), ite_eq_right (fun h => h2 (Fin.ext h))]
  have hSuppJ : ∀ j (hj : j < 2) (v : Fin 22), v ≠ ⟨14 + 4 * j + 1, by omega⟩ → v ≠ ⟨14 + 4 * j + 2, by omega⟩ → charJ coreX j v = 0 :=
    fun j _ v h1 h2 => charJ_eq_zero_of_not_interior coreX j v (fun h => by dsimp [isInteriorOf, coreX] at h; rcases h with p | p <;> first | exact h1 (Fin.ext p) | exact h2 (Fin.ext p))
  by_cases h3 : (3 : Int) ∣ evalChar (fun u => haX u.val) D
  · by_cases hJ0 : (4 : Int) ∣ evalChar (charJ coreX 0) D
    · by_cases hJ1 : (4 : Int) ∣ evalChar (charJ coreX 1) D
      · rcases extract_diamond_div coreX 1 0 (hnX 1) (by omega) hDeg hPos hJ0 with h4x | ⟨u1, u2, h12, hu2, hEq, hPosE⟩
        · exact absurd h4x (hKill 15 15 15 15 hK15)
        · by_cases h21 : u1 = 21 ∧ u2 = 21
          · rcases h21 with ⟨rfl, rfl⟩; exact hEq
          · exfalso
            have hm3 := div4_pair_emod_zero haX 3 (haX_harmonic 1 22 (hnX 1)) h3
              (by dsimp [coreX]; omega) (by dsimp [coreX]; omega) (by omega) hu2 hEq (by decide)
            have hm0 := div4_pair_emod_zero (charJVal coreX 0) 4 (charJ_harmonic coreX 1 22 (hnX 1) 0 (by omega)) hJ0
              (by dsimp [coreX]; omega) (by dsimp [coreX]; omega) (by omega) hu2 hEq (by decide)
            have hm1 := div4_pair_emod_zero (charJVal coreX 1) 4 (charJ_harmonic coreX 1 22 (hnX 1) 1 (by omega)) hJ1
              (by dsimp [coreX]; omega) (by dsimp [coreX]; omega) (by omega) hu2 hEq (by decide)
            have hrow := allNatBelow_iff.mp (allNatBelow_iff.mp hA2 u2 hu2) u1 (by omega)
            have h1 : (u1 == 21 && u2 == 21) = false := by
              by_cases ha : u1 = 21 <;> by_cases hb : u2 = 21 <;> simp [ha, hb] at h21 ⊢
            have hskip : ((u1 == 21 && u2 == 21) || ((haX u1 + haX u2) % 3 != 0) ||
                ((charJVal coreX 0 u1 + charJVal coreX 0 u2) % 4 != 0) ||
                ((charJVal coreX 1 u1 + charJVal coreX 1 u2) % 4 != 0)) = false := by simp [h1, hm3, hm0, hm1]
            simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrow
            exact hKill 15 16 u1 u2 hrow hPosE
      · exfalso
        obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreX 1 0 (hnX 1) (by omega)
          ⟨19, by omega⟩ ⟨20, by omega⟩ (by dsimp [coreX]; omega) hSw1 (charJ coreX 1) 4
          (charJ_harmonic coreX 1 22 (hnX 1) 1 (by omega)) (hSuppJ 1 (by omega)) hDeg hPos hJ0 hJ1 (hKill 15 15 15 15 hK15)
        have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
        exact hKill 15 16 19 u hrow.2 hPosE
    · exfalso
      rcases extract_twin3_nondivJ0 1 22 (hnX 1) hSw0 hDeg hPos h3 hJ0 with h333 | ⟨u, hu, hPosE⟩
      · exact hKill 3 3 3 15 hK333 h333
      · have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
        exact hKill 3 4 15 u hrow.1.2 hPosE
  · exfalso
    by_cases hJ0 : (4 : Int) ∣ evalChar (charJ coreX 0) D
    · obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreX 1 0 (hnX 1) (by omega)
        ⟨3, by omega⟩ ⟨4, by omega⟩ (by dsimp [coreX]; omega) hSwT (fun u => haX u.val) 3
        (haX_harmonic 1 22 (hnX 1)) hSuppT hDeg hPos hJ0 h3 (hKill 15 15 15 15 hK15)
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 15 16 3 u hrow.1.1.2 hPosE
    · obtain ⟨u, hu, hPosE⟩ := extract_two_nondiv (chainGraph coreX 2 22)
        ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨15, by omega⟩ ⟨16, by omega⟩
        ⟨finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega),
         finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega)⟩
        hSwT hSw0 (fun u => haX u.val) (charJ coreX 0) 3 4
        (haX_harmonic 1 22 (hnX 1)) (charJ_harmonic coreX 1 22 (hnX 1) 0 (by omega))
        hSuppT (hSuppJ 0 (by omega)) hDeg hPos h3 hJ0
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 1 3 15 u hrow.1.1.1 hPosE

theorem graphX2_gon_ge_4 : ∀ D : Fin 22 → Int, IsEffective D → HasPosRank (graphX 2) D → 4 ≤ divDeg D := by
  have hH : IsHarmonicMod (graphX 2) (specX.specN 1) (specX.specG 1 22) := by
    rw [graphX_succ_eq_chainGraph 1]; exact specX.specG_harmonic 1 22 (hnX 1)
  exact gon_ge_4_of_unique_deg4 (by omega) (graphX 2) (div4 22 15 16 21 21) graphX2_unique_deg4
    (specX.specG 1 22) (specX.specN 1) hH (by decide)

theorem graphX2_mfgon_ge_5 : ∀ D : Fin 22 → Int, IsMultFree D → HasPosRank (graphX 2) D → 5 ≤ divDeg D := by
  apply mfgon_ge_5_from_unique (by omega) (graphX 2) (div4 22 15 16 21 21) graphX2_unique_deg4 graphX2_gon_ge_4
  intro u1 u2 u3 u4 h12 h23 h34 hEq _
  have hB := allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certX2_stepB u4.val u4.isLt) u3.val h34) u2.val h23) u1.val h12
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hB
  rw [graphX_succ_eq_chainGraph 1] at hEq
  rcases hB with (((h1 | h2) | h3) | h4) | h5
  · exact h1 (div4_char_emod_zero (charJVal coreX 0) 4 (by omega) (charJ_harmonic coreX 1 22 (hnX 1) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h2 (div4_char_emod_zero (charJVal coreX 1) 4 (by omega) (charJ_harmonic coreX 1 22 (hnX 1) 1 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h3 (div4_char_emod_zero (charKVal coreX 0) 8 (by omega) (charK_harmonic coreX 1 22 (hnX 1) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h4 (div4_char_emod_zero haX 3 (by omega) (haX_harmonic 1 22 (hnX 1))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · have hMpos : 0 < 8 * specX.specN 1 := by have := specX.specN_pos 1; omega
    exact h5 (div4_char_emod_eq (specG1Val specX 1) (8 * specX.specN 1) hMpos (specX.specG1_harmonic 1 22 (by omega) (hnX 1))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq)

private theorem certX3_stepA :
    let r : List (Nat × Nat) := [(24,16777216),(5,32)]
    allNatBelow 26 (fun a =>
      killAnyRoot adjX3 26 67108863 r 5 1 3 15 a &&
      killAnyRoot adjX3 26 67108863 r 5 15 16 3 a &&
      killAnyRoot adjX3 26 67108863 r 5 3 4 15 a &&
      killAnyRoot adjX3 26 67108863 r 5 15 16 19 a &&
      killAnyRoot adjX3 26 67108863 r 5 15 16 23 a) &&
    allNatBelow 26 (fun b => allNatBelow (b + 1) (fun a =>
      if (a == 25 && b == 25) ||
         ((haX a + haX b) % 3 != 0) ||
         ((charJVal coreX 0 a + charJVal coreX 0 b) % 4 != 0) ||
         ((charJVal coreX 1 a + charJVal coreX 1 b) % 4 != 0) ||
         ((charJVal coreX 2 a + charJVal coreX 2 b) % 4 != 0) then true
      else killAnyRoot adjX3 26 67108863 r 5 15 16 a b)) &&
    killAnyRoot adjX3 26 67108863 r 5 15 15 15 15 &&
    killAnyRoot adjX3 26 67108863 r 5 3 3 3 15 = true := by
  decide

private theorem certX3_stepB :
    let g1 := specG1Val specX 2
    let M := 8 * specX.specN 2
    let tG := (g1 15 + g1 16 + g1 25 + g1 25) % M
    allNatBelow 26 (fun u4 => allNatBelow u4 (fun u3 => allNatBelow u3 (fun u2 => allNatBelow u2 (fun u1 =>
      decide ((charJVal coreX 0 u1 + charJVal coreX 0 u2 + charJVal coreX 0 u3 + charJVal coreX 0 u4) % 4 ≠ 0) ||
      decide ((charJVal coreX 1 u1 + charJVal coreX 1 u2 + charJVal coreX 1 u3 + charJVal coreX 1 u4) % 4 ≠ 0) ||
      decide ((charJVal coreX 2 u1 + charJVal coreX 2 u2 + charJVal coreX 2 u3 + charJVal coreX 2 u4) % 4 ≠ 0) ||
      decide ((charKVal coreX 0 u1 + charKVal coreX 0 u2 + charKVal coreX 0 u3 + charKVal coreX 0 u4) % 8 ≠ 0) ||
      decide ((charKVal coreX 1 u1 + charKVal coreX 1 u2 + charKVal coreX 1 u3 + charKVal coreX 1 u4) % 8 ≠ 0) ||
      decide ((haX u1 + haX u2 + haX u3 + haX u4) % 3 ≠ 0) ||
      decide ((g1 u1 + g1 u2 + g1 u3 + g1 u4) % M ≠ tG))))) = true := by
  decide

theorem graphX3_unique_deg4 : ∀ D : Fin 26 → Int, IsEffective D → divDeg D = 4 → HasPosRank (graphX 3) D →
    LinEquiv (graphX 3) D (div4 26 15 16 25 25) := by
  intro D _ hDeg hPos
  have hRoots : ∀ p ∈ ([(24,16777216),(5,32)] : List (Nat × Nat)), p.1 < 26 ∧ p.2 = 2 ^ p.1 := by decide
  have hA := certX3_stepA; simp only [Bool.and_eq_true] at hA
  obtain ⟨⟨⟨hA1, hA2⟩, hK15⟩, hK333⟩ := hA
  have hSwT := checkSwap_sound (graphX 3) 3 4 (by omega) (by omega) swapX3_t
  have hSw0 := checkSwap_sound (graphX 3) 15 16 (by omega) (by omega) swapX3_0
  have hSw1 := checkSwap_sound (graphX 3) 19 20 (by omega) (by omega) swapX3_1
  have hSw2 := checkSwap_sound (graphX 3) 23 24 (by omega) (by omega) swapX3_2
  rw [graphX_succ_eq_chainGraph 2] at hPos hSwT hSw0 hSw1 hSw2 ⊢
  have hKill : ∀ c0 c1 c2 c3, killAnyRoot adjX3 26 67108863 [(24,16777216),(5,32)] 5 c0 c1 c2 c3 = true →
      ¬ HasPosRank (chainGraph coreX 3 26) (div4 26 c0 c1 c2 c3) := fun c0 c1 c2 c3 h => by
    have hk := killAnyRoot_sound (graphX 3) adjX3 adjX3_ok _ hRoots 5 c0 c1 c2 c3 h
    rwa [graphX_succ_eq_chainGraph 2] at hk
  have hSuppT : ∀ v : Fin 26, v ≠ ⟨3, by omega⟩ → v ≠ ⟨4, by omega⟩ → haX v.val = 0 := fun v h1 h2 => by
    unfold haX; rw [ite_eq_right (fun h => h1 (Fin.ext h)), ite_eq_right (fun h => h2 (Fin.ext h))]
  have hSuppJ : ∀ j (hj : j < 3) (v : Fin 26), v ≠ ⟨14 + 4 * j + 1, by omega⟩ → v ≠ ⟨14 + 4 * j + 2, by omega⟩ → charJ coreX j v = 0 :=
    fun j _ v h1 h2 => charJ_eq_zero_of_not_interior coreX j v (fun h => by dsimp [isInteriorOf, coreX] at h; rcases h with p | p <;> first | exact h1 (Fin.ext p) | exact h2 (Fin.ext p))
  by_cases h3 : (3 : Int) ∣ evalChar (fun u => haX u.val) D
  · by_cases hJ0 : (4 : Int) ∣ evalChar (charJ coreX 0) D
    · by_cases hJ1 : (4 : Int) ∣ evalChar (charJ coreX 1) D
      · by_cases hJ2 : (4 : Int) ∣ evalChar (charJ coreX 2) D
        · rcases extract_diamond_div coreX 2 0 (hnX 2) (by omega) hDeg hPos hJ0 with h4x | ⟨u1, u2, h12, hu2, hEq, hPosE⟩
          · exact absurd h4x (hKill 15 15 15 15 hK15)
          · by_cases h25 : u1 = 25 ∧ u2 = 25
            · rcases h25 with ⟨rfl, rfl⟩; exact hEq
            · exfalso
              have hm3 := div4_pair_emod_zero haX 3 (haX_harmonic 2 26 (hnX 2)) h3
                (by dsimp [coreX]; omega) (by dsimp [coreX]; omega) (by omega) hu2 hEq (by decide)
              have hm0 := div4_pair_emod_zero (charJVal coreX 0) 4 (charJ_harmonic coreX 2 26 (hnX 2) 0 (by omega)) hJ0
                (by dsimp [coreX]; omega) (by dsimp [coreX]; omega) (by omega) hu2 hEq (by decide)
              have hm1 := div4_pair_emod_zero (charJVal coreX 1) 4 (charJ_harmonic coreX 2 26 (hnX 2) 1 (by omega)) hJ1
                (by dsimp [coreX]; omega) (by dsimp [coreX]; omega) (by omega) hu2 hEq (by decide)
              have hm2 := div4_pair_emod_zero (charJVal coreX 2) 4 (charJ_harmonic coreX 2 26 (hnX 2) 2 (by omega)) hJ2
                (by dsimp [coreX]; omega) (by dsimp [coreX]; omega) (by omega) hu2 hEq (by decide)
              have hrow := allNatBelow_iff.mp (allNatBelow_iff.mp hA2 u2 hu2) u1 (by omega)
              have h1 : (u1 == 25 && u2 == 25) = false := by
                by_cases ha : u1 = 25 <;> by_cases hb : u2 = 25 <;> simp [ha, hb] at h25 ⊢
              have hskip : ((u1 == 25 && u2 == 25) || ((haX u1 + haX u2) % 3 != 0) ||
                  ((charJVal coreX 0 u1 + charJVal coreX 0 u2) % 4 != 0) ||
                  ((charJVal coreX 1 u1 + charJVal coreX 1 u2) % 4 != 0) ||
                  ((charJVal coreX 2 u1 + charJVal coreX 2 u2) % 4 != 0)) = false := by simp [h1, hm3, hm0, hm1, hm2]
              simp only [hskip, Bool.false_eq_true, ↓reduceIte] at hrow
              exact hKill 15 16 u1 u2 hrow hPosE
        · exfalso
          obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreX 2 0 (hnX 2) (by omega)
            ⟨23, by omega⟩ ⟨24, by omega⟩ (by dsimp [coreX]; omega) hSw2 (charJ coreX 2) 4
            (charJ_harmonic coreX 2 26 (hnX 2) 2 (by omega)) (hSuppJ 2 (by omega)) hDeg hPos hJ0 hJ2 (hKill 15 15 15 15 hK15)
          have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
          exact hKill 15 16 23 u hrow.2 hPosE
      · exfalso
        obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreX 2 0 (hnX 2) (by omega)
          ⟨19, by omega⟩ ⟨20, by omega⟩ (by dsimp [coreX]; omega) hSw1 (charJ coreX 1) 4
          (charJ_harmonic coreX 2 26 (hnX 2) 1 (by omega)) (hSuppJ 1 (by omega)) hDeg hPos hJ0 hJ1 (hKill 15 15 15 15 hK15)
        have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
        exact hKill 15 16 19 u hrow.1.2 hPosE
    · exfalso
      rcases extract_twin3_nondivJ0 2 26 (hnX 2) hSw0 hDeg hPos h3 hJ0 with h333 | ⟨u, hu, hPosE⟩
      · exact hKill 3 3 3 15 hK333 h333
      · have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
        exact hKill 3 4 15 u hrow.1.1.2 hPosE
  · exfalso
    by_cases hJ0 : (4 : Int) ∣ evalChar (charJ coreX 0) D
    · obtain ⟨u, hu, hPosE⟩ := extract_diamond_nondiv coreX 2 0 (hnX 2) (by omega)
        ⟨3, by omega⟩ ⟨4, by omega⟩ (by dsimp [coreX]; omega) hSwT (fun u => haX u.val) 3
        (haX_harmonic 2 26 (hnX 2)) hSuppT hDeg hPos hJ0 h3 (hKill 15 15 15 15 hK15)
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 15 16 3 u hrow.1.1.1.2 hPosE
    · obtain ⟨u, hu, hPosE⟩ := extract_two_nondiv (chainGraph coreX 3 26)
        ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨15, by omega⟩ ⟨16, by omega⟩
        ⟨finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega),
         finNe (by omega), finNe (by omega), finNe (by omega), finNe (by omega)⟩
        hSwT hSw0 (fun u => haX u.val) (charJ coreX 0) 3 4
        (haX_harmonic 2 26 (hnX 2)) (charJ_harmonic coreX 2 26 (hnX 2) 0 (by omega))
        hSuppT (hSuppJ 0 (by omega)) hDeg hPos h3 hJ0
      have hrow := allNatBelow_iff.mp hA1 u hu; simp only [Bool.and_eq_true] at hrow
      exact hKill 1 3 15 u hrow.1.1.1.1 hPosE

theorem graphX3_mfgon_ge_5 : ∀ D : Fin 26 → Int, IsMultFree D → HasPosRank (graphX 3) D → 5 ≤ divDeg D := by
  apply mfgon_ge_5_from_unique (by omega) (graphX 3) (div4 26 15 16 25 25) graphX3_unique_deg4 (graphX_gon_ge_4_ge3 3 (by omega))
  intro u1 u2 u3 u4 h12 h23 h34 hEq _
  have hB := allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certX3_stepB u4.val u4.isLt) u3.val h34) u2.val h23) u1.val h12
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hB
  rw [graphX_succ_eq_chainGraph 2] at hEq
  rcases hB with (((((h1 | h2) | h3) | h4) | h5) | h6) | h7
  · exact h1 (div4_char_emod_zero (charJVal coreX 0) 4 (by omega) (charJ_harmonic coreX 2 26 (hnX 2) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h2 (div4_char_emod_zero (charJVal coreX 1) 4 (by omega) (charJ_harmonic coreX 2 26 (hnX 2) 1 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h3 (div4_char_emod_zero (charJVal coreX 2) 4 (by omega) (charJ_harmonic coreX 2 26 (hnX 2) 2 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h4 (div4_char_emod_zero (charKVal coreX 0) 8 (by omega) (charK_harmonic coreX 2 26 (hnX 2) 0 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h5 (div4_char_emod_zero (charKVal coreX 1) 8 (by omega) (charK_harmonic coreX 2 26 (hnX 2) 1 (by omega))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · exact h6 (div4_char_emod_zero haX 3 (by omega) (haX_harmonic 2 26 (hnX 2))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq (by decide))
  · have hMpos : 0 < 8 * specX.specN 2 := by have := specX.specN_pos 2; omega
    exact h7 (div4_char_emod_eq (specG1Val specX 2) (8 * specX.specN 2) hMpos (specX.specG1_harmonic 2 26 (by omega) (hnX 2))
      u1.isLt u2.isLt u3.isLt u4.isLt (by omega) (by omega) (by omega) (by omega) hEq)

/-! ### Part 5: Complete All-`t` Lower Bounds for `W_t` and `X_t` -/

/-- Unconditional `gon(W_t) ≥ 4` for ALL `t : Nat`. -/
theorem graphW_gon_ge_4 (t : Nat) :
    ∀ D : Fin (12 + 4 * t) → Int, IsEffective D → HasPosRank (graphW t) D → 4 ≤ divDeg D := by
  match t with
  | 0 => exact graphW0_gon_ge_4
  | 1 => exact graphW1_gon_ge_4
  | t' + 2 => exact graphW_gon_ge_4_ge2 (t' + 2) (by omega)

/-- Unconditional `mfgon(W_t) ≥ 5` for ALL `t : Nat`. -/
theorem graphW_mfgon_ge_5 (t : Nat) :
    ∀ D : Fin (12 + 4 * t) → Int, IsMultFree D → HasPosRank (graphW t) D → 5 ≤ divDeg D := by
  match t with
  | 0 => exact graphW0_mfgon_ge_5
  | 1 => exact graphW1_mfgon_ge_5
  | 2 => exact graphW2_mfgon_ge_5
  | t' + 3 => exact graphW_mfgon_ge_5_ge3 (t' + 3) (by omega)

/-- Unconditional `gon(X_t) ≥ 4` for ALL `t : Nat`. -/
theorem graphX_gon_ge_4 (t : Nat) :
    ∀ D : Fin (14 + 4 * t) → Int, IsEffective D → HasPosRank (graphX t) D → 4 ≤ divDeg D := by
  match t with
  | 0 => exact graphX0_gon_ge_4
  | 1 => exact graphX1_gon_ge_4
  | 2 => exact graphX2_gon_ge_4
  | t' + 3 => exact graphX_gon_ge_4_ge3 (t' + 3) (by omega)

/-- Unconditional `mfgon(X_t) ≥ 5` for ALL `t : Nat`. -/
theorem graphX_mfgon_ge_5 (t : Nat) :
    ∀ D : Fin (14 + 4 * t) → Int, IsMultFree D → HasPosRank (graphX t) D → 5 ≤ divDeg D := by
  match t with
  | 0 => exact graphX0_mfgon_ge_5
  | 1 => exact graphX1_mfgon_ge_5
  | 2 => exact graphX2_mfgon_ge_5
  | 3 => exact graphX3_mfgon_ge_5
  | t' + 4 => exact graphX_mfgon_ge_5_ge4 (t' + 4) (by omega)

end CubicGonalityGap45
