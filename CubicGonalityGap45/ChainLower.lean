/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubicGonalityGap45.ChainLowerCore

/-!
# Symbolic Lower Bounds (`gon ≥ 4` for `k ≥ 3`, `mfgon ≥ 5` for `k ≥ 4`) on `W_t` and `X_t`

Pure core Lean 4 (zero Mathlib) proof of the unconditional infinite-family lower bounds:
* Generic classification of chip positions on `chainGraph C (k'+1) n` into core (`H`),
  interior (`x_j, y_j`), connectors (`Y_i = {b_i, a_{i+1}}`), and end vertices (`a_0, b_{k-1}`).
* Generic `spec_gon_ge_4` (`k' ≥ 2`, i.e., `k ≥ 3`): 100% pure algebra via `spec_separation`
  and `two_step_window_absurd`.
* Generic `spec_step1_J_zero`, `spec_step3_K_zero`, `spec_step4_fold_unique`, and
  `spec_mfgon_ge_5` (`k' ≥ 3`, i.e., `k ≥ 4`): `Step 4(a)` uses `three_step_window_absurd`
  (zero finite tables), `Step 4(b)` and `Part C` use tiny core residue tables + universal
  `specG1` parity lift + optional mod-3 twin character.
* Instantiation for `W_t` (`t ≥ 2` for `gon ≥ 4`, `t ≥ 3` for `mfgon ≥ 5`) and
  `X_t` (`t ≥ 3` for `gon ≥ 4`, `t ≥ 4` for `mfgon ≥ 5`).
-/

@[expose] public section

namespace CubicGonalityGap45

/-! ### Vertex Classification and `gRepMod` Representatives -/

/-- Exact integer representative `s * chainC(v) + Hv(v)` of `specG(v) (mod N)`. -/
def gRep (S : ChainCharSpec) {n : Nat} (v : Fin n) : Int :=
  S.s * chainC S.core v.val + S.specHvExt v

/-- Shifted representative equal to `gRep(v)` everywhere except at `b_{k-1}`, where it
replaces `4*s*k` by `-c0` (congruent modulo `N = 4*s*k + c0`). -/
def gRepMod (S : ChainCharSpec) (k' : Nat) {n : Nat} (v : Fin n) : Int :=
  if v.val = S.core.base + 4 * k' + 3 then -S.c0 else gRep S v

theorem gRepMod_sub_gRep_dvd (S : ChainCharSpec) (k' n : Nat) (v : Fin n) :
    S.specN k' ∣ (gRepMod S k' v - gRep S v) := by
  unfold gRepMod
  by_cases h : v.val = S.core.base + 4 * k' + 3
  · rw [ite_eq_left h]
    unfold gRep
    have hge : ¬ (v.val < S.core.base) := by omega
    have hhv : S.specHvExt v = 0 := by
      simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, dite_eq_right hge]
    have hcb : chainC S.core v.val = 4 * (k' : Int) + 4 := by
      rw [h]; exact chainC_b S.core k'
    rw [hhv, hcb]
    refine ⟨-1, ?_⟩
    unfold ChainCharSpec.specN
    have hmul : S.s * (4 * (k' : Int) + 4) = 4 * S.s * ((k' : Int) + 1) := by
      rw [Int.mul_add, Int.mul_add, Int.mul_one, Int.mul_comm 4 S.s, Int.mul_assoc,
          Int.mul_left_comm S.s 4 (k' : Int)]
    omega
  · rw [ite_eq_right h]; exact ⟨0, by omega⟩

theorem listSumBy_gRep (S : ChainCharSpec) {n : Nat} (L : List (Fin n)) :
    S.s * listSumBy (fun v => chainC S.core v.val) L + listSumBy S.specHvExt L = listSumBy (gRep S) L := by
  induction L with
  | nil => simp [listSumBy]
  | cons x xs ih =>
    simp only [listSumBy, gRep]; rw [Int.mul_add]; omega

theorem gRep_list_dvd (S : ChainCharSpec) (k' n : Nat) (hn : n = S.core.base + 4 * (k' + 1))
    {E E' : Fin n → Int} (hEq : LinEquiv (chainGraph S.core (k' + 1) n) E E')
    (L L' : List (Fin n)) (hL : ∀ v, E v = listCountInt v L) (hL' : ∀ v, E' v = listCountInt v L') :
    S.specN k' ∣ (listSumBy (gRep S) L - listSumBy (gRep S) L') := by
  have hGeq : S.specN k' ∣ (evalChar (S.specG k' n) E - evalChar (S.specG k' n) E') :=
    harmonic_char_invariant _ _ _ (S.specG_harmonic k' n hn) hEq
  have hc1 := S.specG_eval_mod_coord k' n E
  have hc2 := S.specG_eval_mod_coord k' n E'
  have hE : S.s * divC S.core E + S.divHv E = listSumBy (gRep S) L := by
    have h1 := evalChar_of_listCount (fun v : Fin n => chainC S.core v.val) E L hL
    have h2 := evalChar_of_listCount S.specHvExt E L hL
    change divC S.core E = _ at h1; change S.divHv E = _ at h2
    rw [h1, h2]; exact listSumBy_gRep S L
  have hE' : S.s * divC S.core E' + S.divHv E' = listSumBy (gRep S) L' := by
    have h1 := evalChar_of_listCount (fun v : Fin n => chainC S.core v.val) E' L' hL'
    have h2 := evalChar_of_listCount S.specHvExt E' L' hL'
    change divC S.core E' = _ at h1; change S.divHv E' = _ at h2
    rw [h1, h2]; exact listSumBy_gRep S L'
  have hcomb := Int.dvd_sub (Int.dvd_sub hGeq hc1) (Int.dvd_neg.mpr hc2)
  have hrew : (evalChar (S.specG k' n) E - evalChar (S.specG k' n) E' -
      (evalChar (S.specG k' n) E - (S.s * divC S.core E + S.divHv E))) -
      -(evalChar (S.specG k' n) E' - (S.s * divC S.core E' + S.divHv E')) =
      listSumBy (gRep S) L - listSumBy (gRep S) L' := by omega
  rwa [hrew] at hcomb

theorem gRepMod_list_sub_gRep_dvd (S : ChainCharSpec) (k' n : Nat) (L : List (Fin n)) :
    S.specN k' ∣ (listSumBy (gRepMod S k') L - listSumBy (gRep S) L) := by
  induction L with
  | nil => simp only [listSumBy]; exact ⟨0, by omega⟩
  | cons x xs ih =>
    simp only [listSumBy]
    have hx := gRepMod_sub_gRep_dvd S k' n x
    have h := Int.dvd_add hx ih
    have hrew : (gRepMod S k' x - gRep S x) + (listSumBy (gRepMod S k') xs - listSumBy (gRep S) xs) =
        (gRepMod S k' x + listSumBy (gRepMod S k') xs) - (gRep S x + listSumBy (gRep S) xs) := by omega
    rwa [hrew] at h

theorem gRepMod_list_dvd (S : ChainCharSpec) (k' n : Nat) (hn : n = S.core.base + 4 * (k' + 1))
    {E E' : Fin n → Int} (hEq : LinEquiv (chainGraph S.core (k' + 1) n) E E')
    (L L' : List (Fin n)) (hL : ∀ v, E v = listCountInt v L) (hL' : ∀ v, E' v = listCountInt v L') :
    S.specN k' ∣ (listSumBy (gRepMod S k') L - listSumBy (gRepMod S k') L') := by
  have h1 := gRep_list_dvd S k' n hn hEq L L' hL hL'
  have h2 := gRepMod_list_sub_gRep_dvd S k' n L
  have h3 := gRepMod_list_sub_gRep_dvd S k' n L'
  have hcomb := Int.dvd_sub (Int.dvd_add h2 h1) h3
  have hrew : (listSumBy (gRepMod S k') L - listSumBy (gRep S) L +
      (listSumBy (gRep S) L - listSumBy (gRep S) L')) -
      (listSumBy (gRepMod S k') L' - listSumBy (gRep S) L') =
      listSumBy (gRepMod S k') L - listSumBy (gRepMod S k') L' := by omega
  rwa [hrew] at hcomb

/-- Vertex `v` is interior to diamond `j` (`x_j` or `y_j`). -/
def isInteriorOf (C : ChainCore) (j : Nat) {n : Nat} (v : Fin n) : Prop :=
  v.val = C.base + 4 * j + 1 ∨ v.val = C.base + 4 * j + 2

/-- Vertex `v` is in connector pair `Y_i = {b_i, a_{i+1}}` (`i < k'`). -/
def inConnY (C : ChainCore) (i : Nat) {n : Nat} (v : Fin n) : Prop :=
  v.val = C.base + 4 * i + 3 ∨ v.val = C.base + 4 * (i + 1)

instance (C : ChainCore) (i : Nat) {n : Nat} (v : Fin n) : Decidable (inConnY C i v) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Vertex `v` is in `T_0 = H ∪ {a_0, b_{k-1}}`. -/
def inT0 (C : ChainCore) (k' : Nat) {n : Nat} (v : Fin n) : Prop :=
  v.val < C.base ∨ v.val = C.base ∨ v.val = C.base + 4 * k' + 3

/-- Every vertex of `chainGraph C (k' + 1) n` is interior to some diamond `j < k' + 1`,
in some connector `Y_i` (`i < k'`), or in `T_0`. -/
theorem vertex_trichotomy (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1)) (v : Fin n) :
    (∃ j, j < k' + 1 ∧ isInteriorOf C j v) ∨
    (∃ i, i < k' ∧ inConnY C i v) ∨
    inT0 C k' v := by
  by_cases hv : v.val < C.base
  · exact Or.inr (Or.inr (Or.inl hv))
  · let d := (v.val - C.base) / 4
    let r := (v.val - C.base) % 4
    have hd : d < k' + 1 := by omega
    have h4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases h4 with hr | hr | hr | hr
    · by_cases h0 : d = 0
      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · refine Or.inr (Or.inl ⟨d - 1, by omega, Or.inr (by omega)⟩)
    · exact Or.inl ⟨d, hd, Or.inl (by omega)⟩
    · exact Or.inl ⟨d, hd, Or.inr (by omega)⟩
    · by_cases hk : d = k'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (by omega))))
      · refine Or.inr (Or.inl ⟨d, by omega, Or.inl (by omega)⟩)

theorem gRep_interior (S : ChainCharSpec) {n : Nat} {j : Nat} {v : Fin n}
    (hv : isInteriorOf S.core j v) :
    gRep S v = S.s * (4 * (j : Int) + 3) := by
  unfold gRep
  rcases hv with h1 | h2
  · have hge : ¬ (v.val < S.core.base) := by omega
    have hhv : S.specHvExt v = 0 := by simp [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, hge]
    rw [hhv, h1, chainC_x]; omega
  · have hge : ¬ (v.val < S.core.base) := by omega
    have hhv : S.specHvExt v = 0 := by simp [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, hge]
    rw [hhv, h2, chainC_y]; omega

theorem gRepMod_interior (S : ChainCharSpec) (k' : Nat) {n : Nat} {j : Nat} {v : Fin n}
    (hv : isInteriorOf S.core j v) :
    gRepMod S k' v = S.s * (4 * (j : Int) + 3) := by
  unfold gRepMod
  have hne : v.val ≠ S.core.base + 4 * k' + 3 := by rcases hv with h1 | h2 <;> omega
  rw [ite_eq_right hne]
  exact gRep_interior S hv

theorem gRepMod_inConnY (S : ChainCharSpec) (k' : Nat) {n : Nat} {i : Nat} (hi : i < k') {v : Fin n}
    (hv : inConnY S.core i v) :
    S.s * (4 * (i : Int) + 4) ≤ gRepMod S k' v ∧ gRepMod S k' v ≤ S.s * (4 * (i : Int) + 6) := by
  have hs := S.hs
  unfold gRepMod
  have hne : v.val ≠ S.core.base + 4 * k' + 3 := by rcases hv with h1 | h2 <;> omega
  rw [ite_eq_right hne]
  unfold gRep
  rcases hv with h1 | h2
  · have hge : ¬ (v.val < S.core.base) := by omega
    have hhv : S.specHvExt v = 0 := by simp [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, hge]
    rw [hhv, h1, chainC_b, Int.add_zero]
    have hle : S.s * (4 * (i : Int) + 4) ≤ S.s * (4 * (i : Int) + 6) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact ⟨Int.le_refl _, hle⟩
  · have hge : ¬ (v.val < S.core.base) := by omega
    have hhv : S.specHvExt v = 0 := by simp [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, hge]
    rw [hhv, h2, chainC_a, Int.add_zero]
    have heq : 4 * ((i + 1 : Nat) : Int) + 2 = 4 * (i : Int) + 6 := by omega
    rw [heq]
    have hle : S.s * (4 * (i : Int) + 4) ≤ S.s * (4 * (i : Int) + 6) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    exact ⟨hle, Int.le_refl _⟩

theorem gRepMod_inT0 (S : ChainCharSpec) (k' : Nat) {n : Nat} {v : Fin n}
    (hv : inT0 S.core k' v) :
    -S.c0 ≤ gRepMod S k' v ∧ gRepMod S k' v ≤ 2 * S.s := by
  have hs := S.hs; have hc0 := S.hc0_lo
  unfold gRepMod
  rcases hv with hcore | ha0 | hbk
  · rw [ite_eq_right (by omega : v.val ≠ S.core.base + 4 * k' + 3)]
    unfold gRep
    rw [chainC_core S.core hcore, Int.mul_zero, Int.zero_add]
    simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, dite_eq_left hcore]
    have hr := S.hHv_range ⟨v.val, hcore⟩
    omega
  · rw [ite_eq_right (by omega : v.val ≠ S.core.base + 4 * k' + 3)]
    unfold gRep
    have hge : ¬ (v.val < S.core.base) := by omega
    have hhv : S.specHvExt v = 0 := by simp [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, hge]
    have hca : chainC S.core v.val = 2 := by
      have : v.val = S.core.base + 4 * 0 := by omega
      rw [this, chainC_a]; omega
    rw [hhv, hca, Int.add_zero, Int.mul_comm]; omega
  · rw [ite_eq_left hbk]; omega

theorem gRepMod_core (S : ChainCharSpec) (k' : Nat) {n : Nat} {v : Fin n}
    (hv : v.val < S.core.base) :
    -S.c0 < gRepMod S k' v ∧ gRepMod S k' v ≤ 0 := by
  unfold gRepMod
  rw [ite_eq_right (by omega)]
  unfold gRep
  rw [chainC_core S.core hv, Int.mul_zero, Int.zero_add]
  simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, dite_eq_left hv]
  exact S.hHv_range ⟨v.val, hv⟩

/-! ### Local `charJ` and `charK` Evaluation Helpers -/

theorem charJ_eq_zero_of_not_interior (C : ChainCore) (j : Nat) {n : Nat} (v : Fin n)
    (hv : ¬ isInteriorOf C j v) : charJ C j v = 0 := by
  simp only [charJ, charJVal]
  have h1 : v.val ≠ C.base + 4 * j + 1 := fun h => hv (Or.inl h)
  have h2 : v.val ≠ C.base + 4 * j + 2 := fun h => hv (Or.inr h)
  rw [ite_eq_right h1, ite_eq_right h2]

theorem charJ_bounds (C : ChainCore) (j : Nat) {n : Nat} (v : Fin n) :
    charJ C j v = 1 ∨ charJ C j v = -1 ∨ charJ C j v = 0 := by
  simp only [charJ, charJVal]
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem charJ_eq_one_iff (C : ChainCore) (j : Nat) {n : Nat} (v : Fin n) :
    charJ C j v = 1 ↔ v.val = C.base + 4 * j + 1 := by
  simp only [charJ, charJVal]
  by_cases h1 : v.val = C.base + 4 * j + 1
  · rw [ite_eq_left h1]; simp [h1]
  · rw [ite_eq_right h1]
    by_cases h2 : v.val = C.base + 4 * j + 2
    · rw [ite_eq_left h2]; simp [h1]
    · rw [ite_eq_right h2]; simp [h1]

theorem charJ_eq_neg_one_iff (C : ChainCore) (j : Nat) {n : Nat} (v : Fin n) :
    charJ C j v = -1 ↔ v.val = C.base + 4 * j + 2 := by
  simp only [charJ, charJVal]
  by_cases h1 : v.val = C.base + 4 * j + 1
  · rw [ite_eq_left h1]; simp [show v.val ≠ C.base + 4 * j + 2 by omega]
  · rw [ite_eq_right h1]
    by_cases h2 : v.val = C.base + 4 * j + 2
    · rw [ite_eq_left h2]; simp [h2]
    · rw [ite_eq_right h2]; simp [h2]

theorem charK_of_nonInterior (C : ChainCore) (i : Nat) {n : Nat} (v : Fin n)
    (hni : ∀ j, ¬ isInteriorOf C j v) :
    charK C i v = if inConnY C i v then 4 else 0 := by
  simp only [charK, charKVal]
  have hj1 : charJVal C i v.val = 0 := charJ_eq_zero_of_not_interior C i v (hni i)
  have hj2 : charJVal C (i + 1) v.val = 0 := charJ_eq_zero_of_not_interior C (i + 1) v (hni (i + 1))
  rw [hj1, hj2]
  by_cases hb : v.val = C.base + 4 * i + 3
  · have hY : inConnY C i v := Or.inl hb
    rw [ite_eq_left hb, ite_eq_right (by omega), ite_eq_left hY]; omega
  · rw [ite_eq_right hb]
    by_cases ha : v.val = C.base + 4 * (i + 1)
    · have hY : inConnY C i v := Or.inr ha
      rw [ite_eq_left ha, ite_eq_left hY]; omega
    · rw [ite_eq_right ha, ite_eq_right (fun h => by rcases h with h1 | h2 <;> contradiction)]; omega

theorem charK_pair_zero (C : ChainCore) (i j : Nat) {n : Nat} (u v : Fin n)
    (hu : u.val = C.base + 4 * j + 1) (hv : v.val = C.base + 4 * j + 2) :
    charK C i u + charK C i v = 0 := by
  simp only [charK, charKVal, charJVal, hu, hv]
  rw [ite_eq_right (by omega : C.base + 4 * j + 1 ≠ C.base + 4 * i + 2),
      ite_eq_right (by omega : C.base + 4 * j + 1 ≠ C.base + 4 * (i + 1) + 2),
      ite_eq_right (by omega : C.base + 4 * j + 1 ≠ C.base + 4 * i + 3),
      ite_eq_right (by omega : C.base + 4 * j + 1 ≠ C.base + 4 * (i + 1)),
      ite_eq_right (by omega : C.base + 4 * j + 2 ≠ C.base + 4 * i + 1),
      ite_eq_right (by omega : C.base + 4 * j + 2 ≠ C.base + 4 * (i + 1) + 1),
      ite_eq_right (by omega : C.base + 4 * j + 2 ≠ C.base + 4 * i + 3),
      ite_eq_right (by omega : C.base + 4 * j + 2 ≠ C.base + 4 * (i + 1))]
  by_cases h1 : j = i
  · subst h1
    rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]; omega
  · by_cases h2 : j = i + 1
    · subst h2
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left rfl]; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega)]; omega

/-- Helper: `8*s*(j+1) - 8*s*j` step equality for `gRepMod` of `[x_j, y_j, ...]`. -/
theorem gRep_xy_step (S : ChainCharSpec) (j : Nat) :
    2 * (S.s * (4 * ((j + 1 : Nat) : Int) + 3)) - 2 * (S.s * (4 * (j : Int) + 3)) = 8 * S.s := by
  have h1 : 4 * ((j + 1 : Nat) : Int) + 3 = (4 * (j : Int) + 3) + 4 := by omega
  rw [h1, Int.mul_add, Int.mul_add]
  have h2 : 2 * (S.s * 4) = 8 * S.s := by
    rw [Int.mul_comm S.s 4, ← Int.mul_assoc, show (2 : Int) * 4 = 8 from rfl]
  omega

theorem gRep_xy_diff (S : ChainCharSpec) {j1 j2 : Nat} (hlt : j1 < j2) :
    2 * (S.s * (4 * (j2 : Int) + 3)) - 2 * (S.s * (4 * (j1 : Int) + 3)) = 8 * S.s * ((j2 - j1 : Nat) : Int) := by
  have h1 : (4 * (j2 : Int) + 3) - (4 * (j1 : Int) + 3) = 4 * ((j2 - j1 : Nat) : Int) := by omega
  have h2 : 2 * (S.s * (4 * (j2 : Int) + 3)) - 2 * (S.s * (4 * (j1 : Int) + 3)) =
      2 * (S.s * ((4 * (j2 : Int) + 3) - (4 * (j1 : Int) + 3))) := by
    rw [Int.mul_sub, Int.mul_sub]
  rw [h2, h1, ← Int.mul_assoc S.s 4, Int.mul_comm S.s 4, ← Int.mul_assoc 2 (4 * S.s), ← Int.mul_assoc 2 4 S.s,
      show (2 : Int) * 4 = 8 from rfl]

/-! ### Section 3: Generic `gon ≥ 4` for ALL `k ≥ 3` (`2 ≤ k'`) -/

/-- For ANY `ChainCharSpec` and `k' ≥ 2` (`k ≥ 3`), no effective divisor of degree `≤ 3`
has positive rank on `chainGraph S.core (k' + 1) n`. -/
theorem spec_gon_ge_4 (S : ChainCharSpec) (k' n : Nat) (hk' : 2 ≤ k')
    (hn : n = S.core.base + 4 * (k' + 1)) :
    ∀ D : Fin n → Int, IsEffective D → HasPosRank (chainGraph S.core (k' + 1) n) D → 4 ≤ divDeg D := by
  intro D hEff hPos
  apply Classical.byContradiction; intro hlt
  have hle3 : divDeg D ≤ 3 := by omega
  have hnpos : 0 < n := by omega
  obtain ⟨D0, hEff0, hDeg0, hPos0⟩ := posRank_deg_le3_to_eq3 hnpos _ D hEff hPos hle3
  let G := chainGraph S.core (k' + 1) n
  have hNpos := S.specN_pos k'
  have hs := S.hs; have hc0lo := S.hc0_lo; have hc0hi := S.hc0_hi
  -- Helper: member through x_j for any j < k' + 1
  have hMemX : ∀ j (hj : j < k' + 1), ∃ E u1 u2,
      LinEquiv G D0 E ∧ IsEffective E ∧ divDeg E = 3 ∧
      ∀ v, E v = listCountInt v [chX S.core k' n hn j hj, u1, u2] := by
    intro j hj
    obtain ⟨E, hEq, hEffE, hAt⟩ := hPos0 (chX S.core k' n hn j hj)
    have hDegE : divDeg E = 3 := by rw [hEq.divDeg_eq, hDeg0]
    obtain ⟨u1, u2, hL⟩ := effective_deg3_at hEffE hDegE hAt
    exact ⟨E, u1, u2, hEq, hEffE, hDegE, hL⟩
  -- For a non-special diamond j (4 ∣ J_j(D0)), the member through x_j must contain y_j!
  have hNonSpec : ∀ j (hj : j < k' + 1), (4 : Int) ∣ evalChar (charJ S.core j) D0 →
      ∃ E z, LinEquiv G D0 E ∧
        ∀ v, E v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, z] := by
    intro j hj hJ0
    obtain ⟨E, u1, u2, hEq, _, _, hL⟩ := hMemX j hj
    have hJeq := harmonic_char_invariant G (charJ S.core j) 4 (charJ_harmonic S.core k' n hn j hj) hEq
    have hJE : (4 : Int) ∣ evalChar (charJ S.core j) E := by
      have := Int.dvd_sub hJ0 hJeq
      rwa [show evalChar (charJ S.core j) D0 - (evalChar (charJ S.core j) D0 - evalChar (charJ S.core j) E) =
        evalChar (charJ S.core j) E by omega] at this
    rw [evalChar_of_listCount _ _ _ hL] at hJE
    simp only [listSumBy, Int.add_zero] at hJE
    have hJx : charJ S.core j (chX S.core k' n hn j hj) = 1 :=
      (charJ_eq_one_iff S.core j _).mpr (chX_val _ _ _ _ _ _)
    rw [hJx] at hJE
    rcases charJ_bounds S.core j u1 with h1 | h1 | h1 <;>
    rcases charJ_bounds S.core j u2 with h2 | h2 | h2
    · rw [h1, h2] at hJE; obtain ⟨q, hq⟩ := hJE; omega
    · have hu2 : u2 = chY S.core k' n hn j hj := Fin.ext (by rw [chY_val]; exact (charJ_eq_neg_one_iff S.core j u2).mp h2)
      refine ⟨E, u1, hEq, fun v => ?_⟩
      rw [hL v, hu2]; simp only [listCountInt]; omega
    · rw [h1, h2] at hJE; obtain ⟨q, hq⟩ := hJE; omega
    · have hu1 : u1 = chY S.core k' n hn j hj := Fin.ext (by rw [chY_val]; exact (charJ_eq_neg_one_iff S.core j u1).mp h1)
      refine ⟨E, u2, hEq, fun v => ?_⟩
      rw [hL v, hu1]
    · rw [h1, h2] at hJE; obtain ⟨q, hq⟩ := hJE; omega
    · have hu1 : u1 = chY S.core k' n hn j hj := Fin.ext (by rw [chY_val]; exact (charJ_eq_neg_one_iff S.core j u1).mp h1)
      refine ⟨E, u2, hEq, fun v => ?_⟩
      rw [hL v, hu1]
    · rw [h1, h2] at hJE; obtain ⟨q, hq⟩ := hJE; omega
    · have hu2 : u2 = chY S.core k' n hn j hj := Fin.ext (by rw [chY_val]; exact (charJ_eq_neg_one_iff S.core j u2).mp h2)
      refine ⟨E, u1, hEq, fun v => ?_⟩
      rw [hL v, hu2]; simp only [listCountInt]; omega
    · rw [h1, h2] at hJE; obtain ⟨q, hq⟩ := hJE; omega
  -- Helper: from E_{v*}, at most 2 diamonds can be special
  have hAtMostTwoSpec : ∃ j1 j2 : Nat, ∀ j, j < k' + 1 → j ≠ j1 → j ≠ j2 → (4 : Int) ∣ evalChar (charJ S.core j) D0 := by
    let vs : Fin n := ⟨S.vstar.val, by have := S.vstar.isLt; omega⟩
    obtain ⟨Ev, hEqv, hEffv, hAtv⟩ := hPos0 vs
    have hDegv : divDeg Ev = 3 := by rw [hEqv.divDeg_eq, hDeg0]
    obtain ⟨w1, w2, hLv⟩ := effective_deg3_at hEffv hDegv hAtv
    let d1 := (w1.val - S.core.base) / 4
    let d2 := (w2.val - S.core.base) / 4
    refine ⟨d1, d2, fun j hj hne1 hne2 => ?_⟩
    have hJeq := harmonic_char_invariant G (charJ S.core j) 4 (charJ_harmonic S.core k' n hn j hj) hEqv
    have hzero : evalChar (charJ S.core j) Ev = 0 := by
      rw [evalChar_of_listCount _ _ _ hLv]
      simp only [listSumBy, Int.add_zero]
      have hv0 : charJ S.core j vs = 0 := charJ_eq_zero_of_not_interior S.core j vs (by unfold isInteriorOf; dsimp [vs]; have := S.vstar.isLt; omega)
      have hw1 : charJ S.core j w1 = 0 := charJ_eq_zero_of_not_interior S.core j w1 (by unfold isInteriorOf; dsimp [d1] at hne1; omega)
      have hw2 : charJ S.core j w2 = 0 := charJ_eq_zero_of_not_interior S.core j w2 (by unfold isInteriorOf; dsimp [d2] at hne2; omega)
      rw [hv0, hw1, hw2]; omega
    rw [hzero, Int.sub_zero] at hJeq; exact hJeq
  -- Case split on whether any special diamond exists
  by_cases hAnySpec : ∃ i0, i0 < k' + 1 ∧ ¬ ((4 : Int) ∣ evalChar (charJ S.core i0) D0)
  · obtain ⟨i0, hi0, hSpec0⟩ := hAnySpec
    -- Either there is a second special diamond i1 ≠ i0, or i0 is the unique special diamond
    by_cases hTwoSpec : ∃ i1, i1 < k' + 1 ∧ i1 ≠ i0 ∧ ¬ ((4 : Int) ∣ evalChar (charJ S.core i1) D0)
    · obtain ⟨i1, hi1, hne01, hSpec1⟩ := hTwoSpec
      -- Pick a non-special diamond j using hAtMostTwoSpec (since k' + 1 ≥ 3, some j ∉ {i0, i1})
      obtain ⟨j1, j2, hspec2⟩ := hAtMostTwoSpec
      have hjExists : ∃ j, j < k' + 1 ∧ j ≠ j1 ∧ j ≠ j2 := by
        by_cases h0 : 0 ≠ j1 ∧ 0 ≠ j2
        · exact ⟨0, by omega, h0.1, h0.2⟩
        · by_cases h1 : 1 ≠ j1 ∧ 1 ≠ j2
          · exact ⟨1, by omega, h1.1, h1.2⟩
          · exact ⟨2, by omega, by omega, by omega⟩
      obtain ⟨j, hj, hnj1, hnj2⟩ := hjExists
      obtain ⟨Ej, z, hEqj, hLj⟩ := hNonSpec j hj (hspec2 j hj hnj1 hnj2)
      -- z can hit at most ONE of i0, i1, contradicting that both J_{i0}(Ej) and J_{i1}(Ej) are ≢ 0 (mod 4)
      have hneji0 : j ≠ i0 := fun h => by subst h; exact hSpec0 (hspec2 j hj hnj1 hnj2)
      have hneji1 : j ≠ i1 := fun h => by subst h; exact hSpec1 (hspec2 j hj hnj1 hnj2)
      have hHit0 : isInteriorOf S.core i0 z := by
        apply Classical.byContradiction; intro hni
        have hJeq := harmonic_char_invariant G (charJ S.core i0) 4 (charJ_harmonic S.core k' n hn i0 hi0) hEqj
        have hE0 : evalChar (charJ S.core i0) Ej = 0 := by
          rw [evalChar_of_listCount _ _ _ hLj]; simp only [listSumBy, Int.add_zero]
          rw [charJ_eq_zero_of_not_interior S.core i0 _ (by unfold isInteriorOf; rw [chX_val]; omega),
              charJ_eq_zero_of_not_interior S.core i0 _ (by unfold isInteriorOf; rw [chY_val]; omega),
              charJ_eq_zero_of_not_interior S.core i0 z hni]; omega
        rw [hE0, Int.sub_zero] at hJeq; exact hSpec0 hJeq
      have hHit1 : isInteriorOf S.core i1 z := by
        apply Classical.byContradiction; intro hni
        have hJeq := harmonic_char_invariant G (charJ S.core i1) 4 (charJ_harmonic S.core k' n hn i1 hi1) hEqj
        have hE1 : evalChar (charJ S.core i1) Ej = 0 := by
          rw [evalChar_of_listCount _ _ _ hLj]; simp only [listSumBy, Int.add_zero]
          rw [charJ_eq_zero_of_not_interior S.core i1 _ (by unfold isInteriorOf; rw [chX_val]; omega),
              charJ_eq_zero_of_not_interior S.core i1 _ (by unfold isInteriorOf; rw [chY_val]; omega),
              charJ_eq_zero_of_not_interior S.core i1 z hni]; omega
        rw [hE1, Int.sub_zero] at hJeq; exact hSpec1 hJeq
      rcases hHit0 with ha | ha <;> rcases hHit1 with hb | hb <;> omega
    · -- Unique special diamond i0; pick two distinct non-special diamonds j1 < j2 (exist since k' + 1 ≥ 3)
      have hAllOther : ∀ j, j < k' + 1 → j ≠ i0 → (4 : Int) ∣ evalChar (charJ S.core j) D0 := by
        intro j hj hne
        apply Classical.byContradiction; intro hns; exact hTwoSpec ⟨j, hj, hne, hns⟩
      have hPair : ∃ j1 j2, j1 < j2 ∧ j2 < k' + 1 ∧ j1 ≠ i0 ∧ j2 ≠ i0 := by
        by_cases h0 : i0 = 0
        · exact ⟨1, 2, by omega, by omega, by omega, by omega⟩
        · by_cases h1 : i0 = 1
          · exact ⟨0, 2, by omega, by omega, by omega, by omega⟩
          · exact ⟨0, 1, by omega, by omega, by omega, by omega⟩
      obtain ⟨j1, j2, hlt12, hj2, hne1, hne2⟩ := hPair
      obtain ⟨E1, z1, hEq1, hL1⟩ := hNonSpec j1 (by omega) (hAllOther j1 (by omega) hne1)
      obtain ⟨E2, z2, hEq2, hL2⟩ := hNonSpec j2 hj2 (hAllOther j2 hj2 hne2)
      -- Both z1 and z2 must be interior to i0 (so gRep z1 = gRep z2!)
      have hHit : ∀ (j : Nat) (hj : j < k' + 1) (hne : j ≠ i0) (E : Fin n → Int) (z : Fin n),
          LinEquiv G D0 E → (∀ v, E v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, z]) →
          isInteriorOf S.core i0 z := by
        intro j hj hne E z hEq hL
        apply Classical.byContradiction; intro hni
        have hJeq := harmonic_char_invariant G (charJ S.core i0) 4 (charJ_harmonic S.core k' n hn i0 hi0) hEq
        have hEz : evalChar (charJ S.core i0) E = 0 := by
          rw [evalChar_of_listCount _ _ _ hL]; simp only [listSumBy, Int.add_zero]
          rw [charJ_eq_zero_of_not_interior S.core i0 _ (by unfold isInteriorOf; rw [chX_val]; omega),
              charJ_eq_zero_of_not_interior S.core i0 _ (by unfold isInteriorOf; rw [chY_val]; omega),
              charJ_eq_zero_of_not_interior S.core i0 z hni]; omega
        rw [hEz, Int.sub_zero] at hJeq; exact hSpec0 hJeq
      have hz1 := gRep_interior S (hHit j1 (by omega) hne1 E1 z1 hEq1 hL1)
      have hz2 := gRep_interior S (hHit j2 hj2 hne2 E2 z2 hEq2 hL2)
      have hdvd := gRep_list_dvd S k' n hn (hEq2.symm.trans hEq1) _ _ hL2 hL1
      simp only [listSumBy, Int.add_zero] at hdvd
      rw [gRep_interior S (Or.inl (chX_val S.core k' n hn j2 hj2)),
          gRep_interior S (Or.inr (chY_val S.core k' n hn j2 hj2)),
          gRep_interior S (Or.inl (chX_val S.core k' n hn j1 (by omega))),
          gRep_interior S (Or.inr (chY_val S.core k' n hn j1 (by omega))),
          hz1, hz2] at hdvd
      have hdiff := gRep_xy_diff S hlt12
      have hrew : (S.s * (4 * (j2 : Int) + 3) + (S.s * (4 * (j2 : Int) + 3) + S.s * (4 * (i0 : Int) + 3))) -
          (S.s * (4 * (j1 : Int) + 3) + (S.s * (4 * (j1 : Int) + 3) + S.s * (4 * (i0 : Int) + 3))) =
          8 * S.s * ((j2 - j1 : Nat) : Int) := by omega
      rw [hrew] at hdvd
      exact S.spec_separation k' (by omega) (by omega) hdvd
  · -- Zero special diamonds: compare j = 0 and j = 1 via two_step_window_absurd!
    have hAllJ0 : ∀ j, j < k' + 1 → (4 : Int) ∣ evalChar (charJ S.core j) D0 := by
      intro j hj; apply Classical.byContradiction; intro hns; exact hAnySpec ⟨j, hj, hns⟩
    obtain ⟨E0, z0, hEq0, hL0⟩ := hNonSpec 0 (by omega) (hAllJ0 0 (by omega))
    obtain ⟨E1, z1, hEq1, hL1⟩ := hNonSpec 1 (by omega) (hAllJ0 1 (by omega))
    -- Neither z0 nor z1 can be interior to any diamond
    have hNoInt : ∀ (j : Nat) (hj : j < k' + 1) (E : Fin n → Int) (z : Fin n),
        LinEquiv G D0 E → (∀ v, E v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, z]) →
        ∀ l, l < k' + 1 → ¬ isInteriorOf S.core l z := by
      intro j hj E z hEq hL l hl hInt
      have hJeq := harmonic_char_invariant G (charJ S.core l) 4 (charJ_harmonic S.core k' n hn l hl) hEq
      have hJl0 : (4 : Int) ∣ evalChar (charJ S.core l) E := by
        have := Int.dvd_sub (hAllJ0 l hl) hJeq
        rwa [show evalChar (charJ S.core l) D0 - (evalChar (charJ S.core l) D0 - evalChar (charJ S.core l) E) =
          evalChar (charJ S.core l) E by omega] at this
      rw [evalChar_of_listCount _ _ _ hL] at hJl0
      simp only [listSumBy, Int.add_zero] at hJl0
      have hxy : charJ S.core l (chX S.core k' n hn j hj) + charJ S.core l (chY S.core k' n hn j hj) = 0 := by
        by_cases hlj : l = j
        · subst hlj
          rw [(charJ_eq_one_iff S.core l _).mpr (chX_val _ _ _ _ _ _),
              (charJ_eq_neg_one_iff S.core l _).mpr (chY_val _ _ _ _ _ _)]; omega
        · rw [charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chX_val]; omega),
              charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chY_val]; omega)]; omega
      rcases hInt with hx | hy
      · have hz : charJ S.core l z = 1 := (charJ_eq_one_iff S.core l z).mpr hx
        obtain ⟨q, hq⟩ := hJl0; omega
      · have hz : charJ S.core l z = -1 := (charJ_eq_neg_one_iff S.core l z).mpr hy
        obtain ⟨q, hq⟩ := hJl0; omega
    have hni0 : ∀ l, ¬ isInteriorOf S.core l z0 := fun l hInt => by
      have hl : l < k' + 1 := by rcases hInt with h1 | h2 <;> omega
      exact hNoInt 0 (by omega) E0 z0 hEq0 hL0 l hl hInt
    have hni1 : ∀ l, ¬ isInteriorOf S.core l z1 := fun l hInt => by
      have hl : l < k' + 1 := by rcases hInt with h1 | h2 <;> omega
      exact hNoInt 1 (by omega) E1 z1 hEq1 hL1 l hl hInt
    -- Compare K_i(E0) and K_i(E1): z0 ∈ Y_i ↔ z1 ∈ Y_i for all i < k'
    have hConnIff : ∀ i, i < k' → (inConnY S.core i z0 ↔ inConnY S.core i z1) := by
      intro i hi
      have hKeq := harmonic_char_invariant G (charK S.core i) 8 (charK_harmonic S.core k' n hn i (by omega)) (hEq0.symm.trans hEq1)
      rw [evalChar_of_listCount _ _ _ hL0, evalChar_of_listCount _ _ _ hL1] at hKeq
      simp only [listSumBy, Int.add_zero] at hKeq
      have hp0 := charK_pair_zero S.core i 0 _ _ (chX_val S.core k' n hn 0 (by omega)) (chY_val S.core k' n hn 0 (by omega))
      have hp1 := charK_pair_zero S.core i 1 _ _ (chX_val S.core k' n hn 1 (by omega)) (chY_val S.core k' n hn 1 (by omega))
      rw [charK_of_nonInterior S.core i z0 hni0, charK_of_nonInterior S.core i z1 hni1] at hKeq
      obtain ⟨q, hq⟩ := hKeq
      by_cases h0 : inConnY S.core i z0 <;> by_cases h1 : inConnY S.core i z1 <;>
        simp only [h0, h1, ↓reduceIte] at hq ⊢ <;> constructor <;> intro _ <;> first | trivial | omega
    -- gRepMod difference between E1 and E0 is 8*s + (gRepMod z1 - gRepMod z0)
    have hdvd := gRepMod_list_dvd S k' n hn (hEq1.symm.trans hEq0) _ _ hL1 hL0
    simp only [listSumBy, Int.add_zero] at hdvd
    rw [gRepMod_interior S k' (j := 1) (Or.inl (chX_val S.core k' n hn 1 (by omega))),
        gRepMod_interior S k' (j := 1) (Or.inr (chY_val S.core k' n hn 1 (by omega))),
        gRepMod_interior S k' (j := 0) (Or.inl (chX_val S.core k' n hn 0 (by omega))),
        gRepMod_interior S k' (j := 0) (Or.inr (chY_val S.core k' n hn 0 (by omega)))] at hdvd
    have hstep := gRep_xy_step S 0
    have hdvd' : S.specN k' ∣ (8 * S.s + gRepMod S k' z1 - gRepMod S k' z0) := by
      simp only [Int.natCast_one, Int.natCast_zero] at hdvd
      have hrew : (S.s * (4 * (1 : Int) + 3) + (S.s * (4 * (1 : Int) + 3) + gRepMod S k' z1)) -
          (S.s * (4 * (0 : Int) + 3) + (S.s * (4 * (0 : Int) + 3) + gRepMod S k' z0)) =
          8 * S.s + gRepMod S k' z1 - gRepMod S k' z0 := by omega
      rwa [hrew] at hdvd
    have hNge : 12 * S.s + S.c0 ≤ S.specN k' := by
      unfold ChainCharSpec.specN
      have hle : 4 * S.s * 3 ≤ 4 * S.s * ((k' : Int) + 1) :=
        Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      have h12 : 4 * S.s * 3 = 12 * S.s := by rw [Int.mul_comm (4 * S.s) 3, ← Int.mul_assoc, show (3 : Int) * 4 = 12 from rfl]
      omega
    rcases vertex_trichotomy S.core k' n hn z0 with ⟨j, _, hjInt⟩ | ⟨i, hi, hiY0⟩ | hT0
    · exact absurd hjInt (hni0 j)
    · have hiY1 : inConnY S.core i z1 := (hConnIff i hi).mp hiY0
      have hb0 := gRepMod_inConnY S k' hi hiY0
      have hb1 := gRepMod_inConnY S k' hi hiY1
      have hwidth : S.s * (4 * (i : Int) + 6) - S.s * (4 * (i : Int) + 4) = 2 * S.s := by
        rw [← Int.mul_sub, show (4 * (i : Int) + 6) - (4 * (i : Int) + 4) = 2 by omega, Int.mul_comm]
      exact two_step_window_absurd hs hNpos hb0 hb1 (by omega) (by omega) hdvd'
    · have hT1 : inT0 S.core k' z1 := by
        rcases vertex_trichotomy S.core k' n hn z1 with ⟨j, _, hjInt⟩ | ⟨i, hi, hiY1⟩ | hT1
        · exact absurd hjInt (hni1 j)
        · have hiY0 := (hConnIff i hi).mpr hiY1
          exfalso; rcases hiY0 with h1 | h2 <;> rcases hT0 with hc | ha | hb <;> omega
        · exact hT1
      have hb0 := gRepMod_inT0 S k' hT0
      have hb1 := gRepMod_inT0 S k' hT1
      exact two_step_window_absurd hs hNpos hb0 hb1 (by omega) (by omega) hdvd'

/-! ### Section 4 (Degree-4 Positive-Rank Classification for `k ≥ 4`) -/

/-- Helper: if `4 ∣ charJ_j(E)` and `E = [x_j, u1, u2, u3]`, then either `E = 4(x_j)` or `E = [x_j, y_j, z1, z2]`. -/
theorem deg4_x_split (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (j : Nat) (hj : j < k' + 1) (E : Fin n → Int) (u1 u2 u3 : Fin n)
    (hL : ∀ v, E v = listCountInt v [chX C k' n hn j hj, u1, u2, u3])
    (hJj : (4 : Int) ∣ evalChar (charJ C j) E) :
    (∀ v, E v = listCountInt v [chX C k' n hn j hj, chX C k' n hn j hj, chX C k' n hn j hj, chX C k' n hn j hj]) ∨
    ∃ z1 z2 : Fin n, ∀ v, E v = listCountInt v [chX C k' n hn j hj, chY C k' n hn j hj, z1, z2] := by
  have hToY : ∀ u : Fin n, charJ C j u = -1 → u = chY C k' n hn j hj := fun u h =>
    Fin.ext (by rw [chY_val]; exact (charJ_eq_neg_one_iff C j u).mp h)
  have hToX : ∀ u : Fin n, charJ C j u = 1 → u = chX C k' n hn j hj := fun u h =>
    Fin.ext (by rw [chX_val]; exact (charJ_eq_one_iff C j u).mp h)
  by_cases h1 : charJ C j u1 = -1
  · right; refine ⟨u2, u3, fun v => ?_⟩; rw [hL v, hToY u1 h1]
  · by_cases h2 : charJ C j u2 = -1
    · right; refine ⟨u1, u3, fun v => ?_⟩; rw [hL v, hToY u2 h2]; simp only [listCountInt]; omega
    · by_cases h3 : charJ C j u3 = -1
      · right; refine ⟨u1, u2, fun v => ?_⟩; rw [hL v, hToY u3 h3]; simp only [listCountInt]; omega
      · left
        rw [evalChar_of_listCount _ _ _ hL] at hJj; simp only [listSumBy, Int.add_zero] at hJj
        rw [(charJ_eq_one_iff C j _).mpr (chX_val C k' n hn j hj)] at hJj
        have hb1 : charJ C j u1 = 1 ∨ charJ C j u1 = 0 := by rcases charJ_bounds C j u1 with a | a | a <;> first | exact Or.inl a | exact absurd a h1 | exact Or.inr a
        have hb2 : charJ C j u2 = 1 ∨ charJ C j u2 = 0 := by rcases charJ_bounds C j u2 with a | a | a <;> first | exact Or.inl a | exact absurd a h2 | exact Or.inr a
        have hb3 : charJ C j u3 = 1 ∨ charJ C j u3 = 0 := by rcases charJ_bounds C j u3 with a | a | a <;> first | exact Or.inl a | exact absurd a h3 | exact Or.inr a
        obtain ⟨q, hq⟩ := hJj
        have heq1 : charJ C j u1 = 1 := by rcases hb1 with a | a <;> rcases hb2 with b | b <;> rcases hb3 with c | c <;> omega
        have heq2 : charJ C j u2 = 1 := by rcases hb1 with a | a <;> rcases hb2 with b | b <;> rcases hb3 with c | c <;> omega
        have heq3 : charJ C j u3 = 1 := by rcases hb1 with a | a <;> rcases hb2 with b | b <;> rcases hb3 with c | c <;> omega
        intro v; rw [hL v, hToX u1 heq1, hToX u2 heq2, hToX u3 heq3]

/-- Helper: if `∀ j < k' + 1, 4 ∣ charJ_j(E)` and `E = [x_j, u1, u2, u3]`, then either
`E = [x_j, x_j, x_j, x_j]`, OR `E = [x_j, y_j, x_l, y_l]` for some `l`, OR
`E = [x_j, y_j, z1, z2]` with BOTH `z1, z2` non-interior. -/
theorem deg4_shape_at_x (C : ChainCore) (k' n : Nat) (hn : n = C.base + 4 * (k' + 1))
    (j : Nat) (hj : j < k' + 1) (E : Fin n → Int) (u1 u2 u3 : Fin n)
    (hL : ∀ v, E v = listCountInt v [chX C k' n hn j hj, u1, u2, u3])
    (hJ0 : ∀ l, l < k' + 1 → (4 : Int) ∣ evalChar (charJ C l) E) :
    (∀ v, E v = listCountInt v [chX C k' n hn j hj, chX C k' n hn j hj, chX C k' n hn j hj, chX C k' n hn j hj]) ∨
    (∃ l, ∃ hl : l < k' + 1, ∀ v, E v = listCountInt v [chX C k' n hn j hj, chY C k' n hn j hj, chX C k' n hn l hl, chY C k' n hn l hl]) ∨
    (∃ z1 z2 : Fin n, (∀ l, ¬ isInteriorOf C l z1) ∧ (∀ l, ¬ isInteriorOf C l z2) ∧
      ∀ v, E v = listCountInt v [chX C k' n hn j hj, chY C k' n hn j hj, z1, z2]) := by
  rcases deg4_x_split C k' n hn j hj E u1 u2 u3 hL (hJ0 j hj) with h4x | ⟨z1, z2, hLz⟩
  · exact Or.inl h4x
  · right
    -- Check whether z1 or z2 is interior to some diamond l
    by_cases hInt1 : ∃ l, l < k' + 1 ∧ isInteriorOf C l z1
    · obtain ⟨l, hl, hiz1⟩ := hInt1
      have hJl := hJ0 l hl
      rw [evalChar_of_listCount _ _ _ hLz] at hJl
      simp only [listSumBy, Int.add_zero] at hJl
      have hxy : charJ C l (chX C k' n hn j hj) + charJ C l (chY C k' n hn j hj) = 0 := by
        by_cases hlj : l = j
        · subst hlj
          rw [(charJ_eq_one_iff C l _).mpr (chX_val _ _ _ _ _ _),
              (charJ_eq_neg_one_iff C l _).mpr (chY_val _ _ _ _ _ _)]; omega
        · rw [charJ_eq_zero_of_not_interior C l _ (by unfold isInteriorOf; rw [chX_val]; omega),
              charJ_eq_zero_of_not_interior C l _ (by unfold isInteriorOf; rw [chY_val]; omega)]; omega
      left; refine ⟨l, hl, ?_⟩
      rcases hiz1 with hz1x | hz1y
      · have hjz1 : charJ C l z1 = 1 := (charJ_eq_one_iff C l z1).mpr hz1x
        rcases charJ_bounds C l z2 with hjz2 | hjz2 | hjz2
        · obtain ⟨q, hq⟩ := hJl; omega
        · have hz1e : z1 = chX C k' n hn l hl := Fin.ext (by rw [chX_val]; exact hz1x)
          have hz2e : z2 = chY C k' n hn l hl := Fin.ext (by rw [chY_val]; exact (charJ_eq_neg_one_iff C l z2).mp hjz2)
          intro v; rw [hLz v, hz1e, hz2e]
        · obtain ⟨q, hq⟩ := hJl; omega
      · have hjz1 : charJ C l z1 = -1 := (charJ_eq_neg_one_iff C l z1).mpr hz1y
        rcases charJ_bounds C l z2 with hjz2 | hjz2 | hjz2
        · have hz1e : z1 = chY C k' n hn l hl := Fin.ext (by rw [chY_val]; exact hz1y)
          have hz2e : z2 = chX C k' n hn l hl := Fin.ext (by rw [chX_val]; exact (charJ_eq_one_iff C l z2).mp hjz2)
          intro v; rw [hLz v, hz1e, hz2e]; simp only [listCountInt]; omega
        · obtain ⟨q, hq⟩ := hJl; omega
        · obtain ⟨q, hq⟩ := hJl; omega
    · by_cases hInt2 : ∃ l, l < k' + 1 ∧ isInteriorOf C l z2
      · obtain ⟨l, hl, hiz2⟩ := hInt2
        -- Contradiction: z1 is not interior to l, so J_l(z1) = 0, J_l(z2) = ±1, never ≡ 0 (mod 4)
        exfalso
        have hJl := hJ0 l hl
        rw [evalChar_of_listCount _ _ _ hLz] at hJl
        simp only [listSumBy, Int.add_zero] at hJl
        have hxy : charJ C l (chX C k' n hn j hj) + charJ C l (chY C k' n hn j hj) = 0 := by
          by_cases hlj : l = j
          · subst hlj
            rw [(charJ_eq_one_iff C l _).mpr (chX_val _ _ _ _ _ _),
                (charJ_eq_neg_one_iff C l _).mpr (chY_val _ _ _ _ _ _)]; omega
          · rw [charJ_eq_zero_of_not_interior C l _ (by unfold isInteriorOf; rw [chX_val]; omega),
                charJ_eq_zero_of_not_interior C l _ (by unfold isInteriorOf; rw [chY_val]; omega)]; omega
        have hjz1 : charJ C l z1 = 0 := charJ_eq_zero_of_not_interior C l z1 (fun h => hInt1 ⟨l, hl, h⟩)
        rcases hiz2 with hx | hy
        · have hjz2 : charJ C l z2 = 1 := (charJ_eq_one_iff C l z2).mpr hx
          obtain ⟨q, hq⟩ := hJl; omega
        · have hjz2 : charJ C l z2 = -1 := (charJ_eq_neg_one_iff C l z2).mpr hy
          obtain ⟨q, hq⟩ := hJl; omega
      · right
        refine ⟨z1, z2, fun l h => hInt1 ⟨l, by rcases h with h1 | h2 <;> omega, h⟩,
          fun l h => hInt2 ⟨l, by rcases h with h1 | h2 <;> omega, h⟩, hLz⟩

/-- **Step 1 (`J(D) = 0`):** For `k ≥ 4` (`3 ≤ k'`), every degree-4 positive-rank divisor `D`
has `4 ∣ charJ_j(D)` for every `j < k' + 1`. -/
theorem spec_step1_J_zero (S : ChainCharSpec) (k' n : Nat) (hk' : 3 ≤ k')
    (hn : n = S.core.base + 4 * (k' + 1)) {D : Fin n → Int}
    (hDeg : divDeg D = 4) (hPos : HasPosRank (chainGraph S.core (k' + 1) n) D) :
    ∀ j, j < k' + 1 → (4 : Int) ∣ evalChar (charJ S.core j) D := by
  let G := chainGraph S.core (k' + 1) n
  have hNpos := S.specN_pos k'
  have hs := S.hs; have hc0lo := S.hc0_lo; have hc0hi := S.hc0_hi
  -- From E_{v*}, at most 3 diamonds are special
  have hAtMost3 : ∃ j1 j2 j3 : Nat, ∀ j, j < k' + 1 → j ≠ j1 → j ≠ j2 → j ≠ j3 → (4 : Int) ∣ evalChar (charJ S.core j) D := by
    let vs : Fin n := ⟨S.vstar.val, by have := S.vstar.isLt; omega⟩
    obtain ⟨Ev, hEqv, hEffv, hAtv⟩ := hPos vs
    have hDegv : divDeg Ev = 4 := by rw [hEqv.divDeg_eq, hDeg]
    obtain ⟨w1, w2, w3, hLv⟩ := effective_deg4_at hEffv hDegv hAtv
    refine ⟨(w1.val - S.core.base) / 4, (w2.val - S.core.base) / 4, (w3.val - S.core.base) / 4,
      fun j hj h1 h2 h3 => ?_⟩
    have hJeq := harmonic_char_invariant G (charJ S.core j) 4 (charJ_harmonic S.core k' n hn j hj) hEqv
    have hzero : evalChar (charJ S.core j) Ev = 0 := by
      rw [evalChar_of_listCount _ _ _ hLv]; simp only [listSumBy, Int.add_zero]
      rw [charJ_eq_zero_of_not_interior S.core j vs (by unfold isInteriorOf; dsimp [vs]; have := S.vstar.isLt; omega),
          charJ_eq_zero_of_not_interior S.core j w1 (by unfold isInteriorOf; omega),
          charJ_eq_zero_of_not_interior S.core j w2 (by unfold isInteriorOf; omega),
          charJ_eq_zero_of_not_interior S.core j w3 (by unfold isInteriorOf; omega)]; omega
    rw [hzero, Int.sub_zero] at hJeq; exact hJeq
  -- If some i0 is special, then ANY non-special j has E_j = [x_j, y_j, z1, z2] (cannot be 4(x_j))
  have hNonSpecWhenSpec : ∀ i0 (hi0 : i0 < k' + 1), ¬ ((4 : Int) ∣ evalChar (charJ S.core i0) D) →
      ∀ j (hj : j < k' + 1), (4 : Int) ∣ evalChar (charJ S.core j) D →
      ∃ E z1 z2, LinEquiv G D E ∧
        ∀ v, E v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, z1, z2] := by
    intro i0 hi0 hSpec0 j hj hJ0
    have hne : j ≠ i0 := fun h => by subst h; exact hSpec0 hJ0
    obtain ⟨E, hEq, hEffE, hAt⟩ := hPos (chX S.core k' n hn j hj)
    have hDegE : divDeg E = 4 := by rw [hEq.divDeg_eq, hDeg]
    obtain ⟨u1, u2, u3, hL⟩ := effective_deg4_at hEffE hDegE hAt
    have hJeq := harmonic_char_invariant G (charJ S.core j) 4 (charJ_harmonic S.core k' n hn j hj) hEq
    have hJE : (4 : Int) ∣ evalChar (charJ S.core j) E := by
      have := Int.dvd_sub hJ0 hJeq
      rwa [show evalChar (charJ S.core j) D - (evalChar (charJ S.core j) D - evalChar (charJ S.core j) E) =
        evalChar (charJ S.core j) E by omega] at this
    rcases deg4_x_split S.core k' n hn j hj E u1 u2 u3 hL hJE with h4x | ⟨z1, z2, hLz⟩
    · exfalso
      have hJeq0 := harmonic_char_invariant G (charJ S.core i0) 4 (charJ_harmonic S.core k' n hn i0 hi0) hEq
      have hE0 : evalChar (charJ S.core i0) E = 0 := by
        rw [evalChar_of_listCount _ _ _ h4x]; simp only [listSumBy, Int.add_zero]
        rw [charJ_eq_zero_of_not_interior S.core i0 _ (by unfold isInteriorOf; rw [chX_val]; omega)]; omega
      rw [hE0, Int.sub_zero] at hJeq0; exact hSpec0 hJeq0
    · exact ⟨E, z1, z2, hEq, hLz⟩
  -- Helper: if i is special and E = [x_j, y_j, z1, z2] with j ≠ i, one of z1, z2 is interior to i
  have hMustHit : ∀ i (hi : i < k' + 1), ¬ ((4 : Int) ∣ evalChar (charJ S.core i) D) →
      ∀ j (hj : j < k' + 1), j ≠ i → ∀ E z1 z2,
      LinEquiv G D E → (∀ v, E v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, z1, z2]) →
      isInteriorOf S.core i z1 ∨ isInteriorOf S.core i z2 := by
    intro i hi hSpec j hj hne E z1 z2 hEq hL
    apply Classical.byContradiction; intro hneither
    have h1 : ¬ isInteriorOf S.core i z1 := fun h => hneither (Or.inl h)
    have h2 : ¬ isInteriorOf S.core i z2 := fun h => hneither (Or.inr h)
    have hJeq := harmonic_char_invariant G (charJ S.core i) 4 (charJ_harmonic S.core k' n hn i hi) hEq
    have hE0 : evalChar (charJ S.core i) E = 0 := by
      rw [evalChar_of_listCount _ _ _ hL]; simp only [listSumBy, Int.add_zero]
      rw [charJ_eq_zero_of_not_interior S.core i _ (by unfold isInteriorOf; rw [chX_val]; omega),
          charJ_eq_zero_of_not_interior S.core i _ (by unfold isInteriorOf; rw [chY_val]; omega),
          charJ_eq_zero_of_not_interior S.core i z1 h1,
          charJ_eq_zero_of_not_interior S.core i z2 h2]; omega
    rw [hE0, Int.sub_zero] at hJeq; exact hSpec hJeq
  -- Now prove ¬ ∃ special diamond i0
  intro i0 hi0
  apply Classical.byContradiction; intro hSpec0
  -- Case 1: Is there a second special diamond i1 ≠ i0?
  by_cases hTwoSpec : ∃ i1, i1 < k' + 1 ∧ i1 ≠ i0 ∧ ¬ ((4 : Int) ∣ evalChar (charJ S.core i1) D)
  · obtain ⟨i1, hi1, hne01, hSpec1⟩ := hTwoSpec
    -- Subcase 1a: Is there a third special diamond i2?
    by_cases hThreeSpec : ∃ i2, i2 < k' + 1 ∧ i2 ≠ i0 ∧ i2 ≠ i1 ∧ ¬ ((4 : Int) ∣ evalChar (charJ S.core i2) D)
    · obtain ⟨i2, hi2, hne02, hne12, hSpec2⟩ := hThreeSpec
      obtain ⟨a1, a2, a3, hAM3⟩ := hAtMost3
      have hjEx : ∃ j, j < k' + 1 ∧ j ≠ a1 ∧ j ≠ a2 ∧ j ≠ a3 := by
        by_cases h0 : 0 ≠ a1 ∧ 0 ≠ a2 ∧ 0 ≠ a3
        · exact ⟨0, by omega, h0.1, h0.2.1, h0.2.2⟩
        · by_cases h1 : 1 ≠ a1 ∧ 1 ≠ a2 ∧ 1 ≠ a3
          · exact ⟨1, by omega, h1.1, h1.2.1, h1.2.2⟩
          · by_cases h2 : 2 ≠ a1 ∧ 2 ≠ a2 ∧ 2 ≠ a3
            · exact ⟨2, by omega, h2.1, h2.2.1, h2.2.2⟩
            · exact ⟨3, by omega, by omega, by omega, by omega⟩
      obtain ⟨j, hj, ha1, ha2, ha3⟩ := hjEx
      have hJ0 := hAM3 j hj ha1 ha2 ha3
      obtain ⟨E, z1, z2, hEq, hL⟩ := hNonSpecWhenSpec i0 hi0 hSpec0 j hj hJ0
      have hh0 := hMustHit i0 hi0 hSpec0 j hj (fun h => by subst h; exact hSpec0 hJ0) E z1 z2 hEq hL
      have hh1 := hMustHit i1 hi1 hSpec1 j hj (fun h => by subst h; exact hSpec1 hJ0) E z1 z2 hEq hL
      have hh2 := hMustHit i2 hi2 hSpec2 j hj (fun h => by subst h; exact hSpec2 hJ0) E z1 z2 hEq hL
      -- Pigeonhole: z1, z2 can cover at most 2 of {i0, i1, i2}
      rcases hh0 with h0 | h0 <;> rcases hh1 with h1 | h1 <;> rcases hh2 with h2 | h2 <;>
        (try (rcases h0 with a | a <;> rcases h1 with b | b <;> omega)) <;>
        (try (rcases h0 with a | a <;> rcases h2 with b | b <;> omega)) <;>
        (try (rcases h1 with a | a <;> rcases h2 with b | b <;> omega))
    · -- Exactly 2 special diamonds i0, i1; pick 2 non-special j1 < j2 (since k' + 1 ≥ 4)
      have hPair : ∃ j1 j2, j1 < j2 ∧ j2 < k' + 1 ∧ j1 ≠ i0 ∧ j1 ≠ i1 ∧ j2 ≠ i0 ∧ j2 ≠ i1 := by
        by_cases h0 : 0 ≠ i0 ∧ 0 ≠ i1
        · by_cases h1 : 1 ≠ i0 ∧ 1 ≠ i1
          · exact ⟨0, 1, by omega, by omega, h0.1, h0.2, h1.1, h1.2⟩
          · by_cases h2 : 2 ≠ i0 ∧ 2 ≠ i1
            · exact ⟨0, 2, by omega, by omega, h0.1, h0.2, h2.1, h2.2⟩
            · exact ⟨0, 3, by omega, by omega, h0.1, h0.2, by omega, by omega⟩
        · by_cases h1 : 1 ≠ i0 ∧ 1 ≠ i1
          · by_cases h2 : 2 ≠ i0 ∧ 2 ≠ i1
            · exact ⟨1, 2, by omega, by omega, h1.1, h1.2, h2.1, h2.2⟩
            · exact ⟨1, 3, by omega, by omega, h1.1, h1.2, by omega, by omega⟩
          · exact ⟨2, 3, by omega, by omega, by omega, by omega, by omega, by omega⟩
      obtain ⟨j1, j2, hlt12, hj2, h10, h11, h20, h21⟩ := hPair
      have hNS : ∀ j, j < k' + 1 → j ≠ i0 → j ≠ i1 → (4 : Int) ∣ evalChar (charJ S.core j) D := by
        intro j hj ha hb; apply Classical.byContradiction; intro hns; exact hThreeSpec ⟨j, hj, ha, hb, hns⟩
      obtain ⟨E1, a1, b1, hEq1, hL1⟩ := hNonSpecWhenSpec i0 hi0 hSpec0 j1 (by omega) (hNS j1 (by omega) h10 h11)
      obtain ⟨E2, a2, b2, hEq2, hL2⟩ := hNonSpecWhenSpec i0 hi0 hSpec0 j2 hj2 (hNS j2 hj2 h20 h21)
      have hSum : ∀ (j : Nat) (hj : j < k' + 1) (ha : j ≠ i0) (hb : j ≠ i1) (E : Fin n → Int) (a b : Fin n),
          LinEquiv G D E → (∀ v, E v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, a, b]) →
          gRep S a + gRep S b = S.s * (4 * (i0 : Int) + 3) + S.s * (4 * (i1 : Int) + 3) := by
        intro j hj ha hb E a b hEq hL
        have hh0 := hMustHit i0 hi0 hSpec0 j hj ha E a b hEq hL
        have hh1 := hMustHit i1 hi1 hSpec1 j hj hb E a b hEq hL
        rcases hh0 with ha0 | hb0 <;> rcases hh1 with ha1 | hb1
        · exfalso; rcases ha0 with x | x <;> rcases ha1 with y | y <;> omega
        · rw [gRep_interior S ha0, gRep_interior S hb1]
        · rw [gRep_interior S ha1, gRep_interior S hb0]; omega
        · exfalso; rcases hb0 with x | x <;> rcases hb1 with y | y <;> omega
      have hs1 := hSum j1 (by omega) h10 h11 E1 a1 b1 hEq1 hL1
      have hs2 := hSum j2 hj2 h20 h21 E2 a2 b2 hEq2 hL2
      have hdvd := gRep_list_dvd S k' n hn (hEq2.symm.trans hEq1) _ _ hL2 hL1
      simp only [listSumBy, Int.add_zero] at hdvd
      rw [gRep_interior S (Or.inl (chX_val S.core k' n hn j2 hj2)),
          gRep_interior S (Or.inr (chY_val S.core k' n hn j2 hj2)),
          gRep_interior S (Or.inl (chX_val S.core k' n hn j1 (by omega))),
          gRep_interior S (Or.inr (chY_val S.core k' n hn j1 (by omega)))] at hdvd
      have hdiff := gRep_xy_diff S hlt12
      have hrew : (S.s * (4 * (j2 : Int) + 3) + (S.s * (4 * (j2 : Int) + 3) + (gRep S a2 + gRep S b2))) -
          (S.s * (4 * (j1 : Int) + 3) + (S.s * (4 * (j1 : Int) + 3) + (gRep S a1 + gRep S b1))) =
          8 * S.s * ((j2 - j1 : Nat) : Int) := by omega
      rw [hrew] at hdvd
      exact S.spec_separation k' (by omega) (by omega) hdvd
  · -- Unique special diamond i0; since k' + 1 ≥ 4, there are 2 CONSECUTIVE non-special j, j+1
    have hNS : ∀ j, j < k' + 1 → j ≠ i0 → (4 : Int) ∣ evalChar (charJ S.core j) D := by
      intro j hj hne; apply Classical.byContradiction; intro hns; exact hTwoSpec ⟨j, hj, hne, hns⟩
    have hConsec : ∃ j, j + 1 < k' + 1 ∧ j ≠ i0 ∧ j + 1 ≠ i0 := by
      by_cases h0 : i0 = 0
      · exact ⟨1, by omega, by omega, by omega⟩
      · by_cases h1 : i0 = 1
        · exact ⟨2, by omega, by omega, by omega⟩
        · exact ⟨0, by omega, by omega, by omega⟩
    obtain ⟨j, hj1, hne0, hne1⟩ := hConsec
    obtain ⟨E0, a0, b0, hEq0, hL0⟩ := hNonSpecWhenSpec i0 hi0 hSpec0 j (by omega) (hNS j (by omega) hne0)
    obtain ⟨E1, a1, b1, hEq1, hL1⟩ := hNonSpecWhenSpec i0 hi0 hSpec0 (j + 1) hj1 (hNS (j + 1) hj1 hne1)
    -- Subcase 2a: J_{i0}(D) ≡ 2 (mod 4) (i.e. 2 ∣ J_{i0}(D)) -> both a, b are interior to i0!
    by_cases hEven : (2 : Int) ∣ evalChar (charJ S.core i0) D
    · have hBoth : ∀ (m : Nat) (hm : m < k' + 1) (hne : m ≠ i0) (E : Fin n → Int) (a b : Fin n),
          LinEquiv G D E → (∀ v, E v = listCountInt v [chX S.core k' n hn m hm, chY S.core k' n hn m hm, a, b]) →
          isInteriorOf S.core i0 a ∧ isInteriorOf S.core i0 b := by
        intro m hm hne E a b hEq hL
        have hJeq := harmonic_char_invariant G (charJ S.core i0) 4 (charJ_harmonic S.core k' n hn i0 hi0) hEq
        have hE2 : (2 : Int) ∣ evalChar (charJ S.core i0) E := by
          have h2eq : (2 : Int) ∣ (evalChar (charJ S.core i0) D - evalChar (charJ S.core i0) E) :=
            Int.dvd_trans ⟨2, rfl⟩ hJeq
          have := Int.dvd_sub hEven h2eq
          rwa [show evalChar (charJ S.core i0) D - (evalChar (charJ S.core i0) D - evalChar (charJ S.core i0) E) =
            evalChar (charJ S.core i0) E by omega] at this
        have hE4 : ¬ ((4 : Int) ∣ evalChar (charJ S.core i0) E) := by
          intro h4; have := Int.dvd_add hJeq h4
          rw [show evalChar (charJ S.core i0) D - evalChar (charJ S.core i0) E + evalChar (charJ S.core i0) E =
            evalChar (charJ S.core i0) D by omega] at this
          exact hSpec0 this
        rw [evalChar_of_listCount _ _ _ hL] at hE2 hE4
        simp only [listSumBy, Int.add_zero] at hE2 hE4
        rw [charJ_eq_zero_of_not_interior S.core i0 _ (by unfold isInteriorOf; rw [chX_val]; omega),
            charJ_eq_zero_of_not_interior S.core i0 _ (by unfold isInteriorOf; rw [chY_val]; omega)] at hE2 hE4
        rcases charJ_bounds S.core i0 a with ha | ha | ha <;>
        rcases charJ_bounds S.core i0 b with hb | hb | hb
        · exact ⟨Or.inl ((charJ_eq_one_iff S.core i0 a).mp ha), Or.inl ((charJ_eq_one_iff S.core i0 b).mp hb)⟩
        · rw [ha, hb] at hE4; exact absurd ⟨0, by omega⟩ hE4
        · rw [ha, hb] at hE2; obtain ⟨q, hq⟩ := hE2; omega
        · rw [ha, hb] at hE4; exact absurd ⟨0, by omega⟩ hE4
        · exact ⟨Or.inr ((charJ_eq_neg_one_iff S.core i0 a).mp ha), Or.inr ((charJ_eq_neg_one_iff S.core i0 b).mp hb)⟩
        · rw [ha, hb] at hE2; obtain ⟨q, hq⟩ := hE2; omega
        · rw [ha, hb] at hE2; obtain ⟨q, hq⟩ := hE2; omega
        · rw [ha, hb] at hE2; obtain ⟨q, hq⟩ := hE2; omega
        · rw [ha, hb] at hE4; exact absurd ⟨0, by omega⟩ hE4
      obtain ⟨ha0, hb0⟩ := hBoth j (by omega) hne0 E0 a0 b0 hEq0 hL0
      obtain ⟨ha1, hb1⟩ := hBoth (j + 1) hj1 hne1 E1 a1 b1 hEq1 hL1
      have hdvd := gRep_list_dvd S k' n hn (hEq1.symm.trans hEq0) _ _ hL1 hL0
      simp only [listSumBy, Int.add_zero] at hdvd
      rw [gRep_interior S (Or.inl (chX_val S.core k' n hn (j + 1) hj1)),
          gRep_interior S (Or.inr (chY_val S.core k' n hn (j + 1) hj1)),
          gRep_interior S (Or.inl (chX_val S.core k' n hn j (by omega))),
          gRep_interior S (Or.inr (chY_val S.core k' n hn j (by omega))),
          gRep_interior S ha0, gRep_interior S hb0, gRep_interior S ha1, gRep_interior S hb1] at hdvd
      have hstep := gRep_xy_step S j
      have hrew : (S.s * (4 * ((j + 1 : Nat) : Int) + 3) + (S.s * (4 * ((j + 1 : Nat) : Int) + 3) +
            (S.s * (4 * (i0 : Int) + 3) + S.s * (4 * (i0 : Int) + 3)))) -
          (S.s * (4 * (j : Int) + 3) + (S.s * (4 * (j : Int) + 3) +
            (S.s * (4 * (i0 : Int) + 3) + S.s * (4 * (i0 : Int) + 3)))) =
          8 * S.s * (1 : Nat) := by simp only [Int.natCast_one, Int.mul_one]; omega
      rw [hrew] at hdvd
      exact S.spec_separation k' (by omega) (by omega) hdvd
    · -- Subcase 2b: J_{i0}(D) ≡ ±1 (mod 4) -> E_m = [x_m, y_m, u_m, z_m] with fixed u_m ∈ {x_{i0}, y_{i0}}, non-interior z_m!
      have hExtract : ∀ (m : Nat) (hm : m < k' + 1) (hne : m ≠ i0) (E : Fin n → Int) (a b : Fin n),
          LinEquiv G D E → (∀ v, E v = listCountInt v [chX S.core k' n hn m hm, chY S.core k' n hn m hm, a, b]) →
          ∃ u z : Fin n, isInteriorOf S.core i0 u ∧ (∀ l, ¬ isInteriorOf S.core l z) ∧
            (4 : Int) ∣ (charJ S.core i0 u - evalChar (charJ S.core i0) D) ∧
            ∀ v, E v = listCountInt v [chX S.core k' n hn m hm, chY S.core k' n hn m hm, u, z] := by
        intro m hm hne E a b hEq hL
        have hJeq := harmonic_char_invariant G (charJ S.core i0) 4 (charJ_harmonic S.core k' n hn i0 hi0) hEq
        have hOdd : ¬ ((2 : Int) ∣ evalChar (charJ S.core i0) E) := by
          intro h2E
          have h2eq : (2 : Int) ∣ (evalChar (charJ S.core i0) D - evalChar (charJ S.core i0) E) :=
            Int.dvd_trans ⟨2, rfl⟩ hJeq
          have := Int.dvd_add h2eq h2E
          rw [show evalChar (charJ S.core i0) D - evalChar (charJ S.core i0) E + evalChar (charJ S.core i0) E =
            evalChar (charJ S.core i0) D by omega] at this
          exact hEven this
        have hEval : evalChar (charJ S.core i0) E = charJ S.core i0 a + charJ S.core i0 b := by
          rw [evalChar_of_listCount _ _ _ hL]; simp only [listSumBy, Int.add_zero]
          rw [charJ_eq_zero_of_not_interior S.core i0 _ (by unfold isInteriorOf; rw [chX_val]; omega),
              charJ_eq_zero_of_not_interior S.core i0 _ (by unfold isInteriorOf; rw [chY_val]; omega)]; omega
        have hNoOtherInt : ∀ u z : Fin n, isInteriorOf S.core i0 u →
            (∀ v, E v = listCountInt v [chX S.core k' n hn m hm, chY S.core k' n hn m hm, u, z]) →
            ¬ isInteriorOf S.core i0 z → ∀ l, ¬ isInteriorOf S.core l z := by
          intro u z hui hLu hniz l hil
          have hl : l < k' + 1 := by rcases hil with x | x <;> omega
          have hli0 : l ≠ i0 := fun h => by subst h; exact hniz hil
          have hJlD := hNS l hl hli0
          have hJleq := harmonic_char_invariant G (charJ S.core l) 4 (charJ_harmonic S.core k' n hn l hl) hEq
          have hJlE : (4 : Int) ∣ evalChar (charJ S.core l) E := by
            have := Int.dvd_sub hJlD hJleq
            rwa [show evalChar (charJ S.core l) D - (evalChar (charJ S.core l) D - evalChar (charJ S.core l) E) =
              evalChar (charJ S.core l) E by omega] at this
          rw [evalChar_of_listCount _ _ _ hLu] at hJlE
          simp only [listSumBy, Int.add_zero] at hJlE
          have hxy : charJ S.core l (chX S.core k' n hn m hm) + charJ S.core l (chY S.core k' n hn m hm) = 0 := by
            by_cases hlm : l = m
            · subst hlm
              rw [(charJ_eq_one_iff S.core l _).mpr (chX_val _ _ _ _ _ _),
                  (charJ_eq_neg_one_iff S.core l _).mpr (chY_val _ _ _ _ _ _)]; omega
            · rw [charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chX_val]; omega),
                  charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chY_val]; omega)]; omega
          have hju : charJ S.core l u = 0 := charJ_eq_zero_of_not_interior S.core l u (by rcases hui with x | x <;> unfold isInteriorOf; omega; omega)
          rcases hil with hx | hy
          · rw [(charJ_eq_one_iff S.core l z).mpr hx] at hJlE; obtain ⟨q, hq⟩ := hJlE; omega
          · rw [(charJ_eq_neg_one_iff S.core l z).mpr hy] at hJlE; obtain ⟨q, hq⟩ := hJlE; omega
        -- Exactly one of a, b has charJ_{i0} = ±1 and the other has charJ_{i0} = 0
        rcases charJ_bounds S.core i0 a with ha | ha | ha <;>
        rcases charJ_bounds S.core i0 b with hb | hb | hb
        · rw [hEval, ha, hb] at hOdd; exact absurd ⟨1, by omega⟩ hOdd
        · rw [hEval, ha, hb] at hOdd; exact absurd ⟨0, by omega⟩ hOdd
        · have hui : isInteriorOf S.core i0 a := Or.inl ((charJ_eq_one_iff S.core i0 a).mp ha)
          have hni : ¬ isInteriorOf S.core i0 b := by
            intro h; rcases h with x | y
            · have := (charJ_eq_one_iff S.core i0 b).mpr x; omega
            · have := (charJ_eq_neg_one_iff S.core i0 b).mpr y; omega
          refine ⟨a, b, hui, hNoOtherInt a b hui hL hni, ?_, hL⟩
          have hd := Int.dvd_neg.mpr hJeq; rw [hEval, hb, Int.add_zero] at hd
          rwa [show -(evalChar (charJ S.core i0) D - charJ S.core i0 a) = charJ S.core i0 a - evalChar (charJ S.core i0) D by omega] at hd
        · rw [hEval, ha, hb] at hOdd; exact absurd ⟨0, by omega⟩ hOdd
        · rw [hEval, ha, hb] at hOdd; exact absurd ⟨-1, by omega⟩ hOdd
        · have hui : isInteriorOf S.core i0 a := Or.inr ((charJ_eq_neg_one_iff S.core i0 a).mp ha)
          have hni : ¬ isInteriorOf S.core i0 b := by
            intro h; rcases h with x | y
            · have := (charJ_eq_one_iff S.core i0 b).mpr x; omega
            · have := (charJ_eq_neg_one_iff S.core i0 b).mpr y; omega
          refine ⟨a, b, hui, hNoOtherInt a b hui hL hni, ?_, hL⟩
          have hd := Int.dvd_neg.mpr hJeq; rw [hEval, hb, Int.add_zero] at hd
          rwa [show -(evalChar (charJ S.core i0) D - charJ S.core i0 a) = charJ S.core i0 a - evalChar (charJ S.core i0) D by omega] at hd
        · have hui : isInteriorOf S.core i0 b := Or.inl ((charJ_eq_one_iff S.core i0 b).mp hb)
          have hni : ¬ isInteriorOf S.core i0 a := by
            intro h; rcases h with x | y
            · have := (charJ_eq_one_iff S.core i0 a).mpr x; omega
            · have := (charJ_eq_neg_one_iff S.core i0 a).mpr y; omega
          have hLswap : ∀ v, E v = listCountInt v [chX S.core k' n hn m hm, chY S.core k' n hn m hm, b, a] := fun v => by
            rw [hL v]; simp only [listCountInt]; omega
          refine ⟨b, a, hui, hNoOtherInt b a hui hLswap hni, ?_, hLswap⟩
          have hd := Int.dvd_neg.mpr hJeq; rw [hEval, ha, Int.zero_add] at hd
          rwa [show -(evalChar (charJ S.core i0) D - charJ S.core i0 b) = charJ S.core i0 b - evalChar (charJ S.core i0) D by omega] at hd
        · have hui : isInteriorOf S.core i0 b := Or.inr ((charJ_eq_neg_one_iff S.core i0 b).mp hb)
          have hni : ¬ isInteriorOf S.core i0 a := by
            intro h; rcases h with x | y
            · have := (charJ_eq_one_iff S.core i0 a).mpr x; omega
            · have := (charJ_eq_neg_one_iff S.core i0 a).mpr y; omega
          have hLswap : ∀ v, E v = listCountInt v [chX S.core k' n hn m hm, chY S.core k' n hn m hm, b, a] := fun v => by
            rw [hL v]; simp only [listCountInt]; omega
          refine ⟨b, a, hui, hNoOtherInt b a hui hLswap hni, ?_, hLswap⟩
          have hd := Int.dvd_neg.mpr hJeq; rw [hEval, ha, Int.zero_add] at hd
          rwa [show -(evalChar (charJ S.core i0) D - charJ S.core i0 b) = charJ S.core i0 b - evalChar (charJ S.core i0) D by omega] at hd
        · rw [hEval, ha, hb] at hOdd; exact absurd ⟨0, by omega⟩ hOdd
      obtain ⟨u0, z0, hu0, hni0, hJu0, hLu0⟩ := hExtract j (by omega) hne0 E0 a0 b0 hEq0 hL0
      obtain ⟨u1, z1, hu1, hni1, hJu1, hLu1⟩ := hExtract (j + 1) hj1 hne1 E1 a1 b1 hEq1 hL1
      -- Since 4 ∣ (J_{i0}(u0) - J_{i0}(u1)) and both are interior to i0, u0 = u1!
      have huEq : u0 = u1 := by
        have hdiff := Int.dvd_sub hJu0 hJu1
        rw [show (charJ S.core i0 u0 - evalChar (charJ S.core i0) D) -
          (charJ S.core i0 u1 - evalChar (charJ S.core i0) D) = charJ S.core i0 u0 - charJ S.core i0 u1 by omega] at hdiff
        rcases hu0 with hx0 | hy0 <;> rcases hu1 with hx1 | hy1
        · exact Fin.ext (by omega)
        · rw [(charJ_eq_one_iff S.core i0 u0).mpr hx0, (charJ_eq_neg_one_iff S.core i0 u1).mpr hy1] at hdiff
          obtain ⟨q, hq⟩ := hdiff; omega
        · rw [(charJ_eq_neg_one_iff S.core i0 u0).mpr hy0, (charJ_eq_one_iff S.core i0 u1).mpr hx1] at hdiff
          obtain ⟨q, hq⟩ := hdiff; omega
        · exact Fin.ext (by omega)
      -- Therefore K_i(E0) - K_i(E1) = 4*[z0 ∈ Y_i] - 4*[z1 ∈ Y_i] ≡ 0 (mod 8) ⇒ z0 ∈ Y_i ↔ z1 ∈ Y_i!
      have hConnIff : ∀ i, i < k' → (inConnY S.core i z0 ↔ inConnY S.core i z1) := by
        intro i hi
        have hKeq := harmonic_char_invariant G (charK S.core i) 8 (charK_harmonic S.core k' n hn i (by omega)) (hEq0.symm.trans hEq1)
        rw [evalChar_of_listCount _ _ _ hLu0, evalChar_of_listCount _ _ _ hLu1, huEq] at hKeq
        simp only [listSumBy, Int.add_zero] at hKeq
        have hp0 := charK_pair_zero S.core i j _ _ (chX_val S.core k' n hn j (by omega)) (chY_val S.core k' n hn j (by omega))
        have hp1 := charK_pair_zero S.core i (j + 1) _ _ (chX_val S.core k' n hn (j + 1) hj1) (chY_val S.core k' n hn (j + 1) hj1)
        rw [charK_of_nonInterior S.core i z0 hni0, charK_of_nonInterior S.core i z1 hni1] at hKeq
        obtain ⟨q, hq⟩ := hKeq
        by_cases h0 : inConnY S.core i z0 <;> by_cases h1 : inConnY S.core i z1 <;>
          simp only [h0, h1, ↓reduceIte] at hq ⊢ <;> constructor <;> intro _ <;> first | trivial | omega
      -- Apply two_step_window_absurd on E1 - E0!
      have hdvd := gRepMod_list_dvd S k' n hn (hEq1.symm.trans hEq0) _ _ hLu1 hLu0
      simp only [listSumBy, Int.add_zero] at hdvd
      rw [gRepMod_interior S k' (Or.inl (chX_val S.core k' n hn (j + 1) hj1)),
          gRepMod_interior S k' (Or.inr (chY_val S.core k' n hn (j + 1) hj1)),
          gRepMod_interior S k' (Or.inl (chX_val S.core k' n hn j (by omega))),
          gRepMod_interior S k' (Or.inr (chY_val S.core k' n hn j (by omega))),
          huEq] at hdvd
      have hstep := gRep_xy_step S j
      have hdvd' : S.specN k' ∣ (8 * S.s + gRepMod S k' z1 - gRepMod S k' z0) := by
        have hrew : (S.s * (4 * ((j + 1 : Nat) : Int) + 3) + (S.s * (4 * ((j + 1 : Nat) : Int) + 3) + (gRepMod S k' u1 + gRepMod S k' z1))) -
            (S.s * (4 * (j : Int) + 3) + (S.s * (4 * (j : Int) + 3) + (gRepMod S k' u1 + gRepMod S k' z0))) =
            8 * S.s + gRepMod S k' z1 - gRepMod S k' z0 := by omega
        rwa [hrew] at hdvd
      have hNge : 16 * S.s + S.c0 ≤ S.specN k' := by
        unfold ChainCharSpec.specN
        have hle : 4 * S.s * 4 ≤ 4 * S.s * ((k' : Int) + 1) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h16 : 4 * S.s * 4 = 16 * S.s := by rw [Int.mul_comm (4 * S.s) 4, ← Int.mul_assoc, show (4 : Int) * 4 = 16 from rfl]
        omega
      rcases vertex_trichotomy S.core k' n hn z0 with ⟨l, _, hlInt⟩ | ⟨i, hi, hiY0⟩ | hT0
      · exact absurd hlInt (hni0 l)
      · have hiY1 := (hConnIff i hi).mp hiY0
        have hb0 := gRepMod_inConnY S k' hi hiY0
        have hb1 := gRepMod_inConnY S k' hi hiY1
        have hwidth : S.s * (4 * (i : Int) + 6) - S.s * (4 * (i : Int) + 4) = 2 * S.s := by
          rw [← Int.mul_sub, show (4 * (i : Int) + 6) - (4 * (i : Int) + 4) = 2 by omega, Int.mul_comm]
        exact two_step_window_absurd hs hNpos hb0 hb1 (by omega) (by omega) hdvd'
      · have hT1 : inT0 S.core k' z1 := by
          rcases vertex_trichotomy S.core k' n hn z1 with ⟨l, _, hlInt⟩ | ⟨i, hi, hiY1⟩ | hT1
          · exact absurd hlInt (hni1 l)
          · exfalso; have hiY0 := (hConnIff i hi).mpr hiY1
            rcases hiY0 with h1 | h2 <;> rcases hT0 with hc | ha | hb <;> omega
          · exact hT1
        exact two_step_window_absurd hs hNpos (gRepMod_inT0 S k' hT0) (gRepMod_inT0 S k' hT1) (by omega) (by omega) hdvd'

/-- **Step 3 (`K(D) = 0`):** For `k ≥ 4` (`3 ≤ k'`), every degree-4 positive-rank divisor `D`
has `8 ∣ charK_i(D)` for every `i < k'`. -/
theorem spec_step3_K_zero (S : ChainCharSpec) (k' n : Nat) (hk' : 3 ≤ k')
    (hn : n = S.core.base + 4 * (k' + 1)) {D : Fin n → Int}
    (hDeg : divDeg D = 4) (hPos : HasPosRank (chainGraph S.core (k' + 1) n) D) :
    ∀ i, i < k' → (8 : Int) ∣ evalChar (charK S.core i) D := by
  let G := chainGraph S.core (k' + 1) n
  have hJ0 := spec_step1_J_zero S k' n hk' hn hDeg hPos
  have hNpos := S.specN_pos k'
  have hs := S.hs; have hc0lo := S.hc0_lo; have hc0hi := S.hc0_hi
  have hNge : 16 * S.s + S.c0 ≤ S.specN k' := by
    unfold ChainCharSpec.specN
    have hle : 4 * S.s * 4 ≤ 4 * S.s * ((k' : Int) + 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h16 : 4 * S.s * 4 = 16 * S.s := by rw [Int.mul_comm (4 * S.s) 4, ← Int.mul_assoc, show (4 : Int) * 4 = 16 from rfl]
    omega
  -- Helper: K_i(4(x_j)) = 4 if j = i ∨ j = i + 1, else 0
  have hK4x : ∀ i j (hj : j < k' + 1),
      4 * charK S.core i (chX S.core k' n hn j hj) = if j = i ∨ j = i + 1 then 4 else 0 := by
    intro i j hj
    simp only [charK]; rw [chX_val]; simp only [charKVal, charJVal]
    rw [ite_eq_right (by omega : S.core.base + 4 * j + 1 ≠ S.core.base + 4 * i + 2),
        ite_eq_right (by omega : S.core.base + 4 * j + 1 ≠ S.core.base + 4 * (i + 1) + 2),
        ite_eq_right (by omega : S.core.base + 4 * j + 1 ≠ S.core.base + 4 * i + 3),
        ite_eq_right (by omega : S.core.base + 4 * j + 1 ≠ S.core.base + 4 * (i + 1))]
    by_cases h1 : j = i
    · subst h1; rw [ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left (Or.inl rfl)]; omega
    · by_cases h2 : j = i + 1
      · subst h2; rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_left (Or.inr rfl)]; omega
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
  -- Helper: classify member through x_j when we know some connector i1 has ¬ 8 ∣ K_{i1}(D)
  have hMemNonInt : ∀ j (hj : j < k' + 1),
      (∃ i, i < k' ∧ (¬ (8 : Int) ∣ evalChar (charK S.core i) D) ∧ j ≠ i ∧ j ≠ i + 1) ∨
      (∃ i, i < k' ∧ ((8 : Int) ∣ evalChar (charK S.core i) D) ∧ (j = i ∨ j = i + 1)) →
      (∃ i1, i1 < k' ∧ ¬ (8 : Int) ∣ evalChar (charK S.core i1) D) →
      ∃ (E : Fin n → Int) (z1 z2 : Fin n), LinEquiv G D E ∧
        (∀ l, ¬ isInteriorOf S.core l z1) ∧ (∀ l, ¬ isInteriorOf S.core l z2) ∧
        (∀ v, E v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, z1, z2]) ∧
        (∀ i, i < k' → ((8 : Int) ∣ evalChar (charK S.core i) D ↔ (inConnY S.core i z1 ↔ inConnY S.core i z2))) := by
    intro j hj hNo4x ⟨i1, hi1, hK1⟩
    obtain ⟨E, hEq, hEffE, hAt⟩ := hPos (chX S.core k' n hn j hj)
    have hDegE : divDeg E = 4 := by rw [hEq.divDeg_eq, hDeg]
    obtain ⟨u1, u2, u3, hL⟩ := effective_deg4_at hEffE hDegE hAt
    have hJE : ∀ l, l < k' + 1 → (4 : Int) ∣ evalChar (charJ S.core l) E := fun l hl => by
      have hJeq := harmonic_char_invariant G (charJ S.core l) 4 (charJ_harmonic S.core k' n hn l hl) hEq
      have := Int.dvd_sub (hJ0 l hl) hJeq
      rwa [show evalChar (charJ S.core l) D - (evalChar (charJ S.core l) D - evalChar (charJ S.core l) E) =
        evalChar (charJ S.core l) E by omega] at this
    rcases deg4_shape_at_x S.core k' n hn j hj E u1 u2 u3 hL hJE with h4x | ⟨l, hl, hC⟩ | ⟨z1, z2, hni1, hni2, hLz⟩
    · exfalso
      rcases hNo4x with ⟨i, hi, hKi, hne1, hne2⟩ | ⟨i, hi, hKi, hor⟩
      · have hKeq := harmonic_char_invariant G (charK S.core i) 8 (charK_harmonic S.core k' n hn i (by omega)) hEq
        have hKE : evalChar (charK S.core i) E = 0 := by
          rw [evalChar_of_listCount _ _ _ h4x]; simp only [listSumBy, Int.add_zero]
          have h4 := hK4x i j hj; rw [ite_eq_right (by omega)] at h4; omega
        rw [hKE, Int.sub_zero] at hKeq; exact hKi hKeq
      · have hKeq := harmonic_char_invariant G (charK S.core i) 8 (charK_harmonic S.core k' n hn i (by omega)) hEq
        have hKE : evalChar (charK S.core i) E = 4 := by
          rw [evalChar_of_listCount _ _ _ h4x]; simp only [listSumBy, Int.add_zero]
          have h4 := hK4x i j hj; rw [ite_eq_left hor] at h4; omega
        have h84 : (8 : Int) ∣ 4 := by
          have := Int.dvd_sub hKi hKeq
          rwa [hKE, show evalChar (charK S.core i) D - (evalChar (charK S.core i) D - 4) = 4 by omega] at this
        obtain ⟨q, hq⟩ := h84; omega
    · exfalso
      have hKeq := harmonic_char_invariant G (charK S.core i1) 8 (charK_harmonic S.core k' n hn i1 (by omega)) hEq
      have hKE : evalChar (charK S.core i1) E = 0 := by
        rw [evalChar_of_listCount _ _ _ hC]; simp only [listSumBy, Int.add_zero]
        have p1 := charK_pair_zero S.core i1 j _ _ (chX_val S.core k' n hn j hj) (chY_val S.core k' n hn j hj)
        have p2 := charK_pair_zero S.core i1 l _ _ (chX_val S.core k' n hn l hl) (chY_val S.core k' n hn l hl)
        omega
      rw [hKE, Int.sub_zero] at hKeq; exact hK1 hKeq
    · refine ⟨E, z1, z2, hEq, hni1, hni2, hLz, fun i hi => ?_⟩
      have hKeq := harmonic_char_invariant G (charK S.core i) 8 (charK_harmonic S.core k' n hn i (by omega)) hEq
      have hKE : evalChar (charK S.core i) E = (if inConnY S.core i z1 then 4 else 0) + (if inConnY S.core i z2 then 4 else 0) := by
        rw [evalChar_of_listCount _ _ _ hLz]; simp only [listSumBy, Int.add_zero]
        have p1 := charK_pair_zero S.core i j _ _ (chX_val S.core k' n hn j hj) (chY_val S.core k' n hn j hj)
        rw [charK_of_nonInterior S.core i z1 hni1, charK_of_nonInterior S.core i z2 hni2]; omega
      obtain ⟨q, hq⟩ := hKeq
      rw [hKE] at hq
      by_cases h1 : inConnY S.core i z1 <;> by_cases h2 : inConnY S.core i z2 <;>
        simp only [h1, h2, ↓reduceIte] at hq
      · exact ⟨fun _ => ⟨fun _ => h2, fun _ => h1⟩, fun _ => ⟨q + 1, by omega⟩⟩
      · exact ⟨fun ⟨r, hr⟩ => by omega, fun h => absurd (h.mp h1) h2⟩
      · exact ⟨fun ⟨r, hr⟩ => by omega, fun h => absurd (h.mpr h2) h1⟩
      · exact ⟨fun _ => ⟨fun h => absurd h h1, fun h => absurd h h2⟩, fun _ => ⟨q, by omega⟩⟩
  -- Now prove ¬ ∃ i1 < k' with ¬ 8 ∣ K_{i1}(D)
  intro i1 hi1
  apply Classical.byContradiction; intro hK1
  -- Case 1: Is there a second connector i2 ≠ i1 with ¬ 8 ∣ K_{i2}(D)?
  by_cases hTwoK : ∃ i2, i2 < k' ∧ i2 ≠ i1 ∧ ¬ (8 : Int) ∣ evalChar (charK S.core i2) D
  · obtain ⟨i2, hi2, hne12, hK2⟩ := hTwoK
    -- Find two consecutive diamonds j, j+1 that both fail 4(x_j) (at most ONE diamond can hit BOTH i1 and i2, namely max(i1, i2) if |i1-i2|=1!)
    have hBad : ∀ j, j < k' + 1 → ¬ (j = i1 ∨ j = i1 + 1) ∨ ¬ (j = i2 ∨ j = i2 + 1) →
        (∃ i, i < k' ∧ (¬ (8 : Int) ∣ evalChar (charK S.core i) D) ∧ j ≠ i ∧ j ≠ i + 1) := by
      intro j _ hnot
      rcases hnot with h1 | h2
      · exact ⟨i1, hi1, hK1, fun h => h1 (Or.inl h), fun h => h1 (Or.inr h)⟩
      · exact ⟨i2, hi2, hK2, fun h => h2 (Or.inl h), fun h => h2 (Or.inr h)⟩
    have hPair : ∃ j, j + 1 < k' + 1 ∧
        (¬ (j = i1 ∨ j = i1 + 1) ∨ ¬ (j = i2 ∨ j = i2 + 1)) ∧
        (¬ (j + 1 = i1 ∨ j + 1 = i1 + 1) ∨ ¬ (j + 1 = i2 ∨ j + 1 = i2 + 1)) := by
      -- Only one nat can satisfy (m = i1 ∨ m = i1 + 1) ∧ (m = i2 ∨ m = i2 + 1) since i1 ≠ i2!
      by_cases h01 : (¬ (0 = i1 ∨ 0 = i1 + 1) ∨ ¬ (0 = i2 ∨ 0 = i2 + 1)) ∧
                     (¬ (1 = i1 ∨ 1 = i1 + 1) ∨ ¬ (1 = i2 ∨ 1 = i2 + 1))
      · exact ⟨0, by omega, h01.1, h01.2⟩
      · exact ⟨2, by omega, by omega, by omega⟩
    obtain ⟨j, hj1, hb0, hb1⟩ := hPair
    obtain ⟨E0, a0, b0, hEq0, hni0a, hni0b, hL0, hKiff0⟩ :=
      hMemNonInt j (by omega) (Or.inl (hBad j (by omega) hb0)) ⟨i1, hi1, hK1⟩
    obtain ⟨E1, a1, b1, hEq1, hni1a, hni1b, hL1, hKiff1⟩ :=
      hMemNonInt (j + 1) hj1 (Or.inl (hBad (j + 1) hj1 hb1)) ⟨i1, hi1, hK1⟩
    -- For E0 and E1, {a, b} MUST hit BOTH Y_{i1} and Y_{i2}!
    have hBounds : ∀ (a b : Fin n),
        (∀ i, i < k' → ((8 : Int) ∣ evalChar (charK S.core i) D ↔ (inConnY S.core i a ↔ inConnY S.core i b))) →
        S.s * (4 * (i1 : Int) + 4) + S.s * (4 * (i2 : Int) + 4) ≤ gRepMod S k' a + gRepMod S k' b ∧
        gRepMod S k' a + gRepMod S k' b ≤ S.s * (4 * (i1 : Int) + 6) + S.s * (4 * (i2 : Int) + 6) := by
      intro a b hiff
      have h1 : (inConnY S.core i1 a ∧ ¬ inConnY S.core i1 b) ∨ (¬ inConnY S.core i1 a ∧ inConnY S.core i1 b) := by
        have h := hiff i1 hi1
        by_cases ha : inConnY S.core i1 a <;> by_cases hb : inConnY S.core i1 b
        · exact absurd (h.mpr ⟨fun _ => hb, fun _ => ha⟩) hK1
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd (h.mpr ⟨fun x => absurd x ha, fun x => absurd x hb⟩) hK1
      have h2 : (inConnY S.core i2 a ∧ ¬ inConnY S.core i2 b) ∨ (¬ inConnY S.core i2 a ∧ inConnY S.core i2 b) := by
        have h := hiff i2 hi2
        by_cases ha : inConnY S.core i2 a <;> by_cases hb : inConnY S.core i2 b
        · exact absurd (h.mpr ⟨fun _ => hb, fun _ => ha⟩) hK2
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd (h.mpr ⟨fun x => absurd x ha, fun x => absurd x hb⟩) hK2
      rcases h1 with ⟨ha1, _⟩ | ⟨_, hb1⟩ <;> rcases h2 with ⟨ha2, _⟩ | ⟨_, hb2⟩
      · exfalso; rcases ha1 with x | x <;> rcases ha2 with y | y <;> omega
      · have ba := gRepMod_inConnY S k' hi1 ha1; have bb := gRepMod_inConnY S k' hi2 hb2; omega
      · have ba := gRepMod_inConnY S k' hi2 ha2; have bb := gRepMod_inConnY S k' hi1 hb1; omega
      · exfalso; rcases hb1 with x | x <;> rcases hb2 with y | y <;> omega
    have hB0 := hBounds a0 b0 hKiff0
    have hB1 := hBounds a1 b1 hKiff1
    have hdvd := gRepMod_list_dvd S k' n hn (hEq1.symm.trans hEq0) _ _ hL1 hL0
    simp only [listSumBy, Int.add_zero] at hdvd
    rw [gRepMod_interior S k' (Or.inl (chX_val S.core k' n hn (j + 1) hj1)),
        gRepMod_interior S k' (Or.inr (chY_val S.core k' n hn (j + 1) hj1)),
        gRepMod_interior S k' (Or.inl (chX_val S.core k' n hn j (by omega))),
        gRepMod_interior S k' (Or.inr (chY_val S.core k' n hn j (by omega)))] at hdvd
    have hstep := gRep_xy_step S j
    have hdvd' : S.specN k' ∣ (8 * S.s + (gRepMod S k' a1 + gRepMod S k' b1) - (gRepMod S k' a0 + gRepMod S k' b0)) := by
      have hrew : (S.s * (4 * ((j + 1 : Nat) : Int) + 3) + (S.s * (4 * ((j + 1 : Nat) : Int) + 3) + (gRepMod S k' a1 + gRepMod S k' b1))) -
          (S.s * (4 * (j : Int) + 3) + (S.s * (4 * (j : Int) + 3) + (gRepMod S k' a0 + gRepMod S k' b0))) =
          8 * S.s + (gRepMod S k' a1 + gRepMod S k' b1) - (gRepMod S k' a0 + gRepMod S k' b0) := by omega
      rwa [hrew] at hdvd
    have hw1 : S.s * (4 * (i1 : Int) + 6) - S.s * (4 * (i1 : Int) + 4) = 2 * S.s := by
      rw [← Int.mul_sub, show (4 * (i1 : Int) + 6) - (4 * (i1 : Int) + 4) = 2 by omega, Int.mul_comm]
    have hw2 : S.s * (4 * (i2 : Int) + 6) - S.s * (4 * (i2 : Int) + 4) = 2 * S.s := by
      rw [← Int.mul_sub, show (4 * (i2 : Int) + 6) - (4 * (i2 : Int) + 4) = 2 by omega, Int.mul_comm]
    exact two_step_window_absurd hs hNpos hB0 hB1 (by omega) (by omega) hdvd'
  · -- Exactly ONE nonzero connector i1!
    have hAllOther : ∀ i, i < k' → i ≠ i1 → (8 : Int) ∣ evalChar (charK S.core i) D := by
      intro i hi hne; apply Classical.byContradiction; intro hns; exact hTwoK ⟨i, hi, hne, hns⟩
    -- 4(x_j) can only occur at j = 0 (if i1 = 0) or j = k' (if i1 = k' - 1).
    -- Pick 3 consecutive diamonds {j, j+1, j+2}: {1,2,3} if i1 = 0, else {0,1,2}!
    have hTriple : ∃ j, j + 2 < k' + 1 ∧
        (∀ m, m ∈ [j, j + 1, j + 2] →
          (∃ i, i < k' ∧ (¬ (8 : Int) ∣ evalChar (charK S.core i) D) ∧ m ≠ i ∧ m ≠ i + 1) ∨
          (∃ i, i < k' ∧ ((8 : Int) ∣ evalChar (charK S.core i) D) ∧ (m = i ∨ m = i + 1))) := by
      by_cases h0 : i1 = 0
      · refine ⟨1, by omega, fun m hm => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact Or.inr ⟨1, by omega, hAllOther 1 (by omega) (by omega), Or.inl rfl⟩
        · exact Or.inl ⟨0, by omega, by rwa [← h0], by omega, by omega⟩
        · exact Or.inl ⟨0, by omega, by rwa [← h0], by omega, by omega⟩
      · refine ⟨0, by omega, fun m hm => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact Or.inr ⟨0, by omega, hAllOther 0 (by omega) (by omega), Or.inl rfl⟩
        · exact Or.inr ⟨0, by omega, hAllOther 0 (by omega) (by omega), Or.inr rfl⟩
        · by_cases h1 : i1 = 1
          · exact Or.inr ⟨2, by omega, hAllOther 2 (by omega) (by omega), Or.inl rfl⟩
          · by_cases h2 : i1 = 2
            · exact Or.inr ⟨1, by omega, hAllOther 1 (by omega) (by omega), Or.inr rfl⟩
            · exact Or.inl ⟨i1, hi1, hK1, by omega, by omega⟩
    obtain ⟨j, hj2, hOK⟩ := hTriple
    obtain ⟨E0, a0, b0, hEq0, hni0a, hni0b, hL0, hKiff0⟩ :=
      hMemNonInt j (by omega) (hOK j (by simp)) ⟨i1, hi1, hK1⟩
    obtain ⟨E1, a1, b1, hEq1, hni1a, hni1b, hL1, hKiff1⟩ :=
      hMemNonInt (j + 1) (by omega) (hOK (j + 1) (by simp)) ⟨i1, hi1, hK1⟩
    obtain ⟨E2, a2, b2, hEq2, hni2a, hni2b, hL2, hKiff2⟩ :=
      hMemNonInt (j + 2) hj2 (hOK (j + 2) (by simp)) ⟨i1, hi1, hK1⟩
    -- For each of E0, E1, E2: one of {a, b} is in Y_{i1} and the other is in T_0!
    have hBounds : ∀ (a b : Fin n),
        (∀ l, ¬ isInteriorOf S.core l a) → (∀ l, ¬ isInteriorOf S.core l b) →
        (∀ i, i < k' → ((8 : Int) ∣ evalChar (charK S.core i) D ↔ (inConnY S.core i a ↔ inConnY S.core i b))) →
        S.s * (4 * (i1 : Int) + 4) - S.c0 ≤ gRepMod S k' a + gRepMod S k' b ∧
        gRepMod S k' a + gRepMod S k' b ≤ S.s * (4 * (i1 : Int) + 6) + 2 * S.s := by
      intro a b hnia hnib hiff
      have h1 : (inConnY S.core i1 a ∧ ¬ inConnY S.core i1 b) ∨ (¬ inConnY S.core i1 a ∧ inConnY S.core i1 b) := by
        have h := hiff i1 hi1
        by_cases ha : inConnY S.core i1 a <;> by_cases hb : inConnY S.core i1 b
        · exact absurd (h.mpr ⟨fun _ => hb, fun _ => ha⟩) hK1
        · exact Or.inl ⟨ha, hb⟩
        · exact Or.inr ⟨ha, hb⟩
        · exact absurd (h.mpr ⟨fun x => absurd x ha, fun x => absurd x hb⟩) hK1
      have hOtherT0 : ∀ x y : Fin n, (∀ l, ¬ isInteriorOf S.core l y) →
          inConnY S.core i1 x →
          (∀ i, i < k' → ((8 : Int) ∣ evalChar (charK S.core i) D ↔ (inConnY S.core i x ↔ inConnY S.core i y))) →
          inT0 S.core k' y := by
        intro x y hniy hx hxy
        rcases vertex_trichotomy S.core k' n hn y with ⟨l, _, hl⟩ | ⟨i, hi, hiy⟩ | hT
        · exact absurd hl (hniy l)
        · by_cases heq : i = i1
          · subst heq; exfalso
            have h := hxy i hi
            exact hK1 (h.mpr ⟨fun _ => hiy, fun _ => hx⟩)
          · exfalso
            have hix : inConnY S.core i x := ((hxy i hi).mp (hAllOther i hi heq)).mpr hiy
            rcases hx with p | p <;> rcases hix with q | q <;> omega
        · exact hT
      rcases h1 with ⟨ha1, _⟩ | ⟨_, hb1⟩
      · have hbT : inT0 S.core k' b := hOtherT0 a b hnib ha1 hiff
        have ba := gRepMod_inConnY S k' hi1 ha1; have bb := gRepMod_inT0 S k' hbT; omega
      · have haT : inT0 S.core k' a := hOtherT0 b a hnia hb1 (fun i hi => by
          have := hiff i hi; exact ⟨fun h => (this.mp h).symm, fun h => this.mpr h.symm⟩)
        have bb := gRepMod_inConnY S k' hi1 hb1; have ba := gRepMod_inT0 S k' haT; omega
    have hB0 := hBounds a0 b0 hni0a hni0b hKiff0
    have hB1 := hBounds a1 b1 hni1a hni1b hKiff1
    have hB2 := hBounds a2 b2 hni2a hni2b hKiff2
    have hStepDvd : ∀ (m : Nat) (hm1 : m + 1 < k' + 1) (Ea Eb : Fin n → Int) (aa ba ab bb : Fin n),
        LinEquiv G D Ea → LinEquiv G D Eb →
        (∀ v, Ea v = listCountInt v [chX S.core k' n hn m (by omega), chY S.core k' n hn m (by omega), aa, ba]) →
        (∀ v, Eb v = listCountInt v [chX S.core k' n hn (m + 1) hm1, chY S.core k' n hn (m + 1) hm1, ab, bb]) →
        S.specN k' ∣ (8 * S.s + (gRepMod S k' ab + gRepMod S k' bb) - (gRepMod S k' aa + gRepMod S k' ba)) := by
      intro m hm1 Ea Eb aa ba ab bb hEqa hEqb hLa hLb
      have hdvd := gRepMod_list_dvd S k' n hn (hEqb.symm.trans hEqa) _ _ hLb hLa
      simp only [listSumBy, Int.add_zero] at hdvd
      rw [gRepMod_interior S k' (Or.inl (chX_val S.core k' n hn (m + 1) hm1)),
          gRepMod_interior S k' (Or.inr (chY_val S.core k' n hn (m + 1) hm1)),
          gRepMod_interior S k' (Or.inl (chX_val S.core k' n hn m (by omega))),
          gRepMod_interior S k' (Or.inr (chY_val S.core k' n hn m (by omega)))] at hdvd
      have hstep := gRep_xy_step S m
      have hrew : (S.s * (4 * ((m + 1 : Nat) : Int) + 3) + (S.s * (4 * ((m + 1 : Nat) : Int) + 3) + (gRepMod S k' ab + gRepMod S k' bb))) -
          (S.s * (4 * (m : Int) + 3) + (S.s * (4 * (m : Int) + 3) + (gRepMod S k' aa + gRepMod S k' ba))) =
          8 * S.s + (gRepMod S k' ab + gRepMod S k' bb) - (gRepMod S k' aa + gRepMod S k' ba) := by omega
      rwa [hrew] at hdvd
    have hd1 := hStepDvd j (by omega) E0 E1 a0 b0 a1 b1 hEq0 hEq1 hL0 hL1
    have hd2 := hStepDvd (j + 1) hj2 E1 E2 a1 b1 a2 b2 hEq1 hEq2 hL1 hL2
    have hw : S.s * (4 * (i1 : Int) + 6) - S.s * (4 * (i1 : Int) + 4) = 2 * S.s := by
      rw [← Int.mul_sub, show (4 * (i1 : Int) + 6) - (4 * (i1 : Int) + 4) = 2 by omega, Int.mul_comm]
    exact three_step_window_absurd hs hNpos hB0 hB1 hB2 (by omega) (by omega) hd1 hd2

/-- **Step 4(a) (`H`-free existence for `k ≥ 4`, ZERO finite tables!):**
For `k ≥ 4` (`3 ≤ k'`), every degree-4 positive-rank divisor `D` has an `H`-free member
`M = [x_j, y_j, z1, z2]` (`z1.val ≥ base, z2.val ≥ base`) for some `j < 3`. -/
theorem spec_step4a_Hfree (S : ChainCharSpec) (k' n : Nat) (hk' : 3 ≤ k')
    (hn : n = S.core.base + 4 * (k' + 1)) {D : Fin n → Int}
    (hDeg : divDeg D = 4) (hPos : HasPosRank (chainGraph S.core (k' + 1) n) D) :
    ∃ (j : Nat) (hj : j < k' + 1) (M : Fin n → Int) (z1 z2 : Fin n),
      LinEquiv (chainGraph S.core (k' + 1) n) D M ∧ IsEffective M ∧ divDeg M = 4 ∧
      S.core.base ≤ z1.val ∧ S.core.base ≤ z2.val ∧
      (∀ v, M v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, z1, z2]) := by
  let G := chainGraph S.core (k' + 1) n
  have hJ0 := spec_step1_J_zero S k' n hk' hn hDeg hPos
  have hK0 := spec_step3_K_zero S k' n hk' hn hDeg hPos
  have hNpos := S.specN_pos k'
  have hs := S.hs; have hc0lo := S.hc0_lo; have hc0hi := S.hc0_hi
  have hNge : 16 * S.s + S.c0 ≤ S.specN k' := by
    unfold ChainCharSpec.specN
    have hle : 4 * S.s * 4 ≤ 4 * S.s * ((k' : Int) + 1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h16 : 4 * S.s * 4 = 16 * S.s := by rw [Int.mul_comm (4 * S.s) 4, ← Int.mul_assoc, show (4 : Int) * 4 = 16 from rfl]
    omega
  -- For any j < k' + 1, member E_j through x_j is NEVER 4(x_j) (since k' ≥ 3 ⇒ some K_i(4(x_j)) = 4),
  -- so E_j = [x_j, y_j, z1, z2]; if NOT H-free, one of z1, z2 is in H and the other is in T_0!
  have hAtJ : ∀ j (hj : j < k' + 1),
      (∃ (M : Fin n → Int) (z1 z2 : Fin n), LinEquiv G D M ∧ IsEffective M ∧ divDeg M = 4 ∧
        S.core.base ≤ z1.val ∧ S.core.base ≤ z2.val ∧
        ∀ v, M v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, z1, z2]) ∨
      (∃ (E : Fin n → Int) (w1 w2 : Fin n), LinEquiv G D E ∧
        -2 * S.c0 ≤ gRepMod S k' w1 + gRepMod S k' w2 ∧
        gRepMod S k' w1 + gRepMod S k' w2 ≤ 2 * S.s ∧
        ∀ v, E v = listCountInt v [chX S.core k' n hn j hj, chY S.core k' n hn j hj, w1, w2]) := by
    intro j hj
    obtain ⟨E, hEq, hEffE, hAt⟩ := hPos (chX S.core k' n hn j hj)
    have hDegE : divDeg E = 4 := by rw [hEq.divDeg_eq, hDeg]
    obtain ⟨u1, u2, u3, hL⟩ := effective_deg4_at hEffE hDegE hAt
    have hJE : ∀ l, l < k' + 1 → (4 : Int) ∣ evalChar (charJ S.core l) E := fun l hl => by
      have hJeq := harmonic_char_invariant G (charJ S.core l) 4 (charJ_harmonic S.core k' n hn l hl) hEq
      have := Int.dvd_sub (hJ0 l hl) hJeq
      rwa [show evalChar (charJ S.core l) D - (evalChar (charJ S.core l) D - evalChar (charJ S.core l) E) =
        evalChar (charJ S.core l) E by omega] at this
    rcases deg4_shape_at_x S.core k' n hn j hj E u1 u2 u3 hL hJE with h4x | ⟨l, hl, hC⟩ | ⟨z1, z2, hni1, hni2, hLz⟩
    · exfalso
      -- Pick i < k' with j = i ∨ j = i + 1
      have hiEx : ∃ i, i < k' ∧ (j = i ∨ j = i + 1) := by
        by_cases hlt : j < k'
        · exact ⟨j, hlt, Or.inl rfl⟩
        · exact ⟨j - 1, by omega, Or.inr (by omega)⟩
      obtain ⟨i, hi, hor⟩ := hiEx
      have hKeq := harmonic_char_invariant G (charK S.core i) 8 (charK_harmonic S.core k' n hn i (by omega)) hEq
      have hKE : evalChar (charK S.core i) E = 4 := by
        rw [evalChar_of_listCount _ _ _ h4x]; simp only [listSumBy, Int.add_zero]
        simp only [charK]; rw [chX_val]; simp only [charKVal, charJVal]
        rw [ite_eq_right (by omega : S.core.base + 4 * j + 1 ≠ S.core.base + 4 * i + 2),
            ite_eq_right (by omega : S.core.base + 4 * j + 1 ≠ S.core.base + 4 * (i + 1) + 2),
            ite_eq_right (by omega : S.core.base + 4 * j + 1 ≠ S.core.base + 4 * i + 3),
            ite_eq_right (by omega : S.core.base + 4 * j + 1 ≠ S.core.base + 4 * (i + 1))]
        rcases hor with rfl | rfl
        · rw [ite_eq_left rfl, ite_eq_right (by omega)]; omega
        · rw [ite_eq_right (by omega), ite_eq_left rfl]; omega
      have h84 : (8 : Int) ∣ 4 := by
        have := Int.dvd_sub (hK0 i hi) hKeq
        rwa [hKE, show evalChar (charK S.core i) D - (evalChar (charK S.core i) D - 4) = 4 by omega] at this
      obtain ⟨q, hq⟩ := h84; omega
    · left
      refine ⟨E, chX S.core k' n hn l hl, chY S.core k' n hn l hl, hEq, hEffE, hDegE, ?_, ?_, hC⟩
      · rw [chX_val]; omega
      · rw [chY_val]; omega
    · by_cases hFree : S.core.base ≤ z1.val ∧ S.core.base ≤ z2.val
      · exact Or.inl ⟨E, z1, z2, hEq, hEffE, hDegE, hFree.1, hFree.2, hLz⟩
      · right
        -- Since K_i(E) ≡ 0 (mod 8) for all i, inConnY i z1 ↔ inConnY i z2!
        have hIff : ∀ i, i < k' → (inConnY S.core i z1 ↔ inConnY S.core i z2) := by
          intro i hi
          have hKeq := harmonic_char_invariant G (charK S.core i) 8 (charK_harmonic S.core k' n hn i (by omega)) hEq
          have hKE : (8 : Int) ∣ evalChar (charK S.core i) E := by
            have := Int.dvd_sub (hK0 i hi) hKeq
            rwa [show evalChar (charK S.core i) D - (evalChar (charK S.core i) D - evalChar (charK S.core i) E) =
              evalChar (charK S.core i) E by omega] at this
          rw [evalChar_of_listCount _ _ _ hLz] at hKE
          simp only [listSumBy, Int.add_zero] at hKE
          have hp := charK_pair_zero S.core i j _ _ (chX_val S.core k' n hn j hj) (chY_val S.core k' n hn j hj)
          rw [charK_of_nonInterior S.core i z1 hni1, charK_of_nonInterior S.core i z2 hni2] at hKE
          obtain ⟨q, hq⟩ := hKE
          by_cases h1 : inConnY S.core i z1 <;> by_cases h2 : inConnY S.core i z2 <;>
            simp only [h1, h2, ↓reduceIte] at hq <;> constructor <;> intro _ <;> first | trivial | omega
        -- One of z1, z2 is < base, so NOT in any Y_i ⇒ the other is also in T_0!
        have hT0both : (z1.val < S.core.base ∧ inT0 S.core k' z2) ∨ (z2.val < S.core.base ∧ inT0 S.core k' z1) := by
          by_cases hz1 : z1.val < S.core.base
          · left; refine ⟨hz1, ?_⟩
            rcases vertex_trichotomy S.core k' n hn z2 with ⟨l, _, hl⟩ | ⟨i, hi, hiy⟩ | hT
            · exact absurd hl (hni2 l)
            · exfalso; have := (hIff i hi).mpr hiy; rcases this with a | b <;> omega
            · exact hT
          · have hz2 : z2.val < S.core.base := by omega
            right; refine ⟨hz2, ?_⟩
            rcases vertex_trichotomy S.core k' n hn z1 with ⟨l, _, hl⟩ | ⟨i, hi, hiy⟩ | hT
            · exact absurd hl (hni1 l)
            · exfalso; have := (hIff i hi).mp hiy; rcases this with a | b <;> omega
            · exact hT
        refine ⟨E, z1, z2, hEq, ?_, ?_, hLz⟩
        · rcases hT0both with ⟨hc, ht⟩ | ⟨hc, ht⟩
          · have b1 := gRepMod_core S k' hc; have b2 := gRepMod_inT0 S k' ht; omega
          · have b2 := gRepMod_core S k' hc; have b1 := gRepMod_inT0 S k' ht; omega
        · rcases hT0both with ⟨hc, ht⟩ | ⟨hc, ht⟩
          · have b1 := gRepMod_core S k' hc; have b2 := gRepMod_inT0 S k' ht; omega
          · have b2 := gRepMod_core S k' hc; have b1 := gRepMod_inT0 S k' ht; omega
  rcases hAtJ 0 (by omega) with ⟨M, z1, z2, h⟩ | ⟨E0, a0, b0, hEq0, hlo0, hhi0, hL0⟩
  · exact ⟨0, by omega, M, z1, z2, h⟩
  rcases hAtJ 1 (by omega) with ⟨M, z1, z2, h⟩ | ⟨E1, a1, b1, hEq1, hlo1, hhi1, hL1⟩
  · exact ⟨1, by omega, M, z1, z2, h⟩
  rcases hAtJ 2 (by omega) with ⟨M, z1, z2, h⟩ | ⟨E2, a2, b2, hEq2, hlo2, hhi2, hL2⟩
  · exact ⟨2, by omega, M, z1, z2, h⟩
  -- All 3 of j = 0, 1, 2 failed to be H-free ⇒ three_step_window_absurd!
  exfalso
  have hStep : ∀ (m : Nat) (hm1 : m + 1 < k' + 1) (Ea Eb : Fin n → Int) (aa ba ab bb : Fin n),
      LinEquiv G D Ea → LinEquiv G D Eb →
      (∀ v, Ea v = listCountInt v [chX S.core k' n hn m (by omega), chY S.core k' n hn m (by omega), aa, ba]) →
      (∀ v, Eb v = listCountInt v [chX S.core k' n hn (m + 1) hm1, chY S.core k' n hn (m + 1) hm1, ab, bb]) →
      S.specN k' ∣ (8 * S.s + (gRepMod S k' ab + gRepMod S k' bb) - (gRepMod S k' aa + gRepMod S k' ba)) := by
    intro m hm1 Ea Eb aa ba ab bb hEqa hEqb hLa hLb
    have hdvd := gRepMod_list_dvd S k' n hn (hEqb.symm.trans hEqa) _ _ hLb hLa
    simp only [listSumBy, Int.add_zero] at hdvd
    rw [gRepMod_interior S k' (Or.inl (chX_val S.core k' n hn (m + 1) hm1)),
        gRepMod_interior S k' (Or.inr (chY_val S.core k' n hn (m + 1) hm1)),
        gRepMod_interior S k' (Or.inl (chX_val S.core k' n hn m (by omega))),
        gRepMod_interior S k' (Or.inr (chY_val S.core k' n hn m (by omega)))] at hdvd
    have hstep := gRep_xy_step S m
    have hrew : (S.s * (4 * ((m + 1 : Nat) : Int) + 3) + (S.s * (4 * ((m + 1 : Nat) : Int) + 3) + (gRepMod S k' ab + gRepMod S k' bb))) -
        (S.s * (4 * (m : Int) + 3) + (S.s * (4 * (m : Int) + 3) + (gRepMod S k' aa + gRepMod S k' ba))) =
        8 * S.s + (gRepMod S k' ab + gRepMod S k' bb) - (gRepMod S k' aa + gRepMod S k' ba) := by omega
    rwa [hrew] at hdvd
  have hd1 := hStep 0 (by omega) E0 E1 a0 b0 a1 b1 hEq0 hEq1 hL0 hL1
  have hd2 := hStep 1 (by omega) E1 E2 a1 b1 a2 b2 hEq1 hEq2 hL1 hL2
  exact three_step_window_absurd hs hNpos ⟨hlo0, hhi0⟩ ⟨hlo1, hhi1⟩ ⟨hlo2, hhi2⟩ (by omega) (by omega) hd1 hd2

/-! ### Finite `T_0` Tag Coding for Steps 4(b) and 5 (Part C) -/

/-- `T_0` vertex tag `t < base + 2`: `0..base-1` = core vertex `t`, `base` = `a_0`, `base + 1` = `b_{k-1}`. -/
def tagHv (S : ChainCharSpec) (t : Nat) : Int :=
  if h : t < S.core.base then S.Hv ⟨t, h⟩ else 0

def tagCk (S : ChainCharSpec) (t : Nat) : Int :=
  if t = S.core.base + 1 then 4 else 0

def tagCc (S : ChainCharSpec) (t : Nat) : Int :=
  if t = S.core.base then 2 else 0

/-- Extract the `T_0` tag (`< base + 2`) of any `v` satisfying `inT0 S.core k' v`. -/
def toT0Tag (S : ChainCharSpec) (_k' : Nat) {n : Nat} (v : Fin n) : Nat :=
  if v.val < S.core.base then v.val
  else if v.val = S.core.base then S.core.base
  else S.core.base + 1

theorem toT0Tag_spec (S : ChainCharSpec) (k' n : Nat) {v : Fin n} (hv : inT0 S.core k' v) :
    toT0Tag S k' v < S.core.base + 2 ∧
    S.specHvExt v = tagHv S (toT0Tag S k' v) ∧
    chainC S.core v.val = tagCk S (toT0Tag S k' v) * (k' + 1 : Int) + tagCc S (toT0Tag S k' v) := by
  unfold toT0Tag tagHv tagCk tagCc
  rcases hv with hc | ha | hb
  · rw [ite_eq_left hc, dite_eq_left hc, ite_eq_right (by omega), ite_eq_right (by omega),
        chainC_core S.core hc]
    simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, dite_eq_left hc, Int.zero_mul]
    exact ⟨by omega, trivial, by omega⟩
  · rw [ite_eq_right (by omega : ¬ v.val < S.core.base), ite_eq_left ha,
        dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, dite_eq_right (by omega : ¬ v.val < S.core.base), Int.zero_mul]
    have hca : chainC S.core v.val = 2 := by
      have : v.val = S.core.base + 4 * 0 := by omega
      rw [this, chainC_a]; omega
    exact ⟨by omega, trivial, by omega⟩
  · rw [ite_eq_right (by omega : ¬ v.val < S.core.base), ite_eq_right (by omega : v.val ≠ S.core.base),
        dite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
    simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, dite_eq_right (by omega : ¬ v.val < S.core.base)]
    rw [hb, chainC_b]
    exact ⟨by omega, trivial, by omega⟩

theorem toT0Tag_inj (S : ChainCharSpec) (k' n : Nat) {u v : Fin n}
    (hu : inT0 S.core k' u) (hv : inT0 S.core k' v) (hne : u ≠ v) :
    toT0Tag S k' u ≠ toT0Tag S k' v := by
  intro heq
  apply hne; apply Fin.ext
  unfold toT0Tag at heq
  rcases hu with huc | hua | hub
  · rw [ite_eq_left huc] at heq
    rcases hv with hvc | hva | hvb
    · rw [ite_eq_left hvc] at heq; exact heq
    · rw [ite_eq_right (by omega), ite_eq_left hva] at heq; omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at heq; omega
  · rw [ite_eq_right (by omega), ite_eq_left hua] at heq
    rcases hv with hvc | hva | hvb
    · rw [ite_eq_left hvc] at heq; omega
    · omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at heq; omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at heq
    rcases hv with hvc | hva | hvb
    · rw [ite_eq_left hvc] at heq; omega
    · rw [ite_eq_right (by omega), ite_eq_left hva] at heq; omega
    · omega

/-- Pure-Int quotient cancellation: if `s > 0`, `s * x + h = m * (4*s*k + c0)`, and `(h - c0*m) % s = 0`,
then `x = 4*m*k - (h - c0*m) / s`. -/
theorem cancel_s_eq {s k c0 m x h : Int} (hs : 0 < s)
    (heq : s * x + h = m * (4 * s * k + c0))
    (hmod : (h - c0 * m) % s = 0) :
    x = 4 * m * k - (h - c0 * m) / s := by
  have hdiv : h - c0 * m = s * ((h - c0 * m) / s) := by
    have hdm := Int.mul_ediv_add_emod (h - c0 * m) s
    rw [hmod, Int.add_zero] at hdm
    exact hdm.symm
  have hmul : m * (4 * s * k + c0) = s * (4 * m * k) + c0 * m := by
    rw [Int.mul_add, Int.mul_comm m c0]
    have h1 : m * (4 * s) = s * (4 * m) := by
      rw [Int.mul_comm m (4 * s), Int.mul_assoc 4 s m, Int.mul_comm 4 (s * m),
          Int.mul_assoc s m 4, Int.mul_comm m 4]
    rw [← Int.mul_assoc, h1, Int.mul_assoc]
  have hsx : s * x = s * (4 * m * k - (h - c0 * m) / s) := by
    rw [Int.mul_sub, ← hdiv]; omega
  exact Int.eq_of_mul_eq_mul_left (by omega) hsx

/-- Finite core residue certificate for Steps 4(b) and 5 (Part C) of a `ChainCharSpec`,
plus an optional mod-3 harmonic core character (`extraMod3`, zero for `W`, `haX` for `X`). -/
structure ChainLowerCert (S : ChainCharSpec) where
  /-- Step 4(b) non-`T_0` shapes: `Hv(v*) + optHv ≢ c0 * m (mod s)` for `|m| ≤ 3`. -/
  hStep4b_other : ∀ (t : Nat), t < S.core.base + 1 → ∀ m : Int, -3 ≤ m → m ≤ 3 →
    (S.Hv S.vstar + tagHv S t - S.c0 * m) % S.s ≠ 0
  /-- Step 4(b) all-`T_0` shapes: every triple `(v*, t1, t2, t3)` with `t1 ≤ t2 ≤ t3 < base + 2`
  matching `c0 * m (mod s)` gives either `(kc, cc) = (8, 6)` or an out-of-range coordinate for all `k ≥ 4`. -/
  hStep4b_T0 : ∀ (t1 t2 t3 : Nat), t1 ≤ t2 → t2 ≤ t3 → t3 < S.core.base + 2 →
    ∀ m : Int, -3 ≤ m → m ≤ 3 →
    let He := S.Hv S.vstar + tagHv S t1 + tagHv S t2 + tagHv S t3
    (He - S.c0 * m) % S.s = 0 →
    let kc := tagCk S t1 + tagCk S t2 + tagCk S t3 - 4 * m
    let cc := tagCc S t1 + tagCc S t2 + tagCc S t3 + (He - S.c0 * m) / S.s
    (kc = 8 ∧ cc = 6) ∨ (kc ≤ 0 ∧ 4 * kc + cc < 10) ∨ (16 ≤ kc ∧ 4 * kc + cc > 62)
  /-- Part C `nb = 1`: every pair `t1 < t2 < base + 2` matching `c0 * m (mod s)` either fails
  mod 4 or range for `k ≥ 4`, OR is one of the two universal parity shapes `(q, a_0)` / `(p, b_{k-1})`. -/
  hPartC_nb1 : ∀ (t1 t2 : Nat), t1 < t2 → t2 < S.core.base + 2 →
    ∀ m : Int, -3 ≤ m → m ≤ 3 →
    let He := tagHv S t1 + tagHv S t2
    (S.c0 * m - He) % S.s = 0 →
    let kc := 8 + 4 * m - (tagCk S t1 + tagCk S t2)
    let cc := 6 - (tagCc S t1 + tagCc S t2) + (S.c0 * m - He) / S.s
    (kc % 4 = 0 ∧ cc % 4 ≠ 2) ∨
    (kc ≤ 0 ∧ 4 * kc + cc < 6) ∨
    (8 ≤ kc ∧ 4 * kc + cc > 30) ∨
    (t1 = S.core.q ∧ t2 = S.core.base ∧ kc = 4 ∧ cc = 2) ∨
    (t1 = S.core.p ∧ t2 = S.core.base + 1 ∧ kc = 4 ∧ cc = 6)
  /-- Optional core-only mod-3 harmonic character (`0` on chain vertices). -/
  extraMod3 : Nat → Int
  hExtra_chain : ∀ u, S.core.base ≤ u → extraMod3 u = 0
  hExtra_harm : ∀ (k' n : Nat), n = S.core.base + 4 * (k' + 1) →
    IsHarmonicMod (chainGraph S.core (k' + 1) n) 3 (fun v => extraMod3 v.val)
  /-- Part C `nb = 0`: every 4-tuple `t1 < t2 < t3 < t4 < base + 2` matching `c0 * m (mod s)`
  either cannot satisfy `kc * k + cc = 0` for `k ≥ 4`, OR is all-core with `extraMod3 ≢ 0 (mod 3)`. -/
  hPartC_nb0 : ∀ (t1 t2 t3 t4 : Nat), t1 < t2 → t2 < t3 → t3 < t4 → t4 < S.core.base + 2 →
    ∀ m : Int, -3 ≤ m → m ≤ 3 →
    let He := tagHv S t1 + tagHv S t2 + tagHv S t3 + tagHv S t4
    (S.c0 * m - He) % S.s = 0 →
    let kc := 8 + 4 * m - (tagCk S t1 + tagCk S t2 + tagCk S t3 + tagCk S t4)
    let cc := 6 - (tagCc S t1 + tagCc S t2 + tagCc S t3 + tagCc S t4) + (S.c0 * m - He) / S.s
    (0 < kc ∧ 0 < 4 * kc + cc) ∨
    (kc < 0 ∧ 4 * kc + cc < 0) ∨
    (kc = 0 ∧ cc ≠ 0) ∨
    (t4 < S.core.base ∧ (extraMod3 t1 + extraMod3 t2 + extraMod3 t3 + extraMod3 t4) % 3 ≠ 0)

/-- **Step 4(b)–(c) (Uniqueness of the Fold Class for `k ≥ 4`):**
Every degree-4 positive-rank divisor `D` on `chainGraph S.core (k'+1) n` (`k' ≥ 3`) is
linearly equivalent to `foldDX S.core k' n hn 1 (by omega)`. -/
theorem spec_step4_fold_unique {S : ChainCharSpec} (C : ChainLowerCert S)
    (k' n : Nat) (hk' : 3 ≤ k') (hn : n = S.core.base + 4 * (k' + 1)) {D : Fin n → Int}
    (hDeg : divDeg D = 4) (hPos : HasPosRank (chainGraph S.core (k' + 1) n) D) :
    LinEquiv (chainGraph S.core (k' + 1) n) D (foldDX S.core k' n hn 1 (by omega)) := by
  let G := chainGraph S.core (k' + 1) n
  have hJ0 := spec_step1_J_zero S k' n hk' hn hDeg hPos
  have hK0 := spec_step3_K_zero S k' n hk' hn hDeg hPos
  obtain ⟨j, hj, M, z1, z2, hEqM, hEffM, hDegM, hz1ge, hz2ge, hLM⟩ :=
    spec_step4a_Hfree S k' n hk' hn hDeg hPos
  -- Bounds on C(M): 10 ≤ divC M ≤ 16*(k'+1) - 2, and divHv M = 0
  have hHvM : S.divHv M = 0 := by
    unfold ChainCharSpec.divHv
    rw [evalChar_of_listCount _ _ _ hLM]; simp only [listSumBy, Int.add_zero]
    simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]
    rw [dite_eq_right (by rw [chX_val]; omega), dite_eq_right (by rw [chY_val]; omega),
        dite_eq_right (by omega), dite_eq_right (by omega)]; omega
  have hCM_val : divC S.core M = 8 * (j : Int) + 6 + chainC S.core z1.val + chainC S.core z2.val := by
    unfold divC; rw [evalChar_of_listCount _ _ _ hLM]; simp only [listSumBy, Int.add_zero]
    rw [chX_val, chY_val, chainC_x, chainC_y]; omega
  have hcz_ge : ∀ z : Fin n, S.core.base ≤ z.val → 2 ≤ chainC S.core z.val ∧ chainC S.core z.val ≤ 4 * (k' + 1 : Int) := by
    intro z hz
    have hcb := chainC_bounds S.core hn z
    have hcast : ((k' + 1 : Nat) : Int) = (k' : Int) + 1 := by omega
    refine ⟨?_, by omega⟩
    unfold chainC; rw [ite_eq_right (by omega)]; dsimp only
    split <;> (try split) <;> omega
  have hb1 := hcz_ge z1 hz1ge
  have hb2 := hcz_ge z2 hz2ge
  have hCM_lo : 10 ≤ divC S.core M := by omega
  have hCM_hi : divC S.core M ≤ 16 * (k' + 1 : Int) - 2 := by omega
  -- Inspect member Ev through v*
  let vs : Fin n := ⟨S.vstar.val, by have := S.vstar.isLt; omega⟩
  obtain ⟨Ev, hEqv, hEffv, hAtv⟩ := hPos vs
  have hDegv : divDeg Ev = 4 := by rw [hEqv.divDeg_eq, hDeg]
  obtain ⟨w1, w2, w3, hLv⟩ := effective_deg4_at hEffv hDegv hAtv
  have hJEv : ∀ l, l < k' + 1 → (4 : Int) ∣ evalChar (charJ S.core l) Ev := fun l hl => by
    have hJeq := harmonic_char_invariant G (charJ S.core l) 4 (charJ_harmonic S.core k' n hn l hl) hEqv
    have := Int.dvd_sub (hJ0 l hl) hJeq
    rwa [show evalChar (charJ S.core l) D - (evalChar (charJ S.core l) D - evalChar (charJ S.core l) Ev) =
      evalChar (charJ S.core l) Ev by omega] at this
  have hKEv : ∀ i, i < k' → (8 : Int) ∣ evalChar (charK S.core i) Ev := fun i hi => by
    have hKeq := harmonic_char_invariant G (charK S.core i) 8 (charK_harmonic S.core k' n hn i (by omega)) hEqv
    have := Int.dvd_sub (hK0 i hi) hKeq
    rwa [show evalChar (charK S.core i) D - (evalChar (charK S.core i) D - evalChar (charK S.core i) Ev) =
      evalChar (charK S.core i) Ev by omega] at this
  -- Compare Ev and M via spec_comparison
  obtain ⟨m, hmlo, hmhi, hmul, hmod⟩ :=
    S.spec_comparison k' n hn (hEqv.symm.trans hEqM) hEffv (by omega) hEffM (by omega)
  rw [hHvM, Int.sub_zero] at hmul hmod
  -- Classify Ev = [vs, w1, w2, w3]: either some pair is interior {x_l, y_l} or in same Y_i (leaving 1 chip w in T0),
  -- OR all three w1, w2, w3 are in T0!
  have hCM_eq : divC S.core M = 8 * (k' + 1 : Int) + 6 := by
    have hKillOther : ∀ (w : Fin n), inT0 S.core k' w → S.divHv Ev = S.Hv S.vstar + S.specHvExt w → False := by
      intro w hwT hHvEq
      obtain ⟨htlt, hthv, _⟩ := toT0Tag_spec S k' n hwT
      let t0 := if toT0Tag S k' w < S.core.base then toT0Tag S k' w else S.core.base
      have ht0lt : t0 < S.core.base + 1 := by dsimp [t0]; split <;> omega
      have ht0hv : tagHv S t0 = S.specHvExt w := by
        rw [hthv]; dsimp [t0]; unfold tagHv
        by_cases h : toT0Tag S k' w < S.core.base
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, dite_eq_right (by omega), dite_eq_right h]
      have hbad := C.hStep4b_other t0 ht0lt m hmlo hmhi
      apply hbad
      rw [ht0hv, ← hHvEq]
      have hsub : (S.divHv Ev - S.c0 * m) % S.s = 0 := by
        have := Int.sub_emod (S.divHv Ev) (S.c0 * m) S.s
        rw [hmod, Int.sub_self, Int.zero_emod] at this; exact this
      exact hsub
    -- Check if any w_r is interior or in some Y_i
    have hHvVs : S.specHvExt vs = S.Hv S.vstar := by
      simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal, vs, dite_eq_left S.vstar.isLt]
    have hAllT0 : inT0 S.core k' w1 ∧ inT0 S.core k' w2 ∧ inT0 S.core k' w3 := by
      -- Helper: if some chip a in [a, b, c] is interior to l, another is interior to l (and third is non-interior ⇒ in T0!)
      have hNoInt3 : ∀ a b c : Fin n,
          (∀ v, Ev v = listCountInt v [vs, a, b, c]) →
          ∀ l, l < k' + 1 → ¬ isInteriorOf S.core l a := by
        intro a b c hLabc l hl haInt
        have hJl := hJEv l hl
        rw [evalChar_of_listCount _ _ _ hLabc] at hJl; simp only [listSumBy, Int.add_zero] at hJl
        have hjv : charJ S.core l vs = 0 := charJ_eq_zero_of_not_interior S.core l vs (by unfold isInteriorOf; dsimp [vs]; have := S.vstar.isLt; omega)
        -- One of b, c must be interior to l too; the remaining one w must be non-interior and in T0!
        have hOther : (isInteriorOf S.core l b ∧ ¬ isInteriorOf S.core l c) ∨ (isInteriorOf S.core l c ∧ ¬ isInteriorOf S.core l b) := by
          rcases haInt with hax | hay
          · have hja : charJ S.core l a = 1 := (charJ_eq_one_iff S.core l a).mpr hax
            rcases charJ_bounds S.core l b with hjb | hjb | hjb <;>
            rcases charJ_bounds S.core l c with hjc | hjc | hjc
            · obtain ⟨q, hq⟩ := hJl; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · left; refine ⟨Or.inr ((charJ_eq_neg_one_iff S.core l b).mp hjb), fun h => ?_⟩
              rcases h with x | y
              · have := (charJ_eq_one_iff S.core l c).mpr x; omega
              · have := (charJ_eq_neg_one_iff S.core l c).mpr y; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · right; refine ⟨Or.inr ((charJ_eq_neg_one_iff S.core l c).mp hjc), fun h => ?_⟩
              rcases h with x | y
              · have := (charJ_eq_one_iff S.core l b).mpr x; omega
              · have := (charJ_eq_neg_one_iff S.core l b).mpr y; omega
            · obtain ⟨q, hq⟩ := hJl; omega
          · have hja : charJ S.core l a = -1 := (charJ_eq_neg_one_iff S.core l a).mpr hay
            rcases charJ_bounds S.core l b with hjb | hjb | hjb <;>
            rcases charJ_bounds S.core l c with hjc | hjc | hjc
            · obtain ⟨q, hq⟩ := hJl; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · left; refine ⟨Or.inl ((charJ_eq_one_iff S.core l b).mp hjb), fun h => ?_⟩
              rcases h with x | y
              · have := (charJ_eq_one_iff S.core l c).mpr x; omega
              · have := (charJ_eq_neg_one_iff S.core l c).mpr y; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · right; refine ⟨Or.inl ((charJ_eq_one_iff S.core l c).mp hjc), fun h => ?_⟩
              rcases h with x | y
              · have := (charJ_eq_one_iff S.core l b).mpr x; omega
              · have := (charJ_eq_neg_one_iff S.core l b).mpr y; omega
            · obtain ⟨q, hq⟩ := hJl; omega
            · obtain ⟨q, hq⟩ := hJl; omega
        have hPairKill : ∀ x y w : Fin n, isInteriorOf S.core l x → isInteriorOf S.core l y →
            (∀ v, Ev v = listCountInt v [vs, x, y, w]) → False := by
          intro x y w hx hy hLxy
          have hwT : inT0 S.core k' w := by
            rcases vertex_trichotomy S.core k' n hn w with ⟨l', hl', hwI⟩ | ⟨i, hi, hwY⟩ | hT
            · exfalso
              by_cases hll : l' = l
              · subst hll
                have hJl' := hJEv l' hl'; rw [evalChar_of_listCount _ _ _ hLxy] at hJl'; simp only [listSumBy, Int.add_zero] at hJl'
                rcases hx with p | p <;> rcases hy with q | q <;> rcases hwI with r | r <;>
                  (try rw [(charJ_eq_one_iff S.core l' x).mpr p] at hJl') <;> (try rw [(charJ_eq_neg_one_iff S.core l' x).mpr p] at hJl') <;>
                  (try rw [(charJ_eq_one_iff S.core l' y).mpr q] at hJl') <;> (try rw [(charJ_eq_neg_one_iff S.core l' y).mpr q] at hJl') <;>
                  (try rw [(charJ_eq_one_iff S.core l' w).mpr r] at hJl') <;> (try rw [(charJ_eq_neg_one_iff S.core l' w).mpr r] at hJl') <;>
                  (rw [hjv] at hJl'; obtain ⟨t, ht⟩ := hJl'; omega)
              · have hJl' := hJEv l' hl'; rw [evalChar_of_listCount _ _ _ hLxy] at hJl'; simp only [listSumBy, Int.add_zero] at hJl'
                rw [charJ_eq_zero_of_not_interior S.core l' vs (by unfold isInteriorOf; dsimp [vs]; have := S.vstar.isLt; omega),
                    charJ_eq_zero_of_not_interior S.core l' x (by rcases hx with p | p <;> unfold isInteriorOf <;> omega),
                    charJ_eq_zero_of_not_interior S.core l' y (by rcases hy with p | p <;> unfold isInteriorOf <;> omega)] at hJl'
                rcases hwI with r | r
                · rw [(charJ_eq_one_iff S.core l' w).mpr r] at hJl'; obtain ⟨t, ht⟩ := hJl'; omega
                · rw [(charJ_eq_neg_one_iff S.core l' w).mpr r] at hJl'; obtain ⟨t, ht⟩ := hJl'; omega
            · exfalso
              have hKi := hKEv i hi; rw [evalChar_of_listCount _ _ _ hLxy] at hKi; simp only [listSumBy, Int.add_zero] at hKi
              have hKv : charK S.core i vs = 0 := by
                rw [charK_of_nonInterior S.core i vs (fun _ h => by rcases h with p | p <;> dsimp [vs] at p <;> have := S.vstar.isLt <;> omega),
                    ite_eq_right (by unfold inConnY; dsimp [vs]; have := S.vstar.isLt; omega)]
              have hKw : charK S.core i w = 4 := by
                rw [charK_of_nonInterior S.core i w (fun _ h => by rcases hwY with p | p <;> rcases h with q | q <;> omega),
                    ite_eq_left hwY]
              have hKxy : charK S.core i x + charK S.core i y = 0 := by
                have hJl' := hJEv l hl; rw [evalChar_of_listCount _ _ _ hLxy] at hJl'; simp only [listSumBy, Int.add_zero] at hJl'
                have hjw : charJ S.core l w = 0 := charJ_eq_zero_of_not_interior S.core l w (by rcases hwY with p | p <;> unfold isInteriorOf <;> omega)
                rcases hx with p | p <;> rcases hy with q | q
                · rw [(charJ_eq_one_iff S.core l x).mpr p, (charJ_eq_one_iff S.core l y).mpr q, hjv, hjw] at hJl'; obtain ⟨t, ht⟩ := hJl'; omega
                · exact charK_pair_zero S.core i l x y p q
                · have := charK_pair_zero S.core i l y x q p; omega
                · rw [(charJ_eq_neg_one_iff S.core l x).mpr p, (charJ_eq_neg_one_iff S.core l y).mpr q, hjv, hjw] at hJl'; obtain ⟨t, ht⟩ := hJl'; omega
              obtain ⟨t, ht⟩ := hKi; omega
            · exact hT
          apply hKillOther w hwT
          unfold ChainCharSpec.divHv; rw [evalChar_of_listCount _ _ _ hLxy]; simp only [listSumBy, Int.add_zero]
          have hxh : S.specHvExt x = 0 := by simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]; rw [dite_eq_right (by rcases hx with p | p <;> omega)]
          have hyh : S.specHvExt y = 0 := by simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]; rw [dite_eq_right (by rcases hy with p | p <;> omega)]
          rw [hHvVs, hxh, hyh]; omega
        rcases hOther with ⟨hb, _⟩ | ⟨hc, _⟩
        · exact hPairKill a b c haInt hb hLabc
        · exact hPairKill a c b haInt hc (fun v => by rw [hLabc v]; simp only [listCountInt]; omega)
      have hni1 : ∀ l, ¬ isInteriorOf S.core l w1 := fun l h =>
        hNoInt3 w1 w2 w3 hLv l (by rcases h with p | p <;> omega) h
      have hni2 : ∀ l, ¬ isInteriorOf S.core l w2 := fun l h =>
        hNoInt3 w2 w1 w3 (fun v => by rw [hLv v]; simp only [listCountInt]; omega) l (by rcases h with p | p <;> omega) h
      have hni3 : ∀ l, ¬ isInteriorOf S.core l w3 := fun l h =>
        hNoInt3 w3 w1 w2 (fun v => by rw [hLv v]; simp only [listCountInt]; omega) l (by rcases h with p | p <;> omega) h
      have hNoY3 : ∀ a b c : Fin n,
          (∀ l, ¬ isInteriorOf S.core l a) → (∀ l, ¬ isInteriorOf S.core l b) → (∀ l, ¬ isInteriorOf S.core l c) →
          (∀ v, Ev v = listCountInt v [vs, a, b, c]) →
          ∀ i, i < k' → ¬ inConnY S.core i a := by
        intro a b c hna hnb hnc hLabc i hi haY
        have hKi := hKEv i hi
        rw [evalChar_of_listCount _ _ _ hLabc] at hKi; simp only [listSumBy, Int.add_zero] at hKi
        have hKv : charK S.core i vs = 0 := by
          rw [charK_of_nonInterior S.core i vs (fun _ h => by rcases h with p | p <;> dsimp [vs] at p <;> have := S.vstar.isLt <;> omega),
              ite_eq_right (by unfold inConnY; dsimp [vs]; have := S.vstar.isLt; omega)]
        rw [hKv, charK_of_nonInterior S.core i a hna, charK_of_nonInterior S.core i b hnb,
            charK_of_nonInterior S.core i c hnc, ite_eq_left haY] at hKi
        -- Exactly one of b, c is in Y_i, and the other w must be in T_0!
        have hPairY : ∀ x y w : Fin n, inConnY S.core i x → inConnY S.core i y → ¬ inConnY S.core i w →
            (∀ l, ¬ isInteriorOf S.core l w) → (∀ v, Ev v = listCountInt v [vs, x, y, w]) → False := by
          intro x y w hx hy hnw hnwI hLxy
          have hwT : inT0 S.core k' w := by
            rcases vertex_trichotomy S.core k' n hn w with ⟨l, _, hl⟩ | ⟨i', hi', hwi'⟩ | hT
            · exact absurd hl (hnwI l)
            · exfalso
              have hne : i' ≠ i := fun h => by subst h; exact hnw hwi'
              have hKi' := hKEv i' hi'; rw [evalChar_of_listCount _ _ _ hLxy] at hKi'; simp only [listSumBy, Int.add_zero] at hKi'
              have hKv' : charK S.core i' vs = 0 := by
                rw [charK_of_nonInterior S.core i' vs (fun _ h => by rcases h with p | p <;> dsimp [vs] at p <;> have := S.vstar.isLt <;> omega),
                    ite_eq_right (by unfold inConnY; dsimp [vs]; have := S.vstar.isLt; omega)]
              have hKx' : charK S.core i' x = 0 := by
                rw [charK_of_nonInterior S.core i' x (fun _ h => by rcases hx with p | p <;> rcases h with q | q <;> omega),
                    ite_eq_right (by unfold inConnY; rcases hx with p | p <;> omega)]
              have hKy' : charK S.core i' y = 0 := by
                rw [charK_of_nonInterior S.core i' y (fun _ h => by rcases hy with p | p <;> rcases h with q | q <;> omega),
                    ite_eq_right (by unfold inConnY; rcases hy with p | p <;> omega)]
              have hKw' : charK S.core i' w = 4 := by
                rw [charK_of_nonInterior S.core i' w hnwI, ite_eq_left hwi']
              obtain ⟨t, ht⟩ := hKi'; omega
            · exact hT
          apply hKillOther w hwT
          unfold ChainCharSpec.divHv; rw [evalChar_of_listCount _ _ _ hLxy]; simp only [listSumBy, Int.add_zero]
          have hxh : S.specHvExt x = 0 := by simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]; rw [dite_eq_right (by rcases hx with p | p <;> omega)]
          have hyh : S.specHvExt y = 0 := by simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]; rw [dite_eq_right (by rcases hy with p | p <;> omega)]
          rw [hHvVs, hxh, hyh]; omega
        by_cases hb : inConnY S.core i b <;> by_cases hc : inConnY S.core i c
        · simp only [hb, hc, ↓reduceIte] at hKi; obtain ⟨t, ht⟩ := hKi; omega
        · exact hPairY a b c haY hb hc hnc hLabc
        · exact hPairY a c b haY hc hb hnb (fun v => by rw [hLabc v]; simp only [listCountInt]; omega)
        · simp only [hb, hc, ↓reduceIte] at hKi; obtain ⟨t, ht⟩ := hKi; omega
      refine ⟨?_, ?_, ?_⟩
      · rcases vertex_trichotomy S.core k' n hn w1 with ⟨l, _, hl⟩ | ⟨i, hi, hiY⟩ | hT
        · exact absurd hl (hni1 l)
        · exact absurd hiY (hNoY3 w1 w2 w3 hni1 hni2 hni3 hLv i hi)
        · exact hT
      · rcases vertex_trichotomy S.core k' n hn w2 with ⟨l, _, hl⟩ | ⟨i, hi, hiY⟩ | hT
        · exact absurd hl (hni2 l)
        · exact absurd hiY (hNoY3 w2 w1 w3 hni2 hni1 hni3 (fun v => by rw [hLv v]; simp only [listCountInt]; omega) i hi)
        · exact hT
      · rcases vertex_trichotomy S.core k' n hn w3 with ⟨l, _, hl⟩ | ⟨i, hi, hiY⟩ | hT
        · exact absurd hl (hni3 l)
        · exact absurd hiY (hNoY3 w3 w1 w2 hni3 hni1 hni2 (fun v => by rw [hLv v]; simp only [listCountInt]; omega) i hi)
        · exact hT
    -- Sort the 3 tags t1, t2, t3 of w1, w2, w3 and apply hStep4b_T0!
    obtain ⟨ht1lt, ht1hv, ht1c⟩ := toT0Tag_spec S k' n hAllT0.1
    obtain ⟨ht2lt, ht2hv, ht2c⟩ := toT0Tag_spec S k' n hAllT0.2.1
    obtain ⟨ht3lt, ht3hv, ht3c⟩ := toT0Tag_spec S k' n hAllT0.2.2
    let a := toT0Tag S k' w1; let b := toT0Tag S k' w2; let c := toT0Tag S k' w3
    have hSort3 : ∃ t1 t2 t3 : Nat, t1 ≤ t2 ∧ t2 ≤ t3 ∧ t3 < S.core.base + 2 ∧
        tagHv S t1 + tagHv S t2 + tagHv S t3 = tagHv S a + tagHv S b + tagHv S c ∧
        tagCk S t1 + tagCk S t2 + tagCk S t3 = tagCk S a + tagCk S b + tagCk S c ∧
        tagCc S t1 + tagCc S t2 + tagCc S t3 = tagCc S a + tagCc S b + tagCc S c := by
      by_cases hab : a ≤ b
      · by_cases hbc : b ≤ c
        · exact ⟨a, b, c, hab, hbc, ht3lt, rfl, rfl, rfl⟩
        · by_cases hac : a ≤ c
          · exact ⟨a, c, b, hac, by omega, ht2lt, by omega, by omega, by omega⟩
          · exact ⟨c, a, b, by omega, hab, ht2lt, by omega, by omega, by omega⟩
      · by_cases hac : a ≤ c
        · exact ⟨b, a, c, by omega, hac, ht3lt, by omega, by omega, by omega⟩
        · by_cases hbc : b ≤ c
          · exact ⟨b, c, a, hbc, by omega, ht1lt, by omega, by omega, by omega⟩
          · exact ⟨c, b, a, by omega, by omega, ht1lt, by omega, by omega, by omega⟩
    obtain ⟨t1, t2, t3, h12, h23, h3lt, hHsum, hCksum, hCcsum⟩ := hSort3
    dsimp only [a, b, c] at hHsum hCksum hCcsum
    have hHvEv : S.divHv Ev = S.Hv S.vstar + tagHv S t1 + tagHv S t2 + tagHv S t3 := by
      unfold ChainCharSpec.divHv; rw [evalChar_of_listCount _ _ _ hLv]; simp only [listSumBy, Int.add_zero]
      rw [hHvVs, ht1hv, ht2hv, ht3hv]; omega
    have hCEv : divC S.core Ev = (tagCk S t1 + tagCk S t2 + tagCk S t3) * (k' + 1 : Int) +
        (tagCc S t1 + tagCc S t2 + tagCc S t3) := by
      unfold divC; rw [evalChar_of_listCount _ _ _ hLv]; simp only [listSumBy, Int.add_zero]
      rw [chainC_core S.core S.vstar.isLt, ht1c, ht2c, ht3c]
      rw [hCksum, hCcsum, Int.add_mul, Int.add_mul]; omega
    have hmod0 : (S.divHv Ev - S.c0 * m) % S.s = 0 := by
      have := Int.sub_emod (S.divHv Ev) (S.c0 * m) S.s
      rw [hmod, Int.sub_self, Int.zero_emod] at this; exact this
    have hDiffC := cancel_s_eq S.hs hmul hmod0
    have hCM_lin : divC S.core M = (tagCk S t1 + tagCk S t2 + tagCk S t3 - 4 * m) * (k' + 1 : Int) +
        (tagCc S t1 + tagCc S t2 + tagCc S t3 + (S.divHv Ev - S.c0 * m) / S.s) := by
      rw [Int.sub_mul]; omega
    rw [hHvEv] at hmod0 hCM_lin
    have hCases := C.hStep4b_T0 t1 t2 t3 h12 h23 h3lt m hmlo hmhi hmod0
    dsimp only at hCases
    rcases hCases with ⟨hkc, hcc⟩ | ⟨hkc, hbound⟩ | ⟨hkc, hbound⟩
    · rw [hkc, hcc] at hCM_lin; exact hCM_lin
    · exfalso
      have hle : (tagCk S t1 + tagCk S t2 + tagCk S t3 - 4 * m) * ((k' : Int) + 1) ≤
          (tagCk S t1 + tagCk S t2 + tagCk S t3 - 4 * m) * 4 := by
        have := Int.mul_le_mul_of_nonneg_left (by omega : (4 : Int) ≤ (k' : Int) + 1)
          (by omega : 0 ≤ -(tagCk S t1 + tagCk S t2 + tagCk S t3 - 4 * m))
        rw [Int.neg_mul, Int.neg_mul] at this; omega
      omega
    · exfalso
      have hge : (tagCk S t1 + tagCk S t2 + tagCk S t3 - 4 * m - 16) * 4 ≤
          (tagCk S t1 + tagCk S t2 + tagCk S t3 - 4 * m - 16) * ((k' : Int) + 1) :=
        Int.mul_le_mul_of_nonneg_left (by omega : (4 : Int) ≤ (k' : Int) + 1) (by omega)
      rw [Int.sub_mul _ 16 4, Int.sub_mul _ 16 ((k' : Int) + 1)] at hge
      omega
  -- Step 4(c): M = [x_j, y_j, z1, z2] with z1, z2 ≥ base, J = K = 0, and C(M) = 8*(k'+1) + 6 ⇒ M = foldDX j!
  have hZsum : chainC S.core z1.val + chainC S.core z2.val = 8 * ((k' + 1 : Int) - (j : Int)) := by omega
  -- Prove z1 = z2 = chB (k' + 1 - j) by case split on z1!
  have hJM : ∀ l, l < k' + 1 → (4 : Int) ∣ evalChar (charJ S.core l) M := fun l hl => by
    have hJeq := harmonic_char_invariant G (charJ S.core l) 4 (charJ_harmonic S.core k' n hn l hl) hEqM
    have := Int.dvd_sub (hJ0 l hl) hJeq
    rwa [show evalChar (charJ S.core l) D - (evalChar (charJ S.core l) D - evalChar (charJ S.core l) M) =
      evalChar (charJ S.core l) M by omega] at this
  have hKM : ∀ i, i < k' → (8 : Int) ∣ evalChar (charK S.core i) M := fun i hi => by
    have hKeq := harmonic_char_invariant G (charK S.core i) 8 (charK_harmonic S.core k' n hn i (by omega)) hEqM
    have := Int.dvd_sub (hK0 i hi) hKeq
    rwa [show evalChar (charK S.core i) D - (evalChar (charK S.core i) D - evalChar (charK S.core i) M) =
      evalChar (charK S.core i) M by omega] at this
  have hMeqFold : M = foldDX S.core k' n hn j hj := by
    have hZz : z1 = chB S.core k' n hn (k' + 1 - j) (by omega) ∧ z2 = chB S.core k' n hn (k' + 1 - j) (by omega) := by
      rcases vertex_trichotomy S.core k' n hn z1 with ⟨l, hl, h1Int⟩ | ⟨i, hi, h1Y⟩ | h1T0
      · -- z1 interior to l ⇒ z2 also interior to l ⇒ C(z1) + C(z2) = 8*l + 6, impossible mod 8!
        exfalso
        have hJl := hJM l hl; rw [evalChar_of_listCount _ _ _ hLM] at hJl; simp only [listSumBy, Int.add_zero] at hJl
        have hxy : charJ S.core l (chX S.core k' n hn j hj) + charJ S.core l (chY S.core k' n hn j hj) = 0 := by
          by_cases hlj : l = j
          · subst hlj
            rw [(charJ_eq_one_iff S.core l _).mpr (chX_val _ _ _ _ _ _),
                (charJ_eq_neg_one_iff S.core l _).mpr (chY_val _ _ _ _ _ _)]; omega
          · rw [charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chX_val]; omega),
                charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chY_val]; omega)]; omega
        have h2Int : isInteriorOf S.core l z2 := by
          rcases h1Int with hx | hy
          · have h1 := (charJ_eq_one_iff S.core l z1).mpr hx
            rcases charJ_bounds S.core l z2 with h2 | h2 | h2
            · obtain ⟨q, hq⟩ := hJl; omega
            · exact Or.inr ((charJ_eq_neg_one_iff S.core l z2).mp h2)
            · obtain ⟨q, hq⟩ := hJl; omega
          · have h1 := (charJ_eq_neg_one_iff S.core l z1).mpr hy
            rcases charJ_bounds S.core l z2 with h2 | h2 | h2
            · exact Or.inl ((charJ_eq_one_iff S.core l z2).mp h2)
            · obtain ⟨q, hq⟩ := hJl; omega
            · obtain ⟨q, hq⟩ := hJl; omega
        have hc1 : chainC S.core z1.val = 4 * (l : Int) + 3 := by
          rcases h1Int with p | p <;> (rw [p]; first | exact chainC_x S.core l | exact chainC_y S.core l)
        have hc2 : chainC S.core z2.val = 4 * (l : Int) + 3 := by
          rcases h2Int with p | p <;> (rw [p]; first | exact chainC_x S.core l | exact chainC_y S.core l)
        omega
      · -- z1 ∈ Y_i ⇒ z2 ∈ Y_i too (by K_i = 0); mod 8 forces z1 = z2 = b_i and i + 1 = k' + 1 - j!
        have hni1 : ∀ l, ¬ isInteriorOf S.core l z1 := fun l h => by rcases h1Y with p | p <;> rcases h with q | q <;> omega
        have hni2 : ∀ l, ¬ isInteriorOf S.core l z2 := fun l h => by
          have hl : l < k' + 1 := by rcases h with q | q <;> omega
          have hJl := hJM l hl; rw [evalChar_of_listCount _ _ _ hLM] at hJl; simp only [listSumBy, Int.add_zero] at hJl
          have hxy : charJ S.core l (chX S.core k' n hn j hj) + charJ S.core l (chY S.core k' n hn j hj) = 0 := by
            by_cases hlj : l = j
            · subst hlj
              rw [(charJ_eq_one_iff S.core l _).mpr (chX_val _ _ _ _ _ _),
                  (charJ_eq_neg_one_iff S.core l _).mpr (chY_val _ _ _ _ _ _)]; omega
            · rw [charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chX_val]; omega),
                  charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chY_val]; omega)]; omega
          rw [charJ_eq_zero_of_not_interior S.core l z1 (hni1 l)] at hJl
          rcases h with hx | hy
          · rw [(charJ_eq_one_iff S.core l z2).mpr hx] at hJl; obtain ⟨q, hq⟩ := hJl; omega
          · rw [(charJ_eq_neg_one_iff S.core l z2).mpr hy] at hJl; obtain ⟨q, hq⟩ := hJl; omega
        have h2Y : inConnY S.core i z2 := by
          have hKi := hKM i hi; rw [evalChar_of_listCount _ _ _ hLM] at hKi; simp only [listSumBy, Int.add_zero] at hKi
          have hp := charK_pair_zero S.core i j _ _ (chX_val S.core k' n hn j hj) (chY_val S.core k' n hn j hj)
          rw [charK_of_nonInterior S.core i z1 hni1, charK_of_nonInterior S.core i z2 hni2, ite_eq_left h1Y] at hKi
          apply Classical.byContradiction; intro h2n; rw [ite_eq_right h2n] at hKi; obtain ⟨q, hq⟩ := hKi; omega
        rcases h1Y with hb1 | ha1 <;> rcases h2Y with hb2 | ha2
        · rw [hb1, hb2, chainC_b] at hZsum
          have hiEq : i + 1 = k' + 1 - j := by omega
          constructor <;> (apply Fin.ext; rw [chB_val, ite_eq_right (by omega)]; omega)
        · rw [hb1, ha2, chainC_b, chainC_a] at hZsum; omega
        · rw [ha1, hb2, chainC_a, chainC_b] at hZsum; omega
        · rw [ha1, ha2, chainC_a] at hZsum; omega
      · -- z1 ∈ T_0 and z1 ≥ base ⇒ z1 ∈ {a_0, b_{k-1}}; same for z2 ⇒ forces z1 = z2 = b_{k-1} and j = 0!
        have hni1 : ∀ l, ¬ isInteriorOf S.core l z1 := fun l h => by rcases h1T0 with p | p | p <;> rcases h with q | q <;> omega
        have hni2 : ∀ l, ¬ isInteriorOf S.core l z2 := fun l h => by
          have hl : l < k' + 1 := by rcases h with q | q <;> omega
          have hJl := hJM l hl; rw [evalChar_of_listCount _ _ _ hLM] at hJl; simp only [listSumBy, Int.add_zero] at hJl
          have hxy : charJ S.core l (chX S.core k' n hn j hj) + charJ S.core l (chY S.core k' n hn j hj) = 0 := by
            by_cases hlj : l = j
            · subst hlj
              rw [(charJ_eq_one_iff S.core l _).mpr (chX_val _ _ _ _ _ _),
                  (charJ_eq_neg_one_iff S.core l _).mpr (chY_val _ _ _ _ _ _)]; omega
            · rw [charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chX_val]; omega),
                  charJ_eq_zero_of_not_interior S.core l _ (by unfold isInteriorOf; rw [chY_val]; omega)]; omega
          rw [charJ_eq_zero_of_not_interior S.core l z1 (hni1 l)] at hJl
          rcases h with hx | hy
          · rw [(charJ_eq_one_iff S.core l z2).mpr hx] at hJl; obtain ⟨q, hq⟩ := hJl; omega
          · rw [(charJ_eq_neg_one_iff S.core l z2).mpr hy] at hJl; obtain ⟨q, hq⟩ := hJl; omega
        have h2T0 : inT0 S.core k' z2 := by
          rcases vertex_trichotomy S.core k' n hn z2 with ⟨l, _, hl⟩ | ⟨i, hi, h2Y⟩ | hT
          · exact absurd hl (hni2 l)
          · exfalso
            have hKi := hKM i hi; rw [evalChar_of_listCount _ _ _ hLM] at hKi; simp only [listSumBy, Int.add_zero] at hKi
            have hp := charK_pair_zero S.core i j _ _ (chX_val S.core k' n hn j hj) (chY_val S.core k' n hn j hj)
            have h1n : ¬ inConnY S.core i z1 := fun h => by rcases h1T0 with p | p | p <;> rcases h with q | q <;> omega
            rw [charK_of_nonInterior S.core i z1 hni1, charK_of_nonInterior S.core i z2 hni2,
                ite_eq_right h1n, ite_eq_left h2Y] at hKi
            obtain ⟨q, hq⟩ := hKi; omega
          · exact hT
        have h1ab : z1.val = S.core.base ∨ z1.val = S.core.base + 4 * k' + 3 := by rcases h1T0 with hc | ha | hb <;> omega
        have h2ab : z2.val = S.core.base ∨ z2.val = S.core.base + 4 * k' + 3 := by rcases h2T0 with hc | ha | hb <;> omega
        rcases h1ab with ha1 | hb1 <;> rcases h2ab with ha2 | hb2
        · have c1 : chainC S.core z1.val = 2 := by rw [show z1.val = S.core.base + 4 * 0 by omega, chainC_a]; omega
          have c2 : chainC S.core z2.val = 2 := by rw [show z2.val = S.core.base + 4 * 0 by omega, chainC_a]; omega
          omega
        · have c1 : chainC S.core z1.val = 2 := by rw [show z1.val = S.core.base + 4 * 0 by omega, chainC_a]; omega
          rw [hb2, chainC_b] at hZsum; omega
        · have c2 : chainC S.core z2.val = 2 := by rw [show z2.val = S.core.base + 4 * 0 by omega, chainC_a]; omega
          rw [hb1, chainC_b] at hZsum; omega
        · rw [hb1, hb2, chainC_b] at hZsum
          have hj0 : j = 0 := by omega
          constructor <;> (apply Fin.ext; rw [chB_val, ite_eq_right (by omega)]; omega)
    funext v
    rw [hLM v, hZz.1, hZz.2]
    simp only [foldDX, chip, listCountInt]
    omega
  rw [hMeqFold] at hEqM
  have hFold := chain_fold_all_equiv S.core k' n hn
  exact hEqM.trans ((hFold.1 j hj).symm.trans (hFold.1 1 (by omega)))

/-! ### Section 5: Generic `mfgon ≥ 5` for ALL `k ≥ 4` (`3 ≤ k'`) -/

/-- A 2-vertex block `{u, v}` is either `{x_l, y_l}` (`l < k'+1`) or `{b_i, a_{i+1}}` (`i < k'`). -/
def isBlockPair (C : ChainCore) (k' : Nat) {n : Nat} (u v : Fin n) : Prop :=
  (∃ l, l < k' + 1 ∧ u.val = C.base + 4 * l + 1 ∧ v.val = C.base + 4 * l + 2) ∨
  (∃ i, i < k' ∧ u.val = C.base + 4 * i + 3 ∧ v.val = C.base + 4 * (i + 1))

theorem blockPair_props (S : ChainCharSpec) (k' n : Nat) {u v : Fin n}
    (hb : isBlockPair S.core k' u v) :
    S.specHvExt u = 0 ∧ S.specHvExt v = 0 ∧
    6 ≤ chainC S.core u.val + chainC S.core v.val ∧
    chainC S.core u.val + chainC S.core v.val ≤ 8 * (k' + 1 : Int) - 2 ∧
    (chainC S.core u.val + chainC S.core v.val) % 4 = 2 ∧
    (8 * S.specN k') ∣ (S.specG1 k' n u + S.specG1 k' n v - 4 * S.s * (chainC S.core u.val + chainC S.core v.val)) := by
  have hp := S.core.hp
  rcases hb with ⟨l, hl, hu, hv⟩ | ⟨i, hi, hu, hv⟩
  · have hcu : chainC S.core u.val = 4 * (l : Int) + 3 := by rw [hu]; exact chainC_x S.core l
    have hcv : chainC S.core v.val = 4 * (l : Int) + 3 := by rw [hv]; exact chainC_y S.core l
    have hhu : S.specHvExt u = 0 := by simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]; rw [dite_eq_right (by omega)]
    have hhv : S.specHvExt v = 0 := by simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]; rw [dite_eq_right (by omega)]
    refine ⟨hhu, hhv, by omega, by omega, by omega, ?_⟩
    unfold ChainCharSpec.specG1 ChainCharSpec.specG ChainCharSpec.specGVal
    dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), hcu, hcv, hu, hv]
    by_cases h0 : l = 0
    · subst h0
      simp only [Nat.mul_zero, Nat.add_zero, show ¬ (S.core.base + 1 = S.core.p) by omega,
        show ¬ (S.core.base + 1 = S.core.base) by omega,
        show ¬ (S.core.base + 2 = S.core.p) by omega,
        show ¬ (S.core.base + 2 = S.core.base) by omega,
        show ¬ (S.core.base + 2 = S.core.base + 1) by omega,
        ↓reduceIte, or_true, false_or]
      refine ⟨1, ?_⟩
      have hmul : 4 * (S.s * (4 * (0 : Int) + 3)) + 4 * (S.s * (4 * (0 : Int) + 3)) =
          4 * S.s * ((4 * (0 : Int) + 3) + (4 * (0 : Int) + 3)) := by
        rw [← Int.mul_add, ← Int.mul_add, Int.mul_assoc]
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      refine ⟨0, ?_⟩
      have hmul : 4 * (S.s * (4 * (l : Int) + 3)) + 4 * (S.s * (4 * (l : Int) + 3)) =
          4 * S.s * ((4 * (l : Int) + 3) + (4 * (l : Int) + 3)) := by
        rw [← Int.mul_add, ← Int.mul_add, Int.mul_assoc]
      omega
  · have hcu : chainC S.core u.val = 4 * (i : Int) + 4 := by rw [hu]; exact chainC_b S.core i
    have hcv : chainC S.core v.val = 4 * ((i + 1 : Nat) : Int) + 2 := by rw [hv]; exact chainC_a S.core (i + 1)
    have hhu : S.specHvExt u = 0 := by simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]; rw [dite_eq_right (by omega)]
    have hhv : S.specHvExt v = 0 := by simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]; rw [dite_eq_right (by omega)]
    refine ⟨hhu, hhv, by omega, by omega, by omega, ?_⟩
    unfold ChainCharSpec.specG1 ChainCharSpec.specG ChainCharSpec.specGVal
    dsimp only
    rw [dite_eq_right (by omega), dite_eq_right (by omega), hcu, hcv, hu, hv]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    refine ⟨0, ?_⟩
    have hmul : 4 * (S.s * (4 * (i : Int) + 4)) + 4 * (S.s * (4 * ((i + 1 : Nat) : Int) + 2)) =
        4 * S.s * ((4 * (i : Int) + 4) + (4 * ((i + 1 : Nat) : Int) + 2)) := by
      rw [← Int.mul_add, ← Int.mul_add, Int.mul_assoc]
    omega

/-- **Section 5 (`mfgon ≥ 5`):** For any `ChainCharSpec` with `ChainLowerCert` and `k ≥ 4` (`3 ≤ k'`),
no multiplicity-free divisor of degree `≤ 4` has positive rank. -/
theorem spec_mfgon_ge_5 {S : ChainCharSpec} (C : ChainLowerCert S)
    (k' n : Nat) (hk' : 3 ≤ k') (hn : n = S.core.base + 4 * (k' + 1)) :
    ∀ D : Fin n → Int, IsMultFree D → HasPosRank (chainGraph S.core (k' + 1) n) D → 5 ≤ divDeg D := by
  intro D hMF hPos
  have hge4 := spec_gon_ge_4 S k' n (by omega) hn D hMF.isEffective hPos
  apply Classical.byContradiction; intro hlt
  have hDeg : divDeg D = 4 := by omega
  let G := chainGraph S.core (k' + 1) n
  let F1 := foldDX S.core k' n hn 1 (by omega)
  have hEqF : LinEquiv G D F1 := spec_step4_fold_unique C k' n hk' hn hDeg hPos
  have hJ0 := spec_step1_J_zero S k' n hk' hn hDeg hPos
  have hK0 := spec_step3_K_zero S k' n hk' hn hDeg hPos
  obtain ⟨u1, u2, u3, u4, h12, h13, h14, h23, h24, h34, hLD⟩ := multFree_deg4_chips hMF hDeg
  -- Compute F1 = [x_1, y_1, b_{k-2}, b_{k-2}] invariants
  have hLF1 : ∀ v, F1 v = listCountInt v [chX S.core k' n hn 1 (by omega), chY S.core k' n hn 1 (by omega),
      chB S.core k' n hn k' (by omega), chB S.core k' n hn k' (by omega)] := by
    intro v
    have hksub : k' + 1 - 1 = k' := by omega
    simp only [F1, foldDX, hksub, chip, listCountInt]; omega
  have hEffF1 : IsEffective F1 := foldDX_isEffective S.core k' n hn 1 (by omega)
  have hDegF1 : divDeg F1 = 4 := by rw [hEqF.divDeg_eq, hDeg]
  have hCF1 : divC S.core F1 = 8 * (k' + 1 : Int) + 6 := by
    unfold divC; rw [evalChar_of_listCount _ _ _ hLF1]; simp only [listSumBy, Int.add_zero]
    rw [chX_val, chY_val, chB_val, ite_eq_right (show k' ≠ 0 by omega),
        chainC_x S.core 1, chainC_y S.core 1, chainC_b S.core (k' - 1)]; omega
  have hHvF1 : S.divHv F1 = 0 := by
    unfold ChainCharSpec.divHv; rw [evalChar_of_listCount _ _ _ hLF1]; simp only [listSumBy, Int.add_zero]
    simp only [ChainCharSpec.specHvExt, ChainCharSpec.specHvVal]
    rw [dite_eq_right (by rw [chX_val]; omega), dite_eq_right (by rw [chY_val]; omega),
        dite_eq_right (by rw [chB_val, ite_eq_right (show k' ≠ 0 by omega)]; omega)]; omega
  have hG1F1 : evalChar (S.specG1 k' n) F1 = 4 * S.s * (8 * (k' + 1 : Int) + 6) := by
    rw [evalChar_of_listCount _ _ _ hLF1]; simp only [listSumBy, Int.add_zero]
    have hp := S.core.hp
    unfold ChainCharSpec.specG1 ChainCharSpec.specG ChainCharSpec.specGVal
    dsimp only
    rw [chX_val, chY_val, chB_val, ite_eq_right (show k' ≠ 0 by omega)]
    rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        chainC_x S.core 1, chainC_y S.core 1, chainC_b S.core (k' - 1)]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    have hmul : ∀ a : Int, 4 * (S.s * a) = 4 * S.s * a := fun a => (Int.mul_assoc 4 S.s a).symm
    simp only [Int.mul_zero, Int.add_zero]
    rw [hmul, hmul, ← Int.mul_add, ← Int.mul_add, ← Int.mul_add]
    congr 1; omega
  -- Comparison with F1:
  obtain ⟨m, hmlo, hmhi, hmul, hmod⟩ :=
    S.spec_comparison k' n hn hEqF hMF.isEffective (by omega) hEffF1 (by omega)
  rw [hCF1] at hmul
  rw [hHvF1, Int.sub_zero] at hmul hmod
  -- Helper: decompose 4 distinct vertices with J = 0, K = 0 into nb ∈ {2, 1, 0} blocks + remaining distinct T_0 vertices
  have hDecomp :
      (∃ a b c d : Fin n, isBlockPair S.core k' a b ∧ isBlockPair S.core k' c d ∧
        ∀ v, D v = listCountInt v [a, b, c, d]) ∨
      (∃ a b w1 w2 : Fin n, isBlockPair S.core k' a b ∧ inT0 S.core k' w1 ∧ inT0 S.core k' w2 ∧ w1 ≠ w2 ∧
        ∀ v, D v = listCountInt v [a, b, w1, w2]) ∨
      (inT0 S.core k' u1 ∧ inT0 S.core k' u2 ∧ inT0 S.core k' u3 ∧ inT0 S.core k' u4) := by
    -- Extract a block whenever ANY of the 4 chips is NOT in T_0!
    have hExtractOne : ∀ x1 x2 x3 x4 : Fin n,
        x1 ≠ x2 → x1 ≠ x3 → x1 ≠ x4 → x2 ≠ x3 → x2 ≠ x4 → x3 ≠ x4 →
        (∀ v, D v = listCountInt v [x1, x2, x3, x4]) →
        ¬ inT0 S.core k' x1 →
        ∃ a b y1 y2 : Fin n, isBlockPair S.core k' a b ∧ y1 ≠ y2 ∧
          ∀ v, D v = listCountInt v [a, b, y1, y2] := by
      intro x1 x2 x3 x4 hx12 hx13 hx14 hx23 hx24 hx34 hLx hx1not
      rcases vertex_trichotomy S.core k' n hn x1 with ⟨l, hl, hx1I⟩ | ⟨i, hi, hx1Y⟩ | hx1T
      · -- x1 interior to l; since 4 ∣ J_l(D) and all 4 are distinct, one of x2, x3, x4 is the opposite vertex of diamond l!
        have hJl := hJ0 l hl; rw [evalChar_of_listCount _ _ _ hLx] at hJl; simp only [listSumBy, Int.add_zero] at hJl
        rcases hx1I with hx1x | hx1y
        · have hj1 := (charJ_eq_one_iff S.core l x1).mpr hx1x
          have hne2 : charJ S.core l x2 ≠ 1 := fun h => hx12 (Fin.ext (by rw [hx1x, (charJ_eq_one_iff S.core l x2).mp h]))
          have hne3 : charJ S.core l x3 ≠ 1 := fun h => hx13 (Fin.ext (by rw [hx1x, (charJ_eq_one_iff S.core l x3).mp h]))
          have hne4 : charJ S.core l x4 ≠ 1 := fun h => hx14 (Fin.ext (by rw [hx1x, (charJ_eq_one_iff S.core l x4).mp h]))
          rcases charJ_bounds S.core l x2 with h2 | h2 | h2
          · exact absurd h2 hne2
          · exact ⟨x1, x2, x3, x4, Or.inl ⟨l, hl, hx1x, (charJ_eq_neg_one_iff S.core l x2).mp h2⟩, hx34, hLx⟩
          · rcases charJ_bounds S.core l x3 with h3 | h3 | h3
            · exact absurd h3 hne3
            · exact ⟨x1, x3, x2, x4, Or.inl ⟨l, hl, hx1x, (charJ_eq_neg_one_iff S.core l x3).mp h3⟩, hx24,
                fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
            · rcases charJ_bounds S.core l x4 with h4 | h4 | h4
              · exact absurd h4 hne4
              · exact ⟨x1, x4, x2, x3, Or.inl ⟨l, hl, hx1x, (charJ_eq_neg_one_iff S.core l x4).mp h4⟩, hx23,
                  fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
              · rw [hj1, h2, h3, h4] at hJl; obtain ⟨q, hq⟩ := hJl; omega
        · have hj1 := (charJ_eq_neg_one_iff S.core l x1).mpr hx1y
          have hne2 : charJ S.core l x2 ≠ -1 := fun h => hx12 (Fin.ext (by rw [hx1y, (charJ_eq_neg_one_iff S.core l x2).mp h]))
          have hne3 : charJ S.core l x3 ≠ -1 := fun h => hx13 (Fin.ext (by rw [hx1y, (charJ_eq_neg_one_iff S.core l x3).mp h]))
          have hne4 : charJ S.core l x4 ≠ -1 := fun h => hx14 (Fin.ext (by rw [hx1y, (charJ_eq_neg_one_iff S.core l x4).mp h]))
          rcases charJ_bounds S.core l x2 with h2 | h2 | h2
          · exact ⟨x2, x1, x3, x4, Or.inl ⟨l, hl, (charJ_eq_one_iff S.core l x2).mp h2, hx1y⟩, hx34,
              fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
          · exact absurd h2 hne2
          · rcases charJ_bounds S.core l x3 with h3 | h3 | h3
            · exact ⟨x3, x1, x2, x4, Or.inl ⟨l, hl, (charJ_eq_one_iff S.core l x3).mp h3, hx1y⟩, hx24,
                fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
            · exact absurd h3 hne3
            · rcases charJ_bounds S.core l x4 with h4 | h4 | h4
              · exact ⟨x4, x1, x2, x3, Or.inl ⟨l, hl, (charJ_eq_one_iff S.core l x4).mp h4, hx1y⟩, hx23,
                  fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
              · exact absurd h4 hne4
              · rw [hj1, h2, h3, h4] at hJl; obtain ⟨q, hq⟩ := hJl; omega
      · -- x1 ∈ Y_i: if any of x2, x3, x4 is interior to some l, extract THAT interior pair; else all 4 are non-interior so K_i = 0 pairs x1 with another in Y_i!
        by_cases hInt2 : ∃ l, l < k' + 1 ∧ isInteriorOf S.core l x2
        · obtain ⟨l, hl, hx2I⟩ := hInt2
          have hJl := hJ0 l hl; rw [evalChar_of_listCount _ _ _ hLx] at hJl; simp only [listSumBy, Int.add_zero] at hJl
          have hj1 : charJ S.core l x1 = 0 := charJ_eq_zero_of_not_interior S.core l x1 (by rcases hx1Y with p | p <;> unfold isInteriorOf <;> omega)
          rcases hx2I with hx2x | hx2y
          · have hj2 := (charJ_eq_one_iff S.core l x2).mpr hx2x
            have hne3 : charJ S.core l x3 ≠ 1 := fun h => hx23 (Fin.ext (by rw [hx2x, (charJ_eq_one_iff S.core l x3).mp h]))
            have hne4 : charJ S.core l x4 ≠ 1 := fun h => hx24 (Fin.ext (by rw [hx2x, (charJ_eq_one_iff S.core l x4).mp h]))
            rcases charJ_bounds S.core l x3 with h3 | h3 | h3
            · exact absurd h3 hne3
            · exact ⟨x2, x3, x1, x4, Or.inl ⟨l, hl, hx2x, (charJ_eq_neg_one_iff S.core l x3).mp h3⟩, hx14,
                fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
            · rcases charJ_bounds S.core l x4 with h4 | h4 | h4
              · exact absurd h4 hne4
              · exact ⟨x2, x4, x1, x3, Or.inl ⟨l, hl, hx2x, (charJ_eq_neg_one_iff S.core l x4).mp h4⟩, hx13,
                  fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
              · rw [hj1, hj2, h3, h4] at hJl; obtain ⟨q, hq⟩ := hJl; omega
          · have hj2 := (charJ_eq_neg_one_iff S.core l x2).mpr hx2y
            have hne3 : charJ S.core l x3 ≠ -1 := fun h => hx23 (Fin.ext (by rw [hx2y, (charJ_eq_neg_one_iff S.core l x3).mp h]))
            have hne4 : charJ S.core l x4 ≠ -1 := fun h => hx24 (Fin.ext (by rw [hx2y, (charJ_eq_neg_one_iff S.core l x4).mp h]))
            rcases charJ_bounds S.core l x3 with h3 | h3 | h3
            · exact ⟨x3, x2, x1, x4, Or.inl ⟨l, hl, (charJ_eq_one_iff S.core l x3).mp h3, hx2y⟩, hx14,
                fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
            · exact absurd h3 hne3
            · rcases charJ_bounds S.core l x4 with h4 | h4 | h4
              · exact ⟨x4, x2, x1, x3, Or.inl ⟨l, hl, (charJ_eq_one_iff S.core l x4).mp h4, hx2y⟩, hx13,
                  fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
              · exact absurd h4 hne4
              · rw [hj1, hj2, h3, h4] at hJl; obtain ⟨q, hq⟩ := hJl; omega
        · by_cases hInt3 : ∃ l, l < k' + 1 ∧ isInteriorOf S.core l x3
          · obtain ⟨l, hl, hx3I⟩ := hInt3
            have hJl := hJ0 l hl; rw [evalChar_of_listCount _ _ _ hLx] at hJl; simp only [listSumBy, Int.add_zero] at hJl
            have hj1 : charJ S.core l x1 = 0 := charJ_eq_zero_of_not_interior S.core l x1 (by rcases hx1Y with p | p <;> unfold isInteriorOf <;> omega)
            have hj2 : charJ S.core l x2 = 0 := charJ_eq_zero_of_not_interior S.core l x2 (fun h => hInt2 ⟨l, hl, h⟩)
            rcases hx3I with hx3x | hx3y
            · have hj3 := (charJ_eq_one_iff S.core l x3).mpr hx3x
              rcases charJ_bounds S.core l x4 with h4 | h4 | h4
              · exact absurd (Fin.ext (by rw [hx3x, (charJ_eq_one_iff S.core l x4).mp h4])) hx34
              · exact ⟨x3, x4, x1, x2, Or.inl ⟨l, hl, hx3x, (charJ_eq_neg_one_iff S.core l x4).mp h4⟩, hx12,
                  fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
              · rw [hj1, hj2, hj3, h4] at hJl; obtain ⟨q, hq⟩ := hJl; omega
            · have hj3 := (charJ_eq_neg_one_iff S.core l x3).mpr hx3y
              rcases charJ_bounds S.core l x4 with h4 | h4 | h4
              · exact ⟨x4, x3, x1, x2, Or.inl ⟨l, hl, (charJ_eq_one_iff S.core l x4).mp h4, hx3y⟩, hx12,
                  fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
              · exact absurd (Fin.ext (by rw [hx3y, (charJ_eq_neg_one_iff S.core l x4).mp h4])) hx34
              · rw [hj1, hj2, hj3, h4] at hJl; obtain ⟨q, hq⟩ := hJl; omega
          · -- All 4 must be non-interior (if x4 were interior to l, J_l(D) = ±1, impossible!)
            have hni1 : ∀ l, ¬ isInteriorOf S.core l x1 := fun l h => by rcases hx1Y with p | p <;> rcases h with q | q <;> omega
            have hni2 : ∀ l, ¬ isInteriorOf S.core l x2 := fun l h => hInt2 ⟨l, by rcases h with q | q <;> omega, h⟩
            have hni3 : ∀ l, ¬ isInteriorOf S.core l x3 := fun l h => hInt3 ⟨l, by rcases h with q | q <;> omega, h⟩
            have hni4 : ∀ l, ¬ isInteriorOf S.core l x4 := fun l h => by
              have hl : l < k' + 1 := by rcases h with q | q <;> omega
              have hJl := hJ0 l hl; rw [evalChar_of_listCount _ _ _ hLx] at hJl; simp only [listSumBy, Int.add_zero] at hJl
              rw [charJ_eq_zero_of_not_interior S.core l x1 (hni1 l),
                  charJ_eq_zero_of_not_interior S.core l x2 (hni2 l),
                  charJ_eq_zero_of_not_interior S.core l x3 (hni3 l)] at hJl
              rcases h with hx | hy
              · rw [(charJ_eq_one_iff S.core l x4).mpr hx] at hJl; obtain ⟨q, hq⟩ := hJl; omega
              · rw [(charJ_eq_neg_one_iff S.core l x4).mpr hy] at hJl; obtain ⟨q, hq⟩ := hJl; omega
            have hKi := hK0 i hi; rw [evalChar_of_listCount _ _ _ hLx] at hKi; simp only [listSumBy, Int.add_zero] at hKi
            rw [charK_of_nonInterior S.core i x1 hni1, charK_of_nonInterior S.core i x2 hni2,
                charK_of_nonInterior S.core i x3 hni3, charK_of_nonInterior S.core i x4 hni4,
                ite_eq_left hx1Y] at hKi
            have hMkY : ∀ y : Fin n, x1 ≠ y → inConnY S.core i y → isBlockPair S.core k' x1 y ∨ isBlockPair S.core k' y x1 := by
              intro y hxy hyY
              rcases hx1Y with h1b | h1a <;> rcases hyY with h2b | h2a
              · exact absurd (Fin.ext (by omega)) hxy
              · exact Or.inl (Or.inr ⟨i, hi, h1b, h2a⟩)
              · exact Or.inr (Or.inr ⟨i, hi, h2b, h1a⟩)
              · exact absurd (Fin.ext (by omega)) hxy
            by_cases h2 : inConnY S.core i x2
            · rcases hMkY x2 hx12 h2 with hb | hb
              · exact ⟨x1, x2, x3, x4, hb, hx34, hLx⟩
              · exact ⟨x2, x1, x3, x4, hb, hx34, fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
            · by_cases h3 : inConnY S.core i x3
              · rcases hMkY x3 hx13 h3 with hb | hb
                · exact ⟨x1, x3, x2, x4, hb, hx24, fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
                · exact ⟨x3, x1, x2, x4, hb, hx24, fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
              · by_cases h4 : inConnY S.core i x4
                · rcases hMkY x4 hx14 h4 with hb | hb
                  · exact ⟨x1, x4, x2, x3, hb, hx23, fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
                  · exact ⟨x4, x1, x2, x3, hb, hx23, fun v => by rw [hLx v]; simp only [listCountInt]; omega⟩
                · simp only [h2, h3, h4, ↓reduceIte] at hKi; obtain ⟨q, hq⟩ := hKi; omega
      · exact absurd hx1T hx1not
    -- Now check whether the remaining pair [y1, y2] after extracting 1 block is ALSO a block or both in T_0!
    have hFinishPair : ∀ a b y1 y2 : Fin n, isBlockPair S.core k' a b → y1 ≠ y2 →
        (∀ v, D v = listCountInt v [a, b, y1, y2]) →
        (isBlockPair S.core k' y1 y2 ∨ isBlockPair S.core k' y2 y1) ∨ (inT0 S.core k' y1 ∧ inT0 S.core k' y2) := by
      intro a b y1 y2 hab hy12 hLab
      have hJab : ∀ l, charJ S.core l a + charJ S.core l b = 0 := fun l => by
        rcases hab with ⟨l0, _, ha, hb⟩ | ⟨i0, _, ha, hb⟩
        · by_cases hll : l = l0
          · subst hll; rw [(charJ_eq_one_iff S.core l a).mpr ha, (charJ_eq_neg_one_iff S.core l b).mpr hb]; omega
          · rw [charJ_eq_zero_of_not_interior S.core l a (by unfold isInteriorOf; omega),
                charJ_eq_zero_of_not_interior S.core l b (by unfold isInteriorOf; omega)]; omega
        · rw [charJ_eq_zero_of_not_interior S.core l a (by unfold isInteriorOf; omega),
              charJ_eq_zero_of_not_interior S.core l b (by unfold isInteriorOf; omega)]; omega
      have hKab : ∀ i, i < k' → (8 : Int) ∣ (charK S.core i a + charK S.core i b) := fun i _ => by
        rcases hab with ⟨l0, _, ha, hb⟩ | ⟨i0, _, ha, hb⟩
        · rw [charK_pair_zero S.core i l0 a b ha hb]; exact ⟨0, by omega⟩
        · rw [charK_of_nonInterior S.core i a (fun _ h => by rcases h with p | p <;> omega),
              charK_of_nonInterior S.core i b (fun _ h => by rcases h with p | p <;> omega)]
          by_cases hii : i = i0
          · subst hii
            have hYa : inConnY S.core i a := Or.inl ha
            have hYb : inConnY S.core i b := Or.inr hb
            rw [ite_eq_left hYa, ite_eq_left hYb]; exact ⟨1, by omega⟩
          · rw [ite_eq_right (by unfold inConnY; omega), ite_eq_right (by unfold inConnY; omega)]; exact ⟨0, by omega⟩
      rcases vertex_trichotomy S.core k' n hn y1 with ⟨l, hl, hy1I⟩ | ⟨i, hi, hy1Y⟩ | hy1T
      · have hJl := hJ0 l hl; rw [evalChar_of_listCount _ _ _ hLab] at hJl; simp only [listSumBy, Int.add_zero] at hJl
        have hja := hJab l
        rcases hy1I with hy1x | hy1y
        · have hj1 := (charJ_eq_one_iff S.core l y1).mpr hy1x
          rcases charJ_bounds S.core l y2 with hj2 | hj2 | hj2
          · exact absurd (Fin.ext (by rw [hy1x, (charJ_eq_one_iff S.core l y2).mp hj2])) hy12
          · exact Or.inl (Or.inl (Or.inl ⟨l, hl, hy1x, (charJ_eq_neg_one_iff S.core l y2).mp hj2⟩))
          · obtain ⟨q, hq⟩ := hJl; omega
        · have hj1 := (charJ_eq_neg_one_iff S.core l y1).mpr hy1y
          rcases charJ_bounds S.core l y2 with hj2 | hj2 | hj2
          · exact Or.inl (Or.inr (Or.inl ⟨l, hl, (charJ_eq_one_iff S.core l y2).mp hj2, hy1y⟩))
          · exact absurd (Fin.ext (by rw [hy1y, (charJ_eq_neg_one_iff S.core l y2).mp hj2])) hy12
          · obtain ⟨q, hq⟩ := hJl; omega
      · have hni1 : ∀ l, ¬ isInteriorOf S.core l y1 := fun l h => by rcases hy1Y with p | p <;> rcases h with q | q <;> omega
        have hni2 : ∀ l, ¬ isInteriorOf S.core l y2 := fun l h => by
          have hl : l < k' + 1 := by rcases h with q | q <;> omega
          have hJl := hJ0 l hl; rw [evalChar_of_listCount _ _ _ hLab] at hJl; simp only [listSumBy, Int.add_zero] at hJl
          have hja := hJab l; rw [charJ_eq_zero_of_not_interior S.core l y1 (hni1 l)] at hJl
          rcases h with hx | hy
          · rw [(charJ_eq_one_iff S.core l y2).mpr hx] at hJl; obtain ⟨q, hq⟩ := hJl; omega
          · rw [(charJ_eq_neg_one_iff S.core l y2).mpr hy] at hJl; obtain ⟨q, hq⟩ := hJl; omega
        have hKi := hK0 i hi; rw [evalChar_of_listCount _ _ _ hLab] at hKi; simp only [listSumBy, Int.add_zero] at hKi
        obtain ⟨qab, hqab⟩ := hKab i hi
        rw [charK_of_nonInterior S.core i y1 hni1, charK_of_nonInterior S.core i y2 hni2, ite_eq_left hy1Y] at hKi
        have hy2Y : inConnY S.core i y2 := by
          apply Classical.byContradiction; intro hn2; rw [ite_eq_right hn2] at hKi; obtain ⟨q, hq⟩ := hKi; omega
        rcases hy1Y with h1b | h1a <;> rcases hy2Y with h2b | h2a
        · exact absurd (Fin.ext (by omega)) hy12
        · exact Or.inl (Or.inl (Or.inr ⟨i, hi, h1b, h2a⟩))
        · exact Or.inl (Or.inr (Or.inr ⟨i, hi, h2b, h1a⟩))
        · exact absurd (Fin.ext (by omega)) hy12
      · -- y1 ∈ T_0 ⇒ y2 must also be in T_0!
        have hni1 : ∀ l, ¬ isInteriorOf S.core l y1 := fun l h => by rcases hy1T with p | p | p <;> rcases h with q | q <;> omega
        have hni2 : ∀ l, ¬ isInteriorOf S.core l y2 := fun l h => by
          have hl : l < k' + 1 := by rcases h with q | q <;> omega
          have hJl := hJ0 l hl; rw [evalChar_of_listCount _ _ _ hLab] at hJl; simp only [listSumBy, Int.add_zero] at hJl
          have hja := hJab l; rw [charJ_eq_zero_of_not_interior S.core l y1 (hni1 l)] at hJl
          rcases h with hx | hy
          · rw [(charJ_eq_one_iff S.core l y2).mpr hx] at hJl; obtain ⟨q, hq⟩ := hJl; omega
          · rw [(charJ_eq_neg_one_iff S.core l y2).mpr hy] at hJl; obtain ⟨q, hq⟩ := hJl; omega
        right; refine ⟨hy1T, ?_⟩
        rcases vertex_trichotomy S.core k' n hn y2 with ⟨l, _, hl⟩ | ⟨i, hi, hy2Y⟩ | hT
        · exact absurd hl (hni2 l)
        · exfalso
          have hKi := hK0 i hi; rw [evalChar_of_listCount _ _ _ hLab] at hKi; simp only [listSumBy, Int.add_zero] at hKi
          obtain ⟨qab, hqab⟩ := hKab i hi
          have hn1 : ¬ inConnY S.core i y1 := fun h => by rcases hy1T with p | p | p <;> rcases h with q | q <;> omega
          rw [charK_of_nonInterior S.core i y1 hni1, charK_of_nonInterior S.core i y2 hni2,
              ite_eq_right hn1, ite_eq_left hy2Y] at hKi
          obtain ⟨q, hq⟩ := hKi; omega
        · exact hT
    have hFromOne : (∃ a b y1 y2 : Fin n, isBlockPair S.core k' a b ∧ y1 ≠ y2 ∧
        ∀ v, D v = listCountInt v [a, b, y1, y2]) →
        (∃ a b c d : Fin n, isBlockPair S.core k' a b ∧ isBlockPair S.core k' c d ∧
          ∀ v, D v = listCountInt v [a, b, c, d]) ∨
        (∃ a b w1 w2 : Fin n, isBlockPair S.core k' a b ∧ inT0 S.core k' w1 ∧ inT0 S.core k' w2 ∧ w1 ≠ w2 ∧
          ∀ v, D v = listCountInt v [a, b, w1, w2]) := by
      rintro ⟨a, b, y1, y2, hab, hy12, hLab⟩
      rcases hFinishPair a b y1 y2 hab hy12 hLab with (hcd | hdc) | ⟨hT1, hT2⟩
      · exact Or.inl ⟨a, b, y1, y2, hab, hcd, hLab⟩
      · exact Or.inl ⟨a, b, y2, y1, hab, hdc, fun v => by rw [hLab v]; simp only [listCountInt]; omega⟩
      · exact Or.inr ⟨a, b, y1, y2, hab, hT1, hT2, hy12, hLab⟩
    by_cases h1 : inT0 S.core k' u1
    · by_cases h2 : inT0 S.core k' u2
      · by_cases h3 : inT0 S.core k' u3
        · by_cases h4 : inT0 S.core k' u4
          · exact Or.inr (Or.inr ⟨h1, h2, h3, h4⟩)
          · rcases hFromOne (hExtractOne u4 u1 u2 u3 h14.symm h24.symm h34.symm h12 h13 h23
              (fun v => by rw [hLD v]; simp only [listCountInt]; omega) h4) with ha | hb
            · exact Or.inl ha
            · exact Or.inr (Or.inl hb)
        · rcases hFromOne (hExtractOne u3 u1 u2 u4 h13.symm h23.symm h34 h12 h14 h24
            (fun v => by rw [hLD v]; simp only [listCountInt]; omega) h3) with ha | hb
          · exact Or.inl ha
          · exact Or.inr (Or.inl hb)
      · rcases hFromOne (hExtractOne u2 u1 u3 u4 h12.symm h23 h24 h13 h14 h34
          (fun v => by rw [hLD v]; simp only [listCountInt]; omega) h2) with ha | hb
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
    · rcases hFromOne (hExtractOne u1 u2 u3 u4 h12 h13 h14 h23 h24 h34 hLD h1) with ha | hb
      · exact Or.inl ha
      · exact Or.inr (Or.inl hb)
  -- Now kill all 3 cases: nb = 2, nb = 1, nb = 0!
  rcases hDecomp with ⟨a, b, c, d, hab, hcd, hL2b⟩ | ⟨a, b, w1, w2, hab, hw1, hw2, hne12, hL1b⟩ | ⟨hu1, hu2, hu3, hu4⟩
  · -- Case nb = 2: divHv D = 0 ⇒ m = 0 ⇒ divC D = 8*k + 6 ≡ 2 (mod 4), contradicting C(ab) + C(cd) ≡ 0 (mod 4)!
    obtain ⟨hha, hhb, _, _, hmod1, _⟩ := blockPair_props S k' n hab
    obtain ⟨hhc, hhd, _, _, hmod2, _⟩ := blockPair_props S k' n hcd
    have hHv0 : S.divHv D = 0 := by
      unfold ChainCharSpec.divHv; rw [evalChar_of_listCount _ _ _ hL2b]; simp only [listSumBy, Int.add_zero]
      rw [hha, hhb, hhc, hhd]; omega
    rw [hHv0, Int.zero_emod] at hmod
    have hm0 : m = 0 := S.hm_inj m 0 hmlo hmhi (by omega) (by omega) (by rw [Int.mul_zero, Int.zero_emod]; exact hmod.symm)
    rw [hm0, Int.zero_mul, hHv0, Int.add_zero] at hmul
    have hCD : divC S.core D = 8 * (k' + 1 : Int) + 6 := by
      have hs := S.hs
      have h0 : divC S.core D - (8 * (k' + 1 : Int) + 6) = 0 :=
        Int.eq_of_mul_eq_mul_left (by omega : S.s ≠ 0) (by rw [hmul, Int.mul_zero])
      omega
    have hCDsum : divC S.core D = (chainC S.core a.val + chainC S.core b.val) +
        (chainC S.core c.val + chainC S.core d.val) := by
      unfold divC; rw [evalChar_of_listCount _ _ _ hL2b]; simp only [listSumBy, Int.add_zero]; omega
    omega
  · -- Case nb = 1: D = [a, b, w1, w2] with distinct w1, w2 ∈ T_0
    obtain ⟨hha, hhb, hBlo, hBhi, hBmod, hBG1⟩ := blockPair_props S k' n hab
    -- Order w1, w2 so tag(x1) < tag(x2)!
    have hTagNe := toT0Tag_inj S k' n hw1 hw2 hne12
    have hOrd : ∃ x1 x2 : Fin n, inT0 S.core k' x1 ∧ inT0 S.core k' x2 ∧
        toT0Tag S k' x1 < toT0Tag S k' x2 ∧ ∀ v, D v = listCountInt v [a, b, x1, x2] := by
      by_cases hlt : toT0Tag S k' w1 < toT0Tag S k' w2
      · exact ⟨w1, w2, hw1, hw2, hlt, hL1b⟩
      · exact ⟨w2, w1, hw2, hw1, by omega, fun v => by rw [hL1b v]; simp only [listCountInt]; omega⟩
    obtain ⟨x1, x2, hx1, hx2, htlt, hLx⟩ := hOrd
    let t1 := toT0Tag S k' x1; let t2 := toT0Tag S k' x2
    obtain ⟨ht1lt, ht1hv, ht1c⟩ := toT0Tag_spec S k' n hx1
    obtain ⟨ht2lt, ht2hv, ht2c⟩ := toT0Tag_spec S k' n hx2
    have hHvD : S.divHv D = tagHv S t1 + tagHv S t2 := by
      unfold ChainCharSpec.divHv; rw [evalChar_of_listCount _ _ _ hLx]; simp only [listSumBy, Int.add_zero]
      rw [hha, hhb, ht1hv, ht2hv]; dsimp only [t1, t2]; omega
    have hCD : divC S.core D = (chainC S.core a.val + chainC S.core b.val) +
        (tagCk S t1 + tagCk S t2) * (k' + 1 : Int) + (tagCc S t1 + tagCc S t2) := by
      unfold divC; rw [evalChar_of_listCount _ _ _ hLx]; simp only [listSumBy, Int.add_zero]
      rw [ht1c, ht2c, Int.add_mul]; dsimp only [t1, t2]; omega
    have hmod0 : (S.c0 * m - S.divHv D) % S.s = 0 := by
      have := Int.sub_emod (S.c0 * m) (S.divHv D) S.s
      rw [hmod, Int.sub_self, Int.zero_emod] at this; exact this
    have hmod0' : (S.divHv D - S.c0 * m) % S.s = 0 := by
      have := Int.sub_emod (S.divHv D) (S.c0 * m) S.s
      rw [hmod, Int.sub_self, Int.zero_emod] at this; exact this
    have hDiffC := cancel_s_eq S.hs hmul hmod0'
    have hqneg : -((S.divHv D - S.c0 * m) / S.s) = (S.c0 * m - S.divHv D) / S.s := by
      have hspos := S.hs
      have hd1 := Int.mul_ediv_add_emod (S.divHv D - S.c0 * m) S.s
      have hd2 := Int.mul_ediv_add_emod (S.c0 * m - S.divHv D) S.s
      rw [hmod0', Int.add_zero] at hd1; rw [hmod0, Int.add_zero] at hd2
      have hmul0 : S.s * (-((S.divHv D - S.c0 * m) / S.s)) = S.s * ((S.c0 * m - S.divHv D) / S.s) := by
        rw [Int.mul_neg]; omega
      exact Int.eq_of_mul_eq_mul_left (by omega) hmul0
    let CB := chainC S.core a.val + chainC S.core b.val
    let kc := 8 + 4 * m - (tagCk S t1 + tagCk S t2)
    let cc := 6 - (tagCc S t1 + tagCc S t2) + (S.c0 * m - (tagHv S t1 + tagHv S t2)) / S.s
    have hCB_eq : CB = kc * (k' + 1 : Int) + cc := by
      dsimp only [CB, kc, cc]
      rw [Int.sub_mul, Int.add_mul, ← hHvD, ← hqneg]
      omega
    rw [hHvD] at hmod0
    have hCases := C.hPartC_nb1 t1 t2 htlt ht2lt m hmlo hmhi hmod0
    dsimp only at hCases
    -- Helper: G1 invariance gives 8*N ∣ (evalChar specG1 D - 4*s*(8*k + 6))
    have hG1inv : (8 * S.specN k') ∣ (evalChar (S.specG1 k' n) D - 4 * S.s * (8 * (k' + 1 : Int) + 6)) := by
      rw [← hG1F1]
      exact harmonic_char_invariant G (S.specG1 k' n) (8 * S.specN k') (S.specG1_harmonic k' n (by omega) hn) hEqF
    rcases hCases with ⟨hk4, hc4⟩ | ⟨hk0, hlo⟩ | ⟨hk8, hhi⟩ | ⟨hq1, ha2, hkc4, hcc2⟩ | ⟨hp1, hb2, hkc4, hcc6⟩
    · -- kc % 4 = 0 ∧ cc % 4 ≠ 2 contradicts CB % 4 = 2!
      have hCBm : CB % 4 = 2 := hBmod
      rw [hCB_eq] at hCBm
      obtain ⟨q, hq⟩ : (4 : Int) ∣ kc := Int.dvd_of_emod_eq_zero hk4
      rw [hq, Int.mul_assoc, Int.mul_add_emod_self_left] at hCBm
      exact hc4 hCBm
    · -- kc ≤ 0 ∧ 4*kc + cc < 6 contradicts 6 ≤ CB!
      have hle : kc * ((k' : Int) + 1) ≤ kc * 4 := by
        have := Int.mul_le_mul_of_nonneg_left (by omega : (4 : Int) ≤ (k' : Int) + 1) (by omega : 0 ≤ -kc)
        rw [Int.neg_mul, Int.neg_mul] at this; omega
      omega
    · -- 8 ≤ kc ∧ 4*kc + cc > 30 contradicts CB ≤ 8*(k'+1) - 2!
      have hge : (kc - 8) * 4 ≤ (kc - 8) * ((k' : Int) + 1) :=
        Int.mul_le_mul_of_nonneg_left (by omega : (4 : Int) ≤ (k' : Int) + 1) (by omega)
      rw [Int.sub_mul kc 8 4, Int.sub_mul kc 8 ((k' : Int) + 1)] at hge; omega
    · -- Universal parity survivor 1: x1 = q, x2 = a_0, CB = 4*(k'+1) + 2 ⇒ G1(D) - G1(F1) ≡ 4*N (mod 8*N)!
      have hx1q : x1.val = S.core.q := by
        have hqlt := S.core.hq; dsimp [t1, toT0Tag] at hq1
        rcases hx1 with hc | ha | hb
        · rw [ite_eq_left hc] at hq1; exact hq1
        · rw [ite_eq_right (by omega), ite_eq_left ha] at hq1; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hq1; omega
      have hx2a : x2.val = S.core.base := by
        dsimp [t2, toT0Tag] at ha2
        rcases hx2 with hc | ha | hb
        · rw [ite_eq_left hc] at ha2; omega
        · exact ha
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at ha2; omega
      have hCB4 : CB = 4 * (k' + 1 : Int) + 2 := by rw [hCB_eq]; dsimp only [kc, cc]; rw [hkc4, hcc2]
      have hG1q : S.specG1 k' n x1 = 4 * (S.specN k' + (2 * S.s - S.c0)) := by
        have hqlt := S.core.hq; have hpq := S.core.hpq
        unfold ChainCharSpec.specG1 ChainCharSpec.specG ChainCharSpec.specGVal; dsimp only
        rw [hx1q, dite_eq_left hqlt, ite_eq_right hpq.symm, S.hHv_q,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
      have hG1a : S.specG1 k' n x2 = 4 * (2 * S.s) + 4 * S.specN k' := by
        have hp := S.core.hp
        unfold ChainCharSpec.specG1 ChainCharSpec.specG ChainCharSpec.specGVal; dsimp only
        rw [hx2a, dite_eq_right (by omega), show S.core.base = S.core.base + 4 * 0 by omega, chainC_a,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inr (Or.inl rfl))]
        simp only [Int.natCast_zero, Int.mul_zero, Int.zero_add, Int.mul_comm S.s 2]; omega
      rw [evalChar_of_listCount _ _ _ hLx] at hG1inv; simp only [listSumBy, Int.add_zero] at hG1inv
      rw [hG1q, hG1a] at hG1inv
      have hsub := Int.dvd_sub hG1inv hBG1
      have h16k : 4 * S.s * (8 * (k' + 1 : Int) + 6) - 4 * S.s * (4 * (k' + 1 : Int) + 2) - 16 * S.s =
          4 * S.specN k' - 4 * S.c0 := by
        unfold ChainCharSpec.specN
        rw [← Int.mul_sub, show (8 * ((k' : Int) + 1) + 6) - (4 * ((k' : Int) + 1) + 2) = 4 * ((k' : Int) + 1) + 4 by omega,
            Int.mul_add (4 * S.s) (4 * ((k' : Int) + 1)) 4, Int.mul_add 4 (4 * S.s * ((k' : Int) + 1)) S.c0]
        have h1 : 4 * S.s * (4 * ((k' : Int) + 1)) = 4 * (4 * S.s * ((k' : Int) + 1)) := by
          rw [Int.mul_left_comm (4 * S.s) 4 ((k' : Int) + 1)]
        have h2 : 4 * S.s * 4 = 16 * S.s := by rw [Int.mul_comm (4 * S.s) 4, ← Int.mul_assoc, show (4 : Int) * 4 = 16 from rfl]
        omega
      have h4Ndvd : (8 * S.specN k') ∣ (4 * S.specN k') := by
        have hrew : (S.specG1 k' n a + (S.specG1 k' n b + (4 * (S.specN k' + (2 * S.s - S.c0)) + (4 * (2 * S.s) + 4 * S.specN k'))) -
            4 * S.s * (8 * (k' + 1 : Int) + 6)) -
            (S.specG1 k' n a + S.specG1 k' n b - 4 * S.s * CB) = 4 * S.specN k' := by
          rw [hCB4]; omega
        rwa [hrew] at hsub
      obtain ⟨r, hr⟩ := h4Ndvd
      have hNpos := S.specN_pos k'
      have h2r : 4 = 8 * r := by
        have : S.specN k' * 4 = S.specN k' * (8 * r) := by
          rw [Int.mul_comm (S.specN k') 4, hr, Int.mul_left_comm, Int.mul_assoc]
        exact Int.eq_of_mul_eq_mul_left (by omega) this
      omega
    · -- Universal parity survivor 2: x1 = p, x2 = b_{k-1}, CB = 4*(k'+1) + 6 ⇒ G1(D) - G1(F1) ≡ 4*N (mod 8*N)!
      have hx1p : x1.val = S.core.p := by
        have hplt := S.core.hp; dsimp [t1, toT0Tag] at hp1
        rcases hx1 with hc | ha | hb
        · rw [ite_eq_left hc] at hp1; exact hp1
        · rw [ite_eq_right (by omega), ite_eq_left ha] at hp1; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hp1; omega
      have hx2b : x2.val = S.core.base + 4 * k' + 3 := by
        dsimp [t2, toT0Tag] at hb2
        rcases hx2 with hc | ha | hb
        · rw [ite_eq_left hc] at hb2; omega
        · rw [ite_eq_right (by omega), ite_eq_left ha] at hb2; omega
        · exact hb
      have hCB4 : CB = 4 * (k' + 1 : Int) + 6 := by rw [hCB_eq]; dsimp only [kc, cc]; rw [hkc4, hcc6]
      have hG1p : S.specG1 k' n x1 = 4 * S.specN k' := by
        have hplt := S.core.hp
        unfold ChainCharSpec.specG1 ChainCharSpec.specG ChainCharSpec.specGVal; dsimp only
        rw [hx1p, dite_eq_left hplt, ite_eq_left rfl,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (Or.inl rfl)]; omega
      have hG1b : S.specG1 k' n x2 = 4 * S.s * (4 * (k' + 1 : Int)) := by
        have hplt := S.core.hp
        unfold ChainCharSpec.specG1 ChainCharSpec.specG ChainCharSpec.specGVal; dsimp only
        rw [hx2b, dite_eq_right (by omega), chainC_b,
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        rw [← Int.mul_assoc]
        have : 4 * (k' : Int) + 4 = 4 * ((k' : Int) + 1) := by omega
        rw [this]; omega
      rw [evalChar_of_listCount _ _ _ hLx] at hG1inv; simp only [listSumBy, Int.add_zero] at hG1inv
      rw [hG1p, hG1b] at hG1inv
      have hsub := Int.dvd_sub hG1inv hBG1
      have h4Ndvd : (8 * S.specN k') ∣ (4 * S.specN k') := by
        have hadd : 4 * S.s * (4 * (k' + 1 : Int)) + 4 * S.s * (4 * (k' + 1 : Int) + 6) =
            4 * S.s * (8 * (k' + 1 : Int) + 6) := by
          rw [← Int.mul_add]; congr 1; omega
        have hrew : (S.specG1 k' n a + (S.specG1 k' n b + (4 * S.specN k' + 4 * S.s * (4 * (k' + 1 : Int)))) -
            4 * S.s * (8 * (k' + 1 : Int) + 6)) -
            (S.specG1 k' n a + S.specG1 k' n b - 4 * S.s * CB) = 4 * S.specN k' := by
          rw [hCB4]; omega
        rwa [hrew] at hsub
      obtain ⟨r, hr⟩ := h4Ndvd
      have hNpos := S.specN_pos k'
      have h2r : 4 = 8 * r := by
        have : S.specN k' * 4 = S.specN k' * (8 * r) := by
          rw [Int.mul_comm (S.specN k') 4, hr, Int.mul_left_comm, Int.mul_assoc]
        exact Int.eq_of_mul_eq_mul_left (by omega) this
      omega
  · -- Case nb = 0: all 4 distinct chips u1, u2, u3, u4 are in T_0!
    -- Sort the 4 distinct tags into strict order t1 < t2 < t3 < t4
    have hSort4 : ∃ (x1 x2 x3 x4 : Fin n),
        inT0 S.core k' x1 ∧ inT0 S.core k' x2 ∧ inT0 S.core k' x3 ∧ inT0 S.core k' x4 ∧
        toT0Tag S k' x1 < toT0Tag S k' x2 ∧ toT0Tag S k' x2 < toT0Tag S k' x3 ∧ toT0Tag S k' x3 < toT0Tag S k' x4 ∧
        ∀ v, D v = listCountInt v [x1, x2, x3, x4] := by
      -- Bubble-sort 4 distinct elements in 6 pairwise comparisons
      have hSwap2 : ∀ (p q r s : Fin n), inT0 S.core k' p → inT0 S.core k' q → p ≠ q →
          ∃ p' q', inT0 S.core k' p' ∧ inT0 S.core k' q' ∧ toT0Tag S k' p' < toT0Tag S k' q' ∧
            (∀ v, listCountInt v [p, q, r, s] = listCountInt v [p', q', r, s]) ∧
            (p' = p ∧ q' = q ∨ p' = q ∧ q' = p) := by
        intro p q r s hp hq hne
        have htne := toT0Tag_inj S k' n hp hq hne
        by_cases h : toT0Tag S k' p < toT0Tag S k' q
        · exact ⟨p, q, hp, hq, h, fun _ => rfl, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨q, p, hq, hp, by omega, fun v => by simp only [listCountInt]; omega, Or.inr ⟨rfl, rfl⟩⟩
      -- Simple direct insertion sort on 4 elements with pairwise distinct tags
      have hne12 := toT0Tag_inj S k' n hu1 hu2 h12
      have hne13 := toT0Tag_inj S k' n hu1 hu3 h13
      have hne14 := toT0Tag_inj S k' n hu1 hu4 h14
      have hne23 := toT0Tag_inj S k' n hu2 hu3 h23
      have hne24 := toT0Tag_inj S k' n hu2 hu4 h24
      have hne34 := toT0Tag_inj S k' n hu3 hu4 h34
      -- Step 1: sort (u1, u2) -> (a1, a2) and (u3, u4) -> (b1, b2)
      have hP1 : ∃ a1 a2, inT0 S.core k' a1 ∧ inT0 S.core k' a2 ∧ toT0Tag S k' a1 < toT0Tag S k' a2 ∧
          (∀ v, D v = listCountInt v [a1, a2, u3, u4]) ∧
          (a1 = u1 ∧ a2 = u2 ∨ a1 = u2 ∧ a2 = u1) := by
        by_cases h : toT0Tag S k' u1 < toT0Tag S k' u2
        · exact ⟨u1, u2, hu1, hu2, h, hLD, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨u2, u1, hu2, hu1, by omega, fun v => by rw [hLD v]; simp only [listCountInt]; omega, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨a1, a2, ha1, ha2, ha12, hLa, haEq⟩ := hP1
      have hP2 : ∃ b1 b2, inT0 S.core k' b1 ∧ inT0 S.core k' b2 ∧ toT0Tag S k' b1 < toT0Tag S k' b2 ∧
          (∀ v, D v = listCountInt v [a1, a2, b1, b2]) ∧
          (b1 = u3 ∧ b2 = u4 ∨ b1 = u4 ∧ b2 = u3) := by
        by_cases h : toT0Tag S k' u3 < toT0Tag S k' u4
        · exact ⟨u3, u4, hu3, hu4, h, hLa, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨u4, u3, hu4, hu3, by omega, fun v => by rw [hLa v]; simp only [listCountInt]; omega, Or.inr ⟨rfl, rfl⟩⟩
      obtain ⟨b1, b2, hb1, hb2, hb12, hLab, hbEq⟩ := hP2
      have hdisj : toT0Tag S k' a1 ≠ toT0Tag S k' b1 ∧ toT0Tag S k' a1 ≠ toT0Tag S k' b2 ∧
          toT0Tag S k' a2 ≠ toT0Tag S k' b1 ∧ toT0Tag S k' a2 ≠ toT0Tag S k' b2 := by
        rcases haEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hbEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          exact ⟨by assumption, by assumption, by assumption, by assumption⟩
      -- Merge two sorted pairs [a1 < a2] and [b1 < b2] (6 interleaved orderings)
      by_cases c1 : toT0Tag S k' a1 < toT0Tag S k' b1
      · by_cases c2 : toT0Tag S k' a2 < toT0Tag S k' b1
        · exact ⟨a1, a2, b1, b2, ha1, ha2, hb1, hb2, ha12, c2, hb12, hLab⟩
        · by_cases c3 : toT0Tag S k' a2 < toT0Tag S k' b2
          · exact ⟨a1, b1, a2, b2, ha1, hb1, ha2, hb2, c1, by omega, c3,
              fun v => by rw [hLab v]; simp only [listCountInt]; omega⟩
          · exact ⟨a1, b1, b2, a2, ha1, hb1, hb2, ha2, c1, hb12, by omega,
              fun v => by rw [hLab v]; simp only [listCountInt]; omega⟩
      · by_cases c2 : toT0Tag S k' b2 < toT0Tag S k' a1
        · exact ⟨b1, b2, a1, a2, hb1, hb2, ha1, ha2, hb12, c2, ha12,
            fun v => by rw [hLab v]; simp only [listCountInt]; omega⟩
        · by_cases c3 : toT0Tag S k' b2 < toT0Tag S k' a2
          · exact ⟨b1, a1, b2, a2, hb1, ha1, hb2, ha2, by omega, by omega, c3,
              fun v => by rw [hLab v]; simp only [listCountInt]; omega⟩
          · exact ⟨b1, a1, a2, b2, hb1, ha1, ha2, hb2, by omega, ha12, by omega,
              fun v => by rw [hLab v]; simp only [listCountInt]; omega⟩
    obtain ⟨x1, x2, x3, x4, hx1, hx2, hx3, hx4, hlt12, hlt23, hlt34, hLx⟩ := hSort4
    let t1 := toT0Tag S k' x1; let t2 := toT0Tag S k' x2
    let t3 := toT0Tag S k' x3; let t4 := toT0Tag S k' x4
    obtain ⟨ht1lt, ht1hv, ht1c⟩ := toT0Tag_spec S k' n hx1
    obtain ⟨ht2lt, ht2hv, ht2c⟩ := toT0Tag_spec S k' n hx2
    obtain ⟨ht3lt, ht3hv, ht3c⟩ := toT0Tag_spec S k' n hx3
    obtain ⟨ht4lt, ht4hv, ht4c⟩ := toT0Tag_spec S k' n hx4
    have hHvD : S.divHv D = tagHv S t1 + tagHv S t2 + tagHv S t3 + tagHv S t4 := by
      unfold ChainCharSpec.divHv; rw [evalChar_of_listCount _ _ _ hLx]; simp only [listSumBy, Int.add_zero]
      rw [ht1hv, ht2hv, ht3hv, ht4hv]; dsimp only [t1, t2, t3, t4]; omega
    have hCD : divC S.core D = (tagCk S t1 + tagCk S t2 + tagCk S t3 + tagCk S t4) * (k' + 1 : Int) +
        (tagCc S t1 + tagCc S t2 + tagCc S t3 + tagCc S t4) := by
      unfold divC; rw [evalChar_of_listCount _ _ _ hLx]; simp only [listSumBy, Int.add_zero]
      rw [ht1c, ht2c, ht3c, ht4c, Int.add_mul, Int.add_mul, Int.add_mul]; dsimp only [t1, t2, t3, t4]; omega
    have hmod0 : (S.c0 * m - S.divHv D) % S.s = 0 := by
      have := Int.sub_emod (S.c0 * m) (S.divHv D) S.s
      rw [hmod, Int.sub_self, Int.zero_emod] at this; exact this
    have hmod0' : (S.divHv D - S.c0 * m) % S.s = 0 := by
      have := Int.sub_emod (S.divHv D) (S.c0 * m) S.s
      rw [hmod, Int.sub_self, Int.zero_emod] at this; exact this
    have hDiffC := cancel_s_eq S.hs hmul hmod0'
    have hqneg : -((S.divHv D - S.c0 * m) / S.s) = (S.c0 * m - S.divHv D) / S.s := by
      have hspos := S.hs
      have hd1 := Int.mul_ediv_add_emod (S.divHv D - S.c0 * m) S.s
      have hd2 := Int.mul_ediv_add_emod (S.c0 * m - S.divHv D) S.s
      rw [hmod0', Int.add_zero] at hd1; rw [hmod0, Int.add_zero] at hd2
      have hmul0 : S.s * (-((S.divHv D - S.c0 * m) / S.s)) = S.s * ((S.c0 * m - S.divHv D) / S.s) := by
        rw [Int.mul_neg]; omega
      exact Int.eq_of_mul_eq_mul_left (by omega) hmul0
    let kc := 8 + 4 * m - (tagCk S t1 + tagCk S t2 + tagCk S t3 + tagCk S t4)
    let cc := 6 - (tagCc S t1 + tagCc S t2 + tagCc S t3 + tagCc S t4) + (S.c0 * m - (tagHv S t1 + tagHv S t2 + tagHv S t3 + tagHv S t4)) / S.s
    have hZero : kc * (k' + 1 : Int) + cc = 0 := by
      dsimp only [kc, cc]
      rw [Int.sub_mul, Int.add_mul, ← hHvD, ← hqneg]; omega
    rw [hHvD] at hmod0
    have hCases := C.hPartC_nb0 t1 t2 t3 t4 hlt12 hlt23 hlt34 ht4lt m hmlo hmhi hmod0
    dsimp only at hCases
    rcases hCases with ⟨hkpos, hpos⟩ | ⟨hkneg, hneg⟩ | ⟨hk0, hnz⟩ | ⟨hcore4, hMod3⟩
    · have hge : kc * 4 ≤ kc * ((k' : Int) + 1) :=
        Int.mul_le_mul_of_nonneg_left (by omega : (4 : Int) ≤ (k' : Int) + 1) (by omega)
      omega
    · have hle : kc * ((k' : Int) + 1) ≤ kc * 4 := by
        have := Int.mul_le_mul_of_nonneg_left (by omega : (4 : Int) ≤ (k' : Int) + 1) (by omega : 0 ≤ -kc)
        rw [Int.neg_mul, Int.neg_mul] at this; omega
      omega
    · dsimp only [kc, cc] at hZero; rw [hk0, Int.zero_mul, Int.zero_add] at hZero; exact hnz hZero
    · -- All 4 vertices are in the core (< base), so extraMod3(D) ≢ 0 (mod 3) while extraMod3(F1) = 0!
      have hExInv := harmonic_char_invariant G (fun v => C.extraMod3 v.val) 3 (C.hExtra_harm k' n hn) hEqF
      have hExF1 : evalChar (fun v => C.extraMod3 v.val) F1 = 0 := by
        rw [evalChar_of_listCount _ _ _ hLF1]; simp only [listSumBy, Int.add_zero]
        rw [C.hExtra_chain _ (by rw [chX_val]; omega), C.hExtra_chain _ (by rw [chY_val]; omega),
            C.hExtra_chain _ (by rw [chB_val, ite_eq_right (by omega)]; omega)]; omega
      have hValEq : ∀ (x : Fin n), inT0 S.core k' x → toT0Tag S k' x < S.core.base → x.val = toT0Tag S k' x := by
        intro x hx hlt; unfold toT0Tag at hlt ⊢
        rcases hx with hc | ha | hb
        · rw [ite_eq_left hc]
        · rw [ite_eq_right (by omega), ite_eq_left ha] at hlt; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hlt; omega
      have hExD : evalChar (fun v => C.extraMod3 v.val) D =
          C.extraMod3 t1 + C.extraMod3 t2 + C.extraMod3 t3 + C.extraMod3 t4 := by
        rw [evalChar_of_listCount _ _ _ hLx]; simp only [listSumBy, Int.add_zero]
        rw [hValEq x1 hx1 (by omega), hValEq x2 hx2 (by omega), hValEq x3 hx3 (by omega), hValEq x4 hx4 hcore4]
        dsimp only [t1, t2, t3, t4]; omega
      rw [hExD, hExF1, Int.sub_zero] at hExInv
      exact hMod3 (Int.emod_eq_zero_of_dvd hExInv)

/-! ### Fast Structural-Recursion Loop Helpers for Pure-Kernel `decide` -/

def allNatBelow (bound : Nat) (p : Nat → Bool) : Bool :=
  match bound with
  | 0 => true
  | b + 1 => p b && allNatBelow b p

theorem allNatBelow_iff {bound : Nat} {p : Nat → Bool} :
    allNatBelow bound p = true ↔ ∀ i, i < bound → p i = true := by
  induction bound with
  | zero => simp [allNatBelow]
  | succ b ih =>
    simp only [allNatBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hb, hlt⟩ i hi
      by_cases h : i = b
      · subst h; exact hb
      · exact hlt i (by omega)
    · intro h
      exact ⟨h b (by omega), fun i hi => h i (by omega)⟩

def allM (p : Int → Bool) : Bool :=
  p (-3) && p (-2) && p (-1) && p 0 && p 1 && p 2 && p 3

theorem allM_iff {p : Int → Bool} :
    allM p = true ↔ ∀ m : Int, -3 ≤ m → m ≤ 3 → p m = true := by
  unfold allM
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ m hlo hhi
    have hcases : m = -3 ∨ m = -2 ∨ m = -1 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  · intro h
    exact ⟨⟨⟨⟨⟨⟨h (-3) (by omega) (by omega), h (-2) (by omega) (by omega)⟩,
      h (-1) (by omega) (by omega)⟩, h 0 (by omega) (by omega)⟩,
      h 1 (by omega) (by omega)⟩, h 2 (by omega) (by omega)⟩, h 3 (by omega) (by omega)⟩

/-! ### Instantiation for `W_t` (`specW` and `certW`) -/

def HvW (u : Fin 8) : Int :=
  match u.val with
  | 0 => -418
  | 1 => -184
  | 2 => 0
  | 3 => -286
  | 4 => -146
  | 5 => -296
  | 6 => -144
  | _ => -110

/-- Circulation character specification for the infinite family `W_t` (`k = t + 1`). -/
def specW : ChainCharSpec where
  core := coreW
  vstar := ⟨4, by decide⟩
  s := 127
  c0 := 672
  hs := by decide
  hc0_lo := by decide
  hc0_hi := by decide
  hc0_ndvd := by decide
  Hv := HvW
  hHv_p := rfl
  hHv_q := rfl
  hHv_range := by
    intro ⟨u, hu⟩
    have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨ u = 7 := by dsimp [coreW] at hu; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (simp only [HvW]; omega)
  hm_inj := by
    intro m1 m2 h1lo h1hi h2lo h2hi heq
    have h1 : m1 = -3 ∨ m1 = -2 ∨ m1 = -1 ∨ m1 = 0 ∨ m1 = 1 ∨ m1 = 2 ∨ m1 = 3 := by omega
    have h2 : m2 = -3 ∨ m2 = -2 ∨ m2 = -1 ∨ m2 = 0 ∨ m2 = 1 ∨ m2 = 2 ∨ m2 = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  hpq_nonadj := ⟨rfl, rfl⟩
  hDegP := by
    intro k' n hn
    have hne : n = 12 + 4 * k' := by dsimp [coreW] at hn; omega
    subst hne
    rw [← graphW_eq_chainGraph k']
    exact graphW_isCubic k' ⟨2, by omega⟩
  hCoreLap := by
    intro k' n hn v hv
    have hne : n = 12 + 4 * k' := by dsimp [coreW] at hn; omega
    subst hne
    dsimp only
    rw [← graphW_eq_chainGraph k']
    let N : Int := 4 * 127 * (k' + 1 : Int) + 672
    let gFn : Fin (12 + 4 * k') → Int := fun u =>
      if h : u.val < coreW.base then
        if u.val = coreW.p then 0 else N + HvW ⟨u.val, h⟩
      else 127 * chainC coreW u.val
    change laplacian (graphW k') gFn v =
      if v.val = 2 then -2 * N
      else if (graphW k').adj v ⟨2, by omega⟩ = true then N
      else 0
    have hbase : coreW.base = 8 := rfl
    have hcore : ∀ (i : Nat) (hi : i < 8), gFn ⟨i, by omega⟩ = if i = 2 then 0 else N + HvW ⟨i, hi⟩ := by
      intro i hi
      dsimp only [gFn]
      rw [dite_eq_left (show i < coreW.base from hi)]
      rfl
    have ha0 : gFn ⟨8, by omega⟩ = 254 := by
      dsimp only [gFn]
      rw [dite_eq_right (show ¬ (8 < coreW.base) by rw [hbase]; omega)]
      have hca : chainC coreW 8 = 2 := by
        have := chainC_a coreW 0; rw [hbase] at this; simpa using this
      rw [hca]; omega
    have hbk : gFn ⟨8 + 4 * k' + 3, by omega⟩ = N - 672 := by
      dsimp only [gFn]
      rw [dite_eq_right (show ¬ (8 + 4 * k' + 3 < coreW.base) by rw [hbase]; omega)]
      have hcb : chainC coreW (8 + 4 * k' + 3) = 4 * (k' : Int) + 4 := by
        have := chainC_b coreW k'; rwa [hbase] at this
      rw [hcb]; dsimp only [N]; omega
    have hAdjP : ∀ u : Fin (12 + 4 * k'), u.val < 8 →
        ((graphW k').adj u ⟨2, by omega⟩ = true ↔ u.val = 6 ∨ u.val = 7) := by
      intro u hu
      rw [graphW_eq_chainGraph, chainGraph_adj_core coreW k' _ u ⟨2, by omega⟩ hu]
      simp [-Fin.val_eq_zero_iff, coreW, coreWRaw]; omega
    have hL := graphW_laplacian_core k' gFn v
    have hcases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨
                  v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨ v.val = 7 := by dsimp [coreW] at hv; omega
    rcases hcases with h | h | h | h | h | h | h | h
    · rw [hL.1 h, hcore 0 (by omega), hcore 3 (by omega), hcore 5 (by omega), hbk]
      have hna : ¬ ((graphW k').adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvW]; omega
    · rw [hL.2.1 h, hcore 1 (by omega), hcore 4 (by omega), hcore 5 (by omega), hcore 7 (by omega)]
      have hna : ¬ ((graphW k').adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvW]; omega
    · rw [hL.2.2.1 h, hcore 2 (by omega), hcore 6 (by omega), hcore 7 (by omega), ha0]
      rw [ite_eq_left h]; simp [HvW]; omega
    · rw [hL.2.2.2.1 h, hcore 3 (by omega), hcore 0 (by omega), hcore 5 (by omega), hcore 6 (by omega)]
      have hna : ¬ ((graphW k').adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvW]; omega
    · rw [hL.2.2.2.2.1 h, hcore 4 (by omega), hcore 1 (by omega), hcore 6 (by omega), hcore 7 (by omega)]
      have hna : ¬ ((graphW k').adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvW]; omega
    · rw [hL.2.2.2.2.2.1 h, hcore 5 (by omega), hcore 0 (by omega), hcore 1 (by omega), hcore 3 (by omega)]
      have hna : ¬ ((graphW k').adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvW]; omega
    · rw [hL.2.2.2.2.2.2.1 h, hcore 6 (by omega), hcore 2 (by omega), hcore 3 (by omega), hcore 4 (by omega)]
      have had : (graphW k').adj v ⟨2, by omega⟩ = true := (hAdjP v hv).mpr (Or.inl h)
      rw [ite_eq_right (by omega), ite_eq_left had]; simp [HvW]; omega
    · rw [hL.2.2.2.2.2.2.2 h, hcore 7 (by omega), hcore 1 (by omega), hcore 2 (by omega), hcore 4 (by omega)]
      have had : (graphW k').adj v ⟨2, by omega⟩ = true := (hAdjP v hv).mpr (Or.inr h)
      rw [ite_eq_right (by omega), ite_eq_left had]; simp [HvW]; omega

private theorem certW_4b_other :
    allNatBelow 9 (fun t => allM (fun m => decide ((specW.Hv specW.vstar + tagHv specW t - specW.c0 * m) % specW.s ≠ 0))) = true := by
  decide

private theorem certW_4b_T0 :
    allNatBelow 10 (fun t3 =>
      allNatBelow (t3 + 1) (fun t2 =>
        allNatBelow (t2 + 1) (fun t1 =>
          allM (fun m =>
            let He := specW.Hv specW.vstar + tagHv specW t1 + tagHv specW t2 + tagHv specW t3
            if (He - specW.c0 * m) % specW.s == 0 then
              let kc := tagCk specW t1 + tagCk specW t2 + tagCk specW t3 - 4 * m
              let cc := tagCc specW t1 + tagCc specW t2 + tagCc specW t3 + (He - specW.c0 * m) / specW.s
              decide ((kc = 8 ∧ cc = 6) ∨ (kc ≤ 0 ∧ 4 * kc + cc < 10) ∨ (16 ≤ kc ∧ 4 * kc + cc > 62))
            else true)))) = true := by
  decide

private theorem certW_nb1 :
    allNatBelow 10 (fun t2 =>
      allNatBelow t2 (fun t1 =>
        allM (fun m =>
          let He := tagHv specW t1 + tagHv specW t2
          if (specW.c0 * m - He) % specW.s == 0 then
            let kc := 8 + 4 * m - (tagCk specW t1 + tagCk specW t2)
            let cc := 6 - (tagCc specW t1 + tagCc specW t2) + (specW.c0 * m - He) / specW.s
            decide ((kc % 4 = 0 ∧ cc % 4 ≠ 2) ∨ (kc ≤ 0 ∧ 4 * kc + cc < 6) ∨ (8 ≤ kc ∧ 4 * kc + cc > 30) ∨
              (t1 = specW.core.q ∧ t2 = specW.core.base ∧ kc = 4 ∧ cc = 2) ∨
              (t1 = specW.core.p ∧ t2 = specW.core.base + 1 ∧ kc = 4 ∧ cc = 6))
          else true))) = true := by
  decide

private theorem certW_nb0 :
    allNatBelow 10 (fun t4 =>
      allNatBelow t4 (fun t3 =>
        allNatBelow t3 (fun t2 =>
          allNatBelow t2 (fun t1 =>
            allM (fun m =>
              let He := tagHv specW t1 + tagHv specW t2 + tagHv specW t3 + tagHv specW t4
              if (specW.c0 * m - He) % specW.s == 0 then
                let kc := 8 + 4 * m - (tagCk specW t1 + tagCk specW t2 + tagCk specW t3 + tagCk specW t4)
                let cc := 6 - (tagCc specW t1 + tagCc specW t2 + tagCc specW t3 + tagCc specW t4) + (specW.c0 * m - He) / specW.s
                decide ((0 < kc ∧ 0 < 4 * kc + cc) ∨ (kc < 0 ∧ 4 * kc + cc < 0) ∨ (kc = 0 ∧ cc ≠ 0))
              else true))))) = true := by
  decide

def certW : ChainLowerCert specW where
  hStep4b_other := by
    intro t ht m hlo hhi
    have h := (allM_iff.mp (allNatBelow_iff.mp certW_4b_other t ht)) m hlo hhi
    exact of_decide_eq_true h
  hStep4b_T0 := by
    dsimp only
    intro t1 t2 t3 h12 h23 h3lt m hlo hhi hmod
    have h := (allM_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certW_4b_T0 t3 h3lt) t2 (by omega)) t1 (by omega))) m hlo hhi
    dsimp only at h
    have hbeq : ((specW.Hv specW.vstar + tagHv specW t1 + tagHv specW t2 + tagHv specW t3 - specW.c0 * m) % specW.s == 0) = true :=
      beq_iff_eq.mpr hmod
    rw [hbeq] at h
    exact of_decide_eq_true h
  hPartC_nb1 := by
    dsimp only
    intro t1 t2 h12 h2lt m hlo hhi hmod
    have h := (allM_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certW_nb1 t2 h2lt) t1 h12)) m hlo hhi
    dsimp only at h
    have hbeq : ((specW.c0 * m - (tagHv specW t1 + tagHv specW t2)) % specW.s == 0) = true := beq_iff_eq.mpr hmod
    rw [hbeq] at h
    exact of_decide_eq_true h
  extraMod3 := fun _ => 0
  hExtra_chain := fun _ _ => rfl
  hExtra_harm := by
    intro k' n _ v
    have h0 : laplacian (chainGraph coreW (k' + 1) n) (fun _ => 0) v = 0 := by
      simp only [laplacian]; exact Eq.trans (sumFinInt_congr (fun u => by split <;> rfl)) (sumFinInt_zero n)
    change (3 : Int) ∣ laplacian (chainGraph coreW (k' + 1) n) (fun _ => 0) v
    rw [h0]; exact ⟨0, by omega⟩
  hPartC_nb0 := by
    dsimp only
    intro t1 t2 t3 t4 h12 h23 h34 h4lt m hlo hhi hmod
    have h := (allM_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certW_nb0 t4 h4lt) t3 h34) t2 h23) t1 h12)) m hlo hhi
    dsimp only at h
    have hbeq : ((specW.c0 * m - (tagHv specW t1 + tagHv specW t2 + tagHv specW t3 + tagHv specW t4)) % specW.s == 0) = true :=
      beq_iff_eq.mpr hmod
    rw [hbeq] at h
    rcases of_decide_eq_true h with a | b | c
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
    · exact Or.inr (Or.inr (Or.inl c))

/-- Unconditional `gon(W_t) ≥ 4` for every `t ≥ 2` (`k = t + 1 ≥ 3`). -/
theorem graphW_gon_ge_4_ge2 (t : Nat) (ht : 2 ≤ t) :
    ∀ D : Fin (12 + 4 * t) → Int, IsEffective D → HasPosRank (graphW t) D → 4 ≤ divDeg D := by
  rw [graphW_eq_chainGraph t]
  exact spec_gon_ge_4 specW t (12 + 4 * t) ht (hnW t)

/-- Unconditional `mfgon(W_t) ≥ 5` for every `t ≥ 3` (`k = t + 1 ≥ 4`). -/
theorem graphW_mfgon_ge_5_ge3 (t : Nat) (ht : 3 ≤ t) :
    ∀ D : Fin (12 + 4 * t) → Int, IsMultFree D → HasPosRank (graphW t) D → 5 ≤ divDeg D := by
  rw [graphW_eq_chainGraph t]
  exact spec_mfgon_ge_5 certW t (12 + 4 * t) ht (hnW t)

/-! ### Instantiation for `X_t` (`specX` and `certX`) -/

def HvX (u : Fin 14) : Int :=
  match u.val with
  | 0 => -1096
  | 1 => -544
  | 2 => 0
  | 3 => -538
  | 4 => -538
  | 5 => -535
  | 6 => -1058
  | 7 => -409
  | 8 => -537
  | 9 => -537
  | 10 => -540
  | 11 => -683
  | 12 => -531
  | _ => -1547

/-- Twin mod-3 harmonic character on `coreX`: `1` at vertex `3`, `2` at vertex `4`, `0` elsewhere. -/
def haX (u : Nat) : Int :=
  if u = 3 then 1 else if u = 4 then 2 else 0

theorem haX_harmonic (k' n : Nat) (hn : n = coreX.base + 4 * (k' + 1)) :
    IsHarmonicMod (chainGraph coreX (k' + 1) n) 3 (fun v => haX v.val) := by
  have hne : n = 14 + 4 * (k' + 1) := hn
  subst hne
  rw [← graphX_succ_eq_chainGraph k']
  intro v
  by_cases hv : v.val < 14
  · have hL := graphX_succ_laplacian_core k' (fun u => haX u.val) v
    have hcases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨
                  v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 := by omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [hL.1 h]; simp [haX]
    · rw [hL.2.1 h]; simp [haX]
    · rw [hL.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.2.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.2.2.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.2.2.2.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.2.2.2.2.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.2.2.2.2.2.2.2.2.1 h]; simp [haX]
    · rw [hL.2.2.2.2.2.2.2.2.2.2.2.2.2 h]; simp [haX, show 14 + 4 * k' + 3 ≠ 4 by omega]
  · rw [graphX_succ_laplacian_chain_const k' (fun u => haX u.val) 0 (fun u hu => by simp [haX, show u.val ≠ 3 by omega, show u.val ≠ 4 by omega]) v (by omega)]
    simp [haX]

theorem certX_m_inj :
    allM (fun m1 => allM (fun m2 => decide (2487 * m1 % 470 = 2487 * m2 % 470 → m1 = m2))) = true := by
  decide

/-- Circulation character specification for the infinite family `X_{k'+1}` (`k = k' + 1`). -/
def specX : ChainCharSpec where
  core := coreX
  vstar := ⟨1, by decide⟩
  s := 470
  c0 := 2487
  hs := by decide
  hc0_lo := by decide
  hc0_hi := by decide
  hc0_ndvd := by decide
  Hv := HvX
  hHv_p := rfl
  hHv_q := rfl
  hHv_range := by
    intro ⟨u, hu⟩
    have hc : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 ∨
              u = 7 ∨ u = 8 ∨ u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 := by dsimp [coreX] at hu; omega
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [HvX]; omega)
  hm_inj := by
    intro m1 m2 h1lo h1hi h2lo h2hi
    exact of_decide_eq_true (allM_iff.mp (allM_iff.mp certX_m_inj m1 h1lo h1hi) m2 h2lo h2hi)
  hpq_nonadj := ⟨rfl, rfl⟩
  hDegP := by
    intro k' n hn
    have hne : n = 14 + 4 * (k' + 1) := hn
    subst hne
    rw [← graphX_succ_eq_chainGraph k']
    exact graphX_isCubic (k' + 1) ⟨2, by omega⟩
  hCoreLap := by
    intro k' n hn v hv
    have hne : n = 14 + 4 * (k' + 1) := hn
    subst hne
    dsimp only
    rw [← graphX_succ_eq_chainGraph k']
    let N : Int := 4 * 470 * (k' + 1 : Int) + 2487
    let gFn : Fin (14 + 4 * (k' + 1)) → Int := fun u =>
      if h : u.val < coreX.base then
        if u.val = coreX.p then 0 else N + HvX ⟨u.val, h⟩
      else 470 * chainC coreX u.val
    change laplacian (graphX (k' + 1)) gFn v =
      if v.val = 2 then -2 * N
      else if (graphX (k' + 1)).adj v ⟨2, by omega⟩ = true then N
      else 0
    have hbase : coreX.base = 14 := rfl
    have hcore : ∀ (i : Nat) (hi : i < 14), gFn ⟨i, by omega⟩ = if i = 2 then 0 else N + HvX ⟨i, hi⟩ := by
      intro i hi
      dsimp only [gFn]
      rw [dite_eq_left (show i < coreX.base from hi)]
      rfl
    have ha0 : gFn ⟨14, by omega⟩ = 940 := by
      dsimp only [gFn]
      rw [dite_eq_right (show ¬ (14 < coreX.base) by rw [hbase]; omega)]
      have hca : chainC coreX 14 = 2 := by
        have := chainC_a coreX 0; rw [hbase] at this; simpa using this
      rw [hca]; omega
    have hbk : gFn ⟨14 + 4 * k' + 3, by omega⟩ = N - 2487 := by
      dsimp only [gFn]
      rw [dite_eq_right (show ¬ (14 + 4 * k' + 3 < coreX.base) by rw [hbase]; omega)]
      have hcb : chainC coreX (14 + 4 * k' + 3) = 4 * (k' : Int) + 4 := by
        have := chainC_b coreX k'; rwa [hbase] at this
      rw [hcb]; dsimp only [N]; omega
    have hAdjP : ∀ u : Fin (14 + 4 * (k' + 1)), u.val < 14 →
        ((graphX (k' + 1)).adj u ⟨2, by omega⟩ = true ↔ u.val = 7 ∨ u.val = 12) := by
      intro u hu
      rw [graphX_succ_eq_chainGraph, chainGraph_adj_core coreX k' _ u ⟨2, by omega⟩ hu]
      simp [-Fin.val_eq_zero_iff, coreX, coreXRaw]; omega
    have hL := graphX_succ_laplacian_core k' gFn v
    have hcases : v.val = 0 ∨ v.val = 1 ∨ v.val = 2 ∨ v.val = 3 ∨ v.val = 4 ∨ v.val = 5 ∨ v.val = 6 ∨
                  v.val = 7 ∨ v.val = 8 ∨ v.val = 9 ∨ v.val = 10 ∨ v.val = 11 ∨ v.val = 12 ∨ v.val = 13 := by
      dsimp [coreX] at hv; omega
    rcases hcases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · rw [hL.1 h, hcore 0 (by omega), hcore 6 (by omega), hcore 11 (by omega), hcore 13 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.1 h, hcore 1 (by omega), hcore 7 (by omega), hcore 10 (by omega), hcore 11 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.2.1 h, hcore 2 (by omega), hcore 7 (by omega), hcore 12 (by omega), ha0]
      rw [ite_eq_left h]; simp [HvX]; omega
    · rw [hL.2.2.2.1 h, hcore 3 (by omega), hcore 8 (by omega), hcore 9 (by omega), hcore 10 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.2.2.2.1 h, hcore 4 (by omega), hcore 8 (by omega), hcore 9 (by omega), hcore 10 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.2.2.2.2.1 h, hcore 5 (by omega), hcore 8 (by omega), hcore 9 (by omega), hcore 12 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.2.2.2.2.2.1 h, hcore 6 (by omega), hcore 0 (by omega), hcore 12 (by omega), hcore 13 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.2.2.2.2.2.2.1 h, hcore 7 (by omega), hcore 1 (by omega), hcore 2 (by omega), hcore 11 (by omega)]
      have had : (graphX (k' + 1)).adj v ⟨2, by omega⟩ = true := (hAdjP v hv).mpr (Or.inl h)
      rw [ite_eq_right (by omega), ite_eq_left had]; simp [HvX]; omega
    · rw [hL.2.2.2.2.2.2.2.2.1 h, hcore 8 (by omega), hcore 3 (by omega), hcore 4 (by omega), hcore 5 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.2.2.2.2.2.2.2.2.1 h, hcore 9 (by omega), hcore 3 (by omega), hcore 4 (by omega), hcore 5 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.2.2.2.2.2.2.2.2.2.1 h, hcore 10 (by omega), hcore 1 (by omega), hcore 3 (by omega), hcore 4 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.2.2.2.2.2.2.2.2.2.2.1 h, hcore 11 (by omega), hcore 0 (by omega), hcore 1 (by omega), hcore 7 (by omega)]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega
    · rw [hL.2.2.2.2.2.2.2.2.2.2.2.2.1 h, hcore 12 (by omega), hcore 2 (by omega), hcore 5 (by omega), hcore 6 (by omega)]
      have had : (graphX (k' + 1)).adj v ⟨2, by omega⟩ = true := (hAdjP v hv).mpr (Or.inr h)
      rw [ite_eq_right (by omega), ite_eq_left had]; simp [HvX]; omega
    · rw [hL.2.2.2.2.2.2.2.2.2.2.2.2.2 h, hcore 13 (by omega), hcore 0 (by omega), hcore 6 (by omega), hbk]
      have hna : ¬ ((graphX (k' + 1)).adj v ⟨2, by omega⟩ = true) := by rw [hAdjP v hv]; omega
      rw [ite_eq_right (by omega), ite_eq_right hna]; simp [HvX]; omega

private theorem certX_4b_other :
    allNatBelow 15 (fun t => allM (fun m => decide ((specX.Hv specX.vstar + tagHv specX t - specX.c0 * m) % specX.s ≠ 0))) = true := by
  decide

private theorem certX_4b_T0 :
    allNatBelow 16 (fun t3 =>
      allNatBelow (t3 + 1) (fun t2 =>
        allNatBelow (t2 + 1) (fun t1 =>
          allM (fun m =>
            let He := specX.Hv specX.vstar + tagHv specX t1 + tagHv specX t2 + tagHv specX t3
            if (He - specX.c0 * m) % specX.s == 0 then
              let kc := tagCk specX t1 + tagCk specX t2 + tagCk specX t3 - 4 * m
              let cc := tagCc specX t1 + tagCc specX t2 + tagCc specX t3 + (He - specX.c0 * m) / specX.s
              decide ((kc = 8 ∧ cc = 6) ∨ (kc ≤ 0 ∧ 4 * kc + cc < 10) ∨ (16 ≤ kc ∧ 4 * kc + cc > 62))
            else true)))) = true := by
  decide

private theorem certX_nb1 :
    allNatBelow 16 (fun t2 =>
      allNatBelow t2 (fun t1 =>
        allM (fun m =>
          let He := tagHv specX t1 + tagHv specX t2
          if (specX.c0 * m - He) % specX.s == 0 then
            let kc := 8 + 4 * m - (tagCk specX t1 + tagCk specX t2)
            let cc := 6 - (tagCc specX t1 + tagCc specX t2) + (specX.c0 * m - He) / specX.s
            decide ((kc % 4 = 0 ∧ cc % 4 ≠ 2) ∨ (kc ≤ 0 ∧ 4 * kc + cc < 6) ∨ (8 ≤ kc ∧ 4 * kc + cc > 30) ∨
              (t1 = specX.core.q ∧ t2 = specX.core.base ∧ kc = 4 ∧ cc = 2) ∨
              (t1 = specX.core.p ∧ t2 = specX.core.base + 1 ∧ kc = 4 ∧ cc = 6))
          else true))) = true := by
  decide

private theorem certX_nb0 :
    allNatBelow 16 (fun t4 =>
      allNatBelow t4 (fun t3 =>
        allNatBelow t3 (fun t2 =>
          allNatBelow t2 (fun t1 =>
            allM (fun m =>
              let He := tagHv specX t1 + tagHv specX t2 + tagHv specX t3 + tagHv specX t4
              if (specX.c0 * m - He) % specX.s == 0 then
                let kc := 8 + 4 * m - (tagCk specX t1 + tagCk specX t2 + tagCk specX t3 + tagCk specX t4)
                let cc := 6 - (tagCc specX t1 + tagCc specX t2 + tagCc specX t3 + tagCc specX t4) + (specX.c0 * m - He) / specX.s
                decide ((0 < kc ∧ 0 < 4 * kc + cc) ∨ (kc < 0 ∧ 4 * kc + cc < 0) ∨ (kc = 0 ∧ cc ≠ 0) ∨
                  (t4 < specX.core.base ∧ (haX t1 + haX t2 + haX t3 + haX t4) % 3 ≠ 0))
              else true))))) = true := by
  decide

def certX : ChainLowerCert specX where
  hStep4b_other := by
    intro t ht m hlo hhi
    have h := (allM_iff.mp (allNatBelow_iff.mp certX_4b_other t ht)) m hlo hhi
    exact of_decide_eq_true h
  hStep4b_T0 := by
    dsimp only
    intro t1 t2 t3 h12 h23 h3lt m hlo hhi hmod
    have h := (allM_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certX_4b_T0 t3 h3lt) t2 (by omega)) t1 (by omega))) m hlo hhi
    dsimp only at h
    have hbeq : ((specX.Hv specX.vstar + tagHv specX t1 + tagHv specX t2 + tagHv specX t3 - specX.c0 * m) % specX.s == 0) = true :=
      beq_iff_eq.mpr hmod
    rw [hbeq] at h
    exact of_decide_eq_true h
  hPartC_nb1 := by
    dsimp only
    intro t1 t2 h12 h2lt m hlo hhi hmod
    have h := (allM_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certX_nb1 t2 h2lt) t1 h12)) m hlo hhi
    dsimp only at h
    have hbeq : ((specX.c0 * m - (tagHv specX t1 + tagHv specX t2)) % specX.s == 0) = true := beq_iff_eq.mpr hmod
    rw [hbeq] at h
    exact of_decide_eq_true h
  extraMod3 := haX
  hExtra_chain := fun u hu => by dsimp [specX, coreX] at hu; simp [haX, show u ≠ 3 by omega, show u ≠ 4 by omega]
  hExtra_harm := haX_harmonic
  hPartC_nb0 := by
    dsimp only
    intro t1 t2 t3 t4 h12 h23 h34 h4lt m hlo hhi hmod
    have h := (allM_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp (allNatBelow_iff.mp certX_nb0 t4 h4lt) t3 h34) t2 h23) t1 h12)) m hlo hhi
    dsimp only at h
    have hbeq : ((specX.c0 * m - (tagHv specX t1 + tagHv specX t2 + tagHv specX t3 + tagHv specX t4)) % specX.s == 0) = true :=
      beq_iff_eq.mpr hmod
    rw [hbeq] at h
    exact of_decide_eq_true h

/-- Unconditional `gon(X_t) ≥ 4` for every `t ≥ 3` (`k = t ≥ 3`). -/
theorem graphX_gon_ge_4_ge3 (t : Nat) (ht : 3 ≤ t) :
    ∀ D : Fin (14 + 4 * t) → Int, IsEffective D → HasPosRank (graphX t) D → 4 ≤ divDeg D := by
  cases t with
  | zero => omega
  | succ k' =>
    rw [graphX_succ_eq_chainGraph k']
    exact spec_gon_ge_4 specX k' (14 + 4 * (k' + 1)) (by omega) (hnX k')

/-- Unconditional `mfgon(X_t) ≥ 5` for every `t ≥ 4` (`k = t ≥ 4`). -/
theorem graphX_mfgon_ge_5_ge4 (t : Nat) (ht : 4 ≤ t) :
    ∀ D : Fin (14 + 4 * t) → Int, IsMultFree D → HasPosRank (graphX t) D → 5 ≤ divDeg D := by
  cases t with
  | zero => omega
  | succ k' =>
    rw [graphX_succ_eq_chainGraph k']
    exact spec_mfgon_ge_5 certX k' (14 + 4 * (k' + 1)) (by omega) (hnX k')

end CubicGonalityGap45
