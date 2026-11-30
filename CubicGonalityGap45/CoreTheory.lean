/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubicGonalityGap45.Defs

/-!
# Foundational Chip-Firing, Graph Isomorphism, Handshaking, Characters, and Dhar Burning

Zero-Mathlib pure core Lean 4 library establishing:
* Finite-sum algebra (`sumFin`, `sumFinInt`, permutation invariance, Fubini swap, indicator sums).
* Graph connectivity and isomorphism invariance of `IsConnected`, `IsCubic`, `LinEquiv`,
  `HasPosRank`, `HasGon`, and `HasMfGon`.
* Handshaking lemma (`IsCubic G → ∃ m, n = 2 * m`) and minimum order (`4 ≤ n`).
* Harmonic character invariance: `L h ≡ 0 (mod M)` implies `D ~ D' → h(D) ≡ h(D') (mod M)`.
* Dhar burning & bounded `q`-reduction soundness (`dharKills_sound`), used both for small
  chain graphs (`W_0..W_2`, `X_0..X_3`) and small cubic graphs (`n ≤ 10`).
-/

@[expose] public section

namespace CubicGonalityGap45

/-! ### Finite Sum Algebra (`sumFin` and `sumFinInt`) -/

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [h ⟨k, Nat.lt_succ_self k⟩, ih (fun i => h _)]

theorem sumFin_zero (n : Nat) : sumFin n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFin, ih]

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih]
    omega

theorem sumFin_const (n c : Nat) : sumFin n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sumFin]
  | succ k ih =>
    simp only [sumFin, ih, Nat.succ_mul]
    omega

theorem sumFin_single {n : Nat} (a : Fin n) (c : Nat) :
    sumFin n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFin]
    by_cases ha : a.val = k
    · have h1 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = a := Fin.ext ha.symm
      rw [ite_eq_left h1]
      have h2 : sumFin k (fun i => if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = a then c else 0) = 0 := by
        refine Eq.trans (sumFin_congr ?_) (sumFin_zero k)
        intro i
        have hne : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a := by
          intro heq
          have hv : i.val = a.val := congrArg Fin.val heq
          have hilt := i.isLt
          omega
        exact ite_eq_right hne
      rw [h2, Nat.add_zero]
    · have h1 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by
        intro heq; exact ha (congrArg Fin.val heq).symm
      rw [ite_eq_right h1, Nat.zero_add]
      have hlt : a.val < k := by omega
      refine Eq.trans (sumFin_congr ?_) (ih ⟨a.val, hlt⟩)
      intro i
      by_cases hi : i.val = a.val
      · have hL : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = a := Fin.ext hi
        have hR : i = ⟨a.val, hlt⟩ := Fin.ext hi
        rw [ite_eq_left hL, ite_eq_left hR]
      · have hL : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a := by
          intro heq; exact hi (congrArg Fin.val heq)
        have hR : i ≠ ⟨a.val, hlt⟩ := by
          intro heq; exact hi (congrArg Fin.val heq)
        rw [ite_eq_right hL, ite_eq_right hR]

theorem sumFin_le_of_le {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i ≤ g i) :
    sumFin n f ≤ sumFin n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
    simp only [sumFin]
    exact Nat.add_le_add (h _) (ih (fun i => h _))

theorem sumFin_swap {m n : Nat} (f : Fin m → Fin n → Nat) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
      sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact (sumFin_zero n).symm
  | succ k ih =>
    simp only [sumFin]
    rw [ih, ← sumFin_add]

theorem sumFin_of_triple {n : Nat} {f : Fin n → Nat} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hf : ∀ i, f i = if i = a ∨ i = b ∨ i = c then 1 else 0) :
    sumFin n f = 3 := by
  have hsplit : ∀ i : Fin n,
      f i = (if i = a then 1 else 0) + ((if i = b then 1 else 0) + (if i = c then 1 else 0)) := by
    intro i
    rw [hf i]
    by_cases ha : i = a
    · subst ha; simp [hab, hac]
    · by_cases hb : i = b
      · subst hb; simp [ha, hbc]
      · by_cases hc : i = c
        · subst hc; simp [ha, hb]
        · simp [ha, hb, hc]
  rw [sumFin_congr hsplit, sumFin_add, sumFin_add, sumFin_single, sumFin_single, sumFin_single]

/-! ### Integer Finite Sum Algebra (`sumFinInt`) -/

theorem sumFinInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    sumFinInt n f = sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [h ⟨k, Nat.lt_succ_self k⟩, ih (fun i => h _)]

theorem sumFinInt_zero (n : Nat) : sumFinInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [sumFinInt, ih]

theorem sumFinInt_add {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i + g i) = sumFinInt n f + sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih]
    omega

theorem sumFinInt_sub {n : Nat} (f g : Fin n → Int) :
    sumFinInt n (fun i => f i - g i) = sumFinInt n f - sumFinInt n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih]
    omega

theorem sumFinInt_neg {n : Nat} (f : Fin n → Int) :
    sumFinInt n (fun i => -f i) = -sumFinInt n f := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih]
    omega

theorem sumFinInt_mul_left {n : Nat} (c : Int) (f : Fin n → Int) :
    sumFinInt n (fun i => c * f i) = c * sumFinInt n f := by
  induction n with
  | zero => simp [sumFinInt]
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih, Int.mul_add]

theorem sumFinInt_mul_right {n : Nat} (f : Fin n → Int) (c : Int) :
    sumFinInt n (fun i => f i * c) = sumFinInt n f * c := by
  induction n with
  | zero => simp [sumFinInt]
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih, Int.add_mul]

theorem sumFinInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    sumFinInt m (fun i => sumFinInt n (fun j => f i j)) =
      sumFinInt n (fun j => sumFinInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFinInt]
    exact (sumFinInt_zero n).symm
  | succ k ih =>
    simp only [sumFinInt]
    rw [ih, ← sumFinInt_add]

theorem sumFinInt_single {n : Nat} (a : Fin n) (c : Int) :
    sumFinInt n (fun i => if i = a then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 a
  | succ k ih =>
    simp only [sumFinInt]
    by_cases ha : a.val = k
    · have h1 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = a := Fin.ext ha.symm
      rw [ite_eq_left h1]
      have h2 : sumFinInt k (fun i => if (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = a then c else 0) = 0 := by
        refine Eq.trans (sumFinInt_congr ?_) (sumFinInt_zero k)
        intro i
        have hne : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a := by
          intro heq
          have hv : i.val = a.val := congrArg Fin.val heq
          have hilt := i.isLt
          omega
        exact ite_eq_right hne
      rw [h2, Int.add_zero]
    · have h1 : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) ≠ a := by
        intro heq; exact ha (congrArg Fin.val heq).symm
      rw [ite_eq_right h1, Int.zero_add]
      have hlt : a.val < k := by omega
      refine Eq.trans (sumFinInt_congr ?_) (ih ⟨a.val, hlt⟩)
      intro i
      by_cases hi : i.val = a.val
      · have hL : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) = a := Fin.ext hi
        have hR : i = ⟨a.val, hlt⟩ := Fin.ext hi
        rw [ite_eq_left hL, ite_eq_left hR]
      · have hL : (⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ : Fin (k + 1)) ≠ a := by
          intro heq; exact hi (congrArg Fin.val heq)
        have hR : i ≠ ⟨a.val, hlt⟩ := by
          intro heq; exact hi (congrArg Fin.val heq)
        rw [ite_eq_right hL, ite_eq_right hR]

theorem sumFinInt_le_of_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    sumFinInt n f ≤ sumFinInt n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [sumFinInt]
    exact Int.add_le_add (h _) (ih (fun i => h _))

theorem sumFinInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFinInt n f := by
  have := sumFinInt_le_of_le h
  rwa [sumFinInt_zero] at this

theorem sumFinInt_of_nonneg_ge {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) (a : Fin n) :
    f a ≤ sumFinInt n f := by
  have hle : ∀ i : Fin n, (if i = a then f a else 0) ≤ f i := by
    intro i
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi, h i]
  have := sumFinInt_le_of_le hle
  rwa [sumFinInt_single] at this

theorem sumFinInt_of_nat {n : Nat} (f : Fin n → Nat) :
    sumFinInt n (fun i => (f i : Int)) = (sumFin n f : Int) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFinInt, sumFin, ih]
    omega

theorem sumFinInt_dvd {n : Nat} {M : Int} {f : Fin n → Int} (h : ∀ i, M ∣ f i) :
    M ∣ sumFinInt n f := by
  induction n with
  | zero => exact Int.dvd_zero M
  | succ k ih =>
    simp only [sumFinInt]
    exact Int.dvd_add (h _) (ih (fun i => h _))

/-- Evaluation of `sumFinInt n f` on a vertex `v` of a 3-regular graph knowing its 3 neighbors. -/
theorem sumFinInt_of_triple {n : Nat} {f : Fin n → Int} (a b c : Fin n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hzero : ∀ i, i ≠ a → i ≠ b → i ≠ c → f i = 0) :
    sumFinInt n f = f a + f b + f c := by
  have hsplit : ∀ i : Fin n,
      f i = (if i = a then f a else 0) + ((if i = b then f b else 0) + (if i = c then f c else 0)) := by
    intro i
    by_cases ha : i = a
    · subst ha; simp [hab, hac]
    · by_cases hb : i = b
      · subst hb; simp [ha, hbc]
      · by_cases hc : i = c
        · subst hc; simp [ha, hb]
        · simp [ha, hb, hc, hzero i ha hb hc]
  rw [sumFinInt_congr hsplit, sumFinInt_add, sumFinInt_add, sumFinInt_single, sumFinInt_single, sumFinInt_single]
  omega

/-- Split `sumFinInt n f` as `f a + sumFinInt n (update f a 0)`. -/
theorem sumFinInt_extract {n : Nat} (f : Fin n → Int) (a : Fin n) :
    sumFinInt n f = f a + sumFinInt n (fun i => if i = a then 0 else f i) := by
  have hsplit : ∀ i : Fin n, f i = (if i = a then f a else 0) + (if i = a then 0 else f i) := by
    intro i
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]
  rw [sumFinInt_congr hsplit, sumFinInt_add, sumFinInt_single]

/-- Bijection invariance of `sumFinInt`. -/
theorem sumFinInt_bijection {n : Nat} (σ : Fin n → Fin n) (τ : Fin n → Fin n)
    (hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j) (f : Fin n → Int) :
    sumFinInt n (fun i => f (σ i)) = sumFinInt n f := by
  have hstep : ∀ i : Fin n, f (σ i) = sumFinInt n (fun j => if σ i = j then f j else 0) := by
    intro i
    rw [← sumFinInt_single (σ i) (f (σ i))]
    apply sumFinInt_congr
    intro j
    by_cases hj : j = σ i
    · subst hj; simp
    · have hne : σ i ≠ j := fun h => hj h.symm
      simp [hj, hne]
  rw [sumFinInt_congr hstep, sumFinInt_swap]
  apply sumFinInt_congr
  intro j
  have hinner : ∀ i : Fin n, (if σ i = j then f j else 0) = (if i = τ j then f j else 0) := by
    intro i
    by_cases hi : i = τ j
    · subst hi; rw [hR j]; simp
    · have hne : σ i ≠ j := by
        intro heq; apply hi; rw [← hL i, heq]
      simp [hi, hne]
  rw [sumFinInt_congr hinner, sumFinInt_single]

/-- Bijection invariance of `sumFin`. -/
theorem sumFin_bijection {n : Nat} (σ : Fin n → Fin n) (τ : Fin n → Fin n)
    (hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j) (f : Fin n → Nat) :
    sumFin n (fun i => f (σ i)) = sumFin n f := by
  have hi := sumFinInt_bijection σ τ hL hR (fun i => (f i : Int))
  rw [sumFinInt_of_nat (fun i => f (σ i)), sumFinInt_of_nat f] at hi
  exact Int.ofNat.inj hi

/-! ### Reachability and Handshaking Lemma -/

theorem Reachable.trans {n : Nat} {G : SimpleGraph n} {u v w : Fin n}
    (h1 : Reachable G u v) (h2 : Reachable G v w) : Reachable G u w := by
  induction h1 with
  | refl => exact h2
  | step hadj _ ih => exact Reachable.step hadj (ih h2)

theorem Reachable.symm {n : Nat} {G : SimpleGraph n} {u v : Fin n}
    (h : Reachable G u v) : Reachable G v u := by
  induction h with
  | refl => exact Reachable.refl _
  | @step a b c hadj _ ih =>
    have hback : G.adj b a = true := by rw [G.symm]; exact hadj
    exact ih.trans (Reachable.step hback (Reachable.refl _))

/-- If every vertex is reachable from a fixed base vertex `v0`, then `G` is connected. -/
theorem isConnected_of_root {n : Nat} (G : SimpleGraph n) (v0 : Fin n)
    (h : ∀ v : Fin n, Reachable G v0 v) : IsConnected G :=
  ⟨Nat.lt_of_le_of_lt (Nat.zero_le v0.val) v0.isLt, fun u v => (h u).symm.trans (h v)⟩

/-- Handshaking lemma for simple graphs: the sum of all degrees is even. -/
theorem sum_deg_even {n : Nat} (G : SimpleGraph n) :
    ∃ e : Nat, sumFin n (fun v => deg G v) = 2 * e := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    let G' : SimpleGraph k := {
      adj := fun u v => G.adj ⟨u.val, Nat.lt_trans u.isLt (Nat.lt_succ_self k)⟩
                              ⟨v.val, Nat.lt_trans v.isLt (Nat.lt_succ_self k)⟩
      symm := fun u v => G.symm _ _
      loopless := fun v => G.loopless _
    }
    obtain ⟨e', he'⟩ := ih G'
    let vk : Fin (k + 1) := ⟨k, Nat.lt_succ_self k⟩
    let dvk := sumFin k (fun i => if G.adj vk ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ then 1 else 0)
    refine ⟨e' + dvk, ?_⟩
    have h1 : deg G vk = dvk := by
      simp only [deg, sumFin]
      have hloop : G.adj vk ⟨k, Nat.lt_succ_self k⟩ = false := G.loopless vk
      rw [hloop]
      simp [dvk]
    have h2 : sumFin k (fun i => deg G ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) =
        dvk + sumFin k (fun i => deg G' i) := by
      have hpt : ∀ i : Fin k,
          deg G ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ =
            (if G.adj vk ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ then 1 else 0) + deg G' i := by
        intro i
        simp only [deg, sumFin, G']
        rw [G.symm ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ vk]
      rw [sumFin_congr hpt, sumFin_add]
    simp only [sumFin]
    rw [h1, h2, he']
    omega

/-- A simple 3-regular graph on `n` vertices has even `n`. -/
theorem cubic_even_order {n : Nat} (G : SimpleGraph n) (hCubic : IsCubic G) :
    ∃ m : Nat, n = 2 * m := by
  obtain ⟨e, he⟩ := sum_deg_even G
  have hsum : sumFin n (fun v => deg G v) = 3 * n := by
    rw [sumFin_congr hCubic, sumFin_const]
    omega
  refine ⟨e - n, ?_⟩
  omega

/-- A connected simple 3-regular graph has at least 4 vertices. -/
theorem connected_cubic_ge_4 {n : Nat} (G : SimpleGraph n)
    (hConn : IsConnected G) (hCubic : IsCubic G) : 4 ≤ n := by
  have hpos := hConn.1
  let v0 : Fin n := ⟨0, hpos⟩
  have hdeg : deg G v0 = 3 := hCubic v0
  have hle : deg G v0 + 1 ≤ n := by
    have hpt : ∀ u : Fin n, (if G.adj v0 u then 1 else 0) + (if u = v0 then 1 else 0) ≤ 1 := by
      intro u
      by_cases hu : u = v0
      · subst hu; simp [G.loopless]
      · cases G.adj v0 u <;> simp [hu]
    have hsum := sumFin_le_of_le hpt
    rw [sumFin_add, sumFin_single, sumFin_const, Nat.mul_one] at hsum
    exact hsum
  omega

/-! ### Laplacian Algebra, Linear Equivalence, and Harmonic Characters -/

theorem laplacian_zero {n : Nat} (G : SimpleGraph n) (v : Fin n) :
    laplacian G (fun _ => 0) v = 0 := by
  simp only [laplacian]
  refine Eq.trans (sumFinInt_congr ?_) (sumFinInt_zero n)
  intro u; split <;> rfl

theorem laplacian_add {n : Nat} (G : SimpleGraph n) (f g : Fin n → Int) (v : Fin n) :
    laplacian G (fun u => f u + g u) v = laplacian G f v + laplacian G g v := by
  simp only [laplacian]
  rw [← sumFinInt_add]
  apply sumFinInt_congr
  intro u; split <;> omega

theorem laplacian_neg {n : Nat} (G : SimpleGraph n) (f : Fin n → Int) (v : Fin n) :
    laplacian G (fun u => -f u) v = -laplacian G f v := by
  simp only [laplacian]
  rw [← sumFinInt_neg]
  apply sumFinInt_congr
  intro u; split <;> omega

theorem laplacian_sub {n : Nat} (G : SimpleGraph n) (f g : Fin n → Int) (v : Fin n) :
    laplacian G (fun u => f u - g u) v = laplacian G f v - laplacian G g v := by
  simp only [laplacian]
  rw [← sumFinInt_sub]
  apply sumFinInt_congr
  intro u; split <;> omega

theorem laplacian_add_const {n : Nat} (G : SimpleGraph n) (f : Fin n → Int) (c : Int) (v : Fin n) :
    laplacian G (fun u => f u + c) v = laplacian G f v := by
  simp only [laplacian]
  apply sumFinInt_congr
  intro u; split <;> omega

/-- Symmetry of the graph Laplacian: `∑_v h(v) (L f)(v) = ∑_v f(v) (L h)(v)`. -/
theorem laplacian_symm {n : Nat} (G : SimpleGraph n) (h f : Fin n → Int) :
    sumFinInt n (fun v => h v * laplacian G f v) =
      sumFinInt n (fun v => f v * laplacian G h v) := by
  have hL : sumFinInt n (fun v => h v * laplacian G f v) =
      sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then h v * f v - h v * f u else 0)) := by
    apply sumFinInt_congr; intro v
    simp only [laplacian, ← sumFinInt_mul_left]
    apply sumFinInt_congr; intro u
    split
    · rw [Int.mul_sub]
    · simp
  have hR : sumFinInt n (fun v => f v * laplacian G h v) =
      sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then f v * h v - f v * h u else 0)) := by
    apply sumFinInt_congr; intro v
    simp only [laplacian, ← sumFinInt_mul_left]
    apply sumFinInt_congr; intro u
    split
    · rw [Int.mul_sub]
    · simp
  rw [hL, hR]
  have hA : sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then h v * f v - h v * f u else 0)) =
      sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then h v * f v else 0)) -
      sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then h v * f u else 0)) := by
    rw [← sumFinInt_sub]
    apply sumFinInt_congr; intro v
    rw [← sumFinInt_sub]
    apply sumFinInt_congr; intro u
    split <;> simp
  have hB : sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then f v * h v - f v * h u else 0)) =
      sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then f v * h v else 0)) -
      sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then f v * h u else 0)) := by
    rw [← sumFinInt_sub]
    apply sumFinInt_congr; intro v
    rw [← sumFinInt_sub]
    apply sumFinInt_congr; intro u
    split <;> simp
  rw [hA, hB]
  have h1 : sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then h v * f v else 0)) =
      sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then f v * h v else 0)) := by
    apply sumFinInt_congr; intro v
    apply sumFinInt_congr; intro u
    split
    · rw [Int.mul_comm]
    · rfl
  have h2 : sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then h v * f u else 0)) =
      sumFinInt n (fun v => sumFinInt n (fun u => if G.adj v u then f v * h u else 0)) := by
    rw [sumFinInt_swap]
    apply sumFinInt_congr; intro u
    apply sumFinInt_congr; intro v
    rw [G.symm v u]
    split
    · rw [Int.mul_comm]
    · rfl
  rw [h1, h2]

theorem sum_laplacian_zero {n : Nat} (G : SimpleGraph n) (f : Fin n → Int) :
    sumFinInt n (fun v => laplacian G f v) = 0 := by
  have h := laplacian_symm G (fun _ => 1) f
  have h1 : sumFinInt n (fun v => (1 : Int) * laplacian G f v) = sumFinInt n (fun v => laplacian G f v) := by
    apply sumFinInt_congr; intro v; omega
  have h2 : sumFinInt n (fun v => f v * laplacian G (fun _ => 1) v) = 0 := by
    refine Eq.trans (sumFinInt_congr ?_) (sumFinInt_zero n)
    intro v
    have hl : laplacian G (fun _ => 1) v = 0 := by
      simp only [laplacian]
      refine Eq.trans (sumFinInt_congr ?_) (sumFinInt_zero n)
      intro u; split <;> rfl
    rw [hl]; omega
  rw [← h1, h, h2]

theorem LinEquiv.refl {n : Nat} (G : SimpleGraph n) (D : Fin n → Int) : LinEquiv G D D :=
  ⟨fun _ => 0, fun v => by rw [laplacian_zero]; omega⟩

theorem LinEquiv.symm {n : Nat} {G : SimpleGraph n} {D D' : Fin n → Int}
    (h : LinEquiv G D D') : LinEquiv G D' D := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun u => -f u, fun v => ?_⟩
  rw [hf v, laplacian_neg]; omega

theorem LinEquiv.trans {n : Nat} {G : SimpleGraph n} {D1 D2 D3 : Fin n → Int}
    (h1 : LinEquiv G D1 D2) (h2 : LinEquiv G D2 D3) : LinEquiv G D1 D3 := by
  obtain ⟨f, hf⟩ := h1
  obtain ⟨g, hg⟩ := h2
  refine ⟨fun u => f u + g u, fun v => ?_⟩
  rw [hg v, hf v, laplacian_add]; omega

theorem LinEquiv.divDeg_eq {n : Nat} {G : SimpleGraph n} {D D' : Fin n → Int}
    (h : LinEquiv G D D') : divDeg D' = divDeg D := by
  obtain ⟨f, hf⟩ := h
  simp only [divDeg]
  rw [sumFinInt_congr hf, sumFinInt_sub, sum_laplacian_zero]; omega

theorem LinEquiv.hasPosRank_iff {n : Nat} {G : SimpleGraph n} {D D' : Fin n → Int}
    (h : LinEquiv G D D') : HasPosRank G D ↔ HasPosRank G D' := by
  constructor
  · intro hp v
    obtain ⟨E, hE, heff, hv⟩ := hp v
    exact ⟨E, h.symm.trans hE, heff, hv⟩
  · intro hp v
    obtain ⟨E, hE, heff, hv⟩ := hp v
    exact ⟨E, h.trans hE, heff, hv⟩

/-- Adding an effective divisor preserves positive rank. -/
theorem HasPosRank.add_effective {n : Nat} {G : SimpleGraph n} {D E : Fin n → Int}
    (hD : HasPosRank G D) (hE : IsEffective E) :
    HasPosRank G (fun v => D v + E v) := by
  intro v
  obtain ⟨D', ⟨f, hf⟩, hEff', hv'⟩ := hD v
  refine ⟨fun u => D' u + E u, ⟨f, fun u => ?_⟩, fun u => ?_, ?_⟩
  · dsimp only; rw [hf u]; omega
  · dsimp only; have := hEff' u; have := hE u; omega
  · dsimp only; have := hE v; omega

theorem IsMultFree.isEffective {n : Nat} {D : Fin n → Int} (h : IsMultFree D) :
    IsEffective D := by
  intro v
  rcases h v with h0 | h1 <;> omega

theorem HasGon.unique {n : Nat} {G : SimpleGraph n} {g1 g2 : Nat}
    (h1 : HasGon G g1) (h2 : HasGon G g2) : g1 = g2 := by
  obtain ⟨⟨D1, hE1, hd1, hp1⟩, hmin1⟩ := h1
  obtain ⟨⟨D2, hE2, hd2, hp2⟩, hmin2⟩ := h2
  have le1 := hmin1 D2 hE2 hp2
  have le2 := hmin2 D1 hE1 hp1
  omega

theorem HasMfGon.unique {n : Nat} {G : SimpleGraph n} {m1 m2 : Nat}
    (h1 : HasMfGon G m1) (h2 : HasMfGon G m2) : m1 = m2 := by
  obtain ⟨⟨D1, hM1, hd1, hp1⟩, hmin1⟩ := h1
  obtain ⟨⟨D2, hM2, hd2, hp2⟩, hmin2⟩ := h2
  have le1 := hmin1 D2 hM2 hp2
  have le2 := hmin2 D1 hM1 hp1
  omega

/-- Character evaluation `∑_v D(v) * h(v)`. -/
def evalChar {n : Nat} (h D : Fin n → Int) : Int :=
  sumFinInt n (fun v => D v * h v)

/-- **Harmonic Character Invariance:** if `M ∣ (L h)(v)` for all `v`, then `D ~ D'`
implies `M ∣ (evalChar h D - evalChar h D')`. -/
theorem harmonic_char_invariant {n : Nat} (G : SimpleGraph n) (h : Fin n → Int) (M : Int)
    (hHarm : ∀ v : Fin n, M ∣ laplacian G h v)
    {D D' : Fin n → Int} (hEq : LinEquiv G D D') :
    M ∣ (evalChar h D - evalChar h D') := by
  obtain ⟨f, hf⟩ := hEq
  have hdiff : evalChar h D - evalChar h D' = sumFinInt n (fun v => h v * laplacian G f v) := by
    simp only [evalChar]
    rw [← sumFinInt_sub]
    apply sumFinInt_congr; intro v
    rw [hf v]
    have : D v * h v - (D v - laplacian G f v) * h v = h v * laplacian G f v := by
      rw [Int.sub_mul, Int.mul_comm (laplacian G f v) (h v)]; omega
    exact this
  rw [hdiff, laplacian_symm]
  apply sumFinInt_dvd
  intro v
  exact Int.dvd_mul_of_dvd_right (hHarm v)

/-- Subset firing: firing indicator `S : Fin n → Bool` moves one chip across each edge leaving `S`. -/
def subsetIndicator {n : Nat} (S : Fin n → Bool) (v : Fin n) : Int :=
  if S v then 1 else 0

theorem linEquiv_fireSubset {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool)
    (D D' : Fin n → Int)
    (h : ∀ v : Fin n, D' v = D v - laplacian G (subsetIndicator S) v) :
    LinEquiv G D D' :=
  ⟨subsetIndicator S, h⟩

/-! ### Graph Isomorphism Invariance -/

/-- Relabeling a graph `G` by a bijection `σ` with inverse `τ` (`adj'(u, v) = adj(σ u, σ v)`). -/
def relabelGraph {n : Nat} (G : SimpleGraph n) (σ : Fin n → Fin n) : SimpleGraph n where
  adj u v := G.adj (σ u) (σ v)
  symm u v := G.symm (σ u) (σ v)
  loopless v := G.loopless (σ v)

theorem iso_isConnected {n : Nat} {G1 G2 : SimpleGraph n}
    (σ τ : Fin n → Fin n) (_hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j)
    (hAdj : ∀ u v, G1.adj u v = G2.adj (σ u) (σ v))
    (hConn : IsConnected G1) : IsConnected G2 := by
  refine ⟨hConn.1, fun u v => ?_⟩
  have hr := hConn.2 (τ u) (τ v)
  have hmap : ∀ a b, Reachable G1 a b → Reachable G2 (σ a) (σ b) := by
    intro a b hab
    induction hab with
    | refl => exact Reachable.refl _
    | step hadj _ ih =>
      rw [hAdj] at hadj
      exact Reachable.step hadj ih
  have := hmap _ _ hr
  rwa [hR u, hR v] at this

theorem iso_isCubic {n : Nat} {G1 G2 : SimpleGraph n}
    (σ τ : Fin n → Fin n) (hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j)
    (hAdj : ∀ u v, G1.adj u v = G2.adj (σ u) (σ v))
    (hCubic : IsCubic G1) : IsCubic G2 := by
  intro v
  have h1 := hCubic (τ v)
  rw [← h1]
  simp only [deg]
  have heq : (fun u => if G1.adj (τ v) u then 1 else 0) =
      (fun u => if G2.adj v (σ u) then 1 else 0) := by
    funext u; rw [hAdj, hR v]
  rw [heq]
  exact (sumFin_bijection σ τ hL hR (fun w => if G2.adj v w then 1 else 0)).symm

theorem iso_laplacian {n : Nat} {G1 G2 : SimpleGraph n}
    (σ τ : Fin n → Fin n) (hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j)
    (hAdj : ∀ u v, G1.adj u v = G2.adj (σ u) (σ v))
    (f : Fin n → Int) (v : Fin n) :
    laplacian G1 (fun u => f (σ u)) v = laplacian G2 f (σ v) := by
  simp only [laplacian]
  have heq : (fun u => if G1.adj v u then f (σ v) - f (σ u) else 0) =
      (fun u => if G2.adj (σ v) (σ u) then f (σ v) - f (σ u) else 0) := by
    funext u; rw [hAdj]
  rw [heq]
  exact sumFinInt_bijection σ τ hL hR (fun w => if G2.adj (σ v) w then f (σ v) - f w else 0)

theorem iso_hasPosRank {n : Nat} {G1 G2 : SimpleGraph n}
    (σ τ : Fin n → Fin n) (hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j)
    (hAdj : ∀ u v, G1.adj u v = G2.adj (σ u) (σ v))
    (D : Fin n → Int) (hPos : HasPosRank G1 (fun u => D (σ u))) :
    HasPosRank G2 D := by
  intro v
  obtain ⟨D', ⟨f, hf⟩, hEff', hv'⟩ := hPos (τ v)
  refine ⟨fun w => D' (τ w), ⟨fun w => f (τ w), fun w => ?_⟩, fun w => hEff' (τ w), ?_⟩
  · dsimp only
    have h1 : D' (τ w) = D (σ (τ w)) - laplacian G1 f (τ w) := hf (τ w)
    rw [hR w] at h1
    have h2 : laplacian G1 f (τ w) = laplacian G2 (fun x => f (τ x)) w := by
      have hsub : laplacian G1 (fun u => f (τ (σ u))) (τ w) = laplacian G2 (fun x => f (τ x)) (σ (τ w)) :=
        iso_laplacian σ τ hL hR hAdj (fun x => f (τ x)) (τ w)
      rw [hR w] at hsub
      have hfn : (fun u => f (τ (σ u))) = f := by funext u; rw [hL u]
      rwa [hfn] at hsub
    rw [h1, h2]
  · exact hv'

theorem iso_hasGon {n : Nat} {G1 G2 : SimpleGraph n}
    (σ τ : Fin n → Fin n) (hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j)
    (hAdj : ∀ u v, G1.adj u v = G2.adj (σ u) (σ v))
    {g : Nat} (hg : HasGon G1 g) : HasGon G2 g := by
  have hAdjInv : ∀ u v, G2.adj u v = G1.adj (τ u) (τ v) := by
    intro u v; rw [hAdj, hR u, hR v]
  constructor
  · obtain ⟨D, hE, hd, hp⟩ := hg.1
    refine ⟨fun w => D (τ w), fun w => hE (τ w), ?_, ?_⟩
    · simp only [divDeg]; rw [sumFinInt_bijection τ σ hR hL D]; exact hd
    · apply iso_hasPosRank σ τ hL hR hAdj (fun w => D (τ w))
      have hfn : (fun u => D (τ (σ u))) = D := by funext u; rw [hL u]
      rwa [hfn]
  · intro D hE hp
    have hp1 : HasPosRank G1 (fun u => D (σ u)) := by
      apply iso_hasPosRank τ σ hR hL hAdjInv (fun u => D (σ u))
      have hfn : (fun w => D (σ (τ w))) = D := by funext w; rw [hR w]
      rwa [hfn]
    have hd := hg.2 (fun u => D (σ u)) (fun u => hE (σ u)) hp1
    simp only [divDeg] at hd ⊢
    rwa [sumFinInt_bijection σ τ hL hR D] at hd

theorem iso_hasMfGon {n : Nat} {G1 G2 : SimpleGraph n}
    (σ τ : Fin n → Fin n) (hL : ∀ i, τ (σ i) = i) (hR : ∀ j, σ (τ j) = j)
    (hAdj : ∀ u v, G1.adj u v = G2.adj (σ u) (σ v))
    {m : Nat} (hm : HasMfGon G1 m) : HasMfGon G2 m := by
  have hAdjInv : ∀ u v, G2.adj u v = G1.adj (τ u) (τ v) := by
    intro u v; rw [hAdj, hR u, hR v]
  constructor
  · obtain ⟨D, hM, hd, hp⟩ := hm.1
    refine ⟨fun w => D (τ w), fun w => hM (τ w), ?_, ?_⟩
    · simp only [divDeg]; rw [sumFinInt_bijection τ σ hR hL D]; exact hd
    · apply iso_hasPosRank σ τ hL hR hAdj (fun w => D (τ w))
      have hfn : (fun u => D (τ (σ u))) = D := by funext u; rw [hL u]
      rwa [hfn]
  · intro D hM hp
    have hp1 : HasPosRank G1 (fun u => D (σ u)) := by
      apply iso_hasPosRank τ σ hR hL hAdjInv (fun u => D (σ u))
      have hfn : (fun w => D (σ (τ w))) = D := by funext w; rw [hR w]
      rwa [hfn]
    have hd := hm.2 (fun u => D (σ u)) (fun u => hM (σ u)) hp1
    simp only [divDeg] at hd ⊢
    rwa [sumFinInt_bijection σ τ hL hR D] at hd

/-! ### Dhar's Burning Algorithm & Pure-Kernel Soundness -/

/-- Out-degree of vertex `v` from subset `S` (number of neighbors of `v` outside `S`). -/
def outDeg {n : Nat} (G : SimpleGraph n) (S : Fin n → Bool) (v : Fin n) : Int :=
  sumFinInt n (fun u => if G.adj v u && !(S u) then 1 else 0)

/-- Maximum of a function on `Fin n` (given `0 < n`). -/
def maxFinAux : (k : Nat) → (Fin (k + 1) → Int) → Int
  | 0, f => f ⟨0, Nat.lt_succ_self 0⟩
  | k + 1, f =>
      let m := maxFinAux k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self (k + 1))⟩)
      let x := f ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
      if m ≤ x then x else m

theorem maxFinAux_ge {k : Nat} (f : Fin (k + 1) → Int) (i : Fin (k + 1)) :
    f i ≤ maxFinAux k f := by
  induction k with
  | zero =>
    have hi : i = ⟨0, Nat.lt_succ_self 0⟩ := Fin.ext (by omega)
    subst hi; exact Int.le_refl _
  | succ k' ih =>
    simp only [maxFinAux]
    by_cases h : i.val = k' + 1
    · have hi : i = ⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩ := Fin.ext h
      subst hi
      split <;> omega
    · have hlt : i.val < k' + 1 := by omega
      have hsub : f i ≤ maxFinAux k' (fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (k' + 1))⟩) :=
        ih (fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (k' + 1))⟩) ⟨i.val, hlt⟩
      split <;> omega

theorem maxFinAux_attained {k : Nat} (f : Fin (k + 1) → Int) :
    ∃ i : Fin (k + 1), f i = maxFinAux k f := by
  induction k with
  | zero => exact ⟨⟨0, Nat.lt_succ_self 0⟩, rfl⟩
  | succ k' ih =>
    simp only [maxFinAux]
    obtain ⟨j, hj⟩ := ih (fun j => f ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (k' + 1))⟩)
    split
    · exact ⟨⟨k' + 1, Nat.lt_succ_self (k' + 1)⟩, rfl⟩
    · exact ⟨⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self (k' + 1))⟩, hj⟩

/-- **Dhar's Fundamental Lemma:** if `D` is effective, `D q = 0`, and `D` is `q`-reduced
(every non-empty subset `S ⊆ V \ {q}` has a vertex `v ∈ S` with `D v < outDeg G S v`),
then `D` does NOT have positive rank. -/
theorem not_posRank_of_qReduced {n : Nat} (G : SimpleGraph n) (D : Fin n → Int) (q : Fin n)
    (hZero : D q = 0)
    (hRed : ∀ S : Fin n → Bool, S q = false → (∃ v, S v = true) →
      ∃ v : Fin n, S v = true ∧ D v < outDeg G S v) :
    ¬ HasPosRank G D := by
  intro hPos
  obtain ⟨D', ⟨f, hf⟩, hEff', hq'⟩ := hPos q
  cases n with
  | zero => exact Fin.elim0 q
  | succ k =>
    let M := maxFinAux k f
    let S : Fin (k + 1) → Bool := fun v => decide (f v = M)
    have hMge : ∀ v, f v ≤ M := maxFinAux_ge f
    by_cases hSq : S q = true
    · have hfq : f q = M := of_decide_eq_true hSq
      have hLq : 0 ≤ laplacian G f q := by
        simp only [laplacian]
        apply sumFinInt_nonneg
        intro u
        split
        · have := hMge u; omega
        · exact Int.le_refl 0
      have := hf q
      omega
    · have hSqF : S q = false := by
        cases h : S q
        · rfl
        · exact absurd h hSq
      obtain ⟨v0, hv0⟩ := maxFinAux_attained f
      have hNonempty : ∃ v, S v = true := ⟨v0, decide_eq_true hv0⟩
      obtain ⟨v, hSv, hvlt⟩ := hRed S hSqF hNonempty
      have hfv : f v = M := of_decide_eq_true hSv
      have hLv : outDeg G S v ≤ laplacian G f v := by
        simp only [outDeg, laplacian]
        apply sumFinInt_le_of_le
        intro u
        by_cases hadj : G.adj v u = true
        · by_cases hSu : S u = true
          · have hfu : f u = M := of_decide_eq_true hSu
            simp [hadj, hSu, hfv, hfu]
          · have hSuF : S u = false := by cases h : S u <;> simp_all
            have hfu_ne : f u ≠ M := by
              intro heq
              have hdec : S u = true := decide_eq_true heq
              rw [hdec] at hSuF; cases hSuF
            have hfu_le := hMge u
            simp only [hadj, hSuF, Bool.not_false, Bool.and_true, ite_true]
            omega
        · have hadjF : G.adj v u = false := by cases h : G.adj v u <;> simp_all
          simp [hadjF]
      have hDv' := hEff' v
      have hEqv := hf v
      omega

/-- One step of greedy Dhar burning: mark every vertex whose number of already-burnt
neighbors strictly exceeds `D v`. -/
def dharBurnStep {n : Nat} (G : SimpleGraph n) (D : Fin n → Int)
    (burnt : Fin n → Bool) : Fin n → Bool :=
  fun v => burnt v || decide (D v < sumFinInt n (fun u => if G.adj v u && burnt u then 1 else 0))

/-- Iterate greedy Dhar burning `steps` times starting from `{q}`. -/
def dharBurnIter {n : Nat} (G : SimpleGraph n) (D : Fin n → Int)
    (q : Fin n) : Nat → (Fin n → Bool)
  | 0 => fun v => decide (v = q)
  | s + 1 => dharBurnStep G D (dharBurnIter G D q s)

/-- Soundness of greedy Dhar burning: if iterating `dharBurnStep` from `{q}` burns all vertices,
then `D` is `q`-reduced (and hence if `D q = 0`, `¬ HasPosRank G D`). -/
theorem dharBurnIter_qReduced {n : Nat} (G : SimpleGraph n) (D : Fin n → Int) (q : Fin n)
    (steps : Nat) (hAll : ∀ v : Fin n, dharBurnIter G D q steps v = true) :
    ∀ S : Fin n → Bool, S q = false → (∃ v, S v = true) →
      ∃ v : Fin n, S v = true ∧ D v < outDeg G S v := by
  intro S hSq hNonempty
  -- Induction on steps: prove that if some vertex of S is burnt at step s, then some vertex of S satisfies D v < outDeg G S v
  suffices h : ∀ s : Nat, (∃ v : Fin n, S v = true ∧ dharBurnIter G D q s v = true) →
      ∃ v : Fin n, S v = true ∧ D v < outDeg G S v by
    obtain ⟨v0, hv0⟩ := hNonempty
    exact h steps ⟨v0, hv0, hAll v0⟩
  intro s
  induction s with
  | zero =>
    rintro ⟨v, hSv, hbv⟩
    have hvq : v = q := of_decide_eq_true hbv
    subst hvq
    rw [hSq] at hSv; cases hSv
  | succ s' ih =>
    rintro ⟨v, hSv, hbv⟩
    by_cases hprev : ∃ w : Fin n, S w = true ∧ dharBurnIter G D q s' w = true
    · exact ih hprev
    · -- No vertex of S was burnt at step s', so every burnt vertex at step s' is outside S!
      have hdisj : ∀ u : Fin n, dharBurnIter G D q s' u = true → S u = false := by
        intro u hbu
        cases hSu : S u
        · rfl
        · exfalso; exact hprev ⟨u, hSu, hbu⟩
      have hbv0 : dharBurnIter G D q s' v = false := by
        cases hb : dharBurnIter G D q s' v
        · rfl
        · exfalso; exact hprev ⟨v, hSv, hb⟩
      simp only [dharBurnIter, dharBurnStep, hbv0, Bool.false_or] at hbv
      have hlt : D v < sumFinInt n (fun u => if G.adj v u && dharBurnIter G D q s' u then 1 else 0) :=
        of_decide_eq_true hbv
      have hle : sumFinInt n (fun u => if G.adj v u && dharBurnIter G D q s' u then 1 else 0) ≤
          outDeg G S v := by
        simp only [outDeg]
        apply sumFinInt_le_of_le
        intro u
        cases hadj : G.adj v u <;> cases hbu : dharBurnIter G D q s' u
        · simp
        · simp
        · cases S u <;> simp
        · rw [hdisj u hbu]; simp
      exact ⟨v, hSv, Int.lt_of_lt_of_le hlt hle⟩

/-- One step of greedy Dhar `q`-reduction: burn from `q`; if all burn, return `true` (certified
non-positive rank); otherwise fire the unburnt set `S = V \ burnt` and continue if `D' q = 0`. -/
def dharCheckAux {n : Nat} (G : SimpleGraph n) (q : Fin n) :
    Nat → (Fin n → Int) → Bool
  | 0, _ => false
  | fuel + 1, D =>
      if D q == 0 then
        let burnt := dharBurnIter G D q n
        if (List.finRange n).all (fun v => burnt v) then
          true
        else
          let S : Fin n → Bool := fun v => !(burnt v)
          let D' : Fin n → Int := fun v => D v - laplacian G (subsetIndicator S) v
          dharCheckAux G q fuel D'
      else
        false

/-- **Soundness of Multi-Step Dhar Reduction (`dharCheckAux`):** if `dharCheckAux G q fuel D = true`,
then `D` does NOT have positive rank in `G`. -/
theorem dharCheckAux_sound {n : Nat} (G : SimpleGraph n) (q : Fin n) (fuel : Nat)
    (D : Fin n → Int) (h : dharCheckAux G q fuel D = true) :
    ¬ HasPosRank G D := by
  induction fuel generalizing D with
  | zero => cases h
  | succ fuel' ih =>
    unfold dharCheckAux at h
    cases hzq : (D q == 0)
    · simp [hzq] at h
    · simp only [hzq, ↓reduceIte] at h
      have hZero : D q = 0 := beq_iff_eq.mp hzq
      cases hall : (List.finRange n).all (fun v => dharBurnIter G D q n v)
      · simp only [hall, Bool.false_eq_true, ↓reduceIte] at h
        let S : Fin n → Bool := fun v => !(dharBurnIter G D q n v)
        let D' : Fin n → Int := fun v => D v - laplacian G (subsetIndicator S) v
        have hEq : LinEquiv G D D' := linEquiv_fireSubset G S D D' (fun _ => rfl)
        have hnot' : ¬ HasPosRank G D' := ih D' h
        intro hPos
        exact hnot' ((hEq.hasPosRank_iff).mp hPos)
      · have hAll : ∀ v : Fin n, dharBurnIter G D q n v = true := by
          intro v
          exact List.all_eq_true.mp hall v (List.mem_finRange v)
        exact not_posRank_of_qReduced G D q hZero (dharBurnIter_qReduced G D q n hAll)

/-- Fast list-based Dhar reduction verifier: same logic as `dharCheckAux` using `List` adjacency
for fast pure-kernel evaluation. -/
def fastDharStep (n : Nat) (adjL : Fin n → List (Fin n)) (D : Fin n → Int)
    (burnt : Fin n → Bool) : Fin n → Bool :=
  fun v => burnt v || decide (D v < ((adjL v).filter burnt).length)

/-- Explicit firing-script positive-rank witness: given `D` and for each `v` a script `f_v`,
if `D - L(f_v)` is effective with chip at `v`, then `HasPosRank G D`. -/
theorem hasPosRank_of_scripts {n : Nat} (G : SimpleGraph n) (D : Fin n → Int)
    (scripts : Fin n → Fin n → Int)
    (hEff : ∀ v u : Fin n, 0 ≤ D u - laplacian G (scripts v) u)
    (hCov : ∀ v : Fin n, 1 ≤ D v - laplacian G (scripts v) v) :
    HasPosRank G D := by
  intro v
  exact ⟨fun u => D u - laplacian G (scripts v) u, ⟨scripts v, fun _ => rfl⟩, hEff v, hCov v⟩

end CubicGonalityGap45
