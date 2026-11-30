/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

/-!
# Frozen Statement Specification for `CubicGonalityGap45`

Zero-Mathlib pure core Lean 4 specification (zero imports from `CubicGonalityGap45.*`,
zero truncating `Nat` subtraction, zero division or modulo, zero `Classical.choose`)
covering all six main theorems settling Dean–Everett–Morrison (*Electron. J. Graph Theory
Appl.* 11(2), 2023, 357–380, Section 5.4; `arXiv:2107.12955v1`, p. 15, Question 5.9)
and establishing the complete order characterization of simple connected cubic graphs
with `gon(G) = 4 < 5 = mfgon(G)` (and `gon(G) < mfgon(G)`).
-/

@[expose] public section

namespace CubicGonalityGap45

/-! ### Finite Sums, Simple Graphs, Regularity, and Connectivity -/

/-- Finite sum of `f : Fin k → Nat` (defined recursively without `Nat.sub`). -/
def sumFin : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k + 1, f =>
      f ⟨k, Nat.lt_succ_self k⟩ +
        sumFin k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

/-- Finite sum of `f : Fin k → Int` (defined recursively without `Nat.sub`). -/
def sumFinInt : (k : Nat) → (Fin k → Int) → Int
  | 0, _ => 0
  | k + 1, f =>
      f ⟨k, Nat.lt_succ_self k⟩ +
        sumFinInt k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

/-- A finite simple undirected graph on vertex set `Fin n`. -/
structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v : Fin n, adj u v = adj v u
  loopless : ∀ v : Fin n, adj v v = false

/-- Degree of vertex `v` in `G`. -/
def deg {n : Nat} (G : SimpleGraph n) (v : Fin n) : Nat :=
  sumFin n (fun u => if G.adj v u then 1 else 0)

/-- `G` is 3-regular (cubic): every vertex has degree `3`. -/
def IsCubic {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ v : Fin n, deg G v = 3

/-- Reachability (reflexive-transitive closure of adjacency) in `G`. -/
inductive Reachable {n : Nat} (G : SimpleGraph n) : Fin n → Fin n → Prop where
  | refl (v : Fin n) : Reachable G v v
  | step {u w v : Fin n} : G.adj u w = true → Reachable G w v → Reachable G u v

/-- `G` is connected: non-empty vertex set and every pair of vertices is mutually reachable. -/
def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  0 < n ∧ ∀ u v : Fin n, Reachable G u v

/-! ### Chip-Firing, Divisors, Rank, Gonality, and Multiplicity-Free Gonality -/

/-- Total degree (chip count) of a divisor `D : Fin n → Int`. -/
def divDeg {n : Nat} (D : Fin n → Int) : Int :=
  sumFinInt n D

/-- `D` is effective: every vertex holds at least `0` chips. -/
def IsEffective {n : Nat} (D : Fin n → Int) : Prop :=
  ∀ v : Fin n, 0 ≤ D v

/-- `D` is multiplicity-free (0/1): every vertex holds `0` or `1` chip. -/
def IsMultFree {n : Nat} (D : Fin n → Int) : Prop :=
  ∀ v : Fin n, D v = 0 ∨ D v = 1

/-- Graph Laplacian action `(L f)(v) = ∑_{u ~ v} (f(v) - f(u))`. -/
def laplacian {n : Nat} (G : SimpleGraph n) (f : Fin n → Int) (v : Fin n) : Int :=
  sumFinInt n (fun u => if G.adj v u then f v - f u else 0)

/-- Linear equivalence of divisors: `D' = D - L f` for some firing script `f : Fin n → Int`. -/
def LinEquiv {n : Nat} (G : SimpleGraph n) (D D' : Fin n → Int) : Prop :=
  ∃ f : Fin n → Int, ∀ v : Fin n, D' v = D v - laplacian G f v

/-- Baker–Norine positive rank (`r(D) ≥ 1`): for every vertex `v`, `D` is linearly
equivalent to an effective divisor placing at least one chip on `v`. -/
def HasPosRank {n : Nat} (G : SimpleGraph n) (D : Fin n → Int) : Prop :=
  ∀ v : Fin n, ∃ D' : Fin n → Int, LinEquiv G D D' ∧ IsEffective D' ∧ 1 ≤ D' v

/-- Divisorial gonality `gon(G) = g`: minimum degree of an effective positive-rank divisor. -/
def HasGon {n : Nat} (G : SimpleGraph n) (g : Nat) : Prop :=
  (∃ D : Fin n → Int, IsEffective D ∧ divDeg D = (g : Int) ∧ HasPosRank G D) ∧
  (∀ D : Fin n → Int, IsEffective D → HasPosRank G D → (g : Int) ≤ divDeg D)

/-- Multiplicity-free gonality `mfgon(G) = m`: minimum degree of a multiplicity-free (0/1)
positive-rank divisor. -/
def HasMfGon {n : Nat} (G : SimpleGraph n) (m : Nat) : Prop :=
  (∃ D : Fin n → Int, IsMultFree D ∧ divDeg D = (m : Int) ∧ HasPosRank G D) ∧
  (∀ D : Fin n → Int, IsMultFree D → HasPosRank G D → (m : Int) ≤ divDeg D)

/-! ### Explicit Diamond-Chain Graph Families `graphW t` and `graphX t` -/

/-- Bounded Boolean existential over `{0, 1, ..., k - 1}` (no `Nat.sub`). -/
def anyBelow : Nat → (Nat → Bool) → Bool
  | 0, _ => false
  | k + 1, p => p k || anyBelow k p

/-- Symmetric irreflexive closure of a directed edge predicate on `Nat`. -/
def symIrrefl (raw : Nat → Nat → Bool) (u v : Nat) : Bool :=
  if u = v then false else (raw u v || raw v u)

/-- Directed adjacency of a chain of `k` diamonds attached in series from port `p` to
port `q`, with diamond `i` (`0 ≤ i < k`) occupying vertices
`a_i = base + 4*i`, `x_i = base + 4*i + 1`, `y_i = base + 4*i + 2`, `b_i = base + 4*i + 3`.
For `k = 0`, adds the single direct edge `p — q`. -/
def diamondChainRaw (base p q : Nat) : Nat → Nat → Nat → Bool
  | 0, u, v => u == p && v == q
  | k + 1, u, v =>
      (u == p && v == base) ||
      (u == base + 4 * k + 3 && v == q) ||
      anyBelow (k + 1) (fun i =>
        let a := base + 4 * i
        (u == a && v == a + 1) ||
        (u == a && v == a + 2) ||
        (u == a + 1 && v == a + 2) ||
        (u == a + 1 && v == a + 3) ||
        (u == a + 2 && v == a + 3)) ||
      anyBelow k (fun i =>
        u == base + 4 * i + 3 && v == base + 4 * (i + 1))

/-- Directed adjacency of the 8-vertex core `H_W` (vertices `0..7`, ports `p = 2`, `q = 0`). -/
def coreWRaw (u v : Nat) : Bool :=
  (u == 0 && v == 3) || (u == 0 && v == 5) || (u == 3 && v == 5) ||
  (u == 1 && v == 4) || (u == 1 && v == 7) || (u == 4 && v == 7) ||
  (u == 1 && v == 5) || (u == 2 && v == 6) || (u == 2 && v == 7) ||
  (u == 3 && v == 6) || (u == 4 && v == 6)

/-- Directed adjacency of the 14-vertex core `H_X` (vertices `0..13`, ports `p = 2`, `q = 13`). -/
def coreXRaw (u v : Nat) : Bool :=
  (u == 0 && v == 6) || (u == 1 && v == 7) || (u == 2 && v == 7) ||
  (u == 3 && v == 8) || (u == 4 && v == 8) || (u == 5 && v == 8) ||
  (u == 3 && v == 9) || (u == 4 && v == 9) || (u == 5 && v == 9) ||
  (u == 1 && v == 10) || (u == 3 && v == 10) || (u == 4 && v == 10) ||
  (u == 0 && v == 11) || (u == 1 && v == 11) || (u == 7 && v == 11) ||
  (u == 2 && v == 12) || (u == 5 && v == 12) || (u == 6 && v == 12) ||
  (u == 0 && v == 13) || (u == 6 && v == 13)

/-- Build a `SimpleGraph n` from a directed edge predicate `raw` on `Nat` via symmetric
irreflexive closure. -/
def mkSimpleGraph (n : Nat) (raw : Nat → Nat → Bool) : SimpleGraph n where
  adj u v := symIrrefl raw u.val v.val
  symm u v :=
    dite (u.val = v.val)
      (fun h => Eq.trans (ite_eq_left h) (Eq.symm (ite_eq_left h.symm)))
      (fun h => Eq.trans (ite_eq_right h)
        (Eq.trans (Bool.or_comm (raw u.val v.val) (raw v.val u.val))
          (Eq.symm (ite_eq_right (fun hv => h hv.symm)))))
  loopless _v := ite_eq_left rfl

/-- The diamond-chain graph `W_t` on `12 + 4 * t` vertices (`k = t + 1` diamonds attached
between ports `2` and `0` of `H_W`). `graphW 0` is the 12-vertex witness `W`. -/
def graphW (t : Nat) : SimpleGraph (12 + 4 * t) :=
  mkSimpleGraph (12 + 4 * t) (fun a b => coreWRaw a b || diamondChainRaw 8 2 0 (t + 1) a b)

/-- The diamond-chain graph `X_t` on `14 + 4 * t` vertices (`k = t` diamonds attached
between ports `2` and `13` of `H_X`). `graphX 0` is the 14-vertex witness `H_X + (2,13)`. -/
def graphX (t : Nat) : SimpleGraph (14 + 4 * t) :=
  mkSimpleGraph (14 + 4 * t) (fun a b => coreXRaw a b || diamondChainRaw 14 2 13 t a b)

/-! ### Main Theorem Statements (Frozen Specification) -/

/-- **Claim 1:** The 12-vertex witness `W = graphW 0` is connected and 3-regular,
with `gon(W) = 4` and `mfgon(W) = 5` (answering Dean–Everett–Morrison Question 5.9). -/
theorem claim1_witness_W :
    IsConnected (graphW 0) ∧ IsCubic (graphW 0) ∧
    HasGon (graphW 0) 4 ∧ HasMfGon (graphW 0) 5 := by
  sorry

/-- **Claim 2:** For every `t : Nat`, `graphW t` on `12 + 4 * t` vertices is connected and
3-regular, with `gon(graphW t) = 4` and `mfgon(graphW t) = 5`. -/
theorem claim2_family_W (t : Nat) :
    IsConnected (graphW t) ∧ IsCubic (graphW t) ∧
    HasGon (graphW t) 4 ∧ HasMfGon (graphW t) 5 := by
  sorry

/-- **Claim 3:** For every `t : Nat`, `graphX t` on `14 + 4 * t` vertices is connected and
3-regular, with `gon(graphX t) = 4` and `mfgon(graphX t) = 5`. -/
theorem claim3_family_X (t : Nat) :
    IsConnected (graphX t) ∧ IsCubic (graphX t) ∧
    HasGon (graphX t) 4 ∧ HasMfGon (graphX t) 5 := by
  sorry

/-- **Claim 4:** Every connected simple 3-regular graph on fewer than `12` vertices has
`gon(G) = mfgon(G) ≤ 4` (hence no gap `gon(G) < mfgon(G)` occurs below `12` vertices). -/
theorem claim4_no_gap_below_12 (n : Nat) (hn : n < 12) (G : SimpleGraph n)
    (hConn : IsConnected G) (hCubic : IsCubic G) :
    ∃ g : Nat, g ≤ 4 ∧ HasGon G g ∧ HasMfGon G g := by
  sorry

/-- **Claim 5:** A simple connected 3-regular graph on `n` vertices with `gon(G) = 4` and
`mfgon(G) = 5` exists if and only if `n` is even and `12 ≤ n`. -/
theorem claim5_order_char_4_5 (n : Nat) :
    (∃ G : SimpleGraph n, IsConnected G ∧ IsCubic G ∧ HasGon G 4 ∧ HasMfGon G 5) ↔
      (∃ m : Nat, n = 2 * m ∧ 12 ≤ n) := by
  sorry

/-- **Claim 6:** A simple connected 3-regular graph on `n` vertices with `gon(G) < mfgon(G)`
exists if and only if `n` is even and `12 ≤ n`. -/
theorem claim6_order_char_any_gap (n : Nat) :
    (∃ G : SimpleGraph n, IsConnected G ∧ IsCubic G ∧
      ∃ g m : Nat, HasGon G g ∧ HasMfGon G m ∧ g < m) ↔
      (∃ m : Nat, n = 2 * m ∧ 12 ≤ n) := by
  sorry

end CubicGonalityGap45
