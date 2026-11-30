/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubicGonalityGap45.SmallChains

/-!
# Exhaustive Non-Existence of Gonality Gaps for Connected Cubic Graphs of Order `n < 12`

This module proves **Claim 4 (`small_cubic_no_gap`)** completely inside the Lean 4 kernel
(zero Mathlib, zero `sorry`, zero `native_decide`):

> Every connected simple cubic graph `G` on `n < 12` vertices has `gon(G) = mfgon(G) ≤ 4`.

### Proof Architecture
1. **Even Order & Lower Bound:** By `cubic_even_order` and `connected_cubic_ge_4` (`CoreTheory`),
   every connected simple cubic graph on `n < 12` vertices has `n ∈ {4, 6, 8, 10}`.
2. **Constructive `S_3`-Broken BFS Relabeling (`exists_bfs_canonical`):**
   Given any connected cubic graph `G` on `n ≥ 4` vertices, relabel vertex `0` to `0`,
   its three neighbors to `{1, 2, 3}` ordered into one of the four `S_3`-canonical induced
   edge configurations (`∅`, `{(1,2)}`, `{(1,2),(2,3)}`, `{(1,2),(1,3),(2,3)}`), and assign
   all remaining vertices `4, …, n - 1` in breadth-first discovery order.
3. **Complete DFS Enumeration (`enumCubic_complete`):**
   Every graph in `S_3`-broken BFS form appears as an edge-list leaf of `enumCubic n`
   (`1`, `2`, `33`, and `483` leaves for `n = 4, 6, 8, 10`, respectively).
4. **Pure-Kernel Isomorphism & Dhar Certification (`cert_n4`, `cert_n6`, `cert_n8`, `cert_n10`):**
   - Every leaf of `enumCubic n` is verified by `decide` to be isomorphic (via an explicit
     bijection) to one of the `1 + 2 + 5 + 19 = 27` canonical connected cubic graphs.
   - Each of the `27` canonical graphs is certified by `decide` using `dharReachQ` (for a
     multiplicity-free witness of degree `g ∈ {3, 4}`) and `killAnyRoot` (ruling out all
     effective divisors of degree `g - 1` placing a chip on vertex `0`).
-/

public section

namespace CubicGonalityGap45

/-! ### Part 1: Canonical Graph Specs & Pure-Kernel Zero-Gap Certification -/

/-- Specification of one canonical cubic graph together with its multiplicity-free witness
divisor of degree `g ∈ {3, 4}` (`w3 = n` when `g = 3`) and killer root list. -/
structure CanonSpec where
  adjL : List AdjEntry
  g : Nat
  w0 : Nat
  w1 : Nat
  w2 : Nat
  w3 : Nat
  roots : List (Nat × Nat)

/-- Adjacency lookup in a canonical `List AdjEntry` ordered by vertex `0..n-1`. -/
def adjHasEdge (adjL : List AdjEntry) (u v : Nat) : Bool :=
  match adjL[u]? with
  | some (_, _, u1, _, u2, _, u3, _) => v == u1 || v == u2 || v == u3
  | none => false

/-- Pure-Boolean check that `adjL` defines a simple (irreflexive, symmetric) graph on `n`. -/
def checkSimpleAdj (n : Nat) (adjL : List AdjEntry) : Bool :=
  allNatBelow n (fun u =>
    !(adjHasEdge adjL u u) &&
    allNatBelow n (fun v => adjHasEdge adjL u v == adjHasEdge adjL v u))

/-- Build a `SimpleGraph n` directly from a validated `List AdjEntry`. -/
def graphOfAdj (n : Nat) (adjL : List AdjEntry) (hS : checkSimpleAdj n adjL = true) :
    SimpleGraph n where
  adj u v := adjHasEdge adjL u.val v.val
  symm u v := by
    have hu := Bool.and_eq_true _ _ |>.mp (allNatBelow_iff.mp hS u.val u.isLt)
    exact beq_iff_eq.mp (allNatBelow_iff.mp hu.2 v.val v.isLt)
  loopless v := by
    have hv := Bool.and_eq_true _ _ |>.mp (allNatBelow_iff.mp hS v.val v.isLt)
    have hnot := hv.1
    cases h : adjHasEdge adjL v.val v.val
    · rfl
    · rw [h] at hnot; cases hnot

/-- Pure-Boolean check of an `AdjEntry` list against `adjHasEdge` (proves `AdjListValid`). -/
def checkAdjEntriesAux (n : Nat) (adjL : List AdjEntry) : Nat → List AdjEntry → Bool
  | _, [] => true
  | k, (v, pv, u1, p1, u2, p2, u3, p3) :: rest =>
      v == k && v < n && pv == 2 ^ v && u1 < u2 && u2 < u3 && u3 < n &&
      p1 == 2 ^ u1 && p2 == 2 ^ u2 && p3 == 2 ^ u3 &&
      allNatBelow n (fun w => adjHasEdge adjL v w == (w == u1 || w == u2 || w == u3)) &&
      checkAdjEntriesAux n adjL (k + 1) rest

theorem checkAdjEntriesAux_sound {n : Nat} (adjL : List AdjEntry)
    (hS : checkSimpleAdj n adjL = true) :
    ∀ k L, checkAdjEntriesAux n adjL k L = true →
      checkAdjListAux (graphOfAdj n adjL hS) k L = true := by
  intro k L
  induction L generalizing k with
  | nil => intro _; rfl
  | cons e rest ih =>
    rcases e with ⟨v, pv, u1, p1, u2, p2, u3, p3⟩
    intro h
    simp only [checkAdjEntriesAux, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hvlt⟩, hpv⟩, h12⟩, h23⟩, h3n⟩, hp1⟩, hp2⟩, hp3⟩, hall⟩, hrest⟩ := h
    simp only [checkAdjListAux, Bool.and_eq_true]
    refine ⟨?_, ih (k + 1) hrest⟩
    simp only [checkEntry, Bool.and_eq_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hv, hpv⟩, h12⟩, h23⟩, h3n⟩, hp1⟩, hp2⟩, hp3⟩, ?_⟩
    have hv' : v < n := of_decide_eq_true hvlt
    rw [dite_eq_left hv']
    exact allNatBelow_iff.mpr fun w hw => by
      rw [dite_eq_left hw]
      exact allNatBelow_iff.mp hall w hw

/-- Pure-Boolean verifier that a canonical cubic graph `c` has `gon = mfgon = c.g ≤ 4`. -/
def checkCanon (n : Nat) (c : CanonSpec) : Bool :=
  let allMask := 2 ^ n - 1
  checkSimpleAdj n c.adjL &&
  c.adjL.length == n &&
  checkAdjEntriesAux n c.adjL 0 c.adjL &&
  c.roots.all (fun (q, pq) => q < n && pq == 2 ^ q) &&
  c.w0 < c.w1 && c.w1 < c.w2 && c.w2 < c.w3 &&
  ((c.g == 3 && c.w3 == n) || (c.g == 4 && c.w3 < n)) &&
  allNatBelow n (fun q => dharReachQ c.adjL n allMask q (2 ^ q) 12 c.w0 c.w1 c.w2 c.w3) &&
  (if c.g == 3 then
     allNatBelow n (fun u => killAnyRoot c.adjL n allMask c.roots 6 0 u n n)
   else
     allNatBelow n (fun v => allNatBelow (v + 1) (fun u => killAnyRoot c.adjL n allMask c.roots 6 0 u v n)))

private theorem divDeg_listCount {n : Nat} (L : List (Fin n)) :
    divDeg (fun v => listCountInt v L) = (L.length : Int) := by
  induction L with
  | nil =>
    simp only [divDeg, listCountInt, List.length_nil]
    exact sumFinInt_zero n
  | cons x xs ih =>
    simp only [divDeg, listCountInt, List.length_cons] at ih ⊢
    rw [sumFinInt_add, sumFinInt_single, ih]; omega

private theorem posRank_lift_deg {n : Nat} (hn : 0 < n) (G : SimpleGraph n) (k : Nat)
    {D : Fin n → Int} (hEff : IsEffective D) (hPos : HasPosRank G D) (hle : divDeg D ≤ (k : Int)) :
    ∃ E : Fin n → Int, IsEffective E ∧ divDeg E = (k : Int) ∧ HasPosRank G E := by
  let diff : Int := (k : Int) - divDeg D
  let A : Fin n → Int := fun v => if v = ⟨0, hn⟩ then diff else 0
  have hEffA : IsEffective A := fun v => by dsimp only [A]; by_cases h : v = ⟨0, hn⟩ <;> simp [h]; omega
  refine ⟨fun v => D v + A v, fun v => by dsimp only; have := hEff v; have := hEffA v; omega, ?_, hPos.add_effective hEffA⟩
  have hsum : divDeg (fun v => D v + A v) = divDeg D + diff := by
    unfold divDeg; rw [sumFinInt_add]; dsimp only [A]; rw [sumFinInt_single]
  dsimp only [diff] at hsum; omega

private theorem cast_beq_fin {n : Nat} (v a : Fin n) :
    Int.ofNat (if (v.val == a.val) = true then 1 else 0) = (if v = a then (1 : Int) else 0) := by
  by_cases h : v = a
  · subst h; simp
  · rw [beq_false_of_ne (fun he => h (Fin.ext he)), ite_eq_right h]; rfl

private theorem div4_eq_listCount3 {n : Nat} (a b c : Fin n) :
    div4 n a.val b.val c.val n = fun v => listCountInt v [a, b, c] := by
  funext v
  unfold div4 cnt4
  simp only [listCountInt, Int.add_zero, beq_false_of_ne (by omega : v.val ≠ n), Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero, Int.natCast_add]
  have ha := cast_beq_fin v a
  have hb := cast_beq_fin v b
  have hc := cast_beq_fin v c
  change Int.ofNat (if (v.val == a.val) = true then 1 else 0) +
      Int.ofNat (if (v.val == b.val) = true then 1 else 0) +
      Int.ofNat (if (v.val == c.val) = true then 1 else 0) = _
  rw [ha, hb, hc]; omega

private theorem div4_eq_listCount2 {n : Nat} (a b : Fin n) :
    div4 n a.val b.val n n = fun v => listCountInt v [a, b] := by
  funext v
  unfold div4 cnt4
  simp only [listCountInt, Int.add_zero, beq_false_of_ne (by omega : v.val ≠ n), Bool.false_eq_true,
    ↓reduceIte, Nat.add_zero, Int.natCast_add]
  have ha := cast_beq_fin v a
  have hb := cast_beq_fin v b
  change Int.ofNat (if (v.val == a.val) = true then 1 else 0) +
      Int.ofNat (if (v.val == b.val) = true then 1 else 0) = _
  rw [ha, hb]

theorem checkCanon_sound {n : Nat} (hn : 0 < n) (c : CanonSpec) (hc : checkCanon n c = true) :
    ∃ (hS : checkSimpleAdj n c.adjL = true),
      AdjListValid (graphOfAdj n c.adjL hS) c.adjL = true ∧
      c.g ≤ 4 ∧ HasGon (graphOfAdj n c.adjL hS) c.g ∧ HasMfGon (graphOfAdj n c.adjL hS) c.g := by
  unfold checkCanon at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hS, hLen⟩, hEntries⟩, hRootsB⟩, hw01⟩, hw12⟩, hw23⟩, hCase⟩, hReach⟩, hKill⟩ := hc
  refine ⟨hS, ?_⟩
  let G := graphOfAdj n c.adjL hS
  have hVal : AdjListValid G c.adjL = true := by
    unfold AdjListValid; rw [Bool.and_eq_true]
    exact ⟨hLen, checkAdjEntriesAux_sound c.adjL hS 0 c.adjL hEntries⟩
  refine ⟨hVal, ?_⟩
  have hRoots : ∀ p ∈ c.roots, p.1 < n ∧ p.2 = 2 ^ p.1 := by
    intro ⟨q, pq⟩ hm
    have h := List.all_eq_true.mp hRootsB (q, pq) hm
    simp only [Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1, beq_iff_eq.mp h.2⟩
  have h01 : c.w0 < c.w1 := of_decide_eq_true hw01
  have h12 : c.w1 < c.w2 := of_decide_eq_true hw12
  have h23 : c.w2 < c.w3 := of_decide_eq_true hw23
  have hPosWit : HasPosRank G (div4 n c.w0 c.w1 c.w2 c.w3) := fun q =>
    dharReachQ_sound G c.adjL hVal q.val q.isLt 12 c.w0 c.w1 c.w2 c.w3
      (allNatBelow_iff.mp hReach q.val q.isLt)
  have hMFWit : IsMultFree (div4 n c.w0 c.w1 c.w2 c.w3) := by
    intro v
    unfold div4 cnt4
    by_cases h0 : v.val = c.w0
    · rw [beq_iff_eq.mpr h0, beq_false_of_ne (by omega), beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; right; rfl
    · rw [beq_false_of_ne h0]
      by_cases h1 : v.val = c.w1
      · rw [beq_iff_eq.mpr h1, beq_false_of_ne (by omega), beq_false_of_ne (by omega)]; right; rfl
      · rw [beq_false_of_ne h1]
        by_cases h2 : v.val = c.w2
        · rw [beq_iff_eq.mpr h2, beq_false_of_ne (by omega)]; right; rfl
        · rw [beq_false_of_ne h2]
          by_cases h3 : v.val = c.w3
          · rw [beq_iff_eq.mpr h3]; right; rfl
          · rw [beq_false_of_ne h3]; left; rfl
  rcases Bool.or_eq_true _ _ |>.mp hCase with h3 | h4
  · simp only [Bool.and_eq_true] at h3
    have hg3 : c.g = 3 := beq_iff_eq.mp h3.1
    have hw3 : c.w3 = n := beq_iff_eq.mp h3.2
    have hDegW : divDeg (div4 n c.w0 c.w1 c.w2 c.w3) = (c.g : Int) := by
      rw [hw3, div4_eq_listCount3 ⟨c.w0, by omega⟩ ⟨c.w1, by omega⟩ ⟨c.w2, by omega⟩, divDeg_listCount, hg3]; rfl
    have hKill3 : ∀ u : Nat, u < n → ¬ HasPosRank G (div4 n 0 u n n) := by
      intro u hu
      rw [hg3] at hKill; simp only [beq_self_eq_true, ↓reduceIte] at hKill
      exact killAnyRoot_sound G c.adjL hVal c.roots hRoots 6 0 u n n (allNatBelow_iff.mp hKill u hu)
    have hMin : ∀ D : Fin n → Int, IsEffective D → HasPosRank G D → (c.g : Int) ≤ divDeg D := by
      intro D hEff hPos
      apply Classical.byContradiction; intro hlt
      have hle2 : divDeg D ≤ 2 := by omega
      obtain ⟨D2, hEff2, hDeg2, hPos2⟩ := posRank_lift_deg hn G 2 hEff hPos hle2
      obtain ⟨E, hEq, hEffE, hE0⟩ := hPos2 ⟨0, hn⟩
      have hDegE : divDeg E = 2 := by have := hEq.divDeg_eq; omega
      have hPosE : HasPosRank G E := hEq.hasPosRank_iff.mp hPos2
      obtain ⟨hEff', hDeg'⟩ := effective_sub_chip hEffE hE0
      obtain ⟨L, hlenL, hL⟩ := effective_eq_listCount 1 _ hEff' (by omega)
      match L, hlenL with
      | [u], _ =>
        have hEeq : E = div4 n 0 u.val n n := by
          rw [div4_eq_listCount2 ⟨0, hn⟩ u]
          funext v; have hv := hL v; simp only [chip, listCountInt] at hv ⊢; omega
        rw [hEeq] at hPosE
        exact hKill3 u.val u.isLt hPosE
    refine ⟨by omega, ⟨⟨_, hMFWit.isEffective, hDegW, hPosWit⟩, hMin⟩,
      ⟨⟨_, hMFWit, hDegW, hPosWit⟩, fun D hMF hPos => hMin D hMF.isEffective hPos⟩⟩
  · simp only [Bool.and_eq_true] at h4
    have hg4 : c.g = 4 := beq_iff_eq.mp h4.1
    have hw3 : c.w3 < n := of_decide_eq_true h4.2
    have hDegW : divDeg (div4 n c.w0 c.w1 c.w2 c.w3) = (c.g : Int) := by
      rw [div4_eq_listCount ⟨c.w0, by omega⟩ ⟨c.w1, by omega⟩ ⟨c.w2, by omega⟩ ⟨c.w3, hw3⟩, divDeg_listCount, hg4]; rfl
    have hKill4 : ∀ u v : Nat, u ≤ v → v < n → ¬ HasPosRank G (div4 n 0 u v n) := by
      intro u v huv hv
      rw [hg4] at hKill; simp only [show (4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hKill
      exact killAnyRoot_sound G c.adjL hVal c.roots hRoots 6 0 u v n
        (allNatBelow_iff.mp (allNatBelow_iff.mp hKill v hv) u (by omega))
    have hMin : ∀ D : Fin n → Int, IsEffective D → HasPosRank G D → (c.g : Int) ≤ divDeg D := by
      intro D hEff hPos
      apply Classical.byContradiction; intro hlt
      have hle3 : divDeg D ≤ 3 := by omega
      obtain ⟨D3, hEff3, hDeg3, hPos3⟩ := posRank_lift_deg hn G 3 hEff hPos hle3
      obtain ⟨E, hEq, hEffE, hE0⟩ := hPos3 ⟨0, hn⟩
      have hDegE : divDeg E = 3 := by have := hEq.divDeg_eq; omega
      have hPosE : HasPosRank G E := hEq.hasPosRank_iff.mp hPos3
      obtain ⟨u1, u2, hL⟩ := effective_deg3_at hEffE hDegE hE0
      have hEeq : E = div4 n 0 u1.val u2.val n := by
        rw [div4_eq_listCount3 ⟨0, hn⟩ u1 u2]; funext v; exact hL v
      rw [hEeq] at hPosE
      by_cases hle : u1.val ≤ u2.val
      · exact hKill4 u1.val u2.val hle u2.isLt hPosE
      · have hcomm : div4 n 0 u2.val u1.val n = div4 n 0 u1.val u2.val n := by
          funext v; unfold div4 cnt4; omega
        rw [← hcomm] at hPosE
        exact hKill4 u2.val u1.val (by omega) u1.isLt hPosE
    refine ⟨by omega, ⟨⟨_, hMFWit.isEffective, hDegW, hPosWit⟩, hMin⟩,
      ⟨⟨_, hMFWit, hDegW, hPosWit⟩, fun D hMF hPos => hMin D hMF.isEffective hPos⟩⟩

/-! ### Part 2: Edge-List DFS Enumeration & Pure-Kernel Isomorphism Verification -/

/-- Undirected edge lookup in a list of vertex pairs `(a, b)`. -/
def hasEdge (es : List (Nat × Nat)) (u v : Nat) : Bool :=
  es.any (fun (a, b) => (a == u && b == v) || (a == v && b == u))

/-- Degree of vertex `u` in an edge list `es`. -/
def degIn (es : List (Nat × Nat)) (u : Nat) : Nat :=
  es.countP (fun (a, b) => a == u || b == u)

/-- All `k`-element sublists of `xs` preserving order. -/
def combs : List Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | [], _ + 1 => []
  | x :: xs, k + 1 => (combs xs k).map (x :: ·) ++ combs xs (k + 1)

/-- Contiguous list `[start, start + 1, …, start + k - 1]`. -/
def rangeNat (start : Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => start :: rangeNat (start + 1) k

/-- Shallow tree of DFS leaves (depth `≤ n`, avoiding `O(leaves)` `List.append` recursion depth). -/
inductive LeafTree (α : Type) where
  | empty : LeafTree α
  | leaf (x : α) : LeafTree α
  | node (cs : List (LeafTree α)) : LeafTree α

mutual
/-- Membership of a leaf inside a `LeafTree`. -/
def memTree {α : Type} (x : α) : LeafTree α → Prop
  | .empty => False
  | .leaf y => x = y
  | .node cs => memTreeList x cs

def memTreeList {α : Type} (x : α) : List (LeafTree α) → Prop
  | [] => False
  | c :: cs => memTree x c ∨ memTreeList x cs
end

private theorem memTreeList_iff {α : Type} (x : α) (cs : List (LeafTree α)) :
    memTreeList x cs ↔ ∃ c ∈ cs, memTree x c := by
  induction cs with
  | nil => simp [memTreeList]
  | cons c rest ih =>
    simp only [memTreeList, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨c', hc', hm⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨c', Or.inr hc', hm⟩
    · rintro ⟨c', rfl | hc', hm⟩
      · exact Or.inl hm
      · exact Or.inr ⟨c', hc', hm⟩

/-- Complete BFS-ordered DFS enumerator of `S_3`-broken cubic graphs on `n` vertices (as a shallow tree). -/
def enumDfs (n : Nat) : Nat → Nat → Nat → List (Nat × Nat) → LeafTree (List (Nat × Nat))
  | 0, v, nextNew, es => if v == n && nextNew == n then .leaf es else .empty
  | fuel + 1, v, nextNew, es =>
      if v == n then
        if nextNew == n then .leaf es else .empty
      else if nextNew ≤ v then .empty
      else
        let d := degIn es v
        if 3 < d then .empty
        else if d == 3 then enumDfs n fuel (v + 1) nextNew es
        else
          let need := 3 - d
          let lo := if v < 4 then 4 else v + 1
          let oldCands := (rangeNat lo (nextNew - lo)).filter (fun u => degIn es u < 3)
          let maxNew := min need (n - nextNew)
          .node ((rangeNat 0 (maxNew + 1)).map (fun kNew =>
            let kOld := need - kNew
            let newVerts := rangeNat nextNew kNew
            .node ((combs oldCands kOld).map (fun oldPick =>
              let picks := oldPick ++ newVerts
              let es2 := es ++ picks.map (fun u => (v, u))
              enumDfs n fuel (v + 1) (nextNew + kNew) es2))))

/-- All `S_3`-broken BFS-ordered cubic graphs on `n` vertices as a shallow `LeafTree`. -/
def enumCubic (n : Nat) : LeafTree (List (Nat × Nat)) :=
  let base := [(0, 1), (0, 2), (0, 3)]
  let inits : List (List (Nat × Nat)) :=
    [base, base ++ [(1, 2)], base ++ [(1, 2), (2, 3)], base ++ [(1, 2), (1, 3), (2, 3)]]
  .node (inits.map (fun es => enumDfs n n 1 4 es))

/-- First index of `x` in `L` (or `L.length` if absent). -/
def findIdxVal {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else findIdxVal x ys + 1

theorem findIdxVal_lt {α : Type} [DecidableEq α] {x : α} {L : List α} (h : x ∈ L) :
    findIdxVal x L < L.length := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    simp only [findIdxVal, List.length_cons]
    by_cases hxy : x = y
    · rw [ite_eq_left hxy]; omega
    · rw [ite_eq_right hxy]
      rcases List.mem_cons.mp h with rfl | hm
      · exact absurd rfl hxy
      · have := ih hm; omega

theorem getElem_findIdxVal {α : Type} [DecidableEq α] {x : α} {L : List α} (h : x ∈ L) :
    L[findIdxVal x L]'(findIdxVal_lt h) = x := by
  induction L with
  | nil => cases h
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; simp [findIdxVal]
    · rcases List.mem_cons.mp h with rfl | hm
      · exact absurd rfl hxy
      · simp only [findIdxVal, ite_eq_right hxy, List.getElem_cons_succ]
        exact ih hm

theorem findIdxVal_getElem {α : Type} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (i : Nat) (hi : i < L.length) : findIdxVal (L[i]'hi) L = i := by
  induction L generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hny, hnd'⟩
    cases i with
    | zero => simp [findIdxVal]
    | succ i' =>
      simp only [List.getElem_cons_succ, findIdxVal]
      have hne : ys[i']'(by simp at hi; omega) ≠ y := fun he => hny (he ▸ List.getElem_mem _)
      rw [ite_eq_right hne, ih hnd' i' (by simp at hi; omega)]

/-- Pure-Boolean verifier that edge list `es` embeds into `canons[idx]` via bijection `perm`.
Because both `H` and `canons[idx]` are 3-regular (`3n/2` edges), verifying only the `es` edges
suffices for full graph isomorphism and runs ~45× faster than checking all `n(n-1)/2` pairs. -/
def checkLeafIso (n : Nat) (canons : List CanonSpec) (es : List (Nat × Nat)) (m : Nat × List Nat) : Bool :=
  let (idx, perm) := m
  match canons[idx]? with
  | none => false
  | some c =>
      perm.length == n &&
      allNatBelow n (fun y => perm.contains y) &&
      allNatBelow n (fun u =>
        match perm[u]? with
        | none => false
        | some pu =>
            pu < n &&
            allNatBelow u (fun w =>
              match perm[w]? with
              | none => false
              | some pw => pw != pu)) &&
      es.all (fun (a, b) =>
        match perm[a]?, perm[b]? with
        | some pa, some pb => adjHasEdge c.adjL pa pb
        | _, _ => false)

mutual
/-- Stream-consuming tree verifier: checks every leaf of `t` in left-to-right DFS order against
the head of `ms`, returning the unconsumed suffix of `ms`. -/
def checkTree (n : Nat) (canons : List CanonSpec) :
    LeafTree (List (Nat × Nat)) → List (Nat × List Nat) → Option (List (Nat × List Nat))
  | .empty, ms => some ms
  | .leaf es, m :: ms => if checkLeafIso n canons es m then some ms else none
  | .leaf _, [] => none
  | .node cs, ms => checkTreeList n canons cs ms

def checkTreeList (n : Nat) (canons : List CanonSpec) :
    List (LeafTree (List (Nat × Nat))) → List (Nat × List Nat) → Option (List (Nat × List Nat))
  | [], ms => some ms
  | c :: cs, ms =>
      match checkTree n canons c ms with
      | none => none
      | some ms' => checkTreeList n canons cs ms'
end

mutual
private theorem checkTree_append (n : Nat) (canons : List CanonSpec)
    (t : LeafTree (List (Nat × Nat))) (m1 m2 rem : List (Nat × List Nat))
    (h : checkTree n canons t m1 = some rem) :
    checkTree n canons t (m1 ++ m2) = some (rem ++ m2) := by
  match t with
  | .empty => simp only [checkTree, Option.some.injEq] at h ⊢; rw [h]
  | .leaf es =>
    match m1 with
    | [] => cases h
    | m :: ms =>
      simp only [List.cons_append, checkTree] at h ⊢
      cases hk : checkLeafIso n canons es m
      · rw [hk] at h; cases h
      · rw [hk] at h; simp only [↓reduceIte, Option.some.injEq] at h ⊢; rw [h]
  | .node cs => exact checkTreeList_append n canons cs m1 m2 rem h

private theorem checkTreeList_append (n : Nat) (canons : List CanonSpec)
    (cs : List (LeafTree (List (Nat × Nat)))) (m1 m2 rem : List (Nat × List Nat))
    (h : checkTreeList n canons cs m1 = some rem) :
    checkTreeList n canons cs (m1 ++ m2) = some (rem ++ m2) := by
  match cs with
  | [] => simp only [checkTreeList, Option.some.injEq] at h ⊢; rw [h]
  | c :: rest =>
    simp only [checkTreeList] at h ⊢
    cases hc : checkTree n canons c m1 with
    | none => rw [hc] at h; cases h
    | some ms' =>
      rw [hc] at h
      rw [checkTree_append n canons c m1 m2 ms' hc]
      exact checkTreeList_append n canons rest ms' m2 rem h
end

mutual
private theorem mem_checkTree {n : Nat} {canons : List CanonSpec}
    {t : LeafTree (List (Nat × Nat))} {ms rem : List (Nat × List Nat)}
    (hOk : checkTree n canons t ms = some rem) {es : List (Nat × Nat)} (hmem : memTree es t) :
    ∃ m : Nat × List Nat, checkLeafIso n canons es m = true := by
  match t with
  | .empty => cases hmem
  | .leaf e =>
    have he : es = e := hmem; subst he
    match ms with
    | [] => cases hOk
    | m :: ms' =>
      simp only [checkTree] at hOk
      cases hk : checkLeafIso n canons es m
      · rw [hk] at hOk; cases hOk
      · exact ⟨m, hk⟩
  | .node cs => exact mem_checkTreeList hOk hmem

private theorem mem_checkTreeList {n : Nat} {canons : List CanonSpec}
    {cs : List (LeafTree (List (Nat × Nat)))} {ms rem : List (Nat × List Nat)}
    (hOk : checkTreeList n canons cs ms = some rem) {es : List (Nat × Nat)} (hmem : memTreeList es cs) :
    ∃ m : Nat × List Nat, checkLeafIso n canons es m = true := by
  match cs with
  | [] => cases hmem
  | c :: rest =>
    simp only [checkTreeList] at hOk
    cases hc : checkTree n canons c ms with
    | none => rw [hc] at hOk; cases hOk
    | some ms' =>
      rw [hc] at hOk
      rcases hmem with h1 | h2
      · exact mem_checkTree hc h1
      · exact mem_checkTreeList hOk h2
end

/-- Helper: every validated cubic `AdjEntry` list defines a 3-regular graph (`IsCubic G`). -/
private theorem isCubic_of_adjListValid {n : Nat} (G : SimpleGraph n) (adjL : List AdjEntry)
    (hVal : AdjListValid G adjL = true) : IsCubic G := by
  unfold AdjListValid at hVal
  rcases Bool.and_eq_true _ _ |>.mp hVal with ⟨hLenB, hAux⟩
  have hLen : adjL.length = n := beq_iff_eq.mp hLenB
  have hEx : ∀ k L, checkAdjListAux G k L = true → ∀ v : Fin n, k ≤ v.val → v.val < k + L.length →
      ∃ u1 u2 u3 : Nat, u1 < u2 ∧ u2 < u3 ∧ u3 < n ∧
        ∀ w : Fin n, G.adj v w = (w.val == u1 || w.val == u2 || w.val == u3) := by
    intro k L
    induction L generalizing k with
    | nil => intro _ v h1 h2; simp at h2; omega
    | cons e rest ih =>
      rcases e with ⟨ve, pv, u1, p1, u2, p2, u3, p3⟩
      intro h v h1 h2
      simp only [checkAdjListAux, Bool.and_eq_true] at h
      by_cases hvk : v.val = k
      · have he := h.1
        simp only [checkEntry, Bool.and_eq_true] at he
        obtain ⟨⟨⟨⟨⟨⟨⟨⟨hvek, _⟩, h12⟩, h23⟩, h3n⟩, _⟩, _⟩, _⟩, hall⟩ := he
        have hveq : ve = v.val := (beq_iff_eq.mp hvek).trans hvk.symm
        have hve_lt : ve < n := hveq ▸ v.isLt
        rw [dite_eq_left hve_lt] at hall
        refine ⟨u1, u2, u3, of_decide_eq_true h12, of_decide_eq_true h23, of_decide_eq_true h3n, fun w => ?_⟩
        have hw := allNatBelow_iff.mp hall w.val w.isLt
        rw [dite_eq_left w.isLt] at hw
        have hvfin : (⟨ve, hve_lt⟩ : Fin n) = v := Fin.ext hveq
        rw [hvfin] at hw
        exact beq_iff_eq.mp hw
      · exact ih (k + 1) h.2 v (by omega) (by simp at h2; omega)
  intro v
  obtain ⟨u1, u2, u3, h12, h23, h3n, hadj⟩ := hEx 0 adjL hAux v (by omega) (by omega)
  let f1 : Fin n := ⟨u1, by omega⟩
  let f2 : Fin n := ⟨u2, by omega⟩
  let f3 : Fin n := ⟨u3, h3n⟩
  have hfun : (fun u : Fin n => if G.adj v u then (1 : Nat) else 0) =
      (fun u : Fin n => (if u = f1 then 1 else 0) + (if u = f2 then 1 else 0) + (if u = f3 then 1 else 0)) := by
    funext u
    rw [hadj u]
    by_cases h1 : u = f1
    · subst h1; simp [f1, f2, f3, beq_false_of_ne (by omega : u1 ≠ u2), beq_false_of_ne (by omega : u1 ≠ u3),
        show f1 ≠ f2 from fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega,
        show f1 ≠ f3 from fun h => by have := congrArg Fin.val h; dsimp [f1, f3] at this; omega]
    · by_cases h2 : u = f2
      · subst h2; simp [f1, f2, f3, beq_false_of_ne (by omega : u2 ≠ u1), beq_false_of_ne (by omega : u2 ≠ u3),
          show f2 ≠ f1 from fun h => by have := congrArg Fin.val h; dsimp [f1, f2] at this; omega,
          show f2 ≠ f3 from fun h => by have := congrArg Fin.val h; dsimp [f2, f3] at this; omega]
      · by_cases h3 : u = f3
        · subst h3; simp [f1, f2, f3, beq_false_of_ne (by omega : u3 ≠ u1), beq_false_of_ne (by omega : u3 ≠ u2),
            show f3 ≠ f1 from fun h => by have := congrArg Fin.val h; dsimp [f1, f3] at this; omega,
            show f3 ≠ f2 from fun h => by have := congrArg Fin.val h; dsimp [f2, f3] at this; omega]
        · have hu1 : u.val ≠ u1 := fun h => h1 (Fin.ext h)
          have hu2 : u.val ≠ u2 := fun h => h2 (Fin.ext h)
          have hu3 : u.val ≠ u3 := fun h => h3 (Fin.ext h)
          simp [beq_false_of_ne hu1, beq_false_of_ne hu2, beq_false_of_ne hu3, h1, h2, h3]
  unfold deg; rw [hfun, sumFin_add, sumFin_add, sumFin_single, sumFin_single, sumFin_single]

/-- Helper: if `sumFin n f = sumFin n g` and `∀ x, f x ≤ g x`, then `∀ x, f x = g x`. -/
private theorem sumFin_eq_of_le_all {k : Nat} {f g : Fin k → Nat}
    (hle : ∀ x, f x ≤ g x) (heq : sumFin k f = sumFin k g) : ∀ x, f x = g x := by
  induction k with
  | zero => intro x; exact Fin.elim0 x
  | succ k ih =>
    simp only [sumFin] at heq
    have hlast := hle ⟨k, Nat.lt_succ_self k⟩
    have hrest : sumFin k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) ≤
        sumFin k (fun i => g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) :=
      sumFin_le_of_le (fun i => hle ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
    have hlastEq : f ⟨k, Nat.lt_succ_self k⟩ = g ⟨k, Nat.lt_succ_self k⟩ := by omega
    have hrestEq : sumFin k (fun i => f ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) =
        sumFin k (fun i => g ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩) := by omega
    intro x
    by_cases hx : x.val = k
    · have : x = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext hx; subst this; exact hlastEq
    · exact ih (fun i => hle ⟨i.val, by omega⟩) hrestEq ⟨x.val, by omega⟩

theorem checkAllLeaves_sound {n : Nat} (hn : 0 < n) (canons : List CanonSpec)
    (mapL : List (Nat × List Nat))
    (hCan : canons.all (checkCanon n) = true)
    (hLeaves : checkTree n canons (enumCubic n) mapL = some [])
    {es : List (Nat × Nat)} (hmem : memTree es (enumCubic n))
    {H : SimpleGraph n} (hCubicH : IsCubic H)
    (hEdgeMem : ∀ u w : Fin n, u.val < w.val → H.adj u w = true → (u.val, w.val) ∈ es) :
    ∃ g : Nat, g ≤ 4 ∧ HasGon H g ∧ HasMfGon H g := by
  obtain ⟨⟨idx, perm⟩, hIso⟩ := mem_checkTree hLeaves hmem
  unfold checkLeafIso at hIso; dsimp only at hIso
  cases hcget : canons[idx]? with
  | none => rw [hcget] at hIso; cases hIso
  | some c =>
    rw [hcget] at hIso
    simp only [Bool.and_eq_true] at hIso
    obtain ⟨⟨⟨hLenB, hSurjB⟩, hPairsB⟩, hEdgesB⟩ := hIso
    have hLen : perm.length = n := beq_iff_eq.mp hLenB
    have hcmem : c ∈ canons := List.mem_of_getElem? hcget
    obtain ⟨hS, hVal, hg4, hGonC, hMfC⟩ := checkCanon_sound hn c (List.all_eq_true.mp hCan c hcmem)
    let Gc := graphOfAdj n c.adjL hS
    have hCubicC : IsCubic Gc := isCubic_of_adjListValid Gc c.adjL hVal
    have hpu_lt : ∀ u : Fin n, perm[u.val]'(by omega) < n := by
      intro u
      have hu := allNatBelow_iff.mp hPairsB u.val u.isLt
      have hget : perm[u.val]? = some (perm[u.val]'(by omega)) := List.getElem?_eq_getElem (by omega)
      rw [hget] at hu; simp only [Bool.and_eq_true] at hu
      exact of_decide_eq_true hu.1
    have hInj : ∀ u w : Fin n, perm[u.val]'(by omega) = perm[w.val]'(by omega) → u = w := by
      intro u w heq
      by_cases hlt : w.val < u.val
      · exfalso
        have hu := allNatBelow_iff.mp hPairsB u.val u.isLt
        rw [List.getElem?_eq_getElem (by omega)] at hu; simp only [Bool.and_eq_true] at hu
        have hw := allNatBelow_iff.mp hu.2 w.val hlt
        rw [List.getElem?_eq_getElem (by omega)] at hw
        have hne : perm[w.val]'(by omega) ≠ perm[u.val]'(by omega) := by
          intro h; simp [h] at hw
        exact hne heq.symm
      · by_cases hgt : u.val < w.val
        · exfalso
          have hw := allNatBelow_iff.mp hPairsB w.val w.isLt
          rw [List.getElem?_eq_getElem (by omega)] at hw; simp only [Bool.and_eq_true] at hw
          have hu := allNatBelow_iff.mp hw.2 u.val hgt
          rw [List.getElem?_eq_getElem (by omega)] at hu
          have hne : perm[u.val]'(by omega) ≠ perm[w.val]'(by omega) := by
            intro h; simp [h] at hu
          exact hne heq
        · exact Fin.ext (by omega)
    have hMemPerm : ∀ y : Fin n, y.val ∈ perm := fun y =>
      List.contains_iff_mem.mp (allNatBelow_iff.mp hSurjB y.val y.isLt)
    let σ : Fin n → Fin n := fun u => ⟨perm[u.val]'(by omega), hpu_lt u⟩
    let τ : Fin n → Fin n := fun y => ⟨findIdxVal y.val perm, by have := findIdxVal_lt (hMemPerm y); omega⟩
    have hR : ∀ y : Fin n, σ (τ y) = y := fun y => Fin.ext (getElem_findIdxVal (hMemPerm y))
    have hL : ∀ u : Fin n, τ (σ u) = u := fun u => hInj (τ (σ u)) u (congrArg Fin.val (hR (σ u)))
    have hFwd : ∀ u w : Fin n, H.adj u w = true → Gc.adj (σ u) (σ w) = true := by
      intro u w hadj
      have hEdgeOk : ∀ a b : Fin n, (a.val, b.val) ∈ es → Gc.adj (σ a) (σ b) = true := by
        intro a b hab
        have h := List.all_eq_true.mp hEdgesB (a.val, b.val) hab
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
        exact h
      by_cases hlt : u.val < w.val
      · exact hEdgeOk u w (hEdgeMem u w hlt hadj)
      · by_cases hgt : w.val < u.val
        · rw [Gc.symm]; exact hEdgeOk w u (hEdgeMem w u hgt (by rw [H.symm]; exact hadj))
        · exfalso; have heq : u = w := Fin.ext (by omega); subst heq; rw [H.loopless] at hadj; cases hadj
    have hAdjH : ∀ u w : Fin n, H.adj u w = Gc.adj (σ u) (σ w) := by
      intro u w
      have hle : ∀ x : Fin n, (if H.adj u x then (1 : Nat) else 0) ≤ (if Gc.adj (σ u) (σ x) then 1 else 0) := by
        intro x
        cases hx : H.adj u x
        · simp
        · rw [hFwd u x hx]; simp
      have hsumEq : sumFin n (fun x => if H.adj u x then 1 else 0) =
          sumFin n (fun x => if Gc.adj (σ u) (σ x) then 1 else 0) := by
        have h1 : sumFin n (fun x => if H.adj u x then 1 else 0) = 3 := hCubicH u
        have h2 : sumFin n (fun x => if Gc.adj (σ u) (σ x) then 1 else 0) = 3 := by
          rw [sumFin_bijection σ τ hL hR (fun y => if Gc.adj (σ u) y then 1 else 0)]
          exact hCubicC (σ u)
        omega
      have hwEq := sumFin_eq_of_le_all hle hsumEq w
      cases h1 : H.adj u w <;> cases h2 : Gc.adj (σ u) (σ w) <;> simp [h1, h2] at hwEq ⊢
    have hAdjGc : ∀ u w : Fin n, Gc.adj u w = H.adj (τ u) (τ w) := fun u w => by
      rw [hAdjH (τ u) (τ w), hR u, hR w]
    exact ⟨c.g, hg4, iso_hasGon τ σ hR hL hAdjGc hGonC, iso_hasMfGon τ σ hR hL hAdjGc hMfC⟩

/-! ### Part 3: Constructive `S_3`-Broken BFS Relabeling & `enumCubic` Completeness -/

/-- Canonical list of all elements of `Fin k` aligned with `sumFin`. -/
def finList : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => ⟨k, Nat.lt_succ_self k⟩ :: (finList k).map (fun i => ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)

private theorem length_finList (k : Nat) : (finList k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finList, ih]

private theorem mem_finList {k : Nat} (i : Fin k) : i ∈ finList k := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    simp only [finList, List.mem_cons, List.mem_map]
    by_cases h : i.val = k
    · left; exact Fin.ext h
    · right; exact ⟨⟨i.val, by omega⟩, ih ⟨i.val, by omega⟩, rfl⟩

private theorem nodup_map_of_injOn {α β : Type} {f : α → β} {L : List α}
    (hnd : L.Nodup) (hinj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hna, hndr⟩
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih hndr (fun x hx y hy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy))⟩
    rcases List.mem_map.mp hm with ⟨y, hy, hfy⟩
    exact hna (hinj y (List.mem_cons_of_mem a hy) a (List.mem_cons_self ..) hfy ▸ hy)

private theorem nodup_finList (k : Nat) : (finList k).Nodup := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    simp only [finList]
    rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨j, _, hj⟩
      have := congrArg Fin.val hj; dsimp only at this; omega
    · exact nodup_map_of_injOn ih (fun _ _ _ _ hab => Fin.ext (by have := congrArg Fin.val hab; exact this))

private theorem sumFin_eq_filter_length {k : Nat} (p : Fin k → Bool) :
    sumFin k (fun i => if p i then 1 else 0) = ((finList k).filter p).length := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin, finList, List.filter_cons]
    have hsub := ih (fun i => p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)
    cases hp : p ⟨k, Nat.lt_succ_self k⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, List.filter_map, List.length_map]
      exact hsub
    · simp only [↓reduceIte, List.length_cons, List.filter_map, List.length_map]
      change 1 + sumFin k (fun i => if p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩ then 1 else 0) =
        ((finList k).filter (fun i => p ⟨i.val, Nat.lt_trans i.isLt (Nat.lt_succ_self k)⟩)).length + 1
      rw [hsub]; omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (A B : List α), A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length := by
  intro A
  induction A with
  | nil => intro _ _ _; simp
  | cons a rest ih =>
    intro B hnd hsub
    rcases List.nodup_cons.mp hnd with ⟨hna, hndr⟩
    have haB : a ∈ B := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ rest, x ∈ B.erase a := by
      intro x hx
      have hne : x ≠ a := fun h => hna (h ▸ hx)
      exact List.mem_erase_of_ne hne |>.mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (B.erase a) hndr hsub'
    have herase : (B.erase a).length + 1 = B.length := by
      rw [List.length_erase_of_mem haB]
      have hpos : 0 < B.length := List.length_pos_of_mem haB
      omega
    simp only [List.length_cons]; omega

private theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α] {A B : List α}
    (hA : A.Nodup) (hB : B.Nodup) (hiff : ∀ x, x ∈ A ↔ x ∈ B) : A.length = B.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset A B hA (fun x hx => (hiff x).mp hx))
    (nodup_length_le_of_subset B A hB (fun x hx => (hiff x).mpr hx))

private theorem exists_not_mem_of_length_lt {n : Nat} {L : List (Fin n)} (hlt : L.length < n) :
    ∃ z : Fin n, z ∉ L := by
  apply Classical.byContradiction; intro hno
  have hsub : ∀ x ∈ finList n, x ∈ L := fun x _ =>
    Classical.byContradiction fun hnx => hno ⟨x, hnx⟩
  have hle := nodup_length_le_of_subset (finList n) L (nodup_finList n) hsub
  rw [length_finList] at hle; omega

private theorem mem_of_nodup_length_eq {n : Nat} {L : List (Fin n)}
    (hnd : L.Nodup) (hlen : L.length = n) (z : Fin n) : z ∈ L := by
  apply Classical.byContradiction; intro hnz
  have hnd' : (z :: L).Nodup := List.nodup_cons.mpr ⟨hnz, hnd⟩
  have hle := nodup_length_le_of_subset (z :: L) (finList n) hnd' (fun x _ => mem_finList x)
  rw [List.length_cons, hlen, length_finList] at hle; omega

/-- Order three neighbors `(a, b, c)` into one of the four `S_3`-canonical induced shapes. -/
private def s3Order {n : Nat} (G : SimpleGraph n) (a b c : Fin n) : Fin n × Fin n × Fin n :=
  match G.adj a b, G.adj a c, G.adj b c with
  | false, false, false => (a, b, c)
  | true,  false, false => (a, b, c)
  | false, true,  false => (a, c, b)
  | false, false, true  => (b, c, a)
  | true,  true,  false => (b, a, c)
  | true,  false, true  => (a, b, c)
  | false, true,  true  => (a, c, b)
  | true,  true,  true  => (a, b, c)

private theorem s3Order_props {n : Nat} (G : SimpleGraph n) (a b c : Fin n) :
    let (p1, p2, p3) := s3Order G a b c
    (∀ x : Fin n, x ∈ [p1, p2, p3] ↔ x ∈ [a, b, c]) ∧
    ([a, b, c].Nodup → [p1, p2, p3].Nodup) ∧
    ((G.adj p1 p2 = false ∧ G.adj p1 p3 = false ∧ G.adj p2 p3 = false) ∨
     (G.adj p1 p2 = true  ∧ G.adj p1 p3 = false ∧ G.adj p2 p3 = false) ∨
     (G.adj p1 p2 = true  ∧ G.adj p1 p3 = false ∧ G.adj p2 p3 = true) ∨
     (G.adj p1 p2 = true  ∧ G.adj p1 p3 = true  ∧ G.adj p2 p3 = true)) := by
  unfold s3Order
  have hba : G.adj b a = G.adj a b := G.symm b a
  have hca : G.adj c a = G.adj a c := G.symm c a
  have hcb : G.adj c b = G.adj b c := G.symm c b
  have hPerm3 : ∀ x y z : Fin n, [x, y, z].Nodup →
      [x, z, y].Nodup ∧ [y, z, x].Nodup ∧ [y, x, z].Nodup := by
    intro x y z hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true] at hnd ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnd
    exact ⟨⟨⟨h2, h1⟩, fun h => h3 h.symm⟩, ⟨⟨h3, fun h => h1 h.symm⟩, fun h => h2 h.symm⟩, ⟨⟨fun h => h1 h.symm, h3⟩, h2⟩⟩
  cases hab : G.adj a b <;> cases hac : G.adj a c <;> cases hbc : G.adj b c <;>
    (dsimp only; refine ⟨fun x => by constructor <;> (intro hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with rfl | rfl | rfl <;> simp), ?_, ?_⟩)
  · exact id
  · exact Or.inl ⟨hab, hac, hbc⟩
  · exact fun h => (hPerm3 a b c h).2.1
  · exact Or.inr (Or.inl ⟨hbc, by rw [hba, hab], by rw [hca, hac]⟩)
  · exact fun h => (hPerm3 a b c h).1
  · exact Or.inr (Or.inl ⟨hac, hab, by rw [hcb, hbc]⟩)
  · exact fun h => (hPerm3 a b c h).1
  · exact Or.inr (Or.inr (Or.inl ⟨hac, hab, by rw [hcb, hbc]⟩))
  · exact id
  · exact Or.inr (Or.inl ⟨hab, hac, hbc⟩)
  · exact id
  · exact Or.inr (Or.inr (Or.inl ⟨hab, hac, hbc⟩))
  · exact fun h => (hPerm3 a b c h).2.2
  · exact Or.inr (Or.inr (Or.inl ⟨by rw [hba, hab], hbc, hac⟩))
  · exact id
  · exact Or.inr (Or.inr (Or.inr ⟨hab, hac, hbc⟩))

/-- Single BFS discovery step appending all unseen neighbors of `placed[v]`. -/
private def bfsStep {n : Nat} (G : SimpleGraph n) (placed : List (Fin n)) (v : Nat) : List (Fin n) :=
  if hv : v < placed.length then
    let u := placed[v]
    placed ++ (finList n).filter (fun w => G.adj u w && !(placed.contains w))
  else placed

/-- Iterated BFS discovery loop. -/
private def bfsLoop {n : Nat} (G : SimpleGraph n) (placed : List (Fin n)) (v : Nat) : Nat → List (Fin n)
  | 0 => placed
  | k + 1 => bfsLoop G (bfsStep G placed v) (v + 1) k

private theorem bfsStep_prefix {n : Nat} (G : SimpleGraph n) (placed : List (Fin n)) (v : Nat) :
    ∃ ext : List (Fin n), bfsStep G placed v = placed ++ ext := by
  unfold bfsStep
  by_cases hv : v < placed.length
  · rw [dite_eq_left hv]; exact ⟨_, rfl⟩
  · rw [dite_eq_right hv]; exact ⟨[], (List.append_nil _).symm⟩

private theorem bfsLoop_prefix {n : Nat} (G : SimpleGraph n) (placed : List (Fin n)) (v k : Nat) :
    ∃ ext : List (Fin n), bfsLoop G placed v k = placed ++ ext := by
  induction k generalizing placed v with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ k ih =>
    obtain ⟨e1, h1⟩ := bfsStep_prefix G placed v
    obtain ⟨e2, h2⟩ := ih (bfsStep G placed v) (v + 1)
    refine ⟨e1 ++ e2, ?_⟩
    simp only [bfsLoop]; rw [h2, h1, List.append_assoc]

private theorem bfsStep_nodup {n : Nat} (G : SimpleGraph n) {placed : List (Fin n)} (v : Nat)
    (hnd : placed.Nodup) : (bfsStep G placed v).Nodup := by
  unfold bfsStep
  by_cases hv : v < placed.length
  · rw [dite_eq_left hv]
    rw [List.nodup_append]
    refine ⟨hnd, (nodup_finList n).filter _, fun x hx y hy => ?_⟩
    have hy' := (List.mem_filter.mp hy).2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hy'
    intro hxy; subst hxy
    have hc : placed.contains x = true := List.contains_iff_mem.mpr hx
    rw [hc] at hy'; cases hy'.2
  · rw [dite_eq_right hv]; exact hnd

private theorem bfsLoop_nodup {n : Nat} (G : SimpleGraph n) (placed : List (Fin n)) (v k : Nat)
    (hnd : placed.Nodup) : (bfsLoop G placed v k).Nodup := by
  induction k generalizing placed v with
  | zero => exact hnd
  | succ k ih => exact ih _ _ (bfsStep_nodup G v hnd)

private theorem reachable_stays_in_closed {n : Nat} {G : SimpleGraph n} {L : List (Fin n)}
    (hClosed : ∀ x ∈ L, ∀ y : Fin n, G.adj x y = true → y ∈ L)
    {a b : Fin n} (hR : Reachable G a b) (ha : a ∈ L) : b ∈ L := by
  induction hR with
  | refl => exact ha
  | step hadj _ ih => exact ih (hClosed _ ha _ hadj)

private theorem bfsLoop_step_add {n : Nat} (G : SimpleGraph n) (placed : List (Fin n)) (v k1 k2 : Nat) :
    bfsLoop G placed v (k1 + k2) = bfsLoop G (bfsLoop G placed v k1) (v + k1) k2 := by
  induction k1 generalizing placed v with
  | zero => simp [bfsLoop]
  | succ k1 ih =>
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    simp only [bfsLoop]
    rw [ih (bfsStep G placed v) (v + 1), show v + 1 + k1 = v + (k1 + 1) by omega]

private theorem bfs_core_inv {n : Nat} (G : SimpleGraph n) (hConn : IsConnected G)
    (v0 : Fin n) :
    ∀ k v (placed : List (Fin n)),
      v + k ≤ n →
      placed.Nodup →
      v0 ∈ placed →
      v ≤ placed.length →
      (∀ i, i < v → ∀ (hli : i < placed.length), ∀ w : Fin n, G.adj (placed[i]'hli) w = true → w ∈ placed) →
      let L := bfsLoop G placed v k
      L.Nodup ∧ v + k ≤ L.length ∧ L.length ≤ n ∧
      (∀ i, i < v + k → ∀ (hli : i < L.length), ∀ w : Fin n, G.adj (L[i]'hli) w = true → w ∈ L) := by
  intro k
  induction k with
  | zero =>
    intro v placed _ hnd _ hle hCl
    have hlen : placed.length ≤ n := by
      have := nodup_length_le_of_subset placed (finList n) hnd (fun x _ => mem_finList x)
      rwa [length_finList] at this
    exact ⟨hnd, by dsimp [bfsLoop]; omega, hlen, fun i hi hli w hw => hCl i (by omega) hli w hw⟩
  | succ k ih =>
    intro v placed hvk hnd hv0 hle hCl
    have hlen_le : placed.length ≤ n := by
      have := nodup_length_le_of_subset placed (finList n) hnd (fun x _ => mem_finList x)
      rwa [length_finList] at this
    have hvlt : v < placed.length := by
      apply Classical.byContradiction; intro hge
      have heq : placed.length = v := by omega
      have hlt : placed.length < n := by omega
      obtain ⟨z, hz⟩ := exists_not_mem_of_length_lt hlt
      have hClosed : ∀ x ∈ placed, ∀ y : Fin n, G.adj x y = true → y ∈ placed := by
        intro x hx y hxy
        have hfi := findIdxVal_lt hx
        have hget := getElem_findIdxVal hx
        rw [← hget] at hxy
        exact hCl (findIdxVal x placed) (by omega) hfi y hxy
      exact hz (reachable_stays_in_closed hClosed (hConn.2 v0 z) hv0)
    let placed1 := bfsStep G placed v
    have hnd1 : placed1.Nodup := bfsStep_nodup G v hnd
    obtain ⟨ext, hext⟩ := bfsStep_prefix G placed v
    have hext1 : placed1 = placed ++ ext := hext
    have hv0_1 : v0 ∈ placed1 := by rw [hext1]; exact List.mem_append_left ext hv0
    have hle1 : v + 1 ≤ placed1.length := by rw [hext1, List.length_append]; omega
    have hCl1 : ∀ i (hi : i < v + 1) (hli : i < placed1.length), ∀ w : Fin n,
        G.adj (placed1[i]'hli) w = true → w ∈ placed1 := by
      intro i hi hli w hw
      have hi_old : i < placed.length := by omega
      have hget : placed1[i]'hli = placed[i]'hi_old := by
        simp only [hext1, List.getElem_append_left hi_old]
      rw [hget] at hw
      by_cases hilv : i < v
      · rw [hext1]; exact List.mem_append_left ext (hCl i hilv hi_old w hw)
      · have hiv : i = v := by omega
        subst hiv
        by_cases hwin : w ∈ placed
        · rw [hext1]; exact List.mem_append_left ext hwin
        · dsimp only [placed1, bfsStep]; rw [dite_eq_left hvlt]
          apply List.mem_append_right
          rw [List.mem_filter]
          refine ⟨mem_finList w, ?_⟩
          have hc : placed.contains w = false := by
            cases h : placed.contains w
            · rfl
            · exact absurd (List.contains_iff_mem.mp h) hwin
          simp only [hw, hc, Bool.not_false, Bool.and_self]
    have hres := ih (v + 1) placed1 (by omega) hnd1 hv0_1 hle1 hCl1
    simpa [bfsLoop, Nat.add_assoc, Nat.add_comm 1 k] using hres

/-- A connected cubic graph `G` (`4 ≤ n`) admits an isomorphic `S_3`-broken BFS relabeling `H`. -/
private theorem exists_bfs_canonical {n : Nat} (hn : 4 ≤ n) (G : SimpleGraph n)
    (hConn : IsConnected G) (hCubic : IsCubic G) :
    ∃ (H : SimpleGraph n) (σ τ : Fin n → Fin n) (nextNew : Nat → Nat),
      (∀ i, τ (σ i) = i) ∧ (∀ j, σ (τ j) = j) ∧
      (∀ u v, G.adj u v = H.adj (σ u) (σ v)) ∧
      IsCubic H ∧
      (∀ u : Fin n, H.adj ⟨0, by omega⟩ u = (u.val == 1 || u.val == 2 || u.val == 3)) ∧
      ((H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = false ∧ H.adj ⟨1, by omega⟩ ⟨3, by omega⟩ = false ∧ H.adj ⟨2, by omega⟩ ⟨3, by omega⟩ = false) ∨
       (H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true  ∧ H.adj ⟨1, by omega⟩ ⟨3, by omega⟩ = false ∧ H.adj ⟨2, by omega⟩ ⟨3, by omega⟩ = false) ∨
       (H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true  ∧ H.adj ⟨1, by omega⟩ ⟨3, by omega⟩ = false ∧ H.adj ⟨2, by omega⟩ ⟨3, by omega⟩ = true) ∨
       (H.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true  ∧ H.adj ⟨1, by omega⟩ ⟨3, by omega⟩ = true  ∧ H.adj ⟨2, by omega⟩ ⟨3, by omega⟩ = true)) ∧
      nextNew 1 = 4 ∧ nextNew n = n ∧
      (∀ v, 1 ≤ v → v < n → v < nextNew v ∧ nextNew v ≤ nextNew (v + 1) ∧ nextNew (v + 1) ≤ n) ∧
      (∀ v, 1 ≤ v → ∀ (hvn : v < n) (w : Fin n), nextNew v ≤ w.val →
        (H.adj ⟨v, hvn⟩ w = true ↔ w.val < nextNew (v + 1))) := by
  let v0 : Fin n := ⟨0, by omega⟩
  let nbrs0 := (finList n).filter (fun u => G.adj v0 u)
  have hlen0 : nbrs0.length = 3 := by rw [← sumFin_eq_filter_length]; exact hCubic v0
  have hnd0 : nbrs0.Nodup := (nodup_finList n).filter _
  match hnb : nbrs0, hlen0 with
  | [a, b, c], _ =>
    have hnd0' : [a, b, c].Nodup := hnb ▸ hnd0
    have ha_adj : ∀ x, x ∈ [a, b, c] ↔ G.adj v0 x = true := fun x => by
      have hm : x ∈ nbrs0 ↔ G.adj v0 x = true := by
        simp only [nbrs0, List.mem_filter, mem_finList, true_and]
      rwa [hnb] at hm
    rcases hs3 : s3Order G a b c with ⟨p1, p2, p3⟩
    have hsp := s3Order_props G a b c
    rw [hs3] at hsp
    dsimp only at hsp
    obtain ⟨hperm, hnd123_fn, hshape⟩ := hsp
    have hnd123 : [p1, p2, p3].Nodup := hnd123_fn hnd0'
    have hp_adj : ∀ x, x ∈ [p1, p2, p3] ↔ G.adj v0 x = true := fun x => (hperm x).trans (ha_adj x)
    have hv0_not : v0 ∉ [p1, p2, p3] := fun hm => by
      have := (hp_adj v0).mp hm; rw [G.loopless] at this; cases this
    let placed0 : List (Fin n) := [v0, p1, p2, p3]
    have hnd_p0 : placed0.Nodup := List.nodup_cons.mpr ⟨hv0_not, hnd123⟩
    have hCl0 : ∀ i (hi : i < 1) (hli : i < placed0.length), ∀ w : Fin n,
        G.adj (placed0[i]'hli) w = true → w ∈ placed0 := by
      intro i hi _ w hw
      have hi0 : i = 0 := by omega
      subst hi0
      exact List.mem_cons_of_mem v0 ((hp_adj w).mpr hw)
    let finalL := bfsLoop G placed0 1 (n - 1)
    have hInvN := bfs_core_inv G hConn v0 (n - 1) 1 placed0 (by omega) hnd_p0 (List.mem_cons_self ..) (by simp [placed0]) hCl0
    dsimp only at hInvN
    have hndF : finalL.Nodup := hInvN.1
    have hlenF : finalL.length = n := by dsimp only [finalL]; have := hInvN.2.1; have := hInvN.2.2.1; omega
    let fMap : Fin n → Fin n := fun i => finalL[i.val]'(by omega)
    let gMap : Fin n → Fin n := fun x => ⟨findIdxVal x finalL, by
      have := findIdxVal_lt (mem_of_nodup_length_eq hndF hlenF x); omega⟩
    have hfg : ∀ x : Fin n, fMap (gMap x) = x := fun x =>
      getElem_findIdxVal (mem_of_nodup_length_eq hndF hlenF x)
    have hgf : ∀ i : Fin n, gMap (fMap i) = i := fun i =>
      Fin.ext (findIdxVal_getElem hndF i.val (by omega))
    let H := relabelGraph G fMap
    have hAdjIso : ∀ u v : Fin n, G.adj u v = H.adj (gMap u) (gMap v) := fun u v => by
      simp only [H, relabelGraph, hfg]
    have hCubicH : IsCubic H := iso_isCubic gMap fMap hfg hgf hAdjIso hCubic
    obtain ⟨ext0, hext0⟩ := bfsLoop_prefix G placed0 1 (n - 1)
    have hF0 : fMap ⟨0, by omega⟩ = v0 := by simp [fMap, finalL, hext0, placed0]
    have hF1 : fMap ⟨1, by omega⟩ = p1 := by simp [fMap, finalL, hext0, placed0]
    have hF2 : fMap ⟨2, by omega⟩ = p2 := by simp [fMap, finalL, hext0, placed0]
    have hF3 : fMap ⟨3, by omega⟩ = p3 := by simp [fMap, finalL, hext0, placed0]
    have hNbr0H : ∀ u : Fin n, H.adj ⟨0, by omega⟩ u = (u.val == 1 || u.val == 2 || u.val == 3) := by
      intro u
      simp only [H, relabelGraph, hF0]
      by_cases h1 : u.val = 1
      · have hu : u = ⟨1, by omega⟩ := Fin.ext h1; rw [hu, hF1]; simp [(hp_adj p1).mp (by simp)]
      · by_cases h2 : u.val = 2
        · have hu : u = ⟨2, by omega⟩ := Fin.ext h2; rw [hu, hF2]; simp [(hp_adj p2).mp (by simp)]
        · by_cases h3 : u.val = 3
          · have hu : u = ⟨3, by omega⟩ := Fin.ext h3; rw [hu, hF3]; simp [(hp_adj p3).mp (by simp)]
          · simp only [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, Bool.or_false]
            cases hadj : G.adj v0 (fMap u)
            · rfl
            · exfalso
              have hmem := (hp_adj (fMap u)).mpr hadj
              rcases List.mem_cons.mp hmem with hm | hm
              · have := congrArg gMap (hm.trans hF1.symm); rw [hgf, hgf] at this; exact h1 (congrArg Fin.val this)
              · rcases List.mem_cons.mp hm with hm | hm
                · have := congrArg gMap (hm.trans hF2.symm); rw [hgf, hgf] at this; exact h2 (congrArg Fin.val this)
                · rcases List.mem_cons.mp hm with hm | hm
                  · have := congrArg gMap (hm.trans hF3.symm); rw [hgf, hgf] at this; exact h3 (congrArg Fin.val this)
                  · cases hm
    let nextNew : Nat → Nat := fun v => (bfsLoop G placed0 1 (v - 1)).length
    have hNN1 : nextNew 1 = 4 := rfl
    have hNNn : nextNew n = n := hlenF
    have hPrefixV : ∀ v, 1 ≤ v → v ≤ n →
        ∃ ext : List (Fin n), finalL = bfsLoop G placed0 1 (v - 1) ++ ext := by
      intro v hv hvn
      have hsp : n - 1 = (v - 1) + (n - v) := by omega
      dsimp only [finalL]; rw [hsp, bfsLoop_step_add]
      exact bfsLoop_prefix G (bfsLoop G placed0 1 (v - 1)) (1 + (v - 1)) (n - v)
    have hStepV : ∀ v, 1 ≤ v → v < n →
        bfsLoop G placed0 1 v = bfsStep G (bfsLoop G placed0 1 (v - 1)) v := by
      intro v hv _
      have h1 := bfsLoop_step_add G placed0 1 (v - 1) 1
      rw [show (v - 1) + 1 = v by omega, show 1 + (v - 1) = v by omega] at h1
      rw [h1]; rfl
    have hNNBounds : ∀ v, 1 ≤ v → v < n → v < nextNew v ∧ nextNew v ≤ nextNew (v + 1) ∧ nextNew (v + 1) ≤ n := by
      intro v hv hvn
      have hInvV := bfs_core_inv G hConn v0 (v - 1) 1 placed0 (by omega) hnd_p0 (List.mem_cons_self ..) (by simp [placed0]) hCl0
      dsimp only at hInvV
      have hlenV_ge : v ≤ nextNew v := by have := hInvV.2.1; dsimp only [nextNew]; omega
      have hlenV_lt : v < nextNew v := by
        apply Classical.byContradiction; intro hge
        have heq : (bfsLoop G placed0 1 (v - 1)).length = v := by dsimp only [nextNew] at hlenV_ge hge; omega
        have hlt : (bfsLoop G placed0 1 (v - 1)).length < n := by omega
        obtain ⟨z, hz⟩ := exists_not_mem_of_length_lt hlt
        obtain ⟨e0, he0⟩ := bfsLoop_prefix G placed0 1 (v - 1)
        have hv0_in : v0 ∈ bfsLoop G placed0 1 (v - 1) := by rw [he0]; exact List.mem_append_left e0 (List.mem_cons_self ..)
        have hClosed : ∀ x ∈ bfsLoop G placed0 1 (v - 1), ∀ y : Fin n, G.adj x y = true → y ∈ bfsLoop G placed0 1 (v - 1) := by
          intro x hx y hxy
          have hfi := findIdxVal_lt hx
          have hget := getElem_findIdxVal hx
          rw [← hget] at hxy
          exact hInvV.2.2.2 (findIdxVal x _) (by omega) hfi y hxy
        exact hz (reachable_stays_in_closed hClosed (hConn.2 v0 z) hv0_in)
      obtain ⟨e1, he1⟩ := bfsStep_prefix G (bfsLoop G placed0 1 (v - 1)) v
      have hStepEq := hStepV v hv hvn
      have hle_next : nextNew v ≤ nextNew (v + 1) := by
        simp only [nextNew, Nat.add_sub_cancel, hStepEq, he1, List.length_append]; omega
      have hInvV1 := bfs_core_inv G hConn v0 v 1 placed0 (by omega) hnd_p0 (List.mem_cons_self ..) (by simp [placed0]) hCl0
      exact ⟨hlenV_lt, hle_next, hInvV1.2.2.1⟩
    have hDiscovery : ∀ v (hv : 1 ≤ v) (hvn : v < n) (w : Fin n), nextNew v ≤ w.val →
        (H.adj ⟨v, hvn⟩ w = true ↔ w.val < nextNew (v + 1)) := by
      intro v hv hvn w hwge
      have hB := hNNBounds v hv hvn
      let Lv := bfsLoop G placed0 1 (v - 1)
      let Lv1 := bfsLoop G placed0 1 v
      have hLv1_eq : Lv1 = Lv ++ (finList n).filter (fun z => G.adj (Lv[v]'hB.1) z && !(Lv.contains z)) := by
        dsimp only [Lv1]; rw [hStepV v hv hvn]; unfold bfsStep; rw [dite_eq_left hB.1]
      obtain ⟨extV, hextV⟩ := hPrefixV v hv (by omega)
      obtain ⟨extV1, hextV1⟩ := hPrefixV (v + 1) (by omega) (by omega)
      have hfv : fMap ⟨v, hvn⟩ = Lv[v]'hB.1 := by
        simp only [fMap, hextV]; exact List.getElem_append_left hB.1
      constructor
      · intro hadj
        simp only [H, relabelGraph, hfv] at hadj
        have hlenLv_le : Lv.length ≤ n := by have := hB.2.1; have := hB.2.2; dsimp only [Lv, nextNew] at *; omega
        have hlenLv1_le : Lv1.length ≤ n := by
          have h22 := hB.2.2; simp only [nextNew, Nat.add_sub_cancel] at h22; exact h22
        have hextV' : finalL = Lv ++ extV := hextV
        have hextV1' : finalL = Lv1 ++ extV1 := by simpa only [Lv1, Nat.add_sub_cancel] using hextV1
        have hnotLv : fMap w ∉ Lv := by
          intro hmem
          have hfi := findIdxVal_lt hmem
          have hget := getElem_findIdxVal hmem
          have hidxF : findIdxVal (fMap w) Lv < finalL.length := by omega
          have hFw : finalL[findIdxVal (fMap w) Lv]'hidxF = fMap w := by
            simp only [hextV', List.getElem_append_left hfi, hget]
          have heq := congrArg gMap hFw
          have h1 : gMap (finalL[findIdxVal (fMap w) Lv]'hidxF) = ⟨findIdxVal (fMap w) Lv, by omega⟩ :=
            hgf ⟨findIdxVal (fMap w) Lv, by omega⟩
          rw [h1, hgf] at heq
          have := congrArg Fin.val heq; dsimp only [Lv, nextNew] at this hwge hfi; omega
        have hmem1 : fMap w ∈ Lv1 := by
          rw [hLv1_eq]; apply List.mem_append_right; rw [List.mem_filter]
          have hc : Lv.contains (fMap w) = false := by
            cases h : Lv.contains (fMap w)
            · rfl
            · exact absurd (List.contains_iff_mem.mp h) hnotLv
          exact ⟨mem_finList _, by simp only [hadj, hc, Bool.not_false, Bool.and_self]⟩
        have hfi := findIdxVal_lt hmem1
        have hget := getElem_findIdxVal hmem1
        have hidxF1 : findIdxVal (fMap w) Lv1 < finalL.length := by omega
        have hFw : finalL[findIdxVal (fMap w) Lv1]'hidxF1 = fMap w := by
          simp only [hextV1', List.getElem_append_left hfi, hget]
        have heq := congrArg gMap hFw
        have h1 : gMap (finalL[findIdxVal (fMap w) Lv1]'hidxF1) = ⟨findIdxVal (fMap w) Lv1, by omega⟩ :=
          hgf ⟨findIdxVal (fMap w) Lv1, by omega⟩
        rw [h1, hgf] at heq
        have hval := congrArg Fin.val heq
        simp only [nextNew, Nat.add_sub_cancel]
        change w.val < Lv1.length
        dsimp only at hval; omega
      · intro hwlt
        have hwlt1 : w.val < Lv1.length := hwlt
        have hfw : fMap w = Lv1[w.val]'hwlt1 := by
          simp only [fMap, hextV1, Nat.add_sub_cancel]; exact List.getElem_append_left hwlt1
        have hfw_in : fMap w ∈ (finList n).filter (fun z => G.adj (Lv[v]'hB.1) z && !(Lv.contains z)) := by
          have hgeLv : Lv.length ≤ w.val := hwge
          have hget : Lv1[w.val]'hwlt1 =
              ((finList n).filter (fun z => G.adj (Lv[v]'hB.1) z && !(Lv.contains z)))[w.val - Lv.length]'(by
                rw [hLv1_eq, List.length_append] at hwlt1; omega) := by
            simp only [hLv1_eq]
            exact List.getElem_append_right hgeLv
          rw [hfw, hget]
          exact List.getElem_mem _
        have hfilt := (List.mem_filter.mp hfw_in).2
        simp only [Bool.and_eq_true] at hfilt
        simp only [H, relabelGraph, hfv]; exact hfilt.1
    refine ⟨H, gMap, fMap, nextNew, hfg, hgf, hAdjIso, hCubicH, hNbr0H, ?_, hNN1, hNNn, hNNBounds, hDiscovery⟩
    simp only [H, relabelGraph, hF1, hF2, hF3]; exact hshape

/-! #### `enumDfs` Completeness Lemmas -/

private theorem mem_rangeNat {start k x : Nat} :
    x ∈ rangeNat start k ↔ start ≤ x ∧ x < start + k := by
  induction k generalizing start with
  | zero => simp [rangeNat]
  | succ k ih =>
    simp only [rangeNat, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨h1, h2⟩) <;> omega
    · intro ⟨h1, h2⟩; by_cases hx : x = start
      · left; exact hx
      · right; omega

private theorem nodup_rangeNat (start k : Nat) : (rangeNat start k).Nodup := by
  induction k generalizing start with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    simp only [rangeNat, List.nodup_cons]
    exact ⟨fun hm => by have := mem_rangeNat.mp hm; omega, ih (start + 1)⟩

private theorem length_rangeNat (start k : Nat) : (rangeNat start k).length = k := by
  induction k generalizing start with
  | zero => rfl
  | succ k ih => simp [rangeNat, ih]

private theorem sublist_mem_combs :
    ∀ {sub xs : List Nat}, List.Sublist sub xs → sub ∈ combs xs sub.length
  | _, _, .slnil => by simp [combs]
  | [], _ :: _, .cons _ _ => by simp [combs]
  | y :: ys, a :: rest, .cons _ hsub => by
    simp only [List.length_cons, combs, List.mem_append]
    right; exact sublist_mem_combs hsub
  | _, _, .cons_cons a hsub => by
    simp only [List.length_cons, combs, List.mem_append, List.mem_map]
    left; exact ⟨_, sublist_mem_combs hsub, rfl⟩

private theorem filter_sublist_filter {α : Type} (xs : List α) (p q : α → Bool)
    (himp : ∀ x ∈ xs, p x = true → q x = true) : List.Sublist (xs.filter p) (xs.filter q) := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x rest ih =>
    have ih' := ih (fun y hy => himp y (List.mem_cons_of_mem x hy))
    simp only [List.filter_cons]
    cases hp : p x
    · cases hq : q x
      · exact ih'
      · exact List.Sublist.cons x ih'
    · rw [himp x (List.mem_cons_self ..) hp]
      exact List.Sublist.cons_cons x ih'

/-- Partial-graph invariant linking `es` at DFS step `v` to `H`. -/
private def esMatchesUpTo {n : Nat} (H : SimpleGraph n) (v : Nat) (es : List (Nat × Nat)) : Prop :=
  es.Nodup ∧
  (∀ a b, (a, b) ∈ es → ∃ (ha : a < n) (hb : b < n),
    a < b ∧ (a < v ∨ (a < 4 ∧ b < 4)) ∧ H.adj ⟨a, ha⟩ ⟨b, hb⟩ = true) ∧
  (∀ (a b : Nat) (ha : a < n) (hb : b < n),
    a < b → (a < v ∨ (a < 4 ∧ b < 4)) → H.adj ⟨a, ha⟩ ⟨b, hb⟩ = true → (a, b) ∈ es)

private theorem degIn_eq_filter {n : Nat} {H : SimpleGraph n} {v : Nat} {es : List (Nat × Nat)}
    (hM : esMatchesUpTo H v es) (u : Nat) (hu : u < n) :
    degIn es u = ((finList n).filter (fun w : Fin n =>
      H.adj ⟨u, hu⟩ w &&
      ((w.val < u && (w.val < v || (w.val < 4 && u < 4))) ||
       (u < w.val && (u < v || (u < 4 && w.val < 4)))))).length := by
  let filtEs := es.filter (fun (a, b) => a == u || b == u)
  let A : List Nat := filtEs.map (fun (a, b) => if a == u then b else a)
  let pred : Fin n → Bool := fun w =>
    H.adj ⟨u, hu⟩ w &&
    ((w.val < u && (w.val < v || (w.val < 4 && u < 4))) ||
     (u < w.val && (u < v || (u < 4 && w.val < 4))))
  let B : List Nat := ((finList n).filter pred).map Fin.val
  have hdegA : degIn es u = A.length := by
    unfold degIn; rw [List.countP_eq_length_filter]; simp [A, filtEs]
  have hlenB : B.length = ((finList n).filter pred).length := List.length_map ..
  rw [hdegA, ← hlenB]
  have hndA : A.Nodup := by
    have hndF : filtEs.Nodup := hM.1.filter _
    apply nodup_map_of_injOn hndF
    intro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
    have hm1 := List.mem_filter.mp h1
    have hm2 := List.mem_filter.mp h2
    obtain ⟨_, _, hlt1, _, _⟩ := hM.2.1 a1 b1 hm1.1
    obtain ⟨_, _, hlt2, _, _⟩ := hM.2.1 a2 b2 hm2.1
    simp only [Bool.or_eq_true, beq_iff_eq] at hm1 hm2
    dsimp only at heq
    rcases hm1.2 with rfl | rfl <;> rcases hm2.2 with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at heq; subst heq; rfl
    · simp only [beq_self_eq_true, beq_false_of_ne (by omega : a2 ≠ b2), Bool.false_eq_true, ↓reduceIte] at heq; omega
    · simp only [beq_self_eq_true, beq_false_of_ne (by omega : a1 ≠ a2), Bool.false_eq_true, ↓reduceIte] at heq; omega
    · simp only [beq_false_of_ne (by omega : a1 ≠ b2), beq_false_of_ne (by omega : a2 ≠ b2), Bool.false_eq_true, ↓reduceIte] at heq
      subst heq; rfl
  have hndB : B.Nodup := nodup_map_of_injOn ((nodup_finList n).filter pred) (fun _ _ _ _ hxy => Fin.ext hxy)
  apply nodup_length_eq_of_iff hndA hndB
  intro x
  constructor
  · intro hx
    rcases List.mem_map.mp hx with ⟨⟨a, b⟩, hab, hval⟩
    have hm := List.mem_filter.mp hab
    obtain ⟨ha, hb, hlt, hcond, hadj⟩ := hM.2.1 a b hm.1
    simp only [Bool.or_eq_true, beq_iff_eq] at hm
    rcases hm.2 with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte] at hval; subst hval
      refine List.mem_map.mpr ⟨⟨b, hb⟩, List.mem_filter.mpr ⟨mem_finList _, ?_⟩, rfl⟩
      simp only [pred, hadj, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      right; exact ⟨hlt, hcond⟩
    · simp only [beq_false_of_ne (by omega : a ≠ b)] at hval; subst hval
      refine List.mem_map.mpr ⟨⟨a, ha⟩, List.mem_filter.mpr ⟨mem_finList _, ?_⟩, rfl⟩
      have hadj' : H.adj ⟨b, hb⟩ ⟨a, ha⟩ = true := by rw [H.symm]; exact hadj
      simp only [pred, hadj', Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      left; exact ⟨hlt, hcond⟩
  · intro hx
    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
    have hwf := (List.mem_filter.mp hw).2
    simp only [pred, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨hadj, hcase⟩ := hwf
    rcases hcase with ⟨hlt, hc⟩ | ⟨hlt, hc⟩
    · have hadj' : H.adj w ⟨u, hu⟩ = true := by rw [H.symm]; exact hadj
      have hmem : (w.val, u) ∈ es := hM.2.2 w.val u w.isLt hu hlt hc hadj'
      refine List.mem_map.mpr ⟨(w.val, u), List.mem_filter.mpr ⟨hmem, by simp⟩, ?_⟩
      simp [beq_false_of_ne (by omega : w.val ≠ u)]
    · have hmem : (u, w.val) ∈ es := hM.2.2 u w.val hu w.isLt hlt hc hadj
      refine List.mem_map.mpr ⟨(u, w.val), List.mem_filter.mpr ⟨hmem, by simp⟩, by simp⟩

private theorem degIn_le_three {n : Nat} {H : SimpleGraph n} (hCubic : IsCubic H)
    {v : Nat} {es : List (Nat × Nat)} (hM : esMatchesUpTo H v es) (u : Nat) (hu : u < n) :
    degIn es u ≤ 3 := by
  rw [degIn_eq_filter hM u hu]
  have h3 : ((finList n).filter (fun w => H.adj ⟨u, hu⟩ w)).length = 3 := by
    rw [← sumFin_eq_filter_length]; exact hCubic ⟨u, hu⟩
  rw [← h3]
  apply nodup_length_le_of_subset _ _ ((nodup_finList n).filter _)
  intro w hw
  have hf := (List.mem_filter.mp hw).2
  simp only [Bool.and_eq_true] at hf
  exact List.mem_filter.mpr ⟨mem_finList w, hf.1⟩

private theorem degIn_lt_three_of_unadded {n : Nat} {H : SimpleGraph n} (hCubic : IsCubic H)
    {v : Nat} {es : List (Nat × Nat)} (hM : esMatchesUpTo H v es)
    (hv : v < n) (u : Nat) (hu : u < n)
    (hlo : (if v < 4 then 4 else v + 1) ≤ u) (hadj : H.adj ⟨v, hv⟩ ⟨u, hu⟩ = true) :
    degIn es u < 3 := by
  rw [degIn_eq_filter hM u hu]
  let A := (finList n).filter (fun w : Fin n =>
    H.adj ⟨u, hu⟩ w &&
    ((w.val < u && (w.val < v || (w.val < 4 && u < 4))) ||
     (u < w.val && (u < v || (u < 4 && w.val < 4)))))
  let B := (finList n).filter (fun w : Fin n => H.adj ⟨u, hu⟩ w)
  have hB3 : B.length = 3 := by rw [← sumFin_eq_filter_length]; exact hCubic ⟨u, hu⟩
  have hvnA : (⟨v, hv⟩ : Fin n) ∉ A := by
    intro hm
    have hf := (List.mem_filter.mp hm).2
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hf
    by_cases hv4 : v < 4
    · rw [ite_eq_left hv4] at hlo; rcases hf.2 with ⟨_, h | ⟨_, _⟩⟩ | ⟨_, _⟩ <;> omega
    · rw [ite_eq_right hv4] at hlo; rcases hf.2 with ⟨_, h | ⟨_, _⟩⟩ | ⟨_, _⟩ <;> omega
  have hvB : (⟨v, hv⟩ : Fin n) ∈ B := List.mem_filter.mpr ⟨mem_finList _, by rw [H.symm]; exact hadj⟩
  have hnd : (⟨v, hv⟩ :: A).Nodup := List.nodup_cons.mpr ⟨hvnA, (nodup_finList n).filter _⟩
  have hsub : ∀ x ∈ (⟨v, hv⟩ :: A), x ∈ B := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hA
    · exact hvB
    · have hf := (List.mem_filter.mp hA).2; simp only [Bool.and_eq_true] at hf
      exact List.mem_filter.mpr ⟨mem_finList x, hf.1⟩
  have hle := nodup_length_le_of_subset _ _ hnd hsub
  simp only [List.length_cons] at hle
  change A.length < 3; omega

private theorem filter_partition_length {α : Type} (L : List α) (p q : α → Bool) :
    (L.filter p).length = (L.filter (fun x => p x && q x)).length + (L.filter (fun x => p x && !(q x))).length := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases hp : p x <;> cases hq : q x <;> simp [ih] <;> omega

private theorem enumDfs_complete {n : Nat} (H : SimpleGraph n) (hCubic : IsCubic H)
    (nextNew : Nat → Nat)
    (hNN1 : nextNew 1 = 4)
    (hNNn : nextNew n = n)
    (hNNBounds : ∀ v, 1 ≤ v → v < n → v < nextNew v ∧ nextNew v ≤ nextNew (v + 1) ∧ nextNew (v + 1) ≤ n)
    (hDiscovery : ∀ v, 1 ≤ v → ∀ (hvn : v < n) (w : Fin n), nextNew v ≤ w.val →
      (H.adj ⟨v, hvn⟩ w = true ↔ w.val < nextNew (v + 1))) :
    ∀ fuel v es,
      1 ≤ v → v ≤ n → n - v ≤ fuel →
      esMatchesUpTo H v es →
      ∃ esFinal, memTree esFinal (enumDfs n fuel v (nextNew v) es) ∧ esMatchesUpTo H n esFinal := by
  have hNN_ge4 : ∀ v, 1 ≤ v → v ≤ n → 4 ≤ nextNew v := by
    intro v hv hvn
    induction v with
    | zero => omega
    | succ v' ih =>
      by_cases h0 : v' = 0
      · subst h0; rw [show (0 : Nat) + 1 = 1 from rfl, hNN1]; omega
      · have h1 := ih (by omega) (by omega)
        have h2 := (hNNBounds v' (by omega) (by omega)).2.1
        omega
  intro fuel
  induction fuel with
  | zero =>
    intro v es hv hvn hfv hM
    have hveq : v = n := by omega
    subst hveq
    refine ⟨es, ?_, hM⟩
    simp [enumDfs, hNNn, memTree]
  | succ fuel ih =>
    intro v es hv hvn hfv hM
    by_cases heq : v = n
    · subst heq
      refine ⟨es, ?_, hM⟩
      simp [enumDfs, hNNn, memTree]
    · have hvlt : v < n := by omega
      have hB := hNNBounds v hv hvlt
      have hge4 := hNN_ge4 v hv hvn
      have hd_le := degIn_le_three hCubic hM v hvlt
      let lo := if v < 4 then 4 else v + 1
      have hlo_le : lo ≤ nextNew v := by dsimp only [lo]; split <;> omega
      have hlo_gt : v < lo := by dsimp only [lo]; split <;> omega
      -- Compare `degIn es v` with neighbors of `v` having index `< lo`
      have hdeg_lt_lo : degIn es v =
          ((finList n).filter (fun w : Fin n => H.adj ⟨v, hvlt⟩ w && decide (w.val < lo))).length := by
        rw [degIn_eq_filter hM v hvlt]
        congr 1; apply List.filter_congr; intro w _
        cases hadj : H.adj ⟨v, hvlt⟩ w
        · rfl
        · have hne : w.val ≠ v := by
            intro h; have hwv : w = ⟨v, hvlt⟩ := Fin.ext h
            rw [hwv, H.loopless] at hadj; cases hadj
          simp only [Bool.true_and]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          dsimp only [lo]; split <;> omega
      -- Split remaining neighbors (`lo ≤ w.val`) into `oldPick` (`< nextNew v`) and `newPick` (`≥ nextNew v`)
      let oldPick : List Nat := (rangeNat lo (nextNew v - lo)).filter (fun u =>
        if hu : u < n then H.adj ⟨v, hvlt⟩ ⟨u, hu⟩ else false)
      let kNew : Nat := nextNew (v + 1) - nextNew v
      let newPick : List Nat := rangeNat (nextNew v) kNew
      have hrem_len : 3 - degIn es v = oldPick.length + kNew := by
        have h3 : ((finList n).filter (fun w => H.adj ⟨v, hvlt⟩ w)).length = 3 := by
          rw [← sumFin_eq_filter_length]; exact hCubic ⟨v, hvlt⟩
        have hp1 := filter_partition_length (finList n) (fun w => H.adj ⟨v, hvlt⟩ w) (fun w => decide (w.val < lo))
        rw [h3, ← hdeg_lt_lo] at hp1
        have hp2 := filter_partition_length (finList n)
          (fun w => H.adj ⟨v, hvlt⟩ w && !(decide (w.val < lo)))
          (fun w => decide (w.val < nextNew v))
        have hOldEq : ((finList n).filter (fun w =>
            (H.adj ⟨v, hvlt⟩ w && !(decide (w.val < lo))) && decide (w.val < nextNew v))).length = oldPick.length := by
          let A := ((finList n).filter (fun w =>
            (H.adj ⟨v, hvlt⟩ w && !(decide (w.val < lo))) && decide (w.val < nextNew v))).map Fin.val
          have hAlen : A.length = ((finList n).filter (fun w =>
            (H.adj ⟨v, hvlt⟩ w && !(decide (w.val < lo))) && decide (w.val < nextNew v))).length := List.length_map ..
          rw [← hAlen]
          have hndA : A.Nodup := nodup_map_of_injOn ((nodup_finList n).filter _) (fun _ _ _ _ hxy => Fin.ext hxy)
          have hndO : oldPick.Nodup := (nodup_rangeNat lo (nextNew v - lo)).filter _
          apply nodup_length_eq_of_iff hndA hndO
          intro u
          constructor
          · intro hu
            rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
            have hf := (List.mem_filter.mp hw).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hf
            rw [List.mem_filter]
            refine ⟨mem_rangeNat.mpr ⟨by omega, by omega⟩, ?_⟩
            rw [dite_eq_left w.isLt]; exact hf.1.1
          · intro hu
            rcases List.mem_filter.mp hu with ⟨hr, hf⟩
            have hrb := mem_rangeNat.mp hr
            have hult : u < n := by have := hB.2.1; have := hB.2.2; omega
            rw [dite_eq_left hult] at hf
            refine List.mem_map.mpr ⟨⟨u, hult⟩, List.mem_filter.mpr ⟨mem_finList _, ?_⟩, rfl⟩
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
            exact ⟨⟨hf, by omega⟩, by omega⟩
        have hNewEq : ((finList n).filter (fun w =>
            (H.adj ⟨v, hvlt⟩ w && !(decide (w.val < lo))) && !(decide (w.val < nextNew v)))).length = kNew := by
          let A := ((finList n).filter (fun w =>
            (H.adj ⟨v, hvlt⟩ w && !(decide (w.val < lo))) && !(decide (w.val < nextNew v)))).map Fin.val
          have hAlen : A.length = ((finList n).filter (fun w =>
            (H.adj ⟨v, hvlt⟩ w && !(decide (w.val < lo))) && !(decide (w.val < nextNew v)))).length := List.length_map ..
          rw [← hAlen, ← length_rangeNat (nextNew v) kNew]
          have hndA : A.Nodup := nodup_map_of_injOn ((nodup_finList n).filter _) (fun _ _ _ _ hxy => Fin.ext hxy)
          have hndN : (rangeNat (nextNew v) kNew).Nodup := nodup_rangeNat ..
          apply nodup_length_eq_of_iff hndA hndN
          intro u
          constructor
          · intro hu
            rcases List.mem_map.mp hu with ⟨w, hw, rfl⟩
            have hf := (List.mem_filter.mp hw).2
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hf
            have hlt1 := (hDiscovery v hv hvlt w (by omega)).mp hf.1.1
            exact mem_rangeNat.mpr ⟨by omega, by omega⟩
          · intro hu
            have hrb := mem_rangeNat.mp hu
            dsimp only [kNew] at hrb
            have hult : u < n := by have := hB.2.2; omega
            have hadj := (hDiscovery v hv hvlt ⟨u, hult⟩ hrb.1).mpr (by dsimp only; omega)
            refine List.mem_map.mpr ⟨⟨u, hult⟩, List.mem_filter.mpr ⟨mem_finList _, ?_⟩, rfl⟩
            simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
            exact ⟨⟨hadj, by omega⟩, by omega⟩
        omega
      -- Helper: any neighbor `w` of `v` with `lo ≤ w.val` lies in `oldPick ++ newPick`
      have hmemPicks : ∀ w : Fin n, lo ≤ w.val → H.adj ⟨v, hvlt⟩ w = true → w.val ∈ oldPick ++ newPick := by
        intro w hwlo hadj
        rw [List.mem_append]
        by_cases hlt : w.val < nextNew v
        · left; rw [List.mem_filter]
          refine ⟨mem_rangeNat.mpr ⟨hwlo, by omega⟩, ?_⟩
          rw [dite_eq_left w.isLt]; exact hadj
        · right
          have hlt1 := (hDiscovery v hv hvlt w (by omega)).mp hadj
          exact mem_rangeNat.mpr ⟨by omega, by omega⟩
      have hPicks_props : ∀ u ∈ oldPick ++ newPick, ∃ hu : u < n, lo ≤ u ∧ H.adj ⟨v, hvlt⟩ ⟨u, hu⟩ = true := by
        intro u hu
        rcases List.mem_append.mp hu with ho | hn'
        · rcases List.mem_filter.mp ho with ⟨hr, hf⟩
          have hrb := mem_rangeNat.mp hr
          have hult : u < n := by have := hB.2.1; have := hB.2.2; omega
          rw [dite_eq_left hult] at hf
          exact ⟨hult, hrb.1, hf⟩
        · have hrb := mem_rangeNat.mp hn'
          dsimp only [kNew] at hrb
          have hult : u < n := by have := hB.2.2; omega
          exact ⟨hult, by omega, (hDiscovery v hv hvlt ⟨u, hult⟩ hrb.1).mpr (by dsimp only; omega)⟩
      -- Unfold one step of `enumDfs`
      have hveqF : (v == n) = false := beq_false_of_ne heq
      have hnnF : ¬ (nextNew v ≤ v) := by omega
      have hd3F : ¬ (3 < degIn es v) := by omega
      by_cases hd3 : degIn es v = 3
      · -- `degIn es v = 3`: `oldPick = []`, `kNew = 0`, no new edges from `v`
        have hk0 : kNew = 0 := by omega
        have ho0 : oldPick.length = 0 := by omega
        have hNNsame : nextNew (v + 1) = nextNew v := by omega
        have hM1 : esMatchesUpTo H (v + 1) es := by
          refine ⟨hM.1, fun a b hab => ?_, fun a b ha hb hlt hc hadj => ?_⟩
          · obtain ⟨ha, hb, hlt, hc, hadj⟩ := hM.2.1 a b hab
            exact ⟨ha, hb, hlt, by rcases hc with h1 | h2; exact Or.inl (by omega); exact Or.inr h2, hadj⟩
          · by_cases hav : a = v
            · by_cases hblo : lo ≤ b
              · exfalso
                have hadj' : H.adj ⟨v, hvlt⟩ ⟨b, hb⟩ = true := by
                  have hfv : (⟨a, ha⟩ : Fin n) = ⟨v, hvlt⟩ := Fin.ext hav
                  rwa [← hfv]
                have hm := hmemPicks ⟨b, hb⟩ hblo hadj'
                rcases List.mem_append.mp hm with h1 | h2
                · have := List.length_pos_of_mem h1; omega
                · have := mem_rangeNat.mp h2; omega
              · have hc0 : a < v ∨ (a < 4 ∧ b < 4) := by dsimp only [lo] at hblo; split at hblo <;> omega
                exact hM.2.2 a b ha hb hlt hc0 hadj
            · have hc0 : a < v ∨ (a < 4 ∧ b < 4) := by
                rcases hc with h1 | h2
                · exact Or.inl (by omega)
                · exact Or.inr h2
              exact hM.2.2 a b ha hb hlt hc0 hadj
        obtain ⟨esF, hmemF, hMF⟩ := ih (v + 1) es (by omega) (by omega) (by omega) hM1
        refine ⟨esF, ?_, hMF⟩
        simp only [enumDfs, hveqF, Bool.false_eq_true, ↓reduceIte, ite_eq_right hnnF, ite_eq_right hd3F,
          beq_iff_eq.mpr hd3]
        rwa [← hNNsame]
      · -- `degIn es v < 3`: choose `kNew` and `oldPick`
        have hd3B : (degIn es v == 3) = false := beq_false_of_ne hd3
        let need := 3 - degIn es v
        let oldCands := (rangeNat lo (nextNew v - lo)).filter (fun u => degIn es u < 3)
        let maxNew := min need (n - nextNew v)
        have hSub : List.Sublist oldPick oldCands := by
          apply filter_sublist_filter
          intro u hu hf
          have hrb := mem_rangeNat.mp hu
          have hult : u < n := by have := hB.2.1; have := hB.2.2; omega
          rw [dite_eq_left hult] at hf
          exact decide_eq_true (degIn_lt_three_of_unadded hCubic hM hvlt u hult hrb.1 hf)
        have hOldMem : oldPick ∈ combs oldCands (need - kNew) := by
          have hlen : oldPick.length = need - kNew := by omega
          rw [← hlen]; exact sublist_mem_combs hSub
        have hkNewMem : kNew ∈ rangeNat 0 (maxNew + 1) := by
          apply mem_rangeNat.mpr; dsimp only [maxNew, need, kNew]; omega
        let picks := oldPick ++ newPick
        let es2 := es ++ picks.map (fun u => (v, u))
        have hndPicks : picks.Nodup := by
          rw [List.nodup_append]
          refine ⟨(nodup_rangeNat lo (nextNew v - lo)).filter _, nodup_rangeNat .., fun x hx y hy => ?_⟩
          have hxb := mem_rangeNat.mp (List.mem_filter.mp hx).1
          have hyb := mem_rangeNat.mp hy
          omega
        have hM2 : esMatchesUpTo H (v + 1) es2 := by
          refine ⟨?_, ?_, ?_⟩
          · rw [List.nodup_append]
            refine ⟨hM.1, nodup_map_of_injOn hndPicks (fun _ _ _ _ h => (Prod.mk.inj h).2), fun p hp q hq heq => ?_⟩
            subst heq
            rcases List.mem_map.mp hq with ⟨u, hu, rfl⟩
            obtain ⟨_, _, _, hc, _⟩ := hM.2.1 v u hp
            obtain ⟨_, hulo, _⟩ := hPicks_props u hu
            dsimp only [lo] at hulo; split at hulo <;> omega
          · intro a b hab
            rcases List.mem_append.mp hab with h1 | h2
            · obtain ⟨ha, hb, hlt, hc, hadj⟩ := hM.2.1 a b h1
              exact ⟨ha, hb, hlt, by rcases hc with h | h; exact Or.inl (by omega); exact Or.inr h, hadj⟩
            · rcases List.mem_map.mp h2 with ⟨u, hu, heq⟩
              have hpa : v = a := (Prod.mk.inj heq).1
              have hpb : u = b := (Prod.mk.inj heq).2
              obtain ⟨huLt, hulo, hadj⟩ := hPicks_props u hu
              have haLt : a < n := hpa ▸ hvlt
              have hbLt : b < n := hpb ▸ huLt
              have hadj' : H.adj ⟨a, haLt⟩ ⟨b, hbLt⟩ = true := by
                have hfa : (⟨a, haLt⟩ : Fin n) = ⟨v, hvlt⟩ := Fin.ext hpa.symm
                have hfb : (⟨b, hbLt⟩ : Fin n) = ⟨u, huLt⟩ := Fin.ext hpb.symm
                rw [hfa, hfb]; exact hadj
              exact ⟨haLt, hbLt, by omega, Or.inl (by omega), hadj'⟩
          · intro a b ha hb hlt hc hadj
            rw [List.mem_append]
            by_cases hav : a = v
            · by_cases hblo : lo ≤ b
              · right
                have hadj' : H.adj ⟨v, hvlt⟩ ⟨b, hb⟩ = true := by
                  have hfv : (⟨a, ha⟩ : Fin n) = ⟨v, hvlt⟩ := Fin.ext hav
                  rwa [← hfv]
                rw [hav]
                exact List.mem_map.mpr ⟨b, hmemPicks ⟨b, hb⟩ hblo hadj', rfl⟩
              · left
                have hc0 : a < v ∨ (a < 4 ∧ b < 4) := by dsimp only [lo] at hblo; split at hblo <;> omega
                exact hM.2.2 a b ha hb hlt hc0 hadj
            · left
              have hc0 : a < v ∨ (a < 4 ∧ b < 4) := by
                rcases hc with h | h
                · exact Or.inl (by omega)
                · exact Or.inr h
              exact hM.2.2 a b ha hb hlt hc0 hadj
        have hNNadd : nextNew v + kNew = nextNew (v + 1) := by dsimp only [kNew]; omega
        obtain ⟨esF, hmemF, hMF⟩ := ih (v + 1) es2 (by omega) (by omega) (by omega) hM2
        refine ⟨esF, ?_, hMF⟩
        simp only [enumDfs, hveqF, Bool.false_eq_true, ↓reduceIte, ite_eq_right hnnF, ite_eq_right hd3F, hd3B]
        simp only [memTree, memTreeList_iff, List.mem_map]
        refine ⟨_, ⟨kNew, hkNewMem, rfl⟩, ?_⟩
        simp only [memTree, memTreeList_iff, List.mem_map]
        refine ⟨_, ⟨oldPick, hOldMem, rfl⟩, ?_⟩
        dsimp only [es2, picks, newPick] at hmemF
        rwa [hNNadd]

/-- Every connected cubic graph `G` on `n ≥ 4` vertices is isomorphic to a graph matching some
edge-list leaf in `enumCubic n`. -/
private theorem enumCubic_complete {n : Nat} (hn : 4 ≤ n) (G : SimpleGraph n)
    (hConn : IsConnected G) (hCubic : IsCubic G) :
    ∃ (H : SimpleGraph n) (σ τ : Fin n → Fin n) (es : List (Nat × Nat)),
      (∀ i, τ (σ i) = i) ∧ (∀ j, σ (τ j) = j) ∧
      (∀ u v, G.adj u v = H.adj (σ u) (σ v)) ∧
      IsCubic H ∧
      memTree es (enumCubic n) ∧
      (∀ u w : Fin n, u.val < w.val → H.adj u w = true → (u.val, w.val) ∈ es) := by
  obtain ⟨H, σ, τ, nextNew, hL, hR, hAdjIso, hCubicH, hNbr0, hShape, hNN1, hNNn, hNNB, hDisc⟩ :=
    exists_bfs_canonical hn G hConn hCubic
  have hInit : ∃ es0 ∈ ([[(0, 1), (0, 2), (0, 3)],
      [(0, 1), (0, 2), (0, 3)] ++ [(1, 2)],
      [(0, 1), (0, 2), (0, 3)] ++ [(1, 2), (2, 3)],
      [(0, 1), (0, 2), (0, 3)] ++ [(1, 2), (1, 3), (2, 3)]] : List (List (Nat × Nat))),
      esMatchesUpTo H 1 es0 := by
    have h01 : H.adj ⟨0, by omega⟩ ⟨1, by omega⟩ = true := by rw [hNbr0]; rfl
    have h02 : H.adj ⟨0, by omega⟩ ⟨2, by omega⟩ = true := by rw [hNbr0]; rfl
    have h03 : H.adj ⟨0, by omega⟩ ⟨3, by omega⟩ = true := by rw [hNbr0]; rfl
    have hcheck : ∀ es0 : List (Nat × Nat), es0.Nodup →
        (∀ a b, (a, b) ∈ es0 → a < b ∧ b < 4) →
        (∀ a b, (a, b) ∈ es0 → ∃ (ha : a < n) (hb : b < n), H.adj ⟨a, ha⟩ ⟨b, hb⟩ = true) →
        (∀ a b (ha : a < n) (hb : b < n), a < b → (a < 1 ∨ (a < 4 ∧ b < 4)) → H.adj ⟨a, ha⟩ ⟨b, hb⟩ = true → (a, b) ∈ es0) →
        esMatchesUpTo H 1 es0 := fun es0 hnd h1 h2 h3 =>
      ⟨hnd, fun a b hm => by
        obtain ⟨hlt, hb4⟩ := h1 a b hm
        obtain ⟨ha, hb, hadj⟩ := h2 a b hm
        exact ⟨ha, hb, hlt, Or.inr ⟨by omega, hb4⟩, hadj⟩, h3⟩
    rcases hShape with ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩ | ⟨h12, h13, h23⟩
    · refine ⟨[(0, 1), (0, 2), (0, 3)], by simp, hcheck _ (by decide) ?_ ?_ ?_⟩
      · intro a b hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · intro a b hm; simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
      · intro a b ha hb hlt hc hadj
        rcases hc with ha0 | ⟨ha4, hb4⟩
        · have ha' : a = 0 := by omega
          subst ha'; rw [hNbr0] at hadj; simp only [Bool.or_eq_true, beq_iff_eq] at hadj
          rcases hadj with (rfl | rfl) | rfl <;> simp
        · have h6 : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
                    (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by omega
          rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp
          · simp
          · simp
          · rw [h12] at hadj; cases hadj
          · rw [h13] at hadj; cases hadj
          · rw [h23] at hadj; cases hadj
    · refine ⟨[(0, 1), (0, 2), (0, 3)] ++ [(1, 2)], by simp, hcheck _ (by decide) ?_ ?_ ?_⟩
      · intro a b hm; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · intro a b hm; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h12⟩
      · intro a b ha hb hlt hc hadj
        rcases hc with ha0 | ⟨ha4, hb4⟩
        · have ha' : a = 0 := by omega
          subst ha'; rw [hNbr0] at hadj; simp only [Bool.or_eq_true, beq_iff_eq] at hadj
          rcases hadj with (rfl | rfl) | rfl <;> simp
        · have h6 : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
                    (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by omega
          rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp
          · simp
          · simp
          · simp
          · rw [h13] at hadj; cases hadj
          · rw [h23] at hadj; cases hadj
    · refine ⟨[(0, 1), (0, 2), (0, 3)] ++ [(1, 2), (2, 3)], by simp, hcheck _ (by decide) ?_ ?_ ?_⟩
      · intro a b hm; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · intro a b hm; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h12⟩
        · exact ⟨by omega, by omega, h23⟩
      · intro a b ha hb hlt hc hadj
        rcases hc with ha0 | ⟨ha4, hb4⟩
        · have ha' : a = 0 := by omega
          subst ha'; rw [hNbr0] at hadj; simp only [Bool.or_eq_true, beq_iff_eq] at hadj
          rcases hadj with (rfl | rfl) | rfl <;> simp
        · have h6 : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
                    (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by omega
          rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp
          · simp
          · simp
          · simp
          · rw [h13] at hadj; cases hadj
          · simp
    · refine ⟨[(0, 1), (0, 2), (0, 3)] ++ [(1, 2), (1, 3), (2, 3)], by simp, hcheck _ (by decide) ?_ ?_ ?_⟩
      · intro a b hm; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      · intro a b hm; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨by omega, by omega, h01⟩
        · exact ⟨by omega, by omega, h02⟩
        · exact ⟨by omega, by omega, h03⟩
        · exact ⟨by omega, by omega, h12⟩
        · exact ⟨by omega, by omega, h13⟩
        · exact ⟨by omega, by omega, h23⟩
      · intro a b ha hb hlt hc hadj
        rcases hc with ha0 | ⟨ha4, hb4⟩
        · have ha' : a = 0 := by omega
          subst ha'; rw [hNbr0] at hadj; simp only [Bool.or_eq_true, beq_iff_eq] at hadj
          rcases hadj with (rfl | rfl) | rfl <;> simp
        · have h6 : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
                    (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by omega
          rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  obtain ⟨es0, hes0Mem, hM0⟩ := hInit
  obtain ⟨esF, hmemF, hMF⟩ := enumDfs_complete H hCubicH nextNew hNN1 hNNn hNNB hDisc n 1 es0 (by omega) (by omega) (by omega) hM0
  rw [hNN1] at hmemF
  refine ⟨H, σ, τ, esF, hL, hR, hAdjIso, hCubicH, ?_, ?_⟩
  · unfold enumCubic; simp only [memTree, memTreeList_iff, List.mem_map]
    exact ⟨_, ⟨es0, hes0Mem, rfl⟩, hmemF⟩
  · intro u w hlt hadj
    exact hMF.2.2 u.val w.val u.isLt w.isLt hlt (Or.inl u.isLt) hadj

/-! ### Part 4: Canonical Tables & Pure-Kernel Certificates (`n = 4, 6, 8, 10`) -/

private def canons4 : List CanonSpec := [
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,2,4,3,8),(2,4,0,1,1,2,3,8),(3,8,0,1,1,2,2,4)], 3, 0, 1, 2, 4, [(1,2),(2,4)]⟩
]
private def map4 : List (Nat × List Nat) := [
  (0,[0,1,2,3])
]

private def canons6 : List CanonSpec := [
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,5,32),(3,8,0,1,4,16,5,32),(4,16,1,2,2,4,3,8),(5,32,1,2,2,4,3,8)], 3, 0, 4, 5, 6, [(1,2),(2,4)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,2,4,4,16),(2,4,0,1,1,2,5,32),(3,8,0,1,4,16,5,32),(4,16,1,2,3,8,5,32),(5,32,2,4,3,8,4,16)], 3, 0, 1, 2, 6, [(1,2),(2,4)]⟩
]
private def map6 : List (Nat × List Nat) := [
  (0,[0,1,2,3,4,5]), (1,[0,1,2,3,4,5])
]

private def canons8 : List CanonSpec := [
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,5,32),(3,8,0,1,6,64,7,128),(4,16,1,2,2,4,6,64),(5,32,1,2,2,4,7,128),(6,64,3,8,4,16,7,128),(7,128,3,8,5,32,6,64)], 3, 0, 4, 5, 8, [(1,2),(2,4)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,6,64),(4,16,1,2,2,4,7,128),(5,32,1,2,3,8,7,128),(6,64,2,4,3,8,7,128),(7,128,4,16,5,32,6,64)], 4, 0, 1, 2, 4, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,7,128),(4,16,1,2,2,4,6,64),(5,32,1,2,3,8,7,128),(6,64,2,4,4,16,7,128),(7,128,3,8,5,32,6,64)], 4, 0, 1, 2, 4, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,7,128),(4,16,1,2,2,4,7,128),(5,32,1,2,3,8,6,64),(6,64,2,4,5,32,7,128),(7,128,3,8,4,16,6,64)], 4, 0, 1, 2, 4, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,2,4,4,16),(2,4,0,1,1,2,4,16),(3,8,0,1,5,32,6,64),(4,16,1,2,2,4,7,128),(5,32,3,8,6,64,7,128),(6,64,3,8,5,32,7,128),(7,128,4,16,5,32,6,64)], 4, 0, 1, 2, 3, [(5,32),(1,2),(2,4)]⟩
]
private def map8 : List (Nat × List Nat) := [
  (0,[0,1,2,3,4,5,6,7]), (0,[0,1,2,3,4,5,7,6]), (1,[0,1,2,3,4,5,6,7]), (0,[1,0,4,5,2,3,6,7]),
  (2,[0,1,2,3,4,5,6,7]), (3,[0,1,2,3,4,5,6,7]), (2,[0,2,1,3,4,6,5,7]), (3,[0,2,1,3,4,6,5,7]),
  (1,[0,1,2,3,5,4,6,7]), (3,[0,1,2,3,5,4,6,7]), (2,[0,1,2,3,5,4,6,7]), (0,[1,0,4,5,3,2,6,7]),
  (2,[0,2,1,3,6,4,5,7]), (3,[0,2,1,3,6,4,5,7]), (0,[0,1,3,2,4,5,6,7]), (0,[0,1,3,2,4,5,7,6]),
  (2,[0,2,3,1,4,6,5,7]), (3,[0,2,3,1,4,6,5,7]), (2,[0,2,3,1,4,6,7,5]), (3,[0,2,3,1,4,6,7,5]),
  (2,[0,2,3,1,6,4,5,7]), (3,[0,2,3,1,6,4,5,7]), (2,[0,2,3,1,6,4,7,5]), (3,[0,2,3,1,6,4,7,5]),
  (0,[0,3,1,2,6,7,4,5]), (0,[0,3,1,2,6,7,5,4]), (4,[0,1,2,3,4,5,6,7]), (2,[2,4,6,0,1,7,3,5]),
  (2,[2,6,4,0,7,1,3,5]), (2,[6,2,4,7,0,1,3,5]), (2,[6,2,4,7,0,1,5,3]), (0,[3,6,7,0,4,5,1,2]),
  (4,[1,0,2,4,3,7,5,6])
]

private def canons10 : List CanonSpec := [
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,5,32),(3,8,0,1,4,16,6,64),(4,16,1,2,2,4,3,8),(5,32,1,2,2,4,7,128),(6,64,3,8,8,256,9,512),(7,128,5,32,8,256,9,512),(8,256,6,64,7,128,9,512),(9,512,6,64,7,128,8,256)], 4, 0, 1, 2, 4, [(8,256),(1,2),(2,4)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,5,32),(3,8,0,1,6,64,7,128),(4,16,1,2,2,4,5,32),(5,32,1,2,2,4,4,16),(6,64,3,8,8,256,9,512),(7,128,3,8,8,256,9,512),(8,256,6,64,7,128,9,512),(9,512,6,64,7,128,8,256)], 4, 0, 1, 2, 3, [(4,16),(8,256),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,5,32),(3,8,0,1,6,64,7,128),(4,16,1,2,2,4,6,64),(5,32,1,2,2,4,8,256),(6,64,3,8,4,16,9,512),(7,128,3,8,8,256,9,512),(8,256,5,32,7,128,9,512),(9,512,6,64,7,128,8,256)], 4, 0, 1, 2, 4, [(4,16),(5,32),(7,128)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,5,32),(3,8,0,1,6,64,7,128),(4,16,1,2,2,4,8,256),(5,32,1,2,2,4,9,512),(6,64,3,8,8,256,9,512),(7,128,3,8,8,256,9,512),(8,256,4,16,6,64,7,128),(9,512,5,32,6,64,7,128)], 3, 0, 4, 5, 10, [(1,2),(2,4)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,6,64),(4,16,1,2,2,4,7,128),(5,32,1,2,3,8,8,256),(6,64,2,4,3,8,9,512),(7,128,4,16,8,256,9,512),(8,256,5,32,7,128,9,512),(9,512,6,64,7,128,8,256)], 4, 0, 4, 5, 6, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,7,128),(4,16,1,2,2,4,5,32),(5,32,1,2,3,8,4,16),(6,64,2,4,8,256,9,512),(7,128,3,8,8,256,9,512),(8,256,6,64,7,128,9,512),(9,512,6,64,7,128,8,256)], 4, 0, 2, 3, 8, [(8,256),(1,2),(2,4)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,7,128),(4,16,1,2,2,4,6,64),(5,32,1,2,3,8,8,256),(6,64,2,4,4,16,9,512),(7,128,3,8,8,256,9,512),(8,256,5,32,7,128,9,512),(9,512,6,64,7,128,8,256)], 4, 0, 1, 2, 4, [(7,128),(1,2),(2,4)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,7,128),(4,16,1,2,2,4,7,128),(5,32,1,2,3,8,8,256),(6,64,2,4,8,256,9,512),(7,128,3,8,4,16,9,512),(8,256,5,32,6,64,9,512),(9,512,6,64,7,128,8,256)], 4, 0, 2, 5, 7, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,7,128),(4,16,1,2,2,4,8,256),(5,32,1,2,3,8,9,512),(6,64,2,4,7,128,8,256),(7,128,3,8,6,64,9,512),(8,256,4,16,6,64,9,512),(9,512,5,32,7,128,8,256)], 4, 0, 1, 2, 4, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,7,128),(4,16,1,2,2,4,8,256),(5,32,1,2,3,8,9,512),(6,64,2,4,7,128,9,512),(7,128,3,8,6,64,8,256),(8,256,4,16,7,128,9,512),(9,512,5,32,6,64,8,256)], 4, 0, 1, 2, 4, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,5,32,7,128),(4,16,1,2,2,4,8,256),(5,32,1,2,3,8,9,512),(6,64,2,4,8,256,9,512),(7,128,3,8,8,256,9,512),(8,256,4,16,6,64,7,128),(9,512,5,32,6,64,7,128)], 4, 0, 1, 2, 4, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,7,128,8,256),(4,16,1,2,2,4,5,32),(5,32,1,2,4,16,7,128),(6,64,2,4,8,256,9,512),(7,128,3,8,5,32,9,512),(8,256,3,8,6,64,9,512),(9,512,6,64,7,128,8,256)], 4, 0, 2, 3, 7, [(8,256),(1,2),(2,4)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,7,128,8,256),(4,16,1,2,2,4,7,128),(5,32,1,2,6,64,9,512),(6,64,2,4,5,32,9,512),(7,128,3,8,4,16,8,256),(8,256,3,8,7,128,9,512),(9,512,5,32,6,64,8,256)], 4, 0, 1, 2, 4, [(4,16),(5,32),(2,4)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,4,16,6,64),(3,8,0,1,7,128,8,256),(4,16,1,2,2,4,7,128),(5,32,1,2,8,256,9,512),(6,64,2,4,8,256,9,512),(7,128,3,8,4,16,9,512),(8,256,3,8,5,32,6,64),(9,512,5,32,6,64,7,128)], 4, 0, 1, 2, 4, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,6,64,7,128),(3,8,0,1,8,256,9,512),(4,16,1,2,5,32,6,64),(5,32,1,2,4,16,6,64),(6,64,2,4,4,16,5,32),(7,128,2,4,8,256,9,512),(8,256,3,8,7,128,9,512),(9,512,3,8,7,128,8,256)], 4, 0, 1, 2, 6, [(4,16),(8,256),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,6,64,7,128),(3,8,0,1,8,256,9,512),(4,16,1,2,5,32,6,64),(5,32,1,2,4,16,7,128),(6,64,2,4,4,16,8,256),(7,128,2,4,5,32,9,512),(8,256,3,8,6,64,9,512),(9,512,3,8,7,128,8,256)], 3, 0, 6, 7, 10, [(1,2),(2,4)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,6,64,7,128),(3,8,0,1,8,256,9,512),(4,16,1,2,5,32,6,64),(5,32,1,2,4,16,8,256),(6,64,2,4,4,16,7,128),(7,128,2,4,6,64,9,512),(8,256,3,8,5,32,9,512),(9,512,3,8,7,128,8,256)], 4, 1, 2, 5, 7, [(4,16),(3,8),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,4,16,5,32),(2,4,0,1,6,64,7,128),(3,8,0,1,8,256,9,512),(4,16,1,2,6,64,8,256),(5,32,1,2,7,128,9,512),(6,64,2,4,4,16,9,512),(7,128,2,4,5,32,8,256),(8,256,3,8,4,16,7,128),(9,512,3,8,5,32,6,64)], 4, 0, 4, 7, 9, [(4,16),(2,4),(1,2)]⟩,
  ⟨[(0,1,1,2,2,4,3,8),(1,2,0,1,2,4,4,16),(2,4,0,1,1,2,4,16),(3,8,0,1,5,32,6,64),(4,16,1,2,2,4,7,128),(5,32,3,8,6,64,8,256),(6,64,3,8,5,32,9,512),(7,128,4,16,8,256,9,512),(8,256,5,32,7,128,9,512),(9,512,6,64,7,128,8,256)], 4, 0, 1, 2, 3, [(5,32),(1,2),(2,4)]⟩
]
private def map10_0a : List (Nat × List Nat) := [
  (0,[0,1,2,3,4,5,6,7,8,9]), (0,[0,1,2,3,5,4,6,7,8,9]), (1,[0,1,2,3,4,5,6,7,8,9]), (2,[0,1,2,3,4,5,6,7,8,9]),
  (2,[0,1,2,3,4,5,7,6,8,9]), (2,[0,1,2,3,5,4,6,7,8,9]), (2,[0,1,2,3,5,4,7,6,8,9]), (0,[3,0,4,6,1,2,8,9,5,7]),
  (2,[5,1,2,8,0,4,7,9,3,6]), (2,[5,1,2,8,0,4,9,7,3,6]), (3,[0,1,2,3,4,5,6,7,8,9])
]
private def map10_0b : List (Nat × List Nat) := [
  (0,[0,1,3,2,4,5,6,7,8,9]), (0,[0,3,1,2,4,6,5,8,9,7]), (4,[0,1,2,3,4,5,6,7,8,9]), (2,[1,0,4,5,2,3,6,8,7,9]),
  (2,[1,0,5,4,2,3,8,6,7,9]), (2,[1,5,0,4,2,8,3,6,7,9]), (2,[1,5,0,4,2,8,3,6,9,7]), (3,[1,0,4,5,2,3,8,9,6,7]),
  (5,[0,1,2,3,4,5,6,7,8,9]), (6,[0,1,2,3,4,5,6,7,8,9]), (7,[0,1,2,3,4,5,6,7,8,9]), (7,[0,1,3,2,5,4,7,6,8,9]),
  (6,[0,1,3,2,5,4,7,6,8,9]), (4,[1,0,4,5,2,3,7,8,6,9]), (8,[0,1,2,3,4,5,6,7,8,9]), (9,[0,1,2,3,4,5,6,7,8,9]),
  (10,[0,1,2,3,4,5,6,7,8,9]), (6,[0,2,1,3,4,6,5,7,9,8]), (5,[0,2,1,3,4,6,5,7,8,9]), (7,[0,2,1,3,4,6,5,7,8,9]),
  (7,[0,2,1,3,4,6,5,7,9,8]), (8,[0,2,1,3,4,6,5,7,8,9]), (7,[0,3,1,2,5,7,4,6,8,9]), (4,[1,4,0,5,2,7,3,8,6,9]),
  (9,[0,2,1,3,4,6,5,7,8,9]), (6,[0,3,1,2,5,7,4,6,8,9]), (10,[0,2,1,3,4,6,5,7,8,9]), (5,[2,4,0,6,1,5,3,8,9,7]),
  (11,[0,1,2,3,4,5,6,7,8,9]), (11,[0,1,2,3,4,5,6,8,7,9]), (2,[3,7,6,0,9,8,4,1,2,5]), (11,[2,4,0,6,1,5,3,8,9,7]),
  (11,[2,4,0,6,1,5,3,9,8,7]), (2,[3,6,7,0,9,4,8,1,2,5]), (5,[2,0,4,6,1,3,5,8,9,7]), (11,[0,2,1,3,4,6,5,8,7,9]),
  (11,[2,0,4,6,1,3,5,8,9,7]), (11,[0,2,1,3,4,6,5,7,8,9]), (11,[2,0,4,6,1,3,5,9,8,7]), (9,[6,7,9,2,8,3,5,4,0,1]),
  (9,[6,9,7,2,8,5,3,4,0,1]), (12,[0,1,2,3,4,5,6,7,8,9]), (7,[3,0,5,7,1,2,8,4,9,6]), (7,[3,5,0,7,1,8,2,4,9,6]),
  (13,[0,1,2,3,4,5,6,7,8,9]), (9,[6,7,9,2,8,3,5,0,4,1]), (9,[6,9,7,2,8,5,3,0,4,1]), (12,[0,1,2,3,4,5,6,8,7,9]),
  (13,[0,1,2,3,4,5,6,8,7,9]), (7,[3,5,0,7,1,8,2,9,4,6]), (7,[3,0,5,7,1,2,8,9,4,6]), (13,[1,0,4,5,2,3,7,8,9,6]),
  (7,[2,4,0,6,1,7,3,9,8,5]), (13,[1,0,4,5,2,3,7,9,8,6]), (7,[2,4,0,6,1,7,3,8,9,5]), (7,[2,0,4,6,1,3,7,9,8,5]),
  (7,[2,0,4,6,1,3,7,8,9,5]), (9,[2,4,0,6,1,8,3,7,9,5]), (9,[2,4,0,6,1,8,3,9,7,5]), (9,[2,0,4,6,1,3,8,7,9,5]),
  (4,[4,1,2,7,0,5,6,8,9,3]), (9,[2,0,4,6,1,3,8,9,7,5]), (4,[4,1,2,7,0,5,6,9,8,3])
]
private def map10_0c : List (Nat × List Nat) := [
  (0,[0,1,3,2,5,4,6,7,8,9]), (4,[0,1,2,3,5,4,6,8,7,9]), (0,[0,3,1,2,6,4,5,8,9,7]), (5,[0,1,2,3,5,4,6,7,8,9]),
  (7,[0,1,3,2,4,5,7,6,8,9]), (6,[0,1,3,2,4,5,7,6,8,9]), (6,[0,1,2,3,5,4,6,7,8,9]), (7,[0,1,2,3,5,4,6,7,8,9]),
  (4,[1,0,4,5,3,2,7,8,6,9]), (9,[0,1,2,3,5,4,6,7,9,8]), (8,[0,1,2,3,5,4,6,7,9,8]), (10,[0,1,2,3,5,4,6,7,9,8]),
  (2,[1,0,4,5,3,2,6,8,7,9]), (2,[1,0,5,4,3,2,8,6,7,9]), (2,[1,5,0,4,8,2,3,6,7,9]), (2,[1,5,0,4,8,2,3,6,9,7]),
  (3,[1,0,4,5,3,2,8,9,6,7]), (6,[0,2,1,3,6,4,5,7,9,8]), (7,[0,3,1,2,7,5,4,6,9,8]), (8,[0,2,1,3,6,4,5,7,8,9]),
  (9,[0,2,1,3,6,4,5,7,9,8]), (4,[1,4,0,5,7,2,3,8,9,6]), (5,[0,2,1,3,6,4,5,7,8,9]), (7,[0,2,1,3,6,4,5,7,8,9]),
  (7,[0,2,1,3,6,4,5,7,9,8]), (6,[0,3,1,2,7,5,4,6,8,9]), (10,[0,2,1,3,6,4,5,7,8,9]), (6,[0,3,1,2,7,5,4,6,9,8]),
  (10,[0,2,1,3,6,4,5,7,9,8]), (5,[2,4,0,6,5,1,3,8,9,7]), (11,[0,1,2,3,5,4,6,7,8,9]), (11,[0,1,2,3,5,4,6,8,7,9]),
  (9,[6,7,9,2,3,8,5,0,4,1]), (13,[1,0,4,5,3,2,7,8,9,6]), (7,[2,4,0,6,7,1,3,9,8,5]), (9,[6,7,9,2,3,8,5,4,0,1]),
  (13,[1,0,4,5,3,2,7,9,8,6]), (7,[2,4,0,6,7,1,3,8,9,5]), (2,[3,6,7,0,4,9,8,1,2,5]), (9,[2,4,0,6,8,1,3,7,9,5]),
  (9,[2,4,0,6,8,1,3,9,7,5]), (2,[3,7,6,0,8,9,4,1,2,5]), (11,[2,4,0,6,5,1,3,8,9,7]), (11,[2,4,0,6,5,1,3,9,8,7]),
  (5,[2,0,4,6,3,1,5,8,9,7]), (9,[6,9,7,2,5,8,3,4,0,1]), (12,[0,1,2,3,5,4,6,7,8,9]), (9,[6,9,7,2,5,8,3,0,4,1]),
  (12,[0,1,2,3,5,4,6,8,7,9]), (7,[2,0,4,6,3,1,7,9,8,5]), (7,[2,0,4,6,3,1,7,8,9,5]), (11,[0,2,1,3,6,4,5,8,7,9]),
  (11,[2,0,4,6,3,1,5,8,9,7]), (7,[3,0,5,7,2,1,8,4,9,6]), (13,[0,1,2,3,5,4,6,8,7,9]), (7,[3,5,0,7,8,1,2,9,4,6]),
  (9,[2,0,4,6,3,1,8,7,9,5]), (4,[4,1,2,7,5,0,6,8,9,3]), (11,[0,2,1,3,6,4,5,7,8,9]), (11,[2,0,4,6,3,1,5,9,8,7]),
  (7,[3,5,0,7,8,1,2,4,9,6]), (13,[0,1,2,3,5,4,6,7,8,9]), (7,[3,0,5,7,2,1,8,9,4,6]), (9,[2,0,4,6,3,1,8,9,7,5]),
  (4,[4,1,2,7,5,0,6,9,8,3])
]
private def map10_0d0 : List (Nat × List Nat) := [
  (1,[0,1,3,2,4,5,6,7,8,9]), (2,[0,1,3,2,4,5,6,7,8,9]), (2,[0,1,3,2,4,5,7,6,8,9]), (2,[0,1,3,2,5,4,6,7,8,9]),
  (2,[0,1,3,2,5,4,7,6,8,9]), (0,[3,0,6,4,1,2,8,9,5,7]), (2,[5,1,8,2,0,4,7,9,3,6]), (2,[5,1,8,2,0,4,9,7,3,6]),
  (3,[0,1,3,2,4,5,6,7,8,9]), (6,[0,2,3,1,4,6,5,7,9,8]), (5,[0,2,3,1,4,6,5,7,8,9]), (7,[0,2,3,1,4,6,5,7,8,9]),
  (7,[0,2,3,1,4,6,5,7,9,8]), (8,[0,2,3,1,4,6,5,7,8,9]), (7,[0,3,2,1,5,7,4,6,8,9]), (4,[1,4,5,0,2,7,3,8,6,9]),
  (9,[0,2,3,1,4,6,5,7,8,9]), (6,[0,3,2,1,5,7,4,6,8,9]), (10,[0,2,3,1,4,6,5,7,8,9]), (6,[0,2,3,1,4,6,7,5,9,8]),
  (7,[0,2,3,1,4,6,7,5,9,8]), (7,[0,2,3,1,4,6,7,5,8,9]), (5,[0,2,3,1,4,6,7,5,8,9]), (8,[0,2,3,1,4,6,7,5,8,9]),
  (9,[0,2,3,1,4,6,7,5,8,9]), (4,[1,4,5,0,2,7,8,3,6,9]), (7,[0,3,2,1,5,7,6,4,8,9]), (6,[0,3,2,1,5,7,6,4,8,9]),
  (10,[0,2,3,1,4,6,7,5,8,9]), (6,[0,2,3,1,6,4,5,7,9,8]), (7,[0,3,2,1,7,5,4,6,9,8]), (8,[0,2,3,1,6,4,5,7,8,9]),
  (9,[0,2,3,1,6,4,5,7,9,8]), (4,[1,4,5,0,7,2,3,8,9,6]), (5,[0,2,3,1,6,4,5,7,8,9]), (7,[0,2,3,1,6,4,5,7,8,9]),
  (7,[0,2,3,1,6,4,5,7,9,8]), (6,[0,3,2,1,7,5,4,6,8,9]), (10,[0,2,3,1,6,4,5,7,8,9]), (6,[0,3,2,1,7,5,4,6,9,8]),
  (10,[0,2,3,1,6,4,5,7,9,8]), (6,[0,2,3,1,6,4,7,5,9,8]), (8,[0,2,3,1,6,4,7,5,8,9]), (4,[1,4,5,0,7,2,8,3,9,6]),
  (9,[0,2,3,1,6,4,7,5,9,8]), (7,[0,3,2,1,7,5,6,4,9,8]), (7,[0,2,3,1,6,4,7,5,9,8]), (7,[0,2,3,1,6,4,7,5,8,9]),
  (5,[0,2,3,1,6,4,7,5,8,9]), (6,[0,3,2,1,7,5,6,4,8,9]), (10,[0,2,3,1,6,4,7,5,8,9]), (6,[0,3,2,1,7,5,6,4,9,8]),
  (10,[0,2,3,1,6,4,7,5,9,8]), (0,[3,6,0,4,8,9,1,2,7,5]), (2,[5,8,1,2,7,9,0,4,3,6]), (2,[5,8,1,2,7,9,4,0,3,6]),
  (2,[0,3,1,2,6,7,4,5,9,8]), (2,[0,3,1,2,6,7,5,4,9,8]), (2,[0,3,1,2,7,6,4,5,9,8]), (2,[0,3,1,2,7,6,4,5,8,9]),
  (2,[0,3,1,2,7,6,5,4,9,8]), (2,[0,3,1,2,7,6,5,4,8,9]), (1,[0,3,1,2,6,7,4,5,8,9]), (3,[0,3,1,2,6,7,4,5,8,9]),
  (3,[0,3,1,2,6,7,4,5,9,8])
]
private def map10_0d1 : List (Nat × List Nat) := [
  (11,[0,1,3,2,4,5,7,8,6,9]), (11,[0,1,3,2,4,5,8,7,6,9]), (5,[2,4,6,0,1,5,8,9,3,7]), (11,[2,4,6,0,1,5,8,9,3,7]),
  (11,[2,4,6,0,1,5,9,8,3,7]), (2,[3,7,0,6,9,8,1,2,4,5]), (9,[6,7,2,9,8,3,4,0,5,1]), (7,[3,0,7,5,1,2,4,9,8,6]),
  (7,[3,5,7,0,1,8,4,9,2,6]), (13,[0,1,3,2,4,5,7,8,6,9]), (12,[0,1,3,2,4,5,7,8,6,9]), (9,[6,9,2,7,8,5,4,0,3,1]),
  (9,[6,7,2,9,8,3,0,4,5,1]), (13,[0,1,3,2,4,5,8,7,6,9]), (7,[3,5,7,0,1,8,9,4,2,6]), (7,[3,0,7,5,1,2,9,4,8,6]),
  (12,[0,1,3,2,4,5,8,7,6,9]), (9,[6,9,2,7,8,5,0,4,3,1]), (2,[3,6,0,7,9,4,1,2,8,5]), (11,[2,0,6,4,1,3,8,9,5,7]),
  (11,[0,2,3,1,4,6,8,7,5,9]), (11,[2,0,6,4,1,3,9,8,5,7]), (11,[0,2,3,1,4,6,7,8,5,9]), (5,[2,0,6,4,1,3,8,9,5,7]),
  (9,[2,4,6,0,1,8,7,9,3,5]), (9,[2,4,6,0,1,8,9,7,3,5]), (7,[2,4,6,0,1,7,9,8,3,5]), (13,[1,0,5,4,2,3,8,9,7,6]),
  (4,[4,1,7,2,0,5,8,9,6,3]), (9,[2,0,6,4,1,3,7,9,8,5]), (7,[2,4,6,0,1,7,8,9,3,5]), (13,[1,0,5,4,2,3,9,8,7,6]),
  (4,[4,1,7,2,0,5,9,8,6,3]), (9,[2,0,6,4,1,3,9,7,8,5]), (7,[2,0,6,4,1,3,9,8,7,5]), (7,[2,0,6,4,1,3,8,9,7,5]),
  (11,[0,1,3,2,5,4,7,8,6,9]), (11,[0,1,3,2,5,4,8,7,6,9]), (5,[2,4,6,0,5,1,8,9,3,7]), (2,[3,6,0,7,4,9,1,2,8,5]),
  (9,[2,4,6,0,8,1,7,9,3,5]), (9,[2,4,6,0,8,1,9,7,3,5]), (9,[6,7,2,9,3,8,0,4,5,1]), (7,[2,4,6,0,7,1,9,8,3,5]),
  (13,[1,0,5,4,3,2,8,9,7,6]), (9,[6,7,2,9,3,8,4,0,5,1]), (7,[2,4,6,0,7,1,8,9,3,5]), (13,[1,0,5,4,3,2,9,8,7,6]),
  (11,[2,4,6,0,5,1,8,9,3,7]), (11,[2,4,6,0,5,1,9,8,3,7]), (2,[3,7,0,6,8,9,1,2,4,5]), (7,[3,0,7,5,2,1,4,9,8,6]),
  (13,[0,1,3,2,5,4,8,7,6,9]), (7,[3,5,7,0,8,1,9,4,2,6]), (11,[2,0,6,4,3,1,8,9,5,7]), (11,[0,2,3,1,6,4,8,7,5,9]),
  (4,[4,1,7,2,5,0,8,9,6,3]), (9,[2,0,6,4,3,1,7,9,8,5]), (7,[3,5,7,0,8,1,4,9,2,6]), (13,[0,1,3,2,5,4,7,8,6,9]),
  (7,[3,0,7,5,2,1,9,4,8,6]), (11,[2,0,6,4,3,1,9,8,5,7]), (11,[0,2,3,1,6,4,7,8,5,9]), (4,[4,1,7,2,5,0,9,8,6,3]),
  (9,[2,0,6,4,3,1,9,7,8,5]), (12,[0,1,3,2,5,4,7,8,6,9]), (9,[6,9,2,7,5,8,4,0,3,1]), (12,[0,1,3,2,5,4,8,7,6,9]),
  (9,[6,9,2,7,5,8,0,4,3,1]), (5,[2,0,6,4,3,1,8,9,5,7]), (7,[2,0,6,4,3,1,9,8,7,5]), (7,[2,0,6,4,3,1,8,9,7,5]),
  (12,[0,3,1,2,7,8,4,5,6,9]), (4,[4,7,1,2,8,9,0,5,6,3]), (11,[2,6,0,4,8,9,1,3,5,7]), (7,[2,6,4,0,9,8,1,7,3,5]),
  (4,[4,7,1,2,9,8,0,5,6,3]), (11,[2,6,4,0,8,9,1,5,3,7]), (7,[2,6,0,4,9,8,1,3,7,5]), (7,[3,7,0,5,4,9,1,2,8,6]),
  (7,[3,7,5,0,4,9,1,8,2,6]), (13,[0,3,1,2,8,7,4,5,6,9]), (9,[2,6,4,0,7,9,1,8,3,5]), (9,[2,6,0,4,7,9,1,3,8,5]),
  (12,[0,3,1,2,8,7,4,5,6,9]), (11,[2,6,0,4,9,8,1,3,5,7]), (7,[2,6,4,0,8,9,1,7,3,5]), (11,[2,6,4,0,9,8,1,5,3,7]),
  (7,[2,6,0,4,8,9,1,3,7,5]), (5,[2,6,4,0,8,9,1,5,3,7]), (5,[2,6,0,4,8,9,1,3,5,7]), (13,[0,3,1,2,7,8,4,5,6,9]),
  (9,[6,2,7,9,4,0,8,3,5,1]), (9,[6,2,9,7,4,0,8,5,3,1]), (7,[3,7,5,0,9,4,1,8,2,6]), (9,[6,2,7,9,0,4,8,3,5,1]),
  (9,[2,6,4,0,9,7,1,8,3,5]), (2,[3,0,6,7,1,2,9,4,8,5]), (11,[0,3,1,2,7,8,4,5,6,9]), (11,[0,3,2,1,8,7,4,6,5,9]),
  (13,[1,5,0,4,8,9,2,3,7,6]), (7,[3,7,0,5,9,4,1,2,8,6]), (9,[6,2,9,7,0,4,8,5,3,1]), (9,[2,6,0,4,9,7,1,3,8,5]),
  (11,[0,3,1,2,8,7,4,5,6,9]), (11,[0,3,2,1,7,8,4,6,5,9]), (13,[1,5,0,4,9,8,2,3,7,6]), (2,[3,0,7,6,1,2,9,8,4,5]),
  (4,[4,7,1,2,8,9,5,0,6,3]), (7,[2,6,4,0,9,8,7,1,3,5]), (11,[2,6,0,4,8,9,3,1,5,7]), (12,[0,3,1,2,7,8,5,4,6,9]),
  (4,[4,7,1,2,9,8,5,0,6,3]), (11,[2,6,4,0,8,9,5,1,3,7]), (7,[2,6,0,4,9,8,3,1,7,5]), (7,[3,7,0,5,4,9,2,1,8,6]),
  (9,[2,6,4,0,7,9,8,1,3,5]), (13,[0,3,1,2,8,7,5,4,6,9]), (9,[2,6,0,4,7,9,3,1,8,5]), (7,[3,7,5,0,4,9,8,1,2,6]),
  (7,[2,6,4,0,8,9,7,1,3,5]), (11,[2,6,0,4,9,8,3,1,5,7]), (12,[0,3,1,2,8,7,5,4,6,9]), (11,[2,6,4,0,9,8,5,1,3,7]),
  (7,[2,6,0,4,8,9,3,1,7,5]), (5,[2,6,4,0,8,9,5,1,3,7]), (5,[2,6,0,4,8,9,3,1,5,7]), (9,[2,6,4,0,9,7,8,1,3,5]),
  (2,[3,0,6,7,1,2,4,9,8,5]), (7,[3,7,5,0,9,4,8,1,2,6]), (9,[6,2,7,9,0,4,3,8,5,1]), (11,[0,3,1,2,7,8,5,4,6,9]),
  (13,[1,5,0,4,8,9,3,2,7,6]), (11,[0,3,2,1,8,7,6,4,5,9]), (13,[0,3,1,2,7,8,5,4,6,9]), (9,[6,2,7,9,4,0,3,8,5,1]),
  (9,[6,2,9,7,4,0,5,8,3,1]), (7,[3,7,0,5,9,4,2,1,8,6]), (9,[2,6,0,4,9,7,3,1,8,5]), (11,[0,3,1,2,8,7,5,4,6,9]),
  (13,[1,5,0,4,9,8,3,2,7,6]), (11,[0,3,2,1,7,8,6,4,5,9]), (9,[6,2,9,7,0,4,5,8,3,1]), (2,[3,0,7,6,1,2,8,9,4,5])
]
private def map10_0d2 : List (Nat × List Nat) := [
  (14,[0,1,2,3,4,5,6,7,8,9]), (15,[0,1,2,3,4,5,6,7,8,9]), (15,[0,1,2,3,4,5,6,7,9,8]), (16,[0,1,2,3,4,5,6,7,8,9]),
  (7,[7,9,3,4,8,6,5,0,2,1]), (16,[0,1,2,3,4,5,6,7,9,8]), (7,[7,9,3,4,8,6,5,0,1,2]), (15,[0,1,2,3,4,5,7,6,9,8]),
  (15,[0,1,2,3,4,5,7,6,8,9]), (14,[0,1,2,3,4,5,7,6,8,9]), (16,[0,1,2,3,4,5,7,6,8,9]), (7,[7,9,3,4,8,6,0,5,2,1]),
  (16,[0,1,2,3,4,5,7,6,9,8]), (7,[7,9,3,4,8,6,0,5,1,2]), (16,[0,1,2,3,5,4,6,7,8,9]), (7,[7,9,3,4,6,8,5,0,2,1]),
  (16,[0,1,2,3,5,4,7,6,8,9]), (7,[7,9,3,4,6,8,0,5,2,1]), (14,[0,1,3,2,4,5,8,9,6,7]), (15,[0,1,3,2,4,5,8,9,6,7]),
  (15,[0,1,3,2,4,5,9,8,6,7]), (16,[0,1,2,3,5,4,6,7,9,8]), (7,[7,9,3,4,6,8,5,0,1,2]), (16,[0,1,2,3,5,4,7,6,9,8]),
  (7,[7,9,3,4,6,8,0,5,1,2]), (15,[0,1,3,2,4,5,9,8,7,6]), (15,[0,1,3,2,4,5,8,9,7,6]), (14,[0,1,3,2,4,5,8,9,7,6]),
  (7,[7,3,4,9,0,5,1,2,8,6]), (7,[7,3,4,9,0,5,1,2,6,8]), (7,[7,3,4,9,0,5,2,1,8,6]), (7,[7,3,4,9,0,5,2,1,6,8]),
  (14,[0,2,1,3,6,7,4,5,8,9]), (13,[3,7,0,8,4,9,1,2,5,6]), (13,[3,7,0,8,4,9,1,2,6,5]), (7,[7,3,4,9,5,0,1,2,8,6]),
  (13,[3,0,7,8,1,2,4,9,5,6]), (13,[3,0,8,7,1,2,5,6,4,9]), (15,[0,2,1,3,6,7,4,5,8,9]), (15,[2,0,6,7,1,3,4,8,5,9]),
  (17,[0,1,2,3,4,5,6,7,8,9]), (7,[7,3,9,4,5,0,8,6,1,2]), (7,[7,3,4,9,5,0,1,2,6,8]), (13,[3,0,7,8,1,2,4,9,6,5]),
  (15,[0,2,1,3,6,7,4,5,9,8]), (17,[0,1,2,3,4,5,6,7,9,8]), (15,[2,0,6,7,1,3,4,8,9,5]), (13,[3,0,8,7,1,2,5,6,9,4]),
  (7,[7,3,9,4,5,0,8,6,2,1]), (7,[7,3,4,9,5,0,2,1,8,6]), (13,[3,0,8,7,1,2,6,5,4,9]), (15,[0,2,1,3,6,7,5,4,8,9]),
  (17,[0,1,2,3,4,5,7,6,8,9]), (15,[2,0,6,7,1,3,8,4,5,9]), (13,[3,0,7,8,1,2,9,4,5,6]), (7,[7,3,9,4,5,0,6,8,1,2]),
  (7,[7,3,4,9,5,0,2,1,6,8]), (15,[0,2,1,3,6,7,5,4,9,8]), (15,[2,0,6,7,1,3,8,4,9,5]), (17,[0,1,2,3,4,5,7,6,9,8]),
  (13,[3,0,8,7,1,2,6,5,9,4]), (13,[3,0,7,8,1,2,9,4,6,5]), (7,[7,3,9,4,5,0,6,8,2,1]), (14,[0,2,1,3,7,6,4,5,8,9]),
  (13,[3,7,0,8,9,4,1,2,5,6]), (13,[3,7,0,8,9,4,1,2,6,5]), (7,[7,3,9,4,0,5,8,6,1,2]), (7,[7,3,9,4,0,5,8,6,2,1]),
  (7,[7,3,9,4,0,5,6,8,1,2]), (7,[7,3,9,4,0,5,6,8,2,1])
]
private def map10_123 : List (Nat × List Nat) := [
  (1,[1,4,5,0,2,3,6,7,8,9]), (14,[1,4,5,0,6,2,3,7,8,9]), (14,[1,4,5,0,6,3,2,8,9,7]), (18,[0,1,2,3,4,5,6,7,8,9]),
  (5,[6,8,9,2,7,0,4,3,1,5]), (5,[6,8,9,2,7,4,0,3,1,5]), (5,[6,8,9,2,7,4,0,3,5,1]), (0,[6,8,9,3,7,0,4,5,1,2]),
  (5,[1,4,5,0,2,3,6,7,8,9]), (5,[4,1,5,2,0,3,6,7,8,9]), (18,[5,6,3,8,9,0,7,1,2,4]), (11,[1,4,5,0,2,7,3,6,9,8]),
  (11,[4,1,5,2,0,7,6,3,9,8]), (6,[2,4,6,0,1,9,3,5,7,8]), (6,[2,4,6,0,1,9,3,5,8,7]), (2,[7,9,8,3,6,5,0,4,1,2]),
  (5,[4,5,1,2,3,0,6,7,8,9]), (11,[1,5,4,0,7,2,3,9,6,8]), (18,[5,3,6,8,0,9,7,1,2,4]), (11,[4,5,1,2,7,0,6,3,9,8]),
  (11,[4,5,1,2,7,0,6,9,3,8]), (2,[7,8,9,3,5,6,0,1,2,4]), (6,[2,6,4,0,9,1,3,7,8,5]), (6,[2,6,4,0,9,1,3,8,7,5]),
  (11,[5,1,4,7,0,2,3,9,6,8]), (11,[5,1,4,7,0,2,9,3,6,8]), (12,[3,7,8,0,4,9,1,2,5,6]), (12,[3,7,8,0,4,9,1,2,6,5]),
  (11,[5,4,1,7,2,0,3,9,6,8]), (11,[5,4,1,7,2,0,9,3,6,8]), (18,[3,5,6,0,8,9,1,2,7,4]), (6,[6,2,4,9,0,1,7,8,3,5]),
  (6,[6,2,4,9,0,1,8,7,3,5]), (2,[8,7,9,5,3,6,1,2,0,4]), (4,[7,8,9,4,5,6,1,2,3,0]), (15,[1,4,5,0,6,7,2,3,8,9]),
  (16,[1,4,5,0,6,8,2,3,7,9]), (7,[9,6,8,7,2,5,4,3,0,1]), (16,[4,1,5,6,0,8,2,7,3,9]), (7,[6,9,8,2,7,5,4,0,3,1]),
  (4,[7,8,9,4,5,6,2,1,3,0]), (7,[9,6,8,7,2,5,3,4,0,1]), (16,[1,4,5,0,6,8,3,2,7,9]), (15,[1,4,5,0,6,7,3,2,8,9]),
  (16,[4,1,5,6,0,8,7,2,3,9]), (7,[6,9,8,2,7,5,0,4,3,1]), (12,[3,8,7,0,9,4,1,2,5,6]), (12,[3,8,7,0,9,4,1,2,6,5]),
  (16,[4,5,1,6,8,0,2,7,3,9]), (7,[6,8,9,2,5,7,4,0,3,1]), (16,[4,5,1,6,8,0,2,7,9,3]), (7,[6,8,9,2,5,7,4,0,1,3]),
  (16,[4,5,1,6,8,0,7,2,3,9]), (7,[6,8,9,2,5,7,0,4,3,1]), (16,[4,5,1,6,8,0,7,2,9,3]), (7,[6,8,9,2,5,7,0,4,1,3]),
  (12,[8,3,7,9,0,4,5,6,1,2]), (12,[8,3,7,9,0,4,5,6,2,1]), (1,[4,1,5,2,0,3,6,7,8,9]), (14,[4,1,5,6,0,2,3,7,8,9]),
  (5,[8,6,9,7,2,3,0,4,5,1]), (5,[8,6,9,7,2,3,4,0,5,1]), (18,[1,0,2,4,3,7,5,6,8,9]), (18,[1,0,2,4,3,7,5,6,9,8]),
  (0,[8,6,9,7,3,5,0,4,1,2])
]

private def map10 : List (Nat × List Nat) :=
  map10_0a ++ (map10_0b ++ (map10_0c ++ (map10_0d0 ++ (map10_0d1 ++ (map10_0d2 ++ map10_123)))))

private theorem cert_canons4 : canons4.all (checkCanon 4) = true := by decide
private theorem cert_leaves4 : checkTree 4 canons4 (enumCubic 4) map4 = some [] := by decide

private theorem cert_canons6 : canons6.all (checkCanon 6) = true := by decide
private theorem cert_leaves6 : checkTree 6 canons6 (enumCubic 6) map6 = some [] := by decide

private theorem cert_canons8 : canons8.all (checkCanon 8) = true := by decide
private theorem cert_leaves8 : checkTree 8 canons8 (enumCubic 8) map8 = some [] := by decide

private theorem cert_canons10 : canons10.all (checkCanon 10) = true := by decide

private def base10_2 : List (Nat × Nat) := [(0,1),(0,2),(0,3),(1,4),(1,5)]
private def base10_0d : List (Nat × Nat) := base10_2 ++ [(2,6),(2,7)]

private def t10_0a : LeafTree (List (Nat × Nat)) := enumDfs 10 8 3 6 (base10_2 ++ [(2,4),(2,5)])
private def t10_0b : LeafTree (List (Nat × Nat)) := enumDfs 10 8 3 7 (base10_2 ++ [(2,4),(2,6)])
private def t10_0c : LeafTree (List (Nat × Nat)) := enumDfs 10 8 3 7 (base10_2 ++ [(2,5),(2,6)])
private def t10_0d0 : LeafTree (List (Nat × Nat)) :=
  .node ((combs [4,5,6,7] 2).map (fun oldPick => enumDfs 10 7 4 8 (base10_0d ++ oldPick.map (fun u => (3, u)))))
private def t10_0d1 : LeafTree (List (Nat × Nat)) :=
  .node ((combs [4,5,6,7] 1).map (fun oldPick => enumDfs 10 7 4 9 (base10_0d ++ (oldPick ++ [8]).map (fun u => (3, u)))))
private def t10_0d2 : LeafTree (List (Nat × Nat)) :=
  .node ((combs [4,5,6,7] 0).map (fun oldPick => enumDfs 10 7 4 10 (base10_0d ++ (oldPick ++ [8, 9]).map (fun u => (3, u)))))

private theorem cert_leaves10_0a : checkTree 10 canons10 t10_0a map10_0a = some [] := by decide
private theorem cert_leaves10_0b : checkTree 10 canons10 t10_0b map10_0b = some [] := by decide
private theorem cert_leaves10_0c : checkTree 10 canons10 t10_0c map10_0c = some [] := by decide
private theorem cert_leaves10_0d0 : checkTree 10 canons10 t10_0d0 map10_0d0 = some [] := by decide
private theorem cert_leaves10_0d1 : checkTree 10 canons10 t10_0d1 map10_0d1 = some [] := by decide
private theorem cert_leaves10_0d2 : checkTree 10 canons10 t10_0d2 map10_0d2 = some [] := by decide
private theorem cert_leaves10_123 :
    checkTreeList 10 canons10
      [enumDfs 10 10 1 4 [(0,1),(0,2),(0,3),(1,2)],
       enumDfs 10 10 1 4 [(0,1),(0,2),(0,3),(1,2),(2,3)],
       enumDfs 10 10 1 4 [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]] map10_123 = some [] := by decide

private theorem enumDfs_step (n fuel v nextNew : Nat) (es : List (Nat × Nat)) :
    enumDfs n (fuel + 1) v nextNew es =
      if v == n then
        if nextNew == n then .leaf es else .empty
      else if nextNew ≤ v then .empty
      else
        let d := degIn es v
        if 3 < d then .empty
        else if d == 3 then enumDfs n fuel (v + 1) nextNew es
        else
          let need := 3 - d
          let lo := if v < 4 then 4 else v + 1
          let oldCands := (rangeNat lo (nextNew - lo)).filter (fun u => degIn es u < 3)
          let maxNew := min need (n - nextNew)
          .node ((rangeNat 0 (maxNew + 1)).map (fun kNew =>
            let kOld := need - kNew
            let newVerts := rangeNat nextNew kNew
            .node ((combs oldCands kOld).map (fun oldPick =>
              let picks := oldPick ++ newVerts
              let es2 := es ++ picks.map (fun u => (v, u))
              enumDfs n fuel (v + 1) (nextNew + kNew) es2)))) :=
  rfl

private theorem enum10_v1 :
    enumDfs 10 10 1 4 [(0,1),(0,2),(0,3)] =
      .node [.node [], .node [], .node [enumDfs 10 9 2 6 base10_2]] := by
  rw [enumDfs_step]; rfl

private theorem enum10_v2 :
    enumDfs 10 9 2 6 base10_2 =
      .node [.node [t10_0a], .node [t10_0b, t10_0c], .node [enumDfs 10 8 3 8 base10_0d]] := by
  rw [enumDfs_step]; rfl

private theorem enum10_v3 :
    enumDfs 10 8 3 8 base10_0d = .node [t10_0d0, t10_0d1, t10_0d2] := by
  rw [enumDfs_step]; rfl

private theorem cert_leaves10 : checkTree 10 canons10 (enumCubic 10) map10 = some [] := by
  have h0a := checkTree_append 10 canons10 t10_0a map10_0a (map10_0b ++ (map10_0c ++ (map10_0d0 ++ (map10_0d1 ++ (map10_0d2 ++ map10_123))))) [] cert_leaves10_0a
  have h0b := checkTree_append 10 canons10 t10_0b map10_0b (map10_0c ++ (map10_0d0 ++ (map10_0d1 ++ (map10_0d2 ++ map10_123)))) [] cert_leaves10_0b
  have h0c := checkTree_append 10 canons10 t10_0c map10_0c (map10_0d0 ++ (map10_0d1 ++ (map10_0d2 ++ map10_123))) [] cert_leaves10_0c
  have h0d0 := checkTree_append 10 canons10 t10_0d0 map10_0d0 (map10_0d1 ++ (map10_0d2 ++ map10_123)) [] cert_leaves10_0d0
  have h0d1 := checkTree_append 10 canons10 t10_0d1 map10_0d1 (map10_0d2 ++ map10_123) [] cert_leaves10_0d1
  have h0d2 := checkTree_append 10 canons10 t10_0d2 map10_0d2 map10_123 [] cert_leaves10_0d2
  simp only [List.nil_append] at h0a h0b h0c h0d0 h0d1 h0d2
  have hInit : enumCubic 10 =
      .node [enumDfs 10 10 1 4 [(0,1),(0,2),(0,3)],
             enumDfs 10 10 1 4 [(0,1),(0,2),(0,3),(1,2)],
             enumDfs 10 10 1 4 [(0,1),(0,2),(0,3),(1,2),(2,3)],
             enumDfs 10 10 1 4 [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]] := rfl
  rw [hInit, enum10_v1, enum10_v2, enum10_v3]
  unfold map10
  simp only [checkTree, checkTreeList, h0a, h0b, h0c, h0d0, h0d1, h0d2]
  exact cert_leaves10_123

/-! ### Part 5: Claim 4 — Complete Non-Existence of Gonality Gaps for `n < 12` -/

private theorem small_cubic_of_certs {n : Nat} (hn : 4 ≤ n)
    (canons : List CanonSpec) (mapL : List (Nat × List Nat))
    (hCan : canons.all (checkCanon n) = true)
    (hLeaves : checkTree n canons (enumCubic n) mapL = some [])
    (G : SimpleGraph n) (hConn : IsConnected G) (hCubic : IsCubic G) :
    ∃ g : Nat, g ≤ 4 ∧ HasGon G g ∧ HasMfGon G g := by
  obtain ⟨H, σ, τ, es, hL, hR, hAdjIso, hCubicH, hmem, hEdgeMem⟩ := enumCubic_complete hn G hConn hCubic
  obtain ⟨g, hg4, hGonH, hMfH⟩ := checkAllLeaves_sound (by omega) canons mapL hCan hLeaves hmem hCubicH hEdgeMem
  have hAdjInv : ∀ u v : Fin n, H.adj u v = G.adj (τ u) (τ v) := fun u v => by
    rw [hAdjIso (τ u) (τ v), hR u, hR v]
  exact ⟨g, hg4, iso_hasGon τ σ hR hL hAdjInv hGonH, iso_hasMfGon τ σ hR hL hAdjInv hMfH⟩

/-- **Claim 4 (`small_cubic_no_gap`):** Every connected simple cubic graph on `n < 12` vertices
satisfies `gon(G) = mfgon(G) ≤ 4` (in particular, no cubic graph of order `< 12` exhibits a gap
`gon(G) < mfgon(G)`). -/
theorem small_cubic_no_gap (n : Nat) (hn : n < 12) (G : SimpleGraph n)
    (hConn : IsConnected G) (hCubic : IsCubic G) :
    ∃ g : Nat, g ≤ 4 ∧ HasGon G g ∧ HasMfGon G g := by
  have hev := cubic_even_order G hCubic
  have hge4 := connected_cubic_ge_4 G hConn hCubic
  have hcases : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · exact small_cubic_of_certs (by omega) canons4 map4 cert_canons4 cert_leaves4 G hConn hCubic
  · exact small_cubic_of_certs (by omega) canons6 map6 cert_canons6 cert_leaves6 G hConn hCubic
  · exact small_cubic_of_certs (by omega) canons8 map8 cert_canons8 cert_leaves8 G hConn hCubic
  · exact small_cubic_of_certs (by omega) canons10 map10 cert_canons10 cert_leaves10 G hConn hCubic

end CubicGonalityGap45
