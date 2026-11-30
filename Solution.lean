/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubicGonalityGap45

/-!
# Palomar Solution Module for `CubicGonalityGap45`

Declares and proves all six compared theorems of `Challenge.lean` in
`namespace CubicGonalityGap45`, delegating directly to the proved pure-kernel
`CubicGonalityGap45` library (zero Mathlib imports, zero `sorry`, zero
`native_decide`, standard axioms `propext`, `Classical.choice`, and `Quot.sound` only).
-/

@[expose] public section

namespace CubicGonalityGap45

/-- **Claim 1:** The 12-vertex witness `W = graphW 0` is connected and 3-regular,
with `gon(W) = 4` and `mfgon(W) = 5` (answering Dean–Everett–Morrison Question 5.9). -/
theorem claim1_witness_W :
    IsConnected (graphW 0) ∧ IsCubic (graphW 0) ∧
    HasGon (graphW 0) 4 ∧ HasMfGon (graphW 0) 5 :=
  claim1_witness_W_impl

/-- **Claim 2:** For every `t : Nat`, `graphW t` on `12 + 4 * t` vertices is connected and
3-regular, with `gon(graphW t) = 4` and `mfgon(graphW t) = 5`. -/
theorem claim2_family_W (t : Nat) :
    IsConnected (graphW t) ∧ IsCubic (graphW t) ∧
    HasGon (graphW t) 4 ∧ HasMfGon (graphW t) 5 :=
  claim2_family_W_impl t

/-- **Claim 3:** For every `t : Nat`, `graphX t` on `14 + 4 * t` vertices is connected and
3-regular, with `gon(graphX t) = 4` and `mfgon(graphX t) = 5`. -/
theorem claim3_family_X (t : Nat) :
    IsConnected (graphX t) ∧ IsCubic (graphX t) ∧
    HasGon (graphX t) 4 ∧ HasMfGon (graphX t) 5 :=
  claim3_family_X_impl t

/-- **Claim 4:** Every connected simple 3-regular graph on fewer than `12` vertices has
`gon(G) = mfgon(G) ≤ 4` (hence no gap `gon(G) < mfgon(G)` occurs below `12` vertices). -/
theorem claim4_no_gap_below_12 (n : Nat) (hn : n < 12) (G : SimpleGraph n)
    (hConn : IsConnected G) (hCubic : IsCubic G) :
    ∃ g : Nat, g ≤ 4 ∧ HasGon G g ∧ HasMfGon G g :=
  claim4_no_gap_below_12_impl n hn G hConn hCubic

/-- **Claim 5:** A simple connected 3-regular graph on `n` vertices with `gon(G) = 4` and
`mfgon(G) = 5` exists if and only if `n` is even and `12 ≤ n`. -/
theorem claim5_order_char_4_5 (n : Nat) :
    (∃ G : SimpleGraph n, IsConnected G ∧ IsCubic G ∧ HasGon G 4 ∧ HasMfGon G 5) ↔
      (∃ m : Nat, n = 2 * m ∧ 12 ≤ n) :=
  claim5_order_char_4_5_impl n

/-- **Claim 6:** A simple connected 3-regular graph on `n` vertices with `gon(G) < mfgon(G)`
exists if and only if `n` is even and `12 ≤ n`. -/
theorem claim6_order_char_any_gap (n : Nat) :
    (∃ G : SimpleGraph n, IsConnected G ∧ IsCubic G ∧
      ∃ g m : Nat, HasGon G g ∧ HasMfGon G m ∧ g < m) ↔
      (∃ m : Nat, n = 2 * m ∧ 12 ≤ n) :=
  claim6_order_char_any_gap_impl n

end CubicGonalityGap45
