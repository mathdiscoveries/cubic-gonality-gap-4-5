/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CubicGonalityGap45.SmallCubic

/-!
# Main Theorems for `CubicGonalityGap45`

Exports the six frozen theorems of `Challenge.lean` settling Question 5.9 of
Dean, Everett, and Morrison (*Electron. J. Graph Theory Appl.* 11(2), 2023, 357–380;
`arXiv:2107.12955v1`, p. 15) and establishing the complete order characterization of
simple connected cubic graphs with `gon(G) = 4 < 5 = mfgon(G)` (and `gon(G) < mfgon(G)`).
-/

public section

namespace CubicGonalityGap45

/-- **Claim 2:** For every `t : Nat`, `graphW t` on `12 + 4 * t` vertices is connected and
3-regular, with `gon(graphW t) = 4` and `mfgon(graphW t) = 5`. -/
theorem claim2_family_W_impl (t : Nat) :
    IsConnected (graphW t) ∧ IsCubic (graphW t) ∧
    HasGon (graphW t) 4 ∧ HasMfGon (graphW t) 5 :=
  ⟨graphW_isConnected t,
   graphW_isCubic t,
   ⟨⟨foldBaseW t, graphW_foldBase_posRank t⟩, graphW_gon_ge_4 t⟩,
   ⟨graphW_mfgon_le_5 t, graphW_mfgon_ge_5 t⟩⟩

/-- **Claim 1:** The 12-vertex witness `W = graphW 0` is connected and 3-regular,
with `gon(W) = 4` and `mfgon(W) = 5` (answering Dean–Everett–Morrison Question 5.9). -/
theorem claim1_witness_W_impl :
    IsConnected (graphW 0) ∧ IsCubic (graphW 0) ∧
    HasGon (graphW 0) 4 ∧ HasMfGon (graphW 0) 5 :=
  claim2_family_W_impl 0

/-- **Claim 3:** For every `t : Nat`, `graphX t` on `14 + 4 * t` vertices is connected and
3-regular, with `gon(graphX t) = 4` and `mfgon(graphX t) = 5`. -/
theorem claim3_family_X_impl (t : Nat) :
    IsConnected (graphX t) ∧ IsCubic (graphX t) ∧
    HasGon (graphX t) 4 ∧ HasMfGon (graphX t) 5 :=
  ⟨graphX_isConnected t,
   graphX_isCubic t,
   ⟨⟨foldBaseX t, graphX_foldBase_posRank t⟩, graphX_gon_ge_4 t⟩,
   ⟨graphX_mfgon_le_5 t, graphX_mfgon_ge_5 t⟩⟩

/-- **Claim 4:** Every connected simple 3-regular graph on fewer than `12` vertices has
`gon(G) = mfgon(G) ≤ 4` (hence no gap `gon(G) < mfgon(G)` occurs below `12` vertices). -/
theorem claim4_no_gap_below_12_impl (n : Nat) (hn : n < 12) (G : SimpleGraph n)
    (hConn : IsConnected G) (hCubic : IsCubic G) :
    ∃ g : Nat, g ≤ 4 ∧ HasGon G g ∧ HasMfGon G g :=
  small_cubic_no_gap n hn G hConn hCubic

/-- **Claim 5:** A simple connected 3-regular graph on `n` vertices with `gon(G) = 4` and
`mfgon(G) = 5` exists if and only if `n` is even and `12 ≤ n`. -/
theorem claim5_order_char_4_5_impl (n : Nat) :
    (∃ G : SimpleGraph n, IsConnected G ∧ IsCubic G ∧ HasGon G 4 ∧ HasMfGon G 5) ↔
      (∃ m : Nat, n = 2 * m ∧ 12 ≤ n) := by
  constructor
  · rintro ⟨G, hConn, hCubic, hGon4, hMf5⟩
    have hev := cubic_even_order G hCubic
    refine ⟨n / 2, by omega, ?_⟩
    apply Classical.byContradiction; intro hlt
    obtain ⟨g, _, hGonG, hMfG⟩ := claim4_no_gap_below_12_impl n (by omega) G hConn hCubic
    have h4 : 4 = g := hGon4.unique hGonG
    have h5 : 5 = g := hMf5.unique hMfG
    omega
  · rintro ⟨m, hm, h12⟩
    by_cases hmod : m % 2 = 0
    · let t := (n - 12) / 4
      have hne : 12 + 4 * t = n := by dsimp only [t]; omega
      rw [← hne]
      exact ⟨graphW t, claim2_family_W_impl t⟩
    · let t := (n - 14) / 4
      have hne : 14 + 4 * t = n := by dsimp only [t]; omega
      rw [← hne]
      exact ⟨graphX t, claim3_family_X_impl t⟩

/-- **Claim 6:** A simple connected 3-regular graph on `n` vertices with `gon(G) < mfgon(G)`
exists if and only if `n` is even and `12 ≤ n`. -/
theorem claim6_order_char_any_gap_impl (n : Nat) :
    (∃ G : SimpleGraph n, IsConnected G ∧ IsCubic G ∧
      ∃ g m : Nat, HasGon G g ∧ HasMfGon G m ∧ g < m) ↔
      (∃ m : Nat, n = 2 * m ∧ 12 ≤ n) := by
  constructor
  · rintro ⟨G, hConn, hCubic, g, m, hGon, hMf, hlt⟩
    have hev := cubic_even_order G hCubic
    refine ⟨n / 2, by omega, ?_⟩
    apply Classical.byContradiction; intro h12
    obtain ⟨g0, _, hGon0, hMf0⟩ := claim4_no_gap_below_12_impl n (by omega) G hConn hCubic
    have hg : g = g0 := hGon.unique hGon0
    have hm : m = g0 := hMf.unique hMf0
    omega
  · intro h
    obtain ⟨G, hConn, hCubic, hGon4, hMf5⟩ := (claim5_order_char_4_5_impl n).mpr h
    exact ⟨G, hConn, hCubic, 4, 5, hGon4, hMf5, by omega⟩

/-! ### Canonical Compared Theorem Exports (Matching `Challenge.lean`) -/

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
