import ProximityPrize.SubmissionLower.Jet4_Subcase2bSound24k_V4
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_Fast
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_G
import ProximityPrize.SubmissionLower.Jet4_Subcase2bTables24k_D

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 25000

namespace Koala6978.Jet4.Subcase2bTables24k

open Koala6978.Jet4.Subcase2bCertBase Koala6978.Jet4.Subcase2bCertBase24k Koala6978.Jet4.Subcase2bSound24k_V2 Koala6978.Jet4.Subcase2bSound24k_Alpha Koala6978.Jet4.Subcase2bSound24k_V4

export Koala6978.Jet4.Subcase2bTables24k_Fast
  (wSubTree24k wSubTree24k_valid b2Tree24k b2Size24k b2Tree24k_bounds b2Tree24k_valid)
export Koala6978.Jet4.Subcase2bTables24k_G (globalOwnW24k globalOwnW24k_valid)

def t34Top32_24k (i : ℕ) : ℕ :=
  (bif Nat.ble i 15 then (bif Nat.ble i 7 then (bif Nat.ble i 3 then (bif Nat.ble i 1 then (bif Nat.ble i 0 then 85 else 86) else (bif Nat.ble i 2 then 98 else 87)) else (bif Nat.ble i 5 then (bif Nat.ble i 4 then 99 else 73) else (bif Nat.ble i 6 then 90 else 74))) else (bif Nat.ble i 11 then (bif Nat.ble i 9 then (bif Nat.ble i 8 then 72 else 84) else (bif Nat.ble i 10 then 77 else 88)) else (bif Nat.ble i 13 then (bif Nat.ble i 12 then 100 else 71) else (bif Nat.ble i 14 then 97 else 75)))) else (bif Nat.ble i 23 then (bif Nat.ble i 19 then (bif Nat.ble i 17 then (bif Nat.ble i 16 then 70 else 103) else (bif Nat.ble i 18 then 58 else 83)) else (bif Nat.ble i 21 then (bif Nat.ble i 20 then 101 else 59) else (bif Nat.ble i 22 then 89 else 111))) else (bif Nat.ble i 27 then (bif Nat.ble i 25 then (bif Nat.ble i 24 then 57 else 60) else (bif Nat.ble i 26 then 76 else 112)) else (bif Nat.ble i 29 then (bif Nat.ble i 28 then 64 else 110) else (bif Nat.ble i 30 then 61 else 69)))))

def unpA14 (a : ℕ) : Array ℕ :=
  let a0 := Nat.mod a 1073741824; let r0 := Nat.div a 1073741824
  let a1 := Nat.mod r0 1073741824; let r1 := Nat.div r0 1073741824
  let a2 := Nat.mod r1 1073741824; let r2 := Nat.div r1 1073741824
  let a3 := Nat.mod r2 1073741824; let r3 := Nat.div r2 1073741824
  let a4 := Nat.mod r3 1073741824; let r4 := Nat.div r3 1073741824
  let a5 := Nat.mod r4 1073741824; let r5 := Nat.div r4 1073741824
  let a6 := Nat.mod r5 1073741824; let r6 := Nat.div r5 1073741824
  let a7 := Nat.mod r6 1073741824; let r7 := Nat.div r6 1073741824
  let a8 := Nat.mod r7 1073741824; let r8 := Nat.div r7 1073741824
  let a9 := Nat.mod r8 1073741824; let r9 := Nat.div r8 1073741824
  let a10 := Nat.mod r9 1073741824; let r10 := Nat.div r9 1073741824
  let a11 := Nat.mod r10 1073741824; let r11 := Nat.div r10 1073741824
  let a12 := Nat.mod r11 1073741824; let a13 := Nat.div r11 1073741824
  #[a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]

def mA (b0 b1 j0 j1 t0 t1 ex g00 g01 g02 g11 g12 g22 : ℕ) (a : Array ℕ) : TileCert :=
  ⟨b0, b1, j0, j1, t0, t1, ex, ⟨g00, g01, g02, g11, g12, g22⟩, a, true, #[]⟩
def mB (b0 b1 j0 j1 t0 t1 ex g00 g01 g02 g11 g12 g22 : ℕ) (a : Array ℕ) (bps : Array (ℕ × ℕ × ℤ × ℤ × List ℕ)) : TileCert :=
  ⟨b0, b1, j0, j1, t0, t1, ex, ⟨g00, g01, g02, g11, g12, g22⟩, a, false, bps⟩
def p1 (r Nr b2i : ℕ) (ws : List ℕ) : ℕ × ℕ × ℤ × ℤ × List ℕ :=
  (r, Nr, (b2i : ℤ), -1, ws)
def pS (r Nr subi : ℕ) : ℕ × ℕ × ℤ × ℤ × List ℕ :=
  (r, Nr, -1, (subi : ℤ), [])
def pZ (r : ℕ) : ℕ × ℕ × ℤ × ℤ × List ℕ := (r, 0, -1, -1, [])
def pW (r n : ℕ) : ℕ × ℕ × ℤ × ℤ × List ℕ := (r, n, -1, -1, [])
def pA (r n : ℕ) : ℕ × ℕ × ℤ × ℤ × List ℕ := (r, n, -1, -2, [])

def checkTileWrap24k (t : TileCert) : Bool :=
  let W_lo := min (t.b_lo + 5 * t.j_lo + 9 * t.t_lo) W_CAP_EFF_MAX
  Nat.ble 1 t.b_lo && Nat.ble 1 t.j_lo && Nat.ble 1 W_lo &&
  checkTileCert24kV4 id t34Top32_24k wSubTree24k b2Tree24k b2Size24k globalOwnW24k[W_lo - 1]! t

def checkBp24k (tile : TileCert) (bp : ℕ × ℕ × ℤ × ℤ × List ℕ) : Bool :=
  let W_raw := tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo
  let W_cap := nmin W_raw W_CAP_EFF_MAX
  let g0 := g0Box tile.b_hi tile.j_hi tile.t_hi
  let G := tile.gram
  let MA_u := capW8000F W_cap
  match baLinWeightsFast G g0.b g0.j g0.t with
  | (w0, w1, w2) =>
    let wG := (w0, w1, w2)
    let a14 := Alpha14.ofList tile.alpha_N.toList
    let ft := mkFarkasTab tile.b_lo tile.j_lo tile.t_lo MA_u tile.ex_num wG a14
    let r := bp.1; let Nr := bp.2.1; let b2i := bp.2.2.1; let subi := bp.2.2.2.1; let ws := bp.2.2.2.2
    (3 ≤ r) &&
    if 0 ≤ b2i then
      match b2Tree24k b2i.toNat with
      | (B2b, B2j, B2t, card2) =>
        let dim2 := Nat.sub (Nat.add card2 Nr) S4_24000
        let W_r_need := Nat.div (Nat.add (Nat.mul r W_cap) 1) 2
        (b2i.toNat < b2Size24k) && (S4_24000 + 2 ≤ card2 + Nr) &&
        match checkBC8 t34Top32_24k tile.b_lo tile.j_lo tile.t_lo W_cap MA_u tile.ex_num G wG tile.alpha_N a14 ft
            r dim2 card2 B2b B2j B2t W_r_need
            65536 0 (Nat.mul 4 r) 0 B2b 0 B2j 0 B2t (id ws) with
        | some _ => true
        | none => false
    else if 0 ≤ subi then
      match b2Tree24k subi.toNat with
      | (B2b, B2j, B2t, card2) =>
        (subi.toNat < b2Size24k) && (S4_24000 - card2 ≤ Nr) &&
        !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_cap MA_u tile.ex_num wG a14 B2b B2j B2t (Nat.mul 4 r) r)
    else if subi == -2 then aCap80 tile (1920 * MA_u * CAP_UNIT) wG r ≤ Nr
    else if Nr == 0 then
      !(canFitFast24kP tile.b_lo tile.j_lo tile.t_lo W_cap MA_u tile.ex_num wG a14 B_MAX24000 J_MAX24000 T_MAX24000 (Nat.mul 4 r) r)
    else wCapCountN24kF wSubTree24k r W_raw ≤ Nr

def checkTileHead24k (tile : TileCert) : Bool :=
  let W_raw := tile.b_lo + 5 * tile.j_lo + 9 * tile.t_lo
  let W_lo := min W_raw W_CAP_EFF_MAX
  let W_cap := nmin W_raw W_CAP_EFF_MAX
  let W_hi := tile.b_hi + 5 * tile.j_hi + 9 * tile.t_hi
  let g0 := g0Box tile.b_hi tile.j_hi tile.t_hi
  let G := tile.gram
  let MA_u := capW8000F W_cap
  let ys := tile.bps.toList.map (fun p => (p.1,p.2.1)) ++ [(281280 / W_raw + 1, 0)]
  Nat.ble 1 tile.b_lo && Nat.ble 1 tile.j_lo && Nat.ble 1 W_lo &&
  !(tile.b_hi < tile.b_lo || tile.j_hi < tile.j_lo || tile.t_hi < tile.t_lo || tile.t_lo == 0 || tile.t_hi > 22) &&
  (mkBAGram g0).beq G && !tile.isTypeA &&
  checkExNumNFast W_hi tile.t_lo MA_u g0 G tile.ex_num &&
  checkAlphaAllN24kFast W_cap MA_u g0 G globalOwnW24k[W_lo - 1]! tile.alpha_N &&
  decide (Koala6977.Shadow.bill 3 S4_24000 ys < NEED_EFF_SHIFT1)

theorem checkTileWrap24k_of_split (tile : TileCert)
    (hHead : checkTileHead24k tile = true)
    (hBps : (tile.bps.toList.all (checkBp24k tile)) = true) :
    checkTileWrap24k tile = true := by
  unfold checkTileHead24k at hHead
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hHead
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hHead
  have hbp : ∀ bp ∈ tile.bps.toList, checkBp24k tile bp = true := List.all_eq_true.mp hBps
  unfold checkTileWrap24k checkTileCert24kV4 checkTypeBN24kV4
  dsimp only
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.not_true]
  generalize hwg : baLinWeightsFast tile.gram (g0Box tile.b_hi tile.j_hi tile.t_hi).b
    (g0Box tile.b_hi tile.j_hi tile.t_hi).j (g0Box tile.b_hi tile.j_hi tile.t_hi).t = w
  rcases w with ⟨w0, w1, w2⟩
  dsimp only
  split_ifs with hneg
  · exfalso
    rw [Bool.not_eq_true'] at hneg
    obtain ⟨bp, hmem, hf⟩ := List.all_eq_false.mp hneg
    have hb := hbp bp hmem
    unfold checkBp24k at hb; dsimp only at hb; rw [hwg] at hb
    exact hf hb
  · exact h9

end Koala6978.Jet4.Subcase2bTables24k
