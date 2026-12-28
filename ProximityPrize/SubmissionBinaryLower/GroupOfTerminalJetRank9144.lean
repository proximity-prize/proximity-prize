import ProximityPrize.SubmissionBinaryLower.ExteriorLocator6407
set_option Elab.async false
set_option linter.all false
section UnitGroupOfLocatorSpectrum6422
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower
namespace FastBF64
open Polynomial BinaryField BF64
private abbrev mK0 : Nat := 0x101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101010101
private abbrev mK1 : Nat := 0x100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100
private abbrev mK2 : Nat := 0x1000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
private abbrev mK3 : Nat := 0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000
private abbrev mK4 : Nat := 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f00000000
private abbrev mK5 : Nat := 0x300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
private abbrev mK6 : Nat := 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff0000000000000000
private abbrev mK7 : Nat := 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
private abbrev mK8 : Nat := 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff00000000000000000000000000000000
private abbrev mK9 : Nat := 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
private abbrev mK10 : Nat := 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff0000000000000000000000000000000000000000000000000000000000000000
private abbrev mK11 : Nat := 0xffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff000000000000000000000000000000000000000000000000000000000000ffff
private abbrev mK12 : Nat := 0xffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev mK13 : Nat := 0xffffffff000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffff
private abbrev mK14 : Nat := 0x20002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002000200020002
private abbrev mK15 : Nat := 0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001
private abbrev mK16 : Nat := 0x3000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003000000030000000300000003
private abbrev mK17 : Nat := 0xc0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c0000000c
private abbrev mK18 : Nat := 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f0
private abbrev mK19 : Nat := 0xf000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f000000000000000f
private abbrev mK20 : Nat := 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff00
private abbrev mK21 : Nat := 0xff000000000000000000000000000000ff000000000000000000000000000000ff000000000000000000000000000000ff
private abbrev mK22 : Nat := 0xffff000000000000000000000000000000000000000000000000000000000000ffff0000
private abbrev mK23 : Nat := 0xffff000000000000000000000000000000000000000000000000000000000000ffff

def spread64 (x : Nat) : Nat :=
  let x := (x &&& 0xFFFFFFFF) ||| ((x >>> 32) <<< 256)
  let x := (x &&& mK23) ||| ((x &&& mK22) <<< 112)
  let x := (x &&& mK21) ||| ((x &&& mK20) <<< 56)
  let x := (x &&& mK19) ||| ((x &&& mK18) <<< 28)
  let x := (x &&& mK16) ||| ((x &&& mK17) <<< 14)
  (x &&& mK15) ||| ((x &&& mK14) <<< 7)

def unspread128 (x : Nat) : Nat :=
  let x := x &&& mK0
  let x := (x &&& mK2) ||| ((x &&& mK1) >>> 7)
  let x := (x &&& mK5) ||| ((x &&& mK3) >>> 14)
  let x := (x &&& mK7) ||| ((x &&& mK4) >>> 28)
  let x := (x &&& mK9) ||| ((x &&& mK6) >>> 56)
  let x := (x &&& mK11) ||| ((x &&& mK8) >>> 112)
  let x := (x &&& mK13) ||| ((x &&& mK10) >>> 224)
  (x &&& 0xffffffffffffffff) ||| ((x &&& mK12) >>> 448)

def foldNat (p : Nat) : Nat :=
  let h := p >>> 64
  let l := p &&& 0xFFFFFFFFFFFFFFFF
  l ^^^ h ^^^ (h <<< 1) ^^^ (h <<< 3) ^^^ (h <<< 4)

def fastMul64 (a b : Nat) : Nat :=
  let p := unspread128 (spread64 a * spread64 b)
  foldNat (foldNat p)

def fastMul (a b : BF64) : BF64 :=
  BF64.ofBitVec (BitVec.ofNat 64 (fastMul64 a.toBitVec.toNat b.toBitVec.toNat))

private def checkBits (m : Nat) (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => (m.testBit n == p n) && checkBits m p n

private theorem checkBits_sound (m : Nat) (p : Nat → Bool) :
    ∀ n, checkBits m p n = true → ∀ i < n, m.testBit i = p i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [checkBits, Bool.and_eq_true, beq_iff_eq] at h
    by_cases he : i = n
    · exact he ▸ h.1
    · exact checkBits_sound m p n h.2 i (by omega)

private theorem testBit_eq_of_lt (m N : Nat) (p : Nat → Bool)
    (hlt : m < 2 ^ N) (hf : checkBits m p N = true)
    (hge : ∀ i, N ≤ i → p i = false) (i : Nat) :
    m.testBit i = p i := by
  by_cases hi : i < N
  · exact checkBits_sound m p N hf i hi
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))),
        hge i (by omega)]

private theorem lt_two_pow_of_testBit (n k : Nat) (h : ∀ j, k ≤ j → n.testBit j = false) :
    n < 2 ^ k := by
  have hz : n / 2 ^ k = 0 := by
    apply Nat.eq_of_testBit_eq; intro j
    have hd : n / 2 ^ k = n >>> k := (Nat.shiftRight_eq_div_pow n k).symm
    rw [hd, Nat.testBit_shiftRight, Nat.zero_testBit]
    exact h (k + j) (by omega)
  exact (Nat.div_eq_zero_iff_lt (by positivity)).mp hz

-- Spread masks (512-bit)
private theorem mk_s16l (i : Nat) : (mK23).testBit i = (decide (i < 512) && decide (i % 256 < 16)) :=
  testBit_eq_of_lt mK23 512 (fun j => decide (j < 512) && decide (j % 256 < 16)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_s16h (i : Nat) : (mK22).testBit i = (decide (i < 512) && decide (16 ≤ i % 256 ∧ i % 256 < 32)) :=
  testBit_eq_of_lt mK22 512 (fun j => decide (j < 512) && decide (16 ≤ j % 256 ∧ j % 256 < 32)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_s8l (i : Nat) : (mK21).testBit i = (decide (i < 512) && decide (i % 128 < 8)) :=
  testBit_eq_of_lt mK21 512 (fun j => decide (j < 512) && decide (j % 128 < 8)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_s8h (i : Nat) : (mK20).testBit i = (decide (i < 512) && decide (8 ≤ i % 128 ∧ i % 128 < 16)) :=
  testBit_eq_of_lt mK20 512 (fun j => decide (j < 512) && decide (8 ≤ j % 128 ∧ j % 128 < 16)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_s4l (i : Nat) : (mK19).testBit i = (decide (i < 512) && decide (i % 64 < 4)) :=
  testBit_eq_of_lt mK19 512 (fun j => decide (j < 512) && decide (j % 64 < 4)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_s4h (i : Nat) : (mK18).testBit i = (decide (i < 512) && decide (4 ≤ i % 64 ∧ i % 64 < 8)) :=
  testBit_eq_of_lt mK18 512 (fun j => decide (j < 512) && decide (4 ≤ j % 64 ∧ j % 64 < 8)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_s2l (i : Nat) : (mK16).testBit i = (decide (i < 512) && decide (i % 32 < 2)) :=
  testBit_eq_of_lt mK16 512 (fun j => decide (j < 512) && decide (j % 32 < 2)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_s2h (i : Nat) : (mK17).testBit i = (decide (i < 512) && decide (2 ≤ i % 32 ∧ i % 32 < 4)) :=
  testBit_eq_of_lt mK17 512 (fun j => decide (j < 512) && decide (2 ≤ j % 32 ∧ j % 32 < 4)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_s1l (i : Nat) : (mK15).testBit i = (decide (i < 512) && decide (i % 16 < 1)) :=
  testBit_eq_of_lt mK15 512 (fun j => decide (j < 512) && decide (j % 16 < 1)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_s1h (i : Nat) : (mK14).testBit i = (decide (i < 512) && decide (1 ≤ i % 16 ∧ i % 16 < 2)) :=
  testBit_eq_of_lt mK14 512 (fun j => decide (j < 512) && decide (1 ≤ j % 16 ∧ j % 16 < 2)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 512 by omega]) i
private theorem mk_32 (i : Nat) : (0xFFFFFFFF : Nat).testBit i = decide (i < 32) :=
  testBit_eq_of_lt 0xFFFFFFFF 32 (fun j => decide (j < 32)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 32 by omega]) i

-- Unspread masks (1024-bit)
private theorem mk_u0 (i : Nat) : (mK0).testBit i = (decide (i < 1024) && decide (i % 8 < 1)) :=
  testBit_eq_of_lt mK0 1024 (fun j => decide (j < 1024) && decide (j % 8 < 1)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u1l (i : Nat) : (mK2).testBit i = (decide (i < 1024) && decide (i % 16 < 1)) :=
  testBit_eq_of_lt mK2 1024 (fun j => decide (j < 1024) && decide (j % 16 < 1)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u1h (i : Nat) : (mK1).testBit i = (decide (i < 1024) && decide (8 ≤ i % 16 ∧ i % 16 < 9)) :=
  testBit_eq_of_lt mK1 1024 (fun j => decide (j < 1024) && decide (8 ≤ j % 16 ∧ j % 16 < 9)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u2l (i : Nat) : (mK5).testBit i = (decide (i < 1024) && decide (i % 32 < 2)) :=
  testBit_eq_of_lt mK5 1024 (fun j => decide (j < 1024) && decide (j % 32 < 2)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u2h (i : Nat) : (mK3).testBit i = (decide (i < 1024) && decide (16 ≤ i % 32 ∧ i % 32 < 18)) :=
  testBit_eq_of_lt mK3 1024 (fun j => decide (j < 1024) && decide (16 ≤ j % 32 ∧ j % 32 < 18)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u4l (i : Nat) : (mK7).testBit i = (decide (i < 1024) && decide (i % 64 < 4)) :=
  testBit_eq_of_lt mK7 1024 (fun j => decide (j < 1024) && decide (j % 64 < 4)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u4h (i : Nat) : (mK4).testBit i = (decide (i < 1024) && decide (32 ≤ i % 64 ∧ i % 64 < 36)) :=
  testBit_eq_of_lt mK4 1024 (fun j => decide (j < 1024) && decide (32 ≤ j % 64 ∧ j % 64 < 36)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u8l (i : Nat) : (mK9).testBit i = (decide (i < 1024) && decide (i % 128 < 8)) :=
  testBit_eq_of_lt mK9 1024 (fun j => decide (j < 1024) && decide (j % 128 < 8)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u8h (i : Nat) : (mK6).testBit i = (decide (i < 1024) && decide (64 ≤ i % 128 ∧ i % 128 < 72)) :=
  testBit_eq_of_lt mK6 1024 (fun j => decide (j < 1024) && decide (64 ≤ j % 128 ∧ j % 128 < 72)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u16l (i : Nat) : (mK11).testBit i = (decide (i < 1024) && decide (i % 256 < 16)) :=
  testBit_eq_of_lt mK11 1024 (fun j => decide (j < 1024) && decide (j % 256 < 16)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u16h (i : Nat) : (mK8).testBit i = (decide (i < 1024) && decide (128 ≤ i % 256 ∧ i % 256 < 144)) :=
  testBit_eq_of_lt mK8 1024 (fun j => decide (j < 1024) && decide (128 ≤ j % 256 ∧ j % 256 < 144)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u32l (i : Nat) : (mK13).testBit i = (decide (i < 1024) && decide (i % 512 < 32)) :=
  testBit_eq_of_lt mK13 1024 (fun j => decide (j < 1024) && decide (j % 512 < 32)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u32h (i : Nat) : (mK10).testBit i = (decide (i < 1024) && decide (256 ≤ i % 512 ∧ i % 512 < 288)) :=
  testBit_eq_of_lt mK10 1024 (fun j => decide (j < 1024) && decide (256 ≤ j % 512 ∧ j % 512 < 288)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u64l (i : Nat) : (0xffffffffffffffff).testBit i = (decide (i < 1024) && decide (i % 1024 < 64)) :=
  testBit_eq_of_lt 0xffffffffffffffff 1024 (fun j => decide (j < 1024) && decide (j % 1024 < 64)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i
private theorem mk_u64h (i : Nat) : (mK12).testBit i = (decide (i < 1024) && decide (512 ≤ i % 1024 ∧ i % 1024 < 576)) :=
  testBit_eq_of_lt mK12 1024 (fun j => decide (j < 1024) && decide (512 ≤ j % 1024 ∧ j % 1024 < 576)) (by decide +kernel) (by decide +kernel) (by intro j hj; simp [show ¬ j < 1024 by omega]) i

private theorem sp0 (x i : Nat) (hx : x < 2 ^ 64) :
    (((x &&& 0xFFFFFFFF) ||| ((x >>> 32) <<< 256))).testBit i =
      (decide (i < 512 ∧ i % 256 < 32) && x.testBit (i % 256 + 32 * (i / 256))) := by
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, mk_32]
  by_cases h1 : i < 32
  · have h2 : ¬ 256 ≤ i := by omega
    have hm : i < 512 ∧ i % 256 < 32 := by omega
    have heq : i = i % 256 + 32 * (i / 256) := by omega
    simp [h1, h2, hm, ← heq]
  · by_cases h2 : 256 ≤ i ∧ i < 288
    · have hm : i < 512 ∧ i % 256 < 32 := by omega
      have heq : 32 + (i - 256) = i % 256 + 32 * (i / 256) := by omega
      simp [h1, h2.1, hm, heq]
    · have hnot : ¬ (i < 512 ∧ i % 256 < 32) := by omega
      simp [h1, hnot]
      intro hge
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))

-- Clean div/mod helpers for symbolic W > 0 (zero nonlinear omega!)
private theorem div_8w_eq (i W : Nat) (hw : 0 < W) :
    i / (8 * W) = 2 * (i / (16 * W)) + (i % (16 * W)) / (8 * W) := by
  have h1 : i = (8 * W) * (2 * (i / (16 * W))) + i % (16 * W) := by
    have := Nat.div_add_mod i (16 * W); linarith
  conv_lhs => rw [h1]
  rw [Nat.mul_add_div (by omega : 0 < 8 * W)]

private theorem mod_sub_7w_lt (i W : Nat) (hw : 0 < W) (hge : 7 * W ≤ i) (hr : i % (16 * W) < 7 * W) :
    (i - 7 * W) % (16 * W) = i % (16 * W) + 9 * W := by
  have hdm := Nat.div_add_mod i (16 * W)
  have hge16 : 16 * W ≤ i := by
    by_contra hlt; push Not at hlt
    rw [Nat.mod_eq_of_lt hlt] at hr; omega
  have hqpos : 1 ≤ i / (16 * W) := Nat.div_pos hge16 (by omega)
  have hrew : i - 7 * W = 16 * W * (i / (16 * W) - 1) + (i % (16 * W) + 9 * W) := by
    have hstep : 16 * W * (i / (16 * W) - 1) + 16 * W = 16 * W * (i / (16 * W)) := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel hqpos]
    omega
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem mod_sub_7w_ge (i W : Nat) (hw : 0 < W) (hr : 7 * W ≤ i % (16 * W)) :
    (i - 7 * W) % (16 * W) = i % (16 * W) - 7 * W := by
  have hdm := Nat.div_add_mod i (16 * W)
  have hmlt := Nat.mod_lt i (show 0 < 16 * W by omega)
  have hrew : i - 7 * W = 16 * W * (i / (16 * W)) + (i % (16 * W) - 7 * W) := by omega
  rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

private theorem div_sub_7w_ge (i W : Nat) (hw : 0 < W) (hr : 7 * W ≤ i % (16 * W)) :
    (i - 7 * W) / (16 * W) = i / (16 * W) := by
  have hdm := Nat.div_add_mod i (16 * W)
  have hmlt := Nat.mod_lt i (show 0 < 16 * W by omega)
  have hrew : i - 7 * W = 16 * W * (i / (16 * W)) + (i % (16 * W) - 7 * W) := by omega
  conv_lhs => rw [hrew]
  have hz : (i % (16 * W) - 7 * W) / (16 * W) = 0 := Nat.div_eq_of_lt (by omega)
  rw [Nat.mul_add_div (by omega : 0 < 16 * W), hz, Nat.add_zero]

private theorem sp_step (f : Nat → Bool) (x mlo mhi : Nat) (P W SH : Nat)
    (hP : P = 16 * W) (hSH : SH = 7 * W) (hdiv : 512 % P = 0) (hw : 0 < W)
    (hmlo : ∀ i, mlo.testBit i = (decide (i < 512) && decide (i % P < W)))
    (hmhi : ∀ i, mhi.testBit i = (decide (i < 512) && decide (W ≤ i % P ∧ i % P < 2 * W)))
    (hx : ∀ i, x.testBit i = (decide (i < 512 ∧ i % P < 2 * W) && f (i % P + 2 * W * (i / P)))) :
    ∀ i, ((x &&& mlo) ||| ((x &&& mhi) <<< SH)).testBit i =
      (decide (i < 512 ∧ i % (8 * W) < W) && f (i % (8 * W) + W * (i / (8 * W)))) := by
  subst hP; subst hSH
  intro i
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, hmlo, hmhi, hx]
  by_cases hi : i < 512
  · have hq := div_8w_eq i W hw
    have hmod8 : i % (8 * W) = (i % (16 * W)) % (8 * W) := by
      rw [show 16 * W = 8 * W * 2 by ring, Nat.mod_mul_right_mod]
    by_cases c1 : i % (16 * W) < W
    · have c1_2 : i % (16 * W) < 2 * W := by omega
      have cm : i % (8 * W) = i % (16 * W) := by rw [hmod8, Nat.mod_eq_of_lt (by omega)]
      have cd : (i % (16 * W)) / (8 * W) = 0 := Nat.div_eq_of_lt (by omega)
      have harg : i % (16 * W) + 2 * W * (i / (16 * W)) = i % (8 * W) + W * (i / (8 * W)) := by
        rw [cm, hq, cd]; ring
      have hright : (decide (7 * W ≤ i) && ((decide (i - 7 * W < 512 ∧ (i - 7 * W) % (16 * W) < 2 * W) &&
          f ((i - 7 * W) % (16 * W) + 2 * W * ((i - 7 * W) / (16 * W)))) &&
          (decide (i - 7 * W < 512) && decide (W ≤ (i - 7 * W) % (16 * W) ∧ (i - 7 * W) % (16 * W) < 2 * W)))) = false := by
        by_cases hge : 7 * W ≤ i
        · have hm := mod_sub_7w_lt i W hw hge (by omega)
          simp [hge, hm, show ¬ (i % (16 * W) + 9 * W < 2 * W) by omega]
        · simp [hge]
      rw [hright, Bool.or_false]
      simp [hi, c1, c1_2, cm, harg]
    · by_cases c2 : 8 * W ≤ i % (16 * W) ∧ i % (16 * W) < 9 * W
      · have cm : i % (8 * W) = i % (16 * W) - 8 * W := by
          rw [hmod8]
          have : i % (16 * W) = 8 * W * 1 + (i % (16 * W) - 8 * W) := by omega
          conv_lhs => rw [this]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have cd : (i % (16 * W)) / (8 * W) = 1 := by
          have : i % (16 * W) = 8 * W * 1 + (i % (16 * W) - 8 * W) := by omega
          conv_lhs => rw [this]
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
        have hge : 7 * W ≤ i := by have := Nat.div_add_mod i (16 * W); omega
        have hlt2 : i - 7 * W < 512 := by omega
        have hm := mod_sub_7w_ge i W hw (by omega)
        have hd := div_sub_7w_ge i W hw (by omega)
        have harg : (i % (16 * W) - 7 * W) + 2 * W * (i / (16 * W)) = i % (8 * W) + W * (i / (8 * W)) := by
          rw [cm, hq, cd]
          have hmul : 2 * W * (i / (16 * W)) = W * (2 * (i / (16 * W))) := by ring
          have hmul2 : W * (2 * (i / (16 * W)) + 1) = W * (2 * (i / (16 * W))) + W := by ring
          omega
        simp [hi, c1, hge, hlt2, hm, hd, harg, show W ≤ i % (16 * W) - 7 * W ∧ i % (16 * W) - 7 * W < 2 * W by omega,
              show i % (8 * W) < W by omega]
      · have hnot8 : ¬ (i % (8 * W) < W) := by
          rw [hmod8]
          have hmlt := Nat.mod_lt i (show 0 < 16 * W by omega)
          by_cases hlt8 : i % (16 * W) < 8 * W
          · rw [Nat.mod_eq_of_lt hlt8]; omega
          · have : i % (16 * W) = 8 * W * 1 + (i % (16 * W) - 8 * W) := by omega
            rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]; omega
        have hbad : ∀ hge : 7 * W ≤ i, ¬ (W ≤ (i - 7 * W) % (16 * W) ∧ (i - 7 * W) % (16 * W) < 2 * W) := by
          intro hge ⟨hlo, hhi⟩
          by_cases h7 : 7 * W ≤ i % (16 * W)
          · rw [mod_sub_7w_ge i W hw h7] at hlo hhi; omega
          · rw [mod_sub_7w_lt i W hw hge (by omega)] at hlo hhi; omega
        by_cases hge : 7 * W ≤ i
        · simp [hi, c1, hnot8, hge, hbad hge]
        · simp [hi, c1, hnot8, hge]
  · have hbad : ∀ hge : 7 * W ≤ i, i - 7 * W < 512 → ¬ (W ≤ (i - 7 * W) % (16 * W) ∧ (i - 7 * W) % (16 * W) < 2 * W) := by
      intro hge hlt2 ⟨hlo, hhi⟩
      have hq512 : 512 = 16 * W * (512 / (16 * W)) := by have := Nat.div_add_mod 512 (16 * W); omega
      have hle512 : 16 * W ≤ 512 := by
        by_contra hlt; push Not at hlt
        rw [Nat.mod_eq_of_lt hlt] at hdiv; omega
      have hqpos : 1 ≤ 512 / (16 * W) := Nat.div_pos hle512 (by omega)
      have hrew : i - 7 * W = 16 * W * (512 / (16 * W) - 1) + (9 * W + (i - 512)) := by
        have hstep : 16 * W * (512 / (16 * W) - 1) + 16 * W = 16 * W * (512 / (16 * W)) := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hqpos]
        omega
      rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at hhi
      omega
    by_cases hge : 7 * W ≤ i
    · by_cases hlt2 : i - 7 * W < 512
      · simp [hi, hge, hlt2, hbad hge hlt2]
      · simp [hi, hge, hlt2]
    · simp [hi, hge]

theorem spread64_testBit (x : Nat) (hx : x < 2 ^ 64) (i : Nat) :
    (spread64 x).testBit i = (decide (i < 512 ∧ i % 8 = 0) && x.testBit (i / 8)) := by
  unfold spread64
  have h0 := fun j => sp0 x j hx
  have h1 := sp_step (fun k => x.testBit k) _ _ _ 256 16 112 rfl rfl (by decide) (by omega) mk_s16l mk_s16h h0
  have h2 := sp_step (fun k => x.testBit k) _ _ _ 128 8 56 rfl rfl (by decide) (by omega) mk_s8l mk_s8h h1
  have h3 := sp_step (fun k => x.testBit k) _ _ _ 64 4 28 rfl rfl (by decide) (by omega) mk_s4l mk_s4h h2
  have h4 := sp_step (fun k => x.testBit k) _ _ _ 32 2 14 rfl rfl (by decide) (by omega) mk_s2l mk_s2h h3
  have h5 := sp_step (fun k => x.testBit k) _ _ _ 16 1 7 rfl rfl (by decide) (by omega) mk_s1l mk_s1h h4 i
  rw [h5]
  by_cases hc : i < 512 ∧ i % 8 = 0
  · have hlt : i < 512 ∧ i % 8 < 1 := ⟨hc.1, by omega⟩
    have harg : i % 8 + 1 * (i / 8) = i / 8 := by omega
    simp [hc, hlt, harg]
  · have hlt : ¬ (i < 512 ∧ i % 8 < 1) := by omega
    simp [hc, hlt]

private theorem unsp_step (f : Nat → Bool) (x mlo mhi : Nat) (P W SH : Nat)
    (hP : P = 16 * W) (hSH : SH = 7 * W) (hdiv : 1024 % P = 0) (hw : 0 < W)
    (hmlo : ∀ i, mlo.testBit i = (decide (i < 1024) && decide (i % P < W)))
    (hmhi : ∀ i, mhi.testBit i = (decide (i < 1024) && decide (8 * W ≤ i % P ∧ i % P < 9 * W)))
    (hx : ∀ i, x.testBit i = (decide (i < 1024 ∧ i % (8 * W) < W) && f (i % (8 * W) + W * (i / (8 * W))))) :
    ∀ i, ((x &&& mlo) ||| ((x &&& mhi) >>> SH)).testBit i =
      (decide (i < 1024 ∧ i % P < 2 * W) && f (i % P + 2 * W * (i / P))) := by
  subst hP; subst hSH
  intro i
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, hmlo, hmhi, hx]
  by_cases hi : i < 1024
  · have hq := div_8w_eq i W hw
    have hmod8 : i % (8 * W) = (i % (16 * W)) % (8 * W) := by
      rw [show 16 * W = 8 * W * 2 by ring, Nat.mod_mul_right_mod]
    by_cases c1 : i % (16 * W) < W
    · have cm : i % (8 * W) = i % (16 * W) := by rw [hmod8, Nat.mod_eq_of_lt (by omega)]
      have cd : (i % (16 * W)) / (8 * W) = 0 := Nat.div_eq_of_lt (by omega)
      have hsh_mod : (7 * W + i) % (16 * W) = i % (16 * W) + 7 * W := by
        have hdm := Nat.div_add_mod i (16 * W)
        have hrew : 7 * W + i = 16 * W * (i / (16 * W)) + (i % (16 * W) + 7 * W) := by omega
        rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      simp [hi, c1, cm, hq, cd, hsh_mod, show i % (16 * W) < 2 * W by omega,
            show ¬ (8 * W ≤ i % (16 * W) + 7 * W) by omega,
            show i % (16 * W) + W * (2 * (i / (16 * W))) = i % (16 * W) + 2 * W * (i / (16 * W)) by ring]
    · by_cases c2 : i % (16 * W) < 2 * W
      · have hlt2 : 7 * W + i < 1024 := by
          have hdm := Nat.div_add_mod i (16 * W)
          have hq1024 : 1024 = 16 * W * (1024 / (16 * W)) := by have := Nat.div_add_mod 1024 (16 * W); omega
          have hqlt : i / (16 * W) < 1024 / (16 * W) := Nat.div_lt_of_lt_mul (by omega)
          have hle := Nat.mul_le_mul_left (16 * W) (Nat.succ_le_of_lt hqlt)
          rw [Nat.mul_add_one] at hle; omega
        have hdm := Nat.div_add_mod i (16 * W)
        have hsh_mod : (7 * W + i) % (16 * W) = i % (16 * W) + 7 * W := by
          have hrew : 7 * W + i = 16 * W * (i / (16 * W)) + (i % (16 * W) + 7 * W) := by omega
          rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hrew8 : 7 * W + i = 8 * W * (2 * (i / (16 * W)) + 1) + (i % (16 * W) - W) := by
          have h1 : 16 * W * (i / (16 * W)) = 8 * W * (2 * (i / (16 * W))) := by ring
          have h2 : 8 * W * (2 * (i / (16 * W)) + 1) = 8 * W * (2 * (i / (16 * W))) + 8 * W := by ring
          omega
        have hsh_mod8 : (7 * W + i) % (8 * W) = i % (16 * W) - W := by
          rw [hrew8, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have hsh_div8 : (7 * W + i) / (8 * W) = 2 * (i / (16 * W)) + 1 := by
          conv_lhs => rw [hrew8]
          have hz : (i % (16 * W) - W) / (8 * W) = 0 := Nat.div_eq_of_lt (by omega)
          rw [Nat.mul_add_div (by omega : 0 < 8 * W), hz, Nat.add_zero]
        have harg : (i % (16 * W) - W) + W * (2 * (i / (16 * W)) + 1) = i % (16 * W) + 2 * W * (i / (16 * W)) := by
          have hmul : W * (2 * (i / (16 * W)) + 1) = 2 * W * (i / (16 * W)) + W := by ring
          omega
        simp [hi, c1, c2, hlt2, hsh_mod, hsh_mod8, hsh_div8, harg,
              show i % (16 * W) - W < W by omega,
              show 8 * W ≤ i % (16 * W) + 7 * W ∧ i % (16 * W) + 7 * W < 9 * W by omega]
      · have hbad : ¬ (8 * W ≤ (7 * W + i) % (16 * W) ∧ (7 * W + i) % (16 * W) < 9 * W) := by
          rintro ⟨hlo, hhi⟩
          have hdm := Nat.div_add_mod i (16 * W)
          have hmlt := Nat.mod_lt i (show 0 < 16 * W by omega)
          by_cases h9 : i % (16 * W) < 9 * W
          · have hrew : 7 * W + i = 16 * W * (i / (16 * W)) + (i % (16 * W) + 7 * W) := by omega
            have hm : (7 * W + i) % (16 * W) = i % (16 * W) + 7 * W := by rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
          · have hrew : 7 * W + i = 16 * W * (i / (16 * W) + 1) + (i % (16 * W) - 9 * W) := by
              have hstep : 16 * W * (i / (16 * W) + 1) = 16 * W * (i / (16 * W)) + 16 * W := by ring
              omega
            have hm : (7 * W + i) % (16 * W) = i % (16 * W) - 9 * W := by rw [hrew, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
            omega
        simp [hi, c1, c2, hbad]
  · simp [hi, show ¬ (7 * W + i < 1024) by omega]

theorem unspread128_testBit (x : Nat) (i : Nat) :
    (unspread128 x).testBit i = (decide (i < 128) && x.testBit (8 * i)) := by
  unfold unspread128
  have h0 : ∀ j, (x &&& mK0).testBit j =
      (decide (j < 1024 ∧ j % 8 < 1) && (fun k => x.testBit (8 * k)) (j % 8 + 1 * (j / 8))) := by
    intro j
    simp only [Nat.testBit_and, mk_u0]
    by_cases hj : j < 1024 ∧ j % 8 < 1
    · have hm : j % 8 = 0 := by omega
      have heq : 8 * (j / 8) = j := by omega
      simp [hj.1, hj.2, hm, heq]
    · by_cases h1 : j < 1024
      · have h2 : ¬ j % 8 < 1 := by omega
        simp [h1, h2]
      · simp [h1]
  have h1 := unsp_step (fun k => x.testBit (8 * k)) _ _ _ 16 1 7 rfl rfl (by decide) (by omega) mk_u1l mk_u1h h0
  have h2 := unsp_step (fun k => x.testBit (8 * k)) _ _ _ 32 2 14 rfl rfl (by decide) (by omega) mk_u2l mk_u2h h1
  have h3 := unsp_step (fun k => x.testBit (8 * k)) _ _ _ 64 4 28 rfl rfl (by decide) (by omega) mk_u4l mk_u4h h2
  have h4 := unsp_step (fun k => x.testBit (8 * k)) _ _ _ 128 8 56 rfl rfl (by decide) (by omega) mk_u8l mk_u8h h3
  have h5 := unsp_step (fun k => x.testBit (8 * k)) _ _ _ 256 16 112 rfl rfl (by decide) (by omega) mk_u16l mk_u16h h4
  have h6 := unsp_step (fun k => x.testBit (8 * k)) _ _ _ 512 32 224 rfl rfl (by decide) (by omega) mk_u32l mk_u32h h5
  have h7 := unsp_step (fun k => x.testBit (8 * k)) _ _ _ 1024 64 448 rfl rfl (by decide) (by omega) mk_u64l mk_u64h h6 i
  rw [h7]
  by_cases hi : i < 128
  · have hcond : i < 1024 ∧ i % 1024 < 128 := ⟨by omega, by omega⟩
    have harg : i % 1024 + 128 * (i / 1024) = i := by omega
    simp [hi, hcond, harg]
  · have hcond : ¬ (i < 1024 ∧ i % 1024 < 128) := by omega
    simp [hi, hcond]

private theorem base256_sum_lt (m : Nat) (c : Nat → Nat) (hc : ∀ i < m, c i < 256) :
    (∑ i ∈ Finset.range m, c i * 256 ^ i) < 256 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have h1 := ih (fun i hi => hc i (by omega))
    have h2 : c m ≤ 255 := Nat.lt_succ_iff.mp (hc m (by omega))
    calc (∑ i ∈ Finset.range m, c i * 256 ^ i) + c m * 256 ^ m
        < 256 ^ m + c m * 256 ^ m := Nat.add_lt_add_right h1 _
      _ ≤ 256 ^ m + 255 * 256 ^ m := Nat.add_le_add_left (Nat.mul_le_mul_right _ h2) _
      _ = 256 ^ (m + 1) := by ring

private theorem base256_sum_testBit (m : Nat) (c : Nat → Nat) (hc : ∀ i < m, c i < 256) (k : Nat) :
    (∑ i ∈ Finset.range m, c i * 256 ^ i).testBit k =
      (decide (k / 8 < m) && (c (k / 8)).testBit (k % 8)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hlt := base256_sum_lt m c (fun i hi => hc i (by omega))
    have hpow : (256 : Nat) ^ m = 2 ^ (8 * m) := by rw [show (256 : Nat) = 2 ^ 8 by rfl, ← pow_mul]
    rw [hpow] at hlt ⊢
    rw [Nat.add_comm, Nat.mul_comm (c m), Nat.testBit_two_pow_mul_add _ hlt]
    by_cases hk : k / 8 < m
    · have hlt8 : k < 8 * m := by omega
      simp [hk, hlt8, show k / 8 < m + 1 by omega, ih (fun i hi => hc i (by omega))]
    · have hge8 : ¬ k < 8 * m := by omega
      by_cases heq : k / 8 = m
      · have hsub : k - 8 * m = k % 8 := by omega
        simp [hge8, heq, hsub]
      · have hgt : 8 ≤ k - 8 * m := by omega
        have hcm : c m < 2 ^ 8 := hc m (by omega)
        simp [hge8, show ¬ (k / 8 < m + 1) by omega]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hcm (Nat.pow_le_pow_right (by omega) hgt))

private theorem spread64_eq_sum (x : Nat) (hx : x < 2 ^ 64) :
    spread64 x = ∑ i ∈ Finset.range 64, (if x.testBit i then 1 else 0) * 256 ^ i := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [spread64_testBit x hx k,
      base256_sum_testBit 64 (fun i => if x.testBit i then 1 else 0) (fun i _ => by split_ifs <;> omega) k]
  by_cases hk : k < 512
  · have hq : k / 8 < 64 := by omega
    by_cases hm : k % 8 = 0
    · simp [hk, hq, hm]
      cases x.testBit (k / 8) <;> decide
    · simp [hk, hq, hm]
      split_ifs
      · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 1 < 2 ^ 1 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
      · simp
  · have hq : ¬ (k / 8 < 64) := by omega
    simp [hk, hq]

private def conv64 (a b : Nat) (k : Nat) : Nat :=
  ∑ i ∈ Finset.range 64, if i ≤ k ∧ k - i < 64 ∧ a.testBit i ∧ b.testBit (k - i) then 1 else 0

private theorem conv64_lt (a b k : Nat) : conv64 a b k < 256 := by
  unfold conv64
  calc (∑ i ∈ Finset.range 64, if i ≤ k ∧ k - i < 64 ∧ a.testBit i ∧ b.testBit (k - i) then 1 else 0)
      ≤ ∑ _i ∈ Finset.range 64, 1 := Finset.sum_le_sum (fun _ _ => by split_ifs <;> omega)
    _ = 64 := by simp
    _ < 256 := by omega

private theorem mul_spread64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    spread64 a * spread64 b = ∑ k ∈ Finset.range 128, conv64 a b k * 256 ^ k := by
  rw [spread64_eq_sum a ha, spread64_eq_sum b hb, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hterm : ∀ i j, ((if a.testBit i then 1 else 0) * 256 ^ i) * ((if b.testBit j then 1 else 0) * 256 ^ j) =
      (if a.testBit i ∧ b.testBit j then 1 else 0) * 256 ^ (i + j) := by
    intro i j
    cases ha1 : a.testBit i <;> cases hb1 : b.testBit j <;> simp [pow_add] <;> ring
  simp_rw [hterm]
  symm
  unfold conv64
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hite : ∀ k, (if i ≤ k ∧ k - i < 64 ∧ a.testBit i ∧ b.testBit (k - i) then 1 else 0) * 256 ^ k =
      if i ≤ k ∧ k - i < 64 ∧ a.testBit i ∧ b.testBit (k - i) then 256 ^ k else 0 := fun k => by split_ifs <;> simp
  simp_rw [hite]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.range 128).filter (fun k => i ≤ k ∧ k - i < 64 ∧ a.testBit i ∧ b.testBit (k - i)) =
      ((Finset.range 64).filter (fun j => a.testBit i ∧ b.testBit j)).map (addLeftEmbedding i) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_map, addLeftEmbedding_apply]
    constructor
    · rintro ⟨_, hle, hlt, ha1, hb1⟩
      exact ⟨k - i, ⟨hlt, ha1, hb1⟩, by omega⟩
    · rintro ⟨j, ⟨hj, ha1, hb1⟩, hkj⟩
      subst hkj
      exact ⟨by omega, by omega, by omega, ha1, by simpa [Nat.add_sub_cancel_left] using hb1⟩
  rw [hfilt, Finset.sum_map]
  simp only [addLeftEmbedding_apply]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hc : a.testBit i = true ∧ b.testBit j = true <;> simp [hc]

private theorem natCast_zmod2 (n : Nat) :
    (n : ZMod 2) = if n % 2 = 1 then 1 else 0 := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · simp only [h0, show ¬ (0 = 1) by omega, ite_false]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_of_mod_eq_zero h0)
  · have hcast : (n : ZMod 2) = ((n % 2 : Nat) : ZMod 2) := by
      conv_lhs => rw [← Nat.div_add_mod n 2]
      push_cast; simp [show (2 : ZMod 2) = 0 by decide]
    simp only [h1, ite_true, hcast, Nat.cast_one]

private theorem conv64_zmod2 (a b : BitVec 64) (k : Nat) (hk : k < 128) :
    ((conv64 a.toNat b.toNat k : Nat) : ZMod 2) = (toPoly a * toPoly b).coeff k := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (toPoly a).coeff i * (toPoly b).coeff j) k]
  unfold conv64
  rw [Nat.cast_sum]
  have h64 : ∀ i, (toPoly a).coeff i * (toPoly b).coeff (k - i) =
      if i < 64 ∧ k - i < 64 ∧ a.toNat.testBit i ∧ b.toNat.testBit (k - i) then (1 : ZMod 2) else 0 := by
    intro i
    rw [toPoly_coeff, toPoly_coeff]
    by_cases h1 : i < 64 <;> by_cases h2 : k - i < 64
    · simp only [h1, h2, dite_true, true_and, BitVec.getLsb_eq_getElem, Fin.getElem_fin, BitVec.getElem_eq_testBit_toNat]
      by_cases ha1 : a.toNat.testBit i = true <;> by_cases hb1 : b.toNat.testBit (k - i) = true <;> simp [ha1, hb1]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  simp_rw [h64]
  trans (∑ i ∈ Finset.range 128, if i ≤ k ∧ i < 64 ∧ k - i < 64 ∧ a.toNat.testBit i ∧ b.toNat.testBit (k - i) then (1 : ZMod 2) else 0)
  · rw [← Finset.sum_subset (Finset.range_mono (show 64 ≤ 128 by omega))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      by_cases hle : i ≤ k <;> by_cases hlt : k - i < 64 <;> by_cases ha1 : a.toNat.testBit i <;> by_cases hb1 : b.toNat.testBit (k - i) <;>
        simp [hi, hle, hlt, ha1, hb1]
    · intro i _ hni
      rw [Finset.mem_range] at hni
      simp [hni]
  · symm
    rw [← Finset.sum_subset (Finset.range_mono (show k + 1 ≤ 128 by omega))]
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      simp [show i ≤ k by omega]
    · intro i _ hni
      rw [Finset.mem_range] at hni
      simp [show ¬ i ≤ k by omega]

private theorem clmulFast_eq (a b : BitVec 64) :
    BitVec.ofNat 128 (unspread128 (spread64 a.toNat * spread64 b.toNat)) = carryLessMul (w := 128) a b := by
  apply BitVec.eq_of_getElem_eq
  intro k hk
  have h1 : (BitVec.ofNat 128 (unspread128 (spread64 a.toNat * spread64 b.toNat)))[k] =
      (unspread128 (spread64 a.toNat * spread64 b.toNat)).testBit k := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
    simp only [hk, decide_true, Bool.true_and]
  rw [h1, unspread128_testBit, mul_spread64 a.toNat b.toNat a.isLt b.isLt,
      base256_sum_testBit 128 (conv64 a.toNat b.toNat) (fun i _ => conv64_lt _ _ i) (8 * k)]
  have hdiv : 8 * k / 8 = k := by omega
  have hmod : 8 * k % 8 = 0 := by omega
  simp only [hk, decide_true, Bool.true_and, hdiv, hmod, Nat.testBit_zero]
  have hpoly := congrArg (fun P => P.coeff k) (toPoly_carryLessMul (w := 128) a b (by omega))
  rw [toPoly_coeff, ← conv64_zmod2 a b k hk, natCast_zmod2] at hpoly
  simp only [hk, dite_true, BitVec.getLsb_eq_getElem] at hpoly
  have hgoal_eq : (if (carryLessMul (w := 128) a b)[k] = true then (1 : ZMod 2) else 0) =
      (if conv64 a.toNat b.toNat k % 2 = 1 then 1 else 0) := hpoly
  by_cases hbx : (carryLessMul (w := 128) a b)[k] = true
  · rw [if_pos hbx] at hgoal_eq
    rcases Nat.mod_two_eq_zero_or_one (conv64 a.toNat b.toNat k) with hm | hm
    · rw [hm, if_neg (by omega)] at hgoal_eq; exact absurd hgoal_eq (by decide)
    · rw [hbx, hm]; decide
  · have hbf : (carryLessMul (w := 128) a b)[k] = false := Bool.eq_false_iff.mpr hbx
    rw [if_neg hbx] at hgoal_eq
    rcases Nat.mod_two_eq_zero_or_one (conv64 a.toNat b.toNat k) with hm | hm
    · rw [hbf, hm]; decide
    · rw [hm, if_pos rfl] at hgoal_eq; exact absurd hgoal_eq (by decide)

private theorem clmul_0x1B (h : BitVec 64) :
    carryLessMul (w := 128) h reductionConstant =
      zeroExtendTo h ^^^ (zeroExtendTo h <<< 1) ^^^ (zeroExtendTo h <<< 3) ^^^ (zeroExtendTo h <<< 4) := by
  have heq_poly : toPoly (carryLessMul (w := 128) h reductionConstant) =
      toPoly (zeroExtendTo (w := 128) h ^^^ (zeroExtendTo h <<< 1) ^^^ (zeroExtendTo h <<< 3) ^^^ (zeroExtendTo h <<< 4)) := by
    rw [toPoly_carryLessMul h reductionConstant (by omega), toPoly_reductionConstant, baseTail_eq]
    have hlt : (zeroExtendTo (w := 128) h).toNat < 2 ^ 64 := by rw [toNat_zeroExtendTo h (by omega)]; exact h.isLt
    simp only [toPoly_xor]
    rw [toPoly_shiftLeft_no_overflow (zeroExtendTo (w := 128) h) hlt (by omega),
        toPoly_shiftLeft_no_overflow (zeroExtendTo (w := 128) h) hlt (by omega),
        toPoly_shiftLeft_no_overflow (zeroExtendTo (w := 128) h) hlt (by omega),
        toPoly_zeroExtendTo h (by omega)]
    ring
  apply BitVec.eq_of_getElem_eq
  intro k hk
  have hc := congrArg (fun P => P.coeff k) heq_poly
  rw [toPoly_coeff, toPoly_coeff] at hc
  simp only [hk, dite_true, BitVec.getLsb_eq_getElem] at hc
  have hc' : (if (carryLessMul (w := 128) h reductionConstant)[k] = true then (1 : ZMod 2) else 0) =
      (if (zeroExtendTo (w := 128) h ^^^ (zeroExtendTo h <<< 1) ^^^ (zeroExtendTo h <<< 3) ^^^ (zeroExtendTo h <<< 4))[k] = true then 1 else 0) := hc
  by_cases h1 : (carryLessMul (w := 128) h reductionConstant)[k] = true <;>
    by_cases h2 : (zeroExtendTo (w := 128) h ^^^ (zeroExtendTo h <<< 1) ^^^ (zeroExtendTo h <<< 3) ^^^ (zeroExtendTo h <<< 4))[k] = true
  · rw [h1, h2]
  · rw [if_pos h1, if_neg h2] at hc'; exact absurd hc' (by decide)
  · rw [if_neg h1, if_pos h2] at hc'; exact absurd hc' (by decide)
  · rw [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2]

private theorem foldNat_eq (x : BitVec 128) :
    BitVec.ofNat 128 (foldNat x.toNat) = foldStep x := by
  unfold foldNat foldStep
  rw [clmul_0x1B]
  have hh : x.toNat >>> 64 = (highHalf x).toNat := by
    unfold highHalf
    rw [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight]
    symm; apply Nat.mod_eq_of_lt
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_lt_of_lt_mul (by simpa using x.isLt)
  have hl : x.toNat &&& 0xFFFFFFFFFFFFFFFF = (lowHalf x).toNat := by
    unfold lowHalf
    rw [BitVec.toNat_setWidth, show (0xFFFFFFFFFFFFFFFF : Nat) = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hze : ∀ (v : BitVec 64), (zeroExtendTo (w := 128) v).toNat = v.toNat := fun v => toNat_zeroExtendTo v (by omega)
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_xor, BitVec.toNat_shiftLeft, hze, ← hh, ← hl]
  have hlt_h : x.toNat >>> 64 < 2 ^ 64 := by rw [hh]; exact (highHalf x).isLt
  have hlt_l : x.toNat &&& 0xFFFFFFFFFFFFFFFF < 2 ^ 64 := by rw [hl]; exact (lowHalf x).isLt
  have hsh : ∀ s ≤ 4, ((x.toNat >>> 64) <<< s) < 2 ^ 128 := by
    intro s hs; rw [Nat.shiftLeft_eq]
    calc (x.toNat >>> 64) * 2 ^ s < 2 ^ 64 * 2 ^ s := Nat.mul_lt_mul_of_pos_right hlt_h (by positivity)
      _ ≤ 2 ^ 64 * 2 ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hs)
      _ < 2 ^ 128 := by decide
  rw [Nat.mod_eq_of_lt (hsh 1 (by omega)), Nat.mod_eq_of_lt (hsh 3 (by omega)), Nat.mod_eq_of_lt (hsh 4 (by omega))]
  have hbound : ((x.toNat &&& 0xFFFFFFFFFFFFFFFF) ^^^ (x.toNat >>> 64) ^^^ ((x.toNat >>> 64) <<< 1) ^^^
      ((x.toNat >>> 64) <<< 3) ^^^ ((x.toNat >>> 64) <<< 4)) < 2 ^ 128 := by
    repeat' apply Nat.xor_lt_two_pow
    · exact lt_trans hlt_l (by decide)
    · exact lt_trans hlt_h (by decide)
    · exact hsh 1 (by omega)
    · exact hsh 3 (by omega)
    · exact hsh 4 (by omega)
  rw [Nat.mod_eq_of_lt hbound]
  have hcomm : ∀ a b c d e : Nat, a ^^^ b ^^^ c ^^^ d ^^^ e = (b ^^^ c ^^^ d ^^^ e) ^^^ a := by
    intro a b c d e
    calc a ^^^ b ^^^ c ^^^ d ^^^ e
        = a ^^^ (b ^^^ c ^^^ d ^^^ e) := by simp only [Nat.xor_assoc]
      _ = (b ^^^ c ^^^ d ^^^ e) ^^^ a := Nat.xor_comm _ _
  exact hcomm _ _ _ _ _

theorem fastMul_eq (a b : BF64) : fastMul a b = a * b := by
  unfold fastMul fastMul64
  apply BF64.toBitVec_injective
  rw [BF64.toBitVec_ofBitVec, BF64.toBitVec_mul, BF64.reduce]
  set p := unspread128 (spread64 a.toBitVec.toNat * spread64 b.toBitVec.toNat)
  have hp_lt : p < 2 ^ 128 := by
    apply lt_two_pow_of_testBit
    intro k hk; rw [unspread128_testBit]; simp [show ¬ k < 128 by omega]
  have h1 : BitVec.ofNat 128 p = carryLessMul (w := 128) a.toBitVec b.toBitVec := clmulFast_eq a.toBitVec b.toBitVec
  have h2 : BitVec.ofNat 128 (foldNat p) = foldStep (carryLessMul (w := 128) a.toBitVec b.toBitVec) := by
    have := foldNat_eq (BitVec.ofNat 128 p)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp_lt, h1] at this
    exact this
  have hf1_lt : foldNat p < 2 ^ 128 := by
    unfold foldNat
    have hlt_h : p >>> 64 < 2 ^ 64 := by
      rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_lt_of_lt_mul (by simpa using hp_lt)
    have hlt_l : p &&& 0xFFFFFFFFFFFFFFFF < 2 ^ 64 := by
      rw [show (0xFFFFFFFFFFFFFFFF : Nat) = 2 ^ 64 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by positivity)
    repeat' apply Nat.xor_lt_two_pow
    · exact lt_trans hlt_l (by decide)
    · exact lt_trans hlt_h (by decide)
    · rw [Nat.shiftLeft_eq]; exact lt_trans (Nat.mul_lt_mul_of_pos_right hlt_h (by decide)) (by decide)
    · rw [Nat.shiftLeft_eq]; exact lt_trans (Nat.mul_lt_mul_of_pos_right hlt_h (by decide)) (by decide)
    · rw [Nat.shiftLeft_eq]; exact lt_trans (Nat.mul_lt_mul_of_pos_right hlt_h (by decide)) (by decide)
  have h3 : BitVec.ofNat 128 (foldNat (foldNat p)) = foldStep (foldStep (carryLessMul (w := 128) a.toBitVec b.toBitVec)) := by
    have := foldNat_eq (BitVec.ofNat 128 (foldNat p))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hf1_lt, h2] at this
    exact this
  apply BitVec.eq_of_toNat_eq
  unfold lowHalf
  rw [← h3, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide)]


def fastSq (a : BF64) : BF64 := fastMul a a

theorem fastSq_eq (a : BF64) : fastSq a = a ^ 2 := by
  rw [sq, fastSq, fastMul_eq]

def fastPow2 : BF64 → Nat → BF64
  | a, 0 => a
  | a, k + 1 => fastPow2 (fastMul a a) k

theorem fastPow2_eq (a : BF64) (k : Nat) : fastPow2 a k = a ^ (2 ^ k) := by
  induction k generalizing a with
  | zero => simp [fastPow2]
  | succ k ih => rw [fastPow2, ih, fastMul_eq, ← _root_.sq, ← pow_mul, pow_succ']

theorem pow2_fast (a : BF64) : a ^ 2 = fastSq a := (fastSq_eq a).symm
theorem pow3_fast (a : BF64) : a ^ 3 = fastMul a (fastSq a) := by
  rw [fastMul_eq, fastSq_eq]; ring
theorem pow4_fast (a : BF64) : a ^ 4 = fastSq (fastSq a) := by
  rw [fastSq_eq, fastSq_eq]; ring
theorem pow5_fast (a : BF64) : a ^ 5 = fastMul a (fastSq (fastSq a)) := by
  rw [fastMul_eq, fastSq_eq, fastSq_eq]; ring
theorem pow6_fast (a : BF64) : a ^ 6 = fastSq (fastMul a (fastSq a)) := by
  rw [fastSq_eq, fastMul_eq, fastSq_eq]; ring
theorem pow7_fast (a : BF64) : a ^ 7 = fastMul a (fastSq (fastMul a (fastSq a))) := by
  rw [fastMul_eq, fastSq_eq, fastMul_eq, fastSq_eq]; ring
theorem pow8_fast (a : BF64) : a ^ 8 = fastPow2 a 3 := by
  rw [fastPow2_eq]; norm_num
theorem pow16_fast (a : BF64) : a ^ 16 = fastPow2 a 4 := by
  rw [fastPow2_eq]; norm_num

end FastBF64
end ProximityPrize.SubmissionBinaryLower

namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial
section
abbrev elt (n:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 n)
variable {R:Type*} [CommRing R] [CharP R 2]
def leval (ι:BF64 →+* R):List BF64 → R → R
 | [],_ => 0
 | c::cs,x => ι c*x+leval ι cs (x^2)
def plus:List BF64 → List BF64 → List BF64
 | [],ys => ys
 | xs,[] => xs
 | x::xs,y::ys => (x+y)::plus xs ys
def scale (a:BF64) (xs:List BF64):List BF64:=xs.map (FastBF64.fastMul a ·)
def levalFast : List BF64 → BF64 → BF64
 | [],_ => 0
 | c::cs,x => FastBF64.fastMul c x + levalFast cs (FastBF64.fastSq x)
theorem levalFast_eq : ∀ (xs:List BF64) (x:BF64), levalFast xs x = leval (RingHom.id _) xs x
 | [],_ => rfl
 | c::cs,x => by
   simp only [levalFast, leval, RingHom.id_apply, FastBF64.fastMul_eq, FastBF64.fastSq_eq, levalFast_eq cs]
def sq (xs:List BF64):List BF64:=0::xs.map FastBF64.fastSq
def succ (xs:List BF64) (a:BF64):=plus (sq xs) (scale (levalFast xs a) xs)
variable (ι:BF64 →+* R)
theorem lplus (a b:List BF64) (x:R) :
  leval ι (plus a b) x=leval ι a x+leval ι b x:=by
 induction a generalizing b x with
 | nil => simp[plus,leval]
 | cons u us ih =>
  cases b with
  | nil => simp[plus,leval]
  | cons v vs =>
   simp only[plus,leval,map_add,ih]
   ring
theorem lscale (a:BF64) (b:List BF64) (x:R) :
  leval ι (scale a b) x=ι a*leval ι b x:=by
 induction b generalizing x with
 | nil => simp[scale,leval]
 | cons u us ih =>
  change ι (FastBF64.fastMul a u)*x+leval ι (scale a us) (x^2)=ι a*(ι u*x+leval ι us (x^2))
  rw [FastBF64.fastMul_eq]
  rw[map_mul,ih]
  ring
theorem lmap (a:List BF64) (z:BF64) :
  ι (leval (RingHom.id _) a z)=leval ι a (ι z):=by
 induction a generalizing z with
 | nil => simp[leval]
 | cons u us ih => simp only[leval,RingHom.id_apply,map_add,map_mul,ih,map_pow]
theorem ldouble (a:List BF64) (x:R) :
  leval ι (a.map (fun c => c*c)) (x^2)=(leval ι a x)^2:=by
 induction a generalizing x with
 | nil => simp[leval]
 | cons u us ih =>
  rw[List.map_cons,leval,leval,map_mul,ih,add_pow_char _ _ 2,mul_pow,pow_two (ι u)]
theorem lsq (a:List BF64) (x:R) :
  leval ι (sq a) x=(leval ι a x)^2:=by
 have hs : a.map FastBF64.fastSq = a.map (fun c => c * c) := List.map_congr_left (fun c _ => by rw [FastBF64.fastSq_eq, _root_.sq])
 rw[sq,hs,leval,map_zero,zero_mul,zero_add,ldouble]
theorem ladd (a:List BF64) (x y:R) :
  leval ι a (x+y)=leval ι a x+leval ι a y:=by
 induction a generalizing x y with
 | nil => simp[leval]
 | cons u us ih =>
  simp only[leval,add_pow_char _ _ 2,ih]
  ring
theorem lsucc (a:List BF64) (u:BF64) (x:R) :
  leval ι (succ a u) x=leval ι a x*leval ι a (x+ι u):=by
 rw[succ,levalFast_eq,lplus,lsq,lscale,lmap,ladd]
 ring
def tower:ℕ → List BF64
 | 0 => [1]
 | k+1 => succ (tower k) (elt (2^k))
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl
variable {E:Type*} [CommRing E] [CharP E 2] (φ:Fld →+* E)
local notation "emb" => (φ.comp (algebraMap BF64 Fld))
theorem tower_eq (k:ℕ) (hk:k≤21) (x:E) :
  leval emb (tower k) x=(subDomPoly k hk).eval₂ φ x:=by
 induction k generalizing x with
 | zero =>
  have h0:subDomPoly 0 hk=(Polynomial.X:Fld[X]):=by
   unfold subDomPoly
   have h1:(∏ i:Fin (2 ^ 0),((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
     lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩))) =
     (Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨0,by norm_num⟩):=by
    change (∏ i:Fin 1,((Polynomial.X:Fld[X])-C (BinaryIRSProfile.domain ⟨i.val,
     lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) hk)⟩)))=_
    rw[Fin.prod_univ_one]
    rfl
   rw[h1]
   have hd0:BinaryIRSProfile.domain ⟨0,by norm_num⟩=0:=by
    change CompPoly.Extension.Ext.ofBase (BF64.ofBitVec 0#64)=0
    have hb0:BF64.ofBitVec 0#64=0:=BF64.toBitVec_injective rfl
    rw[hb0]
    exact (CompPoly.Extension.Ext.ofBaseRingHom _).map_zero
   rw[hd0,map_zero,sub_zero]
  rw[h0,eval₂_X]
  simp[tower,leval]
 | succ k ih =>
  have lt:2^k<2^21:=Nat.pow_lt_pow_right (by decide) (by omega)
  have h:emb (elt (2^k))=φ (BinaryIRSProfile.domain ⟨2^k,lt⟩):=rfl
  rw[tower,lsucc,h,ih (by omega),ih (by omega),uBOf k hk]
  simp only[eval₂_mul,eval₂_comp,eval₂_add,eval₂_X,eval₂_C]
end
section
variable {R:Type*} [CommRing R] [CharP R 2]
def shift:ℕ → List BF64 → List BF64
 | 0,xs => xs
 | n+1,xs => sq (shift n xs)
def combine (n:ℕ) (u v:BF64) (xs ys:List BF64):List BF64 :=
 plus (scale u xs) (scale v (shift n ys))
variable (ι:BF64 →+* R)
theorem lshift (n:ℕ) (xs:List BF64) (z:R) :
  leval ι (shift n xs) z=(leval ι xs z)^(2^n):=by
 induction n with
 | zero => simp[shift]
 | succ n ih => rw[shift,lsq,ih,pow_succ (2:ℕ) n,pow_mul]
theorem lappend (xs:List BF64) (k:ℕ) (z:R) :
  leval ι (xs ++ List.replicate k 0) z=leval ι xs z:=by
 induction xs generalizing z with
 | nil =>
  simp only[List.nil_append,leval]
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
   rw[List.replicate_succ,leval,map_zero,zero_mul,zero_add]
   exact ih _
 | cons u us ih => rw[List.cons_append,leval,ih,leval]
theorem lcombine {xs ys:List BF64} {z:R} (n k:ℕ) (u v:BF64) (zs:List BF64)
  (bound:combine n u v xs ys=zs ++ List.replicate k 0)
  (x:leval ι xs z=0) (y:leval ι ys z=0):leval ι zs z=0:=by
 have h:leval ι (combine n u v xs ys) z=0:=by
  rw[combine,lplus,lscale,lscale,lshift,x,y,zero_pow (by positivity)]
  ring
 rwa [bound,lappend] at h
noncomputable def linear {F:Type*} [CommRing F] (η:BF64 →+* F) (xs:List BF64):F[X] :=
 leval (C.comp η) xs Polynomial.X
theorem leval_map {S:Type*} [CommRing S] (φ:R →+* S) (xs:List BF64) (z:R) :
  φ (leval ι xs z)=leval (φ.comp ι) xs (φ z):=by
 induction xs generalizing z with
 | nil => simp[leval]
 | cons u us ih => simp only[leval,map_add,map_mul,map_pow,ih,RingHom.comp_apply]
theorem u0T {S:Type*} [CommRing S] (φ:R →+* S) (xs:List BF64) (z:S) :
  (linear ι xs).eval₂ φ z=leval (φ.comp ι) xs z:=by
 have eq:(eval₂RingHom φ z).comp (C.comp ι)=φ.comp ι:=by
  ext y
  simp
 unfold linear
 change (eval₂RingHom φ z) _=_
 rw[leval_map,eq]
 simp
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
section
theorem vanish (M:ι → F[X][X]) (c r:ℕ) (dc:∀ i,(M i).natDegree ≤ c)
  (dim:(c+1)*r<Fintype.card ι) :
  ∃ w:ι → F,w≠0∧∀ j k:ℕ,k< r →
   (((∑ i,C (C (w i))*M i:F[X][X]).coeff j).coeff k)=0:=by
 let T : (ι → F) →ₗ[F] (Fin (c+1) × Fin r → F) :=
  {toFun:=fun w u => ∑ i,w i*((M i).coeff u.1.val).coeff u.2.val
   map_add':=by intro w v;ext u;simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib]
   map_smul':=by intro a w;ext u;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,Finset.mul_sum] }
 have ne:∃ w:ι → F,w≠0∧T w=0:=by
  by_contra h
  push Not at h
  have inj:Function.Injective T:=by
   rw[← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro w hw
   by_contra hn
   exact h w hn hw
  have hi:=LinearMap.finrank_le_finrank_of_injective inj
  rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hi
  omega
 obtain ⟨w,hn,h⟩:=ne
 refine ⟨w,hn,?_⟩
 intro j k hk
 by_cases hj:j< c+1
 ·have eq:=congrFun h (⟨j,hj⟩,⟨k,hk⟩)
  simp only[finsetSum_coeff,coeff_C_mul]
  exact eq
 have top:(∑ i,C (C (w i))*M i:F[X][X]).natDegree ≤ c :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (dc i)
 rw[coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt top (show c<j by omega)),coeff_zero]
theorem visible (P:ι → F[X]) (hn:∀ i,P i≠0)
  (distinct:Function.Injective (fun i => (P i).natDegree)) (w:ι → F) (hw:w≠0) :
  (∑ i,C (w i)*P i:F[X])≠0:=by
 classical
 have some:(Finset.univ.filter (fun i => w i≠0)).Nonempty:=by
  by_contra h
  apply hw
  ext i
  by_contra ne
  exact h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩⟩
 obtain ⟨i,ii,imax⟩:=Finset.exists_max_image _ (fun j => (P j).natDegree) some
 have wi:=(Finset.mem_filter.mp ii).2
 intro eq
 have h:=congrArg (fun p:F[X] => p.coeff (P i).natDegree) eq
 rw[finsetSum_coeff,coeff_zero,Finset.sum_eq_single i] at h
 ·rw[coeff_C_mul] at h
  exact mul_ne_zero wi (leadingCoeff_ne_zero.mpr (hn i)) h
 ·intro j _ nj
  rw[coeff_C_mul]
  by_cases wj:w j=0
  ·rw[wj,zero_mul]
  have b:=imax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wj⟩)
  have lt:(P j).natDegree<(P i).natDegree:=lt_of_le_of_ne b (fun e => nj (distinct e))
  rw[coeff_eq_zero_of_natDegree_lt lt,mul_zero]
 ·simp
def see (σ:F →+* R) (x y:R):F[X][X] →+* R :=
 eval₂RingHom (eval₂RingHom σ y) x
theorem see_zero (σ:F →+* R) (x y:R) (r:ℕ) (z:y^r=0) (p:F[X][X])
  (h:∀ i j:ℕ,j< r → (p.coeff i).coeff j=0):see σ x y p=0:=by
 have zero (i:ℕ):(eval₂RingHom σ y) (p.coeff i)=0:=by
  obtain ⟨v,hv⟩:=X_pow_dvd_iff.mpr (h i)
  rw[hv,map_mul,map_pow]
  simp[z]
 unfold see
 change p.eval₂ (eval₂RingHom σ y) x=0
 rw[eval₂_eq_sum]
 exact Finset.sum_eq_zero (fun i _ => by dsimp only; rw[zero,zero_mul])
theorem see_scalar (σ:F →+* R) (x y:R) (c:F) :
  see σ x y (C (C c))=σ c:=by simp[see]
theorem see_eval (σ:F →+* R) (x y:R) (p:F[X]) :
  see σ x y (C p)=p.eval₂ σ y:=by simp[see]
theorem see_X (σ:F →+* R) (x y:R):see σ x y Polynomial.X=x:=by simp[see]
end
section
structure Source (F:Type) [Field F] where
 e:F[X]
 J:F[X]
 U:F[X]
 ℓ:ℕ
variable (S:Source F)
def Packed (a b c:ℕ) (p:F[X]):Prop :=
 ∃ W:F[X][X],W.natDegree ≤ c ∧
 ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
  y^S.ℓ=0 → S.J.eval₂ σ x=0 → S.U.eval₂ σ x=0 → IsUnit (S.e.eval₂ σ x) →
  (S.e.eval₂ σ x)^a*(eval₂RingHom σ (x+y)) p =
  (S.e.eval₂ σ x)^b*see σ x y W
variable {S} {a b c a' b' c':ℕ} {p q:F[X]}
theorem Packed.mul (h:Packed S a b c p) (g:Packed S a' b' c' q) :
  Packed S (a+a') (b+b') (c+c') (p*q):=by
 obtain ⟨W,dW,hW⟩:=h
 obtain ⟨V,dV,hV⟩:=g
 refine ⟨W*V,natDegree_mul_le.trans (Nat.add_le_add dW dV),?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_mul,map_mul,pow_add,pow_add,mul_mul_mul_comm,
  hW R σ x y nil hJ hU he,hV R σ x y nil hJ hU he]
 exact mul_mul_mul_comm _ _ _ _
theorem Packed.add (h:Packed S a b c p) (g:Packed S a b c q) :
  Packed S a b c (p+q):=by
 obtain ⟨W,dW,hW⟩:=h
 obtain ⟨V,dV,hV⟩:=g
 refine ⟨W+V,(natDegree_add_le _ _).trans (max_le dW dV),?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_add,map_add,mul_add,mul_add,hW R σ x y nil hJ hU he,hV R σ x y nil hJ hU he]
theorem Packed.const (S:Source F) (z:F):Packed S 0 0 0 (C z):=by
 refine ⟨C (C z),(natDegree_C _).le,?_⟩
 intro R _ _ σ x y nil hJ hU he
 simp[see_scalar]
theorem Packed.pow (h:Packed S a b c p) (n:ℕ) :
  Packed S (n*a) (n*b) (n*c) (p^n):=by
 obtain ⟨W,dW,hW⟩:=h
 refine ⟨W^n,by rw[natDegree_pow]; exact Nat.mul_le_mul_left n dW,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_pow,map_pow,Nat.mul_comm n a,Nat.mul_comm n b,pow_mul,pow_mul,
  ← mul_pow,← mul_pow,hW R σ x y nil hJ hU he]
theorem Packed.scale (h:Packed S a b c p) (z:F) :
  Packed S a b c (C z*p):=by simpa using (Packed.const S z).mul h
theorem Packed.raise (h:Packed S a b c p) (d:c ≤ c') :
  Packed S a b c' p:=by
 obtain ⟨W,dW,hW⟩:=h
 exact ⟨W,dW.trans d,hW⟩
theorem Packed.X (S:Source F):Packed S 0 0 1 Polynomial.X:=by
 refine ⟨Polynomial.X+C Polynomial.X,(natDegree_add_le _ _).trans (max_le
  natDegree_X.le (by rw[natDegree_C];decide)),?_⟩
 intro R _ _ σ x y nil hJ hU he
 simp[see_X,see_eval]
theorem Packed.shift (h:Packed S a b c p) (m:ℕ) :
  Packed S a b (c+m) (p*Polynomial.X^m):=by simpa using h.mul ((Packed.X S).pow m)
end
section
variable (S:Source F)
def Universal (r:ℕ) (p:F[X]):Prop :=
 ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
  y^r=0 → S.J.eval₂ σ x=0 → S.U.eval₂ σ x=0 → IsUnit (S.e.eval₂ σ x) →
  (eval₂RingHom σ (x+y)) p=0
theorem interpolateWith (P:ι → F[X]) (a b c r M:ℕ)
  (pack:∀ i,Packed S a b c (P i))
  (deg:∀ i,(P i).natDegree≤M)
  (ind:∀ (w:ι → F),w≠0 → (∑ i,C (w i)*P i:F[X])≠0)
  (bound:r≤S.ℓ) (count:(c+1)*r<Fintype.card ι) :
  ∃ p:F[X],p≠0∧p.natDegree≤M∧Universal S r p:=by
 classical
 unfold Packed at pack
 choose W hd hv using pack
 obtain ⟨w,hn,hw⟩:=vanish W c r hd count
 refine ⟨_,ind w hn,natDegree_sum_le_of_forall_le _ _
  (fun i _ => (natDegree_C_mul_le _ _).trans (deg i)),?_⟩
 intro R _ _ σ x y nil hJ hU he
 have zs:=see_zero σ x y r nil _ hw
 have nil':y^S.ℓ=0:=pow_eq_zero_of_le bound nil
 apply (he.pow a).mul_right_inj.mp
 rw[mul_zero,map_sum,Finset.mul_sum]
 trans (S.e.eval₂ σ x)^b*see σ x y (∑ i,C (C (w i))*W i)
 ·rw[map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw[map_mul,map_mul,see_scalar,show (eval₂RingHom σ (x+y)) (C (w i))=σ (w i) by simp,mul_left_comm,
   mul_left_comm ((S.e.eval₂ σ x)^b),hv i R σ x y nil' hJ hU he]
 rw[zs,mul_zero]
theorem interpolate (P:ι → F[X]) (a b c r M:ℕ)
  (pack:∀ i,Packed S a b c (P i))
  (nz:∀ i,P i≠0) (deg:∀ i,(P i).natDegree≤M)
  (inj:Function.Injective (fun i => (P i).natDegree))
  (bound:r≤S.ℓ) (count:(c+1)*r<Fintype.card ι) :
  ∃ p:F[X],p≠0∧p.natDegree≤M∧Universal S r p:=by
 exact interpolateWith S P a b c r M pack deg (visible P nz inj) bound count
theorem Universal.mul [CharP F 2] (r:ℕ) (p:F[X])
  (univ:Universal S r p) {L:Type} [Field L] (φ:F →+* L)
  (x:L) (hx:(S.J.map φ).eval x=0) (hy:(S.U.map φ).eval x=0)
  (he:(S.e.map φ).eval x≠0):((Polynomial.X:L[X])-C x)^r∣(p.map φ):=by
 let I:=Ideal.span ({((Polynomial.X:L[X])-C x)^r}:Set L[X])
 let A:=L[X] ⧸ I
 let q:L[X] →+* A:=Ideal.Quotient.mk I
 change _∣_
 rw[← Ideal.mem_span_singleton,← Ideal.Quotient.eq_zero_iff_mem]
 change q (p.map φ)=0
 rcases subsingleton_or_nontrivial A with hs|ht
 ·exact Subsingleton.elim _ _
 let:Nontrivial A:=ht
 let z:L →+* A:=q.comp C
 let σ:F →+* A:=z.comp φ
 have:CharP A 2:=charP_of_injective_ringHom σ.injective 2
 have nil:(q ((Polynomial.X:L[X])-C x))^r=0:=by
  rw[← map_pow]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_span_singleton_self _)
 have ex (p:F[X]):p.eval₂ σ (z x)=z ((p.map φ).eval x):=by
  have e:eval₂RingHom σ (z x)=z.comp ((evalRingHom x).comp (mapRingHom φ)):=by
   ext<;>simp[σ]
  exact DFunLike.congr_fun e p
 have e:eval₂RingHom σ (z x+q ((Polynomial.X:L[X])-C x))=q.comp (mapRingHom φ):=by
  ext<;>simp[σ,z]
 have h:=univ A σ (z x) (q ((Polynomial.X:L[X])-C x)) nil
  (by rw[ex,hx,map_zero]) (by rw[ex,hy,map_zero]) (by rw[ex];exact (isUnit_iff_ne_zero.mpr he).map z)
 rw[e] at h
 exact h
end
section
def here (p:F[X]):F[X][X]:=p.map C
def step (p:F[X]):F[X][X]:=(here p).comp (Polynomial.X+C Polynomial.X)
theorem here_deg (p:F[X]):(here p).natDegree≤p.natDegree:=natDegree_map_le
theorem step_deg (p:F[X]):(step p).natDegree≤p.natDegree:=by
 apply natDegree_comp_le.trans
 simpa using Nat.mul_le_mul (here_deg p) (show (Polynomial.X+C Polynomial.X:F[X][X]).natDegree≤1 from
  (natDegree_add_le _ _).trans (max_le natDegree_X.le (by rw[natDegree_C];decide)))
theorem see_here (σ:F →+* R) (x y:R) (p:F[X]) :
  see σ x y (here p)=p.eval₂ σ x:=by
 have eq:(see σ x y).comp (mapRingHom C)=eval₂RingHom σ x:=by
  ext<;>simp[see]
 exact DFunLike.congr_fun eq p
theorem see_step (σ:F →+* R) (x y:R) (p:F[X]) :
  see σ x y (step p)=p.eval₂ σ (x+y):=by
 have eq:(see σ x y).comp ((eval₂RingHom C (Polynomial.X+C Polynomial.X)).comp
   (mapRingHom C))=eval₂RingHom σ (x+y):=by
  ext<;>simp[see]
 exact DFunLike.congr_fun eq p
def AddPoly (f:F[X]):Prop :=
 ∀ (R:Type) [CommRing R] [CharP R 2] (σ:F →+* R) (x y:R),
  f.eval₂ σ (x+y)=f.eval₂ σ x+f.eval₂ σ y
open ucw in
theorem add_linear [CharP F 2] (ι:BF64 →+* F) (xs:List BF64):AddPoly (linear ι xs):=by
 intro R _ _ σ x y
 rw[u0T,u0T,u0T,ladd]
variable (S:Source F)
theorem pack_J (h p:F[X]) (add:AddPoly h) (eq:S.J=h*S.e+p) :
  Packed S 1 0 (S.e.natDegree+max S.e.natDegree p.natDegree) S.J:=by
 let W:=(here S.e*step S.e)*C h+here S.e*step p-here p*step S.e
 refine ⟨W,?_,?_⟩
 ·have a:=natDegree_mul_le.trans (Nat.add_le_add (here_deg S.e) (step_deg S.e))
  have b:((here S.e*step S.e)*C h).natDegree≤S.e.natDegree+S.e.natDegree:=by
   apply natDegree_mul_le.trans
   simpa using Nat.add_le_add a (natDegree_C h).le
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans
   (max_le (b.trans (Nat.add_le_add_left (le_max_left _ _) _))
   (natDegree_mul_le.trans (Nat.add_le_add (here_deg S.e) ((step_deg p).trans (le_max_right _ _))))))
   (natDegree_mul_le.trans (by rw[Nat.add_comm]; exact Nat.add_le_add (step_deg S.e) ((here_deg p).trans (le_max_right _ _)))))
 intro R _ _ σ x y nil hJ hU he
 rw[eq,eval₂_add,eval₂_mul] at hJ
 unfold W
 simp only[eq,pow_one,pow_zero,one_mul,map_sub,map_add,map_mul,see_here,see_step,see_eval]
 change S.e.eval₂ σ x*(h.eval₂ σ (x+y)*S.e.eval₂ σ (x+y)+p.eval₂ σ (x+y))=_
 rw[add R σ x y]
 linear_combination S.e.eval₂ σ (x+y)*hJ
theorem pack_e:Packed S 1 0 (S.e.natDegree+S.e.natDegree) S.e:=by
 refine ⟨here S.e*step S.e,natDegree_mul_le.trans (Nat.add_le_add (here_deg _) (step_deg _)),?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[map_mul,see_here,see_step,pow_one,pow_zero,one_mul]
 rfl
theorem step_pow [CharP R 2] (σ:F →+* R) (x y:R) (j:ℕ)
  (nil:y^(2^j)=0) (p:F[X]) :
  (p.eval₂ σ (x+y))^(2^j)=(p.eval₂ σ x)^(2^j):=by
 have eq:(frobenius R 2 ^ j).comp (eval₂RingHom σ (x+y)) =
   (frobenius R 2 ^ j).comp (eval₂RingHom σ x):=by
  ext<;>simp[iterate_frobenius,nil]
 simpa [iterate_frobenius] using DFunLike.congr_fun eq p
theorem pack_U (l p:F[X]) (j:ℕ) (pow:S.ℓ=2^j) (add:AddPoly l)
  (eq:S.U=l*S.e^S.ℓ+p^S.ℓ):Packed S 0 S.ℓ 0 S.U:=by
 refine ⟨C l,(natDegree_C _).le,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[pow] at nil
 rw[eq,eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,pow] at hU
 rw[pow_zero,one_mul,see_eval,eq]
 change (l*S.e^S.ℓ+p^S.ℓ).eval₂ σ (x+y)=_
 rw[eval₂_add,eval₂_mul,eval₂_pow,eval₂_pow,pow,step_pow σ x y j nil,step_pow σ x y j nil,
  add R σ x y]
 linear_combination hU
theorem pack_ep (j:ℕ) (pow:S.ℓ=2^j):Packed S 0 S.ℓ 0 (S.e^S.ℓ):=by
 refine ⟨1,natDegree_one.le,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[pow] at nil
 rw[pow_zero,one_mul,map_one,mul_one]
 change (S.e^S.ℓ).eval₂ σ (x+y)=_
 rw[eval₂_pow,pow,step_pow σ x y j nil]
end
section
def Offers (S:Source F) (a b c d:ℕ):Prop :=
 ∃ p:F[X],p≠0∧p.natDegree=d∧Packed S a b c p
def Cut (S:Source F) (B:ℕ):Prop :=
 ∃ r:ℕ,0< r∧∃ p:F[X],p≠0∧p.natDegree<(B+1)*r∧Universal S r p
variable {S:Source F} {a b c d a' b' c' d':ℕ}
theorem Offers.mul (h:Offers S a b c d) (g:Offers S a' b' c' d') :
  Offers S (a+a') (b+b') (c+c') (d+d'):=by
 obtain ⟨p,hp,dp,cp⟩:=h
 obtain ⟨q,hq,dq,cq⟩:=g
 exact ⟨_,mul_ne_zero hp hq,by rw[natDegree_mul hp hq,dp,dq],cp.mul cq⟩
theorem Offers.pow (h:Offers S a b c d) (i:ℕ) :
  Offers S (i*a) (i*b) (i*c) (i*d):=by
 obtain ⟨p,hp,dp,cp⟩:=h
 exact ⟨_,pow_ne_zero i hp,by rw[natDegree_pow,dp],cp.pow i⟩
theorem Offers.mix (h:Offers S a b c d) (g:Offers S a b c (d+d'))
  (m i:ℕ) (le:i≤ m) :
  Offers S (m*a) (m*b) (m*c) (m*d+i*d'):=by
 have t:=(h.pow (m-i)).mul (g.pow i)
 rw[Nat.mul_add i d d',← Nat.add_assoc,← Nat.add_mul,← Nat.add_mul,← Nat.add_mul,
  ← Nat.add_mul,Nat.sub_add_cancel le] at t
 exact t
theorem Offers.shift (h:Offers S a b c d) (i:ℕ) :
  Offers S a b (c+i) (d+i):=by
 obtain ⟨p,hp,dp,cp⟩:=h
 exact ⟨_,mul_ne_zero hp (pow_ne_zero i X_ne_zero),
  by rw[natDegree_mul hp (pow_ne_zero _ X_ne_zero),dp,natDegree_X_pow],cp.shift i⟩
theorem Offers.raise (h:Offers S a b c d) (le:c≤ c') :
  Offers S a b c' d:=by
 obtain ⟨p,hp,dp,cp⟩:=h
 exact ⟨p,hp,dp,cp.raise le⟩
theorem schedule (T:ι → ℕ) (h:∀ i,Offers S a b c (T i))
  (r B:ℕ) (pos:0< r) (low:r≤S.ℓ)
  (distinct:Function.Injective T) (high:∀ i,T i<(B+1)*r)
  (count:(c+1)*r<Fintype.card ι):Cut S B:=by
 unfold Offers at h
 choose P nz eq ok using h
 have inj:Function.Injective (fun i => (P i).natDegree):=by
  intro i j ij
  apply distinct
  exact (eq i).symm.trans (ij.trans (eq j))
 have top (i:ι):(P i).natDegree≤(B+1)*r-1:=by rw[eq]; exact Nat.le_sub_one_of_lt (high i)
 obtain ⟨p,hp,dp,z⟩:=interpolate S P a b c r _ ok nz top inj low count
 have hh:0<(B+1)*r:=by positivity
 exact ⟨r,pos,p,hp,by omega,z⟩
def Axis (S:Source F) (a b c d t:ℕ):Prop :=
 Offers S a b c d∧Offers S a b c (d+t)
theorem Axis.mix {t:ℕ} (u:Axis S a b c d t) (m:ℕ) (i:Fin (m+1)) :
  Offers S (m*a) (m*b) (m*c) (m*d+i.val*t):=u.1.mix u.2 m i.val (by omega)
theorem flat (S:Source F):Axis S 0 0 0 0 0:=by
 have o:Offers S 0 0 0 0:=⟨1,one_ne_zero,natDegree_one,by simpa using Packed.const S 1⟩
 exact ⟨o,o⟩
theorem grid {t t' A B C D T:ℕ} (u:Axis S a b c d t) (v:Axis S a' b' c' d' t')
  (w:Axis S A B C D T) (m n l k r M:ℕ) (pos:0< r) (low:r≤ S.ℓ)
  (distinct:Function.Injective (fun z:Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1) =>
   z.1.val*t+z.2.1.val*t'+z.2.2.1.val*T+z.2.2.2.val))
  (high:m*(d+t)+n*(d'+t')+l*(D+T)+k<(M+1)*r)
  (count:(m*c+n*c'+l*C+k+1)*r<(m+1)*(n+1)*(l+1)*(k+1)):Cut S M:=by
 let T0 (z:Fin (m+1) × Fin (n+1) × Fin (l+1) × Fin (k+1)) :=
  (m*d+z.1.val*t)+(n*d'+z.2.1.val*t')+(l*D+z.2.2.1.val*T)+z.2.2.2.val
 have supply (z):Offers S (m*a+n*a'+l*A) (m*b+n*b'+l*B) (m*c+n*c'+l*C+k) (T0 z) :=
  (((u.mix m z.1).mul (v.mix n z.2.1)).mul (w.mix l z.2.2.1) |>.shift z.2.2.2.val).raise (by omega)
 apply schedule T0 supply r M pos low
 ·intro x y eq
  unfold T0 at eq
  apply distinct
  dsimp only
  omega
 ·intro z
  unfold T0
  rw[Nat.mul_add,Nat.mul_add,Nat.mul_add] at high
  have:=Nat.mul_le_mul_right t (show z.1.val ≤ m by omega)
  have:=Nat.mul_le_mul_right t' (show z.2.1.val≤n by omega)
  have:=Nat.mul_le_mul_right T (show z.2.2.1.val≤l by omega)
  omega
 ·simp only[Fintype.card_prod,Fintype.card_fin]
  simpa only [Nat.mul_assoc] using count
end
section
def pick (p q:F[X]) (i:Bool):F[X]:=if i then p else q
theorem pair_zero {p q:F[X]} (pn:p≠0) (cop:IsCoprime p q)
  (f:Bool → F[X]) (df:(f false).natDegree<p.natDegree)
  (zero:(∑ i,pick p q i*f i)=0):∀ i,f i=0:=by
 simp only[Fintype.sum_bool,pick,if_true,Bool.false_eq_true,if_false] at zero
 have dv:p∣f false:=cop.dvd_of_dvd_mul_left
  ⟨-f true,by linear_combination zero⟩
 have hz:f false=0:=by
  by_contra ne
  exact (not_le_of_gt df) (natDegree_le_of_dvd dv ne)
 rw[hz,mul_zero,add_zero] at zero
 rintro (_|_)
 ·exact hz
 ·exact (mul_eq_zero.mp zero).resolve_left pn
def square (p q u v:F[X]) (k:ℕ) (i:Bool × Bool × Fin (k+1)):F[X] :=
 pick p q i.1*pick u v i.2.1*Polynomial.X^i.2.2.val
def row {k:ℕ} (w:Fin (k+1) → F):F[X] := ∑ i,C (w i)*Polynomial.X^i.val
theorem row_deg {k:ℕ} (w:Fin (k+1) → F):(row w).natDegree≤k:=by
 apply natDegree_sum_le_of_forall_le
 intro i _
 exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X_pow];omega)
theorem row_zero {k:ℕ} (w:Fin (k+1) → F) (z:row w=0) (i:Fin (k+1)):w i=0:=by
 by_contra h
 have ne:w≠0:=fun eq => h (congrFun eq i)
 apply visible (fun j:Fin (k+1) => (Polynomial.X:F[X])^j.val)
  (fun j => pow_ne_zero _ X_ne_zero) _ w ne z
 intro l m eq
 simpa only [natDegree_X_pow,Fin.val_inj] using eq
theorem uDdk {p q u v:F[X]} (k:ℕ) (pn:p≠0) (un:u≠0)
  (pc:IsCoprime p q) (uc:IsCoprime u v) (dv:v.natDegree≤u.natDegree)
  (dk:k<u.natDegree) (du:u.natDegree+k<p.natDegree)
  (w:Bool × Bool × Fin (k+1) → F) (hn:w≠0) :
  (∑ i,C (w i)*square p q u v k i)≠0:=by
 let r (i j:Bool):=row (fun t => w (i,j,t))
 let f (i:Bool) := ∑ j,pick u v j*r i j
 have df:(f false).natDegree≤u.natDegree+k:=by
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  exact Nat.add_le_add (by unfold pick; split; exact le_rfl;exact dv) (row_deg _)
 have eq:(∑ i,C (w i)*square p q u v k i)=∑ i,pick p q i*f i:=by
  rw[Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  unfold f
  rw[Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold r row
  rw[Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  unfold square
  ring
 rw[eq]
 intro z
 have fz:=pair_zero pn pc f (df.trans_lt du) z
 apply hn
 funext ⟨i,j,t⟩
 have rz:=pair_zero un uc (r i) ((row_deg _).trans_lt dk) (fz i)
 exact row_zero _ (rz j) t
theorem square_cut (S:Source F) (c k M:ℕ)
  (pc:IsCoprime S.J S.e) (uc:IsCoprime S.U (S.e^S.ℓ))
  (pn:S.J≠0) (un:S.U≠0)
  (pj:Packed S 1 0 c S.J) (pe:Packed S 1 0 c S.e)
  (pu:Packed S 0 S.ℓ 0 S.U) (pv:Packed S 0 S.ℓ 0 (S.e^S.ℓ))
  (de:S.e.natDegree≤S.J.natDegree) (dv:(S.e^S.ℓ).natDegree≤S.U.natDegree)
  (dk:k<S.U.natDegree) (du:S.U.natDegree+k<S.J.natDegree)
  (low:3≤ S.ℓ) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (count:(c+k+1)*3<4*(k+1)):Cut S M:=by
 let P:=square S.J S.e S.U (S.e^S.ℓ) k
 have pk (z):Packed S 1 S.ℓ (c+k) (P z):=by
  have a:Packed S 1 0 c (pick S.J S.e z.1):=by unfold pick;split;exact pj;exact pe
  have b:Packed S 0 S.ℓ 0 (pick S.U (S.e^S.ℓ) z.2.1):=by unfold pick;split;exact pu;exact pv
  simpa [P,square] using ((a.mul b).shift z.2.2.val).raise
   (show c+0+z.2.2.val ≤ c+k by omega)
 have top (z):(P z).natDegree≤S.J.natDegree+S.U.natDegree+k:=by
  apply natDegree_mul_le.trans
  apply Nat.add_le_add
  ·apply natDegree_mul_le.trans
   exact Nat.add_le_add (by unfold pick;split;exact le_rfl;exact de)
    (by unfold pick;split;exact le_rfl;exact dv)
  ·rw[natDegree_X_pow];omega
 have count':(c+k+1)*3<Fintype.card (Bool × Bool × Fin (k+1)):=by
  simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
  omega
 obtain ⟨p,hp,dp,cut⟩:=interpolateWith S P 1 S.ℓ (c+k) 3 _ pk top
  (uDdk k pn un pc uc dv dk du) low count'
 exact ⟨3,by decide,p,hp,dp.trans_lt high,cut⟩
end
section
structure Frame (S:Source F) (P D:ℕ) (h l p:F[X]):Prop where
 len:S.ℓ=P
 pow:∃ j,P=2^j
 jn:S.J≠0
 en:S.e≠0
 un:S.U≠0
 red:IsCoprime S.J S.e
 redU:IsCoprime S.U (S.e^S.ℓ)
 high:AddPoly h
 low:AddPoly l
 ej:S.J=h*S.e+p
 eu:S.U=l*S.e^S.ℓ+p^S.ℓ
 jd:S.J.natDegree=S.e.natDegree+D
 top:S.U.natDegree=max (P*S.e.natDegree+P/2) (P*p.natDegree)
variable {S:Source F} {P D:ℕ} {h l p:F[X]}
theorem Frame.pack (f:Frame S P D h l p) {c:ℕ}
  (bound:S.e.natDegree+max S.e.natDegree p.natDegree ≤ c) :
  Packed S 1 0 c S.J∧Packed S 1 0 c S.e ∧
  Packed S 0 S.ℓ 0 S.U∧Packed S 0 S.ℓ 0 (S.e^S.ℓ):=by
 obtain ⟨j,hj⟩:=f.pow
 exact ⟨(pack_J S h p f.high f.ej).raise bound,(pack_e S).raise
  ((Nat.add_le_add_left (le_max_left S.e.natDegree p.natDegree) _).trans bound),
  pack_U S l p j (f.len.trans hj) f.low f.eu,pack_ep S j (f.len.trans hj)⟩
theorem Frame.axes (f:Frame S P D h l p) {d c T:ℕ}
  (ed:S.e.natDegree=d) (yd:S.U.natDegree=P*d+T)
  (bound:d+max d p.natDegree ≤ c) :
  Axis S 1 0 c d D∧Axis S 0 P 0 (P*d) T:=by
 obtain ⟨a,b,c0,e⟩:=f.pack (c:=c) (by rwa [ed])
 have le:=f.len
 rw[le] at c0 e
 exact ⟨⟨⟨S.e,f.en,ed,b⟩,⟨S.J,f.jn,by rw[f.jd,ed],a⟩⟩,
  ⟨⟨_,pow_ne_zero P f.en,by rw[natDegree_pow,ed],e⟩,⟨S.U,f.un,yd,c0⟩⟩⟩
theorem Frame.smallSquare (f:Frame S P D h l p) (c k M:ℕ)
  (bound:S.e.natDegree+max S.e.natDegree p.natDegree ≤ c)
  (dk:k<S.U.natDegree) (du:S.U.natDegree+k<S.J.natDegree)
  (low:3≤ P) (high:S.J.natDegree+S.U.natDegree+k<(M+1)*3)
  (count:(c+k+1)*3<4*(k+1)):Cut S M:=by
 obtain ⟨a,b,c0,e⟩:=f.pack bound
 exact square_cut S c k M f.red f.redU f.jn f.un a b c0 e
  (by rw[f.jd];omega) (by rw[natDegree_pow,f.len,f.top];omega) dk du
  (by rwa [f.len]) high count
theorem Frame.direct (f:Frame S P D h l p) (M:ℕ) (b:S.U.natDegree≤M) :
  Cut S M:=by
 refine ⟨1,by decide,S.U,f.un,by omega,?_⟩
 intro R _ _ σ x y nil hJ hU he
 rw[pow_one] at nil
 rw[nil,add_zero]
 exact hU
theorem Frame.cap32 (f:Frame S 128 16384 h l p) (y:S.U.natDegree≤15104) :
  Cut S ((17408+S.U.natDegree)/3):=by
 by_cases sm:S.U.natDegree≤8704
 ·exact f.direct _ (by omega)
 have:=f.top
 have:=f.jd
 exact f.smallSquare 236 768 _ (by omega) (by omega) (by omega) (by decide)
  (by omega) (by decide)
theorem Frame.cap64 (f:Frame S 256 8192 h l p) (y:S.U.natDegree≤7808) :
  Cut S ((8448+S.U.natDegree)/3):=by
 by_cases sm:S.U.natDegree≤4224
 ·exact f.direct _ (by omega)
 have:=f.top
 have:=f.jd
 exact f.smallSquare 60 192 _ (by omega) (by omega) (by omega) (by decide)
  (by omega) (by decide)
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
section
variable [CharP F 2] (η:BF64 →+* F)
def atIndex (xs:List BF64) (n:ℕ):BF64:=xs[n]?.getD 0
theorem uAA7 (u:BF64) (xs:List BF64) :
  linear η (u::xs)=C (η u)*Polynomial.X+expand F 2 (linear η xs):=by
 have t:=u0T η C xs ((Polynomial.X:F[X])^2)
 exact congrArg (fun p => C (η u)*Polynomial.X+p) t.symm
theorem uek (xs:List BF64) (n:ℕ) :
  (linear η xs).coeff (2^n)=η (atIndex xs n):=by
 induction xs generalizing n with
 | nil => simp[linear,leval,atIndex]
 | cons u xs ih =>
  rw[uAA7,coeff_add,coeff_C_mul,coeff_X]
  cases n with
  | zero =>
   rw[pow_zero,coeff_expand (by decide:0<(2:ℕ)),ite_eq_right (by decide:¬ (2:ℕ)∣1)]
   simp[atIndex]
  | succ n =>
   have ne:2^(n+1)≠(1:ℕ):=ne_of_gt (one_lt_pow₀ (by decide) (by omega))
   rw[ite_eq_right (by omega),mul_zero,zero_add,pow_succ,
    coeff_expand_mul (by decide:0<(2:ℕ)),ih]
   simp[atIndex]
theorem ujC (xs:List BF64) (i:ℕ) (len:xs.length ≤ i+1) :
  (linear η xs).natDegree≤2^i:=by
 induction xs generalizing i with
 | nil => simp[linear,leval]
 | cons u xs ih =>
  rw[uAA7]
  apply (natDegree_add_le _ _).trans
  apply max_le
  ·exact (natDegree_C_mul_le _ _).trans (by rw[natDegree_X];exact Nat.one_le_pow _ _ (by decide))
  rw[natDegree_expand]
  cases i with
  | zero =>
   have:xs=[]:=List.eq_nil_of_length_eq_zero (by simp only[List.length_cons] at len;omega)
   simp[this,linear,leval]
  | succ i =>
   rw[pow_succ]
   exact Nat.mul_le_mul_right _ (ih _ (by simp only[List.length_cons] at len;omega))
theorem udv (xs:List BF64) (i:ℕ) (len:xs.length ≤ i+1)
  (nz:atIndex xs i≠0):(linear η xs).natDegree=2^i:=by
 refine le_antisymm (ujC η xs i len) (le_natDegree_of_ne_zero ?_)
 rw[uek]
 exact (map_ne_zero η).mpr nz
theorem usv (xs:List BF64) (n:ℕ) (ne:(linear η xs).coeff n≠0) :
  ∃ j,n=2^j:=by
 induction xs generalizing n with
 | nil => simp[linear,leval] at ne
 | cons u xs ih =>
  by_cases h:n=1
  ·exact ⟨0,h⟩
  rw[uAA7,coeff_add,coeff_C_mul,coeff_X,ite_eq_right (by omega),
   mul_zero,zero_add,coeff_expand (by decide:0<(2:ℕ))] at ne
  split at ne
  ·obtain ⟨j,hj⟩:=ih _ ne
   exact ⟨j+1,by rw[pow_succ,←hj];omega⟩
  contradiction
end
section
def dot (i:ℕ) (w xs:List BF64):BF64 :=
 match w with
 | [] => 0
 | a::w => FastBF64.fastMul a (atIndex xs i)+dot (i+1) w xs
variable (η:BF64 →+* F)
def readVec (i:ℕ) (w:List BF64) (p:F[X]):F :=
 match w with
 | [] => 0
 | a::w => η a*p.coeff (2^i)+readVec (i+1) w p
theorem read_zero (i:ℕ) (w:List BF64):readVec η i w 0=0:=by
 induction w generalizing i<;>simp_all [readVec]
theorem read_add (i:ℕ) (w:List BF64) (p q:F[X]) :
  readVec η i w (p+q)=readVec η i w p+readVec η i w q:=by
 induction w generalizing i with
 | nil => simp[readVec]
 | cons a w ih => rw[readVec,readVec,readVec,ih,coeff_add];ring
theorem read_scale (i:ℕ) (w:List BF64) (z:F) (p:F[X]) :
  readVec η i w (C z*p)=z*readVec η i w p:=by
 induction w generalizing i with
 | nil => simp[readVec]
 | cons a w ih => rw[readVec,readVec,ih,coeff_C_mul];ring
omit [Fintype ι] in
theorem read_sum (i:ℕ) (w:List BF64) (p:ι → F[X]) (s:Finset ι) :
  readVec η i w (∑ j∈s,p j) = ∑ j∈s,readVec η i w (p j):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp[read_zero]
 | @insert a s ne ih => rw[Finset.sum_insert ne,Finset.sum_insert ne,read_add,ih]
theorem read_agree (i:ℕ) (w:List BF64) (p q:F[X])
  (same:∀ j,i≤ j → j < i+w.length → p.coeff (2^j)=q.coeff (2^j)) :
  readVec η i w p=readVec η i w q:=by
 induction w generalizing i with
 | nil => rfl
 | cons a w ih =>
  rw[List.length_cons] at same
  rw[readVec,readVec,same i le_rfl (by omega),ih (i+1)
   (fun j lo hi => same j (by omega) (by omega))]
variable [CharP F 2]
theorem ui0 (i:ℕ) (w xs:List BF64) :
  readVec η i w (linear η xs)=η (dot i w xs):=by
 induction w generalizing i with
 | nil => simp[dot,readVec]
 | cons a w ih => rw[dot,FastBF64.fastMul_eq,readVec,map_add,map_mul,uek,ih]
theorem ujc (n:ℕ) (xs:List BF64) :
  (linear η xs)^(2^n)=linear η (shift n xs):=by
 unfold linear
 rw[lshift]
theorem recover [DecidableEq ι] (n:ℕ) (w rows:ι → List BF64) (P:ι → F[X])
  (correct:∀ i j,dot n (w i) (rows j)=if i=j then 1 else 0)
  (matchRows:∀ i j k,n≤ k → k< n+(w i).length → (P j).coeff (2^k) =
   (linear η (rows j)).coeff (2^k))
  (v:ι → F) (ne:v≠0):(∑ j,C (v j)*P j)≠0:=by
 classical
 intro eq
 apply ne
 funext i
 have t:=congrArg (readVec η n (w i)) eq
 rw[read_zero,read_sum,Finset.sum_eq_single i] at t
 ·rw[read_scale,read_agree η n (w i) _ _ (matchRows i i),ui0,correct,
   ite_eq_left rfl,map_one,mul_one] at t
  exact t
 ·intro j _ nj
  rw[read_scale,read_agree η n (w i) _ _ (matchRows i j),ui0,correct,
   ite_eq_right (Ne.symm nj),map_zero,mul_zero]
 simp
end
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
open ucw
section
def Sparse (p:F[X]):Prop := ∀ n:ℕ,0< n → p.coeff n≠0 → ∃ j,n=2^j
variable [CharP F 2]
theorem ueW (η:BF64 →+* F) (xs:List BF64):Sparse (linear η xs) :=
 fun i _ ne => usv η xs i ne
omit [CharP F 2] in
theorem u1C {p:F[X]} (d:p.natDegree≤2):Sparse p:=by
 intro i hi ne
 have:=le_natDegree_of_ne_zero ne
 by_cases z:i=1
 ·exact ⟨0,z⟩
 exact ⟨1,by omega⟩
omit [CharP F 2] in
theorem Sparse.add {p q:F[X]} (a:Sparse p) (b:Sparse q):Sparse (p+q):=by
 intro i hi ne
 rw[coeff_add] at ne
 by_cases hn:p.coeff i=0
 ·exact b i hi (by simpa [hn] using ne)
 exact a i hi hn
theorem uiL (p:F[X]) (j i:ℕ) (nz:(p^(2^j)).coeff i≠0) :
  ∃ r:ℕ,i=r*2^j∧p.coeff r≠0:=by
 by_contra hn
 apply nz
 have eq:p=∑ n∈p.support,monomial n (p.coeff n):=p.sum_monomial_eq.symm
 rw[eq,sum_pow_char_pow,finsetSum_coeff]
 apply Finset.sum_eq_zero
 intro n mem
 have ne:n*2^j≠i:=fun u => hn ⟨n,u.symm,mem_support_iff.mp mem⟩
 rw[monomial_pow,coeff_monomial,Finsupp.single_eq_of_ne (Ne.symm ne)]
theorem Sparse.twist {p:F[X]} (a:Sparse p) (j:ℕ):Sparse (p^(2^j)):=by
 intro i hi ne
 obtain ⟨r,rfl,hr⟩:=uiL _ _ _ ne
 obtain ⟨s,hs⟩:=a r (Nat.pos_of_mul_pos_right hi) hr
 exact ⟨s+j,by rw[hs,pow_add]⟩
omit [CharP F 2] in
theorem sparse_sum (P:ι → F[X]) (v:ι → F) (sp:∀ i,Sparse (P i)) :
  Sparse (∑ i,C (v i)*P i):=by
 intro k hk ne
 rw[finsetSum_coeff] at ne
 obtain ⟨i,_,nz⟩:=Finset.exists_ne_zero_of_sum_ne_zero ne
 rw[coeff_C_mul] at nz
 exact sp i k hk (right_ne_zero_of_mul nz)
omit [CharP F 2] in
theorem sparse_cut (S:Source F) (P:ι → F[X]) (k m:ℕ)
  (sp:∀ i,Sparse (P i))
  (top:∀ i,(P i).natDegree≤2^(k+m))
  (univ:∀ i,Universal S 1 (P i))
  (ind:∀ v:ι → F,v≠0 → (∑ i,C (v i)*P i)≠0)
  (dim:m<Fintype.card ι):Cut S (2^k):=by
 let T : (ι → F) →ₗ[F] (Fin m → F) :=
  {toFun:=fun w j => ∑ i,w i*(P i).coeff (2^(k+j.val+1))
   map_add':=by intro w v;ext u;simp only[Pi.add_apply,add_mul,Finset.sum_add_distrib]
   map_smul':=by intro a w;ext u;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,
    mul_assoc,Finset.mul_sum] }
 have ne:∃ w:ι → F,w≠0∧T w=0:=by
  by_contra h
  push Not at h
  have inj:Function.Injective T:=by
   rw[← LinearMap.ker_eq_bot,Submodule.eq_bot_iff]
   intro w hw
   by_contra hn
   exact h w hn hw
  have hi:=LinearMap.finrank_le_finrank_of_injective inj
  rw[Module.finrank_pi,Module.finrank_pi,Fintype.card_fin] at hi
  omega
 obtain ⟨w,hn,h⟩:=ne
 let p := ∑ i,C (w i)*P i
 have pn:p≠0:=ind _ hn
 have lo:p.natDegree≤2^k:=by
  have high:p.natDegree≤2^(k+m) :=
   natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (top i)
  by_contra! lt
  have nc:p.coeff p.natDegree≠0:=leadingCoeff_ne_zero.mpr pn
  obtain ⟨j,hj⟩:=sparse_sum P w sp p.natDegree (lt_of_le_of_lt (Nat.zero_le _) lt) nc
  rw[hj] at lt high nc
  have j1:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp lt
  have j2:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp high
  apply nc
  rw[show j=k+(j-k-1)+1 by omega]
  unfold p
  simp only[finsetSum_coeff,coeff_C_mul]
  exact congrFun h ⟨j-k-1,by omega⟩
 refine ⟨1,by decide,p,pn,by omega,?_⟩
 intro R _ _ σ x y nil hJ hU he
 unfold p
 rw[map_sum]
 exact Finset.sum_eq_zero fun i _ => by rw[map_mul,univ i R σ x y nil hJ hU he,mul_zero]
end
section
variable {S:Source F} {P D:ℕ} {h l p:F[X]} [CharP F 2]
omit [CharP F 2] in
theorem normalize (f:Frame S P D h l p) (e0:S.e.natDegree=0) :
  ∃ q:F[X],q.natDegree≤ p.natDegree ∧
   (h+q).natDegree=S.J.natDegree∧(l+q^P).natDegree=S.U.natDegree ∧
   Universal S 1 (h+q)∧Universal S 1 (l+q^P):=by
 obtain ⟨z,hz⟩:=natDegree_eq_zero.mp e0
 have zn:z≠0:=by intro hc;apply f.en;rw[←hz,hc,map_zero]
 let q:=C z⁻¹*p
 have id:C z*q=p:=by
  unfold q
  rw[←mul_assoc,←map_mul,mul_inv_cancel₀ zn,map_one,one_mul]
 have aa:C z*(h+q)=S.J:=by rw[mul_add,id,hz,mul_comm,f.ej]
 have bb:C (z^P)*(l+q^P)=S.U:=by
  rw[map_pow,mul_add,←mul_pow,id,hz,mul_comm,f.eu,f.len]
 have zero {t:F} {a b:F[X]} (tn:t≠0) (eq:C t*a=b)
   (univ:Universal S 1 b):Universal S 1 a:=by
  intro R _ _ σ x y nil hJ hU he
  have z:=univ R σ x y nil hJ hU he
  rw[←eq,map_mul] at z
  apply ((isUnit_iff_ne_zero.mpr tn).map ((eval₂RingHom σ (x+y)).comp C)).mul_right_inj.mp
  rw[mul_zero]
  exact z
 refine ⟨q,natDegree_C_mul_le _ _,by rw[←aa,natDegree_C_mul zn],
  by rw[←bb,natDegree_C_mul (pow_ne_zero _ zn)],zero zn aa ?_,zero (pow_ne_zero _ zn) bb ?_⟩
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hJ
 ·intro R _ _ σ x y nil hJ hU he
  rw[pow_one] at nil
  rw[nil,add_zero]
  exact hU
def orbit (a b:ℕ) (u v:F[X]):Fin (a+1) ⊕ Fin (b+1) → F[X]
 | .inl i => u^(2^i.val)
 | .inr j => v^(2^j.val)
def labels (a b:ℕ) (lo hi:List BF64):Fin (a+1) ⊕ Fin (b+1) → List BF64
 | .inl i => shift i.val lo
 | .inr j => shift j.val hi
theorem u1d (η:BF64 →+* F) (lo hi:List BF64)
  (a b k m s j:ℕ) (f:Frame S (2^j) D (linear η hi) (linear η lo) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤2)
  (small:2^b*p.natDegree<2^s)
  (top1:2^a*S.U.natDegree≤2^(k+m)) (top2:2^b*S.J.natDegree≤2^(k+m))
  (dim:m<(a+1)+(b+1))
  (w:Fin (a+1) ⊕ Fin (b+1) → List BF64)
  (len:∀ i,s+(w i).length≤j)
  (inv:∀ i t,dot s (w i) (labels a b lo hi t)=if i=t then 1 else 0) :
  Cut S (2^k):=by
 obtain ⟨q,dq,dv,du,zv,zu⟩:=normalize f e0
 let u:=linear η lo+q^(2^j)
 let v:=linear η hi+q
 apply sparse_cut S (orbit a b u v) k m
 ·rintro (i|i)
  ·exact ((ueW η lo).add ((u1C (dq.trans dp)).twist j)).twist _
  ·exact ((ueW η hi).add (u1C (dq.trans dp))).twist _
 ·rintro (i|i)
  ·change (u^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show u.natDegree=S.U.natDegree from du]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ a by omega))).trans top1
  ·change (v^(2^i.val)).natDegree≤_
   rw[natDegree_pow,show v.natDegree=S.J.natDegree from dv]
   exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show i.val≤ b by omega))).trans top2
 ·rintro (i|i) R _ _ σ x y nil hJ hU he
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) u=0 from zu R σ x y nil hJ hU he,
    zero_pow (by positivity)]
  ·rw[orbit,map_pow,show eval₂RingHom σ (x+y) v=0 from zv R σ x y nil hJ hU he,
    zero_pow (by positivity)]
 ·apply recover η s w _ _ inv
  rintro i (t|t) n low high
  ·have nj:n< j:=high.trans_le (len i)
   rw[orbit,labels,←ujc]
   unfold u
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   by_contra ne
   rw[←pow_mul,Nat.mul_comm,pow_mul] at ne
   obtain ⟨r,hr,_⟩:=uiL _ _ _ ne
   have rp:r≠0:=by intro rz;rw[rz,zero_mul] at hr;exact (by positivity:0<(2:ℕ)^n).ne' hr
   have ll:=Nat.le_mul_of_pos_left (2^j) (Nat.pos_of_ne_zero rp)
   have:=Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) nj
   omega
  ·rw[orbit,labels,←ujc]
   unfold v
   rw[add_pow_char_pow _ _ 2,coeff_add,add_eq_left]
   apply coeff_eq_zero_of_natDegree_lt
   rw[natDegree_pow]
   exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide:0<(2:ℕ))
    (show t.val≤ b by omega)) dq) (small.trans_le (Nat.pow_le_pow_right (by decide) low))
 ·simpa only [Fintype.card_sum,Fintype.card_fin] using dim
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
end
section
namespace ProximityPrize.SubmissionBinaryLower.uAnt
open Polynomial ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary ubl ucP
open scoped BigOperators
set_option maxHeartbeats 250000
set_option maxRecDepth 5000
local notation "K" => BinaryIRSProfile.Field
local notation (priority := high) "X" => Polynomial.X
attribute [local irreducible] Ndom
private def word (i:ℕ):BF64:=BF64.ofBitVec (BitVec.ofNat 64 (2^i))
private theorem word_mod (i:ℕ) (small:i<64) :
  BF64.toQuot (word i)=AdjoinRoot.mk BF64.basePoly (X^i):=by
 have unit:=BinaryField.toPoly_one_shiftLeft (w:=64) i small
 rw[Nat.shiftLeft_eq,one_mul] at unit
 unfold BF64.toQuot BF64.toPolyBF64 word
 rw[BF64.toBitVec_ofBitVec]
 exact congrArg (AdjoinRoot.mk BF64.basePoly) unit
private theorem word_power (i:ℕ) (small:i<64):word 1 ^ i=word i:=by
 apply BF64.toQuot_injective
 rw[BF64.toQuot_npow,word_mod _ small,word_mod 1 (by decide),pow_one,map_pow]
private theorem uBUw (k:ℕ) (h:0<k) (lo:k≤21) :
  word 1 ^ (2^k)≠word 1:=by
 intro eq
 let ι:=AdjoinRoot.mk BF64.basePoly
 have gen:ι X ^ (2^k)=ι X:=by
  have b:=congrArg BF64.toQuot eq
  rw[BF64.toQuot_npow,word_mod 1 (by decide),pow_one] at b
  exact b
 have fixed (p:(ZMod 2)[X]):ι p ^ (2^k)=ι p:=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
   rw[map_add,add_pow_char_pow _ _ 2 k,hp,hq]
  | monomial n c =>
   have zeroOrOne:c=0∨c=1:=by
    have bound:=c.val_lt
    have hv:c.val=0∨c.val=1:=by omega
    have e:=ZMod.natCast_zmod_val c
    rcases hv with hc|hc
    ·left; simpa [hc] using e.symm
    ·right; simpa [hc] using e.symm
   rw[← C_mul_X_pow_eq_monomial,map_mul,map_pow,mul_pow,pow_right_comm (ι X),gen]
   rcases zeroOrOne with rfl|rfl<;>simp
 have allElements (a:BF64):a ^ (2^k)=a:=by
  apply BF64.toQuot_injective
  rw[BF64.toQuot_npow]
  exact fixed (BF64.toPolyBF64 a)
 let p:BF64[X]:=X^(2^k)-X
 have two:1<2^k:=one_lt_pow₀ (by decide) h.ne'
 have pn:p≠0:=X_pow_sub_X_ne_zero two
 have inside:(Finset.univ:Finset BF64) ⊆ p.roots.toFinset:=by
  intro a _
  apply Multiset.mem_toFinset.mpr
  rw[mem_roots pn]
  simp[IsRoot,p,allElements]
 have cnt:=(Finset.card_le_card inside).trans
  (p.roots.toFinset_card_le.trans (card_roots' p))
 rw[Finset.card_univ,BF64.card_bf64] at cnt
 have dp:p.natDegree=2^k:=natDegree_X_pow_sub_X two
 rw[dp] at cnt
 exact (Nat.not_lt_of_ge cnt) (Nat.pow_lt_pow_right (by decide) (by omega))
private noncomputable def alpha:K:=algebraMap BF64 K (word 1)
private theorem alpha_root (i:ℕ) (small:i≤20):Ndom.eval (alpha ^ i)=0:=by
 have h:2^i<2^21:=Nat.pow_lt_pow_right (by decide) (by omega)
 have ha:alpha ^ i=BinaryIRSProfile.domain ⟨2^i,h⟩:=by
  unfold alpha
  rw[← map_pow,word_power i (by omega)]
  rfl
 rw[ha]
 exact ujw _
private theorem alpha_top (i:ℕ) (h:i<21):alpha^(2^21)≠alpha^(2^i):=by
 intro eq
 have cancel (j:ℕ) (u v:K) (e:u^(2^j)=v^(2^j)):u=v:=by
  induction j with
  | zero => simpa using e
  | succ j ih =>
   rw[pow_succ,pow_mul,pow_mul] at e
   exact ih (frobenius_inj K 2 e)
 have r:(alpha ^ (2^(21-i))) ^ (2^i)=alpha ^ (2^i):=by
  rw[← pow_mul,← pow_add,Nat.sub_add_cancel h.le,eq]
 have u:=cancel i _ _ r
 unfold alpha at u
 rw[← map_pow] at u
 exact uBUw (21-i) (by omega) (by omega) ((algebraMap BF64 K).injective u)
private theorem uCS9 (p:K[X]) (z:K) (n i:ℕ)
  (lin:IsLinearized p) (degree:p.natDegree=2^n) (root:p.eval (z^i)=0) :
  ∑ j∈Finset.range (n+1),p.coeff (2^j)*(z ^ (2^j)) ^ i=0:=by
 classical
 have pm:StrictMono (fun j:ℕ => (2:ℕ)^j) :=
  fun _ _ hh => Nat.pow_lt_pow_right (by decide) hh
 have incl:p.support ⊆ (Finset.range (n+1)).image (fun j:ℕ => (2:ℕ)^j):=by
  intro u hn
  have nz:=mem_support_iff.mp hn
  obtain ⟨j,rfl⟩:=lin u nz
  have jle:=le_natDegree_of_ne_zero nz
  rw[degree] at jle
  have hj:j<n+1:=Nat.lt_succ_of_le (pm.le_iff_le.mp jle)
  exact Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
 rw[eval_eq_sum] at root
 unfold Polynomial.sum at root
 rw[Finset.sum_subset incl,Finset.sum_image pm.injective.injOn] at root
 ·simpa only [pow_right_comm z i] using root
 ·intro n _ no
  simp only[notMem_support_iff.mp no,zero_mul]
private theorem uCTt (f:K[X]) (z:K) (lin:IsLinearized f)
  (deg:f.natDegree=2^21) (hroot:∀ i:ℕ,i≤20 → f.eval (z^i)=0) (p:K[X]) (hp:p.natDegree≤20) :
  ∑ j∈Finset.range (21+1),f.coeff (2^j)*p.eval (z^(2^j))=0:=by
 simp only[eval_eq_sum_range,Finset.mul_sum]
 rw[Finset.sum_comm]
 apply Finset.sum_eq_zero
 intro i hi
 have small:i≤20:=by have:=Finset.mem_range.mp hi; omega
 have e:=congrArg (fun z => p.coeff i*z) (uCS9 f z 21 i lin deg (hroot i small))
 simp only[Finset.mul_sum,mul_zero] at e
 rw[← e]
 apply Finset.sum_congr rfl
 intro j _
 ring
private theorem spectrum (f:K[X]) (z:K) (lin:IsLinearized f)
  (deg:f.natDegree=2^21) (hroot:∀ i:ℕ,i≤20 → f.eval (z^i)=0)
  (htop:∀ i:ℕ,i<21 → z^(2^21)≠z^(2^i)) (j:ℕ) (hj:j≤21):f.coeff (2^j)≠0:=by
 classical
 have top:f.coeff (2^21)≠0:=by
  have n:f≠0:=by
   intro hn
   have:=deg
   rw[hn,natDegree_zero] at this
   omega
  rw[show (2:ℕ)^21=f.natDegree from deg.symm]
  exact leadingCoeff_ne_zero.mpr n
 by_cases eq:j=21
 ·exact eq ▸ top
 have mem:j∈Finset.range 21:=Finset.mem_range.mpr (by omega)
 intro missing
 let s:=(Finset.range 21).erase j
 let q (k:ℕ):K[X]:=X-C (z^(2^k))
 let p := ∏ k∈s,q k
 have hp:p.natDegree≤20:=by
  refine (natDegree_prod_le s q).trans ?_
  simp only[q,natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,s,
   Finset.card_erase_of_mem mem,Finset.card_range]
  decide
 have wt:=uCTt f z lin deg hroot p hp
 rw[Finset.sum_eq_single_of_mem 21 (by decide)] at wt
 ·apply (mul_ne_zero top _) wt
  unfold p
  rw[eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk
  have kh:=Finset.mem_range.mp (Finset.mem_erase.mp hk).2
  simpa [q] using sub_ne_zero.mpr (htop k kh)
 ·intro k hk kt
  by_cases ej:k=j
  ·rw[ej,missing,zero_mul]
  have m:k∈s:=Finset.mem_erase.mpr ⟨ej,Finset.mem_range.mpr (by
   have:=Finset.mem_range.mp hk
   omega)⟩
  have val:p.eval (z^(2^k))=0:=by
   unfold p
   rw[eval_prod]
   exact Finset.prod_eq_zero m (by simp[q])
  rw[val,mul_zero]
def allCoeffs (f:K[X]):Prop := ∀ j:ℕ,j≤21 → f.coeff (2^j)≠0
private theorem fullSpectrum (f:K[X]) (lin:IsLinearized f) (d:f.natDegree=2^21)
  (r:∀ i:ℕ,i≤20 → f.eval (alpha^i)=0):allCoeffs f :=
 spectrum f alpha lin d r alpha_top
theorem uCTp:allCoeffs Ndom :=
 fullSpectrum Ndom (Eq.mp (congrArg IsLinearized upX)
  (uzT 21 le_rfl).1) udu alpha_root
end ProximityPrize.SubmissionBinaryLower.uAnt
end
end UnitGroupOfLocatorSpectrum6422

section UnitGroupOfTerminalJetRank9144
section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5200
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial
open scoped BigOperators
noncomputable section
variable {F R ι:Type} [Field F] [CommRing R] [Fintype ι]
open ucw
section
variable {P:ℕ} {E p q f g:F[X]}
structure Pattern (P:ℕ) (E p f:F[X]):Prop where
 sparse:Sparse f
 at_off: ∀ i,¬ P∣i→p.coeff (E.natDegree+i)=E.leadingCoeff*f.coeff i
theorem Pattern.add (a:Pattern P E p f) (b:Pattern P E q g):
  Pattern P E (p+q) (f+g):=by
 refine ⟨a.sparse.add b.sparse,?_⟩
 intro i hi
 rw[coeff_add,coeff_add,a.at_off i hi,b.at_off i hi,mul_add]
theorem Pattern.scale (a:Pattern P E p f) (z:F):
  Pattern P E (C z*p) (C z*f):=by
 constructor
 ·intro i hi hn
  rw[coeff_C_mul] at hn
  exact a.sparse i hi (right_ne_zero_of_mul hn)
 intro i hi
 rw[coeff_C_mul,coeff_C_mul,a.at_off i hi,mul_left_comm]
theorem Pattern.degree (a:Pattern P E p f) (i:ℕ) (di:p.natDegree=E.natDegree+i)
  (ip:0 < i) (np: ¬ P∣i): ∃ t,i=2^t:=by
 have pn:p≠0:=by intro z;rw[z,natDegree_zero] at di;omega
 have hc:p.coeff p.natDegree≠0:=leadingCoeff_ne_zero.mpr pn
 rw[di,a.at_off i np] at hc
 exact a.sparse i ip (right_ne_zero_of_mul hc)
theorem Pattern.skip (a:Pattern P E p f) (u v:ℕ)
  (cap:p.natDegree<E.natDegree+v)
  (gap: ∀ i:ℕ,u < i→i<v → ¬P∣i∧¬∃ j,i=2^j):
  p.natDegree≤E.natDegree+u:=by
 by_contra! h
 obtain ⟨np,nj⟩:=gap (p.natDegree-E.natDegree) (by omega) (by omega)
 exact nj (a.degree _ (by omega) (by omega) np)
theorem Pattern.cancel (a:Pattern P E p f) (b:Pattern P E q g)
  (u v:ℕ) (cap:p.natDegree≤E.natDegree+v) (dq:q.natDegree=E.natDegree+v)
  (pos:0< v) (gap: ∀ i:ℕ,u < i→i<v → ¬P∣i∧¬∃ j,i=2^j):
  ∃ z,(p+C z*q).natDegree≤E.natDegree+u:=by
 let z:= -p.coeff (E.natDegree+v)/q.leadingCoeff
 refine ⟨z,(a.add (b.scale z)).skip u v ?_ gap⟩
 have le:(p+C z*q).natDegree≤E.natDegree+v:=
  (natDegree_add_le _ _).trans (max_le cap ((natDegree_C_mul_le _ _).trans dq.le))
 by_contra! h
 have eq:(p+C z*q).natDegree=E.natDegree+v:=by omega
 have n:p+C z*q≠0:=by intro hn;rw[hn,natDegree_zero] at eq;omega
 have nz:(p+C z*q).coeff (p+C z*q).natDegree≠0:=leadingCoeff_ne_zero.mpr n
 apply nz
 have qn:q≠0:=by intro z;rw[z,natDegree_zero] at dq;omega
 rw[eq,coeff_add,coeff_C_mul,show q.coeff (E.natDegree+v)=q.leadingCoeff by rw[←dq];rfl,
  div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr qn),add_neg_cancel]
variable [CharP F 2]
theorem pure_coeff (E:F[X]) (j i:ℕ) (ni: ¬ 2^j∣i):(E^(2^j)).coeff i=0:=by
 by_contra ne
 obtain ⟨r,h,_⟩:=uiL _ _ _ ne
 exact ni ⟨r,by rwa [Nat.mul_comm]⟩
theorem uAjl (e f:F[X]) (j:ℕ) (sf:Sparse f):
  Pattern (2^j) (e^(2^j)) (e^(2^j)*f) f:=by
 let E:=e^(2^j)
 have pd:2^j∣E.natDegree:=by rw[show E.natDegree=2^j*e.natDegree from natDegree_pow _ _];exact dvd_mul_right _ _
 refine ⟨sf,?_⟩
 intro i ni
 change (E*f).coeff (E.natDegree+i)=E.leadingCoeff*f.coeff i
 rw[coeff_mul,Finset.sum_eq_single (E.natDegree,i)]
 ·rfl
 ·rintro ⟨u,v⟩ mem ne
  have eq:u+v=E.natDegree+i:=Finset.mem_antidiagonal.mp mem
  change E.coeff u*f.coeff v=0
  by_cases c:E.coeff u=0
  ·rw[c,zero_mul]
  by_cases d:f.coeff v=0
  ·rw[d,mul_zero]
  have vu:u<E.natDegree:=by
   have:=le_natDegree_of_ne_zero c
   by_contra! h
   apply ne
   exact Prod.ext (by dsimp;omega) (by dsimp;omega)
  obtain ⟨r,hr,_⟩:=uiL _ _ _ c
  have ud:2^j∣u:=⟨r,by rwa [Nat.mul_comm]⟩
  have dv:2^j∣E.natDegree-u:=Nat.dvd_sub pd ud
  have ll:=Nat.le_of_dvd (show 0< E.natDegree-u by omega) dv
  obtain ⟨k,hk⟩:=sf v (by omega) d
  have le:j≤k:=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp (by omega)
  have vd:2^j∣v:=by rw[hk];exact pow_dvd_pow _ le
  have m:=dvd_add ud vd
  rw[eq] at m
  exact False.elim (ni ((Nat.dvd_add_right pd).mp m))
 ·intro notMem
  exact False.elim (notMem (Finset.mem_antidiagonal.mpr rfl))
end
section
variable {S:Source F} {P D r:ℕ} {h l p:F[X]} [CharP F 2]
def denom (S:Source F) (r:ℕ):=(S.e^S.ℓ)^r
def jet (S:Source F) (r i:ℕ):=(S.e^S.ℓ)^(r-i)*S.U^i
omit [CharP F 2] in
theorem denom_deg (S:Source F) (r:ℕ):
  (denom S r).natDegree=r*(S.ℓ*S.e.natDegree):=by
 rw[denom,natDegree_pow,natDegree_pow]
omit [CharP F 2] in
theorem denom_ne (S:Source F) (r:ℕ) (en:S.e≠0):denom S r≠0:=
 pow_ne_zero _ (pow_ne_zero _ en)
omit [CharP F 2] in
theorem Frame.jet_deg (f:Frame S P D h l p) {T i r:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T) (le:i≤ r):
  (jet S r i).natDegree=(denom S r).natDegree+i*T:=by
 rw[jet,natDegree_mul (pow_ne_zero _ (pow_ne_zero _ f.en)) (pow_ne_zero _ f.un),natDegree_pow,
  natDegree_pow,natDegree_pow,dt,denom_deg,f.len,Nat.mul_add,← Nat.add_assoc,← Nat.add_mul,
  Nat.sub_add_cancel le]
omit [CharP F 2] in
theorem Frame.jet_pack (f:Frame S P D h l p) {i r:ℕ} (le:i≤ r):
  Packed S 0 (r*S.ℓ) 0 (jet S r i):=by
 obtain ⟨_,_,u,e⟩:=f.pack le_rfl
 have t:=(e.pow (r-i)).mul (u.pow i)
 rw[Nat.mul_zero,Nat.mul_zero,zero_add,←Nat.add_mul,Nat.sub_add_cancel le] at t
 exact t
omit [CharP F 2] in
theorem Frame.denom_pack (f:Frame S P D h l p) (r:ℕ):
  Packed S 0 (r*S.ℓ) 0 (denom S r):=by
 obtain ⟨_,_,_,e⟩:=f.pack le_rfl
 simpa [denom] using e.pow r
theorem Frame.pattern (f:Frame S P D h l p) {q:F[X]} (sq:Sparse q) (r:ℕ):
  Pattern P (denom S r) (denom S r*q) q:=by
 obtain ⟨j,hj⟩:=f.pow
 unfold denom
 rw[f.len,hj,←pow_mul,Nat.mul_comm,pow_mul]
 exact uAjl _ _ _ sq
theorem Frame.jet_pattern (f:Frame S P D h l p) (sl:Sparse l) (i r:ℕ) (le:2^i≤ r):
  Pattern P (denom S r) (jet S r (2^i)) (l^(2^i)):=by
 let V:=(S.e^(r-2^i))*p^(2^i)
 have eq:jet S r (2^i)=denom S r*l^(2^i)+V^S.ℓ:=by
  unfold jet denom V
  rw[f.eu,add_pow_char_pow _ _ 2,mul_pow,mul_add,mul_pow]
  congr 1
  ·rw[mul_left_comm _ (l^(2^i)),←pow_add,Nat.sub_add_cancel le,mul_comm]
  ·rw[←pow_mul S.e,←pow_mul p,←pow_mul S.e,←pow_mul p,Nat.mul_comm S.ℓ,
    Nat.mul_comm S.ℓ]
 rw[eq]
 have zero:Pattern P (denom S r) (V^S.ℓ) 0:=by
  refine ⟨fun i _ ne=> False.elim (ne (coeff_zero _)),?_⟩
  intro k nk
  rw[coeff_zero,mul_zero]
  obtain ⟨j,hj⟩:=f.pow
  rw[f.len,hj]
  apply pure_coeff
  rw[denom_deg,f.len,←hj]
  have div:P∣r*(P*S.e.natDegree):=dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  exact fun z=> nk ((Nat.dvd_add_right div).mp z)
 simpa only [add_zero] using (f.pattern (sl.twist i) r).add zero
def Offset (S:Source F) (P r:ℕ) (h:F[X]) (η:BF64 →+* F)
  (w:List BF64) (v:ℕ):Prop:=
 ∃ q g:F[X],Packed S 0 (r*S.ℓ) 0 q ∧
  Pattern P (denom S r) (denom S r*h+q) g∧readVec η 6 w g=1 ∧
  (denom S r*h+q).natDegree≤(denom S r).natDegree+v
variable {η:BF64 →+* F} {w:List BF64}
theorem Frame.start (f:Frame S P D h l p) (sh:Sparse h)
  (hd:h.natDegree≤D) (id:readVec η 6 w h=1) (r:ℕ):Offset S P r h η w D:=by
 have z:Packed S 0 (r*S.ℓ) 0 (0:F[X]):=by simpa using (f.denom_pack r).scale 0
 refine ⟨0,h,z,by simpa using f.pattern sh r,id,?_⟩
 rw[add_zero]
 exact natDegree_mul_le.trans (Nat.add_le_add_left hd _)
theorem Frame.reduce (f:Frame S P D h l p) (sl:Sparse l) {T v:ℕ}
  (dt:S.U.natDegree=P*S.e.natDegree+T) (i:ℕ) (le:2^i≤ r)
  (drop:readVec η 6 w (l^(2^i))=0)
  (u:ℕ) (off:Offset S P r h η w v) (eq:v=2^i*T) (pos:0< v)
  (gap: ∀ m:ℕ,u < m→m<v → ¬P∣m∧¬∃ j,m=2^j):
  Offset S P r h η w u:=by
 obtain ⟨q,g,z,pt,rd,d⟩:=off
 obtain ⟨a,da⟩:=pt.cancel (f.jet_pattern sl i r le) u v d (by rw[eq,f.jet_deg dt le]) pos gap
 let Q:=jet S r (2^i)
 refine ⟨q+C a*Q,g+C a*(l^(2^i)),z.add ((f.jet_pack le).scale a),?_,?_,?_⟩
 ·rw[←add_assoc]
  exact pt.add ((f.jet_pattern sl i r le).scale a)
 ·rw[read_add,rd,read_scale,drop,mul_zero,add_zero]
 rw[←add_assoc]
 exact da
end
section
variable {S:Source F} {P D r:ℕ} {h l p:F[X]} {η:BF64 →+* F} {w:List BF64}
theorem Frame.finish (f:Frame S P D h l p) {d c v:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (len:2^(6+w.length)≤ P) (off:Offset S P r h η w v):
  ∃ T:ℕ,64≤ T∧T≤ v∧Offset S P r h η w T∧Axis S 1 (r*P) c (d+r*(P*d)) T:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=off
 let E:=denom S r
 let H:=E*h+q
 have en:E≠0:=denom_ne S r f.en
 have de:E.natDegree=r*(P*d):=by unfold E;rw[denom_deg,f.len,ed]
 have low:E.natDegree+64≤ H.natDegree:=by
  by_contra! sm
  have eq:readVec η 6 w g=readVec η 6 w 0:=by
   apply read_agree
   intro i lo hi
   have m:(2:ℕ)^i<P:=(Nat.pow_lt_pow_right (by decide:1<(2:ℕ)) hi).trans_le len
   have np: ¬P∣2^i:=fun u=> (not_le_of_gt m) (Nat.le_of_dvd (by positivity) u)
   have ll:64≤(2:ℕ)^i:=Nat.pow_le_pow_right (by decide:0<(2:ℕ)) lo
   have top:H.coeff (E.natDegree+2^i)=0:=coeff_eq_zero_of_natDegree_lt (by omega)
   have c0:E.leadingCoeff*g.coeff (2^i)=0:=(pt.at_off _ np).symm.trans top
   rw[coeff_zero]
   exact (mul_eq_zero.mp c0).resolve_left (leadingCoeff_ne_zero.mpr en)
  rw[rd,read_zero] at eq
  exact one_ne_zero eq
 let T:=H.natDegree-E.natDegree
 have hd:H.natDegree=E.natDegree+T:=by unfold T;omega
 have tlo:64≤ T:=by omega
 have thi:T≤ v:=by change H.natDegree≤ E.natDegree+v at dg;omega
 have hn:H≠0:=by intro z;rw[z,natDegree_zero] at low;omega
 obtain ⟨a,b,_,_⟩:=f.pack (c:=c) (by rwa [ed])
 have base:Packed S 1 (r*P) c (S.e*E):=by
  simpa only [add_zero,zero_add,f.len] using b.mul (f.denom_pack r)
 have both:Packed S 1 (r*P) c (S.J*E+S.e*q):=by
  simpa only [add_zero,zero_add,f.len] using (a.mul (f.denom_pack r)).add (b.mul z)
 have top:(S.J*E+S.e*q).natDegree=d+r*(P*d)+T:=by
  have id:S.J*E+S.e*q=S.e*H+p*E:=by unfold H;rw[f.ej];ring
  have dl:(S.e*H).natDegree=d+r*(P*d)+T:=by
   rw[natDegree_mul f.en hn,hd,ed,de,add_assoc]
  have lt:(p*E).natDegree<(S.e*H).natDegree:=
   natDegree_mul_le.trans_lt (by rw[dl,de];omega)
  rw[id,natDegree_add_eq_left_of_natDegree_lt lt,dl]
 have nz:S.J*E+S.e*q≠0:=by intro ht;rw[ht,natDegree_zero] at top;omega
 exact ⟨T,tlo,thi,⟨q,g,z,pt,rd,hd.le⟩,⟨_,mul_ne_zero f.en en,by rw[natDegree_mul f.en en,ed,de],base⟩,⟨_,nz,top,both⟩⟩
theorem Offset.skip {u v:ℕ} (a:Offset S P r h η w u) (k:ℕ) (lt:u<v)
  (gap: ∀ i:ℕ,k < i→i<v → ¬P∣i∧¬∃ j,i=2^j):
  Offset S P r h η w k:=by
 obtain ⟨q,g,z,pt,rd,dg⟩:=a
 exact ⟨q,g,z,pt,rd,pt.skip k v (by omega) gap⟩
theorem power_gap (j n:ℕ) (lo:2^j< n) (hi:n<2^(j+1)): ¬∃ k,n=2^k:=by
 rintro ⟨k,rfl⟩
 have hj:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp lo
 have hk:=(Nat.pow_lt_pow_iff_right (by decide:1<(2:ℕ))).mp hi
 omega
end
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
section
def row0:List BF64:=[1]
def row1:List BF64:=[1,1]
def row2:List BF64:=[elt 6,elt 7,1]
def row3:List BF64:=[elt 1904,elt 1548,elt 381,1]
def row4:List BF64:=[elt 30419859456,elt 27809084160,elt 6135330512,elt 18316753,1]
def row5:List BF64:=[elt 1533272304770073351,elt 103305291311649679,elt 7687011337457426497,elt 9192572503742112210,elt 78557346251526426,1]
def row6:List BF64:=[elt 8082901515824908461,elt 8411361461811078654,elt 4147841926976322668,elt 16905172120623725193,elt 12735358925425854934,elt 7431262616447541857,1]
def row7:List BF64:=[elt 4494045605308662029,elt 11520393538212395580,elt 7908486897267085457,elt 2695522778342234391,elt 3421031671028312427,elt 7409353084257561769,elt 11582385761670690676,1]
def row8:List BF64:=[elt 11413142841845810823,elt 214351762891557437,elt 17873194558131495888,elt 11158350403482137945,elt 14162885527222807266,elt 3267973499480805527,elt 16203697497785486886,elt 17817230379496386145,1]
def row9:List BF64:=[elt 10598090699975332290,elt 18105347969565202227,elt 17509450374764392125,elt 12578146936490840567,elt 10557364173708827712,elt 12715224032380860866,elt 10797328473612551284,elt 18141671682616421138,elt 8702438362868904798,1]
def row10:List BF64:=[elt 14400603660733779718,elt 15362146307057933256,elt 15960362633929844119,elt 16040228642061596701,elt 15071195108749372719,elt 12677146134169291425,elt 1919572140671328393,elt 8508850989760165611,elt 315557079813518740,elt 509610092054269245,1]
def row11:List BF64:=[elt 6369053641622060632,elt 12076952632995482150,elt 10024098003928391112,elt 9198098855339669744,elt 17881693255521803399,elt 13752391425422827994,elt 1856388926644683209,elt 9893039230869353376,elt 5343337307371983018,elt 13752591161681557222,elt 3010341583130146879,1]
def row12:List BF64:=[elt 13958970840958324506,elt 14452343411207679282,elt 1959204006823611103,elt 10494381554299002972,elt 12806483002541497230,elt 1879742994708261775,elt 12957556927362029739,elt 7000665234330452377,elt 17189441355550034267,elt 11737275356417023374,elt 1773068058204240883,elt 12543973014194065087,1]
def row13:List BF64:=[elt 2029616277824431285,elt 15689643881225539146,elt 5693517096329992207,elt 7443701055863270305,elt 2792350792995479463,elt 17212515186669583766,elt 18100193324887785935,elt 9150440186579064160,elt 16718203955466287220,elt 5322065399352068668,elt 18165438092400619020,elt 514332157307040168,elt 18080212903196492322,1]
def row14:List BF64:=[elt 14733230185044346327,elt 9655801833055180817,elt 10793861410544600966,elt 563004673113409588,elt 3541184719603316663,elt 6958121944987110674,elt 11115506028018300973,elt 12103947439220740029,elt 17437339266421696411,elt 3868916483673396240,elt 8651298458226624720,elt 5085166910206715989,elt 3963993546129209055,elt 8768890974736005777,1]
def row15:List BF64:=[elt 3981269906402950602,elt 6410053944490618341,elt 3756163618189535549,elt 8238331442153114707,elt 6426672194077314177,elt 15859843038896686420,elt 8575714203647768437,elt 8812780527708696277,elt 11040849165795259729,elt 9558539547652589955,elt 3309819776168868271,elt 9697636618487748998,elt 5473749555007124937,elt 14659743886123414967,elt 10936374010307246512,1]
def row16:List BF64:=[elt 16749715753108944004,elt 7125617587801640351,elt 10470140405725275376,elt 2429411310876277489,elt 13669941536187947646,elt 17381671625218640244,elt 3428628984698970299,elt 3687534137466113599,elt 10669170766275314514,elt 2272687231056014473,elt 2704617401529973092,elt 4579221471341015441,elt 5743121476547604,elt 3702636453839885914,elt 13275620472104040542,elt 8109391362595514283,1]
def row17:List BF64:=[elt 15656144350545587789,elt 13941439539260576331,elt 5002638415470945780,elt 1294058187733085994,elt 16726191700189487371,elt 1986420089198067905,elt 12414231945004860043,elt 14315113135104106232,elt 10297777631026187899,elt 3253808007357470316,elt 15303560412598935730,elt 2461910510120803523,elt 9140042731886671008,elt 6479340233378305162,elt 7132315237002585199,elt 8801369605752617435,elt 13811537341064712856,1]
def row18:List BF64:=[elt 5963063623333559788,elt 16419245744866615015,elt 2313013035241500951,elt 13277580284254558291,elt 18434572360764374093,elt 4851981926986019926,elt 6119772294421630772,elt 3578271973692083124,elt 11614196720392925942,elt 8070376711067890422,elt 10529706033013838029,elt 6806336315821699219,elt 2562144756806975405,elt 5038068030390307200,elt 4164367719846564780,elt 14022333298062655364,elt 601331450684500834,elt 7452311602180708332,1]
def row19:List BF64:=[elt 9188627696992468290,elt 15340223814845320457,elt 10834927838459367259,elt 17277953761293497953,elt 16529592719993706977,elt 9700299658588138421,elt 5565388708702808298,elt 10236433117890301738,elt 3869960354251434154,elt 1307621175569103373,elt 1408716655646801786,elt 5560503858298184282,elt 2392824774371622432,elt 10321889436833259699,elt 6961008085346700738,elt 6948250732538126480,elt 13069798061295336177,elt 8990707661381971966,elt 7807835037182997933,1]
def row20:List BF64:=[elt 10185376044976570752,elt 9160941323006294454,elt 16547543400843088402,elt 106602000497913879,elt 14493706663989274147,elt 4102896597711767804,elt 9300223575920129591,elt 10819353238405902985,elt 13281543955164690844,elt 7975515722424030256,elt 17140831321725677954,elt 16279958584788430071,elt 132799513927117985,elt 8930460950034584093,elt 2427268304193400751,elt 18120898058865972733,elt 4317989963520185477,elt 12864693086808891101,elt 8730925590927394557,elt 8796516582619760833,1]
def row21:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149,elt 6281003321732852859,elt 92055202510182831,elt 14619036158785730155,elt 8715049325907750616,elt 16336333877416100037,elt 10046333881028348734,elt 15908475332331498620,elt 1673245721951494787,elt 8665242945492413732,elt 931014807260493374,elt 12405523380544489564,1]
theorem step0:succ row0 (elt (2^0))=row1:=by decide +kernel
theorem step1:succ row1 (elt (2^1))=row2:=by decide +kernel
theorem step2:succ row2 (elt (2^2))=row3:=by decide +kernel
theorem step3:succ row3 (elt (2^3))=row4:=by decide +kernel
theorem step4:succ row4 (elt (2^4))=row5:=by decide +kernel
theorem step5:succ row5 (elt (2^5))=row6:=by decide +kernel
theorem step6:succ row6 (elt (2^6))=row7:=by decide +kernel
theorem step7:succ row7 (elt (2^7))=row8:=by decide +kernel
theorem step8:succ row8 (elt (2^8))=row9:=by decide +kernel
theorem step9:succ row9 (elt (2^9))=row10:=by decide +kernel
theorem step10:succ row10 (elt (2^10))=row11:=by decide +kernel
theorem step11:succ row11 (elt (2^11))=row12:=by decide +kernel
theorem step12:succ row12 (elt (2^12))=row13:=by decide +kernel
theorem step13:succ row13 (elt (2^13))=row14:=by decide +kernel
theorem step14:succ row14 (elt (2^14))=row15:=by decide +kernel
theorem step15:succ row15 (elt (2^15))=row16:=by decide +kernel
theorem step16:succ row16 (elt (2^16))=row17:=by decide +kernel
theorem step17:succ row17 (elt (2^17))=row18:=by decide +kernel
theorem step18:succ row18 (elt (2^18))=row19:=by decide +kernel
theorem step19:succ row19 (elt (2^19))=row20:=by decide +kernel
theorem step20:succ row20 (elt (2^20))=row21:=by decide +kernel
theorem tower_row:tower 21=row21:=by
 have zero:tower 0=row0:=rfl
 have p0:tower 1=row1:=by rw[tower,zero,step0]
 have p1:tower 2=row2:=by rw[tower,p0,step1]
 have p2:tower 3=row3:=by rw[tower,p1,step2]
 have p3:tower 4=row4:=by rw[tower,p2,step3]
 have p4:tower 5=row5:=by rw[tower,p3,step4]
 have p5:tower 6=row6:=by rw[tower,p4,step5]
 have p6:tower 7=row7:=by rw[tower,p5,step6]
 have p7:tower 8=row8:=by rw[tower,p6,step7]
 have p8:tower 9=row9:=by rw[tower,p7,step8]
 have p9:tower 10=row10:=by rw[tower,p8,step9]
 have p10:tower 11=row11:=by rw[tower,p9,step10]
 have p11:tower 12=row12:=by rw[tower,p10,step11]
 have p12:tower 13=row13:=by rw[tower,p11,step12]
 have p13:tower 14=row14:=by rw[tower,p12,step13]
 have p14:tower 15=row15:=by rw[tower,p13,step14]
 have p15:tower 16=row16:=by rw[tower,p14,step15]
 have p16:tower 17=row17:=by rw[tower,p15,step16]
 have p17:tower 18=row18:=by rw[tower,p16,step17]
 have p18:tower 19=row19:=by rw[tower,p17,step18]
 have p19:tower 20=row20:=by rw[tower,p18,step19]
 have p20:tower 21=row21:=by rw[tower,p19,step20]
 exact p20
end
section
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def low7:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983]
theorem uqC : low7.length ≤ 8+1 ∧ atIndex low7 8 ≠ 0 := by decide +kernel
def high7:List BF64:=[elt 7749400760350612682,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,1]
theorem uAS0 : high7.length ≤ 12+1 ∧ atIndex high7 12 ≠ 0 := by decide +kernel
private theorem uDJt:row21=plus low7 (shift 9 high7):=by decide +kernel
theorem split7:Ndom=linear emb low7+(linear emb high7)^(2^9):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJt,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
end
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Lo" => (linear η low7)
local notation "Hi" => (linear η high7)
section
private def w7:List BF64:=[elt 3749696054181710260,elt 7573532065838105382,elt 12873321131225831073]
private theorem wH7:readVec η 6 w7 Hi=1:=by
 rw[ui0,show dot 6 w7 high7=1 by decide +kernel,map_one]
private theorem wL7_0:readVec η 6 w7 (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 0 low7)=0 by decide +kernel,map_zero]
private theorem wL7_1:readVec η 6 w7 (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 w7 (shift 1 low7)=0 by decide +kernel,map_zero]
theorem uCCS (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):
  ∃ V:ℕ,64≤ V∧(V≤1984∨2112≤ V∧V≤3584)∧Axis S 1 (2*512) c (d+2*(512*d)) V:=by
 have hd:(Hi).natDegree≤4096:=ujC η high7 12 (by decide)
 have st:=f.start (ueW η high7) hd (wH7 η) 2
 have st1:=f.reduce (ueW η low7) dt 1 (by decide)
  (wL7_1 η) 3584 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
 by_cases sm:Offset S 512 2 Hi η w7 2048
 ·have st0:=f.reduce (ueW η low7) dt 0 (by decide)
    (wL7_0 η) 1984 sm (by decide) (by decide) (by
     intro m lo hi
     exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
  obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
  exact ⟨V,l,Or.inl u,a⟩
 obtain ⟨V,l,u,off,a⟩:=f.finish ed cc pd (by decide) st1
 refine ⟨V,l,Or.inr ⟨?_,u⟩,a⟩
 by_contra! hV
 exact sm (off.skip 2048 hV (by
  intro m lo hi
  exact ⟨by omega,power_gap 11 m lo (by omega)⟩))
theorem uCCT (f:Frame S 512 4096 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):
  ∃ V:ℕ,64≤ V∧V≤4032∧Axis S 1 (1*512) c (d+1*(512*d)) V:=by
 have hd:(Hi).natDegree≤4096:=ujC η high7 12 (by decide)
 have st:=f.start (ueW η high7) hd (wH7 η) 1
 have st0:=f.reduce (ueW η low7) dt 0 (by decide)
  (wL7_0 η) 4032 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 11 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,by omega,a⟩
end
section
private theorem uBVm (f:Frame S 512 4096 Hi Lo p)
  (lo:2≤ S.e.natDegree) (hi:S.e.natDegree≤7)
  (dt:S.U.natDegree=512*S.e.natDegree+256):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤14:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 255 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVr (f:Frame S 512 4096 Hi Lo p)
  (lo:2≤ S.e.natDegree) (hi:S.e.natDegree≤7)
  (dt:S.U.natDegree=512*S.e.natDegree+512):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤15:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVi (f:Frame S 512 4096 Hi Lo p)
  (lo:1≤ S.e.natDegree) (hi:S.e.natDegree≤6)
  (dt:S.U.natDegree=512*S.e.natDegree+1024):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤14:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 2 3 0 1023 11 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVj (f:Frame S 512 4096 Hi Lo p)
  (lo:0≤ S.e.natDegree) (hi:S.e.natDegree≤5)
  (dt:S.U.natDegree=512*S.e.natDegree+1536):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤13:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVk (f:Frame S 512 4096 Hi Lo p)
  (lo:0≤ S.e.natDegree) (hi:S.e.natDegree≤1)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤6:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=uCCS η f rfl cc (by omega) dt
 apply grid u v w 1 1 1 63 6 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0∨k.val=1:=by omega
  have hk':k'.val=0∨k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVl (f:Frame S 512 4096 Hi Lo p)
  (lo:2≤ S.e.natDegree) (hi:S.e.natDegree≤4)
  (dt:S.U.natDegree=512*S.e.natDegree+2048):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤12:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 8 1 0 2047 17 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVn (f:Frame S 512 4096 Hi Lo p)
  (lo:0≤ S.e.natDegree) (hi:S.e.natDegree≤3)
  (dt:S.U.natDegree=512*S.e.natDegree+2560):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤11:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVo (f:Frame S 512 4096 Hi Lo p)
  (lo:0≤ S.e.natDegree) (hi:S.e.natDegree≤2)
  (dt:S.U.natDegree=512*S.e.natDegree+3072):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤10:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 1023 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVp (f:Frame S 512 4096 Hi Lo p)
  (lo:0≤ S.e.natDegree) (hi:S.e.natDegree≤1)
  (dt:S.U.natDegree=512*S.e.natDegree+3584):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤9:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 2 0 511 5 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVq (f:Frame S 512 4096 Hi Lo p)
  (lo:0≤ S.e.natDegree) (hi:S.e.natDegree≤0)
  (dt:S.U.natDegree=512*S.e.natDegree+4096):Cut S (430+59*S.U.natDegree/100):=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤8:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=uCCT η f rfl cc (by omega) dt
 apply grid u v w 1 0 1 63 3 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0∨k.val=1:=by omega
  have hk':k'.val=0∨k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem cap128 (f:Frame S 512 4096 Hi Lo p) (le:S.U.natDegree≤4096):
  Cut S (430+59*S.U.natDegree/100):=by
 by_cases sm:S.U.natDegree≤1024
 ·exact f.direct _ (by omega)
 have:=f.top
 have options:S.U.natDegree=512*S.e.natDegree+256 ∨
   S.U.natDegree=512*S.e.natDegree+512∨S.U.natDegree=512*S.e.natDegree+1024 ∨
   S.U.natDegree=512*S.e.natDegree+1536∨S.U.natDegree=512*S.e.natDegree+2048 ∨
   S.U.natDegree=512*S.e.natDegree+2560∨S.U.natDegree=512*S.e.natDegree+3072 ∨
   S.U.natDegree=512*S.e.natDegree+3584∨S.U.natDegree=512*S.e.natDegree+4096:=by omega
 rcases options with a|a|a|a|a|a|a|a|a
 ·exact uBVm η f (by omega) (by omega) a
 ·exact uBVr η f (by omega) (by omega) a
 ·exact uBVi η f (by omega) (by omega) a
 ·exact uBVj η f (by omega) (by omega) a
 ·by_cases s:S.e.natDegree≤1
  ·exact uBVk η f (by omega) s a
  exact uBVl η f (by omega) (by omega) a
 ·exact uBVn η f (by omega) (by omega) a
 ·exact uBVo η f (by omega) (by omega) a
 ·exact uBVp η f (by omega) (by omega) a
 ·exact uBVq η f (by omega) (by omega) a
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def low8:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149]
theorem u4D : low8.length ≤ 9+1 ∧ atIndex low8 9 ≠ 0 := by decide +kernel
def high8:List BF64:=[elt 1462363865569063631,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,1]
theorem uAS1 : high8.length ≤ 11+1 ∧ atIndex high8 11 ≠ 0 := by decide +kernel
private theorem uDJu:row21=plus low8 (shift 10 high8):=by decide +kernel
theorem split8:Ndom=linear emb low8+(linear emb high8)^(2^10):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJu,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def gcd8_0:List BF64:=[elt 8023611419828257198,elt 15496331426493277230,elt 3983138598748324736,elt 6486432394599536975,elt 7871826886595794322,elt 11434050849481393488,elt 5218785821797915994,elt 2019656138857911864,elt 17792075274585515218,elt 13793397697191645284,elt 10992138083848580492]
private theorem uBZW:combine 2 (elt 7964994287021530980) (elt 1) high8 low8=gcd8_0 ++ List.replicate 1 0:=by decide +kernel
private def gcd8_1:List BF64:=[elt 12022342012464679240,elt 3765246438564583022,elt 15352514495927204067,elt 15018607495016361476,elt 4316056968003480980,elt 2105357866329667394,elt 11821592617826972818,elt 8763763656291616426,elt 12753455511853641064,elt 13760659346073318837]
private theorem uBZX:combine 1 (elt 3017810787958839846) (elt 10992138083848580492) gcd8_0 low8=gcd8_1 ++ List.replicate 1 0:=by decide +kernel
private def gcd8_2:List BF64:=[elt 4128696554269270443,elt 7590052013624395203,elt 10537631445549204516,elt 2941609828623046377,elt 10815574849598603700,elt 18169927409145729356,elt 912085976713925288,elt 12953070672295962556,elt 10744884571575548174]
private theorem uBZh:combine 0 (elt 2605943247650469149) (elt 13760659346073318837) gcd8_1 low8=gcd8_2 ++ List.replicate 1 0:=by decide +kernel
private def gcd8_3:List BF64:=[elt 17188647120124396688,elt 10632282489427851250,elt 3248011118576074147,elt 4888932437793952061,elt 16743595707430102205,elt 17658036678046689017,elt 17647075755575459071,elt 16285932498608020570,elt 3319523978784946515]
private theorem uBZi:combine 1 (elt 10009827946220542674) (elt 2605943247650469149) low8 gcd8_2=gcd8_3 ++ List.replicate 1 0:=by decide +kernel
private def gcd8_4:List BF64:=[elt 15949665301812910135,elt 3000432471987933627,elt 11356663966671391539,elt 1582465423655504592,elt 6791359157839722048,elt 7705343393460247240,elt 12051245869137022003,elt 11359217903074289047]
private theorem uBZj:combine 0 (elt 10744884571575548174) (elt 3319523978784946515) gcd8_3 gcd8_2=gcd8_4 ++ List.replicate 1 0:=by decide +kernel
private def gcd8_5:List BF64:=[elt 6819491549716131069,elt 10070703300913367536,elt 4368468906798146702,elt 4065998207801442327,elt 18275720375105606639,elt 2845992665956616826,elt 17127114482230487234,elt 1876056464561394485]
private theorem uBZk:combine 1 (elt 10122031133997695304) (elt 10744884571575548174) gcd8_2 gcd8_4=gcd8_5 ++ List.replicate 1 0:=by decide +kernel
private def gcd8_6:List BF64:=[elt 12839056104356600760,elt 10908093657149906051,elt 10376032488864909961,elt 2620809327457983611,elt 18233920251225247949,elt 8739544849991279248,elt 9786595720063876742]
private theorem uBZl:combine 0 (elt 11359217903074289047) (elt 1876056464561394485) gcd8_5 gcd8_4=gcd8_6 ++ List.replicate 1 0:=by decide +kernel
private def gcd8_7:List BF64:=[elt 12432809054596804780,elt 9100057764649046225,elt 8256805808307213229,elt 13061864346856846895,elt 14099143315886345087,elt 914588275760052478,elt 9669685854822903759]
private theorem uBZm:combine 1 (elt 9625383184792504062) (elt 11359217903074289047) gcd8_4 gcd8_6=gcd8_7 ++ List.replicate 1 0:=by decide +kernel
private def gcd8_8:List BF64:=[elt 13801748990720369364,elt 4297119631513168677,elt 10545769709227160125,elt 12563064620466569479,elt 15752863082982948277,elt 8632100778682765713]
private theorem uBZn:combine 0 (elt 9786595720063876742) (elt 9669685854822903759) gcd8_7 gcd8_6=gcd8_8 ++ List.replicate 1 0:=by decide +kernel
private def gcd8_9:List BF64:=[elt 10910479524536393740,elt 4793459548516920288,elt 13354401497797163743,elt 5241498871830019035,elt 6897897169987336301,elt 14787020356446964386]
private theorem uBZo:combine 1 (elt 15187306392787442282) (elt 9786595720063876742) gcd8_6 gcd8_8=gcd8_9 ++ List.replicate 1 0:=by decide +kernel
private def uAFY:List BF64:=[elt 2501028789570862034,elt 2674003982718167412,elt 3208227921456640273,elt 13088710692950899953,elt 14549935952594245169]
private theorem uBZY:combine 0 (elt 8632100778682765713) (elt 14787020356446964386) gcd8_9 gcd8_8=uAFY ++ List.replicate 1 0:=by decide +kernel
private def uAfV:List BF64:=[elt 13144800102089331637,elt 18233810364363002892,elt 15654731496920630250,elt 7557724841963083830,elt 4559679653912166718]
private theorem uBZZ:combine 1 (elt 2578622705197232000) (elt 8632100778682765713) gcd8_8 uAFY=uAfV ++ List.replicate 1 0:=by decide +kernel
private def uAFZ:List BF64:=[elt 888100081691402230,elt 2813316249346879487,elt 8647242299855350832,elt 8815311992271809434]
private theorem uBZa:combine 0 (elt 14549935952594245169) (elt 4559679653912166718) uAfV uAFY=uAFZ ++ List.replicate 1 0:=by decide +kernel
private def uAfW:List BF64:=[elt 17639392443120136301,elt 7224237615377642936,elt 806393936271093262,elt 1004256705034496717]
private theorem uBZb:combine 1 (elt 14260907265476560436) (elt 14549935952594245169) uAFY uAFZ=uAfW ++ List.replicate 1 0:=by decide +kernel
private def uAFa:List BF64:=[elt 5626162222149090274,elt 9540581887635332402,elt 18041708073999792425]
private theorem uBZc:combine 0 (elt 8815311992271809434) (elt 1004256705034496717) uAfW uAFZ=uAFa ++ List.replicate 1 0:=by decide +kernel
private def uAfX:List BF64:=[elt 12272960722946890389,elt 13569568603755116699,elt 7099362576155548104]
private theorem uBZd:combine 1 (elt 1512607261676870087) (elt 8815311992271809434) uAFZ uAFa=uAfX ++ List.replicate 1 0:=by decide +kernel
private def uATj:List BF64:=[elt 16828226572472113083,elt 15132544855476990307]
private theorem uBZe:combine 0 (elt 18041708073999792425) (elt 7099362576155548104) uAfX uAFa=uATj ++ List.replicate 1 0:=by decide +kernel
private def uAfY:List BF64:=[elt 953252214942775579,elt 13653576612002085950]
private theorem uBZf:combine 1 (elt 4208632859304114264) (elt 18041708073999792425) uAFa uATj=uAfY ++ List.replicate 1 0:=by decide +kernel
private def uAwG:List BF64:=[elt 1822571376588062092]
private theorem uBZg:combine 0 (elt 15132544855476990307) (elt 13653576612002085950) uAfY uATj=uAwG ++ List.replicate 1 0:=by decide +kernel
theorem uA0A {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow8:leval ι low8 x=0) (xhigh8:leval ι high8 x=0):x=0:=by
 have xgcd8_0:=lcombine ι 2 1 (elt 7964994287021530980) (elt 1) gcd8_0 uBZW xhigh8 xlow8
 have xgcd8_1:=lcombine ι 1 1 (elt 3017810787958839846) (elt 10992138083848580492) gcd8_1 uBZX xgcd8_0 xlow8
 have xgcd8_2:=lcombine ι 0 1 (elt 2605943247650469149) (elt 13760659346073318837) gcd8_2 uBZh xgcd8_1 xlow8
 have xgcd8_3:=lcombine ι 1 1 (elt 10009827946220542674) (elt 2605943247650469149) gcd8_3 uBZi xlow8 xgcd8_2
 have xgcd8_4:=lcombine ι 0 1 (elt 10744884571575548174) (elt 3319523978784946515) gcd8_4 uBZj xgcd8_3 xgcd8_2
 have xgcd8_5:=lcombine ι 1 1 (elt 10122031133997695304) (elt 10744884571575548174) gcd8_5 uBZk xgcd8_2 xgcd8_4
 have xgcd8_6:=lcombine ι 0 1 (elt 11359217903074289047) (elt 1876056464561394485) gcd8_6 uBZl xgcd8_5 xgcd8_4
 have xgcd8_7:=lcombine ι 1 1 (elt 9625383184792504062) (elt 11359217903074289047) gcd8_7 uBZm xgcd8_4 xgcd8_6
 have xgcd8_8:=lcombine ι 0 1 (elt 9786595720063876742) (elt 9669685854822903759) gcd8_8 uBZn xgcd8_7 xgcd8_6
 have xgcd8_9:=lcombine ι 1 1 (elt 15187306392787442282) (elt 9786595720063876742) gcd8_9 uBZo xgcd8_6 xgcd8_8
 have xgcd8_10:=lcombine ι 0 1 (elt 8632100778682765713) (elt 14787020356446964386) uAFY uBZY xgcd8_9 xgcd8_8
 have xgcd8_11:=lcombine ι 1 1 (elt 2578622705197232000) (elt 8632100778682765713) uAfV uBZZ xgcd8_8 xgcd8_10
 have xgcd8_12:=lcombine ι 0 1 (elt 14549935952594245169) (elt 4559679653912166718) uAFZ uBZa xgcd8_11 xgcd8_10
 have xgcd8_13:=lcombine ι 1 1 (elt 14260907265476560436) (elt 14549935952594245169) uAfW uBZb xgcd8_10 xgcd8_12
 have xgcd8_14:=lcombine ι 0 1 (elt 8815311992271809434) (elt 1004256705034496717) uAFa uBZc xgcd8_13 xgcd8_12
 have xgcd8_15:=lcombine ι 1 1 (elt 1512607261676870087) (elt 8815311992271809434) uAfX uBZd xgcd8_12 xgcd8_14
 have xgcd8_16:=lcombine ι 0 1 (elt 18041708073999792425) (elt 7099362576155548104) uATj uBZe xgcd8_15 xgcd8_14
 have xgcd8_17:=lcombine ι 1 1 (elt 4208632859304114264) (elt 18041708073999792425) uAfY uBZf xgcd8_14 xgcd8_16
 have xgcd8_18:=lcombine ι 0 1 (elt 15132544855476990307) (elt 13653576612002085950) uAwG uBZg xgcd8_17 xgcd8_16
 have nz:ι (elt 1822571376588062092)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 1822571376588062092)*x+0=0 at xgcd8_18
 exact (mul_eq_zero.mp (by simpa using xgcd8_18:ι (elt 1822571376588062092)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Lo" => (linear η low8)
local notation "Hi" => (linear η high8)
private def w8:List BF64:=[elt 8579163616932992086,elt 14201539980197455030,elt 380895073862046077,elt 15005724791827166294]
private theorem wH8:readVec η 6 w8 Hi=1:=by
 rw[ui0,show dot 6 w8 high8=1 by decide +kernel,map_one]
private theorem wL8_0:readVec η 6 w8 (Lo^(2^0))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 0 low8)=0 by decide +kernel,map_zero]
private theorem wL8_1:readVec η 6 w8 (Lo^(2^1))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 1 low8)=0 by decide +kernel,map_zero]
private theorem wL8_2:readVec η 6 w8 (Lo^(2^2))=0:=by
 rw[ujc,ui0,show dot 6 w8 (shift 2 low8)=0 by decide +kernel,map_zero]
theorem uAum (f:Frame S 1024 2048 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):
  ∃ V:ℕ,64≤ V∧V≤448∧Axis S 1 (4*1024) c (d+4*(1024*d)) V:=by
 have hd:(Hi).natDegree≤2048:=ujC η high8 11 (by decide)
 have st:=f.start (ueW η high8) hd (wH8 η) 4
 have st2:=f.reduce (ueW η low8) dt 2 (by decide)
  (wL8_2 η) 1024 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 have st1:=f.reduce (ueW η low8) dt 1 (by decide)
  (wL8_1 η) 512 st2 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 have st0:=f.reduce (ueW η low8) dt 0 (by decide)
  (wL8_0 η) 256 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 8 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,by omega,a⟩
theorem uCCU (f:Frame S 1024 2048 Hi Lo p) {d c:ℕ}
  (ed:S.e.natDegree=d) (cc:d+max d p.natDegree≤ c) (pd:p.natDegree<64)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):
  ∃ V:ℕ,64≤ V∧V≤960∧Axis S 1 (2*1024) c (d+2*(1024*d)) V:=by
 have hd:(Hi).natDegree≤2048:=ujC η high8 11 (by decide)
 have st:=f.start (ueW η high8) hd (wH8 η) 2
 have st1:=f.reduce (ueW η low8) dt 1 (by decide)
  (wL8_1 η) 1024 st (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 10 m (by omega) hi⟩)
 have st0:=f.reduce (ueW η low8) dt 0 (by decide)
  (wL8_0 η) 512 st1 (by decide) (by decide) (by
   intro m lo hi
   exact ⟨by omega,power_gap 9 m (by omega) hi⟩)
 obtain ⟨V,l,u,_,a⟩:=f.finish ed cc pd (by decide) st0
 exact ⟨V,l,by omega,a⟩
end
section
local notation "Ix" => Fin 4 ⊕ Fin 3
private def u4C:Ix→List BF64:=
 Sum.elim ![[elt 3588624828873588184,elt 5169134972333140334,elt 16971389588830080728,elt 11792631485743486955,elt 10386046512210650852,elt 14995553081382800438,elt 17800498664020636800],[elt 13767561714091501299,elt 14768566523668399931,elt 2893516192924277633,elt 6311834781500111559,elt 15623191972071181581,elt 17971181085661819073,elt 11520655424634289050],[elt 14872057499024389787,elt 1024833062310412998,elt 3140663442048161407,elt 10160225335214557839,elt 4734591189661903525,elt 5352982608075774690,elt 15020282345682843249],[elt 14218218244273931882,elt 14052713436980921650,elt 6817704813838100578,elt 17894702517007483437,elt 4119777309342711676,elt 9879751955386482975,elt 15704366526159270244]] ![[elt 7267308637626284011,elt 13260422829945667220,elt 8710237627475597,elt 5538646643823027305,elt 5305620909273797320,elt 16525301714034602818,elt 17362734454545539582],[elt 6449247061280614815,elt 5656250260250526002,elt 2728594588782144646,elt 6462756218582892302,elt 16559308753804588182,elt 1107523507961879035,elt 17352033092534914529],[elt 5468574900411099338,elt 8972921183576353376,elt 13778192495888343646,elt 10115447652774329872,elt 7962445016656765021,elt 17672100388916833072,elt 10032844236630593256]]
private def uBf1:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149]
private theorem u6W:labels 3 2 low8 high8 (Sum.inl 0)=uBf1:=by
 decide +kernel
private def uBf2:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846]
private theorem u6X:labels 3 2 low8 high8 (Sum.inl 1)=uBf2:=by
 decide +kernel
private def uBf3:List BF64:=[0,0,elt 13853645106257191410,elt 17908870440224204909,elt 2969542794763813517,elt 11875116620339056907,elt 789391445589156737,elt 15286385353061923909,elt 13060815038639359912,elt 7752938063327597967,elt 16851890254278694235,elt 7964994287021530980]
private theorem u6Y:labels 3 2 low8 high8 (Sum.inl 2)=uBf3:=by
 decide +kernel
private def uBf4:List BF64:=[0,0,0,elt 8090118790907838002,elt 4959244458758202839,elt 8853641157121574737,elt 12242529151800618435,elt 1728827783438920413,elt 4512669367666593824,elt 13240499667915595434,elt 14980625566574664329,elt 6907510793186970840,elt 11195828344439769511]
private theorem u6Z:labels 3 2 low8 high8 (Sum.inl 3)=uBf4:=by
 decide +kernel
private def uBf5:List BF64:=[elt 1462363865569063631,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,1]
private theorem u6a:labels 3 2 low8 high8 (Sum.inr 0)=uBf5:=by
 decide +kernel
private def uBf6:List BF64:=[0,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,1]
private theorem u6b:labels 3 2 low8 high8 (Sum.inr 1)=uBf6:=by
 decide +kernel
private def uBf7:List BF64:=[0,0,elt 6408802207450598605,elt 1394355242559128147,elt 3108625154537852106,elt 4073375863315135197,elt 6610380169721169096,elt 7445710693482303179,elt 7143937695300394226,elt 4990726079222186732,elt 11060270376076309754,elt 1950452029663107071,elt 840203972272512263,1]
private theorem u6c:labels 3 2 low8 high8 (Sum.inr 2)=uBf7:=by
 decide +kernel
private theorem uDI3: ∀ t:Ix,
  dot 3 (u4C (Sum.inl 0)) (labels 3 2 low8 high8 t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[u6W];decide +kernel
 ·erw[u6X];decide +kernel
 ·erw[u6Y];decide +kernel
 ·erw[u6Z];decide +kernel
 ·erw[u6a];decide +kernel
 ·erw[u6b];decide +kernel
 ·erw[u6c];decide +kernel
private theorem uDI4: ∀ t:Ix,
  dot 3 (u4C (Sum.inl 1)) (labels 3 2 low8 high8 t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[u6W];decide +kernel
 ·erw[u6X];decide +kernel
 ·erw[u6Y];decide +kernel
 ·erw[u6Z];decide +kernel
 ·erw[u6a];decide +kernel
 ·erw[u6b];decide +kernel
 ·erw[u6c];decide +kernel
private theorem uDI5: ∀ t:Ix,
  dot 3 (u4C (Sum.inl 2)) (labels 3 2 low8 high8 t)=if (Sum.inl 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[u6W];decide +kernel
 ·erw[u6X];decide +kernel
 ·erw[u6Y];decide +kernel
 ·erw[u6Z];decide +kernel
 ·erw[u6a];decide +kernel
 ·erw[u6b];decide +kernel
 ·erw[u6c];decide +kernel
private theorem uDI6: ∀ t:Ix,
  dot 3 (u4C (Sum.inl 3)) (labels 3 2 low8 high8 t)=if (Sum.inl 3)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[u6W];decide +kernel
 ·erw[u6X];decide +kernel
 ·erw[u6Y];decide +kernel
 ·erw[u6Z];decide +kernel
 ·erw[u6a];decide +kernel
 ·erw[u6b];decide +kernel
 ·erw[u6c];decide +kernel
private theorem uDI7: ∀ t:Ix,
  dot 3 (u4C (Sum.inr 0)) (labels 3 2 low8 high8 t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[u6W];decide +kernel
 ·erw[u6X];decide +kernel
 ·erw[u6Y];decide +kernel
 ·erw[u6Z];decide +kernel
 ·erw[u6a];decide +kernel
 ·erw[u6b];decide +kernel
 ·erw[u6c];decide +kernel
private theorem uDI8: ∀ t:Ix,
  dot 3 (u4C (Sum.inr 1)) (labels 3 2 low8 high8 t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[u6W];decide +kernel
 ·erw[u6X];decide +kernel
 ·erw[u6Y];decide +kernel
 ·erw[u6Z];decide +kernel
 ·erw[u6a];decide +kernel
 ·erw[u6b];decide +kernel
 ·erw[u6c];decide +kernel
private theorem uDI9: ∀ t:Ix,
  dot 3 (u4C (Sum.inr 2)) (labels 3 2 low8 high8 t)=if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[u6W];decide +kernel
 ·erw[u6X];decide +kernel
 ·erw[u6Y];decide +kernel
 ·erw[u6Z];decide +kernel
 ·erw[u6a];decide +kernel
 ·erw[u6b];decide +kernel
 ·erw[u6c];decide +kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem rank81 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 128:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η low8 high8 3 2 7 6 3 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) u4C
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDI3
 ·exact uDI4
 ·exact uDI5
 ·exact uDI6
 ·exact uDI7
 ·exact uDI8
 ·exact uDI9
end
section
local notation "Ix" => Fin 2 ⊕ Fin 2
private def uvg:Ix→List BF64:=
 Sum.elim ![[elt 17667960874858998651,elt 10222163192008529290,elt 566900593965011653,elt 12335971137544215713],[elt 7595817283527586272,elt 5305454126669465531,elt 14476824895346066785,elt 17300480422021242606]] ![[elt 8827010858862947841,elt 14673720135696365510,elt 221557620987993063,elt 17666297574205994482],[elt 4004104384764102944,elt 447037324403372686,elt 15623481589688944599,elt 11798349003050982099]]
private def uAa1:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149]
private theorem uxy:labels 1 1 low8 high8 (Sum.inl 0)=uAa1:=by
 decide +kernel
private def uAa2:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846]
private theorem uxz:labels 1 1 low8 high8 (Sum.inl 1)=uAa2:=by
 decide +kernel
private def uAa3:List BF64:=[elt 1462363865569063631,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,1]
private theorem ux1:labels 1 1 low8 high8 (Sum.inr 0)=uAa3:=by
 decide +kernel
private def uAa4:List BF64:=[0,elt 1996493105157908309,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,1]
private theorem ux2:labels 1 1 low8 high8 (Sum.inr 1)=uAa4:=by
 decide +kernel
private theorem uDJA: ∀ t:Ix,
  dot 3 (uvg (Sum.inl 0)) (labels 1 1 low8 high8 t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
private theorem uDJB: ∀ t:Ix,
  dot 3 (uvg (Sum.inl 1)) (labels 1 1 low8 high8 t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
private theorem uDJC: ∀ t:Ix,
  dot 3 (uvg (Sum.inr 0)) (labels 1 1 low8 high8 t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
private theorem uDJD: ∀ t:Ix,
  dot 3 (uvg (Sum.inr 1)) (labels 1 1 low8 high8 t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uxy];decide +kernel
 ·erw[uxz];decide +kernel
 ·erw[ux1];decide +kernel
 ·erw[ux2];decide +kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem rank82 (η:BF64 →+* F)
  (f:Frame S 1024 2048 (linear η high8) (linear η low8) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤2):Cut S 512:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η low8 high8 1 1 9 3 3 10 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) uvg
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDJA
 ·exact uDJB
 ·exact uDJC
 ·exact uDJD
end
section
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]} (η:BF64 →+* F)
local notation "Lo" => (linear η low8)
local notation "Hi" => (linear η high8)
private theorem uBVt (f:Frame S 1024 2048 Hi Lo p)
  (lo:1≤ S.e.natDegree) (hi:S.e.natDegree≤1)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):Cut S 480:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤2:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=uAum η f rfl cc (by omega) dt
 apply grid u v w 8 3 1 63 56 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0∨k.val=1:=by omega
  have hk':k'.val=0∨k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVs (f:Frame S 1024 2048 Hi Lo p)
  (lo:1≤ S.e.natDegree) (hi:S.e.natDegree≤1)
  (dt:S.U.natDegree=1024*S.e.natDegree+1024):Cut S 880:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤3:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 obtain ⟨V,lV,uV,w⟩:=uCCU η f rfl cc (by omega) dt
 apply grid u v w 6 1 1 63 21 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  have hk:k.val=0∨k.val=1:=by omega
  have hk':k'.val=0∨k'.val=1:=by omega
  rcases hk with hk|hk<;>rcases hk' with hk'|hk' <;>
   simp only[hk,hk',zero_mul,one_mul] at eq<;>ext<;>dsimp only<;>omega
 ·omega
 ·decide
private theorem uBVu (f:Frame S 1024 2048 Hi Lo p)
  (lo:2≤ S.e.natDegree) (hi:S.e.natDegree≤2)
  (dt:S.U.natDegree=1024*S.e.natDegree+512):Cut S 1600:=by
 have t:=f.top
 have cc:S.e.natDegree+max S.e.natDegree p.natDegree≤4:=by omega
 obtain ⟨u,v⟩:=f.axes rfl dt cc
 apply grid u v (flat S) 1 3 0 511 7 _ (by decide)
  (by rw[f.len];decide)
 ·rintro ⟨i,j,k,x⟩ ⟨i',j',k',x'⟩ eq
  dsimp only at eq
  ext<;>dsimp only<;>omega
 ·omega
 ·decide
theorem uBW3 (f:Frame S 1024 2048 Hi Lo p) (u:S.U.natDegree=1536):
  S.e.natDegree=1∧Cut S 480:=by
 have:=f.top
 exact ⟨by omega,uBVt η f (by omega) (by omega) (by omega)⟩
theorem uBW4 (f:Frame S 1024 2048 Hi Lo p) (u:S.U.natDegree=2048):
  Cut S 880:=by
 have:=f.top
 by_cases ed:S.e.natDegree=0
 ·obtain ⟨r,hr,q,hq,dq,uq⟩:=rank82 η f ed (by omega)
  exact ⟨r,hr,q,hq,by omega,uq⟩
 exact uBVs η f (by omega) (by omega) (by omega)
theorem uBW5 (f:Frame S 1024 2048 Hi Lo p) (u:S.U.natDegree=2560):
  S.e.natDegree=2∧Cut S 1600:=by
 have:=f.top
 exact ⟨by omega,uBVu η f (by omega) (by omega) (by omega)⟩
end
end ProximityPrize.SubmissionBinaryLower.ucG
namespace ProximityPrize.SubmissionBinaryLower.ucw
open Polynomial ubl
local notation (priority := high) "X" => Polynomial.X
local notation "emb" => (algebraMap BF64 Fld)
def low9:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149,elt 6281003321732852859]
theorem u4E : low9.length ≤ 10+1 ∧ atIndex low9 10 ≠ 0 := by decide +kernel
def high9:List BF64:=[elt 12238678262416052052,elt 4434217453538490520,elt 14863800344385871798,elt 831718630394178969,elt 15588305590881227224,elt 14402229958428825785,elt 6916148002011163310,elt 13931752214822562026,elt 868989363384747198,elt 6105703808822424813,1]
theorem uAsz : high9.length ≤ 10+1 ∧ atIndex high9 10 ≠ 0 := by decide +kernel
private theorem uDJv:row21=plus low9 (shift 11 high9):=by decide +kernel
theorem split9:Ndom=linear emb low9+(linear emb high9)^(2^11):=by
 have t:=tower_eq (φ:=C) 21 le_rfl (X:Fld[X])
 rw[tower_row,uDJv,lplus,lshift,upX] at t
 simpa only [linear,eval₂_C_X] using t.symm
private def gcd9_0:List BF64:=[elt 2965773271857134808,elt 14830113658102449335,elt 12606144044349538219,elt 2712140143000951831,elt 2108085534447500666,elt 1630042510800448314,elt 14607096675300502726,elt 13275755839452550174,elt 9674186458234542773,elt 691425109751840650]
private theorem uBZp:combine 0 (elt 1) (elt 6281003321732852859) low9 high9=gcd9_0 ++ List.replicate 1 0:=by decide +kernel
private def gcd9_1:List BF64:=[elt 7307143293663004981,elt 7105805389691805290,elt 6514088910426802306,elt 7197470772878239397,elt 861634525883846288,elt 15916180157988488735,elt 6905726152392137968,elt 11267931178360231890,elt 13521812639405465738,elt 220147927177851869]
private theorem uBZq:combine 1 (elt 1713792852205732255) (elt 1) high9 gcd9_0=gcd9_1 ++ List.replicate 1 0:=by decide +kernel
private def gcd9_2:List BF64:=[elt 1785617501181738903,elt 13676263059114838872,elt 6865434754346576542,elt 2389757986099227857,elt 1752844305918105884,elt 16056616114052474204,elt 11585142686349236821,elt 8610402902070441427,elt 7890738044964678128]
private theorem uBZ0:combine 0 (elt 691425109751840650) (elt 220147927177851869) gcd9_1 gcd9_0=gcd9_2 ++ List.replicate 1 0:=by decide +kernel
private def gcd9_3:List BF64:=[elt 12226903896416323452,elt 1474860960539756038,elt 5768251947934443385,elt 12434189975423793023,elt 14227917651694626521,elt 8470220325428030318,elt 4338818468214176329,elt 11745472029752806788,elt 1219850321375011152]
private theorem uBZ1:combine 1 (elt 10316779212622565888) (elt 691425109751840650) gcd9_0 gcd9_2=gcd9_3 ++ List.replicate 1 0:=by decide +kernel
private def gcd9_4:List BF64:=[elt 9418010224409656415,elt 6404399481846976596,elt 564500628036442211,elt 743193162620424934,elt 1497707363749635803,elt 9460154631327207693,elt 13513560034197502630,elt 1960824430895488031]
private theorem uBZ2:combine 0 (elt 7890738044964678128) (elt 1219850321375011152) gcd9_3 gcd9_2=gcd9_4 ++ List.replicate 1 0:=by decide +kernel
private def gcd9_5:List BF64:=[elt 7497270058157863169,elt 11044471928887824433,elt 17611631469186519766,elt 12066954745656925518,elt 7649765125415404295,elt 7539467041866300452,elt 8035592701853088110,elt 6265438011573304803]
private theorem uBZ3:combine 1 (elt 910679886473386569) (elt 7890738044964678128) gcd9_2 gcd9_4=gcd9_5 ++ List.replicate 1 0:=by decide +kernel
private def gcd9_6:List BF64:=[elt 14805272353900408291,elt 18076587587216356645,elt 6212690559099778231,elt 18165413866649673988,elt 12465904285986308230,elt 6488676879232731657,elt 8240350888729775909]
private theorem uBZ4:combine 0 (elt 1960824430895488031) (elt 6265438011573304803) gcd9_5 gcd9_4=gcd9_6 ++ List.replicate 1 0:=by decide +kernel
private def gcd9_7:List BF64:=[elt 16561938817300853980,elt 17681459531857374416,elt 1508554312156633966,elt 12403820142883875173,elt 4634560048902495972,elt 569965304544568229,elt 1409171011294041334]
private theorem uBZ5:combine 1 (elt 15431791595302929873) (elt 1960824430895488031) gcd9_4 gcd9_6=gcd9_7 ++ List.replicate 1 0:=by decide +kernel
private def gcd9_8:List BF64:=[elt 6249536208465074482,elt 2574930715770534891,elt 2905060640112949032,elt 12355839393655241265,elt 7120077787431099554,elt 14552022480054234689]
private theorem uBZ6:combine 0 (elt 8240350888729775909) (elt 1409171011294041334) gcd9_7 gcd9_6=gcd9_8 ++ List.replicate 1 0:=by decide +kernel
private def gcd9_9:List BF64:=[elt 18445903206925522242,elt 6234328089313907708,elt 13892435383972697731,elt 12861548722630080912,elt 5358378000069767068,elt 15836903093216871350]
private theorem uBZ7:combine 1 (elt 7172267687691861376) (elt 8240350888729775909) gcd9_6 gcd9_8=gcd9_9 ++ List.replicate 1 0:=by decide +kernel
private def uAFb:List BF64:=[elt 12251189478430828110,elt 15426796557816416838,elt 17480541990261011346,elt 13986333792522895866,elt 16906520933885926697]
private theorem uBZr:combine 0 (elt 14552022480054234689) (elt 15836903093216871350) gcd9_9 gcd9_8=uAFb ++ List.replicate 1 0:=by decide +kernel
private def uAfZ:List BF64:=[elt 8535318232991447808,elt 16945944345490180330,elt 11658309189397244684,elt 12784318005623762449,elt 18045020719206333081]
private theorem uBZs:combine 1 (elt 5760096507350381276) (elt 14552022480054234689) gcd9_8 uAFb=uAfZ ++ List.replicate 1 0:=by decide +kernel
private def uAFc:List BF64:=[elt 4577298388677180461,elt 2343700539160288886,elt 16250426868668838426,elt 784415428903883654]
private theorem uBZt:combine 0 (elt 16906520933885926697) (elt 18045020719206333081) uAfZ uAFb=uAFc ++ List.replicate 1 0:=by decide +kernel
private def uAfa:List BF64:=[elt 1692451486753775515,elt 789812220999699654,elt 1999733221244657085,elt 2978791575670816178]
private theorem uBZu:combine 1 (elt 268835537142999935) (elt 16906520933885926697) uAFb uAFc=uAfa ++ List.replicate 1 0:=by decide +kernel
private def uAFd:List BF64:=[elt 16714354959114734705,elt 16086910534340012868,elt 18348015003172011475]
private theorem uBZv:combine 0 (elt 784415428903883654) (elt 2978791575670816178) uAfa uAFc=uAFd ++ List.replicate 1 0:=by decide +kernel
private def uAfb:List BF64:=[elt 7831862427628910605,elt 5829546871537053190,elt 12040540191351600240]
private theorem uBZw:combine 1 (elt 6128252710871140952) (elt 784415428903883654) uAFc uAFd=uAfb ++ List.replicate 1 0:=by decide +kernel
private def uATk:List BF64:=[elt 1163599402546677471,elt 13228325527750462454]
private theorem uBZx:combine 0 (elt 18348015003172011475) (elt 12040540191351600240) uAfb uAFd=uATk ++ List.replicate 1 0:=by decide +kernel
private def uAfc:List BF64:=[elt 2570078555882365100,elt 15666807891620373542]
private theorem uBZy:combine 1 (elt 13246646581563053305) (elt 18348015003172011475) uAFd uATk=uAfc ++ List.replicate 1 0:=by decide +kernel
private def uAwH:List BF64:=[elt 1764378676776814964]
private theorem uBZz:combine 0 (elt 13228325527750462454) (elt 15666807891620373542) uAfc uATk=uAwH ++ List.replicate 1 0:=by decide +kernel
theorem uA0B {E:Type*} [Field E] [CharP E 2] (ι:BF64 →+* E)
  (x:E) (xlow9:leval ι low9 x=0) (xhigh9:leval ι high9 x=0):x=0:=by
 have xgcd9_0:=lcombine ι 0 1 (elt 1) (elt 6281003321732852859) gcd9_0 uBZp xlow9 xhigh9
 have xgcd9_1:=lcombine ι 1 1 (elt 1713792852205732255) (elt 1) gcd9_1 uBZq xhigh9 xgcd9_0
 have xgcd9_2:=lcombine ι 0 1 (elt 691425109751840650) (elt 220147927177851869) gcd9_2 uBZ0 xgcd9_1 xgcd9_0
 have xgcd9_3:=lcombine ι 1 1 (elt 10316779212622565888) (elt 691425109751840650) gcd9_3 uBZ1 xgcd9_0 xgcd9_2
 have xgcd9_4:=lcombine ι 0 1 (elt 7890738044964678128) (elt 1219850321375011152) gcd9_4 uBZ2 xgcd9_3 xgcd9_2
 have xgcd9_5:=lcombine ι 1 1 (elt 910679886473386569) (elt 7890738044964678128) gcd9_5 uBZ3 xgcd9_2 xgcd9_4
 have xgcd9_6:=lcombine ι 0 1 (elt 1960824430895488031) (elt 6265438011573304803) gcd9_6 uBZ4 xgcd9_5 xgcd9_4
 have xgcd9_7:=lcombine ι 1 1 (elt 15431791595302929873) (elt 1960824430895488031) gcd9_7 uBZ5 xgcd9_4 xgcd9_6
 have xgcd9_8:=lcombine ι 0 1 (elt 8240350888729775909) (elt 1409171011294041334) gcd9_8 uBZ6 xgcd9_7 xgcd9_6
 have xgcd9_9:=lcombine ι 1 1 (elt 7172267687691861376) (elt 8240350888729775909) gcd9_9 uBZ7 xgcd9_6 xgcd9_8
 have xgcd9_10:=lcombine ι 0 1 (elt 14552022480054234689) (elt 15836903093216871350) uAFb uBZr xgcd9_9 xgcd9_8
 have xgcd9_11:=lcombine ι 1 1 (elt 5760096507350381276) (elt 14552022480054234689) uAfZ uBZs xgcd9_8 xgcd9_10
 have xgcd9_12:=lcombine ι 0 1 (elt 16906520933885926697) (elt 18045020719206333081) uAFc uBZt xgcd9_11 xgcd9_10
 have xgcd9_13:=lcombine ι 1 1 (elt 268835537142999935) (elt 16906520933885926697) uAfa uBZu xgcd9_10 xgcd9_12
 have xgcd9_14:=lcombine ι 0 1 (elt 784415428903883654) (elt 2978791575670816178) uAFd uBZv xgcd9_13 xgcd9_12
 have xgcd9_15:=lcombine ι 1 1 (elt 6128252710871140952) (elt 784415428903883654) uAfb uBZw xgcd9_12 xgcd9_14
 have xgcd9_16:=lcombine ι 0 1 (elt 18348015003172011475) (elt 12040540191351600240) uATk uBZx xgcd9_15 xgcd9_14
 have xgcd9_17:=lcombine ι 1 1 (elt 13246646581563053305) (elt 18348015003172011475) uAfc uBZy xgcd9_14 xgcd9_16
 have xgcd9_18:=lcombine ι 0 1 (elt 13228325527750462454) (elt 15666807891620373542) uAwH uBZz xgcd9_17 xgcd9_16
 have nz:ι (elt 1764378676776814964)≠0:=(_root_.map_ne_zero ι).mpr (by decide +kernel)
 change ι (elt 1764378676776814964)*x+0=0 at xgcd9_18
 exact (mul_eq_zero.mp (by simpa using xgcd9_18:ι (elt 1764378676776814964)*x=0)).resolve_left nz
end ProximityPrize.SubmissionBinaryLower.ucw
namespace ProximityPrize.SubmissionBinaryLower.ucG
open Polynomial ucw
local notation "Ix" => Fin 2 ⊕ Fin 3
private def utZ:Ix→List BF64:=
 Sum.elim ![[elt 14943414790241983043,elt 9678200114328713996,elt 12165346537347089041,elt 13517365985709969938,elt 7594455597225043027],[elt 8078993282897727215,elt 10304786536638588792,elt 4714285595706218962,elt 9281303366966958590,elt 12388728238473782000]] ![[elt 14925935544483551346,elt 17416631816040880364,elt 16526701197067976076,elt 298331657196516569,elt 11144918135274077190],[elt 14086827018131592007,elt 16607943474620175258,elt 13396899446897285682,elt 15871985637246531712,elt 1255416619765575848],[elt 15192246823412035097,elt 1517506637905838187,elt 3625338510154865795,elt 8633734311472575656,elt 18313121798313150136]]
private def uAa5:List BF64:=[elt 15106501456131604877,elt 16495366075478174036,elt 6968005807143142718,elt 6599959795977431681,elt 6318006798845402184,elt 9920348466408400594,elt 12386826283731707369,elt 2627256842609167987,elt 16505615542411941983,elt 2605943247650469149,elt 6281003321732852859]
private theorem uvY:labels 1 2 low9 high9 (Sum.inl 0)=uAa5:=by
 decide +kernel
private def uAa6:List BF64:=[0,elt 9158326827523393227,elt 6482736654892209697,elt 15876300802673912100,elt 13381561737605908189,elt 16992344487832168176,elt 9497451841950448962,elt 13830569347276752923,elt 2927571725181025902,elt 6465835359994121592,elt 3017810787958839846,elt 12666161745327777090]
private theorem uvZ:labels 1 2 low9 high9 (Sum.inl 1)=uAa6:=by
 decide +kernel
private def uAa7:List BF64:=[elt 12238678262416052052,elt 4434217453538490520,elt 14863800344385871798,elt 831718630394178969,elt 15588305590881227224,elt 14402229958428825785,elt 6916148002011163310,elt 13931752214822562026,elt 868989363384747198,elt 6105703808822424813,1]
private theorem uva:labels 1 2 low9 high9 (Sum.inr 0)=uAa7:=by
 decide +kernel
private def uAa8:List BF64:=[0,elt 13441323501902239633,elt 2322049297448366215,elt 7356811269969866638,elt 495541006127658561,elt 7549703835726118081,elt 7048459002220392391,elt 17888673349677367955,elt 7210186885956321138,elt 6279147176467313812,elt 18061388202325500989,1]
private theorem uvb:labels 1 2 low9 high9 (Sum.inr 1)=uAa8:=by
 decide +kernel
private def uAa9:List BF64:=[0,0,elt 17414174628332667191,elt 3175425424908977877,elt 15607252919758498888,elt 1556635814323292854,elt 14975067897373785197,elt 14708047315811519506,elt 42203700401925416,elt 11358436996113392820,elt 17277542053276244951,elt 1584895018686421264,1]
private theorem uvc:labels 1 2 low9 high9 (Sum.inr 2)=uAa9:=by
 decide +kernel
private theorem uDJE: ∀ t:Ix,
  dot 3 (utZ (Sum.inl 0)) (labels 1 2 low9 high9 t)=if (Sum.inl 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem uDJF: ∀ t:Ix,
  dot 3 (utZ (Sum.inl 1)) (labels 1 2 low9 high9 t)=if (Sum.inl 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem uDJG: ∀ t:Ix,
  dot 3 (utZ (Sum.inr 0)) (labels 1 2 low9 high9 t)=if (Sum.inr 0)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem uDJH: ∀ t:Ix,
  dot 3 (utZ (Sum.inr 1)) (labels 1 2 low9 high9 t)=if (Sum.inr 1)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
private theorem uDJI: ∀ t:Ix,
  dot 3 (utZ (Sum.inr 2)) (labels 1 2 low9 high9 t)=if (Sum.inr 2)=t then 1 else 0:=by
 rintro (t|t)<;>fin_cases t
 ·erw[uvY];decide +kernel
 ·erw[uvZ];decide +kernel
 ·erw[uva];decide +kernel
 ·erw[uvb];decide +kernel
 ·erw[uvc];decide +kernel
variable {F:Type} [Field F] [CharP F 2] {S:Source F} {p:F[X]}
theorem rank91 (η:BF64 →+* F)
  (f:Frame S 2048 1024 (linear η high9) (linear η low9) p)
  (e0:S.e.natDegree=0) (dp:p.natDegree≤1):Cut S 256:=by
 have t:=f.top
 have d:=f.jd
 apply u1d η low9 high9 1 2 8 4 3 11 f e0 (by omega)
  (by omega) (by omega) (by omega) (by decide) utZ
 ·rintro (i|i)<;>fin_cases i<;>decide
 rintro (i|i)<;>fin_cases i
 ·exact uDJE
 ·exact uDJF
 ·exact uDJG
 ·exact uDJH
 ·exact uDJI
end ProximityPrize.SubmissionBinaryLower.ucG
end
end UnitGroupOfTerminalJetRank9144
