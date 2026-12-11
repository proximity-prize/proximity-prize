import ProximityPrize.SubmissionLower.Band74U_O2SmallDegen

namespace Band74U

set_option Elab.async false
set_option maxHeartbeats 1200000

/-!
# Compact ExactPeelRankD2 Order-2 Bank (m = 60, B = 82, J = 23, U = 1040) on [2291, 2645]
Combines `caseA_zero_card_le_60` (`jacDet G != 0`) and `caseB_zero_card_le_gen` (`jacDet G = 0`)
into a single uniform one-shot bound `T.card <= smallCap a s` for `2 <= a <= 7, 1 <= s <= 35`.
-/

namespace Koala6974.Band74U.Order2Small

open K1 (K I p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6966
open Research6969
open Koala6971.Order2 (jacDet)

abbrev smallCap (a s : ℕ) : ℕ := Koala6974.Order2Small.smallCap60_6974 a s

private def checkCaseA (a s : ℕ) : Bool :=
  Nat.blt
    (((2 * a - 1) * (2130706434 * s)) * (179691 * 179691) +
      ((82 + 34 * (a - 1)) * s ^ 2 + 2 * (1040 + 34 * s) * (a - 1) * s) *
        (70105694208 * 70105694208))
    ((smallCap a s + 1) * (179691 * 179691))

private def checkCaseB (a s : ℕ) : Bool :=
  Nat.blt
    (((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179691 * 179691) +
      ((2 * a * s) ^ 2 + a ^ 2) * (70105694208 * 179691) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (70105694208 * 70105694208))
    ((smallCap a s + 1) * (179691 * 179691))

private def checkAll : Bool :=
  (List.range 6).all fun da =>
    (List.range 35).all fun ds =>
      checkCaseA (da + 2) (ds + 1) && checkCaseB (da + 2) (ds + 1)

private theorem checkAll_ok : checkAll = true := by decide +kernel

private theorem checkCaseA_ok {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7)
    (hs1 : 1 ≤ s) (hs35 : s ≤ 35) : checkCaseA a s = true := by
  have hall := checkAll_ok
  unfold checkAll at hall
  rw [List.all_eq_true] at hall
  have ha_mem : a - 2 ∈ List.range 6 := List.mem_range.mpr (by omega)
  have h1 := hall (a - 2) ha_mem
  rw [List.all_eq_true] at h1
  have hs_mem : s - 1 ∈ List.range 35 := List.mem_range.mpr (by omega)
  have h2 := h1 (s - 1) hs_mem
  rw [Bool.and_eq_true] at h2
  have hae : a - 2 + 2 = a := by omega
  have hse : s - 1 + 1 = s := by omega
  rw [hae, hse] at h2
  exact h2.1

private theorem checkCaseB_ok {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7)
    (hs1 : 1 ≤ s) (hs35 : s ≤ 35) : checkCaseB a s = true := by
  have hall := checkAll_ok
  unfold checkAll at hall
  rw [List.all_eq_true] at hall
  have ha_mem : a - 2 ∈ List.range 6 := List.mem_range.mpr (by omega)
  have h1 := hall (a - 2) ha_mem
  rw [List.all_eq_true] at h1
  have hs_mem : s - 1 ∈ List.range 35 := List.mem_range.mpr (by omega)
  have h2 := h1 (s - 1) hs_mem
  rw [Bool.and_eq_true] at h2
  have hae : a - 2 + 2 = a := by omega
  have hse : s - 1 + 1 = s := by omega
  rw [hae, hse] at h2
  exact h2.2

private theorem price_eq_133716 :
    MarkedAdaptive.price (Fintype.card I) 133716 179691 = 70105694208 / 179691 := by
  rw [show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  unfold MarkedAdaptive.price
  norm_num

private theorem cap_nat_of_rat_lt {n cap : ℕ} {rhs : ℚ}
    (h1 : (n : ℚ) ≤ rhs) (h2 : rhs < (cap + 1 : ℕ)) : n ≤ cap := by
  have hlt : (n : ℚ) < ((cap + 1 : ℕ) : ℚ) := h1.trans_lt h2
  have hltN : n < cap + 1 := by exact_mod_cast hlt
  omega

private theorem caseA_rat_lt_smallCap_succ {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7)
    (hs1 : 1 ≤ s) (hs35 : s ≤ 35) :
    (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      ((((82 + 34 * (a - 1)) * s ^ 2 + 2 * (1040 + 34 * s) * (a - 1) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133716 179691 ^ 2 <
      ((smallCap a s + 1 : ℕ) : ℚ) := by
  have hblt := checkCaseA_ok ha2 ha7 hs1 hs35
  unfold checkCaseA at hblt
  have hnat : ((2 * a - 1) * (2130706434 * s)) * (179691 * 179691) +
      ((82 + 34 * (a - 1)) * s ^ 2 + 2 * (1040 + 34 * s) * (a - 1) * s) *
        (70105694208 * 70105694208) <
      (smallCap a s + 1) * (179691 * 179691) := by
    simpa [Nat.blt_eq] using hblt
  have hrat : ((((2 * a - 1) * (2130706434 * s)) * (179691 * 179691) +
      ((82 + 34 * (a - 1)) * s ^ 2 + 2 * (1040 + 34 * s) * (a - 1) * s) *
        (70105694208 * 70105694208) : ℕ) : ℚ) <
      (((smallCap a s + 1) * (179691 * 179691) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [price_eq_133716]
  have hp : p + 1 = 2130706434 := by decide
  rw [hp]
  have hd : (0 : ℚ) < (179691 : ℚ) * 179691 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith

private theorem caseB_rat_lt_smallCap_succ {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7)
    (hs1 : 1 ≤ s) (hs35 : s ≤ 35) :
    (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) +
      ((((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133716 179691 +
      (((((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133716 179691 ^ 2 <
      ((smallCap a s + 1 : ℕ) : ℚ) := by
  have hblt := checkCaseB_ok ha2 ha7 hs1 hs35
  unfold checkCaseB at hblt
  have hnat : ((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179691 * 179691) +
      ((2 * a * s) ^ 2 + a ^ 2) * (70105694208 * 179691) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (70105694208 * 70105694208) <
      (smallCap a s + 1) * (179691 * 179691) := by
    simpa [Nat.blt_eq] using hblt
  have hrat : ((((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179691 * 179691) +
      ((2 * a * s) ^ 2 + a ^ 2) * (70105694208 * 179691) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (70105694208 * 70105694208) : ℕ) : ℚ) <
      (((smallCap a s + 1) * (179691 * 179691) : ℕ) : ℚ) := by exact_mod_cast hnat
  rw [price_eq_133716]
  have hp : p + 1 = 2130706434 := by decide
  rw [hp]
  have hd : (0 : ℚ) < (179691 : ℚ) * 179691 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith

theorem seed_zero_card_le_60 {u del} {M : P1.ModelAt 33833 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179691 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2291 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2645)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs35 : s ≤ 35)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ smallCap a s := by
  by_cases hJ : jacDet G = 0
  · exact cap_nat_of_rat_lt
      (caseB_zero_card_le_gen F sub hhi ha2 ha7 hs1 hs35 hprime hslope hjet hseed hJ hzeros)
      (caseB_rat_lt_smallCap_succ ha2 ha7 hs1 hs35)
  · exact cap_nat_of_rat_lt
      (caseA_zero_card_le_60 F sub Crt hlo hhi hnoPole (fun γ hγ => hres γ (sub hγ))
        ha2 ha7 hs1 hs35 hprime hslope hjet hseed hJ hzeros)
      (caseA_rat_lt_smallCap_succ ha2 ha7 hs1 hs35)

end Koala6974.Band74U.Order2Small

end Band74U
