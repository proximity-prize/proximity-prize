import ProximityPrize.SubmissionLower.Order2_6978UpperDegen

set_option Elab.async false
set_option maxHeartbeats 1200000

/-!
# Order-2 One-Shot Seed 1..30 Rescue on `[2467, 2775]` (`69.78`, `A = 179633`, `H = 33949`)

Combines Case A (`jacDet G ≠ 0`, `Koala6978.Order2Upper.caseA_zero_card_le_30`) and
Case B (`jacDet G = 0`, `Koala6978.Order2Upper.caseB_zero_card_le_30`) into a single
uniform one-shot zero-set bound for every prime linear seed `G` with `jetDegree G = 2`,
`seedDegree G ≤ s` (`1 ≤ s ≤ 30`), and `2467 ≤ M.overhead.toNat ≤ 2775` (`U = 1684`, `d = 133846`).
-/

namespace Koala6978.Order2Upper

noncomputable section

open K1 (K I p)
open K1_14 (L FX Jet jetAt)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open Research6966
open Research6969
open Koala6971.Order2 (jacDet)
open scoped Classical BigOperators

/-- Exact one-shot integer cap on `{γ ∈ Γ | jetAt G (M.label γ) (F.scalar γ) = 0}.card`
for `s = 1..30` across `[2467, 2775]`, computed from `max (Case A) (tight Case B)` at
`d = 133846, a = 179633, n = 262144, U = 1684`. -/
def seedCap : ℕ → ℕ
  | 1  =>   591821690674001
  | 2  =>  1339303929188588
  | 3  =>  2242446715543762
  | 4  =>  3301250049739522
  | 5  =>  4515713931775868
  | 6  =>  5885838361652800
  | 7  =>  7411623339370319
  | 8  =>  9093068864928423
  | 9  => 10930174938327114
  | 10 => 12922941559566391
  | 11 => 15071368728646254
  | 12 => 17375456445566704
  | 13 => 19835204710327739
  | 14 => 22450613522929361
  | 15 => 25221682883371569
  | 16 => 28148412791654363
  | 17 => 31230803247777744
  | 18 => 34468854251741710
  | 19 => 37862565803546263
  | 20 => 41411937903191402
  | 21 => 45116970550677127
  | 22 => 48977663746003439
  | 23 => 52994017489170336
  | 24 => 57166031780177820
  | 25 => 61493706619025890
  | 26 => 65977042005714546
  | 27 => 70616037940243788
  | 28 => 75410694422613617
  | 29 => 80361011452824032
  | 30 => 85466989030875033
  | _  => 0

private theorem cap_nat_of_rat_lt {n k : ℕ} {q : ℚ}
    (hcap : (n : ℚ) ≤ q) (hround : q < (k : ℚ) + 1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast hcap.trans_lt hround

private theorem caseA_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((3 * ((p + 1) * s) : ℕ) : ℚ) +
      (((318 * s ^ 2 + 2 * (1684 + 96 * s) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133846 179633 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((3 * ((2130706433 + 1) * s) : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

private theorem caseB_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((9 * ((p + 1) * s) + 3 * s : ℕ) : ℚ) +
      (((16 * s ^ 3 + 14 * s ^ 2 + 2 * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133846 179633 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((9 * ((2130706433 + 1) * s) + 3 * s : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

/-- **MAIN ONE-SHOT RESCUE THEOREM (SEEDS 1..30 ON `[2467, 2775]`):**
For any prime linear seed `G` with `jetDegree G = 2`, `seedDegree G ≤ s` (`1 ≤ s ≤ 30`),
and any family `F` at overhead `2467 ≤ M.overhead.toNat ≤ 2775` with CRT pole data `Crt`,
any subset `T ⊆ Γ` on which `jetAt G` vanishes satisfies `T.card ≤ seedCap s`. -/
theorem seed_zero_card_le_30 {u del} {M : P1.ModelAt 33949 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179633 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2467 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2775)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = 2)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ seedCap s := by
  by_cases hJ : jacDet G = 0
  · exact cap_nat_of_rat_lt
      (caseB_zero_card_le_30 F sub hhi hs1 hs30 hprime hslope hjet hseed hJ hzeros)
      (caseB_rat_lt_seedCap_succ hs1 hs30)
  · exact cap_nat_of_rat_lt
      (caseA_zero_card_le_30 F sub Crt hlo hhi hnoPole (fun γ hγ => hres γ (sub hγ)) hs1 hs30 hprime hslope hjet hseed hJ hzeros)
      (caseA_rat_lt_seedCap_succ hs1 hs30)

end

end Koala6978.Order2Upper
