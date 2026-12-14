import ProximityPrize.SubmissionLower.Order2_6978UpperDegen

set_option Elab.async false
set_option maxHeartbeats 1200000

/-!
# Order-2 One-Shot Seed 1..30 Rescue on `[2507, 2821]` (`69.78`, `A = 179613`, `H = 33989`)

Combines Case A (`jacDet G ≠ 0`, `Koala6978.Order2Upper.caseA_zero_card_le_30`) and
Case B (`jacDet G = 0`, `Koala6978.Order2Upper.caseB_zero_card_le_30`) into a single
uniform one-shot zero-set bound for every prime linear seed `G` with `jetDegree G = 2`,
`seedDegree G ≤ s` (`1 ≤ s ≤ 30`), and `2507 ≤ M.overhead.toNat ≤ 2821` (`U = 1735`, `d = 133892`).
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
for `s = 1..30` across `[2507, 2821]`, computed from `max (Case A) (tight Case B)` at
`d = 133892, a = 179613, n = 262144, U = 1735`. -/
def seedCap : ℕ → ℕ
  | 1  =>   607940670071402
  | 2  =>  1371683592281283
  | 3  =>  2291228766629643
  | 4  =>  3366576193116480
  | 5  =>  4597725871741795
  | 6  =>  5984677802505589
  | 7  =>  7527431985407861
  | 8  =>  9225988420448611
  | 9  => 11080347107627839
  | 10 => 13090508046945545
  | 11 => 15256471238401729
  | 12 => 17578236681996391
  | 13 => 20055804377729532
  | 14 => 22689174325601150
  | 15 => 25478346525611247
  | 16 => 28423320977759822
  | 17 => 31524097682046875
  | 18 => 34780676638472406
  | 19 => 38193057847036415
  | 20 => 41761241307738903
  | 21 => 45485227020579868
  | 22 => 49365014985559312
  | 23 => 53400605202677234
  | 24 => 57591997671933633
  | 25 => 61939192393328511
  | 26 => 66442189366861868
  | 27 => 71100988592533702
  | 28 => 75915590070344014
  | 29 => 80885993800292805
  | 30 => 86012199782380074
  | _  => 0

private theorem cap_nat_of_rat_lt {n k : ℕ} {q : ℚ}
    (hcap : (n : ℚ) ≤ q) (hround : q < (k : ℚ) + 1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast hcap.trans_lt hround

private theorem caseA_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((3 * ((p + 1) * s) : ℕ) : ℚ) +
      (((318 * s ^ 2 + 2 * (1735 + 96 * s) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133892 179613 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((3 * ((2130706433 + 1) * s) : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

private theorem caseB_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((9 * ((p + 1) * s) + 3 * s : ℕ) : ℚ) +
      (((16 * s ^ 3 + 14 * s ^ 2 + 2 * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133892 179613 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((9 * ((2130706433 + 1) * s) + 3 * s : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

/-- **MAIN ONE-SHOT RESCUE THEOREM (SEEDS 1..30 ON `[2507, 2821]`):**
For any prime linear seed `G` with `jetDegree G = 2`, `seedDegree G ≤ s` (`1 ≤ s ≤ 30`),
and any family `F` at overhead `2507 ≤ M.overhead.toNat ≤ 2821` with CRT pole data `Crt`,
any subset `T ⊆ Γ` on which `jetAt G` vanishes satisfies `T.card ≤ seedCap s`. -/
theorem seed_zero_card_le_30 {u del} {M : P1.ModelAt 33989 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179613 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2507 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2821)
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
