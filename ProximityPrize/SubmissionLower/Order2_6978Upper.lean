import ProximityPrize.SubmissionLower.Order2_6978UpperDegen

set_option Elab.async false
set_option maxHeartbeats 1200000

/-!
# Order-2 One-Shot Seed 1..30 Rescue on `[2429, 2733]` (`69.78`, `A = 179662`, `H = 33911`)

Combines Case A (`jacDet G ≠ 0`, `Koala6978.Order2Upper.caseA_zero_card_le_30`) and
Case B (`jacDet G = 0`, `Koala6978.Order2Upper.caseB_zero_card_le_30`) into a single
uniform one-shot zero-set bound for every prime linear seed `G` with `jetDegree G = 2`,
`seedDegree G ≤ s` (`1 ≤ s ≤ 30`), and `2429 ≤ M.overhead.toNat ≤ 2733` (`U = 1650`, `d = 133804`).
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
for `s = 1..30` across `[2429, 2733]`, computed from `max (Case A) (tight Case B)` at
`d = 133804, a = 179662, n = 262144, U = 1650`. -/
def seedCap : ℕ → ℕ
  | 1  =>   580956573118268
  | 2  =>  1317443115952796
  | 3  =>  2209459628503583
  | 4  =>  3257006110770628
  | 5  =>  4460082562753932
  | 6  =>  5818688984453496
  | 7  =>  7332825375869318
  | 8  =>  9002491737001398
  | 9  => 10827688067849738
  | 10 => 12808414368414337
  | 11 => 14944670638695194
  | 12 => 17236456878692310
  | 13 => 19683773088405685
  | 14 => 22286619267835319
  | 15 => 25044995416981212
  | 16 => 27958901535843364
  | 17 => 31028337624421774
  | 18 => 34253303682716444
  | 19 => 37633799710727372
  | 20 => 41169825708454559
  | 21 => 44861381675898005
  | 22 => 48708467613057710
  | 23 => 52711083519933673
  | 24 => 56869229396525896
  | 25 => 61182905242834377
  | 26 => 65652111058859117
  | 27 => 70276846844600116
  | 28 => 75057112600057374
  | 29 => 79992908325230891
  | 30 => 85084234020120666
  | _  => 0

private theorem cap_nat_of_rat_lt {n k : ℕ} {q : ℚ}
    (hcap : (n : ℚ) ≤ q) (hround : q < (k : ℚ) + 1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast hcap.trans_lt hround

private theorem caseA_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((3 * ((p + 1) * s) : ℕ) : ℚ) +
      (((318 * s ^ 2 + 2 * (1650 + 96 * s) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133804 179662 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((3 * ((2130706433 + 1) * s) : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

private theorem caseB_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((9 * ((p + 1) * s) + 3 * s : ℕ) : ℚ) +
      (((16 * s ^ 3 + 14 * s ^ 2 + 2 * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133804 179662 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((9 * ((2130706433 + 1) * s) + 3 * s : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

/-- **MAIN ONE-SHOT RESCUE THEOREM (SEEDS 1..30 ON `[2429, 2733]`):**
For any prime linear seed `G` with `jetDegree G = 2`, `seedDegree G ≤ s` (`1 ≤ s ≤ 30`),
and any family `F` at overhead `2429 ≤ M.overhead.toNat ≤ 2733` with CRT pole data `Crt`,
any subset `T ⊆ Γ` on which `jetAt G` vanishes satisfies `T.card ≤ seedCap s`. -/
theorem seed_zero_card_le_30 {u del} {M : P1.ModelAt 33911 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179662 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2429 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2733)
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
