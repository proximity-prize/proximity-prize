import ProximityPrize.SubmissionLower.Order2_6978UpperDegen

set_option Elab.async false
set_option maxHeartbeats 1200000

/-!
# Order-2 One-Shot Seed 1..30 Rescue on `[2491, 2799]` (`69.78`, `A = 179623`, `H = 33969`)

Combines Case A (`jacDet G ≠ 0`, `Koala6978.Order2Upper.caseA_zero_card_le_30`) and
Case B (`jacDet G = 0`, `Koala6978.Order2Upper.caseB_zero_card_le_30`) into a single
uniform one-shot zero-set bound for every prime linear seed `G` with `jetDegree G = 2`,
`seedDegree G ≤ s` (`1 ≤ s ≤ 30`), and `2491 ≤ M.overhead.toNat ≤ 2799` (`U = 1709`, `d = 133870`).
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
for `s = 1..30` across `[2491, 2799]`, computed from `max (Case A) (tight Case B)` at
`d = 133870, a = 179623, n = 262144, U = 1709`. -/
def seedCap : ℕ → ℕ
  | 1  => 599733873513084
  | 2  => 1355201461644717
  | 3  => 2266402764394899
  | 4  => 3333337781763629
  | 5  => 4556006513750908
  | 6  => 5934408960356734
  | 7  => 7468545121581110
  | 8  => 9158414997424034
  | 9  => 11004018587885506
  | 10 => 13005355892965527
  | 11 => 15162426912664096
  | 12 => 17475231646981214
  | 13 => 19943770095916880
  | 14 => 22568042259471095
  | 15 => 25348048137643858
  | 16 => 28283787730435169
  | 17 => 31375261037845029
  | 18 => 34622468059873438
  | 19 => 38025408796520395
  | 20 => 41584083247785900
  | 21 => 45298491413669954
  | 22 => 49168633294172556
  | 23 => 53194508889293707
  | 24 => 57376118199033406
  | 25 => 61713461223391654
  | 26 => 66206537962368450
  | 27 => 70855348415963795
  | 28 => 75659892584177688
  | 29 => 80620170467010129
  | 30 => 85736182064461119
  | _  => 0

private theorem cap_nat_of_rat_lt {n k : ℕ} {q : ℚ}
    (hcap : (n : ℚ) ≤ q) (hround : q < (k : ℚ) + 1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast hcap.trans_lt hround

private theorem caseA_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((3 * ((p + 1) * s) : ℕ) : ℚ) +
      (((318 * s ^ 2 + 2 * (1709 + 96 * s) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133870 179623 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((3 * ((2130706433 + 1) * s) : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

private theorem caseB_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((9 * ((p + 1) * s) + 3 * s : ℕ) : ℚ) +
      (((16 * s ^ 3 + 14 * s ^ 2 + 2 * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133870 179623 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((9 * ((2130706433 + 1) * s) + 3 * s : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

/-- **MAIN ONE-SHOT RESCUE THEOREM (SEEDS 1..30 ON `[2491, 2799]`):**
For any prime linear seed `G` with `jetDegree G = 2`, `seedDegree G ≤ s` (`1 ≤ s ≤ 30`),
and any family `F` at overhead `2491 ≤ M.overhead.toNat ≤ 2799` with CRT pole data `Crt`,
any subset `T ⊆ Γ` on which `jetAt G` vanishes satisfies `T.card ≤ seedCap s`. -/
theorem seed_zero_card_le_30 {u del} {M : P1.ModelAt 33969 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179623 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2491 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2799)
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
