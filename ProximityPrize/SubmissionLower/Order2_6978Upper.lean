import ProximityPrize.SubmissionLower.Order2_6978UpperDegen

set_option Elab.async false
set_option maxHeartbeats 1200000

/-!
# Order-2 One-Shot Seed 1..30 Rescue on `[2447, 2753]` (`69.78`, `A = 179643`, `H = 33929`)

Combines Case A (`jacDet G ≠ 0`, `Koala6978.Order2Upper.caseA_zero_card_le_30`) and
Case B (`jacDet G = 0`, `Koala6978.Order2Upper.caseB_zero_card_le_30`) into a single
uniform one-shot zero-set bound for every prime linear seed `G` with `jetDegree G = 2`,
`seedDegree G ≤ s` (`1 ≤ s ≤ 30`), and `2447 ≤ M.overhead.toNat ≤ 2753` (`U = 1658`, `d = 133824`).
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
for `s = 1..30` across `[2447, 2753]`, computed from `max (Case A) (tight Case B)` at
`d = 133824, a = 179643, n = 262144, U = 1658`. -/
def seedCap : ℕ → ℕ
  | 1  =>   583629147138283
  | 2  =>  1322850351286332
  | 3  =>  2217663612444147
  | 4  =>  3268068930611726
  | 5  =>  4474066305789071
  | 6  =>  5835655737976181
  | 7  =>  7352837227173056
  | 8  =>  9025610773379696
  | 9  => 10853976376596101
  | 10 => 12837934036822271
  | 11 => 14977483754058207
  | 12 => 17272625528303908
  | 13 => 19723359359559374
  | 14 => 22329685247824605
  | 15 => 25091603193099601
  | 16 => 28009113195384363
  | 17 => 31082215254678889
  | 18 => 34310909370983181
  | 19 => 37695195544297238
  | 20 => 41235073774621060
  | 21 => 44930544061954648
  | 22 => 48781606406298000
  | 23 => 52788260807651118
  | 24 => 56950507266014001
  | 25 => 61268345781386649
  | 26 => 65741776353769062
  | 27 => 70370798983161241
  | 28 => 75155413669563184
  | 29 => 80095620412974893
  | 30 => 85191419213396367
  | _  => 0

private theorem cap_nat_of_rat_lt {n k : ℕ} {q : ℚ}
    (hcap : (n : ℚ) ≤ q) (hround : q < (k : ℚ) + 1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast hcap.trans_lt hround

private theorem caseA_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((3 * ((p + 1) * s) : ℕ) : ℚ) +
      (((318 * s ^ 2 + 2 * (1658 + 96 * s) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133824 179643 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((3 * ((2130706433 + 1) * s) : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

private theorem caseB_rat_lt_seedCap_succ {s : ℕ} (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    ((9 * ((p + 1) * s) + 3 * s : ℕ) : ℚ) +
      (((16 * s ^ 3 + 14 * s ^ 2 + 2 * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133824 179643 ^ 2 <
      (seedCap s : ℚ) + 1 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from Fintype.card_fin (2 ^ 18)]
  change ((9 * ((2130706433 + 1) * s) + 3 * s : ℕ) : ℚ) + _ < _
  interval_cases s <;> norm_num [seedCap]

/-- **MAIN ONE-SHOT RESCUE THEOREM (SEEDS 1..30 ON `[2447, 2753]`):**
For any prime linear seed `G` with `jetDegree G = 2`, `seedDegree G ≤ s` (`1 ≤ s ≤ 30`),
and any family `F` at overhead `2447 ≤ M.overhead.toNat ≤ 2753` with CRT pole data `Crt`,
any subset `T ⊆ Γ` on which `jetAt G` vanishes satisfies `T.card ≤ seedCap s`. -/
theorem seed_zero_card_le_30 {u del} {M : P1.ModelAt 33929 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179643 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2447 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2753)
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
