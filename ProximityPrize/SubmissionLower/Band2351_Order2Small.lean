import ProximityPrize.SubmissionLower.Order2_6977SmallDegen
import ProximityPrize.SubmissionLower.Band2351_Order2SmallSubst

set_option Elab.async false
set_option maxHeartbeats 1200000

/-!
# Compact Order-2 Bank (`m = 78, B = 107, J = 29, U = 1790`) for `2 ≤ a ≤ 7, 1 ≤ s ≤ 30` on `[2371, 2428]`

Combines `caseA_zero_card_le_78` (`jacDet G ≠ 0`) and `caseB_zero_card_le_gen` (`jacDet G = 0`)
into a single uniform one-shot bound `T.card ≤ smallCap a s` for every prime linear seed `G`
with `jetDegree G = a` (`2 ≤ a ≤ 7`), `seedDegree G ≤ s` (`1 ≤ s ≤ 30`), and
`2371 ≤ M.overhead.toNat ≤ 2428`.
-/

namespace Koala6976.Band2351.Order2Small

open K1 (K I p)
open K1_14 (Jet jetAt)
open K1_14_1 (PoleData CRTLift MarkResidues nodeL)
open K1_14_2_2_2_1 (jetDegree seedDegree)
open Research6966
open Research6969
open Koala6971.Order2 (jacDet)

/-- Exact integer cap on `{γ ∈ Γ | jetAt G (M.label γ) (F.scalar γ) = 0}.card`
for `2 ≤ a ≤ 7`, `1 ≤ s ≤ 30` across `[2371, 2428]` using the compact `(78, 107, 29, 1790)`
Order-2 bank. -/
def smallCap (a s : ℕ) : ℕ :=
  match a with
  | 2 => match s with
    |  1 => 579221809867278
    |  2 => 1230086616898353
    |  3 => 1952594421093223
    |  4 => 2746745222451889
    |  5 => 3612539020974351
    |  6 => 4549975816660609
    |  7 => 5559055609510663
    |  8 => 6639778399524513
    |  9 => 7792144186702158
    | 10 => 9016152971043600
    | 11 => 10311804752548837
    | 12 => 11679099531217870
    | 13 => 13118037307050699
    | 14 => 14628618080047324
    | 15 => 16210841850207745
    | 16 => 17864708617531961
    | 17 => 19590218382019974
    | 18 => 21387371143671782
    | 19 => 23256166902487386
    | 20 => 25196605658466786
    | 21 => 27208687411609982
    | 22 => 29292412161916973
    | 23 => 31447779909387761
    | 24 => 33674790654022344
    | 25 => 35973444395820724
    | 26 => 38343741134782899
    | 27 => 40785680870908870
    | 28 => 43299263604198636
    | 29 => 45884489334652199
    | 30 => 48541358062269558
    | _  => 0
  | 3 => match s with
    |  1 => 1142200385857517
    |  2 => 2395204559701413
    |  3 => 3759012521531688
    |  4 => 5233624271348343
    |  5 => 6819039809151377
    |  6 => 8515259134940790
    |  7 => 10322282248716582
    |  8 => 12240109150478753
    |  9 => 14268739840227304
    | 10 => 16408174317962234
    | 11 => 18658412583683543
    | 12 => 21019454637391231
    | 13 => 23491300479085298
    | 14 => 26073950108765745
    | 15 => 28767403526432570
    | 16 => 31571660732085775
    | 17 => 34486721725725359
    | 18 => 37512586507351322
    | 19 => 40649255076963665
    | 20 => 43896727434562387
    | 21 => 47255003580147487
    | 22 => 50724083513718967
    | 23 => 54303967235276826
    | 24 => 57994654744821065
    | 25 => 61796146042351682
    | 26 => 65708441127868679
    | 27 => 69723777724236911
    | 28 => 73865442662861810
    | 29 => 78110149112337944
    | 30 => 82465659349800458
    | _  => 0
  | 4 => match s with
    |  1 => 1705178961847755
    |  2 => 3560322502504473
    |  3 => 5565430621970154
    |  4 => 7720503320244797
    |  5 => 10025540597328402
    |  6 => 12480542453220970
    |  7 => 15085508887922501
    |  8 => 17840439901432994
    |  9 => 20745335493752449
    | 10 => 23800195664880868
    | 11 => 27005020414818248
    | 12 => 30359809743564591
    | 13 => 33864563651119897
    | 14 => 37519282137484165
    | 15 => 41323965202657396
    | 16 => 45278612846639589
    | 17 => 49383225069430745
    | 18 => 53637801871030863
    | 19 => 58042343251439944
    | 20 => 62596849210657987
    | 21 => 67301319748684993
    | 22 => 72155754865520961
    | 23 => 77160154561165892
    | 24 => 82314518835619785
    | 25 => 87618847688882641
    | 26 => 93073141120954460
    | 27 => 98677399131835240
    | 28 => 104431621721524984
    | 29 => 110335808890023690
    | 30 => 116389960637331358
    | _  => 0
  | 5 => match s with
    |  1 => 2268157537837993
    |  2 => 4725440445307533
    |  3 => 7371848722408619
    |  4 => 10207382369141250
    |  5 => 13232041385505427
    |  6 => 16445825771501151
    |  7 => 19848735527128420
    |  8 => 23440770652387234
    |  9 => 27221931147277595
    | 10 => 31192217011799502
    | 11 => 35351628245952954
    | 12 => 39700164849737952
    | 13 => 44237826824284496
    | 14 => 48964614166202586
    | 15 => 53880526878882222
    | 16 => 58985564961193403
    | 17 => 64279728413136131
    | 18 => 69763017234710404
    | 19 => 75435431425916223
    | 20 => 81296970986753588
    | 21 => 87347635917222499
    | 22 => 93587426217322955
    | 23 => 100016341887054958
    | 24 => 106634382926418506
    | 25 => 113441549335413600
    | 26 => 120437841114040240
    | 27 => 127623258262298426
    | 28 => 134997800780188158
    | 29 => 142561468667709435
    | 30 => 150314261924862258
    | _  => 0
  | 6 => match s with
    |  1 => 2831136113828232
    |  2 => 5890558388110593
    |  3 => 9178266822847084
    |  4 => 12694261418037704
    |  5 => 16438542173682453
    |  6 => 20411109089781331
    |  7 => 24611962166334338
    |  8 => 29041101403341475
    |  9 => 33698526800802741
    | 10 => 38584238358718135
    | 11 => 43698236077087659
    | 12 => 49040519955911313
    | 13 => 54611089995189095
    | 14 => 60409946194921007
    | 15 => 66437088555107047
    | 16 => 72692517075747217
    | 17 => 79176231756841516
    | 18 => 85888232598389945
    | 19 => 92828519600392502
    | 20 => 99997092762849189
    | 21 => 107393952085760004
    | 22 => 115019097569124949
    | 23 => 122872529212944023
    | 24 => 130954247017217227
    | 25 => 139264250981944559
    | 26 => 147802541107126021
    | 27 => 156569117392761611
    | 28 => 165563979838851331
    | 29 => 174787128445395180
    | 30 => 184238563212393159
    | _  => 0
  | 7 => match s with
    |  1 => 3394114689818470
    |  2 => 7055676330913653
    |  3 => 10984684923285549
    |  4 => 15181140466934157
    |  5 => 19645042961859478
    |  6 => 24376392408061511
    |  7 => 29375188805540257
    |  8 => 34641432154295715
    |  9 => 40175122454327886
    | 10 => 45976259705636769
    | 11 => 52044843908222365
    | 12 => 58380875062084673
    | 13 => 64984353167223694
    | 14 => 71855278223639427
    | 15 => 78993650231331873
    | 16 => 86399469190301031
    | 17 => 94072735100546902
    | 18 => 102013447962069485
    | 19 => 110221607774868781
    | 20 => 118697214538944789
    | 21 => 127440268254297510
    | 22 => 136450768920926943
    | 23 => 145728716538833089
    | 24 => 155274111108015947
    | 25 => 165086952628475518
    | 26 => 175167241100211801
    | 27 => 185514976523224797
    | 28 => 196130158897514505
    | 29 => 207012788223080926
    | 30 => 218162864499924059
    | _  => 0
  | _ => 0

private def checkCaseA (a s : ℕ) : Bool :=
  Nat.blt
    (((2 * a - 1) * (2130706434 * s)) * (179662 * 179662) +
      ((107 + 43 * (a - 1)) * s ^ 2 + 2 * (1790 + 43 * s) * (a - 1) * s) *
        (69991923712 * 69991923712))
    ((smallCap a s + 1) * (179662 * 179662))

private def checkCaseB (a s : ℕ) : Bool :=
  Nat.blt
    (((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179662 * 179662) +
      ((2 * a * s) ^ 2 + a ^ 2) * (69991923712 * 179662) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (69991923712 * 69991923712))
    ((smallCap a s + 1) * (179662 * 179662))

private def checkAllSmall : Bool :=
  (List.range 6).all fun da =>
    (List.range 30).all fun ds =>
      checkCaseA (da + 2) (ds + 1) && checkCaseB (da + 2) (ds + 1)

private theorem checkAllSmall_true : checkAllSmall = true := by decide +kernel

private theorem checkAB_of_bounds {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7)
    (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    checkCaseA a s = true ∧ checkCaseB a s = true := by
  have hall := checkAllSmall_true
  unfold checkAllSmall at hall
  rw [List.all_eq_true] at hall
  have h1 := hall (a - 2) (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at h1
  have h2 := h1 (s - 1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel ha2, Nat.sub_add_cancel hs1, Bool.and_eq_true] at h2
  exact h2

private theorem cap_nat_of_rat_lt {n k : ℕ} {q : ℚ}
    (hcap : (n : ℚ) ≤ q) (hround : q < (k : ℚ) + 1) : n ≤ k := by
  apply Nat.le_of_lt_succ
  exact_mod_cast hcap.trans_lt hround

private theorem price_eq_133499 :
    MarkedAdaptive.price (Fintype.card I) 133499 179662 = (69991923712 : ℚ) / 179662 := by
  rw [MarkedAdaptive.price, show Fintype.card I = 262144 from by change Fintype.card (Fin (2 ^ 18)) = _; rw [Fintype.card_fin]; norm_num]
  norm_num

private theorem caseA_rat_lt_smallCap_succ {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7)
    (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    (((2 * a - 1) * ((p + 1) * s) : ℕ) : ℚ) +
      ((((107 + 43 * (a - 1)) * s ^ 2 + 2 * (1790 + 43 * s) * (a - 1) * s : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133499 179662 ^ 2 <
      (smallCap a s : ℚ) + 1 := by
  rw [price_eq_133499]
  have hnat : ((2 * a - 1) * (2130706434 * s)) * (179662 * 179662) +
      ((107 + 43 * (a - 1)) * s ^ 2 + 2 * (1790 + 43 * s) * (a - 1) * s) *
        (69991923712 * 69991923712) <
      (smallCap a s + 1) * (179662 * 179662) :=
    Nat.blt_eq.mp (checkAB_of_bounds ha2 ha7 hs1 hs30).1
  have hrat : ((((2 * a - 1) * (2130706434 * s)) * (179662 * 179662) +
      ((107 + 43 * (a - 1)) * s ^ 2 + 2 * (1790 + 43 * s) * (a - 1) * s) *
        (69991923712 * 69991923712) : ℕ) : ℚ) <
      (((smallCap a s + 1) * (179662 * 179662) : ℕ) : ℚ) := by exact_mod_cast hnat
  have hp : p + 1 = 2130706434 := rfl
  rw [hp]
  have hd : (0 : ℚ) < (179662 : ℚ) * 179662 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith

private theorem caseB_rat_lt_smallCap_succ {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7)
    (hs1 : 1 ≤ s) (hs30 : s ≤ 30) :
    (((2 * a - 1) * ((p + 1) * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2 : ℕ) : ℚ) +
      ((((2 * a * s) ^ 2 + a ^ 2 : ℕ) : ℚ)) *
        MarkedAdaptive.price (Fintype.card I) 133499 179662 +
      ((((((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3 : ℕ) : ℚ))) *
        MarkedAdaptive.price (Fintype.card I) 133499 179662 ^ 2 <
      (smallCap a s : ℚ) + 1 := by
  rw [price_eq_133499]
  have hnat : ((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179662 * 179662) +
      ((2 * a * s) ^ 2 + a ^ 2) * (69991923712 * 179662) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (69991923712 * 69991923712) <
      (smallCap a s + 1) * (179662 * 179662) :=
    Nat.blt_eq.mp (checkAB_of_bounds ha2 ha7 hs1 hs30).2
  have hrat : ((((2 * a - 1) * (2130706434 * s) + (2 * a - 1) * s + 2 * (2 * a * s) ^ 2 + 2 * a ^ 2) *
        (179662 * 179662) +
      ((2 * a * s) ^ 2 + a ^ 2) * (69991923712 * 179662) +
      (((a - 1) * (3 * a + 6) + a) * s ^ 2 + 2 * (a - 1) * s + a ^ 3) *
        (69991923712 * 69991923712) : ℕ) : ℚ) <
      (((smallCap a s + 1) * (179662 * 179662) : ℕ) : ℚ) := by exact_mod_cast hnat
  have hp : p + 1 = 2130706434 := rfl
  rw [hp]
  have hd : (0 : ℚ) < (179662 : ℚ) * 179662 := by norm_num
  rw [← mul_lt_mul_iff_left₀ hd]
  push_cast at hrat ⊢
  linarith

/-- **MAIN COMPACT ORDER-2 THEOREM (`2 ≤ a ≤ 7, 1 ≤ s ≤ 30` ON `[2371, 2428]`):** -/
theorem seed_zero_card_le_78 {u del} {M : P1.ModelAt 33911 u del} {Γ T : Finset K}
    (F : P1.FamilyAt 179662 M Γ) (sub : T ⊆ Γ)
    {D : PoleData M.overhead.toNat} (Crt : CRTLift D)
    (hlo : 2371 ≤ M.overhead.toNat) (hhi : M.overhead.toNat ≤ 2428)
    (hnoPole : ∀ j i, (D.block j).eval (nodeL i) ≠ 0)
    (hres : ∀ γ ∈ Γ, MarkResidues D (M.label γ) (F.scalar γ))
    {G : Jet} {a s : ℕ} (ha2 : 2 ≤ a) (ha7 : a ≤ 7) (hs1 : 1 ≤ s) (hs30 : s ≤ 30)
    (hprime : Prime G) (hslope : G.natDegree = 1) (hjet : jetDegree G = a)
    (hseed : seedDegree G ≤ s)
    (hzeros : ∀ γ ∈ T, jetAt G (M.label γ) (F.scalar γ) = 0) :
    T.card ≤ smallCap a s := by
  by_cases hJ : jacDet G = 0
  · exact cap_nat_of_rat_lt
      (Koala6977.Order2Small.caseB_zero_card_le_gen F sub hhi ha2 ha7 hs1 hs30 hprime hslope hjet hseed hJ hzeros)
      (caseB_rat_lt_smallCap_succ ha2 ha7 hs1 hs30)
  · exact cap_nat_of_rat_lt
      (caseA_zero_card_le_78 F sub Crt hlo hhi hnoPole (fun γ hγ => hres γ (sub hγ))
        ha2 ha7 hs1 hs30 hprime hslope hjet hseed hJ hzeros)
      (caseA_rat_lt_smallCap_succ ha2 ha7 hs1 hs30)

end Koala6976.Band2351.Order2Small
