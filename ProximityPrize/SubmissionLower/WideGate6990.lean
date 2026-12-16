import ProximityPrize.SubmissionLower.Avoid6990

/-!
Rank, dual and late-stage supplies at agreement 179526. The source layout
comes from gunjoh001's Apache-2.0 submission
8991a39f-a753-47cb-aeb3-6ecbe7f1583e. The replacement source ranges and
thresholds are the campaign arithmetic in math_6_repair.txt.
-/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false

namespace Koala6978.Band78A1.WideGate6990

open Polynomial
open K1 (I p)
open K1_14 (L Jet)
open K1_14_1 (PoleData CRTLift)
open K1_14_2 (UsesSeed)
open K1_14_2_2_2_1 (jetDegree seedDegree jetDegree_le)
open K1_14_2_2_4 (pairCap)
open P1_7_4_1 (ownShape)
open Research6966
open Research6969.PhysicalWindow (Cover)
open Lower6960.HelperSource (WidthGuard)
open Gate6990 (Check90 cover90 request90 Supply)
open Koala6978.Band78A1.Banks (bank_ok_fast)

private theorem jet_ge_slope {G : Jet} (nz : G ≠ 0) : G.natDegree ≤ jetDegree G := by
  have c : ((G.coeff G.natDegree).coeff G.leadingCoeff.natDegree) ≠ 0 := by
    rw [coeff_natDegree, coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr nz)
  have := (jetDegree_le G _).1 le_rfl _ _ c
  omega

private theorem produceRect {bank : P1_7.Bank} {r a b d x y start : ℕ} {ends : List ℕ}
    (cert : Cover (Check90 (request90 bank r a b d) x y) 2619 start ends)
    (good : P3_7_1.BankOK bank) (xy : x ≤ y) (axes : y ≤ bank.shape.U)
    (narrow : bank.shape.J < 131071 - 2619) (small : bank.shape.U < p)
    (push : 2 * r ≤ bank.shape.B) (width : WidthGuard bank 179526 start r)
    (positive : 0 < b) (startPos : 0 < start) {h : ℕ} (lo : start ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G)
    (degree : a ≤ jetDegree G ∧ b ≤ G.natDegree ∧ d ≤ seedDegree G) :
    Supply bank r Crt word G := by
  obtain ⟨ja,jb,seed⟩ := degree
  have slope := positive.trans_le jb
  obtain ⟨M⟩ := HelperPhysicalModel.exists_model Crt ir slope
  have order := jet_ge_slope ir.ne_zero
  have w := HelperWeightCap.weight_lower M ir.ne_zero (131071-h) (by omega)
  have ge := Nat.mul_le_mul_right (jetDegree G) (by omega : 128452 ≤ 131071-h)
  have physical : 128451*a ≤ RawPhysicalDegree.weight (131071-h) (131071-h-1) M.raw :=
    (Nat.mul_le_mul_left 128451 ja).trans (by omega)
  exact Gate6990.avoiding (request90 bank r a b d) x y start 2619 ends xy axes cert
    good narrow small push width positive lo hi (by omega) (by omega) Crt word M ir slope uses
    ja jb physical seed

private theorem produce {bank : P1_7.Bank} {r a b d x : ℕ} {ends : List ℕ}
    (cert : Cover (Check90 (request90 bank r a b d) x x) 2619 2390 ends)
    (good : P3_7_1.BankOK bank) (axes : x ≤ bank.shape.U)
    (narrow : bank.shape.J < 131071 - 2619) (small : bank.shape.U < p)
    (push : 2 * r ≤ bank.shape.B) (width : WidthGuard bank 179526 2390 r)
    (positive : 0 < b) {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G)
    (degree : a ≤ jetDegree G ∧ b ≤ G.natDegree ∧ d ≤ seedDegree G) :
    Supply bank r Crt word G :=
  produceRect cert good le_rfl axes narrow small push width positive (by decide) lo hi
    Crt word ir uses degree

private theorem positive_seed {G : Jet} (uses : UsesSeed G) : 1 ≤ seedDegree G := by
  obtain ⟨j,i,nonzero⟩ := uses
  have := (K1_14_2_2_2_1.seedDegree_le G _).1 le_rfl j i
  omega

/-- The old terminal reference shape used only in the sufficient rank
and dual conditions. The actual auxiliary banks are below. -/
private def reference : K1_14.Shape := ⟨0, 687, 151, 13776⟩

abbrev rankBank : P1_7.Bank := ⟨⟨271,376,84,3691⟩,620337561600,573622873⟩

theorem rankGood : P3_7_1.BankOK rankBank :=
  bank_ok_fast 271 376 84 3691 620337561600 573622873 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem rankWide : WidthGuard rankBank 179526 2390 0 := by
  unfold WidthGuard
  decide +kernel

private theorem rankCert0 :
    Cover (Check90 (request90 rankBank 0 1 1 145) 2602 2602) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2540,2570,2619] :=
  cover90 (by decide +kernel)

private theorem rankCert1 :
    Cover (Check90 (request90 rankBank 0 13 1 65) 2602 2602) 2619 2390 [2390,2391,2392,2393,2396,2408,2427,2450,2570,2619] :=
  cover90 (by decide +kernel)

private theorem rankCert2 :
    Cover (Check90 (request90 rankBank 0 17 1 1) 2602 2602) 2619 2390 [2390,2391,2392,2393,2396,2408,2409,2450,2529,2570,2619] :=
  cover90 (by decide +kernel)

private theorem rankCert3 :
    Cover (Check90 (request90 rankBank 0 3 3 90) 2602 2602) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2458,2570,2619] :=
  cover90 (by decide +kernel)

private theorem rankCert4 :
    Cover (Check90 (request90 rankBank 0 4 4 28) 2602 2602) 2619 2390 [2390,2391,2392,2393,2396,2408,2416,2450,2570,2577,2619] :=
  cover90 (by decide +kernel)

private theorem rankCert5 :
    Cover (Check90 (request90 rankBank 0 5 5 1) 2602 2602) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2570,2582,2619] :=
  cover90 (by decide +kernel)

theorem rankSupply {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : 59238 < pairCap (ownShape G) reference 1 ∨ 264650 < pairCap (ownShape G) reference 2) : Supply rankBank 0 Crt word G := by
  have ba := jet_ge_slope ir.ne_zero
  have seed := positive_seed uses
  change 59238 < seedDegree G*151+13776*G.natDegree ∨ 264650 < seedDegree G*687+13776*jetDegree G at big
  have pick :
    (1 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 145 ≤ seedDegree G) ∨
    (13 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 65 ≤ seedDegree G) ∨
    (17 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (3 ≤ jetDegree G ∧ 3 ≤ G.natDegree ∧ 90 ≤ seedDegree G) ∨
    (4 ≤ jetDegree G ∧ 4 ≤ G.natDegree ∧ 28 ≤ seedDegree G) ∨
    (5 ≤ jetDegree G ∧ 5 ≤ G.natDegree ∧ 1 ≤ seedDegree G) := by omega
  rcases pick with p0 | p1 | p2 | p3 | p4 | p5
  · exact produce rankCert0 rankGood (by decide) (by decide) (by decide) (by decide)
      rankWide (by decide) lo hi Crt word ir uses p0
  · exact produce rankCert1 rankGood (by decide) (by decide) (by decide) (by decide)
      rankWide (by decide) lo hi Crt word ir uses p1
  · exact produce rankCert2 rankGood (by decide) (by decide) (by decide) (by decide)
      rankWide (by decide) lo hi Crt word ir uses p2
  · exact produce rankCert3 rankGood (by decide) (by decide) (by decide) (by decide)
      rankWide (by decide) lo hi Crt word ir uses p3
  · exact produce rankCert4 rankGood (by decide) (by decide) (by decide) (by decide)
      rankWide (by decide) lo hi Crt word ir uses p4
  · exact produce rankCert5 rankGood (by decide) (by decide) (by decide) (by decide)
      rankWide (by decide) lo hi Crt word ir uses p5

abbrev dualBank : P1_7.Bank := ⟨⟨311,432,96,6750⟩,932596154368,992667716⟩

theorem dualGood : P3_7_1.BankOK dualBank :=
  bank_ok_fast 311 432 96 6750 932596154368 992667716 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem dualWide : WidthGuard dualBank 179526 2390 2 := by
  unfold WidthGuard
  decide +kernel

private theorem dualCert0 :
    Cover (Check90 (request90 dualBank 2 1 1 150) 4773 4773) 2619 2390 [2390,2391,2392,2393,2396,2408,2415,2450,2560,2570,2619] :=
  cover90 (by decide +kernel)

private theorem dualCert1 :
    Cover (Check90 (request90 dualBank 2 9 1 85) 4773 4773) 2619 2390 [2390,2391,2392,2393,2396,2408,2424,2450,2570,2618,2619] :=
  cover90 (by decide +kernel)

private theorem dualCert2 :
    Cover (Check90 (request90 dualBank 2 12 1 25) 4773 4773) 2619 2390 [2390,2391,2392,2393,2396,2408,2441,2450,2570,2619] :=
  cover90 (by decide +kernel)

private theorem dualCert3 :
    Cover (Check90 (request90 dualBank 2 15 1 1) 4773 4773) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2570,2619] :=
  cover90 (by decide +kernel)

private theorem dualCert4 :
    Cover (Check90 (request90 dualBank 2 2 2 117) 4773 4773) 2619 2390 [2390,2391,2392,2393,2396,2408,2430,2450,2570,2619] :=
  cover90 (by decide +kernel)

private theorem dualCert5 :
    Cover (Check90 (request90 dualBank 2 11 2 1) 4773 4773) 2619 2390 [2390,2391,2392,2393,2396,2408,2414,2450,2553,2570,2619] :=
  cover90 (by decide +kernel)

private theorem dualCert6 :
    Cover (Check90 (request90 dualBank 2 3 3 31) 4773 4773) 2619 2390 [2390,2391,2392,2393,2396,2401,2408,2450,2470,2570,2619] :=
  cover90 (by decide +kernel)

private theorem dualCert7 :
    Cover (Check90 (request90 dualBank 2 8 3 1) 4773 4773) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2518,2570,2619] :=
  cover90 (by decide +kernel)

private theorem dualCert8 :
    Cover (Check90 (request90 dualBank 2 4 4 1) 4773 4773) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2570,2619] :=
  cover90 (by decide +kernel)

theorem dualSupply {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : 2700 < pairCap (ownShape G) reference 0 ∨ 46000 < pairCap (ownShape G) reference 1 ∨
      215000 < pairCap (ownShape G) reference 2) : Supply dualBank 2 Crt word G := by
  have ba := jet_ge_slope ir.ne_zero
  have seed := positive_seed uses
  change 2700 < jetDegree G*151+687*G.natDegree-G.natDegree*151 ∨
    46000 < seedDegree G*151+13776*G.natDegree ∨ 215000 < seedDegree G*687+13776*jetDegree G at big
  have pick :
    (1 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 150 ≤ seedDegree G) ∨
    (9 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 85 ≤ seedDegree G) ∨
    (12 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 25 ≤ seedDegree G) ∨
    (15 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (2 ≤ jetDegree G ∧ 2 ≤ G.natDegree ∧ 117 ≤ seedDegree G) ∨
    (11 ≤ jetDegree G ∧ 2 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (3 ≤ jetDegree G ∧ 3 ≤ G.natDegree ∧ 31 ≤ seedDegree G) ∨
    (8 ≤ jetDegree G ∧ 3 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (4 ≤ jetDegree G ∧ 4 ≤ G.natDegree ∧ 1 ≤ seedDegree G) := by omega
  rcases pick with p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8
  · exact produce dualCert0 dualGood (by decide) (by decide) (by decide) (by decide)
      dualWide (by decide) lo hi Crt word ir uses p0
  · exact produce dualCert1 dualGood (by decide) (by decide) (by decide) (by decide)
      dualWide (by decide) lo hi Crt word ir uses p1
  · exact produce dualCert2 dualGood (by decide) (by decide) (by decide) (by decide)
      dualWide (by decide) lo hi Crt word ir uses p2
  · exact produce dualCert3 dualGood (by decide) (by decide) (by decide) (by decide)
      dualWide (by decide) lo hi Crt word ir uses p3
  · exact produce dualCert4 dualGood (by decide) (by decide) (by decide) (by decide)
      dualWide (by decide) lo hi Crt word ir uses p4
  · exact produce dualCert5 dualGood (by decide) (by decide) (by decide) (by decide)
      dualWide (by decide) lo hi Crt word ir uses p5
  · exact produce dualCert6 dualGood (by decide) (by decide) (by decide) (by decide)
      dualWide (by decide) lo hi Crt word ir uses p6
  · exact produce dualCert7 dualGood (by decide) (by decide) (by decide) (by decide)
      dualWide (by decide) lo hi Crt word ir uses p7
  · exact produce dualCert8 dualGood (by decide) (by decide) (by decide) (by decide)
      dualWide (by decide) lo hi Crt word ir uses p8

abbrev s22Bank : P1_7.Bank := ⟨⟨947,1314,292,49500⟩,26044582592512,83880137147⟩

theorem s22Good : P3_7_1.BankOK s22Bank :=
  bank_ok_fast 947 1314 292 49500 26044582592512 83880137147 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem s22Wide : WidthGuard s22Bank 179526 2391 27 := by
  unfold WidthGuard
  decide +kernel

theorem s22Wide2390 : WidthGuard s22Bank 179526 2390 27 := by
  unfold WidthGuard
  decide +kernel

private theorem s22Cert0 :
    Cover (Check90 (request90 s22Bank 27 10 1 1) 34648 34648) 2619 2390 [2390,2391,2392,2393,2396,2408,2445,2450,2570,2619] :=
  cover90 (by decide +kernel)

private theorem s22Cert1 :
    Cover (Check90 (request90 s22Bank 27 7 2 1) 34648 34648) 2619 2390 [2390,2391,2392,2393,2396,2408,2414,2450,2499,2570,2619] :=
  cover90 (by decide +kernel)

private theorem s22Cert2 :
    Cover (Check90 (request90 s22Bank 27 3 3 1) 34648 34648) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2570,2619] :=
  cover90 (by decide +kernel)

theorem s22Supply2390 {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : 153*289 < 3*(jetDegree G*1121+G.natDegree*3984)) : Supply s22Bank 27 Crt word G := by
  have ba := jet_ge_slope ir.ne_zero
  have seed := positive_seed uses
  have pick :
    (10 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (7 ≤ jetDegree G ∧ 2 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (3 ≤ jetDegree G ∧ 3 ≤ G.natDegree ∧ 1 ≤ seedDegree G) := by omega
  rcases pick with p0 | p1 | p2
  · exact produceRect s22Cert0 s22Good le_rfl (by decide) (by decide) (by decide)
      (by decide) s22Wide2390 (by decide) (by decide) lo hi Crt word ir uses p0
  · exact produceRect s22Cert1 s22Good le_rfl (by decide) (by decide) (by decide)
      (by decide) s22Wide2390 (by decide) (by decide) lo hi Crt word ir uses p1
  · exact produceRect s22Cert2 s22Good le_rfl (by decide) (by decide) (by decide)
      (by decide) s22Wide2390 (by decide) (by decide) lo hi Crt word ir uses p2

theorem s22Supply {h : ℕ} (lo : 2391 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : 153*289 < 3*(jetDegree G*1121+G.natDegree*3984)) : Supply s22Bank 27 Crt word G :=
  s22Supply2390 (by omega) hi Crt word ir uses sl big

abbrev s23Bank : P1_7.Bank := ⟨⟨1206,1674,372,175500⟩,53749018787840,220652458042⟩

theorem s23Good : P3_7_1.BankOK s23Bank :=
  bank_ok_fast 1206 1674 372 175500 53749018787840 220652458042 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem s23Wide : WidthGuard s23Bank 179526 2391 44 := by
  unfold WidthGuard
  decide +kernel

theorem s23Wide2390 : WidthGuard s23Bank 179526 2390 44 := by
  unfold WidthGuard
  decide +kernel

theorem s23Wide2391 : WidthGuard s23Bank 179526 2391 44 := by
  unfold WidthGuard
  decide +kernel

private theorem s23Cert0 :
    Cover (Check90 (request90 s23Bank 44 10 1 1) 119340 122850) 2619 2390 [2390,2391,2392,2393,2396,2408,2441,2450,2570,2619] :=
  cover90 (by decide +kernel)

private theorem s23Cert1 :
    Cover (Check90 (request90 s23Bank 44 7 2 1) 119340 122850) 2619 2390 [2390,2391,2392,2393,2396,2403,2408,2450,2570,2619] :=
  cover90 (by decide +kernel)

private theorem s23Cert2 :
    Cover (Check90 (request90 s23Bank 44 3 3 1) 119340 122850) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2570,2619] :=
  cover90 (by decide +kernel)

theorem s23Supply2390 {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : 227*259 < 4*(jetDegree G*1121+G.natDegree*3984)) : Supply s23Bank 44 Crt word G := by
  have ba := jet_ge_slope ir.ne_zero
  have seed := positive_seed uses
  have pick :
    (10 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (7 ≤ jetDegree G ∧ 2 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (3 ≤ jetDegree G ∧ 3 ≤ G.natDegree ∧ 1 ≤ seedDegree G) := by omega
  rcases pick with p0 | p1 | p2
  · exact produceRect s23Cert0 s23Good (by decide) (by decide) (by decide) (by decide)
      (by decide) s23Wide2390 (by decide) (by decide) lo hi Crt word ir uses p0
  · exact produceRect s23Cert1 s23Good (by decide) (by decide) (by decide) (by decide)
      (by decide) s23Wide2390 (by decide) (by decide) lo hi Crt word ir uses p1
  · exact produceRect s23Cert2 s23Good (by decide) (by decide) (by decide) (by decide)
      (by decide) s23Wide2390 (by decide) (by decide) lo hi Crt word ir uses p2

theorem s23Supply2391 {h : ℕ} (lo : 2391 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : 227*259 < 4*(jetDegree G*1121+G.natDegree*3984)) : Supply s23Bank 44 Crt word G :=
  s23Supply2390 (by omega) hi Crt word ir uses sl big

theorem s23Supply {h : ℕ} (lo : 2391 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : 227*259 < 4*(jetDegree G*1121+G.natDegree*3984)) : Supply s23Bank 44 Crt word G :=
  s23Supply2391 (by omega) hi Crt word ir uses sl big

abbrev s24Bank : P1_7.Bank := ⟨⟨1025,1422,316,182000⟩,33008260481024,114991959754⟩

theorem s24Good : P3_7_1.BankOK s24Bank :=
  bank_ok_fast 1025 1422 316 182000 33008260481024 114991959754 (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

theorem s24Wide : WidthGuard s24Bank 179526 2391 33 := by
  unfold WidthGuard
  decide +kernel

theorem s24Wide2390 : WidthGuard s24Bank 179526 2390 33 := by
  unfold WidthGuard
  decide +kernel

private theorem s24Cert0 :
    Cover (Check90 (request90 s24Bank 33 9 1 1) 128310 129220) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2453,2570,2619] :=
  cover90 (by decide +kernel)

private theorem s24Cert1 :
    Cover (Check90 (request90 s24Bank 33 6 2 1) 128310 129220) 2619 2390 [2390,2391,2392,2393,2396,2402,2408,2450,2458,2570,2619] :=
  cover90 (by decide +kernel)

private theorem s24Cert2 :
    Cover (Check90 (request90 s24Bank 33 3 3 1) 128310 129220) 2619 2390 [2390,2391,2392,2393,2396,2408,2450,2570,2619] :=
  cover90 (by decide +kernel)

theorem s24Supply2390 {h : ℕ} (lo : 2390 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : 230*237 < 4*(jetDegree G*1121+G.natDegree*3984)) : Supply s24Bank 33 Crt word G := by
  have ba := jet_ge_slope ir.ne_zero
  have seed := positive_seed uses
  have pick :
    (9 ≤ jetDegree G ∧ 1 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (6 ≤ jetDegree G ∧ 2 ≤ G.natDegree ∧ 1 ≤ seedDegree G) ∨
    (3 ≤ jetDegree G ∧ 3 ≤ G.natDegree ∧ 1 ≤ seedDegree G) := by omega
  rcases pick with p0 | p1 | p2
  · exact produceRect s24Cert0 s24Good (by decide) (by decide) (by decide) (by decide)
      (by decide) s24Wide2390 (by decide) (by decide) lo hi Crt word ir uses p0
  · exact produceRect s24Cert1 s24Good (by decide) (by decide) (by decide) (by decide)
      (by decide) s24Wide2390 (by decide) (by decide) lo hi Crt word ir uses p1
  · exact produceRect s24Cert2 s24Good (by decide) (by decide) (by decide) (by decide)
      (by decide) s24Wide2390 (by decide) (by decide) lo hi Crt word ir uses p2

theorem s24Supply {h : ℕ} (lo : 2391 ≤ h) (hi : h ≤ 2619)
    {D : PoleData h} (Crt : CRTLift D) (word : I → L)
    {G : Jet} (ir : Irreducible G) (uses : UsesSeed G) (sl : 0 < G.natDegree)
    (big : 230*237 < 4*(jetDegree G*1121+G.natDegree*3984)) : Supply s24Bank 33 Crt word G :=
  s24Supply2390 (by omega) hi Crt word ir uses sl big

#print axioms rankSupply
#print axioms dualSupply
#print axioms s22Supply
#print axioms s23Supply
#print axioms s24Supply2390
#print axioms s24Supply

end Koala6978.Band78A1.WideGate6990
