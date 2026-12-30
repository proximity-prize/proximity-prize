import ProximityPrize.SubmissionBinaryLower.EdgeProof74x8
import ProximityPrize.SubmissionBinaryLower.LongProof74
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.PriceBlock85x10
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uB8z {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:up6 x 0 0 cash 0) : FitsBare69 x z := by
 rcases pay with ⟨wind,⟨x9e1228,x9e1352,r0,⟨r1,r2⟩⟩⟩|⟨wind,⟨f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩⟩|⟨wind,⟨f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩⟩|⟨wind,⟨eE1089,⟨r20,r21,r22,r23,r24⟩⟩⟩|⟨wind,⟨eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩⟩|⟨wind,⟨f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩⟩|⟨wind,⟨eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩⟩|⟨wind,⟨x9e873,f676,⟨eE651,⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩⟩|⟨wind,⟨f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩⟩|⟨wind,⟨f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩⟩|⟨wind,⟨x9e484,eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩⟩|⟨wind,⟨f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩⟩|⟨wind,⟨x9e1079,f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩⟩|⟨wind,⟨x9e1119,eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩⟩|⟨wind,⟨x9e1160,f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩⟩|⟨wind,⟨x9e1200,eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩⟩
 ·exact uCda base gate (cash:=cash) x9e1228 r0 r1 r2
 ·exact uCdb base gate (cash:=cash) f1057 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCdi base gate (cash:=cash) f1095 r13 r14 r15 r16 r17 r18 r19
 ·exact uCdj base gate (cash:=cash) wind eE1089 r20 r21 r22 r23 r24
 ·exact uCdk base gate (cash:=cash) r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCdl base gate (cash:=cash) r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCdm base gate (cash:=cash) r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCdn base gate (cash:=cash) r53 r54 r55 r56 r57 r58
 ·exact uCdo base gate (cash:=cash) r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact uCdp base gate (cash:=cash) f105 r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCdc base gate (cash:=cash) r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact uCdd base gate (cash:=cash) f183 r88 r89 r90 r91 r92 r93
 ·exact uCde base gate (cash:=cash) r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact uCdf base gate (cash:=cash) r103 r104 r105 r106 r107 r108
 ·exact uCdg base gate (cash:=cash) eE773 r109 eE773 r110 r111 r112 r113 r114
 ·exact uCdh base gate (cash:=cash) r115 r116 r117 r118 r119 r120
theorem uB9J {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:up6 x db (2*dt+du) cash dt) (cover:cash≤back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with ⟨wind,⟨x9e1228,x9e1352,r0,⟨r1,r2⟩⟩⟩|⟨wind,⟨f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩⟩|⟨wind,⟨f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩⟩|⟨wind,⟨eE1089,⟨r20,r21,r22,r23,r24⟩⟩⟩|⟨wind,⟨eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩⟩|⟨wind,⟨f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩⟩|⟨wind,⟨eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩⟩|⟨wind,⟨x9e873,f676,⟨eE651,⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩⟩|⟨wind,⟨f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩⟩|⟨wind,⟨f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩⟩|⟨wind,⟨x9e484,eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩⟩|⟨wind,⟨f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩⟩|⟨wind,⟨x9e1079,f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩⟩|⟨wind,⟨x9e1119,eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩⟩|⟨wind,⟨x9e1160,f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩⟩|⟨wind,⟨x9e1200,eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩⟩
 ·exact uCd4 gate fit mv bound cover wind x9e1352 r0 r1 r2
 ·exact uCd5 gate fit mv bound cover wind eE1150 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCeC gate fit mv bound cover wind eE1188 r13 r14 r15 r16 r17 r18 r19
 ·exact uCeD gate fit mv bound cover wind eE1089 r20 r21 r22 r23 r24
 ·exact uCeE gate fit mv bound cover wind eE532 r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCeF gate fit mv bound cover eE572 f595 r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCeG gate fit mv bound cover wind eE614 r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCeH gate fit mv bound cover wind x9e873 eE651 f676 r53 r54 r55 r56 r57 r58
 ·exact uCeI gate fit mv bound cover wind eE210 f229 r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact uCeJ gate fit mv bound cover wind eE249 f269 r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCd6 gate fit mv bound cover wind x9e484 eE290 r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact uCd7 gate fit mv bound cover wind f348 r88 r89 r90 r91 r92 r93
 ·exact uCd8 gate fit mv bound cover wind x9e1079 eE850 f878 r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact uCd9 gate fit mv bound cover wind x9e1119 eE887 r103 r104 r105 r106 r107 r108
 ·exact uCeA gate fit mv bound cover wind x9e1160 eE924 f954 r109 r110 r111 r112 r113 r114
 ·exact uCeB gate fit mv bound cover wind x9e1200 eE961 r115 r116 r117 r118 r119 r120
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsFirstCharge69
section UnitExpenseCut65
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 16800000
set_option maxRecDepth 8000
open T60
private theorem uCB0 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤318958000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤322680000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < 299369) (lead:leadingObjective x z < 301897) (even:uhL x z < 293734)
  (extra65:StableGuard63 x z)
  (e8gate:uqt x z)
  (log:Bill x z):False:=by
 simp only [directObjective, leadingObjective, uhL] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,firstPlane,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0; unfold terminalSmall.uhV at n1; unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8; unfold terminalSmall.uhl at p9; unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11; unfold terminalSmall.uhX at p12; unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14; unfold terminalSmall.uhi at p15; unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17; unfold sRow qDegree at s
 have area:=extra65.area
 have pureSubset:=extra65.pureSubset
 have outerLe:=extra65.outerDegree.trans p9
 have outerNonneg:=extra65.outerNonneg
 have wide:=extra65.wideE8
 unfold uqt at e8gate
 have qtop:
    ¬(x 20+x 5≤51000) ∨
    (x 20+x 5≤51000 ∧ ¬(7296*(x 20+x 22)+320*x 1≤450000000)) ∨
    (x 20+x 5≤51000 ∧ 7296*(x 20+x 22)+320*x 1≤450000000 ∧ ¬(0≤126617066-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+3236*x 6-756*x 7)) ∨
    (x 20+x 5≤51000 ∧ 7296*(x 20+x 22)+320*x 1≤450000000 ∧ 0≤126617066-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+3236*x 6-756*x 7 ∧ 1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+61167*x 25<318707560000):=by
  by_cases qTopGuard0 : x 20+x 5≤51000
  ·
   by_cases qTopGuard1 : 7296*(x 20+x 22)+320*x 1≤450000000
   ·
    by_cases qTopGuard2 : 0≤126617066-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+3236*x 6-756*x 7
    ·exact Or.inr (Or.inr (Or.inr (⟨qTopGuard0,qTopGuard1,qTopGuard2,e8gate.2.2.1.1 qTopGuard0 (by linarith only[qTopGuard1,outerLe]) qTopGuard2⟩)))
    ·exact Or.inr (Or.inr (Or.inl ⟨qTopGuard0,qTopGuard1,qTopGuard2⟩))
   ·exact Or.inr (Or.inl ⟨qTopGuard0,qTopGuard1⟩)
  ·exact Or.inl qTopGuard0
 have qnew:
    ¬(x 20+x 5≤51000) ∨
    (x 20+x 5≤51000 ∧ ¬(7296*(x 20+x 22)+600*x 1≤450000000)) ∨
    (x 20+x 5≤51000 ∧ 7296*(x 20+x 22)+600*x 1≤450000000 ∧ ¬(0≤126617066-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+3236*x 6-756*x 7)) ∨
    (x 20+x 5≤51000 ∧ 7296*(x 20+x 22)+600*x 1≤450000000 ∧ 0≤126617066-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+3236*x 6-756*x 7 ∧ (1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+106319*x 25<319313490000 ∧ (1000000*x 1+2561506*x 4+1280667*x 5-1201541*x 6+259001*x 20+182159*x 22+332575*x 24+106598*x 25<318854400000 ∨ 600000000*x 1+1536915000*x 4+768406200*x 5-720930600*x 6-620941824*x 20-666589224*x 22+199549800*x 24<173513864000000))):=by
  by_cases qNewGuard0 : x 20+x 5≤51000
  ·
   by_cases qNewGuard1 : 7296*(x 20+x 22)+600*x 1≤450000000
   ·
    by_cases qNewGuard2 : 0≤126617066-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+3236*x 6-756*x 7
    ·exact Or.inr (Or.inr (Or.inr (⟨qNewGuard0,qNewGuard1,qNewGuard2,e8gate.2.2.1.2 qNewGuard0 (by linarith only[qNewGuard1,outerLe]) qNewGuard2⟩)))
    ·exact Or.inr (Or.inr (Or.inl ⟨qNewGuard0,qNewGuard1,qNewGuard2⟩))
   ·exact Or.inr (Or.inl ⟨qNewGuard0,qNewGuard1⟩)
  ·exact Or.inl qNewGuard0
 have qsharp:
    ¬(x 20+x 5≤80000) ∨
    (x 20+x 5≤80000 ∧ ¬(0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7)) ∨
    (x 20+x 5≤80000 ∧ 0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7 ∧ 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<290994830000):=by
  by_cases qSharpGuard0 : x 20+x 5≤80000
  ·
   by_cases qSharpGuard1 : 0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7
   ·exact Or.inr (Or.inr (⟨qSharpGuard0,qSharpGuard1,e8gate.2.2.2.1 qSharpGuard0 qSharpGuard1⟩))
   ·exact Or.inr (Or.inl ⟨qSharpGuard0,qSharpGuard1⟩)
  ·exact Or.inl qSharpGuard0
 have qsharp76:
    ¬(x 20+x 5≤80000) ∨
    (x 20+x 5≤80000 ∧ ¬(2702*x 20+600*x 1≤270000000)) ∨
    (x 20+x 5≤80000 ∧ 2702*x 20+600*x 1≤270000000 ∧ ¬(0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7)) ∨
    (x 20+x 5≤80000 ∧ 2702*x 20+600*x 1≤270000000 ∧ 0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7 ∧ 1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<291913860000):=by
  by_cases qSharp76Guard0 : x 20+x 5≤80000
  ·
   by_cases qSharp76Guard1 : 2702*x 20+600*x 1≤270000000
   ·
    by_cases qSharp76Guard2 : 0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7
    ·exact Or.inr (Or.inr (Or.inr (⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2,e8gate.2.2.2.2 qSharp76Guard0 (by linarith only[qSharp76Guard1,outerLe]) (by linarith only[qSharp76Guard2,outerNonneg])⟩)))
    ·exact Or.inr (Or.inr (Or.inl ⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2⟩))
   ·exact Or.inr (Or.inl ⟨qSharp76Guard0,qSharp76Guard1⟩)
  ·exact Or.inl qSharp76Guard0
 cases log with
  | sm0 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,odd,s,hz,direct,cc,r0]
  | sm1 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,odd,s,direct,cc,r0]
  | sp r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,odd,s,direct,cc,r0]
  | uAE6 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | a0
    ·linarith only[n0,n1,p9,p10,p14,p15,p17,s,hz,extra65.crossFour68,r2,a0,extra65.wr72,extra65.nqFour76,extra65.crossPlus73]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,cc,extra65.cross13,r1,r2,r3,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,hz,cc,extra65.cross13,r2,a0,extra65.short41b,extra65.nqFour76]
  | uAE5 more r0 r1 r2 new78 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    simp only[qDegree,uDegree,yDegree] at more new78
    rcases more with more|more|more <;> linarith only[new78,p8,p9,p10,p11,p13,p15,p16,extra65.nqFour76,extra65.short41b,cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,r2,more,extra65.short41b,extra65.crossFour73,extra65.crossPlus73,n3,s,r0,extra65.cross22]
  | uAE4 j cap short76 ht low j48 axis step pay =>
    rcases pay with ⟨r0,r1,r9⟩
    simp only[F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1 r9
    rcases cap with cap | cap | cap <;> rcases axis with axis | axis <;> rcases step with step | step <;>
    linarith only[extra65.ex78x12,p13,p16,r9,hz,cc,n0,n1,p8,p9,p10,p11,p14,p15,p17,j48,r0,cap,step,extra65.nqFour76,extra65.short41b,axis,extra65.wr72,extra65.crossFour73,extra65.crossPlus73,low,r1,extra65.cross3,extra65.crossEven73,ht,extra65.cross13,short76,r9,n3,extra65.crossRear9]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | ⟨a0,new78⟩
    ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,s,extra65.cross3,r2,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,p17,extra65.wr72,r1,r2,a0]
    ·linarith only[hz,cc,n0,n1,n3,p8,p9,p10,p11,p13,p15,p16,r1,a0,new78,extra65.nqFour76]
  | f3log73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[cc,odd,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,r0]
  | f3flat73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,short39,cc,r0]
  | f3zero73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,short39,r0]
  | uACq r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,short39,cc,r0]
  | uACp r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[cc,n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,extra65.shortK9,extra65.ex78x14,extra65.ex78x16,r0]
  | uAQI r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,short39,r0]
  | uAQJ r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,hz,direct,cc,r0]
  | uAQK row =>
    unfold qDegree uDegree yDegree at row
    rcases row with r0|r0
    ·linarith only[r0,cc,n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,odd,extra65.highPeak72]
    ·linarith only[r0,p8,tight42,odd,p11,p12,p15,n0,p10,p9,n1,p13,s,p16,cc,p14]
  | hPayNon73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,s,r0,extra65.short41b,extra65.highPeak72]
  | hPayNo73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,short39,r0]
  | hPayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[cc,p13,r0,p8,n3,extra65.shortK9,p15,p16,p9,p10,n0,p14,n1,p11]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    rcases r0 with r0|⟨new,r0⟩
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,r0,extra65.short63,cc,p13,p16,p17,extra65.highPeak72]
    ·linarith only[cc,p13,p11,p9,p16,p10,odd,hz,p8,p14,n1,r0,p13,p15,extra65.ex78x17,new,n0,p17]
  | uAQG j8 jy jf cover pay78 cut74 r1 =>
    unfold qDegree at cut74 r1 pay78
    unfold uDegree at cut74 r1 pay78
    unfold yDegree at cut74 r1 pay78 jy jf cover
    rcases cut74 with ⟨a0,a1⟩
    rcases cover with gg|gg|gg|gg
    ·linarith only[p14,s,p13,cc,p10,short39,n0,gg,a0,p11,p15,r1,p16,p9,p8]
    ·linarith only[extra65.short63,p16,cc,p11,p10,r1,p13,n0,p8,odd,gg,p9,p15,n3,a1]
    ·linarith only[n1,p9,cc,p10,jf,p15,p8,n0,jy,p16,p11,pay78,gg,p13,r1,extra65.short63]
    ·linarith only[cc,pay78,r1,extra65.wr72,gg,p16,p15,p14,p13,p11,p10,p8,extra65.short63,p9,n1,n0]
  | uAQF cut74 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a2|a2⟩
    ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,s,r1,a0,a2,e8gate.2.1,extra65.highPeak72,extra65.cross22,cc]
    ·linarith only[p8,p11,a2]
  | u3lo63 j8 cut74 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1,a75,u9,charged⟩ | ⟨i78,u9,a0⟩
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith only[cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,r3,r5,g0,extra65.short63]
     ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,r2,g0,extra65.wr72,extra65.short63,u9]
     ·rcases charged with pay|pay|pay|pay
      ·linarith only[hz,cc,direct,n0,n1,p8,p9,p10,p11,p13,p15,p16,r3,r5,g0,extra65.wr72,pay]
      ·linarith only[u9,pay,g0,extra65.shortK9,cc,r2,tight42,p16,p15,p13,p11,p10,p8,p9,n1,n0]
      ·linarith only[r3,p15,g0,p11,p13,cc,p16,extra65.shortK9,n1,n0,p8,p10,p9,tight42,r5,pay]
      ·linarith only[n0,extra65.ex78x16,p16,p15,r2,p11,s,u9,p10,cc,p8,p13,r3,p9,g0,extra65.short63,pay]
     ·linarith only[cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,r3,r5,g0,extra65.short63]
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith only[u9,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,p17,r2,r3,r5,extra65.short63,extra65.wr72,extra65.highPeak72,cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,a0,g0,extra65.short41b,extra65.wr72,extra65.short63]
     ·linarith only[i78,short39,cc,n0,n3,p8,p9,p10,p11,p13,p15,p16,odd,r2,g0,extra65.wr72]
     ·linarith only[i78,u9,cc,a0,r2,extra65.shortK9,odd,p16,p15,p13,p11,p10,p9,n3,p8,n0]
     ·linarith only[u9,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,p17,r2,r3,r5,extra65.short63,extra65.wr72,extra65.highPeak72,cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,r3,r5,g0,extra65.short63]
  | u3hi63 r0 h75 hi78 r1 =>
    unfold yDegree at h75
    unfold qDegree at hi78 r1
    unfold uDegree at hi78 r1
    unfold yDegree at r0 hi78 r1
    linarith only[hz,short39,cc,e8gate.1,e8gate.2.1,n0,p8,p9,p10,p11,p13,p14,p15,p16,p17,s,h75,r1,hi78]
  | e8lo63 cut74 r1 r2 r3 r4 r5 r6 r7 marked =>
    unfold qDegree at cut74 r1 r2 r3 r4 r5
    unfold uDegree at cut74 r1 r2 r3 r4 r5
    unfold yDegree at cut74 r1 r2 r3 r4 r5
    rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|⟨⟨a1,a2,p189,p191,p192,p193,joint,price,shared⟩,⟨a3,a4⟩⟩⟩
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,odd,cc,extra65.short63,extra65.crossPlus73,a0]
    ·linarith only[hz,e8gate.1,e8gate.2.1,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,a0,a1]
    ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,extra65.cross3,extra65.cross22,r1,a0,a1]
    ·have m0 : min (x 22) ((x 8-z)/4) ≤ (x 8-z)/4 := min_le_right _ _
     have m1 : min (x 22) ((x 8-z)/4) ≤ x 22 := min_le_left _ _
     obtain ⟨cr,mk,pu,ou,j8,m3,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3,pT,pF,pR,pW,b3,amt3,st0,st1,st2,st3,new1⟩:=shared
     simp only [e8JointBudget,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3 pT pF pR pW amt3 st0 st1 st2 st3 new1
     simp only [e8GlobalPrice,qDegree,uDegree,yDegree] at price
     simp only [e8Joint,e8JointRate,e8JointBudget,qDegree,uDegree,yDegree] at joint
     rcases qtop with g0 | ⟨qTopGuard0,g0⟩ | ⟨qTopGuard0,qTopGuard1,g0⟩ | ⟨qTopGuard0,qTopGuard1,qTopGuard2,g0⟩
     ·push Not at g0
      rcases qsharp with g1 | ⟨qSharpGuard0,g1⟩ | ⟨qSharpGuard0,qSharpGuard1,g1⟩
      ·push Not at g1
       linarith only[n3,p9,p10,p11,p13,p14,p15,p16,p17,e8gate.1,cc,r1,marked,p191,m1,cmj,jy,jf,ld,bd,pT,pF,pW,g1]
      ·push Not at g1
       linarith only[hz,cc,e8gate.1,n0,n3,p9,p10,p11,p13,p15,p16,p17,p191,m0,mn,cm,jf,ld,pr1,pT,g0,g1,area]
      ·linarith only[n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,r1,p191,m0,mn,cmj,jy,ld,bd,pr1,pr2,pT,g0,g1]
     ·push Not at g0
      rcases qsharp with g1 | ⟨qSharpGuard0,g1⟩ | ⟨qSharpGuard0,qSharpGuard1,g1⟩
      ·push Not at g1
       linarith only[n3,p9,p10,p11,p13,p14,p15,p16,p17,e8gate.1,cc,r1,marked,p191,m1,cmj,jy,jf,ld,bd,pT,pF,pW,g1]
      ·push Not at g1
       linarith only[hz,cc,e8gate.1,n0,n3,p9,p10,p11,p13,p15,p16,p17,marked,p191,m0,mn,cm,jf,ld,pr1,pT,g0,g1,area]
      ·linarith only[cc,n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,marked,mn,cmj,jy,ld,pr3,pF,pW,g0,g1,new1,amt3,b3,st1]
     ·push Not at g0
      rcases qnew with gnew | ⟨qNewGuard0,gnew⟩ | ⟨qNewGuard0,qNewGuard1,gnew⟩ | ⟨qNewGuard0,qNewGuard1,qNewGuard2,gnew,tiers77⟩
      ·push Not at gnew
       linarith only[cc,e8gate.1,n0,n3,p9,p10,p11,p13,p15,p16,p17,p191,price.1,price.2,a4,m1,mn,cm,jf,ld,pr1,pT,g0,gnew,area,pureSubset]
      ·push Not at gnew
       linarith only[tight42,n0,n1,n3,r7,g0,gnew,area]
      ·push Not at gnew
       rcases (imp_iff_not_or.mp e8gate.2.2.2.2) with uh0 | uh0
       ·linarith only[qTopGuard0,uh0]
       ·rcases extra65.smallE8 with uh1 | uh1
        ·linarith only[qTopGuard0,uh1]
        ·rcases (imp_iff_not_or.mp uh0) with uh2 | uh2
         ·linarith only[tight42,n0,n1,n3,area,outerLe,price.1,gnew,uh2]
         ·rcases uh1 with uh3 | uh3
          ·rcases (imp_iff_not_or.mp uh2) with uh4 | uh4
           ·linarith only[hz,cc,n0,p9,p10,p11,p13,p15,p16,p17,odd,area,pureSubset,r6,marked,p189,cm,jy,oc,extra65.shortK9,b3,st0,st1,st2,uh3,uh4]
           ·linarith only[cc,n0,p9,p10,p11,p13,p15,p16,p17,odd,area,pureSubset,price.1,price.2,cm,jy,mc,oc,pr3,gnew,new1,amt3,amt3,b3,st0,st2,uh3,uh4]
          ·rcases (imp_iff_not_or.mp uh2) with uh4 | uh4
           ·rcases uh3 with uh5 | uh5
            ·linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,r2,price.1,gnew,extra65.shortK9,uh4,uh5]
            ·rcases uh5 with uh6 | uh6
             ·linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,marked,p189,cm,jy,ld,oc,pR,extra65.shortK9,b3,st1,st2,st3,uh6]
             ·rcases (not_and_or.mp uh6) with uh7 | uh7
              ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh7]
              ·rcases (not_and_or.mp uh7) with uh8 | uh8
               ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh8]
               ·rcases (not_and_or.mp uh8) with uh9 | uh9
                ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh9]
                ·rcases (not_and_or.mp uh9) with uh10 | uh10
                 ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh10]
                 ·rcases (not_and_or.mp uh10) with uh11 | uh11
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh11]
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh11]
           ·rcases uh3 with uh5 | uh5
            ·linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,r2,p191,price.1,m1,cm,jf,mc,pR,pW,gnew,new1,amt3,uh4,uh5]
            ·rcases uh5 with uh6 | uh6
             ·linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,a4,cm,jf,ld,oc,pR,gnew,b3,st1,st2,st3,uh4,uh6]
             ·rcases (not_and_or.mp uh6) with uh7 | uh7
              ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh7]
              ·rcases (not_and_or.mp uh7) with uh8 | uh8
               ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh8]
               ·rcases (not_and_or.mp uh8) with uh9 | uh9
                ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh9]
                ·rcases (not_and_or.mp uh9) with uh10 | uh10
                 ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh10]
                 ·rcases (not_and_or.mp uh10) with uh11 | uh11
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh11]
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh11]
      ·rcases qsharp with g1 | ⟨qSharpGuard0,g1⟩ | ⟨qSharpGuard0,qSharpGuard1,g1⟩
       ·push Not at g1
        linarith only[g1,qTopGuard0]
       ·push Not at g1
        rcases (imp_iff_not_or.mp e8gate.2.2.1.2) with uh0 | uh0
        ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,r6,p191,price.1,a4,m1,jf,mc,pR,pW,g0,gnew,g1,new1,amt3,b3,st3,uh0]
        ·rcases tiers77 with uh1 | uh1
         ·linarith only[cc,p9,p10,p11,p13,p15,p16,p17,odd,area,r6,p189,p192,price.1,a3,a4,cm,jf,mc,pc,oc,pR,g0,g1,b3,st1,uh1]
         ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,r6,p189,p192,price.2,a3,cm,jf,ld,oc,pR,pW,g0,g1,new1,amt3,uh1]
       ·rcases qsharp76 with gs | ⟨qSharp76Guard0,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2,gs⟩
        ·push Not at gs
         linarith only[gs,qTopGuard0]
        ·push Not at gs
         linarith only[n0,n1,n3,r7,price.1,g0,g1,gs,area,qSharpGuard1]
        ·push Not at gs
         linarith only[gs,qSharpGuard1]
        ·rcases (imp_iff_not_or.mp e8gate.2.2.1.2) with uh0 | uh0
         ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,r6,p191,price.1,a4,m1,jf,mc,pR,pW,g0,gnew,qSharpGuard1,g1,new1,amt3,b3,st3,uh0]
         ·rcases tiers77 with uh1 | uh1
          ·rcases extra65.smallE8 with uh2 | uh2
           ·linarith only[qTopGuard0,uh2]
           ·rcases uh2 with uh3 | uh3
            ·linarith only[cc,n0,p9,p10,p11,p13,p15,p16,p17,odd,area,pureSubset,price.1,price.2,cm,jy,mc,oc,pr3,g0,gs,new1,amt3,amt3,b3,st0,st2,uh3]
            ·rcases uh3 with uh4 | uh4
             ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,r2,p191,price.1,m1,pT,g0,qSharpGuard1,gs,uh4]
             ·rcases uh4 with uh5 | uh5
              ·linarith only[hz,tight42,cc,p9,p10,p11,p13,p15,p16,p17,odd,area,pureSubset,outerNonneg,r6,mn,cm,jf,oc,qSharpGuard1,extra65.wr72,b3,st1,st2,st3,uh5]
              ·rcases (not_and_or.mp uh5) with uh6 | uh6
               ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh6]
               ·rcases (not_and_or.mp uh6) with uh7 | uh7
                ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh7]
                ·rcases (not_and_or.mp uh7) with uh8 | uh8
                 ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh8]
                 ·rcases (not_and_or.mp uh8) with uh9 | uh9
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh9]
                  ·rcases (not_and_or.mp uh9) with uh10 | uh10
                   ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh10]
                   ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh10]
          ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,area,r5,p191,p192,price.2,m1,cm,jy,mc,pR,g0,gs,extra65.cross3,amt3,st0,uh1]
     ·rcases qsharp with g1 | ⟨qSharpGuard0,g1⟩ | ⟨qSharpGuard0,qSharpGuard1,g1⟩
      ·push Not at g1
       linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,e8gate.1,cc,r3,r6,r7,p191,price.2,m0,m1,g0,g1]
      ·push Not at g1
       rcases qnew with gnew | ⟨qNewGuard0,gnew⟩ | ⟨qNewGuard0,qNewGuard1,gnew⟩ | ⟨qNewGuard0,qNewGuard1,qNewGuard2,gnew,tiers77⟩
       ·push Not at gnew
        linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,r6,p191,price.1,price.2,a4,m1,pT,g0,g1,gnew,area]
       ·push Not at gnew
        linarith only[hz,cc,n3,p9,p10,p11,p13,p14,p15,p16,p17,r6,marked,p192,cm,jy,ld,pc,oc,pr1,pT,pW,g0,g1,gnew,area]
       ·push Not at gnew
        linarith only[cc,p9,p10,p11,p13,p15,p16,p17,odd,r6,p192,p193,price.1,a3,a4,cm,mc,pc,oc,pF,g0,g1,gnew,area,qTopGuard2]
       ·rcases qsharp76 with gs | ⟨qSharp76Guard0,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2,gs⟩
        ·push Not at gs
         linarith only[gs,qTopGuard0]
        ·push Not at gs
         linarith only[hz,cc,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,odd,r6,p192,price.1,cmj,jy,mc,pc,oc,pr3,g1,gnew,gs,area]
        ·push Not at gs
         rcases tiers77 with gl77 | gl77
         ·rcases extra65.smallE8 with uh0 | uh0
          ·linarith only[qTopGuard0,uh0]
          ·rcases uh0 with uh1 | uh1
           ·linarith only[hz,cc,n0,p9,p10,p11,p13,p15,p16,p17,odd,area,r6,marked,p189,cm,jy,bd,oc,g1,gl77,amt3,b3,st0,st1,st2,uh1]
           ·rcases uh1 with uh2 | uh2
            ·linarith only[cc,n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,area,r6,a1,price.1,cm,cmj,jy,bd,mc,pc,pr1,g1,gl77,amt3,st1,uh2]
            ·rcases uh2 with uh3 | uh3
             ·linarith only[hz,cc,n0,p9,p10,p11,p13,p15,p16,p17,odd,area,r6,p192,a3,a4,cm,jf,ld,oc,pR,qTopGuard2,gl77,b3,st1,st3,uh3]
             ·rcases (not_and_or.mp uh3) with uh4 | uh4
              ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,cm,jy,ld,mc,pc,oc,pr3,pF,pW,g1,gl77,new1,amt3,b3,st1,st2,st3,uh4]
              ·rcases (not_and_or.mp uh4) with uh5 | uh5
               ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,a3,cm,jy,ld,mc,pc,oc,pr3,pF,g1,gl77,new1,amt3,b3,st1,st2,st3,uh5]
               ·rcases (not_and_or.mp uh5) with uh6 | uh6
                ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,a3,cm,jy,ld,mc,pc,oc,pr3,pF,g1,gl77,new1,amt3,b3,st1,st2,st3,uh6]
                ·rcases (not_and_or.mp uh6) with uh7 | uh7
                 ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,cm,jy,ld,mc,pc,oc,pr3,pF,pW,g1,gl77,new1,amt3,b3,st1,st2,st3,uh7]
                 ·rcases (not_and_or.mp uh7) with uh8 | uh8
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,a3,cm,jy,ld,mc,pc,oc,pr3,pF,g1,gl77,new1,amt3,b3,st1,st2,st3,uh8]
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,a3,cm,jy,ld,mc,pc,oc,pr3,pF,g1,gl77,new1,amt3,b3,st1,st2,st3,uh8]
         ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,g1,gnew,gl77,area]
        ·rcases tiers77 with gl77 | gl77
         ·linarith only[g1,qSharp76Guard2]
         ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,g1,gnew,gl77,area]
      ·rcases qnew with gnew | ⟨qNewGuard0,gnew⟩ | ⟨qNewGuard0,qNewGuard1,gnew⟩ | ⟨qNewGuard0,qNewGuard1,qNewGuard2,gnew,tiers77⟩
       ·push Not at gnew
        linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,r3,r6,p191,a4,price.2,m0,m1,g0,g1,gnew]
       ·push Not at gnew
        linarith only[cc,n3,p9,p10,p11,p13,p14,p15,p16,p17,r6,marked,jy,ld,bd,pc,oc,pr3,pW,g0,g1,gnew,new1,amt3,amt3,b3,st0]
       ·push Not at gnew
        linarith only[cc,p9,p10,p11,p13,p15,p16,p17,odd,p193,price.1,price.2,a3,a4,cm,mc,pc,oc,pr3,pF,g0,g1,gnew,area,qTopGuard2]
       ·rcases qsharp76 with gs | ⟨qSharp76Guard0,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2,gs⟩
        ·push Not at gs
         linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,r3,r7,p191,price.2,m0,m1,cm,jf,ld,pc,pr1,g0,g1,gs]
        ·push Not at gs
         linarith only[cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,r6,price.1,cmj,jy,mc,pc,oc,pr3,g1,gnew,gs,new1,amt3,b3,st0,st1]
        ·push Not at gs
         rcases tiers77 with gl77 | gl77
         ·linarith only[gs,qSharpGuard1]
         ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,gnew,gs,gl77,area]
        ·rcases tiers77 with gl77 | gl77
         ·rcases extra65.smallE8 with uh0 | uh0
          ·linarith only[qTopGuard0,uh0]
          ·rcases uh0 with uh1 | uh1
           ·linarith only[cc,n0,p9,p10,p11,p13,p15,p16,p17,odd,marked,price.2,cm,jy,ld,mc,pc,oc,gs,gl77,new1,amt3,b3,st0,st2,st3,uh1]
           ·rcases uh1 with uh2 | uh2
            ·linarith only[cc,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,r1,price.1,cmj,jy,bd,mc,pc,pr3,pT,qSharp76Guard1,gs,gl77,amt3,st1,uh2]
            ·rcases uh2 with uh3 | uh3
             ·linarith only[hz,tight42,cc,p9,p10,p11,p13,p15,p16,p17,odd,area,pureSubset,outerNonneg,r6,mn,cm,jf,oc,qSharpGuard1,extra65.wr72,b3,st1,st2,st3,uh3]
             ·rcases (not_and_or.mp uh3) with uh4 | uh4
              ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,cm,jy,ld,mc,pc,oc,pr3,pF,pW,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh4]
              ·rcases (not_and_or.mp uh4) with uh5 | uh5
               ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,a3,cm,jy,ld,mc,pc,oc,pr3,pF,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh5]
               ·rcases (not_and_or.mp uh5) with uh6 | uh6
                ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,a3,cm,jy,ld,mc,pc,oc,pr3,pF,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh6]
                ·rcases (not_and_or.mp uh6) with uh7 | uh7
                 ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,cm,jy,ld,mc,pc,oc,pr3,pF,pW,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh7]
                 ·rcases (not_and_or.mp uh7) with uh8 | uh8
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,a3,cm,jy,ld,mc,pc,oc,pr3,pF,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh8]
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,odd,a3,cm,jy,ld,mc,pc,oc,pr3,pF,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh8]
         ·rcases extra65.smallE8 with uh0 | uh0
          ·linarith only[qTopGuard0,uh0]
          ·rcases uh0 with uh1 | uh1
           ·linarith only[cc,n0,p9,p10,p11,p13,p15,p16,p17,odd,r6,marked,jy,jf,ld,pc,oc,gnew,gs,gl77,new1,amt3,b3,st0,st2,st3,uh1]
           ·rcases uh1 with uh2 | uh2
            ·linarith only[cc,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,r1,price.1,cmj,jy,bd,mc,pc,pr3,pT,gnew,qSharp76Guard1,gs,amt3,st1,uh2]
            ·rcases uh2 with uh3 | uh3
             ·linarith only[hz,tight42,cc,p9,p10,p11,p13,p15,p16,p17,odd,area,pureSubset,outerNonneg,r6,marked,mn,cm,jf,oc,qSharpGuard1,gl77,b3,st1,st2,st3,uh3]
             ·rcases (not_and_or.mp uh3) with uh4 | uh4
              ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,a1,cm,jy,jf,ld,pc,oc,pr1,pr3,pW,g0,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh4]
              ·rcases (not_and_or.mp uh4) with uh5 | uh5
               ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,a1,cm,jy,jf,ld,pc,oc,pr1,pr3,pW,g0,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh5]
               ·rcases (not_and_or.mp uh5) with uh6 | uh6
                ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,a1,cm,jy,jf,ld,pc,oc,pr1,pr3,pW,g0,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh6]
                ·rcases (not_and_or.mp uh6) with uh7 | uh7
                 ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,a1,cm,jy,jf,ld,pc,oc,pr1,pr3,pW,g0,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh7]
                 ·rcases (not_and_or.mp uh7) with uh8 | uh8
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,a1,cm,jy,jf,ld,pc,oc,pr1,pr3,pW,g0,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh8]
                  ·linarith only[cc,n3,p9,p10,p11,p13,p15,p16,p17,a1,cm,jy,jf,ld,pc,oc,pr1,pr3,pW,g0,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh8]
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    unfold terminalSmall.FirstPlaneUpper terminalSmall.uAoe terminalSmall.uAof at firstPlane
    rcases firstPlane with plane | plane <;> linarith only[cc,extra65.crossPlus73,extra65.highPeak72,n0,n1,odd,p10,p12,p14,p15,p16,p17,p9,plane,r0,s]
private theorem uCB1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤318958000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤322680000+1145*x 6)
  (c:terminalSmall.umR x) (p:terminalSmall.utU x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < 299369) (lead:leadingObjective x z < 301897) (even:uhL x z < 293734)
  (extra65:StableGuard63 x z)
  (e8gate:uqt x z)
  (log:Bill x z):False:=by
 simp only [directObjective, leadingObjective, uhL] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0; unfold terminalSmall.uhV at n1; unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8; unfold terminalSmall.uhl at p9; unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11; unfold terminalSmall.uhX at p12; unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14; unfold terminalSmall.uhi at p15; unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17; unfold sRow qDegree at s
 unfold terminalSmall.umR at c; unfold terminalSmall.utU at p
 have area:=extra65.area
 have pureSubset:=extra65.pureSubset
 have outerLe:=extra65.outerDegree.trans p9
 have outerNonneg:=extra65.outerNonneg
 have wide:=extra65.wideE8
 unfold uqt at e8gate
 have qtop:
    ¬(x 20+x 5≤51000) ∨
    (x 20+x 5≤51000 ∧ ¬(7296*(x 20+x 22)+320*x 1≤450000000)) ∨
    (x 20+x 5≤51000 ∧ 7296*(x 20+x 22)+320*x 1≤450000000 ∧ ¬(0≤126617066-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+3236*x 6-756*x 7)) ∨
    (x 20+x 5≤51000 ∧ 7296*(x 20+x 22)+320*x 1≤450000000 ∧ 0≤126617066-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+3236*x 6-756*x 7 ∧ 1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+61167*x 25<318707560000):=by
  by_cases qTopGuard0 : x 20+x 5≤51000
  ·
   by_cases qTopGuard1 : 7296*(x 20+x 22)+320*x 1≤450000000
   ·
    by_cases qTopGuard2 : 0≤126617066-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+3236*x 6-756*x 7
    ·exact Or.inr (Or.inr (Or.inr (⟨qTopGuard0,qTopGuard1,qTopGuard2,e8gate.2.2.1.1 qTopGuard0 (by linarith only[qTopGuard1,outerLe]) qTopGuard2⟩)))
    ·exact Or.inr (Or.inr (Or.inl ⟨qTopGuard0,qTopGuard1,qTopGuard2⟩))
   ·exact Or.inr (Or.inl ⟨qTopGuard0,qTopGuard1⟩)
  ·exact Or.inl qTopGuard0
 have qnew:
    ¬(x 20+x 5≤51000) ∨
    (x 20+x 5≤51000 ∧ ¬(7296*(x 20+x 22)+600*x 1≤450000000)) ∨
    (x 20+x 5≤51000 ∧ 7296*(x 20+x 22)+600*x 1≤450000000 ∧ ¬(0≤126617066-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+3236*x 6-756*x 7)) ∨
    (x 20+x 5≤51000 ∧ 7296*(x 20+x 22)+600*x 1≤450000000 ∧ 0≤126617066-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+3236*x 6-756*x 7 ∧ (1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+106319*x 25<319313490000 ∧ (1000000*x 1+2561506*x 4+1280667*x 5-1201541*x 6+259001*x 20+182159*x 22+332575*x 24+106598*x 25<318854400000 ∨ 600000000*x 1+1536915000*x 4+768406200*x 5-720930600*x 6-620941824*x 20-666589224*x 22+199549800*x 24<173513864000000))):=by
  by_cases qNewGuard0 : x 20+x 5≤51000
  ·
   by_cases qNewGuard1 : 7296*(x 20+x 22)+600*x 1≤450000000
   ·
    by_cases qNewGuard2 : 0≤126617066-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+3236*x 6-756*x 7
    ·exact Or.inr (Or.inr (Or.inr (⟨qNewGuard0,qNewGuard1,qNewGuard2,e8gate.2.2.1.2 qNewGuard0 (by linarith only[qNewGuard1,outerLe]) qNewGuard2⟩)))
    ·exact Or.inr (Or.inr (Or.inl ⟨qNewGuard0,qNewGuard1,qNewGuard2⟩))
   ·exact Or.inr (Or.inl ⟨qNewGuard0,qNewGuard1⟩)
  ·exact Or.inl qNewGuard0
 have qsharp:
    ¬(x 20+x 5≤80000) ∨
    (x 20+x 5≤80000 ∧ ¬(0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7)) ∨
    (x 20+x 5≤80000 ∧ 0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7 ∧ 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<290994830000):=by
  by_cases qSharpGuard0 : x 20+x 5≤80000
  ·
   by_cases qSharpGuard1 : 0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7
   ·exact Or.inr (Or.inr (⟨qSharpGuard0,qSharpGuard1,e8gate.2.2.2.1 qSharpGuard0 qSharpGuard1⟩))
   ·exact Or.inr (Or.inl ⟨qSharpGuard0,qSharpGuard1⟩)
  ·exact Or.inl qSharpGuard0
 have qsharp76:
    ¬(x 20+x 5≤80000) ∨
    (x 20+x 5≤80000 ∧ ¬(2702*x 20+600*x 1≤270000000)) ∨
    (x 20+x 5≤80000 ∧ 2702*x 20+600*x 1≤270000000 ∧ ¬(0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7)) ∨
    (x 20+x 5≤80000 ∧ 2702*x 20+600*x 1≤270000000 ∧ 0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7 ∧ 1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<291913860000):=by
  by_cases qSharp76Guard0 : x 20+x 5≤80000
  ·
   by_cases qSharp76Guard1 : 2702*x 20+600*x 1≤270000000
   ·
    by_cases qSharp76Guard2 : 0≤1558452986-x 1-2820*z+2702*x 20-2586*x 4-2586*x 5+2802*x 6-2586*x 7
    ·exact Or.inr (Or.inr (Or.inr (⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2,e8gate.2.2.2.2 qSharp76Guard0 (by linarith only[qSharp76Guard1,outerLe]) (by linarith only[qSharp76Guard2,outerNonneg])⟩)))
    ·exact Or.inr (Or.inr (Or.inl ⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2⟩))
   ·exact Or.inr (Or.inl ⟨qSharp76Guard0,qSharp76Guard1⟩)
  ·exact Or.inl qSharp76Guard0
 cases log with
  | sm0 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p12,p13,p16,p17,odd,s,hz,direct,c,bb,r0]
  | sm1 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,s,direct,c,bb,r0]
  | sp r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p14,p16,p17,s,direct,c,bb,r0]
  | uAE6 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | a0
    ·linarith only[tight42,bb,even,p8,n0,n1,n3,p9,p11,p12,p13,p16,p17,short39,direct,c,p,r1,r2,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p15,p16,c,p,extra65.cross13,r1,r2,r3,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p16,short39,even,c,p,bb,r2,a0,p15,p17,extra65.short41b,extra65.nqFour76]
  | uAE5 more r0 r1 r2 new78 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    simp only[qDegree,uDegree,yDegree] at more new78
    rcases more with more|more|more <;> linarith only[new78,p8,p9,p10,p11,p13,p15,p16,extra65.nqFour76,extra65.short41b,bb,n0,n1,p8,p9,p10,p13,p14,p15,p17,r2,more,extra65.wr72,extra65.crossEven73,extra65.crossPlus73,n3,s,r0,extra65.short41b,extra65.cross22,c,p,p11,p16,extra65.crossFour73]
  | uAE4 j cap short76 ht low j48 axis step pay =>
    rcases pay with ⟨r0,r1,r9⟩
    simp only[F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1 r9
    rcases cap with cap | cap | cap <;> rcases axis with axis | axis <;> rcases step with step | step <;>
    linarith only[extra65.ex78x8,ht,r1,extra65.ex78x12,p13,p16,r9,c,p,bb,n0,n1,p8,p9,p10,p11,p14,p15,p17,j48,r0,cap,step,extra65.nqFour76,extra65.short41b,axis,extra65.wr72,extra65.crossFour73,extra65.crossPlus73,low,r1,extra65.cross3,extra65.crossEven73,ht,extra65.cross13,short76,c,p,bb,p13,p16,extra65.crossRear9]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | ⟨a0,new78⟩
    ·linarith only[n0,c,n1,extra65.cross3,a0,r1,s,n3,r2,p16,p13,p17,p,p9,p11,bb]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,c,p,bb,extra65.short41b,r1,r2,a0]
    ·linarith only[r1,a0,extra65.nqFour76,p17,new78,p13,p16,p11,bb,p10,p9,n3,n0,n1,p,hz,c]
  | f3log73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[c,p,bb,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,extra65.short41b,r0]
  | f3flat73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,short39,c,p,bb,r0]
  | f3zero73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,short39,c,r0]
  | uACq r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,short39,c,p,bb,r0]
  | uACp r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[extra65.shortK9,bb,extra65.ex78x16,p,c,p16,p14,p13,p11,p12,p9,p8,n0,n1,extra65.ex78x14,r0]
  | uAQI r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,short39,c,r0]
  | uAQJ r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,odd,s,hz,direct,c,r0]
  | uAQK row =>
    unfold qDegree uDegree yDegree at row
    rcases row with r0|r0
    ·linarith only[r0,c,extra65.highPeak72,extra65.wr72,odd,p16,p14,p13,p11,p8,p9,n1,n0,p,bb]
    ·linarith only[r0,p9,bb,p16,p8,p11,n1,c,s,tight42,p14,p13,n0,p,p12]
  | hPayNon73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,s,r0,extra65.short41b,extra65.highPeak72]
  | hPayNo73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,short39,r0]
  | hPayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[c,p,bb,r0,p8,n3,extra65.shortK9,p15,p16,p9,p10,n0,p14,n1,p11]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    rcases r0 with r0|⟨new,r0⟩
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,r0,extra65.short63,c,p,bb,p13,p16,p17,s]
    ·linarith only[c,p,bb,p11,p9,p16,p10,odd,hz,p8,p14,n1,r0,p13,p15,extra65.ex78x17,new,n0,p17]
  | uAQG j8 jy jf cover pay78 cut74 r1 =>
    unfold qDegree at cut74 r1 pay78
    unfold uDegree at cut74 r1 pay78
    unfold yDegree at cut74 r1 pay78 jy jf cover
    rcases cut74 with ⟨a0,a1⟩
    linarith only[p10,p9,a0,bb,p,p16,n1,extra65.short63,jf,p8,p11,c,p15,pay78,p13,r1,n0]
  | uAQF cut74 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a2|a2⟩
    ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,s,r1,a0,a2,e8gate.2.1,extra65.highPeak72,extra65.cross22,c,p,bb]
    ·linarith only[p8,p11,a2]
  | u3lo63 j8 cut74 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1,a75,u9,charged⟩ | ⟨i78,u9,a0⟩
    ·rcases charged with pay|pay|pay|pay
     ·linarith only[s,bb,n1,p9,extra65.short41b,c,p13,p8,p11,pay,r5,n0,p12,r3,p16,p]
     ·linarith only[r2,c,n1,p11,p,p9,p13,s,u9,p8,n0,p16,p17,bb,pay,short39]
     ·linarith only[c,odd,pay,short39,p16,n0,p11,p13,p9,direct,r3,n1,p17,r5,bb,hz,p]
     ·linarith only[bb,p,r2,short39,extra65.short63,p13,p9,n0,c,p12,p11,p8,p16,tight42,even,r3,pay]
    ·linarith only[i78,p13,p11,c,n0,u9,a0,p16,r2,bb,p12,n1,p8,extra65.shortK9,p9,p]
  | u3hi63 r0 h75 _ r1 =>
    unfold yDegree at h75
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at r0 r1
    linarith only[n0,n1,p9,p10,p11,p12,p13,p14,p15,p16,s,short39,c,p,r0,r1,bb,p17,h75,extra65.highPeak72]
  | e8lo63 cut74 r1 r2 r3 r4 r5 r6 r7 marked =>
    unfold qDegree at cut74 r1 r2 r3 r4 r5
    unfold uDegree at cut74 r1 r2 r3 r4 r5
    unfold yDegree at cut74 r1 r2 r3 r4 r5
    rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|⟨⟨a1,a2,p189,p191,p192,p193,joint,price,shared⟩,⟨a3,a4⟩⟩⟩
    ·linarith only[n0,n1,n3,p9,p11,p12,p13,p14,p16,p17,odd,hz,c,bb,extra65.cross15,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,hz,c,e8gate.1,e8gate.2.1,a0,a1]
    ·linarith only[c,p,bb,even,n0,p9,p12,p13,p14,p15,p16,p17,r1,a0,a1,extra65.cross13,extra65.nqFour76]
    ·have m0 : min (x 22) ((x 8-z)/4) ≤ (x 8-z)/4 := min_le_right _ _
     have m1 : min (x 22) ((x 8-z)/4) ≤ x 22 := min_le_left _ _
     obtain ⟨cr,mk,pu,ou,j8,m3,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3,pT,pF,pR,pW,b3,amt3,st0,st1,st2,st3,new1⟩:=shared
     simp only [e8JointBudget,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3 pT pF pR pW amt3 st0 st1 st2 st3 new1
     simp only [e8GlobalPrice,qDegree,uDegree,yDegree] at price
     simp only [e8Joint,e8JointRate,e8JointBudget,qDegree,uDegree,yDegree] at joint
     rcases qtop with g0 | ⟨qTopGuard0,g0⟩ | ⟨qTopGuard0,qTopGuard1,g0⟩ | ⟨qTopGuard0,qTopGuard1,qTopGuard2,g0⟩
     ·push Not at g0
      rcases (imp_iff_not_or.mp e8gate.2.2.2.1) with uh0 | uh0
      ·linarith only[c,p,bb,e8gate.1,e8gate.2.1,n3,p9,p10,p11,p13,p15,p16,p17,r1,cmj,jy,ld,bd,pT,pW,new1,amt3,amt3,st3,uh0]
      ·rcases (imp_iff_not_or.mp e8gate.2.2.2.2) with uh1 | uh1
       ·linarith only[c,p,bb,e8gate.1,e8gate.2.1,n3,p9,p10,p11,p13,p15,p16,p17,r1,cmj,jy,ld,bd,pT,pW,new1,amt3,amt3,st3,uh1]
       ·rcases extra65.smallE8 with uh2 | uh2
        ·linarith only[c,p,bb,e8gate.1,e8gate.2.1,n3,p9,p10,p11,p13,p15,p16,p17,r1,cmj,jy,ld,bd,pT,pW,new1,amt3,amt3,st3,uh2]
        ·rcases (imp_iff_not_or.mp uh0) with uh3 | uh3
         ·linarith only[hz,c,p,bb,e8gate.1,n0,n3,p9,p10,p11,p13,p15,p16,p17,area,p191,m0,jf,ld,pR,pW,g0,new1,amt3,b3,st3,uh3]
         ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p15,p16,p17,mn,cmj,jy,ld,bd,pr1,pr3,pT,g0,new1,amt3,uh3]
     ·push Not at g0
      rcases qsharp with g1 | ⟨qSharpGuard0,g1⟩ | ⟨qSharpGuard0,qSharpGuard1,g1⟩
      ·push Not at g1
       linarith only[n3,p9,p10,p11,p13,p15,p16,p17,e8gate.1,c,p,bb,r1,marked,p191,m1,cmj,jy,ld,bd,pr2,pT,pF,pW,g1]
      ·push Not at g1
       linarith only[hz,c,p,bb,e8gate.1,n0,n3,p9,p10,p11,p13,p15,p16,p17,marked,p191,m0,pT,g0,g1,area]
      ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,marked,mn,cmj,jy,ld,bd,pr1,pr2,pr3,pT,g0,g1]
     ·push Not at g0
      rcases qnew with gnew | ⟨qNewGuard0,gnew⟩ | ⟨qNewGuard0,qNewGuard1,gnew⟩ | ⟨qNewGuard0,qNewGuard1,qNewGuard2,gnew,tiers77⟩
      ·push Not at gnew
       linarith only[c,p,bb,e8gate.1,n3,p9,p10,p11,p13,p15,p16,p17,p191,price.1,price.2,a4,m1,mn,cm,jf,ld,pr1,pT,g0,gnew,area,pureSubset]
      ·push Not at gnew
       linarith only[tight42,n0,n1,n3,r7,g0,gnew,area]
      ·push Not at gnew
       rcases (imp_iff_not_or.mp e8gate.2.2.2.2) with uh0 | uh0
       ·linarith only[qTopGuard0,uh0]
       ·rcases extra65.smallE8 with uh1 | uh1
        ·linarith only[qTopGuard0,uh1]
        ·rcases (imp_iff_not_or.mp uh0) with uh2 | uh2
         ·linarith only[tight42,n0,n1,n3,area,outerLe,price.1,gnew,uh2]
         ·rcases uh1 with uh3 | uh3
          ·rcases (imp_iff_not_or.mp uh2) with uh4 | uh4
           ·linarith only[hz,c,bb,n0,p9,p10,p12,p13,p15,p16,p17,odd,area,pureSubset,r6,marked,p189,cm,jy,oc,extra65.shortK9,b3,st0,st1,st2,uh3,uh4]
           ·linarith only[c,p,bb,n0,p9,p10,p12,p13,p15,p16,p17,area,pureSubset,p189,price.1,price.2,cm,jy,mc,oc,pr3,gnew,new1,amt3,b3,st0,st2,uh3,uh4]
          ·rcases (imp_iff_not_or.mp uh2) with uh4 | uh4
           ·rcases uh3 with uh5 | uh5
            ·linarith only[hz,c,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,r2,price.1,gnew,extra65.shortK9,uh4,uh5]
            ·rcases uh5 with uh6 | uh6
             ·linarith only[hz,c,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,marked,p189,cm,jy,ld,oc,pR,extra65.shortK9,b3,st1,st2,st3,uh6]
             ·rcases (not_and_or.mp uh6) with uh7 | uh7
              ·linarith only[bb,n3,p8,p9,p10,p13,p15,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh7]
              ·rcases (not_and_or.mp uh7) with uh8 | uh8
               ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh8]
               ·rcases (not_and_or.mp uh8) with uh9 | uh9
                ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh9]
                ·rcases (not_and_or.mp uh9) with uh10 | uh10
                 ·linarith only[bb,n3,p8,p9,p10,p13,p15,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh10]
                 ·rcases (not_and_or.mp uh10) with uh11 | uh11
                  ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh11]
                  ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,a3,a4,cm,mc,oc,pR,gnew,b3,st1,st2,st3,uh4,uh11]
           ·rcases uh3 with uh5 | uh5
            ·linarith only[hz,c,bb,n0,n3,p8,p9,p10,p12,p13,p15,p16,p17,area,r2,p191,price.1,m1,cm,jf,mc,pR,pW,gnew,new1,amt3,uh4,uh5]
            ·rcases uh5 with uh6 | uh6
             ·linarith only[hz,c,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,a4,cm,jf,ld,oc,pR,gnew,b3,st1,st2,st3,uh4,uh6]
             ·rcases (not_and_or.mp uh6) with uh7 | uh7
              ·linarith only[c,bb,n3,p8,p9,p10,p12,p13,p15,p16,p17,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh7]
              ·rcases (not_and_or.mp uh7) with uh8 | uh8
               ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh8]
               ·rcases (not_and_or.mp uh8) with uh9 | uh9
                ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh9]
                ·rcases (not_and_or.mp uh9) with uh10 | uh10
                 ·linarith only[c,bb,n3,p8,p9,p10,p12,p13,p15,p16,p17,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh10]
                 ·rcases (not_and_or.mp uh10) with uh11 | uh11
                  ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh11]
                  ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,a4,cm,jf,mc,oc,pR,gnew,new1,amt3,amt3,st1,st2,st3,uh11]
      ·rcases qsharp with g1 | ⟨qSharpGuard0,g1⟩ | ⟨qSharpGuard0,qSharpGuard1,g1⟩
       ·push Not at g1
        linarith only[g1,qTopGuard0]
       ·push Not at g1
        rcases (imp_iff_not_or.mp e8gate.2.2.1.2) with uh0 | uh0
        ·linarith only[c,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,r6,p191,price.1,a4,m1,jf,mc,pR,pW,g0,gnew,g1,new1,amt3,b3,st3,uh0]
        ·rcases tiers77 with uh1 | uh1
         ·linarith only[c,bb,p8,p9,p10,p12,p13,p15,p16,p17,area,r6,p189,p192,price.1,a3,a4,cm,jf,mc,pc,oc,pR,g0,g1,b3,st1,uh1]
         ·linarith only[c,bb,n0,n3,p8,p9,p10,p12,p13,p15,p16,p17,area,r6,p189,p192,a3,cm,jf,ld,mc,pR,pW,g0,g1,new1,amt3,uh1]
       ·rcases qsharp76 with gs | ⟨qSharp76Guard0,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2,gs⟩
        ·push Not at gs
         linarith only[gs,qTopGuard0]
        ·push Not at gs
         linarith only[n0,n1,n3,r7,price.1,g0,g1,gs,area,qSharpGuard1]
        ·push Not at gs
         linarith only[gs,qSharpGuard1]
        ·rcases (imp_iff_not_or.mp e8gate.2.2.1.2) with uh0 | uh0
         ·linarith only[c,p,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,r6,p191,price.1,a4,m1,jf,mc,pR,pW,g0,gnew,qSharpGuard1,g1,new1,amt3,b3,st3,uh0]
         ·rcases tiers77 with uh1 | uh1
          ·rcases extra65.smallE8 with uh2 | uh2
           ·linarith only[qTopGuard0,uh2]
           ·rcases uh2 with uh3 | uh3
            ·linarith only[c,p,bb,n0,p9,p10,p12,p13,p15,p16,p17,area,pureSubset,price.1,price.2,cm,jy,mc,oc,pr3,g0,gs,new1,amt3,amt3,b3,st0,st2,uh3]
            ·rcases uh3 with uh4 | uh4
             ·linarith only[c,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,r2,p191,price.1,m1,pT,g0,qSharpGuard1,gs,uh4]
             ·rcases uh4 with uh5 | uh5
              ·linarith only[hz,tight42,c,bb,p9,p10,p12,p13,p15,p16,p17,odd,area,pureSubset,outerNonneg,r6,mn,cm,jf,oc,qSharpGuard1,extra65.short41b,b3,st1,st2,st3,uh5]
              ·rcases (not_and_or.mp uh5) with uh6 | uh6
               ·linarith only[c,bb,n3,p8,p9,p10,p12,p13,p15,p16,p17,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh6]
               ·rcases (not_and_or.mp uh6) with uh7 | uh7
                ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh7]
                ·rcases (not_and_or.mp uh7) with uh8 | uh8
                 ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh8]
                 ·rcases (not_and_or.mp uh8) with uh9 | uh9
                  ·linarith only[c,bb,n3,p8,p9,p10,p12,p13,p15,p16,p17,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh9]
                  ·rcases (not_and_or.mp uh9) with uh10 | uh10
                   ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh10]
                   ·linarith only[c,bb,n3,p9,p10,p12,p13,p15,p16,p17,odd,area,p189,price.1,price.2,a4,cm,mc,pc,oc,pR,g0,new1,amt3,amt3,st1,st3,uh1,uh10]
          ·linarith only[c,p,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,area,r5,p191,p192,price.2,m1,cm,jy,mc,pR,g0,gs,extra65.cross3,amt3,st0,uh1]
     ·rcases qsharp with g1 | ⟨qSharpGuard0,g1⟩ | ⟨qSharpGuard0,qSharpGuard1,g1⟩
      ·push Not at g1
       linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,e8gate.1,c,p,bb,r3,r6,r7,p191,price.2,m0,m1,g0,g1]
      ·push Not at g1
       rcases qnew with gnew | ⟨qNewGuard0,gnew⟩ | ⟨qNewGuard0,qNewGuard1,gnew⟩ | ⟨qNewGuard0,qNewGuard1,qNewGuard2,gnew,tiers77⟩
       ·push Not at gnew
        linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p15,p16,p17,r6,p191,price.1,price.2,a4,m1,pT,g0,g1,gnew,area]
       ·push Not at gnew
        linarith only[hz,c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,r6,marked,p192,cm,jy,ld,pc,oc,pr1,pT,pW,g0,g1,gnew,area]
       ·push Not at gnew
        linarith only[c,bb,p9,p10,p12,p13,p15,p16,p17,r6,p192,p193,price.1,a3,a4,cm,mc,pc,oc,pF,pR,g0,g1,gnew,area,qTopGuard2]
       ·rcases qsharp76 with gs | ⟨qSharp76Guard0,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2,gs⟩
        ·push Not at gs
         linarith only[gs,qTopGuard0]
        ·push Not at gs
         linarith only[hz,c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r6,p192,price.1,cmj,jy,mc,pc,oc,pr3,g1,gnew,gs,area]
        ·push Not at gs
         rcases tiers77 with gl77 | gl77
         ·rcases extra65.smallE8 with uh0 | uh0
          ·linarith only[qTopGuard0,uh0]
          ·rcases uh0 with uh1 | uh1
           ·linarith only[hz,c,bb,n0,p9,p10,p12,p13,p15,p16,p17,odd,area,r6,marked,p189,cm,jy,bd,oc,g1,gl77,amt3,b3,st0,st1,st2,uh1]
           ·rcases uh1 with uh2 | uh2
            ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p15,p16,p17,area,r6,a1,price.1,cm,cmj,jy,bd,mc,pc,pr1,g1,gl77,amt3,st1,uh2]
            ·rcases uh2 with uh3 | uh3
             ·linarith only[hz,c,bb,n0,p9,p10,p12,p13,p15,p16,p17,odd,area,r6,p192,a3,a4,cm,jf,ld,oc,pR,qTopGuard2,gl77,b3,st1,st3,uh3]
             ·rcases (not_and_or.mp uh3) with uh4 | uh4
              ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,mc,pc,oc,pr3,pF,pW,g1,gl77,new1,amt3,b3,st1,st2,st3,uh4]
              ·rcases (not_and_or.mp uh4) with uh5 | uh5
               ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,a3,cm,jy,ld,mc,pc,oc,pr3,pF,g1,gl77,new1,amt3,b3,st1,st2,st3,uh5]
               ·rcases (not_and_or.mp uh5) with uh6 | uh6
                ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,a3,cm,jy,ld,mc,pc,oc,pr3,pF,g1,gl77,new1,amt3,b3,st1,st2,st3,uh6]
                ·rcases (not_and_or.mp uh6) with uh7 | uh7
                 ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,mc,pc,oc,pr3,pF,pW,g1,gl77,new1,amt3,b3,st1,st2,st3,uh7]
                 ·rcases (not_and_or.mp uh7) with uh8 | uh8
                  ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,a3,cm,jy,ld,mc,pc,oc,pr3,pF,g1,gl77,new1,amt3,b3,st1,st2,st3,uh8]
                  ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,a3,cm,jy,ld,mc,pc,oc,pr3,pF,g1,gl77,new1,amt3,b3,st1,st2,st3,uh8]
         ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p15,p16,p17,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,g1,gnew,gl77,area]
        ·rcases tiers77 with gl77 | gl77
         ·linarith only[g1,qSharp76Guard2]
         ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p15,p16,p17,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,g1,gnew,gl77,area]
      ·rcases qnew with gnew | ⟨qNewGuard0,gnew⟩ | ⟨qNewGuard0,qNewGuard1,gnew⟩ | ⟨qNewGuard0,qNewGuard1,qNewGuard2,gnew,tiers77⟩
       ·push Not at gnew
        linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r3,p191,a4,price.2,m1,cm,pc,oc,pT,pW,g0,g1,gnew]
       ·push Not at gnew
        linarith only[n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r3,r6,marked,mn,cm,jy,bd,pc,oc,pr1,pr2,pW,g0,g1,gnew]
       ·push Not at gnew
        linarith only[c,p,bb,p9,p10,p11,p13,p15,p16,p17,p193,price.1,price.2,a3,a4,cm,mc,pc,oc,pr3,pF,g0,g1,gnew,area,qTopGuard2]
       ·rcases qsharp76 with gs | ⟨qSharp76Guard0,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,gs⟩ | ⟨qSharp76Guard0,qSharp76Guard1,qSharp76Guard2,gs⟩
        ·push Not at gs
         linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r3,r7,p191,price.2,m0,m1,pT,g0,g1,gs]
        ·push Not at gs
         linarith only[n1,p9,p10,p11,p13,p15,p16,p17,e8gate.1,c,p,bb,r3,r6,price.1,mn,cm,cmj,jy,bd,pc,oc,pW,g1,gnew,gs]
        ·push Not at gs
         rcases tiers77 with gl77 | gl77
         ·linarith only[gs,qSharpGuard1]
         ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p15,p16,p17,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,gnew,gs,gl77,area]
        ·rcases tiers77 with gl77 | gl77
         ·rcases extra65.smallE8 with uh0 | uh0
          ·linarith only[qTopGuard0,uh0]
          ·rcases uh0 with uh1 | uh1
           ·linarith only[c,p,bb,n0,p9,p10,p11,p13,p15,p16,p17,marked,price.2,cm,jy,ld,mc,pc,oc,gs,gl77,new1,amt3,b3,st0,st2,st3,uh1]
           ·rcases uh1 with uh2 | uh2
            ·linarith only[c,p,bb,n1,n3,p9,p10,p11,p13,p15,p16,p17,r1,cmj,jy,ld,bd,mc,pc,pr3,pT,qSharp76Guard1,gs,gl77,b3,st1,uh2]
            ·rcases uh2 with uh3 | uh3
             ·linarith only[hz,tight42,c,bb,p9,p10,p12,p13,p15,p16,p17,odd,area,pureSubset,outerNonneg,r6,mn,cm,jf,oc,qSharpGuard1,extra65.short41b,b3,st1,st2,st3,uh3]
             ·rcases (not_and_or.mp uh3) with uh4 | uh4
              ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,mc,pc,oc,pr3,pF,pW,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh4]
              ·rcases (not_and_or.mp uh4) with uh5 | uh5
               ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,a3,cm,jy,ld,mc,pc,oc,pr3,pF,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh5]
               ·rcases (not_and_or.mp uh5) with uh6 | uh6
                ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,a3,cm,jy,ld,mc,pc,oc,pr3,pF,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh6]
                ·rcases (not_and_or.mp uh6) with uh7 | uh7
                 ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,mc,pc,oc,pr3,pF,pW,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh7]
                 ·rcases (not_and_or.mp uh7) with uh8 | uh8
                  ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,a3,cm,jy,ld,mc,pc,oc,pr3,pF,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh8]
                  ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,a3,cm,jy,ld,mc,pc,oc,pr3,pF,gl77,new1,amt3,b3,extra65.coreE8,st1,st2,st3,uh8]
         ·rcases extra65.smallE8 with uh0 | uh0
          ·linarith only[qTopGuard0,uh0]
          ·rcases uh0 with uh1 | uh1
           ·linarith only[c,p,bb,n0,p9,p10,p11,p13,p15,p16,p17,r6,marked,jy,jf,ld,pc,oc,gnew,gs,gl77,new1,amt3,b3,st0,st2,st3,uh1]
           ·rcases uh1 with uh2 | uh2
            ·linarith only[c,p,bb,n1,n3,p9,p10,p11,p13,p15,p16,p17,r1,cmj,jy,ld,bd,mc,pc,pr3,pT,gnew,qSharp76Guard1,gs,b3,st1,uh2]
            ·rcases uh2 with uh3 | uh3
             ·linarith only[hz,tight42,c,bb,p8,p9,p10,p12,p13,p15,p16,p17,area,pureSubset,outerNonneg,r6,mn,cm,jf,oc,g0,qSharpGuard1,gl77,b3,st1,st2,st3,uh3]
             ·rcases (not_and_or.mp uh3) with uh4 | uh4
              ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,pc,oc,pr1,pr3,pW,g0,gnew,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh4]
              ·rcases (not_and_or.mp uh4) with uh5 | uh5
               ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,pc,oc,pr1,pr3,pW,g0,gnew,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh5]
               ·rcases (not_and_or.mp uh5) with uh6 | uh6
                ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,pc,oc,pr1,pr3,pW,g0,gnew,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh6]
                ·rcases (not_and_or.mp uh6) with uh7 | uh7
                 ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,pc,oc,pr1,pr3,pW,g0,gnew,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh7]
                 ·rcases (not_and_or.mp uh7) with uh8 | uh8
                  ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,pc,oc,pr1,pr3,pW,g0,gnew,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh8]
                  ·linarith only[c,p,bb,n3,p9,p10,p11,p13,p15,p16,p17,cm,jy,ld,pc,oc,pr1,pr3,pW,g0,gnew,gl77,new1,amt3,b3,extra65.coreE8,st1,st3,uh8]
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[bb,c,extra65.crossPlus73,extra65.highPeak72,n0,n1,p,p10,p12,p13,p14,p15,p16,p17,p9,r0,s]

theorem uCBz {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤318958000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤322680000+1145*x 6)
  (extra65:StableGuard63 x z)
  (e8gate:uqt x z)
  (log:Bill x z):terminalPrices x z:=by
 unfold terminalPrices
 by_contra fail
 push Not at fail
 obtain ⟨direct,lead,even⟩:=fail
 rcases uAAX row with cc | ⟨c,p,bb⟩
 ·exact uCB0 row hz short39 tight42 cc direct lead even extra65 e8gate log
 ·exact uCB1 row hz short39 tight42 c p bb direct lead even extra65 e8gate log
end ProximityPrize.SubmissionBinaryLower.ucl
end
end UnitExpenseCut65
end ProofsFirstCharge69
