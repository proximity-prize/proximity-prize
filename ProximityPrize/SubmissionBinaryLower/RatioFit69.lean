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
 rcases pay with ⟨x9e1228,x9e1352,r0,⟨r1,r2⟩⟩|⟨f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨eE1089,⟨r20,r21,r22,r23,r24⟩⟩|⟨eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨x9e873,f676,⟨eE651,⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨x9e484,eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨x9e1079,f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨x9e1119,eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨x9e1160,f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨x9e1200,eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact uCda base gate (cash:=cash) x9e1228 r0 r1 r2
 ·exact uCdb base gate (cash:=cash) f1057 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCdi base gate (cash:=cash) f1095 r13 r14 r15 r16 r17 r18 r19
 ·exact uCdj base gate (cash:=cash) eE1089 r20 r21 r22 r23 r24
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
 rcases pay with ⟨x9e1228,x9e1352,r0,⟨r1,r2⟩⟩|⟨f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨eE1089,⟨r20,r21,r22,r23,r24⟩⟩|⟨eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨x9e873,f676,⟨eE651,⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨x9e484,eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨x9e1079,f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨x9e1119,eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨x9e1160,f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨x9e1200,eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact uCd4 gate fit mv bound cover x9e1352 r0 r1 r2
 ·exact uCd5 gate fit mv bound cover eE1150 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCeC gate fit mv bound cover eE1188 r13 r14 r15 r16 r17 r18 r19
 ·exact uCeD gate fit mv bound cover eE1089 r20 r21 r22 r23 r24
 ·exact uCeE gate fit mv bound cover eE532 r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCeF gate fit mv bound cover eE572 f595 r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCeG gate fit mv bound cover eE614 r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCeH gate fit mv bound cover x9e873 eE651 f676 r53 r54 r55 r56 r57 r58
 ·exact uCeI gate fit mv bound cover eE210 f229 r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact uCeJ gate fit mv bound cover eE249 f269 r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCd6 gate fit mv bound cover x9e484 eE290 r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact uCd7 gate fit mv bound cover f348 r88 r89 r90 r91 r92 r93
 ·exact uCd8 gate fit mv bound cover x9e1079 eE850 f878 r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact uCd9 gate fit mv bound cover x9e1119 eE887 r103 r104 r105 r106 r107 r108
 ·exact uCeA gate fit mv bound cover x9e1160 eE924 f954 r109 r110 r111 r112 r113 r114
 ·exact uCeB gate fit mv bound cover x9e1200 eE961 r115 r116 r117 r118 r119 r120
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsFirstCharge69
section UnitExpenseCut65
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
private theorem uCB0 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤318338000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤321973000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < 298743) (lead:leadingObjective x z < 301240) (even:uhL x z < 293169)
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
 unfold uqt at e8gate
 have qtop:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 22)+320*x 1≤450000000) ∨ ¬(0≤-88194358-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6) ∨ 1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+61167*x 25<318123911849:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 22)+600*x 1≤450000000) ∨ ¬(0≤-88194358-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+5504*x 6) ∨ (1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+106319*x 25<318724405652 ∧ (1000000*x 1+2561506*x 4+1280667*x 5-1201541*x 6+259001*x 20+182159*x 22+332575*x 24+106598*x 25<318266309764 ∨ 600000000*x 1+1536915000*x 4+768406200*x 5-720930600*x 6-620941824*x 20-666589224*x 22+199549800*x 24<173160413391200)):=by
  exact or_iff_not_imp_left.mpr fun h0 => or_iff_not_imp_left.mpr fun h1 =>
   or_iff_not_imp_left.mpr fun h2 => e8gate.2.2.1.2 (not_not.mp h0) (not_not.mp h1) (not_not.mp h2)
 have qsharp:¬(x 20+x 5≤80000) ∨ ¬(0≤811530378-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨ 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<290463018277:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5≤80000) ∨ ¬(2702*x 20+600*x 1≤270000000) ∨
     ¬(0≤811530378-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<291379486212:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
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
  | uAE5 more r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    simp only[qDegree,uDegree,yDegree] at more
    rcases more with more|more|more <;> linarith only[cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,r2,more,extra65.short41b,extra65.crossFour73,extra65.crossPlus73,n3,s,r0,extra65.cross22]
  | uAE4 j cap short76 ht low j48 axis step pay =>
    rcases pay with ⟨r0,r1,r9⟩
    simp only[F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1 r9
    rcases cap with cap | cap | cap <;> rcases axis with axis | axis <;> rcases step with step | step <;>
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,j48,r0,cap,step,extra65.nqFour76,extra65.short41b,axis,extra65.wr72,extra65.crossFour73,extra65.crossPlus73,low,r1,extra65.cross3,extra65.crossEven73,ht,extra65.cross13,short76,r9,n3,extra65.crossRear9]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | a0
    ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,s,extra65.cross3,r2,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,p17,extra65.wr72,r1,r2,a0]
    ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r1,r2,a0,extra65.nqFour76,r3]
  | f3log73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[cc,extra65.short41b,n0,n1,p10,p11,p13,p14,p15,p16,p17,p9,r0]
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
    linarith only[cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,extra65.wr72,extra65.nqFour76,extra65.crossPlus73,r0]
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
  | uAQK cut74 more9 r1 =>
    unfold qDegree uDegree yDegree at cut74 more9 r1
    have ks9:=extra65.shortK9
    rcases more9 with r9|r9|⟨step9,r9⟩|⟨dd9,step9,r9⟩|⟨dd9,step9,r9⟩
    ·linarith only[cc,p9,p10,p11,p13,p14,p15,p16,p17,odd,r1,extra65.short41b,extra65.wr72,ks9,r9]
    ·linarith only[cc,n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.wr72,ks9,r9]
    ·linarith only[cc,n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,extra65.short41b,extra65.wr72,step9,r9]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,p17,step9,ks9,r9]
    ·linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p15,p16,r1,extra65.wr72,step9,ks9,dd9,r9]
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
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,extra65.wr72,r0]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    rcases r0 with r0|r0 <;>linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,r0,extra65.short63,cc,p13,p16,p17,extra65.highPeak72]
  | uAQG cut74 r1 =>
    unfold qDegree at cut74 r1
    unfold uDegree at cut74 r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a1⟩
    linarith only[n0,p8,p9,p10,p11,p14,p15,p17,a0,a1,extra65.wr72,extra65.short63,r1]
  | uAQF cut74 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a2|a2⟩
    ·linarith only[n0,n1,p9,p10,p15,p17,odd,s,r1,a0,a2,e8gate.2.1,extra65.highPeak72,extra65.crossPlus73]
    ·linarith only[p8,p11,a2]
  | u3lo63 j8 cut74 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1,a75,u9⟩ | ⟨u9,a0⟩
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith only[cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,r3,r5,g0,extra65.short63]
     ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,r2,g0,extra65.wr72,extra65.short63,u9]
     ·linarith only[n0,n1,p8,p9,p10,p11,p15,p17,r2,r3,g0,extra65.wr72,extra65.short63,u9]
     ·linarith only[cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,r3,r5,g0,extra65.short63]
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith only[u9,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,p17,r2,r3,r5,extra65.short63,extra65.wr72,extra65.highPeak72,cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,a0,g0,extra65.short41b,extra65.wr72,extra65.short63]
     ·linarith only[u9,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,p17,r2,r3,r5,extra65.short63,extra65.wr72,extra65.highPeak72,cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,r2,r5,g0,extra65.short63]
     ·linarith only[u9,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,p17,r2,r3,r5,extra65.short63,extra65.wr72,extra65.highPeak72,cc,n0,p9,p10,p11,p13,p15,p16,p17,r2,r5,a0,g0,extra65.short41b,extra65.wr72,extra65.short63]
     ·linarith only[u9,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,p17,r2,r3,r5,extra65.short63,extra65.wr72,extra65.highPeak72,cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,r3,r5,g0,extra65.short63]
  | u3hi63 r0 h75 r1 =>
    unfold yDegree at h75
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at r0 r1
    linarith only[n0,p8,p9,p10,p11,p14,p15,p17,h75,r1,extra65.highPeak72]
  | e8lo63 cut74 r1 r2 r3 r4 r5 r6 r7 marked =>
    unfold qDegree at cut74 r1 r2 r3 r4 r5
    unfold uDegree at cut74 r1 r2 r3 r4 r5
    unfold yDegree at cut74 r1 r2 r3 r4 r5
    rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|⟨⟨a1,a2,p189,p191,p192,p193,joint,price,shared⟩,⟨a3,a4⟩⟩⟩
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,odd,cc,extra65.short63,extra65.crossPlus73,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,extra65.wr72,e8gate.1,r1,a0,a1]
    ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,extra65.cross3,extra65.cross22,r1,a0,a1]
    ·have m0 : min (x 22) ((x 8-z)/4) ≤ (x 8-z)/4 := min_le_right _ _
     have m1 : min (x 22) ((x 8-z)/4) ≤ x 22 := min_le_left _ _
     obtain ⟨cr,mk,pu,ou,j8,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3,pT,pF,pR,pW⟩:=shared
     simp only [e8JointBudget,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3 pT pF pR pW
     simp only [e8GlobalPrice,qDegree,uDegree,yDegree] at price
     simp only [e8Joint,e8JointRate,e8JointBudget,qDegree,uDegree,yDegree] at joint
     rcases qtop with g0 | g0 | g0 | g0
     ·push Not at g0
      rcases qsharp with g1 | g1 | g1
      ·push Not at g1
       linarith only[n3,p9,p10,p11,p13,p14,p15,p16,p17,e8gate.1,cc,r1,marked,p191,m1,cmj,jy,jf,ld,bd,pT,pF,pW,g1]
      ·push Not at g1
       linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,hz,e8gate.1,cc,p191,m0,mn,cm,jf,ld,pr1,pT,g0,g1]
      ·linarith only[n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,r1,p191,m0,mn,cmj,jy,ld,bd,pr1,pr2,pT,g0,g1]
     ·push Not at g0
      rcases qsharp with g1 | g1 | g1
      ·push Not at g1
       linarith only[n3,p9,p10,p11,p13,p14,p15,p16,p17,e8gate.1,cc,r1,marked,p191,m1,cmj,jy,jf,ld,bd,pT,pF,pW,g1]
      ·push Not at g1
       linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,hz,e8gate.1,cc,marked,p191,m0,mn,cm,jf,ld,pr1,pT,g0,g1]
      ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,cc,marked,mn,cmj,jy,ld,bd,pr1,pr2,pr3,pT,g0,g1]
     ·push Not at g0
      rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
      ·push Not at gnew
       linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,e8gate.1,cc,p189,p191,price.1,m1,cm,jf,bd,mc,oc,pr2,pT,pR,g0,gnew]
      ·push Not at gnew
       linarith only[n0,n1,n3,tight42,r7,g0,gnew]
      ·push Not at gnew
       linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,odd,extra65.wr72,e8gate.1,cc,a0,p189,price.1,cm,jf,ld,mc,oc,pr2,pR,gnew]
      ·rcases qsharp with g1 | g1 | g1
       ·push Not at g1
        linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,e8gate.1,cc,r6,p191,a4,price.1,price.2,m1,g0,gnew,g1]
       ·push Not at g1
        linarith only[n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,p189,p192,p193,a3,price.1,cm,mc,oc,pR,g0,gnew,g1]
       ·rcases qsharp76 with gs | gs | gs | gs
        ·push Not at gs
         linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,p191,a4,price.1,price.2,m1,g0,gnew,g1,gs]
        ·push Not at gs
         linarith only[n0,n1,n3,tight42,r7,price.1,g0,gs]
        ·push Not at gs
         linarith only[n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,p189,p192,p193,a3,price.1,cm,mc,oc,pR,g0,gnew,gs]
        ·linarith only[p9,p10,p11,p13,p15,p16,p17,odd,e8gate.1,cc,r6,p193,a3,price.1,price.2,cm,mc,oc,pR,g0,gnew,g1,gs]
     ·rcases qsharp with g1 | g1 | g1
      ·push Not at g1
       linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,e8gate.1,cc,r3,r6,r7,p191,price.2,m0,m1,g0,g1]
      ·push Not at g1
       rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
       ·push Not at gnew
        linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,p191,a4,price.1,price.2,m1,pT,g0,g1,gnew]
       ·push Not at gnew
        linarith only[n3,p9,p10,p11,p13,p14,p15,p16,p17,hz,cc,r6,marked,p192,cm,jy,ld,pc,oc,pr1,pT,pW,g0,g1,gnew]
       ·push Not at gnew
        linarith only[n1,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,p189,p192,p193,a3,price.1,cm,mc,oc,pR,g0,g1,gnew]
       ·rcases qsharp76 with gs | gs | gs | gs
        ·push Not at gs
         linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,hz,cc,r6,p191,a4,price.2,m0,m1,g0,g1,gs]
        ·push Not at gs
         linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,odd,hz,cc,r6,p192,price.1,cmj,jy,mc,pc,oc,pr3,g1,gnew,gs]
        ·push Not at gs
         rcases tiers77 with gl77 | gl77
         ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,a1,p189,p192,a3,price.1,cm,mc,pc,oc,pr3,pF,g1,gl77]
         ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,g1,gnew,gl77]
        ·rcases tiers77 with gl77 | gl77
         ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,a1,p189,p192,a3,price.1,cm,mc,pc,oc,pr3,pF,g1,gl77]
         ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,g1,gnew,gl77]
      ·rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
       ·push Not at gnew
        linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,r3,r6,p191,a4,price.2,m0,m1,g0,g1,gnew]
       ·push Not at gnew
        linarith only[n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,r3,r6,marked,mn,cm,jy,jf,bd,pc,oc,pr2,pW,g0,g1,gnew]
       ·push Not at gnew
        linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,e8gate.1,cc,r6,p189,p193,price.1,price.2,cm,jy,mc,pc,oc,pr2,pR,g0,gnew]
       ·rcases qsharp76 with gs | gs | gs | gs
        ·push Not at gs
         linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,r3,r7,p191,price.2,m0,m1,cm,jf,ld,pc,pr1,g0,g1,gs]
        ·push Not at gs
         linarith only[n1,p9,p10,p11,p13,p14,p15,p16,p17,e8gate.1,cc,r3,r6,price.1,mn,cm,cmj,jy,bd,pc,oc,pW,g1,gnew,gs]
        ·push Not at gs
         rcases tiers77 with gl77 | gl77
         ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,a1,p189,p192,a3,price.1,cm,mc,pc,oc,pr3,pF,gs,gl77]
         ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,gnew,gs,gl77]
        ·rcases tiers77 with gl77 | gl77
         ·linarith only[p9,p10,p11,p13,p15,p16,p17,odd,e8gate.1,cc,r6,p193,a3,price.2,cm,mc,pc,oc,pr3,pF,pR,g1,gs,gl77]
         ·linarith only[p9,p10,p11,p13,p14,p15,p16,p17,cc,r6,marked,a1,cm,jy,jf,ld,mc,pc,oc,pr2,pr3,pW,gnew,gs,gl77]
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    unfold terminalSmall.FirstPlaneUpper terminalSmall.uAoe terminalSmall.uAof at firstPlane
    rcases firstPlane with plane | plane <;> linarith only[cc,extra65.crossPlus73,extra65.highPeak72,n0,n1,odd,p10,p12,p14,p15,p16,p17,p9,plane,r0,s]
private theorem uCB1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤318338000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤321973000+1145*x 6)
  (c:terminalSmall.umR x) (p:terminalSmall.utU x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < 298743) (lead:leadingObjective x z < 301240) (even:uhL x z < 293169)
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
 unfold uqt at e8gate
 have qtop:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 22)+320*x 1≤450000000) ∨ ¬(0≤-88194358-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6) ∨ 1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+61167*x 25<318123911849:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 22)+600*x 1≤450000000) ∨ ¬(0≤-88194358-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+5504*x 6) ∨ (1000000*x 1+2561525*x 4+1280677*x 5-1201551*x 6+257936*x 20+181857*x 22+332583*x 24+106319*x 25<318724405652 ∧ (1000000*x 1+2561506*x 4+1280667*x 5-1201541*x 6+259001*x 20+182159*x 22+332575*x 24+106598*x 25<318266309764 ∨ 600000000*x 1+1536915000*x 4+768406200*x 5-720930600*x 6-620941824*x 20-666589224*x 22+199549800*x 24<173160413391200)):=by
  exact or_iff_not_imp_left.mpr fun h0 => or_iff_not_imp_left.mpr fun h1 =>
   or_iff_not_imp_left.mpr fun h2 => e8gate.2.2.1.2 (not_not.mp h0) (not_not.mp h1) (not_not.mp h2)
 have qsharp:¬(x 20+x 5≤80000) ∨ ¬(0≤811530378-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨ 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<290463018277:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5≤80000) ∨ ¬(2702*x 20+600*x 1≤270000000) ∨
     ¬(0≤811530378-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<291379486212:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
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
    ·linarith only[n0,n1,n3,p9,p11,p12,p13,p16,p17,short39,direct,c,p,r1,r2,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p15,p16,c,p,extra65.cross13,r1,r2,r3,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p16,short39,even,c,p,bb,r2,a0,p15,p17,extra65.short41b,extra65.nqFour76]
  | uAE5 more r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    simp only[qDegree,uDegree,yDegree] at more
    rcases more with more|more|more <;> linarith only[bb,n0,n1,p8,p9,p10,p13,p14,p15,p17,r2,more,extra65.wr72,extra65.crossEven73,extra65.crossPlus73,n3,s,r0,extra65.short41b,extra65.cross22,c,p,p11,p16,extra65.crossFour73]
  | uAE4 j cap short76 ht low j48 axis step pay =>
    rcases pay with ⟨r0,r1,r9⟩
    simp only[F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1 r9
    rcases cap with cap | cap | cap <;> rcases axis with axis | axis <;> rcases step with step | step <;>
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,j48,r0,cap,step,extra65.nqFour76,extra65.short41b,axis,extra65.wr72,extra65.crossFour73,extra65.crossPlus73,low,r1,extra65.cross3,extra65.crossEven73,ht,extra65.cross13,short76,c,p,bb,p13,p16,extra65.crossRear9]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | a0
    ·linarith only[n0,n1,n3,p9,p11,p12,p13,p16,s,c,p,bb,extra65.crossFour68,r1,r2,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,c,p,bb,extra65.short41b,r1,r2,a0]
    ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p12,p13,p15,p16,p17,r2,a0,extra65.nqFour76,r3]
  | f3log73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[c,p,bb,n0,n1,p9,p10,p11,p14,p15,p16,p17,r0,extra65.short41b]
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
    linarith only[c,p,bb,n0,n1,p9,p10,p11,p14,p15,p16,p17,extra65.wr72,extra65.nqFour76,extra65.crossPlus73,r0]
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
  | uAQK cut74 more9 r1 =>
    unfold qDegree uDegree yDegree at cut74 more9 r1
    have ks9:=extra65.shortK9
    rcases more9 with r9|r9|⟨step9,r9⟩|⟨dd9,step9,r9⟩|⟨dd9,step9,r9⟩
    ·linarith only[c,p,bb,p9,p10,p11,p13,p14,p15,p16,p17,r1,extra65.short41b,extra65.wr72,ks9,r9]
    ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p15,p16,p17,extra65.wr72,ks9,r9]
    ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.short41b,extra65.wr72,step9,r9]
    ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,step9,ks9,dd9,r9]
    ·linarith only[hz,c,p,bb,n0,p9,p10,p11,p13,p14,p15,p16,r1,extra65.short41b,extra65.wr72,step9,r9]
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
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,extra65.wr72,r0]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    rcases r0 with r0|r0 <;>linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,r0,extra65.short63,c,p,bb,p13,p16,p17,s]
  | uAQG cut74 r1 =>
    unfold qDegree at cut74 r1
    unfold uDegree at cut74 r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a1⟩
    linarith only[c,p,n0,n1,p8,p9,p10,p11,p13,p15,p16,p17,a0,extra65.wr72,extra65.short63,r1]
  | uAQF cut74 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a2|a2⟩
    ·linarith only[n0,n1,p9,p10,p15,p17,odd,s,r1,a0,a2,e8gate.2.1,extra65.highPeak72,extra65.crossPlus73]
    ·linarith only[p8,p11,a2]
  | u3lo63 j8 cut74 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1,a75,u9⟩ | ⟨u9,a0⟩
    ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p15,p16,p17,r2,r3,extra65.wr72,extra65.short63,u9]
    ·linarith only[u9,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,p17,r2,r3,r5,extra65.short63,extra65.wr72,extra65.highPeak72,c,p,bb,n0,n1,p9,p11,p13,p16,p17,odd,r2,r5,a0,extra65.wr72,extra65.short63]
  | u3hi63 r0 h75 r1 =>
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
    ·linarith only[n0,n1,p8,p9,p13,p14,p15,p17,s,bb,extra65.short41b,extra65.crossFour68,r1,a0,a1]
    ·have m0 : min (x 22) ((x 8-z)/4) ≤ (x 8-z)/4 := min_le_right _ _
     have m1 : min (x 22) ((x 8-z)/4) ≤ x 22 := min_le_left _ _
     obtain ⟨cr,mk,pu,ou,j8,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3,pT,pF,pR,pW⟩:=shared
     simp only [e8JointBudget,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3 pT pF pR pW
     simp only [e8GlobalPrice,qDegree,uDegree,yDegree] at price
     simp only [e8Joint,e8JointRate,e8JointBudget,qDegree,uDegree,yDegree] at joint
     rcases qtop with g0 | g0 | g0 | g0
     ·push Not at g0
      linarith only[n3,p9,p10,p11,p13,p15,p16,p17,e8gate.1,c,p,bb,r1,cm,cmj,jy,ld,bd,pr2,pT,pF,pW,g0]
     ·push Not at g0
      rcases qsharp with g1 | g1 | g1
      ·push Not at g1
       linarith only[n3,p9,p10,p11,p13,p15,p16,p17,e8gate.1,c,p,bb,r1,marked,p191,m1,cmj,jy,ld,bd,pr2,pT,pF,pW,g1]
      ·push Not at g1
       linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,hz,e8gate.1,c,p,bb,marked,p191,m0,pT,g0,g1]
      ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,marked,mn,cmj,jy,ld,bd,pr1,pr2,pr3,pT,g0,g1]
     ·push Not at g0
      rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
      ·push Not at gnew
       linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,e8gate.1,c,p,bb,p191,price.1,m1,mn,cm,jf,ld,bd,oc,pr2,pT,g0,gnew]
      ·push Not at gnew
       linarith only[n0,n1,n3,tight42,r7,g0,gnew]
      ·push Not at gnew
       linarith only[n0,n1,p8,p10,p12,p13,p15,p16,p17,odd,extra65.wr72,e8gate.1,c,bb,a0,p189,price.1,cm,jf,ld,mc,oc,pr2,pR,gnew]
      ·rcases qsharp with g1 | g1 | g1
       ·push Not at g1
        linarith only[n0,n3,p8,p9,p10,p13,p15,p16,p17,e8gate.1,c,p,bb,r6,p191,a4,price.1,price.2,m1,g0,gnew,g1]
       ·push Not at g1
        linarith only[n1,p8,p9,p10,p12,p13,p15,p16,p17,c,bb,r6,p189,p192,p193,a3,price.1,cm,mc,oc,pR,g0,gnew,g1]
       ·rcases qsharp76 with gs | gs | gs | gs
        ·push Not at gs
         linarith only[n0,n3,p8,p9,p10,p13,p15,p16,p17,c,p,bb,r6,p191,a4,price.1,price.2,m1,g0,gnew,g1,gs]
        ·push Not at gs
         linarith only[n0,n1,n3,tight42,r7,price.1,g0,gs]
        ·push Not at gs
         linarith only[n1,p8,p9,p10,p12,p13,p15,p16,p17,c,bb,r6,p189,p192,p193,a3,price.1,cm,mc,oc,pR,g0,gnew,gs]
        ·linarith only[p8,p9,p10,p13,p15,p16,p17,e8gate.1,c,p,bb,r6,p193,a3,price.1,price.2,cm,mc,oc,pR,g0,gnew,g1,gs]
     ·rcases qsharp with g1 | g1 | g1
      ·push Not at g1
       linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,e8gate.1,c,p,bb,r3,r6,r7,p191,price.2,m0,m1,g0,g1]
      ·push Not at g1
       rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
       ·push Not at gnew
        linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r6,p191,a4,price.1,price.2,m1,pT,g0,g1,gnew]
       ·push Not at gnew
        linarith only[n3,p9,p10,p11,p13,p15,p16,p17,hz,c,p,bb,r6,marked,p192,cm,jy,ld,pc,oc,pr1,pT,pW,g0,g1,gnew]
       ·push Not at gnew
        linarith only[n1,p8,p9,p10,p13,p15,p16,p17,c,p,bb,r6,p189,p192,p193,a3,price.1,cm,mc,oc,pR,g0,g1,gnew]
       ·rcases qsharp76 with gs | gs | gs | gs
        ·push Not at gs
         linarith only[n0,n3,p8,p9,p10,p13,p15,p16,p17,hz,c,p,bb,r6,p191,a4,price.2,m0,m1,g0,g1,gs]
        ·push Not at gs
         linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,hz,c,p,bb,r6,p192,price.1,cmj,jy,mc,pc,oc,pr3,g1,gnew,gs]
        ·push Not at gs
         rcases tiers77 with gl77 | gl77
         ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r6,a1,p189,p192,a3,price.1,cm,mc,pc,oc,pr3,pF,g1,gl77]
         ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,g1,gnew,gl77]
        ·rcases tiers77 with gl77 | gl77
         ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r6,a1,p189,p192,a3,price.1,cm,mc,pc,oc,pr3,pF,g1,gl77]
         ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,g1,gnew,gl77]
      ·rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
       ·push Not at gnew
        linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r3,p191,a4,price.2,m1,cm,pc,oc,pT,pW,g0,g1,gnew]
       ·push Not at gnew
        linarith only[n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r3,r6,marked,mn,cm,jy,bd,pc,oc,pr1,pr2,pW,g0,g1,gnew]
       ·push Not at gnew
        linarith only[n0,p8,p10,p12,p13,p15,p16,p17,odd,e8gate.1,c,bb,r6,p189,p193,price.1,price.2,cm,jy,mc,pc,oc,pr2,pR,g0,gnew]
       ·rcases qsharp76 with gs | gs | gs | gs
        ·push Not at gs
         linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r3,r7,p191,price.2,m0,m1,pT,g0,g1,gs]
        ·push Not at gs
         linarith only[n1,p9,p10,p11,p13,p15,p16,p17,e8gate.1,c,p,bb,r3,r6,price.1,mn,cm,cmj,jy,bd,pc,oc,pW,g1,gnew,gs]
        ·push Not at gs
         rcases tiers77 with gl77 | gl77
         ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r6,a1,p189,p192,a3,price.1,cm,mc,pc,oc,pr3,pF,gs,gl77]
         ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,c,p,bb,r6,a1,p192,a3,cm,ld,pc,oc,pr3,pW,gnew,gs,gl77]
        ·rcases tiers77 with gl77 | gl77
         ·linarith only[p9,p10,p11,p13,p15,p16,p17,e8gate.1,c,p,bb,r6,p193,a3,price.2,cm,mc,pc,oc,pr3,pF,pR,g1,gs,gl77]
         ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,c,p,bb,marked,a1,a3,cm,cmj,jy,ld,pc,oc,pr2,pr3,pW,gnew,gs,gl77]
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[bb,c,extra65.crossPlus73,extra65.highPeak72,n0,n1,p,p10,p12,p13,p14,p15,p16,p17,p9,r0,s]

theorem uCBz {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤318338000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤321973000+1145*x 6)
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
