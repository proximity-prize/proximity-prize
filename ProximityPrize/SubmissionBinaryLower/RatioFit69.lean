import ProximityPrize.SubmissionBinaryLower.EdgeProof74x8
import ProximityPrize.SubmissionBinaryLower.LongProof74
import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uB8z {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:up6 x 0 0 cash) : FitsBare69 x z := by
 rcases pay with ⟨r0,⟨r1,r2⟩⟩|⟨f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨eE1089,⟨r20,r21,r22,r23,r24⟩⟩|⟨eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨f676,⟨eE651,⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact uCda base gate (cash:=cash) r0 r1 r2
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
 {cash:ℚ} (pay:up6 x db (2*dt+du) cash) (cover:cash≤back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with ⟨r0,⟨r1,r2⟩⟩|⟨f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨eE1089,⟨r20,r21,r22,r23,r24⟩⟩|⟨eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨f676,⟨eE651,⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact uCd4 gate fit mv bound cover r0 r1 r2
 ·exact uCd5 gate fit mv bound cover eE1150 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCeC gate fit mv bound cover eE1188 r13 r14 r15 r16 r17 r18 r19
 ·exact uCeD gate fit mv bound cover eE1089 r20 r21 r22 r23 r24
 ·exact uCeE gate fit mv bound cover eE532 r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCeF gate fit mv bound cover eE572 f595 r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCeG gate fit mv bound cover eE614 r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCeH gate fit mv bound cover eE651 f676 r53 r54 r55 r56 r57 r58
 ·exact uCeI gate fit mv bound cover eE210 f229 r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact uCeJ gate fit mv bound cover eE249 f269 r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCd6 gate fit mv bound cover eE290 r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact uCd7 gate fit mv bound cover f348 r88 r89 r90 r91 r92 r93
 ·exact uCd8 gate fit mv bound cover eE850 f878 r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact uCd9 gate fit mv bound cover eE887 r103 r104 r105 r106 r107 r108
 ·exact uCeA gate fit mv bound cover eE924 f954 r109 r110 r111 r112 r113 r114
 ·exact uCeB gate fit mv bound cover eE961 r115 r116 r117 r118 r119 r120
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
  (short39:1000*x 1+1300*(2*x 4+x 5)≤317720000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤321267000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < 298123) (lead:leadingObjective x z < 300586) (even:uhL x z < 292608)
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
 have qtop:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 5)+320*x 1≤450000000) ∨ ¬(0≤-84230722-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6) ∨ 1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<317603000000:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 5)+600*x 1≤450000000) ∨ ¬(0≤-84230722-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+5504*x 6) ∨ 1000000*x 1+2561511*x 4+1280670*x 5-1201552*x 6+257821*x 20+181824*x 22+332584*x 24+106288*x 25<318487000000:=by
  have g:=e8gate.2.2.1.2
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qsharp:¬(x 20+x 5≤80000) ∨ ¬(0≤811530378-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨ 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<289939000000:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5≤80000) ∨ ¬(2702*x 20+600*x 1≤270000000) ∨
     ¬(0≤811530378-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<290970000000:=by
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
    ·linarith only[n0,n1,p9,p10,p14,p15,p17,s,hz,extra65.crossFour68,r2,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,cc,extra65.cross13,r1,r2,r3,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,hz,cc,extra65.cross13,r2,a0]
  | uAE5 more r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    simp only[qDegree,uDegree,yDegree] at more
    rcases more with more|more|more <;> linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | uAE4 j cap short76 ht low j48 axis step pay =>
    rcases pay with ⟨r0,r1⟩
    simp only[F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1
    rcases cap with cap | cap | cap <;> rcases axis with axis | axis <;> rcases step with step | step <;>
    linarith [extra65.nqFour76,e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | a0
    ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,s,extra65.cross3,r2,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,p17,extra65.wr72,r1,r2,a0]
    ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,cc,extra65.short41b,extra65.cross15,extra65.nqFour76,r1,r2,a0]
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
    linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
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
  | uAQK cut74 r1 =>
    unfold qDegree at cut74 r1
    unfold uDegree at cut74 r1
    unfold yDegree at cut74 r1
    have a0:=cut74
    linarith only[cc,extra65.short41b,extra65.wr72,n0,odd,p10,p11,p13,p14,p15,p16,p17,p9,r1,short39]
  | hPayNon73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | hPayNo73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,short39,r0]
  | hPayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[extra65.short41b,n0,n1,n3,r0,p10,p11,p14,p15,p17,p8,p9,s]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    rcases r0 with r0|r0 <;>linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | uAQG cut74 r1 =>
    unfold qDegree at cut74 r1
    unfold uDegree at cut74 r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a1⟩
    linarith only[a0,a1,extra65.short63,p10,p11,p14,p15,p17,p8,p9,r1,s,short39]
  | uAQF cut74 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a2|a2⟩
    ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
    ·linarith only[p8,p11,a2]
  | u3lo63 j8 cut74 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1,a75⟩ | a0
    ·rcases r4 with g0 | g0 | g0 | g0 <;> linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
     ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
     ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
     ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | u3hi63 r0 h75 r1 =>
    unfold yDegree at h75
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at r0 r1
    linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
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
     rcases qtop with g0 | g0 | g0 | g0
     ·rcases qsharp with qs|qs|qs
      ·push_neg at qs
       linarith only[cc,e8gate.2.1,n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,r1,extra65.crossEven73,extra65.crossPlus73,qs]
      ·push_neg at g0 qs
       unfold e8Joint e8JointRate e8JointBudget qDegree uDegree yDegree at joint
       linarith only[hz,cc,e8gate.1,n0,n3,p9,p10,p11,p13,p15,p16,p17,r1,a0,g0,joint.1,qs]
      ·push_neg at g0
       unfold e8Joint e8JointRate e8JointBudget qDegree uDegree yDegree at joint
       linarith only[cc,e8gate.1,n0,p9,p10,p11,p13,p14,p15,p16,p17,r1,a0,g0,extra65.cross22,joint.2,qs]
     ·obtain ⟨cr,mk,pu,ou,j8,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3⟩:=shared
      simp only [e8JointBudget,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3
      rcases qsharp with qs|qs|qs <;> (try push Not at qs) <;> (try push Not at g0) <;>
        linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,
          extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,
          extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73,price.1]
     ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
     ·rcases qsharp with g1 | g1 | g1
      ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,hz,cc,extra65.crossEven73,e8gate.1,r1,g1]
      ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
      ·rcases qnew with gnew|gnew|gnew|gnew
       ·(unfold e8GlobalPrice uDegree qDegree yDegree at price; linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73,price.1,price.2])
       ·(unfold e8GlobalPrice uDegree qDegree yDegree at price; linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73,price.1,price.2])
       ·(unfold e8GlobalPrice uDegree qDegree yDegree at price; linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73,price.1,price.2])
       ·obtain ⟨cr,mk,pu,ou,j8,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3⟩:=shared
        simp only [e8JointBudget,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3
        simp only [e8GlobalPrice,qDegree,uDegree,yDegree] at price
        rcases qsharp76 with gs|gs|gs|gs <;> (try push Not at gs) <;> linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73,price.1,price.2,extra65.nqFour76]
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    unfold terminalSmall.FirstPlaneUpper terminalSmall.uAoe terminalSmall.uAof at firstPlane
    rcases firstPlane with plane | plane <;> linarith only[cc,extra65.crossPlus73,extra65.highPeak72,n0,n1,odd,p10,p12,p14,p15,p16,p17,p9,plane,r0,s]
private theorem uCB1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤317720000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤321267000+1145*x 6)
  (c:terminalSmall.umR x) (p:terminalSmall.utU x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < 298123) (lead:leadingObjective x z < 300586) (even:uhL x z < 292608)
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
 have qtop:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 5)+320*x 1≤450000000) ∨ ¬(0≤-84230722-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6) ∨ 1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<317603000000:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 5)+600*x 1≤450000000) ∨ ¬(0≤-84230722-x 1+7296*(x 20+x 22)+600*x 25-756*x 4-756*x 5+5504*x 6) ∨ 1000000*x 1+2561511*x 4+1280670*x 5-1201552*x 6+257821*x 20+181824*x 22+332584*x 24+106288*x 25<318487000000:=by
  have g:=e8gate.2.2.1.2
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qsharp:¬(x 20+x 5≤80000) ∨ ¬(0≤811530378-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨ 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<289939000000:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5≤80000) ∨ ¬(2702*x 20+600*x 1≤270000000) ∨
     ¬(0≤811530378-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<290970000000:=by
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
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p16,short39,even,c,p,bb,r2,a0]
  | uAE5 more r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    simp only[qDegree,uDegree,yDegree] at more
    rcases more with more|more|more <;> linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | uAE4 j cap short76 ht low j48 axis step pay =>
    rcases pay with ⟨r0,r1⟩
    simp only[F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1
    rcases cap with cap | cap | cap <;> rcases axis with axis | axis <;> rcases step with step | step <;>
    linarith [extra65.nqFour76,e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | a0
    ·linarith only[n0,n1,n3,p9,p11,p12,p13,p16,s,c,p,bb,extra65.crossFour68,r1,r2,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,c,p,bb,extra65.short41b,r1,r2,a0]
    ·linarith only[n0,n3,p9,p10,p11,p15,p16,p17,c,p,bb,extra65.short41b,extra65.cross15,extra65.nqFour76,r1,r2,a0]
  | f3log73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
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
    linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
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
  | uAQK cut74 r1 =>
    unfold qDegree at cut74 r1
    unfold uDegree at cut74 r1
    unfold yDegree at cut74 r1
    have a0:=cut74
    linarith only[bb,c,extra65.short41b,extra65.wr72,n0,p,p10,p11,p13,p14,p15,p16,p17,p9,r1,short39]
  | hPayNon73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | hPayNo73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,short39,r0]
  | hPayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[c,extra65.short41b,n0,n1,n3,r0,p,p10,p11,p13,p14,p15,p16,p17,p8,p9]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    rcases r0 with r0|r0 <;>linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | uAQG cut74 r1 =>
    unfold qDegree at cut74 r1
    unfold uDegree at cut74 r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a1⟩
    linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | uAQF cut74 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a2|a2⟩
    ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
    ·linarith only[p8,p11,a2]
  | u3lo63 j8 cut74 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1,a75⟩ | a0
    ·rcases r4 with g0 | g0 | g0 | g0 <;> linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
    ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
  | u3hi63 r0 h75 r1 =>
    unfold yDegree at h75
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at r0 r1
    linarith only[n0,n1,p8,p9,p10,p11,p12,p13,p14,p15,p16,s,short39,c,p,r0,r1]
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
     rcases qtop with g0 | g0 | g0 | g0
     ·linarith only[marked,c,p,bb,e8gate.1,n0,n3,p9,p11,p13,p16,p17,odd,r1,p191,m1,g0,extra65.cross22,extra65.crossPlus73]
     ·rcases qsharp with ge|ge|ge
      ·push_neg at ge
       linarith only[bb,e8gate.2.1,n0,n3,p8,p9,p10,p13,p14,p15,p17,r1,a0,extra65.cross3,extra65.crossPlus73,ge]
      ·push_neg at ge
       push_neg at g0
       linarith only[m0,hz,c,p,bb,e8gate.1,n0,n3,p9,p11,p13,p16,p17,odd,r1,p191,g0,ge]
      ·push_neg at g0
       linarith only[marked,m1,hz,c,p,bb,e8gate.1,n0,p9,p11,p13,p14,p16,p17,odd,r1,p191,g0,ge]
     ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
     ·rcases qsharp with g1 | g1 | g1
      ·linarith only[n0,n3,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,direct,c,bb,e8gate.1,r1,g1]
      ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
      ·rcases qnew with gnew|gnew|gnew|gnew
       ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
       ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
       ·linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73]
       ·obtain ⟨cr,mk,pu,ou,j8,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3⟩:=shared
        simp only [e8JointBudget,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3
        simp only [e8GlobalPrice,qDegree,uDegree,yDegree] at price
        rcases qsharp76 with gs|gs|gs|gs <;> (try push Not at gs) <;> linarith [e8gate.1,e8gate.2.1,extra65.short41b,extra65.wr72,extra65.highPeak72,extra65.short63,extra65.cross3,extra65.cross13,extra65.cross15,extra65.cross18,extra65.crossFour68,extra65.cross22,extra65.crossFour73,extra65.crossEven73,extra65.crossPlus73,extra65.nqFour76]
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[bb,c,extra65.crossPlus73,extra65.highPeak72,n0,n1,p,p10,p12,p13,p14,p15,p16,p17,p9,r0,s]

theorem uCBz {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤317720000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤321267000+1145*x 6)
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
