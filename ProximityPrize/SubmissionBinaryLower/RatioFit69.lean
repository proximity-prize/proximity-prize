import ProximityPrize.SubmissionBinaryLower.GateRows75
import ProximityPrize.SubmissionBinaryLower.EdgeProof74x8
import ProximityPrize.SubmissionBinaryLower.LongProof74
import ProximityPrize.SubmissionBinaryLower.RatioPrice69
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uB8z {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:up6 x 0 0 cash):FitsBare69 x z:=by
 rcases pay with ⟨r0,⟨r1,r2⟩⟩|⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩|⟨r13,⟨⟨r14,r15,r16⟩,⟨r17,r18,r19,r20⟩⟩⟩|⟨r21,r22,r23,r24,r25⟩|⟨r26,⟨⟨r27,r28⟩,⟨r29,r30,r31,r32,r33,r34⟩⟩⟩|⟨r35,⟨r36,⟨r37,r38,⟨r39,r40,r41,r42,r43,r44⟩⟩⟩⟩|⟨r45,⟨r46,⟨r47,r48,⟨⟨r49,r50,r51,r52,r53,r54,r55⟩,r56⟩⟩⟩⟩|⟨r57,⟨r58,⟨r59,⟨⟨r60,r61,r62⟩,r63⟩⟩⟩⟩|⟨r64,⟨r65,⟨r66,r67,⟨⟨r68,r69,r70,r71,r72,r73,r74⟩,r75⟩⟩⟩⟩|⟨r76,⟨r77,⟨⟨r78,r79,r80,r81,r82,r83⟩,r84⟩⟩⟩|⟨r85,⟨⟨r86,r87⟩,⟨r88,r89,⟨⟨r90,r91,r92,r93,r94⟩,r95⟩⟩⟩⟩|⟨r96,⟨r97,⟨⟨r98,r99,r100⟩,r101⟩⟩⟩|⟨r102,⟨r103,⟨r104,⟨⟨r105,r106,r107,r108,r109,r110⟩,r111⟩⟩⟩⟩|⟨r112,⟨r113,⟨⟨r114,r115,r116,r117⟩,r118⟩⟩⟩|⟨⟨r119,r120,r121⟩,⟨r122,⟨⟨r123,r124,r125,r126⟩,r127⟩⟩⟩|⟨r128,⟨r129,⟨r130,r131,r132,r133,r134⟩⟩⟩
 ·exact kOd base gate (cash:=cash) r0 r1 r2
 ·exact kOl base gate (cash:=cash) r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact kOm base gate (cash:=cash) r13 r14 r15 r16 r17 r18 r19 r20
 ·exact kOn base gate (cash:=cash) r21 r22 r23 r24 r25
 ·exact kOo base gate (cash:=cash) r26 r27 r28 r29 r30 r31 r32 r33 r34
 ·exact kOp base gate (cash:=cash) r35 r36 r37 r38 r39 r40 r41 r42 r43 r44
 ·exact kOq base gate (cash:=cash) r45 r46 r47 r48 r49 r50 r51 r52 r53 r54 r55 r56
 ·exact kOr base gate (cash:=cash) r57 r58 r59 r60 r61 r62 r63
 ·exact kOs base gate (cash:=cash) r64 r65 r66 r67 r68 r69 r70 r71 r72 r73 r74 r75
 ·exact kOt base gate (cash:=cash) r76 r77 r78 r79 r80 r81 r82 r83 r84
 ·exact kOu base gate (cash:=cash) r85 r86 r87 r88 r89 r90 r91 r92 r93 r94 r95
 ·exact kOv base gate (cash:=cash) r96 r97 r98 r99 r100 r101
 ·exact kOw base gate (cash:=cash) r102 r103 r104 r105 r106 r107 r108 r109 r110 r111
 ·exact kOx base gate (cash:=cash) r112 r113 r114 r115 r116 r117 r118
 ·exact kOy base gate (cash:=cash) r119 r120 r121 r122 r123 r124 r125 r126 r127
 ·exact kOz base gate (cash:=cash) r128 r129 r130 r131 r132 r133 r134
theorem uB9J {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (pay:up6 x db (2*dt+du) cash) (cover:cash<=back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with ⟨r0,⟨r1,r2⟩⟩|⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩|⟨r13,⟨⟨r14,r15,r16⟩,⟨r17,r18,r19,r20⟩⟩⟩|⟨r21,r22,r23,r24,r25⟩|⟨r26,⟨⟨r27,r28⟩,⟨r29,r30,r31,r32,r33,r34⟩⟩⟩|⟨r35,⟨r36,⟨r37,r38,⟨r39,r40,r41,r42,r43,r44⟩⟩⟩⟩|⟨r45,⟨r46,⟨r47,r48,⟨⟨r49,r50,r51,r52,r53,r54,r55⟩,r56⟩⟩⟩⟩|⟨r57,⟨r58,⟨r59,⟨⟨r60,r61,r62⟩,r63⟩⟩⟩⟩|⟨r64,⟨r65,⟨r66,r67,⟨⟨r68,r69,r70,r71,r72,r73,r74⟩,r75⟩⟩⟩⟩|⟨r76,⟨r77,⟨⟨r78,r79,r80,r81,r82,r83⟩,r84⟩⟩⟩|⟨r85,⟨⟨r86,r87⟩,⟨r88,r89,⟨⟨r90,r91,r92,r93,r94⟩,r95⟩⟩⟩⟩|⟨r96,⟨r97,⟨⟨r98,r99,r100⟩,r101⟩⟩⟩|⟨r102,⟨r103,⟨r104,⟨⟨r105,r106,r107,r108,r109,r110⟩,r111⟩⟩⟩⟩|⟨r112,⟨r113,⟨⟨r114,r115,r116,r117⟩,r118⟩⟩⟩|⟨⟨r119,r120,r121⟩,⟨r122,⟨⟨r123,r124,r125,r126⟩,r127⟩⟩⟩|⟨r128,⟨r129,⟨r130,r131,r132,r133,r134⟩⟩⟩
 ·exact kOA gate fit mv bound cover r0 r1 r2
 ·exact kOB gate fit mv bound cover r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact kOC gate fit mv bound cover r13 r14 r15 r16 r17 r18 r19 r20
 ·exact kOD gate fit mv bound cover r21 r22 r23 r24 r25
 ·exact kOE gate fit mv bound cover r26 r27 r28 r29 r30 r31 r32 r33 r34
 ·exact kOF gate fit mv bound cover r35 r36 r37 r38 r39 r40 r41 r42 r43 r44
 ·exact kOG gate fit mv bound cover r45 r46 r47 r48 r49 r50 r51 r52 r53 r54 r55 r56
 ·exact kOH gate fit mv bound cover r57 r58 r59 r60 r61 r62 r63
 ·exact kOI gate fit mv bound cover r64 r65 r66 r67 r68 r69 r70 r71 r72 r73 r74 r75
 ·exact kOJ gate fit mv bound cover r76 r77 r78 r79 r80 r81 r82 r83 r84
 ·exact kOK gate fit mv bound cover r85 r86 r87 r88 r89 r90 r91 r92 r93 r94 r95
 ·exact kOL gate fit mv bound cover r96 r97 r98 r99 r100 r101
 ·exact kOM gate fit mv bound cover r102 r103 r104 r105 r106 r107 r108 r109 r110 r111
 ·exact kON gate fit mv bound cover r112 r113 r114 r115 r116 r117 r118
 ·exact kOO gate fit mv bound cover r119 r120 r121 r122 r123 r124 r125 r126 r127
 ·exact kOP gate fit mv bound cover r128 r129 r130 r131 r132 r133 r134
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsFirstCharge69
section UnitExpenseCut65
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
private theorem a7 {x:ℕ -> ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=317102000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=320563000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2<=0)
  (direct:J4w x z < 297598) (lead:J4o x z < 300053) (even:uhL x z < 292173)
  (a9:StableGuard63 x z)
  (ab:kOY x z)
  (log:Bill x z):False:=by
 simp only [J4w,J4o,uhL] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17;unfold Jaq x_B at s
 unfold kOY at ab
 have qtop:¬(x 20+x 5<=51000)\/ ¬(7296*(x 20+x 5)+320*x 1<=450000000)\/ ¬(0<= -80248942-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6)\/1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<317021000000:=by
  have g:=ab.2.2.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qsharp:¬(x 20+x 5<=80000)\/ ¬(0<=821344538-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20+242250*x 24<289408000000:=by
  have g:=ab.2.2.2
  by_contra! hh
  exact (not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 cases log with
  | sm0 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,odd,s,hz,direct,cc,r0]
  | sm1 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,odd,s,direct,cc,r0]
  | sp r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,odd,s,direct,cc,r0]
  | uAE6 kBN r1 r2 r3 =>
    unfold x_B at kBN r3
    unfold x_C at kBN r3
    unfold xKB at kBN r1 r2 r3
    rcases kBN with a0|a0|a0
    ·linarith only[n0,n1,p9,p10,p14,p15,p17,s,hz,a9.crossFour68,r2,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,cc,a9.cross13,r1,r2,r3,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,hz,cc,a9.cross13,r2,a0]
  | uAE5 kBN r0 r1 r2 =>
    unfold x_B at kBN r2
    unfold x_C at kBN r2
    unfold xKB at kBN r0 r1 r2
    rcases kBN with a0|a0|a0
    ·linarith only[a0,cc,a9.crossFour68,a9.short41b,n0,n1,p10,p11,p13,p14,p15,p16,p17,p9,r2,s]
    ·linarith only[a0,direct,n0,n1,n3,p10,p14,p15,p17,p9,r0,s]
    ·linarith only[a0,cc,a9.crossFour68,a9.short41b,n0,n1,n3,p10,p11,p13,p15,p16,p17,p9,r0,r2]
  | uAE4 kBN r0 r1 r2 =>
    unfold x_B at kBN r2
    unfold x_C at kBN r2
    unfold xKB at kBN r0 r1 r2
    rcases kBN with a0|a0|⟨a0,a1⟩
    ·linarith only[a0,a9.crossFour68,a9.crossPlus73,hz,n0,n1,p10,p11,p14,p15,p17,p8,p9,r2]
    ·linarith only[a0,a9.crossFour68,n0,n3,p10,p14,p15,p17,p9,r0,s,short39]
    ·linarith only[a1,a9.crossPlus73,a9.short41b,n0,n1,p10,p11,p14,p15,p17,p8,p9,r1,r2]
  | uAE3 kBN r1 r2 r3 =>
    unfold x_B at kBN r3
    unfold x_C at kBN r3
    unfold xKB at kBN r1 r2 r3
    rcases kBN with a0|a0|a0
    ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,s,a9.cross3,r2,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,p17,a9.wr72,r1,r2,a0]
    ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,s,cc,a9.wr72,a9.crossPlus73,r1,r2,a0]
  | f3log73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,hz,short39,cc,a9.cross3,r0]
  | f3flat73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,short39,cc,r0]
  | f3zero73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,short39,r0]
  | uACq r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,short39,cc,r0]
  | uACp r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[cc,even,n0,n1,p8,p9,p10,p11,p13,p14,p15,p16,r0,a9.extra534,a9.cross3]
  | uAQI r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,short39,r0]
  | uAQJ r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,hz,direct,cc,r0]
  | uAQK kBN r1 =>
    unfold x_B at kBN r1
    unfold x_C at kBN r1
    unfold xKB at kBN r1
    have a0:=kBN
    linarith only[a0,cc,even,a9.short41b,n0,n1,n3,odd,p10,p11,p13,p14,p15,p16,p17,p9]
  | hPayNon73 a0 r0 =>
    unfold x_B at a0 r0
    unfold x_C at a0 r0
    unfold xKB at a0 r0
    linarith only[a0,a9.cross15,a9.short63,n0,n1,p10,p11,p14,p15,p17,p8,p9,r0]
  | hPayNo73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,short39,r0]
  | hPayYes73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,a9.short41b,r0]
  | z5PayYes73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[cc,n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,r0,a9.extra533]
  | uAQG kBN r1 =>
    unfold x_B at kBN r1
    unfold x_C at kBN r1
    unfold xKB at kBN r1
    rcases kBN with ⟨a0,a1⟩
    linarith only[n0,p8,p9,p10,p11,p14,p15,p17,s,short39,r1,a0,a1]
  | uAQF kBN nn20 r1 =>
    unfold x_B at r1
    unfold x_C at r1
    unfold xKB at kBN r1
    rcases kBN with ⟨a0,a1|a1,a2|a2⟩
    ·linarith only[a1,a2,ab.1,a9.highPeak72,hz,n0,n1,p10,p14,p15,p17,p9,r1,s]
    ·linarith only[a2,p11,p8]
    ·linarith only[a0,a1,a2,ab.1,ab.2.1,a9.highPeak72,n0,n1,p10,p15,p17,p9,r1,s]
    ·linarith only[a2,p11,p8]
  | u3lo63 kBN j8 r2 r3 r4 r5 =>
    unfold x_B at kBN r5
    unfold x_C at kBN r5
    unfold xKB at kBN r2 r3 r4 r5
    rcases kBN with ⟨a0,a1⟩|⟨a0,a1⟩
    ·rcases r4 with g0|g0|g0|g0
     ·linarith only[a0,a9.highPeak72,a9.wr72,g0,n0,p10,p14,p15,p17,p9,s]
     ·linarith only[cc,a9.cross22,a9.highPeak72,a9.wr72,g0,hz,n0,p10,p11,p13,p14,p15,p16,p17,p9,r2,r5]
     ·linarith only[a0,a1,a9.short63,a9.wr72,g0,n0,n1,p10,p15,p17,p9]
     ·linarith only[a0,cc,a9.cross22,g0,hz,n0,n1,p10,p11,p13,p14,p15,p16,p17,p9,r5,s]
    ·rcases r4 with g0|g0|g0|g0
     ·linarith only[a0,a9.crossPlus73,a9.short41b,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9,r2,r5]
     ·linarith only[a0,a9.crossPlus73,a9.short41b,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9,r2,r5]
     ·linarith only[a0,a9.cross15,a9.short41b,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9,r2,r5]
     ·linarith only[a0,a9.crossPlus73,a9.short41b,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9,r2,r5]
  | u3hi63 cut75 r0 r1 =>
    unfold x_B at cut75 r1
    unfold x_C at cut75 r1
    unfold xKB at cut75 r0 r1
    rcases cut75 with a0|a0
    ·linarith only[a0,a9.cross15,a9.short63,n0,n1,p10,p11,p14,p15,p17,p8,p9,r0,r1]
    ·linarith only[a0,a9.short63,n0,n1,p10,p11,p14,p15,p17,p8,p9,r0,r1]
  | e8lo63 kBN r1 r2 r3 r4 r5 r6 r7 nn20 nn22 le22 le24 =>
    unfold x_B at kBN r1 r2 r3 r4 r5
    unfold x_C at kBN r1 r2 r3 r4 r5
    unfold xKB at kBN r1 r2 r3 r4 r5
    rcases kBN with a0|⟨a0,a1⟩|⟨a0,a1|⟨⟨⟨a1,a2⟩,⟨a3,a4⟩⟩,⟨⟨b0,b1⟩,⟨b2,b3⟩,⟨b4,b5⟩,⟨b6,b7⟩⟩⟩⟩
    ·linarith only[a0,cc,a9.crossPlus73,hz,n0,n1,n3,odd,p10,p11,p13,p14,p15,p16,p17,p9]
    ·linarith only[a0,a1,ab.1,hz,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9,r1]
    ·linarith only[a0,a1,cc,even,a9.crossPlus73,n0,n3,odd,p11,p13,p15,p16,p17,p9,s]
    ·rcases qtop with g0|g0|g0|g0
     ·linarith only[cc,ab.1,a9.cross3,g0,hz,n0,n3,p10,p11,p13,p14,p15,p16,p17,p9,r1]
     ·linarith only[cc,ab.1,a9.cross3,g0,hz,n0,n3,p10,p11,p13,p14,p15,p16,p17,p9,r1]
     ·linarith only[b4,b6,cc,ab.1,g0,le24,n0,n3,nn22,odd,p10,p11,p13,p15,p16,p17,p9,r1,r3,r7]
     ·rcases qsharp with g1|g1|g1
      ·linarith only[cc,ab.1,g1,hz,n0,n3,odd,p10,p11,p13,p14,p15,p16,p17,p9,r1,s]
      ·linarith only[a1,a3,b4,cc,g0,g1,le22,n0,n1,n3,odd,p10,p11,p13,p15,p16,p8,p9,r6,r7]
      ·linarith only[a1,a3,b0,b2,cc,g0,g1,n0,n3,odd,p10,p11,p13,p15,p16,p17,p9,r3,r6,r7]
  | d8 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,odd,s,r0,a9.extra534,a9.cross3]
private theorem a8 {x:ℕ -> ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=317102000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=320563000+1145*x 6)
  (c:terminalSmall.umR x) (p:terminalSmall.utU x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11<=0)
  (direct:J4w x z < 297598) (lead:J4o x z < 300053) (even:uhL x z < 292173)
  (a9:StableGuard63 x z)
  (ab:kOY x z)
  (log:Bill x z):False:=by
 simp only [J4w,J4o,uhL] at direct lead even
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17;unfold Jaq x_B at s
 unfold terminalSmall.umR at c;unfold terminalSmall.utU at p
 unfold kOY at ab
 have qtop:¬(x 20+x 5<=51000)\/ ¬(7296*(x 20+x 5)+320*x 1<=450000000)\/ ¬(0<= -80248942-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6)\/1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<317021000000:=by
  have g:=ab.2.2.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qsharp:¬(x 20+x 5<=80000)\/ ¬(0<=821344538-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20+242250*x 24<289408000000:=by
  have g:=ab.2.2.2
  by_contra! hh
  exact (not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 cases log with
  | sm0 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p10,p12,p13,p16,p17,odd,s,hz,direct,c,bb,r0]
  | sm1 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,s,direct,c,bb,r0]
  | sp r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p14,p16,p17,s,direct,c,bb,r0]
  | uAE6 kBN r1 r2 r3 =>
    unfold x_B at kBN r3
    unfold x_C at kBN r3
    unfold xKB at kBN r1 r2 r3
    rcases kBN with a0|a0|a0
    ·linarith only[n0,n1,n3,p9,p11,p12,p13,p16,p17,short39,direct,c,p,r1,r2,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p15,p16,c,p,a9.cross13,r1,r2,r3,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p16,short39,even,c,p,bb,r2,a0]
  | uAE5 kBN r0 r1 r2 =>
    unfold x_B at kBN r2
    unfold x_C at kBN r2
    unfold xKB at kBN r0 r1 r2
    rcases kBN with a0|a0|a0
    ·linarith only[a0,bb,a9.crossPlus73,a9.short41b,n0,n1,n3,p10,p13,p14,p15,p17,p8,p9,r2]
    ·linarith only[a0,direct,n0,n1,n3,p10,p14,p15,p17,p9,r0,s]
    ·linarith only[c,p,bb,even,n0,n1,n3,p9,p10,p11,p13,p16,p17,r0,r2,a0,a9.cross3]
  | uAE4 kBN r0 r1 r2 =>
    unfold x_B at kBN r2
    unfold x_C at kBN r2
    unfold xKB at kBN r0 r1 r2
    rcases kBN with a0|a0|⟨a0,a1⟩
    ·linarith only[a0,a9.crossFour68,a9.highPeak72,n0,n1,p10,p11,p14,p15,p17,p8,p9,r2,s]
    ·linarith only[a0,direct,n0,n1,n3,p10,p14,p15,p17,p9,r0,s]
    ·linarith only[a1,a9.crossPlus73,a9.short41b,n0,n1,p10,p11,p14,p15,p17,p8,p9,r1,r2]
  | uAE3 kBN r1 r2 r3 =>
    unfold x_B at kBN r3
    unfold x_C at kBN r3
    unfold xKB at kBN r1 r2 r3
    rcases kBN with a0|a0|a0
    ·linarith only[n0,n1,n3,p9,p11,p12,p13,p16,s,c,p,bb,a9.crossFour68,r1,r2,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,c,p,bb,a9.short41b,r1,r2,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p16,c,p,bb,a9.short41b,a9.crossFour68,r2,a0]
  | f3log73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[short39,c,p,bb,n0,n1,n3,p8,p9,p10,p11,p14,p15,p16,r0]
  | f3flat73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p13,p14,p15,p16,short39,c,p,bb,r0]
  | f3zero73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,short39,c,r0]
  | uACq r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,short39,c,p,bb,r0]
  | uACp r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[c,p,bb,even,n0,n1,p8,p9,p11,p14,p16,p17,r0,a9.extra534,a9.cross3]
  | uAQI r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,short39,c,r0]
  | uAQJ r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,odd,s,hz,direct,c,r0]
  | uAQK kBN r1 =>
    unfold x_B at kBN r1
    unfold x_C at kBN r1
    unfold xKB at kBN r1
    have a0:=kBN
    linarith only[a0,bb,c,even,a9.short41b,n0,n1,n3,p,p10,p11,p13,p14,p15,p16,p17,p9]
  | hPayNon73 a0 r0 =>
    unfold x_B at a0 r0
    unfold x_C at a0 r0
    unfold xKB at a0 r0
    linarith only[a0,a9.crossPlus73,hz,n0,n3,p10,p11,p14,p15,p17,p8,p9,r0]
  | hPayNo73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,short39,r0]
  | hPayYes73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,a9.short41b,r0]
  | z5PayYes73 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[c,p,bb,n0,n1,p8,p9,p10,p11,p14,p15,p16,r0,a9.short41b,a9.extra533]
  | uAQG kBN r1 =>
    unfold x_B at kBN r1
    unfold x_C at kBN r1
    unfold xKB at kBN r1
    rcases kBN with ⟨a0,a1⟩
    linarith only[short39,c,p,bb,n0,p8,p9,p11,p13,p16,p17,s,r1,a0,a1]
  | uAQF kBN nn20 r1 =>
    unfold x_B at r1
    unfold x_C at r1
    unfold xKB at kBN r1
    rcases kBN with ⟨a0,a1|a1,a2|a2⟩
    ·linarith only[a1,a2,ab.1,a9.highPeak72,hz,n0,n1,p10,p14,p15,p17,p9,r1,s]
    ·linarith only[a2,p11,p8]
    ·linarith only[a0,a1,a2,direct,ab.2.1,a9.highPeak72,n0,n1,n3,p10,p15,p17,p9,r1]
    ·linarith only[a2,p11,p8]
  | u3lo63 kBN j8 r2 r3 r4 r5 =>
    unfold x_B at kBN r5
    unfold x_C at kBN r5
    unfold xKB at kBN r2 r3 r4 r5
    rcases kBN with ⟨a0,a1⟩|⟨a0,a1⟩
    ·rcases r4 with g0|g0|g0|g0
     ·linarith only[a0,a9.highPeak72,a9.wr72,g0,n0,p10,p14,p15,p17,p9,s]
     ·linarith only[bb,a9.short63,g0,n0,p10,p13,p14,p15,p17,p8,p9,r2,r5]
     ·linarith only[a0,a1,a9.short63,a9.wr72,g0,n0,n1,p10,p15,p17,p9]
     ·linarith only[a0,bb,a9.crossPlus73,a9.short63,g0,hz,n0,n1,p10,p11,p13,p14,p15,p8,p9,r5]
    ·rcases r4 with g0|g0|g0|g0
     ·linarith only[a0,a9.crossPlus73,a9.short41b,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9,r2,r5]
     ·linarith only[a0,a9.crossPlus73,a9.short41b,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9,r2,r5]
     ·linarith only[a0,a9.crossPlus73,a9.short41b,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9,r2,r5]
     ·linarith only[a0,a9.crossPlus73,a9.short41b,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9,r2,r5]
  | u3hi63 cut75 r0 r1 =>
    unfold x_B at cut75 r1
    unfold x_C at cut75 r1
    unfold xKB at cut75 r0 r1
    rcases cut75 with a0|a0
    ·linarith only[a0,a9.crossPlus73,a9.short63,n0,n1,p10,p11,p14,p15,p17,p8,p9,r0,r1]
    ·linarith only[a0,a9.short63,n0,n1,p10,p11,p14,p15,p17,p8,p9,r0,r1]
  | e8lo63 kBN r1 r2 r3 r4 r5 r6 r7 nn20 nn22 le22 le24 =>
    unfold x_B at kBN r1 r2 r3 r4 r5
    unfold x_C at kBN r1 r2 r3 r4 r5
    unfold xKB at kBN r1 r2 r3 r4 r5
    rcases kBN with a0|⟨a0,a1⟩|⟨a0,a1|⟨⟨⟨a1,a2⟩,⟨a3,a4⟩⟩,⟨⟨b0,b1⟩,⟨b2,b3⟩,⟨b4,b5⟩,⟨b6,b7⟩⟩⟩⟩
    ·linarith only[a0,bb,ab.1,hz,le22,n0,n1,odd,p11,p13,p14,p17,p8,p9,r2,s]
    ·linarith only[a0,a1,ab.1,ab.2.1,hz,n0,n1,n3,p10,p11,p14,p15,p17,p8,p9]
    ·linarith only[a0,a1,bb,a9.cross3,a9.crossPlus73,n0,n3,p10,p13,p14,p15,p17,p8,p9,r1]
    ·rcases qtop with g0|g0|g0|g0
     ·linarith only[hz,c,p,bb,n0,n3,p8,p9,p11,p13,p16,p17,r1,le22,b6,g0,a9.extra376,ab.1]
     ·linarith only[short39,c,p,bb,direct,n0,n3,p8,p9,p11,p12,p13,p16,r1,le22,b6,g0,ab.1]
     ·linarith only[b4,b6,bb,c,ab.1,g0,le24,n0,n3,nn22,p,p10,p13,p15,p16,p17,p8,p9,r1,r3,r7]
     ·rcases qsharp with g1|g1|g1
      ·linarith only[a0,bb,ab.1,g1,hz,n0,n3,p10,p13,p14,p15,p17,p8,p9,r1,s]
      ·linarith only[c,p,bb,n0,n1,n3,p8,p9,p10,p11,p13,p16,p17,r6,r7,le22,a1,a3,b4,g0,g1]
      ·linarith only[a1,a3,a4,b0,b2,bb,c,g0,g1,n0,n3,p,p10,p11,p13,p15,p16,p17,p9,r3,r6]
  | d8 r0 =>
    unfold x_B at r0
    unfold x_C at r0
    unfold xKB at r0
    linarith only[c,p,bb,direct,even,n0,n1,p8,p9,p11,p13,p14,p16,p17,s,r0]
theorem uCBz {x:ℕ -> ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=317102000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=320563000+1145*x 6)
  (a9:StableGuard63 x z)
  (ab:kOY x z)
  (log:Bill x z):Jao x z:=by
 unfold Jao
 by_contra fail
 push Not at fail
 obtain ⟨direct,lead,even⟩:=fail
 rcases JoX row with cc|⟨c,p,bb⟩
 ·exact a7 row hz short39 tight42 cc direct lead even a9 ab log
 ·exact a8 row hz short39 tight42 c p bb direct lead even a9 ab log
end ProximityPrize.SubmissionBinaryLower.ucl
end
end UnitExpenseCut65
end ProofsFirstCharge69
