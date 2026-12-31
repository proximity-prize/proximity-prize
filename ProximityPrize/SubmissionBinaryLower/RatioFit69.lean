import ProximityPrize.SubmissionBinaryLower.EdgeProof74x8
import ProximityPrize.SubmissionBinaryLower.LongProof74
import ProximityPrize.SubmissionBinaryLower.RatioBill69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uB8z{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}(pay:up6 x 0 0 cash):FitsBare69 x z:=by
 rcases pay with ⟨ed80,x9e1228,x9e1352,r0,⟨r1,r2⟩⟩|⟨_,_,f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨_,_,f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨r20,r21,r22,r23,r24⟩|⟨_,_,eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨_,_,f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨_,_,eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨_,_,x9e873,f676,⟨eE651,⟨r53,⟨⟨r54,r54a⟩,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨_,f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨_,_,f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨ed80,_,_,eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨_,f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨_,_,_,x9e1079,f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨_,eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨_,_,x9e1160,f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨_,x9e1200,eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact uCda base gate (cash:=cash) ed80 x9e1228 r0 r1 r2
 ·exact uCdb base gate (cash:=cash) f1057 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCdi base gate (cash:=cash) f1095 r13 r14 r15 r16 r17 r18 r19
 ·exact uCdj base gate r20 r21 r22 r23 r24
 ·exact uCdk base gate (cash:=cash) r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCdl base gate (cash:=cash) r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCdm base gate (cash:=cash) r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCdn base gate (cash:=cash) r53 r54 r54a r55 r56 r57 r58
 ·exact uCdo base gate (cash:=cash) r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact uCdp base gate (cash:=cash) f105 r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCdc base gate (cash:=cash) ed80 r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact uCdd base gate (cash:=cash) f183 r88 r89 r90 r91 r92 r93
 ·exact uCde base gate (cash:=cash) r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact uCdf base gate (cash:=cash) r103 r104 r105 r106 r107 r108
 ·exact uCdg base gate (cash:=cash) eE773 r109 eE773 r110 r111 r112 r113 r114
 ·exact uCdh base gate (cash:=cash) r115 r116 r117 r118 r119 r120
theorem uB9J{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(pay:up6 x db (2*dt+du) cash)(cover:cash<=back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with ⟨ed80,x9e1228,x9e1352,r0,⟨r1,r2⟩⟩|⟨ed80,rate79,f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨ed80,rate79,f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨r20,r21,r22,r23,r24⟩|⟨ed80,rate79,eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨ed80,rate79,f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨rate79,wide6,eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨ed80,wide6,x9e873,f676,⟨eE651,⟨r53,⟨⟨r54,r54a⟩,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨wide6,f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨ed80,wide6,f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨_,rate79,wide6,eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨wide6,f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨ed80,rate79,wide6,x9e1079,f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨wide6,eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨ed80,wide6,x9e1160,f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨ed80,x9e1200,eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact uCd4 gate fit mv bound cover ed80 x9e1228 x9e1352 r0 r1 r2
 ·exact uCd5 gate fit mv bound cover ed80 rate79 eE1150 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCeC gate fit mv bound cover ed80 rate79 eE1188 r13 r14 r15 r16 r17 r18 r19
 ·exact uCeD gate fit mv bound cover r20 r21 r22 r23 r24
 ·exact uCeE gate fit mv bound cover ed80 rate79 eE532 r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCeF gate fit mv bound cover ed80 rate79 eE572 f595 r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCeG gate fit mv bound cover rate79 wide6 eE614 r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCeH gate fit mv bound cover ed80 wide6 x9e873 eE651 f676 r53 r54 r55 r56 r57 r58
 ·exact uCeI gate fit mv bound cover wide6 eE210 f229 r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact uCeJ gate fit mv bound cover ed80 wide6 eE249 f269 r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCd6 gate fit mv bound cover rate79 wide6 eE290 r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact uCd7 gate fit mv bound cover wide6 f348 r88 r89 r90 r91 r92 r93
 ·exact uCd8 gate fit mv bound cover ed80 rate79 wide6 x9e1079 eE850 f878 r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact uCd9 gate fit mv bound cover wide6 eE887 r103 r104 r105 r106 r107 r108
 ·exact uCeA gate fit mv bound cover ed80 wide6 x9e1160 eE924 f954 r109 r110 r111 r112 r113 r114
 ·exact uCeB gate fit mv bound cover ed80 x9e1200 eE961 r115 r116 r117 r118 r119 r120
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsFirstCharge69
section UnitExpenseCut65
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table ube
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
private theorem joinedE8x78{x:ℕ->ℚ}{z:ℚ}(row:DegreeRows x)
  (hz:z<=x 8)
  (extra65:StableGuard63 x z)
  (e8gate:uqt x z)
  (alt:x 11-x 13-x 1+7/2-x 12/2<=0 \/
    x 11<=2*x 13+2*x 12-2/\x 11<=2*x 8+4*x 14 /\
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11<=0)
  (cut74:lowCaseE8x78 x z)(r1:0<=29*(x 10/2)+15*uDegree x-4*yDegree x-19*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+yDegree x/4))(r2:0<=10*(x 10/2)+3*uDegree x-1*yDegree x-8*(qDegree x-x 14)+26*(x 4+x 5)-10*x 5-10*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+10*x 20+8*x 22)(r3:0<=17*(x 10/2)+10*uDegree x-3*yDegree x-12*(qDegree x-x 14)-4*qDegree x+31*(x 4+x 5)-34*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 22+6*x 24+1*x 25)(r4:0<=9*(x 10/2)+4*uDegree x-2*yDegree x-8*(qDegree x-x 14)+17*(x 4+x 5)-1*x 5-2*x 6+5*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+9*x 20+2*x 22+1*x 25)(r5:0<=431*(x 10/2)+200*uDegree x-52*yDegree x-309*(qDegree x-x 14)-71*qDegree x+911*(x 4+x 5)-103*x 5-764*x 6+6*(x 8-z)+94*(((x 18-x 19)/2)+yDegree x/4)+155*x 20+103*x 22+28*x 24+34*x 25)(r6:0<=x 24)(r7:0<=x 25)(marked:x 22<=x 5):False:=by
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,firstPlane,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17;unfold sRow qDegree at s
 unfold uqt at e8gate
 obtain⟨⟨gateB80,gateF80,mxGap80,mxGap85,mxGate9⟩,e8gate⟩:=e8gate
 have both:x 8+4*x 10+4*x 11+x 12-4*x 13-x 15+2*x 18-13*x 1+35<=0 /\
    2*x 11-x 12-2*x 13+2*x 15+4*x 17-2*x 8-4*x 1+13<=0:=by
  rcases alt with cc|⟨c,p,bb⟩<;>constructor
  ·linarith only[cc,p8,p9,p11,odd]
  ·linarith only[cc,p10,p15]
  ·linarith only[bb,p13,p16,p17]
  ·linarith only[c,p,bb,p13]
 obtain⟨share2,share12⟩:=both
 have qtop:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+160*x 1<=290000000) \/ ¬(0<=(-1274248)-x 1+3648*(x 20+x 22)+160*x 25-378*x 4-378*x 5+2752*x 6)\/1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+63952*x 25<319407003010:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+476*x 1<=290000000) \/ ¬(0<=(-1274248)-x 1+3648*(x 20+x 22)+476*x 25-378*x 4-378*x 5+2752*x 6)\/(1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+175269*x 25<319736502724/\(1000000*x 1+2572025*x 4+1285839*x 5-1209855*x 6+257419*x 20+183331*x 22+333988*x 24+379887*x 25<320272325760\/1350000000*x 1+3472239150*x 4+1735885350*x 5-1633308300*x 6-292682412*x 20-391992462*x 22+450886500*x 24<409735653677400)):=by
  exact or_iff_not_imp_left.mpr fun h0=>or_iff_not_imp_left.mpr fun h1 =>
   or_iff_not_imp_left.mpr fun h2=>e8gate.2.2.1.2 (not_not.mp h0) (not_not.mp h1) (not_not.mp h2)
 have qsharp:¬(x 20+x 5<=80000) \/ ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<292027152550:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5<=80000) \/ ¬(2702*x 20+600*x 1<=270000000) \/
     ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) \/
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<292824179590:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 unfold lowCaseE8x78 at cut74
 unfold qDegree at cut74 r1 r2 r3 r4 r5
 unfold uDegree at cut74 r1 r2 r3 r4 r5
 unfold yDegree at cut74 r1 r2 r3 r4 r5
 rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|⟨⟨a1,a2,p189,p191,p192,p193,joint,price,shared⟩,⟨a3,a4⟩⟩⟩
 ·linarith only[n0,n1,n3,p9,p11,p13,p14,p16,p17,odd,a0,extra65.short41b,extra65.crossFour68,share2,share12]
 ·linarith only[hz,n0,n1,n3,p8,p9,p11,p13,p14,p16,p17,a0,a1,e8gate.1,e8gate.2.1,share12]
 ·rcases alt with cc | ⟨c,p,bb⟩
  ·linarith only[a0,a1,n0,p9,p11,p13,p15,p16,p17,s,share2,share12,extra65.cross15,extra65.crossFour68,r1,cc]
  ·linarith only[a0,a1,n0,p9,p12,p13,p14,p15,p16,p17,s,share2,share12,extra65.cross15,extra65.crossFour68,r1,c]
 ·have m0:min (x 22) ((x 8-z)/4)<=(x 8-z)/4:=min_le_right _ _
  have m1:min (x 22) ((x 8-z)/4)<=x 22:=min_le_left _ _
  obtain⟨cr,mk,pu,ou,j8,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3,pT,pW,pV,pr8128,pr8134,pr8135⟩:=shared
  simp only[e8JointBudget,qDegree,uDegree,yDegree] at bd jf jy pr1 pr2 pr3 pT pW pV
  simp only[e8GlobalPrice,qDegree,uDegree,yDegree] at price
  simp only[e8Joint,e8JointRate,e8JointBudget,qDegree,uDegree,yDegree] at joint
  rcases qtop with g0 | g0 | g0 | g0
  ·push Not at g0
   rcases qsharp with g1 | g1 | g1
   ·push Not at g1
    linarith only[n3,p8,p9,p11,p13,p14,p16,p17,r1,marked,p191,m1,cmj,jy,jf,ld,bd,pT,pW,pV,g1,e8gate.1,share12]
   ·push Not at g1
    linarith only[hz,n0,n3,p8,p9,p10,p11,p13,p16,p17,p191,m0,mn,cm,jf,ld,pr1,pT,g0,g1,e8gate.1,share12]
   ·linarith only[n3,p8,p9,p10,p11,p13,p14,p16,p17,r1,p191,m0,mn,cmj,jy,ld,bd,pr1,pr2,pT,g0,g1,share12]
  ·push Not at g0
   linarith only[n1,n3,p8,p9,p10,p11,p13,p14,p16,p17,r1,marked,cmj,jy,bd,mc,pr3,pT,pW,pV,g0,e8gate.1,share12]
  ·push Not at g0
   linarith only[n0,n3,p8,p9,p10,p13,p14,p16,p17,r4,p189,mn,cm,jf,ld,oc,pr2,pT,g0,extra65.cross15,extra65.crossFour68,e8gate.1,price.1,share2]
  ·rcases qsharp with g1 | g1 | g1
   ·push Not at g1
    linarith only[n0,n3,p8,p9,p11,p13,p14,p16,p17,r3,r6,r7,p191,m0,m1,g0,g1,e8gate.1,price.2,share12]
   ·push Not at g1
    rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
    ·push Not at gnew
     linarith only[n0,n3,p8,p9,p11,p13,p16,p17,odd,r6,p191,a4,m1,pT,g0,g1,gnew,price.1,price.2,share12]
    ·push Not at gnew
     linarith only[hz,n3,p8,p9,p10,p11,p13,p14,p16,p17,r6,marked,p192,cm,jy,ld,pc,oc,pr1,pT,pW,g0,g1,gnew,share12]
    ·push Not at gnew
     linarith only[n0,n3,p8,p9,p10,p13,p14,p16,p17,p189,p192,a3,a4,g0,gnew,extra65.crossFour68,e8gate.1,price.1,price.2,share2]
    ·rcases qsharp76 with gs | gs | gs | gs
     ·push Not at gs
      linarith only[hz,n0,n3,p9,p11,p13,p16,p17,odd,r6,p191,a4,m0,m1,g0,g1,gs,price.2,share2,share12]
     ·push Not at gs
      linarith only[hz,n0,n1,n3,p8,p9,p11,p13,p16,p17,odd,p192,cmj,jy,ld,pc,oc,pV,g0,g1,gnew,gs,price.1,share12]
     ·push Not at gs
      rcases tiers77 with gl77 | gl77
      ·linarith only[r6,n0,n3,p9,p10,p11,p13,p16,p17,odd,share2,share12,p189,p192,price.1,cm,jy,jf,mc,pc,oc,pV,g1,gl77,pr8134]
      ·linarith only[r6,marked,n0,n3,p9,p10,p11,p13,p15,p16,p17,share12,a1,p192,p193,cm,jy,ld,pc,oc,pr1,pW,g1,gnew,gl77]
     ·rcases tiers77 with gl77 | gl77
      ·linarith only[r6,n0,n3,p9,p10,p11,p13,p16,p17,odd,share2,share12,p189,p192,price.1,cm,jy,jf,mc,pc,oc,pV,g1,gl77,pr8134]
      ·linarith only[r6,marked,n0,n3,p9,p10,p11,p13,p15,p16,p17,share12,a1,p192,p193,cm,jy,ld,pc,oc,pr1,pW,g1,gnew,gl77]
   ·rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
    ·push Not at gnew
     linarith only[n0,n3,p8,p9,p11,p13,p14,p16,p17,r3,r6,p191,a4,m0,m1,g0,g1,gnew,price.2,share12]
    ·push Not at gnew
     linarith only[n3,p8,p9,p10,p11,p13,p14,p16,p17,r3,r6,marked,mn,cm,jy,bd,pc,oc,pr1,pr2,pW,g0,g1,gnew,share12]
    ·push Not at gnew
     linarith only[n0,p8,p9,p10,p13,p14,p16,p17,r7,p189,p192,a3,a4,cm,mc,pc,oc,pV,g0,g1,gnew,extra65.crossFour68,price.1,share2]
    ·rcases qsharp76 with gs | gs | gs | gs
     ·push Not at gs
      linarith only[n0,n3,p8,p9,p10,p11,p13,p14,p16,p17,r3,r7,p191,m0,m1,cm,jf,ld,pc,pr1,g0,g1,gs,price.2,share12]
     ·push Not at gs
      linarith only[r3,r6,n1,p9,p10,p11,p13,p14,p15,p16,p17,share12,price.1,price.2,cm,jy,bd,mc,pc,oc,pW,g1,gnew,gs,pr8128]
     ·push Not at gs
      rcases tiers77 with gl77 | gl77
      ·linarith only[r6,n0,n3,p9,p10,p11,p13,p16,p17,odd,share2,share12,p189,p192,price.1,cm,jy,jf,mc,pc,oc,pV,gs,gl77,pr8134]
      ·linarith only[r6,marked,n0,n3,p9,p10,p11,p13,p15,p16,p17,share12,a1,p192,p193,cm,jy,ld,pc,oc,pr1,pW,gnew,gs,gl77]
     ·rcases tiers77 with gl77 | gl77
      ·linarith only[r6,n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,share12,price.2,cm,jy,jf,ld,mc,pc,oc,pV,gs,gl77,pr8134,pr8135]
      ·linarith only[r6,marked,n3,p9,p10,p11,p13,p14,p15,p16,p17,share12,p192,cm,jy,ld,mc,pc,oc,pW,gnew,gs,gl77,pr8134,pr8135]
private theorem uCB0{x:ℕ->ℚ}{z:ℚ}(row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=320179000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=324074000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2<=0)
  (direct:directObjective x z < 300249)(lead:leadingObjective x z < 302880)(even:uhL x z < 294516)
  (extra65:StableGuard63 x z)
  (e8gate:uqt x z)
  (log:Bill x z):False:=by
 simp only[directObjective,leadingObjective,uhL] at direct lead even
 have applyE8x78:=joinedE8x78 row hz extra65 e8gate (Or.inl cc)
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,firstPlane,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17;unfold sRow qDegree at s
 unfold uqt at e8gate
 obtain⟨⟨gateB80,gateF80,mxGap80,mxGap85,mxGate9⟩,e8gate⟩:=e8gate
 have qtop:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+160*x 1<=290000000) \/ ¬(0<=(-1274248)-x 1+3648*(x 20+x 22)+160*x 25-378*x 4-378*x 5+2752*x 6)\/1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+63952*x 25<319407003010:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+476*x 1<=290000000) \/ ¬(0<=(-1274248)-x 1+3648*(x 20+x 22)+476*x 25-378*x 4-378*x 5+2752*x 6)\/(1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+175269*x 25<319736502724/\(1000000*x 1+2572025*x 4+1285839*x 5-1209855*x 6+257419*x 20+183331*x 22+333988*x 24+379887*x 25<320272325760\/1350000000*x 1+3472239150*x 4+1735885350*x 5-1633308300*x 6-292682412*x 20-391992462*x 22+450886500*x 24<409735653677400)):=by
  exact or_iff_not_imp_left.mpr fun h0=>or_iff_not_imp_left.mpr fun h1 =>
   or_iff_not_imp_left.mpr fun h2=>e8gate.2.2.1.2 (not_not.mp h0) (not_not.mp h1) (not_not.mp h2)
 have qsharp:¬(x 20+x 5<=80000) \/ ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<292027152550:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5<=80000) \/ ¬(2702*x 20+600*x 1<=270000000) \/
     ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) \/
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<292824179590:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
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
    rcases cut74 with one | one | one
    ·linarith only[hz,n0,n1,n3,p9,p10,p14,p15,p17,r2,extra65.new6800006,one]
    ·linarith only[hz,n0,n3,p9,p10,p15,p17,r1,r2,extra65.cross13,extra65.new6800014,one]
    ·linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p15,p16,p17,r2,extra65.new6800010,extra65.new6800015,one]
  | uAE5 more r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    simp only[qDegree,uDegree,yDegree] at more
    rcases more with one | one | one
    ·linarith only[hz,cc,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r1,r2,extra65.new6800006,one]
    ·linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,r0,r2,extra65.cross13,extra65.new6800014,one]
    ·linarith only[hz,cc,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r0,r1,r2,extra65.new6800006]
  | uAE4 j cap short76 ht low j48 axis step pay =>
    rcases pay with ⟨r0,r1,r9⟩
    simp only[F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1 r9
    rcases cap with one | one | ⟨_,one⟩
    ·rcases axis with axis | axis<;>rcases step with step | step<;>
     linarith only[n0,n1,n3,p8,p9,p10,p11,p15,p17,j48,r9,extra65.new6800000,axis,step,one,hz,short76,extra65.new6800006,p14]
    ·linarith only[n0,p8,p9,p10,p11,p15,p17,ht,j48,r9,extra65.short41b,extra65.cross13,extra65.new6800005,extra65.new6800014,one]
    ·linarith only[cc,n0,n1,p9,p10,p11,p13,p15,p16,p17,short76,ht,j48,r1,extra65.new6800001,extra65.new6800003,one]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | ⟨a0,tw78⟩
    ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r2,r3,extra65.crossRear9,extra65.new6800001,a0]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p15,p17,r1,r2,extra65.new6800010,extra65.new6800015,a0]
    ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r1,extra65.new6800004,extra65.new6800012,a0,tw78]
  | f3log73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,odd,r0,extra65.new6800010,extra65.new6800015]
  | f3flat73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[cc,n0,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,r0,extra65.short41b]
  | f3zero73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,short39,r0]
  | uACq r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,r0,extra65.new6800008,extra65.new6800010]
  | uACp r0 =>
    simp only[qDegree,uDegree,yDegree] at r0
    rcases r0 with r0|r0|r0|r0|r0
    ·linarith only[hz,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,odd,r0,extra65.new6800006]
    ·linarith only[cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,s,r0,extra65.short41b,extra65.wr72,extra65.new6800008]
    ·linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,r0,extra65.new6800010,extra65.new6800015]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,r0,extra65.new6800006,extra65.new6800015]
    ·linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,odd,r0,extra65.new6800008,extra65.new6800010]
  | uAQI r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,r0]
  | uAQJ r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,cc,direct,extra65.wr72,extra65.short63,r0]
  | uAQK cut74 jet6 km r1 =>
    simp only[qDegree,uDegree,yDegree] at cut74 km r1 jet6
    have a0:=cut74
    rcases jet6 with fee|fee<;>rcases gateB80 with gateB80|gateB80
    ·linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,fee,extra65.new6800014,gateB80]
    ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,fee,gateB80]
    ·linarith only[n0,n3,p8,p9,p10,p11,p15,p17,km,r1,fee,extra65.short41b,extra65.new6800014,gateB80]
    ·linarith only[n0,n1,p8,p9,p10,p11,p15,p17,odd,r1,fee,extra65.new6800006,extra65.new6800010,gateB80]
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
    linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,extra65.new6800010,extra65.new6800015,r0]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    rcases r0 with r0|r0
    ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,extra65.wr72,r0]
    ·linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,odd,extra65.short63,extra65.new6800008,r0]
  | uAQG cut74 j8 bound1 bound2 g78 pay =>
    simp only[qDegree,uDegree,yDegree] at cut74 bound1 bound2 g78 pay
    rcases cut74 with ⟨a0,a1⟩
    rcases g78 with g78|g78|g78|g78<;>rcases pay with pay|pay|pay
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,g78,extra65.short63,extra65.new6800008,bound1,pay]
    ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,a0,g78,extra65.wr72,extra65.short63,extra65.new6800008,bound1,pay]
    ·linarith only[tight42,n3,p8,p9,p10,p11,p15,odd,s,a0,g78,extra65.short41b,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,g78,extra65.short63,extra65.new6800008,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,a1,g78,extra65.short63,extra65.new6800008,bound2,pay]
    ·linarith only[tight42,n3,p8,p9,p10,p11,p15,odd,s,a0,a1,extra65.short41b,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p15,p17,g78,extra65.short63,extra65.new6800008,bound1,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p15,a0,g78,extra65.short63,extra65.new6800008,bound1,bound2,pay]
    ·linarith only[tight42,n3,p8,p9,p10,p11,p15,odd,s,a0,a1,extra65.short41b,bound2,pay]
    ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,g78,extra65.wr72,extra65.short63,bound1,pay]
    ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,a0,a1,g78,extra65.wr72,extra65.short63,extra65.new6800008,pay]
    ·linarith only[tight42,n3,p8,p9,p10,p11,p14,p15,s,a0,a1,g78,extra65.short41b,pay]
  | uAQF cut74 r1 =>
    simp only[qDegree,uDegree,yDegree] at cut74 r1
    rcases cut74 with ⟨a0,a2|a2⟩
    ·rcases gateF80 with gateF80|gateF80
     ·linarith only[n0,n3,p9,p10,p15,p17,odd,r1,a0,a2,extra65.short41b,gateF80]
     ·linarith only[n0,n1,p9,p10,p15,p17,odd,s,r1,a0,a2,gateF80]
    ·linarith only[p8,p11,a2]
  | u3lo63 j8 cut74 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1,a75,u9,en79⟩ | ⟨u9,v80b,a0⟩
    ·rcases r4 with g0 | g0 | g0 | g0
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,extra65.short41b,r3,g0,mx9,u9]
      ·linarith only[cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,extra65.wr72,extra65.short63,r3,g0,mx9,u9]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,extra65.short41b,r2,g0,mx9,u9]
      ·rcases mxGap80 with ag|ag|ag|ag
       ·linarith only[hz,cc,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,r2,u9,g0,extra65.new6800006,ag]
       ·linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,r2,u9,g0,extra65.short63,extra65.new6800008,ag]
       ·linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,r2,u9,g0,mx9,extra65.new6800014,ag]
       ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,r2,u9,g0,mx9,ag]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,extra65.short41b,r2,r3,g0,mx9,u9]
      ·rcases en79 with big79|⟨a79,abit⟩
       ·linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p15,p16,p17,r2,u9,g0,mx9,big79,extra65.short63,extra65.new6800008]
       ·rcases mxGap80 with ag|ag|ag|ag
        ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,r2,r3,u9,g0,a79,extra65.short41b,extra65.new6800014,ag]
        ·rcases mxGap85 with nw|nw|nw|nw
         ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,r2,r3,u9,g0,a79,extra65.short41b,extra65.new6800014,nw]
         ·rcases abit with nn|⟨nn,xn,xp,xb⟩
          ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r3,u9,g0,ag,nw,nn]
          rcases qtop with qt|qt|qt|qt
          ·push Not at qt
           linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,r2,r3,a0,u9,g0,e8gate.1,nw,qt]
          ·push Not at qt
           linarith only[hz,cc,n0,p9,p10,p11,p13,p15,p16,p17,r2,r3,a0,u9,g0,e8gate.1,e8gate.2.1,nw,qt,xb]
          ·push Not at qt
           rcases gateB80 with gb|gb
           ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,r2,r3,u9,g0,extra65.short41b,ag,gb]
           ·linarith only[cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,r2,r3,u9,g0,ag,xn,nn,qt,gb]
          ·linarith only[cc,n0,p9,p10,p11,p13,p15,p16,p17,r2,u9,g0,a79,e8gate.1,extra65.short63,ag,xn,xp,nw,nn,qt]
         ·linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,r2,r3,u9,g0,extra65.new6800014,ag,nw]
         ·linarith only[n0,p8,p9,p10,p11,p15,p17,s,r2,r3,a75,u9,g0,ag,nw]
        ·linarith only[hz,cc,n0,n3,p9,p10,p11,p13,p15,p16,p17,r2,r3,u9,g0,mx9,extra65.new6800014,ag]
        ·linarith only[n0,p8,p9,p10,p11,p15,p17,s,r2,r3,a75,u9,g0,mx9,ag]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[cc,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,extra65.short41b,r3,g0,mx9,u9]
      ·linarith only[cc,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,extra65.wr72,extra65.short63,r3,g0,mx9,u9]
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,extra65.wr72,extra65.short63,cc,r3,g0,u9]
     ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.wr72,extra65.short63,cc,r2,r3,g0,u9]
     ·linarith only[hz,cc,n0,n1,p9,p10,p11,p13,p15,p16,p17,a0,g0,extra65.short63,extra65.new6800008,v80b]
     ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,extra65.wr72,extra65.short63,cc,r3,g0,u9]
  | u3hi63 r0 h75 r1 =>
    unfold qDegree uDegree at h75 r1
    unfold yDegree at h75 r0 r1
    rcases h75 with h75 | ⟨j78,r78,c78⟩
    ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,extra65.highPeak72,h75,r1]
    ·linarith only[cc,n0,p9,p10,p11,p13,p14,p15,p16,p17,extra65.short63,r78,c78,r0]
  | e8lo63 cut74 r1 r2 r3 r4 r5 r6 r7 marked =>
    exact applyE8x78 cut74 r1 r2 r3 r4 r5 r6 r7 marked
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    unfold terminalSmall.FirstPlaneUpper terminalSmall.uAoe terminalSmall.uAof at firstPlane
    rcases firstPlane with plane | plane<;>linarith only[cc,extra65.crossPlus73,extra65.highPeak72,n0,n1,odd,p10,p12,p14,p15,p16,p17,p9,plane,r0,s]
private theorem uCB1{x:ℕ->ℚ}{z:ℚ}(row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=320179000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=324074000+1145*x 6)
  (c:terminalSmall.umR x)(p:terminalSmall.utU x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11<=0)
  (direct:directObjective x z < 300249)(lead:leadingObjective x z < 302880)(even:uhL x z < 294516)
  (extra65:StableGuard63 x z)
  (e8gate:uqt x z)
  (log:Bill x z):False:=by
 simp only[directObjective,leadingObjective,uhL] at direct lead even
 have applyE8x78:=joinedE8x78 row hz extra65 e8gate (Or.inr ⟨c,p,bb⟩)
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17;unfold sRow qDegree at s
 unfold terminalSmall.umR at c;unfold terminalSmall.utU at p
 unfold uqt at e8gate
 obtain⟨⟨gateB80,gateF80,mxGap80,mxGap85,mxGate9⟩,e8gate⟩:=e8gate
 have qtop:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+160*x 1<=290000000) \/ ¬(0<=(-1274248)-x 1+3648*(x 20+x 22)+160*x 25-378*x 4-378*x 5+2752*x 6)\/1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+63952*x 25<319407003010:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+476*x 1<=290000000) \/ ¬(0<=(-1274248)-x 1+3648*(x 20+x 22)+476*x 25-378*x 4-378*x 5+2752*x 6)\/(1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+175269*x 25<319736502724/\(1000000*x 1+2572025*x 4+1285839*x 5-1209855*x 6+257419*x 20+183331*x 22+333988*x 24+379887*x 25<320272325760\/1350000000*x 1+3472239150*x 4+1735885350*x 5-1633308300*x 6-292682412*x 20-391992462*x 22+450886500*x 24<409735653677400)):=by
  exact or_iff_not_imp_left.mpr fun h0=>or_iff_not_imp_left.mpr fun h1 =>
   or_iff_not_imp_left.mpr fun h2=>e8gate.2.2.1.2 (not_not.mp h0) (not_not.mp h1) (not_not.mp h2)
 have qsharp:¬(x 20+x 5<=80000) \/ ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<292027152550:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5<=80000) \/ ¬(2702*x 20+600*x 1<=270000000) \/
     ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) \/
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<292824179590:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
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
    rcases cut74 with one | one | one
    ·linarith only[hz,c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r2,extra65.new6800006,one]
    ·linarith only[hz,n0,n3,p9,p10,p15,p17,r1,r2,extra65.cross13,extra65.new6800014,one]
    ·linarith only[hz,c,p,bb,n0,n1,p9,p10,p11,p15,p16,p17,r2,extra65.new6800010,extra65.new6800015,one]
  | uAE5 more r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    simp only[qDegree,uDegree,yDegree] at more
    rcases more with one | one | one
    ·linarith only[hz,c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r2,extra65.new6800006,one]
    ·linarith only[hz,c,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,r0,r2,extra65.cross13,extra65.new6800014,one]
    ·linarith only[hz,c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r1,r2,extra65.new6800006]
  | uAE4 j cap short76 ht low j48 axis step pay =>
    rcases pay with ⟨r0,r1,r9⟩
    simp only[F2Axis76,F2Step76,qDegree,uDegree,yDegree] at cap short76 ht low j48 axis step r0 r1 r9
    rcases cap with one | one | ⟨_,one⟩
    ·linarith only[hz,c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,j48,r9,extra65.new6800006,one]
    ·linarith only[n0,p8,p9,p10,p11,p15,p17,ht,j48,r9,extra65.short41b,extra65.cross13,extra65.new6800005,extra65.new6800014,one]
    ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p15,p16,p17,short76,j48,r1,extra65.new6800001,extra65.new6800003,one]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | ⟨a0,tw78⟩
    ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,s,r2,extra65.crossEven73x77,a0]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p15,p17,r1,r2,extra65.new6800010,extra65.new6800015,a0]
    ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p12,p13,p15,p16,p17,extra65.new6800004,extra65.new6800012,a0,tw78]
  | f3log73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[hz,c,bb,n0,n1,p9,p10,p12,p13,p14,p15,p16,p17,odd,r0,extra65.new6800010,extra65.new6800015]
  | f3flat73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[c,p,bb,n0,p9,p10,p11,p13,p14,p15,p16,p17,r0,extra65.short41b]
  | f3zero73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,short39,c,r0]
  | uACq r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[hz,c,p,bb,n0,n1,p9,p10,p11,p14,p15,p16,p17,r0,extra65.new6800008,extra65.new6800010]
  | uACp r0 =>
    simp only[qDegree,uDegree,yDegree] at r0
    rcases r0 with r0|r0|r0|r0|r0
    ·linarith only[hz,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,odd,r0,extra65.new6800006]
    ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,s,r0,extra65.highPeak72,extra65.crossPlus73]
    ·linarith only[hz,c,p,bb,n0,n1,p9,p10,p11,p14,p15,p16,p17,r0,extra65.new6800010,extra65.new6800015]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,r0,extra65.new6800006,extra65.new6800015]
    ·linarith only[hz,c,p,bb,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,r0,extra65.new6800008,extra65.new6800010]
  | uAQI r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,r0]
  | uAQJ r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p9,p10,p11,p14,p15,p16,p17,c,p,bb,direct,extra65.wr72,extra65.short63,r0]
  | uAQK cut74 jet6 km r1 =>
    simp only[qDegree,uDegree,yDegree] at cut74 km r1 jet6
    have a0:=cut74
    rcases jet6 with fee|fee<;>rcases gateB80 with gateB80|gateB80
    ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p14,p15,p16,km,extra65.short41b,fee,gateB80]
    ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,km,fee,gateB80]
    ·linarith only[n0,n3,p8,p9,p10,p11,p15,p17,km,r1,extra65.short41b,extra65.new6800014,fee,gateB80]
    ·linarith only[n0,n1,p8,p9,p10,p11,p15,p17,odd,r1,extra65.new6800006,extra65.new6800010,fee,gateB80]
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
    linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,extra65.new6800010,extra65.new6800015,r0]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    rcases r0 with r0|r0
    ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,extra65.wr72,r0]
    ·linarith only[hz,c,p,bb,n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,extra65.short63,extra65.new6800008,r0]
  | uAQG cut74 j8 bound1 bound2 g78 pay =>
    simp only[qDegree,uDegree,yDegree] at cut74 bound1 bound2 g78 pay
    rcases cut74 with ⟨a0,a1⟩
    rcases g78 with g78|g78|g78|g78<;>rcases pay with pay|pay|pay
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,g78,extra65.short63,extra65.new6800008,bound1,pay]
    ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,a0,g78,extra65.wr72,extra65.short63,extra65.new6800008,bound1,pay]
    ·linarith only[tight42,n3,p8,p9,p10,p11,p15,odd,s,a0,g78,extra65.short41b,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,g78,extra65.short63,extra65.new6800008,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p14,p15,a1,g78,extra65.short63,extra65.new6800008,bound2,pay]
    ·linarith only[tight42,n3,p8,p9,p10,p11,p15,odd,s,a0,a1,extra65.short41b,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p15,p17,g78,extra65.short63,extra65.new6800008,bound1,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,p10,p11,p15,a0,g78,extra65.short63,extra65.new6800008,bound1,bound2,pay]
    ·linarith only[tight42,n3,p8,p9,p10,p11,p15,odd,s,a0,a1,extra65.short41b,bound2,pay]
    ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,g78,extra65.wr72,extra65.short63,bound1,pay]
    ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,a0,a1,g78,extra65.wr72,extra65.short63,extra65.new6800008,pay]
    ·linarith only[tight42,n3,p8,p9,p10,p11,p14,p15,s,a0,a1,g78,extra65.short41b,pay]
  | uAQF cut74 r1 =>
    simp only[qDegree,uDegree,yDegree] at cut74 r1
    rcases cut74 with ⟨a0,a2|a2⟩
    ·rcases gateF80 with gateF80|gateF80
     ·linarith only[c,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,r1,a0,a2,extra65.short41b,gateF80]
     ·linarith only[c,bb,n0,n1,p9,p10,p12,p13,p15,p16,p17,s,r1,a0,a2,gateF80]
    ·linarith only[p8,p11,a2]
  | u3lo63 j8 cut74 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1,a75,u9,en79⟩ | ⟨u9,v80b,a0⟩
    ·rcases r4 with g0 | g0 | g0 | g0
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,extra65.short41b,r3,g0,mx9,u9]
      ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.wr72,extra65.short63,r3,g0,mx9,u9]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,extra65.short41b,r2,g0,mx9,u9]
      ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.wr72,extra65.short63,r2,g0,mx9,u9]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,extra65.short41b,r2,r3,mx9,u9]
      ·rcases en79 with big79|⟨a79,abit⟩
       ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.wr72,extra65.short63,r2,big79,mx9,u9]
       ·rcases mxGap80 with ag|ag|ag|ag
        ·linarith only[c,p,bb,n0,n3,p9,p10,p11,p15,p16,p17,r2,r3,u9,g0,a79,extra65.short41b,extra65.new6800014,ag]
        ·rcases mxGap85 with nw|nw|nw|nw
         ·linarith only[c,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,r2,r3,u9,g0,a79,extra65.short41b,extra65.new6800014,nw]
         ·rcases abit with nn|⟨nn,xn,xp,xb⟩
          ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,r3,u9,ag,nw,nn]
          rcases qtop with qt|qt|qt|qt
          ·push Not at qt
           linarith only[hz,c,bb,n0,n3,p9,p10,p12,p13,p15,p16,p17,r2,r3,a0,u9,g0,e8gate.1,nw,qt]
          ·push Not at qt
           linarith only[hz,c,bb,n0,p9,p10,p12,p13,p15,p16,p17,r2,r3,a0,u9,g0,e8gate.1,e8gate.2.1,nw,qt,xb]
          ·push Not at qt
           linarith only[c,p,bb,n0,n3,p9,p10,p11,p13,p15,p16,p17,r2,r3,u9,extra65.short41b,ag,xn,nn,qt]
          ·linarith only[c,p,bb,n0,p9,p10,p11,p13,p15,p16,p17,r2,u9,a79,e8gate.1,extra65.short63,ag,xn,xp,nw,nn,qt]
         ·linarith only[hz,c,p,bb,n0,n3,p9,p10,p13,p15,p16,p17,r2,r3,u9,g0,extra65.new6800014,ag,nw]
         ·linarith only[c,p,bb,n0,p9,p10,p11,p13,p15,p16,p17,s,r2,r3,a75,u9,ag,nw]
        ·linarith only[hz,c,p,bb,n0,n3,p9,p10,p13,p15,p16,p17,r2,r3,u9,g0,mx9,extra65.new6800014,ag]
        ·linarith only[c,p,bb,n0,p9,p10,p11,p13,p15,p16,p17,s,r2,r3,a75,u9,mx9,ag]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[c,p,bb,n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,extra65.short41b,r3,g0,mx9,u9]
      ·linarith only[c,p,bb,n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.wr72,extra65.short63,r3,g0,mx9,u9]
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.wr72,extra65.short63,c,p,bb,r3,g0,u9]
     ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.wr72,extra65.short63,c,p,bb,r2,g0,u9]
     ·linarith only[hz,c,p,bb,n0,n1,p9,p10,p11,p13,p15,p16,p17,a0,extra65.short63,extra65.new6800008,v80b]
     ·linarith only[n0,n1,p9,p10,p11,p13,p15,p16,p17,extra65.wr72,extra65.short63,c,p,bb,r3,g0,u9]
  | u3hi63 r0 h75 r1 =>
    unfold qDegree uDegree at h75 r1
    unfold yDegree at h75 r0 r1
    rcases h75 with h75 | ⟨j78,r78,c78⟩
    ·linarith only[c,p,bb,n0,p9,p10,p11,p13,p14,p15,p16,p17,extra65.highPeak72,h75,r1]
    ·linarith only[c,p,bb,n0,p9,p10,p11,p13,p14,p15,p16,p17,extra65.short63,r78,c78,r0]
  | e8lo63 cut74 r1 r2 r3 r4 r5 r6 r7 marked =>
    exact applyE8x78 cut74 r1 r2 r3 r4 r5 r6 r7 marked
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[bb,c,extra65.crossPlus73,extra65.highPeak72,n0,n1,p,p10,p12,p13,p14,p15,p16,p17,p9,r0,s]
theorem uCBz{x:ℕ->ℚ}{z:ℚ}(row:DegreeRows x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=320179000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=324074000+1145*x 6)
  (extra65:StableGuard63 x z)
  (e8gate:uqt x z)
  (log:Bill x z):terminalPrices x z:=by
 unfold terminalPrices
 by_contra fail
 push Not at fail
 obtain⟨direct,lead,even⟩:=fail
 rcases uAAX row with cc | ⟨c,p,bb⟩
 ·exact uCB0 row hz short39 tight42 cc direct lead even extra65 e8gate log
 ·exact uCB1 row hz short39 tight42 c p bb direct lead even extra65 e8gate log
end ProximityPrize.SubmissionBinaryLower.ucl
end
end UnitExpenseCut65
end ProofsFirstCharge69
