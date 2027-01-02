import ProximityPrize.SubmissionBinaryLower.EdgeProof74x8
import ProximityPrize.SubmissionBinaryLower.LongProof74
import ProximityPrize.SubmissionBinaryLower.RatioBill69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl jZ BetaKernel.Table
theorem uB8z{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}(pay:up6 x 0 0 cash):aku x z:=by
 rcases pay with ⟨ed80,x9e1228,x9e1352,r0,⟨r1,r2⟩⟩|⟨_,_,f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨_,_,f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨ex81,r20,r21,r22,r23,r24⟩|⟨ex81,_,eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨_,_,f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨_,_,eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨ex81,_,x9e873,f676,⟨eE651,⟨r53,⟨⟨r54,r54a⟩,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨_,_,f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨_,_,f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨ed80,_,_,eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨_,f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨_,_,_,x9e1079,f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨_,eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨_,_,x9e1160,f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨_,x9e1200,eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact l8z base gate (cash:=cash) ed80 x9e1228 r0 r1 r2
 ·exact l8A base gate (cash:=cash) f1057 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact l8H base gate (cash:=cash) f1095 r13 r14 r15 r16 r17 r18 r19
 ·exact l8I base gate ex81 r20 r21 r22 r23 r24
 ·exact l8J base gate (cash:=cash) ex81 r25 r26 r27 r28 r29 r30 r31 r32
 ·exact l8K base gate (cash:=cash) r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact l8L base gate (cash:=cash) r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact l8M base gate (cash:=cash) ex81 r53 r54 r54a r55 r56 r57 r58
 ·exact l8N base gate (cash:=cash) r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact l8O base gate (cash:=cash) f105 r70 r71 r72 r73 r74 r75 r76 r77
 ·exact l8B base gate (cash:=cash) ed80 r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact l8C base gate (cash:=cash) f183 r88 r89 r90 r91 r92 r93
 ·exact l8D base gate (cash:=cash) r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact l8E base gate (cash:=cash) r103 r104 r105 r106 r107 r108
 ·exact l8F base gate (cash:=cash) eE773 r109 eE773 r110 r111 r112 r113 r114
 ·exact l8G base gate (cash:=cash) r115 r116 r117 r118 r119 r120
theorem uB9J{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(pay:up6 x db (2*dt+du) cash)(cover:cash<=back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with ⟨ed80,x9e1228,x9e1352,r0,⟨r1,r2⟩⟩|⟨ed80,rate79,f1057,⟨eE1150,⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩⟩⟩|⟨ed80,rate79,f1095,⟨eE1188,⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩⟩⟩|⟨ex81,r20,r21,r22,r23,r24⟩|⟨ed80,rate79,eE532,⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩⟩|⟨ed80,rate79,f595,⟨eE572,⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩⟩⟩|⟨rate79,wide6,eE614,⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩⟩|⟨ed80,wide6,x9e873,f676,⟨eE651,⟨r53,⟨⟨r54,r54a⟩,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩⟩⟩|⟨ex81,wide6,f229,⟨eE210,⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩⟩⟩|⟨ed80,wide6,f105,⟨f269,⟨eE249,⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩⟩⟩⟩|⟨ex81,rate79,wide6,eE290,⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩⟩|⟨wide6,f183,⟨f348,⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩⟩⟩|⟨ed80,rate79,wide6,x9e1079,f878,⟨eE850,⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩⟩⟩|⟨wide6,eE887,⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩⟩|⟨ed80,wide6,x9e1160,f954,⟨eE773,⟨eE924,⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩⟩⟩⟩|⟨ed80,x9e1200,eE961,⟨r115,⟨r116,r117,r118,r119,r120⟩⟩⟩
 ·exact l77 gate fit mv bound cover ed80 x9e1228 x9e1352 r0 r1 r2
 ·exact l78 gate fit mv bound cover ed80 rate79 eE1150 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact l83 gate fit mv bound cover ed80 rate79 eE1188 r13 r14 r15 r16 r17 r18 r19
 ·exact l84 gate fit mv bound cover ex81 r20 r21 r22 r23 r24
 ·exact l85 gate fit mv bound cover ed80 rate79 eE532 r25 r26 r27 r28 r29 r30 r31 r32
 ·exact l86 gate fit mv bound cover ed80 rate79 eE572 f595 r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact l87 gate fit mv bound cover rate79 wide6 eE614 r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact l88 gate fit mv bound cover ed80 wide6 x9e873 eE651 f676 r53 r54 r55 r56 r57 r58
 ·exact l89 gate fit mv bound cover ex81 wide6 eE210 f229 r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact l9a gate fit mv bound cover ed80 wide6 eE249 f269 r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCd6 gate fit mv bound cover ex81 rate79 wide6 eE290 r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact l8a gate fit mv bound cover wide6 f348 r88 r89 r90 r91 r92 r93
 ·exact l8b gate fit mv bound cover ed80 rate79 wide6 x9e1079 eE850 f878 r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact l8c gate fit mv bound cover wide6 eE887 r103 r104 r105 r106 r107 r108
 ·exact l80 gate fit mv bound cover ed80 wide6 x9e1160 eE924 f954 r109 r110 r111 r112 r113 r114
 ·exact l82 gate fit mv bound cover ed80 x9e1200 eE961 r115 r116 r117 r118 r119 r120
end ProximityPrize.SubmissionBinaryLower.T60
section ProofsFirstCharge69
section UnitExpenseCut65
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
open BetaKernel.Table jZ
set_option maxHeartbeats 3600000
set_option maxRecDepth 8000
open T60
private theorem fJl{x:ℕ->ℚ}{z:ℚ}(row:bcD x)
  (hz:z<=x 8)
  (extra65:Xu x z)
  (e8gate:uqt x z)
  (alt:x 11-x 13-x 1+7/2-x 12/2<=0 \/
    x 11<=2*x 13+2*x 12-2/\x 11<=2*x 8+4*x 14 /\
    4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11<=0)
  (apL:dwJ x z)(r1:0<=29*(x 10/2)+15*nJ x-4*jH x-19*(kH x-x 14)-7*kH x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+jH x/4))(r2:0<=10*(x 10/2)+3*nJ x-1*jH x-8*(kH x-x 14)+26*(x 4+x 5)-10*x 5-10*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+jH x/4)+10*x 20+8*x 22)(r3:0<=17*(x 10/2)+10*nJ x-3*jH x-12*(kH x-x 14)-4*kH x+31*(x 4+x 5)-34*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+jH x/4)+2*x 22+6*x 24+1*x 25)(r4:0<=9*(x 10/2)+4*nJ x-2*jH x-8*(kH x-x 14)+17*(x 4+x 5)-1*x 5-2*x 6+5*(x 8-z)+3*(((x 18-x 19)/2)+jH x/4)+9*x 20+2*x 22+1*x 25)(r5:0<=431*(x 10/2)+200*nJ x-52*jH x-309*(kH x-x 14)-71*kH x+911*(x 4+x 5)-103*x 5-764*x 6+6*(x 8-z)+94*(((x 18-x 19)/2)+jH x/4)+155*x 20+103*x 22+28*x 24+34*x 25)(r6:0<=x 24)(r7:0<=x 25)(aZL:x 22<=x 5):False:=by
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,firstPlane,_,_,s⟩:=row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG;unfold akC kH at s
 unfold uqt at e8gate
 obtain⟨⟨gateB80,gateF80,mxGap80,mxGap85,mxGate9⟩,e8gate⟩:=e8gate
 have both:x 8+4*x 10+4*x 11+x 12-4*x 13-x 15+2*x 18-13*x 1+35<=0 /\
    2*x 11-x 12-2*x 13+2*x 15+4*x 17-2*x 8-4*x 1+13<=0:=by
  rcases alt with cc|⟨c,p,bb⟩<;>constructor
  ·linarith only[cc,p8,p9,p11,odd]
  ·linarith only[cc,kM,kJ]
  ·linarith only[bb,mI,lH,lG]
  ·linarith only[c,p,bb,mI]
 obtain⟨share2,share12⟩:=both
 have qtop:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+160*x 1<=290000000) \/ ¬(0<=(-3231118)-x 1+3648*(x 20+x 22)+160*x 25-378*x 4-378*x 5+2752*x 6)\/1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+63952*x 25<319982065418:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+476*x 1<=290000000) \/ ¬(0<=(-3231118)-x 1+3648*(x 20+x 22)+476*x 25-378*x 4-378*x 5+2752*x 6)\/(1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+175269*x 25<320306096566/\(1000000*x 1+2572025*x 4+1285839*x 5-1209855*x 6+257419*x 20+183331*x 22+333988*x 24+379887*x 25<320852202784\/1350000000*x 1+3472239150*x 4+1735885350*x 5-1633308300*x 6-292682412*x 20-391992462*x 22+450886500*x 24<410504605364100)):=by
  exact or_iff_not_imp_left.mpr fun h0=>or_iff_not_imp_left.mpr fun h1 =>
   or_iff_not_imp_left.mpr fun h2=>e8gate.2.2.1.2 (not_not.mp h0) (not_not.mp h1) (not_not.mp h2)
 have qsharp:¬(x 20+x 5<=80000) \/ ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<292557725112:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5<=80000) \/ ¬(2702*x 20+600*x 1<=270000000) \/
     ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) \/
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<293360000000:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 unfold dwJ at apL
 unfold kH at apL r1 r2 r3 r4 r5
 unfold nJ at apL r1 r2 r3 r4 r5
 unfold jH at apL r1 r2 r3 r4 r5
 rcases apL with a0 | ⟨a0,a1⟩ | ⟨a0,a1|⟨⟨a1,a2,p189,p191,p192,p193,joint,MS,shared⟩,⟨a3,a4⟩⟩⟩
 ·linarith only[n0,n1,n3,p9,p11,mI,kU,lH,lG,odd,a0,extra65.short41b,extra65.crossFour68,share2,share12]
 ·linarith only[hz,n0,n1,n3,p8,p9,p11,mI,kU,lH,lG,a0,a1,e8gate.1,e8gate.2.1,share12]
 ·rcases alt with cc | ⟨c,p,bb⟩
  ·linarith only[a0,a1,n0,p9,p11,mI,kJ,lH,lG,s,share2,share12,extra65.cross15,extra65.crossFour68,r1,cc]
  ·linarith only[extra65.nqFour76,extra65.bOo,extra65.aBO,r1,n0,p9,p12,mI,kU,kJ,lH,lG,share12,a0,a1,c,bb]
 ·have m0:min (x 22) ((x 8-z)/4)<=(x 8-z)/4:=min_le_right _ _
  have m1:min (x 22) ((x 8-z)/4)<=x 22:=min_le_left _ _
  obtain⟨cr,mk,pu,ou,j8,mn,cm,cmj,jy,jf,ld,bd,mc,pc,oc,pr1,pr2,pr3,pT,pW,pV,pr8128,pr8134,pr8135⟩:=shared
  simp only[bN6,kH,nJ,jH] at bd jf jy pr1 pr2 pr3 pT pW pV
  simp only[cO6,kH,nJ,jH] at MS
  simp only[cTw,dw4,bN6,kH,nJ,jH] at joint
  rcases qtop with g0 | g0 | g0 | g0
  ·push Not at g0
   rcases qsharp with g1 | g1 | g1
   ·push Not at g1
    linarith only[n3,p8,p9,p11,mI,kU,lH,lG,r1,aZL,p191,m1,cmj,jy,jf,ld,bd,pT,pW,pV,g1,e8gate.1,share12]
   ·push Not at g1
    linarith only[hz,n0,n3,p8,p9,kM,p11,mI,lH,lG,p191,m0,mn,cm,jf,ld,pr1,pT,g0,g1,e8gate.1,share12]
   ·linarith only[n3,p8,p9,kM,p11,mI,kU,lH,lG,r1,p191,m0,mn,cmj,jy,ld,bd,pr1,pr2,pT,g0,g1,share12]
  ·push Not at g0
   rcases qsharp with h0|h0|h0
   ·push Not at h0;linarith only[r1,n3,p8,p9,p11,mI,kU,lH,lG,e8gate.1,share12,cmj,jy,jf,ld,bd,pT,pV,pr8134,pr8135,h0]
   ·push Not at h0;linarith only[hz,aZL,n0,n3,p8,p9,kM,p11,mI,lH,lG,odd,e8gate.1,share12,p191,m0,mn,cm,jf,ld,pr1,g0,h0]
   ·linarith only[aZL,n0,p8,p9,kM,p11,mI,kU,lH,lG,share12,mn,cmj,jy,ld,bd,pr1,pr2,pr3,pT,pr8128,g0,h0]
  ·push Not at g0
   linarith only[n0,n3,p8,p9,kM,mI,kU,lH,lG,r4,p189,mn,cm,jf,ld,oc,pr2,pT,g0,extra65.cross15,extra65.crossFour68,e8gate.1,MS.1,share2]
  ·rcases qsharp with g1 | g1 | g1
   ·push Not at g1
    linarith only[n0,n3,p8,p9,p11,mI,kU,lH,lG,r3,r6,r7,p191,m0,m1,g0,g1,e8gate.1,MS.2,share12]
   ·push Not at g1
    rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
    ·push Not at gnew
     linarith only[n0,n3,p8,p9,p11,mI,lH,lG,odd,r6,p191,a4,m1,pT,g0,g1,gnew,MS.1,MS.2,share12]
    ·push Not at gnew
     linarith only[hz,n3,p8,p9,kM,p11,mI,kU,lH,lG,r6,aZL,p192,cm,jy,ld,pc,oc,pr1,pT,pW,g0,g1,gnew,share12]
    ·push Not at gnew
     linarith only[n0,n3,p8,p9,kM,mI,kU,lH,lG,p189,p192,a3,a4,g0,gnew,extra65.crossFour68,e8gate.1,MS.1,MS.2,share2]
    ·rcases qsharp76 with gs | gs | gs | gs
     ·push Not at gs
      linarith only[hz,n0,n3,p9,p11,mI,lH,lG,odd,r6,p191,a4,m0,m1,g0,g1,gs,MS.2,share2,share12]
     ·push Not at gs
      linarith only[hz,n0,n1,n3,p8,p9,p11,mI,lH,lG,odd,p192,cmj,jy,ld,pc,oc,pV,g0,g1,gnew,gs,MS.1,share12]
     ·push Not at gs
      rcases tiers77 with gl77 | gl77
      ·linarith only[r6,n0,n3,p9,kM,p11,mI,lH,lG,odd,share2,share12,p189,p192,MS.1,cm,jy,jf,mc,pc,oc,pV,g1,gl77,pr8134]
      ·linarith only[r6,aZL,n0,n3,p9,kM,p11,mI,kJ,lH,lG,share12,a1,p192,p193,cm,jy,ld,pc,oc,pr1,pW,g1,gnew,gl77]
     ·rcases tiers77 with gl77 | gl77
      ·linarith only[r6,n0,n3,p9,kM,p11,mI,lH,lG,odd,share2,share12,p189,p192,MS.1,cm,jy,jf,mc,pc,oc,pV,g1,gl77,pr8134]
      ·linarith only[r6,aZL,n0,n3,p9,kM,p11,mI,kJ,lH,lG,share12,a1,p192,p193,cm,jy,ld,pc,oc,pr1,pW,g1,gnew,gl77]
   ·rcases qnew with gnew | gnew | gnew | ⟨gnew,tiers77⟩
    ·push Not at gnew
     linarith only[n0,n3,p8,p9,p11,mI,kU,lH,lG,r3,r6,p191,a4,m0,m1,g0,g1,gnew,MS.2,share12]
    ·push Not at gnew
     rcases extra65.eGate81 with h81|h81|h81|h81
     ·linarith only[r3,r6,n1,n3,p8,p9,p11,mI,kU,lH,lG,share12,MS.1,mn,cmj,jy,jf,bd,pc,oc,pW,g0,g1,h81]
     ·linarith only[r6,n0,p8,p9,kM,p11,mI,lH,lG,odd,e8gate.1,share12,MS.1,cmj,jf,bd,mc,pc,oc,pr1,pW,pr8128,pr8135,g0,h81]
     ·linarith only[hz,r4,r6,r7,aZL,n0,n3,p8,p9,mI,lH,lG,odd,share2,share12,p191,m0,g0,gnew,h81]
     ·linarith only[r3,aZL,n3,p8,p9,p11,mI,kU,lH,lG,share12,cm,cmj,jy,jf,mc,pc,oc,pW,pr8134,pr8135,g0,gnew,h81]
    ·push Not at gnew
     linarith only[n0,p8,p9,kM,mI,kU,lH,lG,r7,p189,p192,a3,a4,cm,mc,pc,oc,pV,g0,g1,gnew,extra65.crossFour68,MS.1,share2]
    ·rcases qsharp76 with gs | gs | gs | gs
     ·push Not at gs
      linarith only[n0,n3,p8,p9,kM,p11,mI,kU,lH,lG,r3,r7,p191,m0,m1,cm,jf,ld,pc,pr1,g0,g1,gs,MS.2,share12]
     ·push Not at gs
      rcases extra65.eGate81 with h81|h81|h81|h81
      ·linarith only[r3,n3,p8,p9,p11,mI,kU,lH,lG,share12,MS.1,cmj,jf,bd,mc,pc,oc,pW,pV,pr8128,pr8135,g1,gnew,h81]
      ·linarith only[r6,aZL,n0,p8,p9,kM,p11,mI,lH,lG,odd,e8gate.1,share12,cmj,jf,bd,mc,pc,oc,pr1,pW,pr8128,pr8135,gnew,h81]
      ·linarith only[hz,n0,n1,n3,p9,g1,gs,h81]
      ·linarith only[r5,p8,p9,p11,mI,lH,lG,share12,MS.1,MS.2,cm,jy,jf,mc,pc,oc,pW,pr8128,pr8134,pr8135,g0,gnew,gs,h81]
     ·push Not at gs
      rcases tiers77 with gl77 | gl77
      ·linarith only[r6,n0,n3,p9,kM,p11,mI,lH,lG,odd,share2,share12,p189,p192,MS.1,cm,jy,jf,mc,pc,oc,pV,gs,gl77,pr8134]
      ·linarith only[r6,aZL,n0,n3,p9,kM,p11,mI,kJ,lH,lG,share12,a1,p192,p193,cm,jy,ld,pc,oc,pr1,pW,gnew,gs,gl77]
     ·rcases tiers77 with gl77 | gl77
      ·rcases extra65.eGate81 with h81|h81|h81|h81
       ·linarith only[r3,n3,p8,p9,p11,mI,kU,lH,lG,share12,MS.1,cmj,jf,mc,pc,oc,pW,pV,pr8128,pr8135,g0,g1,gl77,h81]
       ·linarith only[aZL,n0,p8,p9,kM,p11,mI,lH,lG,odd,e8gate.1,share12,cm,cmj,jf,mc,pc,oc,pr1,pr2,pW,pr8128,g0,gl77,h81]
       ·linarith only[hz,extra65.short41b,r4,aZL,n0,p8,p9,kM,mI,lH,lG,odd,share2,share12,p189,p192,a3,g0,gl77,h81]
       ·linarith only[n0,n3,p9,p11,mI,lH,lG,odd,share2,share12,p191,m1,cm,jf,ld,mc,pc,oc,pW,pV,pr8134,pr8135,g0,gl77,h81]
      ·rcases extra65.eGate81 with h81|h81|h81|h81
       ·linarith only[r3,n3,p8,p9,p11,mI,kU,lH,lG,share12,MS.1,cmj,jf,mc,pc,oc,pW,pV,pr8128,pr8135,g1,gnew,gs,h81]
       ·linarith only[r6,aZL,n0,p8,p9,kM,p11,mI,lH,lG,odd,e8gate.1,share12,cmj,jf,bd,mc,pc,oc,pr1,pW,pr8128,pr8135,gnew,h81]
       ·linarith only[hz,r4,r6,aZL,n0,n3,p8,p9,mI,lH,lG,odd,share2,share12,p191,m0,g0,gnew,gl77,h81]
       ·linarith only[aZL,n3,p8,p9,kM,p11,mI,lH,lG,share12,cm,jy,jf,ld,mc,pc,oc,pr3,pW,pV,pr8134,pr8135,gnew,gl77,h81]
private theorem lMO{x:ℕ->ℚ}{z:ℚ}(row:bcD x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2<=0)
  (direct:akU x z < 300866)(alW:akT x z < 303531)(even:uhL x z < 295074)
  (extra65:Xu x z)
  (e8gate:uqt x z)
  (log:Bill x z):False:=by
 simp only[akU,akT,uhL] at direct alW even
 have applyE8x78:=fJl row hz extra65 e8gate (Or.inl cc)
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,firstPlane,_,_,s⟩:=row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG;unfold akC kH at s
 unfold uqt at e8gate
 obtain⟨⟨gateB80,gateF80,mxGap80,mxGap85,mxGate9⟩,e8gate⟩:=e8gate
 have qtop:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+160*x 1<=290000000) \/ ¬(0<=(-3231118)-x 1+3648*(x 20+x 22)+160*x 25-378*x 4-378*x 5+2752*x 6)\/1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+63952*x 25<319982065418:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+476*x 1<=290000000) \/ ¬(0<=(-3231118)-x 1+3648*(x 20+x 22)+476*x 25-378*x 4-378*x 5+2752*x 6)\/(1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+175269*x 25<320306096566/\(1000000*x 1+2572025*x 4+1285839*x 5-1209855*x 6+257419*x 20+183331*x 22+333988*x 24+379887*x 25<320852202784\/1350000000*x 1+3472239150*x 4+1735885350*x 5-1633308300*x 6-292682412*x 20-391992462*x 22+450886500*x 24<410504605364100)):=by
  exact or_iff_not_imp_left.mpr fun h0=>or_iff_not_imp_left.mpr fun h1 =>
   or_iff_not_imp_left.mpr fun h2=>e8gate.2.2.1.2 (not_not.mp h0) (not_not.mp h1) (not_not.mp h2)
 have qsharp:¬(x 20+x 5<=80000) \/ ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<292557725112:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5<=80000) \/ ¬(2702*x 20+600*x 1<=270000000) \/
     ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) \/
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<293360000000:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 cases log with
  | sm0 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,odd,s,hz,direct,cc,r0]
  | sm1 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[cc,extra65.short41b,extra65.aM3,extra65.a2c,n0,n1,p9,kM,p11,mI,kU,kJ,lH,odd,s,r0]
  | sp r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,odd,s,direct,cc,r0]
  | dhI apL r1 r2 r3 =>
    unfold kH at apL r3
    unfold nJ at apL r3
    unfold jH at apL r1 r2 r3
    rcases apL with one | one | one
    ·rcases gateB80 with h0|h0
     ·linarith only[extra65.short41b,extra65.aJN,n0,n3,p9,kM,kU,kJ,lG,r2,one,h0]
     ·linarith only[extra65.a2c,n0,n1,n3,p9,kM,kU,kJ,lG,r2,one,h0]
    ·linarith only[hz,n0,n3,p9,kM,kJ,lG,r1,r2,extra65.cross13,extra65.aJN,one]
    ·rcases gateB80 with h0|h0
     ·linarith only[cc,extra65.short41b,extra65.aJN,n0,n3,p9,kM,p11,mI,kJ,lH,lG,r2,one,h0]
     ·linarith only[cc,extra65.aM3,extra65.a2c,n0,n1,p9,kM,p11,mI,kJ,lH,lG,r2,one,h0]
  | uAE5 more r0 r1 r2 rn81 =>
    simp only[kH,nJ,jH] at rn81
    unfold kH at r2
    unfold nJ at r2
    unfold jH at r0 r1 r2
    simp only[kH,nJ,jH] at more
    rcases more with one | one | one
    ·linarith only[hz,cc,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,r1,r2,extra65.aq6,one]
    ·linarith only[hz,cc,n0,n3,p9,kM,p11,mI,kJ,lH,lG,r0,r2,extra65.cross13,extra65.aJN,one]
    ·rcases gateB80 with h0|h0
     ·linarith only[cc,extra65.short41b,extra65.aJN,n0,n3,p9,kM,p11,mI,kJ,lH,lG,r0,r2,one,h0]
     ·linarith only[cc,extra65.aq6,extra65.bsj,n0,p9,kM,p11,mI,kJ,lH,lG,r0,r2,one,h0,rn81]
  | dhH j cap short76 ht low j48 auu step pay =>
    rcases pay with ⟨r0,r1,r9⟩
    simp only[cQ1,cQ2,kH,nJ,jH] at cap short76 ht low j48 auu step r0 r1 r9
    rcases cap with ⟨one,rn81⟩ | one | ⟨_,one⟩
    ·rcases auu with auu | auu<;>rcases step with step | step<;>
     first | (linarith only[n0,n1,n3,p8,p9,kM,p11,kJ,lG,j48,r9,extra65.aLp,auu,step,one,hz,short76,extra65.aq6,kU]) | (linarith only[extra65.a2c,n0,n1,n3,p8,p9,kM,p11,kJ,lG,j48,r9,one,step,rn81])
    ·linarith only[n0,p8,p9,kM,p11,kJ,lG,ht,j48,r9,extra65.short41b,extra65.cross13,extra65.bOo,extra65.aJN,one]
    ·linarith only[cc,n0,n1,p9,kM,p11,mI,kJ,lH,lG,short76,ht,j48,r1,extra65.aDA,extra65.blH,one]
  | dhG apL r1 r2 r3 =>
    unfold kH at apL r3
    unfold nJ at apL r3
    unfold jH at apL r1 r2 r3
    rcases apL with a0 | a0 | ⟨a0,rn81⟩
    ·linarith only[cc,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,r2,r3,extra65.crossRear9,extra65.aDA,a0]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kJ,lG,r1,r2,extra65.aBO,extra65.aF6,a0]
    ·linarith only[cc,extra65.bhL,extra65.aM3,extra65.a2c,n0,n1,p9,kM,p11,mI,kJ,lH,lG,r1,a0,rn81]
  | f3log73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[extra65.crossRear9,extra65.bhL,extra65.apT,n1,p8,p9,kM,p11,kU,kJ,lG,odd,s,r0]
  | f3flat73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[cc,n0,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,r0,extra65.short41b]
  | f3zero73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,short39,r0]
  | cMH r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[hz,cc,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,r0,extra65.apT,extra65.aBO]
  | uACp r0 =>
    simp only[kH,nJ,jH] at r0
    rcases r0 with r0|r0|r0|r0|r0
    ·linarith only[hz,n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,odd,r0,extra65.aq6]
    ·linarith only[cc,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,s,r0,extra65.short41b,extra65.wr72,extra65.apT]
    ·rcases r0 with r0|r0
     ·linarith only[hz,cc,extra65.cross13,extra65.aJN,n0,n3,p9,kM,p11,mI,kU,kJ,lH,lG,odd,r0]
     rcases gateB80 with gb|gb
     ·linarith only[extra65.short41b,extra65.bOo,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gb,r0]
     ·linarith only[extra65.apT,extra65.aM3,n0,n1,p8,p9,kM,p11,kU,kJ,lG,gb,r0]
    ·linarith only[extra65.short41b,extra65.cross15,extra65.bOo,extra65.aBO,n0,p8,p9,kM,p11,kU,kJ,lG,r0]
    ·linarith only[hz,cc,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,odd,r0,extra65.apT,extra65.aBO]
  | drK r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    rcases gateB80 with h0|h0
    ·linarith only[extra65.short41b,n0,n3,p8,p9,kM,p11,kU,kJ,lG,r0,h0]
    ·linarith only[hz,extra65.apT,n0,n1,p8,p9,kM,p11,kU,kJ,lG,r0,h0]
  | drL r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,cc,direct,extra65.wr72,extra65.short63,r0]
  | drM apL jet6 km r1 =>
    simp only[kH,nJ,jH] at apL km r1 jet6
    have a0:=apL
    rcases jet6 with kO|kO<;>rcases gateB80 with gateB80|gateB80
    ·linarith only[extra65.short41b,n0,n3,p8,p9,kM,p11,kU,kJ,lG,km,gateB80,kO.2.1]
    ·rcases kO.2.2 with f8|f8|f8
     ·linarith only[extra65.short41b,n0,n3,p8,p9,kM,p11,kU,kJ,gateB80,f8]
     ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gateB80,f8]
     ·linarith only[extra65.short63,extra65.crossPlus73,n0,n1,p8,p9,kM,p11,kJ,lG,odd,km,r1,f8]
    ·linarith only[n0,n3,p8,p9,kM,p11,kJ,lG,km,r1,kO,extra65.short41b,extra65.aJN,gateB80]
    ·linarith only[extra65.aM3,extra65.a2c,n0,n1,p8,p9,kM,p11,kJ,lG,odd,r1,kO,gateB80]
  | hPayNon73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[hz,extra65.short63,extra65.apT,n0,n1,p8,p9,kM,p11,kU,kJ,lG,r0]
  | hPayNo73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,short39,r0]
  | hPayYes73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    obtain⟨r0,new81⟩:=r0
    rcases gateB80 with h0|h0
    ·linarith only[extra65.short41b,n0,n3,p8,p9,kM,p11,kU,kJ,lG,odd,r0,h0]
    ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,h0,new81]
  | z5PayYes73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    rcases r0 with r0|⟨r0,new81⟩
    ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,extra65.wr72,r0]
    ·linarith only[cc,odd,extra65.highPeak72,extra65.crossPlus73,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,r0,new81]
  | uAQG apL j8 bound1 bound2 g78 pay =>
    simp only[kH,nJ,jH] at apL bound1 bound2 g78 pay
    rcases apL with ⟨a0,a1⟩
    rcases g78 with g78|g78|g78|g78<;>rcases pay with pay|pay|pay
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kU,kJ,lG,g78,extra65.short63,extra65.apT,bound1,pay]
    ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a0,g78,extra65.wr72,extra65.short63,extra65.apT,bound1,pay]
    ·linarith only[tight42,n3,p8,p9,kM,p11,kJ,odd,s,a0,g78,extra65.short41b,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kU,kJ,lG,g78,extra65.short63,extra65.apT,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kU,kJ,a1,g78,extra65.short63,extra65.apT,bound2,pay]
    ·linarith only[tight42,n3,p8,p9,kM,p11,kJ,odd,s,a0,a1,extra65.short41b,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kJ,lG,g78,extra65.short63,extra65.apT,bound1,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kJ,a0,g78,extra65.short63,extra65.apT,bound1,bound2,pay]
    ·linarith only[tight42,n3,p8,p9,kM,p11,kJ,odd,s,a0,a1,extra65.short41b,bound2,pay]
    ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,g78,extra65.wr72,extra65.short63,bound1,pay]
    ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a0,a1,g78,extra65.wr72,extra65.short63,extra65.apT,pay]
    ·linarith only[tight42,n3,p8,p9,kM,p11,kU,kJ,s,a0,a1,g78,extra65.short41b,pay]
  | drI w81 cw81 apL r1 =>
    simp only[kH,nJ,jH] at apL r1 cw81
    rcases apL with ⟨a0,a2|a2⟩
    ·rcases gateF80 with gateF80|gateF80
     ·have amin:8*67210<=8*(x 15-2*x 19)+(x 18-x 19)/2:=by
       rcases a0 with a0|⟨a0,_⟩ <;> linarith only[a0]
      linarith only[n0,n3,p9,kM,kJ,lG,odd,r1,cw81,amin,a2,extra65.short41b,gateF80]
     ·rcases a0 with a0|⟨a0,ww⟩
      ·linarith only[cc,n0,n1,p9,kM,p11,mI,kJ,lH,odd,s,r1,cw81,a0,a2,gateF80]
      ·linarith only[cc,n0,n1,p9,kM,p11,mI,kJ,lH,odd,s,r1,ww,a0,a2,gateF80]
    ·linarith only[p8,p11,a2]
  | cVZ j8 apL r2 r3 r4 r5 =>
    unfold kH at apL r5
    unfold nJ at apL r5
    unfold jH at apL r2 r3 r4 r5
    rcases apL with ⟨a0,a1,a75,u9,nw81,en79⟩ | ⟨nw81,u9,v80b,a0⟩
    ·rcases r4 with g0 | g0 | g0 | g0
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[cc,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.short41b,r3,g0,mx9,u9]
      ·rcases mxGap80 with h0|h0|h0|h0
       ·linarith only[hz,cc,extra65.aq6,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r3,u9,g0,h0]
       ·linarith only[hz,cc,extra65.short63,extra65.apT,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,r3,u9,g0,h0]
       ·linarith only[hz,cc,extra65.aJN,n0,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r3,u9,g0,mx9,h0]
       ·linarith only[cc,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r3,u9,g0,mx9,h0]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[cc,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.short41b,r2,g0,mx9,u9]
      ·rcases mxGap80 with ag|ag|ag|ag
       ·linarith only[hz,cc,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,extra65.aq6,ag]
       ·rcases gateB80 with h0|h0
        ·linarith only[cc,extra65.short41b,n0,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,ag,h0]
        ·rcases gateF80 with h1|h1
         ·linarith only[cc,n0,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,ag,h0,h1]
         ·linarith only[hz,cc,extra65.short63,extra65.apT,n0,n1,n3,p8,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,ag,h0,h1]
       ·linarith only[hz,cc,n0,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,mx9,extra65.aJN,ag]
       ·linarith only[cc,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,mx9,ag]
     ·obtain ⟨g0,dl⟩:=g0
      rcases mxGate9 with mx9|mx9
      ·linarith only[cc,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.short41b,r2,g0,mx9,u9]
      ·rcases mxGap80 with ag|ag|ag|ag
       ·linarith only[hz,cc,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,extra65.aq6,ag]
       ·rcases gateB80 with h0|h0
        ·linarith only[cc,extra65.short41b,n0,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,ag,h0]
        ·rcases gateF80 with h1|h1
         ·linarith only[cc,n0,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,ag,h0,h1,dl]
         ·linarith only[hz,cc,extra65.short63,extra65.apT,n0,n1,n3,p8,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,ag,h0,h1,dl]
       ·linarith only[hz,cc,n0,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,mx9,extra65.aJN,ag]
       ·linarith only[cc,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,mx9,ag]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[cc,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.short41b,r3,g0,mx9,u9]
      ·linarith only[cc,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.wr72,extra65.short63,r3,g0,mx9,u9]
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith only[n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.wr72,extra65.short63,cc,r3,g0,u9]
     ·rcases gateB80 with h0|h0
      ·linarith only[cc,extra65.short41b,n0,n3,p9,kM,p11,mI,kJ,lH,lG,odd,r2,u9,g0,h0]
      ·rcases gateF80 with h1|h1
       ·linarith only[cc,n0,n3,p9,kM,p11,mI,kJ,lH,lG,odd,r2,u9,g0,h0,h1]
       ·linarith only[cc,extra65.short63,n0,p9,kM,p11,mI,kU,kJ,lH,lG,r2,u9,g0,h1,nw81]
     ·obtain ⟨_,g0⟩:=g0
      rcases gateB80 with h0|h0
      ·linarith only[cc,extra65.short41b,n0,n3,p9,kM,p11,mI,kJ,lH,lG,r2,r3,u9,g0,h0]
      ·linarith only[cc,extra65.short63,n0,n1,p9,kM,p11,mI,kJ,lH,lG,r2,r3,v80b,g0,nw81]
     ·linarith only[n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.wr72,extra65.short63,cc,r3,g0,u9]
  | cVY r0 h75 r1 =>
    unfold kH nJ at h75 r1
    unfold jH at h75 r0 r1
    rcases h75 with h75 | ⟨j78,r78,c78⟩
    ·linarith only[n0,p8,p9,kM,p11,kU,kJ,lG,extra65.highPeak72,h75,r1]
    ·linarith only[cc,n0,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.short63,r78,c78,r0]
  | cVl apL r1 r2 r3 r4 r5 r6 r7 aZL =>
    exact applyE8x78 apL r1 r2 r3 r4 r5 r6 r7 aZL
  | d8 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    unfold lZ.elJ lZ.aQN lZ.aQO at firstPlane
    rcases firstPlane with plane | plane<;>linarith only[cc,extra65.crossPlus73,extra65.highPeak72,n0,n1,odd,kM,p12,kU,kJ,lH,lG,p9,plane,r0,s]
private theorem lMP{x:ℕ->ℚ}{z:ℚ}(row:bcD x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6)
  (c:lZ.umR x)(p:lZ.utU x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11<=0)
  (direct:akU x z < 300866)(alW:akT x z < 303531)(even:uhL x z < 295074)
  (extra65:Xu x z)
  (e8gate:uqt x z)
  (log:Bill x z):False:=by
 simp only[akU,akT,uhL] at direct alW even
 have applyE8x78:=fJl row hz extra65 e8gate (Or.inr ⟨c,p,bb⟩)
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG;unfold akC kH at s
 unfold lZ.umR at c;unfold lZ.utU at p
 unfold uqt at e8gate
 obtain⟨⟨gateB80,gateF80,mxGap80,mxGap85,mxGate9⟩,e8gate⟩:=e8gate
 have qtop:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+160*x 1<=290000000) \/ ¬(0<=(-3231118)-x 1+3648*(x 20+x 22)+160*x 25-378*x 4-378*x 5+2752*x 6)\/1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+63952*x 25<319982065418:=by
  have g:=e8gate.2.2.1.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qnew:¬(x 20+x 5<=60000) \/ ¬(3648*(x 20+x 22)+476*x 1<=290000000) \/ ¬(0<=(-3231118)-x 1+3648*(x 20+x 22)+476*x 25-378*x 4-378*x 5+2752*x 6)\/(1000000*x 1+2572029*x 4+1285841*x 5-1209858*x 6+256814*x 20+183251*x 22+333990*x 24+175269*x 25<320306096566/\(1000000*x 1+2572025*x 4+1285839*x 5-1209855*x 6+257419*x 20+183331*x 22+333988*x 24+379887*x 25<320852202784\/1350000000*x 1+3472239150*x 4+1735885350*x 5-1633308300*x 6-292682412*x 20-391992462*x 22+450886500*x 24<410504605364100)):=by
  exact or_iff_not_imp_left.mpr fun h0=>or_iff_not_imp_left.mpr fun h1 =>
   or_iff_not_imp_left.mpr fun h2=>e8gate.2.2.1.2 (not_not.mp h0) (not_not.mp h1) (not_not.mp h2)
 have qsharp:¬(x 20+x 5<=80000) \/ ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6)\/1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<292557725112:=by
  have g:=e8gate.2.2.2.1
  by_contra! hh
  exact(not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
 have qsharp76:¬(x 20+x 5<=80000) \/ ¬(2702*x 20+600*x 1<=270000000) \/
     ¬(0<=801754322-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) \/
     1000000*x 1+2349900*x 4+1174830*x 5-1187820*x 6-85480*z+155800*x 20+137100*x 25<293360000000:=by
  have g:=e8gate.2.2.2.2
  by_contra! hh
  exact(not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 cases log with
  | sm0 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,n3,p8,p9,kM,p12,mI,lH,lG,odd,s,hz,direct,c,bb,r0]
  | sm1 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[tight42,c,p,bb,extra65.crossPlus73,n0,n1,p9,kM,p12,mI,kU,kJ,lH,lG,s,r0]
  | sp r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,n3,p8,p9,p11,p12,mI,kU,lH,lG,s,direct,c,bb,r0]
  | dhI apL r1 r2 r3 =>
    unfold kH at apL r3
    unfold nJ at apL r3
    unfold jH at apL r1 r2 r3
    rcases apL with one | one | one
    ·linarith only[hz,c,p,bb,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,r2,extra65.aq6,one]
    ·linarith only[hz,n0,n3,p9,kM,kJ,lG,r1,r2,extra65.cross13,extra65.aJN,one]
    ·rcases gateB80 with h0|h0
     ·linarith only[c,p,bb,extra65.short41b,extra65.aJN,n0,n3,p9,kM,p11,kJ,lH,lG,r2,one,h0]
     ·linarith only[c,p,bb,extra65.aM3,extra65.a2c,n0,n1,p9,kM,p11,kJ,lH,lG,r2,one,h0]
  | uAE5 more r0 r1 r2 rn81 =>
    simp only[kH,nJ,jH] at rn81
    unfold kH at r2
    unfold nJ at r2
    unfold jH at r0 r1 r2
    simp only[kH,nJ,jH] at more
    rcases more with one | one | one
    ·linarith only[hz,c,p,bb,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,r2,extra65.aq6,one]
    ·linarith only[hz,c,bb,n0,n3,p9,kM,p12,mI,kJ,lH,lG,r0,r2,extra65.cross13,extra65.aJN,one]
    ·rcases gateB80 with h0|h0
     ·linarith only[c,p,bb,extra65.short41b,extra65.aJN,n0,n3,p9,kM,p11,mI,kJ,lH,lG,r2,one,h0]
     ·linarith only[c,p,bb,extra65.aq6,extra65.bsj,n0,p9,kM,p11,mI,kJ,lH,lG,r2,one,h0,rn81]
  | dhH j cap short76 ht low j48 auu step pay =>
    rcases pay with ⟨r0,r1,r9⟩
    simp only[cQ1,cQ2,kH,nJ,jH] at cap short76 ht low j48 auu step r0 r1 r9
    rcases cap with ⟨one,rn81⟩ | one | ⟨_,one⟩
    ·linarith only[hz,c,p,bb,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,j48,r9,extra65.aq6,one]
    ·linarith only[n0,p8,p9,kM,p11,kJ,lG,ht,j48,r9,extra65.short41b,extra65.cross13,extra65.bOo,extra65.aJN,one]
    ·linarith only[c,p,bb,n0,n1,p9,kM,p11,mI,kJ,lH,lG,short76,j48,r1,extra65.aDA,extra65.blH,one]
  | dhG apL r1 r2 r3 =>
    unfold kH at apL r3
    unfold nJ at apL r3
    unfold jH at apL r1 r2 r3
    rcases apL with a0 | a0 | ⟨a0,rn81⟩
    ·linarith only[c,p,bb,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,s,r2,extra65.crossEven73x77,a0]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kJ,lG,r1,r2,extra65.aBO,extra65.aF6,a0]
    ·linarith only[c,p,bb,extra65.bhL,extra65.aM3,extra65.a2c,n0,n1,p9,kM,mI,kJ,lH,lG,r1,a0,rn81]
  | f3log73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[extra65.crossRear9,extra65.bhL,extra65.apT,n1,p8,p9,kM,p11,kU,kJ,lG,odd,s,r0]
  | f3flat73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[c,p,bb,n0,p9,kM,p11,mI,kU,kJ,lH,lG,r0,extra65.short41b]
  | f3zero73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,short39,c,r0]
  | cMH r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[hz,c,p,bb,n0,n1,p9,kM,p11,kU,kJ,lH,lG,r0,extra65.apT,extra65.aBO]
  | uACp r0 =>
    simp only[kH,nJ,jH] at r0
    rcases r0 with r0|r0|r0|r0|r0
    ·linarith only[hz,n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,odd,r0,extra65.aq6]
    ·linarith only[c,p,bb,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,s,r0,extra65.highPeak72,extra65.crossPlus73]
    ·rcases r0 with r0|r0
     ·linarith only[hz,bb,extra65.cross13,extra65.aJN,n0,n3,p8,p9,kM,mI,kU,kJ,lG,r0]
     rcases gateB80 with gb|gb
     ·linarith only[extra65.short41b,extra65.bOo,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gb,r0]
     ·linarith only[extra65.apT,extra65.aM3,n0,n1,p8,p9,kM,p11,kU,kJ,lG,gb,r0]
    ·linarith only[extra65.short41b,extra65.cross15,extra65.bOo,extra65.aBO,n0,p8,p9,kM,p11,kU,kJ,lG,r0]
    ·linarith only[hz,c,p,bb,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,r0,extra65.apT,extra65.aBO]
  | drK r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    rcases gateB80 with h0|h0
    ·linarith only[extra65.short41b,n0,n3,p8,p9,kM,p11,kU,kJ,lG,r0,h0]
    ·linarith only[hz,extra65.apT,n0,n1,p8,p9,kM,p11,kU,kJ,lG,r0,h0]
  | drL r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,p9,kM,p11,kU,kJ,lH,lG,c,p,bb,direct,extra65.wr72,extra65.short63,r0]
  | drM apL jet6 km r1 =>
    simp only[kH,nJ,jH] at apL km r1 jet6
    have a0:=apL
    rcases jet6 with kO|kO<;>rcases gateB80 with gateB80|gateB80
    ·linarith only[c,p,bb,n0,n3,p9,kM,p11,mI,kU,kJ,lH,km,extra65.short41b,kO.1,gateB80]
    ·linarith only[c,p,bb,n0,n1,n3,p9,kM,p11,mI,kU,kJ,lH,km,kO.1,gateB80]
    ·linarith only[n0,n3,p8,p9,kM,p11,kJ,lG,km,r1,extra65.short41b,extra65.aJN,kO,gateB80]
    ·linarith only[bb,extra65.aM3,extra65.a2c,n0,n1,p8,p9,kM,p11,mI,kJ,lG,r1,kO,gateB80]
  | hPayNon73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[hz,extra65.short63,extra65.apT,n0,n1,p8,p9,kM,p11,kU,kJ,lG,r0]
  | hPayNo73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,short39,r0]
  | hPayYes73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    obtain⟨r0,new81⟩:=r0
    rcases gateB80 with h0|h0
    ·linarith only[bb,extra65.short41b,n0,n3,p8,p9,kM,p11,mI,kU,kJ,r0,h0]
    ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,h0,new81]
  | z5PayYes73 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    rcases r0 with r0|⟨r0,new81⟩
    ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,extra65.wr72,r0]
    ·linarith only[c,p,bb,extra65.highPeak72,extra65.crossPlus73,n0,n1,p9,kM,p11,mI,kU,kJ,lH,lG,r0,new81]
  | uAQG apL j8 bound1 bound2 g78 pay =>
    simp only[kH,nJ,jH] at apL bound1 bound2 g78 pay
    rcases apL with ⟨a0,a1⟩
    rcases g78 with g78|g78|g78|g78<;>rcases pay with pay|pay|pay
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kU,kJ,lG,g78,extra65.short63,extra65.apT,bound1,pay]
    ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a0,g78,extra65.wr72,extra65.short63,extra65.apT,bound1,pay]
    ·linarith only[tight42,n3,p8,p9,kM,p11,kJ,odd,s,a0,g78,extra65.short41b,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kU,kJ,lG,g78,extra65.short63,extra65.apT,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kU,kJ,a1,g78,extra65.short63,extra65.apT,bound2,pay]
    ·linarith only[tight42,n3,p8,p9,kM,p11,kJ,odd,s,a0,a1,extra65.short41b,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kJ,lG,g78,extra65.short63,extra65.apT,bound1,bound2,pay]
    ·linarith only[hz,n0,n1,p8,p9,kM,p11,kJ,a0,g78,extra65.short63,extra65.apT,bound1,bound2,pay]
    ·linarith only[tight42,n3,p8,p9,kM,p11,kJ,odd,s,a0,a1,extra65.short41b,bound2,pay]
    ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,g78,extra65.wr72,extra65.short63,bound1,pay]
    ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,a0,a1,g78,extra65.wr72,extra65.short63,extra65.apT,pay]
    ·linarith only[tight42,n3,p8,p9,kM,p11,kU,kJ,s,a0,a1,g78,extra65.short41b,pay]
  | drI w81 cw81 apL r1 =>
    simp only[kH,nJ,jH] at apL r1 cw81
    rcases apL with ⟨a0,a2|a2⟩
    ·rcases gateF80 with gateF80|gateF80
     ·have amin:8*67210<=8*(x 15-2*x 19)+(x 18-x 19)/2:=by
       rcases a0 with a0|⟨a0,_⟩ <;> linarith only[a0]
      linarith only[c,bb,n0,n3,p9,kM,p12,mI,kJ,lH,lG,r1,cw81,amin,a2,extra65.short41b,gateF80]
     ·rcases a0 with a0|⟨a0,ww⟩
      ·linarith only[c,p,bb,n0,n1,p9,p11,mI,lH,lG,s,r1,cw81,a0,a2,gateF80]
      ·linarith only[c,p,bb,n0,n1,p9,p11,mI,lH,lG,s,r1,ww,a0,a2,gateF80]
    ·linarith only[p8,p11,a2]
  | cVZ j8 apL r2 r3 r4 r5 =>
    unfold kH at apL r5
    unfold nJ at apL r5
    unfold jH at apL r2 r3 r4 r5
    rcases apL with ⟨a0,a1,a75,u9,nw81,en79⟩ | ⟨nw81,u9,v80b,a0⟩
    ·rcases r4 with g0 | g0 | g0 | g0
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[c,p,bb,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,extra65.short41b,r3,g0,mx9,u9]
      ·linarith only[c,p,bb,n0,n1,p9,kM,p11,mI,kJ,lH,lG,extra65.wr72,extra65.short63,r3,g0,mx9,u9]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[c,p,bb,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,extra65.short41b,r2,g0,mx9,u9]
      ·linarith only[c,p,bb,n0,n1,p9,kM,p11,mI,kJ,lH,lG,extra65.wr72,extra65.short63,r2,g0,mx9,u9]
     ·obtain ⟨g0,dl⟩:=g0
      rcases mxGate9 with mx9|mx9
      ·linarith only[c,p,bb,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,extra65.short41b,r2,g0,mx9,u9]
      ·linarith only[c,p,bb,n0,n1,p9,kM,p11,mI,kJ,lH,lG,extra65.wr72,extra65.short63,r2,g0,mx9,u9]
     ·rcases mxGate9 with mx9|mx9
      ·linarith only[c,p,bb,n0,n1,n3,p9,kM,p11,mI,kJ,lH,lG,extra65.short41b,r3,g0,mx9,u9]
      ·linarith only[c,p,bb,n0,n1,p9,kM,p11,mI,kJ,lH,lG,extra65.wr72,extra65.short63,r3,g0,mx9,u9]
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith only[n0,n1,p9,kM,p11,mI,kJ,lH,lG,extra65.wr72,extra65.short63,c,p,bb,r3,g0,u9]
     ·linarith only[hz,c,p,bb,extra65.short63,extra65.apT,n0,n1,p9,kM,p11,mI,kJ,lH,lG,v80b,g0]
     ·obtain ⟨_,g0⟩:=g0
      linarith only[hz,c,p,bb,n0,n1,p9,kM,p11,mI,kJ,lH,lG,a0,extra65.short63,extra65.apT,v80b]
     ·linarith only[n0,n1,p9,kM,p11,mI,kJ,lH,lG,extra65.wr72,extra65.short63,c,p,bb,r3,g0,u9]
  | cVY r0 h75 r1 =>
    unfold kH nJ at h75 r1
    unfold jH at h75 r0 r1
    rcases h75 with h75 | ⟨j78,r78,c78⟩
    ·linarith only[c,p,bb,n0,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.highPeak72,h75,r1]
    ·linarith only[c,p,bb,n0,p9,kM,p11,mI,kU,kJ,lH,lG,extra65.short63,r78,c78,r0]
  | cVl apL r1 r2 r3 r4 r5 r6 r7 aZL =>
    exact applyE8x78 apL r1 r2 r3 r4 r5 r6 r7 aZL
  | d8 r0 =>
    unfold kH at r0
    unfold nJ at r0
    unfold jH at r0
    linarith only[bb,c,extra65.crossPlus73,extra65.highPeak72,n0,n1,p,kM,p12,mI,kU,kJ,lH,lG,p9,r0,s]
theorem uCBz{x:ℕ->ℚ}{z:ℚ}(row:bcD x)
  (hz:z<=x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)<=320796000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)<=324779000+1145*x 6)
  (extra65:Xu x z)
  (e8gate:uqt x z)
  (log:Bill x z):a8B x z:=by
 unfold a8B
 by_contra fail
 push Not at fail
 obtain⟨direct,alW,even⟩:=fail
 rcases aOB row with cc | ⟨c,p,bb⟩
 ·exact lMO row hz short39 tight42 cc direct alW even extra65 e8gate log
 ·exact lMP row hz short39 tight42 c p bb direct alW even extra65 e8gate log
end ProximityPrize.SubmissionBinaryLower.ucl
end
end UnitExpenseCut65
end ProofsFirstCharge69
