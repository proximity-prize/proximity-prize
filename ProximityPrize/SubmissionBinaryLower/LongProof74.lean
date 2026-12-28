import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 10500000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem dD {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r0:528525*0+528525*0<=94395*(x 10/2)+434130*x_C x-434130*xKB x+94395*(x_B x-x 14)-434130*x_B x+434130*(x 4+x 5)+434130*x 6-27784320*(1)+339735*(1)+48986*cash)
 (r1:14*0+13*0<=3*(x 10/2)+10*x_C x+2*(x_B x-x 14)-10*x_B x+14*(x 4+x 5)-640*(1)+cash)
 (r2:xKB x=1024)
 (r3:169*0+106*0<=53*(x 10/2)+53*x_C x-106*xKB x-10*(x_B x-x 14)-53*x_B x+ 63*(x 4+x 5)-212*x 6-3392+142*1)
 (r4:166*0+104*0<=52*(x 10/2)+52*x_C x-104*xKB x-10*(x_B x-x 14)-52*x_B x+ 92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r5:46*0+33*0<=13*(x 10/2)+20*x_C x-33*xKB x-20*x_B x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 have a7:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra534,r2,r3]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra534,r2,r3]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r2,r3]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r2,r3]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r2,r3]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r2,r3]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r2,r3]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r2,r3]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,r2,r3]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,r2,r3]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r2,r3,a7]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.extra359,r2,r3,d0]
theorem dF {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r6:41*0+26*0<=13*(x 10/2)+13*x_C x+15*xKB x-2*(x_B x-x 14)-13*x_B x+28*(x 4+x 5)-50*x 6-52*(1))
 (r7:45*0+28*0<=14*(x 10/2)+14*x_C x-15*xKB x-3*(x_B x-x 14)-13*x_B x+17*(x 4+x 5)-56*x 6-56*(1))
 (r8:64<=xKB x)
 (r9:76*0+47*0<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((xKB x)))
 (r10:99*0+62*0<=31*(x 10/2)+31*x_C x-14*xKB x-6*(x_B x-x 14)-31*x_B x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r11:76*0+47*0<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+x_B x/16)
 (r12:16*0+10*0<=5*(x 10/2)+5*x_C x+2*xKB x-(x_B x-x 14)-5*x_B x+12*(x 4+x 5)-20*x 6-20*(1))
 (r13:43600542555024*0+27250339096890*0<=0xc645b64149d*(x 10/2)+0xc645b64149d*x_C x-0xd29c4610f58*xKB x-2725033909689*(x_B x-x 14)-0xbd365b61be9*x_B x+35137115693750*(x 4+x 5)-54500678193780*x 6-54500678193780*(1))
 (r14:375869*0+303947*0<=93966*(x 10/2)+209981*x_C x-107117*xKB x+22044*(x_B x-x 14)-209970*x_B x+1000003*(x 4+x 5)-428833*x 6-839880*(1)+44541*cash+464046*0)
 (a8:16*0+10*0<=5*(x 10/2)+5*x_C x-6*xKB x-(x_B x-x 14)-5*x_B x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r16:96*0+60*0<=30*(x 10/2)+30*x_C x-13*xKB x-6*(x_B x-x 14)-30*x_B x+62*(x 4+x 5)-73*x 6+30*(-4)):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r6 r7 r8 r9 r10 r11 r12 r13 r14 a8 r16
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 have a7:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,odd,gate.extra376,r9]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r6,r7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra400,r8,r9]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r7,r8,r9]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,op1,r7,r12,r13]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r7,r16]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,op3,r16]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r8,r9,r12]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,op3,gate.extra534,r7,r16]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra534,r11]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r12,r13,a7]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.extra359,r13,r16,d0]
theorem hP {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r6:41*0+26*0<=13*(x 10/2)+13*x_C x+15*xKB x-2*(x_B x-x 14)-13*x_B x+28*(x 4+x 5)-50*x 6-52*(1))
 (r7:45*0+28*0<=14*(x 10/2)+14*x_C x-15*xKB x-3*(x_B x-x 14)-13*x_B x+17*(x 4+x 5)-56*x 6-56*(1))
 (r8:64<=xKB x)
 (r9:76*0+47*0<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((xKB x)))
 (r10:99*0+62*0<=31*(x 10/2)+31*x_C x-14*xKB x-6*(x_B x-x 14)-31*x_B x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r11:76*0+47*0<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+x_B x/16)
 (a7:67*0+42*0<=21*(x 10/2)+21*x_C x+17*xKB x-4*(x_B x-x 14)-21*x_B x+42*(x 4+x 5)-84*x 6-168*(1))
 (r18:43600542555024*0+27250339096890*0<=0xc645b64149d*(x 10/2)+0xc645b64149d*x_C x-0xd29c4610f58*xKB x-2725033909689*(x_B x-x 14)-0xbd365b61be9*x_B x+35137115693750*(x 4+x 5)-54500678193780*x 6-0x6322db20a4e8*(1))
 (a9:196058*0+196051*0<=35516*(x 10/2)+160535*x_C x+2701*xKB x+35509*(x_B x-x 14)-160509*x_B x+1000003*(x 4+x 5)-176027*x 6-1284072*(1)+33337*cash)
 (r20:441*0+285*0<=135*(x 10/2)+150*x_C x-75*xKB x-21*(x_B x-x 14)-150*x_B x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r6 r7 r8 r9 r10 r11 a7 r18 a9 r20
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 have a8:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,p17,gate.extra534,gate.extra359,r10]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r6,r7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra400,r8,r9]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r7,r8,r9]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,r7,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,odd,op3,r11]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r10]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r8,r9,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,gate.extra534,r9]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r9,r18]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,a7,r18,a8]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,r7,r10,d0]
theorem hQ {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r21:2584*0+2584*0<=459*(x 10/2)+2125*x_C x-408*xKB x+459*(x_B x-x 14)-2125*x_B x+2992*(x 4+x 5)-2992*x 6-34000*(1)+2992*((xKB x+44)/2)+464*cash)
 (a7:16*0+16*0<=3*(x 10/2)+13*x_C x+3*(x_B x-x 14)-13*x_B x+58*(x 4+x 5)-208*(1)+2*cash)
 (r23:256<=xKB x)
 (r24:83*0+52*0<=26*(x 10/2)+26*x_C x-52*xKB x-5*(x_B x-x 14)-26*x_B x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((xKB x)+44)/2))
 (r25:182*0+114*0<=57*(x 10/2)+57*x_C x-114*xKB x-11*(x_B x-x 14)-57*x_B x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((xKB x+44)/2))
 (r26:62*0+40*0<=19*(x 10/2)+21*x_C x-40*xKB x-3*(x_B x-x 14)-21*x_B x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((xKB x+44)/2)+1*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r21 a7 r23 r24 r25 r26
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 have a8:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r23,r24]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r23,r24]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r23,r24]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r23,r24]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,gate.extra359,r23,r24]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r23,r24]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r23,r25]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r23,r24]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.extra376,r23,r24]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,r23,r24]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.extra359,r24,a8]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,r23,r24,d0]
theorem hT {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r27:13748710*0+8654670*0<=4327335*(x 10/2)+4327335*x_C x-8654670*xKB x-766705*(x_B x-x 14)-4327335*x_B x+11231424*(x 4+x 5)-17309340*x 6-138474720*(1)+12215300*(xKB x/3))
 (r28:27600046*0+17373942*0<=8686971*(x 10/2)+8686971*x_C x-17373942*xKB x-1539133*(x_B x-x 14)-8686971*x_B x+22002864*(x 4+x 5)-34747884*x 6-277983072*(1)+24521780*(xKB x/3))
 (r29:512<=xKB x)
 (a7:67*0+42*0<=21*(x 10/2)+21*x_C x-42*xKB x-4*(x_B x-x 14)-21*x_B x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((xKB x)/3))
 (r31:265*0+166*0<=83*(x 10/2)+83*x_C x-166*xKB x-16*(x_B x-x 14)-83*x_B x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(xKB x/3))
 (a9:39*0+39*0<=7*(x 10/2)+32*x_C x-29*xKB x+7*(x_B x-x 14)-32*x_B x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(xKB x/3)+5*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r27 r28 r29 a7 r31 a9
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 have a8:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra534,r29,r31]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,s,gate.extra533,r27,r29]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,r28,r29,a7]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,a7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r28,r29,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r29,a7]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,r28,r29,a7]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,a7]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op3,r29,a7]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,r29,r31]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.extra534,r27,a8]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n3,p9,p10,p14,p15,p17,gate.short41b,gate.extra376,r28,r29,a7,d0]
theorem hU {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r33:528525*0+528525*0<=94395*(x 10/2)+434130*x_C x-434130*xKB x+94395*(x_B x-x 14)-434130*x_B x+434130*(x 4+x 5)-434130*x 6-27784320*(1)+339735*(xKB x/4)+48986*cash)
 (a9:16*0+16*0<=3*(x 10/2)+13*x_C x+3*(x_B x-x 14)-13*x_B x+13*(x 4+x 5)-14*x 6-832*(1)+5*(xKB x/4)+4*cash)
 (r35:2048<=xKB x)
 (a7:51*0+32*0<=16*(x 10/2)+16*x_C x-32*xKB x-3*(x_B x-x 14)-16*x_B x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((xKB x)/4))
 (a8:1470*0+922*0<=461*(x 10/2)+461*x_C x-922*xKB x-87*(x_B x-x 14)-461*x_B x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(xKB x/4))
 (ai:78*0+53*0<=23*(x 10/2)+30*x_C x-53*xKB x-2*(x_B x-x 14)-30*x_B x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(xKB x/4)+1*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r33 a9 r35 a7 a8 ai
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have ab:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r35,a7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r35,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r35,a7]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r35,a7]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r35,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r35,a7]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r35,a7,a8]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r35,a7]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,r35,a7]
 ·linarith only[base.hz,n0,n3,p9,p10,p14,p15,p17,gate.extra376,r35,a7,a8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r35,a7,ab]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op3,r35,a7,d0]
theorem hW {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (a7:2048<=xKB x)
 (r40:51*0+32*0<=16*(x 10/2)+16*x_C x-32*xKB x-3*(x_B x-x 14)-16*x_B x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r41:41*0+26*0<=13*(x 10/2)+13*x_C x-26*xKB x-2*(x_B x-x 14)-13*x_B x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (a8:22322*0+14000*0<=7000*(x 10/2)+7000*x_C x-14000*xKB x-1322*(x_B x-x 14)-7000*x_B x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r43:46*0+33*0<=13*(x 10/2)+20*x_C x-33*xKB x-20*x_B x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at a7 r40 r41 a8 r43
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 have a9:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,a7,r40,r41]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,a7,r40]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross13,a7,r40]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.wr72,a7,r40,a8]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross13,a7,r40]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,gate.extra376,a7,a8]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,op3,a7,r40,r41]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,a7,r40,a8]
 ·linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,s,op3,a7,a8]
 ·linarith only[n0,n1,p9,p10,p14,p15,p17,s,base.short39,a7,r41]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short63,a7,r40,a9]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,gate.cross13,a7,r40,d0]
theorem hZ {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r44:101*0+64*0<=32*(x 10/2)+32*x_C x-64*xKB x-5*(x_B x-x 14)-32*x_B x+37*(x 4+x 5)-128*x 6-512*(1))
 (ab:342693*0+217152*0<=108576*(x 10/2)+108576*x_C x-217152*xKB x-16965*(x_B x-x 14)-108576*x_B x+280000*(x 4+x 5)-434304*x 6-1737216*(1))
 (a8:22*0+14*0<=7*(x 10/2)+7*x_C x-7*xKB x-(x_B x-x 14)-7*x_B x+8*(x 4+x 5)-28*x 6-112*(1))
 (r47:22*0+14*0<=7*(x 10/2)+7*x_C x-6*xKB x-(x_B x-x 14)-7*x_B x+8*(x 4+x 5)-28*x 6-112*(1))
 (r48:4096<=xKB x)
 (a7:35*0+22*0<=11*(x 10/2)+11*x_C x-19*xKB x-2*(x_B x-x 14)-11*x_B x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r50:35*0+22*0<=11*(x 10/2)+11*x_C x-22*xKB x-2*(x_B x-x 14)-11*x_B x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r51:484*0+304*0<=152*(x 10/2)+152*x_C x-304*xKB x-28*(x_B x-x 14)-152*x_B x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r52:46*0+33*0<=13*(x 10/2)+20*x_C x-33*xKB x-20*x_B x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r44 ab a8 r47 r48 a7 r50 r51 r52
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 have a9:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r48,r50]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r44,r48]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,r44,r48]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r44,r48]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op1,r44,r48]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r48,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,r44,r48]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,r44,r48]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op1,r44,r48]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,base.short39,r44,r48]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r44,r48,a9]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.extra359,r48,a7,d0]
theorem uQ {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (a8:1504344*0+1067109*0<=424246*(x 10/2)+642863*x_C x-318178*xKB x-12989*(x_B x-x 14)-642854*x_B x+1000003*(x 4+x 5)-999997*x 6-1285708*(1)+72875*cash+437233*0)
 (r54:32<=xKB x)
 (r55:0<=7*(x 10/2)+8*x_C x-4*xKB x-2*(x_B x-x 14)-7*x_B x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (a7:64*0+40*0<=20*(x 10/2)+20*x_C x+(-9)*xKB x+(-4)*(x_B x-x 14)+(-20)*x_B x+41*(x 4+x 5)+(-63)*x 6-40):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at a8 r54 r55 a7
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have a9:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,a7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,a7]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,a7]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra376,a7]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,op3,r54,r55]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,a7]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra533,a7]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,op3,gate.short41b,r55,a7]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r55,a7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra534,r55,a7,a9]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,odd,base.short39,op1,r55,d0]
theorem _i {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r0:528525*db+528525*(2*dt+du)<=94395*(x 10/2)+434130*x_C x-434130*xKB x+94395*(x_B x-x 14)-434130*x_B x+434130*(x 4+x 5)+434130*x 6-27784320*(1)+339735*(1)+48986*cash)
 (r1:14*db+13*(2*dt+du)<=3*(x 10/2)+10*x_C x+2*(x_B x-x 14)-10*x_B x+14*(x 4+x 5)-640*(1)+cash)
 (r2:xKB x=1024)
 (r3:169*db+106*(2*dt+du)<=53*(x 10/2)+53*x_C x-106*xKB x-10*(x_B x-x 14)-53*x_B x+ 63*(x 4+x 5)-212*x 6-3392+142*1)
 (r4:166*db+104*(2*dt+du)<=52*(x 10/2)+52*x_C x-104*xKB x-10*(x_B x-x 14)-52*x_B x+ 92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r5:46*db+33*(2*dt+du)<=13*(x 10/2)+20*x_C x-33*xKB x-20*x_B x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.extra376,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r2,r3]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra376,mv.dn,mv.tn,mv.un,r2,r3]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra534,mv.dn,mv.tn,mv.un,r2,r3]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r2,r3,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r0,r2,r3,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,cover,r0,r2,r3,jn,lm,target,d0]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra534,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r2,r3,jn]
theorem qKW {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r6:41*db+26*(2*dt+du)<=13*(x 10/2)+13*x_C x+15*xKB x-2*(x_B x-x 14)-13*x_B x+28*(x 4+x 5)-50*x 6-52*(1))
 (r7:45*db+28*(2*dt+du)<=14*(x 10/2)+14*x_C x-15*xKB x-3*(x_B x-x 14)-13*x_B x+17*(x 4+x 5)-56*x 6-56*(1))
 (r8:64<=xKB x)
 (r9:76*db+47*(2*dt+du)<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((xKB x)))
 (r10:99*db+62*(2*dt+du)<=31*(x 10/2)+31*x_C x-14*xKB x-6*(x_B x-x 14)-31*x_B x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r11:76*db+47*(2*dt+du)<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+x_B x/16)
 (r12:16*db+10*(2*dt+du)<=5*(x 10/2)+5*x_C x+2*xKB x-(x_B x-x 14)-5*x_B x+12*(x 4+x 5)-20*x 6-20*(1))
 (r13:43600542555024*db+27250339096890*(2*dt+du)<=0xc645b64149d*(x 10/2)+0xc645b64149d*x_C x-0xd29c4610f58*xKB x-2725033909689*(x_B x-x 14)-0xbd365b61be9*x_B x+35137115693750*(x 4+x 5)-54500678193780*x 6-54500678193780*(1))
 (r14:375869*db+303947*(2*dt+du)<=93966*(x 10/2)+209981*x_C x-107117*xKB x+22044*(x_B x-x 14)-209970*x_B x+1000003*(x 4+x 5)-428833*x 6-839880*(1)+44541*cash+464046*(2*dt+du))
 (a7:16*db+10*(2*dt+du)<=5*(x 10/2)+5*x_C x-6*xKB x-(x_B x-x 14)-5*x_B x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r16:96*db+60*(2*dt+du)<=30*(x 10/2)+30*x_C x-13*xKB x-6*(x_B x-x 14)-30*x_B x+62*(x 4+x 5)-73*x 6+30*(-4)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r6 r7 r8 r9 r10 r11 r12 r13 r14 a7 r16
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p9,p14,p15,p17,gate.extra359,fit.den,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.lk,r6,r7]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,odd,gate.extra376,mv.dn,mv.tn,mv.un,r7]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r7,r12,r16]
  ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,fit.den,mv.dn,mv.tn,mv.un,mv.bn,r7,r16,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,fit.high,fit.volume,mv.dn,mv.tn,mv.un,mv.bn,r16,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra359,mv.sn,mv.ht,mv.ha,bound,cover,r14,a7,r16,jn,ln,gm,target,d0]
  ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,p17,gate.extra359,fit.area,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,r16,jn]
theorem qKX {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r6:41*db+26*(2*dt+du)<=13*(x 10/2)+13*x_C x+15*xKB x-2*(x_B x-x 14)-13*x_B x+28*(x 4+x 5)-50*x 6-52*(1))
 (r7:45*db+28*(2*dt+du)<=14*(x 10/2)+14*x_C x-15*xKB x-3*(x_B x-x 14)-13*x_B x+17*(x 4+x 5)-56*x 6-56*(1))
 (r8:64<=xKB x)
 (r9:76*db+47*(2*dt+du)<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((xKB x)))
 (r10:99*db+62*(2*dt+du)<=31*(x 10/2)+31*x_C x-14*xKB x-6*(x_B x-x 14)-31*x_B x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r11:76*db+47*(2*dt+du)<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+x_B x/16)
 (a8:67*db+42*(2*dt+du)<=21*(x 10/2)+21*x_C x+17*xKB x-4*(x_B x-x 14)-21*x_B x+42*(x 4+x 5)-84*x 6-168*(1))
 (r18:43600542555024*db+27250339096890*(2*dt+du)<=0xc645b64149d*(x 10/2)+0xc645b64149d*x_C x-0xd29c4610f58*xKB x-2725033909689*(x_B x-x 14)-0xbd365b61be9*x_B x+35137115693750*(x 4+x 5)-54500678193780*x 6-0x6322db20a4e8*(1))
 (a7:196058*db+196051*(2*dt+du)<=35516*(x 10/2)+160535*x_C x+2701*xKB x+35509*(x_B x-x 14)-160509*x_B x+1000003*(x 4+x 5)-176027*x 6-1284072*(1)+33337*cash)
 (r20:441*db+285*(2*dt+du)<=135*(x 10/2)+150*x_C x-75*xKB x-21*(x_B x-x 14)-150*x_B x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r6 r7 r8 r9 r10 r11 a8 r18 a7 r20
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p9,p14,p15,p17,gate.extra359,fit.den,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.roof.lk,r6,r7]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,odd,gate.extra376,mv.dn,mv.tn,mv.un,r7]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,cover,a8,r20,d0]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r8,r9,a7,d0]
  ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,fit.den,mv.dn,mv.tn,mv.un,cover,r8,r20,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n3,p8,p9,p11,p14,p15,p17,mv.dn,mv.sn,mv.ha,mv.hb,bound,cover,r8,a7,r20,jn,ln,gm,target,d0,d1]
  ·linarith only[n0,n3,p8,p9,p11,p14,p15,p17,odd,base.short39,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,mv.floor71,r9,lm,gn,target]
theorem qKY {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r21:2584*db+2584*(2*dt+du)<=459*(x 10/2)+2125*x_C x-408*xKB x+459*(x_B x-x 14)-2125*x_B x+2992*(x 4+x 5)-2992*x 6-34000*(1)+2992*((xKB x+44)/2)+464*cash)
 (a7:16*db+16*(2*dt+du)<=3*(x 10/2)+13*x_C x+3*(x_B x-x 14)-13*x_B x+58*(x 4+x 5)-208*(1)+2*cash)
 (r23:256<=xKB x)
 (r24:83*db+52*(2*dt+du)<=26*(x 10/2)+26*x_C x-52*xKB x-5*(x_B x-x 14)-26*x_B x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((xKB x)+44)/2))
 (r25:182*db+114*(2*dt+du)<=57*(x 10/2)+57*x_C x-114*xKB x-11*(x_B x-x 14)-57*x_B x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((xKB x+44)/2))
 (r26:62*db+40*(2*dt+du)<=19*(x 10/2)+21*x_C x-40*xKB x-3*(x_B x-x 14)-21*x_B x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((xKB x+44)/2)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r21 a7 r23 r24 r25 r26
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p9,p14,p15,p17,base.short39,mv.dn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.lk,r23,r24]
 ·linarith only[base.hz,n1,n3,p14,p15,p17,gate.extra376,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r23,r24]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[base.hz,n0,n1,p14,p15,p17,gate.extra376,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r23,r24]
  ·linarith only[n0,n1,n3,p14,p15,p17,odd,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r21,r24,d0]
  ·linarith only[n0,n1,p14,p15,p17,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r21,r23,r25,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,p14,p15,p17,mv.dn,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,bound,cover,r21,r23,r24,r25,jn,ln,gm,target,d0]
  ·linarith only[n0,n3,p14,p15,p17,odd,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk,r24,jn]
theorem qKZ {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r27:13748710*db+8654670*(2*dt+du)<=4327335*(x 10/2)+4327335*x_C x-8654670*xKB x-766705*(x_B x-x 14)-4327335*x_B x+11231424*(x 4+x 5)-17309340*x 6-138474720*(1)+12215300*(xKB x/3))
 (r28:27600046*db+17373942*(2*dt+du)<=8686971*(x 10/2)+8686971*x_C x-17373942*xKB x-1539133*(x_B x-x 14)-8686971*x_B x+22002864*(x 4+x 5)-34747884*x 6-277983072*(1)+24521780*(xKB x/3))
 (r29:512<=xKB x)
 (a8:67*db+42*(2*dt+du)<=21*(x 10/2)+21*x_C x-42*xKB x-4*(x_B x-x 14)-21*x_B x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((xKB x)/3))
 (r31:265*db+166*(2*dt+du)<=83*(x 10/2)+83*x_C x-166*xKB x-16*(x_B x-x 14)-83*x_B x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(xKB x/3))
 (a7:39*db+39*(2*dt+du)<=7*(x 10/2)+32*x_C x-29*xKB x+7*(x_B x-x 14)-32*x_B x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(xKB x/3)+5*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r27 r28 r29 a8 r31 a7
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n3,p8,p10,p11,p14,p15,p17,op3,gate.extra533,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r27,r29]
 ·linarith only[base.hz,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra533,fit.den,mv.dn,mv.tn,mv.un,r27,r29]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.extra533,mv.dn,mv.tn,mv.un,r27,r29,a8]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r29,a8,a7,d0]
  ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,fit.den,mv.dn,mv.tn,mv.un,cover,r29,r31,a7,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.tn,mv.sn,mv.ha,bound,cover,r29,r31,a7,jn,ln,gm,target,d0]
  ·linarith only[n0,n3,p8,p9,p11,p14,p15,p17,base.short39,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,cover,r29,a8,a7,jn]
theorem qLa {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r33:528525*db+528525*(2*dt+du)<=94395*(x 10/2)+434130*x_C x-434130*xKB x+94395*(x_B x-x 14)-434130*x_B x+434130*(x 4+x 5)-434130*x 6-27784320*(1)+339735*(xKB x/4)+48986*cash)
 (a9:16*db+16*(2*dt+du)<=3*(x 10/2)+13*x_C x+3*(x_B x-x 14)-13*x_B x+13*(x 4+x 5)-14*x 6-832*(1)+5*(xKB x/4)+4*cash)
 (r35:2048<=xKB x)
 (a7:51*db+32*(2*dt+du)<=16*(x 10/2)+16*x_C x-32*xKB x-3*(x_B x-x 14)-16*x_B x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((xKB x)/4))
 (a8:1470*db+922*(2*dt+du)<=461*(x 10/2)+461*x_C x-922*xKB x-87*(x_B x-x 14)-461*x_B x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(xKB x/4))
 (ab:78*db+53*(2*dt+du)<=23*(x 10/2)+30*x_C x-53*xKB x-2*(x_B x-x 14)-30*x_B x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(xKB x/4)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r33 a9 r35 a7 a8 ab
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.extra376,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r35,a7]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra376,mv.dn,mv.tn,mv.un,r35,a7]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r33,r35,a7,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r33,r35,a7,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,fit.high,mv.dn,mv.tn,mv.un,cover,r33,r35,a8,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[base.hz,n0,n1,n3,p8,p9,p11,p14,p15,p17,gate.extra359,mv.dn,mv.un,mv.sn,mv.ha,mv.hb,cover,r33,r35,a8,lm,gn,target,d0]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,mv.bn,r35,a7,jn]
theorem qLb {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (a7:2048<=xKB x)
 (r40:51*db+32*(2*dt+du)<=16*(x 10/2)+16*x_C x-32*xKB x-3*(x_B x-x 14)-16*x_B x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r41:41*db+26*(2*dt+du)<=13*(x 10/2)+13*x_C x-26*xKB x-2*(x_B x-x 14)-13*x_B x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (a8:22322*db+14000*(2*dt+du)<=7000*(x 10/2)+7000*x_C x-14000*xKB x-1322*(x_B x-x 14)-7000*x_B x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r43:46*db+33*(2*dt+du)<=13*(x 10/2)+20*x_C x-33*xKB x-20*x_B x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at a7 r40 r41 a8 r43
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.extra534,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,a7,r40]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra534,mv.dn,mv.tn,mv.un,a7,r40]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,a7,r40,a8]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,a7,r40,a8,r43,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,a7,r40,a8,r43,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.sn,mv.ha,bound,cover,a7,r40,a8,r43,jn,ln,gm,target,d0,d3]
  ·linarith only[n0,p8,p9,p11,p14,p15,p17,gate.short41b,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,a7,r41,jn]
theorem qLc {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r44:101*db+64*(2*dt+du)<=32*(x 10/2)+32*x_C x-64*xKB x-5*(x_B x-x 14)-32*x_B x+37*(x 4+x 5)-128*x 6-512*(1))
 (a9:342693*db+217152*(2*dt+du)<=108576*(x 10/2)+108576*x_C x-217152*xKB x-16965*(x_B x-x 14)-108576*x_B x+280000*(x 4+x 5)-434304*x 6-1737216*(1))
 (a8:22*db+14*(2*dt+du)<=7*(x 10/2)+7*x_C x-7*xKB x-(x_B x-x 14)-7*x_B x+8*(x 4+x 5)-28*x 6-112*(1))
 (r47:22*db+14*(2*dt+du)<=7*(x 10/2)+7*x_C x-6*xKB x-(x_B x-x 14)-7*x_B x+8*(x 4+x 5)-28*x 6-112*(1))
 (r48:4096<=xKB x)
 (a7:35*db+22*(2*dt+du)<=11*(x 10/2)+11*x_C x-19*xKB x-2*(x_B x-x 14)-11*x_B x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r50:35*db+22*(2*dt+du)<=11*(x 10/2)+11*x_C x-22*xKB x-2*(x_B x-x 14)-11*x_B x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r51:484*db+304*(2*dt+du)<=152*(x 10/2)+152*x_C x-304*xKB x-28*(x_B x-x 14)-152*x_B x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r52:46*db+33*(2*dt+du)<=13*(x 10/2)+20*x_C x-33*xKB x-20*x_B x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r44 a9 a8 r47 r48 a7 r50 r51 r52
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,p8,p10,p11,p14,p15,p17,gate.extra359,fit.high,fit.den,mv.dn,mv.un,mv.sn,mv.ha,r48,r51]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,mv.dn,mv.tn,mv.un,r48,r51]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra533,mv.dn,mv.tn,mv.un,r44,r48]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r48,a7,r52,d0]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,fit.low,fit.high,mv.dn,mv.tn,mv.un,cover,r48,r51,r52,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.sn,mv.ha,bound,cover,r48,a7,r50,r51,r52,jn,ln,gm,target,d0]
  ·linarith only[base.hz,n0,n3,p8,p11,p14,p15,p17,gate.extra376,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,cover,r48,a7,r52,lm,gn,target]
theorem qLd {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (a8:1504344*db+1067109*(2*dt+du)<=424246*(x 10/2)+642863*x_C x-318178*xKB x-12989*(x_B x-x 14)-642854*x_B x+1000003*(x 4+x 5)-999997*x 6-1285708*(1)+72875*cash+437233*(2*dt+du))
 (r54:32<=xKB x)
 (r55:0<=7*(x 10/2)+8*x_C x-4*xKB x-2*(x_B x-x 14)-7*x_B x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (a7:64*db+40*(2*dt+du)<=20*(x 10/2)+20*x_C x+(-9)*xKB x+(-4)*(x_B x-x 14)+(-20)*x_B x+41*(x 4+x 5)+(-63)*x 6-40):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at a8 r54 r55 a7
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[J4w,J4o,uhL] at op1 op2 op3
 unfold Jaq x_B at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,a7]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,a7]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,a7]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,mv.dn,mv.tn,mv.un,cover,a8,a7,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,a8,r55,a7,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[base.hz,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.extra359,mv.dn,mv.un,mv.sn,mv.ha,cover,a8,a7,jn,lm,target,d0]
  ·linarith only[base.hz,n0,n3,p8,p10,p11,p14,p15,p17,odd,gate.extra376,fit.range,mv.un,mv.sn,mv.ht,mv.ha,cover,a8,r55,a7,lm,gn,target]
theorem uBSD {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:uwU x z 0 0 0 cash):FitsBare69 x z:=by
 rcases pay with ⟨r0,⟨r1,⟨⟨r2,r3,r4⟩,r5⟩⟩⟩|⟨r6,r7,⟨⟨r8,r9,r10,r11⟩,⟨r12,r13,r14,⟨r15,r16⟩⟩|⟨r17,r18,r19,r20⟩⟩⟩|⟨r21,⟨r22,⟨⟨r23,r24,r25⟩,r26⟩⟩⟩|⟨r27,r28,⟨⟨r29,r30,r31⟩,r32⟩⟩|⟨r33,⟨r34,⟨⟨r35,r36,r37⟩,r38⟩⟩⟩|⟨⟨r39,r40,r41,r42⟩,r43⟩|⟨r44,r45,⟨r46,r47,⟨⟨r48,r49,r50,r51⟩,r52⟩⟩⟩|⟨r53,⟨r54,r55,r56⟩⟩
 ·exact dD base gate (cash:=cash) r0 r1 r2 r3 r4 r5
 ·exact dF base gate (cash:=cash) r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
 ·exact hP base gate (cash:=cash) r6 r7 r8 r9 r10 r11 r17 r18 r19 r20
 ·exact hQ base gate (cash:=cash) r21 r22 r23 r24 r25 r26
 ·exact hT base gate (cash:=cash) r27 r28 r29 r30 r31 r32
 ·exact hU base gate (cash:=cash) r33 r34 r35 r36 r37 r38
 ·exact hW base gate (cash:=cash) r39 r40 r41 r42 r43
 ·exact hZ base gate (cash:=cash) r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uQ base gate (cash:=cash) r53 r54 r55 r56
theorem uBSH {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (pay:uwU x z db (2*dt+du) dt cash) (cover:cash<=back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with ⟨r0,⟨r1,⟨⟨r2,r3,r4⟩,r5⟩⟩⟩|⟨r6,r7,⟨⟨r8,r9,r10,r11⟩,⟨r12,r13,r14,⟨r15,r16⟩⟩|⟨r17,r18,r19,r20⟩⟩⟩|⟨r21,⟨r22,⟨⟨r23,r24,r25⟩,r26⟩⟩⟩|⟨r27,r28,⟨⟨r29,r30,r31⟩,r32⟩⟩|⟨r33,⟨r34,⟨⟨r35,r36,r37⟩,r38⟩⟩⟩|⟨⟨r39,r40,r41,r42⟩,r43⟩|⟨r44,r45,⟨r46,r47,⟨⟨r48,r49,r50,r51⟩,r52⟩⟩⟩|⟨r53,⟨r54,r55,r56⟩⟩
 ·exact _i gate fit mv bound cover r0 r1 r2 r3 r4 r5
 ·exact qKW gate fit mv bound cover r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16
 ·exact qKX gate fit mv bound cover r6 r7 r8 r9 r10 r11 r17 r18 r19 r20
 ·exact qKY gate fit mv bound cover r21 r22 r23 r24 r25 r26
 ·exact qKZ gate fit mv bound cover r27 r28 r29 r30 r31 r32
 ·exact qLa gate fit mv bound cover r33 r34 r35 r36 r37 r38
 ·exact qLb gate fit mv bound cover r39 r40 r41 r42 r43
 ·exact qLc gate fit mv bound cover r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact qLd gate fit mv bound cover r53 r54 r55 r56
end ProximityPrize.SubmissionBinaryLower.T60
