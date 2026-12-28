import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Price72
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 10500000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem kOd {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r0:107*0+87*0<=20*(x 10/2)+67*x_C x-87*xKB x-53*x_B x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8))
 (r1:32<=xKB x)
 (r2:6*0+5*0<=1*(x 10/2)+4*x_C x-3*xKB x-3*x_B x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8)):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r0 r1 r2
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
 exfalso;linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.extra533,r0,r2]
theorem kOl {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r3:6*0+5*0<=(x 10/2)+4*x_C x-3*x_B x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r4:6*0+5*0<=(x 10/2)+4*x_C x-xKB x-3*x_B x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r5:6*0+5*0<=(x 10/2)+4*x_C x-xKB x-3*x_B x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r6:64<=xKB x)
 (r7:xKB x<=18560)
 (r8:17*0+15*0<=2*(x 10/2)+13*x_C x-9*xKB x-9*x_B x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+xKB x)/3)+5*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (r9:67*0+59*0<=8*(x 10/2)+51*x_C x-54*xKB x-36*x_B x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(xKB x))/3)+18*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8))
 (r10:4518*0+4000*0<=518*(x 10/2)+3482*x_C x-4000*xKB x-2329*x_B x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+xKB x/4)+259*((6*(x 18-x 19)+xKB x)/8))
 (r11:245*0+215*0<=30*(x 10/2)+185*x_C x-194*xKB x-132*x_B x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(xKB x))/3)+66*((x 18-x 19)/2+xKB x/4)+15*((6*(x 18-x 19)+xKB x)/8))
 (r12:154*0+136*0<=18*(x 10/2)+118*x_C x-135*xKB x-79*x_B x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+xKB x/4)+9*((6*(x 18-x 19)+xKB x)/8)):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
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
 have a7:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p15,odd,gate.extra376,r4,r7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,op1,r4,r7]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.extra376,r4,r7]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p15,gate.extra376,r4,r7,r12]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,op1,r4,r7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op1,r4,r10]
 ·linarith only[n0,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7,r10]
 ·linarith only[n0,n1,n3,p9,p10,p15,p17,odd,gate.short41b,gate.extra376,r4,r10]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,r7,r11]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r4,r7,r12,a7]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,gate.extra359,r4,r7,r11,d0]
theorem kOm {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r13:884020327*0+884020327*0<=884020327*x_C x-884020322*xKB x-520940547*x_B x+826471080*(x 4+x 5)-1000000000*x 6-2778349592*(1)+260470275*((x 18-x 19)/2+xKB x/4)+70337965*((6*(x 18-x 19)+xKB x)/8)+17584492*cash)
 (r14:6*0+5*0<=(x 10/2)+4*x_C x-xKB x-3*x_B x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (a7:6*0+5*0<=(x 10/2)+4*x_C x-4*xKB x-3*x_B x+4*(x 4+x 5)-8*x 6-16*(1)+3*xKB x+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r16:30*0+30*0<=30*x_C x-18*xKB x-18*x_B x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+cash)
 (a9:18624<=xKB x)
 (r18:35*0+31*0<=4*(x 10/2)+27*x_C x-31*xKB x-18*x_B x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8))
 (a8:4518*0+4000*0<=518*(x 10/2)+3482*x_C x-4000*xKB x-2329*x_B x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+xKB x/4)+259*((6*(x 18-x 19)+xKB x)/8))
 (r20:154*0+136*0<=18*(x 10/2)+118*x_C x-135*xKB x-79*x_B x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+xKB x/4)+9*((6*(x 18-x 19)+xKB x)/8)):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r13 r14 a7 r16 a9 r18 a8 r20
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.wr72,r14,a8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.extra533,a7,r18]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,op1,a7,r18]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.extra533,a7,r18]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,op3,a7,a9,a8,r20]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra359,a9,r18,a8,r20]
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.extra359,a9,r18,a8]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p15,odd,gate.extra376,a7,r18]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,a9,r18]
 ·linarith only[n0,n1,p9,p10,p15,p17,odd,gate.extra533,r14,a7,a8]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,a7,r18,r20,ab]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,p9,p10,p14,p15,p17,gate.wr72,gate.extra359,r14,a9,a8,r20,d0]
theorem kOn {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r21:128<=xKB x)
 (a7:xKB x<=2560)
 (r23:17*0+15*0<=2*(x 10/2)+13*x_C x+3*xKB x-9*x_B x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (r24:6697*0+5899*0<=798*(x 10/2)+5101*x_C x-5899*xKB x-3591*x_B x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((xKB x))+1796*((x 18-x 19)/2+xKB x/4)+399*((6*(x 18-x 19)+xKB x)/8))
 (r25:8559*0+7520*0<=1039*(x 10/2)+6481*x_C x-7519*xKB x-4577*x_B x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((xKB x))+2288*((x 18-x 19)/2+xKB x/4)+520*((6*(x 18-x 19)+xKB x)/8)):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r21 a7 r23 r24 r25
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
 have a8:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.extra534,a7,r25]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra534,a7,r25]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,a7,r25]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,a7,r25]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,gate.extra359,a7,r25]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r25]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r24,r25]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r25]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,a7,r23]
 ·linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,a7,r24]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,a7,r25,a8]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra533,gate.extra359,a7,r25,d0]
theorem kOo {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r26:21488899000800*0+21488899000800*0<=21488899000800*x_C x-21488899000800*xKB x-0xc0a5fd07f3a*x_B x+19359915601600*(x 4+x 5)-26142401208000*x 6-0x806ea8aff7c0*(1)+42977798001600*(11*xKB x/20)+6619348352925*((x 18-x 19)/2+xKB x/4)+1613860169856*((6*(x 18-x 19)+xKB x)/8)+403465042464*cash)
 (r27:6*0+5*0<=(x 10/2)+4*x_C x-3*x_B x+(x 4+x 5)-9*x 6-32*(1)+2*(11*xKB x/20)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r28:39*0+39*0<=39*x_C x-38*xKB x-24*x_B x-44*x 6-256*(1)+75*(11*xKB x/20)+12*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+4*cash)
 (r29:2560<=xKB x)
 (a7:xKB x<=9344)
 (r31:17*0+15*0<=2*(x 10/2)+13*x_C x-15*xKB x-9*x_B x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*xKB x/20)+5*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8))
 (a9:41*0+36*0<=5*(x 10/2)+31*x_C x-36*xKB x-21*x_B x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(xKB x)/20)+11*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8))
 (r33:6697*0+5899*0<=798*(x 10/2)+5101*x_C x-5899*xKB x-3591*x_B x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(xKB x)/20)+1796*((x 18-x 19)/2+xKB x/4)+399*((6*(x 18-x 19)+xKB x)/8))
 (a8:8559*0+7520*0<=1039*(x 10/2)+6481*x_C x-7519*xKB x-4577*x_B x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(xKB x)/20)+2288*((x 18-x 19)/2+xKB x/4)+520*((6*(x 18-x 19)+xKB x)/8)):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r26 r27 r28 r29 a7 r31 a9 r33 a8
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.extra533,a7,a8]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.extra359,r27,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.extra359,r27,a7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,base.short39,r27,a7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,r27,a7,a8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r33]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r33]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.extra533,r27,a7]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.extra359,a7,a8]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,a7,a8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,p17,odd,gate.extra533,r27,a7,ab]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n1,n3,p9,p10,p14,p15,p17,op1,gate.extra534,a7,a8,d0]
theorem kOp {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r35:21488899000800*0+21488899000800*0<=21488899000800*x_C x-21488899000800*xKB x-0xc0a5fd07f3a*x_B x+19359915601600*(x 4+x 5)-26142401208000*x 6-0x806ea8aff7c0*(1)+42977798001600*(13*xKB x/25)+6619348352925*((x 18-x 19)/2+xKB x/4)+1613860169856*((6*(x 18-x 19)+xKB x)/8)+403465042464*cash)
 (ai:39*0+39*0<=39*x_C x-36*xKB x-24*x_B x-47*x 6-256*(1)+73*(13*xKB x/25)+12*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+cash)
 (a7:22*0+19*0<=3*(x 10/2)+16*x_C x-19*xKB x-11*x_B x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8))
 (aj:45*0+45*0<=45*x_C x-45*xKB x-27*x_B x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+1*cash)
 (a8:9472<=xKB x)
 (r40:xKB x<=11904)
 (r41:17*0+15*0<=2*(x 10/2)+13*x_C x-15*xKB x-9*x_B x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*xKB x/25)+5*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (a9:41*0+36*0<=5*(x 10/2)+31*x_C x-36*xKB x-21*x_B x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(xKB x)/25)+11*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8))
 (r43:6697*0+5899*0<=798*(x 10/2)+5101*x_C x-5899*xKB x-3591*x_B x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(xKB x)/25)+1796*((x 18-x 19)/2+xKB x/4)+399*((6*(x 18-x 19)+xKB x)/8))
 (r44:8559*0+7520*0<=1039*(x 10/2)+6481*x_C x-7519*xKB x-4577*x_B x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(xKB x)/25)+2288*((x 18-x 19)/2+xKB x/4)+520*((6*(x 18-x 19)+xKB x)/8)):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r35 ai a7 aj a8 r40 r41 a9 r43 r44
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
 have ab:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.extra534,r40,r44]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,a7,r44]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op1,a7,r44]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,a7,a8,a9]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r44]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra400,a7,r44]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r40,r44]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,a7,a8,a9]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,op3,gate.extra534,r40,r44]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,r40,r44]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra376,a7,a8,ab]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,gate.extra534,gate.extra376,r40,r44,d0]
theorem kOq {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (ai:503193341*0+501064451*0<=2128890*(x 10/2)+498935561*x_C x-501064445*xKB x-308577441*x_B x+455024357*(x 4+x 5)-1000000000*x 6-3291492720*(1)+1000000001*((4550+xKB x)/3)+154288721*((x 18-x 19)/2+xKB x/4)+37513657*((6*(x 18-x 19)+xKB x)/8)+9112304*cash)
 (a8:50*0+50*0<=50*x_C x-50*xKB x-30*x_B x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*xKB x)/255)+15*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+cash)
 (r47:22*0+19*0<=3*(x 10/2)+16*x_C x-19*xKB x-11*x_B x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8))
 (r48:45*0+45*0<=45*x_C x-45*xKB x-27*x_B x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+1*cash)
 (a7:12032<=xKB x)
 (r50:xKB x<=14208)
 (r51:17*0+15*0<=2*(x 10/2)+13*x_C x-15*xKB x-9*x_B x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*xKB x)/255)+5*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (r52:41*0+36*0<=5*(x 10/2)+31*x_C x-36*xKB x-21*x_B x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(xKB x))/255)+11*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8))
 (a9:6697*0+5899*0<=798*(x 10/2)+5101*x_C x-5899*xKB x-3591*x_B x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(xKB x))/255)+1796*((x 18-x 19)/2+xKB x/4)+399*((6*(x 18-x 19)+xKB x)/8))
 (r54:17598*0+15576*0<=2022*(x 10/2)+13554*x_C x-15576*xKB x-9097*x_B x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+xKB x/4)+1011*((6*(x 18-x 19)+xKB x)/8))
 (r55:8559*0+7520*0<=1039*(x 10/2)+6481*x_C x-7519*xKB x-4577*x_B x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(xKB x))/255)+2288*((x 18-x 19)/2+xKB x/4)+520*((6*(x 18-x 19)+xKB x)/8))
 (ab:25*0+25*0<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*xKB x)/255)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at ai a8 r47 r48 a7 r50 r51 r52 a9 r54 r55 ab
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
 have aj:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.extra376,r47,r55]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r47,r55]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra376,r47,r55]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra533,r47,a7,r52]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op1,r47,r55]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,odd,gate.extra359,r52]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r50,r55]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r47,a7,r52]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,r50,r55]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra376,r51,r54]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,base.short39,gate.extra533,r47,a7,aj]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n1,n3,p9,p10,p14,p15,p17,op1,gate.extra534,r50,r51,d1]
theorem kOr {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r57:802782734*0+801061755*0<=1720979*(x 10/2)+799340776*x_C x-801061750*xKB x-485377956*x_B x+727768803*(x 4+x 5)-974380117*x 6-5177364880*(1)+1000000001*((4550+xKB x)/3)+242688979*((x 18-x 19)/2+xKB x/4)+59086295*((6*(x 18-x 19)+xKB x)/8)+14556452*cash)
 (a9:107*0+107*0<=107*x_C x-107*xKB x-63*x_B x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+xKB x/4)+8*((6*(x 18-x 19)+xKB x)/8)+2*cash)
 (r59:22*0+19*0<=3*(x 10/2)+16*x_C x-19*xKB x-11*x_B x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8))
 (a7:14336<=xKB x)
 (r61:41*0+36*0<=5*(x 10/2)+31*x_C x-36*xKB x-21*x_B x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((xKB x))+11*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8))
 (a8:17598*0+15576*0<=2022*(x 10/2)+13554*x_C x-15576*xKB x-9097*x_B x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+xKB x/4)+1011*((6*(x 18-x 19)+xKB x)/8))
 (r63:56*0+56*0<=56*x_C x-56*xKB x-33*x_B x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+2*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r57 a9 r59 a7 r61 a8 r63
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,a7,r61]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r61]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r61]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,a7,r61]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,gate.extra359,a7,r61]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r61]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,a7,r61,a8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,a7,r61]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra533,gate.extra359,a7,r61]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,a7,r61]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r59,r61,ab]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,a7,r61,d1]
theorem kOs {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (a8:824312873*0+824312873*0<=824312873*x_C x-824312868*xKB x-496795702*x_B x+977181815*(x 4+x 5)-1000000000*x 6-10598308352*(1)+1000000001*((400+2*xKB x)/5)+248397852*((x 18-x 19)/2+xKB x/4)+57756450*((6*(x 18-x 19)+xKB x)/8)+14439113*cash)
 (r65:56*0+55*0<=(x 10/2)+54*x_C x-51*xKB x-33*x_B x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*xKB x)/5)+17*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+cash)
 (r66:55*0+55*0<=55*x_C x-55*xKB x-33*x_B x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+1*cash)
 (ab:519*0+519*0<=519*x_C x-518*xKB x-308*x_B x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+xKB x/4)+36*((6*(x 18-x 19)+xKB x)/8)+9*cash)
 (r68:256<=xKB x)
 (r69:xKB x<=8192)
 (r70:166*0+146*0<=20*(x 10/2)+126*x_C x-137*xKB x-87*x_B x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*xKB x)/5)+44*((x 18-x 19)/2+xKB x/4)+24*((6*(x 18-x 19)+xKB x)/8))
 (r71:7490*0+6612*0<=878*(x 10/2)+5734*x_C x-6612*xKB x-3949*x_B x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(xKB x))/5)+1975*((x 18-x 19)/2+xKB x/4)+439*((6*(x 18-x 19)+xKB x)/8))
 (a7:169913*0+150001*0<=19912*(x 10/2)+130089*x_C x-150000*xKB x-89602*x_B x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(xKB x))/5)+44801*((x 18-x 19)/2+xKB x/4)+9956*((6*(x 18-x 19)+xKB x)/8))
 (ai:86*0+76*0<=10*(x 10/2)+66*x_C x-75*xKB x-44*x_B x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (r74:6495*0+5743*0<=752*(x 10/2)+4991*x_C x-5743*xKB x-3384*x_B x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+xKB x/4)+376*((6*(x 18-x 19)+xKB x)/8))
 (r75:25*0+25*0<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*xKB x)/5)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at a8 r65 r66 ab r68 r69 r70 r71 a7 ai r74 r75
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.extra534,r69,a7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra534,r69,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op1,r69,a7]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.extra533,r69,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op1,r69,a7]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,base.short39,gate.extra400,r68,r70]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op1,r69,a7]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.extra376,r69,a7]
 ·linarith only[base.hz,n0,n1,p9,p10,p15,p17,odd,op1,gate.extra534,r69,r70]
 ·linarith only[n0,n1,n3,p9,p10,p15,p17,odd,gate.extra534,r69,r70]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r69,a7,a9]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,s,gate.extra359,r69,r71,d1]
theorem kOt {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r76:824615359*0+824615359*0<=824615359*x_C x-824615356*xKB x-490281576*x_B x+1000000001*(x 4+x 5)-1000000000*x 6-10459340320*(1)+245140789*((x 18-x 19)/2+xKB x/4)+56999131*((6*(x 18-x 19)+xKB x)/8)+14249783*cash)
 (r77:519*0+519*0<=519*x_C x-518*xKB x-308*x_B x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+xKB x/4)+36*((6*(x 18-x 19)+xKB x)/8)+9*cash)
 (r78:8448<=xKB x)
 (a7:58*0+51*0<=7*(x 10/2)+44*x_C x-51*xKB x-30*x_B x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8))
 (r80:169913*0+150001*0<=19912*(x 10/2)+130089*x_C x-150000*xKB x-89602*x_B x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((xKB x))+44801*((x 18-x 19)/2+xKB x/4)+9956*((6*(x 18-x 19)+xKB x)/8))
 (a9:705*0+623*0<=82*(x 10/2)+541*x_C x-623*xKB x-367*x_B x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+xKB x/4)+41*((6*(x 18-x 19)+xKB x)/8))
 (r82:86*0+76*0<=10*(x 10/2)+66*x_C x-75*xKB x-44*x_B x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (r83:6495*0+5743*0<=752*(x 10/2)+4991*x_C x-5743*xKB x-3384*x_B x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+xKB x/4)+376*((6*(x 18-x 19)+xKB x)/8))
 (a8:125*0+125*0<=125*x_C x-125*xKB x-74*x_B x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+xKB x/4)+8*((6*(x 18-x 19)+xKB x)/8)+3*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r76 r77 r78 a7 r80 a9 r82 r83 a8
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
 have ab:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r78,r83]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,r80,r82]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,r80,r82]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r80,r82,r83]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,r78,r82,r83]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,r78,r83]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,r78,r83]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.wr72,r80,r82,r83]
 ·linarith only[n0,n1,p9,p10,p14,p15,p17,op1,gate.short41b,gate.extra533,r78,a7]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,r78,a7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,r78,r82,ab]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n1,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,r78,r82,r83,d1]
theorem kOu {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (a9:822104036*0+822104036*0<=822104036*x_C x-822104031*xKB x-495464483*x_B x+746642639*(x 4+x 5)-1000000000*x 6-21139817984*(1)+1000000001*(xKB x/3)+247732243*((x 18-x 19)/2+xKB x/4)+56297785*((6*(x 18-x 19)+xKB x)/8)+14074447*cash)
 (r86:51*0+50*0<=(x 10/2)+49*x_C x-43*xKB x-30*x_B x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(xKB x/3)+15*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+cash)
 (r87:6140*0+5424*0<=716*(x 10/2)+4708*x_C x-4708*xKB x-3222*x_B x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(xKB x/3)+1611*((x 18-x 19)/2+xKB x/4)+358*((6*(x 18-x 19)+xKB x)/8))
 (a8:8*0+7*0<=1*(x 10/2)+6*x_C x-7*xKB x-4*x_B x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (r89:1970*0+1970*0<=1970*x_C x-1970*xKB x-1179*x_B x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+xKB x/4)+134*((6*(x 18-x 19)+xKB x)/8)+34*cash)
 (r90:512<=xKB x)
 (a7:xKB x<=3584)
 (r92:154*0+136*0<=18*(x 10/2)+118*x_C x-136*xKB x-81*x_B x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((xKB x)/3)+68*((x 18-x 19)/2+xKB x/4)+9*((6*(x 18-x 19)+xKB x)/8))
 (r93:85*0+75*0<=10*(x 10/2)+65*x_C x-75*xKB x-44*x_B x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((xKB x)/3)+22*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (r94:44078*0+38916*0<=5162*(x 10/2)+33754*x_C x-38916*xKB x-23229*x_B x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((xKB x)/3)+11615*((x 18-x 19)/2+xKB x/4)+2581*((6*(x 18-x 19)+xKB x)/8))
 (r95:25*0+25*0<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(xKB x/3)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at a9 r86 r87 a8 r89 r90 a7 r92 r93 r94 r95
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r87,r93]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,base.short39,a7,r93]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.cross3,r87,a7,r93]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r87,a7,r93]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op1,r87,a7,r93]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra376,r87,r93]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra400,r87,a8]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.wr72,r87,a8,a7]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,odd,op1,gate.extra534,r92]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,base.short39,r87,r90,r94]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,a7,r93,ab]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,n3,p9,p10,p15,p17,odd,op1,r90,r92,d1]
theorem kOv {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (a8:70564*0+62376*0<=8188*(x 10/2)+54188*x_C x-62376*xKB x-36846*x_B x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+xKB x/4)+4094*((6*(x 18-x 19)+xKB x)/8))
 (r97:1970*0+1970*0<=1970*x_C x-1970*xKB x-1179*x_B x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+xKB x/4)+134*((6*(x 18-x 19)+xKB x)/8)+34*cash)
 (a7:4096<=xKB x)
 (r99:86*0+76*0<=10*(x 10/2)+66*x_C x-76*xKB x-45*x_B x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (a9:880943*0+778320*0<=102623*(x 10/2)+675697*x_C x-778316*xKB x-461795*x_B x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+xKB x/4)+51311*((6*(x 18-x 19)+xKB x)/8))
 (ab:62*0+62*0<=62*x_C x-62*xKB x-37*x_B x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+2*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at a8 r97 a7 r99 a9 ab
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
 have ai:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.extra376,a7,r99]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra533,a8,a7,r99]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,a7,r99]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,a8,a7,r99]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,a8,a7,r99]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra376,a7,r99]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.extra376,a7,r99,a9]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,a7,r99]
 ·linarith only[n0,p9,p10,p14,p15,p17,base.short39,gate.cross13,a8,a7,r99,a9]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,a7,r99]
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,gate.extra376,a8,a7,ai]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op1,a7,r99,d1]
theorem kOw {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (am:816881682*0+816881682*0<=816881682*x_C x-816881677*xKB x-491256094*x_B x+1000000001*(x 4+x 5)-990633171*x 6-41920520192*(1)+1000000001*((xKB x-1016)/8)+245628048*((x 18-x 19)/2+xKB x/4)+55194892*((6*(x 18-x 19)+xKB x)/8)+13798724*cash)
 (al:45*0+45*0<=45*x_C x-36*xKB x-27*x_B x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((xKB x-1016)/8)+14*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+cash)
 (ak:45*0+45*0<=45*x_C x-45*xKB x-27*x_B x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+1*cash)
 (a7:1024<=xKB x)
 (aj:xKB x<=3072)
 (ai:137*0+121*0<=16*(x 10/2)+105*x_C x-121*xKB x-72*x_B x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(xKB x/8)+36*((x 18-x 19)/2+xKB x/4)+8*((6*(x 18-x 19)+xKB x)/8))
 (a9:93579*0+82645*0<=10934*(x 10/2)+71711*x_C x-82645*xKB x-49074*x_B x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((xKB x)/8-127)+24537*((x 18-x 19)/2+xKB x/4)+5467*((6*(x 18-x 19)+xKB x)/8))
 (ab:88192*0+77882*0<=10310*(x 10/2)+67572*x_C x-77881*xKB x-46395*x_B x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((xKB x)/8-127)+23198*((x 18-x 19)/2+xKB x/4)+5155*((6*(x 18-x 19)+xKB x)/8))
 (a8:7925*0+7001*0<=924*(x 10/2)+6077*x_C x-7000*xKB x-4155*x_B x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+xKB x/4)+462*((6*(x 18-x 19)+xKB x)/8))
 (ao:25*0+25*0<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(xKB x/8-127)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at am al ak a7 aj ai a9 ab a8 ao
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
 have ap:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra534,a7,a9,a8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra534,a7,a8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,a7,a8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,a7,a8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,a7,a8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,a7,a9]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,op3,a7,ab,a8]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,a7,a8]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,op1,gate.short41b,a7,ai]
 ·linarith only[base.hz,n0,n3,p9,p10,p14,p15,p17,gate.extra376,a7,ai,ab]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,a7,a8,ap]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,s,gate.extra359,a7,a9,d1]
theorem kOx {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (ai:822095564*0+822095564*0<=822095564*x_C x-822095559*xKB x-492706825*x_B x+746477614*(x 4+x 5)-1000000000*x 6-42044315904*(1)+246353413*((x 18-x 19)/2+xKB x/4)+55357889*((6*(x 18-x 19)+xKB x)/8)+13839473*cash)
 (aj:50*0+50*0<=50*x_C x-30*xKB x-30*x_B x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+cash)
 (a7:4096<=xKB x)
 (a9:86*0+76*0<=10*(x 10/2)+66*x_C x-76*xKB x-45*x_B x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (ab:93579*0+82645*0<=10934*(x 10/2)+71711*x_C x-82645*xKB x-49074*x_B x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((xKB x))+24537*((x 18-x 19)/2+xKB x/4)+5467*((6*(x 18-x 19)+xKB x)/8))
 (a8:7925*0+7001*0<=924*(x 10/2)+6077*x_C x-7000*xKB x-4155*x_B x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+xKB x/4)+462*((6*(x 18-x 19)+xKB x)/8))
 (ak:62*0+62*0<=62*x_C x-62*xKB x-37*x_B x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+2*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at ai aj a7 a9 ab a8 ak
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
 have al:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,base.short39,a7,a8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,base.short39,a7,a8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,a7,a9]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,a7,a8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra376,a7,ab,a8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra376,a7,a8]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,base.short39,gate.extra400,a7,a9]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,a7,a8]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op1,a7,a8]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,a7,a8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra533,a7,a8,al]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.extra359,a7,a8,d0]
theorem kOy {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (a8:961984212*0+849601416*0<=112382796*(x 10/2)+737218620*x_C x-849601416*xKB x-505722582*x_B x+1075959872*(x 4+x 5)-1699202832*x 6-86309987328*(1)+1586820036*(1)+252861291*((x 18-x 19)/2+xKB x/4)+56191398*((6*(x 18-x 19)+xKB x)/8))
 (ai:823237217*0+823237217*0<=823237217*x_C x-823237212*xKB x-494228106*x_B x+847932684*(x 4+x 5)-1000000000*x 6-84348263680*(1)+1000000001*(1)+247114054*((x 18-x 19)/2+xKB x/4)+55219813*((6*(x 18-x 19)+xKB x)/8)+13804954*cash)
 (al:41706756*0+36834408*0<=4872348*(x 10/2)+31962060*x_C x-36834408*xKB x-21925566*x_B x+47495000*(x 4+x 5)-73668816*x 6-3741963264*(1)+68796468*(1)+10962783*((x 18-x 19)/2+xKB x/4)+2436174*((6*(x 18-x 19)+xKB x)/8))
 (aj:35*0+35*0<=35*x_C x-33*xKB x-21*x_B x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+cash)
 (a7:2048<=xKB x)
 (ak:xKB x<=2048)
 (a9:109*0+96*0<=13*(x 10/2)+83*x_C x-96*xKB x-57*x_B x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+xKB x/4)+7*((6*(x 18-x 19)+xKB x)/8))
 (ab:1213*0+1071*0<=142*(x 10/2)+929*x_C x-1071*xKB x-637*x_B x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+xKB x/4)+71*((6*(x 18-x 19)+xKB x)/8))
 (am:25*0+25*0<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at a8 ai al aj a7 ak a9 ab am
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
 have ao:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.extra534,a7,a9]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra533,gate.wr72,a8,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,a7,a9]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,a8,a7,a9]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,a8,a7,a9]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,a8,a7]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra376,a7,a9]
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.extra359,a8,a7,a9]
 ·linarith only[n0,n3,p9,p10,p14,p15,p17,base.short39,op2,op1,a8,a7]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,a7,a9]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.extra534,a8,a7,ao]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n3,p9,p10,p14,p15,p17,gate.short41b,gate.extra376,a8,a7,a9,d0]
theorem kOz {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (aj:822092776*0+822092776*0<=822092776*x_C x-822092771*xKB x-492696049*x_B x+746423316*(x 4+x 5)-1000000000*x 6-84086792704*(1)+246348026*((x 18-x 19)/2+xKB x/4)+55048638*((6*(x 18-x 19)+xKB x)/8)+13762160*cash)
 (ak:176*0+176*0<=176*x_C x-175*xKB x-105*x_B x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+xKB x/4)+12*((6*(x 18-x 19)+xKB x)/8)+3*cash)
 (a7:4096<=xKB x)
 (ab:86*0+76*0<=10*(x 10/2)+66*x_C x-76*xKB x-45*x_B x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (a8:280652*0+247934*0<=32718*(x 10/2)+215216*x_C x-247934*xKB x-147038*x_B x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+xKB x/4)+16359*((6*(x 18-x 19)+xKB x)/8))
 (ai:6502*0+5744*0<=758*(x 10/2)+4986*x_C x-5744*xKB x-3410*x_B x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+xKB x/4)+379*((6*(x 18-x 19)+xKB x)/8))
 (a9:47*0+41*0<=6*(x 10/2)+35*x_C x-40*xKB x-24*x_B x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at aj ak a7 ab a8 ai a9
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
 have al:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,base.short39,a7,a8]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra533,a7,a8,a9]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,a7,a8]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,a7,a8,a9]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra359,a7,a8,a9]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,a7,ab]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,base.short39,op1,a7,ab]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,a7,a8,a9]
 ·linarith only[n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.extra359,a7,a8,a9]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.extra534,a7,ai]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.extra533,a9,al]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n1,p9,p10,p14,p15,p17,gate.extra534,gate.extra359,a7,ai,a9,d0]
theorem kOA {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r0:107*db+87*(2*dt+du)<=20*(x 10/2)+67*x_C x-87*xKB x-53*x_B x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8))
 (r1:32<=xKB x)
 (r2:6*db+5*(2*dt+du)<=1*(x 10/2)+4*x_C x-3*xKB x-3*x_B x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r0 r1 r2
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
 exfalso;linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.extra376,fit.high,mv.dn,mv.tn,mv.un,r0,r2]
theorem kOB {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r3:6*db+5*(2*dt+du)<=(x 10/2)+4*x_C x-3*x_B x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r4:6*db+5*(2*dt+du)<=(x 10/2)+4*x_C x-xKB x-3*x_B x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r5:6*db+5*(2*dt+du)<=(x 10/2)+4*x_C x-xKB x-3*x_B x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r6:64<=xKB x)
 (r7:xKB x<=18560)
 (r8:17*db+15*(2*dt+du)<=2*(x 10/2)+13*x_C x-9*xKB x-9*x_B x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+xKB x)/3)+5*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (r9:67*db+59*(2*dt+du)<=8*(x 10/2)+51*x_C x-54*xKB x-36*x_B x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(xKB x))/3)+18*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8))
 (r10:4518*db+4000*(2*dt+du)<=518*(x 10/2)+3482*x_C x-4000*xKB x-2329*x_B x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+xKB x/4)+259*((6*(x 18-x 19)+xKB x)/8))
 (r11:245*db+215*(2*dt+du)<=30*(x 10/2)+185*x_C x-194*xKB x-132*x_B x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(xKB x))/3)+66*((x 18-x 19)/2+xKB x/4)+15*((6*(x 18-x 19)+xKB x)/8))
 (r12:154*db+136*(2*dt+du)<=18*(x 10/2)+118*x_C x-135*xKB x-79*x_B x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+xKB x/4)+9*((6*(x 18-x 19)+xKB x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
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
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.extra534,gate.extra359,mv.tn,mv.un,mv.sn,mv.ha,r11]
 ·linarith only[base.hz,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.extra376,fit.area,mv.dn,mv.tn,mv.un,r11]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r4,r10,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r7,r8,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.bn,r7,r11,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra359,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,r4,r11,r12,jn,lm,gn,target,d0,d5]
  ·linarith only[n0,n3,p8,p9,p10,p11,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.floor71,r4,r7,jn]
theorem kOC {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r13:884020327*db+884020327*(2*dt+du)<=884020327*x_C x-884020322*xKB x-520940547*x_B x+826471080*(x 4+x 5)-1000000000*x 6-2778349592*(1)+260470275*((x 18-x 19)/2+xKB x/4)+70337965*((6*(x 18-x 19)+xKB x)/8)+17584492*cash)
 (r14:6*db+5*(2*dt+du)<=(x 10/2)+4*x_C x-xKB x-3*x_B x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (a9:6*db+5*(2*dt+du)<=(x 10/2)+4*x_C x-4*xKB x-3*x_B x+4*(x 4+x 5)-8*x 6-16*(1)+3*xKB x+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r16:30*db+30*(2*dt+du)<=30*x_C x-18*xKB x-18*x_B x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+cash)
 (a7:18624<=xKB x)
 (r18:35*db+31*(2*dt+du)<=4*(x 10/2)+27*x_C x-31*xKB x-18*x_B x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8))
 (a8:4518*db+4000*(2*dt+du)<=518*(x 10/2)+3482*x_C x-4000*xKB x-2329*x_B x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+xKB x/4)+259*((6*(x 18-x 19)+xKB x)/8))
 (r20:154*db+136*(2*dt+du)<=18*(x 10/2)+118*x_C x-135*xKB x-79*x_B x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+xKB x/4)+9*((6*(x 18-x 19)+xKB x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r13 r14 a9 r16 a7 r18 a8 r20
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
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra534,fit.high,mv.tn,mv.un,mv.sn,mv.ha,a7,a8]
 ·linarith only[base.hz,n1,p8,p9,p10,p11,p14,p15,gate.extra376,fit.area,mv.dn,mv.tn,mv.un,a7,a8]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,cover,r16,a7,a8,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,cover,r13,r14,a7,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra534,mv.dn,mv.tn,mv.un,cover,r13,a7,r20,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra359,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.bn,cover,r13,a7,r18,jn,lm,target,d0]
  ·linarith only[n0,n3,p8,p10,p11,p14,p15,odd,base.short39,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r13,r14,lm,gn,target]
theorem kOD {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r21:128<=xKB x)
 (a7:xKB x<=2560)
 (r23:17*db+15*(2*dt+du)<=2*(x 10/2)+13*x_C x+3*xKB x-9*x_B x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (r24:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*x_C x-5899*xKB x-3591*x_B x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((xKB x))+1796*((x 18-x 19)/2+xKB x/4)+399*((6*(x 18-x 19)+xKB x)/8))
 (r25:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*x_C x-7519*xKB x-4577*x_B x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((xKB x))+2288*((x 18-x 19)/2+xKB x/4)+520*((6*(x 18-x 19)+xKB x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r21 a7 r23 r24 r25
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
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra533,mv.tn,mv.un,mv.sn,mv.ha,a7,r25]
 ·linarith only[base.hz,n1,n3,p8,p10,p11,p14,p15,gate.extra376,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,a7,r25]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[base.hz,n0,n1,p8,p10,p11,p14,p15,gate.extra376,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,a7,r25]
  ·linarith only[n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,a7,r23,d0]
  ·linarith only[n0,n1,p8,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,a7,r24,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p10,p11,p14,p15,gate.extra534,mv.dn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,a7,r25,jt,lm,gn,target]
  ·linarith only[n0,n1,p8,p10,p11,p14,p15,gate.extra533,gate.extra534,gate.crossFour73,mv.un,mv.sn,mv.ht,mv.ha,mv.bn,mv.roof.low,a7,r24,jt,lm,gn,target]
theorem kOE {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r26:21488899000800*db+21488899000800*(2*dt+du)<=21488899000800*x_C x-21488899000800*xKB x-0xc0a5fd07f3a*x_B x+19359915601600*(x 4+x 5)-26142401208000*x 6-0x806ea8aff7c0*(1)+42977798001600*(11*xKB x/20)+6619348352925*((x 18-x 19)/2+xKB x/4)+1613860169856*((6*(x 18-x 19)+xKB x)/8)+403465042464*cash)
 (r27:6*db+5*(2*dt+du)<=(x 10/2)+4*x_C x-3*x_B x+(x 4+x 5)-9*x 6-32*(1)+2*(11*xKB x/20)+2*((x 18-x 19)/2+xKB x/4)+((6*(x 18-x 19)+xKB x)/8))
 (r28:39*db+39*(2*dt+du)<=39*x_C x-38*xKB x-24*x_B x-44*x 6-256*(1)+75*(11*xKB x/20)+12*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+4*cash)
 (r29:2560<=xKB x)
 (a7:xKB x<=9344)
 (r31:17*db+15*(2*dt+du)<=2*(x 10/2)+13*x_C x-15*xKB x-9*x_B x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*xKB x/20)+5*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8))
 (a9:41*db+36*(2*dt+du)<=5*(x 10/2)+31*x_C x-36*xKB x-21*x_B x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(xKB x)/20)+11*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8))
 (r33:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*x_C x-5899*xKB x-3591*x_B x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(xKB x)/20)+1796*((x 18-x 19)/2+xKB x/4)+399*((6*(x 18-x 19)+xKB x)/8))
 (a8:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*x_C x-7519*xKB x-4577*x_B x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(xKB x)/20)+2288*((x 18-x 19)/2+xKB x/4)+520*((6*(x 18-x 19)+xKB x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r26 r27 r28 r29 a7 r31 a9 r33 a8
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
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.extra534,mv.tn,mv.un,mv.sn,mv.ha,r27,a7]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p15,odd,gate.extra376,mv.dn,mv.tn,mv.un,r27,a7]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,r27,a7]
  ·linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,s,fit.den,mv.dn,mv.tn,mv.un,cover,r26,a7,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r26,r27,a7,a8,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,cover,r26,a7,r33,jn,lm,target,d0]
  ·linarith only[n0,n3,p9,p10,p14,p15,fit.low,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r26,a7,jn]
theorem kOF {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r35:21488899000800*db+21488899000800*(2*dt+du)<=21488899000800*x_C x-21488899000800*xKB x-0xc0a5fd07f3a*x_B x+19359915601600*(x 4+x 5)-26142401208000*x 6-0x806ea8aff7c0*(1)+42977798001600*(13*xKB x/25)+6619348352925*((x 18-x 19)/2+xKB x/4)+1613860169856*((6*(x 18-x 19)+xKB x)/8)+403465042464*cash)
 (a9:39*db+39*(2*dt+du)<=39*x_C x-36*xKB x-24*x_B x-47*x 6-256*(1)+73*(13*xKB x/25)+12*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+cash)
 (a7:22*db+19*(2*dt+du)<=3*(x 10/2)+16*x_C x-19*xKB x-11*x_B x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8))
 (ai:45*db+45*(2*dt+du)<=45*x_C x-45*xKB x-27*x_B x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+1*cash)
 (a8:9472<=xKB x)
 (r40:xKB x<=11904)
 (r41:17*db+15*(2*dt+du)<=2*(x 10/2)+13*x_C x-15*xKB x-9*x_B x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*xKB x/25)+5*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (ab:41*db+36*(2*dt+du)<=5*(x 10/2)+31*x_C x-36*xKB x-21*x_B x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(xKB x)/25)+11*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8))
 (r43:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*x_C x-5899*xKB x-3591*x_B x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(xKB x)/25)+1796*((x 18-x 19)/2+xKB x/4)+399*((6*(x 18-x 19)+xKB x)/8))
 (r44:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*x_C x-7519*xKB x-4577*x_B x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(xKB x)/25)+2288*((x 18-x 19)/2+xKB x/4)+520*((6*(x 18-x 19)+xKB x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r35 a9 a7 ai a8 r40 r41 ab r43 r44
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
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,base.short39,fit.den,mv.tn,mv.un,mv.sn,mv.ha,a7,a8]
 ·linarith only[n3,p8,p9,p10,p11,p14,p15,base.short39,fit.low,mv.dn,mv.tn,mv.un,a7,a8]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,a7,r44]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.bn,r40,r43,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,cover,r35,r40,r44,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,cover,r35,r40,r41,jn,lm,target,d1]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra533,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,a9,a7,r40,r44,jn]
theorem kOG {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (a7:503193341*db+501064451*(2*dt+du)<=2128890*(x 10/2)+498935561*x_C x-501064445*xKB x-308577441*x_B x+455024357*(x 4+x 5)-1000000000*x 6-3291492720*(1)+1000000001*((4550+xKB x)/3)+154288721*((x 18-x 19)/2+xKB x/4)+37513657*((6*(x 18-x 19)+xKB x)/8)+9112304*cash)
 (a9:50*db+50*(2*dt+du)<=50*x_C x-50*xKB x-30*x_B x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*xKB x)/255)+15*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+cash)
 (r47:22*db+19*(2*dt+du)<=3*(x 10/2)+16*x_C x-19*xKB x-11*x_B x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8))
 (r48:45*db+45*(2*dt+du)<=45*x_C x-45*xKB x-27*x_B x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+1*cash)
 (ab:12032<=xKB x)
 (r50:xKB x<=14208)
 (r51:17*db+15*(2*dt+du)<=2*(x 10/2)+13*x_C x-15*xKB x-9*x_B x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*xKB x)/255)+5*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (r52:41*db+36*(2*dt+du)<=5*(x 10/2)+31*x_C x-36*xKB x-21*x_B x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(xKB x))/255)+11*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8))
 (a8:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*x_C x-5899*xKB x-3591*x_B x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(xKB x))/255)+1796*((x 18-x 19)/2+xKB x/4)+399*((6*(x 18-x 19)+xKB x)/8))
 (r54:17598*db+15576*(2*dt+du)<=2022*(x 10/2)+13554*x_C x-15576*xKB x-9097*x_B x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+xKB x/4)+1011*((6*(x 18-x 19)+xKB x)/8))
 (r55:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*x_C x-7519*xKB x-4577*x_B x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(xKB x))/255)+2288*((x 18-x 19)/2+xKB x/4)+520*((6*(x 18-x 19)+xKB x)/8))
 (ai:25*db+25*(2*dt+du)<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*xKB x)/255)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at a7 a9 r47 r48 ab r50 r51 r52 a8 r54 r55 ai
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
 ·linarith only[n0,n1,n3,p9,p14,p15,gate.extra534,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.lk,r47,a8]
 ·linarith only[base.hz,n1,n3,p14,p15,gate.extra376,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r47,a8]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p14,p15,gate.extra533,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r47,ab,r52]
  ·linarith only[n0,n1,n3,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk,cover,a7,r47,d0]
  ·linarith only[n0,n1,n3,p14,p15,base.short39,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,a7,r54,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p14,p15,gate.extra534,mv.dn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,a7,r50,r54,jn,lm,target,d0]
  ·linarith only[base.hz,n0,n1,n3,p14,p15,odd,fit.den,fit.range,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.lk,cover,a9,r47,lm,gn,target]
theorem kOH {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r57:802782734*db+801061755*(2*dt+du)<=1720979*(x 10/2)+799340776*x_C x-801061750*xKB x-485377956*x_B x+727768803*(x 4+x 5)-974380117*x 6-5177364880*(1)+1000000001*((4550+xKB x)/3)+242688979*((x 18-x 19)/2+xKB x/4)+59086295*((6*(x 18-x 19)+xKB x)/8)+14556452*cash)
 (a9:107*db+107*(2*dt+du)<=107*x_C x-107*xKB x-63*x_B x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+xKB x/4)+8*((6*(x 18-x 19)+xKB x)/8)+2*cash)
 (r59:22*db+19*(2*dt+du)<=3*(x 10/2)+16*x_C x-19*xKB x-11*x_B x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8))
 (a7:14336<=xKB x)
 (r61:41*db+36*(2*dt+du)<=5*(x 10/2)+31*x_C x-36*xKB x-21*x_B x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((xKB x))+11*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8))
 (a8:17598*db+15576*(2*dt+du)<=2022*(x 10/2)+13554*x_C x-15576*xKB x-9097*x_B x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+xKB x/4)+1011*((6*(x 18-x 19)+xKB x)/8))
 (r63:56*db+56*(2*dt+du)<=56*x_C x-56*xKB x-33*x_B x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r57 a9 r59 a7 r61 a8 r63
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
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra534,mv.tn,mv.un,mv.sn,mv.ha,a7,r61]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,a7,r61]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra533,mv.dn,mv.tn,mv.un,r59,a7,r61]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,mv.dn,mv.tn,mv.un,cover,r57,r59,a7,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,r57,r59,a7,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,cover,r57,a7,a8,jn,lm,target,d0]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,s,fit.low,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r57,jn]
theorem kOI {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (a8:824312873*db+824312873*(2*dt+du)<=824312873*x_C x-824312868*xKB x-496795702*x_B x+977181815*(x 4+x 5)-1000000000*x 6-10598308352*(1)+1000000001*((400+2*xKB x)/5)+248397852*((x 18-x 19)/2+xKB x/4)+57756450*((6*(x 18-x 19)+xKB x)/8)+14439113*cash)
 (r65:56*db+55*(2*dt+du)<=(x 10/2)+54*x_C x-51*xKB x-33*x_B x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*xKB x)/5)+17*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+cash)
 (r66:55*db+55*(2*dt+du)<=55*x_C x-55*xKB x-33*x_B x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+1*cash)
 (ab:519*db+519*(2*dt+du)<=519*x_C x-518*xKB x-308*x_B x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+xKB x/4)+36*((6*(x 18-x 19)+xKB x)/8)+9*cash)
 (r68:256<=xKB x)
 (r69:xKB x<=8192)
 (r70:166*db+146*(2*dt+du)<=20*(x 10/2)+126*x_C x-137*xKB x-87*x_B x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*xKB x)/5)+44*((x 18-x 19)/2+xKB x/4)+24*((6*(x 18-x 19)+xKB x)/8))
 (r71:7490*db+6612*(2*dt+du)<=878*(x 10/2)+5734*x_C x-6612*xKB x-3949*x_B x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(xKB x))/5)+1975*((x 18-x 19)/2+xKB x/4)+439*((6*(x 18-x 19)+xKB x)/8))
 (a7:169913*db+150001*(2*dt+du)<=19912*(x 10/2)+130089*x_C x-150000*xKB x-89602*x_B x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(xKB x))/5)+44801*((x 18-x 19)/2+xKB x/4)+9956*((6*(x 18-x 19)+xKB x)/8))
 (a9:86*db+76*(2*dt+du)<=10*(x 10/2)+66*x_C x-75*xKB x-44*x_B x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (r74:6495*db+5743*(2*dt+du)<=752*(x 10/2)+4991*x_C x-5743*xKB x-3384*x_B x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+xKB x/4)+376*((6*(x 18-x 19)+xKB x)/8))
 (r75:25*db+25*(2*dt+du)<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*xKB x)/5)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at a8 r65 r66 ab r68 r69 r70 r71 a7 a9 r74 r75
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
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.extra534,mv.tn,mv.un,mv.sn,mv.ha,r71]
 ·linarith only[base.hz,n1,p8,p10,p11,p14,p15,p17,s,gate.extra376,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r71]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[base.hz,n0,p8,p10,p11,p14,p15,gate.extra534,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r69,a7]
  ·linarith only[n0,n1,p8,p10,p11,p14,p15,odd,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r65,d0]
  ·linarith only[n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r69,a7,r75,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,p10,p14,p15,gate.extra359,fit.high,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.low,cover,a8,r69,jn,lm,gm,target,d0,d1,d3]
  ·linarith only[n0,n3,p8,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r65,r69,a7,jn]
theorem kOJ {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r76:824615359*db+824615359*(2*dt+du)<=824615359*x_C x-824615356*xKB x-490281576*x_B x+1000000001*(x 4+x 5)-1000000000*x 6-10459340320*(1)+245140789*((x 18-x 19)/2+xKB x/4)+56999131*((6*(x 18-x 19)+xKB x)/8)+14249783*cash)
 (r77:519*db+519*(2*dt+du)<=519*x_C x-518*xKB x-308*x_B x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+xKB x/4)+36*((6*(x 18-x 19)+xKB x)/8)+9*cash)
 (r78:8448<=xKB x)
 (a9:58*db+51*(2*dt+du)<=7*(x 10/2)+44*x_C x-51*xKB x-30*x_B x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8))
 (r80:169913*db+150001*(2*dt+du)<=19912*(x 10/2)+130089*x_C x-150000*xKB x-89602*x_B x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((xKB x))+44801*((x 18-x 19)/2+xKB x/4)+9956*((6*(x 18-x 19)+xKB x)/8))
 (a8:705*db+623*(2*dt+du)<=82*(x 10/2)+541*x_C x-623*xKB x-367*x_B x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+xKB x/4)+41*((6*(x 18-x 19)+xKB x)/8))
 (r82:86*db+76*(2*dt+du)<=10*(x 10/2)+66*x_C x-75*xKB x-44*x_B x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (r83:6495*db+5743*(2*dt+du)<=752*(x 10/2)+4991*x_C x-5743*xKB x-3384*x_B x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+xKB x/4)+376*((6*(x 18-x 19)+xKB x)/8))
 (a7:125*db+125*(2*dt+du)<=125*x_C x-125*xKB x-74*x_B x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+xKB x/4)+8*((6*(x 18-x 19)+xKB x)/8)+3*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r76 r77 r78 a9 r80 a8 r82 r83 a7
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
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra534,mv.tn,mv.un,mv.sn,mv.ha,r78,r83]
 ·linarith only[base.hz,n1,p8,p10,p11,p14,p15,gate.extra376,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r78,r83]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r78,r83,a7,d0]
  ·linarith only[n0,n1,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,cover,r76,r78,r82,d0]
  ·linarith only[n0,n1,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r76,r78,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,gate.extra359,mv.dn,mv.un,mv.sn,mv.ha,cover,r76,r78,r83,jn,lm,target,d1,d5]
  ·linarith only[n0,n3,p9,p10,p14,p15,fit.low,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r76,r78,jn]
theorem kOK {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (a7:822104036*db+822104036*(2*dt+du)<=822104036*x_C x-822104031*xKB x-495464483*x_B x+746642639*(x 4+x 5)-1000000000*x 6-21139817984*(1)+1000000001*(xKB x/3)+247732243*((x 18-x 19)/2+xKB x/4)+56297785*((6*(x 18-x 19)+xKB x)/8)+14074447*cash)
 (r86:51*db+50*(2*dt+du)<=(x 10/2)+49*x_C x-43*xKB x-30*x_B x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(xKB x/3)+15*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+cash)
 (r87:6140*db+5424*(2*dt+du)<=716*(x 10/2)+4708*x_C x-4708*xKB x-3222*x_B x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(xKB x/3)+1611*((x 18-x 19)/2+xKB x/4)+358*((6*(x 18-x 19)+xKB x)/8))
 (a8:8*db+7*(2*dt+du)<=1*(x 10/2)+6*x_C x-7*xKB x-4*x_B x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+xKB x/4)+1*((6*(x 18-x 19)+xKB x)/8))
 (r89:1970*db+1970*(2*dt+du)<=1970*x_C x-1970*xKB x-1179*x_B x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+xKB x/4)+134*((6*(x 18-x 19)+xKB x)/8)+34*cash)
 (r90:512<=xKB x)
 (a9:xKB x<=3584)
 (r92:154*db+136*(2*dt+du)<=18*(x 10/2)+118*x_C x-136*xKB x-81*x_B x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((xKB x)/3)+68*((x 18-x 19)/2+xKB x/4)+9*((6*(x 18-x 19)+xKB x)/8))
 (r93:85*db+75*(2*dt+du)<=10*(x 10/2)+65*x_C x-75*xKB x-44*x_B x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((xKB x)/3)+22*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (r94:44078*db+38916*(2*dt+du)<=5162*(x 10/2)+33754*x_C x-38916*xKB x-23229*x_B x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((xKB x)/3)+11615*((x 18-x 19)/2+xKB x/4)+2581*((6*(x 18-x 19)+xKB x)/8))
 (r95:25*db+25*(2*dt+du)<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(xKB x/3)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at a7 r86 r87 a8 r89 r90 a9 r92 r93 r94 r95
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
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.extra359,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r90,r94]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r90,r94]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p9,p10,p14,p15,odd,gate.wr72,fit.high,mv.dn,mv.tn,mv.un,cover,a7,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,a7,r90,r93,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra533,mv.dn,mv.tn,mv.un,cover,a7,r93,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra359,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,cover,a7,r87,r90,r92,jn,lm,target,d0]
  ·linarith only[n0,n3,p9,p14,p15,odd,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,cover,a7,jn]
theorem kOL {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (a9:70564*db+62376*(2*dt+du)<=8188*(x 10/2)+54188*x_C x-62376*xKB x-36846*x_B x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+xKB x/4)+4094*((6*(x 18-x 19)+xKB x)/8))
 (r97:1970*db+1970*(2*dt+du)<=1970*x_C x-1970*xKB x-1179*x_B x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+xKB x/4)+134*((6*(x 18-x 19)+xKB x)/8)+34*cash)
 (a7:4096<=xKB x)
 (r99:86*db+76*(2*dt+du)<=10*(x 10/2)+66*x_C x-76*xKB x-45*x_B x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (a8:880943*db+778320*(2*dt+du)<=102623*(x 10/2)+675697*x_C x-778316*xKB x-461795*x_B x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+xKB x/4)+51311*((6*(x 18-x 19)+xKB x)/8))
 (ab:62*db+62*(2*dt+du)<=62*x_C x-62*xKB x-37*x_B x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at a9 r97 a7 r99 a8 ab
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
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,a7,r99]
 ·linarith only[base.hz,n1,n3,p8,p10,p11,p14,p15,gate.extra376,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,a7,r99]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r97,a7,d0]
  ·linarith only[n0,n1,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,cover,a9,r97,a7,d0]
  ·linarith only[n0,n1,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r97,a7,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p10,p11,p14,p15,gate.extra359,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.low,cover,r97,a7,a8,jn,lm,gm,target,d0]
  ·linarith only[n0,n3,p10,p14,p15,fit.low,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r97,a7,jn]
theorem kOM {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (a9:816881682*db+816881682*(2*dt+du)<=816881682*x_C x-816881677*xKB x-491256094*x_B x+1000000001*(x 4+x 5)-990633171*x 6-41920520192*(1)+1000000001*((xKB x-1016)/8)+245628048*((x 18-x 19)/2+xKB x/4)+55194892*((6*(x 18-x 19)+xKB x)/8)+13798724*cash)
 (al:45*db+45*(2*dt+du)<=45*x_C x-36*xKB x-27*x_B x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((xKB x-1016)/8)+14*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+cash)
 (ak:45*db+45*(2*dt+du)<=45*x_C x-45*xKB x-27*x_B x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)+1*cash)
 (a7:1024<=xKB x)
 (aj:xKB x<=3072)
 (ai:137*db+121*(2*dt+du)<=16*(x 10/2)+105*x_C x-121*xKB x-72*x_B x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(xKB x/8)+36*((x 18-x 19)/2+xKB x/4)+8*((6*(x 18-x 19)+xKB x)/8))
 (ao:93579*db+82645*(2*dt+du)<=10934*(x 10/2)+71711*x_C x-82645*xKB x-49074*x_B x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((xKB x)/8-127)+24537*((x 18-x 19)/2+xKB x/4)+5467*((6*(x 18-x 19)+xKB x)/8))
 (ab:88192*db+77882*(2*dt+du)<=10310*(x 10/2)+67572*x_C x-77881*xKB x-46395*x_B x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((xKB x)/8-127)+23198*((x 18-x 19)/2+xKB x/4)+5155*((6*(x 18-x 19)+xKB x)/8))
 (a8:7925*db+7001*(2*dt+du)<=924*(x 10/2)+6077*x_C x-7000*xKB x-4155*x_B x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+xKB x/4)+462*((6*(x 18-x 19)+xKB x)/8))
 (am:25*db+25*(2*dt+du)<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(xKB x/8-127)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at a9 al ak a7 aj ai ao ab a8 am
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
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.extra534,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,a7,ab]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,a7,ab]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra534,mv.dn,mv.tn,mv.un,a7,a8]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,a9,a7,a8,d0]
  ·linarith only[n0,n1,p9,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,cover,a9,a7,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[base.hz,n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,mv.dn,mv.un,mv.sn,mv.ha,cover,a9,a7,ai,jn,lm,target,d0]
  ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.extra534,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,mv.bn,a7,a8,jn]
theorem kON {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (a9:822095564*db+822095564*(2*dt+du)<=822095564*x_C x-822095559*xKB x-492706825*x_B x+746477614*(x 4+x 5)-1000000000*x 6-42044315904*(1)+246353413*((x 18-x 19)/2+xKB x/4)+55357889*((6*(x 18-x 19)+xKB x)/8)+13839473*cash)
 (ai:50*db+50*(2*dt+du)<=50*x_C x-30*xKB x-30*x_B x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+cash)
 (a7:4096<=xKB x)
 (ab:86*db+76*(2*dt+du)<=10*(x 10/2)+66*x_C x-76*xKB x-45*x_B x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (aj:93579*db+82645*(2*dt+du)<=10934*(x 10/2)+71711*x_C x-82645*xKB x-49074*x_B x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((xKB x))+24537*((x 18-x 19)/2+xKB x/4)+5467*((6*(x 18-x 19)+xKB x)/8))
 (a8:7925*db+7001*(2*dt+du)<=924*(x 10/2)+6077*x_C x-7000*xKB x-4155*x_B x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+xKB x/4)+462*((6*(x 18-x 19)+xKB x)/8))
 (ak:62*db+62*(2*dt+du)<=62*x_C x-62*xKB x-37*x_B x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+xKB x/4)+4*((6*(x 18-x 19)+xKB x)/8)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at a9 ai a7 ab aj a8 ak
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
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra534,mv.tn,mv.un,mv.sn,mv.ha,a7,a8]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra376,mv.dn,mv.tn,mv.un,a7,a8]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.extra376,mv.dn,mv.tn,mv.un,a7,a8]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,a7,a8,d0]
  ·linarith only[n0,n1,p9,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,cover,a9,a7,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[base.hz,n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,mv.dn,mv.un,mv.sn,mv.ha,cover,a9,a7,ab,jn,lm,target,d0]
  ·linarith only[n0,n3,p9,p14,p15,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,cover,a9,a7,jn]
theorem kOO {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (ab:961984212*db+849601416*(2*dt+du)<=112382796*(x 10/2)+737218620*x_C x-849601416*xKB x-505722582*x_B x+1075959872*(x 4+x 5)-1699202832*x 6-86309987328*(1)+1586820036*(1)+252861291*((x 18-x 19)/2+xKB x/4)+56191398*((6*(x 18-x 19)+xKB x)/8))
 (a9:823237217*db+823237217*(2*dt+du)<=823237217*x_C x-823237212*xKB x-494228106*x_B x+847932684*(x 4+x 5)-1000000000*x 6-84348263680*(1)+1000000001*(1)+247114054*((x 18-x 19)/2+xKB x/4)+55219813*((6*(x 18-x 19)+xKB x)/8)+13804954*cash)
 (al:41706756*db+36834408*(2*dt+du)<=4872348*(x 10/2)+31962060*x_C x-36834408*xKB x-21925566*x_B x+47495000*(x 4+x 5)-73668816*x 6-3741963264*(1)+68796468*(1)+10962783*((x 18-x 19)/2+xKB x/4)+2436174*((6*(x 18-x 19)+xKB x)/8))
 (ai:35*db+35*(2*dt+du)<=35*x_C x-33*xKB x-21*x_B x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+cash)
 (a7:2048<=xKB x)
 (ak:xKB x<=2048)
 (a8:109*db+96*(2*dt+du)<=13*(x 10/2)+83*x_C x-96*xKB x-57*x_B x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+xKB x/4)+7*((6*(x 18-x 19)+xKB x)/8))
 (aj:1213*db+1071*(2*dt+du)<=142*(x 10/2)+929*x_C x-1071*xKB x-637*x_B x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+xKB x/4)+71*((6*(x 18-x 19)+xKB x)/8))
 (am:25*db+25*(2*dt+du)<=25*x_C x-25*xKB x-15*x_B x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+xKB x/4)+2*((6*(x 18-x 19)+xKB x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at ab a9 al ai a7 ak a8 aj am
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
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra534,mv.tn,mv.un,mv.sn,mv.ha,a7,a8]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra376,mv.dn,mv.tn,mv.un,a7,a8]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.extra533,mv.dn,mv.tn,mv.un,ab,a7,a8]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,ai,a7,a8,d0]
  ·linarith only[n0,n1,p9,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,cover,a9,a7,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra359,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,cover,ab,a9,a7,jn,lm,target,d0]
  ·linarith only[n0,n3,p9,p10,p14,p15,fit.low,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,a9,a7,jn]
theorem kOP {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (a8:822092776*db+822092776*(2*dt+du)<=822092776*x_C x-822092771*xKB x-492696049*x_B x+746423316*(x 4+x 5)-1000000000*x 6-84086792704*(1)+246348026*((x 18-x 19)/2+xKB x/4)+55048638*((6*(x 18-x 19)+xKB x)/8)+13762160*cash)
 (ak:176*db+176*(2*dt+du)<=176*x_C x-175*xKB x-105*x_B x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+xKB x/4)+12*((6*(x 18-x 19)+xKB x)/8)+3*cash)
 (a7:4096<=xKB x)
 (ai:86*db+76*(2*dt+du)<=10*(x 10/2)+66*x_C x-76*xKB x-45*x_B x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+xKB x/4)+5*((6*(x 18-x 19)+xKB x)/8))
 (a9:280652*db+247934*(2*dt+du)<=32718*(x 10/2)+215216*x_C x-247934*xKB x-147038*x_B x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+xKB x/4)+16359*((6*(x 18-x 19)+xKB x)/8))
 (aj:6502*db+5744*(2*dt+du)<=758*(x 10/2)+4986*x_C x-5744*xKB x-3410*x_B x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+xKB x/4)+379*((6*(x 18-x 19)+xKB x)/8))
 (ab:47*db+41*(2*dt+du)<=6*(x 10/2)+35*x_C x-40*xKB x-24*x_B x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+xKB x/4)+3*((6*(x 18-x 19)+xKB x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at a8 ak a7 ai a9 aj ab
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
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.extra533,mv.tn,mv.un,mv.sn,mv.ha,a7,a9]
 ·linarith only[base.hz,n1,p8,p10,p11,p14,p15,gate.extra376,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,a7,a9]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p10,p11,p14,p15,gate.extra533,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,a7,a9,ab]
  ·linarith only[n0,n1,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,a8,a7,d0]
  ·linarith only[n0,n1,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,cover,a8,a7,ab,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p10,p11,p14,p15,gate.extra359,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.low,cover,a8,a7,ai,jn,lm,target,d0]
  ·linarith only[n0,n3,p10,p14,p15,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,a8,a7,jn]
end ProximityPrize.SubmissionBinaryLower.T60
