import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdq {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (addL372:12149*0+12146*0≤(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash)
 (r0:14*0+13*0≤3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash)
 (r1:yDegree x=1024)
 (r2:169*0+106*0≤53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+ 63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*0+104*0≤52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+ 92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*0+33*0≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL372 r0 r1 r2 r3 r4
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r1,r2]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r1,r2]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r1,r2]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r1,r2]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r1,r2]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r1,r2]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r1,r2]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r1,r2]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r1,r2]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r1,r2]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossPlus73,r1,r2,d0]
theorem uCdr {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (addL83:10881*0+6802*0≤(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4))
 (r5:41*0+26*0≤13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*0+28*0≤14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64≤yDegree x)
 (r8:76*0+47*0≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*0+62*0≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*0+47*0≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r11:16*0+10*0≤5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r12:96*0+60*0≤30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL83 r5 r6 r7 r8 r9 r10 r11 r12
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r5,r6]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r7,r8]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r6,r7,r8]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r7,r8]
 ·linarith only[addL83,r12,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,gate.crossEven73]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r10]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossPlus73,r6,r12,d0]
theorem uCds {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (addL118:8007*0+5006*0≤(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL121:7976*0+5006*0≤(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL449:196044*0+196041*0≤(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash)
 (r5:41*0+26*0≤13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*0+28*0≤14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64≤yDegree x)
 (r8:76*0+47*0≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*0+62*0≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*0+47*0≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r13:441*0+285*0≤135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r5,r6]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r7,r8]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r6,r7,r8]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[addL118,addL121,r9,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r9]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r10]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdt {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (addL485:5441*0+5438*0≤(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash)
 (r14:16*0+16*0≤3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256≤yDegree x)
 (r16:83*0+52*0≤26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2))
 (r17:182*0+114*0≤57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2))
 (r18:62*0+40*0≤19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL485 r14 r15 r16 r17 r18
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r15,r16]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r15,r16]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,r15,r16]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r15,r16]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r15,r16]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r15,r17]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r15,r17]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r15,r16]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r15,r16]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r15,r17]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[r15,r16,r17,n0,n1,p9,p10,p14,p15,p17,d1,gate.cross3,gate.crossEven73]
theorem uCdu {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (addL183:7988*0+5005*0≤(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (addL192:7988*0+5005*0≤(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (r19:512≤yDegree x)
 (r20:67*0+42*0≤21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3))
 (r21:265*0+166*0≤83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3))
 (r22:39*0+39*0≤7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL183 addL192 r19 r20 r21 r22
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r19,r20]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r19,r20]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r19,r20]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r19,r21]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op3,r19,r20]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r19,r21]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.wr72,gate.crossPlus73,r19,r20,d0]
theorem uCdv {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (addL228:7978*0+5005*0≤(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4))
 (addL556:12138*0+12137*0≤(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash)
 (r23:16*0+16*0≤3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash)
 (r24:2048≤yDegree x)
 (r25:51*0+32*0≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4))
 (r26:1470*0+922*0≤461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4))
 (r27:78*0+53*0≤23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL228 addL556 r23 r24 r25 r26 r27
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r24,r25]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r24,r25]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r24,r25]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r24,r25]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r24,r25,r26]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossFour68,r24,r25]
 ·linarith only[n0,n3,p9,p10,p14,p15,p17,base.short39,r24,r25,r26]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[r24,r25,r26,n0,n3,p9,p10,p14,p15,p17,d1,gate.cross3,gate.crossEven73]
theorem uCdw {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r28:2048≤yDegree x)
 (r29:51*0+32*0≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r30:41*0+26*0≤13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (r31:22322*0+14000*0≤7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r32:46*0+33*0≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r28 r29 r30 r31 r32
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r31]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r28,r29]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,r30]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,op3,r28,r29,r31]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r28,r31]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r28,r31]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,r31]
 ·linarith only[r28,r29,r31,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour73]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdx {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (addL299:7948*0+5006*0≤(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (addL302:7948*0+5006*0≤(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (r33:22*0+14*0≤7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*0+14*0≤7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096≤yDegree x)
 (r36:35*0+22*0≤11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*0+22*0≤11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*0+304*0≤152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*0+33*0≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at addL299 addL302 r33 r34 r35 r36 r37 r38 r39
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r35,r37]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r33,r35]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r33,r35,r36]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r33,r35,r37]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,op1,r33,r35,r37]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r35,r36]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r33,r35,r36]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r35,r36]
 ·linarith only[base.hz,n0,n3,p9,p10,p14,p15,p17,gate.cross13,r33,r35,r38]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,gate.cross15,r33,r35,r38,d0]
theorem uCdy {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r40:32≤yDegree x)
 (r41:0≤7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*0+40*0≤20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40)
 (h2:0≤39*(x 10/2)+39*uDegree x-77*yDegree x-7*(qDegree x-x 14)-36*qDegree x+100*(x 4+x 5)-100*x 6-78+65*x 5) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r40 r41 r42 h2
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r42]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r42]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r42]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r42]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r42]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r40,r41,r42]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r42]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,gate.crossFour68,r41,r42]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r41,r42]
 ·linarith only[r42,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),h2]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCeK {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (addL372:12149*db+12146*(2*dt+du)≤(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash)
 (r0:14*db+13*(2*dt+du)≤3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash)
 (r1:yDegree x=1024)
 (r2:169*db+106*(2*dt+du)≤53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+ 63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*db+104*(2*dt+du)≤52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+ 92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*db+33*(2*dt+du)≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL372 r0 r1 r2 r3 r4
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r1,r2]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r1,r2]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,p17,gate.wr72,fit.den,mv.dn,mv.tn,mv.un,r1,r2]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r1,r3,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,cover,addL372,r1,r2,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,dn,tn,un]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith [price_nonneg,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith only [price_nonneg,base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,fit.spread,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,cover,r0,r1,r2,lm,gn,target]
theorem uCeL {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (addL411:11601*db+7816*(2*dt+du)≤(3404)*(x 10/2)+(4412)*uDegree x+(-2458)*yDegree x+(-381)*(qDegree x-x 14)+(-4397)*qDegree x+(10005)*(x 4+x 5)+(-9382)*x 6+(4400)*(-4)+1000*(cash+2*(2*dt+du)))
 (addL83:10881*db+6802*(2*dt+du)≤(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4))
 (r5:41*db+26*(2*dt+du)≤13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)≤14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64≤yDegree x)
 (r8:76*db+47*(2*dt+du)≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*db+62*(2*dt+du)≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r11:16*db+10*(2*dt+du)≤5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r12:96*db+60*(2*dt+du)≤30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4))
 (l76:1272*db+883*(2*dt+du)≤(363)*(x 10/2)+(520)*uDegree x+(-263)*yDegree x+(-26)*(qDegree x-x 14)+(-514)*qDegree x+(1002)*(x 4+x 5)+(-999)*x 6+(515)*(-4)+(22)*(cash+2*(2*dt+du))) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL411 addL83 r5 r6 r7 r8 r9 r10 r11 r12 l76
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p10,p11,p14,p15,p17,s,base.short39,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r12]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,p17,s,base.short39,mv.dn,mv.tn,mv.un,r12]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r7,r8,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,cover,addL411,addL83,r7,r12,n0,n1,p8,p9,p10,p11,p14,p15,p17,dn,tn,un]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,cover,addL411,addL83,r7,r12,n0,n1,p8,p9,p10,p11,p14,p15,p17,dn,tn,un]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith only [price_nonneg,bound,cover,addL83,r7,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d1,d5,gate.wr72,mv.dn,mv.roof.ldet,mv.roof.lk,l76]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
theorem uCeM {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (addL118:8007*db+5006*(2*dt+du)≤(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL121:7976*db+5006*(2*dt+du)≤(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL449:196044*db+196041*(2*dt+du)≤(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash)
 (r5:41*db+26*(2*dt+du)≤13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)≤14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64≤yDegree x)
 (r8:76*db+47*(2*dt+du)≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*db+62*(2*dt+du)≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r13:441*db+285*(2*dt+du)≤135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash)
 (m76:116577*db+77514*(2*dt+du)≤(34946)*(x 10/2)+(42568)*uDegree x+(-23215)*yDegree x+(-4117)*(qDegree x-x 14)+(-42562)*qDegree x+(100002)*(x 4+x 5)+(-95795)*x 6+(42563)*(-8)+(521)*(cash+2*(2*dt+du))) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13 m76
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,p8,p10,p11,p14,p15,p17,gate.crossPlus73,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r9]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,r9]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,base.short39,mv.dn,mv.tn,mv.un,cover,r7,r13,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,fit.den,mv.dn,mv.tn,mv.un,mv.bn,cover,r7,r13,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,base.short39,fit.den,mv.dn,mv.tn,mv.un,cover,r7,r13,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith only [price_nonneg,cover,addL118,addL449,r13,n0,n3,p9,p10,p14,p15,p17,lm,gn,target,d5,gate.short41b,mv.dn,mv.un,mv.roof.lbs,mv.roof.lk,m76]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
theorem uCeN {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (addL485:5441*db+5438*(2*dt+du)≤(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash)
 (r14:16*db+16*(2*dt+du)≤3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256≤yDegree x)
 (r16:83*db+52*(2*dt+du)≤26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2))
 (r17:182*db+114*(2*dt+du)≤57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2))
 (r18:62*db+40*(2*dt+du)≤19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL485 r14 r15 r16 r17 r18
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r15,r16]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r15,r16]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,mv.dn,mv.tn,mv.un,r15,r16]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,mv.dn,mv.tn,mv.un,cover,r14,r15,r16,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n3,p8,p9,p10,p11,p14,p15,p17,odd,base.short39,mv.dn,mv.tn,mv.un,cover,r14,r16,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith [price_nonneg,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith only [price_nonneg,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,r15,r16,lm,gn,target]
theorem uCeO {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (addL183:7988*db+5005*(2*dt+du)≤(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (addL192:7988*db+5005*(2*dt+du)≤(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (r19:512≤yDegree x)
 (r20:67*db+42*(2*dt+du)≤21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3))
 (r21:265*db+166*(2*dt+du)≤83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3))
 (r22:39*db+39*(2*dt+du)≤7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL183 addL192 r19 r20 r21 r22
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,p8,p10,p11,p14,p15,p17,gate.crossFour73,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r19,r21]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,mv.dn,mv.tn,mv.un,r19,r21]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,odd,fit.volume,mv.dn,mv.tn,mv.un,cover,r20,r22,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r19,r20,r22,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r19,r21,r22,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith [price_nonneg,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.wr72,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r20,jn]
theorem uCeP {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (addL228:7978*db+5005*(2*dt+du)≤(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4))
 (addL556:12138*db+12137*(2*dt+du)≤(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash)
 (r23:16*db+16*(2*dt+du)≤3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash)
 (r24:2048≤yDegree x)
 (r25:51*db+32*(2*dt+du)≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4))
 (r26:1470*db+922*(2*dt+du)≤461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4))
 (r27:78*db+53*(2*dt+du)≤23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL228 addL556 r23 r24 r25 r26 r27
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r24,r25]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r24,r25]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith [price_nonneg,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r23,r24,r25,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r24,r26,r27,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith [price_nonneg,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r24,r25,jn]
theorem uCeQ {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r28:2048≤yDegree x)
 (r29:51*db+32*(2*dt+du)≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r30:41*db+26*(2*dt+du)≤13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (r31:22322*db+14000*(2*dt+du)≤7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r32:46*db+33*(2*dt+du)≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash)
 (q76:126*db+125*(2*dt+du)≤(21)*(x 10/2)+(104)*uDegree x+(-99)*yDegree x+(20)*(qDegree x-x 14)+(-99)*qDegree x+(102)*(x 4+x 5)+(-99)*x 6+(100)*(-128)+(100)*1+(11)*(cash+2*(2*dt+du))) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r28 r29 r30 r31 r32 q76
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r28,r29]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,r28,r29]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r28,r29,r31]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r28,r29,r31,r32,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r28,r29,r31,r32,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith only [price_nonneg,bound,cover,r28,r29,r31,n0,n1,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d3,mv.dn,mv.roof.ldet,mv.roof.lbs,q76]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
theorem uCeR {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (addL299:7948*db+5006*(2*dt+du)≤(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (addL302:7948*db+5006*(2*dt+du)≤(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (r33:22*db+14*(2*dt+du)≤7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*db+14*(2*dt+du)≤7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096≤yDegree x)
 (r36:35*db+22*(2*dt+du)≤11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*db+22*(2*dt+du)≤11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*db+304*(2*dt+du)≤152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*db+33*(2*dt+du)≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash)
 (r76:4232*db+4231*(2*dt+du)≤(762)*(x 10/2)+(3469)*uDegree x+(-4224)*yDegree x+(761)*(qDegree x-x 14)+(-3464)*qDegree x+(10002)*(x 4+x 5)+(-3459)*x 6+(3464)*(-16)+(652)*(cash+2*(2*dt+du))) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL299 addL302 r33 r34 r35 r36 r37 r38 r39 r76
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,mv.dn,mv.tn,mv.un,r33,r35]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r35,r36,r37,r39,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r35,r36,r39,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,p8,p9,p10,p11,p14,p15,p17,fit.low,fit.high,mv.dn,mv.tn,mv.un,cover,r35,r38,r39,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith only [price_nonneg,bound,cover,addL299,r35,r37,r38,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d5,mv.dn,mv.roof.ldet,mv.roof.lbs,r76]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet]
theorem uCeS {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (addL664:15061*db+10686*(2*dt+du)≤(4245)*(x 10/2)+(6441)*uDegree x+(-3179)*yDegree x+(-130)*(qDegree x-x 14)+(-6426)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(6429)*(-2)+1094*(cash+2*(2*dt+du)))
 (r40:32≤yDegree x)
 (r41:0≤7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*db+40*(2*dt+du)≤20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL664 r40 r41 r42
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[directObjective,leadingObjective,uhL] at op1 op2 op3
 unfold sRow qDegree at s
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r42]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r42]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r42]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r42,d0]
  ·have price_nonneg : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
   linarith [price_nonneg,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price_nonneg : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
   linarith only [price_nonneg,bound,cover,n0,n3,p8,p14,p15,p17,jn,ln,gm,d5,mv.dn,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.ldet,target,addL664,r41,r42,d1]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.floor71,r42,jn]
theorem uBSD {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:uwU x z 0 0 0 cash) : FitsBare69 x z := by
 rcases pay with ⟨addL372,r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨addL411,addL83,r11,r12,_⟩|⟨addL118,addL121,addL449,r13,_⟩⟩⟩|⟨addL485,r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨addL183,addL192,⟨r19,r20,r21⟩,r22⟩|⟨addL228,addL556,r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨⟨r28,r29,r30,r31,_⟩,r32⟩|⟨addL299,addL302,r33,r34,⟨⟨r35,r36,r37,r38,_⟩,r39⟩⟩|⟨addL664,r40,r41,r42,h2⟩
 ·exact uCdq base gate (cash:=cash) addL372 r0 r1 r2 r3 r4
 ·exact uCdr base gate (cash:=cash) addL83 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCds base gate (cash:=cash) addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13
 ·exact uCdt base gate (cash:=cash) addL485 r14 r15 r16 r17 r18
 ·exact uCdu base gate (cash:=cash) addL183 addL192 r19 r20 r21 r22
 ·exact uCdv base gate (cash:=cash) addL228 addL556 r23 r24 r25 r26 r27
 ·exact uCdw base gate (cash:=cash) r28 r29 r30 r31 r32
 ·exact uCdx base gate (cash:=cash) addL299 addL302 r33 r34 r35 r36 r37 r38 r39
 ·exact uCdy base gate (cash:=cash) r40 r41 r42 h2
theorem uBSH {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:uwU x z db (2*dt+du) dt cash) (cover:cash≤back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with ⟨addL372,r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨addL411,addL83,r11,r12,l76⟩|⟨addL118,addL121,addL449,r13,m76⟩⟩⟩|⟨addL485,r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨addL183,addL192,⟨r19,r20,r21⟩,r22⟩|⟨addL228,addL556,r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨⟨r28,r29,r30,r31,q76⟩,r32⟩|⟨addL299,addL302,r33,r34,⟨⟨r35,r36,r37,r38,r76⟩,r39⟩⟩|⟨addL664,r40,r41,r42,_⟩
 ·exact uCeK gate fit mv bound cover addL372 r0 r1 r2 r3 r4
 ·exact uCeL gate fit mv bound cover addL411 addL83 r5 r6 r7 r8 r9 r10 r11 r12 l76
 ·exact uCeM gate fit mv bound cover addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13 m76
 ·exact uCeN gate fit mv bound cover addL485 r14 r15 r16 r17 r18
 ·exact uCeO gate fit mv bound cover addL183 addL192 r19 r20 r21 r22
 ·exact uCeP gate fit mv bound cover addL228 addL556 r23 r24 r25 r26 r27
 ·exact uCeQ gate fit mv bound cover r28 r29 r30 r31 r32 q76
 ·exact uCeR gate fit mv bound cover addL299 addL302 r33 r34 r35 r36 r37 r38 r39 r76
 ·exact uCeS gate fit mv bound cover addL664 r40 r41 r42
end ProximityPrize.SubmissionBinaryLower.T60
