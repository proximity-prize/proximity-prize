import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.BinPack50
import ProximityPrize.SubmissionBinaryLower.BinPack09
import ProximityPrize.SubmissionBinaryLower.EdgeProof74x8
import ProximityPrize.SubmissionBinaryLower.RatioPrice69
import ProximityPrize.SubmissionBinaryLower.BinPack05
set_option linter.all false
set_option Elab.async false
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdq {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r0:14*0+13*0≤3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash)
 (r1:yDegree x=1024)
 (r2:169*0+106*0≤53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+ 63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*0+104*0≤52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+ 92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*0+33*0≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4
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
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r1,r2,mx0]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossPlus73,r1,r2,d0]
theorem uCdr {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r5:41*0+26*0≤13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*0+28*0≤14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64≤yDegree x)
 (r8:76*0+47*0≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*0+62*0≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*0+47*0≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r11:16*0+10*0≤5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r12:96*0+60*0≤30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r5 r6 r7 r8 r9 r10 r11 r12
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r7,r8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r5,r6]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r7,r8]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r6,r7,r8]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r7,r8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r7,r8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,op3,r12]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r7,r8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,gate.short41b,r8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r10]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.crossPlus73,r6,mx1]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossPlus73,r6,r12,d0]
theorem uCds {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r5:41*0+26*0≤13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*0+28*0≤14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64≤yDegree x)
 (r8:76*0+47*0≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*0+62*0≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*0+47*0≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r13:441*0+285*0≤135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r5 r6 r7 r8 r9 r10 r13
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r7,r8]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r5,r6]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r7,r8]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r6,r7,r8]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r5,r8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r5,r8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r9]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r7,r8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,gate.short41b,r8]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r10]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.crossPlus73,r6,mx1]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.wr72,gate.crossPlus73,r8,d0]
theorem uCdt {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r14:16*0+16*0≤3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256≤yDegree x)
 (r16:83*0+52*0≤26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2))
 (r17:182*0+114*0≤57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2))
 (r18:62*0+40*0≤19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r14 r15 r16 r17 r18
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
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r15,r16,mx0]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op3,r15,r16,d0]
theorem uCdu {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r19:512≤yDegree x)
 (r20:67*0+42*0≤21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3))
 (r21:265*0+166*0≤83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3))
 (r22:39*0+39*0≤7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r19 r20 r21 r22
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
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r19,r20]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r19,r20]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r19,r20]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,op3,gate.wr72,r19,r20]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r19,r20]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r19,r21]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short63,r19,r20]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op3,r19,r20]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r19,r21]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.wr72,r20,mx1]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.wr72,gate.crossPlus73,r19,r20,d0]
theorem uCdv {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r23:16*0+16*0≤3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash)
 (r24:2048≤yDegree x)
 (r25:51*0+32*0≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4))
 (r26:1470*0+922*0≤461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4))
 (r27:78*0+53*0≤23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r23 r24 r25 r26 r27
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
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r24,r25]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r24,r25]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r24,r25]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r24,r25]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r24,r25]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r24,r25,r26]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r24,r25]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossFour68,r24,r25]
 ·linarith only[n0,n3,p9,p10,p14,p15,p17,base.short39,r24,r25,r26]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r24,r25,mx1]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op3,r24,r25,d0]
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,op3,r28,r29]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,r30]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,op3,r28,r29,r31]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r28,r31]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r28,r31]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,r31]
 ·linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,s,op3,r28,r31]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,r28,r29]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r28,r29,mx0]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op2,r28,r29,d0]
theorem uCdx {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r33:22*0+14*0≤7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*0+14*0≤7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096≤yDegree x)
 (r36:35*0+22*0≤11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*0+22*0≤11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*0+304*0≤152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*0+33*0≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r33 r34 r35 r36 r37 r38 r39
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
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r33,r35,r37]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r35,r36]
 ·linarith only[base.hz,n0,n3,p9,p10,p14,p15,p17,gate.cross13,r33,r35,r38]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r33,r36,mx1]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,gate.cross15,r33,r35,r38,d0]
theorem uCdy {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r40:32≤yDegree x)
 (r41:0≤7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*0+40*0≤20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r40 r41 r42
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,gate.crossEven73,r40,r41]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r40,r41,r42]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,r42]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,gate.crossFour68,r41,r42]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r41,r42]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.wr72,r41,mx0]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,op3,r41,d0]
theorem uCeK {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r0:14*db+13*(2*dt+du)≤3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash)
 (r1:yDegree x=1024)
 (r2:169*db+106*(2*dt+du)≤53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+ 63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*db+104*(2*dt+du)≤52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+ 92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*db+33*(2*dt+du)≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4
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
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r1,r3,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r1,r2,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.sn,mv.ha,bound,cover,r0,r1,r2,jn,ln,gm,target,d0]
  ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,fit.spread,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,cover,r0,r1,r2,lm,gn,target]
theorem uCeL {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r5:41*db+26*(2*dt+du)≤13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)≤14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64≤yDegree x)
 (r8:76*db+47*(2*dt+du)≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*db+62*(2*dt+du)≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r11:16*db+10*(2*dt+du)≤5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r12:96*db+60*(2*dt+du)≤30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r5 r6 r7 r8 r9 r10 r11 r12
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
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r7,r8,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r7,r8,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r7,r8,r11,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,p9,p10,p14,p15,p17,mv.dn,mv.sn,mv.hb,mv.floor71,mv.roof.lk,bound,cover,r10,r11,r12,jn,ln,gm,target,d5]
  ·linarith only[base.hz,n0,n3,p9,p10,p14,p15,p17,odd,gate.crossFour68,fit.range,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r6,jn]
theorem uCeM {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r5:41*db+26*(2*dt+du)≤13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)≤14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64≤yDegree x)
 (r8:76*db+47*(2*dt+du)≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*db+62*(2*dt+du)≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r13:441*db+285*(2*dt+du)≤135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r5 r6 r7 r8 r9 r10 r13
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
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,base.short39,mv.dn,mv.tn,mv.un,cover,r7,r13,d0]
  ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,fit.den,mv.dn,mv.tn,mv.un,mv.bn,cover,r7,r13,d0]
  ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,base.short39,fit.den,mv.dn,mv.tn,mv.un,cover,r7,r13,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n3,p8,p9,p11,p14,p15,p17,gate.short41b,mv.dn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,cover,r7,r13,jn,lm,gn,target,d1]
  ·linarith only[base.hz,n0,p14,p15,fit.low,fit.den,fit.area,fit.range,fit.spread,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.lk,cover,r7,r13,lm,gn,target]
theorem uCeN {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r14:16*db+16*(2*dt+du)≤3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256≤yDegree x)
 (r16:83*db+52*(2*dt+du)≤26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2))
 (r17:182*db+114*(2*dt+du)≤57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2))
 (r18:62*db+40*(2*dt+du)≤19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r14 r15 r16 r17 r18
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
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,mv.dn,mv.tn,mv.un,cover,r14,r15,r16,d0]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,odd,base.short39,mv.dn,mv.tn,mv.un,cover,r14,r16,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.sn,mv.ha,bound,cover,r14,r15,r16,r18,jn,ln,gm,target,d0]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,r15,r16,lm,gn,target]
theorem uCeO {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r19:512≤yDegree x)
 (r20:67*db+42*(2*dt+du)≤21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3))
 (r21:265*db+166*(2*dt+du)≤83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3))
 (r22:39*db+39*(2*dt+du)≤7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r19 r20 r21 r22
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
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,odd,fit.volume,mv.dn,mv.tn,mv.un,cover,r20,r22,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r19,r20,r22,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r19,r21,r22,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,op3,gate.short41b,mv.dn,mv.un,mv.sn,mv.ha,cover,r19,r21,r22,jn,lm,target,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.wr72,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r20,jn]
theorem uCeP {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r23:16*db+16*(2*dt+du)≤3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash)
 (r24:2048≤yDegree x)
 (r25:51*db+32*(2*dt+du)≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4))
 (r26:1470*db+922*(2*dt+du)≤461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4))
 (r27:78*db+53*(2*dt+du)≤23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r23 r24 r25 r26 r27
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
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,mv.dn,mv.tn,mv.un,r24,r25]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r23,r24,r25,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r24,r26,r27,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.sn,mv.ha,bound,cover,r23,r24,r25,r27,jn,ln,gm,target,d5]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r24,r25,jn]
theorem uCeQ {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r28:2048≤yDegree x)
 (r29:51*db+32*(2*dt+du)≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r30:41*db+26*(2*dt+du)≤13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (r31:22322*db+14000*(2*dt+du)≤7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r32:46*db+33*(2*dt+du)≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r28,r29]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,r28,r29]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r28,r29,r31]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r28,r29,r31,r32,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r28,r29,r31,r32,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[base.hz,n0,n1,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,cover,r28,r29,r31,r32,jn,lm,target,d0]
  ·linarith only[base.hz,n0,n3,p8,p11,p14,p15,p17,fit.den,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,cover,r28,r29,r32,lm,gn,target]
theorem uCeR {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r33:22*db+14*(2*dt+du)≤7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*db+14*(2*dt+du)≤7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096≤yDegree x)
 (r36:35*db+22*(2*dt+du)≤11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*db+22*(2*dt+du)≤11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*db+304*(2*dt+du)≤152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*db+33*(2*dt+du)≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r33 r34 r35 r36 r37 r38 r39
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
 ·linarith only[base.hz,n0,n1,n3,p8,p11,p14,p15,p17,gate.crossFour73,fit.den,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,r33,r35]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,mv.dn,mv.tn,mv.un,r33,r35]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r35,r36,r37,r39,d0]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r35,r36,r39,d0]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,fit.low,fit.high,mv.dn,mv.tn,mv.un,cover,r35,r38,r39,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[p8,p9,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,cover,r35,r36,r37,r38,r39,jn,lm,gn,target,d0]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,cover,r35,r36,r37,r39,jn]
theorem uCeS {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r40:32≤yDegree x)
 (r41:0≤7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*db+40*(2*dt+du)≤20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r40 r41 r42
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
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r42,d0]
  ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,fit.den,mv.bn,r40,r41,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[n0,n1,n3,p8,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.hm,mv.floor71,r42,lm,gn,target,d1]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.floor71,r42,jn]
theorem uBSD {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:uwU x z 0 0 0 cash) : FitsBare69 x z := by
 rcases pay with ⟨r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨r11,r12⟩|r13⟩⟩|⟨r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨⟨r19,r20,r21⟩,r22⟩|⟨r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨⟨r28,r29,r30,r31⟩,r32⟩|⟨r33,r34,⟨⟨r35,r36,r37,r38⟩,r39⟩⟩|⟨r40,r41,r42⟩
 ·exact uCdq base gate (cash:=cash) r0 r1 r2 r3 r4
 ·exact uCdr base gate (cash:=cash) r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCds base gate (cash:=cash) r5 r6 r7 r8 r9 r10 r13
 ·exact uCdt base gate (cash:=cash) r14 r15 r16 r17 r18
 ·exact uCdu base gate (cash:=cash) r19 r20 r21 r22
 ·exact uCdv base gate (cash:=cash) r23 r24 r25 r26 r27
 ·exact uCdw base gate (cash:=cash) r28 r29 r30 r31 r32
 ·exact uCdx base gate (cash:=cash) r33 r34 r35 r36 r37 r38 r39
 ·exact uCdy base gate (cash:=cash) r40 r41 r42
theorem uBSH {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:uwU x z db (2*dt+du) dt cash) (cover:cash≤back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with ⟨r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨r11,r12⟩|r13⟩⟩|⟨r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨⟨r19,r20,r21⟩,r22⟩|⟨r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨⟨r28,r29,r30,r31⟩,r32⟩|⟨r33,r34,⟨⟨r35,r36,r37,r38⟩,r39⟩⟩|⟨r40,r41,r42⟩
 ·exact uCeK gate fit mv bound cover r0 r1 r2 r3 r4
 ·exact uCeL gate fit mv bound cover r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCeM gate fit mv bound cover r5 r6 r7 r8 r9 r10 r13
 ·exact uCeN gate fit mv bound cover r14 r15 r16 r17 r18
 ·exact uCeO gate fit mv bound cover r19 r20 r21 r22
 ·exact uCeP gate fit mv bound cover r23 r24 r25 r26 r27
 ·exact uCeQ gate fit mv bound cover r28 r29 r30 r31 r32
 ·exact uCeR gate fit mv bound cover r33 r34 r35 r36 r37 r38 r39
 ·exact uCeS gate fit mv bound cover r40 r41 r42
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uB8z {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:up6 x 0 0 cash) : FitsBare69 x z := by
 rcases pay with ⟨r0,⟨r1,r2⟩⟩|⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩|⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩|⟨r20,r21,r22,r23,r24⟩|⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩|⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩|⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩|⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩|⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩|⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩|⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩|⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩|⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩|⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩|⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩|⟨r115,⟨r116,r117,r118,r119,r120⟩⟩
 ·exact uCda base gate (cash:=cash) r0 r1 r2
 ·exact uCdb base gate (cash:=cash) r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCdi base gate (cash:=cash) r13 r14 r15 r16 r17 r18 r19
 ·exact uCdj base gate (cash:=cash) r20 r21 r22 r23 r24
 ·exact uCdk base gate (cash:=cash) r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCdl base gate (cash:=cash) r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCdm base gate (cash:=cash) r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCdn base gate (cash:=cash) r53 r54 r55 r56 r57 r58
 ·exact uCdo base gate (cash:=cash) r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact uCdp base gate (cash:=cash) r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCdc base gate (cash:=cash) r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact uCdd base gate (cash:=cash) r88 r89 r90 r91 r92 r93
 ·exact uCde base gate (cash:=cash) r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact uCdf base gate (cash:=cash) r103 r104 r105 r106 r107 r108
 ·exact uCdg base gate (cash:=cash) r109 r110 r111 r112 r113 r114
 ·exact uCdh base gate (cash:=cash) r115 r116 r117 r118 r119 r120
theorem uB9J {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (pay:up6 x db (2*dt+du) cash) (cover:cash≤back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with ⟨r0,⟨r1,r2⟩⟩|⟨⟨r3,r4,r5⟩,⟨r6,r7,r8,r9,r10,r11,r12⟩⟩|⟨⟨r13,r14,r15⟩,⟨r16,r17,r18,r19⟩⟩|⟨r20,r21,r22,r23,r24⟩|⟨⟨r25,r26⟩,⟨r27,r28,r29,r30,r31,r32⟩⟩|⟨r33,⟨r34,r35,⟨r36,r37,r38,r39,r40,r41⟩⟩⟩|⟨r42,⟨r43,r44,⟨⟨r45,r46,r47,r48,r49,r50,r51⟩,r52⟩⟩⟩|⟨r53,⟨r54,⟨⟨r55,r56,r57⟩,r58⟩⟩⟩|⟨r59,⟨r60,r61,⟨⟨r62,r63,r64,r65,r66,r67,r68⟩,r69⟩⟩⟩|⟨r70,⟨⟨r71,r72,r73,r74,r75,r76⟩,r77⟩⟩|⟨⟨r78,r79⟩,⟨r80,r81,⟨⟨r82,r83,r84,r85,r86⟩,r87⟩⟩⟩|⟨r88,⟨r89,⟨⟨r90,r91,r92⟩,r93⟩⟩⟩|⟨r94,⟨r95,⟨⟨r96,r97,r98,r99,r100,r101⟩,r102⟩⟩⟩|⟨r103,⟨⟨r104,r105,r106,r107⟩,r108⟩⟩|⟨r109,⟨⟨r110,r111,r112,r113⟩,r114⟩⟩|⟨r115,⟨r116,r117,r118,r119,r120⟩⟩
 ·exact uCd4 gate fit mv bound cover r0 r1 r2
 ·exact uCd5 gate fit mv bound cover r3 r4 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact uCeC gate fit mv bound cover r13 r14 r15 r16 r17 r18 r19
 ·exact uCeD gate fit mv bound cover r20 r21 r22 r23 r24
 ·exact uCeE gate fit mv bound cover r25 r26 r27 r28 r29 r30 r31 r32
 ·exact uCeF gate fit mv bound cover r33 r34 r35 r36 r37 r38 r39 r40 r41
 ·exact uCeG gate fit mv bound cover r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 ·exact uCeH gate fit mv bound cover r53 r54 r55 r56 r57 r58
 ·exact uCeI gate fit mv bound cover r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 ·exact uCeJ gate fit mv bound cover r70 r71 r72 r73 r74 r75 r76 r77
 ·exact uCd6 gate fit mv bound cover r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 ·exact uCd7 gate fit mv bound cover r88 r89 r90 r91 r92 r93
 ·exact uCd8 gate fit mv bound cover r94 r95 r96 r97 r98 r99 r100 r101 r102
 ·exact uCd9 gate fit mv bound cover r103 r104 r105 r106 r107 r108
 ·exact uCeA gate fit mv bound cover r109 r110 r111 r112 r113 r114
 ·exact uCeB gate fit mv bound cover r115 r116 r117 r118 r119 r120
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
  (short39:1000*x 1+1300*(2*x 4+x 5)≤316483000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319855000+1145*x 6)
  (cc:x 11-x 13-x 1+7/2-x 12/2≤0)
  (direct:directObjective x z < 296879) (lead:leadingObjective x z < 299277) (even:uhL x z < 291484)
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
 unfold uqt at e8gate
 have qtop:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 5)+320*x 1≤450000000) ∨ ¬(0≤-76264894-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6) ∨ 1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<316450000000:=by
  have g:=e8gate.2.2.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qsharp:¬(x 20+x 5≤80000) ∨ ¬(0≤831166426-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨ 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<288880000000:=by
  have g:=e8gate.2.2.2
  by_contra! hh
  exact (not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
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
  | uAE5 r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,cc,extra65.cross3,extra65.crossFour73,r0,r1,r2]
  | uAE4 r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,s,extra65.cross3,extra65.crossFour68,r1,r2]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | a0
    ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,s,extra65.cross3,r2,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,p17,extra65.wr72,r1,r2,a0]
    ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,s,cc,extra65.wr72,extra65.crossPlus73,r1,r2,a0]
  | f3log73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,hz,short39,cc,extra65.cross3,r0]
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
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,hz,even,cc,r0]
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
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,extra65.cross15,a0]
  | hPayNon73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,r0]
  | hPayNo73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,short39,r0]
  | hPayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,r0]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,s,extra65.short41b,r0]
  | uAQG cut74 r1 =>
    unfold qDegree at cut74 r1
    unfold uDegree at cut74 r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a1⟩
    linarith only[n0,p8,p9,p10,p11,p14,p15,p17,s,short39,r1,a0,a1]
  | uAQF cut74 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a1|a1,a2|a2⟩
    ·linarith only[n0,n1,p8,p9,p10,p11,p15,p17,s,extra65.highPeak72,extra65.crossPlus73,e8gate.2.1,r1,a0,a1]
    ·linarith only[n0,n1,p8,p9,p10,p11,p15,p17,s,extra65.highPeak72,extra65.crossPlus73,e8gate.2.1,r1,a0,a1]
    ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,s,cc,extra65.highPeak72,extra65.crossPlus73,e8gate.2.1,r1,a1,a2]
    ·linarith only[p8,p11,a2]
  | u3lo63 cut74 j8 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1⟩ | a0
    ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.highPeak72,extra65.short63,extra65.crossPlus73,a0,a1]
    ·rcases r4 with g0 | g0 | g0 | g0
     ·linarith only[n1,p8,p9,p10,p11,p14,p15,p17,s,extra65.wr72,r2,r5,a0,g0]
     ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,s,cc,extra65.wr72,r2,r5,g0]
     ·linarith only[n0,p9,p10,p11,p13,p15,p16,p17,s,cc,extra65.wr72,extra65.highPeak72,r2,r5,a0,g0]
     ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,s,cc,extra65.wr72,r5,a0,g0]
  | u3hi63 r0 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at r0 r1
    linarith only[n0,p8,p9,p10,p11,p14,p15,p17,extra65.highPeak72,r0,r1]
  | e8lo63 cut74 r1 r2 r3 r4 r5 r6 r7 =>
    unfold qDegree at cut74 r1 r2 r3 r4 r5
    unfold uDegree at cut74 r1 r2 r3 r4 r5
    unfold yDegree at cut74 r1 r2 r3 r4 r5
    rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|⟨⟨a1,a2⟩,⟨a3,a4⟩⟩⟩
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,odd,cc,extra65.short63,extra65.crossPlus73,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,p17,cc,extra65.wr72,e8gate.1,r1,a0,a1]
    ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,extra65.cross3,extra65.cross22,r1,a0,a1]
    ·rcases qtop with g0 | g0 | g0 | g0
     ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,hz,cc,extra65.crossEven73,e8gate.1,r1,g0]
     ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,odd,s,direct,cc,e8gate.1,r1,g0]
     ·linarith only[n0,n3,p9,p10,p11,p13,p15,p16,p17,odd,hz,cc,e8gate.1,r1,r2,r7,a3,a4,g0]
     ·rcases qsharp with g1 | g1 | g1
      ·linarith only[n0,n3,p9,p10,p11,p13,p14,p15,p16,p17,hz,cc,extra65.crossEven73,e8gate.1,r1,g1]
      ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,odd,cc,extra65.crossFour73,e8gate.1,r5,r7,a1,a2,g0,g1]
      ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,p17,odd,hz,cc,extra65.crossFour73,r5,r7,a1,a2,g0,g1]
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p13,p14,p15,p16,odd,s,short39,even,cc,r0]
private theorem uCB1 {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤316483000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319855000+1145*x 6)
  (c:terminalSmall.umR x) (p:terminalSmall.utU x)
  (bb:4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11≤0)
  (direct:directObjective x z < 296879) (lead:leadingObjective x z < 299277) (even:uhL x z < 291484)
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
 have qtop:¬(x 20+x 5≤51000) ∨ ¬(7296*(x 20+x 5)+320*x 1≤450000000) ∨ ¬(0≤-76264894-x 1+7296*(x 20+x 22)+320*x 25-756*x 4-756*x 5+5504*x 6) ∨ 1000000*x 1+2561511*x 4+1280670*x 5-1201544*x 6+258500*x 20+182000*x 22+330000*x 24+60000*x 25<316450000000:=by
  have g:=e8gate.2.2.1
  by_contra! hh
  exact (not_lt_of_ge hh.2.2.2) (g hh.1 hh.2.1 hh.2.2.1)
 have qsharp:¬(x 20+x 5≤80000) ∨ ¬(0≤831166426-x 1-2820*z+2702*x 20-2576*x 4-2576*x 5+10540*x 6) ∨ 1000000*x 1+2349896*x 4+1174828*x 5-1187785*x 6-85475*z+156100*x 20<288880000000:=by
  have g:=e8gate.2.2.2
  by_contra! hh
  exact (not_lt_of_ge hh.2.2) (g hh.1 hh.2.1)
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
  | uAE5 r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    linarith only[n0,n1,n3,p8,p9,p10,p13,p15,p17,bb,extra65.cross3,extra65.crossFour73,r1,r2]
  | uAE4 r0 r1 r2 =>
    unfold qDegree at r2
    unfold uDegree at r2
    unfold yDegree at r0 r1 r2
    linarith only[n0,n1,n3,p8,p9,p11,p12,p13,p16,c,p,bb,extra65.cross3,extra65.cross22,r1,r2]
  | uAE3 cut74 r1 r2 r3 =>
    unfold qDegree at cut74 r3
    unfold uDegree at cut74 r3
    unfold yDegree at cut74 r1 r2 r3
    rcases cut74 with a0 | a0 | a0
    ·linarith only[n0,n1,n3,p9,p11,p12,p13,p16,s,c,p,bb,extra65.crossFour68,r1,r2,a0]
    ·linarith only[n0,n1,n3,p9,p10,p11,p13,p15,p16,c,p,bb,extra65.short41b,r1,r2,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p16,c,p,bb,extra65.short41b,extra65.crossFour68,r2,a0]
  | f3log73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,s,short39,c,bb,r0]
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
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,hz,even,c,r0]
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
    linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,c,extra65.short41b,extra65.cross15,a0]
  | hPayNon73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p8,p9,p10,p11,p12,p13,p14,p15,p16,c,extra65.short41b,r0]
  | hPayNo73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,short39,r0]
  | hPayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,extra65.short41b,r0]
  | z5PayYes73 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,s,extra65.short41b,r0]
  | uAQG cut74 r1 =>
    unfold qDegree at cut74 r1
    unfold uDegree at cut74 r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a1⟩
    linarith only[n0,n1,p8,p9,p11,p12,p13,p16,odd,s,c,p,extra65.wr72,r1,a0]
  | uAQF cut74 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at cut74 r1
    rcases cut74 with ⟨a0,a1|a1,a2|a2⟩
    ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,s,hz,c,p,extra65.short63,e8gate.1,r1,a0]
    ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,s,hz,c,p,extra65.short63,e8gate.1,r1,a0]
    ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,s,hz,c,p,extra65.short63,e8gate.1,r1,a0]
    ·linarith only[n0,n1,p9,p10,p11,p13,p14,p15,p16,p17,s,hz,c,p,extra65.short63,e8gate.1,r1,a0]
  | u3lo63 cut74 j8 r2 r3 r4 r5 =>
    unfold qDegree at cut74 r5
    unfold uDegree at cut74 r5
    unfold yDegree at cut74 r2 r3 r4 r5
    rcases cut74 with ⟨a0,a1⟩ | a0
    ·linarith only[n0,n1,p8,p9,p10,p11,p12,p13,p15,p16,even,c,p,extra65.highPeak72,extra65.short63,r2,r5,a0]
    ·linarith only[n0,n1,p9,p10,p11,p12,p13,p14,p15,p16,s,hz,c,p,extra65.cross22,r2,r5,a0]
  | u3hi63 r0 r1 =>
    unfold qDegree at r1
    unfold uDegree at r1
    unfold yDegree at r0 r1
    linarith only[n0,n1,p8,p9,p10,p11,p12,p13,p15,p16,s,short39,c,p,r0,r1]
  | e8lo63 cut74 r1 r2 r3 r4 r5 r6 r7 =>
    unfold qDegree at cut74 r1 r2 r3 r4 r5
    unfold uDegree at cut74 r1 r2 r3 r4 r5
    unfold yDegree at cut74 r1 r2 r3 r4 r5
    rcases cut74 with a0 | ⟨a0,a1⟩ | ⟨a0,a1|⟨⟨a1,a2⟩,⟨a3,a4⟩⟩⟩
    ·linarith only[n0,n1,n3,p9,p11,p12,p13,p14,p16,p17,odd,hz,c,bb,extra65.cross15,a0]
    ·linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,hz,c,e8gate.1,e8gate.2.1,a0,a1]
    ·linarith only[n0,n1,p8,p9,p13,p14,p15,p17,s,bb,extra65.short41b,extra65.crossFour68,r1,a0,a1]
    ·rcases qtop with g0 | g0 | g0 | g0
     ·linarith only[n0,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,hz,c,extra65.crossEven73,e8gate.1,r1,g0]
     ·linarith only[n0,n3,p9,p10,p11,p12,p13,p14,p15,p16,odd,s,direct,c,p,e8gate.1,r1,g0]
     ·linarith only[n0,n3,p9,p11,p12,p13,p16,p17,odd,hz,c,bb,e8gate.1,r1,r2,r7,a3,a4,g0]
     ·rcases qsharp with g1 | g1 | g1
      ·linarith only[n0,n3,p9,p10,p11,p12,p13,p14,p15,p16,p17,s,direct,c,bb,e8gate.1,r1,g1]
      ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p15,p16,c,p,bb,extra65.crossFour73,e8gate.1,r5,r7,a1,a2,g0,g1]
      ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p15,p16,hz,c,p,bb,extra65.crossFour73,r5,r7,a1,a2,g0,g1]
  | d8 r0 =>
    unfold qDegree at r0
    unfold uDegree at r0
    unfold yDegree at r0
    linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p14,p15,p16,s,hz,direct,c,bb,r0]

theorem uCBz {x:ℕ → ℚ} {z:ℚ} (row:DegreeRows x)
  (hz:z≤x 8)
  (short39:1000*x 1+1300*(2*x 4+x 5)≤316483000+1197*x 6)
  (tight42:1000*x 1+1317*(x 4+x 5)≤319855000+1145*x 6)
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
end
