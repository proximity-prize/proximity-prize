import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdz {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*0+62*0-49*0 ≤ 38*(x 10/2)+24*uDegree x-10*yDegree x-6*(qDegree x-x 14)-32*qDegree x+75*(x 4+x 5)-75*x 6) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r6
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r6]
theorem uCd0 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0 ≤ 24*(x 10/2)+18*uDegree x-8*yDegree x-3*(qDegree x-x 14)-23*qDegree x+72*(x 4+x 5)-36*x 6) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r8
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
 exfalso;linarith only[n0,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r0,r2,r8]
theorem uCd1 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*0+16*0-32*0≤9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r9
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r1,r9]
theorem uCd2 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*0+985*0-24*0≤522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+ 264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32)) (new280:0≤12*(x 10/2)+11*uDegree x-7*yDegree x-13*(qDegree x-x 14)-7*qDegree x+16*(x 4+x 5)+16*x 5-16*x 6+3*(x 16-(x 17-x 19)/2-1)+120*(8+yDegree x/128+(x 18-x 19)/32)+16*((x 18-x 19)/2)+3*0-24*0-14*0+9*(2*uDegree x-x 9))
 (r11:0≤201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23)
 (r12:0≤341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2)) (new121:0≤54*(x 10/2)+19*uDegree x-19*yDegree x-16*(qDegree x-x 14)-27*qDegree x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+yDegree x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121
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
 rcases uAAX base.row with cc|⟨cc,pp,bb⟩
 ·have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
  have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,odd,s,gate.short41b,r0]
  ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,p17,s,gate.wr72,gate.crossPlus73,r2]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross13,r0]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r0,r1,r2]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,op3,r0,r1,r2]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,s,gate.cross13,r0]
  ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p12,p13,p14,p15,p17,s,gate.crossFour73,r10,base.short39,base.tight42,n1,p16,odd,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,r11,r12,new121,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossEven73,gate.crossPlus73,cc]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r0,r1,r2]
  ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossPlus73,r0,r1]
  ·linarith only[n0,n1,n3,p9,p10,p11,p12,p13,p15,p16,p17,gate.short41b,r1,r12,cc]
  ·linarith only[n0,n1,p8,p9,p10,p11,p12,p13,p14,p15,p17,gate.short41b,r1,r4,r11,mx2,base.hz,base.short39,base.tight42,n3,p16,odd,s,op1,op2,op3,r0,r2,r3,r5,r7,r10,r12,new121,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,cc,mx0,mx1,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
  ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r1,r7,d0,base.hz,base.short39,base.tight42,p8,p11,p12,p13,p16,odd,s,op1,op2,op3,r0,r2,r3,r4,r5,r10,r11,r12,new121,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,cc,d1]
 ·unfold terminalSmall.umR at cc;unfold terminalSmall.utU at pp
  have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
  have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,odd,s,gate.short41b,r0]
  ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,p17,s,gate.wr72,gate.crossPlus73,r2]
  ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross13,r0]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,s,gate.wr72,r0,r2]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.crossPlus73,r0,r2]
  ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,op3,r10,pp]
  ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,gate.crossFour68,r10,pp]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,s,gate.wr72,r0,r2]
  ·linarith only[base.hz,n0,n1,p8,p9,p10,p12,p13,p14,p15,p16,p17,op3,r10,cc,pp]
  ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,gate.crossFour73,r10,pp]
  ·linarith only[n0,n1,n3,p9,p10,p14,p15,p16,p17,gate.wr72,r2,r10,pp,mx0,base.hz,base.short39,base.tight42,p8,p11,p12,p13,odd,s,op1,op2,op3,r0,r1,r3,r4,r5,r7,r11,r12,new121,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,cc,bb,mx1,mx2,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
  ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith only[base.hz,n0,p8,p9,p10,p11,p12,p13,p14,p15,p16,op1,gate.highPeak72,r10,cc,pp,d0,base.short39,base.tight42,n1,n3,p17,odd,s,op2,op3,r0,r1,r2,r3,r4,r5,r7,r11,r12,new121,gate.short41b,gate.wr72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,bb,d1]
theorem uCd3 {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 
 (r0:721*0+373*0 ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r13:404*0+316*0-632*0≤157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r13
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
 exfalso;linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.short41b,r1,r13]
theorem uCeT {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*db+62*(2*dt+du)-49*dt ≤ 38*(x 10/2)+24*uDegree x-10*yDegree x-6*(qDegree x-x 14)-32*qDegree x+75*(x 4+x 5)-75*x 6) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r6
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.dn,mv.tn,mv.un,r6]
theorem uCeU {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0 ≤ 24*(x 10/2)+18*uDegree x-8*yDegree x-3*(qDegree x-x 14)-23*qDegree x+72*(x 4+x 5)-36*x 6) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r8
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
 exfalso;linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r0,r1,r2,r8]
theorem uCeV {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*db+16*(2*dt+du)-32*dt≤9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r9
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,fit.volume,mv.dn,mv.un,r9]
theorem uCeW {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*db+985*(2*dt+du)-24*dt≤522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+ 264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32)) (new280:0≤12*(x 10/2)+11*uDegree x-7*yDegree x-13*(qDegree x-x 14)-7*qDegree x+16*(x 4+x 5)+16*x 5-16*x 6+3*(x 16-(x 17-x 19)/2-1)+120*(8+yDegree x/128+(x 18-x 19)/32)+16*((x 18-x 19)/2)+3*db-24*(2*dt+du)-14*dt+9*(2*uDegree x-x 9))
 (r11:0≤201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23)
 (r12:0≤341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2)) (new121:0≤54*(x 10/2)+19*uDegree x-19*yDegree x-16*(qDegree x-x 14)-27*qDegree x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+yDegree x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121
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
 ·linarith only[base.hz,n0,p8,p10,p11,p12,p13,p14,p15,p17,gate.crossEven73,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r10]
 ·linarith only[base.hz,p8,p9,p10,p11,p12,p13,p14,p15,p17,gate.crossEven73,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,r10]
 ·intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,fit.volume,mv.dn,mv.tn,mv.un,r0,r2]
  ·linarith only[n0,n1,p8,p9,p10,p11,p12,p13,p14,p15,p17,s,fit.high,mv.dn,mv.tn,mv.un,mv.bn,r10,d0]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,mv.dn,mv.tn,mv.un,mv.bn,r0,r1,d0,base.hz,base.short39,base.tight42,n3,p12,p13,p16,s,op1,op2,op3,r2,r3,r4,r5,r7,r10,r11,r12,new121,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.floor71,bound,mv.roof.ldeg,dn,tn,un,inz]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[new280,n0,n3,p8,p9,p11,p13,p14,p15,p17,gate.short41b,mv.dn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,mv.roof.ldeg,r0,r4,r10,jn,lm,target,d5,base.hz,base.short39,base.tight42,n1,p10,p12,p16,odd,s,op1,op2,op3,r1,r2,r3,r5,r7,r11,r12,new121,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.tn,mv.si,mv.ht,mv.hm,mv.bn,bound,jt,jm,ln,gn,gm,d0,d1,d2,d3,d4,d6,d7]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.floor71,r0,r1,r2,jn]
theorem uCeX {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 
 (r0:721*db+373*(2*dt+du) ≤ 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 ≤ 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 ≤ 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) ≤ 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 ≤ 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 ≤ 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt ≤ 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r13:404*db+316*(2*dt+du)-632*dt≤157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r13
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
 exfalso;linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.un,r1,r2,r13]
theorem uBSb {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:uARB x z 0 0 0) : FitsBare69 x z := by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|r9|⟨⟨r10,new280⟩,⟨r11,r12,new121⟩⟩|r13⟩⟩
 ·exact uCdz base gate r0 r1 r2 r3 r4 r5 r6
 ·exact uCd0 base gate r0 r1 r2 r3 r4 r5 r7 r8
 ·exact uCd1 base gate r0 r1 r2 r3 r4 r5 r7 r9
 ·exact uCd2 base gate r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121
 ·exact uCd3 base gate r0 r1 r2 r3 r4 r5 r7 r13
theorem uBSc {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 (pay:uARB x z db (2*dt+du) dt) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|r9|⟨⟨r10,new280⟩,⟨r11,r12,new121⟩⟩|r13⟩⟩
 ·exact uCeT gate fit mv bound r0 r1 r2 r3 r4 r5 r6
 ·exact uCeU gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r8
 ·exact uCeV gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r9
 ·exact uCeW gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121
 ·exact uCeX gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r13
end ProximityPrize.SubmissionBinaryLower.T60
