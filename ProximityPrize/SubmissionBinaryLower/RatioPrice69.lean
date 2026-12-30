import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdz {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0 <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*0+62*0-49*0 <= 38*(x 10/2)+24*uDegree x-10*yDegree x-6*(qDegree x-x 14)-32*qDegree x+75*(x 4+x 5)-75*x 6) : FitsBare69 x z := by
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,base.short39,base.tight42,r0,r1,r2,r3,r4,r6]
theorem uCd0 {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0 <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 <= 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0 <= 24*(x 10/2)+18*uDegree x-8*yDegree x-3*(qDegree x-x 14)-23*qDegree x+72*(x 4+x 5)-12*x 5-36*x 6) : FitsBare69 x z := by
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,base.short39,base.tight42,r0,r1,r2,r3,r4,r7,r8]
theorem uCd1 {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0 <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 <= 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*0+16*0-32*0<=9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9)
 (rlog:0<=7*(x 10/2)+7*uDegree x-6*yDegree x-3*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)-8*x 5-20*x 6+3*x 9+35*((x 18-x 19)/2))
 (rlog78:0<=64*(x 10/2)+100*uDegree x-163*yDegree x-68*(qDegree x-x 14)-60*qDegree x+600*(x 4+x 5)-399*x 5-457*x 6+65*x 9+500*((x 18-x 19)/2)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r9 rlog rlog78
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 exfalso
 linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,r0,r1,r2,r3,r4,r7,r9,rlog,rlog78]
theorem uCd2 {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0 <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 <= 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*0+985*0-24*0<=522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+ 264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32))
 (new280:0<=7*(x 10/2)+14*uDegree x-7*yDegree x-16*(qDegree x-x 14)-6*qDegree x+32*(x 4+x 5)+22*x 5-32*x 6+5*(x 16-(x 17-x 19)/2-1)+196*(8+yDegree x/128+(x 18-x 19)/32)+13*((x 18-x 19)/2)+13*(2*uDegree x-x 9))
 (r11:0<=201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23)
 (fr176:0<=19*(x 10/2)+37*uDegree x-26*yDegree x-17*(qDegree x-x 14)-15*qDegree x+58*(x 4+x 5)+1*x 5-84*x 6+11*(x 16-(x 17-x 19)/2-1)+126*(8+yDegree x/128+(x 18-x 19)/32)-10*((x 18-x 19)/2))
 (r12:0<=341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2))
 (new121:0<=54*(x 10/2)+19*uDegree x-19*yDegree x-16*(qDegree x-x 14)-27*qDegree x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+yDegree x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2))
 (fmid78:0<=14*(x 10/2)+20*uDegree x-18*yDegree x-27*(qDegree x-x 14)-7*qDegree x+120*(x 4+x 5)-99*x 5-41*x 6+(x 16-(x 17-x 19)/2-1)+232*(8+yDegree x/128+(x 18-x 19)/32)+((x 18-x 19)/2)+20*(2*uDegree x-x 9)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121 fr176 fmid78
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 exfalso
 rcases uAAX base.row with cc|⟨cc,pp,bb⟩
 . linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,r0,r1,r2,r3,r4,r7,r10,new280,fr176,r12,fmid78,cc]
 . unfold terminalSmall.umR at cc; unfold terminalSmall.utU at pp
   linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,r0,r1,r2,r3,r4,r7,r10,new280,fr176,r12,fmid78,cc,pp,bb]
theorem uCd3 {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0 <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0 <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0 <= 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r13:404*0+316*0-632*0<=157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)) : FitsBare69 x z := by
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
theorem uCeT {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du) <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*db+62*(2*dt+du)-49*dt <= 38*(x 10/2)+24*uDegree x-10*yDegree x-6*(qDegree x-x 14)-32*qDegree x+75*(x 4+x 5)-75*x 6) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,base.short39,base.tight42,mv.dn,mv.tn,mv.un,bound,r0,r1,r2,r3,r4,r6]
theorem uCeU {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du) <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt <= 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0 <= 24*(x 10/2)+18*uDegree x-8*yDegree x-3*(qDegree x-x 14)-23*qDegree x+72*(x 4+x 5)-12*x 5-36*x 6) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,base.short39,base.tight42,mv.dn,mv.tn,mv.un,bound,r0,r1,r2,r3,r4,r7,r8]
theorem uCeV {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du) <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt <= 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*db+16*(2*dt+du)-32*dt<=9*(x 10/2)+7*uDegree x-2*yDegree x-2*(qDegree x-x 14)-9*qDegree x+17*(x 4+x 5)-22*x 6+2*x 9)
 (rlog:0<=7*(x 10/2)+7*uDegree x-6*yDegree x-3*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)-8*x 5-20*x 6+3*x 9+35*((x 18-x 19)/2))
 (rlog78:0<=64*(x 10/2)+100*uDegree x-163*yDegree x-68*(qDegree x-x 14)-60*qDegree x+600*(x 4+x 5)-399*x 5-457*x 6+65*x 9+500*((x 18-x 19)/2)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r9 rlog rlog78
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 exfalso
 linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,mv.dn,mv.tn,mv.un,bound,r0,r1,r2,r3,r4,r7,r9,rlog,rlog78]
theorem uCeW {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du) <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt <= 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*db+985*(2*dt+du)-24*dt<=522*(x 10/2)+463*uDegree x-140*yDegree x-169*(qDegree x-x 14)-422*qDegree x+1219*(x 4+x 5)-1198*x 6+ 264*(x 16-(x 17-x 19)/2-1)+2229*(8+yDegree x/128+(x 18-x 19)/32))
 (new280:0<=7*(x 10/2)+14*uDegree x-7*yDegree x-16*(qDegree x-x 14)-6*qDegree x+32*(x 4+x 5)+22*x 5-32*x 6+5*(x 16-(x 17-x 19)/2-1)+196*(8+yDegree x/128+(x 18-x 19)/32)+13*((x 18-x 19)/2)+6*db-4*(2*dt+du)-10*dt+13*(2*uDegree x-x 9))
 (r11:0<=201*(x 10/2)+86*uDegree x-85*yDegree x-68*(qDegree x-x 14)-101*qDegree x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))+88*x 23)
 (fr341:0<=318*(x 10/2)+150*uDegree x-31*yDegree x-64*(qDegree x-x 14)-217*qDegree x+601*(x 4+x 5)-172*x 5-900*x 6+32*(x 16-(x 17-x 19)/2-1)+65*(8+yDegree x/128+(x 18-x 19)/32)-2*x 23+19*((x 18-x 19)/2))
 (r12:0<=341*(x 10/2)+661*uDegree x-520*yDegree x-325*(qDegree x-x 14)-241*qDegree x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+yDegree x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2))
 (new121:0<=54*(x 10/2)+19*uDegree x-19*yDegree x-16*(qDegree x-x 14)-27*qDegree x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+yDegree x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2))
 (fmid78:0<=14*(x 10/2)+20*uDegree x-18*yDegree x-27*(qDegree x-x 14)-7*qDegree x+120*(x 4+x 5)-99*x 5-41*x 6+(x 16-(x 17-x 19)/2-1)+232*(8+yDegree x/128+(x 18-x 19)/32)+((x 18-x 19)/2)+20*(2*uDegree x-x 9)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 fr341 r12 new121 fmid78
 obtain ⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at p10
 unfold terminalSmall.uhP at p11;unfold terminalSmall.uhX at p12;unfold terminalSmall.uhh at p13
 unfold terminalSmall.uhY at p14;unfold terminalSmall.uhi at p15;unfold terminalSmall.uhj at p16
 unfold terminalSmall.uhk at p17
 unfold sRow qDegree at s
 exfalso
 rcases mv.roof.cut base.row with cc|⟨cc,pp,bb⟩
 . linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,mv.dn,mv.tn,mv.un,mv.roof.low,bound,r0,r1,r2,r3,r4,r7,r10,new280,r12,fmid78,cc]
 . unfold terminalSmall.umR at cc; unfold terminalSmall.utU at pp
   linarith only[n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,s,gate.short41b,mv.dn,mv.tn,mv.un,mv.roof.low,bound,r0,r1,r2,r3,r4,r7,r10,new280,r12,fmid78,cc,pp,bb]
theorem uCeX {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du) <= 443*(x 10/2)+294*uDegree x-115*yDegree x-128*(qDegree x-x 14)-311*qDegree x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0 <= 1729*(x 10/2)+1271*uDegree x-1226*yDegree x-813*(qDegree x-x 14)-887*qDegree x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0 <= 1828*(x 10/2)+1172*uDegree x-455*yDegree x-514*(qDegree x-x 14)-1272*qDegree x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du) <= 3002*(x 10/2)+1925*uDegree x-751*yDegree x-847*(qDegree x-x 14)-2088*qDegree x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0 <= 2125*(x 10/2)+2119*uDegree x-2114*yDegree x-1311*(qDegree x-x 14)-1064*qDegree x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0 <= 4*(x 10/2)+uDegree x-yDegree x-(qDegree x-x 14)-2*qDegree x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt <= 359*(x 10/2)+122*uDegree x-43*yDegree x-68*(qDegree x-x 14)-219*qDegree x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r13:404*db+316*(2*dt+du)-632*dt<=157*(x 10/2)+159*uDegree x-2*yDegree x+69*(qDegree x-x 14)-298*qDegree x+88*(x 4+x 5)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
theorem uBSb {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:uARB x z 0 0 0) : FitsBare69 x z := by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|⟨r9,rlog,rlog78⟩|⟨⟨r10,new280⟩,⟨r11,r12,new121,fr176,fr341,fmid78⟩⟩|r13⟩⟩
 .exact uCdz base gate r0 r1 r2 r3 r4 r5 r6
 .exact uCd0 base gate r0 r1 r2 r3 r4 r5 r7 (by unfold uADN at r8; exact r8)
 .exact uCd1 base gate r0 r1 r2 r3 r4 r5 r7 r9 rlog rlog78
 .exact uCd2 base gate r0 r1 r2 r3 r4 r5 r7 r10 (by simpa using new280) r11 fr176 r12 new121 fmid78
 .exact uCd3 base gate r0 r1 r2 r3 r4 r5 r7 r13
theorem uBSc {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (pay:uARB x z db (2*dt+du) dt) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|⟨r9,rlog,rlog78⟩|⟨⟨r10,new280⟩,⟨r11,r12,new121,fr176,fr341,fmid78⟩⟩|r13⟩⟩
 .exact uCeT gate fit mv bound r0 r1 r2 r3 r4 r5 r6
 .exact uCeU gate fit mv bound r0 r1 r2 r3 r4 r5 r7 (by unfold uADN at r8; exact r8)
 .exact uCeV gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r9 rlog rlog78
 .exact uCeW gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 fr341 r12 new121 fmid78
 .exact uCeX gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r13
end ProximityPrize.SubmissionBinaryLower.T60
