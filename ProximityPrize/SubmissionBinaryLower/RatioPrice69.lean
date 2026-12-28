import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 10500000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem jx8 {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*0+62*0-49*0<=38*(x 10/2)+24*x_C x-10*xKB x-6*(x_B x-x 14)-32*x_B x+75*(x 4+x 5)-75*x 6):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r6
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r6]
theorem jxb {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0<=359*(x 10/2)+122*x_C x-43*xKB x-68*(x_B x-x 14)-219*x_B x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0<=24*(x 10/2)+18*x_C x-8*xKB x-3*(x_B x-x 14)-23*x_B x+72*(x 4+x 5)-36*x 6):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r7 r8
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
 exfalso;linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r0,r1,r2,r8]
theorem jxc {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0<=359*(x 10/2)+122*x_C x-43*xKB x-68*(x_B x-x 14)-219*x_B x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*0+16*0-32*0<=9*(x 10/2)+7*x_C x-2*xKB x-2*(x_B x-x 14)-9*x_B x+17*(x 4+x 5)-22*x 6+2*x 9):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r7 r9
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r1,r9]
theorem jxe {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0<=359*(x 10/2)+122*x_C x-43*xKB x-68*(x_B x-x 14)-219*x_B x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*0+985*0-24*0<=522*(x 10/2)+463*x_C x-140*xKB x-169*(x_B x-x 14)-422*x_B x+1219*(x 4+x 5)-1198*x 6+ 264*(x 16-(x 17-x 19)/2-1)+2229*(8+xKB x/128+(x 18-x 19)/32))
 (r11:0<=404727301*(x 10/2)+499273259*x_C x-195546093*xKB x-247612123*(x_B x-x 14)-221406073*x_B x+38084854*(0)+1000000003*(x 4+x 5)-18302499*x 5-934839091*x 6+1000000003*(8+xKB x/128+(x 18-x 19)/32)+366642438*(0)-132821148*x 9):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r7 r10 r11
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
 exfalso;linarith only[n0,n1,n3,p9,p10,p14,p15,p17,s,gate.short41b,r0,r11]
theorem jyb {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0<=359*(x 10/2)+122*x_C x-43*xKB x-68*(x_B x-x 14)-219*x_B x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r12:404*0+316*0-632*0<=157*(x 10/2)+159*x_C x-2*xKB x+69*(x_B x-x 14)-298*x_B x+88*(x 4+x 5)):FitsBare69 x z:=by
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r7 r12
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
 exfalso;linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.short41b,r1,r12]
theorem jyc {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*db+62*(2*dt+du)-49*dt<=38*(x 10/2)+24*x_C x-10*xKB x-6*(x_B x-x 14)-32*x_B x+75*(x 4+x 5)-75*x 6):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r6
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.dn,mv.tn,mv.un,r6]
theorem jBo {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt<=359*(x 10/2)+122*x_C x-43*xKB x-68*(x_B x-x 14)-219*x_B x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0<=24*(x 10/2)+18*x_C x-8*xKB x-3*(x_B x-x 14)-23*x_B x+72*(x 4+x 5)-36*x 6):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r7 r8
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
 exfalso;linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,fit.volume,mv.dn,mv.tn,mv.un,r0,r2,r8]
theorem jBu {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt<=359*(x 10/2)+122*x_C x-43*xKB x-68*(x_B x-x 14)-219*x_B x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*db+16*(2*dt+du)-32*dt<=9*(x 10/2)+7*x_C x-2*xKB x-2*(x_B x-x 14)-9*x_B x+17*(x 4+x 5)-22*x 6+2*x 9):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r7 r9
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.extra534,fit.volume,mv.dn,mv.un,r9]
theorem jBv {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt<=359*(x 10/2)+122*x_C x-43*xKB x-68*(x_B x-x 14)-219*x_B x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*db+985*(2*dt+du)-24*dt<=522*(x 10/2)+463*x_C x-140*xKB x-169*(x_B x-x 14)-422*x_B x+1219*(x 4+x 5)-1198*x 6+ 264*(x 16-(x 17-x 19)/2-1)+2229*(8+xKB x/128+(x 18-x 19)/32))
 (r11:0<=404727301*(x 10/2)+499273259*x_C x-195546093*xKB x-247612123*(x_B x-x 14)-221406073*x_B x+38084854*(0)+1000000003*(x 4+x 5)-18302499*x 5-934839091*x 6+1000000003*(8+xKB x/128+(x 18-x 19)/32)+366642438*(0)-132821148*x 9):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r7 r10 r11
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
 exfalso;linarith only[n0,n1,n3,p8,p9,p10,p12,p13,p14,p15,p17,s,gate.extra534,mv.dn,mv.tn,mv.un,r10,r11]
theorem jBw {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*x_C x-115*xKB x-128*(x_B x-x 14)-311*x_B x+ 900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*x_C x-1226*xKB x-813*(x_B x-x 14)-887*x_B x+ 6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*x_C x-455*xKB x-514*(x_B x-x 14)-1272*x_B x+ 6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*x_C x-751*xKB x-847*(x_B x-x 14)-2088*x_B x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*x_C x-2114*xKB x-1311*(x_B x-x 14)-1064*x_B x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+x_C x-xKB x-(x_B x-x 14)-2*x_B x+ 12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt<=359*(x 10/2)+122*x_C x-43*xKB x-68*(x_B x-x 14)-219*x_B x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r12:404*db+316*(2*dt+du)-632*dt<=157*(x 10/2)+159*x_C x-2*xKB x+69*(x_B x-x 14)-298*x_B x+88*(x 4+x 5)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[x_B,x_C,xKB] at r0 r1 r2 r3 r4 r5 r7 r12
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
 exfalso;linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.extra533,fit.high,fit.volume,mv.dn,mv.tn,mv.un,r0,r12]
theorem uBSb {x:ℕ->ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 (pay:K7y x z 0 0 0):FitsBare69 x z:=by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|r9|⟨r10,r11⟩|r12⟩⟩
 ·exact jx8 base gate r0 r1 r2 r3 r4 r5 r6
 ·exact jxb base gate r0 r1 r2 r3 r4 r5 r7 r8
 ·exact jxc base gate r0 r1 r2 r3 r4 r5 r7 r9
 ·exact jxe base gate r0 r1 r2 r3 r4 r5 r7 r10 r11
 ·exact jyb base gate r0 r1 r2 r3 r4 r5 r7 r12
theorem uBSc {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du<=db)
 (pay:K7y x z db (2*dt+du) dt) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|r9|⟨r10,r11⟩|r12⟩⟩
 ·exact jyc gate fit mv bound r0 r1 r2 r3 r4 r5 r6
 ·exact jBo gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r8
 ·exact jBu gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r9
 ·exact jBv gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r10 r11
 ·exact jBw gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r12
end ProximityPrize.SubmissionBinaryLower.T60
