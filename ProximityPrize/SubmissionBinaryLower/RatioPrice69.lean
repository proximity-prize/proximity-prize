import ProximityPrize.SubmissionBinaryLower.RatioBill69
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl jZ BetaKernel.Table
theorem l8Y{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*0+62*0-49*0<=38*(x 10/2)+24*nJ x-10*jH x-6*(kH x-x 14)-32*kH x+75*(x 4+x 5)-75*x 6):aku x z:=by
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r6
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 exfalso;exact False.elim ((by linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,s,gate.short41b,r6,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r0,r1,r2,r3,r4,r5,p12,mI,lH,op1,op2,op3,base.hz]))
private theorem work76_ge(t n m v db dt du ix back j:ℚ):
  let W:=acx t n m v db dt du ix back j
  0<=W ∧ (-3069205040+11110*t+4642*back-255310*n-186901*m-32751*v-415800*db+318472*dt-15752*du+371360*ix-38236*j)<=W ∧ (-1063244160+440*t+9768*back-537240*n-441804*m-43001*v-783200*db+693088*dt-10208*du+781440*ix-31944*j)<=W ∧ (924501760-8840*t+11752*back-646360*n-551356*m-41149*v-904800*db+843232*dt-2912*du+904800*ix-18616*j)<=W ∧ (4352913360-24490*t+14322*back-787710*n-700941*m-34652*v-1047800*db+1041352*dt+10168*du+1047800*ix+6324*j)<=W ∧ (-30687216288+37157*max 0 (m-j)+11363*max 0 v+99039*t+6592*back+30210*n-89872*m-141128*v-132159*db-422369*dt-105632*du-264000*ix+162930*j)<=W ∧ (-60701337813+88697*max 0 (m-j)+49359*max 0 v+189578*t+14884*back+34417*n-274880*m-280145*v-230313*db-851538*dt-204463*du-528000*ix+406046*j)<=W ∧ (-71413689226+111753*max 0 (m-j)+71163*max 0 v+219951*t+18409*back+28149*n-370689*m-330064*v-255807*db-1009639*dt-238362*du-666775*ix+518500*j)<=W ∧ (-84627276169+144353*max 0 (m-j)+105417*max 0 v+255684*t+23263*back+13481*n-515447*m-391907*v-278740*db-1209053*dt-278948*du-867479*ix+680137*j)<=W ∧ (-52592103268+73007*max 0 (m-j)+35972*max 0 v+165851*t+12429*back+36223*n-213620*m-242471*v-207405*db-733720*dt-178281*du-456000*ix+330636*j)<=W ∧ (-79366785852+130780*max 0 (m-j)+90728*max 0 v+241706*t+21258*back+20311*n-454018*m-367248*v-270827*db-1129035*dt-262966*du-783720*ix+612511*j)<=W ∧ (-44423403463+58588*max 0 (m-j)+24938*max 0 v+141373*t+10125*back+35731*n-160765*m-204611*v-181493*db-616502*dt-151499*du-384000*ix+262310*j)<=W ∧ (-2113646640+5510*t+8322*back-457710*n-365541*m-42437*v-687800*db+585352*dt-13832*du+665760*ix-38076*j)<=W ∧ (2855718160-17690*t+13282*back-730510*n-639421*m-37809*v-991800*db+960712*dt+4408*du+991800*ix-4756*j)<=W ∧ (-2786557440+8960*t+6912*back-380160*n-294336*m-40199*v-588800*db+481792*dt-15872*du+552960*ix-40896*j)<=W:=by
 dsimp only;unfold acx
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩<;>simp only[le_max_iff,le_refl,true_or,or_true]
theorem l70{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0<=359*(x 10/2)+122*nJ x-43*jH x-68*(kH x-x 14)-219*kH x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0<=11*(x 10/2)+7*nJ x-3*jH x-(kH x-x 14)-10*kH x+20*(x 4+x 5)-23*x 6)(r81:0<=11*(x 10/2)+9*nJ x-6*jH x-2*(kH x-x 14)-10*kH x+27*(x 4+x 5)-23*x 6+7*x 5):aku x z:=by
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r7 r8 r81
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have fresh81_mm1:=le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
 have fresh81_mm2:=le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
 rcases aOB base.row with cc|⟨cc,pp,bb⟩
 ·refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc]
  ·linarith only[gate.aq6,gate.bsj,r8,n0,p8,p9,kM,p11,kU,kJ,lG,base.hz,r81]
  ·linarith only[gate.aM3,gate.a2c,r8,n0,n1,p8,p9,kM,p11,kU,kJ,lG,base.hz,r81]
  ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,d0,d1]
 ·unfold lZ.umR at cc;unfold lZ.utU at pp
  refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb,mx0,mx1,mx2,fresh81_mm1,fresh81_mm2]
  ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r8,cc,pp,bb,d0,d1]
theorem l71{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0<=359*(x 10/2)+122*nJ x-43*jH x-68*(kH x-x 14)-219*kH x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*0+16*0-32*0<=9*(x 10/2)+7*nJ x-2*jH x-2*(kH x-x 14)-9*kH x+17*(x 4+x 5)-22*x 6+2*x 9)
 (rlog:0<=11*(x 10/2)+9*nJ x-4*jH x-3*(kH x-x 14)-11*kH x+23*(x 4+x 5)-30*x 6+3*x 9):aku x z:=by
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r7 r9 rlog
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have fresh81_mm1:=le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
 have fresh81_mm2:=le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog,mx0,mx1,mx2,fresh81_mm1,fresh81_mm2]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r9,rlog,d0,d1]
theorem l72{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0<=359*(x 10/2)+122*nJ x-43*jH x-68*(kH x-x 14)-219*kH x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*0+985*0-24*0<=522*(x 10/2)+463*nJ x-140*jH x-169*(kH x-x 14)-422*kH x+1219*(x 4+x 5)-1198*x 6+264*(x 16-(x 17-x 19)/2-1)+2229*(8+jH x/128+(x 18-x 19)/32))(new280:0<=7*(x 10/2)+14*nJ x-7*jH x-16*(kH x-x 14)-6*kH x+32*(x 4+x 5)+22*x 5-32*x 6+5*(x 16-(x 17-x 19)/2-1)+196*(8+jH x/128+(x 18-x 19)/32)+13*((x 18-x 19)/2)+13*(2*nJ x-x 9))
 (r11:0<=201*(x 10/2)+86*nJ x-85*jH x-68*(kH x-x 14)-101*kH x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+jH x/128+(x 18-x 19)/32))+88*x 23)
 (fr176:0<=19*(x 10/2)+37*nJ x-26*jH x-17*(kH x-x 14)-15*kH x+58*(x 4+x 5)+1*x 5-84*x 6+11*(x 16-(x 17-x 19)/2-1)+126*(8+jH x/128+(x 18-x 19)/32)-10*((x 18-x 19)/2))
 (fr339:0<=85*(x 10/2)+84*nJ x-31*jH x-79*(kH x-x 14)-67*kH x+170*(x 4+x 5)-278*x 6+53*(x 16-(x 17-x 19)/2-1)+1116*(8+jH x/128+(x 18-x 19)/32)+60*(2*nJ x-x 9))
 (fr80:0<=101*(x 10/2)+163*nJ x-148*jH x-203*(kH x-x 14)-53*kH x+207*(x 4+x 5)+200*x 5-211*x 6+15*(x 16-(x 17-x 19)/2-1)+1761*(8+jH x/128+(x 18-x 19)/32)+145*(2*nJ x-x 9))(fr81:0<=4*(x 10/2)+5*nJ x-5*jH x-3*(kH x-x 14)-2*kH x+64*(x 4+x 5)-18*x 6-44*x 5)
 (fr173:0<=25*(x 10/2)+18*nJ x-17*jH x-19*(kH x-x 14)-12*kH x+64*(x 4+x 5)-11*x 5-66*x 6+74*(8+jH x/128+(x 18-x 19)/32)-1*x 23+9*(2*nJ x-x 9))
 (r12:0<=341*(x 10/2)+661*nJ x-520*jH x-325*(kH x-x 14)-241*kH x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+jH x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2))(new121:0<=54*(x 10/2)+19*nJ x-19*jH x-16*(kH x-x 14)-27*kH x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+jH x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2)):aku x z:=by
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121 fr176 fr173 fr339 fr80 fr81
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 rcases aOB base.row with cc|⟨cc,pp,bb⟩
 ·
  have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
  have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  have fresh81_mm1:=le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
  have fresh81_mm2:=le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))
  refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc]
  ·linarith only[gate.aBO,r1,fr339,fr80,n1,p9,kM,p11,p12,mI,kU,kJ,lH,lG,cc,base.hz,fr81]
  ·linarith only[gate.aBO,r1,fr339,fr80,n1,p9,kM,p11,p12,mI,kU,kJ,lH,lG,cc,base.hz,fr81]
  ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc,d0,d1]
 ·unfold lZ.umR at cc;unfold lZ.utU at pp
  have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
  have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
  refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc,pp,bb]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc,pp,bb]
  ·linarith only[r0,r2,r10,new280,n0,p9,kM,p11,mI,kJ,lH,lG,cc,pp,bb,gate.crossEven73]
  ·exfalso;linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,r0,r1,r2,r3,r4,r5,r7,r10,new280,r11,fr176,fr339,fr173,r12,new121,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,cc,pp,bb]
  ·linarith only[r0,r1,r7,r10,n0,p9,p11,kU,lH,lG,cc,pp,bb,gate.short41b,gate.crossFour68]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r10,r11,r12,new121,new280,fr80,fr173,fr176,fr339,cc,pp,bb]
  ·linarith only[n0,n1,n3,p9,kM,kU,kJ,lH,lG,gate.wr72,r2,r10,pp,mx0,base.hz,base.short39,base.tight42,p8,p11,p12,mI,odd,s,op1,op2,op3,r0,r1,r3,r4,r5,r7,r11,r12,new121,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,cc,bb,mx1,mx2,new280,fr176,fr339,fr173,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
  ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[base.hz,n0,p8,p9,kM,p11,p12,mI,kU,kJ,lH,op1,gate.highPeak72,r10,cc,pp,d0,base.short39,base.tight42,n1,n3,lG,odd,s,op2,op3,r0,r1,r2,r3,r4,r5,r7,r11,r12,new121,gate.short41b,gate.wr72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,bb,d1]
theorem l73{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 (r0:721*0+373*0<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*0+4850*0<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*0+481*0+41*0<=359*(x 10/2)+122*nJ x-43*jH x-68*(kH x-x 14)-219*kH x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r13:404*0+316*0-632*0<=157*(x 10/2)+159*nJ x-2*jH x+69*(kH x-x 14)-298*kH x+88*(x 4+x 5)):aku x z:=by
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r7 r13
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 exfalso;linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r13]
theorem l9k{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r6:106*db+62*(2*dt+du)-49*dt<=38*(x 10/2)+24*nJ x-10*jH x-6*(kH x-x 14)-32*kH x+75*(x 4+x 5)-75*x 6):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r6
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 exfalso;exact False.elim ((by linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,s,gate.short41b,mv.dn,mv.tn,mv.un,r6,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,r0,r1,r2,r3,r4,r5,p12,mI,lH,op1,op2,op3,base.hz]))
theorem l9l{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt<=359*(x 10/2)+122*nJ x-43*jH x-68*(kH x-x 14)-219*kH x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r8:0<=11*(x 10/2)+7*nJ x-3*jH x-(kH x-x 14)-10*kH x+20*(x 4+x 5)-23*x 6)(r81:0<=11*(x 10/2)+9*nJ x-6*jH x-2*(kH x-x 14)-10*kH x+27*(x 4+x 5)-23*x 6+7*x 5):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r7 r8 r81
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r8]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r8]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0
  have unit_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  have unit_b:(-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=aft (x 1) (x 4) (x 5) (x 6) back:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have m0:0<=max (0:ℚ) (x 4-851):=le_max_left _ _
  have m1:x 4-851<=max (0:ℚ) (x 4-851):=le_max_right _ _
  refine⟨?_,?_,?_⟩
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r8,dn,tn,un,inz,d0,unit_nonneg,unit_b,m0,m1]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r8,dn,tn,un,inz,d0,unit_nonneg,unit_b,m0,m1]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r8,dn,tn,un,inz,d0,unit_nonneg,unit_b,m0,m1]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   obtain⟨work_nonneg,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14⟩:=work76_ge (x 1) (x 4) (x 5) (x 6) db dt du ix back j
   linarith only[gate.aM3,gate.a2c,r8,n0,n1,p8,p9,kM,p11,kU,kJ,lG,base.hz,r81]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r8,jn,jt,jm,ln,lm,gn,gm,target]
theorem l9m{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt<=359*(x 10/2)+122*nJ x-43*jH x-68*(kH x-x 14)-219*kH x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r9:27*db+16*(2*dt+du)-32*dt<=9*(x 10/2)+7*nJ x-2*jH x-2*(kH x-x 14)-9*kH x+17*(x 4+x 5)-22*x 6+2*x 9)
 (rlog:0<=11*(x 10/2)+9*nJ x-4*jH x-3*(kH x-x 14)-11*kH x+23*(x 4+x 5)-30*x 6+3*x 9):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r7 r9 rlog
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r9,rlog]
 ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r9,rlog]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0
  have unit_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  have unit_b:(-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=aft (x 1) (x 4) (x 5) (x 6) back:=le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have m0:0<=max (0:ℚ) (x 4-851):=le_max_left _ _
  have m1:x 4-851<=max (0:ℚ) (x 4-851):=le_max_right _ _
  refine⟨?_,?_,?_⟩
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r9,rlog,dn,tn,un,inz,d0,unit_nonneg,unit_b,m0,m1]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r9,rlog,dn,tn,un,inz,d0,unit_nonneg,unit_b,m0,m1]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r9,rlog,dn,tn,un,inz,d0,unit_nonneg,unit_b,m0,m1]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   obtain⟨work_nonneg,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14⟩:=work76_ge (x 1) (x 4) (x 5) (x 6) db dt du ix back j
   linarith only[gate.a2c,bound,r9,rlog,n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,jn,gm,target,d1,w5,mv.dn,mv.ht,mv.floor71,mv.Ov.ldet,(le_max_right (0:ℚ) (x 5-j)),(le_max_left (0:ℚ) (x 6))]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,gate.aLp,gate.aDA,gate.blH,gate.bhL,gate.bOo,gate.aq6,gate.apT,gate.aBO,gate.aM3,gate.a2c,gate.aJN,gate.aF6,gate.bsj,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r9,rlog,jn,jt,jm,ln,lm,gn,gm,target]
theorem l9n{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt<=359*(x 10/2)+122*nJ x-43*jH x-68*(kH x-x 14)-219*kH x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r10:1676*db+985*(2*dt+du)-24*dt<=522*(x 10/2)+463*nJ x-140*jH x-169*(kH x-x 14)-422*kH x+1219*(x 4+x 5)-1198*x 6+264*(x 16-(x 17-x 19)/2-1)+2229*(8+jH x/128+(x 18-x 19)/32))(new280:0<=7*(x 10/2)+14*nJ x-7*jH x-16*(kH x-x 14)-6*kH x+32*(x 4+x 5)+22*x 5-32*x 6+5*(x 16-(x 17-x 19)/2-1)+196*(8+jH x/128+(x 18-x 19)/32)+13*((x 18-x 19)/2)+6*db-4*(2*dt+du)-10*dt+13*(2*nJ x-x 9))
 (r11:0<=201*(x 10/2)+86*nJ x-85*jH x-68*(kH x-x 14)-101*kH x+(0)+389*(x 4+x 5)-13*x 5-573*x 6+78*(x 16-(x 17-x 19)/2-1)+(2229*(8+jH x/128+(x 18-x 19)/32))+88*x 23)
 (fr341:0<=318*(x 10/2)+150*nJ x-31*jH x-64*(kH x-x 14)-217*kH x+601*(x 4+x 5)-172*x 5-900*x 6+32*(x 16-(x 17-x 19)/2-1)+65*(8+jH x/128+(x 18-x 19)/32)-2*x 23+19*((x 18-x 19)/2))
 (fr339:0<=85*(x 10/2)+84*nJ x-31*jH x-79*(kH x-x 14)-67*kH x+170*(x 4+x 5)-278*x 6+53*(x 16-(x 17-x 19)/2-1)+1116*(8+jH x/128+(x 18-x 19)/32)+60*(2*nJ x-x 9))
 (r12:0<=341*(x 10/2)+661*nJ x-520*jH x-325*(kH x-x 14)-241*kH x+141*(0)+948*(x 4+x 5)-1211*x 6+141*(x 16-(x 17-x 19)/2-1)+(2229*(8+jH x/128+(x 18-x 19)/32))-129*((x 18-x 19)/2))(new121:0<=54*(x 10/2)+19*nJ x-19*jH x-16*(kH x-x 14)-27*kH x+108*(x 4+x 5)-38*x 5-108*x 6+19*(x 16-(x 17-x 19)/2-1)+174*(8+jH x/128+(x 18-x 19)/32)+19*x 23-12*((x 18-x 19)/2)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 r12 new121 fr341 fr339
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 refine⟨aMY mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,kM,p11,p12,mI,kU,kJ,lG,gate.crossEven73,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r10]
 ·linarith only[base.hz,p8,p9,kM,p11,p12,mI,kU,kJ,lG,gate.crossEven73,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,r10]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[r0,r4,new280,fr341,r12,new121,p8,p9,kM,p12,mI,kU,kJ,lG,tn,un,d0,fit.volume,mv.bn,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=aft (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
  ·have unit_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have m0:0<=max (0:ℚ) (x 4-851):=le_max_left _ _
   have m1:x 4-851<=max (0:ℚ) (x 4-851):=le_max_right _ _
   linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r10,r11,r12,new121,new280,fr339,fr341,dn,tn,un,inz,d0,unit_nonneg,m0,m1]
  ·have unit_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   have m0:0<=max (0:ℚ) (x 4-851):=le_max_left _ _
   have m1:x 4-851<=max (0:ℚ) (x 4-851):=le_max_right _ _
   linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r10,r11,r12,new121,new280,fr339,fr341,dn,tn,un,inz,d0,unit_nonneg,m0,m1]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   obtain⟨work_nonneg,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14⟩:=work76_ge (x 1) (x 4) (x 5) (x 6) db dt du ix back j
   linarith only[w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,fr339,lG,kJ,kU,mI,p12,p11,kM,p9,p8,n3,n1,n0,fit.volume,gate.short41b]
  ·linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r10,r11,r12,new121,new280,fr339,fr341,jn,jt,jm,ln,lm,gn,gm,target]
theorem l9o{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 (r0:721*db+373*(2*dt+du)<=443*(x 10/2)+294*nJ x-115*jH x-128*(kH x-x 14)-311*kH x+900*(x 4+x 5)-328*x 5-891*x 6)
 (r1:0<=1729*(x 10/2)+1271*nJ x-1226*jH x-813*(kH x-x 14)-887*kH x+6000*(x 4+x 5)-2073*x 5-6000*x 6)
 (r2:0<=1828*(x 10/2)+1172*nJ x-455*jH x-514*(kH x-x 14)-1272*kH x+6000*(x 4+x 5)-2179*x 5-6000*x 6)
 (r3:8700*db+4850*(2*dt+du)<=3002*(x 10/2)+1925*nJ x-751*jH x-847*(kH x-x 14)-2088*kH x+6000*(x 4+x 5)-956*x 5-5999*x 6)
 (r4:0<=2125*(x 10/2)+2119*nJ x-2114*jH x-1311*(kH x-x 14)-1064*kH x+3474*(x 4+x 5)-25*x 5-1509*x 6)
 (r5:0<=4*(x 10/2)+nJ x-jH x-(kH x-x 14)-2*kH x+12*(x 4+x 5)-4*x 5-8*x 6+2*x 23)
 (r7:908*db+481*(2*dt+du)+41*dt<=359*(x 10/2)+122*nJ x-43*jH x-68*(kH x-x 14)-219*kH x+662*(x 4+x 5)-160*x 5-578*x 6)
 (r13:404*db+316*(2*dt+du)-632*dt<=157*(x 10/2)+159*nJ x-2*jH x+69*(kH x-x 14)-298*kH x+88*(x 4+x 5)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at r0 r1 r2 r3 r4 r5 r7 r13
 obtain⟨n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,_,_,_,s⟩:=base.row
 unfold lZ.uhg at n0;unfold lZ.uhV at n1;unfold lZ.uhZ at n3
 unfold lZ.uhN at p8;unfold lZ.uhl at p9;unfold lZ.uhW at kM
 unfold lZ.uhP at p11;unfold lZ.uhX at p12;unfold lZ.uhh at mI
 unfold lZ.uhY at kU;unfold lZ.uhi at kJ;unfold lZ.uhj at lH
 unfold lZ.uhk at lG
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[akU,akT,uhL] at op1 op2 op3
 unfold akC kH at s
 exfalso;linarith only[base.hz,base.short39,base.tight42,n0,n1,n3,p8,p9,kM,p11,p12,mI,kU,kJ,lH,lG,odd,s,op1,op2,op3,r0,r1,r2,r3,r4,r5,r7,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.nqFour76,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossEven73x77,gate.crossRear9,gate.crossPlus73,fit.low,fit.high,fit.den,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.bn,mv.ha,mv.floor71,bound,r13]
theorem uBSb{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 (pay:edg x z 0 0 0):aku x z:=by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|⟨r9,rlog⟩|⟨⟨r10,new280⟩,⟨r11,r12,new121,fr176,fr341,fr173,fr339,fr81,fr80⟩⟩|r13⟩⟩
 ·exact l8Y base gate r0 r1 r2 r3 r4 r5 r6
 ·exact l70 base gate r0 r1 r2 r3 r4 r5 r7 r8.1 r8.2
 ·exact l71 base gate r0 r1 r2 r3 r4 r5 r7 r9 rlog
 ·exact l72 base gate r0 r1 r2 r3 r4 r5 r7 r10 (by simpa using new280) r11 fr176 fr339 fr80 fr81 fr173 r12 new121
 ·exact l73 base gate r0 r1 r2 r3 r4 r5 r7 r13
theorem uBSc{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 (pay:edg x z db (2*dt+du) dt) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with ⟨r0,r1,r2,r3,r4,r5,r6|⟨r7,r8|⟨r9,rlog⟩|⟨⟨r10,new280⟩,⟨r11,r12,new121,fr176,fr341,fr173,fr339,fr81,fr80⟩⟩|r13⟩⟩
 ·exact l9k gate fit mv bound r0 r1 r2 r3 r4 r5 r6
 ·exact l9l gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r8.1 r8.2
 ·exact l9m gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r9 rlog
 ·exact l9n gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r10 new280 r11 fr341 fr339 r12 new121
 ·exact l9o gate fit mv bound r0 r1 r2 r3 r4 r5 r7 r13
end ProximityPrize.SubmissionBinaryLower.T60
