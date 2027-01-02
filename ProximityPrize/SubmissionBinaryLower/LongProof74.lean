import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl jZ BetaKernel.Table
theorem l8P{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}
 (addL372:12149*0+12146*0<=(2135)*(x 10/2)+(10011)*nJ x+(-9997)*jH x+(2132)*(kH x-x 14)+(-9997)*kH x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash)
 (r0:14*0+13*0<=3*(x 10/2)+10*nJ x+2*(kH x-x 14)-10*kH x+14*(x 4+x 5)-640*(1)+cash)
 (r1:jH x=1024)
 (r2:169*0+106*0<=53*(x 10/2)+53*nJ x-106*jH x-10*(kH x-x 14)-53*kH x+63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*0+104*0<=52*(x 10/2)+52*nJ x-104*jH x-10*(kH x-x 14)-52*kH x+92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*0+33*0<=13*(x 10/2)+20*nJ x-33*jH x-20*kH x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash):aku x z:=by
 simp only[kH,nJ,jH] at addL372 r0 r1 r2 r3 r4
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r1,r2]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r1,r2]
 ·linarith only[n0,n1,n3,op1,kM,p11,kU,kJ,lG,p8,p9,r1,r2]
 ·linarith only[base.hz,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r1,r2]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour68,r1,r2]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r1,r2]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r1,r2]
 ·linarith only[base.hz,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r1,r2]
 ·linarith only[n0,n1,n3,p9,kM,kU,kJ,lG,gate.short41b,gate.crossFour68,r1,r2]
 ·linarith only[n0,n1,n3,p9,kM,kU,kJ,lG,gate.short41b,r1,r2]
 ·linarith only[r2,n0,n1,p8,p9,kM,p11,kU,kJ,lG,odd,mx1,gate.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[gate.crossRear9,gate.aLp,r1,r2,n0,n1,n3,p9,kM,kU,kJ,lG,d2]
theorem l8Q{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}
 (fresh87:0<=(11)*(x 10/2)+(11)*nJ x+(-5)*jH x+(-2)*(kH x-x 14)+(-11)*kH x+(52)*(x 4+x 5)+(-35)*x 6+(11)*(-4)+(-38)*x 5)
 (fresh90:0<=(5)*(x 10/2)+(5)*nJ x+(-4)*jH x+(-1)*(kH x-x 14)+(-5)*kH x+(34)*(x 4+x 5)+(-14)*x 6+(5)*(-4)+(-21)*x 5)
 (more81:0<=5*(x 10/2)+5*nJ x-2*jH x-1*(kH x-x 14)-5*kH x+29*(x 4+x 5)-16*x 6+5*(-4)-19*x 5)
 (c80_uCdr_range:0<=(125)*(x 10/2)+(125)*nJ x+(-71)*jH x+(-22)*(kH x-x 14)+(-125)*kH x+(262)*(x 4+x 5)+(-115)*x 5+(-250)*x 6+(125)*(-4))
 (c80_uCdr_var:127*0+80*0<=(40)*(x 10/2)+(40)*nJ x+(-80)*jH x+(-7)*(kH x-x 14)+(-40)*kH x+(142)*(x 4+x 5)+(40)*(-4))
 (newL9x196:192*0+120*0<=(60)*(x 10/2)+(60)*nJ x+(-29)*jH x+(-12)*(kH x-x 14)+(-58)*kH x+(72)*(x 4+x 5)+(-240)*x 6+(60)*(-4))
 (range79:112*0+70*0<=(35)*(x 10/2)+(35)*nJ x+(-14)*jH x+(-7)*(kH x-x 14)+(-34)*kH x+(42)*(x 4+x 5)+(-140)*x 6+(35)*(-4))
 (addL83:10881*0+6802*0<=(3399)*(x 10/2)+(3403)*nJ x+(-2230)*jH x+(-680)*(kH x-x 14)+(-3397)*kH x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4))
 (r5:41*0+26*0<=13*(x 10/2)+13*nJ x+15*jH x-2*(kH x-x 14)-13*kH x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*0+28*0<=14*(x 10/2)+14*nJ x-15*jH x-3*(kH x-x 14)-13*kH x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=jH x)
 (r8:76*0+47*0<=24*(x 10/2)+23*nJ x-14*jH x-5*(kH x-x 14)-23*kH x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((jH x)))
 (r9:99*0+62*0<=31*(x 10/2)+31*nJ x-14*jH x-6*(kH x-x 14)-31*kH x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*0+47*0<=24*(x 10/2)+23*nJ x-14*jH x-5*(kH x-x 14)-23*kH x+50*(x 4+x 5)-64*x 6+23*(-4)+kH x/16)
 (r11:16*0+10*0<=5*(x 10/2)+5*nJ x-6*jH x-(kH x-x 14)-5*kH x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r12:96*0+60*0<=30*(x 10/2)+30*nJ x-13*jH x-6*(kH x-x 14)-30*kH x+62*(x 4+x 5)-73*x 6+30*(-4)):aku x z:=by
 simp only[kH,nJ,jH] at fresh90 fresh87 more81 addL83 r5 r6 r7 r8 r9 r10 r11 r12 newL9x196 range79 c80_uCdr_range c80_uCdr_var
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[c80_uCdr_range,gate.short41b,n0,kM,p11,kU,kJ,lG,p8,p9,r7,range79]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.wr72,r5,r6,newL9x196]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossEven73,r7,r8]
 ·linarith only[newL9x196,r7,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b]
 ·linarith only[addL83,gate.apT,n0,n1,kM,p11,kU,kJ,lG,p8,p9,r7,range79]
 ·linarith only[addL83,r12,n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossEven73x77]
 ·linarith only[addL83,r12,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.cross3,gate.crossEven73]
 ·linarith only[gate.short41b,more81,range79,r6,p8,p9,kM,p11,kU,kJ,lG,fresh87]
 ·linarith only[r10,r12,n0,n1,p9,kM,kU,kJ,lG,base.hz,gate.short41b,gate.cross3]
 ·linarith only[addL83,r6,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b]
 ·linarith only[gate.apT,more81,n0,n1,p8,p9,kM,p11,kU,kJ,lG,mx1,base.hz,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))),fresh90]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;exact False.elim ((by linarith only[n0,n3,p9,kM,kU,kJ,lG,gate.short41b,r6,r12,d0,gate.crossFour68,addL83]))
theorem l8R{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}
 (fresh128:0<=(6)*(x 10/2)+(3)*nJ x+(-9)*jH x+(-2)*(kH x-x 14)+(-3)*kH x+(38)*(x 4+x 5)+(-13)*x 6+(3)*(-8)+(10)*((9258+132*jH x)/256)+(-38)*x 5)
 (addL118:8007*0+5006*0<=(2501)*(x 10/2)+(2505)*nJ x+(1)*jH x+(-500)*(kH x-x 14)+(-2499)*kH x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL121:7976*0+5006*0<=(2501)*(x 10/2)+(2505)*nJ x+(-2654)*jH x+(-469)*(kH x-x 14)+(-2499)*kH x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL449:196044*0+196041*0<=(35516)*(x 10/2)+(160525)*nJ x+(2700)*jH x+(35513)*(kH x-x 14)+(-160510)*kH x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash)
 (r5:41*0+26*0<=13*(x 10/2)+13*nJ x+15*jH x-2*(kH x-x 14)-13*kH x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*0+28*0<=14*(x 10/2)+14*nJ x-15*jH x-3*(kH x-x 14)-13*kH x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=jH x)
 (r8:76*0+47*0<=24*(x 10/2)+23*nJ x-14*jH x-5*(kH x-x 14)-23*kH x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((jH x)))
 (r9:99*0+62*0<=31*(x 10/2)+31*nJ x-14*jH x-6*(kH x-x 14)-31*kH x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*0+47*0<=24*(x 10/2)+23*nJ x-14*jH x-5*(kH x-x 14)-23*kH x+50*(x 4+x 5)-64*x 6+23*(-4)+kH x/16)
 (r13:441*0+285*0<=135*(x 10/2)+150*nJ x-75*jH x-21*(kH x-x 14)-150*kH x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash):aku x z:=by
 simp only[kH,nJ,jH] at fresh128 addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[addL118,addL121,gate.short41b,n0,n3,kM,p11,kU,kJ,lG,p8,p9]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.wr72,r5,r6,gate.short63,addL118]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossEven73,r7,r8]
 ·linarith only[addL118,r6,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b]
 ·linarith only[addL118,addL121,gate.aLp,n0,n1,kM,p11,kU,kJ,lG,p8,p9,r9]
 ·linarith only[addL118,addL121,r9,n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.crossEven73]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r9]
 ·linarith only[gate.short41b,addL118,addL121,n0,p8,p9,kM,p11,kU,kJ,lG,fresh128]
 ·linarith only[r10,n0,n1,p9,kM,kU,kJ,lG,odd,base.hz,gate.short41b,gate.cross3]
 ·linarith only[addL118,addL121,r6,n0,n3,p9,kM,kU,kJ,lG,gate.short41b]
 ·linarith only[gate.short41b,gate.aq6,addL121,n0,n3,p8,p9,kM,p11,kU,kJ,lG,mx0,base.hz,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[gate.crossRear9,gate.aLp,addL121,r9,n0,n1,n3,p9,kM,kU,kJ,lG,d2]
theorem l8S{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}
 (fresh166:0<=(7)*(x 10/2)+(5)*nJ x+(-12)*jH x+(-2)*(kH x-x 14)+(-5)*kH x+(29)*(x 4+x 5)+(-22)*x 6+(5)*(-16)+(15)*((jH x+44)/2)+(-24)*x 5)
 (c80_uCdt_range:0<=(20)*(x 10/2)+(18)*nJ x+(-38)*jH x+(-4)*(kH x-x 14)+(-18)*kH x+(111)*(x 4+x 5)+(-111)*x 5+(18)*(-16)+(51)*((jH x+44)/2))
 (addL485:5441*0+5438*0<=(955)*(x 10/2)+(4483)*nJ x+(-4574)*jH x+(952)*(kH x-x 14)+(-4469)*kH x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((jH x+44)/2)+(909)*cash)
 (r14:16*0+16*0<=3*(x 10/2)+13*nJ x+3*(kH x-x 14)-13*kH x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256<=jH x)
 (r16:83*0+52*0<=26*(x 10/2)+26*nJ x-52*jH x-5*(kH x-x 14)-26*kH x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((jH x)+44)/2))
 (r17:182*0+114*0<=57*(x 10/2)+57*nJ x-114*jH x-11*(kH x-x 14)-57*kH x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((jH x+44)/2))
 (r18:62*0+40*0<=19*(x 10/2)+21*nJ x-40*jH x-3*(kH x-x 14)-21*kH x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((jH x+44)/2)+1*cash):aku x z:=by
 simp only[kH,nJ,jH] at fresh166 addL485 r14 r15 r16 r17 r18 c80_uCdt_range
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r15,r16]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r15,r16]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.cross3,r15,r16]
 ·linarith only[base.hz,n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.crossPlus73,r15,r16]
 ·linarith only[base.hz,n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r15,r16]
 ·linarith only[gate.aLp,n0,n1,kM,p11,kU,kJ,lG,p8,p9,r15,r16,r17]
 ·linarith only[base.hz,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r15,r17]
 ·linarith only[gate.short41b,c80_uCdt_range,r15,r16,p8,p9,kM,p11,kU,kJ,lG,fresh166]
 ·linarith only[n0,n1,n3,p9,kM,kU,kJ,lG,gate.short41b,gate.crossFour68,r15,r16]
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r15,r17]
 ·linarith only[gate.short63,gate.apT,r16,n0,n1,p8,p9,kM,p11,kU,kJ,lG,mx1,base.hz,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[r15,r16,r17,n0,n1,p9,kM,kU,kJ,lG,d1,gate.cross3,gate.crossEven73]
theorem l8T{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}
 (addL183:7988*0+5005*0<=(2501)*(x 10/2)+(2504)*nJ x+(-4999)*jH x+(-482)*(kH x-x 14)+(-2499)*kH x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(jH x/3))
 (addL192:7988*0+5005*0<=(2501)*(x 10/2)+(2504)*nJ x+(-4999)*jH x+(-482)*(kH x-x 14)+(-2499)*kH x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(jH x/3))
 (r19:512<=jH x)
 (r20:67*0+42*0<=21*(x 10/2)+21*nJ x-42*jH x-4*(kH x-x 14)-21*kH x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((jH x)/3))
 (r21:265*0+166*0<=83*(x 10/2)+83*nJ x-166*jH x-16*(kH x-x 14)-83*kH x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(jH x/3))
 (r22:39*0+39*0<=7*(x 10/2)+32*nJ x-29*jH x+7*(kH x-x 14)-32*kH x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(jH x/3)+5*cash):aku x z:=by
 simp only[kH,nJ,jH] at addL183 addL192 r19 r20 r21 r22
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r19,r20]
 ·linarith only[addL192,r19,r20,n0,p8,p9,kM,p11,kU,kJ,lG,gate.short63]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,op3,r19,r20,op1]
 ·linarith only[addL192,r19,r20,n0,p8,p9,kM,p11,kU,kJ,lG,gate.short63]
 ·linarith only[addL183,r19,r20,n0,p8,p9,kM,p11,kU,kJ,lG,gate.nqFour76,gate.cross22]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossPlus73,r19,r20]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r19,r21]
 ·linarith only[addL183,r19,r20,n0,p8,p9,kM,p11,kU,kJ,lG,gate.short41b]
 ·linarith only[gate.short41b,gate.aM3,addL192,r19,r21,n0,n1,p9,kM,kU,kJ,lG]
 ·linarith only[n0,n1,n3,p9,kM,kU,kJ,lG,gate.short41b,r19,r21]
 ·linarith only[addL192,r20,n0,n1,p8,p9,kM,p11,kU,kJ,lG,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[gate.crossRear9,gate.aLp,addL192,r19,r21,n0,n1,p9,kM,kU,kJ,lG,d1]
theorem l8U{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}
 (c80_uCdv_range:0<=(30)*(x 10/2)+(29)*nJ x+(-57)*jH x+(-6)*(kH x-x 14)+(-28)*kH x+(188)*(x 4+x 5)+(-178)*x 5+(-114)*x 6+(29)*(-64)+(83)*(jH x/4))
 (addL228:7978*0+5005*0<=(2501)*(x 10/2)+(2504)*nJ x+(-4999)*jH x+(-472)*(kH x-x 14)+(-2499)*kH x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(jH x/4))
 (newL9x349:38*0+24*0<=(12)*(x 10/2)+(12)*nJ x+(-24)*jH x+(-2)*(kH x-x 14)+(-12)*kH x+(14)*(x 4+x 5)+(-40)*x 6+(12)*(-64)+(33)*((jH x)/4))
 (addL556:12138*0+12137*0<=(2133)*(x 10/2)+(10004)*nJ x+(-9999)*jH x+(2132)*(kH x-x 14)+(-9999)*kH x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(jH x/4)+(1135)*cash)
 (r23:16*0+16*0<=3*(x 10/2)+13*nJ x+3*(kH x-x 14)-13*kH x+13*(x 4+x 5)-14*x 6-832*(1)+5*(jH x/4)+4*cash)
 (r24:2048<=jH x)
 (r25:51*0+32*0<=16*(x 10/2)+16*nJ x-32*jH x-3*(kH x-x 14)-16*kH x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((jH x)/4))
 (r26:1470*0+922*0<=461*(x 10/2)+461*nJ x-922*jH x-87*(kH x-x 14)-461*kH x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(jH x/4))
 (r27:78*0+53*0<=23*(x 10/2)+30*nJ x-53*jH x-2*(kH x-x 14)-30*kH x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(jH x/4)+1*cash):aku x z:=by
 simp only[kH,nJ,jH] at addL228 addL556 r23 r24 r25 r26 r27 newL9x349 c80_uCdv_range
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[gate.short41b,n0,n3,newL9x349,odd,kM,p11,kU,kJ,lG,p8,p9]
 ·linarith only[addL228,r24,r25,n0,p8,p9,kM,p11,kU,kJ,lG,base.short39]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,op3,r24,r25,op1]
 ·linarith only[addL228,gate.short41b,n0,newL9x349,odd,kM,p11,kU,kJ,lG,p8,p9]
 ·exact(by linarith only[n0,p8,p9,kM,p11,kU,kJ,lG,r24,r25,gate.crossFour68,gate.cross22,addL228])
 ·linarith only[r24,r25,r26,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossEven73x77]
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r24,r25,r26]
 ·linarith only[addL228,c80_uCdv_range,gate.short41b,newL9x349,kM,p11,kU,kJ,lG,p8,p9,r24]
 ·linarith only[base.hz,n0,n1,n3,p9,kM,kU,kJ,lG,gate.crossFour68,r24,r25]
 ·linarith only[n0,n3,p9,kM,kU,kJ,lG,base.short39,r24,r25,r26]
 ·linarith only[addL228,r26,n0,n1,p8,p9,kM,p11,kU,kJ,lG,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[r24,r25,r26,n0,n3,p9,kM,kU,kJ,lG,d1,gate.cross3,gate.crossEven73]
theorem l8V{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}
 (c80_uCdw_range:0<=(60)*(x 10/2)+(59)*nJ x+(-117)*jH x+(-11)*(kH x-x 14)+(-58)*kH x+(81)*(x 4+x 5)+(-71)*x 5+(-234)*x 6+(59)*(-128))
 (r28:2048<=jH x)
 (r29:51*0+32*0<=16*(x 10/2)+16*nJ x-32*jH x-3*(kH x-x 14)-16*kH x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r30:41*0+26*0<=13*(x 10/2)+13*nJ x-26*jH x-2*(kH x-x 14)-13*kH x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (r31:22322*0+14000*0<=7000*(x 10/2)+7000*nJ x-14000*jH x-1322*(kH x-x 14)-7000*kH x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r32:46*0+33*0<=13*(x 10/2)+20*nJ x-33*jH x-20*kH x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash):aku x z:=by
 simp only[kH,nJ,jH] at r28 r29 r30 r31 r32 c80_uCdw_range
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r28,r31]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.wr72,r28,r29]
 ·linarith only[r31,n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,odd,gate.cross3]
 ·linarith only[c80_uCdw_range,gate.short41b,n0,kM,p11,kU,kJ,lG,p8,p9,r28,r29]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,op3,r28,r29,r31,op1]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,r28,r31]
 ·linarith only[gate.aLp,n0,n1,n3,kM,p11,kU,kJ,lG,p8,p9,r28,r31]
 ·linarith only[c80_uCdw_range,gate.short41b,n0,kM,p11,kU,kJ,lG,p8,p9,r28,r29]
 ·linarith only[r28,r29,r31,n0,n1,p9,kM,kU,kJ,lG,gate.short41b,gate.crossFour73]
 ·linarith only[r31,n0,n1,p9,kM,kU,kJ,lG,odd,base.hz,gate.crossEven73,gate.crossPlus73]
 ·linarith only[r29,r31,n0,p8,p9,kM,p11,kU,kJ,lG,odd,mx1,gate.highPeak72,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[r31,n0,n1,p8,p9,kM,p11,kU,kJ,lG,odd,s,d1,gate.crossPlus73]
theorem l8W{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}
 (addL299:7948*0+5006*0<=(2501)*(x 10/2)+(2505)*nJ x+(-4999)*jH x+(-441)*(kH x-x 14)+(-2499)*kH x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (addL302:7948*0+5006*0<=(2501)*(x 10/2)+(2505)*nJ x+(-4999)*jH x+(-441)*(kH x-x 14)+(-2500)*kH x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (r33:22*0+14*0<=7*(x 10/2)+7*nJ x-7*jH x-(kH x-x 14)-7*kH x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*0+14*0<=7*(x 10/2)+7*nJ x-6*jH x-(kH x-x 14)-7*kH x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096<=jH x)
 (r36:35*0+22*0<=11*(x 10/2)+11*nJ x-19*jH x-2*(kH x-x 14)-11*kH x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*0+22*0<=11*(x 10/2)+11*nJ x-22*jH x-2*(kH x-x 14)-11*kH x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*0+304*0<=152*(x 10/2)+152*nJ x-304*jH x-28*(kH x-x 14)-152*kH x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*0+33*0<=13*(x 10/2)+20*nJ x-33*jH x-20*kH x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash):aku x z:=by
 simp only[kH,nJ,jH] at addL299 addL302 r33 r34 r35 r36 r37 r38 r39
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact(by linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r35,addL299])
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.wr72,r33,r35]
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossEven73,r33,r35,r36]
 ·linarith only[n0,p8,p9,kM,p11,kU,kJ,lG,gate.wr72,r33,r35,r37,n3,addL299]
 ·linarith only[addL299,addL302,r35,n0,p8,p9,kM,p11,kU,kJ,lG,gate.nqFour76,gate.crossEven73x77]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossPlus73,r35,r36]
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossEven73,r33,r35,r36]
 ·linarith only[addL299,r35,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b]
 ·linarith only[n0,n1,n3,p9,kM,kU,kJ,lG,gate.short41b,gate.crossFour68,r35,r36]
 ·linarith only[base.hz,n0,n3,p9,kM,kU,kJ,lG,gate.cross13,r33,r35,r38]
 ·linarith only[addL302,r35,n0,n1,p8,p9,kM,p11,kU,kJ,lG,mx1,gate.wr72,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[addL299,gate.aLp,n0,kM,p11,kU,kJ,lG,p8,p9,r35,r37,r38,d2]
theorem l8X{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}
 (fresh357:0<=(2)*(x 10/2)+(3)*nJ x+(2)*jH x+(-1)*(kH x-x 14)+(-2)*kH x+(151)*(x 4+x 5)+(-7)*x 6+(2)*(-2)+(-148)*x 5)
 (c80_uCdy_range:0<=(60)*(x 10/2)+(60)*nJ x+(-46)*jH x+(-14)*(kH x-x 14)+(-57)*kH x+(149)*(x 4+x 5)+(-74)*x 5+(-120)*x 6+(60)*(-2))
 (newL9x463:144*0+90*0<=(45)*(x 10/2)+(45)*nJ x+(-36)*jH x+(-9)*(kH x-x 14)+(-45)*kH x+(119)*(x 4+x 5)+(-125)*x 6+(45)*(-2))
 (r40:32<=jH x)
 (r41:0<=7*(x 10/2)+8*nJ x-4*jH x-2*(kH x-x 14)-7*kH x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*0+40*0<=20*(x 10/2)+20*nJ x+(-9)*jH x+(-4)*(kH x-x 14)+(-20)*kH x+41*(x 4+x 5)+(-63)*x 6-40)
 (h2:0<=39*(x 10/2)+39*nJ x-77*jH x-7*(kH x-x 14)-36*kH x+100*(x 4+x 5)-100*x 6-78+65*x 5):aku x z:=by
 simp only[kH,nJ,jH] at fresh357 r40 r41 r42 h2 newL9x463 c80_uCdy_range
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r42]
 ·linarith only[n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,r42]
 ·linarith only[n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,op3,r42]
 ·linarith only[base.hz,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossPlus73,r42]
 ·linarith only[base.hz,n0,n1,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour68,r42]
 ·linarith only[r42,n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.cross3]
 ·linarith only[n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour68,r40,r41,r42]
 ·linarith only[gate.short41b,c80_uCdy_range,r40,r42,p8,p9,kM,p11,kU,kJ,lG,fresh357]
 ·linarith only[base.hz,gate.aF6,n0,n3,newL9x463,kM,kU,kJ,lG,p9,r40,r42]
 ·linarith only[c80_uCdy_range,gate.short41b,n0,n3,newL9x463,kM,p11,kU,kJ,lG,p8,p9]
 ·linarith only[r42,n0,n1,p8,p9,kM,p11,kU,kJ,lG,mx1,gate.wr72,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))),newL9x463]
 ·by_contra! hd;obtain⟨d0,d1,d2⟩:=hd;linarith only[r42,h2,n0,n3,p9,kM,kU,kJ,lG,d0,d1,gate.cross22,gate.crossPlus73]
theorem l9b{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (addL372:12149*db+12146*(2*dt+du)<=(2135)*(x 10/2)+(10011)*nJ x+(-9997)*jH x+(2132)*(kH x-x 14)+(-9997)*kH x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash)
 (r0:14*db+13*(2*dt+du)<=3*(x 10/2)+10*nJ x+2*(kH x-x 14)-10*kH x+14*(x 4+x 5)-640*(1)+cash)
 (r1:jH x=1024)
 (r2:169*db+106*(2*dt+du)<=53*(x 10/2)+53*nJ x-106*jH x-10*(kH x-x 14)-53*kH x+63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*db+104*(2*dt+du)<=52*(x 10/2)+52*nJ x-104*jH x-10*(kH x-x 14)-52*kH x+92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*db+33*(2*dt+du)<=13*(x 10/2)+20*nJ x-33*jH x-20*kH x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at addL372 r0 r1 r2 r3 r4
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
 ·linarith only[base.hz,n0,n1,n3,p8,kM,p11,kU,kJ,lG,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r1,r2]
 ·linarith only[base.hz,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour68,mv.dn,mv.tn,mv.un,r1,r2]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _;linarith only[addL372,cover,d0,mv.dn,mv.tn,n0,odd,kM,p11,kU,kJ,lG,p8,p9,price_nonneg,r2,r3,un,dn,tn]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL372,r1,r2,n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -2113646640+5510*(x 1)+8322*back-608636*(x 4)-365541*(x 5)-42437*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true])]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL372,r1,r2,n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -2113646640+5510*(x 1)+8322*back-608636*(x 4)-365541*(x 5)-42437*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true])]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[bound,cover,addL372,r1,r2,n0,n1,n3,p8,p9,kM,kU,kJ,lG,jn,ln,gm,target,d13,mv.dn,mv.Ov.ldet,mv.Ov.lk,(show -2113646640+5510*(x 1)+8322*back-457710*(x 4)-365541*(x 5)-42437*(x 6)-687800*db+585352*dt-13832*du+665760*ix-38076*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from by unfold acx;simp only[le_max_iff,le_refl,true_or,or_true])]
  ·have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[price_nonneg,base.hz,n0,n3,p8,p9,kM,p11,kU,kJ,gate.short41b,fit.aUZ,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,cover,r0,r1,r2,lm,gn,target]
theorem l9c{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (addL411:11601*db+7816*(2*dt+du)<=(3404)*(x 10/2)+(4412)*nJ x+(-2458)*jH x+(-381)*(kH x-x 14)+(-4397)*kH x+(10005)*(x 4+x 5)+(-9382)*x 6+(4400)*(-4)+1000*(cash+2*(2*dt+du)))
 (addL83:10881*db+6802*(2*dt+du)<=(3399)*(x 10/2)+(3403)*nJ x+(-2230)*jH x+(-680)*(kH x-x 14)+(-3397)*kH x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4))
 (r5:41*db+26*(2*dt+du)<=13*(x 10/2)+13*nJ x+15*jH x-2*(kH x-x 14)-13*kH x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)<=14*(x 10/2)+14*nJ x-15*jH x-3*(kH x-x 14)-13*kH x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=jH x)
 (r8:76*db+47*(2*dt+du)<=24*(x 10/2)+23*nJ x-14*jH x-5*(kH x-x 14)-23*kH x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((jH x)))
 (r9:99*db+62*(2*dt+du)<=31*(x 10/2)+31*nJ x-14*jH x-6*(kH x-x 14)-31*kH x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)<=24*(x 10/2)+23*nJ x-14*jH x-5*(kH x-x 14)-23*kH x+50*(x 4+x 5)-64*x 6+23*(-4)+kH x/16)
 (r11:16*db+10*(2*dt+du)<=5*(x 10/2)+5*nJ x-6*jH x-(kH x-x 14)-5*kH x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r12:96*db+60*(2*dt+du)<=30*(x 10/2)+30*nJ x-13*jH x-6*(kH x-x 14)-30*kH x+62*(x 4+x 5)-73*x 6+30*(-4))
 (l76:1272*db+883*(2*dt+du)<=(363)*(x 10/2)+(520)*nJ x+(-263)*jH x+(-26)*(kH x-x 14)+(-514)*kH x+(1002)*(x 4+x 5)+(-999)*x 6+(515)*(-4)+(22)*(cash+2*(2*dt+du))):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at addL411 addL83 r5 r6 r7 r8 r9 r10 r11 r12 l76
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
 refine⟨?_,?_,?_,?_⟩
 ·linarith only[addL83,bound,gate.aM3,gate.a2c,mv.ha,mv.hb,mv.hm,mv.ht,mv.si,mv.sn,mv.un,n0,n1,kU,kJ,lG,r12,mv.dn,mv.tn]
 ·linarith only[n1,n3,p8,p9,kM,p11,kU,kJ,lG,s,base.short39,mv.dn,mv.tn,mv.un,r12]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[fit.high,r7,r12,n0,p8,p9,kM,p11,kU,kJ,lG,mv.dn,mv.tn,mv.un,cover,l76,price_nonneg,d0]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL411,addL83,r7,l76,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,price_nonneg,(show -2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 4-851))]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL411,addL83,r7,l76,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,price_nonneg,(show -2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 4-851))]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[price_nonneg,bound,cover,addL83,r7,n0,p8,p9,kM,kU,kJ,lG,jn,ln,gm,target,d1,d5,gate.wr72,mv.dn,mv.Ov.ldet,mv.Ov.lk,l76]
  ·linarith only[r12,n3,kU,kJ,lG,jn,ln,lm,fit.range,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,mv.Ov.low,mv.Ov.lk]
theorem l9d{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (more81:38*db+26*(2*dt+du)<=11*(x 10/2)+15*nJ x-20*jH x-1*(kH x-x 14)-15*kH x+21*(x 4+x 5)-35*x 6+15*(-8)+34*((9258+132*jH x)/256)+1*(cash+2*(2*dt+du)))
 (c80_uCeM_work:427*db+317*(2*dt+du)<=(117)*(x 10/2)+(200)*nJ x+(-176)*jH x+(7)*(kH x-x 14)+(-200)*kH x+(402)*(x 4+x 5)+(-217)*x 6+(200)*(-8)+(14)*(cash+2*(2*dt+du)))
 (p79m:217*db+147*(2*dt+du)<=(64)*(x 10/2)+(83)*nJ x+(-27)*jH x+(-6)*(kH x-x 14)+(-83)*kH x+(155)*(x 4+x 5)+(-210)*x 6+(83)*(-8)+(2)*(cash+2*(2*dt+du)))
 (newL9x598:55*db+38*(2*dt+du)<=(16)*(x 10/2)+(22)*nJ x+(-13)*jH x+(-1)*(kH x-x 14)+(-22)*kH x+(48)*(x 4+x 5)+(-40)*x 6+(22)*(-8)+(1)*(cash+2*(2*dt+du)))
 (addL118:8007*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*nJ x+(1)*jH x+(-500)*(kH x-x 14)+(-2499)*kH x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL121:7976*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*nJ x+(-2654)*jH x+(-469)*(kH x-x 14)+(-2499)*kH x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL449:196044*db+196041*(2*dt+du)<=(35516)*(x 10/2)+(160525)*nJ x+(2700)*jH x+(35513)*(kH x-x 14)+(-160510)*kH x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash)
 (r5:41*db+26*(2*dt+du)<=13*(x 10/2)+13*nJ x+15*jH x-2*(kH x-x 14)-13*kH x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)<=14*(x 10/2)+14*nJ x-15*jH x-3*(kH x-x 14)-13*kH x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=jH x)
 (r8:76*db+47*(2*dt+du)<=24*(x 10/2)+23*nJ x-14*jH x-5*(kH x-x 14)-23*kH x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((jH x)))
 (r9:99*db+62*(2*dt+du)<=31*(x 10/2)+31*nJ x-14*jH x-6*(kH x-x 14)-31*kH x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)<=24*(x 10/2)+23*nJ x-14*jH x-5*(kH x-x 14)-23*kH x+50*(x 4+x 5)-64*x 6+23*(-4)+kH x/16)
 (r13:441*db+285*(2*dt+du)<=135*(x 10/2)+150*nJ x-75*jH x-21*(kH x-x 14)-150*kH x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash)
 (m76:116577*db+77514*(2*dt+du)<=(34946)*(x 10/2)+(42568)*nJ x+(-23215)*jH x+(-4117)*(kH x-x 14)+(-42562)*kH x+(100002)*(x 4+x 5)+(-95795)*x 6+(42563)*(-8)+(521)*(cash+2*(2*dt+du))):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at more81 addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13 m76 newL9x598 p79m c80_uCeM_work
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
 ·linarith only[base.hz,n0,n1,p8,kM,p11,kU,kJ,lG,gate.crossPlus73,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r9]
 ·linarith only[base.hz,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossPlus73,mv.dn,mv.tn,mv.un,r9]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,newL9x598,addL118,addL121,n0,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,price_nonneg,mv.bn]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,c80_uCeM_work,p79m,addL121,n1,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 4-851))]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,c80_uCeM_work,p79m,addL121,n1,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 4-851))]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[bound,cover,c80_uCeM_work,addL121,m76,n0,p8,p9,kM,kU,kJ,lG,jn,ln,gm,target,d17,d18,d19,mv.Ov.ldet,mv.Ov.lk,(show -30687216288+37157*max 0 ((x 5)-j)+11363*max 0 (x 6)+99039*(x 1)+6592*back+30210*(x 4)-89872*(x 5)-141128*(x 6)-132159*db-422369*dt-105632*du-264000*ix+162930*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from by unfold acx;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 5-j)),(le_max_right (0:ℚ) (x 6)),more81]
  ·linarith only[r9,n3,kU,kJ,lG,jn,ln,lm,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.Ov.low,mv.Ov.lk]
theorem l9e{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (more81:43*db+31*(2*dt+du)<=12*(x 10/2)+19*nJ x-21*jH x-19*kH x+49*(x 4+x 5)+18*x 6+19*(-16)+13*((jH x+44)/2)+1*(cash+2*(2*dt+du)))
 (c80_uCeN_work:756*db+520*(2*dt+du)<=(220)*(x 10/2)+(300)*nJ x+(-501)*jH x+(-16)*(kH x-x 14)+(-300)*kH x+(511)*(x 4+x 5)+(-957)*x 6+(300)*(-16)+(635)*((jH x+44)/2)+(13)*(cash+2*(2*dt+du)))
 (p79n:84*db+59*(2*dt+du)<=(24)*(x 10/2)+(35)*nJ x+(-35)*jH x+(-1)*(kH x-x 14)+(-35)*kH x+(71)*(x 4+x 5)+(-74)*x 6+(35)*(-16)+(40)*((jH x+44)/2)+(2)*(cash+2*(2*dt+du)))
 (newL9x638:64*db+43*(2*dt+du)<=(19)*(x 10/2)+(24)*nJ x+(-43)*jH x+(-2)*(kH x-x 14)+(-24)*kH x+(50)*(x 4+x 5)+(-51)*x 6+(24)*(-16)+(41)*(((jH x)+44)/2)+(1)*cash)
 (addL485:5441*db+5438*(2*dt+du)<=(955)*(x 10/2)+(4483)*nJ x+(-4574)*jH x+(952)*(kH x-x 14)+(-4469)*kH x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((jH x+44)/2)+(909)*cash)
 (r14:16*db+16*(2*dt+du)<=3*(x 10/2)+13*nJ x+3*(kH x-x 14)-13*kH x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256<=jH x)
 (r16:83*db+52*(2*dt+du)<=26*(x 10/2)+26*nJ x-52*jH x-5*(kH x-x 14)-26*kH x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((jH x)+44)/2))
 (r17:182*db+114*(2*dt+du)<=57*(x 10/2)+57*nJ x-114*jH x-11*(kH x-x 14)-57*kH x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((jH x+44)/2))
 (r18:62*db+40*(2*dt+du)<=19*(x 10/2)+21*nJ x-40*jH x-3*(kH x-x 14)-21*kH x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((jH x+44)/2)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at more81 addL485 r14 r15 r16 r17 r18 newL9x638 p79n c80_uCeN_work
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
 ·linarith only[base.hz,n0,n1,n3,p8,kM,p11,kU,kJ,lG,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r15,r16]
 ·linarith only[base.hz,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour68,mv.dn,mv.tn,mv.un,r15,r16]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·exact(by linarith only[cover,addL485,r15,r16,n3,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,gate.short41b,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=aft (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))])
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,c80_uCeN_work,r15,r17,n1,n3,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(show -2113646640+5510*(x 1)+8322*back-608636*(x 4)-365541*(x 5)-42437*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true])]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,c80_uCeN_work,r15,r17,n1,n3,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(show -2113646640+5510*(x 1)+8322*back-608636*(x 4)-365541*(x 5)-42437*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true])]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[bound,cover,c80_uCeN_work,r15,r16,n0,n3,p8,p9,kM,kU,kJ,lG,jn,ln,gm,target,d17,d18,mv.Ov.ldet,mv.Ov.lk,(show -44423403463+58588*max 0 ((x 5)-j)+24938*max 0 (x 6)+141373*(x 1)+10125*back+35731*(x 4)-160765*(x 5)-204611*(x 6)-181493*db-616502*dt-151499*du-384000*ix+262310*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from by unfold acx;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 5-j)),(le_max_left (0:ℚ) (x 6)),more81]
  ·have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[price_nonneg,n0,n3,p8,p9,kM,p11,kU,kJ,lG,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,r15,r16,lm,gn,target]
theorem l9f{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (more81:13*db+11*(2*dt+du)<=3*(x 10/2)+8*nJ x-11*jH x+1*(kH x-x 14)-8*kH x+31*(x 4+x 5)-21*x 6+8*(-32)+16*(jH x/3)+1*(cash+2*(2*dt+du)))
 (c80_uCeO_work:97*db+97*(2*dt+du)<=(17)*(x 10/2)+(80)*nJ x+(-97)*jH x+(17)*(kH x-x 14)+(-80)*kH x+(291)*(x 4+x 5)+(80)*(-32)+(155)*(jH x/3)+(10)*cash)
 (p79o:17*db+17*(2*dt+du)<=(3)*(x 10/2)+(14)*nJ x+(3)*(kH x-x 14)+(-14)*kH x+(68)*(x 4+x 5)+(-25)*x 6+(14)*(-32)+(9)*(jH x/3)+(2)*cash)
 (addL183:7988*db+5005*(2*dt+du)<=(2501)*(x 10/2)+(2504)*nJ x+(-4999)*jH x+(-482)*(kH x-x 14)+(-2499)*kH x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(jH x/3))
 (addL192:7988*db+5005*(2*dt+du)<=(2501)*(x 10/2)+(2504)*nJ x+(-4999)*jH x+(-482)*(kH x-x 14)+(-2499)*kH x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(jH x/3))
 (r19:512<=jH x)
 (r20:67*db+42*(2*dt+du)<=21*(x 10/2)+21*nJ x-42*jH x-4*(kH x-x 14)-21*kH x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((jH x)/3))
 (r21:265*db+166*(2*dt+du)<=83*(x 10/2)+83*nJ x-166*jH x-16*(kH x-x 14)-83*kH x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(jH x/3))
 (r22:39*db+39*(2*dt+du)<=7*(x 10/2)+32*nJ x-29*jH x+7*(kH x-x 14)-32*kH x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(jH x/3)+5*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at more81 addL183 addL192 r19 r20 r21 r22 p79o c80_uCeO_work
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
 ·linarith only[base.hz,n0,n1,p8,kM,p11,kU,kJ,lG,gate.crossFour73,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r19,r21]
 ·linarith only[base.hz,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour73,mv.dn,mv.tn,mv.un,r19,r21]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL183,r19,r21,r22,n0,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,price_nonneg]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,c80_uCeO_work,addL183,r19,r21,r22,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 4-851))]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[price_nonneg,n0,n1,n3,p8,p9,kM,p11,kU,kJ,lG,mv.dn,mv.tn,mv.un,cover,r19,r21,r22,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[bound,cover,c80_uCeO_work,r19,r21,r22,n0,p8,p9,kM,kU,kJ,lG,jn,ln,gm,target,d17,d19,mv.Ov.ldet,mv.Ov.lbs,(show -30687216288+37157*max 0 ((x 5)-j)+11363*max 0 (x 6)+99039*(x 1)+6592*back+30210*(x 4)-89872*(x 5)-141128*(x 6)-132159*db-422369*dt-105632*du-264000*ix+162930*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from by unfold acx;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 5-j)),(le_max_right (0:ℚ) (x 6)),more81]
  ·linarith only[fit.range,r19,r20,n0,n3,p8,p9,kM,p11,kU,kJ,lG,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,jn]
theorem l9g{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (addL228:7978*db+5005*(2*dt+du)<=(2501)*(x 10/2)+(2504)*nJ x+(-4999)*jH x+(-472)*(kH x-x 14)+(-2499)*kH x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(jH x/4))
 (addL556:12138*db+12137*(2*dt+du)<=(2133)*(x 10/2)+(10004)*nJ x+(-9999)*jH x+(2132)*(kH x-x 14)+(-9999)*kH x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(jH x/4)+(1135)*cash)
 (r23:16*db+16*(2*dt+du)<=3*(x 10/2)+13*nJ x+3*(kH x-x 14)-13*kH x+13*(x 4+x 5)-14*x 6-832*(1)+5*(jH x/4)+4*cash)
 (r24:2048<=jH x)
 (r25:51*db+32*(2*dt+du)<=16*(x 10/2)+16*nJ x-32*jH x-3*(kH x-x 14)-16*kH x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((jH x)/4))
 (r26:1470*db+922*(2*dt+du)<=461*(x 10/2)+461*nJ x-922*jH x-87*(kH x-x 14)-461*kH x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(jH x/4))
 (r27:78*db+53*(2*dt+du)<=23*(x 10/2)+30*nJ x-53*jH x-2*(kH x-x 14)-30*kH x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(jH x/4)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at addL228 addL556 r23 r24 r25 r26 r27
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
 ·linarith only[base.hz,n0,n1,n3,p8,kM,p11,kU,kJ,lG,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r24,r25]
 ·linarith only[base.hz,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour68,mv.dn,mv.tn,mv.un,r24,r25]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL228,addL556,r24,r25,n0,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,price_nonneg]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL228,addL556,r24,r25,r26,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 4-851))]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL228,addL556,r24,r25,r26,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 4-851))]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[(show (-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j)<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)),addL556,bound,cover,d3,gm,jn,ln,mv.dn,mv.Ov.ldet,mv.Ov.lk,n0,n3,kM,kU,kJ,lG,p8,p9,r24,r25,r26,target]
  ·exact(by linarith only[cover,addL556,r24,r25,n0,n3,p9,kU,kJ,lG,jt,lm,gn,target,fit.range,mv.dn,mv.un,mv.sn,mv.ha,mv.Ov.lbs,mv.Ov.lk,(show 0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_max_left _ _)])
theorem l9h{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (more81:6*db+6*(2*dt+du)<=1*(x 10/2)+5*nJ x-6*jH x+1*(kH x-x 14)-5*kH x+12*(x 4+x 5)-8*x 6+5*(-128)+1*(cash+2*(2*dt+du)))
 (r28:2048<=jH x)
 (r29:51*db+32*(2*dt+du)<=16*(x 10/2)+16*nJ x-32*jH x-3*(kH x-x 14)-16*kH x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r30:41*db+26*(2*dt+du)<=13*(x 10/2)+13*nJ x-26*jH x-2*(kH x-x 14)-13*kH x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (r31:22322*db+14000*(2*dt+du)<=7000*(x 10/2)+7000*nJ x-14000*jH x-1322*(kH x-x 14)-7000*kH x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r32:46*db+33*(2*dt+du)<=13*(x 10/2)+20*nJ x-33*jH x-20*kH x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash)
 (q76:126*db+125*(2*dt+du)<=(21)*(x 10/2)+(104)*nJ x+(-99)*jH x+(20)*(kH x-x 14)+(-99)*kH x+(102)*(x 4+x 5)+(-99)*x 6+(100)*(-128)+(100)*1+(11)*(cash+2*(2*dt+du))):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at more81 r28 r29 r30 r31 r32 q76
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
 ·linarith only[base.hz,n0,n1,n3,p8,kM,p11,kU,kJ,lG,gate.crossPlus73,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r28,r29]
 ·linarith only[base.hz,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossPlus73,mv.dn,mv.tn,mv.un,r28,r29]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·exact(by linarith only[cover,r28,r29,r31,q76,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,gate.short41b,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=aft (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))])
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,r28,r29,r31,q76,n1,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(show -2113646640+5510*(x 1)+8322*back-608636*(x 4)-365541*(x 5)-42437*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true])]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,r28,r29,r31,q76,n1,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(show -2113646640+5510*(x 1)+8322*back-608636*(x 4)-365541*(x 5)-42437*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true])]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[bound,cover,r28,r31,n0,n3,p8,p9,kM,kU,kJ,lG,jn,ln,gm,target,d3,d17,mv.dn,mv.Ov.ldet,mv.Ov.lbs,(show -44423403463+58588*max 0 ((x 5)-j)+24938*max 0 (x 6)+141373*(x 1)+10125*back+35731*(x 4)-160765*(x 5)-204611*(x 6)-181493*db-616502*dt-151499*du-384000*ix+262310*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from by unfold acx;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 5-j)),(le_max_left (0:ℚ) (x 6)),more81]
  ·linarith only[r31,kU,kJ,lG,odd,jn,ln,lm,gate.crossFour68,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.floor71,mv.Ov.low,mv.Ov.lk]
theorem l9i{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (more81:381*db+266*(2*dt+du)<=110*(x 10/2)+156*nJ x-140*jH x-5*(kH x-x 14)-156*kH x+299*(x 4+x 5)-327*x 6+156*(-16)+6*(cash+2*(2*dt+du)))
 (c80_uCeR_work:2897282*db+2000000*(2*dt+du)<=(845396)*(x 10/2)+(1154604)*nJ x+(-1371439)*jH x+(-51886)*(kH x-x 14)+(-1154600)*kH x+(2279847)*(x 4+x 5)+(-3634330)*x 6+(1154602)*(-16)+(42342)*(cash+2*(2*dt+du)))
 (p79r:62*db+43*(2*dt+du)<=(18)*(x 10/2)+(25)*nJ x+(-29)*jH x+(-1)*(kH x-x 14)+(-25)*kH x+(55)*(x 4+x 5)+(-57)*x 6+(25)*(-16)+(1)*(cash+2*(2*dt+du)))
 (newL9x807:118*db+80*(2*dt+du)<=(35)*(x 10/2)+(45)*nJ x+(-78)*jH x+(-3)*(kH x-x 14)+(-45)*kH x+(96)*(x 4+x 5)+(-94)*x 6+(45)*(-16)+(2)*cash)
 (addL299:7948*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*nJ x+(-4999)*jH x+(-441)*(kH x-x 14)+(-2499)*kH x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (addL302:7948*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*nJ x+(-4999)*jH x+(-441)*(kH x-x 14)+(-2500)*kH x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (r33:22*db+14*(2*dt+du)<=7*(x 10/2)+7*nJ x-7*jH x-(kH x-x 14)-7*kH x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*db+14*(2*dt+du)<=7*(x 10/2)+7*nJ x-6*jH x-(kH x-x 14)-7*kH x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096<=jH x)
 (r36:35*db+22*(2*dt+du)<=11*(x 10/2)+11*nJ x-19*jH x-2*(kH x-x 14)-11*kH x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*db+22*(2*dt+du)<=11*(x 10/2)+11*nJ x-22*jH x-2*(kH x-x 14)-11*kH x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*db+304*(2*dt+du)<=152*(x 10/2)+152*nJ x-304*jH x-28*(kH x-x 14)-152*kH x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*db+33*(2*dt+du)<=13*(x 10/2)+20*nJ x-33*jH x-20*kH x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash)
 (r76:4232*db+4231*(2*dt+du)<=(762)*(x 10/2)+(3469)*nJ x+(-4224)*jH x+(761)*(kH x-x 14)+(-3464)*kH x+(10002)*(x 4+x 5)+(-3459)*x 6+(3464)*(-16)+(652)*(cash+2*(2*dt+du))):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at more81 addL299 addL302 r33 r34 r35 r36 r37 r38 r39 r76 newL9x807 p79r c80_uCeR_work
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
 ·linarith only[r38,n0,kU,kJ,lG,odd,gate.crossFour73,fit.aUZ,fit.volume,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.Ov.low,mv.Ov.lk]
 ·linarith only[base.hz,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.cross3,mv.dn,mv.tn,mv.un,r33,r35]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[addL299,r35,n0,n3,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,price_nonneg,mv.bn]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,c80_uCeR_work,p79r,r35,n3,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 4-851))]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,c80_uCeR_work,p79r,r35,n3,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 4-851))]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[bound,cover,r35,r76,n0,p8,p9,kM,kU,kJ,lG,jn,ln,gm,target,d17,d18,d19,mv.Ov.ldet,mv.Ov.lbs,(show -30687216288+37157*max 0 ((x 5)-j)+11363*max 0 (x 6)+99039*(x 1)+6592*back+30210*(x 4)-89872*(x 5)-141128*(x 6)-132159*db-422369*dt-105632*du-264000*ix+162930*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from by unfold acx;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 5-j)),(le_max_left (0:ℚ) (x 6)),(le_max_right (0:ℚ) (x 6)),more81]
  ·linarith only[r35,r37,n3,kU,kJ,lG,jn,ln,lm,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.floor71,mv.Ov.low,mv.Ov.lk]
theorem l9j{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (more81:81*db+54*(2*dt+du)<=(24)*(x 10/2)+(30)*nJ x+(-15)*jH x+(-3)*(kH x-x 14)+(-30)*kH x+(62)*(x 4+x 5)+(-75)*x 6+(30)*(-2)+(2)*(cash+2*(2*dt+du)))
 (c80_uCeS_work:385*db+262*(2*dt+du)<=(112)*(x 10/2)+(150)*nJ x+(-62)*jH x+(-11)*(kH x-x 14)+(-150)*kH x+(260)*(x 4+x 5)+(150)*(-2)+(11)*(cash+2*(2*dt+du)))
 (newL9x845:135*db+90*(2*dt+du)<=(40)*(x 10/2)+(50)*nJ x+(-25)*jH x+(-5)*(kH x-x 14)+(-50)*kH x+(90)*(x 4+x 5)+(-116)*x 6+(50)*(-2)+(4)*(cash+2*(2*dt+du)))
 (addL664:15061*db+10686*(2*dt+du)<=(4245)*(x 10/2)+(6441)*nJ x+(-3179)*jH x+(-130)*(kH x-x 14)+(-6426)*kH x+(10005)*(x 4+x 5)+(2)*x 6+(6429)*(-2)+1094*(cash+2*(2*dt+du)))
 (r40:32<=jH x)
 (r41:0<=7*(x 10/2)+8*nJ x-4*jH x-2*(kH x-x 14)-7*kH x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*db+40*(2*dt+du)<=20*(x 10/2)+20*nJ x+(-9)*jH x+(-4)*(kH x-x 14)+(-20)*kH x+41*(x 4+x 5)+(-63)*x 6-40):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[kH,nJ,jH] at more81 addL664 r40 r41 r42 newL9x845 c80_uCeS_work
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
 ·linarith only[base.hz,n0,n1,n3,p8,kM,p11,kU,kJ,lG,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r42]
 ·linarith only[base.hz,n1,n3,p8,p9,kM,p11,kU,kJ,lG,gate.crossFour68,mv.dn,mv.tn,mv.un,r42]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _;linarith only[cover,d0,dn,tn,un,n0,n1,newL9x845,kM,p11,kU,kJ,lG,p8,p9,price_nonneg,r40,r42]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,c80_uCeS_work,newL9x845,r41,r42,n0,n1,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true])]
  ·have price_nonneg:0<=aft (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,c80_uCeS_work,newL9x845,r41,r42,n0,n1,p8,p9,kM,p11,kU,kJ,lG,dn,tn,un,d0,(show -3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)<=aft (x 1) (x 4) (x 5) (x 6) back from by unfold aft;simp only[le_max_iff,le_refl,true_or,or_true])]
 ·intro j l g jn jt jm ln lm gn gm target
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,d20⟩:=h
   have price_nonneg:0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[bound,cover,c80_uCeS_work,r42,n0,n3,p8,p9,kM,kU,kJ,lG,jn,ln,gm,target,d3,d17,d18,mv.Ov.ldet,mv.Ov.lk,(show -44423403463+58588*max 0 ((x 5)-j)+24938*max 0 (x 6)+141373*(x 1)+10125*back+35731*(x 4)-160765*(x 5)-204611*(x 6)-181493*db-616502*dt-151499*du-384000*ix+262310*j<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from by unfold acx;simp only[le_max_iff,le_refl,true_or,or_true]),(le_max_right (0:ℚ) (x 5-j)),(le_max_left (0:ℚ) (x 6)),more81]
  ·linarith only[cover,c80_uCeS_work,newL9x845,r42,n0,n3,kU,kJ,lG,jt,lm,gn,target,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.Ov.lbs,mv.Ov.lk,fit.range,(show 0<=acx (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_max_left _ _)]
theorem uBSD{x:ℕ→ℚ}{z:ℚ}
 (base:axw x z)(gate:Xu x z)
 {cash:ℚ}(pay:uwU x z 0 0 0 cash):aku x z:=by
 rcases pay with ⟨addL372,r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨fresh87,fresh90,more86,c80dr,c80dv2,addL411,newL9x196,range79,addL83,r11,r12,_⟩|⟨fresh128,_,_,p79m,newL9x598,addL118,addL121,addL449,r13,_⟩⟩⟩|⟨c80dt,fresh166,_,_,p79n,newL9x638,addL485,r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨_,_,p79o,addL183,addL192,⟨r19,r20,r21⟩,r22⟩|⟨c80dv,addL228,newL9x349,addL556,r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨_,c80dw,⟨r28,r29,r30,r31,_⟩,r32⟩|⟨_,_,p79r,newL9x807,addL299,addL302,r33,r34,⟨⟨r35,r36,r37,r38,_⟩,r39⟩⟩|⟨c80dy,fresh357,_,_,newL9x463,newL9x845,addL664,r40,r41,r42,h2⟩
 ·exact l8P base gate (cash:=cash) addL372 r0 r1 r2 r3 r4
 ·exact l8Q base gate (cash:=cash) fresh87 fresh90 more86 c80dr c80dv2 newL9x196 range79 addL83 r5 r6 r7 r8 r9 r10 r11 r12
 ·exact l8R base gate (cash:=cash) fresh128 addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13
 ·exact l8S base gate (cash:=cash) fresh166 c80dt addL485 r14 r15 r16 r17 r18
 ·exact l8T base gate (cash:=cash) addL183 addL192 r19 r20 r21 r22
 ·exact l8U base gate (cash:=cash) c80dv addL228 newL9x349 addL556 r23 r24 r25 r26 r27
 ·exact l8V base gate (cash:=cash) c80dw r28 r29 r30 r31 r32
 ·exact l8W base gate (cash:=cash) addL299 addL302 r33 r34 r35 r36 r37 r38 r39
 ·exact l8X base gate (cash:=cash) fresh357 c80dy newL9x463 r40 r41 r42 h2
theorem uBSH{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:Xu x z)(fit:aku x z)
 (mv:ay8 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(pay:uwU x z db (2*dt+du) dt cash)(cover:cash<=back) :
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with ⟨addL372,r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨_,_,_,_,_,addL411,newL9x196,range79,addL83,r11,r12,l76⟩|⟨_,more495,c80m,p79m,newL9x598,addL118,addL121,addL449,r13,m76⟩⟩⟩|⟨_,_,more538,c80n,p79n,newL9x638,addL485,r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨more582,c80o,p79o,addL183,addL192,⟨r19,r20,r21⟩,r22⟩|⟨_,addL228,newL9x349,addL556,r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨more664,_,⟨r28,r29,r30,r31,q76⟩,r32⟩|⟨more712,c80r,p79r,newL9x807,addL299,addL302,r33,r34,⟨⟨r35,r36,r37,r38,r76⟩,r39⟩⟩|⟨_,_,more758,c80s,newL9x463,newL9x845,addL664,r40,r41,r42,_⟩
 ·exact l9b gate fit mv bound cover addL372 r0 r1 r2 r3 r4
 ·exact l9c gate fit mv bound cover addL411 addL83 r5 r6 r7 r8 r9 r10 r11 r12 l76
 ·exact l9d gate fit mv bound cover more495 c80m p79m newL9x598 addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13 m76
 ·exact l9e gate fit mv bound cover more538 c80n p79n newL9x638 addL485 r14 r15 r16 r17 r18
 ·exact l9f gate fit mv bound cover more582 c80o p79o addL183 addL192 r19 r20 r21 r22
 ·exact l9g gate fit mv bound cover addL228 addL556 r23 r24 r25 r26 r27
 ·exact l9h gate fit mv bound cover more664 r28 r29 r30 r31 r32 q76
 ·exact l9i gate fit mv bound cover more712 c80r p79r newL9x807 addL299 addL302 r33 r34 r35 r36 r37 r38 r39 r76
 ·exact l9j gate fit mv bound cover more758 c80s newL9x845 addL664 r40 r41 r42
end ProximityPrize.SubmissionBinaryLower.T60
