import ProximityPrize.SubmissionBinaryLower.ExpenseGoal69
import ProximityPrize.SubmissionBinaryLower.SiteCuts77
import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.Price72
set_option Elab.async false
set_option linter.all false
noncomputable section
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdo {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r59:56*0+55*0<=(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r60:55*0+55*0<=55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r61:519*0+519*0<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r62:256<=yDegree x)
 (r63:yDegree x<=8192)
 (r64:166*0+146*0<=20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8))
 (r65:7490*0+6612*0<=878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8))
 (r66:169913*0+150001*0<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r67:86*0+76*0<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r68:6495*0+5743*0<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r69:25*0+25*0<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r65]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r63,r66]
 ·linarith only[r62,r64,r65,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r63,r66]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r63,r66]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r63,r65]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r63,r65]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short63,r63,r66]
 ·rcases base.row.first with h|h
  ·unfold terminalSmall.uAoe at h
   linarith only[r63,r65,r66,n0,n1,p8,p9,p10,p11,p12,p13,p14,p15,h,gate.crossFour68]
  ·unfold terminalSmall.uAof at h
   linarith only[r63,r65,r66,n0,n1,p8,p9,p10,p11,p13,p14,p15,h,gate.crossFour68]
 ·linarith only[r63,r64,r65,n0,n1,n3,p9,p10,p15,p17,gate.short41b]
 ·linarith only[r63,r66,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r63,r65,r66,n0,n1,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdp {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (f105:5663*0+5006*0<=657*(x 10/2)+4349*uDegree x+(-4999)*yDegree x+(-2919)*qDegree x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(yDegree x)+1461*((x 18-x 19)/2+yDegree x/4)+329*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r70:519*0+519*0<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r71:8448<=yDegree x)
 (r72:58*0+51*0<=7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r73:169913*0+150001*0<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r74:705*0+623*0<=82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8))
 (r75:86*0+76*0<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r76:6495*0+5743*0<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r77:125*0+125*0<=125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r70 r71 r72 r73 r74 r75 r76 r77 f105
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,base.short39,r71,r76]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r73,r75]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross3,r73,r75]
 ·linarith only[f105,r71,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.cross13,r71,r72,r75]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r71,r76]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r71,r76]
 ·linarith only[r71,n0,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,f105]
 ·rcases base.row.first with h|h
  ·unfold terminalSmall.uAoe at h
   linarith only[f105,r71,r72,n0,n1,p8,p9,p10,p12,p13,p14,p15,p17,h,gate.crossFour68]
  ·unfold terminalSmall.uAof at h
   linarith only[f105,r71,r72,n0,n1,p8,p9,p10,p13,p14,p15,p17,h,gate.crossFour68]
 ·linarith only[r71,r76,n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b]
 ·linarith only[f105,r71,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx0,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r71,r73,r74,n0,p9,p10,p14,p15,p17,op1,op3,d1,base.hz]
theorem uCdc {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r78:51*0+50*0<=(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r79:6140*0+5424*0<=716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8))
 (r80:8*0+7*0<=1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r81:1970*0+1970*0<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r82:512<=yDegree x)
 (r83:yDegree x<=3584)
 (r84:154*0+136*0<=18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8))
 (r85:85*0+75*0<=10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r86:44078*0+38916*0<=5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8))
 (r87:25*0+25*0<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,base.short39,r79,r82,r85]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.wr72,r79,r83,r85]
 ·linarith only[r79,r82,r86,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour68]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short63,r80,r83]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op1,r79,r83,r85]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.crossEven73,r79,r80]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,odd,op1,r79,r80]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r79,r83,r85]
 ·rcases base.row.first with h|h
  ·unfold terminalSmall.uAoe at h
   linarith only[r79,r83,r84,r85,r86,n0,p8,p9,p10,p12,p13,p15,p17,h,gate.crossPlus73]
  ·unfold terminalSmall.uAof at h
   linarith only[r79,r83,r84,r85,r86,n0,p8,p9,p10,p13,p15,p17,h,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,odd,gate.short41b,r84]
 ·linarith only[r83,r85,r86,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r82,r84,r85,r86,n0,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdd {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (f183:11326*0+10006*0<=1320*(x 10/2)+8686*uDegree x+(-9999)*yDegree x+(-5906)*qDegree x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(yDegree x)+2954*((x 18-x 19)/2+yDegree x/4)+661*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r88:70564*0+62376*0<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))
 (r89:1970*0+1970*0<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r90:4096<=yDegree x)
 (r91:86*0+76*0<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r92:880943*0+778320*0<=102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8))
 (r93:62*0+62*0<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r88 r89 r90 r91 r92 r93 f183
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[f183,r88,r90,n0,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·linarith only[f183,r88,r90,n0,p8,p9,p10,p11,p14,p15,op3,base.hz]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r90,r91]
 ·linarith only[f183,r88,r90,n0,p8,p9,p10,p11,p14,p15,op1,base.hz]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.cross13,gate.crossFour68,r88,r90,r91]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r90,r91,r92]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r90,r91]
 ·linarith only[r88,r90,n0,p8,p9,p10,p11,p14,p15,gate.short41b,f183]
 ·linarith only[r88,r90,r91,r92,n0,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68]
 ·linarith only[n0,n3,p9,p10,p14,p15,p17,gate.short41b,r90,r91,r92]
 ·linarith only[f183,r88,n0,n1,p8,p9,p10,p11,p14,p15,p17,op1,mx1,base.hz,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r88,r90,r91,r92,n0,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCeI {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:8231*db+8230*(2*dt+du)<=1*(x 10/2)+8229*uDegree x+(-8226)*yDegree x+(-4957)*qDegree x+8959*(x 4+x 5)+(-9999)*x 6-105760+10001*((400+2*yDegree x)/5)+2480*((x 18-x 19)/2+yDegree x/4)+577*((6*(x 18-x 19)+yDegree x)/8)+144*cash)
 (f229:EdgeLow128Price76 x db (2*dt+du) cash)
 (r59:56*db+55*(2*dt+du)<=(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r60:55*db+55*(2*dt+du)<=55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r61:519*db+519*(2*dt+du)<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r62:256<=yDegree x)
 (r63:yDegree x<=8192)
 (r64:166*db+146*(2*dt+du)<=20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8))
 (r65:7490*db+6612*(2*dt+du)<=878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8))
 (r66:169913*db+150001*(2*dt+du)<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r67:86*db+76*(2*dt+du)<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r68:6495*db+5743*(2*dt+du)<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r69:25*db+25*(2*dt+du)<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (edge77:EdgeWork77 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r65]
 ·linarith only[n1,n3,p8,p10,p11,p14,p15,s,gate.short41b,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r65]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[base.hz,n0,p8,p10,p11,p14,p15,gate.short41b,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r63,r66]
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,odd,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r59,d0]
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r59,r66,r69,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   rcases edge77 with ⟨tri,⟨feeWide,feeLow⟩|⟨feeBig,capY,feeAll⟩⟩
   ·simp only [EdgeFee77,qDegree,uDegree,yDegree] at feeWide feeLow
    rcases tri with tri|tri
    ·have impossible:(19437531491158897679946452726326137113856:ℚ)<=0:=by
      linear_combination 43314081072821535339276287919609690912*n0+10887562783837191701851955272693271680*n1+2361635735110073150548123765470929920*p8+50703221139106119598493012934624698240*p9+5294667973855249041352825169539294400*p10+2361635735110073150548123765470929920*p12-4723271470220146301096247530941859840*p13+14256117438986192122680489883878761760*p14+49676922860482655970803041673407587200*p15+4723271470220146301096247530941859840*p16+21975938900137929122841684480*gate.g77.uCeS38+7600035436335427783182747213311959040*mv.un+1026298278623463627689971261217111040*mv.ht+44382254886627406929450216503868292800*mv.roof.lbs+2708250029293113824453180001477804160*mv.roof.lk+2361635735110073150548123765470929920*cover+5624108373780869772321225234377600*r65+24032387826768982965464255080960*r66+151237075669753200613810529320980990112*jn+20646348349272605220853727095168000000*lm+43843299579302856563140338332006400000*gm+17643878100068331569623723168*d3+728091546821315587562540585632*w77.gG2phi1110+4723271470220146301096247530941859840*tri+131327182251009829877191383711036045*feeWide+83366975486269547445365322240866675*feeLow
     norm_num at impossible
    ·have impossible:(42284458504669562970036122623325703573120:ℚ)<=0:=by
      linear_combination 43314081072821535339276287919609690912*n0+10887562783837191701851955272693271680*n1+52160037609853025808877273153672302016*p9+7504891663004771031583720846157408288*p14+47315287125372582820254917907936657280*p15+1013977152880637395000260753389746816*p17+21975938900137929122841684480*gate.g77.uCeS38+7600035436335427783182747213311959040*mv.un+1918796417243804335164124299813072960*mv.sn+1026298278623463627689971261217111040*mv.ht+1918796417243804335164124299813072960*mv.ha+47315287125372582820254917907936657280*mv.roof.lbs+2361635735110073150548123765470929920*cover+5624108373780869772321225234377600*r65+24032387826768982965464255080960*r66+151237075669753200613810529320980990112*jn+20646348349272605220853727095168000000*lm+43843299579302856563140338332006400000*gm+17643878100068331569623723168*d3+728091546821315587562540585632*w77.gG2phi1110+3375612887990710545548384518860676736*tri+82640457904989966239474299304391669*feeWide+132053699832289411083082406647511051*feeLow
     norm_num at impossible
   ·simp only [EdgeBig77,EdgeFee77,qDegree,uDegree,yDegree] at feeBig capY feeAll
    rcases tri with tri|tri
    ·unfold EdgeLow128Price76 at f229
     simp only [qDegree,uDegree,yDegree] at f229
     rcases f229 with h|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,h⟩
     ·have impossible:(3328:ℚ)<=0:=by
       linear_combination h+capY
      norm_num at impossible
     ·have impossible:(2048:ℚ)<=0:=by
       linear_combination hi+capY
      norm_num at impossible
     ·have impossible:(256:ℚ)<=0:=by
       linear_combination hi+capY
      norm_num at impossible
     ·have impossible:(1021809389676122100965813531769856423410901754880:ℚ)<=0:=by
       linear_combination 4329444334673377278848620055833344841011707540*n0+1398647159008176807033544185251042864699374680*n1+106683856625219222789663599232132446605964800*p8+4794891624480706151390387328838770298743916800*p9+202784541868604143471227612385729393592652800*p10+106683856625219222789663599232132446605964800*p12-213367713250438445579327198464264893211929600*p13+1141179896981440778251961379859257290979993600*p14+4690539172037374620850174246018686663814956800*p15+213367713250438445579327198464264893211929600*p16+2234480137733491916815419722295520000*gate.g77.uCeS38+807889285358017678142469907726879171856960000*mv.un+104352452443331530540213082820083634928960000*mv.ht+4487754630168770477378946633632957270222304000*mv.roof.lbs+68083081198605511674963232478853282085798400*mv.roof.lk+204998331065396749725026870600797193214080000*cover+67214856200581613287416381426450847667200*h+6835021471525233112527071543605871500800*r66+13148917837737599323159151365075997148373254500*jn+2173331437733086436400762698614348407680000000*lm+3272943009337702377461395765938866452464000000*gm+140874130812670394128281391271760067*d1+1388343852386705297791265588592342907*d3+64289477878905771227837147694309891020*w77.gG2phi1110+213367713250438445579327198464264893211929600*tri+3184592735081170829542196992003953630028800*feeBig
      norm_num at impossible
     ·have impossible:(2593843837571435097931343012932450888816:ℚ)<=0:=by
       linear_combination 3400577707438211538095138794901099262*n0+1234115938079634142923979358623084280*n1+155601655186994548708535689530044880*p8+3397577222098179488789052018306324280*p9+349852379505290123983127410527596740*p10+155601655186994548708535689530044880*p12-311203310373989097417071379060089760*p13+992419354899826225227625409409745910*p14+3328701778041351109904075826620194040*p15+311203310373989097417071379060089760*p16+1474817391628940753792374880*gate.g77.uCeS38+510609183806662456038369055955018240*mv.un+68875444056828378884976191686130240*mv.ht+2978849398536060985920948416092597300*mv.roof.lbs+177875495270236327059620827981336760*mv.roof.lk+157924067950979541972842192358851520*cover+1577421391391808162968825493633597455*lo+190869014655341200719694336049800*r65+9449979694309114096391624593760*r66+10107346354219865985317489501082850662*jn+1387232827321897515393773172648000000*lm+2922139962614768860745545273910400000*gm+1179703160440528911986049318*d3+48702504273754167412418440902*w77.gG2phi1110+311203310373989097417071379060089760*tri+4644825527969986528613005657613280*feeBig
      norm_num at impossible
    ·have impossible:(8740798356506389240302958628800734672:ℚ)<=0:=by
      linear_combination 142080840631620825706184356553893299*n0+37397693392723829354479374455968060*n1+108890381229674236192531054157614536*p9+17070406389473381891976362992137288*p14+98864463515598509026213386467150320*p15+2074220927575299642727212989698256*p17+46587586283684582068707760*gate.g77.uCeS38+16177906180900100546939318621320480*mv.un+3959090356022330898840846258474040*mv.sn+2175686773859181099821556962344480*mv.ht+3959090356022330898840846258474040*mv.ha+98864463515598509026213386467150320*mv.roof.lbs+4940200187083009387593004416335040*cover+5814294288302495658683523641600*r65+296412139511843507248807359520*r66+355404609342030308094831985778926599*jn+6792884001242360225775697802130000*lm+91248921231612773328592673792400000*gm+36628765844981779444336236*d3+24351252136877083706209220451*w77.gG2center12+6941771111907088304032084988146016*tri+145300005502441452576264835774560*feeBig+56249593999927066348621500027983676*capY
     norm_num at impossible
  ·linarith only[bound,cover,r59,r63,r66,n0,n3,p8,p9,p10,p11,p14,p15,jn,jt,gate.short41b,mv.un,mv.sn,mv.ha]
theorem uCeJ {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:82344*db+82344*(2*dt+du)<=0*(x 10/2)+82344*uDegree x+(-82344)*yDegree x+(-48957)*qDegree x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(yDegree x)+24479*((x 18-x 19)/2+yDegree x/4)+5692*((6*(x 18-x 19)+yDegree x)/8)+1423*cash)
 (f269:EdgeMid128Price76 x db (2*dt+du) cash)
 (r70:519*db+519*(2*dt+du)<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r71:8448<=yDegree x)
 (r72:58*db+51*(2*dt+du)<=7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r73:169913*db+150001*(2*dt+du)<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r74:705*db+623*(2*dt+du)<=82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8))
 (r75:86*db+76*(2*dt+du)<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r76:6495*db+5743*(2*dt+du)<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r77:125*db+125*(2*dt+du)<=125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*cash)
 (edge77:EdgeWork77 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r70 r71 r72 r73 r74 r75 r76 r77 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r71,r76]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r71,r76]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r71,r75,r77,d0]
  ·linarith only[bound,cover,extra75,r71,r75,r77,n0,n1,p8,p9,p10,p11,p14,p15,nn,tn,un,d0]
  ·linarith only[nn,n0,n1,p9,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,cover,r70,r71,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   rcases edge77 with ⟨tri,⟨feeWide,feeLow⟩|⟨feeBig,capY,feeAll⟩⟩
   ·simp only [EdgeFee77,qDegree,uDegree,yDegree] at feeWide feeLow
    rcases tri with tri|tri
    ·have impossible:(442211158254932766623113706393550096208:ℚ)<=0:=by
      linear_combination 894819574190747718266710848981864426*n0+187924685408805452093589119311607520*n1+51516588985643376316382369110628160*p8+1107054501983560135826079356699760120*p9+114223496716720313384330278349940300*p10+51516588985643376316382369110628160*p12-103033177971286752632764738221256320*p13+309721680624777418191816355429661010*p14+1084778381608900949486723414708326200*p15+103033177971286752632764738221256320*p16+2403304676279666020249920*gate.g77.gG2tightgater35d45+166537758267664039369253688897937920*mv.un+22276120374659186339355941991433920*mv.ht+970554884892180636102393136358385900*mv.roof.lbs+58329899761960384532347932966595080*mv.roof.lk+51516588985643376316382369110628160*cover+581328657243623950988892663918654275*r71+924667642856407164335824355412840*r75+142836599860846672102842582950880*r76+3297983063665404678296420200043409546*jn+451587026134859869604147040984000000*lm+954620382241340088052175108323200000*gm+384854339975090418322894794*d3+15885215968614083250442788666*w77.gG2phi1110+103033177971286752632764738221256320*tri+4683326271422125119671124464602560*feeWide
     norm_num at impossible
    ·have impossible:(1062946443506864159945440550600287105384:ℚ)<=0:=by
      linear_combination 894819574190747718266710848981864426*n0+187924685408805452093589119311607520*n1+1138981467881812252180746824637245148*p9+162749907154449161219559496377515394*p14+1033261792623257573170341045597698040*p15+21969297749520752169746060415444648*p17+2403304676279666020249920*gate.g77.gG2tightgater35d45+166537758267664039369253688897937920*mv.un+41558920836912012131460961588587780*mv.sn+22276120374659186339355941991433920*mv.ht+41558920836912012131460961588587780*mv.ha+1033261792623257573170341045597698040*mv.roof.lbs+51516588985643376316382369110628160*cover+654814543978788079475021093444727083*r71+924667642856407164335824355412840*r75+142836599860846672102842582950880*r76+3297983063665404678296420200043409546*jn+451587026134859869604147040984000000*lm+954620382241340088052175108323200000*gm+384854339975090418322894794*d3+15885215968614083250442788666*w77.gG2phi1110+73485886735164128486128429526072808*tri+4683326271422125119671124464602560*feeWide
     norm_num at impossible
   ·simp only [EdgeBig77,EdgeFee77,qDegree,uDegree,yDegree] at feeBig capY feeAll
    rcases tri with tri|tri
    ·have impossible:(340341604219162352936474955277782093392:ℚ)<=0:=by
      linear_combination 387426097685268810152015863251594954*n0+23546743833089135830645560860614880*n1+26148571682106865251497111594030960*p8+571372775102574896863906615152985160*p9+58285802028255691636948496831461980*p10+26148571682106865251497111594030960*p12-52297143364213730502994223188061920*p13+165532236935826575250395949198890490*p14+559861735075990960358900431016307080*p15+52297143364213730502994223188061920*p16+1241892028748513145462080*gate.g77.gG2tightgater35d45+86139313976875335696398777230574080*mv.un+11511040026583936505006184136678080*mv.ht+501575933047735268721951934184845100*mv.roof.lbs+29580476844266618911630140522096520*mv.roof.lk+26538848871392042344803038632747840*cover+555732542117089822957910818183709935*r71+3200399928764779100605844733117160*r75+36112971277773200554789672490720*r76+1698094814721301814896205206543312234*jn+233592753457468520154381988696000000*lm+490368886580303405155054902140800000*gm+198235950505356292271354026*d3+8185405400070417548965744154*w77.gG2phi1110+52297143364213730502994223188061920*tri+780554378570354186611854077433760*feeBig
     norm_num at impossible
    ·have impossible:(655367243798374407861058236637547377224:ℚ)<=0:=by
      linear_combination 387426097685268810152015863251594954*n0+23546743833089135830645560860614880*n1+587760175607697598501217194136336476*p9+90943474161063451082150825164377578*p14+533713163393884095107403319422276120*p15+11145809705274696832625450423225496*p17+1241892028748513145462080*gate.g77.gG2tightgater35d45+86139313976875335696398777230574080*mv.un+20906980882258860446811983033905140*mv.sn+11511040026583936505006184136678080*mv.ht+20906980882258860446811983033905140*mv.ha+533713163393884095107403319422276120*mv.roof.lbs+26538848871392042344803038632747840*cover+593026923504471385042033380200966391*r71+3200399928764779100605844733117160*r75+36112971277773200554789672490720*r76+1698094814721301814896205206543312234*jn+233592753457468520154381988696000000*lm+490368886580303405155054902140800000*gm+198235950505356292271354026*d3+8185405400070417548965744154*w77.gG2phi1110+37294381387381562084122562017256456*tri+780554378570354186611854077433760*feeBig
     norm_num at impossible
  ·linarith only[bound,cover,r73,r75,r76,r77,n0,p8,p9,p10,p11,p14,p15,jt,lm,gn,nn,target,base.hz,gate.cross15,mv.un,mv.sn,mv.ha]
theorem uCd6 {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:8217*db+8216*(2*dt+du)<=1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(yDegree x/3)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*cash)
 (r78:51*db+50*(2*dt+du)<=(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r79:6140*db+5424*(2*dt+du)<=716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8))
 (r80:8*db+7*(2*dt+du)<=1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r81:1970*db+1970*(2*dt+du)<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r82:512<=yDegree x)
 (r83:yDegree x<=3584)
 (r84:154*db+136*(2*dt+du)<=18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8))
 (r85:85*db+75*(2*dt+du)<=10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r86:44078*db+38916*(2*dt+du)<=5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8))
 (r87:25*db+25*(2*dt+du)<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (edge77:EdgeWork77 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r78 r79 r80 r81 r82 r83 r84 r85 r86 r87 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r82,r86]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r82,r86]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,p8,p9,p10,p11,p14,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,cover,r81,r85,d0]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r78,r82,r85,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r78,r82,r85,r86,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   rcases edge77 with ⟨tri,⟨feeWide,feeLow⟩|⟨feeBig,capY,feeAll⟩⟩
   ·simp only [EdgeFee77,qDegree,uDegree,yDegree] at feeWide feeLow
    rcases tri with tri|tri
    ·have impossible:(1085999197712798823411975517244498535880522208:ℚ)<=0:=by
      linear_combination 872284917737615101470346235417564776256481*n0+137578816846113935942100856313310636133760*p8+1376038991741354509460458581923666523527200*p9+68953287405293956492252238405168331326480*p10+63879690043213651133667952198816859673760*p12-127759380086427302267335904397633719347520*p13+287764212251946501639336715839654844926440*p14+1348266230501891355208752624929041479686080*p15+127759380086427302267335904397633719347520*p16+2996320985764184670044862217120*gate.g77.gG2tightgater35d45+207979647293741661619112312518558096485120*mv.un+27772761239463154251705956994625043841120*mv.ht+73699126802900284808432904114493776460000*mv.roof.ldet+1279312943096597398716500386523873148359600*mv.roof.lbs+63879690043213651133667952198816859673760*cover+93458269885125798816413414538287578761140*r83+7172924251657486829251463747100712063040*r84+3542351235173538684684126458964497440*r86+4097896458062626788542105126268935795045281*jn+561186963598154276597719560043198684000000*lm+1184643443310651660206555438543983083200000*gm+467312134634094151890069829938058*d3+10539733984727634574617573800223*d5+19725246175147469356379339153241441*w77.gG2phi1110+127759380086427302267335904397633719347520*tri+5807244549383059193969813836256078152160*feeLow
     norm_num at impossible
    ·have impossible:(1413469107289558581920017263606977745945056704:ℚ)<=0:=by
      linear_combination 872284917737615101470346235417564776256481*n0+1414696898732655886855514170402450913909072*p9+104973305427073624995160468916696871125416*p14+1284386540458677704075084672730224620012320*p15+27515763369222787188420171262662127226752*p17+2996320985764184670044862217120*gate.g77.gG2tightgater35d45+207979647293741661619112312518558096485120*mv.un+52737546421135060927032534982694596518640*mv.sn+27772761239463154251705956994625043841120*mv.ht+52737546421135060927032534982694596518640*mv.ha+1284386540458677704075084672730224620012320*mv.roof.lbs+63879690043213651133667952198816859673760*cover+2062816472689360494325291076808591860628*r83+7172924251657486829251463747100712063040*r84+3542351235173538684684126458964497440*r86+4097896458062626788542105126268935795045281*jn+561186963598154276597719560043198684000000*lm+1184643443310651660206555438543983083200000*gm+467312134634094151890069829938058*d3+10539733984727634574617573800223*d5+19725246175147469356379339153241441*w77.gG2phi1110+91395453412436438322088123461478986900512*tri+5807244549383059193969813836256078152160*feeLow
     norm_num at impossible
   ·simp only [EdgeBig77,EdgeFee77,qDegree,uDegree,yDegree] at feeBig capY feeAll
    rcases tri with tri|tri
    ·have impossible:(512:ℚ)<=0:=by
      linear_combination r83+capY
     norm_num at impossible
    ·have impossible:(512:ℚ)<=0:=by
      linear_combination r83+capY
     norm_num at impossible
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r79,r81,r83,r85,jn]
theorem uCd7 {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (f348:EdgeHigh256Price76 x db (2*dt+du) cash)
 (r88:70564*db+62376*(2*dt+du)<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))
 (r89:1970*db+1970*(2*dt+du)<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r90:4096<=yDegree x)
 (r91:86*db+76*(2*dt+du)<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r92:880943*db+778320*(2*dt+du)<=102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8))
 (r93:62*db+62*(2*dt+du)<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (edge77:EdgeWork77 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r88 r89 r90 r91 r92 r93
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r90,r92]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r90,r92]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[bound,cover,r88,r89,r90,r93,n0,n1,p8,p9,p10,p11,p14,p15,nn,tn,un,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,cover,r88,r89,r90,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,r88,r89,r90,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   rcases edge77 with ⟨tri,⟨feeWide,feeLow⟩|⟨feeBig,capY,feeAll⟩⟩
   ·simp only [EdgeFee77,qDegree,uDegree,yDegree] at feeWide feeLow
    rcases tri with tri|tri
    ·have impossible:(4208793640384135541546038799661127033976:ℚ)<=0:=by
      linear_combination 3719601483117393259108538892829664247*n0+265497854890110573371204178916757280*p8+5850427888449459400490288781124952980*p9+587786586404884712637596215814784290*p10+265497854890110573371204178916757280*p12-530995709780221146742408357833514560*p13+1620434244492866758215170645959862910*p14+5731375259669140613883609209512548340*p15+530995709780221146742408357833514560*p16+1273043136168368129113167920*gate.g77.gG2sweep50d45+882644991016637919873489558989072640*mv.un+119052628780318786606679571612404640*mv.ht+5143588673264255901246012993697764050*mv.roof.lbs+298220085918870752417939439904530860*mv.roof.lk+271345516371411422632998789398522720*cover+171990043567672037111606190640160*r89+1434092231125903454929240638320268435*r90+26894320258331563431109725267641360*r91+3191262867528973724455352378440*r92+17352510236001258475368607274281070807*jn+2398967567357078854541755613828000000*lm+4998184569404774550888055958574400000*gm+2026608761653270691753095223*d3+83714797714589448438054065847*w77.gG2phi1110+530995709780221146742408357833514560*tri+24136168626373688488291288992432480*feeLow
     norm_num at impossible
    ·have impossible:(5757692349681694045322428536139883082236:ℚ)<=0:=by
      linear_combination 3719601483117393259108538892829664247*n0+6017038589860164868130093402374317818*p9+863951358389053081157104840597833094*p14+5465877404779030040512405030595791060*p15+112743588161796265157828723764257628*p17+1273043136168368129113167920*gate.g77.gG2sweep50d45+882644991016637919873489558989072640*mv.un+211630741641201370889228281431650070*mv.sn+119052628780318786606679571612404640*mv.ht+211630741641201370889228281431650070*mv.ha+5465877404779030040512405030595791060*mv.roof.lbs+271345516371411422632998789398522720*cover+171990043567672037111606190640160*r89+1812333674177810293458273541001283343*r90+26894320258331563431109725267641360*r91+3191262867528973724455352378440*r92+17352510236001258475368607274281070807*jn+2398967567357078854541755613828000000*lm+4998184569404774550888055958574400000*gm+2026608761653270691753095223*d3+83714797714589448438054065847*w77.gG2phi1110+378241443051906838529032902681014908*tri+24136168626373688488291288992432480*feeLow
     norm_num at impossible
   ·simp only [EdgeBig77,EdgeFee77,qDegree,uDegree,yDegree] at feeBig capY feeAll
    unfold EdgeHigh256Price76 at f348
    simp only [qDegree,uDegree,yDegree] at f348
    rcases f348 with h|h
    ·rcases tri with tri|tri
     ·have impossible:(15040127884156669313135470439210411475993609:ℚ)<=0:=by
       linear_combination 37384839543103998853871973990755216996633*n0+2395541271702330867440681549515545421560*p8+60376258580361939189125402326586877904980*p9+5197409376764700057408709825047622736070*p10+2395541271702330867440681549515545421560*p12-4791082543404661734881363099031090843120*p13+16747365710258364938153136014087968823010*p14+59130661002312512608066405564704092140020*p15+4791082543404661734881363099031090843120*p16+26671755024366429622317637877520*gate.g77.uCeS38+9339120721685657311790317629639412616960*mv.un+1245597578049426581058996761882785764960*mv.ht+53933251625547812550657695739656469403950*mv.roof.lbs+2499379543744126046416350349464826349140*mv.roof.lk+2751159212448130918309504547237801618080*cover+57305711071645397040503081012936226464865*h+352425932410871968065620658842901840*r88+9407752747263508578037954037697813760*r89+20590857341025232338865544218391320*r92+174968548966017040885756170767208147418153*jn+25392248661602707101169799672658172000000*lm+49106326156591731413829127298243025600000*gm+20522723204146503543060473852617*d3+851140344914166821995393767514153*w77.gG2phi1110+4791082543404661734881363099031090843120*tri+71508694677681518431065120881061057360*feeBig
      norm_num at impossible
     ·have impossible:(30589941087676464642112771617478355402419209:ℚ)<=0:=by
       linear_combination 37384839543103998853871973990755216996633*n0+62027493638004588476301066456833503401510*p9+9998314840675120437728960155464729271610*p14+56735119730610181740625724015188546718460*p15+978984163089291382771406379796074354140*p17+26671755024366429622317637877520*gate.g77.uCeS38+9339120721685657311790317629639412616960*mv.un+1723290377148972963036423799064994279170*mv.sn+1245597578049426581058996761882785764960*mv.ht+1723290377148972963036423799064994279170*mv.ha+56735119730610181740625724015188546718460*mv.roof.lbs+2751159212448130918309504547237801618080*cover+60680236506437019290715168942247846240565*h+352425932410871968065620658842901840*r88+9407752747263508578037954037697813760*r89+20590857341025232338865544218391320*r92+174968548966017040885756170767208147418153*jn+25392248661602707101169799672658172000000*lm+49106326156591731413829127298243025600000*gm+20522723204146503543060473852617*d3+851140344914166821995393767514153*w77.gG2phi1110+3374525434791622250212087929311619775700*tri+71508694677681518431065120881061057360*feeBig
      norm_num at impossible
    ·linarith only[nn,cover,r90,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.dn,mv.un,mv.roof.lbs,mv.roof.lk,h]
  ·linarith only[bound,cover,r89,r90,r91,n0,p8,p9,p10,p11,p14,p15,jn,jt,lm,gn,nn,target,base.hz,gate.cross15,mv.un,mv.sn,mv.ha]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdk {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r25:6*0+5*0<=(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r26:39*0+39*0<=39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*cash)
 (r27:2560<=yDegree x)
 (r28:yDegree x<=9344)
 (r29:17*0+15*0<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r30:41*0+36*0<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r31:6697*0+5899*0<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r32:8559*0+7520*0<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r25 r26 r27 r28 r29 r30 r31 r32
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.wr72,r28,r32]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,gate.wr72,r25,r28,r32]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,gate.crossPlus73,r25,r28,r32]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r25,r28]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r25,r28]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r28,r32]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r28,r32]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r25,r28]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossPlus73,r28,r32]
 ·linarith only[n0,n1,n3,p9,p10,p15,p17,gate.short41b,r28,r29]
 ·linarith only[r25,r28,n0,n1,p8,p9,p10,p11,p15,p17,odd,mx1,base.hz,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r28,r29,r31,n0,n1,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdl {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r33:39*0+39*0<=39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r34:22*0+19*0<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r35:45*0+45*0<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r36:9472<=yDegree x)
 (r37:yDegree x<=11904)
 (r38:17*0+15*0<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r39:41*0+36*0<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r40:6697*0+5899*0<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r41:8559*0+7520*0<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r33 r34 r35 r36 r37 r38 r39 r40 r41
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r34,r41]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r34,r41]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r34,r41]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r34,r36,r39]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r34,r41]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r37,r41]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r37,r40,r41]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short63,r34,r37,r41]
 ·linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r37,r41]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r37,r41]
 ·linarith only[r34,r37,r41,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r37,r41,n0,n1,n3,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdm {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r42:50*0+50*0<=50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r43:22*0+19*0<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r44:45*0+45*0<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r45:12032<=yDegree x)
 (r46:yDegree x<=14208)
 (r47:17*0+15*0<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r48:41*0+36*0<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r49:6697*0+5899*0<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r50:17598*0+15576*0<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r51:8559*0+7520*0<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8))
 (r52:25*0+25*0<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r48,r49]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r43,r49]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r46,r47]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r43,r45,r48]
 ·linarith only[r43,r45,r47,r51,n0,p8,p9,p10,p11,p14,p15,gate.crossFour73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,odd,gate.cross3,r48]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r46,r47]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r43,r45,r48]
 ·rcases base.row.first with h|h
  ·unfold terminalSmall.uAoe at h
   linarith only[r43,r48,r51,n0,n1,p8,p9,p10,p12,p13,p14,p15,p17,h,gate.crossPlus73]
  ·unfold terminalSmall.uAof at h
   linarith only[r43,r48,r51,n0,n1,p8,p9,p10,p13,p14,p15,p17,h,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r46,r51]
 ·linarith only[r43,r46,r51,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r43,r50,r51,n0,n1,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdn {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r53:107*0+107*0<=107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (r54:22*0+19*0<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r55:14336<=yDegree x)
 (r56:41*0+36*0<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r57:17598*0+15576*0<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r58:56*0+56*0<=56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r53 r54 r55 r56 r57 r58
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r55,r56]
 ·linarith only[r54,r55,r56,n0,p8,p9,p10,p11,p14,p15,op1,base.hz]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r55,r56]
 ·linarith only[r54,r55,r56,n0,p8,p9,p10,p11,p14,p15,base.hz,gate.crossPlus73]
 ·linarith only[r54,r55,r56,n0,p8,p9,p10,p11,p14,p15,gate.crossFour73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r55,r56]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r55,r56]
 ·linarith only[r54,r55,r56,n0,p8,p9,p10,p11,p14,p15,base.hz,gate.crossPlus73]
 ·rcases base.row.first with h|h
  ·unfold terminalSmall.uAoe at h
   linarith only[r54,r55,r56,n0,n1,p8,p9,p10,p12,p13,p14,p15,p17,h,gate.crossPlus73]
  ·unfold terminalSmall.uAof at h
   linarith only[r54,r55,r56,n0,n1,p8,p9,p10,p13,p14,p15,p17,h,gate.crossPlus73]
 ·linarith only[r55,r56,r57,n0,n3,p9,p10,p14,p15,p17,base.hz,gate.crossFour68]
 ·linarith only[r54,r56,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r54,r55,r56,r57,n0,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCeE {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:5004*db+5003*(2*dt+du)<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4517*(x 4+x 5)+(-6088)*x 6-32864+10001*(11*yDegree x/20)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*cash)
 (r25:6*db+5*(2*dt+du)<=(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r26:39*db+39*(2*dt+du)<=39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*cash)
 (r27:2560<=yDegree x)
 (r28:yDegree x<=9344)
 (r29:17*db+15*(2*dt+du)<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r30:41*db+36*(2*dt+du)<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r31:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r32:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r25 r26 r27 r28 r29 r30 r31 r32 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r25,r28]
 ·linarith only[n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,r25,r28]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[cover,extra75,r25,r28,n0,n1,n3,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r26,r28,r29,d0]
  ·linarith only[cover,extra75,r25,r28,n0,n1,n3,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   linarith only[cover,extra75,r25,r28,r32,n0,n1,p8,p9,p10,p11,p14,p15,jn,lm,gm,nn,target,d1,gate.crossFour68,mv.un,mv.sn,mv.ht,mv.ha]
  ·linarith only[n0,p9,p15,odd,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,mv.roof.lk,cover,r25,r26,r28,jn]
theorem uCeF {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:5004*db+5003*(2*dt+du)<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4509*(x 4+x 5)+(-6095)*x 6-32864+10001*(13*yDegree x/25)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*cash)
 (f595:50444*db+50152*(2*dt+du)<=292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((4550+yDegree x)/3)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*cash)
 (r33:39*db+39*(2*dt+du)<=39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r34:22*db+19*(2*dt+du)<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r35:45*db+45*(2*dt+du)<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r36:9472<=yDegree x)
 (r37:yDegree x<=11904)
 (r38:17*db+15*(2*dt+du)<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r39:41*db+36*(2*dt+du)<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r40:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r41:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r33 r34 r35 r36 r37 r38 r39 r40 r41 extra75 f595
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r37,r40]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r37,r40]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[cover,f595,r34,r35,r37,n0,n1,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0]
  ·linarith only[cover,f595,r34,r35,r37,n0,n1,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,cover,r33,r37,r40,d0]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   linarith only[nn,cover,r37,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,gate.wr72,mv.un,mv.roof.ldet,mv.roof.lbs,f595]
  ·linarith only[cover,r33,r34,r37,r41,n0,p8,p9,p11,p14,p15,op1,jn,jt,lm,gn,nn,target,mv.un,mv.sn,mv.ht,mv.ha,mv.hb]
theorem uCeG {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:503137*db+501049*(2*dt+du)<=2088*(x 10/2)+498961*uDegree x+(-501043)*yDegree x+(-308566)*qDegree x+455142*(x 4+x 5)+(-610751)*x 6-3291376+1000001*((4550+yDegree x)/3)+154284*((x 18-x 19)/2+yDegree x/4)+37515*((6*(x 18-x 19)+yDegree x)/8)+9118*cash)
 (r42:50*db+50*(2*dt+du)<=50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r43:22*db+19*(2*dt+du)<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r44:45*db+45*(2*dt+du)<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r45:12032<=yDegree x)
 (r46:yDegree x<=14208)
 (r47:17*db+15*(2*dt+du)<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r48:41*db+36*(2*dt+du)<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r49:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r50:17598*db+15576*(2*dt+du)<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r51:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8))
 (r52:25*db+25*(2*dt+du)<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p9,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.lk,r43,r49]
 ·linarith only[n1,n3,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r43,r49]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[bound,cover,extra75,r42,r43,r46,n0,n1,p8,p9,p10,p11,p14,p15,nn,tn,un,d0]
  ·linarith only[bound,cover,extra75,r42,r43,r46,n0,n1,p8,p9,p10,p11,p14,p15,nn,tn,un,d0]
  ·linarith only[nn,n0,n1,n3,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r42,r46,r51,d0]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   linarith only[bound,cover,extra75,r46,r50,n0,n3,p8,p9,p10,p11,p14,p15,jn,lm,gm,nn,target,d1,gate.short41b,mv.un,mv.sn,mv.ha]
  ·linarith only[n0,p10,p14,p15,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r42,r45,jn]
theorem uCeH {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:8036*db+8018*(2*dt+du)<=18*(x 10/2)+8000*uDegree x+(-8010)*yDegree x+(-4853)*qDegree x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+yDegree x)/3)+2428*((x 18-x 19)/2+yDegree x/4)+592*((6*(x 18-x 19)+yDegree x)/8)+146*cash)
 (f676:EdgeWide64Price76 x db (2*dt+du) cash)
 (r53:107*db+107*(2*dt+du)<=107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (r54:22*db+19*(2*dt+du)<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r55:14336<=yDegree x)
 (r56:41*db+36*(2*dt+du)<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r57:17598*db+15576*(2*dt+du)<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r58:56*db+56*(2*dt+du)<=56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (edge77:EdgeWork77 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r53 r54 r55 r56 r57 r58 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r55,r56]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r55,r56]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[bound,cover,extra75,r53,r54,r55,n0,n1,p8,p9,p10,p11,p14,p15,nn,tn,un,d0]
  ·linarith only[bound,cover,extra75,r53,r54,r55,n0,n1,p8,p9,p10,p11,p14,p15,nn,tn,un,d0]
  ·linarith only[bound,cover,extra75,r53,r54,r55,n0,n1,p8,p9,p10,p11,p14,p15,nn,tn,un,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   rcases edge77 with ⟨tri,⟨feeWide,feeLow⟩|⟨feeBig,capY,feeAll⟩⟩
   ·simp only [EdgeFee77,qDegree,uDegree,yDegree] at feeWide feeLow
    rcases tri with tri|tri
    ·have impossible:(72031622420977200363627469263470912:ℚ)<=0:=by
      linear_combination 35079064917085934225873585815464*n0+5633837878757466702485752403760*n1+2412107055849504507589999136640*p8+51197910583514062751530790654880*p9+5095626066131862898966551411600*p10+2412107055849504507589999136640*p12-4824214111699009015179998273280*p13+13988092373674807967176490916990*p14+50120926403852369610853009831200*p15+4824214111699009015179998273280*p16+23061266906152479668160*gate.g77.uCeS38+8041542217565042185812220039680*mv.un+1076984179661693140677780823680*mv.ht+45025300337720506711886458419600*mv.roof.lbs+2689362911126171166972150445920*mv.roof.lk+2412107055849504507589999136640*cover+26094456851206533110204780266355*r55+460728215022440613266613558000*r56+1520813425885330992883893720*r57+147786266054824084817870882742264*jn+25201324200829011269234016000000*lm+44598188461737119002397683200000*gm+17617714701261237288696*d3+2964659796990322298658336*w77.gG2phi1410+4824214111699009015179998273280*tri+219282459622682227962727194240*feeWide
     norm_num at impossible
    ·have impossible:(121235091461899109638899789740404832:ℚ)<=0:=by
      linear_combination 35079064917085934225873585815464*n0+5633837878757466702485752403760*n1+52610367498992167631006307788112*p9+7123290275185528682171632810686*p14+47708819348002865103263010694560*p15+1020293993395135134912429916512*p17+23061266906152479668160*gate.g77.uCeS38+8041542217565042185812220039680*mv.un+2019944133766534763026911919920*mv.sn+1076984179661693140677780823680*mv.ht+2019944133766534763026911919920*mv.ha+47708819348002865103263010694560*mv.roof.lbs+2412107055849504507589999136640*cover+29526857900451172752707209319507*r55+460728215022440613266613558000*r56+1520813425885330992883893720*r57+147786266054824084817870882742264*jn+25201324200829011269234016000000*lm+44598188461737119002397683200000*gm+17617714701261237288696*d3+2964659796990322298658336*w77.gG2phi1410+3432401049244639642502429053152*tri+219282459622682227962727194240*feeWide
     norm_num at impossible
   ·simp only [EdgeBig77,EdgeFee77,qDegree,uDegree,yDegree] at feeBig capY feeAll
    rcases tri with tri|tri
    ·have impossible:(677258196368615241209419356463414808:ℚ)<=0:=by
      linear_combination 138535505218914641761274750025971*n0+34919053388521433914136566366680*n1+8328173114954418575920342534840*p8+178493617413943171441748840315740*p9+19450202899516079568087228349770*p10+8328173114954418575920342534840*p12-16656346229908837151840685069680*p13+49528460814334023663471482389830*p14+174801627039722574044382433375420*p15+16656346229908837151840685069680*p16+398317910924811476320*gate.g77.gG2tightgater35d45+27687326512038155262057723024320*mv.un+3691990374220597397366406940320*mv.ht+155351424140206494476295205025650*mv.roof.lbs+10130748796027460452977177423980*mv.roof.lk+8452474206222394972575870035360*cover+3063025883592045264371711260320*r54+152403517420794534586589353224055*r55+2214483988255757022567844213400*r56+519255760159496043831028000179131*jn+86794357337219307163852379000000*lm+158480103886716160986511620800000*gm+61772525488281772372559*d3+10375545287583418890235459*w77.gG2phi1410+16656346229908837151840685069680*tri+248602182535952793311055001040*feeBig
     norm_num at impossible
    ·have impossible:(849564287090271878671086656422283148:ℚ)<=0:=by
      linear_combination 138535505218914641761274750025971*n0+34919053388521433914136566366680*n1+183411153808340470753310657969834*p9+25488545820032434900071789336622*p14+166473453924768155468462090840580*p15+3691784382196375805779503991764*p17+398317910924811476320*gate.g77.gG2tightgater35d45+27687326512038155262057723024320*mv.un+7102421102753495070138028872510*mv.sn+3691990374220597397366406940320*mv.ht+7102421102753495070138028872510*mv.ha+166473453924768155468462090840580*mv.roof.lbs+8452474206222394972575870035360*cover+3063025883592045264371711260320*r54+164423474917945328968289199750659*r55+2214483988255757022567844213400*r56+519255760159496043831028000179131*jn+86794357337219307163852379000000*lm+158480103886716160986511620800000*gm+61772525488281772372559*d3+10375545287583418890235459*w77.gG2phi1410+12019957497150794381699846526604*tri+248602182535952793311055001040*feeBig
     norm_num at impossible
  ·linarith only[nn,base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.un,mv.sn,mv.ha,cover,r53,r55,r56,jt,lm,gn,target]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCde {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r94:45*0+45*0<=45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r95:45*0+45*0<=45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r96:1024<=yDegree x)
 (r97:yDegree x<=3072)
 (r98:137*0+121*0<=16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8))
 (r99:93579*0+82645*0<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r100:88192*0+77882*0<=10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8))
 (r101:7925*0+7001*0<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r102:25*0+25*0<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r94 r95 r96 r97 r98 r99 r100 r101 r102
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r96,r101]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r96,r101]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r96,r101]
 ·linarith only[r96,r101,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·linarith only[r96,r98,r101,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour68]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r96,r98]
 ·linarith only[r96,r98,r99,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.wr72,r96,r99,r101]
 ·linarith only[r96,r98,r100,r101,n0,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68]
 ·linarith only[base.hz,n0,n3,p9,p10,p14,p15,p17,gate.short41b,gate.cross13,r96,r98]
 ·linarith only[r97,r101,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r96,r98,r99,r100,n0,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdf {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r103:50*0+50*0<=50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r104:4096<=yDegree x)
 (r105:86*0+76*0<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r106:93579*0+82645*0<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r107:7925*0+7001*0<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r108:62*0+62*0<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r103 r104 r105 r106 r107 r108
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r104,r107]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r104,r107]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[r104,r107,n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r104,r107]
 ·linarith only[r107,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx0,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r104,r107,n0,n1,n3,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdg {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (extra75:5664*0+5003*0<=661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r109:35*0+35*0<=35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (extra75:5664*0+5003*0<=661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r110:2048<=yDegree x)
 (r111:yDegree x<=2048)
 (r112:109*0+96*0<=13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8))
 (r113:1213*0+1071*0<=142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8))
 (r114:25*0+25*0<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r109 r110 r111 r112 r113 r114 extra75 extra75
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112]
 ·linarith only[extra75,r110,r112,n0,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross15,r110,r112]
 ·linarith only[extra75,r110,r112,n0,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·linarith only[extra75,r110,r112,r113,n0,p8,p9,p10,p11,p14,p15,gate.crossFour68]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r110,r112]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r110,r112,r113]
 ·linarith only[extra75,r110,r112,n0,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·linarith only[extra75,r110,r112,r113,n0,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r110,r112]
 ·linarith only[extra75,r111,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[extra75,r110,r112,r113,n0,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdh {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r115:176*0+176*0<=176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*cash)
 (r116:4096<=yDegree x)
 (r117:86*0+76*0<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r118:280652*0+247934*0<=32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8))
 (r119:6502*0+5744*0<=758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8))
 (r120:47*0+41*0<=6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r115 r116 r117 r118 r119 r120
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r120]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r116,r117]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120]
 ·linarith only[r116,r117,r118,r120,n0,p8,p9,p10,p11,p14,p15,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r116,r119]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r116,r119]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120]
 ·linarith only[r116,r117,r119,n0,n1,p9,p10,p14,p15,p17,base.hz,gate.crossPlus73]
 ·linarith only[r116,r119,n0,n1,p9,p10,p14,p15,p17,base.hz,gate.crossFour68,gate.crossPlus73]
 ·linarith only[r119,r120,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r116,r119,r120,n0,n1,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCd8 {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:8160*db+8159*(2*dt+du)<=1*(x 10/2)+8158*uDegree x+(-8155)*yDegree x+(-4904)*qDegree x+10002*(x 4+x 5)+(-9900)*x 6-418560+10001*((yDegree x-1016)/8)+2453*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*cash)
 (f878:81567*db+81566*(2*dt+du)<=1*(x 10/2)+81565*uDegree x+(-81559)*yDegree x+(-49048)*qDegree x+100002*(x 4+x 5)+(-99013)*x 6-4185472+100001*((yDegree x-1016)/8)+24526*((x 18-x 19)/2+yDegree x/4)+5512*((6*(x 18-x 19)+yDegree x)/8)+1378*cash)
 (r94:45*db+45*(2*dt+du)<=45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r95:45*db+45*(2*dt+du)<=45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r96:1024<=yDegree x)
 (r97:yDegree x<=3072)
 (r98:137*db+121*(2*dt+du)<=16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8))
 (r99:93579*db+82645*(2*dt+du)<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r100:88192*db+77882*(2*dt+du)<=10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8))
 (r101:7925*db+7001*(2*dt+du)<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r102:25*db+25*(2*dt+du)<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (edge77:EdgeWork77 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r94 r95 r96 r97 r98 r99 r100 r101 r102 extra75 f878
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r96,r100]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r96,r100]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r96,r101]
  ·linarith only[cover,f878,r95,r96,r98,n0,n1,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r95,r96,r98,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   rcases edge77 with ⟨tri,⟨feeWide,feeLow⟩|⟨feeBig,capY,feeAll⟩⟩
   ·simp only [EdgeFee77,qDegree,uDegree,yDegree] at feeWide feeLow
    rcases tri with tri|tri
    ·have impossible:(90566862393813432094945687298900690580149936:ℚ)<=0:=by
      linear_combination 48906535556544281591020423020282372632922*n0+7631427717221235990280302025889393747080*p8+76471656134265705963677357586723882874040*p9+3883800500884471191958479693098816384740*p10+3560942917258736891001763344531027302720*p12-7121885834517473782003526689062054605440*p13+21480664478412631606247190255518617728710*p14+74921279297897142249396284350404574609400*p15+7121885834517473782003526689062054605440*p16+16578353709899023809530702997920*gate.g77.gG2sweep50d45+11467033956271723204247866417069664432640*mv.un+1550376836368563714281073236319308264640*mv.ht+4070484799962499099278538681358366444360*mv.roof.ldet+71037478797012671057437804657305758224660*mv.roof.lbs+3560942917258736891001763344531027302720*cover+9077524019790721816668706892658308388955*r96+29090741443303321382260986333972720*r99+691494382393151387215683096300732200*r100+750632413972433853214007592294941760*r101+228012161858544595086197649521469119187482*jn+31161538144152451069521588454911128000000*lm+66063598413715278202236278306590614400000*gm+26603242345023204868171210558298*d3+1097904613436529476732130732302922*w77.gG2phi1110+7121885834517473782003526689062054605440*tri+323722083387157899181978485866457027520*feeLow
     norm_num at impossible
    ·have impossible:(95771097109112584818051840994852901471485064:ℚ)<=0:=by
      linear_combination 48906535556544281591020423020282372632922*n0+78667449786809682878754635499697908633916*p9+11306207557006663428131542756100805624438*p14+71360336380638405358394521005873547306680*p15+1526285543444247198056060405177878749416*p17+16578353709899023809530702997920*gate.g77.gG2sweep50d45+11467033956271723204247866417069664432640*mv.un+2891434808159007173980545836734880292260*mv.sn+1550376836368563714281073236319308264640*mv.ht+2891434808159007173980545836734880292260*mv.ha+71360336380638405358394521005873547306680*mv.roof.lbs+3560942917258736891001763344531027302720*cover+14164752480493705905726530642367214441091*r96+29090741443303321382260986333972720*r99+691494382393151387215683096300732200*r100+750632413972433853214007592294941760*r101+228012161858544595086197649521469119187482*jn+31161538144152451069521588454911128000000*lm+66063598413715278202236278306590614400000*gm+26603242345023204868171210558298*d3+1097904613436529476732130732302922*w77.gG2phi1110+5087228460702984089057823749708906052136*tri+323722083387157899181978485866457027520*feeLow
     norm_num at impossible
   ·simp only [EdgeBig77,EdgeFee77,qDegree,uDegree,yDegree] at feeBig capY feeAll
    rcases tri with tri|tri
    ·have impossible:(1024:ℚ)<=0:=by
      linear_combination r97+capY
     norm_num at impossible
    ·have impossible:(1024:ℚ)<=0:=by
      linear_combination r97+capY
     norm_num at impossible
  ·linarith only[n0,p9,p14,p15,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,cover,r94,r96,jn]
theorem uCd9 {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:821300*db+821299*(2*dt+du)<=1*(x 10/2)+821298*uDegree x+(-821295)*yDegree x+(-492226)*qDegree x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(yDegree x)+246115*((x 18-x 19)/2+yDegree x/4)+55305*((6*(x 18-x 19)+yDegree x)/8)+13826*cash)
 (r103:50*db+50*(2*dt+du)<=50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r104:4096<=yDegree x)
 (r105:86*db+76*(2*dt+du)<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r106:93579*db+82645*(2*dt+du)<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r107:7925*db+7001*(2*dt+du)<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r108:62*db+62*(2*dt+du)<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (edge77:EdgeWork77 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r103 r104 r105 r106 r107 r108 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r104,r107]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r104,r107]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r104,r107]
  ·linarith only[bound,cover,extra75,r104,r105,r108,n0,n1,p8,p9,p10,p11,p14,p15,nn,tn,un,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,cover,r103,r104,r107,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   rcases edge77 with ⟨tri,⟨feeWide,feeLow⟩|⟨feeBig,capY,feeAll⟩⟩
   ·simp only [EdgeFee77,qDegree,uDegree,yDegree] at feeWide feeLow
    rcases tri with tri|tri
    ·have impossible:(3245185598373974702869913209919415:ℚ)<=0:=by
      linear_combination 3770868430628856012153894963680*n0+2028244893754260881112763976440*n1+1411667905842355580530105194864*n3+143106154147576526392562816080*p8+3040731134384315834880959819520*p9+296758425532908323180793666960*p10+143106154147576526392562816080*p12-286212308295153052785125632160*p13+854132232904093401178790547080*p14+2975452664594226312927361028560*p15+286212308295153052785125632160*p16+6854210819377422985*gate.g77.gG2evolvev4p0f1k16+477036458000076250153838392960*mv.un+65278469790089521953598790960*mv.ht+2678694239061317989746567361600*mv.roof.lbs+157676754446930608658147998080*mv.roof.lk+143106154147576526392562816080*cover+673659291540456689041763520160*r104+341291676292057594498155840*r107+8762176980886630464384007524100*jn+1501419263692675414261009000000*lm+2636837380294396364392876800000*gm+1045076643267187508560*d3+175942645821634111341889*w77.gG2phi1410+286212308295153052785125632160*tri+13009650377052411490232983280*feeLow
     norm_num at impossible
    ·have impossible:(4077546501747201922053990098564055:ℚ)<=0:=by
      linear_combination 3770868430628856012153894963680*n0+2028244893754260881112763976440*n1+1411667905842355580530105194864*n3+3123724062884796425855095226272*p9+447606761171137494373380589256*p14+2832346510446649786534798212480*p15+60156581718901427010142162832*p17+6854210819377422985*gate.g77.gG2evolvev4p0f1k16+477036458000076250153838392960*mv.un+120269807365997362428569572160*mv.sn+65278469790089521953598790960*mv.ht+120269807365997362428569572160*mv.ha+2832346510446649786534798212480*mv.roof.lbs+143106154147576526392562816080*cover+876922027406934642444468499072*r104+341291676292057594498155840*r107+8762176980886630464384007524100*jn+1501419263692675414261009000000*lm+2636837380294396364392876800000*gm+1045076643267187508560*d3+175942645821634111341889*w77.gG2phi1410+203262735866477953402704978912*tri+13009650377052411490232983280*feeLow
     norm_num at impossible
   ·simp only [EdgeBig77,EdgeFee77,qDegree,uDegree,yDegree] at feeBig capY feeAll
    rcases tri with tri|tri
    ·have impossible:(1574785108542468282795810274417589944712:ℚ)<=0:=by
      linear_combination 2770684817212004499999709869480655217*n0+1120512925739339366237429422601606552*n1+74023027616648491233253813734285036*p8+2858292212345717613412852013257231264*p9+134645750588293359545724701388455474*p10+74023027616648491233253813734285036*p12-148046055233296982466507627468570072*p13+705001966569637630888667638487140520*p14+2796884959969815709774097470229554624*p15+148046055233296982466507627468570072*p16+656634649305820293550683920*gate.g77.gG2sweep50d45+470945859251622239421675350115344640*mv.un+61407252375901903638754543027676640*mv.ht+2662239209381522350228372768841099150*mv.roof.lbs+46553374579581450537539445871900820*mv.roof.lk+124281537678296150490254026856978720*cover+3555163370022890767109512971976*extra75+2521821335525127192495555616737671990*r104+100761032462979305394276820596136*r107+7781139526307676162962829026686466105*jn+1282902990308362837440643724636000000*lm+2018896217033441693314247189252800000*gm+923926994876278589866788185*d3+38749420764811609980911912289*w77.gG2phi1110+148046055233296982466507627468570072*tri+2209642615422343021888173544307016*feeBig
     norm_num at impossible
    ·have impossible:(9883307400156780883531321606384766915980:ℚ)<=0:=by
      linear_combination 13853424086060022499998549347403276085*n0+5602564628696696831187147113008032760*n1+14642750818314788569922878076999813326*p9+2543626752289243358569213535880480528*p14+13614309661765836092704218282476347940*p15+120576402196229941770793259606185856*p17+3283173246529101467753419600*gate.g77.gG2sweep50d45+2354729296258111197108376750576723200*mv.un+139401783693271895078444317563954030*mv.sn+307036261879509518193772715138383200*mv.ht+139401783693271895078444317563954030*mv.ha+13614309661765836092704218282476347940*mv.roof.lbs+621407688391480752451270134284893600*cover+17775816850114453835547564859880*extra75+13099798217905108360414840411965970986*r104+503805162314896526971384102980680*r107+38905697631538380814814145133432330525*jn+6414514951541814187203218623180000000*lm+10094481085167208466571235946264000000*gm+4619634974381392949333940925*d3+193747103824058049904559561445*w77.gG2phi1110+490691540279472397937062328277611036*tri+11048213077111715109440867721535080*feeBig
     norm_num at impossible
  ·linarith only[bound,cover,r103,r104,r106,r107,n0,p8,p9,p10,p11,p14,p15,jn,jt,gate.short41b,mv.un,mv.sn,mv.ha]
theorem uCeA {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:8225*db+8224*(2*dt+du)<=1*(x 10/2)+8223*uDegree x+(-8220)*yDegree x+(-4932)*qDegree x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*cash)
 (f954:500007*db+500006*(2*dt+du)<=1*(x 10/2)+500005*uDegree x+(-499999)*yDegree x+(-300501)*qDegree x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+yDegree x/4)+33576*((6*(x 18-x 19)+yDegree x)/8)+8394*cash)
 (r109:35*db+35*(2*dt+du)<=35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r110:2048<=yDegree x)
 (r111:yDegree x<=2048)
 (r112:109*db+96*(2*dt+du)<=13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8))
 (r113:1213*db+1071*(2*dt+du)<=142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8))
 (r114:25*db+25*(2*dt+du)<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (eE773:5664*db+5003*(2*dt+du)<=661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 simp only [qDegree,uDegree,yDegree] at eE773
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r109 r110 r111 r112 r113 r114 extra75 f954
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r110,r112]
 ·linarith only[n1,n3,p8,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r110,r112]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r109,r110,r112,d0]
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r109,r110,r113,d0]
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r109,r110,r112,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have impossible:(13361723115209031960334291426589303663695604:ℚ)<=0:=by
    linear_combination 705582492394908163859993573450795030839184*n0+615087472049811963539890568565719022716754*p9+122289389584446178392377722953639211726070*p14+611868269532778445958053156158991815090988*p15+380199490007567311245739992769724*gate.g77.uCeS38+151870186769684503737343810116253431456392*mv.un+14536493105410903405515268504131687358786*mv.sn+17755695622444420987352680910858894984552*mv.ht+14536493105410903405515268504131687358786*mv.ha+1868944677931552365399465969855683185584*mv.floor71+611868269532778445958053156158991815090988*mv.roof.lbs+318698648193575626435138960388291162336*mv.roof.lk+20473862611654730898173505357749673559056*cover+2439106815779691553272993252055000424*f954+510230801176393921523654204375962280243325*r110+1891212891496068202935434931064547575073788*jn+136653454038848722217715713875778751550000*lm+249735952150677232774598682882347414000000*gm+163484318018508759689646397868968*d1+10783392984822766526217093936095*d9+122836023515802841790247231493795215*w77.gG2center8+960602404797838973248116380521221368*eE773
   norm_num at impossible
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r109,r110,r112,jn]
theorem uCeB {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:821298*db+821297*(2*dt+du)<=1*(x 10/2)+821296*uDegree x+(-821293)*yDegree x+(-492088)*qDegree x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(yDegree x)+246109*((x 18-x 19)/2+yDegree x/4)+54996*((6*(x 18-x 19)+yDegree x)/8)+13749*cash)
 (r115:176*db+176*(2*dt+du)<=176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*cash)
 (r116:4096<=yDegree x)
 (r117:86*db+76*(2*dt+du)<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r118:280652*db+247934*(2*dt+du)<=32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8))
 (r119:6502*db+5744*(2*dt+du)<=758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8))
 (r120:47*db+41*(2*dt+du)<=6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (edge77:EdgeWork77 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r115 r116 r117 r118 r119 r120 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r116,r119]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r116,r119]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[bound,cover,extra75,r116,r117,n0,n1,p8,p9,p10,p11,p14,p15,op3,nn,tn,un,d0,base.hz]
  ·linarith only[bound,cover,extra75,r116,r117,n0,n1,p8,p9,p10,p11,p14,p15,op3,nn,tn,un,d0,base.hz]
  ·linarith only[nn,n0,n1,p9,p10,p14,p15,gate.short41b,fit.high,mv.dn,mv.tn,mv.un,cover,r115,r116,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   rcases edge77 with ⟨tri,⟨feeWide,feeLow⟩|⟨feeBig,capY,feeAll⟩⟩
   ·simp only [EdgeFee77,qDegree,uDegree,yDegree] at feeWide feeLow
    rcases tri with tri|tri
    ·have impossible:(172429948480999622017481898347912912912:ℚ)<=0:=by
      linear_combination 157487893522430760618835462282582554*n0+33967873938585539005821521875117880*n1+8994919329839702088600984446840640*p8+193063179988653088164043523519891480*p9+20264803094335159087559188418268700*p10+8994919329839702088600984446840640*p12-17989838659679404177201968893681280*p13+54118355621290693764137810006502510*p14+189185742445583881502281129030419800*p15+17989838659679404177201968893681280*p16+418325256934832587535680*gate.g77.gG2tightgater35d45+28960168820574350003204621063687680*mv.un+3877437543069206661762394489471680*mv.ht+168920939351248722414721940612151100*mv.roof.lbs+10343336400827760764588889725689320*mv.roof.lk+8994919329839702088600984446840640*cover+44656994720610880639531119782060685*r116+24841143006666735626620408964280*r119+309514400433689320699918242742400*r120+576129442748378067525214619993547234*jn+78523628584163523424287902136000000*lm+167155546165157911278831806652800000*gm+67204063783756109288974626*d3+2772880267734531039351167714*w77.gG2phi1110+17989838659679404177201968893681280*tri+817719939076336553509180404258240*feeLow
     norm_num at impossible
    ·have impossible:(225102174580109854147065436605027370952:ℚ)<=0:=by
      linear_combination 157487893522430760618835462282582554*n0+33967873938585539005821521875117880*n1+198631521845839310367025472629840492*p9+28393214669344304445659891443809246*p14+180190823115744179413680144583579160*p15+3867651146133492570637974834505992*p17+418325256934832587535680*gate.g77.gG2tightgater35d45+28960168820574350003204621063687680*mv.un+7294228618786972456257010171397620*mv.sn+3877437543069206661762394489471680*mv.ht+7294228618786972456257010171397620*mv.ha+180190823115744179413680144583579160*mv.roof.lbs+8994919329839702088600984446840640*cover+57519565196584075298770079063407317*r116+24841143006666735626620408964280*r119+309514400433689320699918242742400*r120+576129442748378067525214619993547234*jn+78523628584163523424287902136000000*lm+167155546165157911278831806652800000*gm+67204063783756109288974626*d3+2772880267734531039351167714*w77.gG2phi1110+12862570475973194659238959281346632*tri+817719939076336553509180404258240*feeLow
     norm_num at impossible
   ·simp only [EdgeBig77,EdgeFee77,qDegree,uDegree,yDegree] at feeBig capY feeAll
    rcases tri with tri|tri
    ·have impossible:(25433923347888040995911944614933651624590917640:ℚ)<=0:=by
      linear_combination 3366732002674626951321199768645800617128513420*n0+17609647025696094355195593686754989204405740*p8+3006708221730129165227809575652018511675284660*p9+17609647025696094355195593686754989204405740*p12-47814649591398690778530247093810605365177360*p13+623069743297551084437785933817880318246993350*p14+2934082410100842847977442590405531519344779060*p15+47814649591398690778530247093810605365177360*p16+7835383799857041414097212537385600*gate.g77.gG2tightgater35d45+600149119925091218220100648113379642947225600*mv.un+72625811629286317250366985246486992330505600*mv.ht+2934082410100842847977442590405531519344779060*mv.roof.lbs+2758561397666524415861054714179701836331460*mv.roof.lk+6297677770003251034069529860150313478182940*mv.roof.lq+110763448431326605939253620378693364722268800*cover+6317268429385937926393810228510296169880*extra75+1786217691196598438358145172939364696933816715*r116+918467587817277148965952603021815562748840*r120+9698777196332577214465705036864375350212895460*jn+627605914077768822744124543816484326888000000*lm+1480492359021546290091224808458231384720000000*gm+744982626649488461842363506417556253*d1+126435828849875527742907671689455269*d5+36967793115215423876032416984246207300*w77.gG2center9+47814649591398690778530247093810605365177360*tri+2173393163245395035387738504264118425689880*feeAll
     norm_num at impossible
    ·have impossible:(20739111311234786819335852219334212115826736700:ℚ)<=0:=by
      linear_combination 480961714667803850188742824092257231018359060*n0+429932274788866166722002768204242926862589794*p9+80655534175543720819600745059947958724892562*p14+415739297900734786084025352408375173808884340*p15+761882462667596280146462236031000129112004*p17+1119340542836720202013887505340800*gate.g77.gG2tightgater35d45+85735588560727316888585806873339948992460800*mv.un+3774685748919788217725793917348618174789830*mv.sn+10375115947040902464338140749498141761500800*mv.ht+3774685748919788217725793917348618174789830*mv.ha+415739297900734786084025352408375173808884340*mv.roof.lbs+15823349775903800848464802911241909246038400*cover+902466918483705418056258604072899452840*extra75+259351170461567279672633647448355285788598489*r116+131209655402468164137993229003116508964120*r120+1385539599476082459209386433837767907173270780*jn+89657987725395546106303506259497760984000000*lm+211498908431649470013032115494033054960000000*gm+106426089521355494548909072345365179*d1+18062261264267932534701095955636467*d5+5281113302173631982290345283463743900*w77.gG2center9+4177214576338931335755765599874614798053244*tri+310484737606485005055391214894874060812840*feeAll
     norm_num at impossible
  ·linarith only[bound,cover,extra75,r116,r118,r120,n0,p8,p9,p10,p11,p14,p15,op1,jn,jt,base.hz,mv.un,mv.sn,mv.ha]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
section
open Site77
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
private theorem EdgeProof74x8L1052 {x:ℕ->ℚ} {z:ℚ}
 (hr0:107*0+87*0<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (hn0:0<=x 4)
 (hn1:0<=x 5)
 (hp8:0<=x 12)
 (hp9:x 8<=x 1)
 (hp10:x 9+2<=x 1)
 (hp11:x 10+x 12+5<=2*x 1)
 (hp14:x 19<=x 18)
 (hp15:2*x 17+x 15+1<=x 8+x 9)
 (hp17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1)
 (hhz:z<=x 8)
 (hshort63:1000*x 1+1266*(2*x 4+x 5)<=317735000+1186*x 6)
 (hcrossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<289020414745)
 (sedge:edgeSupply x z) :
 False:=by
 have hedge:=edgeTotal sedge
 simp only [qDegree,uDegree,yDegree] at hr0
 have impossible:(1269694667732:ℚ)<=0:=by
  linear_combination 160700680*hr0+20573272184*hn0+1141075952*hn1+1703427208*hp8+6897995336*hp9+5769154412*hp10+1703427208*hp11+1783777548*hp14+5769154412*hp15+48210204*hp17+1177051128*hhz+3395896*hshort63+13112*hcrossPlus73.le+96420408*hedge
 norm_num at impossible
private theorem EdgeProof74x8L1176 {x:ℕ->ℚ} {z:ℚ} {db dt du:ℚ}
 (hr0:107*db+87*(2*dt+du)<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (hn0:0<=x 4)
 (hn1:0<=x 5)
 (hp8:0<=x 12)
 (hp9:x 8<=x 1)
 (hp10:x 9+2<=x 1)
 (hp11:x 10+x 12+5<=2*x 1)
 (hp14:x 19<=x 18)
 (hp15:2*x 17+x 15+1<=x 8+x 9)
 (hp17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1)
 (hdn:0<=db)
 (htn:0<=dt)
 (hun:0<=du)
 (hshort63:1000*x 1+1266*(2*x 4+x 5)<=317735000+1186*x 6)
 (hcrossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<289020414745)
 (hhz:z<=x 8)
 (sedge:edgeSupply x z) :
 False:=by
 have hedge:=edgeTotal sedge
 simp only [qDegree,uDegree,yDegree] at hr0
 have impossible:(1269694667732:ℚ)<=0:=by
  linear_combination 160700680*hr0+20573272184*hn0+1141075952*hn1+1703427208*hp8+6897995336*hp9+5769154412*hp10+1703427208*hp11+1783777548*hp14+5769154412*hp15+48210204*hp17+17194972760*hdn+27961918320*htn+13980959160*hun+3395896*hshort63+13112*hcrossPlus73.le+1177051128*hhz+96420408*hedge
 norm_num at impossible
variable {x : ℕ → ℚ} {z : ℚ}
private theorem uCda_edge (base:weY x z) (gate:StableGuard63 x z)
 (r0:107*0+87*0<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (book:edgeBook x z):wdA x z:=by
 have supedge:=edgeFromBook book
 exact False.elim (EdgeProof74x8L1052 (x:=x) (z:=z) r0 base.row.n0 base.row.n1 base.row.p8 base.row.p9 base.row.p10 base.row.p11 base.row.p14 base.row.p15 base.row.p17 base.hz gate.short63 gate.crossPlus73 supedge)
private theorem uCd4_edge {ee db dt du ix sl back:ℚ} (gate:StableGuard63 x z)
 (mv:wfa x z ee db dt du ix sl back)
 (r0:107*db+87*(2*dt+du)<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (book:edgeBook x z):False:=by
 have supedge:=edgeFromBook book
 exact EdgeProof74x8L1176 (x:=x) (z:=z) r0 mv.core.row.n0 mv.core.row.n1 mv.core.row.p8 mv.core.row.p9 mv.core.row.p10 mv.core.row.p11 mv.core.row.p14 mv.core.row.p15 mv.core.row.p17 mv.dn mv.tn mv.un gate.short63 gate.crossPlus73 mv.core.hz supedge
theorem uCda {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r0:107*0+87*0<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r1:32<=yDegree x)
 (r2:6*0+5*0<=1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (book:edgeBook x z):wdA x z:=by
 exact uCda_edge base gate r0 book
end
theorem uCdb {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (f1057:5955*0+5243*0<=712*(x 10/2)+4531*uDegree x+(-5237)*yDegree x+(-3066)*qDegree x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+yDegree x)/3)+1535*((x 18-x 19)/2+yDegree x/4)+357*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r3:6*0+5*0<=(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r4:6*0+5*0<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r5:6*0+5*0<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r6:64<=yDegree x)
 (r7:yDegree x<=18560)
 (r8:17*0+15*0<=2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r9:67*0+59*0<=8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r10:4518*0+4000*0<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r11:245*0+215*0<=30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8))
 (r12:154*0+136*0<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 f1057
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7]
 ·linarith only[r4,r12,n0,n1,p8,p9,p10,p11,p14,p15,op1,base.hz]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,r4,r7]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r4,r7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,op3,op1,r4,r7]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,s,op3,r11]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r4,r10]
 ·linarith only[r4,n0,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,f1057]
 ·linarith only[f1057,r7,r11,n0,n1,p9,p10,p14,p15,p17,op1,base.hz]
 ·linarith only[f1057,r7,r11,n0,n3,p9,p10,p14,p15,p17,op1,base.hz]
 ·linarith only[f1057,r7,r12,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[f1057,r7,r9,r12,n0,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdi {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (f1095:5882*0+5182*0<=700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r13:6*0+5*0<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r14:6*0+5*0<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r15:30*0+30*0<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r16:18624<=yDegree x)
 (r17:35*0+31*0<=4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r18:4518*0+4000*0<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r19:154*0+136*0<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r13 r14 r15 r16 r17 r18 r19 f1095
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.wr72,r13,r18]
 ·linarith only[f1095,r16,r19,n0,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·linarith only[f1095,r16,r18,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour68]
 ·linarith only[f1095,r16,r19,n0,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·linarith only[f1095,r13,r16,r19,n0,p8,p9,p10,p11,p14,p15,gate.crossFour68]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossEven73,r13,r17]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.crossFour68,r16,r18]
 ·linarith only[r16,r19,n0,p8,p9,p10,p11,p14,p15,gate.wr72,f1095]
 ·linarith only[f1095,r16,r18,r19,n0,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68]
 ·linarith only[r16,r18,r19,n0,n1,p9,p10,p14,p15,p17,gate.short41b]
 ·linarith only[f1095,r17,r19,n0,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r16,r18,r19,n0,n1,p9,p10,p14,p15,p17,op1,d1,base.hz]
theorem uCdj {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (extra75:6096*0+5369*0<=727*(x 10/2)+4642*uDegree x+(-5362)*yDegree x+(-3264)*qDegree x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*yDegree x)/20)+1633*((x 18-x 19)/2+yDegree x/4)+364*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r20:128<=yDegree x)
 (r21:yDegree x<=2560)
 (r22:17*0+15*0<=2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r23:6697*0+5899*0<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r24:8559*0+7520*0<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((yDegree x))+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at r20 r21 r22 r23 r24 extra75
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[extra75,r21,r24,n0,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·linarith only[extra75,r21,r24,n0,p8,p9,p10,p11,p14,p15,gate.wr72]
 ·linarith only[extra75,r21,r22,n0,p8,p9,p10,p11,p14,p15,op1,gate.short41b]
 ·linarith only[extra75,r21,r24,n0,p8,p9,p10,p11,p14,p15,gate.wr72]
 ·linarith only[extra75,r21,r24,n0,p8,p9,p10,p11,p14,p15,op1,gate.wr72]
 ·linarith only[extra75,r21,r22,n0,p8,p9,p10,p11,p14,p15,op1,gate.short41b]
 ·linarith only[extra75,r21,r22,n0,p8,p9,p10,p11,p14,p15,op1,gate.short41b]
 ·linarith only[extra75,r21,r24,n0,p8,p9,p10,p11,p14,p15,gate.wr72]
 ·linarith only[extra75,r21,r22,n0,n1,p9,p10,p14,p15,p17,op1,gate.short41b]
 ·linarith only[extra75,r21,r23,r24,n0,p9,p10,p14,p15,p17,gate.short41b]
 ·linarith only[extra75,r21,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,gate.wr72,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),mx1]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[extra75,r21,r24,n0,n1,p9,p10,p14,p15,p17,op1,gate.short41b,d0]
theorem uCd4 {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r0:107*db+87*(2*dt+du)<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r1:32<=yDegree x)
 (r2:6*db+5*(2*dt+du)<=1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (book:Site77.edgeBook x z):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 exact (uCd4_edge gate mv r0 book).elim
theorem uCd5 {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:5004*db+5003*(2*dt+du)<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3073)*qDegree x+4754*(x 4+x 5)+(-9999)*x 6-16392+4753*((17408+yDegree x)/3)+1538*((x 18-x 19)/2+yDegree x/4)+415*((6*(x 18-x 19)+yDegree x)/8)+105*cash)
 (r3:6*db+5*(2*dt+du)<=(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r4:6*db+5*(2*dt+du)<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r5:6*db+5*(2*dt+du)<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r6:64<=yDegree x)
 (r7:yDegree x<=18560)
 (r8:17*db+15*(2*dt+du)<=2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r9:67*db+59*(2*dt+du)<=8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r10:4518*db+4000*(2*dt+du)<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r11:245*db+215*(2*dt+du)<=30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8))
 (r12:154*db+136*(2*dt+du)<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r11]
 ·linarith only[base.hz,n1,p8,p10,p11,p14,p15,s,gate.cross15,fit.high,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r11]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,r4,r11,r12,d0]
  ·linarith only[cover,extra75,r3,r6,n0,n1,n3,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0]
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,r7,r11,d0]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   linarith only[cover,extra75,r6,r11,n0,n1,n3,p8,p9,p10,p11,p14,p15,jn,lm,gm,nn,target,d5,gate.short41b,mv.un,mv.sn,mv.ha]
  ·linarith only[cover,extra75,r3,r4,r10,n0,p8,p9,p11,p14,p15,op1,jn,jt,lm,gn,nn,target,mv.un,mv.sn,mv.ht,mv.ha,mv.hb]
theorem uCeC {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:891848*db+891847*(2*dt+du)<=1*(x 10/2)+891846*uDegree x+(-891843)*yDegree x+(-525550)*qDegree x+833787*(x 4+x 5)+(-999999)*x 6-2802936+1*(yDegree x)+262776*((x 18-x 19)/2+yDegree x/4)+70961*((6*(x 18-x 19)+yDegree x)/8)+17740*cash)
 (r13:6*db+5*(2*dt+du)<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r14:6*db+5*(2*dt+du)<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r15:30*db+30*(2*dt+du)<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r16:18624<=yDegree x)
 (r17:35*db+31*(2*dt+du)<=4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r18:4518*db+4000*(2*dt+du)<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r19:154*db+136*(2*dt+du)<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r13 r14 r15 r16 r17 r18 r19 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,mv.tn,mv.un,mv.sn,mv.ha,r16,r18]
 ·linarith only[n1,p8,p9,p10,p11,p14,p15,gate.short41b,fit.area,mv.dn,mv.tn,mv.un,r16,r18]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r14,r15,r17,d0]
  ·linarith only[nn,n0,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,r15,r16,r19,d0]
  ·linarith only[cover,extra75,r15,r16,r19,n0,n1,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   linarith only[cover,extra75,r16,r17,r19,n0,n1,p8,p9,p10,p11,p14,p15,jn,lm,gm,nn,target,d5,gate.short41b,mv.un,mv.sn,mv.ha]
  ·linarith only[bound,cover,r13,r14,r15,r17,r18,n0,p8,p9,p11,p15,jt,lm,gn,nn,target,gate.short41b,mv.un,mv.sn,mv.ha,mv.hb]
theorem uCeD {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (extra75:6096*db+5369*(2*dt+du)<=727*(x 10/2)+4642*uDegree x+(-5362)*yDegree x+(-3264)*qDegree x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*yDegree x)/20)+1633*((x 18-x 19)/2+yDegree x/4)+364*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r20:128<=yDegree x)
 (r21:yDegree x<=2560)
 (r22:17*db+15*(2*dt+du)<=2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r23:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r24:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((yDegree x))+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r20 r21 r22 r23 r24 extra75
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
 refine ⟨Or.inl ?_,?_,?_,?_⟩
 ·linarith only[extra75,r21,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,mv.tn,mv.un,mv.sn,mv.ha]
 ·linarith only[extra75,r21,r23,n3,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un]
 ·have nn:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[extra75,r21,r24,n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,mv.bn,nn,d0]
  ·linarith only[extra75,r21,r24,n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,mv.bn,nn,d0]
  ·linarith only[extra75,r21,r24,n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,mv.bn,nn,d0]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  have nn:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   linarith only[bound,extra75,r21,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,mv.un,mv.sn,mv.ha,mv.bn,jt,lm,gn,nn,target]
  ·linarith only[bound,extra75,r21,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,mv.un,mv.sn,mv.ha,mv.bn,jt,lm,gn,nn,target]
end ProximityPrize.SubmissionBinaryLower.T60
end
