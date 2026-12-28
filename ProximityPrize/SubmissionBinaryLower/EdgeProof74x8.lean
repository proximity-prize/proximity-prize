import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.Price72
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdo {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r59:56*0+55*0≤(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r60:55*0+55*0≤55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r61:519*0+519*0≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r62:256≤yDegree x)
 (r63:yDegree x≤8192)
 (r64:166*0+146*0≤20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8))
 (r65:7490*0+6612*0≤878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8))
 (r66:169913*0+150001*0≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r67:86*0+76*0≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r68:6495*0+5743*0≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r69:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r65]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r63,r66]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r63,r66]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r63,r66]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r63,r65]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r63,r65]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short63,r63,r66]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdp {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (f105:5663*0+5006*0≤657*(x 10/2)+4349*uDegree x+(-4999)*yDegree x+(-2919)*qDegree x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(yDegree x)+1461*((x 18-x 19)/2+yDegree x/4)+329*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r70:519*0+519*0≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r71:8448≤yDegree x)
 (r72:58*0+51*0≤7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r73:169913*0+150001*0≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r74:705*0+623*0≤82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8))
 (r75:86*0+76*0≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r76:6495*0+5743*0≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r77:125*0+125*0≤125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*cash) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,base.short39,r71,r76]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r73,r75]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross3,r73,r75]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.cross13,r71,r72,r75]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r71,r76]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r71,r76]
 ·linarith only[r71,n0,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,f105]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·first | (first | linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r71,r72] | linarith [base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r71,r72,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r71,r72,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdc {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r78:51*0+50*0≤(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r79:6140*0+5424*0≤716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8))
 (r80:8*0+7*0≤1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r81:1970*0+1970*0≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r82:512≤yDegree x)
 (r83:yDegree x≤3584)
 (r84:154*0+136*0≤18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8))
 (r85:85*0+75*0≤10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r86:44078*0+38916*0≤5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8))
 (r87:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,base.short39,r79,r82,r85]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.wr72,r79,r83,r85]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short63,r80,r83]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op1,r79,r83,r85]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.crossEven73,r79,r80]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,odd,op1,r79,r80]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r79,r83,r85]
 ·first | (first | linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,odd,gate.crossPlus73,r84] | linarith [base.hz,n0,n1,n3,p9,p10,p14,p15,p17,odd,gate.crossPlus73,r84,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [base.hz,n0,n1,n3,p9,p10,p14,p15,p17,odd,gate.crossPlus73,r84,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73])
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,odd,gate.short41b,r84]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdd {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (f183:11326*0+10006*0≤1320*(x 10/2)+8686*uDegree x+(-9999)*yDegree x+(-5906)*qDegree x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(yDegree x)+2954*((x 18-x 19)/2+yDegree x/4)+661*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r88:70564*0+62376*0≤8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))
 (r89:1970*0+1970*0≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r90:4096≤yDegree x)
 (r91:86*0+76*0≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r92:880943*0+778320*0≤102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8))
 (r93:62*0+62*0≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r90,r91]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r90,r91]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r90,r91] | linarith [n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r90,r91,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r90,r91,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.cross13,gate.crossFour68,r88,r90,r91]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r90,r91,r92]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r90,r91]
 ·linarith only[r88,r90,n0,p8,p9,p10,p11,p14,p15,gate.short41b,f183]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n3,p9,p10,p14,p15,p17,gate.short41b,r90,r91,r92]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCeI {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8231*db+8230*(2*dt+du)≤1*(x 10/2)+8229*uDegree x+(-8226)*yDegree x+(-4957)*qDegree x+8959*(x 4+x 5)+(-9999)*x 6-105760+10001*((400+2*yDegree x)/5)+2480*((x 18-x 19)/2+yDegree x/4)+577*((6*(x 18-x 19)+yDegree x)/8)+144*cash)
 (f229:EdgeLow128Price76 x db (2*dt+du) cash)
 (r59:56*db+55*(2*dt+du)≤(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r60:55*db+55*(2*dt+du)≤55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r61:519*db+519*(2*dt+du)≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r62:256≤yDegree x)
 (r63:yDegree x≤8192)
 (r64:166*db+146*(2*dt+du)≤20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8))
 (r65:7490*db+6612*(2*dt+du)≤878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8))
 (r66:169913*db+150001*(2*dt+du)≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r67:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r68:6495*db+5743*(2*dt+du)≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r69:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r65]
 ·linarith only[n1,n3,p8,p10,p11,p14,p15,s,gate.short41b,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r65]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[base.hz,n0,p8,p10,p11,p14,p15,gate.short41b,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r63,r66]
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,odd,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r59,d0]
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r59,r66,r69,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold EdgeLow128Price76 at f229
   simp only[qDegree,uDegree,yDegree] at f229
   rcases f229 with h|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,h⟩
   ·linarith only[nn,cover,extra75,r66,n0,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h]
   ·linarith only[nn,cover,n0,n1,n3,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h,lo]
   ·linarith only[nn,cover,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h,hi]
   ·linarith only[nn,cover,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h,hi]
   ·linarith only[nn,cover,r63,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,h]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
theorem uCeJ {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:82344*db+82344*(2*dt+du)≤0*(x 10/2)+82344*uDegree x+(-82344)*yDegree x+(-48957)*qDegree x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(yDegree x)+24479*((x 18-x 19)/2+yDegree x/4)+5692*((6*(x 18-x 19)+yDegree x)/8)+1423*cash)
 (f269:EdgeMid128Price76 x db (2*dt+du) cash)
 (r70:519*db+519*(2*dt+du)≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r71:8448≤yDegree x)
 (r72:58*db+51*(2*dt+du)≤7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r73:169913*db+150001*(2*dt+du)≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r74:705*db+623*(2*dt+du)≤82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8))
 (r75:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r76:6495*db+5743*(2*dt+du)≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r77:125*db+125*(2*dt+du)≤125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r71,r76]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r71,r76]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r71,r75,r77,d0]
  ·first | (first | linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r71,r75,r77,d0] | linarith [n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r71,r75,r77,d0,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r71,r75,r77,d0,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
  ·linarith only[nn,n0,n1,p9,p10,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,cover,r70,r71,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold EdgeMid128Price76 at f269
   simp only[qDegree,uDegree,yDegree] at f269
   rcases f269 with h|h
   ·linarith only[nn,cover,extra75,r76,n0,p9,p10,p14,p15,jn,lm,gm,target,d1,d3,d5,gate.short41b,mv.un,mv.roof.lbs,mv.roof.lk,h]
   ·linarith only[nn,cover,r71,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.lbs,mv.roof.lk,h]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.roof.lk,cover,r71,r75,r76,r77,jn]
theorem uCd6 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8217*db+8216*(2*dt+du)≤1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(yDegree x/3)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*cash)
 (r78:51*db+50*(2*dt+du)≤(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r79:6140*db+5424*(2*dt+du)≤716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8))
 (r80:8*db+7*(2*dt+du)≤1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r81:1970*db+1970*(2*dt+du)≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r82:512≤yDegree x)
 (r83:yDegree x≤3584)
 (r84:154*db+136*(2*dt+du)≤18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8))
 (r85:85*db+75*(2*dt+du)≤10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r86:44078*db+38916*(2*dt+du)≤5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8))
 (r87:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r82,r86]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r82,r86]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,p8,p9,p10,p11,p14,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,cover,r81,r85,d0]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r78,r82,r85,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r78,r82,r85,r86,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r79,r81,r83,r85,jn]
theorem uCd7 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (f348:EdgeHigh256Price76 x db (2*dt+du) cash)
 (r88:70564*db+62376*(2*dt+du)≤8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))
 (r89:1970*db+1970*(2*dt+du)≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r90:4096≤yDegree x)
 (r91:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r92:880943*db+778320*(2*dt+du)≤102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8))
 (r93:62*db+62*(2*dt+du)≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r90,r92]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r90,r92]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,cover,r88,r89,r90,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,r88,r89,r90,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold EdgeHigh256Price76 at f348
   simp only[qDegree,uDegree,yDegree] at f348
   rcases f348 with h|h
   ·linarith only[nn,cover,r89,n0,n1,n3,p9,p10,p14,p15,jn,lm,gm,target,d1,gate.short41b,mv.un,mv.floor71,mv.roof.lbs,h]
   ·linarith only[nn,cover,r90,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.dn,mv.un,mv.roof.lbs,mv.roof.lk,h]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdk {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r25:6*0+5*0≤(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r26:39*0+39*0≤39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*cash)
 (r27:2560≤yDegree x)
 (r28:yDegree x≤9344)
 (r29:17*0+15*0≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r30:41*0+36*0≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r31:6697*0+5899*0≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r32:8559*0+7520*0≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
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
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdl {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r33:39*0+39*0≤39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r34:22*0+19*0≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r35:45*0+45*0≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r36:9472≤yDegree x)
 (r37:yDegree x≤11904)
 (r38:17*0+15*0≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r39:41*0+36*0≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r40:6697*0+5899*0≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r41:8559*0+7520*0≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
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
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; first | (first | linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r37,r41,d0] | linarith [n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r37,r41,d0,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r37,r41,d0,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
theorem uCdm {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r42:50*0+50*0≤50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r43:22*0+19*0≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r44:45*0+45*0≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r45:12032≤yDegree x)
 (r46:yDegree x≤14208)
 (r47:17*0+15*0≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r48:41*0+36*0≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r49:6697*0+5899*0≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r50:17598*0+15576*0≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r51:8559*0+7520*0≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8))
 (r52:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r48,r49]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r43,r49]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r46,r47]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r43,r45,r48]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,odd,gate.cross3,r48]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r46,r47]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r43,r45,r48]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r46,r51]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdn {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r53:107*0+107*0≤107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (r54:22*0+19*0≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r55:14336≤yDegree x)
 (r56:41*0+36*0≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r57:17598*0+15576*0≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r58:56*0+56*0≤56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r55,r56]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r55,r56]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r55,r56]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,r54,r55,r56] | linarith [n0,n1,p8,p9,p10,p11,p14,p15,op3,r54,r55,r56,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,op3,r54,r55,r56,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r55,r56]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r55,r56]
 ·first | (first | linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,r55,r56] | linarith [base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,r55,r56,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,r55,r56,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossEven73,gate.crossPlus73])
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r55,r56]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCeE {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:5004*db+5003*(2*dt+du)≤1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4517*(x 4+x 5)+(-6088)*x 6-32864+10001*(11*yDegree x/20)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*cash)
 (r25:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r26:39*db+39*(2*dt+du)≤39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*cash)
 (r27:2560≤yDegree x)
 (r28:yDegree x≤9344)
 (r29:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r30:41*db+36*(2*dt+du)≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r31:6697*db+5899*(2*dt+du)≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r32:8559*db+7520*(2*dt+du)≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r25,r28]
 ·linarith only[n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,r25,r28]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,r25,r28]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r26,r28,r29,d0]
  ·linarith only[nn,base.hz,n0,n1,p8,p9,p10,p11,p14,p15,fit.den,mv.dn,mv.tn,mv.un,cover,r26,r28,r32,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith only[n0,p9,p15,odd,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,mv.roof.lk,cover,r25,r26,r28,jn]
theorem uCeF {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:5004*db+5003*(2*dt+du)≤1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4509*(x 4+x 5)+(-6095)*x 6-32864+10001*(13*yDegree x/25)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*cash)
 (f595:50444*db+50152*(2*dt+du)≤292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((4550+yDegree x)/3)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*cash)
 (r33:39*db+39*(2*dt+du)≤39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r34:22*db+19*(2*dt+du)≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r35:45*db+45*(2*dt+du)≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r36:9472≤yDegree x)
 (r37:yDegree x≤11904)
 (r38:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r39:41*db+36*(2*dt+du)≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r40:6697*db+5899*(2*dt+du)≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r41:8559*db+7520*(2*dt+du)≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r37,r40]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r37,r40]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r33,r34,r35,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,cover,r33,r37,r40,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[nn,cover,r37,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,gate.wr72,mv.un,mv.roof.ldet,mv.roof.lbs,f595]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
theorem uCeG {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:503137*db+501049*(2*dt+du)≤2088*(x 10/2)+498961*uDegree x+(-501043)*yDegree x+(-308566)*qDegree x+455142*(x 4+x 5)+(-610751)*x 6-3291376+1000001*((4550+yDegree x)/3)+154284*((x 18-x 19)/2+yDegree x/4)+37515*((6*(x 18-x 19)+yDegree x)/8)+9118*cash)
 (r42:50*db+50*(2*dt+du)≤50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r43:22*db+19*(2*dt+du)≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r44:45*db+45*(2*dt+du)≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r45:12032≤yDegree x)
 (r46:yDegree x≤14208)
 (r47:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r48:41*db+36*(2*dt+du)≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r49:6697*db+5899*(2*dt+du)≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r50:17598*db+15576*(2*dt+du)≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r51:8559*db+7520*(2*dt+du)≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8))
 (r52:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p9,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.lk,r43,r49]
 ·linarith only[n1,n3,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r43,r49]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r43,r45,r48]
  ·first | (first | linarith only[nn,n0,n1,n3,p14,p15,s,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r42,r51,d0] | linarith [n0,n1,n3,p14,p15,s,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r42,r51,d0,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,mv.si,mv.ht,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,n3,p14,p15,s,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r42,r51,d0,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,mv.si,mv.ht,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
  ·linarith only[nn,n0,n1,n3,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,cover,r42,r46,r51,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith only[n0,p10,p14,p15,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r42,r45,jn]
theorem uCeH {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8036*db+8018*(2*dt+du)≤18*(x 10/2)+8000*uDegree x+(-8010)*yDegree x+(-4853)*qDegree x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+yDegree x)/3)+2428*((x 18-x 19)/2+yDegree x/4)+592*((6*(x 18-x 19)+yDegree x)/8)+146*cash)
 (f676:EdgeWide64Price76 x db (2*dt+du) cash)
 (r53:107*db+107*(2*dt+du)≤107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (r54:22*db+19*(2*dt+du)≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r55:14336≤yDegree x)
 (r56:41*db+36*(2*dt+du)≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r57:17598*db+15576*(2*dt+du)≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r58:56*db+56*(2*dt+du)≤56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r55,r56]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r55,r56]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·first | (first | linarith only[nn,n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r54,r55,r56] | linarith [n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r54,r55,r56,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r54,r55,r56,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
  ·first | (first | linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r55,r56,d0] | linarith [n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r55,r56,d0,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r55,r56,d0,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
  ·linarith only[nn,n0,n1,n3,p9,p10,p14,p15,p17,s,mv.dn,mv.tn,mv.un,cover,r53,r55,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold EdgeWide64Price76 at f676
   simp only[qDegree,uDegree,yDegree] at f676
   rcases f676 with h|h
   ·linarith only[nn,cover,r53,r56,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.roof.lbs,mv.roof.lk,h]
   ·linarith only[nn,cover,r55,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,gate.wr72,mv.un,mv.roof.lbs,mv.roof.lk,h]
  ·linarith only[nn,base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.un,mv.sn,mv.ha,cover,r53,r55,r56,jt,lm,gn,target]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCde {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r94:45*0+45*0≤45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r95:45*0+45*0≤45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r96:1024≤yDegree x)
 (r97:yDegree x≤3072)
 (r98:137*0+121*0≤16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8))
 (r99:93579*0+82645*0≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r100:88192*0+77882*0≤10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8))
 (r101:7925*0+7001*0≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r102:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r96,r101]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r96,r101]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r96,r101]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r96,r101]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r96,r98]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.wr72,r96,r99,r101]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[base.hz,n0,n3,p9,p10,p14,p15,p17,gate.short41b,gate.cross13,r96,r98]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdf {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r103:50*0+50*0≤50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r104:4096≤yDegree x)
 (r105:86*0+76*0≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r106:93579*0+82645*0≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r107:7925*0+7001*0≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r108:62*0+62*0≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r104,r107]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r104,r107]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r104,r107]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdg {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (extra75:5664*0+5003*0≤661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r109:35*0+35*0≤35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (extra75:5664*0+5003*0≤661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r110:2048≤yDegree x)
 (r111:yDegree x≤2048)
 (r112:109*0+96*0≤13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8))
 (r113:1213*0+1071*0≤142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8))
 (r114:25*0+25*0≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross15,r110,r112]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112] | linarith [n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r110,r112]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r110,r112,r113]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·first | (first | linarith only[n0,n1,p9,p10,p14,p15,p17,base.short39,gate.cross13,r110,r112,r113] | linarith [n0,n1,p9,p10,p14,p15,p17,base.short39,gate.cross13,r110,r112,r113,base.hz,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p9,p10,p14,p15,p17,base.short39,gate.cross13,r110,r112,r113,base.hz,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r110,r112]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdh {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r115:176*0+176*0≤176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*cash)
 (r116:4096≤yDegree x)
 (r117:86*0+76*0≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r118:280652*0+247934*0≤32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8))
 (r119:6502*0+5744*0≤758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8))
 (r120:47*0+41*0≤6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r120]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r116,r117]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,r116,r118,r120] | linarith [n0,n1,p8,p9,p10,p11,p14,p15,op3,r116,r118,r120,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,op3,r116,r118,r120,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r116,r119]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r116,r119]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·first | (first | linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r116,r117] | linarith [base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r116,r117,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.cross13,r116,r117,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCd8 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8160*db+8159*(2*dt+du)≤1*(x 10/2)+8158*uDegree x+(-8155)*yDegree x+(-4904)*qDegree x+10002*(x 4+x 5)+(-9900)*x 6-418560+10001*((yDegree x-1016)/8)+2453*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*cash)
 (f878:81567*db+81566*(2*dt+du)≤1*(x 10/2)+81565*uDegree x+(-81559)*yDegree x+(-49048)*qDegree x+100002*(x 4+x 5)+(-99013)*x 6-4185472+100001*((yDegree x-1016)/8)+24526*((x 18-x 19)/2+yDegree x/4)+5512*((6*(x 18-x 19)+yDegree x)/8)+1378*cash)
 (r94:45*db+45*(2*dt+du)≤45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r95:45*db+45*(2*dt+du)≤45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r96:1024≤yDegree x)
 (r97:yDegree x≤3072)
 (r98:137*db+121*(2*dt+du)≤16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8))
 (r99:93579*db+82645*(2*dt+du)≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r100:88192*db+77882*(2*dt+du)≤10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8))
 (r101:7925*db+7001*(2*dt+du)≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r102:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r96,r100]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r96,r100]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r96,r101]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r96,r101,r102,d0]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r95,r96,r98,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[nn,cover,r96,r101,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d5,gate.short41b,mv.un,mv.floor71,mv.roof.ldet,mv.roof.lbs,f878]
  ·linarith only[n0,p9,p14,p15,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,cover,r94,r96,jn]
theorem uCd9 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:821300*db+821299*(2*dt+du)≤1*(x 10/2)+821298*uDegree x+(-821295)*yDegree x+(-492226)*qDegree x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(yDegree x)+246115*((x 18-x 19)/2+yDegree x/4)+55305*((6*(x 18-x 19)+yDegree x)/8)+13826*cash)
 (r103:50*db+50*(2*dt+du)≤50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r104:4096≤yDegree x)
 (r105:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r106:93579*db+82645*(2*dt+du)≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r107:7925*db+7001*(2*dt+du)≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r108:62*db+62*(2*dt+du)≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r104,r107]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r104,r107]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r104,r107]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r104,r107,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,cover,r103,r104,r107,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
theorem uCeA {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:8225*db+8224*(2*dt+du)≤1*(x 10/2)+8223*uDegree x+(-8220)*yDegree x+(-4932)*qDegree x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*cash)
 (f954:500007*db+500006*(2*dt+du)≤1*(x 10/2)+500005*uDegree x+(-499999)*yDegree x+(-300501)*qDegree x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+yDegree x/4)+33576*((6*(x 18-x 19)+yDegree x)/8)+8394*cash)
 (r109:35*db+35*(2*dt+du)≤35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r110:2048≤yDegree x)
 (r111:yDegree x≤2048)
 (r112:109*db+96*(2*dt+du)≤13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8))
 (r113:1213*db+1071*(2*dt+du)≤142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8))
 (r114:25*db+25*(2*dt+du)≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r110,r112]
 ·linarith only[n1,n3,p8,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r110,r112]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r109,r110,r112,d0]
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r109,r110,r113,d0]
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,cover,r109,r110,r112,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[nn,cover,r110,n0,n1,p9,p10,p14,p15,jn,lm,gm,target,d1,d5,gate.short41b,mv.un,mv.floor71,mv.roof.lbs,mv.roof.lk,f954]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r109,r110,r112,jn]
theorem uCeB {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:821298*db+821297*(2*dt+du)≤1*(x 10/2)+821296*uDegree x+(-821293)*yDegree x+(-492088)*qDegree x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(yDegree x)+246109*((x 18-x 19)/2+yDegree x/4)+54996*((6*(x 18-x 19)+yDegree x)/8)+13749*cash)
 (r115:176*db+176*(2*dt+du)≤176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*cash)
 (r116:4096≤yDegree x)
 (r117:86*db+76*(2*dt+du)≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r118:280652*db+247934*(2*dt+du)≤32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8))
 (r119:6502*db+5744*(2*dt+du)≤758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8))
 (r120:47*db+41*(2*dt+du)≤6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r116,r119]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r116,r119]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r116,r118,r120]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,r116,r118,r120,d0]
  ·linarith only[nn,n0,n1,p9,p10,p14,p15,gate.short41b,fit.high,mv.dn,mv.tn,mv.un,cover,r115,r116,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end

section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCda {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (r0:107*0+87*0≤20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r1:32≤yDegree x)
 (r2:6*0+5*0≤1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2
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
 exfalso;linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdb {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (f1057:5955*0+5243*0≤712*(x 10/2)+4531*uDegree x+(-5237)*yDegree x+(-3066)*qDegree x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+yDegree x)/3)+1535*((x 18-x 19)/2+yDegree x/4)+357*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r3:6*0+5*0≤(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r4:6*0+5*0≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r5:6*0+5*0≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r6:64≤yDegree x)
 (r7:yDegree x≤18560)
 (r8:17*0+15*0≤2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r9:67*0+59*0≤8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r10:4518*0+4000*0≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r11:245*0+215*0≤30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8))
 (r12:154*0+136*0≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7] | linarith [n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,r4,r7]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r4,r7]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,op3,op1,r4,r7]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,p17,s,op3,r11]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r4,r10]
 ·linarith only[r4,n0,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,f1057]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·first | (first | linarith only[n0,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r7,r11] | linarith [n0,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r7,r11,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r7,r11,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdi {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (f1095:5882*0+5182*0≤700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r13:6*0+5*0≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r14:6*0+5*0≤(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r15:30*0+30*0≤30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r16:18624≤yDegree x)
 (r17:35*0+31*0≤4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r18:4518*0+4000*0≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r19:154*0+136*0≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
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
 refine ⟨?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ,?_ ⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.wr72,r13,r18]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.wr72,r14,r17] | linarith [n0,n1,p8,p9,p10,p11,p15,odd,gate.wr72,r14,r17,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p15,odd,gate.wr72,r14,r17,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.short63,r14,r17]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossEven73,r13,r17]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.crossFour68,r16,r18]
 ·linarith only[r16,r19,n0,p8,p9,p10,p11,p14,p15,gate.wr72,f1095]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
 ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)),le_max_right (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd; obtain ⟨d0,d1⟩:=hd; linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCdj {x:ℕ→ℚ} {z:ℚ}
 (base:BareCore69 x z) (gate:StableGuard63 x z)
 {cash:ℚ} 
 (extra75:6096*0+5369*0≤727*(x 10/2)+4642*uDegree x+(-5362)*yDegree x+(-3264)*qDegree x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*yDegree x)/20)+1633*((x 18-x 19)/2+yDegree x/4)+364*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r20:128≤yDegree x)
 (r21:yDegree x≤2560)
 (r22:17*0+15*0≤2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r23:6697*0+5899*0≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r24:8559*0+7520*0≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((yDegree x))+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : FitsBare69 x z := by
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
 exfalso;linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73]
theorem uCd4 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (r0:107*db+87*(2*dt+du)≤20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r1:32≤yDegree x)
 (r2:6*db+5*(2*dt+du)≤1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2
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
 exfalso;first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,r0,r2] | linarith [n0,n1,p8,p9,p10,p11,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,r0,r2,base.hz,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2]) | (rcases gate.crossCubic with hC|hC <;> rcases gate.crossEven75 with hE|hE <;> linarith [n0,n1,p8,p9,p10,p11,p14,p15,base.short39,fit.high,mv.dn,mv.tn,mv.un,r0,r2,base.hz,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
theorem uCd5 {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:5004*db+5003*(2*dt+du)≤1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3073)*qDegree x+4754*(x 4+x 5)+(-9999)*x 6-16392+4753*((17408+yDegree x)/3)+1538*((x 18-x 19)/2+yDegree x/4)+415*((6*(x 18-x 19)+yDegree x)/8)+105*cash)
 (r3:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r4:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r5:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r6:64≤yDegree x)
 (r7:yDegree x≤18560)
 (r8:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r9:67*db+59*(2*dt+du)≤8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r10:4518*db+4000*(2*dt+du)≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r11:245*db+215*(2*dt+du)≤30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8))
 (r12:154*db+136*(2*dt+du)≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r11]
 ·linarith only[base.hz,n1,p8,p10,p11,p14,p15,s,gate.cross15,fit.high,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r11]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,r4,r11,r12,d0]
  ·linarith only[nn,n0,n1,n3,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,r7,r8,d0]
  ·linarith only[nn,n0,n1,p8,p10,p11,p14,p15,fit.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,r7,r11,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
theorem uCeC {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:891848*db+891847*(2*dt+du)≤1*(x 10/2)+891846*uDegree x+(-891843)*yDegree x+(-525550)*qDegree x+833787*(x 4+x 5)+(-999999)*x 6-2802936+1*(yDegree x)+262776*((x 18-x 19)/2+yDegree x/4)+70961*((6*(x 18-x 19)+yDegree x)/8)+17740*cash)
 (r13:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r14:6*db+5*(2*dt+du)≤(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r15:30*db+30*(2*dt+du)≤30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r16:18624≤yDegree x)
 (r17:35*db+31*(2*dt+du)≤4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r18:4518*db+4000*(2*dt+du)≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r19:154*db+136*(2*dt+du)≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 refine ⟨?_,?_,?_,?_⟩
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,mv.tn,mv.un,mv.sn,mv.ha,r16,r18]
 ·linarith only[n1,p8,p9,p10,p11,p14,p15,gate.short41b,fit.area,mv.dn,mv.tn,mv.un,r16,r18]
 ·have nn : 0 ≤ unit76 (x 1) (x 4) (x 5) (x 6) back := le_max_left _ _
  intro dn tn un inz; apply or_iff_not_imp_left.mpr; intro d0; push Not at d0; refine ⟨?_,?_,?_⟩
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r14,r15,r17,d0]
  ·linarith only[nn,n0,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,r15,r16,r19,d0]
  ·linarith only[nn,n0,n1,n3,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,r13,r15,r17,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn : 0 ≤ work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j := le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
  ·linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
theorem uCeD {x:ℕ→ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back) (bound:du≤db)
 {cash:ℚ} (cover:cash≤back) 
 (extra75:6096*db+5369*(2*dt+du)≤727*(x 10/2)+4642*uDegree x+(-5362)*yDegree x+(-3264)*qDegree x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*yDegree x)/20)+1633*((x 18-x 19)/2+yDegree x/4)+364*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r20:128≤yDegree x)
 (r21:yDegree x≤2560)
 (r22:17*db+15*(2*dt+du)≤2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r23:6697*db+5899*(2*dt+du)≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r24:8559*db+7520*(2*dt+du)≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((yDegree x))+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)) : Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back := by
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
 exfalso;linarith [base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end
