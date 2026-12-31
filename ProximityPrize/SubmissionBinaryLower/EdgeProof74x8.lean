import ProximityPrize.SubmissionBinaryLower.Bare69
import ProximityPrize.SubmissionBinaryLower.EdgeRates80
import ProximityPrize.SubmissionBinaryLower.Price72
set_option Elab.async false
set_option linter.all false
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdo{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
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
 (r69:25*0+25*0<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,r65]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r63,r66]
 ·linarith only[r68,n0,n1,n3,p8,p9,p10,p11,p14,p15,odd,gate.cross3]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r63,r66]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r63,r66]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r63,r65,op1]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r63,r65]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short63,r63,r66]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[r63,r66,r67,r68,n0,p8,p9,p10,p12,p13,p14,p15,p17,gate.crossEven73x77,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[r63,r66,r67,r68,n0,p8,p9,p10,p13,p14,p15,p17,gate.crossEven73x77,h9]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[gate.short41b,n0,n3,p10,p12,p13,p14,p15,p17,p8,p9,r63,r66,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[r63,r66,n3,p8,p9,p10,p13,p14,p15,p17,h9,base.tight42]
 ·linarith only[r67,r68,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[r65,r66,r68,n0,n1,p9,p10,p11,p13,p15,p16,p17,d0,d1,gate.new6800001,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[r65,r66,r68,n0,n1,p9,p10,p11,p15,p16,p17,d0,d1,gate.new6800001,u78,v78,h78]
theorem uCdp{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (f105:5663*0+5006*0<=657*(x 10/2)+4349*uDegree x+(-4999)*yDegree x+(-2919)*qDegree x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(yDegree x)+1461*((x 18-x 19)/2+yDegree x/4)+329*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r70:519*0+519*0<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r71:8448<=yDegree x)
 (r72:58*0+51*0<=7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r73:169913*0+150001*0<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r74:705*0+623*0<=82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8))
 (r75:86*0+76*0<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r76:6495*0+5743*0<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r77:125*0+125*0<=125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*cash):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r70 r71 r72 r73 r74 r75 r76 r77 f105
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,base.short39,r71,r76]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r73,r75]
 ·linarith only[r71,r74,r76,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·linarith only[f105,n0,n1,p8,p9,p10,p11,p14,p15,odd,gate.short63]
 ·linarith only[f105,r71,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossRear9,gate.new6800001]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r71,r76,op1]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r71,r76]
 ·linarith only[r71,n0,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,f105]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[f105,r71,r74,r75,n0,p8,p9,p10,p12,p13,p14,p15,p17,gate.crossEven73x77,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[f105,r71,r74,r75,n0,p8,p9,p10,p13,p14,p15,p17,gate.crossEven73x77,h9]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[f105,gate.short41b,n0,n1,n3,p10,p11,p12,p13,p14,p15,p8,p9,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[f105,gate.short41b,n0,n1,n3,p10,p11,p13,p14,p15,p8,p9,h9]
 ·linarith only[r75,r76,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[f105,r71,r74,r76,n0,p9,p10,p11,p13,p15,p16,p17,d0,d1,gate.new6800001,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[f105,r71,r74,r76,n0,p9,p10,p11,p15,p16,p17,d0,d1,gate.new6800001,u78,v78,h78]
theorem uCdc{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}(ed80:EdgeExtra80 x 0 0 cash 10)
 (r78:51*0+50*0<=(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r79:6140*0+5424*0<=716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8))
 (r80:8*0+7*0<=1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r81:1970*0+1970*0<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r82:512<=yDegree x)
 (r83:yDegree x<=3584)
 (r84:154*0+136*0<=18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8))
 (r85:85*0+75*0<=10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r86:44078*0+38916*0<=5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8))
 (r87:70564*0+62376*0<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8)):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r78 r79 r80 r81 r82 r83 r84 r85 r86 r87
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,base.short39,r79,r82,r85]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.wr72,r79,r83,r85]
 ·linarith only[r84,n0,n3,p8,p9,p10,p11,p14,p15,odd,gate.cross3,gate.crossPlus73]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short63,r80,r83,r85]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op1,r79,r83,r85,gate.cross3]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,s,gate.crossEven73,r79,r80]
 ·linarith only[r79,r82,r84,r86,n0,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·have price138:=e80n138pay ed80;simp only[uDegree,qDegree,yDegree] at price138;linarith only[r79,r87,n0,p8,p9,p10,p11,p14,p15,gate.short41b,price138]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[r79,r80,r83,r85,n0,p8,p9,p10,p12,p13,p14,p15,p17,gate.crossEven73x77,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[r79,r80,r83,r85,n0,p8,p9,p10,p13,p14,p15,p17,gate.crossEven73x77,h9]
 ·rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[r79,r83,r86,n3,p11,p13,p16,odd,s,base.tight42,gate.short41b,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[r79,r80,r83,r87,p10,p12,p13,p15,p16,p17,odd,base.tight42,u78,h78]
 ·linarith only[r83,r85,n0,p8,p9,p10,p11,p14,p15,p17,mx1,gate.highPeak72,gate.short63,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;exact False.elim ((by linarith only[r84,r86,n0,p9,p10,p14,p15,p17,odd,d1,gate.short63,gate.crossFour68,gate.crossFour73]))
theorem uCdd{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (f183:11326*0+10006*0<=1320*(x 10/2)+8686*uDegree x+(-9999)*yDegree x+(-5906)*qDegree x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(yDegree x)+2954*((x 18-x 19)/2+yDegree x/4)+661*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r88:70564*0+62376*0<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))
 (r89:1970*0+1970*0<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r90:4096<=yDegree x)
 (r91:86*0+76*0<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r92:880943*0+778320*0<=102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8))
 (r93:62*0+62*0<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r88 r89 r90 r91 r92 r93 f183
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[f183,r88,r90,p8,p9,p10,p11,p14,p15,base.tight42]
 ·linarith only[r88,r90,r91,n0,p8,p9,p10,p11,p14,p15,base.short39]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r90,r91]
 ·linarith only[f183,gate.short41b,n0,odd,p10,p11,p14,p15,p8,p9,r88]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.cross13,gate.crossFour68,r88,r90,r91]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r90,r91,r92]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r90,r91,op1]
 ·linarith only[r88,r90,n0,p8,p9,p10,p11,p14,p15,gate.short41b,f183]
 ·rcases uAAX base.row with qor|⟨qs,qt,qo⟩
  ·linarith only[f183,r88,r90,r91,n0,p9,p10,p11,p13,p15,p16,odd,s,gate.crossFour73,qor]
  ·unfold terminalSmall.umR at qs;unfold terminalSmall.utU at qt;linarith only[f183,r88,r90,r91,n0,p9,p10,p12,p13,p14,p15,p16,p17,gate.crossEven73x77,qs,qo]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[f183,gate.short41b,n0,n1,p10,p12,p13,p14,p15,p17,p8,p9,r91,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[f183,gate.short41b,n0,n1,p10,p13,p14,p15,p17,p8,p9,r91,h9]
 ·linarith only[r88,r92,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;linarith only[r88,r90,r91,r92,n0,p9,p10,p14,p15,p17,d1,gate.short41b,gate.nqFour76]
theorem uCeI{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(geoPay6:WideBill6x32 x db (2*dt+du) cash)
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
 (r69:25*db+25*(2*dt+du)<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r59 r60 r61 r62 r63 r64 r65 r66 r67 r68 r69 extra75
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r65]
 ·linarith only[n1,n3,p8,p10,p11,p14,p15,s,gate.short41b,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r65]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[base.hz,n0,p8,p10,p11,p14,p15,gate.short41b,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r63,r66]
  ·linarith only[cover,extra75,r63,r66,n0,n1,p8,p9,p10,p11,p14,p15,dn,tn,un,mv.bn,((show -2735471360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)))]
  ·linarith only[cover,extra75,r63,r66,n0,n1,p8,p9,p10,p11,p14,p15,dn,tn,un,mv.bn,((show -2735471360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)))]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨tri6,add6⟩:=geoPay6
   simp only[qDegree,uDegree,yDegree] at add6
   have wk0:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have wk4:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   unfold EdgeLow128Price76 at f229
   simp only[qDegree,uDegree,yDegree] at f229
   rcases f229 with h|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,h⟩
   ·rcases tri6 with tri6|tri6
    ·linarith only[cover,r66,n0,p8,p9,p12,p13,p14,p15,p16,jn,lm,gm,target,d1,d3,h,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk,mv.roof.lq,gate.crossFour73,wk0,wk4,add6,tri6]
    ·linarith only[add6,mv.un,mv.ht,mv.roof.lbs,h,jn,wk4,d3,d1,tri6,target,wk0,gm,lm,cover,p15,p17,n0,p9,p14,r66,gate.crossFour73,mv.roof.lk]
   ·rcases tri6 with tri6|tri6
    ·linarith only[add6,d3,r66,gate.crossFour73,mv.ht,p14,hi,mv.un,tri6,n0,p15,wk0,mv.roof.lk,p16,jn,lm,gm,mv.roof.lbs,wk4,p9,p8,target,mv.roof.lq,cover,d1,p13,p12]
    ·linarith only[mv.sn,mv.ht,wk0,mv.roof.lbs,p17,p15,add6,gate.crossFour73,tri6,n0,p9,wk4,d3,p14,gm,hi,mv.un,jn,target,cover,lm,r66,d1,mv.ha]
   ·rcases tri6 with tri6|tri6
    ·linarith only[r66,mv.roof.lbs,p16,wk4,wk0,hi,gate.crossFour73,mv.un,d3,n0,tri6,gm,p13,mv.roof.lq,add6,p9,p15,p12,mv.ht,target,d1,cover,p14,p8,jn,mv.roof.lk,lm]
    ·linarith only[mv.roof.lbs,d3,p17,jn,r66,mv.ht,add6,mv.sn,gm,lm,gate.crossFour73,p15,n0,hi,p9,mv.un,wk0,cover,p14,mv.ha,tri6,wk4,d1,target]
   ·rcases tri6 with tri6|tri6
    ·linarith only[p9,gm,p16,wk0,mv.un,target,mv.ht,mv.roof.lbs,lm,p15,p12,d3,hi,jn,gate.crossFour73,p14,p8,tri6,d1,add6,mv.roof.lk,cover,r66,n0,p13,mv.roof.lq,wk4]
    ·linarith only[mv.roof.lbs,d3,target,wk4,jn,add6,p17,tri6,mv.sn,p14,gm,mv.ht,p9,cover,gate.crossFour73,hi,d1,r66,p15,n0,mv.ha,wk0,mv.un,lm]
   ·rcases tri6 with tri6|tri6
    ·linarith only[mv.roof.lk,p9,r63,gm,d3,mv.un,wk0,wk4,n0,p15,p12,r66,gate.crossFour73,d1,jn,p13,lm,mv.roof.lq,mv.ht,mv.roof.lbs,p16,tri6,add6,p8,p14,cover,target]
    ·linarith only[mv.roof.lbs,d3,p15,wk0,gate.crossFour73,wk4,mv.ht,p9,p17,lm,p14,add6,n0,tri6,d1,r63,mv.sn,jn,cover,gm,target,r66,mv.un,mv.ha]
  ·linarith only[r68,n3,p14,p15,odd,ln,lm,gn,nn,target,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk]
theorem uCeJ{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 9)(geoPay6:WideBill6x33 x db (2*dt+du) cash)
 (extra75:82344*db+82344*(2*dt+du)<=0*(x 10/2)+82344*uDegree x+(-82344)*yDegree x+(-48957)*qDegree x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(yDegree x)+24479*((x 18-x 19)/2+yDegree x/4)+5692*((6*(x 18-x 19)+yDegree x)/8)+1423*cash)
 (f269:EdgeMid128Price76 x db (2*dt+du) cash)
 (r70:519*db+519*(2*dt+du)<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*cash)
 (r71:8448<=yDegree x)
 (r72:58*db+51*(2*dt+du)<=7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r73:169913*db+150001*(2*dt+du)<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8))
 (r74:705*db+623*(2*dt+du)<=82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8))
 (r75:86*db+76*(2*dt+du)<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r76:6495*db+5743*(2*dt+du)<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8))
 (r77:125*db+125*(2*dt+du)<=125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r70 r71 r72 r73 r74 r75 r76 r77 extra75
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r71,r76]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r71,r76]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[cover,r71,r75,r77,n0,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0,mv.bn]
  ·linarith only[cover,extra75,r71,r75,n1,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,mv.bn,((show -2735471360+10240*x 1+3328*back-183040*x 4-129184*x 5-26050*x 6<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)))]
  ·linarith only[cover,extra75,r71,r75,n0,n1,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,mv.bn]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨tri6,add6⟩:=geoPay6
   simp only[qDegree,uDegree,yDegree] at add6
   have wk0:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have wk4:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   unfold EdgeMid128Price76 at f269
   simp only[qDegree,uDegree,yDegree] at f269
   rcases f269 with h|⟨h,rate79⟩
   ·rcases tri6 with tri6|tri6
    ·have price311:=e80n311pay ed80;simp only[uDegree,qDegree,yDegree] at price311;linarith only[cover,n0,n1,n3,p8,p9,p12,p13,p14,p15,p16,jn,lm,gm,target,d1,wk0,h,tri6,gate.new6800012,mv.un,mv.ht,mv.floor71,mv.roof.lbs,mv.roof.lq,price311]
    ·have price311:=e80n311pay ed80;simp only[uDegree,qDegree,yDegree] at price311;linarith only[cover,n0,n1,n3,p9,p14,p15,p17,jn,lm,gm,target,d1,wk0,h,tri6,gate.new6800006,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs,price311]
   ·rcases tri6 with tri6|tri6
    ·have price311:=e80n311pay ed80;simp only[uDegree,qDegree,yDegree] at price311;rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[cover,r71,n0,n1,p8,p9,p12,p13,p14,p15,p16,jn,lm,gm,target,d1,d3,wk0,rate79,tri6,gate.new6800008,mv.un,mv.ht,mv.roof.lbs,mv.roof.lq,price311];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[cover,r71,n0,n1,p9,p13,p14,p15,p16,jn,lm,gm,target,d1,d3,wk0,rate79,tri6,gate.new6800008,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.ldet,mv.roof.lbs,price311,u78,v78]
    ·exact Or.elim mv.geo79.2
       (fun⟨g2A,g2B⟩ => by linarith only[cover,r71,r75,r76,n0,p8,p9,p10,p15,jn,lm,gm,target,d3,d5,wk0,rate79,tri6,g2B,gate.new6800008,mv.un,mv.ht,mv.roof.ldet,mv.roof.lbs])
       (fun rest79=>Or.elim rest79
        (fun⟨g2A,g2B⟩ => by linarith only[cover,r71,r75,r76,n0,p9,p10,p15,jn,lm,gm,target,d3,d5,wk0,rate79,tri6,g2A,gate.new6800008,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk])
        (fun⟨g2A,g2B⟩ => Or.elim mv.geo79.1
         (fun⟨g1A,g1B⟩ => by linarith only[cover,r71,r75,r76,n0,p9,p15,p16,p17,jn,lm,gm,target,d3,d5,wk0,rate79,tri6,g2A,g1A,gate.new6800008,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk])
         (fun rest79=>Or.elim rest79
          (fun⟨g1A,g1B⟩ => by linarith only[cover,r71,r75,r76,n0,p9,p15,p16,p17,jn,lm,gm,target,d3,d5,wk0,rate79,tri6,g2A,g1B,gate.new6800008,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk])
          (fun⟨g1A,g1B⟩ => by linarith only[cover,r71,r75,r76,n0,p9,p14,p15,p16,p17,jn,lm,gm,target,d3,d5,wk0,rate79,g2A,g1A,gate.new6800008,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.lbs]))))
  ·exact(by linarith only[cover,r71,r76,r77,n0,n3,p9,p14,p15,jt,lm,gn,nn,target,fit.range,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.lbs,mv.roof.lk])
theorem uCd6{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(rate79:102*db+94*(2*dt+du)<=8*(x 10/2)+86*(uDegree x)+(-89)*(yDegree x)+(-65)*(qDegree x)+73*(x 4+x 5)+(-116)*(x 6)+44*(-64)+108*(((x 15-2*x 19)/3))+32*((x 18-x 19)/2+yDegree x/4)+2*(cash)+8*(qDegree x-x 14+db))(geoPay6:WideBill6x64 x db (2*dt+du) cash)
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
 (r87:70564*db+62376*(2*dt+du)<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at rate79
 simp only[qDegree,uDegree,yDegree] at r78 r79 r80 r81 r82 r83 r84 r85 r86 r87 extra75
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r82,r86]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r82,r86]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[cover,extra75,r82,r87,n0,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0,mv.bn]
  ·linarith only[fit.high,extra75,r82,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,nn]
  ·linarith only[fit.high,extra75,r82,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,nn]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨tri6,add6⟩:=geoPay6
   simp only[qDegree,uDegree,yDegree] at add6
   have wk0:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have wk4:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   rcases tri6 with tri6|tri6
   ·linarith only[cover,rate79,n0,n1,p8,p9,p12,p13,p14,p15,p16,jn,lm,gm,target,d3,wk0,wk4,tri6,gate.new6800011,gate.new6800012,mv.un,mv.ht,mv.roof.lbs,mv.roof.lq]
   ·linarith only[cover,rate79,r82,n0,n1,p9,p14,p15,p17,jn,lm,gm,target,d3,wk0,wk4,tri6,gate.new6800011,gate.new6800012,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.lbs]
  ·linarith only[cover,extra75,r78,r79,r80,n0,p9,p14,p15,jn,lm,gn,nn,target,mv.dn,mv.tn,mv.un,mv.roof.lbs,mv.roof.lk,fit.range]
theorem uCd7{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(geoPay6:WideBill6x64 x db (2*dt+du) cash)
 (f348:EdgeHigh256Price76 x db (2*dt+du) cash)
 (r88:70564*db+62376*(2*dt+du)<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))
 (r89:1970*db+1970*(2*dt+du)<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*cash)
 (r90:4096<=yDegree x)
 (r91:86*db+76*(2*dt+du)<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r92:880943*db+778320*(2*dt+du)<=102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8))
 (r93:62*db+62*(2*dt+du)<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r88 r89 r90 r91 r92 r93
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r90,r92]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r90,r92]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[cover,r88,r89,r90,n0,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0,mv.bn]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,cover,r88,r89,r90,d0]
  ·linarith only[nn,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,r88,r89,r90,d0]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨tri6,add6⟩:=geoPay6
   simp only[qDegree,uDegree,yDegree] at add6
   have wk0:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have wk4:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   unfold EdgeHigh256Price76 at f348
   simp only[qDegree,uDegree,yDegree] at f348
   rcases f348 with h|h
   ·rcases tri6 with tri6|tri6
    ·linarith only[p16,gm,gate.crossFour68,p13,p9,target,d3,wk4,mv.un,mv.ht,add6,p8,lm,tri6,mv.roof.lbs,p12,mv.roof.lk,p14,mv.roof.lq,r91,cover,wk0,n0,p15,h,jn,n3]
    ·linarith only[p14,add6,wk0,jn,mv.un,n3,gm,gate.crossFour68,mv.ha,mv.ht,p9,mv.sn,target,h,mv.roof.lbs,r91,p17,p15,lm,tri6,wk4,cover,n0,d3]
   ·have wkEdge256:-3069205040+11110*x 1+4642*back-255310*x 4-186901*x 5-32751*x 6-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j :=
     by unfold work76;exact le_max_of_le_right (le_max_left _ _)
    exact Or.elim tri6
       (fun tr79=>by linarith only[cover,r90,r92,n0,p8,p9,p12,p13,p14,p15,p16,jn,lm,gm,target,d3,add6,wk0,wk4,tr79,gate.new6800011,gate.new6800012,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk,mv.roof.lq])
       (fun tr79=>by linarith only[cover,r90,r92,n0,p9,p14,p15,p17,jn,lm,gm,target,d3,add6,wk0,wk4,tr79,gate.new6800011,gate.new6800012,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.lbs])
  ·linarith only[r90,r91,n3,p14,p15,ln,lm,gn,nn,target,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdk{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (r25:6*0+5*0<=(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r26:39*0+39*0<=39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*cash)
 (r27:2560<=yDegree x)
 (r28:yDegree x<=9344)
 (r29:17*0+15*0<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r30:41*0+36*0<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r31:6697*0+5899*0<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r32:8559*0+7520*0<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r25 r26 r27 r28 r29 r30 r31 r32
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.wr72,r28,r32]
 ·linarith only[n0,n1,p8,p9,p10,p11,p15,gate.wr72,r25,r28,r32]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,gate.crossPlus73,r25,r28,r32]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r25,r28]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r25,r28]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r28,r32]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r28,r32]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p15,odd,gate.crossPlus73,r25,r28]
 ·rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[r25,r28,r31,n0,n1,p9,p10,p11,p13,p15,p16,odd,s,gate.new6800004,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[r25,r28,r29,n0,n1,p9,p10,p12,p13,p15,p16,p17,odd,gate.crossRear9,u78,h78]
 ·exact(by linarith only[n0,n1,n3,p9,p10,p15,p17,gate.short41b,r28,p14,r32])
 ·linarith only[r25,r28,n0,n1,p8,p9,p10,p11,p15,p17,odd,mx1,gate.short63,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;exact False.elim ((by linarith only[r30,r32,n0,n1,n3,p9,p10,p14,p15,p17,d1,gate.short41b,gate.crossFour68,r28]))
theorem uCdl{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (r33:39*0+39*0<=39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r34:22*0+19*0<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r35:45*0+45*0<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r36:9472<=yDegree x)
 (r37:yDegree x<=11904)
 (r38:17*0+15*0<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r39:41*0+36*0<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r40:6697*0+5899*0<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r41:8559*0+7520*0<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r33 r34 r35 r36 r37 r38 r39 r40 r41
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r34,r41,r37]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r34,r41]
 ·linarith only[r37,r38,r41,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r34,r36,r39]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r34,r41]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r37,r41,op1]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r37,r40,r41]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short63,r34,r37,r41]
 ·rcases uAAX base.row with qor|⟨qs,qt,qo⟩
  ·linarith only[r34,r37,r38,r39,n0,p9,p10,p11,p13,p15,p16,odd,s,gate.crossFour73,qor]
  ·unfold terminalSmall.umR at qs;unfold terminalSmall.utU at qt;linarith only[r34,r38,r39,r41,n0,p8,p9,p10,p12,p13,p15,p16,p17,gate.crossEven73x77,qs,qo]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[gate.short41b,n0,n1,n3,p10,p12,p13,p14,p15,p17,p8,r37,r41,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[gate.short41b,n0,n1,n3,p10,p13,p14,p15,p17,p8,r37,r41,h9]
 ·linarith only[r34,r37,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.wr72,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;first | (first | linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r37,r41,d0] | exact False.elim ((by linarith only[d1,n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r37,r41,gate.crossFour73]))) | (rcases gate.crossCubic with hC|hC<;>rcases gate.crossEven75 with hE|hE<;>linarith [n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r37,r41,d0,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
theorem uCdm{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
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
 (r52:25*0+25*0<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r48,r49]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,r43,r49]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r46,r47]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r43,r45,r48]
 ·linarith only[r43,r45,r48,n0,p8,p9,p10,p11,p14,p15,gate.crossEven73,gate.crossPlus73]
 ·linarith only[r47,r49,r50,r51,n0,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·linarith only[r49,r50,r51,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·linarith only[r43,r46,r51,n0,p8,p9,p10,p11,p14,p15,gate.wr72]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[r43,r47,r48,r51,n0,p8,p9,p10,p12,p13,p14,p15,p17,gate.crossEven73x77,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[r43,r47,r48,r51,n0,p8,p9,p10,p13,p14,p15,p17,gate.crossEven73x77,h9]
 ·rcases uAAX base.row with qor|⟨qs,qt,qo⟩
  ·linarith only[r46,r48,n3,p9,p10,p11,p13,p15,p16,odd,s,gate.short41b,base.tight42,qor]
  ·unfold terminalSmall.umR at qs;unfold terminalSmall.utU at qt;linarith only[r46,r48,r51,n3,p10,p12,p13,p15,p16,p17,odd,base.tight42,qs,qo]
 ·linarith only[r43,r46,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.wr72,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[r43,r47,r48,r50,n0,p9,p10,p11,p13,p14,p15,p16,p17,d1,gate.new6800001,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[r43,r47,r48,r50,n0,p9,p10,p11,p13,p15,p16,p17,d1,gate.crossRear9,u78,v78,h78]
theorem uCdn{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (r53:107*0+107*0<=107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (r54:22*0+19*0<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r54a:22*0+19*0<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((4550+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r55:14336<=yDegree x)
 (r56:41*0+36*0<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r57:17598*0+15576*0<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r58:56*0+56*0<=56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r53 r54 r54a r55 r56 r57 r58
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r55,r56]
 ·linarith only[r54,r55,r56,n0,p8,p9,p10,p11,p14,p15,gate.wr72]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r55,r56,op1]
 ·linarith only[r54,r55,r56,n0,p8,p9,p10,p11,p14,p15,gate.wr72]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,r54,r55,r56] | exact(by linarith only[n0,p8,p9,p10,p11,p14,p15,r54,r55,r56,gate.crossEven73,gate.crossPlus73])) | (rcases gate.crossCubic with hC|hC<;>rcases gate.crossEven75 with hE|hE<;>linarith [n0,n1,p8,p9,p10,p11,p14,p15,op3,r54,r55,r56,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r55,r56]
 ·exact(by linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,r55,r56,gate.crossEven73x77])
 ·linarith only[gate.wr72,n0,p10,p11,p14,p15,p8,p9,r54,r55,r56]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[r54,r56,r57,n0,p8,p9,p10,p12,p13,p14,p15,p17,gate.nqFour76,gate.crossEven73x77,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[r54,r56,r57,n0,p8,p9,p10,p13,p14,p15,p17,gate.nqFour76,gate.crossEven73x77,h9]
 ·rcases uAAX base.row with qor|⟨qs,qt,qo⟩
  ·linarith only[r56,r57,n0,n3,p9,p10,p11,p13,p15,p16,odd,s,gate.short41b,qor]
  ·unfold terminalSmall.umR at qs;unfold terminalSmall.utU at qt;linarith only[r56,r57,n3,p9,p10,p12,p13,p15,p16,p17,base.tight42,qs,qt,qo]
 ·linarith only[r54a,r56,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.wr72,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[r54a,r55,r56,r57,n0,p9,p10,p11,p13,p14,p15,p16,p17,d1,gate.new6800001,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[r54a,r55,r56,r57,n0,p9,p10,p11,p13,p15,p16,p17,d1,gate.new6800001,u78,v78,h78]
theorem uCeE{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 4)(rate79:216*db+216*(2*dt+du)<=216*(uDegree x)+(-216)*(yDegree x)+(-133)*(qDegree x)+2*(x 4+x 5)+(-268)*(x 6)+89*(-16)+434*(((18237+257*(x 15-2*x 19))/512))+66*((x 18-x 19)/2+yDegree x/4)+14*((6*(x 18-x 19)+yDegree x)/8)+3*(cash))
 (extra75:15000*db+15000*(2*dt+du)<=15000*uDegree x-15000*yDegree x-9241*qDegree x+13021*(x 4+x 5)-18358*x 6+6161*(-16)+30000*(11*(yDegree x)/20)+4621*((x 18-x 19)/2+yDegree x/4)+742*((6*(x 18-x 19)+yDegree x)/8)+207*cash)
 (r25:6*db+5*(2*dt+du)<=(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r26:39*db+39*(2*dt+du)<=39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*cash)
 (r27:2560<=yDegree x)
 (r28:yDegree x<=9344)
 (r29:17*db+15*(2*dt+du)<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r30:41*db+36*(2*dt+du)<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r31:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r32:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at rate79
 simp only[qDegree,uDegree,yDegree] at r25 r26 r27 r28 r29 r30 r31 r32 extra75
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r25,r28]
 ·linarith only[n1,n3,p8,p9,p10,p11,p15,odd,gate.short41b,mv.dn,mv.tn,mv.un,r25,r28]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[cover,r25,r28,n0,n1,p8,p9,p10,p11,p15,mv.dn,mv.tn,mv.un,mv.bn,extra75,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)),d0]
  ·linarith only[cover,r25,r28,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,extra75,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
  ·linarith only[cover,r25,r28,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,extra75,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   by_cases hi:x 15-2*x 19<=8192
   ·linarith only[cover,rate79,n0,n1,n3,p9,p14,p15,jn,lm,gm,nn,target,d1,gate.new6800006,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs,hi]
   have price658:=e80n658pay ed80 (lt_of_not_ge hi);simp only[uDegree,qDegree,yDegree] at price658;linarith only[cover,r28,n0,n1,p9,p14,p15,jn,lm,target,d1,d5,d7.2.2.1,gate.new6800008,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs,((show -30692914130+99039*x 1+6592*back+30210*x 4-89872*x 5-141128*x 6-132159*db-422369*dt-105632*du-264000*ix+162930*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))),price658]
  ·linarith only[n0,p9,p15,odd,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,mv.roof.lk,cover,r25,r26,r28,jn]
theorem uCeF{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 5)(rate79:216*db+216*(2*dt+du)<=216*(uDegree x)+(-216)*(yDegree x)+(-133)*(qDegree x)+2*(x 4+x 5)+(-268)*(x 6)+89*(-16)+434*(((262144+33*(x 15-2*x 19))/128))+66*((x 18-x 19)/2+yDegree x/4)+14*((6*(x 18-x 19)+yDegree x)/8)+3*(cash))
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
 simp only[qDegree,uDegree,yDegree] at rate79
 simp only[qDegree,uDegree,yDegree] at r33 r34 r35 r36 r37 r38 r39 r40 r41 extra75 f595
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r37,r40]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r37,r40]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[cover,r33,r34,r37,n0,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0,mv.bn]
  ·linarith only[cover,f595,r34,r37,n0,n1,p8,p9,p10,p11,p14,p15,dn,tn,un,mv.bn,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
  ·linarith only[fit.high,f595,r37,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,nn]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price703:=e80n703pay ed80;simp only[uDegree,qDegree,yDegree] at price703;linarith only[cover,rate79,r37,n0,n1,p9,p14,p15,jn,lm,target,d1,d7.2.2.1,gate.new6800008,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs,((show -30692914130+99039*x 1+6592*back+30210*x 4-89872*x 5-141128*x 6-132159*db-422369*dt-105632*du-264000*ix+162930*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))),price703]
  ·linarith only[r39,r41,p14,p15,s,jn,ln,lm,fit.range,fit.spread,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk]
theorem uCeG{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(rate79:42*db+38*(2*dt+du)<=4*(x 10/2)+34*(uDegree x)+(-38)*(yDegree x)+(-27)*(qDegree x)+48*(x 4+x 5)+(-48)*(x 6)+18*(-16)+24*(((4550+(x 15-2*x 19))/3))+14*((x 18-x 19)/2+yDegree x/4)+1*(cash)+4*(qDegree x-x 14+db))(geoPay6:WideBill6x16 x db (2*dt+du) cash)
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
 simp only[qDegree,uDegree,yDegree] at rate79
 simp only[qDegree,uDegree,yDegree] at r42 r43 r44 r45 r46 r47 r48 r49 r50 r51 r52 extra75
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p9,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.lk,r43,r49]
 ·linarith only[n1,n3,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.roof.low,mv.roof.lk,r43,r49]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[cover,extra75,r42,r43,n0,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0,mv.bn]
  ·linarith only[extra75,r42,r43,r46,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,nn]
  ·linarith only[fit.high,extra75,r43,r46,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,cover,nn]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨tri6,add6⟩:=geoPay6
   simp only[qDegree,uDegree,yDegree] at add6
   have wk0:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have wk4:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   rcases tri6 with tri6|tri6
   ·linarith only[cover,rate79,r45,r51,n0,n3,p8,p9,p10,p12,p13,p14,p15,p16,jn,lm,gm,target,d3,wk0,wk4,tri6,gate.new6800012,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk]
   ·exact Or.elim mv.geo79.2
      (fun⟨g2A,g2B⟩ => by linarith only[cover,rate79,r45,r51,n0,n3,p9,p10,p15,jn,lm,gm,target,d3,wk0,wk4,tri6,g2B,gate.new6800006,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk])
      (fun rest79=>Or.elim rest79
       (fun⟨g2A,g2B⟩ => by linarith only[cover,rate79,r45,r51,n0,n3,p9,p10,p15,jn,lm,gm,target,d3,wk0,wk4,tri6,g2A,gate.new6800006,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk])
       (fun⟨g2A,g2B⟩ => Or.elim mv.geo79.1
        (fun⟨g1A,g1B⟩ => by linarith only[cover,rate79,r45,r51,n0,n3,p9,p15,p16,p17,jn,lm,gm,target,d3,wk0,wk4,tri6,g2A,g1A,gate.new6800006,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk])
        (fun rest79=>Or.elim rest79
         (fun⟨g1A,g1B⟩ => by linarith only[cover,rate79,r45,r51,n0,n3,p9,p15,p16,p17,jn,lm,gm,target,d3,wk0,wk4,tri6,g2A,g1B,gate.new6800006,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk])
         (fun⟨g1A,g1B⟩ => Or.elim (mv.roof.cut base.row)
          (fun cut=>by linarith only[cover,rate79,r45,r51,n0,n3,p9,p15,p16,p17,jn,lm,gm,target,d3,wk0,wk4,tri6,g2A,g1A,cut,gate.new6800006,mv.un,mv.ht,mv.roof.lphi,mv.roof.lbs])
          (fun⟨cc,pp,bb⟩ => by unfold terminalSmall.umR at cc;unfold terminalSmall.utU at pp;linarith only[cover,rate79,r45,r51,n0,n3,p9,p15,p16,jn,lm,gm,target,d3,wk0,wk4,tri6,g2A,g1A,cc,bb,gate.new6800006,mv.un,mv.ht,mv.roof.ldet,mv.roof.lbs,mv.roof.lk])))))
  ·linarith only[n0,p10,p14,p15,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r42,r45,jn]
theorem uCeH{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 7)(geoPay6:WideBill6x16 x db (2*dt+du) cash)
 (x9e873:EdgeHyp9x873 x db (2*dt+du) cash)
 (extra75:8036*db+8018*(2*dt+du)<=18*(x 10/2)+8000*uDegree x+(-8010)*yDegree x+(-4853)*qDegree x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+yDegree x)/3)+2428*((x 18-x 19)/2+yDegree x/4)+592*((6*(x 18-x 19)+yDegree x)/8)+146*cash)
 (f676:EdgeWide64Price76 x db (2*dt+du) cash)
 (r53:107*db+107*(2*dt+du)<=107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*cash)
 (r54:22*db+19*(2*dt+du)<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))
 (r55:14336<=yDegree x)
 (r56:41*db+36*(2*dt+du)<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8))
 (r57:17598*db+15576*(2*dt+du)<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8))
 (r58:56*db+56*(2*dt+du)<=56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold EdgeHyp9x873 at x9e873
 simp only[qDegree,uDegree,yDegree] at r53 r54 r55 r56 r57 r58 extra75 x9e873
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r55,r56]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r55,r56]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·first | (first | linarith only[nn,n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r54,r55,r56] | linarith only[nn,d0,n0,p14,p15,mv.dn,mv.tn,mv.un,r54,r55,r56,mv.sn,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk]) | (rcases gate.crossCubic with hC|hC<;>rcases gate.crossEven75 with hE|hE<;>linarith [n0,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r54,r55,r56,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73,fit.low,fit.high,fit.den,fit.area,fit.size,fit.gap,fit.width,fit.range,fit.spread,fit.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.floor71,mv.roof.ldeg,mv.roof.low,mv.roof.lk,mv.roof.ldet,mv.roof.lphi,mv.roof.lq,mv.tail.1,mv.tail.2])
  ·linarith only[fit.high,extra75,r53,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,nn]
  ·linarith only[cover,extra75,r54,r55,n0,n1,p8,p9,p10,p11,p14,p15,dn,tn,un,mv.bn,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨tri6,add6⟩:=geoPay6
   simp only[qDegree,uDegree,yDegree] at add6
   have wk0:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have wk4:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   unfold EdgeWide64Price76 at f676
   simp only[qDegree,uDegree,yDegree] at f676
   rcases f676 with h|h
   ·rcases tri6 with tri6|tri6
    ·linarith only[d3,mv.roof.lq,add6,mv.roof.lk,gate.crossFour73,lm,p15,p14,p13,p9,p8,mv.un,target,p16,p12,mv.ht,n0,r56,jn,gate.crossPlus73,wk4,gm,cover,tri6,h,wk0,mv.roof.lbs]
    ·linarith only[target,p17,mv.sn,mv.ha,mv.un,wk0,add6,p9,gm,lm,gate.crossFour73,gate.crossPlus73,jn,n0,p14,wk4,r56,p15,cover,h,d3,mv.roof.lbs,tri6,mv.ht]
   ·rcases tri6 with tri6|tri6
    ·by_cases hi:17280<=x 15-2*x 19; · linarith only[cover,r56,n0,n1,p8,p9,p12,p13,p14,p15,p16,jn,lm,target,d3,add6,wk0,wk4,tri6,gate.new6800008,gate.new6800011,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk,mv.roof.lq,hi]
     have price827:=e80n827pay ed80 (lt_of_not_ge hi);simp only[uDegree,qDegree,yDegree] at price827;linarith only[cover,r55,r56,r57,n0,n1,p8,p9,p10,p12,p13,p14,p15,p16,jn,lm,gm,target,d3,wk4,tri6,gate.new6800011,mv.un,mv.ht,mv.roof.ldet,mv.roof.lbs,price827]
    ·linarith only[cover,r55,r56,n0,n1,p9,p14,p15,p17,jn,lm,gm,target,d3,add6,wk0,wk4,tri6,gate.new6800011,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.lbs]
  ·linarith only[r55,r56,n0,p9,p14,p15,jn,lm,gn,nn,target,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.lbs,mv.roof.lk,fit.range]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCde{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (r94:45*0+45*0<=45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r95:45*0+45*0<=45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*cash)
 (r96:1024<=yDegree x)
 (r97:yDegree x<=3072)
 (r98:137*0+121*0<=16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8))
 (r99:93579*0+82645*0<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r100:88192*0+77882*0<=10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8))
 (r101:7925*0+7001*0<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r102:25*0+25*0<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r94 r95 r96 r97 r98 r99 r100 r101 r102
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r96,r101]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r96,r101]
 ·linarith only[r96,r99,r100,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·linarith only[r101,n0,p8,p9,p10,p11,p14,p15,p17,odd,s,gate.highPeak72]
 ·linarith only[r96,r101,n0,n1,p8,p9,p10,p11,p14,p15,gate.nqFour76,gate.crossEven73x77]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r96,r98]
 ·linarith only[r101,n0,n1,n3,p8,p9,p10,p11,p14,p15,odd,gate.crossEven73]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.wr72,r96,r99,r101]
 ·rcases uAAX base.row with qor|⟨qs,qt,qo⟩
  ·linarith only[r96,r99,r100,r101,n0,p9,p10,p11,p13,p15,p16,odd,s,gate.crossRear9,qor]
  ·unfold terminalSmall.umR at qs;unfold terminalSmall.utU at qt;linarith only[r96,r98,r101,n0,n1,p9,p10,p12,p13,p14,p15,p16,p17,gate.crossEven73,qs,qo]
 ·rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[r97,r99,r100,n3,p11,p13,p16,odd,s,base.tight42,gate.short41b,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[r97,r99,r100,n3,p12,p13,p16,p17,odd,base.tight42,u78,v78,h78]
 ·linarith only[r101,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;exact False.elim ((by linarith only[r96,r99,r100,r101,n0,p9,p10,p14,p15,p17,d1,base.hz,gate.new6800010]))
theorem uCdf{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (r103:50*0+50*0<=50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r104:4096<=yDegree x)
 (r105:86*0+76*0<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r106:93579*0+82645*0<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r107:7925*0+7001*0<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r108:62*0+62*0<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r103 r104 r105 r106 r107 r108
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r104,r107]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r104,r107]
 ·linarith only[r104,r105,r106,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r104,r107]
 ·rcases uAAX base.row with qor|⟨qs,qt,qo⟩
  ·linarith only[r104,r105,r106,r107,n0,p9,p10,p11,p13,p15,p16,odd,s,gate.crossRear9,qor]
  ·unfold terminalSmall.umR at qs;unfold terminalSmall.utU at qt;linarith only[r104,r105,r107,n0,n1,p9,p10,p12,p13,p15,p16,p17,odd,gate.crossEven73x77,qs,qo]
 ·rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[r105,r106,n0,n3,p9,p10,p11,p13,p15,p16,odd,s,gate.short41b,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[r105,r107,n3,p9,p10,p12,p13,p15,p16,p17,odd,base.tight42,u78,h78]
 ·linarith only[r107,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossEven73,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;exact False.elim ((by linarith only[r107,n0,n1,n3,p9,p10,p14,p15,p17,d1,gate.short41b,gate.crossFour68,r104]))
theorem uCdg{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (extra75:5664*0+5003*0<=661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r109:35*0+35*0<=35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (extra75:5664*0+5003*0<=661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r110:2048<=yDegree x)
 (r111:yDegree x<=2048)
 (r112:109*0+96*0<=13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8))
 (r113:1213*0+1071*0<=142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8))
 (r114:25*0+25*0<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r109 r110 r111 r112 r113 r114 extra75 extra75
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112]
 ·linarith only[extra75,r112,n0,p8,p9,p10,p11,p14,p15,odd,gate.wr72]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.cross15,r110,r112]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112] | exact(by linarith only[extra75,p8,p9,p10,p11,p14,p15,r110,r112,base.tight42])) | (rcases gate.crossCubic with hC|hC<;>rcases gate.crossEven75 with hE|hE<;>linarith [n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r110,r112,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[extra75,r110,r112,n0,p8,p9,p10,p11,p14,p15,gate.nqFour76,gate.crossEven73x77]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossPlus73,r110,r112]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r110,r112,r113]
 ·linarith only[extra75,r110,r112,n0,p8,p9,p10,p11,p14,p15,gate.wr72]
 ·rcases uAAX base.row with qor|⟨qs,qt,qo⟩
  ·linarith only[extra75,r110,r112,r113,n0,p9,p10,p11,p13,p15,p16,odd,s,gate.crossRear9,qor]
  ·unfold terminalSmall.umR at qs;unfold terminalSmall.utU at qt;linarith only[extra75,r110,r112,r113,n0,p9,p10,p12,p13,p14,p15,p16,p17,gate.crossEven73x77,qs,qo]
 ·rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[r111,r112,r113,n3,p11,p13,p16,odd,s,base.tight42,gate.short41b,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[r111,r112,r113,n3,p12,p13,p16,p17,odd,base.tight42,u78,v78,h78]
 ·linarith only[extra75,r111,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.wr72,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;exact False.elim ((by linarith only[r112,r113,n0,p9,p10,p14,p15,p17,d1,gate.short41b,gate.crossFour73,r110,n1]))
theorem uCdh{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (r115:176*0+176*0<=176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*cash)
 (r116:4096<=yDegree x)
 (r117:86*0+76*0<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r118:280652*0+247934*0<=32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8))
 (r119:6502*0+5744*0<=758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8))
 (r120:47*0+41*0<=6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r115 r116 r117 r118 r119 r120
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r120]
 ·linarith only[base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.cross13,r116,r117]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p14,p15,op3,r116,r118,r120] | exact(by linarith only[n0,p8,p9,p10,p11,p14,p15,r116,r118,r120,gate.crossEven73,gate.crossPlus73])) | (rcases gate.crossCubic with hC|hC<;>rcases gate.crossEven75 with hE|hE<;>linarith [n0,n1,p8,p9,p10,p11,p14,p15,op3,r116,r118,r120,base.hz,base.short39,base.tight42,gate.short41b,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,op3,r116,r119,op1]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour73,r116,r119]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,gate.short41b,r116,r118,r120]
 ·rcases uAAX base.row with qor|⟨qs,qt,qo⟩
  ·linarith only[r116,r119,r120,n0,p9,p10,p11,p13,p15,p16,odd,s,gate.crossFour73,gate.crossRear9,qor]
  ·unfold terminalSmall.umR at qs;unfold terminalSmall.utU at qt;linarith only[r116,r118,r119,r120,n0,p9,p10,p12,p13,p14,p15,p16,p17,gate.crossEven73x77,qs,qo]
 ·rcases uAAX base.row with cc|⟨u78,v78,h78⟩;linarith only[r119,n0,n1,n3,p9,p10,p11,p13,p15,p16,odd,s,base.tight42,cc];unfold terminalSmall.umR at u78;unfold terminalSmall.utU at v78;linarith only[r119,n0,n1,n3,p9,p10,p12,p13,p15,p16,p17,base.tight42,u78,v78,h78]
 ·linarith only[r120,n0,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossFour68,gate.crossFour73,gate.crossEven73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;exact False.elim ((by linarith only[r119,r120,n0,n1,p9,p10,p14,p15,p17,d1,gate.short41b,gate.crossFour73,r116]))
theorem uCd8{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 12)(rate79:154*db+142*(2*dt+du)<=12*(x 10/2)+130*(uDegree x)+(-54)*(yDegree x)+(-98)*(qDegree x)+108*(x 4+x 5)+(-192)*(x 6)+66*(-128)+20*((((x 15-2*x 19)-1016)/8))+48*((x 18-x 19)/2+yDegree x/4)+3*(cash)+12*(qDegree x-x 14+db))(geoPay6:WideBill6x64 x db (2*dt+du) cash)
 (x9e1079:EdgeHyp9x1079 x db (2*dt+du) cash)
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
 (r102:25*db+25*(2*dt+du)<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at rate79
 unfold EdgeHyp9x1079 at x9e1079
 simp only[qDegree,uDegree,yDegree] at r94 r95 r96 r97 r98 r99 r100 r101 r102 extra75 f878 x9e1079
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,fit.den,mv.tn,mv.un,mv.sn,mv.ha,r96,r100]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,base.short39,mv.dn,mv.tn,mv.un,r96,r100]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.wr72,mv.dn,mv.tn,mv.un,r96,r101]
  ·linarith only[cover,f878,r94,r96,r101,n1,p8,p9,p10,p11,p14,p15,dn,tn,un,mv.bn,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
  ·linarith only[fit.high,f878,r96,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,nn]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨tri6,add6⟩:=geoPay6
   simp only[qDegree,uDegree,yDegree] at add6
   have wk0:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have wk4:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   rcases tri6 with tri6|tri6
   ·have price1053:=e80n1053pay ed80;simp only[uDegree,qDegree,yDegree] at price1053;linarith only[cover,rate79,x9e1079,r96,n0,p8,p9,p12,p13,p14,p15,p16,jn,lm,gm,target,d3,d5,wk0,tri6,gate.new6800011,mv.un,mv.ht,mv.roof.lbs,mv.roof.lk,mv.roof.lq,price1053]
   ·have price1053:=e80n1053pay ed80;simp only[uDegree,qDegree,yDegree] at price1053;linarith only[cover,rate79,x9e1079,r96,n0,p9,p14,p15,p17,jn,lm,gm,target,d3,d5,wk0,tri6,gate.new6800011,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.lbs,price1053]
  ·linarith only[n0,p9,p14,p15,fit.low,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,cover,r94,r96,jn]
theorem uCd9{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(geoPay6:WideBill6x64 x db (2*dt+du) cash)
 (extra75:821300*db+821299*(2*dt+du)<=1*(x 10/2)+821298*uDegree x+(-821295)*yDegree x+(-492226)*qDegree x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(yDegree x)+246115*((x 18-x 19)/2+yDegree x/4)+55305*((6*(x 18-x 19)+yDegree x)/8)+13826*cash)
 (r103:50*db+50*(2*dt+du)<=50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r104:4096<=yDegree x)
 (r105:86*db+76*(2*dt+du)<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r106:93579*db+82645*(2*dt+du)<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8))
 (r107:7925*db+7001*(2*dt+du)<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8))
 (r108:62*db+62*(2*dt+du)<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r103 r104 r105 r106 r107 r108 extra75
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r104,r107]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r104,r107]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r104,r107]
  ·linarith only[cover,extra75,r104,r107,n0,n1,p8,p9,p10,p11,p14,p15,dn,tn,un,mv.bn,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
  ·linarith only[cover,extra75,r104,r107,n0,n1,p8,p9,p10,p11,p14,p15,dn,tn,un,mv.bn,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨tri6,add6⟩:=geoPay6
   simp only[qDegree,uDegree,yDegree] at add6
   have wk0:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have wk4:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   rcases tri6 with tri6|tri6
   ·linarith only[n1,mv.ht,wk4,add6,target,mv.un,tri6,p16,p14,wk0,p13,n0,n3,lm,jn,mv.roof.lbs,p9,cover,r107,mv.roof.lk,mv.roof.lq,p12,p15,r104,gate.crossFour68,d3,p8]
   ·linarith only[p9,r107,wk4,wk0,n3,jn,mv.ht,mv.roof.lbs,target,mv.ha,r104,n0,gate.crossFour68,p15,tri6,p17,mv.un,d3,add6,n1,lm,p14,mv.sn,cover]
  ·linarith only[r107,n3,p14,p15,odd,jn,ln,lm,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk]
theorem uCeA{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 14)(geoPay6:WideBill6x64 x db (2*dt+du) cash)
 (x9e1160:EdgeHyp9x1160 x db (2*dt+du) cash)
 (extra75:8225*db+8224*(2*dt+du)<=1*(x 10/2)+8223*uDegree x+(-8220)*yDegree x+(-4932)*qDegree x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*cash)
 (f954:500007*db+500006*(2*dt+du)<=1*(x 10/2)+500005*uDegree x+(-499999)*yDegree x+(-300501)*qDegree x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+yDegree x/4)+33576*((6*(x 18-x 19)+yDegree x)/8)+8394*cash)
 (r109:35*db+35*(2*dt+du)<=35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r110:2048<=yDegree x)
 (r111:yDegree x<=2048)
 (r112:109*db+96*(2*dt+du)<=13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8))
 (r113:1213*db+1071*(2*dt+du)<=142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8))
 (r114:25*db+25*(2*dt+du)<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold EdgeHyp9x1160 at x9e1160
 simp only[qDegree,uDegree,yDegree] at r109 r110 r111 r112 r113 r114 extra75 f954 x9e1160
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r110,r112]
 ·linarith only[n1,n3,p8,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r110,r112]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[cover,x9e1160,r109,r110,n0,p9,p10,p14,p15,nn,dn,tn,un,d0,mv.bn]
  ·linarith only[fit.high,f954,r110,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,nn]
  ·linarith only[fit.high,f954,r110,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,nn]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   obtain⟨tri6,add6⟩:=geoPay6
   simp only[qDegree,uDegree,yDegree] at add6
   have wk0:-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_max_left _ _) (le_max_right _ _)
   have wk4:-2786557440+8960*(x 1)+6912*back-380160*(x 4)-294336*(x 5)-40199*(x 6)-588800*db+481792*dt-15872*du+552960*ix-40896*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=by
    unfold work76
    exact le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)
   rcases tri6 with tri6|tri6
   ·have price1156:=e80n1156pay ed80;simp only[uDegree,qDegree,yDegree] at price1156;linarith only[cover,x9e1160,r110,n0,n1,p8,p9,p10,p12,p13,p14,p15,p16,jn,lm,gm,target,d1,d3,wk0,tri6,gate.new6800011,mv.un,mv.ht,mv.roof.lbs,price1156]
   ·have price1156:=e80n1156pay ed80;simp only[uDegree,qDegree,yDegree] at price1156;linarith only[cover,x9e1160,r110,n0,n1,p9,p14,p15,p17,jn,lm,gm,target,d1,d3,wk0,tri6,gate.new6800011,mv.un,mv.sn,mv.ht,mv.ha,mv.roof.lbs,price1156]
  ·linarith only[gate.short63,fit.area,r110,r112,n0,p8,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.low,jn]
theorem uCeB{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 15)
 (x9e1200:EdgeHyp9x1200 x db (2*dt+du) cash)
 (extra75:821298*db+821297*(2*dt+du)<=1*(x 10/2)+821296*uDegree x+(-821293)*yDegree x+(-492088)*qDegree x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(yDegree x)+246109*((x 18-x 19)/2+yDegree x/4)+54996*((6*(x 18-x 19)+yDegree x)/8)+13749*cash)
 (r115:176*db+176*(2*dt+du)<=176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*cash)
 (r116:4096<=yDegree x)
 (r117:86*db+76*(2*dt+du)<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8))
 (r118:280652*db+247934*(2*dt+du)<=32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8))
 (r119:6502*db+5744*(2*dt+du)<=758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8))
 (r120:47*db+41*(2*dt+du)<=6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold EdgeHyp9x1200 at x9e1200
 obtain⟨tall6,x9e1200⟩:=x9e1200
 simp only[qDegree,uDegree,yDegree] at r115 r116 r117 r118 r119 r120 extra75 x9e1200
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r116,r119]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,gate.short41b,mv.dn,mv.tn,mv.un,r116,r119]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[r116,r118,r120,n0,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0,mv.bn]
  ·linarith only[cover,extra75,r116,r120,n0,n1,p8,p9,p10,p11,p14,p15,dn,tn,un,mv.bn,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
  ·linarith only[cover,x9e1200,extra75,r116,n0,n1,p8,p9,p10,p11,p14,p15,dn,tn,un,mv.bn,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have wk0:=(show (-3069205040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j)<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _))
   unfold EdgeTall6 at tall6
   simp only[qDegree,uDegree,yDegree] at tall6
   rcases tall6 with ⟨wide,more79|more79⟩|⟨tri6,rate79⟩
   ·linarith only[cover,x9e1200,n0,n3,p9,p14,p15,jn,lm,nn,target,d1,d5,wk0,more79,gate.new6800006,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs]
   ·by_cases hig:8192<=x 15-2*x 19
    ·linarith only[cover,x9e1200,n0,n3,p9,p15,jn,lm,target,d1,d7.2.2.1,wk0,more79,gate.new6800006,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs,((show -30692914130+99039*x 1+6592*back+30210*x 4-89872*x 5-141128*x 6-132159*db-422369*dt-105632*du-264000*ix+162930*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _)) (le_max_right _ _))),hig]
    have price1205:=e80n1205pay ed80 wide (lt_of_not_ge hig)
    simp only[uDegree,qDegree,yDegree] at price1205
    linarith only[cover,x9e1200,n0,n1,p9,p15,jn,lm,gm,target,d1,wk0,wide,more79,gate.new6800011,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs,price1205]
   ·rcases tri6 with tri6|tri6
    ·have price1207:=e80n1207pay ed80;simp only[uDegree,qDegree,yDegree] at price1207;linarith only[cover,r116,x9e1200,n0,n1,p8,p9,p12,p13,p14,p15,p16,jn,lm,gm,target,d1,wk0,tri6,gate.new6800010,mv.un,mv.ht,mv.floor71,mv.roof.lbs,mv.roof.lq,price1207]
    ·have price1207:=e80n1207pay ed80;simp only[uDegree,qDegree,yDegree] at price1207;linarith only[cover,r116,x9e1200,n0,n1,p9,p14,p15,p17,jn,lm,gm,target,d1,wk0,tri6,gate.new6800010,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs,price1207]
  ·linarith only[r119,p14,p15,odd,jn,ln,lm,gate.cross15,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.floor71,mv.roof.low,mv.roof.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCda{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}(ed80:EdgeExtra80 x 0 0 cash 0)
 (x9e1228:EdgeHyp9x1228 x 0 0 cash)
 (r0:107*0+87*0<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r1:32<=yDegree x)
 (r2:6*0+5*0<=1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)):FitsBare69 x z:=by
 unfold EdgeHyp9x1228 at x9e1228
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 x9e1228
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 exfalso
 rcases x9e1228 with ⟨old,hi|cap⟩
 ·have price1240:=e80n1240pay ed80;simp only[uDegree,qDegree,yDegree] at price1240;linarith only[r2,n0,n1,p8,p9,p10,p11,p15,old,hi,gate.short63,price1240]
 ·have price1241:=e80n1241pay ed80;simp only[uDegree,qDegree,yDegree] at price1241;linarith only[n0,n1,p8,p9,p10,p11,p14,p15,cap,base.hz,gate.new6800010,gate.new6800015,price1241]
theorem uCdb{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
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
 (r12:154*0+136*0<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 f1057
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·exact(by linarith only[f1057,r6,n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b])
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7] | exact(by linarith only[r12,n0,n1,p8,p9,p10,p11,p15,r4,r7,gate.short63])) | (rcases gate.crossCubic with hC|hC<;>rcases gate.crossEven75 with hE|hE<;>linarith [n0,n1,p8,p9,p10,p11,p15,odd,gate.short41b,r4,r7,base.hz,base.short39,base.tight42,gate.wr72,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossFour68,r4,r7]
 ·linarith only[base.hz,f1057,gate.crossEven73,n0,n1,odd,p10,p11,p14,p15,p8,p9]
 ·linarith only[f1057,r4,r12,n0,p8,p9,p10,p11,p14,p15,gate.nqFour76,gate.cross22]
 ·linarith only[f1057,r5,r11,n0,n3,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,gate.crossFour68,r4,r10]
 ·linarith only[r4,n0,p8,p9,p10,p11,p14,p15,gate.short41b,gate.wr72,f1057]
 ·linarith only[f1057,gate.crossFour68,gate.short41b,n0,n1,odd,p10,p14,p15,p17,p9,r11]
 ·linarith only[f1057,gate.short41b,n0,n1,n3,p10,p14,p15,p17,p9,r11]
 ·linarith only[f1057,r7,r12,n0,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;exact False.elim ((by linarith only[r10,r11,r12,n0,p9,p10,p14,p15,p17,op3,d1,base.tight42,gate.cross18,n1,gate.wr72,f1057]))
theorem uCdi{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 {cash:ℚ}
 (f1095:5882*0+5182*0<=700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*cash)
 (r13:6*0+5*0<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r14:6*0+5*0<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r15:30*0+30*0<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r16:18624<=yDegree x)
 (r17:35*0+31*0<=4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r18:4518*0+4000*0<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r19:154*0+136*0<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r13 r14 r15 r16 r17 r18 r19 f1095
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[f1095,r16,n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b]
 ·first | (first | linarith only[n0,n1,p8,p9,p10,p11,p15,odd,gate.wr72,r14,r17] | exact(by linarith only[r19,n0,n1,p8,p9,p10,p11,p15,r14,r17,gate.short63])) | (rcases gate.crossCubic with hC|hC<;>rcases gate.crossEven75 with hE|hE<;>linarith [n0,n1,p8,p9,p10,p11,p15,odd,gate.wr72,r14,r17,base.hz,base.short39,base.tight42,gate.short41b,gate.highPeak72,gate.short63,gate.cross3,gate.cross13,gate.cross15,gate.cross18,gate.crossFour68,gate.cross22,gate.crossFour73,gate.crossEven73,gate.crossPlus73])
 ·linarith only[f1095,r16,r18,r19,n0,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·linarith only[f1095,r16,r19,p8,p9,p10,p11,p14,p15,base.tight42]
 ·linarith only[f1095,r16,r19,n0,p8,p9,p10,p11,p14,p15,gate.nqFour76,gate.crossEven73x77]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p15,odd,gate.crossEven73,r13,r17]
 ·linarith only[f1095,r16,r18,r19,n0,p8,p9,p10,p11,p14,p15,gate.crossEven73x77]
 ·linarith only[r16,r19,n0,p8,p9,p10,p11,p14,p15,gate.wr72,f1095]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[f1095,gate.crossFour68,n0,n1,p10,p12,p13,p14,p15,p17,p8,p9,r16,r18,h9]
  ·unfold terminalSmall.uAof at h9;linarith only[f1095,n0,n1,odd,op1,p10,p11,p13,p14,p15,p8,p9,r18,h9]
 ·rcases base.row.first with h9|h9
  ·unfold terminalSmall.uAoe at h9;linarith only[f1095,r18,r19,n0,p8,p9,p10,p12,p13,p14,p15,p17,h9,gate.short41b]
  ·unfold terminalSmall.uAof at h9;linarith only[f1095,r18,r19,n0,p8,p9,p10,p13,p14,p15,p17,h9,gate.short41b]
 ·linarith only[f1095,r18,r19,n0,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;linarith only[f1095,r16,r18,n0,n1,p9,p10,p14,p15,p17,d1,base.hz,gate.new6800010]
theorem uCdj{x:ℕ→ℚ}{z:ℚ}
 (base:BareCore69 x z)(gate:StableGuard63 x z)
 (r20:128<=yDegree x)
 (r21:yDegree x<=2560)
 (r22:17*0+15*0<=2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r23:6697*0+5899*0<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r24:8559*0+7520*0<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((40+11*yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):FitsBare69 x z:=by
 simp only[qDegree,uDegree,yDegree] at r20 r21 r22 r23 r24
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[r21,r24,n3,p8,p9,p10,p11,p14,p15,base.tight42]
 ·linarith only[r21,r24,n0,n1,p8,p9,p10,p11,p14,p15,gate.short63]
 ·linarith only[p14,p15,r23,n1,n0,p8,n3,p9,op1,p10,p11,r21]
 ·linarith only[n0,n1,p14,p11,p10,p8,r24,p9,r21,gate.short41b,p15]
 ·linarith only[p11,p14,p10,n1,r24,p15,p8,op1,gate.short63,n0,p9,r21]
 ·linarith only[n0,p11,r21,p8,p15,n3,p10,n1,p14,r22,op1,p9]
 ·linarith only[p11,p8,n3,p15,p9,p10,r22,r21,op1,n0,p14,r23]
 ·linarith only[n0,p11,p9,r24,n1,gate.short41b,p8,p10,p15,p14,r21]
 ·linarith only[r21,r24,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossEven73x77,gate.crossPlus73]
 ·linarith only[base.hz,gate.crossFour68,n0,n1,p10,p14,p15,p17,p9,r21,r22,r23]
 ·have hm:x 6<=max (max 0 (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)) :=
    le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  linarith only[r21,r24,n0,n1,p8,p9,p10,p11,p14,p15,p17,hm,gate.short63]
 ·by_contra! hd;obtain⟨d0,d1⟩:=hd;linarith only[d0,gate.short41b,n0,n1,n3,op1,p10,p14,p15,p17,p9,r21,r24]
theorem uCd4{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 0)
 (x9e1228:EdgeHyp9x1228 x db (2*dt+du) cash)
 (x9e1352:EdgeHyp9x1352 x db (2*dt+du) cash)
 (r0:107*db+87*(2*dt+du)<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r1:32<=yDegree x)
 (r2:6*db+5*(2*dt+du)<=1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold EdgeHyp9x1352 at x9e1352
 simp only[qDegree,uDegree,yDegree] at r0 r1 r2 x9e1352
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨?_,?_,?_,?_⟩
 ·linarith only[x9e1352,r0,n0,p9,p14,p15,fit.high,fit.range,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.lbs,mv.roof.lk,gate.short63]
 ·linarith only[x9e1352,r0,n1,p8,p9,p10,p11,p14,p15,fit.area,mv.dn,mv.tn,mv.un,gate.short41b]
 ·intro _ _ _ _
  have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  left
  linarith only[x9e1352,r0,n0,p8,p9,p10,p11,p14,p15,fit.high,fit.area,mv.dn,mv.tn,mv.un,mv.bn,nn]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  simp only[add_zero] at target
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have r79cap:=x9e1228.1
   simp only[qDegree,uDegree,yDegree] at r79cap
   have price1399:=e80n1399pay ed80;simp only[uDegree,qDegree,yDegree] at price1399;linarith only[p9,p14,p15,jn,lm,gn,nn,target,d9,r79cap,gate.new6800008,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs,mv.roof.lk,fit.area,fit.range,d5,price1399]
  ·linarith only[x9e1352,r0,n0,p9,p14,p15,fit.area,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.roof.lbs,mv.roof.lk,lm,gn,nn,target]
theorem uCd5{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 1)(rate79:34*db+34*(2*dt+du)<=34*(uDegree x)+(-29)*(yDegree x)+(-21)*(qDegree x)+(-48)*(x 6)+14*(-8)+31*(((17408+(x 15-2*x 19))/3))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*(cash))
 (extra75:250*db+246*(2*dt+du)<=4*(x 10/2)+242*uDegree x-235*yDegree x-152*qDegree x+289*(x 4+x 5)-300*x 6+102*(-8)+279*((17408+(yDegree x))/3)+76*((x 18-x 19)/2+yDegree x/4)+20*((6*(x 18-x 19)+yDegree x)/8)+5*cash)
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
 simp only[qDegree,uDegree,yDegree] at rate79
 simp only[qDegree,uDegree,yDegree] at r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 extra75
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,s,gate.short41b,mv.tn,mv.un,mv.sn,mv.ha,r11]
 ·linarith only[base.hz,n1,p8,p10,p11,p14,p15,s,gate.cross15,fit.high,fit.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.low,r11]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[cover,rate79,r4,r12,n0,n1,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0]
  ·linarith only[cover,r4,r12,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,extra75,nn,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
  ·linarith only[cover,rate79,extra75,r11,r12,n0,n1,p8,p9,p10,p11,p14,p15,nn,dn,tn,un]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price1444:=e80n1444pay ed80;simp only[uDegree,qDegree,yDegree] at price1444;linarith only[cover,rate79,r11,r12,n0,n1,p8,p9,p10,p14,p15,jn,lm,gm,target,d3,gate.new6800011,mv.un,mv.ht,mv.roof.ldet,mv.roof.lbs,((show -3069205040+11110*x 1+4642*back-255310*x 4-186901*x 5-32751*x 6-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _))),price1444]
  ·linarith only[cover,extra75,r5,r10,n0,n3,p9,p14,p15,jt,lm,gn,nn,target,fit.range,mv.tn,mv.un,mv.sn,mv.ha,mv.roof.lbs,mv.roof.lk]
theorem uCeC{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)(ed80:EdgeExtra80 x db (2*dt+du) cash 2)(rate79:70*db+70*(2*dt+du)<=70*(uDegree x)+(-70)*(yDegree x)+(-44)*(qDegree x)+2*(x 4+x 5)+(-85)*(x 6)+31*(-8)+135*(((33826+129*(x 15-2*x 19))/256))+20*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8)+1*(cash))
 (extra75:4086*db+4086*(2*dt+du)<=4086*uDegree x-4085*yDegree x-2407*qDegree x+3548*(x 4+x 5)-5000*x 6+1606*(-8)+1204*((x 18-x 19)/2+yDegree x/4)+251*((6*(x 18-x 19)+yDegree x)/8)+54*cash)
 (r13:6*db+5*(2*dt+du)<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r14:6*db+5*(2*dt+du)<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))
 (r15:30*db+30*(2*dt+du)<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+cash)
 (r16:18624<=yDegree x)
 (r17:35*db+31*(2*dt+du)<=4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
 (r18:4518*db+4000*(2*dt+du)<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8))
 (r19:154*db+136*(2*dt+du)<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at rate79
 simp only[qDegree,uDegree,yDegree] at r13 r14 r15 r16 r17 r18 r19 extra75
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,gate.short41b,fit.high,mv.tn,mv.un,mv.sn,mv.ha,r16,r18]
 ·linarith only[n1,p8,p9,p10,p11,p14,p15,gate.short41b,fit.area,mv.dn,mv.tn,mv.un,r16,r18]
 ·have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine⟨?_,?_,?_⟩
  ·linarith only[cover,rate79,extra75,r19,n0,p8,p9,p10,p11,p14,p15,nn,dn,tn,un,d0,mv.bn]
  ·linarith only[fit.high,extra75,r16,n0,n1,p9,p10,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,cover,nn]
  ·linarith only[cover,r16,r19,n0,n1,p8,p9,p10,p11,p14,p15,mv.dn,mv.tn,mv.un,mv.bn,extra75,(show (-2735471360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=unit76 (x 1) (x 4) (x 5) (x 6) back from le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have price1486:=e80n1486pay ed80;simp only[uDegree,qDegree,yDegree] at price1486;linarith only[cover,rate79,n0,n1,n3,p9,p14,p15,jn,lm,gm,target,d1,gate.new6800011,mv.un,mv.sn,mv.ht,mv.ha,mv.floor71,mv.roof.lbs,((show -3069205040+11110*x 1+4642*back-255310*x 4-186901*x 5-32751*x 6-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _))),price1486]
  ·linarith only[r16,r18,p14,p15,jn,ln,lm,fit.size,fit.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.roof.low,mv.roof.lk]
theorem uCeD{x:ℕ→ℚ}{z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z)(fit:FitsBare69 x z)
 (mv:MoveBare69 x z ee db dt du ix sl back)(bound:du<=db)
 {cash:ℚ}(cover:cash<=back)
 (r20:128<=yDegree x)
 (r21:yDegree x<=2560)
 (r22:17*db+15*(2*dt+du)<=2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8))
 (r23:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8))
 (r24:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((40+11*yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r20 r21 r22 r23 r24
 obtain⟨n0,n1,n3,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,odd,_,_,_,s⟩:=base.row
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
 refine⟨relaxSpan77 mv.dn mv.tn ?_,?_,?_,?_⟩
 ·linarith only[gate.short41b,mv.ha,mv.sn,mv.un,mv.tn,p14,p15,p11,p10,p8,p9,n3,n0,n1,r23,r21]
 ·linarith only[p15,p14,r21,op2,mv.dn,mv.tn,mv.un,base.hz,p11,p10,p8,p9,n1,n3,r23]
 ·intro _ _ _ _
  left
  have nn:0<=unit76 (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  linarith only[r21,r24,n0,n1,n3,p8,p9,p10,p11,p14,p15,nn,mv.dn,mv.tn,mv.un,mv.bn]
 ·intro j l g jn jt jm ln lm gn gm target
  have nn:0<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  have w0:-3069205040+11110*x 1+4642*back-255310*x 4-186901*x 5-32751*x 6-415800*db+318472*dt-15752*du+371360*ix-38236*j<=work76 (x 1) (x 4) (x 5) (x 6) db dt du ix back j :=
    by unfold work76;exact le_max_of_le_right (le_max_left _ _)
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain⟨_,d1,_⟩:=h
   linarith only[mv.floor71,p14,p11,mv.un,mv.ha,n1,r21,p9,n0,w0,gate.short41b,lm,bound,target,p15,n3,mv.sn,jn,p8,p10,d1,r24]
  ·linarith only[r21,r24,n0,p8,p9,p14,p15,jn,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.ldet,mv.roof.lbs,mv.roof.lk,fit.area,fit.range]
end ProximityPrize.SubmissionBinaryLower.T60
end
