import ProximityPrize.SubmissionBinaryLower.EdgeRates78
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
theorem SU8 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 32 (((400+2*LV x)/5)))
 (ZF:56*0+55*0<=(x 10/2)+54*QY x-51*LV x-33*Nc x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*LV x)/5)+17*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+O7)
 (Wi:55*0+55*0<=55*QY x-55*LV x-33*Nc x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+1*O7)
 (r61:519*0+519*0<=519*QY x-518*LV x-308*Nc x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+LV x/4)+36*((6*(x 18-x 19)+LV x)/8)+9*O7)
 (lS:256<=LV x)
 (r63:LV x<=8192)
 (r64:166*0+146*0<=20*(x 10/2)+126*QY x-137*LV x-87*Nc x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*LV x)/5)+44*((x 18-x 19)/2+LV x/4)+24*((6*(x 18-x 19)+LV x)/8))
 (r65:7490*0+6612*0<=878*(x 10/2)+5734*QY x-6612*LV x-3949*Nc x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(LV x))/5)+1975*((x 18-x 19)/2+LV x/4)+439*((6*(x 18-x 19)+LV x)/8))
 (r66:169913*0+150001*0<=19912*(x 10/2)+130089*QY x-150000*LV x-89602*Nc x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(LV x))/5)+44801*((x 18-x 19)/2+LV x/4)+9956*((6*(x 18-x 19)+LV x)/8))
 (yU:86*0+76*0<=10*(x 10/2)+66*QY x-75*LV x-44*Nc x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (iW:6495*0+5743*0<=752*(x 10/2)+4991*QY x-5743*LV x-3384*Nc x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+LV x/4)+376*((6*(x 18-x 19)+LV x)/8))
 (kQ:25*0+25*0<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*LV x)/5)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Ayu x z:=by
 simp only[Nc,QY,LV] at ZF Wi r61 lS r63 r64 r65 r66 yU iW kQ
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,Oa,s,gate.AAk,r65]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AM3,r63,r66]
 .linarith only[iW,n0,n1,n3,p8,p9,Nh,Ns,OY,NI,odd,gate.APS]
 .linarith only[base.hz,n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AOL,r63,r66]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AOL,r63,r66]
 .linarith only[lS,r64,r65,n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AY1]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AEZ,r63,r65]
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AP7,r63,r66]
 .rcases base.row.first with h9|h9
  .unfold terminalSmall.CBI at h9;linarith only[r63,r66,yU,iW,n0,p8,p9,Nh,Tb,PE,OY,NI,Oa,gate.AY1,h9]
  .unfold terminalSmall.CBJ at h9;linarith only[r63,r66,yU,iW,n0,p8,p9,Nh,PE,OY,NI,Oa,gate.AY1,h9]
 .linarith only[r63,r65,r66,n0,n1,p9,Nh,OY,NI,Oa,gate.AAk]
 .linarith only[yU,iW,n0,p8,p9,Nh,Ns,OY,NI,Oa,mx1,base.hz,gate.ATI,gate.AOL,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r63,r65,r66,n0,n1,p9,Nh,OY,NI,Oa,d1,gate.AMw,gate.AfW]
theorem SU9 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 32 (LV x))
 (BnW:5663*0+5006*0<=657*(x 10/2)+4349*QY x+(-4999)*LV x+(-2919)*Nc x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(LV x)+1461*((x 18-x 19)/2+LV x/4)+329*((6*(x 18-x 19)+LV x)/8)+0*O7)
 (oL:519*0+519*0<=519*QY x-518*LV x-308*Nc x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+LV x/4)+36*((6*(x 18-x 19)+LV x)/8)+9*O7)
 (r71:8448<=LV x)
 (r72:58*0+51*0<=7*(x 10/2)+44*QY x-51*LV x-30*Nc x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8))
 (r73:169913*0+150001*0<=19912*(x 10/2)+130089*QY x-150000*LV x-89602*Nc x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((LV x))+44801*((x 18-x 19)/2+LV x/4)+9956*((6*(x 18-x 19)+LV x)/8))
 (qJ:705*0+623*0<=82*(x 10/2)+541*QY x-623*LV x-367*Nc x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+LV x/4)+41*((6*(x 18-x 19)+LV x)/8))
 (Zt:86*0+76*0<=10*(x 10/2)+66*QY x-75*LV x-44*Nc x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (lG:6495*0+5743*0<=752*(x 10/2)+4991*QY x-5743*LV x-3384*Nc x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+LV x/4)+376*((6*(x 18-x 19)+LV x)/8))
 (r77:125*0+125*0<=125*QY x-125*LV x-74*Nc x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+LV x/4)+8*((6*(x 18-x 19)+LV x)/8)+3*O7):Ayu x z:=by
 simp only[Nc,QY,LV] at oL r71 r72 r73 qJ Zt lG r77 BnW
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,base.Ac6,r71,lG]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AM3,r73,Zt]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.APS,r73,Zt]
 .linarith only[BnW,r71,n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AP7]
 .linarith only[base.hz,n0,p8,p9,Nh,Ns,OY,NI,gate.A5c,r71,r72,Zt]
 .linarith only[BnW,r71,qJ,lG,n0,p8,p9,Nh,Ns,OY,NI,gate.AY1]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AEZ,r71,lG]
 .linarith only[r71,n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,gate.AM3,BnW]
 .rcases base.row.first with h9|h9
  .unfold terminalSmall.CBI at h9;linarith only[BnW,r71,qJ,Zt,n0,p8,p9,Nh,Tb,PE,OY,NI,Oa,gate.AY1,h9]
  .unfold terminalSmall.CBJ at h9;linarith only[BnW,r71,qJ,Zt,n0,p8,p9,Nh,PE,OY,NI,Oa,gate.AY1,h9]
 .first | (first | linarith only[base.hz,n0,n1,n3,p9,Nh,OY,NI,Oa,gate.A5c,r71,r72] | linarith only[n0,n1,n3,p9,Nh,OY,NI,Oa,r71,r72,gate.AAk]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [base.hz,n0,n1,n3,p9,Nh,OY,NI,Oa,gate.A5c,r71,r72,base.Ac6,base.Rl,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
 .linarith only[Zt,lG,n0,p8,p9,Nh,Ns,OY,NI,Oa,mx1,base.hz,gate.ATI,gate.AOL,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r71,r73,lG,n0,n1,p9,Nh,OY,NI,Oa,d1,gate.AAk,gate.AOL]
theorem SUw {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 64 ((LV x/3)))
 (wB:51*0+50*0<=(x 10/2)+49*QY x-43*LV x-30*Nc x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(LV x/3)+15*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)+O7)
 (r79:6140*0+5424*0<=716*(x 10/2)+4708*QY x-4708*LV x-3222*Nc x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(LV x/3)+1611*((x 18-x 19)/2+LV x/4)+358*((6*(x 18-x 19)+LV x)/8))
 (lF:8*0+7*0<=1*(x 10/2)+6*QY x-7*LV x-4*Nc x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (r81:1970*0+1970*0<=1970*QY x-1970*LV x-1179*Nc x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+LV x/4)+134*((6*(x 18-x 19)+LV x)/8)+34*O7)
 (zO:512<=LV x)
 (r83:LV x<=3584)
 (r84:154*0+136*0<=18*(x 10/2)+118*QY x-136*LV x-81*Nc x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((LV x)/3)+68*((x 18-x 19)/2+LV x/4)+9*((6*(x 18-x 19)+LV x)/8))
 (r85:85*0+75*0<=10*(x 10/2)+65*QY x-75*LV x-44*Nc x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((LV x)/3)+22*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (r86:44078*0+38916*0<=5162*(x 10/2)+33754*QY x-38916*LV x-23229*Nc x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((LV x)/3)+11615*((x 18-x 19)/2+LV x/4)+2581*((6*(x 18-x 19)+LV x)/8))
 (r87:25*0+25*0<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(LV x/3)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Ayu x z:=by
 simp only[Nc,QY,LV] at wB r79 lF r81 zO r83 r84 r85 r86 r87
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,base.Ac6,r79,zO,r85]
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AM3,r79,r83,r85]
 .linarith only[r84,n0,n3,p8,p9,Nh,Ns,OY,NI,odd,gate.APS,gate.AOL]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AP7,lF,r83]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,op1,r79,r83,r85]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,Oa,s,gate.ATI,r79,lF]
 .linarith only[r79,zO,r84,r86,n0,p8,p9,Nh,Ns,OY,NI,gate.AY1]
 .have Ab3:=Aur.2 Hgm 0 0 0 (by decide) (by decide) Oom;norm_num [Hgm,Nc,QY,LV] at Ab3;linarith only[r83,r85,n0,p8,p9,Nh,Ns,OY,NI,Ab3,gate.AM3]
 .rcases base.row.first with h9|h9
  .unfold terminalSmall.CBI at h9;linarith only[r79,lF,r83,r85,n0,p8,p9,Nh,Tb,PE,OY,NI,Oa,gate.AY1,h9]
  .unfold terminalSmall.CBJ at h9;linarith only[r79,lF,r83,r85,n0,p8,p9,Nh,PE,OY,NI,Oa,gate.AY1,h9]
 .linarith only[n0,n1,n3,p9,Nh,OY,NI,Oa,odd,gate.AAk,r84]
 .linarith only[r83,r85,n0,p8,p9,Nh,Ns,OY,NI,Oa,mx1,gate.Azd,gate.AP7,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r84,r86,n0,p9,Nh,OY,NI,Oa,odd,d1,gate.AP7,gate.AMo,gate.AEZ]
theorem SUx {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 64 (LV x))
 (DeI:11326*0+10006*0<=1320*(x 10/2)+8686*QY x+(-9999)*LV x+(-5906)*Nc x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(LV x)+2954*((x 18-x 19)/2+LV x/4)+661*((6*(x 18-x 19)+LV x)/8)+0*O7)
 (r88:70564*0+62376*0<=8188*(x 10/2)+54188*QY x-62376*LV x-36846*Nc x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+LV x/4)+4094*((6*(x 18-x 19)+LV x)/8))
 (r89:1970*0+1970*0<=1970*QY x-1970*LV x-1179*Nc x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+LV x/4)+134*((6*(x 18-x 19)+LV x)/8)+34*O7)
 (r90:4096<=LV x)
 (r91:86*0+76*0<=10*(x 10/2)+66*QY x-76*LV x-45*Nc x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (r92:880943*0+778320*0<=102623*(x 10/2)+675697*QY x-778316*LV x-461795*Nc x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+LV x/4)+51311*((6*(x 18-x 19)+LV x)/8))
 (r93:62*0+62*0<=62*QY x-62*LV x-37*Nc x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+2*O7):Ayu x z:=by
 simp only[Nc,QY,LV] at r88 r89 r90 r91 r92 r93 DeI
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[DeI,r88,r90,p8,p9,Nh,Ns,OY,NI,base.Rl]
 .linarith only[r88,r90,r91,n0,p8,p9,Nh,Ns,OY,NI,base.Ac6]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AMo,r90,r91]
 .first | (first | linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,r90,r91] | linarith only[r88,n0,p8,p9,Nh,Ns,OY,NI,r90,r91,gate.AM3]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,r90,r91,base.hz,base.Ac6,base.Rl,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.A5c,gate.AMo,r88,r90,r91]
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.A5c,r90,r91,r92]
 .linarith only[DeI,r90,r91,r92,n0,p8,p9,Nh,Ns,OY,NI,gate.AY1]
 .linarith only[r88,r90,n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,DeI]
 .rcases base.row.first with tr78|tr78
  .unfold terminalSmall.CBI at tr78;linarith only[DeI,r88,r90,r91,n0,p8,p9,Nh,Tb,PE,OY,NI,Oa,tr78,gate.AY1]
  .unfold terminalSmall.CBJ at tr78;linarith only[DeI,r88,r90,r91,n0,p8,p9,Nh,PE,OY,NI,Oa,tr78,gate.AY1]
 .linarith only[n0,n3,p9,Nh,OY,NI,Oa,gate.AAk,r90,r91,r92]
 .linarith only[r88,r92,n0,n1,p8,p9,Nh,Ns,OY,NI,Oa,mx1,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))),gate.AfW]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r88,r90,r91,r92,n0,p9,Nh,OY,NI,Oa,d1,gate.AAk,gate.AMw]
theorem SVT {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 32 (((400+2*LV x)/5)))
 (AiD:8231*db+8230*(2*dt+du)<=1*(x 10/2)+8229*QY x+(-8226)*LV x+(-4957)*Nc x+8959*(x 4+x 5)+(-9999)*x 6-105760+10001*((400+2*LV x)/5)+2480*((x 18-x 19)/2+LV x/4)+577*((6*(x 18-x 19)+LV x)/8)+144*O7)
 (F1b:HRd x db (2*dt+du) O7 dt)
 (ZF:56*db+55*(2*dt+du)<=(x 10/2)+54*QY x-51*LV x-33*Nc x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*LV x)/5)+17*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+O7)
 (Wi:55*db+55*(2*dt+du)<=55*QY x-55*LV x-33*Nc x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+1*O7)
 (r61:519*db+519*(2*dt+du)<=519*QY x-518*LV x-308*Nc x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+LV x/4)+36*((6*(x 18-x 19)+LV x)/8)+9*O7)
 (lS:256<=LV x)
 (r63:LV x<=8192)
 (r64:166*db+146*(2*dt+du)<=20*(x 10/2)+126*QY x-137*LV x-87*Nc x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*LV x)/5)+44*((x 18-x 19)/2+LV x/4)+24*((6*(x 18-x 19)+LV x)/8))
 (r65:7490*db+6612*(2*dt+du)<=878*(x 10/2)+5734*QY x-6612*LV x-3949*Nc x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(LV x))/5)+1975*((x 18-x 19)/2+LV x/4)+439*((6*(x 18-x 19)+LV x)/8))
 (r66:169913*db+150001*(2*dt+du)<=19912*(x 10/2)+130089*QY x-150000*LV x-89602*Nc x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(LV x))/5)+44801*((x 18-x 19)/2+LV x/4)+9956*((6*(x 18-x 19)+LV x)/8))
 (yU:86*db+76*(2*dt+du)<=10*(x 10/2)+66*QY x-75*LV x-44*Nc x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (iW:6495*db+5743*(2*dt+du)<=752*(x 10/2)+4991*QY x-5743*LV x-3384*Nc x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+LV x/4)+376*((6*(x 18-x 19)+LV x)/8))
 (kQ:25*db+25*(2*dt+du)<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*LV x)/5)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[Nc,QY,LV] at ZF Wi r61 lS r63 r64 r65 r66 yU iW kQ AiD
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,Oa,s,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,r65]
 .linarith only[n1,n3,p8,Nh,Ns,OY,NI,s,gate.AAk,SP.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.low,r65]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[base.hz,n0,p8,Nh,Ns,OY,NI,gate.AAk,SP.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.low,r63,r66]
  .linarith only[nn,n0,n1,p8,Nh,Ns,OY,NI,odd,SP.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.low,cover,ZF,d0]
  .linarith only[nn,n0,n1,n3,p8,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.low,cover,ZF,r66,kQ,d0]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold HRd HSD HSE HSF HSG HSJ at F1b
   simp only[Nc,QY,LV] at F1b
   rcases F1b with ⟨h,fm9⟩|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,hi,h⟩|⟨lo,rate75⟩
   .have Ab3:=Aur.2 Eui 1 0 4 (by decide) (by decide) IfP;norm_num [Eui,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,mv.ht,cover,n0,n1,n3,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,h,fm9,mv.AAS.lbs,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
    .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,lS,n0,n1,n3,p9,OY,NI,Oa,jn,lm,gm,target,d1,fm9,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .have Ab3:=Aur.2 Eui 1 0 4 (by decide) (by decide) IfP;norm_num [Eui,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,mv.ht,cover,n0,n1,n3,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,lo,h,mv.AAS.lbs,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
    .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,n0,n1,n3,p9,OY,NI,Oa,jn,lm,gm,target,d1,lo,h,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .rcases Aur.1 with tr78|tr78
    .have Ab3:=Aur.2 Eui 1 0 4 (by decide) (by decide) IfP;norm_num [Eui,Nc,QY,LV] at Ab3;linarith only[mv.un,mv.ht,cover,n0,n1,n3,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,hi,h,mv.AAS.lbs,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
    .have Ab3:=Aur.2 DQg 2 15 8 (by decide) (by decide) FmA;norm_num [DQg,Nc,QY,LV] at Ab3;linarith only[mv.un,mv.sn,mv.ha,cover,r66,n0,p9,OY,NI,Oa,jn,lm,nn,target,d1,d5,lo,h,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AfW]
   .have Ab3:=Aur.2 DQg 2 15 8 (by decide) (by decide) FmA;norm_num [DQg,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,cover,r66,n0,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,nn,target,d1,d5,lo,h,mv.AAS.lbs,mv.AAS.lk,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AfW]
    .linarith only[mv.un,mv.sn,mv.ha,cover,r66,n0,p9,OY,NI,Oa,jn,lm,nn,target,d1,d5,lo,h,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AfW]
   .have Ab3:=Aur.2 DQg 2 15 8 (by decide) (by decide) FmA;norm_num [DQg,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,mv.ht,cover,r65,r66,n0,n1,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d3,lo,mv.AAS.lbs,mv.AAS.lk,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
    .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,r65,r66,n0,n1,p9,OY,NI,Oa,jn,lm,gm,target,d3,lo,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
  .linarith only[ZF,Wi,r61,lS,r63,r64,r65,r66,yU,iW,kQ,n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,ln,lm,gn,gm,jn,jt,jm,nn,target,SP.low,SP.high,SP.den,SP.Ay6,SP.O1,SP.size,SP.width,SP.volume,SP.Bjy,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.AAS.low,mv.AAS.lk,mv.AAS.lq,mv.AAS.DUJ,gate.AAk,gate.AM3,gate.APS,gate.AMw,gate.ATI,gate.AY1,cover,mv.ht,base.hz,iW,n3,OY,NI,odd,ln,lm,gn,nn,target,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.AAS.low,mv.AAS.lk]
theorem SVU {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 32 (LV x))
 (AiD:82344*db+82344*(2*dt+du)<=0*(x 10/2)+82344*QY x+(-82344)*LV x+(-48957)*Nc x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(LV x)+24479*((x 18-x 19)/2+LV x/4)+5692*((6*(x 18-x 19)+LV x)/8)+1423*O7)
 (F1c:HRe x db (2*dt+du) O7 dt)
 (oL:519*db+519*(2*dt+du)<=519*QY x-518*LV x-308*Nc x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+LV x/4)+36*((6*(x 18-x 19)+LV x)/8)+9*O7)
 (r71:8448<=LV x)
 (r72:58*db+51*(2*dt+du)<=7*(x 10/2)+44*QY x-51*LV x-30*Nc x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8))
 (r73:169913*db+150001*(2*dt+du)<=19912*(x 10/2)+130089*QY x-150000*LV x-89602*Nc x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((LV x))+44801*((x 18-x 19)/2+LV x/4)+9956*((6*(x 18-x 19)+LV x)/8))
 (qJ:705*db+623*(2*dt+du)<=82*(x 10/2)+541*QY x-623*LV x-367*Nc x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+LV x/4)+41*((6*(x 18-x 19)+LV x)/8))
 (Zt:86*db+76*(2*dt+du)<=10*(x 10/2)+66*QY x-75*LV x-44*Nc x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (lG:6495*db+5743*(2*dt+du)<=752*(x 10/2)+4991*QY x-5743*LV x-3384*Nc x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+LV x/4)+376*((6*(x 18-x 19)+LV x)/8))
 (r77:125*db+125*(2*dt+du)<=125*QY x-125*LV x-74*Nc x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+LV x/4)+8*((6*(x 18-x 19)+LV x)/8)+3*O7):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[Nc,QY,LV] at oL r71 r72 r73 qJ Zt lG r77 AiD
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,r71,lG]
 .linarith only[n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,r71,lG]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[nn,n0,n1,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,cover,r71,Zt,r77,d0]
  .first | (first | linarith only[nn,n0,n1,n3,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,cover,r71,Zt,r77,d0] | linarith only[lG,nn,n0,n1,OY,NI,mv.dn,mv.tn,mv.un,cover,r71,r77,SP.range,mv.sn,mv.ha,mv.hb,mv.AAS.low,mv.AAS.lk]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,n3,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,cover,r71,Zt,r77,d0,base.hz,base.Ac6,base.Rl,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.Cxj,mv.AAS.BgV,mv.AAS.low,mv.AAS.lk,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.lq,mv.tail.1,mv.tail.2])
  .linarith only[nn,n0,n1,p9,Nh,OY,NI,base.Ac6,SP.high,mv.dn,mv.tn,mv.un,cover,oL,r71,d0]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold HRe HRx HSK HSL at F1c
   simp only[Nc,QY,LV] at F1c
   rcases F1c with ⟨bound9,rate75⟩|⟨bound9,rate75⟩|⟨bound9,rate75⟩
   .have Ab3:=Aur.2 DQg 2 15 8 (by decide) (by decide) FmA;norm_num [DQg,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,mv.ht,cover,Zt,lG,n0,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d3,d5,bound9,mv.AAS.lbs,mv.AAS.lk,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.A5f]
    .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,Zt,lG,n0,p9,OY,NI,Oa,jn,lm,gm,target,d3,d5,bound9,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.A5f]
   .have Ab3:=Aur.2 DQg 2 15 8 (by decide) (by decide) FmA;norm_num [DQg,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,mv.ht,cover,Zt,lG,n0,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d3,d5,bound9,mv.AAS.lbs,mv.AAS.lk,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.A5f]
    .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,Zt,lG,n0,p9,OY,NI,Oa,jn,lm,gm,target,d3,d5,bound9,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.A5f]
   .have Ab3:=Aur.2 DQg 2 15 8 (by decide) (by decide) FmA;norm_num [DQg,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,mv.ht,cover,Zt,lG,n0,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d3,d5,bound9,mv.AAS.lbs,mv.AAS.lk,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.A5f]
    .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,Zt,lG,n0,p9,OY,NI,Oa,jn,lm,gm,target,d3,d5,bound9,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.A5f]
  .linarith only[SP.range,mv.tn,mv.un,mv.sn,mv.ha,cover,r71,lG,r77,n0,n3,p9,OY,NI,jt,lm,gn,nn,target,mv.AAS.lbs,mv.AAS.lk]
theorem SUa {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 64 ((LV x/3)))
 (EYs:GR6 x db (2*dt+du) O7)
 (AiD:8217*db+8216*(2*dt+du)<=1*(x 10/2)+8215*QY x+(-8212)*LV x+(-4949)*Nc x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(LV x/3)+2476*((x 18-x 19)/2+LV x/4)+563*((6*(x 18-x 19)+LV x)/8)+141*O7)
 (wB:51*db+50*(2*dt+du)<=(x 10/2)+49*QY x-43*LV x-30*Nc x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(LV x/3)+15*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)+O7)
 (r79:6140*db+5424*(2*dt+du)<=716*(x 10/2)+4708*QY x-4708*LV x-3222*Nc x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(LV x/3)+1611*((x 18-x 19)/2+LV x/4)+358*((6*(x 18-x 19)+LV x)/8))
 (lF:8*db+7*(2*dt+du)<=1*(x 10/2)+6*QY x-7*LV x-4*Nc x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (r81:1970*db+1970*(2*dt+du)<=1970*QY x-1970*LV x-1179*Nc x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+LV x/4)+134*((6*(x 18-x 19)+LV x)/8)+34*O7)
 (zO:512<=LV x)
 (r83:LV x<=3584)
 (r84:154*db+136*(2*dt+du)<=18*(x 10/2)+118*QY x-136*LV x-81*Nc x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((LV x)/3)+68*((x 18-x 19)/2+LV x/4)+9*((6*(x 18-x 19)+LV x)/8))
 (r85:85*db+75*(2*dt+du)<=10*(x 10/2)+65*QY x-75*LV x-44*Nc x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((LV x)/3)+22*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (r86:44078*db+38916*(2*dt+du)<=5162*(x 10/2)+33754*QY x-38916*LV x-23229*Nc x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((LV x)/3)+11615*((x 18-x 19)/2+LV x/4)+2581*((6*(x 18-x 19)+LV x)/8))
 (r87:25*db+25*(2*dt+du)<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(LV x/3)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold GR6 at EYs
 simp only[Nc,QY,LV] at wB r79 lF r81 zO r83 r84 r85 r86 r87 AiD EYs
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[base.hz,n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,SP.high,SP.den,mv.tn,mv.un,mv.sn,mv.ha,zO,r86]
 .linarith only[n1,n3,p8,p9,Nh,Ns,OY,NI,base.Ac6,mv.dn,mv.tn,mv.un,zO,r86]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[nn,n0,p8,p9,Nh,Ns,OY,NI,odd,gate.AAk,mv.dn,mv.tn,mv.un,cover,r81,r85,d0]
  .linarith only[nn,n0,n1,n3,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,cover,wB,zO,r85,d0]
  .linarith only[nn,n0,n1,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,cover,wB,zO,r85,r86,d0]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have Ab3:=Aur.2 EsB 1 0 4 (by decide) (by decide) Idc;norm_num [EsB,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
   .linarith only[mv.un,mv.ht,cover,EYs,r83,n0,n1,n3,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,mv.AAS.lbs,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,EYs,r83,n0,n1,n3,p9,OY,NI,Oa,jn,lm,gm,target,d1,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
  .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,r79,r81,r83,r85,jn]
theorem SUb {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 64 (LV x))
 (F1d:HRa x db (2*dt+du) O7)
 (r88:70564*db+62376*(2*dt+du)<=8188*(x 10/2)+54188*QY x-62376*LV x-36846*Nc x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+LV x/4)+4094*((6*(x 18-x 19)+LV x)/8))
 (r89:1970*db+1970*(2*dt+du)<=1970*QY x-1970*LV x-1179*Nc x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+LV x/4)+134*((6*(x 18-x 19)+LV x)/8)+34*O7)
 (r90:4096<=LV x)
 (r91:86*db+76*(2*dt+du)<=10*(x 10/2)+66*QY x-76*LV x-45*Nc x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (r92:880943*db+778320*(2*dt+du)<=102623*(x 10/2)+675697*QY x-778316*LV x-461795*Nc x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+LV x/4)+51311*((6*(x 18-x 19)+LV x)/8))
 (r93:62*db+62*(2*dt+du)<=62*QY x-62*LV x-37*Nc x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+2*O7):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[Nc,QY,LV] at r88 r89 r90 r91 r92 r93
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[base.hz,n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,SP.high,SP.den,mv.tn,mv.un,mv.sn,mv.ha,r90,r92]
 .linarith only[n1,n3,p8,p9,Nh,Ns,OY,NI,base.Ac6,mv.dn,mv.tn,mv.un,r90,r92]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[r90,r91,n0,n1,OY,NI,nn,d0,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.Cxj,mv.AAS.low,mv.AAS.lk]
  .linarith only[nn,n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,cover,r88,r89,r90,d0]
  .linarith only[nn,n0,n1,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,mv.bn,cover,r88,r89,r90,d0]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold HRa HSH at F1d
   simp only[Nc,QY,LV] at F1d
   rcases F1d with ⟨AqA,rate75⟩|h
   .have Ab3:=Aur.2 EsB 1 0 4 (by decide) (by decide) Idc;norm_num [EsB,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,mv.ht,cover,r88,n0,n1,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,AqA,rate75,mv.AAS.lbs,mv.AAS.lk,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
    .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,r88,n0,n1,p9,OY,NI,Oa,jn,lm,gm,target,d1,AqA,rate75,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .have Ab3:=Aur.2 EsB 1 0 4 (by decide) (by decide) Idc;norm_num [EsB,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,mv.ht,cover,r88,r90,n0,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,d5,h,mv.AAS.lbs,mv.AAS.lk,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
    .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,r88,r90,n0,p9,OY,NI,Oa,jn,lm,gm,target,d1,d5,h,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
  .linarith only[r90,r91,n3,OY,NI,ln,lm,gn,nn,target,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.AAS.low,mv.AAS.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem SU4 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 16 ((11*LV x/20)))
 (PN:6*0+5*0<=(x 10/2)+4*QY x-3*Nc x+(x 4+x 5)-9*x 6-32*(1)+2*(11*LV x/20)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (VR:39*0+39*0<=39*QY x-38*LV x-24*Nc x-44*x 6-256*(1)+75*(11*LV x/20)+12*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+4*O7)
 (UW:2560<=LV x)
 (Qo:LV x<=9344)
 (PT:17*0+15*0<=2*(x 10/2)+13*QY x-15*LV x-9*Nc x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*LV x/20)+5*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8))
 (My:41*0+36*0<=5*(x 10/2)+31*QY x-36*LV x-21*Nc x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(LV x)/20)+11*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8))
 (TS:6697*0+5899*0<=798*(x 10/2)+5101*QY x-5899*LV x-3591*Nc x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(LV x)/20)+1796*((x 18-x 19)/2+LV x/4)+399*((6*(x 18-x 19)+LV x)/8))
 (NA:8559*0+7520*0<=1039*(x 10/2)+6481*QY x-7519*LV x-4577*Nc x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(LV x)/20)+2288*((x 18-x 19)/2+LV x/4)+520*((6*(x 18-x 19)+LV x)/8)):Ayu x z:=by
 simp only[Nc,QY,LV] at PN VR UW Qo PT My TS NA
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AM3,Qo,NA]
 .linarith only[n0,n1,p8,p9,Nh,Ns,NI,gate.AM3,PN,Qo,NA]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,NI,gate.AOL,PN,Qo,NA]
 .linarith only[base.hz,n0,n1,p8,p9,Nh,Ns,NI,odd,gate.AOL,PN,Qo]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,NI,odd,gate.AOL,PN,Qo]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AOL,Qo,NA]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AOL,Qo,NA]
 .linarith only[base.hz,n0,n1,p8,p9,Nh,Ns,NI,odd,gate.AOL,PN,Qo]
 .linarith only[base.hz,n0,n1,n3,p9,Nh,OY,NI,Oa,gate.AOL,Qo,NA]
 .linarith only[Qo,TS,NA,n0,n1,p9,Nh,OY,NI,Oa,gate.AfW]
 .linarith only[PN,Qo,n0,n1,p8,p9,Nh,Ns,NI,Oa,odd,mx1,gate.AP7,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[Qo,TS,NA,n0,n1,p9,Nh,OY,NI,Oa,d1,gate.AMw,gate.AfW]
theorem SU5 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 16 ((13*LV x/25)))
 (Vo:39*0+39*0<=39*QY x-36*LV x-24*Nc x-47*x 6-256*(1)+73*(13*LV x/25)+12*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+O7)
 (Vg:22*0+19*0<=3*(x 10/2)+16*QY x-19*LV x-11*Nc x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8))
 (WK:45*0+45*0<=45*QY x-45*LV x-27*Nc x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+1*O7)
 (yk:9472<=LV x)
 (VH:LV x<=11904)
 (Sj:17*0+15*0<=2*(x 10/2)+13*QY x-15*LV x-9*Nc x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*LV x/25)+5*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (XZ:41*0+36*0<=5*(x 10/2)+31*QY x-36*LV x-21*Nc x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(LV x)/25)+11*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8))
 (Tw:6697*0+5899*0<=798*(x 10/2)+5101*QY x-5899*LV x-3591*Nc x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(LV x)/25)+1796*((x 18-x 19)/2+LV x/4)+399*((6*(x 18-x 19)+LV x)/8))
 (Rk:8559*0+7520*0<=1039*(x 10/2)+6481*QY x-7519*LV x-4577*Nc x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(LV x)/25)+2288*((x 18-x 19)/2+LV x/4)+520*((6*(x 18-x 19)+LV x)/8)):Ayu x z:=by
 simp only[Nc,QY,LV] at Vo Vg WK yk VH Sj XZ Tw Rk
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,Vg,Rk]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,Vg,Rk]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.A5c,Vg,Rk]
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,Vg,yk,XZ]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AOL,Vg,Rk]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,op3,VH,Rk]
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AEZ,VH,Tw,Rk]
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AP7,Vg,VH,Rk]
 .rcases base.row.first with tr78|tr78
  .unfold terminalSmall.CBI at tr78;linarith only[Vg,Sj,XZ,Rk,n0,p8,p9,Nh,Tb,PE,OY,NI,Oa,tr78,gate.AY1]
  .unfold terminalSmall.CBJ at tr78;linarith only[Vg,Sj,XZ,Rk,n0,p8,p9,Nh,PE,OY,NI,Oa,tr78,gate.AY1]
 .linarith only[n0,n1,n3,p9,Nh,OY,NI,Oa,gate.AAk,VH,Rk]
 .linarith only[Vg,VH,n0,n1,p8,p9,Nh,Ns,OY,NI,Oa,mx1,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))),gate.AM3]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;first | (first | linarith only[n0,n1,n3,p9,Nh,OY,NI,Oa,gate.AAk,gate.AMo,VH,Rk,d0] | linarith only[d1,n0,n1,n3,p9,Nh,OY,NI,Oa,gate.AAk,VH,Rk,gate.AEZ]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,n3,p9,Nh,OY,NI,Oa,gate.AAk,gate.AMo,VH,Rk,d0,base.hz,base.Ac6,base.Rl,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
theorem SU6 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 16 (((13056+128*LV x)/255)))
 (RC:50*0+50*0<=50*QY x-50*LV x-30*Nc x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*LV x)/255)+15*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+O7)
 (Sl:22*0+19*0<=3*(x 10/2)+16*QY x-19*LV x-11*Nc x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8))
 (PZ:45*0+45*0<=45*QY x-45*LV x-27*Nc x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+1*O7)
 (Oe:12032<=LV x)
 (Rb:LV x<=14208)
 (TM:17*0+15*0<=2*(x 10/2)+13*QY x-15*LV x-9*Nc x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*LV x)/255)+5*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (St:41*0+36*0<=5*(x 10/2)+31*QY x-36*LV x-21*Nc x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(LV x))/255)+11*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8))
 (Sx:6697*0+5899*0<=798*(x 10/2)+5101*QY x-5899*LV x-3591*Nc x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(LV x))/255)+1796*((x 18-x 19)/2+LV x/4)+399*((6*(x 18-x 19)+LV x)/8))
 (r50:17598*0+15576*0<=2022*(x 10/2)+13554*QY x-15576*LV x-9097*Nc x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+LV x/4)+1011*((6*(x 18-x 19)+LV x)/8))
 (r51:8559*0+7520*0<=1039*(x 10/2)+6481*QY x-7519*LV x-4577*Nc x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(LV x))/255)+2288*((x 18-x 19)/2+LV x/4)+520*((6*(x 18-x 19)+LV x)/8))
 (ZM:25*0+25*0<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*LV x)/255)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Ayu x z:=by
 simp only[Nc,QY,LV] at RC Sl PZ Oe Rb TM St Sx r50 r51 ZM
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,St,Sx]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AM3,Sl,Sx]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.A5c,Rb,TM]
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,Sl,Oe,St]
 .linarith only[Sl,Oe,St,n0,p8,p9,Nh,Ns,OY,NI,gate.ATI,gate.AOL]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,odd,gate.APS,St]
 .linarith only[base.hz,n0,n3,p8,p9,Nh,Ns,OY,NI,gate.A5c,Rb,TM]
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,Sl,Oe,St]
 .rcases base.row.first with h9|h9
  .unfold terminalSmall.CBI at h9;linarith only[Sl,TM,St,r51,n0,p8,p9,Nh,Tb,PE,OY,NI,Oa,gate.AY1,h9]
  .unfold terminalSmall.CBJ at h9;linarith only[Sl,TM,St,r51,n0,p8,p9,Nh,PE,OY,NI,Oa,gate.AY1,h9]
 .rcases base.row.first with tr78|tr78
  .unfold terminalSmall.CBI at tr78;linarith only[base.Rl,Rb,St,r51,n3,p8,Nh,Tb,PE,OY,NI,Oa,tr78]
  .unfold terminalSmall.CBJ at tr78;linarith only[base.Rl,Rb,St,r51,n3,p8,Nh,PE,OY,NI,Oa,tr78]
 .linarith only[Sl,Rb,n0,n1,p8,p9,Nh,Ns,OY,NI,Oa,mx1,gate.AM3,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[St,r50,r51,n0,n1,p9,Nh,OY,NI,Oa,d1,gate.AMw,gate.AfW]
theorem SU7 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 16 (LV x))
 (r53:107*0+107*0<=107*QY x-107*LV x-63*Nc x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+LV x/4)+8*((6*(x 18-x 19)+LV x)/8)+2*O7)
 (Yh:22*0+19*0<=3*(x 10/2)+16*QY x-19*LV x-11*Nc x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8))
 (Vh:14336<=LV x)
 (Ux:41*0+36*0<=5*(x 10/2)+31*QY x-36*LV x-21*Nc x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((LV x))+11*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8))
 (r57:17598*0+15576*0<=2022*(x 10/2)+13554*QY x-15576*LV x-9097*Nc x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+LV x/4)+1011*((6*(x 18-x 19)+LV x)/8))
 (Zy:56*0+56*0<=56*QY x-56*LV x-33*Nc x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+2*O7):Ayu x z:=by
 simp only[Nc,QY,LV] at r53 Yh Vh Ux r57 Zy
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,Vh,Ux]
 .linarith only[Yh,Vh,Ux,n0,p8,p9,Nh,Ns,OY,NI,gate.AM3]
 .linarith only[Vh,Ux,r57,n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AY1]
 .linarith only[Yh,Vh,Ux,n0,p8,p9,Nh,Ns,OY,NI,gate.AM3]
 .first | (first | linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,op3,Yh,Vh,Ux] | linarith only[n0,p8,p9,Nh,Ns,OY,NI,Yh,Vh,Ux,gate.ATI,gate.AOL]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,p8,p9,Nh,Ns,OY,NI,op3,Yh,Vh,Ux,base.hz,base.Ac6,base.Rl,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AOL,Vh,Ux]
 .linarith only[Vh,Ux,r57,n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AY1]
 .first | (first | linarith only[base.hz,n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AEZ,Vh,Ux] | linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,Vh,Ux,gate.AP7]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [base.hz,n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AEZ,Vh,Ux,base.Ac6,base.Rl,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.ATI,gate.AOL])
 .rcases base.row.first with h9|h9
  .unfold terminalSmall.CBI at h9;linarith only[Yh,Ux,r57,n0,p8,p9,Nh,Tb,PE,OY,NI,Oa,gate.AMw,gate.AY1,h9]
  .unfold terminalSmall.CBJ at h9;linarith only[Yh,Ux,r57,n0,p8,p9,Nh,PE,OY,NI,Oa,gate.AMw,gate.AY1,h9]
 .rcases base.row.first with tr78|tr78
  .unfold terminalSmall.CBI at tr78;linarith only[base.Rl,Ux,r57,n3,p8,p9,Nh,Tb,PE,OY,NI,Oa,tr78]
  .unfold terminalSmall.CBJ at tr78;linarith only[base.Rl,Ux,r57,n3,p8,p9,Nh,PE,OY,NI,Oa,tr78]
 .linarith only[Yh,Ux,n0,n1,p8,p9,Nh,Ns,OY,NI,Oa,mx1,gate.AM3,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[Vh,Ux,r57,n0,n1,p9,Nh,OY,NI,Oa,d1,gate.AP7,gate.AZF]
theorem SVP {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 16 ((11*LV x/20)))
 (AiD:5004*db+5003*(2*dt+du)<=1*(x 10/2)+5002*QY x+(-4999)*LV x+(-3079)*Nc x+4517*(x 4+x 5)+(-6088)*x 6-32864+10001*(11*LV x/20)+1541*((x 18-x 19)/2+LV x/4)+377*((6*(x 18-x 19)+LV x)/8)+94*O7)
 (PN:6*db+5*(2*dt+du)<=(x 10/2)+4*QY x-3*Nc x+(x 4+x 5)-9*x 6-32*(1)+2*(11*LV x/20)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (VR:39*db+39*(2*dt+du)<=39*QY x-38*LV x-24*Nc x-44*x 6-256*(1)+75*(11*LV x/20)+12*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+4*O7)
 (UW:2560<=LV x)
 (Qo:LV x<=9344)
 (PT:17*db+15*(2*dt+du)<=2*(x 10/2)+13*QY x-15*LV x-9*Nc x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*LV x/20)+5*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8))
 (My:41*db+36*(2*dt+du)<=5*(x 10/2)+31*QY x-36*LV x-21*Nc x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(LV x)/20)+11*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8))
 (TS:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*QY x-5899*LV x-3591*Nc x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(LV x)/20)+1796*((x 18-x 19)/2+LV x/4)+399*((6*(x 18-x 19)+LV x)/8))
 (NA:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*QY x-7519*LV x-4577*Nc x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(LV x)/20)+2288*((x 18-x 19)/2+LV x/4)+520*((6*(x 18-x 19)+LV x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[Nc,QY,LV] at PN VR UW Qo PT My TS NA AiD
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,NI,odd,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,PN,Qo]
 .linarith only[n1,n3,p8,p9,Nh,Ns,NI,odd,gate.AAk,mv.dn,mv.tn,mv.un,PN,Qo]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[cover,AiD,PN,Qo,n0,n1,p8,p9,Nh,Ns,NI,nn,dn,tn,un,d0,mv.bn]
  .linarith only[mv.dn,mv.tn,mv.un,mv.bn,cover,AiD,PN,Qo,n0,n1,p8,p9,Nh,Ns,OY,NI,(show -2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)≤Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
  .linarith only[cover,AiD,PN,Qo,n0,n1,p8,p9,Nh,Ns,OY,NI,dn,tn,un,mv.bn,(show (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have Ab3:=Aur.2 Hgl 27 332 76 (by decide) (by decide) Ool;norm_num [Hgl,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
   .linarith only[mv.ht,bound,cover,Qo,TS,NA,n0,n3,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d3,mv.AAS.lbs,mv.AAS.lk,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .linarith only[mv.sn,mv.ht,mv.ha,bound,cover,Qo,TS,NA,n0,n3,p9,OY,NI,Oa,jn,lm,gm,target,d3,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
  .linarith only[n0,p9,NI,odd,SP.low,SP.Ay6,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.hb,mv.AAS.lk,cover,PN,VR,Qo,jn]
theorem SVQ {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 16 ((13*LV x/25)))
 (AiD:5004*db+5003*(2*dt+du)<=1*(x 10/2)+5002*QY x+(-4999)*LV x+(-3079)*Nc x+4509*(x 4+x 5)+(-6095)*x 6-32864+10001*(13*LV x/25)+1541*((x 18-x 19)/2+LV x/4)+377*((6*(x 18-x 19)+LV x)/8)+94*O7)
 (F1e:50444*db+50152*(2*dt+du)<=292*(x 10/2)+49860*QY x+(-50144)*LV x+(-30877)*Nc x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((4550+LV x)/3)+15440*((x 18-x 19)/2+LV x/4)+3751*((6*(x 18-x 19)+LV x)/8)+901*O7)
 (Vo:39*db+39*(2*dt+du)<=39*QY x-36*LV x-24*Nc x-47*x 6-256*(1)+73*(13*LV x/25)+12*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+O7)
 (Vg:22*db+19*(2*dt+du)<=3*(x 10/2)+16*QY x-19*LV x-11*Nc x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8))
 (WK:45*db+45*(2*dt+du)<=45*QY x-45*LV x-27*Nc x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+1*O7)
 (yk:9472<=LV x)
 (VH:LV x<=11904)
 (Sj:17*db+15*(2*dt+du)<=2*(x 10/2)+13*QY x-15*LV x-9*Nc x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*LV x/25)+5*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (XZ:41*db+36*(2*dt+du)<=5*(x 10/2)+31*QY x-36*LV x-21*Nc x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(LV x)/25)+11*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8))
 (Tw:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*QY x-5899*LV x-3591*Nc x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(LV x)/25)+1796*((x 18-x 19)/2+LV x/4)+399*((6*(x 18-x 19)+LV x)/8))
 (Rk:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*QY x-7519*LV x-4577*Nc x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(LV x)/25)+2288*((x 18-x 19)/2+LV x/4)+520*((6*(x 18-x 19)+LV x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[Nc,QY,LV] at Vo Vg WK yk VH Sj XZ Tw Rk AiD F1e
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,VH,Tw]
 .linarith only[n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,VH,Tw]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[mv.dn,mv.tn,mv.un,mv.bn,cover,Vo,Vg,VH,n0,p8,p9,Nh,Ns,OY,NI,nn,d0]
  .linarith only[cover,F1e,Vg,VH,n0,n1,p8,p9,Nh,Ns,OY,NI,dn,tn,un,mv.bn,(show (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
  .linarith only[nn,n0,n1,p8,p9,Nh,Ns,OY,NI,SP.high,mv.dn,mv.tn,mv.un,cover,Vo,VH,Tw,d0]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   linarith only[nn,cover,VH,n0,n1,p8,p9,Nh,OY,NI,jn,lm,gm,target,d1,d5,gate.AAk,gate.AM3,mv.un,mv.AAS.DUJ,mv.AAS.lbs,F1e]
  .linarith only[XZ,Rk,OY,NI,s,jn,ln,lm,SP.range,SP.Bjy,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.AAS.low,mv.AAS.lk]
theorem SVR {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 16 (((13056+128*LV x)/255)))
 (AiD:503137*db+501049*(2*dt+du)<=2088*(x 10/2)+498961*QY x+(-501043)*LV x+(-308566)*Nc x+455142*(x 4+x 5)+(-610751)*x 6-3291376+1000001*((4550+LV x)/3)+154284*((x 18-x 19)/2+LV x/4)+37515*((6*(x 18-x 19)+LV x)/8)+9118*O7)
 (RC:50*db+50*(2*dt+du)<=50*QY x-50*LV x-30*Nc x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*LV x)/255)+15*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+O7)
 (Sl:22*db+19*(2*dt+du)<=3*(x 10/2)+16*QY x-19*LV x-11*Nc x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8))
 (PZ:45*db+45*(2*dt+du)<=45*QY x-45*LV x-27*Nc x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+1*O7)
 (Oe:12032<=LV x)
 (Rb:LV x<=14208)
 (TM:17*db+15*(2*dt+du)<=2*(x 10/2)+13*QY x-15*LV x-9*Nc x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*LV x)/255)+5*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (St:41*db+36*(2*dt+du)<=5*(x 10/2)+31*QY x-36*LV x-21*Nc x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(LV x))/255)+11*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8))
 (Sx:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*QY x-5899*LV x-3591*Nc x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(LV x))/255)+1796*((x 18-x 19)/2+LV x/4)+399*((6*(x 18-x 19)+LV x)/8))
 (r50:17598*db+15576*(2*dt+du)<=2022*(x 10/2)+13554*QY x-15576*LV x-9097*Nc x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+LV x/4)+1011*((6*(x 18-x 19)+LV x)/8))
 (r51:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*QY x-7519*LV x-4577*Nc x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(LV x))/255)+2288*((x 18-x 19)/2+LV x/4)+520*((6*(x 18-x 19)+LV x)/8))
 (ZM:25*db+25*(2*dt+du)<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*LV x)/255)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[Nc,QY,LV] at RC Sl PZ Oe Rb TM St Sx r50 r51 ZM AiD
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p9,OY,NI,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.AAS.lk,Sl,Sx]
 .linarith only[n1,n3,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.AAS.low,mv.AAS.lk,Sl,Sx]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[cover,AiD,RC,Sl,n0,p8,p9,Nh,Ns,OY,NI,nn,dn,tn,un,d0,mv.bn]
  .first | (first | linarith only[nn,n0,n1,n3,OY,NI,s,SP.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.AAS.low,mv.AAS.lk,cover,RC,r51,d0] | linarith only[r50,nn,n0,n1,OY,NI,s,SP.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.AAS.low,mv.AAS.lk,cover,RC,r51]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,n3,OY,NI,s,SP.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.AAS.low,mv.AAS.lk,cover,RC,r51,d0,base.hz,base.Ac6,base.Rl,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,mv.si,mv.ht,mv.hm,mv.bn,mv.Cxj,mv.AAS.BgV,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.lq,mv.tail.1,mv.tail.2])
  .linarith only[nn,n0,n1,n3,OY,NI,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.AAS.low,mv.AAS.lk,cover,RC,Rb,r51,d0]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have Ab3:=Aur.2 FtU 1 5 3 (by decide) (by decide) LKf;norm_num [FtU,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
   .linarith only[mv.un,mv.ht,cover,AiD,r50,n0,n1,n3,p8,p9,Nh,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d3,mv.AAS.lbs,mv.AAS.lk,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,AiD,Sx,n0,n1,n3,p9,OY,NI,Oa,jn,lm,gm,target,d3,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
  .linarith only[n0,Nh,OY,NI,SP.low,SP.Ay6,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,RC,Oe,jn]
theorem SVS {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 16 (LV x))
 (FIi:GR7 x db (2*dt+du) O7)
 (AiD:8036*db+8018*(2*dt+du)<=18*(x 10/2)+8000*QY x+(-8010)*LV x+(-4853)*Nc x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+LV x)/3)+2428*((x 18-x 19)/2+LV x/4)+592*((6*(x 18-x 19)+LV x)/8)+146*O7)
 (F1f:HRf x db (2*dt+du) O7)
 (r53:107*db+107*(2*dt+du)<=107*QY x-107*LV x-63*Nc x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+LV x/4)+8*((6*(x 18-x 19)+LV x)/8)+2*O7)
 (Yh:22*db+19*(2*dt+du)<=3*(x 10/2)+16*QY x-19*LV x-11*Nc x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8))
 (Vh:14336<=LV x)
 (Ux:41*db+36*(2*dt+du)<=5*(x 10/2)+31*QY x-36*LV x-21*Nc x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((LV x))+11*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8))
 (r57:17598*db+15576*(2*dt+du)<=2022*(x 10/2)+13554*QY x-15576*LV x-9097*Nc x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+LV x/4)+1011*((6*(x 18-x 19)+LV x)/8))
 (Zy:56*db+56*(2*dt+du)<=56*QY x-56*LV x-33*Nc x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+2*O7):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold GR7 at FIi
 simp only[Nc,QY,LV] at r53 Yh Vh Ux r57 Zy AiD FIi
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,Vh,Ux]
 .linarith only[n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,Vh,Ux]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .first | (first | linarith only[nn,n0,p8,p9,Nh,Ns,OY,NI,gate.AM3,mv.dn,mv.tn,mv.un,Yh,Vh,Ux] | linarith only[nn,d0,n0,OY,NI,mv.dn,mv.tn,mv.un,Yh,Vh,Ux,mv.sn,mv.ha,mv.hb,mv.Cxj,mv.AAS.low,mv.AAS.lk]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,p8,p9,Nh,Ns,OY,NI,gate.AM3,mv.dn,mv.tn,mv.un,Yh,Vh,Ux,base.hz,base.Ac6,base.Rl,gate.AAk,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.bn,mv.Cxj,mv.AAS.BgV,mv.AAS.low,mv.AAS.lk,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.lq,mv.tail.1,mv.tail.2])
  .first | (first | linarith only[nn,n0,n1,n3,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,mv.bn,Vh,Ux,d0] | linarith only[r57,nn,n0,OY,NI,mv.dn,mv.tn,mv.un,mv.bn,Vh,Ux,SP.high,mv.sn,mv.ha,mv.hb,mv.AAS.low,mv.AAS.lk]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,n3,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,mv.bn,Vh,Ux,d0,base.hz,base.Ac6,base.Rl,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL,SP.low,SP.high,SP.den,SP.Ay6,SP.size,SP.O1,SP.width,SP.range,SP.Bjy,SP.volume,mv.sn,mv.si,mv.ht,mv.ha,mv.hb,mv.hm,mv.Cxj,mv.AAS.BgV,mv.AAS.low,mv.AAS.lk,mv.AAS.DUJ,mv.AAS.CZw,mv.AAS.lq,mv.tail.1,mv.tail.2])
  .linarith only[cover,AiD,Yh,Vh,n0,n1,p8,p9,Nh,Ns,OY,NI,dn,tn,un,mv.bn,(show (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   unfold HRf at F1f
   simp only[Nc,QY,LV] at F1f
   rcases F1f with h|h
   .rcases Aur.1 with tr78|tr78
    .have Ab3:=Aur.2 FtV 1 0 4 (by decide) (by decide) LKg;norm_num [FtV,Nc,QY,LV] at Ab3;linarith only[mv.un,mv.ht,cover,n0,p8,p9,Nh,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,d3,d5,h,mv.AAS.lbs,mv.AAS.lk,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw,gate.A5f]
    .have Ab3:=Aur.2 FtU 1 5 3 (by decide) (by decide) LKf;norm_num [FtU,Nc,QY,LV] at Ab3;linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,r57,n0,n1,n3,p9,OY,NI,Oa,jn,lm,gm,target,d1,h,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .have Ab3:=Aur.2 FtV 1 0 4 (by decide) (by decide) LKg;norm_num [FtV,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
    .linarith only[mv.un,mv.ht,cover,Vh,n0,p8,p9,Nh,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,d3,d5,mv.AAS.lbs,mv.AAS.lk,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw,gate.A5f]
    .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,Vh,n0,p9,OY,NI,Oa,jn,lm,gm,target,d1,d3,d5,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw,gate.A5f]
  .linarith only[nn,base.hz,n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,SP.high,SP.den,mv.un,mv.sn,mv.ha,cover,r53,Vh,Ux,jt,lm,gn,target]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem SUy {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 128 (((LV x-1016)/8)))
 (r94:45*0+45*0<=45*QY x-36*LV x-27*Nc x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((LV x-1016)/8)+14*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)+O7)
 (r95:45*0+45*0<=45*QY x-45*LV x-27*Nc x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)+1*O7)
 (r96:1024<=LV x)
 (r97:LV x<=3072)
 (r98:137*0+121*0<=16*(x 10/2)+105*QY x-121*LV x-72*Nc x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(LV x/8)+36*((x 18-x 19)/2+LV x/4)+8*((6*(x 18-x 19)+LV x)/8))
 (r99:93579*0+82645*0<=10934*(x 10/2)+71711*QY x-82645*LV x-49074*Nc x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((LV x)/8-127)+24537*((x 18-x 19)/2+LV x/4)+5467*((6*(x 18-x 19)+LV x)/8))
 (AEd:88192*0+77882*0<=10310*(x 10/2)+67572*QY x-77881*LV x-46395*Nc x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((LV x)/8-127)+23198*((x 18-x 19)/2+LV x/4)+5155*((6*(x 18-x 19)+LV x)/8))
 (AUs:7925*0+7001*0<=924*(x 10/2)+6077*QY x-7000*LV x-4155*Nc x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+LV x/4)+462*((6*(x 18-x 19)+LV x)/8))
 (Adu:25*0+25*0<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(LV x/8-127)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Ayu x z:=by
 simp only[Nc,QY,LV] at r94 r95 r96 r97 r98 r99 AEd AUs Adu
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,r96,AUs]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,r96,AUs]
 .linarith only[r96,r99,AEd,n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AY1]
 .linarith only[AUs,n0,p8,p9,Nh,Ns,OY,NI,Oa,odd,s,gate.Azd]
 .linarith only[r96,AUs,n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AMw,gate.AY1]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.A5c,r96,r98]
 .linarith only[AUs,n0,n1,n3,p8,p9,Nh,Ns,OY,NI,odd,gate.ATI]
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AM3,r96,r99,AUs]
 .rcases base.row.first with tr78|tr78
  .unfold terminalSmall.CBI at tr78;linarith only[r96,r98,AUs,n0,n1,p8,p9,Nh,Tb,PE,OY,NI,Oa,tr78,gate.ATI]
  .unfold terminalSmall.CBJ at tr78;linarith only[r96,r98,AUs,n0,n1,p8,p9,Nh,PE,OY,NI,Oa,tr78,gate.ATI]
 .linarith only[r96,r99,AEd,n0,n3,p9,Nh,OY,NI,Oa,gate.AfW]
 .linarith only[AUs,n0,n1,p8,p9,Nh,Ns,OY,NI,Oa,mx1,base.hz,gate.ATI,gate.AOL,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r96,r99,AEd,AUs,n0,p9,Nh,OY,NI,Oa,d1,gate.AMw,gate.AfW]
theorem SUz {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 128 (LV x))
 (AeV:50*0+50*0<=50*QY x-30*LV x-30*Nc x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+O7)
 (AZq:4096<=LV x)
 (Af7:86*0+76*0<=10*(x 10/2)+66*QY x-76*LV x-45*Nc x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (Ajv:93579*0+82645*0<=10934*(x 10/2)+71711*QY x-82645*LV x-49074*Nc x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((LV x))+24537*((x 18-x 19)/2+LV x/4)+5467*((6*(x 18-x 19)+LV x)/8))
 (AcF:7925*0+7001*0<=924*(x 10/2)+6077*QY x-7000*LV x-4155*Nc x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+LV x/4)+462*((6*(x 18-x 19)+LV x)/8))
 (AmX:62*0+62*0<=62*QY x-62*LV x-37*Nc x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+2*O7):Ayu x z:=by
 simp only[Nc,QY,LV] at AeV AZq Af7 Ajv AcF AmX
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,AZq,AcF]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,AZq,AcF]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,op3,AZq,AcF]
 .linarith only[base.hz,n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AEZ,AZq,AcF]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AMo,AZq,AcF]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AEZ,AZq,AcF]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AEZ,AZq,AcF]
 .linarith only[base.hz,n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AEZ,AZq,AcF]
 .rcases base.row.first with tr78|tr78
  .unfold terminalSmall.CBI at tr78;linarith only[AZq,Af7,AcF,n0,n1,p8,p9,Nh,Tb,PE,OY,NI,Oa,tr78,gate.AY1]
  .unfold terminalSmall.CBJ at tr78;linarith only[AZq,Af7,AcF,n0,n1,p8,p9,Nh,PE,OY,NI,Oa,tr78,gate.AY1]
 .linarith only[n0,n1,n3,p9,Nh,OY,NI,Oa,gate.AAk,AZq,AcF]
 .linarith only[AcF,n0,n1,p8,p9,Nh,Ns,OY,NI,Oa,mx1,base.hz,gate.ATI,gate.AOL,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[AZq,AcF,n0,n1,n3,p9,Nh,OY,NI,Oa,d1,gate.AMw,gate.AfW]
theorem SU0 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 256 (1))
 (AiD:5664*0+5003*0<=661*(x 10/2)+4342*QY x+(-4999)*LV x+(-2971)*Nc x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+LV x/4)+331*((6*(x 18-x 19)+LV x)/8)+0*O7)
 (Ak5:35*0+35*0<=35*QY x-33*LV x-21*Nc x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+O7)
 (AiD:5664*0+5003*0<=661*(x 10/2)+4342*QY x+(-4999)*LV x+(-2971)*Nc x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+LV x/4)+331*((6*(x 18-x 19)+LV x)/8)+0*O7)
 (AcP:2048<=LV x)
 (Am3:LV x<=2048)
 (AeJ:109*0+96*0<=13*(x 10/2)+83*QY x-96*LV x-57*Nc x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+LV x/4)+7*((6*(x 18-x 19)+LV x)/8))
 (AlZ:1213*0+1071*0<=142*(x 10/2)+929*QY x-1071*LV x-637*Nc x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+LV x/4)+71*((6*(x 18-x 19)+LV x)/8))
 (Ar8:25*0+25*0<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Ayu x z:=by
 simp only[Nc,QY,LV] at Ak5 AcP Am3 AeJ AlZ Ar8 AiD AiD
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,AcP,AeJ]
 .linarith only[AiD,AeJ,n0,p8,p9,Nh,Ns,OY,NI,odd,gate.AM3]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AZF,AcP,AeJ]
 .first | (first | linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,AcP,AeJ] | linarith only[AiD,p8,p9,Nh,Ns,OY,NI,AcP,AeJ,base.Rl]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,AcP,AeJ,base.hz,base.Ac6,base.Rl,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
 .linarith only[AiD,AcP,AeJ,n0,p8,p9,Nh,Ns,OY,NI,gate.AMw,gate.AY1]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AOL,AcP,AeJ]
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AEZ,AcP,AeJ,AlZ]
 .linarith only[AiD,AcP,AeJ,n0,p8,p9,Nh,Ns,OY,NI,gate.AM3]
 .rcases base.row.first with tr78|tr78
  .unfold terminalSmall.CBI at tr78;linarith only[AiD,AcP,AeJ,AlZ,n0,p8,p9,Nh,Tb,PE,OY,NI,Oa,tr78,gate.AY1]
  .unfold terminalSmall.CBJ at tr78;linarith only[AiD,AcP,AeJ,AlZ,n0,p8,p9,Nh,PE,OY,NI,Oa,tr78,gate.AY1]
 .linarith only[n0,n1,n3,p9,Nh,OY,NI,Oa,gate.AAk,AcP,AeJ]
 .linarith only[AiD,Am3,n0,n1,p8,p9,Nh,Ns,OY,NI,Oa,mx1,gate.AM3,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[AiD,AcP,AeJ,AlZ,n0,p9,Nh,OY,NI,Oa,d1,gate.AMw,gate.AfW]
theorem SU1 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 256 (LV x))
 (Ar9:176*0+176*0<=176*QY x-175*LV x-105*Nc x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+LV x/4)+12*((6*(x 18-x 19)+LV x)/8)+3*O7)
 (Agm:4096<=LV x)
 (AuN:86*0+76*0<=10*(x 10/2)+66*QY x-76*LV x-45*Nc x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (Atd:280652*0+247934*0<=32718*(x 10/2)+215216*QY x-247934*LV x-147038*Nc x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+LV x/4)+16359*((6*(x 18-x 19)+LV x)/8))
 (AuO:6502*0+5744*0<=758*(x 10/2)+4986*QY x-5744*LV x-3410*Nc x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+LV x/4)+379*((6*(x 18-x 19)+LV x)/8))
 (ArY:47*0+41*0<=6*(x 10/2)+35*QY x-40*LV x-24*Nc x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)):Ayu x z:=by
 simp only[Nc,QY,LV] at Ar9 Agm AuN Atd AuO ArY
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,Agm,Atd,ArY]
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,Agm,ArY]
 .linarith only[base.hz,n0,n3,p8,p9,Nh,Ns,OY,NI,gate.A5c,Agm,AuN]
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,Agm,Atd,ArY]
 .first | (first | linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,op3,Agm,Atd,ArY] | linarith only[n0,p8,p9,Nh,Ns,OY,NI,Agm,Atd,ArY,gate.ATI,gate.AOL]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,p8,p9,Nh,Ns,OY,NI,op3,Agm,Atd,ArY,base.hz,base.Ac6,base.Rl,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,op3,Agm,AuO]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AEZ,Agm,AuO]
 .linarith only[n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,Agm,Atd,ArY]
 .rcases base.row.first with tr78|tr78
  .unfold terminalSmall.CBI at tr78;linarith only[Agm,Atd,AuO,ArY,n0,p8,p9,Nh,Tb,PE,OY,NI,Oa,tr78,gate.AY1]
  .unfold terminalSmall.CBJ at tr78;linarith only[Agm,Atd,AuO,ArY,n0,p8,p9,Nh,PE,OY,NI,Oa,tr78,gate.AY1]
 .first | (first | linarith only[base.hz,n0,n1,n3,p9,Nh,OY,NI,Oa,gate.A5c,Agm,AuN] | linarith only[n0,n3,p9,Nh,OY,NI,Oa,Agm,AuN,base.Ac6,gate.AAk]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [base.hz,n0,n1,n3,p9,Nh,OY,NI,Oa,gate.A5c,Agm,AuN,base.Ac6,base.Rl,gate.AAk,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
 .linarith only[ArY,n0,p8,p9,Nh,Ns,OY,NI,Oa,mx1,base.hz,gate.AMo,gate.AEZ,gate.ATI,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[Agm,AuO,ArY,n0,n1,p9,Nh,OY,NI,Oa,d1,gate.AMw,gate.AfW]
theorem SUc {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 128 (((LV x-1016)/8)))
 (EXv:GRu x db (2*dt+du) O7)
 (AiD:8160*db+8159*(2*dt+du)<=1*(x 10/2)+8158*QY x+(-8155)*LV x+(-4904)*Nc x+10002*(x 4+x 5)+(-9900)*x 6-418560+10001*((LV x-1016)/8)+2453*((x 18-x 19)/2+LV x/4)+552*((6*(x 18-x 19)+LV x)/8)+138*O7)
 (Gpj:81567*db+81566*(2*dt+du)<=1*(x 10/2)+81565*QY x+(-81559)*LV x+(-49048)*Nc x+100002*(x 4+x 5)+(-99013)*x 6-4185472+100001*((LV x-1016)/8)+24526*((x 18-x 19)/2+LV x/4)+5512*((6*(x 18-x 19)+LV x)/8)+1378*O7)
 (r94:45*db+45*(2*dt+du)<=45*QY x-36*LV x-27*Nc x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((LV x-1016)/8)+14*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)+O7)
 (r95:45*db+45*(2*dt+du)<=45*QY x-45*LV x-27*Nc x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)+1*O7)
 (r96:1024<=LV x)
 (r97:LV x<=3072)
 (r98:137*db+121*(2*dt+du)<=16*(x 10/2)+105*QY x-121*LV x-72*Nc x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(LV x/8)+36*((x 18-x 19)/2+LV x/4)+8*((6*(x 18-x 19)+LV x)/8))
 (r99:93579*db+82645*(2*dt+du)<=10934*(x 10/2)+71711*QY x-82645*LV x-49074*Nc x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((LV x)/8-127)+24537*((x 18-x 19)/2+LV x/4)+5467*((6*(x 18-x 19)+LV x)/8))
 (AEd:88192*db+77882*(2*dt+du)<=10310*(x 10/2)+67572*QY x-77881*LV x-46395*Nc x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((LV x)/8-127)+23198*((x 18-x 19)/2+LV x/4)+5155*((6*(x 18-x 19)+LV x)/8))
 (AUs:7925*db+7001*(2*dt+du)<=924*(x 10/2)+6077*QY x-7000*LV x-4155*Nc x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+LV x/4)+462*((6*(x 18-x 19)+LV x)/8))
 (Adu:25*db+25*(2*dt+du)<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(LV x/8-127)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold GRu at EXv
 simp only[Nc,QY,LV] at r94 r95 r96 r97 r98 r99 AEd AUs Adu AiD Gpj EXv
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[base.hz,n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,SP.high,SP.den,mv.tn,mv.un,mv.sn,mv.ha,r96,AEd]
 .linarith only[n1,n3,p8,p9,Nh,Ns,OY,NI,base.Ac6,mv.dn,mv.tn,mv.un,r96,AEd]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AM3,mv.dn,mv.tn,mv.un,r96,AUs]
  .linarith only[cover,Gpj,r94,r96,AUs,n1,p8,p9,Nh,Ns,OY,NI,dn,tn,un,mv.bn,(show (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
  .linarith only[nn,n0,n1,n3,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,cover,r95,r96,r98,d0]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have Ab3:=Aur.2 FpJ 4 60 14 (by decide) (by decide) LI8;norm_num [FpJ,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
   .linarith only[mv.un,mv.ht,cover,EXv,r96,AEd,n0,n1,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,nn,target,d3,mv.AAS.lbs,mv.AAS.lk,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,EXv,r96,AEd,n0,n1,p9,OY,NI,Oa,jn,lm,nn,target,d3,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
  .linarith only[r94,r95,r96,r97,r98,r99,AEd,AUs,Adu,n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,ln,lm,gn,gm,jn,jt,jm,nn,target,SP.low,SP.high,SP.den,SP.Ay6,SP.O1,SP.size,SP.width,SP.volume,SP.Bjy,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.AAS.low,mv.AAS.lk,mv.AAS.lq,mv.AAS.DUJ,gate.AAk,gate.AM3,gate.APS,gate.AMw,gate.ATI,gate.AY1,cover,mv.ht,base.hz,n0,p9,OY,NI,SP.low,SP.Ay6,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,cover,r94,r96,jn]
theorem SUd {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 128 (LV x))
 (EHY:GRv x db (2*dt+du) O7)
 (AiD:821300*db+821299*(2*dt+du)<=1*(x 10/2)+821298*QY x+(-821295)*LV x+(-492226)*Nc x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(LV x)+246115*((x 18-x 19)/2+LV x/4)+55305*((6*(x 18-x 19)+LV x)/8)+13826*O7)
 (AeV:50*db+50*(2*dt+du)<=50*QY x-30*LV x-30*Nc x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+O7)
 (AZq:4096<=LV x)
 (Af7:86*db+76*(2*dt+du)<=10*(x 10/2)+66*QY x-76*LV x-45*Nc x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (Ajv:93579*db+82645*(2*dt+du)<=10934*(x 10/2)+71711*QY x-82645*LV x-49074*Nc x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((LV x))+24537*((x 18-x 19)/2+LV x/4)+5467*((6*(x 18-x 19)+LV x)/8))
 (AcF:7925*db+7001*(2*dt+du)<=924*(x 10/2)+6077*QY x-7000*LV x-4155*Nc x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+LV x/4)+462*((6*(x 18-x 19)+LV x)/8))
 (AmX:62*db+62*(2*dt+du)<=62*QY x-62*LV x-37*Nc x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8)+2*O7):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold GRv at EHY
 simp only[Nc,QY,LV] at AeV AZq Af7 Ajv AcF AmX AiD EHY
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,AZq,AcF]
 .linarith only[n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,AZq,AcF]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,AZq,AcF]
  .linarith only[cover,AiD,AZq,AcF,n0,n1,p8,p9,Nh,Ns,OY,NI,dn,tn,un,mv.bn,(show (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
  .linarith only[mv.dn,mv.tn,mv.un,mv.bn,cover,EHY,AiD,AZq,n0,n1,p8,p9,Nh,Ns,OY,NI,(show -2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)≤Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have Ab3:=Aur.2 FpJ 4 60 14 (by decide) (by decide) LI8;norm_num [FpJ,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
   .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,EHY,AZq,n0,n1,p9,PE,OY,NI,Ox,jn,lm,nn,target,d1,d3,mv.AAS.lbs,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,EHY,AZq,n0,n1,p9,OY,NI,Oa,jn,lm,nn,target,d1,d3,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
  .linarith only[AcF,n3,OY,NI,odd,jn,ln,lm,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.AAS.low,mv.AAS.lk]
theorem SVL {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 256 (1))
 (EHZ:GRw x db (2*dt+du) O7)
 (AiD:8225*db+8224*(2*dt+du)<=1*(x 10/2)+8223*QY x+(-8220)*LV x+(-4932)*Nc x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+LV x/4)+552*((6*(x 18-x 19)+LV x)/8)+138*O7)
 (Hrp:500007*db+500006*(2*dt+du)<=1*(x 10/2)+500005*QY x+(-499999)*LV x+(-300501)*Nc x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+LV x/4)+33576*((6*(x 18-x 19)+LV x)/8)+8394*O7)
 (Ak5:35*db+35*(2*dt+du)<=35*QY x-33*LV x-21*Nc x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+O7)
 (AcP:2048<=LV x)
 (Am3:LV x<=2048)
 (AeJ:109*db+96*(2*dt+du)<=13*(x 10/2)+83*QY x-96*LV x-57*Nc x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+LV x/4)+7*((6*(x 18-x 19)+LV x)/8))
 (AlZ:1213*db+1071*(2*dt+du)<=142*(x 10/2)+929*QY x-1071*LV x-637*Nc x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+LV x/4)+71*((6*(x 18-x 19)+LV x)/8))
 (Ar8:25*db+25*(2*dt+du)<=25*QY x-25*LV x-15*Nc x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+LV x/4)+2*((6*(x 18-x 19)+LV x)/8)+1*O7):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold GRw at EHZ
 simp only[Nc,QY,LV] at Ak5 AcP Am3 AeJ AlZ Ar8 AiD Hrp EHZ
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,AcP,AeJ]
 .linarith only[n1,n3,p8,Nh,Ns,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.low,AcP,AeJ]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[nn,n0,n1,n3,p8,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.low,cover,Ak5,AcP,AeJ,d0]
  .linarith only[nn,n0,n1,p8,Nh,Ns,OY,NI,SP.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.low,cover,Ak5,AcP,AlZ,d0]
  .linarith only[nn,n0,n1,n3,p8,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.low,cover,Ak5,AcP,AeJ,d0]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have Ab3:=Aur.2 FpK 1 1 4 (by decide) (by decide) LI9;norm_num [FpK,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
   .linarith only[mv.un,mv.ht,cover,EHZ,AcP,n0,n1,n3,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,mv.AAS.lbs,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .linarith only[mv.un,mv.sn,mv.ht,mv.ha,cover,EHZ,AcP,n0,n1,p9,OY,NI,Oa,jn,lm,gm,target,d1,d3,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
  .linarith only[SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,cover,EHZ,Ak5,AcP,AeJ,n0,p9,OY,NI,lm,gn,nn,target,mv.AAS.lbs,mv.AAS.lk]
theorem SVM {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 256 (LV x))
 (EHa:GRx x db (2*dt+du) O7)
 (AiD:821298*db+821297*(2*dt+du)<=1*(x 10/2)+821296*QY x+(-821293)*LV x+(-492088)*Nc x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(LV x)+246109*((x 18-x 19)/2+LV x/4)+54996*((6*(x 18-x 19)+LV x)/8)+13749*O7)
 (Ar9:176*db+176*(2*dt+du)<=176*QY x-175*LV x-105*Nc x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+LV x/4)+12*((6*(x 18-x 19)+LV x)/8)+3*O7)
 (Agm:4096<=LV x)
 (AuN:86*db+76*(2*dt+du)<=10*(x 10/2)+66*QY x-76*LV x-45*Nc x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+LV x/4)+5*((6*(x 18-x 19)+LV x)/8))
 (Atd:280652*db+247934*(2*dt+du)<=32718*(x 10/2)+215216*QY x-247934*LV x-147038*Nc x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+LV x/4)+16359*((6*(x 18-x 19)+LV x)/8))
 (AuO:6502*db+5744*(2*dt+du)<=758*(x 10/2)+4986*QY x-5744*LV x-3410*Nc x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+LV x/4)+379*((6*(x 18-x 19)+LV x)/8))
 (ArY:47*db+41*(2*dt+du)<=6*(x 10/2)+35*QY x-40*LV x-24*Nc x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold GRx at EHa
 simp only[Nc,QY,LV] at Ar9 Agm AuN Atd AuO ArY AiD EHa
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,Agm,AuO]
 .linarith only[n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk,mv.dn,mv.tn,mv.un,Agm,AuO]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[Agm,Atd,ArY,n0,p8,p9,Nh,Ns,OY,NI,nn,dn,tn,un,d0,mv.bn]
  .linarith only[cover,AiD,Agm,ArY,n0,n1,p8,p9,Nh,Ns,OY,NI,dn,tn,un,mv.bn,(show (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
  .linarith only[mv.dn,mv.tn,mv.un,mv.bn,cover,EHa,AiD,Agm,n0,n1,p8,p9,Nh,Ns,OY,NI,(show -2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6)≤Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have Ab3:=Aur.2 FpK 1 1 4 (by decide) (by decide) LI9;norm_num [FpK,Nc,QY,LV] at Ab3;rcases Aur.1 with tr78|tr78
   .linarith only[mv.un,mv.ht,mv.Cxj,cover,EHa,Agm,n0,n1,p8,p9,Tb,PE,OY,NI,Ox,jn,lm,gm,target,d1,mv.AAS.lbs,mv.AAS.lq,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
   .linarith only[mv.un,mv.sn,mv.ht,mv.ha,mv.Cxj,cover,EHa,Agm,n0,n1,p9,OY,NI,Oa,jn,lm,gm,target,d1,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,tr78,gate.AMw]
  .linarith only[AuO,OY,NI,odd,jn,ln,lm,gate.AZF,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.Cxj,mv.AAS.low,mv.AAS.lk]
end ProximityPrize.SubmissionBinaryLower.T60
end
section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem SUu {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 4 (LV x))
 (Fnt:GRy x 0 0 O7)
 (r0:107*0+87*0<=20*(x 10/2)+67*QY x-87*LV x-53*Nc x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8))
 (r1:32<=LV x)
 (r2:6*0+5*0<=1*(x 10/2)+4*QY x-3*LV x-3*Nc x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8)):Ayu x z:=by
 unfold GRy at Fnt
 simp only[Nc,QY,LV] at r0 r1 r2 Fnt
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 exfalso;linarith only[r2,n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AM3,gate.AP7,Fnt]
theorem SUv {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 8 (((17408+LV x)/3)))
 (Dob:5955*0+5243*0<=712*(x 10/2)+4531*QY x+(-5237)*LV x+(-3066)*Nc x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+LV x)/3)+1535*((x 18-x 19)/2+LV x/4)+357*((6*(x 18-x 19)+LV x)/8)+0*O7)
 (r3:6*0+5*0<=(x 10/2)+4*QY x-3*Nc x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (r4:6*0+5*0<=(x 10/2)+4*QY x-LV x-3*Nc x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (r5:6*0+5*0<=(x 10/2)+4*QY x-LV x-3*Nc x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (r6:64<=LV x)
 (r7:LV x<=18560)
 (r8:17*0+15*0<=2*(x 10/2)+13*QY x-9*LV x-9*Nc x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+LV x)/3)+5*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (r9:67*0+59*0<=8*(x 10/2)+51*QY x-54*LV x-36*Nc x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(LV x))/3)+18*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8))
 (NG:4518*0+4000*0<=518*(x 10/2)+3482*QY x-4000*LV x-2329*Nc x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+LV x/4)+259*((6*(x 18-x 19)+LV x)/8))
 (NZ:245*0+215*0<=30*(x 10/2)+185*QY x-194*LV x-132*Nc x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(LV x))/3)+66*((x 18-x 19)/2+LV x/4)+15*((6*(x 18-x 19)+LV x)/8))
 (OI:154*0+136*0<=18*(x 10/2)+118*QY x-135*LV x-79*Nc x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+LV x/4)+9*((6*(x 18-x 19)+LV x)/8)):Ayu x z:=by
 simp only[Nc,QY,LV] at r3 r4 r5 r6 r7 r8 r9 NG NZ OI Dob
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[Dob,r6,n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AAk]
 .first | (first | linarith only[n0,n1,p8,p9,Nh,Ns,NI,odd,gate.AAk,r4,r7] | linarith only[OI,n0,n1,p8,p9,Nh,Ns,NI,r4,r7,gate.AP7]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,p8,p9,Nh,Ns,NI,odd,gate.AAk,r4,r7,base.hz,base.Ac6,base.Rl,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,NI,odd,gate.AMo,r4,r7]
 .linarith only[Dob,r4,OI,n0,p8,p9,Nh,Ns,OY,NI,gate.AP7]
 .linarith only[Dob,r4,OI,n0,p8,p9,Nh,Ns,OY,NI,gate.AMw,gate.Asj]
 .linarith only[Dob,r5,NZ,n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AY1]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,gate.AMo,r4,NG]
 .linarith only[r4,n0,p8,p9,Nh,Ns,OY,NI,gate.AAk,gate.AM3,Dob]
 .linarith only[Dob,r4,NZ,OI,n0,p9,Nh,OY,NI,Oa,gate.A5f,gate.AfW]
 .first | (first | linarith only[n0,p8,p9,Nh,Ns,OY,NI,Oa,s,gate.AAk,r7,NZ] | linarith only[n0,p8,p9,Nh,Ns,OY,NI,Oa,r7,NZ,base.hz,base.Ac6,gate.A5c]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,p8,p9,Nh,Ns,OY,NI,Oa,s,gate.AAk,r7,NZ,base.hz,base.Ac6,base.Rl,gate.AM3,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
 .linarith only[Dob,r7,OI,n0,p8,p9,Nh,Ns,OY,NI,Oa,mx1,gate.AAk,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[Dob,r7,NZ,OI,n0,p9,Nh,OY,NI,Oa,d1,gate.AMw,gate.AfW]
theorem SU2 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 8 (LV x))
 (EIx:5882*0+5182*0<=700*(x 10/2)+4482*QY x+(-5174)*LV x+(-3011)*Nc x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(LV x)+1507*((x 18-x 19)/2+LV x/4)+350*((6*(x 18-x 19)+LV x)/8)+0*O7)
 (OZ:6*0+5*0<=(x 10/2)+4*QY x-LV x-3*Nc x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (Pc:6*0+5*0<=(x 10/2)+4*QY x-4*LV x-3*Nc x+4*(x 4+x 5)-8*x 6-16*(1)+3*LV x+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (Nu:30*0+30*0<=30*QY x-18*LV x-18*Nc x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)+O7)
 (Qg:18624<=LV x)
 (OP:35*0+31*0<=4*(x 10/2)+27*QY x-31*LV x-18*Nc x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8))
 (LQ:4518*0+4000*0<=518*(x 10/2)+3482*QY x-4000*LV x-2329*Nc x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+LV x/4)+259*((6*(x 18-x 19)+LV x)/8))
 (Oc:154*0+136*0<=18*(x 10/2)+118*QY x-135*LV x-79*Nc x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+LV x/4)+9*((6*(x 18-x 19)+LV x)/8)):Ayu x z:=by
 simp only[Nc,QY,LV] at OZ Pc Nu Qg OP LQ Oc EIx
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have mx0:=le_max_left (0:ℚ) (max (x 6) (x 23))
 have mx1:=(le_max_left (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 have mx2:=(le_max_right (x 6) (x 23)).trans (le_max_right (0:ℚ) _)
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 .linarith only[n0,n3,p8,p9,Nh,Ns,OY,NI,gate.AM3,OZ,LQ]
 .first | (first | linarith only[n0,n1,p8,p9,Nh,Ns,NI,odd,gate.AM3,Pc,OP] | linarith only[Oc,n0,n1,p8,p9,Nh,Ns,NI,Pc,OP,gate.AP7]) | (rcases gate.C56 with hC|hC<;>rcases gate.BTg with hE|hE<;>linarith [n0,n1,p8,p9,Nh,Ns,NI,odd,gate.AM3,Pc,OP,base.hz,base.Ac6,base.Rl,gate.AAk,gate.Azd,gate.AP7,gate.APS,gate.A5c,gate.AZF,gate.BSB,gate.AMo,gate.Asj,gate.AEZ,gate.ATI,gate.AOL])
 .linarith only[LQ,Oc,n0,p8,p9,Nh,Ns,OY,NI,odd,gate.ATI,gate.AOL]
 .linarith only[EIx,Qg,Oc,p8,p9,Nh,Ns,OY,NI,base.Rl]
 .linarith only[EIx,Qg,Oc,n0,p8,p9,Nh,Ns,OY,NI,gate.AMw,gate.AY1]
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,NI,odd,gate.ATI,OZ,OP]
 .linarith only[EIx,Qg,LQ,Oc,n0,p8,p9,Nh,Ns,OY,NI,gate.AY1]
 .linarith only[Qg,Oc,n0,p8,p9,Nh,Ns,OY,NI,gate.AM3,EIx]
 .linarith only[EIx,Qg,LQ,Oc,n0,p9,Nh,OY,NI,Oa,gate.AAk,gate.AMw]
 .linarith only[Qg,LQ,Oc,n0,n3,p9,Nh,OY,NI,Oa,gate.AAk]
 .linarith only[EIx,LQ,Oc,n0,p8,p9,Nh,Ns,OY,NI,Oa,mx1,gate.AAk,(le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19)))]
 .by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[Qg,LQ,Oc,n0,p9,Nh,OY,NI,Oa,d1,gate.AAk,gate.Asj,gate.AOL]
theorem SU3 {x:ℕ->ℚ} {z:ℚ}
 (base:Baz x z) (gate:AMn x z)
 {O7:ℚ}
 (Aur:A4E x 0 0 O7 0 16 (((40+11*LV x)/20)))
 (AiD:6096*0+5369*0<=727*(x 10/2)+4642*QY x+(-5362)*LV x+(-3264)*Nc x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*LV x)/20)+1633*((x 18-x 19)/2+LV x/4)+364*((6*(x 18-x 19)+LV x)/8)+0*O7)
 (Ot:128<=LV x)
 (O6:LV x<=2560)
 (PM:17*0+15*0<=2*(x 10/2)+13*QY x+3*LV x-9*Nc x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (Oo:6697*0+5899*0<=798*(x 10/2)+5101*QY x-5899*LV x-3591*Nc x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((LV x))+1796*((x 18-x 19)/2+LV x/4)+399*((6*(x 18-x 19)+LV x)/8))
 (Pr:8559*0+7520*0<=1039*(x 10/2)+6481*QY x-7519*LV x-4577*Nc x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((LV x))+2288*((x 18-x 19)/2+LV x/4)+520*((6*(x 18-x 19)+LV x)/8)):Ayu x z:=by
 simp only[Nc,QY,LV] at Ot O6 PM Oo Pr AiD
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have Ab3:=Aur.2 FtW 0 0 0 (by decide) (by decide) LKh;norm_num [FtW,Nc,QY,LV] at Ab3;linarith only[O6,n0,n1,n3,p8,p9,Nh,Ns,OY,NI,Ab3,gate.AfW]
theorem SUY {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 4 (LV x))
 (GXF:GRz x db (2*dt+du) O7)
 (r0:107*db+87*(2*dt+du)<=20*(x 10/2)+67*QY x-87*LV x-53*Nc x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8))
 (r1:32<=LV x)
 (r2:6*db+5*(2*dt+du)<=1*(x 10/2)+4*QY x-3*LV x-3*Nc x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 unfold GRz at GXF
 simp only[Nc,QY,LV] at r0 r1 r2 GXF
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 exfalso;have Ab3:=Aur.2 Hgi 0 0 0 (by decide) (by decide) Ooi;norm_num [Hgi,Nc,QY,LV] at Ab3;linarith only[SP.high,SP.Ay6,mv.dn,mv.tn,mv.un,r2,n0,p8,p9,Nh,Ns,OY,NI,Ab3,gate.AP7]
theorem SUZ {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 8 (((17408+LV x)/3)))
 (AiD:5004*db+5003*(2*dt+du)<=1*(x 10/2)+5002*QY x+(-4999)*LV x+(-3073)*Nc x+4754*(x 4+x 5)+(-9999)*x 6-16392+4753*((17408+LV x)/3)+1538*((x 18-x 19)/2+LV x/4)+415*((6*(x 18-x 19)+LV x)/8)+105*O7)
 (r3:6*db+5*(2*dt+du)<=(x 10/2)+4*QY x-3*Nc x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (r4:6*db+5*(2*dt+du)<=(x 10/2)+4*QY x-LV x-3*Nc x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (r5:6*db+5*(2*dt+du)<=(x 10/2)+4*QY x-LV x-3*Nc x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (r6:64<=LV x)
 (r7:LV x<=18560)
 (r8:17*db+15*(2*dt+du)<=2*(x 10/2)+13*QY x-9*LV x-9*Nc x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+LV x)/3)+5*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (r9:67*db+59*(2*dt+du)<=8*(x 10/2)+51*QY x-54*LV x-36*Nc x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(LV x))/3)+18*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8))
 (NG:4518*db+4000*(2*dt+du)<=518*(x 10/2)+3482*QY x-4000*LV x-2329*Nc x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+LV x/4)+259*((6*(x 18-x 19)+LV x)/8))
 (NZ:245*db+215*(2*dt+du)<=30*(x 10/2)+185*QY x-194*LV x-132*Nc x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(LV x))/3)+66*((x 18-x 19)/2+LV x/4)+15*((6*(x 18-x 19)+LV x)/8))
 (OI:154*db+136*(2*dt+du)<=18*(x 10/2)+118*QY x-135*LV x-79*Nc x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+LV x/4)+9*((6*(x 18-x 19)+LV x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[Nc,QY,LV] at r3 r4 r5 r6 r7 r8 r9 NG NZ OI AiD
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,n3,p8,p9,Nh,Ns,OY,NI,Oa,s,gate.AAk,mv.tn,mv.un,mv.sn,mv.ha,NZ]
 .linarith only[base.hz,n1,p8,Nh,Ns,OY,NI,s,gate.AZF,SP.high,SP.volume,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.low,NZ]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[nn,n0,n1,p8,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.AAS.low,r4,NZ,OI,d0]
  .linarith only[cover,AiD,r6,n0,n1,n3,p8,p9,Nh,Ns,OY,NI,dn,tn,un,mv.bn,(show (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
  .linarith only[nn,n0,n1,p8,Nh,Ns,OY,NI,SP.high,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,mv.AAS.low,r7,NZ,d0]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have Ab3:=Aur.2 Hgk 56 0 0 (by decide) (by decide) Ook;norm_num [Hgk,Nc,QY,LV] at Ab3;linarith only[mv.un,mv.ht,cover,AiD,n0,n1,n3,p8,p9,Nh,OY,NI,jn,lm,gm,target,d1,d3,mv.AAS.DUJ,mv.AAS.lbs,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,gate.AMw]
  .linarith only[cover,AiD,r5,NG,n0,n3,p9,OY,NI,jt,lm,gn,nn,target,SP.range,mv.tn,mv.un,mv.sn,mv.ha,mv.AAS.lbs,mv.AAS.lk]
theorem SVN {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 8 (LV x))
 (AiD:891848*db+891847*(2*dt+du)<=1*(x 10/2)+891846*QY x+(-891843)*LV x+(-525550)*Nc x+833787*(x 4+x 5)+(-999999)*x 6-2802936+1*(LV x)+262776*((x 18-x 19)/2+LV x/4)+70961*((6*(x 18-x 19)+LV x)/8)+17740*O7)
 (OZ:6*db+5*(2*dt+du)<=(x 10/2)+4*QY x-LV x-3*Nc x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (Pc:6*db+5*(2*dt+du)<=(x 10/2)+4*QY x-4*LV x-3*Nc x+4*(x 4+x 5)-8*x 6-16*(1)+3*LV x+2*((x 18-x 19)/2+LV x/4)+((6*(x 18-x 19)+LV x)/8))
 (Nu:30*db+30*(2*dt+du)<=30*QY x-18*LV x-18*Nc x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+LV x/4)+3*((6*(x 18-x 19)+LV x)/8)+O7)
 (Qg:18624<=LV x)
 (OP:35*db+31*(2*dt+du)<=4*(x 10/2)+27*QY x-31*LV x-18*Nc x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+LV x/4)+4*((6*(x 18-x 19)+LV x)/8))
 (LQ:4518*db+4000*(2*dt+du)<=518*(x 10/2)+3482*QY x-4000*LV x-2329*Nc x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+LV x/4)+259*((6*(x 18-x 19)+LV x)/8))
 (Oc:154*db+136*(2*dt+du)<=18*(x 10/2)+118*QY x-135*LV x-79*Nc x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+LV x/4)+9*((6*(x 18-x 19)+LV x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[Nc,QY,LV] at OZ Pc Nu Qg OP LQ Oc AiD
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 refine ⟨B4q mv.tn ?_,?_,?_,?_⟩
 .linarith only[n0,n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,SP.high,mv.tn,mv.un,mv.sn,mv.ha,Qg,LQ]
 .linarith only[n1,p8,p9,Nh,Ns,OY,NI,gate.AAk,SP.Ay6,mv.dn,mv.tn,mv.un,Qg,LQ]
 .have nn:0<=Atz (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
  intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  .linarith only[nn,n0,n1,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,cover,Pc,Nu,OP,d0]
  .linarith only[nn,n0,n3,p8,p9,Nh,Ns,OY,NI,mv.dn,mv.tn,mv.un,mv.bn,cover,Nu,Qg,Oc,d0]
  .linarith only[cover,AiD,Qg,Oc,n0,n1,p8,p9,Nh,Ns,OY,NI,dn,tn,un,mv.bn,(show (-2888591360+10240*(x 1)+3328*back-183040*(x 4)-129184*(x 5)-26050*(x 6))<=Atz (x 1) (x 4) (x 5) (x 6) back from le_max_right _ _)]
 .intro j l g jn jt jm ln lm gn gm target
  have nn:0<=Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
  try simp only[add_zero] at target ⊢
  constructor
  .by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7⟩:=h
   have Ab3:=Aur.2 Hgj 2 113 0 (by decide) (by decide) Ooj;norm_num [Hgj,Nc,QY,LV] at Ab3;linarith only[mv.un,mv.sn,mv.ha,cover,AiD,Qg,n0,n3,p9,OY,NI,jn,lm,nn,target,d1,d5,mv.AAS.lbs,mv.AAS.lk,(show -3226945040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j≤Afr (x 1) (x 4) (x 5) (x 6) db dt du ix back j from le_trans (le_max_left _ _) (le_max_right _ _)),Ab3,gate.AfW]
  .linarith only[OZ,Pc,Nu,Qg,OP,LQ,Oc,n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,ln,lm,gn,gm,jn,jt,jm,nn,target,SP.low,SP.high,SP.den,SP.Ay6,SP.O1,SP.size,SP.width,SP.volume,SP.Bjy,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.hb,mv.bn,mv.AAS.low,mv.AAS.lk,mv.AAS.lq,mv.AAS.DUJ,gate.AAk,gate.AM3,gate.APS,gate.AMw,gate.ATI,gate.AY1,cover,mv.ht,base.hz,Qg,LQ,OY,NI,jn,ln,lm,SP.size,SP.range,mv.dn,mv.tn,mv.un,mv.sn,mv.ht,mv.ha,mv.hb,mv.bn,mv.AAS.low,mv.AAS.lk]
theorem SVO {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:AMn x z) (SP:Ayu x z)
 (mv:BfK x z ee db dt du ix sl back) (bound:du<=db)
 {O7:ℚ} (cover:O7<=back)
 (Aur:A4E x db (2*dt+du) O7 dt 16 (((40+11*LV x)/20)))
 (AiD:6096*db+5369*(2*dt+du)<=727*(x 10/2)+4642*QY x+(-5362)*LV x+(-3264)*Nc x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*LV x)/20)+1633*((x 18-x 19)/2+LV x/4)+364*((6*(x 18-x 19)+LV x)/8)+0*O7)
 (Ot:128<=LV x)
 (O6:LV x<=2560)
 (PM:17*db+15*(2*dt+du)<=2*(x 10/2)+13*QY x+3*LV x-9*Nc x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+LV x/4)+1*((6*(x 18-x 19)+LV x)/8))
 (Oo:6697*db+5899*(2*dt+du)<=798*(x 10/2)+5101*QY x-5899*LV x-3591*Nc x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((LV x))+1796*((x 18-x 19)/2+LV x/4)+399*((6*(x 18-x 19)+LV x)/8))
 (Pr:8559*db+7520*(2*dt+du)<=1039*(x 10/2)+6481*QY x-7519*LV x-4577*Nc x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((LV x))+2288*((x 18-x 19)/2+LV x/4)+520*((6*(x 18-x 19)+LV x)/8)):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[Nc,QY,LV] at Ot O6 PM Oo Pr AiD
 obtain ⟨n0,n1,n3,p8,p9,Nh,Ns,Tb,PE,OY,NI,Ox,Oa,odd,_,_,_,s⟩:=base.row
 unfold terminalSmall.uhg at n0;unfold terminalSmall.uhV at n1;unfold terminalSmall.uhZ at n3
 unfold terminalSmall.uhN at p8;unfold terminalSmall.uhl at p9;unfold terminalSmall.uhW at Nh
 unfold terminalSmall.uhP at Ns;unfold terminalSmall.uhX at Tb;unfold terminalSmall.uhh at PE
 unfold terminalSmall.uhY at OY;unfold terminalSmall.uhi at NI;unfold terminalSmall.uhj at Ox
 unfold terminalSmall.uhk at Oa
 have op1:=base.op1
 have op2:=base.op2
 have op3:=base.op3
 simp only[A0H,A0G,uhL] at op1 op2 op3
 unfold Azt Nc at s
 have Ab3:=Aur.2 FtW 0 0 0 (by decide) (by decide) LKh;norm_num [FtW,Nc,QY,LV] at Ab3;linarith only[mv.dn,mv.tn,mv.un,O6,n0,n1,n3,p8,p9,Nh,Ns,OY,NI,Ab3,gate.AfW]
end ProximityPrize.SubmissionBinaryLower.T60
end
