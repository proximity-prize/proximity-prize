import ProximityPrize.SubmissionBinaryLower.TJoinBase72
import ProximityPrize.SubmissionBinaryLower.P6Gates77
import ProximityPrize.SubmissionBinaryLower.G5LongBill
import ProximityPrize.SubmissionBinaryLower.SiteCuts77
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.Price72
import ProximityPrize.SubmissionBinaryLower.Bare69
set_option Elab.async false
set_option linter.all false
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 9500
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl ube BetaKernel.Table
theorem uCdq {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL372:12149*0+12146*0<=(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash)
 (r0:14*0+13*0<=3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash)
 (r1:yDegree x=1024)
 (r2:169*0+106*0<=53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*0+104*0<=52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*0+33*0<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at addL372 r0 r1 r2 r3 r4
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
 ·linarith only[r1,r2,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx0,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossPlus73,r1,r2,d0]
section
open Site77
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
theorem uCdr {x:ℕ->ℚ} {z:ℚ} (base:weY x z) (gate:StableGuard63 x z)
 (addL83:10881*0+6802*0<=(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4))
 (r6:45*0+28*0<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r12:96*0+60*0<=30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4))
 (book:rangeBook x z):wdA x z:=by
 have n0:0<=x 4:=base.row.n0
 have n1:0<=x 5:=base.row.n1
 have n3:0<=x 6:=base.row.n3
 have p8:0<=x 12:=base.row.p8
 have p9:x 8<=x 1:=base.row.p9
 have p10:x 9+2<=x 1:=base.row.p10
 have p11:x 10+x 12+5<=2*x 1:=base.row.p11
 have p14:x 19<=x 18:=base.row.p14
 have p15:2*x 17+x 15+1<=x 8+x 9:=base.row.p15
 have p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1:=base.row.p17
 have short41b:1000*x 1+1278*(2*x 4+x 5)<=317345000+1210*x 6:=gate.short41b
 have short63:1000*x 1+1266*(2*x 4+x 5)<=317735000+1186*x 6:=gate.short63
 have cross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<283326868238:=gate.cross3
 have crossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<286690184010:=gate.crossFour68
 have crossFour73:1000000*x 1+2277384*x 4+1138549*x 5-1095446*x 6-99008*z<285987039201:=gate.crossFour73
 have crossEven73:1000000*x 1+2143824*x 4+1071734*x 5-1075335*x 6-123822*z<279861165893:=gate.crossEven73
 have crossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<289020414745:=gate.crossPlus73
 have rowrange:=rangeTotal (rangeFromBook book)
 simp only [qDegree,uDegree,yDegree] at addL83 r6 r12
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(1001360620:ℚ)<=0:=by
   linear_combination 688842*n0+14560*n3+80750*p8+121250*p9+134750*p10+80750*p11+134500*p14+134750*p15+13500*p17+539*short41b+500*r6+8750*r12+137842*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(376837795020:ℚ)<=0:=by
   linear_combination 99041684*n0+8159342*n1+10761250*p8+16161000*p9+17955250*p10+10761250*p11+17929750*p14+17955250*p15+1794250*p17+71787*short63+8500*addL83+698500*rowrange+27792118*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(475892706507577:ℚ)<=0:=by
   linear_combination 49458809264*n0+881339274*n1+7265495815*n3+6796250000*p8+10195500000*p9+11328250000*p10+6796250000*p11+11326750000*p14+11328250000*p15+1132750000*p17+45311*crossEven73.le+500000*addL83+698500000*r12+5610498642*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(1998985400:ℚ)<=0:=by
   linear_combination 527814*n0+47956*n3+60250*p8+92500*p9+103250*p10+60250*p11+99000*p14+103250*p15+10750*p17+413*short41b+8500*r6+8750*rowrange+278314*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(14908839248432164:ℚ)<=0:=by
   linear_combination 3640127910620*n0+203431452530*n1+283869290976*p8+429011407534*p9+477285130084*p10+283869290976*p11+471110899625*p14+477285130084*p15+48273722550*p17+2977730*crossPlus73.le+160474454*addL83+11385614194*r6+24907709449*rowrange+267307844370*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(813176910721778:ℚ)<=0:=by
   linear_combination 99504287164*n0+2349347184*n1+665404070*n3+11909449465*p8+17866145598*p9+19851126857*p10+11909449465*p11+19848498323*p14+19851126857*p15+1984981259*p17+90622*crossEven73.le+876178*addL83+1224020666*r12+11220997284*bad
  norm_num at impossible
 ·apply lt_of_not_ge
  intro bad
  have impossible:(302560668990512827:ℚ)<=0:=by
   linear_combination 35392190914480*n0+1669577085347*n3+4452478069798*p8+6685609485610*p9+7429986624214*p10+4452478069798*p11+7416201862388*p14+7429986624214*p15+744377138604*p17+16838170*cross3.le+15382693*crossEven73.le+27569523652*r6+482466663910*r12+1250458251572*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(48538947644:ℚ)<=0:=by
   linear_combination 64489158*n0+6105917*p8+9234140*p9+10276881*p10+6105917*p11+10126352*p14+10276881*p15+1042741*p17+50461*short41b+301058*r6+450154*r12+283433*rowrange+9353476*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(2068345188741055196:ℚ)<=0:=by
   linear_combination 446958481719444*n0+19426888713974*n3+75220988762978*p9+71675819616904*p10+49977141886044*p14+71675819616904*p15+17905140068658*p17+150511078642*short41b+221882918*crossFour68.le+27629671136*addL83+330959005440*r6+1489814742728*r12+5362577303683*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(330295052016:ℚ)<=0:=by
   linear_combination 103610016*n0+28645780*n3+2994464*p8+15961891*p9+20277820*p10+2994464*p11+15465172*p14+20277820*p15+4315929*p17+81072*short41b+9820*addL83+509870*r6+4528253*bad
  norm_num at impossible
 ·apply lt_of_not_ge
  intro rev
  have v0:6*x 6+0<=2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5):=(add_le_add_right ((le_max_left (0:ℚ) _).trans (le_max_left _ (x 6+x 23-(x 15-2*x 19)))) (6*x 6)).trans rev
  have impossible:(41920469000:ℚ)<=0:=by
   linear_combination 44835548*n0+127274*n1+1049070*n3+4965250*p8+7805000*p9+8749250*p10+4965250*p11+5944750*p14+8749250*p15+944250*p17+34983*short41b+3500*addL83+1397000*v0
  norm_num at impossible
 ·right
  apply le_of_not_gt
  intro rev
  have bad2:=rev.le
  have impossible:(1342711029809779:ℚ)<=0:=by
   linear_combination 275510382568*n0+2466719473*n1+49255138786*n3+3668627936*p8+59252081408*p9+46114516448*p10+3668627936*p11+33601209760*p14+46114516448*p15+10600296096*p17+239757*crossFour73.le+22352064*addL83+1154639936*r6+3956310176*bad2
  norm_num at impossible
end
theorem uCds {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL118:8007*0+5006*0<=(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL121:7976*0+5006*0<=(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL449:196044*0+196041*0<=(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash)
 (r5:41*0+26*0<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*0+28*0<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=yDegree x)
 (r8:76*0+47*0<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*0+62*0<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*0+47*0<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r13:441*0+285*0<=135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13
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
 ·linarith only[addL118,addL121,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r5,r6]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r7,r8]
 ·linarith only[addL118,addL121,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 ·linarith only[addL118,addL121,r7,r8,n0,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68]
 ·linarith only[addL118,addL121,r9,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r9]
 ·linarith only[addL118,addL121,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 ·linarith only[addL118,addL121,r5,n0,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68]
 ·linarith only[addL118,addL121,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 ·linarith only[addL121,r7,n0,n3,p8,p9,p10,p11,p14,p15,p17,mx0,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[addL121,r9,n0,n1,n3,p9,p10,p14,p15,p17,op3,d0,d1]
theorem uCdt {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL485:5441*0+5438*0<=(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash)
 (r14:16*0+16*0<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256<=yDegree x)
 (r16:83*0+52*0<=26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2))
 (r17:182*0+114*0<=57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2))
 (r18:62*0+40*0<=19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at addL485 r14 r15 r16 r17 r18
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
 ·linarith only[r15,r16,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.crossPlus73,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r15,r16,r17,n0,n1,p9,p10,p14,p15,p17,d1,gate.cross3,gate.crossEven73]
theorem uCdu {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL183:7988*0+5005*0<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (addL192:7988*0+5005*0<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (r19:512<=yDegree x)
 (r20:67*0+42*0<=21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3))
 (r21:265*0+166*0<=83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3))
 (r22:39*0+39*0<=7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at addL183 addL192 r19 r20 r21 r22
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r19,r20]
 ·linarith only[addL183,addL192,r19,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r19,r20]
 ·linarith only[addL183,r19,r20,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 ·linarith only[addL183,addL192,r19,r20,n0,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r19,r20]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r19,r21]
 ·linarith only[addL183,r19,r21,n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,op3,r19,r20]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,r19,r21]
 ·linarith only[addL192,r20,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.wr72,gate.crossPlus73,r19,r20,d0]
theorem uCdv {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL228:7978*0+5005*0<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4))
 (addL556:12138*0+12137*0<=(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash)
 (r23:16*0+16*0<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash)
 (r24:2048<=yDegree x)
 (r25:51*0+32*0<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4))
 (r26:1470*0+922*0<=461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4))
 (r27:78*0+53*0<=23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash)
 (six:Site77.rangeSix x):wdA x z:=by
 unfold Site77.rangeSix at six
 simp only[qDegree,uDegree,yDegree] at addL228 addL556 r23 r24 r25 r26 r27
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r24,r25]
 ·linarith only[addL228,r24,r25,n0,p8,p9,p10,p11,p14,p15,p17,op3,base.hz]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r24,r25]
 ·linarith only[addL228,r24,r25,n0,p8,p9,p10,p11,p14,p15,p17,base.hz,gate.cross15]
 ·linarith only[base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r24,r25]
 ·linarith only[addL228,r24,r25,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r24,r25,r26]
 ·linarith only[six,p15,p11,n0,p17,op1,p14,n3,p8,r25,p9,p10,base.hz]
 ·linarith only[base.hz,n0,n1,n3,p9,p10,p14,p15,p17,gate.crossFour68,r24,r25]
 ·linarith only[n0,n3,p9,p10,p14,p15,p17,base.short39,r24,r25,r26]
 ·linarith only[addL228,r26,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,base.hz,gate.cross15,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r24,r25,r26,n0,n3,p9,p10,p14,p15,p17,d1,gate.cross3,gate.crossEven73]
theorem uCdw {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (r28:2048<=yDegree x)
 (r29:51*0+32*0<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r30:41*0+26*0<=13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (r31:22322*0+14000*0<=7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r32:46*0+33*0<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash):wdA x z:=by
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
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r31]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r28,r29]
 ·linarith only[r28,r29,r31,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,r30]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,op3,r28,r29,r31]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,r28,r31]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,op3,r28,r31]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r28,r29,r31]
 ·linarith only[r28,r29,r31,n0,n1,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour73]
 ·linarith only[r28,r30,r31,n0,n1,p9,p10,p14,p15,p17,gate.short41b]
 ·linarith only[r28,r29,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx1,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[r28,r29,r31,n0,n1,p9,p10,p14,p15,p17,op3,d0,d1]
theorem uCdx {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ}
 (addL299:7948*0+5006*0<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (addL302:7948*0+5006*0<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (r33:22*0+14*0<=7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*0+14*0<=7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096<=yDegree x)
 (r36:35*0+22*0<=11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*0+22*0<=11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*0+304*0<=152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*0+33*0<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash):wdA x z:=by
 simp only[qDegree,uDegree,yDegree] at addL299 addL302 r33 r34 r35 r36 r37 r38 r39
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
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,r35,r37]
 ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r33,r35]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r33,r35,r36]
 ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.wr72,r33,r35,r37]
 ·linarith only[addL299,addL302,r35,r36,n0,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68]
 ·linarith only[n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,r35,r36]
 ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossEven73,r33,r35,r36]
 ·linarith only[addL299,r35,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b]
 ·linarith only[n0,n1,n3,p9,p10,p14,p15,p17,gate.short41b,gate.crossFour68,r35,r36]
 ·linarith only[base.hz,n0,n3,p9,p10,p14,p15,p17,gate.cross13,r33,r35,r38]
 ·linarith only[addL302,r35,n0,n1,p8,p9,p10,p11,p14,p15,p17,mx0,gate.short41b,le_max_left (max (0:ℚ) (max (x 6) (x 23))) (x 6+x 23-(x 15-2*x 19))]
 ·by_contra! hd;obtain ⟨d0,d1⟩:=hd;linarith only[base.hz,n0,n1,p9,p10,p14,p15,p17,gate.cross15,r33,r35,r38,d0]
section
open Site77
set_option maxHeartbeats 4800000
set_option maxRecDepth 11000
theorem uCdy {x:ℕ->ℚ} {z:ℚ} (base:weY x z) (gate:StableGuard63 x z)
 (r40:32<=yDegree x)
 (r41:0<=7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*0+40*0<=20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40)
 (h2:0<=39*(x 10/2)+39*uDegree x-77*yDegree x-7*(qDegree x-x 14)-36*qDegree x+100*(x 4+x 5)-100*x 6-78+65*x 5)
 (book:lowBook x z):wdA x z:=by
 have n0:0<=x 4:=base.row.n0
 have n1:0<=x 5:=base.row.n1
 have n3:0<=x 6:=base.row.n3
 have p8:0<=x 12:=base.row.p8
 have p9:x 8<=x 1:=base.row.p9
 have p10:x 9+2<=x 1:=base.row.p10
 have p11:x 10+x 12+5<=2*x 1:=base.row.p11
 have p14:x 19<=x 18:=base.row.p14
 have p15:2*x 17+x 15+1<=x 8+x 9:=base.row.p15
 have p17:x 8+(x 15-2*x 19)+4*(x 10+x 14-(524288+(x 18-x 19)/2))+2097176<=9*x 1:=base.row.p17
 have short41b:1000*x 1+1278*(2*x 4+x 5)<=317345000+1210*x 6:=gate.short41b
 have short63:1000*x 1+1266*(2*x 4+x 5)<=317735000+1186*x 6:=gate.short63
 have cross3:1000000*x 1+2244772*x 4+1122289*x 5-1101832*x 6-109671*z<283326868238:=gate.cross3
 have cross15:1000000*x 1+2350477*x 4+1175133*x 5-1103560*x 6-85519*z<290400902475:=gate.cross15
 have crossFour68:1000000*x 1+2294668*x 4+1147192*x 5-1103801*x 6-96674*z<286690184010:=gate.crossFour68
 have crossEven73:1000000*x 1+2143824*x 4+1071734*x 5-1075335*x 6-123822*z<279861165893:=gate.crossEven73
 have crossPlus73:1000000*x 1+2308008*x 4+1153875*x 5-1087569*x 6-89769*z<289020414745:=gate.crossPlus73
 have rowlow:=lowTotal (lowFromBook book)
 simp only [qDegree,uDegree,yDegree] at r40 r41 r42 h2
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(2192230:ℚ)<=0:=by
   linear_combination 1278*n0+365*n3+150*p8+225*p9+250*p10+150*p11+250*p14+250*p15+25*p17+1*short41b+25*r42+253*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(5550610:ℚ)<=0:=by
   linear_combination 1507*n0+241*n1+150*p8+225*p9+250*p10+150*p11+250*p14+250*p15+25*p17+1*short63+25*r42+389*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(305262693883:ℚ)<=0:=by
   linear_combination 30716738*n0+12761127*n3+4069596*p8+6571734*p9+7343468*p10+4069596*p11+7156532*p14+7343468*p15+771734*p17+29*crossEven73.le+186936*r40+373872*r41+584798*r42+3590838*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(3328200:ℚ)<=0:=by
   linear_combination 1278*n0+112*n3+150*p8+225*p9+250*p10+150*p11+250*p14+250*p15+25*p17+1*short41b+25*r42+253*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(23706323310744:ℚ)<=0:=by
   linear_combination 5853793310*n0+375296498*n1+491149704*p8+736724556*p9+818582840*p10+491149704*p11+818582840*p14+818582840*p15+81858284*p17+781137*short63+3890*crossPlus73.le+81858284*r42+349201410*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(1304116066724:ℚ)<=0:=by
   linear_combination 153459868*n0+34955109*n3+17561985*p8+28834455*p9+32259748*p10+17561985*p11+31263157*p14+32259748*p15+3425293*p17+145*crossEven73.le+996591*r40+1993182*r41+2428702*r42+17954190*bad
  norm_num at impossible
 ·apply lt_of_not_ge
  intro bad
  have impossible:(11616797619492143:ℚ)<=0:=by
   linear_combination 1315230669028*n0+433901284989*n3+165417141912*p8+248125712868*p9+275695236520*p10+165417141912*p11+275695236520*p14+275695236520*p15+27569523652*p17+675006*cross3.le+520057*crossEven73.le+27569523652*r42+46141026960*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(121516992:ℚ)<=0:=by
   linear_combination 100962*n0+12896*n3+10332*p8+15498*p9+17220*p10+10332*p11+17220*p14+17220*p15+1722*p17+79*short41b+1722*r42+10120*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(248888215924300:ℚ)<=0:=by
   linear_combination 77182413572*n0+2316490736*n1+9302227030*n3+11970658050*p9+11378529800*p10+7854762500*p14+11378529800*p15+2844632450*p17+23711162*short41b+35550*crossFour68.le+1024744400*r42+58004400*h2+859190175*bad
  norm_num at impossible
 ·apply le_of_not_gt
  intro rev
  have bad:=rev.le
  have impossible:(3510269232:ℚ)<=0:=by
   linear_combination 3714322*n0+851264*n3+161554*p8+537076*p9+662250*p10+161554*p11+534738*p14+662250*p15+125174*p17+2649*short41b+56358*r42+5060*h2+119922*bad
  norm_num at impossible
 ·apply lt_of_not_ge
  intro rev
  have v2:6*x 6+x 23<=2*x 10+4*(x 17+x 15-x 19)+x 14-5*(524288+(x 18-x 19)/2)+4*((x 18-x 19)/2)+10*(x 4+x 5):=(add_le_add_right ((le_max_right (x 6) (x 23)).trans ((le_max_right (0:ℚ) _).trans (le_max_left _ (x 6+x 23-(x 15-2*x 19))))) (6*x 6)).trans rev
  have impossible:(14268961220:ℚ)<=0:=by
   linear_combination 282087846*n0+16169488*n1+28463420*p8+44352230*p9+50225200*p10+28463420*p11+36274900*p14+50225200*p15+5872970*p17+204361*short41b+3150070*r42+73000*h2+1730100*rowlow+6920400*v2
  norm_num at impossible
 ·right
  apply le_of_not_gt
  intro rev
  have bad2:=rev.le
  have impossible:(1524669136735113776:ℚ)<=0:=by
   linear_combination 537299983063668*n0+80281922238409*n3+12023530605956*p8+104020643581994*p9+83314607183180*p10+12023530605956*p11+62993507213180*p14+83314607183180*p15+17822769144306*p17+213327226*cross15.le+209831749*crossFour68.le+6957754360346*r42+704464798960*h2+6421467590520*bad2
  norm_num at impossible
end
theorem uCeK {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL372:12149*db+12146*(2*dt+du)<=(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash)
 (r0:14*db+13*(2*dt+du)<=3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash)
 (r1:yDegree x=1024)
 (r2:169*db+106*(2*dt+du)<=53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+63*(x 4+x 5)-212*x 6-3392+142*1)
 (r3:166*db+104*(2*dt+du)<=52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+92*(x 4+x 5)-208*x 6-3328+320*1+cash)
 (r4:46*db+33*(2*dt+du)<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL372 r0 r1 r2 r3 r4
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
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r1,r2]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r1,r2]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[base.hz,n0,p8,p9,p10,p11,p14,p15,p17,gate.wr72,fit.den,mv.dn,mv.tn,mv.un,r1,r2]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r1,r3,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,cover,addL372,r1,r2,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,dn,tn,un]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[cover,addL372,r1,r2,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,jn,jt,ln,gm,target,d4,price_nonneg,base.hz,gate.cross15,mv.un]
  ·have price_nonneg:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only [price_nonneg,base.hz,n0,n3,p8,p9,p10,p11,p14,p15,gate.short41b,fit.spread,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,cover,r0,r1,r2,lm,gn,target]
theorem uCeL {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL411:11601*db+7816*(2*dt+du)<=(3404)*(x 10/2)+(4412)*uDegree x+(-2458)*yDegree x+(-381)*(qDegree x-x 14)+(-4397)*qDegree x+(10005)*(x 4+x 5)+(-9382)*x 6+(4400)*(-4)+1000*(cash+2*(2*dt+du)))
 (addL83:10881*db+6802*(2*dt+du)<=(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4))
 (r5:41*db+26*(2*dt+du)<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=yDegree x)
 (r8:76*db+47*(2*dt+du)<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*db+62*(2*dt+du)<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r11:16*db+10*(2*dt+du)<=5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash)
 (r12:96*db+60*(2*dt+du)<=30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4))
 (l76:1272*db+883*(2*dt+du)<=(363)*(x 10/2)+(520)*uDegree x+(-263)*yDegree x+(-26)*(qDegree x-x 14)+(-514)*qDegree x+(1002)*(x 4+x 5)+(-999)*x 6+(515)*(-4)+(22)*(cash+2*(2*dt+du))):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL411 addL83 r5 r6 r7 r8 r9 r10 r11 r12 l76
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
 ·linarith only[n0,n1,n3,p8,p10,p11,p14,p15,p17,s,base.short39,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r12]
 ·linarith only[n1,n3,p8,p9,p10,p11,p14,p15,p17,s,base.short39,mv.dn,mv.tn,mv.un,r12]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r7,r8,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,cover,addL411,addL83,r7,r12,n0,n1,p8,p9,p10,p11,p14,p15,p17,dn,tn,un]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,cover,addL411,addL83,r7,r12,n0,n1,p8,p9,p10,p11,p14,p15,p17,dn,tn,un]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only [price_nonneg,bound,cover,addL83,r7,n0,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d1,d5,gate.wr72,mv.dn,mv.roof.ldet,mv.roof.lk,l76]
  ·linarith only[cover,addL83,r12,l76,n0,p8,p9,p10,p11,p14,p15,p17,jn,jt,gn,gm,gate.short41b,fit.range,mv.un,mv.sn,mv.ha]
theorem uCeM {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL118:8007*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL121:7976*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8))
 (addL449:196044*db+196041*(2*dt+du)<=(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash)
 (r5:41*db+26*(2*dt+du)<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1))
 (r6:45*db+28*(2*dt+du)<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1))
 (r7:64<=yDegree x)
 (r8:76*db+47*(2*dt+du)<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)))
 (r9:99*db+62*(2*dt+du)<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4))
 (r10:76*db+47*(2*dt+du)<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16)
 (r13:441*db+285*(2*dt+du)<=135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash)
 (m76:116577*db+77514*(2*dt+du)<=(34946)*(x 10/2)+(42568)*uDegree x+(-23215)*yDegree x+(-4117)*(qDegree x-x 14)+(-42562)*qDegree x+(100002)*(x 4+x 5)+(-95795)*x 6+(42563)*(-8)+(521)*(cash+2*(2*dt+du)))
 (q4831:paid4831 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold paid4831 qDegree uDegree yDegree at q4831
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13 m76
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
 ·linarith only[base.hz,n0,n1,p8,p10,p11,p14,p15,p17,gate.crossPlus73,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r9]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,r9]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,base.short39,mv.dn,mv.tn,mv.un,cover,r7,r13,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,base.hz,n0,n1,p8,p9,p10,p11,p14,p15,p17,fit.den,mv.dn,mv.tn,mv.un,mv.bn,cover,r7,r13,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL118,addL449,r13,m76,n0,n3,p8,p9,p10,p11,p14,p15,p17,dn,tn,un,d0,price_nonneg]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have wr : -3279745040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_right _ _
   have impossible:(160597057572373111376660954083268:ℚ)<=0:=by
    linear_combination 569502598929487325872446793671*n0+1102961165382193077128443204451*n3+138892136746242763370900532775*p8+806472754982941579163020564740*p9+849739896037660520431917656610*p10+848771270826074573000200905090*p14+849739896037660520431917656610*p15+43267141054718941268897091870*p17+91664054604396581201867209860*mv.dn+138892136746242763370900532775*mv.roof.ldet+389321123330119073334392941135*mv.roof.lk+143298059582224184606512996800*bound+64595042087432031203986671200*cover+310069122177795649068957500*addL118+757290854383990955262600*addL449+10912721214893517448469840*m76+5604721050663539609599984322471*jn+513852591120024972975484000000*ln+2260728166835965489690360000000*gm+753088539388388615310360*target+542120472144751865327*d5+16832990497218277055305188080*q4831+753088539388388615310360*wr
   norm_num at impossible
  ·linarith only[cover,addL118,addL121,r13,n0,n3,p8,p9,p10,p11,p14,p15,p17,jn,jt,gn,gm,gate.short41b,mv.un,mv.sn,mv.ha]
theorem uCeN {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL485:5441*db+5438*(2*dt+du)<=(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash)
 (r14:16*db+16*(2*dt+du)<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash)
 (r15:256<=yDegree x)
 (r16:83*db+52*(2*dt+du)<=26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2))
 (r17:182*db+114*(2*dt+du)<=57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2))
 (r18:62*db+40*(2*dt+du)<=19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL485 r14 r15 r16 r17 r18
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
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r15,r16]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r15,r16]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,gate.wr72,mv.dn,mv.tn,mv.un,r15,r16]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n3,p8,p9,p10,p11,p14,p15,p17,base.short39,mv.dn,mv.tn,mv.un,cover,r14,r15,r16,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n3,p8,p9,p10,p11,p14,p15,p17,odd,base.short39,mv.dn,mv.tn,mv.un,cover,r14,r16,d0]
 ·intro j l g jn jt jm ln lm gn gm target w77
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have impossible:(209883019299075931347130324336:ℚ)<=0:=by
    linear_combination 10411604567615323721595761382*n0+12611062955418497465614895644*n3+1539972295312268687058690800*p8+13543601735855861166844331580*p9+14301343079316324784179950000*p10+14291812446341723747642550000*p14+14301343079316324784179950000*p15+757741343460463617335618420*p17+1539972295312268687058690800*mv.roof.ldet+7328685900562740420353985520*mv.roof.lk+1237620767701763173213800000*bound+1237620767701763173213800000*cover+1361518996371576648200000*addL485+6347482511975534564092135420*r15+842468348794646008826500240*r16+10435428583124126754215680*r17+102525983085716775705986036902*jn+24102425867213561879258740000*ln+54121725860714632084184800000*gm+6657599940422503898*d3+2926614321621247305*d11+5610920312195662480802*w77.uCeN12
   norm_num at impossible
  ·have price_nonneg:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only [price_nonneg,n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,mv.bn,r15,r16,lm,gn,target]
theorem uCeO {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL183:7988*db+5005*(2*dt+du)<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (addL192:7988*db+5005*(2*dt+du)<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3))
 (r19:512<=yDegree x)
 (r20:67*db+42*(2*dt+du)<=21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3))
 (r21:265*db+166*(2*dt+du)<=83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3))
 (r22:39*db+39*(2*dt+du)<=7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL183 addL192 r19 r20 r21 r22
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
 ·linarith only[base.hz,n0,n1,p8,p10,p11,p14,p15,p17,gate.crossFour73,fit.den,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r19,r21]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour73,mv.dn,mv.tn,mv.un,r19,r21]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL192,r19,r21,r22,n0,n3,p8,p9,p10,p11,p14,p15,p17,dn,tn,un,d0,price_nonneg]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r19,r20,r22,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r19,r21,r22,d0]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[bound,cover,r19,r21,r22,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,jn,ln,gm,target,d3,price_nonneg,mv.un,mv.sn,mv.ha]
  ·linarith only[n0,n1,p8,p9,p10,p11,p14,p15,p17,odd,gate.wr72,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r20,jn]
theorem uCeP {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL228:7978*db+5005*(2*dt+du)<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4))
 (addL556:12138*db+12137*(2*dt+du)<=(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash)
 (r23:16*db+16*(2*dt+du)<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash)
 (r24:2048<=yDegree x)
 (r25:51*db+32*(2*dt+du)<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4))
 (r26:1470*db+922*(2*dt+du)<=461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4))
 (r27:78*db+53*(2*dt+du)<=23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL228 addL556 r23 r24 r25 r26 r27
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
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r24,r25]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r24,r25]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL228,addL556,r24,r26,n0,n1,p8,p9,p10,p11,p14,p15,p17,dn,tn,un,d0,price_nonneg]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r23,r24,r25,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,cover,r24,r26,r27,d0]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only[cover,addL556,r24,r25,n0,n3,p8,p9,p10,p11,p14,p15,p17,jn,jt,ln,gm,target,d0,d1,price_nonneg,base.hz,gate.cross15,mv.un]
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.bn,mv.roof.lk,r24,r25,jn]
theorem uCeQ {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (r28:2048<=yDegree x)
 (r29:51*db+32*(2*dt+du)<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1))
 (r30:41*db+26*(2*dt+du)<=13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1))
 (r31:22322*db+14000*(2*dt+du)<=7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1))
 (r32:46*db+33*(2*dt+du)<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash)
 (q76:126*db+125*(2*dt+du)<=(21)*(x 10/2)+(104)*uDegree x+(-99)*yDegree x+(20)*(qDegree x-x 14)+(-99)*qDegree x+(102)*(x 4+x 5)+(-99)*x 6+(100)*(-128)+(100)*1+(11)*(cash+2*(2*dt+du))):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at r28 r29 r30 r31 r32 q76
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
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r28,r29]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossPlus73,mv.dn,mv.tn,mv.un,r28,r29]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r28,r29,r31]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r28,r29,r31,r32,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r28,r29,r31,r32,d0]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   linarith only [price_nonneg,bound,cover,r28,r29,r31,n0,n1,p8,p9,p10,p14,p15,p17,jn,ln,gm,target,d3,mv.dn,mv.roof.ldet,mv.roof.lbs,q76]
  ·linarith only[cover,r28,r29,r31,q76,n0,p8,p9,p10,p11,p14,p15,p17,jn,jt,gn,gm,base.hz,gate.cross15,mv.un,mv.sn,mv.ha]
theorem uCeR {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL299:7948*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (addL302:7948*db+5006*(2*dt+du)<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16))
 (r33:22*db+14*(2*dt+du)<=7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r34:22*db+14*(2*dt+du)<=7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1))
 (r35:4096<=yDegree x)
 (r36:35*db+22*(2*dt+du)<=11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16))
 (r37:35*db+22*(2*dt+du)<=11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16))
 (r38:484*db+304*(2*dt+du)<=152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16))
 (r39:46*db+33*(2*dt+du)<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash)
 (r76:4232*db+4231*(2*dt+du)<=(762)*(x 10/2)+(3469)*uDegree x+(-4224)*yDegree x+(761)*(qDegree x-x 14)+(-3464)*qDegree x+(10002)*(x 4+x 5)+(-3459)*x 6+(3464)*(-16)+(652)*(cash+2*(2*dt+du)))
 (q6921:paid6921 x db (2*dt+du) cash):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold paid6921 qDegree uDegree yDegree at q6921
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL299 addL302 r33 r34 r35 r36 r37 r38 r39 r76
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
 ·linarith only[bound,addL299,addL302,r35,r38,n0,p8,p10,p11,p14,p15,p17,base.hz,gate.crossEven73,fit.den,mv.un,mv.sn,mv.ha]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.cross3,mv.dn,mv.tn,mv.un,r33,r35]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r35,r36,r37,r39,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,cover,r35,r36,r39,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL299,r35,r37,r38,r76,n0,p8,p9,p10,p11,p14,p15,p17,dn,tn,un,d0,price_nonneg]
 ·intro j l g jn jt jm ln lm gn gm target _w77
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   have price_nonneg:0<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_left _ _
   have wr : -3279745040+11110*(x 1)+4642*back-255310*(x 4)-186901*(x 5)-32751*(x 6)-415800*db+318472*dt-15752*du+371360*ix-38236*j<=whn (x 1) (x 4) (x 5) (x 6) db dt du ix back j:=le_max_right _ _
   have impossible:(119641840981130548480281939200:ℚ)<=0:=by
    linear_combination 40436833303196123516486775*n0+158515385493928873042409775*n3+17960516407495200508750000*p8+64051952783312844317000000*p9+66737628335590237327500000*p10+66662334579033464837500000*p14+66737628335590237327500000*p15+2685675552277393010500000*p17+2688485262324500191410000*mv.dn+17960516407495200508750000*mv.roof.ldet+24948886304219537002750000*mv.roof.lk+14343112100595186282000000*bound+4781037366865062094000000*cover+24364855778527803000000*addL299+176550362171402987581000000*r35+463768510512334363994036775*jn+68145050284242149211400000*ln+219446834796679442128000000*gm+56110897009278825406*target+42839616070442675*d5+2199189221189081000000*q6921+51622599556288656406*price_nonneg+4488297452990169000*wr
   norm_num at impossible
  ·linarith only[cover,addL299,r35,r76,n0,n3,p8,p9,p10,p11,p14,p15,p17,jn,jt,gn,gm,gate.short41b,mv.un,mv.sn,mv.ha]
theorem uCeS {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (cover:cash<=back)
 (addL664:15061*db+10686*(2*dt+du)<=(4245)*(x 10/2)+(6441)*uDegree x+(-3179)*yDegree x+(-130)*(qDegree x-x 14)+(-6426)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(6429)*(-2)+1094*(cash+2*(2*dt+du)))
 (r40:32<=yDegree x)
 (r41:0<=7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14)
 (r42:64*db+40*(2*dt+du)<=20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40):Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 have base:=mv.core
 simp only[qDegree,uDegree,yDegree] at addL664 r40 r41 r42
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
 ·linarith only[base.hz,n0,n1,n3,p8,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,mv.sn,mv.ha,r42]
 ·linarith only[base.hz,n1,n3,p8,p9,p10,p11,p14,p15,p17,gate.crossFour68,mv.dn,mv.tn,mv.un,r42]
 ·intro dn tn un inz;apply or_iff_not_imp_left.mpr;intro d0;push Not at d0;refine ⟨?_,?_,?_⟩
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,r42]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only [price_nonneg,n0,n1,n3,p8,p9,p10,p11,p14,p15,p17,mv.dn,mv.tn,mv.un,mv.bn,r42,d0]
  ·have price_nonneg:0<=wgu (x 1) (x 4) (x 5) (x 6) back:=le_max_left _ _
   linarith only[cover,addL664,r40,r41,r42,n0,n1,p8,p9,p10,p11,p14,p15,p17,dn,tn,un,d0,price_nonneg]
 ·intro j l g jn jt jm ln lm gn gm target w77
  try simp only[add_zero] at target ⊢
  constructor
  ·by_contra! h
   obtain ⟨d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11⟩:=h
   rcases (or_comm.mp w77.uCeS41) with g2h41 | g2h41
   ·have impossible:(30671700118697944248:ℚ)<=0:=by
     linear_combination 9719807541419048*base.hz+208128476*gate.g77.uCeS38+2972571892*g2h41+17923030073085348*jt+133961924884872*mv.bn+154702065435541184*mv.dn+3349106830416667*mv.ha+3349106830416667*mv.sn+170229968281677608*mv.tn+94210462588552296*mv.un+125353391182278864*n0+6525055309345404*n3+22079009206543400*p10+13247405523926040*p11+22079009206543400*p14+22079009206543400*p15+2207900920654340*p17+13247405523926040*p8+26241808996891441*p9+2207900920654340*r42
    norm_num at impossible
   rcases (or_comm.mp w77.uCeS42) with g2h42 | g2h42
   ·have impossible:(21399452143744426207058900961736092160:ℚ)<=0:=by
     linear_combination 43880440002825127710132251856800*addL664+155863337392475612282315593474118400*bound+48005201363090689714884683531339200*cover+159428974330006690864020953*d1+245499452332270344658492259*d5+13626185535862039209799630470*w77.uCeS36+7251220379327962917439382400*g2h42+2290573497860901328827582070016000000*gm+4835143003938113865389553723793311430*jn+790135738477637171638085730456800000*ln+85196760777011600004769455711349400*mv.dn+298836650049936179576057690621491280*mv.hb+356612894142270729983754454318571680*mv.roof.ldet+298836650049936179576057690621491280*mv.sn+727227926768896788145614024680845390*n0+292300274586974527698123368106629520*p10+590412897376864092666963876572483600*p14+591136924636910707274181058728120800*p15+46487095852878140228827550401017880*p17+356612894142270729983754454318571680*p8+544649828784032567045353508327102920*p9+789847920050852298782380533422400*r41+44666057592760897428857061948960680*r42
    norm_num at impossible
   rcases (or_comm.mp w77.uCeS43) with g2h43 | g2h43
   ·have impossible:(351898082185094926118959154779721280:ℚ)<=0:=by
     linear_combination 294452677387571463239493516000*addL664+1045896000651096831993750251571200*bound+322131229062003180784005906504000*cover+1039677586729579563312969*d1+1662163651802618101002907*d5+9128493538400907717428080710*w77.uCeS34+45285221497283534641369600*g2h43+15410720358974932750265054259200000*gm+32333836388442649204556830007959590*jn+5357898649968466567151171132960000*ln+504435192580689186571095435107800*mv.dn+802961498043227846422703820110400*mv.ha+3950953900574697320638878517494400*mv.hb+4753915398617925167061582337604800*mv.sn+5006868867183337752665508277842670*n0+2383528258149871536765864825200640*p11+3946095431397802391495426874480400*p14+3950953900574697320638878517494400*p15+310366632139196043516723592520440*p17+2383528258149871536765864825200640*p8+2837625770392273430699451104863560*p9+5300148192976286338310883288000*r41+298146846027611827792284611606440*r42
    norm_num at impossible
   rcases (or_comm.mp w77.uCeS44) with g2h44 | g2h44
   ·have impossible:(44971769896075695128530660464591612801600:ℚ)<=0:=by
     linear_combination 132001931750741086034345360801922400*addL664+144410113335310748121573824717303105600*cover+457077850506777189573838396637*d1+716720867793454978757307852151*d5+4354888240168942871293600661109150*w77.uCeS34+36401629165863852273415575078400*g2h44+519049528500110335938187618201600*gate.crossFour68+4952065973419974324625756862972928000000*gm+13227629338770004615252567240329344692990*jn+1151162324991949210848135836019530400000*ln+2273044479334380520474333523535252758200*mv.dn+1537690518092482782876569033108538908800*mv.ha+50178594118219666616488349802021478400*mv.ht+1537690518092482782876569033108538908800*mv.sn+3247759576384719081008117766474348400230*n0+1871339595122267674984758970283404883200*p10+1128611842070393212776366578045327515520*p11+1869161563248380447065192271830173163600*p14+1871339595122267674984758970283404883200*p15+149150403650951019992093019457587317720*p17+1128611842070393212776366578045327515520*p8+234677267497053538732585267519300135080*p9+2376034771513339548618216494434603200*r41+143672323483295264921667686984307538120*r42
    norm_num at impossible
   rcases (or_comm.mp w77.uCeS45) with g2h45 | g2h45
   ·have impossible:(97070498501611561345339956112:ℚ)<=0:=by
     linear_combination 526515860759532628378480*addL664+2094386262471474477950626080*bound+576008351670928695446057120*cover+4905326924712491777*d5+163211885183629349073*w77.uCeS36+98746681662229144800*g2h45+28585810516154766330942400000*gm+55339542343697453369646613961*jn+10137176729966245125727120000*ln+3510298360988684799171625012*mv.hb+4319959725438377658214212392*mv.roof.ldet+3510298360988684799171625012*mv.sn+8978264246330133790984698841*n0+3880344783389883689808959888*n1+7473394210231097324037344*odd+3673443534250272197076419140*p10+7182527777746655805203836576*p14+7183741895238956996248044152*p15+568363929432386405273704264*p17+4319959725438377658214212392*p8+6615377965806570590974339888*p9+24424073914133781958887328*r41+539040127000634703871960000*r42
    norm_num at impossible
   rcases (or_comm.mp w77.uCeS46) with g2h46 | g2h46
   ·have impossible:(578026588651377955469613642357633360:ℚ)<=0:=by
     linear_combination 9822573813465396954539660800580*addL664+10745895751931144268266388915834520*cover+135284137767777585922904960*d0+35361265728475429036342778882088*fit.volume+1079543261014705037880857806928*w77.uCeS34+50843726021320066681300700240*g2h46+813680869635644395323302636060*gate.crossFour68+2017032378265393679072903608637440000*gn+1614072340541581486292273496150272000*lm+12787516675299447985254265004945800*mv.bn+620178692062377874477959704433918644*mv.dn+470741420570315657645364262475311208*mv.ha+432464254776229142187971303625108650*mv.hb+23400934588270771817158775690565727*mv.hm+78661784391156286273484959038464440*mv.ht+926606609934815571650494341790985585*mv.sn+689993830469669206939697563968385960*mv.un+85993880690100902378991877221225600*n0+236739659752494281250359979622458555*p11+432425946738356627139848598947986388*p14+432464254776229142187971303625108650*p15+40384618597069770816092000188261882*p17+236739659752494281250359979622458555*p8+40083065580996383129587632601684076*r42
    norm_num at impossible
   have impossible:(254891539031910984381252116963480:ℚ)<=0:=by
    linear_combination 6773369189582020621073644960*addL664+24059089127611813842362354586320*bound+7410065893402730559454567586240*cover+20371501377194220288810*d1+208140002431592620630869531*w77.uCeS34+9434339509943887463164920*g2h45+72331876966652421304523480*g2h46+360305684563579720098030600320000*gm+728854364814188266643322887222250*jn+303521466569826720066315117744000*lm+47951668454164349509122415862800*mv.roof.lk+437853029942487239440222233510*n1+5037079953709633617090906981629*n3+88685789567015406523260492543300*p10+5557833530386503312161120041420*p11+88574028975387303183012777401460*p14+88685789567015406523260492543300*p15+6919541972399314218612107917090*p17+5557833530386503312161120041420*p8+81766247594616092304648384626210*p9+121920645412476371179325609280*r41+6638447151031660362837551651250*r42
   norm_num at impossible
  ·linarith only[n0,n3,p8,p9,p10,p11,p14,p15,p17,gate.short41b,mv.dn,mv.tn,mv.un,mv.sn,mv.hm,mv.floor71,r42,jn]
theorem uBSD {x:ℕ->ℚ} {z:ℚ}
 (base:weY x z) (gate:StableGuard63 x z)
 {cash:ℚ} (pay:LongPlus x z 0 0 0 cash):wdA x z:=by
 rcases pay with ⟨addL372,r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨book,addL411,addL83,r11,r12,_⟩|⟨_,addL118,addL121,addL449,r13,_⟩⟩⟩|⟨addL485,r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨addL183,addL192,⟨r19,r20,r21⟩,r22⟩|⟨six,addL228,addL556,r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨⟨r28,r29,r30,r31,_⟩,r32⟩|⟨_,addL299,addL302,r33,r34,⟨⟨r35,r36,r37,r38,_⟩,r39⟩⟩|⟨addL664,book,r40,r41,r42,h2⟩
 ·exact uCdq base gate (cash:=cash) addL372 r0 r1 r2 r3 r4
 ·exact uCdr base gate addL83 r6 r12 book
 ·exact uCds base gate (cash:=cash) addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13
 ·exact uCdt base gate (cash:=cash) addL485 r14 r15 r16 r17 r18
 ·exact uCdu base gate (cash:=cash) addL183 addL192 r19 r20 r21 r22
 ·exact uCdv base gate (cash:=cash) addL228 addL556 r23 r24 r25 r26 r27 six
 ·exact uCdw base gate (cash:=cash) r28 r29 r30 r31 r32
 ·exact uCdx base gate (cash:=cash) addL299 addL302 r33 r34 r35 r36 r37 r38 r39
 ·exact uCdy base gate r40 r41 r42 h2 book
theorem uBSH {x:ℕ->ℚ} {z ee db dt du ix sl back:ℚ}
 (gate:StableGuard63 x z) (fit:wdA x z)
 (mv:wfa x z ee db dt du ix sl back) (bound:du<=db)
 {cash:ℚ} (pay:LongPlus77 x z db (2*dt+du) dt cash) (cover:cash<=back):
 Price72 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 rcases pay with ⟨addL372,r0,⟨⟨r1,r2,r3⟩,r4⟩⟩|⟨r5,r6,⟨⟨r7,r8,r9,r10⟩,⟨_,addL411,addL83,r11,r12,l76⟩|⟨q4831,addL118,addL121,addL449,r13,m76⟩⟩⟩|⟨addL485,r14,⟨⟨r15,r16,r17⟩,r18⟩⟩|⟨addL183,addL192,⟨r19,r20,r21⟩,r22⟩|⟨_,addL228,addL556,r23,⟨⟨r24,r25,r26⟩,r27⟩⟩|⟨⟨r28,r29,r30,r31,q76⟩,r32⟩|⟨q6921,addL299,addL302,r33,r34,⟨⟨r35,r36,r37,r38,r76⟩,r39⟩⟩|⟨addL664,_,r40,r41,r42,_⟩
 ·exact uCeK gate fit mv bound cover addL372 r0 r1 r2 r3 r4
 ·exact uCeL gate fit mv bound cover addL411 addL83 r5 r6 r7 r8 r9 r10 r11 r12 l76
 ·exact uCeM gate fit mv bound cover addL118 addL121 addL449 r5 r6 r7 r8 r9 r10 r13 m76 q4831
 ·exact uCeN gate fit mv bound cover addL485 r14 r15 r16 r17 r18
 ·exact uCeO gate fit mv bound cover addL183 addL192 r19 r20 r21 r22
 ·exact uCeP gate fit mv bound cover addL228 addL556 r23 r24 r25 r26 r27
 ·exact uCeQ gate fit mv bound cover r28 r29 r30 r31 r32 q76
 ·exact uCeR gate fit mv bound cover addL299 addL302 r33 r34 r35 r36 r37 r38 r39 r76 q6921
 ·exact uCeS gate fit mv bound cover addL664 r40 r41 r42
end ProximityPrize.SubmissionBinaryLower.T60
