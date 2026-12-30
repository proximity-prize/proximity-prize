import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
section ProofsAuxCaps70
namespace ProximityPrize.SubmissionBinaryLower.ube
def u7d (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (32255<=degY /\ 0<=7115904*(nLow-nOne)+3557952*nOne-3368640*nThree+1495120*(degK/2)+1288880*degU-2784000*degY
   -463920*(524288+zDen-degR)+145859*(zDen+degY/4)-1092444*(524288+zDen)+571187*zDen
   +111186*(-16)+103096*(2*zDen+degY/4)+28201*(6*zDen+3*degY/2)) \/
 (∃ joint:ℚ, joint<=degY /\ 320*joint<=2097152+133*degY /\ 6600<=degY /\ ((17248<=degY /\ 576*joint<=2097152+265*degY) \/ 4096*joint<=2097152+2131*degY) /\ 0<=1484949120*(nLow-nOne)+774731456*nOne-733509312*nThree+261316896*(degK/2)+344888736*degU-606205632*degY
   -20892960*(524288+zDen-degR)+147444129*(zDen+degY/4)-345570684*(524288+zDen)+84253788*zDen
   +23202330*(-16)+0*(2*zDen+degY/4)+21063447*(6*zDen+3*degY/2)+469936704*joint /\ 0<=11042778240*(nLow-nOne)+9240748160*nOne-8749038912*nThree+3007137696*(degK/2)+4223508000*degU-4374519456*degY
   -304092576*(524288+zDen-degR)+1884740445*(zDen+degY/4)-4084132236*(524288+zDen)+1076994540*zDen
   +213287154*(-16)+0*(2*zDen+degY/4)+269248635*(6*zDen+3*degY/2)+6486560800*joint)
inductive DirectCaps70 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32<=degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne<=24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:u7d degR zDen degK degU degY nLow nOne nThree):DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32<=degY)
   (row:171966464+244*zDen+134*degY+640*nThree<=118*degK+304*degU+152*degR+640*nLow):DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65
end ProximityPrize.SubmissionBinaryLower.ube
end ProofsAuxCaps70
section ProofsLLBill69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uBSF (x:ℕ->ℚ) (z db dp dt cash:ℚ) : Prop :=
  yDegree x=1024 /\
  169*db+106*dp<=53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+
    63*(x 4+x 5)-212*x 6-3392+142*1 /\
  166*db+104*dp<=52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+
    92*(x 4+x 5)-208*x 6-3328+320*1+cash
def uBSI (x:ℕ->ℚ) (db dp:ℚ):Prop :=
 64<=yDegree x /\
 76*db+47*dp<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)) /\
 99*db+62*dp<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4) /\
 76*db+47*dp<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16
def uBSA (x:ℕ->ℚ) (db dp:ℚ):Prop :=
 256<=yDegree x /\
 83*db+52*dp<=26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2) /\
 182*db+114*dp<=57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2)
def uBSE (x:ℕ->ℚ) (db dp:ℚ):Prop :=
 512<=yDegree x /\
 67*db+42*dp<=21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3) /\
 265*db+166*dp<=83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3)
def uBSC (x:ℕ->ℚ) (db dp:ℚ):Prop :=
 2048<=yDegree x /\
 51*db+32*dp<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4) /\
 1470*db+922*dp<=461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4)
def uBSJ (x:ℕ->ℚ) (db dp cash:ℚ):Prop :=
 2048<=yDegree x /\
 51*db+32*dp<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1) /\
 41*db+26*dp<=13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1) /\
 22322*db+14000*dp<=7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1) /\
 126*db+125*dp<=(21)*(x 10/2)+(104)*uDegree x+(-99)*yDegree x+(20)*(qDegree x-x 14)+(-99)*qDegree x+(102)*(x 4+x 5)+(-99)*x 6+(100)*(-128)+(100)*1+(11)*(cash+2*dp)
def uBSB (x:ℕ->ℚ) (db dp cash:ℚ):Prop :=
 4096<=yDegree x /\
 35*db+22*dp<=11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16) /\
 35*db+22*dp<=11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16) /\
 484*db+304*dp<=152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16) /\
 4232*db+4231*dp<=(762)*(x 10/2)+(3469)*uDegree x+(-4224)*yDegree x+(761)*(qDegree x-x 14)+(-3464)*qDegree x+(10002)*(x 4+x 5)+(-3459)*x 6+(3464)*(-16)+(652)*(cash+2*dp) /\
 1733*db+1423*dp<=(423)*(x 10/2)+(1000)*uDegree x+(-1392)*yDegree x+(113)*(qDegree x-x 14)+(-1000)*qDegree x+(3151)*(x 4+x 5)+(-2846)*x 6+(1000)*(-16)+(97)*(cash+2*dp)
def uBSG (x:ℕ->ℚ) (db dp:ℚ):Prop :=
 32<=yDegree x /\
 0<=7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14 /\
 64*db+40*dp<=20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40 /\
 0<=39*(x 10/2)+39*uDegree x-77*yDegree x-7*(qDegree x-x 14)-36*qDegree x+100*(x 4+x 5)-100*x 6-78+65*x 5
def uwU (x:ℕ->ℚ) (z db dp dt cash:ℚ) : Prop :=
 (12149*db+12146*dp<=(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash /\ 14*db+13*dp<=3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash /\ (uBSF x z db dp dt cash /\ 46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash)) \/
 (41*db+26*dp<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1) /\ 45*db+28*dp<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1) /\ (uBSI x db dp /\ ((11601*db+7816*dp<=(3404)*(x 10/2)+(4412)*uDegree x+(-2458)*yDegree x+(-381)*(qDegree x-x 14)+(-4397)*qDegree x+(10005)*(x 4+x 5)+(-9382)*x 6+(4400)*(-4)+1000*(cash+2*dp) /\ 192*db+120*dp<=(60)*(x 10/2)+(60)*uDegree x+(-29)*yDegree x+(-12)*(qDegree x-x 14)+(-58)*qDegree x+(72)*(x 4+x 5)+(-240)*x 6+(60)*(-4) /\ 10881*db+6802*dp<=(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4) /\ 16*db+10*dp<=5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash /\ 96*db+60*dp<=30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4) /\ 1272*db+883*dp<=(363)*(x 10/2)+(520)*uDegree x+(-263)*yDegree x+(-26)*(qDegree x-x 14)+(-514)*qDegree x+(1002)*(x 4+x 5)+(-999)*x 6+(515)*(-4)+(22)*(cash+2*dp)) \/ 69*db+45*dp<=(21)*(x 10/2)+(24)*uDegree x+(-14)*yDegree x+(-3)*(qDegree x-x 14)+(-24)*qDegree x+(24)*(x 4+x 5)+(-49)*x 6+(24)*(-8)+(1)*(cash+2*dp) /\ 8007*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8) /\ 7976*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8) /\ 196044*db+196041*dp<=(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash /\ 441*db+285*dp<=135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash /\ 116577*db+77514*dp<=(34946)*(x 10/2)+(42568)*uDegree x+(-23215)*yDegree x+(-4117)*(qDegree x-x 14)+(-42562)*qDegree x+(100002)*(x 4+x 5)+(-25000)*x 5+(-95795)*x 6+(42563)*(-8)+(521)*(cash+2*dp)))) \/
 (1180*db+835*dp<=(335)*(x 10/2)+(500)*uDegree x+(-828)*yDegree x+(-10)*(qDegree x-x 14)+(-500)*qDegree x+(654)*(x 4+x 5)+(-1668)*x 6+(500)*(-16)+(1252)*((yDegree x+44)/2)+(32)*(cash+2*dp) /\ 61*db+44*dp<=(17)*(x 10/2)+(27)*uDegree x+(-8)*yDegree x+(-27)*qDegree x+(75)*(x 4+x 5)+(-9)*x 6+(27)*(-16)+(14)*(((yDegree x)+44)/2)+(2)*cash /\ 5441*db+5438*dp<=(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash /\ 16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash /\ (uBSA x db dp /\ (62*db+40*dp<=19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash))) \/
 (7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3) /\ 7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3) /\ uBSE x db dp /\ (39*db+39*dp<=7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash)) \/
 (7978*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4) /\ 38*db+24*dp<=(12)*(x 10/2)+(12)*uDegree x+(-24)*yDegree x+(-2)*(qDegree x-x 14)+(-12)*qDegree x+(14)*(x 4+x 5)+(-40)*x 6+(12)*(-64)+(33)*((yDegree x)/4) /\ 12138*db+12137*dp<=(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash /\ 16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash /\ (uBSC x db dp /\ (78*db+53*dp<=23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash))) \/
 (uBSJ x db dp cash /\ 46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash) \/
 (76*db+53*dp<=(22)*(x 10/2)+(31)*uDegree x+(-45)*yDegree x+(-1)*(qDegree x-x 14)+(-31)*qDegree x+(65)*(x 4+x 5)+(-60)*x 6+(31)*(-16)+(2)*cash /\ 7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16) /\ 7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16) /\ 22*db+14*dp<=7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1) /\ 22*db+14*dp<=7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1) /\ (uBSB x db dp cash /\ 46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash)) \/
 144*db+90*dp<=(45)*(x 10/2)+(45)*uDegree x+(-36)*yDegree x+(-9)*(qDegree x-x 14)+(-45)*qDegree x+(119)*(x 4+x 5)+(-125)*x 6+(45)*(-2) /\ 27*db+18*dp<=(8)*(x 10/2)+(10)*uDegree x+(-5)*yDegree x+(-1)*(qDegree x-x 14)+(-10)*qDegree x+(18)*(x 4+x 5)+(-14)*x 6+(10)*(-2)+(1)*(cash+2*dp) /\ 15061*db+10686*dp<=(4245)*(x 10/2)+(6441)*uDegree x+(-3179)*yDegree x+(-130)*(qDegree x-x 14)+(-6426)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(6429)*(-2)+1094*(cash+2*dp) /\ uBSG x db dp
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLLBill69
section ProofsOrderBills69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
def e8JointBudget (x:ℕ->ℚ):ℚ :=
 x 10+x 14-qDegree x-(4*x 6-2*x 5-3*x 4)
def e8JointRate (x:ℕ->ℚ) (z:ℚ):ℚ :=
 2*(31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+
     67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*(x 8-z)+7118*((x 18-x 19)/2+yDegree x/4)+
     2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+1636*x 9)+
 3*(10009*(x 4+x 5)-6585*x 5-9998*x 6+5827*(x 10/2)+2478*uDegree x+4881*yDegree x-
     4177*(qDegree x-x 14)-801*qDegree x+67*(x 8-z)+1265*((x 18-x 19)/2+yDegree x/4))
def e8Joint (x:ℕ->ℚ) (z:ℚ):Prop :=
 0<=e8JointRate x z+5922*(x 8-z)+802*e8JointBudget x /\
 0<=e8JointRate x z+4300*(x 8-z)+802*e8JointBudget x+3244*x 20
def F2Axis76 (x:ℕ->ℚ) (j:ℚ):Prop :=
  63*yDegree x<=4194304+268*((x 18-x 19)/2) \/
  128*j<=4194304+65*yDegree x+12*((x 18-x 19)/2)
def F2Step76 (x:ℕ->ℚ) (j:ℚ):Prop :=
  301*yDegree x<=20971520+236*((x 18-x 19)/2) \/
  2560*j<=20971520+1923*yDegree x+52*((x 18-x 19)/2)
def F2ShortSurface76 (x:ℕ->ℚ) (z j:ℚ):Prop :=
  (0<=6*(x 10/2)+3*uDegree x+1*yDegree x-2*(qDegree x-x 14)-4*qDegree x+12*(x 4+x 5)-1*x 5-11*x 6+1*(x 8-z)+1*(((x 18-x 19)/2)+yDegree x/4)+2*j) /\
  (0<=(162000009)*(x 4+x 5)+(30548997)*(x 5)+(-149454771)*(x 6)+(72998221)*(x 10/2)+(54000008)*(uDegree x)+(18998218)*(yDegree x)+(-16003566)*(qDegree x-x 14)+(-72998215)*(qDegree x)+(13008915)*(x 8-z)+(72998217)*(0)+(16003566)*((x 18-x 19)/2+yDegree x/4)+(45016047)*j) /\
  (0<=(20)*(x 4+x 5)+(-12)*x 5+(-9)*x 6+(4)*(x 10/2)+(3)*uDegree x+(1)*yDegree x+(-1)*(qDegree x-x 14)+(-4)*qDegree x+(1)*(((x 18-x 19)/2)+yDegree x/4)+(3)*j+(1)*(x 8-z))
def e8GlobalPrice (x:ℕ->ℚ) (z:ℚ):Prop :=
  0≤x 22 /\ 0<=61*(x 10/2)+28*uDegree x-29*yDegree x-42*(qDegree x-x 14)-11*qDegree x+
    127*(x 4+x 5)-24*x 5-122*x 6+(x 8-z)+13*((x 18-x 19)/2+yDegree x/4)+
    14*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+22*x 20+24*x 22+8*x 24
def e8SharedPrice (x:ℕ->ℚ) (z:ℚ):Prop :=
  ∃ cr mk pu ou j8 m3:ℚ,
    0<=mk /\ cr<=x 20 /\ cr<=j8 /\ j8<=yDegree x /\
    96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2) /\
    4*mk+2*pu<=x 8-z /\ mk+2*pu+3*ou<=e8JointBudget x /\
    mk<=x 22 /\ pu<=x 24 /\ ou<=x 25 /\
    0<=(127)*(x 4+x 5)+(-22)*x 5+(-142)*x 6+(63)*(x 10/2)+(32)*uDegree x+(-21)*yDegree x+(-45)*(qDegree x-x 14)+(-13)*qDegree x+(8)*(x 8-z)+(13)*0+(13)*((x 18-x 19)/2+yDegree x/4)+(23)*j8+(1)*cr+(7)*mk+(13)*pu+(2)*x 9 /\
    0<=(127)*(x 4+x 5)+(-18)*x 5+(-132)*x 6+(61)*(x 10/2)+(31)*uDegree x+(-26)*yDegree x+(-44)*(qDegree x-x 14)+(-12)*qDegree x+(5)*(x 8-z)+(12)*0+(14)*((x 18-x 19)/2+yDegree x/4)+(22)*j8+(13)*cr+(7)*mk+(6)*pu+(6)*ou+(1)*x 9 /\
    0<=(2405928125)*(x 4+x 5)+(-153185516)*x 5+(-2199133944)*x 6+(1130744506)*(x 10/2)+(596444673)*uDegree x+(-163895825)*yDegree x+(-843997431)*(qDegree x-x 14)+(-221549490)*qDegree x+(85480000)*(x 8-z)+(221549490)*0+(264120438)*((x 18-x 19)/2+yDegree x/4)+(373373934)*cr+(153185516)*mk+(199762774)*pu+(187600720)*ou+(29009481)*x 9 /\
    0<=200004*(x 4+x 5)+(-118455)*(x 5)+(-96182)*(x 6)+48288*(x 10/2)+25259*(uDegree x)+(-8002)*(yDegree x)+(-31449)*(qDegree x-x 14)+(-11966)*(qDegree x)+7097*(x 8)+(-7097)*z+11967*0+7307*((x 18-x 19)/2+yDegree x/4) /\
    0<=200004*(x 4+x 5)+(-156596)*(x 5)+(-41894)*(x 6)+21987*(x 10/2)+11868*(uDegree x)+(-3352)*(yDegree x)+(-16142)*(qDegree x-x 14)+(-4478)*(qDegree x)+1170*(x 8)+(-1170)*z+4479*0+5150*((x 18-x 19)/2+yDegree x/4)+7602*cr+3872*mk+3886*pu+6199*ou /\
    0<=400004*(x 4+x 5)+(-275064)*(x 5)+(-70708)*(x 6)+77116*(x 10/2)+25835*(uDegree x)+(-9587)*(yDegree x)+(-64027)*(qDegree x-x 14)+(-241)*(qDegree x)+9210*(x 8)+(-9210)*z+242*0+25470*((x 18-x 19)/2+yDegree x/4)+85389*cr+39547*mk+12401*ou /\
    0<=400004*(x 4+x 5)+(-284074)*(x 5)+(-113029)*(x 6)+56198*(x 10/2)+34047*(uDegree x)+(-9171)*(yDegree x)+(-39004)*(qDegree x-x 14)+(-15425)*(qDegree x)+2479*(x 8)+(-2479)*z+15426*0+10907*((x 18-x 19)/2+yDegree x/4)+3323*cr+22362*pu+16513*ou ∧
    m3+mk≤x 5 ∧ mk+2*pu+3*ou+3*m3≤e8JointBudget x ∧
    0≤(8)*(x 4+x 5)+(-4)*(x 5)+(-7)*(x 6)+(3)*(x 10/2)+(2)*(uDegree x)+(-3)*(yDegree x)+(-2)*(qDegree x-x 14)+(-1)*(qDegree x)+(1)*(0)+(1)*((x 18-x 19)/2+yDegree x/4)+(2)*(j8)+(3)*(mk)+(2)*(pu)+(1)*(ou)+(3)*(m3) ∧
    0≤(22)*(x 4+x 5)+(-4)*(x 5)+(-1)*(x 6)+(4)*(x 10/2)+(4)*(uDegree x)+(-7)*(yDegree x)+(-3)*(qDegree x-x 14)+(-2)*(qDegree x)+(2)*(0)+(1)*((x 18-x 19)/2+yDegree x/4)+(1)*(j8)+(4)*(cr)+(1)*(mk)+(6)*(pu)+(5)*(ou)+(1)*(m3) ∧
    0≤(7)*(x 4+x 5)+(-2)*(x 5)+(-5)*(x 6)+(2)*(x 10/2)+(1)*(uDegree x)+(-2)*(qDegree x-x 14)+(1)*(x 8-z)+(1)*((x 18-x 19)/2+yDegree x/4)+(3)*(cr)+(-1)*(pu)+(2)*(ou) ∧
    0≤(26)*(x 4+x 5)+(-3)*(x 5)+(-16)*(x 6)+(7)*(x 10/2)+(6)*(uDegree x)+(4)*(yDegree x)+(-8)*(qDegree x-x 14)+(-1)*(qDegree x)+(2)*(x 8-z)+(1)*(0)+(5)*((x 18-x 19)/2+yDegree x/4)+(-1)*(j8)+(8)*(cr)+(-2)*(mk)+(2)*(pu)+(15)*(ou)+(2)*(m3) ∧
    0≤(112)*(x 4+x 5)+(-112)*(x 5)+(-224)*(x 6)+(66)*(x 10/2)+(46)*(uDegree x)+(-112)*(yDegree x)+(-46)*(qDegree x-x 14)+(-22)*(qDegree x)+(22)*(0)+(13)*((x 18-x 19)/2+yDegree x/4)+(144)*(j8)+(-48)*(cr)+(112)*(mk)+(48)*(pu)+(32)*(ou)+(112)*(m3)
inductive Bill (x:ℕ->ℚ) (z:ℚ):Prop where
 | sm0 (row:0<=613*uDegree x-512*yDegree x-700*(qDegree x-x 14)+44*(x 8-z)+788*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)+184*x 5-1000*x 6+300*x 9):Bill x z
 | sm1 (row:0<=154*(x 10/2)+491*uDegree x-237*yDegree x-418*(qDegree x-x 14)+54*(x 8-z)+191*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)-154*x 5-783*x 6+21*x 8):Bill x z
 | sp (row:0<=43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | uAE6 (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9)))  (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:120000<=yDegree x) (row:0<=24*(x 10/2)+6*uDegree x-6*yDegree x-14*(qDegree x-x 14)-4*qDegree x+56*(x 4+x 5)-15*x 5-39*x 6+3*(x 8-z)+4*(((x 18-x 19)/2)+yDegree x/4)+2*x 9):Bill x z
 | uAE5 (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) (row:0<=6*(x 10/2)+3*uDegree x+1*yDegree x-4*(qDegree x-x 14)-2*qDegree x+12*(x 4+x 5)-2*x 5-11*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)) (new78:0<=9*(x 10/2)+3*uDegree x+18*yDegree x-6*(qDegree x-x 14)-6*qDegree x+18*(x 4+x 5)-3*x 5-18*x 6+(x 8-z)+9*(((x 18-x 19)/2)+yDegree x/4)):Bill x z
 | uAE4 (j:ℚ) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (short76:239*yDegree x<=16777216+196*((x 18-x 19)/2)) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:59*yDegree x<=4194400+52*((x 18-x 19)/2))
    (j48:48*j<=2097152+8*((x 18-x 19)/2)+17*yDegree x)
    (axis:F2Axis76 x j) (step:F2Step76 x j) (rows:F2ShortSurface76 x z j):Bill x z
 | uAE3 (cap74:((0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) \/ (0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) \/ (0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9 ∧ 0<=42*(x 4+x 5)-27*x 5-14*x 6+4*(x 10/2)+6*uDegree x-6*yDegree x-5*(qDegree x-x 14)-2*qDegree x+(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 9+3*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+2*0)))  (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) (row:0<=(1188)*(x 4+x 5)+(-363)*x 5+(-897)*x 6+(334)*(x 10/2)+(264)*uDegree x+(-434)*yDegree x+(-346)*(qDegree x-x 14)+(-82)*qDegree x+(217)*(((x 18-x 19)/2)+yDegree x/4)+(402)*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+(126)*x 9+(88)*(x 8-z)):Bill x z
 | f3log73 (row:0≤52*(x 4+x 5)-17*x 5-34*x 6+11*(x 10/2)+16*uDegree x-7*yDegree x-6*(qDegree x-x 14)-11*qDegree x+((x 18-x 19)/2+yDegree x/4)+x 9):Bill x z
 | f3flat73 (row:0<=1485036*(x 4+x 5)-1406020*(x 6)+374585*(x 10/2)+846610*(uDegree x)-353635*(yDegree x)-334454*(qDegree x-x 14)-374585*(qDegree x)+55774*((x 18-x 19)/2+yDegree x/4)-59195*(x 9)+4766*(x 16-(x 17-x 19)/2-1)):Bill x z
 | f3zero73 (row:0<=92000*(x 4+x 5)-108053*(x 6)+30000*(x 10/2)+59300*(uDegree x)-29300*(yDegree x)-3400*(qDegree x-x 14)-55225*(qDegree x)+2000*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uACq (row:0<=46176*(x 4+x 5)-48400*(x 6)+7900*(x 10/2)+32100*(uDegree x)-14381*(yDegree x)-6676*(qDegree x-x 14)-17719*(qDegree x)):Bill x z
 | uACp (row:0<=(207)*(x 4+x 5)+(-46)*x 5+(-159)*x 6+(73)*(x 10/2)+(54)*uDegree x+(-19)*yDegree x+(-42)*(qDegree x-x 14)+(-35)*qDegree x+(10)*(((x 18-x 19)/2)+yDegree x/4)+(11)*(x 8-z)):Bill x z
 | uAQI (row:0<=55100*(x 4+x 5)-54813*(x 6)+24900*(x 10/2)+20400*(uDegree x)-9100*(yDegree x)-4400*(qDegree x-x 14)-23200*(qDegree x)):Bill x z
 | uAQJ (row:0<=18302038941*(x 4+x 5)-9437893904*(x 5)-15299719616*(x 6)+4718946952*(x 10/2)+8136035797*(uDegree x)-3417088845*(yDegree x)-3172846107*(qDegree x-x 14)-4718946952*(qDegree x)+241933251*(x 8)-241933251*(z)+569129893*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uAQK (row:
    0≤50*(x 4+x 5)-23*x 5-27*x 6+12*(x 10/2)+11*uDegree x-5*yDegree x-2*(qDegree x-x 14)-12*qDegree x+3*(x 16-(x 17-x 19)/2) ∨
    0≤9*(x 4+x 5)+3*x 5-7*x 6+x 10/2+8*uDegree x-8*yDegree x-4*(qDegree x-x 14)-2*qDegree x+3*(2*yDegree x+x 16-(x 17-x 19)/2)):Bill x z
 | hPayNon73 (row:0<=10009*(x 4+x 5)-1408*(x 5)-8131*(x 6)+3162*(x 10/2)+2835*(uDegree x)-1142*(yDegree x)-1083*(qDegree x-x 14)-3021*(qDegree x)+737*(x 9)):Bill x z
 | hPayNo73 (row:0<=800*(x 4+x 5)-1452*(x 6)+400*(x 10/2)+800*(uDegree x)-400*(yDegree x)-775*(qDegree x)):Bill x z
 | hPayYes73 (row:0≤447*(x 4+x 5)+(-41)*x 5+(-388)*x 6+191*(x 10/2)+130*uDegree x+(-63)*yDegree x+(-8)*(qDegree x-x 14)+(-186)*qDegree x+(-1)*x 9):Bill x z
 | z5PayYes73 (row:0<=28*(x 4+x 5)-54*x 6+14*(x 10/2)+32*uDegree x-16*yDegree x-28*qDegree x-x 9 \/ (0≤7*(x 4+x 5)-24*x 6+4*(x 10/2)+8*uDegree x-4*yDegree x-3*(qDegree x-x 14)-4*qDegree x ∧ 0<=14*(x 4+x 5)-33*x 6+7*(x 10/2)+24*uDegree x-11*yDegree x-4*(qDegree x-x 14)-13*qDegree x-3*x 9)):Bill x z
 | uAQG (j8:ℚ) (jy:j8≤yDegree x) (jf:(96:ℚ)*j8≤2097152+33*yDegree x+12*((x 18-x 19)/2)) (cover:yDegree x≤24576 ∨ 38464≤yDegree x ∨ yDegree x≤4*((x 18-x 19)/2)+1728 ∨ 5*j8≤71546+2*yDegree x) (pay78:0≤15*(x 4+x 5)+(-6)*x 5+(-13)*x 6+5*(x 10/2)+6*uDegree x+(-6)*yDegree x+(-1)*(qDegree x-x 14)+(-6)*qDegree x+3*((x 18-x 19)/2+yDegree x/4)+8*j8) (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x /\ 0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))))  (row:0<=1896*(x 4+x 5)-766*x 5-1680*x 6+639*(x 10/2)+754*uDegree x-1108*yDegree x-130*(qDegree x-x 14)-756*qDegree x+378*((x 18-x 19)/2+yDegree x/4)+1396*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)):Bill x z
 | uAQF (cap74:(8*65960<=8*yDegree x+(x 18-x 19)/2 /\ (x 10+6<=2*x 1 \/ 2*x 1<=x 10+4)))  (row:0<=1180*(x 4+x 5)-494*x 5-674*x 6+461*(x 10/2)+120*uDegree x-505*yDegree x-215*(qDegree x-x 14)-77*qDegree x+18*((x 18-x 19)/2+yDegree x/4)+4*x 20+2*(x 8-z)):Bill x z
 | u3lo63 (j8:ℚ) (cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0 /\ 0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0 /\ 0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0) /\ 0<=(1200)*(x 4+x 5)+(-464)*(x 5)+(-855)*(x 6)+(411)*(x 10/2)+(309)*(uDegree x)+(-671)*(yDegree x)+(-204)*(qDegree x-x 14)+(-240)*(qDegree x)+(129)*(0)+(50)*((x 18-x 19)/2+yDegree x/4)+(704)*(j8)+(232)*((2*(x 18-x 19)+yDegree x)/32)+(49)*(0) ∧ (yDegree x≤24576 ∨ 38464≤yDegree x ∨ 5*j8≤71546+2*yDegree x ∨ 0≤825*(x 4+x 5)-391*x 5-406*x 6+195*(x 10/2)+147*uDegree x-103*yDegree x-97*(qDegree x-x 14)-114*qDegree x+2*(x 8-z)+11*((x 18-x 19)/2+yDegree x/4)+119*j8+110*((2*(x 18-x 19)+yDegree x)/32)+7*6050)) \/ (0<=64*(x 4+x 5)+(-14)*x 5+(-48)*x 6+19*(x 10/2)+20*uDegree x+(-36)*yDegree x+(-15)*(qDegree x-x 14)+(-10)*qDegree x+7*((x 18-x 19)/2+yDegree x/4)+49*(j8)+16*((2*(x 18-x 19)+yDegree x)/32) /\ 0<=(2400)*(x 4+x 5)+(-898)*(x 5)+(-1784)*(x 6)+(742)*(x 10/2)+(763)*(uDegree x)+(-1501)*(yDegree x)+(-428)*(qDegree x-x 14)+(-559)*(qDegree x)+(448)*(0)+(208)*((x 18-x 19)/2+yDegree x/4)+(2398)*(j8)+(296)*((2*(x 18-x 19)+yDegree x)/32) /\ 0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32))))  (fee:96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) (directFee:j8<=yDegree x) (cover:yDegree x<=24576 \/ 38464<=yDegree x \/ yDegree x<=4*((x 18-x 19)/2)+1728 \/ 5*j8<=71546+2*yDegree x) (row:0<=3250*(x 10/2)+2750*uDegree x-6000*yDegree x-1750*(qDegree x-x 14)-2000*qDegree x+9884*(x 4+x 5)-2288*x 5-7116*x 6+7116*j8+625*((x 18-x 19)/2+yDegree x/4)+2000*(((x 18-x 19)/2+yDegree x/4)/8)):Bill x z
 | u3hi63 (high:59920<=yDegree x) (h75:2097152<=34*yDegree x+4*((x 18-x 19)/2)) (hi78:0≤37*(x 4+x 5)+(-14)*x 5+(-20)*x 6+10*(x 10/2)+7*uDegree x+(-15)*yDegree x+(-5)*(qDegree x-x 14)+(-4)*qDegree x+(x 8-z)+8*((2*(x 18-x 19)+yDegree x)/32)+6*x 20+((x 18-x 19)/2)) (row:0<=2098*(x 10/2)+1902*uDegree x-4000*yDegree x-926*(qDegree x-x 14)-1123*qDegree x+6344*(x 4+x 5)-1384*x 5-4680*x 6+1560*(((x 18-x 19)/2+yDegree x/4)/8)):Bill x z
 | e8lo63 (cap74:((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x) \/ (59920<=yDegree x /\ (0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20)) \/ (yDegree x<=59920 /\ ((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9) \/ ((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9 /\ 0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9 /\ 0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9) /\ 0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4)) /\ 0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25) /\ 0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9) /\ e8Joint x z /\ e8GlobalPrice x z /\ e8SharedPrice x z) /\ (0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25 /\ 0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25))))))  (row0:0<=29*(x 10/2)+15*uDegree x-4*yDegree x-19*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+yDegree x/4)) (row1:0<=10*(x 10/2)+3*uDegree x-1*yDegree x-8*(qDegree x-x 14)+26*(x 4+x 5)-10*x 5-10*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+10*x 20+8*x 22) (row2:0<=17*(x 10/2)+10*uDegree x-3*yDegree x-12*(qDegree x-x 14)-4*qDegree x+31*(x 4+x 5)-34*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 22+6*x 24+1*x 25) (row3:0<=9*(x 10/2)+4*uDegree x-2*yDegree x-8*(qDegree x-x 14)+17*(x 4+x 5)-1*x 5-2*x 6+5*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+9*x 20+2*x 22+1*x 25) (row4:0<=431*(x 10/2)+200*uDegree x-52*yDegree x-309*(qDegree x-x 14)-71*qDegree x+911*(x 4+x 5)-103*x 5-764*x 6+6*(x 8-z)+94*(((x 18-x 19)/2)+yDegree x/4)+155*x 20+103*x 22+28*x 24+34*x 25) (nn24:0<=x 24) (nn25:0<=x 25) (marked:x 22<=x 5):Bill x z
 | d8 (row:0<=3*(x 10/2)+10*uDegree x-5*yDegree x-8*(qDegree x-x 14)+4*((x 18-x 19)/2+yDegree x/4)+13*(x 4+x 5)+3*x 5-15*x 6+1*(x 8-z)):Bill x z
structure Account (x:ℕ->ℚ) (z:ℚ) (i b v k r e w g a z0 c:ℤ):Prop where
 ii:(i:ℚ)<=x 4+x 5
 ib:(b:ℚ)=x 5
 iv:(v:ℚ)=x 6
 ik:2*(k:ℚ)=x 10
 ir:2*(r:ℚ)+e=uDegree x
 ie:(e:ℚ)=yDegree x
 iw:(w:ℚ)=x 14
 ig:(g:ℚ)=qDegree x
 ia:(a:ℚ)=x 8
 iz:(z0:ℚ)=z
 ic:4*(c:ℚ)<=2*(x 18-x 19)+yDegree x
variable {x:ℕ->ℚ} {z:ℚ} {i b v k r e w g a z0 c d y:ℤ}
theorem Account.pzh (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {y:ℤ} (fy:y<=0)
 (pay:0<=167*k+248*(2*r+e)-104*e-83*(g-w)-167*g+452*i+70*b-503*v+15*a-15*z0+144*d+3*c+69*zd+23*y) : (0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have fy:=Int.cast_le (R:=ℚ).mpr fy
 push_cast at fy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fy]
theorem Account.pu3a75 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {ht:ℤ} (fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0)
 (pay:0<=(1000009)*(i)+(-240617)*(b)+(-711393)*(v)+(341864)*(k)+(257976)*(2*r+e)+(-176328)*(e)+(-169881)*(g-w)+(-200290)*(g)+(106962)*(d)+(54635)*(c)+(204005)*(j8)+(192951)*(ht)+(41946)*(tw)) : (0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*((j8:ℚ))+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,fd,fht,ftw]
theorem Account.sumConic78 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {ht:ℤ} (fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0)
 {charge:ℤ} (fc:charge≤6050)
 (pay:0≤825*i-391*b-406*v+195*k+147*(2*r+e)-103*e-97*(g-w)-114*g+2*(a-z0)+11*c+61*d+119*j8+110*ht+24*tw+7*charge) : 0≤825*(x 4+x 5)-391*x 5-406*x 6+195*(x 10/2)+147*uDegree x-103*yDegree x-97*(qDegree x-x 14)-114*qDegree x+2*(x 8-z)+11*((x 18-x 19)/2+yDegree x/4)+119*(j8:ℚ)+110*((2*(x 18-x 19)+yDegree x)/32)+7*6050 := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 have fc:=Int.cast_le (R:=ℚ).mpr fc
 push_cast at h fd ftw fc
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,ftw,fc]
theorem Account.sumU9a (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {ht:ℤ} (fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0)
 (pay:0<=(1200)*(i)+(-464)*(b)+(-855)*(v)+(411)*(k)+(309)*(2*r+e)+(-671)*(e)+(-204)*(g-w)+(-240)*(g)+(129)*(d)+(50)*(c)+(704)*(j8)+(232)*(ht)+(49)*(tw)) : (0<=(1200)*(x 4+x 5)+(-464)*(x 5)+(-855)*(x 6)+(411)*(x 10/2)+(309)*(uDegree x)+(-671)*(yDegree x)+(-204)*(qDegree x-x 14)+(-240)*(qDegree x)+(129)*(0)+(50)*((x 18-x 19)/2+yDegree x/4)+(704)*((j8:ℚ))+(232)*((2*(x 18-x 19)+yDegree x)/32)+(49)*(0)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,fd,fht,ftw]
theorem Account.pu3a (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {ht:ℤ} (fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0)
 (pay:0<=287*k+217*(2*r+e)-236*e-143*(g-w)-168*g+852*i-243*b-597*v+5*a-5*z0+90*d+46*c+54*zd+162*ht+259*j8+35*tw) : (0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0 /\ 0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 constructor
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht,jy,ftw]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht,jf,ftw]
theorem Account.pu3b (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x)
 (pay:0<=10009*i+(-2284)*b+(-7241)*v+2794*k+3303*(2*r+e)+(-4907)*e+(-2284)*(g-w)+(-1622)*g+571*d+1096*c+6537*j8+2807*ht) : (0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jy]
theorem Account.sumU9b (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x)
 (pay:0<=(2400)*(i)+(-898)*(b)+(-1784)*(v)+(742)*(k)+(763)*(2*r+e)+(-1501)*(e)+(-428)*(g-w)+(-559)*(g)+(448)*(d)+(208)*(c)+(2398)*(j8)+(296)*(ht)) : (0<=(2400)*(x 4+x 5)+(-898)*(x 5)+(-1784)*(x 6)+(742)*(x 10/2)+(763)*(uDegree x)+(-1501)*(yDegree x)+(-428)*(qDegree x-x 14)+(-559)*(qDegree x)+(448)*(0)+(208)*((x 18-x 19)/2+yDegree x/4)+(2398)*((j8:ℚ))+(296)*((2*(x 18-x 19)+yDegree x)/32)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jy]
theorem Account.sumU9b78 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x)
 (pay:0<=64*i+(-14)*b+(-48)*v+19*k+20*(2*r+e)+(-36)*e+(-15)*(g-w)+(-10)*g+7*c+4*d+49*j8+16*ht) : (0<=64*(x 4+x 5)+(-14)*x 5+(-48)*x 6+19*(x 10/2)+20*uDegree x+(-36)*yDegree x+(-15)*(qDegree x-x 14)+(-10)*qDegree x+7*((x 18-x 19)/2+yDegree x/4)+49*(j8:ℚ)+16*((2*(x 18-x 19)+yDegree x)/32)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jy]
theorem Account.pz3 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=12*k+4*(2*r+e)-16*e-4*(g-w)-6*g+41*i-20*b-19*v+4*d+3*c+2*zd+19*j8) : (0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x /\ 0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 constructor
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf]
theorem Account.pf2wa (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0)
 (pay:0<=12*k+3*(2*r+e)-e-6*(g-w)-3*g+25*i-7*b-18*v+a-z0+2*d+2*c) : (0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd]
theorem Account.pf2wb (ac:Account x z i b v k r e w g a z0 c)
 {ht:ℤ} (fht:(16:ℚ)*ht<=4*(x 18-x 19)+yDegree x)
 (pay:0<=8*k+5*(2*r+e)-3*e-4*(g-w)-4*g+24*i-7*b-16*v+a-z0+2*c+6*ht) : (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fht]
theorem Account.pf2wc0 (ac:Account x z i b v k r e w g a z0 c)
 {tw:ℤ} (ftw:tw<=0) {md:ℤ} (fmd:(md:ℚ)<=x 9)
 (pay:0<=6*k+5*(2*r+e)-3*e-5*(g-w)-2*g+21*i-6*b-16*v+a-z0+2*c+2*tw+md) : (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,ftw,fmd]
theorem Account.pf2fa (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=8*k+6*(2*r+e)-2*e-4*(g-w)-6*g+19*i-6*b-20*v+2*a-2*z0+4*d+3*c+8*j8) : (0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,jf]
theorem Account.pf2fb (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=41*k+41*(2*r+e)-82*e-11*(g-w)-41*g+100*i+3*b-100*v+41*d+2*c+85*zd+97*j8) : (0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf]
theorem Account.pf2fc0 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(16:ℚ)*ht<=4*(x 18-x 19)+yDegree x) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0) {md:ℤ} (fmd:(md:ℚ)<=x 9)
 (pay:0<=19*k+21*(2*r+e)-7*e-17*(g-w)-9*g+66*i-14*b-52*v+4*a-4*z0+d+8*c+3*ht+6*j8+6*tw+md) : (0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jf,ftw,fmd]
theorem Account.pf2fc078 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(16:ℚ)*ht<=4*(x 18-x 19)+yDegree x) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0) {md:ℤ} (fmd:(md:ℚ)<=x 9)
 (pay:0<=42*i-27*b-14*v+4*k+6*(2*r+e)-6*e-5*(g-w)-2*g+(a-z0)+3*c+2*md+3*j8+2*tw) : (0<=42*(x 4+x 5)-27*x 5-14*x 6+4*(x 10/2)+6*uDegree x-6*yDegree x-5*(qDegree x-x 14)-2*qDegree x+(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 9+3*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+2*0) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jf,ftw,fmd]
theorem Account.pe8c1 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x)
 (pay:0<=14*k+4*(2*r+e)-4*e-10*(g-w)-g+30*i-10*b-23*v+a-z0+d+4*c+2*zd+2*j8) : (0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy]
theorem Account.pe8d (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) {cr:ℤ} (fcr:(cr:ℚ)<=x 20)
 (pay:0<=15*k+6*(2*r+e)-21*e-7*(g-w)-4*g+26*i-26*v+a-z0+4*d+2*c+zd+2*j8+4*cr) : (0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr]
theorem Account.pe8df (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) {md:ℤ} (fmd:(md:ℚ)=x 9)
 (pay:0<=4*k+8*(2*r+e)-6*e-5*(g-w)-g+12*i-11*v+a-z0+d+2*c+6*j8-3*md) : (0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,jy,fmd]
theorem Account.pe8dn189 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=(1000009)*(i)+(-387640)*(b)+(-360789)*(v)+(370936)*(k)+(121473)*(2*r+e)+(-43360)*(e)+(-312004)*(g-w)+(-101)*(g)+(44984)*(a-z0)+(103)*(d)+(121310)*(c)+(396578)*(cr)+(316209)*(mk)+(13869)*(ou)+(10455)*(ch)) : (0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn191 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=min (x 22) ((x 8-z)/4)) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=(10009)*(i)+(-6585)*(b)+(-9998)*(v)+(5827)*(k)+(2478)*(2*r+e)+(4881)*(e)+(-4177)*(g-w)+(-801)*(g)+(67)*(a-z0)+(803)*(d)+(1265)*(c)+(3146)*(mk)) : (0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn192 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=(10009)*(i)+(2)*(b)+(9640)*(v)+(1879)*(k)+(1883)*(2*r+e)+(-2499)*(e)+(-1875)*(g-w)+(-623)*(g)+(625)*(d)+(938)*(c)+(3750)*(cr)+(10000)*(pu)+(3750)*(ou)) : (0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn193 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=(100009)*(i)+(-367)*(b)+(-93929)*(v)+(49647)*(k)+(24851)*(2*r+e)+(-7194)*(e)+(-38486)*(g-w)+(-8028)*(g)+(6822)*(a-z0)+(8030)*(d)+(12798)*(c)+(23780)*(cr)+(175)*(pu)+(7546)*(ou)+(1734)*(ch)) : (0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=31262*k+16234*(2*r+e)-15905*e-23567*(g-w)-6077*g+67175*i-4356*b-62481*v+2735*a-2735*z0+6077*d+7118*c+2*zd+11640*j8+8791*cr+3687*mk+6722*pu+1201*ou+1636*ch) : (0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9 /\ 0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 constructor
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf,fcr,fmk,fpu,fou,fch]
theorem Account.pe8do (ac:Account x z i b v k r e w g a z0 c)
 {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {ou:ℤ} (fou:(ou:ℚ)<=x 25)
 (pay:0<=14*k+6*(2*r+e)-11*e-13*(g-w)+30*i-8*b-17*v+4*a-4*z0+6*c+18*j8+11*cr+4*mk+9*ou) : (0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25 /\ 0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25) := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 constructor
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,jy,fcr,fmk,fou]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,jf,fcr,fmk,fou]
theorem Account.sm0 (ac:Account x z i b v k r e w g a z0 c)
  {mid:ℤ} (fee:(mid:ℚ)<=x 9) (pay:0<=613*(2*r+e)-512*e-700*(g-w)+44*(a-z0)+788*c+1000*i+184*b-1000*v+300*mid):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sm0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fee]
theorem Account.sm1 (ac:Account x z i b v k r e w g a z0 c)
  (pay:0<=154*k+491*(2*r+e)-237*e-418*(g-w)+54*(a-z0)+191*c+1000*i-154*b-783*v+21*a):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sm1
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.sp (ac:Account x z i b v k r e w g a z0 c)
  (pay:0<=43*k+42*(2*r+e)-18*e-56*(g-w)+27*c+100*i-86*v+8*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sp
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.uAE6 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9)))  (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:120000<=yDegree x)
  {mid72:ℤ} (fee:(mid72:ℚ)<=x 9)
  (pay:0<=24*k+6*(2*r+e)-6*e-14*(g-w)-4*g+56*i-15*b-39*v+4*d+3*(a-z0)+4*c+2*mid72):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE6 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.uAE5 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000)
  (pay:0<=6*k+3*(2*r+e)+1*e-4*(g-w)-2*g+12*i-2*b-11*v+1*(a-z0)+3*c)
  (extra78:0<=9*k+3*(2*r+e)+18*e-6*(g-w)-6*g+18*i-3*b-18*v+(a-z0)+9*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE5 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr extra78
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.uAE4 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (short76:239*yDegree x<=16777216+196*((x 18-x 19)/2)) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:59*yDegree x<=4194400+52*((x 18-x 19)/2)) {j8:ℤ} (jj:48*(j8:ℚ)<=(2097152+8*((x 18-x 19)/2)+17*yDegree x))
  (axis:F2Axis76 x j8) (step:F2Step76 x j8)
  (payold:0<=6*k+3*(2*r+e)+1*e-2*(g-w)-4*g+12*i-1*b-11*v+4*d+1*(a-z0)+1*c+2*j8)
  (pay:0<=(162000009)*(i)+(30548997)*(b)+(-149454771)*(v)+(72998221)*(k)+(54000008)*(2*r+e)+(18998218)*(e)+(-16003566)*(g-w)+(-72998215)*(g)+(13008915)*(a-z0)+(72998217)*(d)+(16003566)*(c)+(45016047)*(j8))
  (more9:0<=(20)*i+(-12)*b+(-9)*v+(4)*k+(3)*(2*r+e)+(1)*e+(-1)*(g-w)+(-4)*g+(4)*d+(1)*c+(3)*j8+(1)*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE4 j8 cap74 short76 ht e0 jj axis step
 unfold F2ShortSurface76
 constructor
 .have ho:=Int.cast_le (R:=ℚ).mpr payold
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at ho dd
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,ho,dd]
 constructor
 .have h:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr more9
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uAE3 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) \/ (0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) \/ (0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9 ∧ 0<=42*(x 4+x 5)-27*x 5-14*x 6+4*(x 10/2)+6*uDegree x-6*yDegree x-5*(qDegree x-x 14)-2*qDegree x+(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 9+3*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+2*0)))  (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) {j8:ℤ} (jj:240*(j8:ℚ)<=(2097152+130*yDegree x+12*((x 18-x 19)/2)))
  {mid72:ℤ} (fee:(mid72:ℚ)<=x 9)
  (pay:0<=(1188)*i+(-363)*b+(-897)*v+(334)*k+(264)*(2*r+e)+(-434)*e+(-346)*(g-w)+(-82)*g+(82)*d+(217)*c+(402)*j8+(126)*mid72+(88)*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE3 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,jj,fee]
theorem Account.uACq (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0)
  (pay:0<=46176*(i)-48400*(v)+7900*(k)+32100*(2*r+e)-14381*(e)-6676*(g-w)-17719*(g)+17719*(d)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uACq
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd]
theorem Account.uACp (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (yn:y<=0)
  (pay:0<=(207)*i+(-46)*b+(-159)*v+(73)*k+(54)*(2*r+e)+(-19)*e+(-42)*(g-w)+(-35)*g+(35)*d+(10)*c+(38)*y+(11)*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uACp
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.uAQI (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (yn:y<=0)
  (pay:0<=55100*(i)-54813*(v)+24900*(k)+20400*(2*r+e)-9100*(e)-4400*(g-w)-23200*(g)+11300*(d)+13600*(y)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQI
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.uAQJ (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0)
  (pay:0<=18302038941*(i)-9437893904*(b)-15299719616*(v)+4718946952*(k)+8136035797*(2*r+e)-3417088845*(e)-3172846107*(g-w)-4718946952*(g)+241933251*(a)-241933251*(z0)+4718946952*(d)+569129893*(c)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQJ
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd]
theorem Account.uAQG {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x /\ 0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))))  (dn:d<=0) (fee:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
  (jy:(j8:ℚ)≤yDegree x) (cover:yDegree x≤24576 ∨ 38464≤yDegree x ∨ yDegree x≤4*((x 18-x 19)/2)+1728 ∨ 5*(j8:ℚ)≤71546+2*yDegree x) (py:0≤15*i+(-6)*b+(-13)*v+5*k+6*(2*r+e)+(-6)*e+(-1)*(g-w)+(-6)*g+3*c+4*d+8*j8)
  (pay:0<=1896*i-766*b-1680*v+639*k+754*(2*r+e)-1108*e-130*(g-w)-756*g+504*d+378*c+1396*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine Bill.uAQG j8 jy fee cover ?_ cap74 ?_
 ·have h:=Int.cast_le (R:=ℚ).mpr py
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.uAQF {j8 w9:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (cap74:(8*65960<=8*yDegree x+(x 18-x 19)/2 /\ (x 10+6<=2*x 1 \/ 2*x 1<=x 10+4)))  (fee:(j8:ℚ)<=x 20)
  (cap9:(w9:ℚ)<=(x 18-x 19)/2+yDegree x/4)
  (pay:0<=1180*i-494*b-674*v+461*k+120*(2*r+e)-505*e-215*(g-w)-77*g+61*d+18*w9+4*j8+2*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQF cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,cap9]
theorem Account.u3lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0 /\ 0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0 /\ 0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0) /\ 0<=(1200)*(x 4+x 5)+(-464)*(x 5)+(-855)*(x 6)+(411)*(x 10/2)+(309)*(uDegree x)+(-671)*(yDegree x)+(-204)*(qDegree x-x 14)+(-240)*(qDegree x)+(129)*(0)+(50)*((x 18-x 19)/2+yDegree x/4)+(704)*(j8)+(232)*((2*(x 18-x 19)+yDegree x)/32)+(49)*(0) ∧ (yDegree x≤24576 ∨ 38464≤yDegree x ∨ 5*j8≤71546+2*yDegree x ∨ 0≤825*(x 4+x 5)-391*x 5-406*x 6+195*(x 10/2)+147*uDegree x-103*yDegree x-97*(qDegree x-x 14)-114*qDegree x+2*(x 8-z)+11*((x 18-x 19)/2+yDegree x/4)+119*j8+110*((2*(x 18-x 19)+yDegree x)/32)+7*6050)) \/ (0<=64*(x 4+x 5)+(-14)*x 5+(-48)*x 6+19*(x 10/2)+20*uDegree x+(-36)*yDegree x+(-15)*(qDegree x-x 14)+(-10)*qDegree x+7*((x 18-x 19)/2+yDegree x/4)+49*(j8)+16*((2*(x 18-x 19)+yDegree x)/32) /\ 0<=(2400)*(x 4+x 5)+(-898)*(x 5)+(-1784)*(x 6)+(742)*(x 10/2)+(763)*(uDegree x)+(-1501)*(yDegree x)+(-428)*(qDegree x-x 14)+(-559)*(qDegree x)+(448)*(0)+(208)*((x 18-x 19)/2+yDegree x/4)+(2398)*(j8)+(296)*((2*(x 18-x 19)+yDegree x)/32) /\ 0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32))))  (dn:d<=0) (yn:(32:ℚ)*y<=2*(x 18-x 19)+yDegree x) (fee:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
  (directFee:(j8:ℚ)<=yDegree x) (cover:yDegree x<=24576 \/ 38464<=yDegree x \/ yDegree x<=4*((x 18-x 19)/2)+1728 \/ (5:ℚ)*j8<=71546+2*yDegree x)
  (pay:0<=3250*k+2750*(2*r+e)-6000*e-1750*(g-w)-2000*g+9884*i-2288*b-7116*v+1250*d+7116*j8+625*c+2000*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63 j8 cap74 fee directFee cover
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,dn,yn]
theorem Account.u3hi63 (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (yn:(32:ℚ)*y<=2*(x 18-x 19)+yDegree x) (high:59920<=yDegree x) (h75:2097152<=34*yDegree x+4*((x 18-x 19)/2))
  {cr zd:ℤ} (fnc:(cr:ℚ)≤x 20) (fdz:(zd:ℚ)≤((x 18-x 19)/2)) (py:0≤37*i+(-14)*b+(-20)*v+10*k+7*(2*r+e)+(-15)*e+(-5)*(g-w)+(-4)*g+(a-z0)+d+8*y+6*cr+zd)
  (pay:0<=2098*k+1902*(2*r+e)-4000*e-926*(g-w)-1123*g+6344*i-1384*b-4680*v+538*d+1560*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3hi63 high h75
 ·have h:=Int.cast_le (R:=ℚ).mpr py
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,h,dn,yn,fnc,fdz]
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.pe8SharedPrice (ac:Account x z i b v k r e w g a z0 c)
 {cr mk pu ou ch j8 m3:ℤ} (dn:d<=0) (fcr:(cr:ℚ)<=x 20) (mc:0<=mk)
 (mix:(cr:ℚ)<=j8) (jy:(j8:ℚ)<=yDegree x) (fch:(ch:ℚ)<=x 9) (fj:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (lead:(4:ℚ)*mk+2*pu<=x 8-z) (bd:(mk:ℚ)+2*pu+3*ou<=e8JointBudget x)
 (fm:(mk:ℚ)<=x 22) (fp:(pu:ℚ)<=x 24) (fo:(ou:ℚ)<=x 25)
 (hb3:m3+mk≤b) (hbd3:4*v-3*i+b+mk+2*pu+3*ou+3*m3≤2*k-(g-w))
 (hq0:0<=(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*(2*r+e)+(-21)*e+(-45)*(g-w)+(-13)*g+(8)*(a-z0)+(13)*d+(13)*c+(23)*j8+(1)*cr+(7)*mk+(13)*pu+(2)*ch)
 (hq1:0<=(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*(2*r+e)+(-26)*e+(-44)*(g-w)+(-12)*g+(5)*(a-z0)+(12)*d+(14)*c+(22)*j8+(13)*cr+(7)*mk+(6)*pu+(6)*ou+(1)*ch)
 (hq2:0<=(2405928125)*i+(-153185516)*b+(-2199133944)*v+(1130744506)*k+(596444673)*(2*r+e)+(-163895825)*e+(-843997431)*(g-w)+(-221549490)*g+(85480000)*(a-z0)+(221549490)*d+(264120438)*c+(373373934)*cr+(153185516)*mk+(199762774)*pu+(187600720)*ou+(29009481)*ch)
 (hq3:0<=200004*i+(-118455)*b+(-96182)*v+48288*k+25259*(2*r+e)+(-8002)*e+(-31449)*(g-w)+(-11966)*g+7097*a+(-7097)*z0+11967*d+7307*c)
 (hq4:0<=200004*i+(-156596)*b+(-41894)*v+21987*k+11868*(2*r+e)+(-3352)*e+(-16142)*(g-w)+(-4478)*g+1170*a+(-1170)*z0+4479*d+5150*c+7602*cr+3872*mk+3886*pu+6199*ou)
 (hq5:0<=400004*i+(-275064)*b+(-70708)*v+77116*k+25835*(2*r+e)+(-9587)*e+(-64027)*(g-w)+(-241)*g+9210*a+(-9210)*z0+242*d+25470*c+85389*cr+39547*mk+12401*ou)
 (hq6:0<=400004*i+(-284074)*b+(-113029)*v+56198*k+34047*(2*r+e)+(-9171)*e+(-39004)*(g-w)+(-15425)*g+2479*a+(-2479)*z0+15426*d+10907*c+3323*cr+22362*pu+16513*ou)
 (hs0:0≤(8)*(i)+(-4)*(b)+(-7)*(v)+(3)*(k)+(2)*(2*r+e)+(-3)*(e)+(-2)*(g-w)+(-1)*(g)+(1)*(d)+(1)*(c)+(2)*(j8)+(3)*(mk)+(2)*(pu)+(1)*(ou)+(3)*(m3))
 (hs1:0≤(22)*(i)+(-4)*(b)+(-1)*(v)+(4)*(k)+(4)*(2*r+e)+(-7)*(e)+(-3)*(g-w)+(-2)*(g)+(2)*(d)+(1)*(c)+(1)*(j8)+(4)*(cr)+(1)*(mk)+(6)*(pu)+(5)*(ou)+(1)*(m3))
 (hs2:0≤(7)*(i)+(-2)*(b)+(-5)*(v)+(2)*(k)+(1)*(2*r+e)+(-2)*(g-w)+(1)*(a-z0)+(1)*(c)+(3)*(cr)+(-1)*(pu)+(2)*(ou))
 (hs3:0≤(26)*(i)+(-3)*(b)+(-16)*(v)+(7)*(k)+(6)*(2*r+e)+(4)*(e)+(-8)*(g-w)+(-1)*(g)+(2)*(a-z0)+(1)*(d)+(5)*(c)+(-1)*(j8)+(8)*(cr)+(-2)*(mk)+(2)*(pu)+(15)*(ou)+(2)*(m3))
 (hs4:0≤(112)*(i)+(-112)*(b)+(-224)*(v)+(66)*(k)+(46)*(2*r+e)+(-112)*(e)+(-46)*(g-w)+(-22)*(g)+(22)*(d)+(13)*(c)+(144)*(j8)+(-48)*(cr)+(112)*(mk)+(48)*(pu)+(32)*(ou)+(112)*(m3))
 : e8SharedPrice x z := by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have q0:=Int.cast_le (R:=ℚ).mpr hq0
 have q1:=Int.cast_le (R:=ℚ).mpr hq1
 have q2:=Int.cast_le (R:=ℚ).mpr hq2
 have hd:=Int.cast_le (R:=ℚ).mpr dn
 have q3:=Int.cast_le (R:=ℚ).mpr hq3
 have q4:=Int.cast_le (R:=ℚ).mpr hq4
 have q5:=Int.cast_le (R:=ℚ).mpr hq5
 have q6:=Int.cast_le (R:=ℚ).mpr hq6
 have hst0:=Int.cast_le (R:=ℚ).mpr hs0
 have hst1:=Int.cast_le (R:=ℚ).mpr hs1
 have hst2:=Int.cast_le (R:=ℚ).mpr hs2
 have hst3:=Int.cast_le (R:=ℚ).mpr hs3
 have hst4:=Int.cast_le (R:=ℚ).mpr hs4
 push_cast at hst0 hst1 hst2 hst3 hst4 q0 q1 q2 q3 q4 q5 q6 hd
 have mn:(0:ℚ)<=(mk:ℚ):=by exact_mod_cast mc
 have hu:=Int.cast_le (R:=ℚ).mpr hb3
 have ht:=Int.cast_le (R:=ℚ).mpr hbd3
 push_cast at hu ht
 have b3:(m3:ℚ)+mk≤x 5:=by linarith only[ib,hu]
 have bd3:(mk:ℚ)+2*pu+3*ou+3*m3≤e8JointBudget x:=by
  unfold e8JointBudget
  linarith only[ii,ib,iv,ik,iw,ig,ht]
 refine ⟨cr,mk,pu,ou,j8,m3,mn,fcr,mix,jy,fj,lead,bd,fm,fp,fo,?_,?_,?_,?_,?_,?_,?_,b3,bd3,?_,?_,?_,?_,?_⟩
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,fch,q0]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,fch,q1]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,fch,q2]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,q3]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,q4]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,q5]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,q6]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,hst0]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,hst1]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,hst2]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,hst3]
 .linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,hst4]
theorem Account.pe8GlobalPrice (ac:Account x z i b v k r e w g a z0 c)
 {cr mk pu ou ch j8:ℤ} (dn:d<=0) (fcr:(cr:ℚ)<=x 20)
 (mk0:0<=mk) (fmk:(mk:ℚ)<=x 22) (fpu:(pu:ℚ)<=x 24) (fou:(ou:ℚ)<=x 25)
 (fch:(ch:ℚ)<=x 9) (fj:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (pay:0<=61*k+28*(2*r+e)-29*e-42*(g-w)-11*g+
    127*i-24*b-122*v+(a-z0)+11*d+13*c+14*j8+22*cr+24*mk+8*pu):
 e8GlobalPrice x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have hd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h hd
 unfold e8GlobalPrice
 refine ⟨(show (0:ℚ)<=(mk:ℚ) from by exact_mod_cast mk0).trans fmk,?_⟩
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,hd,fcr,fmk,fpu,fou,fch,fj]
theorem Account.e8PayJoint (ac:Account x z i b v k r e w g a z0 c)
 {zd cr mk pu ou ch j8:ℤ} (dn:d<=0) (fzd:(zd:ℚ)<=(x 18-x 19)/2) (fcr:(cr:ℚ)<=x 20)
 (fch:(ch:ℚ)<=x 9) (fj:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (mn:0<=mk) (pn:0<=pu) (on:0<=ou) (pc:(pu:ℚ)<=x 20)
 (lead:(4:ℚ)*mk+2*pu<=x 8-z) (bd:(mk:ℚ)+2*pu+3*ou<=e8JointBudget x)
 (pay:0≤2*(31262*k+16234*(2*r+e)-15905*e-23567*(g-w)-6077*g+
            67175*i-4356*b-62481*v+2735*(a-z0)+6077*d+7118*c+
            2*zd+11640*j8+8791*cr+3687*mk+6722*pu+1201*ou+1636*ch)+
        3*(10009*i-6585*b-9998*v+5827*k+2478*(2*r+e)+4881*e-
            4177*(g-w)-801*g+67*(a-z0)+803*d+1265*c+3146*mk)):e8Joint x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have hd:=Int.cast_le (R:=ℚ).mpr dn
 have hm:=Int.cast_le (R:=ℚ).mpr mn
 have hp:=Int.cast_le (R:=ℚ).mpr pn
 have ho:=Int.cast_le (R:=ℚ).mpr on
 push_cast at h hd hm hp ho
 unfold e8Joint e8JointRate
 constructor <;> linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,hd,hm,hp,ho,fzd,fcr,fch,fj,pc,lead,bd]
theorem Account.e8lo63 {j8 M Fm U:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x) \/ (59920<=yDegree x /\ (0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20)) \/ (yDegree x<=59920 /\ ((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9) \/ ((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9 /\ 0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9 /\ 0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9) /\ 0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4)) /\ 0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25) /\ 0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9) /\ e8Joint x z /\ e8GlobalPrice x z /\ e8SharedPrice x z) /\ (0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25 /\ 0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25))))))  (dn:d<=0) (fee:(j8:ℚ)<=x 20) (mf:(M:ℚ)<=x 22) (sf:(Fm:ℚ)<=x 24) (ofe:(U:ℚ)<=x 25) (nn24:0<=x 24) (nn25:0<=x 25) (marked:x 22<=x 5)
  (pay0:0<=29*k+15*(2*r+e)-4*e-19*(g-w)-7*g+48*i+2*b-53*v+7*d+4*(a-z0)+5*c)
  (pay1:0<=10*k+3*(2*r+e)-1*e-8*(g-w)+26*i-10*b-10*v+1*(a-z0)+3*c+10*j8+8*M)
  (pay2:0<=17*k+10*(2*r+e)-3*e-12*(g-w)-4*g+31*i-34*v+4*d+1*(a-z0)+3*c+2*M+6*Fm+1*U)
  (pay3:0<=9*k+4*(2*r+e)-2*e-8*(g-w)+17*i-1*b-2*v+5*(a-z0)+3*c+9*j8+2*M+1*U)
  (pay4:0<=431*k+200*(2*r+e)-52*e-309*(g-w)-71*g+911*i-103*b-764*v+71*d+6*(a-z0)+94*c+155*j8+103*M+28*Fm+34*U)
:Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.e8lo63 cap74
 .have h:=Int.cast_le (R:=ℚ).mpr pay0
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 .have h:=Int.cast_le (R:=ℚ).mpr pay1
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 .have h:=Int.cast_le (R:=ℚ).mpr pay2
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 .have h:=Int.cast_le (R:=ℚ).mpr pay3
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 .have h:=Int.cast_le (R:=ℚ).mpr pay4
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 .exact nn24
 .exact nn25
 .exact marked
theorem Account.d8 (ac:Account x z i b v k r e w g a z0 c)
  (pay:0<=3*k+10*(2*r+e)-5*e-8*(g-w)+4*c+13*i+3*b-15*v+1*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.d8
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOrderBills69
