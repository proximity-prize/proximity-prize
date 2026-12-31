import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
section ProofsAuxCaps70
namespace ProximityPrize.SubmissionBinaryLower.ube
def u7d(degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (65536<=degY/\0<=7115904*(nLow-nOne)+3557952*nOne-3368640*nThree+1495120*(degK/2)+1288880*degU-2784000*degY
   -463920*(524288+zDen-degR)+145859*(zDen+degY/4)-1092444*(524288+zDen)+571187*zDen
   +111186*(-16)+103096*(2*zDen+degY/4)+28201*(6*zDen+3*degY/2)) \/
 (∃ joint:ℚ,joint<=degY/\320*joint<=2097152+133*degY/\12048<=degY/\4096*joint<=2097152+2131*degY/\0<=1484949120*(nLow-nOne)+774731456*nOne-733509312*nThree+261316896*(degK/2)+344888736*degU-606205632*degY
   -20892960*(524288+zDen-degR)+147444129*(zDen+degY/4)-345570684*(524288+zDen)+84253788*zDen
   +23202330*(-16)+0*(2*zDen+degY/4)+21063447*(6*zDen+3*degY/2)+469936704*joint/\0<=11042778240*(nLow-nOne)+9240748160*nOne-8749038912*nThree+3007137696*(degK/2)+4223508000*degU-4374519456*degY
   -304092576*(524288+zDen-degR)+1884740445*(zDen+degY/4)-4084132236*(524288+zDen)+1076994540*zDen
   +213287154*(-16)+0*(2*zDen+degY/4)+269248635*(6*zDen+3*degY/2)+6486560800*joint)
inductive DirectCaps70 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32<=degY)
  (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne<=24760*degK+49520*degU+11572*degR+259096*nLow)
  (credit65:u7d degR zDen degK degU degY nLow nOne nThree):DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32<=degY)
  (row:7895779840+11028*zDen+5211*degY+29360*nThree<=5360*degK+14000*degU+7120*degR+29200*nLow):DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65
end ProximityPrize.SubmissionBinaryLower.ube
end ProofsAuxCaps70
section ProofsLLBill69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uBSF(x:ℕ→ℚ)(z db dp dt cash:ℚ):Prop :=
 yDegree x=1024 /\
 169*db+106*dp<=53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+
  63*(x 4+x 5)-212*x 6-3392+142*1 /\
 166*db+104*dp<=52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+
  92*(x 4+x 5)-208*x 6-3328+320*1+cash
def uBSI(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 64<=yDegree x /\
 76*db+47*dp<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)) /\
 99*db+62*dp<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4) /\
 76*db+47*dp<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16
def uBSA(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 256<=yDegree x /\
 83*db+52*dp<=26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2) /\
 182*db+114*dp<=57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2)
def uBSE(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 512<=yDegree x /\
 67*db+42*dp<=21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3) /\
 265*db+166*dp<=83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3)
def uBSC(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 2048<=yDegree x /\
 51*db+32*dp<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4) /\
 1470*db+922*dp<=461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4)
def uBSJ(x:ℕ→ℚ)(db dp cash:ℚ):Prop :=
 2048<=yDegree x /\
 51*db+32*dp<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1) /\
 41*db+26*dp<=13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1) /\
 22322*db+14000*dp<=7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1) /\
 126*db+125*dp<=(21)*(x 10/2)+(104)*uDegree x+(-99)*yDegree x+(20)*(qDegree x-x 14)+(-99)*qDegree x+(102)*(x 4+x 5)+(-99)*x 6+(100)*(-128)+(100)*1+(11)*(cash+2*dp)
def uBSB(x:ℕ→ℚ)(db dp cash:ℚ):Prop :=
 4096<=yDegree x /\
 35*db+22*dp<=11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16) /\
 35*db+22*dp<=11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16) /\
 484*db+304*dp<=152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16) /\
 4232*db+4231*dp<=(762)*(x 10/2)+(3469)*uDegree x+(-4224)*yDegree x+(761)*(qDegree x-x 14)+(-3464)*qDegree x+(10002)*(x 4+x 5)+(-3459)*x 6+(3464)*(-16)+(652)*(cash+2*dp)
def uBSG(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 32<=yDegree x /\
 0<=7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14 /\
 64*db+40*dp<=20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40 /\
 0<=39*(x 10/2)+39*uDegree x-77*yDegree x-7*(qDegree x-x 14)-36*qDegree x+100*(x 4+x 5)-100*x 6-78+65*x 5
def uwU(x:ℕ→ℚ)(z db dp dt cash:ℚ):Prop :=
 (12149*db+12146*dp<=(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash/\14*db+13*dp<=3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash/\(uBSF x z db dp dt cash/\46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash)) \/
 (41*db+26*dp<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1)/\45*db+28*dp<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1)/\(uBSI x db dp/\((0<=(125)*(x 10/2)+(125)*uDegree x+(-71)*yDegree x+(-22)*(qDegree x-x 14)+(-125)*qDegree x+(262)*(x 4+x 5)+(-115)*x 5+(-250)*x 6+(125)*(-4)/\127*db+80*dp<=(40)*(x 10/2)+(40)*uDegree x+(-80)*yDegree x+(-7)*(qDegree x-x 14)+(-40)*qDegree x+(142)*(x 4+x 5)+(40)*(-4)/\11601*db+7816*dp<=(3404)*(x 10/2)+(4412)*uDegree x+(-2458)*yDegree x+(-381)*(qDegree x-x 14)+(-4397)*qDegree x+(10005)*(x 4+x 5)+(-9382)*x 6+(4400)*(-4)+1000*(cash+2*dp)/\192*db+120*dp<=(60)*(x 10/2)+(60)*uDegree x+(-29)*yDegree x+(-12)*(qDegree x-x 14)+(-58)*qDegree x+(72)*(x 4+x 5)+(-240)*x 6+(60)*(-4)/\112*db+70*dp<=(35)*(x 10/2)+(35)*uDegree x+(-14)*yDegree x+(-7)*(qDegree x-x 14)+(-34)*qDegree x+(42)*(x 4+x 5)+(-140)*x 6+(35)*(-4)/\10881*db+6802*dp<=(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4)/\16*db+10*dp<=5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash/\96*db+60*dp<=30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4)/\1272*db+883*dp<=(363)*(x 10/2)+(520)*uDegree x+(-263)*yDegree x+(-26)*(qDegree x-x 14)+(-514)*qDegree x+(1002)*(x 4+x 5)+(-999)*x 6+(515)*(-4)+(22)*(cash+2*dp))\/427*db+317*dp<=(117)*(x 10/2)+(200)*uDegree x+(-176)*yDegree x+(7)*(qDegree x-x 14)+(-200)*qDegree x+(402)*(x 4+x 5)+(-217)*x 6+(200)*(-8)+(14)*(cash+2*dp)/\217*db+147*dp<=(64)*(x 10/2)+(83)*uDegree x+(-27)*yDegree x+(-6)*(qDegree x-x 14)+(-83)*qDegree x+(155)*(x 4+x 5)+(-210)*x 6+(83)*(-8)+(2)*(cash+2*dp)/\55*db+38*dp<=(16)*(x 10/2)+(22)*uDegree x+(-13)*yDegree x+(-1)*(qDegree x-x 14)+(-22)*qDegree x+(48)*(x 4+x 5)+(-40)*x 6+(22)*(-8)+(1)*(cash+2*dp)/\8007*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8)/\7976*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8)/\196044*db+196041*dp<=(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash/\441*db+285*dp<=135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash/\116577*db+77514*dp<=(34946)*(x 10/2)+(42568)*uDegree x+(-23215)*yDegree x+(-4117)*(qDegree x-x 14)+(-42562)*qDegree x+(100002)*(x 4+x 5)+(-95795)*x 6+(42563)*(-8)+(521)*(cash+2*dp)))) \/
 (0<=(20)*(x 10/2)+(18)*uDegree x+(-38)*yDegree x+(-4)*(qDegree x-x 14)+(-18)*qDegree x+(111)*(x 4+x 5)+(-111)*x 5+(18)*(-16)+(51)*((yDegree x+44)/2)/\756*db+520*dp<=(220)*(x 10/2)+(300)*uDegree x+(-501)*yDegree x+(-16)*(qDegree x-x 14)+(-300)*qDegree x+(511)*(x 4+x 5)+(-957)*x 6+(300)*(-16)+(635)*((yDegree x+44)/2)+(13)*(cash+2*dp)/\84*db+59*dp<=(24)*(x 10/2)+(35)*uDegree x+(-35)*yDegree x+(-1)*(qDegree x-x 14)+(-35)*qDegree x+(71)*(x 4+x 5)+(-74)*x 6+(35)*(-16)+(40)*((yDegree x+44)/2)+(2)*(cash+2*dp)/\64*db+43*dp<=(19)*(x 10/2)+(24)*uDegree x+(-43)*yDegree x+(-2)*(qDegree x-x 14)+(-24)*qDegree x+(50)*(x 4+x 5)+(-51)*x 6+(24)*(-16)+(41)*(((yDegree x)+44)/2)+(1)*cash/\5441*db+5438*dp<=(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash/\16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash/\(uBSA x db dp/\(62*db+40*dp<=19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash))) \/
 (97*db+97*dp<=(17)*(x 10/2)+(80)*uDegree x+(-97)*yDegree x+(17)*(qDegree x-x 14)+(-80)*qDegree x+(291)*(x 4+x 5)+(80)*(-32)+(155)*(yDegree x/3)+(10)*cash/\17*db+17*dp<=(3)*(x 10/2)+(14)*uDegree x+(3)*(qDegree x-x 14)+(-14)*qDegree x+(68)*(x 4+x 5)+(-25)*x 6+(14)*(-32)+(9)*(yDegree x/3)+(2)*cash/\7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3)/\7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3)/\uBSE x db dp/\(39*db+39*dp<=7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash)) \/
 (0<=(30)*(x 10/2)+(29)*uDegree x+(-57)*yDegree x+(-6)*(qDegree x-x 14)+(-28)*qDegree x+(188)*(x 4+x 5)+(-178)*x 5+(-114)*x 6+(29)*(-64)+(83)*(yDegree x/4)/\7978*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4)/\38*db+24*dp<=(12)*(x 10/2)+(12)*uDegree x+(-24)*yDegree x+(-2)*(qDegree x-x 14)+(-12)*qDegree x+(14)*(x 4+x 5)+(-40)*x 6+(12)*(-64)+(33)*((yDegree x)/4)/\12138*db+12137*dp<=(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash/\16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash/\(uBSC x db dp/\(78*db+53*dp<=23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash))) \/
 (0<=(60)*(x 10/2)+(59)*uDegree x+(-117)*yDegree x+(-11)*(qDegree x-x 14)+(-58)*qDegree x+(81)*(x 4+x 5)+(-71)*x 5+(-234)*x 6+(59)*(-128)/\uBSJ x db dp cash/\46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash) \/
 (2897282*db+2000000*dp<=(845396)*(x 10/2)+(1154604)*uDegree x+(-1371439)*yDegree x+(-51886)*(qDegree x-x 14)+(-1154600)*qDegree x+(2279847)*(x 4+x 5)+(-3634330)*x 6+(1154602)*(-16)+(42342)*(cash+2*dp)/\62*db+43*dp<=(18)*(x 10/2)+(25)*uDegree x+(-29)*yDegree x+(-1)*(qDegree x-x 14)+(-25)*qDegree x+(55)*(x 4+x 5)+(-57)*x 6+(25)*(-16)+(1)*(cash+2*dp)/\118*db+80*dp<=(35)*(x 10/2)+(45)*uDegree x+(-78)*yDegree x+(-3)*(qDegree x-x 14)+(-45)*qDegree x+(96)*(x 4+x 5)+(-94)*x 6+(45)*(-16)+(2)*cash/\7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16)/\7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16)/\22*db+14*dp<=7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1)/\22*db+14*dp<=7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1)/\(uBSB x db dp cash/\46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash)) \/
 0<=(60)*(x 10/2)+(60)*uDegree x+(-46)*yDegree x+(-14)*(qDegree x-x 14)+(-57)*qDegree x+(149)*(x 4+x 5)+(-74)*x 5+(-120)*x 6+(60)*(-2)/\385*db+262*dp<=(112)*(x 10/2)+(150)*uDegree x+(-62)*yDegree x+(-11)*(qDegree x-x 14)+(-150)*qDegree x+(260)*(x 4+x 5)+(150)*(-2)+(11)*(cash+2*dp)/\144*db+90*dp<=(45)*(x 10/2)+(45)*uDegree x+(-36)*yDegree x+(-9)*(qDegree x-x 14)+(-45)*qDegree x+(119)*(x 4+x 5)+(-125)*x 6+(45)*(-2)/\135*db+90*dp<=(40)*(x 10/2)+(50)*uDegree x+(-25)*yDegree x+(-5)*(qDegree x-x 14)+(-50)*qDegree x+(90)*(x 4+x 5)+(-116)*x 6+(50)*(-2)+(4)*(cash+2*dp)/\15061*db+10686*dp<=(4245)*(x 10/2)+(6441)*uDegree x+(-3179)*yDegree x+(-130)*(qDegree x-x 14)+(-6426)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(6429)*(-2)+1094*(cash+2*dp)/\uBSG x db dp
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLLBill69
section ProofsOrderBills69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
def e8JointBudget(x:ℕ→ℚ):ℚ :=
 x 10+x 14-qDegree x-(4*x 6-2*x 5-3*x 4)
def e8JointRate(x:ℕ→ℚ)(z:ℚ):ℚ :=
 2*(31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+
     67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*(x 8-z)+7118*((x 18-x 19)/2+yDegree x/4)+
     2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+1636*x 9)+
 3*(10009*(x 4+x 5)-6585*x 5-9998*x 6+5827*(x 10/2)+2478*uDegree x+4881*yDegree x-
     4177*(qDegree x-x 14)-801*qDegree x+67*(x 8-z)+1265*((x 18-x 19)/2+yDegree x/4))
def e8Joint(x:ℕ→ℚ)(z:ℚ):Prop :=
 0<=e8JointRate x z+5922*(x 8-z)+802*e8JointBudget x /\
 0<=e8JointRate x z+4300*(x 8-z)+802*e8JointBudget x+3244*x 20
def F2Axis76(x:ℕ→ℚ)(j:ℚ):Prop :=
 63*yDegree x<=4194304+268*((x 18-x 19)/2) \/
 128*j<=4194304+65*yDegree x+12*((x 18-x 19)/2)
def F2Step76(x:ℕ→ℚ)(j:ℚ):Prop :=
 301*yDegree x<=20971520+236*((x 18-x 19)/2) \/
 2560*j<=20971520+1923*yDegree x+52*((x 18-x 19)/2)
def F2ShortSurface76(x:ℕ→ℚ)(z j:ℚ):Prop :=
 (0<=6*(x 10/2)+3*uDegree x+1*yDegree x-2*(qDegree x-x 14)-4*qDegree x+12*(x 4+x 5)-1*x 5-11*x 6+1*(x 8-z)+1*(((x 18-x 19)/2)+yDegree x/4)+2*j) /\
 (0<=(162000009)*(x 4+x 5)+(30548997)*(x 5)+(-149454771)*(x 6)+(72998221)*(x 10/2)+(54000008)*(uDegree x)+(18998218)*(yDegree x)+(-16003566)*(qDegree x-x 14)+(-72998215)*(qDegree x)+(13008915)*(x 8-z)+(72998217)*(0)+(16003566)*((x 18-x 19)/2+yDegree x/4)+(45016047)*j) /\
 (0<=(20)*(x 4+x 5)+(-12)*x 5+(-9)*x 6+(4)*(x 10/2)+(3)*uDegree x+(1)*yDegree x+(-1)*(qDegree x-x 14)+(-4)*qDegree x+(1)*(((x 18-x 19)/2)+yDegree x/4)+(3)*j+(1)*(x 8-z))
def e8GlobalPrice(x:ℕ→ℚ)(z:ℚ):Prop :=
 0<=x 22/\0<=61*(x 10/2)+28*uDegree x-29*yDegree x-42*(qDegree x-x 14)-11*qDegree x+
  127*(x 4+x 5)-24*x 5-122*x 6+(x 8-z)+13*((x 18-x 19)/2+yDegree x/4)+
  14*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+22*x 20+24*x 22+8*x 24
def e8SharedPrice(x:ℕ→ℚ)(z:ℚ):Prop :=
 ∃ cr mk pu ou j8:ℚ,
  0<=mk/\cr<=x 20/\cr<=j8/\j8<=yDegree x /\
  96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2) /\
  4*mk+2*pu<=x 8-z/\mk+2*pu+3*ou<=e8JointBudget x /\
  mk<=x 22/\pu<=x 24/\ou<=x 25 /\
  0<=(127)*(x 4+x 5)+(-22)*x 5+(-142)*x 6+(63)*(x 10/2)+(32)*uDegree x+(-21)*yDegree x+(-45)*(qDegree x-x 14)+(-13)*qDegree x+(8)*(x 8-z)+(13)*0+(13)*((x 18-x 19)/2+yDegree x/4)+(23)*j8+(1)*cr+(7)*mk+(13)*pu+(2)*x 9 /\
  0<=(127)*(x 4+x 5)+(-18)*x 5+(-132)*x 6+(61)*(x 10/2)+(31)*uDegree x+(-26)*yDegree x+(-44)*(qDegree x-x 14)+(-12)*qDegree x+(5)*(x 8-z)+(12)*0+(14)*((x 18-x 19)/2+yDegree x/4)+(22)*j8+(13)*cr+(7)*mk+(6)*pu+(6)*ou+(1)*x 9 /\
  0<=(2405928125)*(x 4+x 5)+(-153185516)*x 5+(-2199133944)*x 6+(1130744506)*(x 10/2)+(596444673)*uDegree x+(-163895825)*yDegree x+(-843997431)*(qDegree x-x 14)+(-221549490)*qDegree x+(85480000)*(x 8-z)+(221549490)*0+(264120438)*((x 18-x 19)/2+yDegree x/4)+(373373934)*cr+(153185516)*mk+(199762774)*pu+(187600720)*ou+(29009481)*x 9 /\
  0<=200004*(x 4+x 5)+(-118455)*(x 5)+(-96182)*(x 6)+48288*(x 10/2)+25259*(uDegree x)+(-8002)*(yDegree x)+(-31449)*(qDegree x-x 14)+(-11966)*(qDegree x)+7097*(x 8)+(-7097)*z+11967*0+7307*((x 18-x 19)/2+yDegree x/4) /\
  0<=400004*(x 4+x 5)+(-284074)*(x 5)+(-113029)*(x 6)+56198*(x 10/2)+34047*(uDegree x)+(-9171)*(yDegree x)+(-39004)*(qDegree x-x 14)+(-15425)*(qDegree x)+2479*(x 8)+(-2479)*z+15426*0+10907*((x 18-x 19)/2+yDegree x/4)+3323*cr+22362*pu+16513*ou /\
  0<=500004*(x 4+x 5)+(-251293)*(x 5)+(-240297)*(x 6)+125540*(x 10/2)+67922*(uDegree x)+(-19236)*(yDegree x)+(-92262)*(qDegree x-x 14)+(-25617)*(qDegree x)+6509*(x 8)+(-6509)*z+25618*0+29494*((x 18-x 19)/2+yDegree x/4)+43669*cr+22649*mk+22903*pu+36011*ou /\
  0<=10*(x 4+x 5)+9*(x 5)-8*(x 6)+3*(x 10/2)+3*(x 17+x 15-x 19)-1*((x 15-2*x 19))-3*((524288+(x 18-x 19)/2)-x 14)-1*((524288+(x 18-x 19)/2))+2*((x 18-x 19)/2+(x 15-2*x 19)/4)+3*(j8)+6*(mk)+4*(pu)+6*(ou) /\
  0<=37*(x 4+x 5)-2*(x 5)-36*(x 6)+16*(x 10/2)+11*(x 17+x 15-x 19)-16*((x 15-2*x 19))-16*((524288+(x 18-x 19)/2)-x 14)-2*((524288+(x 18-x 19)/2))+2*(x 8-z)+8*((x 18-x 19)/2+(x 15-2*x 19)/4)+30*(j8)+5*(cr)+2*(mk)+10*(pu)+22*(ou) /\
  0<=103*(x 4+x 5)-11*(x 5)-102*(x 6)+53*(x 10/2)+28*(x 17+x 15-x 19)-22*((x 15-2*x 19))-35*((524288+(x 18-x 19)/2)-x 14)-13*((524288+(x 18-x 19)/2))+3*(x 8-z)+9*((x 18-x 19)/2+(x 15-2*x 19)/4)+14*(j8)+1*(cr)+1*(mk)+14*(pu)+2*(ou)
abbrev lowCaseE8x78(x:ℕ→ℚ)(z:ℚ):Prop:=((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x)\/(59920<=yDegree x/\(0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20))\/(yDegree x<=59920/\((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9)\/((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)/\0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))/\0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)/\0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)/\e8Joint x z/\e8GlobalPrice x z/\e8SharedPrice x z)/\(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25)))))
inductive Bill (x:ℕ→ℚ)(z:ℚ):Prop where
 | sm0 (row:0<=613*uDegree x-512*yDegree x-700*(qDegree x-x 14)+44*(x 8-z)+788*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)+184*x 5-1000*x 6+300*x 9):Bill x z
 | sm1 (row:0<=154*(x 10/2)+491*uDegree x-237*yDegree x-418*(qDegree x-x 14)+54*(x 8-z)+191*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)-154*x 5-783*x 6+21*x 8):Bill x z
 | sp (row:0<=43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | uAE6 (cap74:((0<=(74)*(x 4+x 5)+(-20)*(x 5)+(-65)*(x 6)+(36)*(x 10/2)+(9)*(uDegree x)+(-3)*(yDegree x)+(-18)*((qDegree x)-x 14)+(-9)*((qDegree x))+(3)*(x 8-z)+(5)*((x 18-x 19)/2+(yDegree x)/4)+(6)*(0))\/0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)\/0<=(598)*(x 4+x 5)+(-292)*(x 5)+(-320)*(x 6)+(114)*(x 10/2)+(115)*(uDegree x)+(-93)*(yDegree x)+(-103)*(qDegree x-x 14)+(-46)*(qDegree x)+(46)*(((x 18-x 19)/2+yDegree x/4))+(35)*(x 9)+(15)*(x 8-z)+(46)*(0)))(ht:4*((x 18-x 19)/2)+8<=yDegree x)(e0:124000<=yDegree x)(row:0<=24*(x 10/2)+6*uDegree x-6*yDegree x-14*(qDegree x-x 14)-4*qDegree x+56*(x 4+x 5)-15*x 5-39*x 6+3*(x 8-z)+4*(((x 18-x 19)/2)+yDegree x/4)+2*x 9):Bill x z
 | uAE5 (cap74:((0<=(74)*(x 4+x 5)+(-20)*(x 5)+(-65)*(x 6)+(36)*(x 10/2)+(9)*(uDegree x)+(-3)*(yDegree x)+(-18)*((qDegree x)-x 14)+(-9)*((qDegree x))+(3)*(x 8-z)+(5)*((x 18-x 19)/2+(yDegree x)/4)+(6)*(0))\/0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)\/0<=(598)*(x 4+x 5)+(-292)*(x 5)+(-320)*(x 6)+(114)*(x 10/2)+(115)*(uDegree x)+(-93)*(yDegree x)+(-103)*(qDegree x-x 14)+(-46)*(qDegree x)+(46)*(((x 18-x 19)/2+yDegree x/4))+(35)*(x 9)+(15)*(x 8-z)+(46)*(0)))(ht:4*((x 18-x 19)/2)+8<=yDegree x)(e0:yDegree x<=124000)(row:0<=(76)*(x 4+x 5)+(-13)*(x 5)+(-69)*(x 6)+(37)*(x 10/2)+(13)*(uDegree x)+(-1)*(yDegree x)+(-24)*((qDegree x)-x 14)+(-7)*((qDegree x))+(4)*(x 8-z)+(9)*((x 18-x 19)/2+(yDegree x)/4)+(1)*(0)):Bill x z
 | uAE4 (j:ℚ)(cap74:((0<=(74)*(x 4+x 5)+(-20)*(x 5)+(-65)*(x 6)+(36)*(x 10/2)+(9)*(uDegree x)+(-3)*(yDegree x)+(-18)*((qDegree x)-x 14)+(-9)*((qDegree x))+(3)*(x 8-z)+(5)*((x 18-x 19)/2+(yDegree x)/4)+(6)*(0))\/0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)\/((0<=(598)*(x 4+x 5)+(-292)*(x 5)+(-320)*(x 6)+(114)*(x 10/2)+(115)*(uDegree x)+(-93)*(yDegree x)+(-103)*(qDegree x-x 14)+(-46)*(qDegree x)+(46)*(((x 18-x 19)/2+yDegree x/4))+(35)*(x 9)+(15)*(x 8-z)+(46)*(0))/\(0<=(33)*(x 4+x 5)+(-17)*(x 5)+(-17)*(x 6)+(7)*(x 10/2)+(7)*(uDegree x)+(-5)*((qDegree x)-x 14)+(-4)*((qDegree x))+(2)*(x 8-z)+(2)*((x 18-x 19)/2+(yDegree x)/4)+(1)*(0)+(3)*(0)))))(short76:239*yDegree x<=16777216+196*((x 18-x 19)/2))(ht:4*((x 18-x 19)/2)+8<=yDegree x)(e0:59*yDegree x<=4194400+52*((x 18-x 19)/2))
  (j48:48*j<=2097152+8*((x 18-x 19)/2)+17*yDegree x)
  (axis:F2Axis76 x j)(step:F2Step76 x j)(rows:F2ShortSurface76 x z j):Bill x z
 | uAE3 (cap74:(0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)\/0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)\/((0<=(32)*(x 4+x 5)+(-6)*(x 5)+(-36)*(x 6)+(8)*(x 10/2)+(13)*(uDegree x)+(-13)*(yDegree x)+(-12)*((qDegree x)-x 14)+(-3)*((qDegree x))+(2)*(x 8-z)+(8)*((x 18-x 19)/2+(yDegree x)/4)+(2)*(x 9)+(16)*((2097152+130*(yDegree x)+12*((x 18-x 19)/2))/240)+(4)*((4*(x 18-x 19)+(yDegree x))/16))/\(0<=(597)*(x 4+x 5)+(-152)*(x 5)+(-495)*(x 6)+(104)*(x 10/2)+(224)*(uDegree x)+(-260)*(yDegree x)+(-188)*(qDegree x-x 14)+(-52)*(qDegree x)+(126)*(((x 18-x 19)/2+yDegree x/4))+(214)*(((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))+(70)*(x 9)+(46)*(x 8-z)+(52)*(0)))))(ht:4*((x 18-x 19)/2)+8<=yDegree x)(e0:yDegree x<=124000)(row:0<=(1188)*(x 4+x 5)+(-363)*x 5+(-897)*x 6+(334)*(x 10/2)+(264)*uDegree x+(-434)*yDegree x+(-346)*(qDegree x-x 14)+(-82)*qDegree x+(217)*(((x 18-x 19)/2)+yDegree x/4)+(402)*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+(126)*x 9+(88)*(x 8-z)):Bill x z
 | f3log73 (row:0<=29*(x 4+x 5)-28*x 6+9*(x 10/2)+13*uDegree x-6*yDegree x-5*(qDegree x-x 14)-9*qDegree x+((x 18-x 19)/2+yDegree x/4)+x 9+2*(x 8-z)):Bill x z
 | f3flat73 (row:0<=1485036*(x 4+x 5)-1406020*(x 6)+374585*(x 10/2)+846610*(uDegree x)-353635*(yDegree x)-334454*(qDegree x-x 14)-374585*(qDegree x)+55774*((x 18-x 19)/2+yDegree x/4)-59195*(x 9)+4766*(x 16-(x 17-x 19)/2-1)):Bill x z
 | f3zero73 (row:0<=92000*(x 4+x 5)-108053*(x 6)+30000*(x 10/2)+59300*(uDegree x)-29300*(yDegree x)-3400*(qDegree x-x 14)-55225*(qDegree x)+2000*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uACq (row:0<=46176*(x 4+x 5)-48400*(x 6)+7900*(x 10/2)+32100*(uDegree x)-14381*(yDegree x)-6676*(qDegree x-x 14)-17719*(qDegree x)):Bill x z
 | uACp (row:0<=(77)*(x 4+x 5)+(-26)*(x 5)+(-55)*(x 6)+(25)*(x 10/2)+(16)*(uDegree x)+(-6)*(yDegree x)+(-12)*(qDegree x-x 14)+(-13)*(qDegree x)+(3)*(x 8-z)+(3)*((x 18-x 19)/2+yDegree x/4)\/0<=(36)*(x 4+x 5)+(-37)*(x 6)+(16)*(x 10/2)+(16)*(uDegree x)+(-6)*(yDegree x)+(-10)*(qDegree x-x 14)+(-10)*(qDegree x)+(2)*(x 8-z)+(3)*((x 18-x 19)/2+yDegree x/4)\/0<=(2949)*(x 4+x 5)+(-1485)*(x 5)+(-1424)*(x 6)+(707)*(x 10/2)+(460)*(uDegree x)+(-154)*(yDegree x)+(-404)*(qDegree x-x 14)+(-306)*(qDegree x)+(116)*(x 8-z)+(100)*((x 18-x 19)/2+yDegree x/4)\/0<=(667)*(x 4+x 5)+(-171)*(x 5)+(-538)*(x 6)+(263)*(x 10/2)+(151)*(uDegree x)+(-52)*(yDegree x)+(-120)*(qDegree x-x 14)+(-132)*(qDegree x)+(28)*(x 8-z)+(26)*((x 18-x 19)/2+yDegree x/4)\/0<=(100)*(x 4+x 5)+(-39)*(x 5)+(-71)*(x 6)+(34)*(x 10/2)+(25)*(uDegree x)+(-9)*(yDegree x)+(-20)*(qDegree x-x 14)+(-16)*(qDegree x)+(3)*(x 8-z)+(5)*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uAQI (row:0<=55100*(x 4+x 5)-54813*(x 6)+24900*(x 10/2)+20400*(uDegree x)-9100*(yDegree x)-4400*(qDegree x-x 14)-23200*(qDegree x)):Bill x z
 | uAQJ (row:0<=18302038941*(x 4+x 5)-9437893904*(x 5)-15299719616*(x 6)+4718946952*(x 10/2)+8136035797*(uDegree x)-3417088845*(yDegree x)-3172846107*(qDegree x-x 14)-4718946952*(qDegree x)+241933251*(x 8)-241933251*(z)+569129893*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uAQK (cap74:((0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0)))(jet6:(0<=(700)*(x 4+x 5)+(-115)*(x 5)+(-562)*(x 6)+(170)*(x 10/2)+(292)*(uDegree x)+(-122)*(yDegree x)+(-111)*(qDegree x-x 14)+(-170)*(qDegree x)+(15)*((x 18-x 19)/2+yDegree x/4)\/0<=(82)*(x 4+x 5)+(-14)*(x 5)+(-85)*(x 6)+(35)*(x 10/2)+(35)*(uDegree x)+(-16)*(yDegree x)+(-9)*(qDegree x-x 14)+(-34)*(qDegree x)+(10)*(x 8-z)+(3)*((x 18-x 19)/2+yDegree x/4)+(58)*((x 18-x 19)/2)))(k78:0<=9*(x 4+x 5)-16*x 6+8*(x 10/2)+5*uDegree x+2*yDegree x-1*(qDegree x-x 14)-7*qDegree x)(row:0<=10009*(x 4+x 5)+564*x 5+(-9998)*x 6+3283*(x 10/2)+4991*uDegree x+(-2092)*yDegree x+(-1724)*(qDegree x-x 14)+(-3277)*qDegree x+101*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | hPayNon73 (row:0<=10009*(x 4+x 5)-1408*(x 5)-8131*(x 6)+3162*(x 10/2)+2835*(uDegree x)-1142*(yDegree x)-1083*(qDegree x-x 14)-3021*(qDegree x)+737*(x 9)):Bill x z
 | hPayNo73 (row:0<=800*(x 4+x 5)-1452*(x 6)+400*(x 10/2)+800*(uDegree x)-400*(yDegree x)-775*(qDegree x)):Bill x z
 | hPayYes73 (row:0<=(96)*(x 4+x 5)+(-14)*(x 5)+(-84)*(x 6)+(41)*(x 10/2)+(28)*(uDegree x)+(-14)*(yDegree x)+(-1)*(qDegree x-x 14)+(-41)*(qDegree x)+(14)*(0)+(27)*(0)):Bill x z
 | z5PayYes73 (row:0<=28*(x 4+x 5)-54*x 6+14*(x 10/2)+32*uDegree x-16*yDegree x-28*qDegree x-x 9\/0<=(2254)*(x 4+x 5)+(190)*(x 5)+(-3000)*(x 6)+(585)*(x 10/2)+(2229)*(uDegree x)+(-1026)*(yDegree x)+(-355)*(qDegree x-x 14)+(-1170)*(qDegree x)+(585)*(0)+(585)*(0)+(-309)*(x 9)):Bill x z
 | uAQG (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))))(j8:ℚ)(bj:j8<=yDegree x)(fee:96*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))(guard:yDegree x<=25856\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/5*j8<=71546+2*yDegree x)(row:0<=(100)*(x 4+x 5)+(-49)*(x 5)+(-49)*(x 6)+(23)*(x 10/2)+(18)*(uDegree x)+(-31)*(yDegree x)+(-11)*(qDegree x-x 14)+(-15)*(qDegree x)+(7)*((x 18-x 19)/2+yDegree x/4)+(16)*(0)+(39)*(j8)+(4)*((((x 18-x 19)/2+yDegree x/4)/8+16+((x 18-x 19)/2)*4/8))\/0<=(37)*(x 4+x 5)+(-21)*(x 5)+(-24)*(x 6)+(10)*(x 10/2)+(10)*(uDegree x)+(-18)*(yDegree x)+(2)*(qDegree x-x 14)+(-15)*(qDegree x)+(1)*(x 8-z)+(8)*((x 18-x 19)/2+yDegree x/4)+(20)*(0)+(22)*(j8)\/0<=(41)*(x 4+x 5)+(-21)*(x 5)+(-17)*(x 6)+(6)*(x 10/2)+(9)*(uDegree x)+(-15)*(yDegree x)+(5)*(qDegree x-x 14)+(-17)*(qDegree x)+(17)*((x 18-x 19)/2+yDegree x/4)+(14)*(j8)):Bill x z
 | uAQF (cap74:(8*66930<=8*yDegree x+(x 18-x 19)/2/\(x 10+6<=2*x 1\/2*x 1<=x 10+4)))(row:0<=(700)*(x 4+x 5)+(-329)*(x 5)+(-371)*(x 6)+(253)*(x 10/2)+(68)*(uDegree x)+(-316)*(yDegree x)+(-118)*(qDegree x-x 14)+(-39)*(qDegree x)+(6)*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | u3lo63 (j8:ℚ)(cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0/\0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0/\0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0)/\0<=(280)*(x 4+x 5)+(-88)*(x 5)+(-199)*(x 6)+(92)*(x 10/2)+(75)*(uDegree x)+(-167)*(yDegree x)+(-53)*(qDegree x-x 14)+(-52)*(qDegree x)+(28)*(0)+(13)*((x 18-x 19)/2+yDegree x/4)+(199)*(j8)+(64)*((2*(x 18-x 19)+yDegree x)/32)+(0)*(0)+(33)*(x 25)/\(38464<=yDegree x\/0<=(23926)*(x 4+x 5)+(-8489)*(x 5)+(-14797)*(x 6)+(6755)*(x 10/2)+(5681)*(uDegree x)+(-5450)*(yDegree x)+(-4146)*(qDegree x-x 14)+(-3429)*(qDegree x)+(1841)*(0)+(667)*((x 18-x 19)/2+yDegree x/4)+(4913)*((2*(x 18-x 19)+yDegree x)/32)+(3535)*(x 25)+(2039)*((2*(x 18-x 19)+yDegree x)/32)+(116)*(x 8-z)+(3732)*(j8)+(1)*(0)/\(0<=(15000)*(x 4+x 5)+(-5560)*(x 5)+(-8872)*(x 6)+(3994)*(x 10/2)+(3501)*(uDegree x)+(-1102)*(yDegree x)+(-2659)*(qDegree x-x 14)+(-1914)*(qDegree x)+(914)*(0)+(424)*((x 18-x 19)/2+yDegree x/4)+(3080)*((2*(x 18-x 19)+yDegree x)/32)+(2997)*(x 25)+(1240)*((2*(x 18-x 19)+yDegree x)/32)\/(0<=(3984)*(x 4+x 5)+(-1994)*(x 5)+(-1874)*(x 6)+(883)*(x 10/2)+(674)*(uDegree x)+(-189)*(yDegree x)+(-502)*(qDegree x-x 14)+(-447)*(qDegree x)+(197)*(0)+(91)*((x 18-x 19)/2+yDegree x/4)+(588)*((2*(x 18-x 19)+yDegree x)/32)+(209)*(x 25)+(156)*((2*(x 18-x 19)+yDegree x)/32)+(-2)*(j8)+(98)*(0)+(282)*(x 20)/\0<=x 22/\0<=x 24/\x 22<=x 5))))\/(0<=(3500)*(x 4+x 5)+(-1002)*(x 5)+(-2560)*(x 6)+(1020)*(x 10/2)+(1135)*(uDegree x)+(-2153)*(yDegree x)+(-730)*(qDegree x-x 14)+(-696)*(qDegree x)+(501)*(0)+(349)*((x 18-x 19)/2+yDegree x/4)+(3498)*(j8)+(520)*((2*(x 18-x 19)+yDegree x)/32)/\0<=(100)*(x 4+x 5)+(-50)*(x 5)+(-49)*(x 6)+(17)*(x 10/2)+(24)*(uDegree x)+(-8)*(yDegree x)+(-9)*(qDegree x-x 14)+(-16)*(qDegree x)+(6)*(0)+(1)*((x 18-x 19)/2+yDegree x/4)+(27)*((2*(x 18-x 19)+yDegree x)/32)/\0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32))))(fee:96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))(directFee:j8<=yDegree x)(cover:yDegree x<=25856\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/5*j8<=71546+2*yDegree x)(row:0<=3250*(x 10/2)+2750*uDegree x-6000*yDegree x-1750*(qDegree x-x 14)-2000*qDegree x+9884*(x 4+x 5)-2288*x 5-7116*x 6+7116*j8+625*((x 18-x 19)/2+yDegree x/4)+2000*(((x 18-x 19)/2+yDegree x/4)/8)):Bill x z
 | u3hi63 (high:59920<=yDegree x)(h75:8*65351<=8*yDegree x+(x 18-x 19)/2 \/ ∃ j8:ℚ,96*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2)/\0<=3250*(x 10/2)+2750*uDegree x-6000*yDegree x-1750*(qDegree x-x 14)-2000*qDegree x+9884*(x 4+x 5)-2288*x 5-7116*x 6+7116*j8+625*((x 18-x 19)/2+yDegree x/4)+2000*(((x 18-x 19)/2+yDegree x/4)/8))(row:0<=2098*(x 10/2)+1902*uDegree x-4000*yDegree x-926*(qDegree x-x 14)-1123*qDegree x+6344*(x 4+x 5)-1384*x 5-4680*x 6+1560*(((x 18-x 19)/2+yDegree x/4)/8)):Bill x z
 | e8lo63 (cap74:lowCaseE8x78 x z)(row0:0<=29*(x 10/2)+15*uDegree x-4*yDegree x-19*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+yDegree x/4))(row1:0<=10*(x 10/2)+3*uDegree x-1*yDegree x-8*(qDegree x-x 14)+26*(x 4+x 5)-10*x 5-10*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+10*x 20+8*x 22)(row2:0<=17*(x 10/2)+10*uDegree x-3*yDegree x-12*(qDegree x-x 14)-4*qDegree x+31*(x 4+x 5)-34*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 22+6*x 24+1*x 25)(row3:0<=9*(x 10/2)+4*uDegree x-2*yDegree x-8*(qDegree x-x 14)+17*(x 4+x 5)-1*x 5-2*x 6+5*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+9*x 20+2*x 22+1*x 25)(row4:0<=431*(x 10/2)+200*uDegree x-52*yDegree x-309*(qDegree x-x 14)-71*qDegree x+911*(x 4+x 5)-103*x 5-764*x 6+6*(x 8-z)+94*(((x 18-x 19)/2)+yDegree x/4)+155*x 20+103*x 22+28*x 24+34*x 25)(nn24:0<=x 24)(nn25:0<=x 25)(marked:x 22<=x 5):Bill x z
 | d8 (row:0<=3*(x 10/2)+10*uDegree x-5*yDegree x-8*(qDegree x-x 14)+4*((x 18-x 19)/2+yDegree x/4)+13*(x 4+x 5)+3*x 5-15*x 6+1*(x 8-z)):Bill x z
structure Account (x:ℕ→ℚ)(z:ℚ)(i b v k r e w g a z0 c:ℤ):Prop where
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
variable {x:ℕ→ℚ}{z:ℚ}{i b v k r e w g a z0 c d y:ℤ}
theorem Account.pzh(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){y:ℤ}(fy:y<=0)
 (pay:0<=167*k+248*(2*r+e)-104*e-83*(g-w)-167*g+452*i+70*b-503*v+15*a-15*z0+144*d+3*c+69*zd+23*y):(0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have fy:=Int.cast_le (R:=ℚ).mpr fy
 push_cast at fy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fy]
theorem Account.pu3a75(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){ht:ℤ}(fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)){tw:ℤ}(ftw:tw<=0)
 (pay:0<=(1000009)*(i)+(-240617)*(b)+(-711393)*(v)+(341864)*(k)+(257976)*(2*r+e)+(-176328)*(e)+(-169881)*(g-w)+(-200290)*(g)+(106962)*(d)+(54635)*(c)+(204005)*(j8)+(192951)*(ht)+(41946)*(tw)):(0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*((j8:ℚ))+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,fd,fht,ftw]
theorem Account.sumU9N(ac:Account x z i b v k r e w g a z0 c)
 {o9:ℤ}(fo:(o9:ℚ)<=x 25){d:ℤ}(fd:d<=0){ht:ℤ}(fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x)
 {m79:ℤ}(fm:(32:ℚ)*m79<=2*(x 18-x 19)+yDegree x)
 {j8 tw:ℤ}(ftw:tw<=0)
 (pay:0<=(23926)*(i)+(-8489)*(b)+(-14797)*(v)+(6755)*(k)+(5681)*(2*r+e)+(-5450)*(e)+(-4146)*(g-w)+(-3429)*(g)+(1841)*(d)+(667)*(c)+(4913)*(ht)+(3535)*(o9)+(2039)*(m79)+(116)*(a-z0)+(3732)*(j8)+(tw)):(0<=(23926)*(x 4+x 5)+(-8489)*(x 5)+(-14797)*(x 6)+(6755)*(x 10/2)+(5681)*(uDegree x)+(-5450)*(yDegree x)+(-4146)*(qDegree x-x 14)+(-3429)*(qDegree x)+(1841)*(0)+(667)*((x 18-x 19)/2+yDegree x/4)+(4913)*((2*(x 18-x 19)+yDegree x)/32)+(3535)*(x 25)+(2039)*((2*(x 18-x 19)+yDegree x)/32)+(116)*(x 8-z)+(3732)*((j8:ℚ))+(1)*(0)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,fm,fo,ftw]
theorem Account.sumN85H(ac:Account x z i b v k r e w g a z0 c)
 {o9:ℤ}(fo:(o9:ℚ)<=x 25){d:ℤ}(fd:d<=0){ht:ℤ}(fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x)
 {m79:ℤ}(fm:(32:ℚ)*m79<=2*(x 18-x 19)+yDegree x)
 (pay:0<=(15000)*(i)+(-5560)*(b)+(-8872)*(v)+(3994)*(k)+(3501)*(2*r+e)+(-1102)*(e)+(-2659)*(g-w)+(-1914)*(g)+(914)*(d)+(424)*(c)+(3080)*(ht)+(2997)*(o9)+(1240)*(m79)):(0<=(15000)*(x 4+x 5)+(-5560)*(x 5)+(-8872)*(x 6)+(3994)*(x 10/2)+(3501)*(uDegree x)+(-1102)*(yDegree x)+(-2659)*(qDegree x-x 14)+(-1914)*(qDegree x)+(914)*(0)+(424)*((x 18-x 19)/2+yDegree x/4)+(3080)*((2*(x 18-x 19)+yDegree x)/32)+(2997)*(x 25)+(1240)*((2*(x 18-x 19)+yDegree x)/32)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,fm,fo]
theorem Account.sumN85R(ac:Account x z i b v k r e w g a z0 c)
 {o9:ℤ}(fo:(o9:ℚ)<=x 25){d:ℤ}(fd:d<=0){ht:ℤ}(fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x)
 {m79:ℤ}(fm:(32:ℚ)*m79<=2*(x 18-x 19)+yDegree x)
 {j8 dt pd:ℤ}(fdt:dt<=0)(fp:(pd:ℚ)<=x 20)
 (pay:0<=(3984)*(i)+(-1994)*(b)+(-1874)*(v)+(883)*(k)+(674)*(2*r+e)+(-189)*(e)+(-502)*(g-w)+(-447)*(g)+(197)*(d)+(91)*(c)+(588)*(ht)+(209)*(o9)+(156)*(m79)+(-2)*(j8)+(98)*(dt)+(282)*(pd)):(0<=(3984)*(x 4+x 5)+(-1994)*(x 5)+(-1874)*(x 6)+(883)*(x 10/2)+(674)*(uDegree x)+(-189)*(yDegree x)+(-502)*(qDegree x-x 14)+(-447)*(qDegree x)+(197)*(0)+(91)*((x 18-x 19)/2+yDegree x/4)+(588)*((2*(x 18-x 19)+yDegree x)/32)+(209)*(x 25)+(156)*((2*(x 18-x 19)+yDegree x)/32)+(-2)*((j8:ℚ))+(98)*(0)+(282)*(x 20)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have fdt:=Int.cast_le (R:=ℚ).mpr fdt
 push_cast at fdt
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,fm,fo,fdt,fp]
theorem Account.sumU9P(ac:Account x z i b v k r e w g a z0 c)
 {o9:ℤ}(fo:(o9:ℚ)<=x 25){d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){ht:ℤ}(fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)){tw:ℤ}(ftw:tw<=0)
 (pay:0<=(280)*(i)+(-88)*(b)+(-199)*(v)+(92)*(k)+(75)*(2*r+e)+(-167)*(e)+(-53)*(g-w)+(-52)*(g)+(28)*(d)+(13)*(c)+(199)*(j8)+(64)*(ht)+(33)*o9):(0<=(280)*(x 4+x 5)+(-88)*(x 5)+(-199)*(x 6)+(92)*(x 10/2)+(75)*(uDegree x)+(-167)*(yDegree x)+(-53)*(qDegree x-x 14)+(-52)*(qDegree x)+(28)*(0)+(13)*((x 18-x 19)/2+yDegree x/4)+(199)*((j8:ℚ))+(64)*((2*(x 18-x 19)+yDegree x)/32)+(0)*(0)+(33)*(x 25)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,fd,fht,ftw,fo]
theorem Account.pu3a(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){ht:ℤ}(fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)){tw:ℤ}(ftw:tw<=0)
 (pay:0<=287*k+217*(2*r+e)-236*e-143*(g-w)-168*g+852*i-243*b-597*v+5*a-5*z0+90*d+46*c+54*zd+162*ht+259*j8+35*tw):(0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0/\0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht,jy,ftw]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht,jf,ftw]
theorem Account.pu3b(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){ht:ℤ}(fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)
 (pay:0<=10009*i+(-2284)*b+(-7241)*v+2794*k+3303*(2*r+e)+(-4907)*e+(-2284)*(g-w)+(-1622)*g+571*d+1096*c+6537*j8+2807*ht):(0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jy]
theorem Account.sumU9b80(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){ht:ℤ}(fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x)
 (pay:0<=(100)*(i)+(-50)*(b)+(-49)*(v)+(17)*(k)+(24)*(2*r+e)+(-8)*(e)+(-9)*(g-w)+(-16)*(g)+(6)*(d)+(c)+(27)*(ht)):(0<=(100)*(x 4+x 5)+(-50)*(x 5)+(-49)*(x 6)+(17)*(x 10/2)+(24)*(uDegree x)+(-8)*(yDegree x)+(-9)*(qDegree x-x 14)+(-16)*(qDegree x)+(6)*(0)+(1)*((x 18-x 19)/2+yDegree x/4)+(27)*((2*(x 18-x 19)+yDegree x)/32)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht]
theorem Account.sumU9b(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){ht:ℤ}(fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)
 (pay:0<=(3500)*(i)+(-1002)*(b)+(-2560)*(v)+(1020)*(k)+(1135)*(2*r+e)+(-2153)*(e)+(-730)*(g-w)+(-696)*(g)+(501)*(d)+(349)*(c)+(3498)*(j8)+(520)*(ht)):(0<=(3500)*(x 4+x 5)+(-1002)*(x 5)+(-2560)*(x 6)+(1020)*(x 10/2)+(1135)*(uDegree x)+(-2153)*(yDegree x)+(-730)*(qDegree x-x 14)+(-696)*(qDegree x)+(501)*(0)+(349)*((x 18-x 19)/2+yDegree x/4)+(3498)*((j8:ℚ))+(520)*((2*(x 18-x 19)+yDegree x)/32)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jy]
theorem Account.pz3(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=12*k+4*(2*r+e)-16*e-4*(g-w)-6*g+41*i-20*b-19*v+4*d+3*c+2*zd+19*j8):(0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf]
theorem Account.sm80W(ac:Account x z i b v k r e w g a z0 c)
 {dd:ℤ}(fd:dd<=0){md:ℤ}(fmd:(md:ℚ)<=x 9)
 (pay:0<=(74)*(i)+(-20)*(b)+(-65)*(v)+(36)*(k)+(9)*(2*r+e)+(-3)*(e)+(-18)*(g-w)+(-9)*(g)+(3)*(a-z0)+(5)*(c)+(6)*(dd)):0<=(74)*(x 4+x 5)+(-20)*(x 5)+(-65)*(x 6)+(36)*(x 10/2)+(9)*(uDegree x)+(-3)*(yDegree x)+(-18)*((qDegree x)-x 14)+(-9)*((qDegree x))+(3)*(x 8-z)+(5)*((x 18-x 19)/2+(yDegree x)/4)+(6)*(0):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at h fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fmd]
theorem Account.sm80N(ac:Account x z i b v k r e w g a z0 c)
 {dd:ℤ}(fd:dd<=0)
 (pay:0<=(76)*(i)+(-13)*(b)+(-69)*(v)+(37)*(k)+(13)*(2*r+e)+(-1)*(e)+(-24)*(g-w)+(-7)*(g)+(4)*(a-z0)+(9)*(c)+(1)*(dd)):0<=(76)*(x 4+x 5)+(-13)*(x 5)+(-69)*(x 6)+(37)*(x 10/2)+(13)*(uDegree x)+(-1)*(yDegree x)+(-24)*((qDegree x)-x 14)+(-7)*((qDegree x))+(4)*(x 8-z)+(9)*((x 18-x 19)/2+(yDegree x)/4)+(1)*(0):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at h fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd]
theorem Account.sm80C(ac:Account x z i b v k r e w g a z0 c)
 {dd:ℤ}(fd:dd<=0){tw:ℤ}(ftw:tw<=0)
 (pay:0<=(33)*(i)+(-17)*(b)+(-17)*(v)+(7)*(k)+(7)*(2*r+e)+(-5)*(g-w)+(-4)*(g)+(2)*(a-z0)+(2)*(c)+(1)*(dd)+(3)*(tw)):0<=(33)*(x 4+x 5)+(-17)*(x 5)+(-17)*(x 6)+(7)*(x 10/2)+(7)*(uDegree x)+(-5)*((qDegree x)-x 14)+(-4)*((qDegree x))+(2)*(x 8-z)+(2)*((x 18-x 19)/2+(yDegree x)/4)+(1)*(0)+(3)*(0):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at h fd ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,ftw]
theorem Account.sm80EH(ac:Account x z i b v k r e w g a z0 c)
 {ht:ℤ}(fht:(16:ℚ)*ht<=4*(x 18-x 19)+yDegree x){j8:ℤ}(jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2)){md:ℤ}(fmd:(md:ℚ)<=x 9)
 (pay:0<=(32)*(i)+(-6)*(b)+(-36)*(v)+(8)*(k)+(13)*(2*r+e)+(-13)*(e)+(-12)*(g-w)+(-3)*(g)+(2)*(a-z0)+(8)*(c)+(2)*(md)+(16)*(j8)+(4)*(ht)):0<=(32)*(x 4+x 5)+(-6)*(x 5)+(-36)*(x 6)+(8)*(x 10/2)+(13)*(uDegree x)+(-13)*(yDegree x)+(-12)*((qDegree x)-x 14)+(-3)*((qDegree x))+(2)*(x 8-z)+(8)*((x 18-x 19)/2+(yDegree x)/4)+(2)*(x 9)+(16)*((2097152+130*(yDegree x)+12*((x 18-x 19)/2))/240)+(4)*((4*(x 18-x 19)+(yDegree x))/16):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fht,jf,fmd]
theorem Account.sumF279C(ac:Account x z i b v k r e w g a z0 c)
 {md:ℤ}(fmd:(md:ℚ)<=x 9){tw:ℤ}(ftw:tw<=0)
 (pay:0<=(598)*(i)+(-292)*(b)+(-320)*(v)+(114)*(k)+(115)*(2*r+e)+(-93)*(e)+(-103)*(g-w)+(-46)*(g)+(46)*(c)+(35)*(md)+(15)*(a-z0)+(46)*(tw)):(0<=(598)*(x 4+x 5)+(-292)*(x 5)+(-320)*(x 6)+(114)*(x 10/2)+(115)*(uDegree x)+(-93)*(yDegree x)+(-103)*(qDegree x-x 14)+(-46)*(qDegree x)+(46)*(((x 18-x 19)/2+yDegree x/4))+(35)*(x 9)+(15)*(x 8-z)+(46)*(0)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at h ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fmd,ftw]
theorem Account.sumF279E(ac:Account x z i b v k r e w g a z0 c)
 {j8:ℤ}(jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2)){md:ℤ}(fmd:(md:ℚ)<=x 9){tw:ℤ}(ftw:tw<=0)
 (pay:0<=(597)*(i)+(-152)*(b)+(-495)*(v)+(104)*(k)+(224)*(2*r+e)+(-260)*(e)+(-188)*(g-w)+(-52)*(g)+(126)*(c)+(214)*(j8)+(70)*(md)+(46)*(a-z0)+(52)*(tw)):(0<=(597)*(x 4+x 5)+(-152)*(x 5)+(-495)*(x 6)+(104)*(x 10/2)+(224)*(uDegree x)+(-260)*(yDegree x)+(-188)*(qDegree x-x 14)+(-52)*(qDegree x)+(126)*(((x 18-x 19)/2+yDegree x/4))+(214)*(((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))+(70)*(x 9)+(46)*(x 8-z)+(52)*(0)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at h ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,jf,fmd,ftw]
theorem Account.pf2wa(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0)
 (pay:0<=12*k+3*(2*r+e)-e-6*(g-w)-3*g+25*i-7*b-18*v+a-z0+2*d+2*c):(0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd]
theorem Account.pf2wb(ac:Account x z i b v k r e w g a z0 c)
 {ht:ℤ}(fht:(16:ℚ)*ht<=4*(x 18-x 19)+yDegree x)
 (pay:0<=8*k+5*(2*r+e)-3*e-4*(g-w)-4*g+24*i-7*b-16*v+a-z0+2*c+6*ht):(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fht]
theorem Account.pf2fa(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){j8:ℤ}(jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=8*k+6*(2*r+e)-2*e-4*(g-w)-6*g+19*i-6*b-20*v+2*a-2*z0+4*d+3*c+8*j8):(0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,jf]
theorem Account.pf2fb(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){j8:ℤ}(jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=41*k+41*(2*r+e)-82*e-11*(g-w)-41*g+100*i+3*b-100*v+41*d+2*c+85*zd+97*j8):(0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf]
theorem Account.pf2fc0(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){ht:ℤ}(fht:(16:ℚ)*ht<=4*(x 18-x 19)+yDegree x){j8:ℤ}(jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2)){tw:ℤ}(ftw:tw<=0){md:ℤ}(fmd:(md:ℚ)<=x 9)
 (pay:0<=19*k+21*(2*r+e)-7*e-17*(g-w)-9*g+66*i-14*b-52*v+4*a-4*z0+d+8*c+3*ht+6*j8+6*tw+md):(0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jf,ftw,fmd]
theorem Account.pe8c1(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)
 (pay:0<=14*k+4*(2*r+e)-4*e-10*(g-w)-g+30*i-10*b-23*v+a-z0+d+4*c+2*zd+2*j8):(0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy]
theorem Account.pe8d(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){j8:ℤ}(jy:(j8:ℚ)<=yDegree x){cr:ℤ}(fcr:(cr:ℚ)<=x 20)
 (pay:0<=15*k+6*(2*r+e)-21*e-7*(g-w)-4*g+26*i-26*v+a-z0+4*d+2*c+zd+2*j8+4*cr):(0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr]
theorem Account.pe8df(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){j8:ℤ}(jy:(j8:ℚ)<=yDegree x){md:ℤ}(fmd:(md:ℚ)=x 9)
 (pay:0<=4*k+8*(2*r+e)-6*e-5*(g-w)-g+12*i-11*v+a-z0+d+2*c+6*j8-3*md):(0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,jy,fmd]
theorem Account.pe8dn189(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)){cr:ℤ}(fcr:(cr:ℚ)<=x 20){mk:ℤ}(fmk:(mk:ℚ)<=x 22){pu:ℤ}(fpu:(pu:ℚ)<=x 24){ou:ℤ}(fou:(ou:ℚ)<=x 25){ch:ℤ}(fch:(ch:ℚ)<=x 9)
 (pay:0<=(1000009)*(i)+(-387640)*(b)+(-360789)*(v)+(370936)*(k)+(121473)*(2*r+e)+(-43360)*(e)+(-312004)*(g-w)+(-101)*(g)+(44984)*(a-z0)+(103)*(d)+(121310)*(c)+(396578)*(cr)+(316209)*(mk)+(13869)*(ou)+(10455)*(ch)):(0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn191(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)){cr:ℤ}(fcr:(cr:ℚ)<=x 20){mk:ℤ}(fmk:(mk:ℚ)<=min (x 22) ((x 8-z)/4)){pu:ℤ}(fpu:(pu:ℚ)<=x 24){ou:ℤ}(fou:(ou:ℚ)<=x 25){ch:ℤ}(fch:(ch:ℚ)<=x 9)
 (pay:0<=(10009)*(i)+(-6585)*(b)+(-9998)*(v)+(5827)*(k)+(2478)*(2*r+e)+(4881)*(e)+(-4177)*(g-w)+(-801)*(g)+(67)*(a-z0)+(803)*(d)+(1265)*(c)+(3146)*(mk)):(0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn192(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)){cr:ℤ}(fcr:(cr:ℚ)<=x 20){mk:ℤ}(fmk:(mk:ℚ)<=x 22){pu:ℤ}(fpu:(pu:ℚ)<=x 24){ou:ℤ}(fou:(ou:ℚ)<=x 25){ch:ℤ}(fch:(ch:ℚ)<=x 9)
 (pay:0<=(10009)*(i)+(2)*(b)+(9640)*(v)+(1879)*(k)+(1883)*(2*r+e)+(-2499)*(e)+(-1875)*(g-w)+(-623)*(g)+(625)*(d)+(938)*(c)+(3750)*(cr)+(10000)*(pu)+(3750)*(ou)):(0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn193(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)){cr:ℤ}(fcr:(cr:ℚ)<=x 20){mk:ℤ}(fmk:(mk:ℚ)<=x 22){pu:ℤ}(fpu:(pu:ℚ)<=x 24){ou:ℤ}(fou:(ou:ℚ)<=x 25){ch:ℤ}(fch:(ch:ℚ)<=x 9)
 (pay:0<=(100009)*(i)+(-367)*(b)+(-93929)*(v)+(49647)*(k)+(24851)*(2*r+e)+(-7194)*(e)+(-38486)*(g-w)+(-8028)*(g)+(6822)*(a-z0)+(8030)*(d)+(12798)*(c)+(23780)*(cr)+(175)*(pu)+(7546)*(ou)+(1734)*(ch)):(0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn(ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ}(fd:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)){cr:ℤ}(fcr:(cr:ℚ)<=x 20){mk:ℤ}(fmk:(mk:ℚ)<=x 22){pu:ℤ}(fpu:(pu:ℚ)<=x 24){ou:ℤ}(fou:(ou:ℚ)<=x 25){ch:ℤ}(fch:(ch:ℚ)<=x 9)
 (pay:0<=31262*k+16234*(2*r+e)-15905*e-23567*(g-w)-6077*g+67175*i-4356*b-62481*v+2735*a-2735*z0+6077*d+7118*c+2*zd+11640*j8+8791*cr+3687*mk+6722*pu+1201*ou+1636*ch):(0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf,fcr,fmk,fpu,fou,fch]
theorem Account.pe8do(ac:Account x z i b v k r e w g a z0 c)
 {j8:ℤ}(jy:(j8:ℚ)<=yDegree x)(jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)){cr:ℤ}(fcr:(cr:ℚ)<=x 20){mk:ℤ}(fmk:(mk:ℚ)<=x 22){ou:ℤ}(fou:(ou:ℚ)<=x 25)
 (pay:0<=14*k+6*(2*r+e)-11*e-13*(g-w)+30*i-8*b-17*v+4*a-4*z0+6*c+18*j8+11*cr+4*mk+9*ou):(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,jy,fcr,fmk,fou]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,jf,fcr,fmk,fou]
theorem Account.sm0(ac:Account x z i b v k r e w g a z0 c)
  {mid:ℤ}(fee:(mid:ℚ)<=x 9)(pay:0<=613*(2*r+e)-512*e-700*(g-w)+44*(a-z0)+788*c+1000*i+184*b-1000*v+300*mid):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sm0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fee]
theorem Account.sm1(ac:Account x z i b v k r e w g a z0 c)
  (pay:0<=154*k+491*(2*r+e)-237*e-418*(g-w)+54*(a-z0)+191*c+1000*i-154*b-783*v+21*a):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sm1
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.sp(ac:Account x z i b v k r e w g a z0 c)
  (pay:0<=43*k+42*(2*r+e)-18*e-56*(g-w)+27*c+100*i-86*v+8*(a-z0)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sp
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.uAE6(ac:Account x z i b v k r e w g a z0 c)(cap74:((0<=(74)*(x 4+x 5)+(-20)*(x 5)+(-65)*(x 6)+(36)*(x 10/2)+(9)*(uDegree x)+(-3)*(yDegree x)+(-18)*((qDegree x)-x 14)+(-9)*((qDegree x))+(3)*(x 8-z)+(5)*((x 18-x 19)/2+(yDegree x)/4)+(6)*(0))\/0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)\/0<=(598)*(x 4+x 5)+(-292)*(x 5)+(-320)*(x 6)+(114)*(x 10/2)+(115)*(uDegree x)+(-93)*(yDegree x)+(-103)*(qDegree x-x 14)+(-46)*(qDegree x)+(46)*(((x 18-x 19)/2+yDegree x/4))+(35)*(x 9)+(15)*(x 8-z)+(46)*(0)))(dn:d<=0)(ht:4*((x 18-x 19)/2)+8<=yDegree x)(e0:124000<=yDegree x)
  {mid72:ℤ}(fee:(mid72:ℚ)<=x 9)
  (pay:0<=24*k+6*(2*r+e)-6*e-14*(g-w)-4*g+56*i-15*b-39*v+4*d+3*(a-z0)+4*c+2*mid72):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE6 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.uAE4(ac:Account x z i b v k r e w g a z0 c){j8:ℤ}(cap74:((0<=(74)*(x 4+x 5)+(-20)*(x 5)+(-65)*(x 6)+(36)*(x 10/2)+(9)*(uDegree x)+(-3)*(yDegree x)+(-18)*((qDegree x)-x 14)+(-9)*((qDegree x))+(3)*(x 8-z)+(5)*((x 18-x 19)/2+(yDegree x)/4)+(6)*(0))\/0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)\/((0<=(598)*(x 4+x 5)+(-292)*(x 5)+(-320)*(x 6)+(114)*(x 10/2)+(115)*(uDegree x)+(-93)*(yDegree x)+(-103)*(qDegree x-x 14)+(-46)*(qDegree x)+(46)*(((x 18-x 19)/2+yDegree x/4))+(35)*(x 9)+(15)*(x 8-z)+(46)*(0))/\(0<=(33)*(x 4+x 5)+(-17)*(x 5)+(-17)*(x 6)+(7)*(x 10/2)+(7)*(uDegree x)+(-5)*((qDegree x)-x 14)+(-4)*((qDegree x))+(2)*(x 8-z)+(2)*((x 18-x 19)/2+(yDegree x)/4)+(1)*(0)+(3)*(0)))))(short76:239*yDegree x<=16777216+196*((x 18-x 19)/2))(dn:d<=0)(ht:4*((x 18-x 19)/2)+8<=yDegree x)(e0:59*yDegree x<=4194400+52*((x 18-x 19)/2))(jj:48*(j8:ℚ)<=(2097152+8*((x 18-x 19)/2)+17*yDegree x))
  (axis:F2Axis76 x j8)(step:F2Step76 x j8)
  (payold:0<=6*k+3*(2*r+e)+1*e-2*(g-w)-4*g+12*i-1*b-11*v+4*d+1*(a-z0)+1*c+2*j8)
  (pay:0<=(162000009)*(i)+(30548997)*(b)+(-149454771)*(v)+(72998221)*(k)+(54000008)*(2*r+e)+(18998218)*(e)+(-16003566)*(g-w)+(-72998215)*(g)+(13008915)*(a-z0)+(72998217)*(d)+(16003566)*(c)+(45016047)*(j8))
  (more9:0<=(20)*i+(-12)*b+(-9)*v+(4)*k+(3)*(2*r+e)+(1)*e+(-1)*(g-w)+(-4)*g+(4)*d+(1)*c+(3)*j8+(1)*(a-z0)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE4 j8 cap74 short76 ht e0 jj axis step
 unfold F2ShortSurface76
 constructor
 ·have ho:=Int.cast_le (R:=ℚ).mpr payold
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at ho dd
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,ho,dd]
 constructor
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr more9
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uAE3(ac:Account x z i b v k r e w g a z0 c)(cap74:(0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)\/0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)\/((0<=(32)*(x 4+x 5)+(-6)*(x 5)+(-36)*(x 6)+(8)*(x 10/2)+(13)*(uDegree x)+(-13)*(yDegree x)+(-12)*((qDegree x)-x 14)+(-3)*((qDegree x))+(2)*(x 8-z)+(8)*((x 18-x 19)/2+(yDegree x)/4)+(2)*(x 9)+(16)*((2097152+130*(yDegree x)+12*((x 18-x 19)/2))/240)+(4)*((4*(x 18-x 19)+(yDegree x))/16))/\(0<=(597)*(x 4+x 5)+(-152)*(x 5)+(-495)*(x 6)+(104)*(x 10/2)+(224)*(uDegree x)+(-260)*(yDegree x)+(-188)*(qDegree x-x 14)+(-52)*(qDegree x)+(126)*(((x 18-x 19)/2+yDegree x/4))+(214)*(((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))+(70)*(x 9)+(46)*(x 8-z)+(52)*(0)))))(dn:d<=0)(ht:4*((x 18-x 19)/2)+8<=yDegree x)(e0:yDegree x<=124000){j8:ℤ}(jj:240*(j8:ℚ)<=(2097152+130*yDegree x+12*((x 18-x 19)/2)))
  {mid72:ℤ}(fee:(mid72:ℚ)<=x 9)
  (pay:0<=(1188)*i+(-363)*b+(-897)*v+(334)*k+(264)*(2*r+e)+(-434)*e+(-346)*(g-w)+(-82)*g+(82)*d+(217)*c+(402)*j8+(126)*mid72+(88)*(a-z0)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE3 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,jj,fee]
theorem Account.uACq(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)
  (pay:0<=46176*(i)-48400*(v)+7900*(k)+32100*(2*r+e)-14381*(e)-6676*(g-w)-17719*(g)+17719*(d)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uACq
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd]
theorem Account.pay80XU(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)(yn:y<=0)
  {xtra:ℤ}(ex:xtra<=0)(pay:0<=(77)*(i)+(-26)*(b)+(-55)*(v)+(25)*(k)+(16)*(2*r+e)+(-6)*(e)+(-12)*(g-w)+(-13)*(g)+(3)*(a-z0)+(3)*(c)+(10)*(d)+(9)*(y)+(3)*(xtra)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uACp
 left
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 have xx:=Int.cast_le (R:=ℚ).mpr ex
 push_cast at xx yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy,xx]
theorem Account.pay80XL(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)(yn:y<=0)
  (pay:0<=(36)*(i)+(-37)*(v)+(16)*(k)+(16)*(2*r+e)+(-6)*(e)+(-10)*(g-w)+(-10)*(g)+(2)*(a-z0)+(3)*(c)+(10)*(d)+(6)*(y)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uACp
 right
 left
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.pay80H9(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)(yn:y<=0)
  (pay:0<=(2949)*(i)+(-1485)*(b)+(-1424)*(v)+(707)*(k)+(460)*(2*r+e)+(-154)*(e)+(-404)*(g-w)+(-306)*(g)+(116)*(a-z0)+(100)*(c)+(306)*(d)+(401)*(y)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uACp
 right
 right
 left
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.pay80HUo(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)(yn:y<=0)
  {xtra:ℤ}(ex:xtra<=0)(pay:0<=(667)*(i)+(-171)*(b)+(-538)*(v)+(263)*(k)+(151)*(2*r+e)+(-52)*(e)+(-120)*(g-w)+(-132)*(g)+(28)*(a-z0)+(26)*(c)+(99)*(d)+(96)*(y)+(34)*(xtra)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uACp
 right
 right
 right
 left
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 have xx:=Int.cast_le (R:=ℚ).mpr ex
 push_cast at xx yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy,xx]
theorem Account.pay80HLo(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)(yn:y<=0)
  (pay:0<=(100)*(i)+(-39)*(b)+(-71)*(v)+(34)*(k)+(25)*(2*r+e)+(-9)*(e)+(-20)*(g-w)+(-16)*(g)+(3)*(a-z0)+(5)*(c)+(16)*(d)+(18)*(y)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uACp
 right
 right
 right
 right
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.uAQI(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)(yn:y<=0)
  (pay:0<=55100*(i)-54813*(v)+24900*(k)+20400*(2*r+e)-9100*(e)-4400*(g-w)-23200*(g)+11300*(d)+13600*(y)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQI
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.uAQJ(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)
  (pay:0<=18302038941*(i)-9437893904*(b)-15299719616*(v)+4718946952*(k)+8136035797*(2*r+e)-3417088845*(e)-3172846107*(g-w)-4718946952*(g)+241933251*(a)-241933251*(z0)+4718946952*(d)+569129893*(c)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQJ
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd]
theorem Account.jet79KbZ(ac:Account x z i b v k r e w g a z0 c)
  (dn:d<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2))
  (pay:0<=(700)*(i)+(-115)*(b)+(-562)*(v)+(170)*(k)+(292)*(2*r+e)+(-122)*(e)+(-111)*(g-w)+(-170)*(g)+(15)*(c)+(170)*(d)):0<=(700)*(x 4+x 5)+(-115)*(x 5)+(-562)*(x 6)+(170)*(x 10/2)+(292)*(uDegree x)+(-122)*(yDegree x)+(-111)*(qDegree x-x 14)+(-170)*(qDegree x)+(15)*((x 18-x 19)/2+yDegree x/4):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,fzd,h,dd]
theorem Account.jet79KlOUZ(ac:Account x z i b v k r e w g a z0 c)
  (dn:d<=0)(yn:y<=0){zd:ℤ}(fzd:(zd:ℚ)<=((x 18-x 19)/2)){cost:ℤ}(fc:cost<=0)
  (pay:0<=(82)*(i)+(-14)*(b)+(-85)*(v)+(35)*(k)+(35)*(2*r+e)+(-16)*(e)+(-9)*(g-w)+(-34)*(g)+(10)*(a-z0)+(3)*(c)+(19)*(d)+(58)*(zd)+(4)*(y)+(12)*(cost)):0<=(82)*(x 4+x 5)+(-14)*(x 5)+(-85)*(x 6)+(35)*(x 10/2)+(35)*(uDegree x)+(-16)*(yDegree x)+(-9)*(qDegree x-x 14)+(-34)*(qDegree x)+(10)*(x 8-z)+(3)*((x 18-x 19)/2+yDegree x/4)+(58)*((x 18-x 19)/2):=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 have fee:=Int.cast_le (R:=ℚ).mpr fc
 push_cast at h dd yy fee
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,fzd,h,dd,yy,fee]
theorem Account.uAQK(ac:Account x z i b v k r e w g a z0 c)(cap74:((0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0)))(dn:d<=0)(yn:y<=0)
  (jet6:(0<=(700)*(x 4+x 5)+(-115)*(x 5)+(-562)*(x 6)+(170)*(x 10/2)+(292)*(uDegree x)+(-122)*(yDegree x)+(-111)*(qDegree x-x 14)+(-170)*(qDegree x)+(15)*((x 18-x 19)/2+yDegree x/4)\/0<=(82)*(x 4+x 5)+(-14)*(x 5)+(-85)*(x 6)+(35)*(x 10/2)+(35)*(uDegree x)+(-16)*(yDegree x)+(-9)*(qDegree x-x 14)+(-34)*(qDegree x)+(10)*(x 8-z)+(3)*((x 18-x 19)/2+yDegree x/4)+(58)*((x 18-x 19)/2)))
  (payK:0<=(9)*i+(-16)*v+(8)*k+(5)*(2*r+e)+(2)*e+(-1)*(g-w)+(-7)*g+(7)*d+(1)*y)
  (pay:0<=10009*i+564*b+(-9998)*v+3283*k+4991*(2*r+e)+(-2092)*e+(-1724)*(g-w)+(-3277)*g+2899*d+101*c+380*y):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQK cap74 jet6
 ·have h:=Int.cast_le (R:=ℚ).mpr payK
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dd
  have yy:=Int.cast_le (R:=ℚ).mpr yn
  push_cast at yy
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.pay80G80{j8:ℤ}(ac:Account x z i b v k r e w g a z0 c)(cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))))(dn:d<=0)(fee:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
  (bj:(j8:ℚ)<=yDegree x)(guard78:yDegree x<=25856\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/5*(j8:ℚ)<=71546+2*yDegree x)
  {xtra:ℤ}(ex:(xtra:ℚ)<=(((x 18-x 19)/2+yDegree x/4)/8+16+((x 18-x 19)/2)*4/8))
  (pay:0<=(100)*(i)+(-49)*(b)+(-49)*(v)+(23)*(k)+(18)*(2*r+e)+(-31)*(e)+(-11)*(g-w)+(-15)*(g)+(7)*(c)+(16)*(d)+(39)*(j8)+(4)*(xtra)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQG cap74 j8 bj fee guard78
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 left
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,ex]
theorem Account.pay80GL80{j8:ℤ}(ac:Account x z i b v k r e w g a z0 c)(cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))))(dn:d<=0)(fee:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
  (bj:(j8:ℚ)<=yDegree x)(guard78:yDegree x<=25856\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/5*(j8:ℚ)<=71546+2*yDegree x)
  (pay:0<=(37)*(i)+(-21)*(b)+(-24)*(v)+(10)*(k)+(10)*(2*r+e)+(-18)*(e)+(2)*(g-w)+(-15)*(g)+(1)*(a-z0)+(8)*(c)+(20)*(d)+(22)*(j8)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQG cap74 j8 bj fee guard78
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 right
 left
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd]
theorem Account.pay80GY80{j8:ℤ}(ac:Account x z i b v k r e w g a z0 c)(cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))))(dn:d<=0)(fee:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
  (bj:(j8:ℚ)<=yDegree x)(guard78:yDegree x<=25856\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/5*(j8:ℚ)<=71546+2*yDegree x)
  (pay:0<=(41)*(i)+(-21)*(b)+(-17)*(v)+(6)*(k)+(9)*(2*r+e)+(-15)*(e)+(5)*(g-w)+(-17)*(g)+(17)*(c)+(14)*(j8)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQG cap74 j8 bj fee guard78
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 right
 right
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd]
theorem Account.uAQF{j8 w9:ℤ}(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)(cap74:(8*66930<=8*yDegree x+(x 18-x 19)/2/\(x 10+6<=2*x 1\/2*x 1<=x 10+4)))(fee:(j8:ℚ)<=x 20)
  (cap9:(w9:ℚ)<=(x 18-x 19)/2+yDegree x/4)
  (pay:0<=(700)*(i)+(-329)*(b)+(-371)*(v)+(253)*(k)+(68)*(2*r+e)+(-316)*(e)+(-118)*(g-w)+(-39)*(g)+(6)*(w9)+(34)*(d)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQF cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,cap9]
theorem Account.u3lo63{j8:ℤ}(ac:Account x z i b v k r e w g a z0 c)(cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0/\0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0/\0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0)/\0<=(280)*(x 4+x 5)+(-88)*(x 5)+(-199)*(x 6)+(92)*(x 10/2)+(75)*(uDegree x)+(-167)*(yDegree x)+(-53)*(qDegree x-x 14)+(-52)*(qDegree x)+(28)*(0)+(13)*((x 18-x 19)/2+yDegree x/4)+(199)*(j8)+(64)*((2*(x 18-x 19)+yDegree x)/32)+(0)*(0)+(33)*(x 25)/\(38464<=yDegree x\/0<=(23926)*(x 4+x 5)+(-8489)*(x 5)+(-14797)*(x 6)+(6755)*(x 10/2)+(5681)*(uDegree x)+(-5450)*(yDegree x)+(-4146)*(qDegree x-x 14)+(-3429)*(qDegree x)+(1841)*(0)+(667)*((x 18-x 19)/2+yDegree x/4)+(4913)*((2*(x 18-x 19)+yDegree x)/32)+(3535)*(x 25)+(2039)*((2*(x 18-x 19)+yDegree x)/32)+(116)*(x 8-z)+(3732)*((j8:ℚ))+(1)*(0)/\(0<=(15000)*(x 4+x 5)+(-5560)*(x 5)+(-8872)*(x 6)+(3994)*(x 10/2)+(3501)*(uDegree x)+(-1102)*(yDegree x)+(-2659)*(qDegree x-x 14)+(-1914)*(qDegree x)+(914)*(0)+(424)*((x 18-x 19)/2+yDegree x/4)+(3080)*((2*(x 18-x 19)+yDegree x)/32)+(2997)*(x 25)+(1240)*((2*(x 18-x 19)+yDegree x)/32)\/(0<=(3984)*(x 4+x 5)+(-1994)*(x 5)+(-1874)*(x 6)+(883)*(x 10/2)+(674)*(uDegree x)+(-189)*(yDegree x)+(-502)*(qDegree x-x 14)+(-447)*(qDegree x)+(197)*(0)+(91)*((x 18-x 19)/2+yDegree x/4)+(588)*((2*(x 18-x 19)+yDegree x)/32)+(209)*(x 25)+(156)*((2*(x 18-x 19)+yDegree x)/32)+(-2)*((j8:ℚ))+(98)*(0)+(282)*(x 20)/\0<=x 22/\0<=x 24/\x 22<=x 5))))\/(0<=(3500)*(x 4+x 5)+(-1002)*(x 5)+(-2560)*(x 6)+(1020)*(x 10/2)+(1135)*(uDegree x)+(-2153)*(yDegree x)+(-730)*(qDegree x-x 14)+(-696)*(qDegree x)+(501)*(0)+(349)*((x 18-x 19)/2+yDegree x/4)+(3498)*(j8)+(520)*((2*(x 18-x 19)+yDegree x)/32)/\0<=(100)*(x 4+x 5)+(-50)*(x 5)+(-49)*(x 6)+(17)*(x 10/2)+(24)*(uDegree x)+(-8)*(yDegree x)+(-9)*(qDegree x-x 14)+(-16)*(qDegree x)+(6)*(0)+(1)*((x 18-x 19)/2+yDegree x/4)+(27)*((2*(x 18-x 19)+yDegree x)/32)/\0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32))))(dn:d<=0)(yn:(32:ℚ)*y<=2*(x 18-x 19)+yDegree x)(fee:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
  (directFee:(j8:ℚ)<=yDegree x)(cover:yDegree x<=25856\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/(5:ℚ)*j8<=71546+2*yDegree x)
  (pay:0<=3250*k+2750*(2*r+e)-6000*e-1750*(g-w)-2000*g+9884*i-2288*b-7116*v+1250*d+7116*j8+625*c+2000*y):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63 j8 cap74 fee directFee cover
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,dn,yn]
theorem Account.u3hi63(ac:Account x z i b v k r e w g a z0 c)(dn:d<=0)(yn:(32:ℚ)*y<=2*(x 18-x 19)+yDegree x)(high:59920<=yDegree x){j8:ℤ}(h75:8*65351<=8*yDegree x+(x 18-x 19)/2\/(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
  (m9:0<=3250*k+2750*(2*r+e)-6000*e-1750*(g-w)-2000*g+9884*i-2288*b-7116*v+1250*d+7116*j8+625*c+2000*y)
  (pay:0<=2098*k+1902*(2*r+e)-4000*e-926*(g-w)-1123*g+6344*i-1384*b-4680*v+538*d+1560*y):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 refine Bill.u3hi63 high ?_ ?_
 ·rcases h75 with big | small
  ·exact .inl big
  right
  refine⟨j8,small,?_⟩
  have h:=Int.cast_le (R:=ℚ).mpr m9
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,dn,yn]
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.pe8SharedPrice(ac:Account x z i b v k r e w g a z0 c)
 {cr mk pu ou ch j8:ℤ}(dn:d<=0)(fcr:(cr:ℚ)<=x 20)(mc:0<=mk)
 (mix:(cr:ℚ)<=j8)(jy:(j8:ℚ)<=yDegree x)(fch:(ch:ℚ)<=x 9)(fj:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (lead:(4:ℚ)*mk+2*pu<=x 8-z)(bd:(mk:ℚ)+2*pu+3*ou<=e8JointBudget x)
 (fm:(mk:ℚ)<=x 22)(fp:(pu:ℚ)<=x 24)(fo:(ou:ℚ)<=x 25)
 (hq0:0<=(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*(2*r+e)+(-21)*e+(-45)*(g-w)+(-13)*g+(8)*(a-z0)+(13)*d+(13)*c+(23)*j8+(1)*cr+(7)*mk+(13)*pu+(2)*ch)
 (hq1:0<=(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*(2*r+e)+(-26)*e+(-44)*(g-w)+(-12)*g+(5)*(a-z0)+(12)*d+(14)*c+(22)*j8+(13)*cr+(7)*mk+(6)*pu+(6)*ou+(1)*ch)
 (hq2:0<=(2405928125)*i+(-153185516)*b+(-2199133944)*v+(1130744506)*k+(596444673)*(2*r+e)+(-163895825)*e+(-843997431)*(g-w)+(-221549490)*g+(85480000)*(a-z0)+(221549490)*d+(264120438)*c+(373373934)*cr+(153185516)*mk+(199762774)*pu+(187600720)*ou+(29009481)*ch)
 (hq3:0<=200004*i+(-118455)*b+(-96182)*v+48288*k+25259*(2*r+e)+(-8002)*e+(-31449)*(g-w)+(-11966)*g+7097*a+(-7097)*z0+11967*d+7307*c)
 (hq6:0<=400004*i+(-284074)*b+(-113029)*v+56198*k+34047*(2*r+e)+(-9171)*e+(-39004)*(g-w)+(-15425)*g+2479*a+(-2479)*z0+15426*d+10907*c+3323*cr+22362*pu+16513*ou)
 (hq8:0<=500004*i+(-251293)*b+(-240297)*v+125540*k+67922*(2*r+e)+(-19236)*e+(-92262)*(g-w)+(-25617)*g+6509*a+(-6509)*z0+25618*d+29494*c+43669*cr+22649*mk+22903*pu+36011*ou)
 (hpr8128:0<=10*(i)+9*(b)+(-8)*(v)+3*(k)+3*(2*r+e)+(-1)*(e)+(-3)*(g-w)+(-1)*(g)+1*(d)+2*(c)+3*(j8)+6*(mk)+4*(pu)+6*(ou))
 (hpr8134:0<=37*(i)+(-2)*(b)+(-36)*(v)+16*(k)+11*(2*r+e)+(-16)*(e)+(-16)*(g-w)+(-2)*(g)+2*(a-z0)+2*(d)+8*(c)+30*(j8)+5*(cr)+2*(mk)+10*(pu)+22*(ou))
 (hpr8135:0<=103*(i)+(-11)*(b)+(-102)*(v)+53*(k)+28*(2*r+e)+(-22)*(e)+(-35)*(g-w)+(-13)*(g)+3*(a-z0)+13*(d)+9*(c)+14*(j8)+1*(cr)+1*(mk)+14*(pu)+2*(ou))
 :e8SharedPrice x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have q0:=Int.cast_le (R:=ℚ).mpr hq0
 have q1:=Int.cast_le (R:=ℚ).mpr hq1
 have q2:=Int.cast_le (R:=ℚ).mpr hq2
 have hd:=Int.cast_le (R:=ℚ).mpr dn
 have q3:=Int.cast_le (R:=ℚ).mpr hq3
 have q6:=Int.cast_le (R:=ℚ).mpr hq6
 have q8:=Int.cast_le (R:=ℚ).mpr hq8
 have pr8128:=Int.cast_le (R:=ℚ).mpr hpr8128
 have pr8134:=Int.cast_le (R:=ℚ).mpr hpr8134
 have pr8135:=Int.cast_le (R:=ℚ).mpr hpr8135
 push_cast at pr8128 pr8134 pr8135 q0 q1 q2 q3 q6 q8 hd
 have mn:(0:ℚ)<=(mk:ℚ):=by exact_mod_cast mc
 refine⟨cr,mk,pu,ou,j8,mn,fcr,mix,jy,fj,lead,bd,fm,fp,fo,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,fch,q0]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,fch,q1]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,fch,q2]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,q3]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,q6]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,q8]
 all_goals simp only[uDegree,yDegree,qDegree] at ir ie ig ic
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,pr8128]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,pr8134]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,pr8135]
theorem Account.pe8GlobalPrice(ac:Account x z i b v k r e w g a z0 c)
 {cr mk pu ou ch j8:ℤ}(dn:d<=0)(fcr:(cr:ℚ)<=x 20)
 (mk0:0<=mk)(fmk:(mk:ℚ)<=x 22)(fpu:(pu:ℚ)<=x 24)(fou:(ou:ℚ)<=x 25)
 (fch:(ch:ℚ)<=x 9)(fj:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (pay:0<=61*k+28*(2*r+e)-29*e-42*(g-w)-11*g+
    127*i-24*b-122*v+(a-z0)+11*d+13*c+14*j8+22*cr+24*mk+8*pu):
 e8GlobalPrice x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have hd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h hd
 unfold e8GlobalPrice
 refine⟨(show (0:ℚ)<=(mk:ℚ) from by exact_mod_cast mk0).trans fmk,?_⟩
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,hd,fcr,fmk,fpu,fou,fch,fj]
theorem Account.e8PayJoint(ac:Account x z i b v k r e w g a z0 c)
 {zd cr mk pu ou ch j8:ℤ}(dn:d<=0)(fzd:(zd:ℚ)<=(x 18-x 19)/2)(fcr:(cr:ℚ)<=x 20)
 (fch:(ch:ℚ)<=x 9)(fj:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (mn:0<=mk)(pn:0<=pu)(on:0<=ou)(pc:(pu:ℚ)<=x 20)
 (lead:(4:ℚ)*mk+2*pu<=x 8-z)(bd:(mk:ℚ)+2*pu+3*ou<=e8JointBudget x)
 (pay:0<=2*(31262*k+16234*(2*r+e)-15905*e-23567*(g-w)-6077*g+
            67175*i-4356*b-62481*v+2735*(a-z0)+6077*d+7118*c+
            2*zd+11640*j8+8791*cr+3687*mk+6722*pu+1201*ou+1636*ch)+
        3*(10009*i-6585*b-9998*v+5827*k+2478*(2*r+e)+4881*e-
            4177*(g-w)-801*g+67*(a-z0)+803*d+1265*c+3146*mk)):e8Joint x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have hd:=Int.cast_le (R:=ℚ).mpr dn
 have hm:=Int.cast_le (R:=ℚ).mpr mn
 have hp:=Int.cast_le (R:=ℚ).mpr pn
 have ho:=Int.cast_le (R:=ℚ).mpr on
 push_cast at h hd hm hp ho
 unfold e8Joint e8JointRate
 constructor<;>linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,hd,hm,hp,ho,fzd,fcr,fch,fj,pc,lead,bd]
theorem Account.e8lo63{j8 M Fm U:ℤ}(ac:Account x z i b v k r e w g a z0 c)(cap74:lowCaseE8x78 x z)(dn:d<=0)(fee:(j8:ℚ)<=x 20)(mf:(M:ℚ)<=x 22)(sf:(Fm:ℚ)<=x 24)(ofe:(U:ℚ)<=x 25)(nn24:0<=x 24)(nn25:0<=x 25)(marked:x 22<=x 5)
 (pay0:0<=29*k+15*(2*r+e)-4*e-19*(g-w)-7*g+48*i+2*b-53*v+7*d+4*(a-z0)+5*c)
 (pay1:0<=10*k+3*(2*r+e)-1*e-8*(g-w)+26*i-10*b-10*v+1*(a-z0)+3*c+10*j8+8*M)
 (pay2:0<=17*k+10*(2*r+e)-3*e-12*(g-w)-4*g+31*i-34*v+4*d+1*(a-z0)+3*c+2*M+6*Fm+1*U)
 (pay3:0<=9*k+4*(2*r+e)-2*e-8*(g-w)+17*i-1*b-2*v+5*(a-z0)+3*c+9*j8+2*M+1*U)
 (pay4:0<=431*k+200*(2*r+e)-52*e-309*(g-w)-71*g+911*i-103*b-764*v+71*d+6*(a-z0)+94*c+155*j8+103*M+28*Fm+34*U)
:Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.e8lo63 cap74
 ·have h:=Int.cast_le (R:=ℚ).mpr pay0
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay1
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay2
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay3
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay4
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 ·exact nn24
 ·exact nn25
 ·exact marked
theorem Account.d8(ac:Account x z i b v k r e w g a z0 c)
  (pay:0<=3*k+10*(2*r+e)-5*e-8*(g-w)+4*c+13*i+3*b-15*v+1*(a-z0)):Bill x z:=by
 obtain⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.d8
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOrderBills69
