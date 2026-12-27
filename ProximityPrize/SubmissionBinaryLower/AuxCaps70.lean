import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option linter.all false
set_option Elab.async false
section ProofsAuxCaps70
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
def ledgerAux70 (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (32255≤degY ∧ 0≤7115904*(nLow-nOne)+3557952*nOne-3368640*nThree+1495120*(degK/2)+1288880*degU-2784000*degY
   -463920*(524288+zDen-degR)+145859*(zDen+degY/4)-1092444*(524288+zDen)+571187*zDen
   +111186*(-16)+103096*(2*zDen+degY/4)+28201*(6*zDen+3*degY/2)) ∨
 (∃ joint:ℚ, joint≤degY ∧ 320*joint≤2097152+133*degY ∧ 0≤1308672*(nLow-nOne)+654336*nOne-619520*nThree+228152*(degK/2)+283848*degU-512000*degY
   -21704*(524288+zDen-degR)+116395*(zDen+degY/4)-287328*(524288+zDen)+67387*zDen
   +20448*(-16)+1556*(2*zDen+degY/4)+16739*(6*zDen+3*degY/2)+369664*joint)
inductive DirectCaps70 (degR zDen degK degU degY nLow nOne nThree a65:ℚ):Prop where
 | aux16m0 (b0:4*zDen+32≤degY)
   (row:30813519104+3696*zDen+23719*degY+118064*nThree+129428*nOne≤24760*degK+49520*degU+11572*degR+259096*nLow)
   (credit65:ledgerAux70 degR zDen degK degU degY nLow nOne nThree):DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65
 | skip (b0:4*zDen+32≤degY)
   (row:171966464+244*zDen+134*degY+640*nThree≤118*degK+304*degU+152*degR+640*nLow):DirectCaps70 degR zDen degK degU degY nLow nOne nThree a65
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
end ProofsAuxCaps70

section ProofsLLBill69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
def LLNarrow70 (x:ℕ→ℚ) (z db dp dt cash:ℚ) : Prop :=
  yDegree x=1024 ∧
  169*db+106*dp≤53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+
    63*(x 4+x 5)-212*x 6-3392+142*1 ∧
  166*db+104*dp≤52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+
    92*(x 4+x 5)-208*x 6-3328+320*1+cash
def LLShort70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 64≤yDegree x ∧
 76*db+47*dp≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x)) ∧
 99*db+62*dp≤31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4) ∧
 76*db+47*dp≤24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16
def LLArc70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 256≤yDegree x ∧
 83*db+52*dp≤26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2) ∧
 182*db+114*dp≤57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2)
def LLLow70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 512≤yDegree x ∧
 67*db+42*dp≤21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3) ∧
 265*db+166*dp≤83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3)
def LLDeep70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 2048≤yDegree x ∧
 51*db+32*dp≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4) ∧
 1470*db+922*dp≤461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4)
def LLWide70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 2048≤yDegree x ∧
 51*db+32*dp≤16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1) ∧
 41*db+26*dp≤13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1) ∧
 22322*db+14000*dp≤7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1)
def LLBroad70 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 4096≤yDegree x ∧
 35*db+22*dp≤11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16) ∧
 35*db+22*dp≤11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16) ∧
 484*db+304*dp≤152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16)
def LLOne73 (x:ℕ→ℚ) (db dp:ℚ):Prop :=
 32≤yDegree x ∧
 0≤7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14 ∧
 64*db+40*dp≤20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40
def LLBill69 (x:ℕ→ℚ) (z db dp dt cash:ℚ) : Prop :=
 (LLNarrow70 x z db dp dt cash ∧ 46*db+33*dp≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash) ∨
 (LLShort70 x db dp ∧ (96*db+60*dp≤30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4) ∨ 441*db+285*dp≤135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash)) ∨
 (LLArc70 x db dp ∧ (62*db+40*dp≤19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash)) ∨
 (LLLow70 x db dp ∧ (39*db+39*dp≤7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash)) ∨
 (LLDeep70 x db dp ∧ (78*db+53*dp≤23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash)) ∨
 (LLWide70 x db dp ∧ 46*db+33*dp≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash) ∨
 (LLBroad70 x db dp ∧ 46*db+33*dp≤13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash) ∨
 LLOne73 x db dp
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLLBill69

section ProofsOrderBills69
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
inductive Bill (x:ℕ→ℚ) (z:ℚ):Prop where
 | sm (row:0≤21*(x 10/2)+39*uDegree x-15*yDegree x-40*(qDegree x-x 14)+20*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-11*x 5-42*x 6+8*(x 8-z)):Bill x z
 | sp (row:0≤43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | f2wide70 (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:120000≤yDegree x) (row:0≤24*(x 10/2)+6*uDegree x-6*yDegree x-14*(qDegree x-x 14)-4*qDegree x+56*(x 4+x 5)-15*x 5-39*x 6+3*(x 8-z)+4*(((x 18-x 19)/2)+yDegree x/4)+2*x 9):Bill x z
 | f2short70 (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:yDegree x≤120000) (row:0≤6*(x 10/2)+3*uDegree x+1*yDegree x-4*(qDegree x-x 14)-2*qDegree x+12*(x 4+x 5)-2*x 5-11*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)):Bill x z
 | f2guard70 (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:59*yDegree x≤4194400+52*((x 18-x 19)/2)) (row:0≤6*(x 10/2)+3*uDegree x+1*yDegree x-2*(qDegree x-x 14)-4*qDegree x+12*(x 4+x 5)-1*x 5-11*x 6+1*(x 8-z)+1*(((x 18-x 19)/2)+yDegree x/4)+2*((2097152+8*((x 18-x 19)/2)+17*yDegree x)/48)):Bill x z
 | f2final70 (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:yDegree x≤120000) (row:0≤22*(x 10/2)+11*uDegree x-9*yDegree x-14*(qDegree x-x 14)-8*qDegree x+56*(x 4+x 5)-11*x 5-44*x 6+4*(x 8-z)+7*(((x 18-x 19)/2)+yDegree x/4)+11*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+3*x 9):Bill x z
 | f3log73 (row:0≤159500*(x 4+x 5)-154033*(x 6)+45750*(x 10/2)+77950*(uDegree x)-32200*(yDegree x)-31350*(qDegree x-x 14)-45750*(qDegree x)+4250*((x 18-x 19)/2+yDegree x/4)+3600*(x 9)):Bill x z
 | f3flat73 (row:0≤1485036*(x 4+x 5)-1406020*(x 6)+374585*(x 10/2)+846610*(uDegree x)-353635*(yDegree x)-334454*(qDegree x-x 14)-374585*(qDegree x)+55774*((x 18-x 19)/2+yDegree x/4)-59195*(x 9)+4766*(x 16-(x 17-x 19)/2-1)):Bill x z
 | f3zero73 (row:0≤92000*(x 4+x 5)-108053*(x 6)+30000*(x 10/2)+59300*(uDegree x)-29300*(yDegree x)-3400*(qDegree x-x 14)-55225*(qDegree x)+2000*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zhPayNil73 (row:0≤46176*(x 4+x 5)-48400*(x 6)+7900*(x 10/2)+32100*(uDegree x)-14381*(yDegree x)-6676*(qDegree x-x 14)-17719*(qDegree x)):Bill x z
 | zhPayFst73 (row:0≤5831375680*(x 4+x 5)-5620137451*(x 6)+2617931920*(x 10/2)+1993901250*(uDegree x)-700403130*(yDegree x)-1517298430*(qDegree x-x 14)-1272229840*(qDegree x)+357210430*(x 8)-357210430*(z)+331108450*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zhPayLst73 (row:0≤55100*(x 4+x 5)-54813*(x 6)+24900*(x 10/2)+20400*(uDegree x)-9100*(yDegree x)-4400*(qDegree x-x 14)-23200*(qDegree x)):Bill x z
 | zhPaySb73 (row:0≤18302038941*(x 4+x 5)-9437893904*(x 5)-15299719616*(x 6)+4718946952*(x 10/2)+8136035797*(uDegree x)-3417088845*(yDegree x)-3172846107*(qDegree x-x 14)-4718946952*(qDegree x)+241933251*(x 8)-241933251*(z)+569129893*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | zhPaySd73 (row:0≤88552400*(x 4+x 5)-99711623*(x 6)+32565225*(x 10/2)+49841075*(uDegree x)-20724950*(yDegree x)-17857075*(qDegree x-x 14)-31702950*(qDegree x)+1074725*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | hPayNon73 (row:0≤2022304*(x 4+x 5)-605536*(x 5)-1788864*(x 6)+692976*(x 10/2)+626336*(uDegree x)-251536*(yDegree x)-246528*(qDegree x-x 14)-643743*(qDegree x)+159088*(x 9)):Bill x z
 | hPayNo73 (row:0≤800*(x 4+x 5)-1452*(x 6)+400*(x 10/2)+800*(uDegree x)-400*(yDegree x)-775*(qDegree x)):Bill x z
 | hPayYes73 (row:0≤29200*(x 4+x 5)-36542*(x 6)+16200*(x 10/2)+16200*(uDegree x)-7400*(yDegree x)-2800*(qDegree x-x 14)-15425*(qDegree x)-2200*(x 9)):Bill x z
 | z5PayYes73 (row:0≤1294*(x 4+x 5)-1452*(x 6)+363*(x 10/2)+888*(uDegree x)-443*(yDegree x)-4*(qDegree x-x 14)-726*(qDegree x)-41*(x 9)):Bill x z
 | z3low67 (row:0≤2177315864*(x 10/2)+640701636*uDegree x-545243405*yDegree x-768307114*(qDegree x-x 14)-961052454*qDegree x+7135220310*(x 4+x 5)-4317202810*x 5-3342168755*x 6+480526227*((x 18-x 19)/2+yDegree x/4)+814183704*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)):Bill x z
 | z3high67 (high:62700≤yDegree x) (row:0≤307*(x 10/2)+78*uDegree x-255*yDegree x-143*(qDegree x-x 14)-60*qDegree x+770*(x 4+x 5)-292*x 5-450*x 6+2*(x 8-z)+30*((x 18-x 19)/2+yDegree x/4)+4*x 20):Bill x z
 | u3lo63 (j8:ℚ) (fee:96*j8≤2097152+33*yDegree x+8*((x 18-x 19)/2)) (directFee:j8≤yDegree x) (cover:yDegree x≤32000 ∨ 38000≤yDegree x ∨ 4000≤(x 18-x 19)/2 ∨ 5*j8≤71536+2*yDegree x) (row:0≤3250*(x 10/2)+2750*uDegree x-6000*yDegree x-1750*(qDegree x-x 14)-2000*qDegree x+9884*(x 4+x 5)-2288*x 5-7116*x 6+7116*j8+625*((x 18-x 19)/2+yDegree x/4)+2000*((x 18-x 19+yDegree x/4)/8)):Bill x z
 | u3hi63 (high:59920≤yDegree x) (row:0≤2098*(x 10/2)+1902*uDegree x-4000*yDegree x-926*(qDegree x-x 14)-1123*qDegree x+6344*(x 4+x 5)-1384*x 5-4680*x 6+1560*((x 18-x 19+yDegree x/4)/8)):Bill x z
 | e8lo63 (row0:0≤29*(x 10/2)+15*uDegree x-4*yDegree x-19*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+yDegree x/4)) (row1:0≤10*(x 10/2)+3*uDegree x-1*yDegree x-8*(qDegree x-x 14)+26*(x 4+x 5)-10*x 5-10*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+10*x 20+8*x 22) (row2:0≤17*(x 10/2)+10*uDegree x-3*yDegree x-12*(qDegree x-x 14)-4*qDegree x+31*(x 4+x 5)-34*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 22+6*x 24+1*x 25) (row3:0≤9*(x 10/2)+4*uDegree x-2*yDegree x-8*(qDegree x-x 14)+17*(x 4+x 5)-1*x 5-2*x 6+5*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+9*x 20+2*x 22+1*x 25) (row4:0≤431*(x 10/2)+200*uDegree x-52*yDegree x-309*(qDegree x-x 14)-71*qDegree x+911*(x 4+x 5)-103*x 5-764*x 6+6*(x 8-z)+94*(((x 18-x 19)/2)+yDegree x/4)+155*x 20+103*x 22+28*x 24+34*x 25) (nn24:0≤x 24) (nn25:0≤x 25):Bill x z
 | d8 (row:0≤3*(x 10/2)+10*uDegree x-5*yDegree x-8*(qDegree x-x 14)+4*((x 18-x 19)/2+yDegree x/4)+13*(x 4+x 5)+3*x 5-15*x 6+1*(x 8-z)):Bill x z
structure Account (x:ℕ→ℚ) (z:ℚ) (i b v k r e w g a z0 c:ℤ):Prop where
 ii:(i:ℚ)≤x 4+x 5
 ib:(b:ℚ)=x 5
 iv:(v:ℚ)=x 6
 ik:2*(k:ℚ)=x 10
 ir:2*(r:ℚ)+e=uDegree x
 ie:(e:ℚ)=yDegree x
 iw:(w:ℚ)=x 14
 ig:(g:ℚ)=qDegree x
 ia:(a:ℚ)=x 8
 iz:(z0:ℚ)=z
 ic:4*(c:ℚ)≤2*(x 18-x 19)+yDegree x
variable {x:ℕ→ℚ} {z:ℚ} {i b v k r e w g a z0 c d y:ℤ}
theorem Account.sm (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤21*k+39*(2*r+e)-15*e-40*(g-w)+20*c+100*i-11*b-42*v+8*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sm
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.sp (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤43*k+42*(2*r+e)-18*e-56*(g-w)+27*c+100*i-86*v+8*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.sp
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
theorem Account.f2wide70 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:120000≤yDegree x)
  {mid72:ℤ} (fee:(mid72:ℚ)≤x 9)
  (pay:0≤24*k+6*(2*r+e)-6*e-14*(g-w)-4*g+56*i-15*b-39*v+4*d+3*(a-z0)+4*c+2*mid72):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2wide70 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]

theorem Account.f2short70 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:yDegree x≤120000)
  (pay:0≤6*k+3*(2*r+e)+1*e-4*(g-w)-2*g+12*i-2*b-11*v+1*(a-z0)+3*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2short70 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]

theorem Account.f2guard70 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:59*yDegree x≤4194400+52*((x 18-x 19)/2)) {j8:ℤ} (jj:48*(j8:ℚ)≤(2097152+8*((x 18-x 19)/2)+17*yDegree x))
  (pay:0≤6*k+3*(2*r+e)+1*e-2*(g-w)-4*g+12*i-1*b-11*v+4*d+1*(a-z0)+1*c+2*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2guard70 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,jj]

theorem Account.f2final70 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (ht:4*((x 18-x 19)/2)+8≤yDegree x) (e0:yDegree x≤120000) {j8:ℤ} (jj:240*(j8:ℚ)≤(2097152+130*yDegree x+12*((x 18-x 19)/2)))
  {mid72:ℤ} (fee:(mid72:ℚ)≤x 9)
  (pay:0≤22*k+11*(2*r+e)-9*e-14*(g-w)-8*g+56*i-11*b-44*v+8*d+4*(a-z0)+7*c+11*j8+3*mid72):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.f2final70 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,jj,fee]

theorem Account.zhPayNil73 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤46176*(i)-48400*(v)+7900*(k)+32100*(2*r+e)-14381*(e)-6676*(g-w)-17719*(g)+17719*(d)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhPayNil73
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd]

theorem Account.zhPayFst73 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤5831375680*(i)-5620137451*(v)+2617931920*(k)+1993901250*(2*r+e)-700403130*(e)-1517298430*(g-w)-1272229840*(g)+357210430*(a)-357210430*(z0)+1293498120*(d)+331108450*(c)+1324433800*(y)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhPayFst73
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]

theorem Account.zhPayLst73 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤55100*(i)-54813*(v)+24900*(k)+20400*(2*r+e)-9100*(e)-4400*(g-w)-23200*(g)+11300*(d)+13600*(y)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhPayLst73
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]

theorem Account.zhPaySb73 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0)
  (pay:0≤18302038941*(i)-9437893904*(b)-15299719616*(v)+4718946952*(k)+8136035797*(2*r+e)-3417088845*(e)-3172846107*(g-w)-4718946952*(g)+241933251*(a)-241933251*(z0)+4718946952*(d)+569129893*(c)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhPaySb73
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd]

theorem Account.zhPaySd73 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:y≤0)
  (pay:0≤88552400*(i)-99711623*(v)+32565225*(k)+49841075*(2*r+e)-20724950*(e)-17857075*(g-w)-31702950*(g)+29116125*(d)+1074725*(c)+3449100*(y)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.zhPaySd73
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]

theorem Account.z3low67 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (fee:(96:ℚ)*j8≤2097152+33*yDegree x+12*((x 18-x 19)/2))
  (pay:0≤2177315864*k+640701636*(2*r+e)-545243405*e-768307114*(g-w)-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*d+814183704*j8+480526227*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.z3low67
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]

theorem Account.z3high67 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (high:62700≤yDegree x) (fee:(j8:ℚ)≤x 20)
  (pay:0≤307*k+78*(2*r+e)-255*e-143*(g-w)-60*g+770*i-292*b-450*v+40*d+2*(a-z0)+30*c+4*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.z3high67 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.u3lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (fee:(96:ℚ)*j8≤2097152+33*yDegree x+8*((x 18-x 19)/2))
  (directFee:(j8:ℚ)≤yDegree x) (cover:yDegree x≤32000 ∨ 38000≤yDegree x ∨ 4000≤(x 18-x 19)/2 ∨ (5:ℚ)*j8≤71536+2*yDegree x)
  (pay:0≤3250*k+2750*(2*r+e)-6000*e-1750*(g-w)-2000*g+9884*i-2288*b-7116*v+1250*d+7116*j8+625*c+2000*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63 j8 fee directFee cover
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,dn,yn]
theorem Account.u3hi63 (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (yn:(32:ℚ)*y≤4*(x 18-x 19)+yDegree x) (high:59920≤yDegree x)
  (pay:0≤2098*k+1902*(2*r+e)-4000*e-926*(g-w)-1123*g+6344*i-1384*b-4680*v+538*d+1560*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3hi63 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.e8lo63 {j8 M Fm U:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d≤0) (fee:(j8:ℚ)≤x 20) (mf:(M:ℚ)≤x 22) (sf:(Fm:ℚ)≤x 24) (ofe:(U:ℚ)≤x 25) (nn24:0≤x 24) (nn25:0≤x 25)
  (pay0:0≤29*k+15*(2*r+e)-4*e-19*(g-w)-7*g+48*i+2*b-53*v+7*d+4*(a-z0)+5*c)
  (pay1:0≤10*k+3*(2*r+e)-1*e-8*(g-w)+26*i-10*b-10*v+1*(a-z0)+3*c+10*j8+8*M)
  (pay2:0≤17*k+10*(2*r+e)-3*e-12*(g-w)-4*g+31*i-34*v+4*d+1*(a-z0)+3*c+2*M+6*Fm+1*U)
  (pay3:0≤9*k+4*(2*r+e)-2*e-8*(g-w)+17*i-1*b-2*v+5*(a-z0)+3*c+9*j8+2*M+1*U)
  (pay4:0≤431*k+200*(2*r+e)-52*e-309*(g-w)-71*g+911*i-103*b-764*v+71*d+6*(a-z0)+94*c+155*j8+103*M+28*Fm+34*U)
:Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.e8lo63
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
theorem Account.d8 (ac:Account x z i b v k r e w g a z0 c)
  (pay:0≤3*k+10*(2*r+e)-5*e-8*(g-w)+4*c+13*i+3*b-15*v+1*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.d8
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOrderBills69
