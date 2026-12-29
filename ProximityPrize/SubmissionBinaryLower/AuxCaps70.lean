import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
noncomputable section
section
namespace ProximityPrize.SubmissionBinaryLower.ucl
section
open BetaKernel.Table
set_option maxHeartbeats 2000000
structure RoofRows48 (x:ℕ->ℚ) (e:ℚ):Prop where
 low:0<=e
 ldet:x 10+x 12+3*e+5<=2*x 1
 lphi:2*x 13+x 12+5*e+3<=2*x 1
 ldeg:2*x 13+1<=x 8+x 9
 lbs:x 9+2*e+2<=x 1
 fst:2*(x 17+x 14)+e<=2*x 16+x 1-4\/
  4*(x 17+x 14)+3*e<=4*x 16+2*(x 9+x 1-x 13)-x 12-7
 sh:x 11+e<=x 13+x 1-4\/terminalSmall.umR x
 lk:x 10+5*e+5<=2*x 1
 lq:2*x 13+7*e+3<=2*x 1
theorem RoofRows48.cut {x:ℕ->ℚ} {e:ℚ} (h:RoofRows48 x e) (row:DegreeRows x):
 x 11-x 13-x 1+7/2-x 12/2+e<=0\/
  (terminalSmall.umR x/\terminalSmall.utU x/\
   4*(x 17+x 14-x 16)-4*x 1+2*x 13+x 12+11+7*e<=0):=by
 have n:=row.p8
 unfold terminalSmall.uhN at n
 rcases h.sh with a|a
 ·left;linarith only[a,n]
 rcases row.polar with b|b
 ·left
  unfold terminalSmall.umR at a
  unfold terminalSmall.uAY9 at b
  linarith only[a,b,h.ldet,h.low]
 right
 refine ⟨a,b,?_⟩
 rcases h.fst with c|c
 ·linarith only[c,h.lphi]
 linarith only[c,h.lbs]
end
end ProximityPrize.SubmissionBinaryLower.ucl
section UnitG48Move
namespace ProximityPrize.SubmissionBinaryLower.ucl
open ube BetaKernel.Table
set_option maxHeartbeats 2000000
set_option maxRecDepth 6300
noncomputable def Move48.tail51 (x:ℕ->ℚ) (z ee:ℚ):=0<=ee/\
 1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*ee<295393000000
structure Move48 (x:ℕ->ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:Core48 x z
 tail:Move48.tail51 x z ee
 roof:RoofRows48 x ix
 dn:0<=db
 tn:0<=dt
 un:0<=du
 sn:0<=sl
 si:sl<=ix
 ht:z+4*dt<=x 8
 ha:x 8+4*ix+sl<=x 1
 hb:x 9+2*ix+sl+2<=x 1
 hm:x 10+4*ix+sl+5<=2*x 1
 bn:0<=back
def Move48.uA25 (x:ℕ->ℚ) (dt j gain o d ix:ℚ):Prop:=
 100000000*x 1+136862000*x 4+130236400*x 5+242650000*j+150274000*dt+165600000*ix+84298*gain<=
  30417500000000+120076100*x 6+3051000000*o+415500000*d
def Move48.uCSZ (x:ℕ->ℚ) (dt j gain o d ix:ℚ):Prop:=
 100000000*x 1+136862000*x 4+130236400*x 5+213850000*j+139074000*dt+149000000*ix+84298*gain<=
  30417500000000+120076100*x 6+3051000000*o+415500000*d
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitG48Move
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uBRK (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 32<=yDegree x/\
 6*db+5*dp<=1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)
def uBRL (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 64<=yDegree x/\yDegree x<=18560/\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)/\
 67*db+59*dp<=8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)/\
 4518*db+4000*dp<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8)/\
 245*db+215*dp<=30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8)/\
 154*db+136*dp<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRS (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 18624<=yDegree x/\
 35*db+31*dp<=4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)/\
 4518*db+4000*dp<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8)/\
 154*db+136*dp<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRT (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 128<=yDegree x/\yDegree x<=2560/\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)/\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8)/\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((yDegree x))+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRU (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 2560<=yDegree x/\yDegree x<=9344/\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)/\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)/\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8)/\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRV (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 9472<=yDegree x/\yDegree x<=11904/\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)/\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)/\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8)/\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRW (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 12032<=yDegree x/\yDegree x<=14208/\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)/\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)/\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8)/\
 17598*db+15576*dp<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8)/\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRX (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 14336<=yDegree x/\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)/\
 17598*db+15576*dp<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8)
def uBRY (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 256<=yDegree x/\yDegree x<=8192/\
 166*db+146*dp<=20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8)/\
 7490*db+6612*dp<=878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8)/\
 169913*db+150001*dp<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8)/\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8)/\
 6495*db+5743*dp<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRZ (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 8448<=yDegree x/\
 58*db+51*dp<=7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)/\
 169913*db+150001*dp<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8)/\
 705*db+623*dp<=82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8)/\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8)/\
 6495*db+5743*dp<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRM (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 512<=yDegree x/\yDegree x<=3584/\
 154*db+136*dp<=18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)/\
 85*db+75*dp<=10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8)/\
 44078*db+38916*dp<=5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8)
def uBRN (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 4096<=yDegree x/\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8)/\
 880943*db+778320*dp<=102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8)
def uBRO (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 1024<=yDegree x/\yDegree x<=3072/\
 137*db+121*dp<=16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)/\
 93579*db+82645*dp<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8)/\
 88192*db+77882*dp<=10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8)/\
 7925*db+7001*dp<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRP (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 4096<=yDegree x/\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8)/\
 93579*db+82645*dp<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8)/\
 7925*db+7001*dp<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRQ (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 2048<=yDegree x/\yDegree x<=2048/\
 109*db+96*dp<=13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8)/\
 1213*db+1071*dp<=142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8)
def uBRR (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 4096<=yDegree x/\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8)/\
 280652*db+247934*dp<=32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8)/\
 6502*db+5744*dp<=758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8)/\
 47*db+41*dp<=6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)
def EdgeLow128Price76 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 yDegree x<=768\/
 (768<=yDegree x/\yDegree x<=2048/\8205*db+8204*dp<=1*(x 10/2)+8203*uDegree x+(-8197)*yDegree x+(-4940)*qDegree x+6397*(x 4+x 5)+(-9999)*x 6-105408+10001*(27*yDegree x/100)+2471*((x 18-x 19)/2+yDegree x/4)+578*((6*(x 18-x 19)+yDegree x)/8)+144*fund)\/
 (2048<=yDegree x/\yDegree x<=3840/\8220*db+8219*dp<=1*(x 10/2)+8218*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7505*(x 4+x 5)+(-9999)*x 6-105600+10001*((yDegree x-1370)/2)+2476*((x 18-x 19)/2+yDegree x/4)+576*((6*(x 18-x 19)+yDegree x)/8)+144*fund)\/
 (3840<=yDegree x/\yDegree x<=6144/\82137*db+82136*dp<=1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((yDegree x-1460)/2)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund)\/
 (6144<=yDegree x/\82137*db+82136*dp<=1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((28735+176*yDegree x)/512)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund)
def EdgeMid128Price76 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 9472<=yDegree x\/
 82137*db+82136*dp<=1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((899376+246*yDegree x-276*((x 18-x 19)/2))/1000)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund
def EdgeHigh256Price76 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 4609<=yDegree x\/
 8220*db+8219*dp<=1*(x 10/2)+8218*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(698)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund
def EdgeWide64Price76 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 17280<=yDegree x\/
 50444*db+50152*dp<=292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((17054+yDegree x)/5)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund
def EdgeHead (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 (107*db+87*dp<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)/\uBRK x db dp)
def EdgeTail (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 (5955*db+5243*dp<=712*(x 10/2)+4531*uDegree x+(-5237)*yDegree x+(-3066)*qDegree x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+yDegree x)/3)+1535*((x 18-x 19)/2+yDegree x/4)+357*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3073)*qDegree x+4754*(x 4+x 5)+(-9999)*x 6-16392+4753*((17408+yDegree x)/3)+1538*((x 18-x 19)/2+yDegree x/4)+415*((6*(x 18-x 19)+yDegree x)/8)+105*fund/\((6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))/\uBRL x db dp)))\/
 (5882*db+5182*dp<=700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(891848*db+891847*dp<=1*(x 10/2)+891846*uDegree x+(-891843)*yDegree x+(-525550)*qDegree x+833787*(x 4+x 5)+(-999999)*x 6-2802936+1*(yDegree x)+262776*((x 18-x 19)/2+yDegree x/4)+70961*((6*(x 18-x 19)+yDegree x)/8)+17740*fund/\((6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\6*db+5*dp<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\30*db+30*dp<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund)/\uBRS x db dp)))\/
 (6096*db+5369*dp<=727*(x 10/2)+4642*uDegree x+(-5362)*yDegree x+(-3264)*qDegree x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*yDegree x)/20)+1633*((x 18-x 19)/2+yDegree x/4)+364*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\uBRT x db dp)\/
 (5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4517*(x 4+x 5)+(-6088)*x 6-32864+10001*(11*yDegree x/20)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*fund/\((6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\39*db+39*dp<=39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*fund)/\uBRU x db dp))\/
 (50444*db+50152*dp<=292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((4550+yDegree x)/3)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund/\(5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4509*(x 4+x 5)+(-6095)*x 6-32864+10001*(13*yDegree x/25)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*fund/\((39*db+39*dp<=39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)/\45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund/\uBRV x db dp))))\/
 (503137*db+501049*dp<=2088*(x 10/2)+498961*uDegree x+(-501043)*yDegree x+(-308566)*qDegree x+455142*(x 4+x 5)+(-610751)*x 6-3291376+1000001*((4550+yDegree x)/3)+154284*((x 18-x 19)/2+yDegree x/4)+37515*((6*(x 18-x 19)+yDegree x)/8)+9118*fund/\((50*db+50*dp<=50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)/\45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund/\(uBRW x db dp/\25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))\/
 (EdgeWide64Price76 x db dp fund/\(8036*db+8018*dp<=18*(x 10/2)+8000*uDegree x+(-8010)*yDegree x+(-4853)*qDegree x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+yDegree x)/3)+2428*((x 18-x 19)/2+yDegree x/4)+592*((6*(x 18-x 19)+yDegree x)/8)+146*fund/\((107*db+107*dp<=107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*fund)/\(22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)/\(uBRX x db dp/\56*db+56*dp<=56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund)))))\/
 (EdgeLow128Price76 x db dp fund/\(8231*db+8230*dp<=1*(x 10/2)+8229*uDegree x+(-8226)*yDegree x+(-4957)*qDegree x+8959*(x 4+x 5)+(-9999)*x 6-105760+10001*((400+2*yDegree x)/5)+2480*((x 18-x 19)/2+yDegree x/4)+577*((6*(x 18-x 19)+yDegree x)/8)+144*fund/\((56*db+55*dp<=(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(55*db+55*dp<=55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund/\519*db+519*dp<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund/\(uBRY x db dp/\25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))))\/
 (5663*db+5006*dp<=657*(x 10/2)+4349*uDegree x+(-4999)*yDegree x+(-2919)*qDegree x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(yDegree x)+1461*((x 18-x 19)/2+yDegree x/4)+329*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(EdgeMid128Price76 x db dp fund/\(82344*db+82344*dp<=0*(x 10/2)+82344*uDegree x+(-82344)*yDegree x+(-48957)*qDegree x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(yDegree x)+24479*((x 18-x 19)/2+yDegree x/4)+5692*((6*(x 18-x 19)+yDegree x)/8)+1423*fund/\(519*db+519*dp<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund/\(uBRZ x db dp/\125*db+125*dp<=125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*fund)))))\/
 (8217*db+8216*dp<=1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(yDegree x/3)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund/\((51*db+50*dp<=(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund/\6140*db+5424*dp<=716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8))/\(8*db+7*dp<=1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)/\1970*db+1970*dp<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund/\(uBRM x db dp/\25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))\/
 (11326*db+10006*dp<=1320*(x 10/2)+8686*uDegree x+(-9999)*yDegree x+(-5906)*qDegree x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(yDegree x)+2954*((x 18-x 19)/2+yDegree x/4)+661*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(EdgeHigh256Price76 x db dp fund/\((70564*db+62376*dp<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))/\(1970*db+1970*dp<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund/\(uBRN x db dp/\62*db+62*dp<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund)))))\/
 (81567*db+81566*dp<=1*(x 10/2)+81565*uDegree x+(-81559)*yDegree x+(-49048)*qDegree x+100002*(x 4+x 5)+(-99013)*x 6-4185472+100001*((yDegree x-1016)/8)+24526*((x 18-x 19)/2+yDegree x/4)+5512*((6*(x 18-x 19)+yDegree x)/8)+1378*fund/\(8160*db+8159*dp<=1*(x 10/2)+8158*uDegree x+(-8155)*yDegree x+(-4904)*qDegree x+10002*(x 4+x 5)+(-9900)*x 6-418560+10001*((yDegree x-1016)/8)+2453*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund/\((45*db+45*dp<=45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*fund/\(uBRO x db dp/\25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))))\/
 (821300*db+821299*dp<=1*(x 10/2)+821298*uDegree x+(-821295)*yDegree x+(-492226)*qDegree x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(yDegree x)+246115*((x 18-x 19)/2+yDegree x/4)+55305*((6*(x 18-x 19)+yDegree x)/8)+13826*fund/\((50*db+50*dp<=50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(uBRP x db dp/\62*db+62*dp<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund)))\/
 (500007*db+500006*dp<=1*(x 10/2)+500005*uDegree x+(-499999)*yDegree x+(-300501)*qDegree x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+yDegree x/4)+33576*((6*(x 18-x 19)+yDegree x)/8)+8394*fund/\(5664*db+5003*dp<=661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(8225*db+8224*dp<=1*(x 10/2)+8223*uDegree x+(-8220)*yDegree x+(-4932)*qDegree x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund/\((35*db+35*dp<=35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(uBRQ x db dp/\25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))))\/
 (821298*db+821297*dp<=1*(x 10/2)+821296*uDegree x+(-821293)*yDegree x+(-492088)*qDegree x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(yDegree x)+246109*((x 18-x 19)/2+yDegree x/4)+54996*((6*(x 18-x 19)+yDegree x)/8)+13749*fund/\(176*db+176*dp<=176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*fund/\uBRR x db dp))
def up6 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 EdgeHead x db dp\/EdgeTail x db dp fund
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsAuxCaps70
namespace ProximityPrize.SubmissionBinaryLower.ube
noncomputable def u7d (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (32255<=degY/\0<=7115904*(nLow-nOne)+3557952*nOne-3368640*nThree+1495120*(degK/2)+1288880*degU-2784000*degY
  -463920*(524288+zDen-degR)+145859*(zDen+degY/4)-1092444*(524288+zDen)+571187*zDen
  +111186*(-16)+103096*(2*zDen+degY/4)+28201*(6*zDen+3*degY/2))\/
 (∃ joint:ℚ,4500<degY/\joint<=degY/\320*joint<=2097152+133*degY/\
  ((17248<=degY/\576*joint<=2097152+265*degY)\/100*joint<=51200+53*degY)/\
  0<=1484949120*(nLow-nOne)+774731456*nOne-733509312*nThree+261316896*(degK/2)+344888736*degU-606205632*degY
  -20892960*(524288+zDen-degR)+147444129*(zDen+degY/4)-345570684*(524288+zDen)+84253788*zDen
  +23202330*(-16)+0*(2*zDen+degY/4)+21063447*(6*zDen+3*degY/2)+469936704*joint/\0<=11042778240*(nLow-nOne)+9240748160*nOne-8749038912*nThree+3007137696*(degK/2)+4223508000*degU-4374519456*degY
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
def uBSF (x:ℕ->ℚ) (z db dp dt cash:ℚ):Prop:=
 yDegree x=1024/\
 169*db+106*dp<=53*(x 10/2)+53*uDegree x-106*yDegree x-10*(qDegree x-x 14)-53*qDegree x+
  63*(x 4+x 5)-212*x 6-3392+142*1/\
 166*db+104*dp<=52*(x 10/2)+52*uDegree x-104*yDegree x-10*(qDegree x-x 14)-52*qDegree x+
  92*(x 4+x 5)-208*x 6-3328+320*1+cash
def uBSI (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 64<=yDegree x/\
 76*db+47*dp<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((yDegree x))/\
 99*db+62*dp<=31*(x 10/2)+31*uDegree x-14*yDegree x-6*(qDegree x-x 14)-31*qDegree x+63*(x 4+x 5)-75*x 6+31*(-4)/\
 76*db+47*dp<=24*(x 10/2)+23*uDegree x-14*yDegree x-5*(qDegree x-x 14)-23*qDegree x+50*(x 4+x 5)-64*x 6+23*(-4)+qDegree x/16
def uBSA (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 256<=yDegree x/\
 83*db+52*dp<=26*(x 10/2)+26*uDegree x-52*yDegree x-5*(qDegree x-x 14)-26*qDegree x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((yDegree x)+44)/2)/\
 182*db+114*dp<=57*(x 10/2)+57*uDegree x-114*yDegree x-11*(qDegree x-x 14)-57*qDegree x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((yDegree x+44)/2)
def uBSE (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 512<=yDegree x/\
 67*db+42*dp<=21*(x 10/2)+21*uDegree x-42*yDegree x-4*(qDegree x-x 14)-21*qDegree x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((yDegree x)/3)/\
 265*db+166*dp<=83*(x 10/2)+83*uDegree x-166*yDegree x-16*(qDegree x-x 14)-83*qDegree x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(yDegree x/3)
def uBSC (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 2048<=yDegree x/\
 51*db+32*dp<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((yDegree x)/4)/\
 1470*db+922*dp<=461*(x 10/2)+461*uDegree x-922*yDegree x-87*(qDegree x-x 14)-461*qDegree x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(yDegree x/4)
def uBSJ (x:ℕ->ℚ) (db dp cash:ℚ):Prop:=
 2048<=yDegree x/\
 51*db+32*dp<=16*(x 10/2)+16*uDegree x-32*yDegree x-3*(qDegree x-x 14)-16*qDegree x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1)/\
 41*db+26*dp<=13*(x 10/2)+13*uDegree x-26*yDegree x-2*(qDegree x-x 14)-13*qDegree x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1)/\
 22322*db+14000*dp<=7000*(x 10/2)+7000*uDegree x-14000*yDegree x-1322*(qDegree x-x 14)-7000*qDegree x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1)/\
 126*db+125*dp<=(21)*(x 10/2)+(104)*uDegree x+(-99)*yDegree x+(20)*(qDegree x-x 14)+(-99)*qDegree x+(102)*(x 4+x 5)+(-99)*x 6+(100)*(-128)+(100)*1+(11)*(cash+2*dp)
def uBSB (x:ℕ->ℚ) (db dp cash:ℚ):Prop:=
 4096<=yDegree x/\
 35*db+22*dp<=11*(x 10/2)+11*uDegree x-19*yDegree x-2*(qDegree x-x 14)-11*qDegree x+25*(x 4+x 5)-30*x 6+11*(-16)/\
 35*db+22*dp<=11*(x 10/2)+11*uDegree x-22*yDegree x-2*(qDegree x-x 14)-11*qDegree x+23*(x 4+x 5)-28*x 6+11*(-16)/\
 484*db+304*dp<=152*(x 10/2)+152*uDegree x-304*yDegree x-28*(qDegree x-x 14)-152*qDegree x+390*(x 4+x 5)-368*x 6+152*(-16)/\
 4232*db+4231*dp<=(762)*(x 10/2)+(3469)*uDegree x+(-4224)*yDegree x+(761)*(qDegree x-x 14)+(-3464)*qDegree x+(10002)*(x 4+x 5)+(-3459)*x 6+(3464)*(-16)+(652)*(cash+2*dp)
def uBSG (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 32<=yDegree x/\
 0<=7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14/\
 64*db+40*dp<=20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40/\
 0<=39*(x 10/2)+39*uDegree x-77*yDegree x-7*(qDegree x-x 14)-36*qDegree x+100*(x 4+x 5)-100*x 6-78+65*x 5
def uwU (x:ℕ->ℚ) (z db dp dt cash:ℚ):Prop:=
 (12149*db+12146*dp<=(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash/\14*db+13*dp<=3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash/\(uBSF x z db dp dt cash/\46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash))\/
 (41*db+26*dp<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1)/\45*db+28*dp<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1)/\(uBSI x db dp/\((11601*db+7816*dp<=(3404)*(x 10/2)+(4412)*uDegree x+(-2458)*yDegree x+(-381)*(qDegree x-x 14)+(-4397)*qDegree x+(10005)*(x 4+x 5)+(-9382)*x 6+(4400)*(-4)+1000*(cash+2*dp)/\10881*db+6802*dp<=(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4)/\16*db+10*dp<=5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash/\96*db+60*dp<=30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4)/\1272*db+883*dp<=(363)*(x 10/2)+(520)*uDegree x+(-263)*yDegree x+(-26)*(qDegree x-x 14)+(-514)*qDegree x+(1002)*(x 4+x 5)+(-999)*x 6+(515)*(-4)+(22)*(cash+2*dp))\/8007*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8)/\7976*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8)/\196044*db+196041*dp<=(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash/\441*db+285*dp<=135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash/\116577*db+77514*dp<=(34946)*(x 10/2)+(42568)*uDegree x+(-23215)*yDegree x+(-4117)*(qDegree x-x 14)+(-42562)*qDegree x+(100002)*(x 4+x 5)+(-95795)*x 6+(42563)*(-8)+(521)*(cash+2*dp))))\/
 (5441*db+5438*dp<=(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash/\16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash/\(uBSA x db dp/\(62*db+40*dp<=19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash)))\/
 (7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3)/\7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3)/\uBSE x db dp/\(39*db+39*dp<=7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash))\/
 (7978*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4)/\12138*db+12137*dp<=(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash/\16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash/\(uBSC x db dp/\(78*db+53*dp<=23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash)))\/
 (uBSJ x db dp cash/\46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash)\/
 (7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16)/\7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16)/\22*db+14*dp<=7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1)/\22*db+14*dp<=7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1)/\(uBSB x db dp cash/\46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash))\/
 15061*db+10686*dp<=(4245)*(x 10/2)+(6441)*uDegree x+(-3179)*yDegree x+(-130)*(qDegree x-x 14)+(-6426)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(6429)*(-2)+1094*(cash+2*dp)/\uBSG x db dp
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLLBill69
section ProofsOrderBills69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
def e8JointBudget (x:ℕ->ℚ):ℚ:=
 x 10+x 14-qDegree x-(4*x 6-2*x 5-3*x 4)
def e8JointRate (x:ℕ->ℚ) (z:ℚ):ℚ:=
 2*(31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+
  67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*(x 8-z)+7118*((x 18-x 19)/2+yDegree x/4)+
  2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+1636*x 9)+
 3*(10009*(x 4+x 5)-6585*x 5-9998*x 6+5827*(x 10/2)+2478*uDegree x+4881*yDegree x-
  4177*(qDegree x-x 14)-801*qDegree x+67*(x 8-z)+1265*((x 18-x 19)/2+yDegree x/4))
def e8Joint (x:ℕ->ℚ) (z:ℚ):Prop:=
 0<=e8JointRate x z+5922*(x 8-z)+802*e8JointBudget x/\
 0<=e8JointRate x z+4300*(x 8-z)+802*e8JointBudget x+3244*x 20
def F2Axis76 (x:ℕ->ℚ) (j:ℚ):Prop:=
 63*yDegree x<=4194304+268*((x 18-x 19)/2)\/
 128*j<=4194304+65*yDegree x+12*((x 18-x 19)/2)
def F2Step76 (x:ℕ->ℚ) (j:ℚ):Prop:=
 301*yDegree x<=20971520+236*((x 18-x 19)/2)\/
 2560*j<=20971520+1923*yDegree x+52*((x 18-x 19)/2)
def F2ShortSurface76 (x:ℕ->ℚ) (z j:ℚ):Prop:=
 (0<=6*(x 10/2)+3*uDegree x+1*yDegree x-2*(qDegree x-x 14)-4*qDegree x+12*(x 4+x 5)-1*x 5-11*x 6+1*(x 8-z)+1*(((x 18-x 19)/2)+yDegree x/4)+2*j)/\
 (0<=(162000009)*(x 4+x 5)+(30548997)*(x 5)+(-149454771)*(x 6)+(72998221)*(x 10/2)+(54000008)*(uDegree x)+(18998218)*(yDegree x)+(-16003566)*(qDegree x-x 14)+(-72998215)*(qDegree x)+(13008915)*(x 8-z)+(72998217)*(0)+(16003566)*((x 18-x 19)/2+yDegree x/4)+(45016047)*j)
def e8GlobalPrice (x:ℕ->ℚ) (z:ℚ):Prop:=
 0<=x 22/\0<=61*(x 10/2)+28*uDegree x-29*yDegree x-42*(qDegree x-x 14)-11*qDegree x+
  127*(x 4+x 5)-24*x 5-122*x 6+(x 8-z)+13*((x 18-x 19)/2+yDegree x/4)+
  14*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+22*x 20+24*x 22+8*x 24
def e8SharedPrice (x:ℕ->ℚ) (z:ℚ):Prop:=
 ∃ cr mk pu ou j8:ℚ,
  0<=mk/\cr<=x 20/\cr<=j8/\j8<=yDegree x/\
  96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)/\
  4*mk+2*pu<=x 8-z/\mk+2*pu+3*ou<=e8JointBudget x/\
  mk<=x 22/\pu<=x 24/\ou<=x 25/\
  0<=(127)*(x 4+x 5)+(-22)*x 5+(-142)*x 6+(63)*(x 10/2)+(32)*uDegree x+(-21)*yDegree x+(-45)*(qDegree x-x 14)+(-13)*qDegree x+(8)*(x 8-z)+(13)*0+(13)*((x 18-x 19)/2+yDegree x/4)+(23)*j8+(1)*cr+(7)*mk+(13)*pu+(2)*x 9/\
  0<=(127)*(x 4+x 5)+(-18)*x 5+(-132)*x 6+(61)*(x 10/2)+(31)*uDegree x+(-26)*yDegree x+(-44)*(qDegree x-x 14)+(-12)*qDegree x+(5)*(x 8-z)+(12)*0+(14)*((x 18-x 19)/2+yDegree x/4)+(22)*j8+(13)*cr+(7)*mk+(6)*pu+(6)*ou+(1)*x 9/\
  0<=(2405928125)*(x 4+x 5)+(-153185516)*x 5+(-2199133944)*x 6+(1130744506)*(x 10/2)+(596444673)*uDegree x+(-163895825)*yDegree x+(-843997431)*(qDegree x-x 14)+(-221549490)*qDegree x+(85480000)*(x 8-z)+(221549490)*0+(264120438)*((x 18-x 19)/2+yDegree x/4)+(373373934)*cr+(153185516)*mk+(199762774)*pu+(187600720)*ou+(29009481)*x 9
inductive Bill (x:ℕ->ℚ) (z:ℚ):Prop where
 | sm0 (row:0<=613*uDegree x-512*yDegree x-700*(qDegree x-x 14)+44*(x 8-z)+788*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)+184*x 5-1000*x 6+300*x 9):Bill x z
 | sm1 (row:0<=154*(x 10/2)+491*uDegree x-237*yDegree x-418*(qDegree x-x 14)+54*(x 8-z)+191*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)-154*x 5-783*x 6+21*x 8):Bill x z
 | sp (row:0<=43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | uAE6 (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:120000<=yDegree x) (row:0<=24*(x 10/2)+6*uDegree x-6*yDegree x-14*(qDegree x-x 14)-4*qDegree x+56*(x 4+x 5)-15*x 5-39*x 6+3*(x 8-z)+4*(((x 18-x 19)/2)+yDegree x/4)+2*x 9):Bill x z
 | uAE5 (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) (row:0<=6*(x 10/2)+3*uDegree x+1*yDegree x-4*(qDegree x-x 14)-2*qDegree x+12*(x 4+x 5)-2*x 5-11*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)):Bill x z
 | uAE4 (j:ℚ) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (short76:239*yDegree x<=16777216+196*((x 18-x 19)/2)) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:59*yDegree x<=4194400+52*((x 18-x 19)/2))
  (j48:48*j<=2097152+8*((x 18-x 19)/2)+17*yDegree x)
  (axis:F2Axis76 x j) (step:F2Step76 x j) (rows:F2ShortSurface76 x z j):Bill x z
 | uAE3 (cap74:((0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) (row:0<=22*(x 10/2)+11*uDegree x-9*yDegree x-14*(qDegree x-x 14)-8*qDegree x+56*(x 4+x 5)-11*x 5-44*x 6+4*(x 8-z)+7*(((x 18-x 19)/2)+yDegree x/4)+11*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+3*x 9):Bill x z
 | f3log73 (row:0<=159500*(x 4+x 5)-154033*(x 6)+45750*(x 10/2)+77950*(uDegree x)-32200*(yDegree x)-31350*(qDegree x-x 14)-45750*(qDegree x)+4250*((x 18-x 19)/2+yDegree x/4)+3600*(x 9)):Bill x z
 | f3flat73 (row:0<=1485036*(x 4+x 5)-1406020*(x 6)+374585*(x 10/2)+846610*(uDegree x)-353635*(yDegree x)-334454*(qDegree x-x 14)-374585*(qDegree x)+55774*((x 18-x 19)/2+yDegree x/4)-59195*(x 9)+4766*(x 16-(x 17-x 19)/2-1)):Bill x z
 | f3zero73 (row:0<=92000*(x 4+x 5)-108053*(x 6)+30000*(x 10/2)+59300*(uDegree x)-29300*(yDegree x)-3400*(qDegree x-x 14)-55225*(qDegree x)+2000*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uACq (row:0<=46176*(x 4+x 5)-48400*(x 6)+7900*(x 10/2)+32100*(uDegree x)-14381*(yDegree x)-6676*(qDegree x-x 14)-17719*(qDegree x)):Bill x z
 | uACp (row:0<=5831375680*(x 4+x 5)-5620137451*(x 6)+2617931920*(x 10/2)+1993901250*(uDegree x)-700403130*(yDegree x)-1517298430*(qDegree x-x 14)-1272229840*(qDegree x)+357210430*(x 8)-357210430*(z)+331108450*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uAQI (row:0<=55100*(x 4+x 5)-54813*(x 6)+24900*(x 10/2)+20400*(uDegree x)-9100*(yDegree x)-4400*(qDegree x-x 14)-23200*(qDegree x)):Bill x z
 | uAQJ (row:0<=18302038941*(x 4+x 5)-9437893904*(x 5)-15299719616*(x 6)+4718946952*(x 10/2)+8136035797*(uDegree x)-3417088845*(yDegree x)-3172846107*(qDegree x-x 14)-4718946952*(qDegree x)+241933251*(x 8)-241933251*(z)+569129893*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uAQK (cap74:((0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0))) (row:0<=10009*(x 4+x 5)+564*x 5+(-9998)*x 6+3283*(x 10/2)+4991*uDegree x+(-2092)*yDegree x+(-1724)*(qDegree x-x 14)+(-3277)*qDegree x+101*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | hPayNon73 (row:0<=10009*(x 4+x 5)-1408*(x 5)-8131*(x 6)+3162*(x 10/2)+2835*(uDegree x)-1142*(yDegree x)-1083*(qDegree x-x 14)-3021*(qDegree x)+737*(x 9)):Bill x z
 | hPayNo73 (row:0<=800*(x 4+x 5)-1452*(x 6)+400*(x 10/2)+800*(uDegree x)-400*(yDegree x)-775*(qDegree x)):Bill x z
 | hPayYes73 (row:0<=300*(x 4+x 5)-375*(x 6)+160*(x 10/2)+123*(uDegree x)-58*(yDegree x)-13*(qDegree x-x 14)-154*(qDegree x)-7*(x 9)):Bill x z
 | z5PayYes73 (row:0<=28*(x 4+x 5)-54*x 6+14*(x 10/2)+32*uDegree x-16*yDegree x-28*qDegree x-x 9\/0<=14*(x 4+x 5)-33*x 6+7*(x 10/2)+24*uDegree x-11*yDegree x-4*(qDegree x-x 14)-13*qDegree x-3*x 9):Bill x z
 | uAQG (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)))) (row:0<=2177315864*(x 10/2)+640701636*uDegree x-545243405*yDegree x-768307114*(qDegree x-x 14)-961052454*qDegree x+7135220310*(x 4+x 5)-4317202810*x 5-3342168755*x 6+480526227*((x 18-x 19)/2+yDegree x/4)+814183704*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)):Bill x z
 | uAQF (cap74:(8*65351<=8*yDegree x+(x 18-x 19)/2/\(x 10+6<=2*x 1\/2*x 1<=x 10+4))) (row:0<=307*(x 10/2)+78*uDegree x-255*yDegree x-143*(qDegree x-x 14)-60*qDegree x+770*(x 4+x 5)-292*x 5-450*x 6+2*(x 8-z)+30*((x 18-x 19)/2+yDegree x/4)+4*x 20):Bill x z
 | u3lo63 (j8:ℚ) (cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0/\0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0/\0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0))\/(0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32)))) (fee:96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) (directFee:j8<=yDegree x) (cover:yDegree x<=28672\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/5*j8<=71546+2*yDegree x) (row:0<=3250*(x 10/2)+2750*uDegree x-6000*yDegree x-1750*(qDegree x-x 14)-2000*qDegree x+9884*(x 4+x 5)-2288*x 5-7116*x 6+7116*j8+625*((x 18-x 19)/2+yDegree x/4)+2000*(((x 18-x 19)/2+yDegree x/4)/8)):Bill x z
 | u3hi63 (high:59920<=yDegree x) (h75:2097152<=34*yDegree x+4*((x 18-x 19)/2)) (row:0<=2098*(x 10/2)+1902*uDegree x-4000*yDegree x-926*(qDegree x-x 14)-1123*qDegree x+6344*(x 4+x 5)-1384*x 5-4680*x 6+1560*(((x 18-x 19)/2+yDegree x/4)/8)):Bill x z
 | e8lo63 (cap74:((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x)\/(59920<=yDegree x/\(0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20))\/(yDegree x<=59920/\((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9)\/((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)/\0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))/\0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)/\0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)/\e8Joint x z/\e8GlobalPrice x z/\e8SharedPrice x z)/\(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25)))))) (row0:0<=29*(x 10/2)+15*uDegree x-4*yDegree x-19*(qDegree x-x 14)-7*qDegree x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+yDegree x/4)) (row1:0<=10*(x 10/2)+3*uDegree x-1*yDegree x-8*(qDegree x-x 14)+26*(x 4+x 5)-10*x 5-10*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+10*x 20+8*x 22) (row2:0<=17*(x 10/2)+10*uDegree x-3*yDegree x-12*(qDegree x-x 14)-4*qDegree x+31*(x 4+x 5)-34*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+2*x 22+6*x 24+1*x 25) (row3:0<=9*(x 10/2)+4*uDegree x-2*yDegree x-8*(qDegree x-x 14)+17*(x 4+x 5)-1*x 5-2*x 6+5*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)+9*x 20+2*x 22+1*x 25) (row4:0<=431*(x 10/2)+200*uDegree x-52*yDegree x-309*(qDegree x-x 14)-71*qDegree x+911*(x 4+x 5)-103*x 5-764*x 6+6*(x 8-z)+94*(((x 18-x 19)/2)+yDegree x/4)+155*x 20+103*x 22+28*x 24+34*x 25) (nn24:0<=x 24) (nn25:0<=x 25) (marked:x 22<=x 5):Bill x z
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
 (pay:0<=167*k+248*(2*r+e)-104*e-83*(g-w)-167*g+452*i+70*b-503*v+15*a-15*z0+144*d+3*c+69*zd+23*y):(0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0):=by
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
 (pay:0<=(1000009)*(i)+(-240617)*(b)+(-711393)*(v)+(341864)*(k)+(257976)*(2*r+e)+(-176328)*(e)+(-169881)*(g-w)+(-200290)*(g)+(106962)*(d)+(54635)*(c)+(204005)*(j8)+(192951)*(ht)+(41946)*(tw)):(0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*((j8:ℚ))+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0)):=by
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
 (pay:0<=287*k+217*(2*r+e)-236*e-143*(g-w)-168*g+852*i-243*b-597*v+5*a-5*z0+90*d+46*c+54*zd+162*ht+259*j8+35*tw):(0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0/\0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht,jy,ftw]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht,jf,ftw]
theorem Account.pu3b (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x)
 (pay:0<=10009*i+(-2284)*b+(-7241)*v+2794*k+3303*(2*r+e)+(-4907)*e+(-2284)*(g-w)+(-1622)*g+571*d+1096*c+6537*j8+2807*ht):(0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jy]
theorem Account.pz3 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=12*k+4*(2*r+e)-16*e-4*(g-w)-6*g+41*i-20*b-19*v+4*d+3*c+2*zd+19*j8):(0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf]
theorem Account.pf2wa (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0)
 (pay:0<=12*k+3*(2*r+e)-e-6*(g-w)-3*g+25*i-7*b-18*v+a-z0+2*d+2*c):(0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd]
theorem Account.pf2wb (ac:Account x z i b v k r e w g a z0 c)
 {ht:ℤ} (fht:(16:ℚ)*ht<=4*(x 18-x 19)+yDegree x)
 (pay:0<=8*k+5*(2*r+e)-3*e-4*(g-w)-4*g+24*i-7*b-16*v+a-z0+2*c+6*ht):(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fht]
theorem Account.pf2wc0 (ac:Account x z i b v k r e w g a z0 c)
 {tw:ℤ} (ftw:tw<=0) {md:ℤ} (fmd:(md:ℚ)<=x 9)
 (pay:0<=6*k+5*(2*r+e)-3*e-5*(g-w)-2*g+21*i-6*b-16*v+a-z0+2*c+2*tw+md):(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,ftw,fmd]
theorem Account.pf2fa (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=8*k+6*(2*r+e)-2*e-4*(g-w)-6*g+19*i-6*b-20*v+2*a-2*z0+4*d+3*c+8*j8):(0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,jf]
theorem Account.pf2fb (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=41*k+41*(2*r+e)-82*e-11*(g-w)-41*g+100*i+3*b-100*v+41*d+2*c+85*zd+97*j8):(0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf]
theorem Account.pf2fc0 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(16:ℚ)*ht<=4*(x 18-x 19)+yDegree x) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*yDegree x+12*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0) {md:ℤ} (fmd:(md:ℚ)<=x 9)
 (pay:0<=19*k+21*(2*r+e)-7*e-17*(g-w)-9*g+66*i-14*b-52*v+4*a-4*z0+d+8*c+3*ht+6*j8+6*tw+md):(0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9):=by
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
 (pay:0<=14*k+4*(2*r+e)-4*e-10*(g-w)-g+30*i-10*b-23*v+a-z0+d+4*c+2*zd+2*j8):(0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy]
theorem Account.pe8d (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) {cr:ℤ} (fcr:(cr:ℚ)<=x 20)
 (pay:0<=15*k+6*(2*r+e)-21*e-7*(g-w)-4*g+26*i-26*v+a-z0+4*d+2*c+zd+2*j8+4*cr):(0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr]
theorem Account.pe8df (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) {md:ℤ} (fmd:(md:ℚ)=x 9)
 (pay:0<=4*k+8*(2*r+e)-6*e-5*(g-w)-g+12*i-11*v+a-z0+d+2*c+6*j8-3*md):(0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,jy,fmd]
theorem Account.pe8dn189 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=(1000009)*(i)+(-387640)*(b)+(-360789)*(v)+(370936)*(k)+(121473)*(2*r+e)+(-43360)*(e)+(-312004)*(g-w)+(-101)*(g)+(44984)*(a-z0)+(103)*(d)+(121310)*(c)+(396578)*(cr)+(316209)*(mk)+(13869)*(ou)+(10455)*(ch)):(0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn191 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=min (x 22) ((x 8-z)/4)) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=(10009)*(i)+(-6585)*(b)+(-9998)*(v)+(5827)*(k)+(2478)*(2*r+e)+(4881)*(e)+(-4177)*(g-w)+(-801)*(g)+(67)*(a-z0)+(803)*(d)+(1265)*(c)+(3146)*(mk)):(0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn192 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=(10009)*(i)+(2)*(b)+(9640)*(v)+(1879)*(k)+(1883)*(2*r+e)+(-2499)*(e)+(-1875)*(g-w)+(-623)*(g)+(625)*(d)+(938)*(c)+(3750)*(cr)+(10000)*(pu)+(3750)*(ou)):(0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn193 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=(100009)*(i)+(-367)*(b)+(-93929)*(v)+(49647)*(k)+(24851)*(2*r+e)+(-7194)*(e)+(-38486)*(g-w)+(-8028)*(g)+(6822)*(a-z0)+(8030)*(d)+(12798)*(c)+(23780)*(cr)+(175)*(pu)+(7546)*(ou)+(1734)*(ch)):(0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=31262*k+16234*(2*r+e)-15905*e-23567*(g-w)-6077*g+67175*i-4356*b-62481*v+2735*a-2735*z0+6077*d+7118*c+2*zd+11640*j8+8791*cr+3687*mk+6722*pu+1201*ou+1636*ch):(0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf,fcr,fmk,fpu,fou,fch]
theorem Account.pe8do (ac:Account x z i b v k r e w g a z0 c)
 {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {ou:ℤ} (fou:(ou:ℚ)<=x 25)
 (pay:0<=14*k+6*(2*r+e)-11*e-13*(g-w)+30*i-8*b-17*v+4*a-4*z0+6*c+18*j8+11*cr+4*mk+9*ou):(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,jy,fcr,fmk,fou]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,jf,fcr,fmk,fou]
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
theorem Account.uAE6 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:120000<=yDegree x)
 {mid72:ℤ} (fee:(mid72:ℚ)<=x 9)
 (pay:0<=24*k+6*(2*r+e)-6*e-14*(g-w)-4*g+56*i-15*b-39*v+4*d+3*(a-z0)+4*c+2*mid72):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE6 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.uAE5 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000)
 (pay:0<=6*k+3*(2*r+e)+1*e-4*(g-w)-2*g+12*i-2*b-11*v+1*(a-z0)+3*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE5 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uAE4 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4))\/(0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16))\/(0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (short76:239*yDegree x<=16777216+196*((x 18-x 19)/2)) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:59*yDegree x<=4194400+52*((x 18-x 19)/2)) {j8:ℤ} (jj:48*(j8:ℚ)<=(2097152+8*((x 18-x 19)/2)+17*yDegree x))
 (axis:F2Axis76 x j8) (step:F2Step76 x j8)
 (payold:0<=6*k+3*(2*r+e)+1*e-2*(g-w)-4*g+12*i-1*b-11*v+4*d+1*(a-z0)+1*c+2*j8)
 (pay:0<=(162000009)*(i)+(30548997)*(b)+(-149454771)*(v)+(72998221)*(k)+(54000008)*(2*r+e)+(18998218)*(e)+(-16003566)*(g-w)+(-72998215)*(g)+(13008915)*(a-z0)+(72998217)*(d)+(16003566)*(c)+(45016047)*(j8)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE4 j8 cap74 short76 ht e0 jj axis step
 unfold F2ShortSurface76
 constructor
 ·have ho:=Int.cast_le (R:=ℚ).mpr payold
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at ho dd
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,ho,dd]
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uAE3 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240))\/(0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) {j8:ℤ} (jj:240*(j8:ℚ)<=(2097152+130*yDegree x+12*((x 18-x 19)/2)))
 {mid72:ℤ} (fee:(mid72:ℚ)<=x 9)
 (pay:0<=22*k+11*(2*r+e)-9*e-14*(g-w)-8*g+56*i-11*b-44*v+8*d+4*(a-z0)+7*c+11*j8+3*mid72):Bill x z:=by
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
 (pay:0<=5831375680*(i)-5620137451*(v)+2617931920*(k)+1993901250*(2*r+e)-700403130*(e)-1517298430*(g-w)-1272229840*(g)+357210430*(a)-357210430*(z0)+1293498120*(d)+331108450*(c)+1324433800*(y)):Bill x z:=by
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
theorem Account.uAQK (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0))) (dn:d<=0) (yn:y<=0)
 (pay:0<=10009*i+564*b+(-9998)*v+3283*k+4991*(2*r+e)+(-2092)*e+(-1724)*(g-w)+(-3277)*g+2899*d+101*c+380*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQK cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.uAQG {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x/\0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)))) (dn:d<=0) (fee:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
 (pay:0<=2177315864*k+640701636*(2*r+e)-545243405*e-768307114*(g-w)-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*d+814183704*j8+480526227*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQG cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.uAQF {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (cap74:(8*65351<=8*yDegree x+(x 18-x 19)/2/\(x 10+6<=2*x 1\/2*x 1<=x 10+4))) (fee:(j8:ℚ)<=x 20)
 (pay:0<=307*k+78*(2*r+e)-255*e-143*(g-w)-60*g+770*i-292*b-450*v+40*d+2*(a-z0)+30*c+4*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQF cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.u3lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0/\0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0/\0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0))\/(0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32)))) (dn:d<=0) (yn:(32:ℚ)*y<=2*(x 18-x 19)+yDegree x) (fee:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (directFee:(j8:ℚ)<=yDegree x) (cover:yDegree x<=28672\/38464<=yDegree x\/yDegree x<=4*((x 18-x 19)/2)+1728\/(5:ℚ)*j8<=71546+2*yDegree x)
 (pay:0<=3250*k+2750*(2*r+e)-6000*e-1750*(g-w)-2000*g+9884*i-2288*b-7116*v+1250*d+7116*j8+625*c+2000*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63 j8 cap74 fee directFee cover
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,dn,yn]
theorem Account.u3hi63 (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (yn:(32:ℚ)*y<=2*(x 18-x 19)+yDegree x) (high:59920<=yDegree x) (h75:2097152<=34*yDegree x+4*((x 18-x 19)/2))
 (pay:0<=2098*k+1902*(2*r+e)-4000*e-926*(g-w)-1123*g+6344*i-1384*b-4680*v+538*d+1560*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3hi63 high h75
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.pe8SharedPrice (ac:Account x z i b v k r e w g a z0 c)
 {cr mk pu ou ch j8:ℤ} (dn:d<=0) (fcr:(cr:ℚ)<=x 20) (mc:0<=mk)
 (mix:(cr:ℚ)<=j8) (jy:(j8:ℚ)<=yDegree x) (fch:(ch:ℚ)<=x 9) (fj:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
 (lead:(4:ℚ)*mk+2*pu<=x 8-z) (bd:(mk:ℚ)+2*pu+3*ou<=e8JointBudget x)
 (fm:(mk:ℚ)<=x 22) (fp:(pu:ℚ)<=x 24) (fo:(ou:ℚ)<=x 25)
 (hq0:0<=(127)*i+(-22)*b+(-142)*v+(63)*k+(32)*(2*r+e)+(-21)*e+(-45)*(g-w)+(-13)*g+(8)*(a-z0)+(13)*d+(13)*c+(23)*j8+(1)*cr+(7)*mk+(13)*pu+(2)*ch)
 (hq1:0<=(127)*i+(-18)*b+(-132)*v+(61)*k+(31)*(2*r+e)+(-26)*e+(-44)*(g-w)+(-12)*g+(5)*(a-z0)+(12)*d+(14)*c+(22)*j8+(13)*cr+(7)*mk+(6)*pu+(6)*ou+(1)*ch)
 (hq2:0<=(2405928125)*i+(-153185516)*b+(-2199133944)*v+(1130744506)*k+(596444673)*(2*r+e)+(-163895825)*e+(-843997431)*(g-w)+(-221549490)*g+(85480000)*(a-z0)+(221549490)*d+(264120438)*c+(373373934)*cr+(153185516)*mk+(199762774)*pu+(187600720)*ou+(29009481)*ch)
 : e8SharedPrice x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have q0:=Int.cast_le (R:=ℚ).mpr hq0
 have q1:=Int.cast_le (R:=ℚ).mpr hq1
 have q2:=Int.cast_le (R:=ℚ).mpr hq2
 have hd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at q0 q1 q2 hd
 have mn:(0:ℚ)<=(mk:ℚ):=by exact_mod_cast mc
 refine ⟨cr,mk,pu,ou,j8,mn,fcr,mix,jy,fj,lead,bd,fm,fp,fo,?_,?_,?_⟩
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,fch,q0]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,fch,q1]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,hd,fch,q2]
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
 (pay:0<=2*(31262*k+16234*(2*r+e)-15905*e-23567*(g-w)-6077*g+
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
theorem Account.e8lo63 {j8 M Fm U:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x)\/(59920<=yDegree x/\(0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20))\/(yDegree x<=59920/\((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9)\/((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9)/\0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4))/\0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25)/\0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9)/\e8Joint x z/\e8GlobalPrice x z/\e8SharedPrice x z)/\(0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25)))))) (dn:d<=0) (fee:(j8:ℚ)<=x 20) (mf:(M:ℚ)<=x 22) (sf:(Fm:ℚ)<=x 24) (ofe:(U:ℚ)<=x 25) (nn24:0<=x 24) (nn25:0<=x 25) (marked:x 22<=x 5)
 (pay0:0<=29*k+15*(2*r+e)-4*e-19*(g-w)-7*g+48*i+2*b-53*v+7*d+4*(a-z0)+5*c)
 (pay1:0<=10*k+3*(2*r+e)-1*e-8*(g-w)+26*i-10*b-10*v+1*(a-z0)+3*c+10*j8+8*M)
 (pay2:0<=17*k+10*(2*r+e)-3*e-12*(g-w)-4*g+31*i-34*v+4*d+1*(a-z0)+3*c+2*M+6*Fm+1*U)
 (pay3:0<=9*k+4*(2*r+e)-2*e-8*(g-w)+17*i-1*b-2*v+5*(a-z0)+3*c+9*j8+2*M+1*U)
 (pay4:0<=431*k+200*(2*r+e)-52*e-309*(g-w)-71*g+911*i-103*b-764*v+71*d+6*(a-z0)+94*c+155*j8+103*M+28*Fm+34*U)
:Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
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
theorem Account.d8 (ac:Account x z i b v k r e w g a z0 c)
 (pay:0<=3*k+10*(2*r+e)-5*e-8*(g-w)+4*c+13*i+3*b-15*v+1*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.d8
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOrderBills69
end
set_option Elab.async false
set_option linter.all false
noncomputable section
namespace ProximityPrize.SubmissionBinaryLower.ucl.Scalar77
open CutSumF
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
structure Point where
 init ::
 x1:ℤ
 x4:ℤ
 x5:ℤ
 x6:ℤ
 z:ℤ
 x7:ℤ
 x20:ℤ
 x22:ℤ
 x24:ℤ
 degreeGate:ℤ
 x8:ℤ
 x9:ℤ
 x10:ℤ
 x11:ℤ
 x12:ℤ
 x13:ℤ
 x14:ℤ
 x15:ℤ
 x16:ℤ
 x17:ℤ
 x18:ℤ
 x19:ℤ
 x25:ℤ
 j8:ℤ
 pu:ℤ
 ou:ℤ
 cr:ℤ
 mk:ℤ
 j:ℤ
private def ctx (x:Point):Int.Internal.Linear.Context:=
 (_B 14 (_B 7 (_B 3 (_B 1 (_L x.x1) (_B 2 (_L x.x4) (_L x.x5))) (_B 5 (_B 4 (_L x.x6) (_L x.z)) (_B 6 (_L x.x7) (_L x.x20)))) (_B 10 (_B 8 (_L x.x22) (_B 9 (_L x.x24) (_L x.degreeGate))) (_B 12 (_B 11 (_L x.x8) (_L x.x9)) (_B 13 (_L x.x10) (_L x.x11))))) (_B 21 (_B 17 (_B 15 (_L x.x12) (_B 16 (_L x.x13) (_L x.x14))) (_B 19 (_B 18 (_L x.x15) (_L x.x16)) (_B 20 (_L x.x17) (_L x.x18)))) (_B 25 (_B 23 (_B 22 (_L x.x19) (_L x.x25)) (_B 24 (_L x.j8) (_L x.pu))) (_B 27 (_B 26 (_L x.ou) (_L x.cr)) (_B 28 (_L x.mk) (_L x.j))))))
private def row0:Formula:=(_le (_m (-1) _v1) (_n 0))
private def row1:Formula:=(_le (_m (-1) _v2) (_n 0))
private def row2:Formula:=(_le (_m (-1) _v3) (_n 0))
private def row3:Formula:=(_le (_a (_m (-1) _v0) _v11) (_n (-2)))
private def row4:Formula:=(_le (_a (_m (-2) _v0) (_a _v12 _v14)) (_n (-5)))
private def row5:Formula:=(_le (_a _v15 (_a (_m (-1) _v17) (_m (-2) _v18))) (_n 0))
private def row6:Formula:=(_le (_a (_m (-1) _v20) _v21) (_n 0))
private def row7:Formula:=(_le (_a (_m (-1) _v13) (_a (_m 2 _v16) (_a (_m 2 _v17) (_a (_m 2 _v18) (_a _v19 (_m (-1) _v20)))))) (_n 0))
private def row8:Formula:=(_le (_a (_m (-1) _v17) (_m 2 _v20)) (_n (-1)))
private def row9:Formula:=(_le (_a (_m (-6) _v1) (_a (_m (-4) _v2) (_a (_m 8 _v3) (_a (_m (-2) _v12) (_a (_m (-2) _v16) (_a _v20 (_m (-1) _v21))))))) (_n (-1048576)))
private def row10:Formula:=(_le (_a (_m (-17) _v0) (_a (_m (-7) _v10) (_a (_m 8 _v13) (_a (_m (-4) _v14) (_a (_m (-16) _v18) (_m 16 _v19)))))) (_n (-52)))
private def row11:Formula:=(_le (_a (_m (-39) _v0) (_a (_m 2 _v10) (_a (_m 8 _v12) (_a (_m 14 _v13) (_a (_m (-14) _v15) (_a (_m 4 _v16) (_a (_m 7 _v19) (_m 7 _v20)))))))) (_n (-108)))
private def row12:Formula:=(_le (_m (-1) _v5) (_n 0))
private def row13:Formula:=(_le (_a (_m 1000 _v0) (_a (_m 1317 _v1) (_a (_m 1317 _v2) (_m (-1145) _v3)))) (_n 323000000))
private def row14:Formula:=(_le (_a (_m (-2) _v0) (_a (_m 2 _v13) (_a (_m (-1) _v14) (_m (-2) _v15)))) (_n (-7)))
private def row15:Formula:=(_le (_a (_m (-1000) _v1) (_a (_m (-1184) _v2) (_a (_m 1000 _v3) (_a (_m 44 _v4) (_a (_m (-44) _v10) (_a (_m (-300) _v11) (_a (_m (-700) _v16) (_a (_m (-298) _v17) (_a (_m (-613) _v19) (_a (_m (-44) _v20) (_m 27 _v21))))))))))) (_n (-367001600)))
private def pay_CrossEven73:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 215209610 _v1) (_a (_m 107586953 _v2) (_a (_m (-108253746) _v3) (_a (_m (-12429906) _v4) (_m 6619 _v5)))))) (_n 27981487895810))
private def row17:Formula:=(_le (_a (_m (-1) _v0) _v10) (_n 0))
private def row18:Formula:=(_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a _v17 (_m 2 _v19)))) (_n (-1)))
private def row19:Formula:=(_le (_a (_m (-9) _v0) (_a _v10 (_a (_m 4 _v12) (_a (_m 4 _v16) (_a _v17 (_m (-2) _v20)))))) (_n (-24)))
private def row20:Formula:=(_le (_a (_m (-4) _v1) (_a (_m (-4) _v2) (_a (_m (-4) _v3) (_a (_m (-1) _v12) (_a (_m (-2) _v16) (_a (_m 2 _v17) (_a (_m (-2) _v19) (_a _v20 (_m (-7) _v21))))))))) (_n (-1048576)))
private def row21:Formula:=(_le (_a (_m (-3) _v0) (_a (_m 2 _v13) (_a (_m (-1) _v14) (_a (_m (-2) _v15) (_a _v19 _v20))))) (_n (-9)))
private def row22:Formula:=(_le (_a (_m 3 _v3) _v5) (_n 286500))
private def row23:Formula:=(_le _v0 (_n 427000))
private def row24:Formula:=(_le (_a (_m (-4) _v0) (_a _v14 (_a (_m 2 _v15) (_a (_m 4 _v16) (_a (_m (-4) _v18) (_m 4 _v19)))))) (_n (-11)))
private def pay_CrossEF71_1:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 192752603 _v1) (_a (_m 96311776 _v2) (_a (_m (-96330547) _v3) (_a (_m (-17130455) _v4) (_m (-57034) _v5)))))) (_n 27210548828190))
private def row26:Formula:=(_le (_a (_m (-4000) _v1) (_a (_m (-3384) _v2) (_a (_m 3132 _v3) (_a (_m 216 _v4) (_a (_m (-300) _v10) (_a (_m (-308) _v12) (_a (_m (-1672) _v16) (_a (_m (-1207) _v17) (_a (_m (-1964) _v19) (_a (_m 454 _v20) (_m (-4) _v21))))))))))) (_n (-876609536)))
private def pay_P6Cross74x2:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 231626653 _v1) (_a (_m 115798851 _v2) (_a (_m (-110058909) _v3) (_a (_m (-9166354) _v4) (_m 1937463 _v5)))))) (_n 28830782222384))
private def pay_41:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 255700725 _v1) (_a (_m 127841514 _v2) (_a (_m (-121042665) _v3) (_m 819 _v5))))) (_n 31731199638881))
private def pay_CrossEighth64_1:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 237497728 _v1) (_a (_m 118731276 _v2) (_a (_m (-106700468) _v3) (_a (_m (-7312345) _v4) (_m (-149928) _v5)))))) (_n 29650851035673))
private def pay_MuTail72_1:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 225457845 _v1) (_a (_m 112717040 _v2) (_a (_m (-106904585) _v3) (_a (_m (-9587880) _v4) (_m 245 _v5)))))) (_n 28743400352673))
private def pay_clip_uAQF_0_1:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 235875336 _v1) (_a (_m 117925567 _v2) (_a (_m (-109033178) _v3) (_a (_m (-8039611) _v4) (_m 2941105 _v5)))))) (_n 29258495920543))
private def row32:Formula:=(_le (_a (_m (-400) _v1) (_a (_m (-400) _v2) (_a (_m 344 _v3) (_a (_m 32 _v4) (_a (_m (-32) _v10) (_a (_m (-86) _v12) (_a (_m (-224) _v16) (_a (_m (-123) _v17) (_a (_m (-168) _v19) (_a (_m 58 _v20) (_m 20 _v21))))))))))) (_n (-117440512)))
private def row33:Formula:=(_al (_bo (_le (_a _v10 (_a _v11 (_a (_m (-3) _v17) (_a (_m (-4) _v18) (_m 2 _v20))))) (_n 0)) (_bo (_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a (_m 3 _v17) (_a (_m 4 _v18) (_m (-2) _v20))))) (_n 0)) (_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a (_m 2 _v17) (_a (_m 2 _v19) (_m (-2) _v20))))) (_n 0)))) (_al (_bo (_le (_a _v17 (_a (_m 4 _v18) (_m (-2) _v19))) (_n 0)) (_bo (_le (_a (_m (-1) _v17) (_a (_m (-4) _v18) (_m 2 _v19))) (_n 0)) (_le (_a _v10 (_a _v11 (_a (_m (-3) _v17) (_a (_m (-4) _v18) (_m 2 _v20))))) (_n 0)))) (_bo (_le (_a _v10 (_a _v11 (_a (_m (-2) _v17) (_a (_m (-2) _v19) (_m 2 _v20))))) (_n 0)) (_bo (_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a (_m 2 _v17) (_a (_m 2 _v19) (_m (-2) _v20))))) (_n 0)) (_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a (_m 3 _v17) (_a (_m 4 _v18) (_m (-2) _v20))))) (_n 0))))))
private def row34:Formula:=(_al (_le (_a (_m (-192) _v1) (_a (_m (-136) _v2) (_a (_m 128 _v3) (_a (_m 8 _v4) (_a (_m (-8) _v10) (_a (_m (-32) _v12) (_a (_m (-32) _v16) (_a (_m (-23) _v17) (_a (_m (-40) _v19) (_a (_m 12 _v20) (_m (-6) _v21))))))))))) (_n (-33554432))) (_al (_le (_a (_m (-42) _v1) (_a (_m (-30) _v2) (_a (_m 32 _v3) (_a (_m 2 _v4) (_a (_m (-2) _v10) (_a (_m (-2) _v11) (_a (_m (-6) _v12) (_a (_m (-10) _v16) (_a (_m (-5) _v17) (_a (_m (-10) _v19) (_a (_m 5 _v20) (_m (-5) _v21)))))))))))) (_n (-7340032))) (_le (_a (_m (-50) _v1) (_a (_m (-36) _v2) (_a (_m 36 _v3) (_a (_m 2 _v4) (_a (_m (-2) _v10) (_a (_m (-12) _v12) (_a (_m (-12) _v16) (_a (_m (-5) _v17) (_a (_m (-6) _v19) (_a (_m 7 _v20) (_m (-3) _v21))))))))))) (_n (-9437184)))))
private def row35:Formula:=(_le (_a (_m (-1) _v17) (_m 2 _v20)) (_n (-8)))
private def row36:Formula:=(_le (_a (_m (-1) _v17) (_m 2 _v21)) (_n (-120000)))
private def pay_CrossPlus73:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 231445844 _v1) (_a (_m 115710013 _v2) (_a (_m (-109300709) _v3) (_a (_m (-9001939) _v4) (_m 11101 _v5)))))) (_n 28884973485887))
private def pay_EvenPayer47:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 240054321 _v1) (_a (_m 120015469 _v2) (_a (_m (-111864988) _v3) (_a (_m (-7968830) _v4) (_m 12030 _v5)))))) (_n 29280882177678))
private def pay_EvenPayer61:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 238901009 _v1) (_a (_m 119439796 _v2) (_a (_m (-110832618) _v3) (_a (_m (-7929561) _v4) (_m 11415 _v5)))))) (_n 29283348980756))
private def pay_63:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 253282445 _v1) (_a (_m 126631962 _v2) (_a (_m (-118654826) _v3) (_m 858 _v5))))) (_n 31768833630448))
private def row41:Formula:=(_le (_a _v13 (_a (_m (-2) _v14) (_m (-2) _v15))) (_n (-2)))
private def row42:Formula:=(_le (_a (_m (-2) _v10) (_a _v13 (_m (-4) _v16))) (_n 0))
private def row43:Formula:=(_le (_a _v17 (_m (-2) _v21)) (_n 120000))
private def row44:Formula:=(_le (_a (_m (-48) _v1) (_a (_m (-40) _v2) (_a (_m 44 _v3) (_a (_m 4 _v4) (_a (_m (-4) _v10) (_a (_m (-12) _v12) (_a (_m (-16) _v16) (_a (_m (-19) _v17) (_a (_m (-12) _v19) (_a (_m 6 _v20) (_m 20 _v21))))))))))) (_n (-12582912)))
private def pay_CrossMu63:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 236333372 _v1) (_a (_m 118153694 _v2) (_a (_m (-111463662) _v3) (_a (_m (-8599892) _v4) (_m 11637 _v5)))))) (_n 29031895606084))
private def row46:Formula:=(_le (_m (-1) _v14) (_n 0))
private def row47:Formula:=(_le (_a (_m 239 _v17) (_a (_m (-98) _v20) (_m (-380) _v21))) (_n 16777216))
private def row48:Formula:=(_le (_a (_m (-17) _v17) (_a (_m (-4) _v20) (_a (_m 38 _v21) (_m 48 _v28)))) (_n 2097152))
private def row49:Formula:=(_al (_le (_a (_m 301 _v17) (_a (_m (-118) _v20) (_m (-484) _v21))) (_n 20971520)) (_le (_a (_m (-1923) _v17) (_a (_m (-26) _v20) (_a (_m 3872 _v21) (_m 2560 _v28)))) (_n 20971520)))
private def row50:Formula:=(_le (_a (_m (-48) _v1) (_a (_m (-44) _v2) (_a (_m 44 _v3) (_a (_m 4 _v4) (_a (_m (-4) _v10) (_a (_m (-12) _v12) (_a (_m (-8) _v16) (_a (_m (-17) _v17) (_a (_m (-12) _v19) (_a (_m 10 _v20) (_a (_m 12 _v21) (_m (-8) _v28)))))))))))) (_n (-12582912)))
private def row51:Formula:=(_le (_a (_m (-324000018) _v1) (_a (_m (-385098012) _v2) (_a (_m 298909542 _v3) (_a (_m 26017830 _v4) (_a (_m (-26017830) _v10) (_a (_m (-72998221) _v12) (_a (_m (-32007132) _v16) (_a (_m (-153998235) _v17) (_a (_m (-108000016) _v19) (_a (_m 72998215 _v20) (_a (_m 126998239 _v21) (_m (-90032094) _v28)))))))))))) (_n (-93325131513856)))
private def pay_CrossFour73:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 228473269 _v1) (_a (_m 114222381 _v2) (_a (_m (-110065081) _v3) (_a (_m (-9932674) _v4) (_m 9621 _v5)))))) (_n 28593096706359))
private def row53:Formula:=(_al (_le (_a (_m (-1140) _v1) (_a (_m (-780) _v2) (_a (_m 1200 _v3) (_a (_m 120 _v4) (_a (_m (-120) _v10) (_a (_m (-240) _v12) (_a (_m (-240) _v16) (_a (_m (-545) _v17) (_a (_m (-360) _v19) (_a (_m 198 _v20) (_m 532 _v21))))))))))) (_n (-310378496))) (_al (_le (_a (_m (-5280) _v1) (_a (_m (-4160) _v2) (_a (_m 4160 _v3) (_a (_m 320 _v4) (_a (_m (-320) _v10) (_a (_m (-80) _v11) (_a (_m (-760) _v12) (_a (_m (-1360) _v16) (_a (_m (-1555) _v17) (_a (_m (-1680) _v19) (_a (_m 648 _v20) (_m 782 _v21)))))))))))) (_n (-1086324736))) (_le (_a (_m (-12000) _v1) (_a (_m (-12360) _v2) (_a (_m 12000 _v3) (_a (_m (-2460) _v12) (_a (_m (-1320) _v16) (_a (_m (-1445) _v17) (_a (_m (-4920) _v19) (_a (_m (-2391) _v20) (_m 361 _v21))))))))) (_n (-3169845248)))))
private def row54:Formula:=(_le (_a (_m (-1) _v0) _v4) (_n 0))
private def row55:Formula:=(_le (_a (_m (-319000) _v1) (_a (_m (-319000) _v2) (_a (_m 308066 _v3) (_a (_m (-7200) _v11) (_a (_m (-45750) _v12) (_a (_m (-62700) _v16) (_a (_m (-93625) _v17) (_a (_m (-155900) _v19) (_a (_m 72850 _v20) (_m (-41500) _v21)))))))))) (_n (-80845209600)))
private def row56:Formula:=(_le (_a (_m (-2) _v0) (_a _v14 (_m 2 _v15))) (_n (-3)))
private def row57:Formula:=(_le (_a (_m (-2970072) _v1) (_a (_m (-2970072) _v2) (_a (_m 2812040 _v3) (_a (_m 118390 _v11) (_a (_m (-374585) _v12) (_a (_m (-668908) _v16) (_a (_m (-1013837) _v17) (_a (_m (-9532) _v18) (_a (_m (-1688454) _v19) (_a (_m 653265 _v20) (_m (-323577) _v21))))))))))) (_n (-743481287996)))
private def row58:Formula:=(_le (_a (_m (-184000) _v1) (_a (_m (-184000) _v2) (_a (_m 216106 _v3) (_a (_m (-30000) _v12) (_a (_m (-6800) _v16) (_a (_m (-61000) _v17) (_a (_m (-118600) _v19) (_a (_m 56625 _v20) (_m (-53225) _v21))))))))) (_n (-61472768000)))
private def row59:Formula:=(_le (_a (_m (-92352) _v1) (_a (_m (-92352) _v2) (_a (_m 96800 _v3) (_a (_m (-7900) _v12) (_a (_m (-13352) _v16) (_a (_m (-35438) _v17) (_a (_m (-64200) _v19) (_a (_m 24395 _v20) (_m (-17719) _v21))))))))) (_n (-25580011520)))
private def row60:Formula:=(_le (_a (_m (-55100) _v1) (_a (_m (-55100) _v2) (_a (_m 54813 _v3) (_a (_m (-12450) _v12) (_a (_m (-4400) _v16) (_a (_m (-11300) _v17) (_a (_m (-20400) _v19) (_a (_m 13800 _v20) (_m (-11600) _v21))))))))) (_n (-14470348800)))
private def row61:Formula:=(_le (_a (_m (-73208155764) _v1) (_a (_m (-35456580148) _v2) (_a (_m 61198878464 _v3) (_a (_m 967733004 _v4) (_a (_m (-967733004) _v10) (_a (_m (-9437893904) _v12) (_a (_m (-12691384428) _v16) (_a (_m (-19444917701) _v17) (_a (_m (-32544143188) _v19) (_a (_m 14645326332 _v20) (_m (-8299634118) _v21))))))))))) (_n (-16550289597267968)))
private def row62:Formula:=(_le (_a (_m (-10009) _v1) (_a (_m (-8601) _v2) (_a (_m 8131 _v3) (_a (_m (-737) _v11) (_a (_m (-1581) _v12) (_a (_m (-1083) _v16) (_a (_m (-1693) _v17) (_a (_m (-2835) _v19) (_a (_m 2052 _v20) (_m (-1501) _v21)))))))))) (_n (-2151677952)))
private def pay_FirstPlan60:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 238909227 _v1) (_a (_m 119442645 _v2) (_a (_m (-110074443) _v3) (_a (_m (-7755673) _v4) (_m 13348 _v5)))))) (_n 29357061580561))
private def row64:Formula:=(_le (_a (_m (-1600) _v1) (_a (_m (-1600) _v2) (_a (_m 2904 _v3) (_a (_m (-400) _v12) (_a (_m (-800) _v17) (_a (_m (-1600) _v19) (_a (_m 775 _v20) (_m (-775) _v21)))))))) (_n (-812646400)))
private def row65:Formula:=(_al (_le (_a (_m (-28) _v1) (_a (_m (-28) _v2) (_a (_m 54 _v3) (_a _v11 (_a (_m (-7) _v12) (_a (_m (-16) _v17) (_a (_m (-32) _v19) (_a (_m 14 _v20) (_m (-14) _v21))))))))) (_n (-14680064))) (_le (_a (_m (-28) _v1) (_a (_m (-28) _v2) (_a (_m 66 _v3) (_a (_m 6 _v11) (_a (_m (-7) _v12) (_a (_m (-8) _v16) (_a (_m (-26) _v17) (_a (_m (-48) _v19) (_a (_m 17 _v20) (_m (-13) _v21)))))))))) (_n (-17825792))))
private def row66:Formula:=(_le (_a (_m (-17) _v17) (_a (_m (-1) _v20) (_m 35 _v21))) (_n (-1048576)))
private def row67:Formula:=(_le (_a (_m (-25376) _v1) (_a (_m (-19840) _v2) (_a (_m 18720 _v3) (_a (_m (-4196) _v12) (_a (_m (-3704) _v16) (_a (_m 8197 _v17) (_a (_m (-7608) _v19) (_a (_m 3708 _v20) (_m (-27710) _v21))))))))) (_n (-4297064448)))
private def row68:Formula:=(_le (_a (_m (-1) _v5) _v6) (_n 0))
private def row69:Formula:=(_le (_a (_m (-1) _v2) _v7) (_n 0))
private def row70:Formula:=(_le (_a (_m (-104) _v1) (_a (_m (-64) _v2) (_a (_m 40 _v3) (_a (_m 4 _v4) (_a (_m (-40) _v6) (_a (_m (-32) _v7) (_a (_m (-4) _v10) (_a (_m (-20) _v12) (_a (_m (-32) _v16) (_a (_m (-11) _v17) (_a (_m (-12) _v19) (_m 10 _v20)))))))))))) (_n (-16777216)))
private def row71:Formula:=(_le (_a (_m (-60) _v1) (_a (_m (-40) _v2) (_a (_m 46 _v3) (_a (_m 2 _v4) (_a (_m (-2) _v10) (_a (_m (-14) _v12) (_a (_m (-20) _v16) (_a (_m (-6) _v17) (_a (_m (-8) _v19) (_a (_m 5 _v20) (_m (-1) _v21))))))))))) (_n (-11534336)))
private def row72:Formula:=(_le (_a _v4 (_m (-1) _v10)) (_n 0))
private def row73:Formula:=(_al (_le (_a (_m (-1) _v0) (_a (_m 2 _v16) (_a (_m (-2) _v18) (_m 2 _v19)))) (_n (-4))) (_le (_a (_m (-2) _v0) (_a (_m (-2) _v11) (_a _v14 (_a (_m 2 _v15) (_a (_m 4 _v16) (_a (_m (-4) _v18) (_m 4 _v19))))))) (_n (-7))))
private def row74:Formula:=(_le (_m (-1) _v8) (_n 0))
private def row75:Formula:=(_le (_m (-1) _v7) (_n 0))
private def row76:Formula:=(_le (_m (-1) _v22) (_n 0))
private def row77:Formula:=(_le (_a (_m 2 _v3) (_a (_m (-1) _v4) (_a (_m 2 _v5) (_a (_m 2 _v7) (_a (_m (-1) _v10) (_m 2 _v22)))))) (_n 0))
private def row78:Formula:=(_le (_a (_m (-192) _v1) (_a (_m (-200) _v2) (_a (_m 212 _v3) (_a (_m 16 _v4) (_a (_m (-16) _v10) (_a (_m (-58) _v12) (_a (_m (-76) _v16) (_a (_m (-49) _v17) (_a (_m (-60) _v19) (_a (_m 42 _v20) (_m (-4) _v21))))))))))) (_n (-54525952)))
private def row79:Formula:=(_le (_a (_m (-124) _v1) (_a (_m (-124) _v2) (_a (_m 136 _v3) (_a (_m 4 _v4) (_a (_m (-8) _v7) (_a (_m (-24) _v8) (_a (_m (-4) _v10) (_a (_m (-34) _v12) (_a (_m (-48) _v16) (_a (_m (-31) _v17) (_a (_m (-40) _v19) (_a (_m 26 _v20) (_a (_m (-4) _v21) (_m (-4) _v22)))))))))))))) (_n (-33554432)))
private def row80:Formula:=(_le (_a (_m (-68) _v1) (_a (_m (-64) _v2) (_a (_m 8 _v3) (_a (_m 20 _v4) (_a (_m (-36) _v6) (_a (_m (-8) _v7) (_a (_m (-20) _v10) (_a (_m (-18) _v12) (_a (_m (-32) _v16) (_a (_m (-11) _v17) (_a (_m (-16) _v19) (_a (_m 10 _v20) (_a (_m (-4) _v21) (_m (-4) _v22)))))))))))))) (_n (-16777216)))
private def row81:Formula:=(_le (_a (_m (-1) _v17) (_m 2 _v21)) (_n (-59920)))
private def row82:Formula:=(_le (_a (_m (-52) _v1) (_a (_m (-52) _v2) (_a (_m 52 _v3) (_a (_m 2 _v4) (_a (_m (-8) _v6) (_a (_m (-2) _v10) (_a (_m (-15) _v12) (_a (_m (-14) _v16) (_a (_m 25 _v17) (_a (_m (-12) _v19) (_a (_m 8 _v20) (_m (-70) _v21)))))))))))) (_n (-11534336)))
private def row83:Formula:=(_le (_a (_m (-1) _v9) _v22) (_n 0))
private def pay_NewTail711_1:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 245860325 _v1) (_a (_m 122916697 _v2) (_a (_m (-108641381) _v3) (_a (_m (-6319769) _v4) (_m 5052038 _v5)))))) (_n 30110893330526))
private def pay_NewTail711_2:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 274742357 _v1) (_a (_m 137363617 _v2) (_a (_m 56619 _v3) (_a (_m (-1333393) _v4) (_m 46344011 _v5)))))) (_n 43405214459397))
private def pay_TailFinish65:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 253722706 _v1) (_a (_m 126847765 _v2) (_a (_m (-100902295) _v3) (_a (_m (-4780657) _v4) (_m 8615041 _v5)))))) (_n 31348008787848))
private def pay_TwinPayment64:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 248561660 _v1) (_a (_m 124267880 _v2) (_a (_m (-102907819) _v3) (_a (_m (-5445134) _v4) (_m 7089769 _v5)))))) (_n 30788038233721))
private def pay_global_0_1:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 236514613 _v1) (_a (_m 118245558 _v2) (_a (_m (-120783535) _v3) (_a (_m (-8604190) _v4) (_a (_m 901 _v5) (_a (_m 14959478 _v6) (_m 13577263 _v9)))))))) (_n 29306863272647))
private def pay_tier_0_55_80_2:Formula:=(_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-6296875))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256152173 _v1) (_a (_m 128067384 _v2) (_a (_m (-120158183) _v3) (_a (_m (-158) _v5) (_a (_m 25792950 _v6) (_a (_m 18185537 _v7) (_a (_m 33258346 _v8) (_m 6082165 _v9))))))))) (_n 31813928396919)))))
private def pay_tier_0_120_165_2:Formula:=(_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-7000000))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256152468 _v1) (_a (_m 128067527 _v2) (_a (_m (-120158531) _v3) (_a (_m (-167) _v5) (_a (_m 25775014 _v6) (_a (_m 18180457 _v7) (_a (_m 33258482 _v8) (_m 6077794 _v9))))))))) (_n 31818116767707)))))
private def pay_tier_0_165_1040_2:Formula:=(_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-7578125))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256152710 _v1) (_a (_m 128067644 _v2) (_a (_m (-120158817) _v3) (_a (_m (-175) _v5) (_a (_m 25760264 _v6) (_a (_m 18176279 _v7) (_a (_m 33258594 _v8) (_m 6074200 _v9))))))))) (_n 31821561156871)))))
private def pay_tier_0_80_120_6:Formula:=(_al (_lt (_a (_m (-453) _v6) (_m (-187) _v9)) (_n (-37400000))) (_al (_lt (_a (_m (-832) _v1) (_a (_m (-832) _v2) (_a (_m 10 _v3) (_a (_m (-970) _v4) (_a (_m (-832) _v5) (_a (_m 906 _v6) (_m 374 _v9))))))) (_n (-406120793))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-832) _v1) (_a (_m (-832) _v2) (_a (_m 10 _v3) (_a (_m (-969) _v4) (_a (_m (-832) _v5) (_a (_m 906 _v6) (_m 374 _v9)))))))) (_n (-406120794))) (_le (_a (_m 100000000 _v0) (_a (_m 232649990 _v1) (_a (_m 116288390 _v2) (_a (_m (-109662851) _v3) (_a (_m (-8885824) _v4) (_a (_m 37 _v5) (_a (_m 15324912 _v6) (_m 18515492 _v9)))))))) (_n 28966900772121)))))
private def pay_qt_q1:Formula:=(_al (_lt (_a (_m (-741) _v1) (_a (_m (-741) _v2) (_a (_m 327 _v3) (_a (_m (-826) _v4) (_m (-31) _v5))))) (_n (-323055664))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1482) _v1) (_a (_m (-1482) _v2) (_a (_m 654 _v3) (_a (_m (-1651) _v4) (_m (-62) _v5)))))) (_n (-646111329))) (_le (_a (_m 100000000 _v0) (_a (_m 237373785 _v1) (_a (_m 118670360 _v2) (_a (_m (-106573115) _v3) (_a (_m (-7308465) _v4) (_a (_m (-102133) _v5) (_m 17963496 _v6))))))) (_n 29662870451711))))
private def row94:Formula:=(_le (_a (_m (-1) _v6) _v8) (_n 0))
private def row95:Formula:=(_le (_a _v17 (_m (-2) _v21)) (_n 59920))
private def row96:Formula:=(_le (_a (_m (-24) _v1) (_a (_m (-24) _v2) (_a (_m 22 _v3) (_a (_m 2 _v4) (_a (_m (-2) _v10) (_a (_m 6 _v11) (_a (_m (-4) _v12) (_a (_m (-10) _v16) (_a (_m (-17) _v17) (_a (_m (-16) _v19) (_a (_m 4 _v20) (_m 14 _v21)))))))))))) (_n (-6291456)))
private def row97:Formula:=(_le (_a _v4 (_a (_m 2 _v7) (_m (-1) _v10))) (_n 0))
private def pay_MuTail72:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 230568392 _v1) (_a (_m 115272263 _v2) (_a (_m (-110495313) _v3) (_a (_m (-9620797) _v4) (_m 227 _v5)))))) (_n 28689249790156))
private def pay_P6Cross74x7:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 232465859 _v1) (_a (_m 116219189 _v2) (_a (_m (-110420642) _v3) (_a (_m (-9098323) _v4) (_m 1942065 _v5)))))) (_n 28853892605047))
private def row100:Formula:=(_le (_a (_m (-26) _v1) (_a (_m (-32) _v2) (_a (_m 30 _v3) (_a (_m 2 _v4) (_a (_m (-2) _v10) (_a (_m (-3) _v12) (_a (_m (-16) _v16) (_a (_m (-12) _v17) (_a (_m (-20) _v19) (_m 4 _v20)))))))))) (_n (-8388608)))
private def row101:Formula:=(_al (_le _v14 (_n 0)) (_al (_bo (_le (_a (_m (-4) _v14) (_a (_m 4 _v16) (_a _v17 (_m (-2) _v20)))) (_n (-4))) (_le (_a (_m 4 _v14) (_a (_m (-4) _v16) (_a (_m (-1) _v17) (_m 2 _v20)))) (_n 4))) (_al (_le (_a (_m (-1) _v0) (_a _v10 (_m 4 _v14))) (_n 0)) (_le (_a _v10 (_a (_m (-1) _v11) (_m 2 _v14))) (_n 2)))))
private def row102:Formula:=(_al (_bo (_le (_a _v12 (_m (-1) _v13)) (_n 0)) (_bo (_le (_a (_m (-1) _v12) _v13) (_n 0)) (_le (_a (_m 2 _v10) (_a (_m (-1) _v12) (_m 4 _v16))) (_n 0)))) (_al (_bo (_le (_a (_m (-2) _v10) (_a _v12 (_m (-4) _v16))) (_n 0)) (_bo (_le (_a (_m 2 _v10) (_a (_m (-1) _v12) (_m 4 _v16))) (_n 0)) (_le (_a (_m (-1) _v12) _v13) (_n 0)))) (_bo (_le (_a (_m (-2) _v10) (_a _v13 (_m (-4) _v16))) (_n 0)) (_bo (_le (_a (_m 2 _v10) (_a (_m (-1) _v13) (_m 4 _v16))) (_n 0)) (_le (_a _v12 (_m (-1) _v13)) (_n 0))))))
private def row103:Formula:=(_le (_a (_m (-22) _v0) (_a (_m (-3) _v10) (_a (_m 16 _v13) (_a (_m (-15) _v14) (_a (_m (-13) _v15) (_a (_m (-6) _v18) (_a (_m 9 _v19) (_m 3 _v20)))))))) (_n (-70)))
private def row104:Formula:=(_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a (_m 2 _v17) (_m 4 _v18)))) (_n (-1)))
private def row105:Formula:=(_le (_m (-1) _v6) (_n 0))
private def pay_clip_u3lo63_0_1:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 236933797 _v1) (_a (_m 118453029 _v2) (_a (_m (-109032200) _v3) (_a (_m (-7855175) _v4) (_m 3120992 _v5)))))) (_n 29334188496668))
private def pay_fit_u3hi63_0_0_2_local:Formula:=(_al (_lt (_m (-1) _v0) (_n (-427000))) (_al (_lt (_m (-1) _v3) (_n (-95500))) (_al (_lt (_m (-1) _v5) (_n (-286500))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-4) _v1) (_a (_m (-2) _v2) (_m 2 _v3)))) (_n (-280420))) (_al (_lt (_a (_m (-1186) _v1) (_a (_m (-1186) _v2) (_a (_m 4746 _v3) (_m (-1186) _v5)))) (_n 220029249)) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1186) _v1) (_a (_m (-1186) _v2) (_a (_m 4746 _v3) (_m (-1186) _v5))))) (_n 220029248)) (_le (_a (_m 100000000 _v0) (_a (_m 250714662 _v1) (_a (_m 125351802 _v2) (_a (_m (-117278302) _v3) (_m 933 _v5))))) (_n 31815330843091))))))))
private def pay_fit_uAQF_1_1_2_local:Formula:=(_al (_lt (_m (-1) _v0) (_n (-427000))) (_al (_lt (_m (-1) _v3) (_n (-95500))) (_al (_lt (_m (-1) _v5) (_n (-286500))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-4) _v1) (_a (_m (-2) _v2) (_m 2 _v3)))) (_n (-280420))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1110) _v1) (_a (_m (-1110) _v2) (_a (_m 4434 _v3) (_m (-1110) _v5))))) (_n 200259130)) (_al (_lt (_a (_m (-1110) _v1) (_a (_m (-1110) _v2) (_a (_m 4434 _v3) (_m (-1110) _v5)))) (_n 200259131)) (_le (_a (_m 100000000 _v0) (_a (_m 250789049 _v1) (_a (_m 125388544 _v2) (_a (_m (-117392815) _v3) (_m 820 _v5))))) (_n 31809651005911))))))))
private def pay_fit_uAQF_1_1_2:Formula:=(_al (_lt (_a (_m (-1110) _v1) (_a (_m (-1110) _v2) (_a (_m 4434 _v3) (_m (-1110) _v5)))) (_n 200259131)) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1110) _v1) (_a (_m (-1110) _v2) (_a (_m 4434 _v3) (_m (-1110) _v5))))) (_n 200259130)) (_le (_a (_m 100000000 _v0) (_a (_m 250792084 _v1) (_a (_m 125390435 _v2) (_a (_m (-117394692) _v3) (_m 1567 _v5))))) (_n 31815349120243))))
private def pay_fit_uAQF_1_1_25_local:Formula:=(_al (_lt (_m (-1) _v0) (_n (-427000))) (_al (_lt (_m (-1) _v3) (_n (-95500))) (_al (_lt (_m (-1) _v5) (_n (-286500))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-4) _v1) (_a (_m (-2) _v2) (_m 2 _v3)))) (_n (-280420))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1110) _v1) (_a (_m (-1110) _v2) (_a (_m 4434 _v3) (_m (-1110) _v5))))) (_n 176141905)) (_al (_le (_a (_m 100000000 _v0) (_a (_m 250973503 _v1) (_a (_m 125480766 _v2) (_a (_m (-117545582) _v3) (_m 820 _v5))))) (_n 31802892370043)) (_lt (_a (_m (-555) _v1) (_a (_m (-555) _v2) (_a (_m 2217 _v3) (_m (-555) _v5)))) (_n 88070953))))))))
private def pay_fit_uAQF_1_1_25:Formula:=(_al (_lt (_a (_m (-555) _v1) (_a (_m (-555) _v2) (_a (_m 2217 _v3) (_m (-555) _v5)))) (_n 88070953)) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1110) _v1) (_a (_m (-1110) _v2) (_a (_m 4434 _v3) (_m (-1110) _v5))))) (_n 176141905)) (_le (_a (_m 100000000 _v0) (_a (_m 250976534 _v1) (_a (_m 125482654 _v2) (_a (_m (-117547455) _v3) (_m 1565 _v5))))) (_n 31808593385936))))
private def pay_j_uAQF_0_1:Formula:=(_al (_lt (_a (_m (-2362) _v1) (_a (_m (-2362) _v2) (_a (_m 626 _v3) (_a (_m (-2621) _v4) (_m (-1370) _v5))))) (_n (-1003928713))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-2362) _v1) (_a (_m (-2362) _v2) (_a (_m 626 _v3) (_a (_m (-2620) _v4) (_m (-1370) _v5)))))) (_n (-1003928714))) (_le (_a (_m 100000000 _v0) (_a (_m 232664793 _v1) (_a (_m 116320466 _v2) (_a (_m (-105997076) _v3) (_a (_m (-7930173) _v4) (_m 3416286 _v5)))))) (_n 29423397915020))))
private def row113:Formula:=(_le (_a _v13 (_a (_m (-2) _v16) (_a (_m (-2) _v17) (_a (_m (-2) _v18) (_a (_m (-1) _v19) _v20))))) (_n 0))
private def row114:Formula:=(_le (_a (_m (-2) _v1) (_a (_m (-2) _v2) (_a (_m (-2) _v3) (_a (_m 3 _v4) (_a (_m (-2) _v6) (_a (_m (-3) _v10) (_a (_m (-2) _v11) (_a (_m 4 _v17) (_m (-2) _v22))))))))) (_n 0))
private def row115:Formula:=(_le (_a _v13 (_a (_m (-2) _v15) (_a (_m (-2) _v16) (_a (_m 2 _v18) (_a (_m (-1) _v19) _v20))))) (_n 0))
private def pay_CrossPlan432:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 224469470 _v1) (_a (_m 112221967 _v2) (_a (_m (-110192577) _v3) (_a (_m (-10968671) _v4) (_m 6724 _v5)))))) (_n 28333181477026))
private def row117:Formula:=(_le (_a (_m (-1496) _v1) (_a (_m (-928) _v2) (_a (_m 2048 _v3) (_a (_m 184 _v4) (_a (_m (-184) _v10) (_a (_m (-372) _v12) (_a (_m (-464) _v13) (_a (_m 464 _v15) (_a (_m 744 _v16) (_a (_m (-327) _v17) (_a (_m (-92) _v19) (_a (_m (-94) _v20) (_a (_m 644 _v21) (_m (-560) _v28)))))))))))))) (_n (-486539264)))
private def row118:Formula:=(_le (_a (_m (-11662751360) _v1) (_a (_m (-11662751360) _v2) (_a (_m 11240274902 _v3) (_a (_m 714420860 _v4) (_a (_m (-714420860) _v10) (_a (_m (-2617931920) _v12) (_a (_m (-3034596860) _v16) (_a (_m (-2752550465) _v17) (_a (_m (-3987802500) _v19) (_a (_m 2458419820 _v20) (_m (-941121390) _v21))))))))))) (_n (-2925032395243520)))
private def row119:Formula:=(_le (_a (_m (-72) _v1) (_a (_m (-72) _v2) (_a (_m 96 _v3) (_a (_m 8 _v4) (_a (_m (-8) _v10) (_a (_m (-24) _v12) (_a (_m (-12) _v13) (_a (_m 12 _v15) (_a (_m (-11) _v17) (_a (_m (-20) _v19) (_a (_m 9 _v20) (_m (-9) _v21)))))))))))) (_n (-24117248)))
private def row120:Formula:=(_le (_a (_m (-390) _v1) (_a (_m (-390) _v2) (_a (_m (-4) _v11) (_a (_m (-192) _v12) (_a (_m (-189) _v13) (_a (_m 189 _v15) (_a (_m 384 _v16) (_a (_m (-187) _v17) (_a (_m (-9) _v19) (_m 381 _v21)))))))))) (_n (-198180864)))
private def row121:Formula:=(_le (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 768 _v3) (_a (_m 64 _v4) (_a (_m (-64) _v10) (_a (_m (-152) _v12) (_a (_m (-132) _v13) (_a (_m 132 _v15) (_a (_m 84 _v16) (_a (_m (-11) _v17) (_a (_m (-80) _v19) (_a (_m 2 _v20) (_m (-60) _v21))))))))))))) (_n (-163577856)))
private def row122:Formula:=(_le (_a (_m (-40036) _v1) (_a (_m (-42292) _v2) (_a (_m 39992 _v3) (_a (_m (-6566) _v12) (_a (_m (-6896) _v16) (_a (_m (-11697) _v17) (_a (_m (-19964) _v19) (_a (_m 9800 _v20) (_m (-6370) _v21))))))))) (_n (-10487857152)))
private def row123:Formula:=(_le (_a (_m (-1) _v13) (_a (_m 2 _v15) (_a (_m 2 _v16) (_a (_m (-2) _v18) (_a _v19 (_m (-1) _v20)))))) (_n 0))
private def row124:Formula:=(_le (_a (_m (-53) _v1) (_a (_m (-53) _v2) (_a (_m 96 _v3) (_a (_m (-26) _v12) (_a (_m (-26) _v13) (_a (_m 26 _v15) (_a (_m 51 _v16) (_a (_m (-24) _v17) (_a (_m (-2) _v19) (_m 46 _v21)))))))))) (_n (-27262976)))
private def row125:Formula:=(_le (_a (_m (-600) _v1) (_a (_m (-600) _v2) (_a (_m 750 _v3) (_a (_m 14 _v11) (_a (_m (-160) _v12) (_a (_m (-26) _v16) (_a (_m (-130) _v17) (_a (_m (-246) _v19) (_a (_m 167 _v20) (_m (-153) _v21)))))))))) (_n (-175112192)))
private def row126:Formula:=(_le (_a (_m (-32) _v1) (_a (_m (-32) _v2) (_a (_m (-10) _v12) (_a (_m (-10) _v13) (_a (_m 10 _v15) (_a (_m 20 _v16) (_a (_m (-3) _v17) (_a (_m (-2) _v19) (_m 4 _v21))))))))) (_n (-10485760)))
private def row127:Formula:=(_le (_a (_m (-164) _v1) (_a (_m (-84) _v2) (_a (_m 76 _v3) (_a (_m (-24) _v12) (_a (_m (-16) _v16) (_a (_m (-31) _v17) (_a (_m (-16) _v19) (_a (_m 10 _v20) (_m 36 _v21))))))))) (_n (-20971520)))
private def row128:Formula:=(_le (_a (_m (-3936) _v1) (_a (_m (-2016) _v2) (_a (_m 1824 _v3) (_a (_m (-576) _v12) (_a (_m (-384) _v16) (_a (_m 453 _v17) (_a (_m (-384) _v19) (_a (_m 126 _v20) (_m (-1416) _v21))))))))) (_n (-463470592)))
private def row129:Formula:=(_le (_a (_m (-2048) _v1) (_a (_m (-984) _v2) (_a (_m 1368 _v3) (_a (_m (-404) _v12) (_a (_m (-368) _v13) (_a (_m 368 _v15) (_a (_m 484 _v16) (_a (_m (-253) _v17) (_a (_m (-122) _v20) (_m 628 _v21)))))))))) (_n (-385875968)))
private def row130:Formula:=(_le (_a (_m (-284) _v1) (_a (_m (-284) _v2) (_a (_m 512 _v3) (_a (_m (-88) _v12) (_a (_m (-90) _v13) (_a (_m 90 _v15) (_a (_m 128 _v16) (_a (_m (-41) _v17) (_a (_m (-18) _v19) (_a (_m (-6) _v20) (_m 70 _v21))))))))))) (_n (-94371840)))
private def row131:Formula:=(_le (_a (_m (-1648) _v1) (_a (_m (-1648) _v2) (_a (_m 2048 _v3) (_a (_m (-240) _v12) (_a (_m (-180) _v13) (_a (_m 180 _v15) (_a (_m (-225) _v17) (_a (_m (-764) _v19) (_a (_m 230 _v20) (_m (-544) _v21)))))))))) (_n (-440401920)))
private def row132:Formula:=(_le (_a (_m (-626) _v1) (_a (_m (-626) _v2) (_a (_m 1024 _v3) (_a (_m (-168) _v12) (_a (_m (-199) _v13) (_a (_m 199 _v15) (_a (_m 336 _v16) (_a (_m (-122) _v17) (_a (_m (-91) _v19) (_a (_m (-2) _v20) (_m 155 _v21))))))))))) (_n (-208666624)))
private def row133:Formula:=(_le (_a (_m (-384) _v1) (_a (_m (-484) _v2) (_a (_m 384 _v3) (_a (_m (-68) _v12) (_a (_m (-212) _v13) (_a (_m 212 _v15) (_a (_m 380 _v16) (_a (_m 85 _v17) (_a (_m 60 _v19) (_a (_m (-263) _v20) (_m 153 _v21))))))))))) (_n (-94371840)))
private def row134:Formula:=(_le (_a (_m (-382) _v1) (_a (_m (-372) _v2) (_a (_m 342 _v3) (_a (_m (-2) _v6) (_a (_m (-56) _v12) (_a (_m 104 _v13) (_a (_m (-104) _v15) (_a (_m (-270) _v16) (_a (_m (-203) _v17) (_a (_m (-280) _v19) (_a (_m 131 _v20) (_a (_m (-5) _v21) (_m (-2) _v22))))))))))))) (_n (-91226112)))
private def row135:Formula:=(_le (_a (_m (-20288) _v1) (_a (_m (-20288) _v2) (_a (_m 32768 _v3) (_a (_m (-4480) _v12) (_a (_m (-5056) _v13) (_a (_m 5056 _v15) (_a (_m 6592 _v16) (_a (_m (-3187) _v17) (_a (_m (-6272) _v19) (_a (_m 1082 _v20) (_m (-980) _v21))))))))))) (_n (-6543114240)))
private def row136:Formula:=(_le (_a (_m (-768) _v1) (_a (_m (-1152) _v2) (_a (_m 240 _v3) (_a (_m 120 _v4) (_a (_m (-24) _v5) (_a (_m (-120) _v10) (_a (_m (-96) _v12) (_a (_m 264 _v13) (_a (_m (-264) _v15) (_a (_m (-576) _v16) (_a (_m (-445) _v17) (_a (_m (-452) _v19) (_a (_m 382 _v20) (_m 56 _v21)))))))))))))) (_n (-125829120)))
private def row137:Formula:=(_le (_a (_m (-4096) _v1) (_a (_m (-2860) _v2) (_a (_m 4096 _v3) (_a (_m (-576) _v12) (_a (_m 1380 _v13) (_a (_m (-1380) _v15) (_a (_m (-2944) _v16) (_a (_m (-2495) _v17) (_a (_m (-2316) _v19) (_a (_m 2042 _v20) (_m 632 _v21))))))))))) (_n (-700448768)))
private def row138:Formula:=(_le (_a (_m (-12) _v1) (_a (_m (-19) _v2) (_a (_m 16 _v3) (_a (_m 2 _v11) (_a (_m (-3) _v12) (_a (_m 4 _v13) (_a (_m (-4) _v15) (_a (_m (-10) _v16) (_a (_m (-10) _v17) (_a (_m (-13) _v19) (_a (_m 8 _v20) (_m (-1) _v21)))))))))))) (_n (-4194304)))
private def row139:Formula:=(_le (_a (_m (-16) _v17) (_a (_m (-1) _v20) (_m 33 _v21))) (_n (-1045616)))
private def row140:Formula:=(_le (_a (_m (-1540) _v1) (_a (_m (-956) _v2) (_a (_m 900 _v3) (_a (_m 4 _v4) (_a (_m (-8) _v6) (_a (_m (-4) _v10) (_a (_m (-307) _v12) (_a (_m (-286) _v16) (_a (_m 339 _v17) (_a (_m (-156) _v19) (_a (_m 173 _v20) (_m (-1007) _v21)))))))))))) (_n (-212860928)))
private def pay_NewTail711_3:Formula:=(_le (_a (_m 100000000 _v0) (_a (_m 239264474 _v1) (_a (_m 119617315 _v2) (_a (_m (-109502119) _v3) (_a (_m (-7578458) _v4) (_m 3349991 _v5)))))) (_n 29445201807896))
private def row142:Formula:=(_le (_a (_m (-448) _v1) (_a (_m (-448) _v2) (_a (_m 240 _v3) (_a (_m 96 _v4) (_a (_m 256 _v5) (_a (_m (-80) _v6) (_a (_m (-96) _v10) (_a (_m (-88) _v12) (_a (_m (-32) _v13) (_a (_m 32 _v15) (_a (_m (-9) _v17) (_a (_m (-16) _v19) (_a (_m 18 _v20) (_m (-16) _v21)))))))))))))) (_n (-71303168)))
private def row143:Formula:=(_le (_a (_m (-16) _v1) (_a (_m (-12) _v2) (_a (_m 12 _v3) (_a _v4 (_a (_m (-1) _v5) (_a (_m (-3) _v6) (_a (_m (-1) _v10) (_a (_m (-4) _v12) (_a (_m 6 _v13) (_a (_m (-6) _v15) (_a (_m (-16) _v16) (_a (_m (-2) _v17) (_a (_m (-6) _v19) (_a (_m 8 _v20) (_m (-10) _v21))))))))))))))) (_n (-2097152)))
private def row144:Formula:=(_le (_a (_m (-384) _v1) (_a (_m (-198) _v2) (_a (_m 198 _v3) (_a (_m (-4) _v5) (_a (_m (-30) _v6) (_a (_m (-66) _v12) (_a (_m 146 _v13) (_a (_m (-146) _v15) (_a (_m (-358) _v16) (_a (_m (-19) _v17) (_a (_m (-194) _v19) (_a (_m 185 _v20) (_m (-341) _v21))))))))))))) (_n (-47185920)))
private def pay_newsharp_1d6dfb8eb9:Formula:=(_al (_lt (_m (-2976) _v6) (_n (-98736636))) (_al (_lt (_a (_m (-2636) _v1) (_a (_m (-2636) _v2) (_a (_m 390 _v3) (_a (_m (-2958) _v4) (_a (_m (-2636) _v5) (_m 2976 _v6)))))) (_n (-1135715606))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-2636) _v1) (_a (_m (-2636) _v2) (_a (_m 390 _v3) (_a (_m (-2957) _v4) (_a (_m (-2636) _v5) (_m 2976 _v6))))))) (_n (-1135715607))) (_le (_a (_m 100000000 _v0) (_a (_m 230403515 _v1) (_a (_m 115190488 _v2) (_a (_m (-106470820) _v3) (_a (_m (-8433171) _v4) (_a (_m 264 _v5) (_m 17065240 _v6))))))) (_n 29191277029203)))))
private def row146:Formula:=(_le (_a (_m (-1) _v15) (_a _v17 (_m 2 _v18))) (_n 0))
private def row147:Formula:=(_al (_bo (_le (_a _v10 (_a _v11 (_a (_m (-3) _v17) (_a (_m (-4) _v18) (_m 2 _v20))))) (_n 0)) (_bo (_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a (_m 3 _v17) (_a (_m 4 _v18) (_m (-2) _v20))))) (_n 0)) (_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a (_m 2 _v17) (_a (_m 2 _v19) (_m (-2) _v20))))) (_n 0)))) (_al (_bo (_le (_a _v10 (_a _v11 (_a (_m (-2) _v17) (_a (_m (-2) _v19) (_m 2 _v20))))) (_n 0)) (_bo (_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a (_m 2 _v17) (_a (_m 2 _v19) (_m (-2) _v20))))) (_n 0)) (_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a (_m 3 _v17) (_a (_m 4 _v18) (_m (-2) _v20))))) (_n 0)))) (_bo (_le (_a _v17 (_a (_m 4 _v18) (_m (-2) _v19))) (_n 0)) (_bo (_le (_a (_m (-1) _v17) (_a (_m (-4) _v18) (_m 2 _v19))) (_n 0)) (_le (_a _v10 (_a _v11 (_a (_m (-3) _v17) (_a (_m (-4) _v18) (_m 2 _v20))))) (_n 0))))))
private def row148:Formula:=(_al (_bo (_le (_a (_m (-13632) _v1) (_a (_m (-9744) _v2) (_a (_m 9552 _v3) (_a (_m 80 _v4) (_a (_m (-80) _v10) (_a (_m (-2296) _v12) (_a (_m (-2288) _v16) (_a (_m (-4105) _v17) (_a (_m (-3472) _v19) (_a (_m 1526 _v20) (_m 3212 _v21))))))))))) (_n (-2608857088))) (_bo (_le (_a (_m (-81792) _v1) (_a (_m (-58464) _v2) (_a (_m 57312 _v3) (_a (_m 480 _v4) (_a (_m (-480) _v10) (_a (_m (-13776) _v12) (_a (_m (-13728) _v16) (_a (_m (-8313) _v17) (_a (_m (-20832) _v19) (_a (_m 8120 _v20) (_m (-12326) _v21))))))))))) (_n (-15109980160))) (_le (_a (_m (-32000288) _v1) (_a (_m (-24300544) _v2) (_a (_m 22764576 _v3) (_a (_m (-5469824) _v12) (_a (_m (-5436192) _v16) (_a (_m (-3242767) _v17) (_a (_m (-8255232) _v19) (_a (_m 4662674 _v20) (_a (_m (-6432372) _v21) (_m (-6528160) _v23)))))))))) (_n (-6210438823936))))) (_le (_a (_m (-320288) _v1) (_a (_m (-247200) _v2) (_a (_m 231712 _v3) (_a (_m (-44704) _v12) (_a (_m (-73088) _v16) (_a (_m (-169431) _v17) (_a (_m (-105696) _v19) (_a (_m 39346 _v20) (_m 193820 _v21))))))))) (_n (-65531805696))))
private def row149:Formula:=(_le (_a (_m (-33) _v17) (_a (_m (-4) _v20) (_a (_m 70 _v21) (_m 96 _v23)))) (_n 2097152))
private def row150:Formula:=(_le (_a (_m (-1) _v17) (_a (_m 2 _v21) _v23)) (_n 0))
private def row151:Formula:=(_al (_le (_a _v17 (_m (-2) _v20)) (_n 1728)) (_al (_le (_a (_m (-2) _v17) (_a (_m 4 _v21) (_m 5 _v23))) (_n 71546)) (_al (_le (_a _v17 (_m (-2) _v21)) (_n 28672)) (_le (_a (_m (-1) _v17) (_m 2 _v21)) (_n (-38464))))))
private def row152:Formula:=(_le (_a (_m (-39536) _v1) (_a (_m (-30384) _v2) (_a (_m 28464 _v3) (_a (_m (-6500) _v12) (_a (_m (-7000) _v16) (_a (_m 12125 _v17) (_a (_m (-11000) _v19) (_a (_m 5750 _v20) (_a (_m (-41000) _v21) (_m (-28464) _v23)))))))))) (_n (-7864320000)))
private def row153:Formula:=(_le (_a (_m (-3264) _v1) (_a (_m (-3264) _v2) (_a (_m 8192 _v3) (_a (_m 800 _v4) (_a (_m 3264 _v5) (_a (_m (-800) _v10) (_a (_m (-928) _v12) (_a (_m (-704) _v13) (_a (_m 704 _v15) (_a (_m (-103) _v17) (_a (_m 64 _v19) (_a (_m (-238) _v20) (_a (_m 508 _v21) (_m (-5696) _v23)))))))))))))) (_n (-771751936)))
private def row154:Formula:=(_le (_a (_m (-2464) _v1) (_a (_m (-2464) _v2) (_a (_m 8192 _v3) (_a (_m (-800) _v12) (_a (_m (-896) _v13) (_a (_m 896 _v15) (_a (_m 928 _v16) (_a (_m (-309) _v17) (_a (_m (-368) _v19) (_a (_m (-234) _v20) (_a (_m 468 _v21) (_a (_m (-336) _v22) (_m (-5504) _v23))))))))))))) (_n (-939524096)))
private def row155:Formula:=(_le (_a (_m (-192) _v1) (_a (_m (-76) _v2) (_a (_m 160 _v3) (_a (_m 55 _v4) (_a (_m 48 _v5) (_a (_m (-32) _v6) (_a (_m (-55) _v10) (_a (_m (-36) _v12) (_a (_m 60 _v13) (_a (_m (-60) _v15) (_a (_m (-164) _v16) (_a (_m 39 _v17) (_a (_m (-104) _v19) (_a (_m 86 _v20) (_a (_m (-268) _v21) (_a (_m (-32) _v22) (_m (-192) _v23))))))))))))))))) (_n (-37748736)))
private def row156:Formula:=(_le (_a (_m (-958084) _v1) (_a (_m (-574850) _v2) (_a (_m 514970 _v3) (_a (_m 29940 _v4) (_a (_m (-59880) _v6) (_a (_m (-29940) _v10) (_a (_m (-143713) _v12) (_a (_m (-77845) _v13) (_a (_m 77845 _v15) (_a (_m 404191 _v17) (_a (_m (-149701) _v19) (_a (_m 41916 _v20) (_a (_m (-1000000) _v21) (_a (_m (-59880) _v22) (_m (-574851) _v23))))))))))))))) (_n (-169530621952)))
private def row157:Formula:=(_le (_a (_m (-192) _v1) (_a (_m (-112) _v2) (_a (_m 164 _v3) (_a (_m 5 _v4) (_a (_m (-5) _v10) (_a (_m (-34) _v12) (_a (_m (-116) _v13) (_a (_m 116 _v15) (_a (_m 192 _v16) (_a (_m (-54) _v17) (_a (_m 60 _v19) (_a (_m (-85) _v20) (_a (_m 253 _v21) (_a (_m (-28) _v22) (_m 70 _v23))))))))))))))) (_n (-40894464)))
private def pay_newsharp_6d7d2435cf:Formula:=(_al (_lt (_a (_m (-1422) _v6) (_m (-428) _v9)) (_n (-54408076))) (_al (_lt (_a (_m (-1304) _v1) (_a (_m (-1304) _v2) (_a (_m 38 _v3) (_a (_m (-1524) _v4) (_a (_m (-1304) _v5) (_a (_m 1422 _v6) (_m 428 _v9))))))) (_n (-560972607))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1304) _v1) (_a (_m (-1304) _v2) (_a (_m 38 _v3) (_a (_m (-1523) _v4) (_a (_m (-1304) _v5) (_a (_m 1422 _v6) (_m 428 _v9)))))))) (_n (-560972608))) (_le (_a (_m 100000000 _v0) (_a (_m 229815608 _v1) (_a (_m 114884279 _v2) (_a (_m (-108009268) _v3) (_a (_m (-8979431) _v4) (_a (_m 69 _v5) (_a (_m 15708907 _v6) (_m 15957697 _v9)))))))) (_n 28952946157504)))))
private def sm0_0NativeRows:=(_B 8 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row2) (_L row3))) (_B 6 (_B 5 (_L row4) (_L row5)) (_B 7 (_L row6) (_L row7)))) (_B 12 (_B 10 (_B 9 (_L row8) (_L row9)) (_B 11 (_L row10) (_L row11))) (_B 14 (_B 13 (_L row12) (_L row13)) (_B 15 (_L row14) (_L row15)))))
def sm0_0Native (x:Point):Prop:=present (ctx x) sm0_0NativeRows
private def sm0_0UnpaidRows:=(_L pay_CrossEven73)
def sm0_0Unpaid (x:Point):Prop:=present (ctx x) sm0_0UnpaidRows
private def sm0_0Proof:UProof:=(_V 17 0x59f74039060f37c0278163c2246cc8f338068e67b4f2b047163409161bc3c058c09c4f3e9f0b81a2da49a9442c058a2c2ef683cab01a24be7ee423bc806889d31f23b49501a1c87d521be202068699e8bd12c3d01a1428d936e03e80684719d5552e4a01a0decda8c216844682349ef25aabd31a06c8dd3300aa0c680)
theorem sm0_0 (x:Point) (native:sm0_0Native x) (unpaid:sm0_0Unpaid x):False:=
 _go 71 (ctx x) (_B 16 sm0_0NativeRows sm0_0UnpaidRows) sm0_0Proof 17 ⟨native,unpaid⟩ (by decide +kernel)
private def sm0_1NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row17) (_L row3))) (_B 5 (_B 4 (_L row18) (_L row7)) (_B 6 (_L row19) (_L row8)))) (_B 11 (_B 9 (_B 8 (_L row9) (_L row20)) (_B 10 (_L row21) (_L row22))) (_B 13 (_B 12 (_L row23) (_L row13)) (_B 14 (_L row24) (_L row15)))))
def sm0_1Native (x:Point):Prop:=present (ctx x) sm0_1NativeRows
private def sm0_1UnpaidRows:=(_L pay_CrossEF71_1)
def sm0_1Unpaid (x:Point):Prop:=present (ctx x) sm0_1UnpaidRows
private def sm0_1Proof:UProof:=(_V 16 0x6ebb00e3ca47420747058e0e1568e2d9aa1a347dc8c37c4058cf62d9720fc162c181762638058a0e1568e2d9aa1a24ff939cd3005880296cd88a0b41a1c2a0ce7a88034686015b5ffe1d8a1a1470ab4716cd506842e380414f3160cc170f618c70c68205e3d56af8391a05009df56dc120680)
theorem sm0_1 (x:Point) (native:sm0_1Native x) (unpaid:sm0_1Unpaid x):False:=
 _go 69 (ctx x) (_B 15 sm0_1NativeRows sm0_1UnpaidRows) sm0_1Proof 16 ⟨native,unpaid⟩ (by decide +kernel)
private def sm1_0NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row2))) (_B 5 (_B 4 (_L row17) (_L row4)) (_B 6 (_L row5) (_L row6)))) (_B 10 (_B 8 (_L row7) (_B 9 (_L row8) (_L row9))) (_B 12 (_B 11 (_L row10) (_L row11)) (_B 13 (_L row12) (_L row26)))))
def sm1_0Native (x:Point):Prop:=present (ctx x) sm1_0NativeRows
private def sm1_0UnpaidRows:=(_B 15 (_L pay_P6Cross74x2) (_L pay_41))
def sm1_0Unpaid (x:Point):Prop:=present (ctx x) sm1_0UnpaidRows
private def sm1_0Proof:UProof:=(_V 16 0x4b50bd67123f6509250048e8caec2ffeb701a34645f5cd7feb51478c0f8ccc5e5c8ac01e2c7d7554b64c7a4078a284cba86a4c6c01e24e0f21a7689c9c078801d49dd695a88b00221ca9fdd64a91d200786d9b32d290f96801e15f5d552d931e900784016150880634a7b0220d2bd78d0fc06d04782349ae8a9692c661e041aad94cc3bf24d4c880)
theorem sm1_0 (x:Point) (native:sm1_0Native x) (unpaid:sm1_0Unpaid x):False:=
 _go 80 (ctx x) (_B 14 sm1_0NativeRows sm1_0UnpaidRows) sm1_0Proof 16 ⟨native,unpaid⟩ (by decide +kernel)
private def sm1_1NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row17) (_L row3))) (_B 5 (_B 4 (_L row4) (_L row6)) (_B 6 (_L row18) (_L row7)))) (_B 10 (_B 8 (_L row19) (_B 9 (_L row10) (_L row21))) (_B 12 (_B 11 (_L row12) (_L row13)) (_B 13 (_L row24) (_L row26)))))
def sm1_1Native (x:Point):Prop:=present (ctx x) sm1_1NativeRows
private def sm1_1UnpaidRows:=(_B 15 (_L pay_CrossEighth64_1) (_B 16 (_L pay_MuTail72_1) (_L pay_clip_uAQF_0_1)))
def sm1_1Unpaid (x:Point):Prop:=present (ctx x) sm1_1UnpaidRows
private def sm1_1Proof:UProof:=(_V 17 0x9c236d676680c0790489c3bfdbb833c1e3c11346413c1036078e4992271f7dd256cfa3263493e87ea74f9ede86c508a8c22f6ef268f3f2dad18262c1b38dbb5019299f8cf70a8a24fa1fa9d3e7b7a1b1422a24200f3e61b90cfdd44224a880e1d262c0a9504a7637e2a1e284af05c67a5abaf9b30a86389d781b3bd2dccdc86f2a1404992271f7dd256cfa30a84200f3e61b90cfdd442242a0ce275e06cef4b733721bca82b8d244f31c8712152bb42a04099f1be23ed69ac51d0210b80)
theorem sm1_1 (x:Point) (native:sm1_1Native x) (unpaid:sm1_1Unpaid x):False:=
 _go 103 (ctx x) (_B 14 sm1_1NativeRows sm1_1UnpaidRows) sm1_1Proof 17 ⟨native,unpaid⟩ (by decide +kernel)
private def sp_0NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 5 (_B 4 (_L row4) (_L row5)) (_B 6 (_L row7) (_L row19)))) (_B 11 (_B 9 (_B 8 (_L row8) (_L row9)) (_B 10 (_L row20) (_L row10))) (_B 13 (_B 12 (_L row11) (_L row12)) (_B 14 (_L row13) (_L row32)))))
def sp_0Native (x:Point):Prop:=present (ctx x) sp_0NativeRows
private def sp_0UnpaidRows:=(_L pay_MuTail72_1)
def sp_0Unpaid (x:Point):Prop:=present (ctx x) sp_0UnpaidRows
private def sp_0Proof:UProof:=(_V 16 0x21e00a3e6b7c976048e10f68730123481ad8038c026b7c9760162c088af386ac58a383e5e9412242a3ee97b505880571d85498161c2d77d1912058632f6b7549816148783411d00584088af386ac160c4868854e945821dbe31a4d01607b105ff6220580)
theorem sp_0 (x:Point) (native:sp_0Native x) (unpaid:sp_0Unpaid x):False:=
 _go 62 (ctx x) (_B 15 sp_0NativeRows sp_0UnpaidRows) sp_0Proof 16 ⟨native,unpaid⟩ (by decide +kernel)
private def sp_1NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 5 (_B 4 (_L row3) (_L row18)) (_B 6 (_L row7) (_L row19)))) (_B 11 (_B 9 (_B 8 (_L row8) (_L row9)) (_B 10 (_L row20) (_L row21))) (_B 13 (_B 12 (_L row12) (_L row13)) (_B 14 (_L row24) (_L row32)))))
def sp_1Native (x:Point):Prop:=present (ctx x) sp_1NativeRows
private def sp_1UnpaidRows:=(_L pay_MuTail72_1)
def sp_1Unpaid (x:Point):Prop:=present (ctx x) sp_1UnpaidRows
private def sp_1Proof:UProof:=(_V 16 0x87800a3c09adf25d8058e29da44628216350f68730048c81ad800e2ca769118a0858ae0f97a501224a8fba5ed40588028ebd635d161d257aa74b3058653b488c5041614e6a7af342458439a9ebcd09160cf6eb5398f458276f8c6934016040ec417fd8880680)
theorem sp_1 (x:Point) (native:sp_1Native x) (unpaid:sp_1Unpaid x):False:=
 _go 64 (ctx x) (_B 15 sp_1NativeRows sp_1UnpaidRows) sp_1Proof 16 ⟨native,unpaid⟩ (by decide +kernel)
private def uAE6_0NativeRows:=(_B 8 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row17) (_L row3))) (_B 6 (_B 5 (_L row4) (_L row6)) (_B 7 (_L row18) (_L row7)))) (_B 12 (_B 10 (_B 9 (_L row19) (_L row33)) (_B 11 (_L row20) (_L row10))) (_B 14 (_B 13 (_L row12) (_L row13)) (_B 15 (_L row34) (_B 16 (_L row35) (_L row36))))))
def uAE6_0Native (x:Point):Prop:=present (ctx x) uAE6_0NativeRows
private def uAE6_0UnpaidRows:=(_B 19 (_B 18 (_L pay_CrossPlus73) (_L pay_EvenPayer47)) (_B 20 (_L pay_EvenPayer61) (_L pay_63)))
def uAE6_0Unpaid (x:Point):Prop:=present (ctx x) uAE6_0UnpaidRows
private def uAE6_0Proof:UProof:=(_J 9 (_J 14 (_V 16 0x18b029488164c10cffe612059201654950f134e7972242b9c62458a878b878f5738c48b150f171e380470de610c258078d010a50f50303a81e30091b55a617671478b1b5200f246353c1e280af94f3caed0b1088881236ab4c2ece281e1c1b41bd6b7694b730886091b55a61767141e101b41bd6b7694b73088306dbd185ed426ea5220857eb71b442a33e00880) (_J 14 (_V 15 0x16c7d3c0494180f85b0124461e70b3548cd78790067477f24060081e381099be1c354068c0259a57b0764a91e2c098787ed5cdf3078a07ed86ef2ef9561e204b34af60ec9520787067477f24060081e18259a57b0764a90784135d67d6c120181e0c6f8d9d13179d8478205c02eed2a1b301e06250dad95a855c0780) (_V 16 0xa7d42e9a89c0d1e588a6c7b184944e32727c1244818596ee484c3c79014fa85d351381a1e3836cb75ce3aa068c058fedae4aa41a2d0afc90adfec068a3efab155503d961e20b1fdb5c9548068734724e904b0c411e1858fedae4aa406843eef9179f3a84e1e0ca8436d2c2795a07822c3dd8288ba5401e04089cdb0bfc0dafa8880))) (_J 9 (_J 14 (_V 16 0x18b029488164c10cffe612059201654950f134e7972242b9c62458a878b878f5738c48b150f171e380470de610c258078d010a50f50303a81e30091b55a617671478b1b5200f246353c1e280af94f3caed0b1088881236ab4c2ece281e1c1b41bd6b7694b730886091b55a61767141e101b41bd6b7694b73088306dbd185ed426ea5220857eb71b442a33e00880) (_J 14 (_V 15 0x16c7d3c0494180f85b0124461e70b3548cd78790067477f24060081e381099be1c354068c0259a57b0764a91e2c098787ed5cdf3078a07ed86ef2ef9561e204b34af60ec9520787067477f24060081e18259a57b0764a90784135d67d6c120181e0c6f8d9d13179d8478205c02eed2a1b301e06250dad95a855c0780) (_V 16 0x114d8f6312509c64e4f84910af21168f4bb811e4029f50ba6a2703478e06d96eb9c7541a300b1fdb5c954868b215f9215bfd81a287df562aaa07b2c788163fb6b92a901a1c7ddf22f3e7509c7860a7d42e9a89c0d1e142c7f6d7255206841f77c8bcf9d4271e0c5421b69613cad0782161eec1445d2a01e04044e6d85fe06d7d4880))) (_J 14 (_V 16 0x18b029488164c10cffe612059201654950f134e7972242b9c62458a878b878f5738c48b150f171e380470de610c258078d010a50f50303a81e30091b55a617671478b1b5200f246353c1e280af94f3caed0b1088881236ab4c2ece281e1c1b41bd6b7694b730886091b55a61767141e101b41bd6b7694b73088306dbd185ed426ea5220857eb71b442a33e00880) (_J 14 (_V 15 0x16c7d3c0494180f85b0124461e70b3548cd78790067477f24060081e381099be1c354068c0259a57b0764a91e2c098787ed5cdf3078a07ed86ef2ef9561e204b34af60ec9520787067477f24060081e18259a57b0764a90784135d67d6c120181e0c6f8d9d13179d8478205c02eed2a1b301e06250dad95a855c0780) (_V 16 0xa7d42e9a89c0d1e548a6c7b184944e32727c1244818596ee484c3c79014fa85d351381a1e3836cb75ce3aa068c058fedae4aa41a2d0afc90adfec068a3efab155503d961e20b1fdb5c9548068734724e904b0c411e1858fedae4aa406843eef9179f3a84e1e0ca8436d2c2795a07822c3dd8288ba5401e04089cdb0bfc0dafa8880)))))
theorem uAE6_0 (x:Point) (native:uAE6_0Native x) (unpaid:uAE6_0Unpaid x):False:=
 _go 83 (ctx x) (_B 17 uAE6_0NativeRows (_B 21 uAE6_0UnpaidRows (_B 22 (_L _0) (_L _0)))) uAE6_0Proof 21 ⟨native,unpaid,⟨_r0,_r0⟩⟩ (by decide +kernel)
private def uAE6_1NativeRows:=(_B 10 (_B 5 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row17) (_B 4 (_L row3) (_L row4)))) (_B 7 (_B 6 (_L row5) (_L row18)) (_B 8 (_L row7) (_B 9 (_L row19) (_L row20))))) (_B 15 (_B 12 (_B 11 (_L row10) (_L row21)) (_B 13 (_L row12) (_B 14 (_L row13) (_L row41)))) (_B 17 (_B 16 (_L row42) (_L row24)) (_B 18 (_L row34) (_B 19 (_L row35) (_L row36))))))
def uAE6_1Native (x:Point):Prop:=present (ctx x) uAE6_1NativeRows
private def uAE6_1UnpaidRows:=(_B 22 (_B 21 (_L pay_CrossPlus73) (_L pay_EvenPayer47)) (_B 23 (_L pay_EvenPayer61) (_L pay_63)))
def uAE6_1Unpaid (x:Point):Prop:=present (ctx x) uAE6_1UnpaidRows
private def uAE6_1Proof:UProof:=(_J 17 (_V 16 0x20eae1b601658166aa8818059501dc61c1419bdf74224f870b84d9451664792744bb0b97169741e441236ab4c2ece28790017af4cb040c801e34058c5a7010138078c048daad30bb38a1e2c91b55a6176714078903ab78db71a2b2b42220246d56985d9c50787092a674f3290e4fd221824a99d3cca4393f488309214bf98c797de922087539ecf058d9a800880) (_J 17 (_V 15 0x16c7d3c0497180f85b0125061e70b3548cd78793067477f24060081e441099be1c354068c0259a57b0764a91e28098787ed5cdf3078907ed86ef2ef9561e204b34af60ec9520787067477f24060081e18259a57b0764a90784135d67d6c120181e0c6f8d9d13179d8478205c02eed2a1b301e06250dad95a855c0780) (_V 18 0x45363d8c125e719393e049440c2cb7724261e1e4ca7d42e9a89c0d079114fa85d351381a1e3c53ea174d44e06878e1b65bae71d501a300e28d8a4fdcfdc78a857e4856ff601a25bfe425cc5401c07884646bcf09e0fec1e1cfbbe45e7cea13878629f50ba6a270341e14e077912e8100407843eef9179f3a84e1e0d9674986e0890ec782587bb051174a801e041139b617f81b5f50880)))
theorem uAE6_1 (x:Point) (native:uAE6_1Native x) (unpaid:uAE6_1Unpaid x):False:=
 _go 83 (ctx x) (_B 20 uAE6_1NativeRows uAE6_1UnpaidRows) uAE6_1Proof 24 ⟨native,unpaid⟩ (by decide +kernel)
private def uAE5_0NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 5 (_B 4 (_L row3) (_L row4)) (_B 6 (_L row18) (_L row7)))) (_B 11 (_B 9 (_B 8 (_L row19) (_L row20)) (_B 10 (_L row10) (_L row12))) (_B 13 (_B 12 (_L row34) (_L row35)) (_B 14 (_L row43) (_L row44)))))
def uAE5_0Native (x:Point):Prop:=present (ctx x) uAE5_0NativeRows
private def uAE5_0UnpaidRows:=(_B 17 (_B 16 (_L pay_CrossMu63) (_L pay_CrossPlus73)) (_B 18 (_L pay_41) (_L pay_63)))
def uAE5_0Unpaid (x:Point):Prop:=present (ctx x) uAE5_0UnpaidRows
private def uAE5_0Proof:UProof:=(_J 11 (_V 16 0x38ca5492ecc681e442509a82efbe2e07900a24628afbe8fc1e3da7c7d6360088ddd48898e028ab0362e3de5713d962a3004417c81417b867390e8a8b0369e7d8c045f4fabc2628a45703759c0dbfa5f4989453d342ad3a0611d54262026a421bd631560d77c38a870148ae06eb381b7f4be82a18586d49c589a792c2fb30a85a45703759c0dbfa5f42610586d49c589a792c2fb30a8317bca320d06d3a4f38812a098de638e8d00341098f20a80) (_J 11 (_V 16 0x5355805412480e18a71dd05903507d0bcdcc4a11e38d41f42f373128478c87f8589bfb470c1e2e67a038f82ab068a43887728ea930d1e24d993c21e7ad7a078801351cbc198c52e2221c08710ee51d5261a0886f207fa15b4d04e1e14043887728ea930d08840201f8ab4dab5e66220c0de6d9d117f08d8c88201b12dec516d8afc220451b76b8bab9f9a30880) (_V 16 0x36b88684124804e32727c059014fa85d351381a1e3a2cc6e5cb5311d078d29f50ba6a270341e2cd6cbb2b20a6068a072cd6e0d44e3b1e2408bfecf2bb2970788b62ddc5c325d461e1ce59adc1a89c760786a7d42e9a89c0d01e1472cd6e0d44e3b0784a7d42e9a89c0d01e0f2ed183fabd1fdc782d3ed1111f692c81e041fae11e7b5e243f0880)))
theorem uAE5_0 (x:Point) (native:uAE5_0Native x) (unpaid:uAE5_0Unpaid x):False:=
 _go 101 (ctx x) (_B 15 uAE5_0NativeRows uAE5_0UnpaidRows) uAE5_0Proof 19 ⟨native,unpaid⟩ (by decide +kernel)
private def uAE5_1NativeRows:=(_B 9 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row17) (_L row3))) (_B 6 (_B 5 (_L row4) (_L row5)) (_B 7 (_L row18) (_B 8 (_L row7) (_L row19))))) (_B 14 (_B 11 (_B 10 (_L row20) (_L row10)) (_B 12 (_L row21) (_B 13 (_L row12) (_L row41)))) (_B 16 (_B 15 (_L row42) (_L row24)) (_B 17 (_L row34) (_B 18 (_L row35) (_L row44))))))
def uAE5_1Native (x:Point):Prop:=present (ctx x) uAE5_1NativeRows
private def uAE5_1UnpaidRows:=(_B 21 (_B 20 (_L pay_CrossMu63) (_L pay_CrossPlus73)) (_B 22 (_L pay_41) (_L pay_63)))
def uAE5_1Unpaid (x:Point):Prop:=present (ctx x) uAE5_1UnpaidRows
private def uAE5_1Proof:UProof:=(_J 16 (_V 16 0xe329524bb31a01e549426a0bbef8b8079428918a2befa3f01e4c069f1f58d80223775220a9208b8fd10f05876d5c0f32a441105f20505ee19ce43a0a90f68285306a149f78ee263c369e7d8c045f4fabc098cf68285306a149f78ee262c0453d342ad3a0611d540a89274878c0d8b16e97222c2a2007b414298350a4fbc770a875cc2951ce384ef909b5f2a19730a54738e13be426d7ca835e251fbeeeb1d80d52932a08063798e3a3400d04263c80b80) (_J 16 (_V 17 0xbb8060bd05961fb778031416500775195a8f0ba6a489204c7bb1d7bd57f6c224004f8bb91b4b26f1888f056928802e600c1e3004f8bb91b4b26f1888b018baced7ccc18f1222807a631d3125194a08890bb221dfd961fc7622203b6714d302e7fc508870e1a1aceaea40fb9221818baced7ccc18f1088417a99109a64f0e91220c78f90c0b16359d588820f3a9d4edcd9e2dc2206df72c7e9089c6bb0880) (_V 18 0x27425d44416581f4d0ae90059440c2cb7724261e1e48065fa4274fc754908908b31b972d4c4741e3a2cc6e5cb5311d078d015b8d3b4fd5281e30b68c577b8d295c78a0a3665b06d5ab41e241465549ad43e6f8888802837c21dcc3dba0221c0e9eae20467df93088601166372e5a988e822140733bf2984dac91088403a7ab88119f7e4c220c145c32bb7b92d9cc88204d94e5f157797982204d4167544117cd3f0880)))
theorem uAE5_1 (x:Point) (native:uAE5_1Native x) (unpaid:uAE5_1Unpaid x):False:=
 _go 103 (ctx x) (_B 19 uAE5_1NativeRows uAE5_1UnpaidRows) uAE5_1Proof 23 ⟨native,unpaid⟩ (by decide +kernel)
private def uAE4_1NativeRows:=(_B 9 (_B 4 (_B 2 (_B 1 (_L row0) (_L row46)) (_B 3 (_L row17) (_L row3))) (_B 6 (_B 5 (_L row4) (_L row5)) (_B 7 (_L row18) (_B 8 (_L row7) (_L row19))))) (_B 13 (_B 11 (_B 10 (_L row12) (_L row41)) (_B 12 (_L row42) (_L row47))) (_B 15 (_B 14 (_L row35) (_L row48)) (_B 16 (_L row49) (_B 17 (_L row50) (_L row51))))))
def uAE4_1Native (x:Point):Prop:=present (ctx x) uAE4_1NativeRows
private def uAE4_1UnpaidRows:=(_B 19 (_L pay_CrossEven73) (_B 20 (_L pay_CrossFour73) (_L pay_MuTail72_1)))
def uAE4_1Unpaid (x:Point):Prop:=present (ctx x) uAE4_1UnpaidRows
private def uAE4_1Proof:UProof:=(_J 15 (_V 19 0x380ee8051394bf955f78a9447bd1a490ea949becaee2a4f17c0f578e2b383b3e8992046642f293bd9d259e302a442c3b238812c125e4a667ca0180d9086ba22a69f2f7aceb93c2991323c0956d8f3d2b57457f864f78ab8d8e04ed11bb986f06aca6c8552eb1362c13b446ee61bc1ab29b2154bac4d8a0aa97d38618e12e5316cbdda322460daee02547b58a3baf3948440d8809da237730de0d594d90aa5d62361d2e52ba5f38af61235dca0a343cd8609da237730de0d594d90aa5d623614dbeb8d04569fe98ddb016612c0d844b94ae97ce2bd848d772828d0f360dc117423f66e50ffd61485d1804d822d20bfc9e4c9ed0a292faf274e360408bdd5ae84c882c7fff7f0ad1680e80) (_V 16 0xb00cf646f371d2431f202a500e14b8771128a20b881880b9309b67fd679865e1417602a48dd1050681b2b029f9400a918ae84545c8a683b29200218a00364233222cbc35515a89d84f765cc8f280365643203d3eaa0aa140cf336342c5d306aa4a7440a567b706d20d8c85efcc27b236158f84255960322404c0b17f52297d9b135b06e41c00e8803f3535ad617bb565c46dab7e4003a180acaa206f4e96f07e2f1eb7cf400e8403f3535ad617bb565c46dab7e4003a0c1511f2ade49de920a0bb4dc40c00e8202b2a881bd3a5bc1f8bc7adf3d003a046dcfa476e9931c97456c34ec5800e80))
theorem uAE4_1 (x:Point) (native:uAE4_1Native x) (unpaid:uAE4_1Unpaid x):False:=
 _go 130 (ctx x) (_B 18 uAE4_1NativeRows uAE4_1UnpaidRows) uAE4_1Proof 21 ⟨native,unpaid⟩ (by decide +kernel)
private def uAE3_0NativeRows:=(_B 8 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row46) (_L row17))) (_B 6 (_B 5 (_L row3) (_L row4)) (_B 7 (_L row6) (_L row18)))) (_B 12 (_B 10 (_B 9 (_L row7) (_L row19)) (_B 11 (_L row20) (_L row10))) (_B 14 (_B 13 (_L row12) (_L row53)) (_B 15 (_L row35) (_L row43)))))
def uAE3_0Native (x:Point):Prop:=present (ctx x) uAE3_0NativeRows
private def uAE3_0UnpaidRows:=(_B 18 (_B 17 (_L pay_CrossEven73) (_L pay_CrossPlus73)) (_B 19 (_L pay_MuTail72_1) (_L pay_63)))
def uAE3_0Unpaid (x:Point):Prop:=present (ctx x) uAE3_0UnpaidRows
private def uAE3_0Proof:UProof:=(_J 13 (_V 16 0xb134ed812486232bab049030240bdaf2db8d1e3cd137ac7188d468d028556e2addc1a3159994339ba7068b040ccbc9ad2f501e2833bc3ef10f869078902b332867374e01e20931b253fd435107870fefbda2a5ec261e180566650ce6e9c078524c6c94ff50d441e10cae42ffa90eaf07833845fa966b69d01e075a81786930b8b0780) (_J 13 (_V 16 0x10162f488164c61bf0f1b005910c65e362e08480d1223e9f50ba6a27034078e0a7d42e9a89c0d1e34109c1488a40e4078c02228bf81cd6243b222c0423eb36db6fd13088a05e8aa64bc04aa7e222444517f039ac4876088809d56ebb0e124c30221c2228bf81cd6243b08850d1c93a412c3104022107fecaf0cbaaebe3c883018865acad9f8d2022060f38696f7dce2260880) (_V 14 0x2300a4c43c4751c48f01fdc8e081163956321838d0754e00e303192d16048a74797ee812240d09dc3000587017091106016140d09dc300058402cdfd8d18160c05c24441805822ed0c1d0120444aa236740580)))
theorem uAE3_0 (x:Point) (native:uAE3_0Native x) (unpaid:uAE3_0Unpaid x):False:=
 _go 85 (ctx x) (_B 16 uAE3_0NativeRows uAE3_0UnpaidRows) uAE3_0Proof 20 ⟨native,unpaid⟩ (by decide +kernel)
private def uAE3_1NativeRows:=(_B 10 (_B 5 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row46) (_B 4 (_L row17) (_L row3)))) (_B 7 (_B 6 (_L row4) (_L row5)) (_B 8 (_L row18) (_B 9 (_L row7) (_L row19))))) (_B 15 (_B 12 (_B 11 (_L row20) (_L row10)) (_B 13 (_L row21) (_B 14 (_L row12) (_L row41)))) (_B 17 (_B 16 (_L row42) (_L row24)) (_B 18 (_L row53) (_B 19 (_L row35) (_L row43))))))
def uAE3_1Native (x:Point):Prop:=present (ctx x) uAE3_1NativeRows
private def uAE3_1UnpaidRows:=(_B 22 (_B 21 (_L pay_CrossEven73) (_L pay_CrossPlus73)) (_B 23 (_L pay_MuTail72_1) (_L pay_63)))
def uAE3_1Unpaid (x:Point):Prop:=present (ctx x) uAE3_1UnpaidRows
private def uAE3_1Proof:UProof:=(_J 17 (_V 18 0x16269db01258c465756049450585a133fcaf41e4da26f58e311a86910fefbda2a5ec261e3c3fbef68a97b09878e050aadc55bb81a340d5306483767a478b081997935a5ea01e283cf92edb0f42107893a8587d5baa7941e2066f966dfe158587871fdf7b454bd84c1e18b4ca06360cffc078519be59b7f856161e11cae782bdf593b4783708bf52cd6d3a01e0406b502f0d2617160880) (_J 17 (_V 17 0x1572e9b60497082541424016541087d9d92b5b566c893037f164de2deaf1e44952e62507a72807900162570b6301301e34952e62507a728078c9d5197a6dda3a91e2d614e679e7a9b1078a021115dca16b4bea222414d48fb97ca95a2088803eef9179f3a84e0221c09d5197a6dda3a908850506b00ff6201b9022102a27e907a5d4355488382cc8ee48a84601e04afbd787a7f44b620880) (_V 14 0x2300a5c43c4751c49301fdc8e08116495632183910754e00e343192d16048a74797ee812240d09dc3000587017091106016140d09dc300058402cdfd8d18160c05c24441805822ed0c1d0120444aa236740580)))
theorem uAE3_1 (x:Point) (native:uAE3_1Native x) (unpaid:uAE3_1Unpaid x):False:=
 _go 83 (ctx x) (_B 20 uAE3_1NativeRows uAE3_1UnpaidRows) uAE3_1Proof 24 ⟨native,unpaid⟩ (by decide +kernel)
private def f3log73_0NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row6)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row7) (_L row19))) (_B 11 (_B 10 (_L row10) (_L row54)) (_B 12 (_L row12) (_L row55)))))
def f3log73_0Native (x:Point):Prop:=present (ctx x) f3log73_0NativeRows
private def f3log73_0UnpaidRows:=(_B 14 (_L pay_CrossPlus73) (_L pay_41))
def f3log73_0Unpaid (x:Point):Prop:=present (ctx x) f3log73_0UnpaidRows
private def f3log73_0Proof:UProof:=(_V 15 0x36ab0b62f058eb8fcc7f0123457e940ff111868c4b0ef6c553a41a2d8d06854b6c6b4078a79439fc7d6743b1e240d729d42447464d888803ca1cfe3eb3a1d8221c51d3940769a11ec08860deace29212dc3a82214079439fc7d6743b088416df0512dbd87870220c51a45c3f00a1705c8820225d380bfe155782205bd280ae4bfb99070880)
theorem f3log73_0 (x:Point) (native:f3log73_0Native x) (unpaid:f3log73_0Unpaid x):False:=
 _go 84 (ctx x) (_B 13 f3log73_0NativeRows f3log73_0UnpaidRows) f3log73_0Proof 15 ⟨native,unpaid⟩ (by decide +kernel)
private def f3log73_1NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row6)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row7) (_L row19))) (_B 11 (_B 10 (_L row10) (_L row54)) (_B 12 (_L row12) (_L row55)))))
def f3log73_1Native (x:Point):Prop:=present (ctx x) f3log73_1NativeRows
private def f3log73_1UnpaidRows:=(_B 14 (_L pay_CrossPlus73) (_L pay_41))
def f3log73_1Unpaid (x:Point):Prop:=present (ctx x) f3log73_1UnpaidRows
private def f3log73_1Proof:UProof:=(_V 15 0x36ab0b62f058eb8fcc7f0123457e940ff111868c4b0ef6c553a41a2d8d06854b6c6b4078a79439fc7d6743b1e240d729d42447464d888803ca1cfe3eb3a1d8221c51d3940769a11ec08860deace29212dc3a82214079439fc7d6743b088416df0512dbd87870220c51a45c3f00a1705c8820225d380bfe155782205bd280ae4bfb99070880)
theorem f3log73_1 (x:Point) (native:f3log73_1Native x) (unpaid:f3log73_1Unpaid x):False:=
 _go 84 (ctx x) (_B 13 f3log73_1NativeRows f3log73_1UnpaidRows) f3log73_1Proof 15 ⟨native,unpaid⟩ (by decide +kernel)
private def f3flat73_0NativeRows:=(_B 8 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row17) (_L row3))) (_B 6 (_B 5 (_L row4) (_L row56)) (_B 7 (_L row6) (_L row18)))) (_B 12 (_B 10 (_B 9 (_L row7) (_L row19)) (_B 11 (_L row8) (_L row10))) (_B 14 (_B 13 (_L row11) (_L row54)) (_B 15 (_L row12) (_L row57)))))
def f3flat73_0Native (x:Point):Prop:=present (ctx x) f3flat73_0NativeRows
private def f3flat73_0UnpaidRows:=(_B 17 (_L pay_CrossPlus73) (_L pay_41))
def f3flat73_0Unpaid (x:Point):Prop:=present (ctx x) f3flat73_0UnpaidRows
private def f3flat73_0Proof:UProof:=(_V 18 0x20bf6c02ff01a446ed0084f005905c4e843f05261a3c2cf64c9baf264078e0edd44eeac7b87402235eaff5c03c9abd878c214ea49e59bc19a6222c04cb7e6609782d9c88a6278fc3bcc245f7a22240444ae8ad36c8a9a9098803105cef409e8cbb13261c071f049b462ec9efd8986035b3ee106a0ecba2216077d4e61813de77888402699cb065ee35c78f260c0e5853cead12a0e4dc9825466fdb0fde8101e04416244b86e12937680980)
theorem f3flat73_0 (x:Point) (native:f3flat73_0Native x) (unpaid:f3flat73_0Unpaid x):False:=
 _go 89 (ctx x) (_B 16 f3flat73_0NativeRows f3flat73_0UnpaidRows) f3flat73_0Proof 18 ⟨native,unpaid⟩ (by decide +kernel)
private def f3flat73_1NativeRows:=(_B 8 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row17) (_L row3))) (_B 6 (_B 5 (_L row4) (_L row56)) (_B 7 (_L row6) (_L row18)))) (_B 12 (_B 10 (_B 9 (_L row7) (_L row19)) (_B 11 (_L row10) (_L row21))) (_B 14 (_B 13 (_L row54) (_L row12)) (_B 15 (_L row24) (_L row57)))))
def f3flat73_1Native (x:Point):Prop:=present (ctx x) f3flat73_1NativeRows
private def f3flat73_1UnpaidRows:=(_B 17 (_L pay_CrossPlus73) (_L pay_41))
def f3flat73_1Unpaid (x:Point):Prop:=present (ctx x) f3flat73_1UnpaidRows
private def f3flat73_1Proof:UProof:=(_V 18 0x1c11ca4bb601a445efb74d6005904f1eba7f28fc1a3fd5feb8079357b078e09a27e215c63a01e3432f6a3324f5e620088c03d5feb8079357b0222c700cc15053fea9ec88a550b5e14f962668c22279f160042dc900ce088802a364c2e6b28f06d0261c061a963bf30388847098602e07f0a05ae81c42215c03305414ffaa7b0884021476d62b3ffb5aa8260c0c49bedc7930a9268498248584729fe34a01e04380b1654f0a2354100980)
theorem f3flat73_1 (x:Point) (native:f3flat73_1Native x) (unpaid:f3flat73_1Unpaid x):False:=
 _go 89 (ctx x) (_B 16 f3flat73_1NativeRows f3flat73_1UnpaidRows) f3flat73_1Proof 18 ⟨native,unpaid⟩ (by decide +kernel)
private def f3zero73_0NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row2))) (_B 4 (_L row46) (_B 5 (_L row17) (_L row3)))) (_B 9 (_B 7 (_L row4) (_B 8 (_L row6) (_L row18))) (_B 10 (_L row19) (_B 11 (_L row13) (_L row58)))))
def f3zero73_0Native (x:Point):Prop:=present (ctx x) f3zero73_0NativeRows
def f3zero73_0Unpaid (_:Point):Prop:=True
private def f3zero73_0Proof:UProof:=(_V 12 0x142c0df428a21340a241218d0388040f8d0e1c0714803860486340e1411940038401c5200e0f8af428203e8510e040fa144380)
theorem f3zero73_0 (x:Point) (native:f3zero73_0Native x) (_unpaid:f3zero73_0Unpaid x):False:=
 _go 42 (ctx x) f3zero73_0NativeRows f3zero73_0Proof 12 native (by decide +kernel)
private def f3zero73_1NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row2))) (_B 4 (_L row46) (_B 5 (_L row17) (_L row3)))) (_B 9 (_B 7 (_L row4) (_B 8 (_L row6) (_L row18))) (_B 10 (_L row19) (_B 11 (_L row13) (_L row58)))))
def f3zero73_1Native (x:Point):Prop:=present (ctx x) f3zero73_1NativeRows
def f3zero73_1Unpaid (_:Point):Prop:=True
private def f3zero73_1Proof:UProof:=(_V 12 0x142c0df428a21340a241218d0388040f8d0e1c0714803860486340e1411940038401c5200e0f8af428203e8510e040fa144380)
theorem f3zero73_1 (x:Point) (native:f3zero73_1Native x) (_unpaid:f3zero73_1Unpaid x):False:=
 _go 42 (ctx x) f3zero73_1NativeRows f3zero73_1Proof 12 native (by decide +kernel)
private def uACq_0NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row6)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row7) (_L row19))) (_B 11 (_B 10 (_L row10) (_L row54)) (_B 12 (_L row12) (_L row59)))))
def uACq_0Native (x:Point):Prop:=present (ctx x) uACq_0NativeRows
private def uACq_0UnpaidRows:=(_B 14 (_L pay_CrossPlus73) (_L pay_41))
def uACq_0Unpaid (x:Point):Prop:=present (ctx x) uACq_0UnpaidRows
private def uACq_0Proof:UProof:=(_V 15 0x52740048058e11701c8012341a5f937fb85468c07134ef773e01a2c256d01e823f60078a0bb39286c033451e249ca910d35642f87885d9c9436019a281e1c0ab94ce1b6db67e088601c85b528747cf832214bb39286c03345078402ae53386db6d9f8220c0b6447d7a08ac074882fee008f30e3a001e042d22af1ab6525780880)
theorem uACq_0 (x:Point) (native:uACq_0Native x) (unpaid:uACq_0Unpaid x):False:=
 _go 81 (ctx x) (_B 13 uACq_0NativeRows uACq_0UnpaidRows) uACq_0Proof 15 ⟨native,unpaid⟩ (by decide +kernel)
private def uACq_1NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row6)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row7) (_L row19))) (_B 11 (_B 10 (_L row10) (_L row54)) (_B 12 (_L row12) (_L row59)))))
def uACq_1Native (x:Point):Prop:=present (ctx x) uACq_1NativeRows
private def uACq_1UnpaidRows:=(_B 14 (_L pay_CrossPlus73) (_L pay_41))
def uACq_1Unpaid (x:Point):Prop:=present (ctx x) uACq_1UnpaidRows
private def uACq_1Proof:UProof:=(_V 15 0x52740048058e11701c8012341a5f937fb85468c07134ef773e01a2c256d01e823f60078a0bb39286c033451e249ca910d35642f87885d9c9436019a281e1c0ab94ce1b6db67e088601c85b528747cf832214bb39286c03345078402ae53386db6d9f8220c0b6447d7a08ac074882fee008f30e3a001e042d22af1ab6525780880)
theorem uACq_1 (x:Point) (native:uACq_1Native x) (unpaid:uACq_1Unpaid x):False:=
 _go 81 (ctx x) (_B 13 uACq_1NativeRows uACq_1UnpaidRows) uACq_1Proof 15 ⟨native,unpaid⟩ (by decide +kernel)
private def uAQI_0NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 4 (_L row17) (_B 5 (_L row3) (_L row4)))) (_B 9 (_B 7 (_L row6) (_B 8 (_L row18) (_L row19))) (_B 10 (_L row54) (_B 11 (_L row12) (_L row60)))))
def uAQI_0Native (x:Point):Prop:=present (ctx x) uAQI_0NativeRows
private def uAQI_0UnpaidRows:=(_B 13 (_L pay_CrossPlus73) (_L pay_41))
def uAQI_0Unpaid (x:Point):Prop:=present (ctx x) uAQI_0UnpaidRows
private def uAQI_0Proof:UProof:=(_V 14 0x13742b443163441d4053048c0afd281fe2231a2c1ab5b07fbbd468a08d484d99215a41e24bcdf21a3feb99078801b5d6b6b65a2288221c07c7bca892db47c088601598c97ba94f096221406d75adad9688a2088401869eee4d5a7424220c0566325eea53c258882781a83a74feb261e0428b6fe613d61476c880)
theorem uAQI_0 (x:Point) (native:uAQI_0Native x) (unpaid:uAQI_0Unpaid x):False:=
 _go 81 (ctx x) (_B 12 uAQI_0NativeRows uAQI_0UnpaidRows) uAQI_0Proof 14 ⟨native,unpaid⟩ (by decide +kernel)
private def uAQI_1NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 4 (_L row17) (_B 5 (_L row3) (_L row4)))) (_B 9 (_B 7 (_L row6) (_B 8 (_L row18) (_L row19))) (_B 10 (_L row54) (_B 11 (_L row12) (_L row60)))))
def uAQI_1Native (x:Point):Prop:=present (ctx x) uAQI_1NativeRows
private def uAQI_1UnpaidRows:=(_B 13 (_L pay_CrossPlus73) (_L pay_41))
def uAQI_1Unpaid (x:Point):Prop:=present (ctx x) uAQI_1UnpaidRows
private def uAQI_1Proof:UProof:=(_V 14 0x13742b443163441d4053048c0afd281fe2231a2c1ab5b07fbbd468a08d484d99215a41e24bcdf21a3feb99078801b5d6b6b65a2288221c07c7bca892db47c088601598c97ba94f096221406d75adad9688a2088401869eee4d5a7424220c0566325eea53c258882781a83a74feb261e0428b6fe613d61476c880)
theorem uAQI_1 (x:Point) (native:uAQI_1Native x) (unpaid:uAQI_1Unpaid x):False:=
 _go 81 (ctx x) (_B 12 uAQI_1NativeRows uAQI_1UnpaidRows) uAQI_1Proof 14 ⟨native,unpaid⟩ (by decide +kernel)
private def uAQJ_0NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row6)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row7) (_L row19))) (_B 10 (_L row10) (_B 11 (_L row12) (_L row61)))))
def uAQJ_0Native (x:Point):Prop:=present (ctx x) uAQJ_0NativeRows
private def uAQJ_0UnpaidRows:=(_B 13 (_L pay_CrossPlus73) (_B 14 (_L pay_41) (_L pay_63)))
def uAQJ_0Unpaid (x:Point):Prop:=present (ctx x) uAQJ_0UnpaidRows
private def uAQJ_0Proof:UProof:=(_V 15 0x22c76d635d3f5137d498e670496bbf81350a622340965264e2725ceec6098c0597dddf9b0beae6222e111de162eb834b4127b0a8a5a63575d20d88f0b4a150e2e240ae0e03cbd7f45d7fa03b828c8802d31abae906c4785a50a870321c43d0aa5d6aefdf81ec3d0850c860acef3ca41baa3d667793be4321405a63575d20d88f0b4a150e0c8410f42a975abbf7e07b0f4214320c47dd27e1ac55d9c0654690d0c8226b7d264c553a42d265e1c9e320529d8183fa2272c4b0108c9dcc80)
theorem uAQJ_0 (x:Point) (native:uAQJ_0Native x) (unpaid:uAQJ_0Unpaid x):False:=
 _go 116 (ctx x) (_B 12 uAQJ_0NativeRows uAQJ_0UnpaidRows) uAQJ_0Proof 15 ⟨native,unpaid⟩ (by decide +kernel)
private def uAQJ_1NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row6)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row7) (_L row19))) (_B 10 (_L row10) (_B 11 (_L row12) (_L row61)))))
def uAQJ_1Native (x:Point):Prop:=present (ctx x) uAQJ_1NativeRows
private def uAQJ_1UnpaidRows:=(_B 13 (_L pay_CrossPlus73) (_B 14 (_L pay_41) (_L pay_63)))
def uAQJ_1Unpaid (x:Point):Prop:=present (ctx x) uAQJ_1UnpaidRows
private def uAQJ_1Proof:UProof:=(_V 15 0x22c76d635d3f5137d498e670496bbf81350a622340965264e2725ceec6098c0597dddf9b0beae6222e111de162eb834b4127b0a8a5a63575d20d88f0b4a150e2e240ae0e03cbd7f45d7fa03b828c8802d31abae906c4785a50a870321c43d0aa5d6aefdf81ec3d0850c860acef3ca41baa3d667793be4321405a63575d20d88f0b4a150e0c8410f42a975abbf7e07b0f4214320c47dd27e1ac55d9c0654690d0c8226b7d264c553a42d265e1c9e320529d8183fa2272c4b0108c9dcc80)
theorem uAQJ_1 (x:Point) (native:uAQJ_1Native x) (unpaid:uAQJ_1Unpaid x):False:=
 _go 116 (ctx x) (_B 12 uAQJ_1NativeRows uAQJ_1UnpaidRows) uAQJ_1Proof 15 ⟨native,unpaid⟩ (by decide +kernel)
private def hPayNon73_0NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row46) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row6)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row19) (_L row20))) (_B 10 (_L row54) (_B 11 (_L row12) (_L row62)))))
def hPayNon73_0Native (x:Point):Prop:=present (ctx x) hPayNon73_0NativeRows
private def hPayNon73_0UnpaidRows:=(_B 13 (_L pay_FirstPlan60) (_B 14 (_L pay_41) (_L pay_63)))
def hPayNon73_0Unpaid (x:Point):Prop:=present (ctx x) hPayNon73_0UnpaidRows
private def hPayNon73_0Proof:UProof:=(_V 15 0x275f24786ec731c78e02dc200c76596ed42234a2df9ad40bcd4078cd1ebf60ee17b3a515a262c4e048b080cec49e9c898a12d2b32cbfc256539ad02a2404739337be7ee61802c4a88de92c0e334c8f0b08a482a1c122de3bf05548e33bdd220b8604d69ec356cd6d979901892e14065d007f6c0c07f7b1018cb8406e7d13f222c474fd3a8a22e0c0eb398bb78816a70fba900b820197401fdb0301fdec40632e045c3f0e7000aadc3c6f7984b80)
theorem hPayNon73_0 (x:Point) (native:hPayNon73_0Native x) (unpaid:hPayNon73_0Unpaid x):False:=
 _go 106 (ctx x) (_B 12 hPayNon73_0NativeRows hPayNon73_0UnpaidRows) hPayNon73_0Proof 15 ⟨native,unpaid⟩ (by decide +kernel)
private def hPayNon73_1NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row46) (_L row17))) (_B 5 (_B 4 (_L row3) (_L row4)) (_B 6 (_L row5) (_L row6)))) (_B 11 (_B 9 (_B 8 (_L row18) (_L row7)) (_B 10 (_L row19) (_L row54))) (_B 13 (_B 12 (_L row12) (_L row41)) (_B 14 (_L row42) (_L row62)))))
def hPayNon73_1Native (x:Point):Prop:=present (ctx x) hPayNon73_1NativeRows
private def hPayNon73_1UnpaidRows:=(_B 16 (_L pay_FirstPlan60) (_B 17 (_L pay_41) (_L pay_63)))
def hPayNon73_1Unpaid (x:Point):Prop:=present (ctx x) hPayNon73_1UnpaidRows
private def hPayNon73_1Proof:UProof:=(_V 18 0xa1fc5b6c1693e1e4533a6185299c8a0790014b8cca2f59c81e3c4ff85dbc86a8d9439098e5ef6ef4fdfe882003b26357bdbbd3f7fa20800ec98c015b84cd78a19f2fe4262e651160c6b93ffe822098a1524fb48c8dac4f20d232a26f7b77a7eff441001d89886e5477d28908133ee63b2a1dd4e33d9a618c01e12350a86bdedde9fbfd104007626149b912658bdf476a56e20a84a7e2f94978f3199dc69f2a0d67b5a9a17fb47d436638a8226265bb78fbd4ca55b122a0408c759eb6a95246ac50708b80)
theorem hPayNon73_1 (x:Point) (native:hPayNon73_1Native x) (unpaid:hPayNon73_1Unpaid x):False:=
 _go 103 (ctx x) (_B 15 hPayNon73_1NativeRows hPayNon73_1UnpaidRows) hPayNon73_1Proof 18 ⟨native,unpaid⟩ (by decide +kernel)
private def hPayNo73_0NativeRows:=(_B 5 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row2) (_B 4 (_L row46) (_L row17)))) (_B 8 (_B 6 (_L row3) (_B 7 (_L row4) (_L row6))) (_B 9 (_L row18) (_B 10 (_L row13) (_L row64)))))
def hPayNo73_0Native (x:Point):Prop:=present (ctx x) hPayNo73_0NativeRows
def hPayNo73_0Unpaid (_:Point):Prop:=True
private def hPayNo73_0Proof:UProof:=(_V 11 0x142830243e802880f230a1c1f402860fa00a143e8028407d00a0c0c302821e7c0a0479f0280)
theorem hPayNo73_0 (x:Point) (native:hPayNo73_0Native x) (_unpaid:hPayNo73_0Unpaid x):False:=
 _go 35 (ctx x) hPayNo73_0NativeRows hPayNo73_0Proof 11 native (by decide +kernel)
private def hPayNo73_1NativeRows:=(_B 5 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row2) (_B 4 (_L row46) (_L row17)))) (_B 8 (_B 6 (_L row3) (_B 7 (_L row4) (_L row6))) (_B 9 (_L row18) (_B 10 (_L row13) (_L row64)))))
def hPayNo73_1Native (x:Point):Prop:=present (ctx x) hPayNo73_1NativeRows
def hPayNo73_1Unpaid (_:Point):Prop:=True
private def hPayNo73_1Proof:UProof:=(_V 11 0x142830243e802880f230a1c1f402860fa00a143e8028407d00a0c0c302821e7c0a0479f0280)
theorem hPayNo73_1 (x:Point) (native:hPayNo73_1Native x) (_unpaid:hPayNo73_1Unpaid x):False:=
 _go 35 (ctx x) hPayNo73_1NativeRows hPayNo73_1Proof 11 native (by decide +kernel)
private def z5PayYes73_0NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 5 (_B 4 (_L row17) (_L row3)) (_B 6 (_L row4) (_L row6)))) (_B 10 (_B 8 (_L row18) (_B 9 (_L row7) (_L row19))) (_B 12 (_B 11 (_L row10) (_L row54)) (_B 13 (_L row12) (_L row65)))))
def z5PayYes73_0Native (x:Point):Prop:=present (ctx x) z5PayYes73_0NativeRows
private def z5PayYes73_0UnpaidRows:=(_B 16 (_B 15 (_L pay_CrossEighth64_1) (_L pay_MuTail72_1)) (_B 17 (_L pay_41) (_B 18 (_L pay_63) (_L pay_clip_uAQF_0_1))))
def z5PayYes73_0Unpaid (x:Point):Prop:=present (ctx x) z5PayYes73_0UnpaidRows
private def z5PayYes73_0Proof:UProof:=(_J 13 (_V 12 0x8f30310e46e2ed183902b6f3de853001a3410bb9a94b058c02b6f3de8530001e1c0980558ad2280078601300ab15a45001e140a2e128273740078402b6f3de8530001e0c04c02ac569140078204f83dd2b676f61e043ac40311d633ec780) (_V 15 0x7dd42b6c62e069211977cc30438681e3c09c1cafb7fefe078e01f20fe2740438b47ddc2a342cb39c41b977ecfa3f80a8b298152df005a0f0a7d26280cf869e5b01c24b34710a89014c0a96f802d07853e82a20b2fdb561b18460dd3b10a87194ace7fe436e12a642c2a1a98152df005a0f0a7d098521130e09b447c3fc5b9c2a10aa8f708c657215cf19aca8351d70c4a968c8c01fe582a0768be44db112b223c1ce0a80))
theorem z5PayYes73_0 (x:Point) (native:z5PayYes73_0Native x) (unpaid:z5PayYes73_0Unpaid x):False:=
 _go 101 (ctx x) (_B 14 z5PayYes73_0NativeRows z5PayYes73_0UnpaidRows) z5PayYes73_0Proof 19 ⟨native,unpaid⟩ (by decide +kernel)
private def z5PayYes73_1NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 5 (_B 4 (_L row17) (_L row3)) (_B 6 (_L row4) (_L row6)))) (_B 10 (_B 8 (_L row18) (_B 9 (_L row7) (_L row19))) (_B 12 (_B 11 (_L row10) (_L row54)) (_B 13 (_L row12) (_L row65)))))
def z5PayYes73_1Native (x:Point):Prop:=present (ctx x) z5PayYes73_1NativeRows
private def z5PayYes73_1UnpaidRows:=(_B 16 (_B 15 (_L pay_CrossEighth64_1) (_L pay_MuTail72_1)) (_B 17 (_L pay_41) (_B 18 (_L pay_63) (_L pay_clip_uAQF_0_1))))
def z5PayYes73_1Unpaid (x:Point):Prop:=present (ctx x) z5PayYes73_1UnpaidRows
private def z5PayYes73_1Proof:UProof:=(_J 13 (_V 12 0x8f30310e46e2ed183902b6f3de853001a3410bb9a94b058c02b6f3de8530001e1c0980558ad2280078601300ab15a45001e140a2e128273740078402b6f3de8530001e0c04c02ac569140078204f83dd2b676f61e043ac40311d633ec780) (_V 15 0x7dd42b6c62e069211977cc30438681e3c09c1cafb7fefe078e01f20fe2740438b47ddc2a342cb39c41b977ecfa3f80a8b298152df005a0f0a7d26280cf869e5b01c24b34710a89014c0a96f802d07853e82a20b2fdb561b18460dd3b10a87194ace7fe436e12a642c2a1a98152df005a0f0a7d098521130e09b447c3fc5b9c2a10aa8f708c657215cf19aca8351d70c4a968c8c01fe582a0768be44db112b223c1ce0a80))
theorem z5PayYes73_1 (x:Point) (native:z5PayYes73_1Native x) (unpaid:z5PayYes73_1Unpaid x):False:=
 _go 101 (ctx x) (_B 14 z5PayYes73_1NativeRows z5PayYes73_1UnpaidRows) z5PayYes73_1Proof 19 ⟨native,unpaid⟩ (by decide +kernel)
private def u3hi63_1NativeRows:=(_B 8 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row17) (_L row3))) (_B 6 (_B 5 (_L row4) (_L row5)) (_B 7 (_L row18) (_L row7)))) (_B 12 (_B 10 (_B 9 (_L row19) (_L row9)) (_B 11 (_L row10) (_L row54))) (_B 14 (_B 13 (_L row12) (_L row41)) (_B 15 (_L row42) (_B 16 (_L row66) (_L row67))))))
def u3hi63_1Native (x:Point):Prop:=present (ctx x) u3hi63_1NativeRows
private def u3hi63_1UnpaidRows:=(_L pay_MuTail72_1)
def u3hi63_1Unpaid (x:Point):Prop:=present (ctx x) u3hi63_1UnpaidRows
private def u3hi63_1Proof:UProof:=(_V 18 0x3e400a44152609884901063156fd4163c2be3b7ad5858e0af8edeb561634ee4d0038c239323da00162fed87161c48a01411f5e4016243f4bb8de005881dccea02e4161cdf3b28ea3858615f1dbd6ac1614677d8bb32058437ceca3a8e160d13359101ac5820373e73800160404c3afd46e00680)
theorem u3hi63_1 (x:Point) (native:u3hi63_1Native x) (unpaid:u3hi63_1Unpaid x):False:=
 _go 62 (ctx x) (_B 17 u3hi63_1NativeRows u3hi63_1UnpaidRows) u3hi63_1Proof 18 ⟨native,unpaid⟩ (by decide +kernel)
private def e8lo63_0_0NativeRows:=(_B 8 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row2) (_L row17))) (_B 6 (_B 5 (_L row4) (_L row5)) (_B 7 (_L row6) (_L row7)))) (_B 12 (_B 10 (_B 9 (_L row19) (_L row8)) (_B 11 (_L row68) (_L row69))) (_B 14 (_B 13 (_L row10) (_L row11)) (_B 15 (_L row70) (_L row71)))))
def e8lo63_0_0Native (x:Point):Prop:=present (ctx x) e8lo63_0_0NativeRows
private def e8lo63_0_0UnpaidRows:=(_B 17 (_L pay_P6Cross74x2) (_L pay_41))
def e8lo63_0_0Unpaid (x:Point):Prop:=present (ctx x) e8lo63_0_0UnpaidRows
private def e8lo63_0_0Proof:UProof:=(_V 18 0x933cb73661644324aa7ef28590035cadfcd964e484223c252e63bc31172c78e83a3abccd207fc1e36c16cff086aa05478c0129731de188b960222c05cf3f9567ab9ee088a07e18c3c3fa25aff222428ece169217f12e08880cb5cd634451b070221c0d72b7f3659392108860732f365337c6fc822140b05b3fc21aa81508846e8969dbb1a4171e0c1cf0d1123ba87ae088212ef32d27baaf65a2205b1580fef60b7b060880)
theorem e8lo63_0_0 (x:Point) (native:e8lo63_0_0Native x) (unpaid:e8lo63_0_0Unpaid x):False:=
 _go 85 (ctx x) (_B 16 e8lo63_0_0NativeRows e8lo63_0_0UnpaidRows) e8lo63_0_0Proof 18 ⟨native,unpaid⟩ (by decide +kernel)
private def e8lo63_0_1NativeRows:=(_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L row72) (_L row0)) (_B 3 (_L row1) (_L row2))) (_B 6 (_B 5 (_L row46) (_L row17)) (_B 7 (_L row3) (_L row4)))) (_B 12 (_B 10 (_B 9 (_L row6) (_L row18)) (_B 11 (_L row7) (_L row19))) (_B 14 (_B 13 (_L row8) (_L row9)) (_B 15 (_L row73) (_L row74))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L row68) (_L row75)) (_B 19 (_L row69) (_L row76))) (_B 22 (_B 21 (_L row77) (_L row33)) (_B 23 (_L row20) (_L row10)))) (_B 28 (_B 26 (_B 25 (_L row54) (_L row13)) (_B 27 (_L row78) (_L row70))) (_B 30 (_B 29 (_L row79) (_L row80)) (_B 31 (_L row81) (_B 32 (_L row82) (_L row83)))))))
def e8lo63_0_1Native (x:Point):Prop:=present (ctx x) e8lo63_0_1NativeRows
private def e8lo63_0_1UnpaidRows:=(_B 39 (_B 36 (_B 34 (_L pay_CrossEven73) (_B 35 (_L pay_NewTail711_1) (_L pay_NewTail711_2))) (_B 37 (_L pay_P6Cross74x2) (_B 38 (_L pay_TailFinish65) (_L pay_TwinPayment64)))) (_B 42 (_B 40 (_L pay_global_0_1) (_B 41 (_L pay_tier_0_55_80_2) (_L pay_tier_0_120_165_2))) (_B 43 (_L pay_tier_0_165_1040_2) (_B 44 (_L pay_tier_0_80_120_6) (_L pay_qt_q1)))))
def e8lo63_0_1Unpaid (x:Point):Prop:=present (ctx x) e8lo63_0_1UnpaidRows
private def e8lo63_0_1Proof:UProof:=(_J 21 (_J 41 (_J 42 (_J 43 (_J 44 (_V 13 0x395d63ded661b407aca21d30676d3f091ea80fa66fad8c5a7e4549d9df916991be6596cc50151d489e02e980823b1782e3e3266120c3fe383a98480889244b3e8beee00a960224237ccb2d98a02a3a888d46f9965b31405475222c067a8e1dfc6b68d3409820782185394b4a77d0f26051be6596cc50151d4880) (_J 44 (_V 13 0x1caeb1ef6b30da07aca21d30676d3f091ea80fa66fad8c5a7e4549d9df916991be6596cc50151d489e02e90dc77359d6207b266120c3fe383a98480889244b3e8beee00a960224237ccb2d98a02a3a888d46f9965b31405475222c067a8e1dfc6b68d3409820782185394b4a77d0f26051be6596cc50151d4880) (_V 18 0x21759a1a331bd4459981af2eb8051c39846e86200f489acdbdbb5f3b454e5c980802aaf19cd3fd8f1086a008a703db4786cdda5a7a2294450ad9511d3aa7691f2668b9f0274f32c75cf35b830462cf0327831a87de01ee8feb0eb39c4b9a0c312719e774ac74f5d0c82e6044bbd55ec143456b48e8c8b97e38dfeb0cb22c6d90fab362e2e25deaaf60a1a2b5a474640b8aec56dbd41cc5ccc51eaed32e2512ef557b050d15ad23a320b87010dcc75ee4fe1a10ab830823218062eba433184d78896925bb8c850168be1060f29ac9e48d6922320841a8c1f8eaf12ebf6c4f9638c81))) (_J 43 (_V 19 0x1064ef8b7015357248ae6b2fc603789ed21eaff52c6343e85a703385166bdee1a9805a64cef0c675d72c89a04ba6168950757a8e227c29cdd71ebc60a767b099e0de059748c0d0c41226806b905ad9e2a9e9b609980e82aef8b609c82b225c05a64cef0c675d72c899301d66136a4266bf518262dd055df16c139056088a02767b110a037e17252624e82aef8b609c82b088702b80ecf37c3d2ecee26180af24896efe59ca8bc9850341847fb4c1e03e4c26088a14286fa0f65ff7c8981) (_J 43 (_V 19 0x1064ef8b7015357248ae6b2fc603789ed21eaff52c6343e85a703385166bdee1a9805a64cef0c675d72c89a04ba6168950757a8e227c29cdd71ebc60a767b099e0de059748c0d0c41226806b758ee861cbc20189980e82aef8b609c82b225c05a64cef0c675d72c899301d66136a4266bf518262dd055df16c139056088a02767b110a037e17252624e82aef8b609c82b088702b80ecf37c3d2ecee26180af24896efe59ca8bc9850341847fb4c1e03e4c26088a14286fa0f65ff7c8981) (_V 18 0xc4f4deae12b830802ab0d619a748016800589a7ef5059f3154f0da1d1678277fc18849a03092aca381660e9f1c3d84960d619a7480164c07028039005b1500127162c23b10692f0589762ea3fa121c26c4da0da85860762b9800b1615d8ba8fe8484036c6b014816095f4f36d160581)))) (_J 42 (_V 11 0x31eee64be85aa018f77325f401aa40750483a3ac4a8aea12641b584247848469806b0dd3a92ef1a503586e9d497786930d61ba7525de1a441ac374ea4bbc6855946b052ee5e1a0c3be302250aa0681) (_J 42 (_V 11 0x63ddcc97d05aa063ddcc97d001aa41d6a483a302a0ca2a6616646d2b76968e5c6981ab53ef126e51a50d5a9f7893728693356a7de24dca1a446ad4fbc49b946850165479ba2ac6a1e0cf0dd09ad52a0681) (_V 21 0x2c52b84f28fc45f08ae6aec2981b816a8066214981918a1608a9566cd85d88169d92b1bb9365dc86008a0076a2cdaec6387c4227c044a5a1c5e6dbb8c4899e075f97a6540d4d9a22701ff7f6d43ca866cc89717c63f09a27dbc1e591cb8412e2507ac608937d11498269bcc478224b9c5694860b8069022ff71ee88e18200223d4a0a9455d09359e088b3fefeda87950cd9822295440673a9325d9f08891ff7f6d43ca866cc221d80931f89bc221fe088671e6cb0f8e06ab552214183a6e98a8121da880981)))) (_J 41 (_V 20 0x181709e0016a41d88003a2f0e662c0001681aeb08bf29059f0ebc9e096c541a78082a81c3d059d71f0edb16a166dad6697d5e4597e8bbe0fc30164c1c9848472c8069101261c98e8c81a300dad414ec52868b035acd2fabc81a28e73e80692058901ad6697d5e41a1ce73e8069205860285e35bb14d1a1405c9289e0e00683ffed61dd30160895103ad7e340681) (_J 41 (_V 20 0x1ce87240016a446e0003a2024228ed00001a8004096c735bf069f235c43b824cc1a78139d8d80b059d0111776a71a61a6c0406a1c53fbc697022e8b5f7f501a4c449f8c63278069102c1eedb09f81a3020d24e38fd1868b080d438a7f781a2a2913dbd7e05890406a1c53fbc1a1e2913dbd7e0586060df428de3b1a140dd81ef79a006830268778a88501a0965c8352f96c0681) (_V 20 0x86e878cf41a3e754e33a68032b910a2cb4c4326402ee89a921a123b638d66760dd269c06e8e498ccfdf0613c9a414f85c4544ffd3abd62684cfa0989a1498df84b3e24f1cca010dd0f19e8347cea9c674d00327c0938e4422afcb4504d887e1c00d9e33e82626852637e12cf893c7324d27706891ac5235adc4986528c913579af8b4ddee0d504d2862e421c7668919acf1bf7e4adcf50c8f3b05b4daacb7b53523698d80322d72ff4c39f482bc2970e09e00c8910dd0f19e8347cea9c674d00321d94b96a6dc4ebb5fea9af3800c864be2c3f494ec321fbfd0da80321443743c67a0d1f3aa719d3400c841acd20f75adf2d2c61e911e732080e8aaeb94c1555969bc12f7c60d81)))) (_J 21 (_J 40 (_J 42 (_J 43 (_J 44 (_V 13 0x395d63ded661b407aca21d30676d3f091ea80fa66fad8c5a7e4549d9df916991be6596cc50151d489e02e980823b1782e3e3266120c3fe383a98480889244b3e8beee00a960224237ccb2d98a02a3a888d46f9965b31405475222c067a8e1dfc6b68d3409820782185394b4a77d0f26051be6596cc50151d4880) (_J 44 (_V 13 0x1caeb1ef6b30da07aca21d30676d3f091ea80fa66fad8c5a7e4549d9df916991be6596cc50151d489e02e90dc77359d6207b266120c3fe383a98480889244b3e8beee00a960224237ccb2d98a02a3a888d46f9965b31405475222c067a8e1dfc6b68d3409820782185394b4a77d0f26051be6596cc50151d4880) (_V 18 0x1470e611ba18803d226b36f6ed7ced15397260200aabc6734ff63c421a80229c0f6d1e1b376969e88a51142b654474ea9da47c99a2e7c094df6496e70678faab2ad04c9e0c6a1f7807ba3fac3ace712e6830c49c679dd2b1d3d74320b98112ef557b050d15ad23a322e5f8e37fac32c8b1b643eacd8b8b8977aabd82868ad691d1902e28043731d7b93f86842ae0c208c8942eb34346637a88b33035e2e2112ef557b050d15ad23a320b87010dcc75ee4fe1a10ab830823218062eba433184d78896925bb8c850168be1060f29ac9e48d6922320841a8c1f8eaf12ebf6c4f9638c81))) (_J 43 (_V 19 0x1acbf180de27b487abfd4b18d0fa169c0ce1459af7b86a60169933bc319d75cb226812e985a2541d5ea3889f0a31e2098157d504232678378165d23034310489a01ae416b678aa7a6d826603a0abbe2d82720ac8970169933bc319d75cb2264c075984da9099afd46098b741577c5b04e415822280ae03b3cdf0f4bb3b898983277c5b80a9ab922220e82aef8b609c82b088702b80ecf37c3d2ecee26180af24896efe59ca8bc9850341847fb4c1e03e4c26088a14286fa0f65ff7c8981) (_J 43 (_V 19 0x1acbf180de27b487abfd4b18d0fa169c0ce1459af7b86a60169933bc319d75cb226812e985a2541d5ea3889f0a31e2098157d504232678378165d23034310489a01add63ba1872f080626603a0abbe2d82720ac8970169933bc319d75cb2264c075984da9099afd46098b741577c5b04e415822280ae03b3cdf0f4bb3b898983277c5b80a9ab922220e82aef8b609c82b088702b80ecf37c3d2ecee26180af24896efe59ca8bc9850341847fb4c1e03e4c26088a14286fa0f65ff7c8981) (_V 18 0xc200aac358669d2005a0016269fbd4167cc23fefedbc59e09dff06212680c24ab28e05983a7c70f61258358669d20059301c0a00e4016c540049c58b09b136836a16240627a6f570588762ea3fa121c26c4da0da85860762b9800b1615d8ba8fe8484036c6b014816095f4f36d160581)))) (_J 42 (_V 11 0x31eee64be85aa018f77325f401aa00750483a3ac4a8aea12641b584247848469806b0dd3a92ef1a503586e9d497786930d61ba7525de1a441ac374ea4bbc6855946b052ee5e1a0c3be302250aa0681) (_J 42 (_V 11 0x63ddcc97d05aa063ddcc97d001aa01d6a483a302a0ca2a6616646d2b76968e5c6981ab53ef126e51a50d5a9f7893728693356a7de24dca1a446ad4fbc49b946850165479ba2ac6a1e0cf0dd09ad52a0681) (_V 21 0x1abb0a606e05aa019885260646285822a159b36176205a764ac6ee4d977218022801da8b36bb18e1f1089f010781d903d12fd19626781d7e5e995035366889c07fdfdb50f2a19b3225c5f18fc2689f6f0796472e104b8941eb18224df4452609a6f311e0892e715a52182e01a408bfdc7ba2386080088f5282a5157424d678222cffbfb6a1e543366088a6024c7e26f0887f8222458a5709e51f88be08881ff7f6d43ca866cc221d80931f89bc221fe088671e6cb0f8e06ab552214183a6e98a8121da880981)))) (_J 40 (_V 20 0x181709e0016a01d88003a2f0e662c0001681aeb08bf29059f0ebc9e096c541a78082a81c3d059d71f0edb16a166dad6697d5e4597e8bbe0fc30164c1c9848472c8069101261c98e8c81a300dad414ec52868b035acd2fabc81a28e73e80692058901ad6697d5e41a1ce73e8069205860285e35bb14d1a1405c9289e0e00683ffed61dd30160895103ad7e340681) (_J 40 (_V 20 0x1ce87240016a046e0003a2024228ed00001a8004096c735bf069f235c43b824cc1a78139d8d80b059d0111776a71a61a6c0406a1c53fbc697022e8b5f7f501a4c449f8c63278069102c1eedb09f81a3020d24e38fd1868b080d438a7f781a2a2913dbd7e05890406a1c53fbc1a1e2913dbd7e0586060df428de3b1a140dd81ef79a006830268778a88501a0965c8352f96c0681) (_V 20 0x221459698864c805dd26a04376641b6ab1164f289a7010766192e746286c126902972c2ade82972b0e49a11a00e400b3e4585536115e17328021c70722193a123773e72300c9f0123549d861994dd1e47a98de0367868039002cf916154d845785cc9324f0b15603d0714599c7661d32447e74c31e914ddee16bc318b90438ebaf763d9d30972529c82323c763898f7584b3fc215a8fa80c8b32aa8ab325d71b532ddab480322421c70722193a123773e72300c880871c1c8864e848ddcf9c8c0321ccaaa2acc975c6d4cb76ad200c8625ffe8065c61547e62640760321421c70722193a123773e72300c840d746b5869e3f1acb4556cf8320807486597f07209529570445408d81)))) (_J 41 (_J 42 (_J 43 (_J 14 (_J 44 (_V 13 0x395d63ded661b407aca21d30676d3f091ea80fa66fad8c5a7e4549d9df916991be6596cc50151d489e02e980823b1782e3e3266120c3fe383a98480889244b3e8beee00a960224237ccb2d98a02a3a888d46f9965b31405475222c067a8e1dfc6b68d3409820782185394b4a77d0f26051be6596cc50151d4880) (_J 44 (_V 13 0x1caeb1ef6b30da07aca21d30676d3f091ea80fa66fad8c5a7e4549d9df916991be6596cc50151d489e02e90dc77359d6207b266120c3fe383a98480889244b3e8beee00a960224237ccb2d98a02a3a888d46f9965b31405475222c067a8e1dfc6b68d3409820782185394b4a77d0f26051be6596cc50151d4880) (_V 18 0x21759a1a331bd4459981af2eb4051c39846e86200f489acdbdbb5f3b454e5c980802aaf19cd3fd8f1086a008a703db4786cdda5a7a2294450ad9511d3aa7691f2668b9f0274f32c75cf35b830462cf0327831a87de01ee8feb0eb39c4b9a0c312719e774ac74f5d0c82e6044bbd55ec143456b48e8c8b97e38dfeb0cb22c6d90fab362e2e25deaaf60a1a2b5a474640b8aec56dbd41cc5ccc51eaed32e2512ef557b050d15ad23a320b87010dcc75ee4fe1a10ab830823218062eba433184d78896925bb8c850168be1060f29ac9e48d6922320841a8c1f8eaf12ebf6c4f9638c81))) (_J 44 (_V 13 0x395d63ded661b407aca21d30676d3f091ea80fa66fad8c5a7e4549d9df916991be6596cc50151d489e02e980823b1782e3e3266120c3fe383a98480889244b3e8beee00a960224237ccb2d98a02a3a888d46f9965b31405475222c067a8e1dfc6b68d3409820782185394b4a77d0f26051be6596cc50151d4880) (_J 44 (_V 13 0x1caeb1ef6b30da07aca21d30676d3f091ea80fa66fad8c5a7e4549d9df916991be6596cc50151d489e02e90dc77359d6207b266120c3fe383a98480889244b3e8beee00a960224237ccb2d98a02a3a888d46f9965b31405475222c067a8e1dfc6b68d3409820782185394b4a77d0f26051be6596cc50151d4880) (_V 18 0x21759a1a331bd4459981af2eb4051c39846e86200f489acdbdbb5f3b454e5c980802aaf19cd3fd8f1086a008a703db4786cdda5a7a2294450ad9511d3aa7691f2668b9f0274f32c75cf35b830462cf0327831a87de01ee8feb0eb39c4b9a0c312719e774ac74f5d0c82e6044bbd55ec143456b48e8c8b97e38dfeb0cb22c6d90fab362e2e25deaaf60a1a2b5a474640b8aec56dbd41cc5ccc51eaed32e2512ef557b050d15ad23a320b87010dcc75ee4fe1a10ab830823218062eba433184d78896925bb8c850168be1060f29ac9e48d6922320841a8c1f8eaf12ebf6c4f9638c81)))) (_J 43 (_V 19 0x1064ef8b7015357248ad6b2fc603789ed21eaff52c6343e85a703385166bdee1a9805a64cef0c675d72c89a04ba6168950757a8e227c29cdd71ebc60a767b099e0de059748c0d0c41226806b905ad9e2a9e9b609980e82aef8b609c82b225c05a64cef0c675d72c899301d66136a4266bf518262dd055df16c139056088a02767b110a037e17252624e82aef8b609c82b088702b80ecf37c3d2ecee26180af24896efe59ca8bc9850341847fb4c1e03e4c26088a14286fa0f65ff7c8981) (_J 43 (_V 19 0x1064ef8b7015357248ad6b2fc603789ed21eaff52c6343e85a703385166bdee1a9805a64cef0c675d72c89a04ba6168950757a8e227c29cdd71ebc60a767b099e0de059748c0d0c41226806b758ee861cbc20189980e82aef8b609c82b225c05a64cef0c675d72c899301d66136a4266bf518262dd055df16c139056088a02767b110a037e17252624e82aef8b609c82b088702b80ecf37c3d2ecee26180af24896efe59ca8bc9850341847fb4c1e03e4c26088a14286fa0f65ff7c8981) (_V 18 0xc4f4deae12b430802ab0d619a748016800589a7ef5059f3154f0da1d1678277fc18849a03092aca381660e9f1c3d84960d619a7480164c07028039005b1500127162c23b10692f0589762ea3fa121c26c4da0da85860762b9800b1615d8ba8fe8484036c6b014816095f4f36d160581)))) (_J 42 (_V 11 0x31eee64be85aa018f77325f401aa40750483a3ac4a8aea12641b584247848469806b0dd3a92ef1a503586e9d497786930d61ba7525de1a441ac374ea4bbc6855946b052ee5e1a0c3be302250aa0681) (_J 42 (_V 11 0x63ddcc97d05aa063ddcc97d001aa41d6a483a302a0ca2a6616646d2b76968e5c6981ab53ef126e51a50d5a9f7893728693356a7de24dca1a446ad4fbc49b946850165479ba2ac6a1e0cf0dd09ad52a0681) (_V 21 0x2c52b84f28fc45f08ad6aec2981b816a8066214981918a1608a9566cd85d88169d92b1bb9365dc86008a0076a2cdaec6387c4227c044a5a1c5e6dbb8c4899e075f97a6540d4d9a22701ff7f6d43ca866cc89717c63f09a27dbc1e591cb8412e2507ac608937d11498269bcc478224b9c5694860b8069022ff71ee88e18200223d4a0a9455d09359e088b3fefeda87950cd9822295440673a9325d9f08891ff7f6d43ca866cc221d80931f89bc221fe088671e6cb0f8e06ab552214183a6e98a8121da880981)))) (_J 41 (_V 20 0x181709e0016a41d88003a2f0e662c0001681aeb08bf29059f0ebc9e096c541a78082a81c3d059d71f0edb16a166dad6697d5e4597e8bbe0fc30164c1c9848472c8069101261c98e8c81a300dad414ec52868b035acd2fabc81a28e73e80692058901ad6697d5e41a1ce73e8069205860285e35bb14d1a1405c9289e0e00683ffed61dd30160895103ad7e340681) (_J 41 (_V 20 0x1ce87240016a446e0003a2024228ed00001a8004096c735bf069f235c43b824cc1a78139d8d80b059d0111776a71a61a6c0406a1c53fbc697022e8b5f7f501a4c449f8c63278069102c1eedb09f81a3020d24e38fd1868b080d438a7f781a2a2913dbd7e05890406a1c53fbc1a1e2913dbd7e0586060df428de3b1a140dd81ef79a006830268778a88501a0965c8352f96c0681) (_V 20 0x86e878cf41a3e754e33a68032b510a2cb4c4326402ee89a921a123b638d66760dd269c06e8e498ccfdf0613c9a414f85c4544ffd3abd62684cfa0989a1498df84b3e24f1cca010dd0f19e8347cea9c674d00327c0938e4422afcb4504d887e1c00d9e33e82626852637e12cf893c7324d27706891ac5235adc4986528c913579af8b4ddee0d504d2862e421c7668919acf1bf7e4adcf50c8f3b05b4daacb7b53523698d80322d72ff4c39f482bc2970e09e00c8910dd0f19e8347cea9c674d00321d94b96a6dc4ebb5fea9af3800c864be2c3f494ec321fbfd0da80321443743c67a0d1f3aa719d3400c841acd20f75adf2d2c61e911e732080e8aaeb94c1555969bc12f7c60d81))))))
theorem e8lo63_0_1 (x:Point) (native:e8lo63_0_1Native x) (unpaid:e8lo63_0_1Unpaid x):False:=
 _go 119 (ctx x) (_B 33 e8lo63_0_1NativeRows (_B 45 e8lo63_0_1UnpaidRows (_B 46 (_L _0) (_L _0)))) e8lo63_0_1Proof 45 ⟨native,unpaid,⟨_r0,_r0⟩⟩ (by decide +kernel)
private def e8lo63_0_2NativeRows:=(_B 9 (_B 4 (_B 2 (_B 1 (_L row0) (_L row17)) (_B 3 (_L row4) (_L row5))) (_B 6 (_B 5 (_L row18) (_L row7)) (_B 7 (_L row19) (_B 8 (_L row9) (_L row94))))) (_B 14 (_B 11 (_B 10 (_L row68) (_L row10)) (_B 12 (_L row11) (_B 13 (_L row14) (_L row78)))) (_B 16 (_B 15 (_L row79) (_L row95)) (_B 17 (_L row96) (_B 18 (_L row83) (_L row97))))))
def e8lo63_0_2Native (x:Point):Prop:=present (ctx x) e8lo63_0_2NativeRows
private def e8lo63_0_2UnpaidRows:=(_B 20 (_L pay_MuTail72) (_B 21 (_L pay_P6Cross74x7) (_L pay_global_0_1)))
def e8lo63_0_2Unpaid (x:Point):Prop:=present (ctx x) e8lo63_0_2UnpaidRows
private def e8lo63_0_2Proof:UProof:=(_V 22 0x367e6ef163de01e55d26357616895c0794011199f2af04bc90224c0b0668dc5de6ff5f7080a9202c19a371779bfd7dc202a454fb7f7dc2af047fd65c0a900243602a1ffb3c5316a0d42e3ec19a371779bfd7dc2098e0308034c51ce87c4ab6c2a357b2366ecbcc75d00ebf0a8c07d33cda06325771dc302a2c1fe08317904374f21bbca8a0d802dda48065d1d03802a244226752a3369fc3ca300a880161e7da411c76df18a82a1d5c76e20c8c76cf340460a86016ae00d91d5ab609eb8102e1407de4fcf2901a1aff06280b84012b1f0762b52476ba80982e0dfaa5734afdd530c95ae0a8202a6780c1daeb035ec31912e042ab676e5f03430368a5380b80)
theorem e8lo63_0_2 (x:Point) (native:e8lo63_0_2Native x) (unpaid:e8lo63_0_2Unpaid x):False:=
 _go 105 (ctx x) (_B 19 e8lo63_0_2NativeRows e8lo63_0_2UnpaidRows) e8lo63_0_2Proof 22 ⟨native,unpaid⟩ (by decide +kernel)
private def e8lo63_1_0NativeRows:=(_B 8 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row2) (_L row3))) (_B 6 (_B 5 (_L row4) (_L row6)) (_B 7 (_L row18) (_L row7)))) (_B 12 (_B 10 (_B 9 (_L row19) (_L row8)) (_B 11 (_L row68) (_L row69))) (_B 14 (_B 13 (_L row10) (_L row21)) (_B 15 (_L row24) (_B 16 (_L row70) (_L row71))))))
def e8lo63_1_0Native (x:Point):Prop:=present (ctx x) e8lo63_1_0NativeRows
private def e8lo63_1_0UnpaidRows:=(_B 18 (_L pay_P6Cross74x2) (_L pay_41))
def e8lo63_1_0Unpaid (x:Point):Prop:=present (ctx x) e8lo63_1_0UnpaidRows
private def e8lo63_1_0Proof:UProof:=(_V 19 0x15d01b2484927735b3fe12447f82127f05773079058221bd10c111a3c4e28486b551b0878e138a121ad546c21e340d06b6bc8e2f2c78c0b04437a2182201e2c37155162a78aa078a435ad90a7753741e25b823342c59e350788412191aec6ebdc1e1c586dee495ae9ac7861fe0849fc15dcc1e14341adaf238bcb0784161b7b9256ba6b1e0d12668ee5c3dea0782b3869f7fd6ecae1e04100cbe3845f3d720880)
theorem e8lo63_1_0 (x:Point) (native:e8lo63_1_0Native x) (unpaid:e8lo63_1_0Unpaid x):False:=
 _go 80 (ctx x) (_B 17 e8lo63_1_0NativeRows e8lo63_1_0UnpaidRows) e8lo63_1_0Proof 19 ⟨native,unpaid⟩ (by decide +kernel)
private def e8lo63_1_1NativeRows:=(_B 15 (_B 7 (_B 3 (_B 1 (_L row72) (_B 2 (_L row0) (_L row1))) (_B 5 (_B 4 (_L row2) (_L row17)) (_B 6 (_L row3) (_L row4)))) (_B 11 (_B 9 (_B 8 (_L row5) (_L row18)) (_B 10 (_L row7) (_L row19))) (_B 13 (_B 12 (_L row8) (_L row9)) (_B 14 (_L row74) (_L row68))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L row75) (_L row69)) (_B 18 (_L row76) (_L row20))) (_B 21 (_B 20 (_L row10) (_L row21)) (_B 22 (_L row54) (_L row13)))) (_B 27 (_B 25 (_B 24 (_L row41) (_L row42)) (_B 26 (_L row24) (_L row70))) (_B 29 (_B 28 (_L row80) (_L row81)) (_B 30 (_L row82) (_L row83))))))
def e8lo63_1_1Native (x:Point):Prop:=present (ctx x) e8lo63_1_1NativeRows
private def e8lo63_1_1UnpaidRows:=(_B 34 (_B 32 (_L pay_CrossEven73) (_B 33 (_L pay_NewTail711_1) (_L pay_P6Cross74x2))) (_B 36 (_B 35 (_L pay_TwinPayment64) (_L pay_global_0_1)) (_B 37 (_L pay_tier_0_55_80_2) (_L pay_qt_q1))))
def e8lo63_1_1Unpaid (x:Point):Prop:=present (ctx x) e8lo63_1_1UnpaidRows
private def e8lo63_1_1Proof:UProof:=(_J 36 (_J 37 (_V 10 0x2d29e015e16973c482a2f5af9f63e316700c85262470596086916dde4651a5407ad7cfb1f1868cf5af9f63e3162818fb840e48b868208663665fd0a1a07d6be7d8f8c580) (_J 37 (_V 10 0x1694f00af16973c482a2f5af9f63e316700c852624705960867ad8ee3b61a5407ad7cfb1f1868cf5af9f63e3162818fb840e48b868208663665fd0a1a07d6be7d8f8c580) (_V 21 0x268e3ffbf8dc2807a50f969f3d0f51de43072691813f02bc2d346a30238bd1cfc44471e884f42b5618b88b1ce1a30a9d02d39f3a6acbab4752a1b42e7027a15ab0c5c458e70d18a9809e856ac31711639c3462a5c71dd1d3d3ef3eea6f1c0a95b76ad75d1ceef0ef28264c22640861756ccd2cd780a9206f112e930d274f9d91e2a411b24d1905145e5d8d4e8a8a198c04134bc9a3faffcc2a25b3eee5987f6fd1ed9008a8813d0ad5862e22c73868c2a1c5ab962d75d57a0dd0cb0a866cfbb9661fdbf47b64022a159aa1e3baffee23d93210a8426403d44553847bef2882a08120de2c5a4157d680daa14b81))) (_J 36 (_V 20 0x605c2780016907620003a003c3998b00001a7806bac22fca4069d3af27825b1501a7020aa070f4059b01c7c3b6c5a81a680a10678f0358699028419e3c0d61a500e8bbe0fc3006911c9848472c801a3f492e38077c58b0f5aa7e69b0c1a281420cf1e06b06890c39b3014ce31a2030e6cc05338c68507fecd30f9d71a101724a278380068303ffb58774c01a0a5440eb5f8d00681) (_J 36 (_V 20 0x268b4300016905e80003a00302e13c00001a780561e5ef254069d2f25afa031101a701a2767564059b016c9f3897881a68080d438a7f78699020350e29fde1a500ba2e752a70069116dfd97662801a3ea11495cb4c58b0c484fff699c1a28101a8714fef068909c747efc2071a20271d1fbf081c68506652ccef86b1a1012757e9f78006830335f4b8b5c01a09dd0af194c900681) (_V 22 0x221459698864c805dd26904376641b6ab1164f289a3010766192e746286c126842972c2ade82972b0e499f1a00e400b3e4585536115e17327821c70722193a123773e72300c9d01278d7e6a5cbc1f6536267240367010e383910c9d091bb9f39180c980438e0e443274246ee7ce460325c68039002cf916154d845785cc9124f0b15603d0714599c7661d323c7e74c31e914ddee16bc318b8e438ebaf763d9d30972529c823234763898f7584b3fc215a8fa80c8a0871c1c8864e848ddcf9c8c03224b9c6a73b8abf6430fd774080c880871c1c8864e848ddcf9c8c0321c21c70722193a123773e72300c862e71a9cee2afd90c3f5dd0203214a8e323aa7e225b154383af00c840d746b5869e3f1acb4556cf8320807486597f07209529570445408d81))))
theorem e8lo63_1_1 (x:Point) (native:e8lo63_1_1Native x) (unpaid:e8lo63_1_1Unpaid x):False:=
 _go 118 (ctx x) (_B 31 e8lo63_1_1NativeRows e8lo63_1_1UnpaidRows) e8lo63_1_1Proof 38 ⟨native,unpaid⟩ (by decide +kernel)
private def e8lo63_1_2NativeRows:=(_B 9 (_B 4 (_B 2 (_B 1 (_L row0) (_L row17)) (_B 3 (_L row4) (_L row6))) (_B 6 (_B 5 (_L row18) (_L row7)) (_B 7 (_L row19) (_B 8 (_L row94) (_L row68))))) (_B 13 (_B 11 (_B 10 (_L row10) (_L row21)) (_B 12 (_L row24) (_L row78))) (_B 15 (_B 14 (_L row79) (_L row95)) (_B 16 (_L row96) (_B 17 (_L row83) (_L row97))))))
def e8lo63_1_2Native (x:Point):Prop:=present (ctx x) e8lo63_1_2NativeRows
private def e8lo63_1_2UnpaidRows:=(_B 20 (_B 19 (_L pay_CrossFour73) (_L pay_MuTail72)) (_B 21 (_L pay_P6Cross74x7) (_L pay_global_0_1)))
def e8lo63_1_2Unpaid (x:Point):Prop:=present (ctx x) e8lo63_1_2UnpaidRows
private def e8lo63_1_2Proof:UProof:=(_V 22 0xa2d70cb0b26ad78c82654056e759cc5a439060670a94befdaffdf24b868728264ec3cfb48238edbe3150992083c7fe1e89f77f694538cb8324420f1ff87a27ddfda514e32e0c9098e9f301576ab995190cc082323c1248e03de372588885ba1296acd8e020f1ff87a27ddfda514e32e3234156dd57d8c60f1a03bcb3f70c8c76e457f069b031394b2f1908322ddb915fc1a6c0c4e52cbc6420c8a07a23ee6b312c43db16b90663224a15f61049ab36c12b50d2080c88316aff4b73bccfc779f54c50321fc1d9a7073e2900a0ee4e0464c86012adaa7166bf6846021bab54036140e55eec820320165fa59320c30d84e54f2a3e665687b24e759062320c7a23ee6b312c43db16b90660c820472793c51d411a09e7e978cf136044ec2e64775c3391c21330679a0d80)
theorem e8lo63_1_2 (x:Point) (native:e8lo63_1_2Native x) (unpaid:e8lo63_1_2Unpaid x):False:=
 _go 122 (ctx x) (_B 18 e8lo63_1_2NativeRows e8lo63_1_2UnpaidRows) e8lo63_1_2Proof 22 ⟨native,unpaid⟩ (by decide +kernel)
private def d8_0NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 5 (_B 4 (_L row3) (_L row4)) (_B 6 (_L row5) (_L row7)))) (_B 10 (_B 8 (_L row19) (_B 9 (_L row8) (_L row10))) (_B 12 (_B 11 (_L row11) (_L row54)) (_B 13 (_L row100) (_L row101)))))
def d8_0Native (x:Point):Prop:=present (ctx x) d8_0NativeRows
private def d8_0UnpaidRows:=(_B 15 (_L pay_CrossEighth64_1) (_B 16 (_L pay_MuTail72_1) (_L pay_clip_uAQF_0_1)))
def d8_0Unpaid (x:Point):Prop:=present (ctx x) d8_0UnpaidRows
private def d8_0Proof:UProof:=(_J 13 (_V 14 0x36ef5827a9741a40a31ad806bf7068f0435b6a0ef16781e380bac5f4eb819543af328a8df907f13a021c5a3eee2630552584e8ed0b1f97e098bcf869e5b01c24b3471262407c83f89d010e2d1f770a88a6054b7c01683c29f4261c19f0d3cb603849668e20a865302a5be00b41e14fa26101be2e3add43c821b0bfca82013e006723609fb3f3ac2a049dd650911e13a4a3a800a80) (_J 13 (_V 15 0x7c83f89d010e2d1f770a9101499c10edf8b81e43d2a110287ca068f194247c59a86d01e381758be9d7032a875e650a8c7fb8475d6390af63d0262c05302a5be00b41e14fa0a8a03ba9e7209081759f13b2a241758be9d7032a875e650a882ffd87d1d868216420882a1848a25106409d9a525ac0a8507223a3e540f7a95cd7c2a108cba7cfc1d315aff8fd4a820774026ad443be37b6082a07b305e366b475dbd5f000a80) (_J 13 (_V 14 0x6ddeb04f52e81a414635b00d7ee068f086b6d41de2cf01e3805d62fa75c0caa1d7994a8d01f20fe2740438b47ddc2a30aa4b09d1da163f2fc098b019f0d3cb603849668e22a240f907f13a021c5a3eee0a88014c0a96f802d07853e82a1c33e1a796c07092cd1c40a86a6054b7c01683c29f4261031ef97b44c6c5a189e64a82027c00ce46c13f67e7582a053baca1223c2749475000a80) (_V 15 0xdbbd609ea5d069028c6b601afdc1a3c10d6da83bc59e078e01758be9d7032a875e652a37e41fc4e8087168fbb898c1549613a3b42c7e5f8262f3e1a796c07092cd1c498901f20fe2740438b47ddc2a2298152df005a0f0a7d0987067c34f2d80e1259a3882a194c0a96f802d07853e898401758be9d7032a875e652a0c160cb406782fd7fd9268a82013e006723609fb3f3ac2a049dd650911e13a4a3a800a80))))
theorem d8_0 (x:Point) (native:d8_0Native x) (unpaid:d8_0Unpaid x):False:=
 _go 101 (ctx x) (_B 14 d8_0NativeRows (_B 17 d8_0UnpaidRows (_L _0))) d8_0Proof 17 ⟨native,unpaid,_r0⟩ (by decide +kernel)
private def d8_1NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row18)))) (_B 9 (_B 7 (_L row7) (_B 8 (_L row19) (_L row10))) (_B 11 (_B 10 (_L row21) (_L row54)) (_B 12 (_L row24) (_L row100)))))
def d8_1Native (x:Point):Prop:=present (ctx x) d8_1NativeRows
private def d8_1UnpaidRows:=(_B 14 (_L pay_CrossEighth64_1) (_B 15 (_L pay_MuTail72_1) (_L pay_clip_uAQF_0_1)))
def d8_1Unpaid (x:Point):Prop:=present (ctx x) d8_1UnpaidRows
private def d8_1Proof:UProof:=(_V 16 0x1499c10edf8b81e3fd2a110287ca068e194247c59a86d01e341758be9d7032a875e650a8c07c83f89d010e2d1f7702a2dfee11d758e42bd8f4098a07c83f89d010e2d1f7702a24048a25106409d9a525aca88033e1a796c07092cd1c42a1c629324d1a0d5e3b8e8e0a8611828ef61425fe586cbc2a14122894419027669496b0a8411828ef61425fe586cbc2a0c878a52a03d26191e4034a820774026ad443be37b6082a07b305e366b475dbd5f000a80)
theorem d8_1 (x:Point) (native:d8_1Native x) (unpaid:d8_1Unpaid x):False:=
 _go 101 (ctx x) (_B 13 d8_1NativeRows d8_1UnpaidRows) d8_1Proof 16 ⟨native,unpaid⟩ (by decide +kernel)
private def u3hi63_0NativeRows:=(_B 16 (_B 8 (_B 4 (_B 2 (_B 1 (_L row72) (_L row0)) (_B 3 (_L row1) (_L row46))) (_B 6 (_B 5 (_L row17) (_L row3)) (_B 7 (_L row4) (_L row56)))) (_B 12 (_B 10 (_B 9 (_L row5) (_L row6)) (_B 11 (_L row18) (_L row7))) (_B 14 (_B 13 (_L row19) (_L row9)) (_B 15 (_L row68) (_L row76))))) (_B 24 (_B 20 (_B 18 (_B 17 (_L row102) (_L row33)) (_B 19 (_L row20) (_L row10))) (_B 22 (_B 21 (_L row103) (_L row54)) (_B 23 (_L row12) (_L row22)))) (_B 28 (_B 26 (_B 25 (_L row23) (_L row13)) (_B 27 (_L row14) (_L row81))) (_B 30 (_B 29 (_L row66) (_L row67)) (_B 31 (_L row83) (_B 32 (_L row104) (_L row105)))))))
def u3hi63_0Native (x:Point):Prop:=present (ctx x) u3hi63_0NativeRows
private def u3hi63_0UnpaidRows:=(_B 40 (_B 36 (_B 34 (_L pay_MuTail72_1) (_B 35 (_L pay_TailFinish65) (_L pay_TwinPayment64))) (_B 38 (_B 37 (_L pay_63) (_L pay_clip_uAQF_0_1)) (_B 39 (_L pay_clip_u3lo63_0_1) (_L pay_global_0_1)))) (_B 43 (_B 41 (_L pay_tier_0_80_120_6) (_B 42 (_L pay_fit_u3hi63_0_0_2_local) (_L pay_fit_uAQF_1_1_2_local))) (_B 45 (_B 44 (_L pay_fit_uAQF_1_1_2) (_L pay_fit_uAQF_1_1_25_local)) (_B 46 (_L pay_fit_uAQF_1_1_25) (_L pay_j_uAQF_0_1)))))
def u3hi63_0Unpaid (x:Point):Prop:=present (ctx x) u3hi63_0UnpaidRows
private def u3hi63_0Proof:UProof:=(_J 17 (_V 15 0xcc6fb17805b00a600a878656ec39d2fcba930d5166c27b78039605eddb4f001654d614e98048d034abe379a1630279938835058a01b18bc36416183460339ad058509cd4eaf1a161006c62f0d90583935134001208cb47f8bd00581) (_J 17 (_J 40 (_V 18 0x2e18fb283fa5c1022a00c5c7d9616a06a7058b195924d81a8d95dbd953864ca8a089ec4ec1cc18ca7091e740923b82d314aaebc1c99c03624d966c6992cd80265595dbd953864ca8a088f0257bad698759e54e026380b213840106b10ca3898c0b6e247b4c060209bc26280d2b0714bba43d48e4989017a75c743fa51054c26182db891ed30180826f098508a5d66b47eb3dd72e261005e9d71d0fe9441530983033986ae467e83fbb02608c5c58a761350451120981) (_J 40 (_V 18 0x833db71012a023d3803a601d07869dea01a82fef0a5c58059eb331b82f1274086b7102a3e469c0622d0e40cc01a56fef0a5c58058fe0094f567016340be0c9ff94e868c0a66b6ccda641a280be130daaf1c6890158638dfa541a18299adb336990685076e844cf52a1a1005618e37e95068303d245597c201a08c8bda9d59b80681) (_J 40 (_V 18 0x833db71012a023d3803a601d07869dea01a82fef0a5c58059eb331b82f1274086b7102a3e469c06224da655b01a56fef0a5c58058fe0094f567016340be0c9ff94e868c0a66b6ccda641a280be130daaf1c6890158638dfa541a18299adb336990685076e844cf52a1a1005618e37e95068303d245597c201a08c8bda9d59b80681) (_J 16 (_J 41 (_V 10 0xb95d9b5c05a9e52182de9248126e37a52c399db290a580416f4924058d82de9248123013168e3d1c58208bd03436016060b7a4920480) (_J 41 (_V 15 0x19257f02ef05a906dc0a842e181a034c59b0f350160e6166823d8cde049914376d6e3816601a4230396079a80b07316443cd4058398590170c0d01a616340fae17418058c0f350160e6162c79a80b07305880f350160e616180fae174180580) (_J 41 (_V 17 0x8abde87d90c06a9438c300e884e29378fd42069f05d271c8ed1674492fd3155c2469c133f65d641301a5424f9911e091869304df52b084941a489c526f1fa840690060f9db2f7801a308b7a19d0a08068b17e9c42b5f371a2493e644782460686138a4de3f5081a1538bdb89635c868428029462be201a0806a3b42f7041c0781) (_J 41 (_J 43 (_J 45 (_V 17 0x5bd5f3e6e2f08a408ad011b6a6f3554801e941ba4fd67bd3ce07a40289b79075bc120d4c282a7f06563e85a48da60489d023f03b875274c6c080f2a721f3fce238556eae6009950125dad43a04325ac06b2a4c144dbc83ade0906a6140a90ae873d178596b9eb1a2630106d9e0392a5baedac20a8b033c7898dd12f450df312a24125dad43a04325ac06b0a860289b79075bc120d4c282a142790b083d14f6f3a8feca84012592a04eba20619b802a08b2ff336ab8c5d6281220a81) (_J 45 (_J 46 (_V 17 0x33441b824005ae0b3966ed4531f01ea45c2d0bc04a605c0d984fde1c81e7c06db5a012e9469d0517817f8dde2b1e704bf645971fd640795029a2467f2d3771e4c2e06cc27ef0e40790018ba3c94432c21e30253dc0d66b60a078b075611a2968e151e2429a2467f2d377078605c0d984fde1c81e1459b0d24d75dd1c784021397129b501a099ce80bdc93bd40781) (_J 46 (_V 17 0x33441b824005ae0b3966ed4531f01ea45c2d0bc04a605c0d984fde1c81e7c06db5a012e9469d0517817f8dde2b1e704bf3115567b240795029a2467f2d3771e4c2e06cc27ef0e40790018ba3c94432c21e30253dc0d66b60a078b075611a2968e151e2429a2467f2d377078605c0d984fde1c81e1459b0d24d75dd1c784021397129b501a099ce80bdc93bd40781) (_V 17 0x2f3c6990390c06ae08e4de852607711022b41b79255cccf1807a4026a773e82fd57a73fb82a7ee117697d20963b2c89d02235b40d1f65c4416652a71653c862f9ae42a3dc09950117b86f483c1dcfc1592a4c1353b9f417eabd39fdc0a90a6222d46b3d842bc9e26300fa353f4ef98fcbe2d60a8b03149f2e60d4b407295b2a24117b86f483c1dcfc1590a86026a773e82fd57a73fb82a1425a98070d7b9404b3224a840105922e64d3807421402a08a9b0a5d7e92f3f5adf40a81))) (_V 16 0x777e0a0eb6a1e4cc3ab04a4e47e73801aa497fd4a62b6a069f0b52456bf1167486839e01527c69c112f7c2e0d3b1a4d2ffa94c56d406900a34f8fcea7a1a30f5f4f0fc3a2068b30738fce3ea11a2512f7c2e0d3b068625ff5298ada81a16505afb787f2c6840704ec77068a1a080a1ad8491f3268781))) (_J 43 (_J 45 (_V 17 0x5bd5f3e6e2f08a408ad011b6a6f3554801e941ba4fd67bd3ce07a40289b79075bc120d4c282a7f06563e85a48da60489d023f03b875274c6c080f2a721f3fce238556eae6009950125dad43a04325ac06b2a4c144dbc83ade0906a6140a90ae873d178596b9eb1a2630106d9e0392a5baedac20a8b033c7898dd12f450df312a24125dad43a04325ac06b0a860289b79075bc120d4c282a142790b083d14f6f3a8feca84012592a04eba20619b802a08b2ff336ab8c5d6281220a81) (_J 45 (_J 46 (_V 17 0xa40d24d4005ae023eae2f743d301ea4126f68c04a63839e209b1241a7d5f12003c8459d0104b37fe92c6f1e700f31411e3991407950e0e78826c491a4dc1cf104d8920690013d78c736b95e1e30129ee06b35b05078a01779d208482d11e24e0e78826c49068604dff1fcd71d381e1410137a04c567647846a516a1f1016085294cf2c1d8c40781) (_J 46 (_V 17 0x33441b824005ae0b3966ed4531f01ea45c2d0bc04a605c0d984fde1c81e7c06db5a012e9469d0517817f8dde2b1e704bf3115567b240795029a2467f2d3771e4c2e06cc27ef0e40790018ba3c94432c21e30253dc0d66b60a078b075611a2968e151e2429a2467f2d377078605c0d984fde1c81e1459b0d24d75dd1c784021397129b501a099ce80bdc93bd40781) (_V 17 0x2f3c6990390c06ae08e4de852607711022b41b79255cccf1807a4026a773e82fd57a73fb82a7ee117697d20963b2c89d02235b40d1f65c4416652a71653c862f9ae42a3dc09950117b86f483c1dcfc1592a4c1353b9f417eabd39fdc0a90a6222d46b3d842bc9e26300fa353f4ef98fcbe2d60a8b03149f2e60d4b407295b2a24117b86f483c1dcfc1590a86026a773e82fd57a73fb82a1425a98070d7b9404b3224a840105922e64d3807421402a08a9b0a5d7e92f3f5adf40a81))) (_V 16 0x777e0a012b42a1e4cc04ab4a4e56bf01501aa4097fd4a0b835e079fb5245657231674086839db425e3479c0112f7c24312211e4c12ffa941706bc0790a34f8f70f58e1a300f5f4f06f1d86078b030738fb2726331e24112f7c24312210786025ff5282e0d781e142505afa24a5b44784704ec93715801a08a1ad84456d2400781))) (_V 16 0x44e580eac7cfaa5e2005a9015f282f5cb81a7da282d7ac49d0136c83111451a70696e32a04969ed25a8bb9164c0af9417ae5c06905e541735de163008e109d6916068b01bfc4f5d67b1a2409ed25a8bb90686015f282f5cb81a1415625247e3a4684439cbb868816085d78272e2a00681))) (_J 41 (_J 46 (_V 17 0x76635b782656807ae161af3197334701ea4173ed1f60c806a501a59feea5c8b82848267df67eba3784e8d479d017525c86e05a7309b26700fdfb67eb3c4a4be00995beb1645e2b49c1a7224c0d2cff752e45c142409907141f6925041ad6222300aa92d16972376f2a098b02199fe9169b3ecfa526240beb1645e2b49c1a7098601a59feea5c8b82848261419acdeda9a9deb19dc98401599e1539e67d144026087e60634a850e117900981) (_J 46 (_V 17 0x76635b782656807ae161af3197334701ea4173ed1f60c806a501a59feea5c8b82848267df67eba3784e8d479d017525c86e05a7309b26700fdf401b584c7e6780995beb1645e2b49c1a7224c0d2cff752e45c142409907141f6925041ad6222300aa92d16972376f2a098b02199fe9169b3ecfa526240beb1645e2b49c1a7098601a59feea5c8b82848261419acdeda9a9deb19dc98401599e1539e67d144026087e60634a850e117900981) (_J 42 (_V 6 0x7eb5800ea811e42a920700a6452e24839792279e0e0a489e78381) (_J 42 (_V 15 0xd05484e0476a87aa1310955d6f16a44863403a22236b88fbe641a6ce874d4f154a069a2bc6b316b616653c1f94b86db86971d0e9a9e2a941a44e874d4f154a0690446d711f7cc81a3414a077c64f4068c3a1d353c55281a2dd0e9a9e2a9406883a1d353c55281a1814a077c64f40680) (_J 42 (_V 17 0x8abde87d90c06aa438c300e884e29378fd42069f05d271c8ed1674492fd3155c2469c133f65d641301a5424f9911e091869304df52b084941a489c526f1fa840690060f9db2f7801a308b7a19d0a08068b17e9c42b5f371a2493e644782460686138a4de3f5081a1538bdb89635c868428029462be201a0806a3b42f7041c0781) (_J 42 (_J 43 (_J 45 (_V 17 0x179e33ef1c6006ae08e4de852607711022b40dbd65a026d2e07a401354cbc91c7125c8a082a7d70a01a6bf373cc3489d0111bcc5f931544c89432a70b29e3caeab87622e009958be3f53a1109cb57ef264c09aa65e48e3892e45040a905315af8e2192665352263007d218c2b3e8a686ada0a8b018a6569ea77ed9594fd2a2408be3f53a1109cb57ef0a8601354cbc91c7125c8a082a1412d5cb066873121678fca8482cbd903583984e880260854dcdce74c73f0abe220a81) (_J 45 (_V 17 0x2f3c6990390c06ae08e4de852607711022b41b79255cccf1807a4026a773e82fd57a73fb82a7ee117697d20963b2c89d02235b40d1f65c4416652a71653c862f9ae42a3dc09950117b86f483c1dcfc1592a4c1353b9f417eabd39fdc0a90a6222d46b3d842bc9e26300fa353f4ef98fcbe2d60a8b03149f2e60d4b407295b2a24117b86f483c1dcfc1590a86026a773e82fd57a73fb82a1425a98070d7b9404b3224a840105922e64d3807421402a08a9b0a5d7e92f3f5adf40a81) (_V 16 0x777e0a0eb6a1e4cc3ab04a4e47e73801aa897fd4a62b6a069f0b52456bf1167486839e01527c69c112f7c2e0d3b1a4d2ffa94c56d406900a34f8fcea7a1a30f5f4f0fc3a2068b30738fce3ea11a2512f7c2e0d3b068625ff5298ada81a16505afb787f2c6840704ec77068a1a080a1ad8491f3268781))) (_J 43 (_J 45 (_V 17 0x179e33ef1c6006ae08e4de852607711022b40dbd65a026d2e07a401354cbc91c7125c8a082a7d70a01a6bf373cc3489d0111bcc5f931544c89432a70b29e3caeab87622e009958be3f53a1109cb57ef264c09aa65e48e3892e45040a905315af8e2192665352263007d218c2b3e8a686ada0a8b018a6569ea77ed9594fd2a2408be3f53a1109cb57ef0a8601354cbc91c7125c8a082a1412d5cb066873121678fca8482cbd903583984e880260854dcdce74c73f0abe220a81) (_J 45 (_V 17 0x2f3c6990390c06ae08e4de852607711022b41b79255cccf1807a4026a773e82fd57a73fb82a7ee117697d20963b2c89d02235b40d1f65c4416652a71653c862f9ae42a3dc09950117b86f483c1dcfc1592a4c1353b9f417eabd39fdc0a90a6222d46b3d842bc9e26300fa353f4ef98fcbe2d60a8b03149f2e60d4b407295b2a24117b86f483c1dcfc1590a86026a773e82fd57a73fb82a1425a98070d7b9404b3224a840105922e64d3807421402a08a9b0a5d7e92f3f5adf40a81) (_V 16 0x777e0a012b42a1e4cc04ab4a4e56bf01501aa8097fd4a0b835e079fb5245657231674086839db425e3479c0112f7c24312211e4c12ffa941706bc0790a34f8f70f58e1a300f5f4f06f1d86078b030738fb2726331e24112f7c24312210786025ff5282e0d781e142505afa24a5b44784704ec93715801a08a1ad84456d2400781))) (_V 16 0x44e580eac7cfaa5e2005aa015f282f5cb81a7da282d7ac49d0136c83111451a70696e32a04969ed25a8bb9164c0af9417ae5c06905e541735de163008e109d6916068b01bfc4f5d67b1a2409ed25a8bb90686015f282f5cb81a1415625247e3a4684439cbb868816085d78272e2a00681))) (_J 42 (_J 45 (_V 17 0x179e33ef1c6006ae08e4de852607711022b40dbd65a026d2e07a401354cbc91c7125c8a082a7d70a01a6bf373cc3489d0111bcc5f931544c89432a70b29e3caeab87622e009958be3f53a1109cb57ef264c09aa65e48e3892e45040a905315af8e2192665352263007d218c2b3e8a686ada0a8b018a6569ea77ed9594fd2a2408be3f53a1109cb57ef0a8601354cbc91c7125c8a082a1412d5cb066873121678fca8482cbd903583984e880260854dcdce74c73f0abe220a81) (_J 45 (_V 17 0x2f3c6990390c06ae08e4de852607711022b41b79255cccf1807a4026a773e82fd57a73fb82a7ee117697d20963b2c89d02235b40d1f65c4416652a71653c862f9ae42a3dc09950117b86f483c1dcfc1592a4c1353b9f417eabd39fdc0a90a6222d46b3d842bc9e26300fa353f4ef98fcbe2d60a8b03149f2e60d4b407295b2a24117b86f483c1dcfc1590a86026a773e82fd57a73fb82a1425a98070d7b9404b3224a840105922e64d3807421402a08a9b0a5d7e92f3f5adf40a81) (_V 17 0x129395afc05406ae083df19bd715401eb40e23d43522a6e5c08aa02b93dbd5bdb00e71ba82a7f3ef9f815c1cabac489d02691310cc826c2d5ddf2a708c7d8c0d2425528040995013b595c7f0e7e15937b2a4c15c9edeaded80738dd40a90bb4b57374dc764b1fa263011a13da502f7bb799220a8b03791200daecd34525612a2413b595c7f0e7e15937b0a8602b93dbd5bdb00e71ba82a142a758fb677cab065c82ca84b4b0fb0b558acd90002608bb47b820eb597094ee40a81))) (_J 42 (_J 44 (_V 6 0x7678200eb011e42aa1e540a644d929839788a17e0e0a2285f8381) (_J 44 (_V 15 0xc2d566f3319a87ac1310955d6f16a843bfc03a22005742e770c1a6cd98f731d70e069a28f8904cf2166527ddaa45dd686971b31ee63ae1c1a44d98f731d70e0690400ae85cee181a34134e172b23c068c3663dcc75c381a2db31ee63ae1c06883663dcc75c381a18134e172b23c0680) (_J 44 (_V 17 0x8abde87d90c06ac438c300e884e29378fd42069f05d271c8ed1674492fd3155c2469c133f65d641301a5424f9911e091869304df52b084941a489c526f1fa840690060f9db2f7801a308b7a19d0a08068b17e9c42b5f371a2493e644782460686138a4de3f5081a1538bdb89635c868428029462be201a0806a3b42f7041c0781) (_J 44 (_J 45 (_V 17 0x179e33ef1c6006ae08e4de852607711022b40dbd65a026d2e07a401354cbc91c7125c8a082a7d70a01a6bf373cc3489d0111bcc5f931544c89432a70b29e3caeab87622e009958be3f53a1109cb57ef264c09aa65e48e3892e45040a905315af8e2192665352263007d218c2b3e8a686ada0a8b018a6569ea77ed9594fd2a2408be3f53a1109cb57ef0a8601354cbc91c7125c8a082a1412d5cb066873121678fca8482cbd903583984e880260854dcdce74c73f0abe220a81) (_J 45 (_V 17 0x2f3c6990390c06ae08e4de852607711022b41b79255cccf1807a4026a773e82fd57a73fb82a7ee117697d20963b2c89d02235b40d1f65c4416652a71653c862f9ae42a3dc09950117b86f483c1dcfc1592a4c1353b9f417eabd39fdc0a90a6222d46b3d842bc9e26300fa353f4ef98fcbe2d60a8b03149f2e60d4b407295b2a24117b86f483c1dcfc1590a86026a773e82fd57a73fb82a1425a98070d7b9404b3224a840105922e64d3807421402a08a9b0a5d7e92f3f5adf40a81) (_V 16 0x777e0a0eb4129391f9ce006aca879330ea897fd4a62b6a069f0b52456bf1167486839e01527c69c112f7c2e0d3b1a4d2ffa94c56d406900a34f8fcea7a1a30f5f4f0fc3a2068b30738fce3ea11a2512f7c2e0d3b068625ff5298ada81a16505afb787f2c6840704ec77068a1a080a1ad8491f3268781))) (_J 44 (_V 17 0x2f3c6990390c06ae08e4de852607711022b01b79255cccf1807a4026a773e82fd57a73fb82a7ee117697d20963b2c89d02235b40d1f65c4416652a71653c862f9ae42a3dc09950117b86f483c1dcfc1592a4c1353b9f417eabd39fdc0a90a6222d46b3d842bc9e26300fa353f4ef98fcbe2d60a8b03149f2e60d4b407295b2a24117b86f483c1dcfc1590a86026a773e82fd57a73fb82a1425a98070d7b9404b3224a840105922e64d3807421402a08a9b0a5d7e92f3f5adf40a81) (_J 44 (_V 17 0x94ea18b9ae006ae041f3816720c101eb0070a7d540cd169808aa015cb8ec8bbc125e75682a7d9f9c093b4629ea2489d0134a0976278e1dc53872a7046635e15a3dbec76009959db876e73e7a019ac3264c0ae5c7645de092f3ab40a905dacab47dc1d3f45ea263008d1477889eead3fad20a8b01bcaa3958f64a1c0db92a2409db876e73e7a019ac30a86015cb8ec8bbc125e75682a14153c5e065a552ca9ab4ca845a480669d958e5b52026085daa2f69d7a3aff6fc40a81) (_V 17 0x179e33ef1c6006ae08e4de852607711022b00dbd65a026d2e07a401354cbc91c7125c8a082a7d70a01a6bf373cc3489d0111bcc5f931544c89432a70b29e3caeab87622e009958be3f53a1109cb57ef264c09aa65e48e3892e45040a905315af8e2192665352263007d218c2b3e8a686ada0a8b018a6569ea77ed9594fd2a2408be3f53a1109cb57ef0a8601354cbc91c7125c8a082a1412d5cb066873121678fca8482cbd903583984e880260854dcdce74c73f0abe220a81))))))) (_V 17 0xe493326c3e006ae08d27da2f504601ea80a2452d67b6919008a902e3bb12c74b8169bf282a7f719da4eb9d34b18489d028eadc192332a77c32f2a706c0aaddf6ebe08c600995014e90f98936b558c40b2a4c171dd8963a5c0b4df940a90c6b53b4581552d35da263012b4469aec7a9fca8820a8b03af3ff958d9c509fc112a2414e90f98936b558c40b0a8602e3bb12c74b8169bf282a142d0bf2a9092486a7966ca84b682c45ed19fac85002608c6561ecd353a84dd2500a81))))))))) (_J 41 (_J 45 (_V 17 0x5bd5f3e6e2f08a408ad011b6a6f3554801e941ba4fd67bd3ce07a40289b79075bc120d4c282a7f06563e85a48da60489d023f03b875274c6c080f2a721f3fce238556eae6009950125dad43a04325ac06b2a4c144dbc83ade0906a6140a90ae873d178596b9eb1a2630106d9e0392a5baedac20a8b033c7898dd12f450df312a24125dad43a04325ac06b0a860289b79075bc120d4c282a142790b083d14f6f3a8feca84012592a04eba20619b802a08b2ff336ab8c5d6281220a81) (_J 45 (_J 46 (_V 17 0x202749b9adb206ae5fc7b2935f881ab45cb1ab30c05a6014077ed20c783dc227c07d0f94bb9f07c79d05cde701bf8fdc5122703ff97cd52e14fbe0895501dfb4831e0f71e4c0a03bf69063c1ee08900711796ffaa4f82222306a2178f838b553b088a085cdcd78174046f22240501dfb4831e0f708861bc8d62b2ef4d8c822145ba0ba68b6b41d9c88405ea1e3041b307702209fd3c6e35822b4440881) (_J 46 (_V 17 0xa0c470a0647a07ae01dee67ce0dda81eb5cf7857f3c05a620cab5dfb212e838227c2714de7aa1b26c79d1d058308bdcf4d9522713fd563e2dc62a3c08950ed4c50770100f49224d0655aefd909741c089008cf00f1d70b83be2230d442f1f0716aa76088b29d050358744162b2224ed4c50770100f49088620cab5dfb212e8382215ff346087addf3de48841d9296f1487f2530220809f22e270b8ad85540981) (_V 17 0x2f3c6990390c06ae08e4de852607711022b41b79255cccf1807a4026a773e82fd57a73fb82a7ee117697d20963b2c89d02235b40d1f65c4416652a71653c862f9ae42a3dc09950117b86f483c1dcfc1592a4c1353b9f417eabd39fdc0a90a6222d46b3d842bc9e26300fa353f4ef98fcbe2d60a8b03149f2e60d4b407295b2a24117b86f483c1dcfc1590a86026a773e82fd57a73fb82a1425a98070d7b9404b3224a840105922e64d3807421402a08a9b0a5d7e92f3f5adf40a81))) (_V 17 0x2f5789b0e484807ad0611bef10efce1a022a67b22c9b362806a503f888309e271ce115d82a7c04bb825f20996696fc99d0383a7796f48080cbcb12a71305b1f716acd36f38099501cbc22000056a14ff552a4c1fc44184f138e708aec0a9001111015a40c2cd2a1662a3019b4027b0f745b973be0a8b051034d2fbce01e4ec0f2a241cbc22000056a14ff550a8603f888309e271ce115d82a143de71bebe9035a85bf14a8401148828b72848b9f7602a09118ad5352ca2e5f18680a81))) (_V 16 0x1b8f00ea46b6502e09059f29e8fae11275f23604a77c59c064702b012581ad940b82459335b2817048164008cffb018058d98b2bada0e163008e43db9dc5068ab34b99b56116246b6502e0905860253e8af2f381a1407a8c8965da468425a4979360160825d6d553c900681))))))) (_J 16 (_V 16 0x7c800a842a4c131049d20c62adfa81671dc9a00396472647b40016541dccea02e459315f1dbd6ac16400a08faf20058d1fa5dc6f001630ee6750172058b43b9dcc7c416287733a80b9058643b9dcc7c416161079462cac58406e7ce7000160809875fa8dc00681) (_V 17 0x436f345c1646b20259c00e84cc6fb17849d9e6879e3ac167008ff93004960157e3afe6001a542d26932fd859439a4c14a6b164debfdcc536c5900c202f39c0163509b43d488858c01ef02f8b73a1a2d257abcb6fc587014684fdef571a1809a3c039118c684216065c80016082e0e4e5ad200681)))))) (_V 15 0xcc6fb17805af0a600a878656ec39d2fcba930d5166c27b78039605eddb4f001654d614e98048d034abe379a1630279938835058a01b18bc36416183460339ad058509cd4eaf1a161006c62f0d90583935134001208cb47f8bd00581)))
theorem u3hi63_0 (x:Point) (native:u3hi63_0Native x) (unpaid:u3hi63_0Unpaid x):False:=
 _go 100 (ctx x) (_B 33 u3hi63_0NativeRows (_B 47 u3hi63_0UnpaidRows (_B 49 (_B 48 (_L _0) (_L _0)) (_B 50 (_L _0) (_L _0))))) u3hi63_0Proof 47 ⟨native,unpaid,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩ (by decide +kernel)
private def uAE4_0NativeRows:=(_B 9 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row46) (_L row17))) (_B 6 (_B 5 (_L row3) (_L row4)) (_B 7 (_L row6) (_B 8 (_L row18) (_L row113))))) (_B 13 (_B 11 (_B 10 (_L row20) (_L row10)) (_B 12 (_L row12) (_L row47))) (_B 15 (_B 14 (_L row48) (_L row83)) (_B 16 (_L row105) (_B 17 (_L row114) (_L row115))))))
def uAE4_0Native (x:Point):Prop:=present (ctx x) uAE4_0NativeRows
private def uAE4_0SitesRows:=(_L row117)
def uAE4_0Sites (x:Point):Prop:=present (ctx x) uAE4_0SitesRows
private def uAE4_0UnpaidRows:=(_B 20 (_L pay_CrossEven73) (_B 21 (_L pay_CrossPlan432) (_L pay_global_0_1)))
def uAE4_0Unpaid (x:Point):Prop:=present (ctx x) uAE4_0UnpaidRows
private def uAE4_0Proof:UProof:=(_V 22 0x166857fc942b6c40225415ac90fc604ee07980994012a529e490ddf7640264c182da6ecaf2a99986fd500b92057a57d19fafa6cc89564200324424447a6306bfe664a7bf80b9001d898ce903fece004c5c02e3c4888f4c60d7fccc94f7f00b8e468526dcfee6eaa7462d402e3431a6e817222a0504d214b0b8cacc247696b351d8837802a2da793e664ce6843ef4e41b4b8a01230dcd85dffcbb2c906068322408acc013584b5912aae6fa60c8802bcb6eb9902d4a24101eecc321ed75bfe5b35be353ca28ea0b8609eba371818276878d30c16832140b3b64a32a18d255cd573a30c840a1561191b2ac29f5360f767320c21103e2c72d0390e7789fed0c8211cdc6e8bb2304a6677f7c003204c2f2ec0ad94eca7791083e80c80)
theorem uAE4_0 (x:Point) (native:uAE4_0Native x) (sites:uAE4_0Sites x) (unpaid:uAE4_0Unpaid x):False:=
 _go 115 (ctx x) (_B 18 uAE4_0NativeRows (_B 19 uAE4_0SitesRows uAE4_0UnpaidRows)) uAE4_0Proof 22 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uACp_1NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 5 (_B 4 (_L row3) (_L row4)) (_B 6 (_L row18) (_L row7)))) (_B 10 (_B 8 (_L row19) (_B 9 (_L row10) (_L row103))) (_B 12 (_B 11 (_L row12) (_L row41)) (_B 13 (_L row42) (_L row118)))))
def uACp_1Native (x:Point):Prop:=present (ctx x) uACp_1NativeRows
private def uACp_1SitesRows:=(_B 15 (_L row119) (_B 16 (_L row120) (_L row121)))
def uACp_1Sites (x:Point):Prop:=present (ctx x) uACp_1SitesRows
private def uACp_1UnpaidRows:=(_B 18 (_L pay_P6Cross74x2) (_L pay_41))
def uACp_1Unpaid (x:Point):Prop:=present (ctx x) uACp_1UnpaidRows
private def uACp_1Proof:UProof:=(_V 19 0xd2ce4866bbc33c00892373c3b2ee8b51aae7026458c9ca06dfb473f322ea9e0b9013bf5b408ddec4d52ede502e3e77eb6811bbd89aa5dbca00b8e02b94f574eece8882234592bfc2e456184abaadb8e64c8c164aff0b9158612aeab6e399322c1983c47097cb983967c2dc40c8a0231b5c8745b6aeb26c0473632250a487713818662fe54eb14b8802e75910b4df0bcc21f19754321c22a6c91e1055361dc3aaaf28c8606fd6421f35eabb34a78eeb832153a27b5341e363200641b79c0c84074c618ef59626c69f3467f8320d5d031e489e5af44914ffcdecc8208165b4d2a2f59d5442fed103204061bf98832f646cf1f4d0f95c0d80)
theorem uACp_1 (x:Point) (native:uACp_1Native x) (sites:uACp_1Sites x) (unpaid:uACp_1Unpaid x):False:=
 _go 118 (ctx x) (_B 14 uACp_1NativeRows (_B 17 uACp_1SitesRows uACp_1UnpaidRows)) uACp_1Proof 19 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uAQK_1NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 5 (_B 4 (_L row3) (_L row4)) (_B 6 (_L row6) (_L row18)))) (_B 10 (_B 8 (_L row7) (_B 9 (_L row10) (_L row12))) (_B 12 (_B 11 (_L row41) (_L row42)) (_B 13 (_L row122) (_L row123)))))
def uAQK_1Native (x:Point):Prop:=present (ctx x) uAQK_1NativeRows
private def uAQK_1SitesRows:=(_L row124)
def uAQK_1Sites (x:Point):Prop:=present (ctx x) uAQK_1SitesRows
private def uAQK_1UnpaidRows:=(_B 16 (_L pay_41) (_L pay_63))
def uAQK_1Unpaid (x:Point):Prop:=present (ctx x) uAQK_1UnpaidRows
private def uAQK_1Proof:UProof:=(_V 17 0x6f69a865b459094795dcd2e163c0abc978595c4580088e3cd6664de9c87520223419dfc460e5718078c5fbb52c010869320222d7eed4b00421a4c8088a02385a4eb0a17c1e242c3b85177ba65c00888954d707ce1152d20221cf57bec6e5555d080886257bae9c88fa98c02217aec8aa5e72ce09008843d5efb1b95557420220c0528f726133b16ed8098282b71e747b89879e220417e603271422669a3c980)
theorem uAQK_1 (x:Point) (native:uAQK_1Native x) (sites:uAQK_1Sites x) (unpaid:uAQK_1Unpaid x):False:=
 _go 88 (ctx x) (_B 14 uAQK_1NativeRows (_B 15 uAQK_1SitesRows uAQK_1UnpaidRows)) uAQK_1Proof 17 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def hPayYes73_1NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 5 (_B 4 (_L row17) (_L row3)) (_B 6 (_L row4) (_L row6)))) (_B 11 (_B 9 (_B 8 (_L row18) (_L row7)) (_B 10 (_L row19) (_L row12))) (_B 13 (_B 12 (_L row41) (_L row42)) (_B 14 (_L row125) (_L row123)))))
def hPayYes73_1Native (x:Point):Prop:=present (ctx x) hPayYes73_1NativeRows
private def hPayYes73_1SitesRows:=(_L row126)
def hPayYes73_1Sites (x:Point):Prop:=present (ctx x) hPayYes73_1SitesRows
private def hPayYes73_1UnpaidRows:=(_L pay_41)
def hPayYes73_1Unpaid (x:Point):Prop:=present (ctx x) hPayYes73_1UnpaidRows
private def hPayYes73_1Proof:UProof:=(_V 17 0xc8100410b4dd123c245eb32048e01ec861c123475acd46448c1d6b3519122c09ff6038a0c8167b61224245eb320488e79d7789121c0458654d20586012a75434a161732b888044840115f27a05160fbe7b6460482ef8c699012041b8eff08a0580)
theorem hPayYes73_1 (x:Point) (native:hPayYes73_1Native x) (sites:hPayYes73_1Sites x) (unpaid:hPayYes73_1Unpaid x):False:=
 _go 56 (ctx x) (_B 15 hPayYes73_1NativeRows (_B 16 hPayYes73_1SitesRows hPayYes73_1UnpaidRows)) hPayYes73_1Proof 17 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uAQG_0NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row46) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row6)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row19) (_L row10))) (_B 11 (_B 10 (_L row54) (_L row127)) (_B 12 (_L row128) (_L row115)))))
def uAQG_0Native (x:Point):Prop:=present (ctx x) uAQG_0NativeRows
private def uAQG_0SitesRows:=(_L row129)
def uAQG_0Sites (x:Point):Prop:=present (ctx x) uAQG_0SitesRows
private def uAQG_0UnpaidRows:=(_B 15 (_L pay_CrossEighth64_1) (_B 16 (_L pay_63) (_L pay_clip_uAQF_0_1)))
def uAQG_0Unpaid (x:Point):Prop:=present (ctx x) uAQG_0UnpaidRows
private def uAQG_0Proof:UProof:=(_V 17 0x1cee33537124240790eaa15dd490a6bff8223c28d751d69229e6e088e1e65dd5d1be01aa297092a345764dc6bb0244c937239e0b8c5d2a1bdc5997f375c0fc2a2c2f6c39867b133f53032588b8a04aab0d62bfb2388642e282e240aec9b8d760489926e473cb884eea79e59083d79ac068032e1e672db1930d4faeafa30350b860df1015813817f615c9e042e1789dbc65d67dead62674960b8499cb6c64c353ebabe8c0d42e0d77fc0adb05601345a555e8b82d78a5609e3f321c62b8b1c2e0524908dc53e8f6a230a1b40b80)
theorem uAQG_0 (x:Point) (native:uAQG_0Native x) (sites:uAQG_0Sites x) (unpaid:uAQG_0Unpaid x):False:=
 _go 112 (ctx x) (_B 13 uAQG_0NativeRows (_B 14 uAQG_0SitesRows uAQG_0UnpaidRows)) uAQG_0Proof 17 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uAQG_1NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row46) (_L row17))) (_B 5 (_B 4 (_L row3) (_L row4)) (_B 6 (_L row18) (_L row19)))) (_B 11 (_B 9 (_B 8 (_L row103) (_L row54)) (_B 10 (_L row12) (_L row41))) (_B 13 (_B 12 (_L row42) (_L row127)) (_B 14 (_L row128) (_L row115)))))
def uAQG_1Native (x:Point):Prop:=present (ctx x) uAQG_1NativeRows
private def uAQG_1SitesRows:=(_L row129)
def uAQG_1Sites (x:Point):Prop:=present (ctx x) uAQG_1SitesRows
private def uAQG_1UnpaidRows:=(_B 17 (_L pay_MuTail72_1) (_L pay_63))
def uAQG_1Unpaid (x:Point):Prop:=present (ctx x) uAQG_1UnpaidRows
private def uAQG_1Proof:UProof:=(_V 18 0x1d452dc3e8164468981b9f8059007edc02c85e3001e3c043e9c1e8504623888e13cd582b2a22421e340a02495c9d66bc9088c0256a687d6ed04e9222c095a9a1f5bb413a488a7b203ffe80f01a243bc6118cfc7aac008885a8d028b15b2da1e1c4239928da5e36e0088621ceedd1f92612122214cb957d15b271378088421ceedd1f9261212220c5bf5f5177b2163c888228e9cf0f987cc94822043c1afdb3b9c9b960880)
theorem uAQG_1 (x:Point) (native:uAQG_1Native x) (sites:uAQG_1Sites x) (unpaid:uAQG_1Unpaid x):False:=
 _go 86 (ctx x) (_B 15 uAQG_1NativeRows (_B 16 uAQG_1SitesRows uAQG_1UnpaidRows)) uAQG_1Proof 18 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uACp_0NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row2))) (_B 5 (_B 4 (_L row46) (_L row17)) (_B 6 (_L row3) (_L row4)))) (_B 10 (_B 8 (_L row6) (_B 9 (_L row18) (_L row113))) (_B 12 (_B 11 (_L row20) (_L row10)) (_B 13 (_L row12) (_L row115)))))
def uACp_0Native (x:Point):Prop:=present (ctx x) uACp_0NativeRows
private def uACp_0SitesRows:=(_L row130)
def uACp_0Sites (x:Point):Prop:=present (ctx x) uACp_0SitesRows
private def uACp_0UnpaidRows:=(_L pay_41)
def uACp_0Unpaid (x:Point):Prop:=present (ctx x) uACp_0UnpaidRows
private def uACp_0Proof:UProof:=(_V 16 0x43c11170038ec042c00e340ccc28c17a6b00e2d38800038a030d400e24641900388f7cd800e1c071868004861906400e16fa544038401677f40120c70245c38201a8d3ea1204251f37d4480)
theorem uACp_0 (x:Point) (native:uACp_0Native x) (sites:uACp_0Sites x) (unpaid:uACp_0Unpaid x):False:=
 _go 48 (ctx x) (_B 14 uACp_0NativeRows (_B 15 uACp_0SitesRows uACp_0UnpaidRows)) uACp_0Proof 16 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uAQK_0_h64NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row46) (_L row17))) (_B 4 (_L row3) (_B 5 (_L row4) (_L row6)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row113) (_L row20))) (_B 10 (_L row10) (_B 11 (_L row12) (_L row115)))))
def uAQK_0_h64Native (x:Point):Prop:=present (ctx x) uAQK_0_h64NativeRows
private def uAQK_0_h64SitesRows:=(_B 13 (_L row131) (_B 14 (_L row132) (_L row133)))
def uAQK_0_h64Sites (x:Point):Prop:=present (ctx x) uAQK_0_h64SitesRows
private def uAQK_0_h64UnpaidRows:=(_L pay_41)
def uAQK_0_h64Unpaid (x:Point):Prop:=present (ctx x) uAQK_0_h64UnpaidRows
private def uAQK_0_h64Proof:UProof:=(_V 16 0x1f41d120123ce496bf7d23c068e15194694df701a34251b90229e9068c231fd9ec5bfb101e2d8ffe40258058a025634b5b207df1e2412d202b90c31e0788106e343ecbbc181e1c5abcf729efe85078605b8557da3b3881e14a9b63dfd88dde078416af3dca7bfa141e0c9c2abb0968c4b47822114bca89a17fc1e040412225d0c16e880880)
theorem uAQK_0_h64 (x:Point) (native:uAQK_0_h64Native x) (sites:uAQK_0_h64Sites x) (unpaid:uAQK_0_h64Unpaid x):False:=
 _go 77 (ctx x) (_B 12 uAQK_0_h64NativeRows (_B 15 uAQK_0_h64SitesRows uAQK_0_h64UnpaidRows)) uAQK_0_h64Proof 16 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uAQK_0_h128NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row17))) (_B 5 (_B 4 (_L row3) (_L row4)) (_B 6 (_L row6) (_L row18)))) (_B 11 (_B 9 (_B 8 (_L row7) (_L row19)) (_B 10 (_L row10) (_L row54))) (_B 13 (_B 12 (_L row12) (_L row83)) (_B 14 (_L row105) (_L row123)))))
def uAQK_0_h128Native (x:Point):Prop:=present (ctx x) uAQK_0_h128NativeRows
private def uAQK_0_h128SitesRows:=(_B 16 (_L row132) (_L row134))
def uAQK_0_h128Sites (x:Point):Prop:=present (ctx x) uAQK_0_h128SitesRows
private def uAQK_0_h128UnpaidRows:=(_B 18 (_L pay_CrossPlus73) (_B 19 (_L pay_41) (_L pay_global_0_1)))
def uAQK_0_h128Unpaid (x:Point):Prop:=present (ctx x) uAQK_0_h128UnpaidRows
private def uAQK_0_h128Proof:UProof:=(_V 20 0x19b88b843a19ec1e4c061c30a41fb5643089282bc430db074ac1e4429a152818ea471e6a4a8a904ab36b601a462e79fa263c0800a1d161908e0697cf74b8e021e7a28905704cd64742a345342a5031d48e3cd4950a8c1b62b011f55984637c262d4d5a193fcb78001a3db0a8a02a04ec660ec77a249ca2a266d5706735a8a6a93e618a8802152aea8b6b873eb8422d2e1c0e7aa4169c97b7ba271e48b8606cf051ec265103c73742a142a04ec660ec77a249ca0a84039ea905a725edee89c7922e0c0c56d5addbd70a65534a48b82086ec37ace81de5e79602a043dfed902b4ab42aec3b320b80)
theorem uAQK_0_h128 (x:Point) (native:uAQK_0_h128Native x) (sites:uAQK_0_h128Sites x) (unpaid:uAQK_0_h128Unpaid x):False:=
 _go 105 (ctx x) (_B 15 uAQK_0_h128NativeRows (_B 17 uAQK_0_h128SitesRows uAQK_0_h128UnpaidRows)) uAQK_0_h128Proof 20 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uAQK_0_h256NativeRows:=(_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 4 (_L row17) (_B 5 (_L row3) (_L row4)))) (_B 9 (_B 7 (_L row6) (_B 8 (_L row18) (_L row19))) (_B 11 (_B 10 (_L row20) (_L row10)) (_B 12 (_L row12) (_L row115)))))
def uAQK_0_h256Native (x:Point):Prop:=present (ctx x) uAQK_0_h256NativeRows
private def uAQK_0_h256SitesRows:=(_B 14 (_L row135) (_L row136))
def uAQK_0_h256Sites (x:Point):Prop:=present (ctx x) uAQK_0_h256SitesRows
private def uAQK_0_h256UnpaidRows:=(_B 16 (_L pay_P6Cross74x2) (_L pay_41))
def uAQK_0_h256Unpaid (x:Point):Prop:=present (ctx x) uAQK_0_h256UnpaidRows
private def uAQK_0_h256Proof:UProof:=(_V 17 0x415948fc4c0690d4e6590978163fe0978095c1174878e1a049bc3fb69951e3603e7ea70133a7c6088c0155bea4b48299a8222c407cfd4e02674f8c88a461b566953d77a6622251e892f68640a8ebc888021f683d1d265b2f7e261c086042e08d631504f8986014bf100f4a99ec9ea2614087da0f474996cbdf898402bcf26d9d1e2e1174260c042dd00e9a9cdde978982024377afa6231d7022043bf1a5944e2a2126c0980)
theorem uAQK_0_h256 (x:Point) (native:uAQK_0_h256Native x) (sites:uAQK_0_h256Sites x) (unpaid:uAQK_0_h256Unpaid x):False:=
 _go 89 (ctx x) (_B 13 uAQK_0_h256NativeRows (_B 15 uAQK_0_h256SitesRows uAQK_0_h256UnpaidRows)) uAQK_0_h256Proof 17 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uAQK_0_h512NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row2))) (_B 5 (_B 4 (_L row46) (_L row17)) (_B 6 (_L row3) (_L row4)))) (_B 10 (_B 8 (_L row6) (_B 9 (_L row18) (_L row7))) (_B 12 (_B 11 (_L row19) (_L row20)) (_B 13 (_L row12) (_L row123)))))
def uAQK_0_h512Native (x:Point):Prop:=present (ctx x) uAQK_0_h512NativeRows
private def uAQK_0_h512SitesRows:=(_L row137)
def uAQK_0_h512Sites (x:Point):Prop:=present (ctx x) uAQK_0_h512SitesRows
private def uAQK_0_h512UnpaidRows:=(_L pay_41)
def uAQK_0_h512Unpaid (x:Point):Prop:=present (ctx x) uAQK_0_h512UnpaidRows
private def uAQK_0_h512Proof:UProof:=(_V 16 0x25f0a3c053724e048e0383a858f016341e57b438cdfe3d390122eafb0476048a0383a858f016240d085eb7c058802e73206b0161c047ce128c0586034217adf016140a58ae7060584011f384a30160d06c2fd24482bbaaf60e042f1c7c22ac580)
theorem uAQK_0_h512 (x:Point) (native:uAQK_0_h512Native x) (sites:uAQK_0_h512Sites x) (unpaid:uAQK_0_h512Unpaid x):False:=
 _go 58 (ctx x) (_B 14 uAQK_0_h512NativeRows (_B 15 uAQK_0_h512SitesRows uAQK_0_h512UnpaidRows)) uAQK_0_h512Proof 16 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def hPayYes73_0NativeRows:=(_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 5 (_B 4 (_L row17) (_L row3)) (_B 6 (_L row4) (_L row6)))) (_B 10 (_B 8 (_L row18) (_B 9 (_L row7) (_L row19))) (_B 12 (_B 11 (_L row20) (_L row12)) (_B 13 (_L row125) (_L row123)))))
def hPayYes73_0Native (x:Point):Prop:=present (ctx x) hPayYes73_0NativeRows
private def hPayYes73_0SitesRows:=(_L row138)
def hPayYes73_0Sites (x:Point):Prop:=present (ctx x) hPayYes73_0SitesRows
private def hPayYes73_0UnpaidRows:=(_L pay_41)
def hPayYes73_0Unpaid (x:Point):Prop:=present (ctx x) hPayYes73_0UnpaidRows
private def hPayYes73_0Proof:UProof:=(_V 16 0x41560a3c348878561058e1a443c2b0816357978506c48cd106220e2c0f3858241458a0add7d91f416246910f0ac205886c3ed112d0161d80abc963285863ab94692a116153345bf393858461615380dc160ceae51a4a845820bee2d5474160409672792d708680)
theorem hPayYes73_0 (x:Point) (native:hPayYes73_0Native x) (sites:hPayYes73_0Sites x) (unpaid:hPayYes73_0Unpaid x):False:=
 _go 62 (ctx x) (_B 14 hPayYes73_0NativeRows (_B 15 hPayYes73_0SitesRows hPayYes73_0UnpaidRows)) hPayYes73_0Proof 16 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uAQF_0NativeRows:=(_B 10 (_B 5 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row46) (_B 4 (_L row17) (_L row3)))) (_B 7 (_B 6 (_L row4) (_L row6)) (_B 8 (_L row18) (_B 9 (_L row7) (_L row19))))) (_B 15 (_B 12 (_B 11 (_L row8) (_L row9)) (_B 13 (_L row68) (_B 14 (_L row10) (_L row54)))) (_B 17 (_B 16 (_L row139) (_L row140)) (_B 18 (_L row105) (_B 19 (_L row115) (_L row123))))))
def uAQF_0Native (x:Point):Prop:=present (ctx x) uAQF_0NativeRows
private def uAQF_0SitesRows:=(_B 21 (_L row142) (_B 22 (_L row143) (_L row144)))
def uAQF_0Sites (x:Point):Prop:=present (ctx x) uAQF_0SitesRows
private def uAQF_0UnpaidRows:=(_B 24 (_L pay_NewTail711_3) (_B 25 (_L pay_63) (_L pay_newsharp_1d6dfb8eb9)))
def uAQF_0Unpaid (x:Point):Prop:=present (ctx x) uAQF_0UnpaidRows
private def uAQF_0Proof:UProof:=(_J 25 (_V 18 0x10a50d48b0166406306400497c3da895910165030f6a25644006920287d867f9801a4136cd6d96a69468f5f5aa50a7e001a38061ed44ac88068d0112f1c8989f001e303e08f3e2d50068bc2d0e3d152601a27158fbeb814006870bfd5e71d67b1a197ff23a4bcc00685c563efae05001a1183695203760068359ddba482a801a08148f7706d92200780) (_J 25 (_V 18 0x115652883041a642b01737049813c2da1845b01a5805bffa7d7e49a07950ce7339c2e7d1a50249063551eba6079301efa6692da5981e44057b4af6339ba878f063e84e028d6f01e380ee0e1e559436878b05609d245e207d1e24249063551eba60788030ff148eae4381e1c04d6b35a916ee0785030ff148eae4381e100fd81879f7140c7830135acd6a45bb81e08d675e7b1042680780) (_J 25 (_V 18 0x115652883041a642b01737049813c2da1845b01a5805bffa7d7e49a07950ce7339c2e7d1a50249063551eba6079301efa6692da5981e44057b4af6339ba878f063d6f7b0053ec1e380ee0e1e559436878b05609d245e207d1e24249063551eba60788030ff148eae4381e1c04d6b35a916ee0785030ff148eae4381e100fd81879f7140c7830135acd6a45bb81e08d675e7b1042680780) (_V 18 0x8400a64c92a5640496e7a4274412540b18512449410e1cfd74c164c093cdd942058f0233b05a1c163804553935f058c77c53b4312281147503e7058910e1cfd74c162013e63fb1605874291e6d8121413e63fb1605840299a79f60160d0a479b604820208bc71b016044a1e4beb00580))))
theorem uAQF_0 (x:Point) (native:uAQF_0Native x) (sites:uAQF_0Sites x) (unpaid:uAQF_0Unpaid x):False:=
 _go 76 (ctx x) (_B 20 uAQF_0NativeRows (_B 23 uAQF_0SitesRows uAQF_0UnpaidRows)) uAQF_0Proof 26 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def uAQF_1NativeRows:=(_B 10 (_B 5 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row46) (_B 4 (_L row17) (_L row3)))) (_B 7 (_B 6 (_L row4) (_L row18)) (_B 8 (_L row7) (_B 9 (_L row19) (_L row9))))) (_B 15 (_B 12 (_B 11 (_L row68) (_L row103)) (_B 13 (_L row54) (_B 14 (_L row41) (_L row42)))) (_B 18 (_B 16 (_L row24) (_B 17 (_L row139) (_L row140))) (_B 19 (_L row105) (_B 20 (_L row115) (_L row123))))))
def uAQF_1Native (x:Point):Prop:=present (ctx x) uAQF_1NativeRows
private def uAQF_1SitesRows:=(_B 22 (_L row142) (_B 23 (_L row143) (_L row144)))
def uAQF_1Sites (x:Point):Prop:=present (ctx x) uAQF_1SitesRows
private def uAQF_1UnpaidRows:=(_B 25 (_L pay_NewTail711_3) (_B 26 (_L pay_63) (_L pay_newsharp_1d6dfb8eb9)))
def uAQF_1Unpaid (x:Point):Prop:=present (ctx x) uAQF_1UnpaidRows
private def uAQF_1Proof:UProof:=(_J 26 (_V 19 0xbcd04eb08c869a4634ee6012608adb7060a4d86954f8acf8fdb7e1a4dcb4fedb764406910dd626b50178881e4004be2e1641714478e012f8b85905c511e34439ac402f0550078c1a839a85492a1a2cc2ee6bb834ba8078a02bfb58e9520381e248b2581b743e89078823c2c2aca991121e183ff3ee4bbf428078523c2c2aca991121e1049df9a41400e387830c102e79ffce881e0ba4edb8d6bc66c0780) (_J 26 (_V 19 0x57fc4901f059a957a140e6436c910e164e0696f02ebf2d2f16547c125cf128906948b8fcbc677281a481c07719429d869004f0b686116c1a3813c2da1845b068d966578fbcdf01a313d0f4b8028586894457199b31331a207c125cf128906871193ab662afc1a185a1187b0f1a06851193ab662afc1a10fb872b019de46830ca2f4e019901a080e4c51113bf7c0780) (_J 26 (_V 19 0x57fc4901f059a957a140e6436c910e164e0696f02ebf2d2f16547c125cf128906948b8fcbc677281a481c07719429d869004f0b686116c1a3813c2da1845b068d964f79e98d741a313d0f4b8028586894457199b31331a207c125cf128906871193ab662afc1a185a1187b0f1a06851193ab662afc1a10fb872b019de46830ca2f4e019901a080e4c51113bf7c0780) (_V 18 0x8400a68c92a5640497e7a4274412580b185124495106a0a9c091650093cdd942059077c53b43123c08cec1687058c01154e4d7c16280f683b5164588115995128f161c102815d7485860221a6d3e41614102815d7485840221e2641d160c0a65b03c9c5820208bc71b016044a1e4beb00580))))
theorem uAQF_1 (x:Point) (native:uAQF_1Native x) (sites:uAQF_1Sites x) (unpaid:uAQF_1Unpaid x):False:=
 _go 78 (ctx x) (_B 21 uAQF_1NativeRows (_B 24 uAQF_1SitesRows uAQF_1UnpaidRows)) uAQF_1Proof 27 ⟨native,sites,unpaid⟩ (by decide +kernel)
private def u3lo63_0NativeRows:=(_B 15 (_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 5 (_B 4 (_L row17) (_L row3)) (_B 6 (_L row4) (_L row146)))) (_B 11 (_B 9 (_B 8 (_L row6) (_L row18)) (_B 10 (_L row113) (_L row7))) (_B 13 (_B 12 (_L row19) (_L row8)) (_B 14 (_L row68) (_L row76))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L row147) (_L row10)) (_B 18 (_L row103) (_L row54))) (_B 21 (_B 20 (_L row12) (_L row14)) (_B 22 (_L row148) (_L row149)))) (_B 27 (_B 25 (_B 24 (_L row150) (_L row151)) (_B 26 (_L row152) (_L row83))) (_B 29 (_B 28 (_L row105) (_L row114)) (_B 30 (_L row115) (_L row123))))))
def u3lo63_0Native (x:Point):Prop:=present (ctx x) u3lo63_0NativeRows
private def u3lo63_0SitesRows:=(_B 33 (_B 32 (_L row153) (_L row154)) (_B 34 (_L row155) (_B 35 (_L row156) (_L row157))))
def u3lo63_0Sites (x:Point):Prop:=present (ctx x) u3lo63_0SitesRows
private def u3lo63_0UnpaidRows:=(_B 38 (_B 37 (_L pay_63) (_L pay_clip_uAQF_0_1)) (_B 39 (_L pay_global_0_1) (_L pay_newsharp_6d7d2435cf)))
def u3lo63_0Unpaid (x:Point):Prop:=present (ctx x) u3lo63_0UnpaidRows
private def u3lo63_0Proof:UProof:=(_J 15 (_J 39 (_J 21 (_V 20 0xd952727009df9e806c42aaec120c0eb435ccde75ad5cda4ca928d8b9cc6c2a42030044c02e9d518aa1acefdbab7c009a602873ea916458337d2c02a940bfa440f685a32bb9799e4b9fe5d1337938f33820263d8b80325c31932f2d94e3c8937affc178c96015813f8e4127f4a7f2d6bda20364a88a216f39ced3187743f00b9197a5bd5671b8b23ac6de188032340462dfde2aafa4b07e5b068600d8b01e6799136b5b1e525972f4032280a8c0a37acf761416c5df3b3dcd8815a02bc807ee33e3bf0aaaa032140d4d2af8983abe0f53b8c98180d840245d4c558a302813d0b782840360c307f2fc7d986e9a80c5af980c8245992428b888f06995aa90803204388c1139edff404ee30a05f700d80) (_V 21 0xa01c0b9bffa05d244fca5354ca9feaaa4b921facad2d0d5402e9c0f49b508c08a68e7f400aa6019c6f2c3cb31f5236c02a942dc13d711ad30654ecbf9d80ca1167e86d398521b9ef945bd2e7c04e0ed4db55ef726096374e580d9e016e09eb88d69832a765fcec00366872fa1d3868dc3fbf996dc0b993d61f3038d6950dbfe72dfc632581194caaa7022a604efc2b0b95386e0377518eff1e71636c3832400e30da97ee8daaad43482f5e00d8d01b93ec5bddd17e44463302840362c0beeadbc9f90d709d78fe26c80d8a043f7e3c5dedc663304811948b362386e0377518eff1e71636c380c850467853f44edae7a795c04296036101bd2d40fcae156f5aa53426ba0d8303d6f53e63360c9d615f24188036047009de6bec6b89ffa4ffb9ab00d80)) (_J 39 (_V 22 0xbdbca8630194e01e9c074291821b806a4094f7c571c494b3022843a11ad938bfe807a028bfa7396b33271e7f178541573fc4880089e1d08d6c9c5ff401e700bcf114b13584e3f0099b013d37698586a4e680266a67d12a258fed68008971db680b6b13712fa225807a7157a7a15651a409920ce05c97d0562e382240d4e68cf222de075488c773025eb08bb86d0222c04b390d4514a8a4f0098a8916d28780a94f402220ce05c97d0562e3808858950e43514354dc022100baf2bc24829682ba098304957acdb94d0077c0260438441a9b1df537f280980) (_J 39 (_V 22 0xbdbca8630194e01e9c074291821b806a4094f7c571c494b3022843a11ad938bfe807a028bfa7396b33271e7f178541573fc4880089e1d08d6c9c5ff401e700bcf114b13584e3f0099b013d37698586a4e680266a67d12a258fed68008971db680b6b13712fa225807a41e87d8895ec6c09920ce05c97d0562e382240d4e68cf222de075488c773025eb08bb86d0222c04b390d4514a8a4f0098a8916d28780a94f402220ce05c97d0562e3808858950e43514354dc022100baf2bc24829682ba098304957acdb94d0077c0260438441a9b1df537f280980) (_V 22 0x12057ea04c581c6c1f26aecd32a53e6b8b7bf9b5c22d409a708424ac7e96b747f78269005d001ee6705d49a4cc52e00ca3241f4facf36a57c28e002a8806186fe76c3e9d2cb61a90ba05f961e4d8c40c2c93587cec132740c42ef76aef6ef854d7c20b9c2981df36c337ea0168a81460326d2eddbe646934e6088d699d40c9a02950b6e78dd7c68cb086cc83258c48bb7207b968f231300a9312cd477ed88e10034e47b698324807e2ed13b008ccbaf6d4c3d8c91055fd937b9dc53cad79df62c3240bab48b03e55e2b98fde229fcc898561754e6a36bf8714b695803214482e80601ebe5f8f8735b374c84555c73850e53b4988f4feb7b320d493c5d96ba91c27a62837998c82712780930cebd849e2061bd032040625641f5e40b7901b23e5f820d80)))) (_J 15 (_J 39 (_J 21 (_V 20 0xd952727009df9e806c42aaec120c0eb435ccde75ad5cda4ca828d8b9cc6c2a42030044c02e9d518aa1acefdbab7c009a602873ea916458337d2c02a940bfa440f685a32bb9799e4b9fe5d1337938f33820263d8b80325c31932f2d94e3c8937affc178c96015813f8e4127f4a7f2d6bda20364a88a216f39ced3187743f00b9197a5bd5671b8b23ac6de188032340462dfde2aafa4b07e5b068600d8b01e6799136b5b1e525972f4032280a8c0a37acf761416c5df3b3dcd8815a02bc807ee33e3bf0aaaa032140d4d2af8983abe0f53b8c98180d840245d4c558a302813d0b782840360c307f2fc7d986e9a80c5af980c8245992428b888f06995aa90803204388c1139edff404ee30a05f700d80) (_V 21 0xa01c0b9bffa05d244fca5354ca8feaaa4b921facad2d0d5402e9c0f49b508c08a68e7f400aa6019c6f2c3cb31f5236c02a942dc13d711ad30654ecbf9d80ca1167e86d398521b9ef945bd2e7c04e0ed4db55ef726096374e580d9e016e09eb88d69832a765fcec00366872fa1d3868dc3fbf996dc0b993d61f3038d6950dbfe72dfc632581194caaa7022a604efc2b0b95386e0377518eff1e71636c3832400e30da97ee8daaad43482f5e00d8d01b93ec5bddd17e44463302840362c0beeadbc9f90d709d78fe26c80d8a043f7e3c5dedc663304811948b362386e0377518eff1e71636c380c850467853f44edae7a795c04296036101bd2d40fcae156f5aa53426ba0d8303d6f53e63360c9d615f24188036047009de6bec6b89ffa4ffb9ab00d80)) (_J 39 (_V 22 0xbdbca8630194e01e9c074291821b806a4094f7c571c494b3022843a11ad938bfe807a028bfa7396b33271e7f178541573fc4880089e1d08d6c9c5ff401e700bcf114b13584e3f0099b013d37698586a4e680266a67d12a258fed68008971db680b6b13712fa225807a7157a7a15651a409920ce05c97d0562e382240d4e68cf222de075488c773025eb08bb86d0222c04b390d4514a8a4f0098a8916d28780a94f402220ce05c97d0562e3808858950e43514354dc022100baf2bc24829682ba098304957acdb94d0077c0260438441a9b1df537f280980) (_J 39 (_V 22 0xbdbca8630194e01e9c074291821b806a4094f7c571c494b3022843a11ad938bfe807a028bfa7396b33271e7f178541573fc4880089e1d08d6c9c5ff401e700bcf114b13584e3f0099b013d37698586a4e680266a67d12a258fed68008971db680b6b13712fa225807a41e87d8895ec6c09920ce05c97d0562e382240d4e68cf222de075488c773025eb08bb86d0222c04b390d4514a8a4f0098a8916d28780a94f402220ce05c97d0562e3808858950e43514354dc022100baf2bc24829682ba098304957acdb94d0077c0260438441a9b1df537f280980) (_V 22 0x12057ea04c581c6c1f26aecd32a13e6b8b7bf9b5c22d409a708424ac7e96b747f78269005d001ee6705d49a4cc52e00ca3241f4facf36a57c28e002a8806186fe76c3e9d2cb61a90ba05f961e4d8c40c2c93587cec132740c42ef76aef6ef854d7c20b9c2981df36c337ea0168a81460326d2eddbe646934e6088d699d40c9a02950b6e78dd7c68cb086cc83258c48bb7207b968f231300a9312cd477ed88e10034e47b698324807e2ed13b008ccbaf6d4c3d8c91055fd937b9dc53cad79df62c3240bab48b03e55e2b98fde229fcc898561754e6a36bf8714b695803214482e80601ebe5f8f8735b374c84555c73850e53b4988f4feb7b320d493c5d96ba91c27a62837998c82712780930cebd849e2061bd032040625641f5e40b7901b23e5f820d80)))) (_J 24 (_J 39 (_J 21 (_V 20 0x10b792a62824e4cecd42aac0c91743ee63463149d9f00ba7067dbe2fa226af9b002698c726f8f32914aeb7009a53af776733ccfbeaf391d2a7d44510b79ce7698c3ba1f80b9d0d7cb043dcbacbe305395fad326046b685fdea2373bb1f756600c97f40fad2f2bc3db73989c562e5869dec2bc5475ef8997d26a80c920a22885bce73b4c61dd0fc2e402ea92690c087994d297f6a00c8d15d33f62eadc9423430bf990322d0678d2f306d2470bfe8f79c0c88bcdbd5c522d4b5935b44e02e150678d2f306d2470bfe8f79c0c842cca2c66819b30c50afb1664320e5146d157a41789eb9003c0b82055a8ca0abbbc3b95a483280320404598b2bd73b04f2603bd91300d80) (_V 21 0x3faaa92e487eb2b4b435500ba703d26d4230229a39fd002a980671bcb0f2cc7d48db00aa50b704f5c46b4c1953b2fe760328459fa1b4e61486e7be516f4b9f01383b536d57bdc98258dd3960367805b827ae235a60ca9d97f3b000d9a1cbe874e1a370fefe65b702e64a01c0b9bffa05d244fca5354c983d61f3038d6950dbfe72dfc632581194caaa7022a604efc2b0b95386e0377518eff1e71636c3832400e30da97ee8daaad43482f5e00d8d01b93ec5bddd17e44463302840362c0beeadbc9f90d709d78fe26c80d8a0467853f44edae7a795c042960362386e0377518eff1e71636c380c850467853f44edae7a795c04296036101bd2d40fcae156f5aa53426ba0d8303d6f53e63360c9d615f24188036047009de6bec6b89ffa4ffb9ab00d80)) (_J 39 (_V 22 0xbdbca8630194e01e9c074291821b806a4094f7c571c494b3022843a11ad938bfe807a028bfa7396b33271e7f178541573fc4880089e1d08d6c9c5ff401e700bcf114b13584e3f0099b013d37698586a4e680266a67d12a258fed68008971db680b6b13712fa225807a7157a7a15651a409920ce05c97d0562e382240d4e68cf222de075488c773025eb08bb86d0222c04b390d4514a8a4f0098a8916d28780a94f402220ce05c97d0562e3808858950e43514354dc022100baf2bc24829682ba098304957acdb94d0077c0260438441a9b1df537f280980) (_J 39 (_V 22 0xbdbca8630194e01e9c074291821b806a4094f7c571c494b3022843a11ad938bfe807a028bfa7396b33271e7f178541573fc4880089e1d08d6c9c5ff401e700bcf114b13584e3f0099b013d37698586a4e680266a67d12a258fed68008971db680b6b13712fa225807a41e87d8895ec6c09920ce05c97d0562e382240d4e68cf222de075488c773025eb08bb86d0222c04b390d4514a8a4f0098a8916d28780a94f402220ce05c97d0562e3808858950e43514354dc022100baf2bc24829682ba098304957acdb94d0077c0260438441a9b1df537f280980) (_V 22 0x3faf1be598578d3c4269da6dbc195157db3188a412999fc7b012a85428dd602e8c07397655ca4877f3b600aa213816617c0c85d5be0552a8015371536ad7c7e46dd7a3560c9d273c97e22fe2fe775e5a2a70084d2ca48d7195337b54d0e0c9b03c92bfadaea42e01b5e1ec4326b03478b6210f65466eafaacb98210d5f1fa4ac9ed6f39f0a2e5877177f3af9b8048a3fb3a0b940274f24a018b7b63a3702a4fc2a7e62b4f9ccd760e57b8b926fd284ed353a9b551c6f942e40073cc49906d52adc39ec42e0c8906ab45dd854f89938dd5ede0321539e4bf117f17f3baf2d0a84043f729014e6f00d24a9d8fa320c1338d7a806f0c4945b510aa0c8205a860075a3efe03b1b3816432044eab67f7e9a2c7348e984c68c80)))) (_J 24 (_V 22 0xd053defc0169a974f137ea5a06a407ef0c53edccd01e803789564b8099b00089d0fde18a7db99a01e702df1755f5e523d0089b0a897c5f77d4044022682a2b46f4d37e974c8997d0001a9245ec0b2a12660088f560e62f607163daca97022bf595489a9550224c19f765c8f0f32e8089201b76d1e0d5ab041ad264104e7cbf6635aed64b898b0dad869ad7f55ba168262b37e3ab6b2b9ef4ba609885caf382e061d4d735e261c1b76d1e0d5ab041ad0985cdf90a96fc377461d82612630c8d27660d99b81498376e2389077abdec022040daf09d8857effb3c5e0a80) (_J 24 (_J 39 (_V 21 0xc2c12512783c07a70d0199efa016985564e96770a0e07a318d2e0c619d0381e852d7c9477781469f025523b42debfd00227415c079ea5d39b48089a7eaf6976d3a81a648d0e7b1801ecb8ec8984a5a973825c2a170225d2a91da16f5fe807900868b505046e286022341216800fa86eada088b0bf823b0cfab231022201586011585e354c888701ded8047bcad97022142fe08ec33eac8c40884102898acdbec49c8220ed118a993536bc07820c7865e6664a3f602205122e6c54e873fb80880) (_J 39 (_V 21 0xa1c88979af106a75e41f30012926ddd032a21e86a3011cbc1a9b074e1e842fe22794f97469f1250b72aedd0601e76f449de5466c3e079b439ed175dc2bb01e6805e4341347c8f07c89801b56474698fbe64225e2ca41ec9cdb03079202ea63e89e5cf91e403c190c3151526078e171aeba54ef11a1e2c1409a068145da078a157332d69b26a01e202ea63e89e5cf90785157332d69b26a01e11e17dbdd51b7c64783c83f0e7900bd581e040b78c205c0bbc380880) (_J 39 (_V 21 0xa1c88979af106a75e41f30012926ddd032a21e86a3011cbc1a9b074e1e842fe22794f97469f0d4e4f10e8b8f81e76f449de5466c3e079b439ed175dc2bb01e6805e4341347c8f07c89801b56474698fbe64225e2c02564054012079202ea63e89e5cf91e403c190c3151526078e171aeba54ef11a1e2c55cccb5a6c9a807880a04d0340a2ed01e182ea63e89e5cf90785157332d69b26a01e11e17dbdd51b7c64783c83f0e7900bd581e040b78c205c0bbc380880) (_V 22 0x450e735c0169c6834f8a76e4dd07a3015a7a4a25801a880ec7190350f06a0069928ca617752d422741e3b6f2bb4a069c02cde9a82ef480f0226c106bba2b4010170089a089e33313afe9b642260143bcb7f3a55a320897221538160a08341e5004a73945f300693012eba09edae59842249b35406dd8b56b4790033280bca660a56c222407fdf6cbbc08379088706791711ec06866822143c76de576940684041a759590083e77220c128eb74be1c49e0088206256df08a7842b022044ea1168c81d3e4c0880)))) (_J 39 (_V 22 0x1fac5194015806f0a0269e05c25a01d3d9007a628074d687ccb69002289e72a4afc4d28fadd009a107047ec4f723b84ac3267c4c99ad7c99c13af48480a9d0500e9ad0f996d202270cf3121afd82687c7a900a9a02d910ef9643ce86a02667f275244bf6329300f404a980988a95e276a03b1634a2a5809f27c554250167c1860a90705113646457752241802a34c0b4e9412daa8862af00a8bbe8d4b5e2fde3b0fa02629e04b3d2d9fade863d280a8807e031775fc3034724ce2a1c27c9f155094059f06180a857812d94d3b45994bcee02a126ec0152afcaf7bf33c20a83618942c12338ecbbfa002a0409abbb9ffccc72c4cdc300b80) (_J 39 (_V 22 0x954d1b95403201e9c5b67ae44805a4753879cad570d01e86db1952cc21806a0020108396199991e7c26ed5f8a9605780089e016d8ca96610c01e7094acea830cbc810089b0f99cea1d87539802268133e89512c7f6b40898018a47f12fb7b096225860592ffd9c54b5c0892a21dbbecde77c81e400b19faa5a6d88a2c88c05dc98f260f43d30222c3b31170831d4710088a06bdf99127e6c0c022200a21dbbecde77c8088506c0d4aa7ab2e2402210931b55188854dc6088339b64d43de0438402206c46607a0f2e12d80880) (_J 39 (_V 22 0x954d1b95403201e9c5b67ae44805a4753879cad570d01e86db1952cc21806a0020108396199991e7c26ed5f8a9605780089e016d8ca96610c01e7094acea830cbc810089b0f99cea1d87539802268133e89512c7f6b40898018a47f12fb7b09622586033dcb6b704a940892a21dbbecde77c81e400b19faa5a6d88a2c88c05dc98f260f43d30222c3b31170831d4710088a06bdf99127e6c0c022200a21dbbecde77c8088506c0d4aa7ab2e2402210931b55188854dc6088339b64d43de0438402206c46607a0f2e12d80880) (_V 22 0x1c598735f9ad3c1e9c341a7c53b726e87a41a7d9d9ced0f66802288085047e284e1ae7e2c9a0135ecb2f3dd39a54e7802a7410adce93d839e4af9899c024eb84fa2d8ea7802482a6c6bdc13211e0011cc88f0a9a5f91311d87776e17a1812a600b8b31a9192f6ef1ac00a96334c529db141ca90224c0c16a9f3f588f78f3dc8a92026bd965e7ba734a9cf02a401f34d539333aae877720a8b1610806f383d878728682a201d11185bc7609d49c388a87216132ed608a343f71c02a1458635d5a08a691e600d0a842b5cea6a85671b7acae22a0c5ec7355706819c53f800a82280b9722619d43c4dc1c2a06c6b408f31df1c333c398a80)))))))))
theorem u3lo63_0 (x:Point) (native:u3lo63_0Native x) (sites:u3lo63_0Sites x) (unpaid:u3lo63_0Unpaid x):False:=
 _go 123 (ctx x) (_B 31 u3lo63_0NativeRows (_B 36 u3lo63_0SitesRows (_B 40 u3lo63_0UnpaidRows (_B 42 (_B 41 (_L _0) (_L _0)) (_B 43 (_L _0) (_L _0)))))) u3lo63_0Proof 40 ⟨native,sites,unpaid,⟨⟨_r0,_r0⟩,⟨_r0,_r0⟩⟩⟩ (by decide +kernel)
private def u3lo63_1NativeRows:=(_B 13 (_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 4 (_L row17) (_B 5 (_L row3) (_L row4)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row113) (_L row7))) (_B 11 (_B 10 (_L row19) (_L row68)) (_B 12 (_L row10) (_L row103))))) (_B 20 (_B 16 (_B 14 (_L row54) (_B 15 (_L row12) (_L row41))) (_B 18 (_B 17 (_L row42) (_L row24)) (_B 19 (_L row148) (_L row149)))) (_B 23 (_B 21 (_L row150) (_B 22 (_L row152) (_L row83))) (_B 25 (_B 24 (_L row105) (_L row114)) (_B 26 (_L row115) (_L row123))))))
def u3lo63_1Native (x:Point):Prop:=present (ctx x) u3lo63_1NativeRows
private def u3lo63_1SitesRows:=(_B 29 (_B 28 (_L row153) (_L row154)) (_B 30 (_L row155) (_B 31 (_L row156) (_L row157))))
def u3lo63_1Sites (x:Point):Prop:=present (ctx x) u3lo63_1SitesRows
private def u3lo63_1UnpaidRows:=(_B 34 (_B 33 (_L pay_63) (_L pay_clip_uAQF_0_1)) (_B 35 (_L pay_global_0_1) (_L pay_newsharp_6d7d2435cf)))
def u3lo63_1Unpaid (x:Point):Prop:=present (ctx x) u3lo63_1UnpaidRows
private def u3lo63_1Proof:UProof:=(_J 18 (_J 35 (_V 21 0x19135bf93c37573633e0aa512da2e5e594e949eec6e802e8c9bc9d47733a07688009a2012aba756cbd9f0612802a840587331acdb379e06d5ab8b9b4f05a805f5ab156cf9c10ece3269a84723f37cd4b662bcc06400c9405b85e0f1b069724b593aa04324d43b0865cb1831d487d60f838c9050ec21972c60c7521f583e0e323e7b389069fac39d398eee7f00c8d0d6f569bd89cff2e6c7a451d322d17f6e764832d97cef8fc7c00c8a4e295eaaba12550c732a5c8c3226ea017392ea4c3b81764cded8c889a6ac1e1088f37ea81268216321b5e567676ecd62d77c2664240c859a6ac1e1088f37ea8126821632100541da925210f68bfa65cd94c4d83201f4bc4066696581db12f0032041a1943070b621dae4167167200d80) (_J 35 (_V 22 0xbdbca8630194e01e8c074291821b806a0094f7c571c494b3022743a11ad938bfe8079c28bfa7396b33271e6e429eb4651ce680ac89a1d08d6c9c5ff401e600bcf114b13584e3f00997013d37698586a4e680265a67d12a258fed68008941db680b6b13712fa224cd4e68cf222de075489101e9c55e9e855946902635d5dfd4370572f76c889fb1af39258a8a3d52222e49f8cb0cd11d8d88863a6235d45ed3dcb42216e587d3671b41d2d888402c371a9ed51f8b74b260dbe6f64439e2d7a2488204957acdb94d0077c0260438441a9b1df537f280980) (_J 35 (_V 22 0xbdbca8630194e01e8c074291821b806a0094f7c571c494b3022743a11ad938bfe8079c28bfa7396b33271e6e429eb4651ce680ac89a1d08d6c9c5ff401e600bcf114b13584e3f00997013d37698586a4e680265a67d12a258fed68008941db680b6b13712fa224cd4e68cf222de075489101e907a1f62257b1b02635d5dfd4370572f76c889fb1af39258a8a3d52222e49f8cb0cd11d8d88863a6235d45ed3dcb42216e587d3671b41d2d888402c371a9ed51f8b74b260dbe6f64439e2d7a2488204957acdb94d0077c0260438441a9b1df537f280980) (_V 23 0x13e6b8b7bf9b5c22d409a308424ac7e96b747f78268005d001ee6705d49a4cc52e00c9f241f4facf36a57c28e002a7806186fe76c3e9d2cb61a90b9c4d909fad3fe8a65d16611ff432640c42ef76aef6ef854d7c20b982981df36c337ea0168a81460325d2eddbe646934e6088d699d40c9602950b6e78dd7c68cb086cc8324c4815fa81316071b07c9abb34c9012057ea04c581c6c1f26aecd323cc48bb7207b968f231300a8e12cd477ed88e10034e47b698323407e2ed13b008ccbaf6d4c3d8c8c055fd937b9dc53cad79df62c322c729e9082b3fdb9e881476ec8c878561754e6a36bf8714b6958032141885deed5deddf0a9af840b846761f2255aabd104ae769a48320cb910689457d0df19694e0330c82712780930cebd849e2061bd032040625641f5e40b7901b23e5f820d80)))) (_J 35 (_V 22 0x5f7ffdc56cbe0c0f0e4ff80328c5bba3e34833e756fb800aa209aa9b096c32bbed48802a85128770a6a0f225fd8c7db100c9d86f728f591eca5b9d7a26e2e6c21063817e8378d1312337b54f8d9a08943b853507912fec63ed8800365ab1dcaf5275297e7d989280b9501704bb2155077e527f6b13ea4364c697cbffea0cfe41d9e9020b92f02a1169ff708bb677af7cfe3243c0a845a7fdc22ed9debdf3f8c8f017a9b17b2e94211ffbc471e25362c55251f8f9752000f93b11c3400d8a09b75c96d72eeefc7603569e2c362450599b0e455fcf5309bc5f1998d88179ca1475f93c53bb4c10a814636181f2b02067e8fa57daf81edca40d85179ca1475f93c53bb4c10a81463610aa118498cd462b93b382822664d831709bf7653444bb0483ad893003606a03b36878a853bfdddfe5a0200d80) (_J 35 (_V 22 0xfbfaab5e9e7661a0228c0a53f32c3acc807a00c5d84ab377afbea1026744d1093e5aa559f8089c361d1f7ce31a1429226ef718325df33bba977499a268849f2d52acfc022600faeb2f7b2fcaefd9500a9701a547168230edeb37802a58a6598654f33339b9d899357f94f29effd581e492440cde34345151e8c991028a6a28223dbb9e73b02a36c894b34c33caee35b4989014fe673891e717935232a2004e03af4bd7d9da36368a8630f2ea17b9261c8c2c261404e16f370d1446f9e168a8403d78fac695c11cc043d2a0de80c764227dd874f3c98206163b09e1898321e8402a044e5e09f8bdfe00d6b180a80) (_J 35 (_V 22 0xfbfaab5e9e7661a0228c0a53f32c3acc807a00c5d84ab377afbea1026744d1093e5aa559f8089c361d1f7ce31a1429226ef718325df33bba977499a268849f2d52acfc022600faeb2f7b2fcaefd9500a9701a547168230edeb37802a58a6598654f33339b9d899357f94f29effd581e492440cde34345151e8c99102896e2d76df1d2812102a36c894b34c33caee35b4989014fe673891e717935232a2004e03af4bd7d9da36368a8630f2ea17b9261c8c2c261404e16f370d1446f9e168a8403d78fac695c11cc043d2a0de80c764227dd874f3c98206163b09e1898321e8402a044e5e09f8bdfe00d6b180a80) (_V 23 0x3ec83830cd4544bbef00aa319cac60e18c986b801a02a803ab2df83eb21f245d2d000b9e01251909250b084a22b8f0f0327009301ea518d5a68f5e81e180c9801451b61e099a28c6680948880365c3bb72336ed3a9317712e512f00d960198e4b87c74cf33434e63eb60364c94ccfe3d809542a146eb00b92044a91a33720d5e99b0b1f2a993640112a468cdc8357a66c2c7caa64d8f5aac999488e858665f4d002e3806ad8af0b18e83bba5f1adc480d8dfd279b103446bc3f3a42708632339df858e32c462acbd2eec6c4c8b0886690a0b828d7e2eb2a3a98c362428cd9e0bdbd582295552937c68d881ecbfe141416b67ffc9b51ab1036186c21b6d511f85c16d94c46cf40d851ed0962366a32153444a929bd03610bb87171593928e68d5aa09f4fcd831613be24586fcb61790bd4c9c036071401eb5f6c92cdad9843fd6180d80)))))
theorem u3lo63_1 (x:Point) (native:u3lo63_1Native x) (sites:u3lo63_1Sites x) (unpaid:u3lo63_1Unpaid x):False:=
 _go 126 (ctx x) (_B 27 u3lo63_1NativeRows (_B 32 u3lo63_1SitesRows (_B 36 u3lo63_1UnpaidRows (_B 37 (_L _0) (_L _0))))) u3lo63_1Proof 36 ⟨native,sites,unpaid,⟨_r0,_r0⟩⟩ (by decide +kernel)
inductive Route where
 | sm0_0
 | sm0_1
 | sm1_0
 | sm1_1
 | sp_0
 | sp_1
 | uAE6_0
 | uAE6_1
 | uAE5_0
 | uAE5_1
 | uAE4_1
 | uAE3_0
 | uAE3_1
 | f3log73_0
 | f3log73_1
 | f3flat73_0
 | f3flat73_1
 | f3zero73_0
 | f3zero73_1
 | uACq_0
 | uACq_1
 | uAQI_0
 | uAQI_1
 | uAQJ_0
 | uAQJ_1
 | hPayNon73_0
 | hPayNon73_1
 | hPayNo73_0
 | hPayNo73_1
 | z5PayYes73_0
 | z5PayYes73_1
 | u3hi63_1
 | e8lo63_0_0
 | e8lo63_0_1
 | e8lo63_0_2
 | e8lo63_1_0
 | e8lo63_1_1
 | e8lo63_1_2
 | d8_0
 | d8_1
 | u3hi63_0
 | uAE4_0
 | uACp_1
 | uAQK_1
 | hPayYes73_1
 | uAQG_0
 | uAQG_1
 | uACp_0
 | uAQK_0_h64
 | uAQK_0_h128
 | uAQK_0_h256
 | uAQK_0_h512
 | hPayYes73_0
 | uAQF_0
 | uAQF_1
 | u3lo63_0
 | u3lo63_1
def Native:Route->Point->Prop
 | .sm0_0 => sm0_0Native
 | .sm0_1 => sm0_1Native
 | .sm1_0 => sm1_0Native
 | .sm1_1 => sm1_1Native
 | .sp_0 => sp_0Native
 | .sp_1 => sp_1Native
 | .uAE6_0 => uAE6_0Native
 | .uAE6_1 => uAE6_1Native
 | .uAE5_0 => uAE5_0Native
 | .uAE5_1 => uAE5_1Native
 | .uAE4_1 => uAE4_1Native
 | .uAE3_0 => uAE3_0Native
 | .uAE3_1 => uAE3_1Native
 | .f3log73_0 => f3log73_0Native
 | .f3log73_1 => f3log73_1Native
 | .f3flat73_0 => f3flat73_0Native
 | .f3flat73_1 => f3flat73_1Native
 | .f3zero73_0 => f3zero73_0Native
 | .f3zero73_1 => f3zero73_1Native
 | .uACq_0 => uACq_0Native
 | .uACq_1 => uACq_1Native
 | .uAQI_0 => uAQI_0Native
 | .uAQI_1 => uAQI_1Native
 | .uAQJ_0 => uAQJ_0Native
 | .uAQJ_1 => uAQJ_1Native
 | .hPayNon73_0 => hPayNon73_0Native
 | .hPayNon73_1 => hPayNon73_1Native
 | .hPayNo73_0 => hPayNo73_0Native
 | .hPayNo73_1 => hPayNo73_1Native
 | .z5PayYes73_0 => z5PayYes73_0Native
 | .z5PayYes73_1 => z5PayYes73_1Native
 | .u3hi63_1 => u3hi63_1Native
 | .e8lo63_0_0 => e8lo63_0_0Native
 | .e8lo63_0_1 => e8lo63_0_1Native
 | .e8lo63_0_2 => e8lo63_0_2Native
 | .e8lo63_1_0 => e8lo63_1_0Native
 | .e8lo63_1_1 => e8lo63_1_1Native
 | .e8lo63_1_2 => e8lo63_1_2Native
 | .d8_0 => d8_0Native
 | .d8_1 => d8_1Native
 | .u3hi63_0 => u3hi63_0Native
 | .uAE4_0 => uAE4_0Native
 | .uACp_1 => uACp_1Native
 | .uAQK_1 => uAQK_1Native
 | .hPayYes73_1 => hPayYes73_1Native
 | .uAQG_0 => uAQG_0Native
 | .uAQG_1 => uAQG_1Native
 | .uACp_0 => uACp_0Native
 | .uAQK_0_h64 => uAQK_0_h64Native
 | .uAQK_0_h128 => uAQK_0_h128Native
 | .uAQK_0_h256 => uAQK_0_h256Native
 | .uAQK_0_h512 => uAQK_0_h512Native
 | .hPayYes73_0 => hPayYes73_0Native
 | .uAQF_0 => uAQF_0Native
 | .uAQF_1 => uAQF_1Native
 | .u3lo63_0 => u3lo63_0Native
 | .u3lo63_1 => u3lo63_1Native
def Sites:Route->Point->Prop
 | .sm0_0 => fun _ => True
 | .sm0_1 => fun _ => True
 | .sm1_0 => fun _ => True
 | .sm1_1 => fun _ => True
 | .sp_0 => fun _ => True
 | .sp_1 => fun _ => True
 | .uAE6_0 => fun _ => True
 | .uAE6_1 => fun _ => True
 | .uAE5_0 => fun _ => True
 | .uAE5_1 => fun _ => True
 | .uAE4_1 => fun _ => True
 | .uAE3_0 => fun _ => True
 | .uAE3_1 => fun _ => True
 | .f3log73_0 => fun _ => True
 | .f3log73_1 => fun _ => True
 | .f3flat73_0 => fun _ => True
 | .f3flat73_1 => fun _ => True
 | .f3zero73_0 => fun _ => True
 | .f3zero73_1 => fun _ => True
 | .uACq_0 => fun _ => True
 | .uACq_1 => fun _ => True
 | .uAQI_0 => fun _ => True
 | .uAQI_1 => fun _ => True
 | .uAQJ_0 => fun _ => True
 | .uAQJ_1 => fun _ => True
 | .hPayNon73_0 => fun _ => True
 | .hPayNon73_1 => fun _ => True
 | .hPayNo73_0 => fun _ => True
 | .hPayNo73_1 => fun _ => True
 | .z5PayYes73_0 => fun _ => True
 | .z5PayYes73_1 => fun _ => True
 | .u3hi63_1 => fun _ => True
 | .e8lo63_0_0 => fun _ => True
 | .e8lo63_0_1 => fun _ => True
 | .e8lo63_0_2 => fun _ => True
 | .e8lo63_1_0 => fun _ => True
 | .e8lo63_1_1 => fun _ => True
 | .e8lo63_1_2 => fun _ => True
 | .d8_0 => fun _ => True
 | .d8_1 => fun _ => True
 | .u3hi63_0 => fun _ => True
 | .uAE4_0 => uAE4_0Sites
 | .uACp_1 => uACp_1Sites
 | .uAQK_1 => uAQK_1Sites
 | .hPayYes73_1 => hPayYes73_1Sites
 | .uAQG_0 => uAQG_0Sites
 | .uAQG_1 => uAQG_1Sites
 | .uACp_0 => uACp_0Sites
 | .uAQK_0_h64 => uAQK_0_h64Sites
 | .uAQK_0_h128 => uAQK_0_h128Sites
 | .uAQK_0_h256 => uAQK_0_h256Sites
 | .uAQK_0_h512 => uAQK_0_h512Sites
 | .hPayYes73_0 => hPayYes73_0Sites
 | .uAQF_0 => uAQF_0Sites
 | .uAQF_1 => uAQF_1Sites
 | .u3lo63_0 => u3lo63_0Sites
 | .u3lo63_1 => u3lo63_1Sites
def Unpaid:Route->Point->Prop
 | .sm0_0 => sm0_0Unpaid
 | .sm0_1 => sm0_1Unpaid
 | .sm1_0 => sm1_0Unpaid
 | .sm1_1 => sm1_1Unpaid
 | .sp_0 => sp_0Unpaid
 | .sp_1 => sp_1Unpaid
 | .uAE6_0 => uAE6_0Unpaid
 | .uAE6_1 => uAE6_1Unpaid
 | .uAE5_0 => uAE5_0Unpaid
 | .uAE5_1 => uAE5_1Unpaid
 | .uAE4_1 => uAE4_1Unpaid
 | .uAE3_0 => uAE3_0Unpaid
 | .uAE3_1 => uAE3_1Unpaid
 | .f3log73_0 => f3log73_0Unpaid
 | .f3log73_1 => f3log73_1Unpaid
 | .f3flat73_0 => f3flat73_0Unpaid
 | .f3flat73_1 => f3flat73_1Unpaid
 | .f3zero73_0 => f3zero73_0Unpaid
 | .f3zero73_1 => f3zero73_1Unpaid
 | .uACq_0 => uACq_0Unpaid
 | .uACq_1 => uACq_1Unpaid
 | .uAQI_0 => uAQI_0Unpaid
 | .uAQI_1 => uAQI_1Unpaid
 | .uAQJ_0 => uAQJ_0Unpaid
 | .uAQJ_1 => uAQJ_1Unpaid
 | .hPayNon73_0 => hPayNon73_0Unpaid
 | .hPayNon73_1 => hPayNon73_1Unpaid
 | .hPayNo73_0 => hPayNo73_0Unpaid
 | .hPayNo73_1 => hPayNo73_1Unpaid
 | .z5PayYes73_0 => z5PayYes73_0Unpaid
 | .z5PayYes73_1 => z5PayYes73_1Unpaid
 | .u3hi63_1 => u3hi63_1Unpaid
 | .e8lo63_0_0 => e8lo63_0_0Unpaid
 | .e8lo63_0_1 => e8lo63_0_1Unpaid
 | .e8lo63_0_2 => e8lo63_0_2Unpaid
 | .e8lo63_1_0 => e8lo63_1_0Unpaid
 | .e8lo63_1_1 => e8lo63_1_1Unpaid
 | .e8lo63_1_2 => e8lo63_1_2Unpaid
 | .d8_0 => d8_0Unpaid
 | .d8_1 => d8_1Unpaid
 | .u3hi63_0 => u3hi63_0Unpaid
 | .uAE4_0 => uAE4_0Unpaid
 | .uACp_1 => uACp_1Unpaid
 | .uAQK_1 => uAQK_1Unpaid
 | .hPayYes73_1 => hPayYes73_1Unpaid
 | .uAQG_0 => uAQG_0Unpaid
 | .uAQG_1 => uAQG_1Unpaid
 | .uACp_0 => uACp_0Unpaid
 | .uAQK_0_h64 => uAQK_0_h64Unpaid
 | .uAQK_0_h128 => uAQK_0_h128Unpaid
 | .uAQK_0_h256 => uAQK_0_h256Unpaid
 | .uAQK_0_h512 => uAQK_0_h512Unpaid
 | .hPayYes73_0 => hPayYes73_0Unpaid
 | .uAQF_0 => uAQF_0Unpaid
 | .uAQF_1 => uAQF_1Unpaid
 | .u3lo63_0 => u3lo63_0Unpaid
 | .u3lo63_1 => u3lo63_1Unpaid
theorem close (r:Route) (x:Point) (h:Native r x) (s:Sites r x) (p:Unpaid r x):False:=by
 cases r with
 | sm0_0 => exact sm0_0 x h p
 | sm0_1 => exact sm0_1 x h p
 | sm1_0 => exact sm1_0 x h p
 | sm1_1 => exact sm1_1 x h p
 | sp_0 => exact sp_0 x h p
 | sp_1 => exact sp_1 x h p
 | uAE6_0 => exact uAE6_0 x h p
 | uAE6_1 => exact uAE6_1 x h p
 | uAE5_0 => exact uAE5_0 x h p
 | uAE5_1 => exact uAE5_1 x h p
 | uAE4_1 => exact uAE4_1 x h p
 | uAE3_0 => exact uAE3_0 x h p
 | uAE3_1 => exact uAE3_1 x h p
 | f3log73_0 => exact f3log73_0 x h p
 | f3log73_1 => exact f3log73_1 x h p
 | f3flat73_0 => exact f3flat73_0 x h p
 | f3flat73_1 => exact f3flat73_1 x h p
 | f3zero73_0 => exact f3zero73_0 x h p
 | f3zero73_1 => exact f3zero73_1 x h p
 | uACq_0 => exact uACq_0 x h p
 | uACq_1 => exact uACq_1 x h p
 | uAQI_0 => exact uAQI_0 x h p
 | uAQI_1 => exact uAQI_1 x h p
 | uAQJ_0 => exact uAQJ_0 x h p
 | uAQJ_1 => exact uAQJ_1 x h p
 | hPayNon73_0 => exact hPayNon73_0 x h p
 | hPayNon73_1 => exact hPayNon73_1 x h p
 | hPayNo73_0 => exact hPayNo73_0 x h p
 | hPayNo73_1 => exact hPayNo73_1 x h p
 | z5PayYes73_0 => exact z5PayYes73_0 x h p
 | z5PayYes73_1 => exact z5PayYes73_1 x h p
 | u3hi63_1 => exact u3hi63_1 x h p
 | e8lo63_0_0 => exact e8lo63_0_0 x h p
 | e8lo63_0_1 => exact e8lo63_0_1 x h p
 | e8lo63_0_2 => exact e8lo63_0_2 x h p
 | e8lo63_1_0 => exact e8lo63_1_0 x h p
 | e8lo63_1_1 => exact e8lo63_1_1 x h p
 | e8lo63_1_2 => exact e8lo63_1_2 x h p
 | d8_0 => exact d8_0 x h p
 | d8_1 => exact d8_1 x h p
 | u3hi63_0 => exact u3hi63_0 x h p
 | uAE4_0 => exact uAE4_0 x h s p
 | uACp_1 => exact uACp_1 x h s p
 | uAQK_1 => exact uAQK_1 x h s p
 | hPayYes73_1 => exact hPayYes73_1 x h s p
 | uAQG_0 => exact uAQG_0 x h s p
 | uAQG_1 => exact uAQG_1 x h s p
 | uACp_0 => exact uACp_0 x h s p
 | uAQK_0_h64 => exact uAQK_0_h64 x h s p
 | uAQK_0_h128 => exact uAQK_0_h128 x h s p
 | uAQK_0_h256 => exact uAQK_0_h256 x h s p
 | uAQK_0_h512 => exact uAQK_0_h512 x h s p
 | hPayYes73_0 => exact hPayYes73_0 x h s p
 | uAQF_0 => exact uAQF_0 x h s p
 | uAQF_1 => exact uAQF_1 x h s p
 | u3lo63_0 => exact u3lo63_0 x h s p
 | u3lo63_1 => exact u3lo63_1 x h s p
def e8Weight (x:Point):ℤ:=2702*x.x20+600*x.degreeGate
private def e8BaseRows:=(_B 31 (_B 15 (_B 7 (_B 3 (_B 1 (_L (_le (_m (-1) _v6) (_n 0))) (_B 2 (_L (_le (_m (-1) _v9) (_n 0))) (_L (_le (_m (-1) _v1) (_n 0))))) (_B 5 (_B 4 (_L (_le (_m (-1) _v2) (_n 0))) (_L (_le (_m (-1) _v3) (_n 0)))) (_B 6 (_L (_le (_a (_m (-1) _v0) _v10) (_n 0))) (_L (_le (_a (_m (-1) _v0) _v11) (_n (-2))))))) (_B 11 (_B 9 (_B 8 (_L (_le (_a (_m (-2) _v0) (_a _v12 _v14)) (_n (-5)))) (_L (_le (_a _v15 (_a (_m (-1) _v17) (_m (-2) _v18))) (_n 0)))) (_B 10 (_L (_le (_a (_m (-1) _v20) _v21) (_n 0))) (_L (_le (_a (_m (-1) _v10) (_a (_m (-1) _v11) (_a _v17 (_m 2 _v19)))) (_n (-1)))))) (_B 13 (_B 12 (_L (_le (_a (_m (-1) _v13) (_a (_m 2 _v16) (_a (_m 2 _v17) (_a (_m 2 _v18) (_a _v19 (_m (-1) _v20)))))) (_n 0))) (_L (_le (_a (_m (-9) _v0) (_a _v10 (_a (_m 4 _v12) (_a (_m 4 _v16) (_a _v17 (_m (-2) _v20)))))) (_n (-24))))) (_B 14 (_L (_le (_a (_m (-1) _v17) (_m 2 _v20)) (_n (-1)))) (_L (_le (_m (-1) _v8) (_n 0))))))) (_B 23 (_B 19 (_B 17 (_B 16 (_L (_le (_a (_m (-1) _v6) _v8) (_n 0))) (_L (_le (_a (_m (-1) _v5) _v6) (_n 0)))) (_B 18 (_L (_le (_m (-1) _v7) (_n 0))) (_L (_le (_a (_m (-1) _v2) _v7) (_n 0))))) (_B 21 (_B 20 (_L (_le (_a (_m 2 _v3) (_a (_m (-1) _v4) (_a (_m 2 _v5) (_a (_m 2 _v7) (_a (_m (-1) _v10) (_m 2 _v22)))))) (_n 0))) (_L (_le (_m (-1) _v27) (_n 0)))) (_B 22 (_L (_le (_a (_m (-17) _v0) (_a (_m (-7) _v10) (_a (_m 8 _v13) (_a (_m (-4) _v14) (_a (_m (-16) _v18) (_m 16 _v19)))))) (_n (-52)))) (_L (_le (_a (_m (-39) _v0) (_a (_m 2 _v10) (_a (_m 8 _v12) (_a (_m 14 _v13) (_a (_m (-14) _v15) (_a (_m 4 _v16) (_a (_m 7 _v19) (_m 7 _v20)))))))) (_n (-108))))))) (_B 27 (_B 25 (_B 24 (_L (_le (_a (_m (-1) _v0) _v4) (_n 0))) (_L (_le (_a (_m 1000 _v0) (_a (_m 1317 _v1) (_a (_m 1317 _v2) (_m (-1145) _v3)))) (_n 323000000)))) (_B 26 (_L (_le (_a (_m (-192) _v1) (_a (_m (-200) _v2) (_a (_m 212 _v3) (_a (_m 16 _v4) (_a (_m (-16) _v10) (_a (_m (-58) _v12) (_a (_m (-76) _v16) (_a (_m (-49) _v17) (_a (_m (-60) _v19) (_a (_m 42 _v20) (_m (-4) _v21))))))))))) (_n (-54525952)))) (_L (_le (_a (_m (-124) _v1) (_a (_m (-124) _v2) (_a (_m 136 _v3) (_a (_m 4 _v4) (_a (_m (-8) _v7) (_a (_m (-24) _v8) (_a (_m (-4) _v10) (_a (_m (-34) _v12) (_a (_m (-48) _v16) (_a (_m (-31) _v17) (_a (_m (-40) _v19) (_a (_m 26 _v20) (_a (_m (-4) _v21) (_m (-4) _v22)))))))))))))) (_n (-33554432)))))) (_B 29 (_B 28 (_L (_le (_a (_m (-1822) _v1) (_a (_m (-1616) _v2) (_a (_m 1528 _v3) (_a (_m 12 _v4) (_a (_m (-310) _v6) (_a (_m (-206) _v7) (_a (_m (-56) _v8) (_a (_m (-12) _v10) (_a (_m (-431) _v12) (_a (_m (-618) _v16) (_a (_m (-343) _v17) (_a (_m (-400) _v19) (_a (_m 286 _v20) (_m (-68) _v22)))))))))))))) (_n (-398458880)))) (_L (_le (_a (_m (-134350) _v1) (_a (_m (-125638) _v2) (_a (_m 124962 _v3) (_a (_m 5470 _v4) (_a (_m (-17582) _v6) (_a (_m (-7374) _v7) (_a (_m (-13444) _v8) (_a (_m (-5470) _v10) (_a (_m (-3272) _v11) (_a (_m (-31262) _v12) (_a (_m (-47134) _v16) (_a (_m (-27497) _v17) (_a (_m (-32468) _v19) (_a (_m 22524 _v20) (_a (_m 2 _v21) (_m (-2402) _v22)))))))))))))))) (_n (-31083986944))))) (_B 30 (_L (_le (_a (_m (-2000018) _v1) (_a (_m (-1224738) _v2) (_a (_m 721578 _v3) (_a (_m 89968 _v4) (_a (_m (-793156) _v6) (_a (_m (-632418) _v7) (_a (_m (-89968) _v10) (_a (_m (-20910) _v11) (_a (_m (-370936) _v12) (_a (_m (-624008) _v16) (_a (_m (-216881) _v17) (_a (_m (-242946) _v19) (_a (_m 190795 _v20) (_a (_m 21 _v21) (_m (-27738) _v22))))))))))))))) (_n (-327265812480)))) (_L (_le (_a (_m (-20018) _v1) (_a (_m (-20022) _v2) (_a (_m (-19280) _v3) (_a (_m (-7500) _v6) (_a (_m (-20000) _v8) (_a (_m (-1879) _v12) (_a (_m (-3750) _v16) (_a (_m 763 _v17) (_a (_m (-3766) _v19) (_a (_m 1560 _v20) (_a (_m (-6852) _v21) (_m (-7500) _v22)))))))))))) (_n (-2619342848))))))))) (_B 46 (_B 38 (_B 34 (_B 32 (_L (_le (_a (_m (-200018) _v1) (_a (_m (-199284) _v2) (_a (_m 187858 _v3) (_a (_m 13644 _v4) (_a (_m (-47560) _v6) (_a (_m (-350) _v8) (_a (_m (-13644) _v10) (_a (_m (-3468) _v11) (_a (_m (-49647) _v12) (_a (_m (-76972) _v16) (_a (_m (-41713) _v17) (_a (_m (-49702) _v19) (_a (_m 33716 _v20) (_a (_m 8 _v21) (_m (-15092) _v22))))))))))))))) (_n (-48773464064)))) (_B 33 (_L (_le (_a (_m (-6096) _v1) (_a (_m (-4944) _v2) (_a (_m 5856 _v3) (_a (_m 48 _v4) (_a (_m (-1056) _v6) (_a (_m (-1152) _v7) (_a (_m (-384) _v8) (_a (_m (-48) _v10) (_a (_m (-1464) _v12) (_a (_m (-2016) _v16) (_a (_m (-339) _v17) (_a (_m (-1344) _v19) (_a (_m 932 _v20) (_m (-1598) _v21)))))))))))))) (_n (-1319108608)))) (_L (_le (_a (_m (-1) _v6) _v26) (_n 0))))) (_B 36 (_B 35 (_L (_le (_a (_m (-1) _v23) _v26) (_n 0))) (_L (_le (_a (_m (-1) _v17) (_a (_m 2 _v21) _v23)) (_n 0)))) (_B 37 (_L (_le (_a (_m (-33) _v17) (_a (_m (-4) _v20) (_a (_m 70 _v21) (_m 96 _v23)))) (_n 2097152))) (_L (_le (_a _v4 (_a (_m (-1) _v10) (_a (_m 2 _v24) (_m 4 _v27)))) (_n 0)))))) (_B 42 (_B 40 (_B 39 (_L (_le (_a (_m (-6) _v1) (_a (_m (-4) _v2) (_a (_m 8 _v3) (_a (_m (-2) _v12) (_a (_m (-2) _v16) (_a _v20 (_a (_m (-1) _v21) (_a (_m 4 _v24) (_a (_m 6 _v25) (_m 2 _v27)))))))))) (_n (-1048576)))) (_L (_le (_a (_m (-1) _v7) _v27) (_n 0)))) (_B 41 (_L (_le (_a (_m (-1) _v8) _v24) (_n 0))) (_L (_le (_a (_m (-1) _v22) _v25) (_n 0))))) (_B 44 (_B 43 (_L (_le (_a (_m (-508) _v1) (_a (_m (-420) _v2) (_a (_m 568 _v3) (_a (_m 32 _v4) (_a (_m (-32) _v10) (_a (_m (-8) _v11) (_a (_m (-126) _v12) (_a (_m (-180) _v16) (_a (_m (-57) _v17) (_a (_m (-128) _v19) (_a (_m 90 _v20) (_a (_m (-104) _v21) (_a (_m (-92) _v23) (_a (_m (-52) _v24) (_a (_m (-4) _v26) (_m (-28) _v27)))))))))))))))) (_n (-121634816)))) (_L (_le (_a (_m (-254) _v1) (_a (_m (-218) _v2) (_a (_m 264 _v3) (_a (_m 10 _v4) (_a (_m (-10) _v10) (_a (_m (-2) _v11) (_a (_m (-61) _v12) (_a (_m (-88) _v16) (_a (_m (-17) _v17) (_a (_m (-62) _v19) (_a (_m 42 _v20) (_a (_m (-70) _v21) (_a (_m (-44) _v23) (_a (_m (-12) _v24) (_a (_m (-12) _v25) (_a (_m (-26) _v26) (_m (-14) _v27))))))))))))))))) (_n (-58720256))))) (_B 45 (_L (_le (_a (_m (-4811856250) _v1) (_a (_m (-4505485218) _v2) (_a (_m 4398267888 _v3) (_a (_m 170960000 _v4) (_a (_m (-170960000) _v10) (_a (_m (-58018962) _v11) (_a (_m (-1130744506) _v12) (_a (_m (-1687994862) _v16) (_a (_m (-997157915) _v17) (_a (_m (-1192889346) _v19) (_a (_m 801426483 _v20) (_a _v21 (_a (_m (-399525548) _v24) (_a (_m (-375201440) _v25) (_a (_m (-746747868) _v26) (_m (-306371032) _v27)))))))))))))))) (_n (-1117306928234496)))) (_L (_le (_a (_m (-60) _v1) (_a (_m (-44) _v2) (_a (_m 34 _v3) (_a (_m 8 _v4) (_a (_m (-22) _v6) (_a (_m (-8) _v7) (_a (_m (-8) _v10) (_a (_m (-14) _v12) (_a (_m (-26) _v16) (_a (_m (-29) _v17) (_a (_m (-12) _v19) (_a (_m 7 _v20) (_a (_m 39 _v21) (_m (-18) _v22)))))))))))))) (_n (-13631488)))))))) (_B 54 (_B 50 (_B 48 (_B 47 (_L (_le (_a (_m (-480) _v1) (_a (_m (-352) _v2) (_a (_m 272 _v3) (_a (_m 64 _v4) (_a (_m (-176) _v6) (_a (_m (-64) _v7) (_a (_m (-64) _v10) (_a (_m (-112) _v12) (_a (_m (-208) _v16) (_a (_m (-43) _v17) (_a (_m (-96) _v19) (_a (_m 44 _v20) (_a (_m (-54) _v21) (_m (-144) _v22)))))))))))))) (_n (-102760448)))) (_L (_le (_a (_m (-1) _v9) _v22) (_n 0)))) (_B 49 (_L (_le (_a (_m (-1) _v0) _v9) (_n 0))) (_L (_le (_a (_m (-40036) _v1) (_a (_m (-13696) _v2) (_a (_m 39992 _v3) (_a (_m 268 _v4) (_a (_m (-12584) _v7) (_a (_m (-268) _v10) (_a (_m (-11654) _v12) (_a (_m (-16708) _v16) (_a (_m (-30701) _v17) (_a (_m (-9912) _v19) (_a (_m 7426 _v20) (_m 44064 _v21)))))))))))) (_n (-10439622656)))))) (_B 52 (_B 51 (_L (_le (_a (_m (-40036) _v1) (_a (_m (-13696) _v2) (_a (_m 39992 _v3) (_a (_m 3414 _v4) (_a (_m (-3414) _v10) (_a (_m (-11654) _v12) (_a (_m (-16708) _v16) (_a (_m (-30701) _v17) (_a (_m (-9912) _v19) (_a (_m 7426 _v20) (_m 44064 _v21))))))))))) (_n (-10439622656)))) (_L (_le (_a (_m 100000000 _v0) (_a (_m 230397910 _v1) (_a (_m 115185023 _v2) (_a (_m (-110870855) _v3) (_a (_m (-9709207) _v4) (_m 9754 _v5)))))) (_n 28665707887747)))) (_B 53 (_L (_le (_a (_m 100000000 _v0) (_a (_m 224469470 _v1) (_a (_m 112221967 _v2) (_a (_m (-110192577) _v3) (_a (_m (-10968671) _v4) (_m 6724 _v5)))))) (_n 28333181477026))) (_L (_le (_a (_m 100000000 _v0) (_a (_m 227636240 _v1) (_a (_m 113804170 _v2) (_a (_m (-111324451) _v3) (_a (_m (-10541928) _v4) (_m 7848 _v5)))))) (_n 28459469616374)))))) (_B 58 (_B 56 (_B 55 (_L (_le (_a (_m 100000000 _v0) (_a (_m 242896080 _v1) (_a (_m 121434182 _v2) (_a (_m (-112799194) _v3) (_a (_m (-7680523) _v4) (_m 2856851 _v5)))))) (_n 29436733990864))) (_L (_le (_a (_m 100000000 _v0) (_a (_m 245860325 _v1) (_a (_m 122916697 _v2) (_a (_m (-108641381) _v3) (_a (_m (-6319769) _v4) (_m 5052038 _v5)))))) (_n 30110893330526)))) (_B 57 (_L (_le (_a (_m 100000000 _v0) (_a (_m 239264474 _v1) (_a (_m 119617315 _v2) (_a (_m (-109502119) _v3) (_a (_m (-7578458) _v4) (_m 3349991 _v5)))))) (_n 29445201807896))) (_L (_le (_a (_m 100000000 _v0) (_a (_m 231626653 _v1) (_a (_m 115798851 _v2) (_a (_m (-110058909) _v3) (_a (_m (-9166354) _v4) (_m 1937463 _v5)))))) (_n 28830782222384))))) (_B 60 (_B 59 (_L (_le (_a (_m 100000000 _v0) (_a (_m 232465859 _v1) (_a (_m 116219189 _v2) (_a (_m (-110420642) _v3) (_a (_m (-9098323) _v4) (_m 1942065 _v5)))))) (_n 28853892605047))) (_L (_le (_a (_m 100000000 _v0) (_a (_m 253722706 _v1) (_a (_m 126847765 _v2) (_a (_m (-100902295) _v3) (_a (_m (-4780657) _v4) (_m 8615041 _v5)))))) (_n 31348008787848)))) (_B 61 (_L (_le (_a (_m 100000000 _v0) (_a (_m 242572415 _v1) (_a (_m 121273190 _v2) (_a (_m (-111635380) _v3) (_a (_m (-7474686) _v4) (_m 3193600 _v5)))))) (_n 29499678631017))) (_L (_le (_a (_m 100000000 _v0) (_a (_m 248561660 _v1) (_a (_m 124267880 _v2) (_a (_m (-102907819) _v3) (_a (_m (-5445134) _v4) (_m 7089769 _v5)))))) (_n 30788038233721)))))))))
def E8Base (x:Point):Prop:=present (ctx x) e8BaseRows
private def tier0Prices:=(_B 67 (_B 65 (_L (_al (_lt (_a (_m (-790) _v1) (_a (_m (-790) _v2) (_a (_m 134 _v3) (_a (_m (-916) _v4) (_m (-177) _v5))))) (_n (-378840027))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1580) _v1) (_a (_m (-1580) _v2) (_a (_m 268 _v3) (_a (_m (-1831) _v4) (_m (-354) _v5)))))) (_n (-757680055))) (_le (_a (_m 100000000 _v0) (_a (_m 235786152 _v1) (_a (_m 117876230 _v2) (_a (_m (-109617747) _v3) (_a (_m (-8219442) _v4) (_a (_m (-71315) _v5) (_m 14681651 _v6))))))) (_n 29183536950109))))) (_B 66 (_L (_al (_lt (_a (_m (-741) _v1) (_a (_m (-741) _v2) (_a (_m 327 _v3) (_a (_m (-826) _v4) (_m (-31) _v5))))) (_n (-323055664))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1482) _v1) (_a (_m (-1482) _v2) (_a (_m 654 _v3) (_a (_m (-1651) _v4) (_m (-62) _v5)))))) (_n (-646111329))) (_le (_a (_m 100000000 _v0) (_a (_m 237373785 _v1) (_a (_m 118670360 _v2) (_a (_m (-106573115) _v3) (_a (_m (-7308465) _v4) (_a (_m (-102133) _v5) (_m 17963496 _v6))))))) (_n 29662870451711))))) (_L (_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-4828125))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256151559 _v1) (_a (_m 128067086 _v2) (_a (_m (-120157456) _v3) (_a (_m (-139) _v5) (_a (_m 25830407 _v6) (_a (_m 18196147 _v7) (_a (_m 33258062 _v8) (_m 6091293 _v9))))))))) (_n 31805181622296)))))))) (_B 68 (_L (_al (_lt (_a (_m (-912) _v6) (_a (_m (-912) _v7) (_m (-75) _v9))) (_n (-32000000))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 300 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 600 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256151212 _v1) (_a (_m 128066918 _v2) (_a (_m (-120157046) _v3) (_a (_m (-128) _v5) (_a (_m 25851520 _v6) (_a (_m 18202128 _v7) (_a (_m 33257902 _v8) (_m 10593839 _v9))))))))) (_n 31848065098102)))))) (_B 69 (_L (_al (_lt (_a (_m (-244) _v6) (_m (-123) _v9)) (_n (-4920000))) (_al (_lt (_a (_m (-375) _v1) (_a (_m (-375) _v2) (_a (_m (-375) _v3) (_a (_m (-496) _v4) (_a (_m (-375) _v5) (_a (_m 488 _v6) (_m 246 _v9))))))) (_n (-163755547))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-750) _v1) (_a (_m (-750) _v2) (_a (_m (-750) _v3) (_a (_m (-991) _v4) (_a (_m (-750) _v5) (_a (_m 976 _v6) (_m 492 _v9)))))))) (_n (-327511095))) (_le (_a (_m 100000000 _v0) (_a (_m 241532749 _v1) (_a (_m 120732851 _v2) (_a (_m (-120665739) _v3) (_a (_m (-8320815) _v4) (_a (_m 21 _v5) (_a (_m 14733515 _v6) (_m 20904519 _v9)))))))) (_n 29274861534990)))))) (_L (_al (_lt (_m (-604) _v6) (_n (-5364915))) (_al (_lt (_a (_m (-665) _v1) (_a (_m (-665) _v2) (_a (_m 10 _v3) (_a (_m (-859) _v4) (_a (_m (-665) _v5) (_m 755 _v6)))))) (_n (-276732416))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-2660) _v1) (_a (_m (-2660) _v2) (_a (_m 40 _v3) (_a (_m (-3435) _v4) (_a (_m (-2660) _v5) (_m 3020 _v6))))))) (_n (-1106929665))) (_le (_a (_m 100000000 _v0) (_a (_m 233686668 _v1) (_a (_m 116832536 _v2) (_a (_m (-112029744) _v3) (_a (_m (-9382837) _v4) (_a (_m 245 _v5) (_m 13767651 _v6))))))) (_n 28792931534567)))))))))
def tier0Unpaid (x:Point):Prop:=present (ctx x) tier0Prices
private def tier0Proof:UProof:=(_J 64 (_V 23 0x25ab287df8ca5ca08c002533d6ed000d4e022fc3da19495a1a06bd7854de5f076d193a22ac0caa9e24f34eda3c8aaf0a9bcbe0eda32742298050bfb02b8f16af3e89a511db8f384a6f2b4822903c7e52e22ce496d9709a30c454933cbb4636a2026842be01163d521cec08982056a372ab04acf5b2265c0473fb98fd89b8b9189959c0bfccf9c4b6fca22341ba88f52af492e890498c08e7f731fb13717230262c0803f81361f7e619f898a0473fb98fd89b8b918261c0c2bf3f781cdc5b5a8986093d76dd747dc5b3452614784590b2a0030675c09837c537765b9005a975826080ae62ff76f03e5da00981) (_J 64 (_V 23 0x12d5943efc652e508c002533d6ed000d4e022fc3da19495a1a06bd7854de5f076d193a22ac0caa9e24f34eda3c8aaf0a9bcbe0eda32742298050bfb02b8f16af3e89a511db8f384a6f2b4822903c7e52e22ce496d9709a30c454933cbb4636a2026842be01163d521cec08982051ee0d9b4593aa1e265c0473fb98fd89b8b9189959c0bfccf9c4b6fca22341ba88f52af492e890498c08e7f731fb13717230262c0803f81361f7e619f898a0473fb98fd89b8b918261c0c2bf3f781cdc5b5a8986093d76dd747dc5b3452614784590b2a0030675c09837c537765b9005a975826080ae62ff76f03e5da00981) (_J 65 (_V 23 0x12d5943efc652e508c1e2da08cbdab9201efc0565a70ba8306bd2ddc085ce76c866622ac04d3cafc4e4151848aa5bb810b9ced90ccc2299ec62e0872e067a988a506ce43f265eef9382290170dfcc6f2539fdd909a304ad2ca46bcf46f7e026842d3af067578d65408980d3513bd55ba7e456e265db2755cb382f6a8688953b789041b34a78d622340a8a783ceee0a0ff3c98c0364eab96705ed50d0262f0e0673a98555958888a01b2755cb382f6a868261c04a3850e7332c454d8986038580538e1626370b261430495c5951cbf343709830e7cbf67b94774f684260804275e093b9143c600981) (_J 65 (_V 23 0x96aca1f7e3297288c1e2da08cbdab9201efc0565a70ba8306bd2ddc085ce76c866622ac04d3cafc4e4151848aa5bb810b9ced90ccc2299ec62e0872e067a988a506ce43f265eef9382290170dfcc6f2539fdd909a304ad2ca46bcf46f7e026842d3af067578d65408980d32b90acddaf19fa4265db2755cb382f6a8688953b789041b34a78d622340a8a783ceee0a0ff3c98c0364eab96705ed50d0262f0e0673a98555958888a01b2755cb382f6a868261c04a3850e7332c454d8986038580538e1626370b261430495c5951cbf343709830e7cbf67b94774f684260804275e093b9143c600981) (_J 66 (_V 26 0x10e58bb991b0457664d702f09761ca752886a17208c01355f3798196c91d01302afc0dbce38d447445608ba6ea6c517516f4b315826c84583f6a1995677e3f78440baf0172bfce0887227f6a7d6c2eae1c7e56b4419039241190aaa1160fda866559df8fde1102ea45eee8dfdc42074efe54300ba80a8be2480e50e9d1ecba502e9404adae0cd1b694205b2170ba427c3f94391fb1129f4ce882e841961219178afd08b5e1a44b950721977cd414d2bfe392682e51e18e0e28b81fbbae39ef80b9217bba37f71081d3bf950c02e3c12489466ae98191f85f690b8d25495688804675d47e8f702e30cb090c8bc57e845af0d220b8b0ae7df3971d345f1bb3de82e2865848645e2bf422d786910b8712065b82eb64ab62d85be02e1906ddea07bd750f6c6e541cb8573f8f1822056cb1440e6f82e100a49c2ea8e8321fb26b18d40c82) (_J 66 (_V 22 0xdd52a5df1ea1a7692f3ea67b366b3b08b3b44279170ce3a9a56faabd5c00ebf019354e1ecaa65a469d094ca8a36f580dd637edeae03dfa7261f10cb801c770461d55c951d902a1ebec36defbe5dc93b3973d51c3fb7c49efdb80faf0329272d2bf580ae90965449883683c212c553e2c1c35d6fb12b3cc0d9d014fb83382c42cf75281e5274e38003e6c8a0ca54f1be6805fda4c907843e980f961ccfd320d5e81f35da9dde38ffa5f03e5408caa3bd08d57ff6295f42bfff7c4181091497508ff5eabc65b124302178a8c003e3d48c9c68865d4044c61e88e053f5960f8d017fd209a1030920fd081f28c5a3a56042300b26ab6e6e439eebf943ebadb3ab830108b01e32c4294e1a6c14f7c0bf9a4edb1404221ccfd320d5e81f35da9dde38ffa5f00f874cbd764c6a70dba0d6763e466702a03e197b0b33bf60b62b52a47aba1df737c0f85451a57de9d6a6e0cb64703d2749e0a3e0c3df53d70d09e556cdae280eb484ebbf9082) (_J 66 (_V 22 0x3e3f3ea6c09d771595499ed2a74e183f0864f01c0be92da24a73550a45e523a0fbfe43352a65171299bdbb1a61ad036f4ddcc297a44b217396f09d69e40db8fd7137e060ec0c2eb49b703b7036ddad859a1fb854cd9b2997c2272d0c37810af01c7295321f49b3d26faba33a82c3a821d2e77cbcd1eac234c65c5cce820e9dbcacee5a002387b83d21d957b5b9843e6c4da85640a036a5595e1a36230a9d6561096103201834c4dba52b2a19ecf91da05e1425404f25fc286042f013eb0a4f3b7cdf0dae119129487ee1acbab4992919dfa27d3cd6e0423cb8e7f018fb1573536a40d997aced533908dd7d7d915a6dab64c421f1a663365e9964230064574e7f24cb4553979a2cfdccfdc476118b010fcd2de230bf42b8c95bbd7aa526e2d0462103201834c4dba52b2a19ecf91da05e110872b2ae25f3a1b07d40aca883091adf9704218d5195629326f297e7381145ba5c08b45085270dff0b7e8bd923157511be4546d030420c22d7da77d2ea85dfaf3ed92eb9c9d75fa1182) (_J 67 (_V 26 0x912a1b5888200677db82b0c2b7e46300a74ccc08c20808b8d31837d2bca5e82afc5f5391427e29bce08b30ab464186c2b282232c3682ebc0420bccaffbdc312fe67d0bab0ab464186c2b282232c3682ea411480b65d8988d31671f00ba847a30c18825ad92168ac2a980de34eae4e137510379a00ba526640daf00af5e6570162a907c0a5e5d739679ab91b6c0ba31ad4cb277e5173fb75a2c82e840949a8c8bf6af6eabc6994b951487630783ec714aa3f4f02e480e18787c836554db4280a90113bf4424e1918ca00b0e02e380553dd3877c33e0629e880b8d0d8e3719cb69e76a4b85ba2e304a4d4645fb57b755e34ca0b8b0420bccaffbdc312fe67d02e282526a322fdabdbaaf1a650b8706311b307f9ca49c7d9bb82e18527862de58b942dc1a1384b852750c47afc3f8be593d5782e1395f27a97c7fd3ad8bccc00b82) (_J 67 (_V 22 0xf49849d48a86fea00c3f0a5f7c370c89838224e8f0621be6cbba7440dbf01ca124a9c44a36a8aeb2ef832f408b22314b30159d6c3235640cb7010e607aec0cbffd62e269a7f31d703ebc045b7a4a11124b34af69a834d7e0ead01971435abb89702b2648529cc367bc635c97b1ac99e931c39cf20c9d017fcba7c469026ad5fb7cf7d1c83a6c8bdb8a0a8ca8be79c359cf58e380e962138fdfc7a8376e70fa13bd068d93a540d13d8437137e6feee669b3d609700f91d02f9793fead9d117ff0799745403a3d5e17ede8718d52f216b43b4d98e8e8d0196eabd2d2d114cff0702c1923abe3e300bcd214c2301a9478aa310d0e98c20f8b01e9806324ec4e9aaa2bba55b71c403e22138fdfc7a8376e70fa13bd068d90e874d11ef53b949800d94fade74f9f03a19c8163760e4a346a4c16832365844e8510c023a85486bc7a7ff77011f313603e08e22e0ae7575286fb62379f535a80e81) (_J 67 (_V 22 0xf49849d48a86fea00c3f0a5f7c370d111fd6c796b33c63fb40f4e340dbf039648c2ba200126ae86fc6032f4115841063e01a89ee38c71e0cb7021d638fc90a17485ba763b88785283ebc08c530a930feaf6607ba799bcbe8ead0333578d3d83f7f2eeaf0ce3aa3678078ad8257c637fe4cb46b9a128d9d02ff6f3bbd9c2484012ba8e33ee63a6d1781edbaac80a270f561e5007320e964270614eb74266bd2a81120cfbac3a541a36f4b2a557f04eba8f831a3cc320f9101a1eb6d0be00e07e358b8c0b003903e3ebbda391b77fbb1b53112bd1ef94ce8d032d680b0b35aa24ed5bfa991d7d9b3e301797272a0c5755b9d2bb7cc7a5c140f8b03d246c00d5bc2388b5ad6a18192f03e2004270614eb74266bd2a81120cfbac0f879a03b0b17581c61474e2b38a4c4c3a1b9060176ce3ad9ab0905ab79b2e04e85217eafabbbfdaca2299f31f4b752b43e09bf96c4b64eee7c72ffb03e1b64e0e81) (_J 68 (_V 3 0x19110a4fde43c280) (_J 68 (_V 27 0x2f551c397ec2dbb707d42a145fc48f8fc404ee2a6daf4ecd860b878f8325e83b0c0b3586c8bb4da83930c53cb9dd6465110bf0961a98e298a5df8ff9b88ed7cbe3ae41c6e669e1025733d4adcde4a7d9c5623711af0b5bcd8ea811b36448db07405b380f7242ae21368abf8351a2cda9115c111a82e5610a9884da2afe0d468b36a44570446a0b95842a27c14f734c3df3defefe99613f44360f10a701f3c75484e30ad53c85a53f0fada2a798468c049d4b81f44730e0bd98faf2250ec646511a120e5bac4aa2816f1cfaea5bd22518f3e8070fe3923f8a6be400d333218ab9218f9f1f35b21d35f73d80ade9884d11c63a7607ebd121cecf86aa02ffa53cd660e9c144d910cd551f1411ecba58ab104b9c4425bfb2bf233cb92716d22459a34513a69c509502ea81e3100bbcb149558aea1c0c45c0a84644232c5b53161c42cdc376a5d0733831a91118ed9f23b19571f21f37041a765f753b68f4234152859a6a2f30d51232ee78c9225961ec918c091295d31b41a01469f3ae41fe50b6fc40462c0470f7bacea9ecc63ebc8c3656b908a2e118803fb2bf233cb92716d22459a34513a69c4461c06975c67fabcd362e538947b8d1b9a7e011860813d960ed956525e9c1f3185fd6f41f59461589a1024e27cbfa70434dabaae290325481182) (_J 68 (_V 27 0x5eaa3872fd85b76e0fa85428bf891f10c413b6530ef696f8462f655a5829b83b0c2cd445d86ec347609b759661227c31d10bf2586a62e862bf4d2f422b37746f83ae471b18c7469e304a91228b54c456316bc211af2d6a6a54b29e2dfc00ee7d15fb0e8ef842ac0883f3efe17da89f402cb7741f12bace811a90220fcfbf85f6a27d00b2ddd07c4aeb3a046a009ef474287129a0f20342b5cceeb2f46411a707ce4a468eb32fe75028fd7fc7268092a0468c12733b32689042ae6060e2d0edfdea14c11a183890d3c37d819d2caa4722e7c3a233e81c3d51d97f1b69488ba514d8846fef0f9f7cbff28388c7d82e886373cb3c763a7408415e81941fd7ddc7c4dde865caf8f9c512d7ccb7cc373d5ae9567b0d4d7e69442580fec134a5e1bc7b0522f9f5b2c0eb38ca51950ba7e964a04f1d4658f97a26770890f66046448c9963c2761ed186385d084deffd5217c118e036792484da7f4620453f26ebf24c8f3fc4634549d91f51051365cc9ff8a554a0e18851518c2448a367dd0a3fb653eb6a6203c135b560462c11c1f34c834ac156be30aeaeae8f3a70611880fec134a5e1bc7b0522f9f5b2c0eb38ca4461c1a5cf7f83def56a00587e630345855fd91186204ddfb03511e8f5eee61ea5d578e9912646140626406fb34f7b36f775ec85c8e99c2d0221282) (_J 69 (_V 3 0x151c2c5025c0afc0b0f40381) (_J 69 (_V 27 0x82462777cfe11a5a5a86e339d588545dfd12c547100902f0632c85776056adba39842843106ecc1c1357171a5c73c3c2cde12ec9310c28547280a48694dcea7365c7786754ba04300c0ba2166772a9fbbfe95b5a97de5906210012bf329302332f25d650f5ca8750f985fcb042ea6c41d4fa484fd0a92938c2809c3bfa2771c6d13afc14975ae0a1859def80ef98bee4bf15bdeaa4ab4674482ef67ac18c608e7e1c38e5a98e1bc192ab0135cd88ce37044a521ab7a54aab0fcaa534484ea404d7362338dc1129486ade952aac3f2a94d1213a801696fca45eada56b51f2b962c723d171612544e9c11bfc68125d194420987dacd9c779246cc54213a3029f3d531421dea10739e33b771d4ce1bb469c4e84141475da001b022e2124e2402c66086ef37d2a0026115df49bd38d138d672dc7f621685c7b64a7c07569b33fd76a206cf29f237608d7379d0e1413961360b7fd7e75d389ce9568a387099fb68d7e5c4e54abaa541a8af8c39a0a651342f289fc5d93f63138e11057e0c1dcf9cb60e1bf8e46875f5b5b8ad4c4e359ea8241e0c5bde14460ea3cb535b14f1b6a9fd38cb4b4df21eacdd36649be14de0a3c11dec707404e2c66bc7cd7dc7cdc5f544b3f0747bc50a96c51813884d82dff5f9d74e273a55a28e1c267eda35f9704e1c81bb5a394a8ccefac3f63fcfbdafd9a2f94e51386a31b7780804ca5921ea72245cbb0b1d4df06c94e141eb46feecefc2e54bc0d990217c1d254af35f841482) (_J 69 (_V 27 0x209189ddf3f8469696a1b8ce756215177f412c50470d39ab79feb884ad0e4a0284e14c74c471006ec739785373fe96d400843ddd6e40a411c2085412bc707ee4579411540da554882ff047000c0b3d61984a4a51388430039ac85a1cb49c213bf03292c9eb352e3f040cc3b7a6926d2ca4446e826c2aad7602a891367d2061d45b67dc8475a97114af0c13f5a0636c935d2a68dce8bc8f9eee95606a4eb4067486f5a7b4e9d8cfcb5bbca1bb05149c88413ab135d94e0f71ebd8a6f621335e5310f3dd598c04ea44d765383dc7af629bd884cd794c43cf75663013a81697d85bcaf93276d747c114360e91c823dce04e9d1c073238d3183143b6f3c46bcc24df8ae76b013a329f56d3cc217f00146a9d44a1b3fa105f975a04e85413841b906cf50b30594b75e5024752b94b52a0260ff9f4bcfeddc84519fc438cc2f4800f344a7c75650c0e44e3f00efff1a268290ef5d22dfe2139601360048b49335598dc9632b25583e131a9d818752540aba25a32a71cec2809532b064be368a9e150a2148e01104dc32ff935a83243b9b2f3824a6bba9f2d8c523419e99007cd572d4157903e69ea4520fccaff602548c0b4ae3efd68ac894a2cae7119751a4f5348d05a8522c066b86a8c7c47720d1ff36e1b23ed1717e83e5c148804d80122d24cd56637258cac9560f84c6a76061c521c081b6ac669109c6585c006cd059efa2b0470e2414860a3158945342125a209f98f86cda9b845ddf4b685215eb352936f22089e4e31bcbb39270c6eb41b5bba1482) (_V 27 0x50b6b4587b95b141a856d8a77cd1a1d451c59b79f2bd16bcdc2a47a75b2cfb52fce34311258c4bff2540d2c84fdac4a8fa413f6d0c2385228079c1078733aa53b0be8c769f443014a839d0e6e079c159dfdf7375f28a9dda7352bf02092cc11ac1d473e0c5ba878bf5e8a742e404f4cc36305b0652108882c47c9f16cb65b77c014af0148fe5f41a7c27d915d0023390f406588c4244eac3dafb1dc4f74778b4170069ab2dc1309a4c6c13a90f6bec7713dd1de2d05c01a6acb704c26931b04ea047f7a4d65cb28b77cc5807b47b561635eae7e13a7388bb85f48d56d94fbfc060dce9f117381b6304e8c85a756b2ac2703030dc80e4f2e32293f8faea13a103bb3f7cb4ffc1b5133fde6520354c7814ac4a801479ccea04672a0acf55e09dfd1618f99f9129f0327723f1aadf3225e2e728bf4c979539ae8504e58ab250570a8380771a25f72bb53a3c091a387813952ccf7636974da23d2635f8eae531e410cf18294e45d5d763dec60ed26c6d6eb3ff93f1e3f395d54938e2355f733d9383acf77cf3c1867033f7288a3684e3780172509456113c42f3f220fc21fb7b2680c1138c0182724a54c5f35ac46b49291e0a4c23b5bfc360522cb0a0fdcdd60d2f849a290e9d8c128a49e2d181388ab250570a8380771a25f72bb53a3c091a387804e1d1fa9f6ec40e3a176fba75ff609015d81e3b3e138601638c0cb6aad60438bdcd96183c13a17ef2eed4521442924fa05faca8cd7e14cc4097b2e9368d70fe6d482)))))))))))))))))
theorem tier0 (x:Point) (b:E8Base x) (lo:0<=e8Weight x)
 (hi:e8Weight x<=24000000) (u:tier0Unpaid x):False:=by
 have l:(-1351)*x.x20+(-300)*x.degreeGate<=0:=by unfold e8Weight at lo;omega
 have h:1351*x.x20+300*x.degreeGate<=12000000:=by unfold e8Weight at hi;omega
 exact _go 180 (ctx x) (_B 62 e8BaseRows (_B 64 (_B 63 (_L (_le (_a (_m (-1351) _v6) (_m (-300) _v9)) (_n 0))) (_L (_le (_a (_m 1351 _v6) (_m 300 _v9)) (_n 12000000)))) tier0Prices))
  tier0Proof 70 ⟨b,⟨l,h⟩,u⟩ (by decide +kernel)
private def tier1Prices:=(_B 67 (_B 65 (_L (_al (_lt (_a (_m (-790) _v1) (_a (_m (-790) _v2) (_a (_m 134 _v3) (_a (_m (-916) _v4) (_m (-177) _v5))))) (_n (-378840027))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1580) _v1) (_a (_m (-1580) _v2) (_a (_m 268 _v3) (_a (_m (-1831) _v4) (_m (-354) _v5)))))) (_n (-757680055))) (_le (_a (_m 100000000 _v0) (_a (_m 235786152 _v1) (_a (_m 117876230 _v2) (_a (_m (-109617747) _v3) (_a (_m (-8219442) _v4) (_a (_m (-71315) _v5) (_m 14681651 _v6))))))) (_n 29183536950109))))) (_B 66 (_L (_al (_lt (_a (_m (-741) _v1) (_a (_m (-741) _v2) (_a (_m 327 _v3) (_a (_m (-826) _v4) (_m (-31) _v5))))) (_n (-323055664))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1482) _v1) (_a (_m (-1482) _v2) (_a (_m 654 _v3) (_a (_m (-1651) _v4) (_m (-62) _v5)))))) (_n (-646111329))) (_le (_a (_m 100000000 _v0) (_a (_m 237373785 _v1) (_a (_m 118670360 _v2) (_a (_m (-106573115) _v3) (_a (_m (-7308465) _v4) (_a (_m (-102133) _v5) (_m 17963496 _v6))))))) (_n 29662870451711))))) (_L (_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-5234375))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256151729 _v1) (_a (_m 128067169 _v2) (_a (_m (-120157657) _v3) (_a (_m (-144) _v5) (_a (_m 25820047 _v6) (_a (_m 18193213 _v7) (_a (_m 33258141 _v8) (_m 6088769 _v9))))))))) (_n 31807600715025)))))))) (_B 68 (_L (_al (_lt (_a (_m (-304) _v6) (_a (_m (-304) _v7) (_m (-25) _v9))) (_n (-12125000))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 300 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 600 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256151441 _v1) (_a (_m 128067029 _v2) (_a (_m (-120157317) _v3) (_a (_m (-135) _v5) (_a (_m 25837578 _v6) (_a (_m 18198179 _v7) (_a (_m 33258007 _v8) (_m 10587209 _v9))))))))) (_n 31853995265905)))))) (_B 69 (_L (_al (_lt (_a (_m (-242) _v6) (_m (-117) _v9)) (_n (-7020000))) (_al (_lt (_a (_m (-800) _v1) (_a (_m (-800) _v2) (_a (_m (-800) _v3) (_a (_m (-1045) _v4) (_a (_m (-800) _v5) (_a (_m 968 _v6) (_m 468 _v9))))))) (_n (-386319119))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-800) _v1) (_a (_m (-800) _v2) (_a (_m (-800) _v3) (_a (_m (-1044) _v4) (_a (_m (-800) _v5) (_a (_m 968 _v6) (_m 468 _v9)))))))) (_n (-386319120))) (_le (_a (_m 100000000 _v0) (_a (_m 238948519 _v1) (_a (_m 119439790 _v2) (_a (_m (-119370773) _v3) (_a (_m (-9012996) _v4) (_a (_m 26 _v5) (_a (_m 13527706 _v6) (_m 18658704 _v9)))))))) (_n 29067594007172)))))) (_L (_al (_lt (_a (_m (-125) _v6) (_m (-57) _v9)) (_n (-3420000))) (_al (_lt (_a (_m (-882) _v1) (_a (_m (-882) _v2) (_a (_m 42 _v3) (_a (_m (-1077) _v4) (_a (_m (-882) _v5) (_a (_m 1000 _v6) (_m 456 _v9))))))) (_n (-392470748))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-882) _v1) (_a (_m (-882) _v2) (_a (_m 42 _v3) (_a (_m (-1076) _v4) (_a (_m (-882) _v5) (_a (_m 1000 _v6) (_m 456 _v9)))))))) (_n (-392470749))) (_le (_a (_m 100000000 _v0) (_a (_m 233455696 _v1) (_a (_m 116694557 _v2) (_a (_m (-110538778) _v3) (_a (_m (-8971774) _v4) (_a (_m 30 _v5) (_a (_m 14906040 _v6) (_m 18680457 _v9)))))))) (_n 28932027003105)))))))))
def tier1Unpaid (x:Point):Prop:=present (ctx x) tier1Prices
private def tier1Proof:UProof:=(_J 64 (_V 22 0x100dad0693c00942300133387b4210f207bf01a4403e11341af419553c49e69db4788aaa4aa07e05b01150c2294109c9d0ab06769c08a4b7f9b1a32e794cc8228c6554f1279a76d1e08a1010203031c3dc5ac22600ac08040a59dfb06709971c7fe3d323716b07225407854de5f076d193a0994084e4e855833b4e02236abfd5bcb52a208a888ce3ff1e991b8b5838222cfd545ae302290cb088a71ff8f4c8dc5ac1c221dc7fe3d323716b07088601cb28e4bb73ea66ff26140f6e1b6d017d3904309830dd7a0182e809258cc26081680630716bdb980881) (_J 64 (_V 22 0x806d68349e004a1f00133387b4210f207bf01a4403e11341af419553c49e69db4788aaa4aa07e05b01150c2294109c9d0ab06769c08a4b7f9b1a32e794cc8228c6554f1279a76d1e08a1010203031c3dc5ac22600abe7e8b04cb8305489971c7fe3d323716b07225407854de5f076d193a0994084e4e855833b4e02236abfd5bcb52a208a888ce3ff1e991b8b5838222cfd545ae302290cb088a71ff8f4c8dc5ac1c221dc7fe3d323716b07088601cb28e4bb73ea66ff26140f6e1b6d017d3904309830dd7a0182e809258cc26081680630716bdb980881) (_J 65 (_V 22 0x806d68349e004a1f0407515b1f59a2e07bf24cd380e8616f409a795f89c82a3088aa3ec14ecff95123b422940654b646b22bb2408a4461d62b55ba3efb8228c269e57e2720a8c208a10124ba4a7ba876142260047952e1dea0a408909970adc88b7b012f7692256ddc085ce76c86660894032a5b235915d920223504acd13881c731d888c56e445bd8097bb48222c608bdbb61d1a5e5088a2b7222dec04bdda4221cadc88b7b012f7690886aefd7e3a14bfcaf1221406243e771dd1fcd36898301c54db3e62e6603a22608089356c8bd0ade80881) (_J 65 (_V 22 0x4036b41a4f00251f0407515b1f59a2e07bf24cd380e8616f409a795f89c82a3088aa3ec14ecff95123b422940654b646b22bb2408a4461d62b55ba3efb8228c269e57e2720a8c208a10124ba4a7ba876142260047852070e376807fc9970adc88b7b012f7692256ddc085ce76c86660894032a5b235915d920223504acd13881c731d888c56e445bd8097bb48222c608bdbb61d1a5e5088a2b7222dec04bdda4221cadc88b7b012f7690886aefd7e3a14bfcaf1221406243e771dd1fcd36898301c54db3e62e6603a22608089356c8bd0ade80881) (_J 66 (_V 25 0xb1506c7b876d55af07690f0cc2fe163bd564ae7fbd802700b5e4302bd6e322bcb50720bbf0657bc725bd6833d8026d8056fc2f6c479827d2924b8bb2276f91a33160007b9c74e13432bc1639484f1211424cc587ca40cab81f4b39946f29b502508682ea89dbe468cc58001ee71d384d0ca9048a0be1ab78a111c8b06a42329895d2bbc355751456eab6d5b0ca50308701fd7a0a2c2f8c5b73b329249f0a3416a2fe581121b1100ca1110572ba1522c8517ccf171b32550b9e4b34a59d95c412bdebd0c94013bd7413c093ac09fc53322b8364838575aad133294e766481198c8d656f6f546cf967bd511d32eb323220ae5742a4590a2f99e2e360c8b1ac7a52a71091b60ec8a1ab4322910572ba1522c8517ccf171b0c8729f3eeeec4495161d0764314321aaf83be5fedd422a7eb92c418c85012cf77a4118e7b795dd20d7e036101b677a770f81bffb0b0c217cf0d82) (_J 66 (_V 22 0xdd52a5df1ea1a7692f3ea67b366b3b08b3b44279170ce3a9a56faabd5c00ebf019354e1ecaa65a469d094ca8a36f580dd637edeae03dfa7261f10cb801c770461d55c951d902a1ebec36defbe5dc93b3973d51c3fb7c49efdb80faf0329272d2bf580ae90965449883683c212c553e2c1c35d6fb12b3cc0d9d014fb83382c42cf75281e5274e38003e6c8a0ca54f1be6805fda4c907843e980f961ccfd320d5e81f35da9dde38ffa5f03e5408caa3bd08d57ff6295f42bfff7c4181091497508ff5eabc65b124302178a8c003e3d48c9c68865d4044c61e88e053f5960f8d017fd209a1030920fd081f28c5a3a56042300b26ab6e6e439eebf943ebadb3ab830108b01e32c4294e1a6c14f7c0bf9a4edb1404221ccfd320d5e81f35da9dde38ffa5f00f874cbd764c6a70dba0d6763e466702a03e197b0b33bf60b62b52a47aba1df737c0f85451a57de9d6a6e0cb64703d2749e0a3e0c3df53d70d09e556cdae280eb484ebbf9082) (_J 66 (_V 22 0x3e3f3ea6c09d771595499ed2a74e183f0864f01c0be92da24a73550a45e523a0fbfe43352a65171299bdbb1a61ad036f4ddcc297a44b217396f09d69e40db8fd7137e060ec0c2eb49b703b7036ddad859a1fb854cd9b2997c2272d0c37810af01c7295321f49b3d26faba33a82c3a821d2e77cbcd1eac234c65c5cce820e9dbcacee5a002387b83d21d957b5b9843e6c4da85640a036a5595e1a36230a9d6561096103201834c4dba52b2a19ecf91da05e1425404f25fc286042f013eb0a4f3b7cdf0dae119129487ee1acbab4992919dfa27d3cd6e0423cb8e7f018fb1573536a40d997aced533908dd7d7d915a6dab64c421f1a663365e9964230064574e7f24cb4553979a2cfdccfdc476118b010fcd2de230bf42b8c95bbd7aa526e2d0462103201834c4dba52b2a19ecf91da05e110872b2ae25f3a1b07d40aca883091adf9704218d5195629326f297e7381145ba5c08b45085270dff0b7e8bd923157511be4546d030420c22d7da77d2ea85dfaf3ed92eb9c9d75fa1182) (_J 67 (_V 26 0x118966e4ee301970c42b5d2f0c20d76b77028178c7049c2028eb8c654946c0c0b0d7f2efc21188e9c6dd8821bb49b50c0f9d9cff67d15f3a022ac8110e8c1f1a76f4e840a47b00caf344c3e7e2eee8945c73be82eac09ce4bb7a8ccb9bd155b3b80ca901057d3876eaa8ae5ce42b8832a2dc2b6ae6910b81d0e546b0ba514edbd262e647ef82a1a382e90048fcf3d7aad3febb9d1db80ca3054fbe58d0c439f1163c15903285d01019dc6a8ecacad24fe0b9a0110dd44f452dd51f7528d0b32543e3028052358f781a8c5a0ccc92f907e9de2583202c54f82a401182e5537fed92b2a38dca54c8e067013634aa003d3b50d5c063230221ba89e8a5baa3eea51a160c8b0384ab266d41ca9720e432ac3228110dd44f452dd51f7528d0b0c8703ed43a3699fa7a9ac72aa7c321826f6492d0200262d4f7104ecc850938b6a50379e7716c794e703211e8a8ef2ffac4f7c9706330a4c82) (_J 67 (_V 22 0x238f828807a788f86db857dc330d3b2acbe1a8a5c543c2e0abd3fcc6f7b93f12235b6902adc9068811f8a5084a8be5981d6c0daf1da432bffcdcf8557cbff66032b4ad2c1f6d3490fe4973d090b9e218c55d1dc661ea482ab302e74dfd64b61f3e22bdb0d252f60c9b04d4993d983b1a69ac7480bb703658130a33767f581b9f9e5fab6a4cd95890b6a9289c4cd7fdebe329bd0364465cff794a10439321558284f00d8f0c4078b7ca2aad89e353ff00da3634e54678b28d9bedebeb56562ed8d8c69b4c84b51eba906ab1e6114b8362d0e8185794cedc71db97c290080d88130a33767f581b9f9e5fab6a4c361c2ad0d226ed80746b84a3ea2a80d860ff1c4eff9bfff00359825ed8f36145bad016df0a04167ef327c4d80d84025f7ed97718fc326c4b2c3a2ee03a08164832be1990cd63c3f69a0080d81) (_J 67 (_V 22 0xbda80d8028d2da82492c7f4330cd24d308d6f9248270080abd2a773812d8d1605501e82adc6074566ff5d794a21a002516e0daf13fbd2bf89efd4199594af8632b474bf121ba6758818653718b9e165a85f3df32771de2fef62e749531002bf62e8de8a62b9688c9b03380dc17f5e129f8a31cfd3c836580cb17cd7a5d166eabf60da1dc8d955b7a26d731855e6f02a3f947483644444387704e06cd33563cf920c0d8f082a8079dcaf5a526d439503c9363498cd216dfe9996bbecd961bfa4d8c4673ba4442c7d28f0d7b11d080362cb4430253dc9412e63ae57653c0d880cb17cd7a5d166eabf60da1dc8361c1c8757a4d582aff5ac8bd484d0d860aa28d755db5cadd5d3d90b20d36143cb1bdf376d27f32a99ca83280d840194fe4cbd1e794db0183713501c3a080eac21792213f7663cdfed78a0d81) (_J 68 (_V 3 0x191109cfdbd24280) (_J 68 (_V 26 0x107f66b30371034468aa20cdd55741404313115b59aa32b3c1e308678c3b6e40ec338476f97f30894c9efdc8f5a8bdfffd842fc0408d04803b93792563fed36d92640fb8dc02d2d85afabc42791c59444be2e2763046bc0c3baa6013d76d5d5cda7a5f0e48eac4464f1f2775dc21996b34790a97fcf574046a5235029988537d67bd814a017c4484548611a837d8f164fb5d4747046dda71652477c530469e207d4f47ac2dfbc657165fd55cf9e3bde11a1037033d6d9cf9e2620dda93c53c52f3e8009826e8bd274e26baf860840eac0126109f0138c1b84a0e19b263621f570f6879884270042d4145a3c932d7abdb386c963590275119621d668b3610f954adc629c63a52bd242724655e77a7ec6a753fe447a02c4d4c336d7a241191f8f3b8dc4194ff6122aee446f45a3aaf6846385f4836b295cedb4b2267c8c88a6236252118da82f2e14d4774007d65a9af2f8d4f262134630047546a83b16f37126f250a264dc682a74a128b0e9e6473bd4031f2d97f457c0dbb78899846221d668b3610f954adc629c63a52bd2427211873a65a38aac582e58ff3694bb7a90266ea4461bea4509b3b85a6bf6dbb6b408be3b3d090d185104c27208e211ebe7063af4ade7adf755c460c32d14630a166989c2eed527fd4e2c5d1a131282) (_J 68 (_V 26 0x317e34190a5309cd39fe62698005c3c04310093303aa876fcb9992735b9323ca40fc3a8c99eace0b5086b97ec4c55199bd87842fc0c1a70d54114fc7829866619d2c240fb80293cef2237cf4273ccd69917d5dbbaf72b04abc24b5564d2c37ce1f5c8a1b7a7de8eaccd3bebcb5235d9b0183f3ea1f6cd25f84046a76a28394d1c06cd42a6a90e4524193a07e11a8a79583970a639e7d59845c36103278f8f0469c0661e01aedbe15a4009a71d2bb4d5d9b0b612a10a4f25ef870c8befa4009221f1597b3e801c82172565f81fcb7fa82d815b88c96109f03aaebaa85be636e7771af05514e2dc842700c835cb20ad4aeb1f0cd08e177b8fbb191196657ed536ee2a6ece0500c30e8fd885a922465405b4d49f4f66c3d9906958c51bb730a7e14129102ea26dd67268878180952f44cda2da4a1084a391dc43a2d6e2a2b950f0ab1a5383522e7e118d01f872c0eda186c308bae27ce659cdbf75ff4a300d5f09b89a5cef677bcb4ede26872e78da2128b2bcbc46f25e8636ecacd9f15230770ed7846200657ed536ee2a6ece0500c30e8fd885a9221287af29a0069ac03e60f3ed4a4a68828c4ff446180bbe020daf9920ed016d05ff7060ec397b1d28530f930aa12038f87ba22b42e5c02517c4c460c986ba0ef572665921c08b41c298aa3346ff1282) (_J 69 (_V 3 0x191144cfccdc4280) (_J 69 (_V 27 0x1c3d0f7c7e0314d3681b542ffec92cf4f11c5064b7d6dcec1f4d6fa04b6e92b18a83f10d2b850946beb2afa9c12943c562770fc3258446e5c0169f2f7a1a3b29e2eaa59f2446fde740aa4a4e5c1bbb5d841b4b02c9d0fb860c8c2eea1c91039c5a575ae2ecb530cd74c4abc2a60fc7930bad8a6ec6e5750223c901ed91ab7f22f56b923089f4c54b05f066b5b05c8846a5fc8bd5ae48c227d3152c17c19ad6c172211a8945373a82a8df6483b82319877d3f86bf4469c0748ab64d4601d3cb0a2f701c5e268c54d212a30113766913bcbe803d00cd3788de89a8c87c4a8482962cb5e24c9ded25bc1911a187f69d0a001a0f927fcdcf4de0a295404a074c7cd26467e8043eb8435d3115cedba2bc88d6878f9d013e07767a34058addefa0e39f9cc88c72f44a5831484a3148afd024c3f0f7f41064fc5a8bc929531f46e27a2023416bf8e28fabde8138280244a45960ec6af79bef1aff103e6bd2526cdfba72128e0a3905fdf41b9ef336f9bafa8b5662c16b534a3507738eb67d85b3f6a7751e5099fdfb656f8928c73f4fcdd4037ede1aafcbc5adb5cf06360e84a2c4591a1eabb6136608c6b31caea4bdeb9256128831484a3148afd024c3f0f7f41064fc5a8bc84a1c5963c7cb774f6ecf08acb6e5bb339207b2612866a00bd4b940ed68848a951b2a2b9444463a84a1414566b5e597e8fd53636baa047c18ce492d2e1382) (_J 69 (_V 27 0x152dcb9d5e824f9e8e147f23ff16e1b7b411c54bc411426be716c90fc1bc49736e083f1009de1bf5803df76edb809041b4d4afc10c301c229676ab4256560db0f1c77dfb6c4d2404afc16d707f4566462f147f370ada245c6810b80489380697f26352e06a1c50ed7c6c0f9d99704ebdfabf688f1014f93cc478e6876d7c14a0211ab05f03e39ad303eebb64d6ab39648743de0604aa417c0f8e6b4c0fbaed935aace5921d0f781812a806ed9dedf4b8496854afa726d9ff324830704a9c5718e5f896c39ad671c4c79f46d1538b85812a30cdddc27a1e888540afd11da7047a68610d04a840619d675f3023e2b5b5317d55ebdc671c11a0138b011cb7caac6547d93d069ad155119c467c1dde07777c3cf0403d485c042d5d2bc109d0ee6a9d946d9ff477f9940becbaa16ea2f304a5a4f480520c8815ea8046654eda632bd5309ad29502572b460f082aaf744c53c5a884d0f16da1804e441303ce32cfce845e4f04105b22e1656842dba138e7aa45991fb3b97fd4734e6f2e7738f2988644a340c58b952b14bd18da19926a082aeb8ce6ccc6138c056f2d542370eeb339032e344a6fb2bb74a7f84e2f427527877fafd7a3e98629bc8d35033a5281288024f480520c8815ea8046654eda632bd5309ac4e1c043079585b26dc41123de218eed13b79fef20138604f7d313cc04b3a931ffc0605075276d3904154e14f40247e2c42482074804c0eb01958725129001382) (_V 25 0x60550be756acdf4bb1e28a589d0e0fc5c9fd92f98604906fcef9c9f400003b0859de52b048f51c143c6f09a970b303410bf0156e079d5a3bac729b7b9051036e006a9075a6e08920b83fe9265f6b6b64e64412af65a0aeaa60b373cc7693829b06a0d80442bbfc994950146c6711528a724bd0709b410ad0ed93ade4ba48ec1dbe9d2598e383ab005304700e7b1db64539bb3cfd62dc3edcc012a90136d9beab2461e8f75a0adfc58cafce86404aa2e6a1f9d0bb1b50e9131d1e21da483322011a7155f92412899542141c8b16fcddb602bb046940a539d875bba79314012a2db8e90fa0900812a1a6bddc7ef0768a3729697097990f043e78b6ac7b8da2f3c113d062ddb4dcbfd57ef519526ad813758f3d985a137baaddadd2061404638888e235c3ca95d21271359adf85ce48d3918ddc51e8e12bdbebbb06694ca774ddf8774e463005b563dc6d179e089e8316eda6e5feabf7a128b09af1580dcb18848f6fdee09b4b2a93d68462adab1ee368bcf044f418b76d372ff55fbd11873d087ef8b5c2a5cb5f351b0f19e78cf958461804ec6a1e93958d079f2d10ac27b2bd030dd52850f2dead57ebafcd16308f8a5eea9095d3b684a0999ad0821edc94954c1a13461047992f2a1181)))))))))))))))))
theorem tier1 (x:Point) (b:E8Base x) (lo:24000000<=e8Weight x)
 (hi:e8Weight x<=36000000) (u:tier1Unpaid x):False:=by
 have l:(-1351)*x.x20+(-300)*x.degreeGate<=-12000000:=by unfold e8Weight at lo;omega
 have h:1351*x.x20+300*x.degreeGate<=18000000:=by unfold e8Weight at hi;omega
 exact _go 171 (ctx x) (_B 62 e8BaseRows (_B 64 (_B 63 (_L (_le (_a (_m (-1351) _v6) (_m (-300) _v9)) (_n (-12000000)))) (_L (_le (_a (_m 1351 _v6) (_m 300 _v9)) (_n 18000000)))) tier1Prices))
  tier1Proof 70 ⟨b,⟨l,h⟩,u⟩ (by decide +kernel)
private def tier2Prices:=(_B 67 (_B 65 (_L (_al (_lt (_a (_m (-790) _v1) (_a (_m (-790) _v2) (_a (_m 134 _v3) (_a (_m (-916) _v4) (_m (-177) _v5))))) (_n (-378840027))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1580) _v1) (_a (_m (-1580) _v2) (_a (_m 268 _v3) (_a (_m (-1831) _v4) (_m (-354) _v5)))))) (_n (-757680055))) (_le (_a (_m 100000000 _v0) (_a (_m 235786152 _v1) (_a (_m 117876230 _v2) (_a (_m (-109617747) _v3) (_a (_m (-8219442) _v4) (_a (_m (-71315) _v5) (_m 14681651 _v6))))))) (_n 29183536950109))))) (_B 66 (_L (_al (_lt (_a (_m (-741) _v1) (_a (_m (-741) _v2) (_a (_m 327 _v3) (_a (_m (-826) _v4) (_m (-31) _v5))))) (_n (-323055664))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1482) _v1) (_a (_m (-1482) _v2) (_a (_m 654 _v3) (_a (_m (-1651) _v4) (_m (-62) _v5)))))) (_n (-646111329))) (_le (_a (_m 100000000 _v0) (_a (_m 237373785 _v1) (_a (_m 118670360 _v2) (_a (_m (-106573115) _v3) (_a (_m (-7308465) _v4) (_a (_m (-102133) _v5) (_m 17963496 _v6))))))) (_n 29662870451711))))) (_L (_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-5843750))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256151984 _v1) (_a (_m 128067292 _v2) (_a (_m (-120157958) _v3) (_a (_m (-152) _v5) (_a (_m 25804507 _v6) (_a (_m 18188811 _v7) (_a (_m 33258258 _v8) (_m 6084982 _v9))))))))) (_n 31811229692401)))))))) (_B 68 (_L (_al (_lt (_a (_m (-912) _v6) (_a (_m (-912) _v7) (_m (-75) _v9))) (_n (-38000000))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 300 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 600 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256151526 _v1) (_a (_m 128067070 _v2) (_a (_m (-120157417) _v3) (_a (_m (-138) _v5) (_a (_m 25832398 _v6) (_a (_m 18196712 _v7) (_a (_m 33258047 _v8) (_m 10584746 _v9))))))))) (_n 31856198373735)))))) (_B 69 (_L (_al (_lt (_a (_m (-920) _v6) (_m (-442) _v9)) (_n (-40516667))) (_al (_lt (_a (_m (-762) _v1) (_a (_m (-762) _v2) (_a (_m (-762) _v3) (_a (_m (-997) _v4) (_a (_m (-762) _v5) (_a (_m 920 _v6) (_m 442 _v9))))))) (_n (-394865548))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-762) _v1) (_a (_m (-762) _v2) (_a (_m (-762) _v3) (_a (_m (-996) _v4) (_a (_m (-762) _v5) (_a (_m 920 _v6) (_m 442 _v9)))))))) (_n (-394865549))) (_le (_a (_m 100000000 _v0) (_a (_m 239981993 _v1) (_a (_m 119954547 _v2) (_a (_m (-119881568) _v3) (_a (_m (-9093066) _v4) (_a (_m 26 _v5) (_a (_m 13088938 _v6) (_m 18424328 _v9)))))))) (_n 29117288750901)))))) (_L (_al (_lt (_a (_m (-488) _v6) (_m (-225) _v9)) (_n (-20625000))) (_al (_lt (_a (_m (-858) _v1) (_a (_m (-858) _v2) (_a (_m 62 _v3) (_a (_m (-1042) _v4) (_a (_m (-858) _v5) (_a (_m 976 _v6) (_m 450 _v9))))))) (_n (-418667905))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-858) _v1) (_a (_m (-858) _v2) (_a (_m 62 _v3) (_a (_m (-1041) _v4) (_a (_m (-858) _v5) (_a (_m 976 _v6) (_m 450 _v9)))))))) (_n (-418667906))) (_le (_a (_m 100000000 _v0) (_a (_m 234980526 _v1) (_a (_m 117455968 _v2) (_a (_m (-111552907) _v3) (_a (_m (-8942437) _v4) (_a (_m 31 _v5) (_a (_m 14622879 _v6) (_m 18806297 _v9)))))))) (_n 28958981574468)))))))))
def tier2Unpaid (x:Point):Prop:=present (ctx x) tier2Prices
private def tier2Proof:UProof:=(_J 64 (_V 22 0x100dad0693c00942300133387b4210f207bf01a4403e11341af419553c49e69db4788aaa4aa07e05b01150c2294109c9d0ab06769c08a4b7f9b1a32e794cc8228c6554f1279a76d1e08a1010203031c3dc5ac22600ac08040a59dfb06709971c7fe3d323716b07225407854de5f076d193a0994084e4e855833b4e02236abfd5bcb52a208a888ce3ff1e991b8b5838222cfd545ae302290cb088a71ff8f4c8dc5ac1c221dc7fe3d323716b07088601cb28e4bb73ea66ff26140f6e1b6d017d3904309830dd7a0182e809258cc26081680630716bdb980881) (_J 64 (_V 22 0x806d68349e004a1f00133387b4210f207bf01a4403e11341af419553c49e69db4788aaa4aa07e05b01150c2294109c9d0ab06769c08a4b7f9b1a32e794cc8228c6554f1279a76d1e08a1010203031c3dc5ac22600abe7e8b04cb8305489971c7fe3d323716b07225407854de5f076d193a0994084e4e855833b4e02236abfd5bcb52a208a888ce3ff1e991b8b5838222cfd545ae302290cb088a71ff8f4c8dc5ac1c221dc7fe3d323716b07088601cb28e4bb73ea66ff26140f6e1b6d017d3904309830dd7a0182e809258cc26081680630716bdb980881) (_J 65 (_V 22 0x806d68349e004a1f0407515b1f59a2e07bf24cd380e8616f409a795f89c82a3088aa3ec14ecff95123b422940654b646b22bb2408a4461d62b55ba3efb8228c269e57e2720a8c208a10124ba4a7ba876142260047952e1dea0a408909970adc88b7b012f7692256ddc085ce76c86660894032a5b235915d920223504acd13881c731d888c56e445bd8097bb48222c608bdbb61d1a5e5088a2b7222dec04bdda4221cadc88b7b012f7690886aefd7e3a14bfcaf1221406243e771dd1fcd36898301c54db3e62e6603a22608089356c8bd0ade80881) (_J 65 (_V 22 0x4036b41a4f00251f0407515b1f59a2e07bf24cd380e8616f409a795f89c82a3088aa3ec14ecff95123b422940654b646b22bb2408a4461d62b55ba3efb8228c269e57e2720a8c208a10124ba4a7ba876142260047852070e376807fc9970adc88b7b012f7692256ddc085ce76c86660894032a5b235915d920223504acd13881c731d888c56e445bd8097bb48222c608bdbb61d1a5e5088a2b7222dec04bdda4221cadc88b7b012f7690886aefd7e3a14bfcaf1221406243e771dd1fcd36898301c54db3e62e6603a22608089356c8bd0ade80881) (_J 66 (_V 25 0x34af55656c53aff97a0e90bc204bbe44ab40d6da00027035e5e15c10844fc7ff0e0abf1b0ff0d6dd2cdaa022f019dd11fdcb43756bb908ab2baca65a0c6039a01a2ff6c2ebc69b49a57ba16ae81050440bab026ab3951aa7a674eaec382eaaeb299683180e68068bfdb0ba915b89191116012eae7578e2e9ac7d00618a5a31f2e5353d0ba50e6d9dc8f18898d97f0add2e900ae302e63a90c82069313200ca150f8f676a85923622248f52e5404f675a2e34af6b5db7a77b0c9405dd8501ca8f511746169f0832490c02393b46c5ba203cb9a8b8d01e29b55a996a269f87b280d32300a1f1eced50b246c44491ea0c8b7f65f5f1faaf3a5563092c2e28050f8f676a85923622248f50c87c795dfc6acf7c53d3ced0c2e180cc5877c1dcd01eac7f0aa48c85059aecb97f06dfb77dc0cf2032108256524038935966c8d94510c82) (_J 66 (_V 22 0x17c63b354ab9ef21dec0452f087d84adfe2c2c4278689bd3dea3d5d0b4ba3de3426dc3b6f94053ad0d5d4ace0ac80caf52b94b4bc1118d2ef82680625b8cf45b453fdd8f40a9d1ccdf7de12da7e1dfd83802e6c0e324e703f72f5e6b5e16a80c96029174ce67a7a71d6fcee4f0325406663b7eaed04eba8e673400c935183797dd2b6bb0746572ea032441936293a1445b4c38cece000c8f080fe9425728fd86d8e787e83234950374c617109142766fc780c8c463bb8fc1b4f9592fb0c1c40322cc6c04a237849729df253d300c880a45d3399e9e9c75bf3b93c0321c1f61d1d31ef6f24682ea9d80c860a5516d02fcf708c9a263bf032140afe5c38622eb4229bac9d60c84098e6d8b1ee587dfa522c3a2320c05f6b07fc8ed8382531c372c68d82) (_J 66 (_V 22 0x1abf029bf4112d061a984da330811a6e1c060082e805980abd08b50969222122d3f4022adc085bb0d0bc455e11e84f984200daf0ba2277ec81373a6b95d2a800dd4fd6f80ef8245170fb8b9d040cb82edd7234a21ec25d4c326dff1860d3ce42f1ec17d6bad0c965c7051c2ee498bfc05522f013254e64556994e2c81a531d402b8c930b765a8ef8cbb41c160c6bbb9836478b66f5eebc9e8290d269d080c8f01223ad1186536dcc93a274f4d363414f4428a92ae8aefa63d88ebb8d8c09e057e0fcc436ae9a7e0105e0362c1bf3554b9547a93ae94dbe3760d880171c1470bb9262ff01548bc04361c0469caf489956b026741a5e710d860173e6ba36b21cd41b2ceedc7f3615831b6c9fb07ea4d203342c98c84015a284cb568eb57dc1f822c7e360cd6bd3fba056c40f421e064dd38d82) (_J 67 (_V 26 0x263616da4601fa1a740602f0c14ce3f2171fb7d9ce09c24002a341862cb01144802afc0b7ee60d2c1c4508209b475906f2e8dcc07fb4426c805eb614b5fedb643a751d6c0caf0800c1bb46626d83b76d342eac40060dda33136c1dbb69a0ba7100183768cc4db076eda682e9840060dda33136c1dbb69a0ba50160214c3018ead2a386c4f0328f404eb41497fc7d82845d20ba15eb614b5fedb643a751d6c2e6a0508d8b7c726ce0970e2f4b9505e424a73ad550942e177c60324921969cf61ee932944380a90016e8bf474ab3a82333a67d032380cac3f05265245665f083930c8c040a11b16f8e4d9c12e1c5e8322c09606a079a0b6f1d4a38d540c8aabc07a62682fe9d08c89f02e2408142362df1c9b3825c38bd0c8702681c055d0fa0a259fd0fb83218125b6ddea226c02150c0949cc85033875b2c4ee19e6df6805c83210fd9366f0622f8295ff8aaa20c82) (_J 67 (_V 22 0x2b5a26c8a5664325c5c2b89c330c3a48a0a0015b6c5ac5cb6f00cbe828f96942e5808b907b82af4756ade782fbd7f4c8d40ab721ba5e64416e0df1abcd96d1d036bc72cb2f009b6c54923370a9e2493e28c56186017281ab02e7512941ee58f4c2564aa8de8a0c9b052eb79d471250d1cd50116ad0365816567db8842e7ae67f527d5234d95d18f0001463546e04bf8620b7036443c336f03ef68169d546cfd7100d8f0d9684fac43824ab4909a82c16363502ce58aff6bbef9a4e6b453de8d8c753b060aeb5d61463905ee7bc8362d22382a678c01ade4e983cf5d80d8816567db8842e7ae67f527d5234361c2eae9cc98a80ebe28db6cf4e80d861174d74a939cb46328b333e1a136157e06c4b00c7ce7c37338c1a980d840130626bfb8eb4930cd83274f0360c0ade7216cbe9a0ed28c2c2fc9540e82) (_J 67 (_V 22 0x1862b5d0dd0985c53f3d87d7c370c0419688c8aff1c33582f4e1130dbe092e1f473685e26006e3402ef408415e15dd448cd58d90a0bb7025f0400eba827d559eda78711903abc08124fa91a35481be3bd38b9e029267f44fa2fa432c234ad83274134d086c470cf0fcbcffadb0f8d9b5d498b55f425e6a4fc6f62ea5c365991fcd782f85b8484d3bf40ef14d950ebc419f3d88e4c4970cc0e47d6c3a44043b506e3f05f439eadace1d6d40e8ff49065ca511f46154d3cf934b4363412320bbb9119b0fa5ba0f1adb130e8c083dff4db94ac9a60f7595eaaf303a2c1468167acd684a7417385da34420e880191fcd782f85b8484d3bf40ef143a1f48499bd502c7d56a7caaacdb40d86013a28224dec5b5e94b025985ac73a141ad4e29e580e57a89612e5d25c20e84175c19aec1d9577385a2083334360cc3ac4a33ba0626e40fa876da7ba0e82) (_J 68 (_V 3 0x2591374fc09ccec380) (_J 68 (_V 25 0x65f5dc858aa100814fac1dae671afc10c42176871b7bdcc8d7aa4b0d5715303b0c07238b4fa87b348ce3c334d39ffc84010bf17c00fc0b38842944149b3aaa1c03ae067d0ccb3acd203fc031546f576fb4de9011af0cee86b866bea3e59b81cba01fff116042b77e85650caab4eea724cdc4a880dac13893609e05f0d0a3d3bb31b82774a140046a45335bf67b8e24fa316ee7037ea6e3436011a80ff3be2c311e6eb42ba8c006817070ab00469c9b86cfec3a618322b9a0d80a1ad0544e011a112de9283ee84f1e659bb585ffd5ae43e796d8537e7743ee8377174764bcfdda0f9c045b8a080c18b01e9ccef46a7ba5fe649d4654269fd45b27b85e82ac2061da7727e41f41191150739f89586f85438b06baceb9da08330463808211cee2c51f38a463a5ac9525da1f80918d159227640663730e6c8f10a61b76c8fa6e46308b714101831603d399de8d4f74bfcc93a118b023ef2b3391526691158d3cf7c558e2f20462845b8a080c18b01e9ccef46a7ba5fe649d118709d4420ce05df94418f85757b6236bdea0461870716937d6517456c8058fa062fc91c0b51850243dc93ffddc1ebeb13275640e05f7738460c0638d18f4c80cc768f8fbe6157dfece16921282) (_J 68 (_V 25 0x65f5dc858aa100814fac1dae671afc10c421716831378e3abf5a70833abd703b0c0724822b33eeb42d37fe780bd080be810bf17c00fb2e074b04d6688ffd50b403ae067c501c33a6ebb1572162e46faa9bb61011af0cec0c315aa25bd78913d4c931455ce842b77e24623f044f03c69a84a2b3e0dac138717a80d61093ad9104a99aba3c92b0046a4532cb93a2fe5d70e695e4e1270e0801a811a80ff2034a4221be9d633bec8bd97ce02940469c9b75f20009ad7dee7c11d3d1fb752fb4811a112daf575043b4b16c8dccd274c9a943e796d6ad75adcf06dc4df0d85773f1a00f9c045b20270df7abe70981b633255b78a06946542693cfab30347997a3cee2e794d72988011911501c973c74c862de3aa9ea0126a4b337046380820457b6905e38747a157376a4087d5d918d1590200028ac3f74cc05fdc43843ffb1a246308b6404e1bef57ce13036c664ab6f140d2118b023ebf6b5ae90b70abcdc2b8d8aa1dd518462845b20270df7abe70981b633255b78a069118709d3669d93b02c4768cf4e57cda3a32e8846187066c59545f885342c3ac4714abf38b25518502446275d55fa44b79e4d3dde689fa7778460c06384250851b6312b1a4eb8737a59fe47921282) (_J 69 (_V 3 0x11140cfc20d4280) (_J 69 (_V 25 0x32faee42c5508040a7d60ed7338d7e0fc5117a891f0900c1bb0d3d97c88ec03b0c04d36f6dc62715a5869bb0a4f0e926c10bf0d5f032de6dee45e5cb0e2c30fd03ae0375d8847d00de6432809897f2084d60ec11af0b7d517647c5edce0d9bbb4e7121b63842b59bfc75128d61887731f52b59e0dac08ff6383ccd94594a722de891b4d801b0046a42652dd5f9f685da13f2de5d6e6b9b3a2811a80758d579863e340f21cd930b1de1e0ad40469c47a15b370b18caa59f5e309b5bfbc85c811a110c2178281cc1f995b38ee8a5fbf0c3e78e727aa57adfd7a850853dfe28fc860f9c025d5ac4905165facde4d67243241e6a4f465412ff21dce9f81fc771b7c30c88cf663ec1191081943baf2839dce6cb5c4c69efc527ac046380494b1fbfea607724de9c716bbac1e897918d0b954a1456a88e29b6852ebeef28ea783a46304bab58920a2cbf59bc9ace486483cd49e118bfe2e98d8a835754ba5f1a668d67f5348422825d5ac4905165facde4d67243241e6a4f11870544fa15cd49eb955f47487f53df1f867846183cfa6feebd90ededec4370f485bf59b71d18528c27ebbf4ae1fb4ab60520a3ab9a618420f54d63b9d8f39d3d9100c5a9571a650b1e1182) (_J 69 (_V 25 0x32faee42c5508040a7d60ed7338d7e0fc51177f9a9e6d97aaee55052ba62e03b0c04d3eadb8be0d575b0b95241092b44010bf0d5f0326fd551b3aef5088d844903ae03757a2cf96dc41cfdf89fd27e25c0ccac11af0b7c1432c1b7c9c70464bfe2f9c4dbfc42b59bcbf3abba2e9306ecd09a5f90dac08fe5452e35a43acf50d2a482fe3bfa68046a4264e5a48daea2156e865d4c429f2d994c11a80757f8088ebfdc03bd97294dc9e8186c60469c4798ec40f2bec80b8096ae7f4c4e360fc11a110c048fb0ca74c3192c9a8ee075ee43e78e71a7a1162563d4bbf206778476690f9c025d25d41140e3df043e375697fedb8835465412f91f84ee362d51ed8f039317a708f32119108168b788b6664bb4232de403262a7d2e04638049446429cffff70ce9d454dc79d91786118d0b94466267ccf45ce640a54dfd8f85d3d446304ba4ba82281c7be087c6ead2ffdb7106a118bfe14f4e99227f918e0691b1700c72644422825d25d41140e3df043e375697fedb8835118705448c5e26f305170732c3ff5f9f3b2e6c46183cf51e1d7564765c9e5e0b5cf9a0ad2fed18529056fa6b59f4f7c143695dd0f872638420f548e9c39dc8521ea1aa2ed85547fd239e1182) (_V 25 0x540705e1e85bff1451a422522a0ec501313fc9fa0c09030f106195d3783b0bedbe870e4cf27a8edf8229d03a00ebf02bfd924f589b2db9ac638d832e00684ce5caa6b6ebbddd901ded8261bf4611affca9467e7509237ea8328b600c64c03eb4400b81119dce4cc5e2538e7c60dac0166123bb1d1b282ecd164b32c96a03f0046a405f5239fa083498097b71687dac7bdd0811a8012462229370018dae84af57d146199440469c0b229e02f4f3b373825d412f12b30382811a10122a241d30d6179acf89ed3f17b883e78081acae371c283d3058469936b58943909a305c11495108d7335af815b5ea7fc14d425439c671f7993c74fb44014866a4638de10915680a68b69565fe1f7a59dea5ff5b800423857c990ab042534145a03e2ba7db1823908df42e1c1f4b92cb5e9d948adec77ce8f44230060b82292a211ae66b5f02b6bd4ff829a118b2bb17d23a4c698786db017f41f16026c422b05c11495108d7335af815b5ea7fc14d10876310386c569edda2102cd1d19a19de1c421804f4be16bbbee986f16583b638d438232d1851118c76305f14f51a211b855aacae72ad846091daf18753ec82a7b34fc86c1974eea81081)))))))))))))))))
theorem tier2 (x:Point) (b:E8Base x) (lo:36000000<=e8Weight x)
 (hi:e8Weight x<=55000000) (u:tier2Unpaid x):False:=by
 have l:(-1351)*x.x20+(-300)*x.degreeGate<=-18000000:=by unfold e8Weight at lo;omega
 have h:1351*x.x20+300*x.degreeGate<=27500000:=by unfold e8Weight at hi;omega
 exact _go 158 (ctx x) (_B 62 e8BaseRows (_B 64 (_B 63 (_L (_le (_a (_m (-1351) _v6) (_m (-300) _v9)) (_n (-18000000)))) (_L (_le (_a (_m 1351 _v6) (_m 300 _v9)) (_n 27500000)))) tier2Prices))
  tier2Proof 70 ⟨b,⟨l,h⟩,u⟩ (by decide +kernel)
private def tier3Prices:=(_B 67 (_B 65 (_L (_al (_lt (_a (_m (-790) _v1) (_a (_m (-790) _v2) (_a (_m 134 _v3) (_a (_m (-916) _v4) (_m (-177) _v5))))) (_n (-378840027))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1580) _v1) (_a (_m (-1580) _v2) (_a (_m 268 _v3) (_a (_m (-1831) _v4) (_m (-354) _v5)))))) (_n (-757680055))) (_le (_a (_m 100000000 _v0) (_a (_m 235786152 _v1) (_a (_m 117876230 _v2) (_a (_m (-109617747) _v3) (_a (_m (-8219442) _v4) (_a (_m (-71315) _v5) (_m 14681651 _v6))))))) (_n 29183536950109))))) (_B 66 (_L (_al (_lt (_a (_m (-741) _v1) (_a (_m (-741) _v2) (_a (_m 327 _v3) (_a (_m (-826) _v4) (_m (-31) _v5))))) (_n (-323055664))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1482) _v1) (_a (_m (-1482) _v2) (_a (_m 654 _v3) (_a (_m (-1651) _v4) (_m (-62) _v5)))))) (_n (-646111329))) (_le (_a (_m 100000000 _v0) (_a (_m 237373785 _v1) (_a (_m 118670360 _v2) (_a (_m (-106573115) _v3) (_a (_m (-7308465) _v4) (_a (_m (-102133) _v5) (_m 17963496 _v6))))))) (_n 29662870451711))))) (_L (_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-6296875))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256152173 _v1) (_a (_m 128067384 _v2) (_a (_m (-120158183) _v3) (_a (_m (-158) _v5) (_a (_m 25792950 _v6) (_a (_m 18185537 _v7) (_a (_m 33258346 _v8) (_m 6082165 _v9))))))))) (_n 31813928396919)))))))) (_B 68 (_L (_al (_lt (_a (_m (-912) _v6) (_a (_m (-912) _v7) (_m (-75) _v9))) (_n (-39125000))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 300 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 600 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256151585 _v1) (_a (_m 128067099 _v2) (_a (_m (-120157487) _v3) (_a (_m (-140) _v5) (_a (_m 25828813 _v6) (_a (_m 18195696 _v7) (_a (_m 33258074 _v8) (_m 10583041 _v9))))))))) (_n 31857723394019)))))) (_B 69 (_L (_al (_lt (_a (_m (-900) _v6) (_m (-422) _v9)) (_n (-56266667))) (_al (_lt (_a (_m (-382) _v1) (_a (_m (-382) _v2) (_a (_m (-382) _v3) (_a (_m (-495) _v4) (_a (_m (-382) _v5) (_a (_m 450 _v6) (_m 211 _v9))))))) (_n (-201295221))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-764) _v1) (_a (_m (-764) _v2) (_a (_m (-764) _v3) (_a (_m (-989) _v4) (_a (_m (-764) _v5) (_a (_m 900 _v6) (_m 422 _v9)))))))) (_n (-402590443))) (_le (_a (_m 100000000 _v0) (_a (_m 238634066 _v1) (_a (_m 119279412 _v2) (_a (_m (-119204079) _v3) (_a (_m (-9319809) _v4) (_a (_m 30 _v5) (_a (_m 12847296 _v6) (_m 17770604 _v9)))))))) (_n 29033528889769)))))) (_L (_al (_lt (_a (_m (-912) _v6) (_m (-416) _v9)) (_n (-55466667))) (_al (_lt (_a (_m (-408) _v1) (_a (_m (-408) _v2) (_a (_m 16 _v3) (_a (_m (-488) _v4) (_a (_m (-408) _v5) (_a (_m 456 _v6) (_m 208 _v9))))))) (_n (-202623443))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-816) _v1) (_a (_m (-816) _v2) (_a (_m 32 _v3) (_a (_m (-975) _v4) (_a (_m (-816) _v5) (_a (_m 912 _v6) (_m 416 _v9)))))))) (_n (-405246887))) (_le (_a (_m 100000000 _v0) (_a (_m 234281274 _v1) (_a (_m 117103969 _v2) (_a (_m (-111067281) _v3) (_a (_m (-8955510) _v4) (_a (_m 32 _v5) (_a (_m 14757504 _v6) (_m 18743279 _v9)))))))) (_n 28948908066227)))))))))
def tier3Unpaid (x:Point):Prop:=present (ctx x) tier3Prices
private def tier3Proof:UProof:=(_J 64 (_V 22 0x100dad0693c00942300133387b4210f207bf01a4403e11341af419553c49e69db4788aaa4aa07e05b01150c2294109c9d0ab06769c08a4b7f9b1a32e794cc8228c6554f1279a76d1e08a1010203031c3dc5ac22600ac08040a59dfb06709971c7fe3d323716b07225407854de5f076d193a0994084e4e855833b4e02236abfd5bcb52a208a888ce3ff1e991b8b5838222cfd545ae302290cb088a71ff8f4c8dc5ac1c221dc7fe3d323716b07088601cb28e4bb73ea66ff26140f6e1b6d017d3904309830dd7a0182e809258cc26081680630716bdb980881) (_J 64 (_V 22 0x806d68349e004a1f00133387b4210f207bf01a4403e11341af419553c49e69db4788aaa4aa07e05b01150c2294109c9d0ab06769c08a4b7f9b1a32e794cc8228c6554f1279a76d1e08a1010203031c3dc5ac22600abe7e8b04cb8305489971c7fe3d323716b07225407854de5f076d193a0994084e4e855833b4e02236abfd5bcb52a208a888ce3ff1e991b8b5838222cfd545ae302290cb088a71ff8f4c8dc5ac1c221dc7fe3d323716b07088601cb28e4bb73ea66ff26140f6e1b6d017d3904309830dd7a0182e809258cc26081680630716bdb980881) (_J 65 (_V 21 0x54583126ea737466689c101d456c7d668b81f00183e376a718c787bd6675d18c651dcacb2a26a8299fdd2109141a628910aa5432fe18a39e99191d026902e818aea7a7c79295460aa30199d7463194772b2ca82a84b775fc03562f8e6b509982faf7550529fb0bbeef42a5c073448bbdf1c184248f4a951e6afa35ae04d83450782a52197f0c51cf4c8c8e8098d0ace6d19ceaa24636d6e2a3039a245def8e0c21247a0a8b04009a2f7bf329ebefa42a281cd122ef7c70610923d0a87073448bbdf1c184248f42a18741177610a8bbfba2594a854091300bae59539d677a2a0d5c6b53fbfca9c20edb48a82) (_J 65 (_V 21 0x2a2c18937539ba33349c101d456c7d668b81f00183e376a718c787bd6675d18c651dcacb2a26a8299fdd2109141a628910aa5432fe18a39e99191d026902e818aea7a7c79295460aa30199d7463194772b2ca82a84b775fc03562f8e6b509982fa4ea4a2dc2624d62272a5c073448bbdf1c184248f4a951e6afa35ae04d83450782a52197f0c51cf4c8c8e8098d0ace6d19ceaa24636d6e2a3039a245def8e0c21247a0a8b04009a2f7bf329ebefa42a281cd122ef7c70610923d0a87073448bbdf1c184248f42a18741177610a8bbfba2594a854091300bae59539d677a2a0d5c6b53fbfca9c20edb48a82) (_J 66 (_V 24 0x5dbe0c9bb02398bbfd702b08b11ce7233f8238008c0018ff7ad42ef86cfeee42afff47d5051c293f87bc0edfbf4b3984b7710826c8ca416529e2a83423a4e8aab07379c6e2a538271dcde2aa99482ca53c550684749d0aa60120c695c53dcf59a241002e94785dd0aed4cd369a24e8aa4053f878348ea935caf235c2e840456977a70af5b0cf87f14b99024b3046f8272eba5268a52e5406fd86f87e7dda7eeefdd0b9429bea19d546fda03b6dbe02e4848c3f6bbfd46a48cfb0f3cb8c12598237c13975d29345282e2c384209263b2fde9519f700b8a03432de1bc38b8a352cab82e2424b3046f8272eba5268a50b870eaf5fdf950fe7d2e737242e18883fb7da8ee7d77afbb1e0b850e70afdf490b4c354ed64c2e100581963342e6d71eac736158c82) (_J 66 (_V 22 0x1649d781f60e502fc0d440b330af8c766a9573de43bd808a0bbe0198023a0256b5d23ac62af409970ef1a4e12b765350ab7043c538fd9877bd9f8a82a800509404e76d484669807c0b9d7be44762f40aa770dc6c2c2e6cbde6d729a8ea899b905ecbe0c9610502eaa99644508af787a83325552a776c76d5cf1de0f755420c9307f906ea4e0fbdbae91647e98836446c81286bf4a27f69dcb29680c8f59fcd6264fe34c575e5cccc632340633ec50b6c966787d3ec7fd88d8c031b2966669a5709e5f50f9da8362c0a629fc4473cd38681e52f2640d884140baaa65911422bde1ea0c321d9b59a288ee025673d5c90480c869b34f12fa50726ad90c3e3db3217ab3cba05bf12d16017189ac0c84ba729631d7451be3cd3f1bc6320c3b48b11cf885f2e2b74c2cb718d82) (_J 66 (_V 22 0x85bb0d0bc455e11e84f9842330823a958cff016e6b2ce206780cbe13206252e656f84c06e02af47316a2f4b560053a05a8ab732d46746d6fab93440512a803c6f97bf46770f40caf298b9d05cd79fad169e656cde06e8c326c08e6ecd32a557846af59245290d96c3ada7acf64177a1b6c7b06932540fdf526d44bcc2837692136f18d935faba65a0c8eedce3dd42cd3d836440514fbb5e2e5b36c4b5de2a080d8f0437d01ca06fe7a1360c5296a936344a6df26226a1de3162de7436f8d8c2545aa207bdd30b4736e3ca440362c7ca0f38c50ac93dd96dffc83e0d88030eb69eb3d905de86db1ec1a4361c134862dca94d90bfde40b2fb50d86074628e6eb990ad1ce46f6d7ff36142bdb88ffbe5e846045afcd7878d8408c803840f6a727cba200e9dd6360ec7a672247a642fc2d11d45ae18d82) (_J 67 (_V 26 0x1d66b57858ec1343955b0afb330cfa8a699039ad7b80f964ac238601362299737f3c4952b01de832d4f64b9b788cff4b4bbf021487a67d8c504b78eb2ae43a9030e219dd0f67e627925780daf0160900c152d80c088d7d98d2036ac160900c152d80c088d7d98d200da80dc5a078d3c70785586e7f8340369c0b048060a96c060446becc6900da63c98c213a3d221178519644180368c8f3a84e89a7c4e3797b0615500da101d43d8f95249cb08dc4cf4832800ea40c38867743d9f989e495e0d9a07b2956623ab144dd6273ebd8436556088784733ead4d54e02591e5cd921c1153f8cf567b4e553f18f01a3638c1a2656665c08079da02da3cc0d8c3d94ab311d58a26eb139f5ec20362c714f3d81b14848ef7089f8fc40d8a0405e3bd7899c1e780fed1a75036247b2956623ab144dd6273ebd840d871f14ef7896ad13bcedd23159503618fa3b10384b12a3fab507275470d855ea9ed47360cca5b1e0daca30336100e4642e36d848683d51531908fb0e82) (_J 67 (_V 22 0x730356466c8ce5ddfaea398330c1cc0d5919b2339777eba8e60cbe0d01d5cc35fd3ee6a5182af41024a1518b7f6cb40ca0abb03d79b70052edd71f3782a781396a3e1f5da5b42a94180b9d03a77312d7d05deced739384326edbd247a1d7e37ad5d9d23d20c965e7765a6ccd1dd3a1f86c98f325406170e4fb6e6a839f7ddc9a0e0d933748052d30d0eabb012fce4d783647373561bb14a5e4a15ed50f80c8f017a0e57e7621c58b2fac094ae36341aad470396b845b0a86ed49d88d8c0cf51b27ecda2b17bd76962268362c28057fead9ce70b7b1e97f57c0d880179dd969b334774e87e1b263c361c063ffa3de25f314a1edcc40500d8602e6ad024993a502afbba5595f36145096d62a5ca53cd3f0c9f94680d8401a7814d1e7adf87b704eeec48360d0ea92cfd1cba64fe11a3661960d82) (_J 67 (_V 22 0x730356466c8ce5ddfaea398330c3981ab23364672eefd751cc0cbe1a04e154a6218fa386182af420470beb0f19b75ffb60abb07af4fddb13f963ec74c2a78272dc72c855d528dc5c5c0b9d074dd87bc93d0273cf280d90326c05b7bb917c1cfad9dae659a080d96bcdd1ffae9e5287750373b6332540c2da859598353c4bc1f2f0460d936e8f75d70eba2d4d3530a6f7703644066d7eed4e3440443ce5542400d8f02f41424cc5b16c83b6862aba23634355994f8787ea01b967d2eda38d8c19e9f97d09b4973e38a7f38cd8362c500c41f4c995b7e9f898e6c700d8802f3747feba794a1dd40dced8c361c0c801d2276752c8cf7effe2880d8605cd131c6f9c22f72ce8e0adbf3614a108b94229848bb2e562802100d8403581c8ff47a8d547b0c09e4b0360e1d875f88b2fe5685e7d0bd7960d82) (_J 68 (_V 3 0x259134cfc0928b4380) (_J 68 (_V 26 0x376579dae3a14fc084cdcc9f96b283f1071b630c00a8641d76475ffcf60dc379490a304fb2f66dd03624865ab43afc44a172301cd4e775b7c7fdf7e0db7155756256dac57233bb88708b87a30c042bf25b8e95ad35d0fa13e383fa0cac1198be2774c4d16be2bac67e15ef210042a44af321a2aad4b6d5a46632c441307f810a80e5e59ed87867ab8e5adb730f52913c0429eb6d55e8081f197247dcc2e01af1630fa3adb557a0207c65c91f730b806bc58c3e88895f93e0fb5324a86852d9cf6b7af7510a10cff78a46dd21d6e31394f8690dc3a78f6520eb87172e48eafea7aaf4ae0e9c03739e5be3130a8fc94aca5ab18e1ceb42542622ceb7b13046c6fea3e6b429a8dac1091150460694b1db8a9aabd93408d515fb042380613ffdb913fdff525e075355b7c1ff908d113e3747190a79dd1a0e7bff9354f2ce42306e73cb7c626151f929594b5631c39d6108b022e431d76e92522645d6a4ebad82f4842283739e5be3130a8fc94aca5ab18e1ceb108707f9eb9fc831d59181543dc347bb615842185907004375d40a9f5571a8d4c9fc49dd0850435cce8ee426a1489570a58265c4bc8420c0511acd4d9c199044a9ce93fb40f0b01a1182) (_J 68 (_V 26 0x376579dae3a14fc084cdcc9f96b283f10e33e0662c6eeb34dc16b20bba0dc3f33dd39b3983dad51034549a71443afc8942e40c09b7a452e2181e0180db72aa8261e8459dc66531e0896e78bee8842bc064a8dfb831821dff9438a4840dac232c827737ba4f1435b1a7498a892a0042a495d111920bd97b52d998f0c9a4aa0b010a81cb8a3b2d45f3c23161c99d3151acd80429c056bcc44e1973a9a9b2ea5b093c752510a3015af3113865cea6a6cba96c24f1d49442891299691f710eedf8753ac38e6f2484b10a119f6000db65dc8607251f06ece743a79ec6ad72c13f243a81ca1760f3b30e9c06e64fa1e71535b54daeb151abda9dc142544c2a0961d560d6889b569e3d6bdc4f6109129fcbeaa726373edafa049b6fe4f532042380c2653f85ac3b0e95f7b904a19a94c4108d2277d6599179629f9fd65d6a0c04447c4230dcc9f43ce2a6b6a9b5d62a357b53b82108b045bec7ed0a51625a6dc6b3fdc5ff0b842286e64fa1e71535b54daeb151abda9dc110870ff1c186257284841ca9757b6eef1d384218b1f6328666767689bd131ae50e37bdad085086d11bd5ed2f3b964fea0ebeadb2c18420c0a22157d814da623815159824c11a99fe1182) (_J 69 (_V 3 0x12d15a0fc0466a0380) (_J 69 (_V 26 0x1bb2bced71d0a7e04266e64fcb5943f143868b7f7081da1f38872800a00dc357e5935e072d2c7ac6566b8e6b103afc24a69b0126f6f50e126e7bd140db70ab46049b916a385b159aa59488f018042bd5fc0bffedb5259d5062fc480cac07aea0e68559a767eaba9d86b658740042a420b87ef6eec7482f0087ec485fd306010a80645da212620571f7fbf148757b79300429ee963d6bf162d35f3ee5db832222f40fa3ba58f5afc58b4d7cfb976e0c888bd03e883a3f01bb70ebd10409d635411c422ec10a10def8dedd2fed62b6ff21911e7b43a789bce34104c8363a90d2b51414a20e9c01c523cf7f9ddf8d17dba774d563af414254128e50e20c838db55c05f5f44aedee4109107882d5d34abf98689ecb758cbf922e0423b1df61e144f49a335ca206a79e6ee28f8d08c34bf05f35dfb252a07ad458caf696423038a479eff3bbf1a2fb74ee9aac75e82108b01052bc5bc3470c143aa6989cb6b676042281c523cf7f9ddf8d17dba774d563af4110870427204b7c87439f3b1ab510ef0f45e042182d98e7af2d3b31f76b3dd84adc3b0605085d6f6d9d5e0e6063e044179374c2c083e0e90c99014b6040e2de78474a5d6def961082) (_J 69 (_V 26 0x376579dae3a14fc084cdcc9f96b283f14e17484bed258b76d1a492144e0dc30160420cb2b6d29fe48921b9c7681c3efc929a6bb06be9a99fbc421156c0db72acafafa8d5bbc36a113a3ea98d3930842bc057e1f28c8deb1280adfd8db00dac1eb589c2639749dc1b269068380cb80042a482ccca28714d2e6392ec3c62a19524010a81913585c5dd3a32f49bd7d8e89a6f200429c0ba3b0e2dcec0c4421ec843558f1e2f10a302e8ec38b73b0311087b210d563c78bc4288e8d6484b3e17e8b7cbede4f4093751110a137b5467c26b4e631cfa7b5a94b8c3a7a6eff89fc631a092ef179c5b5cdf0e9c0713a2281f669eca1a87ba6f9e4d20ef42544a1daf7aa50e7fd00e26a8a6444252e10911e14b34caed7e8b481d8009913911f4042380c762cb98981178beae327894a4cc4f108d2308978cdc3bedaeb63b50bc488639384230e2744503ecd3d94350f74df3c9a41de108b0414155ad3a48ee5eccb3cc9945d2fa84228713a2281f669eca1a87ba6f9e4d20ef1087109a6b74872be7de066bce389bb572084218b64bd0bc2fbb2928bf272a66eb2b4205085035d5352d9d1b7a94a6192207b5344a8420c0a41e21420a28453a3b598d57b4f0f8221182) (_V 25 0x2a0380dfd0d35cb92dadb255d18dc5996b01049e55c698e3fd4d9f54370b4645d2365adc178df59287190588ebe017100f1862e09df9e47172832e342339febf892eb720af8cc086f7090190af8d1388fdd2be1d7b4ace768580cf013eb41f68b964d9eba30038be409ff4dacaf9b2efae2c6cb8315375d3ee3b1a42042a6ebf66a6e935e724e2ac60d0661682ff10a88f6430ca356a81a9822e78436cc13278429c057601c026d85da49f22b24982b3cbe1b11a19b02f34149fa4cd680d5da9747363a780548feefa5c94043a5fdd82dcd21afcd09a18321323086d61adfffdd67514525b7342541fb43570e90d6372191274f1a969b8f1091261f063e1cf53c3a5681aa2be74dcf4442382aaac40ae71e80be53c8894aa8f5068d08d7a619b03707c2cfd8b0ade8040f5e5ed4233064264610dac35bfffbacea28a4b6e6108b16fe69d1920e6a79f74fa4373362dfcd42298321323086d61adfffdd67514525b7310873226054c2c505ea91a1bcfc75d19ca17421a7ec2cf6a511afe3431de63cff3ded1650850890d96e1d75dfaa5f9f70ba24ebb0f4a24608876d339833e44937ab90f728a60f6b81081)))))))))))))))))
theorem tier3 (x:Point) (b:E8Base x) (lo:55000000<=e8Weight x)
 (hi:e8Weight x<=80000000) (u:tier3Unpaid x):False:=by
 have l:(-1351)*x.x20+(-300)*x.degreeGate<=-27500000:=by unfold e8Weight at lo;omega
 have h:1351*x.x20+300*x.degreeGate<=40000000:=by unfold e8Weight at hi;omega
 exact _go 153 (ctx x) (_B 62 e8BaseRows (_B 64 (_B 63 (_L (_le (_a (_m (-1351) _v6) (_m (-300) _v9)) (_n (-27500000)))) (_L (_le (_a (_m 1351 _v6) (_m 300 _v9)) (_n 40000000)))) tier3Prices))
  tier3Proof 70 ⟨b,⟨l,h⟩,u⟩ (by decide +kernel)
private def tier4Prices:=(_B 67 (_B 65 (_L (_al (_lt (_a (_m (-790) _v1) (_a (_m (-790) _v2) (_a (_m 134 _v3) (_a (_m (-916) _v4) (_m (-177) _v5))))) (_n (-378840027))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1580) _v1) (_a (_m (-1580) _v2) (_a (_m 268 _v3) (_a (_m (-1831) _v4) (_m (-354) _v5)))))) (_n (-757680055))) (_le (_a (_m 100000000 _v0) (_a (_m 235786152 _v1) (_a (_m 117876230 _v2) (_a (_m (-109617747) _v3) (_a (_m (-8219442) _v4) (_a (_m (-71315) _v5) (_m 14681651 _v6))))))) (_n 29183536950109))))) (_B 66 (_L (_al (_lt (_a (_m (-741) _v1) (_a (_m (-741) _v2) (_a (_m 327 _v3) (_a (_m (-826) _v4) (_m (-31) _v5))))) (_n (-323055664))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1482) _v1) (_a (_m (-1482) _v2) (_a (_m 654 _v3) (_a (_m (-1651) _v4) (_m (-62) _v5)))))) (_n (-646111329))) (_le (_a (_m 100000000 _v0) (_a (_m 237373785 _v1) (_a (_m 118670360 _v2) (_a (_m (-106573115) _v3) (_a (_m (-7308465) _v4) (_a (_m (-102133) _v5) (_m 17963496 _v6))))))) (_n 29662870451711))))) (_L (_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-6625000))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256152311 _v1) (_a (_m 128067451 _v2) (_a (_m (-120158345) _v3) (_a (_m (-162) _v5) (_a (_m 25784580 _v6) (_a (_m 18183167 _v7) (_a (_m 33258410 _v8) (_m 6080125 _v9))))))))) (_n 31815882875908)))))))) (_B 69 (_B 68 (_L (_al (_lt (_a (_m (-304) _v6) (_a (_m (-304) _v7) (_m (-25) _v9))) (_n (-13125000))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 300 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 600 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256151598 _v1) (_a (_m 128067105 _v2) (_a (_m (-120157502) _v3) (_a (_m (-140) _v5) (_a (_m 25828016 _v6) (_a (_m 18195470 _v7) (_a (_m 33258080 _v8) (_m 10582662 _v9))))))))) (_n 31858062354048)))))) (_L (_al (_lt (_a (_m (-421) _v6) (_m (-194) _v9)) (_n (-38800000))) (_al (_lt (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m (-756) _v3) (_a (_m (-924) _v4) (_a (_m (-756) _v5) (_a (_m 842 _v6) (_m 388 _v9))))))) (_n (-384590701))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m (-756) _v3) (_a (_m (-923) _v4) (_a (_m (-756) _v5) (_a (_m 842 _v6) (_m 388 _v9)))))))) (_n (-384590702))) (_le (_a (_m 100000000 _v0) (_a (_m 234755994 _v1) (_a (_m 117338133 _v2) (_a (_m (-117258306) _v3) (_a (_m (-9217437) _v4) (_a (_m 33 _v5) (_a (_m 13991807 _v6) (_m 18022901 _v9)))))))) (_n 28897188811094))))))) (_B 70 (_L (_al (_lt (_m (-1168) _v6) (_n (-51872687))) (_al (_lt (_a (_m (-2244) _v1) (_a (_m (-2244) _v2) (_a (_m (-192) _v3) (_a (_m (-2645) _v4) (_a (_m (-2244) _v5) (_m 2336 _v6)))))) (_n (-1117179452))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-2244) _v1) (_a (_m (-2244) _v2) (_a (_m (-192) _v3) (_a (_m (-2644) _v4) (_a (_m (-2244) _v5) (_m 2336 _v6))))))) (_n (-1117179453))) (_le (_a (_m 100000000 _v0) (_a (_m 230370419 _v1) (_a (_m 115170995 _v2) (_a (_m (-109963424) _v3) (_a (_m (-9472433) _v4) (_a (_m 213 _v5) (_m 14292356 _v6))))))) (_n 28730828506699)))))) (_L (_al (_lt (_a (_m (-453) _v6) (_m (-187) _v9)) (_n (-37400000))) (_al (_lt (_a (_m (-832) _v1) (_a (_m (-832) _v2) (_a (_m 10 _v3) (_a (_m (-970) _v4) (_a (_m (-832) _v5) (_a (_m 906 _v6) (_m 374 _v9))))))) (_n (-406120793))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-832) _v1) (_a (_m (-832) _v2) (_a (_m 10 _v3) (_a (_m (-969) _v4) (_a (_m (-832) _v5) (_a (_m 906 _v6) (_m 374 _v9)))))))) (_n (-406120794))) (_le (_a (_m 100000000 _v0) (_a (_m 232649990 _v1) (_a (_m 116288390 _v2) (_a (_m (-109662851) _v3) (_a (_m (-8885824) _v4) (_a (_m 37 _v5) (_a (_m 15324912 _v6) (_m 18515492 _v9)))))))) (_n 28966900772121)))))))))
def tier4Unpaid (x:Point):Prop:=present (ctx x) tier4Prices
private def tier4Proof:UProof:=(_J 64 (_V 20 0x30abd4dfd4cc1b013e883cb04bd0133387b4210f21ea87ccef212d6e2507a5dd9a0d5dd1781a90806da4d65f37007a304cce1ed0843c81e88c38fd4e14bd0698826470f75c2f841e5c1599f8aaa531047955b34c4979d07d81e5006ecd06aee8bc078d2066f4fff7c9861e30accfc55529882078b0c0034d094a9741e285667e2aa94c4107871599f8aaa531041e195c05fba0d73224785bb202f9c052c941e0c0a7dea78461cdb50882) (_J 64 (_V 20 0x1855ea6fea661b013e883cb04bd0133387b4210f21ea87ccef212d6e2507a5dd9a0d5dd1781a90806da4d65f37007a304cce1ed0843c81e88c38fd4e14bd0698824c1b0cec451e1e5c1599f8aaa531047955b34c4979d07d81e5006ecd06aee8bc078d2066f4fff7c9861e30accfc55529882078b0c0034d094a9741e285667e2aa94c4107871599f8aaa531041e195c05fba0d73224785bb202f9c052c941e0c0a7dea78461cdb50882) (_J 65 (_V 21 0x54583126ea737466689c101d456c7d668b81f00183e376a718c787bd6675d18c651dcacb2a26a8299fdd2109141a628910aa5432fe18a39e99191d026902e818aea7a7c79295460aa30199d7463194772b2ca82a84b775fc03562f8e6b509982faf7550529fb0bbeef42a5c073448bbdf1c184248f4a951e6afa35ae04d83450782a52197f0c51cf4c8c8e8098d0ace6d19ceaa24636d6e2a3039a245def8e0c21247a0a8b04009a2f7bf329ebefa42a281cd122ef7c70610923d0a87073448bbdf1c184248f42a18741177610a8bbfba2594a854091300bae59539d677a2a0d5c6b53fbfca9c20edb48a82) (_J 65 (_V 21 0x2a2c18937539ba33349c101d456c7d668b81f00183e376a718c787bd6675d18c651dcacb2a26a8299fdd2109141a628910aa5432fe18a39e99191d026902e818aea7a7c79295460aa30199d7463194772b2ca82a84b775fc03562f8e6b509982fa4ea4a2dc2624d62272a5c073448bbdf1c184248f4a951e6afa35ae04d83450782a52197f0c51cf4c8c8e8098d0ace6d19ceaa24636d6e2a3039a245def8e0c21247a0a8b04009a2f7bf329ebefa42a281cd122ef7c70610923d0a87073448bbdf1c184248f42a18741177610a8bbfba2594a854091300bae59539d677a2a0d5c6b53fbfca9c20edb48a82) (_J 66 (_V 24 0x5dbe0c9bb02398bbfd702b08b11ce7233f8238008c0018ff7ad42ef86cfeee42afff47d5051c293f87bc0edfbf4b3984b7710826c8ca416529e2a83423a4e8aab07379c6e2a538271dcde2aa99482ca53c550684749d0aa60120c695c53dcf59a241002e94785dd0aed4cd369a24e8aa4053f878348ea935caf235c2e840456977a70af5b0cf87f14b99024b3046f8272eba5268a52e5406fd86f87e7dda7eeefdd0b9429bea19d546fda03b6dbe02e4848c3f6bbfd46a48cfb0f3cb8c12598237c13975d29345282e2c384209263b2fde9519f700b8a03432de1bc38b8a352cab82e2424b3046f8272eba5268a50b870eaf5fdf950fe7d2e737242e18883fb7da8ee7d77afbb1e0b850e70afdf490b4c354ed64c2e100581963342e6d71eac736158c82) (_J 66 (_V 22 0x5f928639de53bb82204706733080cbe3407b73e5d448cd64520cbe06d4e762c07bea7840be2af4291ecd9b57105341dd90ab7043c538fd9877bd9f8a82a78159820dfa99502d98cd880b9d02129a77b3367587fc2ae4ec326f2e4a7ff41ce53e70ac78a260c9645e5fdeb8087d3c4119af955325405acbceb4c7fde1622d5f85fa0d932231615a391806550231863d683645d572ccbde8b0b9ac39916280c8f0181cdf02496dfec818672e7da36341a979d82f5c963d3bfd3fbc758d8c0d5134af326960f8aae87e02f8362c2c8812ff5994896a296e98e140d88011797f7ae021f4f10466be554361c06e3cfcd1cad692ec56e3ba700d8602998db16b60d0447e8a1fef4536140fb2600faaad634e6b6c66d340d84031edf61f9dad7cb43344e336e360cfe2239bcfc68b2c249693e9ab8d82) (_J 66 (_V 22 0x2fc9431cef29ddc1102383383308cbe3407b73e5d448cd645200cbe6d500f7617d3f3bfe4c02af691f7eb4d987ede466e60ab743c5df091ea3a19b006c2a7959855c8310c6cc78846fc0b9d2122a7c58398224df93d3d28326c32e540df4918ed714aab744340d96045dea78aec50836d8a81badc136545ac8ca27dafb0f908e99835a20d930223123ae21e3faaf08fb55be1003a441d510dd795c704c2ffcb995900d8f181ca63f4663ae7ce2d35c884e3635a973616350ca432e46458b6208d8cd511b6d2f5ff80c34a98f45968362ec8898c35ff5cfc3215605bad80d881177a9e2bb1420db62a06eb704361c6e3e0aea59644dd11bd15fb480d86299703f792e411d02d9aaec38d3614fa2e5fb8d9c024802c7e6bf060d84322aceaf4441b75442aa3c6b50360c0fe386e43eba70e752f1a9f14fc0e82) (_J 67 (_V 26 0x843d1696aa72793c7ad5faf7e463b0c1968daaf4003805b1383e0d8cc205d4f99003f74c92a237c7383300dc5c3810102e8628770530bb9017eb912c8eac2e87f484efd17a1883ebc47ab9dc117b924b06793d0bac139f76f8242339a4939a10b3d6e03aafb8262e92c365f72af3a9b28071c0ea80185db45ac690ac3b71e40bfa281203e9da81ea1639e39f27a7223040e8200ea6036dda4adb71aa18d7b072f8672b103e8c39c760d4ee70c23947e065f8f240ea2050d41b168ec843cc24e8fbc5bc3e03e857eb912c8eac2e87f484efd17a188e9acd5f7fca8fae9a470ee4a8c906613a541dc5605864c222181950d270c8de18f9202b15bda179b5968913a7e0c6ae03c3e3813b8503a64dbf2eed01aedeac31928f8c066afbfe547d74d2387725464833083e2c0ad9bce77fde12751841752eb1f4c0f8a6aa6ad32e5b78628f1c9325fc8343a240cd5f7fca8fae9a470ee4a8c906610f87031ba495dc0ede9e244be8c3552e183e18197dffee120a06edff2b64afdecf54f8507b77a3b6c8382e86ee1ef867384263e11762f614e4ca47f96f12fa530dcddd8f82) (_J 67 (_V 22 0x479cd9ae6ca8cee1dfbc582f0d1e7366b9b2a33b877ef160bbe81a7f57e079c04732026f4318956f3db470359c09bb67f0576d500a6fa89b10642eb65e5f1ad6c944647f2fd0a9e2f19300057693a4242442a741cbc670c5e7befb0a89d6760c96018e0a4ab5b1ddd1ebffa3953254592e8fa48f87f6b0b364a6c0c93025f53d644be266d8a305c40383644b90cc610cc2bff2b50775a00c8f0ccf07454743453dac1092903234d4eaf0705500ec28d6a45630c8c7103bb00f840b579ae240678322d924da2ad2ac71ba9389ba740c880638292ad6c77747affe8e54321c3c1bed3aef8ed3d2400238e0c86217ca2e2b9c0b3eeb18f96673215cce30c66f2eb1986e5330d40c8403e4de775916931321dbf690320c07b9cc0a878ba0d2ce275fa640d82) (_J 67 (_V 22 0xd6d68d0b45fa6ca59f35082f0c06b6b4685a2fd3652cf9a840cbe030a13d9b78e7ed36ce82af529561e4012a59c68a09bb026f4829431456269a62af3032b40e342ecae31c398f1cc550b9e011a9c4dca39c656982c002e74ac6ce11d90ca29b1a4cf8480c9609540352c3c8a74c62551d59325616f122c6bc9b89195d71e4a0c930e3bb4bd779f32665ab64204d036440455acc7aa8efd10cca7b70a00d8f4cdad1baafb26d456467d7ae323404fd9243037754a21695c7c5c8d8c02a61d2e7d9908cc50d37f3a88362c096df44f9deb0e47b703593f00d8825500d4b0f229d3189547564321d68ae2b676eec18d40567a000c86c8df92f9c9bc20b3e9d34c6532140aca29b83d59e075d22016d400d8418781d41c152e13a44a953f0320c2e636664d8b181188e7482bfa0d82) (_J 68 (_V 3 0x2591184fc0424e4380) (_J 68 (_V 26 0x16578dfb25a4760b13035bae30371005847204d7074639c5bc5f08cc3db1e0a5f39398def5069a42edc0402628377ccca3b3ec93565bb9130faf0903330a91ae455e78286c2eb3263681d55c27cb2ac6345c47ae00ea9d69eac59c834c3619bb2df88b0903aa2925054dfbb58d8aa95b64df69c80ea70c6a06e351856a1af101a30148103a8c31a81b8d4615a86bc4068c052040ea20184ba9714902fce8fb17c7de3a8c03e86bcce6a9db0a11d58655fbd48c9e03087669cbd581d7336256d20c36700688bd8510aaa3b5e2311386cddce9a2af064585bc90c2b588ba1ec6f903a55d7cb39100ab56978fefee34ff070e91e969184f425db093a8afe62834983a38419a12a71b4d83b5451524a67918e8dd8a776e4cc21a2ae404dccb2a5933a30055e0c8b0b7921856b11743d8df200f8b232d48c37dd575497f6180e4b8163a2aaf064585bc90c2b588ba1ec6f900e87691c33c636f515719921b0747f0e3a1804691a0a033a8f5c0b1155ca15bedcf8545e312f2ac841bd815041ff9d1b63a0c401e65669bd744d888d357cbebb820f82) (_J 68 (_V 26 0x218354f8b876b1109c8509854803b10845043685218b61a0d677db8cc3148ad0ecedda781dfa775b5c32dc60289118fc863e5d657885024dc650fafd823e3ae43dde29a5c75342eb04b86d1d7ed01c7cc0505816da56200fa9141b1248ae0eb34840c41be46af6f03ea03dabdcbef7e7aece7a6079f30fdf80fa70129d80caef311651d31a71bc4f3503e8c04a76032bbcc459474c69c6f13cd40fa2246a7a8150e33388f419eefa92f1603e84419f28385d0f7f27a592f1e358d9e48c17d8225ee77d7672a49128436709d27a10fe79da395a512e1e64104e9a0405fc861546a54f52628780492a2e3e542c2bb41b10b2017111275cfabb7f90f9115da0f7bb3bf50b69c4dd3bb670d683e380624f19bc110f4e116e02f1c1794d8f8d144d16bc918571fca93dbaa7baab793e3080bf90c2a8d4a9ea4c50f0092545c0f8b034c523f6ed1896b242d4f48edecda3e28405fc861546a54f52628780492a2e0f8709d9b0039bc68cefd0be94672cdba23e1869cd66a350a65aca59fb3fd60cd07cf85068f53c973c2eead2a5b34faaa3c8a3e0c060228b0336a5568f1e5154c39941b21082) (_J 69 (_V 3 0x151c2c504900afc156300381) (_J 69 (_V 26 0x95718b9856d8d179c3e5900ac98aa03f1452d142a78bd486ce81b686cea380ec4322c1d5bc2fbc2c1bd9de9b7f37c3b0c43fa3fbc36d15d1c317db1896ba0eb735e39ceb2b6315e420d0642945fe88094846bc08e032e73f34fcf874cf7f541920eac319fb88be1db7b3dc3df52f39454085d0046a4d35d2f671e8c6ed12373e73ad0d55fa1811a828853bba983f48fbda30464bdd1ca054c0469c08000e640108475341a40c470ec3fae2811a302000399004211d4d0690311c3b0feb8a04689830eb30c9f6937ca1e3b05ac79023895011a11acf794f64a33ad678051e67aaef183e79326e09478f3c8699acdb3eec86aaf92909a068e01383a3d20b3643efaf3ced7c30c9746542dff2be16c0256947597ca8ac3ad01e6e11911f40e9047451189e559a150c461e07743046380a525145ebc5e3588ad866f23d7e824a2918d2191a7afb4a64a78e49ee063f242d9573c4630d1c0270747a4166c87df5e79daf86192e118b06fbf5593ad32ccc91d26c30343621a284462868e01383a3d20b3643efaf3ced7c30c9711870ea8633f549f61e02148d909abd26497944618ac6ccb961f23fdb7c60dff556b0147824518505fd5a30581a8979453fac21e9526a190c460c09a7c83daf404c07147c46a02d2d872624e1282) (_J 69 (_V 26 0x31d083dd724845d3414c8558edd8e03f141b9a492f1a1a5de862665ab7a980ec410b88531421c763522d26156d69c3b0c16a8bfe39043215d6e1577ce09a0eb711f5c91cac5610c034f7a6b585f5525b8846bef54545606d65ef3837204f5a20dac1089da2df9b6ca6b4379b9c9b3fef2050046a446715291c3b00603ca86ca397181f54d811a80d8127c8d533a94c5589be846c80a64ac0469eaaa22b9969e4c66217518c7d5d8b90010a3aaa88ae65a79319885d4631f5762e400428880ff357c2f229fd327baf06eb08dcac3811a108ef588e75565c4ddd8b3260fca7003e78662ad84509a83cb84762e3e08c73c28909a022f40640cbe2f17f9a939325ef1918a7546540f538711606377ec045956d29645e772e11910a6a0d60b0a56a9db6130d72ca24200ff0463b70948204d8348982458593212d4cf7b908d0b3023aafcea1af43df6950b46c0d62ee0463045e80c8197c5e2ff3527264bde32314ea118b0253f2629e9cd47b66d310fc7ecdd3b2b4462822f40640cbe2f17f9a939325ef1918a75118704e2a520f0b9ed328ff27d445570fc6c4446183977897ec92da26fdffaf56b6df519ce3d18501ff47d5531b6d1812f842e2af683f6c1c460f37d0d1fcd3fcb638ad98879c90f682c021182) (_J 70 (_V 3 0x12c0b1aecfc072004380) (_J 70 (_V 26 0x18e841eeb92422e9a0a642ac76ec703f18040715d8f703d806460d112f7180ec402d044ef7c6af3eb7c59c6b4c6b43b0c04335b0052303eee440df136a160eb702ffa07b49ff1368a52cc2e02b79d97db846bc7d4f0c2bd8f99ec3f35412abe0dac02bc97f0315a014a182db4085f1b0beb0046a40ba80ce9a28ee2dea332822d165d8aba811a8023c11f77d24bb5bd7f4ace51e34cc7940469c7d99bc39b0f6c5fc4c047746cfd4d1010a31f666f0e6c3db17f13011dd1b3f534404288154bd92aec74f6d0d05985f0efe5dc03811a101ac1e5d6bc8919e436a3d4d7bff683e78120a017fb35a146460025bd2520ef7d909a5cfd809354f8b54bcdb2587184e3abe94256b408c0c9145eed242bf2d433541f13a109101baeacd960680114997e34ae935ea30d04638910eacf98fc36cedef408228cf5c1dd908d01dc4190ff16a400d630a673820bcd05e446300b9fb0126a9f16a979b64b0e309c757d2118b64528cf247138a3b0e7cab9f524ce53c422805cfd809354f8b54bcdb2587184e3abe91187d0a87cf2d8d6a1a8483714313d1006ac421809910bd732def639423ab655e5e4939a3d18556be0e665c241f5ce50094c1be36dfa4420c894e9971430e65f3d6e302a7652261c4a1182) (_J 70 (_V 26 0x4ab8c5cc2b6c68bce1f2c80564c5503f180c140dfdc648d18824e5783a8100ec4086f87ea76edabb14a79f1449c483b0c0c9a10f8338cc048d88b2e943cc0eb708fdc0a74accc8682e91909c285e43fdd046bd77bb98f4948746e5c4ed04fe40dac0834b2cf99b275e04bd0094de1258a9a0046a422f38ae3fdee7a3907a7c24004f0e053011a806b353b66b1c0b881b1481500ed10eb180469d78b94412ad97d1e73501950919d259c10a35e2e5104ab65f479cd4065424674967042883fdb0234bc5e384a1d8777a29c0527e5411a10503a3464109a1e45a8cf44619812c3e7836274442e0ec54f4b4adc9d185850ec109a0116d87baffda06a27c76f5afb8d23cd1f46540819ceebb5d1255f383df573198eb773c1191052f5ff790e313d143173386c7c8eaf0404639b2e226fe10a768c7c9d66a0d72c6a80908d0594265b9e4fef346d3462b977233bac5e463022db0f75ffb40d44f8edeb5f71a479a3e118b012ce88e2756e2f1827ed9658210936a804628116d87baffda06a27c76f5afb8d23cd1f11870271bf889751b6c0c01ff49e3df7786aa046181cb00bf8b6cf5777b3a19378211cbdc2ed185010478d303b04b459083900157adceb490460d9bc0e87767003fa64aea834a7215565ba1182) (_V 26 0x68e1d60632aefa5af5e3b5cd57372fd243183f4085cfcdb1f9b1f4a045e8506098c90c57cd71c1db17694d1d475f098251c5e044308272f7abc7ec160adbfa1585b9508b0408c552bea851776c19661d08103e65a1b06e3ade560baccb5e0778196f64ee4b97cbd828da23813af057a3f5431ef859b5ea1e42ec39def3a42b1e9fe07f6d0afe0abbc02781ee2ec56a34141013a98270872058a9d68f33af4d72bc39b932a696f84ea1901a85f82e120e243cd85cc34ed33eb7f80bc13a70cb6c222bba0f6269010c7bd6fb3323d6e63c34e8c32db088aee83d89a40431ef5beccc8f5b98f0d3a2e716c507197533a78bdb28c0209d3dbbf328154e868169bdefee0ecad8cc8f51a764081de5f119e022a63eebfc253e0eebd97f6080d8e3b9ac6f44e684846e318786c9c6d92f4d54d00cf65b7131acd39511f39173fdc678807e403a101b06a8e4fd376c4e44408350a0818a3ff97e648e1fc614f89b48954138e052b506a2ae5b0db45dde9585ce598ca9fcf0a4e35771f7edb5a3ba5be5deadb1f78188c67bd92e538c908dc630f0d938db25e9aa9a019ecb6e2635984e2c6746f35b0151aa84121ae066020a4e601063e938a4846e318786c9c6d92f4d54d00cf65b7131acc4e1cb30bf4bd58492c659bfc57dcf321383a7700393867b00647d29df19fd17966a140d034387fa03f64e141a64656ee2000c1ff3bfe39395b94e0de7307e61482))))))))))))))))))))
theorem tier4 (x:Point) (b:E8Base x) (lo:80000000<=e8Weight x)
 (hi:e8Weight x<=120000000) (u:tier4Unpaid x):False:=by
 have l:(-1351)*x.x20+(-300)*x.degreeGate<=-40000000:=by unfold e8Weight at lo;omega
 have h:1351*x.x20+300*x.degreeGate<=60000000:=by unfold e8Weight at hi;omega
 exact _go 176 (ctx x) (_B 62 e8BaseRows (_B 64 (_B 63 (_L (_le (_a (_m (-1351) _v6) (_m (-300) _v9)) (_n (-40000000)))) (_L (_le (_a (_m 1351 _v6) (_m 300 _v9)) (_n 60000000)))) tier4Prices))
  tier4Proof 71 ⟨b,⟨l,h⟩,u⟩ (by decide +kernel)
private def tier5Prices:=(_B 66 (_B 65 (_L (_al (_lt (_a (_m (-790) _v1) (_a (_m (-790) _v2) (_a (_m 134 _v3) (_a (_m (-916) _v4) (_m (-177) _v5))))) (_n (-378840027))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1580) _v1) (_a (_m (-1580) _v2) (_a (_m 268 _v3) (_a (_m (-1831) _v4) (_m (-354) _v5)))))) (_n (-757680055))) (_le (_a (_m 100000000 _v0) (_a (_m 235786152 _v1) (_a (_m 117876230 _v2) (_a (_m (-109617747) _v3) (_a (_m (-8219442) _v4) (_a (_m (-71315) _v5) (_m 14681651 _v6))))))) (_n 29183536950109))))) (_L (_al (_lt (_a (_m (-741) _v1) (_a (_m (-741) _v2) (_a (_m 327 _v3) (_a (_m (-826) _v4) (_m (-31) _v5))))) (_n (-323055664))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1482) _v1) (_a (_m (-1482) _v2) (_a (_m 654 _v3) (_a (_m (-1651) _v4) (_m (-62) _v5)))))) (_n (-646111329))) (_le (_a (_m 100000000 _v0) (_a (_m 237373785 _v1) (_a (_m 118670360 _v2) (_a (_m (-106573115) _v3) (_a (_m (-7308465) _v4) (_a (_m (-102133) _v5) (_m 17963496 _v6))))))) (_n 29662870451711)))))) (_B 67 (_L (_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-7000000))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256152468 _v1) (_a (_m 128067527 _v2) (_a (_m (-120158531) _v3) (_a (_m (-167) _v5) (_a (_m 25775014 _v6) (_a (_m 18180457 _v7) (_a (_m 33258482 _v8) (_m 6077794 _v9))))))))) (_n 31818116767707)))))) (_L (_al (_lt (_a (_m (-912) _v6) (_a (_m (-912) _v7) (_m (-75) _v9))) (_n (-38750000))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 300 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 600 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256151565 _v1) (_a (_m 128067089 _v2) (_a (_m (-120157464) _v3) (_a (_m (-139) _v5) (_a (_m 25830008 _v6) (_a (_m 18196035 _v7) (_a (_m 33258065 _v8) (_m 10583610 _v9))))))))) (_n 31857214959260))))))))
def tier5Unpaid (x:Point):Prop:=present (ctx x) tier5Prices
private def tier5Proof:UProof:=(_J 64 (_V 20 0x30abd4dfd4cc1b013e883cb04bd0133387b4210f21ea87ccef212d6e2507a5dd9a0d5dd1781a90806da4d65f37007a304cce1ed0843c81e88c38fd4e14bd0698826470f75c2f841e5c1599f8aaa531047955b34c4979d07d81e5006ecd06aee8bc078d2066f4fff7c9861e30accfc55529882078b0c0034d094a9741e285667e2aa94c4107871599f8aaa531041e195c05fba0d73224785bb202f9c052c941e0c0a7dea78461cdb50882) (_J 64 (_V 20 0x1855ea6fea661b013e883cb04bd0133387b4210f21ea87ccef212d6e2507a5dd9a0d5dd1781a90806da4d65f37007a304cce1ed0843c81e88c38fd4e14bd0698824c1b0cec451e1e5c1599f8aaa531047955b34c4979d07d81e5006ecd06aee8bc078d2066f4fff7c9861e30accfc55529882078b0c0034d094a9741e285667e2aa94c4107871599f8aaa531041e195c05fba0d73224785bb202f9c052c941e0c0a7dea78461cdb50882) (_J 65 (_V 21 0x54583126ea737466689c101d456c7d668b81f00183e376a718c787bd6675d18c651dcacb2a26a8299fdd2109141a628910aa5432fe18a39e99191d026902e818aea7a7c79295460aa30199d7463194772b2ca82a84b775fc03562f8e6b509982faf7550529fb0bbeef42a5c073448bbdf1c184248f4a951e6afa35ae04d83450782a52197f0c51cf4c8c8e8098d0ace6d19ceaa24636d6e2a3039a245def8e0c21247a0a8b04009a2f7bf329ebefa42a281cd122ef7c70610923d0a87073448bbdf1c184248f42a18741177610a8bbfba2594a854091300bae59539d677a2a0d5c6b53fbfca9c20edb48a82) (_J 65 (_V 21 0x2a2c18937539ba33349c101d456c7d668b81f00183e376a718c787bd6675d18c651dcacb2a26a8299fdd2109141a628910aa5432fe18a39e99191d026902e818aea7a7c79295460aa30199d7463194772b2ca82a84b775fc03562f8e6b509982fa4ea4a2dc2624d62272a5c073448bbdf1c184248f4a951e6afa35ae04d83450782a52197f0c51cf4c8c8e8098d0ace6d19ceaa24636d6e2a3039a245def8e0c21247a0a8b04009a2f7bf329ebefa42a281cd122ef7c70610923d0a87073448bbdf1c184248f42a18741177610a8bbfba2594a854091300bae59539d677a2a0d5c6b53fbfca9c20edb48a82) (_J 66 (_V 24 0x5dbe0c9bb02398bbfd702b08b11ce7233f8238008c0018ff7ad42ef86cfeee42afff47d5051c293f87bc0edfbf4b3984b7710826c8ca416529e2a83423a4e8aab07379c6e2a538271dcde2aa99482ca53c550684749d0aa60120c695c53dcf59a241002e94785dd0aed4cd369a24e8aa4053f878348ea935caf235c2e840456977a70af5b0cf87f14b99024b3046f8272eba5268a52e5406fd86f87e7dda7eeefdd0b9429bea19d546fda03b6dbe02e4848c3f6bbfd46a48cfb0f3cb8c12598237c13975d29345282e2c384209263b2fde9519f700b8a03432de1bc38b8a352cab82e2424b3046f8272eba5268a50b870eaf5fdf950fe7d2e737242e18883fb7da8ee7d77afbb1e0b850e70afdf490b4c354ed64c2e100581963342e6d71eac736158c82) (_J 66 (_V 22 0x1d760d28911385c40623255a67fb8e8430bed9b5abe029a5e6737e2d8daaa1300fbe028f09c879ccba92804c8596476c3af6f7e798bf9c1ea222015ed7f030db801770ef438b699ea3fc77cdddac83addf0e4acbe75a7d8dd2f6c32bdd9d8eb10320235fda5a2b486e889594989f103e78068699f01e33c69e98360a3f23ae00f9d3e2034e3bcfe8e05b5c41dcaa5743308425833659b61c6671a391ce429b36b7da0ed095862b4e9b7d9395de822ea9665ba869e0424c2dcd4f22e3fcc38654665bb1889c95f941191f42ecba082c4757abb6ea5f9138ac200423db5d60338d8a1644aa20538b867b4515108d01d122be9eecdbed5985b58ce113dcca4246300f32386cdf8ae7e308aa07d1ef8d58312118b0365c2e47455ebc44ff0b9a1150c5aca704620cd966d87199c68e47390a6cdadf683b108785418c66b0ba424b7d237e3c4d139100421b4257fb7815530f852a3dfdfa8dea7acd085b6a77cc03ea05b6ea879f99027256d1c420c40d08b11935e5adc7031e21c0dc8ef52a1182) (_J 66 (_V 22 0x75d834a2444e1710188c95699fee3a043081f6cdad5f014d2f339bf16c6d55098010be148eef0e0f47d65850838f659af43af4181442ebf60ca9230e00f1c91410eb80b8e7963c6f3d0e7f0141f539c383adc0f7fe7985298cfdb5417e33e600528fb118f576f11f9301caddabfe268752403e7834366ccbf8f606d44b59209a4da300f9d01f11102b56ca72af5f4da0c392d6489f846599b0eb7a56cb6983d6c4496e2c3e4db250950430c5cd59ac2d984078a84fba4240bf40464d6e57a390f2469558510e6c24af4efb5dc1191079de8ec55c2bcec08e61cef820bf9c800463c0daef014dd89472d985640e20fde6a941118d0e896703ee9fc1dc6ae2727ea489526c66463079942e54db2a4627b8f1d763980d25076118b1b2eee25ebf124597363ecab207b7f8b904620066c3ade95b2da60f5b1125b8b0f936c91187042a2d5a9f1a43d874089a793edc55f28046181a100af73dd22abafe741ab67a14d0af8518505bd1f4c08cd59cbdf27e6a53b1b67cba4460e06c1b6cf56ae0f9f5029938f2c83943121182) (_J 67 (_V 26 0xaf75a71ceda16b8e0467e8697be0c03f0c0aa4056be75019d8355c8be600d0ec2019ecb81be0a6d6586f19e02bb243b012575b6b5e2c8d7e6d696cacf9217f0fbe0f539fc0810457b9700efd112836e5b54d4b9ed1a17264c0c98d57cb0671610af0843ced36074a8496f80a0e10c36b126601b6c3b8081bc9af1ca9ff2171c410a85950977f9362ef04e33fc73b162bb3a0429c7b38ee4676bc2b99ed90585d5adab5010a6016fddd9fb5507a732ef7ce8fdaaf5fa50468c05bf7767ed541e9ccbbdf3a3f6abd7e9411a2603c6bfbbbc759b6f924dcd67b38e83e806d5352e7b4685c9930326355f2c19c5909a480e27bfad2388e34d56448be37962d3425409d08d990a9a417afc4d3e365a25430bf119201dc18cc53e1f482bc81f1ac60718b6008463807120a0fcbb8c8d022efc5662593d5e99918c0240713dfd691c471a6ab2245f1bcb1698462f91a0b9bbb88422b6d948ee97d43fd78108a051f0487c25fa7bd7f2878854818ac1c42240480e27bfad2388e34d56448be37962d311870100fd1147bd4982181290e397121bdeb8461807af7e09f1c3f4f6a767126f27f492b45d18502838ac78c8ff767e001b8c88dad051c204610802a837da18b03b86f045a0da75e1a1361182) (_J 67 (_V 22 0x479cd9ae6ca8cee1dfbc582f0d1e7366b9b2a33b877ef160bbe81a7f57e079c04732026f4318956f3db470359c09bb67f0576d500a6fa89b10642eb65e5f1ad6c944647f2fd0a9e2f19300057693a4242442a741cbc670c5e7befb0a89d6760c96018e0a4ab5b1ddd1ebffa3953254592e8fa48f87f6b0b364a6c0c93025f53d644be266d8a305c40383644b90cc610cc2bff2b50775a00c8f0ccf07454743453dac1092903234d4eaf0705500ec28d6a45630c8c7103bb00f840b579ae240678322d924da2ad2ac71ba9389ba740c880638292ad6c77747affe8e54321c3c1bed3aef8ed3d2400238e0c86217ca2e2b9c0b3eeb18f96673215cce30c66f2eb1986e5330d40c8403e4de775916931321dbf690320c07b9cc0a878ba0d2ce275fa640d82) (_J 67 (_V 22 0xd6d68d0b45fa6ca59f35082f0c06b6b4685a2fd3652cf9a840cbe030a13d9b78e7ed36ce82af529561e4012a59c68a09bb026f4829431456269a62af3032b40e342ecae31c398f1cc550b9e011a9c4dca39c656982c002e74ac6ce11d90ca29b1a4cf8480c9609540352c3c8a74c62551d59325616f122c6bc9b89195d71e4a0c930e3bb4bd779f32665ab64204d036440455acc7aa8efd10cca7b70a00d8f4cdad1baafb26d456467d7ae323404fd9243037754a21695c7c5c8d8c02a61d2e7d9908cc50d37f3a88362c096df44f9deb0e47b703593f00d8825500d4b0f229d3189547564321d68ae2b676eec18d40567a000c86c8df92f9c9bc20b3e9d34c6532140aca29b83d59e075d22016d400d8418781d41c152e13a44a953f0320c2e636664d8b181188e7482bfa0d82) (_V 26 0x142024117dc807aaf4bcbb04330c3574b31461a4f1a5e5ff28a0cc006bc21c33277c183c34e457144683af9f930e7a347a795431edbf0bb904cdab7f49be54ff32ec2893962d083ebca9b93866ac942096370890bac0179d2726a9d6c5cc7683f29f5e9303ea0072a2054ef86a0657b4d621e948b80fa79e26fa01055ce014fcc7736797c03a981d8255373e314b47882f3fc5664bc0fa30760954dcf8c52d1e20bcff15992f03e8806ebd27ae24e3e539854177ef0e0ea001336adfd26f953fccbb0a24e58b423e6808aec400dc1c4818c54e9139e535e4f9502a4ad44abeb3bb67da262ac5d111c3e441c03fb0717a77e60ca1b114ab72390f8e0d9ca80a0b7f15eaed62b694d193b23e3045762006e0e240c62a7489cf29af20f8b08674407c7b26537b30ecef17beca03e2805deab5115976195338e0aa5570950f8908aec400dc1c4818c54e9139e535e43e1c23e80032e21cd6bdd9aeaa61ad54a0f8610cd8b5bd06dd51f8755fb958510c53e14426524ba6196fc24d174c2af174fb0f84159f71429161cdeb51d338a95944e83e0c04123231ac5dba8acfd2c91052da7381082)))))))))))
theorem tier5 (x:Point) (b:E8Base x) (lo:120000000<=e8Weight x)
 (hi:e8Weight x<=165000000) (u:tier5Unpaid x):False:=by
 have l:(-1351)*x.x20+(-300)*x.degreeGate<=-60000000:=by unfold e8Weight at lo;omega
 have h:1351*x.x20+300*x.degreeGate<=82500000:=by unfold e8Weight at hi;omega
 exact _go 158 (ctx x) (_B 62 e8BaseRows (_B 64 (_B 63 (_L (_le (_a (_m (-1351) _v6) (_m (-300) _v9)) (_n (-60000000)))) (_L (_le (_a (_m 1351 _v6) (_m 300 _v9)) (_n 82500000)))) tier5Prices))
  tier5Proof 68 ⟨b,⟨l,h⟩,u⟩ (by decide +kernel)
private def tier6Prices:=(_B 65 (_L (_al (_lt (_a (_m (-790) _v1) (_a (_m (-790) _v2) (_a (_m 134 _v3) (_a (_m (-916) _v4) (_m (-177) _v5))))) (_n (-378840027))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1580) _v1) (_a (_m (-1580) _v2) (_a (_m 268 _v3) (_a (_m (-1831) _v4) (_m (-354) _v5)))))) (_n (-757680055))) (_le (_a (_m 100000000 _v0) (_a (_m 235786152 _v1) (_a (_m 117876230 _v2) (_a (_m (-109617747) _v3) (_a (_m (-8219442) _v4) (_a (_m (-71315) _v5) (_m 14681651 _v6))))))) (_n 29183536950109))))) (_B 66 (_L (_al (_lt (_a (_m (-741) _v1) (_a (_m (-741) _v2) (_a (_m 327 _v3) (_a (_m (-826) _v4) (_m (-31) _v5))))) (_n (-323055664))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-1482) _v1) (_a (_m (-1482) _v2) (_a (_m 654 _v3) (_a (_m (-1651) _v4) (_m (-62) _v5)))))) (_n (-646111329))) (_le (_a (_m 100000000 _v0) (_a (_m 237373785 _v1) (_a (_m 118670360 _v2) (_a (_m (-106573115) _v3) (_a (_m (-7308465) _v4) (_a (_m (-102133) _v5) (_m 17963496 _v6))))))) (_n 29662870451711))))) (_L (_al (_lt (_a (_m (-114) _v6) (_a (_m (-114) _v7) (_m (-5) _v9))) (_n (-7578125))) (_al (_lt (_a (_m (-378) _v1) (_a (_m (-378) _v2) (_a (_m 1618 _v3) (_a (_m (-378) _v5) (_a (_m 3648 _v6) (_a (_m 3648 _v7) (_m 160 _v9))))))) (_n (-63989653))) (_al (_lt (_a (_m (-1) _v0) (_a (_m (-756) _v1) (_a (_m (-756) _v2) (_a (_m 3236 _v3) (_a (_m (-756) _v5) (_a (_m 7296 _v6) (_a (_m 7296 _v7) (_m 320 _v9)))))))) (_n (-127979307))) (_le (_a (_m 100000000 _v0) (_a (_m 256152710 _v1) (_a (_m 128067644 _v2) (_a (_m (-120158817) _v3) (_a (_m (-175) _v5) (_a (_m 25760264 _v6) (_a (_m 18176279 _v7) (_a (_m 33258594 _v8) (_m 6074200 _v9))))))))) (_n 31821561156871))))))))
def tier6Unpaid (x:Point):Prop:=present (ctx x) tier6Prices
private def tier6Proof:UProof:=(_J 64 (_V 20 0x30abd4dfd4cc1b013e883cb04bd0133387b4210f21ea87ccef212d6e2507a5dd9a0d5dd1781a90806da4d65f37007a304cce1ed0843c81e88c38fd4e14bd0698826470f75c2f841e5c1599f8aaa531047955b34c4979d07d81e5006ecd06aee8bc078d2066f4fff7c9861e30accfc55529882078b0c0034d094a9741e285667e2aa94c4107871599f8aaa531041e195c05fba0d73224785bb202f9c052c941e0c0a7dea78461cdb50882) (_J 64 (_V 20 0x1855ea6fea661b013e883cb04bd0133387b4210f21ea87ccef212d6e2507a5dd9a0d5dd1781a90806da4d65f37007a304cce1ed0843c81e88c38fd4e14bd0698824c1b0cec451e1e5c1599f8aaa531047955b34c4979d07d81e5006ecd06aee8bc078d2066f4fff7c9861e30accfc55529882078b0c0034d094a9741e285667e2aa94c4107871599f8aaa531041e195c05fba0d73224785bb202f9c052c941e0c0a7dea78461cdb50882) (_J 65 (_V 21 0x54583126ea737466689c101d456c7d668b81f00183e376a718c787bd6675d18c651dcacb2a26a8299fdd2109141a628910aa5432fe18a39e99191d026902e818aea7a7c79295460aa30199d7463194772b2ca82a84b775fc03562f8e6b509982faf7550529fb0bbeef42a5c073448bbdf1c184248f4a951e6afa35ae04d83450782a52197f0c51cf4c8c8e8098d0ace6d19ceaa24636d6e2a3039a245def8e0c21247a0a8b04009a2f7bf329ebefa42a281cd122ef7c70610923d0a87073448bbdf1c184248f42a18741177610a8bbfba2594a854091300bae59539d677a2a0d5c6b53fbfca9c20edb48a82) (_J 65 (_V 21 0x2a2c18937539ba33349c101d456c7d668b81f00183e376a718c787bd6675d18c651dcacb2a26a8299fdd2109141a628910aa5432fe18a39e99191d026902e818aea7a7c79295460aa30199d7463194772b2ca82a84b775fc03562f8e6b509982fa4ea4a2dc2624d62272a5c073448bbdf1c184248f4a951e6afa35ae04d83450782a52197f0c51cf4c8c8e8098d0ace6d19ceaa24636d6e2a3039a245def8e0c21247a0a8b04009a2f7bf329ebefa42a281cd122ef7c70610923d0a87073448bbdf1c184248f42a18741177610a8bbfba2594a854091300bae59539d677a2a0d5c6b53fbfca9c20edb48a82) (_J 66 (_V 24 0x28a28134002eed69f03c2b0852b63d0596e6c9a08c096a2a5bdb826751ee46647d7b0a4208c7b8cb2c860400eaa311b12c2ac009d01f1bb599be7a9198aab04e80f8ddaccdf3d48cc2a9c13a03e376b337cf52330aa604e80f8ddaccdf3d48cc2a940523df886b5088589568aa4305d2b9ada75bd12f2242a8cff2328d0719d5872c970aa2a61d1086904951555eb12a67fac2a925ba51d493ffbca95121d4598b5efb2986a43842e482247490ed93d4cf00b3244b8c07f585524b74a3a927ff782e2c1f4cb395a9e42639ec0790b8a028e685303fb07ddbf9c902e240feb0aa496e947524ffef0b8707d814f4f853d66db84ab02e1842ddc2bdc9549f5d0352d0b85a13dcaf29d1f8973d2d62a12b415977e6bc4775b5a084cb82) (_J 66 (_V 22 0x1d760d28911385c40623255a67fb8e8430bed9b5abe029a5e6737e2d8daaa1300fbe028f09c879ccba92804c8596476c3af6f7e798bf9c1ea222015ed7f030db801770ef438b699ea3fc77cdddac83addf0e4acbe75a7d8dd2f6c32bdd9d8eb10320235fda5a2b486e889594989f103e78068699f01e33c69e98360a3f23ae00f9d3e2034e3bcfe8e05b5c41dcaa5743308425833659b61c6671a391ce429b36b7da0ed095862b4e9b7d9395de822ea9665ba869e0424c2dcd4f22e3fcc38654665bb1889c95f941191f42ecba082c4757abb6ea5f9138ac200423db5d60338d8a1644aa20538b867b4515108d01d122be9eecdbed5985b58ce113dcca4246300f32386cdf8ae7e308aa07d1ef8d58312118b0365c2e47455ebc44ff0b9a1150c5aca704620cd966d87199c68e47390a6cdadf683b108785418c66b0ba424b7d237e3c4d139100421b4257fb7815530f852a3dfdfa8dea7acd085b6a77cc03ea05b6ea879f99027256d1c420c40d08b11935e5adc7031e21c0dc8ef52a1182) (_J 66 (_V 22 0x75d834a2444e1710188c95699fee3a043081f6cdad5f014d2f339bf16c6d55098010be148eef0e0f47d65850838f659af43af4181442ebf60ca9230e00f1c91410eb80b8e7963c6f3d0e7f0141f539c383adc0f7fe7985298cfdb5417e33e600528fb118f576f11f9301caddabfe268752403e7834366ccbf8f606d44b59209a4da300f9d01f11102b56ca72af5f4da0c392d6489f846599b0eb7a56cb6983d6c4496e2c3e4db250950430c5cd59ac2d984078a84fba4240bf40464d6e57a390f2469558510e6c24af4efb5dc1191079de8ec55c2bcec08e61cef820bf9c800463c0daef014dd89472d985640e20fde6a941118d0e896703ee9fc1dc6ae2727ea489526c66463079942e54db2a4627b8f1d763980d25076118b1b2eee25ebf124597363ecab207b7f8b904620066c3ade95b2da60f5b1125b8b0f936c91187042a2d5a9f1a43d874089a793edc55f28046181a100af73dd22abafe741ab67a14d0af8518505bd1f4c08cd59cbdf27e6a53b1b67cba4460e06c1b6cf56ae0f9f5029938f2c83943121182) (_V 26 0xd1dba9b1e601d0160102b081e0f90a108b62f63d540ac0031277d3989d91c0d31f0db032f8049819e24103e70d9419ffad00daf333f18fdff381c083626b00721476fb1eece540e4637e720da80229cc3b9554289a0c5bd58c50369efc0acce30bf2f75151664e80ca608e8f654b7b0cb3a0eb3542868368c23a3d952dec32ce83acd50a1a0da2028bcd88d0cac40a1e85ed7d32812e3cfa628bfefd1dc26a5320c9a015b1e4d4e0b48c9ce6d052a743654106d03a4960a737177d4cfc0c9301bd7128d0221500e378974bc0364835432fd6131a7836b46f397860d8e5635a2bfb218fbad14d46c7232342227f5ec4498533cb4b932f614d8c0ad8f26a705a464e73682953a0362c0dba70aa4fa07b315e5dc15a18d8a056c7935382d232739b414a9d0361c107f527fbd8c5195d9322c3548d860819354e3f0fcffad0e72a83ad3614374ad1ed4d31dbab63c0a7f080d8408ab3d1f7e7a019e9ee6d9fe44360e4b0508e58f23ca1beeb16937d0d82))))))))
theorem tier6 (x:Point) (b:E8Base x) (lo:165000000<=e8Weight x)
 (hi:e8Weight x<=1040000000) (u:tier6Unpaid x):False:=by
 have l:(-1351)*x.x20+(-300)*x.degreeGate<=-82500000:=by unfold e8Weight at lo;omega
 have h:1351*x.x20+300*x.degreeGate<=520000000:=by unfold e8Weight at hi;omega
 exact _go 158 (ctx x) (_B 62 e8BaseRows (_B 64 (_B 63 (_L (_le (_a (_m (-1351) _v6) (_m (-300) _v9)) (_n (-82500000)))) (_L (_le (_a (_m 1351 _v6) (_m 300 _v9)) (_n 520000000)))) tier6Prices))
  tier6Proof 67 ⟨b,⟨l,h⟩,u⟩ (by decide +kernel)
structure E8Prices (x : Point) : Prop where
 b0:0<=e8Weight x->e8Weight x<=24000000->tier0Unpaid x
 b1:24000000<=e8Weight x->e8Weight x<=36000000->tier1Unpaid x
 b2:36000000<=e8Weight x->e8Weight x<=55000000->tier2Unpaid x
 b3:55000000<=e8Weight x->e8Weight x<=80000000->tier3Unpaid x
 b4:80000000<=e8Weight x->e8Weight x<=120000000->tier4Unpaid x
 b5:120000000<=e8Weight x->e8Weight x<=165000000->tier5Unpaid x
 b6:165000000<=e8Weight x->e8Weight x<=1040000000->tier6Unpaid x
theorem e8lo63 (x:Point) (b:E8Base x) (pay:E8Prices x)
 (thin:0<=x.x20/\x.x20<=286500)
 (gate:0<=x.degreeGate/\x.degreeGate<=427000):False:=by
 have range:0<=e8Weight x/\e8Weight x<=1030323000:=by unfold e8Weight;omega
 by_cases u0:e8Weight x<=24000000
 ·exact tier0 x b (by omega) u0 (pay.b0 (by omega) u0)
 by_cases u1:e8Weight x<=36000000
 ·exact tier1 x b (by omega) u1 (pay.b1 (by omega) u1)
 by_cases u2:e8Weight x<=55000000
 ·exact tier2 x b (by omega) u2 (pay.b2 (by omega) u2)
 by_cases u3:e8Weight x<=80000000
 ·exact tier3 x b (by omega) u3 (pay.b3 (by omega) u3)
 by_cases u4:e8Weight x<=120000000
 ·exact tier4 x b (by omega) u4 (pay.b4 (by omega) u4)
 by_cases u5:e8Weight x<=165000000
 ·exact tier5 x b (by omega) u5 (pay.b5 (by omega) u5)
 exact tier6 x b (by omega) (by omega) (pay.b6 (by omega) (by omega))
def newsharp_1d6dfb8eb9 (x:Point):Prop:=
 (((-2976)*x.x20 < -98736636)\/((-2636)*x.x4+((-2636)*x.x5+(390*x.x6+((-2958)*x.z+((-2636)*x.x7+(2976*x.x20))))) < -1135715606)\/((-1)*x.x1+((-2636)*x.x4+((-2636)*x.x5+(390*x.x6+((-2957)*x.z+((-2636)*x.x7+(2976*x.x20)))))) < -1135715607)\/(100000000*x.x1+(230403515*x.x4+(115190488*x.x5+((-106470820)*x.x6+((-8433171)*x.z+(264*x.x7+(17065240*x.x20))))))<=29191277029203))
theorem newsharp_1d6dfb8eb9_of_guard {x:Point}
 (pay:((-2976)*x.x20>=-98736636)->
  ((-2636)*x.x4+((-2636)*x.x5+(390*x.x6+((-2958)*x.z+((-2636)*x.x7+(2976*x.x20)))))>=-1135715606)->
  ((-1)*x.x1+((-2636)*x.x4+((-2636)*x.x5+(390*x.x6+((-2957)*x.z+((-2636)*x.x7+(2976*x.x20))))))>=-1135715607)->
  (100000000*x.x1+(230403515*x.x4+(115190488*x.x5+((-106470820)*x.x6+((-8433171)*x.z+(264*x.x7+(17065240*x.x20))))))<=29191277029203)):newsharp_1d6dfb8eb9 x:=by
 unfold newsharp_1d6dfb8eb9
 omega
def newsharp_6d7d2435cf (x:Point):Prop:=
 (((-1422)*x.x20+((-428)*x.degreeGate) < -54408076)\/((-1304)*x.x4+((-1304)*x.x5+(38*x.x6+((-1524)*x.z+((-1304)*x.x7+(1422*x.x20+(428*x.degreeGate)))))) < -560972607)\/((-1)*x.x1+((-1304)*x.x4+((-1304)*x.x5+(38*x.x6+((-1523)*x.z+((-1304)*x.x7+(1422*x.x20+(428*x.degreeGate))))))) < -560972608)\/(100000000*x.x1+(229815608*x.x4+(114884279*x.x5+((-108009268)*x.x6+((-8979431)*x.z+(69*x.x7+(15708907*x.x20+(15957697*x.degreeGate)))))))<=28952946157504))
theorem newsharp_6d7d2435cf_of_guard {x:Point}
 (pay:((-1422)*x.x20+((-428)*x.degreeGate)>=-54408076)->
  ((-1304)*x.x4+((-1304)*x.x5+(38*x.x6+((-1524)*x.z+((-1304)*x.x7+(1422*x.x20+(428*x.degreeGate))))))>=-560972607)->
  ((-1)*x.x1+((-1304)*x.x4+((-1304)*x.x5+(38*x.x6+((-1523)*x.z+((-1304)*x.x7+(1422*x.x20+(428*x.degreeGate)))))))>=-560972608)->
  (100000000*x.x1+(229815608*x.x4+(114884279*x.x5+((-108009268)*x.x6+((-8979431)*x.z+(69*x.x7+(15708907*x.x20+(15957697*x.degreeGate)))))))<=28952946157504)):newsharp_6d7d2435cf x:=by
 unfold newsharp_6d7d2435cf
 omega
def uAQF_0BasePrices (x:Point):Prop:=present (ctx x) (_B 1 (_L pay_NewTail711_3) (_L pay_63))
theorem uAQF_0Prices {x:Point} (p:uAQF_0BasePrices x)
 (n0:newsharp_1d6dfb8eb9 x):uAQF_0Unpaid x:=
 ⟨p.1,⟨p.2,n0⟩⟩
def uAQF_1BasePrices (x:Point):Prop:=present (ctx x) (_B 1 (_L pay_NewTail711_3) (_L pay_63))
theorem uAQF_1Prices {x:Point} (p:uAQF_1BasePrices x)
 (n0:newsharp_1d6dfb8eb9 x):uAQF_1Unpaid x:=
 ⟨p.1,⟨p.2,n0⟩⟩
def u3lo63_0BasePrices (x:Point):Prop:=present (ctx x) (_B 1 (_L pay_63) (_B 2 (_L pay_clip_uAQF_0_1) (_L pay_global_0_1)))
theorem u3lo63_0Prices {x:Point} (p:u3lo63_0BasePrices x)
 (n0:newsharp_6d7d2435cf x):u3lo63_0Unpaid x:=
 ⟨⟨p.1,p.2.1⟩,⟨p.2.2,n0⟩⟩
def u3lo63_1BasePrices (x:Point):Prop:=present (ctx x) (_B 1 (_L pay_63) (_B 2 (_L pay_clip_uAQF_0_1) (_L pay_global_0_1)))
theorem u3lo63_1Prices {x:Point} (p:u3lo63_1BasePrices x)
 (n0:newsharp_6d7d2435cf x):u3lo63_1Unpaid x:=
 ⟨⟨p.1,p.2.1⟩,⟨p.2.2,n0⟩⟩
end ProximityPrize.SubmissionBinaryLower.ucl.Scalar77
namespace ProximityPrize.SubmissionBinaryLower.ucl.Scalar77
set_option autoImplicit false
/-- All four inequalities refer to the same joint mass. β has been
cleared by using x18 - x19 = 2β. -/
structure Shared77 (x : Point) : Prop where
 mass:0<=x.j8
 directFee:x.j8<=x.x15-2*x.x19
 fee:96*x.j8<=2097152+33*(x.x15-2*x.x19)+4*(x.x18-x.x19)
 cover:x.x15-2*x.x19<=28672\/38464<=x.x15-2*x.x19\/
  x.x15-2*x.x19<=2*(x.x18-x.x19)+1728\/5*x.j8<=71546+2*(x.x15-2*x.x19)
theorem Shared77.rows {x:Point} (t:Shared77 x) :
 (-33)*x.x15+((-4)*x.x18+(70*x.x19+96*x.j8))<=2097152/\
 (-1)*x.x15+(2*x.x19+x.j8)<=0/\
 (x.x15+(-2)*x.x18<=1728\/(-2)*x.x15+(4*x.x19+5*x.j8)<=71546\/
  x.x15+(-2)*x.x19<=28672\/(-1)*x.x15+2*x.x19<=-38464):=by
 obtain ⟨_,u,f,c⟩:=t
 omega
/-- At height eight the flat alternative is used only with its high payment.
Parity of the doubled determinant rules out the intermediate value. -/
structure Flat77 (x : Point) : Prop where
 high:16*65351<=16*(x.x15-2*x.x19)+(x.x18-x.x19)
 gap:x.x10+6<=2*x.x1\/2*x.x1<=x.x10+4
theorem flat77 (x:Point) (even:2 ∣ x.x10) (wd:ℤ)
 (beta:2*wd=x.x18-x.x19) (high:8*65351<=8*(x.x15-2*x.x19)+wd) :
 Flat77 x:=by
 obtain ⟨k,hk⟩:=even
 exact ⟨by omega,by omega⟩
open CutSumF
theorem Flat77.row {x:Point} (t:Flat77 x) :
 (-16)*x.x15+((-1)*x.x18+33*x.x19)<=-1045616:=by
 have h:=t.high
 omega
def uAQF_0Core (x:Point):Prop:=present (ctx x) (_B 9 (_B 4 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row46) (_L row17))) (_B 6 (_B 5 (_L row3) (_L row4)) (_B 7 (_L row6) (_B 8 (_L row18) (_L row7))))) (_B 14 (_B 11 (_B 10 (_L row19) (_L row8)) (_B 12 (_L row9) (_B 13 (_L row68) (_L row10)))) (_B 16 (_B 15 (_L row54) (_L row140)) (_B 17 (_L row105) (_B 18 (_L row115) (_L row123))))))
theorem uAQF_0Inputs {x:Point} (p:uAQF_0Core x) (q:Flat77 x):uAQF_0Native x:=
 ⟨⟨⟨⟨p.1.1.1.1,p.1.1.1.2⟩,⟨p.1.1.2.1,⟨p.1.1.2.2,p.1.2.1.1⟩⟩⟩,⟨⟨p.1.2.1.2,p.1.2.2.1⟩,⟨p.1.2.2.2.1,⟨p.1.2.2.2.2,p.2.1.1.1⟩⟩⟩⟩,⟨⟨⟨p.2.1.1.2,p.2.1.2.1⟩,⟨p.2.1.2.2.1,⟨p.2.1.2.2.2,p.2.2.1.1⟩⟩⟩,⟨⟨q.row,p.2.2.1.2⟩,⟨p.2.2.2.1,⟨p.2.2.2.2.1,p.2.2.2.2.2⟩⟩⟩⟩⟩
def uAQF_1Core (x:Point):Prop:=present (ctx x) (_B 10 (_B 5 (_B 2 (_B 1 (_L row0) (_L row1)) (_B 3 (_L row46) (_B 4 (_L row17) (_L row3)))) (_B 7 (_B 6 (_L row4) (_L row18)) (_B 8 (_L row7) (_B 9 (_L row19) (_L row9))))) (_B 15 (_B 12 (_B 11 (_L row68) (_L row103)) (_B 13 (_L row54) (_B 14 (_L row41) (_L row42)))) (_B 17 (_B 16 (_L row24) (_L row140)) (_B 18 (_L row105) (_B 19 (_L row115) (_L row123))))))
theorem uAQF_1Inputs {x:Point} (p:uAQF_1Core x) (q:Flat77 x):uAQF_1Native x:=
 ⟨⟨⟨⟨p.1.1.1.1,p.1.1.1.2⟩,⟨p.1.1.2.1,⟨p.1.1.2.2.1,p.1.1.2.2.2⟩⟩⟩,⟨⟨p.1.2.1.1,p.1.2.1.2⟩,⟨p.1.2.2.1,⟨p.1.2.2.2.1,p.1.2.2.2.2⟩⟩⟩⟩,⟨⟨⟨p.2.1.1.1,p.2.1.1.2⟩,⟨p.2.1.2.1,⟨p.2.1.2.2.1,p.2.1.2.2.2⟩⟩⟩,⟨⟨p.2.2.1.1,⟨q.row,p.2.2.1.2⟩⟩,⟨p.2.2.2.1,⟨p.2.2.2.2.1,p.2.2.2.2.2⟩⟩⟩⟩⟩
def u3lo63_0Core (x:Point):Prop:=present (ctx x) (_B 14 (_B 7 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 5 (_B 4 (_L row17) (_L row3)) (_B 6 (_L row4) (_L row146)))) (_B 10 (_B 8 (_L row6) (_B 9 (_L row18) (_L row113))) (_B 12 (_B 11 (_L row7) (_L row19)) (_B 13 (_L row8) (_L row68))))) (_B 21 (_B 17 (_B 15 (_L row76) (_B 16 (_L row147) (_L row10))) (_B 19 (_B 18 (_L row103) (_L row54)) (_B 20 (_L row12) (_L row14)))) (_B 24 (_B 22 (_L row148) (_B 23 (_L row152) (_L row83))) (_B 26 (_B 25 (_L row105) (_L row114)) (_B 27 (_L row115) (_L row123))))))
theorem u3lo63_0Inputs {x:Point} (p:u3lo63_0Core x) (q:Shared77 x):u3lo63_0Native x:=
 ⟨⟨⟨⟨p.1.1.1.1,⟨p.1.1.1.2.1,p.1.1.1.2.2⟩⟩,⟨⟨p.1.1.2.1.1,p.1.1.2.1.2⟩,⟨p.1.1.2.2.1,p.1.1.2.2.2⟩⟩⟩,⟨⟨⟨p.1.2.1.1,p.1.2.1.2.1⟩,⟨p.1.2.1.2.2,p.1.2.2.1.1⟩⟩,⟨⟨p.1.2.2.1.2,p.1.2.2.2.1⟩,⟨p.1.2.2.2.2,p.2.1.1.1⟩⟩⟩⟩,⟨⟨⟨⟨p.2.1.1.2.1,p.2.1.1.2.2⟩,⟨p.2.1.2.1.1,p.2.1.2.1.2⟩⟩,⟨⟨p.2.1.2.2.1,p.2.1.2.2.2⟩,⟨p.2.2.1.1,q.rows.1⟩⟩⟩,⟨⟨⟨q.rows.2.1,q.rows.2.2⟩,⟨p.2.2.1.2.1,p.2.2.1.2.2⟩⟩,⟨⟨p.2.2.2.1.1,p.2.2.2.1.2⟩,⟨p.2.2.2.2.1,p.2.2.2.2.2⟩⟩⟩⟩⟩
def u3lo63_1Core (x:Point):Prop:=present (ctx x) (_B 12 (_B 6 (_B 3 (_B 1 (_L row0) (_B 2 (_L row1) (_L row46))) (_B 4 (_L row17) (_B 5 (_L row3) (_L row4)))) (_B 9 (_B 7 (_L row18) (_B 8 (_L row113) (_L row7))) (_B 10 (_L row19) (_B 11 (_L row68) (_L row10))))) (_B 18 (_B 15 (_B 13 (_L row103) (_B 14 (_L row54) (_L row12))) (_B 16 (_L row41) (_B 17 (_L row42) (_L row24)))) (_B 21 (_B 19 (_L row148) (_B 20 (_L row152) (_L row83))) (_B 23 (_B 22 (_L row105) (_L row114)) (_B 24 (_L row115) (_L row123))))))
theorem u3lo63_1Inputs {x:Point} (p:u3lo63_1Core x) (q:Shared77 x):u3lo63_1Native x:=
 ⟨⟨⟨⟨p.1.1.1.1,⟨p.1.1.1.2.1,p.1.1.1.2.2⟩⟩,⟨p.1.1.2.1,⟨p.1.1.2.2.1,p.1.1.2.2.2⟩⟩⟩,⟨⟨p.1.2.1.1,⟨p.1.2.1.2.1,p.1.2.1.2.2⟩⟩,⟨⟨p.1.2.2.1,p.1.2.2.2.1⟩,⟨p.1.2.2.2.2,p.2.1.1.1⟩⟩⟩⟩,⟨⟨⟨p.2.1.1.2.1,⟨p.2.1.1.2.2,p.2.1.2.1⟩⟩,⟨⟨p.2.1.2.2.1,p.2.1.2.2.2⟩,⟨p.2.2.1.1,q.rows.1⟩⟩⟩,⟨⟨q.rows.2.1,⟨p.2.2.1.2.1,p.2.2.1.2.2⟩⟩,⟨⟨p.2.2.2.1.1,p.2.2.2.1.2⟩,⟨p.2.2.2.2.1,p.2.2.2.2.2⟩⟩⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.ucl.Scalar77
