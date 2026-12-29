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
 low:0<= e
 ldet:x 10+x 12+3*e+5<=2*x 1
 lphi:2*x 13+x 12+5*e+3<=2*x 1
 ldeg:2*x 13+1<= x 8+x 9
 lbs:x 9+2*e+2<= x 1
 fst:2*(x 17+x 14)+e<=2*x 16+x 1-4 \/
  4*(x 17+x 14)+3*e<=4*x 16+2*(x 9+x 1-x 13)-x 12-7
 sh:x 11+e<= x 13+x 1-4\/terminalSmall.umR x
 lk:x 10+5*e+5<=2*x 1
 lq:2*x 13+7*e+3<=2*x 1
theorem RoofRows48.cut {x:ℕ->ℚ} {e:ℚ} (h:RoofRows48 x e) (row:DegreeRows x):
  x 11-x 13-x 1+7/2-x 12/2+e<=0 \/
   (terminalSmall.umR x/\terminalSmall.utU x /\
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
noncomputable def Move48.tail51 (x:ℕ->ℚ) (z ee:ℚ):=0<=ee /\
 1000000*x 1+2416768*x 4+1208279*x 5-1107703*x 6-74453*z+33295*ee<294803000000
structure Move48 (x:ℕ->ℚ) (z ee db dt du ix sl back:ℚ):Prop where
 core:Core48 x z
 tail:Move48.tail51 x z ee
 roof:RoofRows48 x ix
 dn:0<= db
 tn:0<= dt
 un:0<= du
 sn:0<= sl
 si:sl <= ix
 ht:z+4*dt<=x 8
 ha:x 8+4*ix+sl<= x 1
 hb:x 9+2*ix+sl+2<= x 1
 hm:x 10+4*ix+sl+5<=2*x 1
 bn:0<= back
def Move48.uA25 (x:ℕ->ℚ) (dt j gain o d ix:ℚ):Prop :=
 100000000*x 1+136862000*x 4+130236400*x 5+242650000*j+150274000*dt+165600000*ix+84298*gain <=
  30417500000000+120076100*x 6+3051000000*o+415500000*d
def Move48.uCSZ (x:ℕ->ℚ) (dt j gain o d ix:ℚ):Prop :=
 100000000*x 1+136862000*x 4+130236400*x 5+213850000*j+139074000*dt+149000000*ix+84298*gain <=
  30417500000000+120076100*x 6+3051000000*o+415500000*d
end ProximityPrize.SubmissionBinaryLower.ucl
end UnitG48Move
end
section
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uBRK (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 32<=yDegree x /\
 6*db+5*dp<=1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)
def uBRL (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 64<=yDegree x /\ yDegree x<=18560 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\
 67*db+59*dp<=8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) /\
 4518*db+4000*dp<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8) /\
 245*db+215*dp<=30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8) /\
 154*db+136*dp<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRS (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 18624<=yDegree x /\
 35*db+31*dp<=4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) /\
 4518*db+4000*dp<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8) /\
 154*db+136*dp<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRT (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 128<=yDegree x /\ yDegree x<=2560 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) /\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((yDegree x))+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRU (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 2560<=yDegree x /\ yDegree x<=9344 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) /\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) /\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) /\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRV (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 9472<=yDegree x /\ yDegree x<=11904 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) /\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) /\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRW (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 12032<=yDegree x /\ yDegree x<=14208 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) /\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) /\
 17598*db+15576*dp<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8) /\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRX (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 14336<=yDegree x /\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) /\
 17598*db+15576*dp<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8)
def uBRY (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 256<=yDegree x /\ yDegree x<=8192 /\
 166*db+146*dp<=20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8) /\
 7490*db+6612*dp<=878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8) /\
 169913*db+150001*dp<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8) /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 6495*db+5743*dp<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRZ (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 8448<=yDegree x /\
 58*db+51*dp<=7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) /\
 169913*db+150001*dp<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8) /\
 705*db+623*dp<=82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8) /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 6495*db+5743*dp<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRM (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 512<=yDegree x /\ yDegree x<=3584 /\
 154*db+136*dp<=18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8) /\
 85*db+75*dp<=10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 44078*db+38916*dp<=5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8)
def uBRN (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 4096<=yDegree x /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 880943*db+778320*dp<=102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8)
def uBRO (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 1024<=yDegree x /\ yDegree x<=3072 /\
 137*db+121*dp<=16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8) /\
 93579*db+82645*dp<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8) /\
 88192*db+77882*dp<=10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8) /\
 7925*db+7001*dp<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRP (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 4096<=yDegree x /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 93579*db+82645*dp<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8) /\
 7925*db+7001*dp<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRQ (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 2048<=yDegree x /\ yDegree x<=2048 /\
 109*db+96*dp<=13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8) /\
 1213*db+1071*dp<=142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8)
def uBRR (x:ℕ->ℚ) (db dp:ℚ) : Prop :=
 4096<=yDegree x /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 280652*db+247934*dp<=32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8) /\
 6502*db+5744*dp<=758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8) /\
 47*db+41*dp<=6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)
def EdgeLow128Price76 (x:ℕ->ℚ) (db dp fund:ℚ) : Prop :=
  yDegree x<=768 \/
  (768<=yDegree x /\ yDegree x<=2048 /\ 8205*db+8204*dp<=1*(x 10/2)+8203*uDegree x+(-8197)*yDegree x+(-4940)*qDegree x+6397*(x 4+x 5)+(-9999)*x 6-105408+10001*(27*yDegree x/100)+2471*((x 18-x 19)/2+yDegree x/4)+578*((6*(x 18-x 19)+yDegree x)/8)+144*fund) \/
  (2048<=yDegree x /\ yDegree x<=3840 /\ 8220*db+8219*dp<=1*(x 10/2)+8218*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7505*(x 4+x 5)+(-9999)*x 6-105600+10001*((yDegree x-1370)/2)+2476*((x 18-x 19)/2+yDegree x/4)+576*((6*(x 18-x 19)+yDegree x)/8)+144*fund) \/
  (3840<=yDegree x /\ yDegree x<=6144 /\ 82137*db+82136*dp<=1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((yDegree x-1460)/2)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund) \/
  (6144<=yDegree x /\ 82137*db+82136*dp<=1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((28735+176*yDegree x)/512)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund)
def EdgeMid128Price76 (x:ℕ->ℚ) (db dp fund:ℚ) : Prop :=
  9472<=yDegree x \/
  82137*db+82136*dp<=1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((899376+246*yDegree x-276*((x 18-x 19)/2))/1000)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund
def EdgeHigh256Price76 (x:ℕ->ℚ) (db dp fund:ℚ) : Prop :=
  4609<=yDegree x \/
  8220*db+8219*dp<=1*(x 10/2)+8218*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(698)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund
def EdgeWide64Price76 (x:ℕ->ℚ) (db dp fund:ℚ) : Prop :=
  17280<=yDegree x \/
  50444*db+50152*dp<=292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((17054+yDegree x)/5)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund
def up6 (x:ℕ->ℚ) (db dp fund:ℚ) : Prop :=
 (107*db+87*dp<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) /\ uBRK x db dp) \/
 (5955*db+5243*dp<=712*(x 10/2)+4531*uDegree x+(-5237)*yDegree x+(-3066)*qDegree x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+yDegree x)/3)+1535*((x 18-x 19)/2+yDegree x/4)+357*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3073)*qDegree x+4754*(x 4+x 5)+(-9999)*x 6-16392+4753*((17408+yDegree x)/3)+1538*((x 18-x 19)/2+yDegree x/4)+415*((6*(x 18-x 19)+yDegree x)/8)+105*fund /\ ((6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)) /\ uBRL x db dp))) \/
 (5882*db+5182*dp<=700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (891848*db+891847*dp<=1*(x 10/2)+891846*uDegree x+(-891843)*yDegree x+(-525550)*qDegree x+833787*(x 4+x 5)+(-999999)*x 6-2802936+1*(yDegree x)+262776*((x 18-x 19)/2+yDegree x/4)+70961*((6*(x 18-x 19)+yDegree x)/8)+17740*fund /\ ((6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 6*db+5*dp<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 30*db+30*dp<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ uBRS x db dp))) \/
 (6096*db+5369*dp<=727*(x 10/2)+4642*uDegree x+(-5362)*yDegree x+(-3264)*qDegree x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*yDegree x)/20)+1633*((x 18-x 19)/2+yDegree x/4)+364*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ uBRT x db dp) \/
 (5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4517*(x 4+x 5)+(-6088)*x 6-32864+10001*(11*yDegree x/20)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*fund /\ ((6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 39*db+39*dp<=39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*fund) /\ uBRU x db dp)) \/
 (50444*db+50152*dp<=292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((4550+yDegree x)/3)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund /\ (5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4509*(x 4+x 5)+(-6095)*x 6-32864+10001*(13*yDegree x/25)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*fund /\ ((39*db+39*dp<=39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) /\ 45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund /\ uBRV x db dp)))) \/
 (503137*db+501049*dp<=2088*(x 10/2)+498961*uDegree x+(-501043)*yDegree x+(-308566)*qDegree x+455142*(x 4+x 5)+(-610751)*x 6-3291376+1000001*((4550+yDegree x)/3)+154284*((x 18-x 19)/2+yDegree x/4)+37515*((6*(x 18-x 19)+yDegree x)/8)+9118*fund /\ ((50*db+50*dp<=50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) /\ 45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund /\ (uBRW x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))) \/
 (EdgeWide64Price76 x db dp fund /\ (8036*db+8018*dp<=18*(x 10/2)+8000*uDegree x+(-8010)*yDegree x+(-4853)*qDegree x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+yDegree x)/3)+2428*((x 18-x 19)/2+yDegree x/4)+592*((6*(x 18-x 19)+yDegree x)/8)+146*fund /\ ((107*db+107*dp<=107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*fund) /\ (22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) /\ (uBRX x db dp /\ 56*db+56*dp<=56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))))) \/
 (EdgeLow128Price76 x db dp fund /\ (8231*db+8230*dp<=1*(x 10/2)+8229*uDegree x+(-8226)*yDegree x+(-4957)*qDegree x+8959*(x 4+x 5)+(-9999)*x 6-105760+10001*((400+2*yDegree x)/5)+2480*((x 18-x 19)/2+yDegree x/4)+577*((6*(x 18-x 19)+yDegree x)/8)+144*fund /\ ((56*db+55*dp<=(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (55*db+55*dp<=55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund /\ 519*db+519*dp<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund /\ (uBRY x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) \/
 (5663*db+5006*dp<=657*(x 10/2)+4349*uDegree x+(-4999)*yDegree x+(-2919)*qDegree x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(yDegree x)+1461*((x 18-x 19)/2+yDegree x/4)+329*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (EdgeMid128Price76 x db dp fund /\ (82344*db+82344*dp<=0*(x 10/2)+82344*uDegree x+(-82344)*yDegree x+(-48957)*qDegree x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(yDegree x)+24479*((x 18-x 19)/2+yDegree x/4)+5692*((6*(x 18-x 19)+yDegree x)/8)+1423*fund /\ (519*db+519*dp<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund /\ (uBRZ x db dp /\ 125*db+125*dp<=125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*fund))))) \/
 (8217*db+8216*dp<=1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(yDegree x/3)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund /\ ((51*db+50*dp<=(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund /\ 6140*db+5424*dp<=716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8)) /\ (8*db+7*dp<=1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\ 1970*db+1970*dp<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund /\ (uBRM x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))) \/
 (11326*db+10006*dp<=1320*(x 10/2)+8686*uDegree x+(-9999)*yDegree x+(-5906)*qDegree x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(yDegree x)+2954*((x 18-x 19)/2+yDegree x/4)+661*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (EdgeHigh256Price76 x db dp fund /\ ((70564*db+62376*dp<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8)) /\ (1970*db+1970*dp<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund /\ (uBRN x db dp /\ 62*db+62*dp<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))))) \/
 (81567*db+81566*dp<=1*(x 10/2)+81565*uDegree x+(-81559)*yDegree x+(-49048)*qDegree x+100002*(x 4+x 5)+(-99013)*x 6-4185472+100001*((yDegree x-1016)/8)+24526*((x 18-x 19)/2+yDegree x/4)+5512*((6*(x 18-x 19)+yDegree x)/8)+1378*fund /\ (8160*db+8159*dp<=1*(x 10/2)+8158*uDegree x+(-8155)*yDegree x+(-4904)*qDegree x+10002*(x 4+x 5)+(-9900)*x 6-418560+10001*((yDegree x-1016)/8)+2453*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund /\ ((45*db+45*dp<=45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*fund /\ (uBRO x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) \/
 (821300*db+821299*dp<=1*(x 10/2)+821298*uDegree x+(-821295)*yDegree x+(-492226)*qDegree x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(yDegree x)+246115*((x 18-x 19)/2+yDegree x/4)+55305*((6*(x 18-x 19)+yDegree x)/8)+13826*fund /\ ((50*db+50*dp<=50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (uBRP x db dp /\ 62*db+62*dp<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))) \/
 (500007*db+500006*dp<=1*(x 10/2)+500005*uDegree x+(-499999)*yDegree x+(-300501)*qDegree x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+yDegree x/4)+33576*((6*(x 18-x 19)+yDegree x)/8)+8394*fund /\ (5664*db+5003*dp<=661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (8225*db+8224*dp<=1*(x 10/2)+8223*uDegree x+(-8220)*yDegree x+(-4932)*qDegree x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund /\ ((35*db+35*dp<=35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (uBRQ x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) \/
 (821298*db+821297*dp<=1*(x 10/2)+821296*uDegree x+(-821293)*yDegree x+(-492088)*qDegree x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(yDegree x)+246109*((x 18-x 19)/2+yDegree x/4)+54996*((6*(x 18-x 19)+yDegree x)/8)+13749*fund /\ (176*db+176*dp<=176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*fund /\ uBRR x db dp))
end ProximityPrize.SubmissionBinaryLower.T60
end
section
section ProofsAuxCaps70
namespace ProximityPrize.SubmissionBinaryLower.ube
noncomputable def u7d (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (32255<=degY /\ 0<=7115904*(nLow-nOne)+3557952*nOne-3368640*nThree+1495120*(degK/2)+1288880*degU-2784000*degY
   -463920*(524288+zDen-degR)+145859*(zDen+degY/4)-1092444*(524288+zDen)+571187*zDen
   +111186*(-16)+103096*(2*zDen+degY/4)+28201*(6*zDen+3*degY/2)) \/
 (∃ joint:ℚ, joint<=degY /\ 320*joint<=2097152+133*degY /\ (17248<=degY \/ degY<=2000 \/ 100*joint<=51200+53*degY) /\ 0<=1484949120*(nLow-nOne)+774731456*nOne-733509312*nThree+261316896*(degK/2)+344888736*degU-606205632*degY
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
 4232*db+4231*dp<=(762)*(x 10/2)+(3469)*uDegree x+(-4224)*yDegree x+(761)*(qDegree x-x 14)+(-3464)*qDegree x+(10002)*(x 4+x 5)+(-3459)*x 6+(3464)*(-16)+(652)*(cash+2*dp)
def uBSG (x:ℕ->ℚ) (db dp:ℚ):Prop :=
 32<=yDegree x /\
 0<=7*(x 10/2)+8*uDegree x-4*yDegree x-2*(qDegree x-x 14)-7*qDegree x+20*(x 4+x 5)-1*x 5-19*x 6-14 /\
 64*db+40*dp<=20*(x 10/2)+20*uDegree x+(-9)*yDegree x+(-4)*(qDegree x-x 14)+(-20)*qDegree x+41*(x 4+x 5)+(-63)*x 6-40 /\
 0<=39*(x 10/2)+39*uDegree x-77*yDegree x-7*(qDegree x-x 14)-36*qDegree x+100*(x 4+x 5)-100*x 6-78+65*x 5
def uwU (x:ℕ->ℚ) (z db dp dt cash:ℚ) : Prop :=
 (12149*db+12146*dp<=(2135)*(x 10/2)+(10011)*uDegree x+(-9997)*yDegree x+(2132)*(qDegree x-x 14)+(-9997)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(9999)*(-64)+(10000)*1+(1136)*cash /\ 14*db+13*dp<=3*(x 10/2)+10*uDegree x+2*(qDegree x-x 14)-10*qDegree x+14*(x 4+x 5)-640*(1)+cash /\ (uBSF x z db dp dt cash /\ 46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash)) \/
 (41*db+26*dp<=13*(x 10/2)+13*uDegree x+15*yDegree x-2*(qDegree x-x 14)-13*qDegree x+28*(x 4+x 5)-50*x 6-52*(1) /\ 45*db+28*dp<=14*(x 10/2)+14*uDegree x-15*yDegree x-3*(qDegree x-x 14)-13*qDegree x+17*(x 4+x 5)-56*x 6-56*(1) /\ (uBSI x db dp /\ ((11601*db+7816*dp<=(3404)*(x 10/2)+(4412)*uDegree x+(-2458)*yDegree x+(-381)*(qDegree x-x 14)+(-4397)*qDegree x+(10005)*(x 4+x 5)+(-9382)*x 6+(4400)*(-4)+1000*(cash+2*dp) /\ 10881*db+6802*dp<=(3399)*(x 10/2)+(3403)*uDegree x+(-2230)*yDegree x+(-680)*(qDegree x-x 14)+(-3397)*qDegree x+(8746)*(x 4+x 5)+(-9999)*x 6+(3398)*(-4) /\ 16*db+10*dp<=5*(x 10/2)+5*uDegree x-6*yDegree x-(qDegree x-x 14)-5*qDegree x+14*(x 4+x 5)-2*x 6-20*(1)+cash /\ 96*db+60*dp<=30*(x 10/2)+30*uDegree x-13*yDegree x-6*(qDegree x-x 14)-30*qDegree x+62*(x 4+x 5)-73*x 6+30*(-4) /\ 1272*db+883*dp<=(363)*(x 10/2)+(520)*uDegree x+(-263)*yDegree x+(-26)*(qDegree x-x 14)+(-514)*qDegree x+(1002)*(x 4+x 5)+(-999)*x 6+(515)*(-4)+(22)*(cash+2*dp)) \/ 8007*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(1)*yDegree x+(-500)*(qDegree x-x 14)+(-2499)*qDegree x+(3002)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8) /\ 7976*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-2654)*yDegree x+(-469)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-8) /\ 196044*db+196041*dp<=(35516)*(x 10/2)+(160525)*uDegree x+(2700)*yDegree x+(35513)*(qDegree x-x 14)+(-160510)*qDegree x+(1000005)*(x 4+x 5)+(-176028)*x 6+(160513)*(-8)+(33334)*cash /\ 441*db+285*dp<=135*(x 10/2)+150*uDegree x-75*yDegree x-21*(qDegree x-x 14)-150*qDegree x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash /\ 116577*db+77514*dp<=(34946)*(x 10/2)+(42568)*uDegree x+(-23215)*yDegree x+(-4117)*(qDegree x-x 14)+(-42562)*qDegree x+(100002)*(x 4+x 5)+(-95795)*x 6+(42563)*(-8)+(521)*(cash+2*dp)))) \/
 (5441*db+5438*dp<=(955)*(x 10/2)+(4483)*uDegree x+(-4574)*yDegree x+(952)*(qDegree x-x 14)+(-4469)*qDegree x+(10005)*(x 4+x 5)+(-6748)*x 6+(4471)*(-16)+(10000)*((yDegree x+44)/2)+(909)*cash /\ 16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+58*(x 4+x 5)-208*(1)+2*cash /\ (uBSA x db dp /\ (62*db+40*dp<=19*(x 10/2)+21*uDegree x-40*yDegree x-3*(qDegree x-x 14)-21*qDegree x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((yDegree x+44)/2)+1*cash))) \/
 (7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6332)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3) /\ 7988*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-482)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-32)+(7019)*(yDegree x/3) /\ uBSE x db dp /\ (39*db+39*dp<=7*(x 10/2)+32*uDegree x-29*yDegree x+7*(qDegree x-x 14)-32*qDegree x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(yDegree x/3)+5*cash)) \/
 (7978*db+5005*dp<=(2501)*(x 10/2)+(2504)*uDegree x+(-4999)*yDegree x+(-472)*(qDegree x-x 14)+(-2499)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-64)+(7029)*(yDegree x/4) /\ 12138*db+12137*dp<=(2133)*(x 10/2)+(10004)*uDegree x+(-9999)*yDegree x+(2132)*(qDegree x-x 14)+(-9999)*qDegree x+(10002)*(x 4+x 5)+(-9999)*x 6+(10000)*(-64)+(10001)*(yDegree x/4)+(1135)*cash /\ 16*db+16*dp<=3*(x 10/2)+13*uDegree x+3*(qDegree x-x 14)-13*qDegree x+13*(x 4+x 5)-14*x 6-832*(1)+5*(yDegree x/4)+4*cash /\ (uBSC x db dp /\ (78*db+53*dp<=23*(x 10/2)+30*uDegree x-53*yDegree x-2*(qDegree x-x 14)-30*qDegree x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(yDegree x/4)+1*cash))) \/
 (uBSJ x db dp cash /\ 46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash) \/
 (7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2499)*qDegree x+(2943)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16) /\ 7948*db+5006*dp<=(2501)*(x 10/2)+(2505)*uDegree x+(-4999)*yDegree x+(-441)*(qDegree x-x 14)+(-2500)*qDegree x+(6551)*(x 4+x 5)+(-9999)*x 6+(2500)*(-16) /\ 22*db+14*dp<=7*(x 10/2)+7*uDegree x-7*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1) /\ 22*db+14*dp<=7*(x 10/2)+7*uDegree x-6*yDegree x-(qDegree x-x 14)-7*qDegree x+8*(x 4+x 5)-28*x 6-112*(1) /\ (uBSB x db dp cash /\ 46*db+33*dp<=13*(x 10/2)+20*uDegree x-33*yDegree x-20*qDegree x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash)) \/
 15061*db+10686*dp<=(4245)*(x 10/2)+(6441)*uDegree x+(-3179)*yDegree x+(-130)*(qDegree x-x 14)+(-6426)*qDegree x+(10005)*(x 4+x 5)+(2)*x 6+(6429)*(-2)+1094*(cash+2*dp) /\ uBSG x db dp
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
  (0<=(162000009)*(x 4+x 5)+(30548997)*(x 5)+(-149454771)*(x 6)+(72998221)*(x 10/2)+(54000008)*(uDegree x)+(18998218)*(yDegree x)+(-16003566)*(qDegree x-x 14)+(-72998215)*(qDegree x)+(13008915)*(x 8-z)+(72998217)*(0)+(16003566)*((x 18-x 19)/2+yDegree x/4)+(45016047)*j)
def e8GlobalPrice (x:ℕ->ℚ) (z:ℚ):Prop :=
  0<=x 22 /\ 0<=61*(x 10/2)+28*uDegree x-29*yDegree x-42*(qDegree x-x 14)-11*qDegree x+
    127*(x 4+x 5)-24*x 5-122*x 6+(x 8-z)+13*((x 18-x 19)/2+yDegree x/4)+
    14*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+22*x 20+24*x 22+8*x 24
def e8SharedPrice (x:ℕ->ℚ) (z:ℚ):Prop :=
  ∃ cr mk pu ou j8:ℚ,
    0<=mk /\ cr<=x 20 /\ cr<=j8 /\ j8<=yDegree x /\
    96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2) /\
    4*mk+2*pu<=x 8-z /\ mk+2*pu+3*ou<=e8JointBudget x /\
    mk<=x 22 /\ pu<=x 24 /\ ou<=x 25 /\
    0<=(127)*(x 4+x 5)+(-22)*x 5+(-142)*x 6+(63)*(x 10/2)+(32)*uDegree x+(-21)*yDegree x+(-45)*(qDegree x-x 14)+(-13)*qDegree x+(8)*(x 8-z)+(13)*0+(13)*((x 18-x 19)/2+yDegree x/4)+(23)*j8+(1)*cr+(7)*mk+(13)*pu+(2)*x 9 /\
    0<=(127)*(x 4+x 5)+(-18)*x 5+(-132)*x 6+(61)*(x 10/2)+(31)*uDegree x+(-26)*yDegree x+(-44)*(qDegree x-x 14)+(-12)*qDegree x+(5)*(x 8-z)+(12)*0+(14)*((x 18-x 19)/2+yDegree x/4)+(22)*j8+(13)*cr+(7)*mk+(6)*pu+(6)*ou+(1)*x 9 /\
    0<=(2405928125)*(x 4+x 5)+(-153185516)*x 5+(-2199133944)*x 6+(1130744506)*(x 10/2)+(596444673)*uDegree x+(-163895825)*yDegree x+(-843997431)*(qDegree x-x 14)+(-221549490)*qDegree x+(85480000)*(x 8-z)+(221549490)*0+(264120438)*((x 18-x 19)/2+yDegree x/4)+(373373934)*cr+(153185516)*mk+(199762774)*pu+(187600720)*ou+(29009481)*x 9
inductive Bill (x:ℕ->ℚ) (z:ℚ):Prop where
 | sm0 (row:0<=613*uDegree x-512*yDegree x-700*(qDegree x-x 14)+44*(x 8-z)+788*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)+184*x 5-1000*x 6+300*x 9):Bill x z
 | sm1 (row:0<=154*(x 10/2)+491*uDegree x-237*yDegree x-418*(qDegree x-x 14)+54*(x 8-z)+191*((x 18-x 19)/2+yDegree x/4)+1000*(x 4+x 5)-154*x 5-783*x 6+21*x 8):Bill x z
 | sp (row:0<=43*(x 10/2)+42*uDegree x-18*yDegree x-56*(qDegree x-x 14)+27*((x 18-x 19)/2+yDegree x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | uAE6 (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9)))  (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:120000<=yDegree x) (row:0<=24*(x 10/2)+6*uDegree x-6*yDegree x-14*(qDegree x-x 14)-4*qDegree x+56*(x 4+x 5)-15*x 5-39*x 6+3*(x 8-z)+4*(((x 18-x 19)/2)+yDegree x/4)+2*x 9):Bill x z
 | uAE5 (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) (row:0<=6*(x 10/2)+3*uDegree x+1*yDegree x-4*(qDegree x-x 14)-2*qDegree x+12*(x 4+x 5)-2*x 5-11*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+yDegree x/4)):Bill x z
 | uAE4 (j:ℚ) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (short76:239*yDegree x<=16777216+196*((x 18-x 19)/2)) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:59*yDegree x<=4194400+52*((x 18-x 19)/2))
    (j48:48*j<=2097152+8*((x 18-x 19)/2)+17*yDegree x)
    (axis:F2Axis76 x j) (step:F2Step76 x j) (rows:F2ShortSurface76 x z j):Bill x z
 | uAE3 (cap74:((0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) \/ (0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) \/ (0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9)))  (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) (row:0<=22*(x 10/2)+11*uDegree x-9*yDegree x-14*(qDegree x-x 14)-8*qDegree x+56*(x 4+x 5)-11*x 5-44*x 6+4*(x 8-z)+7*(((x 18-x 19)/2)+yDegree x/4)+11*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+3*x 9):Bill x z
 | f3log73 (row:0<=159500*(x 4+x 5)-154033*(x 6)+45750*(x 10/2)+77950*(uDegree x)-32200*(yDegree x)-31350*(qDegree x-x 14)-45750*(qDegree x)+4250*((x 18-x 19)/2+yDegree x/4)+3600*(x 9)):Bill x z
 | f3flat73 (row:0<=1485036*(x 4+x 5)-1406020*(x 6)+374585*(x 10/2)+846610*(uDegree x)-353635*(yDegree x)-334454*(qDegree x-x 14)-374585*(qDegree x)+55774*((x 18-x 19)/2+yDegree x/4)-59195*(x 9)+4766*(x 16-(x 17-x 19)/2-1)):Bill x z
 | f3zero73 (row:0<=92000*(x 4+x 5)-108053*(x 6)+30000*(x 10/2)+59300*(uDegree x)-29300*(yDegree x)-3400*(qDegree x-x 14)-55225*(qDegree x)+2000*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uACq (row:0<=46176*(x 4+x 5)-48400*(x 6)+7900*(x 10/2)+32100*(uDegree x)-14381*(yDegree x)-6676*(qDegree x-x 14)-17719*(qDegree x)):Bill x z
 | uACp (row:0<=5831375680*(x 4+x 5)-5620137451*(x 6)+2617931920*(x 10/2)+1993901250*(uDegree x)-700403130*(yDegree x)-1517298430*(qDegree x-x 14)-1272229840*(qDegree x)+357210430*(x 8)-357210430*(z)+331108450*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uAQI (row:0<=55100*(x 4+x 5)-54813*(x 6)+24900*(x 10/2)+20400*(uDegree x)-9100*(yDegree x)-4400*(qDegree x-x 14)-23200*(qDegree x)):Bill x z
 | uAQJ (row:0<=18302038941*(x 4+x 5)-9437893904*(x 5)-15299719616*(x 6)+4718946952*(x 10/2)+8136035797*(uDegree x)-3417088845*(yDegree x)-3172846107*(qDegree x-x 14)-4718946952*(qDegree x)+241933251*(x 8)-241933251*(z)+569129893*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | uAQK (cap74:((0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0)))  (row:0<=10009*(x 4+x 5)+564*x 5+(-9998)*x 6+3283*(x 10/2)+4991*uDegree x+(-2092)*yDegree x+(-1724)*(qDegree x-x 14)+(-3277)*qDegree x+101*((x 18-x 19)/2+yDegree x/4)):Bill x z
 | hPayNon73 (row:0<=10009*(x 4+x 5)-1408*(x 5)-8131*(x 6)+3162*(x 10/2)+2835*(uDegree x)-1142*(yDegree x)-1083*(qDegree x-x 14)-3021*(qDegree x)+737*(x 9)):Bill x z
 | hPayNo73 (row:0<=800*(x 4+x 5)-1452*(x 6)+400*(x 10/2)+800*(uDegree x)-400*(yDegree x)-775*(qDegree x)):Bill x z
 | hPayYes73 (row:0<=300*(x 4+x 5)-375*(x 6)+160*(x 10/2)+123*(uDegree x)-58*(yDegree x)-13*(qDegree x-x 14)-154*(qDegree x)-7*(x 9)):Bill x z
 | z5PayYes73 (row:0<=28*(x 4+x 5)-54*x 6+14*(x 10/2)+32*uDegree x-16*yDegree x-28*qDegree x-x 9 \/ 0<=14*(x 4+x 5)-33*x 6+7*(x 10/2)+24*uDegree x-11*yDegree x-4*(qDegree x-x 14)-13*qDegree x-3*x 9):Bill x z
 | uAQG (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x /\ 0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))))  (row:0<=2177315864*(x 10/2)+640701636*uDegree x-545243405*yDegree x-768307114*(qDegree x-x 14)-961052454*qDegree x+7135220310*(x 4+x 5)-4317202810*x 5-3342168755*x 6+480526227*((x 18-x 19)/2+yDegree x/4)+814183704*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96)):Bill x z
 | uAQF (cap74:(8*65351<=8*yDegree x+(x 18-x 19)/2 /\ (x 10+6<=2*x 1 \/ 2*x 1<=x 10+4)))  (row:0<=307*(x 10/2)+78*uDegree x-255*yDegree x-143*(qDegree x-x 14)-60*qDegree x+770*(x 4+x 5)-292*x 5-450*x 6+2*(x 8-z)+30*((x 18-x 19)/2+yDegree x/4)+4*x 20):Bill x z
 | u3lo63 (j8:ℚ) (cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0 /\ 0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0 /\ 0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0)) \/ (0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32))))  (fee:96*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) (directFee:j8<=yDegree x) (cover:yDegree x<=28672 \/ 38464<=yDegree x \/ yDegree x<=4*((x 18-x 19)/2)+1728 \/ 5*j8<=71546+2*yDegree x) (row:0<=3250*(x 10/2)+2750*uDegree x-6000*yDegree x-1750*(qDegree x-x 14)-2000*qDegree x+9884*(x 4+x 5)-2288*x 5-7116*x 6+7116*j8+625*((x 18-x 19)/2+yDegree x/4)+2000*(((x 18-x 19)/2+yDegree x/4)/8)):Bill x z
 | u3hi63 (high:59920<=yDegree x) (h75:2097152<=34*yDegree x+4*((x 18-x 19)/2)) (row:0<=2098*(x 10/2)+1902*uDegree x-4000*yDegree x-926*(qDegree x-x 14)-1123*qDegree x+6344*(x 4+x 5)-1384*x 5-4680*x 6+1560*(((x 18-x 19)/2+yDegree x/4)/8)):Bill x z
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
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht,jy,ftw]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht,jf,ftw]
theorem Account.pu3b (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(32:ℚ)*ht<=2*(x 18-x 19)+yDegree x) {j8:ℤ} (jy:(j8:ℚ)<=yDegree x)
 (pay:0<=10009*i+(-2284)*b+(-7241)*v+2794*k+3303*(2*r+e)+(-4907)*e+(-2284)*(g-w)+(-1622)*g+571*d+1096*c+6537*j8+2807*ht) : (0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32)) := by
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
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf]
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
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf,fcr,fmk,fpu,fou,fch]
theorem Account.pe8do (ac:Account x z i b v k r e w g a z0 c)
 {j8:ℤ} (jy:(j8:ℚ)<=yDegree x) (jf:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {ou:ℤ} (fou:(ou:ℚ)<=x 25)
 (pay:0<=14*k+6*(2*r+e)-11*e-13*(g-w)+30*i-8*b-17*v+4*a-4*z0+6*c+18*j8+11*cr+4*mk+9*ou) : (0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25 /\ 0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25) := by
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
  (pay:0<=6*k+3*(2*r+e)+1*e-4*(g-w)-2*g+12*i-2*b-11*v+1*(a-z0)+3*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE5 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uAE4 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*uDegree x-yDegree x-6*(qDegree x-x 14)-3*qDegree x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+yDegree x/4)) \/ (0<=8*(x 10/2)+5*uDegree x-3*yDegree x-4*(qDegree x-x 14)-4*qDegree x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+6*((8*((x 18-x 19)/2)+yDegree x)/16)) \/ (0<=6*(x 10/2)+5*uDegree x-3*yDegree x-5*(qDegree x-x 14)-2*qDegree x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+yDegree x/4)+2*0+x 9))) (short76:239*yDegree x<=16777216+196*((x 18-x 19)/2)) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:59*yDegree x<=4194400+52*((x 18-x 19)/2)) {j8:ℤ} (jj:48*(j8:ℚ)<=(2097152+8*((x 18-x 19)/2)+17*yDegree x))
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
theorem Account.uAE3 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=8*(x 10/2)+6*uDegree x-2*yDegree x-4*(qDegree x-x 14)-6*qDegree x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+8*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) \/ (0<=41*(x 10/2)+41*uDegree x-82*yDegree x-11*(qDegree x-x 14)-41*qDegree x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+yDegree x/4)+85*((x 18-x 19)/2)+97*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)) \/ (0<=19*(x 10/2)+21*uDegree x-7*yDegree x-17*(qDegree x-x 14)-9*qDegree x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+yDegree x/4)+3*((8*((x 18-x 19)/2)+yDegree x)/16)+6*((2097152+130*yDegree x+12*((x 18-x 19)/2))/240)+6*0+x 9)))  (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=yDegree x) (e0:yDegree x<=120000) {j8:ℤ} (jj:240*(j8:ℚ)<=(2097152+130*yDegree x+12*((x 18-x 19)/2)))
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
theorem Account.uAQK (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=167*(x 10/2)+248*uDegree x-104*yDegree x-83*(qDegree x-x 14)-167*qDegree x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+yDegree x/4)+69*((x 18-x 19)/2)+23*0)))  (dn:d<=0) (yn:y<=0)
  (pay:0<=10009*i+564*b+(-9998)*v+3283*k+4991*(2*r+e)+(-2092)*e+(-1724)*(g-w)+(-3277)*g+2899*d+101*c+380*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQK cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.uAQG {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*yDegree x /\ 0<=12*(x 10/2)+4*uDegree x-16*yDegree x-4*(qDegree x-x 14)-6*qDegree x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+19*((2097152+33*yDegree x+12*((x 18-x 19)/2))/96))))  (dn:d<=0) (fee:(96:ℚ)*j8<=2097152+33*yDegree x+12*((x 18-x 19)/2))
  (pay:0<=2177315864*k+640701636*(2*r+e)-545243405*e-768307114*(g-w)-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*d+814183704*j8+480526227*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQG cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.uAQF {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (cap74:(8*65351<=8*yDegree x+(x 18-x 19)/2 /\ (x 10+6<=2*x 1 \/ 2*x 1<=x 10+4)))  (fee:(j8:ℚ)<=x 20)
  (pay:0<=307*k+78*(2*r+e)-255*e-143*(g-w)-60*g+770*i-292*b-450*v+40*d+2*(a-z0)+30*c+4*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQF cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.u3lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*yDegree x+35*0 /\ 0<=287*(x 10/2)+217*uDegree x-236*yDegree x-143*(qDegree x-x 14)-168*qDegree x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+yDegree x/4)+54*((x 18-x 19)/2)+162*((4*((x 18-x 19)/2)+yDegree x)/32)+259*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+35*0 /\ 0<=(1000009)*(x 4+x 5)+(-240617)*(x 5)+(-711393)*(x 6)+(341864)*(x 10/2)+(257976)*(uDegree x)+(-176328)*(yDegree x)+(-169881)*(qDegree x-x 14)+(-200290)*(qDegree x)+(106962)*(0)+(54635)*((x 18-x 19)/2+yDegree x/4)+(204005)*(j8)+(192951)*((2*(x 18-x 19)+yDegree x)/32)+(41946)*(0)) \/ (0<=10009*(x 4+x 5)+(-2284)*x 5+(-7241)*x 6+2794*(x 10/2)+3303*uDegree x+(-4907)*yDegree x+(-2284)*(qDegree x-x 14)+(-1622)*qDegree x+1096*(((x 18-x 19)/2)+yDegree x/4)+6537*yDegree x+2807*((4*((x 18-x 19)/2)+yDegree x)/32))))  (dn:d<=0) (yn:(32:ℚ)*y<=2*(x 18-x 19)+yDegree x) (fee:(96:ℚ)*j8<=2097152+33*yDegree x+8*((x 18-x 19)/2))
  (directFee:(j8:ℚ)<=yDegree x) (cover:yDegree x<=28672 \/ 38464<=yDegree x \/ yDegree x<=4*((x 18-x 19)/2)+1728 \/ (5:ℚ)*j8<=71546+2*yDegree x)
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
 : e8SharedPrice x z := by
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
theorem Account.e8lo63 {j8 M Fm U:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=14*(x 10/2)+4*uDegree x-4*yDegree x-10*(qDegree x-x 14)-qDegree x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+2*yDegree x) \/ (59920<=yDegree x /\ (0<=15*(x 10/2)+6*uDegree x-21*yDegree x-7*(qDegree x-x 14)-4*qDegree x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+yDegree x/4)+((x 18-x 19)/2)+2*yDegree x+4*x 20)) \/ (yDegree x<=59920 /\ ((0<=4*(x 10/2)+8*uDegree x-6*yDegree x-5*(qDegree x-x 14)-qDegree x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+yDegree x/4)+6*yDegree x-3*x 9) \/ ((0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*yDegree x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9 /\ 0<=31262*(x 10/2)+16234*uDegree x-15905*yDegree x-23567*(qDegree x-x 14)-6077*qDegree x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+yDegree x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9 /\ 0<=(1000009)*(x 4+x 5)+(-387640)*(x 5)+(-360789)*(x 6)+(370936)*(x 10/2)+(121473)*(uDegree x)+(-43360)*(yDegree x)+(-312004)*(qDegree x-x 14)+(-101)*(qDegree x)+(44984)*(x 8-z)+(103)*(0)+(121310)*((x 18-x 19)/2+yDegree x/4)+(396578)*(x 20)+(316209)*(x 22)+(13869)*(x 25)+(10455)*(x 9) /\ 0<=(10009)*(x 4+x 5)+(-6585)*(x 5)+(-9998)*(x 6)+(5827)*(x 10/2)+(2478)*(uDegree x)+(4881)*(yDegree x)+(-4177)*(qDegree x-x 14)+(-801)*(qDegree x)+(67)*(x 8-z)+(803)*(0)+(1265)*((x 18-x 19)/2+yDegree x/4)+(3146)*(min (x 22) ((x 8-z)/4)) /\ 0<=(10009)*(x 4+x 5)+(2)*(x 5)+(9640)*(x 6)+(1879)*(x 10/2)+(1883)*(uDegree x)+(-2499)*(yDegree x)+(-1875)*(qDegree x-x 14)+(-623)*(qDegree x)+(625)*(0)+(938)*((x 18-x 19)/2+yDegree x/4)+(3750)*(x 20)+(10000)*(x 24)+(3750)*(x 25) /\ 0<=(100009)*(x 4+x 5)+(-367)*(x 5)+(-93929)*(x 6)+(49647)*(x 10/2)+(24851)*(uDegree x)+(-7194)*(yDegree x)+(-38486)*(qDegree x-x 14)+(-8028)*(qDegree x)+(6822)*(x 8-z)+(8030)*(0)+(12798)*((x 18-x 19)/2+yDegree x/4)+(23780)*(x 20)+(175)*(x 24)+(7546)*(x 25)+(1734)*(x 9) /\ e8Joint x z /\ e8GlobalPrice x z /\ e8SharedPrice x z) /\ (0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*yDegree x+11*x 20+4*x 22+9*x 25 /\ 0<=14*(x 10/2)+6*uDegree x-11*yDegree x-13*(qDegree x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+yDegree x/4)+18*((2097152+33*yDegree x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25))))))  (dn:d<=0) (fee:(j8:ℚ)<=x 20) (mf:(M:ℚ)<=x 22) (sf:(Fm:ℚ)<=x 24) (ofe:(U:ℚ)<=x 25) (nn24:0<=x 24) (nn25:0<=x 25) (marked:x 22<=x 5)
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
