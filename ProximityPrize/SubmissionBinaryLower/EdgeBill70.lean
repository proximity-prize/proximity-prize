import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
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
def EdgeHyp9x389 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 1344*db+1344*dp<=1344*uDegree x-1344*yDegree x-810*qDegree x+1063*(x 4+x 5)-2000*x 6+540*(-32)+2000*(((161*(yDegree x))/768))+764*((x 18-x 19)/2+yDegree x/4-64)+83*((6*(x 18-x 19)+yDegree x)/8)+12*fund
def EdgeHyp9x390 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 1374*db+1374*dp<=1374*uDegree x-1374*yDegree x-828*qDegree x+1194*(x 4+x 5)-1808*x 6+552*(-32)+1796*((27*(yDegree x)/100))+414*((x 18-x 19)/2+yDegree x/4-64)+94*((6*(x 18-x 19)+yDegree x)/8)+10*fund
def EdgeHyp9x391 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 1565*db+1565*dp<=1565*uDegree x-1565*yDegree x-943*qDegree x+1364*(x 4+x 5)-1940*x 6+629*(-32)+1922*((((yDegree x)-1370)/2))+471*((x 18-x 19)/2+yDegree x/4-64)+100*((6*(x 18-x 19)+yDegree x)/8)+13*fund
def EdgeHyp9x392 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 6512*db+6511*dp<=1*(x 10/2)+6510*uDegree x-6511*yDegree x-3924*qDegree x+5652*(x 4+x 5)-7962*x 6+2616*(-32)+7962*(((11*(yDegree x)-1024)/32))+1962*((x 18-x 19)/2+yDegree x/4-64)+383*((6*(x 18-x 19)+yDegree x)/8)+61*fund
def PoleHyp9x393 (x:ℕ->ℚ) (db dp fund τ:ℚ):Prop:=
 1568*db+1568*dp+658*τ<=1568*uDegree x-1568*yDegree x-945*qDegree x+1383*(x 4+x 5)-1911*x 6+630*(-32)+1911*(((28735+176*yDegree x)/512))+473*((x 18-x 19)/2+yDegree x/4-64)+30*((6*(x 18-x 19)+yDegree x)/8)+31*fund
def PoleHyp9x440 (x:ℕ->ℚ) (db dp fund τ:ℚ):Prop:=
 1638*db+1638*dp+639*τ<=1638*uDegree x-1638*yDegree x-987*qDegree x+1435*(x 4+x 5)-2000*x 6+658*(-32)+1972*(((899376+246*yDegree x-276*((x 18-x 19)/2))/1000))+494*((x 18-x 19)/2+yDegree x/4-64)+33*((6*(x 18-x 19)+yDegree x)/8)+32*fund
def PoleHyp9x439 (x:ℕ->ℚ) (db dp fund τ:ℚ):Prop:=
 1578*db+1578*dp+776*τ<=1578*uDegree x-1578*yDegree x-951*qDegree x+1361*(x 4+x 5)-1962*x 6+634*(-32)+1961*(((899376+246*yDegree x-276*((x 18-x 19)/2))/1000))+476*((x 18-x 19)/2+yDegree x/4-64)+32*((6*(x 18-x 19)+yDegree x)/8)+31*fund
def PoleHyp9x9439 (x:ℕ->ℚ) (db dp fund τ:ℚ):Prop:=
 1605*db+1605*dp+635*τ<=1605*uDegree x-1605*yDegree x-954*qDegree x+1403*(x 4+x 5)-1986*x 6+636*(-32)+477*((x 18-x 19)/2+yDegree x/4-64)+27*((6*(x 18-x 19)+yDegree x)/8)+32*fund
def EdgeLow128Price76 (x:ℕ->ℚ) (db dp fund τ:ℚ) : Prop :=
  (yDegree x<=768 /\ EdgeHyp9x389 x db dp fund) \/
  (768<=yDegree x /\ yDegree x<=2048 /\ EdgeHyp9x390 x db dp fund) \/
  (2048<=yDegree x /\ yDegree x<=3840 /\ EdgeHyp9x391 x db dp fund) \/
  (3840<=yDegree x /\ yDegree x<=6144 /\ EdgeHyp9x392 x db dp fund) \/
  (6144<=yDegree x /\ PoleHyp9x393 x db dp fund τ)
def EdgeMid128Price76 (x:ℕ->ℚ) (db dp fund τ:ℚ) : Prop :=
  (10240<=yDegree x /\ PoleHyp9x9439 x db dp fund τ) \/
  (9472<=yDegree x /\ PoleHyp9x439 x db dp fund τ) \/
  (139264<=16*yDegree x+x 18-x 19 /\ PoleHyp9x440 x db dp fund τ)
def EdgeHyp9x527 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 1273*db+1273*dp<=1273*uDegree x-1273*yDegree x-762*qDegree x+1136*(x 4+x 5)-1556*x 6+508*(-64)+381*((x 18-x 19)/2+yDegree x/4-128)+85*((6*(x 18-x 19)+yDegree x)/8)+9*fund
def EdgeHigh256Price76 (x:ℕ->ℚ) (db dp fund:ℚ) : Prop :=
  (5120<=yDegree x /\ EdgeHyp9x527 x db dp fund) \/
  8220*db+8219*dp<=1*(x 10/2)+8218*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(698)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund
def EdgeWide64Price76 (x:ℕ->ℚ) (db dp fund:ℚ) : Prop :=
  17280<=yDegree x \/
  50444*db+50152*dp<=292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((17054+yDegree x)/5)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund
def EdgeHyp9x1228 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 96*db+79*dp<=17*(x 10/2)+62*uDegree x-79*yDegree x-48*qDegree x+100*(x 4+x 5)-94*x 6+32*(-4)+42*((yDegree x))+24*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)
def EdgeHyp9x1352 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 87*db+69*dp<=18*(x 10/2)+51*uDegree x-69*yDegree x-43*qDegree x+100*(x 4+x 5)-55*x 6+29*(-4)+37*((yDegree x))+22*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)
def EdgeHyp9x873 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 1716*db+1716*dp<=1716*uDegree x-1716*yDegree x-1011*qDegree x+1495*(x 4+x 5)-2100*x 6+674*(-16)+506*((x 18-x 19)/2+yDegree x/4)+123*((6*(x 18-x 19)+yDegree x)/8)+31*fund
def EdgeHyp9x1079 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 948*db+940*dp<=8*(x 10/2)+932*uDegree x-927*yDegree x-566*qDegree x+542*(x 4+x 5)-1813*x 6+378*(-128)+1959*(((yDegree x)-1016)/8)+289*((x 18-x 19)/2+yDegree x/4)+90*((6*(x 18-x 19)+yDegree x)/8)+17*fund
def EdgeHyp9x1160 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 599*db+599*dp<=599*uDegree x-599*yDegree x-360*qDegree x+532*(x 4+x 5)-1198*x 6+240*(-256)+1196*(1)+180*((x 18-x 19)/2+yDegree x/4)+21*((6*(x 18-x 19)+yDegree x)/8)+8*fund
def EdgeHyp9x1200 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 4425*db+4425*dp<=4425*uDegree x-4425*yDegree x-2652*qDegree x+3861*(x 4+x 5)-8000*x 6+1768*(-256)+1326*((x 18-x 19)/2+yDegree x/4)+255*((6*(x 18-x 19)+yDegree x)/8)+38*fund
def EdgeHyp9x484 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 1583*db+1583*dp<=1583*uDegree x-1583*yDegree x-954*qDegree x+1366*(x 4+x 5)-1992*x 6+636*(-64)+1980*((yDegree x)/3)+477*((x 18-x 19)/2+yDegree x/4-128)+98*((6*(x 18-x 19)+yDegree x)/8)+13*fund
def EdgeHyp9x1119 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=
 911*db+911*dp<=911*uDegree x-905*yDegree x-546*qDegree x+793*(x 4+x 5)-1772*x 6+364*(-128)+273*((x 18-x 19)/2+yDegree x/4-256)+33*((6*(x 18-x 19)+yDegree x)/8)+12*fund
def TriK78 (x:ℕ->ℚ):Prop:=x 10<=x 11 \/ x 10<=2*x 8+4*x 14
def EdgeWind4 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=TriK78 x /\
 20*db+16*dp<=
 4*(x 10/2)+12*uDegree x+(-8)*yDegree x+(-10)*qDegree x+24*(x 4+x 5)+(-12)*x 6+7*(-4)+0*(yDegree x)+5*((x 18-x 19)/2+yDegree x/4-8)+1*((6*(x 18-x 19)+yDegree x)/8)+0*fund+0*(qDegree x-x 14)
def EdgeWind8 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=TriK78 x /\
 33*db+33*dp<=
 4*(x 10/2)+29*uDegree x+(-23)*yDegree x+(-24)*qDegree x+40*(x 4+x 5)+(-23)*x 6+16*(-8)+0*(yDegree x)+12*((x 18-x 19)/2+yDegree x/4-16)+1*((6*(x 18-x 19)+yDegree x)/8)+1*fund+4*(qDegree x-x 14)
def EdgeWind15 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=TriK78 x /\
 386*db+340*dp<=
 46*(x 10/2)+294*uDegree x+(-336)*yDegree x+(-207)*qDegree x+88*(x 4+x 5)+(-412)*x 6+138*(-16)+630*((40+11*yDegree x)/20)+104*((x 18-x 19)/2+yDegree x/4-32)+23*((6*(x 18-x 19)+yDegree x)/8)+0*fund+0*(qDegree x-x 14)
def EdgeWind16 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=TriK78 x /\
 100*db+100*dp<=
 12*(x 10/2)+88*uDegree x+(-99)*yDegree x+(-72)*qDegree x+56*(x 4+x 5)+(-123)*x 6+48*(-16)+15*((4550+yDegree x)/3)+36*((x 18-x 19)/2+yDegree x/4-32)+0*((6*(x 18-x 19)+yDegree x)/8)+3*fund+12*(qDegree x-x 14)
def EdgeWind64 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=TriK78 x /\
 38*db+38*dp<=
 4*(x 10/2)+34*uDegree x+(-32)*yDegree x+(-27)*qDegree x+14*(x 4+x 5)+(-44)*x 6+18*(-64)+0*(yDegree x)+14*((x 18-x 19)/2+yDegree x/4-128)+0*((6*(x 18-x 19)+yDegree x)/8)+1*fund+4*(qDegree x-x 14)
def EdgeWind32 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=TriK78 x /\
 33*db+33*dp<=
 4*(x 10/2)+29*uDegree x+(-25)*yDegree x+(-24)*qDegree x+32*(x 4+x 5)+(-33)*x 6+16*(-32)+0*(yDegree x)+12*((x 18-x 19)/2+yDegree x/4-64)+0*((6*(x 18-x 19)+yDegree x)/8)+1*fund+4*(qDegree x-x 14)
def EdgeWind33 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=TriK78 x /\
 35*db+35*dp<=
 3*(x 10/2)+32*uDegree x+(-34)*yDegree x+(-24)*qDegree x+23*(x 4+x 5)+(-43)*x 6+16*(-32)+0*(yDegree x)+12*((x 18-x 19)/2+yDegree x/4-64)+0*((6*(x 18-x 19)+yDegree x)/8)+1*fund+3*(qDegree x-x 14)
def EdgeWind17 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=TriK78 x /\
 24*db+24*dp<=
 3*(x 10/2)+21*uDegree x+(-12)*yDegree x+(-18)*qDegree x+0*(x 4+x 5)+(-30)*x 6+12*(-16)+36*(11*yDegree x/20)+9*((x 18-x 19)/2+yDegree x/4-32)+0*((6*(x 18-x 19)+yDegree x)/8)+1*fund+3*(qDegree x-x 14)
def EdgeWind128 (x:ℕ->ℚ) (db dp fund:ℚ):Prop:=TriK78 x /\
 39*db+38*dp<=
 5*(x 10/2)+33*uDegree x+(-38)*yDegree x+(-27)*qDegree x+1*(x 4+x 5)+(-6)*x 6+18*(-128)+0*(yDegree x)+14*((x 18-x 19)/2+yDegree x/4-256)+0*((6*(x 18-x 19)+yDegree x)/8)+1*fund+4*(qDegree x-x 14)
def up6 (x:ℕ->ℚ) (db dp fund τ:ℚ) : Prop :=
 (EdgeWind4 x db dp fund /\ EdgeHyp9x1228 x db dp fund /\ EdgeHyp9x1352 x db dp fund /\ 107*db+87*dp<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) /\ uBRK x db dp) \/
 (EdgeWind8 x db dp fund /\ 5955*db+5243*dp<=712*(x 10/2)+4531*uDegree x+(-5237)*yDegree x+(-3066)*qDegree x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+yDegree x)/3)+1535*((x 18-x 19)/2+yDegree x/4)+357*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3073)*qDegree x+4754*(x 4+x 5)+(-9999)*x 6-16392+4753*((17408+yDegree x)/3)+1538*((x 18-x 19)/2+yDegree x/4)+415*((6*(x 18-x 19)+yDegree x)/8)+105*fund /\ ((6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)) /\ uBRL x db dp))) \/
 (EdgeWind8 x db dp fund /\ 5882*db+5182*dp<=700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (891848*db+891847*dp<=1*(x 10/2)+891846*uDegree x+(-891843)*yDegree x+(-525550)*qDegree x+833787*(x 4+x 5)+(-999999)*x 6-2802936+1*(yDegree x)+262776*((x 18-x 19)/2+yDegree x/4)+70961*((6*(x 18-x 19)+yDegree x)/8)+17740*fund /\ ((6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 6*db+5*dp<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 30*db+30*dp<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ uBRS x db dp))) \/
 (EdgeWind15 x db dp fund /\ 6096*db+5369*dp<=727*(x 10/2)+4642*uDegree x+(-5362)*yDegree x+(-3264)*qDegree x+6856*(x 4+x 5)+(-6488)*x 6-34832+10001*((40+11*yDegree x)/20)+1633*((x 18-x 19)/2+yDegree x/4)+364*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ uBRT x db dp) \/
 (EdgeWind17 x db dp fund /\ 5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4517*(x 4+x 5)+(-6088)*x 6-32864+10001*(11*yDegree x/20)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*fund /\ ((6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) /\ 39*db+39*dp<=39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*fund) /\ uBRU x db dp)) \/
 (EdgeWind16 x db dp fund /\ 50444*db+50152*dp<=292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((4550+yDegree x)/3)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund /\ (5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4509*(x 4+x 5)+(-6095)*x 6-32864+10001*(13*yDegree x/25)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*fund /\ ((39*db+39*dp<=39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) /\ 45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund /\ uBRV x db dp)))) \/
 (EdgeWind16 x db dp fund /\ 503137*db+501049*dp<=2088*(x 10/2)+498961*uDegree x+(-501043)*yDegree x+(-308566)*qDegree x+455142*(x 4+x 5)+(-610751)*x 6-3291376+1000001*((4550+yDegree x)/3)+154284*((x 18-x 19)/2+yDegree x/4)+37515*((6*(x 18-x 19)+yDegree x)/8)+9118*fund /\ ((50*db+50*dp<=50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) /\ 45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund /\ (uBRW x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))) \/
 (EdgeWind16 x db dp fund /\ EdgeHyp9x873 x db dp fund /\ EdgeWide64Price76 x db dp fund /\ (8036*db+8018*dp<=18*(x 10/2)+8000*uDegree x+(-8010)*yDegree x+(-4853)*qDegree x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+yDegree x)/3)+2428*((x 18-x 19)/2+yDegree x/4)+592*((6*(x 18-x 19)+yDegree x)/8)+146*fund /\ ((107*db+107*dp<=107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*fund) /\ (22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) /\ (uBRX x db dp /\ 56*db+56*dp<=56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))))) \/
 (EdgeWind32 x db dp fund /\ EdgeLow128Price76 x db dp fund τ /\ (8231*db+8230*dp<=1*(x 10/2)+8229*uDegree x+(-8226)*yDegree x+(-4957)*qDegree x+8959*(x 4+x 5)+(-9999)*x 6-105760+10001*((400+2*yDegree x)/5)+2480*((x 18-x 19)/2+yDegree x/4)+577*((6*(x 18-x 19)+yDegree x)/8)+144*fund /\ ((56*db+55*dp<=(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (55*db+55*dp<=55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund /\ 519*db+519*dp<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund /\ (uBRY x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) \/
 (EdgeWind33 x db dp fund /\ 5663*db+5006*dp<=657*(x 10/2)+4349*uDegree x+(-4999)*yDegree x+(-2919)*qDegree x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(yDegree x)+1461*((x 18-x 19)/2+yDegree x/4)+329*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (EdgeMid128Price76 x db dp fund τ /\ (82344*db+82344*dp<=0*(x 10/2)+82344*uDegree x+(-82344)*yDegree x+(-48957)*qDegree x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(yDegree x)+24479*((x 18-x 19)/2+yDegree x/4)+5692*((6*(x 18-x 19)+yDegree x)/8)+1423*fund /\ (519*db+519*dp<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund /\ (uBRZ x db dp /\ 125*db+125*dp<=125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*fund))))) \/
 (EdgeWind64 x db dp fund /\ EdgeHyp9x484 x db dp fund /\ 8217*db+8216*dp<=1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(yDegree x/3)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund /\ ((51*db+50*dp<=(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund /\ 6140*db+5424*dp<=716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8)) /\ (8*db+7*dp<=1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\ 1970*db+1970*dp<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund /\ (uBRM x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-64)+21*(yDegree x/3)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))) \/
 (EdgeWind64 x db dp fund /\ 11326*db+10006*dp<=1320*(x 10/2)+8686*uDegree x+(-9999)*yDegree x+(-5906)*qDegree x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(yDegree x)+2954*((x 18-x 19)/2+yDegree x/4)+661*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (EdgeHigh256Price76 x db dp fund /\ ((70564*db+62376*dp<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8)) /\ (1970*db+1970*dp<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund /\ (uBRN x db dp /\ 62*db+62*dp<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))))) \/
 (EdgeWind128 x db dp fund /\ EdgeHyp9x1079 x db dp fund /\ 81567*db+81566*dp<=1*(x 10/2)+81565*uDegree x+(-81559)*yDegree x+(-49048)*qDegree x+100002*(x 4+x 5)+(-99013)*x 6-4185472+100001*((yDegree x-1016)/8)+24526*((x 18-x 19)/2+yDegree x/4)+5512*((6*(x 18-x 19)+yDegree x)/8)+1378*fund /\ (8160*db+8159*dp<=1*(x 10/2)+8158*uDegree x+(-8155)*yDegree x+(-4904)*qDegree x+10002*(x 4+x 5)+(-9900)*x 6-418560+10001*((yDegree x-1016)/8)+2453*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund /\ ((45*db+45*dp<=45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*fund /\ (uBRO x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) \/
 (EdgeWind64 x db dp fund /\ EdgeHyp9x1119 x db dp fund /\ 821300*db+821299*dp<=1*(x 10/2)+821298*uDegree x+(-821295)*yDegree x+(-492226)*qDegree x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(yDegree x)+246115*((x 18-x 19)/2+yDegree x/4)+55305*((6*(x 18-x 19)+yDegree x)/8)+13826*fund /\ ((50*db+50*dp<=50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (uBRP x db dp /\ 62*db+62*dp<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))) \/
 (EdgeWind64 x db dp fund /\ EdgeHyp9x1160 x db dp fund /\ 500007*db+500006*dp<=1*(x 10/2)+500005*uDegree x+(-499999)*yDegree x+(-300501)*qDegree x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+yDegree x/4)+33576*((6*(x 18-x 19)+yDegree x)/8)+8394*fund /\ (5664*db+5003*dp<=661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*fund /\ (8225*db+8224*dp<=1*(x 10/2)+8223*uDegree x+(-8220)*yDegree x+(-4932)*qDegree x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund /\ ((35*db+35*dp<=35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+fund) /\ (uBRQ x db dp /\ 25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) \/
 (EdgeWind64 x db dp fund /\ EdgeHyp9x1200 x db dp fund /\ 821298*db+821297*dp<=1*(x 10/2)+821296*uDegree x+(-821293)*yDegree x+(-492088)*qDegree x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(yDegree x)+246109*((x 18-x 19)/2+yDegree x/4)+54996*((6*(x 18-x 19)+yDegree x)/8)+13749*fund /\ (176*db+176*dp<=176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*fund /\ uBRR x db dp))
end ProximityPrize.SubmissionBinaryLower.T60
