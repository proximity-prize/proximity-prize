import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uBRK(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 32<=yDegree x /\
 6*db+5*dp<=1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)
def uBRL(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 64<=yDegree x/\yDegree x<=18560 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\
 67*db+59*dp<=8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) /\
 4518*db+4000*dp<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8) /\
 245*db+215*dp<=30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8) /\
 154*db+136*dp<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRS(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 18624<=yDegree x /\
 35*db+31*dp<=4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) /\
 4518*db+4000*dp<=518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8) /\
 154*db+136*dp<=18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRT(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 128<=yDegree x/\yDegree x<=2560 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) /\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((40+11*yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRU(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 2560<=yDegree x/\yDegree x<=9344 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) /\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) /\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) /\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRV(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 9472<=yDegree x/\yDegree x<=11904 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) /\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) /\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRW(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 12032<=yDegree x/\yDegree x<=14208 /\
 17*db+15*dp<=2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) /\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) /\
 6697*db+5899*dp<=798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) /\
 17598*db+15576*dp<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8) /\
 8559*db+7520*dp<=1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRX(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 14336<=yDegree x /\
 41*db+36*dp<=5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) /\
 17598*db+15576*dp<=2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8)
def uBRY(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 256<=yDegree x/\yDegree x<=8192 /\
 166*db+146*dp<=20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8) /\
 7490*db+6612*dp<=878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8) /\
 169913*db+150001*dp<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8) /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 6495*db+5743*dp<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRZ(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 8448<=yDegree x /\
 58*db+51*dp<=7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) /\
 169913*db+150001*dp<=19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8) /\
 705*db+623*dp<=82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8) /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 6495*db+5743*dp<=752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRM(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 512<=yDegree x/\yDegree x<=3584 /\
 154*db+136*dp<=18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8) /\
 85*db+75*dp<=10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 44078*db+38916*dp<=5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8)
def uBRN(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 4096<=yDegree x /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 880943*db+778320*dp<=102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8)
def uBRO(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 1024<=yDegree x/\yDegree x<=3072 /\
 137*db+121*dp<=16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8) /\
 93579*db+82645*dp<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8) /\
 88192*db+77882*dp<=10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8) /\
 7925*db+7001*dp<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRP(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 4096<=yDegree x /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 93579*db+82645*dp<=10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8) /\
 7925*db+7001*dp<=924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRQ(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 2048<=yDegree x/\yDegree x<=2048 /\
 109*db+96*dp<=13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8) /\
 1213*db+1071*dp<=142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8)
def uBRR(x:ℕ→ℚ)(db dp:ℚ):Prop :=
 4096<=yDegree x /\
 86*db+76*dp<=10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) /\
 280652*db+247934*dp<=32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8) /\
 6502*db+5744*dp<=758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8) /\
 47*db+41*dp<=6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)
def EdgeLow128Price76(x:ℕ→ℚ)(db dp fund:ℚ):Prop :=
 yDegree x<=768 \/
 (768<=yDegree x/\yDegree x<=2048/\8205*db+8204*dp<=1*(x 10/2)+8203*uDegree x+(-8197)*yDegree x+(-4940)*qDegree x+6397*(x 4+x 5)+(-9999)*x 6-105408+10001*(27*yDegree x/100)+2471*((x 18-x 19)/2+yDegree x/4)+578*((6*(x 18-x 19)+yDegree x)/8)+144*fund) \/
 (2048<=yDegree x/\yDegree x<=3840/\8220*db+8219*dp<=1*(x 10/2)+8218*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7505*(x 4+x 5)+(-9999)*x 6-105600+10001*((yDegree x-1370)/2)+2476*((x 18-x 19)/2+yDegree x/4)+576*((6*(x 18-x 19)+yDegree x)/8)+144*fund) \/
 (3840<=yDegree x/\yDegree x<=6144/\82137*db+82136*dp<=1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((yDegree x-1460)/2)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund) \/
 (6144<=yDegree x/\82137*db+82136*dp<=1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((28735+176*yDegree x)/512)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund)
def EdgeMid128Price76(x:ℕ→ℚ)(db dp fund:ℚ):Prop :=
 9472<=yDegree x \/
 82137*db+82136*dp<=1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((899376+246*yDegree x-276*((x 18-x 19)/2))/1000)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund /\
 47*db+43*dp<=4*(x 10/2)+39*(uDegree x)+(-40)*(yDegree x)+(-30)*(qDegree x)+48*(x 4+x 5)+(-46)*(x 6)+20*(-32)+13*(((899376+246*(x 15-2*x 19)-276*(x 18-x 19)/2)/1000))+15*((x 18-x 19)/2+yDegree x/4)+1*(fund)+4*(qDegree x-x 14+db)
def EdgeHigh256Price76(x:ℕ→ℚ)(db dp fund:ℚ):Prop :=
 4609<=yDegree x \/
 8217*db+8216*dp<=1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(698)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund
def EdgeWide64Price76(x:ℕ→ℚ)(db dp fund:ℚ):Prop :=
 17280<=yDegree x \/
 50444*db+50152*dp<=292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((17054+yDegree x)/5)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund
def EdgeHyp9x1228(x:ℕ→ℚ)(db dp fund:ℚ):Prop:=
 96*db+79*dp<=17*(x 10/2)+62*uDegree x-79*yDegree x-48*qDegree x+100*(x 4+x 5)-94*x 6+32*(-4)+42*((yDegree x))+24*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) /\
 (65536<=yDegree x\/96*db+79*dp<=17*(x 10/2)+62*uDegree x-79*yDegree x-48*qDegree x+100*(x 4+x 5)-94*x 6+32*(-4)+42*((4500+3*yDegree x)/4)+24*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
def EdgeHyp9x1352(x:ℕ→ℚ)(db dp fund:ℚ):Prop:=
 87*db+69*dp<=18*(x 10/2)+51*uDegree x-69*yDegree x-43*qDegree x+100*(x 4+x 5)-55*x 6+29*(-4)+37*((yDegree x))+22*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)
def EdgeHyp9x873(x:ℕ→ℚ)(db dp fund:ℚ):Prop:=
 1716*db+1716*dp<=1716*uDegree x-1716*yDegree x-1011*qDegree x+1495*(x 4+x 5)-2100*x 6+674*(-16)+506*((x 18-x 19)/2+yDegree x/4)+123*((6*(x 18-x 19)+yDegree x)/8)+31*fund
def EdgeHyp9x1079(x:ℕ→ℚ)(db dp fund:ℚ):Prop:=
 948*db+940*dp<=8*(x 10/2)+932*uDegree x-927*yDegree x-566*qDegree x+542*(x 4+x 5)-1813*x 6+378*(-128)+1959*(((yDegree x)-1016)/8)+289*((x 18-x 19)/2+yDegree x/4)+90*((6*(x 18-x 19)+yDegree x)/8)+17*fund
def EdgeHyp9x1160(x:ℕ→ℚ)(db dp fund:ℚ):Prop:=
 599*db+599*dp<=599*uDegree x-599*yDegree x-360*qDegree x+532*(x 4+x 5)-1198*x 6+240*(-256)+1196*(1)+180*((x 18-x 19)/2+yDegree x/4)+21*((6*(x 18-x 19)+yDegree x)/8)+8*fund
def EdgeTall6(x:ℕ→ℚ)(db dp fund:ℚ):Prop:=
 (6144<=yDegree x/\(8192<=yDegree x\/2048<=x 18-x 19)) \/
 ((x 10<=x 11\/x 10<=2*x 8+4*x 14) /\
  101*db+89*dp<=12*(x 10/2)+77*uDegree x-89*yDegree x-66*qDegree x+2*(x 4+x 5)-2*x 6+44*(-256)+3*fund+12*(qDegree x-x 14+db))
def EdgeHyp9x1200(x:ℕ→ℚ)(db dp fund:ℚ):Prop:=
 EdgeTall6 x db dp fund /\
 4425*db+4425*dp<=4425*uDegree x-4425*yDegree x-2652*qDegree x+3861*(x 4+x 5)-8000*x 6+1768*(-256)+1326*((x 18-x 19)/2+yDegree x/4)+255*((6*(x 18-x 19)+yDegree x)/8)+38*fund
def WideBill6x16(x:ℕ→ℚ)(db dp fund:ℚ):Prop :=
 (x 10<=x 11\/x 10<=2*x 8+4*x 14) /\
 602*db+554*dp<=48*(x 10/2)+506*uDegree x-554*yDegree x-377*qDegree x+576*(x 4+x 5)-682*x 6+252*(-16)+189*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+12*fund+48*(qDegree x-x 14+db)
def WideBill6x32(x:ℕ→ℚ)(db dp fund:ℚ):Prop :=
 (x 10<=x 11\/x 10<=2*x 8+4*x 14) /\
 252*db+232*dp<=20*(x 10/2)+212*uDegree x-232*yDegree x-161*qDegree x+241*(x 4+x 5)-285*x 6+108*(-32)+286*((400+2*yDegree x)/5)+81*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)+5*fund+20*(qDegree x-x 14+db)
def WideBill6x33(x:ℕ→ℚ)(db dp fund:ℚ):Prop :=
 (x 10<=x 11\/x 10<=2*x 8+4*x 14) /\
 100*db+92*dp<=8*(x 10/2)+84*uDegree x-92*yDegree x-63*qDegree x+97*(x 4+x 5)-114*x 6+43*(-32)+32*((x 18-x 19)/2+yDegree x/4)+6*((6*(x 18-x 19)+yDegree x)/8)+2*fund+8*(qDegree x-x 14+db)
def WideBill6x64(x:ℕ→ℚ)(db dp fund:ℚ):Prop :=
 (x 10<=x 11\/x 10<=2*x 8+4*x 14) /\
 1988*db+1828*dp<=160*(x 10/2)+1668*uDegree x-1828*yDegree x-1265*qDegree x+1899*(x 4+x 5)-2252*x 6+844*(-64)+633*((x 18-x 19)/2+yDegree x/4)+40*fund+160*(qDegree x-x 14+db)
end ProximityPrize.SubmissionBinaryLower.T60
