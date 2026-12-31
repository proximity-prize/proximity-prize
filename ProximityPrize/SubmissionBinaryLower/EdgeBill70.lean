import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uBRK (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 32≤yDegree x ∧
 6*db+5*dp≤1*(x 10/2)+4*uDegree x-3*yDegree x-3*qDegree x+6*(x 4+x 5)-6*x 6+2*(-4)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)
def uBRL (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 64≤yDegree x ∧ yDegree x≤18560 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x-9*yDegree x-9*qDegree x+18*(x 4+x 5)-20*x 6+6*(-8)+4*((17408+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧
 67*db+59*dp≤8*(x 10/2)+51*uDegree x-54*yDegree x-36*qDegree x+75*(x 4+x 5)-71*x 6+24*(-8)+70*((17408+(yDegree x))/3)+18*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) ∧
 4518*db+4000*dp≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8) ∧
 245*db+215*dp≤30*(x 10/2)+185*uDegree x-194*yDegree x-132*qDegree x+270*(x 4+x 5)-259*x 6+88*(-8)+250*((17408+(yDegree x))/3)+66*((x 18-x 19)/2+yDegree x/4)+15*((6*(x 18-x 19)+yDegree x)/8) ∧
 154*db+136*dp≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRS (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 18624≤yDegree x ∧
 35*db+31*dp≤4*(x 10/2)+27*uDegree x-31*yDegree x-18*qDegree x+37*(x 4+x 5)-41*x 6+12*(-8)+9*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) ∧
 4518*db+4000*dp≤518*(x 10/2)+3482*uDegree x-4000*yDegree x-2329*qDegree x+4000*(x 4+x 5)-4000*x 6+1553*(-8)+1165*((x 18-x 19)/2+yDegree x/4)+259*((6*(x 18-x 19)+yDegree x)/8) ∧
 154*db+136*dp≤18*(x 10/2)+118*uDegree x-135*yDegree x-79*qDegree x+270*(x 4+x 5)-270*x 6+53*(-8)+39*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8)
def uBRT (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 128≤yDegree x ∧ yDegree x≤2560 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x+3*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧
 6697*db+5899*dp≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((yDegree x))+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) ∧
 8559*db+7520*dp≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((40+11*yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRU (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 2560≤yDegree x ∧ yDegree x≤9344 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*(11*yDegree x/20)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) ∧
 41*db+36*dp≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(11*(yDegree x)/20)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) ∧
 6697*db+5899*dp≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(11*(yDegree x)/20)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) ∧
 8559*db+7520*dp≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(11*(yDegree x)/20)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRV (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 9472≤yDegree x ∧ yDegree x≤11904 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+17*(x 4+x 5)-19*x 6+6*(-16)+18*(13*yDegree x/25)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧
 41*db+36*dp≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*(13*(yDegree x)/25)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) ∧
 6697*db+5899*dp≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*(13*(yDegree x)/25)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) ∧
 8559*db+7520*dp≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*(13*(yDegree x)/25)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRW (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 12032≤yDegree x ∧ yDegree x≤14208 ∧
 17*db+15*dp≤2*(x 10/2)+13*uDegree x-15*yDegree x-9*qDegree x+18*(x 4+x 5)-19*x 6+6*(-16)+18*((13056+128*yDegree x)/255)+5*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧
 41*db+36*dp≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((13056+128*(yDegree x))/255)+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) ∧
 6697*db+5899*dp≤798*(x 10/2)+5101*uDegree x-5899*yDegree x-3591*qDegree x+6665*(x 4+x 5)-7143*x 6+2394*(-16)+11000*((13056+128*(yDegree x))/255)+1796*((x 18-x 19)/2+yDegree x/4)+399*((6*(x 18-x 19)+yDegree x)/8) ∧
 17598*db+15576*dp≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8) ∧
 8559*db+7520*dp≤1039*(x 10/2)+6481*uDegree x-7519*yDegree x-4577*qDegree x+1039*(x 4+x 5)-9560*x 6+3052*(-16)+14000*((13056+128*(yDegree x))/255)+2288*((x 18-x 19)/2+yDegree x/4)+520*((6*(x 18-x 19)+yDegree x)/8)
def uBRX (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 14336≤yDegree x ∧
 41*db+36*dp≤5*(x 10/2)+31*uDegree x-36*yDegree x-21*qDegree x+19*(x 4+x 5)-50*x 6+14*(-16)+1*((yDegree x))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8) ∧
 17598*db+15576*dp≤2022*(x 10/2)+13554*uDegree x-15576*yDegree x-9097*qDegree x+20000*(x 4+x 5)-18899*x 6+6065*(-16)+4549*((x 18-x 19)/2+yDegree x/4)+1011*((6*(x 18-x 19)+yDegree x)/8)
def uBRY (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 256≤yDegree x ∧ yDegree x≤8192 ∧
 166*db+146*dp≤20*(x 10/2)+126*uDegree x-137*yDegree x-87*qDegree x+175*(x 4+x 5)-184*x 6+58*(-32)+147*((400+2*yDegree x)/5)+44*((x 18-x 19)/2+yDegree x/4)+24*((6*(x 18-x 19)+yDegree x)/8) ∧
 7490*db+6612*dp≤878*(x 10/2)+5734*uDegree x-6612*yDegree x-3949*qDegree x+6101*(x 4+x 5)-8000*x 6+2633*(-32)+8000*((400+2*(yDegree x))/5)+1975*((x 18-x 19)/2+yDegree x/4)+439*((6*(x 18-x 19)+yDegree x)/8) ∧
 169913*db+150001*dp≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((400+2*(yDegree x))/5)+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8) ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 6495*db+5743*dp≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRZ (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 8448≤yDegree x ∧
 58*db+51*dp≤7*(x 10/2)+44*uDegree x-51*yDegree x-30*qDegree x+58*(x 4+x 5)-64*x 6+20*(-32)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) ∧
 169913*db+150001*dp≤19912*(x 10/2)+130089*uDegree x-150000*yDegree x-89602*qDegree x+73500*(x 4+x 5)-300000*x 6+59735*(-32)+300000*((yDegree x))+44801*((x 18-x 19)/2+yDegree x/4)+9956*((6*(x 18-x 19)+yDegree x)/8) ∧
 705*db+623*dp≤82*(x 10/2)+541*uDegree x-623*yDegree x-367*qDegree x+800*(x 4+x 5)-754*x 6+245*(-32)+183*((x 18-x 19)/2+yDegree x/4)+41*((6*(x 18-x 19)+yDegree x)/8) ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-32)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 6495*db+5743*dp≤752*(x 10/2)+4991*uDegree x-5743*yDegree x-3384*qDegree x+5239*(x 4+x 5)-7000*x 6+2256*(-32)+1692*((x 18-x 19)/2+yDegree x/4)+376*((6*(x 18-x 19)+yDegree x)/8)
def uBRM (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 512≤yDegree x ∧ yDegree x≤3584 ∧
 154*db+136*dp≤18*(x 10/2)+118*uDegree x-136*yDegree x-81*qDegree x+155*(x 4+x 5)-175*x 6+54*(-64)+133*((yDegree x)/3)+68*((x 18-x 19)/2+yDegree x/4)+9*((6*(x 18-x 19)+yDegree x)/8) ∧
 85*db+75*dp≤10*(x 10/2)+65*uDegree x-75*yDegree x-44*qDegree x+96*(x 4+x 5)-150*x 6+30*(-64)+140*((yDegree x)/3)+22*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 44078*db+38916*dp≤5162*(x 10/2)+33754*uDegree x-38916*yDegree x-23229*qDegree x+50000*(x 4+x 5)-47115*x 6+15486*(-64)+41953*((yDegree x)/3)+11615*((x 18-x 19)/2+yDegree x/4)+2581*((6*(x 18-x 19)+yDegree x)/8)
def uBRN (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 4096≤yDegree x ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+79*(x 4+x 5)-104*x 6+30*(-64)+23*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 880943*db+778320*dp≤102623*(x 10/2)+675697*uDegree x-778316*yDegree x-461795*qDegree x+1000000*(x 4+x 5)-942298*x 6+307865*(-64)+230898*((x 18-x 19)/2+yDegree x/4)+51311*((6*(x 18-x 19)+yDegree x)/8)
def uBRO (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 1024≤yDegree x ∧ yDegree x≤3072 ∧
 137*db+121*dp≤16*(x 10/2)+105*uDegree x-121*yDegree x-72*qDegree x+147*(x 4+x 5)-165*x 6+48*(-128)+172*(yDegree x/8)+36*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8) ∧
 93579*db+82645*dp≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x)/8-127)+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8) ∧
 88192*db+77882*dp≤10310*(x 10/2)+67572*uDegree x-77881*yDegree x-46395*qDegree x+100000*(x 4+x 5)-94498*x 6+30930*(-128)+100000*((yDegree x)/8-127)+23198*((x 18-x 19)/2+yDegree x/4)+5155*((6*(x 18-x 19)+yDegree x)/8) ∧
 7925*db+7001*dp≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRP (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 4096≤yDegree x ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+91*(x 4+x 5)-100*x 6+30*(-128)+31*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 93579*db+82645*dp≤10934*(x 10/2)+71711*uDegree x-82645*yDegree x-49074*qDegree x+10934*(x 4+x 5)-100000*x 6+32716*(-128)+10934*((yDegree x))+24537*((x 18-x 19)/2+yDegree x/4)+5467*((6*(x 18-x 19)+yDegree x)/8) ∧
 7925*db+7001*dp≤924*(x 10/2)+6077*uDegree x-7000*yDegree x-4155*qDegree x+1847*(x 4+x 5)-14000*x 6+2770*(-128)+2078*((x 18-x 19)/2+yDegree x/4)+462*((6*(x 18-x 19)+yDegree x)/8)
def uBRQ (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 2048≤yDegree x ∧ yDegree x≤2048 ∧
 109*db+96*dp≤13*(x 10/2)+83*uDegree x-96*yDegree x-57*qDegree x+13*(x 4+x 5)-132*x 6+38*(-256)+23*(1)+34*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8) ∧
 1213*db+1071*dp≤142*(x 10/2)+929*uDegree x-1071*yDegree x-637*qDegree x+1376*(x 4+x 5)-1296*x 6+425*(-256)+2000*(1)+319*((x 18-x 19)/2+yDegree x/4)+71*((6*(x 18-x 19)+yDegree x)/8)
def uBRR (x:ℕ→ℚ) (db dp:ℚ) : Prop :=
 4096≤yDegree x ∧
 86*db+76*dp≤10*(x 10/2)+66*uDegree x-76*yDegree x-45*qDegree x+93*(x 4+x 5)-100*x 6+30*(-256)+28*((x 18-x 19)/2+yDegree x/4)+5*((6*(x 18-x 19)+yDegree x)/8) ∧
 280652*db+247934*dp≤32718*(x 10/2)+215216*uDegree x-247934*yDegree x-147038*qDegree x+32718*(x 4+x 5)-300000*x 6+98026*(-256)+73519*((x 18-x 19)/2+yDegree x/4)+16359*((6*(x 18-x 19)+yDegree x)/8) ∧
 6502*db+5744*dp≤758*(x 10/2)+4986*uDegree x-5744*yDegree x-3410*qDegree x+5183*(x 4+x 5)-7000*x 6+2274*(-256)+1705*((x 18-x 19)/2+yDegree x/4)+379*((6*(x 18-x 19)+yDegree x)/8) ∧
 47*db+41*dp≤6*(x 10/2)+35*uDegree x-40*yDegree x-24*qDegree x+52*(x 4+x 5)-80*x 6+16*(-256)+12*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)
def EdgeLow128Price76 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
  yDegree x≤768 ∨
  (768≤yDegree x ∧ yDegree x≤2048 ∧ 8205*db+8204*dp≤1*(x 10/2)+8203*uDegree x+(-8197)*yDegree x+(-4940)*qDegree x+6397*(x 4+x 5)+(-9999)*x 6-105408+10001*(27*yDegree x/100)+2471*((x 18-x 19)/2+yDegree x/4)+578*((6*(x 18-x 19)+yDegree x)/8)+144*fund) ∨
  (2048≤yDegree x ∧ yDegree x≤3840 ∧ 8220*db+8219*dp≤1*(x 10/2)+8218*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7505*(x 4+x 5)+(-9999)*x 6-105600+10001*((yDegree x-1370)/2)+2476*((x 18-x 19)/2+yDegree x/4)+576*((6*(x 18-x 19)+yDegree x)/8)+144*fund) ∨
  (3840≤yDegree x ∧ yDegree x≤6144 ∧ 82137*db+82136*dp≤1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((yDegree x-1460)/2)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund) ∨
  (6144≤yDegree x ∧ 82137*db+82136*dp≤1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((28735+176*yDegree x)/512)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund)

def EdgeMid128Price76 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
  9472≤yDegree x ∨
  82137*db+82136*dp≤1*(x 10/2)+82135*uDegree x+(-82129)*yDegree x+(-49497)*qDegree x+75032*(x 4+x 5)+(-99999)*x 6-1055968+100001*((899376+246*yDegree x-276*((x 18-x 19)/2))/1000)+24750*((x 18-x 19)/2+yDegree x/4)+5756*((6*(x 18-x 19)+yDegree x)/8)+1439*fund ∧
  47*db+43*dp≤4*(x 10/2)+39*(uDegree x)+(-40)*(yDegree x)+(-30)*(qDegree x)+48*(x 4+x 5)+(-46)*(x 6)+20*(-32)+13*(((899376+246*(x 15-2*x 19)-276*(x 18-x 19)/2)/1000))+15*((x 18-x 19)/2+yDegree x/4)+1*(fund)+4*(qDegree x-x 14+db)

def EdgeHigh256Price76 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
  4609≤yDegree x ∨
  8217*db+8216*dp≤1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(698)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund

def EdgeWide64Price76 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
  17280≤yDegree x ∨
  50444*db+50152*dp≤292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((17054+yDegree x)/5)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund
def EdgeHyp9x1228 (x:ℕ→ℚ) (db dp fund:ℚ):Prop:=
 96*db+79*dp≤17*(x 10/2)+62*uDegree x-79*yDegree x-48*qDegree x+100*(x 4+x 5)-94*x 6+32*(-4)+42*((yDegree x))+24*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) ∧
 (65536≤yDegree x ∨ 96*db+79*dp≤17*(x 10/2)+62*uDegree x-79*yDegree x-48*qDegree x+100*(x 4+x 5)-94*x 6+32*(-4)+42*((4500+3*yDegree x)/4)+24*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8))
def EdgeHyp9x1352 (x:ℕ→ℚ) (db dp fund:ℚ):Prop:=
 87*db+69*dp≤18*(x 10/2)+51*uDegree x-69*yDegree x-43*qDegree x+100*(x 4+x 5)-55*x 6+29*(-4)+37*((yDegree x))+22*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)
def EdgeHyp9x873 (x:ℕ→ℚ) (db dp fund:ℚ):Prop:=
 1716*db+1716*dp≤1716*uDegree x-1716*yDegree x-1011*qDegree x+1495*(x 4+x 5)-2100*x 6+674*(-16)+506*((x 18-x 19)/2+yDegree x/4)+123*((6*(x 18-x 19)+yDegree x)/8)+31*fund

def EdgeHyp9x1079 (x:ℕ→ℚ) (db dp fund:ℚ):Prop:=
 948*db+940*dp≤8*(x 10/2)+932*uDegree x-927*yDegree x-566*qDegree x+542*(x 4+x 5)-1813*x 6+378*(-128)+1959*(((yDegree x)-1016)/8)+289*((x 18-x 19)/2+yDegree x/4)+90*((6*(x 18-x 19)+yDegree x)/8)+17*fund

def EdgeHyp9x1160 (x:ℕ→ℚ) (db dp fund:ℚ):Prop:=
 599*db+599*dp≤599*uDegree x-599*yDegree x-360*qDegree x+532*(x 4+x 5)-1198*x 6+240*(-256)+1196*(1)+180*((x 18-x 19)/2+yDegree x/4)+21*((6*(x 18-x 19)+yDegree x)/8)+8*fund

def EdgeTall6 (x:ℕ→ℚ) (db dp fund:ℚ):Prop:=
 (6144≤yDegree x ∧ (8192≤yDegree x ∨ 2048≤x 18-x 19)) ∨
 ((x 10≤x 11 ∨ x 10≤2*x 8+4*x 14) ∧
  101*db+89*dp≤12*(x 10/2)+77*uDegree x-89*yDegree x-66*qDegree x+2*(x 4+x 5)-2*x 6+44*(-256)+3*fund+12*(qDegree x-x 14+db))

def EdgeHyp9x1200 (x:ℕ→ℚ) (db dp fund:ℚ):Prop:=
 EdgeTall6 x db dp fund ∧
 4425*db+4425*dp≤4425*uDegree x-4425*yDegree x-2652*qDegree x+3861*(x 4+x 5)-8000*x 6+1768*(-256)+1326*((x 18-x 19)/2+yDegree x/4)+255*((6*(x 18-x 19)+yDegree x)/8)+38*fund

def WideBill6x16 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
 (x 10≤x 11 ∨ x 10≤2*x 8+4*x 14) ∧
 602*db+554*dp≤48*(x 10/2)+506*uDegree x-554*yDegree x-377*qDegree x+576*(x 4+x 5)-682*x 6+252*(-16)+189*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+12*fund+48*(qDegree x-x 14+db)
def WideBill6x32 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
 (x 10≤x 11 ∨ x 10≤2*x 8+4*x 14) ∧
 252*db+232*dp≤20*(x 10/2)+212*uDegree x-232*yDegree x-161*qDegree x+241*(x 4+x 5)-285*x 6+108*(-32)+286*((400+2*yDegree x)/5)+81*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)+5*fund+20*(qDegree x-x 14+db)
def WideBill6x33 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
 (x 10≤x 11 ∨ x 10≤2*x 8+4*x 14) ∧
 100*db+92*dp≤8*(x 10/2)+84*uDegree x-92*yDegree x-63*qDegree x+97*(x 4+x 5)-114*x 6+43*(-32)+32*((x 18-x 19)/2+yDegree x/4)+6*((6*(x 18-x 19)+yDegree x)/8)+2*fund+8*(qDegree x-x 14+db)
def WideBill6x64 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
 (x 10≤x 11 ∨ x 10≤2*x 8+4*x 14) ∧
 1988*db+1828*dp≤160*(x 10/2)+1668*uDegree x-1828*yDegree x-1265*qDegree x+1899*(x 4+x 5)-2252*x 6+844*(-64)+633*((x 18-x 19)/2+yDegree x/4)+40*fund+160*(qDegree x-x 14+db)
def up6 (x:ℕ→ℚ) (db dp fund:ℚ) : Prop :=
 (EdgeHyp9x1228 x db dp fund ∧ EdgeHyp9x1352 x db dp fund ∧ 107*db+87*dp≤20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8) ∧ uBRK x db dp) ∨
 (34*db+34*dp≤34*(uDegree x)+(-29)*(yDegree x)+(-21)*(qDegree x)+(-48)*(x 6)+14*(-8)+31*(((17408+(x 15-2*x 19))/3))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*(fund) ∧ 5955*db+5243*dp≤712*(x 10/2)+4531*uDegree x+(-5237)*yDegree x+(-3066)*qDegree x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+yDegree x)/3)+1535*((x 18-x 19)/2+yDegree x/4)+357*((6*(x 18-x 19)+yDegree x)/8)+0*fund ∧ (250*db+246*dp≤4*(x 10/2)+242*uDegree x-235*yDegree x-152*qDegree x+289*(x 4+x 5)-300*x 6+102*(-8)+279*((17408+(yDegree x))/3)+76*((x 18-x 19)/2+yDegree x/4)+20*((6*(x 18-x 19)+yDegree x)/8)+5*fund ∧ ((6*db+5*dp≤(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)) ∧ uBRL x db dp))) ∨
 (70*db+70*dp≤70*(uDegree x)+(-70)*(yDegree x)+(-44)*(qDegree x)+2*(x 4+x 5)+(-85)*(x 6)+31*(-8)+135*(((33826+129*(x 15-2*x 19))/256))+20*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8)+1*(fund) ∧ 5882*db+5182*dp≤700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*fund ∧ (4086*db+4086*dp≤4086*uDegree x-4085*yDegree x-2407*qDegree x+3548*(x 4+x 5)-5000*x 6+1606*(-8)+1204*((x 18-x 19)/2+yDegree x/4)+251*((6*(x 18-x 19)+yDegree x)/8)+54*fund ∧ ((6*db+5*dp≤(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 6*db+5*dp≤(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 30*db+30*dp≤30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ uBRS x db dp))) ∨
 uBRT x db dp ∨
 (216*db+216*dp≤216*(uDegree x)+(-216)*(yDegree x)+(-133)*(qDegree x)+2*(x 4+x 5)+(-268)*(x 6)+89*(-16)+434*(((18237+257*(x 15-2*x 19))/512))+66*((x 18-x 19)/2+yDegree x/4)+14*((6*(x 18-x 19)+yDegree x)/8)+3*(fund) ∧ 15000*db+15000*dp≤15000*uDegree x-15000*yDegree x-9241*qDegree x+13021*(x 4+x 5)-18358*x 6+6161*(-16)+30000*(11*(yDegree x)/20)+4621*((x 18-x 19)/2+yDegree x/4)+742*((6*(x 18-x 19)+yDegree x)/8)+207*fund ∧ ((6*db+5*dp≤(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8) ∧ 39*db+39*dp≤39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*fund) ∧ uBRU x db dp)) ∨
 (216*db+216*dp≤216*(uDegree x)+(-216)*(yDegree x)+(-133)*(qDegree x)+2*(x 4+x 5)+(-268)*(x 6)+89*(-16)+434*(((262144+33*(x 15-2*x 19))/128))+66*((x 18-x 19)/2+yDegree x/4)+14*((6*(x 18-x 19)+yDegree x)/8)+3*(fund) ∧ 50444*db+50152*dp≤292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((4550+yDegree x)/3)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund ∧ (5004*db+5003*dp≤1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4509*(x 4+x 5)+(-6095)*x 6-32864+10001*(13*yDegree x/25)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*fund ∧ ((39*db+39*dp≤39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (22*db+19*dp≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) ∧ 45*db+45*dp≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund ∧ uBRV x db dp)))) ∨
 (42*db+38*dp≤4*(x 10/2)+34*(uDegree x)+(-38)*(yDegree x)+(-27)*(qDegree x)+48*(x 4+x 5)+(-48)*(x 6)+18*(-16)+24*(((4550+(x 15-2*x 19))/3))+14*((x 18-x 19)/2+yDegree x/4)+1*(fund)+4*(qDegree x-x 14+db) ∧ WideBill6x16 x db dp fund ∧ 503137*db+501049*dp≤2088*(x 10/2)+498961*uDegree x+(-501043)*yDegree x+(-308566)*qDegree x+455142*(x 4+x 5)+(-610751)*x 6-3291376+1000001*((4550+yDegree x)/3)+154284*((x 18-x 19)/2+yDegree x/4)+37515*((6*(x 18-x 19)+yDegree x)/8)+9118*fund ∧ ((50*db+50*dp≤50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (22*db+19*dp≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) ∧ 45*db+45*dp≤45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund ∧ (uBRW x db dp ∧ 25*db+25*dp≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))) ∨
 (WideBill6x16 x db dp fund ∧ EdgeHyp9x873 x db dp fund ∧ EdgeWide64Price76 x db dp fund ∧ (8036*db+8018*dp≤18*(x 10/2)+8000*uDegree x+(-8010)*yDegree x+(-4853)*qDegree x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+yDegree x)/3)+2428*((x 18-x 19)/2+yDegree x/4)+592*((6*(x 18-x 19)+yDegree x)/8)+146*fund ∧ ((107*db+107*dp≤107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*fund) ∧ ((22*db+19*dp≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8) ∧ 22*db+19*dp≤3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((4550+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)) ∧ (uBRX x db dp ∧ 56*db+56*dp≤56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))))) ∨
 (WideBill6x32 x db dp fund ∧ EdgeLow128Price76 x db dp fund ∧ (8231*db+8230*dp≤1*(x 10/2)+8229*uDegree x+(-8226)*yDegree x+(-4957)*qDegree x+8959*(x 4+x 5)+(-9999)*x 6-105760+10001*((400+2*yDegree x)/5)+2480*((x 18-x 19)/2+yDegree x/4)+577*((6*(x 18-x 19)+yDegree x)/8)+144*fund ∧ ((56*db+55*dp≤(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (55*db+55*dp≤55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund ∧ 519*db+519*dp≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund ∧ (uBRY x db dp ∧ 25*db+25*dp≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) ∨
 (WideBill6x33 x db dp fund ∧ 5663*db+5006*dp≤657*(x 10/2)+4349*uDegree x+(-4999)*yDegree x+(-2919)*qDegree x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(yDegree x)+1461*((x 18-x 19)/2+yDegree x/4)+329*((6*(x 18-x 19)+yDegree x)/8)+0*fund ∧ (EdgeMid128Price76 x db dp fund ∧ (82344*db+82344*dp≤0*(x 10/2)+82344*uDegree x+(-82344)*yDegree x+(-48957)*qDegree x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(yDegree x)+24479*((x 18-x 19)/2+yDegree x/4)+5692*((6*(x 18-x 19)+yDegree x)/8)+1423*fund ∧ (519*db+519*dp≤519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund ∧ (uBRZ x db dp ∧ 125*db+125*dp≤125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*fund))))) ∨
 (102*db+94*dp≤8*(x 10/2)+86*(uDegree x)+(-89)*(yDegree x)+(-65)*(qDegree x)+73*(x 4+x 5)+(-116)*(x 6)+44*(-64)+108*(((x 15-2*x 19)/3))+32*((x 18-x 19)/2+yDegree x/4)+2*(fund)+8*(qDegree x-x 14+db) ∧ WideBill6x64 x db dp fund ∧ 8217*db+8216*dp≤1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(yDegree x/3)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund ∧ ((51*db+50*dp≤(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund ∧ 6140*db+5424*dp≤716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8)) ∧ (8*db+7*dp≤1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8) ∧ 1970*db+1970*dp≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund ∧ (uBRM x db dp ∧ 70564*db+62376*dp≤8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))))) ∨
 (WideBill6x64 x db dp fund ∧ 11326*db+10006*dp≤1320*(x 10/2)+8686*uDegree x+(-9999)*yDegree x+(-5906)*qDegree x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(yDegree x)+2954*((x 18-x 19)/2+yDegree x/4)+661*((6*(x 18-x 19)+yDegree x)/8)+0*fund ∧ (EdgeHigh256Price76 x db dp fund ∧ ((70564*db+62376*dp≤8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8)) ∧ (1970*db+1970*dp≤1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund ∧ (uBRN x db dp ∧ 62*db+62*dp≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))))) ∨
 (154*db+142*dp≤12*(x 10/2)+130*(uDegree x)+(-54)*(yDegree x)+(-98)*(qDegree x)+108*(x 4+x 5)+(-192)*(x 6)+66*(-128)+20*((((x 15-2*x 19)-1016)/8))+48*((x 18-x 19)/2+yDegree x/4)+3*(fund)+12*(qDegree x-x 14+db) ∧ WideBill6x64 x db dp fund ∧ EdgeHyp9x1079 x db dp fund ∧ 81567*db+81566*dp≤1*(x 10/2)+81565*uDegree x+(-81559)*yDegree x+(-49048)*qDegree x+100002*(x 4+x 5)+(-99013)*x 6-4185472+100001*((yDegree x-1016)/8)+24526*((x 18-x 19)/2+yDegree x/4)+5512*((6*(x 18-x 19)+yDegree x)/8)+1378*fund ∧ (8160*db+8159*dp≤1*(x 10/2)+8158*uDegree x+(-8155)*yDegree x+(-4904)*qDegree x+10002*(x 4+x 5)+(-9900)*x 6-418560+10001*((yDegree x-1016)/8)+2453*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund ∧ ((45*db+45*dp≤45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (45*db+45*dp≤45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*fund ∧ (uBRO x db dp ∧ 25*db+25*dp≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) ∨
 (WideBill6x64 x db dp fund ∧ 821300*db+821299*dp≤1*(x 10/2)+821298*uDegree x+(-821295)*yDegree x+(-492226)*qDegree x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(yDegree x)+246115*((x 18-x 19)/2+yDegree x/4)+55305*((6*(x 18-x 19)+yDegree x)/8)+13826*fund ∧ ((50*db+50*dp≤50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (uBRP x db dp ∧ 62*db+62*dp≤62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))) ∨
 (WideBill6x64 x db dp fund ∧ EdgeHyp9x1160 x db dp fund ∧ 500007*db+500006*dp≤1*(x 10/2)+500005*uDegree x+(-499999)*yDegree x+(-300501)*qDegree x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+yDegree x/4)+33576*((6*(x 18-x 19)+yDegree x)/8)+8394*fund ∧ (5664*db+5003*dp≤661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*fund ∧ (8225*db+8224*dp≤1*(x 10/2)+8223*uDegree x+(-8220)*yDegree x+(-4932)*qDegree x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund ∧ ((35*db+35*dp≤35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+fund) ∧ (uBRQ x db dp ∧ 25*db+25*dp≤25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) ∨
 (EdgeHyp9x1200 x db dp fund ∧ 821298*db+821297*dp≤1*(x 10/2)+821296*uDegree x+(-821293)*yDegree x+(-492088)*qDegree x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(yDegree x)+246109*((x 18-x 19)/2+yDegree x/4)+54996*((6*(x 18-x 19)+yDegree x)/8)+13749*fund ∧ (176*db+176*dp≤176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*fund ∧ uBRR x db dp))
end ProximityPrize.SubmissionBinaryLower.T60
