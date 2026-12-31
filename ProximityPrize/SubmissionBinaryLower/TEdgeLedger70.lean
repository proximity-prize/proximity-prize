import ProximityPrize.SubmissionBinaryLower.EdgeBill70
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.TEdge70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7600
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
def uAn2(H y m:ℤ):Prop :=
 (H=16) \/
  (H=32/\y<=18560/\3*m<=17408+1*y) \/
  (H=32/\18624<=y) \/
  (H=64/\y<=2560) \/
  (H=64/\2560<=y/\y<=9344/\20*m<=0+11*y) \/
  (H=64/\9472<=y/\y<=11904/\25*m<=0+13*y) \/
  (H=64/\12032<=y/\y<=14208/\255*m<=13056+128*y) \/
  (H=64/\14336<=y) \/
  (H=128/\256<=y/\y<=8192/\5*m<=400+2*y) \/
  (H=128/\8448<=y) \/
  (H=256/\512<=y/\y<=3584/\3*m<=0+1*y) \/
  (H=256/\4096<=y) \/
  (H=512/\1024<=y/\y<=3072/\8*m<=y-1016) \/
  (H=512/\4096<=y) \/
  (H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y) \/
  (1024<=H/\4096<=y)
structure EdgeLedger70 (x:ℕ→ℚ)(h H y m:ℤ)(db dp:ℕ)(fund:ℚ):Prop where
 due: ∀ q:EdgeRate70,q.Good h ->
   ∃ i b v k r e w g a z0 c d bn:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c /\
   d<=-h /\
   8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x /\
   q.due db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn
 due72: ∀ (q:EdgeRate70)(p:ℤ),q.Good72 p h ->
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c /\
   d<=-h /\
   8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x /\
   (cash:ℚ)<=fund /\
   q.due db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash
 yd:(y:ℚ)=yDegree x
 hh:H=4*h
 ht:2*H<=y
 mass:m<=y
 extra75:H=64->(y<=2560->20*m<=40+11*y)/\3*m<=4550+y
 extra76low:H=128->y<=8192->
   y<=768\/(768<=y/\y<=2048/\100*m<=27*y) \/
   (2048<=y/\y<=3840/\2*m<=y-1370) \/
   (3840<=y/\y<=6144/\2*m<=y-1460) \/
   (6144<=y/\512*m<=28735+176*y)
 extra76mid:H=128->8448<=y->y<=9471->
   1000*(m:ℚ)<=899376+246*(y:ℚ)-276*((x 18-x 19)/2)
 extra76high:H=256->4096<=y->y<=4608->m<=698
 extra76wide:H=64->14336<=y->y<=17279->5*m<=17054+y
 dueG9: ∀ (q:EdgeRate70)(p:ℤ),q.GoodG9 p h ->
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c /\
   d<=-h /\
   8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x /\
   (cash:ℚ)<=fund /\
   q.due db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash
 gap9:h<=256\/512<=h
 tall6:1024<=H->4096<=y->((6144<=y/\(8192<=y\/2048<=x 18-x 19))\/(((H=1024/\m<=267)\/(H=2048/\m<=1)) /\
   ∀ (q:EdgeRate70)(p:ℤ),q.GoodWide6 p h ->
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c/\c<=0 /\
   d<=-h /\
   8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x /\
   (cash:ℚ)<=fund /\
   q.due db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash+q.k*(g-w+db))) /\
   (6144<=y->y<8192->h=256/\m<=196 /\
   ∀ (q:EdgeRate70)(p:ℤ),q.GoodWide6 p h ->
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c/\c<=2048 /\
   d<=-h /\
   8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x /\
   (cash:ℚ)<=fund /\
   q.due db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash+q.k*(g-w+db))
 tri6:x 10<=x 11\/x 10<=2*x 8+4*x 14
 dueWide6: ∀ (q:EdgeRate70)(p:ℤ),q.GoodWide6 p h ->
   ∃ i b v k r e w g a z0 c d bn cash:ℤ,∃ z:ℚ,
   Account x z i b v k r e w g a z0 c /\
   d<=-h /\
   8*(bn:ℚ)<=6*(x 18-x 19)+yDegree x /\
   (cash:ℚ)<=fund /\
   q.due db dp<=q.k*k+q.r*(2*r+e)+q.e*e+q.g*g+q.i*i+q.v*v+q.d*d+q.m*m+q.c*c+q.x*bn+p*cash+q.k*(g-w+db)
 cap16x79:H=16->65536<=y\/4*m<=4500+3*y
 cap32y79:H=32->18624<=y->256*m<=33826+129*y
 cap64a79:H=64->2560<=y->512*m<=18237+257*y
 cap64b79:H=64->8193<=y->y<=11904->128*m<=262144+33*y
def EdgeExtra80(x:ℕ→ℚ)(db dp fund:ℚ)(idx:ℕ):Prop:=
 ∃ h H y m:ℤ,∃ b t:ℕ,(b:ℚ)=db/\(t:ℚ)=dp/\EdgeLedger70 x h H y m b t fund /\
 (match idx with
  | 0=>(H=16)
  | 1=>(H=32/\y<=18560/\3*m<=17408+1*y)
  | 2=>(H=32/\18624<=y)
  | 3=>(H=64/\y<=2560)
  | 4=>(H=64/\2560<=y/\y<=9344/\20*m<=0+11*y)
  | 5=>(H=64/\9472<=y/\y<=11904/\25*m<=0+13*y)
  | 6=>(H=64/\12032<=y/\y<=14208/\255*m<=13056+128*y)
  | 7=>(H=64/\14336<=y)
  | 8=>(H=128/\256<=y/\y<=8192/\5*m<=400+2*y)
  | 9=>(H=128/\8448<=y)
  | 10=>(H=256/\512<=y/\y<=3584/\3*m<=0+1*y)
  | 11=>(H=256/\4096<=y)
  | 12=>(H=512/\1024<=y/\y<=3072/\8*m<=y-1016)
  | 13=>(H=512/\4096<=y)
  | 14=>(H=1024/\2048<=y/\y<=2048/\1*m<=1+0*y)
  | 15=>(1024<=H/\4096<=y)
  | _=>False)
def up6(x:ℕ→ℚ)(db dp fund:ℚ):Prop :=
 (EdgeExtra80 x db dp fund 0/\(EdgeHyp9x1228 x db dp fund/\EdgeHyp9x1352 x db dp fund/\107*db+87*dp<=20*(x 10/2)+67*uDegree x-87*yDegree x-53*qDegree x+103*(x 4+x 5)-103*x 6+36*(-4)+51*(((x 15-2*x 19)))+26*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)/\uBRK x db dp)) \/
 (EdgeExtra80 x db dp fund 1/\(34*db+34*dp<=34*(uDegree x)+(-29)*(yDegree x)+(-21)*(qDegree x)+(-48)*(x 6)+14*(-8)+31*(((17408+(x 15-2*x 19))/3))+11*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*(fund)/\5955*db+5243*dp<=712*(x 10/2)+4531*uDegree x+(-5237)*yDegree x+(-3066)*qDegree x+713*(x 4+x 5)+(-9999)*x 6-16360+712*((17408+yDegree x)/3)+1535*((x 18-x 19)/2+yDegree x/4)+357*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(250*db+246*dp<=4*(x 10/2)+242*uDegree x-235*yDegree x-152*qDegree x+289*(x 4+x 5)-300*x 6+102*(-8)+279*((17408+(yDegree x))/3)+76*((x 18-x 19)/2+yDegree x/4)+20*((6*(x 18-x 19)+yDegree x)/8)+5*fund/\((6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8))/\uBRL x db dp)))) \/
 (EdgeExtra80 x db dp fund 2/\(70*db+70*dp<=70*(uDegree x)+(-70)*(yDegree x)+(-44)*(qDegree x)+2*(x 4+x 5)+(-85)*(x 6)+31*(-8)+135*(((33826+129*(x 15-2*x 19))/256))+20*((x 18-x 19)/2+yDegree x/4)+7*((6*(x 18-x 19)+yDegree x)/8)+1*(fund)/\5882*db+5182*dp<=700*(x 10/2)+4482*uDegree x+(-5174)*yDegree x+(-3011)*qDegree x+701*(x 4+x 5)+(-9999)*x 6-16064+1*(yDegree x)+1507*((x 18-x 19)/2+yDegree x/4)+350*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(4086*db+4086*dp<=4086*uDegree x-4085*yDegree x-2407*qDegree x+3548*(x 4+x 5)-5000*x 6+1606*(-8)+1204*((x 18-x 19)/2+yDegree x/4)+251*((6*(x 18-x 19)+yDegree x)/8)+54*fund/\((6*db+5*dp<=(x 10/2)+4*uDegree x-yDegree x-3*qDegree x+4*(x 4+x 5)-7*x 6-16*(1)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\6*db+5*dp<=(x 10/2)+4*uDegree x-4*yDegree x-3*qDegree x+4*(x 4+x 5)-8*x 6-16*(1)+3*yDegree x+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\30*db+30*dp<=30*uDegree x-18*yDegree x-18*qDegree x+12*(x 4+x 5)-38*x 6-96*(1)+9*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund)/\uBRS x db dp)))) \/
 uBRT x db dp \/
 (EdgeExtra80 x db dp fund 4/\(216*db+216*dp<=216*(uDegree x)+(-216)*(yDegree x)+(-133)*(qDegree x)+2*(x 4+x 5)+(-268)*(x 6)+89*(-16)+434*(((18237+257*(x 15-2*x 19))/512))+66*((x 18-x 19)/2+yDegree x/4)+14*((6*(x 18-x 19)+yDegree x)/8)+3*(fund)/\15000*db+15000*dp<=15000*uDegree x-15000*yDegree x-9241*qDegree x+13021*(x 4+x 5)-18358*x 6+6161*(-16)+30000*(11*(yDegree x)/20)+4621*((x 18-x 19)/2+yDegree x/4)+742*((6*(x 18-x 19)+yDegree x)/8)+207*fund/\((6*db+5*dp<=(x 10/2)+4*uDegree x-3*qDegree x+(x 4+x 5)-9*x 6-32*(1)+2*(11*yDegree x/20)+2*((x 18-x 19)/2+yDegree x/4)+((6*(x 18-x 19)+yDegree x)/8)/\39*db+39*dp<=39*uDegree x-38*yDegree x-24*qDegree x-44*x 6-256*(1)+75*(11*yDegree x/20)+12*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+4*fund)/\uBRU x db dp))) \/
 (EdgeExtra80 x db dp fund 5/\(216*db+216*dp<=216*(uDegree x)+(-216)*(yDegree x)+(-133)*(qDegree x)+2*(x 4+x 5)+(-268)*(x 6)+89*(-16)+434*(((262144+33*(x 15-2*x 19))/128))+66*((x 18-x 19)/2+yDegree x/4)+14*((6*(x 18-x 19)+yDegree x)/8)+3*(fund)/\50444*db+50152*dp<=292*(x 10/2)+49860*uDegree x+(-50144)*yDegree x+(-30877)*qDegree x+45770*(x 4+x 5)+(-61055)*x 6-329360+100001*((4550+yDegree x)/3)+15440*((x 18-x 19)/2+yDegree x/4)+3751*((6*(x 18-x 19)+yDegree x)/8)+901*fund/\(5004*db+5003*dp<=1*(x 10/2)+5002*uDegree x+(-4999)*yDegree x+(-3079)*qDegree x+4509*(x 4+x 5)+(-6095)*x 6-32864+10001*(13*yDegree x/25)+1541*((x 18-x 19)/2+yDegree x/4)+377*((6*(x 18-x 19)+yDegree x)/8)+94*fund/\((39*db+39*dp<=39*uDegree x-36*yDegree x-24*qDegree x-47*x 6-256*(1)+73*(13*yDegree x/25)+12*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(13*(x 15-2*x 19)/25)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)/\45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*(13*(x 15-2*x 19)/25)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund/\uBRV x db dp))))) \/
 (42*db+38*dp<=4*(x 10/2)+34*(uDegree x)+(-38)*(yDegree x)+(-27)*(qDegree x)+48*(x 4+x 5)+(-48)*(x 6)+18*(-16)+24*(((4550+(x 15-2*x 19))/3))+14*((x 18-x 19)/2+yDegree x/4)+1*(fund)+4*(qDegree x-x 14+db)/\WideBill6x16 x db dp fund/\503137*db+501049*dp<=2088*(x 10/2)+498961*uDegree x+(-501043)*yDegree x+(-308566)*qDegree x+455142*(x 4+x 5)+(-610751)*x 6-3291376+1000001*((4550+yDegree x)/3)+154284*((x 18-x 19)/2+yDegree x/4)+37515*((6*(x 18-x 19)+yDegree x)/8)+9118*fund/\((50*db+50*dp<=50*uDegree x-50*yDegree x-30*qDegree x+17*(x 4+x 5)-61*x 6-320*(1)+40*((13056+128*yDegree x)/255)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((13056+128*(x 15-2*x 19))/255)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)/\45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+39*(x 4+x 5)-55*x 6+18*(-16)+38*((13056+128*(x 15-2*x 19))/255)+14*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund/\(uBRW x db dp/\25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-16)+21*((13056+128*yDegree x)/255)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))) \/
 (EdgeExtra80 x db dp fund 7/\(WideBill6x16 x db dp fund/\EdgeHyp9x873 x db dp fund/\EdgeWide64Price76 x db dp fund/\(8036*db+8018*dp<=18*(x 10/2)+8000*uDegree x+(-8010)*yDegree x+(-4853)*qDegree x+7283*(x 4+x 5)+(-9765)*x 6-51776+10001*((4550+yDegree x)/3)+2428*((x 18-x 19)/2+yDegree x/4)+592*((6*(x 18-x 19)+yDegree x)/8)+146*fund/\((107*db+107*dp<=107*uDegree x-107*yDegree x-63*qDegree x+66*(x 4+x 5)-129*x 6-672*(1)+32*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+2*fund)/\((22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*(((x 15-2*x 19)))+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)/\22*db+19*dp<=3*(x 10/2)+16*uDegree x-19*yDegree x-11*qDegree x+25*(x 4+x 5)-38*x 6+8*(-16)+7*((4550+yDegree x)/3)+5*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8))/\(uBRX x db dp/\56*db+56*dp<=56*uDegree x-56*yDegree x-33*qDegree x+51*(x 4+x 5)-68*x 6+22*(-16)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund)))))) \/
 (WideBill6x32 x db dp fund/\EdgeLow128Price76 x db dp fund/\(8231*db+8230*dp<=1*(x 10/2)+8229*uDegree x+(-8226)*yDegree x+(-4957)*qDegree x+8959*(x 4+x 5)+(-9999)*x 6-105760+10001*((400+2*yDegree x)/5)+2480*((x 18-x 19)/2+yDegree x/4)+577*((6*(x 18-x 19)+yDegree x)/8)+144*fund/\((56*db+55*dp<=(x 10/2)+54*uDegree x-51*yDegree x-33*qDegree x+44*(x 4+x 5)-67*x 6-704*(1)+47*((400+2*yDegree x)/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(55*db+55*dp<=55*uDegree x-55*yDegree x-33*qDegree x+55*(x 4+x 5)-55*x 6+22*(-32)+55*((400+2*(x 15-2*x 19))/5)+17*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+1*fund/\519*db+519*dp<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund/\(uBRY x db dp/\25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-32)+21*((400+2*yDegree x)/5)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund))))) \/
 (EdgeExtra80 x db dp fund 9/\(WideBill6x33 x db dp fund/\5663*db+5006*dp<=657*(x 10/2)+4349*uDegree x+(-4999)*yDegree x+(-2919)*qDegree x+658*(x 4+x 5)+(-9999)*x 6-62304+1*(yDegree x)+1461*((x 18-x 19)/2+yDegree x/4)+329*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(EdgeMid128Price76 x db dp fund/\(82344*db+82344*dp<=0*(x 10/2)+82344*uDegree x+(-82344)*yDegree x+(-48957)*qDegree x+97943*(x 4+x 5)+(-100000)*x 6-1044416+0*(yDegree x)+24479*((x 18-x 19)/2+yDegree x/4)+5692*((6*(x 18-x 19)+yDegree x)/8)+1423*fund/\(519*db+519*dp<=519*uDegree x-518*yDegree x-308*qDegree x+630*(x 4+x 5)-630*x 6+206*(-32)+154*((x 18-x 19)/2+yDegree x/4)+36*((6*(x 18-x 19)+yDegree x)/8)+9*fund/\(uBRZ x db dp/\125*db+125*dp<=125*uDegree x-125*yDegree x-74*qDegree x+114*(x 4+x 5)-152*x 6+50*(-32)+37*((x 18-x 19)/2+yDegree x/4)+8*((6*(x 18-x 19)+yDegree x)/8)+3*fund)))))) \/
 (EdgeExtra80 x db dp fund 10/\(102*db+94*dp<=8*(x 10/2)+86*(uDegree x)+(-89)*(yDegree x)+(-65)*(qDegree x)+73*(x 4+x 5)+(-116)*(x 6)+44*(-64)+108*(((x 15-2*x 19)/3))+32*((x 18-x 19)/2+yDegree x/4)+2*(fund)+8*(qDegree x-x 14+db)/\WideBill6x64 x db dp fund/\8217*db+8216*dp<=1*(x 10/2)+8215*uDegree x+(-8212)*yDegree x+(-4949)*qDegree x+7502*(x 4+x 5)+(-9999)*x 6-211200+10001*(yDegree x/3)+2476*((x 18-x 19)/2+yDegree x/4)+563*((6*(x 18-x 19)+yDegree x)/8)+141*fund/\((51*db+50*dp<=(x 10/2)+49*uDegree x-43*yDegree x-30*qDegree x+40*(x 4+x 5)-61*x 6-1280*(1)+26*(yDegree x/3)+15*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund/\6140*db+5424*dp<=716*(x 10/2)+4708*uDegree x-4708*yDegree x-3222*qDegree x+716*(x 4+x 5)-4708*x 6-137472*(1)+4708*(yDegree x/3)+1611*((x 18-x 19)/2+yDegree x/4)+358*((6*(x 18-x 19)+yDegree x)/8))/\(8*db+7*dp<=1*(x 10/2)+6*uDegree x-7*yDegree x-4*qDegree x+2*(x 4+x 5)-14*x 6+3*(-64)+13*((x 15-2*x 19)/3)+2*((x 18-x 19)/2+yDegree x/4)+1*((6*(x 18-x 19)+yDegree x)/8)/\1970*db+1970*dp<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund/\(uBRM x db dp/\70564*db+62376*dp<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8)))))) \/
 (WideBill6x64 x db dp fund/\11326*db+10006*dp<=1320*(x 10/2)+8686*uDegree x+(-9999)*yDegree x+(-5906)*qDegree x+1321*(x 4+x 5)+(-9999)*x 6-252032+1*(yDegree x)+2954*((x 18-x 19)/2+yDegree x/4)+661*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(EdgeHigh256Price76 x db dp fund/\((70564*db+62376*dp<=8188*(x 10/2)+54188*uDegree x-62376*yDegree x-36846*qDegree x+81699*(x 4+x 5)-124752*x 6-1572096*(1)+18423*((x 18-x 19)/2+yDegree x/4)+4094*((6*(x 18-x 19)+yDegree x)/8))/\(1970*db+1970*dp<=1970*uDegree x-1970*yDegree x-1179*qDegree x+1541*(x 4+x 5)-2400*x 6+786*(-64)+590*((x 18-x 19)/2+yDegree x/4)+134*((6*(x 18-x 19)+yDegree x)/8)+34*fund/\(uBRN x db dp/\62*db+62*dp<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-64)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))))) \/
 (EdgeExtra80 x db dp fund 12/\(154*db+142*dp<=12*(x 10/2)+130*(uDegree x)+(-54)*(yDegree x)+(-98)*(qDegree x)+108*(x 4+x 5)+(-192)*(x 6)+66*(-128)+20*((((x 15-2*x 19)-1016)/8))+48*((x 18-x 19)/2+yDegree x/4)+3*(fund)+12*(qDegree x-x 14+db)/\WideBill6x64 x db dp fund/\EdgeHyp9x1079 x db dp fund/\81567*db+81566*dp<=1*(x 10/2)+81565*uDegree x+(-81559)*yDegree x+(-49048)*qDegree x+100002*(x 4+x 5)+(-99013)*x 6-4185472+100001*((yDegree x-1016)/8)+24526*((x 18-x 19)/2+yDegree x/4)+5512*((6*(x 18-x 19)+yDegree x)/8)+1378*fund/\(8160*db+8159*dp<=1*(x 10/2)+8158*uDegree x+(-8155)*yDegree x+(-4904)*qDegree x+10002*(x 4+x 5)+(-9900)*x 6-418560+10001*((yDegree x-1016)/8)+2453*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund/\((45*db+45*dp<=45*uDegree x-36*yDegree x-27*qDegree x+18*(x 4+x 5)-55*x 6-2304*(1)+9*((yDegree x-1016)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(45*db+45*dp<=45*uDegree x-45*yDegree x-27*qDegree x+55*(x 4+x 5)-55*x 6+18*(-128)+55*((x 15-2*x 19)/8)+14*((x 18-x 19)/2+yDegree x/4)+3*((6*(x 18-x 19)+yDegree x)/8)+1*fund/\(uBRO x db dp/\25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-128)+21*(yDegree x/8-127)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))))) \/
 (WideBill6x64 x db dp fund/\821300*db+821299*dp<=1*(x 10/2)+821298*uDegree x+(-821295)*yDegree x+(-492226)*qDegree x+749856*(x 4+x 5)+(-999999)*x 6-42003456+1*(yDegree x)+246115*((x 18-x 19)/2+yDegree x/4)+55305*((6*(x 18-x 19)+yDegree x)/8)+13826*fund/\((50*db+50*dp<=50*uDegree x-30*yDegree x-30*qDegree x+20*(x 4+x 5)-56*x 6-2560*(1)+15*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(uBRP x db dp/\62*db+62*dp<=62*uDegree x-62*yDegree x-37*qDegree x+57*(x 4+x 5)-76*x 6+25*(-128)+19*((x 18-x 19)/2+yDegree x/4)+4*((6*(x 18-x 19)+yDegree x)/8)+2*fund))) \/
 (EdgeExtra80 x db dp fund 14/\(WideBill6x64 x db dp fund/\EdgeHyp9x1160 x db dp fund/\500007*db+500006*dp<=1*(x 10/2)+500005*uDegree x+(-499999)*yDegree x+(-300501)*qDegree x+456491*(x 4+x 5)+(-608794)*x 6-51285760+1000001*(1)+150252*((x 18-x 19)/2+yDegree x/4)+33576*((6*(x 18-x 19)+yDegree x)/8)+8394*fund/\(5664*db+5003*dp<=661*(x 10/2)+4342*uDegree x+(-4999)*yDegree x+(-2971)*qDegree x+6551*(x 4+x 5)+(-9999)*x 6-507136+10001*1+1487*((x 18-x 19)/2+yDegree x/4)+331*((6*(x 18-x 19)+yDegree x)/8)+0*fund/\(8225*db+8224*dp<=1*(x 10/2)+8223*uDegree x+(-8220)*yDegree x+(-4932)*qDegree x+8339*(x 4+x 5)+(-9999)*x 6-841728+10001*1+2468*((x 18-x 19)/2+yDegree x/4)+552*((6*(x 18-x 19)+yDegree x)/8)+138*fund/\((35*db+35*dp<=35*uDegree x-33*yDegree x-21*qDegree x-43*x 6-3584*(1)+26*(1)+11*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+fund)/\(uBRQ x db dp/\25*db+25*dp<=25*uDegree x-25*yDegree x-15*qDegree x+23*(x 4+x 5)-30*x 6+10*(-256)+21*(1)+8*((x 18-x 19)/2+yDegree x/4)+2*((6*(x 18-x 19)+yDegree x)/8)+1*fund)))))) \/
 (EdgeExtra80 x db dp fund 15/\(EdgeHyp9x1200 x db dp fund/\821298*db+821297*dp<=1*(x 10/2)+821296*uDegree x+(-821293)*yDegree x+(-492088)*qDegree x+749795*(x 4+x 5)+(-999999)*x 6-84004864+1*(yDegree x)+246109*((x 18-x 19)/2+yDegree x/4)+54996*((6*(x 18-x 19)+yDegree x)/8)+13749*fund/\(176*db+176*dp<=176*uDegree x-175*yDegree x-105*qDegree x+213*(x 4+x 5)-213*x 6+70*(-256)+53*((x 18-x 19)/2+yDegree x/4)+12*((6*(x 18-x 19)+yDegree x)/8)+3*fund/\uBRR x db dp)))
end ProximityPrize.SubmissionBinaryLower.T60
