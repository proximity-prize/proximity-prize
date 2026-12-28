import ProximityPrize.SubmissionBinaryLower.CapsBilling65
set_option Elab.async false
set_option linter.all false
section ProofsAuxCaps70
namespace ProximityPrize.SubmissionBinaryLower.ube
def kYR (y j:ℚ):Prop:=
 (y<=4700/\j<=y)\/
 (4700<=y/\960*j<=2097152+463*y)\/
 (5200<=y/\832*j<=2097152+397*y)\/
 (6500<=y/\704*j<=2097152+331*y)\/
 (8300<=y/\576*j<=2097152+265*y)\/
 (10900<=y/\448*j<=2097152+199*y)\/15232<=y
def u7d (degR zDen degK degU degY nLow nOne nThree:ℚ):Prop:=
 (32255<=degY/\0<=7115904*(nLow-nOne)+3557952*nOne-3368640*nThree+1495120*(degK/2)+1288880*degU-2784000*degY
  -463920*(524288+zDen-degR)+145859*(zDen+degY/4)-1092444*(524288+zDen)+571187*zDen
  +111186*(-16)+103096*(2*zDen+degY/4)+28201*(6*zDen+3*degY/2))\/
 (∃ joint:ℚ,joint<=degY/\320*joint<=2097152+133*degY/\kYR degY joint/\0<=1308672*(nLow-nOne)+654336*nOne-619520*nThree+228152*(degK/2)+283848*degU-512000*degY
  -21704*(524288+zDen-degR)+116395*(zDen+degY/4)-287328*(524288+zDen)+67387*zDen
  +20448*(-16)+1556*(2*zDen+degY/4)+16739*(6*zDen+3*degY/2)+369664*joint/\
  0<=0x21998d025d22f3d80*(nLow-nOne)+0x10cc775f498322300*nOne-0xfff3244c95b38e00*nThree+0x5b70492bece24860*(degK/2)+0x77b3e6a161d7d7a0*degU-0xb1eaea72e7306a40*degY-0x732744ba7542ee0*(524288+zDen-degR)+0x32f38e9b26ff005d*(zDen+degY/4)+0x7c17217a99f36100*joint-0x786103530e18a78c*(524288+zDen)+0x1d1d760f83ff6dec*zDen+0x842284920869772*(-16)+0x7475d83e0ffdb7b*(6*zDen+3*degY/2))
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
def bF (x:ℕ->ℚ) (z db dp dt cash:ℚ):Prop:=
 xKB x=1024/\
 169*db+106*dp<=53*(x 10/2)+53*x_C x-106*xKB x-10*(x_B x-x 14)-53*x_B x+
  63*(x 4+x 5)-212*x 6-3392+142*1/\
 166*db+104*dp<=52*(x 10/2)+52*x_C x-104*xKB x-10*(x_B x-x 14)-52*x_B x+
  92*(x 4+x 5)-208*x 6-3328+320*1+cash
def bG (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 64<=xKB x/\
 76*db+47*dp<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+2*((xKB x))/\
 99*db+62*dp<=31*(x 10/2)+31*x_C x-14*xKB x-6*(x_B x-x 14)-31*x_B x+63*(x 4+x 5)-75*x 6+31*(-4)/\
 76*db+47*dp<=24*(x 10/2)+23*x_C x-14*xKB x-5*(x_B x-x 14)-23*x_B x+50*(x 4+x 5)-64*x 6+23*(-4)+x_B x/16
def bI (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 256<=xKB x/\
 83*db+52*dp<=26*(x 10/2)+26*x_C x-52*xKB x-5*(x_B x-x 14)-26*x_B x+47*(x 4+x 5)-79*x 6+26*(-16)+57*(((xKB x)+44)/2)/\
 182*db+114*dp<=57*(x 10/2)+57*x_C x-114*xKB x-11*(x_B x-x 14)-57*x_B x+129*(x 4+x 5)-138*x 6+57*(-16)+99*((xKB x+44)/2)
def bJ (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 512<=xKB x/\
 67*db+42*dp<=21*(x 10/2)+21*x_C x-42*xKB x-4*(x_B x-x 14)-21*x_B x+28*(x 4+x 5)-58*x 6+21*(-32)+48*((xKB x)/3)/\
 265*db+166*dp<=83*(x 10/2)+83*x_C x-166*xKB x-16*(x_B x-x 14)-83*x_B x+99*(x 4+x 5)-202*x 6+83*(-32)+233*(xKB x/3)
def bK (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 2048<=xKB x/\
 51*db+32*dp<=16*(x 10/2)+16*x_C x-32*xKB x-3*(x_B x-x 14)-16*x_B x+32*(x 4+x 5)-45*x 6+16*(-64)+38*((xKB x)/4)/\
 1470*db+922*dp<=461*(x 10/2)+461*x_C x-922*xKB x-87*(x_B x-x 14)-461*x_B x+1185*(x 4+x 5)-1207*x 6+461*(-64)+659*(xKB x/4)
def bL (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 2048<=xKB x/\
 51*db+32*dp<=16*(x 10/2)+16*x_C x-32*xKB x-3*(x_B x-x 14)-16*x_B x+40*(x 4+x 5)-64*x 6+16*(-128)+15*(1)/\
 41*db+26*dp<=13*(x 10/2)+13*x_C x-26*xKB x-2*(x_B x-x 14)-13*x_B x+15*(x 4+x 5)-31*x 6+13*(-128)+37*(1)/\
 22322*db+14000*dp<=7000*(x 10/2)+7000*x_C x-14000*xKB x-1322*(x_B x-x 14)-7000*x_B x+12008*(x 4+x 5)-17061*x 6+7000*(-128)+19678*(1)
def bM (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 4096<=xKB x/\
 35*db+22*dp<=11*(x 10/2)+11*x_C x-19*xKB x-2*(x_B x-x 14)-11*x_B x+25*(x 4+x 5)-30*x 6+11*(-16)/\
 35*db+22*dp<=11*(x 10/2)+11*x_C x-22*xKB x-2*(x_B x-x 14)-11*x_B x+23*(x 4+x 5)-28*x 6+11*(-16)/\
 484*db+304*dp<=152*(x 10/2)+152*x_C x-304*xKB x-28*(x_B x-x 14)-152*x_B x+390*(x 4+x 5)-368*x 6+152*(-16)
def bO (x:ℕ->ℚ) (db dp:ℚ):Prop:=
 32<=xKB x/\
 0<=7*(x 10/2)+8*x_C x-4*xKB x-2*(x_B x-x 14)-7*x_B x+20*(x 4+x 5)-1*x 5-19*x 6-14/\
 64*db+40*dp<=20*(x 10/2)+20*x_C x+(-9)*xKB x+(-4)*(x_B x-x 14)+(-20)*x_B x+41*(x 4+x 5)+(-63)*x 6-40
def uwU (x:ℕ->ℚ) (z db dp dt cash:ℚ):Prop:=
 (528525*db+528525*dp<=94395*(x 10/2)+434130*x_C x-434130*xKB x+94395*(x_B x-x 14)-434130*x_B x+434130*(x 4+x 5)+434130*x 6-27784320*(1)+339735*(1)+48986*cash/\(14*db+13*dp<=3*(x 10/2)+10*x_C x+2*(x_B x-x 14)-10*x_B x+14*(x 4+x 5)-640*(1)+cash/\(bF x z db dp dt cash/\46*db+33*dp<=13*(x 10/2)+20*x_C x-33*xKB x-20*x_B x+50*(x 4+x 5)-36*x 6+20*(-64)+2*cash)))\/
 (41*db+26*dp<=13*(x 10/2)+13*x_C x+15*xKB x-2*(x_B x-x 14)-13*x_B x+28*(x 4+x 5)-50*x 6-52*(1)/\45*db+28*dp<=14*(x 10/2)+14*x_C x-15*xKB x-3*(x_B x-x 14)-13*x_B x+17*(x 4+x 5)-56*x 6-56*(1)/\(bG x db dp/\((16*db+10*dp<=5*(x 10/2)+5*x_C x+2*xKB x-(x_B x-x 14)-5*x_B x+12*(x 4+x 5)-20*x 6-20*(1)/\43600542555024*db+27250339096890*dp<=0xc645b64149d*(x 10/2)+0xc645b64149d*x_C x-0xd29c4610f58*xKB x-2725033909689*(x_B x-x 14)-0xbd365b61be9*x_B x+35137115693750*(x 4+x 5)-54500678193780*x 6-54500678193780*(1)/\375869*db+303947*dp<=93966*(x 10/2)+209981*x_C x-107117*xKB x+22044*(x_B x-x 14)-209970*x_B x+1000003*(x 4+x 5)-428833*x 6-839880*(1)+44541*cash+464046*dp/\(16*db+10*dp<=5*(x 10/2)+5*x_C x-6*xKB x-(x_B x-x 14)-5*x_B x+14*(x 4+x 5)-2*x 6-20*(1)+cash/\96*db+60*dp<=30*(x 10/2)+30*x_C x-13*xKB x-6*(x_B x-x 14)-30*x_B x+62*(x 4+x 5)-73*x 6+30*(-4)))\/(67*db+42*dp<=21*(x 10/2)+21*x_C x+17*xKB x-4*(x_B x-x 14)-21*x_B x+42*(x 4+x 5)-84*x 6-168*(1)/\43600542555024*db+27250339096890*dp<=0xc645b64149d*(x 10/2)+0xc645b64149d*x_C x-0xd29c4610f58*xKB x-2725033909689*(x_B x-x 14)-0xbd365b61be9*x_B x+35137115693750*(x 4+x 5)-54500678193780*x 6-0x6322db20a4e8*(1)/\196058*db+196051*dp<=35516*(x 10/2)+160535*x_C x+2701*xKB x+35509*(x_B x-x 14)-160509*x_B x+1000003*(x 4+x 5)-176027*x 6-1284072*(1)+33337*cash/\441*db+285*dp<=135*(x 10/2)+150*x_C x-75*xKB x-21*(x_B x-x 14)-150*x_B x+276*(x 4+x 5)-350*x 6+150*(-4)+4*cash))))\/
 (2584*db+2584*dp<=459*(x 10/2)+2125*x_C x-408*xKB x+459*(x_B x-x 14)-2125*x_B x+2992*(x 4+x 5)-2992*x 6-34000*(1)+2992*((xKB x+44)/2)+464*cash/\(16*db+16*dp<=3*(x 10/2)+13*x_C x+3*(x_B x-x 14)-13*x_B x+58*(x 4+x 5)-208*(1)+2*cash/\(bI x db dp/\(62*db+40*dp<=19*(x 10/2)+21*x_C x-40*xKB x-3*(x_B x-x 14)-21*x_B x+38*(x 4+x 5)-49*x 6+21*(-16)+46*((xKB x+44)/2)+1*cash))))\/
 (13748710*db+8654670*dp<=4327335*(x 10/2)+4327335*x_C x-8654670*xKB x-766705*(x_B x-x 14)-4327335*x_B x+11231424*(x 4+x 5)-17309340*x 6-138474720*(1)+12215300*(xKB x/3)/\27600046*db+17373942*dp<=8686971*(x 10/2)+8686971*x_C x-17373942*xKB x-1539133*(x_B x-x 14)-8686971*x_B x+22002864*(x 4+x 5)-34747884*x 6-277983072*(1)+24521780*(xKB x/3)/\(bJ x db dp/\(39*db+39*dp<=7*(x 10/2)+32*x_C x-29*xKB x+7*(x_B x-x 14)-32*x_B x+52*(x 4+x 5)-52*x 6+32*(-32)+52*(xKB x/3)+5*cash)))\/
 (528525*db+528525*dp<=94395*(x 10/2)+434130*x_C x-434130*xKB x+94395*(x_B x-x 14)-434130*x_B x+434130*(x 4+x 5)-434130*x 6-27784320*(1)+339735*(xKB x/4)+48986*cash/\(16*db+16*dp<=3*(x 10/2)+13*x_C x+3*(x_B x-x 14)-13*x_B x+13*(x 4+x 5)-14*x 6-832*(1)+5*(xKB x/4)+4*cash/\(bK x db dp/\(78*db+53*dp<=23*(x 10/2)+30*x_C x-53*xKB x-2*(x_B x-x 14)-30*x_B x+64*(x 4+x 5)-43*x 6+30*(-64)+77*(xKB x/4)+1*cash))))\/
 (bL x db dp/\46*db+33*dp<=13*(x 10/2)+20*x_C x-33*xKB x-20*x_B x+50*(x 4+x 5)-36*x 6+20*(-128)+2*cash)\/
 (101*db+64*dp<=32*(x 10/2)+32*x_C x-64*xKB x-5*(x_B x-x 14)-32*x_B x+37*(x 4+x 5)-128*x 6-512*(1)/\342693*db+217152*dp<=108576*(x 10/2)+108576*x_C x-217152*xKB x-16965*(x_B x-x 14)-108576*x_B x+280000*(x 4+x 5)-434304*x 6-1737216*(1)/\(22*db+14*dp<=7*(x 10/2)+7*x_C x-7*xKB x-(x_B x-x 14)-7*x_B x+8*(x 4+x 5)-28*x 6-112*(1)/\22*db+14*dp<=7*(x 10/2)+7*x_C x-6*xKB x-(x_B x-x 14)-7*x_B x+8*(x 4+x 5)-28*x 6-112*(1)/\(bM x db dp/\46*db+33*dp<=13*(x 10/2)+20*x_C x-33*xKB x-20*x_B x+50*(x 4+x 5)-36*x 6+20*(-16)+2*cash)))\/
 (1504344*db+1067109*dp<=424246*(x 10/2)+642863*x_C x-318178*xKB x-12989*(x_B x-x 14)-642854*x_B x+1000003*(x 4+x 5)-999997*x 6-1285708*(1)+72875*cash+437233*dp/\bO x db dp)
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsLLBill69
section ProofsOrderBills69
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
inductive Bill (x:ℕ->ℚ) (z:ℚ):Prop where
 | sm0 (row:0<=613*x_C x-512*xKB x-700*(x_B x-x 14)+44*(x 8-z)+788*((x 18-x 19)/2+xKB x/4)+1000*(x 4+x 5)+184*x 5-1000*x 6+300*x 9):Bill x z
 | sm1 (row:0<=154*(x 10/2)+491*x_C x-237*xKB x-418*(x_B x-x 14)+54*(x 8-z)+191*((x 18-x 19)/2+xKB x/4)+1000*(x 4+x 5)-154*x 5-783*x 6+21*x 8):Bill x z
 | sp (row:0<=43*(x 10/2)+42*x_C x-18*xKB x-56*(x_B x-x 14)+27*((x 18-x 19)/2+xKB x/4)+100*(x 4+x 5)-86*x 6+8*(x 8-z)):Bill x z
 | uAE6 (cap74:((0<=12*(x 10/2)+3*x_C x-xKB x-6*(x_B x-x 14)-3*x_B x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+xKB x/4))\/(0<=8*(x 10/2)+5*x_C x-3*xKB x-4*(x_B x-x 14)-4*x_B x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+6*((8*((x 18-x 19)/2)+xKB x)/16))\/(0<=6*(x 10/2)+5*x_C x-3*xKB x-5*(x_B x-x 14)-2*x_B x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+2*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=xKB x) (e0:120000<=xKB x) (row:0<=24*(x 10/2)+6*x_C x-6*xKB x-14*(x_B x-x 14)-4*x_B x+56*(x 4+x 5)-15*x 5-39*x 6+3*(x 8-z)+4*(((x 18-x 19)/2)+xKB x/4)+2*x 9):Bill x z
 | uAE5 (cap74:((0<=12*(x 10/2)+3*x_C x-xKB x-6*(x_B x-x 14)-3*x_B x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+xKB x/4))\/(0<=8*(x 10/2)+5*x_C x-3*xKB x-4*(x_B x-x 14)-4*x_B x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+6*((8*((x 18-x 19)/2)+xKB x)/16))\/(0<=6*(x 10/2)+5*x_C x-3*xKB x-5*(x_B x-x 14)-2*x_B x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+2*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=xKB x) (e0:xKB x<=120000) (row:0<=6*(x 10/2)+3*x_C x+1*xKB x-4*(x_B x-x 14)-2*x_B x+12*(x 4+x 5)-2*x 5-11*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+xKB x/4)):Bill x z
 | uAE4 (cap74:((0<=12*(x 10/2)+3*x_C x-xKB x-6*(x_B x-x 14)-3*x_B x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+xKB x/4))\/(0<=8*(x 10/2)+5*x_C x-3*xKB x-4*(x_B x-x 14)-4*x_B x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+6*((8*((x 18-x 19)/2)+xKB x)/16))\/((0<=6*(x 10/2)+5*x_C x-3*xKB x-5*(x_B x-x 14)-2*x_B x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+2*0+x 9)/\(0<=7*(x 10/2)+4*x_C x+xKB x-3*(x_B x-x 14)-4*x_B x+16*(x 4+x 5)-2*x 5-13*x 6+x 8-z+3*0+(((x 18-x 19)/2)+xKB x/4)+0)))) (ht:4*((x 18-x 19)/2)+8<=xKB x) (e0:59*xKB x<=4194400+52*((x 18-x 19)/2)) (row:0<=6*(x 10/2)+3*x_C x+1*xKB x-2*(x_B x-x 14)-4*x_B x+12*(x 4+x 5)-1*x 5-11*x 6+1*(x 8-z)+1*(((x 18-x 19)/2)+xKB x/4)+2*((2097152+8*((x 18-x 19)/2)+17*xKB x)/48)):Bill x z
 | uAE3 (cap74:((0<=8*(x 10/2)+6*x_C x-2*xKB x-4*(x_B x-x 14)-6*x_B x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+xKB x/4)+8*((2097152+130*xKB x+12*((x 18-x 19)/2))/240))\/(0<=41*(x 10/2)+41*x_C x-82*xKB x-11*(x_B x-x 14)-41*x_B x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+xKB x/4)+85*((x 18-x 19)/2)+97*((2097152+130*xKB x+12*((x 18-x 19)/2))/240))\/(0<=19*(x 10/2)+21*x_C x-7*xKB x-17*(x_B x-x 14)-9*x_B x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+xKB x/4)+3*((8*((x 18-x 19)/2)+xKB x)/16)+6*((2097152+130*xKB x+12*((x 18-x 19)/2))/240)+6*0+x 9))) (ht:4*((x 18-x 19)/2)+8<=xKB x) (e0:xKB x<=120000) (row:0<=22*(x 10/2)+11*x_C x-9*xKB x-14*(x_B x-x 14)-8*x_B x+56*(x 4+x 5)-11*x 5-44*x 6+4*(x 8-z)+7*(((x 18-x 19)/2)+xKB x/4)+11*((2097152+130*xKB x+12*((x 18-x 19)/2))/240)+3*x 9):Bill x z
 | f3log73 (row:0<=159500*(x 4+x 5)-154033*(x 6)+45750*(x 10/2)+77950*(x_C x)-32200*(xKB x)-31350*(x_B x-x 14)-45750*(x_B x)+4250*((x 18-x 19)/2+xKB x/4)+3600*(x 9)):Bill x z
 | f3flat73 (row:0<=1485036*(x 4+x 5)-1406020*(x 6)+374585*(x 10/2)+846610*(x_C x)-353635*(xKB x)-334454*(x_B x-x 14)-374585*(x_B x)+55774*((x 18-x 19)/2+xKB x/4)-59195*(x 9)+4766*(x 16-(x 17-x 19)/2-1)):Bill x z
 | f3zero73 (row:0<=92000*(x 4+x 5)-108053*(x 6)+30000*(x 10/2)+59300*(x_C x)-29300*(xKB x)-3400*(x_B x-x 14)-55225*(x_B x)+2000*((x 18-x 19)/2+xKB x/4)):Bill x z
 | uACq (row:0<=46176*(x 4+x 5)-48400*(x 6)+7900*(x 10/2)+32100*(x_C x)-14381*(xKB x)-6676*(x_B x-x 14)-17719*(x_B x)):Bill x z
 | uACp (row:0<=5831375680*(x 4+x 5)-5620137451*(x 6)+2617931920*(x 10/2)+1993901250*(x_C x)-700403130*(xKB x)-1517298430*(x_B x-x 14)-1272229840*(x_B x)+357210430*(x 8)-357210430*(z)+331108450*((x 18-x 19)/2+xKB x/4)):Bill x z
 | uAQI (row:0<=55100*(x 4+x 5)-54813*(x 6)+24900*(x 10/2)+20400*(x_C x)-9100*(xKB x)-4400*(x_B x-x 14)-23200*(x_B x)):Bill x z
 | uAQJ (row:0<=18302038941*(x 4+x 5)-9437893904*(x 5)-15299719616*(x 6)+4718946952*(x 10/2)+8136035797*(x_C x)-3417088845*(xKB x)-3172846107*(x_B x-x 14)-4718946952*(x_B x)+241933251*(x 8)-241933251*(z)+569129893*((x 18-x 19)/2+xKB x/4)):Bill x z
 | uAQK (cap74:((0<=285*(x 10/2)+441*x_C x-186*xKB x-153*(x_B x-x 14)-285*x_B x+900*(x 4+x 5)+24*x 5-882*x 6+3*x 8-3*z+255*0+10*(((x 18-x 19)/2)+xKB x/4)+30*((x 18-x 19)/2)+30*0))) (row:0<=88552400*(x 4+x 5)-99711623*(x 6)+32565225*(x 10/2)+49841075*(x_C x)-20724950*(xKB x)-17857075*(x_B x-x 14)-31702950*(x_B x)+1074725*((x 18-x 19)/2+xKB x/4)):Bill x z
 | hPayNon73 (cap75:(0<=13*(x 10/2)+12*x_C x-5*xKB x-4*(x_B x-x 14)-13*x_B x+39*(x 4+x 5)+7*x 5-33*x 6+3*x 8-3*z+13*0+7*((x 18-x 19)/2)+3*x 9)) (row:0<=2022304*(x 4+x 5)-605536*(x 5)-1788864*(x 6)+692976*(x 10/2)+626336*(x_C x)-251536*(xKB x)-246528*(x_B x-x 14)-643743*(x_B x)+159088*(x 9)):Bill x z
 | hPayNo73 (row:0<=800*(x 4+x 5)-1452*(x 6)+400*(x 10/2)+800*(x_C x)-400*(xKB x)-775*(x_B x)):Bill x z
 | hPayYes73 (row:0<=29200*(x 4+x 5)-36542*(x 6)+16200*(x 10/2)+16200*(x_C x)-7400*(xKB x)-2800*(x_B x-x 14)-15425*(x_B x)-2200*(x 9)):Bill x z
 | z5PayYes73 (row:0<=1294*(x 4+x 5)-1452*(x 6)+363*(x 10/2)+888*(x_C x)-443*(xKB x)-4*(x_B x-x 14)-726*(x_B x)-41*(x 9)):Bill x z
 | uAQG (cap74:((0<=12*(x 10/2)+4*x_C x-16*xKB x-4*(x_B x-x 14)-6*x_B x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+19*xKB x/\0<=12*(x 10/2)+4*x_C x-16*xKB x-4*(x_B x-x 14)-6*x_B x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+19*((2097152+33*xKB x+12*((x 18-x 19)/2))/96)))) (row:0<=2177315864*(x 10/2)+640701636*x_C x-545243405*xKB x-768307114*(x_B x-x 14)-961052454*x_B x+7135220310*(x 4+x 5)-4317202810*x 5-3342168755*x 6+480526227*((x 18-x 19)/2+xKB x/4)+814183704*((2097152+33*xKB x+12*((x 18-x 19)/2))/96)):Bill x z
 | uAQF (cap74:(30*2097152<=991*xKB x+4*((x 18-x 19)/2)/\(64512<=xKB x\/8000<=(x 18-x 19)/2)/\(x 10+6<=2*x 1\/2*x 1<=x 10+4))) (nn20:0<=x 20) (row:0<=307*(x 10/2)+78*x_C x-255*xKB x-143*(x_B x-x 14)-60*x_B x+770*(x 4+x 5)-292*x 5-450*x 6+2*(x 8-z)+30*((x 18-x 19)/2+xKB x/4)+4*x 20):Bill x z
 | u3lo63 (cap74:((0<=100*(x 10/2)+75*x_C x-52*xKB x-50*(x_B x-x 14)-58*x_B x+292*(x 4+x 5)-71*x 5-208*x 6+31*0+16*(((x 18-x 19)/2)+xKB x/4)+56*((8*((x 18-x 19)/2)+xKB x)/32)+61*xKB x+12*0/\0<=100*(x 10/2)+75*x_C x-52*xKB x-50*(x_B x-x 14)-58*x_B x+292*(x 4+x 5)-71*x 5-208*x 6+31*0+16*(((x 18-x 19)/2)+xKB x/4)+56*((8*((x 18-x 19)/2)+xKB x)/32)+61*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+12*0)\/(0<=15*(x 10/2)+21*x_C x-6*xKB x-7*(x_B x-x 14)-15*x_B x+50*(x 4+x 5)-22*x 5-44*x 6+x 8-z+6*0+2*(((x 18-x 19)/2)+xKB x/4)+24*((8*((x 18-x 19)/2)+xKB x)/32)/\0<=15*(x 10/2)+21*x_C x-6*xKB x-7*(x_B x-x 14)-15*x_B x+50*(x 4+x 5)-22*x 5-44*x 6+x 8-z+6*0+2*(((x 18-x 19)/2)+xKB x/4)+24*((8*((x 18-x 19)/2)+xKB x)/32)))) (j8:ℚ) (fee:96*j8<=2097152+33*xKB x+8*((x 18-x 19)/2)) (directFee:j8<=xKB x) (cover:xKB x<=30000\/38000<=xKB x\/4000<=(x 18-x 19)/2\/5*j8<=71536+2*xKB x) (row:0<=3250*(x 10/2)+2750*x_C x-6000*xKB x-1750*(x_B x-x 14)-2000*x_B x+9884*(x 4+x 5)-2288*x 5-7116*x 6+7116*j8+625*((x 18-x 19)/2+xKB x/4)+2000*((x 18-x 19+xKB x/4)/8)):Bill x z
 | u3hi63 (cap75:((0<=7*(x 10/2)+4*x_C x-7*xKB x-2*(x_B x-x 14)-4*x_B x+17*(x 4+x 5)-2*x 5-14*x 6+2*x 8-2*z+2*0+2*((x 18-x 19)/2)+4*0)\/(0<=16*(x 10/2)+14*x_C x-18*xKB x-5*(x_B x-x 14)-12*x_B x+45*(x 4+x 5)-21*x 5-36*x 6+6*0+16*((8*((x 18-x 19)/2)+xKB x)/32)+2*xKB x))) (high:59920<=xKB x) (row:0<=2098*(x 10/2)+1902*x_C x-4000*xKB x-926*(x_B x-x 14)-1123*x_B x+6344*(x 4+x 5)-1384*x 5-4680*x 6+1560*((x 18-x 19+xKB x/4)/8)):Bill x z
 | e8lo63 (cap74:((0<=14*(x 10/2)+4*x_C x-4*xKB x-10*(x_B x-x 14)-x_B x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+2*xKB x)\/(59920<=xKB x/\(0<=15*(x 10/2)+6*x_C x-21*xKB x-7*(x_B x-x 14)-4*x_B x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+xKB x/4)+((x 18-x 19)/2)+2*xKB x+4*x 20))\/(xKB x<=59920/\((0<=4*(x 10/2)+8*x_C x-6*xKB x-5*(x_B x-x 14)-x_B x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+xKB x/4)+6*xKB x-3*x 9)\/((0<=31262*(x 10/2)+16234*x_C x-15905*xKB x-23567*(x_B x-x 14)-6077*x_B x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+11640*xKB x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*x_C x-15905*xKB x-23567*(x_B x-x 14)-6077*x_B x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9)/\(0<=14*(x 10/2)+6*x_C x-11*xKB x-13*(x_B x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+xKB x/4)+18*xKB x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*x_C x-11*xKB x-13*(x_B x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+xKB x/4)+18*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25))/\((0<=2483*(x 10/2)+1275*x_C x-339*xKB x-1889*(x_B x-x 14)-465*x_B x+10000*(x 4+x 5)-4995*x 5-4950*x 6+254*x 8-254*z+465*0+578*(((x 18-x 19)/2)+xKB x/4)+769*x 20+212*x 22+444*x 24+68*x 25+140*x 9/\0<=2483*(x 10/2)+1275*x_C x-339*xKB x-1889*(x_B x-x 14)-465*x_B x+10000*(x 4+x 5)-4995*x 5-4950*x 6+254*x 8-254*z+465*0+578*(((x 18-x 19)/2)+xKB x/4)+769*x 20+212*x 22+444*x 24+68*x 25+140*x 9)/\(0<=6*(x 10/2)+2*x_C x-2*xKB x-5*(x_B x-x 14)+20*(x 4+x 5)-10*x 5-11*x 6+2*x 8-2*z+2*(((x 18-x 19)/2)+xKB x/4)+xKB x+7*x 20+17*x 24+x 25/\0<=6*(x 10/2)+2*x_C x-2*xKB x-5*(x_B x-x 14)+20*(x 4+x 5)-10*x 5-11*x 6+2*x 8-2*z+2*(((x 18-x 19)/2)+xKB x/4)+((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+7*x 20+17*x 24+x 25)/\(0<=21*(x 10/2)+7*x_C x-3*xKB x-18*(x_B x-x 14)+80*(x 4+x 5)-43*x 5-20*x 6+3*x 8-3*z+7*(((x 18-x 19)/2)+xKB x/4)+23*x 20+17*x 22+x 9/\0<=21*(x 10/2)+7*x_C x-3*xKB x-18*(x_B x-x 14)+80*(x 4+x 5)-43*x 5-20*x 6+3*x 8-3*z+7*(((x 18-x 19)/2)+xKB x/4)+23*x 20+17*x 22+x 9)/\(0<=3*(x 10/2)+2*x_C x+xKB x-3*(x_B x-x 14)+6*(x 4+x 5)-2*x 5-8*x 6+(((x 18-x 19)/2)+xKB x/4)+2*x 22/\0<=3*(x 10/2)+2*x_C x+xKB x-3*(x_B x-x 14)+6*(x 4+x 5)-2*x 5-8*x 6+(((x 18-x 19)/2)+xKB x/4)+2*x 22)))))) (row0:0<=29*(x 10/2)+15*x_C x-4*xKB x-19*(x_B x-x 14)-7*x_B x+48*(x 4+x 5)+2*x 5-53*x 6+4*(x 8-z)+5*(((x 18-x 19)/2)+xKB x/4)) (row1:0<=10*(x 10/2)+3*x_C x-1*xKB x-8*(x_B x-x 14)+26*(x 4+x 5)-10*x 5-10*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+xKB x/4)+10*x 20+8*x 22) (row2:0<=17*(x 10/2)+10*x_C x-3*xKB x-12*(x_B x-x 14)-4*x_B x+31*(x 4+x 5)-34*x 6+1*(x 8-z)+3*(((x 18-x 19)/2)+xKB x/4)+2*x 22+6*x 24+1*x 25) (row3:0<=9*(x 10/2)+4*x_C x-2*xKB x-8*(x_B x-x 14)+17*(x 4+x 5)-1*x 5-2*x 6+5*(x 8-z)+3*(((x 18-x 19)/2)+xKB x/4)+9*x 20+2*x 22+1*x 25) (row4:0<=431*(x 10/2)+200*x_C x-52*xKB x-309*(x_B x-x 14)-71*x_B x+911*(x 4+x 5)-103*x 5-764*x 6+6*(x 8-z)+94*(((x 18-x 19)/2)+xKB x/4)+155*x 20+103*x 22+28*x 24+34*x 25) (nn24:0<=x 24) (nn25:0<=x 25) (nn20:0<=x 20) (nn22:0<=x 22) (le22:x 22<=x 5) (le24:x 24<=x 20):Bill x z
 | d8 (row:0<=3*(x 10/2)+10*x_C x-5*xKB x-8*(x_B x-x 14)+4*((x 18-x 19)/2+xKB x/4)+13*(x 4+x 5)+3*x 5-15*x 6+1*(x 8-z)):Bill x z
structure Account (x:ℕ->ℚ) (z:ℚ) (i b v k r e w g a z0 c:ℤ):Prop where
 ii:(i:ℚ)<=x 4+x 5
 ib:(b:ℚ)=x 5
 iv:(v:ℚ)=x 6
 ik:2*(k:ℚ)=x 10
 ir:2*(r:ℚ)+e=x_C x
 ie:(e:ℚ)=xKB x
 iw:(w:ℚ)=x 14
 ig:(g:ℚ)=x_B x
 ia:(a:ℚ)=x 8
 iz:(z0:ℚ)=z
 ic:4*(c:ℚ)<=2*(x 18-x 19)+xKB x
variable {x:ℕ->ℚ} {z:ℚ} {i b v k r e w g a z0 c d y:ℤ}
theorem Account.pzh (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {y:ℤ} (fy:y<=0)
 (pay:0<=167*k+248*(2*r+e)-104*e-83*(g-w)-167*g+452*i+70*b-503*v+15*a-15*z0+144*d+3*c+69*zd+23*y):(0<=167*(x 10/2)+248*x_C x-104*xKB x-83*(x_B x-x 14)-167*x_B x+452*(x 4+x 5)+70*x 5-503*x 6+15*x 8-15*z+144*0+3*(((x 18-x 19)/2)+xKB x/4)+69*((x 18-x 19)/2)+23*0):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have fy:=Int.cast_le (R:=ℚ).mpr fy
 push_cast at fy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fy]
theorem Account.pu3a (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {ht:ℤ} (fht:(32:ℚ)*ht<=4*(x 18-x 19)+xKB x) {j8:ℤ} (jy:(j8:ℚ)<=xKB x) (jf:(96:ℚ)*j8<=2097152+33*xKB x+8*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0)
 (pay:0<=287*k+217*(2*r+e)-236*e-143*(g-w)-168*g+852*i-243*b-597*v+5*a-5*z0+90*d+46*c+54*zd+162*ht+259*j8+35*tw):(0<=287*(x 10/2)+217*x_C x-236*xKB x-143*(x_B x-x 14)-168*x_B x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+xKB x/4)+54*((x 18-x 19)/2)+162*((8*((x 18-x 19)/2)+xKB x)/32)+259*xKB x+35*0/\0<=287*(x 10/2)+217*x_C x-236*xKB x-143*(x_B x-x 14)-168*x_B x+852*(x 4+x 5)-243*x 5-597*x 6+5*x 8-5*z+90*0+46*(((x 18-x 19)/2)+xKB x/4)+54*((x 18-x 19)/2)+162*((8*((x 18-x 19)/2)+xKB x)/32)+259*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+35*0):=by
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
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(32:ℚ)*ht<=4*(x 18-x 19)+xKB x) {j8:ℤ} (jy:(j8:ℚ)<=xKB x)
 (pay:0<=9*k+14*(2*r+e)-9*e-4*(g-w)-11*g+69*i-40*b-27*v+8*d+2*c+8*ht+19*j8):(0<=9*(x 10/2)+14*x_C x-9*xKB x-4*(x_B x-x 14)-11*x_B x+69*(x 4+x 5)-40*x 5-27*x 6+8*0+2*(((x 18-x 19)/2)+xKB x/4)+8*((8*((x 18-x 19)/2)+xKB x)/32)+19*xKB x):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jy]
theorem Account.pz3 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=xKB x) (jf:(96:ℚ)*j8<=2097152+33*xKB x+12*((x 18-x 19)/2))
 (pay:0<=12*k+4*(2*r+e)-16*e-4*(g-w)-6*g+41*i-20*b-19*v+4*d+3*c+2*zd+19*j8):(0<=12*(x 10/2)+4*x_C x-16*xKB x-4*(x_B x-x 14)-6*x_B x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+19*xKB x/\0<=12*(x 10/2)+4*x_C x-16*xKB x-4*(x_B x-x 14)-6*x_B x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+19*((2097152+33*xKB x+12*((x 18-x 19)/2))/96)):=by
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
 (pay:0<=12*k+3*(2*r+e)-e-6*(g-w)-3*g+25*i-7*b-18*v+a-z0+2*d+2*c):(0<=12*(x 10/2)+3*x_C x-xKB x-6*(x_B x-x 14)-3*x_B x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+xKB x/4)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd]
theorem Account.pf2wb (ac:Account x z i b v k r e w g a z0 c)
 {ht:ℤ} (fht:(16:ℚ)*ht<=4*(x 18-x 19)+xKB x)
 (pay:0<=8*k+5*(2*r+e)-3*e-4*(g-w)-4*g+24*i-7*b-16*v+a-z0+2*c+6*ht):(0<=8*(x 10/2)+5*x_C x-3*xKB x-4*(x_B x-x 14)-4*x_B x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+6*((8*((x 18-x 19)/2)+xKB x)/16)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fht]
theorem Account.pf2wc0 (ac:Account x z i b v k r e w g a z0 c)
 {tw:ℤ} (ftw:tw<=0) {md:ℤ} (fmd:(md:ℚ)<=x 9)
 (pay:0<=6*k+5*(2*r+e)-3*e-5*(g-w)-2*g+21*i-6*b-16*v+a-z0+2*c+2*tw+md):(0<=6*(x 10/2)+5*x_C x-3*xKB x-5*(x_B x-x 14)-2*x_B x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+2*0+x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,ftw,fmd]
theorem Account.pf2fa (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*xKB x+12*((x 18-x 19)/2))
 (pay:0<=8*k+6*(2*r+e)-2*e-4*(g-w)-6*g+19*i-6*b-20*v+2*a-2*z0+4*d+3*c+8*j8):(0<=8*(x 10/2)+6*x_C x-2*xKB x-4*(x_B x-x 14)-6*x_B x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+xKB x/4)+8*((2097152+130*xKB x+12*((x 18-x 19)/2))/240)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,jf]
theorem Account.pf2fb (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*xKB x+12*((x 18-x 19)/2))
 (pay:0<=41*k+41*(2*r+e)-82*e-11*(g-w)-41*g+100*i+3*b-100*v+41*d+2*c+85*zd+97*j8):(0<=41*(x 10/2)+41*x_C x-82*xKB x-11*(x_B x-x 14)-41*x_B x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+xKB x/4)+85*((x 18-x 19)/2)+97*((2097152+130*xKB x+12*((x 18-x 19)/2))/240)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf]
theorem Account.pf2fc0 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(16:ℚ)*ht<=4*(x 18-x 19)+xKB x) {j8:ℤ} (jf:(240:ℚ)*j8<=2097152+130*xKB x+12*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0) {md:ℤ} (fmd:(md:ℚ)<=x 9)
 (pay:0<=19*k+21*(2*r+e)-7*e-17*(g-w)-9*g+66*i-14*b-52*v+4*a-4*z0+d+8*c+3*ht+6*j8+6*tw+md):(0<=19*(x 10/2)+21*x_C x-7*xKB x-17*(x_B x-x 14)-9*x_B x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+xKB x/4)+3*((8*((x 18-x 19)/2)+xKB x)/16)+6*((2097152+130*xKB x+12*((x 18-x 19)/2))/240)+6*0+x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw
 push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jf,ftw,fmd]
theorem Account.pe8c1 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=xKB x)
 (pay:0<=14*k+4*(2*r+e)-4*e-10*(g-w)-g+30*i-10*b-23*v+a-z0+d+4*c+2*zd+2*j8):(0<=14*(x 10/2)+4*x_C x-4*xKB x-10*(x_B x-x 14)-x_B x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+2*xKB x):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy]
theorem Account.pe8d (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=xKB x) {cr:ℤ} (fcr:(cr:ℚ)<=x 20)
 (pay:0<=15*k+6*(2*r+e)-21*e-7*(g-w)-4*g+26*i-26*v+a-z0+4*d+2*c+zd+2*j8+4*cr):(0<=15*(x 10/2)+6*x_C x-21*xKB x-7*(x_B x-x 14)-4*x_B x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+xKB x/4)+((x 18-x 19)/2)+2*xKB x+4*x 20):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr]
theorem Account.pe8df (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {j8:ℤ} (jy:(j8:ℚ)<=xKB x) {md:ℤ} (fmd:(md:ℚ)=x 9)
 (pay:0<=4*k+8*(2*r+e)-6*e-5*(g-w)-g+12*i-11*v+a-z0+d+2*c+6*j8-3*md):(0<=4*(x 10/2)+8*x_C x-6*xKB x-5*(x_B x-x 14)-x_B x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+xKB x/4)+6*xKB x-3*x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,jy,fmd]
theorem Account.pe8dn (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {j8:ℤ} (jy:(j8:ℚ)<=xKB x) (jf:(96:ℚ)*j8<=2097152+33*xKB x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=31262*k+16234*(2*r+e)-15905*e-23567*(g-w)-6077*g+67175*i-4356*b-62481*v+2735*a-2735*z0+6077*d+7118*c+2*zd+11640*j8+8791*cr+3687*mk+6722*pu+1201*ou+1636*ch):(0<=31262*(x 10/2)+16234*x_C x-15905*xKB x-23567*(x_B x-x 14)-6077*x_B x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+11640*xKB x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*x_C x-15905*xKB x-23567*(x_B x-x 14)-6077*x_B x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd
 push_cast at fd
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jy,fcr,fmk,fpu,fou,fch]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,jf,fcr,fmk,fpu,fou,fch]
theorem Account.pe8do (ac:Account x z i b v k r e w g a z0 c)
 {j8:ℤ} (jy:(j8:ℚ)<=xKB x) (jf:(96:ℚ)*j8<=2097152+33*xKB x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {ou:ℤ} (fou:(ou:ℚ)<=x 25)
 (pay:0<=14*k+6*(2*r+e)-11*e-13*(g-w)+30*i-8*b-17*v+4*a-4*z0+6*c+18*j8+11*cr+4*mk+9*ou):(0<=14*(x 10/2)+6*x_C x-11*xKB x-13*(x_B x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+xKB x/4)+18*xKB x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*x_C x-11*xKB x-13*(x_B x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+xKB x/4)+18*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,jy,fcr,fmk,fou]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,jf,fcr,fmk,fou]
theorem Account.pf2cae475 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {tw:ℤ} (ftw:tw<=0)
 (pay:0<=7*k+4*(2*r+e)+e-3*(g-w)-4*g+16*i-2*b-13*v+a-z0+3*d+c+tw):(0<=7*(x 10/2)+4*x_C x+xKB x-3*(x_B x-x 14)-4*x_B x+16*(x 4+x 5)-2*x 5-13*x 6+x 8-z+3*0+(((x 18-x 19)/2)+xKB x/4)+0):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd;push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw;push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,ftw]
theorem Account.pzh75 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {y:ℤ} (fy:y<=0)
 (pay:0<=285*k+441*(2*r+e)-186*e-153*(g-w)-285*g+900*i+24*b-882*v+3*a-3*z0+255*d+10*c+30*zd+30*y):(0<=285*(x 10/2)+441*x_C x-186*xKB x-153*(x_B x-x 14)-285*x_B x+900*(x 4+x 5)+24*x 5-882*x 6+3*x 8-3*z+255*0+10*(((x 18-x 19)/2)+xKB x/4)+30*((x 18-x 19)/2)+30*0):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd;push_cast at fd
 have fy:=Int.cast_le (R:=ℚ).mpr fy;push_cast at fy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fy]
theorem Account.phnon75 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {hh:ℤ} (fhh:(hh:ℚ)<=x 9)
 (pay:0<=13*k+12*(2*r+e)-5*e-4*(g-w)-13*g+39*i+7*b-33*v+3*a-3*z0+13*d+7*zd+3*hh):(0<=13*(x 10/2)+12*x_C x-5*xKB x-4*(x_B x-x 14)-13*x_B x+39*(x 4+x 5)+7*x 5-33*x 6+3*x 8-3*z+13*0+7*((x 18-x 19)/2)+3*x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd;push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fhh]
theorem Account.pu3hia75 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0)
 (pay:0<=7*k+4*(2*r+e)-7*e-2*(g-w)-4*g+17*i-2*b-14*v+2*a-2*z0+2*d+2*zd+4*tw):(0<=7*(x 10/2)+4*x_C x-7*xKB x-2*(x_B x-x 14)-4*x_B x+17*(x 4+x 5)-2*x 5-14*x 6+2*x 8-2*z+2*0+2*((x 18-x 19)/2)+4*0):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd;push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw;push_cast at ftw
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,ftw]
theorem Account.pu3hib75 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(32:ℚ)*ht<=4*(x 18-x 19)+xKB x) {j8:ℤ} (jy:(j8:ℚ)<=xKB x)
 (pay:0<=16*k+14*(2*r+e)-18*e-5*(g-w)-12*g+45*i-21*b-36*v+6*d+16*ht+2*j8):(0<=16*(x 10/2)+14*x_C x-18*xKB x-5*(x_B x-x 14)-12*x_B x+45*(x 4+x 5)-21*x 5-36*x 6+6*0+16*((8*((x 18-x 19)/2)+xKB x)/32)+2*xKB x):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd;push_cast at fd
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jy]
theorem Account.pu3loa75 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {ht:ℤ} (fht:(32:ℚ)*ht<=4*(x 18-x 19)+xKB x) {j8:ℤ} (jy:(j8:ℚ)<=xKB x) (jf:(96:ℚ)*j8<=2097152+33*xKB x+8*((x 18-x 19)/2)) {tw:ℤ} (ftw:tw<=0)
 (pay:0<=100*k+75*(2*r+e)-52*e-50*(g-w)-58*g+292*i-71*b-208*v+31*d+16*c+56*ht+61*j8+12*tw):(0<=100*(x 10/2)+75*x_C x-52*xKB x-50*(x_B x-x 14)-58*x_B x+292*(x 4+x 5)-71*x 5-208*x 6+31*0+16*(((x 18-x 19)/2)+xKB x/4)+56*((8*((x 18-x 19)/2)+xKB x)/32)+61*xKB x+12*0/\0<=100*(x 10/2)+75*x_C x-52*xKB x-50*(x_B x-x 14)-58*x_B x+292*(x 4+x 5)-71*x 5-208*x 6+31*0+16*(((x 18-x 19)/2)+xKB x/4)+56*((8*((x 18-x 19)/2)+xKB x)/32)+61*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+12*0):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd;push_cast at fd
 have ftw:=Int.cast_le (R:=ℚ).mpr ftw;push_cast at ftw
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jy,ftw]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fht,jf,ftw]
theorem Account.pu3lob75 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {zd:ℤ} (fzd:(zd:ℚ)<=((x 18-x 19)/2)) {ht:ℤ} (fht:(32:ℚ)*ht<=4*(x 18-x 19)+xKB x)
 (pay:0<=15*k+21*(2*r+e)-6*e-7*(g-w)-15*g+50*i-22*b-44*v+a-z0+6*d+2*c+24*ht):(0<=15*(x 10/2)+21*x_C x-6*xKB x-7*(x_B x-x 14)-15*x_B x+50*(x 4+x 5)-22*x 5-44*x 6+x 8-z+6*0+2*(((x 18-x 19)/2)+xKB x/4)+24*((8*((x 18-x 19)/2)+xKB x)/32)/\0<=15*(x 10/2)+21*x_C x-6*xKB x-7*(x_B x-x 14)-15*x_B x+50*(x 4+x 5)-22*x 5-44*x 6+x 8-z+6*0+2*(((x 18-x 19)/2)+xKB x/4)+24*((8*((x 18-x 19)/2)+xKB x)/32)):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd;push_cast at fd
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fzd,fht]
theorem Account.pe8dn75_0 (ac:Account x z i b v k r e w g a z0 c)
 {d:ℤ} (fd:d<=0) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=2483*k+1275*(2*r+e)-339*e-1889*(g-w)-465*g+10000*i-4995*b-4950*v+254*a-254*z0+465*d+578*c+769*cr+212*mk+444*pu+68*ou+140*ch):(0<=2483*(x 10/2)+1275*x_C x-339*xKB x-1889*(x_B x-x 14)-465*x_B x+10000*(x 4+x 5)-4995*x 5-4950*x 6+254*x 8-254*z+465*0+578*(((x 18-x 19)/2)+xKB x/4)+769*x 20+212*x 22+444*x 24+68*x 25+140*x 9/\0<=2483*(x 10/2)+1275*x_C x-339*xKB x-1889*(x_B x-x 14)-465*x_B x+10000*(x 4+x 5)-4995*x 5-4950*x 6+254*x 8-254*z+465*0+578*(((x 18-x 19)/2)+xKB x/4)+769*x 20+212*x 22+444*x 24+68*x 25+140*x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 have fd:=Int.cast_le (R:=ℚ).mpr fd;push_cast at fd
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fcr,fmk,fpu,fou,fch]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fd,fcr,fmk,fpu,fou,fch]
theorem Account.pe8dn75_1 (ac:Account x z i b v k r e w g a z0 c)
 {j8:ℤ} (jy:(j8:ℚ)<=xKB x) (jf:(96:ℚ)*j8<=2097152+33*xKB x+8*((x 18-x 19)/2)) {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {pu:ℤ} (fpu:(pu:ℚ)<=x 24) {ou:ℤ} (fou:(ou:ℚ)<=x 25)
 (pay:0<=6*k+2*(2*r+e)-2*e-5*(g-w)+20*i-10*b-11*v+2*a-2*z0+2*c+j8+7*cr+17*pu+ou):(0<=6*(x 10/2)+2*x_C x-2*xKB x-5*(x_B x-x 14)+20*(x 4+x 5)-10*x 5-11*x 6+2*x 8-2*z+2*(((x 18-x 19)/2)+xKB x/4)+xKB x+7*x 20+17*x 24+x 25/\0<=6*(x 10/2)+2*x_C x-2*xKB x-5*(x_B x-x 14)+20*(x 4+x 5)-10*x 5-11*x 6+2*x 8-2*z+2*(((x 18-x 19)/2)+xKB x/4)+((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+7*x 20+17*x 24+x 25):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fcr,fpu,fou,jy]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fcr,fpu,fou,jf]
theorem Account.pe8dn75_2 (ac:Account x z i b v k r e w g a z0 c)
 {cr:ℤ} (fcr:(cr:ℚ)<=x 20) {mk:ℤ} (fmk:(mk:ℚ)<=x 22) {ch:ℤ} (fch:(ch:ℚ)<=x 9)
 (pay:0<=21*k+7*(2*r+e)-3*e-18*(g-w)+80*i-43*b-20*v+3*a-3*z0+7*c+23*cr+17*mk+ch):(0<=21*(x 10/2)+7*x_C x-3*xKB x-18*(x_B x-x 14)+80*(x 4+x 5)-43*x 5-20*x 6+3*x 8-3*z+7*(((x 18-x 19)/2)+xKB x/4)+23*x 20+17*x 22+x 9/\0<=21*(x 10/2)+7*x_C x-3*xKB x-18*(x_B x-x 14)+80*(x 4+x 5)-43*x 5-20*x 6+3*x 8-3*z+7*(((x 18-x 19)/2)+xKB x/4)+23*x 20+17*x 22+x 9):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fcr,fmk,fch]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fcr,fmk,fch]
theorem Account.pe8dn75_3 (ac:Account x z i b v k r e w g a z0 c)
 {mk:ℤ} (fmk:(mk:ℚ)<=x 22)
 (pay:0<=3*k+2*(2*r+e)+e-3*(g-w)+6*i-2*b-8*v+c+2*mk):(0<=3*(x 10/2)+2*x_C x+xKB x-3*(x_B x-x 14)+6*(x 4+x 5)-2*x 5-8*x 6+(((x 18-x 19)/2)+xKB x/4)+2*x 22/\0<=3*(x 10/2)+2*x_C x+xKB x-3*(x_B x-x 14)+6*(x 4+x 5)-2*x 5-8*x 6+(((x 18-x 19)/2)+xKB x/4)+2*x 22):=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have h:=Int.cast_le (R:=ℚ).mpr pay;push_cast at h
 constructor
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fmk]
 ·linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,fmk]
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
theorem Account.uAE6 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*x_C x-xKB x-6*(x_B x-x 14)-3*x_B x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+xKB x/4))\/(0<=8*(x 10/2)+5*x_C x-3*xKB x-4*(x_B x-x 14)-4*x_B x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+6*((8*((x 18-x 19)/2)+xKB x)/16))\/(0<=6*(x 10/2)+5*x_C x-3*xKB x-5*(x_B x-x 14)-2*x_B x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+2*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=xKB x) (e0:120000<=xKB x)
  {a7:ℤ} (fee:(a7:ℚ)<=x 9)
  (pay:0<=24*k+6*(2*r+e)-6*e-14*(g-w)-4*g+56*i-15*b-39*v+4*d+3*(a-z0)+4*c+2*a7):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE6 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.uAE5 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*x_C x-xKB x-6*(x_B x-x 14)-3*x_B x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+xKB x/4))\/(0<=8*(x 10/2)+5*x_C x-3*xKB x-4*(x_B x-x 14)-4*x_B x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+6*((8*((x 18-x 19)/2)+xKB x)/16))\/(0<=6*(x 10/2)+5*x_C x-3*xKB x-5*(x_B x-x 14)-2*x_B x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+2*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=xKB x) (e0:xKB x<=120000)
  (pay:0<=6*k+3*(2*r+e)+1*e-4*(g-w)-2*g+12*i-2*b-11*v+1*(a-z0)+3*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE5 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn]
theorem Account.uAE4 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+3*x_C x-xKB x-6*(x_B x-x 14)-3*x_B x+25*(x 4+x 5)-7*x 5-18*x 6+x 8-z+2*0+2*(((x 18-x 19)/2)+xKB x/4))\/(0<=8*(x 10/2)+5*x_C x-3*xKB x-4*(x_B x-x 14)-4*x_B x+24*(x 4+x 5)-7*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+6*((8*((x 18-x 19)/2)+xKB x)/16))\/((0<=6*(x 10/2)+5*x_C x-3*xKB x-5*(x_B x-x 14)-2*x_B x+21*(x 4+x 5)-6*x 5-16*x 6+x 8-z+2*(((x 18-x 19)/2)+xKB x/4)+2*0+x 9)/\(0<=7*(x 10/2)+4*x_C x+xKB x-3*(x_B x-x 14)-4*x_B x+16*(x 4+x 5)-2*x 5-13*x 6+x 8-z+3*0+(((x 18-x 19)/2)+xKB x/4)+0)))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=xKB x) (e0:59*xKB x<=4194400+52*((x 18-x 19)/2)) {j8:ℤ} (jj:48*(j8:ℚ)<=(2097152+8*((x 18-x 19)/2)+17*xKB x))
  (pay:0<=6*k+3*(2*r+e)+1*e-2*(g-w)-4*g+12*i-1*b-11*v+4*d+1*(a-z0)+1*c+2*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAE4 cap74 ht e0
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,jj]
theorem Account.uAE3 (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=8*(x 10/2)+6*x_C x-2*xKB x-4*(x_B x-x 14)-6*x_B x+19*(x 4+x 5)-6*x 5-20*x 6+2*x 8-2*z+4*0+3*(((x 18-x 19)/2)+xKB x/4)+8*((2097152+130*xKB x+12*((x 18-x 19)/2))/240))\/(0<=41*(x 10/2)+41*x_C x-82*xKB x-11*(x_B x-x 14)-41*x_B x+100*(x 4+x 5)+3*x 5-100*x 6+41*0+2*(((x 18-x 19)/2)+xKB x/4)+85*((x 18-x 19)/2)+97*((2097152+130*xKB x+12*((x 18-x 19)/2))/240))\/(0<=19*(x 10/2)+21*x_C x-7*xKB x-17*(x_B x-x 14)-9*x_B x+66*(x 4+x 5)-14*x 5-52*x 6+4*x 8-4*z+0+8*(((x 18-x 19)/2)+xKB x/4)+3*((8*((x 18-x 19)/2)+xKB x)/16)+6*((2097152+130*xKB x+12*((x 18-x 19)/2))/240)+6*0+x 9))) (dn:d<=0) (ht:4*((x 18-x 19)/2)+8<=xKB x) (e0:xKB x<=120000) {j8:ℤ} (jj:240*(j8:ℚ)<=(2097152+130*xKB x+12*((x 18-x 19)/2)))
  {a7:ℤ} (fee:(a7:ℚ)<=x 9)
  (pay:0<=22*k+11*(2*r+e)-9*e-14*(g-w)-8*g+56*i-11*b-44*v+8*d+4*(a-z0)+7*c+11*j8+3*a7):Bill x z:=by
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
theorem Account.uAQK (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=285*(x 10/2)+441*x_C x-186*xKB x-153*(x_B x-x 14)-285*x_B x+900*(x 4+x 5)+24*x 5-882*x 6+3*x 8-3*z+255*0+10*(((x 18-x 19)/2)+xKB x/4)+30*((x 18-x 19)/2)+30*0))) (dn:d<=0) (yn:y<=0)
  (pay:0<=88552400*(i)-99711623*(v)+32565225*(k)+49841075*(2*r+e)-20724950*(e)-17857075*(g-w)-31702950*(g)+29116125*(d)+1074725*(c)+3449100*(y)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQK cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dd
 have yy:=Int.cast_le (R:=ℚ).mpr yn
 push_cast at yy
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dd,yy]
theorem Account.uAQG {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=12*(x 10/2)+4*x_C x-16*xKB x-4*(x_B x-x 14)-6*x_B x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+19*xKB x/\0<=12*(x 10/2)+4*x_C x-16*xKB x-4*(x_B x-x 14)-6*x_B x+41*(x 4+x 5)-20*x 5-19*x 6+4*0+3*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+19*((2097152+33*xKB x+12*((x 18-x 19)/2))/96)))) (dn:d<=0) (fee:(96:ℚ)*j8<=2097152+33*xKB x+12*((x 18-x 19)/2))
  (pay:0<=2177315864*k+640701636*(2*r+e)-545243405*e-768307114*(g-w)-961052454*g+7135220310*i-4317202810*b-3342168755*v+640701636*d+814183704*j8+480526227*c):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQG cap74
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.uAQF {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (dn:d<=0) (cap74:(30*2097152<=991*xKB x+4*((x 18-x 19)/2)/\(64512<=xKB x\/8000<=(x 18-x 19)/2)/\(x 10+6<=2*x 1\/2*x 1<=x 10+4))) (a7:0<=x 20) (fee:(j8:ℚ)<=x 20)
  (pay:0<=307*k+78*(2*r+e)-255*e-143*(g-w)-60*g+770*i-292*b-450*v+40*d+2*(a-z0)+30*c+4*j8):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.uAQF cap74 a7
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee]
theorem Account.u3lo63 {j8:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=100*(x 10/2)+75*x_C x-52*xKB x-50*(x_B x-x 14)-58*x_B x+292*(x 4+x 5)-71*x 5-208*x 6+31*0+16*(((x 18-x 19)/2)+xKB x/4)+56*((8*((x 18-x 19)/2)+xKB x)/32)+61*xKB x+12*0/\0<=100*(x 10/2)+75*x_C x-52*xKB x-50*(x_B x-x 14)-58*x_B x+292*(x 4+x 5)-71*x 5-208*x 6+31*0+16*(((x 18-x 19)/2)+xKB x/4)+56*((8*((x 18-x 19)/2)+xKB x)/32)+61*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+12*0)\/(0<=15*(x 10/2)+21*x_C x-6*xKB x-7*(x_B x-x 14)-15*x_B x+50*(x 4+x 5)-22*x 5-44*x 6+x 8-z+6*0+2*(((x 18-x 19)/2)+xKB x/4)+24*((8*((x 18-x 19)/2)+xKB x)/32)/\0<=15*(x 10/2)+21*x_C x-6*xKB x-7*(x_B x-x 14)-15*x_B x+50*(x 4+x 5)-22*x 5-44*x 6+x 8-z+6*0+2*(((x 18-x 19)/2)+xKB x/4)+24*((8*((x 18-x 19)/2)+xKB x)/32)))) (dn:d<=0) (yn:(32:ℚ)*y<=4*(x 18-x 19)+xKB x) (fee:(96:ℚ)*j8<=2097152+33*xKB x+8*((x 18-x 19)/2))
  (directFee:(j8:ℚ)<=xKB x) (cover:xKB x<=30000\/38000<=xKB x\/4000<=(x 18-x 19)/2\/(5:ℚ)*j8<=71536+2*xKB x)
  (pay:0<=3250*k+2750*(2*r+e)-6000*e-1750*(g-w)-2000*g+9884*i-2288*b-7116*v+1250*d+7116*j8+625*c+2000*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3lo63 cap74 j8 fee directFee cover
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ic,h,dn,yn]
theorem Account.u3hi63 (ac:Account x z i b v k r e w g a z0 c) (a7:((0<=7*(x 10/2)+4*x_C x-7*xKB x-2*(x_B x-x 14)-4*x_B x+17*(x 4+x 5)-2*x 5-14*x 6+2*x 8-2*z+2*0+2*((x 18-x 19)/2)+4*0)\/(0<=16*(x 10/2)+14*x_C x-18*xKB x-5*(x_B x-x 14)-12*x_B x+45*(x 4+x 5)-21*x 5-36*x 6+6*0+16*((8*((x 18-x 19)/2)+xKB x)/32)+2*xKB x))) (dn:d<=0) (yn:(32:ℚ)*y<=4*(x 18-x 19)+xKB x) (high:59920<=xKB x)
  (pay:0<=2098*k+1902*(2*r+e)-4000*e-926*(g-w)-1123*g+6344*i-1384*b-4680*v+538*d+1560*y):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.u3hi63 a7 high
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,yn]
theorem Account.e8lo63 {j8 M Fm U:ℤ} (ac:Account x z i b v k r e w g a z0 c) (cap74:((0<=14*(x 10/2)+4*x_C x-4*xKB x-10*(x_B x-x 14)-x_B x+30*(x 4+x 5)-10*x 5-23*x 6+x 8-z+0+4*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+2*xKB x)\/(59920<=xKB x/\(0<=15*(x 10/2)+6*x_C x-21*xKB x-7*(x_B x-x 14)-4*x_B x+26*(x 4+x 5)-26*x 6+x 8-z+4*0+2*(((x 18-x 19)/2)+xKB x/4)+((x 18-x 19)/2)+2*xKB x+4*x 20))\/(xKB x<=59920/\((0<=4*(x 10/2)+8*x_C x-6*xKB x-5*(x_B x-x 14)-x_B x+12*(x 4+x 5)-11*x 6+x 8-z+0+2*(((x 18-x 19)/2)+xKB x/4)+6*xKB x-3*x 9)\/((0<=31262*(x 10/2)+16234*x_C x-15905*xKB x-23567*(x_B x-x 14)-6077*x_B x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+11640*xKB x+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9/\0<=31262*(x 10/2)+16234*x_C x-15905*xKB x-23567*(x_B x-x 14)-6077*x_B x+67175*(x 4+x 5)-4356*x 5-62481*x 6+2735*x 8-2735*z+6077*0+7118*(((x 18-x 19)/2)+xKB x/4)+2*((x 18-x 19)/2)+11640*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+8791*x 20+3687*x 22+6722*x 24+1201*x 25+1636*x 9)/\(0<=14*(x 10/2)+6*x_C x-11*xKB x-13*(x_B x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+xKB x/4)+18*xKB x+11*x 20+4*x 22+9*x 25/\0<=14*(x 10/2)+6*x_C x-11*xKB x-13*(x_B x-x 14)+30*(x 4+x 5)-8*x 5-17*x 6+4*x 8-4*z+6*(((x 18-x 19)/2)+xKB x/4)+18*((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+11*x 20+4*x 22+9*x 25))/\((0<=2483*(x 10/2)+1275*x_C x-339*xKB x-1889*(x_B x-x 14)-465*x_B x+10000*(x 4+x 5)-4995*x 5-4950*x 6+254*x 8-254*z+465*0+578*(((x 18-x 19)/2)+xKB x/4)+769*x 20+212*x 22+444*x 24+68*x 25+140*x 9/\0<=2483*(x 10/2)+1275*x_C x-339*xKB x-1889*(x_B x-x 14)-465*x_B x+10000*(x 4+x 5)-4995*x 5-4950*x 6+254*x 8-254*z+465*0+578*(((x 18-x 19)/2)+xKB x/4)+769*x 20+212*x 22+444*x 24+68*x 25+140*x 9)/\(0<=6*(x 10/2)+2*x_C x-2*xKB x-5*(x_B x-x 14)+20*(x 4+x 5)-10*x 5-11*x 6+2*x 8-2*z+2*(((x 18-x 19)/2)+xKB x/4)+xKB x+7*x 20+17*x 24+x 25/\0<=6*(x 10/2)+2*x_C x-2*xKB x-5*(x_B x-x 14)+20*(x 4+x 5)-10*x 5-11*x 6+2*x 8-2*z+2*(((x 18-x 19)/2)+xKB x/4)+((2097152+33*xKB x+8*((x 18-x 19)/2))/96)+7*x 20+17*x 24+x 25)/\(0<=21*(x 10/2)+7*x_C x-3*xKB x-18*(x_B x-x 14)+80*(x 4+x 5)-43*x 5-20*x 6+3*x 8-3*z+7*(((x 18-x 19)/2)+xKB x/4)+23*x 20+17*x 22+x 9/\0<=21*(x 10/2)+7*x_C x-3*xKB x-18*(x_B x-x 14)+80*(x 4+x 5)-43*x 5-20*x 6+3*x 8-3*z+7*(((x 18-x 19)/2)+xKB x/4)+23*x 20+17*x 22+x 9)/\(0<=3*(x 10/2)+2*x_C x+xKB x-3*(x_B x-x 14)+6*(x 4+x 5)-2*x 5-8*x 6+(((x 18-x 19)/2)+xKB x/4)+2*x 22/\0<=3*(x 10/2)+2*x_C x+xKB x-3*(x_B x-x 14)+6*(x 4+x 5)-2*x 5-8*x 6+(((x 18-x 19)/2)+xKB x/4)+2*x 22)))))) (dn:d<=0) (fee:(j8:ℚ)<=x 20) (mf:(M:ℚ)<=x 22) (sf:(Fm:ℚ)<=x 24) (ofe:(U:ℚ)<=x 25) (ak:0<=x 24) (am:0<=x 25) (ai:0<=x 20) (ab:0<=x 22) (a9:x 22<=x 5) (a8:x 24<=x 20)
 (pay0:0<=29*k+15*(2*r+e)-4*e-19*(g-w)-7*g+48*i+2*b-53*v+7*d+4*(a-z0)+5*c)
 (pay1:0<=10*k+3*(2*r+e)-1*e-8*(g-w)+26*i-10*b-10*v+1*(a-z0)+3*c+10*j8+8*M)
 (a7:0<=17*k+10*(2*r+e)-3*e-12*(g-w)-4*g+31*i-34*v+4*d+1*(a-z0)+3*c+2*M+6*Fm+1*U)
 (al:0<=9*k+4*(2*r+e)-2*e-8*(g-w)+17*i-1*b-2*v+5*(a-z0)+3*c+9*j8+2*M+1*U)
 (aj:0<=431*k+200*(2*r+e)-52*e-309*(g-w)-71*g+911*i-103*b-764*v+71*d+6*(a-z0)+94*c+155*j8+103*M+28*Fm+34*U)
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
 ·have h:=Int.cast_le (R:=ℚ).mpr a7
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 ·have h:=Int.cast_le (R:=ℚ).mpr al
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 ·have h:=Int.cast_le (R:=ℚ).mpr aj
  push_cast at h
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h,dn,fee,mf,sf,ofe]
 ·exact ak
 ·exact am
 ·exact ai
 ·exact ab
 ·exact a9
 ·exact a8
theorem Account.d8 (ac:Account x z i b v k r e w g a z0 c)
  (pay:0<=3*k+10*(2*r+e)-5*e-8*(g-w)+4*c+13*i+3*b-15*v+1*(a-z0)):Bill x z:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 apply Bill.d8
 have h:=Int.cast_le (R:=ℚ).mpr pay
 push_cast at h
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic,h]
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOrderBills69
