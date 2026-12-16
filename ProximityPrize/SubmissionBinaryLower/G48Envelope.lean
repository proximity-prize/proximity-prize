import ProximityPrize.SubmissionBinaryLower.PEEnvelope49
import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

inductive GrowsMove48 (db dt degR zDen degK degU degY nLow nOne nThree : ℚ) : Prop where
  | c0m0 (b0 : 4*zDen+32≤ degY) (b1 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 30591220416+20472*zDen+23851*degY+118064*nThree+129428*nOne ≤ 20416*(degK-4*db-2*dt)+58092*(degU-db-dt)+28456*(degR-db)+257920*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c0m1 (b0 : 4*zDen+32≤ degY) (b1 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 30591220416-16680*zDen+23851*degY+118064*nThree+129428*nOne ≤ 29704*(degK-4*db-2*dt)+39516*(degU-db-dt)+9880*(degR-db)+257920*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c1m0 (b0 : 4*zDen+64≤ degY) (b1 : degY≤15104) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 444679378432+273996*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 326100*(degK-4*db-2*dt)+830532*(degU-db-dt)+404928*(degR-db)+3883560*nLow)
      (p1 : 88776072704+54288*zDen+69223*degY+354192*nThree+388284*nOne ≤ 65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+600360*nLow)
      (p2 : 88776072704+54288*zDen+69223*degY+592800*nThree+388284*nOne ≤ 65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+777288*nLow)
      (p3 : 88776072704+54288*zDen+69223*degY+356916*nThree-116952*nOne ≤ 65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+212076*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c1m1 (b0 : 4*zDen+64≤ degY) (b1 : degY≤15104) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 444679378432-328212*zDen+346373*degY+1770984*nThree+1941420*nOne ≤ 476652*(degK-4*db-2*dt)+529428*(degU-db-dt)+103824*(degR-db)+3883560*nLow)
      (p1 : 88776072704-66384*zDen+69223*degY+354192*nThree+388284*nOne ≤ 95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+600360*nLow)
      (p2 : 88776072704-66384*zDen+69223*degY+592800*nThree+388284*nOne ≤ 95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+777288*nLow)
      (p3 : 88776072704-66384*zDen+69223*degY+356916*nThree-116952*nOne ≤ 95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+212076*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c2m0 (b0 : 4*zDen+64≤ degY) (b1 : 15104≤ degY) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 285406598016+134884*zDen+885629*degY+1180660*nThree+1294280*nOne ≤ 217402*(degK-4*db-2*dt)+553232*(degU-db-dt)+245788*(degR-db)+1974892*nLow)
      (p1 : 14252294400+6724*zDen+44285*degY+98140*nThree+64714*nOne ≤ 10869*(degK-4*db-2*dt)+27724*(degU-db-dt)+12304*(degR-db)+129488*nLow)
      (p2 : 42944540352+15266*zDen+131539*degY+178304*nThree+151476*nOne ≤ 31806*(degK-4*db-2*dt)+84622*(degU-db-dt)+40124*(degR-db)+331092*nLow)
      (p3 : 85832468736+31924*zDen+263453*degY+356840*nThree ≤ 63864*(degK-4*db-2*dt)+168796*(degU-db-dt)+79296*(degR-db)+336576*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c2m1 (b0 : 4*zDen+64≤ degY) (b1 : 15104≤ degY) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 285406598016-332060*zDen+885629*degY+1180660*nThree+1294280*nOne ≤ 334138*(degK-4*db-2*dt)+319760*(degU-db-dt)+12316*(degR-db)+1974892*nLow)
      (p1 : 14252294400-16604*zDen+44285*degY+98140*nThree+64714*nOne ≤ 16701*(degK-4*db-2*dt)+16060*(degU-db-dt)+640*(degR-db)+129488*nLow)
      (p2 : 42944540352-59470*zDen+131539*degY+178304*nThree+151476*nOne ≤ 50490*(degK-4*db-2*dt)+47254*(degU-db-dt)+2756*(degR-db)+331092*nLow)
      (p3 : 85832468736-116204*zDen+263453*degY+356840*nThree ≤ 100896*(degK-4*db-2*dt)+94732*(degU-db-dt)+5232*(degR-db)+336576*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c3m0 (b0 : 4*zDen+128≤ degY) (b1 : degY≤8320) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 88454650368+35100*zDen+76141*degY+592800*nThree+388284*nOne ≤ 63246*(degK-4*db-2*dt)+170280*(degU-db-dt)+85524*(degR-db)+605136*nLow)
      (p1 : 887237406720+309096*zDen+753599*degY+3566088*nThree+3028992*nOne ≤ 651090*(degK-4*db-2*dt)+1662192*(degU-db-dt)+836112*(degR-db)+6621144*nLow)
      (p2 : 29508008448+11744*zDen+25383*degY+119040*nThree-30784*nOne ≤ 21074*(degK-4*db-2*dt)+56688*(degU-db-dt)+28492*(degR-db)+72112*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c3m1 (b0 : 4*zDen+128≤ degY) (b1 : degY≤8320) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne ≤ 98742*(degK-4*db-2*dt)+99288*(degU-db-dt)+14532*(degR-db)+605136*nLow)
      (p1 : 887237406720-1165752*zDen+753599*degY+3566088*nThree+3028992*nOne ≤ 1019802*(degK-4*db-2*dt)+924768*(degU-db-dt)+98688*(degR-db)+6621144*nLow)
      (p2 : 29508008448-35584*zDen+25383*degY+119040*nThree-30784*nOne ≤ 32906*(degK-4*db-2*dt)+33024*(degU-db-dt)+4828*(degR-db)+72112*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c4m0 (b0 : 4*zDen+128≤ degY) (b1 : 65536+zDen≤8*degY) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 14454704128+6250*zDen+44070*degY+98800*nThree+64714*nOne ≤ 10445*(degK-4*db-2*dt)+28632*(degU-db-dt)+13622*(degR-db)+100916*nLow)
      (p1 : 87076353536+33384*zDen+263225*degY+354196*nThree+388284*nOne ≤ 64496*(degK-4*db-2*dt)+167532*(degU-db-dt)+79808*(degR-db)+597148*nLow)
      (p2 : 290343989760+115564*zDen+878445*degY+1188696*nThree+1010944*nOne ≤ 214902*(degK-4*db-2*dt)+558264*(degU-db-dt)+266028*(degR-db)+2207976*nLow)
      (p3 : 87076353536+34416*zDen+263483*degY+356800*nThree+60124*nOne ≤ 64496*(degK-4*db-2*dt)+167532*(degU-db-dt)+79808*(degR-db)+400892*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c4m1 (b0 : 4*zDen+128≤ degY) (b1 : 65536+zDen≤8*degY) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 14454704128-17174*zDen+44070*degY+98800*nThree+64714*nOne ≤ 16301*(degK-4*db-2*dt)+16920*(degU-db-dt)+1910*(degR-db)+100916*nLow)
      (p1 : 87076353536-112728*zDen+263225*degY+354196*nThree+388284*nOne ≤ 101024*(degK-4*db-2*dt)+94476*(degU-db-dt)+6752*(degR-db)+597148*nLow)
      (p2 : 290343989760-371252*zDen+878445*degY+1188696*nThree+1010944*nOne ≤ 336606*(degK-4*db-2*dt)+314856*(degU-db-dt)+22620*(degR-db)+2207976*nLow)
      (p3 : 87076353536-111696*zDen+263483*degY+356800*nThree+60124*nOne ≤ 101024*(degK-4*db-2*dt)+94476*(degU-db-dt)+6752*(degR-db)+400892*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c5m0 (b0 : 4*zDen+256≤ degY) (b1 : degY≤4352) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 184155799450+85425*zDen+115518*degY+737900*nThree+516825*nOne ≤ 137900*(degK-4*db-2*dt)+342475*(degU-db-dt)+170000*(degR-db)+962625*nLow)
      (p1 : 7351002479800+2701400*zDen+3133333*degY+49400000*nThree+32357000*nOne ≤ 5444650*(degK-4*db-2*dt)+13813800*(degU-db-dt)+6765900*(degR-db)+64717000*nLow)
      (p2 : 73895858951200+30035700*zDen+61539831*degY+296596900*nThree+88969100*nOne ≤ 54451200*(degK-4*db-2*dt)+138098100*(degU-db-dt)+67328600*(degR-db)+373634300*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c5m1 (b0 : 4*zDen+256≤ degY) (b1 : degY≤4352) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 184155799450-203175*zDen+115518*degY+737900*nThree+516825*nOne ≤ 210050*(degK-4*db-2*dt)+198175*(degU-db-dt)+25700*(degR-db)+962625*nLow)
      (p1 : 7351002479800-9661000*zDen+3133333*degY+49400000*nThree+32357000*nOne ≤ 8535250*(degK-4*db-2*dt)+7632600*(degU-db-dt)+584700*(degR-db)+64717000*nLow)
      (p2 : 73895858951200-90197100*zDen+61539831*degY+296596900*nThree+88969100*nOne ≤ 84509400*(degK-4*db-2*dt)+77981700*(degU-db-dt)+7212200*(degR-db)+373634300*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c6m0 (b0 : 4*zDen+256≤ degY) (b1 : 4608≤ degY) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 43681099008+20738*zDen+132556*degY+177098*nThree+123260*nOne ≤ 32969*(degK-4*db-2*dt)+82296*(degU-db-dt)+40278*(degR-db)+229476*nLow)
      (p1 : 290519740928+112520*zDen+877601*degY+1976000*nThree+1294280*nOne ≤ 216682*(degK-4*db-2*dt)+554672*(degU-db-dt)+264288*(degR-db)+2588592*nLow)
      (p2 : 292709345792+120072*zDen+878445*degY+1186416*nThree+350768*nOne ≤ 216264*(degK-4*db-2*dt)+555492*(degU-db-dt)+266484*(degR-db)+1488600*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c6m1 (b0 : 4*zDen+256≤ degY) (b1 : 4608≤ degY) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 43681099008-48190*zDen+132556*degY+177098*nThree+123260*nOne ≤ 50201*(degK-4*db-2*dt)+47832*(degU-db-dt)+5814*(degR-db)+229476*nLow)
      (p1 : 290519740928-379480*zDen+877601*degY+1976000*nThree+1294280*nOne ≤ 339682*(degK-4*db-2*dt)+308672*(degU-db-dt)+18288*(degR-db)+2588592*nLow)
      (p2 : 292709345792-362328*zDen+878445*degY+1186416*nThree+350768*nOne ≤ 336864*(degK-4*db-2*dt)+314292*(degU-db-dt)+25284*(degR-db)+1488600*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c7m0 (b0 : 4*zDen+512≤ degY) (b1 : degY=512) (b2 : zDen=0) (b3 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 14755819024+5756*zDen+43803*degY+98800*nThree+64714*nOne ≤ 10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+100856*nLow)
      (p1 : 147702161880+58102*zDen+438097*degY+594350*nThree+505528*nOne ≤ 108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1104060*nLow)
      (p2 : 14755819812+5756*zDen+43803*degY+59520*nThree-15392*nOne ≤ 10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+36100*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c7m1 (b0 : 4*zDen+512≤ degY) (b1 : degY=512) (b2 : zDen=0) (b3 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 14755819024-18532*zDen+43803*degY+98800*nThree+64714*nOne ≤ 16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+100856*nLow)
      (p1 : 147702161880-184490*zDen+438097*degY+594350*nThree+505528*nOne ≤ 169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1104060*nLow)
      (p2 : 14755819812-18532*zDen+43803*degY+59520*nThree-15392*nOne ≤ 16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+36100*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c8m0 (b0 : 4*zDen+512≤ degY) (b1 : degY=1024) (b2 : zDen=0) (b3 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 7374937216+2942*zDen+21917*degY+49400*nThree+32357*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow)
      (p1 : 147617040384+58102*zDen+438097*degY+548502*nThree+595722*nOne ≤ 108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1191404*nLow)
      (p2 : 7374937216+2942*zDen+21917*degY+29743*nThree-9757*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c8m1 (b0 : 4*zDen+512≤ degY) (b1 : degY=1024) (b2 : zDen=0) (b3 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 7374937216-9130*zDen+21917*degY+49400*nThree+32357*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow)
      (p1 : 147617040384-184490*zDen+438097*degY+548502*nThree+595722*nOne ≤ 169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1191404*nLow)
      (p2 : 7374937216-9130*zDen+21917*degY+29743*nThree-9757*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c9m0 (b0 : 4*zDen+512≤ degY) (b1 : degY=1536) (b2 : zDen=256) (b3 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 7363743968+2942*zDen+21917*degY+49400*nThree+32357*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow)
      (p1 : 88410811008+37244*zDen+263501*degY+356608*nThree+303300*nOne ≤ 65008*(degK-4*db-2*dt)+166508*(degU-db-dt)+80712*(degR-db)+662508*nLow)
      (p2 : 7363743968+2942*zDen+21917*degY+29743*nThree-9757*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c9m1 (b0 : 4*zDen+512≤ degY) (b1 : degY=1536) (b2 : zDen=256) (b3 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 7363743968-9130*zDen+21917*degY+49400*nThree+32357*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow)
      (p1 : 88410811008-105988*zDen+263501*degY+356608*nThree+303300*nOne ≤ 100816*(degK-4*db-2*dt)+94892*(degU-db-dt)+9096*(degR-db)+662508*nLow)
      (p2 : 7363743968-9130*zDen+21917*degY+29743*nThree-9757*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c10m0 (b0 : 4*zDen+512≤ degY) (b1 : degY=2048) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 7351024368+2942*zDen+21917*degY+49400*nThree+32357*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow)
      (p1 : 88317324608+37244*zDen+263501*degY+356608*nThree+303300*nOne ≤ 65008*(degK-4*db-2*dt)+166508*(degU-db-dt)+80712*(degR-db)+662508*nLow)
      (p2 : 7351024368+2942*zDen+21917*degY+29743*nThree-9757*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c10m1 (b0 : 4*zDen+512≤ degY) (b1 : degY=2048) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 7351024368-9130*zDen+21917*degY+49400*nThree+32357*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow)
      (p1 : 88317324608-105988*zDen+263501*degY+356608*nThree+303300*nOne ≤ 100816*(degK-4*db-2*dt)+94892*(degU-db-dt)+9096*(degR-db)+662508*nLow)
      (p2 : 7351024368-9130*zDen+21917*degY+29743*nThree-9757*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c11m0 (b0 : 4*zDen+512≤ degY) (b1 : degY=2560) (b2 : zDen=512) (b3 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 7328129088+2942*zDen+21917*degY+49400*nThree+32357*nOne ≤ 5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow)
      (p1 : 146966644736+62956*zDen+439513*degY+594350*nThree+505548*nOne ≤ 108216*(degK-4*db-2*dt)+277586*(degU-db-dt)+134038*(degR-db)+1104032*nLow)
      (p2 : 88093952256+36792*zDen+263397*degY+356840*nThree ≤ 65066*(degK-4*db-2*dt)+166512*(degU-db-dt)+80776*(degR-db)+336696*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c11m1 (b0 : 4*zDen+512≤ degY) (b1 : degY=2560) (b2 : zDen=512) (b3 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 7328129088-9130*zDen+21917*degY+49400*nThree+32357*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow)
      (p1 : 146966644736-175508*zDen+439513*degY+594350*nThree+505548*nOne ≤ 167832*(degK-4*db-2*dt)+158354*(degU-db-dt)+14806*(degR-db)+1104032*nLow)
      (p2 : 88093952256-106824*zDen+263397*degY+356840*nThree ≤ 100970*(degK-4*db-2*dt)+94704*(degU-db-dt)+8968*(degR-db)+336696*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c12m0 (b0 : 4*zDen+512≤ degY) (b1 : 3072≤ degY) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne ≤ 21622*(degK-4*db-2*dt)+55624*(degU-db-dt)+26776*(degR-db)+207256*nLow)
      (p1 : 14695635712+6285*zDen+43964*degY+54850*nThree+59572*nOne ≤ 10814*(degK-4*db-2*dt)+27775*(degU-db-dt)+13355*(degR-db)+119137*nLow)
      (p2 : 29302119424+11948*zDen+87815*degY+119040*nThree-30784*nOne ≤ 21626*(degK-4*db-2*dt)+55672*(degU-db-dt)+26792*(degR-db)+72200*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c12m1 (b0 : 4*zDen+512≤ degY) (b1 : 3072≤ degY) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne ≤ 33646*(degK-4*db-2*dt)+31576*(degU-db-dt)+2728*(degR-db)+207256*nLow)
      (p1 : 14695635712-17547*zDen+43964*degY+54850*nThree+59572*nOne ≤ 16772*(degK-4*db-2*dt)+15859*(degU-db-dt)+1439*(degR-db)+119137*nLow)
      (p2 : 29302119424-36244*zDen+87815*degY+119040*nThree-30784*nOne ≤ 33674*(degK-4*db-2*dt)+31576*(degU-db-dt)+2696*(degR-db)+72200*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c13m0 (b0 : 4*zDen+1024≤ degY) (b1 : degY=1024) (b2 : zDen=0) (b3 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 14750963216+6202*zDen+43917*degY+98800*nThree+64714*nOne ≤ 10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+100828*nLow)
      (p1 : 295193323840+124624*zDen+878403*degY+1097004*nThree+1191444*nOne ≤ 217332*(degK-4*db-2*dt)+553404*(degU-db-dt)+267768*(degR-db)+2382752*nLow)
      (p2 : 14750963216+6202*zDen+43917*degY+59488*nThree-19592*nOne ≤ 10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+35152*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c13m1 (b0 : 4*zDen+1024≤ degY) (b1 : degY=1024) (b2 : zDen=0) (b3 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 14750963216-17702*zDen+43917*degY+98800*nThree+64714*nOne ≤ 16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+100828*nLow)
      (p1 : 295193323840-353168*zDen+878403*degY+1097004*nThree+1191444*nOne ≤ 336780*(degK-4*db-2*dt)+314508*(degU-db-dt)+28872*(degR-db)+2382752*nLow)
      (p2 : 14750963216-17702*zDen+43917*degY+59488*nThree-19592*nOne ≤ 16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+35152*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c14m0 (b0 : 4*zDen+1024≤ degY) (b1 : degY=2048) (b2 : zDen=0) (b3 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 14725769216+6202*zDen+43917*degY+98800*nThree+64714*nOne ≤ 10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+100828*nLow)
      (p1 : 14725769216+6202*zDen+43917*degY+59520*nThree+25622*nOne ≤ 10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+77086*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c14m1 (b0 : 4*zDen+1024≤ degY) (b1 : degY=2048) (b2 : zDen=0) (b3 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 14725769216-17702*zDen+43917*degY+98800*nThree+64714*nOne ≤ 16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+100828*nLow)
      (p1 : 14725769216-17702*zDen+43917*degY+59520*nThree+25622*nOne ≤ 16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+77086*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c15m0 (b0 : 4*zDen+2048≤ degY) (b1 : degY=2048) (b2 : zDen=0) (b3 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 14726491664+5954*zDen+43867*degY+98800*nThree+64714*nOne ≤ 10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+100812*nLow)
      (p1 : 14726520166+5954*zDen+43867*degY+59520*nThree+25622*nOne ≤ 10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+77070*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c15m1 (b0 : 4*zDen+2048≤ degY) (b1 : degY=2048) (b2 : zDen=0) (b3 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 14726491664-18238*zDen+43867*degY+98800*nThree+64714*nOne ≤ 16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+100812*nLow)
      (p1 : 14726520166-18238*zDen+43867*degY+59520*nThree+25622*nOne ≤ 16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+77070*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c16m0 (b0 : 4*zDen+1024≤ degY) (b1 : 3072≤ degY) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 29304926208+11792*zDen+87775*degY+197600*nThree+129428*nOne ≤ 21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+201712*nLow)
      (p1 : 88135000064+35852*zDen+263339*degY+356608*nThree+303408*nOne ≤ 65122*(degK-4*db-2*dt)+166224*(degU-db-dt)+80244*(degR-db)+662536*nLow)
      (p2 : 29304926208+11792*zDen+87775*degY+118976*nThree-39336*nOne ≤ 21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+70196*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c16m1 (b0 : 4*zDen+1024≤ degY) (b1 : 3072≤ degY) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 29304926208-36688*zDen+87775*degY+197600*nThree+129428*nOne ≤ 33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+201712*nLow)
      (p1 : 88135000064-109300*zDen+263339*degY+356608*nThree+303408*nOne ≤ 101410*(degK-4*db-2*dt)+93648*(degU-db-dt)+7668*(degR-db)+662536*nLow)
      (p2 : 29304926208-36688*zDen+87775*degY+118976*nThree-39336*nOne ≤ 33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+70196*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree

  | pe (w : PERows49 db dt degR zDen degK degU degY nLow nOne nThree) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree

abbrev Grows48 := GrowsMove48 0 0

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
