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
      (p1 : 88668995072+30744*zDen+75341*degY+354196*nThree+388284*nOne ≤ 65160*(degK-4*db-2*dt)+166324*(degU-db-dt)+83608*(degR-db)+602336*nLow)
      (p2 : 887237406720+309096*zDen+753599*degY+3566088*nThree+3028992*nOne ≤ 651090*(degK-4*db-2*dt)+1662192*(degU-db-dt)+836112*(degR-db)+6621144*nLow)
      (p3 : 88668995072+30744*zDen+75341*degY+356796*nThree+62492*nOne ≤ 65160*(degK-4*db-2*dt)+166324*(degU-db-dt)+83608*(degR-db)+403548*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c3m1 (b0 : 4*zDen+128≤ degY) (b1 : degY≤8320) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne ≤ 98742*(degK-4*db-2*dt)+99288*(degU-db-dt)+14532*(degR-db)+605136*nLow)
      (p1 : 88668995072-116808*zDen+75341*degY+354196*nThree+388284*nOne ≤ 102048*(degK-4*db-2*dt)+92548*(degU-db-dt)+9832*(degR-db)+602336*nLow)
      (p2 : 887237406720-1165752*zDen+753599*degY+3566088*nThree+3028992*nOne ≤ 1019802*(degK-4*db-2*dt)+924768*(degU-db-dt)+98688*(degR-db)+6621144*nLow)
      (p3 : 88668995072-116808*zDen+75341*degY+356796*nThree+62492*nOne ≤ 102048*(degK-4*db-2*dt)+92548*(degU-db-dt)+9832*(degR-db)+403548*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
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
      (p2 : 22167510950400+9005100*zDen+18462723*degY+89152500*nThree+75849600*nOne ≤ 16335900*(degK-4*db-2*dt)+41431300*(degU-db-dt)+20199100*(degR-db)+165618500*nLow)
      (p3 : 7388558710600+2999100*zDen+6153981*degY+29730700*nThree+8651600*nOne ≤ 5445800*(degK-4*db-2*dt)+13811500*(degU-db-dt)+6733000*(degR-db)+37295500*nLow)
      (p4 : 11084357393100+4506100*zDen+9230457*degY+44412100*nThree+48383200*nOne ≤ 8167950*(degK-4*db-2*dt)+20714950*(degU-db-dt)+10099000*(degR-db)+96757600*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c5m1 (b0 : 4*zDen+256≤ degY) (b1 : degY≤4352) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 184155799450-203175*zDen+115518*degY+737900*nThree+516825*nOne ≤ 210050*(degK-4*db-2*dt)+198175*(degU-db-dt)+25700*(degR-db)+962625*nLow)
      (p1 : 7351002479800-9661000*zDen+3133333*degY+49400000*nThree+32357000*nOne ≤ 8535250*(degK-4*db-2*dt)+7632600*(degU-db-dt)+584700*(degR-db)+64717000*nLow)
      (p2 : 22167510950400-27069300*zDen+18462723*degY+89152500*nThree+75849600*nOne ≤ 25354500*(degK-4*db-2*dt)+23394100*(degU-db-dt)+2161900*(degR-db)+165618500*nLow)
      (p3 : 7388558710600-9027300*zDen+6153981*degY+29730700*nThree+8651600*nOne ≤ 8452400*(degK-4*db-2*dt)+7798300*(degU-db-dt)+719800*(degR-db)+37295500*nLow)
      (p4 : 11084357393100-13527500*zDen+9230457*degY+44412100*nThree+48383200*nOne ≤ 12676350*(degK-4*db-2*dt)+11698150*(degU-db-dt)+1082200*(degR-db)+96757600*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c6m0 (b0 : 4*zDen+256≤ degY) (b1 : 4608≤ degY) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 43681099008+20738*zDen+132556*degY+177098*nThree+123260*nOne ≤ 32969*(degK-4*db-2*dt)+82296*(degU-db-dt)+40278*(degR-db)+229476*nLow)
      (p1 : 290519740928+112520*zDen+877601*degY+1976000*nThree+1294280*nOne ≤ 216682*(degK-4*db-2*dt)+554672*(degU-db-dt)+264288*(degR-db)+2588592*nLow)
      (p2 : 292719801344+119044*zDen+878183*degY+1188700*nThree+1011144*nOne ≤ 216116*(degK-4*db-2*dt)+555836*(degU-db-dt)+267116*(degR-db)+2208132*nLow)
      (p3 : 29253528064+11928*zDen+87833*degY+118920*nThree+34056*nOne ≤ 21640*(degK-4*db-2*dt)+55588*(degU-db-dt)+26656*(degR-db)+148648*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c6m1 (b0 : 4*zDen+256≤ degY) (b1 : 4608≤ degY) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 43681099008-48190*zDen+132556*degY+177098*nThree+123260*nOne ≤ 50201*(degK-4*db-2*dt)+47832*(degU-db-dt)+5814*(degR-db)+229476*nLow)
      (p1 : 290519740928-379480*zDen+877601*degY+1976000*nThree+1294280*nOne ≤ 339682*(degK-4*db-2*dt)+308672*(degU-db-dt)+18288*(degR-db)+2588592*nLow)
      (p2 : 292719801344-364316*zDen+878183*degY+1188700*nThree+1011144*nOne ≤ 336956*(degK-4*db-2*dt)+314156*(degU-db-dt)+25436*(degR-db)+2208132*nLow)
      (p3 : 29253528064-36360*zDen+87833*degY+118920*nThree+34056*nOne ≤ 33712*(degK-4*db-2*dt)+31444*(degU-db-dt)+2512*(degR-db)+148648*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c7m0 (b0 : 4*zDen+512≤ degY) (b1 : degY=512) (b2 : zDen=0) (b3 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 14755819024+5756*zDen+43803*degY+98800*nThree+64714*nOne ≤ 10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+100856*nLow)
      (p1 : 29482247200+11468*zDen+87609*degY+118064*nThree+57984*nOne ≤ 22018*(degK-4*db-2*dt)+54888*(degU-db-dt)+27528*(degR-db)+129548*nLow)
      (p2 : 147702161880+58102*zDen+438097*degY+594350*nThree+505528*nOne ≤ 108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1104060*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c7m1 (b0 : 4*zDen+512≤ degY) (b1 : degY=512) (b2 : zDen=0) (b3 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 14755819024-18532*zDen+43803*degY+98800*nThree+64714*nOne ≤ 16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+100856*nLow)
      (p1 : 29482247200-36916*zDen+87609*degY+118064*nThree+57984*nOne ≤ 34114*(degK-4*db-2*dt)+30696*(degU-db-dt)+3336*(degR-db)+129548*nLow)
      (p2 : 147702161880-184490*zDen+438097*degY+594350*nThree+505528*nOne ≤ 169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1104060*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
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
      (p1 : 87580921856+35248*zDen+263225*degY+354196*nThree+174616*nOne ≤ 66074*(degK-4*db-2*dt)+164376*(degU-db-dt)+81640*(degR-db)+388404*nLow)
      (p2 : 146966644736+62956*zDen+439513*degY+594350*nThree+505548*nOne ≤ 108216*(degK-4*db-2*dt)+277586*(degU-db-dt)+134038*(degR-db)+1104032*nLow)
      (p3 : 88093952256+36792*zDen+263397*degY+356840*nThree ≤ 65066*(degK-4*db-2*dt)+166512*(degU-db-dt)+80776*(degR-db)+336696*nLow)
      (p4 : 146867388416+60898*zDen+438833*degY+595218*nThree+871460*nOne ≤ 108406*(degK-4*db-2*dt)+277222*(degU-db-dt)+134758*(degR-db)+1385792*nLow)
      (p5 : 88197557504+38072*zDen+263783*degY+355296*nThree+387064*nOne ≤ 64912*(degK-4*db-2*dt)+166612*(degU-db-dt)+80384*(degR-db)+774088*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c11m1 (b0 : 4*zDen+512≤ degY) (b1 : degY=2560) (b2 : zDen=512) (b3 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 7328129088-9130*zDen+21917*degY+49400*nThree+32357*nOne ≤ 8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow)
      (p1 : 87580921856-110096*zDen+263225*degY+354196*nThree+174616*nOne ≤ 102410*(degK-4*db-2*dt)+91704*(degU-db-dt)+8968*(degR-db)+388404*nLow)
      (p2 : 146966644736-175508*zDen+439513*degY+594350*nThree+505548*nOne ≤ 167832*(degK-4*db-2*dt)+158354*(degU-db-dt)+14806*(degR-db)+1104032*nLow)
      (p3 : 88093952256-106824*zDen+263397*degY+356840*nThree ≤ 100970*(degK-4*db-2*dt)+94704*(degU-db-dt)+8968*(degR-db)+336696*nLow)
      (p4 : 146867388416-179006*zDen+438833*degY+595218*nThree+871460*nOne ≤ 168382*(degK-4*db-2*dt)+157270*(degU-db-dt)+14806*(degR-db)+1385792*nLow)
      (p5 : 88197557504-104680*zDen+263783*degY+355296*nThree+387064*nOne ≤ 100600*(degK-4*db-2*dt)+95236*(degU-db-dt)+9008*(degR-db)+774088*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c12m0 (b0 : 4*zDen+512≤ degY) (b1 : 3072≤ degY) (b2 : 8*zDen+2*degK-4*degU-4*degR≤0)
      (p0 : 29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne ≤ 21622*(degK-4*db-2*dt)+55624*(degU-db-dt)+26776*(degR-db)+207256*nLow)
      (p1 : 14695635712+6285*zDen+43964*degY+54850*nThree+59572*nOne ≤ 10814*(degK-4*db-2*dt)+27775*(degU-db-dt)+13355*(degR-db)+119137*nLow)
      (p2 : 87501512704+34856*zDen+263391*degY+354196*nThree+174864*nOne ≤ 66024*(degK-4*db-2*dt)+164420*(degU-db-dt)+81436*(degR-db)+388348*nLow)
      (p3 : 7340738048+3077*zDen+21969*degY+29760*nThree+12811*nOne ≤ 5412*(degK-4*db-2*dt)+13885*(degU-db-dt)+6678*(degR-db)+38535*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c12m1 (b0 : 4*zDen+512≤ degY) (b1 : 3072≤ degY) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne ≤ 33646*(degK-4*db-2*dt)+31576*(degU-db-dt)+2728*(degR-db)+207256*nLow)
      (p1 : 14695635712-17547*zDen+43964*degY+54850*nThree+59572*nOne ≤ 16772*(degK-4*db-2*dt)+15859*(degU-db-dt)+1439*(degR-db)+119137*nLow)
      (p2 : 87501512704-110392*zDen+263391*degY+354196*nThree+174864*nOne ≤ 102336*(degK-4*db-2*dt)+91796*(degU-db-dt)+8812*(degR-db)+388348*nLow)
      (p3 : 7340738048-8899*zDen+21969*degY+29760*nThree+12811*nOne ≤ 8406*(degK-4*db-2*dt)+7897*(degU-db-dt)+690*(degR-db)+38535*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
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
      (p1 : 14632542208+6020*zDen+43928*degY+59032*nThree+29454*nOne ≤ 10941*(degK-4*db-2*dt)+27580*(degU-db-dt)+13438*(degR-db)+64774*nLow)
      (p2 : 88135000064+35852*zDen+263339*degY+356608*nThree+303408*nOne ≤ 65122*(degK-4*db-2*dt)+166224*(degU-db-dt)+80244*(degR-db)+662536*nLow)
      (p3 : 29304926208+11792*zDen+87775*degY+118976*nThree-39336*nOne ≤ 21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+70196*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | c16m1 (b0 : 4*zDen+1024≤ degY) (b1 : 3072≤ degY) (b2 : 0≤8*zDen+2*degK-4*degU-4*degR)
      (p0 : 29304926208-36688*zDen+87775*degY+197600*nThree+129428*nOne ≤ 33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+201712*nLow)
      (p1 : 14632542208-18028*zDen+43928*degY+59032*nThree+29454*nOne ≤ 16953*(degK-4*db-2*dt)+15556*(degU-db-dt)+1414*(degR-db)+64774*nLow)
      (p2 : 88135000064-109300*zDen+263339*degY+356608*nThree+303408*nOne ≤ 101410*(degK-4*db-2*dt)+93648*(degU-db-dt)+7668*(degR-db)+662536*nLow)
      (p3 : 29304926208-36688*zDen+87775*degY+118976*nThree-39336*nOne ≤ 33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+70196*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree

  | pep1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 28622004608+16132*zDen+89185*degY+128576*nThree+64104*nOne ≤ 21120*(degK-4*db-2*dt)+56628*(degU-db-dt)+17912*(degR-db)+173776*nLow)
      (row1 : 85134181888+64336*zDen+271889*degY+592800*nThree+386636*nOne ≤ 60602*(degK-4*db-2*dt)+175600*(degU-db-dt)+55572*(degR-db)+773612*nLow)
      (row2 : 286343831552+161824*zDen+891917*degY+1180660*nThree+1294060*nOne ≤ 214404*(degK-4*db-2*dt)+559432*(degU-db-dt)+172484*(degR-db)+2282304*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 28622004608+1476*zDen+89185*degY+128576*nThree+64104*nOne ≤ 24784*(degK-4*db-2*dt)+49300*(degU-db-dt)+10584*(degR-db)+173776*nLow)
      (row1 : 85134181888+26960*zDen+271889*degY+592800*nThree+386636*nOne ≤ 69946*(degK-4*db-2*dt)+156912*(degU-db-dt)+36884*(degR-db)+773612*nLow)
      (row2 : 286343831552+15392*zDen+891917*degY+1180660*nThree+1294060*nOne ≤ 251012*(degK-4*db-2*dt)+486216*(degU-db-dt)+99268*(degR-db)+2282304*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 266810422272+148584*zDen+205298*degY+1321308*nThree+841068*nOne ≤ 202164*(degK-4*db-2*dt)+485604*(degU-db-dt)+162456*(degR-db)+1595100*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 266810422272+9384*zDen+205298*degY+1321308*nThree+841068*nOne ≤ 236964*(degK-4*db-2*dt)+416004*(degU-db-dt)+92856*(degR-db)+1595100*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 87183282688+47524*zDen+266709*degY+446472*nThree+281016*nOne ≤ 65896*(degK-4*db-2*dt)+164676*(degU-db-dt)+51528*(degR-db)+540008*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 87183282688+2276*zDen+266709*degY+446472*nThree+281016*nOne ≤ 77208*(degK-4*db-2*dt)+142052*(degU-db-dt)+28904*(degR-db)+540008*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29577544068000+15651600*zDen+22726216*degY+146812800*nThree+90544800*nOne ≤ 22761000*(degK-4*db-2*dt)+53302400*(degU-db-dt)+16843600*(degR-db)+176542000*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29577544068000+86800*zDen+22726216*degY+146812800*nThree+90544800*nOne ≤ 26652200*(degK-4*db-2*dt)+45520000*(degU-db-dt)+9061200*(degR-db)+176542000*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 290779615744+155792*zDen+888295*degY+1976000*nThree+1291260*nOne ≤ 220920*(degK-4*db-2*dt)+546228*(degU-db-dt)+169812*(degR-db)+2582464*nLow)
      (row1 : 293346752000+158856*zDen+887837*degY+1180660*nThree+1257956*nOne ≤ 225188*(degK-4*db-2*dt)+537756*(degU-db-dt)+166496*(degR-db)+2246088*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 290779615744+3856*zDen+888295*degY+1976000*nThree+1291260*nOne ≤ 258904*(degK-4*db-2*dt)+470260*(degU-db-dt)+93844*(degR-db)+2582464*nLow)
      (row1 : 293346752000+6216*zDen+887837*degY+1180660*nThree+1257956*nOne ≤ 263348*(degK-4*db-2*dt)+461436*(degU-db-dt)+90176*(degR-db)+2246088*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29605979328+15660*zDen+88598*degY+148480*nThree+91548*nOne ≤ 22790*(degK-4*db-2*dt)+53352*(degU-db-dt)+16844*(degR-db)+176016*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29605979328+108*zDen+88598*degY+148480*nThree+91548*nOne ≤ 26678*(degK-4*db-2*dt)+45576*(degU-db-dt)+9068*(degR-db)+176016*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29581684736+15660*zDen+88598*degY+148824*nThree+92268*nOne ≤ 22790*(degK-4*db-2*dt)+53352*(degU-db-dt)+16844*(degR-db)+176016*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29581684736+108*zDen+88598*degY+148824*nThree+92268*nOne ≤ 26678*(degK-4*db-2*dt)+45576*(degU-db-dt)+9068*(degR-db)+176016*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29528636032+15976*zDen+88683*degY+148824*nThree+95588*nOne ≤ 22640*(degK-4*db-2*dt)+53652*(degU-db-dt)+17072*(degR-db)+180064*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29528636032+552*zDen+88683*degY+148824*nThree+95588*nOne ≤ 26496*(degK-4*db-2*dt)+45940*(degU-db-dt)+9360*(degR-db)+180064*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29497756672+16300*zDen+88763*degY+148824*nThree+93620*nOne ≤ 22588*(degK-4*db-2*dt)+53692*(degU-db-dt)+17076*(degR-db)+179996*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29497756672+1004*zDen+88763*degY+148824*nThree+93620*nOne ≤ 26412*(degK-4*db-2*dt)+46044*(degU-db-dt)+9428*(degR-db)+179996*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29417623552+16300*zDen+88763*degY+148824*nThree+93620*nOne ≤ 22588*(degK-4*db-2*dt)+53692*(degU-db-dt)+17076*(degR-db)+179996*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29417623552+1004*zDen+88763*degY+148824*nThree+93620*nOne ≤ 26412*(degK-4*db-2*dt)+46044*(degU-db-dt)+9428*(degR-db)+179996*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29566870560+16584*zDen+88848*degY+155084*nThree+92084*nOne ≤ 22622*(degK-4*db-2*dt)+53688*(degU-db-dt)+16964*(degR-db)+177284*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29566870560+1416*zDen+88848*degY+155084*nThree+92084*nOne ≤ 26414*(degK-4*db-2*dt)+46104*(degU-db-dt)+9380*(degR-db)+177284*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29509517952+15988*zDen+88727*degY+146812*nThree+90844*nOne ≤ 22624*(degK-4*db-2*dt)+53684*(degU-db-dt)+16912*(degR-db)+177284*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29509517952+628*zDen+88727*degY+146812*nThree+90844*nOne ≤ 26464*(degK-4*db-2*dt)+46004*(degU-db-dt)+9232*(degR-db)+177284*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88323577856+47876*zDen+266255*degY+446472*nThree+281016*nOne ≤ 67792*(degK-4*db-2*dt)+161060*(degU-db-dt)+50332*(degR-db)+540184*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pep15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88323577856+1924*zDen+266255*degY+446472*nThree+281016*nOne ≤ 79280*(degK-4*db-2*dt)+138084*(degU-db-dt)+27356*(degR-db)+540184*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 856026596608+1128460*zDen+2711238*degY+4154540*nThree+3018124*nOne ≤ 668774*(degK-4*db-2*dt)+1627256*(degU-db-dt)+1027316*(degR-db)+5982928*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 856026596608+419724*zDen+2711238*degY+4154540*nThree+3018124*nOne ≤ 845958*(degK-4*db-2*dt)+1272888*(degU-db-dt)+672948*(degR-db)+5982928*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 4441933101056+5259740*zDen+2706759*degY+22197340*nThree+13982680*nOne ≤ 3388210*(degK-4*db-2*dt)+8049600*(degU-db-dt)+5442320*(degR-db)+26722640*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 4441933101056+1863900*zDen+2706759*degY+22197340*nThree+13982680*nOne ≤ 4237170*(degK-4*db-2*dt)+6351680*(degU-db-dt)+3744400*(degR-db)+26722640*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 8884361837600+10653600*zDen+5534736*degY+38362800*nThree+21199600*nOne ≤ 6621600*(degK-4*db-2*dt)+16398000*(degU-db-dt)+10815600*(degR-db)+53341200*nLow)
      (row1 : 8855231427200+10619600*zDen-4237480*degY+59280000*nThree+38733200*nOne ≤ 6618400*(degK-4*db-2*dt)+16443600*(degU-db-dt)+10822800*(degR-db)+77503200*nLow)
      (row2 : 296324189035200+356123600*zDen+184105696*degY+1180660000*nThree+1277569200*nOne ≤ 220873600*(degK-4*db-2*dt)+546493200*(degU-db-dt)+359263200*(degR-db)+2265809600*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 8884361837600+2768800*zDen+5534736*degY+38362800*nThree+21199600*nOne ≤ 8592800*(degK-4*db-2*dt)+12455600*(degU-db-dt)+6873200*(degR-db)+53341200*nLow)
      (row1 : 8855231427200+2645200*zDen-4237480*degY+59280000*nThree+38733200*nOne ≤ 8612000*(degK-4*db-2*dt)+12456400*(degU-db-dt)+6835600*(degR-db)+77503200*nLow)
      (row2 : 296324189035200+93102800*zDen+184105696*degY+1180660000*nThree+1277569200*nOne ≤ 286628800*(degK-4*db-2*dt)+414982800*(degU-db-dt)+227752800*(degR-db)+2265809600*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 8771793253888+10862668*zDen+26701314*degY+43862196*nThree+27887668*nOne ≤ 6623036*(degK-4*db-2*dt)+16395132*(degU-db-dt)+10595872*(degR-db)+53246360*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 8771793253888+2930828*zDen+26701314*degY+43862196*nThree+27887668*nOne ≤ 8605996*(degK-4*db-2*dt)+12429212*(degU-db-dt)+6629952*(degR-db)+53246360*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 887399958580+1066180*zDen+2655255*degY+4444016*nThree+2871132*nOne ≤ 658940*(degK-4*db-2*dt)+1646924*(degU-db-dt)+1078800*(degR-db)+5411520*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 887399958580+252612*zDen+2655255*degY+4444016*nThree+2871132*nOne ≤ 862332*(degK-4*db-2*dt)+1240140*(degU-db-dt)+672016*(degR-db)+5411520*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88667532800+106592*zDen+265594*degY+444392*nThree+276660*nOne ≤ 65972*(degK-4*db-2*dt)+164588*(degU-db-dt)+107868*(degR-db)+537148*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88667532800+25504*zDen+265594*degY+444392*nThree+276660*nOne ≤ 86244*(degK-4*db-2*dt)+124044*(degU-db-dt)+67324*(degR-db)+537148*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88566002944+106640*zDen+265598*degY+444392*nThree+274968*nOne ≤ 65960*(degK-4*db-2*dt)+164548*(degU-db-dt)+107844*(degR-db)+537076*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88566002944+25552*zDen+265598*degY+444392*nThree+274968*nOne ≤ 86232*(degK-4*db-2*dt)+124004*(degU-db-dt)+67300*(degR-db)+537076*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88433698944+106640*zDen+265598*degY+444392*nThree+274968*nOne ≤ 65960*(degK-4*db-2*dt)+164548*(degU-db-dt)+107844*(degR-db)+537076*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88433698944+25552*zDen+265598*degY+444392*nThree+274968*nOne ≤ 86232*(degK-4*db-2*dt)+124004*(degU-db-dt)+67300*(degR-db)+537076*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 2941862978560+3600432*zDen+8869223*degY+14049652*nThree+10045752*nOne ≤ 2196412*(degK-4*db-2*dt)+5487980*(degU-db-dt)+3550232*(degR-db)+19926556*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 2941862978560+888688*zDen+8869223*degY+14049652*nThree+10045752*nOne ≤ 2874348*(degK-4*db-2*dt)+4132108*(degU-db-dt)+2194360*(degR-db)+19926556*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 882514853888+1080024*zDen+2660753*degY+4214896*nThree+3018124*nOne ≤ 658964*(degK-4*db-2*dt)+1646476*(degU-db-dt)+1065068*(degR-db)+5982528*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 882514853888+266456*zDen+2660753*degY+4214896*nThree+3018124*nOne ≤ 862356*(degK-4*db-2*dt)+1239692*(degU-db-dt)+658284*(degR-db)+5982528*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 295425864000+357012*zDen+886416*degY+1595016*nThree+942156*nOne ≤ 221382*(degK-4*db-2*dt)+546440*(degU-db-dt)+356596*(degR-db)+1805152*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 295425864000+89108*zDen+886416*degY+1595016*nThree+942156*nOne ≤ 288358*(degK-4*db-2*dt)+412488*(degU-db-dt)+222644*(degR-db)+1805152*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 294921984000+357012*zDen+886416*degY+1554444*nThree+945028*nOne ≤ 221382*(degK-4*db-2*dt)+546440*(degU-db-dt)+356596*(degR-db)+1819316*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 294921984000+89108*zDen+886416*degY+1554444*nThree+945028*nOne ≤ 288358*(degK-4*db-2*dt)+412488*(degU-db-dt)+222644*(degR-db)+1819316*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88422005752+106764*zDen+265684*degY+444460*nThree+291596*nOne ≤ 66228*(degK-4*db-2*dt)+164348*(degU-db-dt)+107256*(degR-db)+545868*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88422005752+25228*zDen+265684*degY+444460*nThree+291596*nOne ≤ 86612*(degK-4*db-2*dt)+123580*(degU-db-dt)+66488*(degR-db)+545868*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 882587181056+1072344*zDen+2658809*degY+4282836*nThree+2972068*nOne ≤ 661038*(degK-4*db-2*dt)+1643128*(degU-db-dt)+1068072*(degR-db)+5937272*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 882587181056+257432*zDen+2658809*degY+4282836*nThree+2972068*nOne ≤ 864766*(degK-4*db-2*dt)+1235672*(degU-db-dt)+660616*(degR-db)+5937272*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee19m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row0 : 29146375424-10008*zDen+84876*degY+148884*nThree+94292*nOne ≤ 24716*(degK-4*db-2*dt)+49432*(degU-db-dt)+8700*(degR-db)+178068*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee20m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row0 : 29606410687200-8318400*zDen+19366184*degY+146812800*nThree+90844400*nOne ≤ 24703200*(degK-4*db-2*dt)+49406400*(degU-db-dt)+9615200*(degR-db)+177165200*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree
  | pee21m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row0 : 293048792064-90700*zDen+850106*degY+1468128*nThree+908444*nOne ≤ 247032*(degK-4*db-2*dt)+494064*(degU-db-dt)+89520*(degR-db)+1771652*nLow) : GrowsMove48 db dt degR zDen degK degU degY nLow nOne nThree

abbrev Grows48 := GrowsMove48 0 0

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
