import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option Elab.async false
set_option autoImplicit false

inductive PERows49 (db dt degR zDen degK degU degY nLow nOne nThree:ℚ) : Prop where
  | pep1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 85989725824+45276*zDen+266716*degY+356704*nThree+284632*nOne ≤ 63570*(degK-4*db-2*dt)+169504*(degU-db-dt)+54072*(degR-db)+654056*nLow)
      (row1 : 28630391424+15488*zDen+89020*degY+118996*nThree+25532*nOne ≤ 21300*(degK-4*db-2*dt)+56332*(degU-db-dt)+17724*(degR-db)+138996*nLow)
      (row2 : 286343831552+161824*zDen+891917*degY+1180660*nThree+1294060*nOne ≤ 214404*(degK-4*db-2*dt)+559432*(degU-db-dt)+172484*(degR-db)+2282304*nLow)
      (row3 : 284077003648+215284*zDen+906363*degY+1976000*nThree+1289512*nOne ≤ 201734*(degK-4*db-2*dt)+584776*(degU-db-dt)+185248*(degR-db)+2579072*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 85989725824+28*zDen+266716*degY+356704*nThree+284632*nOne ≤ 74882*(degK-4*db-2*dt)+146880*(degU-db-dt)+31448*(degR-db)+654056*nLow)
      (row1 : 28630391424+576*zDen+89020*degY+118996*nThree+25532*nOne ≤ 25028*(degK-4*db-2*dt)+48876*(degU-db-dt)+10268*(degR-db)+138996*nLow)
      (row2 : 286343831552+15392*zDen+891917*degY+1180660*nThree+1294060*nOne ≤ 251012*(degK-4*db-2*dt)+486216*(degU-db-dt)+99268*(degR-db)+2282304*nLow)
      (row3 : 284077003648+90868*zDen+906363*degY+1976000*nThree+1289512*nOne ≤ 232838*(degK-4*db-2*dt)+522568*(degU-db-dt)+123040*(degR-db)+2579072*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 266810422272+148584*zDen+205298*degY+1321308*nThree+841068*nOne ≤ 202164*(degK-4*db-2*dt)+485604*(degU-db-dt)+162456*(degR-db)+1595100*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 266810422272+9384*zDen+205298*degY+1321308*nThree+841068*nOne ≤ 236964*(degK-4*db-2*dt)+416004*(degU-db-dt)+92856*(degR-db)+1595100*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 290859805184+154256*zDen+887872*degY+1484536*nThree+723088*nOne ≤ 221648*(degK-4*db-2*dt)+544716*(degU-db-dt)+168700*(degR-db)+1782064*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 290859805184+1680*zDen+887872*degY+1484536*nThree+723088*nOne ≤ 259792*(degK-4*db-2*dt)+468428*(degU-db-dt)+92412*(degR-db)+1782064*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 295658092316000+155130400*zDen+227725036*degY+1539950000*nThree+550841600*nOne ≤ 227492200*(degK-4*db-2*dt)+533022400*(degU-db-dt)+168382000*(degR-db)+1538848400*nLow)
      (row1 : 8892873724000+4911200*zDen+6773136*degY+35671200*nThree+29461200*nOne ≤ 6818800*(degK-4*db-2*dt)+16009200*(degU-db-dt)+5083600*(degR-db)+65516800*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 295658092316000-946400*zDen+227725036*degY+1539950000*nThree+550841600*nOne ≤ 266511400*(degK-4*db-2*dt)+454984000*(degU-db-dt)+90343600*(degR-db)+1538848400*nLow)
      (row1 : 8892873724000+309600*zDen+6773136*degY+35671200*nThree+29461200*nOne ≤ 7969200*(degK-4*db-2*dt)+13708400*(degU-db-dt)+2782800*(degR-db)+65516800*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 87966045696+47028*zDen+266212*degY+355916*nThree+83132*nOne ≤ 67486*(degK-4*db-2*dt)+161672*(degU-db-dt)+50292*(degR-db)+422272*nLow)
      (row1 : 290779615744+155792*zDen+888295*degY+1976000*nThree+1291260*nOne ≤ 220920*(degK-4*db-2*dt)+546228*(degU-db-dt)+169812*(degR-db)+2582464*nLow)
      (row2 : 293346752000+158856*zDen+887837*degY+1180660*nThree+1257956*nOne ≤ 225188*(degK-4*db-2*dt)+537756*(degU-db-dt)+166496*(degR-db)+2246088*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 87966045696+1012*zDen+266212*degY+355916*nThree+83132*nOne ≤ 78990*(degK-4*db-2*dt)+138664*(degU-db-dt)+27284*(degR-db)+422272*nLow)
      (row1 : 290779615744+3856*zDen+888295*degY+1976000*nThree+1291260*nOne ≤ 258904*(degK-4*db-2*dt)+470260*(degU-db-dt)+93844*(degR-db)+2582464*nLow)
      (row2 : 293346752000+6216*zDen+887837*degY+1180660*nThree+1257956*nOne ≤ 263348*(degK-4*db-2*dt)+461436*(degU-db-dt)+90176*(degR-db)+2246088*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 296355491732+157372*zDen+886032*degY+1511940*nThree+697064*nOne ≤ 227640*(degK-4*db-2*dt)+532964*(degU-db-dt)+168468*(degR-db)+1730832*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 296355491732+1980*zDen+886032*degY+1511940*nThree+697064*nOne ≤ 266488*(degK-4*db-2*dt)+455268*(degU-db-dt)+90772*(degR-db)+1730832*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29581684736+15660*zDen+88598*degY+148824*nThree+92268*nOne ≤ 22790*(degK-4*db-2*dt)+53352*(degU-db-dt)+16844*(degR-db)+176016*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29581684736+108*zDen+88598*degY+148824*nThree+92268*nOne ≤ 26678*(degK-4*db-2*dt)+45576*(degU-db-dt)+9068*(degR-db)+176016*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 295615623552+160700*zDen+886908*degY+1485268*nThree+710080*nOne ≤ 226084*(degK-4*db-2*dt)+535900*(degU-db-dt)+170732*(degR-db)+1744156*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 295615623552+6652*zDen+886908*degY+1485268*nThree+710080*nOne ≤ 264596*(degK-4*db-2*dt)+458876*(degU-db-dt)+93708*(degR-db)+1744156*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29497756672+16300*zDen+88763*degY+148824*nThree+93620*nOne ≤ 22588*(degK-4*db-2*dt)+53692*(degU-db-dt)+17076*(degR-db)+179996*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29497756672+1004*zDen+88763*degY+148824*nThree+93620*nOne ≤ 26412*(degK-4*db-2*dt)+46044*(degU-db-dt)+9428*(degR-db)+179996*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 294562407680+165640*zDen+888255*degY+1485116*nThree+686060*nOne ≤ 225448*(degK-4*db-2*dt)+537236*(degU-db-dt)+170848*(degR-db)+1744660*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 294562407680+13640*zDen+888255*degY+1485116*nThree+686060*nOne ≤ 263448*(degK-4*db-2*dt)+461236*(degU-db-dt)+94848*(degR-db)+1744660*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 294526789632+163468*zDen+888429*degY+1536412*nThree+699304*nOne ≤ 225070*(degK-4*db-2*dt)+538104*(degU-db-dt)+168744*(degR-db)+1757900*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 294526789632+11724*zDen+888429*degY+1536412*nThree+699304*nOne ≤ 263006*(degK-4*db-2*dt)+462232*(degU-db-dt)+92872*(degR-db)+1757900*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88744647776+49844*zDen+266546*degY+462904*nThree+237092*nOne ≤ 67830*(degK-4*db-2*dt)+160984*(degU-db-dt)+50896*(degR-db)+534148*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88744647776+4340*zDen+266546*degY+462904*nThree+237092*nOne ≤ 79206*(degK-4*db-2*dt)+138232*(degU-db-dt)+28144*(degR-db)+534148*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29516482560+16584*zDen+88848*degY+154580*nThree+70936*nOne ≤ 22622*(degK-4*db-2*dt)+53688*(degU-db-dt)+16964*(degR-db)+173328*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29516482560+1416*zDen+88848*degY+154580*nThree+70936*nOne ≤ 26414*(degK-4*db-2*dt)+46104*(degU-db-dt)+9380*(degR-db)+173328*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88599860196+48200*zDen+266206*degY+437272*nThree+209372*nOne ≤ 67808*(degK-4*db-2*dt)+160916*(degU-db-dt)+50740*(degR-db)+519668*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88599860196+2184*zDen+266206*degY+437272*nThree+209372*nOne ≤ 79312*(degK-4*db-2*dt)+137908*(degU-db-dt)+27732*(degR-db)+519668*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88323577856+47876*zDen+266255*degY+446472*nThree+281016*nOne ≤ 67792*(degK-4*db-2*dt)+161060*(degU-db-dt)+50332*(degR-db)+540184*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pep15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88323577856+1924*zDen+266255*degY+446472*nThree+281016*nOne ≤ 79280*(degK-4*db-2*dt)+138084*(degU-db-dt)+27356*(degR-db)+540184*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee1m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 28542039606016+37676384*zDen+90129527*degY+143732884*nThree+80110496*nOne ≤ 21898804*(degK-4*db-2*dt)+55003596*(degU-db-dt)+34392012*(degR-db)+178911700*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee1m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 28542039606016+13074912*zDen+90129527*degY+143732884*nThree+80110496*nOne ≤ 28049172*(degK-4*db-2*dt)+42702860*(degU-db-dt)+22091276*(degR-db)+178911700*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee2m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 14810648497664+17543100*zDen+9024211*degY+73233240*nThree+36957300*nOne ≤ 11290040*(degK-4*db-2*dt)+26823940*(degU-db-dt)+18141060*(degR-db)+89539900*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee2m1 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 14810648497664+6228860*zDen+9024211*degY+73233240*nThree+36957300*nOne ≤ 14118600*(degK-4*db-2*dt)+21166820*(degU-db-dt)+12483940*(degR-db)+89539900*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee3m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 87201756160+108672*zDen+269983*degY+440216*nThree+212760*nOne ≤ 69162*(degK-4*db-2*dt)+158480*(degU-db-dt)+103656*(degR-db)+535236*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee3m1 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 87201756160+39680*zDen+269983*degY+440216*nThree+212760*nOne ≤ 86410*(degK-4*db-2*dt)+123984*(degU-db-dt)+69160*(degR-db)+535236*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee4m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 8884982641600+10668400*zDen+5522140*degY+35710800*nThree+13071200*nOne ≤ 6631400*(degK-4*db-2*dt)+16401600*(degU-db-dt)+10783600*(degR-db)+47614800*nLow)
      (row1 : 296324189035200+356123600*zDen+184105696*degY+1180660000*nThree+1277569200*nOne ≤ 220873600*(degK-4*db-2*dt)+546493200*(degU-db-dt)+359263200*(degR-db)+2265809600*nLow)
      (row2 : 29542044909600+35454400*zDen-14119640*degY+197600000*nThree+129229600*nOne ≤ 22038000*(degK-4*db-2*dt)+54764400*(degU-db-dt)+36076000*(degR-db)+258491600*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee4m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 8884982641600+2783600*zDen+5522140*degY+35710800*nThree+13071200*nOne ≤ 8602600*(degK-4*db-2*dt)+12459200*(degU-db-dt)+6841200*(degR-db)+47614800*nLow)
      (row1 : 296324189035200+93102800*zDen+184105696*degY+1180660000*nThree+1277569200*nOne ≤ 286628800*(degK-4*db-2*dt)+414982800*(degU-db-dt)+227752800*(degR-db)+2265809600*nLow)
      (row2 : 29542044909600+8888000*zDen-14119640*degY+197600000*nThree+129229600*nOne ≤ 28679600*(degK-4*db-2*dt)+41481200*(degU-db-dt)+22792800*(degR-db)+258491600*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee5m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 293073820672+362540*zDen+888235*degY+1185540*nThree+433612*nOne ≤ 218608*(degK-4*db-2*dt)+551188*(degU-db-dt)+353648*(degR-db)+1581524*nLow)
      (row1 : 8771793253888+10862668*zDen+26701314*degY+43862196*nThree+27887668*nOne ≤ 6623036*(degK-4*db-2*dt)+16395132*(degU-db-dt)+10595872*(degR-db)+53246360*nLow)
      (row2 : 87145306112+108980*zDen+268916*degY+592800*nThree+387492*nOne ≤ 68690*(degK-4*db-2*dt)+159424*(degU-db-dt)+104168*(degR-db)+775356*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee5m1 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 293073820672+92396*zDen+888235*degY+1185540*nThree+433612*nOne ≤ 286144*(degK-4*db-2*dt)+416116*(degU-db-dt)+218576*(degR-db)+1581524*nLow)
      (row1 : 8771793253888+2930828*zDen+26701314*degY+43862196*nThree+27887668*nOne ≤ 8605996*(degK-4*db-2*dt)+12429212*(degU-db-dt)+6629952*(degR-db)+53246360*nLow)
      (row2 : 87145306112+35508*zDen+268916*degY+592800*nThree+387492*nOne ≤ 87058*(degK-4*db-2*dt)+122688*(degU-db-dt)+67432*(degR-db)+775356*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee6m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 2958488398856+3555168*zDen+8851037*degY+14625024*nThree+7556768*nOne ≤ 2195998*(degK-4*db-2*dt)+5488808*(degU-db-dt)+3596000*(degR-db)+18091724*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee6m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 2958488398856+843872*zDen+8851037*degY+14625024*nThree+7556768*nOne ≤ 2873822*(degK-4*db-2*dt)+4133160*(degU-db-dt)+2240352*(degR-db)+18091724*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee7m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 2956081459200+3554252*zDen+8853314*degY+14626168*nThree+7679424*nOne ≤ 2198600*(degK-4*db-2*dt)+5485204*(degU-db-dt)+3595600*(degR-db)+18215004*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee7m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 2956081459200+851916*zDen+8853314*degY+14626168*nThree+7679424*nOne ≤ 2874184*(degK-4*db-2*dt)+4134036*(degU-db-dt)+2244432*(degR-db)+18215004*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee8m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88566002944+106640*zDen+265598*degY+444392*nThree+274968*nOne ≤ 65960*(degK-4*db-2*dt)+164548*(degU-db-dt)+107844*(degR-db)+537076*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee8m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88566002944+25552*zDen+265598*degY+444392*nThree+274968*nOne ≤ 86232*(degK-4*db-2*dt)+124004*(degU-db-dt)+67300*(degR-db)+537076*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee9m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 884663519616+1072004*zDen+2657126*degY+4389516*nThree+2190664*nOne ≤ 659968*(degK-4*db-2*dt)+1644868*(degU-db-dt)+1072412*(degR-db)+5423000*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee9m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 884663519616+260676*zDen+2657126*degY+4389516*nThree+2190664*nOne ≤ 862800*(degK-4*db-2*dt)+1239204*(degU-db-dt)+666748*(degR-db)+5423000*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee10m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 882514853888+1080024*zDen+2660753*degY+4703348*nThree+1570652*nOne ≤ 658964*(degK-4*db-2*dt)+1646476*(degU-db-dt)+1065068*(degR-db)+4535056*nLow)
      (row1 : 8832816526336+10836776*zDen+26615750*degY+35668072*nThree+28042392*nOne ≤ 6597008*(degK-4*db-2*dt)+16448388*(degU-db-dt)+10611380*(degR-db)+64930928*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee10m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 882514853888+266456*zDen+2660753*degY+4703348*nThree+1570652*nOne ≤ 862356*(degK-4*db-2*dt)+1239692*(degU-db-dt)+658284*(degR-db)+4535056*nLow)
      (row1 : 8832816526336+2721256*zDen+26615750*degY+35668072*nThree+28042392*nOne ≤ 8625888*(degK-4*db-2*dt)+12390628*(degU-db-dt)+6553620*(degR-db)+64930928*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee11m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 294282838016+360492*zDen+886989*degY+1463756*nThree+716400*nOne ≤ 219708*(degK-4*db-2*dt)+548716*(degU-db-dt)+354512*(degR-db)+1793208*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee11m1 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 294282838016+89452*zDen+886989*degY+1463756*nThree+716400*nOne ≤ 287468*(degK-4*db-2*dt)+413196*(degU-db-dt)+218992*(degR-db)+1793208*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee12m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 886910921660+1072476*zDen+2659389*degY+4404900*nThree+2274632*nOne ≤ 663546*(degK-4*db-2*dt)+1638112*(degU-db-dt)+1069788*(degR-db)+5455468*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee12m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 886910921660+269212*zDen+2659389*degY+4404900*nThree+2274632*nOne ≤ 864362*(degK-4*db-2*dt)+1236480*(degU-db-dt)+668156*(degR-db)+5455468*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee13m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 885399280640+1072476*zDen+2659389*degY+4454112*nThree+2324076*nOne ≤ 663546*(degK-4*db-2*dt)+1638112*(degU-db-dt)+1069788*(degR-db)+5527980*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee13m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 885399280640+269212*zDen+2659389*degY+4454112*nThree+2324076*nOne ≤ 864362*(degK-4*db-2*dt)+1236480*(degU-db-dt)+668156*(degR-db)+5527980*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee14m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 295056680932+356640*zDen+885708*degY+1463396*nThree+741444*nOne ≤ 220458*(degK-4*db-2*dt)+547216*(degU-db-dt)+357520*(degR-db)+1794224*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee14m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 295056680932+85152*zDen+885708*degY+1463396*nThree+741444*nOne ≤ 288330*(degK-4*db-2*dt)+411472*(degU-db-dt)+221776*(degR-db)+1794224*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee15m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 294192211968+357348*zDen+886173*degY+1435740*nThree+756868*nOne ≤ 220224*(degK-4*db-2*dt)+547956*(degU-db-dt)+356180*(degR-db)+1819972*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee15m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 294192211968+85412*zDen+886173*degY+1435740*nThree+756868*nOne ≤ 288208*(degK-4*db-2*dt)+411988*(degU-db-dt)+220212*(degR-db)+1819972*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee17m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15104 ≤ degY)
      (row0 : 28791876736-11012*zDen+84806*degY+149752*nThree+68400*nOne ≤ 24716*(degK-4*db-2*dt)+49432*(degU-db-dt)+8036*(degR-db)+169884*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee18m0 (b0 : 4*zDen+128 ≤ degY) (b1 : degY ≤ 8320)
      (row0 : 267134095872-73524*zDen+240548*degY+1347852*nThree+611976*nOne ≤ 222396*(degK-4*db-2*dt)+444792*(degU-db-dt)+93108*(degR-db)+1533996*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee19m0 (b0 : 4*zDen+128 ≤ degY) (b1 : 65536+zDen ≤ 8*degY)
      (row0 : 29146375424-10008*zDen+84876*degY+148884*nThree+94292*nOne ≤ 24716*(degK-4*db-2*dt)+49432*(degU-db-dt)+8700*(degR-db)+178068*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee20m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352)
      (row0 : 88696485638400-26766000*zDen+79881600*degY+461984800*nThree+153200000*nOne ≤ 74103200*(degK-4*db-2*dt)+148206400*(degU-db-dt)+28626000*(degR-db)+449613200*nLow)
      (row1 : 8892664388000-2356400*zDen+7995688*degY+35672800*nThree+33836800*nOne ≤ 7413200*(degK-4*db-2*dt)+14826400*(degU-db-dt)+2902000*(degR-db)+65065200*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee21m0 (b0 : 4*zDen+256 ≤ degY) (b1 : 4608 ≤ degY)
      (row0 : 87892588032-28776*zDen+254708*degY+461984*nThree+157876*nOne ≤ 74104*(degK-4*db-2*dt)+148208*(degU-db-dt)+26860*(degR-db)+454296*nLow)
      (row1 : 29383518720-9136*zDen+84965*degY+118904*nThree+95556*nOne ≤ 24716*(degK-4*db-2*dt)+49432*(degU-db-dt)+9136*(degR-db)+218568*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee22m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0)
      (row0 : 29637475004-8212*zDen+85059*degY+149716*nThree+70560*nOne ≤ 24730*(degK-4*db-2*dt)+49472*(degU-db-dt)+9644*(degR-db)+173076*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee23m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row0 : 29619877376-8212*zDen+85059*degY+150488*nThree+72124*nOne ≤ 24730*(degK-4*db-2*dt)+49472*(degU-db-dt)+9644*(degR-db)+174640*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee24m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256)
      (row0 : 88803359104-22828*zDen+255549*degY+448444*nThree+206692*nOne ≤ 74132*(degK-4*db-2*dt)+148264*(degU-db-dt)+28760*(degR-db)+518976*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee25m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048)
      (row0 : 29570697920-7576*zDen+85187*degY+151732*nThree+68208*nOne ≤ 24704*(degK-4*db-2*dt)+49408*(degU-db-dt)+9584*(degR-db)+173084*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee26m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512)
      (row0 : 88518639616-23656*zDen+255542*degY+448348*nThree+204648*nOne ≤ 74116*(degK-4*db-2*dt)+148232*(degU-db-dt)+27928*(degR-db)+519272*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee27m0 (b0 : 4*zDen+512 ≤ degY) (b1 : 3072 ≤ degY)
      (row0 : 29476154368-7980*zDen+85174*degY+149676*nThree+68216*nOne ≤ 24732*(degK-4*db-2*dt)+49464*(degU-db-dt)+9308*(degR-db)+173200*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee28m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0)
      (row0 : 29615076384+7080*zDen+85243*degY+149716*nThree+68392*nOne ≤ 24732*(degK-4*db-2*dt)+49464*(degU-db-dt)+9560*(degR-db)+171308*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee29m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row0 : 29564688384+7080*zDen+85243*degY+149716*nThree+71320*nOne ≤ 24732*(degK-4*db-2*dt)+49464*(degU-db-dt)+9560*(degR-db)+174640*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee30m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0)
      (row0 : 29555610132-8152*zDen+85106*degY+149716*nThree+72120*nOne ≤ 24732*(degK-4*db-2*dt)+49464*(degU-db-dt)+9468*(degR-db)+174640*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee31m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY)
      (row0 : 88463945728-25320*zDen+255213*degY+440808*nThree+197372*nOne ≤ 74132*(degK-4*db-2*dt)+148264*(degU-db-dt)+27912*(degR-db)+509656*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee36m0 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 29650903422400+39179200*zDen+18971440*degY+144656400*nThree+72963600*nOne ≤ 23300000*(degK-4*db-2*dt)+52280400*(degU-db-dt)+28550000*(degR-db)+177371600*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee36m1 (b0 : 4*zDen+256 ≤ degY) (b1 : degY ≤ 4352) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 29650903422400+23678400*zDen+18971440*degY+144656400*nThree+72963600*nOne ≤ 27175200*(degK-4*db-2*dt)+44530000*(degU-db-dt)+20799600*(degR-db)+177371600*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee38m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 890341578176+1228808*zDen+2754644*degY+4439200*nThree+2177536*nOne ≤ 701936*(degK-4*db-2*dt)+1562532*(degU-db-dt)+714768*(degR-db)+5296260*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee38m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=512) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 890341578176+663880*zDen+2754644*degY+4439200*nThree+2177536*nOne ≤ 843168*(degK-4*db-2*dt)+1280068*(degU-db-dt)+432304*(degR-db)+5296260*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee39m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 296076778496+408652*zDen+918121*degY+1479676*nThree+742444*nOne ≤ 234380*(degK-4*db-2*dt)+521644*(degU-db-dt)+238256*(degR-db)+1783620*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee39m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 296076778496+220044*zDen+918121*degY+1479676*nThree+742444*nOne ≤ 281532*(degK-4*db-2*dt)+427340*(degU-db-dt)+143952*(degR-db)+1783620*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee40m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 888474935296+1244608*zDen+2754946*degY+4520072*nThree+2277624*nOne ≤ 695866*(degK-4*db-2*dt)+1572512*(degU-db-dt)+695684*(degR-db)+5241868*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee40m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=1536) (b2 : zDen=256) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 888474935296+668928*zDen+2754946*degY+4520072*nThree+2277624*nOne ≤ 839786*(degK-4*db-2*dt)+1284672*(degU-db-dt)+407844*(degR-db)+5241868*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee41m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 295596139648+418440*zDen+918836*degY+1480436*nThree+683416*nOne ≤ 231584*(degK-4*db-2*dt)+525636*(degU-db-dt)+226404*(degR-db)+1746680*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee41m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2048) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 295596139648+225352*zDen+918836*degY+1480436*nThree+683416*nOne ≤ 279856*(degK-4*db-2*dt)+429092*(degU-db-dt)+129860*(degR-db)+1746680*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee42m0 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 294938387968+418440*zDen+918836*degY+1507204*nThree+683416*nOne ≤ 231584*(degK-4*db-2*dt)+525636*(degU-db-dt)+226404*(degR-db)+1746680*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee42m1 (b0 : 4*zDen+512 ≤ degY) (b1 : degY=2560) (b2 : zDen=512) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 294938387968+225352*zDen+918836*degY+1507204*nThree+683416*nOne ≤ 279856*(degK-4*db-2*dt)+429092*(degU-db-dt)+129860*(degR-db)+1746680*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee44m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 296359889212+419884*zDen+919040*degY+1480864*nThree+728652*nOne ≤ 232110*(degK-4*db-2*dt)+524584*(degU-db-dt)+223444*(degR-db)+1776592*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee44m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : degY=1024) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 296359889212+226348*zDen+919040*degY+1480864*nThree+728652*nOne ≤ 280494*(degK-4*db-2*dt)+427816*(degU-db-dt)+126676*(degR-db)+1776592*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee46m0 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 295795279140+416388*zDen+918568*degY+1452760*nThree+707436*nOne ≤ 232266*(degK-4*db-2*dt)+524272*(degU-db-dt)+226292*(degR-db)+1746232*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee46m1 (b0 : 4*zDen+2048 ≤ degY) (b1 : degY=2048) (b2 : zDen=0) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 295795279140+222404*zDen+918568*degY+1452760*nThree+707436*nOne ≤ 280762*(degK-4*db-2*dt)+427280*(degU-db-dt)+129300*(degR-db)+1746232*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee47m0 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (row0 : 88432005120+124708*zDen+275654*degY+435828*nThree+204924*nOne ≤ 69606*(degK-4*db-2*dt)+157592*(degU-db-dt)+67632*(degR-db)+524024*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree
  | pee47m1 (b0 : 4*zDen+1024 ≤ degY) (b1 : 3072 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (row0 : 88432005120+66468*zDen+275654*degY+435828*nThree+204924*nOne ≤ 84166*(degK-4*db-2*dt)+128472*(degU-db-dt)+38512*(degR-db)+524024*nLow) : PERows49 db dt degR zDen degK degU degY nLow nOne nThree

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
