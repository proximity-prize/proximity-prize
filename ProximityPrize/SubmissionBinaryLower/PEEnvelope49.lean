import ProximityPrize.SubmissionBinaryLower.GroupOfAlphaWallRows6436

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option Elab.async false
set_option autoImplicit false

inductive PERows49 (db dt back degR zDen degK degU degY nLow nOne nThree:ℚ):Prop where
  | ec32m0 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15744) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (guard52 : 24538845184+141824*db+81408*dt+30800*zDen+15551*degY+113920*nThree≤6144*nOne+75776*nLow+19200*degK+43008*degU+22016*degR) : PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | ec32m1 (b0 : 4*zDen+64 ≤ degY) (b1 : degY ≤ 15744) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (guard52 : 24538845184+141824*db+81408*dt+16464*zDen+15551*degY+113920*nThree≤6144*nOne+75776*nLow+22784*degK+35840*degU+14848*degR) : PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | ec33m0 (b0 : 4*zDen+64 ≤ degY) (b1 : 15808 ≤ degY) (sign : 8*zDen+2*degK-4*degU-4*degR≤0)
      (guard52 : 362808192+2144*db+1250*dt+494*zDen+1165*degY+1700*nThree≤2*nOne+1474*nLow+280*degK+690*degU+334*degR) : PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | ec33m1 (b0 : 4*zDen+64 ≤ degY) (b1 : 15808 ≤ degY) (sign : 0≤8*zDen+2*degK-4*degU-4*degR)
      (guard52 : 362808192+2144*db+1250*dt+270*zDen+1165*degY+1700*nThree≤2*nOne+1474*nLow+336*degK+578*degU+222*degR) : PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep0m0 (b0:4*zDen+64≤degY) (b1:degY≤15744) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:89169374080+75888*zDen+66566*degY+473808*nThree+230652*nOne≤67710*(degK-4*db-2*dt)+161712*(degU-db-dt)+56172*(degR-db)+527784*nLow)
      (moreQ:45766824960+28968*zDen+57960*degY+0*nThree+0*nOne≤19110*(degK-4*db-2*dt)+111312*(degU-db-dt)+0*(degR-db)+744588*nLow+16416*back)
      (guard51:191032064+996*db+630*dt+120*zDen+139*degY+84*nThree≤12*back+96*degR+135*degK+360*degU+852*nLow+342*nOne)
      (guard52:63723776+332*db+210*dt+40*zDen+41*degY+180*nThree≤2*back+32*degR+45*degK+120*degU+284*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep0m1 (b0:4*zDen+64≤degY) (b1:degY≤15744) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:89169374080+37488*zDen+66566*degY+473808*nThree+230652*nOne≤77310*(degK-4*db-2*dt)+142512*(degU-db-dt)+36972*(degR-db)+527784*nLow)
      (moreQ:45766824960+5736*zDen+57960*degY+0*nThree+0*nOne≤24918*(degK-4*db-2*dt)+99696*(degU-db-dt)-11616*(degR-db)+744588*nLow+16416*back)
      (guard51:191032064+996*db+630*dt+24*zDen+139*degY+84*nThree≤12*back+48*degR+159*degK+312*degU+852*nLow+342*nOne)
      (guard52:63723776+332*db+210*dt+8*zDen+41*degY+180*nThree≤2*back+16*degR+53*degK+104*degU+284*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep1m0 (b0:4*zDen+64≤degY) (b1:15808≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:85989725824+45276*zDen+266716*degY+356704*nThree+284632*nOne≤63570*(degK-4*db-2*dt)+169504*(degU-db-dt)+54072*(degR-db)+654056*nLow)
      (row1:28630391424+15488*zDen+89020*degY+118996*nThree+25532*nOne≤21300*(degK-4*db-2*dt)+56332*(degU-db-dt)+17724*(degR-db)+138996*nLow)
      (row2:286343831552+161824*zDen+891917*degY+1180660*nThree+1294060*nOne≤214404*(degK-4*db-2*dt)+559432*(degU-db-dt)+172484*(degR-db)+2282304*nLow)
      (row3:284077003648+215284*zDen+906363*degY+1976000*nThree+1289512*nOne≤201734*(degK-4*db-2*dt)+584776*(degU-db-dt)+185248*(degR-db)+2579072*nLow)
      (moreQ:28796065280+14112*zDen+88597*degY+116700*nThree+0*nOne≤20348*(degK-4*db-2*dt)+58164*(degU-db-dt)+16928*(degR-db)+138552*nLow+852*back)
      (guard52:59769024+314*db+204*dt+30*zDen+179*degY+242*nThree≤2*back+30*degR+40*degK+124*degU+294*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep1m1 (b0:4*zDen+64≤degY) (b1:15808≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:85989725824+28*zDen+266716*degY+356704*nThree+284632*nOne≤74882*(degK-4*db-2*dt)+146880*(degU-db-dt)+31448*(degR-db)+654056*nLow)
      (row1:28630391424+576*zDen+89020*degY+118996*nThree+25532*nOne≤25028*(degK-4*db-2*dt)+48876*(degU-db-dt)+10268*(degR-db)+138996*nLow)
      (row2:286343831552+15392*zDen+891917*degY+1180660*nThree+1294060*nOne≤251012*(degK-4*db-2*dt)+486216*(degU-db-dt)+99268*(degR-db)+2282304*nLow)
      (row3:284077003648+90868*zDen+906363*degY+1976000*nThree+1289512*nOne≤232838*(degK-4*db-2*dt)+522568*(degU-db-dt)+123040*(degR-db)+2579072*nLow)
      (moreQ:28796065280-1440*zDen+88597*degY+116700*nThree+0*nOne≤24236*(degK-4*db-2*dt)+50388*(degU-db-dt)+9152*(degR-db)+138552*nLow+852*back)
      (guard52:59769024+314*db+204*dt+179*degY+242*nThree≤2*back+14*degR+2*zDen+48*degK+108*degU+294*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep2m0 (b0:4*zDen+128≤degY) (b1:degY≤8320) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:889699572480+502020*zDen+685597*degY+4631964*nThree+2306556*nOne≤670914*(degK-4*db-2*dt)+1622568*(degU-db-dt)+545244*(degR-db)+5270952*nLow)
      (moreQ:45569996544+22452*zDen+45384*degY+0*nThree+0*nOne≤19008*(degK-4*db-2*dt)+111516*(degU-db-dt)+0*(degR-db)+485124*nLow+10392*back)
      (guard51:147833472+642*db+474*dt+30*zDen≤30*back+30*degR+69*degK+336*degU+65*degY+1098*nLow+168*nOne)
      (guard52:165795840+762*db+540*dt+66*zDen+79*degY≤12*back+42*degR+90*degK+360*degU+1050*nLow+12*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep2m1 (b0:4*zDen+128≤degY) (b1:degY≤8320) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:889699572480+40452*zDen+685597*degY+4631964*nThree+2306556*nOne≤786306*(degK-4*db-2*dt)+1391784*(degU-db-dt)+314460*(degR-db)+5270952*nLow)
      (moreQ:45569996544-2700*zDen+45384*degY+0*nThree+0*nOne≤25296*(degK-4*db-2*dt)+98940*(degU-db-dt)-12576*(degR-db)+485124*nLow+10392*back)
      (guard51:147833472+642*db+474*dt+18*degR≤30*back+66*zDen+93*degK+288*degU+65*degY+1098*nLow+168*nOne)
      (guard52:165795840+762*db+540*dt+6*degR+79*degY≤12*back+30*zDen+114*degK+312*degU+1050*nLow+12*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep3m0 (b0:4*zDen+128≤degY) (b1:65536+zDen≤8*degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:290778016000+155792*zDen+888295*degY+1568252*nThree+794820*nOne≤220920*(degK-4*db-2*dt)+546228*(degU-db-dt)+169812*(degR-db)+1782888*nLow)
      (moreQ:29486242560+13756*zDen+88179*degY+0*nThree+0*nOne≤18276*(degK-4*db-2*dt)+62372*(degU-db-dt)+8144*(degR-db)+174560*nLow+3020*back)
      (guard51:555748864+2800*db+1856*dt+212*zDen+1625*degY+300*nOne≤44*back+224*degR+360*degK+1136*degU+3156*nLow)
      (guard52:556798080+2776*db+1862*dt+222*zDen+1630*degY+284*nOne+1154*nThree≤24*back+198*degR+358*degK+1146*degU+3090*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep3m1 (b0:4*zDen+128≤degY) (b1:65536+zDen≤8*degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:290778016000+3856*zDen+888295*degY+1568252*nThree+794820*nOne≤258904*(degK-4*db-2*dt)+470260*(degU-db-dt)+93844*(degR-db)+1782888*nLow)
      (moreQ:29486242560-2436*zDen+88179*degY+0*nThree+0*nOne≤22324*(degK-4*db-2*dt)+54276*(degU-db-dt)+48*(degR-db)+174560*nLow+3020*back)
      (guard51:555748864+2800*db+1856*dt+1625*degY+300*nOne≤44*back+64*degR+108*zDen+440*degK+976*degU+3156*nLow)
      (guard52:556798080+2776*db+1862*dt+1630*degY+284*nOne+1154*nThree≤24*back+38*degR+98*zDen+438*degK+986*degU+3090*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep4m0 (b0:4*zDen+256≤degY) (b1:degY≤4352) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:295658092316000+155130400*zDen+227725036*degY+1539950000*nThree+550841600*nOne≤227492200*(degK-4*db-2*dt)+533022400*(degU-db-dt)+168382000*(degR-db)+1538848400*nLow)
      (row1:8852481712800+4614800*zDen-644160*degY+59280000*nThree+64871600*nOne≤6834400*(degK-4*db-2*dt)+16011600*(degU-db-dt)+5050800*(degR-db)+109862000*nLow)
      (row2:29651387382683200+16412477600*zDen+22575032328*degY+118066000000*nThree+129427999600*nOne≤22721849000*(degK-4*db-2*dt)+53356342400*(degU-db-dt)+16950950000*(degR-db)+228228040000*nLow)
      (moreQ:6031121459200+3093200*zDen+5868300*degY+11788800*nThree+0*nOne≤3432600*(degK-4*db-2*dt)+12939200*(degU-db-dt)+1408400*(degR-db)+36026800*nLow+645200*back)
      (guard51:44040960+166*db+140*dt+79*degY+18*nOne+188*nThree≤14*back+13*degK+114*degU+110*nLow)
      (guard52:54526976+248*db+178*dt+20*zDen+65*degY+196*nThree≤4*back+12*degR+29*degK+120*degU+262*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep4m1 (b0:4*zDen+256≤degY) (b1:degY≤4352) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:295658092316000-946400*zDen+227725036*degY+1539950000*nThree+550841600*nOne≤266511400*(degK-4*db-2*dt)+454984000*(degU-db-dt)+90343600*(degR-db)+1538848400*nLow)
      (row1:8852481712800-76400*zDen-644160*degY+59280000*nThree+64871600*nOne≤8007200*(degK-4*db-2*dt)+13666000*(degU-db-dt)+2705200*(degR-db)+109862000*nLow)
      (row2:29651387382683200+1085098400*zDen+22575032328*degY+118066000000*nThree+129427999600*nOne≤26553693800*(degK-4*db-2*dt)+45692652800*(degU-db-dt)+9287260400*(degR-db)+228228040000*nLow)
      (moreQ:6031121459200-113200*zDen+5868300*degY+11788800*nThree+0*nOne≤4234200*(degK-4*db-2*dt)+11336000*(degU-db-dt)-194800*(degR-db)+36026800*nLow+645200*back)
      (guard51:44040960+166*db+140*dt+16*degR+79*degY+18*nOne+188*nThree≤14*back+32*zDen+21*degK+98*degU+110*nLow)
      (guard52:54526976+248*db+178*dt+4*degR+65*degY+196*nThree≤4*back+12*zDen+37*degK+104*degU+262*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep5m0 (b0:4*zDen+256≤degY) (b1:4608≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:87966045696+47028*zDen+266212*degY+355916*nThree+83132*nOne≤67486*(degK-4*db-2*dt)+161672*(degU-db-dt)+50292*(degR-db)+422272*nLow)
      (row1:290779615744+155792*zDen+888295*degY+1976000*nThree+1291260*nOne≤220920*(degK-4*db-2*dt)+546228*(degU-db-dt)+169812*(degR-db)+2582464*nLow)
      (row2:293346752000+158856*zDen+887837*degY+1180660*nThree+1257956*nOne≤225188*(degK-4*db-2*dt)+537756*(degU-db-dt)+166496*(degR-db)+2246088*nLow)
      (moreQ:15051682304+6876*zDen+43942*degY+61980*nThree+0*nOne≤6710*(degK-4*db-2*dt)+36104*(degU-db-dt)+0*(degR-db)+128316*nLow+2672*back)
      (guard51:44040960+166*db+140*dt+79*degY+18*nOne+188*nThree≤14*back+13*degK+114*degU+110*nLow)
      (guard52:54526976+248*db+178*dt+20*zDen+65*degY+196*nThree≤4*back+12*degR+29*degK+120*degU+262*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep5m1 (b0:4*zDen+256≤degY) (b1:4608≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:87966045696+1012*zDen+266212*degY+355916*nThree+83132*nOne≤78990*(degK-4*db-2*dt)+138664*(degU-db-dt)+27284*(degR-db)+422272*nLow)
      (row1:290779615744+3856*zDen+888295*degY+1976000*nThree+1291260*nOne≤258904*(degK-4*db-2*dt)+470260*(degU-db-dt)+93844*(degR-db)+2582464*nLow)
      (row2:293346752000+6216*zDen+887837*degY+1180660*nThree+1257956*nOne≤263348*(degK-4*db-2*dt)+461436*(degU-db-dt)+90176*(degR-db)+2246088*nLow)
      (moreQ:15051682304-1444*zDen+43942*degY+61980*nThree+0*nOne≤8790*(degK-4*db-2*dt)+31944*(degU-db-dt)-4160*(degR-db)+128316*nLow+2672*back)
      (guard51:44040960+166*db+140*dt+16*degR+79*degY+18*nOne+188*nThree≤14*back+32*zDen+21*degK+98*degU+110*nLow)
      (guard52:54526976+248*db+178*dt+4*degR+65*degY+196*nThree≤4*back+12*zDen+37*degK+104*degU+262*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep6m0 (b0:4*zDen+512≤degY) (b1:degY=512) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:296355491732+157372*zDen+886032*degY+1511940*nThree+697064*nOne≤227640*(degK-4*db-2*dt)+532964*(degU-db-dt)+168468*(degR-db)+1730832*nLow)
      (guard51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep6m1 (b0:4*zDen+512≤degY) (b1:degY=512) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:296355491732+1980*zDen+886032*degY+1511940*nThree+697064*nOne≤266488*(degK-4*db-2*dt)+455268*(degU-db-dt)+90772*(degR-db)+1730832*nLow)
      (guard51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep7m0 (b0:4*zDen+512≤degY) (b1:degY=1024) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:29581684736+15660*zDen+88598*degY+157936*nThree+78400*nOne≤22790*(degK-4*db-2*dt)+53352*(degU-db-dt)+16844*(degR-db)+177332*nLow)
      (moreQ:15190049792+7196*zDen+43951*degY+0*nThree+0*nOne≤6582*(degK-4*db-2*dt)+36496*(degU-db-dt)+0*(degR-db)+123772*nLow+2572*back)
      (guard51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep7m1 (b0:4*zDen+512≤degY) (b1:degY=1024) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:29581684736+108*zDen+88598*degY+157936*nThree+78400*nOne≤26678*(degK-4*db-2*dt)+45576*(degU-db-dt)+9068*(degR-db)+177332*nLow)
      (moreQ:15190049792-1124*zDen+43951*degY+0*nThree+0*nOne≤8662*(degK-4*db-2*dt)+32336*(degU-db-dt)-4160*(degR-db)+123772*nLow+2572*back)
      (guard51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep8m0 (b0:4*zDen+512≤degY) (b1:degY=1536) (b2:zDen=256) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:295615623552+160700*zDen+886908*degY+1485268*nThree+710080*nOne≤226084*(degK-4*db-2*dt)+535900*(degU-db-dt)+170732*(degR-db)+1744156*nLow)
      (guard51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep8m1 (b0:4*zDen+512≤degY) (b1:degY=1536) (b2:zDen=256) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:295615623552+6652*zDen+886908*degY+1485268*nThree+710080*nOne≤264596*(degK-4*db-2*dt)+458876*(degU-db-dt)+93708*(degR-db)+1744156*nLow)
      (guard51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep9m0 (b0:4*zDen+512≤degY) (b1:degY=2048) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:29512953600+16472*zDen+88804*degY+157772*nThree+76884*nOne≤22562*(degK-4*db-2*dt)+53712*(degU-db-dt)+17080*(degR-db)+175720*nLow)
      (moreQ:15155790720+7780*zDen+44113*degY+0*nThree+0*nOne≤6716*(degK-4*db-2*dt)+36228*(degU-db-dt)+0*(degR-db)+121632*nLow+2516*back)
      (guard51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep9m1 (b0:4*zDen+512≤degY) (b1:degY=2048) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:29512953600+1240*zDen+88804*degY+157772*nThree+76884*nOne≤26370*(degK-4*db-2*dt)+46096*(degU-db-dt)+9464*(degR-db)+175720*nLow)
      (moreQ:15155790720-284*zDen+44113*degY+0*nThree+0*nOne≤8732*(degK-4*db-2*dt)+32196*(degU-db-dt)-4032*(degR-db)+121632*nLow+2516*back)
      (guard51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep10m0 (b0:4*zDen+512≤degY) (b1:degY=2560) (b2:zDen=512) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:29441817600+16472*zDen+88804*degY+157936*nThree+77228*nOne≤22562*(degK-4*db-2*dt)+53712*(degU-db-dt)+17080*(degR-db)+176064*nLow)
      (moreQ:15144426496+7736*zDen+44113*degY+0*nThree+0*nOne≤6738*(degK-4*db-2*dt)+36184*(degU-db-dt)+0*(degR-db)+121164*nLow+2504*back)
      (guard51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep10m1 (b0:4*zDen+512≤degY) (b1:degY=2560) (b2:zDen=512) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:29441817600+1240*zDen+88804*degY+157936*nThree+77228*nOne≤26370*(degK-4*db-2*dt)+46096*(degU-db-dt)+9464*(degR-db)+176064*nLow)
      (moreQ:15144426496-328*zDen+44113*degY+0*nThree+0*nOne≤8754*(degK-4*db-2*dt)+32152*(degU-db-dt)-4032*(degR-db)+121164*nLow+2504*back)
      (guard51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep11m0 (b0:4*zDen+512≤degY) (b1:3072≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:294526789632+163468*zDen+888429*degY+1536412*nThree+699304*nOne≤225070*(degK-4*db-2*dt)+538104*(degU-db-dt)+168744*(degR-db)+1757900*nLow)
      (moreQ:15144426496+7736*zDen+44113*degY+0*nThree+0*nOne≤6738*(degK-4*db-2*dt)+36184*(degU-db-dt)+0*(degR-db)+121164*nLow+2504*back)
      (guard51:44041728+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep11m1 (b0:4*zDen+512≤degY) (b1:3072≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:294526789632+11724*zDen+888429*degY+1536412*nThree+699304*nOne≤263006*(degK-4*db-2*dt)+462232*(degU-db-dt)+92872*(degR-db)+1757900*nLow)
      (moreQ:15144426496-328*zDen+44113*degY+0*nThree+0*nOne≤8754*(degK-4*db-2*dt)+32152*(degU-db-dt)-4032*(degR-db)+121164*nLow+2504*back)
      (guard51:44041728+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100667904+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep12m0 (b0:4*zDen+1024≤degY) (b1:degY=1024) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:88744647776+49844*zDen+266546*degY+462904*nThree+237092*nOne≤67830*(degK-4*db-2*dt)+160984*(degU-db-dt)+50896*(degR-db)+534148*nLow)
      (moreQ:15132622352+7412*zDen+44038*degY+0*nThree+0*nOne≤6708*(degK-4*db-2*dt)+36428*(degU-db-dt)+0*(degR-db)+118940*nLow+2452*back)
      (guard51:44043264+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100672512+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep12m1 (b0:4*zDen+1024≤degY) (b1:degY=1024) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:88744647776+4340*zDen+266546*degY+462904*nThree+237092*nOne≤79206*(degK-4*db-2*dt)+138232*(degU-db-dt)+28144*(degR-db)+534148*nLow)
      (moreQ:15132622352-780*zDen+44038*degY+0*nThree+0*nOne≤8756*(degK-4*db-2*dt)+32332*(degU-db-dt)-4096*(degR-db)+118940*nLow+2452*back)
      (guard51:44043264+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100672512+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep13m0 (b0:4*zDen+1024≤degY) (b1:degY=2048) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:29516482560+16584*zDen+88848*degY+165628*nThree+76884*nOne≤22622*(degK-4*db-2*dt)+53688*(degU-db-dt)+16964*(degR-db)+175816*nLow)
      (moreQ:30380531712+15240*zDen+88101*degY+0*nThree+0*nOne≤13260*(degK-4*db-2*dt)+72540*(degU-db-dt)+0*(degR-db)+237256*nLow+4900*back)
      (guard51:44043264+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100672512+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep13m1 (b0:4*zDen+1024≤degY) (b1:degY=2048) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:29516482560+1416*zDen+88848*degY+165628*nThree+76884*nOne≤26414*(degK-4*db-2*dt)+46104*(degU-db-dt)+9380*(degR-db)+175816*nLow)
      (moreQ:30380531712-1080*zDen+88101*degY+0*nThree+0*nOne≤17340*(degK-4*db-2*dt)+64380*(degU-db-dt)-8160*(degR-db)+237256*nLow+4900*back)
      (guard51:44043264+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100672512+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep14m0 (b0:4*zDen+2048≤degY) (b1:degY=2048) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:88599860196+48200*zDen+266206*degY+437272*nThree+209372*nOne≤67808*(degK-4*db-2*dt)+160916*(degU-db-dt)+50740*(degR-db)+519668*nLow)
      (moreQ:15102894480+7168*zDen+43992*degY+0*nThree+0*nOne≤6704*(degK-4*db-2*dt)+36436*(degU-db-dt)+0*(degR-db)+117036*nLow+2408*back)
      (guard51:44046336+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100681728+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep14m1 (b0:4*zDen+2048≤degY) (b1:degY=2048) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:88599860196+2184*zDen+266206*degY+437272*nThree+209372*nOne≤79312*(degK-4*db-2*dt)+137908*(degU-db-dt)+27732*(degR-db)+519668*nLow)
      (moreQ:15102894480-1088*zDen+43992*degY+0*nThree+0*nOne≤8768*(degK-4*db-2*dt)+32308*(degU-db-dt)-4128*(degR-db)+117036*nLow+2408*back)
      (guard51:44046336+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100681728+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep15m0 (b0:4*zDen+1024≤degY) (b1:3072≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:29428590592+15820*zDen+88723*degY+154396*nThree+76884*nOne≤22568*(degK-4*db-2*dt)+53732*(degU-db-dt)+16812*(degR-db)+175752*nLow)
      (moreQ:15099127808+7160*zDen+43991*degY+0*nThree+0*nOne≤6706*(degK-4*db-2*dt)+36248*(degU-db-dt)+0*(degR-db)+117652*nLow+2424*back)
      (guard51:44043264+166*db+140*dt+76*degY≤10*back+4*zDen+13*degK+114*degU+156*nLow+6*nOne)
      (guard52:100672512+398*db+324*dt+24*zDen+276*degY+68*nOne≤12*back+37*degK+250*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pep15m1 (b0:4*zDen+1024≤degY) (b1:3072≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:29428590592+460*zDen+88723*degY+154396*nThree+76884*nOne≤26408*(degK-4*db-2*dt)+46052*(degU-db-dt)+9132*(degR-db)+175752*nLow)
      (moreQ:15099127808-1096*zDen+43991*degY+0*nThree+0*nOne≤8770*(degK-4*db-2*dt)+32120*(degU-db-dt)-4128*(degR-db)+117652*nLow+2424*back)
      (guard51:44043264+166*db+140*dt+16*degR+76*degY≤10*back+36*zDen+21*degK+98*degU+156*nLow+6*nOne)
      (guard52:100672512+398*db+324*dt+32*degR+276*degY+68*nOne≤12*back+40*zDen+53*degK+218*degU+276*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee0m0 (b0:4*zDen+64≤degY) (b1:degY≤15744) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:267234906624+322680*zDen+165243*degY+1490736*nThree+691812*nOne≤205140*(degK-4*db-2*dt)+481332*(degU-db-dt)+325188*(degR-db)+1583424*nLow)
      (moreQ:446504110464+542148*zDen+267525*degY+1783596*nThree+1158360*nOne≤342030*(degK-4*db-2*dt)+800832*(degU-db-dt)+528036*(degR-db)+2674572*nLow+7044*back)
      (guard51:191889600+972*db+616*dt+194*zDen+73*degY+8*nThree≤54*back+198*degR+79*degK+458*degU+2674*nLow)
      (guard52:1748691584+10464*db+5796*dt+2076*zDen+1099*degY+84*nOne+6444*nThree≤36*back+2136*degR+1266*degK+3264*degU+6000*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee0m1 (b0:4*zDen+64≤degY) (b1:degY≤15744) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:267234906624+142584*zDen+165243*degY+1490736*nThree+691812*nOne≤250164*(degK-4*db-2*dt)+391284*(degU-db-dt)+235140*(degR-db)+1583424*nLow)
      (moreQ:446504110464+258564*zDen+267525*degY+1783596*nThree+1158360*nOne≤412926*(degK-4*db-2*dt)+659040*(degU-db-dt)+386244*(degR-db)+2674572*nLow+7044*back)
      (guard51:191889600+972*db+616*dt+73*degY+8*nThree≤54*back+86*degR+30*zDen+135*degK+346*degU+2674*nLow)
      (guard52:1748691584+10464*db+5796*dt+732*zDen+1099*degY+84*nOne+6444*nThree≤36*back+1464*degR+1602*degK+2592*degU+6000*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee1m0 (b0:4*zDen+64≤degY) (b1:15808≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:856114785280+1135760*zDen+2691705*degY+4631968*nThree+2306560*nOne≤636806*(degK-4*db-2*dt)+1690792*(degU-db-dt)+1036252*(degR-db)+5270964*nLow)
      (moreQ:715139726336+918620*zDen+2284192*degY+2729172*nThree+2162812*nOne≤593734*(degK-4*db-2*dt)+1284456*(degU-db-dt)+828748*(degR-db)+4825956*nLow+15024*back)
      (guard52:308281536+1886*db+1060*dt+384*zDen+944*degY+116*nOne+1238*nThree≤6*back+360*degR+233*degK+594*degU+1562*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee1m1 (b0:4*zDen+64≤degY) (b1:15808≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:856114785280+346384*zDen+2691705*degY+4631968*nThree+2306560*nOne≤834150*(degK-4*db-2*dt)+1296104*(degU-db-dt)+641564*(degR-db)+5270964*nLow)
      (moreQ:715139726336+441948*zDen+2284192*degY+2729172*nThree+2162812*nOne≤712902*(degK-4*db-2*dt)+1046120*(degU-db-dt)+590412*(degR-db)+4825956*nLow+15024*back)
      (guard52:308281536+1886*db+1060*dt+160*zDen+944*degY+116*nOne+1238*nThree≤6*back+248*degR+289*degK+482*degU+1562*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee2m0 (b0:4*zDen+128≤degY) (b1:degY≤8320) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:4441933101056+5259740*zDen+2706759*degY+23691740*nThree+11530800*nOne≤3388210*(degK-4*db-2*dt)+8049600*(degU-db-dt)+5442320*(degR-db)+26356820*nLow)
      (moreQ:3710617693952+4409960*zDen+2257728*degY+14859880*nThree+12206820*nOne≤2823030*(degK-4*db-2*dt)+6708760*(degU-db-dt)+4380300*(degR-db)+24762000*nLow+58760*back)
      (guard51:277135616+1652*db+920*dt+322*zDen+156*degY+1020*nThree≤6*back+334*degR+199*degK+522*degU+970*nLow+6*nOne)
      (guard52:1526695808+9050*db+5060*dt+1780*zDen+927*degY+5800*nThree≤30*back+1780*degR+1105*degK+2850*degU+5740*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee2m1 (b0:4*zDen+128≤degY) (b1:degY≤8320) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:4441933101056+1863900*zDen+2706759*degY+23691740*nThree+11530800*nOne≤4237170*(degK-4*db-2*dt)+6351680*(degU-db-dt)+3744400*(degR-db)+26356820*nLow)
      (moreQ:3710617693952+1784680*zDen+2257728*degY+14859880*nThree+12206820*nOne≤3479350*(degK-4*db-2*dt)+5396120*(degU-db-dt)+3067660*(degR-db)+24762000*nLow+58760*back)
      (guard51:277135616+1652*db+920*dt+98*zDen+156*degY+1020*nThree≤6*back+222*degR+255*degK+410*degU+970*nLow+6*nOne)
      (guard52:1526695808+9050*db+5060*dt+660*zDen+927*degY+5800*nThree≤30*back+1220*degR+1385*degK+2290*degU+5740*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee3m0 (b0:4*zDen+128≤degY) (b1:65536+zDen≤8*degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:87258387968+109208*zDen+269720*degY+473812*nThree+230656*nOne≤68526*(degK-4*db-2*dt)+159480*(degU-db-dt)+103548*(degR-db)+527188*nLow)
      (moreQ:148026451712+223188*zDen+472495*degY+0*nThree+272776*nOne≤88286*(degK-4*db-2*dt)+318392*(degU-db-dt)+0*(degR-db)+2135172*nLow+39196*back)
      (guard51:29360512+108*db+94*dt+32*zDen+88*degY≤14*back+8*degR+3*degK+88*degU+612*nLow+24*nOne)
      (guard52:269484800+1540*db+900*dt+330*zDen+621*degY+518*nThree≤12*back+278*degR+181*degK+538*degU+1244*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee3m1 (b0:4*zDen+128≤degY) (b1:65536+zDen≤8*degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:87258387968+38872*zDen+269720*degY+473812*nThree+230656*nOne≤86110*(degK-4*db-2*dt)+124312*(degU-db-dt)+68380*(degR-db)+527188*nLow)
      (moreQ:148026451712+166740*zDen+472495*degY+0*nThree+272776*nOne≤102398*(degK-4*db-2*dt)+290168*(degU-db-dt)-28224*(degR-db)+2135172*nLow+39196*back)
      (guard52:269484800+1540*db+900*dt+106*zDen+621*degY+518*nThree≤12*back+166*degR+237*degK+426*degU+1244*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee4m0 (b0:4*zDen+256≤degY) (b1:degY≤4352) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:8884982641600+10668400*zDen+5522140*degY+35710800*nThree+13071200*nOne≤6631400*(degK-4*db-2*dt)+16401600*(degU-db-dt)+10783600*(degR-db)+47614800*nLow)
      (row1:296324189035200+356123600*zDen+184105696*degY+1180660000*nThree+1277569200*nOne≤220873600*(degK-4*db-2*dt)+546493200*(degU-db-dt)+359263200*(degR-db)+2265809600*nLow)
      (row2:29542044909600+35454400*zDen-14119640*degY+197600000*nThree+129229600*nOne≤22038000*(degK-4*db-2*dt)+54764400*(degU-db-dt)+36076000*(degR-db)+258491600*nLow)
      (moreQ:14932426796800+18320400*zDen+9617080*degY+60083200*nThree+7802400*nOne≤11149200*(degK-4*db-2*dt)+27127600*(degU-db-dt)+15482800*(degR-db)+76511200*nLow+719200*back)
      (guard51:306185728+1220*db+940*dt+244*zDen+1112*nThree≤120*back+248*degR+16*degK+908*degU+113*degY+1044*nLow+4*nOne)
      (guard52:1017126400+5624*db+3336*dt+1200*zDen+993*degY+8*nOne+3456*nThree≤52*back+1004*degR+642*degK+2052*degU+5504*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee4m1 (b0:4*zDen+256≤degY) (b1:degY≤4352) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:8884982641600+2783600*zDen+5522140*degY+35710800*nThree+13071200*nOne≤8602600*(degK-4*db-2*dt)+12459200*(degU-db-dt)+6841200*(degR-db)+47614800*nLow)
      (row1:296324189035200+93102800*zDen+184105696*degY+1180660000*nThree+1277569200*nOne≤286628800*(degK-4*db-2*dt)+414982800*(degU-db-dt)+227752800*(degR-db)+2265809600*nLow)
      (row2:29542044909600+8888000*zDen-14119640*degY+197600000*nThree+129229600*nOne≤28679600*(degK-4*db-2*dt)+41481200*(degU-db-dt)+22792800*(degR-db)+258491600*nLow)
      (moreQ:14932426796800+8419600*zDen+9617080*degY+60083200*nThree+7802400*nOne≤13624400*(degK-4*db-2*dt)+22177200*(degU-db-dt)+10532400*(degR-db)+76511200*nLow+719200*back)
      (guard51:306185728+1220*db+940*dt+1112*nThree≤120*back+24*degR+204*zDen+128*degK+684*degU+113*degY+1044*nLow+4*nOne)
      (guard52:1017126400+5624*db+3336*dt+304*zDen+993*degY+8*nOne+3456*nThree≤52*back+556*degR+866*degK+1604*degU+5504*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee5m0 (b0:4*zDen+256≤degY) (b1:4608≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:293073820672+362540*zDen+888235*degY+1185540*nThree+433612*nOne≤218608*(degK-4*db-2*dt)+551188*(degU-db-dt)+353648*(degR-db)+1581524*nLow)
      (row1:8771793253888+10862668*zDen+26701314*degY+43862196*nThree+27887668*nOne≤6623036*(degK-4*db-2*dt)+16395132*(degU-db-dt)+10595872*(degR-db)+53246360*nLow)
      (row2:87145306112+108980*zDen+268916*degY+592800*nThree+387492*nOne≤68690*(degK-4*db-2*dt)+159424*(degU-db-dt)+104168*(degR-db)+775356*nLow)
      (moreQ:59381405184+76088*zDen+181025*degY+146804*nThree+117852*nOne≤44464*(degK-4*db-2*dt)+108796*(degU-db-dt)+57940*(degR-db)+395320*nLow+3036*back)
      (guard52:1017126400+5624*db+3336*dt+1200*zDen+993*degY+8*nOne+3456*nThree≤52*back+1004*degR+642*degK+2052*degU+5504*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee5m1 (b0:4*zDen+256≤degY) (b1:4608≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:293073820672+92396*zDen+888235*degY+1185540*nThree+433612*nOne≤286144*(degK-4*db-2*dt)+416116*(degU-db-dt)+218576*(degR-db)+1581524*nLow)
      (row1:8771793253888+2930828*zDen+26701314*degY+43862196*nThree+27887668*nOne≤8605996*(degK-4*db-2*dt)+12429212*(degU-db-dt)+6629952*(degR-db)+53246360*nLow)
      (row2:87145306112+35508*zDen+268916*degY+592800*nThree+387492*nOne≤87058*(degK-4*db-2*dt)+122688*(degU-db-dt)+67432*(degR-db)+775356*nLow)
      (moreQ:59381405184+32632*zDen+181025*degY+146804*nThree+117852*nOne≤55328*(degK-4*db-2*dt)+87068*(degU-db-dt)+36212*(degR-db)+395320*nLow+3036*back)
      (guard52:1017126400+5624*db+3336*dt+304*zDen+993*degY+8*nOne+3456*nThree≤52*back+556*degR+866*degK+1604*degU+5504*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee6m0 (b0:4*zDen+512≤degY) (b1:degY=512) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:887399958580+1066180*zDen+2655255*degY+4738156*nThree+2306560*nOne≤658940*(degK-4*db-2*dt)+1646924*(degU-db-dt)+1078800*(degR-db)+5271364*nLow)
      (moreQ:298555809600+367080*zDen+906432*degY+436896*nThree+418524*nOne≤222026*(degK-4*db-2*dt)+544208*(degU-db-dt)+304132*(degR-db)+1810112*nLow+14960*back)
      (guard51:152045056+580*db+464*dt+116*zDen+232*nOne+2*nThree≤56*back+116*degR+464*degU+67*degY+366*nLow)
      (guard52:259000770+1450*db+852*dt+302*zDen+735*degY+468*nThree≤12*back+266*degR+166*degK+520*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee6m1 (b0:4*zDen+512≤degY) (b1:degY=512) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:887399958580+252612*zDen+2655255*degY+4738156*nThree+2306560*nOne≤862332*(degK-4*db-2*dt)+1240140*(degU-db-dt)+672016*(degR-db)+5271364*nLow)
      (moreQ:298555809600+169512*zDen+906432*degY+436896*nThree+418524*nOne≤271418*(degK-4*db-2*dt)+445424*(degU-db-dt)+205348*(degR-db)+1810112*nLow+14960*back)
      (guard51:152045056+580*db+464*dt+232*nOne+2*nThree≤56*back+4*degR+108*zDen+56*degK+352*degU+67*degY+366*nLow)
      (guard52:259000770+1450*db+852*dt+78*zDen+735*degY+468*nThree≤12*back+154*degR+222*degK+408*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee7m0 (b0:4*zDen+512≤degY) (b1:degY=1024) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:88667532800+106592*zDen+265594*degY+474928*nThree+230656*nOne≤65972*(degK-4*db-2*dt)+164588*(degU-db-dt)+107868*(degR-db)+527188*nLow)
      (moreQ:297909367808+365456*zDen+904330*degY+555040*nThree+483780*nOne≤221982*(degK-4*db-2*dt)+545000*(degU-db-dt)+309620*(degR-db)+1818440*nLow+13504*back)
      (guard51:152045056+580*db+464*dt+116*zDen+232*nOne+2*nThree≤56*back+116*degR+464*degU+67*degY+366*nLow)
      (guard52:258927872+1450*db+852*dt+302*zDen+735*degY+468*nThree≤12*back+266*degR+166*degK+520*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee7m1 (b0:4*zDen+512≤degY) (b1:degY=1024) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:88667532800+25504*zDen+265594*degY+474928*nThree+230656*nOne≤86244*(degK-4*db-2*dt)+124044*(degU-db-dt)+67324*(degR-db)+527188*nLow)
      (moreQ:297909367808+160720*zDen+904330*degY+555040*nThree+483780*nOne≤273166*(degK-4*db-2*dt)+442632*(degU-db-dt)+207252*(degR-db)+1818440*nLow+13504*back)
      (guard51:152045056+580*db+464*dt+232*nOne+2*nThree≤56*back+4*degR+108*zDen+56*degK+352*degU+67*degY+366*nLow)
      (guard52:258927872+1450*db+852*dt+78*zDen+735*degY+468*nThree≤12*back+154*degR+222*degK+408*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee8m0 (b0:4*zDen+512≤degY) (b1:degY=1536) (b2:zDen=256) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:295091943424+356236*zDen+885491*degY+1579384*nThree+768852*nOne≤220092*(degK-4*db-2*dt)+548620*(degU-db-dt)+358276*(degR-db)+1757656*nLow)
      (moreQ:148774174592+184924*zDen+451673*degY+315112*nThree+261636*nOne≤111200*(degK-4*db-2*dt)+271860*(degU-db-dt)+153404*(degR-db)+908576*nLow+6304*back)
      (guard51:152045056+580*db+464*dt+116*zDen+232*nOne+2*nThree≤56*back+116*degR+464*degU+67*degY+366*nLow)
      (guard52:258725824+1450*db+852*dt+302*zDen+735*degY+468*nThree≤12*back+266*degR+166*degK+520*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee8m1 (b0:4*zDen+512≤degY) (b1:degY=1536) (b2:zDen=256) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:295091943424+85644*zDen+885491*degY+1579384*nThree+768852*nOne≤287740*(degK-4*db-2*dt)+413324*(degU-db-dt)+222980*(degR-db)+1757656*nLow)
      (moreQ:148774174592+78748*zDen+451673*degY+315112*nThree+261636*nOne≤137744*(degK-4*db-2*dt)+218772*(degU-db-dt)+100316*(degR-db)+908576*nLow+6304*back)
      (guard51:152045056+580*db+464*dt+232*nOne+2*nThree≤56*back+4*degR+108*zDen+56*degK+352*degU+67*degY+366*nLow)
      (guard52:258725824+1450*db+852*dt+78*zDen+735*degY+468*nThree≤12*back+154*degR+222*degK+408*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee9m0 (b0:4*zDen+512≤degY) (b1:degY=2048) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:2948775166528+3566284*zDen+8855194*degY+15793860*nThree+7688540*nOne≤2199216*(degK-4*db-2*dt)+5482772*(degU-db-dt)+3582772*(degR-db)+17569744*nLow)
      (moreQ:59396052864+75988*zDen+180579*degY+100196*nThree+95276*nOne≤44296*(degK-4*db-2*dt)+109452*(degU-db-dt)+57728*(degR-db)+364360*nLow+2852*back)
      (guard51:152045056+580*db+464*dt+116*zDen+232*nOne+2*nThree≤56*back+116*degR+464*degU+67*degY+366*nLow)
      (guard52:258496224+1450*db+852*dt+302*zDen+735*degY+468*nThree≤12*back+266*degR+166*degK+520*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee9m1 (b0:4*zDen+512≤degY) (b1:degY=2048) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:2948775166528+861260*zDen+8855194*degY+15793860*nThree+7688540*nOne≤2875472*(degK-4*db-2*dt)+4130260*(degU-db-dt)+2230260*(degR-db)+17569744*nLow)
      (moreQ:59396052864+31188*zDen+180579*degY+100196*nThree+95276*nOne≤55496*(degK-4*db-2*dt)+87052*(degU-db-dt)+35328*(degR-db)+364360*nLow+2852*back)
      (guard51:152045056+580*db+464*dt+232*nOne+2*nThree≤56*back+4*degR+108*zDen+56*degK+352*degU+67*degY+366*nLow)
      (guard52:258496224+1450*db+852*dt+78*zDen+735*degY+468*nThree≤12*back+154*degR+222*degK+408*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee10m0 (b0:4*zDen+512≤degY) (b1:degY=2560) (b2:zDen=512) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:882514853888+1080024*zDen+2660753*degY+4703348*nThree+1570652*nOne≤658964*(degK-4*db-2*dt)+1646476*(degU-db-dt)+1065068*(degR-db)+4535056*nLow)
      (row1:8832816526336+10836776*zDen+26615750*degY+35668072*nThree+28042392*nOne≤6597008*(degK-4*db-2*dt)+16448388*(degU-db-dt)+10611380*(degR-db)+64930928*nLow)
      (moreQ:148172339200+186056*zDen+451321*degY+565728*nThree+108392*nOne≤111576*(degK-4*db-2*dt)+271812*(degU-db-dt)+151644*(degR-db)+745800*nLow+6100*back)
      (guard51:152045056+580*db+464*dt+116*zDen+232*nOne+2*nThree≤56*back+116*degR+464*degU+67*degY+366*nLow)
      (guard52:258082944+1450*db+852*dt+302*zDen+735*degY+468*nThree≤12*back+266*degR+166*degK+520*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee10m1 (b0:4*zDen+512≤degY) (b1:degY=2560) (b2:zDen=512) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:882514853888+266456*zDen+2660753*degY+4703348*nThree+1570652*nOne≤862356*(degK-4*db-2*dt)+1239692*(degU-db-dt)+658284*(degR-db)+4535056*nLow)
      (row1:8832816526336+2721256*zDen+26615750*degY+35668072*nThree+28042392*nOne≤8625888*(degK-4*db-2*dt)+12390628*(degU-db-dt)+6553620*(degR-db)+64930928*nLow)
      (moreQ:148172339200+75848*zDen+451321*degY+565728*nThree+108392*nOne≤139128*(degK-4*db-2*dt)+216708*(degU-db-dt)+96540*(degR-db)+745800*nLow+6100*back)
      (guard51:152045056+580*db+464*dt+232*nOne+2*nThree≤56*back+4*degR+108*zDen+56*degK+352*degU+67*degY+366*nLow)
      (guard52:258082944+1450*db+852*dt+78*zDen+735*degY+468*nThree≤12*back+154*degR+222*degK+408*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee11m0 (b0:4*zDen+512≤degY) (b1:3072≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:882514853888+1080024*zDen+2660753*degY+4738156*nThree+2306560*nOne≤658964*(degK-4*db-2*dt)+1646476*(degU-db-dt)+1065068*(degR-db)+5270964*nLow)
      (moreQ:148399142912+188932*zDen+451311*degY+302044*nThree+260696*nOne≤111104*(degK-4*db-2*dt)+272052*(degU-db-dt)+147680*(degR-db)+908452*nLow+6460*back)
      (guard52:240128512+1300*db+790*dt+292*zDen+444*degY+240*nThree≤14*back+224*degR+143*degK+504*degU+982*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee11m1 (b0:4*zDen+512≤degY) (b1:3072≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:882514853888+266456*zDen+2660753*degY+4738156*nThree+2306560*nOne≤862356*(degK-4*db-2*dt)+1239692*(degU-db-dt)+658284*(degR-db)+5270964*nLow)
      (moreQ:148399142912+76484*zDen+451311*degY+302044*nThree+260696*nOne≤139216*(degK-4*db-2*dt)+215828*(degU-db-dt)+91456*(degR-db)+908452*nLow+6460*back)
      (guard52:240128512+1300*db+790*dt+68*zDen+444*degY+240*nThree≤14*back+112*degR+199*degK+392*degU+982*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee12m0 (b0:4*zDen+1024≤degY) (b1:degY=1024) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:886910921664+1072476*zDen+2659389*degY+4924012*nThree+2306560*nOne≤663546*(degK-4*db-2*dt)+1638112*(degU-db-dt)+1069788*(degR-db)+5271764*nLow)
      (moreQ:297803817280+382832*zDen+903629*degY+367904*nThree+467184*nOne≤221480*(degK-4*db-2*dt)+546964*(degU-db-dt)+283396*(degR-db)+1814620*nLow+14424*back)
      (guard51:152046592+580*db+464*dt+116*zDen+232*nOne+2*nThree≤56*back+116*degR+464*degU+67*degY+366*nLow)
      (guard52:259003842+1450*db+852*dt+302*zDen+735*degY+468*nThree≤12*back+266*degR+166*degK+520*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee12m1 (b0:4*zDen+1024≤degY) (b1:degY=1024) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:886910921664+269212*zDen+2659389*degY+4924012*nThree+2306560*nOne≤864362*(degK-4*db-2*dt)+1236480*(degU-db-dt)+668156*(degR-db)+5271764*nLow)
      (moreQ:297803817280+159280*zDen+903629*degY+367904*nThree+467184*nOne≤277368*(degK-4*db-2*dt)+435188*(degU-db-dt)+171620*(degR-db)+1814620*nLow+14424*back)
      (guard51:152046592+580*db+464*dt+232*nOne+2*nThree≤56*back+4*degR+108*zDen+56*degK+352*degU+67*degY+366*nLow)
      (guard52:259003842+1450*db+852*dt+78*zDen+735*degY+468*nThree≤12*back+154*degR+222*degK+408*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee13m0 (b0:4*zDen+1024≤degY) (b1:degY=2048) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:294921984000+357012*zDen+886416*degY+1587572*nThree+794820*nOne≤221382*(degK-4*db-2*dt)+546440*(degU-db-dt)+356596*(degR-db)+1784024*nLow)
      (moreQ:148655308800+183980*zDen+452054*degY+330872*nThree+255028*nOne≤111598*(degK-4*db-2*dt)+271248*(degU-db-dt)+154452*(degR-db)+893124*nLow+6052*back)
      (guard51:152046592+580*db+464*dt+116*zDen+232*nOne+2*nThree≤56*back+116*degR+464*degU+67*degY+366*nLow)
      (guard52:258857472+1450*db+852*dt+302*zDen+735*degY+468*nThree≤12*back+266*degR+166*degK+520*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee13m1 (b0:4*zDen+1024≤degY) (b1:degY=2048) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:294921984000+89108*zDen+886416*degY+1587572*nThree+794820*nOne≤288358*(degK-4*db-2*dt)+412488*(degU-db-dt)+222644*(degR-db)+1784024*nLow)
      (moreQ:148655308800+80044*zDen+452054*degY+330872*nThree+255028*nOne≤137582*(degK-4*db-2*dt)+219280*(degU-db-dt)+102484*(degR-db)+893124*nLow+6052*back)
      (guard52:258857472+1450*db+852*dt+78*zDen+735*degY+468*nThree≤12*back+154*degR+222*degK+408*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee14m0 (b0:4*zDen+2048≤degY) (b1:degY=2048) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:295056680932+356640*zDen+885708*degY+1463396*nThree+741444*nOne≤220458*(degK-4*db-2*dt)+547216*(degU-db-dt)+357520*(degR-db)+1794224*nLow)
      (moreQ:150371461688+230468*zDen+460874*degY+0*nThree+0*nOne≤87822*(degK-4*db-2*dt)+318616*(degU-db-dt)+0*(degR-db)+1328296*nLow+26804*back)
      (guard51:152049664+580*db+464*dt+116*zDen+232*nOne+2*nThree≤56*back+116*degR+464*degU+67*degY+366*nLow)
      (guard52:259009986+1450*db+852*dt+302*zDen+735*degY+468*nThree≤12*back+266*degR+166*degK+520*degU+1166*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee14m1 (b0:4*zDen+2048≤degY) (b1:degY=2048) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:295056680932+85152*zDen+885708*degY+1463396*nThree+741444*nOne≤288330*(degK-4*db-2*dt)+411472*(degU-db-dt)+221776*(degR-db)+1794224*nLow)
      (moreQ:150371461688+126084*zDen+460874*degY+0*nThree+0*nOne≤113918*(degK-4*db-2*dt)+266424*(degU-db-dt)-52192*(degR-db)+1328296*nLow+26804*back)
      (guard51:152049664+580*db+464*dt+232*nOne+2*nThree≤56*back+4*degR+108*zDen+56*degK+352*degU+67*degY+366*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee15m0 (b0:4*zDen+1024≤degY) (b1:3072≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:2941817268224+3575776*zDen+8862201*degY+15439900*nThree+7857120*nOne≤2201176*(degK-4*db-2*dt)+5478852*(degU-db-dt)+3560300*(degR-db)+17738324*nLow)
      (moreQ:29627633664+38084*zDen+90397*degY+52748*nThree+43092*nOne≤22110*(degK-4*db-2*dt)+54840*(degU-db-dt)+28332*(degR-db)+179312*nLow+1480*back)
      (guard51:152046592+580*db+464*dt+116*zDen+232*nOne+2*nThree≤56*back+116*degR+464*degU+67*degY+366*nLow)
      (guard52:240133120+1300*db+790*dt+292*zDen+444*degY+240*nThree≤14*back+224*degR+143*degK+504*degU+982*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee15m1 (b0:4*zDen+1024≤degY) (b1:3072≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:2941817268224+855968*zDen+8862201*degY+15439900*nThree+7857120*nOne≤2881128*(degK-4*db-2*dt)+4118948*(degU-db-dt)+2200396*(degR-db)+17738324*nLow)
      (moreQ:29627633664+15684*zDen+90397*degY+52748*nThree+43092*nOne≤27710*(degK-4*db-2*dt)+43640*(degU-db-dt)+17132*(degR-db)+179312*nLow+1480*back)
      (guard51:152046592+580*db+464*dt+232*nOne+2*nThree≤56*back+4*degR+108*zDen+56*degK+352*degU+67*degY+366*nLow)
      (guard52:240133120+1300*db+790*dt+68*zDen+444*degY+240*nThree≤14*back+112*degR+199*degK+392*degU+982*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee16m0 (b0:4*zDen+64≤degY) (b1:degY≤15104)
      (row0:2683547549568+272184*zDen+2154843*degY+10625940*nThree+11648520*nOne≤2223096*(degK-4*db-2*dt)+4446192*(degU-db-dt)+1050828*(degR-db)+23297424*nLow)
      (guard51:2300581888+12288*db+7680*dt+2203*degY+12096*nThree≤768*degR+880*zDen+1920*degK+3840*degU+7680*nLow)
      (guard52:5672820736+30336*db+18816*dt+3571*degY+23040*nThree≤2304*degR+496*zDen+4608*degK+9600*degU+15744*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee17m0 (b0:4*zDen+64≤degY) (b1:15104≤degY)
      (row0:28791876736-11012*zDen+84806*degY+149752*nThree+68400*nOne≤24716*(degK-4*db-2*dt)+49432*(degU-db-dt)+8036*(degR-db)+169884*nLow)
      (moreQ:14709482496-8788*zDen+41581*degY+0*nThree+0*nOne≤9978*(degK-4*db-2*dt)+29568*(degU-db-dt)+0*(degR-db)+130264*nLow+2564*back)
      (guard51:75497664+412*db+258*dt+216*degY+264*nThree≤2*back+24*degR+18*zDen+65*degK+128*degU+334*nLow+18*nOne)
      (guard52:66060480+338*db+224*dt+186*degY+204*nThree≤2*back+12*degR+34*zDen+51*degK+122*degU+322*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee18m0 (b0:4*zDen+128≤degY) (b1:degY≤8320)
      (row0:267134095872-73524*zDen+240548*degY+1347852*nThree+611976*nOne≤222396*(degK-4*db-2*dt)+444792*(degU-db-dt)+93108*(degR-db)+1533996*nLow)
      (guard51:119369472+528*db+384*dt+24*nOne≤24*back+96*zDen+72*degK+240*degU+77*degY+864*nLow)
      (guard52:261844224+1176*db+852*dt+169*degY≤24*back+132*zDen+162*degK+528*degU+1020*nLow+12*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee19m0 (b0:4*zDen+128≤degY) (b1:65536+zDen≤8*degY)
      (row0:29146375424-10008*zDen+84876*degY+157984*nThree+76884*nOne≤24716*(degK-4*db-2*dt)+49432*(degU-db-dt)+8700*(degR-db)+175752*nLow)
      (moreQ:59083646464-22248*zDen+168957*degY+0*nThree+17268*nOne≤39908*(degK-4*db-2*dt)+118044*(degU-db-dt)+0*(degR-db)+376984*nLow+6508*back)
      (guard51:155190144+830*db+524*dt+450*degY+540*nThree≤4*back+48*degR+28*zDen+129*degK+266*degU+492*nLow+36*nOne)
      (guard52:159384576+814*db+536*dt+455*degY+558*nThree≤4*back+30*degR+68*zDen+124*degK+288*degU+536*nLow+6*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee20m0 (b0:4*zDen+256≤degY) (b1:degY≤4352)
      (row0:88696485638400-26766000*zDen+79881600*degY+461984800*nThree+153200000*nOne≤74103200*(degK-4*db-2*dt)+148206400*(degU-db-dt)+28626000*(degR-db)+449613200*nLow)
      (row1:8892664388000-2356400*zDen+7995688*degY+35672800*nThree+33836800*nOne≤7413200*(degK-4*db-2*dt)+14826400*(degU-db-dt)+2902000*(degR-db)+65065200*nLow)
      (row2:2952311305600-908000*zDen+307952*degY+19760000*nThree+21628800*nOne≤2471600*(degK-4*db-2*dt)+4943200*(degU-db-dt)+952800*(degR-db)+36622000*nLow)
      (moreQ:3015348992000-912400*zDen+3328900*degY+1062400*nThree+1288800*nOne≤1938600*(degK-4*db-2*dt)+6028800*(degU-db-dt)+0*(degR-db)+18513600*nLow+310400*back)
      (guard51:247467520+1120*db+808*dt+317*degY+24*nOne+972*nThree≤28*back+164*zDen+156*degK+496*degU+1320*nLow)
      (guard52:34603648+158*db+113*dt+41*degY+10*nOne+67*nThree≤2*back+degR+14*zDen+22*degK+69*degU+204*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee21m0 (b0:4*zDen+256≤degY) (b1:4608≤degY)
      (row0:87892588032-28776*zDen+254708*degY+461984*nThree+157876*nOne≤74104*(degK-4*db-2*dt)+148208*(degU-db-dt)+26860*(degR-db)+454296*nLow)
      (row1:29146532352-10008*zDen+84876*degY+197600*nThree+216296*nOne≤24716*(degK-4*db-2*dt)+49432*(degU-db-dt)+8700*(degR-db)+366232*nLow)
      (row2:29368850944-8524*zDen+85101*degY+118064*nThree+129428*nOne≤24716*(degK-4*db-2*dt)+49432*(degU-db-dt)+9084*(degR-db)+228292*nLow)
      (moreQ:30073790976-9204*zDen+84671*degY+0*nThree+28524*nOne≤19464*(degK-4*db-2*dt)+59932*(degU-db-dt)+0*(degR-db)+197656*nLow+3028*back)
      (guard51:247467520+1120*db+808*dt+317*degY+24*nOne+972*nThree≤28*back+164*zDen+156*degK+496*degU+1320*nLow)
      (guard52:34603648+158*db+113*dt+41*degY+10*nOne+67*nThree≤2*back+degR+14*zDen+22*degK+69*degU+204*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee22m0 (b0:4*zDen+512≤degY) (b1:degY=512) (b2:zDen=0)
      (row0:29637475004-8212*zDen+85059*degY+149716*nThree+70560*nOne≤24730*(degK-4*db-2*dt)+49472*(degU-db-dt)+9644*(degR-db)+173076*nLow)
      (moreQ:15074993124-1456*zDen+42988*degY+0*nThree+1512*nOne≤7418*(degK-4*db-2*dt)+34624*(degU-db-dt)+0*(degR-db)+103392*nLow+2024*back)
      (guard51:247471104+1120*db+808*dt+317*degY+24*nOne+972*nThree≤28*back+164*zDen+156*degK+496*degU+1320*nLow)
      (guard52:71305728+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee23m0 (b0:4*zDen+512≤degY) (b1:degY=1024) (b2:zDen=0)
      (row0:29619877376-8212*zDen+85059*degY+150488*nThree+72124*nOne≤24730*(degK-4*db-2*dt)+49472*(degU-db-dt)+9644*(degR-db)+174640*nLow)
      (moreQ:15064325632-1456*zDen+42988*degY+0*nThree+0*nOne≤7418*(degK-4*db-2*dt)+34624*(degU-db-dt)+0*(degR-db)+101880*nLow+2024*back)
      (guard51:247471104+1120*db+808*dt+317*degY+24*nOne+972*nThree≤28*back+164*zDen+156*degK+496*degU+1320*nLow)
      (guard52:71305728+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee24m0 (b0:4*zDen+512≤degY) (b1:degY=1536) (b2:zDen=256)
      (row0:88803359104-22828*zDen+255549*degY+448444*nThree+206692*nOne≤74132*(degK-4*db-2*dt)+148264*(degU-db-dt)+28760*(degR-db)+518976*nLow)
      (guard51:247471104+1120*db+808*dt+317*degY+24*nOne+972*nThree≤28*back+164*zDen+156*degK+496*degU+1320*nLow)
      (guard52:71305728+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee25m0 (b0:4*zDen+512≤degY) (b1:degY=2048)
      (row0:29570697920-7576*zDen+85187*degY+151732*nThree+68208*nOne≤24704*(degK-4*db-2*dt)+49408*(degU-db-dt)+9584*(degR-db)+173084*nLow)
      (guard51:247471104+1120*db+808*dt+317*degY+24*nOne+972*nThree≤28*back+164*zDen+156*degK+496*degU+1320*nLow)
      (guard52:71305728+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee26m0 (b0:4*zDen+512≤degY) (b1:degY=2560) (b2:zDen=512)
      (row0:88518639616-23656*zDen+255542*degY+448348*nThree+204648*nOne≤74116*(degK-4*db-2*dt)+148232*(degU-db-dt)+27928*(degR-db)+519272*nLow)
      (moreQ:14964191488-4212*zDen+42437*degY+0*nThree+17788*nOne≤9782*(degK-4*db-2*dt)+30096*(degU-db-dt)+0*(degR-db)+98104*nLow+1412*back)
      (guard51:247471104+1120*db+808*dt+317*degY+24*nOne+972*nThree≤28*back+164*zDen+156*degK+496*degU+1320*nLow)
      (guard52:71305728+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee27m0 (b0:4*zDen+512≤degY) (b1:3072≤degY)
      (row0:88449424384-24068*zDen+255484*degY+472496*nThree+230656*nOne≤74160*(degK-4*db-2*dt)+148320*(degU-db-dt)+27896*(degR-db)+527300*nLow)
      (moreQ:29990569984-8308*zDen+84895*degY+0*nThree+29192*nOne≤19564*(degK-4*db-2*dt)+59932*(degU-db-dt)+0*(degR-db)+188216*nLow+2788*back)
      (guard52:71305728+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee28m0 (b0:4*zDen+1024≤degY) (b1:degY=1024) (b2:zDen=0)
      (row0:29615076384+7080*zDen+85243*degY+149716*nThree+68392*nOne≤24732*(degK-4*db-2*dt)+49464*(degU-db-dt)+9560*(degR-db)+171308*nLow)
      (moreQ:15037769232+3116*zDen+42385*degY+0*nThree+24356*nOne≤9736*(degK-4*db-2*dt)+30052*(degU-db-dt)+0*(degR-db)+102704*nLow+1368*back)
      (guard52:71308288+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee29m0 (b0:4*zDen+1024≤degY) (b1:degY=2048) (b2:zDen=0)
      (row0:29564688384+7080*zDen+85243*degY+149716*nThree+71320*nOne≤24732*(degK-4*db-2*dt)+49464*(degU-db-dt)+9560*(degR-db)+174640*nLow)
      (moreQ:15012575232+3116*zDen+42385*degY+0*nThree+16976*nOne≤9736*(degK-4*db-2*dt)+30052*(degU-db-dt)+0*(degR-db)+95324*nLow+1368*back)
      (guard52:71308288+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee30m0 (b0:4*zDen+2048≤degY) (b1:degY=2048) (b2:zDen=0)
      (row0:29555610132-8152*zDen+85106*degY+149716*nThree+72120*nOne≤24732*(degK-4*db-2*dt)+49464*(degU-db-dt)+9468*(degR-db)+174640*nLow)
      (moreQ:15007558164-4748*zDen+42318*degY+0*nThree+18620*nOne≤9762*(degK-4*db-2*dt)+30000*(degU-db-dt)+0*(degR-db)+95476*nLow+1332*back)
      (guard52:71313408+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee31m0 (b0:4*zDen+1024≤degY) (b1:3072≤degY)
      (row0:88463945728-25320*zDen+255213*degY+440808*nThree+197372*nOne≤74132*(degK-4*db-2*dt)+148264*(degU-db-dt)+27912*(degR-db)+509656*nLow)
      (guard51:247478272+1120*db+808*dt+317*degY+24*nOne+972*nThree≤28*back+164*zDen+156*degK+496*degU+1320*nLow)
      (guard52:71308288+320*db+232*dt+30*degY≤6*back+26*zDen+44*degK+144*degU+260*nLow+56*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee34m0 (b0:4*zDen+128≤degY) (b1:degY≤8320) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:148667167488+190620*zDen+94802*degY+771980*nThree+384420*nOne≤114520*(degK-4*db-2*dt)+265060*(degU-db-dt)+150740*(degR-db)+878520*nLow)
      (guard52:545267456+2596*db+1780*dt+792*zDen≤44*back+196*degR+310*degK+1160*degU+145*degY+1876*nLow+40*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee34m1 (b0:4*zDen+128≤degY) (b1:degY≤8320) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:148667167488+114460*zDen+94802*degY+771980*nThree+384420*nOne≤133560*(degK-4*db-2*dt)+226980*(degU-db-dt)+112660*(degR-db)+878520*nLow)
      (guard52:545267456+2596*db+1780*dt+28*degR+344*zDen≤44*back+422*degK+936*degU+145*degY+1876*nLow+40*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee35m0 (b0:4*zDen+128≤degY) (b1:65536+zDen≤8*degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:291498487040+375712*zDen+925735*degY+1543988*nThree+794820*nOne≤226576*(degK-4*db-2*dt)+534980*(degU-db-dt)+309184*(degR-db)+1782952*nLow)
      (guard52:545267456+2596*db+1780*dt+792*zDen≤44*back+196*degR+310*degK+1160*degU+145*degY+1876*nLow+40*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee35m1 (b0:4*zDen+128≤degY) (b1:65536+zDen≤8*degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:291498487040+238176*zDen+925735*degY+1543988*nThree+794820*nOne≤260960*(degK-4*db-2*dt)+466212*(degU-db-dt)+240416*(degR-db)+1782952*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee36m0 (b0:4*zDen+256≤degY) (b1:degY≤4352) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:29630005445600+37546800*zDen+18377912*degY+154398800*nThree+76885200*nOne≤23289200*(degK-4*db-2*dt)+52302000*(degU-db-dt)+30976800*(degR-db)+175765600*nLow)
      (moreQ:74568634009600+110133200*zDen+58623000*degY+172293200*nThree+149300800*nOne≤55338200*(degK-4*db-2*dt)+136516000*(degU-db-dt)+38720400*(degR-db)+471200000*nLow+2981200*back)
      (guard51:415239168+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow)
      (guard52:299902208+1384*db+974*dt+434*zDen+292*degY+160*nOne≤24*back+78*degR+166*degK+642*degU+1734*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee36m1 (b0:4*zDen+256≤degY) (b1:degY≤4352) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:29630005445600+23614000*zDen+18377912*degY+154398800*nThree+76885200*nOne≤26772400*(degK-4*db-2*dt)+45335600*(degU-db-dt)+24010400*(degR-db)+175765600*nLow)
      (moreQ:74568634009600+62914000*zDen+58623000*degY+172293200*nThree+149300800*nOne≤67143000*(degK-4*db-2*dt)+112906400*(degU-db-dt)+15110800*(degR-db)+471200000*nLow+2981200*back)
      (guard51:415239168+1460*db+1256*dt+20*degR+68*nOne≤176*back+120*zDen+112*degK+1032*degU+187*degY+620*nLow)
      (guard52:299902208+1384*db+974*dt+34*degR+210*zDen+292*degY+160*nOne≤24*back+222*degK+530*degU+1734*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee37m0 (b0:4*zDen+256≤degY) (b1:4608≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:293279692288+375844*zDen+924529*degY+1543988*nThree+768852*nOne≤232440*(degK-4*db-2*dt)+523156*(degU-db-dt)+305508*(degR-db)+1756888*nLow)
      (moreQ:29747325952+46000*zDen+94882*degY+0*nThree+18536*nOne≤17826*(degK-4*db-2*dt)+64112*(degU-db-dt)+0*(degR-db)+293400*nLow+5552*back)
      (guard51:415239168+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow)
      (guard52:299902208+1384*db+974*dt+434*zDen+292*degY+160*nOne≤24*back+78*degR+166*degK+642*degU+1734*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee37m1 (b0:4*zDen+256≤degY) (b1:4608≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:293279692288+235172*zDen+924529*degY+1543988*nThree+768852*nOne≤267608*(degK-4*db-2*dt)+452820*(degU-db-dt)+235172*(degR-db)+1756888*nLow)
      (moreQ:29747325952+35696*zDen+94882*degY+0*nThree+18536*nOne≤20402*(degK-4*db-2*dt)+58960*(degU-db-dt)-5152*(degR-db)+293400*nLow+5552*back)
      (guard51:415239168+1460*db+1256*dt+20*degR+68*nOne≤176*back+120*zDen+112*degK+1032*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee38m0 (b0:4*zDen+512≤degY) (b1:degY=512) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:890341578176+1228808*zDen+2754644*degY+4439200*nThree+2177536*nOne≤701936*(degK-4*db-2*dt)+1562532*(degU-db-dt)+714768*(degR-db)+5296260*nLow)
      (guard51:415242240+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee38m1 (b0:4*zDen+512≤degY) (b1:degY=512) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:890341578176+663880*zDen+2754644*degY+4439200*nThree+2177536*nOne≤843168*(degK-4*db-2*dt)+1280068*(degU-db-dt)+432304*(degR-db)+5296260*nLow)
      (guard51:415242240+1460*db+1256*dt+20*degR+68*nOne≤176*back+120*zDen+112*degK+1032*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee39m0 (b0:4*zDen+512≤degY) (b1:degY=1024) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:296076778496+408652*zDen+918121*degY+1579384*nThree+768852*nOne≤234380*(degK-4*db-2*dt)+521644*(degU-db-dt)+238256*(degR-db)+1759256*nLow)
      (moreQ:296842668032+420384*zDen+920680*degY+1189128*nThree+807848*nOne≤228524*(degK-4*db-2*dt)+531916*(degU-db-dt)+204844*(degR-db)+1796812*nLow+5068*back)
      (guard52:300897792+1298*db+972*dt+426*zDen+735*degY+36*nOne≤32*back+38*degR+144*degK+684*degU+1038*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee39m1 (b0:4*zDen+512≤degY) (b1:degY=1024) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:296076778496+220044*zDen+918121*degY+1579384*nThree+768852*nOne≤281532*(degK-4*db-2*dt)+427340*(degU-db-dt)+143952*(degR-db)+1759256*nLow)
      (moreQ:296842668032+233568*zDen+920680*degY+1189128*nThree+807848*nOne≤275228*(degK-4*db-2*dt)+438508*(degU-db-dt)+111436*(degR-db)+1796812*nLow+5068*back)
      (guard52:300897792+1298*db+972*dt+74*degR+202*zDen+735*degY+36*nOne≤32*back+200*degK+572*degU+1038*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee40m0 (b0:4*zDen+512≤degY) (b1:degY=1536) (b2:zDen=256) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:888474935296+1244608*zDen+2754946*degY+4520072*nThree+2277624*nOne≤695866*(degK-4*db-2*dt)+1572512*(degU-db-dt)+695684*(degR-db)+5241868*nLow)
      (guard52:300721792+1298*db+972*dt+426*zDen+735*degY+36*nOne≤32*back+38*degR+144*degK+684*degU+1038*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee40m1 (b0:4*zDen+512≤degY) (b1:degY=1536) (b2:zDen=256) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:888474935296+668928*zDen+2754946*degY+4520072*nThree+2277624*nOne≤839786*(degK-4*db-2*dt)+1284672*(degU-db-dt)+407844*(degR-db)+5241868*nLow)
      (guard52:300721792+1298*db+972*dt+74*degR+202*zDen+735*degY+36*nOne≤32*back+200*degK+572*degU+1038*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee41m0 (b0:4*zDen+512≤degY) (b1:degY=2048) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:295596139648+418440*zDen+918836*degY+1480436*nThree+683416*nOne≤231584*(degK-4*db-2*dt)+525636*(degU-db-dt)+226404*(degR-db)+1746680*nLow)
      (guard51:415242240+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee41m1 (b0:4*zDen+512≤degY) (b1:degY=2048) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:295596139648+225352*zDen+918836*degY+1480436*nThree+683416*nOne≤279856*(degK-4*db-2*dt)+429092*(degU-db-dt)+129860*(degR-db)+1746680*nLow)
      (guard51:415242240+1460*db+1256*dt+20*degR+68*nOne≤176*back+120*zDen+112*degK+1032*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee42m0 (b0:4*zDen+512≤degY) (b1:degY=2560) (b2:zDen=512) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:294938387968+418440*zDen+918836*degY+1507204*nThree+683416*nOne≤231584*(degK-4*db-2*dt)+525636*(degU-db-dt)+226404*(degR-db)+1746680*nLow)
      (guard51:415242240+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow)
      (guard52:300161792+1298*db+972*dt+426*zDen+735*degY+36*nOne≤32*back+38*degR+144*degK+684*degU+1038*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee42m1 (b0:4*zDen+512≤degY) (b1:degY=2560) (b2:zDen=512) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:294938387968+225352*zDen+918836*degY+1507204*nThree+683416*nOne≤279856*(degK-4*db-2*dt)+429092*(degU-db-dt)+129860*(degR-db)+1746680*nLow)
      (guard51:415242240+1460*db+1256*dt+20*degR+68*nOne≤176*back+120*zDen+112*degK+1032*degU+187*degY+620*nLow)
      (guard52:300161792+1298*db+972*dt+74*degR+202*zDen+735*degY+36*nOne≤32*back+200*degK+572*degU+1038*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee43m0 (b0:4*zDen+512≤degY) (b1:3072≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:884873796608+1253660*zDen+2757679*degY+4895320*nThree+2306560*nOne≤693510*(degK-4*db-2*dt)+1578184*(degU-db-dt)+669880*(degR-db)+5271764*nLow)
      (guard51:415242240+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee43m1 (b0:4*zDen+512≤degY) (b1:3072≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:884873796608+672604*zDen+2757679*degY+4895320*nThree+2306560*nOne≤838774*(degK-4*db-2*dt)+1287656*(degU-db-dt)+379352*(degR-db)+5271764*nLow)
      (guard52:289427456+1232*db+936*dt+84*degR+192*zDen≤32*back+190*degK+556*degU+73*degY+400*nLow+2*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee44m0 (b0:4*zDen+1024≤degY) (b1:degY=1024) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:296359889212+419884*zDen+919040*degY+1480864*nThree+728652*nOne≤232110*(degK-4*db-2*dt)+524584*(degU-db-dt)+223444*(degR-db)+1776592*nLow)
      (guard51:415248384+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee44m1 (b0:4*zDen+1024≤degY) (b1:degY=1024) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:296359889212+226348*zDen+919040*degY+1480864*nThree+728652*nOne≤280494*(degK-4*db-2*dt)+427816*(degU-db-dt)+126676*(degR-db)+1776592*nLow)
      (guard51:415248384+1460*db+1256*dt+20*degR+68*nOne≤176*back+120*zDen+112*degK+1032*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee45m0 (b0:4*zDen+1024≤degY) (b1:degY=2048) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:295856009216+419884*zDen+919040*degY+1579384*nThree+768852*nOne≤232110*(degK-4*db-2*dt)+524584*(degU-db-dt)+223444*(degR-db)+1757656*nLow)
      (guard51:415248384+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee45m1 (b0:4*zDen+1024≤degY) (b1:degY=2048) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:295856009216+226348*zDen+919040*degY+1579384*nThree+768852*nOne≤280494*(degK-4*db-2*dt)+427816*(degU-db-dt)+126676*(degR-db)+1757656*nLow)
      (guard52:300854272+1298*db+972*dt+74*degR+202*zDen+735*degY+36*nOne≤32*back+200*degK+572*degU+1038*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee46m0 (b0:4*zDen+2048≤degY) (b1:degY=2048) (b2:zDen=0) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:295795279140+416388*zDen+918568*degY+1452760*nThree+707436*nOne≤232266*(degK-4*db-2*dt)+524272*(degU-db-dt)+226292*(degR-db)+1746232*nLow)
      (guard51:415260672+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee46m1 (b0:4*zDen+2048≤degY) (b1:degY=2048) (b2:zDen=0) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:295795279140+222404*zDen+918568*degY+1452760*nThree+707436*nOne≤280762*(degK-4*db-2*dt)+427280*(degU-db-dt)+129300*(degR-db)+1746232*nLow)
      (guard52:301022732+1298*db+972*dt+74*degR+202*zDen+735*degY+36*nOne≤32*back+200*degK+572*degU+1038*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee47m0 (b0:4*zDen+1024≤degY) (b1:3072≤degY) (sign:8*zDen+2*degK-4*degU-4*degR≤0)
      (row0:88432005120+124708*zDen+275654*degY+435828*nThree+204924*nOne≤69606*(degK-4*db-2*dt)+157592*(degU-db-dt)+67632*(degR-db)+524024*nLow)
      (moreQ:14873540608+23036*zDen+47502*degY+0*nThree+0*nOne≤8750*(degK-4*db-2*dt)+32160*(degU-db-dt)+0*(degR-db)+125932*nLow+2520*back)
      (guard51:415248384+1460*db+1256*dt+328*zDen+68*nOne≤176*back+204*degR+1256*degU+187*degY+620*nLow)
      (guard52:289447936+1232*db+936*dt+416*zDen≤32*back+28*degR+134*degK+668*degU+73*degY+400*nLow+2*nOne):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree
  | pee47m1 (b0:4*zDen+1024≤degY) (b1:3072≤degY) (sign:0≤8*zDen+2*degK-4*degU-4*degR)
      (row0:88432005120+66468*zDen+275654*degY+435828*nThree+204924*nOne≤84166*(degK-4*db-2*dt)+128472*(degU-db-dt)+38512*(degR-db)+524024*nLow)
      (moreQ:14873540608+18108*zDen+47502*degY+0*nThree+0*nOne≤9982*(degK-4*db-2*dt)+29696*(degU-db-dt)-2464*(degR-db)+125932*nLow+2520*back)
      (guard51:415248384+1460*db+1256*dt+20*degR+68*nOne≤176*back+120*zDen+112*degK+1032*degU+187*degY+620*nLow):PERows49 db dt back degR zDen degK degU degY nLow nOne nThree

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
