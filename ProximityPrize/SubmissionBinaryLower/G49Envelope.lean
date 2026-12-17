import ProximityPrize.SubmissionBinaryLower.PEEnvelope49

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200

inductive GrowsMove49 (db dt back δ degR zDen degK degU degY nLow nOne nThree:ℚ):Prop where
  | c0m0 (b0:4*zDen+32≤ degY) (b1:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:30591220416+20472*zDen+23851*degY+118064*nThree+129428*nOne≤20416*(degK-4*db-2*dt)+58092*(degU-db-dt)+28456*(degR-db)+257920*nLow):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c0m1 (b0:4*zDen+32≤ degY) (b1:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:30591220416-16680*zDen+23851*degY+118064*nThree+129428*nOne≤29704*(degK-4*db-2*dt)+39516*(degU-db-dt)+9880*(degR-db)+257920*nLow):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c1m0 (b0:4*zDen+64≤ degY) (b1:degY≤15744) (b2:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:444679378432+273996*zDen+346373*degY+1770984*nThree+1941420*nOne≤326100*(degK-4*db-2*dt)+830532*(degU-db-dt)+404928*(degR-db)+3883560*nLow)
      (p1:88776072704+54288*zDen+69223*degY+354192*nThree+388284*nOne≤65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+600360*nLow)
      (p2:88776072704+54288*zDen+69223*degY+592800*nThree+388284*nOne≤65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+777288*nLow)
      (p3:88776072704+54288*zDen+69223*degY+356916*nThree-116952*nOne≤65364*(degK-4*db-2*dt)+166404*(degU-db-dt)+80976*(degR-db)+212076*nLow)
      (p4:22277084192+13302*zDen+17728*degY+89172*nThree+70410*nOne≤15993*(degK-4*db-2*dt)+42141*(degU-db-dt)+19797*(degR-db)+162858*nLow+351*back)
      (p5:66815692256+39765*zDen+53257*degY+267429*nThree+257499*nOne≤47946*(degK-4*db-2*dt)+126591*(degU-db-dt)+59307*(degR-db)+446334*nLow+1119*back)
      (sphere:3005566974053504+1812025176*zDen+2478057535*degY+16475829768*db+9339168768*dt+3114384744*δ+11999999976*nThree≤2043713370*degK+5859660012*degU+2441316276*degR+12000006144*nLow+75989748*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c1m1 (b0:4*zDen+64≤ degY) (b1:degY≤15744) (b2:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:444679378432-328212*zDen+346373*degY+1770984*nThree+1941420*nOne≤476652*(degK-4*db-2*dt)+529428*(degU-db-dt)+103824*(degR-db)+3883560*nLow)
      (p1:88776072704-66384*zDen+69223*degY+354192*nThree+388284*nOne≤95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+600360*nLow)
      (p2:88776072704-66384*zDen+69223*degY+592800*nThree+388284*nOne≤95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+777288*nLow)
      (p3:88776072704-66384*zDen+69223*degY+356916*nThree-116952*nOne≤95532*(degK-4*db-2*dt)+106068*(degU-db-dt)+20640*(degR-db)+212076*nLow)
      (p4:22277084192-17442*zDen+17728*degY+89172*nThree+70410*nOne≤23679*(degK-4*db-2*dt)+26769*(degU-db-dt)+4425*(degR-db)+162858*nLow+351*back)
      (p5:66815692256-52611*zDen+53257*degY+267429*nThree+257499*nOne≤71040*(degK-4*db-2*dt)+80403*(degU-db-dt)+13119*(degR-db)+446334*nLow+1119*back)
      (sphere:3005566974053504+2478057535*degY+16475829768*db+9339168768*dt+3114384744*δ+11999999976*nThree≤2366597064*zDen+3088368930*degK+3770348892*degU+352005156*degR+12000006144*nLow+75989748*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c2m0 (b0:4*zDen+64≤ degY) (b1:15808≤ degY) (b2:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:285406598016+134884*zDen+885629*degY+1180660*nThree+1294280*nOne≤217402*(degK-4*db-2*dt)+553232*(degU-db-dt)+245788*(degR-db)+1974892*nLow)
      (p1:14252294400+6724*zDen+44285*degY+98140*nThree+64714*nOne≤10869*(degK-4*db-2*dt)+27724*(degU-db-dt)+12304*(degR-db)+129488*nLow)
      (p2:85832468736+31924*zDen+263453*degY+356840*nThree≤63864*(degK-4*db-2*dt)+168796*(degU-db-dt)+79296*(degR-db)+336576*nLow)
      (p3:43036821760+14786*zDen+131375*degY+178346*nThree+140662*nOne≤31136*(degK-4*db-2*dt)+85938*(degU-db-dt)+39196*(degR-db)+325544*nLow+700*back)
      (p4:717383135136+246988*zDen+2189673*degY+2972346*nThree+1418918*nOne≤518398*(degK-4*db-2*dt)+1433221*(degU-db-dt)+651879*(degR-db)+4492809*nLow+12299*back)
      (sphere:967160957345536+397070560*zDen+2965391547*degY+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤685954954*degK+1954137816*degU+809048932*degR+4000002048*nLow+17890284*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c2m1 (b0:4*zDen+64≤ degY) (b1:15808≤ degY) (b2:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:285406598016-332060*zDen+885629*degY+1180660*nThree+1294280*nOne≤334138*(degK-4*db-2*dt)+319760*(degU-db-dt)+12316*(degR-db)+1974892*nLow)
      (p1:14252294400-16604*zDen+44285*degY+98140*nThree+64714*nOne≤16701*(degK-4*db-2*dt)+16060*(degU-db-dt)+640*(degR-db)+129488*nLow)
      (p2:85832468736-116204*zDen+263453*degY+356840*nThree≤100896*(degK-4*db-2*dt)+94732*(degU-db-dt)+5232*(degR-db)+336576*nLow)
      (p3:43036821760-60622*zDen+131375*degY+178346*nThree+140662*nOne≤49988*(degK-4*db-2*dt)+48234*(degU-db-dt)+1492*(degR-db)+325544*nLow+700*back)
      (p4:717383135136-1009532*zDen+2189673*degY+2972346*nThree+1418918*nOne≤832528*(degK-4*db-2*dt)+804961*(degU-db-dt)+23619*(degR-db)+4492809*nLow+12299*back)
      (sphere:967160957345536+2965391547*degY+419420*degR+5507006564*db+3182925452*dt+1073527748*δ+3999999992*nThree+154057772*nOne≤1221866144*zDen+1090689130*degK+1144669464*degU+4000002048*nLow+17890284*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c3m0 (b0:4*zDen+128≤ degY) (b1:degY≤8576) (b2:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:88454650368+35100*zDen+76141*degY+592800*nThree+388284*nOne≤63246*(degK-4*db-2*dt)+170280*(degU-db-dt)+85524*(degR-db)+605136*nLow)
      (p1:887237406720+309096*zDen+753599*degY+3566088*nThree+3028992*nOne≤651090*(degK-4*db-2*dt)+1662192*(degU-db-dt)+836112*(degR-db)+6621144*nLow)
      (p2:29508008448+11744*zDen+25383*degY+119040*nThree-30784*nOne≤21074*(degK-4*db-2*dt)+56688*(degU-db-dt)+28492*(degR-db)+72112*nLow)
      (p3:44498547072+14088*zDen+39107*degY+178344*nThree+140544*nOne≤31458*(degK-4*db-2*dt)+85302*(degU-db-dt)+40746*(degR-db)+325458*nLow+702*back)
      (p4:445113194496+140298*zDen+392099*degY+1782924*nThree+1585152*nOne≤313821*(degK-4*db-2*dt)+854376*(degU-db-dt)+406776*(degR-db)+2938572*nLow+7422*back)
      (p5:1467251456+418*zDen+1306*degY+5944*nThree+4152*nOne≤1059*(degK-4*db-2*dt)+2884*(degU-db-dt)+1352*(degR-db)+9056*nLow+28*back)
      (sphere:2677376889927936+967299912*zDen+2367757043*degY+14895242100*db+8507951028*dt+2701596564*δ+10697871216*nThree+2514380616*nOne≤1838039016*degK+5219164068*degU+2323921968*degR+12000000000*nLow+48411384*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c3m1 (b0:4*zDen+128≤ degY) (b1:degY≤8576) (b2:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:88454650368-106884*zDen+76141*degY+592800*nThree+388284*nOne≤98742*(degK-4*db-2*dt)+99288*(degU-db-dt)+14532*(degR-db)+605136*nLow)
      (p1:887237406720-1165752*zDen+753599*degY+3566088*nThree+3028992*nOne≤1019802*(degK-4*db-2*dt)+924768*(degU-db-dt)+98688*(degR-db)+6621144*nLow)
      (p2:29508008448-35584*zDen+25383*degY+119040*nThree-30784*nOne≤32906*(degK-4*db-2*dt)+33024*(degU-db-dt)+4828*(degR-db)+72112*nLow)
      (p3:44498547072-61512*zDen+39107*degY+178344*nThree+140544*nOne≤50358*(degK-4*db-2*dt)+47502*(degU-db-dt)+2946*(degR-db)+325458*nLow+702*back)
      (p4:445113194496-616710*zDen+392099*degY+1782924*nThree+1585152*nOne≤503073*(degK-4*db-2*dt)+475872*(degU-db-dt)+28272*(degR-db)+2938572*nLow+7422*back)
      (p5:1467251456-2126*zDen+1306*degY+5944*nThree+4152*nOne≤1695*(degK-4*db-2*dt)+1612*(degU-db-dt)+80*(degR-db)+9056*nLow+28*back)
      (sphere:2677376889927936+2367757043*degY+14895242100*db+8507951028*dt+2701596564*δ+10697871216*nThree+2514380616*nOne≤3447664344*zDen+2941780080*degK+3011681940*degU+116439840*degR+12000000000*nLow+48411384*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c4m0 (b0:4*zDen+128≤ degY) (b1:548864+16*zDen≤67*degY) (b2:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:14454704128+6250*zDen+44070*degY+98800*nThree+64714*nOne≤10445*(degK-4*db-2*dt)+28632*(degU-db-dt)+13622*(degR-db)+100916*nLow)
      (p1:87076353536+34416*zDen+263483*degY+356800*nThree+60124*nOne≤64496*(degK-4*db-2*dt)+167532*(degU-db-dt)+79808*(degR-db)+400892*nLow)
      (p2:87369973248+31440*zDen+262599*degY+356692*nThree+281392*nOne≤62240*(degK-4*db-2*dt)+171988*(degU-db-dt)+77736*(degR-db)+651196*nLow+1400*back)
      (p3:72835575104+25402*zDen+218620*degY+297164*nThree+266191*nOne≤51727*(degK-4*db-2*dt)+143563*(degU-db-dt)+64661*(degR-db)+487891*nLow+1246*back)
      (sphere:812439603397888+305019488*zDen+2438896938*degY+4557022648*db+2628264200*dt+879925512*δ+3305564600*nThree+1109004584*nOne≤564560160*degK+1619423720*degU+679358288*degR+4000002048*nLow+15034980*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c4m1 (b0:4*zDen+128≤ degY) (b1:548864+16*zDen≤67*degY) (b2:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:14454704128-17174*zDen+44070*degY+98800*nThree+64714*nOne≤16301*(degK-4*db-2*dt)+16920*(degU-db-dt)+1910*(degR-db)+100916*nLow)
      (p1:87076353536-111696*zDen+263483*degY+356800*nThree+60124*nOne≤101024*(degK-4*db-2*dt)+94476*(degU-db-dt)+6752*(degR-db)+400892*nLow)
      (p2:87369973248-118512*zDen+262599*degY+356692*nThree+281392*nOne≤99728*(degK-4*db-2*dt)+97012*(degU-db-dt)+2760*(degR-db)+651196*nLow+1400*back)
      (p3:72835575104-99734*zDen+218620*degY+297164*nThree+266191*nOne≤83011*(degK-4*db-2*dt)+80995*(degU-db-dt)+2093*(degR-db)+487891*nLow+1246*back)
      (sphere:812439603397888+2438896938*degY+1443040*degR+4557022648*db+2628264200*dt+879925512*δ+3305564600*nThree+1109004584*nOne≤1056583168*zDen+904960824*degK+938622392*degU+4000002048*nLow+15034980*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c5m0 (b0:4*zDen+256≤ degY) (b1:degY≤4352) (b2:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:184155799450+85425*zDen+115518*degY+737900*nThree+516825*nOne≤137900*(degK-4*db-2*dt)+342475*(degU-db-dt)+170000*(degR-db)+962625*nLow)
      (p1:7351002479800+2701400*zDen+3133333*degY+49400000*nThree+32357000*nOne≤5444650*(degK-4*db-2*dt)+13813800*(degU-db-dt)+6765900*(degR-db)+64717000*nLow)
      (p2:73895858951200+30035700*zDen+61539831*degY+296596900*nThree+88969100*nOne≤54451200*(degK-4*db-2*dt)+138098100*(degU-db-dt)+67328600*(degR-db)+373634300*nLow)
      (p3:370535376200+134100*zDen+322628*degY+1486200*nThree+1172450*nOne≤261125*(degK-4*db-2*dt)+713600*(degU-db-dt)+327100*(degR-db)+2713900*nLow+5850*back)
      (p4:7417225494400+2685900*zDen+6473327*degY+29721100*nThree+17941400*nOne≤5205050*(degK-4*db-2*dt)+14290000*(degU-db-dt)+6531400*(degR-db)+46125100*nLow+123400*back)
      (sphere:20598322553897400+8582712500*zDen+17908345646*degY+113873667300*db+65464714100*dt+21545757700*δ+82331660600*nThree+28018600800*nOne≤14174988250*degK+40108068800*degU+17065645500*degR+100000051200*nLow+374166400*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c5m1 (b0:4*zDen+256≤ degY) (b1:degY≤4352) (b2:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:184155799450-203175*zDen+115518*degY+737900*nThree+516825*nOne≤210050*(degK-4*db-2*dt)+198175*(degU-db-dt)+25700*(degR-db)+962625*nLow)
      (p1:7351002479800-9661000*zDen+3133333*degY+49400000*nThree+32357000*nOne≤8535250*(degK-4*db-2*dt)+7632600*(degU-db-dt)+584700*(degR-db)+64717000*nLow)
      (p2:73895858951200-90197100*zDen+61539831*degY+296596900*nThree+88969100*nOne≤84509400*(degK-4*db-2*dt)+77981700*(degU-db-dt)+7212200*(degR-db)+373634300*nLow)
      (p3:370535376200-487500*zDen+322628*degY+1486200*nThree+1172450*nOne≤416525*(degK-4*db-2*dt)+402800*(degU-db-dt)+16300*(degR-db)+2713900*nLow+5850*back)
      (p4:7417225494400-9755700*zDen+6473327*degY+29721100*nThree+17941400*nOne≤8315450*(degK-4*db-2*dt)+8069200*(degU-db-dt)+310600*(degR-db)+46125100*nLow+123400*back)
      (sphere:20598322553897400+17908345646*degY+113873667300*db+65464714100*dt+21545757700*δ+82331660600*nThree+28018600800*nOne≤24530430700*zDen+22453274050*degK+23551497200*degU+509073900*degR+100000051200*nLow+374166400*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c6m0 (b0:4*zDen+256≤ degY) (b1:4608≤ degY) (b2:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:43681099008+20738*zDen+132556*degY+177098*nThree+123260*nOne≤32969*(degK-4*db-2*dt)+82296*(degU-db-dt)+40278*(degR-db)+229476*nLow)
      (p1:290519740928+112520*zDen+877601*degY+1976000*nThree+1294280*nOne≤216682*(degK-4*db-2*dt)+554672*(degU-db-dt)+264288*(degR-db)+2588592*nLow)
      (p2:292709345792+120072*zDen+878445*degY+1186416*nThree+350768*nOne≤216264*(degK-4*db-2*dt)+555492*(degU-db-dt)+266484*(degR-db)+1488600*nLow)
      (p3:22031385216+8189*zDen+65642*degY+89173*nThree+70362*nOne≤15564*(degK-4*db-2*dt)+42977*(degU-db-dt)+19334*(degR-db)+162799*nLow+350*back)
      (p4:293825217536+108784*zDen+875091*degY+1188952*nThree+563840*nOne≤207040*(degK-4*db-2*dt)+573956*(degU-db-dt)+257212*(degR-db)+1793304*nLow+4932*back)
      (sphere:819739617974784+340692436*zDen+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤568298260*degK+1614476876*degU+669871868*degR+4000002048*nLow+15067628*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c6m1 (b0:4*zDen+256≤ degY) (b1:4608≤ degY) (b2:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:43681099008-48190*zDen+132556*degY+177098*nThree+123260*nOne≤50201*(degK-4*db-2*dt)+47832*(degU-db-dt)+5814*(degR-db)+229476*nLow)
      (p1:290519740928-379480*zDen+877601*degY+1976000*nThree+1294280*nOne≤339682*(degK-4*db-2*dt)+308672*(degU-db-dt)+18288*(degR-db)+2588592*nLow)
      (p2:292709345792-362328*zDen+878445*degY+1186416*nThree+350768*nOne≤336864*(degK-4*db-2*dt)+314292*(degU-db-dt)+25284*(degR-db)+1488600*nLow)
      (p3:22031385216-29059*zDen+65642*degY+89173*nThree+70362*nOne≤24876*(degK-4*db-2*dt)+24353*(degU-db-dt)+710*(degR-db)+162799*nLow+350*back)
      (p4:293825217536-388496*zDen+875091*degY+1188952*nThree+563840*nOne≤331360*(degK-4*db-2*dt)+325316*(degU-db-dt)+8572*(degR-db)+1793304*nLow+4932*back)
      (sphere:819739617974784+2447370217*degY+4557541784*db+2630532372*dt+884334496*δ+3308613096*nThree+1123731568*nOne≤987934508*zDen+900454996*degK+950163404*degU+5558396*degR+4000002048*nLow+15067628*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c7m0 (b0:4*zDen+512≤ degY) (b1:degY=512) (b2:zDen=0) (b3:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:14755819024+5756*zDen+43803*degY+98800*nThree+64714*nOne≤10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+100856*nLow)
      (p1:147702161880+58102*zDen+438097*degY+594350*nThree+505528*nOne≤108700*(degK-4*db-2*dt)+276662*(degU-db-dt)+135124*(degR-db)+1104060*nLow)
      (p2:14755819812+5756*zDen+43803*degY+59520*nThree-15392*nOne≤10884*(degK-4*db-2*dt)+27694*(degU-db-dt)+13512*(degR-db)+36100*nLow)
      (p3:4445004866+1534*zDen+13084*degY+17834*nThree+14064*nOne≤3119*(degK-4*db-2*dt)+8600*(degU-db-dt)+3932*(degR-db)+32570*nLow+70*back)
      (p4:29675309596+10252*zDen+87213*degY+118864*nThree+106380*nOne≤20700*(degK-4*db-2*dt)+57404*(degU-db-dt)+26160*(degR-db)+195340*nLow+500*back)
      (sphere:1309112730094592+3272598279*degY+4160754312*db+851188256*dt+2264841016*δ+3999999992*nThree≤445131472*zDen+200*degK+4000000400*degU+160753112*degR+4000002048*nLow+4000000000*nOne+393601568*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c7m1 (b0:4*zDen+512≤ degY) (b1:degY=512) (b2:zDen=0) (b3:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:14755819024-18532*zDen+43803*degY+98800*nThree+64714*nOne≤16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+100856*nLow)
      (p1:147702161880-184490*zDen+438097*degY+594350*nThree+505528*nOne≤169348*(degK-4*db-2*dt)+155366*(degU-db-dt)+13828*(degR-db)+1104060*nLow)
      (p2:14755819812-18532*zDen+43803*degY+59520*nThree-15392*nOne≤16956*(degK-4*db-2*dt)+15550*(degU-db-dt)+1368*(degR-db)+36100*nLow)
      (p3:4445004866-6002*zDen+13084*degY+17834*nThree+14064*nOne≤5003*(degK-4*db-2*dt)+4832*(degU-db-dt)+164*(degR-db)+32570*nLow+70*back)
      (p4:29675309596-40052*zDen+87213*degY+118864*nThree+106380*nOne≤33276*(degK-4*db-2*dt)+32252*(degU-db-dt)+1008*(degR-db)+195340*nLow+500*back)
      (sphere:1309112730094592+3272598279*degY+1398891640*degR+4160754312*db+851188256*dt+2264841016*δ+3999999992*nThree≤3564420976*zDen+779822576*degK+2440355648*degU+4000002048*nLow+4000000000*nOne+393601568*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c8m0 (b0:4*zDen+512≤ degY) (b1:degY=1024) (b2:zDen=0) (b3:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:7374937216+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow)
      (p1:7374937216+2942*zDen+21917*degY+29743*nThree-9757*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow)
      (p2:4442477312+1534*zDen+13084*degY+17834*nThree+14064*nOne≤3119*(degK-4*db-2*dt)+8600*(degU-db-dt)+3932*(degR-db)+32570*nLow+70*back)
      (p3:29658471936+10252*zDen+87213*degY+118864*nThree+106380*nOne≤20700*(degK-4*db-2*dt)+57404*(degU-db-dt)+26160*(degR-db)+195340*nLow+500*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c8m1 (b0:4*zDen+512≤ degY) (b1:degY=1024) (b2:zDen=0) (b3:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:7374937216-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow)
      (p1:7374937216-9130*zDen+21917*degY+29743*nThree-9757*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow)
      (p2:4442477312-6002*zDen+13084*degY+17834*nThree+14064*nOne≤5003*(degK-4*db-2*dt)+4832*(degU-db-dt)+164*(degR-db)+32570*nLow+70*back)
      (p3:29658471936-40052*zDen+87213*degY+118864*nThree+106380*nOne≤33276*(degK-4*db-2*dt)+32252*(degU-db-dt)+1008*(degR-db)+195340*nLow+500*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c9m0 (b0:4*zDen+512≤ degY) (b1:degY=1536) (b2:zDen=256) (b3:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:7363743968+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow)
      (p1:88410811008+37244*zDen+263501*degY+356608*nThree+303300*nOne≤65008*(degK-4*db-2*dt)+166508*(degU-db-dt)+80712*(degR-db)+662508*nLow)
      (p2:7363743968+2942*zDen+21917*degY+29743*nThree-9757*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow)
      (p3:14786333952+5540*zDen+43726*degY+59448*nThree+46882*nOne≤10359*(degK-4*db-2*dt)+28744*(degU-db-dt)+13038*(degR-db)+108568*nLow+234*back)
      (p4:14802187072+5270*zDen+43647*degY+59432*nThree+53234*nOne≤10336*(degK-4*db-2*dt)+28746*(degU-db-dt)+13058*(degR-db)+97674*nLow+250*back)
      (sphere:1202865165534336+493271448*zDen+3552469838*degY+6592164096*db+3775983680*dt+1295828944*δ+3999999992*nThree+388815620*nOne≤802995942*degK+2394008916*degU+986171412*degR+4000002048*nLow+28002140*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c9m1 (b0:4*zDen+512≤ degY) (b1:degY=1536) (b2:zDen=256) (b3:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:7363743968-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow)
      (p1:88410811008-105988*zDen+263501*degY+356608*nThree+303300*nOne≤100816*(degK-4*db-2*dt)+94892*(degU-db-dt)+9096*(degR-db)+662508*nLow)
      (p2:7363743968-9130*zDen+21917*degY+29743*nThree-9757*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow)
      (p3:14786333952-19180*zDen+43726*degY+59448*nThree+46882*nOne≤16539*(degK-4*db-2*dt)+16384*(degU-db-dt)+678*(degR-db)+108568*nLow+234*back)
      (p4:14802187072-19738*zDen+43647*degY+59432*nThree+53234*nOne≤16588*(degK-4*db-2*dt)+16242*(degU-db-dt)+554*(degR-db)+97674*nLow+250*back)
      (sphere:1202865165534336+3552469838*degY+6592164096*db+3775983680*dt+1295828944*δ+3999999992*nThree+388815620*nOne≤1435208424*zDen+1285115910*degK+1429768980*degU+21931476*degR+4000002048*nLow+28002140*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c10m0 (b0:4*zDen+512≤ degY) (b1:degY=2048) (b2:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:7351024368+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow)
      (p1:88317324608+37244*zDen+263501*degY+356608*nThree+303300*nOne≤65008*(degK-4*db-2*dt)+166508*(degU-db-dt)+80712*(degR-db)+662508*nLow)
      (p2:7351024368+2942*zDen+21917*degY+29743*nThree-9757*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+17618*nLow)
      (p3:14771463552+5540*zDen+43726*degY+59448*nThree+46882*nOne≤10359*(degK-4*db-2*dt)+28744*(degU-db-dt)+13038*(degR-db)+108568*nLow+234*back)
      (p4:44369574752+16682*zDen+131167*degY+178340*nThree+84968*nOne≤30953*(degK-4*db-2*dt)+86312*(degU-db-dt)+39048*(degR-db)+269414*nLow+740*back)
      (sphere:1203398380800000+499298640*zDen+3553972599*degY+6531994860*db+3726883200*dt+1331447940*δ+3999999992*nThree≤785271164*degK+2429458472*degU+961451732*degR+4000002048*nLow+34139700*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c10m1 (b0:4*zDen+512≤ degY) (b1:degY=2048) (b2:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:7351024368-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow)
      (p1:88317324608-105988*zDen+263501*degY+356608*nThree+303300*nOne≤100816*(degK-4*db-2*dt)+94892*(degU-db-dt)+9096*(degR-db)+662508*nLow)
      (p2:7351024368-9130*zDen+21917*degY+29743*nThree-9757*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+17618*nLow)
      (p3:14771463552-19180*zDen+43726*degY+59448*nThree+46882*nOne≤16539*(degK-4*db-2*dt)+16384*(degU-db-dt)+678*(degR-db)+108568*nLow+234*back)
      (p4:44369574752-57526*zDen+131167*degY+178340*nThree+84968*nOne≤49505*(degK-4*db-2*dt)+49208*(degU-db-dt)+1944*(degR-db)+269414*nLow+740*back)
      (sphere:1203398380800000+3553972599*degY+6531994860*db+3726883200*dt+1331447940*δ+3999999992*nThree≤1416506064*zDen+1264222340*degK+1471556120*degU+3549380*degR+4000002048*nLow+34139700*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c11m0 (b0:4*zDen+512≤ degY) (b1:degY=2560) (b2:zDen=512) (b3:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:7328129088+2942*zDen+21917*degY+49400*nThree+32357*nOne≤5416*(degK-4*db-2*dt)+13885*(degU-db-dt)+6778*(degR-db)+50414*nLow)
      (p1:146966644736+62956*zDen+439513*degY+594350*nThree+505548*nOne≤108216*(degK-4*db-2*dt)+277586*(degU-db-dt)+134038*(degR-db)+1104032*nLow)
      (p2:88093952256+36792*zDen+263397*degY+356840*nThree≤65066*(degK-4*db-2*dt)+166512*(degU-db-dt)+80776*(degR-db)+336696*nLow)
      (p3:14760231680+5644*zDen+43753*degY+59448*nThree+46884*nOne≤10339*(degK-4*db-2*dt)+28724*(degU-db-dt)+13010*(degR-db)+108510*nLow+234*back)
      (p4:29527227392+11212*zDen+87483*degY+118892*nThree+56584*nOne≤20624*(degK-4*db-2*dt)+57556*(degU-db-dt)+25976*(degR-db)+179540*nLow+496*back)
      (sphere:994994242481408+420391956*zDen+2956800172*degY+5519978412*db+3179719600*dt+1058785124*δ+3999999992*nThree+600956924*nOne≤679502960*degK+1966929904*degU+835036668*degR+4000002048*nLow+18277028*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c11m1 (b0:4*zDen+512≤ degY) (b1:degY=2560) (b2:zDen=512) (b3:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:7328129088-9130*zDen+21917*degY+49400*nThree+32357*nOne≤8434*(degK-4*db-2*dt)+7849*(degU-db-dt)+742*(degR-db)+50414*nLow)
      (p1:146966644736-175508*zDen+439513*degY+594350*nThree+505548*nOne≤167832*(degK-4*db-2*dt)+158354*(degU-db-dt)+14806*(degR-db)+1104032*nLow)
      (p2:88093952256-106824*zDen+263397*degY+356840*nThree≤100970*(degK-4*db-2*dt)+94704*(degU-db-dt)+8968*(degR-db)+336696*nLow)
      (p3:14760231680-19028*zDen+43753*degY+59448*nThree+46884*nOne≤16507*(degK-4*db-2*dt)+16388*(degU-db-dt)+674*(degR-db)+108510*nLow+234*back)
      (p4:29527227392-38228*zDen+87483*degY+118892*nThree+56584*nOne≤32984*(degK-4*db-2*dt)+32836*(degU-db-dt)+1256*(degR-db)+179540*nLow+496*back)
      (sphere:994994242481408+2956800172*degY+5519978412*db+3179719600*dt+1058785124*δ+3999999992*nThree+600956924*nOne≤1173247788*zDen+1077912896*degK+1170110032*degU+38216796*degR+4000002048*nLow+18277028*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c12m0 (b0:4*zDen+512≤ degY) (b1:3072≤ degY) (b2:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:29323094016+12068*zDen+87835*degY+189824*nThree+129428*nOne≤21622*(degK-4*db-2*dt)+55624*(degU-db-dt)+26776*(degR-db)+207256*nLow)
      (p1:14695635712+6285*zDen+43964*degY+54850*nThree+59572*nOne≤10814*(degK-4*db-2*dt)+27775*(degU-db-dt)+13355*(degR-db)+119137*nLow)
      (p2:29302119424+11948*zDen+87815*degY+119040*nThree-30784*nOne≤21626*(degK-4*db-2*dt)+55672*(degU-db-dt)+26792*(degR-db)+72200*nLow)
      (p3:7375874560+2800*zDen+21883*degY+29724*nThree+23444*nOne≤5168*(degK-4*db-2*dt)+14381*(degU-db-dt)+6473*(degR-db)+54273*nLow+117*back)
      (p4:29509791744+11120*zDen+87509*degY+118892*nThree+56436*nOne≤20616*(degK-4*db-2*dt)+57636*(degU-db-dt)+25844*(degR-db)+179448*nLow+496*back)
      (sphere:1111414935417856+440767656*zDen+3230176888*degY+5410091668*db+2917485560*dt+1507394748*δ+3999999992*nThree≤559943666*degK+2519275092*degU+651041912*degR+4000002048*nLow+90209608*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c12m1 (b0:4*zDen+512≤ degY) (b1:3072≤ degY) (b2:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:29323094016-36028*zDen+87835*degY+189824*nThree+129428*nOne≤33646*(degK-4*db-2*dt)+31576*(degU-db-dt)+2728*(degR-db)+207256*nLow)
      (p1:14695635712-17547*zDen+43964*degY+54850*nThree+59572*nOne≤16772*(degK-4*db-2*dt)+15859*(degU-db-dt)+1439*(degR-db)+119137*nLow)
      (p2:29302119424-36244*zDen+87815*degY+119040*nThree-30784*nOne≤33674*(degK-4*db-2*dt)+31576*(degU-db-dt)+2696*(degR-db)+72200*nLow)
      (p3:7375874560-9536*zDen+21883*degY+29724*nThree+23444*nOne≤8252*(degK-4*db-2*dt)+8213*(degU-db-dt)+305*(degR-db)+54273*nLow+117*back)
      (p4:29509791744-38320*zDen+87509*degY+118892*nThree+56436*nOne≤32976*(degK-4*db-2*dt)+32916*(degU-db-dt)+1124*(degR-db)+179448*nLow+496*back)
      (sphere:1111414935417856+3230176888*degY+209577256*degR+5410091668*db+2917485560*dt+1507394748*δ+3999999992*nThree≤1280470680*zDen+990253250*degK+1658655924*degU+4000002048*nLow+90209608*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c13m0 (b0:4*zDen+1024≤ degY) (b1:degY=1024) (b2:zDen=0) (b3:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:14750963216+6202*zDen+43917*degY+98800*nThree+64714*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+100828*nLow)
      (p1:14750963216+6202*zDen+43917*degY+59488*nThree-19592*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+35152*nLow)
      (p2:2220984860+824*zDen+6557*degY+8917*nThree+7034*nOne≤1557*(degK-4*db-2*dt)+4305*(degU-db-dt)+1945*(degR-db)+16286*nLow+35*back)
      (p3:88944260192+32980*zDen+262235*degY+356596*nThree+319616*nOne≤62002*(degK-4*db-2*dt)+172520*(degU-db-dt)+77636*(degR-db)+585616*nLow+1496*back)
      (sphere:1739391997590564+732490832*zDen+3374965596*degY+8252761360*db+4430775320*dt+2435157168*δ≤824176756*degK+4000000400*degU+956053936*degR+8*nThree+4000002048*nLow+4000000000*nOne+152197324*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c13m1 (b0:4*zDen+1024≤ degY) (b1:degY=1024) (b2:zDen=0) (b3:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:14750963216-17702*zDen+43917*degY+98800*nThree+64714*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+100828*nLow)
      (p1:14750963216-17702*zDen+43917*degY+59488*nThree-19592*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+35152*nLow)
      (p2:2220984860-2896*zDen+6557*degY+8917*nThree+7034*nOne≤2487*(degK-4*db-2*dt)+2445*(degU-db-dt)+85*(degR-db)+16286*nLow+35*back)
      (p3:88944260192-116012*zDen+262235*degY+356596*nThree+319616*nOne≤99250*(degK-4*db-2*dt)+98024*(degU-db-dt)+3140*(degR-db)+585616*nLow+1496*back)
      (sphere:1739391997590564+3374965596*degY+344824592*degR+8252761360*db+4430775320*dt+2435157168*δ≤1869266224*zDen+1474616020*degK+2699121872*degU+8*nThree+4000002048*nLow+4000000000*nOne+152197324*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c14m0 (b0:4*zDen+1024≤ degY) (b1:degY=2048) (b2:zDen=0) (b3:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:14725769216+6202*zDen+43917*degY+98800*nThree+64714*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+100828*nLow)
      (p1:14725769216+6202*zDen+43917*degY+59520*nThree+25622*nOne≤10874*(degK-4*db-2*dt)+27686*(degU-db-dt)+13388*(degR-db)+77086*nLow)
      (p2:2217205760+824*zDen+6557*degY+8917*nThree+7034*nOne≤1557*(degK-4*db-2*dt)+4305*(degU-db-dt)+1945*(degR-db)+16286*nLow+35*back)
      (p3:29575329792+10892*zDen+87397*degY+118864*nThree+106536*nOne≤20688*(degK-4*db-2*dt)+57548*(degU-db-dt)+25876*(degR-db)+195288*nLow+500*back)
      (sphere:1691871257456640+603579144*zDen+3351955122*degY+7661686128*db+4162755064*dt+2655295904*δ≤745199300*degK+4000004400*degU+680884528*degR+8*nThree+4000022048*nLow+4000000000*nOne+165955992*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c14m1 (b0:4*zDen+1024≤ degY) (b1:degY=2048) (b2:zDen=0) (b3:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:14725769216-17702*zDen+43917*degY+98800*nThree+64714*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+100828*nLow)
      (p1:14725769216-17702*zDen+43917*degY+59520*nThree+25622*nOne≤16850*(degK-4*db-2*dt)+15734*(degU-db-dt)+1436*(degR-db)+77086*nLow)
      (p2:2217205760-2896*zDen+6557*degY+8917*nThree+7034*nOne≤2487*(degK-4*db-2*dt)+2445*(degU-db-dt)+85*(degR-db)+16286*nLow+35*back)
      (p3:29575329792-38836*zDen+87397*degY+118864*nThree+106536*nOne≤33120*(degK-4*db-2*dt)+32684*(degU-db-dt)+1012*(degR-db)+195288*nLow+500*back)
      (sphere:1691871257456640+3351955122*degY+739313600*degR+7661686128*db+4162755064*dt+2655295904*δ≤2236817112*zDen+1455298364*degK+2579806272*degU+8*nThree+4000022048*nLow+4000000000*nOne+165955992*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c15m0 (b0:4*zDen+2048≤ degY) (b1:degY=2048) (b2:zDen=0) (b3:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:14726491664+5954*zDen+43867*degY+98800*nThree+64714*nOne≤10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+100812*nLow)
      (p1:14726520166+5954*zDen+43867*degY+59520*nThree+25622*nOne≤10872*(degK-4*db-2*dt)+27674*(degU-db-dt)+13412*(degR-db)+77070*nLow)
      (p2:29562208620+10456*zDen+87319*degY+118896*nThree+93780*nOne≤20738*(degK-4*db-2*dt)+57448*(degU-db-dt)+25984*(degR-db)+217152*nLow+468*back)
      (p3:29585285888+10412*zDen+87297*degY+118864*nThree+106568*nOne≤20654*(degK-4*db-2*dt)+57560*(degU-db-dt)+25924*(degR-db)+195264*nLow+500*back)
      (sphere:1301160969562112+3367692556*degY+4000014080*db+1186651328*dt+2593324784*δ+1966523876*nThree≤105659540*zDen+2200*degK+4000004400*degU+880*degR+4000022048*nLow+351669684*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c15m1 (b0:4*zDen+2048≤ degY) (b1:degY=2048) (b2:zDen=0) (b3:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:14726491664-18238*zDen+43867*degY+98800*nThree+64714*nOne≤16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+100812*nLow)
      (p1:14726520166-18238*zDen+43867*degY+59520*nThree+25622*nOne≤16920*(degK-4*db-2*dt)+15578*(degU-db-dt)+1316*(degR-db)+77070*nLow)
      (p2:29562208620-39752*zDen+87319*degY+118896*nThree+93780*nOne≤33290*(degK-4*db-2*dt)+32344*(degU-db-dt)+880*(degR-db)+217152*nLow+468*back)
      (p3:29585285888-39892*zDen+87297*degY+118864*nThree+106568*nOne≤33230*(degK-4*db-2*dt)+32408*(degU-db-dt)+772*(degR-db)+195264*nLow+500*back)
      (sphere:1301160969562112+3367692556*degY+1357213184*degR+4000014080*db+1186651328*dt+2593324784*δ+1966523876*nThree≤2820087668*zDen+678609232*degK+2642790336*degU+4000022048*nLow+351669684*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c16m0 (b0:4*zDen+1024≤ degY) (b1:3072≤ degY) (b2:8*zDen+2*degK-4*degU-4*degR≤0)
      (p0:29304926208+11792*zDen+87775*degY+197600*nThree+129428*nOne≤21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+201712*nLow)
      (p1:88135000064+35852*zDen+263339*degY+356608*nThree+303408*nOne≤65122*(degK-4*db-2*dt)+166224*(degU-db-dt)+80244*(degR-db)+662536*nLow)
      (p2:29304926208+11792*zDen+87775*degY+118976*nThree-39336*nOne≤21714*(degK-4*db-2*dt)+55496*(degU-db-dt)+26708*(degR-db)+70196*nLow)
      (p3:29493737472+10592*zDen+87385*degY+118896*nThree+93788*nOne≤20718*(degK-4*db-2*dt)+57432*(degU-db-dt)+25884*(degR-db)+217104*nLow+468*back)
      (p4:29512615936+10540*zDen+87363*degY+118892*nThree+56456*nOne≤20650*(degK-4*db-2*dt)+57520*(degU-db-dt)+25832*(degR-db)+179420*nLow+496*back)
      (sphere:1223347416381440+509548168*zDen+3558938805*degY+5833009424*db+3133205536*dt+1733606544*δ+3999999992*nThree+2167004656*nOne≤585642682*degK+2828723436*degU+661715260*degR+4000022048*nLow+108350408*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree
  | c16m1 (b0:4*zDen+1024≤ degY) (b1:3072≤ degY) (b2:0≤8*zDen+2*degK-4*degU-4*degR)
      (p0:29304926208-36688*zDen+87775*degY+197600*nThree+129428*nOne≤33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+201712*nLow)
      (p1:88135000064-109300*zDen+263339*degY+356608*nThree+303408*nOne≤101410*(degK-4*db-2*dt)+93648*(degU-db-dt)+7668*(degR-db)+662536*nLow)
      (p2:29304926208-36688*zDen+87775*degY+118976*nThree-39336*nOne≤33834*(degK-4*db-2*dt)+31256*(degU-db-dt)+2468*(degR-db)+70196*nLow)
      (p3:29493737472-39520*zDen+87385*degY+118896*nThree+93788*nOne≤33246*(degK-4*db-2*dt)+32376*(degU-db-dt)+828*(degR-db)+217104*nLow+468*back)
      (p4:29512615936-39668*zDen+87363*degY+118892*nThree+56456*nOne≤33202*(degK-4*db-2*dt)+32416*(degU-db-dt)+728*(degR-db)+179420*nLow+496*back)
      (sphere:1223347416381440+3558938805*degY+260808788*degR+5833009424*db+3133205536*dt+1733606544*δ+3999999992*nThree+2167004656*nOne≤1335499928*zDen+1046904706*degK+1906199388*degU+4000022048*nLow+108350408*back):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree

  | pe (w:PERows49 db dt back degR zDen degK degU degY nLow nOne nThree):GrowsMove49 db dt back δ degR zDen degK degU degY nLow nOne nThree

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R
