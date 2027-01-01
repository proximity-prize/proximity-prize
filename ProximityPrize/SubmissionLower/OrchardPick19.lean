import ProximityPrize.SubmissionLower.SharpGroupB19
import ProximityPrize.SubmissionLower.MeanAll19
import ProximityPrize.SubmissionLower.OrchardSingle19
import ProximityPrize.SubmissionLower.BoostAll19
import ProximityPrize.SubmissionLower.OrchardFew19
import ProximityPrize.SubmissionLower.DuoTail04x19
import ProximityPrize.SubmissionLower.OrchardAdvance19
set_option autoImplicit false
set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard.Sharp19
open Layers Contact Tests
theorem row_3:Interval 3 0 49:=
 verify (xs:=[
  .skip,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .direct [⟨462,288,476,11,2184921,2188618566⟩,⟨452,288,482,11,2445955,2259120182⟩,⟨401,279,439,9,2959938,1925773339⟩,⟨402,289,444,8,3387434,2339486530⟩],
  .direct [⟨390,254,416,9,2609482,1369448374⟩,⟨248,170,268,5,3230221,283496139⟩,⟨377,263,410,7,3565720,1718852465⟩],
  .direct [⟨328,217,351,7,2906682,757140540⟩,⟨231,161,247,4,3744006,240914035⟩],
  .direct [⟨255,168,271,5,3148509,285508797⟩,⟨293,208,319,5,3922292,694836118⟩],
  .direct [⟨256,173,281,5,3441622,334920137⟩,⟨359,251,368,5,4100578,1541618138⟩],
  .direct [⟨362,250,401,7,3582010,1465136608⟩,⟨325,228,350,5,4278864,1087339257⟩],
  .direct [⟨276,195,310,5,3967510,563931520⟩,⟨334,237,362,5,4457150,1295175455⟩],
  .direct [⟨290,206,325,5,4181185,720340739⟩,⟨346,247,377,5,4635436,1579683055⟩],
  .direct [⟨354,251,405,6,4496035,1713114105⟩,⟨370,263,403,5,4813722,2162722368⟩],
  .direct [⟨285,190,295,4,4280835,556519902⟩,⟨308,217,333,4,4992008,1022153231⟩],
  .direct [⟨327,233,370,5,4899673,1327948509⟩,⟨324,233,353,4,5170294,1396138972⟩],
  .direct [⟨338,245,386,5,5184195,1660377717⟩,⟨344,249,374,4,5348580,1886222513⟩],
  .direct [⟨346,258,399,5,5412131,2037840551⟩,⟨354,257,387,4,5526866,2214718283⟩],
  .direct [⟨234,170,263,3,5705152,403159342⟩],
  .direct [⟨309,221,351,4,5883438,1228464514⟩],
  .direct [⟨248,181,279,3,6061724,542043136⟩],
  .direct [⟨197,130,207,2,6240010,160047321⟩],
  .direct [⟨335,247,382,4,6418296,1976188738⟩],
  .direct [⟨341,253,391,4,6596582,2219705648⟩],
  .direct [⟨217,143,221,2,6457580,235901063⟩,⟨332,235,357,3,6774868,1850227540⟩],
  .direct [⟨284,206,319,3,6953154,1030898974⟩],
  .direct [⟨228,155,238,2,7131440,343119717⟩],
  .direct [⟨295,210,333,3,7309726,1203753763⟩],
  .direct [⟨222,152,242,2,7488012,343211405⟩],
  .direct [⟨346,241,367,3,7666298,2118459334⟩],
  .direct [⟨247,171,260,2,7844584,540870970⟩],
  .direct [⟨261,181,270,2,8022870,679542612⟩],
  .direct [⟨270,183,277,2,8201156,743862597⟩],
  .direct [⟨254,177,271,2,8379442,653174531⟩],
  .direct [⟨255,170,276,2,8557728,622430170⟩],
  .direct [⟨257,176,279,2,8736014,695098658⟩],
  .direct [⟨290,195,299,2,8914300,1049287112⟩],
  .direct [⟨359,238,388,3,8357301,2388035522⟩,⟨312,213,327,2,9092586,1616471580⟩]]) (by decide+kernel)
theorem row_4:Interval 4 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .direct [⟨559,342,573,11,2597522,5449651015⟩,⟨475,299,496,9,2975414,3246762213⟩,⟨410,277,436,7,3628556,2369002611⟩,⟨323,226,344,5,4100578,1053981419⟩],
  .direct [⟨377,237,392,7,2986858,1285898768⟩,⟨301,200,319,5,3694902,665235692⟩,⟨333,238,361,5,4278864,1337532306⟩],
  .direct [⟨390,255,415,7,3373429,1748073571⟩,⟨207,143,223,3,4457150,182424156⟩],
  .direct [⟨349,229,374,6,3621161,1184385748⟩,⟨335,240,370,5,4635436,1454701672⟩],
  .direct [⟨254,162,265,4,3688711,307023578⟩,⟨228,158,243,3,4813722,284510757⟩],
  .direct [⟨316,214,345,5,4192201,949732444⟩,⟨311,221,335,4,4992008,1111982431⟩],
  .direct [⟨213,136,221,3,4118490,161016647⟩,⟨331,231,350,4,5170294,1377662227⟩],
  .direct [⟨282,193,307,4,4706253,660616950⟩,⟨331,232,354,4,5348580,1432762392⟩],
  .direct [⟨296,204,322,4,4978152,845073290⟩,⟨350,248,374,4,5526866,1919482536⟩],
  .direct [⟨364,259,407,5,5239790,2227305061⟩,⟨359,256,387,4,5705152,2251836567⟩],
  .direct [⟨304,217,341,4,5481967,1127194084⟩,⟨371,264,401,4,5883438,2646737010⟩],
  .direct [⟨260,171,270,3,5245108,448905724⟩,⟨367,256,392,4,6061724,2334638243⟩],
  .direct [⟨320,216,350,4,5483478,1194283092⟩,⟨375,263,404,4,6240010,2682339348⟩],
  .direct [⟨264,184,293,3,6234097,653143147⟩,⟨329,235,352,3,6418296,1814212986⟩],
  .direct [⟨194,127,203,2,5881373,148412352⟩,⟨319,222,338,3,6596582,1439401381⟩],
  .direct [⟨355,261,402,4,6656702,2618014331⟩,⟨344,247,371,3,6774868,2328469024⟩],
  .direct [⟨356,237,393,4,6319434,1984322309⟩,⟨335,234,357,3,6953154,1869401111⟩],
  .direct [⟨215,147,233,2,7131440,293454908⟩],
  .direct [⟨231,152,243,2,7309726,352177885⟩],
  .direct [⟨311,217,346,3,7488012,1458506067⟩],
  .direct [⟨313,230,353,3,7666298,1758954293⟩],
  .direct [⟨248,168,261,2,7844584,532497512⟩],
  .direct [⟨254,162,266,2,8022870,513636063⟩],
  .direct [⟨338,244,378,3,8201156,2402238786⟩],
  .direct [⟨339,243,383,3,8379442,2463350674⟩],
  .direct [⟨254,172,277,2,8557728,656223056⟩],
  .direct [⟨381,258,411,3,8736014,3378773388⟩],
  .direct [⟨361,257,407,3,8914300,3278493561⟩],
  .direct [⟨284,190,300,2,9092586,1011410000⟩],
  .direct [⟨288,192,305,2,9270872,1081240198⟩]]) (by decide+kernel)
theorem row_5:Interval 5 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .tiny,
  .tiny,
  .tiny,
  .tiny,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .direct [⟨601,360,612,10,2996074,8133816317⟩,⟨439,271,451,7,3331008,2584251703⟩,⟨346,223,360,5,3989814,1199823533⟩,⟨394,269,414,5,4813722,2589625339⟩],
  .direct [⟨386,234,396,6,3403040,1500790458⟩,⟨283,185,298,4,4215969,574668898⟩,⟨317,223,341,4,4992008,1219529863⟩],
  .direct [⟨338,209,348,5,3676517,958046524⟩,⟨319,209,330,4,4657867,976199166⟩,⟨339,240,360,4,5170294,1654187328⟩],
  .direct [⟨352,222,368,5,4082795,1261134918⟩,⟨333,230,356,4,5348580,1463241659⟩],
  .direct [⟨416,265,440,6,4145529,2584132206⟩,⟨262,180,279,3,5526866,558427472⟩],
  .direct [⟨368,237,388,5,4415160,1670399889⟩,⟨349,245,376,4,5705152,1941301274⟩],
  .direct [⟨179,110,179,2,4589251,79979539⟩,⟨384,259,402,4,5883438,2616579165⟩],
  .direct [⟨389,265,425,5,5210057,2702772118⟩,⟨302,211,320,3,6061724,1134843627⟩],
  .direct [⟨257,166,269,3,5105832,428267820⟩,⟨229,152,233,2,6240010,321144552⟩],
  .direct [⟨266,172,278,3,5306148,504266871⟩,⟨318,222,335,3,6418296,1434485974⟩],
  .direct [⟨347,231,371,4,5553080,1658812208⟩,⟨356,243,363,3,6596582,2169373778⟩],
  .direct [⟨358,239,382,4,5729063,1930264207⟩,⟨335,231,354,3,6774868,1809337526⟩],
  .direct [⟨360,240,385,4,5783367,1990549272⟩,⟨337,234,358,3,6953154,1918807759⟩],
  .direct [⟨295,198,314,3,6274658,945594931⟩,⟨346,240,365,3,7131440,2138625170⟩],
  .direct [⟨383,261,415,4,6427333,2914528509⟩,⟨355,246,374,3,7309726,2409588834⟩],
  .direct [⟨232,150,237,2,6691539,327810512⟩,⟨361,252,383,3,7488012,2705944081⟩],
  .direct [⟨313,213,337,3,6886332,1338557536⟩,⟨375,262,397,3,7666298,3243974260⟩],
  .direct [⟨324,221,348,3,7129486,1579888714⟩,⟨379,263,404,3,7844584,3422190874⟩],
  .direct [⟨332,221,355,3,7264084,1661882721⟩,⟨386,262,411,3,8022870,3546341318⟩],
  .direct [⟨333,238,377,3,8201156,2293875461⟩],
  .direct [⟨268,183,281,2,8379442,795888194⟩],
  .direct [⟨266,177,283,2,8557728,750921945⟩],
  .direct [⟨260,183,285,2,8736014,827301086⟩],
  .direct [⟨287,191,299,2,8914300,1029363820⟩],
  .direct [⟨277,186,298,2,9092586,961409127⟩],
  .direct [⟨293,192,308,2,9270872,1124214518⟩],
  .direct [⟨284,201,309,2,9449158,1263467854⟩]]) (by decide+kernel)
theorem row_6:Interval 6 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .direct [⟨627,370,634,9,3372124,10639416229⟩,⟨639,387,656,9,3743624,12783460192⟩,⟨594,389,631,8,4497581,12691279763⟩,⟨207,137,210,2,5526866,198840984⟩],
  .direct [⟨441,265,451,6,3827541,2858530709⟩,⟨326,212,340,4,4716502,1124272604⟩,⟨373,258,395,4,5705152,2534653912⟩],
  .direct [⟨317,194,322,4,4099865,808613170⟩,⟨274,180,284,3,5295254,602249625⟩,⟨385,267,408,4,5883438,2974508931⟩],
  .direct [⟨326,200,335,4,4432981,955749805⟩,⟨215,141,220,2,6061724,239062079⟩],
  .direct [⟨402,259,428,5,4894721,2700383994⟩,⟨325,214,334,3,6240010,1339287105⟩],
  .direct [⟨340,214,354,4,4871219,1277711667⟩,⟨326,217,337,3,6418296,1414246541⟩],
  .direct [⟨356,224,369,4,5107912,1570542932⟩,⟨316,216,336,3,6596582,1387610539⟩],
  .direct [⟨284,179,293,3,5368503,647761180⟩,⟨339,228,351,3,6774868,1756137663⟩],
  .direct [⟨288,191,308,3,6003137,849509317⟩,⟨348,238,362,3,6953154,2093758201⟩],
  .direct [⟨373,245,397,4,5809360,2314226686⟩,⟨261,174,266,2,7131440,623951311⟩],
  .direct [⟨385,253,409,4,6008755,2683112481⟩,⟨360,245,380,3,7309726,2530725620⟩],
  .direct [⟨229,149,239,2,6745108,336368138⟩,⟨378,264,397,3,7488012,3355455663⟩],
  .direct [⟨318,206,334,3,6463631,1239537376⟩,⟨275,185,284,2,7666298,847747963⟩],
  .direct [⟨347,223,355,3,6703284,1729550274⟩,⟨377,259,395,3,7844584,3179010344⟩],
  .direct [⟨334,221,353,3,6959559,1673054450⟩,⟨383,264,404,3,8022870,3517300032⟩],
  .direct [⟨341,227,361,3,7155413,1882930637⟩,⟨390,264,413,3,8201156,3720961477⟩],
  .direct [⟨282,173,277,2,7414786,686767301⟩,⟨394,264,420,3,8379442,3884859178⟩],
  .direct [⟨255,170,269,2,7804725,614140037⟩,⟨310,213,321,2,8557728,1601559992⟩],
  .direct [⟨269,176,278,2,7971589,722012716⟩,⟨317,217,328,2,8736014,1766800162⟩],
  .direct [⟨272,180,284,2,8256295,802656369⟩,⟨324,223,336,2,8914300,2000792903⟩],
  .direct [⟨275,184,288,2,8396948,875317098⟩,⟨329,226,341,2,9092586,2143645488⟩],
  .direct [⟨284,194,306,2,9270872,1150135445⟩],
  .direct [⟨392,257,407,3,7968622,3399334205⟩,⟨323,217,331,2,9449158,1815173746⟩],
  .direct [⟨296,191,307,2,8976798,1121292135⟩,⟨348,240,362,2,9627444,2870337959⟩]]) (by decide+kernel)
end Aster71.Orchard.Sharp19
end
end
section
set_option autoImplicit false
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard.Sharp19
open Layers Contact Tests
theorem row_10:Interval 10 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .skip,
  .skip,
  .mean [⟨7649,2926,5672,0,2089045,61336837121700,2992594518688,true⟩,⟨7377,3872,5472,0,2496004,82943487349475,5861797999627,false⟩],
  .mean [⟨7648,2919,5671,0,2089257,61103504112290,2972041589055,true⟩,⟨7428,3673,5509,0,2674290,78406613813852,5194874213055,false⟩],
  .mean [⟨7637,2911,5663,0,2089500,60648554973381,2944040335133,true⟩,⟨7532,3503,5586,0,2852576,76083063049504,4701233517838,false⟩],
  .mean [⟨7644,2882,5668,0,2088113,59921835158749,2868536180208,true⟩,⟨7619,3302,5650,0,3030862,72132767585227,4100506586070,false⟩],
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .direct [⟨767,412,762,7,4998739,29070790454⟩,⟨484,278,480,4,5777223,5488696037⟩,⟨400,256,412,3,7508017,3718551087⟩,⟨571,398,597,4,8201156,20914856243⟩],
  .direct [⟨582,306,571,5,5083158,9123429563⟩,⟨484,284,483,4,5915170,5843310836⟩,⟨403,264,417,3,7679775,4103881514⟩,⟨455,315,472,3,8379442,8310868582⟩],
  .direct [⟨478,265,474,4,5556779,4798187139⟩,⟨398,245,404,3,7070402,3221825395⟩,⟨336,221,337,2,8557728,2087800332⟩],
  .direct [⟨383,216,376,3,5820823,2044904004⟩,⟨414,254,414,3,7104378,3715241291⟩,⟨340,222,341,2,8736014,2174686130⟩],
  .direct [⟨385,229,386,3,6374966,2482834352⟩,⟨314,205,321,2,8705615,1559858020⟩,⟨360,250,370,2,8914300,3485899785⟩],
  .direct [⟨394,231,395,3,6574442,2682706090⟩,⟨334,212,337,2,9092586,1905081724⟩],
  .direct [⟨297,170,291,2,6961933,807660030⟩,⟨333,219,341,2,9270872,2109230412⟩],
  .direct [⟨397,246,408,3,7171645,3346300590⟩,⟨360,231,359,2,9449158,2716981138⟩],
  .direct [⟨413,254,420,3,7363056,3864574760⟩,⟨356,232,360,2,9627444,2760993992⟩],
  .direct [⟨415,256,425,3,7545092,4053950543⟩,⟨356,235,363,2,9805730,2902129011⟩],
  .direct [⟨309,187,310,2,7903778,1171774754⟩,⟨227,144,220,1,9984016,408692068⟩],
  .direct [⟨195,115,186,1,8144959,161795562⟩,⟨399,258,395,2,10162302,4458337604⟩],
  .direct [⟨316,195,321,2,8410316,1405838873⟩,⟨378,254,387,2,10340588,4074735813⟩]]) (by decide+kernel)
theorem row_11:Interval 11 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .skip,
  .skip,
  .mean [⟨7648,2861,5671,0,2099094,65278409250883,2813838966926,true⟩,⟨7426,3753,5508,0,2674290,88759191482869,5477423317725,false⟩],
  .mean [⟨7648,2843,5671,0,2098678,64690238800943,2765704662010,true⟩,⟨7498,3587,5561,0,2852576,85446595699670,4958160830141,false⟩],
  .mean [⟨7645,2852,5669,0,2099895,64931774190355,2787460487903,true⟩,⟨7571,3421,5615,0,3030862,82015547852738,4452937360059,false⟩],
  .mean [⟨7645,2841,5669,0,2099720,64575138191180,2757915264784,true⟩,⟨7642,3235,5667,0,3209148,77656715849339,3899217656072,false⟩],
  .mean [⟨7641,2848,5666,0,2100603,64723096689496,2773730172097,true⟩,⟨7644,3023,5668,0,2108675,70617758756161,3251277807123,true⟩,⟨7645,3031,5669,0,3387434,70872512800905,3280986799259,false⟩],
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .direct [⟨631,333,616,5,5437534,13626679727⟩,⟨414,231,402,3,6065878,2866453797⟩,⟨327,194,319,2,7776182,1386053473⟩,⟨479,326,491,3,8914300,10105107348⟩],
  .direct [⟨519,272,506,4,5535308,6143200840⟩,⟨410,244,408,3,6621746,3351732315⟩,⟨342,218,341,2,8896090,2121971578⟩,⟨372,259,382,2,9092586,4145913933⟩],
  .direct [⟨408,228,399,3,6029513,2736794594⟩,⟨316,191,313,2,7745816,1276693583⟩,⟨351,231,351,2,9270872,2598372692⟩],
  .direct [⟨416,239,413,3,6625608,3307301299⟩,⟨341,211,341,2,8888924,1975569129⟩,⟨375,258,384,2,9449158,4172652964⟩],
  .direct [⟨426,245,423,3,6869893,3709226735⟩,⟨343,216,341,2,8802182,2083048992⟩,⟨377,258,384,2,9627444,4178412064⟩],
  .direct [⟨426,250,427,3,7089430,3971887995⟩,⟨350,219,347,2,8955411,2246622086⟩,⟨380,258,387,2,9805730,4264939784⟩],
  .direct [⟨429,262,435,3,7453387,4615075720⟩,⟨360,237,368,2,9984016,3103757795⟩],
  .direct [⟨427,261,440,3,7712738,4712473083⟩,⟨383,248,384,2,10162302,3837327661⟩],
  .direct [⟨340,193,330,2,7900800,1498014690⟩,⟨233,145,224,1,10340588,439635789⟩],
  .direct [⟨327,195,326,2,8123156,1487007509⟩,⟨383,252,389,2,10518874,4110391810⟩]]) (by decide+kernel)
theorem row_12:Interval 12 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .skip,
  .skip,
  .mean [⟨7649,2809,5672,0,2110142,69363011513791,2675889085613,true⟩,⟨6925,3400,5137,0,2852576,70308090228668,3849033170153,false⟩],
  .mean [⟨7648,2810,5671,0,2111033,69370621188636,2677245996548,true⟩,⟨7131,3324,5289,0,3030862,73517410505199,3792767156178,false⟩],
  .mean [⟨7647,2808,5670,0,2111610,69271613521257,2670874263471,true⟩,⟨7346,3246,5448,0,3209148,76819432766378,3720992079254,false⟩],
  .mean [⟨7644,2811,5668,0,2112429,69320683675891,2676755592130,true⟩,⟨7581,3161,5622,0,3387434,80290447493964,3625804064350,false⟩],
  .mean [⟨7645,2819,5669,0,2113319,69642944387280,2697407817491,true⟩,⟨7645,2988,5669,0,3565720,75725061128892,3157503581435,false⟩],
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .direct [⟨559,293,543,4,5912523,8832462822⟩,⟨445,254,436,3,6782958,4421831506⟩,⟨352,217,345,2,8522434,2202481006⟩,⟨378,252,381,2,9627444,3938388314⟩],
  .direct [⟨441,240,426,3,6179118,3690726481⟩,⟨335,191,322,2,7291946,1399279646⟩,⟨391,239,384,2,9805730,3583247930⟩],
  .direct [⟨440,251,434,3,6766012,4263347213⟩,⟨352,218,350,2,8879878,2307638528⟩,⟨388,262,393,2,9984016,4651247853⟩],
  .direct [⟨450,254,442,3,6883124,4582292075⟩,⟨356,215,349,2,8602168,2224919974⟩,⟨382,253,384,2,10162302,4061649853⟩],
  .direct [⟨327,186,316,2,7041101,1261135184⟩,⟨359,223,354,2,8869451,2501176599⟩,⟨393,262,395,2,10340588,4721511865⟩],
  .direct [⟨334,190,328,2,7692746,1450904408⟩,⟨399,251,398,2,10518874,4379121505⟩],
  .direct [⟨336,194,331,2,7845884,1554864267⟩,⟨250,153,237,1,10697160,579358270⟩]]) (by decide+kernel)
end Aster71.Orchard.Sharp19
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard.Sharp19
open Layers Contact Tests
theorem row_13:Interval 13 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .mean [⟨6257,2341,4640,0,2607603,34555398082972,1256447413634,true⟩,⟨5423,2792,4024,0,3209148,30645389613896,1626451627809,false⟩],
  .mean [⟨6324,2346,4690,0,2607012,35626615757021,1281197312286,true⟩,⟨5563,2740,4127,0,3387434,31883840369813,1612069866030,false⟩],
  .mean [⟨6327,2379,4692,0,2611445,36394379021348,1330837743425,true⟩,⟨5713,2686,4238,0,3565720,33229579411745,1593521402318,false⟩],
  .mean [⟨6376,2386,4728,0,2611568,37273202988820,1354583735912,true⟩,⟨5881,2624,4362,0,3744006,34665114331811,1563617808758,false⟩],
  .mean [⟨6381,2410,4732,0,2614380,37900428964833,1392813544994,true⟩,⟨6053,2560,4489,0,3922292,36067280353651,1525676361997,false⟩],
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .direct [⟨603,301,584,4,6186532,11507719655⟩,⟨480,269,470,3,7293019,6181693238⟩,⟨382,230,372,2,9072535,3083325877⟩,⟨403,270,406,2,10340588,5477558286⟩],
  .direct [⟨471,254,460,3,6873009,5173526212⟩,⟨370,217,358,2,8427607,2463048217⟩,⟨251,158,241,1,10518874,655153044⟩],
  .direct [⟨481,257,464,3,6742757,5425640949⟩,⟨356,214,347,2,8142040,2208457191⟩,⟨400,263,405,2,10697160,5137192318⟩],
  .direct [⟨479,258,471,3,7202717,5681269149⟩,⟨374,236,374,2,9539294,3307288529⟩,⟨413,264,418,2,10875446,5618630188⟩]]) (by decide+kernel)
theorem row_14:Interval 14 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .mean [⟨5096,1882,3779,0,2614514,16059658619904,531669068470,true⟩,⟨4459,2231,3309,0,3387434,14485281451068,690342184712,false⟩],
  .mean [⟨5131,1898,3805,0,2616890,16545570765667,548709383877,true⟩,⟨4570,2194,3391,0,3565720,15085026846144,686212916760,false⟩],
  .mean [⟨5166,1910,3831,0,2618564,16991049810556,562952703974,true⟩,⟨4687,2152,3477,0,3744006,15673671264214,677163685323,false⟩],
  .mean [⟨5193,1923,3851,0,2620501,17389561039432,577112458890,true⟩,⟨4814,2108,3571,0,3922292,16319632102450,666451701720,false⟩],
  .mean [⟨5213,1936,3866,0,2622491,17736581128816,590535272069,true⟩,⟨4951,2060,3672,0,4100578,16981564549596,651913535736,false⟩],
  .mean [⟨5232,1945,3880,0,2623884,18023274240009,600631256862,true⟩,⟨5094,2008,3778,0,2637216,17644105602383,629865284621,true⟩,⟨5082,2010,3769,0,4278864,17542049069880,631465729649,false⟩],
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .direct [⟨506,255,488,3,6875840,6178741855⟩,⟨387,223,368,2,8144767,2852253515⟩,⟨427,261,418,2,10503857,5564813382⟩,⟨281,184,273,1,11053732,1278193632⟩]]) (by decide+kernel)
theorem row_15:Interval 15 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .mean [⟨4295,1568,3185,0,2628324,8533343117031,258523056673,true⟩,⟨3991,1720,2961,0,4100578,8074383477615,300766090047,false⟩],
  .mean [⟨4311,1580,3197,0,2631067,8712169203622,265127502485,true⟩,⟨4100,1682,3041,0,4278864,8382097051642,294062848968,false⟩],
  .mean [⟨4328,1589,3210,0,2633032,8876478582377,270570129888,true⟩,⟨4208,1642,3121,0,4457150,8659688952186,285275065325,false⟩],
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip]) (by decide+kernel)
theorem row_16:Interval 16 0 49:=
 verify (xs:=[
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .mean [⟨3600,1346,2670,0,3129611,4649722912264,135168807092,true⟩,⟨3441,1367,2984,24,3196186,6619693170387,0,false⟩,⟨3481,1399,2582,0,4992008,4510050471265,143620537058,false⟩],
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip,
  .skip]) (by decide+kernel)
theorem row_17:Interval 17 0 49:=by
 intro b _ _ _ hs
 simp[selected,flags] at hs
end Aster71.Orchard.Sharp19
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard.Sharp19
open Layers Contact Tests
open Harvest
private theorem area_9:Harvest.Ready 9 3:=by
 refine naV6 (u:=9) ?_
 intro z hz
 have hl:z≤2:=by omega
 interval_cases z
 · exact Pack19.nc5u
 · exact Pack19.nc5v
 · exact Pack19.nc5w
private theorem area_10:Harvest.Ready 10 4:=by
 refine naV6 (u:=10) ?_
 intro z hz
 have hl:z≤3:=by omega
 interval_cases z
 · exact Pack19.nc4X
 · exact Pack19.nc4Y
 · exact Pack19.nc4Z
 · exact Pack19.nc40
private theorem area_11:Harvest.Ready 11 4:=by
 refine naV6 (u:=11) ?_
 intro z hz
 have hl:z≤3:=by omega
 interval_cases z
 · exact Pack19.nc41
 · exact Pack19.nc42
 · exact Pack19.nc43
 · exact Pack19.nc44
private theorem area_12:Harvest.Ready 12 4:=by
 refine naV6 (u:=12) ?_
 intro z hz
 have hl:z≤3:=by omega
 interval_cases z
 · exact Pack19.nc45
 · exact Pack19.nc46
 · exact Pack19.nc47
 · exact Pack19.nc48
private theorem area_13:Harvest.Ready 13 5:=by
 refine naV6 (u:=13) ?_
 intro z hz
 have hl:z≤4:=by omega
 interval_cases z
 · exact Pack19.nc49
 · exact Pack19.nc5a
 · exact Pack19.nc5b
 · exact Pack19.nc5c
 · exact Pack19.nc5d
private theorem area_14:Harvest.Ready 14 5:=by
 refine naV6 (u:=14) ?_
 intro z hz
 have hl:z≤4:=by omega
 interval_cases z
 · exact Pack19.nc5e
 · exact Pack19.nc5f
 · exact Pack19.nc5g
 · exact Pack19.nc5h
 · exact Pack19.nc5i
private theorem area_15:Harvest.Ready 15 5:=by
 refine naV6 (u:=15) ?_
 intro z hz
 have hl:z≤4:=by omega
 interval_cases z
 · exact Pack19.nc5j
 · exact Pack19.nc5k
 · exact Pack19.nc5l
 · exact Pack19.nc5m
 · exact Pack19.nc5n
private theorem area_16:Harvest.Ready 16 6:=by
 refine naV6 (u:=16) ?_
 intro z hz
 have hl:z≤5:=by omega
 interval_cases z
 · exact Pack19.nc5o
 · exact Pack19.nc5p
 · exact Pack19.nc5q
 · exact Pack19.nc5r
 · exact Pack19.nc5s
 · exact Pack19.nc5t
theorem ready{u:ℕ}:Ready u:=by
 intro h₁ h₂
 interval_cases u
 · exact area_9
 · exact area_10
 · exact area_11
 · exact area_12
 · exact area_13
 · exact area_14
 · exact area_15
 · exact area_16
theorem full{u:ℕ}(h₁:3≤u)(h₂:u≤17):Interval u 0 49:=by
 interval_cases u
 · exact row_3
 · exact row_4
 · exact row_5
 · exact row_6
 · exact row_7
 · exact row_8
 · exact row_9
 · exact row_10
 · exact row_11
 · exact row_12
 · exact row_13
 · exact row_14
 · exact row_15
 · exact row_16
 · exact row_17
end Aster71.Orchard.Sharp19
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard.Sharp19
open Layers Contact Tests
def auditAt(u b:ℕ):Bool:=
 if 3≤u∧u≤3*b then
  selected b u ||
  decide (nag0 b u≤na1E b u) ||
  decide (Stable19.cost b u≤na1E b u+1) ||
  BoxAll19.check b u (na1E b u) ||
  Claim19.named.any (fun x=>decide (x.1=b∧x.2.1=u∧x.2.2≤na1E b u)) ||
  na2b.any (fun x=>decide (x.1=b∧x.2.1=u∧x.2.2.1≤na1E b u))
 else true
theorem complete:Tests.check (fun u=>Tests.check (auditAt u) 49) 18:=by
 decide+kernel
end Aster71.Orchard.Sharp19
namespace Aster71.Orchard
open Layers Contact Tests
theorem nBt4{b u:ℕ}(h:3≤u∧u≤3*b∧b≤48∧u≤17)
  (hn:¬ nai8 b u):∃q≤na1E b u,Narrow b u q:=by
 have hu:=Tests.checked Sharp19.complete (i:=u) (by omega)
 have hs:=Tests.checked hu (i:=b) (by omega)
 rw[Sharp19.auditAt,if_pos (And.intro h.1 h.2.1)] at hs
 simp only[Bool.or_eq_true,decide_eq_true_eq] at hs
 have h₀:3≤u∧u≤3*b∧b≤130∧u≤37:=by omega
 rcases hs with ((((hs|hs)|hs)|hs)|hs)|hs
 · exact⟨_,le_rfl,Or.inl (Sharp19.full h.1 h.2.2.2 (Nat.zero_le b) (by omega) Sharp19.ready hs)⟩
 · obtain⟨q,hq,hc⟩:=ncI0 ncR7 h₀ hn
   exact⟨q,hq.trans hs,hc⟩
 · obtain⟨q,hq,hc⟩:=Stable19.canPay Stable19.ready h₀ hn
   exact⟨q,by omega,hc⟩
 · exact⟨_,le_rfl,Or.inr (BoxAll19.bound hs)⟩
 · obtain⟨x,hx,he⟩:=List.any_eq_true.mp hs
   obtain⟨rfl,rfl,hl⟩:=of_decide_eq_true he
   exact⟨_,hl,Or.inr (Claim19.proved x hx)⟩
 obtain⟨⟨b',u',q,j⟩,hx,he⟩:=List.any_eq_true.mp hs
 obtain⟨rfl,rfl,hl⟩:=of_decide_eq_true he
 exact⟨q,hl,Or.inr (nd53 hx)⟩
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests Raw
variable{wide:Bool}{base:MidConcrete k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:Form k}{W:Finset (Form k)}
open Swell
local notation "jets" => fieldJet E ρ f
variable{env:MidConcrete k f (fieldJet E ρ f)}
  [CharP k primeK][IsAlgClosed k]
  {a₁ u₁ n₁ r₁ r₂:ℕ}{G₀:Form k}
namespace Live
variable(p:Live E ρ f F₀ env I wide)
include p
end Live
end Aster71.Orchard
end
end
section
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 48000
set_option maxHeartbeats 48000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Layers Contact Tests
/-- Seventeen bits per total degree, with entries off the table equal to zero. -/
def not0:ℕ→ℕ
 | 3=>90458640540256718175216959218424634401610554548502550824335236048997975119392470460721470234666236645222617696872610802160234822939443243493787088769730656205122614755531276050214407510826238115169565801320212949046780483241189260638425634312159232
 | 4=>398105413375141328768176392272141312023029490159906122554981671766145893583982295522801169712894012342560440963645351873576452455158830047779678851288934458138745770098185205606804305725240514153498374220172128242857929401434359350140175394591997952
 | 5=>877055504076635733325276354714673327255869572254789277275178892368139576656318699573007740111129528745409632643983408258765908323400298708160784848344260769292036660260692541178116950057300993096017031979498146758657180403215318278921114643171639296
 | 6=>1528182909300577103519450571062604132458128376652644020083903121717210634130879962150986385048938940207051945210112560405066059937832189676772298488174505868712204493828558841552554874510752359903111015743425110506205817239521458560861045886799577088
 | 7=>2354109619014400642089244182492862186766285067833395271094484342308491575572881590657492400066971624622015852535433161437055878449268629064495017421097738697135694907153915461107352106127689502482671815502982279968159600393538944290172117236423065600
 | 8=>3356146628201823950889093144045809787243715756470644190366787111463547272431432857820356380849906290312579932516480315974098853581656640535988190670490589868761908490187904532726131885915051391073489405662920554762470634513577618730109077351506640896
 | 9=>4536041956846502793668421940966363344910787052216722077572061374083315249257475836038887363820412159169266089535290384360961407822990839958664790292053612667034097800055901121774460649785302950126273297751929053194875672171004903857750595377532239872
 | 10=>5895106519916032450636263748967050802280724588322470453791105107500874173721393786190388912948606854172329868904270886527652686861836731724732570214904826887512235852217254517304444723261444508993244042443319268317448481602904481917814025519974318080
 | 11=>7435525385732057363098712866162440696272532750597503786492203025704082495783805329764562639988181879918264382020399917912785206544578758704193321867844064510360606719472605466287263967601470455448627048184985124918222294994586997438306497124320149504
 | 12=>9158609529274277270533000438045818796972662390693549867516949677526155219223444711903595561268934680219019489068415485856007188769443969191887984218664488206336084573959018677475634386059264479675489809743244668589322877806012070646862768930839068672
 | 13=>11101940530017938221197325947001872234740844912059661775310018816943745771563177428251582363986691430336213035954677728000673470534751048795254292148463626522785872573264493674420118924130027290005883504094201792437070063404170226508950608292085760000
 | 14=>13203051312217684774348649692986156642780123113745273227753804395574906683630052483906521463694715340453869591742799380141379903860264380343506452557993314495505374886304959120890906079487259821331539460838095690764148133646833750680477870789834571776
 | 15=>23260124325922154422140567047438182280953384098101055160346935612210657325493123684387322009266869459626924399086008423584885504100907354209181830478565973481028264623292387410211983078567981418172643466126741084835790349148117499321453231699014975488
 | 16=>19487509832700111638077224089831201473544927376513649964383168964749877256464666551959306806303116212019534149490014845307307287170934297279349314903643182844701501544533522172344643069361650446894128467184362932383290719417513107630509913475578331136
 | 17=>17529317054637694356501802152266946167644056683656649994872434930983101092794652020207157663648677046847420010349271491040139768258823573514731848774024104067345480566502127450125021607935915768910880245152971615864715041982834558226710330005027553280
 | _=>0
/-- The smaller of the available minor bounds at degree b and index u. -/
def kept19(b u:ℕ):ℕ:=
 (not0 u >>> (17*b))%131072
namespace Kept19
def improved:List (ℕ×ℕ×ℕ):=
 [(12,16,50000),
  (15,15,45000),
  (16,15,50000),
  (17,14,45000),
  (18,14,50000),
  (19,13,57000),
  (19,14,53000),
  (20,13,54500),
  (20,14,58000),
  (21,13,60500),
  (21,14,63000),
  (22,12,68000),
  (22,13,65500),
  (22,14,69000),
  (23,12,70000),
  (23,13,71500),
  (23,14,66500),
  (24,11,80600),
  (24,12,77000),
  (24,13,71000),
  (24,14,72500),
  (25,11,76000),
  (25,12,76000),
  (25,13,79500),
  (25,14,68000),
  (26,10,66000),
  (26,11,74000),
  (26,12,77000),
  (26,13,75000),
  (26,14,80500),
  (27,10,60000),
  (27,11,72000),
  (27,12,79000),
  (27,13,79000),
  (28,10,55000),
  (28,11,71000),
  (28,12,82000),
  (28,13,84000),
  (29,9,26000),
  (29,10,47000),
  (29,11,64000),
  (29,12,78000),
  (29,13,84000),
  (30,9,21000),
  (30,10,40000),
  (30,11,58000),
  (30,12,75000),
  (30,13,84000),
  (31,9,18000),
  (31,10,33000),
  (31,11,52000),
  (31,12,73000),
  (31,13,85000),
  (32,10,29000),
  (32,11,48000),
  (32,12,70000),
  (33,10,25000),
  (33,11,42000),
  (33,12,62000),
  (34,11,37000),
  (34,12,57000),
  (35,11,34000),
  (35,12,53000),
  (36,11,34000),
  (36,12,49000)]
def atEntry(u b:ℕ):Bool:=
 decide (na1E b u=kept19 b u) ||
 improved.any (fun x=>decide (x.1=b∧x.2.1=u∧x.2.2=kept19 b u))
theorem checked:Tests.check (fun u=>Tests.check (atEntry u) 49) 18:=by
 decide+kernel
theorem proved{x:ℕ×ℕ×ℕ}(hx:x∈improved):Narrow x.1 x.2.1 x.2.2:=by
 simp only[improved,List.mem_cons,List.not_mem_nil,or_false] at hx
 rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact nf7t
 · exact nf7u
 · exact nf7v
 · exact nf7w
 · exact nf7x
 · exact nf7y
 · exact nf7z
 · exact nf7A
 · exact nf7B
 · exact nf7C
 · exact nf7D
 · exact nf7E
 · exact nf7F
 · exact nf7G
 · exact nf7H
 · exact nf7I
 · exact nf7J
 · exact nf7K
 · exact nf7L
 · exact nf7M
 · exact nf7N
 · exact nf7O
 · exact nf7P
 · exact nf7Q
 · exact nf7R
 · exact nf7S
 · exact nf7T
 · exact nf7U
 · exact nf7V
 · exact nf7W
 · exact nf7X
 · exact nf7Y
 · exact nf7Z
 · exact nf70
 · exact nf71
 · exact nf72
 · exact nf73
 · exact nf74
 · exact nf79
 · exact nf75
 · exact nf76
 · exact nf77
 · exact nf78
 · exact nf8e
 · exact nf8a
 · exact nf8b
 · exact nf8c
 · exact nf8d
 · exact nf8j
 · exact nf8f
 · exact nf8g
 · exact nf8h
 · exact nf8i
 · exact nf8k
 · exact nf8l
 · exact nf8m
 · exact nf8n
 · exact nf8o
 · exact nf8p
 · exact nf8q
 · exact nf8r
 · exact nf8s
 · exact nf8t
 · exact nf8u
 · exact nf8v
end Kept19
theorem nos9{b u:ℕ}(h:3≤u∧u≤3*b∧b≤48∧u≤17)
  (hn:¬ nai8 b u):∃q≤kept19 b u,Narrow b u q:=by
 have hu:=Tests.checked Kept19.checked (i:=u) (by omega)
 have hs:=Tests.checked hu (i:=b) (by omega)
 rw[Kept19.atEntry,Bool.or_eq_true] at hs
 rcases hs with he|he
 · rw[←of_decide_eq_true he]
   exact nBt4 h hn
 obtain⟨⟨b',u',q⟩,hx,he⟩:=List.any_eq_true.mp he
 obtain⟨rfl,rfl,hl⟩:=of_decide_eq_true he
 exact⟨q,hl.le,Kept19.proved hx⟩
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests Raw
variable{wide:Bool}{base:MidConcrete k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:Form k}{W:Finset (Form k)}
open Swell
local notation "jets" => fieldJet E ρ f
variable{env:MidConcrete k f (fieldJet E ρ f)}
  [CharP k primeK][IsAlgClosed k]
  {a₁ u₁ n₁ r₁ r₂:ℕ}{G₀:Form k}
namespace Live
variable(p:Live E ρ f F₀ env I wide)
include p
theorem kept(hh:H∈I)(hi:Aster71.Orchard.minor H)
  (hb:H.totalDegree≤48)(hu:idx H≤17):
  (hits19 f.labels jets H).card≤unit19*kept19 H.totalDegree (idx H):=by
 have hd:=(p.data hh hi.1).low
 obtain⟨q,hq,hp⟩:=nos9 ⟨hd,idx_le _,hb,hu⟩ hi.2
 exact(p.narrow hh hi.1 hi.2 hp).trans (Nat.mul_le_mul_left _ hq)
end Live
end Aster71.Orchard
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests Raw
variable{wide:Bool}{base:MidConcrete k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:Form k}{W:Finset (Form k)}
open Swell
local notation "jets" => fieldJet E ρ f
variable{env:MidConcrete k f (fieldJet E ρ f)}
  [CharP k primeK][IsAlgClosed k]
  {a₁ u₁ n₁ r₁ r₂:ℕ}{G₀:Form k}
def fee19(b u:ℕ):ℕ:=114*b+979*u
def gain19(b u:ℕ):ℕ:=kept19 b u-fee19 b u
def usable19(b u:ℕ):Prop:=
 0<b∧b≤48∧3≤u∧u≤17∧u≤3*b∧0<gain19 b u
def nbb2(b u c v:ℕ):Option (ℕ×ℕ):=
 if b=5∧u=5∧c=27∧v=12 then some (25454,68733) else na6E b u c v
def nb6s:Prop:=
 ∀{α:Type} (B U:α→ℕ) (T:Finset α) (b u c v:ℕ),
  usable19 b u→usable19 c v→(u<v∨u=v∧b≤c) →
  (∀i∈T,usable19 (B i) (U i)∧gain19 (B i) (U i)≤ min (gain19 b u) (gain19 c v)) →
  let xx:=b+c+∑i∈T,B i
  let yy:=u+v+∑i∈T,U i
  let aa:=gain19 b u+gain19 c v+∑i∈T,gain19 (B i) (U i)
  let ww:=84164+(if 36≤xx then 630 else 0)
  MinorJoint19.rem xx yy→ww≤aa →
  ∃n m,nbb2 b u c v=some (n,m) ∧
  (n≤fee19 b u∨n+aa<kept19 b u+ww) ∧
  (m≤fee19 c v∨m+aa<kept19 c v+ww)
end Aster71.Orchard
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard.Cap19
open Finset Tests Layers
variable{x y b u c v l a t:ℕ}
def capRow:ℕ→ℕ
 | 6=>1907249863128911101359417862904144960080219343882736899520605490129249252944401043029368907865373522565613437580867835206512546174179564521295839955534073267303245188619533796354766516145990920950860838229
 | 7=>24915670187566604377969580585921127679156563267391476100827796436516636866848203976304072667673230919595728644766557911810007817124150403658929743435227367081483639776530852876737629676543284553993440255681528144968757073941063112
 | 8=>428047954454083006500599082812434457381402604046728759789194810068224207876233051741703113378267745054224633981539308377305787156044189034540813244822604643671302500718049406385500528371602182465711049069560429567436963140012118891188146493
 | 9=>3725371213522037709874969625105724954423841387231001929042709229559994041639495678375528081244851136797664129251493185623833101248834124025077492113891634673708399121629687861661029836751853421529520076986906441675547546790342656
 | 10=>21891899316344623262460255532029035065715551981942942741096797258749156498806515785281722733415048590762645610051425401821096724778270083107658389837257582322191953825139348348677479206873859736538269421211342183539431
 | 11=>9721956245045185257275407863133222836411772456624055830687871605401790477882395333454232619614737641524656617426168302865789460829605567783888687415119724946847585223234245157255419791827445668642229858
 | 12=>25436650490496960708623005053449114591117632131886669932267480688994805328138636361986469698120672994036417488702239683836933550751252416662696868887065466264972986990332029909162776453566894553916070067257208820680673946448215135026981
 | 13=>436998327905867220123731167591226716676026568381574147285691719871900496264557629287133815821777213615045639617517379165604797371424977282363480772094318513336241289191991071905694436250625468549526051807626201766953577950723729554158446419700006
 | 14=>194066242145515142125114479472725788811627442412514324441237303566222893752681345783369902171359778089041296713821249208428999670402137731112341244935957673846045968258079485673084927119536141219588284308916112456929335983995259795
 | 15=>86182724132972739872255764958064882095561572227502801388803410527258526188417326308543212341210077805306728848094726811202354096211944073256066245227725709998744597285434852790894980105153084142780792458564762237095
 | 16=>291998427299106556985071200232392302710546448636695321004565738819126302963082367034884810808897572912390873111722786602303914730194865525876330409128384386556195210691122911758771872504710050637
 | 17=>36337104165870293097091209201174900171183210474975759860005434847601511340715275318969809699889413864526348996260225162419706621733880011143800921274996836258264521418
 | 18=>7166230221349659630079915198998814411203076856969832239664352957700406530487192251065123334259966663956074780245199216831881676873138807
 | 19=>185242709506000954865856892918415134907539641859061721911121980301938054132328714433356983694312607835675820663
 | 20=>278722250950807269770861943299746205703066888648210496253548593926166676087
 | _=>0
def cap(x y:ℕ):ℕ:=(capRow y >>> (17*x))%131072
def extra(x:ℕ):ℕ:=if 36≤x then 1 else 631
def step(x y d b u:ℕ):Bool:=
 let p:=cap (x+b) (y+u)
 decide (p=0∨p+d≤cap x y)
def line(y b u:ℕ):Bool:=
 let d:=gain19 b u
 if d=0 then true else
  Tests.check (fun x=>step x y d b u) (49-b)
def row(y:ℕ):Bool:=
 Tests.check (fun j=>Tests.check (fun b=>line y b (j+3)) 49) (18-y)
def seed:Bool:=
 Tests.check (fun y=>Tests.check (fun x=>
   decide (MinorJoint19.rem x (y+6)→extra x≤cap x (y+6))) 49) 15
theorem seeds:seed:=by decide+kernel
theorem low:Tests.check (fun b=>decide (gain19 b 3≤6973)) 49:=by decide+kernel
end Aster71.Orchard.Cap19
end
end
section
set_option linter.all false
set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Orchard
open Integral19 MvPolynomial Finset Koala73.Geometry Koala73.Protocol Pole.Cluster
open scoped Classical Pointwise
local notation "J" => Fin 4
local notation "Poly" => MvPolynomial J
local notation "primeK" => (2130706433:ℕ)
variable{E F:Type} [Field E][Infinite E][CharP E primeK][Field F]
  {k:Type} [Field k][Algebra (Polynomial k) E][IsFractionRing (Polynomial k) E]
  {f:Family}{b:f.MidBasis}{κ₀:K →+* k}{ι:K →+* E}
  {d:Derivation ℤ E E}{T:Finset K}{j:K→J→E}{G:Ideal (Poly E)}
  {B:Box J}{r:MidRate}{n s v l m h:ℕ}{U V R H A:Poly E}
  {φ:Poly E →+* F}{δ:Derivation ℤ F F}{M:Motion E J}
local notation "ν" => algebraMap (Polynomial k) E
open Koala73.Loom Blossom Contact.LinearFlex19 Census Layers Contact.Mix.Profile
variable{T₀:Finset K}{P:Polynomial (Poly E)}{a u L q g z:ℕ}
open Contact ProximityPrize.Benchmark Koala73.Pivot7101 Contact.Spring
variable{ρ:K →+* k}
local notation "toE" => MvPolynomial.map (σ:=J) (algebraMap (Polynomial k) E)
open Tests Raw
variable{wide:Bool}{base:MidConcrete k f j}
  {I C₀ I₀ I₁:Finset (Poly E)}{S:Finset K}
  {F₀ H₀:Form k}{W:Finset (Form k)}
open Swell
local notation "jets" => fieldJet E ρ f
variable{env:MidConcrete k f (fieldJet E ρ f)}
  [CharP k primeK][IsAlgClosed k]
  {a₁ u₁ n₁ r₁ r₂:ℕ}{G₀:Form k}
namespace Pick19
private theorem two{α:Type}(I:Finset α)(B U G:α→ℕ)(hc:2≤I.card):
  ∃i∈I, ∃j∈I,i≠j∧(U i<U j∨U i=U j∧B i≤B j) ∧
   ∀k∈I,k≠i→k≠j→G k≤ min (G i) (G j):=by
 obtain⟨i,hi,gi⟩:=I.exists_max_image G (card_pos.mp (by omega))
 have hc':0<(I.erase i).card:=by rw[card_erase_of_mem hi];omega
 obtain⟨j,hj,gj⟩:=(I.erase i).exists_max_image G (card_pos.mp hc')
 obtain⟨hne,hj⟩:=mem_erase.mp hj
 by_cases h:U i<U j∨U i=U j∧B i≤B j
 · refine⟨i,hi,j,hj,hne.symm,h,?_⟩
   intro k hk hki _
   exact le_min (gi _ hk) (gj _ (mem_erase.mpr ⟨hki,hk⟩))
 refine⟨j,hj,i,hi,hne,by omega,?_⟩
 intro k hk _ hki
 exact le_min (gj _ (mem_erase.mpr ⟨hki,hk⟩)) (gi _ hk)
private theorem split_sum{α:Type}{I:Finset α}{i j:α}
  (hi:i∈I)(hj:j∈I)(hne:i≠j)(f:α→ℕ):
  f i+f j+(∑k∈(I.erase i).erase j,f k)= ∑k∈I,f k:=by
 rw[add_assoc,add_sum_erase _ f (mem_erase.mpr ⟨hne.symm,hj⟩),add_sum_erase _ f hi]
private theorem budget{α:Type}(I:Finset α)(F K:α→ℕ)(M:α→ℚ)(W:ℕ)
  (hl:∀i∈I,(unit19:ℚ)*F i<M i)
  (hu:∀i∈I,M i≤(unit19:ℚ)*K i)
  (hm:(unit19:ℚ) * ↑((∑i∈I,F i)+W)≤ ∑i∈I,M i):
  (∀i∈I,0<K i-F i)∧W≤(∑i∈I,(K i-F i)) ∧
  ∀i∈I, ∀n:ℕ,n≤F i∨n+(∑j∈I,(K j-F j))<K i+W →
   (unit19:ℚ)*n<M i:=by
 have ht:(0:ℚ)<unit19:=by exact_mod_cast (by decide:0<unit19)
 have hp (i) (hi:i∈I):F i<K i:=
  Nat.cast_lt.mp (lt_of_mul_lt_mul_left ((hl i hi).trans_le (hu i hi)) ht.le)
 have ha:(∑i∈I,(unit19:ℚ)*K i) =
   (unit19:ℚ) * ↑((∑i∈I,F i)+(∑i∈I,(K i-F i))):=by
  have hs:(∑i∈I,F i)+(∑i∈I,(K i-F i))= ∑i∈I,K i:=by
   rw[←sum_add_distrib]
   exact sum_congr rfl (fun i hi=>Nat.add_sub_of_le (hp i hi).le)
  rw[hs,Nat.cast_sum,Finset.mul_sum]
 refine⟨fun i hi=>Nat.sub_pos_of_lt (hp i hi),?_,?_⟩
 · have hc:=hm.trans ((sum_le_sum hu).trans_eq ha)
   exact Nat.le_of_add_le_add_left (Nat.cast_le.mp (le_of_mul_le_mul_left hc ht))
 intro i hi n hn
 rcases hn with hn|hn
 · exact(mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) ht.le).trans_lt (hl i hi)
 have hd:(unit19:ℚ)*K i-M i≤ ∑j∈I,((unit19:ℚ)*K j-M j):=
  single_le_sum (f:=fun j=>(unit19:ℚ)*K j-M j)
   (fun j hj=>sub_nonneg.mpr (hu j hj)) hi
 rw[sum_sub_distrib,ha] at hd
 have he:=mul_lt_mul_of_pos_left (Nat.cast_lt (α:=ℚ) |>.mpr hn) ht
 simp only[Nat.cast_add,mul_add] at hd hm he
 linarith only[hd,hm,he]
private theorem choose(h:nb6s){α:Type}(I:Finset α)(B U:α→ℕ)
  (hc:2≤I.card)(hr:MinorJoint19.rem (∑i∈I,B i) (∑i∈I,U i))
  (ha:∀i∈I,usable19 (B i) (U i))
  (hg:84164+(if 36≤ ∑i∈I,B i then 630 else 0)≤ ∑i∈I,gain19 (B i) (U i)):
  ∃i∈I, ∃j∈I,i≠j∧ ∃n m,
   nbb2 (B i) (U i) (B j) (U j)=some (n,m) ∧
   (n≤fee19 (B i) (U i)∨n+(∑k∈I,gain19 (B k) (U k)) <
    kept19 (B i) (U i)+(84164+(if 36≤ ∑k∈I,B k then 630 else 0))) ∧
   (m≤fee19 (B j) (U j)∨m+(∑k∈I,gain19 (B k) (U k)) <
    kept19 (B j) (U j)+(84164+(if 36≤ ∑k∈I,B k then 630 else 0))):=by
 let G:=fun i=>gain19 (B i) (U i)
 obtain⟨i,hi,j,hj,hn,hs,hg'⟩:=two I B U G hc
 have ht:∀k∈(I.erase i).erase j,
   usable19 (B k) (U k)∧G k≤ min (G i) (G j):=by
  intro k hk
  obtain⟨hj',hk⟩:=mem_erase.mp hk
  obtain⟨hi',hk⟩:=mem_erase.mp hk
  exact⟨ha _ hk,hg' _ hk hi' hj'⟩
 have hx:=h B U ((I.erase i).erase j) _ _ _ _ (ha i hi) (ha j hj) hs ht
 dsimp only at hx
 rw[split_sum hi hj hn B,split_sum hi hj hn U,split_sum hi hj hn (fun k=>gain19 (B k) (U k))] at hx
 exact⟨i,hi,j,hj,hn,hx hr hg⟩
end Pick19
theorem pick19(h:nb6s)
  (hp:∀b u c v n m,nbb2 b u c v=some (n,m) →
   Paired19 b u n c v m∨Narrow c v m):nbB0:=by
 intro k E _ _ _ _ _ _ _ _ _ ρ f F₀ env I wide M p hm d hc hr
 let B:Poly E→ℕ:=fun H=>H.totalDegree
 let U:Poly E→ℕ:=fun H=>idx H
 let F:=fun H=>fee19 (B H) (U H)
 let C:=fun H=>kept19 (B H) (U H)
 let W:=84164+(if 36≤dimB I then 630 else 0)
 have hdeg (H) (hh:H∈I):B H≤48∧U H≤17:=by
  obtain⟨hb,_,hu⟩:=here19 hr
  have h₁:B H≤dimB I:=single_le_sum (f:=B) (fun _ _=>Nat.zero_le _) hh
  obtain⟨H₂,hj,hne⟩:=Finset.exists_mem_ne hc H
  have h₂:U H₂≤dimU (I.erase H):=
   single_le_sum (f:=U) (fun _ _=>Nat.zero_le _) (mem_erase.mpr ⟨hne,hj⟩)
  have h₃:U H+dimU (I.erase H)=dimU I:=add_sum_erase I U hh
  have h₄:3≤U H₂:=(p.data hj (hm H₂ hj).1).low
  omega
 have hl (H) (hh:H∈I):(unit19:ℚ)*F H<M H:=by
  simpa only[F,B,U,fee19,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
   using no2w p d hr hh
 have hu (H) (hh:H∈I):M H≤(unit19:ℚ)*C H:=by
  have ht:=p.kept hh (hm H hh) (hdeg H hh).1 (hdeg H hh).2
  exact(d.single hh).trans (by exact_mod_cast ht)
 have hw:(unit19:ℚ) * ↑((∑H∈I,F H)+W)≤ ∑H∈I,M H:=by
  have hf:(∑H∈I,F H)=114*dimB I+979*dimU I:=by
   simp only[F,fee19,B,U,dimB,dimU,sum_add_distrib,Finset.mul_sum]
  rw[hf]
  have he:=no2v p d hr
  unfold W
  split_ifs at he ⊢<;>push_cast<;>linarith only[he]
 obtain⟨hpos,hg,hgain⟩:=Pick19.budget I F C M W hl hu hw
 have ha (H) (hh:H∈I):usable19 (B H) (U H):=by
  have hd:=p.data hh (hm H hh).1
  have ht:3≤U H:=hd.low
  have he:U H≤3*B H:=hd.index_le
  exact⟨by omega,(hdeg H hh).1,ht,(hdeg H hh).2,he,hpos H hh⟩
 obtain⟨H,hh,H₂,hj,hne,n,m,he,hn,hm'⟩:=Pick19.choose h I B U hc hr ha hg
 have hn₁:unit19*n<(hits19 f.labels (fieldJet E ρ f) H).card:=by
  exact_mod_cast (hgain H hh n hn).trans_le (d.single hh)
 have hm₁:unit19*m<(hits19 f.labels (fieldJet E ρ f) H₂).card:=by
  exact_mod_cast (hgain H₂ hj m hm').trans_le (d.single hj)
 rcases hp _ _ _ _ _ _ he with hpair|hnarrow
 · exact p.ntf9 hh (hm H hh) hj (hm H₂ hj) hne hn₁ hm₁ hpair
 exact hm₁.not_ge (p.narrow hj (hm H₂ hj).1 (hm H₂ hj).2 hnarrow)
end Aster71.Orchard
end
end
end
