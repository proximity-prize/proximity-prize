import ProximityPrize.SubmissionBinaryLower.TransferF73
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.ucG.gap32c
open Polynomial umz ucw uoI rect75.Elim
open scoped Classical BigOperators
variable {F : Type} [Field F] [CharP F 2]
def ff:Vec:=[elt 9781241634791425571,0,0,0,0,0,0,0,elt 9495237697447457649,0,0,0,elt 10983395341562744840,0,elt 14860964299589824122,elt 18111899841658175823,elt 10093487133148726979,0,0,0,0,0,0,0,elt 4546031305040156229,0,0,0,elt 17679677270619703469,0,elt 2453985413688950172,elt 13359952104967686974,elt 14898268315646040948,0,0,0,elt 4533867151353600074,0,elt 3290169361313599088,elt 7604991121069104028,elt 12133867540861547074,0,elt 13909544026755709232,elt 12299775408624386150,elt 13807625599246808648,elt 10256435552593057186,elt 5976954072465056281,elt 16186825649010983151,elt 3018795525222606884,0,0,0,0,0,0,0,elt 5978050510996208539,0,0,0,elt 11758007737883436033,0,elt 5953211098432888995,elt 100909724937114884,elt 10763845544433348918,0,0,0,elt 14209214703363326132,0,elt 8439492407368420348,elt 11116667124402044951,elt 8914261830092359216,0,elt 10342512474803471427,elt 4596299035779210454,elt 13577543555409852209,elt 17917094669310624523]
def gg:Vec:=[elt 3792284861075720924,0,0,0,0,0,0,0,elt 11886235194925129752,0,0,0,elt 11507504836804346598,0,elt 2104353631311019243,elt 16094345450908461881,elt 14950397277959196130,0,0,0,0,0,0,0,elt 7901123362187834741,0,0,0,elt 5793628819827826429,0,elt 5374942948131284249,elt 5429531189558808591,elt 11497639905258304393,0,0,0,elt 1080283803652980300,0,elt 11480770697222299806,elt 2880840229354310107,elt 12206337533019944141,0,elt 5669666503528830266,elt 10234297211215811896,elt 12276287419077717574,elt 8395368705002009100,elt 10140744290286469181,elt 2859850100455216906,elt 16158680510001905181,0,0,0,elt 7049125863428887270,0,elt 7386686648207749519,elt 1237596707460414119,elt 5377324514507125171,0,elt 4946270732037039448,elt 7930455804259777785,elt 11427482292643761502,elt 11085702108032109099,elt 7042129506677844614,elt 17142111989023401191,elt 9096607171970962073,0,elt 17706484475044202389,elt 12335040553887041144,elt 2273888643002657951,elt 4017150210492372849,elt 17162166359940836823,elt 4311538530204188729,elt 11785435099925067486,elt 4055801503333459544,elt 13923620809293667191,elt 15802464967208359499,elt 2976207961018115560,elt 3523046929458498852,elt 17291027480622215263,elt 6925721658958397257,elt 13524461397234359543,0,0,0,elt 6924247953812811394,0,elt 2759389081501962128,elt 17056244349682155338,elt 18217249652124376676,0,elt 17479257187395717106,elt 6457143031311150946,elt 6879729714976946159,elt 8571248998404685256,elt 9948687447136202493,elt 12630190733139509499,elt 3638607928673174340,0,elt 668634554177967350,elt 9948055618980135594,elt 5727951872560570570,elt 17766837685016659124,elt 9084912583093369760,elt 18183296874095717718,elt 3178569704426888624,elt 1458974887893385159,elt 4462020191376996273,elt 13706849317121408324,elt 12414728085457559198,elt 16547963126957249259,elt 13834075273146375947,elt 13808199792277162433,elt 14204935040708064106,0,elt 16149737520602487995,elt 11862894965407259469,elt 4917267462908568593,elt 16340173218283674447,elt 11775224921910256315,elt 9257100526929926629,elt 11896796478913063978,elt 2868144492525401492,elt 15751301701300405650,elt 18425408657323326911,elt 12041431167449135566,elt 16092224298338508363,elt 13275956173326657923,elt 3690780730663796219,elt 12888163499731082335,elt 18267600296284477837,elt 3403585044864418701,elt 14138589749217146998,elt 2725352217251812238,elt 2595378107061168767,elt 1019106719102339937,elt 6397245700337288151,elt 12959850229277400231,elt 9970220206924873573,elt 5730155061466662817,elt 5903996710931534043,elt 1180028282777153309,elt 18149963458434756754,elt 13476958670250146707,elt 12675265651768613364,elt 11780158880121789862,0,elt 8546035902693750413,elt 10853175922666378911,elt 275058080503601755,elt 7438718153792481641,elt 13577865425223174531,elt 18348629774557133290,elt 16791039204185143491,elt 572724817836513990,elt 16640752753396791488,elt 5628362594717403397,elt 18032980189235381882,elt 14523568082975020057,elt 13285425295973364357,elt 7644121700469530921,elt 13892252620567888738,0,elt 10850360129963882802,elt 16269446152710008416,elt 9993621819379113486,elt 2565748199961957262,elt 527840229065254714,elt 4660388012761341945,elt 17910159662711475945,elt 9891768936790794885,elt 5274734437988247401,elt 2101999743171584363,elt 8488559544414329509,elt 14334480121434716871,elt 7245918555331432873,elt 1407685091497880380,elt 2056976011578605956,0,0,0,elt 1773632120772335823,0,elt 6273742262211157539,elt 3628798390091519799,elt 17034668845309283774,0,elt 16042452805977694062,elt 17592926189424156348,elt 6648953059143262372,elt 10558976504288868995,elt 18157875573113128428,elt 12007688522108788332,elt 11219784785209221047,0,elt 12580300841017292647,elt 2409713828228456065,elt 9950161604029661663,elt 12849704960816653313,elt 15609165782398337415,elt 14944877765993432833,elt 7386142494916515012,elt 5384632724643071815]
def bez0:Vec:=[elt 7966535633236897807,elt 5712827534764666378,elt 7026532869991871432,elt 6266322059248194320,elt 11193772226803779617,elt 3467877593915632490,elt 11049325071347395430,elt 16849940228180921510,elt 13028989411805692765,elt 7693923144861989156,elt 17068373989400137019,elt 14188225257949607479,elt 12576929390098523941,elt 15156332175207689374,elt 7069178109057356002,elt 2668280395117685742,elt 14725101480919356427,elt 17681679071059384393,elt 3720226944639274111,elt 14350520969968748357,elt 12544258401448685290,elt 11423071604212217638,elt 4303721090226997222,elt 17563245573599548577,elt 16001986977762613927,elt 10720671188450683718,elt 9928693086960127178,elt 13640666349269955146,elt 8923814087862299361,elt 7380102120296675520,elt 4911211323976597654,elt 7073358833120657211,elt 5378352840563699089,elt 14991241529717824930,elt 1372602132953589334,elt 5545911282984421515,elt 3101320760581354869,elt 15311870998711981587,elt 12766609881555162606,elt 1652495254505033437,elt 18393665510909506430,elt 3996902635039238358,elt 7575206026914855361,elt 13945859716017205968,elt 13397137334235206135,elt 14899881414464587319,elt 5172657917817102953,elt 11280098299279006231,elt 8845296572858667148,elt 10966999144017083316,elt 13640618851886708910,elt 13897995583912567501,elt 18335440664588482024,elt 18004716834871525226,elt 16087717806169476584,elt 5733375512284153475,elt 3417298291816454064,elt 13703947254008615430,elt 12805992618259851391,elt 5714469078909220080,elt 10688192637044287838,elt 9106614163352624304,elt 10049455192445814249,elt 11989391619235607091,elt 2809729494390933021,elt 18364665502609236182,elt 10796821432834685109,elt 12013967958617548647,elt 2821180679901550534,elt 4707352453922081758,elt 8559380622432330040,elt 9694192808445909514,elt 8664745186698051016,elt 7644575655810900257,elt 8935278504070109638,elt 7473740539179291572,elt 16469667056647873386,elt 10489456719766574170,elt 8446866723659126240,elt 4835171812116667850,elt 1076128639574207147,elt 6777211033080179256,elt 4370206522033452407,elt 9955798098738294394,elt 15577666117808233955,elt 12202227982147447836,elt 5712862695562358397,elt 3285172175065733579,elt 16394797453243695447,elt 5256608343418765560,elt 11641113781086622449,elt 9410521159796482987,elt 14953924927385210193,elt 1682806861725395620,elt 13511943221534081784,elt 875675559007162778,elt 11837546259193657749,elt 17207022951881986982,elt 9076061996865476391,elt 2717028385507639782,elt 8418113786486885344,elt 4314986987258602133,elt 18020189067377711251,elt 12852371993820841239,elt 6509154354071200111,elt 2712487060506876173,elt 14811302053848501531,elt 15747072824650268537,elt 4200690100846600833,elt 4604233974355774330,elt 13586723576339752329,elt 11105720892450849445,elt 15897472775687948872,elt 11165291655369211545,elt 10088870617665885941,elt 2642021024861813105,elt 7120008585484907052,elt 10030436084034856896,elt 11474922895354426738,elt 9612336154590969083,elt 14687084814034302238,elt 7801318351086859743,elt 5258632472573872513,elt 9487048796995715377,elt 87544610792308389,elt 13391150779383446752,elt 2784828321557140808,elt 12227235537801697477,elt 12163401778026633684,elt 9198920799103869059,elt 13370120747240803073,elt 14152797506722741432,elt 16562951981442255694,elt 11272594884941499643,elt 9062017247893206287,elt 241726773581478119,elt 6167267223351559558,elt 3108081636358733900,elt 12788438755463715672,elt 1217433800486667297,elt 13511266806627022000,elt 12577342021200950508,elt 17142704847314359435,elt 3036593086378282345,elt 15212738070339124836,elt 12721144138996988200,elt 11844651090407875891,elt 15215832965396582979,elt 6527784243576459146,elt 108347170495015074,elt 2567662437730846697,elt 3059049315152614054,elt 1043710991255529533,elt 7885421621511249343,elt 6248418092868689095,elt 16280427551273458201,elt 9458863877133440541,elt 9216084557629452092,elt 14568327889796738246,elt 3670928494579254208,elt 1549777520300596192,elt 11309785397466329162,elt 18440442574556613343,elt 1927189545803347196,elt 1060896124141416633,elt 4049699190678971169,elt 13190752815690362021,elt 9777442641172305239,elt 1837681980053804400,elt 11171393814477853348,elt 8816858518783127410,elt 12455964241410220819,elt 15006845902117625247,elt 3625655350005691410,elt 12481516366959071634,elt 4011838666475545178,elt 7614020553108822596,elt 16387279704870464538,elt 933661945760836565,elt 13920848331314580025,elt 12504068911587097114,elt 1896378111831554628,elt 11615910330366952102,elt 1611004035206223156,elt 239873224203979649,elt 4101155434511703692,elt 619445620580937673,elt 1323776657532139340,elt 13821541910347206712,elt 697051368214485325,elt 13447621135703697717,elt 14569458287901047524,elt 15097638610622334319,elt 5228920057860572199,elt 16326480541339533880,elt 152952948932568598,elt 18415974644321580363,elt 12089888955418666268,elt 10653327805563595266,elt 12258849182213022488,elt 16018694575504783309]
def bez1:Vec:=[elt 15896510104431617381,elt 9859125671699001063,elt 17087910034924304567,elt 14381258987570683656,elt 8666429838370605240,elt 1590135913115562835,elt 7956351311986542480,elt 7317557603639907816,elt 15025617823311307818,elt 322919019020092133,elt 2678330747580643042,elt 14840476493003539870,elt 5659590199636319032,elt 3298364981160197428,elt 1270175021659720799,elt 6526452769828137496,elt 12241239413569233045,elt 476934107265714978,elt 991545330095302884,elt 18230643435916235250,elt 8355638017227734866,elt 4285829094625601591,elt 10219916626321042481,elt 15880695328787784059,elt 2870616339489804951,elt 8945424813539191925,elt 4397529274851796902,elt 16889141970766964331,elt 4928383961664861755,elt 15226834098471190970,elt 6214867971751876074,elt 16713011792841228848,elt 6710205389633384615,elt 13867967104763968235,elt 10470183231769533349,elt 8337314814932387458,elt 14226935221330752903,elt 2799567332336218873,elt 18416247909477837287,elt 16634596521915169281,elt 8106353930869213933,elt 2536908914099734020,elt 4513344435447429104,elt 2941267388073463441,elt 17133364703120468967,elt 639907483151338979,elt 6894450757075512910,elt 15496430632908353120,elt 6708294762981408853,elt 9867672669873842400,elt 3404405991574148566,elt 7307817033948797660,elt 17237925428184588387,elt 15357437974723071856,elt 16166172234560050964,elt 4780595002712662446,elt 6054474185081502396,elt 8333452952959867030,elt 12075962412957750867,elt 397673174601232865,elt 5313050077444299584,elt 4823478278236996321,elt 6323992423282236552,elt 5254536140652762750,elt 14586445587603371943,elt 4925283173630747893,elt 13329048391225965785,elt 1090324779323219150,elt 16448767197465459663,elt 6714441910753134442,elt 9789533128505460979,elt 10780953621575792827,elt 14676005921936919526,elt 9873298134354071745,elt 5481561961773598382,elt 4067824258913316270,elt 3269867974622599377]
theorem chkBez:allz (plus ([1]) (plus (mulv bez0 ff) (mulv bez1 gg))):=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucG.gap32c

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.ucG.gap32c
open Polynomial umz ucw uoI rect75.Elim
open scoped Classical BigOperators
variable {F : Type} [Field F] [CharP F 2]

theorem agree (η:BF64 →+* F) (w:F) {p q:Vec} (h:allz (plus p q)):
 ev η w p=ev η w q:=by
 have t:=ez η w h
 rw[ep] at t
 rw[eq_neg_of_add_eq_zero_left t,CharTwo.neg_eq]
theorem e1 (η:BF64 →+* F) (w:F) (a:BF64):ev η w [a]=η a:=by simp[ev]
def detV (a b c d e f g h i:Vec):Vec:=
 plus (mulv a (plus (mulv e i) (mulv f h)))
  (plus (mulv b (plus (mulv f g) (mulv d i))) (mulv c (plus (mulv d h) (mulv e g))))
def detE (a b c d e f g h i:F):F:=a*(e*i-f*h)+(b*(f*g-d*i)+c*(d*h-e*g))
theorem edet (η:BF64 →+* F) (w:F) (a b c d e f g h i:Vec):
 ev η w (detV a b c d e f g h i)=detE (ev η w a) (ev η w b) (ev η w c)
    (ev η w d) (ev η w e) (ev η w f) (ev η w g) (ev η w h) (ev η w i):=by
 simp only[detV,ep,rect75.Elim.em,detE,sub_eq_add_neg,CharTwo.neg_eq]
def y16:Vec:=[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1]
def q5:Vec:=[elt 5720810528518376241,0,0,0,0,0,0,0,1]
def q4:Vec:=[elt 11585076597524068211,0,0,0,0,0,0,0,elt 17020920402517488704,0,0,0,1]
def q3:Vec:=[elt 6999958194050891920,0,0,0,0,0,0,0,elt 13314419174675038603,0,0,0,elt 6684943017423002024,0,1]
def q2:Vec:=[elt 12650599774402462991,0,0,0,0,0,0,0,elt 4351768033929145628,0,0,0,elt 6411722310331653388,0,elt 16699239230513675819,1]
def q6:Vec:=[1]
def sig1:BF64:=elt 14261670969345297925
theorem sig1ok:sig1^128=atIndex high5 9:=by decide +kernel
def sig2:BF64:=elt 12254737762656960975
theorem sig2ok:sig2^128=atIndex high5 10:=by decide +kernel
theorem chkq2:allz (plus (sqr q2) (plus (mulv y16 q3) [sig2])):=by decide +kernel
def sig3:BF64:=elt 10182419844843396460
theorem sig3ok:sig3^128=atIndex high5 11:=by decide +kernel
theorem chkq3:allz (plus (sqr q3) (plus (mulv y16 q4) [sig3])):=by decide +kernel
def sig4:BF64:=elt 17961042017278059423
theorem sig4ok:sig4^128=atIndex high5 12:=by decide +kernel
theorem chkq4:allz (plus (sqr q4) (plus (mulv y16 q5) [sig4])):=by decide +kernel
def sig5:BF64:=elt 17727181491632236913
theorem sig5ok:sig5^128=atIndex high5 13:=by decide +kernel
theorem chkq5:allz (plus (sqr q5) (plus (mulv y16 q6) [sig5])):=by decide +kernel

theorem pow16 (η:BF64 →+* F) (w:F):ev η w y16=w^16:=by simp [y16,ev];ring
def lt6:BF64:=elt 12093040405685726927
def tt5:BF64:=elt 18390069569379458284
theorem invL:atIndex low5 6 * lt6=1:=by decide +kernel
theorem invT:atIndex coT32 5 * tt5=1:=by decide +kernel
def vk:Vec:=scale tt5 (plus q5 [lt6*atIndex low5 5])
def adj (i:ℕ):Vec:=plus [lt6*atIndex low5 i] (scale (atIndex coT32 i) vk)
def vv (i:ℕ):BF64:=atIndex coV32 i
def tt (i:ℕ):BF64:=atIndex coT32 i
def zz (i:ℕ):BF64:=atIndex coW32 i+coh32*vv i
def p2v:Vec:=plus q2 (adj 2)
def p3v:Vec:=plus q3 (adj 3)
def p4v:Vec:=plus q4 (adj 4)
def p1sq:Vec:=plus (plus (mulv y16 q2) [sig1]) (sqr (adj 1))
def nn (i:ℕ):BF64:=atIndex coN32 i
def am (i:ℕ) (t:Vec):Vec:=plus (plus t (scale (nn i) (sqr vk))) (scale (tt i*tt5) (sqr p4v))
def a2v:Vec:=am 2 p1sq
def a3v:Vec:=am 3 (sqr p2v)
def a4v:Vec:=am 4 (sqr p3v)
def dx:Vec:=[elt 7053626870741773385,0,0,0,0,0,0,0,elt 7464104264900101964,0,0,0,elt 9668870772466716643,0,elt 9599794486770039731,elt 15806138570117433908]
def dy:Vec:=[elt 15673530988721715340,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,elt 7053626870741773385,0,0,0,0,0,0,0,elt 7464104264900101964,0,0,0,elt 9668870772466716643,0,elt 9599794486770039731,elt 15806138570117433908]
def dz:Vec:=[elt 15276491539726111771,0,0,0,0,0,0,0,elt 7800784474285751720,0,0,0,elt 11284367824224803845,0,elt 3150603724473112176,elt 10164277029706175715]
def dd:Vec:=[elt 16619394389420917786,0,0,0,0,0,0,0,elt 7802246218933534673,0,0,0,elt 13662405296435851125,0,elt 1689307528172803739,elt 12695918858200764959]
theorem chkdx:allz (plus (dx) (detV p2v [vv 2] [zz 2] p3v [vv 3] [zz 3] p4v [vv 4] [zz 4])):=by decide +kernel
theorem chkdy:allz (plus (dy) (detV a2v [vv 2] [zz 2] a3v [vv 3] [zz 3] a4v [vv 4] [zz 4])):=by decide +kernel
theorem chkdz:allz (plus (dz) (detV a2v p2v [zz 2] a3v p3v [zz 3] a4v p4v [zz 4])):=by decide +kernel
theorem chkdd:allz (plus (dd) (detV a2v p2v [vv 2] a3v p3v [vv 3] a4v p4v [vv 4])):=by decide +kernel
def muD:Vec:=[elt 2937738274936581723,0,0,0,0,0,0,0,elt 13865780189153871246,0,0,0,elt 5353844966099018209,0,elt 9139588319267777485,elt 508096834285479155,elt 13096652329166252579,0,0,0,0,0,0,0,elt 3887474423539214524,0,0,0,elt 10974973162737818438,0,elt 3227365478062975384,elt 3795758994275467197,elt 8616084894335179690,0,0,0,elt 6295591472322086752,0,elt 18177614779044964872,elt 12800905428850358823]
def B0:Vec:=[elt 10845919267380979442,0,0,0,0,0,0,0,elt 6170683860959772602,0,0,0,elt 13627121723992023714,0,elt 17556180753822231308,elt 11145388296969547161,elt 1994072981660502057,0,0,0,0,0,0,0,elt 1362793835865918592,0,0,0,elt 6026237208793382679,0,elt 8093489981868311492,elt 5401434492127562929,elt 5290753812880760472,0,0,0,elt 16499666163560890790,0,elt 3980776730233608255,elt 17783682019336484164]
def B1:Vec:=[elt 11494155502697700618,0,0,0,0,0,0,0,elt 8528477309412877221,0,0,0,elt 7043202575234046915,0,elt 15343760240551536465,elt 16317826136212988616,elt 9821731861965355941,0,0,0,0,0,0,0,elt 6478789268987512304,0,0,0,elt 4397568463999715320,0,elt 12655852464258928606,elt 15053992709254025058,elt 17914829944758259129,0,0,0,elt 14274087882201889695,0,elt 7551280775189650959,elt 403464499955697972]
theorem chkmu:allz (plus (muD) (scale tt5 (mulv dx (sqr p4v)))):=by decide +kernel
theorem chkB0:allz (plus (B0) (plus (plus (scale (nn 0) (mulv dx (sqr vk))) (scale (vv 0) dz)) (plus (scale (tt 0) muD) (scale (zz 0) dd)))):=by decide +kernel
theorem chkB1:allz (plus (B1) (plus (plus (scale (nn 1) (mulv dx (sqr vk))) (scale (vv 1) dz)) (plus (scale (tt 1) muD) (scale (zz 1) dd)))):=by decide +kernel
theorem chkF:allz (plus (ff) (plus (mulv (sqr dy) dd) (mulv (sqr dz) dx))):=by decide +kernel
theorem chkG:allz (plus (gg) (plus (mulv (sqr (sqr dz)) (plus (mulv (sqr dz) (mulv dx p1sq)) (mulv dd (sqr B1)))) (mulv (mulv dd (sqr dd)) (sqr (sqr B0))))):=by decide +kernel
def va:Vec:=[elt 16641342383528570410,elt 8542549779389427564,elt 18208019374699005231,elt 9146011816974812033,elt 15260874972681965628,elt 17196551860982841321,elt 2027953521386929561,elt 6184048782272457107,elt 9943666561462734385,elt 17832928763635065914,elt 16097687452464856978,elt 17329363968760893813,elt 33707628452107355,elt 6052236175063749180,elt 8911602007048397447]
def vb:Vec:=[elt 18150781554159529242,elt 9896826596976338537,elt 6605618981899262397,elt 17476954503742975304,elt 18136649572056541043,elt 12730766109441434983,elt 16497363369005872216,elt 13116982173211891909,elt 3086769690816922209,elt 1798875997153158398,elt 11441602416513180004,elt 1733701960545129596,elt 2919348104616653323,elt 8911602007048397447]
theorem chkV:allz (plus ([1]) (plus (mulv va (plus (scale (vv 3) p4v) (scale (vv 4) p3v))) (mulv vb (plus (scale (vv 2) p4v) (scale (vv 4) p2v))))):=by decide +kernel
end ProximityPrize.SubmissionBinaryLower.ucG.gap32c

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.ucG.gap32c
open Polynomial umz ucw uoI rect75.Elim
open scoped Classical BigOperators
variable {F : Type} [Field F] [CharP F 2]

private theorem cramer (a b c d e f g h i u v w Xx Yy Zz:F)
 (p:a*Xx+b*Yy+c*Zz=u) (q:d*Xx+e*Yy+f*Zz=v) (r:g*Xx+h*Yy+i*Zz=w):
 detE b c u e f v h i w=detE a b c d e f g h i*Xx ∧
 detE a c u d f v g i w=detE a b c d e f g h i*Yy ∧
 detE a b u d e v g h w=detE a b c d e f g h i*Zz:=by
 rw[←p,←q,←r]
 unfold detE
 refine ⟨by ring,?_,by ring⟩
 apply Eq.trans _ (CharTwo.neg_eq _)
 ring
private theorem obliterate (Xx Yy Zz D A l t b c R S:F)
 (x:Xx=D*A^2) (y:Yy=D*(A*l)) (z:Zz=D*l) (p:A^2*t=c^2) (r:R=Zz*b) (s:S=Zz*c+D*b^2):
 Yy^2*D+Zz^2*Xx=0 ∧
 (Zz^2)^2*(Zz^2*(Xx*t)+D*S^2)+D*D^2*(R^2)^2=0:=by
 constructor
 · rw[x,y,z]
   linear_combination (D^3*A^2*l^2)*CharTwo.two_eq_zero (R:=F)
 rw[r,s,x,mul_assoc D,p,add_pow_char _ _ 2]
 linear_combination (Zz^6*D*c^2+Zz^4*D^3*b^4)*CharTwo.two_eq_zero (R:=F)
theorem annihilate (η:BF64 →+* F) (w A l b c:F)
 (p:A^2*ev η w p1sq=c^2)
 (u:ev η w a2v*A^2+ev η w p2v*(A*l)+η (vv 2)*l=η (zz 2))
 (v:ev η w a3v*A^2+ev η w p3v*(A*l)+η (vv 3)*l=η (zz 3))
 (r:ev η w a4v*A^2+ev η w p4v*(A*l)+η (vv 4)*l=η (zz 4))
 (z0:η (nn 0)*(A*ev η w vk)^2+η (vv 0)*l+η (tt 0)*(η tt5*(A*ev η w p4v)^2)+η (zz 0)=l*b)
 (z1:η (nn 1)*(A*ev η w vk)^2+η (vv 1)*l+η (tt 1)*(η tt5*(A*ev η w p4v)^2)+η (zz 1)=l*c+b^2):False:=by
 have dx0:=agree η w chkdx
 have dy0:=agree η w chkdy
 have dz0:=agree η w chkdz
 have dd0:=agree η w chkdd
 simp only[edet,e1] at dx0 dy0 dz0 dd0
 have res:=cramer _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u v r
 rw[←dx0,←dy0,←dz0,←dd0] at res
 obtain ⟨x,y,z⟩:=res
 have mu:=agree η w chkmu
 have u0:=agree η w chkB0
 have u1:=agree η w chkB1
 simp only[ec,rect75.Elim.em,es,ep] at mu u0 u1
 have b0:ev η w B0=ev η w dz*b:=by
   rw[u0,mu,z,x]
   linear_combination ev η w dd * z0
 have b1:ev η w B1=ev η w dz*c+ev η w dd*b^2:=by
   rw[u1,mu,z,x]
   linear_combination ev η w dd * z1
 obtain ⟨l0,l1⟩:=obliterate _ _ _ _ _ _ _ _ _ _ _ x y z p b0 b1
 have f:=agree η w chkF
 have g:=agree η w chkG
 simp only[ep,rect75.Elim.em,es] at f g
 have k:=agree η w chkBez
 rw[e1,map_one,ep,rect75.Elim.em,rect75.Elim.em,f,g,l0,l1,mul_zero,mul_zero,add_zero] at k
 exact one_ne_zero k
theorem noV (η:BF64 →+* F) (w A:F)
 (u:A*ev η w p2v=η (vv 2)) (v:A*ev η w p3v=η (vv 3))
 (r:A*ev η w p4v=η (vv 4)):False:=by
 have k:=agree η w chkV
 simp only [e1,map_one,ep,rect75.Elim.em,ec,←u,←v,←r] at k
 have a (x y:F):A*x*y+A*y*x=0:=by rw[mul_right_comm A x y,CharTwo.add_self_eq_zero]
 rw[a,a,mul_zero,mul_zero,add_zero] at k
 exact one_ne_zero k
end ProximityPrize.SubmissionBinaryLower.ucG.gap32c

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.ucG.gap32c
open Polynomial umz ucw uoI rect75.Elim
open scoped Classical BigOperators
variable {F : Type} [Field F] [CharP F 2]

private theorem clean (η:BF64 →+* F) (w A b c l:F) (i:ℕ) (t v:Vec)
    (eq:η (nn i)*(A*ev η w vk)^2+η (vv i)*l+η (tt i)*(η tt5*(A*ev η w p4v)^2)+η (zz i)=l*c+b^2)
    (et:A^2*ev η w t=b^2) (evv:A*ev η w v=c):
    ev η w (am i t)*A^2+ev η w v*(A*l)+η (vv i)*l=η (zz i):=by
 rw[am,ep,ep,ec,es,ec,es,map_mul]
 rw[←et,←evv] at eq
 rw[←sub_eq_zero]
 linear_combination eq + CharTwo.add_self_eq_zero (A^2*ev η w t+l*(A*ev η w v)-η (zz i))
theorem noLow (η:BF64 →+* F) (α β:F) (P:F[X]) (pd:P.natDegree<32)
 (low:(linear η coV32+P).natDegree<=0 ∨ ∃ μ lam:F,
   (linear η coW32+(C β)^2*linear η coN32+C μ*linear η coT32+C lam*linear η coV32+
      P^2+C (η coh32+lam)*P).natDegree<=0)

 (A w:F) (be:β=A*ev η w vk)
 (ep1:A^2*ev η w p1sq=(P.coeff 2)^2)
 (ep2:A*ev η w p2v=P.coeff 4)
 (ep3:A*ev η w p3v=P.coeff 8)
 (ep4:A*ev η w p4v=P.coeff 16):False:=by
 rcases low with low|⟨μ,lam,low⟩
 · have e (i:ℕ):P.coeff (2^i)=η (vv i):=by
     have t:(linear η coV32+P).coeff (2^i)=0:=coeff_eq_zero_of_natDegree_lt (low.trans_lt (by positivity))
     rw[coeff_add,uek] at t
     rw[eq_neg_of_add_eq_zero_right t,CharTwo.neg_eq];rfl
   exact noV η w A (ep2.trans (e 2)) (ep3.trans (e 3)) (ep4.trans (e 4))
 let l:=η coh32+lam
 have eq (i:ℕ):η (nn i)*β^2+η (vv i)*l+η (tt i)*μ+η (zz i)=l*P.coeff (2^i)+(P^2).coeff (2^i):=by
   have e: (linear η coW32+(C β)^2*linear η coN32+C μ*linear η coT32+C lam*linear η coV32+
      P^2+C (η coh32+lam)*P).coeff (2^i)=0:=coeff_eq_zero_of_natDegree_lt (low.trans_lt (by positivity))
   rw[←map_pow] at e
   simp only[coeff_add,coeff_C_mul,uek] at e
   unfold nn tt zz vv l
   rw[map_add,map_mul]
   linear_combination e+CharTwo.add_self_eq_zero (η coh32*η (atIndex coV32 i)-(η coh32+lam)*P.coeff (2^i)-(P^2).coeff (2^i))
 have sq (i:ℕ):(P^2).coeff (2^(i+1))=(P.coeff (2^i))^2:=by
   rw[pow_succ];exact rect75.Trunc.csq P _
 have ep5:P.coeff (2^5)=0:=coeff_eq_zero_of_natDegree_lt pd
 have m:μ=η tt5*(A*ev η w p4v)^2:=by
   have q:=eq 5
   rw[ep5,sq 4,show nn 5=0 by decide +kernel,show vv 5=0 by decide +kernel,
      show zz 5=0 by decide +kernel,map_zero,zero_mul,zero_mul,zero_add,zero_add,add_zero,mul_zero,zero_add] at q
   have g:η (tt 5)*η tt5=1:=by rw[←map_mul,show tt 5*tt5=1 from invT,map_one]
   rw[ep4,←show η (tt 5)*μ=P.coeff 16 ^ 2 from q,←mul_assoc,mul_comm (η tt5),g,one_mul]
 rw[be,m] at eq
 have t0:=eq 0
 have top:(P^2).coeff (2^0)=0:=by
    by_contra bad
    obtain ⟨j,hj,_⟩:=uiL P 1 (2^0) bad
    omega
 rw[top,add_zero] at t0
 have t1:=eq 1
 have t2:=eq 2
 have t3:=eq 3
 have t4:=eq 4
 rw[sq 0] at t1
 rw[sq 1] at t2
 rw[sq 2] at t3
 rw[sq 3] at t4
 exact annihilate η w A l (P.coeff 1) (P.coeff 2) ep1
   (clean η w A _ _ l 2 p1sq p2v t2 ep1 ep2)
   (clean η w A _ _ l 3 (sqr p2v) p3v t3 (by rw[es,←mul_pow,ep2];rfl) ep3)
   (clean η w A _ _ l 4 (sqr p3v) p4v t4 (by rw[es,←mul_pow,ep3];rfl) ep4)
   t0 t1
end ProximityPrize.SubmissionBinaryLower.ucG.gap32c

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.ucG.gap32c
open Polynomial umz ucw uoI rect75.Elim
open scoped Classical BigOperators
variable {F : Type} [Field F] [CharP F 2]

private theorem normal (η:BF64 →+* F) (w A u v b:F) (s:BF64) (t r:Vec)
 (step:allz (plus (sqr t) (plus (mulv y16 r) [s])))
 (wb:b=A*w^16) (uv:u^2=b*v+A^2*η s) (vl:v=A*ev η w r):u=A*ev η w t:=by
 have e:=agree η w step
 rw[es,ep,rect75.Elim.em,pow16,e1] at e
 apply sub_eq_zero.mp
 apply eq_zero_of_pow_eq_zero (n:=2)
 rw[sub_eq_add_neg,CharTwo.neg_eq,add_pow_char _ _ 2,uv,wb,vl,mul_pow,e]
 linear_combination CharTwo.add_self_eq_zero (A^2*(w^16*ev η w r+η s))
private theorem recover (η:BF64 →+* F) (A w u α β r:F) (i:ℕ) (t:Vec)
 (ax:α=A*η lt6) (bx:β=A*ev η w vk)
 (uq:u=α*η (atIndex low5 i)+β*η (atIndex coT32 i)+r) (ut:u=A*ev η w t):
 A*ev η w (plus t (adj i))=r:=by
 rw[ep,adj,ep,e1,ec,map_mul,mul_add,←ut,uq,ax,bx]
 linear_combination CharTwo.add_self_eq_zero (A*η lt6*η (atIndex low5 i)+A*ev η w vk*η (atIndex coT32 i))
theorem ban [IsAlgClosed F] (η:BF64 →+* F) (α β:F) (P:F[X]) (pd:P.natDegree<32)
 (low:(linear η coV32+P).natDegree<=0 ∨ ∃ μ lam:F,
   (linear η coW32+(C β)^2*linear η coN32+C μ*linear η coT32+C lam*linear η coV32+
      P^2+C (η coh32+lam)*P).natDegree<=0)
 (cs:Fin 7→F) (eq:∀ i,cs i=α*η (atIndex low5 i.val)+β*η (atIndex coT32 i.val)+P.coeff (2^i.val))

 (nz:cs 6≠0) (b:F)
 (h1:(cs 1)^2=b*cs 2+(cs 6)^2*η sig1)
 (h2:(cs 2)^2=b*cs 3+(cs 6)^2*η sig2)
 (h3:(cs 3)^2=b*cs 4+(cs 6)^2*η sig3)
 (h4:(cs 4)^2=b*cs 5+(cs 6)^2*η sig4)
 (h5:(cs 5)^2=b*cs 6+(cs 6)^2*η sig5)
:False:=by
 let A:=cs 6
 obtain ⟨w,we⟩:=IsAlgClosed.exists_pow_nat_eq (b/A) (n:=16) (by decide)
 have wb:b=A*w^16:=by rw[we,mul_div_cancel₀ _ nz]
 have p6:P.coeff (2^(6:Fin 7).val)=0:=coeff_eq_zero_of_natDegree_lt (by exact pd.trans_le (by decide))
 have p5:P.coeff (2^(5:Fin 7).val)=0:=coeff_eq_zero_of_natDegree_lt pd
 have ax:α=A*η lt6:=by
   have g:=eq 6
   rw[p6,show atIndex coT32 (6:Fin 7).val=0 by decide +kernel,map_zero,mul_zero,add_zero,add_zero] at g
   change A=α*η (atIndex low5 6) at g
   rw[g,mul_assoc,←map_mul,invL,map_one,mul_one]
 have l6:cs 6=A*ev η w q6:=by simp [q6,e1,A]
 have l5:=normal η w A (cs 5) (cs 6) b sig5 q5 q6 chkq5 wb h5 l6
 have l4:=normal η w A (cs 4) (cs 5) b sig4 q4 q5 chkq4 wb h4 l5
 have l3:=normal η w A (cs 3) (cs 4) b sig3 q3 q4 chkq3 wb h3 l4
 have l2:=normal η w A (cs 2) (cs 3) b sig2 q2 q3 chkq2 wb h2 l3

 have bx:β=A*ev η w vk:=by
   have g:=eq 5
   rw[p5,add_zero] at g
   have f:β*η (atIndex coT32 5)=cs 5+α*η (atIndex low5 5):=by
     change cs 5=α*η (atIndex low5 5)+β*η (atIndex coT32 5) at g
     rw[g,add_comm (α*_ ),add_assoc,CharTwo.add_self_eq_zero,add_zero]
   have m:=congrArg (fun x=>x*η tt5) f
   rw[mul_assoc,←map_mul,invT,map_one,mul_one] at m
   rw[m,vk,ec,ep,e1,map_mul,l5,ax];ring
 have ep1:A^2*ev η w p1sq=(P.coeff 2)^2:=by
   have g:cs 1=α*η (atIndex low5 1)+β*η (atIndex coT32 1)+P.coeff 2:=eq 1
   have f:P.coeff 2=cs 1+A*ev η w (adj 1):=by
     rw[adj,ep,e1,ec,map_mul,g,ax,bx]
     linear_combination -CharTwo.add_self_eq_zero (A*η lt6*η (atIndex low5 1)+A*ev η w vk*η (atIndex coT32 1))
   change (cs 1)^2=b*cs 2+A^2*η sig1 at h1
   rw[f,add_pow_char _ _ 2,p1sq,ep,ep,rect75.Elim.em,pow16,e1,es,h1,l2,wb]
   ring
 exact noLow η α β P pd low A w bx ep1
   (recover η A w (cs 2) α β _ 2 q2 ax bx (eq 2) l2)
   (recover η A w (cs 3) α β _ 3 q3 ax bx (eq 3) l3)
   (recover η A w (cs 4) α β _ 4 q4 ax bx (eq 4) l4)
end ProximityPrize.SubmissionBinaryLower.ucG.gap32c

set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace ProximityPrize.SubmissionBinaryLower.ucG.gap32c
open Polynomial umz ucw uoI rect75.Elim
open scoped Classical BigOperators
variable {F : Type} [Field F] [CharP F 2]
private theorem scaled {p:F[X]} (a:F) (h:Sparse p):Sparse (C a*p):=by
 intro i hi nz
 rw[coeff_C_mul] at nz
 exact h i hi (right_ne_zero_of_mul nz)
private theorem d256 (Q:F[X]) (n:ℕ):
 (Q^256).coeff (2^(n+8))=(Q.coeff (2^n))^256:=by
 rw[pow_add,show (256:ℕ)=2^8 by decide,<-map_iterateFrobenius_expand 2,coeff_map,
   coeff_expand_mul (by positivity),iterateFrobenius_def]
private theorem d128 (Q:F[X]) (n:ℕ):
 (Q^128).coeff (2^(n+7))=(Q.coeff (2^n))^128:=by
 rw[pow_add,show (128:ℕ)=2^7 by decide,<-map_iterateFrobenius_expand 2,coeff_map,
   coeff_expand_mul (by positivity),iterateFrobenius_def]

private theorem cancel (x x0 y z b:F) (h:x^256+x0^256*z^128+b^128*y^128=0):
 x^2=b*y+x0^2*z:=by
 apply sub_eq_zero.mp
 apply eq_zero_of_pow_eq_zero (n:=128)
 rw[sub_eq_add_neg,CharTwo.neg_eq,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,
   add_pow_char_pow _ _ 2,mul_pow,mul_pow,←pow_mul,←pow_mul]
 rw[add_comm (b^(2^7)*_),←add_assoc];exact h
theorem height78 [IsAlgClosed F] (η:BF64 →+* F) (α β:F) (P:F[X]) (pd:P.natDegree<32)
 (low:(linear η coV32+P).natDegree<=0 ∨ ∃ μ lam:F,
   (linear η coW32+(C β)^2*linear η coN32+C μ*linear η coT32+C lam*linear η coV32+
      P^2+C (η coh32+lam)*P).natDegree<=0)
 (cs:Fin 7→F) (eq:∀ i,cs i=α*η (atIndex low5 i.val)+β*η (atIndex coT32 i.val)+P.coeff (2^i.val))
 (nz:cs 6≠0):
 let Q:=∑ i:Fin 7,C (cs i)*Polynomial.X^(2^i.val)
 ∃ a b:F,512<=(Q^256+C a*linear η high5+C b*Q^128).natDegree ∧
          (Q^256+C a*linear η high5+C b*Q^128).natDegree<=4096:=by
 intro Q
 have qc (i:Fin 7):Q.coeff (2^i.val)=cs i:=by
   unfold Q
   rw[finsetSum_coeff,Finset.sum_eq_single i]
   · rw[coeff_C_mul,coeff_X_pow,if_pos rfl,mul_one]
   · intro j _ hj
     have h:(2:ℕ)^j.val≠2^i.val:=fun t=>hj (Fin.ext (Nat.pow_right_injective (by decide:1<(2:ℕ)) t))
     simp [coeff_C_mul,coeff_X_pow,h,Ne.symm h]
   · simp
 have qs:Sparse Q:=by
   intro n hn h
   by_contra k
   apply h
   unfold Q
   rw[finsetSum_coeff]
   apply Finset.sum_eq_zero
   intro j _
   have m:n≠2^j.val:=fun t=>k ⟨_,t⟩
   simp [coeff_C_mul,coeff_X_pow,m,Ne.symm m]
 have qd:Q.natDegree<=64:=by
   apply natDegree_sum_le_of_forall_le
   intro i hi
   apply (natDegree_C_mul_le _ _).trans
   rw[natDegree_X_pow]
   exact Nat.pow_le_pow_right (by decide:0<(2:ℕ)) (show i.val<=6 by omega)
 let b:=((cs 5)^2+(cs 6)^2*η sig5)/(cs 6)
 let D:=Q^256+C ((cs 6)^256)*linear η high5+C (b^128)*Q^128
 refine ⟨(cs 6)^256,b^128,?_⟩
 change 512<=D.natDegree ∧ D.natDegree<=4096
 have cof (i:Fin 7) (j:Fin 7) (e:j.val=i.val+1) (a:BF64) (ae:a^128=atIndex high5 (i.val+8)):
   D.coeff (2^(i.val+8))=(cs i)^256+(cs 6)^256*(η a)^128+b^128*(cs j)^128:=by
   have hj:(Q^128).coeff (2^(i.val+8))=(cs j)^128:=by
     rw[show i.val+8=j.val+7 by omega,d128,qc]
   unfold D
   rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,hj,d256,qc,uek,←ae,map_pow]
 have high:D.coeff 8192=0:=by
   have h:=cof 5 6 rfl sig5 sig5ok
   change D.coeff 8192=_ at h
   have eqb:b*cs 6=(cs 5)^2+(cs 6)^2*η sig5:=div_mul_cancel₀ _ nz
   rw[h,←mul_pow,eqb,show (128:ℕ)=2^7 by decide,add_pow_char_pow _ _ 2,mul_pow,←pow_mul,←pow_mul]
   exact CharTwo.add_self_eq_zero _
 constructor
 · by_contra! hi
   apply ban η α β P pd low cs eq nz b
   · apply cancel
     rw[←cof 1 2 rfl sig1 sig1ok]
     exact coeff_eq_zero_of_natDegree_lt (hi.trans_le (by decide))
   · apply cancel
     rw[←cof 2 3 rfl sig2 sig2ok]
     exact coeff_eq_zero_of_natDegree_lt (hi.trans_le (by decide))
   · apply cancel
     rw[←cof 3 4 rfl sig3 sig3ok]
     exact coeff_eq_zero_of_natDegree_lt (hi.trans_le (by decide))
   · apply cancel
     rw[←cof 4 5 rfl sig4 sig4ok]
     exact coeff_eq_zero_of_natDegree_lt (hi.trans_le (by decide))
   · apply cancel
     rw[←cof 5 6 rfl sig5 sig5ok]
     exact coeff_eq_zero_of_natDegree_lt (hi.trans_le (by decide))

 have top:D.coeff 16384=0:=by
   have dh:(Q^128).natDegree<16384:=by rw[natDegree_pow];omega
   have hv:(Q^256).coeff 16384=(cs 6)^256:=(d256 Q 6).trans (congrArg (·^256) (qc 6))
   have hh:(linear η high5).coeff 16384=1:=by
      change (linear η high5).coeff (2^14)=_
      rw[uek,show atIndex high5 14=1 by decide +kernel,map_one]
   unfold D
   rw[coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,hv,hh,coeff_eq_zero_of_natDegree_lt dh,mul_one,
     mul_zero,add_zero,CharTwo.add_self_eq_zero]
 have dD:D.natDegree<=16384:=by
   have ht:=udv η high5 14 uhw.1 uhw.2
   exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
     (max_le (by rw[natDegree_pow];omega) ((natDegree_C_mul_le _ _).trans ht.le)))
     ((natDegree_C_mul_le _ _).trans (by rw[natDegree_pow];omega)))
 have sp:Sparse D:=((show Sparse (Q^256) from qs.twist 8).add (scaled _ (ueW η high5))).add
   (scaled _ (qs.twist 7))
 by_contra! large
 have dn:D≠0:=by intro z;rw[z,natDegree_zero] at large;omega
 have ne:D.coeff D.natDegree≠0:=by rw[coeff_natDegree];exact leadingCoeff_ne_zero.mpr dn
 obtain ⟨k,hk⟩:=sp _ (by omega) ne
 by_cases kl:k<=12
 · have:=Nat.pow_le_pow_right (by decide:0<2) kl;omega
 by_cases kh:15<=k
 · have:=Nat.pow_le_pow_right (by decide:0<2) kh;omega
 rcases (show k=13 ∨ k=14 by omega) with rfl|rfl
 · apply ne;rw[hk];exact high
 apply ne;rw[hk];exact top
end ProximityPrize.SubmissionBinaryLower.ucG.gap32c
