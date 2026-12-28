import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Rates85EdgePrice70
import ProximityPrize.SubmissionBinaryLower.Rates85LocalWide71PriceProofP6463x341r1gen71
import ProximityPrize.SubmissionBinaryLower.Rates85OuterBand72
import ProximityPrize.SubmissionBinaryLower.Rates85PayCore85
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.uvB
namespace ProximityPrize.SubmissionBinaryLower.uAoc
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
def AfY:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1261226765088) (.sub xv0 xv1)) (.mul (1261226765088) xv1)) (.mul (-1186755644160) xv2)) (.mul (415232635932) xv3)) (.mul (567549738372) (.sub xv4 xv5))) (.mul (-982782374304) xv6)) (.mul (-260005554148) (.sub xv7 xv5))) (.mul (69611097696) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (10368723011) xv11)) (.mul (-286442990784) xv12)) (.mul (39413336409) xv13)) (.mul (21464940858) xv14)) xk0
def AfZ:FQ.R:=.le (.mul (-3) (.k 16)) xv14
def Af0:FQ.R:=.le (.mul (-6) (.k 16)) xv14
def Agd:FQ.R:=.le (.mul (4) (.k 16)) xv13
def Agj:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (1261226765088) (.sub xv0 xv1)) (.mul (1261226765088) xv1)) (.mul (-1186755644160) xv2)) (.mul (415232635932) xv3)) (.mul (567549738372) (.sub xv4 xv5))) (.mul (-982782374304) xv6)) (.mul (-260005554148) (.sub xv7 xv5))) (.mul (69611097696) (.sub (.add (.sub xv8 xv9) (.mul (2) xv10)) (.mul (2) xv5)))) (.mul (10368723011) xv11)) (.mul (39413336409) xv12)) (.mul (21464940858) xv13)) xk0
def Agk:FQ.R:=.le (.neg (.k 16)) xv12
def Agl:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14
def Agm:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv8 (.mul (2) xv12)) xv7) xv4)) xv15
def Agn:FQ.R:=.le (.mul (2) (.k 16)) xv13
def Ago:FQ.R:=.le (.mul (0) (.k 16)) xv14
def Agr:FQ.R:=.le (.sub xv15 (.k 16)) xv13
def Ags:FQ.R:=.le (.mul (6) (.k 16)) xv14
def Agt:FQ.R:=.le xv15 (.sub (.mul (4) xv12) (.k 16))
def Agu:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul (2) xv15)) xv14
def Agv:FQ.R:=.le (.mul (-2) (.k 16)) xv14
def Aii:Int:=675238190080
def Aij:Int:=118240009227
def Aik:Int:=64394822574
def Ail:Int:=417666586176
def Aim:Int:=208833293088
def Aio:Int:=10368723011
def Aip:Int:=69611097696
def Aiq:Int:=139222195392
def Air:Int:=31106169033
def Ais:Int:=39413336409
def Ait:Int:=21464940858
def Aiv:Int:=1658020564384
def AiD:Int:=1340299138848
def AiI:Int:=2948347122912
def AiU:Int:=4974061693152
def AiW:Int:=104778472364
def Ai1:Int:=168321988832
def Ai6:Int:=982782374304
def Ajf:Int:=504965966496
def Ajg:Int:=1597870742752
def Ajh:Int:=798935371376
def Aji:Int:=348055488480
def Ajj:Int:=-1597870742752
def Ajk:Int:=367694005856
def AjN:Int:=2088332930880
def AjO:Int:=1044166465440
def AjP:Int:=321974112870
def AjQ:Int:=446766379616
def AjR:Int:=197066682045
def AjS:Int:=2233831898080
def AjT:Int:=107324704290
def AjU:Int:=696110976960
def AjV:Int:=311424476949
def Akk:Int:=307544184224
def Akl:Int:=591200046135
def Akm:Int:=2936522054368
def Akn:Int:=3952002284096
def Ako:Int:=841609944160
def Akp:Int:=354348205664
def Akq:Int:=-31106169033
def Akr:Int:=859314172160
def Aks:Int:=1186755644160
def Akt:Int:=309969487277
def AkI:Int:=14741735614560
def AkJ:Int:=3996216396864
def AkK:Int:=155530845165
def AkL:Int:=1198403057064
def AkM:Int:=1594716984064
def AkN:Int:=-51843615055
def Ale:Int:=278444390784
def Alf:Int:=4913911871520
def Alg:Int:=1332072132288
def Alh:Int:=-1815370146639
def AlH:Int:=-103808158983
def AlI:Int:=2112313930688
def AlJ:Int:=26194618091
def AlK:Int:=5290579594752
def AlL:Int:=859328972352
def AlM:Int:=286442990784
def AlN:Int:=160094982272
def AlO:Int:=1757965725024
def AlP:Int:=829010282192
def AlQ:Int:=2125659730880
def AlR:Int:=-3071815325056
def AmI:Int:=163720736000
def AmJ:Int:=103808158983
def AmK:Int:=929908461831
def AmL:Int:=3719633847324
def AmM:Int:=1261226765088
def AmN:Int:=159895814181
def AmO:Int:=51843615055
def AmP:Int:=698304036736
def AmQ:Int:=1945926231232
def AmR:Int:=-4793612228256
def AmS:Int:=2025714570240
def AmT:Int:=-311424476949
def AmU:Int:=223383189808
def AmV:Int:=84160994416
def AnL:Int:=769647939433
def AnM:Int:=514443187936
def AnN:Int:=2336412513152
def AnO:Int:=1969746113181
def AnP:Int:=2279660420416
def AnQ:Int:=1018433655328
def AnR:Int:=276074267773
def AnS:Int:=1936464955168
def AnT:Int:=1350476380160
def AnU:Int:=843560178912
def AnV:Int:=128789645148
def AnW:Int:=1022059409056
def AnX:Int:=2119336840720
def AnY:Int:=1296649448688
def AnZ:Int:=1573979538042
@[reducible] def ApN:List FQ.C:=[⟨[An,AV,Av,Bc,V6,SE,.le (.sub (.mul (4) xv5) (.mul (2) (.add xv6 xv1))) xv7,.le xv7 (.mul (3) (.k 16)),De],[16,8,2,2,4,-2,1,1,6]⟩]
theorem ApO:FQ.allOk 8 ApN=true:=by decide +kernel
@[reducible] def ApR:List FQ.C:=[⟨[Agj,Aq,An,Av,Ay,A2,Al,Iv,Ak,Aa,Ar,As],[1,Aio,Ale,AmI,Aiq,Aiq,Akk,Aip,Aii,-415232635932,Ais,Ait]⟩,⟨[Agj,Aq,Agk,An,Av,Ay,A2,Al,Iv,Ak,QX,WN],[1,Aio,Ais,Ale,AmI,Aiq,Aiq,Akk,Aip,Aii,AlH,Ait]⟩,⟨[Agj,Aq,Agk,An,Av,Ay,A2,Al,Iv,Ak,Q7,W5],[1,Aio,Ais,Ale,AmI,Aiq,Aiq,Akk,Aip,Aii,AlH,Ait]⟩,⟨[Agj,Aq,Agk,An,Av,Ay,A2,Al,Iv,Ak,YK,W5],[1,Aio,Ais,Ale,AmI,Aiq,Aiq,Akk,Aip,Aii,AmJ,Ait]⟩,⟨[Agj,Aq,Agk,An,Ao,Af,A2,FS,AM,KI,Ae,GJ,Zt,WE,XJ],[3,Air,Aij,3033700408684,544597533116,544597533116,Ail,106142116356,186539617428,Aim,1275734683660,102691176732,7509193966,Aik,1672612439252]⟩,⟨[Agj,Aq,Agk,AP,An,A2,AM,Iv,Ae,A0,Am,Zt,Xq],[1,Aio,Ais,809859132640,451367632448,Aiq,Ai1,Aip,172923241664,506916201248,Akk,141887434593,Ait]⟩,⟨[Agj,Aq,Agk,AP,An,A2,AM,Iv,Ae,A0,Am,Zg,UW],[1,Aio,Ais,809859132640,451367632448,Aiq,Ai1,Aip,172923241664,506916201248,Akk,120422493735,Ait]⟩]
theorem ApS:FQ.allOk 14 ApR=true:=by decide +kernel
@[reducible] def ApT:List FQ.C:=[⟨[AfY,Aq,AP,An,AA,A2,Iv,V3,S1,Rd,As,AfZ,AK,A5,TE],[1,Aio,Ai6,AmM,153772092112,AmU,Aip,21101193440,-153772092112,103444411565,Ais,Ait,Aks,AmV,AlP]⟩,⟨[AfY,Aq,AP,Ag,A2,KI,Th,S1,Sw,Rd,As,AfZ,AK,A5,JC],[3,Air,108888132448,713799259584,670149569424,Aim,1499159851616,3366013709088,AkM,AmT,Aij,Aik,2846467672896,252482983248,AiD]⟩,⟨[AfY,Aq,Aaf,AP,An,AA,A2,Iv,V3,S1,Rf,Af0,AK,A5,TM],[1,Aio,Ais,Ai6,AmM,153772092112,AmU,Aip,21101193440,-153772092112,103444411565,Ait,Aks,AmV,AlP]⟩,⟨[AfY,Aq,Aaf,AP,Ag,A2,KI,Th,S1,Sw,Z6,Af0,AK,A5,JC],[3,Air,Aij,108888132448,713799259584,670149569424,Aim,1499159851616,3366013709088,AkM,AjV,Aik,2846467672896,252482983248,AiD]⟩,⟨[AfY,Aaf,AP,An,Ag,A3,Ao,Af,A2,Ai,Iv,Abd,V3,Agl,GI],[1,Ais,Ai6,426149092532,321850492464,152800817932,174145790716,174145790716,Aiq,Ai1,Aip,Aio,687305682107,Ait,481689974940]⟩,⟨[AfY,Aaf,AP,An,Av,AA,Ao,Af,A2,FS,Iv,Abd,V3,AG,Agl,U5],[15,Akl,AkI,AkJ,Akm,Akn,AiU,AiU,AjN,Ako,AjO,AkK,5446110439917,607934348961,AjP,4793612228256]⟩,⟨[AfY,Aaf,AP,An,Ao,Af,A2,Ai,Iv,Abd,Ah,GW,TK,QX,Af0],[3,Aij,2533047389143,AlI,Aii,Aii,Ail,Ajf,Aim,Air,Akp,828222803319,AnL,AlJ,Aik]⟩,⟨[AfY,Aaf,AP,An,Ag,Ao,Af,A2,Ai,Iv,GW,QX,Yk,Sv,Af0],[3,Aij,AiI,AlI,Akp,Aii,Aii,Ail,Ajf,Aim,Ajg,AlJ,AnL,Akq,Aik]⟩,⟨[AfY,Aaf,AP,An,Ag,Ao,Af,A2,Ai,Iv,GW,QX,Sy,Yx,Af0],[3,Aij,AiI,AlI,Akp,Aii,Aii,Ail,Ajf,Aim,Ajg,AlJ,-759279216422,Aio,Aik]⟩,⟨[AfY,Aaf,AP,An,Ag,Ao,Af,A2,Ai,Iv,QX,ZD,ZC,GI,Af0],[3,Aij,AiI,AnM,Akp,Aii,Aii,Ail,Ajf,Aim,AlJ,AnN,Air,Ajg,Aik]⟩,⟨[AfY,Aaf,AP,An,Av,AA,Ao,Af,A2,FS,Iv,QX,ZD,ZC,U5,Af0],[15,Akl,AkI,AkJ,Akm,Akn,AiU,AiU,AjN,Ako,AjO,AmK,AlK,AkK,4793612228256,AjP]⟩,⟨[AfY,AP,An,Ao,Af,A2,Ai,Iv,Abd,Ah,GW,TK,Q7,As,Af0],[3,2533047389143,AlI,Aii,Aii,Ail,Ajf,Aim,Air,Akp,828222803319,AnL,AlJ,Aij,Aik]⟩,⟨[AfY,Aaf,AP,An,A2,Ai,Iv,Abd,Ah,GW,TK,AT,YK,Af0],[1,Ais,AnO,AnP,Aiq,Ai1,Aip,Aio,AnQ,AnR,31469916451,Aii,AmJ,Ait]⟩,⟨[AfY,Aaf,AP,An,A2,Ai,Iv,Abd,Ah,GW,TK,AT,ZT,Af0],[1,Ais,AnO,AnP,Aiq,Ai1,Aip,Aio,AnQ,AnR,31469916451,Aii,AmJ,Ait]⟩,⟨[AfY,Aaf,AP,An,A2,Ai,Iv,Abd,Ah,GW,TK,AT,Z6,Af0],[1,Ais,AnO,AnP,Aiq,Ai1,Aip,Aio,AnQ,AnR,31469916451,Aii,AmJ,Ait]⟩,⟨[AfY,Aq,AP,An,Ao,Af,A2,Ai,Iv,Ah,Ac,Sw,Agn,Ago,N3],[3,Air,1704824585824,AlI,Aii,Aii,Ail,Ajf,Aim,Akp,AiW,AlL,Aij,Aik,Ajg]⟩,⟨[AfY,Aq,An,Ay,A2,Al,Iv,Ac,Sw,Agd,Ags,AK,CM],[1,Aio,Ale,814460385472,Aiq,Ai6,Aip,-415232635932,AlM,Ais,Ait,Aks,Aii]⟩,⟨[AfY,Aq,AP,An,Ap,Iv,Ac,Sw,Agd,Ags,AK,Dw,AN,BT],[1,Aio,Ai6,AmM,Aiq,Aip,567549738372,AlM,Ais,Ait,Aks,Akk,AjQ,Ai6]⟩,⟨[AfY,Aq,AP,Ao,Af,Ap,AQ,Iv,Ac,Sw,Agd,Ags,AK,AN,AU],[3,Air,AnT,Aii,Aii,Ail,Ajg,Aim,AiW,AlL,Aij,Aik,Akr,AiD,AlO]⟩,⟨[AfY,Aq,AP,An,AM,A1,KI,Ac,Sw,Agd,Ags,AK,AW,AZ,F8],[1,Aio,Ai6,Ale,Aii,Akk,Aip,260005554148,AlM,Ais,Ait,Aks,AnU,Aiq,Aip]⟩,⟨[AfY,Aq,AP,An,Ao,Af,Ap,Iv,Ac,Sw,Agd,Ags,Ab,AN,BE],[3,Air,AnT,AlO,Aii,Aii,Ail,Aim,AiW,AlL,Aij,Aik,Akr,AiD,Ajg]⟩,⟨[AfY,Aq,AP,Av,Ao,Af,A2,FS,Iv,V3,Ii,Aj,S1,Q7,As,Af0],[3,Air,2156683405728,597410493792,1789002576544,205675142176,Ail,Ai1,Aim,1060642439680,791663717184,6316301824,-959985706016,187244952731,Aij,Aik]⟩,⟨[AfY,Aq,Aaf,AP,Av,Ao,Af,Ap,Iv,V3,Ii,S1,Q9,WV,AN,X7],[3,Air,Aij,AnS,312662977856,1847215340096,89249615072,Ail,Aim,898636752672,878982862512,-878982862512,172691761843,Aik,AiD,132899305232]⟩,⟨[AfY,Aq,Aaf,AP,An,Av,Ao,Af,AO,KI,V3,S1,Q9,WV,AZ,F8],[5,AmO,AjR,Alf,Alg,AmP,Aiv,Aiv,AjS,Aji,1763526531584,Ajj,Akt,AjT,AjU,AmQ]⟩,⟨[AfY,Aq,AP,An,Av,Ao,Af,A2,FS,Iv,V3,Ii,S1,Ra,As,Agv],[15,AkK,10789733330464,44214112768,Akm,8926063977248,AnW,AjN,Ako,AjO,AlK,Akn,AmR,AmK,Akl,AjP]⟩,⟨[AfY,Aq,Aaf,An,Ap,Iv,Sw,Rc,Ago,AN,Aei,X3,AK],[1,Aio,Ais,AmM,Aiq,Aip,AlM,AlH,Ait,AjQ,Aii,Ai6,Aks]⟩,⟨[AfY,Aq,Aaf,An,Ap,Iv,Ah,S1,Sw,Rc,Ago,AN,X3,Ab,FC],[1,Aio,Ais,AnS,Aiq,Aip,Aii,Aii,1636919370944,AlH,Ait,AjQ,Aiv,511517454080,Aii]⟩,⟨[AfY,Aq,Aaf,AP,Ag,Ap,Iv,Sw,Rc,Ago,AN,Tw,Aei,AU],[1,Aio,Ais,Ai6,Aks,Aiq,Aip,AlM,AlH,Ait,AjQ,Ai6,Aii,2447982409248]⟩,⟨[AfY,Aq,Aaf,AP,Av,Ag,Ao,Af,KI,S1,Sw,Rc,Ago,AN,TR,AZ],[1,Aio,Ais,Ai6,1235394742752,317363442912,526196736000,526196736000,Aip,Aip,425665186176,159290209017,Ait,AjQ,972963115616,Aiq]⟩,⟨[AfY,Aq,Aaf,AP,Av,Ao,Af,Ap,KI,S1,Sw,Rc,Ago,AN,TR,X3],[1,Aio,Ais,771206745696,494880042624,420408921696,420408921696,Aiq,Aip,Aip,425665186176,106396301865,Ait,AjQ,655599672704,211575628608]⟩,⟨[AfY,Aq,Aaf,AP,Av,Ao,Af,Ap,KI,V3,S1,Rc,Ago,AN,TR,Aar],[1,Aio,Ais,2252236145952,1552758185664,AnU,AnU,Aiq,Aip,843788585472,-565115788128,317971930473,Ait,AjQ,655599672704,634726885824]⟩,⟨[AfY,Aq,Aaf,AP,An,Av,Ao,Af,AO,KI,V3,S1,Rc,Ago,AZ,F8],[5,AmO,AjR,Alf,Alg,AmP,Aiv,Aiv,AjS,Aji,1763526531584,Ajj,Akt,AjT,AjU,AmQ]⟩]
theorem ApU:FQ.allOk 15 ApT=true:=by decide +kernel
@[reducible] def ApV:List FQ.C:=[⟨[AfY,Aq,AP,An,AA,FS,Iv,Th,S1,Sw,Rd,As,AfZ,AK,AZ],[3,Air,AnX,AnY,14549896720,AjQ,Aim,AlP,AmS,AkM,AmT,Aij,Aik,3113500552864,Ail]⟩,⟨[AfY,Aq,AA,A2,Iv,Th,S1,Sw,Rd,As,AfZ,AK,A5,GG,Adj],[1,Aio,364662136840,AmU,Aip,Aiq,474784538792,679123286800,-159139768525,Ais,Ait,764975554704,AmV,421780089456,221326438168]⟩,⟨[AfY,Aq,AP,An,Ap,Iv,S1,AS,Sw,Rd,As,AfZ,Ab,FC,AN],[3,Air,AiI,AlQ,Ail,Aim,Ajk,Aiv,AkM,AmT,Aij,Aik,AlR,Ajk,AiD]⟩,⟨[AfY,Aq,Aaf,AP,An,AA,FS,Iv,Th,S1,Sw,Z6,Af0,AK,AZ],[3,Air,Aij,AnX,AnY,14549896720,AjQ,Aim,AlP,AmS,AkM,AjV,Aik,3113500552864,Ail]⟩,⟨[AfY,Aq,Aaf,AA,A2,Iv,Th,S1,Sw,Z6,Af0,AK,A5,GG,Adn],[1,Aio,Ais,364662136840,AmU,Aip,Aiq,474784538792,679123286800,159139768525,Ait,764975554704,AmV,421780089456,221326438168]⟩,⟨[AfY,Aq,Aaf,AP,An,Ap,Iv,S1,AS,Sw,Z6,Af0,Ab,FC,AN],[3,Air,Aij,AiI,AlQ,Ail,Aim,Ajk,Aiv,AkM,AjV,Aik,AlR,Ajk,AiD]⟩,⟨[AfY,Aq,Aaf,AP,An,A2,FS,Iv,KI,Th,S1,AS,Sw,Z8,Af0],[3,Air,Aij,2543329958676,1720642566644,Ail,Ai1,77834462636,130998830452,405017164236,1177728334328,847986235912,AkM,AjV,Aik]⟩,⟨[AfY,Aaf,AP,Av,Ag,Ao,Af,Ap,Iv,Ii,S1,Sx,Sv,Agv,AN,Zq],[5,AjR,3316041128768,964102647200,265798610464,3255891307136,60149821632,AjU,Aji,Ajg,Ajj,Alh,AkN,AjT,AjS,Akt]⟩,⟨[AfY,AP,Av,Ag,Ao,Af,Ap,Iv,Ii,S1,Sx,Sv,Agv,AN,Q1,As],[5,3316041128768,964102647200,265798610464,3255891307136,60149821632,AjU,Aji,Ajg,Ajj,Alh,AkN,AjT,AjS,Akt,AjR]⟩,⟨[AfY,Aaf,AP,Av,AA,Ap,Iv,Th,AS,Sx,Sv,Agv,AN,Xy,Qy],[3,Aij,2362358547904,4542591348480,AlO,Ail,Aim,585988575008,AmS,-1515731496713,Akq,Aik,AiD,AjV,4619013467616]⟩,⟨[AfY,Aaf,AP,An,Ap,KI,S1,GB,Sx,Sv,Agv,AK,AN,Xy,ES],[5,AjR,863198696288,3277998363520,AjU,Aji,Aji,605627092384,4498990685361,AkN,AjT,5933778220800,AjS,519040794915,2839458990464]⟩,⟨[AfY,Aaf,AP,An,Av,Ao,Af,AO,KI,S1,Sx,Sv,Agv,AZ,F8,Zq],[5,AjR,Alf,Alg,AmP,Aiv,Aiv,AjS,Aji,Ajj,Alh,AkN,AjT,AjU,AmQ,Akt]⟩,⟨[AfY,AP,An,Av,Ao,Af,AO,KI,S1,Sx,Sv,Agv,AZ,F8,Q1,As],[5,Alf,Alg,AmP,Aiv,Aiv,AjS,Aji,Ajj,Alh,AkN,AjT,AjU,AmQ,Akt,AjR]⟩,⟨[AfY,Aaf,AP,An,AO,KI,Th,GB,Sx,Sv,Agv,AK,AZ,F8,Xy],[3,Aij,1916765383696,1094077991664,AiD,Aim,221295911120,405142914048,1563610815031,Akq,Aik,3560266932480,Ail,872721026448,AjV]⟩,⟨[AfY,Aaf,AP,An,Ao,Af,Ap,Iv,S1,Sx,Sv,Agv,Ab,FC,AN,Zq],[5,AjR,Alf,Alg,Aiv,Aiv,AjU,Aji,Ajj,Alh,AkN,AjT,-698304036736,Ajj,AjS,Akt]⟩,⟨[AfY,AP,An,Ao,Af,Ap,Iv,S1,Sx,Sv,Agv,Ab,FC,AN,Q1,As],[5,Alf,Alg,Aiv,Aiv,AjU,Aji,Ajj,Alh,AkN,AjT,-698304036736,Ajj,AjS,Akt,AjR]⟩,⟨[AfY,Aaf,AP,An,Ap,Iv,S1,AS,Sx,Sv,Agv,Ab,FC,AN,Xy],[3,Aij,AiI,AlQ,Ail,Aim,Ajk,Aiv,1563610815031,Akq,Aik,AlR,Ajk,AiD,AjV]⟩,⟨[AfY,Aaf,AP,An,Av,Ao,Af,A2,FS,Iv,Ii,S1,Sy,Yx,Agv,Zk],[15,Akl,10789733330464,44214112768,Akm,8926063977248,AnW,AjN,Ako,AjO,Akn,AmR,-5394266824862,AmO,AjP,AmK]⟩,⟨[AfY,AP,An,Ao,A2,FS,Iv,Th,Ii,S1,Sy,Yx,Agv,AK,Q3,As],[9,6065016234656,1252999758528,3515931450048,1252999758528,Ajf,626499879264,AnW,AlO,803246535648,34030014062,Air,193184467722,3143971930848,-55290568335,354720027681]⟩,⟨[AfY,Aaf,AP,An,AA,A2,FS,Iv,Th,S1,Sy,Yx,Agv,AK,XC],[3,Aij,AnX,AnY,292994287504,Ail,Ai1,Aim,AlP,AmS,AnZ,Aio,Aik,3391944943648,AjV]⟩,⟨[AfY,Aaf,AP,An,Ao,Af,Ap,Iv,S1,Sy,Yx,Agv,Ab,FC,AN,Zk],[15,Akl,AkI,AkJ,AiU,AiU,AjN,AjO,AmR,-5394266824862,AmO,AjP,-2094912110208,AmR,6701495694240,AmK]⟩,⟨[AfY,AP,An,Ap,Iv,S1,AS,Sy,Yx,Agv,Ab,FC,AN,Q3,As],[3,AiI,AlQ,Ail,Aim,Ajk,Aiv,AnZ,Aio,Aik,AlR,Ajk,AiD,AmT,Aij]⟩,⟨[AfY,Aaf,AP,An,Ap,Iv,S1,AS,Sy,Yx,Agv,Ab,FC,AN,XC],[3,Aij,AiI,AlQ,Ail,Aim,Ajk,Aiv,AnZ,Aio,Aik,AlR,Ajk,AiD,AjV]⟩,⟨[AfY,Aaf,AP,An,Ao,Af,A2,FS,Iv,Th,Ii,S1,AS,ZD,ZC,Agv],[3,Aij,2259096153196,605943489300,1114699077344,130998830452,Ail,Ai1,Aim,197400846270,491850123446,-67969573468,225137282014,66213559664,Air,Aik]⟩]
theorem ApW:FQ.allOk 15 ApV=true:=by decide +kernel
@[reducible] def ApZ:List FQ.C:=[⟨[AfY,Aq,AP,An,Av,AA,Ao,Af,A2,FS,Iv,V3,Ac,As,Agm,AcN,WV],[15,AkK,AkI,AkJ,Akm,Akn,AiU,AiU,AjN,Ako,AjO,AlK,AmL,Akl,AkL,AkL,AjP]⟩,⟨[AfY,Aq,AP,An,Ag,Ao,Af,A2,Ai,Iv,V3,Ac,As,AaM,AcN,WV],[3,Air,AiI,AnM,Akp,Aii,Aii,Ail,Ajf,Aim,AnN,AiW,Aij,Ajh,Ajh,Aik]⟩,⟨[AfY,Aq,AP,An,Av,AA,Ao,Af,A2,FS,Iv,V3,Ac,Agn,Agm,AcQ,Ago],[15,AkK,AkI,AkJ,Akm,Akn,AiU,AiU,AjN,Ako,AjO,AlK,AmL,Akl,AkL,AkL,AjP]⟩,⟨[AfY,Aq,AP,An,Ag,Ao,Af,A2,Ai,Iv,V3,Ac,Agn,AaM,AcQ,Ago],[3,Air,AiI,AnM,Akp,Aii,Aii,Ail,Ajf,Aim,AnN,AiW,Aij,Ajh,Ajh,Aik]⟩,⟨[AfY,Aq,AP,An,Av,AA,Ao,Af,A2,FS,Iv,V3,Ac,Agn,Agm,AcT,Ago],[15,AkK,AkI,AkJ,Akm,Akn,AiU,AiU,AjN,Ako,AjO,AlK,AmL,Akl,AkL,AkL,AjP]⟩,⟨[AfY,Aq,AP,Ag,Ao,Af,Ap,Iv,V3,Ac,Agn,AaM,AcT,Ago,PT,AN],[3,Air,3967756277344,Akr,Aii,Aii,Ail,Aim,4375230822016,AiW,Aij,1308639948592,1308639948592,Aik,1019409154432,AiD]⟩,⟨[AfY,Aq,AP,Ai,KI,V3,Ac,AcT,Agn,AaM,Ago,PT,AW,AZ,F8,Tt],[1,Aio,AnS,Aks,Aip,2236010539392,260005554148,630613382544,Ais,630613382544,Ait,953682580864,739989264544,Aiq,Aip,Aii]⟩,⟨[AfY,Aq,AP,An,Av,Ao,Af,Ay,A2,FS,Al,Iv,V3,Ac,Agr,Agm,Ags],[3,Air,2138743108340,475401673544,244259247292,832891535716,832891535716,1723518158800,Ail,472960036908,809604014572,Aim,86591101464,420085163636,Aij,Aij,Aik]⟩,⟨[AfY,Aq,AP,An,Ao,Af,Ap,Iv,Ac,Sw,Agd,AaM,Ags,AK,AN,Agt],[3,Air,AiI,AlN,Aii,Aii,Ail,Aim,AiW,AlL,Aij,Ajh,Aik,Akr,AiD,Ajh]⟩,⟨[AfY,Aq,AP,An,Ao,Af,Ap,Iv,Ac,Sw,Agd,AaM,Ags,Ab,AN,Agt],[3,Air,AiI,AlN,Aii,Aii,Ail,Aim,AiW,AlL,Aij,Ajh,Aik,Akr,AiD,Ajh]⟩,⟨[AfY,AP,An,Av,AA,Ao,Af,A2,FS,Iv,Abd,Ac,As,Agr,Yk,Agu,Agm],[15,AkI,AkJ,Akm,Akn,AiU,AiU,AjN,Ako,AjO,AkK,AmL,36745214811,554454831324,5446110439917,AjP,AkL]⟩,⟨[AfY,AP,An,Ao,Af,A2,FS,Iv,KI,Bk,Agr,Yk,Agu,AaM,Sv,AK,Agt],[3,AiI,AlN,622848953898,622848953898,Ail,Ai1,40511304256,Ai1,52389236182,Aij,AmN,Aik,Ajh,Akq,690992183328,551905717001]⟩,⟨[AfY,AP,An,Ao,Af,Ay,A2,Al,Iv,Ac,Yk,Agu,Sv,AK,OT,ZQ],[3,AnT,AlN,Aii,Aii,1092904776256,Ail,Ajg,Aim,AiW,AmN,Aik,Akq,Akr,Aij,AnV]⟩,⟨[AfY,AP,An,Ao,Af,Ap,Iv,Ac,Agr,Yk,Agu,AaM,Sv,Ab,AN,Agt],[3,AiI,AlN,Aii,Aii,Ail,Aim,AiW,Aij,AmN,Aik,Ajh,Akq,Akr,AiD,551905717001]⟩,⟨[AfY,AP,An,Ao,Af,Ap,Iv,Ac,Yk,Agu,Sv,Ab,AN,AE,OT,ZQ],[3,AiI,AlO,Aii,Aii,Ail,Aim,AiW,AmN,Aik,Akq,Akr,AiD,Ajg,Aij,AnV]⟩,⟨[AfY,AP,An,Ao,Af,Ay,A2,Al,Iv,Ac,AF,Agr,Agu,AaM,Sy,Yx],[3,2274192774990,589752068352,Aii,Aii,169188381426,Ail,674154347922,Aim,AiW,429657086080,Aij,Aik,247029654375,-149527091170,Aio]⟩,⟨[AfY,AP,An,Ao,Af,AQ,A2,Al,Iv,Ac,AF,Agr,Agu,AaM,ZD,ZC],[3,2274192774990,758940449778,Aii,Aii,169188381426,Ail,Ajf,Aim,AiW,429657086080,Aij,Aik,247029654375,AnV,Air]⟩]
theorem Ap0:FQ.allOk 16 ApZ=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.uAoc
open ProximityPrize.SubmissionBinaryLower.uAoc
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q14
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → q15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q17
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → q18
open ProximityPrize.SubmissionBinaryLower.FQ renaming f19 → q19
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f20 → q20
open ProximityPrize.SubmissionBinaryLower.FQ renaming f21 → q21
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9
open ProximityPrize.SubmissionBinaryLower.ucx renaming f18 → w18
open ProximityPrize.SubmissionBinaryLower.ucx renaming f19 → w19
open ProximityPrize.SubmissionBinaryLower.ucx renaming f21 → w21

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7v:MixRules62 .psi 16 ⟨1261226765088,1261226765088,-1186755644160,415232635932,567549738372,-982782374304,-260005554148,69611097696,10368723011,0,0,0,-286442990784,0,39413336409,0,0⟩ 21464940858:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have s:=h.q.hc
  have t:=h.q.hi
  have y:=h.q.hL
  have d:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨l,n,p0,a1⟩|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩|⟨l,n⟩
  ·have mixZ:=uAHp (by decide) l mix (by decide)
   obtain ⟨j,m,x,u0⟩:=mixZ
   exact q14 ApS 0 J s t d un ut ue yn erz l n u0
  ·have mixZ:=uuq (by decide) l mix (by decide)
   try simp only[ubq,psiSpec] at mixZ
   obtain ⟨j,m⟩:=mixZ
   exact q14 ApS 1 J s y t d un ut ue yn erz l m
  ·have mixZ:=uih (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨j,m⟩
   ·exact q14 ApS 2 J s y t d un ut ue yn erz l m
  ·have mixZ:=uiS (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨j,m⟩
   ·exact q14 ApS 3 J s y t d un ut ue yn erz l m
  ·have mixZ:=ums (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨j,m,x⟩|⟨j,m,x⟩|⟨j,m⟩;obtain o|o:=h.byR74 1;exact q6 AfG 4 d ez kwz l o;exact q14 ApS 4 J s y t h.b0 h.so ut av uk ay ez az l x o;exact q14 ApS 5 J s y h.q.he.2 t ut uk yn ez kz kwz l x;exact q14 ApS 6 J s y h.q.he.2 t ut uk yn ez kz kwz j m
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.he.2
  have x:=h.q.hi
  have y:=h.q.hL
  have u2:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,c0⟩|⟨m,c0⟩|⟨m,c0,p0⟩|⟨m,c0,p0⟩|⟨m,c0⟩
  ·obtain ⟨j,n⟩:=ust mix m
   rcases hf with o|o;exact q15 ApU 4 J y t x u2 h.q.hK h.b0 h.so ut uv yn cm hg n o;exact q15 ApU 5 J y t x h.q.hv.1 h.q.ha h.b0 h.so ut av yn cm hg m n o
  ·rcases h.far1 hg more m with j|j
   ·obtain ⟨o,d,l0⟩:=uip mix m (by decide)
    exact q15 ApU 6 J y t x h.b0 h.so ut uv yn cm ie gr her m l0
   ·rcases h.bucket hg with o|⟨o,d⟩|⟨o,d⟩|⟨o,d⟩
    ·exact q1 Afw 2 j o
    ·obtain ⟨l,g0,i0⟩:=uip mix m (by decide)
     exact q15 ApU 7 J y t x u2 h.b0 h.so ut uv yn gr m j d i0
    ·obtain ⟨l,g0,i0⟩:=uip mix m (by decide)
     exact q15 ApU 8 J y t x u2 h.b0 h.so ut uv yn gr m o d i0
    ·rcases hf with l|l
     ·obtain ⟨s,m0,r0⟩:=uip mix m (by decide)
      exact q15 ApU 9 J y t x u2 h.b0 h.so ut uv yn m o d l r0
     ·obtain ⟨s,m0,r0⟩:=uip mix m (by decide)
      exact q15 ApU 10 J y t x h.q.hv.1 h.q.ha h.b0 h.so ut av yn m o d l r0
  ·rcases usu mix m hp (by decide) with ⟨j,n,h0⟩|⟨j,n⟩;exact q15 ApU 11 J t x h.b0 h.so ut uv yn cm ie gr her j n h0;exact q15 ApU 12 J y t x ut uv yn cm ie gr her hw j n
  ·obtain ⟨j,n⟩:=uoU mix m (by decide) (by decide)
   exact q15 ApU 13 J y t x ut uv yn cm ie gr her hw m n
  ·obtain ⟨j,n⟩:=uoU mix m (by decide) (by decide)
   exact q15 ApU 14 J y t x ut uv yn cm ie gr her hw m n
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.q.hi
  have x:=h.q.hc
  have u3:=h.pay.pole.1
  have u4:=h.q.hv.1
  have u6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with j|j
    ·have o:=j
     obtain ⟨l,g0⟩:=mixCell
     exact q16 Ap0 0 J x m n u4 h.q.ha h.b0 h.so ut av yn hg hk hL j l g0
    ·have o:=j
     obtain ⟨l,g0⟩:=mixCell
     exact q16 Ap0 1 J x m n u6 h.b0 h.so ut uv yn hg hk hL j l g0
   ·rcases nu with j|j
    ·have o:=j
     obtain ⟨l,g0,d,j0⟩:=mixCell
     exact q16 Ap0 2 J x m n u4 h.q.ha h.b0 h.so ut av yn hg hk wax1 j l j0
    ·have o:=j
     obtain ⟨l,g0,d,j0⟩:=mixCell
     exact q16 Ap0 3 J x m n u6 h.b0 h.so ut uv yn hg hk wax1 j l j0
   ·rcases nu with j|j
    ·have o:=j
     obtain ⟨l,g0,d,j0⟩:=mixCell
     exact q16 Ap0 4 J x m n u4 h.q.ha h.b0 h.so ut av yn hg hk wax1 j l j0
    ·have o:=j
     obtain ⟨l,g0,d,j0⟩:=mixCell
     obtain s|s:=h.byR74 3;rcases h.uCases with f0|⟨f0,n0,t0,s0,s1⟩;exact q16 Ap0 5 J x m u6 h.b0 h.so u3 yn hg hk wax1 j l j0 s f0;obtain k0|k0:=step53 k 1;exact q8 ApO 0 u4 u6 h.b0 h.so hg hk j l k0;exact q16 Ap0 6 J x m uv ay hg hk wax0 wax1 o j0 s f0 n0 t0 k0;exact q15 ApU 15 J x m n h.b0 h.so ut uv yn ie hk g0x0 wax1 j0 s
   ·rcases nu with j|j
    ·have o:=j
     obtain ⟨l,g0,d⟩:=mixCell
     exact q16 Ap0 7 J x m n u4 h.b0 h.so un ut av ue yn hg hk lmu j d
    ·have o:=j
     obtain ⟨l,g0,d⟩:=mixCell
     rcases h.vCases with s|⟨s,m0,r0,x0,b1,z0⟩
     ·obtain f0|f0:=step53 w 0;exact q15 ApU 16 J x n un ut ue yn hk g0x0 wax0 d s f0;rcases h.uCases with k0|⟨k0,c1,h1,i1,m1⟩;obtain q0|q0:=step53 i 0;rcases uca nuq with n1|⟨n1,t1⟩;exact q16 Ap0 8 J x m n h.b0 h.so u3 yn hk g0x0 wax0 j d s k0 n1;obtain j1|j1:=step53 k 0;exact q5 AfE 2 u4 h.b0 h.so f0 q0 j1;exact q15 ApU 17 J x m n u3 yn hk g0x0 wax0 d s f0 k0 j1;exact q15 ApU 18 J x m h.b0 h.so u3 re yn hk g0x0 wax0 d s k0 q0;exact q15 ApU 19 J x m n uk ur ay hk g0x0 wax0 d s k0 c1 h1
     ·have vr:=hv s
      rcases uca nuq with f0|⟨f0,n0⟩;exact q16 Ap0 9 J x m n h.b0 h.so u3 yn hk g0x0 wax0 j d s z0 f0;obtain k0|k0:=h.byR74 0;exact q2 Afy 1 m vr k0;exact q15 ApU 20 J x m n h.b0 h.so u3 yn hk g0x0 wax0 d s z0 k0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain j|j:=nu2
   ·exact q16 Ap0 10 J m n u4 h.q.ha h.b0 h.so ut av yn cm hk hL lmu2 g0x0 y2 j
   ·rcases h.bucket hg with o|⟨o,e0⟩|⟨o,e0⟩|⟨o,e0⟩
    ·exact q1 Afw 2 g0x0 o
    ·rcases h.vCases with l|⟨l,g0,d,j0,w0,y0⟩
     ·rcases uca nuq2 with s|⟨s,m0⟩;exact q16 Ap0 11 J m n h.b0 h.so ut av yn ay hs lmu2 g0x0 y2 j e0 l s;exact q16 Ap0 12 J m n h.b0 h.so un ut ue yn hk g0x0 y2 e0 l s m0
     ·have vr:=hv l
      rcases uca nuq2 with s|⟨s,m0⟩;exact q16 Ap0 13 J m n h.b0 h.so u3 yn hk lmu2 g0x0 y2 j e0 l y0 s;exact q16 Ap0 14 J m n h.b0 h.so u3 yn hk g0x0 y2 e0 l y0 vr s m0
    ·exact q16 Ap0 15 J m n h.b0 h.so un ut ue yn hk rv lmu2 y2 j o e0
    ·exact q16 Ap0 16 J m n h.b0 h.so re ut ue yn hk rv lmu2 y2 j o e0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.he.2
  have t:=h.q.hL
  have x:=h.q.hi
  have u1:=h.q.hc
  have u3:=h.q.hv.1
  have u6:=h.pay.pole.1
  have u7:=h.q.ha
  have u8:=h.q.hv.2
  have v2:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 2 u3 u8 u7 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 3 u3 u8 u7 h.b0 h.so hg hw m wax0
   ·obtain ⟨j,d,h0⟩:=mixCell
    exact q15 ApU 21 J u1 n u3 h.b0 h.so ut av yn hg la hw m wax0 wax1 h0
   ·obtain ⟨j,d⟩:=mixCell
    rcases h.uCases with o|⟨o,e0,l0,o0,v0⟩;obtain l|l:=h.byR74 6;exact q9 AfO 4 n u3 u8 u7 h.b0 h.so hg m wax0 l;exact q15 ApU 22 J u1 t n u3 h.b0 h.so u6 yn hg la m wax0 d o l;exact q15 ApU 23 J u1 t n x u3 h.b0 h.so um ay hg m wax0 d e0 l0
   ·obtain ⟨j,d,h0,u0⟩:=mixCell
    exact q15 ApU 24 J u1 n x u3 h.b0 h.so ut av yn hg la m wax0 wax1 u0
   ·obtain ⟨j,d,h0⟩:=mixCell
    rcases h.uCases with o|⟨o,e0,l0,o0,v0⟩;obtain l|l:=step53 r 10;exact q8 AfK 24 u3 u8 u7 h.b0 h.so hg m wax0 l;obtain s|s:=step53 w 21;obtain f0|f0:=step53 i 0;obtain k0|k0:=h.byR74 5;exact q9 AfO 14 n u3 u7 h.b0 hg la m wax0 f0 k0;rcases h.vCases with q0|⟨q0,k1,o1,g1,p1,r1⟩;exact q15 ApU 25 J u1 t x u6 yn g0x0 wax0 h0 o s k0 q0;exact q15 ApU 26 J u1 t x u6 yn ie m g0x0 wax0 h0 o k0 q0 k1;exact q15 ApU 27 J u1 t n u8 u6 yn g0x0 wax0 h0 o l s f0;rcases h.ueM high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,s0⟩|⟨f0,n0,t0,s0⟩;exact q15 ApU 28 J u1 t n u3 u8 h.b0 h.so ay m g0x0 wax0 h0 o s f0;exact q8 AfM 8 u3 u8 h.b0 h.so m g0x0 wax0 s f0;obtain k0|k0:=h.byR74 5;exact q7 AfI 12 n u3 u8 hg m n0 t0 k0;exact q15 ApU 29 J u1 t n u3 h.b0 h.so u6 ay m g0x0 wax0 h0 o s k0;exact q15 ApU 30 J u1 t n u3 h.b0 h.so u6 ay hg m wax0 h0 o s t0;exact q15 ApU 31 J u1 t n x u3 h.b0 h.so um ay hg m wax0 h0 e0 l0
   ·obtain ⟨j,d,h0,_⟩:=mixCell
    rcases h.vCases with o|⟨o,e0,l0,o0,v0,d1⟩;rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,i0,j0⟩|⟨l,g0,i0,j0⟩|⟨l,g0,i0,j0,w0⟩|⟨l,g0,i0,j0,w0⟩;exact q15 ApW 0 J u1 n x u7 av yn lm m g0x0 wax0 wax1 h0 o l;obtain s|s:=step53 k 13;exact q15 ApW 1 J u1 u7 ut yn lm m g0x0 wax0 wax1 h0 o l i0 s;exact q15 ApU 0 J u1 n x u7 ut yn hg m wax0 wax1 h0 o l s;obtain s|s:=step53 k 13;exact q8 AfK 4 n lm m g0x0 wax0 o g0 s;exact q15 ApU 0 J u1 n x u7 ut yn hg m wax0 wax1 h0 o l s;exact q15 ApU 1 J u1 n u8 ut ay lm m g0x0 wax0 wax1 h0 o l g0;exact q15 ApU 1 J u1 n u8 ut ay lm m g0x0 wax0 wax1 h0 o l g0;exact q15 ApW 2 J u1 n x u6 yn m v2 g0x0 wax0 wax1 h0 o e0 d1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨j,d⟩:=mixCell
     rcases h.vCases with o|⟨o,e0,l0,o0,v0,d1⟩;rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,i0,j0⟩|⟨l,g0,i0,j0⟩|⟨l,g0,i0,j0,w0⟩|⟨l,g0,i0,j0,w0⟩;exact q15 ApW 3 J u1 t n x u7 av yn lm m g0x0 wax0 d o l;obtain s|s:=step53 k 17;exact q15 ApW 4 J u1 t u7 ut yn lm m g0x0 wax0 d o l i0 s;exact q15 ApU 2 J u1 t n x u7 ut yn hg m eq7 d o l s;obtain s|s:=step53 k 17;exact q8 AfM 9 n lm m g0x0 wax0 o g0 s;exact q15 ApU 2 J u1 t n x u7 ut yn hg m eq7 d o l s;exact q15 ApU 3 J u1 t n u8 ut ay lm m g0x0 wax0 d o l g0;exact q15 ApU 3 J u1 t n u8 ut ay lm m g0x0 wax0 d o l g0;exact q15 ApW 5 J u1 t n x u6 yn m v2 g0x0 wax0 d o e0 d1
    ·obtain ⟨j,d⟩:=mixCell
     exact q15 ApW 6 J u1 t n x ut av yn ay lm m v2 g0x0 ge8 d
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with j|⟨j,d,h0,u0,e1,f1⟩;rcases h.uCases with o|⟨o,e0,l0,o0,v0⟩;rcases hb2 g0x0 with l|⟨l,g0⟩|l;exact q15 ApW 7 J t n u3 u8 h.b0 h.so u6 yn la m g0x0 g0x1 y2 o l;exact q15 ApW 8 J n u3 u8 h.b0 h.so u6 yn la m g0x0 g0x1 y2 o l g0;obtain s|s:=step53 r 21;exact q15 ApW 9 J t n u3 u7 u6 yn lm v2 g0x0 g0x1 y2 o l s;obtain f0|f0:=h.byR74 10;exact q2 Afy 19 n s f0;exact q15 ApW 10 J t n x u6 ay m high.w5 g0x0 g0x1 y2 j o l f0;rcases hb2 g0x0 with l|⟨l,g0⟩|l;exact q15 ApW 11 J t n x u3 h.b0 h.so um ay m g0x0 g0x1 y2 e0 l0 l;exact q15 ApW 12 J n x u3 h.b0 h.so um ay m g0x0 g0x1 y2 e0 l0 l g0;exact q15 ApW 13 J t n x um ay lm high.w5 g0x0 g0x1 y2 j e0 l0 l;rcases hb2 g0x0 with o|⟨o,e0⟩|o;exact q15 ApW 14 J t n x h.b0 h.so u6 yn m g0x0 g0x1 y2 j d f1 o;exact q15 ApW 15 J n x h.b0 h.so u6 yn m g0x0 g0x1 y2 j d f1 o e0;exact q15 ApW 16 J t n x u6 yn m v2 g0x0 g0x1 y2 j d f1 o
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with j|⟨j,d,h0,u0,e1,f1⟩;rcases hb3 g0x0 with o|⟨o,e0,l0⟩|o;exact q15 ApW 17 J t n x u3 h.b0 h.so ut av yn la m g0x0 g0x1 y2 o;exact q15 ApW 18 J n x h.b0 ut av yn lm la m g0x0 g0x1 y2 j o e0;exact q15 ApW 19 J t n x u7 ut av yn lm m g0x0 g0x1 y2 j o;rcases hb3 g0x0 with o|⟨o,e0,l0⟩|o;exact q15 ApW 20 J t n x h.b0 h.so u6 yn m g0x0 g0x1 y2 j d f1 o;exact q15 ApW 21 J n x u6 yn m v2 g0x0 g0x1 y2 j d f1 o e0;exact q15 ApW 22 J t n x u6 yn m v2 g0x0 g0x1 y2 j d f1 o
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   exact q15 ApW 23 J t n x h.b0 h.so ut av yn lm la m v2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
