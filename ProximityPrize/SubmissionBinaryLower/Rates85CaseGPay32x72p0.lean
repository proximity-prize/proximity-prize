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
namespace ProximityPrize.SubmissionBinaryLower.uAoT
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
def Af2:FQ.R:=.eq (.mul (4) (.add (.sub xv0 xv1) xv2)) (.mul (2) (.k 256))
def Af3:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub xv0 xv1) xv2))
def Agb:FQ.R:=.eq xv2 (.k 256)
def AgA:FQ.R:=.le (.sub xv6 xv0) (.mul (2) (.k 85))
def AgR:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (8658779960) (.sub xv0 xv1)) (.mul (9789476684) xv1)) (.mul (-12777894290) xv2)) (.mul (2058638848) xv3)) (.mul (5660659798) (.sub xv4 xv5))) (.mul (-7719298246) xv6)) (.mul (-1524769892) (.sub xv7 xv5))) (.mul (197588616) xv8)) (.mul (140982461) xv9)) (.mul (40000000200) xv10)) (.mul (10) xv11)) (.mul (299493573) xv12)) (.mul (49435939) xv13)) (.mul (232884655) xv14)) xk0
def AgS:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (8658779960) (.sub xv0 xv1)) (.mul (9789476684) xv1)) (.mul (-12777894290) xv2)) (.mul (2058638848) xv3)) (.mul (5660659798) (.sub xv4 xv5))) (.mul (-7719298246) xv6)) (.mul (-1524769892) (.sub xv7 xv5))) (.mul (197588616) xv8)) (.mul (9194488871) xv6)) (.mul (140982461) xv9)) (.mul (40000000200) xv10)) (.mul (-3040205477) xv11)) (.mul (10) xv12)) (.mul (299493573) xv13)) (.mul (49435939) xv14)) (.mul (232884655) xv15)) xk0
def Ag0:FQ.R:=.le xv16 (.sub (.mul (4) xv11) (.k 256))
def Ajf:FQ.R:=.le (.mul (-8) (.k 256)) xv13
def Ajg:FQ.R:=.le (.mul (-12) (.k 256)) xv13
def Aji:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 256))) xv14
def Ajj:FQ.R:=.le (.mul (-5) (.k 256)) xv14
def Ajk:FQ.R:=.le (.mul (2) (.k 256)) xv14
def Ajl:FQ.R:=.le (.mul (9) (.k 256)) xv14
def Ajm:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) xv18)) xv14
def Ajn:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) xv18)) xv15
def Ajo:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) xv17)) xv14
def Aju:FQ.R:=.le (.add (.k 834) xk1) xv9
def ApZ:Int:=140982461
def Aqe:Int:=598987146
def Aqg:Int:=98871878
def Aqh:Int:=465769310
def Aqj:Int:=395177232
def Aqk:Int:=2261393448
def AqW:Int:=299493573
def AqX:Int:=49435939
def AqY:Int:=232884655
def Aq7:Int:=1409824610
def Aq8:Int:=-2439144034
def Arf:Int:=197588616
def Arg:Int:=4135889906
def Arl:Int:=281964922
def Arm:Int:=75864110494
def Arn:Int:=1497467865
def Aro:Int:=247179695
def Arp:Int:=1164423275
def Arw:Int:=15991078458
def ArD:Int:=37932055247
def ArE:Int:=2067944953
def ArO:Int:=8271779812
def Ar5:Int:=19209173880
def Ar6:Int:=148307817
def Ar7:Int:=80000000400
def Ar8:Int:=11302707386
def Asl:Int:=898480719
def Asm:Int:=698653965
def Asn:Int:=987943080
def Aso:Int:=704912305
def AsF:Int:=592765848
def AsG:Int:=3392090172
def AsH:Int:=16956191006
def AsI:Int:=27293785844
def As7:Int:=422947383
def As8:Int:=2439144034
def As9:Int:=4688389677
def Ata:Int:=12073341090
def Atb:Int:=200000001000
def Atc:Int:=2687563448
def Atd:Int:=3078055133
def AtK:Int:=40000000200
def AtL:Int:=6524825345
def AtM:Int:=7745027704
def AtN:Int:=1475190625
def AuH:Int:=1130696724
def AuI:Int:=38333682870
def AuJ:Int:=2325166304
def AuK:Int:=1194469580
def AvM:Int:=2632481372
def AvN:Int:=5639298440
def AvO:Int:=82575078
def AvP:Int:=7995539229
def AvQ:Int:=2160016148
def AvR:Int:=1029319424
def AvS:Int:=2665179743
def Axu:Int:=3583408740
def Axv:Int:=3948722058
def Axw:Int:=15625765140
def Axx:Int:=11396296558
def Axy:Int:=25555788580
def Axz:Int:=5653483620
def AxA:Int:=21535503
def AxB:Int:=320152898
def AxC:Int:=63889471450
def AxD:Int:=25612231840
def AxE:Int:=9868772270
def AxF:Int:=1527519040
def AxG:Int:=5330359486
def AxH:Int:=2328846550
def AxI:Int:=165150156
def AxJ:Int:=-15991078458
def AAO:Int:=-7756097216
def AAP:Int:=2876092480
def AAQ:Int:=5452130592
def AAR:Int:=9986466700
def AAS:Int:=790354464
def AAT:Int:=1197974292
def AAU:Int:=197743756
def AAV:Int:=931538620
def AAW:Int:=7187845752
def AAX:Int:=1186462536
def AAY:Int:=5589231720
def AAZ:Int:=14733684187
def AA0:Int:=8000015970
def AA1:Int:=1975886160
def AA2:Int:=9376779354
def AA3:Int:=24146682180
def AA4:Int:=21600161480
def AA5:Int:=10293194240
def AA6:Int:=400000002000
def AA7:Int:=54587571688
def AA8:Int:=31982156916
def AA9:Int:=5375126896
def ABa:Int:=12312220532
def ABb:Int:=494359390
def ABc:Int:=3040205477
def ABd:Int:=5075371220
def ABe:Int:=64041256656
def ABf:Int:=30528811548
def ABg:Int:=20476810515
def ABh:Int:=17708984159
def ABi:Int:=154074172460
def ABj:Int:=95211393350
def ABk:Int:=286957828126
def ABl:Int:=38185794674
def ABm:Int:=8086326471
def ABn:Int:=1334770353
def ABo:Int:=1011482529354
def ABp:Int:=3806526447
def ABq:Int:=6287885685
def ABr:Int:=4329389980
def ABs:Int:=7977554900
def ABt:Int:=5059403646
def ABu:Int:=113796165741
def ABv:Int:=6203834859
def ABw:Int:=16789574687
def ABx:Int:=44305265088
def ABy:Int:=8178195888
def ADK:Int:=109566691911
def ADL:Int:=116616421536
def ADM:Int:=151728220988
def ADN:Int:=-14634864204
def ADO:Int:=910369325928
def ADP:Int:=131116197280
def ADQ:Int:=-29269728408
def ADR:Int:=199483148928
def ADS:Int:=275155630731
@[reducible] def AEq:List FQ.C:=[⟨[Ix,Jo,.le xv1 (.k 256)],[4,1,1]⟩,⟨[Ix,Jo,.le xv1 (.mul (2) (.k 256))],[4,1,1]⟩,⟨[Ix,Jo,.le xv1 (.mul (3) (.k 256))],[4,1,1]⟩]
theorem AEr:FQ.allOk 2 AEq=true:=by decide +kernel
@[reducible] def AEs:List FQ.C:=[⟨[.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub xv0 xv1) xv2)),.le (.mul (4) (.add (.sub xv0 xv1) xv2)) (.k 256)],[1,1]⟩,⟨[Af2,Af3],[1,1]⟩,⟨[Af3,Af2],[1,1]⟩]
theorem AEt:FQ.allOk 3 AEs=true:=by decide +kernel
@[reducible] def AEy:List FQ.C:=[⟨[An,AV,Av,Wl,FE,FA,FX,AdO],[3,3,5,6,1,-1,1,9]⟩,⟨[AJ,BY,Wl,Ep,KD,AgA,Ab,A8],[3,1,2,-1,1,3,-5,-1]⟩]
theorem AEz:FQ.allOk 7 AEy=true:=by decide +kernel
@[reducible] def AEA:List FQ.C:=[⟨[AJ,Du,Dr,Agb,.eq (.mul (4) (.add (.sub xv6 xv1) xv5)) (.mul (6) (.k 256)),DH,CM,.le xv6 (.k 213)],[14,4,12,8,-3,6,6,12]⟩]
theorem AEB:FQ.allOk 8 AEA=true:=by decide +kernel
@[reducible] def AEC:List FQ.C:=[⟨[AJ,Ao,Bg,Aw,Ax,Bz,MZ,Bv,.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (3) (.k 256)),Acj],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[An,Ao,Av,CU,F7,Dz,Ds,.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (3) (.k 256)),.le xv8 (.k 230),.le (.mul (2) (.add (.k 114) xk1)) (.sub xv8 xv7)],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[AJ,Ao,Bg,CO,.eq xv4 (.k 256),.eq (.mul (4) (.add (.sub xv7 xv6) xv3)) (.mul (6) (.k 256)),FZ,GM,AgA,AeA],[20,42,42,25,50,-10,15,1,5,2]⟩,⟨[AJ,Ao,Av,Aw,Wm,H9,HC,.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (5) (.k 256)),.le (.sub xv8 xv0) (.mul (2) (.k 89)),CM],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[AJ,El,Agb,.eq (.mul (4) (.add (.sub xv5 xv4) xv1)) (.mul (6) (.k 256)),Aap,AaU,Bo,.le (.add (.k 213) xk1) xv5,.le xv8 (.k 834),AL],[336,76,152,23,8,8,168,412,16,164]⟩]
theorem AED:FQ.allOk 9 AEC=true:=by decide +kernel
@[reducible] def AEU:List FQ.C:=[⟨[AgR,AA,An,Ao,Aq,AB,Ap,Ay,Al,Ad,Ak,Am,Aa,Ar,As,At],[1,Arf,3745019719,AuH,10,ApZ,AtK,2805538005,1330351101,2805538405,Axu,400,-2058638448,AqW,AqX,AqY]⟩,⟨[AgR,AA,GC,An,Ao,Af,Aq,AB,Ap,A2,Ae,A0,Am,Zu,Ch,IL],[2,Aqj,Aqe,15209337684,4369614884,2108221436,20,Arl,Arm,Arg,15438596492,842153172,10380001248,2533714265,Aqg,Aqh]⟩,⟨[AgR,AA,GC,An,Ao,Af,AB,Ap,A2,Ae,A0,Am,Zu,Ch,MX,NK],[2,Aqj,Aqe,15209337684,4369614884,2108221436,Arl,Arm,Arg,15438596492,842153172,10380001248,2533714265,Aqg,20,Aqh]⟩,⟨[AgR,AA,GC,An,Ao,Af,Aq,AB,Ap,A2,Ae,A0,Am,Ch,Ox,UX],[2,Aqj,Aqe,15209337684,4369614884,2108221436,20,Arl,Arm,Arg,15438596492,842153172,10380001248,Aqg,2067944955,Aqh]⟩]
theorem AEV:FQ.allOk 15 AEU=true:=by decide +kernel
@[reducible] def AEW:List FQ.C:=[⟨[AgR,AA,GC,Az,An,Av,Ax,Ao,Aq,CH,Ap,A2,Ak,KO,Nr,WP,C0],[2,Aqj,Aqe,7236291698,5248,AAP,AvM,Aqk,20,Aq7,Arm,Arg,Axw,Aq8,Aqg,Aqh,ApZ]⟩,⟨[AgR,AA,GC,Ax,Ao,Aq,CH,Ap,AQ,A2,Al,Ak,KO,Nr,AK,WP,C3],[12,2371063392,3593922876,28196497000,13568360688,120,AvN,455184678708,4516255064,24815323692,31488,59918800200,ADN,593231268,33497131080,2794615860,ApZ]⟩,⟨[AgR,AA,GC,Az,An,Ax,Ao,Aq,CH,Ap,A2,Ak,KO,Nr,AK,WP,C2],[24,4742126784,AAW,2246023776,62976,65425567104,27136721376,240,AvN,ADO,49630678872,ADP,ADQ,AAX,44437068400,AAY,ApZ]⟩]
theorem AEX:FQ.allOk 16 AEW=true:=by decide +kernel
@[reducible] def AFa:List FQ.C:=[⟨[AgR,AA,GC,Az,Av,Ag,Ax,Ao,Aq,Be,Ad,Ak,KO,Nr,AZ,CV,WP],[2,Aqj,Aqe,10667269299,32013271272,6767152880,2021152991,Aqk,20,Aq7,611328381,24084712800,-3848968644,Aqg,74924631804,Arl,Aqh]⟩,⟨[AgR,AA,GC,AP,Ao,Aq,CH,Ap,AQ,A2,BH,Ae,KO,Nr,Df,AK,WP],[3,AsF,Asl,4124057225,AsG,30,Ar5,ADK,Axv,7049729625,ApZ,15085115455,AAO,Ar6,Ar5,23248567415,Asm]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,BH,KO,Nr,Df,Ab,A6,AN,A9,AE,WP],[3,AsF,Asl,4124058425,AsG,30,ADL,ApZ,AAO,Ar6,Ar5,AuI,Ar5,14099459250,23157894738,42367069818,Asm]⟩,⟨[AgR,AA,GC,Az,An,Av,Ax,Ao,Aq,CH,Ap,A2,Ak,KO,Nr,CC,WP],[2,Aqj,Aqe,892080953,5248,AAP,AvM,Aqk,20,Aq7,Arm,Arg,Axw,Aq8,Aqg,ApZ,Aqh]⟩,⟨[AgR,AA,GC,An,Ax,Ao,Aq,CH,Ap,A2,Ak,KO,Nr,WP,Bo,AK,B9],[2,Aqj,Aqe,5248,AAQ,Aqk,20,Aq7,Arm,Arg,AAR,Aq8,Aqg,Aqh,1222655962,5582855180,ApZ]⟩,⟨[AgR,AA,GC,An,Ax,Ao,Aq,Ap,A2,Ak,KO,Nr,Dd,WP,Bo,AK,B8],[4,AAS,AAT,2819659716,13723910404,4522786896,40,ADM,ArO,19972933400,-4878288068,AAU,ApZ,AAV,3150224229,11165710360,ApZ]⟩,⟨[AgR,AA,GC,An,Ax,Ao,Aq,CH,Ap,A2,Ak,KO,Nr,WP,Bo,AK,C3],[12,2371063392,3593922876,31488,32712783552,13568360688,120,AvN,455184662964,24815339436,59918800200,ADN,593231268,2794615860,4516286552,33497131080,ApZ]⟩,⟨[AgR,AA,GC,Az,An,Ax,Ao,Aq,CH,Ap,A2,Ak,KO,Nr,WP,AK,C2],[24,4742126784,AAW,2246023776,62976,65425567104,27136721376,240,AvN,ADO,49630678872,ADP,ADQ,AAX,AAY,44437068400,ApZ]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,KO,Nr,Dd,WP,Bo,Ab,A6,AN,AE,CM],[2,Aqj,Aqe,Axx,Aqk,20,Ar7,Aq8,Aqg,ApZ,Aqh,AAZ,Axy,4229473830,ArO,21077895732,4347168260]⟩,⟨[AgR,AA,GC,Az,An,Av,Ax,Ao,Aq,Ap,A2,Ak,KO,Nr,WP,D7,C0],[2,Aqj,Aqe,7236291698,1409829858,AAP,AvM,Aqk,20,Arm,Arg,Axw,Aq8,Aqg,Aqh,Aq7,ApZ]⟩,⟨[AgR,AA,GC,Az,An,Av,Ao,Aq,Ap,Ay,Ad,Ak,KO,Nr,WP,D7,B9],[2,Aqj,Aqe,4229474630,1409829858,5321406004,Aqk,20,Ar7,AvM,AAQ,AAR,Aq8,Aqg,Aqh,Aq7,ApZ]⟩,⟨[AgR,AA,GC,Az,Ax,Au,Ao,Aq,Ap,A2,Ad,Ak,KO,Nr,Dd,WP,B8],[80,15807089280,23959485840,80373790825,120526208740,42294895740,90455737920,800,3089828329040,110171686960,55263909280,455851862320,-97565761360,3954875120,2114734291,18630772400,3524564149]⟩,⟨[AgR,AA,GC,Az,An,Ax,Ao,Aq,Ap,A2,Ad,Ak,KO,Nr,WP,D7,C3],[12,2371063392,3593922876,12232278988,5639329928,15964218012,13568360688,120,471933228504,8066773896,16748565540,59918800200,ADN,593231268,2794615860,AvN,ApZ]⟩,⟨[AgR,AA,GC,Az,An,Ax,Ao,Aq,Ap,A2,Ad,Ak,KO,Nr,WP,D7,C2],[24,4742126784,AAW,24464557976,5639361416,43207032904,27136721376,240,932587860128,27412144672,22218534200,ADP,ADQ,AAX,AAY,AvN,ApZ]⟩,⟨[AgR,AA,GC,An,Au,Ao,Aq,Ap,AQ,A2,Ad,Ak,KO,Nr,B0,CA,WP],[2,Aqj,Aqe,3648,1600,Aqk,20,77245711874,1955789897,2754288526,1381601380,11396292910,Aq8,Aqg,2114736115,ApZ,Aqh]⟩,⟨[AgR,AA,GC,Ax,Ao,Aq,CH,Ap,A2,Al,Ak,AR,KO,Nr,AK,WP,C0],[2,Aqj,Aqe,2632476124,Aqk,20,Aq7,75864113118,4135887282,5248,8389468194,7236296946,Aq8,Aqg,11596501412,Aqh,ApZ]⟩,⟨[AgR,AA,GC,Az,An,Ax,Ao,Aq,Ap,A2,Ak,KO,Nr,Cz,AK,WP,B8],[22,4346949552,6588858606,9812890483,4229531558,59973436512,24875327928,220,834505215434,45494788966,121129730580,-26830584374,1087590658,As7,38854213220,5123462410,1127859688]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,BH,KO,Nr,Cz,Ab,A6,AN,A9,AE,WP],[5,Asn,Arn,26509475119,Axz,50,ADR,AxA,-5990182570,Aro,AxB,AxC,AxD,20937875566,36995726740,64208725070,Arp]⟩,⟨[AgR,AA,GC,Ax,Ao,Aq,CH,Ap,AQ,A2,Al,Ak,KO,Nr,AK,WP,B9],[2,Aqj,Aqe,4229474630,Aqk,20,Aq7,75864113118,1222650714,4135887282,5248,AAR,Aq8,Aqg,5582855180,Aqh,ApZ]⟩,⟨[AgR,AA,GC,Az,An,Ax,Ao,Aq,Ap,A2,Ak,KO,Nr,CB,AK,WP,B8],[20,3951772320,5989871460,11035546445,52480,54521305920,22613934480,200,758641104940,41358899060,113962913100,-24391440340,988718780,As7,27632059600,4657693100,986877227]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,KO,Nr,CB,Ab,A6,AN,A9,AE,CM,WP],[2,Aqj,Aqe,Axx,Aqk,20,Ar7,Aq8,Aqg,ApZ,Axy,AxE,ArO,AAZ,26717194172,AxF,Aqh]⟩,⟨[AgR,AA,GC,Az,Av,Ag,Ax,Ao,Aq,Be,Ad,Ak,KU,Ajf,AZ,CV,NB],[2,Aqj,Aqe,10667269299,32013271272,6767152880,2021152991,Aqk,20,Aq7,611328381,24084712800,-3848968644,Aqg,74924631804,Arl,Aqh]⟩,⟨[AgR,AA,GC,AP,Ao,Aq,CH,Ap,AQ,A2,BH,Ae,KU,Ajf,Df,AK,NB],[3,AsF,Asl,4124057225,AsG,30,Ar5,ADK,Axv,7049729625,ApZ,15085115455,AAO,Ar6,Ar5,23248567415,Asm]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,BH,KU,Ajf,Df,Ab,A6,AN,A9,AE,NB],[3,AsF,Asl,4124058425,AsG,30,ADL,ApZ,AAO,Ar6,Ar5,AuI,Ar5,14099459250,23157894738,42367069818,Asm]⟩,⟨[AgR,AA,GC,Az,An,Av,Ax,Ao,Aq,CH,Ap,A2,Ak,KU,Ajf,CC,NB],[2,Aqj,Aqe,892080953,5248,AAP,AvM,Aqk,20,Aq7,Arm,Arg,Axw,Aq8,Aqg,ApZ,Aqh]⟩]
theorem AFb:FQ.allOk 16 AFa=true:=by decide +kernel
@[reducible] def AFc:List FQ.C:=[⟨[AgR,AA,GC,AP,An,Ao,Aq,CH,Ap,Ay,Ae,Ad,Ak,KU,Ajf,Dd,NB],[2,Aqj,Aqe,1796843679,3137546904,Aqk,20,4229473830,Ar7,ArO,317892436,ArO,4347168260,Aq8,Aqg,ApZ,Aqh]⟩,⟨[AgR,AA,GC,An,Au,Ao,Aq,Ap,AQ,A2,Ad,Ak,KU,Ajf,B0,CA,NB],[2,Aqj,Aqe,3648,1600,Aqk,20,77245711874,1955789897,2754288526,1381601380,11396292910,Aq8,Aqg,2114736115,ApZ,Aqh]⟩,⟨[AgR,AA,GC,AP,An,Ao,Aq,CH,Ap,AQ,A2,BH,KU,Ajf,Cz,AK,NB],[5,Asn,Arn,24011465350,897243279,Axz,50,AxD,189014211145,12984261390,10468937783,AxA,-5990182570,Aro,AxB,AxC,Arp]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,BH,KU,Ajf,Cz,Ab,A6,AN,A9,AE,NB],[5,Asn,Arn,26509475119,Axz,50,ADR,AxA,-5990182570,Aro,AxB,AxC,AxD,20937875566,36995726740,64208725070,Arp]⟩,⟨[AgR,AA,GC,AP,Ao,Aq,CH,Ap,A2,Al,Ae,Ak,KU,Ajf,CB,AK,NB],[2,Aqj,Aqe,2301909211,Aqk,20,AxE,78590175790,Aq7,AAQ,5452125344,AxF,Aq8,Aqg,ApZ,17048625156,Aqh]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,KU,Ajf,CB,Ab,A6,AN,A9,AE,CM,NB],[2,Aqj,Aqe,Axx,Aqk,20,Ar7,Aq8,Aqg,ApZ,Axy,AxE,ArO,AAZ,26717194172,AxF,Aqh]⟩,⟨[AgR,AA,GC,Az,Av,Ag,Ax,Ao,Aq,Be,Ad,Ak,Op,Ajg,AZ,CV,NB],[2,Aqj,Aqe,10667269299,32013271272,6767152880,2021152991,Aqk,20,Aq7,611328381,24084712800,3848968644,Aqg,74924631804,Arl,Aqh]⟩,⟨[AgR,AA,GC,AP,Ao,Aq,CH,Ap,AQ,A2,BH,Ae,Op,Ajg,Df,AK,NB],[3,AsF,Asl,4124057225,AsG,30,Ar5,ADK,Axv,7049729625,ApZ,15085115455,7756097216,Ar6,Ar5,23248567415,Asm]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,BH,Op,Ajg,Df,Ab,A6,AN,A9,AE,NB],[3,AsF,Asl,4124058425,AsG,30,ADL,ApZ,7756097216,Ar6,Ar5,AuI,Ar5,14099459250,23157894738,42367069818,Asm]⟩,⟨[AgR,AA,GC,Az,An,Av,Ao,Aq,CH,Ap,A2,Ad,Ak,Op,Ajg,CC,NB],[2,Aqj,Aqe,3524562325,5248,8141055224,Aqk,20,Aq7,78496591866,1503408534,AvM,Axw,As8,Aqg,ApZ,Aqh]⟩,⟨[AgR,AA,GC,AP,An,Ao,Aq,CH,Ap,Ay,Ae,Ad,Ak,Op,Ajg,Dd,NB],[2,Aqj,Aqe,1796843679,3137546904,Aqk,20,4229473830,Ar7,ArO,317892436,ArO,4347168260,As8,Aqg,ApZ,Aqh]⟩,⟨[AgR,AA,GC,An,Au,Ao,Aq,Ap,AQ,A2,Ad,Ak,Op,Ajg,B0,CA,NB],[2,Aqj,Aqe,3648,1600,Aqk,20,77245711874,1955789897,2754288526,1381601380,11396292910,As8,Aqg,2114736115,ApZ,Aqh]⟩,⟨[AgR,AA,GC,AP,An,Ao,Aq,CH,Ap,AQ,A2,BH,Op,Ajg,Cz,AK,NB],[5,Asn,Arn,24011465350,897243279,Axz,50,AxD,189014211145,12984261390,10468937783,AxA,5990182570,Aro,AxB,AxC,Arp]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,BH,Op,Ajg,Cz,Ab,A6,AN,A9,AE,NB],[5,Asn,Arn,26509475119,Axz,50,ADR,AxA,5990182570,Aro,AxB,AxC,AxD,20937875566,36995726740,64208725070,Arp]⟩,⟨[AgR,AA,GC,AP,Ao,Aq,CH,Ap,A2,Al,Ae,Ak,Op,Ajg,CB,AK,NB],[2,Aqj,Aqe,2301909211,Aqk,20,AxE,78590175790,Aq7,AAQ,5452125344,AxF,As8,Aqg,ApZ,17048625156,Aqh]⟩,⟨[AgR,AA,GC,An,Ao,Aq,Ap,Op,Ajg,CB,Ab,A6,AN,A9,AE,CM,NB],[2,Aqj,Aqe,Axx,Aqk,20,Ar7,As8,Aqg,ApZ,Axy,AxE,ArO,AAZ,26717194172,AxF,Aqh]⟩,⟨[AgS,Jw,AP,An,Ao,Af,Ar,AB,Ap,A2,PD,MX,Ah,KO,Wv,Bm,NC],[1,AqW,AtL,AtM,AuJ,AuK,10,ApZ,ArD,ArE,Arf,7818102111,AA0,AvO,AqX,AxG,AqY]⟩,⟨[AgS,Jw,An,Ag,Ao,Af,Ar,AB,Ap,A2,Ah,KO,Wv,Bm,I3,Ba,NC],[1,AqW,AtM,AtL,AuJ,AuK,10,ApZ,ArD,ArE,AtN,AvO,AqX,AxG,7818102111,-197588616,AqY]⟩,⟨[AgS,Jw,An,Ag,Ao,Af,Ar,AB,Ap,A2,Ah,KO,Wv,Bm,Lq,Bj,NC],[1,AqW,AtM,AtL,AuJ,AuK,10,ApZ,ArD,ArE,AtN,AvO,AqX,AxG,-7752239239,65862872,AqY]⟩,⟨[AgS,Jw,AP,An,Ao,Af,Ar,AB,Ap,A2,Ah,KO,Wv,Bm,OJ,OL,NC],[1,AqW,AtL,AtM,AuJ,AuK,10,ApZ,ArD,ArE,AA0,AvO,AqX,AxG,7620513495,Arf,AqY]⟩,⟨[AgS,An,Ag,Ao,Af,Ar,AB,Ap,A2,PD,Ah,BJ,HU,Oe,Aji,As,NC],[1,13075387190,4037082720,AuJ,AuK,10,ApZ,ArD,ArE,Arf,3962933250,2842616861,2487742625,65732739,AqX,AqW,AqY]⟩,⟨[AgS,AA,An,Ao,Af,Ar,AB,Ap,Ay,Al,Ah,Bk,AF,Lm,OK,Ajl,Z1],[1,Arf,6550561845,AvQ,AvR,10,ApZ,AtK,3721,4135893627,5611084252,AxI,1194465859,ABc,AqW,AqX,AqY]⟩,⟨[AgS,AA,Jw,An,Ao,Af,Ar,AB,Ay,A2,Lm,KX,NB,Nt,TU,AK,AbX],[1,Arf,AqW,ABd,AuJ,AuK,10,ApZ,Arm,AtK,ABc,AvO,AqX,AqY,6805550111,AA0,AtN]⟩,⟨[AgS,AA,Jw,Az,An,Ao,Af,Ar,AB,Ap,A2,Lm,KX,NB,Nt,AK,NX],[1,Arf,AqW,6805550111,ABd,AuJ,AuK,10,ApZ,ArD,ArE,ABc,AvO,AqX,AqY,AA0,AxG]⟩]
theorem AFd:FQ.allOk 16 AFc=true:=by decide +kernel
@[reducible] def AFi:List FQ.C:=[⟨[AgS,AA,Az,An,Ao,Ar,Ap,A2,Ah,BQ,BO,Lm,K6,As,Ns,C7,Db,Nk],[3,AsF,ABs,ABt,AsG,30,ABu,ABv,AuI,ABw,ABx,30572847859,-5773452966,Asl,Ar6,ABy,As7,Asm]⟩,⟨[AgS,AA,Jw,Az,An,Ao,Ar,Ap,A2,Ah,BQ,BO,Lm,O1,Xf,C7,Db,NC],[3,AsF,Asl,ABs,ABt,AsG,30,ABu,ABv,AuI,ABw,ABx,30572847859,5773452966,Ar6,ABy,As7,Asm]⟩,⟨[AgS,AA,Jw,Az,An,Ao,Ar,Ap,A2,Ah,BQ,BO,Lm,Wv,O4,C7,Db,NC],[3,AsF,Asl,ABs,ABt,AsG,30,ABu,ABv,AuI,ABw,ABx,30572847859,Ar6,5773452966,ABy,As7,Asm]⟩,⟨[AgS,Jw,Az,An,Ao,Ar,Ap,A2,Ah,BQ,BO,Lo,Ba,WP,WH,Xz,C7,Db],[3,Asl,ABs,ABt,AsG,30,ABu,ABv,AuI,ABw,ABx,29980082011,-592765848,Ar6,Asm,5773452966,ABy,As7]⟩]
theorem AFj:FQ.allOk 17 AFi=true:=by decide +kernel
@[reducible] def AFq:List FQ.C:=[⟨[AgR,AA,GC,Ax,Ao,Aq,CH,Ap,PG,AQ,A2,D5,Ak,KO,Nr,AK,WP,B9],[2,Aqj,Aqe,4229474630,Aqk,20,1409819362,Arm,5248,1222655962,Arg,5248,AAR,Aq8,Aqg,5582855180,Aqh,ApZ]⟩,⟨[AgS,Jw,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,PD,MX,Ah,AG,.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv14,CT,UY],[5,Arn,As9,Ata,AsH,Ar8,50,Aso,Atb,AsI,Arw,Asn,17769072611,Atc,1172092773,Aro,Arw,Arp]⟩,⟨[AgS,Jw,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,PD,MX,Ah,KO,Wv,CT,NC],[5,Arn,As9,Ata,AsH,Ar8,50,Aso,Atb,AsI,Arw,Asn,17769072611,Atc,Atd,Aro,Arw,Arp]⟩,⟨[AgS,Jw,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,Ah,KO,Wv,CT,I3,Ba,NC],[5,Arn,As9,Ata,AsH,Ar8,50,Aso,Atb,AsI,Arw,Atc,Atd,Aro,Arw,17769072611,-987943080,Arp]⟩,⟨[AgS,Jw,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,Ah,KO,Wv,CT,Lq,Bj,NC],[5,Arn,As9,Ata,AsH,Ar8,50,Aso,Atb,AsI,Arw,Atc,Atd,Aro,Arw,-17439758251,329314360,Arp]⟩,⟨[AgS,Jw,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,Ah,KO,Wv,CT,OJ,OL,NC],[5,Arn,As9,Ata,AsH,Ar8,50,Aso,Atb,AsI,Arw,Atc,Atd,Aro,Arw,16781129531,Asn,Arp]⟩,⟨[AgS,Jw,An,Ag,Ao,Ar,Ap,BS,A2,Bf,PD,Ah,BJ,HU,AT,Aji,Op,NC],[2,Aqe,33850470996,20582791084,Aqk,20,76287057877,Arl,3712942523,Arl,Aqj,4691032574,5685233722,1458686402,10550396544,Aqg,1889864902,Aqh]⟩,⟨[AgS,Jw,An,Ag,Ao,Ar,Ap,BS,A2,Bf,PD,Ah,BJ,HU,AT,ZU,Ns,NC],[2,Aqe,33850470996,20582791084,Aqk,20,76287057877,Arl,3712942523,Arl,Aqj,4691032574,5685233722,1458686402,10550396544,1593249268,Aqg,Aqh]⟩,⟨[AgS,Jw,An,Ag,Ao,Ar,Ap,BS,A2,Bf,PD,Ah,BJ,HU,AT,O1,Wv,NC],[2,Aqe,33850470996,20582791084,Aqk,20,76287057877,Arl,3712942523,Arl,Aqj,4691032574,5685233722,1458686402,10550396544,1593249268,Aqg,Aqh]⟩,⟨[AgS,AA,An,Ag,Ao,Af,Ar,AB,Ap,A2,MX,Ah,Bk,As,Ajj,BG,Qh,Nt],[1,Arf,AtM,AtL,AvQ,AvR,10,ApZ,ArD,ArE,7620513495,AtN,AxI,AqW,AqX,AvS,AvS,AqY]⟩,⟨[AgS,AA,An,Ag,Ao,Af,Ar,AB,Ap,A2,MX,Ah,Bk,Og,Ajk,BG,Kp,NL],[1,Arf,AtM,AtL,AvQ,AvR,10,ApZ,ArD,ArE,7620513495,AtN,AxI,AqW,AqX,AvS,AvS,AqY]⟩,⟨[AgS,AA,An,Ag,Ao,Af,Ar,AB,Ap,A2,Ah,Bk,Lm,Og,Ajl,BG,Ag0,NL],[1,Arf,AtM,AtL,AvQ,AvR,10,ApZ,ArD,ArE,AtN,AxI,ABc,AqW,AqX,AvS,AvS,AqY]⟩,⟨[AgS,AA,Av,Ao,Af,Ar,AB,Ap,Ay,Bf,MX,Ah,Aj,BO,KU,As,.le (.mul (-9) (.k 256)) xv14,NC],[2,Aqj,11932394331,9017373838,6755980390,20,Arl,Ar7,14269860491,7513880101,8947349248,2950381250,5587243589,-7513880101,2348670771,Aqe,Aqg,Aqh]⟩,⟨[AgS,AA,Jw,An,Ao,Ar,Ap,BS,Ah,BO,Lm,KX,NB,Nt,Ab,Br,AN,NX],[1,Arf,AqW,20026853361,AuH,10,AtK,ApZ,15738529692,5275198272,13590602021,-796624634,AqX,AqY,-2960635402,5134215811,Arg,14122356606]⟩,⟨[AgS,AA,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,MX,Ah,BO,K0,As,WP,WH],[5,Asn,As9,Ata,AsH,Ar8,50,Aso,Atb,AsI,Arw,16781129531,Atc,AxJ,Atd,Arn,Aro,Arp]⟩,⟨[AgS,AA,Jw,Ag,Bh,Ao,Ar,AB,Ay,A2,MX,Ah,BO,K3,NK,NL,TL,AU],[4,AAS,AAT,45210814660,ArO,4522786896,40,563929844,303456441976,160000000800,4382737716,5900762500,-8271779812,3592714845,AAU,AAV,22605414772,85746697000]⟩,⟨[AgS,AA,Jw,Az,An,Ao,Af,Ar,AB,Bf,BO,Lm,K3,NK,NL,N9,AK,AZ],[9,1778297544,2695442157,40570501469,33270671262,25062386642,14886116126,90,1268842149,12407669718,-12407669718,2546509857,2811120655,444923451,2095961895,AsI,43048914388,360000001800]⟩,⟨[AgS,AA,Jw,Az,An,Ao,Ar,AB,Ap,A2,BO,Lm,K3,NK,NL,N9,AK,CJ],[1,Arf,AqW,12777898011,8658779960,AuH,10,ApZ,ArD,ArE,Axu,10207022957,-514659712,AqX,AqY,Ar8,12777894290,Axu]⟩]
theorem AFr:FQ.allOk 17 AFq=true:=by decide +kernel
@[reducible] def AFs:List FQ.C:=[⟨[AgS,AA,Jw,Az,An,Ao,Af,Ar,AB,Ap,A2,MX,BO,K3,NK,NL,AK,DI],[5,Asn,Arn,7375953125,9385777642,AsH,Ar8,50,Aso,189660276235,10339724765,16781129531,AxJ,Atd,Aro,Arp,18678641906,Arw]⟩,⟨[AgS,AA,Jw,AP,Av,Ag,Ao,Af,Ar,Ap,BS,A2,MX,BO,K3,NK,NL,E7],[2,Aqj,Aqe,63551616880,45480540410,1691784284,27945525006,25684131558,20,Arm,Arl,Arg,60139622254,-33110016604,11248816511,Aqg,Aqh,33391981526]⟩,⟨[AgS,AA,Jw,An,Ao,Ar,AB,Ap,Ah,BO,Lm,K3,NK,NL,N9,Ab,Br,AN],[1,Arf,AqW,21436677971,AuH,10,ApZ,AtK,12777898011,Axu,10207022957,-514659712,AqX,AqY,Ar8,-3721,Axu,Arg]⟩,⟨[AgS,AA,An,Ao,Ar,Ai,Bf,Ah,BQ,BO,AS,Lm,K6,As,Ns,AZ,Dy,Nk],[27,5334892632,ABe,ABf,270,ABg,ABh,ABi,ABj,ABk,ABl,ADS,-51961076694,ABm,ABn,ABo,ABp,ABq]⟩,⟨[AgS,AA,Ao,Ar,Ap,A2,BO,Lm,K6,As,Ns,Cl,Nk,Kj,FI,AK,Adp,L4],[1,Arf,AuH,10,ArD,ArE,ABr,11698985437,-1783502517,AqW,AqX,ABr,AqY,10133970585,18599250471,8448504310,ABd,ApZ]⟩,⟨[AgS,AA,AP,Bh,Ao,Ar,Ap,A2,Lm,As,Ns,Dc,K6,Nk,Kj,AK,.le xv9 (.k 834),TS],[21,4149360936,55342908049,43293899800,23744631204,210,796573160187,43426844013,63844315017,6289365033,1038154719,ABr,8005041933,4890577755,86321911174,268335780090,5698148279,248427182740]⟩,⟨[AgS,Bh,Ao,Ar,Ap,A2,PD,BO,Lm,K6,As,Ns,Cl,Nk,Kj,FI,AK,Aju],[1,ABd,AuH,10,ArD,ArE,Arf,-745981240,1350654381,-514659712,AqW,AqX,ABr,AqY,10133970585,8448508031,8448504310,ApZ]⟩,⟨[AgS,AA,Az,An,Ao,Ar,Ap,A2,BO,Lm,K6,As,Ns,Ce,Dc,Nk,I2,AK],[2,Aqj,8402511842,Axx,Aqk,20,Arm,Arg,7107970265,20296351484,Aq8,Aqe,Aqg,5698145655,ApZ,Aqh,11150276247,Axy]⟩,⟨[AgS,AA,An,Ao,Ar,Ap,Ah,BO,Lm,K6,As,Ns,Dc,Nk,I2,Ab,Br,AN],[2,Aqj,42591391020,Aqk,20,Ar7,31195094462,12806115920,31692642794,Aq8,Aqe,Aqg,ApZ,Aqh,28244713212,-5639305882,11396291310,ArO]⟩,⟨[AgS,AA,AP,An,Ao,Ar,Ap,A2,BO,Lm,K6,As,Ns,Ct,AK,Nk,TS,FH],[2,Aqj,2688917190,17035594998,Aqk,20,Arm,Arg,-2726065296,628280362,2148813575,Aqe,Aqg,ApZ,28375437800,Aqh,18351830436,1316240686]⟩,⟨[AgS,AA,An,Bh,Ao,Ar,Ap,A2,MX,BO,K6,As,Ns,E7,AK,Nk,TS,Aju],[16,3161417856,162143529360,27186356748,18091147584,160,606912883952,33087119248,29332475864,-38987881748,18796431255,4791897168,790975024,11801525000,216247833640,3726154480,108123946588,2255719376]⟩,⟨[AgS,AA,Jw,An,Ao,Ar,Ai,Bf,Ah,BQ,BO,AS,Lm,O1,Xf,AZ,Dy,NC],[27,5334892632,ABm,ABe,ABf,270,ABg,ABh,ABi,ABj,ABk,ABl,ADS,51961076694,ABn,ABo,ABp,ABq]⟩,⟨[AgS,AA,Jw,Av,Bh,Ao,Ar,Ap,A2,BQ,BO,AS,Lm,O1,Xf,Dc,NC,Kj],[2,Aqj,Aqe,11048012016,5248,Aqk,20,Arm,Arg,748448803,3655165771,9150950149,10396947284,As8,Aqg,ApZ,Aqh,3698830053]⟩,⟨[AgS,AA,Jw,An,Ao,Ar,Ap,A2,Ah,BO,Lm,O1,Xf,Ce,Cl,Dc,NC,I2],[4,AAS,AAT,48174255169,4522786896,40,ADM,ArO,42534938791,14215940530,40592702968,4878288068,AAU,2819652941,8576638369,Arl,AAV,22300552494]⟩,⟨[AgS,AA,Jw,An,Bh,Ao,Ar,Ap,A2,BQ,BO,Lm,O1,Xf,AX,Ct,AK,NC],[6,1185531696,1796961438,2908012930,Axv,6784180344,60,227592331482,12407669718,18351830436,46877295420,38588501958,7317432102,296615634,3428359622,As7,88554673022,1397307930]⟩,⟨[AgS,AA,Jw,An,Ao,Ar,Ai,Bf,Ah,BQ,BO,AS,Lm,Wv,O4,AZ,Dy,NC],[27,5334892632,ABm,ABe,ABf,270,ABg,ABh,ABi,ABj,ABk,ABl,ADS,ABn,51961076694,ABo,ABp,ABq]⟩,⟨[AgS,AA,Jw,Az,An,Av,Ao,Ar,Ap,A2,BO,AS,Lm,Wv,O4,Ce,Dc,NC],[2,Aqj,Aqe,968994344,3962779060,4178281412,Aqk,20,Arm,Arg,3391211516,7433517498,12862833986,Aqg,As8,1981386906,ApZ,Aqh]⟩,⟨[AgS,AA,Jw,An,Bh,Ao,Ar,Ap,A2,BQ,BO,Lm,Wv,O4,AX,Ct,AK,NC],[6,1185531696,1796961438,2908012930,Axv,6784180344,60,227592331482,12407669718,18351830436,46877295420,38588501958,296615634,7317432102,3428359622,As7,88554673022,1397307930]⟩,⟨[AgS,Jw,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,Ah,BO,Lo,Ba,WP,WH,Zr],[5,Arn,As9,Ata,AsH,Ar8,50,Aso,Atb,AsI,Arw,Atc,AxJ,-17769072611,-987943080,Aro,Arp,Atd]⟩,⟨[AgS,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,Ah,BO,Lo,Ba,WP,WH,Q2,As],[5,As9,Ata,AsH,Ar8,50,Aso,Atb,AsI,Arw,Atc,AxJ,-17769072611,-987943080,Aro,Arp,Atd,Arn]⟩,⟨[AgS,Jw,An,Ao,Ar,Ai,Bf,Ah,BQ,BO,AS,Lo,Ba,WP,WH,Xz,AZ,Dy],[27,ABm,ABe,ABf,270,ABg,ABh,ABi,ABj,ABk,ABl,269820738099,-5334892632,ABn,ABq,51961076694,ABo,ABp]⟩,⟨[AgS,Jw,Az,An,Av,Ao,Ar,Ap,A2,BO,AS,Lo,Ba,WP,WH,Xz,Ce,Dc],[2,Aqe,968994344,3962779060,4178281412,Aqk,20,Arm,Arg,3391211516,7433517498,12467656754,-395177232,Aqg,Aqh,As8,1981386906,ApZ]⟩,⟨[AgS,Jw,An,Ao,Ar,Ap,A2,Ai,Ah,BO,AS,Bl,Lo,Ba,WP,WH,Xz,Ct],[2,Aqe,2112124184,Aqk,20,78929771056,1070229344,6131321124,2112118936,-1409824610,5032999435,2400518063,12467656754,-395177232,Aqg,Aqh,As8,ApZ]⟩,⟨[AgS,Jw,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,Ah,BO,Lq,Bj,WP,WH,Zl],[5,Arn,As9,Ata,AsH,Ar8,50,Aso,Atb,AsI,Arw,Atc,AxJ,-17439758251,329314360,Aro,Arp,Atd]⟩,⟨[AgS,Az,An,Bh,Ao,Af,Ar,AB,Ap,A2,BQ,AS,Lq,Bj,WP,WH,Q4,As],[24,40725981004,105844691268,15964218012,31803943386,4667222010,240,3383579064,ADO,49630678872,5321406004,72000143730,48517889576,1580708928,AAX,AAY,-10018222083,AAW]⟩,⟨[AgS,Jw,Az,Av,Ao,Ar,Ap,BS,A2,Ah,BQ,BO,AS,Lq,Bj,WP,WH,XD],[1,AqW,1197044553,3483697788,AuH,10,ArD,ApZ,ArE,845892142,426763609,1421273288,3853924984,4043971873,65862872,AqX,AqY,796624634]⟩,⟨[AgS,Jw,Az,An,Bh,Ao,Ar,AB,Ap,A2,Bf,B1,BO,AS,OJ,OL,WP,WH],[3,Asl,7513530147,7468396526,224391872,9568006716,30,As7,115832278818,4167721782,1357408718,3087958272,-4669758862,6156110266,218901293,AsF,Ar6,Asm]⟩]
theorem AFt:FQ.allOk 17 AFs=true:=by decide +kernel
@[reducible] def AFA:List FQ.C:=[⟨[AgS,AA,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,MX,Ah,Bk,As,Ajj,Ck,G1,Nt],[10,AA1,AA2,AA3,AA4,AA5,100,Aq7,AA6,AA7,AA8,33562259062,AA9,ABa,2994935730,ABb,AvP,AvP,AxH]⟩,⟨[AgS,AA,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,MX,Ah,Bk,Og,Ajk,Ck,G3,NL],[10,AA1,AA2,AA3,AA4,AA5,100,Aq7,AA6,AA7,AA8,33562259062,AA9,ABa,2994935730,ABb,AvP,AvP,AxH]⟩,⟨[AgS,AA,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,MX,Ah,Bk,Og,Ajl,Ck,Ku,NL],[10,AA1,AA2,AA3,AA4,AA5,100,Aq7,AA6,AA7,AA8,33562259062,AA9,ABa,2994935730,ABb,AvP,AvP,AxH]⟩,⟨[AgS,AA,An,Ao,Af,Ar,AB,Ap,Ay,Bf,A1,Ah,Bk,AF,PL,Lm,Ajl,Ck,Z1],[2,Aqj,7767255771,4320032296,2058638848,20,Arl,Ar7,4791904610,2395948584,2937919335,2950381250,1128949840,3729551997,Aqe,1288513786,Aqg,Aqe,Aqh]⟩,⟨[AgS,An,Ag,Ao,Af,Ar,AB,Ap,A2,PD,Ah,Bk,Abo,I3,UF,Ajo,BG,Ag0,Cp],[1,AtM,AtL,AvQ,AvR,10,ApZ,ArD,ArE,Arf,AtN,AxI,AqW,811665939,AqY,AqX,2516871926,1751609043,Ar6]⟩,⟨[AgS,Az,An,AH,Ao,Af,Ar,AB,Ap,A2,PD,Bk,AF,I3,UF,Ajo,BG,C6,Cp],[5,7375953125,19236084830,102197247,10595686246,4942202626,50,Aso,189660276235,10339724765,Asn,825750780,20408828913,4058329695,Arp,Aro,AxH,Arn,741539085]⟩]
theorem AFB:FQ.allOk 18 AFA=true:=by decide +kernel
@[reducible] def AFK:List FQ.C:=[⟨[AgS,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,PD,Ah,Bk,As,PL,I3,UG,Ajm,Ck,Gz],[10,AA2,AA3,AA4,AA5,100,Aq7,AA6,AA7,AA8,AA1,AA9,ABa,1140167771,1854767959,35538145222,AxH,ABb,6512461059,1483078170]⟩,⟨[AgS,Az,An,Ao,Af,Ar,AB,Ap,Ay,Bf,PD,Ah,Bk,PL,AbE,I3,UG,Ajm,Ck,GK],[7,3371275789,19183013068,15120113036,7205235968,70,986877227,280000001400,34106696206,21019308516,1383120312,6955058586,8162487264,1994441959,102013052,26700970089,1630192585,346051573,5254827129,1140167771]⟩,⟨[AgS,An,Ao,Af,Ar,AB,Ap,Ay,Ai,Bf,PD,Ah,Bk,PL,I3,Ajn,Ajo,GK,.le xv18 (.sub (.mul (4) xv11) (.k 256)),Ck],[1,2414339399,AvQ,AvR,10,ApZ,AtK,3583072479,2345345705,1791205560,Arf,AtN,762218676,AqW,2602871499,AqY,AqX,1172508443,706739133,447801390]⟩,⟨[AgS,An,Bh,Ao,Af,Ar,AB,Ap,A2,PD,Ah,Bk,AF,PL,I3,Ajn,Ajo,GK,OS,Ck],[4,17930460126,7164822240,8640064592,4117277696,40,563929844,ADM,ArO,AAS,5900762500,3048874704,8273102530,AAT,10411485996,AAV,AAU,553482507,1309594733,1791205560]⟩]
theorem AFL:FQ.allOk 19 AFK=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.uAoT
open ProximityPrize.SubmissionBinaryLower.uAoT
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10 → q10
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11 → q11
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12 → q12
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q14
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → q15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q17
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → q18
open ProximityPrize.SubmissionBinaryLower.FQ renaming f19 → q19
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f3 → q3
open ProximityPrize.SubmissionBinaryLower.FQ renaming f4 → q4
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9
open ProximityPrize.SubmissionBinaryLower.ucx renaming f16 → w16
open ProximityPrize.SubmissionBinaryLower.ucx renaming f17 → w17


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uChR:MixRules62 .psi 256 ⟨8658779960,9789476684,-12777894290,2058638848,5660659798,-7719298246,-1524769892,0,197588616,9194488871,140982461,40000000200,-3040205477,10,299493573,0,49435939⟩ 232884655:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hc
  have x:=h.q.hL
  have y:=h.pay.pole.1
  have u1:=h.q.hi
  have u4:=h.q.hr
  have u5:=h.limit
  have u6:=h.q.he.1
  have u8:=h.q.hv.1
  have v3:=hz.hv
  have v4:=h.q.he.2
  have v5:=h.pay.pos
  have v6:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨o,m,v0,d2⟩|⟨o,m⟩|⟨o,m⟩|⟨o,m⟩|⟨o,m⟩
  ·have mixZ:=uAHp (by decide) o mix (by decide)
   obtain ⟨l,f0,k0,g0⟩:=mixZ
   exact q15 AEV 0 payContra73 t u1 h.b0 h.cz v5 y un ue ezr erz kwz o m d2 g0
  ·rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩
   ·have mixZ:=uuq (by decide) o mix (by decide)
    try simp only[ubq,psiSpec] at mixZ
    obtain ⟨j,n⟩:=mixZ
    exact q16 AFb 0 payContra73 t x u6 u8 v6 u4 h.b0 h.cz av ezr erz o m l f0 n
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     exact q16 AFb 1 payContra73 t x v4 h.b0 h.cz u5 y re ut rb ez o m f0 j d
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     exact q16 AFb 2 payContra73 t x u1 h.b0 h.cz y rb o m f0 j n c1 ve vr d
   ·have mixZ:=uuq (by decide) o mix (by decide)
    try simp only[ubq,psiSpec] at mixZ
    obtain ⟨j,n⟩:=mixZ
    exact q16 AFb 3 payContra73 t x u6 u1 u8 u4 h.b0 h.cz u5 y ut erz o m g0 n
   ·have mixZ:=uuq (by decide) o mix (by decide)
    try simp only[ubq,psiSpec] at mixZ
    obtain ⟨j,n⟩:=mixZ
    rcases h.zero66 with a0|a0|a0|a0
    ·exact q1 Afw 1 l a0
    ·exact q3 AfA 0 f0 a0
    ·rcases h.vCases with s|⟨s,m0,q0,t0,i2,a2⟩
     ·rcases h.zero67 with e0|e0|e0|⟨e0,y0⟩|e0|e0|e0;exact q1 Afw 1 l e0;exact q3 AfA 0 f0 e0;exact q16 AEX 0 payContra73 t x u6 u1 u8 u4 h.b0 h.cz u5 y ut erz o m n e0;exact q16 AFb 4 payContra73 t x u1 u4 h.b0 h.cz u5 y ut erz o m n a0 s y0;exact q16 AFb 5 payContra73 t x u1 u4 h.b0 h.cz y ut erz o m g0 n a0 s e0;exact q16 AFb 6 payContra73 t x u1 u4 h.b0 h.cz u5 y ut erz o m n a0 s e0;exact q16 AFb 7 payContra73 t x u6 u1 u4 h.b0 h.cz u5 y ut erz o m n s e0
     ·obtain ⟨ve,vr,vw,_⟩:=v3 s
      exact q16 AFb 8 payContra73 t x u1 h.b0 h.cz y o m g0 n a0 s m0 a2 vr vw
    ·rcases h.zero67 with s|s|s|⟨s,m0⟩|s|s|s;exact q1 Afw 1 l s;exact q3 AfA 0 f0 s;exact q16 AFb 9 payContra73 t x u6 u1 u8 u4 h.b0 h.cz y ut erz o m n a0 s;exact q16 AFb 10 payContra73 t x u6 u1 u8 h.b0 h.cz y un ezr erz o m n a0 m0;exact q16 AFb 11 payContra73 t x u6 u4 h.q.ha h.b0 h.cz y ut ezr erz o m g0 n s;exact q16 AFb 12 payContra73 t x u6 u1 u4 h.b0 h.cz y ut ezr erz o m n a0 s;exact q16 AFb 13 payContra73 t x u6 u1 u4 h.b0 h.cz y ut ezr erz o m n a0 s
   ·have mixZ:=uuq (by decide) o mix (by decide)
    try simp only[ubq,psiSpec] at mixZ
    obtain ⟨j,n⟩:=mixZ
    exact q16 AFb 14 payContra73 t x u1 h.q.ha h.b0 h.cz y re ut ezr erz o m k0 g0 n
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     rcases h.noGPay with s|⟨s,m0⟩|s;exact q8 AfK 8 u6 u8 v6 h.b0 h.so az hz.hw o s;exact q1 Afw 1 l s;rcases h.zero67 with e0|e0|e0|⟨e0,y0⟩|e0|e0|e0;exact q1 Afw 1 l e0;exact q3 AfA 0 f0 e0;exact q16 AFb 15 payContra73 t x u4 h.b0 h.cz u5 y ut ue erz hz.hw o m j d e0;exact q17 AFr 0 payContra73 t x u4 h.b0 h.cz u5 y h.oddLimit re ut ay erz o m j d y0;exact q16 AFb 16 payContra73 t x u6 u1 u4 h.b0 h.cz y ut erz o m g0 j d e0;exact q16 AEX 1 payContra73 t x u4 h.b0 h.cz u5 y re ut ue erz o m j d e0;exact q16 AEX 2 payContra73 t x u6 u1 u4 h.b0 h.cz u5 y ut erz o m j d e0
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     exact q16 AFb 17 payContra73 t x u1 h.b0 h.cz y rb o m g0 j n c1 ve vr d
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     rcases h.zero67 with s|s|s|⟨s,m0⟩|s|s|s;exact q1 Afw 1 l s;exact q3 AfA 0 f0 s;exact q16 AEX 0 payContra73 t x u6 u1 u8 u4 h.b0 h.cz u5 y ut erz o m d s;exact q16 AFb 18 payContra73 t x u4 h.b0 h.cz u5 y re ut ue erz o m j d m0;exact q16 AFb 19 payContra73 t x u6 u1 u4 h.b0 h.cz y ut erz o m g0 j d s;exact q16 AEX 1 payContra73 t x u4 h.b0 h.cz u5 y re ut ue erz o m j d s;exact q16 AEX 2 payContra73 t x u6 u1 u4 h.b0 h.cz u5 y ut erz o m j d s
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uuq (by decide) o mix (by decide)
     try simp only[ubq,psiSpec] at mixZ
     obtain ⟨a0,d⟩:=mixZ
     exact q16 AFb 20 payContra73 t x u1 h.b0 h.cz y o m g0 j n c1 ve vr vw d
  ·rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·exact q16 AFb 21 payContra73 t x u6 u8 v6 u4 h.b0 h.cz av ezr erz o m l f0 n
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFb 22 payContra73 t x v4 h.b0 h.cz u5 y re ut rb ez o m f0 j d
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFb 23 payContra73 t x u1 h.b0 h.cz y rb o m f0 j n c1 ve vr d
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·exact q16 AFb 24 payContra73 t x u6 u1 u8 u4 h.b0 h.cz u5 y ut erz o m g0 n
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·exact q16 AFd 0 payContra73 t x v4 u1 h.b0 h.cz u5 y un ez ezr erz o m g0 n
   ·have mixZ:=uih (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·exact q16 AFd 1 payContra73 t x u1 h.q.ha h.b0 h.cz y re ut ezr erz o m k0 g0 n
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 2 payContra73 t x v4 u1 h.b0 h.cz u5 y re ut rb o m g0 j d
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 3 payContra73 t x u1 h.b0 h.cz y rb o m g0 j n c1 ve vr d
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 4 payContra73 t x v4 h.b0 h.cz u5 y ut ue ez erz o m g0 j d
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uih (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 5 payContra73 t x u1 h.b0 h.cz y o m g0 j n c1 ve vr vw d
  ·rcases h.ucJ with ⟨l,f0⟩|⟨l,f0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩|⟨l,f0,k0,g0⟩
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·exact q16 AFd 6 payContra73 t x u6 u8 v6 u4 h.b0 h.cz av ezr erz o m l f0 n
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 7 payContra73 t x v4 h.b0 h.cz u5 y re ut rb ez o m f0 j d
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 8 payContra73 t x u1 h.b0 h.cz y rb o m f0 j n c1 ve vr d
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·exact q16 AFd 9 payContra73 t x u6 u1 u8 h.b0 h.cz u5 y ut ezr erz o m g0 n
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·exact q16 AFd 10 payContra73 t x v4 u1 h.b0 h.cz u5 y un ez ezr erz o m g0 n
   ·have mixZ:=uiS (by decide) o mix
    try simp only[ubq,psiSpec] at mixZ
    rcases mixZ with ⟨j,n⟩
    ·exact q16 AFd 11 payContra73 t x u1 h.q.ha h.b0 h.cz y re ut ezr erz o m k0 g0 n
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 12 payContra73 t x v4 u1 h.b0 h.cz u5 y re ut rb o m g0 j d
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 13 payContra73 t x u1 h.b0 h.cz y rb o m g0 j n c1 ve vr d
   ·rcases h.vCases with j|⟨j,n,j0,h0,d1,c1⟩
    ·have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 14 payContra73 t x v4 h.b0 h.cz u5 y ut ue ez erz o m g0 j d
    ·obtain ⟨ve,vr,vw,_⟩:=v3 j
     have mixZ:=uiS (by decide) o mix
     try simp only[ubq,psiSpec] at mixZ
     rcases mixZ with ⟨a0,d⟩
     ·exact q16 AFd 15 payContra73 t x u1 h.b0 h.cz y o m g0 j n c1 ve vr vw d
  ·have mixZ:=ums (by decide) o mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨l,f0,k0⟩|⟨l,f0,k0⟩|⟨l,f0⟩;exact q15 AEV 1 payContra73 t x u1 h.b0 h.so h.cz v5 y ut ez kz kwz o m k0;exact q15 AEV 2 payContra73 t x u1 h.b0 h.so v5 y ut ez kz kwz o m f0 k0;exact q15 AEV 3 payContra73 t x u1 h.b0 h.so h.cz v5 y ut ez kz kwz m l f0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have t:=h.q.hi
  have x:=h.pay.pole.1
  have d:=h.q.hL
  have u0:=h.pay.pos
  have u2:=h.q.hv.2
  have u3:=h.q.he.1
  have u4:=h.pay.floor
  have u5:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨o,m⟩|⟨o,m⟩|⟨o,m,v0⟩|⟨o,m,v0⟩|⟨o,m⟩
  ·rcases hf with l|l
   ·obtain ⟨j,c0⟩:=ust mix o
    by_cases neg:k-r+w<0
    ·rcases more.2 neg with aa|aa <;> linarith only[payContra73,h.bi,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,u3,u5,h.q.hr,h.so,h.q.hs,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,o,d,t,u2,h.b0,h.cz,u0,x,u4,ut,av,uk,cm,hg,ie,m,l,c0,neg,aa]
    ·linarith only[payContra73,h.bi,h.q.hK,h.q.ha,h.q.hc,h.q.hv.1,u3,u5,h.q.hr,h.so,h.q.hs,hw,un,um,uv,ur,ue,gr,re,her,ef,lf,rb,o,d,t,u2,h.b0,h.cz,u0,x,u4,ut,av,uk,cm,hg,ie,m,l,c0,neg]
   ·obtain ⟨j,c0⟩:=ust mix o
    exact q17 AFr 1 payContra73 d u3 t h.b0 h.so h.cz u0 x un av cm hg ie o m l c0
  ·rcases hf with l|l
   ·rcases h.far1 hg more o with j|j
    ·obtain ⟨n,y,p0⟩:=uip mix o (by decide)
     exact q16 AFd 16 payContra73 d u5 t h.b0 h.so h.cz u0 x ut cm hg ie o m l p0
    ·rcases h.bucket hg with n|⟨n,y⟩|⟨n,y⟩|⟨n,y⟩
     ·exact q1 Afw 5 j n
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      exact q16 AFd 17 payContra73 d t u2 h.b0 h.so h.cz u0 x ut ie o m l j y q0
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      exact q16 AFd 18 payContra73 d t u2 h.b0 h.so h.cz u0 x ut ie o m l n y q0
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      exact q16 AFd 19 payContra73 d u5 t h.b0 h.so h.cz u0 x ut ie o m l n y q0
   ·rcases h.far1 hg more o with j|j
    ·obtain ⟨n,y,p0⟩:=uip mix o (by decide)
     exact q17 AFr 2 payContra73 d u3 t h.b0 h.so h.cz u0 x un av cm hg ie o m l p0
    ·rcases h.bucket hg with n|⟨n,y⟩|⟨n,y⟩|⟨n,y⟩
     ·exact q1 Afw 5 j n
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      exact q17 AFr 3 payContra73 d u3 t h.b0 h.so h.cz u0 x un av ie o m l j y q0
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      exact q17 AFr 4 payContra73 d u3 t h.b0 h.so h.cz u0 x un av ie o m l n y q0
     ·obtain ⟨s,m0,q0⟩:=uip mix o (by decide)
      exact q17 AFr 5 payContra73 d u3 t h.b0 h.so h.cz u0 x un av ie o m l n y q0
  ·rcases id hp with l|⟨l,f0⟩|l;exact q3 AEt 0 o l;rcases usu mix o hp (by decide) with ⟨j,c0,j0⟩|⟨j,c0⟩;exact q16 AFd 20 payContra73 t u2 h.b0 h.so h.cz u0 x ut cm ie gr her o v0 f0 j0;exact q3 AEt 1 l j;rcases usu mix o hp (by decide) with ⟨j,c0,j0⟩|⟨j,c0⟩;exact q3 AEt 2 l j;exact q17 AFr 6 payContra73 d t u2 h.b0 h.cz x u4 ut av cm ie gr her hw v0 l c0
  ·obtain ⟨l,f0⟩:=uoU mix o (by decide) (by decide)
   exact q17 AFr 7 payContra73 d t u2 h.b0 h.cz x u4 ut av cm ie gr her hw o v0 f0
  ·obtain ⟨l,f0⟩:=uoU mix o (by decide) (by decide)
   exact q17 AFr 8 payContra73 d t u2 h.b0 h.cz x u4 ut av cm ie gr her hw o m f0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hi
  have x:=h.pay.pos
  have o:=h.pay.pole.1
  have u0:=h.q.hc
  have u2:=h.q.he.1
  have u3:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have rv:2*v≤r:=h.twoV73 hv
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨m,d0⟩:=mixCell
     exact q18 AFB 0 payContra73 u0 u2 n h.b0 h.so h.cz x o un av hg ie hs hL wax1 l m d0
    ·rcases uca nuq with j|⟨j,d⟩
     ·have m:=l
      obtain ⟨s,m0⟩:=mixCell
      exact q17 AFr 9 payContra73 u0 n u3 h.b0 h.so h.cz x o ut hg ie hs hL wax1 l s m0
     ·have m:=l
      obtain ⟨s,m0⟩:=mixCell
      exact q2 AEr 0 hg d s
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨m,d0,p0,x0⟩:=mixCell
     exact q18 AFB 1 payContra73 u0 u2 n h.b0 h.so h.cz x o un av hg ie hs wax1 wax3 l m x0
    ·rcases uca nuq with j|⟨j,d⟩
     ·have m:=l
      obtain ⟨s,m0,q0,t0⟩:=mixCell
      exact q17 AFr 10 payContra73 u0 n u3 h.b0 h.so h.cz x o ut hg ie hs wax1 wax3 l s t0
     ·have m:=l
      obtain ⟨s,m0,q0,t0⟩:=mixCell
      exact q2 AEr 1 hg d s
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨m,d0,p0,x0⟩:=mixCell
     exact q18 AFB 2 payContra73 u0 u2 n h.b0 h.so h.cz x o un av hg ie hs wax1 wax3 l m x0
    ·rcases uca nuq with j|⟨j,d⟩
     ·have m:=l
      obtain ⟨s,m0,q0,t0⟩:=mixCell
      exact q17 AFr 11 payContra73 u0 n u3 h.b0 h.so h.cz x o ut ie hs g0x0 wax1 wax3 l j t0
     ·have m:=l
      obtain ⟨s,m0,q0,t0⟩:=mixCell
      exact q2 AEr 2 hg d s
   ·rcases nu with l|l
    ·have j:=l
     obtain ⟨m,d0,p0⟩:=mixCell
     exact q18 AFB 3 payContra73 u0 n h.b0 h.so h.cz x o un av ur ie hs rv lmu g0x0 wax2 l p0
    ·have j:=l
     obtain ⟨m,d0,p0⟩:=mixCell
     exact q16 AFd 21 payContra73 u0 n h.b0 h.so h.cz x o un ue ie hs rv g0x0 wax0 wax2 p0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain l|l:=nu2;rcases nu with j|j;exact q19 AFL 0 payContra73 u2 n h.b0 h.so h.cz x o un av cm ie hs hL lmu2 g0x0 y2 y l j;exact q19 AFL 1 payContra73 u2 n h.b0 h.so h.cz x o un av cm ie hs lmu2 lmu g0x0 y2 y l j;rcases uca nuq2 with j|⟨j,d⟩;rcases nu with m|m;exact q19 AFL 2 payContra73 n h.b0 h.so h.cz x o un uv av cm ie hs lmu g0x0 y2 y l j m;exact q18 AFB 4 payContra73 n u3 h.b0 h.so h.cz x o ut cm ie hs lmu2 g0x0 y2 y l j m;rcases nu with m|m;exact q19 AFL 3 payContra73 n h.q.ha h.b0 h.so h.cz x o ut cm ie hs rv lmu g0x0 y2 y l d m;exact q18 AFB 5 payContra73 u2 n h.q.hs h.b0 h.so h.cz x o ut cm hs rv g0x0 y2 y l j m
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hi
  have x:=h.pay.pole.1
  have u0:=h.q.hc
  have u1:=h.q.hL
  have u2:=h.q.he.1
  have u4:=h.q.ha
  have u5:=high.w2
  have u6:=h.q.hv.1
  have u7:=h.pay.pos
  have u8:=h.q.he.2
  have v2:=h.q.hv.2
  have v3:=h.q.hp
  have v7:=h.pay.floor
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  refine Int.not_lt.mp ?_
  intro payContra73
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 9 u6 v2 u4 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 5 u6 v2 u4 h.b0 h.so hg hw m wax0
   ·obtain ⟨l,f0,k0⟩:=mixCell
    exact q17 AFr 12 payContra73 u0 u6 h.b0 h.so h.cz u7 x un av hg ie hw m wax0 wax1 wax2 k0
   ·obtain ⟨l,f0⟩:=mixCell
    obtain j|j:=step53 r 230;obtain o|o:=ubS v3 (by decide) 114;exact q9 AED 0 u8 u6 v2 u4 h.b0 h.so hg m wax0 o;exact q9 AED 1 u6 u4 h.b0 h.so hg ie m wax0 j o;rcases h.vCases with o|⟨o,d0,p0,x0,i1,k1⟩;obtain s|s:=ubS v3 (by decide) 115;exact q16 AFd 22 payContra73 u0 u1 n h.b0 h.so h.cz u7 un ut g0x0 wax0 wax1 f0 j o s;exact q16 AFd 23 payContra73 u0 u1 u2 n h.b0 h.so h.cz u7 x ut g0x0 wax0 wax1 f0 o s;obtain s|s:=ubS v3 (by decide) 115;exact q6 AfG 20 u8 hg m wax0 d0 x0 s;exact q17 AFr 13 payContra73 u0 u1 n h.b0 h.cz x v7 ie m g0x0 wax0 wax1 f0 o d0 k1 s
   ·obtain ⟨l,f0,k0,d⟩:=mixCell
    exact q17 AFr 14 payContra73 u0 u2 n h.b0 h.so h.cz u7 x un av hg ie m wax0 wax1 wax3 d
   ·obtain ⟨l,f0,k0⟩:=mixCell
    obtain j|j:=ubS v3 (by decide) 89;obtain o|o:=step53 k 165;exact q8 AfK 19 u6 v2 u4 h.b0 h.so hg m wax0 o;obtain s|s:=step53 i 0;exact q9 AED 3 u8 u6 u4 h.b0 hg la m wax0 j s;exact q17 AFr 15 payContra73 u0 u1 v2 u4 h.b0 h.cz u7 un ut hg ie m wax0 wax2 k0 o s;rcases h.vCases with o|⟨o,d0,p0,x0,i1,k1⟩;rcases h.ueM high with ⟨s,m0⟩|s|⟨s,m0,q0,t0⟩|⟨s,m0,q0,t0⟩;exact q17 AFr 16 payContra73 u0 u1 u2 n h.b0 h.so h.cz u7 av m g0x0 wax0 wax2 k0 j o s;exact q17 AFr 17 payContra73 u0 u1 u2 n h.b0 h.cz u7 x ut m g0x0 wax0 wax2 k0 j o s;exact q17 AFt 0 payContra73 u0 u1 u2 n h.b0 h.so h.cz u7 x ut hg m wax0 wax2 k0 o m0;exact q17 AFt 1 payContra73 u0 u1 u8 u6 v2 h.b0 h.so h.cz x v7 ut hg m wax0 wax2 k0 q0;exact q17 AFt 2 payContra73 u0 u1 n h.b0 h.cz u7 x ie m g0x0 wax0 wax2 k0 j o d0 k1
   ·rcases h.ubv high with ⟨l,f0⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d,w0⟩|⟨l,f0,k0,d,w0⟩
    ·obtain ⟨j,t,j0,_⟩:=mixCell
     exact q17 AFt 3 payContra73 u0 n h.b0 h.cz uv av ie lm m u5 g0x0 wax0 wax1 wax2 l f0 j0
    ·obtain ⟨j,t,j0,_⟩:=mixCell
     obtain o|o:=ubS v3 (by decide) 85;obtain s|s:=step53 r 170;exact q7 AEz 0 u6 v2 u4 hg lm m f0 s;rcases h.vCases with e0|⟨e0,y0,f1,x1,e2,p2⟩;obtain l0|l0:=step53 p 834;obtain n0|n0:=step53 k 213;obtain o0|o0:=step53 p 798;exact q9 AED 2 u8 u6 v2 m g0x0 wax0 f0 d o o0;exact q17 AFt 4 payContra73 u0 h.b0 h.cz x ut m g0x0 wax0 wax1 wax2 k0 j0 o s e0 n0 o0;exact q17 AFt 5 payContra73 u0 u8 u4 h.b0 h.cz x ut g0x0 wax1 wax2 d j j0 o e0 l0 n0;exact q17 AFt 6 payContra73 u4 h.b0 h.cz x ut cm m g0x0 wax0 wax1 wax2 k0 j0 o s e0 l0;exact q7 AEz 1 u8 v2 hg m u5 o e0 y0;rcases h.vCases with s|⟨s,m0,q0,t0,i2,a2⟩;exact q17 AFt 7 payContra73 u0 u2 n h.b0 h.cz x ut m g0x0 wax0 wax1 wax2 f0 d j0 o s;exact q17 AFt 8 payContra73 u0 n h.b0 h.cz x ie m g0x0 wax0 wax1 wax2 d j0 o s m0 a2
    ·rcases h.vCases with j|⟨j,t,j0,h0,d1,c1⟩
     ·obtain ⟨o,d0,p0,_⟩:=mixCell
      obtain s|s:=step53 k 213;exact q8 AEB 0 u8 lm m g0x0 wax0 f0 j s;obtain e0|e0:=step53 p 834;obtain l0|l0:=step53 a 0;exact q9 AED 4 u8 m g0x0 wax0 k0 d j s e0 l0;exact q17 AFt 9 payContra73 u0 u8 n h.b0 h.cz x ut m g0x0 wax0 wax1 wax2 d j p0 s l0;exact q17 AFt 10 payContra73 u0 n u4 h.b0 h.cz x ut hg m wax0 wax1 wax2 k0 j p0 s e0
     ·exact q6 AfG 0 u8 n u5 k0 j t
    ·obtain ⟨j,t,j0,_⟩:=mixCell
     exact q17 AFj 0 payContra73 u0 u2 n h.b0 h.cz x ut ie lm m g0x0 wax0 wax1 wax2 f0 d j0
    ·obtain ⟨j,t,j0,_⟩:=mixCell
     exact q17 AFj 0 payContra73 u0 u2 n h.b0 h.cz x ut ie lm m g0x0 wax0 wax1 wax2 f0 d j0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.ubv high with ⟨l,f0⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d,w0⟩|⟨l,f0,k0,d,w0⟩
     ·obtain ⟨j,t⟩:=mixCell
      exact q17 AFt 11 payContra73 u0 u1 n h.b0 h.cz uv av ie lm m u5 g0x0 wax0 y7 l f0 t
     ·obtain ⟨j,t⟩:=mixCell
      obtain o|o:=ubS v3 (by decide) 85;exact q17 AFt 12 payContra73 u0 u1 u6 u4 h.b0 h.cz x ut lm m u5 g0x0 wax0 y7 d t o;exact q17 AFt 13 payContra73 u0 u1 n h.b0 h.cz x ut ie m g0x0 wax0 y7 f0 k0 d t o
     ·rcases h.vCases with j|⟨j,t,j0,h0,d1,c1⟩
      ·obtain ⟨o,d0⟩:=mixCell
       exact q17 AFt 14 payContra73 u0 u1 n u4 h.b0 h.cz x ut lm m g0x0 wax0 y7 f0 d j d0
      ·exact q6 AfG 0 u8 n u5 k0 j t
     ·obtain ⟨j,t⟩:=mixCell
      exact q17 AFj 1 payContra73 u0 u1 u2 n h.b0 h.cz x ut ie lm m g0x0 wax0 y7 f0 d t
     ·obtain ⟨j,t⟩:=mixCell
      exact q17 AFj 1 payContra73 u0 u1 u2 n h.b0 h.cz x ut ie lm m g0x0 wax0 y7 f0 d t
    ·rcases h.ubv high with ⟨l,f0⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d⟩|⟨l,f0,k0,d,w0⟩|⟨l,f0,k0,d,w0⟩
     ·obtain ⟨j,t⟩:=mixCell
      exact q17 AFt 15 payContra73 u0 u1 n h.b0 h.cz uv av ie lm m u5 g0x0 wax1 ge8 l f0 t
     ·obtain ⟨j,t⟩:=mixCell
      exact q17 AFt 16 payContra73 u0 u1 u2 n u6 h.b0 h.cz x ut m u5 g0x0 wax1 ge8 f0 d t
     ·rcases h.vCases with j|⟨j,t,j0,h0,d1,c1⟩
      ·obtain ⟨o,d0⟩:=mixCell
       exact q17 AFt 17 payContra73 u0 u1 n u4 h.b0 h.cz x ut lm m g0x0 wax1 ge8 f0 d j d0
      ·exact q6 AfG 0 u8 n u5 k0 j t
     ·obtain ⟨j,t⟩:=mixCell
      exact q17 AFj 2 payContra73 u0 u1 u2 n h.b0 h.cz x ut ie lm m g0x0 wax1 ge8 f0 d t
     ·obtain ⟨j,t⟩:=mixCell
      exact q17 AFj 2 payContra73 u0 u1 u2 n h.b0 h.cz x ut ie lm m g0x0 wax1 ge8 f0 d t
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb2 g0x0 with l|⟨l,f0⟩|l;exact q17 AFt 18 payContra73 u1 u2 n h.b0 h.so h.cz u7 x un av ie m g0x0 g0x1 y y2 l;exact q17 AFt 19 payContra73 u2 n h.b0 h.so h.cz u7 x un av ie m g0x0 g0x1 y y2 l f0;rcases h.ubv high with ⟨j,t⟩|⟨j,t,j0,h0⟩|⟨j,t,j0,h0⟩|⟨j,t,j0,h0,d1⟩|⟨j,t,j0,h0,d1⟩;exact q17 AFt 20 payContra73 u1 n h.b0 h.cz uv av ie lm m u5 g0x0 g0x1 y y2 l j t;exact q17 AFt 21 payContra73 u1 u2 n u6 h.b0 h.cz x ut m u5 g0x0 g0x1 y y2 l t h0;exact q17 AFt 22 payContra73 u1 n h.b0 h.cz x ut uv ie m u5 high.w5 g0x0 g0x1 y y2 l h0;exact q17 AFj 3 payContra73 u1 u2 n h.b0 h.cz x ut ie lm m g0x0 g0x1 y y2 l t h0;exact q17 AFj 3 payContra73 u1 u2 n h.b0 h.cz x ut ie lm m g0x0 g0x1 y y2 l t h0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   rcases hb3 g0x0 with l|⟨l,f0,k0⟩|l;exact q17 AFt 23 payContra73 u1 u2 n h.b0 h.so h.cz u7 x un av ie m g0x0 g0x1 y y2 l;exact q17 AFt 24 payContra73 u2 n u4 h.b0 h.so h.cz u7 x ut lm u5 g0x0 g0x1 y y2 l f0;exact q17 AFt 25 payContra73 u1 u2 u6 h.b0 h.cz x v7 ut ie lm m u5 g0x0 g0x1 y y2 l
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by omega)
   simp only[ubq,psiSpec] at y2
   exact q17 AFt 26 payContra73 u1 u2 n u4 h.b0 h.cz u7 x ut av la m u5 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
