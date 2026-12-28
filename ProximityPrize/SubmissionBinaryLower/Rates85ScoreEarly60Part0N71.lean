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
namespace ProximityPrize.SubmissionBinaryLower.uAob
noncomputable section
set_option maxHeartbeats 70000000
set_option maxRecDepth 8000
def AfT:FQ.R:=.eq xv4 (.k 16)
def AfU:FQ.R:=.eq (.mul (4) (.add (.sub xv7 xv3) xv6)) (.mul (6) (.k 16))
def AfV:FQ.R:=.le xv7 (.k 13)
def Af9:FQ.R:=.le xv3 (.k 12)
def Aga:FQ.R:=.le (.k 16) xv0
def Age:FQ.R:=.le (.neg (.k 16)) xv10
def Agf:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) xv11
def Agg:FQ.R:=.le (.mul (-4) (.k 16)) xv12
def Agi:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3592193596) (.sub xv0 xv1)) (.mul (3592193596) xv1)) (.mul (-9999999700) xv2)) (.mul (2576237525) xv3)) (.mul (2886862715) (.sub xv4 xv5))) (.mul (-5025968972) xv6)) (.mul (-1015955791) (.sub xv7 xv5))) (.mul (1238394327) xv8)) (.mul (633772968) xv9)) (.mul (112256041) xv10)) (.mul (27322006) xv11)) (.mul (105628828) xv12)) xk0
def Agl:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.mul (400) (.sub xv0 xv1)) (.mul (400) xv1)) (.mul (-896) xv2)) (.mul (216) xv3)) (.mul (232) (.sub xv4 xv5))) (.mul (-448) xv6)) (.mul (-184) (.sub xv7 xv5))) (.mul (55) xv8)) (.mul (27) xv9)) xk0
def Agm:FQ.R:=.le (.mul (-2) (.k 16)) xv9
def AgI:FQ.R:=.eq xv9 (.k 16)
def AgJ:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (3592193596) (.sub xv0 xv1)) (.mul (3592193596) xv1)) (.mul (-9999999700) xv2)) (.mul (2576237525) xv3)) (.mul (2886862715) (.sub xv4 xv5))) (.mul (-5025968972) xv6)) (.mul (-1015955791) (.sub xv7 xv5))) (.mul (1238394327) xv8)) (.mul (6896875887) xv6)) (.mul (-2279354613) xv9)) (.mul (633772968) xv10)) (.mul (112256041) xv11)) (.mul (27322006) xv12)) (.mul (105628828) xv13)) xk0
def AgL:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv9) xv14) xv4)
def AgM:FQ.R:=.le (.mul (5) xv7) (.add (.add (.sub (.add (.mul (4) xv9) (.mul (4) xv4)) (.mul (2) xv6)) (.mul (5) xv0)) xk2)
def AgN:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv9))) (.add (.mul (3) (.sub xv15 xv0)) xv6)
def AgO:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv9) xv15) xv4)
def AgS:FQ.R:=.le (.sub xv4 xv6) (.mul (2) xk6)
def AgZ:FQ.R:=.le (.mul (4) (.add (.sub xv3 xv4) xv7)) (.mul (16) (.neg xk2))
def Ag0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (400) (.sub xv0 xv1)) (.mul (400) xv1)) (.mul (-896) xv2)) (.mul (216) xv3)) (.mul (232) (.sub xv4 xv5))) (.mul (-448) xv6)) (.mul (-184) (.sub xv7 xv5))) (.mul (55) xv8)) (.mul (496) xv6)) (.mul (-81) xv9)) (.mul (27) xv10)) xk0
def Ag1:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (56211552) (.sub xv0 xv1)) (.mul (56211552) xv1)) (.mul (-53220640) xv2)) (.mul (17961592) xv3)) (.mul (26022408) (.sub xv4 xv5))) (.mul (-43984000) xv6)) (.mul (-11477896) (.sub xv7 xv5))) (.mul (558562) xv8)) (.mul (6113776) xv9)) (.mul (-13059273) xv10)) (.mul (1756611) xv11)) (.mul (565255) xv12)) (.mul (157589) xv13)) xk0
def Ag2:FQ.R:=.le (.mul (-8) (.k 16)) xv12
def Ag3:FQ.R:=.le (.k 16) xv9
def Ag4:FQ.R:=.le (.mul (-6) (.k 16)) xv12
def Ag5:FQ.R:=.le (.mul (-4) (.k 16)) xv11
def Ag6:FQ.R:=.le (.mul (-8) (.k 16)) xv11
def Ag7:FQ.R:=.le (.mul (-12) (.k 16)) xv11
def Ahb:FQ.R:=.le (.sub xv9 (.k 16)) xv8
def Ahc:FQ.R:=.le (.add (.mul (-12) (.k 16)) (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv12
def Ahd:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv13
def Ahe:FQ.R:=.le (.sub (.mul (2) xv9) xv0) xv4
def Ahf:FQ.R:=.le (.add (.mul (2) xv9) xv14) (.add xv7 xv4)
def Ahg:FQ.R:=.le (.mul (-12) (.k 16)) xv12
def Ahh:FQ.R:=.le xv9 xv4
def Ahi:FQ.R:=.le (.mul (2) (.k 16)) xv9
def Ahj:FQ.R:=.eq xv8 xv9
def Ahk:FQ.R:=.eq xv9 (.mul (3) (.k 16))
def Ahl:FQ.R:=.le (.mul (2) xv9) (.mul (3) xv8)
def Ahm:FQ.R:=.le (.mul (4) (.k 16)) xv9
def Ahn:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub xv3 xv4) xv7))) (.mul (15) (.k 16))) xv12
def Aho:FQ.R:=.le (.mul (-5) (.k 16)) xv12
def Ahp:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv9)) xv7) xv4)) xv15
def Ahq:FQ.R:=.le (.sub (.mul (4) xv9) (.mul (2) (.add xv4 xv0))) xv14
def Ahr:FQ.R:=.le xv14 (.k 16)
def Ahs:FQ.R:=.le (.mul (2) (.k 16)) xv11
def Aht:FQ.R:=.le xv14 (.mul (2) (.k 16))
def Ahu:FQ.R:=.le (.mul (9) (.k 16)) xv12
def Ahv:FQ.R:=.le xv14 (.mul (3) (.k 16))
def Ahx:FQ.R:=.le (.sub xv15 (.k 16)) xv11
def Ahy:FQ.R:=.le (.mul (15) (.k 16)) xv13
def Ahz:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul (2) xv15)) xv13
def AhA:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul (3) xv16)) xv12
def AhC:FQ.R:=.le (.sub (.mul (4) xv9) (.mul (2) (.add xv4 xv0))) xv16
def AhE:FQ.R:=.le (.add (.mul (-3) (.k 16)) (.mul (3) xv15)) xv12
def AhF:FQ.R:=.le (.sub xv14 (.k 16)) xv11
def AhG:FQ.R:=.le (.add (.mul (-4) (.k 16)) (.mul (2) xv14)) xv13
def AhH:FQ.R:=.le (.sub (.mul (4) xv9) (.mul (2) (.add xv4 xv0))) xv15
def AhI:FQ.R:=.le xv14 (.sub (.mul (4) xv9) (.k 16))
def AhJ:FQ.R:=.le (.mul (4) xv9) xv11
def AhK:FQ.R:=.le (.mul (4) xv9) xv14
def AhL:FQ.R:=.le (.mul (-9) (.k 16)) xv12
def AhM:FQ.R:=.le (.mul (-3) (.k 16)) xv12
def AhN:FQ.R:=.le (.mul (0) (.k 16)) xv12
def AhR:FQ.R:=.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv9))) (.add (.mul (3) (.sub xv14 xv0)) xv6)
def AhS:FQ.R:=.eq xv9 (.mul (2) (.k 16))
def Aim:FQ.R:=.le (.mul (-2) (.k 16)) xv10
def Ain:FQ.R:=.le (.add xv2 (.mul (3) xv5)) xv11
def Aip:FQ.R:=.le (.mul (4) (.sub (.sub (.add xv11 (.mul (2) xv9)) xv7) xv4)) xv12
def Air:FQ.R:=.le (.sub (.mul (4) xv9) (.mul (2) (.add xv4 xv0))) xv11
def Aiz:FQ.R:=.eq xv7 (.sub (.add (.mul (2) xv9) xv11) xv4)
def AiA:FQ.R:=.le xv3 xk8
def AiE:FQ.R:=.le (.add xk8 xk1) xv3
def AiF:FQ.R:=.le xk3 xv11
def AiM:FQ.R:=.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (4) (.k 16))
def Ai0:FQ.R:=.le xv11 xk1
def Ai4:FQ.R:=.eq xv11 xk1
def Ajb:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (56211552) (.sub xv0 xv1)) (.mul (56211552) xv1)) (.mul (-53220640) xv2)) (.mul (17961592) xv3)) (.mul (26022408) (.sub xv4 xv5))) (.mul (-43984000) xv6)) (.mul (-11477896) (.sub xv7 xv5))) (.mul (558562) xv8)) (.mul (6113776) xv9)) (.mul (1756611) xv10)) (.mul (565255) xv11)) (.mul (157589) xv12)) xk0
def Ajd:FQ.R:=.le (.mul (6) (.k 16)) xv13
def Aje:FQ.R:=.le xv14 (.sub (.mul (4) xv10) (.k 16))
def Ajf:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul (2) xv15)) xv13
def Aji:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul (2) xv14)) xv13
def Ajj:FQ.R:=.le (.mul (4) xv10) xv14
def Ajm:Int:=29439488
def Ajo:Int:=558562
def Ajp:Int:=449024164
def Ajq:Int:=2535091872
def Ajr:Int:=109288024
def Ajs:Int:=422515312
def Aju:Int:=5269833
def Ajv:Int:=1695765
def Ajw:Int:=18341328
def Ajx:Int:=472767
def Ajy:Int:=4953577308
def Ajz:Int:=1756611
def AjA:Int:=565255
def AjB:Int:=157589
def AjC:Int:=7483627696
def AjD:Int:=14368773264
def AjL:Int:=6113776
def AjM:Int:=39999998800
def AjN:Int:=26942388
def AjZ:Int:=2826275
def Aj0:Int:=787945
def Aj2:Int:=8783055
def Aj4:Int:=36221174224
def Aka:Int:=14544512
def Akb:Int:=1675686
def Akc:Int:=30568880
def Akd:Int:=4789591088
def Ake:Int:=43984000
def Akf:Int:=73423488
def Akh:Int:=633772968
def Akj:Int:=2792810
def Akr:Int:=1197397772
def Aks:Int:=3741813848
def AkA:Int:=6950880
def AkC:Int:=24767886540
def AkD:Int:=2245120820
def AkE:Int:=12675459360
def AkF:Int:=546440120
def AkG:Int:=2112576560
def AkJ:Int:=131952000
def AkM:Int:=-2576237525
def AkN:Int:=-181441981
def AkO:Int:=5229399487
def AkX:Int:=2316960
def AkY:Int:=219920000
def AkZ:Int:=60787296
def Ak0:Int:=69211424
def Ak1:Int:=3861600
def Ak2:Int:=73073024
def Ak3:Int:=36536512
def Ak6:Int:=112256041
def Ak7:Int:=27322006
def Ak8:Int:=105628828
def Ak9:Int:=7483627660
def Alg:Int:=14259754
def Alh:Int:=2497100
def Ali:Int:=-73073024
def Alo:Int:=43633536
def Alr:Int:=14368774384
def Als:Int:=1238394327
def Alt:Int:=18709069240
def AlE:Int:=12227552
def AlF:Int:=-4490398
def AlG:Int:=34953088
def AlH:Int:=80849683
def AlI:Int:=44903980
def AlJ:Int:=41903968
def AlK:Int:=7272256
def AlX:Int:=327864072
def AlY:Int:=1267545936
def AlZ:Int:=598487548
def Al0:Int:=36819656352
def Al1:Int:=36819650752
def Al2:Int:=1870906924
def Al3:Int:=7728712575
def Amq:Int:=4490398
def Amr:Int:=31452352
def Ams:Int:=13059273
def Amt:Int:=53220640
def AmB:Int:=3168864840
def AmC:Int:=1748525072
def AmD:Int:=12273218784
def AmE:Int:=9055293556
def AmF:Int:=2301228522
def AmG:Int:=1015955791
def AmH:Int:=163932036
def Am0:Int:=27122528
def Am1:Int:=-1675686
def Am2:Int:=18268256
def Am3:Int:=5087295
def Am4:Int:=72722560
def Am5:Int:=22989257
def Am6:Int:=1158480
def Am7:Int:=4964992
def Am8:Int:=-2792810
def Anr:Int:=6191971635
def Ans:Int:=561280205
def Ant:Int:=136610030
def Anu:Int:=528144140
def Anv:Int:=3778824576
def Anw:Int:=2576237525
def Anx:Int:=20103875888
def Any:Int:=14860731924
def Anz:Int:=1347072492
def AnA:Int:=7605275616
def AnB:Int:=18524010000
def AnC:Int:=18295646352
def AnD:Int:=28052220444
def AnE:Int:=3802637808
def AnF:Int:=673536246
def AnG:Int:=14967255392
def An3:Int:=26772064
def An4:Int:=42196256
def An5:Int:=50903680
def Aor:Int:=103876488
def Aos:Int:=5631226136
def Aot:Int:=2558998643
def Aou:Int:=1870906915
def Aov:Int:=1197397501
def Aow:Int:=2142104196
def Aox:Int:=1534152348
def Aoz:Int:=21852402044
def AoA:Int:=-36819656352
def AoB:Int:=14967255356
def AoC:Int:=9117418452
def AoD:Int:=37854964980
def AoE:Int:=199999994000
def Api:Int:=106968229
def Apj:Int:=142634912
def Apk:Int:=-83642493
@[reducible] def ApS:List FQ.C:=[⟨[Aga,CN,.eq (.mul (4) (.add (.sub xv4 xv3) xv1)) (.mul (6) (.k 16)),Cf,.le (.add (.k 13) xk1) xv4,Af9],[8,-4,1,4,4,8]⟩,⟨[An,V1,Fv,.eq (.mul (4) (.add (.sub xv4 xv3) xv2)) (.mul (3) (.k 16)),Ur,.le xv3 (.k 14)],[4,8,-4,1,4,8]⟩,⟨[Aga,CN,.eq (.mul (4) (.add (.sub xv4 xv3) xv1)) (.mul (5) (.k 16)),Ab,DK,Af9],[12,-6,1,-6,2,10]⟩]
theorem ApT:FQ.allOk 5 ApS=true:=by decide +kernel
@[reducible] def ApU:List FQ.C:=[⟨[An,AV,Av,V4,Ia,HI,.le xv5 (.k 10)],[3,2,3,4,1,1,6]⟩,⟨[AJ,Ao,Bg,V4,HH,.le (.sub xv4 xv0) (.mul (2) xk5),C4],[5,3,3,4,1,6,3]⟩,⟨[An,Fg,Tr,AaF,LO,Px,BT],[2,1,2,1,2,1,2]⟩,⟨[AJ,V1,BM,.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (3) (.k 16)),Bs,C5,.le (.sub xv4 xv0) (.mul (2) xk7)],[10,12,-6,1,-6,2,10]⟩,⟨[AJ,V1,BM,.eq (.mul (4) (.add (.sub xv5 xv4) xv2)) (.mul (4) (.k 16)),Bs,C5,.le (.sub xv4 xv0) (.mul (2) xk6)],[10,12,-6,1,-6,2,10]⟩]
theorem ApV:FQ.allOk 6 ApU=true:=by decide +kernel
@[reducible] def ApW:List FQ.C:=[⟨[Dt,HB,.eq xv1 (.k 16),.eq (.mul (4) (.add (.sub xv6 xv0) xv5)) (.mul (6) (.k 16)),.le (.sub xv0 xv4) (.mul (2) xk5),Tu,Ad8,AL],[4,12,8,-3,4,4,12,12]⟩,⟨[An,GN,V4,CW,HK,.le (.mul (2) (.add xk5 xk1)) (.sub xv6 xv5),IT,.le xv6 (.k 12)],[3,3,4,3,1,2,3,8]⟩,⟨[An,AV,.le (.sub xv2 xv3) xv2,V5,FP,.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv4))) (.add (.mul (3) (.sub xv2 xv1)) xv5),XG,.le xv6 (.k 11)],[3,2,3,4,1,1,3,6]⟩,⟨[An,BX,CQ,CP,AfT,.le (.add (.k 22) xk1) xv6,Af9,AK],[3,3,1,3,2,3,3,2]⟩,⟨[AJ,Ao,Bg,PQ,V6,.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv5))) (.add (.mul (3) (.sub xv3 xv2)) xv0),Ace,.le (.mul (2) (.add xk0 xk1)) (.sub xv3 xv4)],[5,3,3,3,4,1,6,3]⟩,⟨[AJ,BY,V4,Ep,KD,Ab,A8,Ace],[3,1,2,-1,1,-5,-1,3]⟩,⟨[An,BA,.le (.add xv3 xk1) xv4,.eq xv4 (.sub (.add (.mul (2) xv5) xv6) xv3),SN,Dn,Lv,.le (.mul (2) (.add xk7 xk1)) (.sub xv3 xv2)],[2,2,1,1,2,-2,1,2]⟩,⟨[AJ,Ao,Av,Vd,.eq (.mul (4) (.add (.sub xv4 xv6) xv5)) (.mul (4) (.k 16)),.le (.sub xv6 xv0) (.mul (2) xk6),.le (.add (.k 19) xk1) xv5,AL],[4,8,2,2,1,4,6,6]⟩,⟨[AJ,Ao,Bg,Aw,By,.eq (.mul (4) (.add (.sub xv4 xv6) xv5)) (.mul (5) (.k 16)),Ace,.le (.add (.k 21) xk1) xv5],[4,14,6,2,2,1,4,6]⟩]
theorem ApX:FQ.allOk 7 ApW=true:=by decide +kernel
@[reducible] def ApY:List FQ.C:=[⟨[An,BX,CQ,CP,AfT,AfU,AfV,AK],[12,12,4,12,8,-3,12,8]⟩,⟨[An,AV,Av,Aw,Bx,V7,Bu,RI,.le xv4 xk9],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[AJ,Ao,Bg,.le (.add xv1 (.mul (3) xv3)) xv4,V6,.ge (.mul (2) (.sub (.mul (3) xv6) (.mul (2) xv5))) (.add (.mul (3) (.sub xv4 xv2)) xv0),MW,.le (.sub xv7 (.mul (2) xv3)) (.mul (4) xk0),Ace],[10,12,6,6,8,2,9,9,12]⟩,⟨[An,Vq,V4,.eq xv4 (.sub (.add (.mul (2) xv3) xv2) xv5),.eq (.mul (4) (.add (.sub xv6 xv5) xv4)) (.mul (6) (.k 16)),MW,.le (.sub xv7 (.mul (2) xv1)) (.mul (4) xk0),.le (.add (.k 13) xk1) xv6,.le xv5 (.k 12)],[4,4,8,-4,1,6,6,4,8]⟩,⟨[An,AV,Av,Bc,V6,Bt,.eq (.mul (4) (.add (.sub xv3 xv7) xv4)) (.mul (3) (.k 16)),AiA,IA],[56,24,8,8,8,-4,-1,20,4]⟩]
theorem ApZ:FQ.allOk 8 ApY=true:=by decide +kernel
@[reducible] def Ap0:List FQ.C:=[⟨[An,Fg,EF,FF,FB,.eq xv6 (.k 16),.eq (.mul (4) (.add (.sub xv8 xv5) xv7)) (.mul (6) (.k 16)),.le (.mul (2) (.add xk5 xk1)) (.sub xv5 xv4),.le xv8 (.k 13),J4],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[AJ,Ao,Av,Aw,V5,H9,HC,RW,Acl,CM],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[AJ,Ao,Bg,Aw,Ax,Bz,V8,Bv,.eq (.mul (4) (.add (.sub xv5 xv8) xv6)) (.mul (4) (.k 16)),Acl],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[An,Ao,Av,CU,V7,Dz,Ds,AiM,.le (.mul (2) (.add xk5 xk1)) (.sub xv8 xv7),Aex],[14,6,2,2,12,6,-6,1,6,16]⟩,⟨[AJ,Ao,Bg,Aw,By,V7,Fy,AiM,Acm,MW],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[AJ,Ao,Av,Vd,V7,Fy,AiM,Acm,.le (.sub (.add (.add (.sub (.mul (2) xv8) xv5) xk1) xv0) xv7) (.sub (.add (.mul (3) xv0) xv1) (.mul (2) xv3))],[7,5,2,2,6,-3,1,1,3]⟩,⟨[AJ,Ao,Bg,Aw,By,V7,Fy,.eq (.mul (4) (.add (.sub xv4 xv8) xv5)) (.mul (5) (.k 16)),Acl,Cg],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[An,Ao,Dx,V6,FU,Fx,Rw,X4,Cg,Aex],[14,2,2,12,6,-6,1,6,6,16]⟩]
theorem Ap1:FQ.allOk 9 Ap0=true:=by decide +kernel
@[reducible] def Ap2:List FQ.C:=[⟨[Agl,AA,Agm,An,XJ,AK,AN,CM,.le (.mul (16) (.add (.neg xk2) xk1)) (.mul (4) (.add (.sub xv3 xv4) xv7))],[1,55,27,400,448,896,48,400,54]⟩,⟨[Agl,AA,Agm,Av,Ae,A0,Zt,XJ,AN,AU],[1,55,27,304,400,400,46,48,48,400]⟩,⟨[Agl,AA,Agm,AP,An,Zt,AK,AN,Dw,BT],[1,55,27,448,400,58,896,48,48,448]⟩,⟨[Agl,AA,Agm,AP,Ae,Am,AK,AN,CM,AgZ],[1,55,27,400,48,448,848,48,400,58]⟩,⟨[Agl,AA,Ay,Ad,Ak,Aa,AB],[1,55,48,48,400,-216,27]⟩,⟨[Agl,AA,Agm,Ay,Ad,Ak,QX],[1,55,27,48,48,400,-54]⟩,⟨[Agl,AA,Agm,Ay,Ad,Ak,Q7],[1,55,27,48,48,400,-54]⟩,⟨[Agl,AA,Agm,Ay,Ad,Ak,YK],[1,55,27,48,48,400,54]⟩,⟨[Agl,AA,Agm,AP,A3,Ae,Am,AK,AN,AgZ],[1,55,27,400,400,48,48,848,48,58]⟩,⟨[Agl,AA,Agm,A3,Zt,XJ,AK,AN,Bo],[1,55,27,400,46,48,896,48,400]⟩,⟨[Agl,AA,Agm,AP,AM,Zt,XJ,AK,AW],[1,55,27,400,400,46,48,896,352]⟩,⟨[Agl,AA,Agm,An,Zt,Ab,EJ,AN,A9,Bi],[1,55,27,400,58,896,224,48,448,272]⟩,⟨[Agl,AA,Agm,A0,Zt,Ab,AN,A9,G5],[1,55,27,400,58,48,48,448,48]⟩,⟨[AJ,Ao,Bg,Aw,By,.le (.sub xv6 xv7) xv6,.le (.k 16) xv8,.eq xv5 (.sub (.add (.mul (2) xv8) xv6) xv9),.eq (.mul (4) (.add (.sub xv4 xv9) xv5)) (.mul (4) (.k 16)),.le (.sub xv9 xv0) (.mul (2) xk6),.le (.mul (2) (.add xk0 xk1)) (.sub xv6 xv7)],[10,14,6,2,2,6,12,-6,1,10,6]⟩]
theorem Ap3:FQ.allOk 10 Ap2=true:=by decide +kernel
@[reducible] def Ap4:List FQ.C:=[⟨[Agl,AA,Agm,AP,Ao,Af,Zt,AK,AN,.le (.add (.sub xv10 (.mul (2) xv7)) xk1) xv3,.le (.add xv4 (.mul (2) xv7)) (.mul (2) xv10)],[3,165,81,1344,400,400,310,1088,144,1088,544]⟩,⟨[An,BX,CQ,CP,.le (.mul (5) xv6) (.add (.add (.sub (.add (.mul (4) xv4) (.mul (4) xv3)) (.mul (2) xv2)) (.mul (5) xv1)) xk2),AfT,AfU,Wf,.le (.sub xv8 (.mul (2) xv9)) (.mul (4) xk0),.le xv10 (.k 65),Aaz,AfV],[292,292,92,316,80,584,-139,8,40,8,8,236]⟩,⟨[Ag0,AA,Av,Ao,Af,Ah,AgI,Rc,Ap,X3,AN,Adh],[1,55,440,248,248,344,81,-16,27,296,48,344]⟩,⟨[Ag0,Aim,An,Ag,Ao,Af,Ai,Ahb,Ah,Ahh,TK,AG],[3,81,944,334,400,400,144,165,610,78,466,38]⟩,⟨[Ag0,Aim,An,Ag,Ao,Af,Ai,Ahb,Ah,Ahh,TK,QX],[3,81,944,334,400,400,144,165,610,78,466,38]⟩,⟨[Ag0,Aim,An,Ag,Ao,Af,Ai,Ahb,Ah,Bp,Ahh,TK],[1,27,416,162,108,32,48,55,254,76,26,130]⟩,⟨[Ag0,Aim,An,Ag,Ai,Ahb,Ah,Ahh,TK,AT,ZT],[1,27,1248,778,48,55,70,26,22,400,54]⟩,⟨[Ag0,Aim,An,Ag,Ai,Ahb,Ah,Ahh,TK,AT,Z6],[1,27,1248,778,48,55,70,26,22,400,54]⟩,⟨[Ag0,AA,An,Ao,Af,A1,Ah,Bk,AF,AgI,.le (.mul (3) (.k 16)) xv10],[3,165,72,324,324,72,144,76,472,243,81]⟩,⟨[Ag0,AA,Aim,Av,Ao,Af,Ah,AgI,Q9,X7,AiA,AN],[1,55,27,440,248,248,344,81,-16,296,344,48]⟩,⟨[Ag0,AA,Aim,An,AgI,Q9,AK,AiE,TF,AN,PV],[1,55,27,400,81,46,896,400,96,48,48]⟩,⟨[Ag0,AA,Aim,Az,Ao,Af,AgI,Q9,AK,AN,I1],[3,165,81,688,400,400,243,38,1088,144,544]⟩,⟨[Ag0,AA,An,AgI,Ra,Age,AK,TB,AN,AgS,.le xv7 (.k 19)],[1,55,400,81,-54,27,896,496,48,48,400]⟩,⟨[Ag0,AA,Az,Ao,Af,AgI,Ra,Age,AK,AN,X7],[3,165,688,400,400,243,38,81,1088,144,544]⟩,⟨[Ag0,AA,AgI,Rc,Ap,Tw,AK,Ab5,AN,Aei,AU],[1,55,81,-54,27,496,896,48,48,400,400]⟩,⟨[Ag0,AA,Az,An,AgI,Rc,Ap,AK,X3,AN,Tv],[1,55,96,400,81,46,27,896,48,48,400]⟩,⟨[Ag0,AA,Az,Ao,Af,AO,AgI,Rc,Ap,AK,TB],[3,165,144,400,400,144,243,38,81,1088,544]⟩,⟨[Ag0,AA,Aim,AP,An,Ai,Ah,AS,AgM,AgI,Z8],[3,165,81,768,1264,144,1264,320,176,947,162]⟩,⟨[Ag0,Aim,AP,An,Ai,Ah,AS,AgM,Ahk,Ahl,XC],[3,81,768,1264,144,1264,320,176,837,55,162]⟩]
theorem Ap5:FQ.allOk 11 Ap4=true:=by decide +kernel
@[reducible] def Ap6:List FQ.C:=[⟨[Agl,AA,Agm,A3,.le xv10 (.add xk1 (.sub xv10 xv11)),Ae,XJ,AK,AN,.le xv3 (.sub xv10 (.mul (2) xv7)),.le (.sub xv10 xv11) (.mul (2) xk0),Dw],[1,55,27,616,400,216,232,680,48,400,400,616]⟩,⟨[Ag0,AA,An,Ag,Ao,Af,Ai,Ag3,Ah,Bk,Age,.le xv11 (.k 16),Air],[3,165,400,800,324,324,144,845,144,76,81,272,272]⟩,⟨[Ag0,AA,An,Ag,Ao,Af,Ai,Ag3,Ah,Bk,.le xv11 (.mul (2) (.k 16)),Ap,Air],[3,165,400,800,324,324,144,845,144,76,272,81,272]⟩,⟨[Ag0,AA,An,Ag,Ao,Af,Ai,Ag3,Ah,Bk,.le xv11 (.mul (3) (.k 16)),V2,Air],[3,165,400,800,324,324,144,845,144,76,272,81,272]⟩,⟨[Ag0,An,Ag,Ao,Af,Ai,Ahb,Ah,Bk,AF,.le (.sub xv11 (.mul (2) (.k 16))) xv10,Ahi,Air],[3,18,36,324,324,144,165,144,76,382,81,246,81]⟩,⟨[Ag0,AA,Aim,AP,Ao,Af,Ay,Ain,Ag3,Ah,Aiz,Q7],[5,275,135,304,848,848,1392,544,683,544,-544,154]⟩,⟨[Ag0,AA,Aim,Ao,Af,AO,Ag3,Ah,Aiz,Q9,AK,AiE,AiF],[3,165,81,448,448,144,349,144,-296,100,752,152,296]⟩,⟨[Ag0,AA,Aiz,AgI,Ra,Age,AK,TB,AN,AgS,AU,Ai0],[1,55,400,881,-54,27,896,896,48,48,400,400]⟩,⟨[Ag0,AA,Ag,Ao,Af,AO,Ag3,Ah,Aiz,Ra,Age,AK,AiF],[5,275,304,848,848,240,683,240,-544,154,135,544,544]⟩,⟨[Ag0,AA,An,Ah,Aiz,AgI,Ra,Age,Ai4,AN,X7],[1,55,1296,896,400,881,-54,27,400,48,848]⟩,⟨[Ag0,AA,Az,An,Aiz,AgI,Rc,Ap,AK,X3,AN,Ai0],[1,55,896,400,400,881,-54,27,896,848,48,400]⟩,⟨[Ag0,AA,Az,An,Aiz,AgI,Rc,Ap,AK,AN,MT,Tv],[1,55,48,400,-24,33,52,27,896,48,24,424]⟩,⟨[Ag0,AA,Ao,Af,Ag3,Aiz,Rc,Ap,AK,X3,AN,.le (.sub (.add (.add (.sub (.mul (2) xv4) xv7) xk1) xv6) xv11) (.sub (.add (.mul (3) xv6) xv2) (.mul (2) xv0))],[7,385,1392,1392,809,-688,318,189,1392,1040,336,688]⟩,⟨[Ag0,AA,An,Ah,Aiz,AgI,Rc,Ap,Ab,Ai4,AN,TB],[1,55,448,48,400,881,-54,27,848,400,48,848]⟩,⟨[Ag0,AA,Aim,Az,Ain,Ah,.ge (.mul (2) (.sub (.mul (3) xv4) (.mul (2) xv9))) (.add (.mul (3) (.sub xv11 xv0)) xv6),Aiz,AS,AgI,Z6,AK],[3,165,81,496,48,48,400,1152,48,947,162,2400]⟩,⟨[Ag0,AA,Aim,An,Ah,Aiz,AS,AgI,Z6,Ab,Ai4,AN],[3,165,81,496,144,352,848,947,162,-848,352,144]⟩,⟨[Ag0,Aim,Az,An,Aq,Ao,Af,Ain,Ah,Aiz,AS,AhS,Ahj],[3,81,32,32,32,324,324,48,112,-80,308,-82,-165]⟩,⟨[Ag0,Aim,Ag,Ao,Af,Ay,Ain,Ah,Aiz,Ahk,Ahl,Zk],[15,405,912,2544,2544,4176,1632,720,-1632,-2599,275,462]⟩,⟨[Ag0,Az,Ao,Af,Ain,Ah,Aiz,AS,Ahk,Ahl,Q3,Age],[3,96,300,300,48,48,-48,348,37,55,-12,81]⟩,⟨[Ag0,Aim,Az,An,Aq,Ao,Af,Ain,Ahb,Ah,Aiz,AS,ZE],[3,81,32,32,32,324,324,48,83,112,-80,308,82]⟩]
theorem Ap7:FQ.allOk 12 Ap6=true:=by decide +kernel
@[reducible] def Ap8:List FQ.C:=[⟨[Agi,AA,Age,AP,Av,Ao,Af,AB,Ae,Zt,Agf,Agg,AN,Dw],[4,Ajy,Ajp,1694048832,22114630176,10926200480,10926200480,Ajq,18409827056,Aot,Ajr,Ajs,AjC,18409828176]⟩,⟨[Agi,AA,An,Av,AH,AB,Ay,Ad,Ak,Aa,Ap,Aq,Ar],[5,Anr,1400,259691220,437131268,AmB,10228797156,9791665888,15338178972,-11132662553,Ans,Ant,Anu]⟩,⟨[Agi,AA,An,Av,AH,Ay,Ad,Ak,Aa,Ap,Aq,Ag3,Ag4],[5,Anr,1400,259691220,437131268,10228797156,9791665888,15338178972,-11132662553,Ans,Ant,AmB,Anu]⟩,⟨[Agi,AA,Age,An,Ax,AB,AQ,Ay,Ad,Ak,QX,Ag5,Agg],[4,Ajy,Ajp,Ae7,AmC,Ajq,Aor,Anv,Aos,AjD,AkM,Ajr,Ajs]⟩,⟨[Agi,AA,Age,An,Ax,AQ,Ay,Ad,Ak,QX,Ag5,Ag3,Ag4],[4,Ajy,Ajp,Ae7,AmC,Aor,Anv,Aos,AjD,AkM,Ajr,Ajq,Ajs]⟩,⟨[Agi,AA,Age,An,Ax,AB,AQ,Ay,Ad,Ak,Q7,Ag6,Ag4],[4,Ajy,Ajp,Ae7,AmC,Ajq,Aor,Anv,Aos,AjD,AkM,Ajr,Ajs]⟩,⟨[Agi,AA,Age,An,Ax,AB,AQ,Ay,Ad,Ak,YK,Ag7,Ag4],[4,Ajy,Ajp,Ae7,AmC,Ajq,Aor,Anv,Aos,AjD,Anw,Ajr,Ajs]⟩,⟨[Agi,AA,Age,An,A3,AB,Agf,Rh,Agg,AK,XJ,AN,CM],[4,Ajy,Ajp,12620249312,AmC,Ajq,Ajr,-2466970329,Ajs,AjM,Anx,AjC,12620248192]⟩,⟨[Agi,AA,Age,An,AB,Am,Agf,Rh,Agg,AK,XJ,AN,CM],[4,Ajy,Ajp,12620249312,Ajq,AmC,Ajr,-2466970329,Ajs,AjM,Anx,AjC,AjD]⟩,⟨[Agi,AA,Age,AP,An,AB,AM,Zt,Agf,Agg,AK,XJ,AW],[4,Ajy,Ajp,12620248192,Ae7,Ajq,AjD,688091719,Ajr,Ajs,AjM,AjC,6885145568]⟩,⟨[Agi,AA,Age,An,AB,Agf,Rh,Agg,Ab,EJ,AN,A9,Bi],[4,Ajy,Ajp,Alr,Ajq,Ajr,Aot,Ajs,AjM,10926200480,AjC,Anx,18409828176]⟩,⟨[Agi,AA,Age,An,AB,A0,Zt,Agf,Agg,Ab,AN,A9,G5],[4,Ajy,Ajp,Ae7,Ajq,AjD,Aot,Ajr,Ajs,Anv,AjC,Anx,AjC]⟩,⟨[Agi,AA,Age,An,Ai,AM,Ae,A0,Am,Zt,Agf,Ag3,Ag4],[12,Any,Anz,37860747936,6125831776,16325051312,60311627664,26781268480,22450883088,7676995929,AlX,AnA,AlY]⟩,⟨[Agi,AA,Age,An,AB,Ai,AM,Ae,A0,Am,Agf,Zg,.le (.add (.mul (-6) (.k 16)) (.mul (0) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv12],[12,Any,Anz,37860747936,AnA,6125831776,16325051312,60311627664,26781268480,22450883088,AlX,7676995929,AlY]⟩,⟨[Ag0,AA,Ag,Ao,Af,Ay,Ain,Ag3,Ah,Bk,Age,.le xv12 (.k 16),Aip],[5,275,304,540,540,1392,544,683,240,308,135,136,136]⟩,⟨[Ag0,AA,Ag,Ao,Af,Ay,Ain,Ag3,Ah,Bk,.le xv12 (.mul (2) (.k 16)),Ap,Aip],[5,275,304,540,540,1392,544,683,240,308,136,135,136]⟩,⟨[Ag0,AA,Ag,Ao,Af,Ay,Ain,Ag3,Ah,Bk,.le xv12 (.mul (3) (.k 16)),V2,Aip],[5,275,304,540,540,1392,544,683,240,308,136,135,136]⟩,⟨[Ag0,AP,Ao,Af,Ay,Ain,Ahb,Ah,Ac,AF,.le (.sub xv12 (.mul (2) (.k 16))) xv10,Ahi,Aip],[3,180,508,508,828,324,165,324,368,4,81,570,81]⟩,⟨[Ag0,AA,.le xv11 (.add xk1 (.sub xv11 xv12)),Aiz,AgI,Ra,Age,AK,TB,AN,AgS,AU,.le (.sub xv11 xv12) (.mul (2) xk0)],[1,55,400,400,881,-54,27,896,896,48,48,400,400]⟩]
theorem Ap9:FQ.allOk 13 Ap8=true:=by decide +kernel
@[reducible] def Aqa:List FQ.C:=[⟨[Ajb,AA,An,Av,Ay,Gs,Ad,Ak,Aa,Ap,Aq,Ar],[1,Ajo,An3,34747360,An3,AjL,Aka,Ajm,-17961592,Ajz,AjA,AjB]⟩,⟨[Ajb,AA,Age,An,Av,Ay,Gs,Al,Ak,QX,Ag5,AhM],[1,Ajo,Ajz,AlE,5658336,AlE,AjL,Aka,Ajm,AlF,AjA,AjB]⟩,⟨[Ajb,AA,Age,An,Av,Ay,Gs,Al,Ak,Q7,Ag6,Ag4],[1,Ajo,Ajz,AlE,5658336,AlE,AjL,Aka,Ajm,AlF,AjA,AjB]⟩,⟨[Ajb,AA,Age,An,Av,Ay,Gs,Al,Ak,YK,Ag7,Ag4],[1,Ajo,Ajz,AlE,5658336,AlE,AjL,Aka,Ajm,Amq,AjA,AjB]⟩,⟨[Ajb,AA,Age,AP,An,Ao,Af,Gs,AM,Ae,Agf,Rh,WD,XJ],[3,Akb,Aju,10024128,131488000,Am0,Am0,Ajw,AkA,51171808,Ajv,-3259505,Ajx,70756064]⟩,⟨[Ajb,AA,Age,AP,An,Ao,Af,Gs,AM,Ae,Am,Zt,Agf,AhN],[3,Akb,Aju,80780192,60731936,Am0,Am0,Ajw,AkA,51171808,70756064,14429511,Ajv,Ajx]⟩,⟨[Ajb,AA,Age,AP,An,Ao,Af,Gs,AM,Ae,Am,Agf,Zg,.le (.add (.mul (-6) (.k 16)) (.mul (1) (.mul (4) (.add (.sub xv3 xv4) xv7)))) xv12],[3,Akb,Aju,80780192,60731936,Am0,Am0,Ajw,AkA,51171808,70756064,Ajv,13956744,Ajx]⟩]
theorem Aqb:FQ.allOk 13 Aqa=true:=by decide +kernel
@[reducible] def Aqc:List FQ.C:=[⟨[Agi,AA,Age,AP,An,Ao,Af,AB,Zt,Agf,Agg,AK,AN,.le (.add (.sub xv13 (.mul (2) xv7)) xk1) xv3,VG],[4,Ajy,Ajp,Anx,Ae7,Akd,Akd,Ajq,5627303339,Ajr,Ajs,20841634448,AjC,24546437568,AmD]⟩,⟨[AgJ,AA,Az,An,Ap,AO,AgI,Rd,Aq,Agg,W5,AK,TE,TB],[4,Ajy,Ak9,Alr,Ajq,AjC,AoC,AmG,Ajp,Ajr,Ajs,AjM,AjD,AjC]⟩,⟨[AgJ,AA,An,Ap,AgI,Aq,Agg,Rd,W5,AK,Ab5,Tw,AN,TE],[4,Ajy,Alr,Ajq,AoC,Ajp,Ajr,AmG,Ajs,AjM,Ak9,AoB,AjC,AjD]⟩,⟨[AgJ,AA,Ap,AO,Ah,AgM,AgI,Rd,Aq,Agg,W5,AK,Adj,TB],[6,7430365962,AnE,11225441544,33077843534,10926201022,57380931766,-12133817591,AnF,AmH,Akh,26922154666,33077845214,22151642566]⟩,⟨[AgJ,Aae,An,Ag,Ao,Af,Ap,Ai,AM,Ahb,Ag3,Ah,Ahc,Ahd,Ahe],[1,Ak6,4345645696,5033737144,688091719,688091719,Akh,342988765,1527918159,Als,4077037000,Aou,Ak7,Ak8,Aot]⟩,⟨[AgJ,Aae,Ag,Ao,Af,Ap,Ay,Ai,Ahb,Ag3,Ah,QX,Ahg,W5,Ahe],[4,Ajp,4789590004,Akd,Akd,Ajq,1084789088,8568416784,Ajy,20382596424,Ak9,AkN,Ajr,Ajs,AmD]⟩,⟨[AgJ,Aae,An,Ag,Ao,Af,Ap,Ai,Ah,Ahh,QX,Ahg,Ahi,Ahj,W5],[4,Ajp,13358007872,5874379092,Akd,Akd,Ajq,AjC,Ak9,AmD,AkN,Ajr,8109377640,-4953577308,Ajs]⟩,⟨[AgJ,Aae,An,Ag,Ao,Af,Ap,Ai,Ah,Ahh,QX,Ahg,Ahk,Ahl,W5],[4,Ajp,13358007872,5874379092,Akd,Akd,Ajq,AjC,Ak9,AmD,AkN,Ajr,-6458185204,1651192436,Ajs]⟩,⟨[AgJ,Aae,Ag,Ao,Af,Ap,Ay,Ai,Ah,QX,Ahg,Ahm,ZE,Ahe,W5],[4,Ajp,4789590004,Akd,Akd,Ajq,1084789088,8568416784,Ak9,AkN,Ajr,15429019116,Ajy,AmD,Ajs]⟩,⟨[AgJ,An,Ag,Ao,Af,Ap,Ai,Ahb,Ag3,Ah,Yh,Ahn,Aq,W5,Ahe],[4,1084789088,5874379092,Akd,Akd,Ajq,AjC,Ajy,20382596424,Ak9,509306053,Ajr,Ajp,Ajs,AmD]⟩,⟨[AgJ,Aae,An,Ag,Ap,Ai,Ahb,Ah,Ahh,TK,AT,Ahn,YK,W5],[4,Ajp,46885145488,21712956892,Ajq,AjC,Ajy,10803414212,4163841144,3319786552,AjD,Ajr,2904101597,Ajs]⟩,⟨[AgJ,Aae,An,Ag,Ap,Ai,Ahb,Ah,Ahh,TK,AT,ZT,Agg,W5],[4,Ajp,46885145488,21712956892,Ajq,AjC,Ajy,10803414212,4163841144,3319786552,AjD,Anw,Ajr,Ajs]⟩]
theorem Aqd:FQ.allOk 14 Aqc=true:=by decide +kernel
@[reducible] def Aqe:List FQ.C:=[⟨[AgJ,Aae,An,Ag,Ap,Ai,Ahb,Ah,Ahh,TK,AT,Z6,Ahg,W5],[4,Ajp,46885145488,21712956892,Ajq,AjC,Ajy,10803414212,4163841144,3319786552,AjD,Anw,Ajr,Ajs]⟩,⟨[AgJ,AA,Av,Ao,Af,Ap,AO,Ah,Ac,AgI,Ahs,Ahu,YL,N3,G7],[2,2476788654,24153665453,7334007435,7334007435,AlY,Aks,14817635113,-5302095853,4558709226,224512082,54644012,211257656,11075821283,14817635673]⟩,⟨[AgJ,AA,Az,An,Ap,AO,Ac,AgI,Ahs,Ahu,YL,N3,Ev,AK],[1,Als,3741813839,3592193596,Akh,Al2,AmG,2279354613,Ak6,Ak7,Ak8,Al2,3592193316,9999999700]⟩,⟨[AgJ,AA,An,Ao,Af,Ap,Ah,Ac,AgI,Ahs,Ahu,YL,N3,Ab,AN],[1,Als,4939211891,Akr,Akr,Akh,4939211611,AkN,2279354613,Ak6,Ak7,Ak8,3068304696,271197001,Al2]⟩,⟨[AgJ,AA,Az,An,Ao,Af,Ap,A1,Ah,Ac,AF,AgI,ZC,Ahu,Ahy],[1,Als,926200771,9252962,Akr,Akr,Akh,935453462,944706144,AkN,2132851234,2279354613,Ak6,Ak7,Ak8]⟩,⟨[AgJ,AA,Aae,Av,Ao,Af,Ap,Ah,AgI,Rc,AhN,WE,X3,AN,Adh],[8,9907154616,898048328,96614661812,29336029740,29336029740,5070183744,59270540452,18234836904,-5302095853,218576048,845030624,44303285132,AnG,59270542692]⟩,⟨[AgJ,AA,Aae,Az,An,Ap,AgI,Rc,AhN,WE,X3,AN,AK,Tv],[4,Ajy,Ajp,AoB,Alr,Ajq,AoC,AmG,Ajr,Ajs,AjC,AjC,AjM,AjD]⟩,⟨[AgJ,AA,Ap,AO,AgM,AgI,Rd,Aq,Agg,W5,AK,Adj,BU,X3],[20,AkC,AkE,37418138480,Alr,103062189796,-12881189025,AkD,AkF,AkG,AoE,5600,117942599932,51786912864]⟩,⟨[AgJ,AA,Av,Ap,Ah,AgM,AgI,Rd,Aq,Agg,W5,X3,AN,Adj],[8,9907154616,37942602332,5070183744,117942599932,29336029740,135578955864,-34638125593,898048328,218576048,845030624,44303285132,AnG,117942602172]⟩,⟨[AgJ,AA,Az,An,Ap,AgI,Rd,Aq,Agg,W5,AK,X3,AN,TE],[4,Ajy,AoB,Alr,Ajq,AoC,AmG,Ajp,Ajr,Ajs,AjM,AjC,AjC,AjD]⟩,⟨[Ag1,Aae,AP,An,Ag,A3,Ao,Af,Gs,AM,Aa3,V2,Ahc,UW,GH],[1,Ajz,Ake,45125792,36962720,14929088,4064480,4064480,AjL,AkX,Ajo,24717273,AjA,AjB,18608992]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,Gs,Ai,Aa3,V2,Ah,QX,Ahg,W5,GH],[3,Aju,166905088,An4,Ajm,Ajm,Ajw,AkA,Akb,108643915,AlG,1248550,Ajv,Ajx,Ak2]⟩,⟨[Ag1,Aae,AP,An,Ag,Ao,Af,Gs,Ai,GV,QX,Ahg,Yj,HE,W5],[3,Aju,AkJ,115269280,AlG,Ajm,Ajm,Ajw,AkA,Ak2,1248550,Ajv,35570891,Am1,Ajx]⟩,⟨[Ag1,Aae,AP,An,Ag,Ao,Af,Gs,Ai,GV,QX,Ahg,Sq,Ja,W5],[3,Aju,AkJ,115269280,AlG,Ajm,Ajm,Ajw,AkA,Ak2,1248550,Ajv,-35012329,Ajo,Ajx]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,Gs,Ai,Ah,QX,Ahg,ZB,ZE,GH,W5],[3,Aju,166905088,An4,Ajm,Ajm,Ajw,AkA,AlG,1248550,Ajv,Api,Akb,Ak2,Ajx]⟩,⟨[Ag1,AP,An,Ao,Af,Gs,Ai,Aa3,Ah,GV,TK,Yh,Ahn,Aq,W5],[3,131334197,115269280,Ajm,Ajm,Ajw,AkA,Akb,AlG,37502133,35570891,3838745,Ajv,Aju,Ajx]⟩,⟨[Ag1,Aae,AP,An,Gs,Ai,Aa3,Ah,GV,TK,AT,Ahn,YK,W5],[1,Ajz,92843879,107115232,AjL,AkX,Ajo,An5,12500711,2043801,Ajm,AjA,6186163,AjB]⟩,⟨[Ag1,Aae,AP,An,Gs,Ai,Aa3,Ah,GV,TK,AT,ZT,Agg,W5],[1,Ajz,92843879,107115232,AjL,AkX,Ajo,An5,12500711,2043801,Ajm,Amq,AjA,AjB]⟩,⟨[Ag1,Aae,AP,An,Gs,Ai,Aa3,Ah,GV,TK,AT,Z6,Ahg,W5],[1,Ajz,92843879,107115232,AjL,AkX,Ajo,An5,12500711,2043801,Ajm,Amq,AjA,AjB]⟩,⟨[Ag1,AA,An,Ay,Gs,Al,Ac,Sm,ZC,Ahu,Ajd,AK,CM],[1,Ajo,AlE,41667040,AjL,Ake,-17961592,Ams,Ajz,AjA,AjB,Amt,Ajm]⟩,⟨[Ag1,AA,AP,An,AB,Ac,Sm,ZC,Ahu,Ajd,AK,Dw,AN,BT],[1,Ajo,Ake,56211552,AjL,26022408,Ams,Ajz,AjA,AjB,Amt,Aka,Aka,Ake]⟩,⟨[Ag1,AA,AP,Ao,Af,AB,AQ,Bk,Sm,ZC,Ahu,Ajd,AK,AN,AU],[3,Akb,58878976,AjN,AjN,Ajw,Ak2,Alh,39177819,Aju,Ajv,Ajx,AlJ,Alo,80316192]⟩,⟨[Ag1,AA,AP,An,AM,A1,Ac,Sm,ZC,Ahu,Ajd,AK,AW,F4],[1,Ajo,Ake,AlE,Ajm,Aka,11477896,Ams,Ajz,AjA,AjB,Amt,Ake,AjL]⟩,⟨[Ag1,AA,AP,An,Ao,Af,AB,Ac,Sm,ZC,Ahu,Ajd,Ab,AN,BE],[3,Akb,58878976,80316192,Ajm,Ajm,Ajw,4994200,39177819,Aju,Ajv,Ajx,AlJ,Alo,Ak2]⟩,⟨[Ag1,AA,Aae,An,AB,Sm,Rc,AhN,Xq,AN,Aei,X3,AK],[1,Ajo,Ajz,56211552,AjL,Ams,AlF,AjA,AjB,Aka,Ajm,Ake,Amt]⟩,⟨[Ag1,AA,Aae,AP,Ag,AB,Sm,Rc,AhN,Xq,Tw,AN,Aei,AU],[1,Ajo,Ajz,Ake,Amt,AjL,Ams,AlF,AjA,AjB,Ake,Aka,Ajm,109432192]⟩,⟨[Ag1,AA,Aae,AP,Av,Ag,Ao,Af,Sm,Rc,AhN,Xq,AN,TR,F4],[1,Ajo,Ajz,Ake,44511808,9764448,21992000,21992000,Ams,6505602,AjA,AjB,Aka,Ak3,AjL]⟩,⟨[Ag1,AA,Aae,AP,Av,Ao,Af,AB,Sm,Rc,AhN,Xq,AN,TR,X3],[1,Ajo,Ajz,37474368,21728096,18737184,18737184,AjL,Ams,4878194,AjA,AjB,Aka,An3,6509632]⟩,⟨[Ag1,Aae,AP,An,AB,OV,So,HE,AhM,WE,AK,Xy,AN,ES],[5,Aj2,58878976,133860320,Akc,Ajm,180261507,Am8,AjZ,Aj0,266103200,22451990,Am4,102162048]⟩]
theorem Aqf:FQ.allOk 14 Aqe=true:=by decide +kernel
@[reducible] def Aqg:List FQ.C:=[⟨[AgJ,AA,Ap,Ol,AgM,AgI,Aq,Agg,Rd,W5,AK,P8,GF,TB,AgS],[20,AkC,AkE,Alt,AjD,103062185316,AkD,AkF,-12881187625,AkG,199999991200,Alt,2800,117942604972,66155693228]⟩,⟨[AgJ,AA,Az,An,Ap,Ol,AgM,AgI,Rd,Aq,Agg,W5,AK,P8,X7],[20,AkC,117942596572,5600,AkE,Alt,AjD,103062185316,-12881187625,AkD,AkF,AkG,AoE,Alt,51786911744]⟩,⟨[Ag1,AA,AP,An,At,Gs,V2,SZ,Rd,Aq,Agg,WN,AK,QG,TE],[1,Ajo,Ake,56211552,AlK,AlK,1485239,-7272256,4687538,Ajz,AjA,AjB,Amt,Am6,36711744]⟩,⟨[Ag1,AA,AP,Ag,Gs,Td,SZ,Sm,Rd,Aq,Agg,WN,AK,QG,Pk],[1,Ajo,9929984,AkX,AlK,19509504,Ake,Am5,AlF,Ajz,AjA,AjB,An5,Am6,Aka]⟩,⟨[Ag1,AA,Aae,AP,An,At,Gs,V2,SZ,Rf,Ag2,W5,AK,QG,TM],[1,Ajo,Ajz,Ake,56211552,AlK,AlK,1485239,-7272256,4687538,AjA,AjB,Amt,Am6,36711744]⟩,⟨[Ag1,AA,Aae,AP,Ag,Gs,Td,SZ,Sm,Z6,Ag2,W5,AK,QG,Pk],[1,Ajo,Ajz,9929984,AkX,AlK,19509504,Ake,Am5,Amq,AjA,AjB,An5,Am6,Aka]⟩,⟨[Agi,AA,Age,An,Ao,Af,AB,.le xv13 (.add xk1 (.sub xv13 xv14)),Agf,Rh,Agg,AK,XJ,AN,AdF,.le (.sub xv13 xv14) (.mul (2) xk0)],[20,AkC,AkD,23491976912,16117298336,16117298336,AkE,23491971312,AkF,-12334851645,AkG,135530800656,100519379440,37418138480,23491971312,23491971312]⟩]
theorem Aqh:FQ.allOk 15 Aqg=true:=by decide +kernel
@[reducible] def Aqi:List FQ.C:=[⟨[AgJ,Aae,Az,Av,Ao,Af,Ap,Ay,Bd,Ahb,Ag3,Ah,AG,Ahc,Ahd,Ahf],[20,AkD,AlZ,AnB,Aj4,Aj4,AkE,73040830576,Al0,AkC,52820106984,Al1,3590079127,AkF,AkG,Al0]⟩,⟨[AgJ,Aae,Az,Av,Ao,Af,Ap,Ay,Bd,Ahb,Ag3,Ah,QX,Ahg,W5,Ahf],[20,AkD,AlZ,AnB,Aj4,Aj4,AkE,73040830576,Al0,AkC,52820106984,Al1,AkO,AkF,AkG,Al0]⟩,⟨[AgJ,Aae,Az,At,Ao,Af,Ap,Ay,Bd,Ah,QX,Ahg,Ahm,ZE,Ahf,W5],[20,AkD,AlZ,AnB,Aj4,Aj4,AkE,17468800576,AnC,Al1,AkO,AkF,AnD,AkC,Al0,AkG]⟩,⟨[AgJ,An,Ao,Af,Ap,Ay,Bd,Ahb,Ag3,Ah,Bp,Yh,Ahn,Aq,W5,Ahf],[4,5856446774,5331985090,551360703,Ajq,11739791483,6407806393,Ajy,8651771642,12264252047,4780624387,238109052,Ajr,Ajp,Ajs,6407806393]⟩,⟨[AgJ,AA,AP,Ao,Af,Ap,Ay,Ai,Ag3,Ah,Ac,Aq,Aho,Ahq,Ahr,WE],[1,Als,Aov,Akr,Akr,Akh,271197272,Aow,3857254779,3068304416,AkN,Ak6,Ak7,Aox,Aox,Ak8]⟩,⟨[AgJ,AA,AP,Ao,Af,Ap,Ay,Ai,Ag3,Ah,Ac,Ahs,Yk,Ahq,Aht,Xq],[1,Als,Aov,Akr,Akr,Akh,271197272,Aow,3857254779,3068304416,AkN,Ak6,Ak7,Aox,Aox,Ak8]⟩,⟨[AgJ,AA,AP,Ap,Ai,Ag3,Ah,Ac,Ahs,Ahu,Ahq,Ahv,YL,PT,Aeo],[1,Als,12516371993,Akh,Al2,21163218131,8129092776,AkM,Ak6,Ak7,5860643186,5860643186,Ak8,6258186132,3592193316]⟩,⟨[AgJ,AA,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,Aj,AgL,Q7,Aq,AhL,W5],[12,Any,12012137322,Aoz,Aoz,AnA,7967632644,10139505244,16951029776,22450882980,299243774,-22151642566,3197488447,Anz,AlX,AlY]⟩,⟨[AgJ,AA,Aae,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,AgL,Q9,Ag4,Xq],[20,AkC,AkD,AlZ,AnB,Aj4,Aj4,AkE,17468800576,AnC,AnD,Al1,AoA,AkO,AkF,AkG]⟩,⟨[AgJ,AA,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,AgL,Ra,Aq,AhM,YL],[20,AkC,AlZ,AnB,Aj4,Aj4,AkE,17468800576,AnC,AnD,Al1,AoA,AkO,AkD,AkF,AkG]⟩,⟨[AgJ,AA,Aae,Ag,At,Ap,Bd,Ah,AgL,AgI,Rc,AhN,WE,Ux,AU],[12,Any,Anz,90065485724,Aks,AnA,AjC,22450882980,-11225441544,4901372268,5854227759,AlX,AlY,54331761336,155622691856]⟩,⟨[AgJ,AA,Aae,Az,An,Ap,AgL,AgI,Rc,AhN,WE,X3,AN,AK,BK],[4,Ajy,Ajp,43704801884,Alr,Ajq,AjD,AoD,AkM,Ajr,Ajs,Aj4,AjC,AjM,AjD]⟩,⟨[AgJ,AA,Aae,Az,Ao,Af,Ap,Ag3,Ah,AgL,Rc,AhN,WE,AN,AK,MU],[20,AkC,AkD,AlZ,Aj4,Aj4,AkE,AnD,Al1,AoA,AkO,AkF,AkG,37418138480,AnC,Al0]⟩,⟨[AgJ,AA,Aae,An,Ao,Af,Ap,Ag3,AgL,Rc,AhN,WE,X3,AN,AK,Aaq],[28,34675041156,3143169148,7840,73040830504,73040830504,17745643104,54719149500,-59270539332,18486752577,765016168,2957607184,66155685044,52385393872,47107208916,59270539332]⟩,⟨[AgJ,AA,Aae,An,Ap,Ah,AgL,AgI,Rc,AhN,WE,X3,AN,Ab,Bq],[4,Ajy,Ajp,58073576268,Ajq,43704801884,AjD,AoD,AkM,Ajr,Ajs,Aj4,AjC,-3704803084,AjD]⟩,⟨[AgJ,AA,Aae,Az,Ao,Af,Ap,AO,Ai,Ag3,Ah,AgL,Rc,AhN,WE,EI],[20,AkC,AkD,AlZ,Aj4,Aj4,AkE,19122492128,AnC,AnD,Al1,AoA,AkO,AkF,AkG,Al0]⟩,⟨[AgJ,AA,An,Ap,Ah,AgL,AgI,Rd,Aq,Agg,W5,Ab,Bq,AN,X3],[4,Ajy,58073576268,Ajq,43704801884,AjD,AoD,AkM,Ajp,Ajr,Ajs,-3704803084,AjD,AjC,Aj4]⟩,⟨[AgJ,AA,Aae,An,Ap,Ai,Bd,Ah,AhR,AgL,AS,AgI,Z6,Ag2,W5],[108,133746587316,12123652428,264024287172,68447480544,137286605028,21590447588,285614704520,83556757700,229079825512,158877052616,370102918428,69558413175,2950776648,11407913424]⟩,⟨[AgJ,AA,Aae,An,Ap,Ai,Bd,Ah,AhR,AgL,AS,AgI,Ahg,Z8,W5],[108,133746587316,12123652428,264024287172,68447480544,137286605028,21590447588,285614704520,83556757700,229079825512,158877052616,370102918428,2950776648,69558413175,11407913424]⟩,⟨[AgJ,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ah,AgL,AS,AhS,Ahj,AhM,WU],[6,AnF,4363065854,2436639532,3120563468,Al3,Al3,AnE,Aks,6862375636,-6862377316,AkO,-7478992916,-7430365962,AmH,Akh]⟩,⟨[AgJ,Aae,Az,Av,At,Ao,Af,Ap,Bd,Ah,AgL,AS,Ahk,Ahl,AhM,WU],[6,AnF,4363065854,2436639532,3120563468,Al3,Al3,AnE,Aks,6862375636,-6862377316,AkO,-5002204262,2476788654,AmH,Akh]⟩,⟨[AgJ,Aae,Az,Ao,Af,Ap,Ay,Bd,Ah,AhR,AgL,AS,Ahm,ZE,AhM,WU],[6,AnF,4363065854,Al3,Al3,AnE,12140291904,7788577816,7788576136,926200500,-5009976316,3376998487,48626954,7430365962,AmH,Akh]⟩,⟨[Ag1,Aae,AP,An,Av,At,Ao,Af,Gs,Bd,Aa3,V2,AG,Ahc,UW,U3],[5,Aj2,AkY,AkZ,Amr,Ak0,Akf,Akf,Akc,Ak1,Akj,83642493,4992984,AjZ,Aj0,Ak2]⟩,⟨[Ag1,Aae,AP,An,Av,At,Ao,Af,Gs,Bd,Aa3,V2,QX,Ahg,W5,U3],[5,Aj2,AkY,AkZ,Amr,Ak0,Akf,Akf,Akc,Ak1,Akj,83642493,Alg,AjZ,Aj0,Ak2]⟩,⟨[Ag1,Aae,AP,An,Av,At,Ao,Af,Gs,Bd,QX,Ahg,ZB,ZE,U3,W5],[5,Aj2,AkY,AkZ,Amr,Ak0,Akf,Akf,Akc,Ak1,Alg,AjZ,AlH,Akj,Ak2,Aj0]⟩,⟨[Ag1,AA,AP,An,Ag,Ao,Af,Gs,Ai,V2,Bk,Aq,Aho,AaJ,Ahr,WU],[3,Akb,AkJ,An4,AlG,AjN,AjN,Ajw,AkA,Api,Alh,Aju,Ajv,Ak3,Ak3,Ajx]⟩,⟨[Ag1,AA,AP,An,Ag,Ao,Af,Gs,Ai,V2,Bk,Ahs,Yk,AaJ,Aht,Xq],[3,Akb,AkJ,An4,AlG,AjN,AjN,Ajw,AkA,Api,Alh,Aju,Ajv,Ak3,Ak3,Ajx]⟩,⟨[Ag1,AA,AP,An,Ag,Ao,Af,Gs,Ai,V2,Bk,Ahs,Ahu,AaJ,Ahv,Xq],[3,Akb,AkJ,An4,AlG,AjN,AjN,Ajw,AkA,Api,Alh,Aju,Ajv,Ak3,Ak3,Ajx]⟩,⟨[Ag1,AA,AP,An,Ao,Af,AB,Bk,Sm,ZC,Ahu,AaJ,Ajd,AK,AN,Aje],[3,Akb,AkJ,7243168,AjN,AjN,Ajw,Alh,39177819,Aju,Ajv,Ak3,Ajx,AlJ,Alo,Ak3]⟩,⟨[Ag1,AA,AP,An,Ao,Af,AB,Ac,Sm,ZC,Ahu,AaJ,Ajd,Ab,AN,Aje],[3,Akb,AkJ,7243168,Ajm,Ajm,Ajw,4994200,39177819,Aju,Ajv,Ak3,Ajx,AlJ,Alo,Ak3]⟩,⟨[Ag1,AA,AP,Av,Ao,Af,Gs,Bd,V2,Ah,Mn,SZ,Q7,Aq,AhL,W5],[5,Akj,159132704,39876480,Apj,4212064,Akc,Ak1,AlH,8424128,Ak0,Ali,Alg,Aj2,AjZ,Aj0]⟩,⟨[Ag1,AA,Aae,AP,Av,Ao,Af,AB,V2,Mn,SZ,Q9,Ag4,WU,X7,AN],[3,Akb,Aju,85651040,11640160,82983616,2667424,Ajw,41138373,40158096,-40158096,7941566,Ajv,Ajx,6142864,Alo]⟩]
theorem Aqj:FQ.allOk 15 Aqi=true:=by decide +kernel
@[reducible] def Aqk:List FQ.C:=[⟨[Ag1,AA,Aae,AP,An,Av,Ao,Af,AO,V2,SZ,Q9,Ag4,WU,F4,EI],[5,Akj,Aj2,AkY,AkZ,27590752,Akf,Akf,Am4,AlH,Ali,Alg,AjZ,Aj0,Akc,Ak2]⟩,⟨[Ag1,AA,AP,Av,Ao,Af,Gs,Bd,V2,Ah,Mn,SZ,Ra,Aq,AhM,WE],[5,Akj,159132704,39876480,Apj,4212064,Akc,Ak1,AlH,8424128,Ak0,Ali,Alg,Aj2,AjZ,Aj0]⟩,⟨[Ag1,AA,Aae,An,AB,Ah,SZ,Sm,Rc,AhN,Xq,AN,X3,Ab,Bq],[1,Ajo,Ajz,85651040,AjL,Ajm,Ajm,71938249,AlF,AjA,AjB,Aka,Akf,23781152,Ajm]⟩,⟨[Ag1,AA,Aae,AP,Av,Ao,Af,AB,V2,SZ,Rc,AhN,Xq,AN,TR,Aaq],[1,Ajo,Ajz,83041792,54276256,31756448,31756448,AjL,25998519,-19528896,11387826,AjA,AjB,Aka,An3,19528896]⟩,⟨[Ag1,AA,Aae,AP,An,Av,Ao,Af,AO,V2,SZ,Rc,AhN,Xq,F4,EI],[5,Akj,Aj2,AkY,AkZ,27590752,Akf,Akf,Am4,AlH,Ali,Alg,AjZ,Aj0,Akc,Ak2]⟩,⟨[Ag1,AA,AP,An,Bd,Td,OV,Sm,Rd,Aq,Agg,WN,AK,F4,P0],[5,Akj,144014016,82779296,51081024,17027008,Ajm,114946285,-22451990,Aj2,AjZ,Aj0,215022176,70829136,40260256]⟩,⟨[Ag1,AA,AP,An,At,Bd,Td,SZ,Sm,Rd,Aq,Agg,WN,AK,Jg],[1,Ajo,31746752,19499808,6499936,772320,12237248,Ajm,Am5,AlF,Ajz,AjA,AjB,52448320,AjL]⟩,⟨[Ag1,AA,At,Gs,Td,SZ,Sm,Rd,Aq,Agg,WN,AK,QG,Pn,Adj],[1,Ajo,16739812,AlK,AjL,20536628,29677425,-6998461,Ajz,AjA,AjB,34285528,Am6,18935112,10032252]⟩,⟨[Ag1,AA,AP,An,AB,SZ,AS,Sm,Rd,Aq,Agg,WN,Ab,Bq,AN],[1,Ajo,Ake,31737056,AjL,Am7,24474496,Am5,AlF,Ajz,AjA,AjB,-44677344,Am7,Aka]⟩,⟨[Ag1,AA,Aae,AP,An,Bd,Td,OV,Sm,Z6,Ag2,W5,AK,F4,P0],[5,Akj,Aj2,144014016,82779296,51081024,17027008,Ajm,114946285,22451990,AjZ,Aj0,215022176,70829136,40260256]⟩,⟨[Ag1,AA,Aae,AP,An,At,Bd,Td,SZ,Sm,Z6,Ag2,W5,AK,Jg],[1,Ajo,Ajz,31746752,19499808,6499936,772320,12237248,Ajm,Am5,Amq,AjA,AjB,52448320,AjL]⟩,⟨[Ag1,AA,Aae,At,Gs,Td,SZ,Sm,Z6,Ag2,W5,AK,QG,Pn,Adn],[1,Ajo,Ajz,16739812,AlK,AjL,20536628,29677425,6998461,AjA,AjB,34285528,Am6,18935112,10032252]⟩,⟨[Ag1,AA,Aae,AP,An,AB,SZ,AS,Sm,Z6,Ag2,W5,Ab,Bq,AN],[1,Ajo,Ajz,Ake,31737056,AjL,Am7,24474496,Am5,Amq,AjA,AjB,-44677344,Am7,Aka]⟩,⟨[Ag1,AA,Aae,AP,An,Gs,Ai,Bd,Td,SZ,AS,Sm,Ahg,Z8,W5],[5,Akj,Aj2,191457856,130223136,Akc,673248,3637184,28462144,81749248,65448192,114946285,AjZ,22451990,Aj0]⟩,⟨[Ag1,Aae,AP,Av,Ag,Ao,Af,Gs,Bd,Mn,SZ,So,HE,AhM,WE,Zq],[5,Aj2,150708576,39876480,8424128,Apj,4212064,Akc,Ak1,Ak0,Ali,Apk,Am8,AjZ,Aj0,Alg]⟩,⟨[Ag1,AP,Av,Ag,Ao,Af,Gs,Bd,Mn,SZ,So,HE,AhM,WE,Q1,Aq],[5,150708576,39876480,8424128,Apj,4212064,Akc,Ak1,Ak0,Ali,Apk,Am8,AjZ,Aj0,Alg,Aj2]⟩,⟨[Ag1,Aae,AP,Av,At,Gs,Bd,Td,AS,So,HE,AhM,WE,Xy,Qy],[3,Aju,105179936,195928896,77999232,Ajw,AkX,An3,88318464,-69586123,Am1,Ajv,Ajx,13471194,205317312]⟩,⟨[Ag1,Aae,AP,An,AO,Td,OV,So,HE,AhM,WE,AK,Xy,F4,EI],[5,Aj2,144014016,82779296,Am4,17027008,Ajm,112153475,Am8,AjZ,Aj0,266103200,22451990,Akc,51081024]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,AB,SZ,So,HE,AhM,WE,Ab,Bq,AN,Zq],[5,Aj2,AkY,AkZ,Akf,Akf,Akc,Ali,Apk,Am8,AjZ,Aj0,-27590752,Ali,Am4,Alg]⟩,⟨[Ag1,AP,An,Ao,Af,AB,SZ,So,HE,AhM,WE,Ab,Bq,AN,Q1,Aq],[5,AkY,AkZ,Akf,Akf,Akc,Ali,Apk,Am8,AjZ,Aj0,-27590752,Ali,Am4,Alg,Aj2]⟩,⟨[Ag1,Aae,AP,An,AB,SZ,AS,So,HE,AhM,WE,Ab,Bq,AN,Xy],[1,Ajz,Ake,31737056,AjL,Am7,24474496,22430695,-558562,AjA,AjB,-44677344,Am7,Aka,Amq]⟩,⟨[Ag1,Aae,AP,Av,Ag,Ao,Af,Gs,Bd,Mn,SZ,Sq,Ja,AhM,WE,Zk],[15,26349165,452125728,119629440,25272384,427904736,12636192,91706640,11584800,207634272,-219219072,-248134669,Akj,8478825,2363835,42779262]⟩,⟨[Ag1,AP,Ao,Gs,Bd,Td,Mn,SZ,Sq,Ja,AhM,WE,AK,Q3,Aq],[3,88740320,77999232,Ajw,AkX,4212064,38999616,-28680384,-36148329,Ajo,Ajv,Ajx,1346496,6028614,Aju]⟩,⟨[Ag1,Aae,AP,An,At,Gs,Bd,Td,SZ,Sq,Ja,AhM,WE,AK,XC],[3,Aju,95240256,58499424,19499808,Ajw,AkX,36711744,88318464,67850647,Ajo,Ajv,Ajx,157344960,13471194]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,AB,SZ,Sq,Ja,AhM,WE,Ab,Bq,AN,Zk],[15,26349165,659760000,182361888,220270464,220270464,91706640,-219219072,-248134669,Akj,8478825,2363835,-82772256,-219219072,218167680,42779262]⟩,⟨[Ag1,AP,An,AB,SZ,AS,Sq,Ja,AhM,WE,Ab,Bq,AN,Q3,Aq],[3,AkJ,95211168,Ajw,14894976,Akf,67850647,Ajo,Ajv,Ajx,-134032032,14894976,Alo,-13471194,Aju]⟩,⟨[Ag1,Aae,AP,An,AB,SZ,AS,Sq,Ja,AhM,WE,Ab,Bq,AN,XC],[3,Aju,AkJ,95211168,Ajw,14894976,Akf,67850647,Ajo,Ajv,Ajx,-134032032,14894976,Alo,13471194]⟩,⟨[Ag1,Aae,AP,An,Ao,Af,Gs,Bd,Td,Mn,SZ,AS,ZB,ZE,AhM,WE],[3,Aju,97115096,24451080,53716464,168312,Ajw,AkX,8062828,26774076,-4902552,12393852,2878597,Akb,Ajv,Ajx]⟩]
theorem Aql:FQ.allOk 15 Aqk=true:=by decide +kernel
@[reducible] def Aqm:List FQ.C:=[⟨[AgJ,AA,Ap,Kl,Ah,AgL,AgI,Aq,Agg,Rd,W5,AK,Tw,AN,AU,J8],[4,Ajy,Ajq,AjD,Ak9,AjD,AoD,Ajp,Ajr,AkM,Ajs,32516371140,Aj4,AjC,Aoz,AjD]⟩,⟨[AgJ,AA,Ap,Ol,AgN,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,GF,.le (.add (.k 11) xk1) xv4,BU],[4,Ajy,Ajq,Aks,Akd,AjD,18696600628,AkM,Ajp,Ajr,Ajs,39999998240,Aks,560,AjC,12273220428]⟩,⟨[AgJ,AA,Ag,Ap,Ol,AgN,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,TT,BU],[12,Any,22450879728,AnA,11225441544,21852400960,65557202880,71057057276,-7728712575,Anz,AlX,AlY,97549116672,11225441544,22450883088,44303283940]⟩,⟨[AgJ,AA,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,Ac,Aq,Aho,Ahp,AcN,WE],[5,Anr,149621887,4631002500,AmE,AmE,AmB,4367200144,4573911588,7013055111,9204912688,AkO,Ans,Ant,AmF,AmF,Anu]⟩,⟨[AgJ,AA,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,Ac,Ahs,Yk,Ahp,AcQ,Xq],[5,Anr,149621887,4631002500,AmE,AmE,AmB,4367200144,4573911588,7013055111,9204912688,AkO,Ans,Ant,AmF,AmF,Anu]⟩,⟨[AgJ,AA,Az,At,Ao,Af,Ap,Ay,Bd,Ag3,Ah,Ac,Ahs,Ahu,Ahp,AcT,YL],[5,Anr,149621887,4631002500,AmE,AmE,AmB,4367200144,4573911588,7013055111,9204912688,AkO,Ans,Ant,AmF,AmF,Anu]⟩,⟨[AgJ,AA,An,AH,Ao,Af,Ap,Ay,Bd,Al,Ah,Ac,Ahx,AgI,Ahu,Ahp,Ahy],[27,33436646829,38390841837,84457325,36202042670,36202042670,17111870136,48410152423,12123652428,62553682087,113068168792,3183501465,3030913107,37295269695,737694162,3030913107,2851978356]⟩,⟨[AgJ,An,Ao,Af,Ap,Ai,A1,Ah,Ac,AF,AhF,Ahi,AhG,AhE,Ahq,AhH,Ahj],[4,1193695301,Akd,Akd,Ajq,1391436178,3046095759,Ak9,-725767924,5983285305,Ajp,2323834296,Ajs,Ajr,1294054788,AlX,-4953577308]⟩,⟨[AgJ,Ag,Ao,Af,Ap,AO,Ah,Ac,AhF,AhG,AhE,Ahq,AhH,Ahk,Ahl,AK,AhI],[1,Aov,Akr,Akr,Akh,Al2,Aou,AkN,Ak6,Ak8,Ak7,1452186330,81966018,-168160465,412798109,Aow,1128672633]⟩,⟨[AgJ,Az,Ax,Ap,Ay,AM,Ah,Bk,AhG,AhE,AhH,Ahk,Ahl,AK,AhJ,AhK],[3,5120925477,6136880455,1901318904,2115991803,Al3,491795268,AmG,316886484,81966018,245898054,-504481395,Als,25444380668,336768123,Akh]⟩,⟨[AgJ,Ag,Ao,Af,Ap,Ah,Ac,AhF,AhG,AhE,Ahq,AhH,Ahk,Ahl,Ab,AN,AhI],[1,Aov,Akr,Akr,Akh,Aou,AkN,Ak6,Ak8,Ak7,1452186330,81966018,-168160465,412798109,Aow,Al2,1128672633]⟩,⟨[AgJ,An,Ao,Af,Ap,Ah,Ac,AhG,AhE,AhH,Ahk,Ahl,Ab,AN,AE,AhJ,AhK],[1,1706975159,Akr,Akr,Akh,Aou,AkN,Ak8,Ak7,81966018,-168160465,412798109,3339501697,Al2,2904372660,Ak6,211257656]⟩,⟨[AgJ,An,Ao,Af,Ap,Ai,A1,Ahb,Ah,Ac,AF,AhF,AhG,AhE,Ahq,AhH,ZE],[4,1193695301,Akd,Akd,Ajq,1391436178,3046095759,2629743012,Ak9,-725767924,5983285305,Ajp,Ajs,Ajr,1294054788,AlX,2323834296]⟩,⟨[AgJ,AA,At,Ap,Om,AgL,AgI,Rd,Aq,Agg,W5,AK,D6,Pn,Ab5,Tw],[4,Ajy,Ae7,Ajq,Aks,7184386072,23486190596,AkM,Ajp,Ajr,Ajs,32815611608,Aks,7184387192,Aoz,36520414692]⟩,⟨[AgJ,AA,Az,An,Ap,Ol,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,BC,X3],[4,Ajy,AoB,Alr,Ajq,Aks,7184386632,23486191716,AkM,Ajp,Ajr,Ajs,AjM,Aks,7184386632,14668014328]⟩,⟨[AgJ,AA,An,At,Ap,Om,Ag3,AgL,Rd,Aq,Agg,W5,AK,D6,Aaq,TE],[16,19814309232,87409608176,7483627732,10140367488,AnG,8432092296,-22450883052,13418357757,1796096656,437152096,1690061248,174967250520,AnG,14967255320,94893231428]⟩]
theorem Aqn:FQ.allOk 16 Aqm=true:=by decide +kernel
@[reducible] def Aqq:List FQ.C:=[⟨[Ag1,AA,AP,An,Av,At,Ao,Af,Gs,Bd,V2,Bk,Aq,Aho,ZH,AcN,WU],[5,Akj,AkY,AkZ,Amr,Ak0,AlI,AlI,Akc,Ak1,AlH,28519508,Aj2,AjZ,Am2,Am2,Aj0]⟩,⟨[Ag1,AA,AP,An,Av,At,Ao,Af,Gs,Bd,V2,Bk,Ahs,Yk,ZH,AcQ,Xq],[5,Akj,AkY,AkZ,Amr,Ak0,AlI,AlI,Akc,Ak1,AlH,28519508,Aj2,AjZ,Am2,Am2,Aj0]⟩,⟨[Ag1,AA,AP,An,Av,At,Ao,Af,Gs,Bd,V2,Bk,Ahs,Ahu,ZH,AcT,Xq],[5,Akj,AkY,AkZ,Amr,Ak0,AlI,AlI,Akc,Ak1,AlH,28519508,Aj2,AjZ,Am2,Am2,Aj0]⟩,⟨[Ag1,AA,AP,An,At,Ao,Af,Ay,Gs,Bd,Al,V2,Bk,Ahx,Ahu,ZH,Ajd],[3,Akb,94011196,21296056,7281140,AjN,AjN,72384500,Ajw,13798192,37940804,2980845,9523544,Aju,Ajv,Aju,Ajx]⟩,⟨[Ag1,AP,An,Ao,Af,AO,Gs,Bk,AhF,Yj,Aji,AhE,AaJ,AaK,HE,AK,Aje],[3,AkJ,7243168,AjN,AjN,AkA,Ajw,Alh,Aju,7708515,Ajx,Ajv,31449217,Am3,Am1,AlJ,25233850]⟩,⟨[Ag1,AP,An,Ao,Af,Ay,Gs,Al,Bk,Yj,Aji,AhE,AaK,HE,AK,ZM,Ajj],[3,69053566,7243168,AjN,AjN,55947554,Ajw,62898434,Alh,7708515,Ajx,Ajv,Am3,Am1,AlJ,Aju,945534]⟩,⟨[Ag1,AP,An,Ao,Af,AB,Bk,AhF,Yj,Aji,AhE,AaJ,AaK,HE,Ab,AN,Aje],[3,AkJ,7243168,AjN,AjN,Ajw,Alh,Aju,7708515,Ajx,Ajv,31449217,Am3,Am1,AlJ,Alo,25233850]⟩,⟨[Ag1,AP,An,Ao,Af,AB,Ac,Yj,Aji,AhE,AaK,HE,Ab,AN,AE,ZM,Ajj],[3,AkJ,70141602,Ajm,Ajm,Ajw,4994200,7708515,Ajx,Ajv,Am3,Am1,AlJ,Alo,62898434,Aju,945534]⟩,⟨[Ag1,AP,An,Ao,Af,AQ,Gs,Al,Bk,AF,AhF,Aji,AhE,AaJ,AaK,Sq,Ja],[3,102436284,50759988,AjN,AjN,22564836,Ajw,AkA,Alh,20951984,Aju,Ajx,Ajv,6215367,Am3,-7149953,Ajo]⟩,⟨[Ag1,AP,An,Ao,Af,AQ,Gs,Al,Bk,AF,AhF,Aji,AhE,AaJ,AaK,ZB,ZE],[3,102436284,50759988,AjN,AjN,22564836,Ajw,AkA,Alh,20951984,Aju,Ajx,Ajv,6215367,Am3,6032829,Akb]⟩]
theorem Aqr:FQ.allOk 16 Aqq=true:=by decide +kernel
@[reducible] def Aqs:List FQ.C:=[⟨[AgJ,AA,Az,Ap,Ol,Ah,AgO,AgI,Rd,Aq,Agg,W5,AK,P8,.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv15) xv6)) (.mul (35) xv6)) (.k 25)) (.mul (21) xv0)) xv16,.le xv16 (.k 71),TE],[20,AkC,180356473332,AkE,Alt,6734218888,Alt,83005230740,19111580885,AkD,AkF,AkG,193265775112,Alt,Aks,Aks,277643627960]⟩,⟨[AgJ,An,AH,Ao,Af,Ap,Ay,Bd,Al,Ahb,Ah,Bk,Ahx,Ahi,Ahz,AhA,Ahp,.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv9)) xv7) xv4)) xv16],[6,1493930010,540054826,6648602923,6648602923,AnE,19619682686,9731513160,1650584750,7430365962,12876026240,2699511777,AnF,13217264604,Akh,AmH,1941082182,491796108]⟩,⟨[AgJ,An,Ax,Ao,Af,Ap,Ay,Bd,Ahb,Ah,Bk,AF,Ahx,Ahi,Ahz,AhA,Ahp,AhC],[2,825840742,1175188835,Anw,Anw,AlY,4022514880,2588109576,2476788654,3741813830,681261211,320040525,224512082,3750026724,211257656,54644012,647027394,AmH]⟩,⟨[AgJ,Az,AH,Ao,Af,Ap,Ay,Bd,Ahb,Ah,Bk,AF,Ahx,Ahi,.le (.add (.mul (-4) (.k 16)) (.mul (2) xv16)) xv13,AhE,AhC,Ahp],[30,20145109410,1511055564,35621451747,35621451747,19013189040,13792733520,23306647080,37151829810,35982098040,5047252645,39018214156,3367681230,40735404300,AmB,819660180,6337729680,5826661770]⟩,⟨[AgJ,AA,Az,An,Ap,AO,AgL,AgI,Rd,Aq,Agg,W5,AK,.le (.sub xv15 (.mul (2) xv5)) (.mul (4) xk0),.le xv16 (.k 65),.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) xv3) (.mul (4) xv7)) xv14) xv6)) (.mul (4) xv15)) (.mul (10) xv5)) (.mul (48) xv0)) (.k 28)) xv16,TE],[20,AkC,56127207540,251450936624,AkE,29934510784,Alt,83005230740,19111580885,AkD,AkF,AkG,AoE,AnG,Aks,Aks,277643627960]⟩]
theorem Aqt:FQ.allOk 17 Aqs=true:=by decide +kernel
@[reducible] def Aqy:List FQ.C:=[⟨[Ag1,AP,An,Av,At,Ao,Af,Gs,Bd,Aa3,Bk,Aq,Ahx,Yj,Ajf,AhA,ZH,.le (.mul (4) (.sub (.sub (.add xv14 (.mul (2) xv10)) xv7) xv4)) xv16],[5,AkY,AkZ,Amr,Ak0,AlI,AlI,Akc,Ak1,Akj,28519508,569514,8213541,83642493,Aj0,AjZ,9789431,8478825]⟩,⟨[Ag1,AP,An,At,Ao,Af,Ay,Gs,Bd,Al,Aa3,Bk,Ahx,Yj,Ajf,AhA,ZH,Ps],[1,36829782,7939160,5368708,8980796,8980796,13592602,AjL,2918448,7154218,Ajo,3594752,Ajz,10856661,AjB,AjA,2071789,Ajv]⟩,⟨[Ag1,AP,An,Av,At,Ao,Af,AQ,Gs,Bd,Aa3,Bk,Ahx,Yj,.le (.add (.mul (-2) (.k 16)) (.mul (2) xv16)) xv13,AhE,Ps,ZH],[3,129817564,36996612,15651008,39111552,AjN,AjN,2134436,Ajw,AkX,Akb,16306604,Aju,49137027,Ajx,Ajv,945534,10357128]⟩]
theorem Aqz:FQ.allOk 17 Aqy=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower.uAob
open ProximityPrize.SubmissionBinaryLower.uAob
open ProximityPrize.SubmissionBinaryLower.FQ renaming f1 → q1
open ProximityPrize.SubmissionBinaryLower.FQ renaming f10 → q10
open ProximityPrize.SubmissionBinaryLower.FQ renaming f11 → q11
open ProximityPrize.SubmissionBinaryLower.FQ renaming f12 → q12
open ProximityPrize.SubmissionBinaryLower.FQ renaming f13 → q13
open ProximityPrize.SubmissionBinaryLower.FQ renaming f14 → q14
open ProximityPrize.SubmissionBinaryLower.FQ renaming f15 → q15
open ProximityPrize.SubmissionBinaryLower.FQ renaming f16 → q16
open ProximityPrize.SubmissionBinaryLower.FQ renaming f17 → q17
open ProximityPrize.SubmissionBinaryLower.FQ renaming f18 → q18
open ProximityPrize.SubmissionBinaryLower.FQ renaming f19 → q19
open ProximityPrize.SubmissionBinaryLower.FQ renaming f2 → q2
open ProximityPrize.SubmissionBinaryLower.FQ renaming f5 → q5
open ProximityPrize.SubmissionBinaryLower.FQ renaming f6 → q6
open ProximityPrize.SubmissionBinaryLower.FQ renaming f7 → q7
open ProximityPrize.SubmissionBinaryLower.FQ renaming f8 → q8
open ProximityPrize.SubmissionBinaryLower.FQ renaming f9 → q9


section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7s:MixRules62 .aux 16 ⟨3592193596,3592193596,-9999999700,2576237525,2886862715,-5025968972,-1015955791,0,1238394327,6896875887,0,0,-2279354613,633772968,112256041,0,27322006⟩ 105628828:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hc
  have y:=h.q.hi
  have d:=h.q.hL
  have u3:=h.q.he.2
  have u5:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n,u0,e1⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩|⟨m,n⟩
  ·have mixZ:=uo5 (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t,w0⟩|⟨o,h0,t,w0,j1⟩;exact q13 Ap9 1 J x y u5 h.q.hs h.cz un ezr erz m n e1 w0;exact q13 Ap9 2 J x y u5 h.q.hs un ezr erz m n e1 w0 j1
  ·have mixZ:=ukU (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩|⟨o,h0,t⟩;exact q13 Ap9 3 J x d y h.q.hr h.cz re un ezr erz m n h0;exact q13 Ap9 4 J x d y h.q.hr re un ezr erz m n h0 t
  ·have mixZ:=uih (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·exact q13 Ap9 5 J x d y h.q.hr h.cz re un ezr erz m n h0
  ·have mixZ:=uiS (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0⟩
   ·exact q13 Ap9 6 J x d y h.q.hr h.cz re un ezr erz m n h0
  ·have mixZ:=ums (by decide) m mix
   try simp only[ubq,auxSpec] at mixZ
   rcases mixZ with ⟨o,h0,t⟩|⟨o,h0,t⟩|⟨o,h0⟩
   ·rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·obtain l|l:=h.byR74 1;exact q6 AfG 4 u5 ez kwz m l;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases h.ucJ with ⟨f0,n0⟩|⟨f0,n0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;obtain d0|d0:=h.byT74 0;exact q2 Afy 0 s f0 d0;obtain e0|e0:=step53 w 0;exact q13 Ap9 7 J x d y h.q.hK h.cz n o t j l s e0;exact q13 Ap9 0 J x d u3 u5 h.b0 h.so h.cz ez m n t s e0;obtain d0|d0:=ubS (ubj a) (by decide) 0;exact q15 Aqh 6 J x d y h.b0 h.so h.cz ay n o t j l s n0 d0;obtain e0|e0:=step53 w 0;exact q13 Ap9 8 J x d y h.cz kwz n o t j l s e0;exact q13 Ap9 0 J x d u3 u5 h.b0 h.so h.cz ez m n t s e0;exact q14 Aqd 0 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q14 Aqd 0 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q14 Aqd 0 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q14 Aqd 0 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q14 Aqd 0 J x d u3 y h.b0 h.so h.cz m n t j s n0 t0;exact q13 Ap9 9 J x d u3 y h.cz uk m n t j l s
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,g0⟩;exact q13 Ap9 10 J x d y h.cz n o t j c1 a1 ve l;exact q13 Ap9 11 J x d y h.cz kz m n t j a1 ve g0
   ·exact q13 Ap9 12 J x d y uv uk ez kz kwz m n h0 t
   ·exact q13 Ap9 13 J x d y h.cz uv uk ez kz kwz n o h0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.hL
  have y:=h.q.hv.2
  have d:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,u0⟩|⟨m,n,u0⟩|⟨m,n⟩
  ·obtain ⟨o,t⟩:=ust mix m
   rcases hf with j|j;exact q14 Aqd 4 J x d y h.b0 h.so h.cz uv uk cm hg ie n t j;exact q15 Aqj 0 J x h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un av cm hg ie m n t j
  ·rcases h.far1 hg more m with o|o
   ·obtain ⟨j,p0,y0⟩:=uip mix m (by decide)
    rcases hf with l|l;exact q14 Aqd 5 J x y h.b0 h.so h.cz un uv cm hg ie m n y0 l;exact q15 Aqj 1 J x h.q.he.1 h.q.hv.1 h.b0 h.so h.cz un av cm hg ie m n y0 l
   ·rcases h.bucket hg with j|⟨j,p0⟩|⟨j,p0⟩|⟨j,p0⟩
    ·exact q1 Afw 2 o j
    ·obtain ⟨l,g0,k0⟩:=uip mix m (by decide)
     exact q14 Aqd 6 J x d y h.b0 h.so h.cz uv ie gr m n o p0 k0
    ·obtain ⟨l,g0,k0⟩:=uip mix m (by decide)
     exact q14 Aqd 7 J x d y h.b0 h.so h.cz uv ie gr m n j p0 k0
    ·rcases hf with l|l
     ·obtain ⟨s,r0,s0⟩:=uip mix m (by decide)
      exact q14 Aqd 8 J x y h.b0 h.so h.cz un uv ie m n j p0 l s0
     ·obtain ⟨s,r0,s0⟩:=uip mix m (by decide)
      exact q15 Aqj 2 J x h.q.he.1 h.q.ha h.b0 h.so h.cz un av ie m n j p0 l s0
  ·rcases usu mix m hp (by decide) with ⟨o,t,c0⟩|⟨o,t⟩;rcases hf with j|j;exact q14 Aqd 9 J d y h.b0 h.so h.cz uv cm hg ie m u0 t c0 j;exact q15 Aqj 3 J d h.b0 h.so h.cz un av cm hg ie ef m u0 t c0 j;exact q14 Aqd 10 J x d y h.cz uv cm ie gr her hw u0 o t
  ·obtain ⟨o,t⟩:=uoU mix m (by decide) (by decide)
   exact q14 Aqd 11 J x d y h.cz uv cm ie gr her hw m u0 t
  ·obtain ⟨o,t⟩:=uoU mix m (by decide) (by decide)
   exact q14 Aqf 0 J x d y h.cz uv cm ie gr her hw m n t
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have x:=h.q.hi
  have d:=h.q.he.1
  have u1:=h.q.he.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q16 Aqn 3 J n d h.q.ha h.b0 h.so h.cz un av hg ie hk hL wax1 o l m
    ·have j:=o
     obtain ⟨l,m⟩:=mixCell
     exact q15 Aqj 4 J n u1 h.b0 h.so h.cz un uv hg ie hk hL wax1 o l m
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q16 Aqn 4 J n d h.q.ha h.b0 h.so h.cz un av hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q15 Aqj 5 J n u1 h.b0 h.so h.cz un uv hg ie hk wax1 wax3 o l l0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     exact q16 Aqn 5 J n d h.q.ha h.b0 h.so h.cz un av hg ie hk wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,m,k0,l0⟩:=mixCell
     obtain s|s:=h.byR74 3
     ·obtain f0|f0:=step53 w 5;exact q15 Aqj 6 J n u1 h.cz uv hg ie hk wax1 wax3 o l l0 s f0;exact q5 AfE 3 u1 h.q.hv.1 h.q.hv.2 hs s f0
     ·obtain f0|f0:=step53 k 2
      ·exact q14 Aqf 1 J n h.q.hv.1 h.b0 h.so h.cz um ie hk g0x0 wax1 wax3 l0 s f0
      ·rcases h.vCases with d0|⟨d0,i1,x1,y1,z1,a2⟩
       ·exact q14 Aqf 2 J n d x h.cz um hk g0x0 wax1 wax3 l0 s f0 d0
       ·have vr:=hv d0
        exact q14 Aqf 3 J n x h.b0 h.so h.cz ie hk g0x0 wax1 wax3 l0 s d0 a2
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q16 Aqn 6 J n x h.q.hs h.b0 h.so h.cz un av ue ie hk lmu g0x0 wax2 o k0
    ·have j:=o
     obtain ⟨l,m,k0⟩:=mixCell
     exact q14 Aqf 4 J n d x h.b0 h.so h.cz ur ie hk rv g0x0 wax0 wax2 k0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain o|o:=nu2
   ·rcases nu with j|j;exact q17 Aqt 1 J x h.q.hs h.b0 h.so h.cz un av ue cm ie hs lmu2 g0x0 y2 y o j;exact q17 Aqt 2 J x h.q.hr h.b0 h.so h.cz un av cm ie hs rv lmu2 g0x0 y2 y o j
   ·rcases nu with j|j
    ·exact q17 Aqt 3 J d h.q.hs h.b0 h.so h.cz un av cm ie hs rv lmu g0x0 y2 y o j
    ·rcases h.bucket hg with l|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
     ·exact q1 Afw 2 g0x0 l
     ·exact q16 Aqn 7 J x h.b0 h.so h.cz uv ur ie hk rv lmu2 g0x0 y2 y o j m
     ·rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩
      ·rcases uca nuq2 with f0|⟨f0,n0⟩;exact q16 Aqn 8 J h.q.hv.2 h.b0 h.so h.cz um ie hk lmu2 y2 y o j l m s f0;exact q16 Aqn 9 J d h.q.hr h.cz un uk ie hs y2 y j l m s f0 n0
      ·have vr:=hv s
       rcases uca nuq2 with f0|⟨f0,n0⟩;exact q16 Aqn 10 J h.q.hv.2 h.b0 h.so h.cz ie hk lmu2 y2 y o j l m s m1 f0;exact q16 Aqn 11 J x h.b0 h.so h.cz ie hk y2 y j l m s m1 vr f0 n0
     ·exact q16 Aqn 12 J x h.b0 h.so h.cz uv ur cm ie hk rv lmu2 y2 y o j m
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have u0:=h.q.hc
  have u1:=h.q.hv.1
  have u2:=h.q.he.1
  have u4:=h.q.hi
  have u5:=h.q.hv.2
  have u6:=h.q.ha
  have u7:=h.q.hL
  have u9:=high.w5
  have v1:=high.w2
  have v2:=h.q.he.2
  have v3:=h.q.hp
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  refine LB fun J=>?_
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have paired:=unV (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[Mode53.spec,ubL,ubM,ubq,auxSpec] at paired
   rcases paired with ⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,_⟩,mixCell,_⟩|⟨⟨wax0,wax1⟩,mixCell,_⟩
   ·exact q8 AfK 2 u1 u5 u6 h.b0 h.so hg hw m wax0
   ·exact q8 AfK 3 u1 u5 u6 h.b0 h.so hg hw m wax0
   ·obtain ⟨o,h0,x⟩:=mixCell
    exact q15 Aqj 7 J u0 u6 h.b0 h.so h.cz un av hg ie hw m wax0 wax1 wax2 x
   ·obtain ⟨o,h0⟩:=mixCell
    exact q15 Aqj 8 J u0 u7 u2 u6 h.b0 h.so h.cz un av hg ie m wax0 wax1 h0
   ·obtain ⟨o,h0,x,w0⟩:=mixCell
    exact q15 Aqj 9 J u0 u2 u6 h.b0 h.so h.cz un av hg ie m wax0 wax1 wax3 w0
   ·obtain ⟨o,h0,x⟩:=mixCell
    obtain j|j:=ubS v3 (by decide) 5;obtain l|l:=step53 k 9;exact q8 ApZ 1 u1 u5 u6 h.b0 h.so hg m wax0 l;obtain s|s:=step53 i 0;exact q9 Ap1 1 v2 u1 u6 h.b0 hg la m wax0 j s;exact q15 Aqj 10 J u0 u7 u5 u6 h.cz av ie m g0x0 wax0 wax2 x l s;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩;rcases h.ueM high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;obtain n|n:=h.byT74 0;exact q2 Afy 0 l f0 n;obtain t|t:=step53 k 10;exact q14 Aqf 5 J u0 u7 u1 h.b0 h.so h.cz ie g0x0 wax0 wax2 x j l t;exact q14 Aqf 6 J u0 u7 u2 u4 h.cz g0x0 wax0 wax2 x j l s t;exact q15 Aqj 11 J u0 u7 u2 u4 h.cz m g0x0 wax0 wax2 x j l s f0;exact q15 Aqj 12 J u0 u7 u2 h.b0 h.so h.cz hg ie m wax0 wax2 x l s n0;exact q15 Aqj 13 J u0 u7 u4 h.b0 h.so h.cz hg m wax0 wax2 x j l s t0;exact q15 Aqj 14 J u0 u7 u4 h.cz ie m g0x0 wax0 wax2 x j l s r0;exact q15 Aqj 15 J u0 u7 u2 h.b0 h.so h.cz um uv hg ie m wax0 wax2 x k0
   ·obtain ⟨o,h0,x,_⟩:=mixCell
    rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩
     ·obtain s|s:=h.byT74 0;obtain f0|f0:=step53 p 65;rcases h.cash67 with n|⟨n,i1⟩;exact q1 Afw 0 l n;obtain t|t:=step53 k 13;exact q11 Ap5 1 u1 ie lm m u9 g0x0 wax0 l s f0 i1 t;exact q17 Aqt 4 J u0 u2 u4 h.cz um m g0x0 wax0 wax1 wax2 x j s f0 i1 t;obtain n|n:=step53 k 13;rcases h.cash67 with t|⟨t,h1⟩;exact q1 Afw 0 l t;obtain d|d:=step53 e 0;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 n d;obtain o0|o0:=ubS v3 (by decide) 5;exact q8 ApZ 2 v2 u1 u5 av hg lm l s o0;exact q14 Aqf 7 J u0 h.cz um u9 g0x0 wax0 wax1 wax2 x j n d o0;obtain t|t:=step53 r 12;exact q8 ApZ 3 u1 av hg m wax0 l s n t;exact q14 Aqd 1 J u0 u2 u4 h.cz um g0x0 wax0 wax1 wax2 x j n t;rcases h.cash67 with f0|⟨f0,n0⟩;exact q1 Afw 0 l f0;obtain n|n:=ubS v3 (by decide) 5;obtain t|t:=step53 r 10;exact q6 ApV 0 u1 u5 u6 hg ie lm t;rcases h.uCases with d|⟨d,o1,l1,s1,w1⟩;obtain o0|o0:=step53 p 82;obtain m0|m0:=step53 k 13;obtain q0|q0:=step53 i 0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;obtain v0|v0:=ubS (ubj a) (by decide) 0;exact q16 Aqn 0 J u0 h.cz ay ie m g0x0 wax1 wax2 o x j t d q0 v0;exact q7 ApX 4 v2 u1 u5 ya hg lm n v0;exact q14 Aqd 2 J u0 u4 h.cz g0x0 wax1 wax2 o x j n t d m0;obtain m0|m0:=step53 k 13;obtain q0|q0:=step53 i 0;exact q7 ApX 0 lm m g0x0 wax0 n t m0 q0;obtain v0|v0:=ubS (ubj a) (by decide) 0;exact q16 Aqn 0 J u0 h.cz ay ie m g0x0 wax1 wax2 o x j t d q0 v0;exact q7 ApX 4 v2 u1 u5 ya hg lm n v0;exact q14 Aqd 2 J u0 u4 h.cz g0x0 wax1 wax2 o x j n t d m0;exact q6 ApV 1 v2 u1 u5 hg lm n l1;rcases h.uCases with t|⟨t,h1,d1,p1,k1⟩;obtain d|d:=step53 k 13;exact q14 Aqf 8 J u0 u1 h.cz ie u9 g0x0 wax0 wax1 wax2 x n t d;exact q14 Aqf 9 J u0 u2 u4 h.cz g0x0 wax0 wax1 wax2 x j n t d;obtain d|d:=step53 p 49;obtain o0|o0:=step53 k 13;obtain m0|m0:=ubS (ubj a) (by decide) 1;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;obtain q0|q0:=step53 r 12;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q14 Aqd 3 J u0 h.cz um ie u9 g0x0 wax0 wax1 wax2 x j o0 q0;obtain m0|m0:=step53 r 12;exact q5 ApT 0 hg m wax0 d1 o0 m0;exact q14 Aqd 1 J u0 u2 u4 h.cz um g0x0 wax0 wax1 wax2 x j o0 m0;obtain o0|o0:=step53 k 13;obtain m0|m0:=ubS (ubj a) (by decide) 1;exact q9 Ap1 0 u1 ay ie lm m g0x0 wax0 n o0 m0;obtain q0|q0:=step53 r 12;exact q7 ApX 1 u1 ya hg ie lm n m0 q0;exact q14 Aqd 3 J u0 h.cz um ie u9 g0x0 wax0 wax1 wax2 x j o0 q0;obtain m0|m0:=step53 r 12;exact q5 ApT 0 hg m wax0 d1 o0 m0;exact q14 Aqd 1 J u0 u2 u4 h.cz um g0x0 wax0 wax1 wax2 x j o0 m0
     ·obtain s|s:=ubS v3 (by decide) 5;obtain f0|f0:=step53 r 10;exact q7 AfI 0 u1 u5 u6 hg lm m g0 f0;exact q16 Aqn 13 J u0 u6 h.cz ut m g0x0 wax0 wax1 wax2 x j l k0 s f0;exact q16 Aqn 14 J u0 u2 u4 h.cz ut m g0x0 wax0 wax1 wax2 x j l g0 s
     ·obtain s|s:=step53 k 13;exact q8 AfK 4 v2 lm m g0x0 wax0 j g0 s;exact q16 Aqn 15 J u0 u4 u6 h.cz ut hg m wax0 wax1 wax2 x j l k0 s
     ·obtain s|s:=ubS (ubj a) (by decide) 0;exact q8 AfK 0 u1 ay ie lm m g0 s;obtain f0|f0:=step53 p 71;obtain n|n:=step53 r 11;exact q7 ApX 2 u1 u5 ya hg ie lm s n;obtain t|t:=step53 k 13;obtain d|d:=step53 e 0;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t d;exact q16 Aqn 1 J u0 h.cz ut lm m g0x0 wax0 wax1 wax2 x j l k0 n d;exact q17 Aqt 0 J u0 u2 h.cz ut ie m g0x0 wax0 wax1 wax2 x j l l0 f0 t;obtain n|n:=step53 w 22;exact q6 AfG 3 u2 ya hg m g0 s n;obtain t|t:=step53 r 12;obtain d|d:=step53 e 0;exact q7 ApX 3 u1 ie lm m g0x0 n t d;exact q16 Aqn 2 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 x j l n d;obtain d|d:=ubS v3 (by decide) 6;exact q15 Aqh 0 J u0 h.cz ut u9 g0x0 wax1 wax2 o x j l k0 t d;exact q15 Aqh 1 J u0 u2 u4 h.cz ut u9 g0x0 wax0 wax1 wax2 x j l d
     ·obtain s|s:=ubS (ubj a) (by decide) 0;exact q8 AfK 0 u1 ay ie lm m g0 s;obtain f0|f0:=step53 p 71;obtain n|n:=step53 r 11;exact q7 ApX 2 u1 u5 ya hg ie lm s n;obtain t|t:=step53 k 13;obtain d|d:=step53 e 0;exact q8 ApZ 0 u1 ie lm m g0x0 wax0 t d;exact q16 Aqn 1 J u0 h.cz ut lm m g0x0 wax0 wax1 wax2 x j l k0 n d;exact q17 Aqt 0 J u0 u2 h.cz ut ie m g0x0 wax0 wax1 wax2 x j l l0 f0 t;obtain n|n:=step53 w 22;exact q6 AfG 3 u2 ya hg m g0 s n;obtain t|t:=step53 r 12;obtain d|d:=step53 e 0;exact q7 ApX 3 u1 ie lm m g0x0 n t d;exact q16 Aqn 2 J u0 u5 h.cz ut lm m g0x0 wax0 wax1 wax2 x j l n d;obtain d|d:=ubS v3 (by decide) 6;exact q15 Aqh 0 J u0 h.cz ut u9 g0x0 wax1 wax2 o x j l k0 t d;exact q15 Aqh 1 J u0 u2 u4 h.cz ut u9 g0x0 wax0 wax1 wax2 x j l d
    ·rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;exact q1 Afw 1 f1 l;obtain s|s:=ubS v3 (by decide) 5;exact q7 ApX 5 v2 u5 hg m v1 j p0 s;exact q15 Aqj 16 J u0 u4 h.cz ie m g0x0 wax0 wax1 wax2 x j p0 a1 s;exact q6 AfG 7 v2 u4 v1 j p0 k0;exact q6 AfG 2 ie v1 j p0 g0;exact q6 AfG 2 ie v1 j p0 g0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,h0⟩:=mixCell
     exact q15 Aqj 17 J u0 u7 u4 h.cz uv av ie lm m v1 g0x0 wax0 y7 h0
    ·obtain ⟨o,h0⟩:=mixCell
     exact q15 Aqj 18 J u0 u7 u4 h.cz uv av ie lm m v1 g0x0 wax1 ge8 h0
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   exact q15 Aqj 19 J u7 u2 u1 u6 h.b0 h.so h.cz av ie m v1 g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   exact q15 Aqj 20 J u7 u2 u1 u6 h.b0 h.so h.cz av ie m v1 g0x0 g0x1 y y2
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,auxSpec] at y2
   exact q15 Aqj 21 J u7 u2 h.b0 h.so h.cz un av ie lm m v1 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end



section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7t:MixRules62 .skip 16 ⟨400,400,-896,216,232,-448,-184,0,55,496,0,0,-81,0,0,27,0⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have n:=h.q.hc
  have t:=h.q.hX
  have u1:=h.q.he.2
  have u3:=h.q.hv.1
  have u5:=h.q.hi
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  refine LB fun J=>?_
  rcases cost with ⟨m,i0,u0,e1⟩|⟨m,i0⟩|⟨m,i0⟩|⟨m,i0⟩|⟨m,i0⟩
  ·exact q10 Ap3 4 J n un ezr erz m u0
  ·exact q10 Ap3 5 J n t un ezr erz m
  ·exact q10 Ap3 6 J n t un ezr erz m
  ·exact q10 Ap3 7 J n t un ezr erz m
  ·obtain o|o:=h.byR74 1
   ·exact q6 AfG 4 u3 ez kwz m o
   ·rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩
    ·rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;rcases h.ucJ with ⟨s,r0⟩|⟨s,r0⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩|⟨s,r0,s0,b1⟩;obtain f0|f0:=h.byT74 0;exact q2 Afy 0 l s f0;obtain y|y:=step53 w 0;obtain x|x:=ubV hb0 (by decide) (-2);exact q10 Ap3 8 J n t u1 h.q.hK ez kwz j l x;exact q10 Ap3 0 J n t u5 o j l y x;obtain x|x:=ubS (ubj a) (by decide) 0;obtain d|d:=step53 e 0;exact q10 Ap3 9 J n t h.q.hK m o j l d;exact q6 ApV 2 u3 ay ez az y x d;obtain d|d:=step53 k 0;obtain o0|o0:=step53 i 0;exact q5 AfE 0 u3 h.b0 h.so y d o0;exact q10 Ap3 1 J n t u3 ez kz m o l o0;exact q10 Ap3 2 J n t u1 u5 m j l y d;obtain f0|f0:=ubS (ubj a) (by decide) 0;obtain y|y:=step53 w 0;obtain x|x:=ubV hb0 (by decide) (-2);exact q10 Ap3 3 J n t u1 ez kwz j l y x;exact q10 Ap3 0 J n t u5 o j l y x;exact q12 Ap7 0 J n t h.q.hK ay ez o j l r0 f0 y;obtain y|y:=step53 w 0;obtain x|x:=ubV hb0 (by decide) (-2);exact q10 Ap3 3 J n t u1 ez kwz j l y x;exact q10 Ap3 0 J n t u5 o j l y x;obtain x|x:=step53 k 0;obtain d|d:=step53 i 0;exact q5 AfE 0 u3 h.b0 h.so y x d;exact q10 Ap3 1 J n t u3 ez kz m o l d;exact q10 Ap3 2 J n t u1 u5 m j l y x;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q11 Ap5 0 J n t u1 h.b0 h.so m j l r0 s0;exact q10 Ap3 10 J n t u1 uk m o j l
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv j
     rcases h.neg hz with l|⟨l,g0⟩;exact q10 Ap3 11 J n t u5 m j c1 a1 ve l;exact q10 Ap3 12 J n t kz m j a1 ve g0
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨j,l⟩|⟨j,l⟩|⟨j,l,u0⟩|⟨j,l,u0⟩|⟨j,l⟩;exact q11 Ap5 3 J h.q.hX h.q.hi m h.b0 h.so uv cm ie gr her j;exact q11 Ap5 4 J h.q.hX h.q.hi m h.b0 h.so uv cm ie gr her j;exact q11 Ap5 5 J h.q.hX h.q.hi m h.b0 h.so uv cm ie ef gr her;exact q11 Ap5 6 J h.q.hX h.q.hi m uv cm ie gr her hw j;exact q11 Ap5 7 J h.q.hX h.q.hi m uv cm ie gr her hw j
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have j:=h.q.hc
  have l:=h.q.hv.2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·specialize eqn g0x0
   simp only[Mode53.spec,ubL,ubM] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩;rcases nu with o|o;exact q13 Ap9 14 J j l h.b0 h.so un av hg ie hs hX wax0 o;exact q12 Ap7 1 J j h.q.hi l h.b0 h.so uv hg ie hs hX wax0 o;rcases nu with o|o;exact q13 Ap9 15 J j l h.b0 h.so un av hg ie hs wax0 wax2 o;exact q12 Ap7 2 J j h.q.hi l h.b0 h.so uv hg ie hs wax0 wax2 o;rcases nu with o|o;exact q13 Ap9 16 J j l h.b0 h.so un av hg ie hs wax0 wax2 o;exact q12 Ap7 3 J j h.q.hi l h.b0 h.so uv hg ie hs wax0 wax2 o;exact q11 Ap5 8 J j h.q.hi h.b0 h.so ur ie hs rv g0x0 wax1
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases nu with o|o;exact q13 Ap9 17 J h.q.he.2 h.b0 h.so un av cm ie hk rv xmu g0x0 o;exact q12 Ap7 4 J h.q.hi l h.b0 h.so uv cm ie hs rv xmu g0x0 o
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=high.eq
  have n:=h.q.hc
  have x:=h.q.hv.1
  have d:=h.q.he.2
  have u2:=h.q.hi
  have u3:=h.q.hv.2
  have u4:=h.q.hX
  have u5:=h.q.ha
  have u6:=h.q.he.1
  have u7:=h.q.hp
  have v0:=high.w2
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·have extra:=mainY g0x0
   simp only[Main,ubq,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,ubL,ubM] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact XF (q8 AfK 2 x u3 u5 h.b0 h.so hg hw m wax0)
   ·exact XF (q8 AfK 3 x u3 u5 h.b0 h.so hg hw m wax0)
   ·exact LB fun J=>q12 Ap7 5 J n u4 d h.b0 h.so un av hg ie m wax0
   ·obtain o|o:=ubS u7 (by decide) 6;exact XF (q9 AfO 4 d x u3 u5 h.b0 h.so hg m wax0 o);rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;obtain l|l:=step53 k 8;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;exact LB fun J=>q11 Ap5 9 J n u4 x h.b0 h.so ie g0x0 wax0 o l s;exact XF (q8 ApZ 4 x u3 h.b0 h.so hg m wax0 l s0);obtain s|s:=step53 r 14;exact XF (q5 ApT 1 u5 hg m wax0 l s);rcases h.uCases with f0|⟨f0,n0,t0,x0,u1⟩;obtain t|t:=ubS u7 (by decide) 7;exact LB fun J=>q11 Ap5 10 J n u4 u2 g0x0 wax0 j l s f0 t;exact LB fun J=>q11 Ap5 11 J n u4 u6 h.b0 h.so g0x0 wax0 j f0 t;exact LB fun J=>q12 Ap7 6 J n u4 h.b0 h.so um hg ie m wax0 j l t0;obtain l|l:=ubS u7 (by decide) 7;exact XF (q6 ApV 3 d hg m wax0 p0 c1 l);exact XF (q7 ApX 6 u2 ie hw m g0x0 j p0 l)
   ·obtain o|o:=ubS u7 (by decide) 5;exact XF (q9 Ap1 2 d x u3 u5 h.b0 h.so hg m wax0 o);rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;obtain l|l:=step53 r 12;exact XF (q9 Ap1 3 x u5 h.b0 h.so hg ie m wax0 o l);rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;obtain f0|f0:=ubS u7 (by decide) 6;obtain t|t:=step53 w 19;exact LB fun J=>q11 Ap5 12 J n u2 g0x0 wax0 wax2 j l s f0 t;obtain e0|e0:=step53 i 0;exact XF (q7 ApX 7 d x h.b0 h.so wax0 f0 t e0);rcases h.ueM high with ⟨j0,o1⟩|j0|⟨j0,o1,l1,s1⟩|⟨j0,o1,l1,s1⟩;obtain o0|o0:=h.byT74 0;exact XF (q2 Afy 0 s j0 o0);obtain m0|m0:=ubS (ubj a) (by decide) 0;exact LB fun J=>q13 Ap9 18 J n ay m g0x0 wax0 wax2 j l s f0 e0 m0;exact XF (q10 Ap3 13 d x u3 h.b0 h.so ya hg m wax0 f0 m0);exact LB fun J=>q12 Ap7 7 J n m g0x0 wax0 wax2 j l s f0 e0 j0;exact XF (q9 Ap1 4 d x u3 h.b0 h.so hg m wax0 f0 o1);exact XF (q9 Ap1 5 d x h.b0 h.so hg m wax0 f0 l1);exact LB fun J=>q11 Ap5 13 J n u6 h.b0 h.so g0x0 wax0 wax2 j s f0;exact LB fun J=>q12 Ap7 8 J n u3 h.b0 h.so um hg ie m wax0 wax2 j s0;obtain l|l:=ubS u7 (by decide) 6;exact XF (q6 ApV 4 d hg m wax0 p0 c1 l);exact LB fun J=>q12 Ap7 9 J n u2 ie m g0x0 wax0 wax2 p0 a1 l
   ·obtain o|o:=step53 r 10;exact XF (q8 AfK 24 x u3 u5 h.b0 h.so hg m wax0 o);rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;obtain l|l:=ubS u7 (by decide) 5;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;obtain f0|f0:=step53 w 21;obtain t|t:=step53 i 0;exact XF (q9 Ap1 1 d x u5 h.b0 hg la m wax0 l t);exact LB fun J=>q11 Ap5 14 J n g0x0 wax0 wax1 o j l s f0 t;exact XF (q7 ApX 8 d x u3 h.b0 h.so wax0 l f0);exact XF (q9 Ap1 6 d x u3 h.b0 h.so hg m wax0 l s0);rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;rcases h.ueM high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;obtain t|t:=h.byT74 0;exact XF (q2 Afy 0 s f0 t);obtain e0|e0:=step53 k 10;exact LB fun J=>q11 Ap5 2 J n x h.b0 h.so ie g0x0 wax0 wax1 l s e0;exact LB fun J=>q11 Ap5 15 J n u6 u2 g0x0 wax0 wax1 j l s e0;exact LB fun J=>q12 Ap7 10 J n u6 u2 m g0x0 wax0 wax1 j l s f0;obtain t|t:=ubS (ubj a) (by decide) 0;exact XF (q2 Afy 3 ay n0 t);obtain e0|e0:=step53 k 10;exact LB fun J=>q11 Ap5 2 J n x h.b0 h.so ie g0x0 wax0 wax1 l s e0;exact LB fun J=>q12 Ap7 11 J n u6 u2 m g0x0 wax0 wax1 j s n0 e0;exact LB fun J=>q12 Ap7 12 J n h.b0 h.so hg m wax0 wax1 j l s t0;obtain f0|f0:=step53 r 12;exact XF (q9 Ap1 7 x h.b0 h.so hg ie m wax0 l s0 f0);exact LB fun J=>q11 Ap5 16 J n u6 h.b0 h.so um g0x0 wax0 wax1 j f0;obtain l|l:=step53 r 12;exact XF (q5 ApT 2 hg m wax0 p0 c1 l);exact LB fun J=>q12 Ap7 13 J n u2 ie m g0x0 wax0 wax1 j p0 a1 l
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with o|⟨o,h0,c0,w0,j1,n1⟩;exact LB fun J=>q12 Ap7 14 J n u4 u6 av ie lm m v0 g0x0 wax0 o;exact LB fun J=>q12 Ap7 15 J n u4 u2 ie m v0 g0x0 wax0 o h0 n1
    ·exact LB fun J=>q11 Ap5 17 J n u4 d u2 uv ie v0 high.w5 g0x0 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact LB fun J=>q12 Ap7 16 J u4 u6 u2 u5 h.b0 h.so av ie m v0 g0x0 g0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   rcases hb3 g0x0 with o|⟨o,h0,c0⟩|o;exact LB fun J=>q12 Ap7 17 J u4 u3 h.b0 h.so un av ie m g0x0 g0x1 o;exact LB fun J=>q12 Ap7 18 J u6 h.b0 h.so av ie m v0 g0x0 g0x1 o c0;exact LB fun J=>q11 Ap5 18 J u4 d u2 uv ie v0 high.w5 g0x0 g0x1 o
  ·have y:=rest (by omega)
   simp only[Mode53.spec,ubL,ubM] at y
   exact LB fun J=>q12 Ap7 19 J u4 u6 u2 u5 h.b0 h.so av cm ie m v0 g0x1

end ProximityPrize.SubmissionBinaryLower.ube.ubf
end

section
namespace ProximityPrize.SubmissionBinaryLower.ube.ubf
set_option autoImplicit false
set_option maxHeartbeats 70000000
set_option maxRecDepth 7200
theorem uB7u:MixRules62 .psi 16 ⟨56211552,56211552,-53220640,17961592,26022408,-43984000,-11477896,0,558562,0,0,6113776,-13059273,0,1756611,0,565255⟩ 157589:=by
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
  rcases cost with ⟨l,m,u0,e1⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩|⟨l,m⟩
  ·have mixZ:=uAHp (by decide) l mix (by decide)
   obtain ⟨o,n,x,w0⟩:=mixZ
   exact q13 Aqb 0 J s t d un ut ezr erz l m e1 w0
  ·have mixZ:=uuq (by decide) l mix (by decide)
   try simp only[ubq,psiSpec] at mixZ
   obtain ⟨o,n⟩:=mixZ
   exact q13 Aqb 1 J s y t d un ut ue erz l m n
  ·have mixZ:=uih (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨o,n⟩
   ·exact q13 Aqb 2 J s y t d un ut ue erz l m n
  ·have mixZ:=uiS (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨o,n⟩
   ·exact q13 Aqb 3 J s y t d un ut ue erz l m n
  ·have mixZ:=ums (by decide) l mix
   try simp only[ubq,psiSpec] at mixZ
   rcases mixZ with ⟨o,n,x⟩|⟨o,n,x⟩|⟨o,n⟩;obtain j|j:=h.byR74 1;exact q6 AfG 4 d ez kwz l j;exact q13 Aqb 4 J s y h.q.he.2 t h.b0 h.so ut uk ez m o x j;exact q13 Aqb 5 J s y h.q.he.2 t h.b0 h.so ut uk ez kwz l m x;exact q13 Aqb 6 J s y h.q.he.2 t h.b0 h.so ut uk ez kwz m o n
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have x:=h.q.he.2
  have y:=h.q.hi
  have d:=h.q.hL
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[ubq,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  refine LB fun J=>?_
  rcases cost with ⟨m,n⟩|⟨m,n⟩|⟨m,n,u0⟩|⟨m,n,u0⟩|⟨m,n⟩
  ·obtain ⟨o,t⟩:=ust mix m
   rcases hf with j|j;exact q14 Aqf 10 J d x y h.q.hv.2 h.q.hK h.b0 h.so ut uk cm hg n t j;exact q15 Aqj 22 J d x y h.q.hv.1 h.q.ha h.b0 h.so ut av cm hg m n t j
  ·rcases h.far1 hg more m with o|o
   ·obtain ⟨j,p0,y0⟩:=uip mix m (by decide)
    rcases hf with l|l;exact q14 Aqf 11 J d x y h.b0 h.so ut uv cm hg ie m n y0 l;exact q15 Aqj 23 J d x y h.q.hv.1 h.q.ha h.b0 h.so ut av cm hg m n y0 l
   ·rcases h.bucket hg with j|⟨j,p0⟩|⟨j,p0⟩|⟨j,p0⟩
    ·exact q1 Afw 2 o j
    ·obtain ⟨l,g0,k0⟩:=uip mix m (by decide)
     exact q14 Aqf 12 J d x y h.q.hv.2 h.b0 h.so ut uv gr m n o p0 k0
    ·obtain ⟨l,g0,k0⟩:=uip mix m (by decide)
     exact q14 Aqf 13 J d x y h.q.hv.2 h.b0 h.so ut uv gr m n j p0 k0
    ·rcases hf with l|l
     ·obtain ⟨s,r0,s0⟩:=uip mix m (by decide)
      exact q14 Aqf 14 J d x y h.b0 h.so ut uv ie m n j p0 l s0
     ·obtain ⟨s,r0,s0⟩:=uip mix m (by decide)
      exact q15 Aqj 24 J d x y h.q.hv.1 h.q.ha h.b0 h.so ut av m n j p0 l s0
  ·rcases usu mix m hp (by decide) with ⟨o,t,c0⟩|⟨o,t⟩;exact q14 Aqf 15 J x y h.b0 h.so ut uv cm ie gr her m u0 t c0;exact q14 Aqf 16 J d x y ut uv cm ie gr her hw u0 o t
  ·obtain ⟨o,t⟩:=uoU mix m (by decide) (by decide)
   exact q14 Aqf 17 J d x y ut uv cm ie gr her hw m u0 t
  ·obtain ⟨o,t⟩:=uoU mix m (by decide) (by decide)
   exact q14 Aqf 18 J d x y ut uv cm ie gr her hw m n t
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=h.q.hi
  have d:=h.q.hc
  have u1:=h.q.ha
  have u2:=h.pay.pole.1
  have u3:=h.q.hv.1
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=h.twoV73 hv
  refine LB fun J=>?_
  obtain g0x0|g0x0:=h.step hg
  ·obtain ⟨M,nu,lmu,xmu,nuq,paired⟩:=unO (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[Mode53.spec,ubL,ubM,ubq,psiSpec] at paired
   rcases paired with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x⟩:=mixCell
     exact q16 Aqr 0 J d m n u3 u1 h.b0 h.so ut av hg hs hL wax1 o l x
    ·have j:=o
     obtain ⟨l,x⟩:=mixCell
     exact q15 Aqj 25 J d m n h.q.hv.2 h.b0 h.so ut uv hg hs hL wax1 o l x
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     exact q16 Aqr 1 J d m n u3 u1 h.b0 h.so ut av hg hs wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     exact q15 Aqj 26 J d m n h.q.hv.2 h.b0 h.so ut uv hg hs wax1 wax3 o l l0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     exact q16 Aqr 2 J d m n u3 u1 h.b0 h.so ut av hg hs wax1 wax3 o l l0
    ·have j:=o
     obtain ⟨l,x,k0,l0⟩:=mixCell
     exact q15 Aqj 27 J d m n h.q.hv.2 h.b0 h.so ut uv hg hs wax1 wax3 o l l0
   ·rcases nu with o|o
    ·have j:=o
     obtain ⟨l,x,k0⟩:=mixCell
     exact q16 Aqr 3 J d m n u1 h.b0 h.so un ut av ue hg hs lmu wax2 o k0
    ·have j:=o
     obtain ⟨l,x,k0⟩:=mixCell
     rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩
     ·obtain f0|f0:=step53 w 0;exact q14 Aqf 19 J d n un ut ue hk g0x0 wax0 wax2 k0 s f0;rcases h.uCases with d0|⟨d0,i1,x1,y1,z1⟩;obtain e0|e0:=step53 i 0;rcases uca nuq with j0|⟨j0,o1⟩;exact q15 Aqj 28 J d m n h.b0 h.so u2 hs g0x0 wax0 wax2 o k0 s d0 j0;obtain o0|o0:=step53 k 0;exact q5 AfE 2 u3 h.b0 h.so f0 e0 o0;exact q14 Aqf 20 J d m n u2 hk g0x0 wax0 wax2 k0 s f0 d0 o0;exact q14 Aqf 21 J d m h.b0 h.so u2 re hs g0x0 wax0 wax2 k0 s d0 e0;exact q14 Aqf 22 J d m n uk ur hk g0x0 wax0 wax2 k0 s d0 i1
     ·have vr:=hv s
      rcases uca nuq with f0|⟨f0,n0⟩;exact q15 Aqj 29 J d m n h.b0 h.so u2 hk g0x0 wax0 wax2 o k0 s m1 f0;obtain d0|d0:=h.byR74 0;exact q2 Afy 1 m vr d0;exact q14 Aqf 23 J d m n h.b0 h.so u2 hk g0x0 wax0 wax2 k0 s m1 d0
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   obtain o|o:=nu2
   ·rcases nu with j|j;exact q17 Aqz 0 J m n u3 u1 h.b0 h.so ut av cm hs hL lmu2 g0x0 y2 y o j;exact q17 Aqz 1 J m n u1 h.b0 h.so un ut av ue cm hs lmu2 g0x0 y2 y o j
   ·rcases nu with j|j
    ·exact q17 Aqz 2 J m n u3 u1 h.b0 h.so re ut av cm hs lmu g0x0 y2 y o j
    ·rcases h.bucket hg with l|⟨l,x⟩|⟨l,x⟩|⟨l,x⟩
     ·exact q1 Afw 2 g0x0 l
     ·rcases h.vCases with s|⟨s,r0,s0,b1,g1,m1⟩
      ·rcases uca nuq2 with f0|⟨f0,n0⟩;exact q16 Aqr 4 J m n h.b0 h.so um ut hs lmu2 g0x0 y2 y o j x s f0;exact q16 Aqr 5 J m n h.b0 h.so un ut ue hs g0x0 y2 y j x s f0 n0
      ·have vr:=hv s
       rcases uca nuq2 with f0|⟨f0,n0⟩;exact q16 Aqr 6 J m n h.b0 h.so u2 hs lmu2 g0x0 y2 y o j x s m1 f0;exact q16 Aqr 7 J m n h.b0 h.so u2 hk g0x0 y2 y j x s m1 vr f0 n0
     ·exact q16 Aqr 8 J m n h.b0 h.so re ut ue hs rv lmu2 y2 y o j l x
     ·exact q16 Aqr 9 J m n h.b0 h.so re ut ue hs rv lmu2 y2 y o j l x
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 high cost restY mainY pw85
  norm_num[ubJ] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have m:=h.q.he.2
  have n:=high.eq
  have t:=h.q.hL
  have x:=h.q.hc
  have u0:=h.q.hi
  have u3:=h.q.hv.1
  have u4:=h.q.hv.2
  have u5:=h.q.ha
  have u6:=h.pay.pole.1
  have u8:=high.w2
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
   ·exact q8 AfK 2 u3 u4 u5 h.b0 h.so hg hw n wax0
   ·exact q8 AfK 3 u3 u4 u5 h.b0 h.so hg hw n wax0
   ·obtain ⟨o,d,c0⟩:=mixCell
    exact q15 Aqj 30 J x m u3 h.b0 h.so ut av hg ie la n wax0 wax1 wax2 c0
   ·obtain ⟨o,d⟩:=mixCell
    obtain j|j:=h.byR74 6;exact q9 AfO 4 m u3 u4 u5 h.b0 h.so hg n wax0 j;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;exact q15 Aqj 31 J x t m u3 h.b0 h.so u6 hg la n wax0 wax1 d j l;exact q15 Aql 0 J x t m u0 u3 h.b0 h.so um hg n wax0 wax1 d g0 k0
   ·obtain ⟨o,d,c0,w0⟩:=mixCell
    exact q15 Aql 1 J x m u3 h.b0 h.so ut av hg ie la n wax0 wax1 wax3 w0
   ·obtain ⟨o,d,c0⟩:=mixCell
    obtain j|j:=step53 r 10;exact q8 AfK 24 u3 u4 u5 h.b0 h.so hg n wax0 j;rcases h.uCases with l|⟨l,g0,k0,l0,z0⟩;obtain s|s:=step53 w 21;obtain f0|f0:=step53 i 0;obtain d0|d0:=h.byR74 5;exact q9 AfO 14 m u3 u5 h.b0 hg la n wax0 f0 d0;rcases h.vCases with e0|⟨e0,h1,d1,p1,k1,v1⟩;exact q14 Aqf 24 J x t u0 u6 g0x0 wax0 wax2 c0 l s d0 e0;exact q15 Aql 2 J x t u0 u6 ie n g0x0 wax0 wax2 c0 l d0 e0 h1;exact q14 Aqf 25 J x t m u4 u6 g0x0 wax0 wax2 c0 j l s f0;rcases h.ueM high with ⟨f0,n0⟩|f0|⟨f0,n0,t0,x0⟩|⟨f0,n0,t0,x0⟩;exact q14 Aqf 26 J x t m u3 u4 h.b0 h.so g0x0 wax0 wax2 c0 l s f0;exact q8 AfM 8 u3 u4 h.b0 h.so n g0x0 wax0 s f0;obtain d0|d0:=h.byR74 5;exact q7 AfI 12 m u3 u4 hg n n0 t0 d0;exact q14 Aqf 27 J x t m u3 h.b0 h.so u6 g0x0 wax0 wax2 c0 l s d0;exact q15 Aql 3 J x t m u3 h.b0 h.so u6 hg n wax0 wax2 c0 l s t0;exact q15 Aql 4 J x t m u0 u3 h.b0 h.so um hg n wax0 wax2 c0 g0 k0
   ·obtain ⟨o,d,c0,_⟩:=mixCell
    rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;obtain s|s:=h.byT74 0;exact q15 Aql 5 J x m u0 av lm high.w5 g0x0 wax0 wax1 wax2 c0 j l s;exact q15 Aql 6 J x m u0 u5 av lm n g0x0 wax0 wax1 wax2 c0 j s;obtain s|s:=step53 k 13;exact q15 Aql 7 J x u5 ut lm n g0x0 wax0 wax1 wax2 c0 j l k0 s;exact q15 Aqh 2 J x m u0 u5 ut hg n wax0 wax1 wax2 c0 j l s;obtain s|s:=step53 k 13;exact q8 AfK 4 m lm n g0x0 wax0 j g0 s;exact q15 Aqh 2 J x m u0 u5 ut hg n wax0 wax1 wax2 c0 j l s;exact q15 Aqh 3 J x m u4 ut lm n g0x0 wax0 wax1 wax2 c0 j l g0;exact q15 Aqh 3 J x m u4 ut lm n g0x0 wax0 wax1 wax2 c0 j l g0;exact q15 Aql 8 J x m u0 u6 n u8 g0x0 wax0 wax1 wax2 c0 j p0 a1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨o,d⟩:=mixCell
     rcases h.vCases with j|⟨j,p0,y0,c1,f1,a1⟩;rcases h.ubv high with ⟨l,g0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0⟩|⟨l,g0,k0,l0,z0⟩|⟨l,g0,k0,l0,z0⟩;obtain s|s:=h.byT74 0;exact q15 Aql 9 J x t m u0 av lm high.w5 g0x0 wax0 y7 d j l s;exact q15 Aql 10 J x t m u0 u5 av lm n g0x0 wax0 y7 d j s;obtain s|s:=step53 k 17;exact q15 Aql 11 J x t u5 ut lm n g0x0 wax0 y7 d j l k0 s;exact q15 Aqh 4 J x t m u0 u5 ut hg n eq7 y7 d j l s;obtain s|s:=step53 k 17;exact q8 AfM 9 m lm n g0x0 wax0 j g0 s;exact q15 Aqh 4 J x t m u0 u5 ut hg n eq7 y7 d j l s;exact q15 Aqh 5 J x t m u4 ut lm n g0x0 wax0 y7 d j l g0;exact q15 Aqh 5 J x t m u4 ut lm n g0x0 wax0 y7 d j l g0;exact q15 Aql 12 J x t m u0 u6 n u8 g0x0 wax0 y7 d j p0 a1
    ·obtain ⟨o,d⟩:=mixCell
     exact q15 Aql 13 J x t m u0 ut uv av lm n u8 g0x0 wax1 ge8 d
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with o|⟨o,d,c0,w0,j1,n1⟩;rcases hb2 g0x0 with j|⟨j,p0⟩|j;exact q15 Aql 14 J t m u3 u4 h.b0 h.so ut av la n g0x0 g0x1 y y2 j;exact q15 Aql 15 J m u3 u4 h.b0 h.so ut av la n g0x0 g0x1 y y2 j p0;obtain l|l:=step53 r 21;exact q15 Aql 16 J t m u3 u5 ut av lm u8 g0x0 g0x1 y y2 j l;rcases h.uCases with s|⟨s,r0,s0,b1,g1⟩;obtain f0|f0:=h.byR74 10;exact q2 Afy 19 m l f0;exact q14 Aqf 28 J t m u0 u6 high.w5 g0x0 g0x1 y y2 o j s f0;exact q15 Aql 17 J t m u0 um lm high.w5 g0x0 g0x1 y y2 o j r0 s0;rcases hb2 g0x0 with j|⟨j,p0⟩|j;exact q15 Aql 18 J t m u0 h.b0 h.so u6 n g0x0 g0x1 y y2 o d n1 j;exact q15 Aql 19 J m u0 h.b0 h.so u6 n g0x0 g0x1 y y2 o d n1 j p0;exact q15 Aql 20 J t m u0 u6 n u8 g0x0 g0x1 y y2 o d n1 j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   rcases h.vCases with o|⟨o,d,c0,w0,j1,n1⟩;rcases hb3 g0x0 with j|⟨j,p0,y0⟩|j;exact q15 Aql 21 J t m u3 u4 h.b0 h.so ut av la n g0x0 g0x1 y y2 j;exact q15 Aql 22 J m h.b0 ut av lm la n g0x0 g0x1 y y2 o j p0;exact q15 Aql 23 J t m u0 u5 ut av lm n g0x0 g0x1 y y2 o j;rcases hb3 g0x0 with j|⟨j,p0,y0⟩|j;exact q15 Aql 24 J t m u0 h.b0 h.so u6 n g0x0 g0x1 y y2 o d n1 j;exact q15 Aql 25 J m u0 u6 n u8 g0x0 g0x1 y y2 o d n1 j p0;exact q15 Aql 26 J t m u0 u6 n u8 g0x0 g0x1 y y2 o d n1 j
  ·have y:=rest (by clear J;omega)
   simp only[Mode53.spec,ubL,ubM] at y
   have y2:=restY (by clear J;omega)
   simp only[ubq,psiSpec] at y2
   exact q15 Aql 27 J t m u0 h.b0 h.so ut av lm la n u8 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.ube.ubf
end
