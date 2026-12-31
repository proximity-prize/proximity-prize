import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
private abbrev _2 {a b:Prop}(x:a)(y:b):=And.intro x y
private abbrev _q {a b c:Prop}(x:a)(y:b)(z:c):=And.intro x (And.intro y z)
private abbrev _8 {a b c d e f g h:Prop}(x1:a)(x2:b)(x3:c)(x4:d)(x5:e)(x6:f)(x7:g)(x8:h):=And.intro (And.intro (And.intro x1 x2) (And.intro x3 x4)) (And.intro (And.intro x5 x6) (And.intro x7 x8))
private abbrev _6 {a1 a2 a3 a4 a5 a6 a7 a8 b1 b2 b3 b4 b5 b6 b7 b8:Prop}(x1:a1)(x2:a2)(x3:a3)(x4:a4)(x5:a5)(x6:a6)(x7:a7)(x8:a8)(y1:b1)(y2:b2)(y3:b3)(y4:b4)(y5:b5)(y6:b6)(y7:b7)(y8:b8):=_2 (_8 x1 x2 x3 x4 x5 x6 x7 x8) (_8 y1 y2 y3 y4 y5 y6 y7 y8)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l{α:Type} := @RArray.leaf α
private abbrev b{α:Type} := @RArray.branch α
private abbrev q:=Formula.le (.num 0)
private abbrev o:=Formula.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=Gap74.Tree.s
private abbrev d:=Gap74.Tree.d
private theorem bk{c:Context}{g:Store}(i:Nat)(l:known c (follow g i false)->False)(r:known c (follow g i true)->False)(h:known c g):False :=
 (choose h i).elim l r
private abbrev _T{c:Context}{f:Formula}(h:Gap74RePair.tautAlt32 f=true:=by rfl):ubP.seen c f:=Gap74RePair.tautAlt32_sound h
open Gap74RePair.L
private abbrev _P{α:Type} := @Gap74RePair.b2 α
private abbrev _Q{α:Type} := @Gap74RePair.b4 α
private abbrev _B{α:Type} := @Gap74RePair.b8 α
private abbrev _W{α:Type} := @Gap74RePair.b16 α
private abbrev _d:=Gap74RePair.RTree.d
private abbrev _c:=Gap74RePair.RTree.c
private noncomputable def _gR:Nat:=0x3bb2a20ae1423200ff31b25a2b014c0b93b13772313b33b23413a83a73421630db2601820c030a3af3ae3833820bf0be30537f37e37d38b1da0da0a838a3890c01543b40c80c70c612d0563372770363850920fb1e60a40350040a03b939f39e0d120e0f11e709625b26b12635f0e90151a40b50b412c0d739b0b30a33ad10c2d81001413b00c23301633ab35b3b83b738f38e3390b61d80bd0220d60da0fd39631d10c2fe3090933873862593930f00fd12f35c24938038112136d0cf1080ce0000cd09d0cc1340cb1e40ad11d0aa00909a3780993230590bb0580d10392730371820a203802103a01e27c00d0020003b516a01e2100af0f535e35d0ab20c3aa3a90bc14a0da0d70f41ff1441ff1f63a516e27709c12b0b03a10220f43321870020ff1dc1de39210632118200012709b0d30020d30e20d305a0d938430c09e13d0ac0de0ba37c1ae1ad1760e91aa1a90210dd10d37437137005716d2a616d31f31e0000e331738819a2a63a312c37637510c22a3ad0ca2d00c90230980a909733401001f0211dd0203ba0b13a62040b83a21440d60da0e833518813e2720d70d50bd1830b20ff0f00fe39539439131d1280d327213e0ea0de14413211c0f62930a63310a211501f0f41441100c12980b115937b39009f0050c43a40b70c500d39d00d0ed1310dd12a0e20f23983970d10fa1c612037a3791b81b70b20f81a43730951701240c30d110200f00d18211b1871633ac0a10d30a701e0942250551940d433c18a03338d37311f10c16e37205402000225e0003a227214011b1091860083a12d90a539c2720f52920f51170de37b0f10e23a00b00f521310e03439a3993b61100d11d903325f12f1cc38c0bd
private noncomputable def _gT:Nat:=0xde1412304c9542c126140920a84b85c3744c1a4170d30b06a05491828126150920b12a85c31c321b62909a0f8700cc5846a1c63a0d71d845028378562d03d0e62004b0709583612a180940c849868940461301c1611607190431c701322111a1184804c3342c29c100d40c08d8ec24028128170930c04906493c3a1ba3309c148718bc388601bc3909f160700ac95c36114090950c84a068264381ac190df1586c0b03643a1a8200c70384b044904261a20b14d0c84b0489042a1321e0d9078688303582c1a8130950b84407837c4e140270c40f1270742683c22e2a09e130440903744a13c230d00906604c2445c2322b0df1684f8b4200441b01c0961004c8b028c7212e3c0840584101043c881c2360c71386e91427c9a19228159108429402149a232200d9289080a4264a21122109c160420cc41408186032572486c0742907214c3f0801e86b0a8310621b82d0910a8c392434c361a6230d40d0440f82806211a4b081188441283180c290080a22704d900324141b63e0890484d8f8220441b22215a120700fc204421101224e190600bc2205c12a351631c8611044442a1881208f1984f8a82605a412290e1188520bc21842110140ce0b0a783c21820114080850b04904c55c661120a0c21984b87035036122120880886085c2805413c360c70108385433c2a21a0a08c10867830308241061b0c70c04805c41c3219e170950d84686c204481061d0c41588b02c4143828e190c41404b06c3681819a151010404389823c322902509a108a08a8334561821e10c128660a83145629608087020808a8258522ac0c0991284609c3441c19e0f0c20b861874304541a4010970104a82c5102c18a1d14b030650903544e18a280c30d0650a4340301142414c1390086423c2c21a180951104608c4304618a210d01186903c25c021ae0c0c5138658a83044a29a1a09a0e1088089440610e0b109070660a4434361302308e0188a8285102e18c1c08c120468702104e402180d00c86c8402544c10c0524d1506e8a42342e222110cc0906004022c5610c2a0d20b06a050300261281308e0b84c8bc234521a22e0940a0668603085e1b64509b2308009c36c581922008d288650302082428c0b210138828a03849a1204d15b130700d02281611c131450286705c53c264a028085128a00a030854288070d50c84f0bc268561503e0c30684b8742088221e110840488c0ec45c68100300850f8620445182e1404009a1f8500b427c5e1403f0801604005033c2c210082550d0678d446c4c1103d2460b86907434c322b4320a1190468cc2205e2c82e0840186905431028220100800806683c3402c108080db138620943543429a170c71008507841c2e182240d50306d058314461a0250d20804c0044341a1361e0cb1308508c31c0a4021a0d61486c8903304e19c020d60e08205c26836290220c20a0828648042e19026095138678342204c21a0c10a108678602500812c130900d06409c3082a1061e0800904c87c31c481b0221601304f8a02603c2321f0c70d88e0b02004a10c1b0cd0c9268a0534181b02a0c4068418203001e2b21d0e92604080c320661161111f21860108310641120c09b17040100468881221409a12927908824701382f09b168469102889e2b4420e12804e8a82146c1002a0a7200b10dc28064138281871d8ab8c828c8210e392561d86e0a82745222e310970f8700b8254661a41a0c00b86789426c7a1422e0d8128a28103207a1882114f0904b0a820c1813a280da1192d08c46c6a234330a3180400e034c6e11c0f0931b88f0d4514061b62409c1288e89834422180120c00c8af0a033042196230c50d84d0643603e126020db0786d0745300c2aa0909810042814204441b20e0c00e06088832c4a298070900c84004c2500a2081a0861006e04836c4411626085040438249043221a0b0860e885884214381200e081128458a84040c1a6041050d06d844368401881d0cd0a04803c320501102715a1506d88c34c2a1801a0d70d0ab8a02185029c0f0d91784586c4482c142500d01b06e8bc33496242340860406113c48c701080a08e1984301c3180a1002808b118670203103410e062410c0a501c3103e19c0a0c60f06d044430442aa0a0870504c088428401b0200c1148678383003e482170de1206e09c230181001d0a9260880a832c901be360c70486d900300281b63d088108500c05100c284030da110428845200c128030900684b8502340c1201c0c510045894334261b20a0d1068638102205010a0614d210620109404c1840511a2088291021884198100ca1d0470e837862290071460c0478709183021a0e14c0484201c364461b0210db0806d07c31c06210122410b06287842c1621c0d0c20584e0b839c7c1ca410da1208f92430404180020d51b0610103007019e1e0c00c04182c2603a11a240c00f06207024804198230c70406609024c061b62b0ca05091124320941c02f08d0806d8cc2186412c181420106301020022292000c2238400dc3889c1860b0d70f04009c30868210100d91604183823c901be300c70e0710f04301e1840e0c70f8658302000418e1a0900804381c324121960f0c20786706c3281a184370a21e0460d0308061bc360d70f8420103004221a110cc0686f9105100a210130d81a06583842022184110d50e04301831c44108050d61104000c2304019c090e22786787c234602b82515b138490043040218000
private noncomputable def _zL:RArray Nat:=(b 32 (b 16 (_W 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0) (_W 16 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0)) (b 48 (_W 32 0 0 0 0x1bacc328547df45cfa14b1fde4b1b2c5c5cb171c914e22834a 0 0 0x2a9c6d92f5c16106 0 0 0 0 0xb851a16491a8c693153e75244c19246 0x13965c4649300c55ff2491f1b6c17246 0 0 0) (b 56 (_B 48 0 0 0x6daaa7116fc17106 0x204b872e0c8db154c25146 0x125aa45f31b9c14106 0x66721fc87b21dc26106 0xb7ffb4b7b156c18106 0) (_P 56 0xb0bb6408086 0))))
private abbrev _e0:=(v 0)
private abbrev _e1:=(m (-1) (v 0))
private abbrev _e2:=(m (-1) (v 8))
private abbrev _e3:=(m (-1) (v 6))
private abbrev _e4:=(v 4)
private abbrev _e5:=(m (-1) (v 2))
private abbrev _e6:=(v 27)
private abbrev _e7:=(m (-1) (v 5))
private abbrev _e8:=(m (-1) (v 4))
private abbrev _e13:=(m (-1) (v 21))
private abbrev _e14:=(m (-1) (v 13))
private abbrev _e17:=(m (-1) (v 1))
private abbrev _e19:=(m (-1) (v 32))
private abbrev _e20:=(m (-1) (v 11))
private abbrev _e21:=(m (-1) (v 31))
private abbrev _e25:=(m 2 (v 6))
private abbrev _e27:=(m (-1) (v 22))
private abbrev _e28:=(m (-1) (v 23))
private abbrev _e29:=(m (-1) (v 30))
private abbrev _e30:=(m (-1) (v 27))
private abbrev _e32:=(m (-1) (v 9))
private abbrev _e33:=(m 2 (v 13))
private abbrev _e35:=(m (-1) (v 20))
private abbrev _e36:=(m (-1) (v 25))
private abbrev _e39:=(m (-1) (v 28))
private abbrev _e41:=(m (-2) (v 26))
private abbrev _e44:=(m (-2) (v 2))
private abbrev _e45:=(m (-1) (v 12))
private abbrev _e46:=(m (-1) (v 15))
private abbrev _e48:=(m (-1) (v 19))
private abbrev _e51:=(m (-1) (v 24))
private abbrev _e53:=(m (-1) (v 29))
private abbrev _e54:=(m (-2) (v 5))
private abbrev _e55:=(m (-1) (v 16))
private abbrev _e58:=(m (-1) (v 10))
private abbrev _e59:=(m (-1) (v 14))
private abbrev _e65:=(m (-1) (v 35))
private abbrev _e66:=(m (-1) (v 33))
private abbrev _e67:=(m (-3) (v 7))
private abbrev _e68:=(m (-2) (v 27))
private abbrev _e69:=(m (-2) (v 23))
private abbrev _e70:=(m (-1) (v 26))
private abbrev _e71:=(m (-1) (v 3))
private abbrev _e73:=(m (-1) (v 17))
private abbrev _e77:=(m (-1) (v 34))
private abbrev _f1:=(q (a (a (a _e1 _e17) (m 2 (v 2))) (v 3)))
private abbrev _f2:=(q (a (a (v 2) _e8) (m 2 (v 5))))
private abbrev _f4:=(q (a (m 2 (v 4)) _e3))
private abbrev _f5:=(q (a _e3 (m 2 (v 8))))
private abbrev _f6:=(q (a (k 1) _e71))
private abbrev _f8:=(q (a (v 7) (m (-2) (v 8))))
private abbrev _f13:=(o (q (a (a _e0 _e8) (v 8))) (q (a (a (a _e1 _e4) _e2) _e55)))
private abbrev _f14:=(q (a (a (k 1) (v 16)) (m (-2) (v 17))))
private abbrev _f15:=(q (a (m (-1) (v 18)) (v 19)))
private abbrev _f16:=(q (a (a (k 1) (v 18)) (m 4 (v 21))))
private abbrev _f17:=(o (q (a (a (k (-1)) _e8) _e25)) (q _e58))
private abbrev _f18:=(o (q (a _e4 (m (-2) (v 6)))) (q (a (a _e8 _e25) _e58)))
private abbrev _f21:=(q (a (a (v 2) _e20) (m (-2) (v 13))))
private abbrev _f22:=(q (a (a (v 13) _e59) (m 2 (v 15))))
private abbrev _f24:=(q (a (a (a _e0 (v 1)) _e44) _e71))
private abbrev _f26:=(o (q (a (a (a (k (-1)) _e1) _e4) _e2)) (q _e55))
private abbrev _f29:=(q (a (a (k 2) (v 7)) (m (-2) (v 8))))
private abbrev _f31:=(q (a (a (v 2) _e32) (m (-2) (v 11))))
private abbrev _f32:=(q (a (a (v 11) _e45) _e33))
private abbrev _f33:=(o (q (a (a _e4 _e3) _e2)) (q (a (a (a (a (k (-1)) _e1) _e4) _e3) (m (-2) (v 14)))))
private abbrev _f34:=(o (q (a _e2 (v 15))) (q (a (a _e8 (v 6)) (v 15))))
private abbrev _f35:=(q (a (a (a (k 1) _e0) (m 2 (v 14))) _e46))
private abbrev _f36:=(q (a (a (a (a (a _e0 _e5) _e7) (v 12)) (v 14)) (v 17)))
private abbrev _f37:=(o (q (a (a (k 3) (m 4 (v 6))) _e35)) (q (a (a (a (a (k 2) _e0) _e17) _e25) _e35)))
private abbrev _f38:=(o (q (a (a (k 3) _e0) _e48)) (q (a _e48 (v 20))))
private abbrev _uR:=Gap74RePair.uciRePair _gR _gT 208 _zL
theorem uBcL{zF zH zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zth zv zy zyy zzd:ℤ}(st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r9:(zm>=0))
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r13:(zy>=0))
 (r17:(zzd>=0))
 (r18:bZPj zo zd zF)
 (r23:bZCT zpi za zi zm ze zh)
 (r28:(zg>=0))
 (r30:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r37:bZMG zT zk zi)
 (r38:bZLd zpi ze zR)
 (r44:bZGH zX zk zH za zR)
 (r45:bZGE zY zo zg zl za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r56:(zy=zF))
 (r60:(zyy=zzd))
 (r68:(((((zX+(2*zR))-(zX%2))-zY)-(2*zR))<=zv))
 (r69:((-(((zY-(zg-zyy))+(2*zR))%2))<=zv))
 :0<=(((((((0+(1*zk))+((-1)*zl))+((-2)*zd))+(1*zo))+((-1)*(za%2)))+(5*zi))+(1*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact _uR (jYL zF zR zT zU zX zY zZz za zd zdq0 zdq6 zdq7 zdq8 zg zh zk zl zm zmx1 zmx2 zmx3 zo zpi zth zv zy zyy zzd) (b 21 (b 10 (b 5 (b 2 jVZ6 (b 3 (l jVhy) (b 4 (l (o jVh0 (q jVh1))) (l jVQk)))) jVrZ) (b 15 (b 12 (b 11 (l (q jVh2)) jVQl) (b 13 jVQm (b 14 jVB2 jVQn))) (b 18 (b 16 jVQo (b 17 jVBv jVCR)) (b 19 jVQp (b 20 jVQq jVCA))))) (b 32 (b 26 (b 23 (b 22 (l jViM) (l (q (a jVFG jVBY)))) (b 24 jVOn (b 25 jVOo jVQr))) (b 29 (b 27 jVaO (b 28 jVQs jVQt)) (b 30 jVJQ (b 31 (l jVQN) jVL3)))) (b 37 (b 34 (b 33 jVL4 jVaP) (b 35 jVaQ (b 36 (l (q (a jVra jVp))) (l (o (q jVaM) (q jVaN)))))) (b 40 (b 38 jVL5 (b 39 (l (o (q (a (a jVaM jVx) jV9)) (q (a (a jVaN jVW) jVv)))) (l jVrb))) (b 41 (l (o (q jVTt) (q (a jVF6 jVA)))) (b 42 (l (o (q (a (a (a (a (a jVDq (v 4)) jVD) (v 7)) jVN) (v 1))) (q (a (a (a (a (a (v 9) jVY) jVB) jVF) jVI) jVe)))) jVCb)))))) (_c 0xdab3d19248a319ac5b319fc89f2c1c9149436da29fe6236ed3388b7e44dfa258195fe57d95ee45183470c337e6338db22df8a6e579c9233595de0d14301aa280480a4db7692bac53f583695cfe8f9257195be43984660d24cc2388d1e3a8d0656de63ea8b77b4a6a4888c1a49db471da468f1d46832b5d626a4888a18060d1f248a7eb05d1d453bda45b74d4222860202524914fd60ba33d8b6e33b8d1730fa2569ed25618d0e288810c9c50a81b4acf221fd1220c89f16ccacb2b1c88f08ca183c6da29fe63b4c9238ce22df91369a84450c2924917467316dd60b663a8d0655f957629b8cfe889c1230a9245d19ec5b719dd66ca44b9127e6fa255b8cfe5599228644e4878e38060cf63398cee29d9127e6955fe49556447911648a0072ca021248cd63378ce644590fe43d90ee1310307419be491c4887220c5372a9c5b3043628681220e0f006a8a0120012d92a8c53321cca9f198c231861393095376c952e05883098) (_6 (_2 om5 om22) (_q om137 om138 om139) (_2 om0 om459) (_q om0 r5 (om27 r6)) (_2 (om32 r7) (om7 r7)) (_q (om4 r8) r9 (om34 r11)) (_q (om49 r12) r13 r17) (_q (om9 r18) (om141 r23) r28) (_2 (om61 r37) (om220 r38)) (_q (_L3 r44) (_L5 r44) (om25 r45)) (_q (om26 r45) (om21 r46) (om19 r47)) (_q (om53 r48) (om29 r49) (om13 r56)) (_2 (om11 r60) (om460 r68)) (_q (om461 r69) (show 0<=-1+(-1)*zk+zl+2*zd+(-1)*zo+za+(-2)*zdq8+(-1)*zv by clear*-no;omega) om338) (_q om8 om458 _T) (_q om384 _T _T)) (by decide+kernel)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact _uR (jYL zF zR zT zU zX zY zZz za zd zdq0 zdq6 zdq7 zdq8 zg zh zk zl zm zmx1 zmx2 zmx3 zo zpi zth zv zy zyy zzd) (b 21 (b 10 (b 5 (efF jVQi jVBo (l jVhx) (l jVZ7) (l jVQk)) jVrZ) (b 15 (b 12 (b 11 jVQl jVQm) (b 13 jVB2 (b 14 jVQn jVQo))) (b 18 (b 16 jVBv (b 17 jVCR jVQp)) (b 19 jVQq (b 20 jVCA (l jViM)))))) (b 32 (b 26 (b 23 (b 22 jVTl jVOn) (b 24 jVOo (b 25 jVQr jVaO))) (b 29 (b 27 jVQs (b 28 jVQt jVJQ)) (b 30 (l jVQN) (b 31 jVL3 jVL4)))) (b 37 (b 34 (b 33 jVaP jVaQ) (b 35 (l (q (a jVra jVp))) (b 36 jVDM jVFT))) (b 40 (b 38 (l (o (q (a (a jVDn jVN) jV9)) (q (a (a jVG jVI) jVv)))) (b 39 (l (o (q jVCp) (q (v 8)))) (l (o (q (a jVaJ jVx)) (q (a jVaI jVW)))))) (b 41 (l jVrb) (b 42 (l (o (q (a (a (a jVIq jVD) jVo) (v 1))) (q (a (a (a jVY jVB) jVM) jVe)))) (l (o (q (a (a jVEX jVN) jVe)) (q (a (a jVB jVI) (v 1))))))))))) (_c 0x2e14685dd46a31a4c54f9d4b57064918b53151fb116730e625a796964558a879ace3e6dcb8a81e34a985576229f751a4e71f345d31a8f3522ec5c344440878d284c0a8dd6616a779f55b0923338f234d8baec89450b16525bb2b62d1c49199c791a6c5d7644a48c03008d0e096ef3b88a762a89259ffc24618f308a391294525a2a3ee259d8a762a919634b8d3e2e1966e4638d364618f2c894193ca0e004371dd6d922be61150da9df685f34b33064b184e6eb30ca151f7ddc45cfa148bf172fcd22ecb2f2cae25c50103a1d38e0e80648a4b648b714cfe12c9c537088618506eb2bddf67b0a97308ba63438218246128591ce20e043011b388d2e2e1db245b962629b84438c2800c9149d88b322be61150f350786184e25bd88a7984b0f150f351a1c51083c4142603809001007088c) (_6 (_2 om5 om41) (_q om22 om75 om76) (_2 om0 om459) (_q om0 r5 (om27 r6)) (_2 (om7 r7) (om4 r8)) (_q r9 (om34 r11) (om49 r12)) (_q r13 r17 (om9 r18)) (_q (om78 r23) r28 (om61 r37)) (_2 (om64 r38) (_L3 r44)) (_q (_L5 r44) (om25 r45) (om26 r45)) (_q (om21 r46) (om19 r47) (om53 r48)) (_q (om29 r49) (om13 r56) (om11 r60)) (_2 (om460 r68) (om461 r69)) (_q (show 0<=-1+(-1)*zk+zl+2*zd+(-1)*zo+za+(-2)*zdq8+(-1)*zv by clear*-no;omega) om6 om6) (_q _T om8 _T) (_q _T om689 _T)) (by decide+kernel)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let zmx3:ℤ:=(max (za+3*0) (zmx2))
  let zmx4:ℤ:=(if 0<zg then 1 else 0)
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact _uR (jYJ zF zR zT zU zX zY zZz za zd zdq0 zdq6 zdq7 zdq8 zg zh zk zl zm zmx1 zmx2 zmx3 zmx4 zo zpi zth zv zy zyy zzd) (eft jVQi jVh4 (l jVhz) (l jVZ7) (l (q (a jVS jVF))) (l jVQk) (l (o jVJx jVLd)) jVTs (l (q (a (a (a (a jVG4 jVL) jVm) jVBs) jVAH))) jVOm jVCJ (l (q jVh5)) (l (q jVh6)) (l jVh7) jVB2 jVQn jVQo jVCT jVC4 (l (q jVh8)) jVOp jVCA (l (q (a jVV jVx))) (l jViM) (l jViA) (l (q (a jVrM jVBY))) (l (q (a jVrN jVCO))) (l (q jViB)) (l (q (a (a (a (a (a jVAv jVO) jVAT) jVr) jVAh) jVCO))) (l jViC) (l jVrP) jVJQ (l jVQN) jVTo jVQS (l (q (a (a jVAA (v 5)) jVv))) (l (q (a (a (a (a (a (v 5) jVk) jVX) jVBR) jVAD) jVv))) (l (q (a (a (a (a (a (a jVFp jVc) jVAE) jVb) (v 7)) jVAP) jV9))) (l (o (q (a (a (a jVZ0 jVJ) jVY) jVF)) (q (a (a (a (a jVAc (v 1)) jVG) (v 4)) (v 7))))) jVIa jVL9 (l (o (q (a (a jVaM jVb) jVs)) (q (a (a jVaN jVO) jVV)))) (l (o (q (a (a (a jVGU (v 7)) jVN) jVBs)) (q (a (a (a jVS jVF) jVI) jVBR)))) (l (o (q (a (a (a (a (a (k 1) (v 5)) jVk) jVY) jVM) jVA)) (q (a (a (a (a (a jVAc jVE) jVL) (v 4)) jVo) (v 8))))) (l (o (q (a (a (a (a (a (a jVaR jVD) jVo) jVb) (v 8)) (v 7)) jVN)) (q (a (a (a (a (a (a jVJa jVB) jVM) jVO) jVA) jVF) jVI))))) (_c 0x243c90ba94e7d240d22483920647f91f647b83860d24921e72dd242ea5a44bcf238c1b246033456004214e7d240d22483920647f91f647b83850d248aae2f1dba42b2bea8d8ff68ab62f78d862f591de5e5d225e38d7e479fcac8949122850aae705db1aeea51adf651b1c55b17bfe92f0feda445df153c553f94912a4300c155ce0bb635dd4a35b91cff68ab62f78d862f591df488bbe2a78aa7f29225044891405249396e91246b977e2ab8bd62f18d4e3598d5e5dd976f52d23f284a88c2f385008d24dba4497662f38d7e5d791b647597565d3919ff69746365973f08b0114d21e40e0f82f1b2bea8d8ff697363618bd62add4a46fd22c8b01830a16006c8a8179c2804622649b7485179c6bf23ae912e5cb932e3c9160385941f0e11cff491c65c5d4a46fd2248b081858019a2b00d91500505e3176c6ab2ddc0c10614828089235e491aacb67cc765234cb63b74b73a96912dbc6a71acc6af177c5123220043891c03249155ce5ba2ed8d77528d6e5b58d57f48d4e3598d5e467d222effca889491024509c1300100c10a70b5ffa481a44b5b153c553f94112943080) (_6 (_2 om5 om22) (_q om88 om75 om103) (_q om76 om45 om0) (_q om459 om0 (om27 r6)) (_2 (om32 r7) (om7 r7)) (_q (om4 r8) r9 (om34 r11)) (_q (om49 r12) r13 r17) (_q (om9 r18) (om78 r23) r28) (_2 (om118 r30) (om61 r37)) (_q (om64 r38) (_L76 r44) (_L122 r44)) (_q (om25 r45) (om26 r45) (om21 r46)) (_q (om19 r47) (om53 r48) (om29 r49)) (_q (om13 r56) (om11 r60) (om460 r68)) (_q (om461 r69) (show 0<=-1+(-1)*zk+zl+2*zd+(-1)*zo+za+(-2)*zdq8+(-1)*zv by clear*-no;omega) _T) (_q om148 om8 om458) (_q _T _T _T)) (by decide+kernel)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx3:ℤ:=(max (za+3*1) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact _uR (jYL zF zR zT zU zX zY zZz za zd zdq0 zdq6 zdq7 zdq8 zg zh zk zl zm zmx1 zmx2 zmx3 zo zpi zth zv zy zyy zzd) (b 19 (b 9 (b 4 (b 2 jVZ6 (b 3 (l (q jVrY)) jViG)) (b 6 (b 5 jViH jVTs) (b 7 jViL (b 8 jVOm jVLh)))) (b 14 (b 11 (b 10 (l (q jVL8)) jVQl) (b 12 jVQm (b 13 jVB2 (l jViI)))) (b 16 (b 15 (l jViJ) jVBv) (b 17 jVCR (b 18 jVQp jVQq))))) (b 28 (b 23 (b 21 (b 20 jVCA (l (q (a jVZJ jVM)))) (b 22 jVTl jVOn)) (b 25 (b 24 jVOo jVQr) (b 26 jVaO (b 27 jVQs jVQt)))) (b 33 (b 30 (b 29 jVJQ (l jVQN)) (b 31 jVL3 (b 32 jVL4 jVaP))) (b 35 (b 34 jVaQ (l (q (a jVrc jVp)))) (b 36 jVDM (b 37 (l (o jVrd jVre)) (l jViN))))))) (_c 0x4caa5db88daf6ccc3b2b6a1449f849111632edc46d7147656d4296865f3918ff092222c6018056c9330caf7779df7d9152c51f548971b4c55174e85172c5337442086050ba274932bddde77df6454bcc76522adb122e36991a62e9d0a2e58a66a88410c24500c008056c9328547df454b987ddf6685173c5efde4be3171c5d74448031e50040e0250480132a976e236bdb2da85127e1244448d30fbbbcfb22a5aa14ec6d31545331a7cbdf150c6cfdf685f849110a1744af77d998552ea145cf6c4658d2e34f97b63678b8e2eb92243c60e0250480100384460132ba8522fcbd3171c913b846cf08881848074) (_6 (_2 om5 om22) (_2 om80 om62) (_2 om63 om0) (_q om459 om0 r5) (_2 (om50 r6) (om7 r7)) (_q (om4 r8) r9 (om59 r11)) (_2 (om90 r12) r13) (_q r17 (om9 r18) (om65 r23)) (_2 r28 (om112 r37)) (_2 (om64 r38) (_L3 r44)) (_2 (_L5 r44) (om25 r45)) (_q (om26 r45) (om21 r46) (om19 r47)) (_2 (om53 r48) (om29 r49)) (_q (om13 r56) (om11 r60) (om460 r68)) (_2 (om461 r69) (show 0<=-6+(-1)*zk+zl+2*zd+(-1)*zo+za+(-2)*zdq8+(-1)*zv by clear*-no;omega)) (_q om6 _T _T)) (by decide+kernel)
 ·let zdq0:ℤ:=((1+zm)/2)
  let zmx1:ℤ:=(max (0) (2*zm-zth))
  let zmx2:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let zmx3:ℤ:=(max (za+3*1) (zmx2))
  let zdq6:ℤ:=((zX)/2)
  let zdq7:ℤ:=((zY-zg+zyy+2*zR)/2)
  let zdq8:ℤ:=((za)/2)
  exact _uR (jYL zF zR zT zU zX zY zZz za zd zdq0 zdq6 zdq7 zdq8 zg zh zk zl zm zmx1 zmx2 zmx3 zo zpi zth zv zy zyy zzd) (b 18 (b 9 (b 4 (b 2 jVZ6 (b 3 jViG jViH)) (b 6 (b 5 jVTs jViL) (b 7 jVOm (b 8 jVLh (l (q jVL8)))))) (b 13 (b 11 (b 10 jVQl jVQm) (b 12 jVB2 (l jViI))) (b 15 (b 14 (l jViJ) jVBv) (b 16 jVCR (b 17 jVQp jVQq))))) (b 27 (b 22 (b 20 (b 19 (l (q (a jVZJ jVM))) jVTl) (b 21 jVOn jVOo)) (b 24 (b 23 jVQr jVaO) (b 25 jVQs (b 26 jVQt jVJQ)))) (b 31 (b 29 (b 28 (l jVQN) jVL3) (b 30 jVL4 jVaP)) (b 33 (b 32 jVaQ (l (q (a jVrc jVp)))) (b 34 jVDM (b 35 (l (o jVrd jVre)) (l jViN))))))) (_c 0x1a2058a4b387171c4c5f317ec703158e862238792463858e0e4880e1a70e2e389aca3818ac743111c3c9171c2c707244060c021259c38b8e262f98ac743111c3c9231c2c707244060c0324917ec55f1b8c6ff17dc6df1bec5ff594c0f158c6f7a0379e223778dd6e87c10b0a1548e9245fb157c6e31bfc5f71b7c6fb17ff311c0c5632fee8181637b8de7888dde375ea1f242ca1402249157c6e31bfc5f71b7c6fb17fc5fbf546f7a06038de7888dde3758a1f042c8940304600402c649157e724b888bee48d923e36d82a48c010340882ffc5f301c2184201a33b112fdcbf3246c6db2fbcbeb0808184406c) (_6 (_2 om5 om22) (_2 om62 om63) (_2 om0 om459) (_q om0 r5 (om50 r6)) (_2 (om7 r7) (om4 r8)) (_2 r9 (om59 r11)) (_2 (om90 r12) r13) (_q r17 (om9 r18) (om65 r23)) (_2 (om112 r37) (om64 r38)) (_2 (_L3 r44) (_L5 r44)) (_2 (om25 r45) (om26 r45)) (_q (om21 r46) (om19 r47) (om53 r48)) (_2 (om29 r49) (om13 r56)) (_2 (om11 r60) (om460 r68)) (_2 (om461 r69) (show 0<=-6+(-1)*zk+zl+2*zd+(-1)*zo+za+(-2)*zdq8+(-1)*zv by clear*-no;omega)) (_q om6 _T _T)) (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uhf
