import ProximityPrize.SubmissionBinaryLower.FlatContact70
import ProximityPrize.SubmissionBinaryLower.FlatSums70
import ProximityPrize.SubmissionBinaryLower.FlatArithmetic78
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
set_option Elab.async false
set_option linter.all false
section
open ProximityPrize.SubmissionBinaryLower
private def KH:=Int.Internal.Linear.Expr.add
private def AGA:=Int.Internal.Linear.Expr.num
private def AQq:=Int.Internal.Linear.Expr.var
private def OQ:=Int.Internal.Linear.Expr.mulL
private def Kr:=ugQ.Lh.le
private def Mu:=ugQ.Lh.alt
private def Kh:=@Lean.RArray.branch ugQ.Lh
private def Ly:=@Lean.RArray.leaf ugQ.Lh
private def Kt:=AGA 0
private def AN4:=AQq 0
private def BCt:=OQ 2 AN4
private def Arx:=AQq 1
private def AiZ:=KH BCt Arx
private def AUL:=AQq 2
private def BMT:=OQ 2 AUL
private def A1t:=Kh 1 (Ly (Kr Kt AiZ)) (Ly (Kr Kt BMT))
private def AuA:=AQq 5
private def AyL:=OQ 4 AuA
private def APl:=KH BMT AyL
private def AVD:=OQ (-2) AN4
private def AR9:=OQ (-1) Arx
private def Bh0:=KH AVD AR9
private def Aky:=OQ 4 AUL
private def A43:=KH Bh0 Aky
private def ATo:=AGA 2
private def BAA:=Kr Kt (KH A43 ATo)
private def AwF:=Kh 3 (Ly (Kr Kt APl)) (Ly BAA)
private def A4M:=AQq 8
private def AaT:=AQq 9
private def A1u:=AQq 10
private def BkM:=OQ (-1) A4M
private def BVK:=OQ (-1) A1u
private def AmL:=AGA 1
private def AJ2:=KH (KH BkM BVK) AmL
private def Aw5:=OQ (-1) AaT
private def B9n:=Kr Kt (KH A4M Aw5)
private def BCu:=OQ (-4) AN4
private def BpT:=OQ (-2) Arx
private def AZ2:=KH BCu BpT
private def AwG:=OQ 8 AUL
private def Axh:=KH AZ2 AwG
private def AuB:=AQq 3
private def Ae5:=OQ 4 AuB
private def AuC:=AQq 4
private def BXX:=OQ 4 AuC
private def Aqc:=KH (KH Axh Ae5) BXX
private def ASm:=OQ 2 A4M
private def AsR:=OQ (-4) A1u
private def BIu:=KH (OQ (-6) AN4) (OQ (-3) Arx)
private def BSO:=KH BIu (OQ 10 AUL)
private def BQw:=AQq 6
private def APU:=AQq 7
private def APm:=KH AiZ (OQ 4 APU)
private def BHL:=KH APm (OQ 8 A4M)
private def BVL:=KH (KH BHL Aw5) (OQ (-8) A1u)
private def BNh:=AQq 11
private def Aad:=OQ (-2) BNh
private def BLI:=KH (KH BCt ASm) Aad
private def BD1:=OQ 2 APU
private def BSP:=KH BD1 (OQ 4 A4M)
private def Bfv:=KH (KH BSP AsR) BNh
private def B5h:=Kr Kt (KH AR9 AmL)
private def AXJ:=KH (KH AVD Aky) (OQ 8 AuA)
private def Bfw:=KH A43 Ae5
private def Bfx:=OQ (-1) BNh
private def AmK:=Kr Kt Bfx
private def CXi:=OQ (-4) AUL
private def AwE:=KH AiZ CXi
private def ATc:=OQ (-4) AuB
private def BvS:=KH AwE ATc
private def A1v:=Kr Kt Aw5
private def C8B:=Kr Kt BkM
private def A5l:=KH BD1 BNh
private def BdS:=Kr Kt (KH A5l (AGA 3))
private def BNi:=Mu C8B (Mu AmK BdS)
private def BPN:=Kr Kt (KH BD1 (AGA 4))
private def Byd:=Kr Kt (KH A5l ATo)
private def A7V:=Mu A1v (Mu BPN Byd)
private def BPO:=Kr Kt AR9
private def AwH:=AGA (-1)
private def BIv:=KH AN4 AwH
private def BQx:=Kr Kt BIv
private def AUx:=Kr Kt (KH BD1 (AGA 3))
private def Apx:=OQ (-2) APU
private def BA4:=Kr Kt (KH Apx (AGA (-5)))
private def BPP:=OQ 2 AuB
private def Aw6:=OQ 8 AN4
private def BXY:=OQ 4 Arx
private def AtM:=KH Aw6 BXY
private def BNj:=OQ (-14) AUL
private def CNP:=KH AtM BNj
private def B9p:=OQ (-8) AuB
private def BAC:=KH CNP B9p
private def BAD:=OQ (-4) AuC
private def AKo:=OQ (-4) AuA
private def BLJ:=OQ 8 BQw
private def B1w:=OQ (-8) AN4
private def BSQ:=OQ (-4) Arx
private def AUV:=KH B1w BSQ
private def Cdj:=OQ 14 AUL
private def Aft:=KH AUV Cdj
private def CDZ:=OQ 8 AuB
private def Bye:=KH Aft CDZ
private def CXk:=Kr Kt (KH AKo BLJ)
private def CXl:=OQ (-8) BQw
private def BbO:=Kr Kt (KH AyL CXl)
private def Byf:=OQ (-1) AuB
private def BPQ:=AQq 12
private def BE1:=OQ 2 BPQ
private def CDa:=KH Byf BE1
private def B1x:=OQ (-1) AuC
private def BVM:=KH B1x BE1
private def Bfz:=Kr Kt (KH BVM AmL)
private def B1y:=OQ (-1) AuA
private def BVN:=KH B1y BE1
private def Aaz:=Kr Kt (KH BVN AmL)
private def CDb:=OQ (-2) AuB
private def A4N:=OQ (-3) AN4
private def APe:=KH A4N AR9
private def DGU:=KH APe (OQ 5 AUL)
private def DGV:=KH DGU (OQ 3 AuB)
private def BPR:=OQ 2 AuC
private def BGJ:=OQ (-2) BQw
private def CXj:=KH (KH DGV BPR) BGJ
private def Afs:=KH (OQ 3 AN4) Arx
private def CSG:=OQ (-5) AUL
private def Bm0:=KH Afs CSG
private def AWz:=KH Bm0 (OQ (-3) AuB)
private def BAB:=OQ (-2) AuC
private def Bfy:=KH (KH AWz BAB) (OQ 2 BQw)
private def B9o:=OQ (-1) BPQ
private def A2q:=KH AuA B9o
private def Bh2:=Kr Kt (KH A2q AwH)
private def CrA:=KH B1y BPQ
private def BkN:=Mu Bh2 (Kr Kt CrA)
private def Avk:=Kr Kt (KH Arx AwH)
private def Aeq:=Kr Kt (KH A1u AwH)
private def BPS:=Mu Aeq (Kr Kt BVK)
private def BB3:=OQ (-1) AN4
private def CDc:=KH BB3 AUL
private def BY8:=KH CDc AuB
private def Byh:=OQ (-1) AUL
private def ACf:=KH AN4 Byh
private def CSI:=KH ACf Byf
private def B5i:=KH (KH A43 BPP) BPR
private def CrB:=KH (KH AwE CDb) BAB
private def Cjx:=Kr Kt (KH A4M AwH)
private def B5j:=OQ (-2) AuA
private def CSJ:=KH AuC B5j
private def CrC:=Kr Kt (KH CSJ AwH)
private def CDd:=OQ 2 AuA
private def B1z:=KH B1x CDd
private def BkO:=Mu CrC (Kr Kt B1z)
private def Cdm:=KH B1y APU
private def B10:=KH Cdm BPQ
private def Byi:=OQ (-1) APU
private def CNR:=KH AuA Byi
private def BpU:=KH CNR B9o
private def BLK:=OQ (-2) BPQ
private def CDe:=Kr Kt (KH AUL AwH)
private def CHj:=Mu CDe (Kr Kt Byh)
private def CHk:=AGA (-2)
private def CDf:=KH AUL BE1
private def CzE:=Kr Kt (KH CDf AwH)
private def Bh3:=KH Byh BLK
private def A4O:=Mu CzE (Kr Kt Bh3)
private def BvT:=KH AUL CDd
private def Apy:=Kr Kt (KH BvT AwH)
private def B5k:=KH Byh B5j
private def CDg:=Mu Apy (Kr Kt B5k)
private def BdU:=KH AuA BLK
private def BY9:=Kr Kt (KH BdU AwH)
private def Cdn:=Mu (Kr Kt BVN) BY9
private def C8C:=KH APU ASm
private def CzF:=Kr Kt (KH C8C AwH)
private def Cdo:=OQ (-2) A4M
private def CNS:=KH Byi Cdo
private def CrD:=Mu CzF (Kr Kt CNS)
private def Cjy:=Kr Kt (KH Bh3 AwH)
private def CrE:=Mu (Kr Kt CDf) Cjy
private def BvU:=Kr Kt (KH AaT AwH)
private def Cjz:=Kr Kt (KH B1z AwH)
private def CNT:=Mu (Kr Kt CSJ) Cjz
private def BdV:=Kr Kt (KH CNS AwH)
private def CXm:=Mu (Kr Kt C8C) BdV
private def CSH:=Kr Kt (KH BQw AwH)
private def Bh1:=OQ (-1) BQw
private def Cdk:=Mu CSH (Kr Kt Bh1)
private def Cdl:=Kr Kt (KH CrA AwH)
private def CNQ:=Mu (Kr Kt A2q) Cdl
private def Cq9:=Kr Kt (KH BVN AwH)
private def BdT:=Mu Cq9 (Kr Kt BdU)
private def Byg:=Kr Kt (KH B9o AwH)
private def BSR:=Mu (Kr Kt BPQ) Byg
private def CzG:=Kr Kt (KH BpU AwH)
private def AON:=Mu (Kr Kt B10) CzG
private def Cj1:=Kr Kt (KH Bh1 AwH)
private def C8D:=Mu (Kr Kt BQw) Cj1
private def Cj2:=Kr Kt (KH CSJ CHk)
private def B9q:=Kr Kt (KH B1z AmL)
private def B5l:=Kr Kt (KH BvT CHk)
private def CzH:=Kr Kt (KH B5k AmL)
private def A8X:=KH (KH Axh CDZ) BXX
private def DGW:=OQ (-16) AuB
private def CSL:=KH CNP DGW
private def Bm1:=KH Aft (OQ 16 AuB)
private def CXo:=KH Bfw BPR
private def C8E:=KH BvS BAB
end
private def _sR (a k:Nat):Nat:=Nat.shiftRight a k
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def O5 (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def Qt (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def oU:=0x148281e16a40e31261a54ed38a5e089360b2c768d0ee68aeb3c9
private def kY:=0x218db9139d03cc88a6c044e5585
private def iZ:=0x66c4ed40f3b401951208718930d2a769ca2f9b07eb59f7859f10475589
private def oJ:=0x15d020481ca9c1cdbc68be6c1659048ed06358967ea91d579378d
private def rZ:=0xcac5349c5c032812487841c61260d293b47285f33058b38267c411cab1346840784d480e309306949da38cac5179cd003533058b383b9a2b9679358
private def jY:=0x530c31a079908408c6904953b4e297cd80162cb1da3bdf17f1716789
private def oK:=0x294255215d03cc84204634824a9da714bced26c1f5967c0b20167d24574d89
private def tY:=0x95465339752501941248f08718930d2a769ca2f9b05d27859f10475589
private def yG:=0x2078fc046904953b4e081805a955179da4d82cb3740fe0e67fcc6634b31a7192cd347e0205034ed006544a8be6c1f2967c825e6785f0
private def yH:=0x9486463975252c708120732701969ca2f9b05c541218d7a59faa475589
private def qY:=0xd8481e10231a41254f07f482f7cb3ea53360768058e0b3fb07fa924f37e6d20a0785a9038c4986953b4e297ad48164d81da342cfd213cb6260a0fdb08c88a702d481d29d03c61121b8584
private def zI:=0x2d481ca9c62440c02d4a9045a728be6c1658ed1b53e3859f5c15c7e35bd903ca702d481cc9c6365d4ed149a8be6c00b1659c167f3c2f89c4ea
private def _hc:=0x24cd0ad311109c20e309101802d4547346b251a2660f6558fbcc667ea85726e26378d
private def yF:=0x1e386c1577672714ec70af180947235dc314ec70b57a85ee16a
private def _he:=0x5aff5e4c6a44b56a03427a938e16f3b879adee68324c80e38595e770fa146d4045327b4314be0e3e4d9779dc3ff4d72b329c28b7b3b19a6658ca047494e3f3de88fd2602431de94ee9857650caa63857c95e770f0135911378979a059d51a9c70a5573ea248a54fce179fae2f3a43185557d00d461556f3f5c5c33c28a6a156149b97195e6b8651d8526a509cc29369642836a4198526c50b3c29339493462a9b22698d6885ca538f62c1479d8955e50cd4535469e4dca438e15c99853eedca62ca1c70bc33a9255a8f4c1c70ad1c3f1b6635896859d2038e15f95627531551291c2b96962b99c89a635a217290e385662484
private def _hf:=0x5242498eed8bb4601af4b8644481dbcf077201abdb3437d87
private def _hg:=0xd192c18a151440816254c73b6177561d18065e908901dbc7835c803575b442bec3a85c738084031a24a48a03464c12145810e01a040db0c0c666cc1ec7c48560c4083110844e02a3b91638b582492940f943da18eb18ae50ac4a85c738084033624a48a0448522c38b4c12108a50f3430d55b07d98d30531e42a0285c9131ced85da18065e95864224076f1e0d7200d5d6cd0afb0e2e583142a4948e76c2ed0c032f4ac3211203b78f06b9006aeb67057d872908160ca1539d8c1c420611310a20583285522681039d982ca5e30210d2485890ac1914641f3110844e02a3b91638b5824929297b667621fe494bcd16285c738089031a5280929304810e01a040db0c0c666cc1ec794bcd16285c73808903365280929448522c38b4c12108ad15b07598d307b1f4021100d122c8b0e2d228c52f3458a1730489290890b07b0f46583142a4948e76c2ed0c032f4ac3211203b78f06b9006aeb67057d8729346542e9134081cecc1651618108692428b8bc9134081020c06405e140c52f101244d60ca1539d9821017c68c48560c8a320f988842270151dc8b1c5ac1249494bdb33b10ff24a5e68b142e39c044818d2940494982408700d0206d8606333660f63ca5e68b142e39c044819b2940494a2429161c5a609084568ad83acc6983d8fa0108806891645871691462979a2c50b98244948448583d87a32c18a1524a473b6176860197a561908901dbc7835c803575b382bec3949a32516101244d42e73b304202f8d117179226810204180c80bc28180820583142a40812a639db0bba300cbd2b0c84480ede3c1ae401abad9e15f61c402111c04a3b202cd241458408448b22c003616838d4c103625ee10f719de823d3716826a7c322584898a5e18100002068c4552408ef085b1eb0650a9ceca5e30210d102203af200c348d62a09136848b085e546c30d4b062854825241073b6177460197a561908901dbc7835c803575b3c2bec3820a5e68b142e39c044818d1820494821c034081b58ccd989583d8f583142a4948e76c2ed0c032f4ac3211203b78f06b9006aeb67057d8729285c9131ced85da18065e95864224076f1e0d7200d5d6cd0afb0e2e2f084470128ec80b1021122c8b0d24145800d85a0e353040d398bb843dc377a08f4c42238094764058810891645868c8a2c006c2d071a98206acc5dc21ee53bd047a62e716826a7c3225868c8845000061a1089004489969023bc22cc216c9ac18a151cec2013464403207c5164074f20061923545400683040929431644f487ee2a661bf4d60c50a925239db0bb4300cbd2b0c84480ede3c1ae401abad9c15f61ca4f200c348d62a0408301b46503e51d488b0b6240d0c35214cb06285473b6177460197a561908901dbc7835c803575b382beca08c582008205830844e02a3b890900e458e2d68b304925281f286361645e67621fe68950b06285473b0c04f1b100d122c8b0e2d304880b1474dad9d7a481d86c1ef4c4a878d942e39c066c890a4587169824405884528e996b3a6920611a60f64d50b06084470128ec913202d4a01149122c8b0e2d3458c121430eab03998ab887b1ef1b244c8a034584521476630348f30631ea41b3458a171ce02240cd8929228112148b0e2d304850c108ad15b07598d307b1f4050b922639db0bb4300cbd2b0c84480ede3c1ae401abad9a15f61c5c42583142a4948e76c2ed0c032f4ac3211203b78f06b9006aeb67057d8729345942e738204180c448336386b0aa17244c73b6176860197a561908901dbc7835c803575b342bec38b80c2c
private def _hh:=0x5052548ee18ba4609af0b8444581d3d0077001bbdb3437f87
private def _hi:=0xf1b120481f147431a00361683838a05304891c0804ca40ae40c1ec5bc6cd162c18a151076302086112148b0e2d304891c30e700d8650ef84f1e750f64c6cf1b120481f147431a00361683838a05304891c0804ca40ae40c1ec5bc6d121108851d8804548f3a4b1b0122423668902188b87212200d9a48110894a1a2cb0650aa02863139a
private def _hj:=0x3c6d13041f28e8c6801b168707281582491c10099480be40c21ec5f8db45960ca1546b934ca3b30211412131e61862f6
private def _hk:=0x21c7c3160c50a904a317080628ec60e0341491e60de2c810301a245916140a288060e006c2d071a982448e104a1089c0f61c80632811b2045a18a384821d42400fe89020c062101942045a189045051ce1236c0f89281020603202ca0a14303070845122c8b000d85a0e352c18c09381ee9bd53c102060a2c1942a913204180d01621040270a20489a040810603202f0a2060a160c408081018384122809a1848e0c988916458006c2d071a9e0f60a62c40408180c80b282850c0c1c211448b22c003616838d4c10341efb0b10346522651040b112298b8403448b22c244c8040840311146800d85a0e351ca0a3b3048f0987b0e913402100c42252828bb08d610c694040b0650aa44c8106034058c1c42050168628158510244d02040830190178510102064c448b22c28148102410d0a1430307003616838d4c120804f07b0e202040c0618384222809018485a245916001b0b41c6a6081a0f60a62c40408180c80b08445013430a07448b22c003616838d4b063024e07b05348231e081138b426af8660a2c1940a913204180d01673828e800061a2367e48304e24d50c
namespace ProximityPrize.SubmissionBinaryLower.ubQ.uxW
--AG_BIN6_FASTPEEL73_V3_FILE
private abbrev NW {α:Type}:=@Lean.RArray.branch α
private abbrev WJ {α:Type}:=@Lean.RArray.leaf α
private abbrev LA:=Int.Internal.Linear.Expr.add
private abbrev _qs:=Int.Internal.Linear.Expr.sub
private abbrev vH:=Int.Internal.Linear.Expr.neg
private abbrev _qm:=Int.Internal.Linear.Expr.mulL
private abbrev Pk:=Int.Internal.Linear.Expr.num
private abbrev _qv:=Int.Internal.Linear.Expr.var
private abbrev Nq (q:ℤ) (i:Nat):Int.Internal.Linear.Expr:= .mulL q (.var i)
private abbrev _qd (i:Nat):Int.Internal.Linear.Expr:= .neg (.var i)
private abbrev Vk:=ProximityPrize.SubmissionBinaryLower.ugQ.Lh.alt
private abbrev _qp:=ProximityPrize.SubmissionBinaryLower.ugQ.Lh.both
private abbrev OW (e:Int.Internal.Linear.Expr):ProximityPrize.SubmissionBinaryLower.ugQ.Lh:= .le (.num 0) e
private abbrev TL (e:Int.Internal.Linear.Expr):Lean.RArray ProximityPrize.SubmissionBinaryLower.ugQ.Lh:= .leaf (.le (.num 0) e)
private abbrev MC5:=ProximityPrize.SubmissionBinaryLower.ugQ.Lh.le
private abbrev MC6:=ProximityPrize.SubmissionBinaryLower.ugQ.Lh.lt
private abbrev _q0:=_qv 0
private abbrev _q1:=_qv 1
private abbrev _q2:=_qv 2
private abbrev _q3:=_qv 3
private abbrev _q4:=_qv 4
private abbrev _q5:=_qv 5
private abbrev _q6:=_qv 6
private abbrev _q7:=_qv 7
private abbrev _q8:=_qv 8
private abbrev _q9:=_qv 9
private abbrev ANZ:=_qv 10
private abbrev ARF:=_qv 11
private abbrev AYH:=_qv 12
private abbrev ASB:=_qv 13
private abbrev AYn:=_qv 14
private abbrev AXq:=_qv 15
private abbrev AeA:=_qv 16
private abbrev Ae6:=_qv 17
private abbrev AY3:=_qv 18
private abbrev AkQ:=_qv 19
private abbrev AfZ:=_qv 20
private abbrev AmO:=_qv 21
private abbrev AtP:=_qv 22
private abbrev AvI:=_qv 23
private abbrev Ay3:=_qv 24
private abbrev A1w:=_qv 25
private abbrev QH:=_qd 0
private abbrev _r1:=_qd 1
private abbrev _r2:=_qd 2
private abbrev _r3:=_qd 3
private abbrev _r4:=_qd 4
private abbrev _r5:=_qd 5
private abbrev _r6:=_qd 6
private abbrev _r7:=_qd 7
private abbrev _r8:=_qd 8
private abbrev _r9:=_qd 9
private abbrev K2:=_qd 10
private abbrev K3:=_qd 11
private abbrev K8:=_qd 12
private abbrev K4:=_qd 13
private abbrev Kj:=_qd 14
private abbrev K5:=_qd 15
private abbrev K7:=_qd 16
private abbrev L9:=_qd 17
private abbrev K6:=_qd 18
private abbrev L7:=_qd 19
private abbrev K9:=_qd 20
private abbrev L5:=_qd 21
private abbrev N9:=_qd 22
private abbrev L8:=_qd 23
private abbrev LI:=_qd 24
private abbrev Lg:=_qd 25
open ucP
open Polynomial ubl ubY ucB
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
set_option maxHeartbeats 2300000
attribute [local irreducible] LY
set_option maxRecDepth 4900
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "I" => BinaryIRSProfile.Index
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
theorem M1n {D:Mt} (bn:D.gj 1≠0)
   (On:ABB (udN D)≠0)
   (od:Ou (ABB (udN D))=0)
   (x:L):0≤ord x (ext (ABB (udN D)))∧
    ord x (ext (KT (D.gj 2)))≤2*ord x (ext (ABB (udN D)))+2:=by
 have cn:=nz _ (mul_ne_zero D.ucc bn)
 have bn':udN D≠0:=div_ne_zero cn Mn
 --The A1h has only simple DQn. Differentiation can remove
 --one further copy of a zero of the leading coefficient.
 have ha:=ucj x (D.gj 2)
 have low:ord x (ext (KT (D.gj 2)))-1≤ord x (ext (udN D)):=by
  rw[udN,map_div₀,AOi x (AQs cn) (AQs Mn),
   map_mul,map_mul,Tp x (AQs (nz _ D.ucc)) (AQs (nz _ bn)),
   ucj,ucj]
  by_cases loc:∃ i,x=jK (BinaryIRSProfile.domain i)
  ·rw[ulo x loc];omega
  rw[usX x loc];omega
 have e:Ou (ext (udN D))=(ext (ABB (udN D)))^2:=by
  rw[uh8,←map_pow];rfl
 have up:=ugV x (AQs bn') (e.symm ▸ pow_ne_zero 2 (AQs On))
 rw[e,Vj x (AQs On)] at up
 have ev:=AqY x On od
 omega
set_option maxHeartbeats 830000
set_option maxRecDepth 650
private theorem M5 (a p r l:ℤ) (ha:0≤a) (ho:l=0∨l=1) (hp:-3*l≤p)
   (hf:2*max 0 (-(a+2*r))≤a-a%2+2*l):0≤r+p-(r+p)%2+4*l+a:=by omega

theorem O0x (d:Data) (D:Mt) (ON:∀x:L,Data.YC d x (uem D x) (oM D x))
    (kd:Ou d.k=0)
    {H:E} (norm:H/d.a=(KT LY)^3*d.R^4+(KT LY)^4*d.T^4)
    (hn:H≠0)
    (low:4*(Mb d.P+4*((D.n0+D.n1:ℕ):ℤ)+Mb d.a)+
        max (Mb H-Mb d.a-6291456) (7+4*Mb d.T)<0):
    Ou (d.R*d.T)=0:=by
 by_contra nt
 have n:Ou (d.R*d.P)≠0:=by
  rw[Data.P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,zero_mul,zero_add]
  exact mul_ne_zero d.kn nt
 let S:=support (ext (Ou (d.R*d.P))) ∪ support (ext d.a)
 have sd:=ujZ _ n S Finset.subset_union_left
 have sa:=ujZ _ d.an S Finset.subset_union_right
 have ol:=umP D S
 have row (x:L) (_:x∈S):
    0≤ord x (ext (Ou (d.R*d.P)))+4*oM D x+ord x (ext d.a):=by
  have up:=ugV x (AQs (mul_ne_zero d.rn d.pn)) (by rw[uh8];exact AQs n)
  rw[uh8,map_mul,Tp x (AQs d.rn) (AQs d.pn)] at up
  have h:=(ON x).fj
  have p:=(ON x).ht
  have ha:=(ON x).ha
  have u:=(ON x).lo
  exact (M5 _ _ _ _ ha u p h).trans (add_le_add_left (add_le_add_left up _) _)
 have sl:=Finset.sum_le_sum row
 simp only[Finset.sum_const_zero,Finset.sum_add_distrib,←Finset.mul_sum,sd,sa] at sl
 obtain ⟨l,g,lp,ls,_,de⟩:=G01
 have ln:KT l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let Q:=KT g
 let LC:=d.R+Q^2*d.T
 have dz:Ou (LC*d.P)=Ou (d.R*d.P):=by
  unfold LC
  rw[add_mul,show Q^2*d.T*d.P=d.k*(Q*d.T)^2 by unfold Data.P;ring,ufR,ugO d.k,kd,uhJ]
  ring
 have zn:LC≠0:=by intro h;rw[h,zero_mul,umm] at dz;exact n dz.symm
 have dg:=ujh (LC*d.P) (by rw[dz];exact n)
 rw[dz,uc8 zn d.pn] at dg
 let M:=KT LY
 have ds:Mb M=2097152:=by unfold M;rw[AAJ,udu];rfl
 have form:H/d.a=M^3*(d.R^4+M*d.T^4):=by rw[norm];unfold M;ring
 have wn:d.R^4+M*d.T^4≠0:=by intro e;exact div_ne_zero hn d.an (by rw[form,e,mul_zero])
 have dw:=congrArg Mb form
 have mn:M≠0:=Mn
 rw[ufz hn d.an,uc8 (pow_ne_zero 3 mn) wn,udA mn,ds] at dw
 have e:LC^4=(d.R^4+M*d.T^4)+KT l*d.T^4:=by
  have eq:M=KT l+Q^8:=by unfold M Q;rw[de,map_add,map_pow]
  unfold LC
  rw[show 4=(2:ℕ)^2 by decide,add_pow_char_pow _ _ 2,mul_pow,←pow_mul,eq]
  norm_num
  linear_combination -(KT l*d.T^4)*CharTwo.two_eq_zero (R:=E)
 have eq:=ukm (show (d.R^4+M*d.T^4)+KT l*d.T^4≠0 by rw[←e];exact pow_ne_zero _ zn)
 rw[←e,udA zn,uc8 ln (pow_ne_zero _ d.tn),udA d.tn,AAJ] at eq
 clear * - dw dg sl ol low eq ls
 omega


set_option maxHeartbeats 2700000
set_option maxRecDepth 4500
open uACv

def GSo (t a k T l ε:ℤ):=
 4*(k+T+4*l+a)+max (t+4*ε-a-2097156) (7+4*T)<0


namespace Data
variable (d:Data)
private theorem NL {b D:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2)
    (bn:b≠0) (eq:D^2=d.Q*d.o)
    (nd:Ou D≠0):
    4*Mb (Ou D)≤
    max (Mb b+2*Mb d.o) (7+4*Mb d.o):=by
 obtain ⟨low,high,lp,ls,_,de⟩:=G01
 have ln:KT low≠0:=nz _ (fun e=>by rw[e,natDegree_zero] at lp;omega)
 let m:=KT high
 let h:=D+m^2*d.o
 have hd:Ou h=Ou D:=by
  unfold h
  rw[ufR,ugO,uhJ,d.od,zero_mul,mul_zero,zero_add,add_zero]
 have hn:h≠0:=fun e=>nd (by rw[←hd,e,umm])
 have he:h^4=d.lam*b*d.o^2+KT low*d.o^4:=by
  unfold h
  rw[show 4=2*2 by rfl,pow_mul,add_pow_char _ _ 2,eq,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,
    bg,de,map_add,map_pow]
  unfold m
  linear_combination ((KT high)^8*d.o^4)*CharTwo.two_eq_zero (R:=E)
 have hh:=ukm (he ▸ pow_ne_zero 4 hn:d.lam*b*d.o^2+KT low*d.o^4≠0)
 rw[←he,udA hn,uc8 (mul_ne_zero d.ln bn) (pow_ne_zero _ d.onz),
    uc8 d.ln bn,udA d.onz,uc8 ln (pow_ne_zero _ d.onz),
    udA d.onz,d.ld,AAJ] at hh
 have db:=ujh h (by rwa[hd])
 rw[hd] at db
 clear * - db hh ls
 omega

theorem HT6 {g D c:E} (gl:g^2=d.lam)
    (qd:Ou d.Q=0) (gd:Ou g=0)
    (kd:Ou d.k=0) (fl:Ou (d.R*d.T)=0)
    (eq:D^2=d.Q*d.o) (cs:c^2=d.k):
    Ou (c*d.R)=Ou D*d.R^2+
      g*d.R^2*Ou (d.a*d.R)∧
    Ou (d.a*d.P)*d.R=Ou (d.a*d.R)*d.P:=by
 have ck:c=D*d.R+d.Q*d.T+g*d.a*d.R^2:=by
  apply F8v
  rw[cs,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,gl,eq]
  have key:=d.key
  rw[d.rel] at key
  linear_combination key+(d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 constructor
 ·rw[ck,show (D*d.R+d.Q*d.T+g*d.a*d.R^2)*d.R=
    D*d.R^2+d.Q*(d.R*d.T)+g*d.R^2*(d.a*d.R) by ring,
    ufR,ufR,ugO D,ugO d.Q,ugO (g*d.R^2),ugO g,uhJ,qd,gd,fl]
  ring
 have fr:Ou (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 rw[ugO] at fr
 rw[ugO,ugO d.a d.R]
 linear_combination d.a*fr-(d.a*d.P*Ou d.R)*CharTwo.two_eq_zero (R:=E)

theorem Ogl {b g:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2)
    (bn:b≠0) (gl:g^2=d.lam)
    (qd:Ou d.Q=0) (gd:Ou g=0)
    (kd:Ou d.k=0) (fl:Ou (d.R*d.T)=0)
    (np:Ou (d.a*d.P)≠0):
    4*(Mb (Ou (d.a*d.P))+Mb d.R-Mb d.P)≤
    max (max (Mb b+2*Mb d.o) (7+4*Mb d.o))
        (2*Mb d.k-4*Mb d.R):=by
 obtain ⟨D,hD⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 obtain ⟨first,second⟩:=d.HT6 gl qd gd kd fl hD.symm hc.symm
 have nr:Ou (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero np d.rn;rw[second,z,zero_mul]
 have dg:=congrArg Mb second
 rw[uc8 np d.rn,uc8 nr d.pn] at dg
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 have sg:=congrArg Mb gl
 rw[udA gn,d.ld] at sg
 have sc:=congrArg Mb hc
 rw[udA cn] at sc
 have ex:g*d.R^2*Ou (d.a*d.R)=Ou (c*d.R)+Ou D*d.R^2:=by
  rw[first,add_comm (Ou D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have ff:=mul_ne_zero (mul_ne_zero gn (pow_ne_zero 2 d.rn)) nr
 have sd:=congrArg Mb ex
 rw[uc8 (mul_ne_zero gn (pow_ne_zero _ d.rn)) nr,uc8 gn (pow_ne_zero _ d.rn),udA d.rn] at sd
 by_cases z:Ou D=0
 ·rw[z,zero_mul,add_zero] at sd ex
  have g1:=ujh _ (show Ou (c*d.R)≠0 by rw[←ex];exact ff)
  rw[uc8 cn d.rn] at g1
  clear * - g1 dg sg sc sd
  omega
 have g2:=d.NL bg bn hD.symm z
 by_cases y:Ou (c*d.R)=0
 ·rw[y,zero_add,uc8 z (pow_ne_zero _ d.rn),udA d.rn] at sd
  clear * - g2 dg sg sc sd
  omega
 have g1:=ujh _ y
 rw[uc8 cn d.rn] at g1
 have bnd:=ukm (show Ou (c*d.R)+Ou D*d.R^2≠0 by rw[←ex];exact ff)
 rw[uc8 z (pow_ne_zero _ d.rn),udA d.rn] at bnd
 clear * - g2 dg sg sc sd g1 bnd
 omega
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


set_option maxHeartbeats 3000000
namespace Data
def C59 (a k p v r i l j:ℤ):Prop:=
 let f:=max 0 (-(a+2*r))
 0≤a∧ -3*l≤p∧ -2*l≤k∧k%2=0∧v%2=0∧
 (l=0∨l=1)∧(i=0∨i=1)∧i≤l∧
 (j=0∨j=1)∧(l=0∨j=0)∧4*j-3*l≤p∧
 i+8*j≤2*v+8*l+a∧2*f≤a-a%2+2*l∧4*j-4*l≤v+f∧
 (i=1→a=1→v= -4→0≤r)∧
 (i=1→v< -4→ -2≤v+f)∧2*f≤k+4∧(a+p)%2=0∧(p+r)%2=0

theorem O2B {a k p v r i l j w g c:ℤ}
    (h:C59 a k p v r i l j) (ck:2*c=k) (cs:(c+r)%2=0)
    (eq:2*w=r+k-p) (de:w-w%2≤g):
    0≤a-a%2-k+2*p+4*l-2*j+2*g:=by
 unfold C59 at h
 dsimp only at h
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=h
 have ur:a-a%2+r+l≥0:=OD a0 ll fj
 have uu:a-a%2+p+r+4*l-2*j≥0:=by omega
 have P9:(a-a%2+p+r+4*l-2*j)%2=0:=by omega
 by_cases pos:a-a%2+p+r+4*l-2*j≥2
 ·clear * - pos ck eq de;omega
 have zero:a-a%2+p+r+4*l-2*j=0:=by omega
 have bb:(l=0∧p=0∧r=0)∨(l=1∧p= -3∧r= -1):=by
  clear * - a0 ll fj pj jj zero ap rp ur
  omega
 rcases bb with ⟨h,hp,hr⟩|⟨h,hp,hr⟩ <;> clear * - hp hr eq de ck cs zero <;> omega


end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

open uACv
set_option maxHeartbeats 750000
set_option maxRecDepth 560
theorem LK0 {D:Mt} (S:Ra D)
  (p0:S.P0≠0) (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (R T:E) (norm:(D.f1.map KT).eval (iV S)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (x:L):
  let f:=max 0 (-ord x (ext (ukS S p q)))
  let k:=ord x (ext (udG p q r))
  let u:=ord x (ext (ud5 S q r))
  (2*f≤k+4∧f≤1+ord x (ext (KT q)))∧(uem D x=1→k+u< -4→ -2≤k+u+f):=by
 dsimp only
 let v:=ext (iV S)
 let P:=ext (KT p)
 let Q:=ext (KT q)
 let B:=ext (KT r)
 let M:=ext (KT LY)
 let k:=ext (udG p q r)
 let J:=ext (ukS S p q)
 let U:=ext (ud5 S q r)
 have qN:Q≠0:=(_root_.map_ne_zero ext).mpr (nz _ qn)
 have mN:M≠0:=(_root_.map_ne_zero ext).mpr Mn
 have kN:k≠0:=(_root_.map_ne_zero ext).mpr (ukF S p q r p2 q2 r2)
 have uN:U≠0:=(_root_.map_ne_zero ext).mpr (ukT S p0 q r q2 r2)
 have line:M*J=Q*v+P:=by
  have h:KT LY*ukS S p q=KT q*iV S+KT p:=by
   unfold ukS
   rw[mul_comm (KT LY),div_mul_cancel₀ _ Mn]
  simpa only [M,J,Q,P,v,map_mul,map_add] using congrArg ext h
 have det:M^2*k=P^2+Q*B:=by
  have h:(KT LY)^2*udG p q r=(KT p)^2+KT q*KT r:=by
   unfold udG
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,k,P,Q,B,map_mul,map_pow,map_add] using congrArg ext h
 have quot:M^2*U=B+Q*v^2:=by
  have h:(KT LY)^2*ud5 S q r=KT r+KT q*(iV S)^2:=by
   unfold ud5
   rw[mul_comm ((KT LY)^2),div_mul_cancel₀ _ (pow_ne_zero _ Mn)]
  simpa only [M,U,B,Q,v,map_mul,map_pow,map_add] using congrArg ext h
 have P0:0≤ord x P:=by dsimp only[P];rw[ucj];positivity
 have Q0:0≤ord x Q:=by dsimp only[Q];rw[ucj];positivity
 have B0:0≤ord x B:=by dsimp only[B];rw[ucj];positivity
 have Pv:0≤ord x (P^2*v):=umt S 2 0 p p2 x
 have Qv:0≤ord x (Q^2*v):=umt S 2 1 q q2 x
 have Bv:0≤ord x (B^2*v):=umt S 1 0 r r2 x
 have D3u:Ou M=ext (KT (C (LY.coeff 1))):=by
  dsimp only[M]
  rw[uh8,ufU,ue4.1]
 have md:Ou M≠0:=D3u.symm ▸
  (_root_.map_ne_zero ext).mpr (nz _ (C_ne_zero.mpr ue4.2.1))
 have unit:ord x (Ou M)=0:=by rw[D3u,uiZ]
 have Lq:ord x M≤1:=by have h:=ugV x mN md;clear * - h unit;omega
 let m:=max 0 (-ord x v)
 have Dnz:m-2≤ord x k:=by
  have h:=GBE (p:=P) (q:=Q) (r:=B) (M:=M) (v:=v) (k:=k)
   x qN mN kN det P0 Q0 B0 Pv Qv Bv
  unfold m
  clear * - h Lq
  omega
 have ma:0≤m:=le_max_left _ _
 have mq:m≤2*ord x Q:=by
  by_cases z:v=0
  ·unfold m
   rw[z,uli]
   clear * - Q0
   omega
  rw[Tp x (pow_ne_zero _ qN) z,Vj x qN] at Qv
  clear * - Q0 Qv
  unfold m
  omega
 constructor
 ·change 2*max 0 (-ord x J)≤ord x k+4∧max 0 (-ord x J)≤1+ord x Q
  by_cases jn:J=0
  ·rw[jn,uli];clear * - ma Dnz Q0;omega
  have lo2: -m≤2*ord x (M*J):=by
   have qv:Q*v=0∨-(m/2)≤ord x (Q*v):=by
    by_cases z:v=0
    ·left;rw[z,mul_zero]
    right
    rw[Tp x qN z]
    clear * - mq
    unfold m at*
    omega
   have ll:=uhn x (show Q*v+P≠0 by rw[←line];exact mul_ne_zero mN jn) qv
     (.inr (show -(m/2)≤ord x P by clear * - P0 ma;omega))
   rw[←line] at ll
   clear * - ll
   omega
  rw[Tp x mN jn] at lo2
  clear * - ma mq Dnz lo2 Lq
  omega
 intro one small
 have DgN:oM D x=1:=by
  have h:=(u0v D x).2
  have l:oM D x=0∨oM D x=1:=by unfold oM;split<;>simp
  clear * - h l one
  omega
 have Gcj:x∈uxJ D:=by
  by_contra h
  unfold oM at DgN
  rw[if_neg h] at DgN
  omega
 obtain ⟨i,_,ix'⟩:=Finset.mem_map.mp Gcj
 have me:ord x M=1:=ulo x ⟨i,ix'.symm⟩
 have uq:Q*v^2=0∨max (-2*m) (min 0 (1+ord x J)-m)≤ord x (Q*v^2):=by
  by_cases z:v=0
  ·left;rw[z,zero_pow (by decide:2≠0),mul_zero]
  have t:Q*v=M*J+P:=by rw[line,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have qv:=mul_ne_zero qN z
  have lj:M*J=0∨1+ord x J≤ord x (M*J):=by
   by_cases b:J=0
   ·left;rw[b,mul_zero]
   right;rw[Tp x mN b,me]
  have b:=uhn x (show M*J+P≠0 by rw[←t];exact qv) lj (.inr P0)
  rw[←t,Tp x qN z] at b
  right
  rw[Tp x qN (pow_ne_zero _ z),Vj x z]
  clear * - b Q0
  unfold m
  omega
 have u:=uhn x (show B+Q*v^2≠0 by rw[←quot];exact mul_ne_zero (pow_ne_zero _ mN) uN)
  (.inr B0) uq
 rw[←quot,Tp x (pow_ne_zero _ mN) uN,Vj x mN,me] at u
 change ord x k+ord x U< -4 at small
 change -2≤ord x k+ord x U+max 0 (-ord x J)
 have mp:0<m:=by clear * - ma Dnz small u; omega
 have pos:0<m→ext (iV S+KT (C 0))≠0∧
   ord x (ext (iV S+KT (C 0)))=1-oM D x-m:=by
  intro hm
  rw[map_zero,map_zero,add_zero,DgN]
  change v≠0∧ord x v=_
  unfold m at hm ⊢
  constructor
  ·intro z;rw[z,uli] at hm;omega
  omega
 have d:=IEe S p q r qn p2 q2 r2 R T norm x 0 1 m me ma mq pos one (.inr mp)
 have vn:0≤udQ D x:=by unfold udQ;split<;>omega
 change m+1≤ord x k-4*udQ D x+2*oM D x at d
 clear * - d vn u DgN mp small
 omega

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data
variable (d:Data)
theorem LLI {H w:E} (norm:H/d.a=(KT LY)^3*d.R^4+(KT LY)^4*d.T^4)
    (hn:H≠0) (ws:w^2=d.R/d.T) (wd:Ou w≠0):
    8*Mb (Ou w)≤
    max (Mb H-Mb d.a-6291456-4*Mb d.T) 15:=by
 obtain ⟨l,g,lp,ls,_,de⟩:=usP 4 (by decide)
 change l.natDegree<16 at ls
 change LY=l+g^16 at de
 have ln:KT l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let M:=KT LY
 have mn:M≠0:=Mn
 have ds:Mb M=2097152:=by unfold M;rw[AAJ,udu];rfl
 have form:H/d.a=M^3*((w^8+M)*d.T^4):=by
  rw[norm,show 8=2*4 by rfl,pow_mul,ws,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have wn:w^8+M≠0:=by intro z;exact div_ne_zero hn d.an (by rw[form,z,zero_mul,mul_zero])
 have dw:=congrArg Mb form
 rw[ufz hn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
 let h:=w+(KT g)^2
 have hd:Ou h=Ou w:=by unfold h;rw[ufR,uhJ,add_zero]
 have hz:h≠0:=by intro z;exact wd (by rw[←hd,z,umm])
 have eq:h^8=w^8+M+KT l:=by
  have eq1:M=KT l+(KT g)^16:=by unfold M;rw[de,map_add,map_pow]
  unfold h
  rw[show 8=(2:ℕ)^3 by decide,add_pow_char_pow _ _ 2,←pow_mul,eq1]
  linear_combination -KT l*CharTwo.two_eq_zero (R:=E)
 have lt:=ujh h (by rwa[hd])
 have lg:=ukm (show w^8+M+KT l≠0 by rw[←eq];exact pow_ne_zero _ hz)
 rw[←eq,udA hz,AAJ] at lg
 rw[hd] at lt
 clear * - dw lg lt ls
 omega

theorem OsJ {D c:E} (cs:c^2=d.k)
   (link:Ou (c*d.R)=Ou D*d.R^2)
   (dn:Ou D≠0):
   2*Mb (Ou D)≤Mb d.k-2*Mb d.R:=by
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have h:=ujh (c*d.R) (by rw[link];exact mul_ne_zero dn (pow_ne_zero _ d.rn))
 rw[link,uc8 dn (pow_ne_zero _ d.rn),udA d.rn,uc8 cn d.rn] at h
 have eq:=congrArg Mb cs
 rw[udA cn] at eq
 omega

theorem O83 {D c:E} (cs:c^2=d.k) (ds:D^2=d.Q*d.o)
   (link:Ou (c*d.R)=Ou D*d.R^2)
   (dn:Ou D≠0)
   {x:L} {i l:ℤ} (s:d.YC x i l):
   let e:=So x (Ou D)
   let b:=So x c+So x d.R
   0≤e∧b-b%2≤2*So x d.R+e∧
    (So x d.Q+So x d.o)/2-(So x d.Q+So x d.o)/2%2≤e:=by
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have nn:D≠0:=by intro z;apply dn;rw[z,umm]
 have da:=congrArg (fun v=>ord x (ext v)) ds
 rw[map_pow,map_mul,Vj x (AQs nn),Tp x (AQs d.qn) (AQs d.onz)] at da
 have dr:=ugV x (AQs nn) (by rw[uh8];exact AQs dn)
 rw[uh8] at dr
 have mr:=mul_ne_zero dn (pow_ne_zero 2 d.rn)
 have tr:=ugV x (AQs (mul_ne_zero cn d.rn)) (by rw[uh8,link];exact AQs mr)
 rw[uh8,link,map_mul (ext) c,map_mul (ext) (Ou D),map_pow,
   Tp x (AQs cn) (AQs d.rn),Tp x (AQs dn) (pow_ne_zero _ (AQs d.rn)),Vj x (AQs d.rn)] at tr
 have hq:=s.hq
 have ho:=s.ho
 norm_num only[Nat.cast_ofNat] at tr da
 dsimp only[So] at hq ho ⊢
 exact ⟨by omega,by omega,by omega⟩
end Data

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data
variable (d:Data)
namespace SquareE
set_option maxHeartbeats 16000000
open ugQ
private def Xo:Lean.RArray Lh:=(NW 98 (NW 49 (NW 24 (NW 12 (NW 6 (NW 3 (NW 1 (TL _q0) (NW 2 (TL _q1) (TL (LA (Pk 1) _r1)))) (NW 4 (TL _q2) (NW 5 (TL _q3) (TL (LA (Pk 1) _r3))))) (NW 9 (NW 7 (TL (LA (LA (Pk 1) _r1) _r3)) (NW 8 (TL (LA _q4 (Nq 3 1))) (TL (LA _q5 (Nq 2 1))))) (NW 10 (TL (LA (LA _q4 (Nq 3 1)) (Nq (-4) 3))) (NW 11 (WJ (Vk (OW _r3) (OW (LA (LA (vH (Pk 4)) _q5) (Nq 3 1))))) (TL (LA (LA (LA (LA _q0 (Nq 2 6)) _r2) (Nq 8 1)) (Nq (-8) 3))))))) (NW 18 (NW 15 (NW 13 (TL (LA (LA (LA _q0 (Nq 2 1)) _r7) (Nq (-2) 8))) (NW 14 (TL (LA (LA (LA _q6 (Nq 4 1)) (Nq (-4) 3)) _q8)) (TL (LA (LA (Pk 4) _q5) (Nq (-2) 8))))) (NW 16 (TL (LA (LA (Pk 1) _q9) _r8)) (NW 17 (TL _q8) (TL (LA (LA _q0 (Nq 2 10)) _q8))))) (NW 21 (NW 19 (WJ (Vk (OW _r8) (OW (LA (LA QH (Nq (-2) 10)) _r8)))) (NW 20 (WJ (Vk (OW _r1) (Vk (OW _r8) (OW (LA (LA (Pk 3) _q6) _q8))))) (TL _q9))) (NW 22 (TL ARF) (NW 23 (TL (LA (LA (Pk 2) QH) (Nq 2 11))) (TL _q7)))))) (NW 36 (NW 30 (NW 27 (NW 25 (TL (LA (Pk 1) _r7)) (NW 26 (TL (LA (LA _q0 _r7) (Nq (-2) 12))) (TL (LA (LA QH _q7) (Nq 2 12))))) (NW 28 (TL (LA _q5 (Nq (-2) 13))) (NW 29 (TL (LA _r5 (Nq 2 13))) (TL (LA _q9 (Nq (-2) 14)))))) (NW 33 (NW 31 (TL (LA _r9 (Nq 2 14))) (NW 32 (TL (LA ARF (Nq (-2) 15))) (TL (LA K3 (Nq 2 15))))) (NW 34 (TL (LA _q6 (Nq (-2) 16))) (NW 35 (TL (LA _r6 (Nq 2 16))) (TL (LA (LA _q4 _r7) (Nq (-2) 17))))))) (NW 42 (NW 39 (NW 37 (TL (LA (LA _r4 _q7) (Nq 2 17))) (NW 38 (TL (LA (LA ANZ _r7) (Nq (-2) 18))) (TL (LA (LA K2 _q7) (Nq 2 18))))) (NW 40 (WJ (Vk (OW (LA (LA (LA K3 _r5) _q6) (Nq (-2) 10))) (OW (LA (LA (LA _r9 _q5) (Nq (-2) 4)) _q6)))) (NW 41 (WJ (Vk (OW (LA (LA (LA ARF _q5) _r6) (Nq 2 10))) (OW (LA (LA (LA (LA _r9 ARF) (Nq 2 5)) (Nq (-2) 4)) (Nq 2 10))))) (WJ (Vk (OW (LA (LA (LA _q9 _r5) (Nq 2 4)) _r6)) (OW (LA (LA (LA (LA _q9 K3) (Nq (-2) 5)) (Nq 2 4)) (Nq (-2) 10)))))))) (NW 45 (NW 43 (WJ (Vk (OW (LA (LA _q9 (Nq (-2) 5)) _q6)) (OW (LA (LA (LA (LA (Nq (-2) 0) _q9) _r5) _q6) (Nq (-4) 10))))) (NW 44 (WJ (Vk (OW (LA (LA _r9 (Nq 2 5)) _r6)) (OW (LA (LA (Nq (-2) 0) _q5) (Nq (-4) 10))))) (WJ (Vk (OW (LA (LA (LA (LA (Nq 2 0) _r9) _q5) _r6) (Nq 4 10))) (OW (LA (LA (Nq 2 0) _r5) (Nq 4 10))))))) (NW 47 (NW 46 (TL AkQ) (TL (LA (LA ANZ ASB) (Nq (-2) 20)))) (NW 48 (TL (LA (LA (LA (Pk 1) K2) K4) (Nq 2 20))) (TL (LA (LA (Nq 2 10) AkQ) (Nq (-2) 20))))))))) (NW 73 (NW 61 (NW 55 (NW 52 (NW 50 (TL (LA (LA _q9 ARF) (Nq (-4) 21))) (NW 51 (TL (LA (LA (LA (Pk 3) _r9) K3) (Nq 4 21))) (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-294) 0)) (Nq (-2) 11)) (Nq (-2) 5)) (Nq (-2) 4)) (Nq (-2360) 6)) (Nq (-2) 10)) (Nq (-10032) 1)) (Nq 9014 3)) (Nq (-718) 19)) (Nq 851 7))))) (NW 53 (WJ (Vk (OW _r7) (OW (LA (vH (Pk 1)) _q7)))) (NW 54 (WJ (Vk (OW _r1) (OW (LA (vH (Pk 1)) _q1)))) (WJ (Vk (OW (LA (vH (Pk 1)) L9)) (OW Ae6)))))) (NW 58 (NW 56 (WJ (Vk (OW (LA (vH (Pk 1)) K6)) (OW AY3))) (NW 57 (WJ (Vk (OW (LA (Pk 2) QH)) (OW (LA (vH (Pk 3)) _q0)))) (WJ (Vk (OW K8) (OW (LA (vH (Pk 1)) AYH)))))) (NW 59 (WJ (Vk (OW (LA (vH (Pk 1)) K2)) (OW ANZ))) (NW 60 (WJ (Vk (OW (LA (vH (Pk 1)) K8)) (OW AYH))) (WJ (Vk (OW (LA (vH (Pk 1)) K9)) (OW AfZ))))))) (NW 67 (NW 64 (NW 62 (WJ (Vk (OW (LA (Pk 1) L7)) (OW (LA (vH (Pk 2)) AkQ)))) (NW 63 (WJ (Vk (OW K5) (OW (LA (vH (Pk 1)) AXq)))) (WJ (Vk (OW (LA (vH (Pk 1)) K7)) (OW AeA))))) (NW 65 (WJ (Vk (OW (LA (vH (Pk 4)) K2)) (OW (LA (Pk 3) ANZ)))) (NW 66 (WJ (Vk (OW (LA (vH (Pk 2)) K9)) (OW (LA (Pk 1) AfZ)))) (WJ (Vk (OW (LA (Pk 1) K4)) (OW (LA (vH (Pk 2)) ASB))))))) (NW 70 (NW 68 (WJ (Vk (OW (LA (vH (Pk 2)) K6)) (OW (LA (Pk 1) AY3)))) (NW 69 (WJ (Vk (OW (LA (Pk 8) QH)) (OW (LA (vH (Pk 9)) _q0)))) (WJ (Vk (OW (LA (Pk 3) K3)) (OW (LA (vH (Pk 4)) ARF)))))) (NW 71 (WJ (Vk (OW (LA (Pk 4) K8)) (OW (LA (vH (Pk 5)) AYH)))) (NW 72 (WJ (Vk (OW (LA (Pk 7) _r5)) (OW (LA (vH (Pk 8)) _q5)))) (WJ (Vk (OW (LA (vH (Pk 4)) K6)) (OW (LA (Pk 3) AY3))))))))) (NW 85 (NW 79 (NW 76 (NW 74 (WJ (Vk (OW (LA (Pk 4) K3)) (OW (LA (vH (Pk 5)) ARF)))) (NW 75 (WJ (Vk (OW (LA (Pk 2) K5)) (OW (LA (vH (Pk 3)) AXq)))) (WJ (Vk (OW (LA (Pk 5) K8)) (OW (LA (vH (Pk 6)) AYH)))))) (NW 77 (WJ (Vk (OW (LA (Pk 9) _r5)) (OW (LA (vH (Pk 10)) _q5)))) (NW 78 (WJ (Vk (OW (LA (vH (Pk 6)) _r6)) (OW (LA (Pk 5) _q6)))) (WJ (Vk (OW (LA (Pk 5) K4)) (OW (LA (vH (Pk 6)) ASB))))))) (NW 82 (NW 80 (WJ (Vk (OW (LA (vH (Pk 5)) K6)) (OW (LA (Pk 4) AY3)))) (NW 81 (WJ (Vk (OW (LA (vH (Pk 3)) K9)) (OW (LA (Pk 2) AfZ)))) (WJ (Vk (OW (LA (Pk 16) QH)) (OW (LA (vH (Pk 17)) _q0)))))) (NW 83 (WJ (Vk (OW (LA (Pk 7) K3)) (OW (LA (vH (Pk 8)) ARF)))) (NW 84 (WJ (Vk (OW (LA (Pk 8) K8)) (OW (LA (vH (Pk 9)) AYH)))) (WJ (Vk (OW (LA (vH (Pk 7)) K6)) (OW (LA (Pk 6) AY3)))))))) (NW 91 (NW 88 (NW 86 (WJ (Vk (OW (LA (Pk 8) K3)) (OW (LA (vH (Pk 9)) ARF)))) (NW 87 (WJ (Vk (OW (LA (Pk 4) K5)) (OW (LA (vH (Pk 5)) AXq)))) (WJ (Vk (OW (LA (vH (Pk 5)) K7)) (OW (LA (Pk 4) AeA)))))) (NW 89 (WJ (Vk (OW (LA (Pk 9) K4)) (OW (LA (vH (Pk 10)) ASB)))) (NW 90 (WJ (Vk (OW (LA (vH (Pk 8)) K6)) (OW (LA (Pk 7) AY3)))) (WJ (Vk (OW (LA (vH (Pk 11)) _r6)) (OW (LA (Pk 10) _q6))))))) (NW 94 (NW 92 (WJ (Vk (OW (LA (Pk 10) K4)) (OW (LA (vH (Pk 11)) ASB)))) (NW 93 (WJ (Vk (OW (LA (vH (Pk 17)) K2)) (OW (LA (Pk 16) ANZ)))) (WJ (Vk (OW (LA (vH (Pk 9)) K6)) (OW (LA (Pk 8) AY3)))))) (NW 96 (NW 95 (WJ (Vk (OW (LA (Pk 5) K5)) (OW (LA (vH (Pk 6)) AXq)))) (WJ (Vk (OW (LA (Pk 10) _r9)) (OW (LA (vH (Pk 11)) _q9))))) (NW 97 (WJ (Vk (OW (LA (Pk 5) Kj)) (OW (LA (vH (Pk 6)) AYn)))) (WJ (Vk (OW (LA (vH (Pk 4)) K9)) (OW (LA (Pk 3) AfZ))))))))))) (NW 147 (NW 122 (NW 110 (NW 104 (NW 101 (NW 99 (WJ (Vk (OW (LA (vH (Pk 20)) K2)) (OW (LA (Pk 19) ANZ)))) (NW 100 (WJ (Vk (OW (LA (vH (Pk 7)) K7)) (OW (LA (Pk 6) AeA)))) (WJ (Vk (OW (LA (Pk 13) K4)) (OW (LA (vH (Pk 14)) ASB)))))) (NW 102 (WJ (Vk (OW (LA (Pk 6) K5)) (OW (LA (vH (Pk 7)) AXq)))) (NW 103 (WJ (Vk (OW (LA (vH (Pk 11)) K6)) (OW (LA (Pk 10) AY3)))) (WJ (Vk (OW (LA (Pk 13) _r9)) (OW (LA (vH (Pk 14)) _q9))))))) (NW 107 (NW 105 (WJ (Vk (OW (LA (vH (Pk 5)) K9)) (OW (LA (Pk 4) AfZ)))) (NW 106 (WJ (Vk (OW (LA (vH (Pk 26)) K2)) (OW (LA (Pk 25) ANZ)))) (WJ (Vk (OW (LA (Pk 16) K3)) (OW (LA (vH (Pk 17)) ARF)))))) (NW 108 (WJ (Vk (OW (LA (Pk 8) K5)) (OW (LA (vH (Pk 9)) AXq)))) (NW 109 (WJ (Vk (OW (LA (Pk 17) K8)) (OW (LA (vH (Pk 18)) AYH)))) (WJ (Vk (OW (LA (Pk 16) _r9)) (OW (LA (vH (Pk 17)) _q9)))))))) (NW 116 (NW 113 (NW 111 (WJ (Vk (OW (LA (Pk 8) Kj)) (OW (LA (vH (Pk 9)) AYn)))) (NW 112 (WJ (Vk (OW (LA (vH (Pk 14)) K6)) (OW (LA (Pk 13) AY3)))) (WJ (Vk (OW (LA (Pk 36) _r5)) (OW (LA (vH (Pk 37)) _q5)))))) (NW 114 (WJ (Vk (OW (LA (Pk 18) K4)) (OW (LA (vH (Pk 19)) ASB)))) (NW 115 (WJ (Vk (OW (LA (Pk 8) L5)) (OW (LA (vH (Pk 9)) AmO)))) (WJ (Vk (OW (LA (Pk 37) QH)) (OW (LA (vH (Pk 38)) _q0))))))) (NW 119 (NW 117 (WJ (Vk (OW (LA (vH (Pk 29)) K2)) (OW (LA (Pk 28) ANZ)))) (NW 118 (WJ (Vk (OW (LA (vH (Pk 15)) K6)) (OW (LA (Pk 14) AY3)))) (WJ (Vk (OW (LA (Pk 19) K4)) (OW (LA (vH (Pk 20)) ASB)))))) (NW 120 (WJ (Vk (OW (LA (Pk 19) _r9)) (OW (LA (vH (Pk 20)) _q9)))) (NW 121 (WJ (Vk (OW _r3) (OW (LA (vH (Pk 1)) _q3)))) (WJ (Vk (OW (LA (Pk 9) K5)) (OW (LA (vH (Pk 10)) AXq))))))))) (NW 134 (NW 128 (NW 125 (NW 123 (WJ (Vk (OW (LA (vH (Pk 6)) K9)) (OW (LA (Pk 5) AfZ)))) (NW 124 (WJ (Vk (OW (LA (vH (Pk 32)) K2)) (OW (LA (Pk 31) ANZ)))) (WJ (Vk (OW (LA (vH (Pk 11)) K7)) (OW (LA (Pk 10) AeA)))))) (NW 126 (WJ (Vk (OW (LA (Pk 21) K4)) (OW (LA (vH (Pk 22)) ASB)))) (NW 127 (WJ (Vk (OW (LA (Pk 10) K5)) (OW (LA (vH (Pk 11)) AXq)))) (WJ (Vk (OW (LA (vH (Pk 17)) K6)) (OW (LA (Pk 16) AY3))))))) (NW 131 (NW 129 (WJ (Vk (OW (LA (Pk 45) QH)) (OW (LA (vH (Pk 46)) _q0)))) (NW 130 (WJ (Vk (OW (LA (vH (Pk 35)) K2)) (OW (LA (Pk 34) ANZ)))) (WJ (Vk (OW (LA (vH (Pk 18)) K6)) (OW (LA (Pk 17) AY3)))))) (NW 132 (WJ (Vk (OW (LA (Pk 23) K4)) (OW (LA (vH (Pk 24)) ASB)))) (NW 133 (WJ (Vk (OW (LA (Pk 23) _r9)) (OW (LA (vH (Pk 24)) _q9)))) (WJ (Vk (OW (LA (Pk 11) K5)) (OW (LA (vH (Pk 12)) AXq)))))))) (NW 140 (NW 137 (NW 135 (WJ (Vk (OW (LA (vH (Pk 7)) K9)) (OW (LA (Pk 6) AfZ)))) (NW 136 (WJ (Vk (OW (LA (vH (Pk 13)) K7)) (OW (LA (Pk 12) AeA)))) (WJ (Vk (OW (LA (Pk 25) K4)) (OW (LA (vH (Pk 26)) ASB)))))) (NW 138 (WJ (Vk (OW (LA (Pk 25) _r9)) (OW (LA (vH (Pk 26)) _q9)))) (NW 139 (WJ (Vk (OW (LA (Pk 12) K5)) (OW (LA (vH (Pk 13)) AXq)))) (WJ (Vk (OW (LA (vH (Pk 20)) K6)) (OW (LA (Pk 19) AY3))))))) (NW 143 (NW 141 (WJ (Vk (OW (LA (Pk 53) QH)) (OW (LA (vH (Pk 54)) _q0)))) (NW 142 (WJ (Vk (OW (LA (vH (Pk 8)) K9)) (OW (LA (Pk 7) AfZ)))) (WJ (Vk (OW (LA (vH (Pk 22)) K6)) (OW (LA (Pk 21) AY3)))))) (NW 145 (NW 144 (WJ (Vk (OW (LA (Pk 28) K3)) (OW (LA (vH (Pk 29)) ARF)))) (WJ (Vk (OW (LA (Pk 14) K5)) (OW (LA (vH (Pk 15)) AXq))))) (NW 146 (WJ (Vk (OW (LA (vH (Pk 15)) K7)) (OW (LA (Pk 14) AeA)))) (WJ (Vk (OW (LA (Pk 29) K4)) (OW (LA (vH (Pk 30)) ASB)))))))))) (NW 172 (NW 159 (NW 153 (NW 150 (NW 148 (WJ (Vk (OW (LA (Pk 29) _r9)) (OW (LA (vH (Pk 30)) _q9)))) (NW 149 (WJ (Vk (OW (LA (Pk 74) L7)) (OW (LA (vH (Pk 75)) AkQ)))) (WJ (Vk (OW (LA (Pk 60) _r5)) (OW (LA (vH (Pk 61)) _q5)))))) (NW 151 (WJ (Vk (OW (LA (Pk 30) K4)) (OW (LA (vH (Pk 31)) ASB)))) (NW 152 (WJ (Vk (OW (LA (Pk 30) _r9)) (OW (LA (vH (Pk 31)) _q9)))) (WJ (Vk (OW (LA (Pk 15) Kj)) (OW (LA (vH (Pk 16)) AYn))))))) (NW 156 (NW 154 (WJ (Vk (OW (LA (vH (Pk 49)) K2)) (OW (LA (Pk 48) ANZ)))) (NW 155 (WJ (Vk (OW (LA (vH (Pk 25)) K6)) (OW (LA (Pk 24) AY3)))) (WJ (Vk (OW (LA (vH (Pk 17)) K7)) (OW (LA (Pk 16) AeA)))))) (NW 157 (WJ (Vk (OW (LA (Pk 33) K4)) (OW (LA (vH (Pk 34)) ASB)))) (NW 158 (WJ (Vk (OW (LA (Pk 33) _r9)) (OW (LA (vH (Pk 34)) _q9)))) (WJ (Vk (OW (LA (Pk 33) K3)) (OW (LA (vH (Pk 34)) ARF)))))))) (NW 165 (NW 162 (NW 160 (WJ (Vk (OW (LA (Pk 68) _r5)) (OW (LA (vH (Pk 69)) _q5)))) (NW 161 (WJ (Vk (OW (LA (Pk 34) K4)) (OW (LA (vH (Pk 35)) ASB)))) (WJ (Vk (OW (LA (vH (Pk 27)) K6)) (OW (LA (Pk 26) AY3)))))) (NW 163 (WJ (Vk (OW (LA (Pk 17) Kj)) (OW (LA (vH (Pk 18)) AYn)))) (NW 164 (WJ (Vk (OW (LA (vH (Pk 28)) K6)) (OW (LA (Pk 27) AY3)))) (WJ (Vk (OW (LA (vH (Pk 19)) K7)) (OW (LA (Pk 18) AeA))))))) (NW 168 (NW 166 (WJ (Vk (OW (LA (Pk 37) K4)) (OW (LA (vH (Pk 38)) ASB)))) (NW 167 (WJ (Vk (OW (LA (Pk 37) _r9)) (OW (LA (vH (Pk 38)) _q9)))) (WJ (Vk (OW (LA (Pk 38) K4)) (OW (LA (vH (Pk 39)) ASB)))))) (NW 170 (NW 169 (WJ (Vk (OW (LA (Pk 38) _r9)) (OW (LA (vH (Pk 39)) _q9)))) (WJ (Vk (OW (LA (Pk 19) Kj)) (OW (LA (vH (Pk 20)) AYn))))) (NW 171 (WJ (Vk (OW (LA (Pk 40) K4)) (OW (LA (vH (Pk 41)) ASB)))) (WJ (Vk (OW (LA (Pk 40) _r9)) (OW (LA (vH (Pk 41)) _q9))))))))) (NW 184 (NW 178 (NW 175 (NW 173 (WJ (Vk (OW (LA (Pk 16) K8)) (OW (LA (vH (Pk 17)) AYH)))) (NW 174 (WJ (Vk (OW (LA (vH (Pk 8)) K7)) (OW (LA (Pk 7) AeA)))) (WJ (Vk (OW (LA (Pk 13) QH)) (OW (LA (vH (Pk 14)) _q0)))))) (NW 176 (WJ (Vk (OW (LA (vH (Pk 4)) K7)) (OW (LA (Pk 3) AeA)))) (NW 177 (WJ (Vk (OW (LA (Pk 6) L7)) (OW (LA (vH (Pk 7)) AkQ)))) (WJ (Vk (OW (LA (vH (Pk 3)) _r6)) (OW (LA (Pk 2) _q6))))))) (NW 181 (NW 179 (WJ (Vk (OW (LA (vH (Pk 2)) K7)) (OW (LA (Pk 1) AeA)))) (NW 180 (WJ (Vk (OW (LA (vH (Pk 2)) K2)) (OW (LA (Pk 1) ANZ)))) (WJ (Vk (OW Kj) (OW (LA (vH (Pk 1)) AYn)))))) (NW 182 (WJ (Vk (OW (LA (Pk 1) K8)) (OW (LA (vH (Pk 2)) AYH)))) (NW 183 (WJ (Vk (OW (LA (vH (Pk 10)) K7)) (OW (LA (Pk 9) AeA)))) (WJ (Vk (OW (LA (Pk 3) Kj)) (OW (LA (vH (Pk 4)) AYn)))))))) (NW 190 (NW 187 (NW 185 (WJ (Vk (OW (LA (Pk 6) K3)) (OW (LA (vH (Pk 7)) ARF)))) (NW 186 (WJ (Vk (OW (LA (Pk 7) K8)) (OW (LA (vH (Pk 8)) AYH)))) (WJ (Vk (OW (LA (vH (Pk 2)) L9)) (OW (LA (Pk 1) Ae6)))))) (NW 188 (WJ (Vk (OW _r9) (OW (LA (vH (Pk 1)) _q9)))) (NW 189 (WJ (Vk (OW (LA (vH (Pk 12)) K6)) (OW (LA (Pk 11) AY3)))) (WJ (Vk (OW (LA (vH (Pk 21)) K6)) (OW (LA (Pk 20) AY3))))))) (NW 193 (NW 191 (WJ (Vk (OW (LA (vH (Pk 6)) K6)) (OW (LA (Pk 5) AY3)))) (NW 192 (WJ (Vk (OW (LA (vH (Pk 3)) K6)) (OW (LA (Pk 2) AY3)))) (WJ (Vk (OW (LA (Pk 2) Kj)) (OW (LA (vH (Pk 3)) AYn)))))) (NW 195 (NW 194 (WJ (Vk (OW (LA (vH (Pk 10)) K2)) (OW (LA (Pk 9) ANZ)))) (WJ (Vk (OW (LA (vH (Pk 6)) K7)) (OW (LA (Pk 5) AeA))))) (NW 196 (WJ (Vk (OW (LA (Pk 1) _r9)) (OW (LA (vH (Pk 2)) _q9)))) (WJ (Vk (OW (LA (vH (Pk 1)) K4)) (OW ASB)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 Ac5 c Xo
  (pS 18 (pC 20838 11 0x4d21259c08c76398d7297cf05aaa4e7ee1ccfb644f8fda89f6ba0ce97b485f2bd98ec848fa0112d448c20ced5d03294cf9365f9f9393ccc6948ec950b51273c73b56aaa84201046480c67f92f91cf135276b3b5aa848ec0195229506207531a41cb3b59e159d9d800033585ed1d8ec07520e44985d5b0269092ce0463b1cc6b94be782d55273f70e67db227c7ed44fb5d0674bda42f95ecc764247d09196702210676ae8194a67c9d2fd5c9c9e6634a4764a85a8939e39dab55542100823240633fc97c8e789a93b59dad54247600ca914a83103a98d20e59dacf0acecec00019ac2f68ec7603a907224c2ead94062846294d716aa1231aa9e97cf03b042406359e1676ad5574840fa0112d669c6504c212b67858ecae9091f42465a0d38116b94be780ca082d0e7fd32fd5d9c57531b1d9091670229a8ec1289da11c64aa4e17f073fea0bf279bb3a4ed96eb54fa2a5420000b59a719413084b19e14209486b8ce4ec0195574be7821218863574107733c2cb76727615321203462385e5ba84ed5aaae9081f40225acd38ca0984256cf0b1d92a1f42465a0d3ced424328208115eea2fe2e7e4e8cf579b1d9090112d669d351d82513b4238c95c9c2fe0e7fd417e4f376749dab555d2103e8044b59a719413084ad9e14209486b8ce4ec0195574be7821218863574107733c2b39574848ec01a291c2f2e942a4ed5aa951090ca0ea634b5aa73b042408b039e165bad53e8a952a1679da840650412120318cf93a33d78996f1d8ec2a64a88486504131a48cb435ca5f3c008bd9f6527cf899db2de3b1d854c8486204131a5a091838633c2b393e80e06670b2dd9c9d854c8480d188e17970a1ba3b1d80ea41c8930bb35562939091f418820c2680c9dab554894820eb6784bc4e8) (pS 40 (pS 44 (pS 60 (pS 53 (pS 55 (pS 52 (pS 61 (pC 20833 1 0x9fb2dcfa2a6a60dbd2a0c40ea634ae0125d041dcd4c067b3c9) (pS 56 (pC 20833 1 0x4b73e8a981c2110ea61985) (pS 62 (pC 16737 1 0x7fd7007032d85) (pS 63 (pS 39 (pC 20855 3 0x107ef7cb3ea8064430816a81a91e54e024b2cc2bdf2cfa07953809520b574d81da0409038c6b3d717e078e9f39bd67a2cae6fd1a4152f40f1840b530d0122ac5a79b03b4207619fc8caf7488e5bcd8280) (pS 41 (pS 66 (pC 20849 1 0x20fdb08c88a702d481d29d03c61121b85) (pS 42 (pC 20849 1 0x26f60fdef9b0967cc88a6d2a8ed089c21c6240e14cdc5985) (pS 67 (pS 65 (pS 68 (pC 20849 1 oU) (pS 69 (pC 16753 1 0xb8a11042d85) (pS 70 (pC 16753 1 0x64676811063585) (pS 71 (pC 20849 1 0x20785a9038c4986953b4e3231da00ca95517cd82e2ba8017e3e16789) (pS 72 (pS 73 (pC 20849 1 0x2521724ed14980590442d4e1985) (pS 74 (pC 16753 1 0xf9572444185) (pS 75 (pC 20849 1 0x252192ced14980690442d4e1985) (pS 76 (pC 20849 1 0x20785a9038c4986953b4e3259da00ca95517cd83e52cfbe8017e6616789) (pS 77 (pS 78 (pC 16753 1 0x36734d5382d503ca781e04505585) (pS 79 (pS 80 (pS 81 (pC 20849 1 (MH oU 193 0x11 85 0x15)) (pS 82 (pC 16753 1 0xba414442d85) (pS 83 (pC 16753 1 0x65376814463585) (pS 84 (pS 85 (pC 20849 1 0x2551754ed14980590442d4e1985) (pS 86 (pC 16753 1 0xfad75444185) (pS 87 (pS 88 (pC 20849 1 0x215db60c88a702d481d29d03c04525585) (pS 89 (pS 90 (pS 91 (pC 16753 1 0x36db5a5382d503ca781e04505585) (pS 92 (pS 93 (pS 94 (pC 20849 1 0x2575f79680ed14980590442d501985) (pS 95 (pC 20849 1 0x2575b6ced149a8be6c1f7967d37d03ca6c044ca88a4204636016785) (pS 96 (pC 16753 1 0xec137c43d85) (pS 97 (pS 98 (pS 99 (pS 100 (pC 20849 1 0x218db90c88a702d481d29d03c04525585) (pS 101 (pC 20849 1 0x2985f95b916814bc059044e5c2d521985) (pS 102 (pS 103 (pC 20849 1 kY) (pS 104 (pS 105 (pS 106 (pC 16753 1 0xbd55a40b41172e2d4c1985) (pS 107 (pC 16753 1 0xfd77a844185) (pS 108 (pC 16753 1 0xcd95a5da01a8222d4c1985) (pS 109 (pC 20849 1 iZ) (pS 110 (pC 16753 1 0xedd3b443d85) (pS 111 (pS 112 (pC 20849 1 0x25bcbc1a70ed149a8be6c1faddb967d2742d481cc9c6240b2016785) (pS 113 (pC 16753 1 0xde2bc043985) (pS 115 (pC 20849 1 0x25bced14981cd0442d4c1985) (pS 116 (pS 117 (pS 118 (pC 20849 1 0x37b20794e05a9039938c6cba9da293517cd80162cb382cfe785f1389) (pS 119 (pC 20855 2 0x7683f020611a0172ea91e41254ea54d3945f360b2ce2b3ea69ba013c6635bd93dd03ced02040314468be6c1658a6cca88a47e1c6785f0) (pS 121 (pC 20849 1 0x25d5fe5680ed14980590442d501985) (pS 122 (pS 123 (pC 20872 48 0x51ea0f8a2f407988402452c9982c58e681011869025bef8bef7c4cf9ec9bc731b47a93fb5f4e2ea2528bf0aa81080901ca4e0806bed0be660b164091cd061ac499faa472af2378d9412a04e2e312e14e68203086802e504a12203949db074869983e1563ed0999f9fcaeef60ce4dce637e0766f0cf5690d0875179884a3802c4094cc162c7340808c34812df7caf0984cf81a5f0fc6a03c6f010d204949c40600b515421da3942f9982c58e68e19e8322fb0fc4b1b486945b620e2ea2528bf0a7341018434016a12203949e91b33058b2afe2bd989d267e891cababa5f0ccad23651c80f09a901c61260d293b47145e72599800b162cee013c099e2651d0913108de020280d4879024a4ed1c39a289a85f3307c82c7c059119e1420e309306880c016a1274c2474a4ed1ca17ccc162c734753c2fccf133f304f2ac6ca6953271718970b29a84d9cd144c6211bc040501a90f00914b1a3942f9982c58813019e16542203086802d424725203949db4142f9982e799d92781333e7f2b956731be0766f0ccaca8c20e309306880c016a1239a3a8923a52768e50be660b167c4cfe609f29e17c97cd951c290e68a263108de020280d4878048a58d1ca17ccc162c40980cf0a107184983440600b509243ca4ed1ca17ccc162c7346d4eaf099f10472ac6b6a935680f39a146c6f010d00628aa85f33058b10a5a133c22389ab3aa5b5491d28e04d480e627184880c016a2aa17ccc162c734784cf0b54754a6a041ec2d49b4e9a84079cd020200c508d0be660b1628d98a885237870cf0b506d3a698a38135203989c612203005a8aa85f33058b1cd1c133c2d3a148da54d3203cc4451b0089c5585a64291b4a62228e04d480e927407804522ac2d2a9146950b680e68a26a17ccc1d4491e407804562c51c080901cc4e30d804cf0b44a13680b3e20e6168059f68e267426a4073138c2440600b51550be660b9e39a38267859f2e78406016085a034e68a12203949db3942f9983333ba4cfd123957574be19919e426db3899d4079888a3601138ab0b3a84db670c4451c09a901d24e80f008a455859c4da693274c265c41ec2cc1b2c9974079cd020200c508d0be660b1628d98a885237870cf0b2e6cb165441cc2cb2728f9058fa64ce6859509a901cc4e309101802d466d166165539451834bd32651c213841c612203005a049f20b1f39a39267cc2572ae272b86e36510916c9264d01e62228d8044e2ac2c9a122d92311147026a407493a03c02291561649227c82e3c420c2c8251cb8f39a289802c81109a9c19858f4723528b39a289811881109a9819858c45a10ed884c4a03cc4451b0089c5585893c210ed88311147026a407493a03c022915616210e864a09f0ab2039a289802c81109aa0198585261101e7341018434018d83509146e85f33058b1025a133f648e55c789e178d84360d01e51c09a901cc4e30d9411cd144d42f99800b162ce099fcf0be1389834120527f39a289810081109a981985803fa0f8d7d311147026a407493a03c022915615f4f8) (pC 20849 1 0x29e95ee6c1fe5abd67d3dced0a702d481cc9c6240b1c16785)) (pC 20849 1 0x3b410308d00c9752092a752a6f6a7a9b07f959f6c59fbd85f4dc266fef22fba2cae1fd5))))) (pC 20849 1 0x25d55d0e5c64b85)) (pC 20849 1 oJ))))) (pC 20849 1 (MH iZ 168 0x96f76e00077a12a7290001 48 0xf)))))))) (pC 20872 2 rZ)) (pC 20872 3 0xa34418cc4437809aa03521e409293880c016a2a9982c58e68f099e164cc734513040402346899842b5ecab1f4b39884a584291bc3c67e01f86625e1468856988826a4072938c2440600b51534ba660b1639a38267a46f135a))) (pC 20849 1 0x2986599b90e5d494a5f85)))) (pC 20849 1 jY)) (pC 20849 1 0x298558a6c1f79d81abd67d274ed0a702d481cc9c6240b1e16785)) (pC 20849 1 0x76820611a0172baa2440e54eec14c3360fbcb3ed4b3fa2477fc15d37c9df574be33d5))))) (pC 20849 1 0x2575570e5c64b85)) (pC 16753 1 0x2ae35a16a81d5382a822e5d011985))) (pC 20855 2 0x1da0fc081846805c2ba47904953b4e295517cd82cb38cf41a2f16331b2b2db0768a4c81e6b402255945f360facb3e4523f0102f2b3e3c4f3989f0)) (pC 20849 1 0x2942565b60e5d494a5f85))) (pC 20849 1 oK)))) (pC 20849 1 tY))))) (pC 20872 4 0x28a064d1bc04d501a90f204949c40600b5154cc162c734704cf0b45085798846f010140682b942533058b243ce68409293b8678578514215e62209a901ca4e309101802d454d2e9982c58e68e099e91bc4d7a49e73451302b902213530330b5c)) (pC 20849 1 0x290653db38e5d494a5f85))) (pC 20855 2 yG)))))) (pC 20849 1 yH)))))) (pC 20872 4 0xa20c0fcc4437809aa03521e409293880c016a2a9982c58e68f099e167610b279f2c7cc42378080a03521e734204949c018a3370b30af0a20c2c8c44135203949c612203005a8a9a5d33058b1cd1c133d23789b2510676103f51818886f0135204949c40600b58ab0b24339a2898202011a20ccc1e7cb1f4879ac4a584291bc38a67c789e1989785106760a3035884d480e5270152044e2ea086616c560)) (pC 20849 1 0x28f250db08e5d494a5f85)))) (pC 20855 3 qY))) (pC 20833 1 0xa790fd57a0f342048b64f07fcb7cfa04119a425ded95e273f7e26773cd))))) (pS 41 (pS 57 (pC 20833 1 0x25bb393b0a980d2110ea71985) (pS 54 (pC 20833 1 0x11d8ec07520e44985) (pC 20872 35 0x61caacd02073400c94258538c04d4018a124878de0c1a52c68e50be660b16204b740fcf319e26878101285347145e718008ccc207ef3e58f98852584291bc3ca67c909e1989782acce30101008ccf626d03f31094a084630a58cfc43f0cc485207ea403110c1026a80d39a004900cc2d10607e6221bc04d501a90f39a1024a4e00c5154cc162ce099e1626c734211949c054811080c0fe88333058b0de18133f022b9169bf417c3322f081f98886f0135406a43c02452c593d106660718204b467fea5716c4a900e30101008d10666113679f34b963e51b313908c6f0e19f887e19897813a49f1366231cd144a019409243c8461011849834a4ed1ca17ccc1e94b1f904cf0b44189b203c20230d204949da38c465179c8c0353307a52c7df0e95c07734572cf351880f1bc04d4c1a409293b470e3000c51550be660b166e81fa0e33c4c4d8e6842329380a9022101625d142660f4a58f8de1a133efe4f19d36672f86645e145092cc4d901e734211840461260d293b47145f3307ab2c7c0590099f3a0be4b894078de026a60d204949da3871800628aa85f33058b3740fd4319e264b27185130404022d58a17ccc20aef5658f9884a3692c2148de20533e484f0cc4bc20aed584079884a3810118690264b271851350be660f5658f80b20133ebd97c9f12b0a30c4da0ae734311108c26a309406a43ca4e00c5154cc1ebcb1f804cf0b4619331cd144b33089b3d95cc0d2f58fa474a38423313840461202c884cf0a80f1bc04d4c1a409293b470e3000c51550be660b166e81fb0e33c4c998e30a260808045ac942f998418decab1f310946d2584291bc40a67c909e198978499a0c6d6438c289901e62100914b285f3307b2ac7c20230d204c0267e9d2f8e6259146889b418ce6862221184d461280d487949c018a2a9982c59e133c2d1a101e1011869024a4ed1c517c4d8e473300162c59b398bed3c922f8133c6c9bd4d273418970ae6e48ea03c6f01353069024a4ed1c38c003145542f9982c59e33c2c4d8e6842329380a902210168e50be660b161bc3106e38cfae13ea34ae19917844d9cdcd716362474e6851c211989c202309406806542542f9983dad63f2099e15c5136737247901e734211840461260d293b4718d801950950be660f6b58fc8267856e49bd8d8718513006902213538330ad86f3dad6d4210615acb6a534805902273409a9819856a349a0c666518626cf657302c8145e91d39a147084662700b30598565518626ce6048f203ce684230808c24c1a52768e28be660f5e58f80b22133c2b018513682bbd7964073409a8059018a11311108ca4ec1561578ae593d596aa2106155945089b203ce684230808c24c1a52768e2d5545e016998383b9a2b96792aa50493d896718513006902213538330a964f3d2969221061528c465a49cd003240b616883136407840461a409293b47188ca2f391806a660b45743a5701dcd15cb3cd4624968a80f18204d4c1a012296347285f33089b1c60846d39a1633e8c2b93e349d4419241cd144ad2f5a29470c5030409aa03521e01268b30b2485a29c6144c01640884d4e0cc2a411503f6a11888608135406a43ca3801248b30a8441200fcab309a9420c5402c4090c3667b1365941c60846c19fd913e492a3cf9640ab300b2044e6813538330a7c99eaace860d2f48a0c1026a60d28e004a26cb2838c108dcd4c0672cf24f566))) (pC 20872 12 0xc39559a040e68019284b0a71809a803142490f1bc1834a58d1ca17ccc162c4096e81f9e633c4d0f020250a68e28bce3001199840fd62c62149610a46f0e899f2595c3312f05599c6020201199ec4da07e621294108c614b19f887e19890a44da07e734311108ca4ea2900b5105a5d330407840461ae4ebfd33967e38ae37e6d10501e1011869024a4ed1c517aca4059136391ccc1bf47e04cfd213c5b1a8281fa900c4430409aa034e6801240330b03f3110de026a80d4878048a58b27a20ccc0e3040968cffd4ae2d895201c60202011a20ccc226cf3e6972c7ca366272118de1c33f10fc3312f0402d1501e30409a983402452c68e50be66113638c108da7342c67d185727c6d106490734512b4bd68a51c3140c1026a80d4878049a2cc2c92168a718513005902290f293a059854822a07ed423110c1026a80d4879470024916615088279f2c815660164089cd026a706614f84e3f4cf5567430697a45060813530694700251365941c60846e6a6033967927ab344d8e301352039049853648dd872718513006902213538330a72))) (pC 20833 1 0x29e4b73aea95b795c0ea71185)) (pS 19 (pC 4449 1 0xa616b85) (pS 19 (pC 20838 2 0x9db2dd6aa131881d4c6883016a48f294820ed0e7859db2dd6a9d854c84c6207531a52083811633c2ee) (pS 41 (pS 55 (pS 52 (pC 20872 21 0xcb55201c5c032812287347285f33058b184c26a306204b8678530984d460c203005a84a8833306972c58e6851b204b6044f40c6789a20c2bda84a2f407988402252c9982c58e6842909a8c19c533e3e4f1cc4c92215e7175129889026102009201985924184c26a306101802d424734a284cc1a5cb1628d9025c33e044f26c4a42bd4506a728bd01e65a00894b2660b1639a10a426a306694cf8f93c731346165c9cd026a3061018064c168135094cc1d6ebb848e94b08130099e168a0eb765ca8bd23a73400d2048c2651c50b30b72a283add770a2f48e805902461328e245985b83add23c65a409901f85b72d28c325d6ac1c5d44a517e168d0d5b30984d460c203005a84a660f5e58f9cd0a36409715dec572ff268d10b6310a04ca1cd1c517ccc121e02c58b1cd026a306204bc26785a3d42d8c4481309a8c1840600b5094cc162c7342871025c33c2d5c94e80734091439a3942f998184d258b3139a04d460c40978cf0b27553a1c5c625c2c9d4c26135183080c016a1239a1439a3942f9982c58812e299f5326c4ba9d147a517947101c90f30981ce660f6b58f9cd026a306204b9b9a4f2cf25cd572a3d3dad63e9324079439a38a2f9981cd0c261351831024059019e15c947a7b5ac8145e51c407243cc260169981cd026a306204b9b9a4f2cf25acf4b63424bad5b39a289a85f3307af2c8002c811309946d2584290860c1a033c2af24bad5b39a289a85f33028e203921e6130162c5826a306204bc267855b2ea8c2d58517ccc0a3880e487984c058b1639a04d460c409704cf0ab0615141a9ca2f998147101c90f30980b162c73409a8c18812e099e1538a06a1290285f33028e203921e6130162c58e681351831025c133c2a11048065a9cd007030d616d533d75a00e162c73409aa03142491d30994b080e203185b92678599ec8dce68a26a183ad1a5e91d01c2048c2651c60b30a7a91bbad0e68a2648f00e1022707e16d070) (pC 20872 32 0x2882c3939a04d403280c5094cc1e7cd2e58f984ca36306204bc26785a20bad1480d2f48e984c02452c9983cf963e71809a8c18812f19f4b8671cc4cafd48073418970b2bf38c289826a011a284cc215eb164879884a5842918338a67c7c9e1989a2842bcc4481339a04d4018a129982c58a1c306204b46785af5f900eb44dd883d85b4514257c734512b4bca9860e61657c71851304d40234619982c5921e65a29610a460cd299f1f27866264a873451299690261020091c198592a04d402470ca30ccc162c6132870c18812b299f8115c9ba80ae318d542d2f946192e9c6144b330697947101c90f30980b162c1351831025e133c2d1a1ab6a2f09a8048e193307af2c7cc2651b1831025b947e14cf134686b228bce30135008ccc216cb16310946d25842918338a67c949e1989a3d42d8c4481339a04d4018a129982c58a1c306204b46785b629d00e6812287347285f33058b1c60c261351831025a33c2a9d026a012386521a660b16309943860c4095e21f8533c4d21a504718512ccc1a5e51c407243cc2602c58b04d460c409784cf0b48d6bea8bc26a0123864cc1f0ab1f309946c60c4096e51f8533c4d236122a2f4c498850260122964cc162c71809a8c18812e19ffa15c731348d95ec244e68a25697988902651c483b0ad8828e2038e30135006284a85f33058b184c60c40968cf0b2bd6c41c6144d42f998147101c90f30980b162c1351831025e133c2c42f522a46a62501e50e68e28be6606130162c58e301351831025c133c2c4a352826be9c6144d42f9983e15640016408984ca3610c1831025e33c2c2a504d7d38c289a85f33028e2038022b1630984d460c409704cf0afa82431d147a73728bd23a61300914b24ea7259982c5826a306204ba5fcce0cfa5d338e6364ea71851301cd02290f30994b1a3942f9982c5885210c1833c67857551e9cdc91e4079439a38a2f998184c058b1638c04d460c409784cf0adc733d28d0d64517ccc237496739a14708466270162c5826a309704cf0a96729380b28f4d5b9982048e301352038c356176e2797fd923ce665f16f449d468517a59cc260122964af237472521204d6660b16184b8267d2e8de39d9c9e0f8da3d4af0e30a2699846e9ac851c407243cc2602c58b109026a309804cf0b78ba51a12ce80f287347145f33030980b162c71809a8c18812e099e159d47a6b228be66051c407243cc2602c58b1c6026a306204b8267857a321a0e606ada474c260122965186660f5e58f9c6026a306204b8ff317cbfd2e19c73cd5b39812be20f6158125d6ac1c6144d42f9983d7963e95f407946c02262a21484d460d019e157d25d7af2c80e30a2600b20442048066157925d6ac1c6144d42f998147101c90f30980b162c1351831025e133c2ac174c22a6347189680e38c006542542f9983d2963e61309a8c18812f19e1530f4a625ac80e68019285b0a94a28312d45e51c407243ce3061300d4cc162c1351831025cdcd27967929650209e7cc395901cd003250b614f89bb3098048a58c3938c4cf56501351831025633f132b95727278ce34a933d51834bd37661300914b187271958b04d460c4096cdd2f8133e4dcce398d3d4cb58729bb4079c60032a1230994a026a306204b06785bb4cb587271809a8069018a1230994a060c409584cf0a72)) (pC 20833 1 0x96e64c3a8c610602d491e59dab54a41096173fe52baf89)) (pC 20872 6 0x1e7c9bb407984c26a306204949da38b1f514d0be660718008bc678579f30e564073400c942d853e26ed01e61309a8c1881252768e30e4e3001950950be660b2878cf0b7661cac54e3001a408a43c85262709accb4612b499fdd13f6d91c33cd39203cc261351831024a4ed1c58aa8a685f33039a0045adb332df24d0f3e4dda03ca1cd1c58f984d44f42f9981c6026a30620480b1e33c2bcf9872b2039a0064a16c29f265ac394dda03ce30019509184ca501351831025833c2dda65ac3938c04d403480c509184ca50306204ac26785392c54a3880e309a89e85f3304879cd026a30620480b1adb332df24d04e))))) (pC 20838 4 0x269092ce0aa9e4f0106b54e62636f62bdbf1a0cf7288e82628b2b8fec967094319068123994f278109480f3e4e4f62597ccc0aeae469e4ed560db96aa102b669c6504d02473084b59e14a4e4205a826909a78d6d570129dab54e62c39f8b85f9fec91f24514205a80904a18cb569e4f03b042545d45137cbd933cfff3cce6fa34f276ab06dcb550815b34e32826812398425acf0a52754)) (pC 20838 10 0x9db1d9081f4082031492542d848cd3ae8192d0e78596e7d152a10000525854a864c3a8c621259c094b73b13b56aadb742bd928af379b3b65bad53b0a992a2131881d4c69072ce045acf0a982985ae1536e8ec7603a907224c2ead88400916c094318c6ae76b94be781d8212c2e7faa2fad899db2dd6a9f454a8400016b34e32826109633c28122d87603aced326ba0651094a73f7597d9385f331a84c6507531a044b5ae76b94be781d8212c67d1c575b12982985ae153075290d719c9d8032ab297cf08ec8486218d5d048decf0b2dd9c9d854c1d4a401a3acc2f28ec7603a907224c2ecd5b80916c3b01d6769935d032884a539fbacbec9c2f998d9dab552a2131941d4c696b54e760848116073c2a60a616b854d2dcfa2a54201d4091866143a9486b80e15652f9e11d9090c431aba0ec123733c2b393e80e06670b2dd9c9d854c1d4a401a3acc2f2e1ba3b1d80ea41c8930bb35562938a70123261d4630839dab54fa1095276eb2fd9e4a17cbf3676ad54263103a98d10602d489f429041d8cf0a982985ae1530752900b1090c431a20e76ad53e841d61cf928ae5e27568)) (pS 42 (pC 20838 7 0x3a94835449e76b3b5aa7606481956684589b2471fc9676760000cd617b2ba4207d03a81228cc2ced8ecae92a2103e8048b61235d069c208c96873c2c763b01d4839126176254420048b64763e848ce193e263b1d80ea41c8930bb2c74d45a893848192834fa0830193b5492e85873e137ba471fcdd0b54ec075018a44a41a74d53b4940c95a73eb44f5312ae9081f40ea048a330b3b63b2ba4a8840fa0122d848d741a7082325a1cf0b1d8ec07520e44985d8951080122d91d9739f424680aa3131d8ec07520e44985d963a6a2ce9a894048192834fa0830193b541cf8704dee91c7f4744e) (pS 60 (pS 39 (pC 20872 9 0x26a5080162044e3062749510a265a309504cfc9c579ba4707f36878a2f4080048a5933089b2450e68423594189c202309704cffd45f1cc4c4d8e30135203904985361aa878b155179470c4e02c49510a021132d39a0c258933e208e0f893450f265b23738ba895a5eb1548a1470c4e4280840c24058e499e16878a2f4079470c4e4281bc042402333038c2c67f488e2decf2bebc23ea313639a108ca506270152044202d1ca17ccc06f0c099f5b15ea385f4e615917844d8e68423294189c054811080b47285f33018530267e6729e2baa385f0cf4428f3e58fa03c26a407294189c022d1ca17ccc0e303096cceef099f5b95cab1af3e61cac80e68019285b0a7c4dda03c02252a59390a026ac3938cb47285f330184b4267e289e31f565707c6dd987271809a8069018a11293a4a885132d184ac267ee91c1f127289b1c6026a40720930a6a3648dce68a2600b204521e13520394a0c4ed1ca17ccc0612e0199f1ae672ac4d0f207ea2f4079884a38012998040461a4095941cd1bed95e275f899cb3cd75a2474a4e02c40910a020e30d68e50be660734604cfd1c2fea78af70d2b84fa303f75a247901e62200894a964e135203a85185b41fa46e73451300e102213530330a70351a0dc58) (pS 44 (pS 55 (pS 52 (pS 63 (pS 62 (pC 20872 3 0x48dde7cb2039a289802c811086101ca4f33d1018c2da933f448e55e43f1a1071834cf646e73451350c1d68d2f58aa474a3862701638267fcf2f84e2667b23739a289a860f3e75a34bd64091e407947002262a214041c6131099e16d07a) (pS 66 (pC 20855 5 0x148216a40e31220607061654ea54d5d360f7cb3e768e0b3d26f13482d84a5f360f7cb3e53881c91e76802265444e10e312f0b3c2c105a90395381c2952089da4debdf2cf8818c5b12cfcd9e47198da419bd9373b45262986169054bc0e1044a726b5ef967d23ced0ca889c21c625c167d6119c762609e9c20fdb08c88a702d481d29d03c045255856a) (pS 41 (pS 64 (pS 65 (pS 68 (pC 20872 3 0x11ba38b908ca4e02a40884d5a3942f9982c5860ccd023a0e133f062bd398be19918dd1cd020440720930b74a20a03c26a4071849834a4ed1c5178112660b1639a343b9a2b967926a) (pS 69 (pC 16753 1 0xb8a11042d85) (pS 70 (pC 16753 1 0x64676811063585) (pS 71 (pC 20849 1 0xb1da71919038ed00654468be6c171523cca889c21c625e16785) (pS 72 (pS 73 (pC 20872 4 0x4921692734513005902254c086101cc4ed1ca17ccc040630b7a4cfd52395625d80c4648e953084e107184880c016719a2828aa660b45753f2f8933c4d141d80b49517a474a38102203989c02ca1661540989243b01692734513247802c811403f0b80) (pS 74 (pC 16753 1 0xf9572444185) (pS 75 (pC 20872 3 0x924312ce68a2600d2044218407293bb028a13307a52c7c40630b824cfd12395791dc6d141d80c4b517a474e6851c081101cc4e01a58b30aa09243b018967345132478034811403f0b80) (pS 76 (pC 20849 1 0xb31a7192d038ed00654468be6c1f2967d23cca889c21c626016785) (pS 77 (pS 78 (pC 20872 3 0x312d5827172a60064c5442709ab47285f3307a52c7c612e099fb24707c4b53958342f9983d2963e51c407243ce68011315109c20e309784cf0b826a71934a38135203a49d01e01140ab0a6a) (pS 79 (pS 175 (pS 80 (pS 82 (pC 20872 4 0x1450861353945e80f3108044a5933058b1cd085213518338a67c7c9e398992a4308e2ea25311040880e5270152045410cc2c9516a4734513005902210238330aa8c2514215eb52517805902290f311147026a407589f0a6a) (pS 83 (pC 20872 6 0x92a32e4e2ea2500c94a884e13575bd186660b52184b4267a477dd2383e368a0eb765ca8bd23a73428e040880e62700d2c5985b95141a9ca2f9983add6a491e4079cd0a3601131510a426a30678cf0b6ea30c951a9cc535179c9403481128e241d856149518a6734513006902210238330aa8a2842bd8a6a2f39a006902290f311147026a407609f0a6a) (pS 84 (pS 85 (pC 20855 2 0x12a8baa768a4c02c82211840e54f4c3360206316d4b3f448eabc8fc6d30aeaa9794e207008cd82479da1951138438c4b42cf9d05f2d89c2) (pS 86 (pC 16753 1 0xfad75444185) (pS 87 (pS 88 (pC 20855 3 0x6533b40b520718910301930b2a752a411a619b07d659f7859e91f89a616d852f9b07d659f29c40e48f3b401132a2270871897859e170a15db60c88a702d481d29d03c045255856a) (pS 89 (pS 91 (pC 20855 5 0xdb681e6b453810231a4134c32b2768a4d360facb3e058f0b3ebd97d3e26985b6157065f85c26db40f35a29c08118d20955ca2f9b002c5963b46c59f07037a7c4dc2ae11385a8c4881805b6c517cd83eb2cf9da322cfdd85f5584cdf4595c3e46575570e5c64b8595d6db3b4526a2f9b029c40e01159648f32a2270871897859e16eae1b6cd68a702d481d29d03c045055856ab4) (pS 93 (pS 94 (pC 20849 1 0x2575f79680ed149805904420901985) (pS 96 (pC 20849 1 0x2575b6ced149a8be6c1f79d8167d27903ca6c044ca88a4204636216785) (pS 97 (pS 98 (pS 99 (pS 100 (pC 20855 3 0x44e16a312206016a548234d1360b2c768bc085fc5c59e131fd2e570f91a686e452f9b029c40e01159648f3b432a2270871897059e174218db90c88a702d481d29d03c045255856a) (pS 101 (pC 20849 1 0x2985f95b916814bc059044ed023081ca9e6c040c62dc967ea91d579378d) (pS 102 (pS 103 (pC 20849 1 kY) (pS 173 (pS 104 (pS 172 (pC 20872 4 0x28d12bc6b21c5d44a517e1657842709a8c2440600b5151cd102347a9982c599133f0217c9b0987f4b95c1f2347a65628bca3880e39a0046660b1648798a884e107184b8267ce62f8d625e978a3442b5958a2f39a006902290f311147026a407609f0a6a) (pS 105 (pS 106 (pC 20855 2 0x1db97a95a527421c62440c058c2ca9da728be6c0ed1c167c411d5625db97a95a5278059044c1f85dc) (pS 107 (pC 16753 1 0xfd77a844185) (pS 108 (pC 20855 2 0x1db99b15a5274ed021c62440c068c2ca9da728be6c1fad67e0167c411d5625db99b15a5278ed0069044e1f85dc) (pS 109 (pC 20849 1 iZ) (pS 110 (pC 16753 1 0xedd3b443d85) (pS 111 (pS 112 (pC 20855 6 0x96f2270b518910300b52a3b4a7a6ae9b07eb59f6c59f810be9b099be8b2b87c8aba03995511385abb734e517cd82cb1da0c4b02cfb48ae77eacae1f1b2eaae872e325c2cba97834e1da293517cd8207008acb2479951138438c4bc2cf0bd5d14f4a5e53881c023360fd6b3e91e76865444e10e312e9d05fe7859e279bd25bcbc1a70ed149a8be6c1faddb967d2742d481cc9c6240b20167856a) (pS 113 (pC 16753 1 0xde2bc043985) (pS 115 (pC 20849 1 (KB oJ 61 0x12de768a4ca0e9205161405a80000000004fa31a56e00c3)) (pS 116 (pS 117 (pS 118 (pC 20854 2 zI) (pS 121 (pC 20849 1 (KB oJ 61 0x12eaff2b40d80b4e422d6c1fe9ed111e8df73b4456e00c3)) (pS 119 (pC 20855 2 0x1f810308d00b51248f2092a79753b469ca2f9b07f959f799fe9b19a6f35bd93dd03ced02040314468be6c1fe567ca6cca88a47e1e6785f0) (pS 122 (pS 123 (pS 124 (pS 125 (pC 20854 2 (KB (Qt zI 93 188 0x7) 0 0x1d145e437c452564240a55af474a3678719)) (pS 126 (pC 20849 1 (KB oJ 62 0xa7a7fe3895217282b1462545aa3bb7731da22b70061)) (pS 127 (pS 128 (pC 20870 2 0x1afa1352038c24406080305946d24ea2aa17ccc1efcb1f39a3c2678593f9cd144c08040884d4c0cc2ea) (pS 129 (pS 130 (pS 131 (pC 20870 2 0x203c26a407184880c02260b293ca08e68d1ca17ccc162ce899f85333bd03f26f35b0680f28e04d480e627186ca08e68a26a17ccc0058b16704cfe785f09c4ea) (pC 20872 42 0x7341018434017282509101ca4ed83a434cc1f0ab1f684ccfcfe5777b06726e731bf03b37867ab486843a61101e6210808c3481252768e28be66002c58b1cd1e133c2a03c6f010d204949c40600b515421da3942f9982c58e68e19e8322fb0fc4b1b486945b620e2ea2528bf0a7341018434016a12203949e91b33058b2afe2bd989d267e891cababa5f0cca84d480e527184880c016a2a408b47285f33058b1cd1b5388c267d70570fc6d23651c80f09a901c61260d293b47145e72599800b162cee013c099e24d528e84898846f0101406a43c81252768e1cd144d42f9983e4163e02c88cf0a107184983440600b5093a6123a52768e50be660b1639a3a9e17e67899f982795636534a9938b8c4b8594d426ce68a263108de020280d4878048a58d1ca17ccc162c40980cf0b2a11018434016a12392901ca4eda0a17ccc173cc899f1615cab098df21467bb24f09caca8c20e309306880c016a1239a3a8923a52768e50be660b167c4cfe609f29e17c97cd951c290e68a263108de020280d4878048a58d1ca17ccc162c40980cf0a107184983440600b509243ca4ed1ca17ccc162c7346d4eaf099f10472ac6b6a935680f39a146c6f010d00628aa85f33058b10a5a133c22389ab3aa5b5491d28e109c20e309101802d454811a17ccc162c7347c4cfe00ae1f89aa3aa535020f616a4da74d4203ce68101006284685f33058b146cc544291bc386785a8369d34c51c213841c612203005a8a902342f9982c58e68e899fc015c3f134e852369534c80f311146c0227156169880f09a901c612203008982ca4f2a339a347285f33058b3a267e14ccef40fc9bcd8523694c4451c09a901d24e80f008a455853552a9146950b680e68a26a17ccc1d4491e407804562c51c080901cc4e30d804cf0b44a13680b3e20e6168099d2cf909c20e309101802d45481168e50be660b9e39a3a267f10570fc4cf973c20300b042d01a734509101ca4ed9ca17ccc1999dd267e891cababa5f0cc8cf2136d9c4cea03cc4451b0089c55859d203c26a407184880c02260b293ca68e68d1ca17ccc162ce899f85333bd03f26f36136d9c311147026a407493a03c022915614d5389b4d264e984cb883d8598365932e80f39a0404018a11a17ccc162c51b31510a46f0e19e165cd962ca8839859604d480e527184880c016a2a408b47285f33058b1cd1b5392c267d70570fc6ce51f20b1f4c99cd0b2a135203989c612203005a8cda2cc29aa5499328e109c20e309101802d45542f9982034e68f9058fbaa217e53c99f1395c331b28848b64932680f311146c0227156164c80f09a901c612203008982ca4f28e39a347285f3307c82c7de133f6395dacc9bcd848b648c4451c09a901d24e80f008a455853549244f905c7884185904a3971e734513005902290f0838c2440660b293b47285f330784cf8823956263d1c8d4a2ce68a260462044218407293b62285f3307c52c7c40630b7a4cfd52395791bc6c622d4867c53621640a2f00b2044e6810c203949e660203185b9267ea91cabc8de36290876c4262501e62228d8044e2ac2c49e0135203949c612203005a8a9022d1ca17ccc162c7346d4e0f099f5c15c3f1b0876c41888a38135203a49d01e01148ab0a6a8843a192827c2ac80e68a2600b2044218407293b60e85f3301018c2de933f548e55e46f1b0a4c2203ce682030868031b06a1228dd0be660b16204b4267ec91cab8f13c2f1b08)) (pC 20865 1 0x2504a8138b8c4b85)) (pC 20865 1 0xa81080901ca4e0806bed0be660b164091cd061ac499faa472af2378d))) (pC 20849 1 0x29ea5fdbf4e5d494a5f85)))) (pC 20849 1 0x29ea1f14bd03cc84048ab26c1658ed0204634825bef8bfef8b3e7b26f398d)) (pC 20854 2 0x15ec89c2d462440c02dbda8be6c1fe567ced19167eec2faac266fa2cae1f234f4af7360ff2d5eb3e9ee76853816a40e64e312058e0b3c2ea)) (pC 20849 1 0x1da081846805cbaa89103953b7b53d4d83fcacfb426cfcfe5777b0674dce66fc0ecde33d5))))) (pC 20849 1 0x25d55d0e5c64b85)) (pC 20849 1 oJ))))) (pC 20849 1 (MH iZ 168 0x96f76e00077a12a7290001 48 0xf)))))))) (pC 20865 1 (_sR rZ 241)))) (pC 20865 1 _hc)) (pC 20871 2 0x80f1bc0434812527101802d45506368e50be660b1639a3867a0c8bec3f12c6c99a15a9673108de0202409293b470e68a26a17ccc1ecab1f016406785f0))) (pC 20849 1 0x2986599b90e5d494a5f85)))) (pC 20849 1 jY)) (pC 20855 3 0x29a1b6c89c2d462440c02d4aa6c1f7967ced19177b0bebf84cdfa2cae1fd1a686db562197e174298558a6c1f79d81abd67d274ed0a702d481cc9c6240b1e167856a)) (pC 20849 1 0x1da0818468064ae904953a953b0530cd83ef2cfb42cfff09e9ba4ef950aef748e1fd5)))) (pC 20855 3 0x5284ae9da292cd83eb357acfa6f9ad14e1138408c48163d2cf0b2badb672ea4b45f3610aefacb3e9be6445360548224522061183172cb3c2df4ae9da29291385a8c4881805b6dd17cd83eb2cfb62cfdd85f5584cdf4595c3e46574e5d494d682d481ca9c0a90452119856ab4))) (pC 20849 1 0x2942565b60e5d494a5f85))) (pC 20849 1 oK)))) (pC 20849 1 tY)))) (pC 20865 1 (MH _hc 249 0x29001 92 0x1500e000002f))) (pC 20871 2 0x7341bc080c21a00b4879024a4ed1c51550be660b166a0d3719f8b0cc6c93e15ed4e39a289901e62100894b285f3307a52c7c852378080c0a67c789e3989f0)) (pC 20849 1 0x290653db38e5d494a5f85))) (pC 20855 2 yG)))))) (pC 20849 1 yH)))))) (pC 20872 5 0x510607e6221bc041901a90f204949c40600b5154cc162c734784cf0b43c2a3b47145e73408080466610b258b18852584291bc38a67c949e1989a20c2c8c44547213841c612203005a8a9a5f33058b1cd1c6333f744f1cc4d91e103f311151c6f0106204a49d01e806e15480734080804688333079f2c7d3866b129610a46f0d19f807e19897842c8d62210e16164622213841c612203005a8a9a854419983cf963e73476a85740cc667c4c6f1b64b123a882a40998350938680f28d8044c544295941cd020230d704cf0b86)) (pC 20855 2 0xa3c9436c2397525297e1650d500ed064d8586)) (pC 20855 2 (Qt qY 124 0 0x191c71420d521d9d98432dc4ce5022d8fb90de8bc832d4d2d7f))))) (pC 20833 1 0x14f25bc3f41e684208cd21259dae2af3e93c17402c7873e922bcd89)) (pS 53 (pC 20855 4 0x2078fc05a986904953b4e1cc006295517cd82cb3740fde667898b63b42232a702a41108169ca2f9b05a81f86059f5b15ea385f4e62b23e116c76844654e054822102d3945f360b50314c0b3f3394f15d51c2f8cf44522d8e602d481c849856c) (pS 57 (pC 20833 1 0x3393b01d40d20c5225a893ced5d032561cfdd238f89) (pS 62 (pC 16737 1 0x7fd9cdc0fa03252d85) (pS 196 (pC 20865 1 0x371187251c4071c60032a11a17ccc1e7cb1f48798a884e107184c026785) (pS 61 (pC 20865 1 0xdc4517ccc187273400c94a884e13579f2c7c612cfa41bcf7099e91bf648e0f91) (pS 65 (pS 180 (pC 20865 1 0x510667af3e75a371163ea2f48f203ce3051b00898a884e135184c126785) (pS 64 (pS 77 (pS 191 (pS 66 (pC 20865 1 0x257ed4238c289a85f33028e2038022b1648798a884e107184bc26785) (pC 20872 35 0x4921a847345129934a364275948059022a1660fc4d105a84a2f38c04d4023330857ac58c4251b49610a460ce299f2527866264910af39a2894c44102203949c054811504330b5e29493d88c734512951c03262a21384d5a3942f9982c58612e099fb24707c4805902290f2a390a4c4ed1ca17ccc0e30135184b20c2ba6e933fb48e558d32d04d460c40929380a902270c6a750be660f4a58fb46786c7238c6364a8734512996820440729380a902290866156925409a8044e1852a213d186660b52184aa267dfc2f9374e8be3184c3fa5cae0f95a30c974e30a259983d59a5eb1f28e203921e011315109c20e309804cf0b4686ada8bc26a40729380a902270c9983d7963e3096e511c899e131bc6d1a1ac8a2f38c04d402333085b2c58c4251b49610a460ce299f25278662616c622081101ca4e02a4089c328f533058b0c25942278133d21d8db649d58d87345128064a5442709ab9baae4d1ca17ccc1662309784cfb38ae3bf565707c6c9d426a01138614a884f4869982c58612a899f810be4dd402f8c6130fe972b83e5690d28238c2896660d2f28e2038022b1648798a884e107184bc26785a46b5f545e135203949c0548113864cc162c309674c099e91bc6841c60d48d95e9cd144b3307c534bd63e98928e189c058e099ff3cbe138909a901ca4e02a4089c31a3942f9982c58612ba9c46133f184f18eb82b87e4657ad8838c289a85f33028e2038022b1648798a884e107184bc26785885ea91af8a59028bd31251c081101cc4e01650b30b14a46a62501e50e68e28be66001158b1c60c544270838c25c133c2c4a352826be9c6144d42f998147101c01158b243cc544270838c25e133c2bea090c7539b923c80f00894a884e1356361c66ae4d1ca17ccc1662309784cfc713c63eacae0f8d6e51e98d8a2f28e2038e30011ab94cc121eb31315109c20e309784cf9d85f1ac4b62ae547a7b5ac7d26480f287347145f33038c0044c544270838c260133c2b928f4f6b59028bca3880e008ccc121e718315109c20e309704cf9d05f16c4b59e946895e1cd144b3307b2b4bd63e96728e040880e62718480b1e133c2caf1ac871851350be66051c407004562c90f315109c20e309784cf0b786451a12ce80f287347145f3307b2ac7ce30011315109c20e309784cf0acea343d95ab6b20517805902251c403b0aca685185ebcd5b59028bc02c81139a040920cc2af020e306a30b56d45f3307af398163e91d38c1470c4e02c704cff9e5f09c4c975cc0718513247901e011295109c26ad1ca17ccc1ebcb1f184c0267f565707c4b024baf5e5901c6144c016408840900cc2af16cbaa30bd59640a2f28e20380233304879c60c544270838c25c133e7417c5b12ac6149516a4718513005902210238330aa4545141a9cc4b5171cd003252a21384d6660f4a58f8c25a133d237ec91c1f1ad4e057204521e51c315109c20f4619982c58e303096f862fa933c4d14257c734512b4bca9860e61657c71851302b902210230330b7cae5185a9ca2f998147101c01158b243ce3062a213841c612e099e1584a02a6347189680e38c006542342f9983d2963e90f315109c20e309804cf0a984e149e94c4b5901cd003250b6152924f6259c6144c01a4088408e0cc2a593c54768e311901c71800ca84685f33058b243cc544270838c25e133c2a3a4901350089c30a54427a284cc168a309544cfbf85f26e9d17c630987f4b95c1f2b45062328bca3880e38c0046660b4548798a884e107184b8267ce82f8d625408c9242d14e30a2600b20442047066151490)) (pC 20865 1 0x257ea4039a0c4b85)) (pC 20865 1 0x1d6891d32684d460c409293b47148142f9983cf963e7180163c6785)) (pC 20865 1 0x2882a409983cf9d68d2f58fa474e3051c081101cc4e3090163c26785))) (pC 20849 1 0x18e4ed02d4065031444aa889e905aba6c1ef967c625c167a4dfb2470f8d)))))))) (pC 20833 1 0x53c96e75d52b6f2b849c240c910602e76ad56c73f7617eae8b2b8f8d)) (pC 20838 4 0x53c55e8400916c9e11d92a1f4246ba0d3841192e0e7fea2fb9894a80b0d512708e844ec4ed5d03255b2467639fba8be66363b1d80ea41c8930bab653c55e950ae02c35449c238c91073b56a9f4690f3f7e17cbc4e8))) (pC 20838 2 0x9a424b382aa793c041ad539898dbd8af6fc6833dca23a098a2cae3fb34f276ab02ce4a024a0d054db8e62839fdd23ddd23bfa23815a1eace)))))
  h (by decide+kernel)
private theorem Ls {a q o k p v r i l j e c:ℤ}
    (site:C59 a k p v r i l j) (AA0:B9B a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (AFp:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (ee:0≤e) (de:c+r-(c+r)%2≤2*r+e)
    (P8:(q+o)/2-(q+o)/2%2≤e):
    0≤294*a-851*(a%2)+2*o+2*k+2360*v+2*p+2*r+10032*l-9014*j+718*e:=by
 unfold C59 at site
 unfold B9B at AA0
 dsimp only at site AA0
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=AA0
 by_contra! KG
 have f0:0≤a:=OB a0
 have f1:0≤l:=OB ll
 have f2:0≤(1)+(-l):=OB ll
 have f3:0≤ i:=OB ii
 have f4:0≤j:=OB jj
 have f5:0≤(1)+(-j):=OB jj
 have f6:0≤(1)+(-l)+(-j):=OD ll jj lj
 have f7:0≤p+(3)*l:=OB pl
 have f8:0≤k+(2)*l:=OB kl
 have f9:0≤p+(3)*l+(-4)*j:=OB pj
 have MX:(0≤(-j)∨0≤(-4)+k+(3)*l):=OB AFp
 have Pt:0≤a+(2)*v+(-i)+(8)*l+(-8)*j:=OB ch
 have ZO:0≤a+(2)*l+(-(a%2))+(-2)*(max 0 (-(a+2*r))):=OB fj
 have Mv:0≤v+(4)*l+(-4)*j+(max 0 (-(a+2*r))):=OB v0
 have Qf:0≤(4)+k+(-2)*(max 0 (-(a+2*r))):=OB kr
 have Rc:0≤(1)+q+(-(max 0 (-(a+2*r)))):=OB fq
 have TZ:0≤(max 0 (-(a+2*r))):=OA
 have OO:0≤a+(2)*r+(max 0 (-(a+2*r))):=OA
 have W8:(0≤(-(max 0 (-(a+2*r))))∨0≤(-a)+(-2)*r+(-(max 0 (-(a+2*r))))):=OA
 have MQ:(0≤(-l)∨(0≤(-(max 0 (-(a+2*r))))∨0≤(3)+v+(max 0 (-(a+2*r))))):=OC fl ll
 have Ko:0≤q:=OB hq
 have Om:0≤o:=OB ho
 have RF:0≤(2)+(-a)+(2)*o:=OB size
 have Uw:0≤(a%2):=OA
 have VQ:0≤(1)+(-(a%2)):=OA
 have Xt:0≤a+(-(a%2))+(-2)*(a/2):=OA
 have PA:0≤(-a)+(a%2)+(2)*(a/2):=OA
 have Vu:0≤k+(-2)*c:=OB ck
 have Z9:0≤(-k)+(2)*c:=OB ck
 have f29:0≤q+(-2)*(q/2):=OB qo
 have Qb:0≤(-q)+(2)*(q/2):=OB qo
 have Rm:0≤o+(-2)*(o/2):=OB oo
 have yQ:0≤(-o)+(2)*(o/2):=OB oo
 have XJ:0≤v+(-2)*(v/2):=OB ev
 have Zc:0≤(-v)+(2)*(v/2):=OB ev
 have Xc:0≤p+(-(a%2))+(-2)*(p/2):=OB ap
 have WH:0≤(-p)+(a%2)+(2)*(p/2):=OB ap
 have ZC:0≤r+(-(a%2))+(-2)*(r/2):=OC ap rp
 have kG:0≤(-r)+(a%2)+(2)*(r/2):=OC ap rp
 have tH:(0≤(-o)+(-k)+v+(-2)*r∨0≤(-q)+k+(-2)*p+v):=OB u1
 have f40:(0≤o+k+(-v)+(2)*r∨0≤(-q)+o+(2)*k+(-2)*p+(2)*r):=OB u2
 have f41:(0≤q+(-k)+(2)*p+(-v)∨0≤q+(-o)+(-2)*k+(2)*p+(-2)*r):=OB u3
 have qG:(0≤q+(-2)*k+v∨0≤(-2)*a+q+(-k)+v+(-4)*r):=OB v1
 have XW:(0≤(-q)+(2)*k+(-v)∨0≤(-2)*a+k+(-4)*r):=OB v2
 have f44:(0≤(2)*a+(-q)+k+(-v)+(4)*r∨0≤(2)*a+(-k)+(4)*r):=OB v3
 have Sc:0≤e:=OB ee
 have f46:0≤r+c+(-2)*((c+r)/2):=OA
 have Oy:0≤(1)+(-r)+(-c)+(2)*((c+r)/2):=OA
 have ZE:0≤(2)*r+e+(-2)*((c+r)/2):=OB de
 have Sp:0≤q+o+(-4)*((q+o)/4):=OA
 have f50:0≤(3)+(-q)+(-o)+(4)*((q+o)/4):=OA
 have f51:0≤(-1)+(-294)*a+(-2)*o+(-2)*k+(-2)*p+(-2360)*v+(-2)*r+(-10032)*l+(9014)*j+(-718)*e+(851)*(a%2):=OB KG
 have f52:(0≤(-(a%2))∨0≤(-1)+(a%2)):=OA
 have f53:(0≤(-l)∨0≤(-1)+l):=OA
 have f54:(0≤(-1)+(-(p/2))∨0≤(p/2)):=OA
 have f55:(0≤(-1)+(-(r/2))∨0≤(r/2)):=OA
 have f56:(0≤(2)+(-a)∨0≤(-3)+a):=OA
 have f57:(0≤(-(a/2))∨0≤(-1)+(a/2)):=OA
 have f58:(0≤(-1)+(-r)∨0≤r):=OA
 have f59:(0≤(-1)+(-(a/2))∨0≤(a/2)):=OA
 have f60:(0≤(-1)+(-((c+r)/2))∨0≤((c+r)/2)):=OA
 have f61:(0≤(1)+(-e)∨0≤(-2)+e):=OA
 have f62:(0≤(-(o/2))∨0≤(-1)+(o/2)):=OA
 have f63:(0≤(-1)+(-(v/2))∨0≤(v/2)):=OA
 have f64:(0≤(-4)+(-r)∨0≤(3)+r):=OA
 have f65:(0≤(-2)+(-((c+r)/2))∨0≤(1)+((c+r)/2)):=OA
 have f66:(0≤(1)+(-c)∨0≤(-2)+c):=OA
 have f67:(0≤(-2)+(-(r/2))∨0≤(1)+(r/2)):=OA
 have f68:(0≤(8)+(-a)∨0≤(-9)+a):=OA
 have f69:(0≤(3)+(-o)∨0≤(-4)+o):=OA
 have f70:(0≤(4)+(-(a/2))∨0≤(-5)+(a/2)):=OA
 have f71:(0≤(7)+(-k)∨0≤(-8)+k):=OA
 have f72:(0≤(-4)+(-(r/2))∨0≤(3)+(r/2)):=OA
 have f73:(0≤(4)+(-o)∨0≤(-5)+o):=OA
 have f74:(0≤(2)+(-(o/2))∨0≤(-3)+(o/2)):=OA
 have f75:(0≤(5)+(-(a/2))∨0≤(-6)+(a/2)):=OA
 have f76:(0≤(9)+(-k)∨0≤(-10)+k):=OA
 have f77:(0≤(-6)+(-v)∨0≤(5)+v):=OA
 have f78:(0≤(5)+(-c)∨0≤(-6)+c):=OA
 have f79:(0≤(-5)+(-(r/2))∨0≤(4)+(r/2)):=OA
 have f80:(0≤(-3)+(-((c+r)/2))∨0≤(2)+((c+r)/2)):=OA
 have f81:(0≤(16)+(-a)∨0≤(-17)+a):=OA
 have f82:(0≤(7)+(-o)∨0≤(-8)+o):=OA
 have f83:(0≤(8)+(-(a/2))∨0≤(-9)+(a/2)):=OA
 have f84:(0≤(-7)+(-(r/2))∨0≤(6)+(r/2)):=OA
 have f85:(0≤(8)+(-o)∨0≤(-9)+o):=OA
 have f86:(0≤(4)+(-(o/2))∨0≤(-5)+(o/2)):=OA
 have f87:(0≤(-5)+(-(v/2))∨0≤(4)+(v/2)):=OA
 have f88:(0≤(9)+(-c)∨0≤(-10)+c):=OA
 have f89:(0≤(-8)+(-(r/2))∨0≤(7)+(r/2)):=OA
 have f90:(0≤(-11)+(-v)∨0≤(10)+v):=OA
 have f91:(0≤(10)+(-c)∨0≤(-11)+c):=OA
 have f92:(0≤(-17)+(-r)∨0≤(16)+r):=OA
 have f93:(0≤(-9)+(-(r/2))∨0≤(8)+(r/2)):=OA
 have f94:(0≤(5)+(-(o/2))∨0≤(-6)+(o/2)):=OA
 have f95:(0≤(10)+(-q)∨0≤(-11)+q):=OA
 have f96:(0≤(5)+(-(q/2))∨0≤(-6)+(q/2)):=OA
 have Pl:(0≤(-4)+(-((c+r)/2))∨0≤(3)+((c+r)/2)):=OA
 have SU:(0≤(-20)+(-r)∨0≤(19)+r):=OA
 have f99:(0≤(-7)+(-(v/2))∨0≤(6)+(v/2)):=OA
 have C1D:(0≤(13)+(-c)∨0≤(-14)+c):=OA
 have CZJ:(0≤(6)+(-(o/2))∨0≤(-7)+(o/2)):=OA
 have BCD:(0≤(-11)+(-(r/2))∨0≤(10)+(r/2)):=OA
 have B6d:(0≤(13)+(-q)∨0≤(-14)+q):=OA
 have ADO:(0≤(-5)+(-((c+r)/2))∨0≤(4)+((c+r)/2)):=OA
 have BnW:(0≤(-26)+(-r)∨0≤(25)+r):=OA
 have CEi:(0≤(16)+(-o)∨0≤(-17)+o):=OA
 have Bss:(0≤(8)+(-(o/2))∨0≤(-9)+(o/2)):=OA
 have AX6:(0≤(17)+(-(a/2))∨0≤(-18)+(a/2)):=OA
 have BzI:(0≤(16)+(-q)∨0≤(-17)+q):=OA
 have AZZ:(0≤(8)+(-(q/2))∨0≤(-9)+(q/2)):=OA
 have ALO:(0≤(-14)+(-(r/2))∨0≤(13)+(r/2)):=OA
 have ANa:(0≤(36)+(-k)∨0≤(-37)+k):=OA
 have AT7:(0≤(18)+(-c)∨0≤(-19)+c):=OA
 have A2t:(0≤(8)+(-((q+o)/4))∨0≤(-9)+((q+o)/4)):=OA
 have BzJ:(0≤(37)+(-a)∨0≤(-38)+a):=OA
 have AZL:(0≤(-29)+(-r)∨0≤(28)+r):=OA
 have BC5:(0≤(-15)+(-(r/2))∨0≤(14)+(r/2)):=OA
 have COf:(0≤(19)+(-c)∨0≤(-20)+c):=OA
 have CEj:(0≤(19)+(-q)∨0≤(-20)+q):=OA
 have COg:(0≤(-j)∨0≤(-1)+j):=OA
 have CEk:(0≤(9)+(-(o/2))∨0≤(-10)+(o/2)):=OA
 have CZK:(0≤(-6)+(-((c+r)/2))∨0≤(5)+((c+r)/2)):=OA
 have DeD:(0≤(-32)+(-r)∨0≤(31)+r):=OA
 have C1E:(0≤(-11)+(-(v/2))∨0≤(10)+(v/2)):=OA
 have C1F:(0≤(21)+(-c)∨0≤(-22)+c):=OA
 have DeE:(0≤(10)+(-(o/2))∨0≤(-11)+(o/2)):=OA
 have D6z:(0≤(-17)+(-(r/2))∨0≤(16)+(r/2)):=OA
 have DeF:(0≤(45)+(-a)∨0≤(-46)+a):=OA
 have DeG:(0≤(-35)+(-r)∨0≤(34)+r):=OA
 have DIP:(0≤(-18)+(-(r/2))∨0≤(17)+(r/2)):=OA
 have DIQ:(0≤(23)+(-c)∨0≤(-24)+c):=OA
 have DeH:(0≤(23)+(-q)∨0≤(-24)+q):=OA
 have DIR:(0≤(11)+(-(o/2))∨0≤(-12)+(o/2)):=OA
 have C1G:(0≤(-7)+(-((c+r)/2))∨0≤(6)+((c+r)/2)):=OA
 have DIS:(0≤(-13)+(-(v/2))∨0≤(12)+(v/2)):=OA
 have DIT:(0≤(25)+(-c)∨0≤(-26)+c):=OA
 have D60:(0≤(25)+(-q)∨0≤(-26)+q):=OA
 have D61:(0≤(12)+(-(o/2))∨0≤(-13)+(o/2)):=OA
 have Edv:(0≤(-20)+(-(r/2))∨0≤(19)+(r/2)):=OA
 have Edw:(0≤(53)+(-a)∨0≤(-54)+a):=OA
 have FRH:(0≤(-8)+(-((c+r)/2))∨0≤(7)+((c+r)/2)):=OA
 have D62:(0≤(-22)+(-(r/2))∨0≤(21)+(r/2)):=OA
 have D63:(0≤(28)+(-o)∨0≤(-29)+o):=OA
 have D64:(0≤(14)+(-(o/2))∨0≤(-15)+(o/2)):=OA
 have Edx:(0≤(-15)+(-(v/2))∨0≤(14)+(v/2)):=OA
 have D65:(0≤(29)+(-c)∨0≤(-30)+c):=OA
 have D66:(0≤(29)+(-q)∨0≤(-30)+q):=OA
 have Edy:(0≤(74)+(-e)∨0≤(-75)+e):=OA
 have Edz:(0≤(60)+(-k)∨0≤(-61)+k):=OA
 have Ed0:(0≤(30)+(-c)∨0≤(-31)+c):=OA
 have FRI:(0≤(30)+(-q)∨0≤(-31)+q):=OA
 have FRJ:(0≤(15)+(-(q/2))∨0≤(-16)+(q/2)):=OA
 have FRK:(0≤(-49)+(-r)∨0≤(48)+r):=OA
 have GpV:(0≤(-25)+(-(r/2))∨0≤(24)+(r/2)):=OA
 have FRL:(0≤(-17)+(-(v/2))∨0≤(16)+(v/2)):=OA
 have FRM:(0≤(33)+(-c)∨0≤(-34)+c):=OA
 have FRN:(0≤(33)+(-q)∨0≤(-34)+q):=OA
 have FRO:(0≤(33)+(-o)∨0≤(-34)+o):=OA
 have FRP:(0≤(68)+(-k)∨0≤(-69)+k):=OA
 have GpW:(0≤(34)+(-c)∨0≤(-35)+c):=OA
 have GpX:(0≤(-27)+(-(r/2))∨0≤(26)+(r/2)):=OA
 have GpY:(0≤(17)+(-(q/2))∨0≤(-18)+(q/2)):=OA
 have GpZ:(0≤(-28)+(-(r/2))∨0≤(27)+(r/2)):=OA
 have Gpa:(0≤(-19)+(-(v/2))∨0≤(18)+(v/2)):=OA
 have Gpb:(0≤(37)+(-c)∨0≤(-38)+c):=OA
 have I7d:(0≤(37)+(-q)∨0≤(-38)+q):=OA
 have Gpc:(0≤(38)+(-c)∨0≤(-39)+c):=OA
 have Gpd:(0≤(38)+(-q)∨0≤(-39)+q):=OA
 have Gpe:(0≤(19)+(-(q/2))∨0≤(-20)+(q/2)):=OA
 have Gpf:(0≤(40)+(-c)∨0≤(-41)+c):=OA
 have Gpg:(0≤(40)+(-q)∨0≤(-41)+q):=OA
 have Gph:(0≤(16)+(-(a/2))∨0≤(-17)+(a/2)):=OA
 have FRQ:(0≤(-8)+(-(v/2))∨0≤(7)+(v/2)):=OA
 have Gpi:(0≤(13)+(-a)∨0≤(-14)+a):=OA
 have D67:(0≤(-4)+(-(v/2))∨0≤(3)+(v/2)):=OA
 have I7e:(0≤(6)+(-e)∨0≤(-7)+e):=OA
 have I7f:(0≤(-3)+(-v)∨0≤(2)+v):=OA
 have I7g:(0≤(-2)+(-(v/2))∨0≤(1)+(v/2)):=OA
 have I7h:(0≤(-2)+(-r)∨0≤(1)+r):=OA
 have I7i:(0≤(-(q/2))∨0≤(-1)+(q/2)):=OA
 have I7j:(0≤(1)+(-(a/2))∨0≤(-2)+(a/2)):=OA
 have I7k:(0≤(-10)+(-(v/2))∨0≤(9)+(v/2)):=OA
 have DeI:(0≤(3)+(-(q/2))∨0≤(-4)+(q/2)):=OA
 have I7l:(0≤(6)+(-o)∨0≤(-7)+o):=OA
 have I7m:(0≤(7)+(-(a/2))∨0≤(-8)+(a/2)):=OA
 have I7n:(0≤(-2)+(-(p/2))∨0≤(1)+(p/2)):=OA
 have I7o:(0≤(-q)∨0≤(-1)+q):=OA
 have I7p:(0≤(-12)+(-(r/2))∨0≤(11)+(r/2)):=OA
 have Nn:(0≤(-21)+(-(r/2))∨0≤(20)+(r/2)):=OA
 have Nr:(0≤(-6)+(-(r/2))∨0≤(5)+(r/2)):=OA
 have Nt:(0≤(-3)+(-(r/2))∨0≤(2)+(r/2)):=OA
 have Nz:(0≤(2)+(-(q/2))∨0≤(-3)+(q/2)):=OA
 have O0:(0≤(-10)+(-r)∨0≤(9)+r):=OA
 have O2:(0≤(-6)+(-(v/2))∨0≤(5)+(v/2)):=OA
 have P5:(0≤(1)+(-q)∨0≤(-2)+q):=OA
 have P6:(0≤(-1)+(-c)∨0≤c):=OA
 exact cert (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf a) (.leaf l)) (.branch 3 (.leaf i) (.branch 4 (.leaf j) (.leaf p)))) (.branch 8 (.branch 6 (.leaf k) (.branch 7 (.leaf v) (.leaf (a%2)))) (.branch 9 (.leaf (max 0 (-(a+2*r)))) (.branch 10 (.leaf q) (.leaf r))))) (.branch 16 (.branch 13 (.branch 12 (.leaf o) (.leaf (a/2))) (.branch 14 (.leaf c) (.branch 15 (.leaf (q/2)) (.leaf (o/2))))) (.branch 19 (.branch 17 (.leaf (v/2)) (.branch 18 (.leaf (p/2)) (.leaf (r/2)))) (.branch 20 (.leaf e) (.branch 21 (.leaf ((c+r)/2)) (.leaf ((q+o)/4))))))) ⟨⟨⟨⟨⟨⟨⟨f0,⟨f1,f2⟩⟩,⟨f3,⟨f4,f5⟩⟩⟩,⟨⟨f6,⟨f7,f8⟩⟩,⟨f9,⟨MX,Pt⟩⟩⟩⟩,⟨⟨⟨ZO,⟨Mv,Qf⟩⟩,⟨Rc,⟨TZ,OO⟩⟩⟩,⟨⟨W8,⟨MQ,Ko⟩⟩,⟨Om,⟨RF,Uw⟩⟩⟩⟩⟩,⟨⟨⟨⟨VQ,⟨Xt,PA⟩⟩,⟨Vu,⟨Z9,f29⟩⟩⟩,⟨⟨Qb,⟨Rm,yQ⟩⟩,⟨XJ,⟨Zc,Xc⟩⟩⟩⟩,⟨⟨⟨WH,⟨ZC,kG⟩⟩,⟨tH,⟨f40,f41⟩⟩⟩,⟨⟨qG,⟨XW,f44⟩⟩,⟨⟨Sc,f46⟩,⟨Oy,ZE⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Sp,⟨f50,f51⟩⟩,⟨f52,⟨f53,f54⟩⟩⟩,⟨⟨f55,⟨f56,f57⟩⟩,⟨f58,⟨f59,f60⟩⟩⟩⟩,⟨⟨⟨f61,⟨f62,f63⟩⟩,⟨f64,⟨f65,f66⟩⟩⟩,⟨⟨f67,⟨f68,f69⟩⟩,⟨f70,⟨f71,f72⟩⟩⟩⟩⟩,⟨⟨⟨⟨f73,⟨f74,f75⟩⟩,⟨f76,⟨f77,f78⟩⟩⟩,⟨⟨f79,⟨f80,f81⟩⟩,⟨f82,⟨f83,f84⟩⟩⟩⟩,⟨⟨⟨f85,⟨f86,f87⟩⟩,⟨f88,⟨f89,f90⟩⟩⟩,⟨⟨f91,⟨f92,f93⟩⟩,⟨⟨f94,f95⟩,⟨f96,Pl⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨SU,⟨f99,C1D⟩⟩,⟨CZJ,⟨BCD,B6d⟩⟩⟩,⟨⟨ADO,⟨BnW,CEi⟩⟩,⟨Bss,⟨AX6,BzI⟩⟩⟩⟩,⟨⟨⟨AZZ,⟨ALO,ANa⟩⟩,⟨AT7,⟨A2t,BzJ⟩⟩⟩,⟨⟨AZL,⟨BC5,COf⟩⟩,⟨CEj,⟨COg,CEk⟩⟩⟩⟩⟩,⟨⟨⟨⟨CZK,⟨DeD,C1E⟩⟩,⟨C1F,⟨DeE,D6z⟩⟩⟩,⟨⟨DeF,⟨DeG,DIP⟩⟩,⟨DIQ,⟨DeH,DIR⟩⟩⟩⟩,⟨⟨⟨C1G,⟨DIS,DIT⟩⟩,⟨D60,⟨D61,Edv⟩⟩⟩,⟨⟨Edw,⟨FRH,D62⟩⟩,⟨⟨D63,D64⟩,⟨Edx,D65⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨D66,⟨Edy,Edz⟩⟩,⟨Ed0,⟨FRI,FRJ⟩⟩⟩,⟨⟨FRK,⟨GpV,FRL⟩⟩,⟨FRM,⟨FRN,FRO⟩⟩⟩⟩,⟨⟨⟨FRP,⟨GpW,GpX⟩⟩,⟨GpY,⟨GpZ,Gpa⟩⟩⟩,⟨⟨Gpb,⟨I7d,Gpc⟩⟩,⟨⟨Gpd,Gpe⟩,⟨Gpf,Gpg⟩⟩⟩⟩⟩,⟨⟨⟨⟨Gph,⟨FRQ,Gpi⟩⟩,⟨D67,⟨I7e,I7f⟩⟩⟩,⟨⟨I7g,⟨I7h,I7i⟩⟩,⟨I7j,⟨I7k,DeI⟩⟩⟩⟩,⟨⟨⟨I7l,⟨I7m,I7n⟩⟩,⟨I7o,⟨I7p,Nn⟩⟩⟩,⟨⟨Nr,⟨Nt,Nz⟩⟩,⟨⟨O0,O2⟩,⟨P5,P6⟩⟩⟩⟩⟩⟩⟩⟩
end SquareE


namespace SquareF
set_option maxHeartbeats 16000000
open ugQ
private def Xo:Lean.RArray Lh:=(NW 39 (NW 19 (NW 9 (NW 4 (NW 2 (NW 1 (TL _q0) (TL _q1)) (NW 3 (TL (LA (Pk 1) _r1)) (TL _q2))) (NW 6 (NW 5 (TL (LA _r2 _q1)) (TL _q3)) (NW 7 (TL (LA (LA (Pk 1) _r1) _r3)) (NW 8 (TL (LA _q4 (Nq 3 1))) (TL (LA _q5 (Nq 2 1))))))) (NW 14 (NW 11 (NW 10 (TL (LA (LA _q4 (Nq 3 1)) (Nq (-4) 3))) (WJ (Vk (OW _r3) (OW (LA (LA (vH (Pk 4)) _q5) (Nq 3 1)))))) (NW 12 (TL (LA (LA (LA (LA _q0 (Nq 2 6)) _r2) (Nq 8 1)) (Nq (-8) 3))) (NW 13 (TL (LA (LA (LA _q0 (Nq 2 1)) _r7) (Nq (-2) 8))) (TL (LA (LA (LA _q6 (Nq 4 1)) (Nq (-4) 3)) _q8))))) (NW 16 (NW 15 (TL (LA (LA (Pk 4) _q5) (Nq (-2) 8))) (TL (LA (LA (Pk 1) _q9) _r8))) (NW 17 (TL _q8) (NW 18 (TL (LA (LA _q0 (Nq 2 10)) _q8)) (WJ (Vk (OW _r8) (OW (LA (LA QH (Nq (-2) 10)) _r8))))))))) (NW 29 (NW 24 (NW 21 (NW 20 (WJ (Vk (OW _r2) (Vk (OW QH) (Vk (OW (LA (vH (Pk 2)) _q0)) (Vk (OW (LA (vH (Pk 5)) _r6)) (Vk (OW (LA (Pk 3) _q6)) (OW ANZ))))))) (WJ (Vk (OW _r2) (Vk (OW (LA (Pk 4) _q6)) (OW (LA (LA (Pk 2) _q6) _q8)))))) (NW 22 (WJ (Vk (OW _r1) (Vk (OW _r8) (OW (LA (LA (Pk 3) _q6) _q8))))) (NW 23 (TL _q9) (TL ARF)))) (NW 26 (NW 25 (TL (LA (LA (Pk 2) QH) (Nq 2 11))) (TL _q7)) (NW 27 (TL (LA (Pk 1) _r7)) (NW 28 (TL (LA (LA _q0 _r7) (Nq (-2) 12))) (TL (LA (LA QH _q7) (Nq 2 12))))))) (NW 34 (NW 31 (NW 30 (TL (LA _q5 (Nq (-2) 13))) (TL (LA _r5 (Nq 2 13)))) (NW 32 (TL (LA _q9 (Nq (-2) 14))) (NW 33 (TL (LA _r9 (Nq 2 14))) (TL (LA ARF (Nq (-2) 15)))))) (NW 36 (NW 35 (TL (LA K3 (Nq 2 15))) (TL (LA _q6 (Nq (-2) 16)))) (NW 37 (TL (LA _r6 (Nq 2 16))) (NW 38 (TL (LA (LA _q4 _r7) (Nq (-2) 17))) (TL (LA (LA _r4 _q7) (Nq 2 17))))))))) (NW 59 (NW 49 (NW 44 (NW 41 (NW 40 (TL (LA (LA ANZ _r7) (Nq (-2) 18))) (TL (LA (LA K2 _q7) (Nq 2 18)))) (NW 42 (WJ (Vk (OW (LA (LA (LA K3 _r5) _q6) (Nq (-2) 10))) (OW (LA (LA (LA _r9 _q5) (Nq (-2) 4)) _q6)))) (NW 43 (WJ (Vk (OW (LA (LA (LA ARF _q5) _r6) (Nq 2 10))) (OW (LA (LA (LA (LA _r9 ARF) (Nq 2 5)) (Nq (-2) 4)) (Nq 2 10))))) (WJ (Vk (OW (LA (LA (LA _q9 _r5) (Nq 2 4)) _r6)) (OW (LA (LA (LA (LA _q9 K3) (Nq (-2) 5)) (Nq 2 4)) (Nq (-2) 10)))))))) (NW 46 (NW 45 (WJ (Vk (OW (LA (LA _q9 (Nq (-2) 5)) _q6)) (OW (LA (LA (LA (LA (Nq (-2) 0) _q9) _r5) _q6) (Nq (-4) 10))))) (WJ (Vk (OW (LA (LA _r9 (Nq 2 5)) _r6)) (OW (LA (LA (Nq (-2) 0) _q5) (Nq (-4) 10)))))) (NW 47 (WJ (Vk (OW (LA (LA (LA (LA (Nq 2 0) _r9) _q5) _r6) (Nq 4 10))) (OW (LA (LA (Nq 2 0) _r5) (Nq 4 10))))) (NW 48 (TL (LA (LA (LA _q5 _r4) ANZ) (Nq (-4) 19))) (TL (LA (LA (LA _r5 _q4) K2) (Nq 4 19))))))) (NW 54 (NW 51 (NW 50 (TL (LA (LA (LA (LA (LA (LA (LA (LA (LA (vH (Pk 1)) (Nq (-161795) 0)) (Nq (-2) 11)) (Nq (-13091) 4)) (Nq (-202225) 6)) (Nq (-80894) 10)) (Nq 326704 2)) (Nq (-1000032) 1)) (Nq 362424 3)) (Nq 229601 7))) (WJ (Vk (OW _r7) (OW (LA (vH (Pk 1)) _q7))))) (NW 52 (WJ (Vk (OW _r2) (OW (LA (vH (Pk 1)) _q2)))) (NW 53 (WJ (Vk (OW (LA (vH (Pk 2)) _r5)) (OW (LA (Pk 1) _q5)))) (WJ (Vk (OW _r9) (OW (LA (vH (Pk 1)) _q9))))))) (NW 56 (NW 55 (WJ (Vk (OW (LA (Pk 1) _r9)) (OW (LA (vH (Pk 2)) _q9)))) (WJ (Vk (OW (LA (vH (Pk 2)) L9)) (OW (LA (Pk 1) Ae6))))) (NW 57 (WJ (Vk (OW (LA (vH (Pk 4)) _r6)) (OW (LA (Pk 3) _q6)))) (NW 58 (WJ (Vk (OW K8) (OW (LA (vH (Pk 1)) AYH)))) (WJ (Vk (OW (LA (vH (Pk 3)) _r4)) (OW (LA (Pk 2) _q4))))))))) (NW 69 (NW 64 (NW 61 (NW 60 (WJ (Vk (OW (LA (vH (Pk 1)) K2)) (OW ANZ))) (WJ (Vk (OW (LA (vH (Pk 1)) _r5)) (OW _q5)))) (NW 62 (WJ (Vk (OW _r1) (OW (LA (vH (Pk 1)) _q1)))) (NW 63 (WJ (Vk (OW (LA (vH (Pk 1)) L9)) (OW Ae6))) (WJ (Vk (OW (LA (vH (Pk 1)) L7)) (OW AkQ)))))) (NW 66 (NW 65 (WJ (Vk (OW (LA (vH (Pk 2)) K6)) (OW (LA (Pk 1) AY3)))) (WJ (Vk (OW Kj) (OW (LA (vH (Pk 1)) AYn))))) (NW 67 (WJ (Vk (OW (LA (vH (Pk 1)) K6)) (OW AY3))) (NW 68 (WJ (Vk (OW (LA (vH (Pk 2)) K2)) (OW (LA (Pk 1) ANZ)))) (WJ (Vk (OW (LA (vH (Pk 1)) K4)) (OW ASB))))))) (NW 74 (NW 71 (NW 70 (WJ (Vk (OW (LA (Pk 3) QH)) (OW (LA (vH (Pk 4)) _q0)))) (WJ (Vk (OW (LA (vH (Pk 1)) K8)) (OW AYH)))) (NW 72 (WJ (Vk (OW L7) (OW (LA (vH (Pk 1)) AkQ)))) (NW 73 (WJ (Vk (OW (LA (vH (Pk 3)) _r6)) (OW (LA (Pk 2) _q6)))) (WJ (Vk (OW K5) (OW (LA (vH (Pk 1)) AXq))))))) (NW 76 (NW 75 (WJ (Vk (OW (LA (Pk 2) K2)) (OW (LA (vH (Pk 3)) ANZ)))) (WJ (Vk (OW K4) (OW (LA (vH (Pk 1)) ASB))))) (NW 77 (WJ (Vk (OW K3) (OW (LA (vH (Pk 1)) ARF)))) (NW 78 (WJ (Vk (OW (LA (Pk 2) K3)) (OW (LA (vH (Pk 3)) ARF)))) (WJ (Vk (OW (LA (vH (Pk 2)) K7)) (OW (LA (Pk 1) AeA)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x806f806e4c8e806d806c806b285e806a8069800f8068802a245480672c988066806580278064802280632850806280618060805f805e805d2028141c805c805b805a3c9280148059805880574880805680552c56003080548053805280518050801f804f804e804d804c804b1c18804a80498048804780468010105e80450c1680448043804280418040803f143a803e201c803d185a80132456803c803b803a803934888038285680371c4a80368035245a241e80348033145e8006803280312c52002480168030105604100c1a8008802f802e802d8018802c802b0018802904028028181a8026802580241410802310548005308c8015008a3882800d802180098020042a285c801e801d801c801b2860182a047a801a285280120826040e80190866040424582822041880178004800e145810520c0a800b8002800c201e2826202008288000800a0c120c0c80078011106048840038145c2c30800320228001145a187000001858104c246a00262876447c2024104a145218280036202a3072246c08081826242c00224c7e100e14682c2e18522c54005c1c64446e1c34 0x10119c3500000000002da0230404a70d401ba823000000002237b4890000011ec606901300000000060a8809000000001012a82300000219c2048c13000000000a2b985300000808420180190000051748259853050ee009d011945d000008084e328037000012214e1aa85100000b154e1a88090000000010129c35000000000011945d00000000020294110000111bc013ac31000000001617a42d000000000a2e9057000000000011945b0386a609c82694570000070d46098809000000001235982900000000263fa42d00000000023d981b0000000010128c0b000000000000a85d000000000a2a98530000111f5617a8770585e103c6098809000000002442c46f000006164829840f00000b15460988090000090b4c1394690386a11ec00ca823000000094a2eac53088fa70d423d900f000000000a34985b000000000e1a904d00000103c609886700000000082b9853000000000013a85d00000c1cd235a01f0000111bce32847b000000001846ac2f00000c234e1a80010000060a482694570000070d401ca02300000000060584050000000012169c65010ce102460690130000000006098827000000000826a457000000002442ac2f0000000008258c0d000000000a349859000000001617a8270209611ec60688090000011ec6098809000000000a2d985300000000142eac5500032a08c8259453000000002237a46d0000071944338409028d21014807a85f09102c1cce32a84f000000000a29805d000000000013ac3100000000023d9411000005164829840f000000000e1a982700000000223e9c35000012204e1aa851060e670d401bac31020ae219c2048c0d000000000012945d0000000022379c35000000002237ac2f000000000c2c905300000000060d8809000000001839a877000000001839ac2f00000000263fb073000000000208900f00000219c20494110000070d401ba82300000c1cce1a8027000000000e1a8039000000001617a877000000000826945700000c1cce1a8037000000000606901300000000100ca823000000000e1a847b00000000000ca823000000000e328037000000000a2c905300000103c6098809000000000609886700000000162a9c35000000000e32a84f00000000082594530000011ec606880900000219c2048c0d000000000e1aa851000000000202900f00000000060688090000000018399c3500000000060988090000000004338409
  (pS 50 (pS 43 (pS 51 (pC 12641 1 0xc2ccc5764717e070e385) (pS 45 (pC 16742 11 0x395f48d9e8158bf04071c2be988e7a611a4fabd087438e24bb02d5350fab3136dd011e171c48896b0226c2eeb0fbc319961257ab405f9c9897b7c950f8452c43313071c2f9938ce46e6d544e2f0ba2c6c50c353b21b6e26301a038fcd94a5d6c4d2e4cb60e69b208670e385616662bb8c0d94e1c70b713631b2cc8b49c4fc6101a438e1718d96645a4d6e06ca80e385b8121278550ea16785509ba32ce0cf89f884e49c38e17a32cd742703653071c2dcbd7eed9282049c38e17a32cd742703653071c2dcb04b161a428190e1c70bd1966ba1381b29838e16e5ebf61282649838e14850533094d3ec821a038fab81dd8c4dca55143a859e15426c2cd4e69b208660e3853591b9b52128bc2f0616662ba6b81b29c38e14d646e6d484a2f0bc2e26c50b3c2a6) (pC 12646 10 0x2ecf7138d8ca60cc57c52f673989a225ac089b0bb943218a16e301c279c38e1598bdcd2504ada0b8f3c01a5ccc4a6c63789e6d08c59d8fda0647b18909093c2a8750b3c2a84d91966ba12ad958e17232cd74255b2871c2a8750b3c2a84df25990ae896a56cec70a9b142cf0a9844b5811361775215bb3c44358e262bacaa8cc57c49fb3c9112d6044d85dca190c50b7180e13ce1c70acc5ee6928256d05c79e00d2e66253631bc4f368462cec7ed0323d8c484849e1543a859e15426c8cb35d0956cac70b91966ba12ad9438e1543a859e15426f92cc85744b52b6763854d8a167854c225ac089b0bba958))) (pS 41 (pC 12646 12 0x65eab1b2116256d0a782d0f762444b58113617728643142dc60384f3871c2fce2f7348ad98e1c70a982424f0a9b23bdf1204ab660e3854df37afd914ad998e15362859e1530896b0226c2ee50c353b21b6e26301a038fcd94a5d6c4b2d839cd208664071c2a609093c2a6e8ef7c48139260e3854d859ce69090db7180d01a295cd4f7625362859e1535a50ea1678550c2cfb391c5f12e070e39ce9c4e664084926410cc1c7ccddbca0974bcd50c97aac931331c2b317b9ac99b6ca64071c2a609093c2a621414cc2534fb208680e3eae07763129b0b0d217126499767e097bbc57c52e4635362859e15328750b3c2a86167d9c8e2f89703871ce74e27332a3227a62f89648218fa1f287a7cb88ee6e3525c) (pC 12646 10 0x182caca57aafc59b22b4a63e4c4de4e270b9d7b5f3114caee286e3f686297048bb3e75c6970a225ac089b0bbba167d9c035901983368068fb39cc4dcc514364ef60b69313071c2b2d8bd9558c8ca64871c2a6c4aac6ddd090a78c8d77b53d9ec70914ec7d54c439fe8a621154cc253656b3222690e3f67e91ec624850533094d95acc889a438fab81dd8c4a8750b3c2a84cc82c85c48ca60de6c0d3f77d9f813eb7a48a13e4645362859e153167d9c035901983368068fb39cc4dcccd166c555426a034a6b523fd9e5d71fccf3525cc165652bd57e2cd915a531f2626f271385cebdaf988a657714371fb4314b8245d9f3ae34b85112d6044d85ddd2f4b60c218aec0680e3ed00d1f4e2731450d93bd82da4c4c1c70acb62f655632329921c70a9b195d8c08a70a987365e8dbbad268e1c7deaea3c9dfc92e46353320b217123298379b034fddf67e04fade92284f91914d8a167854d7a5b0610c576034071f68068fa7139ae58))) (pS 42 (pS 43 (pS 46 (pS 61 (pC 16743 10 0x16bfd7991aee1a22d0c70aaa3a01a8c2c20c8f7492cc3f24f6a202510e03368068fb3a0dbf44640b54f87cb0515c1694697c4f313e0af1fb3e28f371ab1c24e431888f62bda82bb3e925effa0fda7d8f686e8f2b232e6aa95e136af9f755a0c97dab4e3e68814fb5896c90cfa75247b5d1146d5e1ad38e14514a44d82d475d896859d258e16c3815951863460f6a638fedf447cbd9fe897471a09cbfe46bb90e4059d2438fc074a5d8f2ef3b9f8d04c944830b05216c960646bbccd0b3a531c2b529403f47614d857c14fbb91aee1a331c29274b87aa319857276) (pS 41 (pS 45 (pC 16759 9 0xe1278d8069597163f4bbcd2c7ed0309f31e2bae971d91e12601a564c582d2ef3858fed0312ef15d74b94f44a3849b77aa6580622ea8c58fd2ef3a58fed0309f31e8fd84bda25009f043f8504c9444185826c112c0ca6af396a04515263856a579d562600d2b318f3bed4793c32872f8d585cd5e710ee15737087b0b10f001ba6798cbb0a2cedd3cd324660bed0289f5bfb40c4b98f3493db0972f340bd99234058fda0625cc625737087b0b1050273770d916935aa2969755858e14a1b943b466329c2cb612dc2936005c30ec29313768ccfb0528c6145b7377b284cfd3d1921638580a508e615c89b0b8cf348485d852664a7b225e4e298c709a9c4937aa1fb4667dce98630b50f80b6635b9b61aa24c70b0dca0275d6da33314e15c8abd427b852a68) (pS 52 (pC 4455 8 0x1f5c6235b8596d6f12ec2936005c31d85017506b70a55ea17b852a26810972de45d8506d053309736fa7a4169dfd43dd8928750b3c294597fae2122dc28b60da0b883b0b0114e6ed33d97edb7d3b94071c280ba835b852af50bdc29533136161a4235085be6933253d912f2714cc709d389017506b70a55ea17b852a26) (pC 16743 15 0x8cc50b9bb80db613871c2da721c4892b2b1c37767e51ec63442992c0d684a56763856a10a7dd84a565638524f6f961b515d72d4228a963855cdc23d8588727d0bbc2fb6cc3979a4a04acc90e385f6d9872f349604095d14c70ad4b9b847b0b104c121278526e6cc8601a5652b41dbec70927d8f37e456abad0216959d8e14932301ad0216959838e14abd42f70a5591c36ba6a228a60e38590886a228d9f7caad0543f0b65ae7fa6ae59f6427318516ed324e4b2c262e3c238297631300b992c09ab97432cc2b53f2e6e11ec2c4383673664300d2b295a0edf638493ec79b91f76042d2b2871c292646035a042d2b3071c2957a85ee14a8bb52dfb6d4aca1c70ad8b04c11d834848bb0a4cc09766c37412b78a92e3cf0069733124c50273770d916935aa56dd541c70a50ec01ba6798d761459dba663ed23305f68144fdbfb40c4bb1e69273664389114a4676386eecfca3d8c6fb7c004b9652657855cdc23d85886c10a7dda1652919838e149042980d6a1652919c38e14abd42f70a542e50394bda89d7615c8a04e6ee1b22d26b5452d2eab0e385286e))) (pS 70 (pC 4433 1 0x1db0b985) (pS 19 (pC 4453 3 yF) (pS 19 (pC 4433 1 0x564211b785) (pS 19 (pC 4455 15 0x53d55d35c0d14c1c70a4d9a8082909615eb38d2514953c198b05a5ecf340374cf31aec2b73d671a4a292a7833160b4bd9e6d9620cdd3324a46763856e28750b3c29440383a6b68d033d2eaee21fdc38e256386745765d09b36708b712d1220e1bb652206dba298e15fa942730ae429eaae9ae068a60e38526cd4041484b0af59c6928a4a9e0cc582d2f679a01ba6798d7615b9eb38d2514953c198b05a5ecf36cb1066e99925233b1c2b7143a859e14a201c1d35b46819e9757710fee1c712b1c33a2bb2e84d9b385b896891070ddb291036dd14c70afd4a13985725a643642bbb3937276385660121ad1cd26db36af421fdc38e26668787cb79002cc684e3e2be64fd3cefda1d2c6d804839532e5bba1d12c7c6f9bc9c4bf5284e615c960abd42f70a55ef8c73493d2eaf421fdc38e2473156590a7e5e8ec79df5439beb8ba1e1b61520e54cb96ee8744b1f1be6f2712fcb14a139857224) (pC 4455 10 0xaa15fe828e6c3d3eaf421fdc38e24730ac08a0bf5b3cb4071e77d50e5f103947c3563eb5578ff6c41aca914154c70b1caafa01a8c2c20a7aabb8c0d14c1c70af59c6f1a2903315f14bd9ce6df9a158eeb632585174dc6a245d85766e0ac76747361e9b57a10fee1c713d22a758c8e15d891c84430c2b0540d84f19d9f913f67ecfb09f5bcd0ac7674e66b61e9f57a10fee1c712208ee348cc50e385766e585578ff71e9e814ec70af59c6b5a2903315f14bb59d1e6976030d6bd4d84c70cecfe12f6792b0abf219e2eb48cc70e3856e7ace35ad148198af8a5dace8f34bbb8c4b70adc2250186b5ea6c26406767f097b3c92eee312dc2b76964aa5a0db6131c38e15aa5b0adc2b42c36422d133d671a4a29033160b4bd9ea69f9a2c63789d89044ea70ab001ba6798d761457022985246e09093c29460061b22d26b725d50c70a500386cc6370a55ea17b852a26))))))) (pS 41 (pC 16743 11 _he) (pS 62 (pS 44 (pC 16759 14 0x1326221aca6d84f196378d3eb3c91056fb3a733dd0678b1f57a10e9b12ed84730b1820ac7674e67ba0cf163eaf421d36245124182f8e10527a90b1c2f4f0eb4da1521150638504f821fc28813941ee3fcca1d85826c727676c239858c26c4cd0fe640a9c3b124d658bc4a4fc14e67b49855458fabd0874d891cc5b6ee931942f2fe6f5bf5771fc479b014a11cc2b91305642118de15db08e616309a53392d831833058f8af8a5d4e7306933708948221aca6d851196378d3eb3c974d6d1a067a5d5dc43bdc2c71339bc60a4fcd4a52305418e15db08e6163386b421a42cc2b8176052ca4857856c551d00ca30b09d2072890bb0aece4dc264c443594db09e32c6f1a7d679222502965252bc2b735056fbad8c4b0b2d84b70a4d8caec60429c29370957ad8c4b0b4a11cc2b91305642118de1498832d83c60055d60d0163e2be2975389269017bb0346d34cf501a12168f5dddec21cb635f9e3a95c0d9e81585f8202c70bf5d4aeeb5814bf0b33422ad3214fcbd20c79dff23d4f3bea871b8db0a9072a65cb7743a24c7c6f9bc4e25fbebf0a9d75b68cd6505385728e942476c239858c685a8ec24d857a) (pC 16759 14 0x89702f8cd7a434a357710e858e249b7028cb70a2de669996a25614f163f7f0f4f8ec4c0340cfac0054d9ed111a62c7d99912e9b12cc0198ef622be98d27927e23c8662be29759e68b65f72e9b04f7419e2c7d5e843a6c4ecbea7bda8c2b0b2cdc629a22bc14c046a03315f14bacf3620fea6b3176431ded862bb89e32c6f1a7d6793c7901aa60af98d4c658de34fe803509f4be6b3082b1d9d02e833458fabd0874d8976c239858c6e08f8031392d36cc57714858e1423e3c92fb2d36cc57b9a95058e1599b1f427785174d9477b418aee284cd5bf43acf27a7875a6d0aa63398e1413e087f0a204e507b8ff328761609b1bba773514d418ae69a09f7290b1c2b3136284341674129761d8926a508e6149b6b0876149876c0cce6b430678b1fa3e10e33124cec28e512e05f19af486946aee21d0b1c493719828cb30a2de669996a25614f163f7f0f4f8ec4c0343469ba2a194469e32507654f766644ba6f3598bb218ef6c44cd196378d3eb3c9e3c80d53057cc6a632c6f1a7f401a84fa5f359a73fd3102e832c58fabd0874d89551d00ca30b09d3c3ad35aba1314e15d9b87786332c008670bd24509f5be48ef1e6932c24ad4c6a82fce4c4badf2599f427785e9b6e6a29a52dc2936284341674129761d8926a508e6149b6b08761498774546fed0c19c3315f34bacf36a0fe33cd26766c725a)) (pC 4454 3 0x19314d9ed537995d87a90e3d41f0976b927e43998d1902d537995cc59e27a90e3d41f0976b927e43998db03367920f645ef68f0d319637b53f679232c9987c1a07e19a32c6f6a7ecf26c14)))) (pS 46 (pS 45 (pS 41 (pS 66 (pS 57 (pC 12647 9 0x155f403518594e7ca19a8a088a36aa9455b1c2c95573e50cd4505cb52cd4a2b18e1573b62bdc8b70b10fc4dcb8caf35c328ec2935284e614996b0cec1a4255d85269cf94335141a912d4ade2a98e1499430d4ec03292abcb627e773392958fca27355e49372e32bcd70ca3b0a4d4a1398526c2c348403292940aaf1a4c2e58af0545744b530692e385266e) (pC 16743 12 0xe127218c447b15ed415d9f492f7fd07ed3ec7b43747959190cfa7504451ba9e16cc6b11e3f0bdc972b12d81b626891512bb28c88e94dc7829552f737c94fb1ff16a1cdc8ac4867d3a923dae88a36af0d69c70a284dbc828c961781321c80b2899c38fc074a5d8f2ef3b9f8d16f81249c965133971e11c14bb18928750b3c2947245c46b90e40594071f80e94bb1e5de773f1acc09f047f0a099289061609b2cb190cc9606892d98d623a5b1c2b5403f5a721c4892b2b1c37767e51ec6349436ab90bd09aa6c298dbc52e268a3de53dde2c4a976f232192506cec6b28614b1f80e94bcdf67b11ea635f804e687dc4892b38662be24fd9e78650eb15f34bb1e8957a85ee14a8a05341c4d5aa658845d52c7cbea21f49288ec29b0af42095ab9e73778accaf0a4d9c829f6229853c64a0e995f67941d953b1e6d9620cc256aebd9a1505c72b189802825d990e2445382d2ea96386eecfca3d8c694009cd0fb89114c2a2325074cafb3f692d1ea507654ec7a25401fac069b0a54dcf9946be72d408660e385197cca35f396a0a623431c2b309f328d4b42566638590bc4708f96d582a566164330d89653ba4addd0b508ac0e3857e685f3ea884615eb84960676b665109a15e1640194e0897ba4addd0b51dac8e3857e6e786a68c5425350c598b3b3f24bd9fb3ec4bade6cc9aa3137f9dbe885ca538fd36d89fb62c147a9fb3ec27c8f459b6664f3f3b7e509b8a1a54dbb3f127eee472da7daefbc28f1f23218ef4a77425162ca65071c2bf4c9aa3137f9dbe885ca538fd36d89f962c147abfb3ec27c8f45985301ad7298b3071c2f0eb7497097213b84d0af0ad1219b0024e4a77500269f6d1ac70afc33e0128ca647046b9945cad06ec4b3150c7eb01a6c2951444cc82f8d4626f441d529c7d8b051f6512b27c8f34a161f053eedca62ca1c70bc33a9255a93b32bc2f0fc6d98d625a167480e3857e6814fbb91711ae0663856624)) (pC 12641 1 0x16bfd0d4ede49be13f445a4372a4faff996e975bcd)) (pC 12647 12 0x647ba49661d67da780464380cd9f4a3ece9363d4caf546302c95d958b1e8c811e3d577c29e5e58fa14e4e35606483d9c6cf0cc198af8a5ecf3343cd192187c1a07e19a33b3f227ecfd9f613eb79ab0294582eb6ac81a72d89b4f6395ace2584c1c741dd9f925d8c692c16612a7e613871d066f803fbd9f925d8c8fb6072d7b09324670e3e2c1697a7ed0312ec635b973b4ebdc6b70b10504bab0e4cd12d2ea80e3a0eecfc92ec634a23b0a6c2bd3e651a96810ca1c70a4dc660a3598516dcdda6742d44ac2a638e1601a065f328e64a51119c38f8af8a5e9c4b335136f20a325851cda45b4377aa1c38f9dec439cbf87fd3601605e08ece188f27528a90e3857d0bbc2fcee67252b1f944e6abc926e570d33c5086995e149a942730a4c3a42824b528cc2937cda062bc1ecf9360d11c70a4cdce52e2dc608db36aceda68a2b9e1743dbe4d856f654cb96eb6d12c7c6f9bc9c4bf7b8b9d198c2cc748a9d63238572a2c562b91c11aee6882e3856624767c)) (pS 59 (pS 18 (pC 4454 3 0x182b55d69cb16cd8149638560ad575a042d8b3b1c2d208f3b91711ae143b1c2e6) (pC 16743 13 0xa6e2ba4a6b81b29d38e14443530d6381a22680d3bfe87bbed0312ec6364221a88a367dd568299a26b5da0525eec4d96b9f8953f3572cfb05498c28b7021249c965133b71f49ed13f68f2ba7d2f345bb4c9392ca2662e3c238297631250ea1678528807e5cdc23d85885270104ad5cf39bbc5665785f6c0e5af6126853c71e508854f4f63848a7631bed81cb5ec24d0a78e3ca110a9e9ec70914ec63548a1d42cf0a50b9b847b0b10dcf9946a5a0432871c2f8940a582a06c59c38e1561aac12e3cc8116e241b414cc25cda69e4e931a77f48fbb124db8146b70a2d836829984b8cbb0b011450ea16785286814f557767139bb9b6cb7294e38514c06b646bb85c9d8e14abd42f70a54323dd24b30eb3ed3c02321c066cfa51f6749b1ea657aa3af332618c45244af1a90e3e2be297a7ed3792e963562433e9d491ed74451b66d5e1b138e1453849c863111ec57b505767d24bdff41fb4fb1ed0dd1e56465c84eb3aad044af25dca8cb5a71f9a2053ed7ded243c9ad9219f4ea48f6ba228dabc35a71c28a29489b05a8dc46b12d0b29638590272ff815951863460f6ae38fedf447cbd9fe897471a09cbfe45c46b90e40594871f80e94bb1e5de773f1aa409928906160a42d92c0c8b88d799a1654c70ad500fd1d853615f1e999f42ef0a2e52cd4576c23c9b2a538e17dbe5038a8aeb96a56d2c70aa4b9db0af70b795761623e6e3378819561731adde08dc3c54e4dc9c38e15989a2712241fb55130bc2935284e6149874850496a5198526f046e1ecd4e4e29c38e17a404eb191c29574b87ea319852a2672)) (pC 16742 3 0x8c14a952bc168a7a1d3f9ad3f77a9c8857978d08de6fb82c8657a9d203664677bb125023052a54aea459bb9b69a1e3ea72215e5e242379a21737721b6657a9d2838e14a52))) (pS 41 (pC 16743 11 _he) (pS 62 (pS 44 (pC 16743 14 0x516f20bed7b5549ea18e168b05d6d59034e5b12b422502d531d475664606391e471c4806e9efc0a81c29e38fabb8879b13d20728917615c9b874954b6d10cc60e3856a1d238d3a0ac22a422acb8f3c01a5ccc4be85de14778eb5829b514c90e38504f823f851027307dcd6ae53f99c35e3b1304d84d899a1fcc81a71d892626dc0a35b851cc5b6ee931942f2fe6fb7eaee3f91e6c05284e615c89b6b08ec29362859e1499b9a044a05aa63a8eacc8c0c723c8e389e1ccaac6600e14f1c7d61c43cdd8e1229d8c6976a5d55e2b22bc2b6370e92a96da2198c1c70ad4fa1778596c2b70a4d8caec60453852626de41464b0a398b686ecf6860e3e77b10f72fe1fd4d80a509cc2b9136d611d8526c50b3c293342d4ce88e9bfb4469c38f8af9a5e9e6d41fccc6b370f17f1b8c11b66d4d290e385b0adeca9972dd6da258f8df3793897ef7173a3318598e9153ac6470ae4398c63a81532ee6888e3ca25e4fcdd1c034f918d662476) (pC 16743 12 0x516f20bed7b5549ea18e168b05d6d591ae1a712b4fa1778504fd2ffdcc153512b0a98cfa5b92f679209f4cbfceb4da1521152c70ae40992890616089897142499166149b86ac586bf6da60e385e1ad0926459857073f7c2d6d10cc1c70ad8e7ec96854da7a70e3856826dac23b0a4d8a167852608c94d3d8223306cda077afc96676a2c940627252657857d0bbc28e92b8c5ada219c38e1443ac9b8454834d14ca0e385112ee6b5729fccc1af1d896e681dd1519b634c19861f25ecf36a37a7e6b31312e313a11661499cfd9296b688660e38526dc0a35b8516f339ae632071f48c125eeaee3f91e6c05284e615c9a0853745431a234f19283b2a7bb33225e6f35989b6b08ec2930ee8a8dfda18338662be697b3cda83f99e6933b5160badab2069cb625f42ef0a3a4ae316b688670e38596c2b70ad03ba2a336c698330c3e4bd9e6d46f4fcd662625c627422cc29339fb252d6d10cc1c70a4dc660a3598516f334ccb512b0a78e3f7f0f4f9d8980a509cc2b93410a6e8a8634469e32507654f766644bcde6b3136d611d85261dd151bfb430670cc57cd2f679b507f33cd26765a6a)) (pC 4449 1 0xce17c1ef7da5b3b3a3c36d940e97afcd))))) (pS 45 (pS 43 (pS 46 (pS 61 (pC 16743 6 0x647ba49661f927b51012887019b40347d9d06dfa2321a167411ee4b11f76a602510e03b68068faba0d058f5548832d918379e7e76f8c88a34b5d9f647dddced11ed635623b0a6c2be0a7ddc8d770d198e14916bfd7991aee1a22d0c70aaa3a01a8c2c274b87aa319857672) (pS 70 (pC 4433 1 0x1db0b985) (pS 19 (pC 4453 3 yF) (pS 19 (pC 4433 1 0x564211b785) (pS 19 (pC 12647 15 0x53d55d35c0d14c1c70a4d9a8082909615eb38d2514953c198b05a5ecf340374cf31aec2b73d671a4a292a7833160b4bd9e6d9620cdd3324a46763856e28750b3c294403870930ef0624f4dabd087f70e3a0eecfc92ec6454a42f135415778228da0b515a9c70a4df0166445260aaf1201ba6798d76165658833e0494a368578528750b3c2944037366ccc9e7eedf9427ab31a5b767d84fddc8e5b4fb5df7d51e3e4562441c376c881028f68b638591070ddb22040a3da2d8e1549fa942730ae5d1c36bbb3937266385660121ad1cd96d9b57a10fee1c712027343ee1bc9d1c3315f127ecf8af9a5e4f0ca1d3f4549d35f804a398cdabb887f70e389e12af5b192c2d804839532e5bba1d12c7c6f9bc9c4bf344a13e6cb70597cf2005d2f38f8af78a7a79dfb23d2ea37f4b9391b0c8359428041db4485e37cdf6f92fca54a1398572582af50bdc2957be31cd24f4babd087f70e389f7c61b621dc29b57a10fee1c70b18d5299a1156990a7e5e90c79dff23e9e77d50e6e365428daac5a33d3875c29497abe9527763cd52e1f8db31ac4bb15946921c70afcb14a139857224) (pC 12647 10 0x1542bfd051cd87a7d5e843fb871c4fd6a186c26cdaaf9fa466485f9c9897b7c95299a10aedb05fad9e5a038f3bfe25e9e77d50e5e37eb50c361366d57cfd233242fce4c4bdbe4a92c7d6abfb65953c6c20a93d24512f6f92b5fe86a76159b6c20a80e3e5f054fad89528e557d00d46161155e3fdc7a7a053b1c2bd671ad68a40cc57c52ed67479bc24c41daa6c260e3ef9a3fbd9ec25ca9af91529cc33e6264450c264a71c2ac2afc8678bad2331c38e15b9eb38d6b4520662be2976b3a3cd7afb311a4d14a198ae0a5ecf531335bd1522eee312dc2b70894061ad7a9b099019d9fc25ecf26730cc46936131ac6f914ee32c6fc14f679aa45ddc625b856ed2c954b36d0c263871c2b54b615b8568586c84267ace3494520662c1697b3d4d3f3718de2762799576156044c0688f3703448d21a77fd0f77da0625d8c6a9006e99e635d856e09093c29460061b22d26b725d50c70a500386cc6370a55ea17b852a15c36631b852426)))))) (pS 62 (pS 54 (pC 16759 14 0x132663bdb184d196378d3eb3c92ec0e29657cc62cc2b708948221aca6d851196378d3eb3c92ec0a59490af0adc264c443594db09e32c6f1a7d679222502965252bc2b7352c056fbad8c4b0b2d84b70a4d6c3ad60529c29370957ad8c4b0b4a11cc2b91305642118de149b0595e303817c6cac55258fad094789c4934b4774c8366d51ea42c7b77c438ec4bf3c752b81b3d02b0bf04058e17eba95dd6b0297e16429957518d7a318e16c2a41ca9972ddd0e8931f1be6f13897efafc2a75d6da3359414e15ca3a5091db08e61631a1430d4ec06db0989c2c7cbe0a9f2d89f9b1ce6876a9b0991328525c8b1c49777188b70adc4d86ce06f90ed0315614570d98c370a484c422a129a9d9b6dac288b1fb3ec27cb6245486b7812726db6b0a52c70a492e426caf809e7e737d0c2ab2eaa3c4de6c0d3ebb1bee2fe3d9f4f4631c2924b8bd58236a4ec06dba28b6785d0eafc92af509ee14aa5a3bb642adb3202c7b77c4394c4bf7b8b9d18c6166294239857228b10a6eac1b54d2ea901b1ec6f6a7cc624a09b0b39cd2101b6c270dc5a56a75d892664a768526c19ab62b82975d8926528ec24d857a) (pC 16743 9 0x5d90c77b622668cb1bc69fb3c9e3c80d53057cc6a632c6f1a7f401a84fcbe6b37b80054da154c688cb1bda9fb3c910563b3a05d0668e3eaf421e6c4bb6139858ce9e1d69ad5d0994e15d9c9b8bb20886b29b44cf196378d3f67925d800b63ce0917e31a98e3c01a84fcb8966e0e6cad1a07a3471f5e174b93899cde3054fcd4a6141505c70aaa3a01a8c2c23b6139858ce1ad086916615c3a7875a6b57426538576726e58e1ce69801dc29e38f133a0a7282544baf8d52)) (pC 4454 3 0xcd9e483d917bdcc688cb1bda9fb3c91964cc3e0d033d34658ded4fd9e4d819b7069a228576a2cece8f1b8f6508a5d7c6d2))) (pS 46 (pS 66 (pS 18 (pC 4454 6 0x6962b41cda59a3871f57a10e6e247365e1f2eb3002e909c7d2a47f63d05ea3c9c6d856f654cb96eb6d12c7c6f9bc9c4fe5589d4c5544a470bca67474b15320cbb94071f68028fa79b507f471b9ac7be30db10ef074d28d5e843a1c70b18d906d8c2782cad1e909d70a513f57d2a47f63e82f51e4fa362c3bd5942b3b32e880bc6f9bedf27f2ac4ea62aa252385e4b586751b88d70a1d8e17352) (pC 12647 11 0x191ee925987e49ed4404a21c066d00d1f6741b7e88c868b3a08f72588fbb5301288701db40347d5d0682c7aaa569ec72b59c4b09838e83bb3f24bb18d26c1473493d2eaf421fdc38e245bb4e56b33309a38f227213ec62600a097561c99a25a5d501c741dd9f925d8c69447614d857ab4e438936d84a1c741dd9f925d8c69361a0b621dc29b57a10fee1c70b18d16ed324cdb612c71e44e427d8c4c01412927ab089697538762be297aba0d767e49763d1288ec29b0af4a4f9946e62d05a66385e12ac8d582956616c38159551b614fabd087a348a7297bb1afcd032f99473252888ce1c7c57b52f4e2599f328dcc5a0b4cc70bc25591ab052acc2c9da3bb64408147b45871c2bf340cbe65194dab96c4670e3e2bda97a712cca4d4f8e9af4d1a06d26d5dc43a1c713c255eb6325859017bb0346d34cf501a12168fbbbbd843ad8d7e68bd2d834681b49838f8af7a5e9c4b3395621de0e9a36946aee21d0d3bfa87bb1bc255eb63258592cf36a81a00d33d4868485a3d948692f6777b0875b22fcd17b0e6cb5a3693054efea1e62bde97a7cd665258557d00d461673e50ceca28223c9d4a2a838e145cbb99c94ac6a270dd96c4b74e7ca19d945044693a9455071c28b9773392958d44e1bb2d896e5226f6006d544a330a4d4a1398526d2c8506d48330a4cabca19a8a0ecd4e4e2a438e14995627530151291c2952ac4ea6a283ea619852a72)) (pC 12646 2 0xb5fec16f24dfa22ce17e72625edfe65ba5d6f8c70fe4fa2b5fe86a76f24df09fa22d21b9527d7fccb74bade6d2)) (pS 62 (pS 18 (pC 4455 7 0xa2c175b5640d396c48461a9d8c65255796c4a94b8b718236cdab3b69a28ae785d0f6f93615bd9532e5badb44b1f1be6f2712fdee2e746630b31d22a758c8e15ca5c5b8c11b52779db4d145b3c2e87afc9b0ef5650aceccba202f1be6fb7c97ef7173a3318598e9153ac6470ae4a4323b6cef3329448e08d772b2e3856676) (pS 59 (pS 21 (pC 4449 1 0x18fd6034d85) (pS 21 (pC 16759 5 0x191d010500b442a2304d77abb8874d8d191d010da58803b854c609aef57710e9b1aa5ea87f5b1896172b2d8543e801076d12163ed0051ea7130dd202758c470ae5ea87f5b189616a1fcae1cd968083b6890b1f68028f538986e9013ac62385725258) (pS 41 (pC 16759 11 0xfa13bc288759311a4cc899e33b3e74bacf2458727715ac66854458f63848a731896e96c25b85681dd1e6cc5a08d3858f861d25d4f36a3793c6b3136007631876149b8739a60ef0740694d04a89762c7b1c245398c6f46ef1e00b4433a58e15b2e6f81d924c3b34edb3864238a1d67d221bc3f9b22adab212166165737d964855857e9a68214dd1e6cb4638d3c58f2839aa7b66644ba6c6b3136d610ec2930ee8f3662dfed833858f8af7a5d4f36a0fe331a4c21d25993ec3b54fab327031c8f22c713c39cd30061dc29e2c7d61c43a6ec70914e631a5d81c52b198b6151163d8e1229cc625b1b8232502962198c163856a0db10ef04041bb6ce0358af8a5d77d23f92f6fc6814e23d17d09de165b096e149b003b18c3b0a4d22aecd58090984b0a4db5843b0a4d8a133c293586739ab20d954c2abcd7e8a681dd1e6cb4dfdc69c2c7c57bd2ea79b507f198d6658) (pC 4455 10 0x7d0bbc288759330cc844cf19d9f3a5ecf2458727715ac66854471ec70914ec625ba5b0adc2b40e98b745b634c1c7c30e92f4f36a37a78d661326618ea11331e33b3e74bd9e48b0e4ee2b58cd0a88e3d8e1229d8c4b74b615b856899d11d6d8d31838f861d25e9e6d46f4f1accb04d801d8c63b0a4dc399558cd83a034a682544bb1c7b1c2453b18de8dde3c01688674e3856c81d906d365705b4f5019717447d9f5771fc8f36455b564245985b0e3395dd06cabb0afd14d0429a5ba231a234f1c7941cd53db33225e6c6b370e65563360e80d29a09512ec71ec70914ec637a3778f005a219d38e15b0730106fc5b4f4c03c7e91fc97b7e340a723cd915766ac0484c4b0b61c672bba0d957615fa29a26744632140e34d1c7941cd53db33225e6c6b32c136d611d85261d316e8ff6860ce1c7c57bd2f4f36a0fe6636674474dfda1833871f15ef4bd3cda83f998d5826)))) (pC 4454 2 0xa2c175b5640d396c48461a9d8c65255796c4d2))) (pC 4454 2 0xce17c1ef7da5b3b3a3c36d940e97afcd19b7069a228576a2cece8f1b8f6508a5d7c6d2)))) (pS 46 (pS 43 (pS 51 (pC 12646 8 0x323dd24b110d676a202490e03368068fb3ccd0f4443af2430c59ea591a90e3f41f8f897ace3f24b2dc983315f14bd9d06df9b1d853617d0ba4061a8b106a6352198af8a5ecf27976052a601bf31a78c941d353dd99a12f37f98a3bbe046f3442ec481dd4c6a438e14643459d047b92c47dda980944380eda01a3eae834163d52524f561131a60ec57c52f5741aecfc92ec7a31d853617d0cbe65194dab96c4670e3e2bda97a713abe74803546c506a611a90ec57c52f574afe6f2ed4864861f06819e9a33b3f227ecfd9f613eb79a32411a4f833d346ecfba3decfc89fb3ecfb09f5b2348bb0016c79c122fc63531c7803509f97125d800b6537119a38fb33425e6c4ee196722ba4e2331e33b3d84bd9e4d208f8f24bee7ba98d4071c2cce88e9bfb4469c38f8af7a5e9e6d41fccc6f619612c5749c4663c6767b097b3c9a2c9401a53f9d4c6a1601bf4bd7e48ee8f365a6fee34e1c7c57bd2f4f36a0fe6637b6aa5b3e58) (pS 69 (pC 16743 14 0x22389c6c6530662be297b39cc4d111c7b311a4d94e198ae0a5ecf531335bd1529cff4c40ba0cb1c7d5e843cd8955f9fd7297b0b79d76154955f403518555f90cf175c298f1c70a4d8c6c96a0d9466142424f0a50ea167852826c8c06b75f8c29a38e149b350105212c28b60da0da90661602942730ae4e1f22a435a0d929854171c2921369642836a4198526c50b3c29342370ac05aa6ca6d133e19124f91c713f3699cd0ed5344cc8994292e471c4a94e7fa62733dd0668e3eaf421e6c4aafcfeb94bd85bcebb0aa4aafa01a8c2aafc8678bae14c78e38526c3ac404f32aec28ae04570a484d9180d6ebf1853471c29abac404f32aec2b87c8a90d68364a61505c70a484da5a964235d8526c50b3c29342372c7804a31cf492d27d5e843a1c71220131ad02d53622680e3ef9a3fb5899cff4c40ba0cb1c7d5e843cd895589d4c0544a470b08dce4c01aaeb50bb10077d5a438e154bc02519ccd7a434a357710e871c48804c6b4e67b54d889a438fbe68fed62673fd31399ee833471f57a10f36255627530151291c2c237393006abad42ec401df5690e38552582ab9f512452a7d7188d6e165b0b78976149a455e246e40be65b852691564235b8526710d5bd0496a6198526c50b3c293586b2a06c8a10b7cdb0c1b4d3ed64ac41abcd527e68) (pC 12662 8 0x447138d2594c838bc3315f14bacf3784980623d59507178762be29755fb3f24b98f4690362a129a0188a1c4cb4f67d897859d9f925d679b600374cf3197617703693c81ad004a688690b1c2ec06d27bb004b899704f418e152081b49038ae84ab680b1c2881b4903a7e30a78b1c2ee50ea133c2a8))) (pS 62 (pS 41 (pC 16759 9 0x2727f9261de0c49e9f57a10ef70b1d07767e497319104c9444185828ec24d857a7cca3731682d318e16e6f810da077836d9f5801fe0d3c16875deb183f88c8f09573a32dc2cae6fb2c90ab0afd34d032f994652aab96c4670b1f15ed4ba9c4b335395621de0e9a36946aee21d0d3bfa875d8db9bc36c4c821d9a76da02c7dbbe21f6910de1fcde12ae7465b8595cdf659215615fa69a3479b2d18fc0b1a78aecfba3e4a0e6a9d6ccc8974de8b32c5166285caef1594af0a2f047670c4693a9454858e15f427785172ee6a29a5262a9578b6349b95c3c0690b728ec4935284730a4c1190a0a661a52ec2937cda062bc1ece9360d116385266e7672) (pC 16759 10 0x169ec72b59c4b0982c741dd9f925cc634960b30953f309c2c7419be00fef67e4973191f6c0e5af612648ce163e2c169753f681897318d6e5ced353dc16f21761620a097561c99a25a5d50163a0eecfc92e631a511d849b0af4f9946e62d05a631c2dcdf0305d010a6d5e843d1a45394baef58c08f2d91e12ae7465b8595cdf659215615fa69a065f328e64a51119c2c7c57b52ea712ccd4e9af4d1a06d26d5dc43a1638906d07139adb4f4c17068247adfabb8fe23cde12ae7465b85b0d6540d91420b7cd7e8a6899d118fc0a81c69e2c7941cd53db33225d363599628b0189caf6a3176145e08ece188f27528a90b1c2be84ef0a2e5dcd4534a4c552af16c69372b8699e28434c578526a508e6149874850496a50cc2937cda062bc1ecf9360d116385266e767260adf70583ab3064bb2d1eb3e910de63cd1966777daf6a88ce193bed47acf259982b7dc160eacc192ecb47acfa443798f346599ddf6bdaa233864efb51eb3c9665824)) (pC 4454 4 0x323dd24b30eb3ed3c02321c066cfa51f6749b1ea657aa318172bb2b163d19023c7aaef853cbcb1f429c9c6d81920f671b3c330662be297b3ccd0f3464861f0681f8668cecfc89fb3f67d84fade6d828321ab3a08f72588f6a202490e03b68068faba74cd0f546482349f067a68dd9f747bd9f913f67d9f613eb646c52))) (pS 61 (pC 4454 4 0xebc935601a45b0f52198af8a5ecf24237926a91685d88767a90e385a43a419aa31aec61a1a18e1476a3aec4b358c3434071c2a4ec3af24d522ce4b60c3d5071f15f14bd38908de49aa45a17621d9ea438e1690e9066a8c6bb18686863851da8ebb12ec61a19901c70a93b58) (pS 41 (pC 20855 11 0x19299a4739c9d19ac7c58252ea712a19a473139214e1613b9a47111e1613b9927109e16709b0d9a06f90ed03156145717d9f609108df0d252c7ed0309f3189242620dfbb64b69ae8e1638591a80ec743e21c2bf1bc4cb4776c8500db664858f6ef8871f897ea508e615c854d442b85240135becfb06ac3b5063f68191e631255ea13dc29538133096a42ba691ce4e153852664a768526c19ab62b82975d892690) (pS 43 (pC 16743 14 0x9f4c40b54d8c270e3ef9a3fb5891056fb3a05d0668e3eaf421e6c4bb6139858c6e132663bdb184d196378d3f679220ac76740ba0cd1c7d5e843cd891449060be385ee634071c2f4f0eb4da1428f50c70a09f047f0a204e60f71fe651d85826c727676c2730b18dc4d8a10d0b3a095763b124c41bf66b92cde8660e38535a10d0b3f090c9137616f1b281ccd654da699ea032921e8fb3ddec21d6f35fa942730ae4e04c15908466f0aed84e616309a53806b18328662be297b39cc4d261326221aca6d84f196378d3f679220ac7674e67ba0cf1c7d5e843cd897d0bbc28a248305f1c2f731a038e17a7875a6d0a148a8638504f823f851027307b8ff328ec2c1363913626687f32069c762498441bf60355ee633871c29accd0f0f973a636d3e4c80bdd81a369a67a80d090b47ddddec21d6c6bf5284e615c9c09b6b08ec29362859e1499d9db09cc2c6374a6725b06469838f8af8a5e9ce60d6658) (pC 20855 13 0x18e82f1b36ab2834931e77da8f25e64677138d60adf705eab2834831e77da8f29e64677138d2426af66e158450a45505e2c1e975be4ca6e158a50691cf50178b07a5d6f9309dcd23888f0b09dcc93e36e2076167241b9a1433139f4d9b02b4831c2c4b817c6de9a31a4858e17940e51f1f4d9b569263857294dd6c941a47d1c2f160f4badf2613b9a47111e1613b9927109e167241a09824227852620dfbb64b69ae8e16385b04fa61a0df8e8670b1c2c8d40763a1f10e15f8de2454d442b85240106eb4d4e656b338c614abd427b852ab0cd657741b41316e51d897e8aa508e615c9c09984d5215d39c966d5a518e1499929da1c9b066ad8ae0a5d762498a1929da1c9b4ba9eb62b82975d8928))))))))
  h (by decide+kernel)
private theorem Lw {a q o k p v r i l j w c:ℤ}
    (site:C59 a k p v r i l j) (AA0:B9B a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (AFp:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0):
    0≤161795*a-229601*(a%2)+2*o+202225*v+13091*p+80894*r-326704*i+1000032*l-362424*j:=by
 unfold C59 at site
 unfold B9B at AA0
 dsimp only at site AA0
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=AA0
 by_contra! KG
 have f0:0≤a:=OB a0
 have f1:0≤l:=OB ll
 have f2:0≤(1)+(-l):=OB ll
 have f3:0≤ i:=OB ii
 have f4:0≤(-i)+l:=OB il
 have f5:0≤j:=OB jj
 have f6:0≤(1)+(-l)+(-j):=OD ll jj lj
 have f7:0≤p+(3)*l:=OB pl
 have f8:0≤k+(2)*l:=OB kl
 have f9:0≤p+(3)*l+(-4)*j:=OB pj
 have MX:(0≤(-j)∨0≤(-4)+k+(3)*l):=OB AFp
 have Pt:0≤a+(2)*v+(-i)+(8)*l+(-8)*j:=OB ch
 have ZO:0≤a+(2)*l+(-(a%2))+(-2)*(max 0 (-(a+2*r))):=OB fj
 have Mv:0≤v+(4)*l+(-4)*j+(max 0 (-(a+2*r))):=OB v0
 have Qf:0≤(4)+k+(-2)*(max 0 (-(a+2*r))):=OB kr
 have Rc:0≤(1)+q+(-(max 0 (-(a+2*r)))):=OB fq
 have TZ:0≤(max 0 (-(a+2*r))):=OA
 have OO:0≤a+(2)*r+(max 0 (-(a+2*r))):=OA
 have W8:(0≤(-(max 0 (-(a+2*r))))∨0≤(-a)+(-2)*r+(-(max 0 (-(a+2*r))))):=OA
 have MQ:(0≤(-i)∨(0≤(-a)∨(0≤(-2)+a∨(0≤(-5)+(-v)∨(0≤(3)+v∨0≤r))))):=OC reg ii
 have Ko:(0≤(-i)∨(0≤(4)+v∨0≤(2)+v+(max 0 (-(a+2*r))))):=OC fr ii
 have Om:(0≤(-l)∨(0≤(-(max 0 (-(a+2*r))))∨0≤(3)+v+(max 0 (-(a+2*r))))):=OC fl ll
 have RF:0≤q:=OB hq
 have Uw:0≤o:=OB ho
 have VQ:0≤(2)+(-a)+(2)*o:=OB size
 have Xt:0≤(a%2):=OA
 have PA:0≤(1)+(-(a%2)):=OA
 have Vu:0≤a+(-(a%2))+(-2)*(a/2):=OA
 have Z9:0≤(-a)+(a%2)+(2)*(a/2):=OA
 have f29:0≤k+(-2)*c:=OB ck
 have Qb:0≤(-k)+(2)*c:=OB ck
 have Rm:0≤q+(-2)*(q/2):=OB qo
 have yQ:0≤(-q)+(2)*(q/2):=OB qo
 have XJ:0≤o+(-2)*(o/2):=OB oo
 have Zc:0≤(-o)+(2)*(o/2):=OB oo
 have Xc:0≤v+(-2)*(v/2):=OB ev
 have WH:0≤(-v)+(2)*(v/2):=OB ev
 have ZC:0≤p+(-(a%2))+(-2)*(p/2):=OB ap
 have kG:0≤(-p)+(a%2)+(2)*(p/2):=OB ap
 have tH:0≤r+(-(a%2))+(-2)*(r/2):=OC ap rp
 have f40:0≤(-r)+(a%2)+(2)*(r/2):=OC ap rp
 have f41:(0≤(-o)+(-k)+v+(-2)*r∨0≤(-q)+k+(-2)*p+v):=OB u1
 have qG:(0≤o+k+(-v)+(2)*r∨0≤(-q)+o+(2)*k+(-2)*p+(2)*r):=OB u2
 have XW:(0≤q+(-k)+(2)*p+(-v)∨0≤q+(-o)+(-2)*k+(2)*p+(-2)*r):=OB u3
 have f44:(0≤q+(-2)*k+v∨0≤(-2)*a+q+(-k)+v+(-4)*r):=OB v1
 have Sc:(0≤(-q)+(2)*k+(-v)∨0≤(-2)*a+k+(-4)*r):=OB v2
 have f46:(0≤(2)*a+(-q)+k+(-v)+(4)*r∨0≤(2)*a+(-k)+(4)*r):=OB v3
 have Oy:0≤k+(-p)+r+(-4)*((r+k-p)/4):=OC eq de
 have ZE:0≤(-k)+p+(-r)+(4)*((r+k-p)/4):=OC eq de
 have Sp:0≤(-1)+(-161795)*a+(-2)*o+(-13091)*p+(-202225)*v+(-80894)*r+(326704)*i+(-1000032)*l+(362424)*j+(229601)*(a%2):=OB KG
 have f50:(0≤(-(a%2))∨0≤(-1)+(a%2)):=OA
 have f51:(0≤(-i)∨0≤(-1)+i):=OA
 have f52:(0≤(-2)+(-k)∨0≤(1)+k):=OA
 have f53:(0≤(-q)∨0≤(-1)+q):=OA
 have f54:(0≤(1)+(-q)∨0≤(-2)+q):=OA
 have f55:(0≤(-2)+(-(p/2))∨0≤(1)+(p/2)):=OA
 have f56:(0≤(-4)+(-v)∨0≤(3)+v):=OA
 have f57:(0≤(-(a/2))∨0≤(-1)+(a/2)):=OA
 have f58:(0≤(-3)+(-p)∨0≤(2)+p):=OA
 have f59:(0≤(-1)+(-r)∨0≤r):=OA
 have f60:(0≤(-1)+(-k)∨0≤k):=OA
 have f61:(0≤(-l)∨0≤(-1)+l):=OA
 have f62:(0≤(-1)+(-(p/2))∨0≤(p/2)):=OA
 have f63:(0≤(-1)+(-((r+k-p)/4))∨0≤((r+k-p)/4)):=OA
 have f64:(0≤(-2)+(-(r/2))∨0≤(1)+(r/2)):=OA
 have f65:(0≤(-(q/2))∨0≤(-1)+(q/2)):=OA
 have f66:(0≤(-1)+(-(r/2))∨0≤(r/2)):=OA
 have f67:(0≤(-2)+(-r)∨0≤(1)+r):=OA
 have f68:(0≤(-1)+(-c)∨0≤c):=OA
 have f69:(0≤(3)+(-a)∨0≤(-4)+a):=OA
 have f70:(0≤(-1)+(-(a/2))∨0≤(a/2)):=OA
 have f71:(0≤(-((r+k-p)/4))∨0≤(-1)+((r+k-p)/4)):=OA
 have f72:(0≤(-3)+(-v)∨0≤(2)+v):=OA
 have f73:(0≤(-(o/2))∨0≤(-1)+(o/2)):=OA
 have f74:(0≤(2)+(-r)∨0≤(-3)+r):=OA
 have f75:(0≤(-c)∨0≤(-1)+c):=OA
 have f76:(0≤(-o)∨0≤(-1)+o):=OA
 have f77:(0≤(2)+(-o)∨0≤(-3)+o):=OA
 have f78:(0≤(-2)+(-(v/2))∨0≤(1)+(v/2)):=OA
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf a) (.leaf l)) (.branch 3 (.leaf i) (.branch 4 (.leaf j) (.leaf p)))) (.branch 7 (.branch 6 (.leaf k) (.leaf v)) (.branch 8 (.leaf (a%2)) (.branch 9 (.leaf (max 0 (-(a+2*r)))) (.leaf q))))) (.branch 15 (.branch 12 (.branch 11 (.leaf r) (.leaf o)) (.branch 13 (.leaf (a/2)) (.branch 14 (.leaf c) (.leaf (q/2))))) (.branch 17 (.branch 16 (.leaf (o/2)) (.leaf (v/2))) (.branch 18 (.leaf (p/2)) (.branch 19 (.leaf (r/2)) (.leaf ((r+k-p)/4))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,MX⟩,⟨Pt,⟨ZO,Mv⟩⟩⟩,⟨⟨Qf,Rc⟩,⟨TZ,⟨OO,W8⟩⟩⟩⟩⟩,⟨⟨⟨⟨MQ,Ko⟩,⟨Om,⟨RF,Uw⟩⟩⟩,⟨⟨VQ,Xt⟩,⟨PA,⟨Vu,Z9⟩⟩⟩⟩,⟨⟨⟨f29,Qb⟩,⟨Rm,⟨yQ,XJ⟩⟩⟩,⟨⟨Zc,Xc⟩,⟨WH,⟨ZC,kG⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨tH,f40⟩,⟨f41,⟨qG,XW⟩⟩⟩,⟨⟨f44,Sc⟩,⟨f46,⟨Oy,ZE⟩⟩⟩⟩,⟨⟨⟨Sp,f50⟩,⟨f51,⟨f52,f53⟩⟩⟩,⟨⟨f54,f55⟩,⟨f56,⟨f57,f58⟩⟩⟩⟩⟩,⟨⟨⟨⟨f59,f60⟩,⟨f61,⟨f62,f63⟩⟩⟩,⟨⟨f64,f65⟩,⟨f66,⟨f67,f68⟩⟩⟩⟩,⟨⟨⟨f69,f70⟩,⟨f71,⟨f72,f73⟩⟩⟩,⟨⟨f74,f75⟩,⟨f76,⟨f77,f78⟩⟩⟩⟩⟩⟩⟩
end SquareF


theorem Ogk {g D c:E} (cs:c^2=d.k) (ds:D^2=d.Q*d.o)
    (qd:Ou d.Q=0) (gl:g^2=d.lam)
    (link:Ou (c*d.R)=Ou D*d.R^2+
      g*d.R^2*Ou (d.a*d.R))
    (Cit:Ou (d.a*d.P)*d.R=Ou (d.a*d.R)*d.P)
    (dn:Ou (d.a*d.P)≠0)
    {x:L} {i l j:ℤ} (s:d.YC x i l)
    (AFp:j=0∨j=1∧4-3*l≤So x d.k∧4-3*l≤So x d.P∧
     4≤So x d.V+max 0 (-(So x d.a+2*So x d.R)))
    (lj:l=0∨j=0)
    (hi:B9B (So x d.a) (So x d.k) (So x d.V) (So x d.R) (So x d.Q) i l):
    -5*So x d.V-28*l+4*i+20*j≤2*So x (Ou (d.a*d.P)):=by
 have lo:=s.lo;have il:=s.sub;have one:=s.one;have p:=s.ht;have ha:=s.ha
 have hv:=s.hv;have vv:=s.ev;have v0:=s.v0;have fj:=s.fj
 have base:=ugV x (AQs (mul_ne_zero d.an d.pn)) (by rw[uh8];exact AQs dn)
 rw[uh8,map_mul,Tp x (AQs d.an) (AQs d.pn)] at base
 let m:=4*j-4*l-So x d.V
 by_cases mp:0<m
 swap
 ·unfold m at mp
  clear * - mp lj lo il one p ha hv vv base AFp
  unfold So at*
  rcases AFp with z|⟨z,_,pt,_⟩<;>omega
 let r:=So x d.R
 let f:=max 0 (-(So x d.a+2*r))
 obtain ⟨⟨hk,hq⟩,ii,li⟩:=hi
 have AA0:m+l+i≤f:=by
  unfold m at*
  unfold f r
  clear * - mp AFp lj lo il v0 one ii li
  rcases AFp with z|⟨z,_,_,hh⟩<;>omega
 have even:m%2=0:=by unfold m;omega
 have aa:2*m+2*i≤So x d.a:=by unfold f at AA0;unfold r at AA0;clear * - fj AA0;omega
 have rr:2*r≤ -3*m-3*i-l:=by
  unfold f at AA0
  clear * - aa lo one AA0 mp
  omega
 have cN:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have dN:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←ds,z,zero_pow (by decide)]
 have gN:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have qr:=AqY x d.qn qd
 have oe:=AqY x d.onz d.od
 have qo:m≤So x d.Q∧m≤So x d.o:=by
  have keep:=s.B9M
  unfold f r at AA0
  change So x d.Q%2=0 at qr
  change So x d.o%2=0 at oe
  clear * - aa keep hq AA0 qr oe lo one even
  omega
 have dh:m≤ord x (ext D):=by
  have h:=congrArg (fun y=>ord x (ext y)) ds
  rw[map_pow,map_mul,Vj x (AQs dN),Tp x (AQs d.qn) (AQs d.onz)] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold So at qo
  omega
 have ch: -1≤ord x (ext c):=by
  have h:=congrArg (fun y=>ord x (ext y)) cs
  rw[map_pow,Vj x (AQs cN)] at h
  norm_num only [Nat.cast_ofNat] at h
  have lb:=s.hk
  unfold So at lb
  omega
 have gn:ord x (ext g)=0:=by
  have h:=congrArg (fun y=>ord x (ext y)) gl
  rw[map_pow,Vj x (AQs gN),d.lo] at h
  omega
 have rN:Ou (d.a*d.R)≠0:=by
  intro z;apply mul_ne_zero dn d.rn;rw[Cit,z,zero_mul]
 have id:g*d.R^2*Ou (d.a*d.R)=Ou (c*d.R)+Ou D*d.R^2:=by
  rw[link,add_comm (Ou D*d.R^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have lhs:=AQs (mul_ne_zero (mul_ne_zero gN (pow_ne_zero 2 d.rn)) rN)
 have res:m+2*r≤ord x (ext (g*d.R^2*Ou (d.a*d.R))):=by
  rw[id,map_add]
  rw[←min_self (m+2*r)]
  apply uhn x (by rw[←map_add,←id];exact lhs)
  ·by_cases z:Ou (c*d.R)=0
   ·left;rw[z,map_zero]
   right
   have h:=ugV x (AQs (mul_ne_zero cN d.rn)) (by rw[uh8];exact AQs z)
   rw[uh8,map_mul,Tp x (AQs cN) (AQs d.rn)] at h
   clear * - ch h rr mp even one lo
   unfold r at*
   unfold So at*
   omega
  ·by_cases z:Ou D=0
   ·left;rw[z,zero_mul,map_zero]
   right
   have h:=ugV x (AQs dN) (by rw[uh8];exact AQs z)
   rw[uh8] at h
   rw[map_mul,map_pow,Tp x (AQs z) (pow_ne_zero _ (AQs d.rn)),Vj x (AQs d.rn)]
   norm_num only [Nat.cast_ofNat]
   unfold r at*
   unfold So at*
   clear * - h dh even
   omega
 rw[map_mul,map_mul,map_pow,Tp x (mul_ne_zero (AQs gN) (pow_ne_zero _ (AQs d.rn))) (AQs rN),
   Tp x (AQs gN) (pow_ne_zero _ (AQs d.rn)),Vj x (AQs d.rn),gn] at res
 norm_num only [Nat.cast_ofNat] at res
 have h:=congrArg (fun y=>ord x (ext y)) Cit
 rw[map_mul,map_mul,Tp x (AQs dn) (AQs d.rn),Tp x (AQs rN) (AQs d.pn)] at h
 clear * - h res rr p il lo one
 unfold m r at*
 unfold So at*
 omega
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000


namespace Data

set_option maxHeartbeats 35000000
set_option maxRecDepth 16000
namespace Local77A
open ProximityPrize.SubmissionBinaryLower
private def Xo:Lean.RArray ugQ.Lh:=(Kh 38 (Kh 19 (Kh 9 (Kh 4 (Kh 2 A1t AwF) (Kh 6 (Kh 5 (Ly (Kr Kt A4M)) (Ly (Kr Kt AaT))) (Kh 7 (Ly (Kr Kt A1u)) (Kh 8 (Ly (Kr Kt AJ2)) (Ly B9n))))) (Kh 14 (Kh 11 (Kh 10 (Ly (Kr Kt (KH (KH Aqc ASm) AsR))) (Ly (Kr Kt (KH (KH (KH (KH (KH BSO (OQ 6 AuB)) BXX) (OQ (-4) BQw)) (OQ 3 A4M)) AsR)))) (Kh 12 (Ly (Kr Kt BVL)) (Kh 13 (Ly (Kr Kt BLI)) (Ly (Kr Kt Bfv))))) (Kh 16 (Kh 15 (Ly (Kr Kt Arx)) (Ly B5h)) (Kh 17 (Ly (Kr Kt AXJ)) (Kh 18 (Ly (Kr Kt (KH (KH Aqc Aad) (AGA 4)))) (Ly (Kr Kt BNh))))))) (Kh 28 (Kh 23 (Kh 21 (Kh 20 (Ly (Kr Kt (KH Bfw BNh))) (Ly (Mu AmK (Kr Kt (KH BvS Bfx))))) (Kh 22 (Ly (Mu A1v (Mu (Kr Kt (KH Bfw AmL)) (Kr Kt (KH (KH BvS BD1) ATo))))) (Ly BNi))) (Kh 25 (Kh 24 (Ly A7V) (Ly (Mu A1v (Mu BPO (Mu BQx (Mu AUx (Mu BA4 (Kr Kt (KH (KH Bh0 BMT) BPP))))))))) (Kh 26 (Ly (Mu (Kr Kt (KH (KH BAC BAD) BD1)) (Kr Kt (KH (KH (KH (KH BAC BAD) AKo) BLJ) BD1)))) (Kh 27 (Ly (Mu (Kr Kt (KH (KH Bye BXX) Apx)) CXk)) (Ly (Mu (Kr Kt (KH (KH (KH (KH Bye BXX) AyL) CXl) Apx)) BbO)))))) (Kh 33 (Kh 30 (Kh 29 (Ly (Mu (Kr Kt (KH (KH (KH BAC (OQ (-8) AuC)) AyL) BD1)) (Kr Kt (KH (KH (KH (KH CNP (OQ (-12) AuB)) BAD) AyL) BD1)))) (Ly (Mu (Kr Kt (KH (KH (KH Bye (OQ 8 AuC)) AKo) Apx)) (Kr Kt (KH ATc BXX))))) (Kh 31 (Ly (Mu (Kr Kt (KH (KH (KH (KH Aft (OQ 12 AuB)) BXX) AKo) Apx)) (Kr Kt (KH Ae5 BAD)))) (Kh 32 (Ly (Kr Kt (KH CDa AmL))) (Ly (Mu Bfz Aaz))))) (Kh 35 (Kh 34 (Ly (Kr Kt (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH (KH BCt (OQ 6 Arx)) (OQ (-12) AUL)) CDb) BAD) (OQ 4 BQw)) (OQ (-10) APU)) (OQ (-27) A4M)) (OQ 5 AaT)) (OQ 24 A1u)) (OQ (-12) BPQ)) AwH))) (Ly (Mu (Kr Kt (KH CXj AwH)) (Kr Kt Bfy)))) (Kh 36 (Ly BkN) (Kh 37 (Ly (Mu Avk BPO)) (Ly BPS))))))) (Kh 57 (Kh 47 (Kh 42 (Kh 40 (Kh 39 (Ly (Mu (Kr Kt (KH BY8 AwH)) (Kr Kt CSI))) (Ly (Mu (Kr Kt (KH B5i AwH)) (Kr Kt CrB)))) (Kh 41 (Ly (Mu Cjx C8B)) (Ly BkO))) (Kh 44 (Kh 43 (Ly (Mu (Kr Kt (KH B10 AwH)) (Kr Kt BpU))) (Ly (Mu (Kr Kt CDa) (Kr Kt (KH (KH AuB BLK) AwH))))) (Kh 45 (Ly CHj) (Kh 46 (Ly (Mu (Kr Kt (KH CDa AwH)) (Kr Kt (KH AuB BLK)))) (Ly (Mu (Kr Kt (KH BY8 AmL)) (Kr Kt (KH CSI CHk)))))))) (Kh 52 (Kh 49 (Kh 48 (Ly A4O) (Ly CDg)) (Kh 50 (Ly Cdn) (Kh 51 (Ly (Mu (Kr Kt AuC) (Kr Kt (KH B1x AwH)))) (Ly CrD)))) (Kh 54 (Kh 53 (Ly CrE) (Ly (Mu BvU A1v))) (Kh 55 (Ly (Mu (Kr Kt AN4) (Kr Kt (KH BB3 AwH)))) (Kh 56 (Ly CNT) (Ly CXm)))))) (Kh 67 (Kh 62 (Kh 59 (Kh 58 (Ly Cdk) (Ly CNQ)) (Kh 60 (Ly (Mu (Kr Kt (KH (KH AuB B5j) AwH)) (Kr Kt (KH Byf CDd)))) (Kh 61 (Ly BdT) (Ly BSR)))) (Kh 64 (Kh 63 (Ly (Mu (Kr Kt (KH BQw CHk)) (Kr Kt (KH Bh1 AmL)))) (Ly AON)) (Kh 65 (Ly (Mu (Kr Kt (KH (KH AuB B1x) AwH)) (Kr Kt (KH Byf AuC)))) (Kh 66 (Ly (Mu (Kr Kt (KH BVM AwH)) (Kr Kt (KH AuC BLK)))) (Ly C8D))))) (Kh 72 (Kh 69 (Kh 68 (Ly (Mu (Kr Kt (KH AuA AwH)) (Kr Kt B1y))) (Ly (Mu BQx (Kr Kt BB3)))) (Kh 70 (Ly (Mu (Kr Kt BY8) (Kr Kt (KH CSI AwH)))) (Kh 71 (Ly (Mu Cj2 B9q)) (Ly (Mu (Kr Kt (KH CXj (AGA (-3)))) (Kr Kt (KH Bfy ATo))))))) (Kh 74 (Kh 73 (Ly (Mu B5l CzH)) (Ly (Mu (Kr Kt (KH C8C (AGA (-3)))) (Kr Kt (KH CNS ATo))))) (Kh 75 (Ly (Mu (Kr Kt (KH AuB B1x)) (Kr Kt (KH (KH Byf AuC) AwH)))) (Kh 76 (Ly (Mu (Kr Kt B5i) (Kr Kt (KH CrB AwH)))) (Ly (Mu (Kr Kt (KH B10 AmL)) (Kr Kt (KH BpU CHk)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (.step 26 (.step 27 (.step 30 (.step 29 (.step 34 (.step 28 (.step 35 (.step 25 (.step 20 (.step 36 (.step 37 (.step 38 (.sum 17 14 0x34098a0460421200f85074503240122e0788030081414082803970105002) (.sum 15 13 0x604c909421210230842807c40f041c302860342051408280e)) (.sum 18 12 0x3012be046041100842880f8d03c0a0e920320c07828102c0209006)) (.sum 15 13 0x2848c08c210b01f183c406480a100d08141024a0404042002)) (.sum 15 7 0x1011901f103c206420a04120806)) (.step 37 (.sum 18 13 0x2e84a581182842680f8203c160e0903248090381e24061481432041880e) (.sum 18 13 0x3c04a5811a90440a109a03e080f05838240c92024600789018320425008))) (.step 36 (.step 38 (.step 25 (.sum 17 11 0x48131808c1042041b160c9c03c601228082802050085802) (.step 39 (.step 37 (.sum 16 13 0x884a20460842203e183810322024181e1018281420122810280e) (.sum 16 13 0xc04a404e204650440842203e183810322024401e101828109008)) (.sum 14 6 0xc13a04420e88324079004))) (.step 20 (.sum 17 13 0xe04c90230c1103084103c0c1c1c0a04040401e380d08048f0201008) (.step 24 (.sum 18 13 0x2004c9011860440c108a83c260e0f030400a050201c079001a22049a00c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 18 13 0x3c0462811050421c0f050384c0c1302822081d01e4c06840160c0495010) (.step 24 (.step 40 (.sum 15 10 0x2828204cc08c41104211838206080798092810) (.sum 16 13 0x9050a04c604610440842503c2838802830242020501a2810800c)) (.step 24 (.sum 20 13 0x96046190440c842008380e8300c82801022128205d81e0e81a1f0161f8100600c) (.sum 13 3 0x4131090830)))))))) (.step 25 (.sum 16 13 0x5848c04620441042103810321020301a18183012501010080806) (.sum 14 13 0x3048811b044210a03e60e103280910184052012a042008)))) (.step 35 (.step 25 (.step 20 (.step 36 (.step 37 (.step 38 (.sum 17 14 0x3e0980842181f0a0e85070283268122e078d0300814140828038d0102802) (.sum 16 13 0x504c084ac0460842903e303c30322828281a08142810080e1806)) (.sum 18 12 0x3012be046041100842880f8d03c0a0e920320c07828102c0209006)) (.sum 15 13 0x2848c08c210b01f183c406480a100d08141024a0404042002)) (.sum 15 7 0x1011901f103c206420a04120806)) (.step 32 (.step 37 (.sum 18 13 0x2e84a58118284258100403e0e0e0903248090381e24061481432041880e) (.sum 18 13 0x3c04a5811a90440a1096040100f83838240c92024600789018320425008)) (.step 37 (.step 36 (.step 38 (.sum 17 14 0x20098604a60230410980802838141928091003c5018300a14040c01c3002) (.step 41 (.step 42 (.step 43 (.sum 21 13 0x4c0562b02a0b01490408c090420341c0120d84404c1c01e0880c0b4041b001d7c008) (.sum 19 12 0x380ac2814a902300842900800a0e0140f0081405020280389c0409006)) (.step 44 (.step 45 (.sum 15 12 0x80b5812a02310428080a07a80d2818202940430070806) (.step 20 (.sum 18 14 0x10160a0540814a484a021088040020e0802804098281e1c06808140a041280e) (.step 46 (.sum 15 12 0x40b8816902c2054e094811a02008381064407880a300e) (.sum 19 12 0x140b86816a00230104280080020e00419040280803408050280808006)))) (.sum 16 12 0x7058405420521848f04a204008381826181a1818900e2006))) (.step 47 (.sum 17 14 0x2c0bc8052d02514109008038382c194407a00348018800a64042401c1006) (.sum 19 13 0x2205e500a500130d8244204a02084a0100141e078322002814040d00705006)))) (.step 41 (.step 42 (.sum 20 14 0x34054100521804890046050424c04001838028360202601018190107800ee400813002) (.step 47 (.sum 17 13 0x605e682460118608580400c1c060c880342018200b1805160203006) (.sum 16 9 0x205e2054804a204640400816400e080a0806))) (.sum 17 14 0x100a4e0484025501186085c040141c120c840481018200b3005160207002))) (.sum 17 14 0x30094c04660220410980802838141910099203c2018280848020200c1002)))) (.step 40 (.sum 17 11 0x4a143008c40441021040e05040e81e240b04048b020800e) (.step 36 (.step 48 (.step 20 (.sum 16 12 0x50602050c046104208382828401e481a1018101408125010) (.step 37 (.step 44 (.step 25 (.sum 15 13 0x405820c021430230842407880c94141820803ca06840a2810) (.step 45 (.sum 15 10 0x202d6050808c4108410301ea034a06080a5010) (.sum 18 12 0x40168a060b01181042020e00832100a0302020078401a080505010))) (.sum 15 12 0x40b0c1814286046108420a0c0f281a203020514080806)) (.step 25 (.sum 15 14 0x10255060c08c4110421203c4064a0a0410381e5034a0408041006) (.sum 17 13 0x1804a10303011980881042141c0a0c8804c1020500f08060a0212008)))) (.step 44 (.step 25 (.sum 17 12 0xa02c58181808c1042241e020d940649020700f18048a020a008) (.step 39 (.step 37 (.step 47 (.sum 15 12 0xc0bd01820281042107020c8810401e8034806100a5010) (.step 49 (.sum 14 4 0x818a05e4160804) (.step 50 (.sum 19 14 0xc03230062440c1b01180821058380106c4009868100a01e1003014040c0071e008) (.step 32 (.sum 18 13 0x2205ea0128c0601812200500410a8040160e0083658090b018400485010) (.sum 19 14 0x140324a05e5009418121002801042a0080160e0041b16024160304004828080e004))))) (.sum 17 13 0x1804a602758181808c10422c1c020d9404c4020200f14060a020c008)) (.sum 14 6 0xc13a04420e88324079004))) (.sum 13 9 0x105883021220a083841a2099048818))) (.sum 17 11 0x2c123008c2042081c0a08060341818180b0805020247010))))) (.step 35 (.step 25 (.sum 18 11 0x3e046141100842880f8d03c0a0e920320c0502810080209006) (.step 32 (.step 51 (.step 40 (.step 38 (.step 52 (.sum 16 10 0x1068985050660842203e281e08142810a00e1000) (.sum 13 5 0x106882640f903c800)) (.sum 20 12 0x4604c8a0505c06610046070422e0400403e0783a0383623010a800e02000)) (.sum 18 11 0x2405058199604408108c03e020f0083604070c014280405000)) (.step 28 (.sum 17 10 0x140cc80461020080f830703832380a0403ba0181000) (.step 36 (.step 24 (.sum 19 13 0x1e0662408c081100c211204012070360c83c180c0260103c18060ec0a5200c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 16 12 0x2066604608426040103828324030081e58142810180eb80c) (.step 24 (.step 53 (.sum 14 4 0x81a906620c2010) (.sum 19 13 0x786a3c0cc4811810220184224080240e06c190c0260103c18060ec0a5200c)) (.step 24 (.sum 18 12 0x1811808421810010380a0c850300a07820161605008104e03ad80c) (.sum 15 10 0x4242066107020c881808261048206080a400c)))))) (.sum 17 12 0x142420198c08c08423020040e0506418162c0a04042c0180800)))) (.step 28 (.step 40 (.step 54 (.step 39 (.sum 16 13 0xd04e806cf05020424040803e58384832601eb014a010400e1002) (.sum 16 9 0x304e80464040083a08321014300e700c1002)) (.sum 13 3 0x41b103c800)) (.sum 17 14 0x2a0a1a04648220610a0080603e141c140c8c0483018800a1e04380184002)) (.step 40 (.step 24 (.sum 16 13 0x5050c0461042c0402838283250304026301e2018601410061002) (.step 24 (.sum 16 12 0x2050c0461042c04008380832503020162014301010061002) (.step 24 (.step 21 (.sum 16 13 0x5050c0461042c040283828321030502a4026281e201860141806) (.step 21 (.sum 16 12 0x4050c0461042c040283828325030402a281e601450101806) (.sum 18 14 0xa8140c04604108c040020f00836040c0602a10098281e080605010600381806))) (.step 24 (.step 38 (.sum 19 13 0x4404c3a0a00810860200303a130700e0c9600f090141402030038180113000) (.sum 17 11 0x813270a060460421181005060181e040a0a041401c1802)) (.step 24 (.step 21 (.sum 16 14 0x1050c0461042c040303830321030502a5026281e28187014400c1806) (.step 21 (.sum 15 7 0x20e0419103020544051807700c) (.sum 18 14 0xa4140c04604108c040020f00836040c0702a14098281e0a0605010600381806))) (.step 38 (.sum 19 13 0x4404c3a0a00810860200303a130700e0c9600f090141402030038180113000) (.sum 16 12 0xa04c4050c0461042c04028382832d0306014501030025000))))))) (.step 55 (.step 20 (.sum 17 13 0xa06e082868118a08808428020040e0306c702820130c06850202006) (.step 56 (.sum 17 13 0xe070503768143408d304404214010020783836380e0c05050202006) (.step 47 (.sum 16 14 0x205ed050804660441042804008380832401a201850145010c00c1006) (.sum 15 8 0x40bc81c20234040102d00304050806)))) (.sum 18 14 0x301b9c050281102042301002838160c8802408068501848050a010800303002)))))) (.step 20 (.step 36 (.step 40 (.step 25 (.sum 17 13 0x13850302302108507450322414120984040481e040a0a041401c2806) (.step 28 (.step 24 (.step 38 (.step 43 (.sum 15 9 0x6056409901408212830c03ca05880a0800) (.step 57 (.step 48 (.sum 16 12 0x8060605060461842603e283850327830781eb814a00c3000) (.step 47 (.step 58 (.sum 13 3 0x41d10bc860) (.step 54 (.sum 14 11 0x206c81d2050210a03ea0c2828607a81a2050804) (.sum 13 3 0x41b103c800))) (.sum 17 11 0x20178c0c10072401f040e0406c081620072003010143800))) (.sum 17 10 0x2c0e4904c3c28181181084283214181c07860244004))) (.sum 16 11 0xa04c4050c04610425030682818261820181e501a1014)) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 48 (.sum 16 12 0x806060461842603e283850326030481eb8147810180eb80c) (.sum 14 3 0x206040c0820)) (.step 24 (.step 51 (.sum 18 12 0x5c19ae050201182042200f8083a040d8a01e28043000e060104000) (.sum 14 3 0x10668140830)) (.step 24 (.sum 15 5 0x83010502069007400c) (.step 38 (.step 59 (.step 57 (.step 60 (.step 48 (.step 43 (.sum 16 12 0x9056406030761850184208381032781e301638144810200c) (.step 53 (.step 54 (.step 58 (.sum 17 13 0x1a0743036401e03084603e141c140c8903cb8143c080603970184002) (.sum 16 12 0x6074606c80601842603e28385032481eb8147810180eb80c)) (.sum 13 3 0x41b103c800)) (.sum 17 13 0xf06a6830181e180a03042601f140e14064f01eb80a5003030046000))) (.step 43 (.sum 14 9 0x30564182072214084220da81e6059010) (.step 58 (.sum 15 4 0x80e8418103c0802) (.step 53 (.step 61 (.step 62 (.step 63 (.sum 19 12 0x200fd1e14020211003e02074080d8a00f078161902090038180200800) (.sum 17 11 0x181f8c0f8186a28300c0f8107008360c0b02051b01db80c)) (.sum 17 11 0x581f300e890560830141401084283224101c07860242810)) (.sum 15 10 0x203d407830a0410a01f0820b03ca05880a2810)) (.step 54 (.sum 14 11 0x206ca1aa074814084280fa828607a81a2050804) (.sum 13 3 0x41b103c800)))))) (.step 54 (.step 48 (.step 51 (.sum 18 12 0x5c1983060201b2e050201182042200f8083a040d8601e28043000e) (.sum 16 6 0x30661060083810322014800c)) (.step 58 (.sum 15 11 0x181d2830306cc0e4612181f0838106c2050c07380c) (.step 43 (.sum 15 9 0x405680e861408210820b03ca05880a2810) (.step 62 (.step 63 (.sum 15 12 0x80fc81818367850208500f901c381e102c40520094810) (.sum 17 12 0x203f101f060c0206c0824080f8107018280c0d04051201d300c)) (.sum 17 11 0x581f120ad80740830141401084283224101c07860242810))))) (.sum 13 3 0x41b103c800))) (.sum 15 7 0x181c98261044107420c880f1004)) (.step 53 (.step 48 (.sum 17 12 0x4030181da408c1842141c140c8f03cb8143c080603970183000) (.sum 13 5 0x106083b413103c800)) (.sum 17 12 0x3c35381d900986050902306108507050325c0f2e05140187000))) (.sum 13 3 0x4131090830))))))) (.sum 16 13 0xc85060460842183a3838083268286826281e18142810600e0800))) (.sum 14 5 0x18502121044205200c)) (.step 64 (.step 25 (.sum 18 12 0x90200884830118a04404108e03a4c0c88820180505010100209806) (.step 65 (.step 43 (.sum 19 12 0xf00ac6020b8824180420607406080880d088186a02c6005218080c00c) (.step 57 (.step 28 (.step 48 (.sum 16 12 0x8060784860461842603e28385032b8147810180eb80c3000) (.step 58 (.sum 18 12 0x801d1d060881c8284802109303e080e048360a058680e3a0307000) (.sum 15 10 0x203a5048208500f8410101a1030805880a3010))) (.sum 14 4 0x815a08220e8838)) (.sum 20 12 0xa4072240562a082120480a044010420f83a1483212020060140501004008))) (.sum 16 11 0x20823048a04610440842083610281020101a10161810))) (.sum 17 13 0x408058246011840882042081b080a05040301a040c1005820286010))) (.step 28 (.step 36 (.step 25 (.step 40 (.step 24 (.sum 16 14 0x5050c04610423038083248300828501e081a081610146812c00c0802) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 19 14 0x300230804202074080c938182102c0c05032081080f2701a10028a0040200701006) (.sum 19 13 0x750504808c0c108401e04038260604c0b09814068201803c0c05078083c00e))) (.step 24 (.sum 19 12 0xb80a06011810210183a0206c080c854180a01e14020c0038340202002) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 18 14 0xc01184042500ea80324e0c3782c90099002090079381a100514010080394006) (.sum 14 6 0x20f083880c202c40a0822))) (.sum 18 12 0xb8140c04604108603a020d8b832540c0501e14041800e22010b802)))))) (.sum 14 5 0x18502121044205200c)) (.step 40 (.step 38 (.sum 14 5 0x204c20a08244078800) (.step 24 (.sum 17 11 0x18130c0a120460c210a0e0a0647830240f2e05140187004) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 17 13 0x120460c210a0e0a064a0300c14060907040601e5c0a1e040301cb80c) (.step 24 (.sum 21 12 0x24026508140a808c0704202c1e0040e00706c2b0300581002807846020a800e) (.step 24 (.sum 16 7 0x838103218302014600ee00c0804) (.sum 13 3 0x4131090830))))))) (.sum 14 5 0x18502121044205200c))) (.sum 19 11 0x8c1224023060420606c180a03c100b01a050302c058180913010)) (.step 36 (.step 25 (.step 40 (.step 24 (.sum 17 12 0xc82830118208430382018140985044501e080b040501024a00e) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 16 13 0xb85060460842183a30381030682c5826201e101a08142810600e) (.step 21 (.sum 18 14 0xb0140c04604108403c100c85030140b0502a140a03820180781014500382006) (.step 21 (.sum 18 12 0x9c140c046041085030140b0402a140a0182010078101414041400e) (.sum 18 13 0x2e050301181042120f00836100c85030180a83820180785010600382006))))) (.step 24 (.sum 19 12 0xb80a06011810210183a0206c080c854180a01e14020c0038340202002) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 19 14 0x180230404228074800e0401913830af05910098a00f1381a0802850040100704006) (.sum 13 8 0x81e40ca06102c814208103c806))) (.sum 18 12 0xb8140c04604108603a020d8b832540c0501e14041800e22010b802)))))) (.sum 14 5 0x18502121044205200c)) (.step 40 (.step 24 (.sum 16 12 0x5050c046104228382832503040261020401e201860141004) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 21 (.sum 16 12 0x5050c0461042283828321030502a40261820401e20186014) (.step 21 (.sum 16 11 0x4050c0461042283828325030402a1820401e60145010) (.sum 18 13 0x2a050301181042020f00836040c0602a10098182010078201814041800e))) (.step 24 (.sum 18 13 0x2c050301181042040e81838020d8503008098401e040605010600382004) (.step 24 (.step 21 (.sum 16 13 0x1050c0461042303830321030502a50261820401e28187014400c) (.step 21 (.sum 15 7 0x20e0419103020544051807700c) (.sum 18 13 0x29050301181042020f00836040c0702a14098182010078281814041800e))) (.sum 16 12 0xc85060460842183a38380832d030281e18142810600e7000)))))) (.sum 14 5 0x18502121044205200c))) (.sum 17 11 0x2c123008c2042081c0a08060341818180b0805020247010)))))) (.step 25 (.step 35 (.step 37 (.step 36 (.step 38 (.sum 17 13 0x1f04c04210c0f85074283268122e078d0300814140828038d0102802) (.step 20 (.sum 16 13 0x504c084ac0460842903e303c30322828281a08142810080e1806) (.sum 15 7 0x1011901f103c206420a04120806))) (.sum 17 11 0xa122c08c0842701f160f10064081414090a04090104006)) (.sum 18 12 0x2812be0460210a203e3e0f0283a480c8281e020502810260209006)) (.step 36 (.step 66 (.step 28 (.step 48 (.sum 20 14 0x23060bc0846c046090420183a098381d8322a01e0601a03018380142d0102000c1d802) (.step 24 (.sum 17 13 0xa060a04202120c08c0842241d120e0406c283030130c06030281812) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 14 3 0x206040c0820) (.step 24 (.step 53 (.sum 19 13 0x5c06a3008c081080c1e0183a0206c080c854180a01ecc020c0038340202002) (.sum 17 13 0x286a503050210109060460421120e89070203630130c06030281812)) (.step 24 (.sum 13 6 0x20c083a41c20c204c822) (.sum 16 12 0xc0461042283a283808363032e030a0245018601250103002))))))) (.step 34 (.step 37 (.step 48 (.step 20 (.sum 18 13 0x11060901183042020e020322a0a0e01e3206810180c05028123c0402002) (.sum 15 14 0x2830084ac08c210901e20325050208180f281a1028a0404071006)) (.sum 15 10 0x1030104a8108212041c0836104c209040c100e)) (.sum 17 14 0x28094a04480423011820843038081910098f03c101a140c14041a0100806)) (.step 40 (.step 24 (.sum 16 13 0xf05040846046084218381032283030261822281e1814600e1002) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 23 (.sum 18 12 0x4814280846011820420c0f0d032280c0a02e12080981e300506806) (.step 23 (.sum 19 12 0xce0a020211202303042040703c0c06817038201603c1405078083400e) (.sum 18 13 0x2b050301181042020e00836040c0502e04088102010078181814041800e))) (.step 24 (.sum 19 13 0x5c0503008c081080c1e0183a0206c080c854180a01e14020c0038340202002) (.step 24 (.sum 16 10 0x8084103c303220300820081e2014600ee00c1806) (.sum 18 13 0x2e050301181042180e80836160ca103014078501060038280416008c000)))))) (.sum 14 5 0x18504110848205200c)))) (.step 28 (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 18 14 0x8814040843011810421e0e83038020c9082c3c098501e060685010480380802) (.sum 18 13 0x1a85040213004610108103a1c0e0402c0808828205a07848163c048f810))) (.step 20 (.sum 18 13 0xd05040213004610108103a040e0402816081201e4c0687818140494010) (.sum 18 12 0x4c1410084c01184042040f040281a081201e5406888180c0494010))) (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 18 14 0x881404084301181042120e83038020c9082c3c098501e060685010480380802) (.sum 18 13 0x35850402130046101081038100b0202216081981e1e058301232041800e))) (.step 20 (.sum 18 12 0x341410084c01184042040e0402816081201e4c0687818140494010) (.sum 18 12 0x4c1410084c01184042040f040281a081201e5406888180c0494010))))) (.step 20 (.sum 18 13 0x110489011830420c0c8302812080801a0a06020160c0503012340403002) (.sum 19 11 0x8c1224023060420606c180a03c100b01a050302c058180913010)))) (.step 35 (.step 20 (.step 40 (.step 28 (.step 38 (.sum 17 11 0x5813080a01042301f0a0e850702832800f18050a0208000) (.step 51 (.sum 17 11 0x30199409960500821180f810780836101408098a021800e) (.sum 15 9 0x206620a020e841c08322050409880a400c))) (.step 38 (.sum 17 10 0x2c09840500821180f850702832800f18050a0208000) (.step 52 (.sum 15 11 0x181a202640502084a0e14195028a04cc07b00a5010) (.step 51 (.sum 17 11 0x30199409960500821180f810780836101408098a021800e) (.sum 15 8 0x40cc414041c08322050409880a400c))))) (.step 67 (.step 32 (.step 28 (.step 34 (.sum 18 14 0x58112c08618140604218101e03e260e1483278091a01e3c062401478040b002) (.sum 19 14 0xf0222c086a80a01810830201e03e13070520c8f0120f0187c0287804340060b002)) (.step 34 (.sum 16 14 0x404440862050404610428040183838326024401e3018601450101002) (.sum 18 14 0x28110c086701402042301002838160c8802408068501848050a010800303002))) (.step 28 (.sum 18 14 0x8821860500c1092040060e85838260c8602430078301858050f01040030d002) (.step 34 (.step 51 (.step 37 (.step 36 (.step 38 (.sum 17 13 0x1004c30431814020846040141c0a0c94048801e280c18050a0203002) (.step 43 (.sum 15 9 0x3056a09821404214028304ca06840a2810) (.sum 18 11 0x1a0562813200860410a00400a0e02832180505010100208006))) (.sum 17 13 0xe04890430c10a408018380c19180a100341018100b18051a0209002)) (.sum 19 14 0x240251e066080883821818211204002074020e0041b060241c03c0c060780808002)) (.sum 15 8 0x40cc811041c08322050409880f4008)) (.sum 17 14 0x100886086702804108c08008380419080a080341018300a1404200183002)))) (.step 28 (.step 57 (.sum 18 13 0x2c072c41405042780f8183a320e0c83290090701e48062901464042c00c) (.sum 15 5 0x4072808c80f841e0832)) (.step 32 (.step 57 (.step 36 (.step 34 (.sum 17 13 0xb044403920141c08c2842b020120e100652024480f24061e028c810) (.sum 14 5 0x10442121850205200c)) (.sum 17 12 0xa024601c8b0a04042c0201a0e0d0643816b80a4204300189800)) (.sum 15 5 0x4072808c80f841e0832)) (.sum 13 3 0x221a08c840))))) (.step 32 (.step 28 (.step 40 (.step 53 (.step 36 (.step 38 (.sum 14 5 0x204c20a08244078800) (.step 52 (.sum 16 11 0xe068604ca046184228385032481eb8147810180eb80c) (.sum 15 11 0x101a30263048808d010101f083c10644051807700c))) (.step 51 (.sum 17 12 0x603314122c0a01042301f020f0106c0828041214043001c2800) (.sum 18 11 0xe066041a8804608100203e060e038320405870140403a500c))) (.step 57 (.sum 15 9 0x4072207840e141428242028c03b8060800) (.sum 15 5 0x4072808c80f841e0832))) (.sum 15 11 0xc1420232040207820e04192828504840520060800)) (.step 36 (.step 40 (.step 38 (.sum 14 5 0x204c20a08244078800) (.step 24 (.sum 17 13 0x1404c1c2448118308520400c1c180c8f0602026080c36050401d400c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 17 12 0xb0230a10ac080403e1c1c240ca4060381ea40a32040d01dc80c) (.step 24 (.step 51 (.sum 17 13 0x120668026281406090c0460821301007078083638141c090a021800e) (.sum 14 3 0x10668140830)) (.step 24 (.sum 18 12 0x1811808421810010380a0c850300a07820161605008104e03ad80c) (.sum 13 3 0x4131090830))))))) (.step 34 (.sum 15 13 0x304440a181184216040107080c88145024403c806180a2810) (.sum 14 5 0x10446140848205200c))) (.step 40 (.step 52 (.sum 16 12 0xa0682050a04840462042404018382832301670147010400c) (.step 53 (.step 51 (.sum 17 12 0x603358140a0901042301f020f0106c0828041214043001c2800) (.sum 17 11 0x2019820d4206820231010010701832080b0c050201d500c)) (.sum 17 12 0x64351814190916046142158100807c3838481952052c0189000))) (.sum 15 13 0x3050509181184216040306480a10120816702880430061800)))) (.step 36 (.step 34 (.step 28 (.sum 16 10 0x204480464040183c1038083230283024101e1002) (.step 68 (.step 37 (.step 43 (.step 69 (.sum 17 11 0x58228c0ad00880821020e010644028400f1006840285010) (.step 44 (.step 70 (.step 46 (.sum 20 14 0x6805c4808c36058b4046030426c0401083801836160263801e0b0180f0104800e74008) (.step 63 (.sum 20 14 0x2407e1c05c4804603042240400183c01836010260081e008180f0104800e8900804806) (.step 45 (.sum 15 12 0x80b5812a02310428080a07a80d2818202940430070806) (.sum 16 10 0x405a207e704a60468040083808321014300e1006)))) (.sum 19 14 0x1204612058401150c12830212404007070320c8380f0e01a0e0307c050f0081f00e)) (.sum 15 8 0xc0b102288252848204c20608071806))) (.sum 15 6 0x102b4046808020a04120806)) (.sum 17 14 0x3009410886022301182084c040141c0a0c8804c881e100c1404240101806)) (.step 51 (.step 37 (.step 71 (.sum 18 14 0x3023820883011810423010028380a0c8402628078201814041800ea80203002) (.sum 14 5 0x108ee128848205180e)) (.sum 16 12 0xc04a5066104460460842604008281824281e081828101802)) (.sum 14 9 0x2066422204420e0832409901e2063008)))) (.step 40 (.step 38 (.sum 14 5 0x204c20a08244078800) (.step 28 (.sum 18 12 0x18132604606109c0400a0e0503212078b8141e040180e2e0307002) (.step 24 (.sum 16 13 0x5050c0461042c0402838283250304026301e2018601410061002) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 23 (.sum 16 13 0x5050c0461042c040283828321030502e4026281e201860141806) (.step 23 (.sum 18 13 0x20050301181042301000838020c85030100b8281e080505010400381806) (.sum 18 14 0xa8140c04604108c040020f00836040c0602e080a0281e080605010600381806))) (.step 24 (.sum 17 11 0x813270a060460421181005060181e040a0a041401c1802) (.step 24 (.step 21 (.sum 16 14 0x1050c0461042c040303830321030502a5026281e28187014400c1806) (.step 21 (.sum 15 7 0x20e0419103020544051807700c) (.sum 18 14 0xa4140c04604108c040020f00836040c0702a14098281e0a0605010600381806))) (.sum 13 3 0x4131090830)))))))) (.sum 14 5 0x18504110848205200c))) (.step 68 (.step 37 (.step 42 (.sum 16 13 0x405410882048a046084260400828081a08142810800ef8081802) (.step 47 (.sum 16 12 0x305e7048c0461842c0401828281a08182816181450101806) (.sum 16 9 0x205e2054804a204640400816400e080a0806))) (.step 56 (.sum 15 13 0x4070f0944221024604610858100414081a1028a0404071802) (.step 47 (.sum 16 12 0x305e7048c0461842c0401828281a08182816181450101806) (.sum 15 8 0x40bc81c20234040102d00304050806)))) (.sum 17 12 0x184422122408c18429020060a050340818140b06050a0204802))))) (.step 28 (.step 36 (.step 40 (.step 24 (.sum 16 13 0x5050c0461042283a28382832503040261020401e201860141004) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 18 11 0x240460c108183a160e098324c0c068203007960143c041000c) (.step 24 (.sum 18 13 0x2c050301181042060e80838020d8503008098401e040605010600382004) (.step 24 (.sum 16 9 0x83a103810322030102608222014600ee00c) (.sum 16 12 0xc05060460842303a1838b030281e081608142010600e5800)))))) (.step 34 (.sum 18 13 0x14044901183042060e8b8380e0c8602458078301848048f010600201004) (.sum 14 5 0x10446140848205200c))) (.sum 17 12 0x5824601184084103a081c0a08060341818180b0805020247010)) (.step 36 (.step 34 (.step 37 (.step 48 (.step 44 (.step 45 (.sum 15 11 0x1016b02540462084208180f501a50304052808600e) (.sum 18 11 0x1005a28182c0460410828380a0c83020200786014140404008)) (.sum 16 14 0x40586060404ac046104208380832301e401a201820145010400e1006)) (.step 47 (.sum 15 13 0x605e80c1012882108381064408200f401a40308052808400e) (.step 44 (.step 49 (.sum 14 4 0x81890588178804) (.step 71 (.sum 18 13 0xc08e3011810420a0e0283210098102028078201814041800ea80201004) (.sum 14 5 0x108ee128848205180e))) (.sum 13 10 0x20b10608252121070834413209103100e)))) (.sum 17 13 0x1804a602230118208428381419100982040a01e100c1404240101004)) (.step 40 (.step 24 (.sum 16 12 0x5050c046104228382832503040261020401e201860141004) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 21 (.sum 16 12 0x5050c0461042283828321030502a40261820401e20186014) (.step 21 (.sum 16 11 0x4050c0461042283828325030402a1820401e60145010) (.sum 18 13 0x2a050301181042020f00836040c0602a10098182010078201814041800e))) (.step 24 (.sum 18 13 0x2c050301181042040e80838020d8503008098401e040605010600382004) (.step 24 (.step 21 (.sum 16 13 0x1050c0461042303830321030502a50261820401e28187014400c) (.step 21 (.sum 15 7 0x20e0419103020544051807700c) (.sum 18 13 0x29050301181042020f00836040c0702a14098182010078281814041800e))) (.sum 16 12 0xc85060460842183a20380832d030281e18142810600e7000)))))) (.sum 14 5 0x18504110848205200c))) (.sum 17 11 0x2c123008c2042081c0a08060341818180b0805020247010)))))) (.step 51 (.step 37 (.step 28 (.step 25 (.step 36 (.step 20 (.step 72 (.step 71 (.step 73 (.sum 18 12 0x50248408e08108c03e020f0a0241c078501802048a010b803a7008) (.step 38 (.sum 14 8 0x8131092812883240788124020802) (.sum 16 12 0xa04c208e304a1042603e183c5028101e501a18125010100e))) (.sum 14 5 0x108e212384a205180e)) (.sum 18 13 0x14090dc1282042300f8083c280e0a02414078501808051481228040d00e)) (.sum 14 6 0xc12883c40a1024204900e)) (.sum 17 11 0x28122c0942042601f160f1406420147c0928040e0105006)) (.sum 18 13 0x2304a08108c03e020f05038140c8a02414078501830050581228040d00e)) (.step 25 (.step 36 (.step 20 (.step 72 (.step 71 (.step 73 (.sum 18 12 0x50248408e08108c03e020f0a0241c078501802048a010b803a7008) (.step 38 (.sum 14 8 0x8131092812883240788124020802) (.sum 16 12 0xa04c208e304a1042603e183c5028101e501a18125010100e))) (.sum 14 5 0x108e212384a205180e)) (.sum 18 13 0x14090dc1282042300f8a83c280e0a02414078501808051481228040d00e)) (.sum 14 6 0xc12883c40a1024204900e)) (.sum 17 11 0x28122c0942042601f160f1406420147c0928040e0105006)) (.sum 18 13 0x2304a08108c03e160f05038140c8a02414078501830050581228040d00e))) (.step 40 (.step 38 (.step 28 (.step 25 (.sum 16 11 0xb04c48500842303e2832801e08142812281028021800) (.step 52 (.sum 16 10 0x1068984a50660842203e281e08142810080e1000) (.sum 13 5 0x106882640f903c800))) (.step 25 (.sum 16 11 0xb04c48500842303e2832801e08142812281028021800) (.sum 17 10 0x2c09840500821180f850702832800f18050a0208000))) (.sum 16 10 0xa04ca04aa0661042603e183c101418125010400e)) (.sum 17 11 0x181428094a0660821180f8104c4824140f0a06020285010))) (.step 28 (.step 25 (.step 35 (.step 67 (.step 61 (.step 36 (.step 34 (.step 66 (.sum 16 9 0xc08460445066083c2832301ea00810060802) (.step 29 (.step 20 (.sum 18 14 0x10210c07ad8218a06604108883c360e91832180a0501e180685010480211006) (.sum 14 7 0x208620f083a20c88282090806)) (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 17 13 0x120502042301e940cc1042281d100ca7058d826280f18068a0203806) (.sum 21 13 0x170050100421801e8100840183c038190840b0210442801e140083000380600c19002))) (.step 20 (.sum 16 13 0x20504084c07a10661042083a08344028401e601a101850102802) (.sum 17 13 0x110502042301e82084203c181a1e0a0d048181e400d0e060a020800c))))) (.step 40 (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 15 11 0xc14303d08421064a0c1016281e403420504092002) (.sum 19 13 0x58050300f408108041e03032140601c0b01c110a01e04028a0038080307002))) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.step 29 (.sum 17 14 0x130a0607ae043141981084483c381d260c85058281e140d0205050209006) (.sum 16 13 0x9850607a50660842283a2832982c7026281e281a081428102006)) (.step 29 (.sum 17 12 0x9c28181eb810c0842241e1c0e93064281e040a0a041401c9006) (.step 20 (.sum 14 4 0x814106620b0828) (.sum 17 13 0x17850303d081981084183c0c1a100c0a0585028040f020505020a00e))))) (.step 24 (.sum 14 3 0x20504198830) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 15 5 0x83010582069007400c) (.sum 17 13 0x13850303d021082078283238181c0b07044281e040a0a041401c2006))) (.sum 14 7 0x1050419883240c08128030802)))))) (.sum 14 5 0x18504110848205200c))) (.step 20 (.sum 15 11 0xa12303d0842106480a100d08141024a0404042002) (.step 40 (.step 29 (.sum 18 14 0x261402848181ea60861419808421c0f0983a300c828280a06808140a040b806) (.sum 17 11 0x18140f091207a0c21020e8106438160c0a10040401c2806)) (.sum 16 13 0x18505048c07a1042083c08342828281a181610143810200c2802)))) (.step 69 (.sum 15 10 0x1045407a40cc80f841e1032203c604b0061008) (.step 20 (.sum 16 12 0x908a207a1042703e083280283826081e481a101408125010) (.sum 17 13 0x108a903d04109e07c403c2419020a0903c081a080a22048a021000c)))) (.step 69 (.sum 15 11 0x822a043404640cc80f841e1032203c604b0061008) (.step 20 (.sum 16 13 0x908a208620461042703e083280283826081e481a101408125010) (.sum 17 14 0x21152086902304109e07c403c2419020a0903c081a080a22048a021000c)))) (.step 36 (.step 66 (.step 38 (.sum 14 8 0x813106620c901e204a00c4020802) (.step 20 (.step 24 (.sum 17 13 0xe04c804206121808c1042101c140c07050082604100c068a028800c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 16 13 0x204c4084c04610421032403040281820381e401a201450100806) (.step 24 (.step 40 (.sum 14 3 0x20504198830) (.sum 16 12 0x3850804cc08418486046084218381028101a38142810600c)) (.step 24 (.sum 15 5 0x83010502069007400c) (.sum 13 3 0x4131090830)))))) (.step 53 (.step 24 (.sum 12 2 0x86a830) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 20 14 0x88084480460604207038140322503003028058201101e0301a280141e0101c00c0a006) (.step 24 (.sum 14 4 0x81a906620c2010) (.step 24 (.sum 18 10 0x21a98084040f05032180c0081618051600ec80302806) (.sum 13 3 0x4131090830)))))) (.sum 17 11 0xa1a8c099008404241811810841838081912050c0181002)))) (.step 38 (.sum 14 8 0x813106620c901e204a00c4020802) (.step 20 (.sum 16 11 0x804c4084c0461042682818261820281e501a10125010) (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 16 11 0x804c4084c0461042682c18261820281e501a10125010) (.sum 18 13 0x1485040213004610108103c0c0e0402c100a048206207868162c048d810))) (.sum 17 13 0xd050802620213008c2042341e280a06040501e500d220494021a00c))))) (.step 20 (.sum 18 13 0x110489011830420c0c8302812080801a0a06020160c0503012340403002) (.sum 19 11 0x8c1224023060420606c180a03c100b01a050302c058180913010)))) (.step 35 (.sum 17 10 0x1008ca066201f020f030703832380a0403ba0181000) (.step 36 (.step 38 (.step 34 (.sum 15 7 0x1011183308382064807b0040804) (.step 40 (.step 59 (.step 57 (.step 43 (.sum 16 12 0x3056207208503066084208380832281e181620141010800c) (.step 47 (.step 58 (.sum 16 7 0x2074105e3066083810322014800c) (.step 53 (.step 62 (.step 63 (.sum 16 12 0x607ed85040661842603e10380836781e3016081428124810) (.sum 17 11 0x81f840f8086a2833040f820701832040b0e050901d680c)) (.sum 17 11 0x501f2c0e8805624280210850644020340f0205050242810)) (.step 54 (.sum 16 12 0x606c786a607460501842603e28385032481eb814a00c4004) (.sum 13 3 0x41b103c800)))) (.sum 15 10 0x282f6072808cc0f841c083610286039c061800))) (.sum 15 9 0x407220a081308330832203c20490060804)) (.sum 16 9 0x1076104c306608381032081e2014800c0800)) (.sum 14 5 0x18504110848205200c))) (.step 24 (.sum 17 12 0x502602120c08c60660421040f0307040321418080811029600c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 17 7 0x18198207020320818020808029000c) (.step 24 (.sum 18 10 0x20130204854198103c0c0e07032020c0202038053800c) (.step 24 (.sum 16 7 0x838103218302014600ee00c0804) (.sum 13 3 0x4131090830))))))) (.step 64 (.step 38 (.step 47 (.step 60 (.step 58 (.sum 15 13 0x607480f0a120421203e107040c840b2814402080308010800) (.sum 15 10 0x203a5048208500f8410101a1030805880a3010)) (.step 58 (.sum 16 7 0x2074105e3066083810322014800c) (.sum 15 10 0x203a5048208500f8410101a1030805880a3010))) (.step 57 (.sum 18 12 0x881c9d05e0a121a04602109303e080e048360a058680e3a0307000) (.sum 15 9 0x4072409841208330832102480308040804))) (.sum 19 12 0x4c09818200d0244e0460d084100e04c190c8201302c66050b8081600c)) (.sum 17 12 0x20402c123008c2042081c0a08060341818180b0805020247010))))) (.step 25 (.step 35 (.step 67 (.step 61 (.step 36 (.step 34 (.step 66 (.sum 16 9 0xc08460445066083c2832301ea00810060802) (.step 29 (.step 20 (.sum 18 14 0x10210c07ad8218a06604108883c360e91832180a0501e180685010480211006) (.sum 14 7 0x208620f083a20c88282090806)) (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 17 13 0x120502042301e940cc1042281d100ca7058d826280f18068a0203806) (.sum 21 13 0x170050100421801e8100840183c038190840b0210442801e140083000380600c19002))) (.step 20 (.sum 16 13 0x20504084c07a10661042083a08344028401e601a101850102802) (.sum 17 13 0x110502042301e82084203c181a1e0a0d048181e400d0e060a020800c))))) (.step 40 (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 15 11 0xc14303d08421064a0c1016281e403420504092002) (.sum 19 13 0x58050300f408108041e03032140601c0b01c110a01e04028a0038080307002))) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.step 29 (.sum 17 14 0x130a0607ae043141981084483c381d260c85058281e140d0205050209006) (.sum 16 13 0x9850607a50660842283a2832982c7026281e281a081428102006)) (.step 29 (.sum 17 12 0x9c28181eb810c0842241e1c0e93064281e040a0a041401c9006) (.step 20 (.sum 14 4 0x814106620b0828) (.sum 17 13 0x17850303d081981084183c0c1a100c0a0585028040f020505020a00e))))) (.step 24 (.sum 14 3 0x20504198830) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 15 5 0x83010582069007400c) (.sum 17 13 0x13850303d021082078283238181c0b07044281e040a0a041401c2006))) (.sum 14 7 0x1050419883240c08128030802)))))) (.sum 14 5 0x18504110848205200c))) (.step 20 (.sum 15 11 0xa12303d0842106480a100d08141024a0404042002) (.step 40 (.step 29 (.sum 18 14 0x261402848181ea60861419808421c0f0983a300c828280a06808140a040b806) (.sum 17 11 0x18140f091207a0c21020e8106438160c0a10040401c2806)) (.sum 16 13 0x18505048c07a1042083c08342828281a181610143810200c2802)))) (.step 69 (.sum 15 10 0x1045407a40cc80f841e1032203c604b0061008) (.step 20 (.sum 16 12 0x908a207a1042703e083280283826081e481a101408125010) (.sum 17 13 0x108a903d04109e07c403c2419020a0903c081a080a22048a021000c)))) (.step 20 (.step 69 (.sum 15 11 0x822a043404640cc80f841e1032203c604b0061008) (.sum 16 13 0x908a208620461042703e083280283826081e481a101408125010)) (.step 69 (.sum 15 11 0x822a043404640cc80f841e1032203c604b0061008) (.sum 17 14 0x21152086902304109e07c403c2419020a0903c081a080a22048a021000c)))) (.step 36 (.step 66 (.step 48 (.sum 20 14 0x23060bc0846c046090420803c098381d8322a01e0601a03018380142d0102000c1d802) (.step 24 (.sum 17 12 0x503050210109060460421120e0406c283030130c06030281812) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 14 3 0x206040c0820) (.step 24 (.sum 17 11 0x281820108204818330c0e0406c08302013080602024400c) (.step 24 (.sum 13 5 0x106041c20c204c822) (.sum 14 10 0x4180848419883840c08262090818204a00c))))))) (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 16 13 0x70504084c046104230380832782c6026501e181a481250100802) (.sum 18 13 0x1a85040213004610108603c1c0e0402c0808828205a07848163c048f810))) (.step 20 (.sum 18 12 0x341410084c01184042040e0402816081201e4c0687818140494010) (.sum 17 13 0x90504042601184084083c10140c081203ca01a200c0a0494020200c)))) (.sum 17 11 0x2c123008c2042081c0a08060341818180b0805020247010))) (.step 35 (.sum 17 10 0x1008ca066201f080f030703832380a0403ba0181000) (.step 36 (.step 24 (.step 40 (.sum 16 12 0x5050c046104228382832503040261020401e201860141004) (.step 34 (.sum 15 8 0x8088c19841e08382064807b0040804) (.sum 14 5 0x10446140848205200c))) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 18 11 0x240460c108403c160e098324c0c068203007960143c041000c) (.step 24 (.step 40 (.sum 14 3 0x20504198830) (.step 34 (.sum 15 8 0x8088c19841e08382064807b0040804) (.sum 14 5 0x10446140848205200c))) (.step 24 (.sum 16 9 0x83c103810322030102608222014600ee00c) (.sum 15 10 0x4242066107020c881808261048206080a400c)))))) (.sum 17 11 0x2c123008c2042081c0a08060341818180b0805020247010))))))) (.step 30 (.step 25 (.step 35 (.step 29 (.step 38 (.sum 17 14 0x34098a0460421200f85074503240122e0788030081414082803970105002) (.step 20 (.sum 19 14 0x138266a04608085340f8d01e0083a360644e0a0040f1381a080285004010070d806) (.sum 15 7 0x1011901f103c206420a04120806))) (.step 20 (.step 37 (.step 38 (.sum 17 13 0x1f04c04210c0f85074283268122e078d0300814140828038d0102802) (.sum 16 13 0x504c084ac0460842903e303c30322828281a08142810080e1806)) (.sum 18 12 0x2812be0460210a203e3e0f0283a480c8281e020502810260209006)) (.sum 15 7 0x1011901f103c206420a04120806))) (.step 36 (.step 66 (.step 38 (.sum 17 11 0x48131808c1042041b140c9c03c601228082802050085802) (.step 28 (.step 20 (.step 24 (.sum 17 13 0xe04c804206121808c1042101c140c07050082604100c068a028800c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 16 13 0x204c4084c04610421032403040281820381e401a201450100806) (.step 24 (.step 40 (.sum 19 14 0x2b0281204c3008c08108081b01034160600a0a01413028200703c0404850082c00e) (.sum 16 12 0x3850804cc08418486046084218381028101a38142810600c)) (.step 24 (.sum 15 5 0x83010502069007400c) (.sum 13 3 0x4131090830)))))) (.step 53 (.step 24 (.sum 12 2 0x86a830) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 20 14 0x88084480460604207038140322503003028058201101e0301a280141e0101c00c0a006) (.step 24 (.sum 19 12 0x8a0d444130b042010482408c06108081c0383607068280c264082400e) (.step 24 (.sum 18 11 0x86a60210103c040e05032180c0081618051600ec80302806) (.sum 13 3 0x4131090830)))))) (.sum 17 11 0xa1a8c099008404241811810841838081912050c0181002))) (.step 74 (.step 20 (.sum 17 13 0x4094882658210209120460c21120e140507026180d1c050f020400c) (.step 53 (.step 24 (.sum 12 2 0x86a830) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 19 13 0x1209488108781181421078380a064440c0200f13814190200e038ac0602806) (.step 24 (.sum 19 13 0x4506a0812844130b042010482408c06108081c0383607068280c264082400e) (.step 24 (.sum 18 10 0x21a84094602105032180c0081618051600ec80302806) (.sum 13 3 0x4131090830)))))) (.sum 17 12 0x143518250c099008404241811810841838081912050c0181002))) (.step 63 (.step 37 (.step 47 (.step 20 (.sum 14 10 0xc17884a8130842a0a181ea068814a04080e) (.step 44 (.sum 15 14 0x202c105e10950118421203c4064a0a0c10401e50342051408080e) (.sum 14 12 0x816305ea12884220a181ea0690182052810a038806))) (.sum 16 12 0x605e204a204cc0842048c04618381836183420261018200e)) (.sum 19 14 0x3c0252e07e38128381182821048380506c0a0d09013040202803c24060c8085c008)) (.step 40 (.sum 18 12 0x9c1414094301181042380f1303222080d81e040505010500389806) (.sum 16 11 0x6050407e80844046103c30320820081e2014800c1806)))))) (.step 38 (.sum 16 11 0x904c2084604608422832701e30122810500818042802) (.step 20 (.sum 16 11 0x804c4084c0461042682818261820281e501a10125010) (.step 28 (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 16 11 0x804c4084c0461042682c18261820281e501a10125010) (.sum 18 13 0x1485040213004610108103c100e0402c100a048206207868162c048d810))) (.sum 18 13 0x1d05094130a0847811828423a0f06038540a0802008079501a32041800c)) (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 15 12 0x60a041310426046108460e20163026403c40690092810) (.sum 18 13 0x2685040213004610108103c100b040281a081a81e2205830122e041000e))) (.sum 15 12 0x60a041310426046108420f08141020403cc06880c2810)))))) (.step 20 (.sum 18 13 0x110489011830420c0c8302812080801a0a06020160c0503012340403002) (.sum 17 11 0x22122408c18420c140608050340818140b06050a0201804)))) (.step 35 (.sum 18 12 0xb01181042700f8883c2c0d8d8321407860141404040080c0185002) (.step 36 (.step 38 (.sum 17 11 0x48131808c10422c1b140c9c03c601228082802050085802) (.step 28 (.step 20 (.step 40 (.step 24 (.sum 17 13 0x12050502660118408450365019280c0b05058262c102a07980285002) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 16 13 0x1050c046104210381036403260302820481e70145010400c0806) (.step 24 (.sum 19 14 0x2b0281204c3008c08108081b01034160600a0a01413028200703c0404850082c00e) (.step 24 (.sum 16 11 0x103620322030102810260820081e2014600ee00c0806) (.sum 13 3 0x4131090830)))))) (.sum 18 12 0x26142604c7811828420e0f06838260c8702002079581432041a00c)) (.step 24 (.sum 16 12 0x804c60460842103c1838203228300828082418204814600c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 19 14 0x2402306042100700c0d8b01926030060500c09074101981e5802878041000601806) (.step 24 (.step 53 (.sum 21 13 0x14206a240261501180e0840583c0081c00e0d8070682b0300581002807aca020a800e) (.sum 16 12 0x286a804c60460842103c183820320828082418204814600c)) (.step 24 (.sum 18 12 0x60e01036120c8603004098082204080101e1c051500ec40301002) (.sum 13 3 0x4131090830))))))) (.step 74 (.step 20 (.sum 18 13 0x100949813240460c1085838260c898282609868200a07960143c041000c) (.step 24 (.sum 16 12 0x6094804c604608420838203228300828082418204814600c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 18 11 0x10094901183042160e098324c0c068203007960143c041000c) (.step 24 (.step 53 (.sum 21 13 0x14206a0204a120130a808c070420241e00e0d8070682b0300581002807aca020a800e) (.sum 16 12 0x286a6094804c60460842083820320828082418204814600c)) (.step 24 (.sum 16 9 0x2094103810322030102608222014600ee00c) (.sum 13 3 0x4131090830))))))) (.step 37 (.step 48 (.sum 16 12 0xa060c0461042183c403668321020601e6014501040082006) (.sum 15 8 0xc0c0412a0261048204c608040c100e)) (.step 34 (.sum 19 13 0x2e044c00941025180230404215070260c89813058204e03c26060a00845008) (.step 40 (.sum 17 13 0x13050a02550251808c1042701e4c0da606488206c0f04050a0209806) (.sum 14 5 0x18504110848205200c))))))) (.sum 19 13 0x230489008c18108301b09032150402c0682c0c05016180280c048c80806002)))) (.step 51 (.step 37 (.step 25 (.step 28 (.step 36 (.step 20 (.step 72 (.step 71 (.step 73 (.sum 18 12 0x50248408e08108c03e020f0a0241c078501802048a010b803a7008) (.step 38 (.sum 14 8 0x8131092812883240788124020802) (.sum 16 12 0xa04c208e304a1042603e183c5028101e501a18125010100e))) (.sum 14 5 0x108e212384a205180e)) (.sum 18 13 0x14090dc1282042300f8083c280e0a02414078501808051481228040d00e)) (.sum 14 6 0xc12883c40a1024204900e)) (.sum 17 11 0x28122c0942042601f160f1406420147c0928040e0105006)) (.step 36 (.step 20 (.step 72 (.step 71 (.step 73 (.sum 18 12 0x50248408e08108c03e020f0a0241c078501802048a010b803a7008) (.step 38 (.sum 14 8 0x8131092812883240788124020802) (.sum 16 12 0xa04c208e304a1042603e183c5028101e501a18125010100e))) (.sum 14 5 0x108e212384a205180e)) (.sum 18 13 0x14090dc1282042300f8a83c280e0a02414078501808051481228040d00e)) (.sum 14 6 0xc12883c40a1024204900e)) (.sum 17 11 0x28122c0942042601f160f1406420147c0928040e0105006))) (.step 28 (.sum 18 13 0x2304a08108c03e020f05038140c8a02414078501830050581228040d00e) (.sum 18 13 0x2304a08108c03e160f05038140c8a02414078501830050581228040d00e))) (.step 40 (.step 25 (.step 75 (.sum 17 12 0x404b24142809450660821180f830782832280f04050a0202802) (.step 29 (.sum 14 6 0x825906620ea00e8030804) (.sum 19 12 0x6e12cf019830212403e1b07478098780f0f0180c02838048f0084000e))) (.step 75 (.sum 17 13 0x8096482850128a0cc1042301f060f0506c2832280f04050a0202802) (.step 29 (.sum 14 6 0x825906620ea00e8030804) (.sum 19 12 0x6e12cf019830212403e1b07478098780f0f0180c02838048f0084000e)))) (.sum 17 11 0x181428094a0660821180f8104c4824140f0a06020285010))) (.step 25 (.step 35 (.step 67 (.step 61 (.step 36 (.step 34 (.step 66 (.sum 16 9 0xc08460445066083c2832301ea00810060802) (.step 29 (.step 20 (.sum 18 14 0x10210c07ad8218a06604108883c360e91832180a0501e180685010480211006) (.sum 14 7 0x208620f083a20c88282090806)) (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 17 13 0x120502042301e940cc1042281d100ca7058d826280f18068a0203806) (.sum 21 13 0x170050100421801e8100840183c038190840b0210442801e140083000380600c19002))) (.step 20 (.sum 16 13 0x20504084c07a10661042083a08344028401e601a101850102802) (.sum 17 13 0x110502042301e82084203c181a1e0a0d048181e400d0e060a020800c))))) (.step 40 (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 15 11 0xc14303d08421064a0c1016281e403420504092002) (.sum 19 13 0x58050300f408108041e03032140601c0b01c110a01e04028a0038080307002))) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.step 29 (.sum 17 14 0x130a0607ae043141981084483c381d260c85058281e140d0205050209006) (.sum 16 13 0x9850607a50660842283a2832982c7026281e281a081428102006)) (.step 29 (.sum 17 12 0x9c28181eb810c0842241e1c0e93064281e040a0a041401c9006) (.step 20 (.sum 14 4 0x814106620b0828) (.sum 17 13 0x17850303d081981084183c0c1a100c0a0585028040f020505020a00e))))) (.step 24 (.sum 14 3 0x20504198830) (.step 24 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 15 5 0x83010582069007400c) (.sum 17 13 0x13850303d021082078283238181c0b07044281e040a0a041401c2006))) (.sum 14 7 0x1050419883240c08128030802)))))) (.sum 14 5 0x18504110848205200c))) (.step 20 (.sum 15 11 0xa12303d0842106480a100d08141024a0404042002) (.step 40 (.step 29 (.sum 18 14 0x261402848181ea60861419808421c0f0983a300c828280a06808140a040b806) (.sum 17 11 0x18140f091207a0c21020e8106438160c0a10040401c2806)) (.sum 16 13 0x18505048c07a1042083c08342828281a181610143810200c2802)))) (.step 69 (.sum 15 10 0x1045407a40cc80f841e1032203c604b0061008) (.step 20 (.sum 16 12 0x908a207a1042703e083280283826081e481a101408125010) (.sum 17 13 0x108a903d04109e07c403c2419020a0903c081a080a22048a021000c)))) (.step 69 (.sum 15 11 0x822a043404640cc80f841e1032203c604b0061008) (.step 20 (.sum 16 13 0x908a208620461042703e083280283826081e481a101408125010) (.sum 17 14 0x21152086902304109e07c403c2419020a0903c081a080a22048a021000c)))) (.step 36 (.step 66 (.step 38 (.sum 14 8 0x813106620c901e204a00c4020802) (.step 28 (.step 20 (.step 24 (.sum 17 13 0xe04c804206121808c1042101c140c07050082604100c068a028800c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 16 13 0x204c4084c04610421032403040281820381e401a201450100806) (.step 24 (.step 40 (.sum 14 3 0x20504198830) (.sum 16 12 0x3850804cc08418486046084218381028101a38142810600c)) (.step 24 (.sum 15 5 0x83010502069007400c) (.sum 13 3 0x4131090830)))))) (.step 53 (.step 24 (.sum 12 2 0x86a830) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 20 14 0x88084480460604207038140322503003028058201101e0301a280141e0101c00c0a006) (.step 24 (.sum 14 4 0x81a906620c2010) (.step 24 (.sum 18 10 0x21a98084040f05032180c0081618051600ec80302806) (.sum 13 3 0x4131090830)))))) (.sum 17 11 0xa1a8c099008404241811810841838081912050c0181002))) (.step 20 (.sum 17 13 0x1104cb04204122408c1842081e120e140507026180d1c050f020400c) (.step 53 (.step 29 (.step 24 (.sum 12 2 0x86a830) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 19 13 0x440843c08c0a108241e078380a064440c0200f13814190200e038ac0602806) (.step 24 (.sum 14 4 0x81a906620c2010) (.step 24 (.sum 18 10 0x21a98084040f05032180c0081618051600ec80302806) (.sum 13 3 0x4131090830)))))) (.step 24 (.sum 12 2 0x86a830) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 19 13 0x440843c08c0a108241e078380a064440c0200f13814190200e038ac0602806) (.step 24 (.sum 14 4 0x81a906620c2010) (.step 24 (.sum 18 10 0x21a98084040f05032180c0081618051600ec80302806) (.sum 13 3 0x4131090830))))))) (.sum 17 12 0x1435181320108084830230210830781838081912050c0181002))))) (.step 38 (.sum 14 8 0x813106620c901e204a00c4020802) (.step 28 (.step 20 (.sum 16 11 0x804c4084c0461042682818261820281e501a10125010) (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 16 11 0x804c4084c0461042682c18261820281e501a10125010) (.sum 18 13 0x1485040213004610108103c0c0e0402c100a048206207868162c048d810))) (.sum 17 13 0xd050802620213008c2042341e280a06040501e500d220494021a00c))) (.step 20 (.sum 16 11 0x804c4084c0461042682818261820281e501a10125010) (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.sum 15 12 0x60a041310426046108460e20163026403c40690092810) (.sum 18 13 0x1485040213004610108403c0c0e0402c100a048206207868162c048d810))) (.sum 17 13 0xd050802620213008c2042341e280a06040501e500d220494021a00c)))))) (.step 20 (.sum 18 13 0x110489011830420c0c8302812080801a0a06020160c0503012340403002) (.sum 17 11 0x22122408c18420c140608050340818140b06050a0201804)))) (.step 35 (.sum 16 9 0x40463066203e083c083618322014800c0802) (.step 36 (.step 38 (.sum 14 9 0x204c419883620c901e204a00c4020802) (.step 28 (.step 24 (.sum 17 12 0x502602120c08c60660421040f0307040321418080811029600c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 19 13 0xc04c9008c18108401c030362c064800c074101681e5802878041000601806) (.step 24 (.sum 18 10 0x20130204854198103c0c0e07032020c0202038053800c) (.step 24 (.sum 18 12 0x60e01036120c8603004098082204080101e1c051500ec40301002) (.sum 13 3 0x4131090830)))))) (.step 24 (.sum 17 12 0x502602120c08c606604210a0f0307040321418080811029600c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 18 11 0x240460c108403c160e098324c0c068203007960143c041000c) (.step 24 (.sum 18 10 0x20130204854198403c0c0e07032020c0202038053800c) (.step 24 (.sum 16 9 0x83c103810322030102608222014600ee00c) (.sum 13 3 0x4131090830)))))))) (.sum 19 13 0x230489008c18108301b09032150402c0682c0c05016180280c048c80806002))))))) (.step 30 (.step 27 (.step 34 (.step 28 (.step 25 (.step 35 (.sum 16 13 0xe04610440842a03e283c083818344832301e3014281020083002) (.step 37 (.sum 16 12 0xe04ac0461042383808341832501e20147812501010081002) (.sum 16 12 0xc04a604670440842083818342032601e2810b00828040802))) (.step 38 (.step 39 (.step 37 (.sum 17 13 0x1104a102604108c07c2838141918090603c3018300a0a048a020700e) (.sum 17 13 0x1804a28270813180881042301f0a0e050646024480f0c060a0210008)) (.sum 16 13 0xb04e104cb0440842303e28323024701e18183012281020082804)) (.step 37 (.sum 17 11 0x5012940981042301f060f080702832300a10048a020400e) (.sum 19 12 0xf009548132e022050423c07c2e0f0801c148321004098078c8086e008)))) (.step 25 (.step 51 (.step 37 (.step 35 (.sum 18 12 0xb01181042700f8883c0a0d0d8321407860141404040080c0185002) (.step 36 (.step 48 (.sum 16 12 0xa060c0461042183c283468321020601e6014501040082006) (.step 47 (.sum 15 14 0x302f40608094410841c08341064408200f401a40308052808400e) (.step 44 (.sum 17 12 0xa02c58181808c1042241e020d940649020700f18048a020a008) (.sum 13 11 0x41620c084882520e106c834413209103100e)))) (.sum 17 11 0x2c123008c2042081c0a08060341818180b0805020247010))) (.sum 19 13 0x6004a440cc3811020211803e03070060d00c19050261e04844078500c14010)) (.step 69 (.sum 16 10 0x408a606660441838183418322026401e1018a008) (.step 35 (.sum 19 11 0x1001185045010424c07c360f0141a128320c02814040200408006) (.step 37 (.sum 15 10 0x20252066107820d0c190820103c40508040806) (.sum 20 14 0x9004a480461c08a48044060420f0341e03210026108203c81e080181e0107400807806))))) (.step 35 (.step 32 (.step 37 (.sum 18 13 0x2e84a58118284258100403e0e0e0903248090381e24061481432041880e) (.sum 18 13 0x3c04a5811a90440a1096040100f83838240c92024600789018320425008)) (.step 51 (.step 37 (.step 36 (.step 38 (.sum 17 14 0x20098604a60230410980802838141928091003c5018300a14040c01c3002) (.step 41 (.step 42 (.step 43 (.sum 21 13 0x4c0562b02a0b01490408c090420341c0120d84404c1c01e0880c0b4041b001d7c008) (.sum 19 12 0x380ac2814a902300842900800a0e0140f0081405020280389c0409006)) (.step 44 (.step 71 (.sum 17 14 0x1c11cc05450330410980803038181914099303c281828086003aa0101806) (.sum 14 5 0x108e212384a205180e)) (.sum 16 12 0x7058405420521848f04a204008381826181a1818900e2006))) (.step 42 (.sum 18 12 0x3815160528013038480a1088040160c8d81432040600e520202002) (.sum 19 14 0xb02a0a052f10940e1090020030380b0641e078a00d0a0181d02846042140704006)))) (.step 41 (.step 42 (.sum 20 14 0x34054100521804890046050424c04001838028360202601018190107800ee400813002) (.step 47 (.sum 16 12 0x605e40484066104208380832201a101820145010800e6008) (.sum 16 9 0x205e2054804a204640400816400e080a0806))) (.sum 18 14 0x30149c0483012b00461810bc040120e078321006820181c05950145c040f002))) (.sum 17 14 0x3009480666023101102084c040041c020c84048601e080c1404080103002)) (.step 69 (.sum 16 9 0x408a60666044183818322026401e1018a008) (.step 37 (.step 45 (.sum 15 12 0x80b5812a02310428080a07a80d2818202940430070806) (.sum 16 10 0x405a404a20668046804008380832101410081006)) (.sum 19 14 0x240250408a4808c901101821240400f0701e0c868131881e0d0303c041a80404806))))) (.step 37 (.step 36 (.step 48 (.step 44 (.step 71 (.sum 18 13 0xc08e08180c0460410828380a0c8402604080a01e0806050106003aa008) (.sum 14 5 0x108e212384a205180e)) (.sum 16 14 0x40586060404ac046104208380832301e401a201820145010400e1006)) (.step 47 (.sum 15 13 0x605e80c1012882108381064408200f401a40308052808400e) (.step 44 (.step 49 (.sum 14 4 0x81890588178804) (.step 71 (.sum 18 13 0xc08e3011810420a0e0283210098102028078201814041800ea80201004) (.sum 14 5 0x108e212384a205180e))) (.sum 13 11 0x41620c084882520e106c834413209103100e)))) (.sum 17 11 0x2c123008c2042081c0a08060341818180b0805020247010)) (.sum 17 13 0x1804a602330110208428381419100982040a01e100c1404240101004))))) (.step 35 (.step 25 (.sum 20 13 0x8404608044030425403e1983c07834288320b01e160140f0101000c090060f002) (.step 32 (.step 28 (.step 29 (.step 51 (.step 40 (.step 38 (.step 52 (.sum 16 10 0x1068985050660842203e281e08142810a00e1000) (.sum 13 5 0x106882640f903c800)) (.sum 20 12 0x4604c8a0505c06610046070422e0400403e0783a0383623010a800e02000)) (.sum 18 12 0x90141606658110204208100a03e020e8083604070c014280405000)) (.sum 17 10 0x140cc80461020080f830703832380a0403ba0181000)) (.step 40 (.step 43 (.sum 17 12 0xd02b581185084203c2c1c240c9903d481464081a03b90189000) (.step 51 (.step 38 (.sum 17 11 0x5813080a01042301f0a0e850702832800f18050a0208000) (.sum 20 12 0x4604c5c0668a0501004607042100402203e0783c0383623010a800e02000)) (.sum 17 10 0x140cc80461020080f830703832380a0403ba0181000))) (.step 51 (.sum 18 11 0x1606690141604408108c03e020f0083604070c014280405000) (.sum 17 10 0x140cc1050402308100407c18381c191c05380181000)))) (.step 29 (.step 51 (.step 40 (.step 38 (.sum 17 10 0x2c09840500821180f850702832800f18050a0208000) (.sum 20 12 0x4604c8a0505c06610046070422e0400403e0783a0383623010a800e02000)) (.sum 18 12 0x90141606658110204208100a03e020e8083604070c014280405000)) (.step 36 (.step 24 (.sum 19 13 0x1e0662408c081100c211204012070360c83c180c0260103c18060ec0a5200c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 16 12 0x2066604608426040103828324030081e58142810180eb80c) (.step 24 (.step 53 (.sum 14 4 0x81a906620c2010) (.sum 19 13 0x786a3c0cc4811810220184224080240e06c190c0260103c18060ec0a5200c)) (.step 24 (.sum 18 12 0x1811808421810010380a0c850300a07820161605008104e03ad80c) (.sum 15 10 0x4242066107020c881808261048206080a400c)))))) (.sum 17 12 0x142420198c08c08423020040e0506418162c0a04042c0180800))) (.step 51 (.step 20 (.step 40 (.step 38 (.sum 17 10 0x2c09840500821180f850702832800f18050a0208000) (.sum 20 12 0x4604c8a0505c0661004607042100402203e0783c0383623010a800e02000)) (.sum 18 11 0x2405058199604408108c03e020f0083604070c014280405000)) (.step 37 (.sum 14 5 0x384a411081c205180e) (.step 38 (.sum 14 5 0x204c20a08244078800) (.sum 20 12 0x4604c8a04a5c0661004607042100402203e0783c03836230101e00e02000)))) (.step 36 (.step 24 (.sum 19 13 0x1e0662408c081100c211204012070360c83c180c0260103c18060ec0a5200c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 16 12 0x2066604608426040103828324030081e58142810180eb80c) (.step 24 (.step 53 (.sum 14 4 0x81a906620c2010) (.sum 19 13 0x786a3c0cc4811810220184224080240e06c190c0260103c18060ec0a5200c)) (.step 24 (.sum 18 12 0x1811808421810010380a0c850300a07820161605008104e03ad80c) (.sum 15 10 0x4242066107020c881808261048206080a400c)))))) (.sum 17 12 0x142420198c08c08423020040e0506418162c0a04042c0180800))))) (.step 28 (.step 40 (.step 54 (.step 39 (.sum 16 13 0xd04e806cf05020424040803e58384832601eb014a010400e1002) (.sum 17 13 0x504e1036581181084c040101f0a0c8303c5814140816039f0183002)) (.sum 13 3 0x41b103c800)) (.sum 17 14 0x2a0a1a04648220610a0080603e141c140c8c0483018800a1e04380184002)) (.step 36 (.step 40 (.step 38 (.sum 17 12 0x802610141808c104260200a0e05064d01e300a1404060045000) (.step 24 (.sum 16 13 0x5050c0461042c0402838283250304026301e2018601410061002) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 23 (.sum 16 13 0x5050c0461042c040283828321030502e4026281e201860141806) (.step 23 (.sum 18 13 0x20050301181042301000838020c85030100b8281e080505010400381806) (.sum 17 14 0x380a0c046082130100107008320818100b8503c2018100a14042001c1806))) (.step 24 (.sum 17 11 0x813270a060460421181005060181e040a0a041401c1802) (.step 24 (.step 21 (.sum 16 14 0x1050c0461042c040303830321030502a5026281e28187014400c1806) (.step 21 (.sum 15 7 0x20e0419103020544051807700c) (.sum 18 14 0xa4140c04604108c040020f00836040c0702a14098281e0a0605010600381806))) (.sum 13 3 0x4131090830))))))) (.sum 14 5 0x18502121044205200c)) (.step 55 (.step 20 (.sum 17 13 0xa06ed02314110108500400c1c040d8e0505026100d0405050202006) (.step 56 (.step 40 (.sum 19 13 0x43050380e0201b878243404606084b0100041c018360202c3804200070b002) (.sum 17 13 0x1a0507038281bb408d304404214010020783836380e0c05050202006)) (.step 47 (.sum 16 12 0x305e7048c0461842c0401828281a08182816181450101806) (.sum 15 8 0x40bc81c20234040102d00304050806)))) (.sum 18 14 0x301b9c048c01186042f010048381e0c8401a08060701654051701030030f002)))))) (.step 20 (.step 36 (.step 40 (.step 25 (.step 29 (.sum 17 13 0x13850302302108507450322414120984040481e040a0a041401c2806) (.sum 18 13 0x27050301181042140e85032380a0e02606080681e040505010500382806)) (.step 38 (.step 59 (.step 28 (.step 57 (.step 60 (.step 53 (.step 48 (.step 43 (.sum 16 12 0x9056406030761850184208381032781e301638144810200c) (.step 67 (.sum 16 13 0xd08630781842603e28385032781eb8147810180eb80c40023000) (.step 58 (.sum 13 3 0x41d110c878) (.sum 16 12 0x607480601842603e28385032781eb8147810180eb80c3000)))) (.step 54 (.step 43 (.sum 14 9 0x30564182072214084220da81e6059010) (.step 58 (.sum 15 4 0x80e8418103c0802) (.step 62 (.step 63 (.sum 15 12 0x80fcc1b10307850208500f901c381e102c40520094810) (.sum 17 11 0x181f8c0f850600c350c0f8107008360c0b02051b01db80c)) (.sum 17 11 0x581f300e890560830141401084283224101c07860242810)))) (.sum 13 3 0x41b103c800))) (.step 43 (.sum 17 12 0xa82b221a900e4307660280e108107010368c0f240587028200c) (.step 58 (.sum 17 13 0x1a0743c35401e0c0a01842301f0a0e0a064781e5c0a2803080043000) (.step 54 (.sum 14 11 0x206c81d286a814084280fa828607a81a2050804) (.sum 13 3 0x41b103c800))))) (.step 54 (.step 48 (.step 51 (.sum 16 11 0x50661060206c985020460842203e181e08142810a00e) (.sum 16 6 0x30661060083810322014800c)) (.step 58 (.sum 15 11 0x181d2830306cc0e4612181f0838106c2050c07380c) (.step 43 (.sum 15 9 0x405680e861408210820b03ca05880a2810) (.step 62 (.step 63 (.sum 15 12 0x80fc81818367850208500f901c381e102c40520094810) (.sum 17 12 0x203f101f060c0206c0824080f8107018280c0d04051201d300c)) (.sum 17 11 0x581f120ad80740830141401084283224101c07860242810))))) (.sum 13 3 0x41b103c800))) (.sum 17 10 0x2c0e4904c28281811810842832380f0c04850204004)) (.sum 17 11 0x581da4098a050602304108b0700836700f18048a0208004)) (.step 28 (.step 53 (.step 48 (.sum 17 12 0x4030181da408c1842141c140c8f03cb8143c080603970183000) (.sum 13 5 0x106083b413103c800)) (.sum 17 12 0x3c35381d900986050902306108507050325c0f2e05140187000)) (.sum 16 11 0xe04c38506046084220380832981e1814181228104000))) (.step 24 (.sum 16 11 0xa04c4050c04610425030682818261820181e501a1014) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 28 (.sum 17 12 0x3026481183084283828191c0c07040481e5c0a1e040301cb80c) (.sum 16 12 0x4050c0461042283828325030402840261820401e60145010)) (.step 24 (.sum 19 13 0x1204cac0a060118102101036160600a0a01413028200703c0404850082c00e) (.step 24 (.sum 15 5 0x83010502069007400c) (.sum 13 3 0x4131090830)))))))) (.sum 14 5 0x18502121044205200c)) (.step 64 (.step 29 (.step 25 (.sum 18 12 0x90200884830118a04404108e03a4c0c88820180505010100209806) (.step 65 (.step 43 (.sum 19 12 0xf00ac6020b8824180420607406080880d088186a02c6005218080c00c) (.step 57 (.step 28 (.step 48 (.sum 16 12 0x8060784860461842603e28385032b8147810180eb80c3000) (.step 58 (.sum 18 12 0x801d1d060881c8284802109303e080e048360a058680e3a0307000) (.sum 15 10 0x203a5048208500f8410101a1030805880a3010))) (.sum 14 4 0x815a08220e8838)) (.sum 20 12 0xa4072240562a082120480a044010420f83a1483212020060140501004008))) (.sum 16 11 0x20823048a04610440842083610281020101a10161810))) (.sum 14 2 0x820083a)) (.sum 17 13 0x408058246011840882042081b080a05040301a040c1005820286010))) (.step 36 (.step 29 (.step 40 (.step 25 (.step 24 (.sum 17 13 0xf050c02308108a068a03250180c0989040d01e0c0c3005040085002) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 21 (.sum 16 12 0x9050c0461042183c283468325030502a3820601e60142006) (.step 21 (.sum 17 12 0x402860118408450345019280c060545820540f3005140202806) (.sum 18 13 0x2e050301181042120f00836100c85030180a83820180785010600382006))) (.step 24 (.sum 19 12 0xb80a06011810210183a0206c080c854180a01e14020c0038340202002) (.step 24 (.sum 15 10 0x41e0834306440c0410081e2028c03b8060806) (.sum 18 12 0xb8140c04604108603a020d8b832540c0501e14041800e22010b802)))))) (.step 28 (.step 38 (.sum 14 5 0x204c20a08244078800) (.step 24 (.sum 17 11 0x18130c0a120460c210a0e0a0647830240f2e05140187004) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 17 13 0x120460c210a0e0a064a0300c14060907040601e5c0a1e040301cb80c) (.step 24 (.sum 21 12 0x24026508140a808c0704202c1e0040e00706c2b0300581002807846020a800e) (.step 24 (.sum 16 7 0x838103218302014600ee00c0804) (.sum 13 3 0x4131090830))))))) (.step 24 (.sum 16 12 0x5050c046104228382832503040261020401e201860141004) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 21 (.sum 16 12 0x5050c0461042283828321030502a40261820401e20186014) (.step 21 (.sum 16 11 0x4050c0461042283828325030402a1820401e60145010) (.sum 18 13 0x2a050301181042020f00836040c0602a10098182010078201814041800e))) (.step 24 (.sum 18 13 0x2c050301181042040e81838020d8503008098401e040605010600382004) (.step 24 (.step 21 (.sum 16 13 0x1050c0461042303830321030502a50261820401e28187014400c) (.step 21 (.sum 15 7 0x20e0419103020544051807700c) (.sum 18 13 0x29050301181042020f00836040c0702a14098182010078281814041800e))) (.sum 16 12 0xc85060460842183a38380832d030281e18142810600e7000)))))))) (.sum 14 5 0x18502121044205200c)) (.step 28 (.step 40 (.step 24 (.sum 17 12 0xa028601184084383a301c200c0a04c2822500f0805840286012) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 25 (.sum 18 12 0x901183042060e85838260d098324c0c068203007960143c041000c) (.sum 18 11 0x240460c108183a160e098324c0c068203007960143c041000c)) (.step 24 (.sum 18 13 0x2c050301181042060e80838020d8503008098401e040605010600382004) (.step 24 (.step 25 (.sum 16 10 0x83a1038103410322030102608222014600ee00c) (.sum 16 9 0x83a103810322030102608222014600ee00c)) (.sum 16 12 0xc05060460842303a1838b030281e081608142010600e5800)))))) (.sum 14 5 0x18502121044205200c)) (.step 40 (.step 24 (.sum 17 12 0xc82830118208430382018140985044501e080b040501024a00e) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 21 (.sum 17 13 0x1c050602304108607010302415140986044481e080d020582028c00e) (.step 21 (.step 25 (.sum 16 12 0x4050c04610422838283428325030402a1820401e60145010) (.sum 16 11 0x4050c0461042283828325030402a1820401e60145010)) (.sum 18 13 0x2a050301181042020f00836040c0602a10098182010078201814041800e))) (.step 24 (.sum 18 13 0x2c050301181042040e80838020d8503008098401e040605010600382004) (.step 24 (.step 21 (.sum 16 13 0xa0506046084218380830202a28261822281e081a08160814400e) (.step 21 (.step 25 (.sum 15 8 0x107020d0419103020544051807700c) (.sum 15 7 0x20e0419103020544051807700c)) (.sum 18 13 0x29050301181042020f00836040c0702a14098182010078281814041800e))) (.sum 16 12 0xc05060460842183a1838b030281e081608142010600e5800)))))) (.sum 14 5 0x18502121044205200c)))) (.sum 19 11 0x8c1224023060420606c180a03c100b01a050302c058180913010))))) (.step 25 (.step 35 (.sum 18 12 0xb01181042700f8883c0a0d0d8321407860141404040080c0185002) (.step 36 (.step 38 (.sum 17 11 0x48131808c1042041b140c9c03c601228082802050085802) (.step 28 (.step 20 (.step 24 (.sum 18 13 0x2604c7811828420e0f06838260d09832260c070200207958140c041a00c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 19 13 0xc04c9008c18108401c130342c064800c074101681e5802878041000601806) (.step 24 (.step 40 (.sum 18 12 0x9c140a04c301181042140c0182806098182006078101414041400e) (.sum 18 13 0x985098131e0460a108383c1a0e09834260c8702002079581432041a00c)) (.step 24 (.sum 16 11 0x103420322030102810260820081e2014600ee00c0806) (.sum 13 3 0x4131090830)))))) (.step 24 (.sum 16 13 0x804c60460842103c18382034203228300828082418204814600c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 19 14 0x2402306042100704c0d0b01926030060500c09074101981e5802878041000601806) (.step 24 (.step 76 (.step 40 (.sum 20 13 0x9d850290982004c01046038420303c01836060200781e00814118105200e01802) (.sum 15 12 0x60a08130424183c207020d041928285048208080a400c)) (.sum 13 3 0x426208c830)) (.step 24 (.sum 18 12 0x60e03834120c8603004098082204080101e1c051500ec40301002) (.sum 13 3 0x4131090830))))))) (.step 34 (.step 37 (.step 47 (.step 44 (.sum 16 12 0x8058205e80461042183c283468323020801e601450104008) (.sum 15 14 0x202c605e8094410841c08341064c07a00d2018402940420071006)) (.sum 16 9 0x605e104a404c1048c046102618200818100e)) (.sum 19 14 0x240252404408098901181821078380f0681e0c86813048203a03c1a060780835008)) (.step 40 (.step 29 (.step 24 (.sum 17 13 0xa050c02308108b07048342419280c1204c2820400f1206160281012) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 21 (.sum 16 12 0x9050c0461042183c283468325030502a3820601e60142006) (.step 21 (.sum 16 12 0x4050c04610422838283428325030402a1820401e60145010) (.sum 18 13 0x2e050301181042120f008360e0c85030180a83820180785010600382006))) (.step 24 (.sum 21 13 0x1420501f0261501180e0840603c0041d00e0d8530600c0200800f08c0415001c03802) (.step 24 (.sum 15 10 0x41e0834306440c0410081e2028c03b8060806) (.sum 13 3 0x4131090830)))))) (.step 24 (.sum 17 13 0xa050c02308108b07048342419280c1204c2820400f1206160281012) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 21 (.sum 16 12 0x9050c0461042183c283468325030502a3820601e60142006) (.step 21 (.sum 16 12 0x4050c04610422838283428325030402a1820401e60145010) (.sum 18 13 0x2e050301181042120f008360e0c85030180a83820180785010600382006))) (.step 24 (.sum 21 13 0x1420501f0261501180e0840683c0041d00e0d8530600c0200800f08c0415001c03802) (.step 24 (.sum 15 10 0x41e0834306440c0410081e2028c03b8060806) (.sum 13 3 0x4131090830))))))) (.sum 14 5 0x18504110848205200c))))) (.sum 19 13 0x230489008c18108181a09032150402c0682c0c05016180280c048c80806002))) (.step 35 (.sum 18 12 0xb01181042700f8883c2c0d8d8321407860141404040080c0185002) (.step 36 (.step 38 (.sum 17 11 0x48131808c10422c1b140c9c03c601228082802050085802) (.step 28 (.step 20 (.step 24 (.sum 18 12 0x98131e0460a108383c1a0e09832260c070200207958140c041a00c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 19 13 0xc04c9008c18108401c030362c064800c074101681e5802878041000601806) (.step 24 (.step 40 (.sum 18 12 0x9c140a04c301181042140c0182806098182006078101414041400e) (.sum 18 12 0x26142604c7811828420e0f06838260c8702002079581432041a00c)) (.step 24 (.sum 16 11 0x103620322030102810260820081e2014600ee00c0806) (.sum 13 3 0x4131090830)))))) (.step 24 (.sum 16 12 0x804c60460842103c1838203228300828082418204814600c) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 19 14 0x2402306042100700c0d8b01926030060500c09074101981e5802878041000601806) (.step 24 (.step 76 (.step 40 (.sum 20 13 0x9d850290982004c01046038420303c01836060200781e00814118105200e01802) (.sum 15 11 0xc1410260848307840e041928285048208080a400c)) (.sum 13 3 0x426208c830)) (.step 24 (.sum 18 12 0x60e01036120c8603004098082204080101e1c051500ec40301002) (.sum 13 3 0x4131090830))))))) (.step 34 (.step 37 (.step 47 (.step 44 (.sum 16 12 0x8058205e80461042183c403668323020801e601450104008) (.sum 15 13 0x4058c0bd012882108381064c07a00d2018402940420071006)) (.sum 16 9 0x605e104a404c1048c046102618200818100e)) (.sum 19 13 0x4804a48088101312023030420f0701e0c86813048203a03c1a060780835008)) (.step 40 (.step 29 (.step 24 (.sum 16 12 0x5050c046104228382832503040261020401e201860141004) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 21 (.sum 16 12 0x9050c0461042183c403668325030502a3820601e60142006) (.step 21 (.sum 16 11 0x4050c0461042283828325030402a1820401e60145010) (.sum 18 13 0x2e050301181042120f040360e0c85030180a83820180785010600382006))) (.step 24 (.sum 21 13 0x1420501f0261501180e0840603c0041d00e0d8530600c0200800f08c0415001c03802) (.step 24 (.sum 15 10 0x41e1036306440c0410081e2028c03b8060806) (.sum 13 3 0x4131090830)))))) (.step 24 (.sum 16 12 0x5050c046104228382832503040261020401e201860141004) (.step 24 (.sum 12 2 0x848830) (.step 24 (.step 21 (.sum 16 12 0x9050c0461042183c403668325030502a3820601e60142006) (.step 21 (.sum 16 11 0x4050c0461042283828325030402a1820401e60145010) (.sum 18 13 0x2e050301181042120f040360e0c85030180a83820180785010600382006))) (.step 24 (.sum 21 13 0x1420501f0261501180e0840683c0041d00e0d8530600c0200800f08c0415001c03802) (.step 24 (.sum 15 10 0x41e1036306440c0410081e2028c03b8060806) (.sum 13 3 0x4131090830))))))) (.sum 14 5 0x18504110848205200c))))) (.sum 19 13 0x230489008c18108301b09032150402c0682c0c05016180280c048c80806002))))) (.step 34 (.step 25 (.step 28 (.step 37 (.sum 18 14 0x8c1282042300f8083c140e05034140c8a02414078501830050581228040d00e) (.sum 20 14 0x9004a5e044060422403e0183c0983814834148321e0243e01e0f0181e010660080b004)) (.step 37 (.sum 18 14 0x8c1282042300f8583c140e05034140c8a02414078501830050581228040d00e) (.sum 20 14 0x9004a5e044060422403e0b03c0983814834148321e0243e01e0f0181e010660080b004))) (.step 28 (.step 35 (.step 37 (.sum 18 13 0x2e84a581182842680f8203c0e0e0903248090381e24061481432041880e) (.sum 18 13 0x3c04a5811a90440a109a03e080f03838240c92024600789018320425008)) (.step 37 (.sum 16 13 0x884a20460842203e183810322024181e1018281420122810280e) (.sum 18 13 0x2404a18119704406108603e0a0e0503218091001e0c06078106c0204004))) (.step 35 (.step 37 (.sum 18 13 0x2e84a581182842680f8583c0e0e0903248090381e24061481432041880e) (.sum 18 13 0x3c04a5811a90440a109a03e160f03838240c92024600789018320425008)) (.sum 18 13 0x24046501103042280f0b8380e0c8602458078301848048f010600201004)))) (.step 51 (.step 40 (.step 25 (.step 29 (.step 27 (.sum 18 13 0x32050541982042300f8303c120e81036140c8a01e28043000e0e0105002) (.sum 18 13 0x32050541982042300f8303c120e81036100c8a01e28043000e0e0105002)) (.step 36 (.step 75 (.sum 17 12 0x404b74140a0cc1042301f060f05064501e080a14042801c2802) (.sum 19 12 0x6e12cf019830212403e1b07478098780f0f0180c02838048f0084000e)) (.sum 18 11 0xa0488c141406608108c03e020f0201402048a010980385000))) (.step 38 (.step 28 (.step 27 (.step 29 (.step 52 (.sum 16 10 0x1068985050660842203e281e08142810a00e1000) (.sum 13 5 0x106882640f903c800)) (.sum 17 11 0x5813080a01042301f0a0e850702832800f18050a0208000)) (.sum 16 12 0xb04c48500842303e28362832801e08142812281028021800)) (.sum 17 10 0x2c09840500821180f850702832800f18050a0208000)) (.sum 16 10 0xa04ca050a0661042603e183c101418125010e00e))) (.sum 19 12 0x810a0a01993822040423007c020f00813008182f02802048a00809800)) (.step 25 (.step 35 (.sum 16 9 0x40463066203e083c103418322014800c0802) (.step 36 (.step 40 (.step 24 (.sum 17 13 0xf050c02308108a068a03250180c0989040d01e0c0c3005040085002) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 18 13 0xb050f011850420c0f0e034640c9c0303a081981e840519010300305806) (.step 24 (.sum 14 3 0x20504198830) (.step 24 (.sum 18 11 0x103c0c0d05032140c018200607860144803aa00c020181002) (.sum 14 7 0x1050419883240c08128030802)))))) (.sum 14 5 0x18502121044205200c)) (.sum 19 13 0x230489008c18108181a09032150402c0682c0c05016180280c048c80806002))) (.step 28 (.step 35 (.sum 17 10 0x1008ca066201f020f030703832380a0403ba0181000) (.step 36 (.step 40 (.step 22 (.sum 12 2 0x85082c) (.step 22 (.step 38 (.step 59 (.step 54 (.step 57 (.step 43 (.sum 15 12 0xc0ad01c98361042207040c9c0f18168028e040407480c) (.step 58 (.sum 16 11 0x20742072106c08485066103e103818323814080ee80c) (.step 62 (.step 63 (.sum 16 12 0x407e106c885020661042403e1038481e1816101420123810) (.sum 17 11 0x81f840f8106c04240c198207c10380c190e050901d280c)) (.sum 17 11 0x501f2c0e8805624280210850644020340f0205050242810)))) (.sum 15 9 0x4072409841408330832203c20490060804)) (.sum 13 3 0x41b103c800)) (.sum 16 9 0x1076104c306608381032081e2014800c0800)) (.sum 17 10 0x409808483033040e04064082c0413020808029000c)) (.step 24 (.step 20 (.sum 14 4 0x814106620b0828) (.sum 16 13 0xe050c0461066104228385030302c1028401e1018101450120804)) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 17 7 0x18198207020320818020808029000c) (.step 24 (.sum 14 3 0x20504198830) (.step 24 (.sum 15 8 0x107020c9018102c10444051807700c) (.step 20 (.sum 14 4 0x814106620b0828) (.sum 14 6 0x814106640c082c20a0800))))))))) (.sum 14 5 0x18502121044205200c)) (.step 64 (.step 38 (.step 47 (.step 58 (.sum 16 7 0x2074105e3066083810322014800c) (.sum 15 10 0x203a5048208500f8410101a1030805880a3010)) (.step 57 (.sum 15 10 0x2039305e408c419901f08382028403a8061000) (.sum 15 9 0x60726098412083310441064404a0060804))) (.sum 19 12 0x4c09818200d0244e0460d084100e04c190c8201302c66050b8081600c)) (.sum 20 12 0x180804304890046060440c04203038108200d01a06818160160f01426010)))) (.step 35 (.sum 17 10 0x1008ca066201f080f030703832380a0403ba0181000) (.step 36 (.step 40 (.step 24 (.sum 16 12 0x5050c046104228382832503040261020401e201860141004) (.step 24 (.sum 12 2 0x848830) (.step 24 (.sum 18 11 0x240460c108403c160e098324c0c068203007960143c041000c) (.step 24 (.sum 14 3 0x20504198830) (.step 24 (.sum 16 9 0x83c103810322030102608222014600ee00c) (.sum 15 8 0x20a0819841c0832406040520061000)))))) (.sum 14 5 0x18502121044205200c)) (.sum 17 11 0x2c123008c2042081c0a08060341818180b0805020247010))))))))) h (by decide+kernel)
theorem row {a q o k p v r i l j w c aa bb yy e:ℤ}
    (site:C59 a k p v r i l j) (AA0:B9B a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (AFp:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0)
    (qq:a-a%2≤2*q) (ng:i=1→a+2*r< -1→a+2*r-2≤v)
    (aEq:2*aa=a+r-o) (bEq:4*bb=k-2*r-2*o) (yEq:4*yy=q-o)
    (ea:aa-aa%2≤e) (eb:min (bb-bb%2) (yy-yy%2)≤e):
    0≤3*o+p+5*v-2*r+27*l-5*i-24*j-5*(a%2)+6*e:=by
 unfold C59 at site
 unfold B9B at AA0
 dsimp only at site AA0
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=AA0
 by_contra! KG
 have x0 : 0 ≤ 2*(a/2)+(a%2) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq;omega
 have x1 : 0 ≤ 2*(o/2) := by clear * - ho ek ev oo ck de eq aEq bEq yEq;omega
 have x2 : 0 ≤ 2*(o/2)+4*(yy) := by clear * - hq ek ev oo ck de eq aEq bEq yEq;omega
 have x3 : 0 ≤ (-2)*(a/2)+(-1)*(a%2)+4*(o/2)+2 := by clear * - size ek ev oo ck de eq aEq bEq yEq;omega
 have x4 : 0 ≤ (l) := by clear * - ll ek ev oo ck de eq aEq bEq yEq;omega
 have x5 : 0 ≤ (i) := by clear * - ii ek ev oo ck de eq aEq bEq yEq;omega
 have x6 : 0 ≤ (j) := by clear * - jj ek ev oo ck de eq aEq bEq yEq;omega
 have x7 : 0 ≤ (-1)*(l)+(-1)*(j)+1 := by clear * - ll jj lj ek ev oo ck de eq aEq bEq yEq;omega
 have x8 : 0 ≤ (l)+(-1)*(i) := by clear * - il ek ev oo ck de eq aEq bEq yEq;omega
 have x9 : 0 ≤ (-4)*(a/2)+(-2)*(a%2)+8*(o/2)+4*(aa)+4*(bb)+2*(l)+(-4)*(j) := by clear * - AFp kl lj ek ev oo ck de eq aEq bEq yEq;omega
 have KW : 0 ≤ (-6)*(a/2)+(-3)*(a%2)+10*(o/2)+6*(aa)+4*(bb)+(-4)*(w/2)+3*(l)+(-4)*(j) := by clear * - pj ek ev oo ck de eq aEq bEq yEq;omega
 have LH : 0 ≤ 2*(a/2)+(a%2)+4*(v/2)+8*(l)+(-1)*(i)+(-8)*(j) := by clear * - ch ek ev oo ck de eq aEq bEq yEq;omega
 have LS : 0 ≤ 2*(a/2)+2*(l)+(-2)*(max 0 (-(a+2*r))) := by clear * - fj ek ev oo ck de eq aEq bEq yEq;omega
 have LU : 0 ≤ 2*(v/2)+4*(l)+(-4)*(j)+(max 0 (-(a+2*r))) := by clear * - v0 ek ev oo ck de eq aEq bEq yEq;omega
 have Kp : 0 ≤ (a%2) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq;omega
 have KN : 0 ≤ (-1)*(a%2)+1 := by clear * - a0 ek ev oo ck de eq aEq bEq yEq;omega
 have La : 0 ≤ (-2)*(a/2)+4*(o/2)+8*(yy) := by clear * - qq ek ev oo ck de eq aEq bEq yEq;omega
 have Ku : 0 ≤ (-4)*(a/2)+(-2)*(a%2)+8*(o/2)+4*(aa)+4*(bb)+(-2)*(max 0 (-(a+2*r)))+4 := by clear * - kr ek ev oo ck de eq aEq bEq yEq;omega
 have KV : 0 ≤ (max 0 (-(a+2*r))) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq;omega
 have KL : 0 ≤ (-2)*(a/2)+(-1)*(a%2)+4*(o/2)+4*(aa)+(max 0 (-(a+2*r))) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq;omega
 have MI : (0 ≤ (-1)*(max 0 (-(a+2*r))) ∨ 0 ≤ 2*(a/2)+(a%2)+(-4)*(o/2)+(-4)*(aa)+(-1)*(max 0 (-(a+2*r)))) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq;omega
 have MU : (0 ≤ (-1)*(i) ∨ (0 ≤ (-2)*(a/2)+(-1)*(a%2)+4*(o/2)+4*(aa)+1 ∨ 0 ≤ 2*(a/2)+(a%2)+(-4)*(o/2)+(-4)*(aa)+2*(v/2)+2)) := by clear * - ng ii ek ev oo ck de eq aEq bEq yEq;omega
 have MJ : (0 ≤ (-1)*(l) ∨ (0 ≤ (-1)*(max 0 (-(a+2*r))) ∨ 0 ≤ 2*(v/2)+(max 0 (-(a+2*r)))+3)) := by clear * - fl ll ek ev oo ck de eq aEq bEq yEq;omega
 have MD : (0 ≤ (-1)*(i) ∨ (0 ≤ 2*(v/2)+4 ∨ 0 ≤ 2*(v/2)+(max 0 (-(a+2*r)))+2)) := by clear * - fr ii ek ev oo ck de eq aEq bEq yEq;omega
 have Mq : (0 ≤ (-1)*(i) ∨ (0 ≤ (-1)*(a%2) ∨ (0 ≤ (a/2)+(-1) ∨ (0 ≤ 2*(v/2)+3 ∨ (0 ≤ (-2)*(v/2)+(-5) ∨ 0 ≤ (-2)*(a/2)+(-1)*(a%2)+2*(o/2)+2*(aa)))))) := by clear * - reg ii a0 v0 ek ev oo ck de eq aEq bEq yEq;omega
 have NJ : (0 ≤ 8*(a/2)+4*(a%2)+(-14)*(o/2)+(-8)*(aa)+(-4)*(bb)+2*(v/2) ∨ 0 ≤ 8*(a/2)+4*(a%2)+(-14)*(o/2)+(-8)*(aa)+(-4)*(bb)+(-4)*(yy)+8*(w/2)+2*(v/2)) := by clear * - u1 ek ev oo ck de eq aEq bEq yEq;omega
 have Ms : (0 ≤ (-8)*(a/2)+(-4)*(a%2)+14*(o/2)+8*(aa)+4*(bb)+(-2)*(v/2) ∨ 0 ≤ (-4)*(yy)+8*(w/2)) := by clear * - u2 ek ev oo ck de eq aEq bEq yEq;omega
 have Lr : (0 ≤ (-8)*(a/2)+(-4)*(a%2)+14*(o/2)+8*(aa)+4*(bb)+4*(yy)+(-8)*(w/2)+(-2)*(v/2) ∨ 0 ≤ 4*(yy)+(-8)*(w/2)) := by clear * - u3 ek ev oo ck de eq aEq bEq yEq;omega
 have NP : (0 ≤ 8*(a/2)+4*(a%2)+(-14)*(o/2)+(-8)*(aa)+(-8)*(bb)+4*(yy)+2*(v/2) ∨ 0 ≤ 8*(a/2)+4*(a%2)+(-14)*(o/2)+(-12)*(aa)+(-4)*(bb)+4*(yy)+2*(v/2)) := by clear * - v1 ek ev oo ck de eq aEq bEq yEq;omega
 have Nb : (0 ≤ (-8)*(a/2)+(-4)*(a%2)+14*(o/2)+8*(aa)+8*(bb)+(-4)*(yy)+(-2)*(v/2) ∨ 0 ≤ (-4)*(aa)+4*(bb)) := by clear * - v2 ek ev oo ck de eq aEq bEq yEq;omega
 have Nk : (0 ≤ (-8)*(a/2)+(-4)*(a%2)+14*(o/2)+12*(aa)+4*(bb)+(-4)*(yy)+(-2)*(v/2) ∨ 0 ≤ 4*(aa)+(-4)*(bb)) := by clear * - v3 ek ev oo ck de eq aEq bEq yEq;omega
 have OV:0≤(-1)*(aa)+2*(e/2)+1:=OB ea
 have PK:(0≤(-1)*(bb)+2*(e/2)+1∨0≤(-1)*(yy)+2*(e/2)+1):=OB eb
 have O9 : 0 ≤ 2*(a/2)+6*(a%2)+(-12)*(o/2)+(-2)*(aa)+(-4)*(bb)+4*(w/2)+(-10)*(v/2)+(-27)*(l)+5*(i)+24*(j)+(-12)*(e/2)+(-1) := by clear * - KG ek ev oo ck de eq aEq bEq yEq;omega
 have RG:(0≤(-3)*(a/2)+(-1)*(a%2)+5*(o/2)+3*(aa)+2*(bb)+(-2)*(w/2)+(-1)∨0≤3*(a/2)+(a%2)+(-5)*(o/2)+(-3)*(aa)+(-2)*(bb)+2*(w/2)):=OB a0
 have Ri:(0≤(yy)+(-1)*(e/2)+(-1)∨0≤(-1)*(yy)+(e/2)):=OB a0
 have TU:(0≤(a%2)+(-1)∨0≤(-1)*(a%2)):=OB a0
 have TG:(0≤(j)+(-1)∨0≤(-1)*(j)):=OB a0
 have VE:(0≤(-1)*(a/2)+(o/2)+(aa)+(-1)∨0≤(a/2)+(-1)*(o/2)+(-1)*(aa)):=OB a0
 have VX:(0≤(-2)*(a/2)+(-1)*(a%2)+4*(o/2)+2*(aa)+2*(bb)+(-1)∨0≤2*(a/2)+(a%2)+(-4)*(o/2)+(-2)*(aa)+(-2)*(bb)):=OB a0
 have Xa:(0≤(l)+(-1)∨0≤(-1)*(l)):=OB a0
 have Xd:(0≤(bb)+(-2)*(yy)+(-1)∨0≤(-1)*(bb)+2*(yy)):=OB a0
 have Xk:(0≤(-1)*(yy)+(v/2)+(e/2)+(-1)∨0≤(yy)+(-1)*(v/2)+(-1)*(e/2)):=OB a0
 have pQ:(0≤(-1)*(aa)+2*(e/2)∨0≤(aa)+(-2)*(e/2)+(-1)):=OB a0
 have sN:(0≤(o/2)+(-1)∨0≤(-1)*(o/2)):=OB a0
 have sO:(0≤(-1)*(aa)+2*(e/2)+(-1)∨0≤(aa)+(-2)*(e/2)):=OB a0
 have x46:(0≤(-1)*(a/2)+(o/2)+(aa)+1∨0≤(a/2)+(-1)*(o/2)+(-1)*(aa)+(-2)):=OB a0
 have x47:(0≤(o/2)+2*(e/2)+(-1)∨0≤(-1)*(o/2)+(-2)*(e/2)):=OB a0
 have yM:(0≤(o/2)+2*(yy)+(-1)∨0≤(-1)*(o/2)+(-2)*(yy)):=OB a0
 have x49:(0≤(-1)*(yy)+2*(e/2)∨0≤(yy)+(-2)*(e/2)+(-1)):=OB a0
 have x50:(0≤(bb)∨0≤(-1)*(bb)+(-1)):=OB a0
 have x51:(0≤(v/2)+2*(l)+(-1)∨0≤(-1)*(v/2)+(-2)*(l)):=OB a0
 have x52:(0≤(o/2)+2*(e/2)∨0≤(-1)*(o/2)+(-2)*(e/2)+(-1)):=OB a0
 have x53:(0≤(i)+(-1)∨0≤(-1)*(i)):=OB a0
 have x54:(0≤(a/2)∨0≤(-1)*(a/2)+(-1)):=OB a0
 have x55:(0≤(bb)+(-2)*(yy)∨0≤(-1)*(bb)+2*(yy)+(-1)):=OB a0
 have x56:(0≤(v/2)+2*(l)∨0≤(-1)*(v/2)+(-2)*(l)+(-1)):=OB a0
 have x57:(0≤(w/2)+(-1)∨0≤(-1)*(w/2)):=OB a0
 have x58:(0≤(yy)+(-1)*(e/2)∨0≤(-1)*(yy)+(e/2)+(-1)):=OB a0
 have x59:(0≤(aa)+(-2)*(yy)+(-1)∨0≤(-1)*(aa)+2*(yy)):=OB a0
 have x60:(0≤(-1)*(yy)+2*(e/2)+(-1)∨0≤(yy)+(-2)*(e/2)):=OB a0
 have x61:(0≤(e/2)∨0≤(-1)*(e/2)+(-1)):=OB a0
 have x62:(0≤(w/2)+(-2)∨0≤(-1)*(w/2)+1):=OB a0
 have x63:(0≤(-1)*(yy)+(v/2)+(e/2)∨0≤(yy)+(-1)*(v/2)+(-1)*(e/2)+(-1)):=OB a0
 have x64:(0≤(aa)+(-1)*(bb)+(-1)∨0≤(-1)*(aa)+(bb)):=OB a0
 have x65:(0≤(-1)*(bb)+2*(e/2)+(-1)∨0≤(bb)+(-2)*(e/2)):=OB a0
 have x66:(0≤(w/2)∨0≤(-1)*(w/2)+(-1)):=OB a0
 have x67:(0≤(yy)+(-1)∨0≤(-1)*(yy)):=OB a0
 have x68:(0≤(a/2)+(-1)∨0≤(-1)*(a/2)):=OB a0
 have x69:(0≤(-1)*(a/2)+(o/2)+(aa)∨0≤(a/2)+(-1)*(o/2)+(-1)*(aa)+(-1)):=OB a0
 have x70:(0≤(bb)+(-2)*(yy)+(-2)∨0≤(-1)*(bb)+2*(yy)+1):=OB a0
 have x71:(0≤(-3)*(a/2)+(-1)*(a%2)+5*(o/2)+3*(aa)+2*(bb)+(-2)*(w/2)+(-3)∨0≤3*(a/2)+(a%2)+(-5)*(o/2)+(-3)*(aa)+(-2)*(bb)+2*(w/2)+2):=OB a0
 have x72:(0≤(o/2)+2*(yy)+(-2)∨0≤(-1)*(o/2)+(-2)*(yy)+1):=OB a0
 have x73:(0≤(v/2)+2*(l)+(-3)∨0≤(-1)*(v/2)+(-2)*(l)+2):=OB a0
 have x74:(0≤(aa)+(-1)*(bb)∨0≤(-1)*(aa)+(bb)+(-1)):=OB a0
 have x75:(0≤(-2)*(a/2)+(-1)*(a%2)+4*(o/2)+2*(aa)+2*(bb)∨0≤2*(a/2)+(a%2)+(-4)*(o/2)+(-2)*(aa)+(-2)*(bb)+(-1)):=OB a0
 have x76:(0≤(-1)*(yy)+(v/2)+(e/2)+1∨0≤(yy)+(-1)*(v/2)+(-1)*(e/2)+(-2)):=OB a0
 exact cert (.branch 6 (.branch 3 (.branch 1 (.leaf (a/2)) (.branch 2 (.leaf (a%2)) (.leaf (o/2)))) (.branch 4 (.leaf (aa)) (.branch 5 (.leaf (bb)) (.leaf (yy))))) (.branch 9 (.branch 7 (.leaf (w/2)) (.branch 8 (.leaf (v/2)) (.leaf (l)))) (.branch 11 (.branch 10 (.leaf (i)) (.leaf (j))) (.branch 12 (.leaf (max 0 (-(a+2*r)))) (.leaf (e/2)))))) ⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,⟨x7,x8⟩⟩⟩⟩,⟨⟨⟨x9,KW⟩,⟨LH,⟨LS,LU⟩⟩⟩,⟨⟨Kp,KN⟩,⟨La,⟨Ku,KV⟩⟩⟩⟩⟩,⟨⟨⟨⟨KL,MI⟩,⟨MU,MJ⟩⟩,⟨⟨MD,Mq⟩,⟨NJ,⟨Ms,Lr⟩⟩⟩⟩,⟨⟨⟨NP,Nb⟩,⟨Nk,⟨OV,PK⟩⟩⟩,⟨⟨O9,RG⟩,⟨Ri,⟨TU,TG⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨VE,VX⟩,⟨Xa,Xd⟩⟩,⟨⟨Xk,pQ⟩,⟨sN,⟨sO,x46⟩⟩⟩⟩,⟨⟨⟨x47,yM⟩,⟨x49,⟨x50,x51⟩⟩⟩,⟨⟨x52,x53⟩,⟨x54,⟨x55,x56⟩⟩⟩⟩⟩,⟨⟨⟨⟨x57,x58⟩,⟨x59,⟨x60,x61⟩⟩⟩,⟨⟨x62,x63⟩,⟨x64,⟨x65,x66⟩⟩⟩⟩,⟨⟨⟨x67,x68⟩,⟨x69,⟨x70,x71⟩⟩⟩,⟨⟨x72,x73⟩,⟨x74,⟨x75,x76⟩⟩⟩⟩⟩⟩⟩
end Local77A


set_option maxHeartbeats 35000000
set_option maxRecDepth 16000
namespace Local77B
open ProximityPrize.SubmissionBinaryLower
private def Xo:Lean.RArray ugQ.Lh:=(Kh 36 (Kh 18 (Kh 9 (Kh 4 (Kh 2 A1t AwF) (Kh 6 (Kh 5 (Ly (Kr Kt A4M)) (Ly (Kr Kt A1u))) (Kh 7 (Ly (Kr Kt AJ2)) (Kh 8 (Ly B9n) (Ly (Kr Kt (KH (KH A8X ASm) AsR))))))) (Kh 13 (Kh 11 (Kh 10 (Ly (Kr Kt (KH (KH (KH (KH (KH BSO (OQ 12 AuB)) BXX) (OQ (-4) BQw)) (OQ 3 A4M)) AsR))) (Ly (Kr Kt BVL))) (Kh 12 (Ly (Kr Kt BLI)) (Ly (Kr Kt Bfv)))) (Kh 15 (Kh 14 (Ly (Kr Kt Arx)) (Ly B5h)) (Kh 16 (Ly (Kr Kt AXJ)) (Kh 17 (Ly (Kr Kt (KH (KH A8X Aad) (AGA 4)))) (Ly (Kr Kt (KH (KH APl Bfx) AmL)))))))) (Kh 27 (Kh 22 (Kh 20 (Kh 19 (Ly (Kr Kt BNh)) (Ly (Kr Kt (KH (KH A43 CDZ) BNh)))) (Kh 21 (Ly (Mu AmK (Kr Kt (KH (KH AwE B9p) Bfx)))) (Ly (Mu A1v (Mu (Kr Kt (KH (KH A43 CDZ) AmL)) (Kr Kt (KH (KH (KH AwE B9p) BD1) ATo))))))) (Kh 24 (Kh 23 (Ly BNi) (Ly A7V)) (Kh 25 (Ly (Mu A1v (Mu BPO (Mu BQx (Mu AUx (Mu BA4 (Kr Kt (KH (KH Bh0 BMT) Ae5)))))))) (Kh 26 (Ly (Mu (Kr Kt (KH (KH CSL BAD) BD1)) (Kr Kt (KH (KH (KH (KH CSL BAD) AKo) BLJ) BD1)))) (Ly (Mu (Kr Kt (KH (KH Bm1 BXX) Apx)) CXk)))))) (Kh 31 (Kh 29 (Kh 28 (Ly (Mu (Kr Kt (KH (KH (KH (KH Bm1 BXX) AyL) CXl) Apx)) BbO)) (Ly (Mu (Kr Kt (KH (KH (KH CSL (OQ (-8) AuC)) AyL) BD1)) (Kr Kt (KH (KH (KH (KH CNP (OQ (-24) AuB)) BAD) AyL) BD1))))) (Kh 30 (Ly (Mu (Kr Kt (KH (KH (KH Bm1 (OQ 8 AuC)) AKo) Apx)) (Kr Kt (KH B9p BXX)))) (Ly (Mu (Kr Kt (KH (KH (KH (KH Aft (OQ 24 AuB)) BXX) AKo) Apx)) (Kr Kt (KH CDZ BAD)))))) (Kh 33 (Kh 32 (Ly Bfz) (Ly Aaz)) (Kh 34 (Ly (Kr Kt (KH (KH (KH (KH (KH (KH (KH (KH (KH BCt (OQ 3 Arx)) (OQ (-6) AUL)) ATc) (OQ (-6) APU)) (OQ (-15) A4M)) (OQ 4 AaT)) (OQ 12 A1u)) (OQ (-8) BPQ)) AwH))) (Kh 35 (Ly CrD) (Ly (Mu Cjx C8B)))))))) (Kh 54 (Kh 45 (Kh 40 (Kh 38 (Kh 37 (Ly (Mu (Kr Kt CXo) (Kr Kt (KH C8E AwH)))) (Ly (Mu Avk BPO))) (Kh 39 (Ly BkN) (Ly (Mu (Kr Kt (KH CXo AwH)) (Kr Kt C8E))))) (Kh 42 (Kh 41 (Ly BPS) (Ly (Mu (Kr Kt (KH AuB AwH)) (Kr Kt Byf)))) (Kh 43 (Ly (Mu (Kr Kt (KH (KH CDc BPP) AwH)) (Kr Kt (KH ACf CDb)))) (Kh 44 (Ly A4O) (Ly (Mu (Kr Kt (KH (KH CDb BE1) AwH)) (Kr Kt (KH BPP BLK)))))))) (Kh 49 (Kh 47 (Kh 46 (Ly (Mu (Kr Kt (KH CDc BPP)) (Kr Kt (KH (KH ACf CDb) AwH)))) (Ly CHj)) (Kh 48 (Ly CDg) (Ly (Mu Cj2 B9q)))) (Kh 51 (Kh 50 (Ly CNQ) (Ly (Mu B5l CzH))) (Kh 52 (Ly (Mu (Kr Kt (KH (KH (KH (KH DGU (OQ 6 AuB)) BPR) BGJ) AwH)) (Kr Kt (KH (KH (KH Bm0 (OQ (-6) AuB)) BAB) (OQ 2 BQw))))) (Kh 53 (Ly (Mu BvU A1v)) (Ly CNT)))))) (Kh 63 (Kh 58 (Kh 56 (Kh 55 (Ly (Mu (Kr Kt (KH CDb BE1)) (Kr Kt (KH (KH BPP BLK) AwH)))) (Ly (Mu (Kr Kt BVM) (Kr Kt (KH (KH AuC BLK) AwH))))) (Kh 57 (Ly (Mu (Kr Kt (KH AuC AwH)) (Kr Kt B1x))) (Ly (Mu (Kr Kt AuB) (Kr Kt (KH Byf AwH)))))) (Kh 60 (Kh 59 (Ly CrE) (Ly AON)) (Kh 61 (Ly (Mu (Kr Kt AuA) (Kr Kt (KH B1y AwH)))) (Kh 62 (Ly (Mu (Kr Kt (KH BPP B5j)) (Kr Kt (KH (KH CDb CDd) AwH)))) (Ly (Mu (Kr Kt (KH BNh AwH)) AmK)))))) (Kh 68 (Kh 65 (Kh 64 (Ly CXm) (Ly BkO)) (Kh 66 (Ly C8D) (Kh 67 (Ly (Mu (Kr Kt (KH BPP B1x)) (Kr Kt (KH (KH CDb AuC) AwH)))) (Ly (Mu (Kr Kt (KH CXo CHk)) (Kr Kt (KH C8E AmL))))))) (Kh 70 (Kh 69 (Ly Cdn) (Ly BSR)) (Kh 71 (Ly BdT) (Kh 72 (Ly (Mu (Kr Kt (KH (KH BPP B5j) AmL)) (Kr Kt (KH (KH CDb CDd) CHk)))) (Ly Cdk))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (.step 34 (.step 27 (.step 35 (.step 28 (.step 36 (.sum 16 11 0x3048d046504410422040203e0838201c400ec00c0802) (.step 29 (.sum 14 6 0x812104420ea00c8028804) (.step 26 (.sum 17 13 0xb0488022081090080183a101a080986038101610082003a00182004) (.sum 17 14 0x16091004410212010030742036101a080986038101610082003a00182004)))) (.step 29 (.step 26 (.step 37 (.step 38 (.sum 17 11 0x30132808cd044102128100807c083a200e2003b00182802) (.sum 17 11 0x40132a08cc044102104098303c501c040b2003b00181004)) (.sum 17 11 0x1012a808cd044102110100807c083a40076003030081002)) (.step 37 (.step 25 (.step 36 (.sum 16 10 0x3048d04650441042403e0832201c400ec00c0802) (.sum 14 6 0x812104420ea00c8028804)) (.step 30 (.step 38 (.sum 18 12 0x60131f0464c110304258100203e020f0601c3003a400c040183802) (.sum 17 11 0x40132a08cc044102104098303c501c040b2003b00181004)) (.step 36 (.sum 16 12 0x3048d046504410422040203e083c0838201c400ec00c0802) (.sum 14 6 0x812104420ea00c8028804)))) (.sum 17 11 0x1012a808cd044102110100807c083a40076003030081002))) (.step 37 (.step 38 (.sum 17 12 0x8026541198088204280200409870380816400760030300c1002) (.sum 17 11 0x40132a08cc044102104098303c501c040b2003b00181004)) (.sum 19 13 0x1304aae08cc011040211c0400807c0c09808100381e0102c8003b000607002)))) (.step 26 (.step 28 (.step 37 (.step 39 (.step 40 (.step 30 (.step 25 (.step 20 (.step 41 (.sum 16 12 0xc0521042404010322028081e281c20181010400e10082806) (.sum 15 12 0x80a581410231042808020f0c1c202840388061408400e)) (.sum 14 7 0x2050411883c20e10284090810)) (.sum 17 12 0x90281011840844040201f0e0e05064401c280916041001c1002)) (.step 25 (.step 20 (.step 42 (.sum 15 11 0x141510280842408020e0819381c40208038c041802) (.step 43 (.sum 15 10 0x102b2050408c410901f30284038c060408400e) (.sum 14 7 0x20568152050412904680f8810))) (.sum 14 6 0x814104620f10284090810)) (.sum 17 12 0x90281011840844040201f0e0e05064401c280916041001c1002))) (.sum 16 11 0xc050304e504410422040203e0838201c400e10080802)) (.sum 16 11 0x704e90467044104240400834201c3010400e10040802)) (.step 40 (.step 25 (.step 30 (.step 20 (.sum 15 11 0x101410252046208500f84192828503060420070802) (.sum 14 7 0x2050411883c20e10284090810)) (.step 20 (.sum 15 12 0x80a081290231042408080f841c2828503060420070802) (.sum 14 6 0x814104620f10284090810))) (.sum 17 12 0x902810128808c20422020100f870702832280916041001c1002)) (.sum 17 11 0x6014080944046682208108c080203e041a2003830081002))) (.step 40 (.step 25 (.step 30 (.step 37 (.step 42 (.sum 16 12 0x905408422040083810322024481c10161810200e08081802) (.step 44 (.step 45 (.sum 15 9 0x705ac0b1a118c2108268039206140b600e) (.step 20 (.sum 14 9 0x105a8160846210a828409881c606200e) (.sum 16 13 0x805a8050a0462042803e703c50328028381e381c8018800e2806))) (.step 20 (.step 43 (.sum 15 10 0x102b2050408c410901f30284038c060408400e) (.sum 14 7 0x2056815104a814104680f8810)) (.sum 15 11 0x816182a4050908c210a01f103c5050207940c200e)))) (.step 20 (.sum 15 11 0x812a0282046208500f84192828503060420070802) (.sum 17 12 0x4c2540141d08c4042801f0c0f10050181e400c0e0502020c80e))) (.step 20 (.step 37 (.step 42 (.sum 16 12 0x905408422040083810322024481c10161810200e08081802) (.step 43 (.sum 15 10 0x102b2050408c410901f30284038c060408400e) (.sum 14 7 0x2056815104a814104680f8810))) (.sum 15 11 0x812a0282046208500f84192828503060420070802)) (.sum 14 6 0x814104620f10284090810))) (.step 43 (.step 46 (.step 47 (.sum 16 13 0x405e4050704620442042803e08382832301c201810165012800e) (.sum 17 10 0x240bc8056482308108204c481e280e18060702c800e)) (.sum 18 14 0x48170405690143b0462810a403e1a0e090341a0c8701c68060d0163404a800e)) (.sum 16 13 0x6056a05080461042a03e1038103230241018201620122810400e))) (.sum 18 13 0x3005038119b04410108a040180f810380a0d04024180702016400381804))) (.step 25 (.step 37 (.step 39 (.step 28 (.step 40 (.sum 17 12 0x9028101184084803e141c0a0d07064401c280916041001c1002) (.sum 16 10 0xc050304e50441042403e0832201c400e10080802)) (.step 40 (.step 43 (.step 47 (.sum 16 14 0x605e805030462042803e403460321026081e401c08168012800e1006) (.sum 17 10 0x240bc8056482308108204c481e280e18060702c800e)) (.sum 16 14 0xa056e050104ab0461042e03e1838183418326024301630123810400e)) (.sum 19 13 0x480501e09c801103021020402c07c020e00c19020241603804058c00702002))) (.sum 16 12 0x704e904670441042404008360834201c3010400e10040802)) (.step 28 (.step 40 (.sum 17 12 0x902810128808c20424020120e050681832280916041001c1002) (.sum 17 12 0xc02810128808cd044102118100407c0836041a2003830081002)) (.step 40 (.sum 17 13 0x100504c251a1188085003e081c100d08064181e1c0a200482020c80e) (.sum 18 13 0x3005020128a0466c110404228100603e040e028360a0d1000e060102000)))) (.step 28 (.step 37 (.step 39 (.step 40 (.sum 17 12 0x90281011840844040201f0e0e05064401c280916041001c1002) (.sum 16 11 0xc050304e504410422040203e0838201c400e10080802)) (.sum 16 12 0x704e904670441042404008360834201c3010400e10040802)) (.step 40 (.sum 17 12 0x902810128808c20422020100f870702832280916041001c1002) (.sum 17 12 0xc02810128808cd044102118100407c0836041a2003830081002))) (.step 40 (.step 43 (.step 47 (.sum 16 13 0x405e4050704620442042803e08382832301c201810165012800e) (.sum 17 10 0x240bc8056482308108204c481e280e18060702c800e)) (.sum 16 13 0x6056a05080461042a03e1038103230241018201620122810400e)) (.sum 18 14 0xc0140e0466c110404228100603e040e028360a0d04024180702016400381804)))))) (.step 35 (.step 25 (.step 29 (.step 37 (.step 30 (.step 36 (.sum 16 10 0x3048d04650441042403e0832201c400ec00c0802) (.sum 14 6 0x812104420ea00c8028804)) (.step 36 (.sum 16 10 0x3048d04650441042403e0832201c400ec00c0802) (.sum 14 6 0x812104420ea00c8028804))) (.sum 17 11 0x1012a808cd044102110100807c083a40076003030081002)) (.step 37 (.step 36 (.sum 16 10 0x3048d04650441042403e0832201c400ec00c0802) (.step 26 (.sum 17 13 0xb0488022081090080183a101a080986038101610082003a00182004) (.step 38 (.sum 18 14 0xe0130f048601104042b0100183a0c0d020261c070101618049000e600308002) (.sum 17 12 0xc0262c122408830420c1306088303c781c2c0830039c0181804)))) (.sum 19 13 0x1304aae08cc011040211c0400807c0c09808100381e0102c8003b000607002))) (.step 37 (.step 30 (.step 36 (.sum 16 11 0x3048d04650441042403e08360832201c400ec00c0802) (.step 29 (.sum 14 6 0x812104420ea00c8028804) (.sum 14 7 0x2048411083c20ea00c8028804))) (.step 36 (.sum 16 11 0x3048d04650441042403e08360832201c400ec00c0802) (.step 29 (.sum 14 6 0x812104420ea00c8028804) (.step 26 (.sum 17 13 0xb0488022081090080183a101a080986038101610082003a00182004) (.step 38 (.sum 18 14 0xe0130f048601104042b0100183a0c0d020261c070101618049000e600308002) (.sum 18 11 0x3004c4c122404418108183c0c078f01c2c041800e700306004)))))) (.sum 19 13 0x1304aae08cc011040211c0400807c0c09808100381e0102c8003b000607002))) (.step 29 (.step 25 (.step 37 (.step 39 (.step 28 (.step 40 (.step 30 (.step 20 (.step 41 (.sum 16 12 0xc0521042404010322028081e281c20181010400e10082806) (.sum 15 13 0x4052c0a08118821403e107820e0819202840388061408400e)) (.sum 14 7 0x2050411883c20e10284090810)) (.step 42 (.sum 15 11 0x141510280842408020e0819381c40208038c041802) (.step 20 (.step 26 (.step 43 (.sum 15 10 0x102b2050408c410901f30284038c060408400e) (.sum 14 7 0x20568152050412904680f8810)) (.sum 16 12 0x2054a05030461042403e183818341832101c30122810400e)) (.sum 14 6 0x814104620f10284090810)))) (.sum 16 11 0xc050304e504410422040203e0838201c400e10080802)) (.step 40 (.step 42 (.sum 16 12 0x905408422040083810322024481c10161810200e08081802) (.step 26 (.step 20 (.step 30 (.step 43 (.sum 15 10 0x102b2050408c410901f30284038c060408400e) (.sum 14 7 0x20568152050412904680f8810)) (.step 43 (.sum 15 10 0x102b2050408c410901f30284038c060408400e) (.sum 14 7 0x20568152050412904680f8810))) (.step 30 (.step 48 (.step 49 (.sum 13 3 0x41890c083e) (.sum 17 12 0x8031101184084503c2819100a0903c781c300c04059001c2806)) (.sum 16 13 0x80609054e050184af8461842603e403c083280288018600e0802)) (.sum 14 6 0x814104620f10284090810))) (.step 30 (.step 48 (.step 49 (.sum 13 3 0x41890c083e) (.sum 17 12 0x80310810860782034381912078f0382018080b10049001c2806)) (.sum 16 12 0x80609054e050184a78461842603e403448328012600e0802)) (.sum 16 13 0x2054a05030461042403e183c183818341832101c30122810400e)))) (.sum 19 13 0x480501e09c801103021020402c07c020e00c19020241603804058c00702002))) (.sum 14 5 0x204e811904420e8804)) (.step 28 (.step 40 (.step 30 (.step 20 (.sum 15 11 0x101410252046208500f84192828503060420070802) (.sum 14 7 0x2050411883c20e10284090810)) (.step 20 (.sum 15 11 0x101410252046208500f84192828503060420070802) (.sum 14 6 0x814104620f10284090810))) (.sum 17 11 0x60140809440466822081088080403e041d2003830081002)) (.step 40 (.step 20 (.sum 15 11 0x101410252046208500f84192828503060420070802) (.step 30 (.sum 17 12 0x802826129d08c4042801f0c0f10050181e400c0e0502020c80e) (.sum 14 6 0x814104620f10284090810))) (.sum 18 11 0x3005020128a0466c1104042400f8283a040e1000e060102000)))) (.step 37 (.step 39 (.step 28 (.step 40 (.sum 17 12 0x90281011840844040201f0e0e05064401c280916041001c1002) (.sum 16 11 0xc050304e504410422040203e0838201c400e10080802)) (.step 26 (.step 40 (.step 43 (.step 47 (.sum 16 14 0x605e805030462042803e203660321026081e401c08168012800e1006) (.sum 17 10 0x240bc8056482308108204c481e280e18060702c800e)) (.sum 16 13 0xa056e050104ab0461042e03e183818326024301630123810400e)) (.sum 19 14 0x240280f04e400881810810201603e01070060d80c19020241603804058c00702002)) (.step 40 (.step 30 (.step 20 (.step 43 (.sum 17 13 0x1005640282c118c084803e041e060ca2050101e680e440606025800e) (.sum 16 13 0xa056e050104ab0461042e03e183818326024301630123810400e)) (.step 43 (.step 47 (.sum 16 13 0x805e805020462042803e103c30367032081e481c8012800e1806) (.sum 17 10 0x240bc8056482308108204c481e280e18060702c800e)) (.sum 14 9 0x2056814084a811a03e20a18242058810))) (.sum 17 13 0x12050382308109007c283c181c0c0c84048301c080b180489020800e)) (.sum 19 14 0x240280f04e400881810810201603e01070060d80c19020241603804058c00702002)))) (.sum 14 5 0x204e811904420e8804)) (.step 28 (.step 40 (.sum 17 12 0x902810128808c20422020100f870702832280916041001c1002) (.sum 17 11 0x60140809440466822081088080403e041d2003830081002)) (.step 26 (.step 40 (.sum 17 12 0x802826128d08c4042801f040e08064181e1c0a200482020c80e) (.sum 18 11 0x3005020128a0466c1104042400f8283a040e1000e060102000)) (.step 30 (.step 40 (.sum 17 12 0x802826128d08c4042801f040e08064181e1c0a200482020c80e) (.sum 18 11 0x3005020128a0466c1104042400f8283a040e1000e060102000)) (.step 40 (.sum 17 13 0x1205020251011840844040201f0e0f070702832280916041001c1002) (.sum 18 11 0x3005020128a0466c1104042400f8283a040e1000e060102000))))))) (.step 26 (.step 25 (.step 40 (.step 30 (.step 37 (.step 42 (.sum 16 12 0x90540842203e083a18322024481c10161810200e08081802) (.step 44 (.step 20 (.sum 14 9 0x20584150846210a828409881c606200e) (.step 45 (.sum 15 9 0x705ac0b1a118c2108268039206140b600e) (.sum 16 13 0x805a8050a0462042803e703c50328028381e381c8018800e2806))) (.step 28 (.step 20 (.step 43 (.sum 15 10 0x102b2050408c410901f30284038c060408400e) (.sum 14 7 0x2056815104a814104680f8810)) (.sum 14 7 0x2050411883c20e10284090810)) (.step 20 (.step 43 (.sum 15 10 0x102b2050408c410901f30284038c060408400e) (.sum 14 7 0x2056815104a814104680f8810)) (.sum 15 11 0x816182a4050908c210a01f103c5050207940c200e))))) (.step 20 (.sum 15 11 0x812a0282046208500f84192828503060420070802) (.sum 17 12 0x4c2540141d08c4042801f0c0f10050181e400c0e0502020c80e))) (.step 37 (.step 42 (.sum 16 12 0x90540842203e083a18322024481c10161810200e08081802) (.step 20 (.step 43 (.sum 15 10 0x102b2050408c410901f30284038c060408400e) (.sum 14 7 0x2056815104a814104680f8810)) (.sum 14 6 0x814104620f10284090810))) (.step 20 (.sum 15 11 0x812a0282046208500f84192828503060420070802) (.sum 14 6 0x814104620f10284090810)))) (.sum 18 13 0x3005038119b044101086040280f8103a060d04024180702016400381804)) (.step 28 (.step 40 (.sum 17 13 0x12050382308109007c083a181c0c0c84048301c080b180489020800e) (.sum 18 13 0x3005038119b044101086040280f8103a060d04024180702016400381804)) (.step 40 (.step 43 (.step 47 (.sum 16 14 0x605e805030462042803e203660321026081e401c08168012800e1006) (.sum 17 10 0x240bc8056482308108204c481e280e18060702c800e)) (.sum 16 13 0x6056a05080461042a03e1038103230241018201620122810400e)) (.sum 18 13 0x3005038119b044101086040280f8103a060d04024180702016400381804)))) (.step 40 (.step 28 (.sum 16 13 0xe050704620428040083a40382034301c2018101640123810800e) (.step 25 (.step 43 (.step 47 (.sum 16 14 0x605e805030462042803e403460321026081e401c08168012800e1006) (.sum 17 10 0x240bc8056482308108204c481e280e18060702c800e)) (.sum 16 14 0x6056a05080461042a03e10381034103230241018201620122810400e)) (.step 43 (.step 47 (.sum 16 14 0x605e805030462042803e203660321026081e401c08168012800e1006) (.sum 17 10 0x240bc8056482308108204c481e280e18060702c800e)) (.sum 16 13 0x6056a05080461042a03e1038103230241018201620122810400e)))) (.sum 17 11 0x48140e08cc0441021200f810742024180e040583020800e)))))) (.step 28 (.step 25 (.step 50 (.step 29 (.step 30 (.step 51 (.step 46 (.step 45 (.sum 15 8 0x80b481708321044107440c900e2008) (.step 20 (.step 26 (.step 37 (.step 52 (.step 53 (.step 54 (.sum 17 12 0x8036201a8e0c84042081e060e230506026400e2e062001c200c) (.step 55 (.sum 17 12 0x8037201b280d4306408220810810706028200f20070c030800e) (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xb026101b8a0d8186808220210810701828140f0e0703030380e)))) (.sum 17 13 0x1206a18340811020844040141e160e920643028100e0c060e01c5006)) (.step 38 (.sum 15 12 0x809961a282d1842808100f881a582810396060407400a) (.sum 18 12 0x801306068241904042040f00838320a0201e28070c81828038200a))) (.step 35 (.step 52 (.step 53 (.step 38 (.sum 13 3 0x41310d483e) (.sum 16 11 0x804c284a2064104238280826081e3018400e100c100a)) (.sum 17 13 0x1206a1823081284088104220200a0f0b074903218140c060801c5006)) (.sum 16 13 0xc0687046604a105c60643042a040203e083c98289818200a1006)) (.sum 16 12 0x4046404a205c306420426040203e083468286818800e200a))) (.sum 15 8 0x80cc41918220838206840c900e6008)) (.step 52 (.step 53 (.step 26 (.step 54 (.sum 18 12 0x301b0606a381903042260f05838340a0601c34060c00e4c032300a) (.step 38 (.sum 13 3 0x41310d483e) (.sum 15 6 0x2026206c1050209040f081c))) (.sum 15 9 0x606880cc41918220838206840c900e600e)) (.sum 14 7 0x206a20f083a40c88282090806)) (.sum 17 12 0x6034341906084c040381e0e0e19050601c640c1403260141806)))) (.sum 15 8 0x80b8c190822103c107480c90042006)) (.step 37 (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 52 (.step 54 (.sum 17 13 0x1006c3832101086078083a20193e0b0804c801c5c0c4003840182006) (.step 43 (.step 38 (.sum 18 13 0x2404c0c11820440410960400a0f0103a120c8302c080703018100385006) (.sum 18 13 0x3804c301b0706410108083a040c8b82c16078d81c2e061000e080300806)) (.sum 16 9 0x80562046706410448040103c083a20322006))) (.sum 17 12 0x80342811920c840428020040f01070c82c400e3206040142006)) (.step 20 (.sum 14 4 0x811904420b0828) (.sum 15 7 0x181188323044207820e10162028)))) (.sum 14 5 0x18462129066204a00a)) (.step 20 (.step 35 (.step 52 (.step 38 (.sum 18 13 0x2404c0c118204a08110104258100283c040e848320c0a03018100385006) (.sum 16 11 0x804c284a2064104238280826081e3018400e100c100a)) (.sum 17 12 0x803428119009490642021401002078083864143206040142006)) (.sum 17 13 0x60464025241908084e040101f040f01064c828640c4003840142006)) (.step 52 (.step 53 (.step 26 (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xc0261e129a0c83042381e0e0e19050181e640c3003a2019f00a)) (.sum 16 7 0x106430440838103410322012800a)) (.sum 14 7 0x206a20f083a40c88282090806)) (.sum 17 13 0xc0683025341906084c03e381e020e06064c828640c1403260141806))))) (.step 51 (.step 46 (.step 45 (.sum 15 8 0x80b481708321044107440c900e2008) (.step 20 (.step 37 (.step 26 (.step 38 (.sum 19 13 0x5404c0c0b40811020213a0400b0781a0e83c190c0280a0383006080070b006) (.sum 16 11 0x804c2064104238280826081e281c3018400e100c100a)) (.sum 15 8 0x80cc41918220838206840c900e6008)) (.step 35 (.step 52 (.step 53 (.step 26 (.step 38 (.sum 13 3 0x41310d483e) (.sum 16 11 0x804c284a2064104238280826081e3018400e100c100a)) (.sum 15 8 0xc08c812a0331064608820e081a1032)) (.sum 17 13 0x1206a1823081284088104220200a0f10074903218140c060801c5006)) (.sum 16 12 0x80684046404a205c306420424040403e083a68286818200a)) (.sum 16 12 0x4046404a205c306420424040403e083a68286818800e200a))) (.step 52 (.step 53 (.step 26 (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xc026341906084703c1c1d320a0303c781c640c3003a2019f00a)) (.sum 15 9 0x606880cc41918220838206840c900e600e)) (.sum 14 7 0x206a20f103a40c88282090806)) (.sum 17 12 0x6034341906084c040381e0e0e99050601c640c1403260141806)))) (.sum 15 8 0x80b8c190822103c307480c90042006)) (.step 20 (.step 37 (.step 35 (.step 52 (.step 53 (.step 26 (.step 54 (.sum 17 12 0x8036201a8e0c84042081e020e230506026400e2e062001c200c) (.step 38 (.sum 13 3 0x41310d483e) (.sum 18 12 0x80130806c101a83064041102042020e0602810078801c18060800e))) (.sum 16 7 0x106430440838103410322012800a)) (.sum 17 13 0x1206a18230811020844040141e200e920643028100e0c060801c5006)) (.sum 17 12 0x80342811920c840428020040f01074c828400e3206040142006)) (.sum 14 5 0x18462129066204a00a)) (.step 35 (.step 52 (.step 53 (.step 26 (.step 38 (.sum 13 3 0x41310d483e) (.sum 16 11 0x804c284a2064104238280826081e3018400e100c100a)) (.sum 16 7 0x106430440838103410322012800a)) (.sum 17 13 0x1206a1823081284088104220200a0f10074903218140c060801c5006)) (.sum 17 12 0x803428119009490642021401002078083a64143206040142006)) (.sum 17 12 0x30232012920c840428020040f01074c828640c4003840142006))) (.step 52 (.step 53 (.step 26 (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xc026341906084703c1c1d320a0303c781c640c3003a2019f00a)) (.sum 16 7 0x106430440838103410322012800a)) (.sum 14 7 0x206a20f103a40c88282090806)) (.sum 17 12 0x6034341906084c040381e0e0e99050601c640c1403260141806))))) (.step 20 (.step 37 (.step 35 (.step 52 (.step 56 (.sum 16 12 0x80703046204410424040103858282826201c3018400e2806) (.step 54 (.sum 16 12 0x406c2070304620441042183a103280285026201c3018400e) (.step 38 (.sum 15 5 0x404c40d881c2020083a) (.sum 17 12 0xb026241b0308c10440421040e810701828140f0e0703030200e)))) (.sum 15 10 0x2034304640c8410a0203828104c807180c0806)) (.step 51 (.step 39 (.step 30 (.step 46 (.step 45 (.sum 15 9 0x405a40b84190822083c107440c900e2008) (.step 26 (.step 38 (.sum 17 13 0x1404c382d1a11850850040201f040f11050181c440c2803880142006) (.sum 17 12 0x802604138408c40641021020f010706028080f14070c030800e)) (.sum 15 8 0x80cc41918220838206840c900e6008))) (.sum 15 8 0x80b8c190822183c107480c90042006)) (.step 46 (.step 45 (.sum 14 7 0x205a417104e41108324072008) (.step 26 (.step 38 (.sum 17 13 0x1404c382d1a11850854040081e040d11050181c440c2803880142006) (.sum 17 11 0x40130209c204620320810810786028080f14070c030800e)) (.sum 15 8 0x80cc41918220838206840c900e6008))) (.sum 15 7 0x81718272044107840ca0041006))) (.step 26 (.step 46 (.step 43 (.sum 15 12 0x40ac413982310642084810041a38284038e062007200a) (.sum 13 4 0x82b21710c9040)) (.sum 15 10 0x102e304ec08c412841d10342048406080b400a)) (.sum 17 14 0x2a09d4066a032081090080083a401a180c84048d01c080b18049001c2008))) (.sum 14 5 0x1066611884a204a00a))) (.step 35 (.step 52 (.step 56 (.sum 16 12 0x80703046204a2044104240401038582828263018400e2806) (.step 38 (.sum 16 13 0x804c60703046204a204410428040283a1032802850263018400e) (.sum 18 12 0x80130a04a1c1904042040e808383e0a0402608078b81840038200c))) (.sum 15 10 0x203430464094819082140407050209980c0806)) (.step 26 (.step 30 (.sum 17 13 0x60464025241908084e040101f040f01064c828640c4003840142006) (.sum 16 13 0x5046604a60643042c040083c083498289818c00e200a10060802)) (.sum 17 12 0x30231812960c83042601f040e0d068803268093003a00141802)))) (.step 26 (.step 30 (.step 52 (.step 53 (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xc026341906084703c1c1c320a0303c781c640c3003a2019f00a)) (.sum 14 7 0x206a40f083a40c88282090806)) (.sum 17 13 0xc06868320c109807c703c041c0c0c99050601c640c1403260141806)) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 52 (.step 56 (.sum 14 5 0x207020f08282090806) (.step 38 (.sum 16 13 0x804c60703046204410428040283a1032802c5026201c3018400e) (.sum 18 12 0x80130706410108103a020e0f82c10098201e28070b81840038200c))) (.sum 15 10 0x2034304640c8410a020382c104c807180c0806)) (.step 24 (.sum 18 13 0x2704610190204220100383c040d080301c0b07028100702810380301002) (.step 24 (.step 52 (.step 45 (.sum 16 9 0xa05a40463044183a18324030202610161802) (.step 43 (.sum 17 13 0x4056f82308190408440401c1e040d08060702c38140a041001ce00c) (.sum 14 11 0x2056816a0464191044810083c20d102c40a101a))) (.sum 18 13 0x80689c11840640810880400e0f01034100c0702c1c0a02810380301002)) (.step 24 (.step 46 (.step 52 (.step 45 (.sum 15 8 0xc0b441710231044107420c9018201c) (.step 43 (.step 37 (.step 57 (.sum 15 9 0x20721094416a0232044107820d0c161828) (.sum 17 13 0x120726423041905084a0402c1e080c8b0585828080f18070f020a00e)) (.sum 17 13 0x404a202b7c11840c8204220200e0f02068702c38140a041001ce00c)) (.sum 13 4 0x82b21710c9040))) (.sum 18 13 0x806808172704610190204220100383c040d0702c1c0a0401c0a040e00c)) (.sum 15 9 0x105c808c811041e0834206060b0c14081a)) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 14 5 0x83c80c202c40a0820) (.sum 14 7 0x2046411083a20cb0302009000)))))))) (.step 37 (.step 51 (.step 46 (.step 43 (.sum 16 13 0x4056b046206420424040383c10347028401c70182810800ee00a) (.sum 13 4 0x82b21710c9040)) (.sum 14 10 0x417084ac11883c20d18288090818205a00a)) (.sum 14 5 0x10662129846204a00a)) (.sum 16 13 0x404aa046406420428040283c20346028601810140810700ea00a)))) (.sum 16 7 0x106430440838103410322012800a)))) (.step 58 (.step 30 (.step 26 (.step 37 (.step 51 (.step 43 (.step 20 (.step 35 (.step 29 (.step 45 (.sum 18 13 0x1205a801588042040e82032620a0182602079981c5c062000e100301006) (.sum 14 6 0x816884a8190828209881e)) (.sum 14 7 0x2046419104440e883880a2026)) (.sum 17 12 0x302340158e0c84042081e020e19050201e500e32062001c200a)) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.step 45 (.sum 18 13 0x1205a801588042040e82032620b0182602079981c5c062000e100301006) (.sum 14 6 0x816884a819082c209881e)) (.sum 14 7 0x2046419104440e883880b2026)) (.sum 18 12 0xac118805608108483c0a0e0802c200a0101e14070081020039600c))) (.sum 18 12 0xb411a005620109203c240e2002812079401c8406008168003a400a))) (.step 42 (.sum 15 9 0x705440e82108c19481c302080394041802) (.step 20 (.step 38 (.sum 13 3 0x41310e8864) (.sum 15 7 0x1013102a2056109420a0413081e)) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.step 47 (.step 45 (.sum 14 10 0x816905e811904420e903220b08264070806) (.sum 14 6 0x816884a819082c209881e)) (.sum 15 10 0x382f204680a8411041d10324058809900f1002)) (.sum 14 7 0x2046419104440e883880b2026)) (.step 24 (.sum 18 12 0xcc118807408108483c0a0e08030200b0802804078501c02041600c) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.sum 16 8 0xc0466044203c10381030402c4028081e) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 14 6 0x20f083880c202c40a0820) (.sum 13 3 0x4151094830)))))))) (.sum 15 10 0x20232054109480f081c38285048207880c400a))))) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.step 47 (.step 45 (.sum 14 10 0x816905e811904420e903220b08264070806) (.sum 14 6 0x816884a819082c209881e)) (.sum 14 10 0xc17a046411083a40c902c409901e4071002)) (.sum 14 7 0x2046419104440e883880b2026)) (.step 24 (.step 20 (.sum 14 4 0x811904420b0828) (.sum 18 12 0xcc118807408108483c0a0e08030200b0802804078501c02041600c)) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.step 20 (.sum 14 4 0x811904420b0828) (.sum 16 8 0xc0466044203c10381030402c4028081e)) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 14 5 0x106420e283080b1020) (.sum 14 7 0x1046411083240c08108028802)))))))) (.sum 14 5 0x1846419884a204a00a))) (.step 20 (.step 45 (.sum 15 10 0x202d404a80e841084192828503020420070802) (.step 35 (.step 29 (.step 52 (.step 36 (.sum 14 5 0x204881190644110838) (.sum 14 8 0x812084a40e903240a10262078806)) (.sum 15 10 0x20343046509501d103210427050209840f3018)) (.sum 14 7 0x2046419104440e883880a2026)) (.sum 16 10 0x2046805a7064103c08380828201e201a0818200a))) (.step 29 (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 52 (.step 36 (.sum 14 5 0x204881190644110838) (.sum 14 8 0x812084a40e903240b10262078806)) (.sum 15 10 0x20343046509501d103210427058209840f3018)) (.sum 16 10 0x8046084a4044183c08380832282c2828081e0802))) (.sum 18 12 0xae119484a801d08042480f09038800a0481e8006008147e03a400a)) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 7 0x2046419104440e883880b2026) (.sum 16 10 0x8046084a4044183c08380832282c2828081e0802))) (.sum 18 12 0xae119484a801d08042480f09038800a0481e8006008147e03a400a))))) (.step 37 (.step 51 (.sum 15 8 0x80ccc11041c1034206480730040804) (.step 35 (.step 24 (.sum 17 14 0x1808d00742021020f0907080344019400c0204c0820100f280720025000a) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.sum 17 8 0x3022040e0406820320818020788025000a) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 18 12 0x60e03834120c8603004098082004078101c1c049500cc40281002) (.sum 14 7 0x1046411083240c08108028802)))))) (.sum 14 5 0x1846419884a204a00a))) (.sum 18 13 0x404a101d0b04404108103c0a0e058341c0c8201e2c048400e800281802))) (.step 26 (.step 20 (.step 37 (.step 51 (.step 43 (.step 29 (.step 35 (.step 45 (.sum 18 13 0x1205a801588042040e82032620a0182602079981c5c062000e100301006) (.sum 14 6 0x816884a8190828209881e)) (.sum 17 12 0x302340158e0c84042081e020e99050201e500e32062001c200a)) (.step 35 (.sum 14 7 0x2046419104440e883880a2026) (.sum 15 10 0x823405640c84109c140826103ca07180c400e))) (.step 42 (.sum 15 9 0x705440e82108c19481c302080394041802) (.step 39 (.sum 14 5 0x204e419104420e2008) (.step 54 (.sum 13 6 0x20d905482b2129050826) (.step 35 (.step 29 (.step 45 (.sum 15 10 0x282d404660d8c1d1022103a4064207980e1006) (.sum 14 6 0x816884a8190828209881e)) (.sum 14 7 0x2046419104440e883880a2026)) (.step 29 (.sum 15 10 0x2023106c809c415083a103a2050207880c400a) (.sum 16 12 0x8046c06c904e40748040283a20342028101e101c2018800a))))))) (.step 35 (.step 29 (.step 47 (.step 45 (.sum 14 10 0x816905e811904420e903220a08264070806) (.sum 14 6 0x816884a8190828209881e)) (.sum 14 10 0xc17a046411083a40c9028409901e4071002)) (.sum 14 7 0x2046419104440e883880a2026)) (.sum 14 5 0x1846419884a204a00a))) (.step 45 (.sum 15 10 0x202d404a80e841084192828503020420070802) (.step 35 (.step 29 (.step 52 (.step 36 (.sum 14 5 0x204881190644110838) (.sum 14 8 0x812084a40e903240a10262078806)) (.sum 15 10 0x20343046509501d103210427050209840f3018)) (.sum 14 7 0x2046419104440e883880a2026)) (.sum 15 13 0x2846a0b4c1904212040107820d1014101e10348061007200a)))) (.step 37 (.step 51 (.step 47 (.step 46 (.step 43 (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.step 36 (.sum 14 5 0x204881190644110838) (.sum 15 11 0xc12082e103a106440b0413081e10382061006400a)) (.sum 14 7 0x2046419104440e883880b2026)) (.step 45 (.sum 15 9 0x705a508c815982e084230652070c08200e) (.step 52 (.step 57 (.sum 15 9 0x207220b501184252044107820d0c161828) (.sum 16 11 0x8072704640644044203230261820101e101c0810200a)) (.sum 18 12 0x201a2104620158406408108383c180b0602804078501c0e040a00c))))) (.sum 16 12 0x9046805640642042383c6028101e501c60183810800ee00a)) (.step 35 (.step 45 (.sum 14 8 0x8169046417104420c901c204200a) (.sum 17 12 0x702d28158c0948040101f060f040682028080f080610019000a)) (.step 54 (.sum 15 11 0x181b0823605620b841288220832404c4058408200a) (.sum 14 10 0x81b2046417a04020f083480a1824206200a)))) (.step 29 (.step 35 (.sum 15 8 0x408d017182f1044207860e90192006) (.sum 14 8 0x811905e40f083a80a1824206200a)) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 8 0x811905c411083a20c982c6098806) (.step 24 (.sum 18 12 0x9c118205c201d020420e0f01034200c0702c1c0a0401c0a040e00c) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.sum 14 4 0x817084a40c0806) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 14 5 0x83c80c202c40a0820) (.sum 15 9 0x40462094c110c1d1832a060809880b1802)))))))) (.sum 14 10 0xc11905c212883c20d18288090818205a00a)))) (.step 46 (.sum 15 10 0x102e405e408820f0819101e203860430051008) (.step 35 (.step 24 (.sum 17 12 0x38234017900e82042301c200c0204c0820080f140717021600a) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.sum 14 3 0x205e40c081e) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 15 11 0x101788191030204c208080f101c102040318051002) (.sum 14 7 0x1046411083240c08108028802)))))) (.sum 15 11 0x1011902e105e209420e081a10285048206080b200a)))) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.step 47 (.step 45 (.sum 14 10 0x816905e811904420e903220b08264070806) (.sum 14 6 0x816884a819082c209881e)) (.sum 14 10 0xc17a046411083a40c902c409901e4071002)) (.sum 14 7 0x2046419104440e883880b2026)) (.step 24 (.step 45 (.sum 17 11 0x816a408c40740821060f08060302c18140c0703020600c) (.sum 18 13 0x805a9c118204220100483c080d08030200b0802804078101c0a040e00c)) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.step 45 (.sum 14 7 0x205a811904440c082c20a081c) (.step 52 (.step 57 (.sum 15 9 0x207220b501184252044107820d0c161828) (.sum 16 11 0x8072704640644044203230261820101e101c0810200a)) (.sum 18 13 0x80682016a7046081088040120f02034200b0802804078101c0a040e00c))) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 14 5 0x83c80c202c40a0820) (.sum 14 7 0x1046411083240c08108028802)))))))) (.sum 14 5 0x1846419884a204a00a))) (.step 59 (.sum 16 12 0xc076784a607450443042383c5828181e58183810c00ee008) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.step 36 (.sum 14 5 0x204881190644110838) (.sum 14 8 0x812084a40e903240b10262078806)) (.sum 14 7 0x2046419104440e883880b2026)) (.step 52 (.step 45 (.sum 15 9 0x705a508d212903a0842306460410071802) (.step 43 (.sum 17 12 0x402b64118a094406410210e0f0c0586028080f0e041001ca00c) (.step 54 (.sum 15 7 0x101b202b405a10784098410201a) (.sum 16 11 0x606ce046084a207470444040103c1034482c4828081e)))) (.sum 19 13 0x18068de08c34128803a06042100802a0f0101a1402c280500407844082600c)))) (.sum 15 9 0x504640ec41d0832083c20504060408600a))))) (.step 37 (.step 51 (.sum 15 8 0x80ccc11041c1034206480730040804) (.step 35 (.step 24 (.sum 17 14 0x1808d00742021020f0807080344019400c0204c0820100f280720025000a) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.sum 17 8 0x3022040e0406820320818020788025000a) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 18 12 0x60e03834120c8603004098082004078101c1c049500cc40281002) (.sum 14 7 0x1046411083240c08108028802)))))) (.sum 14 5 0x1846419884a204a00a))) (.sum 18 13 0x404a101d0b04404108103c060e058341c0c8201e2c048400e800281802)))) (.step 38 (.sum 14 4 0x81310748100802) (.sum 14 3 0x204c41d0804)))) (.step 58 (.step 35 (.step 24 (.sum 16 13 0x704680742044204228384832803010260820101e501c9012c00a) (.step 24 (.sum 21 13 0x70460403a2081100408412838124190340c00204c008200480f020050920254c00a) (.step 24 (.sum 17 7 0x18110207020320818020788025000a) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 16 7 0x838103218302012600ce00a0804) (.step 52 (.step 42 (.step 41 (.sum 15 12 0x80a501d082110384064207940e4012801c40328050806) (.step 60 (.sum 16 11 0x2078205210540868504408381032081c08142012c00a) (.step 57 (.sum 17 13 0x8072803c081090080103810190e078f038181420091a0381018480a) (.sum 15 9 0x407280a821188214040103d2070c0a280e)))) (.sum 16 12 0x3054207450440842103820322030081e08144012180ee00a)) (.sum 14 11 0x2068611a074210883840c883040720128028804))))))) (.step 37 (.step 42 (.step 51 (.sum 15 7 0x101998220838206480730040804) (.sum 14 5 0x10662129846204a00a)) (.sum 18 11 0x4054041281046481103038180c810260607808163004b000a)) (.sum 17 13 0x504a1823201d0c0882042181c180c8204c181e040b30049001d800a))) (.step 38 (.sum 14 4 0x81310748100802) (.sum 14 3 0x204c41d0804)))) (.step 25 (.step 50 (.step 29 (.step 30 (.step 51 (.step 46 (.step 45 (.sum 15 8 0x80b481708321044107440c900e2008) (.step 20 (.step 26 (.step 37 (.step 35 (.step 52 (.step 53 (.step 54 (.sum 15 12 0x80d881a882310642088410841c6028604c807180c400e) (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xb026241b0308c10440421020e820701828140f0e0703030200e))) (.sum 17 13 0x1206a18230811020844040141e160e920643028100e0c060801c5006)) (.sum 16 13 0xc0687046105c60643042a040203e083c9828601c9818200a1006)) (.step 38 (.sum 17 13 0x1404c34231c16850850040201f040f11050181c440c2803880142006) (.sum 17 12 0xa02614118e0c83042101f020f13050101e380e26061801c200a))) (.step 35 (.step 52 (.step 53 (.step 38 (.sum 13 3 0x41310d483e) (.sum 18 12 0x80130a04a1c1904042020e810383e0a0402608078b81840038200c)) (.sum 17 13 0x1206a1823081284088104220200a0f0b074903218140c060801c5006)) (.sum 16 13 0xc0687046604a105c60643042a040203e083c98289818200a1006)) (.sum 16 12 0x4046404a205c306420426040203e083468286818800e200a))) (.sum 14 12 0x4169066419084280f883420c90284071018204a00e)) (.step 35 (.step 52 (.step 53 (.step 38 (.sum 13 3 0x41310d483e) (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 18 12 0x80130706410108083a040e0f82c10098201e28070b81840038200c) (.sum 18 13 0x2e046201902042200f8503c0c0c8802c200a0081e12070800e600301806)))) (.sum 14 7 0x206a20f083a40c88282090806)) (.sum 16 13 0x806880642042803e503c30328028081e481c8018200ca00a1806)) (.sum 16 13 0xa04680642042803e503c30328028081e481c8018800e800a1806)))) (.sum 15 8 0x80b8c190822103c107480c90042006)) (.step 37 (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 52 (.step 53 (.step 26 (.step 54 (.sum 15 12 0x80d881a882310642088410841c602c604c807180c400e) (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xb026241b0308c10440421020e82070182c140f0e0703030200e))) (.sum 15 9 0x1046408820e041a083220584098809400a)) (.sum 17 13 0x1206a18230811020844040141e160e92064302c100e0c060801c5006)) (.sum 17 13 0x100685023241908084e040101f040f01064c82c400e3206040142006)) (.step 20 (.sum 14 4 0x811904420b0828) (.sum 18 13 0x2e046201902042200f8503c0c0c8802c200a0081e12070800e600301806)))) (.sum 14 5 0x18462129066204a00a)) (.step 20 (.step 35 (.step 52 (.step 53 (.step 26 (.step 38 (.sum 13 3 0x41310d483e) (.sum 18 12 0x80130a04a1c1904042020e810383e0a0402608078b81840038200c)) (.sum 16 14 0x406a1046404a60642042803e283838343832502850267012800e400a)) (.sum 17 13 0x1206a1823081284088104220200a0f0b074903218140c060801c5006)) (.sum 17 13 0x1006850232012920c840427020080f82078083264143206040142006)) (.sum 17 13 0x60464025241908084e040101f040f01064c828640c4003840142006)) (.step 61 (.step 26 (.step 38 (.sum 15 5 0x404c40f4810041c0834) (.sum 15 11 0x1013383d304a20c82108c14201e30308038406080a)) (.sum 14 13 0x307a612a064210a03e20e103440c881e804a00e203280a)) (.sum 14 6 0x81e903c40c88282090806))))) (.step 37 (.step 20 (.step 51 (.step 46 (.step 45 (.sum 15 8 0x80b481708321044107440c900e2008) (.step 26 (.step 35 (.step 52 (.step 53 (.step 54 (.sum 17 12 0x8036201a8e0c840420c1e020e230506026400e2e062001c200c) (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xb026241b0308c10440421020e820701828140f0e0703030200e))) (.sum 17 13 0x1206a18230811020844040141e200e920643028100e0c060801c5006)) (.sum 16 12 0x80684046205c306420426040203e08346828401c6818200a)) (.step 38 (.sum 18 13 0x2404c1e118905a0e10a0040080f0103a2e0a0281c2e060e00e100284006) (.sum 18 12 0x801306046241904042040f0083a320a0201e28070c81840038200a))) (.sum 15 9 0x406620c8c11041e0838206840c900e6008))) (.sum 15 8 0x80b8c190822103c307480c90042006)) (.step 35 (.step 52 (.step 53 (.step 26 (.step 54 (.sum 17 12 0x8036201a8e0c840420c1e020e230506026400e2e062001c200c) (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xb026241b0308c10440421020e820701828140f0e0703030200e))) (.sum 16 8 0x10643044083c0838103410322012800a)) (.sum 17 13 0x1206a18230811020844040141e200e920643028100e0c060801c5006)) (.sum 17 12 0x80342811920c840428020040f01074c828400e3206040142006)) (.sum 14 5 0x1846419884a204a00a))) (.step 52 (.step 53 (.step 26 (.step 54 (.sum 18 12 0x301b0606a381903042260f0403a340a0601c34060c00e4c032300a) (.step 38 (.sum 13 3 0x41310d483e) (.sum 15 6 0x2026206c1050209040f081c))) (.sum 16 8 0x10643044083c0838103410322012800a)) (.sum 14 7 0x206a20f103a40c88282090806)) (.sum 17 12 0x6034341906084c040381e0e0e99050601c640c1403260141806))) (.step 20 (.step 35 (.step 52 (.step 53 (.step 26 (.step 38 (.sum 13 3 0x41310d483e) (.sum 18 12 0x80130a04a1c1904042020e810383e0a0402608078b81840038200c)) (.sum 16 8 0x10643044083c0838103410322012800a)) (.sum 17 13 0x1206a1823081284088104220200a0f10074903218140c060801c5006)) (.sum 17 12 0x803428119009490642021401002078083a64143206040142006)) (.sum 17 12 0x30232012920c840428020040f01074c828640c4003840142006)) (.step 52 (.step 53 (.step 26 (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xc0261e129a0c83042381e0e0e99050181e640c3003a2019f00a)) (.sum 16 8 0x10643044083c0838103410322012800a)) (.sum 14 7 0x206a20f103a40c88282090806)) (.sum 17 12 0x603418129a0c8304260201c0f07074c828640c1403260141806))))) (.step 26 (.step 30 (.step 51 (.step 46 (.step 45 (.sum 15 9 0x405a40b84190822083c107440c900e2008) (.step 20 (.step 37 (.step 35 (.step 52 (.step 53 (.step 54 (.sum 15 12 0x80d881a882310642088410841c6028604c807180c400e) (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xb026241b0308c10440421020e810701828140f0e0703030200e))) (.sum 17 13 0x1206a18230811020844040401e160e920643028100e0c060801c5006)) (.sum 16 13 0xc0687046105c60643042a040203e083c9828601c9818200a1006)) (.step 38 (.sum 17 13 0x1404c34231c16850850040201f040f11050181c440c2803880142006) (.sum 17 12 0xa02614118e0c83042101f020f13050101e380e26061801c200a))) (.step 35 (.step 52 (.step 53 (.step 38 (.sum 13 3 0x41310d483e) (.sum 18 12 0x80130a04a1c1904042020e808383e0a0402608078b81840038200c)) (.sum 17 13 0x1206a182308128408810422020200f0b074903218140c060801c5006)) (.sum 16 13 0xc0687046604a105c60643042a040203e083c98289818200a1006)) (.sum 16 12 0x4046404a205c306420426040203e083468286818800e200a))) (.step 35 (.step 52 (.step 53 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 38 (.sum 13 3 0x41310d483e) (.sum 18 12 0x80130706410108083a020e0f82c10098201e28070b81840038200c)) (.sum 18 13 0x2e046201902042200f8503c0c0c8802c200a0081e12070800e600301806))) (.sum 14 7 0x206a40f083a40c88282090806)) (.sum 16 13 0x806880642042803e503c30328028081e481c8018200ca00a1806)) (.sum 16 13 0xa04680642042803e503c30328028081e481c8018800e800a1806)))) (.sum 15 8 0x80b8c190822183c107480c90042006)) (.step 37 (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 52 (.step 53 (.step 54 (.sum 15 12 0x80d881a882310642088410841c602c604c807180c400e) (.step 38 (.sum 13 3 0x41310d483e) (.sum 17 12 0xb026241b0308c10440421020e81070182c140f0e0703030200e))) (.sum 17 13 0x1206a18230811020844040401e160e92064302c100e0c060801c5006)) (.sum 17 13 0x100685023241908084e040101f040f01064c82c400e3206040142006)) (.step 20 (.sum 14 4 0x811904420b0828) (.sum 18 13 0x2e046201902042200f8503c0c0c8802c200a0081e12070800e600301806)))) (.sum 14 5 0x18462129066204a00a)) (.step 20 (.step 35 (.step 52 (.step 53 (.step 38 (.sum 13 3 0x41310d483e) (.sum 18 12 0x80130a04a1c1904042020e808383e0a0402608078b81840038200c)) (.sum 17 13 0x1206a182308128408810422020200f0b074903218140c060801c5006)) (.sum 17 13 0x1006850232012920c840427020080f82078083264143206040142006)) (.sum 17 13 0x60464025241908084e040101f040f01064c828640c4003840142006)) (.step 61 (.step 38 (.sum 15 4 0x809881e901f083a) (.sum 15 11 0x1013383d304a20c82108c14201e30308038406080a)) (.sum 14 6 0x81e903c40c88282090806))))) (.step 20 (.step 37 (.step 51 (.step 39 (.step 46 (.step 45 (.sum 14 7 0x205a417104e41108324072008) (.step 35 (.sum 16 12 0x6046904e40442042803e083c20326028401c6018800e1006) (.step 38 (.sum 17 13 0x1404c34231c16850854040081e040d11050181c440c2803880142006) (.sum 17 11 0x40130408c104e20320810810786028080f14070c030800e)))) (.sum 15 7 0x81718272044107840ca0041006)) (.step 35 (.step 52 (.step 56 (.sum 15 4 0x80e0413841e1006) (.step 54 (.sum 16 12 0x406c2070304620441042183a103280285026201c3018400e) (.step 38 (.sum 15 5 0x404c40d881c2020083a) (.sum 16 6 0x804c406c104e083a101e101c)))) (.sum 15 10 0x2034304640c8410a0203828104c807180c0806)) (.step 46 (.step 43 (.sum 15 12 0x40acc11882710642084810041a38284038e062007200a) (.sum 13 4 0x82b21710c9040)) (.sum 15 10 0x102e6046609c412841d10342048406080b400a)))) (.step 35 (.step 52 (.step 56 (.sum 17 12 0x90380c11840881042201f0a0f020643028100e0c060801c5006) (.step 54 (.sum 16 12 0x406c2070304620441042183a103280285026201c3018400e) (.step 38 (.sum 15 5 0x404c40d881c2020083a) (.sum 17 12 0xb026241b0308c10440421020e810701828140f0e0703030200e)))) (.sum 15 10 0x2034304640c8410a0203828104c807180c0806)) (.sum 14 5 0x1846419884a204a00a))) (.step 35 (.step 52 (.step 56 (.sum 17 12 0x90380c118409420440821100f85078103218140c060801c5006) (.step 38 (.sum 16 13 0x804c60703046204a204410428040283a1032802850263018400e) (.sum 18 12 0x80130a04a1c1904042020e808383e0a0402608078b81840038200c))) (.sum 15 10 0x203430464094819082140407050209980c0806)) (.sum 16 13 0x5046604a60643042c040083c083498289818c00e200a10060802))) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 52 (.step 56 (.sum 14 5 0x207020f08282090806) (.step 38 (.sum 16 13 0x804c60703046204410428040283a1032802c5026201c3018400e) (.sum 18 12 0x80130706410108083a020e0f82c10098201e28070b81840038200c))) (.sum 15 10 0x2034304640c8410a020382c104c807180c0806)) (.step 24 (.sum 18 13 0x2704610190204220100383c040d080301c0b07028100702810380301002) (.step 24 (.step 52 (.step 45 (.sum 16 9 0xa05a40463044183a18324030202610161802) (.step 43 (.sum 17 13 0x4056f82308190408440401c1e040d08060702c38140a041001ce00c) (.sum 14 11 0x2056816a0464191044810083c20d102c40a101a))) (.sum 18 13 0x80689c11840640810880400e0f01034100c0702c1c0a02810380301002)) (.step 24 (.step 46 (.step 52 (.step 45 (.sum 15 8 0xc0b441710231044107420c9018201c) (.step 43 (.step 37 (.step 57 (.sum 15 9 0x20721094416a0232044107820d0c161828) (.sum 17 13 0x120726423041905084a0402c1e080c8b0585828080f18070f020a00e)) (.sum 17 13 0x404a202b7c11840c8204220200e0f02068702c38140a041001ce00c)) (.sum 13 4 0x82b21710c9040))) (.sum 18 13 0x806808172704610190204220100383c040d0702c1c0a0401c0a040e00c)) (.sum 15 9 0x105c808c811041e0834206060b0c14081a)) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 14 5 0x83c80c202c40a0820) (.sum 14 7 0x2046411083a20cb0302009000)))))))) (.step 37 (.step 51 (.step 46 (.step 43 (.sum 16 13 0x4056b046206420424040383c10347028401c70182810800ee00a) (.sum 13 4 0x82b21710c9040)) (.sum 14 10 0x417084ac11883c20d18288090818205a00a)) (.sum 14 5 0x10662129846204a00a)) (.sum 16 13 0x404aa046406420428040283c20346028601810140810700ea00a))))) (.step 30 (.sum 16 13 0x80642042803e103c40347032081e481c8012800e200ca00a1806) (.sum 16 8 0x10643044083c0838103410322012800a)))) (.step 58 (.step 26 (.step 37 (.step 51 (.step 43 (.step 20 (.step 35 (.step 29 (.sum 14 7 0x2046419104420e903880a2026) (.sum 14 7 0x2046419104420e883880a2026)) (.sum 15 10 0x823405640c84109c140826103ca07180c400e)) (.step 30 (.step 39 (.step 47 (.step 55 (.step 35 (.sum 18 12 0xb8118806e40138806408108503c2c0c8481e22070800e600305806) (.sum 16 13 0xa046806e805e2042503c30328028081e481c8018800e800a1806)) (.step 62 (.step 35 (.sum 14 9 0x20464139064411083c40c881e2070806) (.step 46 (.step 63 (.step 44 (.sum 15 10 0x102c405c40dd4190822183c4064807900e2008) (.sum 14 8 0x816107e811a07c417a03e20f2028)) (.sum 14 10 0x41f905c419083c20c8828207881c206200a)) (.sum 16 11 0x905c207c206e205e2056104a1044103c183210163006))) (.sum 14 10 0x61f206e815b0644110838609881e2072008))) (.sum 14 8 0xc17904e4110838409881e2059008)) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.sum 14 7 0x2046419104420e903880b2026) (.sum 14 7 0x2046419104420e883880b2026)) (.step 21 (.sum 18 13 0x3604610138805608108703c140c8802c200a880280e078781c600302806) (.step 21 (.step 45 (.sum 15 10 0x182d404640ac2108416082850382050c07200c) (.step 52 (.step 64 (.sum 14 5 0x2080413882a207881c) (.sum 14 9 0x2080816a0464129064411083c40b1028)) (.sum 17 11 0x101a3608c40561032041086058382a1814020785038c00c))) (.sum 15 8 0xe08c813a022103c6054409840f0816))))) (.sum 18 12 0xb4119204e401584042240f1002812078a01c5406028164003a400a))) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.sum 14 7 0x2046419104420e903880b2026) (.sum 14 7 0x2046419104420e883880b2026)) (.step 45 (.sum 15 10 0x182d404640ac2108416082850382050c07200c) (.step 52 (.step 57 (.sum 15 9 0x207220b501184252044107820d0c161828) (.sum 16 11 0x8072704640644044203230261820101e101c0810200a)) (.sum 18 12 0x201a2104620158406408108383c180b0602804078501c0e040a00c))))) (.sum 16 12 0x9046805640642042383c6028101e501c60183810800ee00a)))) (.step 42 (.sum 18 12 0x9815080741419020420a0e0383228091201c140586010200383802) (.step 20 (.step 54 (.sum 13 6 0x20d905482b2129050826) (.step 29 (.step 39 (.sum 14 7 0x204e81b1064411203e20e2008) (.step 35 (.sum 14 7 0x2046419104420e903880a2026) (.sum 16 11 0x8046904e406c4074283a08382028101e101c2018800a))) (.step 39 (.sum 14 7 0x204e81b1064411203e20e2008) (.step 35 (.sum 14 7 0x2046419104420e883880a2026) (.sum 16 12 0x8046904ec06c40748040283a20342028101e101c2018800a))))) (.step 64 (.sum 16 10 0xc08080562044803e10383026281e101c18161008) (.step 30 (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.sum 14 7 0x2046419104420e903880b2026) (.sum 14 7 0x2046419104420e883880b2026)) (.step 24 (.sum 19 13 0x510461c100301d018210703c07064300c064160c8280c038900300c0300802) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.sum 16 10 0xc0464080084a6044203c10321030402c40280806) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 14 8 0x820103c40ca830a0b18282080806) (.sum 13 3 0x4151094830)))))))) (.step 54 (.sum 14 7 0x306c4119054c15904a4098816) (.sum 14 10 0x81b2046420107440f883c80a1824206200a))) (.step 35 (.step 24 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.sum 14 7 0x2046419104420e903880b2026) (.sum 14 7 0x2046419104420e883880b2026)) (.step 45 (.sum 17 11 0x816a408c40740821060f08060302c18140c0703020600c) (.sum 15 9 0x605a410101598254040107840d08161028)))) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.step 29 (.sum 14 7 0x2046419104420e903880b2026) (.sum 14 7 0x2046419104420e883880b2026)) (.step 45 (.sum 14 7 0x205a811904440c082c20a081c) (.sum 15 9 0x605a410101598254040107840d08161028)))) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 15 5 0x83010582061006400a) (.sum 14 5 0x83c80c202c40a0820))) (.sum 13 3 0x4151094830)))))) (.step 54 (.sum 14 7 0x306c4119054c15904a4098816) (.sum 15 11 0x181b2023208040e9010041e10348050c09080c400a)))))))) (.step 29 (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 7 0x2046419104420e903880b2026) (.step 24 (.step 65 (.step 30 (.step 55 (.sum 16 12 0x206e2082a046084208322030102c0820101c0812400c0802) (.step 36 (.step 27 (.step 47 (.step 20 (.sum 14 7 0x10488119064411083840a1026) (.sum 18 13 0x805ed81182042200f8503c0c0c88030200b0802802078481c600301806)) (.sum 16 10 0xc05e406e10464074204410383026281e101c1816)) (.step 47 (.step 20 (.sum 14 7 0x10488119064411083840a1026) (.sum 18 13 0x805ed81182042200f8503c0c0c88030200b0802802078481c600301806)) (.sum 16 10 0xc05e406e10464074204410383026281e101c1816))) (.sum 16 9 0xb048406e4074083c183a202c1020101e101c))) (.step 20 (.sum 14 4 0x811904420b0828) (.sum 17 12 0x20414411880e810420c1e100c060583028100e040481020600c))) (.sum 17 9 0x1408250330a128e0c8183a0c160a0984040281e)) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.step 20 (.sum 14 4 0x811904420b0828) (.step 47 (.step 30 (.step 54 (.step 52 (.step 66 (.sum 15 7 0x821082f6046608820f10162028) (.step 27 (.step 21 (.sum 12 2 0x86882a) (.step 21 (.sum 14 6 0x8212046419104420e202a) (.sum 15 8 0x808c811081e10322054207840e0806))) (.step 21 (.sum 12 2 0x86882a) (.step 21 (.sum 14 6 0x8212046419104420e202a) (.sum 15 8 0x808c811081e10322054207840e0806))))) (.sum 18 13 0x8068201b0405ed81182042240f09032180b060280e078781c600304806)) (.sum 15 8 0x40d8417b0233044407c20f10162028)) (.sum 15 7 0x417b0233044207820e90162028)) (.sum 14 3 0x205e40c081e))) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.step 30 (.step 20 (.sum 12 3 0x83082c828) (.sum 13 8 0x81e40ca06102c8142079038806)) (.sum 14 6 0x419083c20e283080b1020)) (.sum 14 7 0x2046411083a40ca0302011002)))))))) (.sum 14 5 0x1846419884a204a00a)) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 7 0x2046419104420e883880b2026) (.step 24 (.step 65 (.step 30 (.step 55 (.sum 16 12 0x206e2082a046084208322030102c0820101c0812400c0802) (.step 38 (.sum 13 3 0x41310e8864) (.sum 19 12 0x80098601b9b0230806404084340f09819080302103c52070c00609806))) (.step 20 (.sum 14 4 0x811904420b0828) (.sum 17 12 0x20414411880e810420c1e100c060583028100e040481020600c))) (.sum 18 14 0x5820a88462c198084a141901842181001834180c0602c08098402008079200c)) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.step 20 (.sum 14 4 0x811904420b0828) (.step 47 (.step 30 (.step 54 (.step 52 (.step 66 (.sum 15 7 0x821082f6046608820f10162028) (.step 27 (.step 21 (.sum 12 2 0x86882a) (.step 21 (.sum 14 6 0x8212046419104420e202a) (.sum 15 8 0x808c811081e10322054207840e0806))) (.step 21 (.sum 12 2 0x86882a) (.step 21 (.sum 14 6 0x8212046419104420e202a) (.sum 15 8 0x808c811081e10322054207840e0806))))) (.sum 18 13 0x8068201b0405ed81182042240f09032180b060280e078781c600304806)) (.sum 15 8 0x40d8417b0233044407c20f10162028)) (.step 45 (.sum 16 8 0x805a204610641044083a08384030201c) (.step 52 (.step 57 (.sum 15 9 0x207220b501184252044107820d0c161828) (.sum 17 10 0x200e500464032201101074403238130e080403c201c)) (.sum 18 13 0x80682016a7046081088040120f02034200b0802804078101c0a040e00c)))) (.sum 14 3 0x205e40c081e))) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.step 30 (.step 20 (.sum 12 3 0x83082c828) (.sum 13 8 0x81e40ca06102c8142079038806)) (.sum 14 6 0x419083c20e283080b1020)) (.sum 15 9 0x40462094c110c1d1832a060809880b1802)))))))) (.sum 14 5 0x1846419884a204a00a)))) (.step 20 (.step 45 (.sum 15 10 0x202d404a80e841084192828503020420070802) (.step 30 (.step 35 (.step 29 (.sum 14 7 0x2046419104420e903880a2026) (.sum 14 7 0x2046419104420e883880a2026)) (.sum 15 12 0x508d41698320842407c20f1014101e10348061007200a)) (.step 35 (.step 29 (.sum 14 7 0x2046419104420e903880a2026) (.sum 14 7 0x2046419104420e883880a2026)) (.sum 15 13 0x2846a0b4c1904212040107820d1014101e10348061007200a)))) (.step 30 (.step 55 (.step 29 (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 7 0x2046419104420e903880b2026) (.sum 17 13 0x1904620370e12820881042181e080c8905848280c0f1003980182002))) (.sum 18 12 0x7211a006e4e1288042180f0103a400a0381e40060781462039c00a)) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 7 0x2046419104420e883880b2026) (.sum 17 13 0x1904620370e12820881042181e080c8905848280c0f1003980182002))) (.sum 18 12 0x7211a006e4e12880421c0f0103a400a0381e40060781462039c00a))) (.step 27 (.step 45 (.sum 15 8 0x80b481b90252074208820c90040802) (.step 67 (.sum 16 13 0x8086784a40442042803e703c90326028381e6018800e60084806) (.step 43 (.sum 15 9 0x4056410d01b8c254064207840c8c0f0806) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 9 0x204681b9064411204040e083480b2026) (.step 52 (.step 38 (.sum 13 3 0x41310e8864) (.sum 17 10 0x340982046582b2816840dc10441c1e100c8a03c2006)) (.sum 20 13 0x18068a20461584a10074060420803e1303c110321402c140280981e4800c08806)))) (.sum 15 11 0x1011a02b605a807c40f0c140824103ca06880c400a))))) (.step 45 (.sum 15 8 0x80b481b90252074208820c90040802) (.step 67 (.sum 16 13 0x8086784a40442042803e703c90326028381e6018800e60084806) (.step 43 (.sum 15 9 0x4056410d01b8c254064207840c8c0f0806) (.step 35 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 9 0x204681b9064411204040e083480b2026) (.step 52 (.step 38 (.sum 13 3 0x41310e8864) (.sum 17 10 0x340982046582b2816840dc10441c1e100c8a03c2006)) (.sum 20 13 0x18068a20461584a10074060420803e1303c110321402c140280981e4800c08806)))) (.sum 15 11 0x1011a02b605a807c40f0c140824103ca06880c400a))))))) (.step 59 (.sum 16 12 0xc076784a607450443042383c5828181e58183810c00ee008) (.step 35 (.step 29 (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 7 0x2046419104420e903880b2026) (.sum 16 10 0x8046084a4044183c103a0832282c2828081e0802))) (.step 22 (.sum 12 2 0x84682c) (.step 22 (.sum 14 7 0x2046419104420e883880b2026) (.step 52 (.step 45 (.sum 16 9 0xa05a4046404a3044183a1832202610161802) (.step 43 (.sum 17 12 0x402b64118a094406410210e0f0c0586028080f0e041001ca00c) (.step 54 (.sum 15 7 0x101b202b405a10784098410201a) (.sum 16 11 0x606ce046084a207470444040103c1034482c4828081e)))) (.sum 19 13 0x18068de08c34128803a06042100802a0f0101a1402c280500407844082600c))))) (.sum 15 9 0x504640ec41d0832083c20504060408600a)))))) (.step 55 (.step 30 (.step 37 (.step 51 (.sum 16 13 0x6066806e20442042083828342832101e601c401820162012800e) (.step 35 (.step 24 (.sum 17 13 0x1a0469037081d0a08478383c1a1e0ca8060d026241020070402cf012) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.step 21 (.sum 16 13 0x6046806e2042103c403470324030802a281e481c8012800a1806) (.step 21 (.step 45 (.sum 15 10 0x202d1046408820e041a083240604070809400a) (.sum 15 13 0x405a80dc410881c20344064a0a840f081c80250038806500a)) (.sum 15 8 0x808c811081e10322054207840e0806))) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 15 10 0x41e0834306440c040f081c2024c0338050806) (.sum 14 7 0x1046411083240c08108028802)))))) (.sum 14 5 0x1846419884a204a00a))) (.sum 16 13 0x704a806e20442042183c48348832301e9012800e100cd00a4002)) (.step 37 (.step 24 (.step 35 (.sum 17 13 0x1a0469037081d0a08478383c1a1e0ca8060d026241020070402cf012) (.step 51 (.sum 15 9 0x4066608820f041c1034206480730040804) (.sum 14 5 0x1066611884a204a00a))) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.sum 17 9 0x6044081e040e0406820320818020788025000a) (.step 24 (.step 51 (.sum 15 9 0x4066608820f041c1034206480730040804) (.step 35 (.sum 14 3 0x20464110830) (.sum 14 5 0x1846419884a204a00a))) (.step 24 (.sum 16 10 0x83c1038103410322030102608202012600ce00a) (.sum 15 12 0x2094c11041c08342064c0c10121016202420430050802)))))) (.sum 18 13 0x804a181b82074341102042080f08034320c8401e40048800ea00284802))) (.step 64 (.step 37 (.step 46 (.step 62 (.step 20 (.sum 12 2 0x87c828) (.step 30 (.step 51 (.step 44 (.sum 15 10 0x102c405c40dd4190822183c4064807900e2008) (.sum 15 11 0x10161033407c40b900f8c1e0834306500a080f201c)) (.step 27 (.step 35 (.sum 15 9 0x204660b882020321044207860c900f201c) (.sum 14 5 0x1846419884a204a00a)) (.step 35 (.sum 15 9 0x204660b882020321044207860c900f201c) (.sum 14 5 0x1846419884a204a00a)))) (.sum 14 6 0x21f208020f0828207881c))) (.sum 14 9 0x187c82010644110838609881e2072008)) (.sum 16 10 0x805c104a4080204410383026081e181610082006)) (.step 30 (.step 51 (.sum 15 9 0x20663094811041e08343064207a0040806) (.step 20 (.sum 16 12 0x2066284a80801042403e103858283826181e20181012400e) (.step 27 (.step 59 (.sum 17 12 0xb03b68198a100306e1021060f0706c301e300d18049001c4008) (.sum 15 9 0x207650954201032103e4078c0c940f1806)) (.step 63 (.step 35 (.sum 15 9 0x40465095020103220444078c0c940f1806) (.sum 19 13 0x5c046680fd001998040060423007c200f0381b0c81e0f03448048c00703806)) (.sum 15 9 0x207e109440f08191028103c40620050806))))) (.sum 16 8 0x204a808010641044183c0838201e2008))) (.step 45 (.step 51 (.sum 15 8 0x80cc82018221034306480730040802) (.sum 16 10 0x4066c05a606e607430441832401c2012800a1802)) (.step 30 (.sum 17 12 0x102d1c20020dc10744822020f060685032080d1804b00141006) (.sum 18 11 0x205a081b8207430110283c080e04034100c8101e2004a000a)))))) (.step 38 (.sum 14 4 0x81310748100802) (.sum 14 3 0x204c41d0804)))) (.step 58 (.step 55 (.step 35 (.step 45 (.step 24 (.sum 18 13 0x10046901b8407428108a8384e0ca803044098481e4007088169c04a400a) (.step 24 (.sum 15 10 0x302d104680e8410841c0832a0604050809300e) (.step 24 (.sum 15 9 0x405a208c811041c083240604070809400a) (.step 24 (.sum 14 3 0x20464110830) (.step 24 (.sum 17 10 0x80b418380c190c0c0404c101c080b0c0496019700a) (.sum 15 8 0x208c811041c08324060404a0051000)))))) (.step 21 (.sum 16 13 0x205a4046c06e304230386032c02a5026181e401c2816c012c00a) (.step 21 (.sum 15 12 0x80b501b882110384064a0a840f081c80250038806500a) (.sum 18 11 0x105a86118606e06108482a10098182008070081618039200c)))) (.step 26 (.step 37 (.step 51 (.sum 16 12 0x6066806e2044204208382832101e601c401820162012800e) (.sum 14 5 0x10662129846204a00a)) (.sum 18 12 0x62128f846901b840742810820382c0c8481e2205160127e03a400a)) (.step 51 (.sum 16 12 0x6066806e2044204208382832101e601c401820162012800e) (.sum 18 13 0xc0668c119006e101081038100c8181e1c06038163804810104003a800a)))) (.step 45 (.step 37 (.step 68 (.sum 16 10 0x6088a05a606e304418382026401c101640081802) (.step 24 (.step 35 (.sum 15 11 0x1011b02d4074208460e0c194030404d007080b3012) (.step 27 (.step 43 (.sum 15 11 0x1015b02d1042107020c9018401c40304058809200e) (.step 51 (.sum 16 9 0x6066405a6044183818322026401c1016a008) (.sum 14 5 0x1066611884a204a00a))) (.sum 15 10 0x1044205a40e8811041b10322038404a0051008))) (.step 24 (.sum 12 2 0x84a830) (.step 24 (.sum 15 9 0x405a408820e041920302038404a0051008) (.step 24 (.step 35 (.sum 14 3 0x20464110830) (.step 27 (.step 43 (.sum 15 11 0x10159023605a208420e0419401c40304058809400e) (.step 51 (.sum 16 9 0x6066405a6044183818322026401c1016a008) (.sum 14 5 0x1066611884a204a00a))) (.sum 15 10 0x1044205a40e8811041b10322038404a0051008))) (.step 24 (.sum 17 10 0x80b418380c190c0c0404c101c080b0c0496019700a) (.sum 14 9 0x104a81b90448100838c0c20244058802))))))) (.sum 17 11 0x3812a40b4c0741821060e030642018080b080506024a00e)) (.step 43 (.step 44 (.step 61 (.sum 18 12 0x881e88058101b82044041082838060c8801e280703012100386008) (.step 69 (.step 57 (.step 70 (.step 59 (.step 40 (.sum 18 14 0x601428072081e8a04404108403e0a0e03832040702018040587012100385006) (.sum 19 14 0x2d0283007608118741e844210603e0306428098600e05016060248803a540400806)) (.step 20 (.sum 20 13 0x180768c08c1a07a4006e0804410042100386e8283e8262001c300184000e11806) (.step 35 (.sum 17 13 0x48462046601c820f4206e0421040e01064101c08090803840183806) (.sum 18 13 0x3846101d8608c981c8206e021082038060c8101c0c048200e180285806)))) (.step 35 (.step 27 (.step 21 (.sum 16 13 0x1846208ce0722058205a0842203e08381032202a2012200a1806) (.step 21 (.sum 15 10 0x1023405840b44108c1c1832a0544071809400e) (.sum 17 10 0x1708d4072102c041681084182a040e08038c0182806))) (.sum 18 13 0x604618233c07238160406e0811010420a0d84032080703012100388006)) (.sum 17 13 0xe046d046681c9c0b0e05a1c21680f8107070320c0a38049901da00a))) (.step 71 (.step 70 (.step 72 (.sum 16 12 0x8090308e0842203e18381026081c08162012200e180c380a) (.sum 20 14 0xb00900608c060726307a100423a03e30032290260a8201601c0a016340124000e1000a)) (.sum 14 4 0x423088e41ca08a)) (.step 35 (.step 21 (.sum 14 12 0x211908e210a03e20e103280a90262070816804a00a) (.step 21 (.sum 16 11 0x20468072808a205a104218381832502a101c3012400e) (.step 30 (.sum 16 11 0xa846108e0842203e083c202a1026081c0816200e600c) (.sum 14 3 0x205881b883c)))) (.step 51 (.sum 14 11 0x1066411908e210a03e20c901c4060816204a00e) (.sum 15 11 0x419a023108e108480f84191018102c6049007400a))))) (.step 72 (.step 37 (.step 51 (.sum 15 11 0x819a0481042807c60e0c19202640384059809400e) (.step 27 (.step 35 (.step 21 (.sum 15 12 0x208d0240821403e307060ca01520262038405a009400a) (.step 21 (.sum 16 12 0x30466090808a206e1044084280402038402a101c1812200e) (.step 30 (.sum 17 12 0xa823102402084403e041e020d880542026080e04058801cc00c) (.sum 14 3 0x205881b883c)))) (.sum 14 5 0x1846419884a204a00a)) (.sum 15 4 0x812102290200836))) (.step 20 (.sum 15 11 0x412a02c205a208420e04195028604c8060809400e) (.step 35 (.step 27 (.step 23 (.sum 15 11 0x41190254090208500f841c0832605c4051009400a) (.step 23 (.sum 20 14 0xc50460d04a440904008a09042400400403e07838088361c02e0a026050162400e6c00c) (.sum 15 11 0x1c1184252090108480f8c170828102c2049007400c))) (.sum 15 4 0x812102290200836)) (.sum 15 11 0x81190254090208500f841c083220288049807400a)))) (.step 30 (.sum 15 4 0x812081e841e0832) (.sum 14 3 0x205881b883c))))) (.step 26 (.step 37 (.step 51 (.sum 17 10 0x1c0cc8058202d28111007c18381c1904078c0394008) (.step 35 (.step 21 (.sum 18 12 0x4811a2058781587042800f868383a0c9c02a10079201c7404a000a) (.step 21 (.step 52 (.step 39 (.step 38 (.sum 17 12 0xa0260c12840b0e05a1021500f8107058325809200396019f00a) (.sum 15 12 0x8098c13b0232044208480f941c1832a0548071809400e)) (.sum 16 11 0x304e2056206e20441032082a081e081c2012200ca00a)) (.sum 16 12 0xc068f04680563042403e40385032882a081e681ca012400a)) (.sum 16 11 0x8046605820567044403e1032282a081e081c2012800a))) (.sum 14 5 0x1846419884a204a00a))) (.step 35 (.step 21 (.sum 18 12 0x48119204a88161e0561c10a003e1a0e0e832700a8401e7404a000a) (.step 21 (.sum 16 12 0x3046684a80563042403e40385032882a081ea012c00e400a) (.sum 16 12 0xe046584ae058a05650442042c03e3032582a181e6012800e))) (.sum 18 12 0x28119204a88161e0561c10a003e1a0e0e83210079d0127003a000a))) (.step 37 (.step 35 (.step 52 (.step 38 (.sum 17 12 0xa0260c12840b0e05a1021500f8107058325809200396019f00a) (.sum 17 12 0xf0261211960b0206e0421040e01064381e240e04048401c200c)) (.sum 18 12 0x701a1204688161e0561c10a003e1a0e0e83210079201c7404a000a)) (.step 51 (.sum 17 10 0x1c0cc8058202d28111007c18381c1904078c0394008) (.sum 14 5 0x1066611884a204a00a))) (.step 35 (.step 21 (.sum 18 12 0x48119204a88161e0561c10a003e1a0e0e832700a8401e7404a000a) (.step 21 (.sum 16 12 0x3046684a80563042403e40385032882a081ea012c00e400a) (.sum 16 12 0xe046584ae058a05650442042c03e3032582a181e6012800e))) (.sum 18 12 0x28119204a88161e0561c10a003e1a0e0e83210079d0127003a000a))))) (.step 52 (.step 38 (.sum 15 10 0x1026105640b4411101f083220344048806500a) (.sum 15 7 0x1813182b205a104c208840f081a)) (.step 30 (.step 68 (.sum 21 13 0x120088020344401588c0b40c06e0082100c0e03604c2281e0600d0360581801848002) (.step 64 (.sum 16 9 0x90807056205a1044703e08382026201e1016) (.sum 15 11 0xc2010341056a0b4210981f18323034c048c06780a))) (.sum 16 10 0x4068605a1042403e103c08382832101e5012800a)))))) (.step 38 (.sum 14 4 0x81310748100802) (.sum 14 3 0x204c41d0804)))))) h (by decide+kernel)
theorem row {a q o k p v r i l j w c aa bb yy e:ℤ}
    (site:C59 a k p v r i l j) (AA0:B9B a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (AFp:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0)
    (qq:a-a%2≤2*q) (ng:i=1→a+2*r< -1→a+2*r-2≤v)
    (aEq:2*aa=a+r-o) (bEq:4*bb=k-2*r-2*o) (yEq:4*yy=q-o)
    (pa:aa%2=0) (eb:bb-bb%2≤e) (ey:yy-yy%2≤e):
    0≤2*o+3*v+r+15*l-4*i-12*j-2*(a%2)+4*e:=by
 unfold C59 at site
 unfold B9B at AA0
 dsimp only at site AA0
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=AA0
 by_contra! KG
 have x0 : 0 ≤ 2*(a/2)+(a%2) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq pa;omega
 have x1 : 0 ≤ 2*(o/2) := by clear * - ho ek ev oo ck de eq aEq bEq yEq pa;omega
 have x2 : 0 ≤ 2*(o/2)+4*(yy) := by clear * - hq ek ev oo ck de eq aEq bEq yEq pa;omega
 have x3 : 0 ≤ (-2)*(a/2)+(-1)*(a%2)+4*(o/2)+2 := by clear * - size ek ev oo ck de eq aEq bEq yEq pa;omega
 have x4 : 0 ≤ (l) := by clear * - ll ek ev oo ck de eq aEq bEq yEq pa;omega
 have x5 : 0 ≤ (j) := by clear * - jj ek ev oo ck de eq aEq bEq yEq pa;omega
 have x6 : 0 ≤ (-1)*(l)+(-1)*(j)+1 := by clear * - ll jj lj ek ev oo ck de eq aEq bEq yEq pa;omega
 have x7 : 0 ≤ (l)+(-1)*(i) := by clear * - il ek ev oo ck de eq aEq bEq yEq pa;omega
 have x8 : 0 ≤ (-4)*(a/2)+(-2)*(a%2)+8*(o/2)+8*(aa/2)+4*(bb)+2*(l)+(-4)*(j) := by clear * - AFp kl lj ek ev oo ck de eq aEq bEq yEq pa;omega
 have x9 : 0 ≤ (-6)*(a/2)+(-3)*(a%2)+10*(o/2)+12*(aa/2)+4*(bb)+(-4)*(w/2)+3*(l)+(-4)*(j) := by clear * - pj ek ev oo ck de eq aEq bEq yEq pa;omega
 have KW : 0 ≤ 2*(a/2)+(a%2)+4*(v/2)+8*(l)+(-1)*(i)+(-8)*(j) := by clear * - ch ek ev oo ck de eq aEq bEq yEq pa;omega
 have LH : 0 ≤ 2*(a/2)+2*(l)+(-2)*(max 0 (-(a+2*r))) := by clear * - fj ek ev oo ck de eq aEq bEq yEq pa;omega
 have LS : 0 ≤ 2*(v/2)+4*(l)+(-4)*(j)+(max 0 (-(a+2*r))) := by clear * - v0 ek ev oo ck de eq aEq bEq yEq pa;omega
 have LU : 0 ≤ (a%2) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq pa;omega
 have Kp : 0 ≤ (-1)*(a%2)+1 := by clear * - a0 ek ev oo ck de eq aEq bEq yEq pa;omega
 have KN : 0 ≤ (-2)*(a/2)+4*(o/2)+8*(yy) := by clear * - qq ek ev oo ck de eq aEq bEq yEq pa;omega
 have La : 0 ≤ (-4)*(a/2)+(-2)*(a%2)+8*(o/2)+8*(aa/2)+4*(bb)+(-2)*(max 0 (-(a+2*r)))+4 := by clear * - kr ek ev oo ck de eq aEq bEq yEq pa;omega
 have Ku : 0 ≤ 2*(o/2)+4*(yy)+(-1)*(max 0 (-(a+2*r)))+1 := by clear * - fq ek ev oo ck de eq aEq bEq yEq pa;omega
 have KV : 0 ≤ (max 0 (-(a+2*r))) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq pa;omega
 have KL : 0 ≤ (-2)*(a/2)+(-1)*(a%2)+4*(o/2)+8*(aa/2)+(max 0 (-(a+2*r))) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq pa;omega
 have MI : (0 ≤ (-1)*(max 0 (-(a+2*r))) ∨ 0 ≤ 2*(a/2)+(a%2)+(-4)*(o/2)+(-8)*(aa/2)+(-1)*(max 0 (-(a+2*r)))) := by clear * - a0 ek ev oo ck de eq aEq bEq yEq pa;omega
 have MU : (0 ≤ (-1)*(i) ∨ (0 ≤ (-2)*(a/2)+(-1)*(a%2)+4*(o/2)+8*(aa/2)+1 ∨ 0 ≤ 2*(a/2)+(a%2)+(-4)*(o/2)+(-8)*(aa/2)+2*(v/2)+2)) := by clear * - ng ii ek ev oo ck de eq aEq bEq yEq pa;omega
 have MJ : (0 ≤ (-1)*(l) ∨ (0 ≤ (-1)*(max 0 (-(a+2*r))) ∨ 0 ≤ 2*(v/2)+(max 0 (-(a+2*r)))+3)) := by clear * - fl ll ek ev oo ck de eq aEq bEq yEq pa;omega
 have MD : (0 ≤ (-1)*(i) ∨ (0 ≤ 2*(v/2)+4 ∨ 0 ≤ 2*(v/2)+(max 0 (-(a+2*r)))+2)) := by clear * - fr ii ek ev oo ck de eq aEq bEq yEq pa;omega
 have Mq : (0 ≤ (-1)*(i) ∨ (0 ≤ (-1)*(a%2) ∨ (0 ≤ (a/2)+(-1) ∨ (0 ≤ 2*(v/2)+3 ∨ (0 ≤ (-2)*(v/2)+(-5) ∨ 0 ≤ (-2)*(a/2)+(-1)*(a%2)+2*(o/2)+4*(aa/2)))))) := by clear * - reg ii a0 v0 ek ev oo ck de eq aEq bEq yEq pa;omega
 have NJ : (0 ≤ 8*(a/2)+4*(a%2)+(-14)*(o/2)+(-16)*(aa/2)+(-4)*(bb)+2*(v/2) ∨ 0 ≤ 8*(a/2)+4*(a%2)+(-14)*(o/2)+(-16)*(aa/2)+(-4)*(bb)+(-4)*(yy)+8*(w/2)+2*(v/2)) := by clear * - u1 ek ev oo ck de eq aEq bEq yEq pa;omega
 have Ms : (0 ≤ (-8)*(a/2)+(-4)*(a%2)+14*(o/2)+16*(aa/2)+4*(bb)+(-2)*(v/2) ∨ 0 ≤ (-4)*(yy)+8*(w/2)) := by clear * - u2 ek ev oo ck de eq aEq bEq yEq pa;omega
 have Lr : (0 ≤ (-8)*(a/2)+(-4)*(a%2)+14*(o/2)+16*(aa/2)+4*(bb)+4*(yy)+(-8)*(w/2)+(-2)*(v/2) ∨ 0 ≤ 4*(yy)+(-8)*(w/2)) := by clear * - u3 ek ev oo ck de eq aEq bEq yEq pa;omega
 have NP : (0 ≤ 8*(a/2)+4*(a%2)+(-14)*(o/2)+(-16)*(aa/2)+(-8)*(bb)+4*(yy)+2*(v/2) ∨ 0 ≤ 8*(a/2)+4*(a%2)+(-14)*(o/2)+(-24)*(aa/2)+(-4)*(bb)+4*(yy)+2*(v/2)) := by clear * - v1 ek ev oo ck de eq aEq bEq yEq pa;omega
 have Nb : (0 ≤ (-8)*(a/2)+(-4)*(a%2)+14*(o/2)+16*(aa/2)+8*(bb)+(-4)*(yy)+(-2)*(v/2) ∨ 0 ≤ (-8)*(aa/2)+4*(bb)) := by clear * - v2 ek ev oo ck de eq aEq bEq yEq pa;omega
 have Nk : (0 ≤ (-8)*(a/2)+(-4)*(a%2)+14*(o/2)+24*(aa/2)+4*(bb)+(-4)*(yy)+(-2)*(v/2) ∨ 0 ≤ 8*(aa/2)+(-4)*(bb)) := by clear * - v3 ek ev oo ck de eq aEq bEq yEq pa;omega
 have OV:0≤(-1)*(bb)+2*(e/2)+1:=OB eb
 have PK:0≤(-1)*(yy)+2*(e/2)+1:=OB ey
 have O9 : 0 ≤ 2*(a/2)+3*(a%2)+(-6)*(o/2)+(-4)*(aa/2)+(-6)*(v/2)+(-15)*(l)+4*(i)+12*(j)+(-8)*(e/2)+(-1) := by clear * - KG ek ev oo ck de eq aEq bEq yEq pa;omega
 have RG:(0≤(v/2)+2*(l)+(-1)∨0≤(-1)*(v/2)+(-2)*(l)):=OB a0
 have Ri:(0≤(l)+(-1)∨0≤(-1)*(l)):=OB a0
 have TU:(0≤(-2)*(a/2)+(-1)*(a%2)+4*(o/2)+4*(aa/2)+2*(bb)∨0≤2*(a/2)+(a%2)+(-4)*(o/2)+(-4)*(aa/2)+(-2)*(bb)+(-1)):=OB a0
 have TG:(0≤(a%2)+(-1)∨0≤(-1)*(a%2)):=OB a0
 have VE:(0≤(yy)+(-1)*(e/2)+(-1)∨0≤(-1)*(yy)+(e/2)):=OB a0
 have VX:(0≤(-2)*(a/2)+(-1)*(a%2)+4*(o/2)+4*(aa/2)+2*(bb)+(-1)∨0≤2*(a/2)+(a%2)+(-4)*(o/2)+(-4)*(aa/2)+(-2)*(bb)):=OB a0
 have Xa:(0≤(j)+(-1)∨0≤(-1)*(j)):=OB a0
 have Xd:(0≤(aa/2)+(-1)∨0≤(-1)*(aa/2)):=OB a0
 have Xk:(0≤(-1)*(a/2)+(o/2)+2*(aa/2)+(-1)∨0≤(a/2)+(-1)*(o/2)+(-2)*(aa/2)):=OB a0
 have pQ:(0≤(o/2)+2*(e/2)+(-1)∨0≤(-1)*(o/2)+(-2)*(e/2)):=OB a0
 have sN:(0≤(-2)*(aa/2)+2*(e/2)+(-1)∨0≤2*(aa/2)+(-2)*(e/2)):=OB a0
 have sO:(0≤(-1)*(a/2)+(o/2)+2*(aa/2)∨0≤(a/2)+(-1)*(o/2)+(-2)*(aa/2)+(-1)):=OB a0
 have x46:(0≤(o/2)+(-1)∨0≤(-1)*(o/2)):=OB a0
 have x47:(0≤(o/2)+2*(yy)+(-1)∨0≤(-1)*(o/2)+(-2)*(yy)):=OB a0
 have yM:(0≤(bb)+(-2)*(yy)+(-2)∨0≤(-1)*(bb)+2*(yy)+1):=OB a0
 have x49:(0≤(yy)+(-1)*(e/2)∨0≤(-1)*(yy)+(e/2)+(-1)):=OB a0
 have x50:(0≤(o/2)+2*(yy)+(-2)∨0≤(-1)*(o/2)+(-2)*(yy)+1):=OB a0
 have x51:(0≤(-3)*(a/2)+(-1)*(a%2)+5*(o/2)+6*(aa/2)+2*(bb)+(-2)*(w/2)+(-1)∨0≤3*(a/2)+(a%2)+(-5)*(o/2)+(-6)*(aa/2)+(-2)*(bb)+2*(w/2)):=OB a0
 have x52:(0≤(i)+(-1)∨0≤(-1)*(i)):=OB a0
 have x53:(0≤(bb)+(-2)*(yy)∨0≤(-1)*(bb)+2*(yy)+(-1)):=OB a0
 have x54:(0≤(-2)*(aa/2)+2*(e/2)∨0≤2*(aa/2)+(-2)*(e/2)+(-1)):=OB a0
 have x55:(0≤(-1)*(bb)+2*(e/2)∨0≤(bb)+(-2)*(e/2)+(-1)):=OB a0
 have x56:(0≤(bb)+(-1)∨0≤(-1)*(bb)):=OB a0
 have x57:(0≤(aa/2)∨0≤(-1)*(aa/2)+(-1)):=OB a0
 have x58:(0≤(o/2)+2*(e/2)∨0≤(-1)*(o/2)+(-2)*(e/2)+(-1)):=OB a0
 have x59:(0≤(-1)*(yy)+(v/2)+(e/2)∨0≤(yy)+(-1)*(v/2)+(-1)*(e/2)+(-1)):=OB a0
 have x60:(0≤(yy)∨0≤(-1)*(yy)+(-1)):=OB a0
 have x61:(0≤2*(aa/2)+(-2)*(yy)∨0≤(-2)*(aa/2)+2*(yy)+(-1)):=OB a0
 have x62:(0≤(max 0 (-(a+2*r)))+(-1)∨0≤(-1)*(max 0 (-(a+2*r)))):=OB a0
 have x63:(0≤(v/2)+2*(l)∨0≤(-1)*(v/2)+(-2)*(l)+(-1)):=OB a0
 have x64:(0≤(bb)+(-2)*(yy)+(-1)∨0≤(-1)*(bb)+2*(yy)):=OB a0
 have x65:(0≤(w/2)∨0≤(-1)*(w/2)+(-1)):=OB a0
 have x66:(0≤2*(aa/2)+(-1)*(bb)∨0≤(-2)*(aa/2)+(bb)+(-1)):=OB a0
 have x67:(0≤(-2)*(a/2)+(-1)*(a%2)+4*(o/2)+4*(aa/2)+2*(bb)+(-2)∨0≤2*(a/2)+(a%2)+(-4)*(o/2)+(-4)*(aa/2)+(-2)*(bb)+1):=OB a0
 have x68:(0≤(-1)*(yy)+2*(e/2)∨0≤(yy)+(-2)*(e/2)+(-1)):=OB a0
 have x69:(0≤(e/2)∨0≤(-1)*(e/2)+(-1)):=OB a0
 have x70:(0≤(-1)*(yy)+2*(e/2)+(-1)∨0≤(yy)+(-2)*(e/2)):=OB a0
 have x71:(0≤2*(aa/2)+(-2)*(yy)+1∨0≤(-2)*(aa/2)+2*(yy)+(-2)):=OB a0
 have x72:(0≤(w/2)+(-1)∨0≤(-1)*(w/2)):=OB a0
 exact cert (.branch 6 (.branch 3 (.branch 1 (.leaf (a/2)) (.branch 2 (.leaf (a%2)) (.leaf (o/2)))) (.branch 4 (.leaf (aa/2)) (.branch 5 (.leaf (bb)) (.leaf (yy))))) (.branch 9 (.branch 7 (.leaf (w/2)) (.branch 8 (.leaf (v/2)) (.leaf (l)))) (.branch 11 (.branch 10 (.leaf (i)) (.leaf (j))) (.branch 12 (.leaf (max 0 (-(a+2*r)))) (.leaf (e/2)))))) ⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,⟨x7,x8⟩⟩⟩⟩,⟨⟨⟨x9,KW⟩,⟨LH,LS⟩⟩,⟨⟨LU,Kp⟩,⟨KN,⟨La,Ku⟩⟩⟩⟩⟩,⟨⟨⟨⟨KV,KL⟩,⟨MI,MU⟩⟩,⟨⟨MJ,MD⟩,⟨Mq,⟨NJ,Ms⟩⟩⟩⟩,⟨⟨⟨Lr,NP⟩,⟨Nb,Nk⟩⟩,⟨⟨OV,PK⟩,⟨O9,⟨RG,Ri⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨TU,TG⟩,⟨VE,VX⟩⟩,⟨⟨Xa,Xd⟩,⟨Xk,⟨pQ,sN⟩⟩⟩⟩,⟨⟨⟨sO,x46⟩,⟨x47,yM⟩⟩,⟨⟨x49,x50⟩,⟨x51,⟨x52,x53⟩⟩⟩⟩⟩,⟨⟨⟨⟨x54,x55⟩,⟨x56,x57⟩⟩,⟨⟨x58,x59⟩,⟨x60,⟨x61,x62⟩⟩⟩⟩,⟨⟨⟨x63,x64⟩,⟨x65,⟨x66,x67⟩⟩⟩,⟨⟨x68,x69⟩,⟨x70,⟨x71,x72⟩⟩⟩⟩⟩⟩⟩
end Local77B


set_option maxHeartbeats 35000000
set_option maxRecDepth 16000
namespace Local77W
open ugQ
private def Xo:Lean.RArray Lh:=(NW 38 (NW 19 (NW 9 (NW 4 (NW 2 (NW 1 (WJ (Vk (OW (LA (LA (LA (LA (LA _q0 _r1) _q2) _q3) _r4) _q5)) (OW (LA (LA (LA (LA (LA (LA QH _q1) _r2) _r3) _q4) _r5) (Pk (-1)))))) (WJ (Vk (OW (LA _q6 _r7)) (OW (LA (LA _r6 _q7) (Pk (-1))))))) (NW 3 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (Pk (-1)) _r8) _r9) ANZ) ARF) _q3) _r4) AYH) K4) AYn) K5) (Nq 5 6)) (Nq (-5) 7)) (Nq (-2) 1)) (Nq 2 2)) (Nq 2 5)) (Nq (-4) 16)) (Nq 4 17))) (OW (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA (LA _q8 _q9) K2) K3) _r3) _q4) K8) ASB) Kj) AXq) (Nq (-5) 6)) (Nq 5 7)) (Nq 2 1)) (Nq (-2) 2)) (Nq (-2) 5)) (Nq 4 16)) (Nq (-4) 17))))) (WJ (Vk (OW (LA (LA (LA (LA _q3 _r4) _q5) (Nq (-2) 1)) (Nq 2 2))) (OW (LA (LA (LA (LA (LA _r3 _q4) _r5) (Nq 2 1)) (Nq (-2) 2)) (Pk (-1)))))))) (NW 6 (NW 5 (TL ANZ) (TL AY3)) (NW 7 (TL (LA (LA (Pk 1) L7) K6)) (NW 8 (TL (LA ASB (Nq 3 19))) (WJ (_qp (OW (LA (Nq 2 3) _r4)) (OW (LA (Nq (-2) 3) _q4)))))))) (NW 14 (NW 11 (NW 10 (WJ (_qp (OW (LA (LA AfZ (Nq 2 12)) K4)) (OW (LA (LA K9 (Nq (-2) 12)) ASB)))) (WJ (_qp (OW (LA (Nq 2 14) K5)) (OW (LA (Nq (-2) 14) AXq))))) (NW 12 (WJ (_qp (OW (LA (LA (LA (Nq 4 8) _r4) K3) ASB)) (OW (LA (LA (LA (Nq (-4) 8) _q4) ARF) K4)))) (NW 13 (WJ (_qp (OW (LA (LA AfZ (Nq 2 9)) K2)) (OW (LA (LA K9 (Nq (-2) 9)) ANZ)))) (WJ (_qp (OW (LA (LA (Nq 2 5) _r3) K3)) (OW (LA (LA (Nq (-2) 5) _q3) ARF))))))) (NW 16 (NW 15 (WJ (_qp (OW (LA (LA (LA ANZ ARF) L5) (Nq (-2) 7))) (OW (LA (LA (LA K2 K3) AmO) (Nq 2 7))))) (WJ (_qp (OW (LA (LA (LA _q4 (Nq (-2) 11)) (Nq (-2) 21)) (Nq (-4) 2))) (OW (LA (LA (LA _r4 (Nq 2 11)) (Nq 2 21)) (Nq 4 2)))))) (NW 17 (WJ (_qp (OW (LA (LA AXq L5) (Nq (-4) 17))) (OW (LA (LA K5 AmO) (Nq 4 17))))) (NW 18 (TL (LA _q7 (Nq (-2) 6))) (WJ (_qp (OW (LA (Nq 2 1) _r2)) (OW (LA (Nq (-2) 1) _q2))))))))) (NW 28 (NW 23 (NW 21 (NW 20 (WJ (_qp (OW (LA (Nq 2 16) L9)) (OW (LA (Nq (-2) 16) Ae6)))) (TL AtP)) (NW 22 (TL (LA (LA (LA (LA (Nq 2 23) (Nq 8 19)) ANZ) N9) (Nq (-8) 18))) (TL (LA _q2 (Nq (-2) 1))))) (NW 25 (NW 24 (TL (LA (LA (LA (LA (Nq 8 0) (Pk 4)) _r4) K3) ASB)) (TL (LA (LA (LA (LA (LA (LA (LA (Pk (-1)) (Nq (-3) 10)) (Nq 4 4)) (Nq (-8) 13)) L8) (Nq (-17) 19)) (Nq (-4) 21)) (Nq (-32) 0)))) (NW 26 (TL AmO) (NW 27 (TL (LA Ae6 (Nq (-2) 16))) (WJ (_qp (OW (LA (Nq 2 6) _r7)) (OW (LA (Nq (-2) 6) _q7)))))))) (NW 33 (NW 30 (NW 29 (WJ (Vk (OW LI) (OW (LA (LA K2 (Nq (-2) 11)) LI)))) (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (Pk (-1)) _q0) _r1) _q2) _q3) _r4) _q5)) (OW (LA (LA (LA (LA (LA QH _q1) _r2) _r3) _q4) _r5))))) (NW 31 (TL (LA (LA (LA AvI Ay3) (Nq (-4) 18)) (Nq 4 19))) (NW 32 (TL AkQ) (TL (LA (LA (Nq 2 21) (Pk 2)) K2))))) (NW 35 (NW 34 (TL Ay3) (WJ (Vk (OW (LA (LA (LA AvI _r4) L5) (Nq (-2) 11))) (OW (LA (LA (LA AvI _q4) K5) (Nq (-2) 13)))))) (NW 36 (WJ (Vk (OW K2) (OW (LA ANZ (Pk (-1)))))) (NW 37 (WJ (Vk (OW L5) (OW (LA AmO (Pk (-1)))))) (TL (LA _q4 (Nq 2 19))))))))) (NW 57 (NW 47 (NW 42 (NW 40 (NW 39 (TL (LA (LA Ay3 ANZ) (Nq 2 11))) (WJ (Vk (OW (LA (LA (LA (LA (Nq 2 10) (Nq 4 11)) K5) L8) _q4)) (OW (LA (LA (Nq 2 10) (Nq 4 11)) _r4))))) (NW 41 (TL AXq) (WJ (Vk (OW (LA (Pk (-1)) QH)) (OW _q0))))) (NW 44 (NW 43 (WJ (Vk (OW (LA (LA (LA AXq (Nq 2 13)) _r4) L8)) (OW (LA (LA (LA (LA AXq (Nq 2 13)) (Nq (-2) 4)) L5) (Nq (-2) 11))))) (WJ (Vk (OW (LA (LA AXq AvI) (Nq (-2) 4))) (OW (LA (LA (LA (LA AXq AvI) _r4) (Nq (-2) 10)) (Nq (-4) 11)))))) (NW 45 (WJ (Vk (OW (LA (LA (LA AmO (Nq 2 11)) L8) _q4)) (OW (LA (LA (LA (LA AmO (Nq 2 11)) K5) (Nq (-2) 13)) (Nq 2 4))))) (NW 46 (WJ (Vk (OW (LA (Pk 1) K2)) (OW (LA ANZ (Pk (-2)))))) (WJ (Vk (OW (LA (Pk 1) L5)) (OW (LA AmO (Pk (-2)))))))))) (NW 52 (NW 49 (NW 48 (WJ (Vk (OW (LA (LA (Nq 2 4) K5) L8)) (OW (LA (LA _q4 (Nq (-2) 10)) (Nq (-4) 11))))) (WJ (Vk (OW (LA (Pk 2) K2)) (OW (LA ANZ (Pk (-3))))))) (NW 50 (TL (LA (LA (Nq 2 15) K2) AfZ)) (NW 51 (TL (LA (Pk 1) K9)) (WJ (Vk (OW L7) (OW (LA AkQ (Pk (-1))))))))) (NW 54 (NW 53 (WJ (Vk (OW (LA (Pk 1) K5)) (OW (LA AXq (Pk (-2)))))) (WJ (Vk (OW (LA (Pk 4) K2)) (OW (LA ANZ (Pk (-5))))))) (NW 55 (WJ (Vk (OW (LA (Pk 3) K2)) (OW (LA ANZ (Pk (-4)))))) (NW 56 (WJ (Vk (OW (LA (LA (LA (Pk (-1)) QH) K7) Ae6)) (OW (LA (LA _q0 AeA) L9)))) (WJ (Vk (OW (LA (LA (Pk (-1)) _q6) _r7)) (OW (LA _r6 _q7))))))))) (NW 67 (NW 62 (NW 59 (NW 58 (WJ (Vk (OW (LA (LA (Pk (-1)) Lg) AvI)) (OW (LA A1w L8)))) (TL (LA (LA ASB (Nq (-4) 18)) (Nq 3 19)))) (NW 60 (WJ (_qp (OW (LA (Nq 2 25) L8)) (OW (LA (Nq (-2) 25) AvI)))) (NW 61 (WJ (Vk (OW (LA (LA (Pk 1) Lg) AvI)) (OW (LA (LA A1w L8) (Pk (-2)))))) (WJ (Vk (OW K5) (OW (LA AXq (Pk (-1))))))))) (NW 64 (NW 63 (WJ (Vk (OW (LA (Pk 2) L5)) (OW (LA AmO (Pk (-3)))))) (WJ (Vk (OW (LA (Pk 6) K5)) (OW (LA AXq (Pk (-7))))))) (NW 65 (WJ (Vk (OW (LA (Pk 3) L5)) (OW (LA AmO (Pk (-4)))))) (NW 66 (WJ (Vk (OW (LA (Pk 2) K5)) (OW (LA AXq (Pk (-3)))))) (WJ (Vk (OW (LA (Pk 4) K5)) (OW (LA AXq (Pk (-5)))))))))) (NW 72 (NW 69 (NW 68 (WJ (Vk (OW LI) (OW (LA Ay3 (Pk (-1)))))) (WJ (Vk (OW L7) (Vk (OW LI) (OW (LA (LA AvI Ay3) (Pk 3))))))) (NW 70 (TL (LA (LA (LA ANZ K9) (Nq 2 19)) (Nq (-2) 24))) (NW 71 (TL AfZ) (TL (LA (LA (LA _q4 ARF) K4) (Nq (-8) 0)))))) (NW 74 (NW 73 (TL (LA (LA _q4 (Pk 4)) (Nq (-2) 24))) (WJ (Vk (OW (LA (LA (Pk (-2)) _q6) _r7)) (OW (LA (LA _r6 _q7) (Pk 1)))))) (NW 75 (WJ (Vk (OW (LA (Pk 1) LI)) (OW (LA Ay3 (Pk (-2)))))) (NW 76 (WJ (Vk (OW (LA (LA (Pk 2) Lg) AvI)) (OW (LA (LA A1w L8) (Pk (-3)))))) (WJ (Vk (OW (LA (Pk 4) L5)) (OW (LA AmO (Pk (-5)))))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x80388009442040262c38102e54985c9618925c5e10902c544c2a4c0e8027800a80025c4e80172c44003a00000c1114066094288a608a10302c1c801c3c62281c0424604c4c8a8015548034445c305c72281d80193c6810563c212838804b804a80498048800d801d105e80478046804580442c588043804280418040803f803e803d803c803b3c843c582c4c5c782c1d803a803980375c563c563c5e3c4e80368035803454448014403480334c4a5c8854488032803128623c4434748030802f802e1054802d3c542c2e802c802b802a802980283c7a801280268025104a800c8024802380224c883c7e8021286a80208005282a801f342e800880116088801e800e58283454801b800b1802508c801a284e8018604280078004286c8016002e006e0052480a800610448013547c5440541f5458285a28468010800f2860280828403c50104e8000340e6086284c187050645432545c4c66800180034c3e5c446038 0x2a10340f000000000822ac550000000016269055000000001423ac4d000000001436d4410a8bb319da07a86d000000001e28b40f0a8baf144029902f000000002832a863000000002e22cc3f000015174608842d000000001e2cdc57000a6500560da84f000000002a24cc3f000000001420ac1d0000180e6405dc3d00000a136845bc630583a00bee18bc45000000001626d41e00000f144029902f0c073202e606dc3d000000001a2a802f0000180e4608842d00000a11c825ac4f000000002607c80b000000002e22d4590685f303d427d420000000001627802f020b2014da17a847000000002405cc3d0c07330fe405dc3d000000002e18d829000000002013bc21000000001e2adc4500000014c817d4410589a412c029b42f0000000bee18bc4500001517661fb40f000000002a2ecc3f000015164029b42f000000002a105c4500000a16d61c904f0000170c6c14c80b02096b13c029b42f00000000060d90110681e412c029ac2f00001319da07a86d00000d0be607a84f00000b134029902f00001810c608842d00000000301ccc3f000000000608941b00000412c029ac2f000a6500560da83900000000161c904f000000001626904b00001202e606b40f000000002e18bc4500001202e606dc3d0104010b4000b42f000000002e18bc57000004164029b42f000000000029ac2f000000002c14c80b00000000261fb40f0000010b4000b42f0000000002168001000000001a17cc0f000000002405dc3d000000002633b40f000000000029902f000000002405cc0d00000014ca00ac1b000000000a00ac1b000000000608842d000000000029b42f
  (pS 0 (pC 22101 4 0x6d5940c613bc4b69103990d9e63953ed1307f5b878bfc4677a6da01b7c88f80e6391557416a21d2e1cf79fd70dae18da3729d89782d2cf22fe5380ca2716e5bed7b8f6d5692de332e5a892e5bf12105ed416af2d62e5380e4b5b7eaf751e972bf0c4f82a58e7779a2e813bc2b61c6102) (pS 28 (pS 34 (pC 5990 12 0x579a16d82318ed25bb52e847454323c2c626920d7b0d90a694df663618f50c2b30b4ae20d7b0d90a694df663618f2cc0b118c2d2b0e2837a80cf78a739c4e13a0b55c067fd3f980ac274a3a631852cc0b118c2d8a40d1a1150ad70b189f962674a43185a4ca9120c2dc20cd425138fa9cb73b01b0c267f1eddfaa46b2af43a7318503803c94ec57472cd858c4d8a5a8833509446bea72dcec06c3099fc781c6b39a374318c2d2068fecd6c27a60d0c1c2c79bf2c4ce948630b4906bd9128d84c534a6fb31b0c7fcb9b301a5298c2d26366d5bca7632a396fc23e2745ccc0d1a11509b32acac624099ba8ea565003bf0b18da4c80498926422ce1b4077e1631b81061cc80249e0e635375321b0d067f26919a551b22a63f8ba572f66e4cd6324991662d198c4b264451b19218074073b9879f72d1066a1289c7d4e5b9d80d86133f8f062ce8d78256484b1e6d2b15aa4e4227237a44c6d2fb0b0c7a163d8b440b185a5e15e0e645d11398c8cc31f380858a8d625d1139861e446) (pS 42 (pS 39 (pC 22374 10 0x6980b686250f7d5b1669aa7fa0990bde6313e24a99863579cdbc4ec029546368c27f5050618772d5d383141f101407be9d8bdce5e69c83613fa099cbde6313cb34b4424c322bce6de27048b31932f84598c3ca2c5f09688c9864579cdbc4c800a5d807845f542761618cd163f85a6dcd40e644754cadd41fb6c581c414db6ae2878c68282d4c2c316dbd26283e2e1993b4a2c5ee0572a494b4f62b28fc4f58d8bc94188644a361365e7376c4e0361e9ab66a7b15947e26ac6c5e4a0c432251b09b3b3b6e5f701b0f4f666d40052521b6b1e9d38046a6385a558d3028837431307bead8b34d441b318269a3df62c35b1f58d354ff413217bcc625b4d36290399113bb759d30f3db40c4d32ca99a5162c15c7d51c8c6d1cefea0a1b30b0c5ab7d26283e34d99b3f4e0b1e6eecde24a99863579cdbc4c9cb54e2331287beade5b63f348b30932f84598c3ca2c5f072f34e41b09fd04ce5ef3189e52d10930c8af39b78991663265f08b31879458be1825a23261915e736f132002976e349995b19a2c5f0b4919a44a36129627161e4fe3c1e4d7516699b7e63134ab36910399a2cfb34c1fd6b0f13fc463bd300c6841a0c1657d6a87806a2dce3334b0ca7f26dbd26283e2e1993b4a2c5ee057365e) (pC 22375 10 0xb6a787548d6139fc942272243aa5cbce6edade7b52d7c3aa36b09cfe4b320c19ea933b36d6f2fb1ed80052526eba7008d0c70aa4078cd4146b450d3a2c2a46686c348589e4fe2c579a16fc1d98c7692a49198040a55953e6766184cfe3c1ea2c7a112a90630aa4b85b53c21a4ac6c5e4a11391210d2e5e7376c4f3da810350add44e3a6fc2c62549780f1a97b9911ad39561d1a00d41684a434b58d8bc9014b8ce7474e011a18e15496be10d1d6362f25060cc3499d9db72fbcf6c298509c60a56385527c66014e024dbe22ba673008d6c70bd89a92551b1c1882673185628d8e024c413398c2b2c6a78ba222523b630b0c5ae3520c13625596909d53b9879e0f5163d0895483185527e5af8434758d8bc9418330d267676dcbef3db08d9e4bb6b9b0929c2c61548a5b36ad3b0935316fd1625a199f0b6a78434958d8bc9422722421a5cbce6ed89e7b52d7c21a3ac6c5e4b320c1986933b3b6e5f79ed80838856ea271d37e16312a4bc0293515750d3062c2815b213ba229398c2a92a668b0508754ef5ab718d80c764d18d41684a6b4b99f6ab8926c84d288a4c1630aa4cc528304925434e539da26ab3f8f26c84d289c60b185527c06ca0d2b7a9df5c734a8e0c6e2f2c389fc7c09b215d289c70b185527a605856)) (pC 22647 9 0xc51b106d34c41338c61596203c5d111291d58c2618b5af8794614f84c6259634232cc2a9332e32c5378f22d88f5031da4a6f342df83b30c7692a459ab76383d8aeab3a53e15430966154971f9379a16c9794c131c3a482040af743b31b6131895258cd3af0c5b0a299283098c4fcb0ebc26b067a718c2fcb2168418c2a94231602445206e176809e15a7e31ea815b21d7860c47a8498c2e6fb25db5cc04cd4f8c6254a1170eb62c069b45295af6a7e9c131e89d6c5809114b1ad5fc069f8c7a2d5f2ad9d7860cf4c3185229662b9b092982630aa508bc9c83067ca44b6693ec2618f6efc9bba3b5a615c2a900a5c68796862dc26312ddf93774452618c2a920c19f2912d9a4fb09863ca6102118c94c70aa4f8b041993485e52b324c595238c3d327b25db5cd34433b53e31895210d067910090f14069d8c368fe4c43c0c459855210df05d8b015dbec8729a7614865d80c7f26fa859c80dcaba0c49bca7305c4c3c8fe3c43f408c8b0aa504b0909cd883067ca44ad693ec2618f27866944c304c6154b3725dbaac6514c51a9f18c6a73364678ba22959fab184c31607136700ac19567a9098c2a8612cc2a93d30678ba228d90ed7ac618b03b6700ac19567a80a5c26312a184b30aa4f4ac419864865794876a2b4cc2618f50c25985524e48cc332bca4300d3b1862b1fc790661921794acc96299951864d39908108c14a638552585c5a))) (pS 34 (pS 39 (pC 6007 8 0x4249280649bcbe9c0752fb84e82d57019ff5fc15be7875391ded4252f095e1d344b7266f5ab460a2e131d26c4850f0b116a133c2c43ea8e60674a131d24b35b16746bc12b2424c79b0cb0a4830e640124de715013a0b55c067fa4c77a7e0adf3c3a9c8ef6a129784af0e9a25b9337ad5a30517098e936242878588b5099e1621f5473033a5098e9259ad8b3a35e095921263cd86585254) (pS 35 (pC 5974 3 0xca937a5a405ced1b0b0c7a163d8b440e30b490b1ec4ba2250b0c3c8) (pS 42 (pC 6007 9 0x195263593246768d9863dd0a71b09565098c2dc8a6ab8244c4c26313675c8853d182630b600d7b812157e512631b0cb5131a058c630b116a3d9f7824098c2c42c2932a4c6b2648ced1b30c7ba151b61204c616e45355c12262613189b3ae4429e8c13185b006bdc090abf289318d865a898d02c6318588b51ecfbc1204c6162161495995263593246768d9863e041584e9476b4e2b85b0962af58e8a7a384c616d1a058c630b0cb0a4ca931ac99233b46cc31f124558782bdd1d40c61626340b18c615614a2108992a564de0c9ba990d86833f8fb555853cc74a31857db539819d291e131895852885e) (pC 22391 11 0x65498d64c919da36618f7429c6c255942630b612dccdf053d1c2b3098c4d8035ee04855f94498c6c32c29584b85c936531c2d8435009b6624dbc9ea463087c4da8b192ab58a7ce0a4e142be8a908612220c2a45bc126dac639a9744521a9d5862d81654ab0b926cc63856686b7ae6bb1cc535d11405861d67d735d8e6ba22758c3d906a5e9372a4424eb6a74b0f3ecfae39c94ee774868a6e931e6a92c432d2f32a49096f694273b46cab1eac9c48ee82e671d04b4858e1318912dcaacd3bd50e4784c6256148a5a4d63b750d3166145896952971dba8ed69c8315c4a92c94c0d6e4e3318e15f164d59be1e9431f23c4b4a8663352dd476b502b85525a5970abd62353d38c61543d9f7824098c2a92c332b44e8d08a8535c2631312455600ee98630aa4ca9110615719526f5441b2b560b9d85863e248ab01584f747503185898d02c6318558526a886549bdb53906cc5b9da069618fb555853cc74a31857db539819d291e13189585288)))) (pC 22631 9 0x65495152c4426aa7630c118f7141bd4067bc539cd1384e82cab80c7fd34e853cc3b1a72e9d163cd853cc3b1a427458f35614a431a1068382f16a368de54956f540ef3a930e11fe90ef6d64b59be1c779dd682847857c4acf480dc6836d88e9f0a9cb2cdf074b423bceeb414a3c2be2567a406e341b6c474f854e586e95a6e1bf6d25a8bda82c562af2458f959769b86fdb4a8bea11585df157922c9cc486cdd6634f85959721b4aa3b32f845a5aed8c3c9163d3a5a5218a9766a8b5a71563322c5ca49a542b19977845ad48ab199162d99c25660ac465096f1361bc62b11bf6d2f9e116b559a57c9b0da54416332ef08bda91563322c5c949e30532dfb69513a2bc9162e01c2cc69157ccdb9911d5495b0eb92b2f751ce49911d5415b399b62e56052edc693315b199162dc219199524b48434b54ec89a4bb1eb2d5a12484b4c0b4ec8984c308464d3a14f30ec69cba7458f3614f30ec6909d163cd58525654))))
  h (by decide+kernel)
theorem row {a q o k p v r i l j w c aa bb yy:ℤ}
    (site:C59 a k p v r i l j) (AA0:B9B a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (AFp:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0)
    (qq:a-a%2≤2*q) (ng:i=1→a+2*r< -1→a+2*r-2≤v)
    (aEq:2*aa=a+r-o) (bEq:4*bb=k-2*r-2*o) (yEq:4*yy=q-o)
    (pa:aa%2=0) (pb:bb%2=0) (py:yy%2=0):
    0≤3*a-4*k+8*p+v+17*l+4*o+32*((k+r-p)/8):=by
 unfold C59 at site
 unfold B9B at AA0
 dsimp only at site AA0
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=AA0
 by_contra! KG
 have f0:0≤((k+r-p)/8)+(-(bb/2))+bb+c+(-k)+((c+r)/2)∨0≤(-((k+r-p)/8))+(bb/2)+(-bb)+(-c)+k+(-((c+r)/2))+(-1):=OB ii
 have f1:0≤(aa/2)+(-aa)∨0≤(-(aa/2))+aa+(-1):=OB ii
 have f2:0≤(-1)+(-((k+r-p)/4))+(-(a/2))+a+r+c+(-k)+(p/2)+(-p)+(q/2)+(-q)+(5)*(aa/2)+(-5)*aa+(-2)*(bb/2)+(2)*bb+(2)*((c+r)/2)+(-4)*(yy/2)+(4)*yy∨0≤((k+r-p)/4)+(a/2)+(-a)+(-r)+(-c)+k+(-(p/2))+p+(-(q/2))+q+(-5)*(aa/2)+(5)*aa+(2)*(bb/2)+(-2)*bb+(-2)*((c+r)/2)+(4)*(yy/2)+(-4)*yy:=OB ii
 have f3:0≤c+(-k)+((c+r)/2)+(-2)*(bb/2)+(2)*bb∨0≤(-c)+k+(-((c+r)/2))+(2)*(bb/2)+(-2)*bb+(-1):=OB ii
 have f4:0≤a:=OB a0
 have f5:0≤j:=OB jj
 have f6:0≤(1)+(-l)+(-j):=OD ll jj lj
 have f7:0≤p+(3)*l:=OB pl
 have f8:(0≤(2)*c+(-k)∧0≤(-2)*c+k):=OB ck
 have f9:(0≤(a%2)+(2)*(p/2)+(-p)∧0≤(-(a%2))+(-2)*(p/2)+p):=OB ap
 have MX:(0≤(2)*(q/2)+(-q)∧0≤(-2)*(q/2)+q):=OB qo
 have Pt:(0≤(4)*((k+r-p)/4)+(-k)+(-r)+p∧0≤(-4)*((k+r-p)/4)+k+r+(-p)):=OC eq de
 have ZO:(0≤(a%2)+(2)*(a/2)+(-a)∧0≤(-(a%2))+(-2)*(a/2)+a):=OB a0
 have Mv:(0≤(2)*((c+r)/2)+(-c)+(-r)∧0≤(-2)*((c+r)/2)+c+r):=OB cs
 have Qf:(0≤a+r+(-o)+(-2)*aa∧0≤(-a)+(-r)+o+(2)*aa):=OB aEq
 have Rc:(0≤k+(-2)*r+(-2)*o+(-4)*bb∧0≤(-k)+(2)*r+(2)*o+(4)*bb):=OB bEq
 have TZ:(0≤q+(-o)+(-4)*yy∧0≤(-q)+o+(4)*yy):=OB yEq
 have OO:0≤aa+(-2)*(aa/2):=OB a0
 have W8:(0≤(2)*(bb/2)+(-bb)∧0≤(-2)*(bb/2)+bb):=OB pb
 have MQ:(0≤(2)*(yy/2)+(-yy)∧0≤(-2)*(yy/2)+yy):=OB py
 have Ko:0≤ i:=OB ii
 have Om:0≤(2)*v+(8)*l+a+(-i)+(-8)*j:=OB ch
 have RF:0≤bb+(-2)*(bb/2):=OB a0
 have Uw:0≤(8)*((k+r-p)/8)+(4)+(-k)+(-r)+p:=OC eq de
 have VQ:0≤(-1)+(-3)*a+(4)*k+(-8)*p+(-v)+(-17)*l+(-4)*o+(-32)*((k+r-p)/8):=OB KG
 have Xt:0≤o:=OB ho
 have PA:0≤yy+(-2)*(yy/2):=OB a0
 have Vu:(0≤(2)*(aa/2)+(-aa)∧0≤(-2)*(aa/2)+aa):=OB pa
 have Z9:0≤(-(max 0 (-(a+2*r))))∨0≤(-a)+(-2)*r+(-(max 0 (-(a+2*r)))):=OB a0
 have f29:0≤(-1)+((k+r-p)/8)+(-(bb/2))+bb+c+(-k)+((c+r)/2)∨0≤(-((k+r-p)/8))+(bb/2)+(-bb)+(-c)+k+(-((c+r)/2)):=OB ii
 have Qb:0≤v+(max 0 (-(a+2*r)))+(-4)*j+(4)*l:=OB v0
 have Rm:0≤l:=OB ll
 have yQ:0≤(2)*o+(2)+(-a):=OB size
 have XJ:0≤(max 0 (-(a+2*r))):=OB a0
 have Zc:0≤v+(-k)+(-o)+(-2)*r∨0≤v+k+(-q)+(-2)*p:=OB u1
 have Xc:0≤(-a)∨0≤a+(-1):=OB ii
 have WH:0≤(-o)∨0≤o+(-1):=OB ii
 have ZC:0≤k+(2)*l:=OB kl
 have kG:0≤(max 0 (-(a+2*r)))+a+(2)*r:=OB a0
 have tH:0≤(2)*a+(4)*r+(-q)+(-v)+k∨0≤(2)*a+(4)*r+(-k):=OB v3
 have f40:0≤q:=OB hq
 have f41:0≤(-1)+(-((k+r-p)/8))∨0≤((k+r-p)/8):=OB ii
 have qG:0≤q+(2)*p+(-k)+(-v)∨0≤q+(2)*p+(-2)*k+(-o)+(-2)*r:=OB u3
 have XW:0≤q+v+(-2)*k∨0≤q+v+(-k)+(-2)*a+(-4)*r:=OB v1
 have f44:0≤o+(2)*r+(-v)+k∨0≤o+(2)*r+(-q)+(-2)*p+(2)*k:=OB u2
 have Sc:0≤(1)+(-a)∨0≤a+(-2):=OB ii
 have f46:0≤(1)+(-o)∨0≤o+(-2):=OB ii
 have Oy:0≤(2)*k+(-q)+(-v)∨0≤k+(-2)*a+(-4)*r:=OB v2
 have ZE:0≤(2)+(-a)∨0≤a+(-3):=OB ii
 have Sp:0≤(2)*q+(-a)+(a%2):=OB qq
 have f50:0≤(1)+(-(a%2)):=OB a0
 have f51:0≤(-l)∨0≤l+(-1):=OB ii
 have f52:0≤(1)+(-q)∨0≤q+(-2):=OB ii
 have f53:0≤(4)+(-a)∨0≤a+(-5):=OB ii
 have f54:0≤(3)+(-a)∨0≤a+(-4):=OB ii
 have f55:0≤(-1)+(-((k+r-p)/8))+(-(yy/2))+yy∨0≤((k+r-p)/8)+(yy/2)+(-yy):=OB ii
 have f56:0≤(-1)+(aa/2)+(-aa)∨0≤(-(aa/2))+aa:=OB ii
 have f57:0≤(-1)+(-(v/2))+v∨0≤(v/2)+(-v):=OB ii
 have f58:0≤p+(-4)*j+(3)*l:=OB pj
 have f59:(0≤(2)*(v/2)+(-v)∧0≤(-2)*(v/2)+v):=OB ev
 have f60:0≤(1)+(-(v/2))+v∨0≤(v/2)+(-v)+(-2):=OB ii
 have f61:0≤(-q)∨0≤q+(-1):=OB ii
 have f62:0≤(2)+(-o)∨0≤o+(-3):=OB ii
 have f63:0≤(6)+(-q)∨0≤q+(-7):=OB ii
 have f64:0≤(3)+(-o)∨0≤o+(-4):=OB ii
 have f65:0≤(2)+(-q)∨0≤q+(-3):=OB ii
 have f66:0≤(4)+(-q)∨0≤q+(-5):=OB ii
 have f67:0≤(-(max 0 (-(a+2*r))))∨0≤(max 0 (-(a+2*r)))+(-1):=OB ii
 have f68:0≤(-l)∨0≤(-(max 0 (-(a+2*r))))∨0≤v+(max 0 (-(a+2*r)))+(3):=OC fl ll
 have f69:0≤a+(-(a%2))+(2)*l+(-2)*(max 0 (-(a+2*r))):=OB fj
 have f70:0≤(a%2):=OB a0
 have f71:0≤k+r+(-p)+(-8)*((k+r-p)/8):=OB a0
 have f72:0≤k+(4)+(-2)*(max 0 (-(a+2*r))):=OB kr
 have f73:0≤(-2)+(aa/2)+(-aa)∨0≤(-(aa/2))+aa+(1):=OB ii
 have f74:0≤(1)+(-(max 0 (-(a+2*r))))∨0≤(max 0 (-(a+2*r)))+(-2):=OB ii
 have f75:0≤(2)+(-(v/2))+v∨0≤(v/2)+(-v)+(-3):=OB ii
 have f76:0≤(4)+(-o)∨0≤o+(-5):=OB ii
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf ((k+r-p)/8)) (.branch 2 (.leaf (bb/2)) (.leaf bb))) (.branch 4 (.leaf c) (.branch 5 (.leaf k) (.leaf ((c+r)/2))))) (.branch 9 (.branch 7 (.leaf (aa/2)) (.branch 8 (.leaf aa) (.leaf ((k+r-p)/4)))) (.branch 11 (.branch 10 (.leaf (a/2)) (.leaf a)) (.branch 12 (.leaf r) (.leaf (p/2)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf p) (.branch 15 (.leaf (q/2)) (.leaf q))) (.branch 17 (.leaf (yy/2)) (.branch 18 (.leaf yy) (.leaf j)))) (.branch 22 (.branch 20 (.leaf l) (.branch 21 (.leaf (a%2)) (.leaf o))) (.branch 24 (.branch 23 (.leaf i) (.leaf v)) (.branch 25 (.leaf (max 0 (-(a+2*r)))) (.leaf (v/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,f3⟩⟩,⟨⟨f4,f5⟩,⟨f6,⟨f7,f8⟩⟩⟩⟩,⟨⟨⟨f9,MX⟩,⟨Pt,⟨ZO,Mv⟩⟩⟩,⟨⟨Qf,Rc⟩,⟨TZ,⟨OO,W8⟩⟩⟩⟩⟩,⟨⟨⟨⟨MQ,Ko⟩,⟨Om,RF⟩⟩,⟨⟨Uw,VQ⟩,⟨Xt,⟨PA,Vu⟩⟩⟩⟩,⟨⟨⟨Z9,f29⟩,⟨Qb,⟨Rm,yQ⟩⟩⟩,⟨⟨XJ,Zc⟩,⟨Xc,⟨WH,ZC⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨kG,tH⟩,⟨f40,f41⟩⟩,⟨⟨qG,XW⟩,⟨f44,⟨Sc,f46⟩⟩⟩⟩,⟨⟨⟨Oy,ZE⟩,⟨Sp,⟨f50,f51⟩⟩⟩,⟨⟨f52,f53⟩,⟨f54,⟨f55,f56⟩⟩⟩⟩⟩,⟨⟨⟨⟨f57,f58⟩,⟨f59,⟨f60,f61⟩⟩⟩,⟨⟨f62,f63⟩,⟨f64,⟨f65,f66⟩⟩⟩⟩,⟨⟨⟨f67,f68⟩,⟨f69,⟨f70,f71⟩⟩⟩,⟨⟨f72,f73⟩,⟨f74,⟨f75,f76⟩⟩⟩⟩⟩⟩⟩
end Local77W


set_option maxHeartbeats 35000000
set_option maxRecDepth 16000
namespace Local77D
open ugQ
private def Xo:Lean.RArray Lh:=(NW 40 (NW 20 (NW 10 (NW 5 (NW 2 (NW 1 (WJ (Vk (OW (LA (LA (LA _q0 (Nq 2 1)) _r2) _q3)) (OW (LA (LA (LA (LA _q0 (Nq 2 1)) _r4) (Nq (-2) 5)) (Nq 2 3))))) (WJ (Vk (OW _r6) (OW (LA _q6 (Pk (-1))))))) (NW 3 (WJ (Vk (OW (LA (LA (LA _q2 _r3) QH) (Nq (-2) 1))) (OW (LA (LA (LA _q2 _q3) _r4) (Nq (-2) 5))))) (NW 4 (WJ (Vk (OW _r7) (OW (LA _q7 (Pk (-1)))))) (TL _q8)))) (NW 7 (NW 6 (TL (LA _q7 _r9)) (TL (LA (LA (LA (LA (Nq 2 2) (Nq 8 7)) ANZ) _r9) (Nq (-8) 8)))) (NW 8 (TL (LA (LA (LA ANZ _r6) (Nq 2 7)) (Nq (-2) 11))) (NW 9 (TL (LA (LA ARF ANZ) (Nq 2 1))) (TL (LA (LA (LA (LA (LA (LA (Pk (-1)) (Nq (-11) 10)) (Nq (-16) 2)) (Nq (-4) 1)) (Nq 32 9)) (Nq (-82) 7)) (Nq 25 6))))))) (NW 15 (NW 12 (NW 11 (WJ (Vk (OW _r9) (Vk (OW K2) (Vk (OW (LA ANZ (Pk (-2)))) (Vk (OW (LA (Pk (-5)) _r2)) (Vk (OW (LA _q2 (Pk 3))) (OW _q1))))))) (TL (LA _q3 (Nq 2 7)))) (NW 13 (TL _q0) (NW 14 (TL (LA (LA (Nq 2 0) (Pk 2)) K2)) (TL (LA (LA _q3 (Pk 4)) (Nq (-2) 11)))))) (NW 17 (NW 16 (WJ (Vk (OW _r9) (Vk (OW (LA _q2 (Pk 4))) (OW (LA (LA _q2 ARF) (Pk 2)))))) (TL ANZ)) (NW 18 (WJ (Vk (OW (LA (LA (LA (LA (Nq 2 10) (Nq 4 1)) _r4) _r2) _q3)) (OW (LA (LA (Nq 2 10) (Nq 4 1)) _r3)))) (NW 19 (WJ (Vk (OW K3) (OW (LA (LA K2 (Nq (-2) 1)) K3)))) (WJ (Vk (OW (LA (LA (LA (Nq (-2) 12) K3) (Nq (-4) 7)) (Nq 4 8))) (OW (LA (LA (LA (LA (Nq 2 12) ARF) (Nq 4 7)) (Nq (-4) 8)) (Pk (-1))))))))))) (NW 30 (NW 25 (NW 22 (NW 21 (WJ (Vk (OW (LA (LA _q4 _q2) (Nq (-2) 3))) (OW (LA (LA (LA (LA _q4 _q2) _r3) (Nq (-2) 10)) (Nq (-4) 1))))) (TL (LA (LA (Pk 1) _r7) _r8))) (NW 23 (TL (LA _q5 (Nq 3 7))) (NW 24 (TL (LA (LA (Nq 2 4) K2) _q6)) (TL ARF)))) (NW 27 (NW 26 (WJ (_qp (OW (LA (Nq 2 12) _r2)) (OW (LA (Nq (-2) 12) _q2)))) (WJ (Vk (OW (LA (LA (LA (LA (Pk 1) (Nq (-3) 12)) _q1) (Nq 6 8)) (Nq (-6) 7))) (OW (LA (LA (LA (LA (Nq 3 12) _r1) (Nq (-6) 8)) (Nq 6 7)) (Pk (-2))))))) (NW 28 (WJ (Vk (OW (LA (LA (LA (LA (Pk 1) K2) (Nq (-4) 12)) (Nq 8 8)) (Nq (-8) 7))) (OW (LA (LA (LA (LA ANZ (Nq 4 12)) (Nq (-8) 8)) (Nq 8 7)) (Pk (-2)))))) (NW 29 (WJ (Vk (OW (LA (LA (LA (Nq (-3) 12) _q1) (Nq 6 8)) (Nq (-6) 7))) (OW (LA (LA (LA (LA (Nq 3 12) _r1) (Nq (-6) 8)) (Nq 6 7)) (Pk (-1)))))) (WJ (Vk (OW _r9) (OW (LA _q9 (Pk (-1)))))))))) (NW 35 (NW 32 (NW 31 (TL _q4) (WJ (Vk (OW (LA (LA (LA (LA (LA (Pk (-1)) _r2) (Nq (-4) 7)) K2) _q9) (Nq 4 8))) (OW (LA (LA (LA (LA _q2 (Nq 4 7)) ANZ) _r9) (Nq (-4) 8)))))) (NW 33 (TL (LA (LA (LA _q2 ARF) (Nq (-4) 8)) (Nq 4 7))) (NW 34 (WJ (Vk (OW (LA (LA (Nq 2 3) _r4) _r2)) (OW (LA (LA _q3 (Nq (-2) 10)) (Nq (-4) 1))))) (WJ (Vk (OW (LA (LA (LA _q4 (Nq 2 5)) _r3) _r2)) (OW (LA (LA (LA (LA _q4 (Nq 2 5)) (Nq (-2) 3)) QH) (Nq (-2) 1)))))))) (NW 37 (NW 36 (WJ (Vk (OW (LA (LA (LA (LA (Pk 3) (Nq (-3) 12)) _q1) (Nq 6 8)) (Nq (-6) 7))) (OW (LA (LA (LA (LA (Nq 3 12) _r1) (Nq (-6) 8)) (Nq 6 7)) (Pk (-4)))))) (WJ (Vk (OW (LA (Pk (-1)) K4)) (OW ASB)))) (NW 38 (TL (LA (Pk 1) _r6)) (NW 39 (WJ (_qp (OW (LA (LA _q6 (Nq 2 13)) K2)) (OW (LA (LA _r6 (Nq (-2) 13)) ANZ)))) (WJ (Vk (OW (LA (LA (LA (LA (Pk 2) (Nq (-3) 12)) _q1) (Nq 6 8)) (Nq (-6) 7))) (OW (LA (LA (LA (LA (Nq 3 12) _r1) (Nq (-6) 8)) (Nq 6 7)) (Pk (-3)))))))))))) (NW 60 (NW 50 (NW 45 (NW 42 (NW 41 (WJ (Vk (OW (LA (LA (LA (LA (Pk 3) K2) (Nq (-4) 12)) (Nq 8 8)) (Nq (-8) 7))) (OW (LA (LA (LA (LA ANZ (Nq 4 12)) (Nq (-8) 8)) (Nq 8 7)) (Pk (-4)))))) (WJ (Vk (OW (LA (LA K8 (Nq (-2) 7)) (Nq 2 8))) (OW (LA (LA (LA AYH (Nq 2 7)) (Nq (-2) 8)) (Pk (-1))))))) (NW 43 (WJ (Vk (OW _r7) (Vk (OW K3) (OW (LA (LA _q2 ARF) (Pk 3)))))) (NW 44 (WJ (Vk (OW _r8) (OW (LA (LA _q3 (Pk (-4))) (Nq 3 7))))) (WJ (Vk (OW (LA (LA (Pk (-1)) Kj) (Nq (-2) 7))) (OW (LA AYn (Nq 2 7)))))))) (NW 47 (NW 46 (TL _q7) (TL (LA (LA _q5 (Nq (-4) 8)) (Nq 3 7)))) (NW 48 (WJ (_qp (OW (LA (LA _q6 (Nq 2 14)) _r5)) (OW (LA (LA _r6 (Nq (-2) 14)) _q5)))) (NW 49 (WJ (Vk (OW (LA (LA (LA (LA (Pk (-1)) (Nq 2 12)) (Nq (-4) 8)) (Nq 4 7)) K5)) (OW (LA (LA (LA (Nq (-2) 12) (Nq 4 8)) (Nq (-4) 7)) AXq)))) (WJ (_qp (OW (LA (LA _q6 (Nq 2 15)) _r1)) (OW (LA (LA _r6 (Nq (-2) 15)) _q1)))))))) (NW 55 (NW 52 (NW 51 (TL _q9) (WJ (Vk (OW (LA (LA (LA (LA (Pk 2) K2) (Nq (-4) 12)) (Nq 8 8)) (Nq (-8) 7))) (OW (LA (LA (LA (LA ANZ (Nq 4 12)) (Nq (-8) 8)) (Nq 8 7)) (Pk (-3))))))) (NW 53 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (Pk (-1)) K4) (Nq (-2) 11)) _r1) _r2) (Nq 4 8)) (Nq (-4) 7))) (OW (LA (LA (LA (LA (LA ASB (Nq 2 11)) _q1) _q2) (Nq (-4) 8)) (Nq 4 7))))) (NW 54 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (Pk (-1)) K8) K3) _r1) _r4) (Nq 2 8)) (Nq (-2) 7))) (OW (LA (LA (LA (LA (LA AYH ARF) _q1) _q4) (Nq (-2) 8)) (Nq 2 7))))) (WJ (Vk (OW (LA (LA (LA (Pk (-2)) K4) ANZ) QH)) (OW (LA (LA (LA ASB K2) _q0) (Pk 1)))))))) (NW 57 (NW 56 (WJ (Vk (OW _r8) (OW (LA _q8 (Pk (-1)))))) (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (Pk (-1)) (Nq (-2) 11)) _r1) _r4) _r2) (Nq 4 8)) (Nq (-4) 7))) (OW (LA (LA (LA (LA (LA (Nq 2 11) _q1) _q4) _q2) (Nq (-4) 8)) (Nq 4 7)))))) (NW 58 (WJ (Vk (OW (LA (Pk (-1)) K5)) (OW AXq))) (NW 59 (WJ (Vk (OW K7) (OW (LA AeA (Pk (-1)))))) (WJ (_qp (OW (LA (LA (LA (Nq 8 16) _r3) _r1) _q5)) (OW (LA (LA (LA (Nq (-8) 16) _q3) _q1) _r5))))))))) (NW 70 (NW 65 (NW 62 (NW 61 (WJ (Vk (OW (LA (LA (LA (Pk (-1)) K4) K3) _r1)) (OW (LA (LA ASB ARF) _q1)))) (WJ (Vk (OW _r9) (Vk (OW (LA (LA ANZ (Nq 2 1)) (Pk 1))) (OW (LA (LA (LA _q2 K2) (Nq (-2) 1)) (Pk 2))))))) (NW 63 (WJ (Vk (OW (LA (Pk (-2)) K5)) (OW (LA AXq (Pk 1))))) (NW 64 (WJ (Vk (OW (LA (LA (LA (LA (Pk 1) (Nq (-2) 12)) (Nq 4 8)) (Nq (-4) 7)) K4)) (OW (LA (LA (LA (LA (Nq 2 12) (Nq (-4) 8)) (Nq 4 7)) ASB) (Pk (-2)))))) (WJ (Vk (OW (LA (LA (LA (LA (Pk 4) K2) (Nq (-4) 12)) (Nq 8 8)) (Nq (-8) 7))) (OW (LA (LA (LA (LA ANZ (Nq 4 12)) (Nq (-8) 8)) (Nq 8 7)) (Pk (-5))))))))) (NW 67 (NW 66 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (Pk (-3)) (Nq 2 12)) (Nq (-4) 8)) (Nq 4 7)) K3) (Nq (-2) 1)) K4)) (OW (LA (LA (LA (LA (LA (LA (Nq (-2) 12) (Nq 4 8)) (Nq (-4) 7)) ARF) (Nq 2 1)) ASB) (Pk 2))))) (WJ (Vk (OW (LA (Pk (-1)) L9)) (OW Ae6)))) (NW 68 (WJ (_qp (OW (LA (Nq 2 17) _r3)) (OW (LA (Nq (-2) 17) _q3)))) (NW 69 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (Pk 1) K2) (Nq (-2) 12)) (Nq 4 8)) (Nq (-4) 7)) K3) (Nq (-2) 1)) K4)) (OW (LA (LA (LA (LA (LA (LA (LA ANZ (Nq 2 12)) (Nq (-4) 8)) (Nq 4 7)) ARF) (Nq 2 1)) ASB) (Pk (-2)))))) (WJ (Vk (OW (LA (LA (Pk 1) K2) _q6)) (OW (LA (LA ANZ _r6) (Pk (-2)))))))))) (NW 75 (NW 72 (NW 71 (WJ (Vk (OW _r4) (OW (LA _q4 (Pk (-1)))))) (TL (LA (LA (Pk 1) _q4) K3))) (NW 73 (WJ (Vk (OW (LA (LA (LA K2 K3) (Nq (-2) 1)) K4)) (OW (LA (LA (LA (LA ANZ ARF) (Nq 2 1)) ASB) (Pk (-1)))))) (NW 74 (WJ (Vk (OW K6) (OW (LA AY3 (Pk (-1)))))) (WJ (_qp (OW (LA (Nq 2 18) _r4)) (OW (LA (Nq (-2) 18) _q4))))))) (NW 77 (NW 76 (WJ (Vk (OW (LA (Pk (-2)) L7)) (OW (LA AkQ (Pk 1))))) (WJ (_qp (OW (LA (LA (Nq 2 19) L9) _r1)) (OW (LA (LA (Nq (-2) 19) Ae6) _q1))))) (NW 78 (WJ (Vk (OW (LA (LA (LA (LA (Pk 1) (Nq (-2) 12)) K3) (Nq (-4) 7)) (Nq 4 8))) (OW (LA (LA (LA (LA (Nq 2 12) ARF) (Nq 4 7)) (Nq (-4) 8)) (Pk (-2)))))) (NW 79 (WJ (Vk (OW (LA (LA (LA (LA (LA (LA (LA (Pk (-1)) _r6) K5) _r4) _r2) (Nq (-4) 7)) _q9) (Nq 4 8))) (OW (LA (LA (LA (LA (LA (LA _q6 AXq) _q4) _q2) (Nq 4 7)) _r9) (Nq (-4) 8))))) (TL _q6))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c Xo):False:=
 A0y c Xo 0x1c3e280c3080305044841c5080273046800604702c0e28280c44280e04441c881c6604462c82203628228069806880671c52806680658064203880638062202680618060805f3c7c1c0a801e0c2814041c56805e006c185f805d805c805b805a24648059202a80588057805680558054205c8053805280518050804f804e804d804c804b804a804980483038804780460424804580448043804280418040803f803e803d083e803c10008005803b803a800d8039803808288037803680351028206e803438588033803280318012800b0854104280103c608030282e28501c26802f802e1c36802d8011802c802b184d802a08408029802880268025800e80240463802380088007047880221c5828362810306628240c5680218020801f081e801d801c800430520c04801b0c22801a180e0c42145c2c1080198018801780098016801504220c1c80148013344830263c720814800f08041c54800c20563032041480032866800a20080018142c103c0c16241e083300041c5a1c062814243a28208002800024142c5408328001044e0438240a041018022c242c300434184a 0x20cc21cb4690106810e4611984b0584a815c4199c41000000001618a82100000000040a8c050000000016188425000000000e038c17000000001205a00900000104c611904300000000021ab469000008024e15a881000000000419846900000006c6029043000000000c258435000000000419ac4100000716cc258c57000000000a168c050000000002088c43000000000419800500000612d4268411000000001612b47900000000021a801900000000120a984b00000000000d8805000000000419b4690000001b4602902300000000042084690482a612c41a0435000000000414940500000a0550049c2b000000001612a82100000207d819a815000000064202a811000000000208880500000701d015844f00000b0944199c41000000000e03984b00000701c419a041000361014811ac1100000000021aac2500000a19cc258439040ae716c420b03300000600c60b8464000008024c25945f00000d125410984b0000000004068411000008024e03ac270301e5180402841100000000062b882900000a0850049c2b000000000e03b859000000001612a815000000000c25902f000008024e2da867000000001618a815000000000402b03300000000000ca81b000000001412a43b00000000120a883400000000102b9c0700000612d426806d0000000002128c2300000701d0158435000000000c25a82f00000b0c4c25a84d0000010e5412980300000000000c84050000000012059803000008024208b0350406e10e56089803000000000c258463000000000c25a84e00000308c41a10430000000010049c55000000000c01946000000000102b9c5b00000701cc25a80f000000001205984b000000000419ac1f00000000040ab033000000000e03942d00000000000c880500000902cc2588340000000646029043038b6e164c25942d00000701cc01a80f000000000c01a84e00000000040fb033000000000419a0410000000010049c5b0000090ece05a02b000000000c25843900000000160898030000050b44198c050000000004199c4100000000120588340000000014129803000000000e2db859000000000c01a80f000000000c25a84d000000000c2588340000000004198c05000000000c25a80f0000000010049c07000000000e03a02b0000000010049c2b
  (pS 0 (pS 1 (pS 2 (pC 16708 8 0xc4efb9eee8371260ce17ce2b2a290906cec15268b37fdc5422120d9fad3e4e085585f0cf167f371508a1069f27d471c178c241b2a70a0ae382a290906cec1527c33c7158ca50660a93ea6277dc141b54499385a6277dcd3c21db3270b46dc2d631a70a6) (pS 17 (pC 18005 13 0x35e2acd39894a961e47b9afe49296985a1f4a731154c2a95225936368b8212b0af0c85dc2bca548964d8da2bd729cc44530af0c85dc2bca0280c96b419cc47530aa602ee1544ad8b58da2fcda025ab1909c2f5a256422a2a506cc1a3258b24b844928320b99637c7afce32ef0b439989634b0aa68972bf20a834c4a91a6d9c735890641432c6a87180d3fb1152c2a56c5ac6d17e5301770aa46909b7e019ad02418e995389ea34752341c8f1b937420dab2a6f1b6941b4c3e06c5547258795cfa4a88a614926149412726ea448e99389a2691b70b58c64e146) (pC 18021 13 0x1af15669cc4a54b0fe3d80dd6e0d9542e4f8241b1d5975309c2a9a59b83f904a29a05d05f0aa3f64aa2ea8618b354c4e35405438ff0b5ad4613854ad8b58da2fca36e0b563209c2a8497089250641729637c7aee7195bc2d0e66258c96154d12e57e415054c4a91a6d9c73589064142963540509c2d6b41408e270aa46a8e0b69fe8411201718d4ea4e3544ad8b58da2fd1a3a91a0e478dc8dd0836aca9bc6d4184bdd49215850f24da61f0362aa392c3924c292824c04e153b499a87cc078858ca270bd49a36e16b18c4e146))) (pS 33 (pS 34 (pS 35 (pS 36 (pC 4449 1 0x2e614d85) (pS 39 (pS 40 (pS 26 (pS 41 (pS 10 (pS 42 (pC 18278 12 0x183ec369f9d26613853ef978716d44628c3a69d67dd8e2e8d103424750f215f85b09a01883e14fb4da2fc673718a61534953341f1f6637a12a1c36dc1ba2eb220c456721f1341b4781e57c87c6a20879c16212c3e4d8b279a42ec3a69d68b8b6a2e8e45011d872de53502dee2bcdb904587b035b3711a21b2875659b8b4d00c41f0ad820c611b85d8a7738135e46797c4ea3677a9b4919b0e902b84c4230ba11663ce0b10961f26c593cd21761f31e705884b0f93626ba59142a3cbcc894268b6118c3e174328ceb9eff3c5adfd41461d34ebc5512726828a51e3f569b951c4bcf5091345b08c61f0a662ca360c468d730761d204ceca3f919cc2e0f55ec4bb0b61c56) (pS 42 (pC 18278 8 0x7ada29776e816ff51c272a312c5bc857e16c06cadabba34ecc11f0ae0963bb1b5b076e3854c4627d47603a8d9506d537e220772c4b0c2de42bf0b61c28b157a219bc719984e14abb1b6a7d3830961c2b84c4230ba2c8b4783f8b9f4e530ae2c398668349be926711853ce0b10961f962c9e690bb0f9acc5946c188d1af3d9c330e8af8702c7685264b0dbca6e0701ac398b7414a6ce832f893ce0b10961f9626ba59142a3cbcc1acc5946c1949523e7651fc8ce61703844a2b04) (pC 18278 13 0x1caa1e079518962de42bf0b603745d644188ace43e268368f03caf90f8d4410ab954cfc0eaf0a4365490dd175910622b390f8948dd446bb8ccb5b796589f4510451caa1e079518962dc4bb78f0d9944e14f382c42587e58b279a42ec3e66ac23107c2e87e2e7d214c2a47019c4bb78f0d9944e146b66e23443650eacb371631846e1760570988461745075e1dd288953c63713a8885867d9904617819a436297aceabad2cf09cd6c86a312c78570988461740c611b85d8902403107c2b5611883e1743f173e90a6152386c19104e588ebb5bc00550125873ce0b10961f962c9e690bb0f98332f28ec0751d4dfd5e14912c3a2be0f45a3f755c4a50545f23ba64f331651b0652548e9115f0e058ed0a4c961b794dc011c1e60eac7b5144b0fcb11d1540ddadc668092c3f2c4d74b228547961904301f5fecb6a9bf950708ae606d8ec77974b0e6ed59eccd15ab08c41f0a18cc5946c188d1af3d9c330ef8702fd47d294de4e6be5fd1c090238cc8943c857e16c56))) (pS 10 (pC 5905 1 0x3282a069b87) (pS 10 (pC 18278 11 0x15225c08c3e151b50d83ca8c4b16191330c565d8675d46c408ee7d958963d23d729cc44298546d4360f2a312c5863dcaa18c8f2a312c59e258eec6d41406415312a1fbb9d1758aca270a068ebb6132be43e3516b859b88c43a52cce5dd61635b3711a21b2875659b8b05669ab9274a2260cdc6b17a9118b73bd4fa6abad2cd89aaed24b1690c376a8cde14cc5f0a366f75575a59a4bb0e91c0570988461740c611b85d88a35b93ba147e11f128a35b93ba1430923f9a78b46b748806454e7d1de59ea587376acf6668b60530dc42585a89a138b51ab08c41f0a191330c46f0a91c36ac13d57b12ec2d8) (pS 10 (pC 18278 10 0x2a44b81187c2a36a1b079518962d1bc5cafc450a8f2d47aaf625d85b01966cfe298c761566cfe858a62251b854410cb221f854982115853d7a4aa2a192e54c4e27d76302dfea22193e546258b790afc2d80900c41f0ad83656d5dd1a76608f85701966d65d86eb7391952166be1b2712a166ce2ea22325af0702486c24f92b3642c531128dc299644ab0a911043d6d2c8d0616a64acdc1ce58e2ea713854d3ad436132a312c5a69d78b95f8aa151e5a82de502dfc33e6dbb391c2d8c959b83a162988986e1421b25646830a91154) (pC 22374 15 0xca1a4aa27bd1886c4096185e895461d3b2f4b03dfa32f329a8ca4b1f0e9c84f47dba8b2f480db6919c2c4b17d104301baffe56554de027a901acca4b16ebd57b12ec2d850cbd21acd13d8938961d76d3b1410d3f4a6b5285875d01e8d8e17956092b1a0c56151b50d83ca8c4b1619e42bf0b612bb9d1758aca270a068ebb6132be43e35104d4aa66839988c14b2c275a2eb2206456721f13a4cdd446e4a59627cd4411422f2e2da8ba391654066f4dc8ef3e84731d90c88284ec6cdc4681d3066e458b1ad9b88d10d943ab2cdc5a2b4d0b5335788ca9b8a62f50570988461740480620f856c31846e176060943998e62212c2938298a1e82878c3e2723122ec67f840f0e56171daa3d3441947aaf625d85b0442c33ecc8230bc19685a473718c81876ac23107c2867159f33ed5019eef7260db89c498fbe516ee2da9caa30a0c5bc857e16c6e7cc36e745515984e1426a55336541e9609025c1725b87a321f80c30a0cd4d08a073b1a0c561786b0a220961cd9dea6d2466c385709884617466d0ca33ae7bfcf16b7f50518746f1484db4528c9c9b3f559518962d4198b28d83292a47099d947f233985c1eabd897616c380d59214))))) (pC 5393 1 0x197563d262232587)) (pC 18278 10 0x1e3d92d044dc3f6c0d0c8810b370ec7de826623292c3862952e5c08c3e16f41331194961c360845614f069c826322a5292c39e292a42bde9d943e16e30547ebb4e52d0c38fbddaf718081c72d189f9eaf4139f5c54852587f57a09988ca4b0e18a34f6e86149d43bcf281a72098f64292c394334f6bb4e42d0c32316902bed108c2f8)) (pC 18278 2 0x1acfdfa4c60512c3f76fff128c2fe)) (pC 14455 4 0x2eb85dcc612c3c36b811953784aba8423d365334f80f02a0b0e4929f83c481858280))) (pC 5393 1 0xd1cabc331296587)) (pS 2 (pS 17 (pS 35 (pS 40 (pS 39 (pS 10 (pC 14166 13 0xe25dbc786cca4e1434e4131ec852587a0da3c0f37c8f8d52ce47b1104b0e41d67030d903ab2cdc59ad361a5e6d3322280a8c6b1690159cd5c93a5113066e358bd4430ef3eec8de1742618c26e1760480621f0ad584621f0ba1f8b9f48a6152386d59a06712ede3c3665270a1a72098f64292c3a96723d88825873ce0b10961c9c6135d2caa151e5e64cd0306a661bc8bc88307cc723e35743583894145305c61e961cddab3d99a2ae84fce3745ea8ea0682c70a1975c3f918798549cab38501a72098f64292c3d8d3c506ed949c2dbc5a0e3bb08f6240961ec55b0ea7d3830961ecc5816fa4995bc2b84c15c262230ba2c35b8686146257435838941f229cdb0ebb630fe481e6179386d59a540d3904c7b214961e8368f03cdf23e34b483391ed4512c390759c0c3640eacb37166b4d86979b4cc88a02a31ac5a4056735724e9444c19b8d62f510c3bcfbb23785d03184dc2ec4c9a01887c2a68b6118c7c2e87e2e7d2298548e1b5669e2af6633211524bd2a02a30e5a419c8f6a28961c992c26ba59542a3cb4d9975043fb1240de4f0919c2c4b169a2d84631f0abae1fc8c3cc2a4e4e1454) (pS 10 (pC 4449 1 0x521f2c96dce98670ec347138d) (pS 10 (pC 18535 10 0x4a90af7a7650f85f6ce1f8bd701ae6dc8c50c3fb60386e2a59927a399b0f09bd8841f71589667abd04e5eb8a90a25877abd04cc46512c38301a3aed84caf90f8da91cc50240f857ac73a4df485f0a3d7a325da88270b634c65b31d76cc270aa89a138aa83c35b3711a21b285ab2a6e2c6308dc2b65075e1dd288953c63712d41201883e15b5bbc6e23470f4a2272a6e51ac59c1b05709884615a0885867d9904615c01958d0de9886424624c25ee8294d99065f13c3585110258744f7bd4d040a6e1dc3bcc14044d856844c345b99708dc9c67b2c4f9a70cdc3585110258705e6ce9645094796cc89868b605beb0d95f13893828063424) (pC 18278 14 0x109ec492bb3961ca70e52713899ec4a0a29433e148da7b0d72168c2f0d6144412c391b4f71b2173c2aeda68fd74fd47d415761d7407a36385e4e33340d580d1d76c2657c87c6d0f873041f4c5f0b7a09988ca4b0ea59c988882587e1ac2888258720f5335443650eacb371631846e17610c3bcfbb21bc2e8cd41d78774a2254f18dc4ea218749a71c9329bc2f04cd02403107c2b65db4d1fae9f8765b414d61dab08c41f0abae1fc8c2e615272701ab1459b3fa162988946e14cb221f854982115853cb3642c531128dc299644ab0a92da591a0c2d4c959b8381c40de2174478ca406be271350f14)))) (pC 4401 1 0xd11704ec8f85)) (pC 18535 5 0x1d3a6ef223989528d84b166e9d0c47157d61d29d8bb0963cdd3c188e2b4db0e134ec165d944b1e9c4929f062518588e1170bb990258706)) (pC 5393 1 0xd1cabc331296587)) (pS 10 (pC 18278 10 0xe25dbc786cca270a5a419c8f6a28961cabb4dcd7001551c4b0e4e30b279a52ec3e64c1977d80d60e24c258726b45bb211c2d2c39bb567b33455d09f9c6e8bd51d3951c286acbae1fc8c2e6152727040d392d1d75c69c7b414961ec69e28376ca270b62d20c74564339c204b864bb0e62dd0529b3a0cbe24f382c425872718593cd29761f306b317c205d3652f85709ac35b8643091895d0d60e2507c8a736c3aed8c3f9205cc2f270dab34a9e4d07565ac382115125e956185872aed3735c00554712c393258593cd29761f3265d206f8e077f625025874d16c23187c2aeb87f230b98549c9c54) (pS 10 (pC 4449 1 0x1c642a89b6e74c33871389) (pS 10 (pC 18551 11 0x500a7825984b0e52f84e24e3e00530ccb330be1418c6986dce8bb6609c2a26137382a284e14179b30b7d945d8705e6c8179a51761d98cc582816fa517c29c032b123f7f5c2df641761dfbfac10cd28bb0f0065c88b46a6f81aabad2cd4170c38c610dc2b612485e0f66508c2b8708b8581025870645457d7c62cd30bb0e919c90bba88eb6710d0648ec5694ec30fbd04cc46512c3833f7f18a9454003eb6702099876c050246e317c2c6453d72a4e9b20be14e3e00530ccb330be1418d1413913d2b13bc294a25876955f8cd485575a59a42e187b163184370ad865915410471c93394615c138de9886422312a06599545ba0a6ce2f853431a602d98ebb6609c282957b202a9df661761c179b205e6945d876644c345b02df404d92f84e24e018e8907af464bb510270a71f002986659985f0a0a55ec8caa77d985d8705e6c8179a51761d99130d16c0b7d19364be1389382406b1a632d98ebb6609c282957b232a9df661761c179b205e6945d8766b02868b605be8c9f25f09c49c032a1c792014c332ccc2f85052af646553becc2ec382e4ec8179a51761d99130d16c0b7d19364be13893824541e) (pC 18551 8 0x175043fb1240de4d8919a1612c5ae80f46638572bac1d598a8a12c3c36b8121a5242e52701a6f19f4957cb2caef9bc0786c174149b872494de0f1206160a0286443029ad310e15394b3931510258752cd615440961c9c6164f34a2ec3b31335611881f0aba40df1fd892cd88c97612c5aeb87f2309cc2b9121c030a2cd9c5d444b5d07b9410d844f936d2c8c830aa992b3683b8ba88dc9fac27c95414))))) (pC 22647 15 0x109e94f36a3e09b940cd0e13894afeb85bec82ec3c36b811953784aba8423d394cf0789030b0501432ad81494221ec6a7257f59a15450961cc12a427e4253cda8a1b0390f3495f46028655b0293076748143846353890534025217f9594f1670b0df2451fbfae16fb20bb0efdfd60866945d87802488b8009485fda811748606f93a22d9b6c8741233d28aa0a9b850b160aa6c8e02136164014048dc62f858c924c861d92a8bb04579a68a09c89e94c4ef0a528961e445a4c008b80c14394be91b8d37a6219088c49a419a0ce721828101458be24d1413890501484487d8653c5c884ceb1594b84e24523491fb894f17bb19a8a0270a29a39578662528961eeb85dcc612c3b4b77c18d018794f831146162202eb85dcc612c399cbdd29e6d4407ac0c2870a2f91809116930022e03050e52fa46e353893d3218088fb0c08b98370a427a53cda8eb61372859a1c22713432ad81494221ec68a46e5601bf8b91419ac084a7ca5f48ec68a54b9702307c298cb90e90178149c8b0a4865b97aad90e894972524afad022751370d62e527925712361648154d91c0426c2c8028091b8c5f0b186f4c43211189924c8660ecbd087488c69a120f46923f7129e2f74640a2909c28f0a0290890fb0ca78b91099d62b29709c48a46923f7129e2f763351404e1451394118891b50d83c94612c5a378a42a24e4d8a40cca328962ca1e425f855806))) (pS 2 (pS 35 (pS 3 (pC 14182 10 0x2f41331194961c2745d6440c8ace43e240d1d76c2657c87c6a252ce4c44412c384e0759c08e9433722c590759c0c3640eacb371688d69b0d2f369991140d61d218749cd792643785d4430ef3eec86f0ba06308dc2ec4c1201883e15ab08c41f0ba1f8ba64a4a82a470dab34) (pC 22647 16 0x2eb075662a284b0f0dae0474854dc2559106108cbd4b9702307c2a778f6662504d26c174249b8786d7023a42a6e12ac88308465e85cb29ad521e9d9821f0a9c298210ac28a4e5b9a2bb53784b070fc333eab514848b2896187ce5be27186e65cd6198fb5c0a029b88b172d0dae0474854dc25588b0a6108cb81515e5b309996dad9d04dc3a7450c610dc2b63f7b23a2208e1599eb12e64a48829a0a02db73b31c494270a2989e0f97adc665089c28a0f6265df97ad8c80d52584e26c698cb6731a898270aa89a138aa83c669929905e93252820749649299e0f1206160a02eb85dcc612c3b4b77c18d018794f831146162200c6984dccc6a2609c2927a60844908f28be16a5cb81183e14c65b6cd7099293a0a48427b13ad84dc996687089c4d0b96535aa43c84c238514c108561453db32e4387f01150d7399b0feda15178e1f2edbb211e83249462f8984b34cc7559b7231430ea89a138aa80545796cc2665b6b6741370f15bd9088445c45ad9d0726e1ccbb02896412c29a59a663aacdb918cd87544d09c5546618c21b856c44c26e6638aca138524140521f2c26e4a3343d0c8e138d1409211dc1f2f5b8cce11385141ebd247e5df96325091c2713634c65b31d76cc1385544d09c5541e4e5022)) (pC 5393 1 0xd1cabc331296587)) (pS 35 (pS 3 (pC 18278 8 0xbd04cc465258752ce4c44412c3a3781bb740b7fa8b119518962de42bf0b61b45b95ad714a615c26691a9990e58ea66ca924bd2d1d75c69cc4e5258752ce4c44412c3911483490edc62a23c2e6a66959b45b9574ca066415c46a6643963a99b2a492f4b4845454ac40546258b52ce4c44412c3911483490ecac153c94cd2b7b98db908aba94e151876cda2dcaba6503320ae1128) (pC 18551 15 0xe9d377911cc4a946c258bbae1773184b0eca669780f02a230f01222d260414c2c88b2584cd1033a0a509c4929f06228c2c42e6126c2a4688b8276407c2d4b97aa333c2e46e9f88acf08ac4d0b976f1e04866c9b8beddd04be34930537310f35e053042158514b8c165f1a127f4e28c3dc665cbe4814f857c1426f7018496158914c04770a29c350154e050961ce87b86a32a9c0a12c38f48d612588692650947aa9e15f688230af051a351276407c290f49ba7f6509ac2d0e66258c4b0a295225936368b8210ac28f0c84770a3c295225936368af5ca73110530af5c894532819905281e1908ee147850e301a7f6228961453011dc28a5e80976a204e16de8d5150080f92984e26de8d98d230101db2a4942a2684e2aa1d256c5ac6d14f8d199f379bc4518534b26bb4a4f698518734b26bb492f6ccd1034a47280afb441185789a244e50)) (pC 5393 1 0xd1cabc331296587))))) (pS 35 (pS 40 (pS 39 (pS 51 (pS 26 (pS 31 (pC 4401 1 0x95b16b1b45) (pS 18 (pS 20 (pS 2 (pC 18278 7 0x690096921d6ab649a5048c4b6e072a299a20622801484b1db0d1c22ad87692a23c2e6a6f7075d5d306c54e5258704db81899e149c6135d2caa151e5a623696908aba95880a8c4b16091062d95a596e11a87c8b27542759825c1a419a0d26fa499c4615c3d190fd7250dbd866a69ad361f02827d417c29114832596d5b0ece1730a988c6a6ac1b2b4708ab675a10bfa5e65194c64de42bf0b61c18270b1d58ca50760a9208342) (pC 22647 12 0x3299a483219b0eb9849b0a904d3092d2cb83a767e600bbf584ba64b22ab0a4c1d381f39ff5076c518b745540ea46f9dcf4c63859c268d215165e9013d38cca328962d73093615208da7b8d90acf0aa59c808ab8a12c390270395b53aea3f214251ca7bc84bf0ab04c700c75a3d74cc547dd0628961d2b61b706c54f4a12c3c69b735f0a127f9e9c3720ca69138d362d80cebbb147fa105c80597f5a0373418e009968646ac10c470961d7309361521b703119e1485a41cada87666094f24982403103e14d91bc52136c9c9b1081dc919946512c5faaf622ec2ac1c72547523278b1486ca92040c29a25cafc02a094c48a0292c77b36a032094c48a3282a064dc3ae6126c2a40284e16b5a0a04709c2811c7c53a6c9d153944b0e0c0a5b6d8833b2a0886e444fb0962d7309361520e051f38d98d238ccad9525b703119e1484b1db0da87666094f24982403103e14d88da3b440ec38edc821c29c128ea464f1c28ed95240819f3e29d3c0054e512c3b6e06233c2938c2c9e6945d87260df12d53a63d98a258702094cec34124766b89d128665b09c4a966b89d151182587222906921d958253c92656f7186dc8455d4a709461cd88818860339673ad9506a3526fc476e584d6b28962de425f85585cc24d8548384214)) (pC 14182 7 0x612f7524856143c946f6305bfd444c3e546258b790afc2d80900c41f0ad83656d5dd1a76608f8570da4aa2a6172a627120831a36638940ee4c127a8251b9db7fa9231161c4bc82c37aaf625d85b0e1e8bc77240db88dac4e34c8bca2ddc5a5962290a0ca0bacf215f85b062db6d637d41826daa4f9a0a104)) (pS 29 (pS 42 (pC 18294 7 0x1f61bc202a988c2587f53ef840682b2ec3a8d212587f55ec45d85b1b83763d1a084412aad80ab25f8cd84f9a1117978716d44628c3bc84bf0b60abe10140a88c258705ea69a2e36ecd80d1387ad501ea35e4961de425f85b0442c33ecc81185e012b64f0ba44067454e2587c9a2dc4dce94270ae1b113745bb208e1488a3589240641724b1a9bb1ba45a7f283e15b56c9952136c8e26e751b329944e25c64648be33f9202a5c72d8a8e41e9a68ec068248edc4dcea4665b09c4b84591b9ae4a0a596d5b385a5576b17f453403103e15b06f896a9d30115394961c164648be33f9202a5c72d8a8e41e9a2c9a2dc4dce94270ae0228) (pC 13942 9 0xccc0453aec05d98a270bcaa1808f3464b1741b46023c97c83e3423c84bf0b61112a664390151939b2a68692a66f18004c520bc33134228e550c0479a3258b79097e16c5e92a9231101304f904faa2f080d056588d03d46a0a58779097e16c04ec6e91d3f941f0bca2dc4dce94270ae1b06097a025da8813852228d624901905c92c684ec6e91d3f941f0bca2dc4dce94270ae1b068d91fb894901f74040a2909c291146b112cb6ad81082e496342403103e15b06f896a9d301153952c382458d1da206e1121373aa09d66097018228ac7d86f080aa62312c39f7cbc38b6a2328c390fbf57e111d78b6a850bcc9e7a8f55ec45d85b1bac6980d06ed94270a8bcbc38b4159622801de425f85b08a35b364b2dab660b8f56129e6a8ac12dee29d30154ce54b0ecb66930dc549875cc24d8590e02403103e15ab08c40f857019b5bc0255a163304e141110b0cfb3204617854)) (pC 4437 8 0x43d26e9fd943ac2d0e66aa22258552a5545aa468b8212b0af0c85dc2bca54aa8b548d15eb559cc44530a036d929b671cd62021050cb1b43c321770af54aa8b5674a4e15eb55012c875aad9d7c2bc321770af08a1c6034fec454b0aa602ee154)))) (pC 5393 1 0x68d4522c9d153a587)) (pC 18551 14 0xf37c354667857cde6f11461493b605d3bdc642c163ca9b8fa95586a90cf0b71996abf240a7c28f0c84770a3cf9e46a6f300db70a1e56d7b5428c399a7b66406b9b6aa72861c1090f30154e040961ce8b77b849621cada9d4251eaa798b5e6b9a8353792f6cca46c584cf84bd64f242ddee1258872b2dab6850947aa9e6e9ed9989c33e5bbdb1251ad2258b2404280afb441185789ad1a8362b0284b0e05e3d92f5b2c10c55012c3d0aa9ac24b10cc12c38a54aac35486785c1085614786423b851e14a95586a90cf0b7182aafc6849fd38a30f71996aa45fcc8981f0af8aa6b092c43493284a3d54f281e1908ee147aa5561aa433c2fb665aa9c3f808d0d7399b0e3c3211dc28f2a9ac24b10fdb25386f2dab6a176585c20268d41b15814258702147ef66125b043153844b0e29808ee14502bed104615e1f379bc4518536b26b8b5e3916c10c55212c3857da208c2bc4d7b3b11461554d5244414c2aad8a4876433c25312506550cd04d693a6ce2f85045234243cc055381025873a42)) (pC 12657 1 0x688b848e9fca0f85)) (pC 18535 6 0xe9d377911cc4a946c258bbae1773184b0e62d780f06560862a811956686218f80d63f7e9318142587eedffe251857e4e2494f83128c2c42e614d8548)) (pC 5393 1 0xd1cabc331296587)))
  h (by decide+kernel)
theorem row {a q o k p v r i l j w c aa bb yy:ℤ}
    (site:C59 a k p v r i l j) (AA0:B9B a k v r q i l)
    (hq:0≤q) (ho:0≤o) (size:a≤2*o+2) (qo:q%2=0) (oo:o%2=0)
    (u1:min (o+2*r) (q+2*(p-k))≤v-k) (u2:min (v-k) (q+2*(p-k))≤o+2*r)
    (u3:min (v-k) (o+2*r)≤q+2*(p-k))
    (v1:min k (2*a+4*r)≤q+(v-k)) (v2:min (q+(v-k)) (2*a+4*r)≤k)
    (v3:min (q+(v-k)) k≤2*a+4*r)
    (AFp:j=0∨j=1∧4-3*l≤k∧4-3*l≤p∧4≤v+max 0 (-(a+2*r)))
    (ck:2*c=k) (cs:(c+r)%2=0) (eq:2*w=r+k-p) (de:w%2=0)
    (qq:a-a%2≤2*q) (ng:i=1→a+2*r< -1→a+2*r-2≤v)
    (aEq:2*aa=a+r-o) (bEq:4*bb=k-2*r-2*o) (yEq:4*yy=q-o)
    (pa:aa%2=0) (pb:bb%2=0) (py:yy%2=0) (pw:(k+r-p)%8=0):
    0≤11*a+16*v+4*r-32*i+82*l-25*(a%2):=by
 unfold C59 at site
 unfold B9B at AA0
 dsimp only at site AA0
 obtain ⟨a0,pl,kl,ek,ev,ll,ii,il,jj,lj,pj,ch,fj,v0,reg,fr,kr,ap,rp⟩:=site
 obtain ⟨⟨_,fq⟩,_,fl⟩:=AA0
 by_contra! KG
 have f0:0≤o+(2)*r+(-v)+k∨0≤o+(2)*r+(-q)+(-2)*p+(2)*k:=OB u2
 have f1:0≤(-(a%2))∨0≤(a%2)+(-1):=OB ii
 have f2:0≤v+(-k)+(-o)+(-2)*r∨0≤v+k+(-q)+(-2)*p:=OB u1
 have f3:0≤(-l)∨0≤l+(-1):=OB ii
 have f4:0≤j:=OB jj
 have f5:0≤l+(-i):=OB il
 have f6:0≤(2)*v+(8)*l+a+(-i)+(-8)*j:=OB ch
 have f7:0≤a+(-(a%2))+(2)*l+(-2)*(max 0 (-(a+2*r))):=OB fj
 have f8:0≤(max 0 (-(a+2*r)))+a+(2)*r:=OB a0
 have f9:0≤(-1)+(-11)*a+(-16)*v+(-4)*r+(32)*i+(-82)*l+(25)*(a%2):=OB KG
 have MX:0≤(-i)∨0≤(-a)∨0≤a+(-2)∨0≤(-5)+(-v)∨0≤v+(3)∨0≤r:=OC reg ii
 have Pt:0≤k+(2)*l:=OB kl
 have ZO:0≤o:=OB ho
 have Mv:0≤(2)*o+(2)+(-a):=OB size
 have Qf:0≤k+(4)+(-2)*(max 0 (-(a+2*r))):=OB kr
 have Rc:0≤(-i)∨0≤v+(4)∨0≤v+(max 0 (-(a+2*r)))+(2):=OC fr ii
 have TZ:0≤a:=OB a0
 have OO:0≤(2)*a+(4)*r+(-q)+(-v)+k∨0≤(2)*a+(4)*r+(-k):=OB v3
 have W8:0≤(-(max 0 (-(a+2*r))))∨0≤(-a)+(-2)*r+(-(max 0 (-(a+2*r)))):=OB a0
 have MQ:0≤(-2)*(v/2)+(-(max 0 (-(a+2*r))))+(-4)*l+(4)*j∨0≤(2)*(v/2)+(max 0 (-(a+2*r)))+(4)*l+(-4)*j+(-1):=OB ii
 have Ko:0≤q+v+(-2)*k∨0≤q+v+(-k)+(-2)*a+(-4)*r:=OB v1
 have Om:0≤(1)+(-l)+(-j):=OD ll jj lj
 have RF:0≤p+(3)*l:=OB pl
 have Uw:0≤(2)*q+(-a)+(a%2):=OB qq
 have VQ:0≤(max 0 (-(a+2*r))):=OB a0
 have Xt:(0≤(2)*(v/2)+(-v)∧0≤(-2)*(v/2)+v):=OB ev
 have PA:0≤(1)+(-3)*(v/2)+r+(6)*j+(-6)*l∨0≤(3)*(v/2)+(-r)+(-6)*j+(6)*l+(-2):=OB ii
 have Vu:0≤(1)+(-a)+(-4)*(v/2)+(8)*j+(-8)*l∨0≤a+(4)*(v/2)+(-8)*j+(8)*l+(-2):=OB ii
 have Z9:0≤(-3)*(v/2)+r+(6)*j+(-6)*l∨0≤(3)*(v/2)+(-r)+(-6)*j+(6)*l+(-1):=OB ii
 have f29:0≤(-i)∨0≤ i+(-1):=OB ii
 have Qb:0≤q:=OB hq
 have Rm:0≤(-1)+(-v)+(-4)*l+(-a)+i+(4)*j∨0≤v+(4)*l+a+(-i)+(-4)*j:=OB ii
 have yQ:0≤v+(max 0 (-(a+2*r)))+(-4)*j+(4)*l:=OB v0
 have XJ:0≤(2)*k+(-q)+(-v)∨0≤k+(-2)*a+(-4)*r:=OB v2
 have Zc:0≤q+(2)*p+(-k)+(-v)∨0≤q+(2)*p+(-2)*k+(-o)+(-2)*r:=OB u3
 have Xc:0≤(3)+(-3)*(v/2)+r+(6)*j+(-6)*l∨0≤(3)*(v/2)+(-r)+(-6)*j+(6)*l+(-4):=OB ii
 have WH:0≤(-1)+(-(a/2))∨0≤(a/2):=OB ii
 have ZC:0≤(1)+(-(a%2)):=OB a0
 have kG:(0≤(a%2)+(2)*(a/2)+(-a)∧0≤(-(a%2))+(-2)*(a/2)+a):=OB a0
 have tH:0≤(2)+(-3)*(v/2)+r+(6)*j+(-6)*l∨0≤(3)*(v/2)+(-r)+(-6)*j+(6)*l+(-3):=OB ii
 have f40:0≤(3)+(-a)+(-4)*(v/2)+(8)*j+(-8)*l∨0≤a+(4)*(v/2)+(-8)*j+(8)*l+(-4):=OB ii
 have f41:0≤(-(v/2))+(-2)*l+(2)*j∨0≤(v/2)+(2)*l+(-2)*j+(-1):=OB ii
 have qG:0≤(-l)∨0≤(-(max 0 (-(a+2*r))))∨0≤v+(max 0 (-(a+2*r)))+(3):=OC fl ll
 have XW:0≤(-j)∨0≤k+(-4)+(3)*l:=OB AFp
 have f44:0≤(-1)+(-(p/2))+(-2)*l∨0≤(p/2)+(2)*l:=OB ii
 have Sc:0≤l:=OB ll
 have f46:0≤p+(-4)*j+(3)*l:=OB pj
 have Oy:(0≤(a%2)+(2)*(p/2)+(-p)∧0≤(-(a%2))+(-2)*(p/2)+p):=OB ap
 have ZE:0≤(-1)+(2)*(v/2)+(-4)*j+(4)*l+(-(r/2))∨0≤(-2)*(v/2)+(4)*j+(-4)*l+(r/2):=OB ii
 have Sp:(0≤(a%2)+(2)*(r/2)+(-r)∧0≤(-(a%2))+(-2)*(r/2)+r):=OC ap rp
 have f50:0≤ i:=OB ii
 have f51:0≤(2)+(-a)+(-4)*(v/2)+(8)*j+(-8)*l∨0≤a+(4)*(v/2)+(-8)*j+(8)*l+(-3):=OB ii
 have f52:0≤(-1)+(-(a/2))+(-2)*(max 0 (-(a+2*r)))+(-r)+(-v)+(4)*j+(-4)*l∨0≤(a/2)+(2)*(max 0 (-(a+2*r)))+r+v+(-4)*j+(4)*l:=OB ii
 have f53:0≤(-1)+(-(v/2))+(-(max 0 (-(a+2*r))))+(-r)+(-q)+(2)*j+(-2)*l∨0≤(v/2)+(max 0 (-(a+2*r)))+r+q+(-2)*j+(2)*l:=OB ii
 have f54:0≤(-2)+(-(a/2))+a+(-o)∨0≤(a/2)+(-a)+o+(1):=OB ii
 have f55:0≤(-j)∨0≤j+(-1):=OB ii
 have f56:0≤(-1)+(-2)*(max 0 (-(a+2*r)))+(-r)+(-q)+(-v)+(4)*j+(-4)*l∨0≤(2)*(max 0 (-(a+2*r)))+r+q+v+(-4)*j+(4)*l:=OB ii
 have f57:0≤(-1)+(-(r/2))∨0≤(r/2):=OB ii
 have f58:0≤(-((k+r-p)/8))∨0≤((k+r-p)/8)+(-1):=OB ii
 have f59:(0≤(8)*((k+r-p)/8)+(-k)+(-r)+p∧0≤(-8)*((k+r-p)/8)+k+r+(-p)):=OB pw
 have f60:0≤(-1)+(-(a/2))+(-(max 0 (-(a+2*r))))+(-r)∨0≤(a/2)+(max 0 (-(a+2*r)))+r:=OB ii
 have f61:0≤(-i)∨0≤a+(2)*r+(1)∨0≤v+(-a)+(-2)*r+(2):=OC ng ii
 have f62:0≤(-2)+(-(r/2))∨0≤(r/2)+(1):=OB ii
 have f63:0≤(1)+(-2)*(v/2)+(4)*j+(-4)*l+(-(a/2))∨0≤(2)*(v/2)+(-4)*j+(4)*l+(a/2)+(-2):=OB ii
 have f64:0≤(4)+(-a)+(-4)*(v/2)+(8)*j+(-8)*l∨0≤a+(4)*(v/2)+(-8)*j+(8)*l+(-5):=OB ii
 have f65:0≤(-3)+(2)*(v/2)+(-4)*j+(4)*l+(-(max 0 (-(a+2*r))))+(-2)*r+(-(a/2))∨0≤(-2)*(v/2)+(4)*j+(-4)*l+(max 0 (-(a+2*r)))+(2)*r+(a/2)+(2):=OB ii
 have f66:0≤(-1)+(-c)∨0≤c:=OB ii
 have f67:(0≤(2)*c+(-k)∧0≤(-2)*c+k):=OB ck
 have f68:0≤(1)+(-a)+(-2)*(v/2)+(4)*j+(-4)*l+(-(max 0 (-(a+2*r))))+(-2)*r+(-(a/2))∨0≤a+(2)*(v/2)+(-4)*j+(4)*l+(max 0 (-(a+2*r)))+(2)*r+(a/2)+(-2):=OB ii
 have f69:0≤(1)+(-a)+(a%2)∨0≤a+(-(a%2))+(-2):=OB ii
 have f70:0≤(-q)∨0≤q+(-1):=OB ii
 have f71:0≤(1)+q+(-(max 0 (-(a+2*r)))):=OB fq
 have f72:0≤(-a)+(-(max 0 (-(a+2*r))))+(-2)*r+(-(a/2))∨0≤a+(max 0 (-(a+2*r)))+(2)*r+(a/2)+(-1):=OB ii
 have f73:0≤(-(q/2))∨0≤(q/2)+(-1):=OB ii
 have f74:(0≤(2)*(q/2)+(-q)∧0≤(-2)*(q/2)+q):=OB qo
 have f75:0≤(-2)+(-((c+r)/2))∨0≤((c+r)/2)+(1):=OB ii
 have f76:(0≤(2)*((c+r)/2)+(-c)+(-r)∧0≤(-2)*((c+r)/2)+c+r):=OB cs
 have f77:0≤(1)+(-2)*(v/2)+(-(max 0 (-(a+2*r))))+(-4)*l+(4)*j∨0≤(2)*(v/2)+(max 0 (-(a+2*r)))+(4)*l+(-4)*j+(-2):=OB ii
 have f78:0≤(-1)+(-(a%2))+(-(r/2))+(-q)+(-v)+(-4)*l+i+(4)*j∨0≤(a%2)+(r/2)+q+v+(4)*l+(-i)+(-4)*j:=OB ii
 have f79:0≤(a%2):=OB a0
 exact cert (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf o) (.leaf r)) (.branch 3 (.leaf v) (.branch 4 (.leaf k) (.leaf q)))) (.branch 7 (.branch 6 (.leaf p) (.leaf (a%2))) (.branch 8 (.leaf l) (.branch 9 (.leaf j) (.leaf i))))) (.branch 15 (.branch 12 (.branch 11 (.leaf a) (.leaf (max 0 (-(a+2*r))))) (.branch 13 (.leaf (v/2)) (.branch 14 (.leaf (a/2)) (.leaf (p/2))))) (.branch 17 (.branch 16 (.leaf (r/2)) (.leaf ((k+r-p)/8))) (.branch 18 (.leaf c) (.branch 19 (.leaf (q/2)) (.leaf ((c+r)/2))))))) ⟨⟨⟨⟨⟨⟨f0,f1⟩,⟨f2,⟨f3,f4⟩⟩⟩,⟨⟨f5,f6⟩,⟨f7,⟨f8,f9⟩⟩⟩⟩,⟨⟨⟨MX,Pt⟩,⟨ZO,⟨Mv,Qf⟩⟩⟩,⟨⟨Rc,TZ⟩,⟨OO,⟨W8,MQ⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ko,Om⟩,⟨RF,⟨Uw,VQ⟩⟩⟩,⟨⟨Xt,PA⟩,⟨Vu,⟨Z9,f29⟩⟩⟩⟩,⟨⟨⟨Qb,Rm⟩,⟨yQ,⟨XJ,Zc⟩⟩⟩,⟨⟨Xc,WH⟩,⟨ZC,⟨kG,tH⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨f40,f41⟩,⟨qG,⟨XW,f44⟩⟩⟩,⟨⟨Sc,f46⟩,⟨Oy,⟨ZE,Sp⟩⟩⟩⟩,⟨⟨⟨f50,f51⟩,⟨f52,⟨f53,f54⟩⟩⟩,⟨⟨f55,f56⟩,⟨f57,⟨f58,f59⟩⟩⟩⟩⟩,⟨⟨⟨⟨f60,f61⟩,⟨f62,⟨f63,f64⟩⟩⟩,⟨⟨f65,f66⟩,⟨f67,⟨f68,f69⟩⟩⟩⟩,⟨⟨⟨f70,f71⟩,⟨f72,⟨f73,f74⟩⟩⟩,⟨⟨f75,f76⟩,⟨f77,⟨f78,f79⟩⟩⟩⟩⟩⟩⟩
end Local77D

set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
private theorem MM (d:Data) {g D c w:E}
    (gl:g^2=d.lam) (gd:Ou g=0)
    (eq:D^2=d.Q*d.o) (cs:c^2=d.k) (ws:w^2=d.R/d.T)
    (ar:Ou (d.a*d.R)=0)
    (cr:Ou (c*d.R)=0) (dd:Ou D=0)
    (dw:Ou w=0):
    ∃ A B Ws:E,A≠0∧B≠0∧Ws≠0∧
      A^2=(g*(d.a*d.R))/d.o∧B^2=(c*d.R)/(d.R^2*d.o)∧Ws^2=D/d.o∧
      Ou B=Ou Ws+Ou A:=by
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have dn:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←eq,z,zero_pow (by decide)]
 have wn:w≠0:=by intro z;apply div_ne_zero d.rn d.tn;rw[←ws,z,zero_pow (by decide)]
 have rr:=mul_ne_zero (pow_ne_zero 2 d.rn) d.onz
 obtain ⟨A,aa⟩:=(uh9 (g*(d.a*d.R)/d.o)).mp (by
  rw[uv7 _ _ d.onz,ugO,gd,ar,d.od];ring)
 obtain ⟨B,bb⟩:=(uh9 (c*d.R/(d.R^2*d.o))).mp (by
  rw[uv7 _ _ rr,ugO (d.R^2),cr,uhJ,d.od];ring)
 obtain ⟨Ws,yy⟩:=(uh9 (D/d.o)).mp (by rw[uv7 _ _ d.onz,dd,d.od];ring)
 have an:A≠0:=by intro z;apply div_ne_zero (mul_ne_zero gn (mul_ne_zero d.an d.rn)) d.onz;rw[aa,z,zero_pow (by decide)]
 have bn:B≠0:=by intro z;apply div_ne_zero (mul_ne_zero cn d.rn) rr;rw[bb,z,zero_pow (by decide)]
 have yn:Ws≠0:=by intro z;apply div_ne_zero dn d.onz;rw[yy,z,zero_pow (by decide)]
 refine ⟨A,B,Ws,an,bn,yn,aa.symm,bb.symm,yy.symm,?_⟩
 have ck:c=D*d.R+d.Q*d.T+g*d.a*d.R^2:=by
  apply F8v
  rw[cs,add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow,mul_pow,mul_pow,mul_pow,gl,eq]
  have key:=d.key
  rw[d.rel] at key
  linear_combination key+(d.k+d.lam*d.a^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 have yq:Ws^4=d.Q/d.o:=by
  rw[show 4=2*2 by rfl,pow_mul,←yy,div_pow,eq]
  field_simp [d.onz]
 have beq:B=Ws+Ws^2/w+A:=by
  apply F8v
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2,div_pow,←pow_mul,show 2*2=4 by rfl,yq,←yy,←aa,←bb,ck,ws]
  field_simp [d.onz,d.tn,d.rn]
  ring_nf
  simp only [CharTwo.two_eq_zero,zero_mul,mul_zero,add_zero]
 rw[beq,ufR,ufR,uv7 _ _ wn,uhJ,dw]
 ring

private theorem Lx (d:Data) {g D c A B Ws:E}
    (gl:g^2=d.lam) (eq:D^2=d.Q*d.o) (cs:c^2=d.k)
    (an:A≠0) (bn:B≠0) (yn:Ws≠0)
    (aa:A^2=(g*(d.a*d.R))/d.o) (bb:B^2=(c*d.R)/(d.R^2*d.o)) (yy:Ws^2=D/d.o) (x:L):
    2*So x A=So x d.a+So x d.R-So x d.o∧
    4*So x B=So x d.k-2*So x d.R-2*So x d.o∧
    4*So x Ws=So x d.Q-So x d.o:=by
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[←cs,z,zero_pow (by decide)]
 have dn:D≠0:=by intro z;apply mul_ne_zero d.qn d.onz;rw[←eq,z,zero_pow (by decide)]
 have l:=congrArg (So x) gl
 have ck:=congrArg (So x) cs
 have de:=congrArg (So x) eq
 have a0:=congrArg (So x) aa
 have b0:=congrArg (So x) bb
 have y0:=congrArg (So x) yy
 rw[zlp x gn,show So x d.lam=0 from d.lo x] at l
 rw[zlp x cn] at ck
 rw[zlp x dn,zln x d.qn d.onz] at de
 rw[zlp x an,zlq x (mul_ne_zero gn (mul_ne_zero d.an d.rn)) d.onz,
    zln x gn (mul_ne_zero d.an d.rn),zln x d.an d.rn] at a0
 rw[zlp x bn,zlq x (mul_ne_zero cn d.rn) (mul_ne_zero (pow_ne_zero 2 d.rn) d.onz),
    zln x cn d.rn,zln x (pow_ne_zero 2 d.rn) d.onz,zlp x d.rn] at b0
 rw[zlp x yn,zlq x dn d.onz] at y0
 norm_num only [Nat.cast_ofNat] at l ck de a0 b0 y0
 exact ⟨by omega,by omega,by omega⟩

private theorem Mc {A B Ws:E} (bn:B≠0) (yn:Ws≠0)
    (link:Ou B=Ou Ws+Ou A)
    (ad:Ou A≠0) (x:L):
    min (So x B-So x B%2) (So x Ws-So x Ws%2)≤So x (Ou A):=by
 have eq:Ou A=Ou B+Ou Ws:=by
  rw[link,add_comm (Ou Ws),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 by_cases b0:Ou B=0
 ·rw[b0,zero_add] at eq
  rw[eq]
  exact (min_le_right _ _).trans (zls x yn (eq ▸ ad))
 by_cases y0:Ou Ws=0
 ·rw[y0,add_zero] at eq
  rw[eq]
  exact (min_le_left _ _).trans (zls x bn b0)
 exact (min_le_min (zls x bn b0) (zls x yn y0)).trans (zlK x ad eq)

theorem Opq (d:Data) {H w:E} (norm:H/d.a=(KT LY)^3*d.R^4+(KT LY)^4*d.T^4)
    (hn:H≠0) (ws:w^4=d.R/d.T) (wd:Ou w≠0):
    16*Mb (Ou w)≤
    max (Mb H-Mb d.a-6291456-4*Mb d.T) 31:=by
 obtain ⟨l,g,lp,ls,_,de⟩:=usP 5 (by decide)
 change l.natDegree<32 at ls
 change LY=l+g^32 at de
 have ln:KT l≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
 let M:=KT LY
 have mn:M≠0:=Mn
 have ds:Mb M=2097152:=by unfold M;rw[AAJ,udu];rfl
 have form:H/d.a=M^3*((w^16+M)*d.T^4):=by
  rw[norm,show 16=4*4 by rfl,pow_mul,ws,div_pow,add_mul,div_mul_cancel₀ _ (pow_ne_zero 4 d.tn)]
  unfold M;ring
 have wn:w^16+M≠0:=by intro z;exact div_ne_zero hn d.an (by rw[form,z,zero_mul,mul_zero])
 have dw:=congrArg Mb form
 rw[ufz hn d.an,uc8 (pow_ne_zero _ mn) (mul_ne_zero wn (pow_ne_zero _ d.tn)),udA mn,ds,
   uc8 wn (pow_ne_zero _ d.tn),udA d.tn] at dw
 let h:=w+(KT g)^2
 have hd:Ou h=Ou w:=by unfold h;rw[ufR,uhJ,add_zero]
 have hz:h≠0:=by intro z;exact wd (by rw[←hd,z,umm])
 have eq:h^16=w^16+M+KT l:=by
  have eq1:M=KT l+(KT g)^32:=by unfold M;rw[de,map_add,map_pow]
  unfold h
  rw[show 16=(2:ℕ)^4 by decide,add_pow_char_pow _ _ 2,←pow_mul,eq1]
  linear_combination -KT l*CharTwo.two_eq_zero (R:=E)
 have lt:=ujh h (by rwa[hd])
 have lg:=ukm (show w^16+M+KT l≠0 by rw[←eq];exact pow_ne_zero _ hz)
 rw[←eq,udA hz,AAJ] at lg
 rw[hd] at lt
 clear * - dw lg lt ls
 omega


private theorem L6 (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2))
    (Kw:∀i,D.k i≤3) (out:E) (yn:out≠0) (ca co ck cp cv cr cl ci cj cz ce:ℤ)
    (row:∀x:L,0≤ca*So x d.a+co*So x d.o+ck*So x d.k+cp*So x d.P+cv*So x d.V+
      cr*So x d.R+cl*oM D x+ci*uem D x+cj*uk3 D x+cz*(So x d.a%2)+ce*So x out) (cl0:0≤cl):
    0≤ca*Mb d.a+co*Mb d.o+ck*Mb d.k+cp*Mb d.P+cv*Mb d.V+
      cr*Mb d.R+cl*((D.n0+D.n1:ℕ):ℤ)+ci*D.n1+cj*D.n3+cz*(uby.Px (D.gj 2)).natDegree+ce*Mb out:=by
 let s:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.k)∪
      (support (ext d.P)∪(support (ext d.V)∪(support (ext d.R)∪(support (ext out)∪
      (support (ext d.a)∪support (ext d.o))))))))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D Kw s (Finset.subset_union_left.trans Finset.subset_union_right)
 have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inl h))
 have odd:(∑ x∈s,ord x (ext d.a)%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[ucj];simp only [Nat.cast_ofNat,Int.natCast_emod]<;>omega
 have sa:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have so:=ujZ _ d.onz s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
 have sk:=ujZ _ d.kn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl h)))))
 have sP:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
 have sV:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
 have sR:=ujZ _ d.rn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
 have se:=ujZ _ yn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>row x)
 simp only[So,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,se,so] at ch
 have ml:=mul_le_mul_of_nonneg_left ol cl0
 linarith only[ch,ml]
def HTz (a o k p v r l i j z T t ε:ℤ):Prop:=
 0≤3*a+p+5*v+r+27*l-5*i-24*j-5*z∨
 0≤3*v-r+15*l-4*i-12*j-2*z+k∨
 0≤3*a-4*k+8*p+v+17*l+4*o+max (t+4*ε-a-2097156-4*T) 31∨
 0≤11*a+16*v+4*r-32*i+82*l-25*z
private theorem N1 (a o k p v r l i j e:ℤ) (h:0≤3*o+p+5*v-2*r+27*l-5*i-24*j-5*(a%2)+6*e):
 0≤0*a+3*o+0*k+1*p+5*v+(-2)*r+27*l+(-5)*i+(-24)*j+(-5)*(a%2)+6*e:=by omega
private theorem N2 (a o k p v r l i j e:ℤ) (h:0≤2*o+3*v+r+15*l-4*i-12*j-2*(a%2)+4*e):
 0≤0*a+2*o+0*k+0*p+3*v+1*r+15*l+(-4)*i+(-12)*j+(-2)*(a%2)+4*e:=by omega
private theorem N7 (a o k p v r l i j e:ℤ) (w:ℤ) (dr:w-w%2≤e) (eq:4*w=k+r-p) (h:0≤3*a-4*k+8*p+v+17*l+4*o+32*((k+r-p)/8)):
 0≤3*a+4*o+(-4)*k+8*p+1*v+0*r+17*l+0*i+0*j+0*(a%2)+16*e:=by omega
private theorem N6 (a o k p v r l i j e:ℤ) (h:0≤11*a+16*v+4*r-32*i+82*l-25*(a%2)):
 0≤11*a+0*o+0*k+0*p+16*v+4*r+82*l+(-32)*i+0*j+(-25)*(a%2)+0*e:=by omega
private theorem Mp (d:Data) (D:Mt)
 (ON:∀x:L,YC d x (uem D x) (oM D x))
 (Kw:∀i,D.k i≤3)
 (BTi:∀x:L,uk3 D x=0∨uk3 D x=1∧
     4-3*oM D x≤So x d.k∧4-3*oM D x≤So x d.P∧
     4≤So x d.V+max 0 (-(So x d.a+2*So x d.R)))
 (extra:∀x:L,B9B (So x d.a) (So x d.k) (So x d.V) (So x d.R) (So x d.Q) (uem D x) (oM D x))
 (qd:Ou d.Q=0)
 {g:E} (gl:g^2=d.lam) (gd:Ou g=0)
 {H:E} (hn:H≠0) (norm:H/d.a=(KT LY)^3*d.R^4+(KT LY)^4*d.T^4)
    (t ε:ℤ) (hd:Mb H≤t+4194300+4*ε)
    (ad:d.a=KT (D.gj 2))
 {c e w:E} (hc:d.k=c^2) (he:d.Q*d.o=e^2) (hw:d.R/d.T=w^2)
 (wn:w≠0) (LR:Ou (d.a*d.R)=0) (link:Ou (c*d.R)=0)
 (dn0:Ou e=0) (wd:Ou w=0)
 (site:∀x:L,C59 (So x d.a) (So x d.k) (So x d.P) (So x d.V)
    (So x d.R) (uem D x) (oM D x) (uk3 D x))
 (ck:∀x:L,2*So x c=So x d.k)
 (cs:∀x:L,(So x c+So x d.R)%2=0)
 (we:∀x:L,2*So x w=So x d.R+So x d.k-So x d.P):
    HTz (Mb d.a) (Mb d.o) (Mb d.k) (Mb d.P) (Mb d.V)
       (Mb d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.Px (D.gj 2)).natDegree
       (Mb d.T) t ε:=by
 obtain ⟨A,B,Ws,an,bn,yn,aa,bb,yy,db⟩:=d.MM gl gd he.symm hc.symm hw.symm LR link dn0 wd
 have orders:=d.Lx gl he.symm hc.symm an bn yn aa bb yy
 have dw (x:L):So x w%2=0:=AqY x wn wd
 have gn:g≠0:=by intro z;apply d.ln;rw[←gl,z,zero_pow (by decide)]
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 unfold HTz
 by_cases da:Ou A≠0
 ·left
  have dl:=ujh A da
  have de:=congrArg Mb aa
  have ge:=congrArg Mb gl
  rw[udA gn,d.ld] at ge
  rw[udA an,ufz (mul_ne_zero gn (mul_ne_zero d.an d.rn)) d.onz,uc8 gn (mul_ne_zero d.an d.rn),uc8 d.an d.rn] at de
  have ch:=d.L6 D ad Kw (Ou A) da 0 3 0 1 5 (-2) 27 (-5) (-24) (-5) 6 (fun x=>by
   have ss:=ON x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.C5u x
   obtain ⟨aEq,bEq,yEq⟩:=orders x
   have h:=@Local77A.row (So x d.a) (So x d.Q) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (uem D x) (oM D x) (uk3 D x) (So x w) (So x c) (So x A) (So x B) (So x Ws) (So x (Ou A)) (site x) (extra x) ss.hq ss.ho ss.B9M (AqY x d.qn qd)
      (AqY x d.onz d.od) u1 u2 u3 v1 v2 v3 (BTi x)
      (ck x) (cs x) (we x) (dw x) ss.Cfr ss.neg aEq bEq yEq (zls x an da) (Mc bn yn db da x)
   exact N1 (So x d.a) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (oM D x) (uem D x) (uk3 D x) (So x (Ou A)) h) (by decide)
  norm_num only[Nat.cast_ofNat] at de ge
  clear * - de ge dl ch
  omega
 right
 have da0:=not_ne_iff.mp da
 have pa (x:L):So x A%2=0:=AqY x an da0
 rw[da0,add_zero] at db
 by_cases dn:Ou B≠0
 ·left
  have dl:=ujh B dn
  have de:=congrArg Mb bb
  have ge:=congrArg Mb hc
  rw[udA cn] at ge
  rw[udA bn,ufz (mul_ne_zero cn d.rn) (mul_ne_zero (pow_ne_zero 2 d.rn) d.onz),
    uc8 cn d.rn,uc8 (pow_ne_zero 2 d.rn) d.onz,udA d.rn] at de
  have dy:Ou Ws≠0:=by rw[←db];exact dn
  have ch:=d.L6 D ad Kw (Ou B) dn 0 2 0 0 3 1 15 (-4) (-12) (-2) 4 (fun x=>by
   have ss:=ON x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.C5u x
   obtain ⟨aEq,bEq,yEq⟩:=orders x
   have h:=@Local77B.row (So x d.a) (So x d.Q) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (uem D x) (oM D x) (uk3 D x) (So x w) (So x c) (So x A) (So x B) (So x Ws) (So x (Ou B)) (site x) (extra x) ss.hq ss.ho ss.B9M (AqY x d.qn qd)
      (AqY x d.onz d.od) u1 u2 u3 v1 v2 v3 (BTi x)
      (ck x) (cs x) (we x) (dw x) ss.Cfr ss.neg aEq bEq yEq (pa x) (zls x bn dn) (by rw[db];exact zls x yn dy)
   exact N2 (So x d.a) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (oM D x) (uem D x) (uk3 D x) (So x (Ou B)) h) (by decide)
  norm_num only[Nat.cast_ofNat] at de ge
  clear * - de ge dl ch
  omega
 right
 have db0:=not_ne_iff.mp dn
 have pb (x:L):So x B%2=0:=AqY x bn db0
 have py (x:L):So x Ws%2=0:=AqY x yn (db.symm.trans db0)
 obtain ⟨W,ws⟩:=(uh9 w).mp wd
 have wn':W≠0:=by intro z;apply wn;rw[ws,z,zero_pow (by decide)]
 have wo (x:L):4*So x W=So x d.k+So x d.R-So x d.P:=by
  have w1:=congrArg (So x) ws
  rw[zlp x wn'] at w1
  norm_num only [Nat.cast_ofNat] at w1
  have w2:=we x
  clear * - w1 w2
  omega
 by_cases df:Ou W≠0
 ·left
  have w4:W^4=d.R/d.T:=by rw[hw,ws];exact pow_mul W 2 2
  have hi:=d.Opq norm hn w4 df
  have ch:=d.L6 D ad Kw (Ou W) df 3 4 (-4) 8 1 0 17 0 0 0 16 (fun x=>by
   have ss:=ON x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.C5u x
   obtain ⟨aEq,bEq,yEq⟩:=orders x
   have h:=@Local77W.row (So x d.a) (So x d.Q) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (uem D x) (oM D x) (uk3 D x) (So x w) (So x c) (So x A) (So x B) (So x Ws) (site x) (extra x) ss.hq ss.ho ss.B9M (AqY x d.qn qd)
      (AqY x d.onz d.od) u1 u2 u3 v1 v2 v3 (BTi x)
      (ck x) (cs x) (we x) (dw x) ss.Cfr ss.neg aEq bEq yEq (pa x) (pb x) (py x)
   exact N7 (So x d.a) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (oM D x) (uem D x) (uk3 D x) (So x (Ou W)) (So x W) (zls x wn' df) (wo x) h) (by decide)
  clear * - hd hi ch
  omega
 right
 have wd0:=not_ne_iff.mp df
 have pw (x:L):(So x d.k+So x d.R-So x d.P)%8=0:=by
  rw[←wo]
  have ww:So x W%2=0:=AqY x wn' wd0
  clear * - ww
  omega
 have ch:=d.L6 D ad Kw W wn' 11 0 0 0 16 4 82 (-32) 0 (-25) 0 (fun x=>by
  have ss:=ON x
  have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.C5u x
  obtain ⟨aEq,bEq,yEq⟩:=orders x
  have h:=@Local77D.row (So x d.a) (So x d.Q) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (uem D x) (oM D x) (uk3 D x) (So x w) (So x c) (So x A) (So x B) (So x Ws) (site x) (extra x) ss.hq ss.ho ss.B9M (AqY x d.qn qd)
     (AqY x d.onz d.od) u1 u2 u3 v1 v2 v3 (BTi x)
     (ck x) (cs x) (we x) (dw x) ss.Cfr ss.neg aEq bEq yEq (pa x) (pb x) (py x) (pw x)
  exact N6 (So x d.a) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (oM D x) (uem D x) (uk3 D x) (So x W) h) (by decide)
 clear * - ch
 omega

end Data
def HT2 (a o k p v r l i j z T t ε:ℤ):Prop:=
 0≤2*(294*a-851*z+2*o+2*k+2360*v+2*p+2*r+10032*l-9014*j)+718*(k-2*r)∨
 0≤4*(a-z-k+2*p+4*l-2*j)+max (t+4*ε-a-2097156-4*T) 15∨
 (0≤161795*a-229601*z+2*o+202225*v+13091*p+80894*r-326704*i+1000032*l-362424*j∧Data.HTz a o k p v r l i j z T t ε)

theorem Ibw (D:Mt) (x:L):oM D x=0∨uk3 D x=0:=by
 by_cases l:x∈uxJ D
 ·right
  unfold uk3
  apply if_neg
  intro z
  obtain ⟨i,hi,ei⟩:=Finset.mem_map.mp l
  obtain ⟨j,hj,ej⟩:=Finset.mem_map.mp z
  have eq:=BinaryIRSProfile.domain.injective ((jK).injective (ei.trans ej.symm))
  have il:D.k i<2:=(Finset.mem_filter.mp hi).2
  have jj:D.k j=3:=(Finset.mem_filter.mp hj).2
  rw[eq] at il
  omega
 exact .inl (if_neg l)
namespace Data
variable (d:Data) (D:Mt)
 (ON:∀x:L,YC d x (uem D x) (oM D x))
 (Kw:∀i,D.k i≤3)
 (BTi:∀x:L,uk3 D x=0∨uk3 D x=1∧
     4-3*oM D x≤So x d.k∧4-3*oM D x≤So x d.P∧
     4≤So x d.V+max 0 (-(So x d.a+2*So x d.R)))
 (extra:∀x:L,B9B (So x d.a) (So x d.k) (So x d.V) (So x d.R) (So x d.Q) (uem D x) (oM D x))
 (kd:Ou d.k=0) (qd:Ou d.Q=0)
 (fl:Ou (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:Ou g=0)
include ON Kw BTi extra kd qd fl gl gd
set_option maxHeartbeats 2700000
theorem Orf (np:Ou (d.a*d.P)≠0):
 -5*Mb d.V-28*((D.n0+D.n1:ℕ):ℤ)+4*(D.n1:ℤ)+20*(D.n3:ℤ)≤2*Mb (Ou (d.a*d.P)):=by
 obtain ⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 obtain ⟨link,Cit⟩:=d.HT6 gl qd gd kd fl he.symm hc.symm
 let s:=ui8 D∪(uqV D∪(support (ext d.V)∪support (ext (Ou (d.a*d.P)))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D Kw s (Finset.subset_union_left.trans Finset.subset_union_right)
 have sv:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inl h)))
 have sp:=ujZ _ np s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr h)))
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>d.Ogk hc.symm he.symm qd gl link Cit np
      (ON x) (BTi x) (Ibw D x) (extra x))
 simp only[So,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,sp,sv,oi,sj] at ch
 linarith only[ch,ol]

set_option maxHeartbeats 9000000 in
theorem D28 {H:E} (hn:H≠0) (norm:H/d.a=(KT LY)^3*d.R^4+(KT LY)^4*d.T^4)
    (t ε:ℤ) (hd:Mb H≤t+4194300+4*ε)
    (ad:d.a=KT (D.gj 2))
    (np:Ou (d.a*d.P)=0):
    HT2 (Mb d.a) (Mb d.o) (Mb d.k) (Mb d.P) (Mb d.V)
       (Mb d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.Px (D.gj 2)).natDegree
       (Mb d.T) t ε:=by
 obtain ⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
 obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
 have cn:c≠0:=by intro z;apply d.kn;rw[hc,z,zero_pow (by decide)]
 obtain ⟨link,Cit⟩:=d.HT6 gl qd gd kd fl he.symm hc.symm
 rw[np,zero_mul] at Cit
 have LR:Ou (d.a*d.R)=0:=(mul_eq_zero.mp Cit.symm).resolve_right d.pn
 rw[LR,mul_zero,add_zero] at link
 have wr:Ou (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,←ugO,fl,zero_div]
 obtain ⟨w,hw⟩:=(uh9 _).mp wr
 have wn:w≠0:=by intro z;apply div_ne_zero d.rn d.tn;rw[hw,z,zero_pow (by decide)]
 let s:=ui8 D∪(uqV D∪(((D.gj 2).map jK).roots.toFinset∪(support (ext d.a)∪(support (ext d.k)∪
      (support (ext d.P)∪(support (ext d.V)∪(support (ext d.R)∪(support (ext (Ou e))∪
      (support (ext (Ou w))∪support (ext d.o))))))))))
 have oi:=urE D s Finset.subset_union_left
 have ol:=umP D s
 have sj:=u8w D Kw s (Finset.subset_union_left.trans Finset.subset_union_right)
 have cover:((D.gj 2).map jK).roots.toFinset ⊆ s:=by
  intro x h;simp only [s,Finset.mem_union];exact .inr (.inr (.inl h))
 have odd:(∑ x∈s,ord x (ext d.a)%2)=((uby.Px (D.gj 2)).natDegree:ℤ):=by
  rw[ad,unq jK (D.gj 2) D.ucc s cover,Nat.cast_sum]
  apply Finset.sum_congr rfl;intro x _;rw[ucj];simp only [Nat.cast_ofNat,Int.natCast_emod]<;>omega
 have sa:=ujZ _ d.an s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inl h))))
 have so:=ujZ _ d.onz s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))))))
 have sk:=ujZ _ d.kn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inl h)))))
 have sP:=ujZ _ d.pn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inl h))))))
 have sV:=ujZ _ d.vn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
 have sR:=ujZ _ d.rn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))
 have ck (x:L):2*So x c=So x d.k:=by
  unfold So;rw[hc,map_pow,Vj x (AQs cn)];norm_num
 have fr:Ou (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 have site (x:L):C59 (So x d.a) (So x d.k) (So x d.P) (So x d.V)
    (So x d.R) (uem D x) (oM D x) (uk3 D x):=by
  have u:=ON x
  have p1:=AqY x (mul_ne_zero d.an d.pn) np
  have p2:=AqY x (mul_ne_zero d.rn d.pn) fr
  rw[map_mul,Tp x (AQs d.an) (AQs d.pn)] at p1
  rw[map_mul,Tp x (AQs d.rn) (AQs d.pn),add_comm] at p2
  obtain ⟨⟨kr,_⟩,uu,_⟩:=extra x
  have jj:=BTi x
  have lj:=Ibw D x
  refine ⟨u.ha,u.ht,u.hk,u.ek,u.ev,u.lo,u.one,u.sub,?_,lj,?_,?_,u.fj,?_,u.reg,uu,kr,p1,p2⟩
  ·exact jj.imp_right And.left
  ·have ht:=u.ht;clear * - ht jj;omega
  ·have hv:=u.hv;have fj:=u.fj;have ll:=u.lo;have il:=u.sub;clear * - hv fj ll il jj lj;omega
  ·have v0:=u.v0;have ll:=u.lo;clear * - v0 ll jj;omega
 unfold HT2
 by_cases dn:Ou e≠0
 ·left
  have se:=ujZ _ dn s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h)))))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>by
   have ss:=ON x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.C5u x
   have ⟨e0,e1,e2⟩:=d.O83 hc.symm he.symm link dn ss
   exact SquareE.Ls (site x) (extra x) ss.hq ss.ho ss.B9M (AqY x d.qn qd)
    (AqY x d.onz d.od) u1 u2 u3 v1 v2 v3 (BTi x) (ck x) e0 e1 e2)
  simp only[So,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,se,so] at ch
  linarith only[ch,ol,d.OsJ hc.symm link dn]
 right
 have dn0:=not_ne_iff.mp dn
 rw[dn0,zero_mul] at link
 have cs (x:L):(So x c+So x d.R)%2=0:=by
  have hh:=AqY x (mul_ne_zero cn d.rn) link
  rw[map_mul,Tp x (AQs cn) (AQs d.rn)] at hh
  exact hh
 have we (x:L):2*So x w=So x d.R+So x d.k-So x d.P:=by
  have h:=congrArg (fun y=>ord x (ext y)) hw
  rw[map_div₀,map_pow,Vj x (AQs wn),AOi x (AQs d.rn) (AQs d.tn)] at h
  unfold So
  rw[Data.P,map_mul,Tp x (AQs d.kn) (AQs d.tn)]
  norm_num only[Nat.cast_ofNat] at h
  clear * - h
  omega
 by_cases wd:Ou w≠0
 ·left
  have sw:=ujZ _ wd s (by intro x h;simp only[s,Finset.mem_union];exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))))))
  have ch:=Finset.sum_le_sum (s:=s) (fun x _=>O2B (site x) (ck x) (cs x) (we x)
      (show So x w-So x w%2≤So x (Ou w) from by
       unfold So
       rw[←uh8]
       apply ugV x (AQs wn)
       rw[uh8]
       exact AQs wd))
  simp only[So,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,sw] at ch
  have wg:=d.LLI norm hn hw.symm wd
  clear * - ch ol wg hd
  omega
 right
 refine ⟨?_,d.Mp D ON Kw BTi extra qd gl gd hn norm t ε hd ad hc he hw wn LR link dn0 (not_ne_iff.mp wd) site ck cs we⟩
 have ch:=Finset.sum_le_sum (s:=s) (fun x _=>by
  have ss:=ON x
  have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.C5u x
  exact SquareF.Lw (site x) (extra x) ss.hq ss.ho ss.B9M (AqY x d.qn qd)
   (AqY x d.onz d.od) u1 u2 u3 v1 v2 v3 (BTi x)
   (ck x) (cs x) (we x) (AqY x wn (not_ne_iff.mp wd)))
 simp only[So,Finset.sum_const_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,odd,sa,sk,sP,sV,sR,oi,sj,so] at ch
 linarith only[ch,ol]
end Data

set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

namespace Data
set_option maxHeartbeats 2300000 in
private theorem MT {a k o p v r l i:ℤ} (ll:l=0∨l=1) (ii:i=0∨i=1) (ha:0≤a) (ho:0≤o) (od:o%2=0)
 (hp:-3*l≤p) (hk:-2*l≤k) (ev:v%2=0) (il:i≤l) (hv:i≤2*v+8*l+a)
 (fj:2*max 0 (-(a+2*r))≤a-a%2+2*l) (v0:-4*l≤v+max 0 (-(a+2*r)))
 (reg:i=1→a=1→v= -4→0≤r)
 (high:2*max 0 (-(a+2*r))≤k+4) (rp:(r+p)%2=0) (keep:a≤2*o+2)
 (neg:i=1→v< -4→ -2≤v+max 0 (-(a+2*r)))
 (Qw:l=1→0<max 0 (-(a+2*r))→ -3≤v+max 0 (-(a+2*r))):
 0≤4*(a-a%2)+p+5*v+28*l-4*i+3*r+k+o∧
 0≤6*a-4*(a%2)+3*p+4*v+28*l-4*i+5*r∧
 (0≤9*(a-a%2)+2*o+12*p+12*v+4*r+96*l-24*i∨
   a=1∧p= -3∧v= -4∧r=1∧o<4):=by
 by_cases f:a+2*r<0
 ·rw[max_eq_right (by omega:0≤-(a+2*r))] at fj v0 high neg Qw
  rcases ll with rfl|rfl
  ·have iz:i=0:=by omega
   subst i
   clear reg neg Qw ii il
   by_cases eq:v=a+2*r
   ·by_cases h:2*(-(a+2*r))=a-a%2
    ·have even:a%2=0:=by omega
     by_cases u:a=4<;>omega
    omega
   omega
  specialize Qw rfl (by omega)
  rcases ii with rfl|rfl
  ·clear neg reg;omega
  by_cases vz:v< -4
  ·specialize neg rfl vz
   clear reg
   by_cases small:a≤2<;>omega
  by_cases small:a≤2<;>omega
 rw[max_eq_left (by omega: -(a+2*r)≤0)] at v0
 clear neg reg Qw high fj
 rcases ii with rfl|rfl
 ·omega
 have h:l=1:=by omega
 subst l
 by_cases c:a≤1
 ·by_cases w:v= -4<;>omega
 omega

private theorem LP (d:Data) (x:L) {W:E} (wn:W≠0)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)):
    min (So x d.k+So x d.o+So x d.V) (2*So x d.a+2*So x d.R+2*So x d.P)+3*(So x d.R-So x d.P)≤2*So x W∧
    min (2*So x W-3*(So x d.R-So x d.P)) (2*So x d.a+2*So x d.R+2*So x d.P)≤So x d.k+So x d.o+So x d.V:=by
 have mn:d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2≠0:=fun h=>pow_ne_zero 2 wn (by rw[hw,h,mul_zero])
 have hm:=zlw x mn (mul_ne_zero (mul_ne_zero d.kn d.onz) d.vn)
   (mul_ne_zero (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero 2 d.an)) (pow_ne_zero 2 d.rn)) (pow_ne_zero 2 d.pn)) rfl
 rw[zln x (mul_ne_zero d.kn d.onz) d.vn,zln x d.kn d.onz,zln x (mul_ne_zero (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn)) (pow_ne_zero _ d.pn),zlp x d.pn,zln x (mul_ne_zero d.ln (pow_ne_zero _ d.an)) (pow_ne_zero _ d.rn),
    zln x d.ln (pow_ne_zero _ d.an),zlp x d.an,zlp x d.rn,show So x d.lam=0 from d.lo x] at hm
 have h:=congrArg (So x) hw
 rw[zlp x wn,zln x (pow_ne_zero 3 (div_ne_zero d.rn d.pn)) mn,zlp x (div_ne_zero d.rn d.pn),zlq x d.rn d.pn] at h
 norm_num only [Nat.cast_ofNat,zero_add] at hm h
 clear * - hm h
 omega

private theorem M8 (d:Data) (x:L)
    (op:0≤So x d.o) (kl:-2≤So x d.k) (dn:d.den≠0) (an:d.aux≠0) {C O H W:E} (cn:C≠0) (on:O≠0) (hn:H≠0) (wn:W≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hd:Ou H=0) (wd:Ou W=0)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)):
    So x d.a=1→So x d.P= -3→So x d.V= -4→So x d.R=1→So x d.o<4→False:=by
 intro ha hp hv hr ho
 have hk:So x d.k= -2:=by
  obtain ⟨⟨rel,_⟩,⟨key,_⟩⟩:=C5u d x
  rw[ha,hv,hr] at key
  rw[hp,hv,hr] at rel
  clear * - rel key op kl
  omega
 have h:=congrArg (So x) eq
 have c:=congrArg (So x) cc
 have o:=congrArg (So x) oo
 rw[zln x hn d.pn,zln x cn on] at h
 rw[zlp x cn,zln x d.vn an] at c
 rw[zlp x on] at o
 have hh:So x H%2=0:=AqY x hn hd
 have ww:So x W%2=0:=AqY x wn wd
 have m:=LP d x wn hw
 obtain ⟨bb,uu⟩:=zlD d x dn an
 norm_num only[Nat.cast_ofNat] at c o
 rw[hp] at h
 rw[hv] at c
 rw[hp,hr,hv] at bb
 rw[ha,hp,hv,hk] at uu
 rw[ha,hp,hv,hk,hr] at m
 have eo:So x d.o=0∨So x d.o=2:=OD ho op o
 clear * - h c o hh ww m bb uu eo
 rcases eo with eo|eo<;>rw[eo] at m bb uu o
 ·clear * - m ww;omega
 clear * - h c o hh bb uu;omega

private theorem M9 (d:Data) {C O H U W:E}
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hu:H/d.o=U^2)
    (hy:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)):
    d.o*(W+d.R/d.P*U)^4=d.Q+d.V^3/d.P^4:=by
 have pp:=d.pivot
 have pn:=d.pn
 have on:=d.onz
 have c:d.o*d.P^2*U^4=d.V*d.aux:=by
  rw[show U^4=(U^2)^2 by ring,←hu]
  have f:=congrArg (·^2) eq
  simp only [mul_pow,oo,cc] at f
  field_simp
  linear_combination f
 have e:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by
  rw[hy]
  unfold den at pp
  field_simp
  linear_combination -(d.R)*pp+(d.lam*d.a^2*d.R^5*d.P^2-d.k*d.R*d.P^2)*CharTwo.two_eq_zero (R:=E)
 have n:d.aux*d.R^4=d.k*d.P^4+d.V^2*d.den:=by
  unfold aux
  rw[show (d.k*d.o^2*d.V^2+d.lam*d.a^2*d.P^2*d.den)*d.R^4=
   d.k*d.o^2*d.V^2*d.R^4+(d.lam*d.a^2*d.R^4*d.P^2)*d.den by ring]
  have q:d.lam*d.a^2*d.R^4*d.P^2=d.k*d.den+d.V^2:=by
   rw[←pp,add_comm (d.V^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[q,add_mul,show d.k*d.den*d.den=d.k*d.den^2 by ring,den,add_pow_char _ _ 2]
  linear_combination (d.k*d.o^2*d.V^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 have v:d.k^2*d.o*d.R^2+d.k*d.V=d.Q*d.P^2:=by
  unfold V P
  rw[d.rel]
  linear_combination (d.k^2*d.o*d.R^2)*CharTwo.two_eq_zero (R:=E)
 rw[show (W+d.R/d.P*U)^4=((W+d.R/d.P*U)^2)^2 by ring,add_pow_char _ _ 2,e,
    add_pow_char _ _ 2,add_pow_char _ _ 2]
 field_simp
 have nn:d.V^2*d.den=d.V^2*d.P^2+d.o*d.R^2*d.V^3:=by unfold den;ring
 linear_combination d.P^4*v+d.R^4*c+d.V*n+d.V*nn+
    (d.o*d.R^2*d.V^4)*CharTwo.two_eq_zero (R:=E)

private theorem MZ (d:Data) {b B:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2)
    (bn:b≠0) (bb:d.o*B^4=d.Q+d.V^3/d.P^4) (bd:Ou B≠0):
    8*Mb (Ou B)≤Mb b-2*Mb d.o∨
    8*Mb (Ou B)≤6*Mb d.V-8*Mb d.P-2*Mb d.o∨
    8*Mb (Ou B)≤16:=by
 obtain ⟨low,high,lp,ls,_,de⟩:=usP 4 (by decide)
 change low.natDegree<16 at ls
 change LY=low+high^16 at de
 let f:=B+(KT high)^2
 have eq:Ou f=Ou B:=by unfold f;rw[ufR,uhJ,add_zero]
 have fn:f≠0:=fun e=>bd (by rw[←eq,e,umm])
 have e:d.o^2*f^8=d.lam*b+(d.V^3/d.P^4)^2+KT low*d.o^2:=by
  have w:(B+(KT high)^2)^(2^3)=B^(2^3)+((KT high)^2)^(2^3):=add_pow_char_pow _ _ 2 3
  rw[←pow_mul] at w
  change f^8=B^8+(KT high)^16 at w
  have q:=congrArg (·^2) bb
  rw[mul_pow,←pow_mul,add_pow_char _ _ 2,bg,de,map_add,map_pow] at q
  rw[w,mul_add]
  change d.o^2*B^8=_ at q
  rw[q]
  linear_combination ((KT high)^16*d.o^2)*CharTwo.two_eq_zero (R:=E)
 have on:=pow_ne_zero 2 d.onz
 have ne:=mul_ne_zero on (pow_ne_zero 8 fn)
 have h:=zlL (show d.lam*b+(d.V^3/d.P^4)^2+KT low*d.o^2≠0 by rw[←e];exact ne)
   (Mb b) (6*Mb d.V-8*Mb d.P) (16+2*Mb d.o)
   (by intros;rw[uc8 d.ln bn,d.ld];omega)
   (by
     intros
     rw[udA (div_ne_zero (pow_ne_zero 3 d.vn) (pow_ne_zero 4 d.pn)),
       ufz (pow_ne_zero 3 d.vn) (pow_ne_zero 4 d.pn),udA d.vn,udA d.pn]
     omega)
   (by
     intros
     have ln:KT low≠0:=nz _ (fun z=>by rw[z,natDegree_zero] at lp;omega)
     rw[uc8 ln on,udA d.onz,AAJ];omega)
 rw[←e,uc8 on (pow_ne_zero 8 fn),udA d.onz,udA fn] at h
 have u:=ujh f (by rwa[eq])
 rw[eq] at u
 clear * - u h
 omega


private theorem N0 (d:Data) {b C O H W:E}
    (bg:d.Q^2=d.lam*b+KT LY*d.o^2) (bn:b≠0)
    (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hd:Ou H=0)
    (nc:2*Mb C≤2*Mb d.a+6*Mb d.P-Mb d.o-2*Mb d.R)
    (hw:W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))
    (wd:Ou W≠0):
    2*Mb (Ou W)≤Mb d.a+Mb d.R-Mb d.o∨
    8*Mb (Ou W)≤Mb b-2*Mb d.o∨
    8*Mb (Ou W)≤6*Mb d.V-8*Mb d.P-2*Mb d.o∨
    8*Mb (Ou W)≤16:=by
 obtain ⟨U,hu⟩:=(uh9 (H/d.o)).mp (by rw[uv7 _ _ d.onz,hd,d.od];ring)
 have un:U≠0:=fun h=>div_ne_zero hn d.onz (by rw[hu,h];ring)
 let ABn:=d.R/d.P*U
 let B:=W+ABn
 have hb:d.o*B^4=d.Q+d.V^3/d.P^4:=M9 d cc oo eq hu hw
 have zd:2*Mb ABn≤Mb d.a+Mb d.R-Mb d.o:=by
  have q:=congrArg Mb hu
  have h:=congrArg Mb eq
  have o:=congrArg Mb oo
  rw[ufz hn d.onz,udA un] at q
  rw[uc8 hn d.pn,uc8 cn on] at h
  rw[udA on] at o
  unfold ABn
  rw[uc8 (div_ne_zero d.rn d.pn) un,ufz d.rn d.pn]
  clear * - q h o nc
  omega
 have dw:Ou W=Ou B+Ou ABn:=by
  unfold B;rw[ufR,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 by_cases up:2*Mb (Ou W)≤Mb d.a+Mb d.R-Mb d.o
 ·exact .inl up
 have bn':Ou B≠0:=by
  intro u
  rw[u,zero_add] at dw
  have h:=ujh ABn (by rwa[←dw])
  rw[←dw] at h
  clear * - h zd up
  omega
 have lim:Mb (Ou W)≤Mb (Ou B):=by
  by_cases zd':Ou ABn=0
  ·rw[dw,zd',add_zero]
  have h:=ujh ABn zd'
  have a:=ukm (show Ou B+Ou ABn≠0 by rwa[←dw])
  rw[←dw] at a
  clear * - h zd up a
  omega
 have hh:=MZ d bg bn hb bn'
 clear * - hh lim
 omega

private theorem Ln (d:Data) (kd:Ou d.k=0) (qd:Ou d.Q=0)
    (fr:Ou (d.R*d.P)=0) {g:E} (gl:g^2=d.lam):
    ∃ W:E,W^2=(d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2)∧
      W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3:=by
 have vd:Ou d.V=0:=by
  rw[V,d.rel,ugO,kd,ufR,ugO,ugO d.Q,d.od,qd,uhJ,uhJ]
  ring
 have dr:Ou (d.R/d.P)=0:=by rw[uv7 _ _ d.pn,←ugO,fr,zero_div]
 have ld:Ou d.lam=0:=by rw[←gl,uhJ]
 have dw:Ou ((d.R/d.P)^3*(d.k*d.o*d.V+d.lam*d.a^2*d.R^2*d.P^2))=0:=by
  rw[show (d.R/d.P)^3=(d.R/d.P)^2*(d.R/d.P) by ring,ugO,ugO,uhJ,dr,ufR,
    ugO (d.k*d.o),ugO d.k,kd,d.od,vd,ugO _ (d.P^2),ugO _ (d.R^2),ugO d.lam,ld,uhJ,uhJ,uhJ]
  ring
 obtain ⟨W,hw⟩:=(uh9 _).mp dw
 refine ⟨W,hw.symm,?_⟩
 rw[←hw]
 have pp:=d.pivot
 have pn:=d.pn
 unfold den at pp
 field_simp
 linear_combination -(d.R)*pp+(d.lam*d.a^2*d.R^5*d.P^2-d.k*d.R*d.P^2)*CharTwo.two_eq_zero (R:=E)

private theorem Mx (a k o p v r l i j y e:ℤ)
    (ACX:0≤4*(a-a%2)+p+5*v+28*l-4*i+3*r+k+o)
    (AM1:0≤6*a-4*(a%2)+3*p+4*v+28*l-4*i+5*r)
    (m:min (k+o+v) (2*a+2*r+2*p)+3*(r-p)≤2*y)
    (n:y-y%2≤e):
    0≤2*a+0*o+0*k+2*p+2*v+0*r+14*l+(-2)*i+0*j+(-2)*(a%2)+1*e:=by
 rw[←le_sub_iff_add_le,min_le_iff] at m
 have lo:0≤2*(a-a%2+p+v+7*l-i)+y:=by
  rcases m with m|m
  ·linarith only [ACX,m]
  ·linarith only [AM1,m]
 clear ACX AM1 m
 omega


def HT0 (a o k p v r l i z t:ℤ):Prop:=
 let x:=2*(a-z)+2*p+2*v+14*l-2*i
 2*v=k+2*p∨
 0≤9*(a-z)+2*o+12*p+12*v+4*r+96*l-24*i∨
 0≤2*x+a+r-o∨0≤4*x+t-o∨0≤4*x+3*v-4*p-o∨0≤x+2

set_option maxHeartbeats 500000 in
private theorem Md (d:Data) (D:Mt) (ad:d.a=KT (D.gj 2)) (Kw:∀i,D.k i≤3)
    (ON:∀x:L,YC d x (uem D x) (oM D x))
    (extra:∀x:L,B9B (So x d.a) (So x d.k) (So x d.V) (So x d.R) (So x d.Q) (uem D x) (oM D x))
    (kd:Ou d.k=0) (qd:Ou d.Q=0)
    (fl:Ou (d.R*d.T)=0) {g:E} (gl:g^2=d.lam)
    {b:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2) (bn:b≠0)
    {t:ℤ} (bt:Mb b≤2*t)
    {C O H:E} (dn:d.den≠0) (an:d.aux≠0) (cn:C≠0) (on:O≠0) (hn:H≠0)
    (cc:C^2=d.V*d.aux) (oo:O^2=d.o) (eq:H*d.P=C*O)
    (hd:Ou H=0)
    (nc:2*Mb C≤2*Mb d.a+6*Mb d.P-Mb d.o-2*Mb d.R):
    HT0 (Mb d.a) (Mb d.o) (Mb d.k)
      (Mb d.P) (Mb d.V) (Mb d.R)
      ((D.n0+D.n1:ℕ):ℤ) D.n1 (uby.Px (D.gj 2)).natDegree t:=by
 unfold HT0
 dsimp only
 have fr:Ou (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl]
  ring
 obtain ⟨W,hw,hw'⟩:=Ln d kd qd fr gl
 by_cases wn:W=0
 ·left
  have h:d.k*d.R/d.P=d.R*d.V^2/d.P^3:=by
   rw[wn,zero_pow (by decide:2≠0)] at hw'
   exact add_right_cancel (hw'.symm.trans (CharTwo.add_self_eq_zero _).symm)
  have j:=congrArg Mb h
  rw[ufz (mul_ne_zero d.kn d.rn) d.pn,uc8 d.kn d.rn,
     ufz (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
     uc8 d.rn (pow_ne_zero 2 d.vn),udA d.vn,udA d.pn] at j
  exact OB j
 right
 have rp (x:L):(So x d.R+So x d.P)%2=0:=by
  rw[←zln x d.rn d.pn]
  exact AqY x (mul_ne_zero d.rn d.pn) fr
 have rows (x:L):=MT (ON x).lo (ON x).one (ON x).ha (ON x).ho (AqY x d.onz d.od)
   (ON x).ht (ON x).hk (ON x).ev (ON x).sub (ON x).hv (ON x).fj (ON x).v0
   (ON x).reg (extra x).1.1 (rp x) (ON x).B9M (extra x).2.1 (extra x).2.2
 by_cases wd:Ou W=0
 ·left
  have sl:=d.L6 D ad Kw d.a d.an 9 2 0 12 12 4 96 (-24) 0 (-9) 0 (fun x=>by
   rcases (rows x).2.2 with h|⟨a,p,v,r,o⟩
   ·clear * - h;omega
   have kl:-2≤So x d.k:=by
    have l:=(ON x).lo
    have u:=(ON x).hk
    exact OC l u
   exact (M8 d x (ON x).ho kl dn an cn on hn wn cc oo eq hd wd hw a p v r o).elim) (by decide)
  linarith only [sl]
 right
 have sl:=d.L6 D ad Kw _ wd 2 0 0 2 2 0 14 (-2) 0 (-2) 1 (fun x=>by
  obtain ⟨ACX,AM1,_⟩:=rows x
  have m:=(LP d x wn hw).1
  have n:=zls x wn wd
  exact Mx (So x d.a) (So x d.k) (So x d.o) (So x d.P) (So x d.V) (So x d.R)
    (oM D x) (uem D x) (uk3 D x) (So x W) (So x (Ou W)) ACX AM1 m n) (by decide)
 have lim:=N0 d bg bn cn on hn cc oo eq hd nc hw wd
 rcases lim with lim|lim|lim|lim
 ·left;linarith only [lim,sl]
 ·right;left;linarith only [lim,sl,bt]
 ·right;right;left;linarith only [lim,sl]
 ·right;right;right;linarith only [lim,sl]

private theorem Mr (d:Data) (kd:Ou d.k=0) (qd:Ou d.Q=0)
 (fr:Ou (d.R*d.P)=0) {g U:E} (gl:g^2=d.lam) (gd:Ou g=0)
 (hu:U^2=d.k*d.R/d.P) (un:U≠0):
 ∃ B:E,B^2=d.R/d.P*d.aux∧Ou (B*U)=g*d.V*Ou (d.a*d.R):=by
 have pn:=d.pn
 have rn:=d.rn
 have pp:=d.pivot
 have n:d.aux*d.R^4=d.k*d.P^4+d.V^2*d.den:=by
  unfold aux
  rw[show (d.k*d.o^2*d.V^2+d.lam*d.a^2*d.P^2*d.den)*d.R^4=
   d.k*d.o^2*d.V^2*d.R^4+(d.lam*d.a^2*d.R^4*d.P^2)*d.den by ring]
  have q:d.lam*d.a^2*d.R^4*d.P^2=d.k*d.den+d.V^2:=by
   rw[←pp,add_comm (d.V^2),add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw[q,add_mul,show d.k*d.den*d.den=d.k*d.den^2 by ring,den,add_pow_char _ _ 2]
  linear_combination (d.k*d.o^2*d.V^2*d.R^4)*CharTwo.two_eq_zero (R:=E)
 let C:=d.k*(d.P/d.R)+g*d.V*(d.a*d.R)+d.V^2/(d.R*d.P)
 refine ⟨C/U,?_,?_⟩
 ·rw[div_pow,div_eq_iff (pow_ne_zero 2 un),hu]
  unfold C
  rw[add_pow_char _ _ 2,add_pow_char _ _ 2,mul_pow (g*d.V),mul_pow g,gl]
  field_simp
  linear_combination -d.k*n+d.V^2*pp
 rw[div_mul_cancel₀ _ un]
 have vd:Ou d.V=0:=by
  rw[V,d.rel,ugO,kd,ufR,ugO,ugO d.Q,d.od,qd,uhJ,uhJ]
  ring
 have dr:Ou (d.P/d.R)=0:=by rw[uv7 _ _ d.rn,←ugO,mul_comm d.P,fr,zero_div]
 have vv:Ou (d.V^2/(d.R*d.P))=0:=by
  rw[uv7 _ _ (mul_ne_zero d.rn d.pn),uhJ,fr];ring
 unfold C
 rw[ufR,ufR,ugO d.k,kd,dr,ugO (g*d.V),ugO g,gd,vd,vv]
 ring
def HU3 (a o k p v r l i j z T t ε:ℤ):Prop:=
 let dd:=t+4*ε-a-2097156-4*T
 let bb:=2*a+5*p-o-r-v
 let b:=a-z+2*p+14*l-10*j-(r-T)
 let w:= -2*(a-z)+12*p-12*r+60*l-12*i-30*j+3*bb
 (0≤b+2*v+t+o)∨(0≤4*b+4*bb+dd)∨(0≤b+bb+8)∨
 (2*v=k+2*p)∨(0≤4*w+3*dd)∨(0≤w+24)∨(0≤w+3*(r+2*v-3*p))∨
 (0≤15*(a-z)+12*p+16*v+8*r+108*l-32*i-54*j)

private theorem Lo {a b:E} (n:a+b≠0) (x y:ℤ) (hx:a≠0→8*Mb a≤x) (hy:b≠0→8*Mb b≤y):
    8*Mb (a+b)≤max x y:=by
 by_cases ha:a=0
 ·rw[ha,zero_add] at n ⊢
  exact le_trans (hy n) (le_max_right _ _)
 by_cases hb:b=0
 ·rw[hb,add_zero] at n ⊢
  exact le_trans (hx n) (le_max_left _ _)
 have z:=ukm n
 specialize hx ha
 specialize hy hb
 omega

private theorem MP (d:Data) {W U:E}
 (hu:U^2=d.k*d.R/d.P) (hw:W^2=d.k*d.R/d.P+d.R*d.V^2/d.P^3)
 (dd:ℤ) (wu:Ou U≠0→8*Mb (Ou U)≤dd)
 (wd:Ou W≠0):
 8*Mb (Ou W)≤max dd (4*(Mb d.R+2*Mb d.V-3*Mb d.P)):=by
 have ll:(W+U)^2=d.R*d.V^2/d.P^3:=by
  rw[add_pow_char _ _ 2,hw,hu,add_comm (d.k*d.R/d.P),add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have ln:W+U≠0:=by
  intro z
  exact div_ne_zero (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn) (by rw[←ll,z];ring)
 have le:=congrArg Mb ll
 rw[udA ln,ufz (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),uc8 d.rn (pow_ne_zero _ d.vn),udA d.vn,udA d.pn] at le
 have wt:Ou W=Ou U+Ou (W+U):=by
  rw[ufR,add_comm (Ou W),←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 rw[wt] at wd ⊢
 apply Lo wd _ _ wu
 intro h
 have lo:=ujh _ h
 norm_num only [Nat.cast_ofNat] at le
 clear * - lo le
 omega

private theorem MN (d:Data) {g B U:E} (gl:g^2=d.lam) (un:U≠0) (bn:B≠0)
 (dd t:ℤ) (wu:Ou U≠0→8*Mb (Ou U)≤dd)
 (db:Ou (B*U)=g*d.V*Ou (d.a*d.R))
 (up:2*Mb (Ou (d.a*d.R))≤t)
 (bd:Ou B≠0):
 8*Mb (Ou B)+8*Mb U≤
 max (8*Mb d.V+4*t) (8*Mb B+dd):=by
 rw[ugO] at db
 have b0:Ou B*U=g*d.V*Ou (d.a*d.R)+B*Ou U:=by
  rw[←db,add_assoc,CharTwo.add_self_eq_zero,add_zero]
 have n:=mul_ne_zero bd un
 rw[←mul_add,←uc8 bd un,b0]
 rw[b0] at n
 apply Lo n
 ·intro h
  have gn:g≠0:=fun z=>d.ln (by rw[←gl,z];ring)
  have dn:Ou (d.a*d.R)≠0:=fun z=>h (by rw[z,mul_zero])
  have ge:=congrArg Mb gl
  rw[udA gn,d.ld] at ge
  rw[uc8 (mul_ne_zero gn d.vn) dn,uc8 gn d.vn]
  norm_num only [Nat.cast_ofNat] at ge
  clear * - up ge
  omega
 intro h
 have dn:Ou U≠0:=fun z=>h (by rw[z,mul_zero])
 rw[uc8 bn dn]
 specialize wu dn
 clear * - wu
 omega

private theorem N4 (a o k p v r l i j m e:ℤ) (row:0≤a-a%2+2*p+14*l-10*j+2*(m-m%2)) (low:m-m%2≤e):
 0≤1*a+0*o+0*k+2*p+0*v+0*r+14*l+0*i+(-10)*j+(-1)*(a%2)+2*e:=by omega
private theorem N8 (a o k p v r l i j m w e:ℤ) (row:0≤-2*(a-a%2)+12*p-12*r+60*l-12*i-30*j+6*(m+(w-w%2))) (low:w-w%2≤e):
 0≤(-2)*a+0*o+0*k+12*p+0*v+(-12)*r+60*l+(-12)*i+(-30)*j+2*(a%2)+6*(m+e):=by omega
private theorem N5 (a o k p v r l i j:ℤ) (row:0≤15*(a-a%2)+12*p+16*v+8*r+108*l-32*i-54*j):
 0≤15*a+0*o+0*k+12*p+16*v+8*r+108*l+(-32)*i+(-54)*j+(-15)*(a%2)+0*a:=by omega

private theorem Mo (d:Data) (D:Mt)
 (ON:∀x:L,YC d x (uem D x) (oM D x))
 (Kw:∀i,D.k i≤3)
 (BTi:∀x:L,uk3 D x=0∨uk3 D x=1∧
     4-3*oM D x≤So x d.k∧4-3*oM D x≤So x d.P∧
     4≤So x d.V+max 0 (-(So x d.a+2*So x d.R)))
 (extra:∀x:L,B9B (So x d.a) (So x d.k) (So x d.V) (So x d.R) (So x d.Q) (uem D x) (oM D x))
 (kd:Ou d.k=0) (qd:Ou d.Q=0)
 (fl:Ou (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:Ou g=0)
 {H:E} (hn:H≠0) (norm:H/d.a=(KT LY)^3*d.R^4+(KT LY)^4*d.T^4)
 (t ε:ℤ) (hd:Mb H≤t+4194300+4*ε) (ad:d.a=KT (D.gj 2))
 (np:Ou (d.a*d.P)≠0)
 (up:2*Mb (Ou (d.a*d.P))+2*Mb d.R≤2*Mb d.P+(t+Mb d.o))
 (g1:2*Mb d.P<Mb d.o+2*Mb d.R+Mb d.V)
 (g2:Mb d.o+2*Mb d.V<Mb d.a+3*Mb d.P):
    HU3 (Mb d.a) (Mb d.o) (Mb d.k) (Mb d.P) (Mb d.V)
       (Mb d.R) ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.Px (D.gj 2)).natDegree
       (Mb d.T) t ε:=by
 unfold HU3
 dsimp only
 obtain ⟨dn,dh⟩:=d.I6u g1
 have nn:d.num≠0:=by intro z;have a:=d.Jfh z;clear * - a g2;omega
 have an:d.aux≠0:=fun e=>nn (by rw[d.cancel,e,zero_mul])
 have fr:Ou (d.R*d.P)=0:=by
  rw[P,show d.R*(d.k*d.T)=d.k*(d.R*d.T) by ring,ugO,kd,fl];ring
 have wr:Ou (d.R/d.T)=0:=by rw[uv7 _ _ d.tn,←ugO,fl,zero_div]
 obtain ⟨U,hu⟩:=(uh9 _).mp wr
 have un:U≠0:=by intro z;apply div_ne_zero d.rn d.tn;rw[hu,z,zero_pow (by decide)]
 have uh:U^2=d.k*d.R/d.P:=by
  rw[←hu,P]
  have kn:=d.kn
  have tn:=d.tn
  field_simp
 obtain ⟨B,hb,db⟩:=d.Mr kd qd fr gl gd uh un
 have bn:B≠0:=by
  intro z
  exact mul_ne_zero (div_ne_zero d.rn d.pn) an (by rw[←hb,z];ring)
 have bg:2*Mb B≤2*Mb d.a+5*Mb d.P-Mb d.o-Mb d.R-Mb d.V:=by
  have s:=congrArg Mb hb
  rw[udA bn,uc8 (div_ne_zero d.rn d.pn) an,ufz d.rn d.pn] at s
  have n:=d.nup nn
  rw[d.cancel,uc8 an dn,dh] at n
  norm_num only [Nat.cast_ofNat] at s
  clear * - s n g2
  omega
 have beq (x:L):2*So x B=So x d.R-So x d.P+So x d.aux:=by
  have s:=congrArg (So x) hb
  rw[zlp x bn,zln x (div_ne_zero d.rn d.pn) an,zlq x d.rn d.pn] at s
  simpa only [Nat.cast_ofNat] using s
 let dd:=max (t+4*ε-Mb d.a-2097156-4*Mb d.T) 15
 have wu (h:Ou U≠0):8*Mb (Ou U)≤dd:=by
  have m:=d.LLI norm hn hu.symm h
  unfold dd
  clear * - m hd
  omega
 have rp (x:L):(So x d.P+So x d.R)%2=0:=by
  have z:=AqY x (mul_ne_zero d.rn d.pn) fr
  rw[map_mul,Tp x (AQs d.rn) (AQs d.pn),add_comm] at z
  exact z
 have site (x:L):FHY (So x d.a) (So x d.k) (So x d.P) (So x d.V)
    (So x d.R) (uem D x) (oM D x) (uk3 D x):=by
  have u:=ON x
  have p2:=AqY x (mul_ne_zero d.rn d.pn) fr
  rw[map_mul,Tp x (AQs d.rn) (AQs d.pn),add_comm] at p2
  obtain ⟨⟨kr,_⟩,uu,_⟩:=extra x
  have jj:=BTi x
  have lj:=Ibw D x
  refine ⟨u.ha,u.ht,u.hk,u.ek,u.ev,u.lo,u.one,u.sub,?_,lj,?_,?_,u.fj,?_,u.reg,uu,kr,p2⟩
  ·exact jj.imp_right And.left
  ·have ht:=u.ht;clear * - ht jj;omega
  ·have hv:=u.hv;have fj:=u.fj;have ll:=u.lo;have il:=u.sub;clear * - hv fj ll il jj lj;omega
  ·have v0:=u.v0;have ll:=u.lo;clear * - v0 ll jj;omega
 by_cases bd:Ou B≠0
 ·have rr:2*Mb (Ou (d.a*d.R))≤t+Mb d.o:=by
   obtain ⟨e,he⟩:=(uh9 (d.Q*d.o)).mp (by rw[ugO,qd,d.od];ring)
   obtain ⟨c,hc⟩:=(uh9 d.k).mp kd
   have Cit:=(d.HT6 gl qd gd kd fl he.symm hc.symm).2
   have nr:Ou (d.a*d.R)≠0:=fun z=>mul_ne_zero np d.rn (by rw[Cit,z,zero_mul])
   have q:=congrArg Mb Cit
   rw[uc8 np d.rn,uc8 nr d.pn] at q
   clear * - up q
   omega
  have ub:=d.MN gl un bn dd _ wu db rr bd
  have ug:=congrArg Mb hu
  rw[ufz d.rn d.tn,udA un] at ug
  norm_num only [Nat.cast_ofNat] at ug
  have ch:=d.L6 D ad Kw (Ou B) bd 1 0 0 2 0 0 14 0 (-10) (-1) 2 (fun x=>by
   have ss:=ON x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.C5u x
   have ⟨⟨d1,d2,d3⟩,⟨e1,e2,e3⟩⟩:=d.zlD x dn an
   have row:=@Row78B.row (So x d.a) (So x d.Q) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (uem D x) (oM D x) (uk3 D x) (So x d.den) (So x d.aux) (So x B) 0
      (site x) (extra x) ss.hq ss.ho ss.B9M (AqY x d.qn qd)
      (AqY x d.onz d.od) u1 u2 u3 v1 v2 v3 (BTi x) ss.Cfr ss.neg (rp x)
      d1 d2 d3 e1 e2 e3 (beq x)
   have low:=zls x bn bd
   exact N4 (So x d.a) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (oM D x) (uem D x) (uk3 D x) (So x B) (So x (Ou B)) row low) (by decide)
  unfold dd at ub
  clear * - ch ug ub bg
  omega
 right;right;right
 replace bd:=not_ne_iff.mp bd
 obtain ⟨W,hw,hw'⟩:=Ln d kd qd fr gl
 by_cases wn:W=0
 ·left
  have h:d.k*d.R/d.P=d.R*d.V^2/d.P^3:=by
   rw[wn,zero_pow (by decide:2≠0)] at hw'
   exact add_right_cancel (hw'.symm.trans (CharTwo.add_self_eq_zero _).symm)
  have j:=congrArg Mb h
  rw[ufz (mul_ne_zero d.kn d.rn) d.pn,uc8 d.kn d.rn,
     ufz (mul_ne_zero d.rn (pow_ne_zero 2 d.vn)) (pow_ne_zero 3 d.pn),
     uc8 d.rn (pow_ne_zero 2 d.vn),udA d.vn,udA d.pn] at j
  exact OB j
 right
 by_cases wd:Ou W≠0
 ·have ub:=d.MP uh hw' dd wu wd
  have ch:=d.L6 D ad Kw (B*Ou W) (mul_ne_zero bn wd) (-2) 0 0 12 0 (-12) 60 (-12) (-30) 2 6 (fun x=>by
   have ss:=ON x
   have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.C5u x
   have ⟨⟨d1,d2,d3⟩,⟨e1,e2,e3⟩⟩:=d.zlD x dn an
   have ⟨w1,w2⟩:=d.LP x wn hw
   have row:=@Row78W.row (So x d.a) (So x d.Q) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (uem D x) (oM D x) (uk3 D x) (So x d.den) (So x d.aux) (So x B) (So x W)
      (site x) (extra x) ss.hq ss.ho ss.B9M (AqY x d.qn qd)
      (AqY x d.onz d.od) u1 u2 u3 v1 v2 v3 (BTi x) ss.Cfr ss.neg (rp x)
      d1 d2 d3 e1 e2 e3 (beq x) (AqY x bn bd) w1 w2
   rw[zln x bn wd]
   have low:=zls x wn wd
   exact N8 (So x d.a) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (oM D x) (uem D x) (uk3 D x) (So x B) (So x W) (So x (Ou W)) row low) (by decide)
  rw[uc8 bn wd] at ch
  unfold dd at ub
  clear * - ch ub bg
  omega
 right;right;right
 replace wd:=not_ne_iff.mp wd
 have ch:=d.L6 D ad Kw d.a d.an 15 0 0 12 16 8 108 (-32) (-54) (-15) 0 (fun x=>by
  have ss:=ON x
  have ⟨⟨u1,u2,u3⟩,⟨v1,v2,v3⟩⟩:=d.C5u x
  have ⟨⟨d1,d2,d3⟩,⟨e1,e2,e3⟩⟩:=d.zlD x dn an
  have ⟨w1,w2⟩:=d.LP x wn hw
  have row:=@Row78C.row (So x d.a) (So x d.Q) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (uem D x) (oM D x) (uk3 D x) (So x d.den) (So x d.aux) (So x B) (So x W)
     (site x) (extra x) ss.hq ss.ho ss.B9M (AqY x d.qn qd)
     (AqY x d.onz d.od) u1 u2 u3 v1 v2 v3 (BTi x) ss.Cfr ss.neg (rp x)
     d1 d2 d3 e1 e2 e3 (beq x) (AqY x bn bd) w1 w2 (AqY x wn wd)
  exact N5 (So x d.a) (So x d.o) (So x d.k) (So x d.P) (So x d.V) (So x d.R) (oM D x) (uem D x) (uk3 D x) row) (by decide)
 clear * - ch
 omega

end Data

def FmX (a o k u r T b l i j z t ε:ℤ):Prop:=
 let p:=k+T
 let v:=k+u
 HT2 a o k p v r l i j z T t ε∨
 ((2*k-4*r≤2*(t+o)∧b≤2*t∧7+2*o≤2*t)→
   (-5*v-28*l+4*i+20*j+2*r≤2*p+t+o∧¬ HU2 a o p v r l i j (t+o) (Data.HT0 a o k p v r l i z t)∧
     (2*p<o+2*r+v→ o+2*v<a+3*p→Data.HU3 a o k p v r l i j z T t ε)))

namespace Data
variable (d:Data) (D:Mt)
 (ON:∀x:L,YC d x (uem D x) (oM D x))
 (Kw:∀i,D.k i≤3)
 (BTi:∀x:L,uk3 D x=0∨uk3 D x=1∧
     4-3*oM D x≤So x d.k∧4-3*oM D x≤So x d.P∧
     4≤So x d.V+max 0 (-(So x d.a+2*So x d.R)))
 (extra:∀x:L,B9B (So x d.a) (So x d.k) (So x d.V) (So x d.R) (So x d.Q) (uem D x) (oM D x))
 (kd:Ou d.k=0) (qd:Ou d.Q=0)
 (fl:Ou (d.R*d.T)=0)
 {g:E} (gl:g^2=d.lam) (gd:Ou g=0)
include ON Kw BTi extra kd qd fl gl gd

set_option maxHeartbeats 3200000
theorem Os0 {b H:E} (bg:d.Q^2=d.lam*b+KT LY*d.o^2) (bn:b≠0)
    (hn:H≠0) (norm:H/d.a=(KT LY)^3*d.R^4+(KT LY)^4*d.T^4)
    (t ε:ℤ) (hd:Mb H≤t+4194300+4*ε) (ad:d.a=KT (D.gj 2)):
    FmX (Mb d.a) (Mb d.o) (Mb d.k) (Mb d.u)
     (Mb d.R) (Mb d.T) (Mb b) ((D.n0+D.n1:ℕ):ℤ)
     D.n1 D.n3 (uby.Px (D.gj 2)).natDegree t ε:=by
 unfold FmX
 dsimp only
 have dp:Mb d.P=Mb d.k+Mb d.T:=uc8 d.kn d.tn
 have dv:Mb d.V=Mb d.k+Mb d.u:=uc8 d.kn d.un
 rw[←dp,←dv]
 by_cases np:Ou (d.a*d.P)=0
 ·exact .inl (d.D28 D ON Kw BTi extra kd qd fl gl gd hn norm t ε hd ad np)
 right
 rintro ⟨h1,h2,h3⟩
 have up (h:Ou (d.a*d.P)≠0):
     2*Mb (Ou (d.a*d.P))+2*Mb d.R≤2*Mb d.P+(t+Mb d.o):=by
  have H1:=d.Ogl bg bn gl qd gd kd fl h
  clear * - h1 h2 h3 H1
  omega
 have lo:=d.Orf D ON Kw BTi extra kd qd fl gl gd
 refine ⟨by linarith only [lo np,up np],?_,d.Mo D ON Kw BTi extra kd qd fl gl gd hn norm t ε hd ad np (up np)⟩
 intro gt
 apply np
 apply Op2 d D ON Kw BTi (fun x=>(extra x).1.1) kd qd fl gl (t+Mb d.o)
   (d.Md D ad Kw ON extra kd qd fl gl bg bn h2)
 ·simpa only [Nat.cast_add] using gt
 ·exact up
 ·exact lo
end Data


set_option maxRecDepth 4900
set_option maxHeartbeats 3200000

theorem SSO {D:Mt}
  (s:Ra D) (p0:s.P0≠0)
  (p q r:K[X]) (qn:q≠0)
  (p2:p^2=(D.gj 2*D.gj 0).derivative)
  (q2:q^2=(D.gj 2*D.gj 1).derivative) (r2:r^2=(D.gj 1*D.gj 0).derivative)
  (On:ABB (udN D)≠0)
  (qd:q.derivative=0) (prod:umN D q=0)
  (R T:E) (Tn:T≠0) (norm:(D.f1.map KT).eval (iV s)/KT (D.gj 2)=
   (KT LY)^3*R^4+(KT LY)^4*T^4)
  (Kw:∀i,D.k i≤3) (Rn:R≠0)
  (ADn:∀ i,D.f0.map (evalRingHom (BinaryIRSProfile.domain i))≠0∨
   D.f1.map (evalRingHom (BinaryIRSProfile.domain i))≠0):
  Bound ((D.gj 2).natDegree) (Mb (ABB (udN D)))
    (Mb (udG p q r)) (Mb (ud5 s q r))
    (Mb R) (Mb T) (D.n0+D.n1) D.n1 (Mb (udN D)) (uby.Px (D.gj 2)).natDegree D.n3
    (((D.Mg:ℤ)-5242874)+4*max 0 (Mb (iV s)-wY)-
      ((D.gj 2).natDegree:ℤ)-2097156-4*Mb T)∧
    (GSo ((D.Mg:ℤ)-5242874) (D.gj 2).natDegree (Mb (udG p q r))
       (Mb T) ((D.n0+D.n1:ℕ):ℤ) (max 0 (Mb (iV s)-wY))→
     FmX (D.gj 2).natDegree (Mb (ABB (udN D)))
      (Mb (udG p q r)) (Mb (ud5 s q r))
      (Mb R) (Mb T) (Mb (udN D))
      ((D.n0+D.n1:ℕ):ℤ) D.n1 D.n3 (uby.Px (D.gj 2)).natDegree
      ((D.Mg:ℤ)-5242874) (max 0 (Mb (iV s)-wY))):=by
 have bn:D.gj 1≠0:=fun z=>p0 (ICp s z)
 have bN:udN D≠0:=div_ne_zero (nz _ (mul_ne_zero D.ucc bn)) Mn
 let k:=udG p q r
 let u:=ud5 s q r
 let Q:=KT q
 let a:=KT (D.gj 2)
 let o:=ABB (udN D)
 let lam:=KT (C (LY.coeff 1))
 have kn:k≠0:=ukF s p q r p2 q2 r2
 have un:u≠0:=ukT s p0 q r q2 r2
 have qN:Q≠0:=nz _ qn
 have an:a≠0:=nz _ D.ucc
 have ln:lam≠0:=nz _ (C_ne_zero.mpr ue4.2.1)
 have ld:Mb lam=0:=by unfold lam;rw[AAJ,natDegree_C,Nat.cast_zero]
 have qd':Ou Q=0:=by unfold Q;rw[ufU,qd,map_zero]
 have od:Ou o=0:=by
  change Ou (Q*o)=0 at prod
  rw[ugO,qd',zero_mul,zero_add] at prod
  exact (mul_eq_zero.mp prod).resolve_left qN
 obtain ⟨comp,_,kd⟩:=u4w s p q r p2 q2 r2 R T norm
 have LL:Ou k=0:=by
  change Ou k=umN D q*R^2 at kd
  rw[kd,prod,zero_mul]
 have rel:u=o*R^2+Q*T^2:=by
  unfold u ud5
  rw[add_comm (KT r),comp,mul_comm ((KT LY)^2),mul_div_cancel_right₀ _ (pow_ne_zero _ Mn)]
 have ud:Ou u=0:=by
  rw[rel,ufR,ugO,ugO,od,qd',
   uhJ,uhJ]
  ring
 let d:Data:=⟨a,Q,o,k,u,R,T,lam,an,qN,On,kn,un,Rn,Tn,ln,fun x=>uiZ x _,ld,
  rel,utn s p q r p2 q2 r2 R T norm,od⟩
 have vd:Ou d.V=0:=by
  change Ou (k*u)=0
  rw[ugO,LL,ud,mul_zero,zero_mul,zero_add]
 obtain ⟨γ,γ4,lin⟩:=u0r s p q p2 q2 R T norm
 have gn:γ≠0:=by
  intro eq;apply ue4.2.1;rw[←γ4,eq,zero_pow (by decide)]
 have gl:(KT (C γ)^2)^2=lam:=by
  unfold lam
  rw[←γ4,map_pow,map_pow];ring
 have ON (x:L):Data.YC d x (uem D x) (oM D x)∧
    (uk3 D x=0∨uk3 D x=1∧
     4-3*oM D x≤Data.So x d.k∧4-3*oM D x≤Data.So x d.P∧
     4≤Data.So x d.V+max 0 (-(Data.So x d.a+2*Data.So x d.R))):=by
  let i:=uem D x
  let l:=oM D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(KT (C γ)*R)^2:=by
    unfold ukS
    rw[lin,mul_assoc,mul_comm (KT LY),mul_div_cancel_right₀ _ Mn]
   have nn:=AQs (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,Tp x (AQs an) (pow_ne_zero _ (mul_ne_zero nn (AQs Rn))),
    Vj x (mul_ne_zero nn (AQs Rn)),Tp x nn (AQs Rn),uiZ]
   simp
  have fj:2*max 0 (-J)≤A-A%2+2*l:=JnH s bn p q r qn p2 q2 r2 On qd prod R T norm Kw x
  have v0: -4*l≤Zk+max 0 (-J)+U:=(Jpl s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x).1
  have t0:max 0 (-ord x (ext T))+4*uk3 D x≤Zk+3*l:=
   u7t s p0 bn p q r qn p2 q2 r2 R T Tn norm Kw x
  have lo:l=0∨l=1:=by unfold l oM;split<;>simp
  have io:i=0∨i=1:=by unfold i uem;split<;>simp
  have il:i≤l:=(u0v D x).2
  have ha:0≤A:=by unfold A a;rw[ucj];positivity
  have hq:0≤ord x (ext Q):=by unfold Q;rw[ucj];positivity
  have th:0≤uk3 D x:=by unfold uk3;split<;>omega
  have ek:Zk%2=0:=AqY x kn LL
  have one (h:i=1):1≤2*Zk+2*U+8+A∧(A=1→Zk+U= -4→Zk= -2):=by
   have l1:l=1:=OD il h lo
   exact MyJ s p0 p q r qn p2 q2 r2 x l1 h R T norm Kw (by change 2*max 0 (-J)≤A+2;clear * - fj l1;omega)
  constructor
  swap
  ·by_cases tr:x∈uqV D
   ·have tr1:uk3 D x=1:=if_pos tr
    have P7:4≤Zk+max 0 (-J)+U:=Mv5 s p0 bn p q r qn p2 q2 r2 Kw ADn x tr
    refine .inr ⟨tr1,?_,?_,?_⟩
    ·change 4-3*l≤Zk;clear * - t0 tr1;omega
    ·rw[d.atP];change 4-3*l≤Zk+ord x (ext T);clear * - t0 tr1;omega
    ·rw[d.atV];change 4≤Zk+U+max 0 (-(A+2*B));clear * - ja P7;omega
   exact .inl (if_neg tr)
  refine ⟨lo,io,il,ha,hq,(M1n bn On od x).1,(M1n bn On od x).2,ek,AqY x d.vn vd,?_,?_,?_,?_,?_,?_,?_,?_⟩
  ·change -2*l≤Zk;clear * - lo ek t0 th;omega
  ·rw[d.atP];change -3*l≤Zk+ord x (ext T);clear * - t0 th;omega
  ·rw[d.atV];change i≤2*(Zk+U)+8*l+A
   rcases io with i0|i1
   ·rcases lo with l0|l1
    ·clear * - i0 l0 fj v0;omega
    by_cases jp:J<0
    ·have h: -3≤Zk+(-J)+U:=Jhu s p0 p q r qn p2 q2 r2 x l1 jp
     clear * - i0 l1 h fj;omega
    clear * - i0 l1 v0 ha jp;omega
   have h:=(one i1).1
   exact OD h i1 il
  ·rw[ja] at fj;exact fj
  ·rw[d.atV];change -4*l≤Zk+U+max 0 (-(A+2*B));clear * - ja v0;omega
  ·rw[d.atV];intro i1 a1 v4
   exact Sik (s:=s) γ gn lin qn r p2 q2 r2 Rn x i1 a1 ((one i1).2 a1 v4)
  ·have deriv:Ou (ext (KT (D.gj 2*D.gj 1)))=(ext Q)^2:=by
    rw[uh8,ufU,←q2,map_pow,map_pow]
   have qq:=ugV x (AQs (nz _ (mul_ne_zero D.ucc bn))) (deriv.symm ▸ pow_ne_zero 2 (AQs qN))
   rw[deriv,Vj x (AQs qN),map_mul,map_mul,Tp x (AQs an) (AQs (nz _ bn)),ucj x (D.gj 1)] at qq
   change A-A%2≤2*ord x (ext Q)
   unfold A
   clear * - qq
   omega
  ·intro h
   rw[d.atV]
   change A+2*B< -1→A+2*B-2≤Zk+U
   have hi:Zk+U< -4→ -2≤Zk+U+max 0 (-J):=(LK0 s p0 p q r qn p2 q2 r2 R T norm x).2 h
   rw[ja] at hi
   clear * - hi
   omega
 let M:=KT LY
 let H:=(D.f1.map KT).eval (iV s)
 have mn:M≠0:=Mn
 have md:Ou M=KT (C (LY.coeff 1)):=by
  dsimp only[M]
  rw[ufU,ue4.1]
 have mDn:Ou M≠0:=md.symm ▸ nz _ (C_ne_zero.mpr ue4.2.1)
 have mU:ord (0:K) (Ou M)=0:=by rw[md,AKm,rootMultiplicity_C,Nat.cast_zero]
 have HN:H≠0:=(u4a (0:K) an mn Tn mDn mU norm).1
 have h:=H9U s HN
 change Mb H≤((D.Mg:ℤ)-5242874)+4194300+4*max 0 (Mb (iV s)-wY) at h
 let Age:=(d.R/d.T)^4+M
 have he:H=(a*M^3*d.T^4)*Age:=by
  have e:=(div_eq_iff an).mp norm
  change H=((M^3*d.R^4+M^4*d.T^4)*a) at e
  unfold Age
  rw[e,div_pow]
  have tt:d.T^4≠0:=pow_ne_zero _ d.tn
  calc
   _=a*M^3*(d.R^4+M*d.T^4):=by ring
   _=a*M^3*(d.R^4/d.T^4*d.T^4+M*d.T^4):=by rw[div_mul_cancel₀ _ tt]
   _=_:=by ring
 have xn:Age≠0:=by intro z;apply HN;rw[he,z,mul_zero]
 have e:=congrArg Mb he
 have aa:Mb a=((D.gj 2).natDegree:ℤ):=AAJ _
 have mm:Mb M=2097152:=by unfold M;rw[AAJ,udu];rfl
 rw[uc8 (mul_ne_zero (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 d.tn)) xn,
  uc8 (mul_ne_zero an (pow_ne_zero 3 mn)) (pow_ne_zero 4 d.tn),uc8 an (pow_ne_zero 3 mn),udA mn,udA d.tn,aa,mm] at e
 have top:Mb Age≤((D.Mg:ℤ)-5242874)+4*max 0 (Mb (iV s)-wY)-
      ((D.gj 2).natDegree:ℤ)-2097156-4*Mb T:=by
  change Mb H=(((D.gj 2).natDegree:ℤ)+3*2097152+4*Mb T)+Mb Age at e
  clear * - h e
  omega
 have ht:=d.SKJ D rfl (fun x=>(ON x).1) Kw (fun x=>(ON x).2) (IEc q q2) bN gl LL vd qd' xn top
 change Bound (Mb (KT (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ at ht
 rw[AAJ] at ht
 refine ⟨ht,?_⟩
 intro g
 have fl:Ou (d.R*d.T)=0:=by
  apply O0x d D (fun x=>(ON x).1) LL norm HN
  rw[Data.P,uc8 d.kn d.tn]
  change 4*(Mb (udG p q r)+Mb T+4*((D.n0+D.n1:ℕ):ℤ)+Mb (KT (D.gj 2)))+
    max (Mb H-Mb (KT (D.gj 2))-6291456) (7+4*Mb T)<0
  rw[AAJ]
  unfold GSo at g
  clear * - g h
  omega
 have extra (x:L):Data.B9B (Data.So x d.a) (Data.So x d.k) (Data.So x d.V) (Data.So x d.R)
       (Data.So x d.Q) (uem D x) (oM D x):=by
  let i:=uem D x
  let l:=oM D x
  let A:=ord x (ext a)
  let J:=ord x (ext (ukS s p q))
  let B:=ord x (ext R)
  let Zk:=ord x (ext k)
  let U:=ord x (ext u)
  have ja:J=A+2*B:=by
   have h:ukS s p q=a*(KT (C γ)*R)^2:=by
    unfold ukS
    rw[lin,mul_assoc,mul_comm (KT LY),mul_div_cancel_right₀ _ Mn]
   have nn:=AQs (nz _ (C_ne_zero.mpr gn))
   unfold J A B
   rw[h,map_mul,map_pow,map_mul,Tp x (AQs an) (pow_ne_zero _ (mul_ne_zero nn (AQs Rn))),
    Vj x (mul_ne_zero nn (AQs Rn)),Tp x nn (AQs Rn),uiZ]
   simp
  have hi:=LK0 s p0 p q r qn p2 q2 r2 R T norm x
  unfold Data.B9B
  dsimp only
  rw[d.atV]
  change ((2*max 0 (-(A+2*B))≤Zk+4∧max 0 (-(A+2*B))≤1+ord x (ext Q))∧
    (uem D x=1→Zk+U< -4→ -2≤Zk+U+max 0 (-(A+2*B)))∧
    (oM D x=1→0<max 0 (-(A+2*B))→ -3≤Zk+U+max 0 (-(A+2*B))))
  rw[←ja]
  refine ⟨hi.1,hi.2,?_⟩
  intro lo lt
  have jn:J<0:=OB lt
  have ge: -3≤Zk+ -J+U:=Jhu s p0 p q r qn p2 q2 r2 x lo jn
  clear * - ge
  omega
 have lim:=d.Os0 D (fun x=>(ON x).1) Kw (fun x=>(ON x).2) extra LL qd' fl gl (uhJ _)
    (IEc q q2) bN HN norm ((D.Mg:ℤ)-5242874) (max 0 (Mb (iV s)-wY)) h rfl
 change FmX (Mb (KT (D.gj 2))) _ _ _ _ _ _ _ _ _ _ _ _ at lim
 rw[AAJ] at lim
 exact lim

end ProximityPrize.SubmissionBinaryLower.ubQ.uxW
