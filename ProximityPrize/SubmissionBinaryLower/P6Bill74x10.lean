import ProximityPrize.SubmissionBinaryLower.P6Bill74x25
import ProximityPrize.SubmissionBinaryLower.P6Site74
import ProximityPrize.SubmissionBinaryLower.CpPrior60
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
local notation "OC" a:arg b:arg => (by clear * - a b;omega)
local notation "OD" a:arg b:arg c:arg => (by clear * - a b c;omega)
set_option Elab.async false
set_option linter.all false
section
open ProximityPrize.SubmissionBinaryLower
private abbrev KU:=Int.Internal.Linear.Expr.add
private abbrev _ub:=Int.Internal.Linear.Expr.num
private abbrev _uc:=Int.Internal.Linear.Expr.var
private abbrev No:=Int.Internal.Linear.Expr.mulL
private abbrev MA:=ugQ.Lh.le
private abbrev QB:=ugQ.Lh.alt
private abbrev LD:=@Lean.RArray.branch ugQ.Lh
private abbrev Ma:=@Lean.RArray.leaf ugQ.Lh
private abbrev KS:=_ub 0
private abbrev ME:=_uc 0
private abbrev Me:=_uc 1
private abbrev NH:=LD 1 (Ma (MA KS ME)) (Ma (MA KS Me))
private abbrev Nf:=No (-1) Me
private abbrev Nw:=_ub 1
private abbrev Ol:=Ma (MA KS (KU Nf Nw))
private abbrev Oi:=_uc 3
private abbrev PG:=No (-1) Oi
private abbrev Qi:=Ma (MA KS (KU PG Nw))
private abbrev RY:=_uc 4
private abbrev Rj:=No (-1) RY
private abbrev Ss:=Ma (MA KS (KU Rj Nw))
private abbrev TJ:=_uc 2
private abbrev UF:=_uc 19
private abbrev WE:=Ma (MA KS (KU TJ UF))
private abbrev WM:=No 2 TJ
private abbrev Tt:=KU WM Oi
private abbrev XA:=Ma (MA KS (KU Tt UF))
private abbrev Wy:=_uc 7
private abbrev XV:=_uc 5
private abbrev XK:=LD 10 (Ma (MA KS Wy)) (Ma (MA KS XV))
private abbrev Yy:=_uc 8
private abbrev ZL:=_uc 6
private abbrev Yo:=LD 12 (Ma (MA KS Yy)) (Ma (MA KS ZL))
private abbrev Z8:=_uc 15
private abbrev lE:=No 4 TJ
private abbrev lM:=No 2 Oi
private abbrev vJ:=No 4 XV
private abbrev tS:=No (-1) Z8
private abbrev _rE:=KU (KU (KU lE lM) vJ) tS
private abbrev qW:=_uc 16
private abbrev _rG:=MA KS (KU tS (No 2 qW))
private abbrev _rH:=_uc 18
private abbrev yX:=No (-1) _rH
private abbrev _rJ:=Ma (MA KS (KU yX Nw))
private abbrev _rK:=_uc 20
private abbrev _rL:=_uc 21
private abbrev _rM:=No (-1) UF
private abbrev _rN:=No (-1) _rL
private abbrev _rO:=MA KS (KU (KU _rH _rM) _rN)
private abbrev _rP:=No (-2) ME
private abbrev _rQ:=KU _rP Nf
private abbrev _rR:=KU _rQ lE
private abbrev _rS:=KU (KU (KU _rR lM) RY) UF
private abbrev _rT:=LD 23 (Ma _rO) (Ma (MA KS _rS))
private abbrev _rU:=No 4 ME
private abbrev _rV:=No 2 Me
private abbrev _rW:=KU _rU _rV
private abbrev _rX:=No (-2) TJ
private abbrev _rY:=No (-2) XV
private abbrev _rZ:=KU (KU (KU _rW _rX) PG) _rY
private abbrev AUy:=_uc 9
private abbrev CkV:=No 3 AUy
private abbrev BSW:=_uc 10
private abbrev CDs:=No 32 BSW
private abbrev BMW:=_uc 13
private abbrev B5z:=No 2 BMW
private abbrev B97:=No (-1) qW
private abbrev CrX:=No (-2) _rL
private abbrev BKA:=KU _rX PG
private abbrev CrY:=KU BKA _rY
private abbrev A07:=_uc 14
private abbrev AwM:=No 2 A07
private abbrev B2D:=No 2 UF
private abbrev BA6:=MA KS (KU (KU CrY AwM) B2D)
private abbrev B2E:=KU (KU (KU CrY A07) Z8) UF
private abbrev Bpa:=Ma (QB BA6 (MA KS B2E))
private abbrev Bf9:=No 2 XV
private abbrev BnC:=KU Tt Bf9
private abbrev AtQ:=KU BnC tS
private abbrev BCy:=KU AtQ B97
private abbrev B50:=MA KS BCy
private abbrev AV7:=KU _rQ WM
private abbrev B51:=KU AV7 Oi
private abbrev CHw:=KU B51 Bf9
private abbrev CHx:=No (-2) AUy
private abbrev A1x:=KU (KU (KU CHw CHx) tS) _rM
private abbrev BnA:=Ma (QB B50 (MA KS A1x))
private abbrev C8W:=No 2 ME
private abbrev AwL:=KU C8W Me
private abbrev Czg:=KU AwL _rX
private abbrev B96:=KU Czg PG
private abbrev Cd2:=KU B96 _rY
private abbrev BbX:=No 2 AUy
private abbrev CX8:=KU (KU Cd2 BbX) Z8
private abbrev B5y:=MA KS (KU CX8 UF)
private abbrev BVS:=MA KS yX
private abbrev AyN:=_ub (-1)
private abbrev Bf8:=No (-1) ZL
private abbrev BD4:=MA KS Bf8
private abbrev CNg:=QB BD4 (MA KS (KU Oi AyN))
private abbrev BnB:=MA KS (KU XV AyN)
private abbrev Czh:=QB BVS (QB (MA KS Rj) BnB)
private abbrev B2B:=No (-1) XV
private abbrev BQ0:=MA KS B2B
private abbrev CrW:=QB BQ0 (MA KS (KU RY AyN))
private abbrev Bh5:=No (-1) Wy
private abbrev CSf:=Ma (QB BQ0 (MA KS Bh5))
private abbrev BCx:=LD 32 (Ma (QB BVS CrW)) CSf
private abbrev CHv:=No (-1) Yy
private abbrev DG9:=Ma (QB BD4 (MA KS CHv))
private abbrev CkU:=No (-1) TJ
private abbrev B2C:=KU AwL CkU
private abbrev ATd:=KU B2C PG
private abbrev AS8:=KU ATd B2B
private abbrev ASC:=No 4 ZL
private abbrev AT5:=KU AwL PG
private abbrev AT6:=No 8 ZL
private abbrev AW0:=KU AwL WM
private abbrev AX3:=KU (No 8 ME) (No 4 Me)
private abbrev AYJ:=No (-4) TJ
private abbrev AVN:=No (-2) Oi
private abbrev AYK:=KU (KU AX3 AYJ) AVN
private abbrev AZI:=No (-4) XV
private abbrev AWM:=KU (KU AYK AZI) (No 7 AUy)
private abbrev Adn:=No 4 BMW
private abbrev AcO:=No 3 UF
private abbrev AX4:=_uc 17
private abbrev Aae:=No (-1) AX4
private abbrev Af0:=MA KS Aae
private abbrev AeB:=No (-2) Yy
private abbrev AYo:=No (-1) AUy
private abbrev Af2:=No (-2) ZL
private abbrev AX5:=_uc 11
private abbrev Amu:=No 2 AX5
private abbrev Ar1:=KU (KU (KU TJ B2B) AUy) Amu
private abbrev Ap0:=No 4 AX5
private abbrev Asu:=KU (KU (KU AT5 Rj) BbX) Ap0
private abbrev AtS:=KU (KU (KU Asu B97) UF) Nw
private abbrev AmQ:=QB (MA KS (KU Ar1 UF)) (MA KS AtS)
private abbrev AVa:=No (-4) AX4
private abbrev Apz:=No (-8) Yy
private abbrev Ast:=KU _rW AYJ
private abbrev Afa:=KU Ast AVN
private abbrev Aqx:=MA KS tS
private abbrev Aqf:=KU CHw AYo
private abbrev AYI:=No (-32) BSW
private abbrev Ajq:=No (-2) BMW
private abbrev Abm:=KU AwL BbX
private abbrev AlV:=No (-1) A07
private abbrev Abn:=KU Abm AlV
private abbrev AUj:=No 4 Wy
private abbrev AWL:=MA KS (KU (KU Rj AUj) _rH)
private abbrev AMM:=MA KS (KU (KU AZI AUj) _rH)
private abbrev AwN:=No (-4) Wy
private abbrev Axk:=MA KS (KU (KU RY AwN) yX)
private abbrev Ay4:=QB (MA KS (KU RY AZI)) Axk
private abbrev AmR:=No (-4) AX5
private abbrev AXd:=MA KS (KU (KU Oi AUj) AmR)
private abbrev A08:=MA KS (KU (KU PG AwN) Ap0)
private abbrev AZH:=No (-1) AX5
private abbrev AuH:=No 2 ZL
private abbrev AtR:=_uc 12
private abbrev Ay5:=No (-1) AtR
private abbrev Aw9:=No (-16) BSW
private abbrev BCz:=KU Tt XV
private abbrev BMY:=KU (KU (KU XV AYo) AZH) AtR
private abbrev BD6:=KU (KU (KU AT5 AT6) tS) _rM
private abbrev BLP:=No 2 Wy
private abbrev BHM:=Ma (MA KS (KU AtR AX4))
private abbrev Aaf:=QB Af0 (MA KS (KU Ay5 Aae))
private abbrev BAE:=_uc 23
private abbrev BSY:=KU Abn (No 2 (_uc 24))
private abbrev BZI:=Ma (MA KS (KU BSY Nw))
private abbrev BNp:=_uc 25
private abbrev BXf:=KU (KU B2B Wy) (No 2 BNp)
private abbrev Bdg:=Ma (MA KS (KU BXf Nw))
private abbrev BgA:=KU (KU (KU _rY BLP) CDs) B5z
private abbrev BMZ:=_uc 22
private abbrev Bh7:=KU (No 25 ME) (No 12 Me)
private abbrev BkY:=KU (KU Bh7 (No (-13) TJ)) (No (-10) Oi)
private abbrev BgB:=KU (KU BkY (No (-16) XV)) (No 18 AUy)
private abbrev BnE:=KU (KU (No 5 ME) _rV) CkU
private abbrev Bpe:=KU (KU (KU BnE PG) _rY) CkV
private abbrev AsS:=KU (No 34 ME) (No 16 Me)
private abbrev BgC:=KU (KU AsS (No (-12) TJ)) (No (-7) Oi)
private abbrev Byt:=KU (KU BgC (No (-18) XV)) AUj
private abbrev B2J:=KU (KU Byt (No 23 AUy)) (No 256 BSW)
private abbrev B53:=KU (KU B2J Amu) (No 16 BMW)
private abbrev BnF:=KU (KU B53 AwM) (No (-5) AX4)
private abbrev BGN:=No 2 BMZ
private abbrev B2F:=QB (MA KS (KU UF AyN)) (MA KS _rM)
private abbrev Bvd:=No (-3) XV
private abbrev BkX:=No 3 XV
private abbrev Bve:=No (-1) BAE
private abbrev Bpb:=MA KS (KU (KU BMW Bve) AyN)
private abbrev BGM:=No (-1) BMW
private abbrev B2G:=QB Bpb (MA KS (KU BGM BAE))
private abbrev Bvf:=KU (KU _rQ TJ) Oi
private abbrev BnD:=KU (KU Bvf XV) AYo
private abbrev CDt:=MA KS (KU (KU Bf9 Bve) AyN)
private abbrev Bpc:=QB (MA KS (KU _rY BAE)) CDt
private abbrev BPZ:=No 4 BSW
private abbrev Bpd:=No (-4) Yy
private abbrev BT3:=No (-4) BSW
private abbrev BbY:=KU BKA B2B
private abbrev B2H:=KU (KU B2B CHv) AX5
private abbrev Bvg:=KU (KU Bf8 Bh5) AX5
private abbrev Byq:=KU (KU XV Yy) AZH
private abbrev Byr:=KU (KU ZL Wy) AZH
private abbrev Bh6:=KU (KU (KU AT5 ASC) tS) _rM
private abbrev BD5:=No 2 BSW
private abbrev B2I:=KU (KU (KU AS8 AUy) BD5) BMW
private abbrev BZH:=_ub (-2)
private abbrev B98:=No (-2) BSW
private abbrev B52:=KU (KU (KU BnD B98) BGM) _rL
private abbrev Bys:=KU (KU (KU Afa Bvd) Bh5) BbX
private abbrev BMa:=KU (No (-4) ME) (No (-2) Me)
private abbrev Czj:=KU (KU (KU BMa lE) lM) BkX
private abbrev CrZ:=KU (KU (KU Czj Wy) CHx) BT3
private abbrev CDu:=No (-1) BNp
private abbrev CX9:=No (-1) ME
private abbrev Cd3:=KU CX9 Nf
private abbrev DHF:=KU Cd3 WM
private abbrev CHy:=KU DHF Oi
private abbrev CkW:=KU ME Me
private abbrev BSZ:=KU CkW _rX
private abbrev Czk:=KU BSZ PG
private abbrev Czl:=KU B2B BD5
private abbrev Cd4:=KU XV B98
end
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def oU:=0xe52008024aa3908d018238b0104a6651c04ac2
private def kY:=0x4cb25834221da1101012c90310481344d12c8bc500d7
private def iZ:=0xb3105120c2c76261126262313131121b6137
private def oJ:=0x15009d8100600fc1237563c40e02348256a2150102a231e2015415052a0931e024c20e042a00
private def rZ:=0x138c002801c60197a484388521624042e922a0008480d22240
private def jY:=0x4064139c8231c4a190310cc521905120860300310d060
private def oK:=0x540c411c1701691016621707075234387232387151152389
private def tY:=0x40cc2171452121264624212440
private def yG:=0x95ba1211c947482459a28651204024610
private def yH:=0x20186e8894140832304889435224a231
private def qY:=0xa8470d402a0540041533847095115515e5445415315aa9054150
private def zI:=0x7c34083822028043071800f30f41023c41011029c10f20f33c0
private def _hc:=0x106f228341404520131761431381121360
private def yF:=0x7c60a0e1102806780c09e31e2308f30811e078c7808110539c781e0
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option quotPrecheck false in
local notation "OR0" => (by clear * - ;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)
set_option quotPrecheck false in
local notation "OR1" x:arg => (by clear * - x;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type}:=@RArray.leaf α
private abbrev b {α:Type}:=@RArray.branch α
private abbrev q:=Lh.le (.num 0)
private abbrev o:=Lh.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=Gap74.Tree.s
private abbrev d:=Gap74.Tree.d
private abbrev JA:=(uP 0x594e850aa)
private abbrev JB:=(uDl 0xc65ea96e3e4e8f861214a32f7e18)
private abbrev JC:=(uE 0xa04741404b)
private abbrev JD:=(s 3 7 19 0x591412285025202c51222c5a998080730)
private abbrev JE:=(uFI 0x8d0559024494912500817)
private abbrev JF:=(s 3 8 23 0xc3e1822241112221444b4a1229251830206080a04a4b90)
private abbrev JG:=(jU 4264341 0x5bd3d4e71ae80f1292b74c11798107ac)
private abbrev JH:=(s 3 6 19 0x229914212524902cd2c845740e210)
private abbrev JI:=(s 4 7 7 0x12529a2255610)
private abbrev JJ:=(uAA 0x864d4143202052)
private abbrev JK:=(uIA 0x42cd010808092120511104220a881225b93)
private abbrev JL:=(uY3 0x636dcf23e3d971a2703d70f54ce8489306d86a5c)
private abbrev JM:=(s 4 8 9 0x89432b211010244923)
private abbrev JN:=(uPi 0x1db9dd98a3562265455489fa8)
private abbrev JO:=(jU 5345687 0x75d718bc5ca539885af42f41c140514aece2fb8b8)
private abbrev JP:=(uIA 0x888d0c0404599c4441090308088c231cd20)
private abbrev JQ:=(s 5 9 4 0x8e38c648b)
private abbrev JR:=(uAB 0x854d51416721212d)
private abbrev JS:=(uHS 0x1059a6409d22542854a3)
private abbrev JT:=(uAx 0x438c418141406040443744717620408a70)
private abbrev JU:=(jU 6294037 0x68cefa5f7ae3d7973a78ca7d5d2e14ab905085638dfaae)
private abbrev JV:=(uEs 0x3f3cbd4e16ea1f9747c5214a7187bf0f)
private abbrev JW:=(uR 0x9b514520214041414d)
private abbrev JX:=(uAF 0x4890c4c209191840)
private abbrev JY:=(jU 4236041 0xf8bce96c200129e63)
private abbrev JZ:=(uA0 0x1224210c9241209151243)
private abbrev Ja:=(uB7 0x1494b0548502e)
private abbrev Jb:=(uK 0xad4e4141424a)
private abbrev Jc:=(uW 0x8c35442d20202125492220)
private abbrev Jd:=(uDb 0xe092243010192e4101742850cb)
private abbrev Je:=(uAk 0xc22f35422140292820201711134b)
private abbrev Jf:=(uIU 0x163c5c42541da012014a90b87c3)
private abbrev Jg:=(d 42 (jU 6296083 0x34f5c4d9c4c261db0d5c113244e33939699c105e5db) (d 78 Jb (d 3 (uGA 0xd6fe8d384663846209d0cd1d8046600c444d646394e93a33) (uEt 0x11bf0f059b8588b44d7605981145546e72c93))))
private abbrev Jh:=(uL5 0x393278d044006e44e263)
private abbrev Ji:=(uYN 0x1e13e4042001ca22784c7)
private abbrev Jj:=(uL6 0x137e48b880ae0984118fc8e446)
private theorem bk {c:Context} {g:AZV} (i:Nat) (l:known c (follow g i false) ->False) (r:known c (follow g i true) ->False) (h:known c g):False:=
 (choose h i).elim l r
private def NT:=XO d (fun _=>JA) (fun i=>[(uP),(uCb),((fun t=>jU (t%268435456) (t>>>28))),(uAI),(s 3 7 18),(s 4 6 7),(s 3 6 21),(s 3 8 23),(s 3 10 18),(s 4 7 8),(s 3 9 18),(s 3 8 18),(uKB),(s 4 6 9),(uNk),(uZY),(s 3 6 20),(s 3 7 19),(uJ8),(uP4),(uFx)].getD i (uP)) (uP) 6 1 5
theorem SdL {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr:ℤ}
 (r0:sX Ku x9)
 (r1:Avo KV Ku MD)
 (r2:Af3 KV Ku MD)
 (r3:Aa5 KL Ku)
 (r4:A9P KL Ku x7 Kp)
 (r5:CD4 KL Ku x7 Kp)
 (r6:iX MI KL)
 (r7:Azl MI x7 KL)
 (r8:BB8 x1 x2 KW)
 (r9:AGY x3 LH)
 (NG:AGY x7 LS)
 (NZ:ABR x7 LS)
 (OI:0<=Kp)
 (OZ:Ar3 x7 Kp MU NJ)
 (Pc:AUk x7 Kp MU NJ)
 (Nu:AFD MD MU LU)
 (Qg:ABe MD MU LU)
 (OP:0<=Ku)
 (LQ:sX Ku MD)
 (Oc:AN7 x9 KN)
 (Ot:WB La KV)
 (O6:0<=NJ)
 (PM:APf NJ)
 (Oo:0<=Lr)
 (Pr:ARH MU x8 x0)
 (PN:AXK MU x8 x0)
 (VR:WB MJ MI)
 (UW:0<=LU)
 (Qo:AV8 MJ x1)
 (PT:Ap2 x4 KN x7 x1)
 (My:AyP x4 KN x7 x1)
 (TS:Ahc x5 MU LU La x7 x1)
 (NA:Acp x3 MU LU x2 x7 x1)
 (Vo:Af4 x3 MU LU x2 x7 x1)
 (Vg:Abo x6 MU LU Ms x7 x1)
 (WK:BLT x6 MU LU Ms x7 x1)
 (yk:Aa4 x4 x5)
 (VH:ATp x4 x5)
 (Sj:iX NJ x0)
 (XZ:WB NJ x0)
 (Tw:iX Ms Lr)
 (Rk:AN7 KW Mq)
 (RC:sX x3 LH)
 (Sl:HpS x6 x4)
 (PZ:0<=-1+(-1)*KN+x8+(-2)*MU+(-1)*x7+2*LS+(-1)*Ms+2*x2+(-2)*Mq)
 (Oe:oW x1)
 (Rb:(0<=-1+(-1)*x7+LS+(-2)*x1\/0<=x7+(-1)*LS+2*x1))
 (TM:(0<=-1+(-1)*KL+Ku+(-3)*x1\/0<=KL+(-1)*Ku+3*x1))
 (St:BVU LS MU)
 (Sx:(0<=(-1)*Kp+x8+x0+x1\/0<=-1+Kp+(-1)*x8+(-1)*x0+(-1)*x1))
 (r50:Aag LS)
 (r51:BQ5 x9 LU)
 (ZM:(0<=-1+(-1)*x1+x2+(-1)*KW+LU+MU+(-1)*x7+(-1)*LH\/0<=x1+(-1)*x2+KW+(-1)*LU+(-1)*MU+x7+LH))
 :False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr)
  (ef1 F5v (l (q (a (a jVZ AY7) jVU))) (l JXo) (l JXp) (l JXq) (l (o JWs (q JWt))) Gu3 (l F5x) H0x H0y Gu4 FUb BN7 (l (q JWu)) F5y F5z (l Mf9) BEF (l (q (a jVg Am0))) F6A F6B BAS ENZ BSm F6C (l (q (a (a jVx AMU) (v 0)))) F6D BJA (l (q (a CZk A1D))) FUc FUd F6E F6F (l MgA) F6G (l MgB) Ds4 ENa H0z Eef Eeg (l (q (a ALP jVf))) H00 JWv (l (q (a MgC Aun))) Eeh (l (o (q (a (a ENb tG) A9S)) (q (a (a (v 7) jVN) Avt)))) (l (o (q (a (a CtR jVT) BqI)) (q (a (a jVh jVg) ApS)))) (l H01) (l (o (q (a (a (a jVq (v 8)) (v 0)) (v 1))) (q (a (a (a C97 WI) jVj) jVe)))) ENw (l (o (q (a Yc jVL)) (q (a CJO jVk)))) (l MgD))
  (NT 0x5ad180b3de0a7205d6308f9a12507e019a73282730820b8402010ba381d911020901c201896a0fa9ca00592e3ff8cf1ec467c9ecf9531a66012578dfbc780a2132c158b998821610101168c8e104245cbe43ddc0404e3ae4815939a3cc28f5f2e8c07e30363e30727c26870316030192210114118301c90219034b4056290a00592e2860450101288811422080ca552a0545441147de9583104ad5b4448469408229a25c6910990a20a92803d0f9f49b85ccc7dc63372cd8746dd59c6cc1b7c9e3a77866c173fe32f52b73e6d3e1848529cbef1c02088c90442f9b479a7bf4f3094fc87be46819e04ab1ae14042ee50822aa2a26f300737a1215094d1438450020ce2879d390ad720801a0a6af97048600c246542217292116b0621d5bc4960961cae1c8a658080dc8115dd690700b2f320562c190a4e189cb81c0e89454e1cd90e665a7899180245fa1695522a20887c91c4671448e558c330c4958a80a15cc24eb509820c4d01c9e203c2914809012353aa848240254e86dc23212306dce016a3e01588238200929502830b82a1488d088a91431943198d10914b005c7e629250210a1a309428a4d931a3125012101b9022bbad20e0165f8212596060673b430cf21b938941bc00f93992617263230287e4273479851f7caaaaa303f18e4f15f82888c88482f7021e4e68f30a3e78cc1f228c12e9e0d63cf0d339d02888cc05c2e8181140404a22042220092080ca552ae00c441287a8a15e8938120e41)
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,NG⟩,⟨NZ,OI⟩⟩⟩⟩,⟨⟨⟨OZ,⟨Pc,Nu⟩⟩,⟨Qg,⟨OP,LQ⟩⟩⟩,⟨⟨Oc,⟨Ot,O6⟩⟩,⟨⟨PM,Oo⟩,⟨Pr,PN⟩⟩⟩⟩⟩,⟨⟨⟨⟨VR,⟨UW,Qo⟩⟩,⟨PT,⟨My,TS⟩⟩⟩,⟨⟨NA,⟨Vo,Vg⟩⟩,⟨⟨WK,yk⟩,⟨VH,Sj⟩⟩⟩⟩,⟨⟨⟨XZ,⟨Tw,Rk⟩⟩,⟨⟨RC,Sl⟩,⟨PZ,Oe⟩⟩⟩,⟨⟨Rb,⟨TM,St⟩⟩,⟨⟨Sx,r50⟩,⟨r51,ZM⟩⟩⟩⟩⟩⟩ (by decide+kernel)
theorem SdM {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr:ℤ}
 (r0:sX Ku x9)
 (r1:Af3 KV Ku MD)
 (r2:BT8 KL Ku)
 (r3:BMc KL Ku x7 Kp)
 (r4:iX MI KL)
 (r5:Azl MI x7 KL)
 (r6:BB8 x1 x2 KW)
 (r7:AGY x3 LH)
 (r8:AGY x7 LS)
 (r9:0<=Kp)
 (NG:Ar3 x7 Kp MU NJ)
 (NZ:AUk x7 Kp MU NJ)
 (OI:AFD MD MU LU)
 (OZ:ABe MD MU LU)
 (Pc:0<=Ku)
 (Nu:sX Ku MD)
 (Qg:AN7 x9 KN)
 (OP:WB La KV)
 (LQ:0<=NJ)
 (Oc:APf NJ)
 (Ot:0<=Lr)
 (O6:ARH MU x8 x0)
 (PM:WB MJ MI)
 (Oo:0<=LU)
 (Pr:0<=MJ+4*x1)
 (PN:Ap2 x4 KN x7 x1)
 (VR:AyP x4 KN x7 x1)
 (UW:Ahc x5 MU LU La x7 x1)
 (Qo:Acp x3 MU LU x2 x7 x1)
 (PT:Af4 x3 MU LU x2 x7 x1)
 (My:Abo x6 MU LU Ms x7 x1)
 (TS:BLT x6 MU LU Ms x7 x1)
 (NA:Aa4 x4 x5)
 (Vo:ATp x4 x5)
 (Vg:WB NJ x0)
 (WK:iX Ms Lr)
 (yk:AN7 KW Mq)
 (VH:sX x3 LH)
 (Sj:HpS x6 x4)
 (XZ:0<=-1+(-1)*KN+x8+(-2)*MU+(-1)*x7+2*LS+(-1)*Ms+2*x2+(-2)*Mq)
 (Tw:BVU LS MU)
 (Rk:(0<=-1+(-1)*x1+x2+(-1)*KW+LU+MU+(-1)*x7+(-1)*LH\/0<=x1+(-1)*x2+KW+(-1)*LU+(-1)*MU+x7+LH))
 :False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr)
  (b 21 (b 10 (b 5 (b 2 H02 (b 3 (l (q (a Dfs BXq))) (b 4 (l H03) Gu3))) (b 7 (b 6 (l F5x) H0x) (b 8 H0y (b 9 Gu4 BN7)))) (b 15 (b 12 (b 11 (l (q JWu)) F5y) (b 13 F5z (b 14 (l Mf9) BEF))) (b 18 (b 16 (l (q (a jVg Am0))) (b 17 F6A F6B)) (b 19 BAS (b 20 ENZ BSm))))) (b 31 (b 26 (b 23 (b 22 F6C F6D) (b 24 BJA (b 25 Gu5 FUc))) (b 28 (b 27 FUd F6E) (b 29 F6F (b 30 (l MgA) F6G)))) (b 36 (b 33 (b 32 (l MgB) Ds4) (b 34 ENa (b 35 Eef Eeg))) (b 39 (b 37 (l (q (a ALP jVf))) (b 38 H00 JWv)) (b 40 (l (q (a MgC Aun))) (b 41 (l H01) (l MgD)))))))
  (d 40 (uP 0x544e85028) (d 41 (d 38 (s 4 6 9 0x22411511512756) (d 5 (d 33 (s 3 8 20 0xc141608040205462281110204121696d41e01468) (d 1 (uZY 0xfce8cf8ba883727d8e6cd1468c519bba36e2119314) (jU 6392216 0x279b1a771843729d8edcc8c64c319b3c7636ea51d30c))) (d 33 (d 3 (uOq 0xc141608040206462300908204121715541e0090a70) (jU 5345686 0x1f59e38608a9f4802010ca38c3c165f010b0)) (d 1 (jU 5310870 0x7cf19e3d887c9ecf8d31a66012538df9cc) (d 38 (jU 4262290 0xccc6f3459e7969523118946f98c) (uZY 0xfcf843e3ee30dc9f6181f1b38d98228349e37f3822)))))) (d 5 (d 32 (d 1 (jU 5343513 0xf97555d44657980180804550438a8d1f181c10) (jU 6424858 0x7e5eb55eb14c57cc00310c114b5028e0c05353f1c17028)) (jU 5345685 0x2f1f3a7ce1929781248639f8e4cb2b8c14f0)) (d 32 (d 1 (uYU 0x1e1ca39034740a420404a64f700) (uJW 0xf879a3cc2547a0165184822106727dc10)) (d 3 (jU 6390038 0x3f0f9d1f3864a3f02080c7056295349f410b0) (jU 5308694 0xf879a3cc2547c10811814451c9e8450))))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨NG,NZ⟩,⟨OI,⟨OZ,Pc⟩⟩⟩,⟨⟨Nu,⟨Qg,OP⟩⟩,⟨LQ,⟨Oc,Ot⟩⟩⟩⟩⟩,⟨⟨⟨⟨O6,PM⟩,⟨Oo,⟨Pr,PN⟩⟩⟩,⟨⟨VR,UW⟩,⟨Qo,⟨PT,My⟩⟩⟩⟩,⟨⟨⟨TS,NA⟩,⟨Vo,⟨Vg,WK⟩⟩⟩,⟨⟨yk,⟨VH,Sj⟩⟩,⟨XZ,⟨Tw,Rk⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def iU:=XO d (fun i=>[JB,JC,JD,JE,JF,JG,JH].getD i JB) (fun i=>[(uAB),(uAI),(uHS),(s 3 5 16),(uDk),(uIA),(s 3 7 18),(uNl),(uEs),((fun t=>jU (t%268435456) (t>>>28))),(uE),(uCx),(uAm),(uF1),(uAA),(uEf),(uCb),(uNk),(s 3 6 21),(s 3 6 22),(uAC),(uGt),(uJ7),(s 3 8 24),(uB6),(uF2),(uA6),(uCD),(uST)].getD i (uAB)) (uAB) 6 3 5
theorem SdN {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP:ℤ}
 (r0:sX Ku x9)
 (r1:Af3 KV Ku Mq)
 (r2:BT8 KL Ku)
 (r3:A9P KL Ku x7 Kp)
 (r4:BMc KL Ku x7 Kp)
 (r5:iX MI x7)
 (r6:iX MI KL)
 (r7:Azl MI x7 KL)
 (r8:AxD LU MU)
 (r9:BB8 x1 x2 KW)
 (NG:AGY x3 LH)
 (NZ:AGY x7 LS)
 (OI:0<=Kp)
 (OZ:Ar3 x7 Kp MJ Ms)
 (Pc:AUk x7 Kp MJ Ms)
 (Nu:AFD Mq MJ LU)
 (Qg:ABe Mq MJ LU)
 (OP:0<=Ku)
 (LQ:sX Ku Mq)
 (Oc:AN7 x9 KN)
 (Ot:WB La KV)
 (O6:0<=Ms)
 (PM:APf Ms)
 (Oo:0<=NP)
 (Pr:ARH MJ x8 x0)
 (PN:AXK MJ x8 x0)
 (VR:iX MD MI)
 (UW:WB MD MI)
 (Qo:AV8 MD x2)
 (PT:0<=LU)
 (My:iX Ms MU)
 (TS:0<=MD+4*x1)
 (NA:Ckd x4 KN x7 x1)
 (Vo:DHS x4 KN x7 x1)
 (Vg:Ahc x5 MJ LU La x7 x1)
 (WK:Acp x3 MJ LU x2 x7 x1)
 (yk:Af4 x3 MJ LU x2 x7 x1)
 (VH:Abo x6 MJ LU Lr x7 x1)
 (Sj:BLT x6 MJ LU Lr x7 x1)
 (XZ:Aa4 x5 x4)
 (Tw:ATp x4 x5)
 (Rk:ALU x6 x3 x5)
 (RC:iX Ms x0)
 (Sl:WB Ms x0)
 (PZ:iX Lr NP)
 (Oe:AN7 KW NJ)
 (Rb:sX x3 LH)
 (TM:HpS x6 x4)
 (St:0<=-1+(-1)*KN+x8+(-2)*MJ+(-1)*x7+2*LS+(-1)*Lr+2*x2+(-2)*NJ)
 (Sx:Gkf MJ Ms x8)
 (r50:(0<=KL+(-1)*MD+(-1)*x1+(-1)*Ku\/0<=-1+(-1)*KL+MD+x1+Ku))
 (r51:oW KW)
 (ZM:GkP MJ x8 x2 NJ)
 (r53:vL x9)
 (Yh:(0<=-1+2*Ku+(-1)*MI+LS\/0<=(-2)*Ku+MI+(-1)*LS))
 (Vh:BVU LS MJ)
 (Ux:(0<=1+(-1)*MD+(-3)*x2+(-3)*x1+(-1)*x4+(-1)*x7\/0<=-2+MD+3*x2+3*x1+x4+x7))
 (r57:oW LH)
 (Zy:GkN x1 KW LH LU)
 :False:=by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP)
  (ef7 F5v JWw (l (q (a Dfs BXq))) (l JXq) (l H03) (l (q (a jVS kH))) Gu3 (l F5x) (l (o D8B Eeq)) H0x H0y Gu4 BN7 (l (q JWx)) (l (q JWy)) (l JWz) (l (q (a Gu6 AR1))) BEF (l (q (a jVg Avu))) F6A F6B BSo Eei Bkt (l (q JW0)) (l MgE) (l (q (a jVU jVl))) FUe Gu7 BJA (l (q (a jVV jVx))) (l JX1) (l (q (a MgF A1D))) (l (q (a MgG BRK))) (l (q JX2)) (l JX3) (l MgH) (l MgI) (l MgJ) (l MgK) ENa JXM H04 Gu8 F5f H05 H00 JWv (l (q (a (a (a (a (a (a (a CmW (v 8)) Agh) kH) AOn) jVm) jV7) BI8))) (l (o (q (a (a B29 jVV) (v 8))) (q (a (a jVO jVs) WI)))) (l (o (q (a (a (a jVh jVR) jVe) jVg)) (q (a (a (a CtR jVU) (v 1)) jVT)))) CfW (l (o (q (a (a (a jVO WI) sC) jVv)) (q (a (a (a B29 (v 8)) (v 2)) jV9)))) C11 (l (o (q (a (a (a jV2 AeG) jVl) tG)) (q (a (a AY7 jVS) jVN)))) (l (o (q H16) (q H17))) (l (o (q (a (a (a (a C10 Bzc) BqI) jVY) kH)) (q (a (a (a (a Ees Bkv) ApS) (v 4)) (v 7))))) BXr (l (o (q (a (a (a F6I ZA) rI) jVk)) (q (a (a (a jVe YL) tZ) jVL)))))
  (d 4 (iU 0x10c94360ebd7897c65e61569f4604b551845ea91eb01e4704138e5f5a5de3ea763e8e00442596397dfa3808dbf73e71e6379e57b52e547be002d7936e02084ca04a9e5c43cd3ccaad09929c7e542cbc48a00b00f33b1f82c5611bfd6104c97e89e4f3e01403ebf5488808484052bb4f30adf5f4604b751465f3009602088c90449f2448e6c2480507debcc65e61569f463d60209565e63d0a580f238ea0082632f559cf507894846108d3cbc7821230109f8810c124c529f2425caa14860231029c0406e810c12898d9a244500890510c08080589401197e2c83958171417275814f81910971456e01c27d11526086bd2a4354c8ad60a0f884811a160851a14aa900282f2448e6c2480507c2a920a1901023c40200e27) (iU 0x19ba6ea40af3f67563c89aa584e9c501d909abe070102465c274f9c43239f8bde4f0f539c68f787894f2a4c058107e023e73f17bc9e1ea738d1ef0f129e74940b037805111950a53c86475525e79eacac7904884d5c26887e749508f010b39477d79e0cb1fc8e0e45110204d458349ffced70c1367d3a3ea219c59367c2c1f17b5430b0146feed03b862211502280b0832268d29380c0913400e6bf2c83299ec56f4f9c33651d731cb3cde081118c57638f01567eae884c52214101017462c5104690898128450b2012c388eb5214285c9204444a0298f3a941f0c1112088909010a225a50914928c18102040502525c80617f1a558e021089b161c1827622f09240cd48a42c08f1244d40556e618f5ee30a6086739287e4cc223be5d671f7236e414d7cba011342312109011a00294f3883795291888aa512482546da49124d210e287880867cd1888aa5128951b692449348638a1e202097416c85040405d2c01028823428889013047200961c8368524f2f56f4f538c635d01e25256aef0c3cc0dac08a3cf5fbce1e617f5de0048c873a089e8de01044654274fe1ca92504b2282450214a4058a24458b530820201cc0258718084226c5870609d88bc24903352a90a023c4b280a5fe5d0089a10541000e7764f79e2a1d1c02c56c15810700411a8f0813ca47))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨NG,NZ⟩,⟨OI,OZ⟩⟩⟩⟩,⟨⟨⟨Pc,⟨Nu,Qg⟩⟩,⟨⟨OP,LQ⟩,⟨Oc,Ot⟩⟩⟩,⟨⟨⟨O6,PM⟩,⟨Oo,Pr⟩⟩,⟨⟨PN,VR⟩,⟨UW,Qo⟩⟩⟩⟩⟩,⟨⟨⟨⟨PT,⟨My,TS⟩⟩,⟨⟨NA,Vo⟩,⟨Vg,WK⟩⟩⟩,⟨⟨⟨yk,VH⟩,⟨Sj,XZ⟩⟩,⟨⟨Tw,Rk⟩,⟨RC,Sl⟩⟩⟩⟩,⟨⟨⟨PZ,⟨Oe,Rb⟩⟩,⟨⟨TM,St⟩,⟨Sx,r50⟩⟩⟩,⟨⟨⟨r51,ZM⟩,⟨r53,Yh⟩⟩,⟨⟨Vh,Ux⟩,⟨r57,Zy⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def kB:=XO d (fun i=>[JI,JJ,JK,JL,JM,JN,JO,JP].getD i JI) (fun i=>[(s 4 7 8),((fun t=>jU (t%268435456) (t>>>28))),(s 3 6 15),(uCb),(uU0),(s 3 5 15),(uDc),(s 4 8 10),(uAw),(uCP),(uVk),(s 3 8 19),(s 3 9 19),(s 3 8 18),(uQB),(uBH),(s 3 6 17),(uOK),(s 2 9 26),(uZD)].getD i (s 4 7 8)) (s 4 7 8) 6 3 5
theorem SdO {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr:ℤ}
 (r0:sX La x8)
 (r1:0<=Ku)
 (r2:Avo Ku La MD)
 (r3:Af3 Ku La MD)
 (r4:BI3 KV La)
 (r5:BRA KV La x6 LU)
 (r6:BGO KV La x6 LU)
 (r7:Bdk KL x6)
 (r8:iX KL KV)
 (r9:BGR KL x6 KV)
 (NG:AyO LS MI)
 (NZ:BB8 x1 x2 x9)
 (OI:AGY x3 KW)
 (OZ:AGY x6 LH)
 (Pc:ABR x6 LH)
 (Nu:0<=1+LU)
 (Qg:AUk x6 LU MU NJ)
 (OP:AFD MD MU LS)
 (LQ:ABe MD MU LS)
 (Oc:0<=La)
 (Ot:sX La MD)
 (O6:BC4 x8 Kp)
 (PM:BHT KN Ku)
 (Oo:0<=NJ)
 (Pr:APf NJ)
 (PN:0<=Lr)
 (VR:ARH MU x7 x0)
 (UW:AXK MU x7 x0)
 (Qo:WB MJ KL)
 (PT:0<=LS)
 (My:WB NJ MI)
 (TS:0<=MJ+4*x1)
 (NA:Ap2 x4 Kp x6 x1)
 (Vo:AyP x4 Kp x6 x1)
 (Vg:Ahc x5 MU LS KN x6 x1)
 (WK:Acp x3 MU LS x2 x6 x1)
 (yk:Af4 x3 MU LS x2 x6 x1)
 (VH:Aa4 x4 x5)
 (Sj:ATp x4 x5)
 (XZ:iX NJ x0)
 (Tw:WB NJ x0)
 (Rk:iX Ms Lr)
 (RC:AN7 x9 Mq)
 (Sl:sX x3 KW)
 (PZ:0<=-5+(-1)*Kp+x7+(-2)*MU+(-1)*x6+2*LH+(-1)*Ms+2*x2+(-2)*Mq)
 (Oe:(0<=-1+(-1)*Ku+La+(-2)*MD+LS+NJ+x7\/0<=Ku+(-1)*La+2*MD+(-1)*LS+(-1)*NJ+(-1)*x7))
 (Rb:(0<=-3+(-1)*MU+(-1)*Ku+2*NJ+2*x7+(-1)*x4+(-2)*x6+(-4)*x1+(-1)*x5\/0<=2+MU+Ku+(-2)*NJ+(-2)*x7+x4+2*x6+4*x1+x5))
 (TM:GkU MU LS NJ x7)
 (St:Exe x6 LH x1)
 (Sx:(0<=-3+La+x6+(-1)*LU+(-1)*KL+(-1)*x1+(-1)*x9+KW+(-1)*Kp+(-1)*MU+x7+x4+(-1)*LS\/0<=2+(-1)*La+(-1)*x6+LU+KL+x1+x9+(-1)*KW+Kp+MU+(-1)*x7+(-1)*x4+LS))
 (r50:(0<=-3+3*x1+(-1)*x9+KW+2*x6+(-2)*MU+(-1)*Kp+x4+(-1)*LS\/0<=2+(-3)*x1+x9+(-1)*KW+(-2)*x6+2*MU+Kp+(-1)*x4+LS))
 (r51:(0<=-3+3*La+(-1)*LU+(-1)*Kp+x4+x1\/0<=2+(-3)*La+LU+Kp+(-1)*x4+(-1)*x1))
 (ZM:(0<=-1+(-1)*MU+NJ+La+x7\/0<=MU+(-1)*NJ+(-1)*La+(-1)*x7))
 (r53:BVU LH MU)
 :False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr)
  (ef2 F6J BEF (l (q (a H18 jVU))) (l (o BZg (q (a H19 jVR)))) (l MgL) (l (q (a (a (a F6K AYs) jVQ) jVL))) (l (o FUf (q MgM))) (l (q (a FUg jVQ))) H2B (l MgN) (l (o Eex Bs5)) (l (q (a (a H0w sC) jV6))) (l (q (a (v 3) ALP))) F6L F6M (l (q Dsz)) (l MgO) (l (q (a (a jVU jVx) API))) (l (q (a (a jVR jVW) AOn))) BRL (l (q (a jVr Am0))) (l JX4) (l MgP) BAS ENZ BSm (l MgQ) (l (q (a (a jVx AYL) (v 0)))) (l F5L) CO0 (l JX5) Gu5 (l (q (a (a (a Acu jVq) Adp) A1D))) (l (q (a JX6 BRK))) (l (q (a (a (a (a H1P API) jVM) Adp) A1D))) (l (q (a (a (a (a (a (v 3) jVx) API) sC) (v 6)) Avt))) (l (q (a (a (a (a (a jVP jVW) AOn) (v 2)) jVQ) A9S))) Ds4 ENa H0z Eef Eeg (l (q (a AM2 jVf))) (l (q (a jVP ANQ))) (l (q (a (a (a (a (a (a (a (a AwY jVq) (v 7)) Ahn) jVQ) ANR) jVs) jV7) Aun))) (l (o (q (a (a (a (a (a CmX jVc) Af6) tG) jVv) (v 7))) (q (a (a (a (a (a jVT jVr) Am0) jVN) jV9) kH)))) (l (o (q (a (a (a (a (a (a (a (a ATt jVx) jVg) BMm) AYL) jVY) Adr) BRK) Zx)) (q (a (a (a (a (a (a (a (a (k 2) jVW) jVT) BI8) AV9) (v 4)) Adp) A1D) (v 5))))) (l (o (q (a (a (a DJB jVN) jVv) (v 7))) (q (a (a (a jVW tG) jV9) kH)))) (l (o (q (a (a Ds6 rI) jVe)) (q (a (a (v 6) tZ) (v 1))))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a ATt jVc) (v 6)) jVk) jVi) jVe) Yc) YL) jVq) jVx) (v 7)) (v 4)) jVN)) (q (a (a (a (a (a (a (a (a (a (a (a H1f jVQ) jVL) jVh) (v 1)) (v 9)) ZA) vW) jVW) kH) jVY) tG)))) (l (o (q (a (a (a (a (a (a (a (a ATt ApS) Yc) YL) Adp) Ahn) jVq) (v 4)) jVN)) (q (a (a (a (a (a (a (a (a (k 2) BqI) (v 9)) ZA) Adr) A0Z) vW) jVY) tG)))) (l (o (q (a (a (a (a (a ATt CZj) jVk) jVq) (v 4)) (v 1))) (q (a (a (a (a (a (k 2) DJH) jVL) vW) jVY) jVe)))) (l (o (q (a (a (a DJB jVv) jVc) (v 7))) (q (a (a (a jVW jV9) jVr) kH)))) (l (o (q (a DJD jVx)) (q (a tZ jVW)))))
  (d 38 (kB 0x9583112cc3342b00a8cee7bb089dc768968a452ab895dc6844c7e55521854d838090a0721f6084c662c060e4482ae0612ea036c212101c12378c50340c0100421a0748080110e4346480944a0551c056ce308b0d870180d8442824c18069d121cf042835c0265f2f3fbcfd7f0fc1f74f2208f87e07c9f32f11defe885d3c0b95f21ebe79e61f0f345ba029383dc843ebaa300449f9b40f5624274ef875e41004efcfa80a70e65383109080521f6084c662c060e4482ae0612824a026d61023c62215b2baa8290821b00287efc7caef44af2ef5cb6bbb71d008826d80a32422138784660bc532066a62c8508c9a1454981890101a5401a370cf739bc74a7596c38a727892dde7b86258081132c1407a0a4c17243d4d42e0e58265e50da2981ef178c14f0d0cf14a04de03004c01c270dcc019844b1c0c091a1058830222119060cf0362480251f212518136885d23504e059305c5c3024dc2492ed6a0ac71c8060251a0d87e47ac59c27c42881c0e31) (kB 0x4ac17b106c8538e7ba7193c9d2392c662025313ac89d5093a1a69e38da85901882664380f38df75ccbcba8e8c6c432ba2ea8a74528d8e72fa8b40ae7f0a9d41408184a1d54904a14ca24249819ca940265f24310480d490084812005504042050388381a044914c3a6c3dc445c2e360783a97e37c479bc637c6f29471ad608c2ddd0df1186284a621bf5deba238c40e23f8be2797862f8bd109c969891cb895f4803091927d75d794001884660380f20dd349169949155865048a31006a1ca1b574a1596a042895016ff9335886c853037574acb502144a80b7fc947ef628e60565df8208615c5ee385db8a0085df07df8df71969509ace31a200a0e73beed458028c4ca8541f5c191251fbd9e48e977c8e004425717b8e176cae021771df2e41501b08101289ee5b2003091940803e22f))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,NG⟩,⟨NZ,OI⟩⟩⟩⟩,⟨⟨⟨OZ,⟨Pc,Nu⟩⟩,⟨⟨Qg,OP⟩,⟨LQ,Oc⟩⟩⟩,⟨⟨Ot,⟨O6,PM⟩⟩,⟨⟨Oo,Pr⟩,⟨PN,VR⟩⟩⟩⟩⟩,⟨⟨⟨⟨UW,⟨Qo,PT⟩⟩,⟨My,⟨TS,NA⟩⟩⟩,⟨⟨Vo,⟨Vg,WK⟩⟩,⟨⟨yk,VH⟩,⟨Sj,XZ⟩⟩⟩⟩,⟨⟨⟨Tw,⟨Rk,RC⟩⟩,⟨⟨Sl,PZ⟩,⟨Oe,Rb⟩⟩⟩,⟨⟨TM,⟨St,Sx⟩⟩,⟨⟨r50,r51⟩,⟨ZM,r53⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def bKD:=XO d (fun i=>[JQ,JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj].getD i JQ) (fun i=>[(uAI),(uBL),(uBg),(uOy),(uCt),(uMi),(uAd),(uJi),(uYN),(uCT),(uJf),(uEr),(uBm),((fun t=>jU (t%268435456) (t>>>28))),(uGV),(uKy),(uDl),(uCb),(uAm),(uIE),(uOA),(uBP),(uNk),(uCB),(uBV),(uNe),(uJg),(uBO),(uEA),(uDc),(uQB),(uJ8),(uU3),(uDK),(uLc),(uLg),(uEs),(uEJ),(uDG),(uSc),(uC8),(uJY),(uKk),(s 3 10 22),(uGt),(s 3 8 24),(uDd),(uVh),(s 3 10 23),(uSF),(uFz),(uVI),(uDx),(uFs),(uCG),(uWU),(uAB),(uQd),(uBh),(uB0),(uCX),(uM3),(uGy),(uKi),(uDh),(uAz),(uA2),(uDn),(uBI),(uNn),(uEf),(uKj),(uL),(uKf),(uET),(uBW),(uAr),(uAA),(uEh),(uQc),(uER),(s 3 8 23),(uA6),(uU0),(uCx),(s 3 8 18),(uDr),(uIU),(uYY),(uG),(uGl),(uDL),(uGn),(uZH),(uB7),(uE),(uDb),(uPu),(uAx),(uMK),(uR),(uUm),(uGX),(uHe),(uEu),(uBH),(uAU),(uID),(uGp),(s 4 7 20),(uOw),(uJU),(uBk),(uIB),(uME),(uYf),(uFY),(uCM),(uOG),(uUj),(s 3 10 25),(uFy),(uBb),(uMC),(uSE),(uAZ),(uSZ),(uNl),(uEy),(uSb),(s 4 6 12),(uEB),(uCw),(uYO),(uFr),(uMD),(uAC)].getD i (uAI)) (uAI) 7 5 8
theorem SdP {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP:ℤ}
 (r0:sX Ku x9)
 (r1:0<=KV)
 (r2:Avo KV Ku Mq)
 (r3:Af3 KV Ku Mq)
 (r4:BI3 KL Ku)
 (r5:BRA KL Ku x7 Kp)
 (r6:BGO KL Ku x7 Kp)
 (r7:Bdk MI x7)
 (r8:iX MI KL)
 (r9:BGR MI x7 KL)
 (NG:AyO LU MU)
 (NZ:BB8 x1 x2 KW)
 (OI:AGY x3 LH)
 (OZ:AGY x7 LS)
 (Pc:ABR x7 LS)
 (Nu:0<=1+Kp)
 (Qg:Ar3 x7 Kp MJ Ms)
 (OP:AUk x7 Kp MJ Ms)
 (LQ:AFD Mq MJ LU)
 (Oc:ABe Mq MJ LU)
 (Ot:0<=Ku)
 (O6:sX Ku Mq)
 (PM:BC4 x9 KN)
 (Oo:BHT La KV)
 (Pr:0<=Ms)
 (PN:APf Ms)
 (VR:0<=NP)
 (UW:ARH MJ x8 x0)
 (Qo:AXK MJ x8 x0)
 (PT:WB MD MI)
 (My:AV8 MD x2)
 (TS:0<=LU)
 (NA:WB Ms MU)
 (Vo:D50 Ku KN)
 (Vg:0<=MD+4*x1)
 (WK:Ap2 x4 KN x7 x1)
 (yk:AyP x4 KN x7 x1)
 (VH:Ahc x5 MJ LU La x7 x1)
 (Sj:Acp x3 MJ LU x2 x7 x1)
 (XZ:Af4 x3 MJ LU x2 x7 x1)
 (Tw:BLT x6 MJ LU Lr x7 x1)
 (Rk:Aa4 x4 x5)
 (RC:ATp x4 x5)
 (Sl:ALU x6 x3 x5)
 (PZ:iX Ms x0)
 (Oe:WB Ms x0)
 (Rb:iX Lr NP)
 (TM:AN7 KW NJ)
 (St:sX x3 LH)
 (Sx:0<=-4+(-1)*KN+x8+(-2)*MJ+(-1)*x7+2*LS+(-1)*Lr+2*x2+(-2)*NJ)
 (r50:(0<=2+3*Ku+(-1)*MI+(-1)*x1\/0<=-3+(-3)*Ku+MI+x1))
 (r51:(0<=-1+(-1)*Mq+(-1)*MD+(-3)*x2+(-1)*x1\/0<=Mq+MD+3*x2+x1))
 (ZM:oW x4)
 (r53:Asv Ku x9)
 (Yh:vL LS)
 (Vh:oW MJ)
 (Ux:oW LH)
 (r57:oW KW)
 (Zy:Ar2 x7 LS)
 (ZF:oW LS)
 (Wi:HpM x1 x2 KW)
 (r61:BA7 KW)
 (lS:vL LH)
 (r63:(0<=-1+(-3)*x1+(-1)*KW+(-1)*MD\/0<=3*x1+KW+MD))
 (r64:BA7 KN)
 (r65:(0<=-1+LS+(-1)*MJ+Ms+x8\/0<=(-1)*LS+MJ+(-1)*Ms+(-1)*x8))
 (r66:(0<=-1+LS+(-1)*Ms+(-1)*x8+x4+(-1)*x5+LU\/0<=(-1)*LS+Ms+x8+(-1)*x4+x5+(-1)*LU))
 (yU:BiC LS)
 (iW:vL x9)
 (kQ:Aag x4)
 (oL:DHQ NJ)
 (r71:Azm La)
 (r72:Aag x1)
 (r73:I6P LS MJ Mq LU x8)
 (qJ:DRy x7 LS x8 x0)
 (Zt:(0<=-1+(-1)*x1+(-2)*x2+(-1)*KW+(-1)*MD\/0<=x1+2*x2+KW+MD))
 (lG:(0<=-1+(-1)*x1+(-1)*x2+(-2)*KW+(-1)*MD\/0<=x1+x2+2*KW+MD))
 (r77:Exe x7 LS x1)
 (wB:BVU LS MJ)
 (r79:(0<=-2+(-1)*KW+LH+(-1)*MJ+(-1)*LU\/0<=1+KW+(-1)*LH+MJ+LU))
 (lF:(0<=-1+(-1)*x1+x2+(-1)*KW+Ku+(-1)*x7+(-1)*LH\/0<=x1+(-1)*x2+KW+(-1)*Ku+x7+LH))
 :False:=by
 exact Gap74.uci (jYJ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP)
  (MDb F5v A6u (l (q (a (a jVZ AY7) jVf))) JWw (l (q (a FUg BXq))) (l (q MgR)) JX7 (l (q (a GvA kH))) Gu3 JX8 (l (o E0X Bnf)) H0x H0y Gu4 FUb (l (q Eek)) (l (q JWx)) (l (q JWy)) (l JWz) (l (q (a Gu6 AR1))) BEF (l (q (a jVg Avu))) (l JX9) (l JYA) BSo Eei Bkt (l (q JW0)) (l MgE) FUe Gu7 BJA (l (q (a jVs jVW))) (l (o BZg (q (a Cma jVM)))) (l JX1) FUc FUd (l (q JX2)) (l JX3) (l MgH) (l MgJ) Ds4 ENa JXM H04 Gu8 F5f H05 H00 (l (q (a (a (a (a (a (a (a (a Am1 jVo) (v 8)) Agh) kH) AOn) jVm) jV7) BI8))) (l (o (q (a (a (a (k 2) Cfe) jVl) jVe)) (q (a (a (a ATt C2B) jVS) (v 1))))) (l (o (q (a (a (a CmS jVR) Bzc) jVe)) (q (a (a (a jVf jVU) Bkv) (v 1))))) Eel (l (o (q (a CmX (v 9))) (q (a jVT Yc)))) BXt (l GvB) BXr CfW (l (o (q H2E) (q H2F))) BqF (l (o (q (a (a jVe sC) ANQ)) (q (a (a F6I (v 2)) ALP)))) (l H1Z) CJP (l (o (q (a (a (a jV2 BqI) ZA) jVR)) (q (a (a ApS YL) jVU)))) (l JYB) (l (o (q (a (a H16 jVV) (v 8))) (q (a (a H17 jVs) WI)))) (l (o (q (a (a (a (a (a CA0 jVs) WI) (v 4)) Zx) jVL)) (q (a (a (a (a (a jVN jVV) (v 8)) jVY) (v 5)) jVk)))) (l (o (q (a ATt jVN)) (q (a (k 2) tG)))) C11 (l (o (q (a (k 2) jVY)) (q (a ATt (v 4))))) (l (o (q (a AwY jV9)) (q (a (k 4) jVv)))) (l H2G) (l H2H) (l (o (q (a (a (a H16 jVp) jVL) (v 8))) (q (a (a (a H17 jVf) jVk) WI)))) (l (o (q (a (a H2I WI) jVj)) (q (a (a H2J (v 8)) (v 0))))) (l (o (q (a (a (a D8E jV8) ZA) jVR)) (q (a (a (a (v 1) jV7) YL) jVU)))) (l (o (q (a (a (a D8E sC) ALP) jVR)) (q (a (a (a (v 1) (v 2)) ANQ) jVU)))) (l (o (q (a (a ENb tG) jVe)) (q (a (a (v 7) jVN) (v 1))))) (l (o (q H16) (q H17))) (l (o (q (a (a (a H1Y rI) jVb) jVk)) (q (a (a (a EfB tZ) jVO) jVL)))) (l (o (q (a (a (a (a (a D8E (v 2)) ZA) jVT) kH) tZ)) (q (a (a (a (a H0t YL) jVg) (v 7)) rI)))))
  (d 43 (d 50 (uAI 0x8f24346364) (d 9 (bKD 0xa4d8fcf47b774f2f539799ce72794b80094a66e74e110678762f7ec9bcd868f37a7b2e80995a360c7e8687656ea66708292120d83781747a7ca2aa7e0a5751aa943c130513a699149045a8e809857ac379cfe870a3c9973e1ce974665d05d249931e275385629e0c93118809c42409241213f1666cbc31e0c09f468e418048f4851f12f9e0e334221586f721efe5ea759d5a4f00c894a739423d1f80804bbf36383d0a033f6dcf27a9c9e6718cf249de9fa78358aae0931ace782888cc8641bd1aa2182450c04281023318c9a552a64a03c8c2511e3db5a797a9d67569167518b5c69f00e8870616bc678ef4727d6793e7085e3b6b567f4cc8cfe189058234c99610d43f993fcab1c5c23938b80e039381d430e11d9d47239382a2f2e5398681dc501871a3930c70c13b94c30cf657000310ca69d34f8372ce34ba3d1c8c18826703d0de71b4b19c613f2b18cf07c003232b5e1e1d1f2016ce0a313321886ff6f187984de7c0146259d254b978f047808433b33c3d3b383a343e1030b1cba3524622734240a91c03417df9bc30dc66bafac785ea9b565bb68d4bd0a0ad52afc2b0afcb09bc7d5cbeb3d72d23ec9aaab32d30bd6a81284f06421176aae4be92802b42105423b422799bc978cf0c146d190c0271f2287f25f38480fe25f2facd9f6479847df57abcd1a3015ebc64bc7efaf3c2d06ff11eb7a7b08e379b0d368efb030b46c196c442d88ed0d07c7ac47b01b82f1418324c4028c2a8902a905413903c33ae301dc713027482807c9a8f0449d1a9a3113978222e58e01c02e2fc62faae78b22f54dab367df60952761624a452a54b88e3b01900f0237) (d 10 (d 56 (d 6 (jU 4262296 0x3f731ec5bbc01a625c00478f1e37b028bc) (uNk 0x1fbc61e616f7c01462595255b978f042f8)) (d 60 (bKD 0xa80cfaf2f30ac9a9d184a3001673acdab00f0977ae5c82932708109a99a9b2806067860faf2f5384e7413005224b28e758105d204231c7eb3d7cc6705b9d44c01c614aa6c5a5a7d8105d502917e07) (d 41 (d 3 (bKD 0x15211ca19f38f7f3e5f79e177a259fe3c85c0190976387df29702915e4462f0f06fb898bc62d8f4dc215721d51efaab81462a482c0dedc6f8fb62a582884e93a7aa02c6802852a463a78d92b6a1e0c0242a1b86f7c3cf7e675f0c38b4f343be34da8000156ad7871efb4f05012150c837b940d08874010200812088c8090439050021488a0505170b8602c74986c45dd9e9a1f3703316d78b0f17454b8b5b4b8c54a7d05064abac180484c310dee3cf5d27466644a4a3114af3307161db49e1190f1e9bdb4b31212a934ed04c641221a2ed5aa439b32dd0f0b4839b38e06310a01084d808b0bc13849004be98993053bd8583fdf2106d1c620c1182030202138239a3ab8b8c82043b984c39de9a1d87c7d6dbe98e38609be5a321887f1c559fac231ef0500412852c380c044cc6e40d0828283960f0df72848642318142846349413e2020452d068778cb84e1bc724539658cf48e08ab08e14f7aab02805490581bc49023404588b070a0b8238a3a888808a020333984c39c2bb133cf5c75e8d3bb0f343c6348b57428581c7936da7828090a8621be01909909060100a49c81005cc4c4c62c1e1bf05082cb38b86f663ad69f98eb0349ef29ac08214241306f1214f27e6e4a7242256535ca9251a091054afa74c870dc66da93c311ae31) (bKD 0x20951d89d5cf89c44e6847398ac0266383e1401f31e84d4f855c988c431d20182404806224c6012d2518122124d12a4c1304f179cf92c43930f103454a9b6381812686da906464c9942850e7361288f4888ec063084802108ac8c25b12044445c2c0c4646050298b4900d03b9292e1b0e03011321c90311830184818a0a0a0e3998545ddca11f31df9c378f0f16cc593c78c808b4c7be1701042854290df0ce23cff93f9f78f8bf5e763cccaf941423d9785874030951b656787f9f40a3010614302286fe17c3f2fcf09ef12c7f06234e7833c20295a9f7e7f9400b4bfbe41c620c1102030a13821521238a088b0b0c02043b98545de0d111d00820104844c8121097085004524e4a5c5c6059d2c302de9fbc3ef82b58c6f8249802003860bd8821095772884399f67cbabc2632413492a1f6099e853e7926ab0ab0acb3c23e0d862262f0f06fb898bc9c764d37083673184cf7cf61780a315281786ffd560be6fb9f0a5c08522445077dcaaa2a40f9f28dd7e97806211990dc37a11ee8020cb0d80b00751110688cea1c2ce9c252949d040680bb2729c86e57d3ef1f78562dcc3de984e27808038c2dbc842312e84a8f4f7afa38a4a48a8aa4b7018e2b286c082101578a53f97ce1a4c9c01617638661441e79e5f38dc0f09ca7c6473e6cde79f5e8ec7b128e31a8e3ce0b4b1af12738278193928e3395e7cde0787651c40d1f5d9e830e1415cd2aaa284252205cae5b3c1bc8c2c27fca110ca1a0280a50220a0d4a50501c4a85060b054040c0498a619937186cf9b5ddc5ca9b99c496d7a1739c4f06d6d5c637276f0f0c097dfe5e6259b4ad78633704a952bc5b71884049e9ab8a86320428514642841523e35)) (bKD 0x3e3f0621163779a36ee9ab7369a9b7021a9b39ae0b61a62c48c44d830090a86a1bde9b08dd10c122860214285043424479973650204498273defdb3f3dbcf27eb9f26e79f3a8dc9a1276704ff1e2a5392a5710199e712456f93a327246af02d2716b00d572db08487b9492a0308f5a7a673ff2fe1c845c25b723124612701321f053c2ed130eefc97c07251f55f9c379f1e4c5c19c838cb4c7bf160104284c260dee871e7ce7cfafce39e0dbcb58ff1c14b55b1349cc37ad68169df9a5bed8f3a33fc9f186593e324f46c300fc31106ef0a0b39d32ec84a80c55ea3897462683e5c3c5c454876a83c1d0be9f7d1fc27b3ecca79729ecd2cb3c404334f3332de4c4fa9324b61a1cf757e3be727d6793e72cf59e00169d965f8c1f70d85b0acefc14a2a032115b8d53e2ebf7f23e461db83e9d3d3af8f3a605d174e2f7ced80c4eb9118a7f4166f91542083b1410c3c09190fe57e12806f8785c29d08baf97f7ee57d59b84f6e56a655e50515a7595938589f54946c3239eb4669d17afefb9f461c17ae4d59f5020b93279cc2fb0a0b938191b78e4d50432621206e040e385028524f41833eba797afcc29c67999655694eaa9d4703832730e1767a11447a7cfc1c8e361f9bf1beb8f3d79f88e3f87eda748e9a379830b27e5976f5ccb79e1931b0d8db862385ef662333a65668319b5d03318c061329e7dc34566f33d86230d838090b87c1bd523a30185ec33f7e6d8b978da4aeba6dc8412b612c3e95d37858a543c3117e37d386031af8acdcfcfc271f9e1cda7456a4085c7871ea6cf9f3e5f9e1121b0c4d38e0edcf9ae266e2e16da706b70c0c962e1efb6b6aeee4e0d0cd86667c546bcf5e9cb13c4e4ab1f6147a79021909cd3ebd5ea76f91c4486c3634f387deb89978b85c39e9c1adc303258b87bedadabbb938343361919f32e50d245ada3f8fdfb8787838897978b9f88b809a0202baede0c434261906f3320197dbe278c133e64743012b50b6713e2a55811197921783e75f99f0b8fc3ee5cbbf0864f9a3ee17af97eca2e7c0bc1b996697d3ba777f1b3ee335bab3845e61d363a1d1cabc0518a150c4378619f7bc4c3389e4c247a7ccecd253030a44c78fa8b16cca799e7170d86e0bc57ce7fe70ae3c1c0cf7a574ea9ea0a11838bbfb3b272de5794546c1ca465c3d0de4f)))) (d 73 JW (d 52 (bKD 0xa44ad202247427a15fa3d2db984a92a4bc09a32ef1318a5982b0906383153d65e60274ac461e0c7c118c5e237188428fdc2486c88a1124681022a0988462d69122410301cac2846e18d0de6f187989eb085220f002d21f98e52f202121e08225341806f1a1bcde30f31fc4f08c0058de5294bc4081b09117bf03393ff9e99f2ede1ea32599c4448f49f4194d195f3389b93205c89d9a5a61c0dfe1e7ae4e8095884c3d603413829f0b03790202743e182ae1df28316149538e082910455aa662e41014290a05008035321a06f2787bf2e171785ceabc3c61841062bb5d4f51bc6049409ab80c50bc0196734581283cab15a462a4740a041040ff39faf1bdc8f32ac7a4d189ea748c351a9a34dab0149d770723ffc9e96dcc812b128803c1e1d412a47ae9981b9240a8ff89ffd84f6ed68b7441a3cc6828b91a6416448e5a7a609c4304ce586a7dc307c379bc61e654fb18d220f0004eb0f7a143de4042c3c1044a6c330de7c379b3871e1da3c722a20e0049e8a79f790455008125361786f0223) (bKD 0x4b373a4c3f063e119bc239e8f4499423b1ec4a3c8ec51d0c520a3a6828f443aba5a2e8e0720bd088f9162e4328d231089e19a91181a57f9bbe7d4acbd470ba8d54b6d4db5b8a4e8a67c39636152b7425406c8620638181a484d80c30c889122851e010891130a11b8c9640638181a282da986220589224f0c28440504e7bd48f181468140a8984594a14438848e8589982455e89a40430101b4a410915506145400e2972c9c762b02133d0250566581283e61ea69b9faf3e4e92f16ae203ace4b8c0909e7cfbc2454ea80d3ffcbb2ecf24b09acb11394440c538bb6b3f130138af4275f90832723aced529f116578014d2a344ecd162a00f1f8269d8506c2e1aeb55019b20a75d711c11c540d1cb1456041b3f0c1d53f39b17a1808112426861a04450b47260e2975a8424f188a340a054c866a4101250a25062626f821414661728f8ed3d6e3cbf3c3ab26a3fc1a42e3d28f5366cf99218c58ac2a0c943e77b56f1f2fe7c3d5cdacab87462f1f477373f31a1c5958d8609fc307234a0710c230b0cc4613098bc6f931bc462d1793d82b4ee5d37066242444c0726f2c9c762b02133d0250566581283e6a51c9f3fef93e4ca3ebf38e7ae5903c93e38f3a9d89a4e61b8539d0304bee7d5fa7425c183e39fb106579e1c1c48935c14fc00a3342a1806f0ca74cf0e5f09d789f8f1233f932124042863cd54004d5c1082225500d92b8a74af0e5f3c89ca7827363f73f120213f04eed0c4cd9c781112d806c95d4aa03211e3cb17110d0701864353f706183493d2a13afdcb704491604a0f0247)))))) (d 55 (bKD 0x929474549e846f986040c0674a606012616211138a600898b83211c9d7e8c74ae51ebccd1f4bd14434d34c3130fbf478542bdf26bb303e0fa6318a558c3f03c1a61efc9af7345ecd28214b2d71c3f41e0a3261c1186f9c9e1009bf90c10606ea983362e253006d839e1a3f596399062a1c1aa0020918583a1be4d811d053c0a5fe28ec21d65c850a25406af754689a5f1e8234f589e3048f98886478633c0570857383210cd7ded3f8be38914e43e04c8f282455a45f05a1850bbd2a152256901123830beecdf5cbe72571ec991e4f4c700009bef84db5c0522bcbdd37acbcc8967c01e0f0ea1182df781b940240cf34a4be3d0451f13c6099f33110c8f0c6780ae10ae70617b7f796158eb9bc2e523de19c68aeb03d2e410ef1364780bd6f8f3d7ba347979912cf843c1e1d40205bef0372004e31cec021344d3954068a3453f8bc66b90052e18230c30a28acbcfe308d6bfbdaf90104904114f2182051458341bd0c61aa31aa681401dab44d3954064a8630d518d5340a00ed54a684308a90421900c59ea80cc509d069a8388554841804122633037214021306257804632600a8bbaa313e2ce41e21780082e7272005963ce4d1cf2c8c1ba03c381110600188ba3414018454a04c1bd5109d89219a286813a2428e7a30548fa93255) (d 50 (uAI 0x8f24346364) (d 6 (bKD 0x6c145212428237778c4f18267ccbb0221a3c7193c017ad44a12bcfccf6397ce18f7d3e554a5563a3a3e95f0876a2970a027892141b9dec37b15e6094c7c98798de0796a89c0410a130a03783139ac060b00600c6c19806081278602048c061188602a6fcb00782d4a82a26187ef1c837cc5caf970b3d7df71726310be98ac5d5d7e9ee2af911a5d1d373c1ca46603f0dea5382484a80c4df922e202a0ea08808670f860ca4f6dfc7862f1824a07aa18a013d178432c830896b8ebf3358499848221e095d204922b94ccad2f0280d488581bd6fa8f725c817c5c246472ebce5e01c77e2afe3b30b15e2c14d7cb14310950b23a9b52bca94a0aa16bb712948e9a960855cd0317ba12a033dbbfc3178c12940f4072152524178432c830896bb6bf508642054380ac0288ea548992a970200d490501bc8e9a8571152a40941075e837eb59708e0807a247010427e8dbb389748c23a143a75406949cfae44e2273413d62072099264e0f850085cfa13d3f1f178c16b04e00a44704608e0797b78be8a0099cbc88602024821b050410216ac58b181999842e3c1908b58e060698131246298643041b6381198322c2511e359c9e3214205b4f55e5c828b3d4a30a53c43e5c73c05c207c2f89413b2940442a210358c22218080924265482120408112f1c9842e3d1f36a3f3d846c7118463e9f4e444691384633cb931d69ae3c313bf31a40430101b8a4109150860c28c0e297363088860202498b904245d4b065c3bc7a4709e138408e048569ceb17c038dfca9224243b211c28b00126ef400d7ee4e089c5644d6ad849e2889c026b8204061e130c77f7a7c23f1979937b9c69f38d383194a04d8f09463a12a0339604d031c0cd2136cc581122548e144889846dbff3d2c4e1198e118087ccd1d01194231475266394e93acc2e6cf12b46028680a00911842c5082853461a0b098c1335f9488414944ab214541414246061abaa0373aae1ba05924c4302003dde1601845098421bc79d6bc37b117254d30d130124f7bd170104284c270de21b543010124c5c82122c5c4a600db0724a090c50b902da7ca2959e48f2c18128988e00271a392d3838d1c1a817b25e08c8562459598223c114294ab4769c42467e5d42a58214e852a14209337a0549702b00604884023804293f004a307997cea0a4a8103023a0a4824c9d5cf43f09c217869a92544cd93b3a34349a02363e5d) (bKD 0xd829293a96488c8644844642480a447529c12429b1bf4c470403d11816e1011c7f26314c0fc3f91b4dc88180201470440b11802140ab202c90921bad9c0642129a75d4fc4e2f9c3cb93221c78910581a367c956613407dda4198b90a10317b89214d6dfac8b880ddc2208b908230b11c885308217956a7d33178c237bc3149e51031832fbcab9848b5d6a909404d412924e89e88964519c260458bafc645b28d84509e790a7362f430102a208c8a0425ca4124581c52e0cabcb17219487519001085c5860cabf2c415dfc207947178c604323a6aa29a4fd308d9f8b0f6c7ed058681a083d12c5a2404190500d828a4de2422306107e712910908c9c860901058998186afb49e485ac2c6c4cc081c7e6c9115169914d256004a0bc12faefc63c18a6ba31a94132c6174d271a485204b03e7262a888602047110b4628163182e41c52e0cdde26408d14040890a1420a91f948e9a960855cd0317b9773e3b1e2b963c19106312072025592cbe314984f01c18490b197a9ce35852ba63a784b372f2e692833c227fe619e496786a868ae4c353a316d6789c6b1429e0a3232e1686f44d09c85385414610c4e094a71312f0f08033aa4a675e8d3831e1e6878c6916ae850b17936da7828090985a1be533af469c1930f343c6348b5742858bc9b6d3c140484c2d0dee8ed291e9aa082488652424809327129e5292d1141a80bf1a1193a572842ebaf4287d052e22822ba37d7ca02a7ee3ebd20b2430c101b247e0278238829be021e012b97a017c642a8e4b312107dd5ab128c82659723000ac3ab562e58f05012980e037df4fee7e2daeb65d4d9a3002b94535dfa6133004cf3e5d010d291090b58085010589981a7df3d40a525a22831f8c164e4e403ce9d8918551d81013a387844f9d7c642a8e4b312107dd5ab128c8265d7889002b0e7d63c1404a58340df6149cb8d9276cb496b44948c114a0e3df226401123d086438201026905debc1af11a190a3909202071d0902748d0ca484901038e5b)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨NG,NZ⟩,⟨OI,⟨OZ,Pc⟩⟩⟩,⟨⟨Nu,Qg⟩,⟨OP,⟨LQ,Oc⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ot,O6⟩,⟨PM,⟨Oo,Pr⟩⟩⟩,⟨⟨PN,VR⟩,⟨UW,⟨Qo,PT⟩⟩⟩⟩,⟨⟨⟨My,TS⟩,⟨NA,⟨Vo,Vg⟩⟩⟩,⟨⟨WK,yk⟩,⟨VH,⟨Sj,XZ⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Tw,Rk⟩,⟨RC,⟨Sl,PZ⟩⟩⟩,⟨⟨Oe,Rb⟩,⟨TM,⟨St,Sx⟩⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨ZM,⟨r53,Yh⟩⟩⟩,⟨⟨Vh,Ux⟩,⟨r57,⟨Zy,ZF⟩⟩⟩⟩⟩,⟨⟨⟨⟨Wi,r61⟩,⟨lS,⟨r63,r64⟩⟩⟩,⟨⟨r65,r66⟩,⟨yU,⟨iW,kQ⟩⟩⟩⟩,⟨⟨⟨oL,r71⟩,⟨r72,⟨r73,qJ⟩⟩⟩,⟨⟨Zt,⟨lG,r77⟩⟩,⟨wB,⟨r79,lF⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
theorem RoM {zF zH zR zT zU zX zY NN za zb zd ze zg Ki zh zi zk zl zm zo NQ NC zv zy KQ LO:ℤ} (st:uev ze zi zb zH)
 (r6:(zh>=(-zi)))
 (r7:A6j za zh zo zy)
 (r8:AaU NC zo zg)
 (r9:(zm>=0))
 (NG:A7d zm NC)
 (NZ:BAJ zm zi zk)
 (OI:BNt zl zm NC zi)
 (OZ:(zy>=0))
 (Pc:(zy<=1))
 (OP:(LO>=0))
 (LQ:A6k zo zd zF)
 (Oo:BAF NQ za zi zm ze zh)
 (Pr:AY5 NQ zT)
 (Qo:(zg>=0))
 (My:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (Ki>0) then 1 else 0)))))
 (Vo:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (Sj:B2R NQ ze zR)
 (PZ:BLU zX zk zH za zR)
 (Oe:BVY zY zo zg zl za zR)
 (Rb:BC3 zU zo zg zT za zR)
 (TM:BGS NN zo zg KQ za zR)
 (St:BE9 zX zY)
 (Sx:BC1 zU NN zY)
 (Ux:(zy=zF))
 (Wi:(KQ=LO))
 (lS:(((zR+zT)-((zR+zT)%2))<=zv))
 (r63:((zU%2)=0))
 (r64:((NN=1)->(zX<=1)))
 :0<=(((((((((0+(1*zk))+((-1)*zd))+(2*zo))+(1*(za%2)))+(4*zi))+((-1)*zb))+(1*KQ))+((-2)*zT))+(2*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let sZ:ℤ:=(max (za+3*0) (XL))
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact SdL (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=NN) (x7:=za) (x8:=zd) (x9:=WQ) (KW:=A7v) (LH:=ATU) (LS:=ALW) (LU:=zg) (Kp:=zh) (KN:=zk) (La:=zl) (Ku:=zm) (KV:=kS) (KL:=XL) (MI:=sZ) (MU:=zo) (MJ:=NQ) (MD:=NC) (Mq:=zv) (NJ:=zy) (Ms:=KQ) (Lr:=LO)
   om5
   A0a
   Agk
   CHQ
   CjS
   CHR
   CqZ
   CHS
   BRN
   om2
   om2
   om0
   (AqB r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (Atb NZ)
   (A5L OI)
   OZ
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (CHU Oo)
   Qo
   (Doi Sj)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BAW St)
   (A3n St)
   (AYv Ux)
   (AZ5 Ux)
   (AYv Wi)
   (Gc2 lS)
   (BEJ r63)
   (Ivh r64)
   (OB no)
   om8
   (OA)
   (OA)
   EuC
   (OA)
   EJE
   He2
   (OA)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let sZ:ℤ:=(max (za+3*0) (XL))
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact SdM (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=NN) (x7:=za) (x8:=zd) (x9:=WQ) (KW:=A7v) (LH:=ATU) (LS:=ALW) (LU:=zg) (Kp:=zh) (KN:=zk) (La:=zl) (Ku:=zm) (KV:=kS) (KL:=XL) (MI:=sZ) (MU:=zo) (MJ:=NQ) (MD:=NC) (Mq:=zv) (NJ:=zy) (Ms:=KQ) (Lr:=LO)
   om5
   Agk
   BV3
   BOG
   Bhl
   BOH
   BRN
   om2
   om2
   (AqB r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (Atb NZ)
   (A5L OI)
   OZ
   (om3 Pc)
   OP
   (om9 LQ)
   (BPo Oo)
   Qo
   (BJF Sj)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BAW St)
   (A3n St)
   (AZ5 Ux)
   (AYv Wi)
   (Gc2 lS)
   (BEJ r63)
   (Ivh r64)
   (OB no)
   EuC
   (OA)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let sZ:ℤ:=(max (za+3*0) (XL))
  let oE:ℤ:=(if 0<zg then 1 else 0)
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact SdN (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=NN) (x7:=za) (x8:=zd) (x9:=WQ) (KW:=A7v) (LH:=ATU) (LS:=ALW) (LU:=zg) (Kp:=zh) (KN:=zk) (La:=zl) (Ku:=zm) (KV:=kS) (KL:=XL) (MI:=sZ) (MU:=oE) (MJ:=zo) (MD:=NQ) (Mq:=NC) (NJ:=zv) (Ms:=zy) (Lr:=KQ) (NP:=LO)
   om5
   Agk
   BV3
   Bbv
   BOG
   Bj2
   Bhl
   BOH
   A16
   BRN
   om2
   om2
   (AqB r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (Atb NZ)
   (A5L OI)
   OZ
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (D3C Oo)
   (BPo Oo)
   (AY8 Pr)
   Qo
   (Bu9 My)
   (BJF Sj)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BCJ St)
   (A3n St)
   (Cqa Sx)
   (AYv Ux)
   (AZ5 Ux)
   (AYv Wi)
   (Gc2 lS)
   (BEJ r63)
   (Ivh r64)
   (OB no)
   (OA)
   (OA)
   He3
   (OA)
   Bu8
   (OA)
   EuC
   (OA)
   om6
   (OA)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let sZ:ℤ:=(max (za+3*1) (XL))
  let oE:ℤ:=(if 0<zg then 1 else 0)
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact SdO (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=za) (x7:=zd) (x8:=WQ) (x9:=A7v) (KW:=ATU) (LH:=ALW) (LS:=zg) (LU:=zh) (Kp:=zk) (KN:=zl) (La:=zm) (Ku:=kS) (KV:=XL) (KL:=sZ) (MI:=oE) (MU:=zo) (MJ:=NQ) (MD:=NC) (Mq:=zv) (NJ:=zy) (Ms:=KQ) (Lr:=LO)
   om5
   AyY
   A0a
   Agk
   BMs
   BSs
   BHc
   BgW
   Bbw
   BHd
   Azp
   BRN
   om2
   om2
   om0
   (A5x r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (BFO NZ)
   (Bbx OI)
   OZ
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (BJG Oo)
   Qo
   (Bj3 My)
   (BJF Sj)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (AdT Rb)
   (Agl Rb)
   (BAW St)
   (A3n St)
   (AYv Ux)
   (AZ5 Ux)
   (AYv Wi)
   (Gc2 lS)
   (BEJ r63)
   (OB no)
   (OA)
   (OA)
   Ivi
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   EuC
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let sZ:ℤ:=(max (za+3*1) (XL))
  let oE:ℤ:=(if 0<zg then 1 else 0)
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact SdP (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zU) (x4:=zX) (x5:=zY) (x6:=NN) (x7:=za) (x8:=zd) (x9:=WQ) (KW:=A7v) (LH:=ATU) (LS:=ALW) (LU:=zg) (Kp:=zh) (KN:=zk) (La:=zl) (Ku:=zm) (KV:=kS) (KL:=XL) (MI:=sZ) (MU:=oE) (MJ:=zo) (MD:=NQ) (Mq:=NC) (NJ:=zv) (Ms:=zy) (Lr:=KQ) (NP:=LO)
   om5
   AyY
   A0a
   Agk
   BMs
   BSs
   BHc
   BgW
   Bbw
   BHd
   Azp
   BRN
   om2
   om2
   om0
   (A5x r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (AWs NG)
   (BFO NZ)
   (Bbx OI)
   OZ
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (BJG Oo)
   (AY8 Pr)
   Qo
   (Bj3 My)
   (EJG Vo)
   (BJF Sj)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (AdT Rb)
   (Agl Rb)
   (BMq TM)
   (BAW St)
   (A3n St)
   (Cqa Sx)
   (AYv Ux)
   (AZ5 Ux)
   (AYv Wi)
   (Gc2 lS)
   (BEJ r63)
   (OB no)
   (OA)
   (OA)
   om8
   Ivj
   BOF
   om8
   om6
   He3
   BMr
   om6
   Ivk
   Ivl
   BOF
   (OA)
   EJA
   (OA)
   (OA)
   Ivm
   Bu8
   BvA
   He4
   CDL
   BvA
   (OA)
   Gc3
   (OA)
   (OA)
   (OA)
   EuC
   (OA)
   (OA)
private abbrev K7:=(d 68 (s 4 8 18 0x84954162641231304280243213853a721430) (s 4 11 19 0x311098c2301388f20d24e23c1e08c12483c84a0c44f52c86a270))
private abbrev K2:=(s 4 8 12 0x81a74a228c3133171113c037)
private abbrev K4:=(s 3 7 21 0x232045063ccc909120d0c152670c112694cb0)
private abbrev K5:=(s 3 7 21 0x232045063ccc90912090c152670c112694cb0)
private abbrev K8:=(d 43 (s 5 9 14 0x1a44040c0d828335181004113c14c280) (s 3 7 19 0xdd1408c41020865100923984331d94490))
private def K3 (a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
theorem LLC {zs OR zF zH zR zT zU zX zY NN za zb zd ze zg Ki zh zi zk zl zm zo NQ NC zv zy KQ LO:ℤ} (st:uev ze zi zb zH)
 (Aqj:zk%2=0)
 (Bu5:0<=KQ)
 (EGY:0<=(1)*zk+(1)*za+(3)*zi+(-2)*zT+(2)*zv+(2)*zo+(-4)*zd)
 (EVt:0<=(1)*zk+(2)*zo+(4)*zi+(-2)*zT+(2)*zv)
 (EV1:0<=(11)*zk+(3)*za+(2)*zd+(1)*zo+(-2)*(za%2)+(51)*zi+(-15)*zb+(2)*zH+(-1)*zT+(8)*zv)
 (FD4:0<=(1)*zk+(-1)*zd+(2)*zo+(1)*(za%2)+(4)*zi+(-1)*zb+(1)*KQ+(-2)*zT+(2)*zv)
 (Eq8:0<=(28)*zk+(14)*za+(-70)*zd+(56)*zo+(-42)*(za%2)+(142)*zi+(-2)*zb+(14)*KQ+(35)*zH+(-56)*zT+(56)*zv)
 (Aw1:zg=0\/KQ=0)
 (ABf:0<=zT+zk+3*zi)
 (AfY:K3 ze (zy-4*KQ) (4*(zg-KQ)))
 (K9:zy=zF)
 (Kj:zo=2*zd+zF)
 (dji:0<=zd+zi)
 (Jfg:0<=za)
 (D9U:zl<=2*zs-zo)
 (FEr:0<=(3)*zk+(1)*za+(-2)*zd+(3)*zo+(10)*zi+(-3)*zT+(4)*zv)
 (K6:0<=(15)*zk+(-20)*zs+(3)*za+(6)*zd+(2)*zo+(-1)*(za%2)+(50)*zi+(-2)*zb)
 (r6:(zh>=(-zi)))
 (r7:A6j za zh zo zy)
 (r8:AaU NC zo zg)
 (r9:(zm>=0))
 (NG:A7d zm NC)
 (NZ:BAJ zm zi zk)
 (OI:BNt zl zm NC zi)
 (OZ:(zy>=0))
 (Pc:(zy<=1))
 (OP:(LO>=0))
 (LQ:A6k zo zd zF)
 (Oo:BAF NQ za zi zm ze zh)
 (Pr:AY5 NQ zT)
 (Qo:(zg>=0))
 (My:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (Ki>0) then 1 else 0)))))
 (Vo:(((zb=1)/\((za=0)\/(zm>0)))->((zm+1)<=(zk+(2*zi)))))
 (Sj:B2R NQ ze zR)
 (PZ:BLU zX zk zH za zR)
 (Oe:BVY zY zo zg zl za zR)
 (Rb:BC3 zU zo zg zT za zR)
 (TM:BGS NN zo zg KQ za zR)
 (St:BE9 zX zY)
 (Sx:BC1 zU NN zY)
 (Ux:(zy=zF))
 (Wi:(KQ=LO))
 (lS:(((zR+zT)-((zR+zT)%2))<=zv))
 (r63:((zU%2)=0))
 (r64:((NN=1)->(zX<=1)))
 :0<=((((((((0+(5*zk))+(1*za))+(1*zo))+(18*zi))+((-2)*zb))+(2*KQ))+((-1)*zT))+(4*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let sZ:ℤ:=(max (za+3*0) (XL))
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact Gap74.uci (b 17 (b 8 (b 4 (b 2 (b 1 (l zF) (l zR)) (b 3 (l zT) (l zU))) (b 6 (b 5 (l zX) (l zY)) (b 7 (l NN) (l za)))) (b 12 (b 10 (b 9 (l zd) (l WQ)) (b 11 (l A7v) (l ATU))) (b 14 (b 13 (l ALW) (l zg)) (b 15 (l zh) (b 16 (l zk) (l zl)))))) (b 26 (b 21 (b 19 (b 18 (l zm) (l kS)) (b 20 (l XL) (l sZ))) (b 23 (b 22 (l zo) (l NQ)) (b 24 (l NC) (b 25 (l zv) (l zy))))) (b 30 (b 28 (b 27 (l KQ) (l LO)) (b 29 (l OR) (l ((zk)/2)))) (b 32 (b 31 (l (zl/2)) (l zs)) (b 33 (l ((za+(0:ℤ)-(0:ℤ)-zm)/2)) (b 34 (l (za/2)) (l Ki))))))) (b 35 (b 17 (b 8 (b 4 (b 2 (b 1 K3V (l (q (a (a KBh KIc) KB7)))) (b 3 K3W (l (q (a KBo KBf))))) (b 6 (b 5 K3X (l (o (q (a KBp KDn)) K3Y))) (b 7 K3Z K3a))) (b 12 (b 10 (b 9 K3c K3d) (b 11 Kdy Kdz)) (b 14 (b 13 Khn K3e) (b 15 K3f (b 16 K3g K3h))))) (b 26 (b 21 (b 19 (b 18 KPH K3i) (b 20 K3j K3k)) (b 23 (b 22 KSa KpS) (b 24 KJh (b 25 K3l K3m)))) (b 30 (b 28 (b 27 K3n Kok) (b 29 (l (q (a KQK Kd8))) K3o)) (b 32 (b 31 K3p K3q) (b 33 K3r (b 34 K3s K3t)))))) (b 53 (b 44 (b 39 (b 37 (b 36 K3u KeG) (b 38 Kph KpU)) (b 41 (b 40 KpV Ke5) (b 42 K3v (b 43 K3w K3x)))) (b 48 (b 46 (b 45 K3z KnA) (b 47 (l (o (q (a K30 Kd4)) (q (a (a KBd KFG) KIv)))) (l (o (q (a (a KIV KBe) Keg)) (q (a (a KBo KDt) KeQ)))))) (b 50 (b 49 KIk (l (o (q (a (a (a KCG lX) KA2) KCm)) (q (a (a (a KEy KAY) KA6) KCn))))) (b 51 Koq (b 52 (l (o (q (a KEL KBN)) (q (a KFw KEi)))) K32))))) (b 62 (b 57 (b 55 (b 54 (l (q (a KBW KFo))) (l (q (a KBm KCp)))) (b 56 KHr K33)) (b 59 (b 58 K35 (l (q (a (a (a KBW KHO) KCr) KCI)))) (b 60 K37 (b 61 K38 K39)))) (b 66 (b 64 (b 63 (l (o (q KEi) KE7)) K4A) (b 65 (l (o (q (a KEN KJ2)) (q (a KG4 KJ2)))) (l (o (q (a KFJ KAD)) (q (a KFK KAS)))))) (b 68 (b 67 KI7 (l (o (q (a KP2 KCD)) (q (a KP3 KEf))))) (b 69 KfD (b 70 KaN (l (o (q K0y) (q (a KFQ KAB))))))))))) (d 2 (d 36 (d 66 (d 37 (s 4 9 17 oU) (s 4 9 17 (KB oU 79 0x1))) (s 5 8 10 0x4284224a212048245248)) (d 37 (d 47 (d 7 (d 52 (s 4 10 18 kY) (s 4 8 18 iZ)) (s 5 8 5 0x9261726323)) (d 65 (d 5 (d 52 K7 (d 64 (s 4 16 19 oJ) (d 66 (d 62 (s 4 9 17 0x10380880268282108a48311c0c32d10bc0c88d0) (s 4 9 17 0x10120a04401682108a48311c0c32d10bc0c88d0)) (s 5 8 10 0x4284224a212048245248)))) (d 66 (d 68 (s 3 14 18 0x2d927610120bd201c4a871508d2231090a107140e442945451510c421510540) (d 64 (d 62 (s 4 11 18 rZ) (s 6 9 3 0x10c833e)) (d 62 (s 4 11 18 (KB rZ 149 0x1c0000000019)) (s 4 11 18 (KB rZ 149 0x1c0000002e19))))) (s 5 8 10 0x4284224a212048245248))) (d 5 (s 3 9 15 0x1c5fe871510a06671b088f82111ce85878) (d 52 (s 3 13 20 0x268eac40405444995cd0e048195cc3b88e003f45cd07ece0a7053827388e08700) (d 7 K2 (d 69 (d 70 (d 67 (s 4 10 18 jY) (s 4 12 16 oK)) (s 5 8 13 tY)) (s 3 7 19 yG))))))) (d 52 (s 4 11 18 0x898a10a0501d14c73a2980d1ba0346980e80d274c76e029d2) (d 65 (s 4 8 16 0x21e472a2a752638082514042864a5642) (s 4 10 16 0x405d73a87270de0310f0189e42c4f52c4b3914f2))))) (d 51 (d 7 (d 52 (d 36 (d 37 K4 K5) (s 4 10 18 kY)) (d 36 (d 37 K4 K5) (s 4 8 18 iZ))) (d 36 (d 37 K4 K5) (d 47 (s 5 8 5 0x9261726323) (d 5 (d 37 (d 52 K7 (d 64 (s 4 16 19 oJ) (s 4 10 17 0xb08094028c42802c320a22410c24086a0a50321180))) (d 64 (s 4 9 19 0x8204a029c0f0d1241b01086024990c02111a14c2c0) (s 4 11 19 0x181b1240246f0ea184278460cf01841e03247a0f630410878aa0))) (d 64 (d 62 (s 4 13 19 0x1183f01180018348054f1834614289184a814629191516620151a3091888c0) (s 4 15 18 0xdc86660a8000300fc60e0244447e0950085450548a8146928e743f0439c40390d20)) (s 4 13 18 0x8c1341008230062f183461364918438146291907163802a1a3091888c0)))))) (d 52 (d 7 (d 37 (s 4 9 16 0x63a090166209020664210c04160132ea8027) (s 3 9 20 0x7ba8881462888286341006880e022861403127d80881a)) (d 5 (d 37 (s 4 9 18 0x18e8240418824081a108440084002ccaa00442840) (d 43 (s 5 7 8 0x45210274291928) K8)) (d 37 (s 3 8 19 0x674240762120833422181070165e13a0111420) (d 43 (s 5 7 8 0x45210274291928) K8)))) (d 65 (s 4 7 14 0x10a745833128ed72226885139) (d 66 (d 69 (d 67 (d 5 (d 7 K2 (s 4 11 18 0x100c8138e4098388a3080c419902188404811801800c41a0c0)) (d 7 K2 (s 4 10 18 jY))) (d 70 (s 4 12 16 oK) (d 36 (d 7 K2 (d 5 (s 4 10 26 0x48262324901013908884188610c031144530443068c300441218080144520c5a0) (s 4 9 26 0x1012264900809911210c461180c4a253088c2063008988c080289486300))) (d 7 K2 (d 5 (s 5 9 12 0x4053082b1228844226458844880) (s 5 8 13 tY)))))) (d 5 (d 7 K2 (s 3 8 19 0x45674120c7228764090b422441426020090c20)) (d 7 K2 (s 3 7 19 yG)))) (s 5 8 10 0x4284224a212048245248)))))) ⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR1 r6,OR1 r7⟩,⟨OR1 r7,⟨OR1 r8,OR1 r8⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 r9,OR1 NG⟩,⟨OR1 NZ,OR1 OI⟩⟩,⟨⟨OR1 OZ,OR1 Pc⟩,⟨OR1 OP,⟨OR1 LQ,OR1 LQ⟩⟩⟩⟩,⟨⟨⟨OR1 Oo,OR1 Qo⟩,⟨OR1 Sj,OR1 PZ⟩⟩,⟨⟨OR1 PZ,OR1 Oe⟩,⟨OR1 Rb,⟨OR1 Rb,OR1 TM⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 TM,OR1 St⟩,⟨OR1 St,OR1 Ux⟩⟩,⟨⟨OR1 Ux,OR1 Wi⟩,⟨OR1 lS,⟨OR1 r63,OR1 r64⟩⟩⟩⟩,⟨⟨⟨OR1 no,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Aqj,OR1 Aqj⟩,⟨OR1 Bu5,OR0⟩⟩,⟨⟨OR1 EGY,OR1 EVt⟩,⟨OR1 EV1,⟨OR1 FD4,OR1 Eq8⟩⟩⟩⟩,⟨⟨⟨OR1 Aw1,OR1 ABf⟩,⟨(by unfold K3 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let sZ:ℤ:=(max (za+3*0) (XL))
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact Gap74.uci (b 17 (b 8 (b 4 (b 2 (b 1 (l zF) (l zR)) (b 3 (l zT) (l zU))) (b 6 (b 5 (l zX) (l zY)) (b 7 (l NN) (l za)))) (b 12 (b 10 (b 9 (l zd) (l WQ)) (b 11 (l A7v) (l ATU))) (b 14 (b 13 (l ALW) (l zg)) (b 15 (l zh) (b 16 (l zk) (l zl)))))) (b 26 (b 21 (b 19 (b 18 (l zm) (l kS)) (b 20 (l XL) (l sZ))) (b 23 (b 22 (l zo) (l NQ)) (b 24 (l NC) (b 25 (l zv) (l zy))))) (b 30 (b 28 (b 27 (l KQ) (l LO)) (b 29 (l OR) (l ((zk)/2)))) (b 32 (b 31 (l (zl/2)) (l zs)) (b 33 (l ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (b 34 (l (za/2)) (l Ki))))))) (b 29 (b 14 (b 7 (b 3 (b 1 K3V (b 2 K3W K4B)) (b 5 (b 4 K4C K3Z) (b 6 K3a K3c))) (b 10 (b 8 K3d (b 9 Kdy Khn)) (b 12 (b 11 K3e K3f) (b 13 K3g K3h)))) (b 21 (b 17 (b 15 KPH (b 16 K3i K3j)) (b 19 (b 18 K3k KSa) (b 20 KpS KJh))) (b 25 (b 23 (b 22 K3l K3n) (b 24 Kok K4D)) (b 27 (b 26 K3o K3p) (b 28 K3q K3r))))) (b 43 (b 36 (b 32 (b 30 K3s (b 31 K3t K3u)) (b 34 (b 33 KeG Kph) (b 35 KpV Ke5))) (b 39 (b 37 K3v (b 38 K3w K3x)) (b 41 (b 40 K3z KIk) (b 42 K32 KHr)))) (b 50 (b 46 (b 44 K33 (b 45 K35 K37)) (b 48 (b 47 K38 K39) (b 49 KpU K3m))) (b 54 (b 52 (b 51 K4A (l (o (q (a (a KIE KTc) KEC)) (q (a KIE KEN))))) (b 53 KPo KFx)) (b 56 (b 55 KEk KfD) (b 57 K4E (l (o (q (a KFJ KCm)) (q (a KFK KCn)))))))))) (d 52 (s 5 8 9 0x814040414022827353) (d 33 (d 5 (d 32 (d 51 (d 1 (s 4 9 16 0x1030cc032c12c90684201044224252004641) (s 3 9 19 0x8206701d709b4c32208042311a0808625600cc4040)) (d 1 (s 3 7 18 yH) (s 3 9 20 0x1040ce03aa13698644100846233100808625600cc4040))) (s 4 9 16 0x21880a280c1349024142904c2602112d0065)) (d 3 (s 4 9 18 0x1832510b08c5411011c40311808842c9a00c464c0) (d 57 (d 53 (d 32 (d 51 (d 1 (s 3 8 18 0x401837821241202064302422103511124431) (s 3 9 24 0x60880182928508c441149104021088405624100a47440088444060)) (d 1 (s 3 7 18 yH) (s 3 8 25 0xc1200c2950c262412944202111102a202420293a4011112060))) (s 4 10 18 0xc00e141050180a08891240d05204c1330c2400c130980)) (s 3 8 15 0x2380114f321a610827130c44090a66)) (s 3 9 17 0x667ba88a54213840b25a152d05282a0164b4b0)))) (d 51 (d 54 (s 6 9 3 0x408912a) (d 1 (d 32 (s 3 8 17 0x18532012c2424220443026113511124431) (s 3 8 17 0x18532012c2424260443026113511124431)) (s 3 11 19 qY))) (d 1 (d 32 (s 3 7 18 (KB yH 68 0x1)) (s 3 7 18 (KB yH 68 0x101))) (d 54 (d 56 (s 3 6 19 0x23c0850ac9a86054d8a8213364210) (s 4 14 19 0x381cb09260d20126049800503b8cfc246096c22d945b916c0b6316d56c416c0b60)) (s 3 11 19 qY)))))) ⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR1 r6⟩⟩,⟨⟨OR1 r7,OR1 r7⟩,⟨OR1 r8,OR1 r8⟩⟩⟩⟩,⟨⟨⟨OR1 r9,⟨OR1 NG,OR1 NZ⟩⟩,⟨⟨OR1 OI,OR1 OZ⟩,⟨OR1 Pc,OR1 OP⟩⟩⟩,⟨⟨⟨OR1 LQ,OR1 Oo⟩,⟨OR1 Qo,OR1 Sj⟩⟩,⟨⟨OR1 PZ,OR1 PZ⟩,⟨OR1 Oe,OR1 Rb⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Rb,⟨OR1 TM,OR1 TM⟩⟩,⟨⟨OR1 St,OR1 St⟩,⟨OR1 Ux,OR1 Wi⟩⟩⟩,⟨⟨OR1 lS,⟨OR1 r63,OR1 r64⟩⟩,⟨⟨OR1 no,OR0⟩,⟨OR0,OR1 Bu5⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR1 EGY,OR1 EV1⟩⟩,⟨⟨OR1 FD4,OR1 Eq8⟩,⟨OR1 K9,OR1 Kj⟩⟩⟩,⟨⟨⟨OR1 ABf,(by unfold K3 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let sZ:ℤ:=(max (za+3*0) (XL))
  let oE:ℤ:=(if 0<zg then 1 else 0)
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact Gap74.uci (b 18 (b 9 (b 4 (b 2 (b 1 (l zF) (l zR)) (b 3 (l zT) (l zU))) (b 6 (b 5 (l zX) (l zY)) (b 7 (l NN) (b 8 (l za) (l zd))))) (b 13 (b 11 (b 10 (l WQ) (l A7v)) (b 12 (l ATU) (l ALW))) (b 15 (b 14 (l zg) (l zh)) (b 16 (l zk) (b 17 (l zl) (l zm)))))) (b 27 (b 22 (b 20 (b 19 (l kS) (l XL)) (b 21 (l sZ) (l oE))) (b 24 (b 23 (l zo) (l NQ)) (b 25 (l NC) (b 26 (l zv) (l zy))))) (b 31 (b 29 (b 28 (l KQ) (l LO)) (b 30 (l OR) (l ((zk)/2)))) (b 33 (b 32 (l (zl/2)) (l zs)) (b 34 (l ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (b 35 (l (za/2)) (l Ki))))))) (b 33 (b 16 (b 8 (b 4 (b 2 (b 1 K3V K4F) (b 3 K4B K3X)) (b 6 (b 5 K4C (l (q (a KBq KDI)))) (b 7 K3Z K3a))) (b 12 (b 10 (b 9 (l (o (q KEi) (q KKA))) K3c) (b 11 K3d Kdy)) (b 14 (b 13 Khn K4G) (b 15 K4H K4I)))) (b 24 (b 20 (b 18 (b 17 K4J KPH) (b 19 K4K K3j)) (b 22 (b 21 K3k KHr) (b 23 KoH KC3))) (b 28 (b 26 (b 25 K4L K4M) (b 27 (l (q (a KB7 KHM))) Kpe)) (b 30 (b 29 K4N Kok) (b 31 (l (q (a KAb KB3))) (b 32 K4O (l (q (a (a (a (a KFQ KeA) KBm) KeB) Kd8))))))))) (b 50 (b 41 (b 37 (b 35 (b 34 (l (q (a (a (a (a KFE KeC) KBW) KeD) KeE))) K4P) (b 36 K4Q K4R)) (b 39 (b 38 (l (q (a (a (a (a (a KBZ KES) KEi) KEO) KBd) KCm))) K4S) (b 40 KeH Kph))) (b 45 (b 43 (b 42 KxO Kpi) (b 44 Kpj KJu)) (b 47 (b 46 K4T K3w) (b 48 K3x (b 49 (l (q (a (a (a (a K3y KES) KJa) KAq) KuF))) (l (o (q (a (a KET KAb) lX)) (q (a (a KB0 KEb) KAY))))))))) (b 58 (b 54 (b 52 (b 51 (l (o (q (a (a (a KBo KER) KCn) KDt)) (q (a (a (a KIV KB7) KCm) KBe)))) Kcc) (b 53 (l (o (q (a (a (a KB0 KAY) KAt) KCK)) (q (a (a (a KET lX) KAq) KEN)))) KFx)) (b 56 (b 55 (l (o (q (a (a (a KEC KIe) KHM) KBI)) (q (a (a KIc KBq) KFG)))) K4W) (b 57 (l (o (q (a (a (a (a KE0 KLQ) Keg) KDH) KDI)) (q (a (a (a (a KE1 KLO) KeQ) KDG) KBd)))) KeX))) (b 62 (b 60 (b 59 (l (o (q (a (a (a KGL KAS) KBD) KEi)) (q (a (a KyQ KEJ) KBN)))) KCR) (b 61 KJh Kd2)) (b 64 (b 63 (l (q (a (a (a K34 KCP) KB5) Ko0))) (l (q (a (a (a KBW KB5) KCr) KCP)))) (b 65 K4A (b 66 (l (o (q (a (a KAb KOV) KEC)) (q (a KAb KG4)))) (l (o (q (a (a KIE KOV) KEC)) (q (a KIE KEb))))))))))) (d 51 (d 57 (s 5 8 10 0x80224248212049255349) (d 58 (d 47 (s 5 7 8 0x43294a04cc9029) (d 40 (d 7 (s 4 9 16 0x61a0512428218c86301189d62b6205044cb0) (d 4 (s 4 12 17 zI) (d 52 (s 3 9 19 0x7cdcf80a11c884c113840562961268aa2b708a85650) (d 41 (d 66 (s 4 12 15 0xf1b834083822028033c03013c23c21891071011029c9) (s 5 11 14 0x30c4205240861303300404c118212218431389)) (d 1 (d 65 (s 4 6 12 0x5279a14628d94da9d1) (d 39 (s 4 8 17 _hc) (s 4 8 18 (KB _hc 96 0x107f4da1c301)))) (s 4 11 20 yF)))))) (d 1 (d 66 (s 4 10 17 0x5148820806091898450d012b4a0304c640287280c0) (s 4 11 20 0x142a8428030383124712e2142a0d10948148500b897644141ca0170)) (d 47 (s 4 7 16 0xd0410c4c2858bd6140914611d850) (s 4 10 19 0x40286407a0501854470e11384326a0e070ce484267381c0))))) (d 41 (s 6 9 10 0x2004480220824041a0904e3) (d 52 (s 5 8 14 0x8341458042212346294242213020) (d 1 (d 65 (s 4 6 12 0x5279a14628d94da9d1) (d 7 (d 39 (s 4 7 19 0x41da325848a140948114248a316f84b30) (d 8 (s 4 9 17 0xc01a52482a051a0500825188c4e512c2004c50) (s 4 7 12 0x8d0559024494912500817))) (d 4 (d 40 (s 4 12 17 zI) (d 8 (s 4 10 24 0x40801820062041101010c8241001214c520cc10510310cd601485204140) (s 4 9 23 0x30094c321504c28020a0cc41030104246330126806009048c040))) (d 39 (s 4 8 17 _hc) (d 8 (s 4 8 18 0x806811104321202213232751142380222350) (s 4 8 22 0x602a4322812142432210321223202513803012122020)))))) (d 40 (s 4 11 20 yF) (s 4 7 16 0x290341246810a122b50434861040))))))) (s 5 9 9 0x212022304426cc866120)) ⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR1 r6,OR1 r7⟩,⟨OR1 r7,OR1 r8⟩⟩⟩⟩,⟨⟨⟨⟨OR1 r8,OR1 r9⟩,⟨OR1 NG,OR1 NZ⟩⟩,⟨⟨OR1 OI,OR1 OZ⟩,⟨OR1 Pc,OR1 OP⟩⟩⟩,⟨⟨⟨OR1 LQ,OR1 LQ⟩,⟨OR1 Oo,OR1 Oo⟩⟩,⟨⟨OR1 Pr,OR1 Qo⟩,⟨OR1 My,⟨OR1 Sj,OR1 PZ⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 PZ,OR1 Oe⟩,⟨OR1 Rb,OR1 Rb⟩⟩,⟨⟨OR1 TM,OR1 TM⟩,⟨OR1 St,OR1 St⟩⟩⟩,⟨⟨⟨OR1 Sx,OR1 Ux⟩,⟨OR1 Ux,OR1 Wi⟩⟩,⟨⟨OR1 lS,OR1 r63⟩,⟨OR1 r64,⟨OR1 no,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR1 dji⟩,⟨OR1 Bu5,OR1 Jfg⟩⟩,⟨⟨OR1 EGY,OR1 EVt⟩,⟨OR1 ABf,⟨(by unfold K3 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),(by unfold K3 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let sZ:ℤ:=(max (za+3*1) (XL))
  let oE:ℤ:=(if 0<zg then 1 else 0)
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact Gap74.uci (b 17 (b 8 (b 4 (b 2 (b 1 (l zF) (l zR)) (b 3 (l zT) (l zU))) (b 6 (b 5 (l zX) (l zY)) (b 7 (l za) (l zd)))) (b 12 (b 10 (b 9 (l WQ) (l A7v)) (b 11 (l ATU) (l ALW))) (b 14 (b 13 (l zg) (l zh)) (b 15 (l zk) (b 16 (l zl) (l zm)))))) (b 26 (b 21 (b 19 (b 18 (l kS) (l XL)) (b 20 (l sZ) (l oE))) (b 23 (b 22 (l zo) (l NQ)) (b 24 (l NC) (b 25 (l zv) (l zy))))) (b 30 (b 28 (b 27 (l KQ) (l LO)) (b 29 (l OR) (l ((zk)/2)))) (b 32 (b 31 (l (zl/2)) (l zs)) (b 33 (l ((za+(1:ℤ)-(1:ℤ)-zm)/2)) (b 34 (l (za/2)) (l Ki))))))) (b 30 (b 15 (b 7 (b 3 (b 1 KpY (b 2 KPH (l (q (a (a KBe KTS) KB7))))) (b 5 (b 4 (l (o KM8 (q (a Kou KER)))) (l (q (a KWn KBb)))) (b 6 (l (q (a (a (a KpN KTS) KDJ) KBN))) (l (o (q (a Ky8 KDl)) (q (a (a (a KWm KSk) KBZ) KEi))))))) (b 11 (b 9 (b 8 (l (q (a KiS KDJ))) KpQ) (b 10 (l (o (q (a KiO KBZ)) (q (a KBp KBh)))) (l (o (q KFH) KTu)))) (b 13 (b 12 (l (q (a K3b KFl))) (l (q (a KAw KAE)))) (b 14 K2T K2U)))) (b 22 (b 18 (b 16 (l (q KgX)) (b 17 (l (q (a (a (a KDJ KEi) KHO) KCK))) (l (q (a (a KB7 KB3) KBJ))))) (b 20 (b 19 (l (q (a (a KER KBt) KDe))) KTq) (b 21 (l (q (a KCN KCB))) Kpb))) (b 26 (b 24 (b 23 Kpc KSa) (b 25 KpS KJh)) (b 28 (b 27 (l (q (a (a KBt KeD) KA6))) (l (q (a (a KB3 KeB) KA2)))) (b 29 KpT (l (q KBI))))))) (b 45 (b 37 (b 33 (b 31 (l (q (a KEN KBq))) (b 32 K4D (l (q (a Kpf Kd8))))) (b 35 (b 34 (l (q (a Kpg KeE))) (l (q (a (a (a (a Ku6 KBJ) KBW) KDE) Kd8)))) (b 36 (l (q (a (a (a (a (a KAw KB3) KBJ) KAt) KBZ) KIv))) (l (q (a (a (a (a (a KAx KBt) KDe) KAq) KDJ) Kd4)))))) (b 41 (b 39 (b 38 KeG Kph) (b 40 KpU KpV)) (b 43 (b 42 Ke5 (l (q (a KCk KCD)))) (b 44 (l (q (a KAx KAG))) (l (q (a (a (a (a (a (a Kvd (m (-5) KBT)) KDJ) KB3) KAc) KAq) Kji))))))) (b 53 (b 49 (b 47 (b 46 (l (o (q (a (a (a (a (a KL0 KBa) KB8) KBI) KCK) KBd)) (q (a (a (a (a (a KBe KCN) KCB) KFG) KEN) KDI)))) (l (o (q (a (a (a (a (a (a (a (a KFK KB3) KDt) KCP) KeB) KDH) KDF) KeE) KDN)) (q (a (a (a (a (a (a (a (a KFJ KBt) KBe) KCL) KeD) KDG) KDE) Kd8) KBV))))) (b 48 (l (o (q (a (a (a KSR KFG) KCK) KBd)) (q (a (a (a KBt KBI) KEN) KDI)))) (l (o (q (a (a KPl KBD) KCn)) (q (a (a KBZ KEJ) KCm)))))) (b 51 (b 50 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a KFK KBa) KBZ) KEi) KBp) KCn) KEL) KAD) KCG) KB3) KBd) KDG) KFG)) (q (a (a (a (a (a (a (a (a (a (a (a KL3 KDJ) KBN) KBo) KCm) yO) KAS) KBT) KBt) KDI) KDH) KBI)))) (l (o (q (a (a (a (a (a (a (a (a KFK KeQ) KEL) KAD) KDE) KIJ) KCG) KDG) KFG)) (q (a (a (a (a (a (a (a (a KFJ Keg) yO) KAS) KDF) KHO) KBT) KDH) KBI))))) (b 52 (l (o (q (a (a (a (a (a KFK KLM) KEi) KCG) KDG) KCm)) (q (a (a (a (a (a KFJ KLL) KBN) KBT) KDH) KCn)))) (l (o (q (a (a (a KSR KCK) KBa) KBd)) (q (a (a (a KBt KEN) KCN) KDI))))))) (b 57 (b 55 (b 54 (l (o (q (a KJA KB3)) (q (a KEJ KBt)))) (l (q (a (a KD4 KBm) KB3)))) (b 56 (l (q (a KBZ KAK))) (l (q (a (a (a (a (a (a KK1 KBZ) KeD) KNi) KPy) KLQ) KsO))))) (b 59 (b 58 (l (q (a (a (a (a KBT KHO) KFE) KCr) KCI))) (l (q (a (a (a (a (a (a (m 15 KBT) Kxm) KDE) (m 6 KBd)) KHO) KKp) KAO)))) (b 60 (l (q (a (a KAq KBT) KBw))) (l (o (q (a (a Kgn KTc) KEC)) (q (a Kgn KEN)))))))))) (d 9 (s 4 7 16 0xa46d0c0825c91023009214f04c20) (d 6 (d 38 (s 4 8 19 0xa22b4180812025101210218022511781121550) (d 60 (s 4 11 24 0x141c80101a104052530e40e80185419420a41443074004451040083c821482a940) (s 4 11 24 0x141b8010120080080a4a61c8130010a8328414828820986510600c3c821482a940))) (s 4 7 17 0x5236860412e4881180492938248aa0))) ⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR1 r6,⟨OR1 r7,OR1 r8⟩⟩,⟨⟨OR1 r8,OR1 r9⟩,⟨OR1 NG,OR1 NZ⟩⟩⟩,⟨⟨⟨OR1 OI,OR1 OZ⟩,⟨OR1 Pc,OR1 OP⟩⟩,⟨⟨OR1 LQ,OR1 LQ⟩,⟨OR1 Oo,OR1 Qo⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 My,⟨OR1 Sj,OR1 PZ⟩⟩,⟨⟨OR1 PZ,OR1 Oe⟩,⟨OR1 Rb,OR1 Rb⟩⟩⟩,⟨⟨⟨OR1 St,OR1 St⟩,⟨OR1 Ux,OR1 Ux⟩⟩,⟨⟨OR1 Wi,OR1 lS⟩,⟨OR1 r63,OR1 no⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR1 D9U⟩,⟨OR0,OR1 FEr⟩⟩,⟨⟨OR1 EVt,OR1 K6⟩,⟨OR1 ABf,(by unfold K3 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (0) (2*zm-NC))
  let XL:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let sZ:ℤ:=(max (za+3*1) (XL))
  let oE:ℤ:=(if 0<zg then 1 else 0)
  let A7v:ℤ:=((zR+zT)/2)
  let ATU:ℤ:=((zU)/2)
  let ALW:ℤ:=((za)/2)
  exact Gap74.uci (b 18 (b 9 (b 4 (b 2 (b 1 (l zF) (l zR)) (b 3 (l zT) (l zU))) (b 6 (b 5 (l zX) (l zY)) (b 7 (l NN) (b 8 (l za) (l zd))))) (b 13 (b 11 (b 10 (l WQ) (l A7v)) (b 12 (l ATU) (l ALW))) (b 15 (b 14 (l zg) (l zh)) (b 16 (l zk) (b 17 (l zl) (l zm)))))) (b 27 (b 22 (b 20 (b 19 (l kS) (l XL)) (b 21 (l sZ) (l oE))) (b 24 (b 23 (l zo) (l NQ)) (b 25 (l NC) (b 26 (l zv) (l zy))))) (b 31 (b 29 (b 28 (l KQ) (l LO)) (b 30 (l OR) (l ((zk)/2)))) (b 33 (b 32 (l (zl/2)) (l zs)) (b 34 (l ((za+(1:ℤ)-(1:ℤ)-zm)/2)) (b 35 (l (za/2)) (l Ki))))))) (b 45 (b 22 (b 11 (b 5 (b 2 (b 1 K3V KM5) (b 3 (l (q (a (a KBh KIc) KCD))) (b 4 K4F (l (q (a KiS KBf)))))) (b 8 (b 6 (l (q (a (a (a KQF KIc) KDI) KBT))) (b 7 (l (o (q (a KiO KDn)) (q (a (a (a KiR KIe) KBd) KCG)))) (l (q (a KfE KDI))))) (b 9 K3Z (b 10 (l (o (q (a KpZ KBd)) Kpa)) (l (o (q KEj) KKC)))))) (b 16 (b 13 (b 12 K3c K3d) (b 14 Kdy (b 15 Kdz (l (q KpP))))) (b 19 (b 17 K4G (b 18 K4H K4I)) (b 20 K4J (b 21 KPH K4K))))) (b 33 (b 27 (b 24 (b 23 (l (q (a (a KFJ KCk) KBW))) (l (q (a KL3 KBh)))) (b 25 KHr (b 26 KoH KC3))) (b 30 (b 28 K4L (b 29 K4M Kpe)) (b 31 K4N (b 32 Kok (l (q (a KEb KBt))))))) (b 39 (b 36 (b 34 (l (o KM8 (q (a KEl KBW)))) (b 35 K4O K3o)) (b 37 K3p (b 38 K4P K4Q))) (b 42 (b 40 K4R (b 41 K4S KeG)) (b 43 Kph (b 44 KxO Kpi)))))) (b 67 (b 56 (b 50 (b 47 (b 46 Kpj KJu) (b 48 K4T (b 49 K3w (l (q (a (a (a (a (a (a KVq Kuc) KDI) KES) KJa) KAq) KuF)))))) (b 53 (b 51 (l (o (q (a (a (a KFJ Kdl) KHM) KCn)) (q (a (a (a KFK Kdm) KBq) KCm)))) (b 52 (l (o (q (a (a (a KEg KER) KLQ) KCn)) (q (a (a (a KCD KB7) KLO) KCm)))) Khj)) (b 54 (l (o (q (a KL0 yO)) (q (a KBe KEL)))) (b 55 KFI KEU)))) (b 61 (b 58 (b 57 KeX Kcc) (b 59 KeW (b 60 KRS (l (o (q (a (a KCn KAt) KAG)) (q (a (a KGL KAq) KAE))))))) (b 64 (b 62 KfI (b 63 KJB (l (o (q (a (a (a KEC Keg) KAS) KER)) (q (a (a KeQ KAD) KB7)))))) (b 65 Kea (b 66 (l (o (q (a (a K4U KAb) lX)) (q (a (a K4V KEb) KAY)))) (l (o (q (a (a (a (a (a KFH KEb) KAY) KDG) KDN) KBN)) (q (a (a (a (a (a KFG KAb) lX) KDH) KBV) KEi))))))))) (b 78 (b 72 (b 69 (b 68 (l (o (q (a KFK KFG)) (q (a KFJ KBI)))) KFx) (b 70 (l (o (q (a KFJ KDH)) (q (a KFK KDG)))) (b 71 (l (o (q (a KFF KEN)) (q (a KFE KCK)))) Kn3))) (b 75 (b 73 K2I (b 74 (l (o (q (a (a (a K4U KEf) KBN) lX)) (q (a (a (a K4V KCD) KEi) KAY)))) (l (o (q (a (a (a KZ8 KFG) KAY) KA6)) (q (a (a (a KDI KBI) lX) KA2)))))) (b 76 (l (o (q (a (a (a KeT KCr) KAS) KER)) (q (a (a (a KCm KCs) KAD) KB7)))) (b 77 (l (o (q (a (a (a KeT KAt) KAE) KER)) (q (a (a (a KCm KAq) KAG) KB7)))) (l (o (q (a K30 KCn)) (q (a (a KBd KFG) KCm)))))))) (b 84 (b 81 (b 79 K4W (b 80 (l (o (q (a (a (a KRK KBD) KES) KEi)) (q (a (a (a KRL KEJ) KB0) KBN)))) (l (o (q (a (a (a K31 KBe) KDI) KEJ)) (q (a (a (a (a Kd0 KAD) KDt) KBd) KBD)))))) (b 82 KJh (b 83 (l (q (a (a KGC KCN) KES))) (l (q (a KBd KOg)))))) (b 87 (b 85 (l (q (a (a KDI KOl) KAA))) (b 86 (l (q (a (a (a (a (a (a KBW KBd) KBw) KCr) KCP) KB5) Ko0))) (l (q (a (a (a (a (a K36 KB0) (k 36)) KAt) (m 8 KCK)) KOn))))) (b 88 (l (q (a (a (a (a (a (a (a (a KBW KAY) KB5) KBw) KDs) KCr) KCP) KBd) KOg))) (b 89 (l (q (a (a (a (a (a (a (m 15 KBW) (m (-20) KCf)) KeB) KeK) KB5) KLp) KOl))) (l (q (a (a KAq KBW) KBw)))))))))) (d 54 (s 6 12 8 0x80240101401a1a50456228e) (d 9 (d 41 (d 3 (s 5 10 16 0x604c01921f5850540c80204424044522d0111483) (s 5 11 19 0x1004e00e4a3ed85829031002046120118a2008188660231441100)) (s 5 9 14 0x202401246a08a182c1102c467a0602c9)) (d 33 (d 6 (d 41 (d 3 (s 5 11 20 0x782800c0041203e7e60a85506500a08a0502a045294b50228851143) (s 5 12 21 0x501340220041101a1f6a12852831401410a05015010a51441462810a20a2143)) (s 5 10 16 0x20440280414071f6848521041181831c48118866)) (d 41 (d 10 (s 5 14 20 0x880008037005610a04500887d7e16414a0314005011900c8319346436400a001908646) (s 5 14 24 0xaf800403104ac03004280447cea13209ae2140c2800a043201901ae014043206bb03233201ae00c88326)) (s 5 9 17 0x10120092350450c1608816060d9ac140c0584c6))) (d 6 (d 42 (s 5 12 16 0xc81340220041101f1f921c842861401e07831f1c811e21e6) (d 3 (s 5 10 17 0x24130064a7da18108410840404811144b8044210843) (s 5 9 18 0x382c010a0a3ee181105084340c0884412211a0e43))) (s 5 9 13 0x101200923ea186101064d21c048446))))) ⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR1 r6⟩⟩⟩,⟨⟨OR1 r7,⟨OR1 r7,OR1 r8⟩⟩,⟨OR1 r8,⟨OR1 r9,OR1 NG⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 NZ,OR1 OI⟩,⟨OR1 OZ,⟨OR1 Pc,OR1 OP⟩⟩⟩,⟨⟨OR1 LQ,⟨OR1 LQ,OR1 Oo⟩⟩,⟨OR1 Pr,⟨OR1 Qo,OR1 My⟩⟩⟩⟩,⟨⟨⟨OR1 Vo,⟨OR1 Sj,OR1 PZ⟩⟩,⟨OR1 PZ,⟨OR1 Oe,OR1 Rb⟩⟩⟩,⟨⟨OR1 Rb,⟨OR1 TM,OR1 St⟩⟩,⟨OR1 St,⟨OR1 Sx,OR1 Ux⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 Ux,OR1 Wi⟩,⟨OR1 lS,⟨OR1 r63,OR1 no⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR1 Bu5,⟨OR1 D9U,OR0⟩⟩⟩,⟨⟨OR0,⟨OR1 EGY,OR1 EV1⟩⟩,⟨OR1 FD4,⟨OR1 K6,OR1 ABf⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uhf

set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
set_option maxHeartbeats 2700000
set_option maxRecDepth 5200
namespace Nr78M
set_option maxHeartbeats 62000000
set_option maxRecDepth 9000
private def Xo:Lean.RArray ugQ.Lh:=(LD 45 (LD 22 (LD 11 (LD 5 (LD 2 NH (LD 3 Ol (LD 4 (Ma (MA KS Oi)) Qi))) (LD 8 (LD 6 (Ma (MA KS RY)) (LD 7 Ss WE)) (LD 9 XA XK))) (LD 16 (LD 13 Yo (LD 14 (Ma (MA KS Z8)) (LD 15 (Ma (MA KS _rE)) (Ma _rG)))) (LD 19 (LD 17 (Ma (MA KS _rH)) (LD 18 _rJ (Ma (MA KS UF)))) (LD 20 (Ma (MA KS _rK)) (LD 21 (Ma (MA KS (KU UF (No (-1) _rK)))) (Ma (MA KS _rL))))))) (LD 33 (LD 27 (LD 24 _rT (LD 25 (Ma (MA KS (KU (KU (KU (KU (KU (KU _rZ CkV) CDs) B5z) B97) UF) CrX))) (LD 26 Bpa BnA))) (LD 30 (LD 28 (Ma (QB B50 B5y)) (LD 29 (Ma (QB BVS (QB (MA KS PG) (MA KS (KU ZL AyN))))) (Ma (QB BVS CNg)))) (LD 31 (Ma Czh) BCx))) (LD 39 (LD 36 (LD 34 DG9 (LD 35 (Ma (QB (MA KS (KU (KU AS8 ASC) AUy)) (MA KS (KU (KU (KU (KU (KU (KU AT5 AT6) BbX) B97) yX) UF) Nw)))) (Ma (QB BQ0 (MA KS (KU (KU (KU (KU AW0 AT6) tS) _rH) _rM)))))) (LD 37 (Ma (MA KS (KU (KU (KU (KU AWM CDs) Adn) AcO) (No (-4) _rL)))) (LD 38 (Ma (QB Af0 (QB (MA KS (KU (KU AeB AYo) Aae)) (MA KS (KU (KU (KU Af2 AYo) CDs) Aae))))) (Ma (MA KS AX5))))) (LD 42 (LD 40 (Ma AmQ) (LD 41 (Ma (QB Af0 (QB (MA KS (KU (KU (KU PG (No (-4) AUy)) (No 128 BSW)) AVa)) (QB (MA KS (KU (KU (KU AwL Apz) AVa) AcO)) (QB (MA KS (KU (KU (KU (KU Apz (No 4 Z8)) AVa) yX) (No 4 UF))) (MA KS (KU (KU (KU (KU (KU Afa Rj) Apz) (No 2 Z8)) AVa) B2D))))))) (Ma (QB (MA KS (No (-1) _rK)) (QB Aqx (MA KS (KU (KU (KU (KU (KU (KU (KU (KU AYK AZI) (No 6 AUy)) (No 64 BSW)) Adn) tS) B2D) (No (-4) _rL)) AyN))))))) (LD 43 (Ma (QB (MA KS (KU (KU Aqf AYI) Ajq)) (MA KS Abn))) (LD 44 (Ma (QB (MA KS (KU (KU XV Bh5) AYI)) (MA KS (KU (KU (KU BnC AUy) AYI) AlV)))) (Ma (QB AWL AMM)))))))) (LD 68 (LD 56 (LD 50 (LD 47 (LD 46 (Ma Ay4) (Ma (QB (MA KS (KU (KU PG (No 8 Yy)) _rH)) (MA KS (KU (KU (No (-8) ZL) (No 8 Yy)) _rH))))) (LD 48 (Ma (QB (MA KS (KU Oi (No (-8) ZL))) (MA KS (KU (KU Oi Apz) yX)))) (LD 49 (Ma (QB (MA KS (KU (KU AT6 Apz) yX)) (MA KS (KU PG AT6)))) (Ma (QB (MA KS (KU (KU (KU PG RY) AwN) (No 8 Yy))) (MA KS (KU (KU RY (No 8 Yy)) AmR))))))) (LD 53 (LD 51 (Ma (QB AXd (MA KS (KU (KU (KU Oi Rj) AUj) Apz)))) (LD 52 (Ma (QB (MA KS (KU (KU Rj Apz) Ap0)) A08)) (Ma (QB (MA KS (KU (KU B2B AeB) AX5)) (MA KS (KU (KU Af2 Bh5) AX5)))))) (LD 54 (Ma (QB (MA KS (KU (KU (KU XV Af2) Bh5) (No 2 Yy))) (MA KS (KU (KU XV (No 2 Yy)) AZH)))) (LD 55 (Ma (QB (MA KS (KU (KU AuH Wy) AZH)) (MA KS (KU (KU (KU B2B AuH) Wy) AeB)))) (Ma (QB (MA KS (KU (KU AeB AYo) AtR)) (MA KS (KU (KU (KU Af2 AYo) CDs) AtR)))))))) (LD 62 (LD 59 (LD 57 (Ma (QB (MA KS (KU (KU (KU AuH AUy) AYI) Ay5)) (MA KS (KU (KU ZL CHv) Aw9)))) (LD 58 (Ma (QB (MA KS (KU (KU (KU (KU Bh5 AUy) AYI) AX5) Ay5)) (MA KS (KU (KU (KU (KU (KU BCz AeB) AUy) AYI) AX5) AlV)))) (Ma (QB (MA KS (KU (KU (KU (KU BCz Wy) AeB) AtR) AlV)) (MA KS (KU (KU (KU (KU Wy AYo) CDs) AZH) AtR)))))) (LD 60 (Ma (QB (MA KS (KU (KU (KU BnC Af2) AtR) AlV)) (MA KS BMY))) (LD 61 (Ma (QB Aqx (QB (MA KS BD6) (MA KS (KU (KU (KU (KU (KU AW0 AT6) BLP) tS) _rH) _rM))))) (Ma (QB Aqx (QB (MA KS BD6) (QB (MA KS (KU (KU (KU (KU (KU (KU _rR (No 16 ZL)) AUj) (No (-2) Z8)) yX) UF) (_ub 2))) (MA KS (KU (KU (KU (KU (KU (KU WM AT6) BLP) tS) B97) yX) Nw))))))))) (LD 65 (LD 63 BHM (LD 64 (Ma Aaf) (Ma (MA KS (KU (KU (KU (KU Cd2 AUy) CDs) B5z) (No (-2) BAE)))))) (LD 66 (Ma (MA KS (KU (KU (KU (KU Aqf AYI) Ajq) (No 2 BAE)) Nw))) (LD 67 BZI Bdg))))) (LD 79 (LD 73 (LD 70 (LD 69 (Ma (MA KS (KU (KU BgA BMZ) (No (-2) BAE)))) (Ma (MA KS (KU (KU BgA BMZ) (No (-2) (_uc 24)))))) (LD 71 (Ma (MA KS (KU BMZ (No (-2) BNp)))) (LD 72 (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU BgB (No 192 BSW)) (No 3 AX5)) (No 12 BMW)) (No 4 A07)) Aae) (No 14 UF)) (No (-3) _rK)) (No (-12) _rL)))) (Ma (MA KS (KU (KU (KU (KU (KU (KU Bpe CDs) AX5) B5z) Aae) B2D) CrX)))))) (LD 76 (LD 74 (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No 144 ME) (No 68 Me)) (No (-64) TJ)) (No (-36) Oi)) (No (-74) XV)) (No 8 Wy)) (No 101 AUy)) (No 1088 BSW)) Amu) (No 68 BMW)) (No 6 A07)) (No (-19) AX4)) (No 60 UF)) (No (-8) _rK)) (No (-68) _rL)) (No 4 BMZ)))) (LD 75 (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No 640 ME) (No 296 Me)) (No (-262) TJ)) (No (-150) Oi)) (No (-312) XV)) (No 50 Wy)) (No 441 AUy)) (No 4736 BSW)) (No 296 BMW)) (No 16 A07)) (No (-92) AX4)) (No 265 UF)) (No (-56) _rK)) (No (-296) _rL)) (No 25 BMZ)))) (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No 686 ME) (No 322 Me)) (No (-296) TJ)) (No (-174) Oi)) (No (-348) XV)) (No 34 Wy)) (No 480 AUy)) (No 5152 BSW)) (No 18 AX5)) (No 322 BMW)) (No 26 A07)) (No (-94) AX4)) (No 284 UF)) (No (-34) _rK)) (No (-322) _rL)) (No 17 BMZ)))))) (LD 77 (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No 708 ME) (No 332 Me)) (No (-304) TJ)) (No (-168) Oi)) (No (-362) XV)) (No 48 Wy)) (No 491 AUy)) (No 5280 BSW)) (No 10 AX5)) (No 332 BMW)) (No 30 A07)) (No (-93) AX4)) (No 299 UF)) (No (-48) _rK)) (No (-332) _rL)) (No 24 BMZ)))) (LD 78 (Ma (MA KS (KU (KU (KU (KU BnF (No 16 UF)) (No (-3) _rK)) (No (-16) _rL)) BGN))) (Ma (MA KS (KU (KU (KU (KU BnF (No 16 UF)) (No (-4) _rK)) (No (-16) _rL)) BGN))))))) (LD 85 (LD 82 (LD 80 (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No 324 ME) (No 152 Me)) (No (-144) TJ)) (No (-86) Oi)) (No (-164) XV)) (No 8 Wy)) (No 227 AUy)) (No 2432 BSW)) (No 12 AX5)) (No 152 BMW)) (No 12 A07)) (No (-44) AX4)) (No 131 UF)) (No (-15) _rK)) (No (-152) _rL)) (No 4 BMZ)))) (LD 81 (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No 88 ME) (No 42 Me)) (No (-39) TJ)) (No (-23) Oi)) (No (-46) XV)) AUj) (No 62 AUy)) (No 672 BSW)) (No 3 AX5)) (No 42 BMW)) (No 4 A07)) (No (-12) AX4)) (No 37 UF)) (No (-4) _rK)) (No (-42) _rL)) BGN))) (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU AX3 (No 11 TJ)) (No (-3) Oi)) AZI) AUj) (No 5 AUy)) (No 64 BSW)) (No 10 AX5)) Adn) (No (-5) AX4)) (No 6 UF)) CrX) BGN))))) (LD 83 (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No 572 ME) (No 268 Me)) (No (-256) TJ)) (No (-153) Oi)) (No (-290) XV)) (No 10 Wy)) (No 401 AUy)) (No 4288 BSW)) (No 24 AX5)) (No 268 BMW)) (No 22 A07)) (No (-77) AX4)) (No 234 UF)) (No (-54) _rK)) (No (-210) _rL)) (No 5 BMZ)))) (LD 84 (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No (-2377596) ME) (No (-1121948) Me)) (No 988300 TJ)) (No 629390 Oi)) (No 1205746 XV)) (No (-80107) Wy)) (No (-1693979) AUy)) (No (-17158208) BSW)) (No (-137596) AX5)) (No (-1121948) BMW)) (No (-83798) A07)) (No 316889 AX4)) (No (-1000000) UF)) (No 138723 _rK)) (No 836734 _rL)) (No (-36897) BMZ)) AyN))) (Ma B2F)))) (LD 88 (LD 86 (Ma (QB (MA KS (KU (KU CrY (No 2 Z8)) AyN)) (MA KS (KU BnC (No (-2) Z8))))) (LD 87 (Ma (QB (MA KS (KU Bvd AuH)) (MA KS (KU (KU BkX Af2) AyN)))) (Ma (QB B50 (MA KS (KU (KU (KU CrY Z8) qW) AyN)))))) (LD 89 (Ma B2G) (LD 90 (Ma (QB (MA KS (KU (KU (KU (KU (KU AS8 AUy) (No 16 BSW)) BMW) _rN) AyN)) (MA KS (KU (KU (KU BnD Aw9) BGM) _rL)))) (Ma Bpc))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 28
private abbrev Kz:=KA 30
private abbrev Lm:=KA 40
private abbrev ML:=KA 59
private abbrev Mw:=KA 29
private abbrev NK:=KA 49
private abbrev Nv:=KA 33
private abbrev OS:=KA 61
private abbrev OU:=KA 31
private abbrev O4:=KA 41
private abbrev QD:=KA 48
private abbrev Qj:=KA 44
private abbrev RD:=KA 47
private abbrev Rq:=KA 51
private abbrev llu:=BE 3224725
private abbrev llw:=BE 4576405
private abbrev llx:=BE 4576406
private def Zu:=BE 3224724 0x6c024804082ef6080f2604827260906abc10fb7190fb7403f660843ed58a65e9e4838b818ef38193438a94132e1389b021766ad242d9e589d6481cd560
private def ddb:=BE 4441235 0x4c0ec1eb5c5be00cf2284dc09a61dcc4fcbd75e20e25c3b54bf727f8e5fb93fd011c5d60d398477e7e443975ec17373fee00a0613bdcafb516e1f18605ac05c0863dc5a72a8d427b286c56f35eb172e76c3
private def ddc:=BE 3499153 0x1b402493e008a2aec12b1aa9406ddb0b5a78a02be0bae12512165194a7877b3b842c581ff91c4ec29ce80efde2f21dc21423b8428e441704484ba20
private def ddd:=BE 3224722 0x3601240204177b0407930241393048355c0af83f664843ed18aedc5e4838b81071780838b8a94132e1389b021766ad220e2e589d6481cd560
private def dde:=BE 4174741 0x1041c18c151585c8122b60708e7a22ae1313ea0a7ae29414f5c500fe643ae44027c14f5c53312da4bfa4ee3a24f07d1f966c21ecfa61aa7a1a2272a703a2fe05b37a4fd10f67d3092a514c42829eb8beb6be357a04672b13
private def ddf:=BE 3224724 0x3601240204177b0407930241393048355c0af83f660043ed2043ed1843ed18a65e9e4838b8107178193438a94132e1389b021766ad242d9e589d6481cd560
private def V6:=BE 4170901 0x2ac3020617ae0ca0526c1a03ec981852aff2002751610d7817bf02de1973000032e6001865cc0072057285f265cc01cc46048d81181237011812362f23a259f10caa6cc031e0dfce446048d9753035f40e2027e0
private def ddh:=BE 3761299 0x6e30732a8e007f088b804cce71c1aae5f202f9f611323c1f815f23f910329f4a2ca6bf6be4253e94f63c912c0f244b80f244b17f989a7c47663d4e037f658723c912ca10be6df9
private def ddi:=BE 4166805 0x2ac3040c2f5c00ca0526e00d01f64e1852aff2004ea2c21af02f7e05bc65cc00483d36c1c815ca17cb2e600e483d36c0518123608c091b811812362f23a259f11954d98063c1bf9c918123696a606b90e2027e0
private def ddj:=BE 3761298 0x3718399547003f8445c0266738e0d572f9017cfb08991e0fc0af91fc88d29afdafbca7d2813c912c0f244b80f244b17f989a7c47663d4e037f658723c912ca10be6df9
private def ddk:=BE 398723 0x12fb84
private def ddl:=BE 4035479 0x1b4308924ab87b57e6c0298ea93d04d5c5889b3823f02bc3122200f5d4f008196101c0cb080c1aae5e65279d17d1032c20fc262a1b0262a1b816e1b6c0355cbe3a54de67c994b906703141679d10361ecdaae5fe21045f6fc04f
private def ddm:=BE 4035478 0x6d0c22492ae1ed5f9b00a63aa4f4135716226ce08fc0af0c488803d753c130ab7b060d572f3293ce8be8743ee07cc2adec0898a86c098a86e05b86db00d572f8e953799f2652e419c0c5059e7440d87b009e822fb75
private def ddn:=BE 398724 0x11fb84
private def ddo:=BE 4170900 0xb6100f44c59031e243706e637a623b165a4405a664843322411e116ae0f222d5c1e02be44d897eef57f7180479e6cb01e79b2e01e79b2c544acda5e267003e4202539b94e43cf3658e2d5c1f0e97ad789
private def ddp:=BE 4306068 0x1c3f816dfc360012a965eb01990b6a277ca37e20950eb2a89d02e6366448220238bac202be557356679140055a08e452da0e0895a228d6ceccb8b22c3038405f4a91364f489afc68e2eb0c2138c45e95255e01c3
private def ddq:=BE 4306070 0x1166c0968765c15c89acc15b3ccec052754fc8015db8d51f574fc91f574fd047d5d3c86b493f8ae03464c234a3f09f735a49fc143f3e66087e7cce043f3e6629ba1fe6f88af19325c04a5e276e487e7ccd223736b8811af56bf0
private def ddr:=BE 4437142 0x166a6088a314e006b1ed87c01ad163570cec42d64003760610bfa5e21e0cb980390cb9803a032e60091f5e24d1c879ccddf77d7893415ab93ce0b57279e05ab93ce2fd009fd3c4f5a86b80693ecd7725ab93ce970bf13049f885160
private def dds:=BE 3761299 0x1ae01e482e001ec3d4e0139901f03757e481058b84523271f11fc89923f913015f2aeb47fbdb62301549f5c1527d781527d717497ff9c49027ee2033c032f2549f5ca1039e199
private def ddt:=BE 3224723 0x6c024804082ef6080f2604827260906abc10fb7210fb730048670aedc5e4838b81071780838b8a94132e1389b021766ad220e2e589d6481cd560
private def ddu:=Rq (BE 3224724 0x6c024804082ef6080f2604827260906abc10fb7210fb730048608048660aedc5e4838b81071780838b8a94132e1389b021766ad220e2e589d6481cd560) ddt
private def ddv:=BE 4027541 0x368600449255e00f6afcdc0298ea93a89ab8b089b3823f02be97a10006244410355cbc65279d17dc1032c208a62a1b04c543705b86db01aae5f0e953799f1329720ce03141679ca06c3d8c0d572ff884117dbf9
private def ddw:=BE 3486871 0xdb04900b0020bbdf0040793e0048273d8241aafc43edf243edf30121b10121b08121b0c3c9638aedc5f789d641838be0020e2fe10717c54a0997c01389b3885d9ab72838be989d6447355e0
private def ddx:=ML (BE 4306069 0x35ed015c92eb040e63bb0409346501d5e549200049950dda5525407df487187df487703b589c38a321cd3d41dac4e0c6f6deb80a724e18e4e77b3ce2c723dec01f5b00eb20dedbd621f7d21e28890f52847c32c20) (BE 4977812 0x647fd8013e75d8af0087786f3bcd34f2de780493a695840aa48b1811ccb9c9a6de750e98ede750e9b8c68386b1648240398496db3df47531a0e1ac31dcc861e02cb2c92e383d661753c55230f3097015e2806d1c83b990c3941a511d3ff9)
private def ddy:=BE 4977812 0x668ce8014441cb2f008867fc1fc11ccb9c9892605c1380590f1e0841969876aa8a3731d8e8a3731db4b59379a19e2d79b18499b60cc4b52d64de683260b5a5e03911078e38764b13c9c55aafa105b0160afeefec84c16b4b942783a629b9
private def ddz:=BE 263555 0x3bb86
private def ddA:=BE 4973717 0xcd19d0028883965e0110cff83f84732e72629302e09c0590f1e08432d30ed501451b98ee605146e63bead64de6805ac9bcd0be2d79b18499b60cc4b55ac9bcd06982d69781c8883c71c3b2589e4e2ad57d082d80b057f77f644c16b4b942783a629b9
private def ddB:=BE 263556 0x37b86
private def ddC:=BE 1410 0x1e
private def ddD:=BE 1410 0x3e
private def ddE:=llw 0x12171838ba977e00a98737ae1151a09f1486efbdc412399fb696ab256416ab25670daac959d8871ee4639886f508f5438f7230666957a612e81b3481e456e9e3c55c4e57e2f6da226dc074e8331798e9ede2c816537a67dc04ada1e1
private def ddF:=BE 1410 0x1c
private def ddG:=BE 4977813 0x73c670276788d803e8eebaf29ebff815007ebc59c0892dc809561958c66e4e51608bfe2904bca57ac2051608bfe2813f0da34a805c8578d645bf705963451ec425e52bd6102dff9169c40d867dbf5b2b099165d2d46c33edfad5059385053c764f084788107090b3d4
private def ddH:=BE 3769495 0x48f819c988c16d29be09327af282cc95870be1bd247cb26113bc13027782785cb578ce4a0f00c3006f9b90941e03c8941e006277826076687704ef04f8bbaa0f5e2beee92f0227d23792778279454f700ea6176d63
private def ddI:=BE 3904661 0x178a049a9c6816ae0c6039c129896e5d4e50a2ff9b659c0267259c022997990e11a360d9d49670081a7c26d8403a9f2001d4f9800753e62838971fc54b0ed0b0cf9baa8803a9f25912ada9c03a9f21
private def ddJ:=BE 3900563 0x23860d5a0370060aec766969b1a11bbc5f001efc98559a64d16bb1d63b5d8eb016f35bd417ead763ac016bb1d796794e82e2cdeaccd810f7112a56bb1d650db0d31c0431300937b1d43
private def ddK:=BE 4035730 0xb0a018abc700d844cf839c83160292964900627ae1bed8c180b788c0919023024608c8c7cc242cbc5dd48c091a6118123070018c4b88f384359016cd776f01564a7c63250f260
private def ddL:=Kz (BE 4305811 0x5853062af1c61b0899fc39c831781494b2740189ebe37db183c05b88c091b455929f06230246c46463e7890b2f177eaac94f8611812363800c625f23ce10d6702d9aeedf019cca4160264a1e4f0) (Kz ddK dde)
private def ddM:=BE 4441236 0x981d83d6b8b7c019e4509b8134c3b989f97aebc41c4b876a97ee4ff1cbf727fa0238bac0011c5d60c398477e7e443975ec17373fee00a0613bdcafb516e1f18605ac05c0863dc5a72a8d427b286c56f35eb172e76c3
private def ddN:=BE 4035729 0x2e0807aaaac03985e5e0ff3d98940bfb861d9dc5aa094ca76425329d9c04fcec0013f3b20e7fb9a323fa74dfd4806005c4c4f75fe80bb04b278f1a59a235229220
private def ddO:=BE 3224723 0x3601240204177b0407930241393048355c0af83f66003f664043ed18aedc5e4838b81071780838b8a94132e1389b021766ad220e2e589d6481cd560
private def ddP:=BE 4035730 0xa1901432e0c0caa5c1830bf86603de88c900166ae15c8dd980a7854ca5801222bc489d554c63d19c51f04eaaa61c085f56e226a4beb4059710b3b04eaaa7f1d4c95b23ba37060
private def ddQ:=KA 43 (BE 4297873 0x6a730029e7d9dc022598a5e1fbb76f176c125c020f09b089ea25c07b738301cf54cd86000a99b0cec4af1ef3f554cd8622392e433e2b379f7e7016824bc7c05209349c13fe5868) (BE 4166547 0xac342d5aee600d4a684601a6a0d2c3e2d23d0005fd203bd1f574e1ef6cc64cb62c088e582260d47d5d39a7a0ec41db8b1478a17ccde469c62a2c0bc72a75a27a0ec2f9c3674023842391af8)
private def ddR:=BE 3498897 0x7e01501fa09d76602bd2ec50210545ef55201feb8e1e997de4d7017d367f52e125c7650da6aa8218061689b3fa126cfe8f0a56011d3339aaf3b00
private def ddS:=BE 3490964 0x6a0131e6c0085680c25e9ec14d3ae4015140e2af1a7557202301c43d55c8013f10ccfca4135954c4603888301c40301c51cd0cf3315f7380089499380460b5ab3c7943
private def ddT:=BE 3761047 0x283018530c359f17006707c376d2f010e0a0f48fa0a0f48fa7c124006f0a306e7a0a0f48f93a2121090e5f04872fc121cbf003e7fc649b037e0313dd8e6e5417224397cc1f0491e80fdc34b3cc584a085f1
private def ddU:=BE 4310167 0x3c1c40380a4fd24c20008d4602ee17630194007b8214c5e3c8041063ecba7f967155e3d7f885991d19e6265702df5d41a9670b3f30761d145591c4d41a967f113c00a54b0ea67978a0cb2827e25c9f00570e75d86f107533cb810f6063d0cfcc1d85
private def ddV:=BE 3363994 0x624f2fd00020605c68d818163e0b338b9f6d18e19ddc38a7770e1312797c5692de281c6d81692de61accffd44a197f183dee2a50cbff122e0bc4cbc2c4724ddd47c1a6fa61dabbefc5460b7701ec179c89bba8f91a2040c270061
private def ddW:=BE 4043672 0xe337f81049f874000182601e25f0c464960fa818351b51049f8690004dbc5f6444b8c38918b2070fc3665d90777ec9f0bdf166df41000fe6d78cb949f0bdff3f5817a105c4b4984a51f2b1667e4062c9f07f7c909eb07708a949bc03380308045
private def ddX:=BE 3765400 0x17a3d3c096f4bc010ffb7f4000d66086e50606f27de0102dc5fba543bf3f34687089ebd87c651f6f8063d6cfe4599ac9f3266768fa8b663cdc427745a356cc79bf1254d7e4aca3edf0def6170e8b33ffc50550eee0281327fc7db6a05
private def ddY:=BE 4175001 0x1360ca70191757f01360ca7200011c70015c0b70ccb039738e0b60dfc7dff72f094144020fdff72f36dea7f72e4d0eb908e4053c3f5431b3012d1fc30b26875cf8928d37d7a03de32b00991ca2f80b487e7380e4053c00b70481f8551b108780de0b727a5a43f3900ff
private def ddZ:=OS (KA 90 ddX ddY) (BE 4437144 0x66079d9f00789bf6fd0002ead81489aa998edce4c8029afd68a30a15d9bc4dfb7805988fdcf11092bd11c4772fa08120769a8ac4cafa2d34f7f425b8c70e01a9b36866e85cf91f137ede180b399dfc4471d1bb70b11f7ae10cc2262e4021257a230377ee8c802edcac5)
private def Bsd:=OS (BE 263811 0x57ae0e) (OS ddW ddZ)
private def BnP:=BE 1070223 0xfe3500c09ff2a0073e2674787e1c030521d25703a0
private def Bdn:=KA 88 (KA 27 (BE 1666 0xedb) ddV) (KA 89 Bsd BnP)
private def AzC:=llw 0x1cfa9f9c2001f573064cac66c015c049cfcc090418e21600f6b858f9177e037ec137a64397b3630df4609bd3211bc4deae00a908b9fe1bc4deaf002d5ec7c33cec137fc5c61dcea380dc62058f26f137aba56bbfe881bda538d85d2fd4ee1
private def BI4:=BE 4846741 0x6ba2d054047765004015d015c1aeb5eed88adf232f882d70b8f8868ebd2da24aa01cb8a632a22288256e51f76725500e5ce684cb398e3eae8a9934342659cc437cedeaa037cedeaa393d9bafef8afcc515aec04f0a033a7010dd910b3737cedeaa1
private def BA8:=BE 4977815 0x39e33813b3c46c01f4775d794f5ffc0a803f5e2ce04496e404ab0cac63372728b045ff14ca2c117fc5e5938505240da34a805c8578d645bf112f295eb0c964e1414881658d147b112f295eb0c0b7fe45a7103619f6fd6cac2645974b35938505211b0cfb7eb5f64f084788107090b3d4
private def Bpn:=BE 3896471 0xfb8b13c00052b829b08f8011794c700c696bbdc640171f0178ade7d5bec64d5bec6b356fb014a1a58442d9b621f49f0fd12c5971003f0080b4e49850776c87211208f1104af73c5fe2828485b36802b411a42586f494
private def BVb:=BE 3900312 0x77b1801a3d620e67f14d5869c40e7b06003f60a93cfdb0549e7facf190d45ab158d2b62b8e484e60ccc16a3b67c8cc2823a2d58ac6f2b62b8e22f38b8180cd74f11c3e9dcc4c933c4e3812ac495f92440bd7ce7dacc03fe4b965557332a1
private def Bpo:=BE 4436888 0x2e60c2f4bfe6805cc0d40f883e8ad953de627157d9df24afb3be49c39cef436e1ce77a180ef1ded8208aa345bd184625552fc8ef6c1004745332b9e1ce77a1c9f457850951ec56fc699782b86b3932519f71ded8205a65e0ae1c209ccc63e9664cfe078539baf8
private def BPg:=BE 4838551 0xb01dc0d153467016e3277cccca592f15b42429ce925a7564f3492d3ab27e889595810c21ee279a4103da9ce990852f2fcfd043e012a2925a7564f889882e428c173f7d139e0d4de5eedf28f79d4abf9c3dc4f3427aacd945900c972b268c8f7a7ccf0c80b4acad9e034792fccf0
private def BXl:=BE 4977558 0x8bde106695cfaa00b4bfb7879af3b8c7a82ea43f2c44c145b25f011c35e4a28c72ca32aa740357f7ee006bc94518e043dfcbdfcf51a716080be82f6195da6c1318eec75039e3a58438299a99cefd6709bdfa3e84988200f72af72eb0005335339df017de6f34c90e4d8512b1
private def BGT:=BE 4572051 0x7106c01652d5d780931e80fe1ac0995c9957801c03c1e30c4231510c0711001c06f973c13086e5640005cf04c3b13cc88807bb959000c27fcb0e32ba18febcb004cb0270306fc009c0679a36016313fe5871
private def A6l:=KA 56 (BE 4306069 0x3383829027898021b8695e0a06d8fc41128ffc4198364d7b17bc8cbb17bc8d06c5ef2022060eb4c3bb4f3c2405e56775103075a340c1d6e040c1d6e38636c3b78adf093bfc05b2711ff013d9888f543c8d64140c1d6e1) (BE 4834453 0x962c8003bb753174031fb9b61e60458a84cf0257ae1b0927c8fa800ac389976043c1e6e2fe9f1e6e2fe8126d2d3341a6a9051dd561a755c7369699e09b4b4cf098cb811870e826ef5e300bb67bcd020d61e65fb03cdc5fd3c439dd43ac2f99c49e61)
private def BEB:=BE 4707475 0xe582c00b7bb2d3e012a3351be02b73917156dfcbfc41540cfb03805d94c06fccc904881ae8130198a2a7f5c5d500c6eb831e0f18780783c61e10d0da8b864f140a33c58fc660adc061685a3fe0371fa9f7dcac7304e1
private def BKH:=BE 3904659 0xbc5024d4e340b5706301ce094c4b72ea728517fcc067c967008195858c9197990e11a44b56d49670081a7c26d8403a9f2000ea7c8e0e25c7f152c3b42c33e6eaa8912ada9c03a9f21
private def BVc:=KM (KA 43 BEB BKH) ddn
private def AYe:=BE 4031379 0x13ea003f379d501a50fcbde10d5390451828737c3880e754179100468a73f8df573ebd54179131b1a3b4d0c2021e61bf238a822d6463f06c68ecc3a00f24816f95b429117811b1a3b1
private def Bpp:=BE 4977814 0x209f1a005e685f5ac026940851f0041081207c859b486784986eab3803a939db88d64ba57aa71fffdca271fffdc9271fffdc85d373682001d373682762a08d7889d41addcd8f139c7fff72004e3fffb9cf3971b088f15f4c97124c073b25397f81800426a39c7fff725
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 63 (BE 3499153 0x1f802a03f409d766015e97614084150bdeaa485c70f406bcbef26bda6cfea2e125c76286d3554086018591367f4126cfe87852b00474cce355e7600) (KA 25 (BE 3900559 0x1e74055478008d5a43049d89401328a68800009410934584411f8b85479f42ce5e43b315120c153010821c7303dc5deba6849b5dacc3231f40) (KA 60 (BE 3900561 0x8b201d043e827933c416c2adc04150642006eaf042e3becdb2ce5e5017f1a50751e8b3979477796c898d822a48041c539572ce5e506b431505718dacc1039f80) (KA 60 (KA 26 (Qj (KA 50 (KA 46 (ML (QD (llu 0x6c024804082ef6080f2604827260906abc10fb7190fb7403f660843ed0843ed48a65e9e4838b818ef38193438a94132e1389b021766ad242d9e589d6481cd560) Zu) ddb) (RD (Lm ddc (Lm ddd (Lm (Kz (BE 4170643 0x13458282e29617f64fb85fdc91e06567d7a005977e2e9375f80df3b69268c46048d121bf13c47499bc7e9db4934c2302468d8f07d3f9156056e7029a27ebfa30246f529e803134357bf0) (Kz (BE 4035474 0x9a28282e2942fec9f617f7247032b3eba005977c5d26ebe03fc46048c2437e2711d266f1f446048cc2302461b1e0fa7e455815b9814d13f5fa30246e3db4935008fa1abdf0) dde)) (Lm (NK ddf (Nv (QD V6 ddh) (KM ddi (KM ddj ddk)))) (QD (Nv (NK ddl V6) (KM (NK ddm ddi) (KM (BE 4027287 0x1b4300449255e01ed5f9b80a63aa4f44d5c5889b3823f02bcc488808d572f01aae5e4355cbcc6ab979949e745f00fc1032c2094c543613150dc2dc36d81aae5f1d2a6f33e4ca5c833818a0b3cea06c3d981aae5ff21045f6fc04f) ddk))) (Nv ddh (KM (BE 4035479 0xda18449255c3dabf36014c7549e826ae2c44d9c11f815e18911017aea780bd753c051f0dce60d572f3293ce8be8743ee07cc2adec0898a86c098a86e05b86db00d572f8e953799f2652e419c0c5059e7440d87b009e822fb75) (KM ddj ddk)))))))) (NK (Lm ddc (Lm ddd (Lm (BE 3224470 0x1d019c0e091d9e11636c0eb7eb435eb018e13a8882751184ea210ab4622c9e07013c240b80902f00902e013a886692f8e782150087f55d0481739d45e31d198023c065b0) (Lm ddf (QD (Nv ddl (Kz (BE 4035478 0x6d0c22492ae1ed5f9b00a63aa4f4135716226ce08fc0af0c488803d753c130ab7b060d572f3293ce8be8743ee07ac2adec1898a86c098a86e05b86db00d572f8e953799f2652e419c0c5059e7440d87b009e822fb75) (Kz (BE 4035733 0x1b430449255c1ed5f9b00531d527504d5c5844d9c11f815f0c488801eba9e0806ab978ca4f3a2f90e87dc0f28196100c4c54360262a1b80b70db600d572f874a9bccf8994b9067018a0b3ce440d87b28c2adec79) (BE 4580246 0x1391702baf20bc215d8dcf6061ed7fc487df0dbba42bc461c90af118700fe948cb970160eb5f0011f961bb0631d989fc7f4a8f664ffc2611d4dde21615930b813fc8064e67512873f932bac75c06c44ca41a42c2b2616d72d3006fc865e8614d22262f12)))) (ML Zu ddb)))))) (Nv (QD V6 ddh) (KM ddi (KM ddj ddn)))))) (KA 58 (KA 46 (KM (BE 4306070 0x1166c0968765c15c89acc15b3ccec052754fc8015db8d51f574fc91f574fd647d5d3c223736b8ae03464c234a3f09f735a49fc143f3e66087e7cce043f3e6629ba1fe6f88af19325c04a5e276e487e7ccd223736b8811af56bf0) (KM ddo (ML (BE 3769497 0xa9a02e7c6b040e8c5a06d558be348df2e06c0e410d237cb81b039044ed9156b36cc6f798500d9daca01b392402f44f7d98def389399810c2a89478e1bd626c32ab21b0f80b625b0c8a01b38305e438358724d9208b082b49b0390406d777b70) ddp))) (RD (KM (NK ddq ddr) (KM ddo ddk)) (KM (NK ddq ddr) (KM ddo ddn)))) (KA 46 (KA 55 (BE 3896468 0x1787004ac04ea01f3dbba9eda58b0099718085454204ee47b482d5df22e0b577c8812f46e14a364ef55f81deabf80ef55f8bd85263719fb465ac09c31f6f23bd57e30b577c8c4488918f1719b087) (QD (llu 0x6c024804082ef6080f2604827260906abc10fb720fd9b10121b30048608048648aedc5e4838b81071780838b8a94132e1389b021766ad220e2e589d6481cd560) (BE 3224724 0x6c024804082ef6080f2604827260906abc10fb720fd9b10121b30048658aedc5e4838b81071780838b8a94132e1389b021766ad220e2e589d6481cd560))) (RD (Rq (KM (NK (BE 3486870 0xdb04900b0020bbdf0040793e0048273d8241aafc43edf243edf30121b08121b244eb238aedc5f789d641838be0020e2fe10717c54a0997c01389b3885d9ab72838be989d6447355e0) (Nv (QD (BE 4166550 0xab0c20617ae00ca0526e01a03ec9c614abfd002751621af02f7e05b8cb9800065cc00707a6d8007e40ae50beb2e600e8d4c0d7146048d846048dc11812365e4744b3e4655366031e0dfce9181236013da981ae871013f0) (BE 3761046 0x3718732a8e00fe1117013339c70d572fa02f9f62264783f02bc8fe44023f910253e94385f36c01f94d7ed7d094fa53e42f9b627922583c912e07922597f989a7c8ecc7a9c0dfd961d1e4896013e17cdb5)) ddi)) (KM dds ddk)) ddt) (Lm (BE 3904656 0x34a408ca8ce041df324120eaec1009f9d84035e7a0bc3d87102fecc520bfb314047c8923bc3295151efaeba2ce3138affb6406afa12b88a59f9a1f020780) (Lm (BE 3224723 0x3601240204177b0407930241393048355e07ecd907ecd808f8048618aedc5e4838b81071780838b8a94132e1389b021766ad220e2e589d6481cd560) (Lm (llu 0x1d00ce07024767822c6d80eb7e9a1af580af84ea2484ea20855a308b2781e4240b80481780240b80275106692f8e3c10a8021fd5720902e39d45e18e8cc880cb60) (Lm (Nv (NK (llu 0x6c024804082ef6080f2604827260906abc0fd9b20fd9b40048620048618048618ae4b7e4838b8107178095a78a94132e1389b021766ad223266589d6481cd560) (QD V6 (BE 3761300 0x3718399547003f8445c0266738e0d572f9017cfb08991e0fc0af91fc88023f910129f4a2ca6bf6be4253e94f63c912c0f244b80f244b17f989a7c47663d4e037f658723c912ca10be6df9))) (KM (NK (BE 4035734 0x6b8c0f2417307b0f53c0139901fc06eafce404162f84523271fc23f913c88fe44f42db118c938937039575a3ff216d88c7e938937009527d7c0a93ebf01527d7c5d25ffe7c49027ee380cf00cbf22a4fafa5039e185) ddi) (KM dds ddn))) (QD (NK ddu (Nv V6 (KM ddi (KM ddv ddn)))) (Rq (KM ddw (KM (BE 4158615 0x6eea00456804b007b0e71700aba0fbf5282f3e113af88ffb6244429a3c5f02624442062444254181ac329f0e40f70559073917d3ede0fa7dbe0bebd0e0e5479e1d7c1183f133268dc3018e3b33f29dfdf63072a3cff1082042039) ddn)) ddt)))))))))) (KA 45 (Kz ddx (Kz (ML (BE 4306069 0x35ed015c92eb040e63bb0409346501d5e549200049950dda5525407df487187df487683b589c40a321cd3d41dac4e0c6f6deb80a724e18e4e77b3ce2c723dec01f5b00eb20dedbd621f7d21e2a63d43a847c32c20) ddy) ddz)) (Kz ddx (Kz (ML (BE 4306070 0x35ed015c92eb040e63bb0409346501d5e549200049950dda5525407df487187df487683b589c003b589c38a321cd3d41dac4e0c6f6deb80a724e18e4e77b3ce2c723dec01f5b00eb20dedbd621f7d21e2a63d43a847c32c20) ddA) ddB)))) (KA 46 (ML (KA 57 (Nv (BE 4310162 0x10b2806639e7e05b0f8ce80ab935fc40006256104ab41f003414fab4ad8225405fcca094aee42b60895f62b6089502b608958ef010f5ce2d35ffc7d02108b646c66f13ae001ec365090779f823) (NK (KM (Qj (KA 37 (BE 3900309 0x19bb00a8bf17c0851b35ef2f7c3c857d76c077cf53a335338a9826ec073e01fcf53a30bbf549877ea93877ea9397d7eadde6fd1cb770571af43a77ea9361b3ea3015dd3f19ea746377ea930446cf70) (KA 37 (BE 4977811 0x3af16c00b715cca38049d54d6fe7d7e4b15c23f2178bc00cf7741c020776d7c230d0567c063d00acb7d86d6c5f1718100acb7df02c9304ca7dfd772a95106a85553868af8f443f16018a9b05c06010cbd6fc9b10270c31aa1554e1) (BE 3503255 0x14b008565b00cb2f700ce7a700bc587201e09f5913fe4717a28a6067fc0612f7f49f4f812dc2ddf850c6029a5c3fef5989f025bfa7582cc089164f0462aa30b3fe030f4fd03f1a193360ac32eec0700205))) (BE 5239957 0x5d835e00481e193f70070ae49b07002f4ea019f201718ba9df249fe6136299a55e9ea010b41a81b0042d06a06f1042d06a06fc017193771971f2ec2100f7017193771910161cd367b002d8a2c31f38375c068ff14f98e83c6f012768df68f36b93e48640768c57e677568b8e5e1)) (KM (Qj (OU (KA 37 (BE 3900309 0x337601517e2f810a366bde5ef8790afaed80ef9ea7466a6715304dd80e7e4f53a323bf549877ea93877ea9397d7eadde6fd1cb770571af43a77ea9361b3ea3015dd3f19ea746377ea930446cf70) (KA 37 (BE 4977811 0x3af16c00b715cca38049d54d6fe7d7e4b15c23f2178bc00cf7741c020776d7c230d0567c063d00acb7d86d6c5f1718100acb7df02c9304ca7d3d772a951c6a85553868af8f443f16018a9b05c06010cbd6fc9b10270c31aa1554e1) (BE 3499158 0x14b010acb6032cbdc0673d380bc587203c13eb227fc8e3e8a29833fe03097bfa4fcddf850c6029a5c07fdeb3a6efc282f812dc248b2780462aa38e7fc061e9fa07e22864cdc0561977e0700205))) (OU (BE 4441236 0x485c41c5d4bbe00a98737ac22a3413c521bbef62091ccfd696ab25602d564acc36ab2566029e621bd423a0438f72365334abd212e81b3403c8add38f1571395f17b6d1136c074e8331731d3dbc5209cdd5bd6e0256d0e1) (Kz (BE 4309656 0x3b1984d8bb9b0b5aff0e1ee9c83c0170984d7f2e65773e428577dd050aefb801fe9b383ebbff4d8c1dffa6c7d2cb1b16f80cf8b5f7b80331890a6e1c5afbdc4462fbdce92daff184014af5f8bae5f05f3291cdfceefb50d7d4bbd9b0b8314accbf8bae5f05e03f) (Kz ddC (KA 32 ddD (KA 50 (BE 2962582 0x188157ee825e33a2a307869f258a9f258ef54188c2ff830bff8416bd998a46352ba5b9a15690f04031985ff015d36f03eedbe5a245fc67427d81ee18f2fbb6ebaa9183) (BE 398725 0x11700221eb))))))) (KA 45 (Kz ddE (Kz (llw 0x12171838ba977e00a98737ae1151a09f1486efbdc412399fb696ab256416ab25670daac959d6871ee4641886f508f5438f7230666957a612e81b3481e456e9e3c55c4e57e2f6da226dc074e8331798e9ede2c8273756f5dc04ada1e1) ddz)) (Kz ddE (Kz (llx 0x485c60e2ea5df802a61cdeb84546827c521bbef71048e67eda5aac95905aac959c36ab25675a1c7b9180871ee4639886f508f5438f7230666957a612e81b3481e456e9e3c55c4e57e2f6da226dc074e8331798e9ede2c8273756f5dc04ada1e1) ddB)))) (Mw (KA 39 (BE 3904407 0x90d0199f210ed5133d40df16c24de5fcf808e7f9d623853dff0a2b7a6c02b8c930303babdda242e1988bac930303d903ce0120429effb2def1890793820009bf5b45d4ee861cb657b9d09bf5b2da8a3646c22396adef1891) (BE 3638169 0x15d0017d1915d517f007e47cad3e40be26c80be26ceab022c87c44302ab022c033cb63cf3107fa89422b7394b63cf7b30925290b9f15e22c79f21a883c60473a19e0a74d903b72bd4345540ac11f32ddc9ef3dc524afa9208d4126)) (Mw ddF (KA 39 ddG (O4 (KA 54 (BE 4043927 0x647846e343b9403855c0019007704ed9977f803f6f953a9923d9f2119dfbe053247b3e894aafa7d28859231cdf984138d10b24614c002bf1510b246f3b90ad4e2b3b444c080118c76175177f34b4f347efab3b3a22d55c669b613f45fa67) (KA 84 (BE 3896472 0x3ee2c4f00014ae0a6c23e0045e531c031a5aef719005c7c05e2b79f56fb18803f008356fb193473ad9cd1ceb190b66d887d27c3f900fc0202d3926142d9b61c844823c4412bdcf13473ac1216cda009d442404b165dd02586f494) (BE 3908760 0x1431f1ae00004d7802d66fe385d89f819b9a734116ced29d789b239229b2f300bc4d91ca200c885e8e3bed288394adf338efb4a2ea6e0fcc97f169024d0fa10cdc92e4044f24f541295d75f2fefd66cc4bac460710e52b7c258934aaa813735e9))) (O4 (BE 4846741 0xb387c04c4da3c4154a4488cc162d57344ef59fdace7dfa8305b3402a10551892cced2300ff11765eb6aa07e5daa2dd90ce3e8b82015082a8e23b01e1bc095a45896b06c7785a73939c49be51d4d8ef0b4e608d00ce8095fe8010ce3b01e1bc03c3b732970) (BE 4445078 0x1f8dc0439da9e079808db60e7fb3792ee4687c01fb9cb976ee88b73f92d116e7f25b917dcca4fc07f6ee0977dcb7752004027e08d82e8a703ba6e13debaccb9b5cf1900e6e4292de20d1fbce86eea40051df113cbcc163f01c11b9363c6295b843fa)))))))) (Qj (Kz (BE 3769496 0x91f033931182da537c1264f5e505992b0e17c37a48f964c227782604ef04f0b96af19c941e008a9ee0073006f9b90941e03c953dc006277826076687704ef04f8bbaa0f5e2beee92f0227d2379277827a4bfbdfc26176d63) (Kz ddH (KA 50 (BE 4043670 0x195f82b159bb098883cec053588c5581ae78b8a5cbf2714b97e70294bac8bb170b85d8b85f139ccae6ca3c42f0037a2c41717b3dcd29ccbb170b81463d8ef07459047d6e4d342f354582a3c1d8768af5d16411c02fce6ca7e3) (BE 4043671 0xcafc158acdd84c441e76029ac462ac0d73c5c52e5f938a5cbf3814a5d645d8b85c2ec5c2f89ce6573651e21780a3c42f0033a2c41717b3dcd29ccbb170b81463d8ef07459047d6e4d342f354582a3c1d8768af5d16411c02fce6ca7e3)))) (Kz (BE 5239957 0x5d835e00481e193f70070ae49b07002f4ea019f201718ba9df249fe6136299a55e9ea010b41a81b0042d06a06f1042d06a06fc017193771971f2ec2100f5017193771930161cd367b002d8a2c31f38375c068ff14f98e83c6f012768df68f36b93e48640768c57e677568b8e5e1) (Kz ddH (BE 3769498 0x234c0e4de76080b16703d5f7ba626649c0777a7e189992701dde9f975688ec06ad11df135688efbbfe4da904b9d60b47fc9b5f2514826398be7df80c6df97e08b8318f082153b0d82bff7c5d7a6a2e0393762f012e758289170631de0de17c0203bde36)))))) (NK (KM (BE 4035735 0x241a05f070a81bb7b2a0b903989425789e274bd669da10ad621a10ad01a10ad61116b736f516b736484f18c9778b5b9b0481ccaa0a9290b8375299a2872175ee273e8f75c03d1bbc26ea533177a767a166aecc941989f41) (KM (BE 3904656 0x26d406fe79b01c9b3780a3646311f27b90202127918d51c25bc4f629014ff3836e9edac3f26801e61ec4fecb02d03771ed18713d8a7177bc9284e699207) (KA 39 ddG (OU (BE 4310167 0x1d2b007a82ce803538bea03d94dd3205c3cdd8d1c8829cf0063d22215064b904018f4884583c754f4b078ea8ea4b708212c18ba98454192e41547d00a010063d238a63d49682414bf85624239191938031e912acf55b704ee9508443dfee3e4) (OU (BE 4842390 0x2c07703454d19c05b8c9df6332964bc96d090a7007e925a7564f6925a7564f027c40f6a73a68429797e7f112b2b021ea4969d593e44c4172146173f7d139e1a9bcbddbea3de752aff4f559b28b20325cac9a3010f713cdec40f6a73a607bd3e6786ad2b2b6701a3c97e678) (Mw (BE 3769496 0x53f0151873053130cc822d592003e1a250aa0f4a48c616b802a83d2911fc2effd3f85df9af69f84f7b4fc212fa2129808e07d8c7bcb6400664f36d0365e50b893d8ab4c3f147a4e2448488b3211c676ac0bb9f84dcb461e4eade104) (Mw ddF (KA 32 (BE 4842390 0x2c07703454d19c05b8c9df6332964bc96d090a7007e925a7564f6925a7564f027c40f6a73a68429797e7ed12b2b021e040f6a73a6a4969d593e44c4172146173f7d139e1a9bcbddbea3de752aff4f559b28b20325cac9a3010f713cdf07bd3e6786ad2b2b6701a3c97e678) (KA 58 (KA 84 (BE 3896471 0x3ee2c4f00014ae0a6c23e0045e531c031a5aef719005c7c05e2b79f56fb19356fb1acd5bec190b66d887d27c3f400fc02400fc0202d3926141ddb21c844823c4412bdcf1356fb01216cda00ad046404a1a59d02586f494) (BE 3908760 0x1431f1ae00004d7802d66fe385d89f819b9a734116ced29d789b239229b2f301e0db8201006442f87143ce441ddca599c77da51753707e4009b9ac297f169024d0fa10cdc92e4044f24f541295d75f2fefd66cc4bac460710eee52c258934aa80ff)) (BE 4580503 0x4997c03261e3381106ab1b28363b55600b6bd34c247e1681fc15d6daa73a137fe497231558c3418aac61b80d86a661380861402777430a013939c7a8458904aef95798f20a1eef08b3340f02afd620f0bfe4b39901623de6d70258e9a3ee5b8e69cbbd464e4dcc380ff)))))))))) (KA 50 (KM (llw 0x2255b063fea53c010d82d0dc35588f0621ffa22d8847246e629338cd9b45a6771dbb11136e407699dc7648eaa1a6e77b4cee3b05301b10a0980d8858260362162da616a1be2f2bb91f5c034a37489926036214a11ebedbbdd301b10a1) (KM (BE 3875988 0xbc50024d4e3600b57063801ce094e40b72ea7a80517fcfa12ce013b0061138ba346c1b3b859f26fa2ea7c83a9f30753e62838971fc54b0ed0b00cf9baac9d4f918967009e20c14229bba9f21) (BE 3773591 0x5028116136a03ec1c7a238c02a06cf52283e4e62e2f9398b8c8eed4ae64776a571e9a963993106badfb74ff9d1dda95e288612d061644ec1e499b51592072bc6aa8e78e6f24cda002b8cc8474d4b1f143c9ca9d10c25a1))) (Kz (llx 0x8956c18ffa94f004360b4370d5623c1887fe88b6211c91b98a4ce3366d1699dc76ec444db90011136e405699dc7648eaa1a6e75b4cee3b0d301b10a0980d8858260362162da616a1be2f2bb91f5c034a37489926036214a11ebedbbdd301b10a1) (Kz (KM (llx 0x8956c18ffa94f004360b4370d5623c1887fe88b6211c91b98a4ce3366d1699dc76ec444db90011136e405699dc7648eaa1a6e77b4cee3b05301b10a0980d8858260362162da616a1be2f2bb91f5c034a37489926036214a11ebedbbdd301b10a1) (KM ddI (BE 3777688 0xdc7017ce6960251471d0dea8108127ed5105c2c5762b858aec7c7c9278f8f924f0f4e601673a7300940a0deb858ecb5329d39804171f249f898ffb020f60f6ec0aa6edc32fab2aa78f3c1cd2cea9bb7000cd099044353bc3b98ffb021))) (BE 4445078 0xa3a183c45117c329d51de139062375010ce8f88c37433ce5fc756e64fe3ab73009e7bbe4a2fe5ed42ea809ee1573a04ba2839d05ec83213420825cdbe787e43d245d7cef5c95e59d06dda7050dd7aada3f21e922de238525d37bb9ff0841909a11)))))) ddJ) (RD (BE 4306066 0x42ca0331cf3f002d87c6760ab935fc4000c4ac212ad07c01a0a7d5aad822558ad8225546504a577956c112a0ad822563bc043d738b4d7ff1f408422d91b019bc4eb900f61b284b0b8e563) (BE 4306067 0x42ca0331cf3f002d87c6760ab935fc4000c4ac212ad07c01a0a7d5aad822558ad822540ad8225526504a577956c112a0ad822563bc043d738b4d7ff1f408422d91b019bc4eb900f61b284b0b8e563)))) (KA 26 (Qj (KA 50 (NK (QD (Lm ddc (Lm ddd (Lm ddL (Lm ddf (Nv ddl (KM ddm (KM ddj (ML (BE 4170903 0x5e34059aa92839867f31145d7be752e5f9c4a5cbf38d10b546fcd10b546fe1477d7a025a9a7484b534e82442ced844740293de216a8dfc43aeaea5c17c2e5c7c26d45a13c9b584a0fc04be29b2d1541845cd727b3a534b534ea121b58f670) ddb)))))))) (Lm ddc (Lm ddd (Lm ddL (Lm ddf (Nv ddh (KM ddm (KM ddj (ML (BE 4170903 0x5e34059aa92839867f31145d7be752e5f9c4a5cbf38d10b546fcd10b546fe1256703025a9a7484b534e8623a0149ef10b546fe21d75752e0be172e3e136a2d09e4dac2507e025f14d968aa0c22e6bd806c09422167604b534ea121b58f670) ddb))))))))) (QD (Nv V6 (KM ddi (KM ddj (ML (BE 3773591 0x902013de8b80c3a3be828b0f338a5d272c06815bd0a5d272c06815bd12b1f9b2cd58fcd9702806ce6ed15e5cf58fcd971f031b8820956afe155316532909948f84a358d48c89ee9b5332c30921de8f82340ade83c196de0) ddb)))) (Lm ddc (Lm ddd (Lm (Kz (BE 4170643 0x9a2c141714b0bfb27dc2fee48f032b3ebd002cbbf1749bafc05b88c091a876d24d188c091a2cf874388e93378fd3b69269846048d1b1e0fa7f22ac0adce05344fd7c0671866df934357bf0) (Kz (BE 4035730 0x4d140a0b8a505fd93ec17f724701959f5c80165df0ba4dd7c05bc46048c8118123059f0e8611d266f1ea46048d308c0918363c1f4fc455815b980a689faf8eda49aa34357be0) dde)) (Lm (KA 46 (BE 3224723 0x3601240204177b0407930241393048355c0af83f661843ed2843ed18a65e9e4838b8107178193438a94132e1389b021766ad242d9e589d6481cd560) (llu 0x3601240204177b0407930241393048355c0b783f66000486080486083f661843ed18a65e9e4838b8107178193438a94132e1389b021766ad242d9e589d6481cd560)) (Nv ddh (Kz (BE 4166805 0x2ac3040c2f5c00ca0526e00d01f64e1852aff2004ea2c21af02f7e05bc65cc00483d36c1c815ca17cb2e600e283d36c0d18123608c091b811812362f23a259f11954d98063c1bf9c918123696a606b90e2027e0) (Kz (BE 4166804 0x2ac3040c2f5c00ca0526e00d01f64e1852aff2004ea2c21af02f7e05bc65cc00c2057285f2cb98038865cc00346048d8230246e046048d8bc8e8967c4655366018f06fe7246048d9420f4db1e0e2027e0) (BE 4580246 0x1391702baf20bc215d8dcf6061ed7fc487df0dbba42bc461c90af118700fe3c51e1a8160eb5f0011f961bb0631d989fc7f4a8f664ffc2611d4dde21615930b813fc8064e67512873f932bac75c06c44ca41a42c2b2616d72d3006fc865e8614d22262f12)))))))))) (KA 58 (NK (KM ddq (KM ddo (ML (BE 3769498 0x153405cf8d6081d18b40daab17c691be5c0d81c821a46f97036072089db22ad66d98def30a01b3b414036710a01b38e402f44f7d98def389399810c2a89478e1bd626c32ab21b0f80b625b0c8a01b38305e438358724d9208b082b49b0390406d777b70) ddp))) (KM ddr (KM (BE 4293781 0xd3e60042e3957803c383e5c0282ef98ea49c7761128def9fc355cbf91aae5fceec59680762cb461407f737dc0dbb915236eda960016eda9785bb6a58b2e54943e2637497c7017f8974395bb6a58f55cbfc20fe2cb7f9) (ML (BE 3900570 0x139e0563983071d1b5a0880cac7109ddcb1c3508ffc213bb96386a11ff899a0fc373618316fc2806ced0500d9c42806ce38ed746fef860c5bf8914e4e4e12c7aca3862527a2e53bbaf9f80a54865e4500d9c173a0c87d7b5f4ec822504d396a11ff80a990e970) ddM)))) (NK ddu (QD (Nv V6 (KM ddi (KM dds (ML (BE 3773592 0x240804f7a2e030e8efa0a2c3cce29749cb01a056f429749cb01a056f44ac7e6cb3563f365c0a01b3802806ce66d15e5cf58fcd971f031b8820956afe155316532909948f84a358d48c89ee9b5332c30921de8f82340ade83c196de0) ddM)))) (KA 46 (Rq (Lm ddN (Lm ddO (Lm ddP (Lm (BE 3224724 0x6c024804082ef6080f2604827260906abc0fd9b20fd9b58048628048618ae4b7e4838b8107178095a78a94132e1389b021766ad223266589d6481cd560) (KM (BE 3486870 0xdb04900b0020bbdf0040793e0048273d8241aafc43edf243edf30121b20121b0c3c9638aedc5f789d641838be0020e2fe10717c54a0997c01389b3885d9ab72838be989d6447355e0) (KM ddv (KA 55 (BE 4707477 0x7e1da0063e92f9500a7e321b7056402dc89a3b642e018839e1042528614acbc6f339f2f1bcce41293daa004a4f6a8c2f4d993c992cc2a778166153be02cc2a778a96ca3116c5ac43fbf7c06c8742e248b30a9de3065e3799f10afccdf939) (BE 4170903 0x5e34059aa92839867f31145d7be752e5f9c4a5cbf38d10b546fdd10b546fd52d4d3a425a9a74107e636c2abfab81ef10b546fe21d75752e035bc8abe025ed899e4dac2507e025f14d96821b17f66bc83a52941a303f04b534ea121b58f670)))))))) ddt) (Rq (Lm ddN (Lm ddO (Lm ddP (Lm (llu 0x6c024804082ef6080f2604827260906abc0fd9b20fd9b48048608048628048618ae4b7e4838b8107178095a78a94132e1389b021766ad223266589d6481cd560) (KM ddw (KM ddv (BE 3765401 0x1fb00fc0fb54addc30749df705a9e970f49df705a9e97773f848029635418e0bbf054490710a6180299f7e0bbf0795e20870290b007c0703e18628b7ba7f31c177e089485803c25aba281ad71f9c03fbf006c745aa2b2862c226235470))))))) ddt)))))) (KA 45 (Kz ddQ (Kz (NK (Lm ddR (Lm (BE 4576147 0x1c1a2056e1677086b6d758453ce6940e78a6c280165e3d108a34a6d606b8383b661080d19566328e0d03e8383b660ce0ed98e0a8b232b39d7357e4e83ff383c5a1c1db31ad6a06a8440d7acfeca7a83510) (Lm ddK (Lm (BE 4170645 0x30fc060e45603c382730f1f071c12bf3994009abfc60e403f016e34836a1846048c034836a18d20da82b662ed89285e99bd230246cd1812374ebb9792722d21125206bc64e7d1181236a12e03c12023846015478) (BE 4440981 0x10e32069e406e142e5156143dff1a0987b9128000b12a3f9212fa02dc0fbe90cc168ed5100fbe90cc662ad16fa1b05fb863abe32e0485ebb620fbe90e377db5b0394c058df013be34e6d0757c65aeffc49c80474db80690))))) (QD (ML (BE 4572311 0x1802a04d033fb072ea8ad839eeee140d0ec5d24002bd2d082ea26deb80fbe90f187df487a40fbe90c007df486205ab93c001f7d219c48a15187a84cd9c00cb57279c08815db638403f530e3392830600dee69b9642d5c9e6504613d5d70c8274e20) ddy) (ML (BE 4441237 0x282f80acac2e40c8861fb063d2deb80c8fce748013327ea7bdb31b1bded98da87bdb31844eea926678b0df308f31ee0cea4eea926343f3e67032f6ecd8ed31248b71191f4ec3405664ea5f221f9f332fbe030b20265281af0) ddy))) ddz)) (Kz ddQ (Kz (NK (Lm ddR (Lm (BE 4576148 0x383440adc2cee10d6daeb08a79cd281cf14d85002cbc7a2114694dac0d707076cc00383b660c80d19566328e0d03e8383b660ce0ed98e0a8b232b39d7357e4e83ff383c5a1c1db31ad6a06a8440d7acfeca7a83510) (Lm ddK (Lm (BE 4170645 0x30fc060e45603c382730f1f071c12bf3994009abfc60e403f016e34836a1846048c046048d98d20da82b662ed89285e99bd230246cd1812374ebb9792722d21125206bc64e7d1181236a12e03c12023846015478) (BE 4440982 0x10e32069e406e142e5156143dff1a0987b9128000b12a3f9212fa02dc0fbe90cc168ed500168ed50c0fbe90cc662ad16fa1b05fb863abe32e0485ebb620fbe90e377db5b0394c058df013be34e6d0757c65aeffc49c80474db80690))))) (QD (ML (BE 4572311 0x1802a04d033fb072ea8ad839eeee140d0ec5d24002bd2d082ea26deb80fbe90f187df487a40fbe90c007df486205ab93c004cd9c01c48a15187a84cd9c00cb57279c08815db638403f530e3392830600dee69b9642d5c9e6504613d5d70c8274e20) ddA) (ML (BE 4441238 0x505f0159585c81910c3f60c7a5bd70191f9ce9002664fd4f7b663637bdb31b50f7b663089dd524c04eea926578b0df308f31ee0cea4eea926343f3e67032f6ecd8ed31248b71191f4ec3405664ea5f221f9f332fbe030b20265281af0) ddA))) ddB)))) (KA 46 (KA 56 (ML (Rq (Nv (OU ddS (OU (BE 4306068 0x18da013c84ddc1e9e08740aac569c474ff124411c36e1746291e8479f84f45c0216e0047ce8a2f1847a5847ca4146291eb16b2df5a42e31cde02e31cde3827b22e18ac2b2e154051930e6701326f0a172e31cde1) (KA 50 (BE 3896215 0x1bec14e863802188d36398b2f84ac7cd60617ac3c04fde7d02bbcfa0511f60982b0f1600de234d24da06f3e81ca3ec13408944e022513c044a2794f7f566e5bada68087032728225139847d827e80a2813044a271) ddT))) (NK (OU (KA 52 (BE 4170901 0xd640120dcad028af4d500427ee7ba8702a6a2a02dc8d63063b6e643063b6e663398e5debeaf9372441410e8c82719043c7d5f26e219a977a03352ef47849562ce2b382bf2a024463da02947a5c46683951299a977a1) (Qj (KA 85 (KA 86 ddU (KA 35 (BE 263811 0x32964c) (KA 54 (KA 87 (BE 3900568 0xd6ae5de361d43c1000891013159782c65e44c3722da13c9cb60e1203e05b3480f816d1203e05b211d193dc44174be522e8c8848cf6515e82940dbfa283cd601ded04730affc696c44cb026d0ed46f274081e6e8b465691a964ba32206a0f3581) Bdn) (BE 4043925 0x4d8c460800058e0027e2c004eaaac89007c569886ed4b2805a448c9c3b7acb8e5558598a19dd8d87acdc630723d55095ae0e1a30c2d70198d71a20e2849ea23121585d9040c08c0b19a1ce784093d446638c43127)))) AzC) BI4)) (OU (BE 4441236 0x2255a0c7fd4a7004360b4361aac478221ffa22d108e48dc8a4ce3365628734caa90a1cd32aa925500e4192a807260fda357f282d33b8eda260362101301b1087b4c2d4378bcaee47d601a51ba44c0fc7e9aa6e980d8841) (Qj (Kz (KA 35 (BE 4174742 0x370604026f4c5dd3c63a81ef3cf00eff94538cbf28a71a5a1cc6d41b7038d722a68a2001fa82584b02784915f302c9ffbe725b77b00fc1ddf4b0ab0cde10b5ab8c8b00f7f83efc726f923237a978f5f91cdaa7e9d3a855866f1) (KA 32 (BE 3904663 0x1086023f1d186059f5e404d20f800c071ea416ac78c4ebcf6f2f989139373aa1e4221dd5bc465ea70796820380416ac61a27969fc0c1a5b8f0f665240092ecaa93105ab182e7aeee39d7a667c489d9d9749936579ab8889e7) (BE 263556 0x178001e))) (Kz ddC (KA 50 (BE 4035478 0x1ba30994bdf8043f4c5f1b8dc37010ce8fb08bf546735b60132adb009807f1ea2510404ff5403794e70d5f83d44a20a329a39939f20410fd86e072df6b2ba54dd5e4f0591d381c548d36872df6a7ea2517009e4e7c811) (KM (KA 32 ddD (BE 263556 0x178011c)) (KM (KA 32 ddD (BE 398725 0x11700221eb)) (KA 34 (KA 39 BA8 (Mw (BE 3773337 0x15d800be8cc57545fe00fc8f95a7e40be26e405f1373aac08b9d56045c033cb63cf4424afa8841fea328456e789f110cc25b1e7be4015f5c2636f9fd0b9f15f1354e0686a20f1c08e7433e0a74d921db95eb0d15502b823e65bbc9ef3dc807f) (Mw ddF (KA 58 (KA 84 Bpn (BE 3908760 0x1431f1ae00004d7802d66fe385d89f819b9a734116ced29d789b2393f06dc1008032217c38a1e7220eee52cce3bed28ba9b83f0a9b2f322009b9ac297f169024d0fa10e2a2a7e044f24f541295d75f2fefd66cc4bac460710eee52c258934aa80ff)) (O4 (BE 4043927 0xc8f08dc687728070ab8003200ee09db32eff007edf2a753247b3e68cefdfc094aafa7e22bf2879cdf984138d10b24612eaac41f1233bf7e08afca1fe22e334d8343e25c058aa481806b781e6c09783146969e68fdf5e88e38c73f45fa67) (O4 (BE 4445077 0x313140b2d55961978153960a35842939b306f401fc17e639c6de60a2f7712f476b5010e4f330922c2eadc23ee8b0e3dd6631bed5661e60a2f779194541204963d7d7e34cceb85f5e149ce87d6999d70bf23f6aeb186515048082e371538) (BE 4715670 0x3441e014b0c54e02ef55cc660aef53fe1d03b1a9e00d68587e73db57930735177ddc870508af91e118cb1429fe4a7c8715719b5ab54a41c5664cf32492c2284135116fe021a35e3c690698d408671522e92c41928ddce0f54dad5aa47f273c92e46b34330e2))))))) (KA 54 (O4 (KA 52 (Mw (BE 3773589 0x1918028a69214284d19009fe9222c9fc2809a7dda72cf0788f0c5c1e296268e8f0c5c1e565a7678426b960701d9c888d38697e2135cb00e36b5580b3c1e32abc0754137e52931a4bfeeac94973e7) (Mw ddF (BE 4301720 0x252b1961aedd8a6449b12e2b9df387ea024c01f9e0e1e8dd9e0e1e8de22dda4e3c972cba870401f1493ede70448c0dc4f81c1c3e1f21d4ee6370d234a7cf24fb79c08721bf67419e0e0e220cc4a4f0b2ab43a71066f0c7753a29f76fa91def95701bdbeb20b1))) (Mw (BE 3228824 0x2f086b59832b18ce61016f81b51c398da8e1d97794ca207cff129f801161e63d04898fe2e2496081f3ff8820dc06f2ed0139b9e1557470130029c0e8ff2e04bb8e1cf383783561b9082a42fa145861) (Mw ddF BVb))) (O4 Bpo (BE 4576409 0x5f5b809a2de8e0554b6cf8a318aed63063e6d6848f12f34789d6924e4475a4939198689248721243d02010b618ce3909039f53f9c710e1a04a943e52246d2e63bec17445545c0c710e1a7895287ca48186892484165a98ccb9384fd49c10fa87693c3b40406e4ba22aa29d37f309e7))) (O4 (Mw (KA 39 (BE 4576408 0xc17b010610774210e465ffd41abd32a11c58936de022b7a6f3d9b45114766d14456087c2b0db12546b5b102b5ac31b9092515d9f287c2b0dbe24a8d6b608b440665100b368a22e35bde54705a386ee401a06ce30c658100c13711ae1fd41a06ce278f08eaf96b7bca8e1) (BE 3769496 0x263003aef98667723ce2dfc3ff8b1bf9f1d8dfcf9194ea5c81523482c026ba208d1779c516a5dc5cecf5e258b4dcf89546eb044472c8a132141e1351f7b05b61ff82f67e3c02113f6051a4670486e56bd606920cf4fa1ee7)) (Mw ddF (BE 3892121 0x2738815851af94edc91329e0c846851b805e02a91780aa67fd6b85b3feb5c2e53785200fc3bc57032b602a113dfe01b03b5d1bf21f4ebd6874ef1ddcad80a821fcf97aa116fe96c308fa58623edd92154adfa578e8aba513ebd86701bf911561))) (O4 Bpo (BE 4576152 0x7ce1818da576c1c05a6be5b8b3831308763798967f52cc700089897007e7a17e7b8d02b7aec0152a057a1a179c220be4f6bb3ba00fc2c1ffcfa91dfb22412d0458d3bc1d3848d9c2a328683723bf644840ec79f5921c127788dbaea62497e2f55c0e669e344be0e9c246c807f)))))))))) (Kz (BE 4039828 0x521c0519469803c33b3064800264061a24c49173cb813cf61f58f86b8bf21f0d717e92f078b057243a515dd5e3a17c35c5d480b8eb3c4ebcb70010cb0b837e17fe2c1bb84805c4a79c677debcbb0e7) (Kz ddC (BE 398471 0x42bc9f0a083)))))) (Qj (Kz (KA 57 (BE 3761299 0x2718217cd3002dd1b7c01858c7e13bc139000f7f0853678fe7c912f279225e7549f5c96a5761c67351fe41527d7f2b52bb119f6579f108f256380b20d9ff182314094f1f63) (llx 0x44ab60c7fd4a78021b05a1b86ab11e0c43ff445b108e48dcc526719b368b4cee3b772226dc80a4aa01ca169d69371c7550d373afe3f4d506980d88504c06c42c1301b10b16d30b50df1795dc8fae01a51ba44c9301b10a947afb6e8d301b10a1)) (Kz (KM (KA 52 (llx 0x112ad831ff529e0086c1686e1aac478310ffd116c423923731499c66cd628734caac850e6995598b4cee3b722226dc80a4aa01ca169d69371c7ed1abf9bfe3f4d502980d8850260362147b4c2d437c5e57723eb806946e913c47afb6e8d301b10a1) (BE 3761300 0x138c10be698016e8dbe00c2c63f09de09c8007bf8429b3c7f3e489797c912f1f9225e2549f5c96a5761c67351fe41527d7f4b52bb0d9f6579f108f256380b20d9ff182314094f1f63)) (KM (KA 57 (BE 3499154 0x138010be6805ba36c0c2c63809de0920007be1a6cf1d27922590f244b38a93eac19cd47e5527d788549f5467d95e718f256002c8367e2d4aec2853c7c3) ddI) (BE 3368087 0x49c08200d815ada74425556026f5dc1505258aa0a4b1b95c1e3780e4440aac098bedb861ba597645f6dc7917db701e5707c26035c80c06b91cb9441e3182fd7862f2ea82346d9d5e60090980d721))) (OS (BE 3769238 0x4fc04055c1857d587b04d3d80901b14dd64a48d964a48d94d866a090fd2e6ccd866a00b73c5526bd2a9c275c27b862e8b7c0c12b4df0ed9824cfc4b5be060213619a9af5ed600fdb43b0ea99555c9491b1) (OS (RD (BE 3494808 0x10f015fa385f5dac00dc4e16b6df010f41f9301ce3ca507e4d83911628a45e20e445803f14ae4ae9c88be45d71b31ce3c834403c175c6e5e85d5bc0a9f07f36562700e4458975c6d6622beb882843) (BE 3232921 0x5d8144a9608cfaba28242e19ef878a7be1e39d257849d25619d257a5689ca15a272892fd9474715cfae5d1fc65cc9701269a7c0d0ec5e584f83f195eb5381c8a99c438c340d0ec5a038c342993a4841c6d61)) (OS (KA 39 (BE 4977561 0x79ddb04c8e52cc1b4a18e606ea7792aa0426c882120c546233c834c34940e81a61a4a07618ee0fb3f963b83ece218ee0fb3f809e096e345abc63b83ece8103621196a170a225a7d12dc68b57e8411d4ed0960cf3d2c7581afeb4a0ac116709467eaf3ec75e7f01ac3c1aa7c116709467c047ca0e4c868101194bdd9) (BE 5108633 0x1a1c020e0b853ac00e3e1f7d5804ac63f88e3f86d87ab08ea452faf299f35764933e6aec982eba2f76f2bae8bdd84175d17bb7809fa5e6353481acc6d10ab60a1d347c31d6f24277d3f4cbd06cd31af0f40787e83ebdb8e4802600ac86ab80e03f96ab263aa9391eac5e03aa43e503c086f073bba037a985c4231)) (BE 4711577 0x26a2d0231794ea0b1a8232c1c2924fb8064eb6a9201782bda11eae1700713cf3dcc4479e7b988c4ac95f8fc6564afc7089592bf1fc9cb8c650c1d37bb94f20e5c6328f20d0905b3b3054d745403c512bede05bed257ae58bf52b43e426f255c6632b257e3806546516ce0e5c6328202a6ba2a1)))))) (KM (BE 4445334 0x72ef812b1e596073be28d8280e93665046187186ff6a096025d01a5ae9a387662a68e1d9907af457c4455878984b12606e7210cb565c84d36c54f471a1fa5842a5fa5600a97e958f5aaa479f1479171fdc045cab167c1ebd15f0c2a5fa561) (KM (RD (KA 45 (BE 4039830 0x2259036309220b092d4c081e88794220cb75d016e4620bb1efc557bf71903626db19405b9010d89b6d0526d069e4a9d3af0153a75e3b70c2b3e2f1eadbec076e69f1b3626dbe1d3c75a401a956e905a48d20953a75e1) (BE 4039831 0x112c81b18491058496a6040f443ca11065bae80b723105d8f7e2abdfb8c81b136d8ca02dc8086c4db600d89b6ce526d069e4a9d3af0153a75e3b70c2b3e2f1eadbec076e69f1b3626dbe1d3c75a401a956e905a48d20953a75e1)) (BE 3769493 0x12c6074400b048919781931afc51861c641514bb007ee03af9c3ab45ce1d5a839e4c011cf260166a424c254bda03713fe79e880422a800211547acaf13f180c1c9f80a980fcd873c981f20108aa1)) (BE 3769494 0x371c17ce69609451c740dea810c049fb54605c2c57722e162bb99c7c927cd2341baa5fae934be9cc0228a0deb850e21b12ee3e493f1c7fd81009741254feacaa9e3cf0734b1e9cc02133426412382edcf8ffb021)))))) (KA 52 (KM (BE 3900565 0x100001fa6700243c7b82a9828c0d0856a403b43b143b63dac4eb0c73213ac31ccc5123a975a247524c89d489e891d482272e2201397111ec628a4e3ce07800201f05462b05405d37abca272e221) (KM (BE 3904658 0x26d406fe79b01c9b3780a3646311f27b90202127918d51c257c4f6291713d8a47c4f62900fff3836e9edac3f26801e61ec4fecb02d03771ed18713d8a7177bc9284e699207) (OU (BE 4445334 0x544180912f83e18faacc19042ca26600040c938a6e20cee7fb721118866f473202f9305a9c87f6f925f32f9305a9d6f9305a8e2020046b484a3eceef119bd1cc80cde8e662129f7133c3f6f5d53f12d984869e5398afde149195b58a1f6b9504) (OU (BE 3634325 0xa3808d4f2406d7b26814bc0bf0db821e02246f6b22246f6b32a774133362314f2babd3a40506f4e32328fb42bcfc2b254ee827194b4660e2e1063ba2b1df1abb94f544e2c9e4334bb8d794b4661) (Qj (KA 34 (Mw (BE 4039831 0x8e58079d6570bb99f5640ebd1ec70699639f5ba5131941c74f721aca559e65071d3dd6838e9e08db6fd47020649c2593f85886db7ea08f0ef35b0fb537dc2593f8580b27f0b1092c66470d9bdc46e24bb5115eda501df12e94d084) (Mw ddF (KA 39 BA8 (KA 58 (KA 45 BPg (KA 84 Bpn (BE 4039576 0x3f3a256c0001ec6036e377003f10b1880b70dec3007e6fb2ba058b683f0104211bdfe89b9a737ba3e16b0363575cadac44390ba3875f301761c9007b9b02fa2d6986b91c323dc3a6080c8a925d1b2102895437c72327c0f820cb2c2e4e3466a36007f))) (KA 45 BPg (KA 32 (BE 4838551 0x580ee068a9a3380b7193be66652c978ada1214e7492d3ab279a4969d593fa1ee279a4103da9ce990852f2fcfcd12b2b021e0229a3616f2925a7564f889882e428c173f7d139e0d4de5eedf28f79d4abf9c3dc4f3427aacd945900c972b268c8f7a7ccf0c80b4acad9e034792fccf0) (BE 4580248 0x1265f01930f19c1106ab1b506c76aac02daf4d3123f0b40fe15d6daa7007e84dff925de2ab186e06c353309e886140277a861402702185009cb9c7a845928f71f5272c55630d88f20a1eef1166681e0abf5883c4261d0b53c0dc29e45f0813334196e39a72efb0ed6dc3807f))))))) (KA 32 (BE 3363992 0x99820e9460670a7a05a65270cf4598082bbbf220aeefccad63cf3325706c9bf84abbe1261cccf29310b7d984a1e55f0be1260943cc5f1981fb839b13a3b41e27c674bf2f1b294c0416fb2048e65b2328861) (O4 (BE 4174744 0x8fb091f0375005356baa1351a184b257527c0ca1ba7007e71d114b2ce3a2296715b70a5007fc3be9e4890d3d8666caf0d31e1df4f226a0397623877d3c9070b6891fb076160ab252a7a1f699255d4bf0ea05d45e21f256adb852cc44fbd0a8c940911) (O4 (BE 5108887 0xbb7fb0517e0e01002b86a15bf2b2dd2cb6320803c122038d2515dee870419962cd0e08332c5f483f05561094b198231411b954733e920fc155850e08332c5c4f13620d813979c8e098391bd4f9c72774413954e720fc155827237a9f38c008cf3ca629c6fca97f41e26c41b0101958659f0) (BE 4977560 0x33916824deea410bd51a1de49a25cf5cc990f31988ff103ab8629dfdcc8803f324fbf10bd1cea1f9f045cf60f5fd09bfd0f29ec239215adfb1c90ad6c42230b1bd3487645213ce0bac9ec72c8f83d31a2602230b1bd381b09dbbff857f4b74a7dcbd72b623e0c96d9b3a02eb27b1ca0379e1fc3791))))) (BE 3769495 0x6e382f9cd2c128a38e81bd50218093f6a8c0b858aee45c2c577338f924f9a4683754bf5d26862837ae7e4c50c3a1c43625dc7c927e38ffb02012e824a9fd59553c79e0e6963c98a1826684c81141bd786889e3cf8ffb021)))))) (Nv (OU ddS (OU (BE 4306068 0xc6d009e426ee0f4f043a05562b4e23a7f892208e1b70ba3148f423cfc27a2e010b7033a28bc601fe3d2c23e52d1d7a5a16b2df5a42e31cde02e31cde3827b22e18ac2b2e154051930e67016c97c6972e31cde1) (Qj (Kz (BE 4170901 0x3bce028468241320651810202b70342dc26400f33742802513a602a88d088f2562380aa234617dce39ca084a23894c2c51905e2731b8941094403a05d50623c958808f25631d8df11a390a014d1bf384100e3) (Kz ddC (KA 50 (BE 3089303 0x1b0112ac25f0f00187c26877010faeb7aebade7aeb789d94ea4ba9003f0e71bf84ba9003bbe632a781d0fe0832f9658e2f811220731115812ea424197805f7d12c4654f1) ddT))) (Kz (BE 4441237 0x31b4413c84dde0f4f043b02ab15a788e9fe24c411c36e2ba3148f511e7e13d8b8042dc46745178e71acb7d638f4b08f965a3af4b621acb7d619718e6f80b8c737c704f645c38ac2b2e156028c98733c0405a7436e5c639be1) (Kz ddC (BE 3900565 0x8cb0205a5d81b8357c1c3223e0444767010f0b140efc82162edf2136cca7d242ab2cd8dccec7e5e93f10b140efe420f07fb980bd378005e9bc76c3b28f88a36a96e159c2fe0c6e67648660973ea02f4de1)))))) (OU (Qj (KA 85 (KA 86 ddU (KA 35 (BE 263811 0x32964c) (KA 54 (KA 87 (BE 3900567 0x35ab9778d8750f0400224404c565e0b1979130dc8b684f272d838480f816cd203e05b4480f816c847464f762e8c8838cf6515e82940dbfa283cd601ded04730affc696c44cb026d0ed46f274081e6e8b465691a964ba32206a0f3581) Bdn) (BE 3904663 0x1363118200058e009f8b001eaaac8901f15a626ed4b28169123273b7acb8c95561672219dd8dc4c64206d1323d550d46b83869124f511a093d446173e609cc4ae3441d524f5118493d4460c0d8c883f98e37b1268739e6e649a827)))) AzC) BI4) (OU (BE 4711572 0x35d1605404776400802ba02b06bad7bb4456f9197882d70b8f10d1d7a5a892a8072c5319511108256e51f74e4aa01cb00ff1f57454c94d099673486f9dbd500df3b7aa1c9ecdd7f78afcc515ae809e140674c0779c9dfab9be76f541) (Qj (Kz (KA 35 (BE 4174742 0x370604026f4c5dd3c63a81ef3cf00eff94538cbf28a71a5a1cc6d4102c9ffb392dbbd801fa82584b02784915f302c9ffbe725b77b00fc1ddf4b0ab0cde10b5ab8c8b00f7f83efc726f923237a978f5f91cdaa7e9d3a855866f1) (KA 32 (BE 3904663 0x1086023f1d186059f5e404d20f800c071ea416ac78c4ebcf6f2f989139373aa1e4144f2d3c7d99490796820380416ac61a27969fc0c1a5b8f0f665240092ecaa93105ab182e7aeee39d7a667c489d9d9749936579ab8889e7) (BE 263556 0x178001e))) (Kz ddC (OS (BE 4039576 0x27e3080ab83c2beac3f609a7b0c480d8a6fac9491bcb25246f29b0cd4c487e973799b0cd4c03b9ebdac000fcf1549afc3d7b5800aa709d7c27b862ee2df03072b4df0ede60933f1393d7b58056f8183213619a9eff6d0ef0ea9955d725246f1) (OS (KA 32 ddD (RD (BE 3630231 0x3ee01095bc1589a5800e6f7057889e021f118a980a63a924462a684bbff84611969c4e3025d08921501589d631b4a440c350780e67a7007222e1e95922f016da96f147237c06119684733d35ca2d483) (KM (BE 263556 0x178011c) (KM (BE 398726 0x10b700221eb) (KA 58 (KA 84 (BE 3634324 0xdf7c7a000070c03db10c05ced980cafea0406da0e213627210359d74749f5944fc8c7e1b296e83b296e853f231e11900a871f8483d41900a89fffc74312ca4a9315823c8c642f4e4) (BE 4039830 0x47f77b38000239601b2dc9c2997bbd9052cbcb1d47464e717b2a40e2487c1e88b7b3cab88b1d274f32758eb2eb6f6795040477723a5835ce4011ddc84203c62bc490f83d0243e0f63d3493b5e247c4b85c6e3469d61a88e304)) (O4 (KA 39 (BE 4973718 0x1cf31c12542e7b03e97caaf2b2a26412030ae568822a7586e198021560c056e5e70f3d5c8851e53512a21dee8f22b81020992cc2a39b883aa0ba2ede7ba40ef747915c8d896b7521445dbcf7440b83bb7418851e53512a028f29a8959dad00b286668bb79eeb00e009d8e14) (BE 4031384 0x323c771a1dd41c2ae00c803b84ed9977f83f6f95007ea648f67cc677ef929923d9fa119dfbfe5bd23015bd23011bf308272288592353312431f6a1f12e1c0b90ad4f82ced11341676889b02885923569e68fdfa288592358b7a460f60fd17e9c03f)) (O4 (BE 4437142 0x5f2f8323e2ff803006f9a362386036211cedfe76b17c01ad1ac5f006b56ead20c0df302dd508a44c140548f159a5ad3302dd5009e0ec30b1dd5a4181c58f543e00aa8964ff3d01d1ccdcf302dd5203e637a19008b15d72d58f543e00e5609c730) (BE 4043927 0xb07002f864f00a9c7b30096f98b08df0e473088cff70108ad671108ad671af85d6871f5c16be16fbad68e50af297c7bd508ece90df7e84b6a4b26e4169b5715fb6d4d38a16474b0c7d43acf0bc197fe2486fbf42268664abb2f88262)))))))) (OS (KM (KA 42 BXl (BE 3630231 0x84c088d5181bdbd7004f23d7b89906dfc1ac6ce119686c297a6d88591731cadaee5ca0fbc27e8870465a1b28c3967b91941f7f89fa21c00065dc3dfd7108cb4371cf3857f8872123b804ab27fd42d78e7)) (KM (KA 42 BXl (BE 3765399 0x636028efa603e049a008de56db8a934e6e2656bd84b67e006656bd9b4e8459cb67e0046ac66944b3e93e85b3f0006a7c4c3c80b4c567cf04162a1fc514e154701822c615687b8258a87e7a7795a512ede41)) (O4 (KA 53 (Mw (BE 4445335 0xa73e00ecf0d585cca456e40180bbd80077a4ae1138005c5e15d87d1e12ee49bc857724de6206674318c5b29bde75a36f66784f1862d47f68dd8d8946deccff13c618b5045a1c9c3d099c81b3897724de62b7861ae822f075e4bdeee690594bb926f21) (Mw ddF (KA 34 (BE 3904408 0xcae26b297360dfff789cff203e0e2b49e00fd5a7596732ed62b1569d659e9008ed2e11c6a2eb12743810e30f9117e6325f04cc1c3f22f2925b884c0c2fc87187c8454340910108dff1e1de1783dab380e2d2595ef5ac55b67d5a4b2bdc07f) BVb))) (KA 34 (Mw (BE 3363992 0x3580398961cf41b9c67f23f8a747784bff861a7477986bcecf5cee2385427d02df16d9051ac1f137433819dc47f1509f4046cbdb90d0167841d14607e8e780ba68e1c3737830c53bf5174d19c4fc66f7) (Mw ddF (BE 3896216 0xcae3aca5cd8dfff789cff203e38ad27803f569d659c84bb58ae55a75967a4023b4b82483831e8449d0e24e30f9117e6325f04cc1c3f22f2925b884c0c2fc9c61f21150d0244108dff10e1de17c3dab380e2d2595ef5ac55b67d5a4b2bdc07f))) (Mw (BE 4449432 0x125fe00cf9b1bc2d9adccb9407c229f09179629ef09ff271984a02d7c10a89ba57a2013e122464f41523bac7bf69961355efe30fba2cfba840904673047bf6997e26abdfc6049e695d390873e447c4a26e95e8a890587907b0ac0466a024119c9f4cb6b33292e5229a1) (Mw ddF BVb)))) (O4 (BE 4436887 0x909f099b43fe01244522de1ab81c6015d429e21936a14f10c9eb668f6600fe74382a10f9b541f306d5e7eff93a1c15007a5f02f334e04b0fb94b57a040e3340c498a26bfec9d4e927698ee74382a0a89affb2782f8420e500e779f19d4b57a04056c331c58) (BE 4973718 0x8a35f0548deb6007dea756cd369d21504a8036d80b002546803add1e299eecd10a18d741340272227fef061ab993f3486884c60ff3368d7f373dca09a82e12c3e0c74772504d417083178274db10443452e44200f0490d13de2750036d81609eea779130762208c8124e49bef1))))) (BE 5112726 0x115c66801a4242eea01097cdf8990148dc4cb3002cb0249791cc10da0ba0239394088da521b732956ac9394088da5c1f7c83242400a08d249301dc6907c4213d14ba9e4322c0abeb6c91041420ac2fa14fdff07d8ac6bc6a8a7f036e652ad5830d8c8655d806fd2d04100cd05d355340abeb6c911)))))) (Kz (BE 4846741 0x6ba2d054047765004015d015c1aeb5eed88adf232f882d70b8f8868ebd2da24aa01cb8a632a22288256e51f76725500e5ce684cb398e3eae8a9935342659cc337cedeaa037cedeaa393d9bafef8afcc515aec04f0a033a7010dd910b3737cedeaa1) (Kz ddC (BE 3634326 0x69a056047e05d265206a11ce97c135227c13524b489a62bbb5be21703f673b489a600e714a68357c8710f84e751ab34d332287e602287e6388c4c9f15cfb1eb0404e5a08357c891476be352287e61))))))))) ddJ) (ML (BE 4711573 0x6349009792ebe81f133eb4002e1976512dadea32110e848ec0033cf69882187cb33b5525e3c36aa4bc785aa92f1e809f911ab230cd35525e3c0d54978f451ba7d9b7629a6a2ea42027a36647a4d54978f0f5525e3d084c8332308967ea2fc7) ddJ)) (KA 45 (Qj (Kz (RD (KA 43 BGT (Rq (BE 4711574 0x2e1b3041872d660e20f19fc063c36af8802d3e0f08c60ef5e00146547da8416f39a0c0bf5ab188edd18e0302fd6ac035a33ac8098288ba035a33ace61f83b7c0f59845736868416f3982105bce71cad28094f89e66c376b80bbc95e1fe1db42e185) (BE 4711573 0x5c3660830e5acc1c41e33f80c786d5f1005a7c1e118c1debc0028ca8fb5082de7341817eb563420b79cc235a33ac8158e7e66035a33ace61f83b7c0f59845736868416f3982105bce71cad28094f89e66c376b80bbc95e1fe1db42e185))) (KA 43 BGT (Rq (BE 4711574 0x2e1b3041872d660e20f19fc063c36af8802d3e0f08c60ef5e00146547da8416f39a0c0bf5ab188edd18e0420b79cc035a33ac8098288ba035a33ace61f83b7c0f59845736868416f3982105bce71cad28094f89e66c376b80bbc95e1fe1db42e185) (BE 4711574 0x2e1b3041872d660e20f19fc063c36af8802d3e0f08c60ef5e00146547da8416f39a0c0bf5ab1a105bce60420b79cc035a33ac8158e7e66035a33ace61f83b7c0f59845736868416f3982105bce71cad28094f89e66c376b80bbc95e1fe1db42e185)))) (Kz (RD A6l (KM (KA 43 (BE 4572307 0x7106c00b296aebc024c7a03f8358132b89957801c01e0f186108c544300e2200380df973c1308372b2000173c130e627991100efb959000413fe5870cae863faf160099604e0306fc009f268d8058627fcb0e1) (Rq (BE 4711574 0x2e1b3041872d660e20f19fc063c36af8802d3e0f08c60ef5e00146547da8416f39a0c0bf5ab188edd18e0420b79cc035a33ac8098288ba035a33ace61f83b7c0f79845736828416f3982105bce71cad28094f89e66c376b80bbc95e1fe1db42e185) (BE 4711574 0x2e1b3041872d660e20f19fc063c36af8802d3e0f08c60ef5e00146547da8416f39a0c0bf5ab1a105bce60420b79cc035a33ac8158e7e66035a33ace61f83b7c0f79845736828416f3982105bce71cad28094f89e66c376b80bbc95e1fe1db42e185))) BVc)) ddz)) (Kz (RD (KA 43 AYe (Rq Bpp (BE 4576404 0xb86c820c396b20e20f19f80c786d5e200b4f838463077ae00146547b5082de728302fd6a8d082de7221ad19d601ad19d6661f83b7c0eab9ba2e61a105bce41082de731cad28094f13ccd86ed602ef25787e3b685c329))) (KA 43 AYe (Rq Bpp (llw 0x29413079edf93c01755339bc3f8b7cbe21d950318846539d624a459c3a9301b10a872226ef8d301b10a04c06c4285a320c2c00d190616ec6298b3c9d6d33bd3834c06c428260362163fcd73d71e30cf82e03c0786d49f7c062821e979)))) (Kz (RD A6l (KM (KA 43 (BE 4563860 0x18f37004f89cc0e0208e5247836d1e5c808f139e7a1b8a20c00777c6ab81cf9318fc00156facb7c461da521e93a607639318fc09e0f18644e981d8c0dfb8a2f2ab686543c0ac0e3fef8783c61984927b4df00fd8da8ff1) (Rq (BE 4977814 0x209f1a005e685f5ac026940851f0041081207c859b486784986eab3803a939db88d64ba57aa71fffdca271fffdc9271fffdc85d373682001d373682762a08d7889dc1addcd8f119c7fff72004e3fffb9cf3971b088f15f4c97124c073b25397f81800426a39c7fff725) (llw 0x29413079edf93c01755339bc3f8b7cbe21d950318846539d624a459c3a9301b10a872226ef8d301b10a04c06c4285a320c2c00d190616ec6298b3c9ded33bd3814c06c428260362163fcd73d71e30cf82e03c0786d49f7c062821e979))) BVc)) ddz))) (RD (Kz (KA 43 (BE 4441237 0x85948331cf3f4016c3e33b82ae4d7f88001895c212ad07e00d053eb69988b1530cc458a868ebec026304757bad4cc458a866622c540ad822570475f6018af010f5cf169affe3ec0860f0f6f2475f601285f406196b6171cae3) (KA 57 (KA 54 (BE 4035732 0x1658024a02401aa7453062a875c0cea2c12003278c21441dfbe654985e105576d8a54985e2bd91c598d2ef7ca1d238aeea0aaedb182abb6c0155db71f977bdd71082dcd22034a3f8be381c7589) (llx 0x4d1de0ef07695803014f58f8577b81dc462b13531075002ed736fa86f09a3af4b4536fa86f13cfe980cc68ebd2d00f3fa6004cf4b2e73191c287cf552f53570d1b3609207b436bb8f57cd05078c07d15ee7022a856def01940273fdc495e6361)) (BE 4846740 0xb02a80809d18a60cc93a4c8072518ee420629537e10603acd0007a8e0ce21e667d7aa2fc343162bf0d0c5ea2fc34316727a3256811b55c698baafc34317197e1a18b02fc343171c4b88cd11c510644c942023a4f729d8affe2c089))) (Kz (KA 56 (BE 3761301 0x1a98131e6f00215a03c25e9ef0534ebe401514c38abc7a75572308c07163d55c8d09acaa046038b408667e5d46038b18c07160301c5c73433ccf15f738c0225264f805e198baa86bac3) (BE 4433043 0x3883400b296aeb80498f407e1ac09958b2af00300f078c21118a8840711001808782e78261f2b9e0980173c130413cc88806b09d9fa189ff2c30cae863fae2c0132c0980c1bf002701b959001b93fe5861)) (KA 50 (OS (BE 4043924 0xea4c0c2955cc126c2cecc0b7b18424cd7615ca0a7ae28a0a7ae2909182aaed16922ec6ac4c5bdf5353a1cae849cc8b2c02166b68bd37870b8e4760d570fab48e62042cd6c6878ad5a4226b9401829eb8a1) (OS (BE 3220629 0x7006199000a531f1bd504d1ce3864f37149e6e5494954c8ab09252550ac6b5d7db4b1a4a4a0f597c18c138a552aae20c2141014adb7931826561df0a0aac8b3) (OS (BE 4846741 0x7436a012a4967209436491e18c1c5b5e403df05261092ad6293d161640f35000939ee12c2c81e750afc48e83d6657cb558c8d8dc7e83809845383234cdc18b4750e6c3e0262c1cceb32c2c81e6064699b8250221cb325467bb87014f8ff3e21) (BE 5239958 0x32d8f207899ab7e004406ee17b1040eae5c5340c66d9b01055a1bd37f253f46748253f46748401e54dfc7da46d30804201e54dfc7da1339e0626f504737aae6f3b26a0104005845a4931003f3f69add2b8ce73c80b0129e70cf7f301e54dfc7d002eca24badb031c520e05101065e684f1)))) (OS (BE 4445333 0x109de02263ef8010d9b94812468eb7100b3fafc112890300c9303799a24c0de6693159d326a199c84db46487de7f511175330d3159d326126059c1064ab4713f11358d6a741278330e6cce426f8e60f926000c6917311c84e0a01) (OS (BE 4301719 0x355604960e20011f5f93673d6518402bd1f84b1541315273488949cd225898b1a402ba224e9251316348057142b2153da29f0e8d15051f0daae55c05f0f9b04449d24672a0322e84d97d25e82f87cd308893a4f98a239a5635490a3) (OS (BE 4711576 0x74ecc025946af8253d6deb0c670906e403e6d2dc2128c0c15e400b12518801624a32166a1ff2a003961e84b2de3bc0000e587a48b0d8336facdb3276632387d7541c43ad5d8327689e3169858ea3780996c86d39964d6efc064ed13c520072c3d051879ef90a85a54e61) (BE 5239960 0x3da0520922fa29a0050380aa9f104e373ffbb41363fef8106e23bf6ff25d9d832c25d9d832c4026a354bada46d30804202236243a7046d308049174d3b42ef505415e9ef33eb49d4e2006ba54c58d0045f75fe49046d308041e051df1ee30160abe9edf302236243a700364d5a4fbb030a4c18411018fba60171))))))) (KA 56 (BE 3761301 0x1a98131e6f00215a03c25e9ef0534ebe401514c38abc7a75572308c07163d55c8d0cae700135954488667e5e46038b0180e2e39a19e678afb9c601129327b6038be10460b5ba9c64943) (BE 4174994 0x517e0402290606963b97017ee173115ce46b001ae71d081d8f0300629fc5010f827ca8e8104f9500104f950939576ee3eda04e03718939a1410219a3d336827ca8e1fb369ac11e3517e7)))))))))) h (by decide+kernel)
theorem FHb {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (g60:0≤4*zk-zl-5*zs+za+zd+2*zo-za%2+16*zi-3*zb+zP-zR+2*(zv+2*KQ))
 (g61:0≤4*zk-zl-5*zs+za+zd+2*zo-za%2+16*zi-4*zb+zP-zR+2*(zv+2*KQ))
 (g65:0≤74*zk-8*zl-92*zs+24*za+38*zd+6*zo-24*(za%2)+265*zi-56*zb+50*KQ-3*zR+25*zv)
 (g62:0≤83*zk-15*zl-93*zs+22*za+27*zd+13*zo-22*(za%2)+299*zi-48*zb+48*KQ+5*zP-8*zR+zT+24*zv)
 (g64:0≤17*zk-3*zl-19*zs+4*za+7*zd+1*zo-4*(za%2)+60*zi-8*zb+8*KQ+1*zP-1*zR+4*zv)
 (g66:0≤161*zk-26*zl-188*zs+42*za+86*zd-42*(za%2)+568*zi-68*zb+68*KQ+18*zP-6*zR+34*zv)
 (g68:0≤21*zk-4*zl-24*zs+4*za+11*zd-4*(za%2)+74*zi-8*zb+8*KQ+3*zP-2*zR+4*zv)
 (g70:0≤38*zk-6*zl-44*zs+10*za+22*zd-4*zo-10*(za%2)+131*zi-15*zb+8*KQ+6*zP-1*zR+4*zv)
 (g71:0≤67*zk-11*zl-77*zs+18*za+38*zd-8*zo-18*(za%2)+234*zi-54*zb+10*KQ+12*zP-1*zR+58*zH+5*zv)
 (C7X:0≤zk-5*zs+12*zd-zo+6*zi+4*KQ+5*zP-zR+2*zH+2*zv)
 (root:(zR-zT)%32=0) (sg:Ki%2=0) (sz:LO%2=0)
 :0≤66850*za+280487*(zk+4*zH)-41899*zl-316889*zs-26517*zo+201682*zd+80107*KQ-13723*zR+24780*zT+1000000*zi-138723*zb-836734*zH-66850*(za%2)+68798*zP+36897*zv:=by
 have st:0≤zi∧0≤zb∧zb≤zi∧0≤ze∧ze≤1∧0≤zH∧zi+zH≤ze:=by
  have b:=KY.bs;have H:=KY.h0;have h:=KY.hc;have e:=KY.hh;have U:=KY.data.site
  clear * - b H h e U
  omega
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have v1:=new.2.2.a
 have v2:=new.2.2.b
 have v3:=pick.quo rfl
 have BSd:=tr.1
 have CMa:=tr.2.1
 have CMb:=tr.2.2 True.intro
 have D6F:=AAo.1 rfl
 obtain ⟨Bjw,joint2,joint3,joint4⟩:=joint
 have Ci0:=Ci0 rfl KY OJ joint4.1
 have DgT:=OJ.2.2
 unfold Tri at cf cg BSd CMa CMb Bjw joint2 joint3 joint4
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 have Ccu:=KY.Ov
 have DSI:=KY.data.ALS
 have cone:=KY.one
 have ca:=KY.data.leading
 have ch:=KY.data.middle
 have cm:=KY.data.Sk
 have cmu:=KY.data.AD6
 have CIC:=KY.data.oA
 have cl:=KY.data.ADp
 have cpl:=KY.data.AEc
 have CAK:=KY.data.polar
 have cpi:=KY.data.Uu
 have cft:=KY.data.mX
 have CAL:=KY.data.AFy
 have cf0:=KY.data.ABq
 have cy0:=KY.data.source
 have cg0:=KY.g0
 have cG0:=KY.g1
 have cs:=KY.s0
 have Bmf:=KY.node
 have ctp:=KY.tp
 have cro:=KY.ro
 have Ccx:=KY.WW
 have CxB:=KY.AIl
 have caa:=KY.yr
 have cbb:=KY.data.Px
 have B6F:=KY.red
 have UG:(zR-zT)%32=0∧Ki%2=0∧LO%2=0∧(zR-zT)%2=0∧(zX+zU)%2=0∧(zP-zd)%2=0∧
   zo=2*zd+zF∧za+zh=2*zo+zy∧NC=zo+2*zg∧zQ=zd+2*Ki∧
   2*zX=zk+4*zH-2*za-4*zR∧2*zY=zo+2*zg-zl-2*za-4*zR∧
   zU=zo+2*zg+zT-za-2*zR∧NN=zo+zg+KQ-za-zR:=by
  have a:=KY.data.factor
  have b:=KY.data.tX
  have c:=KY.data.Zd
  have d:=KY.data.ADu
  clear * - a b c d new non cx cy cu cz root sg sz
  omega
 by_contra! KG
 have x0:0≤(za/2):=OC UG ca
 have x1:0≤(za%2):=OB UG
 have x2:0≤(-1)*(za%2)+1:=OB UG
 have x3:0≤(zF):=OC UG cf0
 have x4:0≤(-1)*(zF)+1:=OC UG cf0
 have x5:0≤(zy):=OC UG cy0
 have x6:0≤(-1)*(zy)+1:=OC UG cy0
 have x7:0≤(zd)+(zi):=OC UG dji
 have x8:0≤2*(zd)+(zF)+(zi):=OC UG oji
 have x9:0≤(KQ):=OC UG caa
 have KW:0≤(zg):=OC UG cg0
 have LH:0≤(LO/2):=OC UG cbb
 have LS:0≤(Ki/2):=OC UG cG0
 have LU:0≤(zm):=OC UG cm
 have Kp:0≤4*(zd)+2*(zF)+4*(zg)+(-1)*(zm):=OC UG cmu
 have KN:0≤(-1)*(zm)+2*((zm+1)/2):=OB UG
 have La:0≤(ze):=OC UG st
 have Ku:0≤(-1)*(ze)+1:=OC UG st
 have KV:0≤(zi):=OC UG st
 have KL:0≤(zb):=OC UG st
 have MI:0≤(zi)+(-1)*(zb):=OC UG st
 have MU:0≤(zH):=OC UG st
 have MJ:0≤(ze)+(-1)*(zi)+(-1)*(zH):=OC UG st
 have MD:0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+(zy)+(zi):=OC UG ch
 have Mq:0≤4*(za/2)+2*(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+3*(zR)+32*((zR-zT)/32)+2*((zX+zU)/2)+(-1)*((zm+1)/2)+(zi)+(-2)*(zH):=OC UG CIC
 have NJ:(0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*((zo+2*zg-zl)/2)+2*(zi)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+((zo+2*zg-zl)/2)+(zm)+(zi)):=OC UG cl
 have Ms:(0≤2*(zd)+(zF)+2*(zg)+(-1)*(zm)+(-1)*((zm+1)/2)∨0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-2)*(zR)+(-1)*(zm)+(-1)*(zi)):=OC UG CAK
 have Lr:(0≤2*(zd)+(zF)+2*(zg)+(-1)*(zm)+(-1)*((zm+1)/2)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*(zR)+(zm)+(zi)):=OC UG CAK
 have NP:(0≤(-1)*(ze)∨(0≤(-1)*(zF)∨0≤(Ki/2)+(-1))):=OD UG Bmf st
 have Nb:(0≤(-1)*(ze)∨(0≤(-1)*(Ki/2)∨0≤(zF)+(-1))):=OD UG Bmf st
 have Nk:(0≤(-1)*(ze)∨(0≤(-1)*(zy)∨0≤(zg)+(-1))):=OD UG Bmf st
 have OV:(0≤(-1)*(ze)∨(0≤(-1)*(zg)∨0≤(zy)+(-1))):=OD UG Bmf st
 have PK:(0≤(-1)*(zg)∨0≤(-1)*(KQ)):=OC UG B6F
 have O9:(0≤(-1)*(Ki/2)∨0≤(-1)*(LO/2)):=OC UG ACr
 have RG:(0≤2*(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+4*(Ki/2)+(zR)∨0≤2*(za/2)+(za%2)+(-1)*(zF)+8*(Ki/2)+2*(zR)+(-1)*((zm+1)/2)+(-1)*(ze)+(zi)+1):=OC UG Ccx
 have Ri:(0≤(-1)*(zg)∨0≤2*(za/2)+(za%2)+2*(zd)+8*(Ki/2)+(-1)*(zm)+(ze)+(-1)*(zi)):=OC UG CxB
 have TU:0≤8*(za/2)+4*(za%2)+(-4)*(zd)+(-2)*(zF)+(-4)*(zg)+7*(zR)+32*((zR-zT)/32)+4*((zX+zU)/2)+3*(zi)+(-4)*(zH):=OC UG ctp
 have TG:(0≤(-1)*(zs)∨(0≤(-2)*(LO/2)+(-1)*(zR)+(-1)*(zs)∨0≤(-2)*(Ki/2)+(-1)*(zR)+32*((zR-zT)/32)+(-1)*(zs))):=OC UG CAL
 have VE:0≤((zP-zd)/2):=OC UG non
 have VX:(0≤(zd)+(-1)*(zg)+(zR)+2*((zP-zd)/2)+(zi)∨0≤2*(za/2)+(za%2)+(-1)*(zF)+(-1)*(zy)+2*(zR)+4*((zP-zd)/2)+(-1)*((zm+1)/2)+(zi)+1):=OC UG non
 have Xa:(0≤(-1)*(zs)∨(0≤(-1)*(zF)+(-4)*(zR)+128*((zR-zT)/32)+(-4)*(zs)∨(0≤2*(za/2)+(za%2)+(-8)*(LO/2)+(-4)*(zs)+3*(zi)∨(0≤(-8)*(LO/2)+4*(zm)+(-4)*(zs)+(-1)*(ze)+4*(zi)∨0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-1)*(zy)+(-8)*(LO/2)+2*(zm)+(-4)*(zs)+2*(zi))))):=OD UG CAL cpi
 have Xd : (0 ≤ (-1)*(zb) ∨ (0 ≤ (-1)*(zm) ∨ 0 ≤ 8*(za/2)+4*(za%2)+(-4)*(zd)+(-2)*(zF)+(-4)*(zg)+6*(zR)+64*((zR-zT)/32)+4*((zX+zU)/2)+(-1)*(zm)+2*(zi)+(-4)*(zH)+(-1))) := by clear * - UG Ccu st ca; omega
 have Xk:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-1)*(zR)+(-32)*((zR-zT)/32)+(-2)*((zX+zU)/2)∨0≤2*(za/2)+(za%2)+2*(zR)+(-1)*((zo+2*zg-zl)/2)):=OC UG cf
 have pQ:(0≤(zg)+(-1)*(KQ)+(-32)*((zR-zT)/32)∨0≤2*(zd)+(zF)+2*(zg)+(zR)+(-32)*((zR-zT)/32)+(-1)*((zo+2*zg-zl)/2)):=OC UG cg
 have sN:(0≤(-1)*(zy)+4*(KQ)+(ze)∨0≤(-4)*(zg)+4*(KQ)+(ze)):=OC UG BSd
 have sO:(0≤(zy)+(-4)*(zg)∨0≤(zy)+(-4)*(KQ)+(-1)*(ze)):=OC UG BSd
 have x46:(0≤(-1)*(zF)+8*(LO/2)+(ze)∨0≤(-8)*(Ki/2)+8*(LO/2)+(ze)):=OC UG CMa
 have x47:(0≤(zF)+(-8)*(Ki/2)∨0≤(zF)+(-8)*(LO/2)+(-1)*(ze)):=OC UG CMa
 have yM:(0≤8*(Ki/2)+(-8)*(LO/2)+(-1)*(ze)∨0≤(-1)*(zF)+8*(Ki/2)):=OC UG CMa
 have x49:(0≤(-1)*(zF)+(zy)+(-4)*(KQ)+8*(LO/2)∨0≤(zy)+8*(LO/2)+(-4)*((zP-zd)/2)):=OC UG CMb
 have x50:(0≤(zF)+4*(KQ)+(-4)*((zP-zd)/2)∨0≤(zF)+(-1)*(zy)+4*(KQ)+(-8)*(LO/2)):=OC UG CMb
 have x51:(0≤(-1)*(zy)+(-8)*(LO/2)+4*((zP-zd)/2)∨0≤(-1)*(zF)+(-4)*(KQ)+4*((zP-zd)/2)):=OC UG CMb
 have x52:(0≤(-1)*(zg)+(-2)*(LO/2)+((zP-zd)/2)∨0≤(-2)*(Ki/2)+(-1)*(KQ)+((zP-zd)/2)):=OC UG joint4
 have x53:(0≤(zg)+(-2)*(Ki/2)+(-1)*(KQ)+2*(LO/2)∨0≤(zg)+2*(LO/2)+(-1)*((zP-zd)/2)):=OC UG joint4
 have x54:(0≤2*(Ki/2)+(KQ)+(-1)*((zP-zd)/2)∨0≤(-1)*(zg)+2*(Ki/2)+(KQ)+(-2)*(LO/2)):=OC UG joint4
 have x55:(0≤(-2)*(LO/2)+(-1)*(zR)+(WA)∨0≤(-2)*(Ki/2)+(-1)*(zR)+32*((zR-zT)/32)+(WA)):=OC UG Bjw
 have x56:(0≤2*(Ki/2)+(zR)+(-32)*((zR-zT)/32)+(-1)*(WA)∨0≤(Ki/2)+(-1)*(LO/2)+(-16)*((zR-zT)/32)):=OC UG Bjw
 have x57:(0≤(-1)*(KQ)+(zR)+(-32)*((zR-zT)/32)+((zP-zd)/2)+(-1)*(WA)∨0≤2*(zd)+(zF)+(zg)+(-2)*(LO/2)+(zR)+(-32)*((zR-zT)/32)+((zP-zd)/2)+(-1)*((zo+2*zg-zl)/2)):=OC UG joint2
 have x58:(0≤2*(zd)+(zF)+(zg)+(KQ)+(-2)*(LO/2)+(WA)+(-1)*((zo+2*zg-zl)/2)∨0≤(KQ)+(-1)*(zR)+32*((zR-zT)/32)+(-1)*((zP-zd)/2)+(WA)):=OC UG joint2
 have x59:(0≤2*(zd)+(zF)+2*(zg)+(-2)*(Ki/2)+(WA)+(-1)*((zo+2*zg-zl)/2)∨0≤(zg)+(-1)*(zR)+(-1)*((zP-zd)/2)+(WA)):=OC UG joint3
 have x60:(0≤(-1)*(zm)∨(0≤2*(za/2)+(za%2)+(-1)*(zF)+8*(Ki/2)+(-1)*(zm)+(-1)*(zi)∨0≤2*(za/2)+(za%2)+2*(zd)+8*(Ki/2)+2*(KQ)+(-1)*(zm)+(ze)+(-1)*(zi))):=OC UG DgT
 have x61:(0≤(-1)*(zm)∨(0≤2*(za/2)+(za%2)+(-1)*(zF)+8*(Ki/2)+(-1)*(zm)+(-1)*(zi)∨(0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+16*(Ki/2)+4*(KQ)+(-2)*(zm)+(-1)*(ze)+(zi)+2∨0≤2*(zd)+8*(Ki/2)+2*(KQ)+(-1)*(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+1))):=OC UG DgT
 have x62:0≤(WA)+(zs):=OC UG ACP
 have x63:(0≤(-1)*(zs)∨0≤(-1)*(WA)+(-1)*(zs)):=OC UG ACP
 have x64:0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zR)+32*((zR-zT)/32)+2*((zX+zU)/2)+(-2)*(zX/2):=OB UG
 have x65:0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-1)*(zR)+(-32)*((zR-zT)/32)+(-2)*((zX+zU)/2)+2*(zX/2)+1:=OB UG
 have x66:0≤2*(za/2)+(za%2)+2*(zR)+(-1)*((zo+2*zg-zl)/2)+2*(zY/2)+1:=OB UG
 have x67:0≤(-1)*(zg)+(KQ)+2*((zg-KQ)/2)+1:=OB UG
 have x68:0≤(-2)*(zg)+2*(KQ)+32*((zR-zT)/32)+2*((zX+zU)/2)+(zv)+(-2)*(zX/2):=OC UG v1
 have x69:0≤(-2)*(zg)+2*(KQ)+32*((zR-zT)/32)+2*((zX+zU)/2)+(zv)+(-2)*(zY/2):=OC UG v2
 have x70:0≤(zv)+(-2)*((zg-KQ)/2):=OC UG v3
 have x71:0≤25*(za/2)+12*(za%2)+(-13)*(zd)+(-10)*(zF)+(-16)*(zg)+18*(zR)+192*((zR-zT)/32)+3*((zP-zd)/2)+12*((zX+zU)/2)+4*((zo+2*zg-zl)/2)+(-1)*(zs)+14*(zi)+(-3)*(zb)+(-12)*(zH):=OC UG D6F
 have x72:0≤5*(za/2)+2*(za%2)+(-1)*(zd)+(-1)*(zF)+(-2)*(zg)+3*(zR)+32*((zR-zT)/32)+((zP-zd)/2)+2*((zX+zU)/2)+(-1)*(zs)+2*(zi)+(-2)*(zH):=OC UG Ci0
 have x73:0≤144*(za/2)+68*(za%2)+(-64)*(zd)+(-36)*(zF)+(-74)*(zg)+8*(KQ)+101*(zR)+1088*((zR-zT)/32)+2*((zP-zd)/2)+68*((zX+zU)/2)+6*((zo+2*zg-zl)/2)+(-19)*(zs)+60*(zi)+(-8)*(zb)+(-68)*(zH)+4*(zv):=OC UG g64
 have x74:0≤640*(za/2)+296*(za%2)+(-262)*(zd)+(-150)*(zF)+(-312)*(zg)+50*(KQ)+441*(zR)+4736*((zR-zT)/32)+296*((zX+zU)/2)+16*((zo+2*zg-zl)/2)+(-92)*(zs)+265*(zi)+(-56)*(zb)+(-296)*(zH)+25*(zv):=OC UG g65
 have x75:0≤686*(za/2)+322*(za%2)+(-296)*(zd)+(-174)*(zF)+(-348)*(zg)+34*(KQ)+480*(zR)+5152*((zR-zT)/32)+18*((zP-zd)/2)+322*((zX+zU)/2)+26*((zo+2*zg-zl)/2)+(-94)*(zs)+284*(zi)+(-34)*(zb)+(-322)*(zH)+17*(zv):=OC UG g66
 have x76:0≤708*(za/2)+332*(za%2)+(-304)*(zd)+(-168)*(zF)+(-362)*(zg)+48*(KQ)+491*(zR)+5280*((zR-zT)/32)+10*((zP-zd)/2)+332*((zX+zU)/2)+30*((zo+2*zg-zl)/2)+(-93)*(zs)+299*(zi)+(-48)*(zb)+(-332)*(zH)+24*(zv):=OC UG g62
 have x77:0≤34*(za/2)+16*(za%2)+(-12)*(zd)+(-7)*(zF)+(-18)*(zg)+4*(KQ)+23*(zR)+256*((zR-zT)/32)+2*((zP-zd)/2)+16*((zX+zU)/2)+2*((zo+2*zg-zl)/2)+(-5)*(zs)+16*(zi)+(-3)*(zb)+(-16)*(zH)+2*(zv):=OC UG g60
 have x78:0≤34*(za/2)+16*(za%2)+(-12)*(zd)+(-7)*(zF)+(-18)*(zg)+4*(KQ)+23*(zR)+256*((zR-zT)/32)+2*((zP-zd)/2)+16*((zX+zU)/2)+2*((zo+2*zg-zl)/2)+(-5)*(zs)+16*(zi)+(-4)*(zb)+(-16)*(zH)+2*(zv):=OC UG g61
 have x79:0≤324*(za/2)+152*(za%2)+(-144)*(zd)+(-86)*(zF)+(-164)*(zg)+8*(KQ)+227*(zR)+2432*((zR-zT)/32)+12*((zP-zd)/2)+152*((zX+zU)/2)+12*((zo+2*zg-zl)/2)+(-44)*(zs)+131*(zi)+(-15)*(zb)+(-152)*(zH)+4*(zv):=OC UG g70
 have x80:0≤88*(za/2)+42*(za%2)+(-39)*(zd)+(-23)*(zF)+(-46)*(zg)+4*(KQ)+62*(zR)+672*((zR-zT)/32)+3*((zP-zd)/2)+42*((zX+zU)/2)+4*((zo+2*zg-zl)/2)+(-12)*(zs)+37*(zi)+(-4)*(zb)+(-42)*(zH)+2*(zv):=OC UG g68
 have x81:0≤8*(za/2)+4*(za%2)+11*(zd)+(-3)*(zF)+(-4)*(zg)+4*(KQ)+5*(zR)+64*((zR-zT)/32)+10*((zP-zd)/2)+4*((zX+zU)/2)+(-5)*(zs)+6*(zi)+(-2)*(zH)+2*(zv):=OC UG C7X
 have x82:0≤572*(za/2)+268*(za%2)+(-256)*(zd)+(-153)*(zF)+(-290)*(zg)+10*(KQ)+401*(zR)+4288*((zR-zT)/32)+24*((zP-zd)/2)+268*((zX+zU)/2)+22*((zo+2*zg-zl)/2)+(-77)*(zs)+234*(zi)+(-54)*(zb)+(-210)*(zH)+5*(zv):=OC UG g71
 have x83:0≤(-2377596)*(za/2)+(-1121948)*(za%2)+988300*(zd)+629390*(zF)+1205746*(zg)+(-80107)*(KQ)+(-1693979)*(zR)+(-17158208)*((zR-zT)/32)+(-137596)*((zP-zd)/2)+(-1121948)*((zX+zU)/2)+(-83798)*((zo+2*zg-zl)/2)+316889*(zs)+(-1000000)*(zi)+138723*(zb)+836734*(zH)+(-36897)*(zv)+(-1):=OC UG KG
 have x84:(0≤(zi)+(-1)∨0≤(-1)*(zi)):=OB ca
 have x85:(0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*(zm)+(-1)∨0≤2*(zd)+(zF)+2*(zg)+(-2)*(zm)):=OB ca
 have x86:(0≤(-3)*(zg)+2*(Ki/2)∨0≤3*(zg)+(-2)*(Ki/2)+(-1)):=OB ca
 have x87:(0≤2*(zd)+(zF)+2*(zg)+(-1)*(zm)+(-1)*((zm+1)/2)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zm)+((zm+1)/2)+(-1)):=OB ca
 have x88:(0≤((zX+zU)/2)+(-1)*(zX/2)+(-1)∨0≤(-1)*((zX+zU)/2)+(zX/2)):=OB ca
 have x89:(0≤2*(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+(zR)+16*((zR-zT)/32)+((zX+zU)/2)+(-1)*(zH)+(-1)∨0≤(-2)*(za/2)+(-1)*(za%2)+(zd)+(zF)+(zg)+(-1)*(zR)+(-16)*((zR-zT)/32)+(-1)*((zX+zU)/2)+(zH)):=OB ca
 have x90:(0≤(-2)*(zg)+(zX/2)∨0≤2*(zg)+(-1)*(zX/2)+(-1)):=OB ca
 exact cert (.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (za/2)) (.branch 2 (.leaf (za%2)) (.leaf (zd)))) (.branch 4 (.leaf (zF)) (.branch 5 (.leaf (zy)) (.leaf (zg))))) (.branch 9 (.branch 7 (.leaf (Ki/2)) (.branch 8 (.leaf (KQ)) (.leaf (LO/2)))) (.branch 11 (.branch 10 (.leaf (zR)) (.leaf ((zR-zT)/32))) (.branch 12 (.leaf ((zP-zd)/2)) (.leaf (WA)))))) (.branch 19 (.branch 16 (.branch 14 (.leaf ((zX+zU)/2)) (.branch 15 (.leaf ((zo+2*zg-zl)/2)) (.leaf (zm)))) (.branch 17 (.leaf ((zm+1)/2)) (.branch 18 (.leaf (zs)) (.leaf (ze))))) (.branch 22 (.branch 20 (.leaf (zi)) (.branch 21 (.leaf (zb)) (.leaf (zH)))) (.branch 24 (.branch 23 (.leaf (zv)) (.leaf (zX/2))) (.branch 25 (.leaf (zY/2)) (.leaf ((zg-KQ)/2))))))) ⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,⟨x3,x4⟩⟩⟩,⟨⟨x5,⟨x6,x7⟩⟩,⟨x8,⟨x9,KW⟩⟩⟩⟩,⟨⟨⟨LH,LS⟩,⟨LU,⟨Kp,KN⟩⟩⟩,⟨⟨La,⟨Ku,KV⟩⟩,⟨KL,⟨MI,MU⟩⟩⟩⟩⟩,⟨⟨⟨⟨MJ,MD⟩,⟨Mq,⟨NJ,Ms⟩⟩⟩,⟨⟨Lr,⟨NP,Nb⟩⟩,⟨Nk,⟨OV,PK⟩⟩⟩⟩,⟨⟨⟨O9,⟨RG,Ri⟩⟩,⟨TU,⟨TG,VE⟩⟩⟩,⟨⟨VX,⟨Xa,Xd⟩⟩,⟨Xk,⟨pQ,sN⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨sO,x46⟩,⟨x47,⟨yM,x49⟩⟩⟩,⟨⟨x50,⟨x51,x52⟩⟩,⟨x53,⟨x54,x55⟩⟩⟩⟩,⟨⟨⟨x56,⟨x57,x58⟩⟩,⟨x59,⟨x60,x61⟩⟩⟩,⟨⟨x62,⟨x63,x64⟩⟩,⟨x65,⟨x66,x67⟩⟩⟩⟩⟩,⟨⟨⟨⟨x68,x69⟩,⟨x70,⟨x71,x72⟩⟩⟩,⟨⟨x73,⟨x74,x75⟩⟩,⟨x76,⟨x77,x78⟩⟩⟩⟩,⟨⟨⟨x79,⟨x80,x81⟩⟩,⟨x82,⟨x83,x84⟩⟩⟩,⟨⟨x85,⟨x86,x87⟩⟩,⟨x88,⟨x89,x90⟩⟩⟩⟩⟩⟩⟩
end Nr78M
namespace Nr78T
set_option maxHeartbeats 62000000
set_option maxRecDepth 9000
private def Xo:Lean.RArray ugQ.Lh:=(LD 73 (LD 36 (LD 18 (LD 9 (LD 4 (LD 2 NH (LD 3 Ol (Ma (MA KS Oi)))) (LD 6 (LD 5 Qi (Ma (MA KS RY))) (LD 7 Ss (LD 8 WE XA)))) (LD 13 (LD 11 XK Yo) (LD 15 (LD 14 (Ma (MA KS Z8)) (Ma (MA KS _rE))) (LD 16 (Ma _rG) (LD 17 (Ma (MA KS AX4)) (Ma (MA KS _rH))))))) (LD 27 (LD 22 (LD 20 (LD 19 _rJ (Ma (MA KS UF))) (LD 21 (Ma (MA KS _rK)) (Ma (MA KS _rL)))) (LD 24 _rT (LD 25 (Ma (MA KS (KU (KU (KU (KU (KU (KU _rZ CkV) BPZ) B5z) B97) UF) CrX))) (LD 26 Bpa BnA)))) (LD 31 (LD 29 (LD 28 (Ma (QB B50 B5y)) (Ma (QB (MA KS (KU (KU Abm B97) UF)) B5y))) (LD 30 (Ma (QB BVS CNg)) (Ma Czh))) (LD 33 BCx (LD 34 DG9 (LD 35 (Ma (QB (MA KS (KU (KU AS8 AuH) AUy)) (MA KS (KU (KU (KU (KU (KU (KU AT5 ASC) BbX) B97) yX) UF) Nw)))) (Ma (QB BQ0 (MA KS (KU (KU (KU (KU AW0 ASC) tS) _rH) _rM)))))))))) (LD 54 (LD 45 (LD 40 (LD 38 (LD 37 (Ma (MA KS (KU (KU (KU (KU AWM BPZ) Adn) AcO) (No (-4) _rL)))) (Ma (QB Af0 (QB (MA KS (KU (KU CHv AYo) Aae)) (MA KS (KU (KU (KU Bf8 AYo) BPZ) Aae)))))) (LD 39 (Ma (MA KS AX5)) (Ma (MA KS (KU TJ AX5))))) (LD 42 (LD 41 (Ma AmQ) (Ma (QB (MA KS (KU (KU (KU (KU AwL (No 4 AUy)) Aw9) AcO) Nw)) (QB (MA KS (KU (KU (KU (KU (KU (No 4 AUy) Aw9) (No 4 Z8)) yX) (No 4 UF)) Nw)) (MA KS (KU (KU (KU (KU (KU (KU Afa Rj) (No 4 AUy)) Aw9) (No 2 Z8)) B2D) Nw)))))) (LD 43 (Ma (QB Af0 (QB (MA KS (KU (KU (KU PG (No (-4) AUy)) (No 16 BSW)) AVa)) (QB (MA KS (KU (KU (KU AwL Bpd) AVa) AcO)) (QB (MA KS (KU (KU (KU (KU Bpd (No 4 Z8)) AVa) yX) (No 4 UF))) (MA KS (KU (KU (KU (KU (KU Afa Rj) Bpd) (No 2 Z8)) AVa) B2D))))))) (LD 44 (Ma (QB (MA KS (KU (KU Aqf BT3) Ajq)) (MA KS Abn))) (Ma (QB (MA KS (KU (KU XV Bh5) BT3)) (MA KS (KU (KU (KU BnC AUy) BT3) AlV)))))))) (LD 49 (LD 47 (LD 46 (Ma (QB (MA KS (KU (KU (KU BCz Wy) AUy) AlV)) (MA KS (KU (KU B2B Wy) BPZ)))) (Ma (QB (MA KS (KU (KU (KU CrY AYo) BPZ) A07)) (MA KS (KU (KU (KU BbY Bh5) AYo) A07))))) (LD 48 (Ma (QB AWL AMM)) (Ma Ay4))) (LD 51 (LD 50 (Ma (QB (MA KS (KU (KU vJ AwN) yX)) (MA KS (KU Rj vJ)))) (Ma (QB (MA KS (KU (KU PG (No 4 Yy)) _rH)) (MA KS (KU (KU (No (-4) ZL) (No 4 Yy)) _rH))))) (LD 52 (Ma (QB (MA KS (KU Oi (No (-4) ZL))) (MA KS (KU (KU Oi Bpd) yX)))) (LD 53 (Ma (QB (MA KS (KU (KU ASC Bpd) yX)) (MA KS (KU PG ASC)))) (Ma (QB (MA KS (KU (KU (KU PG RY) AwN) (No 4 Yy))) (MA KS (KU (KU RY (No 4 Yy)) AmR))))))))) (LD 63 (LD 58 (LD 56 (LD 55 (Ma (QB AXd (MA KS (KU (KU (KU Oi Rj) AUj) Bpd)))) (Ma (QB (MA KS (KU (KU Rj Bpd) Ap0)) A08))) (LD 57 (Ma (QB (MA KS B2H) (MA KS Bvg))) (Ma (QB (MA KS (KU (KU (KU XV Bf8) Bh5) Yy)) (MA KS Byq))))) (LD 60 (LD 59 (Ma (QB (MA KS Byr) (MA KS (KU (KU (KU B2B ZL) Wy) CHv)))) (Ma (QB (MA KS (KU (KU CHv AYo) AtR)) (MA KS (KU (KU (KU Bf8 AYo) BPZ) AtR))))) (LD 61 (Ma (QB (MA KS (KU (KU Bf8 Yy) BPZ)) (MA KS (KU (KU Yy AUy) Ay5)))) (LD 62 (Ma (QB (MA KS (KU (KU (KU ZL AUy) BT3) Ay5)) (MA KS (KU (KU ZL CHv) BT3)))) (Ma (QB (MA KS (KU (KU (KU (KU (KU BbY Yy) AYo) BPZ) AZH) A07)) (MA KS (KU (KU (KU (KU BbY Bh5) Yy) Ay5) A07)))))))) (LD 68 (LD 65 (LD 64 (Ma (QB (MA KS (KU (KU (KU (KU Bh5 AUy) BT3) AX5) Ay5)) (MA KS (KU (KU (KU (KU (KU BCz CHv) AUy) BT3) AX5) AlV)))) (Ma (QB (MA KS (KU (KU (KU (KU BCz Wy) CHv) AtR) AlV)) (MA KS (KU (KU (KU (KU Wy AYo) BPZ) AZH) AtR))))) (LD 66 (Ma (QB (MA KS (KU (KU (KU (KU BbY ZL) AYo) AZH) A07)) (MA KS (KU (KU (KU CrY ZL) Ay5) A07)))) (LD 67 (Ma (QB (MA KS (KU (KU (KU B2B AUy) AX5) Ay5)) (MA KS (KU (KU (KU (KU BCz Bf8) AUy) AX5) AlV)))) (Ma (QB (MA KS (KU (KU (KU BnC Bf8) AtR) AlV)) (MA KS BMY)))))) (LD 70 (LD 69 (Ma (QB Aqx (QB (MA KS Bh6) (MA KS (KU (KU (KU (KU (KU AW0 ASC) BLP) tS) _rH) _rM))))) (Ma (QB Aqx (QB (MA KS Bh6) (QB (MA KS (KU (KU (KU (KU (KU (KU _rR AT6) AUj) (No (-2) Z8)) yX) UF) (_ub 2))) (MA KS (KU (KU (KU (KU (KU (KU WM ASC) BLP) tS) B97) yX) Nw))))))) (LD 71 BHM (LD 72 (Ma Aaf) (Ma (MA KS (KU (KU (KU (KU Cd2 AUy) BPZ) B5z) (No (-2) BAE))))))))))) (LD 109 (LD 91 (LD 82 (LD 77 (LD 75 (LD 74 (Ma (MA KS (KU (KU (KU (KU Aqf BT3) Ajq) (No 2 BAE)) Nw))) (Ma (MA KS (KU (KU (KU _rQ CHx) A07) (No (-2) (_uc 24)))))) (LD 76 BZI (Ma (MA KS (KU (KU XV Bh5) (No (-2) BNp)))))) (LD 79 (LD 78 Bdg (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU BgB (No 24 BSW)) (No 3 AX5)) (No 12 BMW)) (No 4 A07)) Aae) (No 14 UF)) (No (-3) _rK)) (No (-12) _rL))))) (LD 80 (Ma (MA KS (KU (KU (KU (KU (KU (KU Bpe BPZ) AX5) B5z) Aae) B2D) CrX))) (LD 81 (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No 50 ME) (No 24 Me)) (No (-18) TJ)) (No (-9) Oi)) (No (-24) XV)) (No 36 AUy)) (No 48 BSW)) (No 24 BMW)) (No (-8) AX4)) (No 21 UF)) (No (-24) _rL)))) (Ma (MA KS (_uc 26))))))) (LD 86 (LD 84 (LD 83 (Ma (MA KS (KU AwL (No (-1) (_uc 26))))) (Ma (MA KS (KU (KU (No (-1) BSW) (No 2 (_uc 28))) Nw)))) (LD 85 (Ma (MA KS (KU (_uc 27) (No (-8) (_uc 28))))) (Ma (MA KS (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (KU (No (-34) ME) (No (-16) Me)) (No 16 TJ)) (No 9 Oi)) (No 18 XV)) (No (-26) AUy)) (No (-24) BSW)) (No (-2) AX5)) (No (-16) BMW)) (No (-2) A07)) (No 2 AX4)) (No (-14) UF)) (No 12 _rL)) (No (-1) (_uc 27))) AyN))))) (LD 88 (LD 87 (Ma (QB (MA KS (_uc 28)) (MA KS (KU (No (-1) (_uc 28)) AyN)))) (Ma (QB (MA KS (KU (KU AUy BAE) AyN)) (MA KS (KU AYo Bve))))) (LD 89 (Ma (QB (MA KS (KU (KU B2I _rN) BZH)) (MA KS (KU B52 Nw)))) (LD 90 (Ma (QB (MA KS (KU (KU (KU Bys BPZ) B5z) BZH)) (MA KS (KU (KU CrZ Ajq) Nw)))) (Ma B2G)))))) (LD 100 (LD 95 (LD 93 (LD 92 (Ma (QB (MA KS (KU (_uc 27) BZH)) (MA KS (KU (No (-1) (_uc 27)) Nw)))) (Ma (QB (MA KS (KU BSW BZH)) (MA KS (KU (No (-1) BSW) Nw))))) (LD 94 (Ma (QB (MA KS (KU (_uc 28) AyN)) (MA KS (No (-1) (_uc 28))))) (Ma (QB (MA KS (KU (KU (KU Bys BPZ) B5z) AyN)) (MA KS (KU CrZ Ajq)))))) (LD 97 (LD 96 (Ma (QB (MA KS BNp) (MA KS (KU CDu AyN)))) (Ma (QB (MA KS (KU Me AyN)) (MA KS Nf)))) (LD 98 (Ma (QB (MA KS (KU (KU BMW A07) AyN)) (MA KS (KU BGM AlV)))) (LD 99 (Ma (QB (MA KS (KU CHy (_ub (-3)))) (MA KS (KU Czk (_ub 2))))) (Ma (QB (MA KS (KU (KU ME CkU) Nw)) (MA KS (KU (KU CX9 TJ) BZH)))))))) (LD 104 (LD 102 (LD 101 (Ma (QB (MA KS (KU (KU AUy AX5) Nw)) (MA KS (KU (KU AYo AZH) BZH)))) (Ma (QB (MA KS (KU (KU Czl CDu) BZH)) (MA KS (KU (KU Cd4 BNp) Nw))))) (LD 103 (Ma (QB (MA KS (KU AUy AX5)) (MA KS (KU (KU AYo AZH) AyN)))) (Ma (QB (MA KS (KU (KU BbX BMW) AyN)) (MA KS (KU CHx BGM)))))) (LD 106 (LD 105 (Ma (QB (MA KS (KU (KU CHx A07) AyN)) (MA KS (KU BbX AlV)))) (Ma (QB (MA KS (KU BbX BMW)) (MA KS (KU (KU CHx BGM) AyN))))) (LD 107 (Ma (QB (MA KS (KU Czl BZH)) (MA KS (KU Cd4 Nw)))) (LD 108 (Ma (QB (MA KS (KU ME AyN)) (MA KS CX9))) (Ma (QB (MA KS (KU (KU Czl CDu) AyN)) (MA KS (KU Cd4 BNp)))))))))) (LD 127 (LD 118 (LD 113 (LD 111 (LD 110 (Ma (QB (MA KS (KU (KU _rY BAE) AyN)) (MA KS (KU Bf9 Bve)))) (Ma (QB BnB BQ0))) (LD 112 (Ma (QB (MA KS (KU ME CkU)) (MA KS (KU (KU CX9 TJ) AyN)))) (Ma (QB (MA KS (KU Tt AUy)) (MA KS (KU (KU BKA AYo) AyN)))))) (LD 115 (LD 114 (Ma (QB (MA KS (KU XV AUy)) (MA KS (KU (KU B2B AYo) AyN)))) (Ma (QB (MA KS (KU Byr AyN)) (MA KS Bvg)))) (LD 116 (Ma (QB (MA KS (KU (KU ME TJ) BZH)) (MA KS (KU (KU CX9 CkU) Nw)))) (LD 117 (Ma (QB (MA KS (KU BNp AyN)) (MA KS CDu))) (Ma (QB (MA KS (KU AUy (_uc 24))) (MA KS (KU (KU AYo (No (-1) (_uc 24))) AyN)))))))) (LD 122 (LD 120 (LD 119 (Ma Bpc) (Ma (QB (MA KS (KU Czl AyN)) (MA KS Cd4)))) (LD 121 (Ma (QB (MA KS (KU CHy AyN)) (MA KS Czk))) (Ma (QB (MA KS (KU (KU Bf9 A07) AyN)) (MA KS (KU _rY AlV)))))) (LD 124 (LD 123 (Ma (QB (MA KS (KU (KU CkV BPZ) AyN)) (MA KS (KU (No (-3) AUy) BT3)))) (Ma B2F)) (LD 125 (Ma (QB (MA KS (KU _rL AyN)) (MA KS _rN))) (LD 126 (Ma (QB (MA KS Byr) (MA KS (KU Bvg AyN)))) (Ma (QB (MA KS (KU (KU Bvd BPZ) AyN)) (MA KS (KU BkX BT3))))))))) (LD 136 (LD 131 (LD 129 (LD 128 (Ma (QB (MA KS (KU (KU ME CkU) AyN)) (MA KS (KU CX9 TJ)))) (Ma (QB (MA KS (KU (KU BbX BMW) Nw)) (MA KS (KU (KU CHx BGM) BZH))))) (LD 130 (Ma (QB (MA KS (KU Bf9 A07)) (MA KS (KU (KU _rY AlV) AyN)))) (Ma (QB (MA KS (KU (KU XV AUy) AyN)) (MA KS (KU B2B AYo)))))) (LD 133 (LD 132 (Ma (QB (MA KS (KU Czl CDu)) (MA KS (KU (KU Cd4 BNp) AyN)))) (Ma (QB (MA KS (KU AX5 BZH)) (MA KS (KU AZH Nw))))) (LD 134 (Ma (QB (MA KS (KU (KU _rY BPZ) AZH)) (MA KS (KU (KU (KU Bf9 BT3) AX5) AyN)))) (LD 135 (Ma (QB (MA KS (KU (KU Bvd ZL) AyN)) (MA KS (KU BkX Bf8)))) (Ma (QB (MA KS (KU BSW AyN)) (MA KS (No (-1) BSW)))))))) (LD 141 (LD 138 (LD 137 (Ma (QB (MA KS (KU BMW A07)) (MA KS (KU (KU BGM AlV) AyN)))) (Ma (QB (MA KS (KU (KU B2I _rN) AyN)) (MA KS B52)))) (LD 139 (Ma (QB (MA KS (KU (KU (KU _rY BPZ) AZH) AyN)) (MA KS (KU (KU Bf9 BT3) AX5)))) (LD 140 (Ma (QB (MA KS (KU Tt BZH)) (MA KS (KU BKA Nw)))) (Ma (QB (MA KS Byq) (MA KS (KU B2H AyN))))))) (LD 143 (LD 142 (Ma (QB (MA KS TJ) (MA KS (KU CkU AyN)))) (Ma (QB (MA KS (KU Byq AyN)) (MA KS B2H)))) (LD 144 (Ma (QB (MA KS CHy) (MA KS (KU Czk AyN)))) (LD 145 (Ma (QB (MA KS (KU CHy Nw)) (MA KS (KU Czk BZH)))) (Ma (QB (MA KS (KU (KU ME _rX) AyN)) (MA KS (KU CX9 WM))))))))))))
private abbrev KA:=ugQ.Proof.step
private abbrev BE:=ugQ.Proof.c
private abbrev KM:=KA 37
private abbrev Kz:=KA 40
private abbrev Lm:=KA 90
private abbrev ML:=KA 33
private abbrev Mw:=KA 50
private abbrev NK:=KA 67
private abbrev Nv:=KA 69
private abbrev OS:=KA 27
private abbrev OU:=KA 51
private abbrev O4:=KA 43
private abbrev QD:=KA 93
private abbrev Qj:=KA 30
private abbrev RD:=KA 57
private abbrev Rq:=KA 97
private abbrev Sy:=KA 59
private abbrev TK:=KA 31
private abbrev UX:=KA 29
private abbrev Wj:=KA 119
private abbrev Xu:=KA 92
private abbrev Xm:=KA 118
private abbrev llu:=BE 934806
private abbrev X9:=KA 32
private abbrev jB:=KA 123
private abbrev Zf:=KA 96
private abbrev lly:=BE 935062
private abbrev ttz:=KA 46
private abbrev tV:=KA 42
private abbrev oH:=KA 127
private abbrev llC:=BE 935063
private abbrev ttD:=KA 108
private abbrev ttE:=KA 56
private abbrev ttF:=KA 62
private abbrev ttG:=KA 58
private abbrev llH:=BE 1070230
private abbrev ttI:=KA 34
private abbrev ttJ:=KA 47
private abbrev ttK:=KA 64
private abbrev ttL:=KA 41
private abbrev ttM:=KA 44
private abbrev ttN:=KA 111
private abbrev ttO:=KA 28
private abbrev ttP:=KA 49
private abbrev llQ:=BE 799894
private abbrev llR:=BE 1070232
private abbrev llT:=BE 799892
private abbrev llU:=BE 803990
private abbrev llV:=BE 939159
private abbrev llY:=BE 1070227
private abbrev llZ:=BE 939157
private abbrev AvP:=BE 799890
private abbrev AjA:=BE 668819
private abbrev AeI:=BE 935058
private abbrev A9W:=BE 799891
private abbrev ATA:=BE 799893
private abbrev AVH:=BE 935060
private abbrev ATT:=BE 803992
private abbrev A7f:=BE 668822
private abbrev Aif:=BE 935059
private abbrev AxJ:=BE 935061
private abbrev ASY:=BE 668563
private abbrev AXt:=BE 664471
private def Zu:=ttz (llY 0x1bf0781e0af90c087fe7f8667a8c9e0909fc4e3f07c2f8d2178562) (BE 1069972 0x37e1e0f0afa1810ff87dbe33007f53278489fc9cfc3e2f9a45e2b2)
private def ddb:=BE 1205396 0xb705dc1bf06c0d8c63976053cd39340d95a74f446086e225ca2b4387499f0282
private def ddc:=BE 398223 0x21e001006c023f008e180a23007f
private def ddd:=BE 132995 0x800853
private def dde:=BE 533392 0x78f8411001db023f8ac5f41ab60015e3
private def ddf:=BE 398226 0x3871e00150a6d015f00df2f7204283007f
private def V6:=BE 533647 0x787c1021000736029f3b0ade0656a0e
private def ddh:=BE 533648 0x3c3e081080039b014f81370ade0656a0e
private def ddi:=Mw (ML dde ddf) (OU V6 ddh)
private def ddj:=BE 533903 0xd850101e058161c66f21925030311e34f
private def ddk:=BE 669074 0x2705e0804038088110a664e94ee0d1e0098188a86830f
private def ddl:=ASY 0x138bc4081c110894f2608ff1a17e809868a9a3002fd3
private def ddm:=BE 1745815 0xb7013e5b78573c4ffe27f09fcc9f216d0ae76753810e753a0598d009fce1700ae4ffa39c9a1f8779934ec16266c1df2
private def ddn:=BE 939154 0x27bb80e0279ec01014fb94aa48e6aa813c4a0830292600a883
private def ddo:=BE 1475479 0x78a0c7c09f8c31a223cfc7987999e163a252b781021de0518b5187998f804fb603cf5aa5f620339891b68b62
private def ddp:=QD (BE 1205396 0x56b7bcbd217205c83de0600c0a6e0e95e4f6a39cc0d0a2381568166a2a8953) ddd
private def ddq:=BE 533644 0xf0117ea0c93461b160c4908815f
private def ddr:=BE 533650 0x183e0810a050831e035f8f560596147006e0
private def dds:=llu 0x11d13814e626061e40528201dcff5aa193b829f1245eb030ac0bc09fe1
private def ddt:=BE 524942 0x7021b8410e30ca833c153636001ec03f
private def ddu:=Xu (QD ddn ddd) (BE 525201 0x1a371e67f84087660c7812263480cac02fb3)
private def ddv:=BE 264069 0x10a47a3c8409
private def ddw:=ASY 0x138bc4081c110894f2608ff1a97a809868a9a3002fd3
private def ddx:=BE 1205398 0x1d70dbc3606c15c0b80406204ca75814f2ee4f25a15dd2711760e88f0f605161d4ba0
private def ddy:=BE 263557 0x51b8409d
private def ddz:=BE 938904 0x3f8ff0f0788c062703afc1e6f009f7e027dd449316f17e682aeb60f4b823812ef0
private def ddA:=ML (llu 0x14c4f8909120214045291272033c52c51c3db374462484780cc09790) (ttJ ddy ddz)
private def ddB:=BE 533905 0x1d79e0201e3c7435a03c108782e2b95604b02
private def ddC:=KM (A7f 0x5023f7c3f0606be168639c89919897061e285e07d50b9937e0) (BE 525460 0x11c81ff712020ba3e320d2250314850b00135564750)
private def ddD:=BE 525457 0x3c34b81010399b89881af050870f231837ef0
private def ddE:=BE 533393 0x603df6820bc5b3c07be2a25a195c2e2019d2
private def ddF:=BE 533650 0x1e1f0409336ef902872b0bc80a2c1975e7
private def ddG:=BE 1070229 0x83877c3a0e8620884c6092a0fa65224c4f857e17f348917c262587a05f813f
private def ddH:=BE 529554 0x9822f584c4000e0b058cc9047e481042b3591454
private def ddI:=ASY 0x138bc4081c110894f2608ff1a17ba50130d15346007f
private def ddJ:=BE 263556 0x218801d
private def ddK:=BE 263557 0x13c4009e9
private def ddL:=BE 263556 0x218409d
private def ddM:=BE 1410 0x1e
private def ddN:=BE 795799 0x9e501f01e03c179976018f60312940e006a4a891315a6a700a0
private def ddO:=BE 669070 0x3b2c9ac2402070130261632bc8332781d9
private def ddP:=BE 398227 0x12811f8c21edf003bfa808f7001500e155d807f
private def ddQ:=llR 0x2e35b9bc0ff041e701c1f51fc1e37a7de47bc180e54191ed0a0f897e79110410958861
private def ddR:=BE 664973 0x1e3037c1b1f970df053f0ec30010c2c1
private def ddS:=QD (BE 922773 0x27043efee5e05e0fe5017b8798781af1733f1a1bc27c20830d544075e11b4) ddR
private def ddT:=oH (Xm ddQ ddS) (llQ 0xac2889823fa1a0a05e65d939882a200804a9a10822009550e209f0)
private def ddU:=BE 926873 0x17823f4f09f01301312b02b2ca4e3a31e21b889c07d0084920c18c5d13271f0
private def ddV:=KM (BE 803738 0x1811f5e2f85051202235b19008f272c2d0a8c0b49a039d8891802482003f70) (BE 533649 0x43b81ff78a040fac073e122c225a17504b64be0)
private def ddW:=Wj (KA 126 ddP ddT) (KM ddU ddV)
private def ddX:=jB (O4 ddO ddW) (BE 939152 0x27c0cfaf827ff8a4352044584e1570905e26f05f35f519fe7)
private def ddY:=BE 1205395 0x77e7c70d3c34068178c1e3134d9e303def90c3584080537077c2b327cc4dbc27
private def ddZ:=QD (BE 533647 0x7bc080f35815fc41d2a8e2780283bb0e) ddd
private def Bsd:=BE 1201304 0x10207be97344c06b15816017eb40b8ee957c8577234ac231d4a157c05712244442984c205a0
private def BnP:=KA 88 (Xu ddZ Bsd) (BE 799889 0x9e08bd784f160603e0bc178f327033fc809d2c6bcd6e974)
private def Bdn:=BE 939411 0x6fe63d2704e01c0f88f14677c2906a21444b8240a78a1c170efc0bf4
private def AzC:=O4 (BE 525706 0x1d3e4703a1f86107581ce11) (jB BnP Bdn)
private def BI4:=ttz (OS ddY AzC) (AxJ 0x13e73c3fc3c1e1b0584fd99d1cae62190e7d0887e8402f01ff64870678)
private def BA8:=Rq (OS ddc ddN) (RD ddX BI4)
private def Bpn:=Qj (BE 263557 0x3238001e) (Qj ddM BA8)
private def BVb:=BE 669075 0x4e0bc10080701102214cc9d2814de0d1e0098188a86830f
private def Bpo:=BE 398732 0x1607fee10001c71acb8a35014a8
private def BPg:=BE 934804 0x2f03fdbc6f8d0d1303000f03537033d1d17ef00ff616013d1c1ac7250
private def BXl:=BE 529799 0x1753def79f844b85
private def BGT:=BE 394885 0x1caefb70221d
private def A6l:=BE 668820 0x1385e10101c0882229b27d7ad153d1f4c0260c8a8d0c00ff
private def BEB:=BE 398734 0x17bc000080031004bf9402138418f
private def BKH:=BE 1332629 0x23fea8704df009b009b0c4088248c09088f88a1ba629093083fcd804bf85038960f4417ef
private def BVc:=AVH 0x18515c0f7984c060f1b98bfabd4ac8ad042002be912c86168044af9
private def AYe:=BE 660878 0x7c3e72c0581f1ae5b4aa6550183b983c6
private def Bpp:=BE 263565 0x11843c04000c6820fa98c1fa20
private def CS2:=BE 935313 0xdfcc7a5c1701c03f278a671f9a88a1e5c6ea2870178efc0bf4
private def A8a:=BE 668812 0x7e0c0c9c0abf9c84838389f5800e
private def Bpq:=BE 530308 0xf485170a04
private def Bvu:=BE 264067 0x1902d0a
private def CAM:=BE 530309 0x1e90004f70a04
private def B2V:=BE 263555 0x47b86
private def B2W:=Kz (BE 664723 0xb82ffbc204312a1014f878491ed70161897556000a0) (llT 0x7c17fdf0a0a32068e8ec272361618eac05c0b92f5c00b22)
private def Bse:=llT 0x5e0bfef8505194b4361d7a3e126674f80b8712f56b202160
private def BnN:=llT 0x3e0bfef8505190347476157236163226c05c0b92f5c00b22
private def Bpm:=BE 668814 0x7e0c0c9c06fcbb849c838389f321800e
private def B6G:=BE 529040 0xf830fe44809c12e004ce02783874231403f
private def Act:=AjA 0x7c17fb07e0c0d443c7c06bf8d756320e04c582f5800de0
private def BSe:=BE 799633 0x38167273c408200093a009395011d8931c402940a807f
private def BPe:=BE 934802 0x8f059dc9c33c6060c8490812f922f0be027918236ee1403f81978
private def BPf:=BE 668812 0x1f830327023f26e920e04ca75800e
private def BB9:=BE 533643 0xf82049a4020fd58313d500e
private def BiG:=BE 799633 0x2f8a15281028ec0bd28c2890662a200015d930
private def Bvt:=BE 1070228 0x1df0e83a43780dd31cc9022d13193e8ae09f15820e0b213c06299c83
private def B6H:=BE 1066135 0x3c0bbec17f01780bd0deaa2703049e65f810ea9cbe303202bc2363e07baa36cc261
private def CIJ:=lly 0x1382ef3067870380e33b5149bc737cb2177131d81cc2dc4c10eab666ec24
private def BnO:=BE 1201302 0x9e0bbee083c04501140e322d56921e3a382725484ef1f0ea044c1bb1b8177539ed23
private def B2S:=BE 1070228 0x1df0e83a439805531cd0a214053cc64fa3382cc4a07d814859032883
private def B2T:=BE 533650 0x33fc102cc7b128779e50983301408f4e0
private def AwQ:=BE 664720 0x7e183260009bc0c03eb0164f8448029140
private def By3:=BE 795794 0x19ef80b01685c0dfa0422cb8e30780b81f27e6047a6a
private def CED:=llT 0x13cf08084a76b6801072326a084c0f92f5e023202860
private def BFE:=BE 930967 0x67bf017017437868660280812b2716323a02f03f12073361234e821
private def CNy:=BE 938903 0xb02bfb2d847850280e69015f7212482a00fe24b05b09e56d50a9542ec05f97c52
private def Bdm:=BE 669073 0x1f8180c4eaf08a3c0e011c81c0e13e320c001045
private def BKG:=BE 664720 0x7e183260008fe1023eb0164f8448029140
private def BUB:=BE 799889 0x27840425015f2e012022272004c0d9275c0222a60
private def B2U:=BE 664721 0xfc3064c057f701c6786840782e4fa960a0260
private def B6I:=BE 930966 0x280c7ff80f80f9801581014f372c5c7e33f03f8e02f0231c08d0a419048e5
private def B6J:=BE 398479 0x2031fe000097e78207719c440a8060
private def B2X:=BE 664977 0x7d962f0404216083f12882b023a041ae3410b8240
private def B6L:=BE 939156 0x23c167ec470678300c0a40910491020f48ae0eaa204727702922a00ee0
private def BVe:=BE 660629 0x7c167ce505e0280a200ea820f0212e4d12c3126d59602110b0
private def BAK:=llU 0xe059e8c9185f0502b2c7687489d06b444723f02f0a0102c1ad5d8a2
private def Bki:=BE 1196951 0x9f830f1f811c08edc1c0638bec5f22fe40f32dc97e01f94e08f2628f9f1417009f61e217a
private def Bpr:=Kz (BE 799637 0x1f830ffc70e640679966499c028b14e59807e9c1f6fcb10dd60d2) Bki
private def CN0:=Kz (llu 0x7f05ffc1fc38398b380c7c32f6e6ebe9e07e08301e6facbc314110) (BE 799638 0x5e0bff09e2043005580c7a64d93ab90984610508749d8708a2)
private def BZQ:=A9W 0x1c0b3c8e78404080009350031e165540984987080295a569
private def CEH:=BE 1070229 0x2f82cf5790c0ff0781ea2d816f384e778be6388b63f040c90ea810613e6186e0
private def BZR:=BE 1069974 0xbe0b3abd0c1fe1e0f00ae5b02dce27007e72fb1c8b67e10307143d448427d86370
private def ApR:=BE 1192598 0x63c16637c37917822822a4144097a04f4871270138ea0f6c2c394013400fb2001321c
private def CEI:=BE 1074070 0x4fc167fcbf0df86c1b021e68e600fcd2dc1ff7339437134250d5d180a4cfe64430
private def CN1:=BE 263559 0x19c08ec580b06
private def CN2:=BE 804239 0x9c1e059fb0addf08c53188070dc97e04e27e0fe2632
private def CN3:=Kz (BE 799637 0x1f830ffc70e6405fb12ecb92b80534e59be69c1f6fcb00de018d2) Bki
private def CIM:=BE 533398 0xf063f0c3e8017ef2008f599b98bac1e1e21f94f3c724e2
private def Bvx:=BE 394887 0x70cea0942a115c49
private def CIN:=BE 398988 0x3f0f00001294380202c0017154f
private def Bkj:=BE 939156 0x78167cc5b03f81c0755c2f1bc06bce348463793e07319827d7c002ce2
private def B2Y:=AVH 0x3c0b3cdc8dc1fc1c0ecf1f80d7b8d0c4c7e32f03f0909384fab0016e2
private def Bps:=Kz Act (BE 668564 0x1c0bf90fc3068540d3a035d1a74980e0a840427b803bd0)
private def A8b:=BE 664975 0xfc187ff06060e0609e93f608ba700f1604e292
private def BKI:=BE 799635 0x702ce4dcf102080024ec018e11b65084c27201cd275804f
private def Bkk:=BE 938900 0x4f82cff2f86f86834087987200fda5b07fb93906ca41ab9099f98210
private def Ai6:=BE 934805 0x1e059cdd1b87f0e0e047fce8dcbc13499f99783544e27e88023fe72
private def Bpt:=AxJ 0x1e059f1e46e0fe0e07531818ff3b8bc463f1198f826c49c27d544008fece2
private def BLV:=BE 664979 0x3c17fd03f060621e51283818b4c30f8078090a04e301cf
private def CAN:=BE 1069972 0x8f059e5ef9e381c50a25c107c91bc04f519318dba7382a36c548df902512b8
private def CEE:=BE 668566 0x3817f21f860d0a81a7404b9007e8d3a4c0705420213dcbc023d0
private def BUC:=BE 804239 0x27078167ec2b63c7314c6601c3725f80c27e0fe2532
private def BVd:=BE 1074329 0x24f4cf023fd8bb09a0341b9b32361102da4b104508e68d07340370121b41432944216b31a2
private def BCA:=BE 668816 0x216061f78202651d01af43caa04410575ab02a0
private def CEF:=BE 795789 0xbc6f830f3e0812694a06ff5973c63cf10e
private def Bsf:=BE 799634 0xe061e788114b73e035e997946190634198a8403bf0
private def CNz:=AjA 0x858187de0809947406bd0f1111c3a044510a569d714242
private def Bvv:=BE 533908 0x171f68080b8d61d3b890e35a180f850522805820ae58f
private def BiH:=BE 664461 0x11c0c3de2090b055cdc0c258897b007f
private def BXm:=Kz CN2 (BE 1070484 0x7808fd9fe370ae4fd35f8ae2fc670170e623c1384ef023c4bf05fc46112cf)
private def CS3:=BE 132740 0xa06812b
private def BCB:=BE 533389 0x23f063e082ed60abb7030ac457b007f
private def CEG:=BE 1336469 0x1f867782cf5c832c065832f02c058af216021fd94e613703dec384cb1b2f023e270cb69370
private def Bvw:=AvP 0x1f826f655e4c2c0c07e4d810fe56ce9363c10c939312108e
private def CS4:=BE 1340567 0x3ae2bbc0d7975df29f723ee17fc2f82f9c580af8218240205f117f060e80835c44dc0bf9cf765e6467
private def CIK:=BE 529555 0x109c137cb141f082043e4c4705b0670394c8282e
private def CAO:=RD (BE 1205656 0xba085d4d22d00df01a01a5d60361b64c1e220c7412307082488147090a1a023c0dc11407c69cf) (BE 1205656 0x17410ba9a45a01be034034bac06c36c983c4c0ac0e488e10460147090a1a023c0dc11407c69cf)
private def CYQ:=BE 668818 0xf826f656260fc181b38fa9f56d6eb828a7262408e
private def ATr:=BE 664464 0x238187bc412160ab9a605de5016225dc3007f
private def CIL:=Lm (BE 533654 0x16083f160f820558087e106b302c5061030f02caeb9f222) (BE 803734 0x17820fe5e1fc38380dff1338008e07e11cb82726385e1e77e9803ff472)
private def CYR:=BE 1467544 0xbd643e886e07bc2dc06fc1b036b1bf0dc7ba617c233c485f10312790ffa3e00df12c053e6b0849d773362
private def Bsg:=BE 804237 0xe0fb6be0bc4bc16fc84318c2b0ec08e283ec2
private def BZP:=BE 1205140 0x4be2509425f4282e0180b724027ce021d1231c2de92f05a1920f040a3504512
private theorem cert (c:Int.Internal.Linear.Context) (h:ugQ.present c Xo):False:=
 ugQ.WO c Xo (KA 25 (KA 86 (BE 398474 0x7800240abea0227504d) (ttO (KA 60 (KA 55 (BE 1196948 0x15f8f0f077d1809f0fe380973007fa5e0478111fcb98aa45501fe50f1b2) (KA 45 (KA 52 (BE 665221 0x7e13eb61c4411) (KM (BE 1070226 0x57c2a0a82be83016f3a7e727c145d04bc95e0b010cd3a29da28760) (KM (Aif 0x5f8180c0fe05bec8222339ec06731380bcbc860d0ea40062) (BE 926866 0x2fc30607f037e8a307b8b867c41e05e43e9806c46e4062)))) (BE 1197204 0x57e1e0f03be46031ee90fe0cfa2f011e0211fc5c62a88aa41f9885c362))) (KA 45 (KA 55 (tV (BE 533649 0xf82041fcd39063c087a0f93c71bc5eb84260) (tV (BE 930963 0xff060609fce9e42c85e7a2601f0211f4601511590062) (tV (BE 930963 0x4f80980984f9d01393c93a167010fa07b0214f0a43d13d1278a2) (tV (BE 1201300 0x53e02980a614f90c029814e53c94e047ea3bb3a068c6a05ec2243446011ab60) (Aif 0x27c241209f35009c9e49d058e021ea07b090a78290f47824f0a2))))) (tV (BE 1070226 0x57c2a0a82be83016f3a7e227e945d04bc95e0b010cd3a29da28760) (tV (BE 926865 0x2fc30607f037ea43ca2e7c41e05e43e9806c46e4062) (tV (AxJ 0xff0f0783fc84120139bc9ba1a4c4e021fa0a327f052288a88986cce2) (tV (AxJ 0x3fc3c1e0ff2106804e7f27e82c719b2c1362e08f052268b0dd160) (lly 0x3fc3c1e0ff2104804fe9f21a7c48021e4e1460217f0522889e899484e2)))))) Zu)) (KA 66 (llY 0x53c280a029e46084ef1bc06be6a60a0047929c0a4238d8453518582) (AeI 0x33c30180cf2208adc06bed502c0379338290dc4941c246f02)))) (KA 86 (KA 61 (KA 26 (BE 668811 0x7e0c0c9c0abfa4838389f5800e) (KA 71 (BE 664720 0x7e1832600d00ff823eb0164f8448029140) (KA 87 (ttL (BE 1069972 0x27c4fc4c263e0f00c4ea4f03dd04f118057383cee1433a1d8e570) (ttL (Kz (UX (KA 48 (ttM (ttO (BE 1340311 0x1b78dbe3686d124e09381218c13a9b702fca191f00fe5803f8e4ec179f70286dda91f450a793b0) (BE 934807 0x338ff1e1e3212020e0ea6605fa19f80ffe656ac0bc79d0221fa42f2b0)) (ttI (KA 88 (ttF (OU ddb (Lm (OS ddc (A9W 0x2799f0a0a03e000025d53d17a4aac4a51c4018990a300e)) (Zf (Rq (BE 398731 0x29b440400071c67d87a0f3) (BE 533389 0x180043f00ae325a63649094911029d0)) (KA 98 (KA 99 (ML (BE 1614996 0xeca5b30269c247e0918123189079a407bc43148e14dc2f130f13b6ae091c42189a5b1909b7a08221) (Mw (BE 1070229 0xc70da8be2300c0f19cd749bec8e2a19dcf66c79a1c96058be22be2887f1) (BE 1205397 0x1ba7f02be0ff83e07c639caf029e7b81ef050bf0a617bd2411ae1f8af142f05fc061))) (KA 100 (KM (BE 525456 0x283d3908083814f3a0c10305e71910d42b0) (KM (BE 664721 0x3e1190542b960c0fd093c0c79e0cf3e30c2654af0) (BE 664722 0x782fb8303e053f50cc0783e39f0637c4f11b0a70))) (Xu (QD (BE 930961 0x47b9a81a8479b38100ff4fa13a23397aa2a0e30a262aa83) ddd) (BE 263817 0x4203c151211b4603)))) (KM (BE 1209489 0x1fc30f82902901f014f76a1ca8e2a6043e8b8d4f1a611c22ea542a60) (KM (AeI 0x8590d863c2010b44c80afe888c1069c68e2847139cc4e0) (llH 0xfe24974b80c04f02008b0a6bf4572f8f0e6b9248887e83a2b009a7457c44b3))))))) (OU ddb (Sy (ttO (BE 1614999 0xd2782afc267e099813318007abc12fa00514ca023e478133184e75ad8b94098444789c8676b0e5f080a55f982642) (BE 1074327 0xcf05f85fc1702ebbc17a10e4e7a40698d71b67479c64779a20d457850e480a702e2)) (BE 939158 0x2607f06f0300c469be9d72d77d0b43f396b440aa0d891cb1d0a4d72d0923)))) ddi) (O4 ddj (ttF (OU ddk (ML ddl (KA 106 (Lm (BE 394632 0xf06a6d0464647a06) (KA 102 (BE 263568 0x46c0000c0000b0621e126000f093) (KA 104 (Rq (BE 398731 0x29a440400071c65e06a0f3) (BE 533388 0xd8117c02b8c9698d961924440af)) (KA 99 (BE 1049749 0x3789aa49e8980982798780b80ff37d0838330363735b24904925b0ab047d084491) (KA 103 (BE 263311 0xc0b50003082158043e621a6680ff) (Xu (QD (BE 930961 0x527b8e80e82799b8100ff27a8ae34fa4280810a54a83) ddd) (BE 795792 0x1f0c0549bb6703be5ea62d113831401b47d8a9370))))))) (llT 0x1b812f8e0bc10104c8191a6473d4458904d4acd09795d447c6)))) (OU ddk (Sy (ATA 0xfc3f87070b0300030329f95e4bf8b8176601fe5c2a578114e2a0) (BE 529559 0x1c3e104304276a5e4f78a36ba46780a67184e22bca6))))))) (ttM (O4 (BE 398736 0x2c1e000060418cbb804603914716008) (llu 0x2713e24244404044d6406f93872300ef605689c5a50021383452b0)) (ttD (KA 68 (BE 1205396 0x75c36f0d81b04eb03ac0406204ca75997606bcf25aa744787b01130e9a713a0) (KA 68 (KA 88 (KA 109 (KA 89 (RD (OU ddm (KM (BE 934808 0x67812f617e1c1fc383b33c318726d0ee9e9480aee54e02ffadb929566ee15e9aaf0) (KM (BE 1471384 0x129e04f8ef849f067e1983364a7849e4d3c954e34f7bef49d404f880cc907c05fce45fe9fe626494fbdc1608d0) (llU 0x209e053d42a0502f54e8634b5fd7cde3515815cc01b9f86c3e7aeca2)))) (KA 110 (OU (BE 1340568 0x31702e0ce027ffc0a3c26f84d04d19f133215f1c613cad8d285c8618d026b4a009b92712fbc1835a2) (ttN (ML (BE 1340312 0x84e33857014e5bc41f1042099f256847cfb12d3bd806714c3020b69fc08083a2e468c06714449c212) (BE 529812 0xb096a0400038e34ebc1630571c201020c08a34a1)) (OS (AVH 0x1cc59c097998386bc2814300684cc11fb80c7e84712b27130c8ec44a0) (KA 102 (llV 0x12c6e697c48e609827c2c0b053d96e97593a695013c1cc91c5a4641e15284b0) (ttz (Xu (QD (BE 533646 0xf78101e6b02bf9422551c681dcc10e) ddd) (BE 939155 0xe61660335d3aec802008e71304067e255b322672f972b450b8520)) (BE 132741 0x41bc780ac)))))) (OU ddm (KA 91 (Xu (QD ddn ddd) (BE 1205650 0x45e32782805171d02fe022a73e539d4d58c728908e70ea07a212222e5b03)) (ttz (BE 800145 0x23940518d01c07e3aae729921159a8a8d84bc4bc8c4469) (BE 939411 0x2dcb206c17f01c038610ac9ff97e236853471f198510563b995212c0)))))) (ttE (KA 99 (X9 (ttP (Mw (ML (BE 935315 0x2c9b013c0fe07f0380e188e7e33f910e6038dfe300fc270a2dea63) (BE 1070484 0x23e93b80de06f83e00c0188718df52b81c21caaf823e2e04f01e1dc127c51e1)) (OU (BE 1475989 0x3249cf0157c111e08bf04581161910e88e344f822784cc743021c107041ca22f13b85282faa000c2) (BE 1475734 0x64a73c0abe111e117e11608b1911d11cd13c087a2782278199d0c10e107083a88bc9dc528203fea80062))) (Mw (ML (BE 931220 0x1748b813c0fe07f070386473f19fc900866071bfc6031f170a2dea63) (BE 1070485 0x11f49dc06f037c1f00600c438c6fa95c0e01c19caaf823e2e04f01e1dc127c51e1)) (OU (BE 1475734 0xc94e78157c223c22fc22c1163223a239a27810f44f133019990c10e107083a88bc9dc528203fea80062) (BE 1475735 0xc94e78157c223c22fc22c1163223a239a27810f44f044f033019990c10e107083a88bc9dc528203fea80062)))) (NK (KA 101 (KA 105 (llQ 0x28c84fc9904e4c0c07d4178883ab809f919b63e0dca38f19b3e961) (BE 668567 0x3ab009f4572408700af419006035c9d3a4c9070e2c27ad0a94)) (ATT 0x61b4a30560a070281409d84640b1102d56027e83f32f0a65ac546a4ece23)) (BE 398480 0x53038f80064701af8e39a072f5ac3))) (KA 94 (Lm (OS (BE 1340564 0x43fa53d5f867f84f04f18f01f090f047eb80fc7ad073c49f90f21e0f3229f03e8be0) (BE 938901 0x2e011d3c2c4e330984fb4faf018e2014f714f1feafc9c442ff11d8896570)) (KA 95 (KA 100 (ttF (KA 54 (lly 0x19c0fcfc05f06030782c16171380afe15066e352b0588fca3f104423f0) (BE 664726 0xf84e9a0f03c3f04085f021efbe5869eb9408ef16c65812ca70)) (OU (BE 1209492 0xdc15d04429387f037e06c06c618f207dc043fba4790029b8878a038926b20802) (NK (llC 0x1694b41191a180c1eae03888421d1dd5c98603da88549c70ef6a4a04e2a0) (BE 656533 0xaa04ee370183c0201b680cee93a233cda053da247aad812250)))) (KM (BE 398479 0x416780002bf8a0aa0727591d8270) (KM (BE 398483 0x13120003d007fc282a81c9c438e09680190) (Mw (BE 939160 0xb80634f458263380e0f9a6328c6b5944bd81e0e9a03782e1682ad56b00122) (BE 1049751 0x7f49744704b18711301304f64b367333ba752980232705362632735f11b87f61f0132))))) (BE 394630 0xf17c1e066306))) (KM (BE 398479 0x3e780002df820aa072718e4982b0) (KM (BE 668823 0x3233707e0c0c2c0d0c05fc1d8b83ab81f27c584078f838c1570) (BE 799895 0xda176e12604c27d31c013f494e09c1dc802706e5bc78504da51a111430))))) (Sy (BE 803995 0x7012ff0381787f070385c0e332583c468f179c169ebc0bca78f840363f058c0be0) (BE 398483 0x41042000f4044445013f5a822b18cb0a0)))) (ttE (X9 (BE 529297 0x16053ac1c80077501271de8212593b005f2b) (KM (BE 1209236 0x1403809fb601423f08c11b03024e8ca384b306d1c2c923e669ac034015cd9470) (KM (BE 934805 0x161e027ec2c27c58583ab8127b22f076dd8bc1da5f367c1045e02b978) (Zf (Rq (BE 803989 0x2c1ea901a24320904f571811006fe449c209b9a41227e3e347370) (BE 664975 0x1603d49814b0e7093e1e12e2740e89706f4c0)) (ttN (Mw (ML (BE 1606550 0x1e8818f80bf7800fd19619ea1f7e3ec3eccf8b1d0922cf0a06bd087d99b9785c63ade00fbd5093cd407f577b) (AXt 0x7ca62f029d14103eaef400479f4f69609afc2e974a85d613813e59)) (llV 0x2e1e81bed27b83a1a82a0af5da2ab57551566570a33d8942581bcebc53d2ae)) (BE 656533 0x98a70505128142f21415ac097ac232105834b628331adcc590)))))) (KM (BE 938902 0x586c04fb385847840219ad1008f1488097470d00af10892395f680420d60510) (KM (BE 939161 0x5c0ae04fe60b823c10041aa68a22489c0a470aaa208891c6e1005004091d00200a20) (RD (OU ddo (BE 398485 0x7814f04001d5e16bc24995a079824dc619ed82)) (OU ddo (BE 533653 0xf029e04000cba253c2689a320d28127850a75b02))))))) (Mw (NK (ttE (BE 1205400 0x9f0ac12f84a0942d01a11e5541d88e076a6ca3349769449808f024c5e022a179247760) (BE 1205146 0x36027cc717865e320c8580609303517028d3c05180af4809f39f484f819e0a33203023b4a15b008e518)) (llZ 0x1302f8678300c0e81a10cb70547501af88f2910120688605810333aa0)) (OU (BE 1205397 0x75c36f0d81b05702e0101881329d665d810f2ee4f25aa744787b028b0e9a713a0) (BE 533647 0x1e1f04084001cd8e010f81375656a0e)))) (ttI (KA 88 (KA 89 (ttF (KA 112 (OU ddb (Lm (O4 (BE 1066133 0x23811f6781ac24e0cf0578502882b111f5a88ee3256c824677167891c8ea933) (BE 1066134 0x6023f07051d82c05f0402045e22341d19eb0e79219f104106280289b8482a69)) (KA 113 (ttE (Mw (NK (BE 656534 0x1106816f49940a1702012566b462e145b212a08940a318ea530b0) (BE 804245 0x4e0436d03c2601806e0300c9d0f449164fd0d0a4c03160a74570b40)) (BE 1336216 0x2ee0c37c04fb330aec4bf025c0976911e85740a744e11390da9012f627807e9fc12f5694f5019c3229a382)) (BE 656532 0x192a04bc2630183cce2aebadd0adb750add60b358984aee9)) (ML (BE 1074323 0x1781de0df0340691b37696d4324d01a56d86dcea1623fc56f41549d3) (KA 114 (KA 105 (KA 110 (Xu ddp (BE 926865 0xaa03231285f91e2be8810079e62f9d42950eb0f921813f)) (Xu ddp (BE 787857 0x2314c488c200402c62c335186c46ca8a18625c4b9032229))) (Sy (BE 668816 0xc047f83f0606b60e8e2ee43e37690d764de0) (X9 (Rq (BE 529555 0x16d700c000f4b0aee398708211d8e559182) ddq) (KA 115 (KA 110 (BE 800149 0x144a234e81405eb2e83e22e7631519b1b10d100580c14020c50082) (Rq (BE 529555 0xc5b5c030003d2c2bb8e61c221d8e559182) ddq)) (llC 0x1383854c86047e4260307a900e84f2772e99b99592783892cb81c24b09b025fa2))))) (BE 1074326 0x16f0b41780c7a5c5b03606f90c7952ffa44cd17c82b70dcd00201c615b8a27b7b282)))))) (OU (BE 1205397 0x1a80bf91e0b7855e1502a1a272dc79472935e4605455d504111605591624a52b5b02) (X9 (BE 800145 0x4f72e1e00000850cea326c6200333cf15193817999543) (Lm (O4 (BE 803730 0x13ddf023f785e1f8de3c04050c57821fbc08f33f6a064f4f3) (BE 795798 0x87808fd348100b820422c51a9a3f59d290f7440c88231120854880ff)) (ML (BE 1066134 0x1c02fe6305583fc3c1e3439545ce3f074ba7403f563867d8b662b262a4a90a142) (KA 102 (NK (BE 787352 0x31f37c021cc060cc321940872aed794011f2007f692c501cb2895e60507812eb8) (BE 939155 0x8272eabfbb1380e03baa5af47d01af28da4d2dba3771713aa08ba0)) (KM (BE 1340564 0x14d253ef3863833824f8490495e74b350c516f224e07deaf8cbf98c15f52811270) (KM (BE 803986 0x1a5d762b07f0703aed2e023e03f1781cd40d3b409d5e0) (KA 116 (KA 101 (BE 529808 0x43153e04078cf03a830386b50201130e) (KA 114 (BE 533906 0xc1cbc0cf404079b372829e2c079a1b02f102c0) (BE 533654 0x30bd72e021e8103c0a7dea35cd6581e2b7c18904cc3bd4022))) (BE 525709 0xe3349e0dd6a2358dce6243381e203)))))))))) (KA 54 (OU ddb (BE 533651 0x30bc7060f9fdb0bddeeb2451de78087e14b5ce261)) (Sy (BE 132742 0x2f0e04390ca) (BE 1066136 0x35c097886c3e0f01fd4d68a01fc4fcafe84f5c1e4cfc67715fba4c12665f11b8e2c6a5e2)))) (ttE (Sy (ATT 0x2c0e0f07f070385c0e8707afd44771fabc0fca78b8483e3f058c8be0) (KA 114 (KA 110 (BE 1209496 0x1f1eb014f9606e24e04e04fee7ae78b79cd2fb84b9c782783f8a6f10e13417e3de43430e17e0) (KA 99 (ttP (Mw (BE 1074328 0x19f4cf95b833c3f0ae05c0bfa7c17aef15e52c0b311e2b9d305e0dc5af18c2505b6b61) (BE 263812 0xf9c50031)) (Mw (BE 1074329 0xcfa67cadc19e1f85702e05fd3e0bd778af2960580b2d1e2b9d305e0dc5af18c2505b6b61) (BE 263813 0xf9c5000030))) (Lm (ATT 0xd4582c2e1904827c8853da7a24a715e3284e13cb78b84829d1464211430) (KA 100 (BE 398482 0x102e8003dd7016f511c0822718c418290) (ttP (Mw (BE 935064 0x5e06830139b81c07f420f5f8aca40451b8998b92c7e03f1d055afac0122) (BE 263812 0xf9c50031)) (Mw (BE 935065 0xbc0d06027370380fe841ebf15948080449b8998b92c7e03f1d055afac0122) (BE 263813 0xf9c5000030))))))) (BE 398740 0x2c40810400075009759431c0408561862c140))) (KM (BE 398483 0x40e1e1e0002e0f0e3449012f7b81d3ceb0a0) (KM (BE 803991 0x4e0bc3c1fc1c0eb700fff382bc1e174781f96f1f0807c7e031809c5e0) (BE 398739 0x408104000750fa501431c0408561862c140))))) ddi) (RD (OU ddk (KM (BE 1471642 0x37014f55f0a5f014b014b12ff02ff29603642af1a68a63a652890406622a7020f94e03622e11c7036f96e5d021ff0) (KM (BE 1479835 0x241814f72f0b6f05b016c1a3828e21e82404e586a48a90db1546ea2c89414276141a0ea25d857204a33208066448354d0a5e0) (KA 109 (BE 1340566 0x2ff02defc05c05c0fd45fcc1ab07a98369e32e25e2326e341fc48fc91f8e70e400825ff85e0) (Rq (OS ddc (BE 935316 0x501ca474c81e0781e0378cfc2620ae019a096297117856c200a5a006)) (BE 529807 0x80752e70c20a394314f19627822258375)))))) (OU ddk (KA 65 (NK (BE 533651 0xc1f04085028418f0e031f8f560596147006e0) ddr) (OS ddc (O4 ddj (ML ddl (KA 110 (ttE (ttG (X9 (BE 1922 0x26a0) (Mw (ttN dds (KA 103 ddt (Zf (Rq (BE 529550 0x4161ee081e67067e92991c5269b002) (BE 529293 0x3801373d30e663a484a488814f0)) ddu))) (BE 263814 0xf3c1c511c21d))) (X9 (BE 1922 0x26a0) (Mw (ttJ (ttN dds (KA 103 ddt (Zf (KA 102 (BE 918677 0x29876a760f89f03e1fc8102761fc8d4471f91a0fc3195f17422058f770) (KA 116 (KA 114 (NK (BE 529557 0x38c047ca82079c524749d4a39d202c26204553c70) (llU 0x7774f62a502817b274b1d809fa1ac7e661082c1e110335700a109e0)) (BE 668568 0x38fea9755c08760c1f4005baf51f00afc7a3221c18e0b6d009fc5852)) (KA 101 (QD (BE 533650 0x9ef0203cd6057deaab1e900b09880c9814f20) (BE 394886 0x11047e4b145820)) (KM (BE 398479 0x2077807ff80002bf8a0aa07275ac270) (KM (BE 656532 0x3828e5e18900813a0f24087b09204818a4364f56da002340) (BE 394638 0xe4e06760fe646865066567198062)))))) ddu))) (BE 263812 0xfd002806)) (BE 263813 0xf3c711c21d)))) (Rq (lly 0x3a9de48c3c05e05e15e6be26487582c847b4119acb4488c66c542d6ae9) (BE 668817 0x1d4b813f682a7c1f466c74124e27c2525c2f505e9))) (KA 106 (KA 102 (BE 263569 0x2360000600005ab44498020458418f) (KA 99 (Mw (BE 803988 0x8cf4cfeec2000018c4cae6ed0571e9bf9a1290489c46023fe1) (BE 1066132 0x68e8bd3706f8683483764d814f5b82de1c545120addf403726392e4cb69aa)) (Rq (BE 529294 0x89c05f841ece0cfa54d1ca5a65802) (Xu (QD ddn ddd) (BE 394126 0x52e707dd2418250d44b90058))))) (BE 664981 0xb8d792e0bc101030103808a5bb141d3c090cb0408085923)))))))))))) (Wj (KA 120 (OS (A9W 0x17e9f814f21a0a05e040425c8f98023f37100005c3095ad29f9) (BE 398480 0x82a702de000e7140c3c182c9c43559c1)) (ttN (Lm (O4 (BE 263815 0x40dcc24d1d2a40) (BE 1074071 0x10e01fbe59808f53c8421087a184b164a901df711e015e53428739942b6234e408465842)) (Xu (QD (BE 1340311 0x5f22601dd0fa3a99432821f4505188931c03fd79919dc4dd8411e2104c6b44006904b0e2) ddd) ddv)) (BE 132229 0x4435f8020))) (OS ddc (AvP 0xfc107ff0e0e3204ffd444584f84f0402214553bf02180930)))))) (UX (ttI (BE 533392 0x78f8411001db023f8ae5d41ab60015e3) ddw) (ttI (RD (OU ddx (NK (KA 53 (ttE (TK ddA (TK (BE 1340569 0x79e133c2602605b81b89594f386d1ed4d0302a426b2608d42bbca818ed11770ae22ce241c1dfcd038da0) (KA 54 (BE 1069974 0x1071df1d0e8c4222630954180ef7f15725f44009e64f8afe608be264b1e82fc09f) (ttJ (X9 (BE 398481 0x38780024d7794047e171b0842825ae7) (jB (Wj (QD ddB (BE 1196951 0x13eda7033f5fa479f0f08bd86f8470666013da706233e05840fc9ae869847811d380af30)) (KM (llU 0x23047efc3f8381c3e0f1197c26831980d009f059002a8b08244f60) ddC)) (ttD (BE 1074072 0xdf029cf13c0f0fd7741c1f37c027d3c0e33b04a10167d8b1cf615225c7e778be021cf2) (Zf (ttG (KA 105 ddD (BE 918680 0x3fe2e4c408f9112204423b0b31008cd1c7309e44f6599e3ce04d0b0470c259d586112)) (KA 105 ddD (KA 113 (BE 803991 0x13cb3756047d42a0502fa2058ed1642628d0b30b00bc1594f5a3e8086a2) (KA 125 (ATT 0x43194a347014f30980c1e631881c6e99e52d52ac17612400781d95979862) (Xu ddE (BE 533655 0xc280f7bd1e28103eb063d2f24c31e5056481e17504b7ba22)))))) (BE 799897 0xb81afe8e1e0e07f4c07ccfcb7061a606a3e1565826c8983f0ae4bc8095bb77))))) ddF)))) (TK ddA (TK (BE 1340569 0x79e133c2602605b81b89594f386d1ed4cd702a426b2608d42bbca818ed11770ae22ce241c1dfcd038da0) (KA 54 (BE 1069974 0x20e3be3a1d188444c612a8301de615725f44009e64f8afe608be264b1e82fc09f) (ttJ (ML (BE 1340056 0x3af36f9b46d2bc2f0246309c0173ae03b768700667c013b6577959d1c4fcc5dc768f9ee145812dd8) (KA 124 (BE 1073814 0x3f609787990c843e1c1e15014ef45806e4801e87574599800f34367128371468066ba) (jB (Wj (QD ddB (BE 930711 0x18085ab819f7f47c9020de02bf066c027a7862278294625e8560f8e40057b0)) (KM (BE 934810 0x11e2b411fff1be34345fc3fa357f26e0239bbb0f1263009ecf596c0bdd8995b502b178) ddC)) (ttD (BE 1069977 0x6f814ef1783c0ff4df0e1f3f804f9f838e184a20599dcb1c1dcec5c49707f65f3f010ef2) (Zf (KA 122 (BE 525456 0x80cfac18981879bb0823f69307072b1633eb0) (Xm (Rq (BE 799895 0x10053fa7070301bd501b3372dcb370d0549609134e13cb858d3ba34c2) (Xu ddE (BE 935057 0x10fcea5f47f45fa3197f3796980a06372e0a193382f811f877))) (Lm (BE 398739 0x4370808000e9030ed05080dc1e272b9e340) (BE 800149 0x1081064f6c2a0d0280bd65c65f54380d1098980bc13c4dca9ce9c942)))) (BE 799897 0xb81afe8e1e0e07f4c07ccfcaf061a606a3e1565826c8983f0ae4bc8095bb77)))))) ddF))))) (BE 533650 0x1f04093015fc605523c29d060c4f34297106)) (BE 533400 0x78f841182008f866ba9ea00574b4444f07c041d71db0))) (OU ddx (NK (ML ddG (Mw (jB (KA 88 (Xu (QD (BE 939154 0x27bb80e0279ec01014fb94aa48e6620ea04f12820c0a49802e) ddd) (llU 0x1803dedcfc06160301b9c98406334c75852751238d184718041547c60)) ddH) (KA 103 (BE 525714 0x1e0e020101c0c06099c463a02821c1e230c0ddc20) (KA 104 (OS (BE 1475987 0x5e77de7826fc13604d884760191579dc6628612ec26a8c8009c7873c28305340350f8cf) (Zf (KA 105 (BE 525454 0x382b84b8101039a833f62d231836e10) (BE 656789 0x1f16c4a1280a0ba84058d69fc2a3604a0f8ce2502e0c8be5630a2)) (BE 664981 0x69f23070301f5201e33d2bc131e0e02e381414415897081aaf))) (BE 1070482 0xb3c9ce06fc3e02c0581f12ea17cd022020c2738d6226f80ae39f811f4)))) (BE 1070229 0x5f85fc2e0b85605849e07297f9e5f008f0426c28f0239f04470792e03b813f))) (llC 0x9c37c341a190488cb202f32f9728a8bccdda47602b110258592800d2f0)))) (KA 53 (Mw (NK (KA 35 (ML ddI (Qj ddJ (Qj ddK (BE 1410 0x9e)))) (TK (ML ddI ddL) (TK (ML ddI (Qj ddJ (Qj ddK ddM))) (KA 54 (ML ddI (Qj ddJ (Qj ddM (BE 668566 0xc3860c17860c5bc4047c08019d37ca75388441b17abeae023c6)))) (ttP (X9 (BE 263813 0x30010c01f) Bpn) (X9 (BE 263811 0x10c01f) Bpn)))))) ddr) (OU ddk BVb)) (OU ddk (ttP (ML ddI (Mw (Qj ddJ (Qj (KA 48 (BE 263559 0xec4009e9) (BE 263558 0x8ec4009e9)) (BE 668821 0xc1c18181783030b6c404be3133e29ca7082206c2f2bd57886))) (ASY 0x9c5e2040e08844a79302be806fe342f74a0261a2ae007f))) (ML ddI (KA 102 (BE 533905 0xcff810105010764430b19030309e1434806) (jB (KA 88 (OS (BE 398223 0x23f0f0008036011f80470c055007f) (KA 115 (NK (KA 128 (QD (BE 1074581 0xd8117e1e7c80c808780a00a054e045820120120cd46b014017405d84802e20d44b8f) (llR 0x43733815f9faec3304c13fa6809e64fd08421722e5493220813e1231580fea9b960ca1)) (llU 0x1e051ea1502817d102c76d60b05909cf4247902f06229c35948b58a2)) (BE 669076 0xa3afbe0b0180fa981c3e8a2386c6a09078138b8a9a50641)) (BE 931221 0x10787d2f8980c01f020103d9210e24008664f320385c02f3089c84b0e0))) ddH) (Mw (O4 (BE 132741 0x4e9c70266) (Rq (ASY 0x1f013d870c182f6de2025c1858d16660df1fae33b7c07f) (BE 935314 0x6fe63d2e0b80e01f93c5349c2a01c7a1e5c6ea2870178efc0bf4))) (BE 1340567 0x35fe6be17fc2f82f90af80f29af029e88083c039c6098f8917141e1c9cd1492f07f12f0af210790e5))))))))))) (ttI (RD (OU V6 (ttM (BE 664725 0x60fc30630ebb2862cd1a1507836080032a7aa6398b0) (ttD (Sy (BE 1340570 0xf5814f4ce103c2002005c81c80301680d83d1099d1b5136a2cd557b9086fa0889786980cea11223f56e2520) (BE 803736 0xfc0a7313030f5f410700bee33ecb6189f0af00fd3852ec5c644157b1232)) (Wj (Xu (Lm (OS (BE 660111 0xfda92c2cbc895c156c808c95711ab00b9a03f) (BE 1196953 0x7b97be1720b9173a9030c3a1ee03ffa98057f576434a663bb080617780be3da0539e7441da)) (QD (BE 1336474 0x2b733f210684dc09b833f238059c0b0aa381cb94552e336a25a10782f305c02827584643221f12d3582) ddd)) ddv) (O4 ddj (ttz Bpo BPg)))))) (OU V6 (NK (KA 129 (KA 48 (BE 803991 0x4b0de0c060f83c2264a163b4cf59161f07a153f819830644fce5d60) (UX (ttD (ML (BE 1205143 0x1c053d4313f89c2716c1b0100810229425d008ee809f0529134c3c7b40b08113810501ffe3) (ttN (BE 1074329 0x20e5ef02bff81702e0fcaf75bc6d75ec77f878fd8d7e2b82fe6509f61372a41135752e0111521) (Rq (BE 935064 0x9fb29d0e8340df4c0373379b292a4701d42d85191f89e89056e6424e0c16b0) (BE 398733 0x119afd0a603289c0e2506c4140)))) (Wj (ttE (ttG (ttJ (Xu (Mw (Lm (OS (BE 939158 0x33c422085605817c0200a6e3baae52b524564286005817c2825b593ae0) (BE 398734 0x9b8e40001c71605bf8202c4e106af)) (QD (BE 1340311 0x1b808fb7f56d0a7829e1bfa4829d56807f2bf55804f12686f2b3801dc048d3f1dd20005f320b44818) ddd)) (BE 1205398 0x1700ff87d2f09e03c1f88319635da586b25e0e90511b09bee4b83e33c3bb870962)) BXl) BGT) (ttJ (O4 (BE 1070235 0x137a67814f08560580be010048673002e3baae860e06258ac8c17405f023927d623b958028ee0) (Xm (Xu (QD (BE 1344917 0x85292588de7d4035008de213033c0391491c600828346ea9c012e80281c260ad1270b6800ec2) ddd) BXl) (X9 (BE 394887 0x72bbedc073082e05) (Mw (A7f 0x507020f40405e5868ea28695368e8a0981707c482b5e627a0) (BE 394886 0x395df68b1c281d))))) BGT)) (ttJ (Xu (Lm (llQ 0x1c27d282817cf09732f27c1ba31e6274435e17c30578c1afc8120) (QD (BE 1205401 0x6a047f27912686e81ba127922036c132c81cd19933418a4258c195e0af8181ddc3b215f6681708e0) ddd)) BXl) BGT)) (O4 ddj (ttz Bpo BPg)))) (UX (BE 1205143 0x1c053d4313f89c2716c1b0100810229425d008ee809f0529134e3c6b40b08113810501ffe3) (KA 53 (ttJ (KA 63 (TK (ML ddG ddy) (TK (BE 398484 0x2053ee1e0002011046e701cf8ad0070b49355a20) (ttF (ttz (ML ddG (jB (KA 116 (KA 121 (KA 130 (BE 533648 0x16d811fe1c183e1020bd9019f6cd64003be48) (O4 (BE 398729 0x3b7f8ea71d8072c612) (BE 668815 0xa65451043fc3c1c1f9becc067db2c6af106fe46))) (KA 131 (QD (BE 669071 0x1c1a2e75f3d0280f8d70b7003498da00c5c06) (BE 533896 0x33af6fa5e6dc0f0c12)) (BE 803986 0x2fcb7059ebe3c7e0ae865b1c9400e57109fc0dc1b9312300ff))) (BE 1070233 0x9973eddf039eff1380e0f808e047377a1fc1e35f9a7c0ff4f1243b210c5f798d7e681b495e0)) (ttD (BE 799642 0x7e053b160c0fd3f0873bee788b22d3ac4ce95e0f9e2c93852cb9e60033b2) (Zf (KA 124 (BE 1344661 0x7390ca024f8fe1ae0d7047f21705b80dc03ff3d4669080238dcba23868cc781a72119e3c88e2) (KA 105 (BE 664725 0x1784e30e0c0f9e6418cf3c03fc03f298e202a5b0159af0) (ttK (Xm (BE 1340568 0x23f09e45ff85c047cb84b80b82fa8cb82f32f369f328510510037edb9c4d38a092260be9de79e42e2) (llC 0x8e9ecb011ff0f83c0fe8e62f62fa5314a88d558dc840439702f403f80c762)) (Rq (llV 0xee047f679a761d8360dfa681bd9bc64420dac433d529f1985dce03b7581e7d362) (BE 930960 0x27c0cfaf827f3f3454540e3172571e13526f05f35f5673f7))))) (BE 664727 0x17e3ef461c181f6c680f33c09f807551ba38a0a660d72041e77))))) (BE 934809 0xfc5f8b0b00bfe05ecbe38057136037ae67e6ca864ec3c0c7c90adac09f178)) (KM (BE 803988 0x3f0fe0e070f83c465f0998c03fc13e0b2005d160f0028cd60) (KM (BE 803737 0x5e3f870700bf6264be37015c4d98c938f1b26193b04e0c5c90ad8c13ef0) (X9 (BE 938906 0xde37c341a210091d76133cf6509b81599d1409116734e28332c8552e1d012f30) (jB (Wj (QD (llH 0x1a5880efabdc8204105799ce367da8c33182223827c628b80b60f0c1d6e830c62) (BE 934807 0x5ed5c0cfbfbe22020de02bb8b923b304f015e4e94cec0c4bd5279b9a008f30)) (BE 668824 0x2e7381ff7c68282fae19d970ea2389fc1f17e1838387890999851570)) (ttD (BE 1074072 0xff029cf13c0f0fd7f41d27f27e02bce7a2980393e1d8afcb9c7889f0f9de2f986019cf2) (Zf (KA 124 (BE 1606551 0x87c826a824eaff041f041f0aff42e16e020f029f3d4cc0278402390cfc21dce79238955f1e098be11803f8f4117a) (Xm (BE 799896 0xbc291dcb014f212020e6233fddd4e99f5003e4c443ec1f8c1b4f393422) (KA 132 (Rq (BE 939160 0xe8b922029f34c43906419f88ec8e03fd0608abc21c55c941533f81eca9c902f9ebd322) (BE 800142 0x9e4ea2fbb640a04e1b0003c26e05e37ed3e7)) (BE 939160 0x9775f5180aff114e2701c1f1dcc9e2aecae03fd462891ca2280642601e56d05084e630)))) (BE 1074329 0x39fa75de8bc3782f05fd931ae1dcfba8d1a465c52f0b38a5caa0b4c9b04e38f90822cfa77)))))))))) (ML ddG (Xm (BE 934808 0x7e07ff828287a1af839b804f7f708cc01e662618ed159938da3abfe32) (KM (llR 0x5b097848120d816124b640d206005b010da620002000ba0e82030146119b60) (KM (BE 533905 0x17b03e0404b120c02c0cac068965c5c0c7c0) (jB (KA 133 (BE 668824 0x28e179180f7b0b0303e0000047db92529e0616780842f27c88973aae0) (Wj (QD (Aif 0x6978077dfdcbc0bc1fccfc13798bc0be2e84307f0a0dfaa1c30c03a0) (BE 263814 0xd99c9591721)) (llC 0x2c69e04607bd1c7c1e07fa841bcb158c023f2f43b87683856c984eec5e2c53f0))) (Rq (llC 0x82680a7ca743a0d037813ff4930846e0523a42534308125b543330d853d183a0) (BE 800142 0x4f27517dda6050281384c32226e05e37ed3e7)))))))) (BE 1209242 0x1e31678580b071062202be02b9d7009ef7d7a548293523b22ad02168054c2e17a21418d70003bd70)) (BE 669075 0x4e0bc10080701102214cc9ca834aa1f260098188a86830f))))) (KA 48 (llZ 0x7c0a7d7c3e018061b82e139aeeef5e89a6083ade813cbe2b8dc0121e5) (BE 394380 0x308ffd49173a419306a00279))) (BE 398480 0x41e001604701af0ea814a59a2120)))) (RD (KA 54 (OU ddk (BE 787606 0x5c2f0340d07cef62c5384cdb21886a054186c330045f1344816f491)) (ttM (BE 1201305 0x2e08fc047011c4c0301075bae22a45f388ee12a08f03bc240280fb523d45f16848050c6b0) (KA 35 (BE 398485 0x41e000200331ce4011f81c070200a1041245) (UX (ttD (ML ddl (OS ddc (Rq (llC 0x3a91e641e0f0781bccfc4c88eb10a4d24032a59489118ad89052e44203) (BE 664978 0x1ea5e7a6f8a24d3c0202061ae27c1289705e5098103)))) (OS ddc (Wj (ML (BE 533396 0x17015ee053bca083de4b7811f421bb841c347b55763) (Mw (Xu (Lm (BE 799634 0xe27e50a0bd97bc03ff22027cb712e23822bd914a00077) (QD (BE 1471643 0x777337959213481348337913023180f0bb1ac0f747719cf908298e48119148d5422983fb8084843051782f1020a2980ff) ddd)) ddv) (A7f 0x2fabc0a7be2c0c0f9f12e7c047d0eb58285735c4878391f3694143))) (KA 65 (BE 803988 0xd05f070381c7e66359ec44d21ea0c260c123111b9ac4a5) (KM (BE 804244 0x5e0be050141b02c2116c1310c73080f50340b3d40e290201240) (KM (BE 938906 0xfe3fc3c1e270391d7e37008f73b8087092f838047a97cee0f38010ae37079045a570) (BE 398479 0x2c0ffb880039cd0c901bfa62740e658))))))) (UX ddw (Sy (BE 533399 0x187c2088000474300bf8e021c3c444f0580004dd71db0) (ML ddI (KA 53 (ttJ (Xm (BE 1475482 0x5fe07fdf82382385f983813adf82f805f5f15df724b1c41e4340066863a614eecd972f8bba35aaffe1712f0) (Rq (OS ddc (BE 533647 0xa7ae60c081735b0055e05a5b2c2d36ba7)) (OS (BE 800147 0x151da7b82f8281417607612e673e62153105181e829898c44ec7) (KA 65 (BE 1069975 0x21e027d3c9c0e1f0f87c023a9c3d6bf5e33f5c6515c9437f5722bb3aa2ba27816ef0) (jB (oH (Wj (QD (BE 660879 0x3e1f39602c0f8d72c754aada550183b983c6) ddR) (BE 398478 0xec0ffb880039cd34b01ff89e2658)) (BE 263566 0x11843c04000c6b52b68c1fa20)) (BE 529803 0x4c95177381e342681a37b4e7)))))) (BE 803736 0x1b89e18181c303065b40c02f98bf60b0c07e3011dc1406af1a007730)) (ASY 0x9c5e2040e08844a793025e8067a7caf74a0261a2ae007f))))))))) (KA 54 (OU ddk (KA 48 A6l (BE 669075 0x4e0bc10080701102214cc9c68b47a1f260098188a86830f))) (OU ddk (ttM (BE 1205400 0x2e08fc2304611803008396e5ca29af1ae35d44781de0900501f6a47ade1342200a1ea0) (KA 35 (BE 398485 0x83c0004006639d4a0e0780200a1041245) (UX (Mw (KA 63 (Sy (BE 398481 0x1078005815c3010f0ea814a59a2120) (OS ddc (ttD (ML ddl (ttN (BE 934810 0x11d37814e626061ea6f041c01f9bb4729f9d4c5a1f0c047b8233082a40aeb004f43d1) (Rq (lly 0x5b57e49c49c09c27ccdda416bb738c8a46672c32b0c389059e482a22f0) (BE 533903 0x335f1c8c6c57880855a2781e2783ef0143)))) (Wj (Xu (Lm (BE 1475480 0x6b8c0fca10a1050f826881e497c05f25f025d0501c10d8dbcf9849783d03b05870768a3a05002381898912f8) (QD (BE 1741978 0xd1b95df29e90833020cc15df22280ed301b85a234f073a6ce94c3724d89d4a938c74da3a9c1aff0e181d408a9414e43a9f0042) ddd)) ddv) (BE 533654 0x5c0ffbc50207d60cf8de80c725838705c01a4d6d940a0))))) (ML ddl (KA 120 (KA 109 (llH 0x1d4d702df70200805c000003131afb9ea73658ce74d1001d123c92a7c49ccc61) (KA 65 (KM (lly 0x95080afa5857850282720724252303fe622702b94068344e050209c24c920) (KM (BE 533908 0x3295703e04041c0c8150902c0c603c068961c3c905) (llZ 0x4541015f8823c100406208a0e68846c024e2883e600c63986231a4e5))) (Sy (BE 533653 0xd480afe0f8204383400d7a0483cc0f0349638f485) (ttN (BE 930968 0x1bc278d015fa1a0a02fb1751b1e33382b9032f1409f325260a32f1a32903371) (Rq (llC 0x7e3ab74e8741a06fb3754f12f38785480dac590635f12b1009a403e2770) (BE 529805 0x1c32d77381e32c4d0344b06e308e0)))))) (ttD (KA 48 (ATA 0x2f041f7c1f83032732fee522367c654ec880f93f2de60065cbaaf0) (BE 664977 0x26bbfcbcdf2e141ae3cd4c0b88b0163014902c140)) (Wj (Xu (QD (BE 930963 0x2fb9181182f9a181014f375caa32fa370630a0a09b0a20137b83) ddd) ddv) (O4 (AjA 0xb820fbc3f06063075e3b09bb48b81f07cb979b019a30) (ttz (AvP 0x8e07fcf81f06060e207e8ec236644da9880a7990642120) (BE 934803 0x302f03fdbc6f8d0d300f03537033d1d17ef00ff60e013d1c1ec7290)))))))) BVb) (UX ddw (Mw (KA 48 A6l (ML ddI (ttK (KA 117 BEB (Rq (OS BKH (BE 795798 0x17d2f02204417997716c2d93214e9b1a16257c8b8b1362a85242)) (O4 (BE 132487 0x3dac2710019) (jB (ttz (Xm BVc (ttE (Wj (oH (QD AYe ddR) Bpp) (BE 664724 0xb9ee07fdf14080fa3c3367ca840be47b6d3cd195c42e0)) (KA 116 (KA 131 (oH (QD AYe (BE 664974 0x1f19e304c17edf970df053f0ec30010c2c1)) Bpp) (llC 0x1bdc408fdc2e0701fb1b9983cc7e5e4f090e8706446c779a12f2a4a868be0)) (BE 664980 0x548586fe36140403c0580b0e0ae4d78149c94042808e86)))) (BE 803986 0x9e08fef87f070385c0e1f32f033efcbc204b6f8f86647e1e8)) CS2)))) (KA 117 BEB (Rq (OS BKH (BE 799639 0x5e0279324c1313d9bd02b500de851b34c5dd166b0aa2ddb3b46b50)) (O4 (BE 132487 0x3dac2710019) (jB (Xm BVc (Wj (oH (QD (BE 1205399 0x27021f77dcb302cc1df341c0734e69cdb94d11277469fd24e0db83a05c17f82e43e4163926) ddR) (BE 263055 0x59003dc2006d055cc346ba80ee8)) (BE 803735 0x1b703fd7990909eec0d6c0d8c03f825806f93f07e40108b4f6b10530))) CS2))))))) BVb)))))))))) (BE 799636 0x7c7f1c38902001835e03dd80873e089f05e760447950))) (KA 48 (ttI (KA 134 (Sy (Kz (ttO A8a (llY 0x13f098264880269ae6025e7193dca2f80c649f02930060a68284e0)) (BE 1201302 0x9fc04f013cc6090046caf2a31d8327e887025493f0410570b8b25280c1606e0)) (UX (Kz (RD (OU Bpq (BE 394119 0x6133ba010f1b8704)) (OU Bpq (Lm (BE 533653 0x2cb07c102a48ebc39456348a44781e303abb00a0) (BE 533651 0x3160f820489d5a1ca2a1bc4222c18a07409782)))) (BE 1069976 0x2605df210f1008285183f00bff012e634192a3c9219020bc1b60a85049fd0c4f2)) (UX (BE 264067 0x1a0250a) (KA 109 (KA 53 (OU Bpq (Qj (Mw (ML Bvu ddJ) CAM) (Qj (ML Bvu ddK) B2V))) (ttL (BE 1074324 0x3002ffcf832064a11b05e0023e406a1205851ce0ec4cf0208e8091c95c80bc0) (ttL (KA 135 (Qj (Mw (ML Bvu ddJ) (OU Bpq CAM)) (Qj (Lm (OS (BE 669077 0x13e624c2007e06033397d101705d0b1b83c2003256211487c0) (llC 0x11e4604f0a0500bd0489624f64f469f1c8cc001431d04d92f82913421722)) (KA 136 (O4 (BE 263812 0x641c20ca) (Kz (OU Bpq (llH 0x740f02cf3d91ec31e18061863b31a8c2348804136b8e0631fc13118115a79f02)) (BE 939156 0x2787c0b3ee2b83fc1e07b3ebfa8e43840038ddc5ec5f1f84011b1e2))) (Kz (OU Bpq (BE 803984 0x13878167d8ac087cc2692038dca637e09c9f87f262fea)) (BE 1074325 0xfc0b3ef15e0ff83e07d9faff51e618078e2e2f9ff07e23c17f220438135be2)))) B2V)) (ATA 0xbc187ef0c0c5262f65e821818538d241d031370a4206703a2)) (BE 1069973 0x960bfd7c542aa562580be4b023d03922de59cc0be95e2297069a6e20a2210)))) (BE 669074 0xac75af020114c1a5d4d80415d2c0a030a729280740))))) (ttJ (X9 B2W (Qj (Kz (llQ 0x1782ffbe1414652d0d8740eb51f0931ee274f80b8712f56b202160) (llQ 0xf82ffbe1414640d1d1d85408b11b0b0c71226c05c0b92f5c00b22)) (Qj (Kz Bse BnN) B2V))) (X9 B2W (Qj (Kz (ATA 0x2f05ff7c2828ca5a1b4eb51f0931ee274f80b8712f56b202160) (llQ 0x1f05ff7c2828c81a3a3b0808b11b0b0c71226c05c0b92f5c00b22)) (Qj (Kz Bse BnN) B2V))))) (RD (KA 54 (OU Bpm (llu 0x5f8b0b42b02029cbd01292005f2f2a00fd43c34541ac2928ca93a4243)) (BE 668816 0x7e0c0c9c057f8894af849c838389f321800e)) (OU Bpm (KA 135 (ttL B6G (ttL (Qj (Kz (NK (Lm (llZ 0xfe0b3f624b1481204f941198e691940a58d6120ea44f0951d834d53f122) (llZ 0x5c0b3d2c92c27c1204b2639a4650296359120ea34104f040760d3533122)) Act) (BE 664979 0x1e0bfe81f830310f287ae58287834d38078090a04e301cf)) (Qj (Lm (OS BSe (ttz (Kz (BE 803730 0x47460bc202039caa701fed492554033f93f260dd017807f) (BE 799635 0x1c0b3c7441f860d3aa501fcbd4487aa00ce6d312413b026c07f)) (AxJ 0xbe0b3e3cefc2c163103951c0c7b04bdfcec25327f25f1319f8490bd1c2a2))) (Kz (KM BPe (KM (BE 669072 0x7030fde040268a0c2a072a81c25cac0213180740) (KA 136 (BE 1340310 0x98826e0b3ab94ae473f1cc39811f24c54268cb039e200972648c8989c53c2e3d38015c90f32) (BE 804238 0x27078167ec2b77c53248070dc97e04e27e0fe2632)))) (BE 664979 0x5e0b3e84838180f8cfaae5828783552480f040a04e3018f))) B2V)) (BE 530308 0x7eb0181d1a))) (O4 BPf (BE 934803 0x47830f9e3030c84408bc1c848b80573509e99c2a13863750182)))))) (KA 54 (Kz (OU (ttP (Nv BB9 (Nv (BE 529552 0x1f08243c9c1024467900e072798300ff) (Nv (AvP 0x5f0a0a43f0c04ecc050299d45c0f89033341ed21) (AVH 0x4f8482485f0603399884814418fd2202702f110299b075a21)))) (Nv BB9 (Nv (BE 529553 0x7c2090f27040803c67900e072798300ff) (Nv (A9W 0x5f0a0a43f0c04ecc05028097d45c0f89033341ed21) (BE 930965 0x9f01301342f860676642818087631f9202702f120533c11bd21))))) (Qj (ttP (KA 134 (KM BiG (KM (llY 0x13f098264880202fe52151314c04faf80c62502ac0a4c00c29aa60) (Lm (BE 664725 0xc0aff11e0f820545812f08231602d494c0789615ae45d40a2) (llZ 0x5815fec5b0478280a01c69018f290a8889605b578ea0a8aa0bba475104a2)))) (X9 (Nv BB9 (Nv (BE 529554 0x1c17ffc2090f270844673ba8070393cc1ac3) (Nv (llT 0x4e0bfef850521f8602766044ce3eec5c0f89033341eb8121) (lly 0x9c17fcf8482485f06033998888831f8ddd4404e05e22053360ead0221)))) (KA 63 (Nv BB9 (Nv (Sy Bvt (BE 533649 0x3e0812690b8f224108f480c189e60500ff)) (Nv (NK B6H (llY 0x77c3a0e90e60154c734288544c64fa3382cc4a07d814859032883)) (Sy Bvt (AVH 0x27c241242f8301949cfc8e44418fd2202702f110299b075a21))))) (ttI CIJ (Mw BnO (BE 930965 0x9f01301342f8686642808048631f167a02702f120533811bd21)))))) (KA 134 (KM BiG (KM (BE 1070228 0x4fc26099220080bf9485014f314c04faf80c62502ac0a4c00c29aa60) (Lm (BE 664726 0xc0aff11e0f820545812f09803e2c05a92980f12c2b5d3000a2) (llu 0x5815f3746e23c505039c80c754e05007e46ac16ef99582b4562ec07f802152)))) (X9 (Nv BB9 (Nv (BE 529555 0x705fff08243c9c2003c673ba8070393cc1ac3) (Nv (ATA 0x4e0bfef850521f860276604404be3eec5c0f89033341eb8121) (BE 930967 0x1382ff9f01301342f8606766448087631f3775202702f120533c11bb8121)))) (KA 63 (Nv BB9 (Nv (Sy (BE 1070229 0x77c3a0e90de0374c732408b02cf3193e8ae09f15820e0b213c06299c83) (AvP 0x605ff7c28290bca2f1f246d19732ea805c0b92f5ab03)) (Nv (NK B6H B2S) (NK (llH 0x4c0bffbe1d07488f858161d8c9f126ac7319dd4a05783fc4a07d99428bb204a1) B2S)))) (ttI CIJ (Mw BnO (BE 930966 0x9f01301342f868664280804047631f167a02702f120533811bd21))))))) (Qj (KA 94 (ttI (NK (Lm (BE 394390 0x9b261c000a624ce154f141a461c50656942b02) (A7f 0xc3a2a100006b236526a58764c840e0e828a002a104602)) B2T) (NK (Lm (BE 525462 0x537290f0101a81333c4567b5036470e170d574d0d612) (BE 938903 0x1f3d96c460307805f39c954d95a803f6f66109d4f21a2b80d4091e1ec32)) B2T)) (ttI (KA 55 (Mw (KM AwQ (KM (A9W 0x9e784042501cf0107226026a084c0f92f5e023202860) (AXt 0x1b61f8c34d5011e2038057c1729c701e13307b49abe050))) By3) (Mw (Sy CED (AXt 0x1b61f8c34d51c02fe634017d729c701e13307b49abe050)) By3)) (KA 55 (Mw (Sy CED (Lm (ATT 0x31a32b07f0703ab83ebf181002e751ad131b13c0dc681f57cadd803a0) (BE 799896 0x28c99130fe1c1c85ddad8c1007ad8881e19103e064783dae21033622))) BFE) (Mw (Sy CED (Lm (BE 803991 0x18d19583f8381d5c1f5f8c0cc751ad131b13c0dc681f57cadd803a0) (BE 799895 0x28c99130fe1c1c85ddad8c1b2d8881e19103e064783dae21033622))) BFE)))) (BE 803989 0x303f070383c00000f94404bd0a8791d9539903c0cc5014571086)))) (BE 668815 0x7e0c0c9c063c949c8fa4838389f321800e)) (KA 35 (ttI (ttP (KA 134 (NK (Kz (RD (BE 394118 0x184ced0057fc004) (ML Bvu (Lm (BE 533656 0x16583e08152471e9c411007c601e0a1e1f181d57abd80a0) (BE 533654 0x815fe2c0f000311a94f211e058a681810c0aa85bb02)))) (BE 1069977 0x2605df210f1008285183f3f808f401801f98c860605007e903984497836c150961287fcf2)) (O4 BPf (AeI 0x2fc2c1649009ac7602fea42712f02792b03325f05260216a2))) (Kz (BE 664723 0xb82ffbc204312a1014f8783b025f0161897556000a0) (llT 0x3e0bfef850519034747014f2360ae0cec05c0b92f5c0082222))) (ttN (Kz (NK (RD (BE 935064 0x7018fef0e070c8266118a53ca4b07819d81d814bf03c500890b28111cc04a2) (BE 799897 0x26063e7840429371f4f1124063d1930760cf004c38701a852300227701)) (BE 529550 0x1f08249e380d7c67a382c9ea50360)) (NK (BE 1205144 0x33018fbf8dc373040302d89f64f812e8803f44cdf06f89c01fca08f83dca20f188d08d11211f932) (BE 1475479 0x1f80c7a3f14614660617601ecb66b6025c6401f96994788f009e41e0a1c0980c82a982f4b804e4676192))) (KM (BE 533648 0x7818ff820408bc560c1ab03c9e38f4814570) (KM (O4 (BE 938900 0x39818ffe1e0f3000f73aad3e170f8057f83faaf2a3f9dd4e2c058bf8) (BE 398481 0x80c7f800028f12082a5072710e00a8060)) (KA 134 (Kz (RD (BE 263046 0xc267d11057e04) (ML (BE 264068 0xea43f3705) (Lm (BE 533655 0x5960f82054901ff882208f8b0241e0a303c607572bd80a0) CNy))) (BE 800150 0x1d66b9703f030195578051c85c03e92070283408656011178c0542)) (BE 533905 0xbb6c3c000016fd010303e0c74043c14f804140)))))) (ttP (RD Bdm (ttN (Kz (tV BKG (tV (llu 0x2b818ffe3c3d3c0c053bbae4c0e5213f6ae2fc047f0f23716e2c02bb3cb2f1) (tV BUB (tV (llu 0xdc0c77f0e0ea6029cdd1a601a90f9f84f808ee2e24e19c5a1ab3c3271) B2U)))) B6I) (ttz (KA 134 (KM (BE 398477 0x1c0c7f800025f9e081f9c68982b0) (KM (ttO (BE 939155 0x1cc0c7ff83c0f180087f27f82e0737588a37f150ca3b83e6601617f0) B6J) (Kz (ML Bvu (Lm (BE 529555 0x40afe2383c0028a03fe7294b1409058d450addd82) (BE 938903 0xb02bfb2d847850280e69015f7212480400fe24b05b09e56d50a9542ec05f97c52))) (BE 800148 0x17b762f82815a4e2822008fc22e05e9e0171af1c0592542024e0)))) B2X) (ttO (llY 0xc6063e7e1304c64021fb9c9e24f7589e09893e261bc8f05ca402c26f0) (BE 398481 0x1c0c7f80024083e99c389c43120960060))))) (RD Bdm (ttN (Kz (tV BKG (tV (llu 0x15c0c7ff1e1e9e06029ddd72601bd213f6ae2fc047f0f23716e2c02bb3cb2f1) (tV BUB (tV (llu 0x6e063bf870753014e6e8d3008690f9f84f808ee2e24e19c5a1ab3c3271) B2U)))) B6I) (ttz (KA 134 (KM (BE 533646 0x1e063fe081022f059f0607f3c76814570) (KM (ttO (BE 935316 0x39e3fc1e07860f3846673f01781ccf61286fe1a0d432f2b8380582fe0) B6J) (Kz (ML (BE 264068 0xea43f3705) (Lm (BE 529556 0x815fc470780051407fce5028cb1409058d450addd82) CNy)) (BE 800148 0x17b762f82815a4e2822020fc22e05e9e0171af1c0592542024e0)))) B2X) (O4 (BE 1069972 0x18c0c79f8984cc803dc65725a13c93c057787c99e4c6f5b98c480b1378) (BE 668564 0x15818ff860cc00f724baa9c7805720c9f30caaec8e0a2f8))))))) (KA 135 (ttI (ttL B6G (ttL (Qj (Mw (ttM (Kz (BE 799639 0xfe0bf9f1fc70e65b809746957be7d4fc3e1f8406479a7e978c6090) (BE 799639 0x5e0bff09e20430055809706149b275721308c20a10e93b508a2)) (Lm (OS (BE 660369 0x37059e848244e0014e8093ab44394c1e414d2c07f) (Kz (KM B6L (KM (llY 0x2f82cf5790c0ff0781ea2d816f3a5e2f98e22d8fc103243aa0418b186e0) (BE 664722 0x1f2c0f820549820f45891a22c7046281b54405a2))) (KM BVe (KM (BE 1066132 0xbe0b3d5e4607f8783d45b02dee9710fd9c45b11f840c1c287544842cc22f0) (BE 795795 0x7e43c1f860d49c107a21e58f11711e11c10606ea9405e2))))) (Kz (RD (oH (ttK (ML (BE 398225 0x1e0c3f800033dad010e37323f3876e401fe02) (BE 803988 0xb024f31181f8381c1e2101df94b8f453cbc660f0685414d5808e)) (llV 0xf3cc093fe2f827c1204b26647278de21950358f635f5b0fe0f8be0cfe20524)) (KM (llH 0x67c167fc5f06fc360d86e0ba86818c62037623b83be4de06f38fe8c2003066f0) (KM (llC 0x2fc167c88c0be0a055904de0dccdc987295127861749602f060180fd6dd60) (BE 803734 0xe00fdc093f9784f0808035dc84027a9a1482f306c7e1e4c15407f113082)))) (NK (llU 0xe059fe2f04f0402324729710944f034e28381f813838681754d882) (BE 803986 0x9e0b3fc5e0de0c06668f406bf46fd70780d16038b02c82e0))) (NK (ttF (ttG BAK (BE 1205399 0x17816796e45b837e0d81b66e3dc978f73821346d0d91a1ab98c9b02d44b07e085d4c6362)) (Zf (ttG BAK (ML (BE 930965 0x27c18ff0701f91015f670103e3632712f06762b02f33f1632941110a2) (KA 138 (BE 533655 0xc0bff160f820598de99c4834711c68de11241b51304022) (X9 (BE 398229 0x97830fe0000cf379019f1843e81c3a723812c2) (oH (BE 803993 0xb5780f789647e050283d480b1db306bf402a0ae19c59a2f0b6180103355a00e) (BE 939160 0x1312fbaf824f6f26f09f04812c98e6859c4d4f118561c0f204f0d86a0eb56ae40432)))))) (BE 668820 0xcbc5c1f8303671f01af235c58d8f81f05c0818375c00e))) (llT 0x1f059e4c8984f0808467a3a035e869570f00982020604954c42))))) Bpr) (Qj (Mw (ttM CN0 (Lm (OS BZQ (Kz (KM B6L (KM CEH (BE 660628 0x3e4383e10549818f9e21ca388b11c23181b544043da2))) (KM BVe (KM BZR (BE 795797 0x1f90f07e183527031f9d10f2c788b88f08e08303754a010fb62))))) (Kz (ttF (KM BPe (KM (BE 1070228 0x11e0b3ce2382de16058057f2b2058723916c176ac19c1311c0d76590cf05b0) (BE 803989 0x38167f8bc13c100802bee712d0f4702902f141c0fc1e2a05db8ec82))) (KM (llH 0x47c167bc4f04fc260986609a86719c0d988ae0a7923811cd7e2358c2002064f0) (KM (BE 930966 0x4f82cfe460601f000086127727b25173623701f586800021248278e0) (ML (BE 394128 0x1c187e00009f96110cc1f30db2007f202) (oH (BE 799896 0x1f73e093d89878381f820fe12efc47c1d8f03f23e7c07c28181827aa0425f9) (ATT 0xdddc093fc5e1402013e39dcea561e8d048c178c0c07e0f1302acf86cd02)))))) (KM ApR (KM CEI (ttF (ttK (BE 1205143 0x2f02ce5ba2dc37e1b06c033eedb8de017c1120db46c9a1b73326c16a4b0fc217a62b3f9b2) (BE 934807 0x3c0b3a3a4717e2c2c033fb7807f2f78724e0e24cc9d9f8492a05e35ea2cfeb2)) (Zf (ttG (llu 0x1e059d1d238bf1616033fc02797bc3922f0e24cc9d9f8492a05e35ea2cfeb2) (ML (ATA 0x17c187ff0e0e3202bece0207c6c69c578676560bcdf8b194a0910a2) (KA 138 (BE 533656 0x605ff8b07c102dcf9c2a389a2784473bc224836a15e604022) (oH (BE 668825 0x55701ef0563e04040ea21272b81aae0e160ac99460e0c0006559739) (BE 803735 0x2497807ebc1276e9b89e1010067a9bad193483522647818541d404f965590a))))) (BE 664469 0x6a7a3c7e30c08fe69a4788ce799e132861bd0047c04f)))))))) Bpr) (ttE (Lm (OS BSe (ttz (Kz (BE 939155 0x1fe4307c1304c0fe4105cb0606bd3d4e958a1cb8ca9d5c4149184a2) (BE 1205142 0x187a6c1bf1b86e06fa1c2f568c0c72c4dfa7806760d4f60302c20faa68692f43c572)) (BE 799638 0x1dc167bf0882223a004eaf021f804f4604bbb58c218e49b110b8a34858a2))) (KA 136 (NK (Kz (KA 53 (ML (BE 394640 0x7061fe0000c233a036180e66063610f2002) (ttJ (oH (UX (llZ 0x168b8127bc4703f83c0f07c4338c04be65999e3c8a7ce6398322775600ce) (UX (A9W 0x1fbb028ffe1c1c6409bc038d38af3e0be49c0f9bf1210da062) (KA 100 (llQ 0x987022f69564ac3f870761f33e06be8d78f3950560ac006ba9580101e2) (BE 1070485 0x2c83b5f25e25c0b80bf51c02f8cbfa278f20dc3b8030d4e085894e5428205cc2)))) (BE 533655 0x142049eb2587c102cc7b028746b1468e02c162032b0f442)) (BE 263556 0x43b86))) (BE 263556 0xc45bb86)) (UX (Mw (ttG (BE 1070231 0x2e059e5b22d837c1a06b363da3611940131d8338b6444d0378500507c10b5831a2) (Zf (oH (ML (BE 263559 0x19c08ec5dc103) (BE 1209494 0xda3380f78f2a71ff02f02f07f10b393015f9692e38a297ce58e182a80f854756c01870e6)) (BE 668823 0x14093d324c1f0202c636867010703456820a83810602d52b4082)) (llZ 0x2204fe92cc5304f8240964c7341ce1084e41d02545409a020a989c7500ff))) (llR 0x11f061f7f0b82e30a3e3fa8e1249934492e91a9c57681125413e260afc66322440186a2)) (UX (BE 1201046 0x33e0c3cfe04f027b480bf380773844cc7275c75d19a09f2214fccc4e2833ab84491d2) (Mw (TK (ML (BE 1070231 0x8f830fbf85c171851f1fd47285291a9c57613710848a49504f8982bf198c8910aa2) ddL) (TK ddM (ttG (BE 1074327 0x64078167de2bc11f04408b231c688c299440907307924c05a0d001803030d606222) (ML CN1 (jB (BE 664978 0x4589820fc22003c08081947830c928262869614f0f42) (KA 133 (BE 1209496 0x4fe778107abe4af87f03f03f02ff7fc7fc043c32030238e5717e03618e05fc1709ef07fcf5f546c7e2) (KA 139 (llQ 0xe52e0abc999f0a0a03f5005ccb81ef01a85e16c20578d1ad0078141a2) (BE 664726 0x79be3a5b041ef93e0f820598f467022d793c0f12c6fe3440a2)))))))) (llR 0x1df063f705c0bf20a3e3fa8e124993449ae91a9c576e9504f8982bf198c8538c00186a2))))) (BE 1475733 0xa402f7059e4aa4bc084f0840421494aca0e31f1a8bdf82c869343c20b022b838953845ef0e22)) (Kz (RD (KA 140 (BE 803727 0xf34e3c0b3d958107353620737009efc274fc7f4c4097) (Wj (AXt 0x16f010e7821f860fa005bb695401f86993403f3c2e1142ba048dc462) (BE 803734 0xe7e0dc07fc607399183f06066006be01787628148e294ae374a13350))) CN2) (RD (Wj (ttK (BE 664728 0x6021ef81cfc5870607ecf63d9f24b9d1be27bb613861c1bac088fb62) (BE 939411 0x7d0fb8f09eb7c2f87f08e2bc630070d64b783e12f82fc580862fc9)) (BE 394637 0x2037be010065f0940410060e26b06)) (BE 1069969 0x1bc7c0b3dcae03bfe4753b180e73009e9f06f2704f89fa40a1807f))))) (ttF (UX (Mw (ttM (BE 1069976 0x5fc17f78cc2609f446380575a99cc8dea6b00ff2394a9ec0de2405065ddaf5122e2) (Lm (O4 (BE 799633 0x1c0b39373c408200093b0077b6cc0c984e4039a4c07f) (BE 938904 0x8f77040202e4100aa380af754f2630370023cd007605b06147233b2ad06252)) (Kz (BE 1074069 0x6659837c260982e42008f3c01f86a19986d9fcae84a5204854856c087244e2) (ttK (BE 1205398 0x2f02cf2dc8b706fc1b036cdcdb86f5821346d0d91a1ad9889b02d44b07e085d4c6362) (lly 0x3c0b3d1c91c2fc2c16c2f62f77398f0723711321391f8248a80bc35d51962))))) CN3) (UX CIM (KA 131 (Lm (O4 (BE 668561 0x6e0b3a720409c00029d803bdb600ae989c80e5024c07f) (llV 0xc0a3f5cfe058160f884208dae91d5dc50a538ea3a07704057c4a3e96a428502)) (oH (KA 141 (Kz (NK (llQ 0x11ea3049ec4c0fc38380fd9f34289c01a161d19c11e732064a028813f01) Bvx) (ttK (llV 0x6cbb3e4093ce2385806019ef26c87a7014e768dad802702a1300e087531429) (llC 0x6fa66093dc4e06f0c0600beccd8cc4ce0573e8dad805c02b1603821d58a29))) (BE 935056 0x11eafe7e051ebe4bf2e039e26825a51cac0be17e4937a1474)) (NK (BE 803991 0x1ce8c127f8bc13c1008c91e91c0644622515af1d240bc1e2104bb46da2) Bvx))) (KA 142 (Kz (BE 533653 0x3db031f8102e6b02de852a7878420200b098a0daa550a7) (BE 1205399 0x24ec7b9fe05be5c8172173908048c9f013f39c646a232dc7942e61618781b9d5737240284409c2)) (ttK (O4 (BE 938904 0xefabdcc0b3f7870384a0544a75ba3d00de44bb47809fd0e91438d019de105c7d0) (AjA 0xbea7059fc08081cc9a5350c604be997ca15e57162a143a0)) (OS (BE 1069977 0x1bfa7ec9e0b3efc6c362904a4d0df8de03fa1888df011cae1206f4d07dda9b7d8c10393378) (BE 668821 0x23a9c167f02020732694d434067ea28970a15d68d7162a143a0))))))) (UX (ttJ (Mw (NK (ML (BE 394391 0xe0c7c810f6cdd3814c78726009870e0478937008812) (Kz (Lm (BE 529558 0x1e0b3d64718207ca44e6f43b9b182748de1f0020dabf22) (X9 (BE 1410 0x3e) (KA 143 (BE 668821 0x6069fc5c1c08081d747406bd0f850f810a81705c502d5ac02) (BE 263560 0x217fe3b1250000902)))) (Lm (OS (BE 660369 0x37059e848244e0014e8093ab82394c1e414d2c07f) (BE 795797 0x7c1679f21e38301f92e23cc781af4b930e13e11c10606ea9405e2)) (ttK (Zf (X9 (BE 1410 0x3e) (oH (BE 664726 0xb81ef558303f67b1fa7926478af07c702e6f85e181046ac84e) (A7f 0x14093d324c1f0202c666d010703456820a83810602d52b4082))) (BE 668820 0x1978b83f0606ce6ed2127235d98a81f05c58375c04e)) (lly 0x78167a392385f8582d85e782f1230cf23711321391f8248a80bc35d51962))))) (BE 533652 0x7c187fc102cc6f5c9789587243c0f082f107b00a0)) CN3) (BE 263556 0x43b86)) (UX CIM (Lm (KM (BE 668566 0x2f059f9de102120401fb22011ca5012fc2894074174bdab46b50) (KM (BE 668309 0x1f05fb1f8c300ac8087c04be1758047c26133805e04b9e8925a) (O4 (BE 799633 0xe059c9b9e204100049d803bdb600ae4c27201ca044c07f) (BE 1069977 0x981679fc70380ef0289f5f007ff5b8ac02b9fe9dd14e10cd61ae1627705435b789c4e8d2)))) (NK (oH (KA 142 (Kz (BE 669075 0x1732e0b3ec260c020138d3c2150f434d2c04c0b8581b88054f) (A7f 0x2edcfc0a7e8282f367e3ea5c5348f8537809c370c1bd5d82164)) (ttG (KA 107 (Kz (BE 799895 0x8c087b1303f0e0e03f67ce3a2734e70b0e8ccd8f39907e12c6028aa5d01) (BE 799895 0x66043e8a82f81702e0bed79b74636e60b8e64d4c990be1c430303cac5d01)) (BE 1066136 0x3ccbf777813f6f810f4f927c07e0603638dd0e9134108f2670f08dc13e15f244b7907627f4)) (KA 107 (Kz (KA 140 (llU 0x4e083d1810f31181f8381c1ebf1fb10a87467a173e01f84b1405154ba01) (Mw (TK (ML CN1 ddL) (TK ddM (ML CN1 (jB (BE 669076 0x5c9cb879568140bd6b8d782378347005e0fc578904f831702) (KA 100 (BE 1066136 0x1fec7e05bc7f29f24f83fc3c1ec1f98fe3ce81330114e2e03321c0fe2618ff38583e2) (BE 533654 0xb7ed784080fb59cd338d49e149010482e1f2babc15c2)))))) (BE 263557 0x670247b86))) (Wj (ML (BE 664470 0x13821f860fa00579e027ac026995c7eb3192a0f6f94610cf011e2) (BE 529302 0x1e073ca3083c05f3bbc7815e369587b92c3c140676afd2)) (BE 669078 0x6373e75b4386f80804b6030d90c90b701f03078601e1f120244))) (BE 1066136 0x1ccbf777813f6f810f4f927c07e0603638dd0e9134108f2670f08dc13e15f244b7907627f4)))) (ATT 0xe746093fc5e09e0804648d1a396422515a71d240bc09c1c22096a6546da2)) (BE 398226 0x782cf3f002588f5e3813e00af07017b5746))))))))) CIN)) (KA 55 (ttL B6G (ttL (Qj (NK (Nv (BE 664975 0xfc187ff06060e0609e93f608b960f00f1604f5) (Nv (Kz (Lm Bkj B2Y) (Rq (O4 (BE 669071 0xfc12fc9241a0502f1ae50eb1994a0130362fcb8f) (AjA 0x3812fb77414179f3b080b017f7480c2a10f4005317cdfc22)) (ttF (AvP 0x3812f9b9ad452e9c05d8949c8e1519a10462409c27a800ff) (BE 800145 0x1c097e6d34d429727018c518090d18d081184809c13ca0f)))) (Nv (Lm (Kz Bkj (lly 0xf02cff11b83f8381d4563e100f809781cc76111f90fc1ac0804e13ea778e2)) (Kz B2Y (lly 0xf02cf3723707f0703b3c221f012f1398d0d7c64e07e120101384fab0016e2))) (Kz (Lm Bkj B2Y) (llH 0x5f05fe6707f83c0f5643f09c3f012f19ce32badc6d01fc10603011c25ea51002de2))))) Bps) (Qj (ttM CN0 (Nv A8b (Nv (Mw (Lm (Kz (O4 BKI (Sy (llH 0xbe0b3d5e4303fc1e07a8b63f5fd0709c85b27a4e44d840c90ea810613e6186e0) (lly 0x3c0b3e3c8dc1fc1c0ea631f5fabc8664e531f914c26c49c27d544008fece2))) (NK (O4 BKI (BE 803735 0x702cefd271bc30320ab33676025e9208948e9228fe08343dd8b6be52)) (BE 668566 0x381672443f0c1a15234e8097200fd1a34a706420213debc023d0))) (Kz (KM BPe (KM Bkk Ai6)) (KM ApR (KM CEI (llu 0x1e059d1d238bf161601dc405393bc3522f0e24cc9d9d8492a05e35ea2cfeb2))))) (BE 1070231 0x6f830fbf85c17195445d5808265912099c4121dc527b80de220afc5632250058622)) (Nv (Mw (Lm (OS BZQ (Kz (KM B6L (KM CEH Bpt)) (KM BVe (KM BZR (llu 0x1e059e3d1b87f0e0e015d8d800a72100fccbc84fc8dcf84d8202713f54ebfe72))))) (Kz (KM BPe (KM Bkk Ai6)) (KM ApR (KM CEI (llu 0x781673746e1fc38380771014e46e8ccbc136f9938352204e27e88023fe72))))) BLV) (Kz (Lm (OS BZQ (KM B6L (KM CAN Bpt))) (KM BPe (KM (BE 938901 0x9f059fe5f0df0d06811f9003f696c1fec8e41b2906ae416c65e1858210) (llu 0xf02ce6e8dc3f870700ee6029fce8dcbc136f99383544e27e8801b837e72)))) (NK (BE 1069975 0x5f05fcce1fe1e0f00af91f89c7e025f600fce657b73681fc20c0c08e25f4a2008bfcf2) CEE)))))) (Lm (OS BSe (Kz (KM B6L (KM CAN (AeI 0x1bc8c07e0e0707a4ec107b8bc4662b1f04189813d51409be0))) (KM BVe (KM (BE 1201045 0x11f059e5f7cf81cc0e746897820f9237c04f51c98e36f19173c2d1d11e237f44562578) (Aif 0x379180fc1c0e0f49d820f31788cc563e0830301813d52401be0))))) (Kz (NK (Nv A8b (Nv (KA 136 (BE 787604 0xd0bc167b24c8920484f698842981af24db105c60641d1043553f092) (ttF BUC (BE 1070481 0x3783e059fb8574fe27c7398612609c74f80de13809f04fc48110cf))) (Nv (KA 63 (RD (Zf (ttD (BE 803737 0x1c06bb808fd2d07e0c0d8d5cfcdd4c814002fe0a003fe05e306427a32857632) (ttG (Wj BVd (A7f 0x3807fb01cfe2e07c080b18da1a41d8fa683818682b282280322)) (KA 144 (Wj BVd (BE 1074329 0x6286f80ff87816f18bb8b3047c11022b04118fb1ae4ed241c569405f854c4804255527d90809c4)) (BE 132231 0x21e3c0012c62)))) (llC 0x1e04dea52f22f05f0502b2c201b49880a07519b889c940bc0c2461065a2200ff)) (KA 136 (Aif 0x1c0b02cf3523508f0804104fe1309f9f80d7d29141ac4c0cea6b8e2) CN2)) (KA 136 (llu 0x2d14e0b3aea5d3e1e0fe02f9fb3f7602de4d24b803ff0691065c2fea4bb621f2) (ttF BUC (BE 804241 0x9c1e059fb0ad1107c4f1cc511884725b81384407e0fe2632)))) (llC 0x1e059e6e46e0fe0e076784c3e025e2771a1ab8c9c0fc2424e13e5a26001c46e2)))) (AjA 0x1f059ec4c1f8303671f01afe36e583828582f262400de0)) (KM ApR (KM (BE 938899 0x17c167190c3fc3c1e057ce5f05b015fe0960e30f6c082fb1c46370) (RD (Xm (TK (BE 1340309 0x4fe0438701be57d16f2dc1b81bf053c801b2de085c9b2a484bc6f12e1fc20fd36013c19372) (TK ddM (BE 1209494 0x77c087a4607bd13152052053e81ba2f28ac080282a6052c6d0a411782984882f81ff56ec522))) (KA 141 (UX (BE 934804 0x781674f49e37c686a1812f20522f0fe55095218372a06e3dea8067b2) (UX (BE 664466 0x782ce921f8c343c15754c8ba241e2142760c017e3) (TK (BE 934804 0x781674f49e37c686a1812f20522f0fe54896218372a06e3dea8067b2) (TK ddM (KA 102 (BE 1344661 0x10e507020f875e98b4c19bc1980cc445025f041c381ad89090845a00cd1130296a88309027a0) (BE 803478 0x7e05b300fec02f94a2f962c2f055c25e5d55414b605e3151fc02f4019da)))))) (BE 939154 0x17d7e059ff17c1f00c0321c097c449a66038560f827cb8b586e4))) (Nv A8b (Nv (ttE (KA 53 (Xm (TK (BE 1606551 0x4ff810e1e037cb3e8b7e77c37c0dfe06b8f903805f4406721bf843396f214ac26781bf95f01ff884fd6b51f6df2) (TK ddM (BE 1209495 0x77c087a4607bd13152052053e81ba2f28a58a6080b42a6052c4a0a411782984882f81ff56ec522))) (ttG (KA 141 (llV 0x3a02dfa01bf672c033c1a06806d02ae1671094e610f608994d0d8940ed977428da2) (BE 1061783 0x77d5f82ce9f49f03f0c180cfe21f4402f855f023809e671c46e13e2be913ba0ec9edf0)) (KA 141 (llV 0xe80b7e806fd9cb00cf0681a01b40ab8761094e610f608994d0d8940ed977428da2) (BE 1061783 0x3beafc1674fa4f81f860c067f1e4402f855f023809e671c46e13e2be913ba0ec9edf0)))) (BE 263556 0xc45bb86)) (KA 142 (BE 664725 0xf63c167a2438303e7a661e2b416056401e068418d7622) (oH (ttK (Zf (KA 107 (BE 800150 0x17ed9a80b42a09701705fcb080a07c12f0590d1cc817808830180f252af) (BE 263561 0x39aa0247c000042c0a4)) (Xm (BE 1209496 0x27f021f9c057db967896f16e06e06fed599599d725e5dc7ac286079c481f3813712e0fe0d7d59959f9) (BE 1070488 0x6c64fc32ab454788b61680d00debd8db3cc5a2d26701bc0700a07c09f8b010c3379180b44))) (Xm (TK (BE 1205398 0x179c7406037e5f918e0ff83e07c0abc801e2fc09789e2b885387e13c047849ea7a830b62) (TK ddM (BE 1209495 0x238087a4607bd130a7c14814ac1ba2f28a58a6080b42a6052c4a0a411782984882f81ff56ec522))) (KA 107 (BE 1050007 0x43dd2549705710681fc042021023ad0cc86f10300127528e04308980441e298721204844061) (BE 1066391 0x3c65f9ddf36fc13e24f807e0300cc719cf11a8423a4ce07046e04f82be2429bc41d84fe4)))) (BE 1610904 0x3cc51f7e981279e7c8f3e0f1f07881e2e22b9ca5ad18ca03a0bc604bb88c8e5c30f18be6098ba94c674f1e99bb62)))) (Nv (Xm (BE 1479831 0x9f8087c1c06fdfe240f08bf0458116e112d1bc91a59a18460698a2e04df97b822e11602f609575349507d9162) (ttE (ttG (KA 141 (BE 800149 0x3addb3e2e03f0301b3c13e72300f809d25c1c260471018f9086c2) (BE 1065879 0x77d5f82ce9f49f03f0606033dc7c01f8b51b811c04f338711b84f8afa42ef41d93fb70)) (KA 141 (BE 800149 0x75bb67c5c07e06036783c72300f809d25c1c260471018f9086c2) (BE 1061783 0x77d5f82ce9f49f03f0c180cfe3c01f960abe047013cce388dc27c57d21707e0ec9fdf0))) (ttD (BE 669074 0xa4f4784407c0c06070f82dc05b69e0708819881606) (oH (KA 136 (BE 1336469 0x9182e72ef0580dfa232336177c05d80bbb6c5730bbf1832ee0c4ea90e80ec0fdfb408bb4) (BE 664974 0x341a0b648a02df8244aa034200982b122b06)) (BE 935065 0xf39d812f27023e8e48e17e160b278a4c2c70f1794e0579e017848484325506ee326252))))) (BE 1606806 0x57f059e5df22ef837fc37c1bee6f58f881ca7e65a03b886fe0877924780dfc4fc041f087f908249cd9be2))))))))))) CIN)) (Qj (Mw (NK (ML (BE 664466 0x782fe87e30d0fa01274cc0bec0f04942760e017e3) (Lm (Kz (BE 939156 0x5f059f316c2701c1f4dc2f1bc06bce348463793e07319827d7c002ce2) (OS (BE 799633 0x702ce4e78810400127401272b4131263880536807f) (BE 1069976 0x7c0b3bbd25c67c643261661923b23810e3009ec5403c8c288655e3761206b1d3af3013c4572))) (Kz B2Y (llR 0x7c0b3d2e4970cf86419185047323810f1a583618a00f1184cfe0af0c812035874d6e910ae2)))) Bps) BLV) (Qj (NK (Lm (Kz (llu 0x3c0b393a370fe1c1c02b979f3f012fe00fdce44cfd0fc3992713f4f4023fe72) (OS BZQ (BE 803735 0x381677e938de181905599b3b012f400fc948e8a0598fe08343dd8b6be52))) (Kz (llu 0x781673746e1fc3838067f3f012fe00fdcd0c99f99783f1224e27eb0023fe72) (BE 803735 0x702ce9d271bc30320803fb3b012f400fc8d9923a342198b020d0f7616be52))) (Kz (BE 668821 0x38187de08082001347404bc1e8f940c0283840195600468a0) CEE)) (KA 137 (UX (Kz (NK (Lm (BE 939156 0x5f059f316c2701c1f4dc2f1bc06bce34846478fe07319827d7c002ce2) (AVH 0x3c0b3cdc8dc1fc1c0ecf1f80d7b8d0c4c9e22f03f0909384fab0016e2)) (AjA 0x7c17fb07e0c0d443c7c06bf8d766220e04c582f5800de0)) (Nv (BE 668815 0x619c18fa0202e7534083f96810e8901dc4423) (Nv (ttM (llu 0x13c17fb08f10106202aa039c8d99cb699183f061a0f748e919520152) (Mw (Sy (BE 529557 0x782ff83e105409ecf0486b68ce090000aa940b060) (Lm (OS (BE 664717 0x438187de1022160abcd88258425d6583) (BE 803989 0x38167e724617c140aa8a36104d809791449214e360e2040b06b57b8a2)) (AxJ 0x1e059e8e48e17e160b61788a4bfb06a3711321391d8248a80bc35d51962))) (lly 0x4f061f1e10081880536eb1d86c6833196cc00b44028e26314900c2a2))) (Nv (NK (Mw (ttF (Lm (lly 0xf02cff11b83f8381d4563e100f809781cc7611278cfc1ac0804e13ea778e2) (BE 1205399 0xfc0b3ccf233c1bf06c0db3708c1dc839c129073c683b76225c0cf02c040097091d4d6362)) (ttE (Lm (llH 0xb8167fc45b06f8340d5134763da865024a3884c4c8cde0c50283e085a9bf1a2) (BE 1074327 0xfc0b3d5e4af09f82604d9384c0b3d3f2ce114a12d8ed98b3027c03004043875d416262)) (Lm (lly 0x2f82cff11b8b81c07f2563e100f809781cc7611278cfc1ac0804e13ea778e2) (BE 1074327 0x3f02cf5792bc27e0981364e1303f9172ce114a12d8ed98b3027c03004043875d416262)))) (BE 668562 0x3f063e850bdae063c383002fb60033270171caf686807f)) BCA) (NK (llH 0x5f05fe6707f83c0f5643f09c3f012f19ce32bb5c4d01fc10603011c25ea51002de2) BCA))))) (UX (BE 668561 0x3f063e850bdae0abb60033213a80b8e57b43402fc3) (ttL (BE 1066133 0x1bc6de0c3d1e10081880405fc000cf15a04e50011808c00247131c0cd0a2) (ttL (Mw (TK (Nv CEF (Nv (Kz (NK (ML (BE 533904 0x1f061ff8101330521da4378be3c28078de15042) ddL) Bsf) (NK (ML (BE 926872 0x5f061f3e0260266a308f8eb000c400c66e4ee62a42605e2853c42cd4c20f2) ddL) CNz)) (Nv (Kz (NK (ML (llC 0x4f065fe050283d76150dac8c4b70d829cac0a265e1622f150948da086a2) ddL) Bsf) (NK (X9 (BE 1410 0x3e) (ML (BE 934550 0x13c197e1428f00beca9b00bc804b73629cb3614401e5e5a2f5491b6019aa) ddL)) CNz)) (Kz (KM (BE 938898 0x346605fc219e180c52a000838ca61e68100026d622a000df30) (KM (BE 664723 0x3e0bff07e1835202dea711e0ba653c131415a9212d0e0) (BE 934807 0x3817f2f11e2021452ccc0538803f52f0479e0e08461245628c2a080471372))) (NK (BE 934809 0x1e05fcdc6f8d0d534d12f2a25e04b9003f333f85a6c9411c2593f1ce2d0bc03f3102b2) CNz))))) (TK ddM (ttM (Kz (BE 799639 0x7f05fcf8fe38732dc04ba34abdf3e015cf87e10191e51f47e978c6090) (BE 799639 0x1f82ffc3f8e1ccb3012e0c29f6cf80573e1b88182eae47e978c50d0)) (ttE (ttG (ML (BE 263560 0xc39408ec580b06) (ttD (RD Bvv (jB (Lm (OS BiH (Sy (BE 668820 0x3ac8107be778202570d5d152a016f4c682f25c909706b2120) (AVH 0x6f2301f8381c1e93b1f5f8bca601fe66331f041923aa2832cc2e0))) (KA 136 (AvP 0x4f8ac107db4a0a05e400ccb407ff292f3955a8622d2142) BXm)) (Kz (Sy (AvP 0x75d024f9e1010a4dd7c3c043e8cbb419031270a42ee0) (BE 939158 0xff7b023f4b1481204f99066b98466225635b1202e3289a0980c29b52b122)) (BE 664983 0x138fa203e0c0c03c67870c3d730083c1a627c283858078091465cf)))) (Zf (jB (Lm (O4 (AXt 0x2e4f017d00ef808f4dfe30cc3489021cfab1fa6ccf0fafd247d5a2) (ttz CS3 (BE 1201301 0x9862fb281079c68b02c02f908c38810fb86e3e8ce322cdb06196e117cba889902))) (KA 145 (Wj (Kz (BE 668566 0xbc0579c08fe5c58307d034c11f669809f03831a1daa44022708a2) (KM (BE 939155 0xb9dff55cebc10fcc1304f82af4893c1fd1242813ce7d480e2421184e0) (KM (BE 800149 0x6ccf51fb301807cdd92490b807c8442070cf8884008271186c0) (BE 1069975 0x7f80ae7f023cbe8be5e0f03fef8117301cbe0972723a17c7cbe11f502380d3ecf2)))) (BE 939414 0x58333f0f8c623817e0580b0c43d0fb8a534855c05f04c0080e6238572261a02)) (BE 525203 0xa057900eee047ab704083b546c811f2cad45abab4f12))) (Rq (Kz (KM (BE 1475732 0xb1704befe07f55202900a4e83a02bed651a4a08895c0e3e944146242705906880684a2e4570) (KM (BE 1070483 0x4fd73646493c2f01e01fd3358e4bc2f806b56c025898e238520105bc2) (BE 1070485 0x9ebdb3b25460cf832064a28c162b0998467031c2c009e34877008a29d96e6642))) (OS BCB (BE 795798 0x5e097dbc8b12e05c2f9201eb0087e50b8e4436e5a4998b3004deb08b2))) (RD (BE 935056 0x13e067d7c13f9f938e9044b0b815c5c26a4de0be6bea673f7) (llH 0x35fdf547ebe058160f92e17809797c863721c45896e6a5283823c561bf823f4e6)))) (Lm (OS BiH (KM CEG (KM Bvw (llT 0xf826f657e5c2c0c07e53810fe52ce226363c11c581b9312504e)))) (Kz (KM CS4 (KM CIK (BE 1070485 0xfb4f2d6297c45f02fc0b01639d1b92318405c2b8077491c17088e0838b858c6))) (NK (Xm CAO (llR 0x4f810fc80afb4a8f22d8b40d01bef63da36137ab4265a2e4ce06f0380a0f827e44d21a186)) CYQ)))))) (ML CN1 (ttD (RD Bvv (Lm (O4 (BE 668564 0x2e0bba6ff0c19868021fa96ec96833e0fafc9025c033a2) (ttz CS3 (BE 394886 0x3b45e0f2054449))) (KM (BE 1475732 0x138617c167fb8bdc157e1560ab28b80af90faa1a04064fe0a6f3ee0f71ba782384c8686d27f0) (KM (BE 668817 0x1f059ec4c1f830301bfe56ce06eb828a7262408b62) (KA 136 (Kz (ATA 0xd8702cf564ac3f870701bfe58800623e10c580b9a13011cf52ce2) (BE 1471385 0xef8fe035ff808f2ff45fe23fc08f811fcfc053df5f023d9002f223f098e63818393e380bb82f359faec03388fa)) BXm))))) (Zf (Lm (O4 (AXt 0x5c9e06be023d37f8c330d2240873eac7e9b33c3ebf28247d5a2) (ttz CS3 (BE 1069973 0x4c79e0b3b8dafc2c1662638810f71b9f4dc6967b0c35b897c943a011e2c82))) (Xm (Kz (RD (BE 1205401 0x3c043d9791c053fb02fe0b81718a30c647f6be46c9907028171ae135c2071364741220bc579b56222) (BE 1336472 0x6f810f56f2f3c08fa9f220e05fc1702e314679cd13f47f223ea295d37c784a41780b08ef39042a8b0a22)) (RD (BE 1746072 0x1f8087b5fe07bfaf037fe0df81bf18de7273fb83f2383cc94181a006f8deb09c1e128389d9e3e0092f06fe11fc1679bf3629e2) (BE 1746071 0xfc043daff03dfd781bff06fc0df8c6f3939fdc1f94cc5998c3400fcf37ac528389d9e3e0092f06fe11fc1679bf3629e2))) (KA 141 (KM (BE 804243 0x1c5bf036fc2b02f814056ec522003b01b9802f02c39e2146c0) (KM (BE 669076 0x132af08df0901781009ba2a3280c9a0500a010a712081882) (BE 938903 0x1f338097d80df4f4b0f82c161f018f71baac4ac03b837e996c2e75e88017ca6b2))) (BE 263305 0xc1678123c00022c14d0)))) (Lm (OS BiH (KM CEG (KM Bvw (A9W 0x657e5c0fc181a93810fe52ce226363c11c581b9312504e)))) (Kz (KM CS4 (KM CIK (BE 1204883 0x7e04dbe00b9bf1be3fe3e1f02aca0fafc26e9e00f97e7e89f27fb44380c03b))) (NK (Xm CAO (llR 0x9f021f9015f6951e45b1681a037dec7b46c3b2b4265a2e4ce06f0380a0f827e44d21a186)) CYQ))))))) (RD (ML ATr (jB (Lm (OS BiH (Sy (BE 664723 0x17830f3c000c5278a6258214700b7a1407821c50b720) (lly 0x1bc8c07e0e0707a4ec7d7e2f098cc03fdcc563e0830301813d52401be0))) (Sy (BE 935064 0xe1afb2020f2f32f02012ec0a94715313b050c0eda6631a82c101b15895842) (Nv (BE 926868 0x7e33e0c3c7c102cc26f38b083101aa8c08f920c61e78087e0) (Nv (KA 141 (BE 668824 0x27023f8093df0a0a07ed71695c78171834d9c58a0532205c3840315aca2) (BE 787598 0x2f31c4f059eb92e0b7c240e4b22c170bc94b2c534)) (Nv (Zf (KA 102 (llQ 0xc3c083fad392707e0c0d9c213d40c489e4d87080705726b2362) (KA 107 (BE 668823 0x2ba85637c28281fa205c625717c1712023f597191ae0c04101ca900ff) (llU 0x3f037fbd1bdaf25ef68b458ec1e126098c4416128dd86b25e425f32b2))) (BE 1209494 0x3f8137a72abe4af84fe09c09d93c26533c2bc13c22ca14c488cbce704f085021e1d7954012f)) (BE 1479832 0x7f08fd6e6020f17885e0a7f053814eca7860e9a786fe0a7845ec071145c97e3378e9e117822c07cd541ba9e0)))))) (KM (llV 0x1f0d7831f280a0bb2e8b8d60584a31311c06428643582e2b856010967b9960) (KM (BE 664727 0x1fde047e58a0407cc2d18f0614730f02c44603410b648b622) CIL)))) (ML ATr (Nv CEF (Nv (jB (Lm (OS BCB (ttz (BE 791700 0x8107cf33e02c0581f32ea9c07f8f01e3397b993947082066a940e) (BE 398736 0x7830ff80004b00c1b863c805000b8810f))) (NK (KA 142 (BE 533655 0x7b6b4083d24081734c030e1d57186353530b841b9025e22) (ttK (Xm CYR (KA 107 (BE 918679 0x2302fe9e96810f4e6bc0881105f68d91e911116ae508470960280207421a49609a041) Bsg)) (Xm CYR (KA 107 (BE 918679 0x4702fe9e96810f4e6bc0881105f68d91e9111173e508230060280207421a40609a041) Bsg)))) (BE 668824 0xc3fda020f5cef0404ba0a1418d574bc68eb7988e82828572a24c42))) (KM (BE 938902 0x3e35e0c7940a1700cf7008f73585c44021d1c0d04323585cae2b35aac6ecb0) (KM (BE 664727 0xfef023f2c50203e6168c780f14730f02c44603410b648b622) CIL))) (Nv (ttK (jB (Lm (OS (BE 533652 0xb1d60127fc102ccd9f28d48848385e109ebb00a0) (KM (BE 668823 0x271fedd049f782026b70d9f03624043e75018101a06c00575c5a087a0) (KM (AjA 0x5e0c3f800037a38e83848d31392120e02162426e20) (AeI 0x1bc8c07e0e0707a4eccd9e025fe93b1f04189813d50411be0)))) (Xm (llR 0x7afe45381ef983e01806bf80e1190e6b785fc4aaa0308c4f0184a6201bc45f69b062) (KA 107 (BE 1074328 0x1ba99e043f71afc2304605fda3c48223dd1ea88485a5e6b047c28e0900f06bc8f128e1b21e1) Bsg))) (BE 803993 0x3d6ac11faf0be0a055586c264b32707e20336f893880584205e0dcafae9cc8a2)) (Lm (OS BCB (Aif 0x1e059ede46170380fe4ec7c264f39f81cf3b1f04189813d50411be0)) (ttD (BE 533402 0x301cef023f2c5041f75db678f94e008e23ce1728a52c6486ea019d2) (KA 102 (lly 0x2f045e7f69e49e07e0e0707afcded60998888e46e742370f09863f9c6e2) (Wj (BE 939160 0x1374be047fe2f84c030366b91a1211a65813c44c1911d044981a2c02a49e8898c2) (BE 664727 0x3c07fce043cfb7cdf040acf0c2933be20c69ec8f0e02c1b226e1a2)))))) (llR 0x42302ff282fe1705c6530877597c17e2b1ada6122f8a020197c2e01016071addc470)))))))))) (BE 664466 0x238187bc41216063c70c017cd3205016225dc3007f)) CIN)))) (BE 668305 0x1cf030ef10450468157c027428a5076490056c013)))))) (ttO A8a (BE 934803 0x47830f9e3030c84409bc848b803f822309e99c2a13863750182))))))))) (KM AwQ (KM (Kz (O4 (AeI 0x3fc3c1e42900022f2118a407f46e09e516044270714a08260) (BE 1070226 0x27e1304c9100408bca238a6027d12c0c649f02930060a68284e0)) (O4 (AeI 0x13e12092600008bc86615013d780bc96c089603129c4042) (llY 0x9f84c1324401022f288629809f44b03180c29f02934050a68284e0))) (Kz (ttO (BE 935315 0x7f83c0f10a40084a8614807e7208dc09227f01084e070a48204c0) (BE 1070483 0x13f04c0989100284d43853009e7285f00c624f80a2600605320a09c0)) (O4 (BE 935315 0x27c12048980020a890660a804eaf00bc4b60212c03094710082) (BE 1070484 0x4fc1302624400a1344a10c29804f512c06300c14f80a2680505320a09c0)))))) (ttO (KA 60 (KA 55 (BE 1201045 0x5fe1e0f07fd0c04ffd0e035de5f027c1c47fa2f800403e3b219344e270) (KA 45 BZP (BE 930452 0xbf1861fe00319009f8086d704e023e0171700885e201052))) (KA 45 (KA 55 (BE 1205398 0x31f0c418831f234078033be97c83807fcea8445382fe03858f02c8708b8229d470b22) BZP) Zu)) (KA 45 (ttP (BE 1065878 0x25e04a04a25e88240c073a988f7804f922785180050518b428884520382) (BE 398732 0x3c000078ee940502c005caaf)) (ttz (BE 930707 0x5f860c1fd0021fda81009fcc9c411f24c4c922f7040a2) (BE 930708 0x2fc3060fe8010fe1d681009fcc9c411f24c4c922f7040a2)))))) h (by decide+kernel)
theorem FHb {zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw VW OR WA:ℤ}
 (KY:Cell .nr zo zg za zh zy zm zk zQ zl zR zT NC Ki zF zd zs NQ LO zi ze zb zH KQ zP zv zw)
 (AAo:AHb .nr zk zl zs za zd zo zi zb KQ zP zR zH zT zv)
 (ACr:Ki=0∨LO=0) (tr:ulQ ze zy zF zg Ki KQ LO zP zd True)
 (ACP:zs=max 0 (-WA))
 (joint:uoL zo zl zg Ki KQ LO zR zT zP zd WA)
 (OJ:uoO za ze zi zm zo zd Ki KQ LO)
 (L5:0≤6*zk-8*zs+za+3*zo-za%2+21*zi)
 (AD2:0≤OR)
 (Bhd:OR=0∨(OR=1∧ze=1∧zi=0∧zH=0∧0<za))
 (root:(zR-zT)%4=0)
 (Ag7:zR-zT-(zR-zT)%8≤VW)
 :0≤za+4*(zk+4*zH)-zl-2*zs+zd+2*zT+14*zi-12*zH-za%2+zP+VW:=by
 have st:0≤zi∧0≤zb∧zb≤zi∧0≤ze∧ze≤1∧0≤zH∧zi+zH≤ze:=by
  have b:=KY.bs;have H:=KY.h0;have h:=KY.hc;have e:=KY.hh;have U:=KY.data.site
  clear * - b H h e U
  omega
 obtain ⟨zX,zY,zU,NN,cx,cy,cu,cz,cf,cg,pick⟩:=KY.raw.AHq
 have non:=KY.nz rfl
 have new:=pick.new
 simp only [Tag.extra] at new
 have v1:=new.2.2.a
 have v2:=new.2.2.b
 have v3:=pick.quo rfl
 have BSd:=tr.1
 have CMa:=tr.2.1
 have CMb:=tr.2.2 True.intro
 have D6F:=AAo.1 rfl
 obtain ⟨Bjw,joint2,joint3,joint4⟩:=joint
 have Ci0:=Ci0 rfl KY OJ joint4.1
 have DgT:=OJ.2.2
 unfold Tri at cf cg BSd CMa CMb Bjw joint2 joint3 joint4
 have oji:0≤zo+zi:=by have a:=KY.data.leading;have m:=KY.data.middle;have y:=KY.data.source;have g:=KY.data.factor;have e:=KY.bs;clear * - a m y g e;omega
 have dji:0≤zd+zi:=by have e:=KY.data.Zd;have z:=KY.data.ABq;have bs:=KY.bs;clear * - bs e z oji;omega
 have Ccu:=KY.Ov
 have DSI:=KY.data.ALS
 have cone:=KY.one
 have ca:=KY.data.leading
 have ch:=KY.data.middle
 have cm:=KY.data.Sk
 have cmu:=KY.data.AD6
 have CIC:=KY.data.oA
 have cl:=KY.data.ADp
 have cpl:=KY.data.AEc
 have CAK:=KY.data.polar
 have cpi:=KY.data.Uu
 have cft:=KY.data.mX
 have CAL:=KY.data.AFy
 have cf0:=KY.data.ABq
 have cy0:=KY.data.source
 have cg0:=KY.g0
 have cG0:=KY.g1
 have cs:=KY.s0
 have Bmf:=KY.node
 have ctp:=KY.tp
 have cro:=KY.ro
 have Ccx:=KY.WW
 have CxB:=KY.AIl
 have caa:=KY.yr
 have cbb:=KY.data.Px
 have B6F:=KY.red
 have UG:(zR-zT)%4=0∧(zR-zT)%2=0∧(zX+zU)%2=0∧(zP-zd)%2=0∧
   zo=2*zd+zF∧za+zh=2*zo+zy∧NC=zo+2*zg∧zQ=zd+2*Ki∧
   2*zX=zk+4*zH-2*za-4*zR∧2*zY=zo+2*zg-zl-2*za-4*zR∧
   zU=zo+2*zg+zT-za-2*zR∧NN=zo+zg+KQ-za-zR:=by
  have a:=KY.data.factor
  have b:=KY.data.tX
  have c:=KY.data.Zd
  have d:=KY.data.ADu
  clear * - a b c d new non cx cy cu cz root
  omega
 by_contra! KG
 have x0:0≤(za/2):=OC UG ca
 have x1:0≤(za%2):=OB UG
 have x2:0≤(-1)*(za%2)+1:=OB UG
 have x3:0≤(zF):=OC UG cf0
 have x4:0≤(-1)*(zF)+1:=OC UG cf0
 have x5:0≤(zy):=OC UG cy0
 have x6:0≤(-1)*(zy)+1:=OC UG cy0
 have x7:0≤(zd)+(zi):=OC UG dji
 have x8:0≤2*(zd)+(zF)+(zi):=OC UG oji
 have x9:0≤(KQ):=OC UG caa
 have KW:0≤(zg):=OC UG cg0
 have LH:0≤(LO):=OC UG cbb
 have LS:0≤(Ki):=OC UG cG0
 have LU:0≤(zm):=OC UG cm
 have Kp:0≤4*(zd)+2*(zF)+4*(zg)+(-1)*(zm):=OC UG cmu
 have KN:0≤(-1)*(zm)+2*((zm+1)/2):=OB UG
 have La:0≤(zs):=OC UG cs
 have Ku:0≤(ze):=OC UG st
 have KV:0≤(-1)*(ze)+1:=OC UG st
 have KL:0≤(zi):=OC UG st
 have MI:0≤(zb):=OC UG st
 have MU:0≤(zH):=OC UG st
 have MJ:0≤(ze)+(-1)*(zi)+(-1)*(zH):=OC UG st
 have MD:0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+2*(zF)+(zy)+(zi):=OC UG ch
 have Mq:0≤4*(za/2)+2*(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+3*(zR)+4*((zR-zT)/4)+2*((zX+zU)/2)+(-1)*((zm+1)/2)+(zi)+(-2)*(zH):=OC UG CIC
 have NJ:(0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*((zo+2*zg-zl)/2)+2*(zi)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+((zo+2*zg-zl)/2)+(zm)+(zi)):=OC UG cl
 have Ms:(0≤2*(zd)+(zF)+2*(zg)+(-1)*(zm)+(-1)*((zm+1)/2)∨0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-2)*(zR)+(-1)*(zm)+(-1)*(zi)):=OC UG CAK
 have Lr:(0≤2*(zd)+(zF)+2*(zg)+(-1)*(zm)+(-1)*((zm+1)/2)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*(zR)+(zm)+(zi)):=OC UG CAK
 have NP:(0≤2*(za/2)+(za%2)+2*(zR)+(-1)*((zm+1)/2)+(zi)∨0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+2*(zR)+(zm)+(zi)):=OC UG cpl
 have Nb:(0≤(-1)*(ze)∨(0≤(-1)*(Ki)∨0≤(zF)+(-1))):=OD UG Bmf st
 have Nk:(0≤(-1)*(ze)∨(0≤(-1)*(zy)∨0≤(zg)+(-1))):=OD UG Bmf st
 have OV:(0≤(-1)*(ze)∨(0≤(-1)*(zg)∨0≤(zy)+(-1))):=OD UG Bmf st
 have PK:(0≤(-1)*(zg)∨0≤(-1)*(KQ)):=OC UG B6F
 have O9:(0≤(-1)*(Ki)∨0≤(-1)*(LO)):=OC UG ACr
 have RG:(0≤2*(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+2*(Ki)+(zR)∨0≤2*(za/2)+(za%2)+(-1)*(zF)+4*(Ki)+2*(zR)+(-1)*((zm+1)/2)+(-1)*(ze)+(zi)+1):=OC UG Ccx
 have Ri:(0≤(-1)*(zg)∨0≤2*(za/2)+(za%2)+2*(zd)+4*(Ki)+(-1)*(zm)+(ze)+(-1)*(zi)):=OC UG CxB
 have TU:0≤8*(za/2)+4*(za%2)+(-4)*(zd)+(-2)*(zF)+(-4)*(zg)+7*(zR)+4*((zR-zT)/4)+4*((zX+zU)/2)+3*(zi)+(-4)*(zH):=OC UG ctp
 have TG:(0≤(-1)*(zs)∨(0≤(-1)*(LO)+(-1)*(zR)+(-1)*(zs)∨0≤(-1)*(Ki)+(-1)*(zR)+4*((zR-zT)/4)+(-1)*(zs))):=OC UG CAL
 have VE:0≤((zP-zd)/2):=OC UG non
 have VX:0≤(zd)+((zP-zd)/2):=OC UG non
 have Xa:(0≤(zd)+(-1)*(zg)+(zR)+2*((zP-zd)/2)+(zi)∨0≤2*(za/2)+(za%2)+(-1)*(zF)+(-1)*(zy)+2*(zR)+4*((zP-zd)/2)+(-1)*((zm+1)/2)+(zi)+1):=OC UG non
 have Xd:(0≤2*(za/2)+(za%2)+4*(zR)+(-16)*((zR-zT)/4)+3*(zi)+1∨(0≤4*(zR)+(-16)*((zR-zT)/4)+4*(zm)+(-1)*(ze)+4*(zi)+1∨0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-1)*(zy)+4*(zR)+(-16)*((zR-zT)/4)+2*(zm)+2*(zi)+1)):=OD UG cft cpi
 have Xk:(0≤(-1)*(zs)∨(0≤(-1)*(zF)+(-4)*(zR)+16*((zR-zT)/4)+(-4)*(zs)∨(0≤2*(za/2)+(za%2)+(-4)*(LO)+(-4)*(zs)+3*(zi)∨(0≤(-4)*(LO)+4*(zm)+(-4)*(zs)+(-1)*(ze)+4*(zi)∨0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-1)*(zy)+(-4)*(LO)+2*(zm)+(-4)*(zs)+2*(zi))))):=OD UG CAL cpi
 have pQ:(0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-1)*(zR)+(-4)*((zR-zT)/4)+(-2)*((zX+zU)/2)∨0≤2*(za/2)+(za%2)+2*(zR)+(-1)*((zo+2*zg-zl)/2)):=OC UG cf
 have sN:(0≤(zg)+(-1)*(KQ)+(-4)*((zR-zT)/4)∨0≤2*(zd)+(zF)+2*(zg)+(zR)+(-4)*((zR-zT)/4)+(-1)*((zo+2*zg-zl)/2)):=OC UG cg
 have sO:(0≤2*(zd)+(zF)+(zg)+(KQ)+(zR)+(-1)*((zo+2*zg-zl)/2)∨0≤(-1)*(zg)+(KQ)+4*((zR-zT)/4)):=OC UG cg
 have x46:(0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(-1)*(zR)+4*((zR-zT)/4)+((zo+2*zg-zl)/2)∨0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zg)+(-1)*(KQ)+(-1)*(zR)+((zo+2*zg-zl)/2)):=OC UG cg
 have x47:(0≤(-1)*(zy)+4*(KQ)+(ze)∨0≤(-4)*(zg)+4*(KQ)+(ze)):=OC UG BSd
 have yM:(0≤(zy)+(-4)*(zg)∨0≤(zy)+(-4)*(KQ)+(-1)*(ze)):=OC UG BSd
 have x49:(0≤4*(zg)+(-4)*(KQ)+(-1)*(ze)∨0≤(-1)*(zy)+4*(zg)):=OC UG BSd
 have x50:(0≤(-1)*(zF)+4*(LO)+(ze)∨0≤(-4)*(Ki)+4*(LO)+(ze)):=OC UG CMa
 have x51:(0≤(zF)+(-4)*(Ki)∨0≤(zF)+(-4)*(LO)+(-1)*(ze)):=OC UG CMa
 have x52:(0≤4*(Ki)+(-4)*(LO)+(-1)*(ze)∨0≤(-1)*(zF)+4*(Ki)):=OC UG CMa
 have x53:(0≤(-1)*(zF)+(zy)+(-4)*(KQ)+4*(LO)∨0≤(zy)+4*(LO)+(-4)*((zP-zd)/2)):=OC UG CMb
 have x54:(0≤(zF)+4*(KQ)+(-4)*((zP-zd)/2)∨0≤(zF)+(-1)*(zy)+4*(KQ)+(-4)*(LO)):=OC UG CMb
 have x55:(0≤(-1)*(zy)+(-4)*(LO)+4*((zP-zd)/2)∨0≤(-1)*(zF)+(-4)*(KQ)+4*((zP-zd)/2)):=OC UG CMb
 have x56:(0≤(-1)*(zg)+(-1)*(LO)+((zP-zd)/2)∨0≤(-1)*(Ki)+(-1)*(KQ)+((zP-zd)/2)):=OC UG joint4
 have x57:(0≤(zg)+(-1)*(Ki)+(-1)*(KQ)+(LO)∨0≤(zg)+(LO)+(-1)*((zP-zd)/2)):=OC UG joint4
 have x58:(0≤(Ki)+(KQ)+(-1)*((zP-zd)/2)∨0≤(-1)*(zg)+(Ki)+(KQ)+(-1)*(LO)):=OC UG joint4
 have x59:(0≤(-1)*(LO)+(-1)*(zR)+(WA)∨0≤(-1)*(Ki)+(-1)*(zR)+4*((zR-zT)/4)+(WA)):=OC UG Bjw
 have x60:(0≤(-1)*(Ki)+(LO)+4*((zR-zT)/4)∨0≤(LO)+(zR)+(-1)*(WA)):=OC UG Bjw
 have x61:(0≤(Ki)+(zR)+(-4)*((zR-zT)/4)+(-1)*(WA)∨0≤(Ki)+(-1)*(LO)+(-4)*((zR-zT)/4)):=OC UG Bjw
 have x62:(0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zg)+(LO)+(-1)*(zR)+4*((zR-zT)/4)+(-1)*((zP-zd)/2)+((zo+2*zg-zl)/2)∨0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zg)+(-1)*(KQ)+(LO)+(-1)*(WA)+((zo+2*zg-zl)/2)):=OC UG joint2
 have x63:(0≤(-1)*(KQ)+(zR)+(-4)*((zR-zT)/4)+((zP-zd)/2)+(-1)*(WA)∨0≤2*(zd)+(zF)+(zg)+(-1)*(LO)+(zR)+(-4)*((zR-zT)/4)+((zP-zd)/2)+(-1)*((zo+2*zg-zl)/2)):=OC UG joint2
 have x64:(0≤2*(zd)+(zF)+(zg)+(KQ)+(-1)*(LO)+(WA)+(-1)*((zo+2*zg-zl)/2)∨0≤(KQ)+(-1)*(zR)+4*((zR-zT)/4)+(-1)*((zP-zd)/2)+(WA)):=OC UG joint2
 have x65:(0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zg)+(Ki)+(-1)*(zR)+(-1)*((zP-zd)/2)+((zo+2*zg-zl)/2)∨0≤(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(Ki)+(-1)*(WA)+((zo+2*zg-zl)/2)):=OC UG joint3
 have x66:(0≤(-1)*(zg)+(zR)+((zP-zd)/2)+(-1)*(WA)∨0≤2*(zd)+(zF)+(zg)+(-1)*(Ki)+(zR)+((zP-zd)/2)+(-1)*((zo+2*zg-zl)/2)):=OC UG joint3
 have x67:(0≤2*(zd)+(zF)+2*(zg)+(-1)*(Ki)+(WA)+(-1)*((zo+2*zg-zl)/2)∨0≤(zg)+(-1)*(zR)+(-1)*((zP-zd)/2)+(WA)):=OC UG joint3
 have x68:(0≤(-1)*(zm)∨(0≤2*(za/2)+(za%2)+(-1)*(zF)+4*(Ki)+(-1)*(zm)+(-1)*(zi)∨0≤2*(za/2)+(za%2)+2*(zd)+4*(Ki)+2*(KQ)+(-1)*(zm)+(ze)+(-1)*(zi))):=OC UG DgT
 have x69:(0≤(-1)*(zm)∨(0≤2*(za/2)+(za%2)+(-1)*(zF)+4*(Ki)+(-1)*(zm)+(-1)*(zi)∨(0≤(-2)*(za/2)+(-1)*(za%2)+4*(zd)+8*(Ki)+4*(KQ)+(-2)*(zm)+(-1)*(ze)+(zi)+2∨0≤2*(zd)+4*(Ki)+2*(KQ)+(-1)*(zm)+(-1)*((zm+1)/2)+(-1)*(ze)+1))):=OC UG DgT
 have x70:0≤(WA)+(zs):=OC UG ACP
 have x71:(0≤(-1)*(zs)∨0≤(-1)*(WA)+(-1)*(zs)):=OC UG ACP
 have x72:0≤2*(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)*(zg)+(zR)+4*((zR-zT)/4)+2*((zX+zU)/2)+(-2)*(zX/2):=OB UG
 have x73:0≤(-2)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+2*(zg)+(-1)*(zR)+(-4)*((zR-zT)/4)+(-2)*((zX+zU)/2)+2*(zX/2)+1:=OB UG
 have x74:0≤(-2)*(za/2)+(-1)*(za%2)+(-2)*(zR)+((zo+2*zg-zl)/2)+(-2)*(zY/2):=OB UG
 have x75:0≤2*(za/2)+(za%2)+2*(zR)+(-1)*((zo+2*zg-zl)/2)+2*(zY/2)+1:=OB UG
 have x76:0≤(zg)+(-1)*(KQ)+(-2)*((zg-KQ)/2):=OB UG
 have x77:0≤(-1)*(zg)+(KQ)+2*((zg-KQ)/2)+1:=OB UG
 have x78:0≤25*(za/2)+12*(za%2)+(-13)*(zd)+(-10)*(zF)+(-16)*(zg)+18*(zR)+24*((zR-zT)/4)+3*((zP-zd)/2)+12*((zX+zU)/2)+4*((zo+2*zg-zl)/2)+(-1)*(zs)+14*(zi)+(-3)*(zb)+(-12)*(zH):=OC UG D6F
 have x79:0≤5*(za/2)+2*(za%2)+(-1)*(zd)+(-1)*(zF)+(-2)*(zg)+3*(zR)+4*((zR-zT)/4)+((zP-zd)/2)+2*((zX+zU)/2)+(-1)*(zs)+2*(zi)+(-2)*(zH):=OC UG Ci0
 have x80:0≤50*(za/2)+24*(za%2)+(-18)*(zd)+(-9)*(zF)+(-24)*(zg)+36*(zR)+48*((zR-zT)/4)+24*((zX+zU)/2)+(-8)*(zs)+21*(zi)+(-24)*(zH):=OC UG L5
 have x81:0≤(OR):=OC UG AD2
 have x82:0≤2*(za/2)+(za%2)+(-1)*(OR):=OD UG Bhd ca
 have x83:0≤(-1)*((zR-zT)/4)+2*((zR-zT)/8)+1:=OB UG
 have x84:0≤(VW)+(-8)*((zR-zT)/8):=OC UG Ag7
 have x85:0≤(-34)*(za/2)+(-16)*(za%2)+16*(zd)+9*(zF)+18*(zg)+(-26)*(zR)+(-24)*((zR-zT)/4)+(-2)*((zP-zd)/2)+(-16)*((zX+zU)/2)+(-2)*((zo+2*zg-zl)/2)+2*(zs)+(-14)*(zi)+12*(zH)+(-1)*(VW)+(-1):=OC UG KG
 have x86:(0≤((zR-zT)/8)∨0≤(-1)*((zR-zT)/8)+(-1)):=OB ca
 have x87:(0≤(zR)+(zX/2)+(-1)∨0≤(-1)*(zR)+(-1)*(zX/2)):=OB ca
 have x88:(0≤2*(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+(zR)+2*((zR-zT)/4)+((zX+zU)/2)+(-1)*(zH)+(-2)∨0≤(-2)*(za/2)+(-1)*(za%2)+(zd)+(zF)+(zg)+(-1)*(zR)+(-2)*((zR-zT)/4)+(-1)*((zX+zU)/2)+(zH)+1):=OB ca
 have x89:(0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-3)*(zg)+(-1)*(KQ)+2*(zR)+4*((zR-zT)/4)+2*((zX+zU)/2)+(-2)∨0≤(-4)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+3*(zg)+(KQ)+(-2)*(zR)+(-4)*((zR-zT)/4)+(-2)*((zX+zU)/2)+1):=OB ca
 have x90:(0≤((zX+zU)/2)+(-1)*(zX/2)+(-1)∨0≤(-1)*((zX+zU)/2)+(zX/2)):=OB ca
 have x91:(0≤(VW)+(-2)∨0≤(-1)*(VW)+1):=OB ca
 have x92:(0≤((zR-zT)/4)+(-2)∨0≤(-1)*((zR-zT)/4)+1):=OB ca
 have x93:(0≤((zR-zT)/8)+(-1)∨0≤(-1)*((zR-zT)/8)):=OB ca
 have x94:(0≤4*(za/2)+2*(za%2)+(-4)*(zd)+(-2)*(zF)+(-3)*(zg)+(-1)*(KQ)+2*(zR)+4*((zR-zT)/4)+2*((zX+zU)/2)+(-1)∨0≤(-4)*(za/2)+(-2)*(za%2)+4*(zd)+2*(zF)+3*(zg)+(KQ)+(-2)*(zR)+(-4)*((zR-zT)/4)+(-2)*((zX+zU)/2)):=OB ca
 have x95:(0≤((zg-KQ)/2)∨0≤(-1)*((zg-KQ)/2)+(-1)):=OB ca
 have x96:(0≤(za%2)+(-1)∨0≤(-1)*(za%2)):=OB ca
 have x97:(0≤((zX+zU)/2)+((zo+2*zg-zl)/2)+(-1)∨0≤(-1)*((zX+zU)/2)+(-1)*((zo+2*zg-zl)/2)):=OB ca
 have x98:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+(-3)∨0≤(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+2):=OB ca
 have x99:(0≤(za/2)+(-1)*(zd)+1∨0≤(-1)*(za/2)+(zd)+(-2)):=OB ca
 have BWC:(0≤(zR)+((zP-zd)/2)+1∨0≤(-1)*(zR)+(-1)*((zP-zd)/2)+(-2)):=OB ca
 have BWD:(0≤(-1)*(zg)+2*((zR-zT)/4)+(-1)*((zg-KQ)/2)+(-2)∨0≤(zg)+(-2)*((zR-zT)/4)+((zg-KQ)/2)+1):=OB ca
 have BZ0:(0≤(zR)+((zP-zd)/2)∨0≤(-1)*(zR)+(-1)*((zP-zd)/2)+(-1)):=OB ca
 have BZ1:(0≤2*(zR)+((zX+zU)/2)+(-1)∨0≤(-2)*(zR)+(-1)*((zX+zU)/2)):=OB ca
 have BeO:(0≤(-2)*(zR)+((zo+2*zg-zl)/2)+(-1)∨0≤2*(zR)+(-1)*((zo+2*zg-zl)/2)):=OB ca
 have BeP:(0≤2*(zR)+((zX+zU)/2)∨0≤(-2)*(zR)+(-1)*((zX+zU)/2)+(-1)):=OB ca
 have BeQ:(0≤(-1)*(zg)+2*((zR-zT)/4)+(-2)∨0≤(zg)+(-2)*((zR-zT)/4)+1):=OB ca
 have BeR:(0≤(za/2)+(-1)∨0≤(-1)*(za/2)):=OB ca
 have BeS:(0≤(-1)*(zg)+2*((zR-zT)/4)+(-1)*((zg-KQ)/2)+(-1)∨0≤(zg)+(-2)*((zR-zT)/4)+((zg-KQ)/2)):=OB ca
 have BeT:(0≤(-2)*(zg)+(zX/2)+(-1)∨0≤2*(zg)+(-1)*(zX/2)):=OB ca
 have BeU:(0≤(zg)+(-1)∨0≤(-1)*(zg)):=OB ca
 have BeV:(0≤(za/2)+(-1)*(zd)∨0≤(-1)*(za/2)+(zd)+(-1)):=OB ca
 have Biz:(0≤2*(zd)+(zF)+(zR)∨0≤(-2)*(zd)+(-1)*(zF)+(-1)*(zR)+(-1)):=OB ca
 have Bnv:(0≤(zg)+(zR)∨0≤(-1)*(zg)+(-1)*(zR)+(-1)):=OB ca
 have Bnw:(0≤(Ki)+(KQ)+(-1)*((zP-zd)/2)+(-1)∨0≤(-1)*(Ki)+(-1)*(KQ)+((zP-zd)/2)):=OB ca
 have Bnx:(0≤(za/2)+(zd)+(-2)∨0≤(-1)*(za/2)+(-1)*(zd)+1):=OB ca
 have Bny:(0≤((zg-KQ)/2)+(-1)∨0≤(-1)*((zg-KQ)/2)):=OB ca
 have Bnz:(0≤(zR)+(zY/2)∨0≤(-1)*(zR)+(-1)*(zY/2)+(-1)):=OB ca
 have Bn0:(0≤(-2)*(zg)+(zX/2)∨0≤2*(zg)+(-1)*(zX/2)+(-1)):=OB ca
 have Bn1:(0≤(-1)*(zg)+2*((zR-zT)/4)+(-1)∨0≤(zg)+(-2)*((zR-zT)/4)):=OB ca
 have Bn2:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+(-1)∨0≤(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)):=OB ca
 have Bn3:(0≤2*(zg)+((zo+2*zg-zl)/2)+(-1)∨0≤(-2)*(zg)+(-1)*((zo+2*zg-zl)/2)):=OB ca
 have Bn4:(0≤3*(zR)+4*((zR-zT)/4)+(-1)∨0≤(-3)*(zR)+(-4)*((zR-zT)/4)):=OB ca
 have Bn5:(0≤(zi)+(-1)∨0≤(-1)*(zi)):=OB ca
 have Bn6:(0≤(zH)+(-1)∨0≤(-1)*(zH)):=OB ca
 have Bn7:(0≤(Ki)+(KQ)+(-1)*((zP-zd)/2)∨0≤(-1)*(Ki)+(-1)*(KQ)+((zP-zd)/2)+(-1)):=OB ca
 have Bn8:(0≤(-3)*(zg)+4*((zR-zT)/4)+(-1)∨0≤3*(zg)+(-4)*((zR-zT)/4)):=OB ca
 have BtQ:(0≤(za/2)+(-1)*(zd)+(-1)∨0≤(-1)*(za/2)+(zd)):=OB ca
 have BtR:(0≤2*(zR)+((zX+zU)/2)+1∨0≤(-2)*(zR)+(-1)*((zX+zU)/2)+(-2)):=OB ca
 have BtS:(0≤2*(zg)+((zo+2*zg-zl)/2)∨0≤(-2)*(zg)+(-1)*((zo+2*zg-zl)/2)+(-1)):=OB ca
 have BtT:(0≤(zg)+(zR)+(-1)∨0≤(-1)*(zg)+(-1)*(zR)):=OB ca
 have BtU:(0≤(-1)*(zg)+2*((zR-zT)/4)+(-1)*((zg-KQ)/2)∨0≤(zg)+(-2)*((zR-zT)/4)+((zg-KQ)/2)+(-1)):=OB ca
 have BtV:(0≤((zP-zd)/2)+(-2)∨0≤(-1)*((zP-zd)/2)+1):=OB ca
 have BtW:(0≤(-2)*(zg)+4*((zR-zT)/4)+(-1)*((zP-zd)/2)∨0≤2*(zg)+(-4)*((zR-zT)/4)+((zP-zd)/2)+(-1)):=OB ca
 have BtX:(0≤(-3)*(zg)+(Ki)+(-1)∨0≤3*(zg)+(-1)*(Ki)):=OB ca
 have B7L:(0≤((zR-zT)/4)+(-1)∨0≤(-1)*((zR-zT)/4)):=OB ca
 have B7M:(0≤((zX+zU)/2)+((zo+2*zg-zl)/2)∨0≤(-1)*((zX+zU)/2)+(-1)*((zo+2*zg-zl)/2)+(-1)):=OB ca
 have B7N:(0≤2*(za/2)+(za%2)+(-1)*(zd)+(-1)*(zF)+(-1)*(zg)+(zR)+2*((zR-zT)/4)+((zX+zU)/2)+(-1)*(zH)+(-1)∨0≤(-2)*(za/2)+(-1)*(za%2)+(zd)+(zF)+(zg)+(-1)*(zR)+(-2)*((zR-zT)/4)+(-1)*((zX+zU)/2)+(zH)):=OB ca
 have B7O:(0≤(-2)*(zg)+4*((zR-zT)/4)+(-1)*((zP-zd)/2)+(-1)∨0≤2*(zg)+(-4)*((zR-zT)/4)+((zP-zd)/2)):=OB ca
 have B7P:(0≤2*(zd)+(zF)+(-2)∨0≤(-2)*(zd)+(-1)*(zF)+1):=OB ca
 have B7Q:(0≤(zg)+(LO)+(-1)*((zP-zd)/2)∨0≤(-1)*(zg)+(-1)*(LO)+((zP-zd)/2)+(-1)):=OB ca
 have CFQ:(0≤(zd)∨0≤(-1)*(zd)+(-1)):=OB ca
 have CFR:(0≤(zg)+(LO)+(-1)*((zP-zd)/2)+(-1)∨0≤(-1)*(zg)+(-1)*(LO)+((zP-zd)/2)):=OB ca
 have CFS:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)∨0≤(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-1)):=OB ca
 have CFT:(0≤(-1)*(za/2)+(-1)*(za%2)+2*(zd)+(zF)+1∨0≤(za/2)+(za%2)+(-2)*(zd)+(-1)*(zF)+(-2)):=OB ca
 have CPT:(0≤(za/2)+(-2)*(zd)+(-1)∨0≤(-1)*(za/2)+2*(zd)):=OB ca
 exact cert (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (za/2)) (.branch 2 (.leaf (za%2)) (.leaf (zd)))) (.branch 5 (.branch 4 (.leaf (zF)) (.leaf (zy))) (.branch 6 (.leaf (zg)) (.leaf (Ki))))) (.branch 10 (.branch 8 (.leaf (KQ)) (.branch 9 (.leaf (LO)) (.leaf (zR)))) (.branch 12 (.branch 11 (.leaf ((zR-zT)/4)) (.leaf ((zP-zd)/2))) (.branch 13 (.leaf (WA)) (.leaf ((zX+zU)/2)))))) (.branch 21 (.branch 17 (.branch 15 (.leaf ((zo+2*zg-zl)/2)) (.branch 16 (.leaf (zm)) (.leaf ((zm+1)/2)))) (.branch 19 (.branch 18 (.leaf (zs)) (.leaf (ze))) (.branch 20 (.leaf (zi)) (.leaf (zb))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (zH)) (.leaf (zv))) (.branch 24 (.leaf (zX/2)) (.leaf (zY/2)))) (.branch 27 (.branch 26 (.leaf ((zg-KQ)/2)) (.leaf (OR))) (.branch 28 (.leaf (VW)) (.leaf ((zR-zT)/8))))))) ⟨⟨⟨⟨⟨⟨⟨x0,x1⟩,⟨x2,x3⟩⟩,⟨⟨x4,x5⟩,⟨x6,⟨x7,x8⟩⟩⟩⟩,⟨⟨⟨x9,KW⟩,⟨LH,LS⟩⟩,⟨⟨LU,Kp⟩,⟨KN,⟨La,Ku⟩⟩⟩⟩⟩,⟨⟨⟨⟨KV,KL⟩,⟨MI,MU⟩⟩,⟨⟨MJ,MD⟩,⟨Mq,⟨NJ,Ms⟩⟩⟩⟩,⟨⟨⟨Lr,NP⟩,⟨Nb,Nk⟩⟩,⟨⟨OV,PK⟩,⟨O9,⟨RG,Ri⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨TU,TG⟩,⟨VE,VX⟩⟩,⟨⟨Xa,Xd⟩,⟨Xk,⟨pQ,sN⟩⟩⟩⟩,⟨⟨⟨sO,x46⟩,⟨x47,yM⟩⟩,⟨⟨x49,x50⟩,⟨x51,⟨x52,x53⟩⟩⟩⟩⟩,⟨⟨⟨⟨x54,x55⟩,⟨x56,x57⟩⟩,⟨⟨x58,x59⟩,⟨x60,⟨x61,x62⟩⟩⟩⟩,⟨⟨⟨x63,x64⟩,⟨x65,⟨x66,x67⟩⟩⟩,⟨⟨x68,x69⟩,⟨x70,⟨x71,x72⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨x73,x74⟩,⟨x75,x76⟩⟩,⟨⟨x77,x78⟩,⟨x79,⟨x80,x81⟩⟩⟩⟩,⟨⟨⟨x82,x83⟩,⟨x84,x85⟩⟩,⟨⟨x86,x87⟩,⟨x88,⟨x89,x90⟩⟩⟩⟩⟩,⟨⟨⟨⟨x91,x92⟩,⟨x93,x94⟩⟩,⟨⟨x95,x96⟩,⟨x97,⟨x98,x99⟩⟩⟩⟩,⟨⟨⟨BWC,BWD⟩,⟨BZ0,BZ1⟩⟩,⟨⟨BeO,BeP⟩,⟨BeQ,⟨BeR,BeS⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨BeT,BeU⟩,⟨BeV,Biz⟩⟩,⟨⟨Bnv,Bnw⟩,⟨Bnx,⟨Bny,Bnz⟩⟩⟩⟩,⟨⟨⟨Bn0,Bn1⟩,⟨Bn2,Bn3⟩⟩,⟨⟨Bn4,Bn5⟩,⟨Bn6,⟨Bn7,Bn8⟩⟩⟩⟩⟩,⟨⟨⟨⟨BtQ,BtR⟩,⟨BtS,BtT⟩⟩,⟨⟨BtU,BtV⟩,⟨BtW,⟨BtX,B7L⟩⟩⟩⟩,⟨⟨⟨B7M,B7N⟩,⟨B7O,⟨B7P,B7Q⟩⟩⟩,⟨⟨CFQ,CFR⟩,⟨CFS,⟨CFT,CPT⟩⟩⟩⟩⟩⟩⟩⟩
end Nr78T
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
