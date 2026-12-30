import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
local notation "OB" a:arg => (by clear * - a;omega)
local notation "OA" => (by clear * - ;omega)
set_option Elab.async false
set_option linter.all false
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def O5 (a k s d:Nat):Nat:=Nat.xor (Nat.shiftLeft a k) (Nat.shiftLeft d s)
private def Qt (a k s d:Nat):Nat:=Nat.xor (Nat.shiftRight a k) (Nat.shiftLeft d s)
private def oU:=0x990a22042549a2410d120470d523
private def kY:=0x7ebe37f3e8d39cb0dc9b3d331c6e6184dbac333cfb732c9b8f
private def iZ:=0x680001ce054402082e600c0010002000c70342018006c001100ee038c0d001a6010002c000900800102011c0d200b0
private def oJ:=0x1a00001c480e9000e6018001d00018006040374034080600068c020100208072c0d00068701600024000a20300018180e140d0802c0
private def rZ:=0x8c00c00a04016081189005020200801a88010100d80046040204800c100a8e04a1008c3006000048200904030000601004020151408c200240
private def jY:=0x2e72c2984ee0ee5051121222600b60602b60562d83ee5821820185180181481230
private def oK:=0x140200a7814b04c0038c0a40042038a0724340005000aa0b0416182700206071c02982c0
private def tY:=0x11002001d7002c000742016340881003420a9060010400e101101017080440416020068400d0202a50054800a900002000404160380686
private def yG:=0x74e0b001d045880682ca0602041c122012e04880ec020d041a025490a90152000400805b038d06
private def yH:=0x2fc17f80ba13d2c3a93da04a20f60ff0132498608887a51ea6524661802000ad986
private def qY:=0x261500260bae09800ba3130424090ac29a4300e105e24d804d804d824d801302064416241626240024010382474113041626
private def zI:=0x2f88c000200f3801c900385030000380c0841802410108606000020181807041880830403120062000c4001e8002c4820c6
private def _hc:=0x1514015a28000800d6000ae0099801500005300a88021180a0280123000a2002480a008140401d8c01050020b00840010820051002a200416
private def yF:=0xd80800a7030700a801c100b5036002c002d20543006102a303600223036605a00864086601c001c0007000d90866
private def _he:=0x130a8026174f73184c00ba3260890245610bc301c2178a6c04d809b0536009814d832b005890b13240048020e109821626
private def _hf:=0x261bd4004000b005d700f4c0130002e9809840240c0750802b1005e3000e200bc81360826c403a8a02b00058a00b16024000480400e480b16
private def _hg:=0x14270167eb82817079689c3084efd0344618200ad86
private def _hh:=0x1d0c68505800e822c403414b0301040e052c09a8244072c106820d012a485480a900020040296041c28d06
private def _hi:=0x71805e1ca0b007043e01a296180881c29613c1220e5863401a20d04a885402a082052ce346
private def _hj:=0x20905114110892b1431009686
private def _hk:=0x96cd00400e8c0d1603a7025a00d080d12004200e180f84038601f50343004d00260013000080040c038a0686
private def _hl:=0x19402001d2825880058000e840965003420328e000840021001c1025820350400e1012c500d0001a18054a00a9001522003cc00e280686
private def _hm:=0x6802007400190004083410058c03af034100d100402004100c0001140088018403408065002a2006100600054005c60181002281a0403200193
private def _hn:=0xa0c210e100b783420802004208110290845041c08e8b1d090800840108414482880d5085611d0f08048401083
private def _ho:=0x10c02003a000212034080060002c28074f0218401a180040803820078200f1001e08038401a020085001a0802c100b0000d0001a0802010070e03404010800213
private def _hp:=0x5453a1b4061066840201d04120684200820470a0851c234006803442121080ec01621c3b404680343
private def _hq:=0x5a101e201c9d00b025001ca007001c700f3001001920349002200e500e80340034600940090009b0346
private def _hr:=0xb10a008064807600f8506470583068402880082038503880d000d0003e003e401e401e001e1020303850d0103e003e3
private def _hs:=0x8d0900c168b16870468024110440a01014208c210400200104008c1104109242080208004a004a5128506c408c5208104a004a21280
private def _ht:=0xc004324307c30704304607d003013406040111000b02088108800b01088104401104680018a018a4174417401741100111010b05680118a018a3
private def _hu:=0x80072f8212210a90c48900100904105002050211810be0017002f8011808be043b0904004100054802a5617841182a08042a401523
private def _hv:=0xd80081aa0c134185e0317c0015c0039e18354104d2006c04410300a0102e000bc0805c080b8005e0202e0402e290400089c0113b014008170105e0a410042270044e3
private def _hw:=0xb602e021080844809c402d8a009080061005410b28009b0011010540004d8416504012080f00027000038000700024302a0601c000a800150100606015080380004c10270200380007100380
private def _hx:=0xf2c00580152c33480e843340164ef905176179611f2166846682b8c285a185a3162116212b812b9085a62b81
private def _hy:=0x1a73420805106127a4d03570504238470a644c438430281684190b189310439da3161
private def _hz:=0x2c403f0438569181f80fc0350b1c8f3f180ca6108847e10305e647995f217ca03e1177df28
private def _hA:=0x35003388148408e20bc082918a000500808e1425282d4284a884a514008084204221030881882c620420
private def _hB:=0x2b8000010000500005900a0b008100128607c000f82815c2010040c6140602004410319403008038180c09018020301018c200c0b
private def _hC:=0xb200000810167005e30570015c4081040b2100234022103b881b0006c081b0103b841b0606c0004c1013340ee3036000d8b
private def _hD:=0x41278561200d01a21a4342402104e13c0784f04e0b4668c04102283388f84541f0
private def _hE:=0x1c9c00001f800331404bea024750393801c9d40e4e401f4205d828041900220205d880a9608041880a36601063019e00091cc048e0033c1019e080045c020d402470
private def _hF:=0xc2440050a031650c068068834d0411c21001021013011841611830e02c40e12411021c30c00ca2c0
private def _hG:=0x825037c38105f081f14691f242447e23f465932c25100608304a205111491f932c80c0
private def _hH:=0xb6706aa41062e0f13e11b5c9420d12d8cd00b453434d14d093483500348a481a4b61268134a6885b8
private def _hI:=0x7863891c0380d00d003803801c26821ce0867c138322bd010807a14211c02402412107a1
private def _hJ:=0x480ac0220468a141133050208104209a050449444b8213b05d843801c0940491cec1
private def _hK:=0x7a0c3a3908043829e125204a45262211047a121808880860a22022c2c58729284100820208242008409112
private def _hL:=0x940c3a390824f092902522931108823d090c0444043051101161410394942080410104121004204880a1d0
private def _hM:=0xf00007000c401c20b4a07001a00342024406800f681a20042038c0b0816202c202c00e081a5034a08441090120024202140d50211
private def _hN:=0xf002051803480b000c00d001a1017303c202c00d501a20042038c0b201620d4206940d2012002c602c009001210102038c0d50161
private def _hO:=0xd80812290a9012202080208502f103600a900d5b0a01014102e005e223e10ec005e123e1076002e3208915230a9205e202e005ed1521
private def _hP:=0x2640080a802202200a009c0460278080040054
private def _hQ:=0x2ca77119440922d1642a4d238481044725856b691a6040101a9a6
private def _hR:=0x5903ac0e90e31642c42a91a28430210e27c07c07c27c02c24843443462a02a10823412c4346
private def _hS:=0xe3265b4a2a1228701586b0110e51d2d11a10f11e8225a28f0
private def _hT:=0x7b6100801d1c098701d0800fd02104068201c0c008100e0c0931024c80841014500d00034100d0202a440a93000800209034140a90
private def _hU:=0x2a070099128024848024428c68c0823836c13831a5d04d07241209d06
private def _hV:=0x37c10ba11e960ea57a593c23fe0261811107a50f504c012921981004800800159986
private def _hW:=0x100a2011c4874043a50e316007411e4068602083850e20d003412f01099026009aef06
private def _hX:=0x2c53ac452880291645881e4d11c1202084712c1594d01a234604008065346
private def _hY:=0x9022401e03864cb14238b0e01523460421c51c8680684453446
private def _hZ:=0xd49ca02001c300d280160007040966012c80010006480ca90008800e10258c00e202598034600250054001504008301e140346
private def AWq:=0x890842110245e0181107100462050f10043
private def AVL:=0x1527a6072d1408822aa4698108e094028040860142509a00a81cc206717409c4
private def AVM:=0x2c721638f458eb69a104a0085108513401a03480842805014008010901282217409a4
private def AV6:=0xc402003a301a2802c000e84058a00d0c0c480010801c104b0025800350823c004b08258401a180a9402a400a90000400103007140686
private def AXp:=0x6255a036b0f4044d99ac73128d0604087030a047030515a001a006842b90ae02b844031c15a011a00683
private def AbW:=0x200284040912841424801013e07180818095035502aa0954115018c05380049009208c063e041c087001f003e0460095048c0538044900923
private def Adl:=0x180080e439a01c392006011a018ec0808021c0312408920849041c011d8096800d000126009300ec1058043b021a400400438083b0234008498024c44980
private def AbX:=0xb8004043d200b020160900d0402e0600801001010070300381019820038200701003010140001a00011200112000307001820180200703001800018201a010112001122000c0
private def Abk:=0xda04380960050da08820000921b850026838080b0220840a0080a04230608c104610230823020702208003dc01ee0480701c28460c07000382208083dc01ee401c0
private def AdG:=0x500415d0121040a003200dc05044e300c10a8604040b101020a884e0027804f409c6068027004e1060215100d001a1270213c027900d0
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
private abbrev JA:=(s 4 6 7 0x239d85d7410)
private abbrev JB:=(uOw 0x301364d183078c9895)
private abbrev JC:=(s 3 6 12 0x91150f20b20828d251)
private abbrev JD:=(uKB 0x4422510922469897)
private abbrev JE:=(uB6 0x1110a3464512260e12b1)
private abbrev JF:=(s 3 7 15 0x1861416266040204d42e4300a29)
private abbrev JG:=(jU 4262412 0x1e9c5c9ccc015c5c00b)
private abbrev JH:=(jU 4262287 0x7bbdb65cd376007de9660d)
private abbrev JI:=(uD 0x179030)
private abbrev JJ:=(uEg 0x814e40101546424040121542)
private abbrev JK:=(s 3 7 19 0x10a0c040451934480408491912040286a2)
private abbrev JL:=(uDl 0x7cf4d19347e1e6001d5e319c082fa)
private abbrev JM:=(uBb 0x206c0601990444338d042e0)
private abbrev JN:=(uAC 0x8380804544234760f362)
private abbrev JO:=(uEg 0xb3309036422434321a3911a0)
private abbrev JP:=(uFI 0x6641815484ca124164ca2)
private abbrev JQ:=(uBb 0x206c060184c882260d042e0)
private abbrev JR:=(uDf 0x3e82b)
private abbrev JS:=(uDf 0x3d86b)
private abbrev JT:=(uOw 0x21ad4e888902059610)
private abbrev JU:=(uFI 0x970e0a04a88b26204e713)
private abbrev JV:=(jU 3185291 0x3d394739ceb384af0)
private abbrev JW:=(uBH 0x3049a4814b2)
private abbrev JX:=(uAQ 0x895220292a67)
private abbrev JY:=(uCc 0xa33d52040a1520)
private abbrev JZ:=(uBa 0x23d)
private abbrev Ja:=(uP 0x407e9d5af)
private abbrev Jb:=(uBa 0x23c)
private abbrev Jc:=(d 12 Jb (d 40 (uNf 0xf3f01063100a6ae3f1c667) (uA6 0x9f0d01042450a120491b34e4d0ac)))
private abbrev Jd:=(uA6 oU)
private abbrev Je:=(uA6 (KB oU 93 0xb023))
private abbrev Jf:=(uA6 (KB oU 91 0x24109))
private abbrev Jg:=(uA6 (KB oU 91 0x3c10b))
private abbrev Jh:=(uL6 0x70e1e9e1128e5077284ddcaf3)
private abbrev Ji:=(uNf 0x74f4f6909d389ba0162eae3)
private abbrev Jj:=(uAC 0x50444a22872020282a20)
private abbrev Jk:=(uBa 0x25c)
private abbrev Jl:=(uW 0x924d412544202024432a20)
private abbrev Jm:=(uR 0x814080264226273520)
private abbrev Jn:=(d 40 (d 15 (d 65 (d 13 JZ (d 53 JT JU)) (jU 3185292 0x7a70cc739ceb094bf0)) Jk) Jm)
private abbrev Jo:=(d 10 (d 12 (d 68 (d 15 Jk (d 11 JR Jl)) (d 14 Jb (d 71 (d 40 Ji Jm) (d 15 Jk (uNf 0x1ebdd4414152549ba94bf0))))) Jn) (d 12 (d 68 (d 15 Jk (d 11 JR Jl)) (d 14 Jb (d 71 (d 40 Ji Jm) (d 15 Jk (uYK 0xf6dd9089944ea475533))))) Jn))
private abbrev Jp:=(uL 0x2469)
private abbrev Jq:=(jU 4266636 0x3c687c00134cb4c020b3)
private abbrev Jr:=(jU 3185546 0x1ed789492a4ad1877)
private abbrev Js:=(jU 4266897 0x7d9ef38a1a25a60001847cb4c020b3)
private abbrev Jt:=(d 138 Jr Js)
private abbrev Ju:=(d 138 (d 45 (uL 0x3e6d) Jr) Js)
private abbrev Jv:=(d 138 (d 45 (s 6 8 13 0x754341898f44418a424447834e) Jr) Js)
private abbrev Jw:=(uMD 0x787ffbd239a7a6000191f1c34c020b3)
private abbrev Jx:=(uYQ 0x783e20a20e2922a2e)
private abbrev Jy:=(d 15 Jq Js)
private abbrev Jz:=(uAA 0x58802135332121)
private abbrev J0:=(d 45 Jz (d 138 Jr Jy))
private abbrev J1:=(d 45 (uBH 0x2bc042d5232) Jr)
private abbrev J2:=(s 3 6 11 0x20954364868af79ab)
private abbrev J3:=(uDa 0x19828d5a04c91ba02449120)
private abbrev J4:=(s 2 6 11 0x1114441044c8841d0)
private abbrev J5:=(s 3 4 2 0x8e)
private abbrev J6:=(s 2 5 13 0x18810842c255210f0)
private abbrev J7:=(s 2 5 13 0x18810842c254290f0)
private theorem bk {c:Context} {g:AZV} (i:Nat) (l:known c (follow g i false) ->False) (r:known c (follow g i true) ->False) (h:known c g):False:=
 (choose h i).elim l r
private def NT:=XO d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH].getD i JA) (fun i=>[(uD),(s 3 6 9),(uB6),(s 4 7 8),(s 3 6 8),((fun t=>jU (t%268435456) (t>>>28))),(s 3 7 17),(s 2 8 22),(s 4 7 5),(s 3 7 14),(s 3 6 15),(s 2 8 23),(s 3 7 11),(s 3 6 14),(s 3 6 13),(s 3 7 13),(s 3 8 14),(s 3 6 18),(s 3 5 13),(s 3 8 16),(s 2 6 17),(s 3 5 12)].getD i (uD)) (uD) 6 3 5
theorem SdG {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq:ℤ}
 (r0:AFD x4 Kp x5)
 (r1:sX Kp x6)
 (r2:Avo KN Kp MJ)
 (r3:Af3 KN Kp MJ)
 (r4:Aa5 La Kp)
 (r5:CD4 La Kp x4 LH)
 (r6:Azl Ku x4 La)
 (r7:Aul KV Mq x0 KW x1)
 (r8:AGY x3 x8)
 (r9:ABR x4 x7)
 (NG:D5i Kp x4 x5)
 (NZ:0<=x4)
 (OI:0<=LH)
 (OZ:AUk x4 LH KL MD)
 (Pc:AFD MJ KL x9)
 (Nu:ABe MJ KL x9)
 (Qg:0<=Kp)
 (OP:AN7 x6 LS)
 (LQ:WB LU KN)
 (Oc:APf MD)
 (Ot:0<=Mq)
 (O6:WB MI Ku)
 (PM:AV8 MI x1)
 (Oo:AeC MU KV)
 (Pr:0<=x9)
 (PN:Ap2 x2 LS x4 x0)
 (VR:AyP x2 LS x4 x0)
 (UW:Ahc x3 KL x9 LU x4 x0)
 (Qo:Aa4 x2 x3)
 (PT:ATp x2 x3)
 (My:WB x9 KW)
 (TS:Bbf LU MU KL)
 (NA:sX x3 x8)
 (Vo:0<=-1+(-1)*LS+MU+x4+(-4)*x7)
 (Vg:oW x7)
 (WK:(0<=x0+2*x7\/0<=-1+(-1)*x0+(-2)*x7))
 (yk:(0<=x8+x0+2*x7\/0<=-1+(-1)*x8+(-1)*x0+(-2)*x7))
 (VH:(0<=-1+(-1)*La+Kp+(-3)*x1\/0<=La+(-1)*Kp+3*x1))
 (Sj:(0<=-1+x4+Kp+x5+(-2)*x7+(-1)*LS+x2+2*x0\/0<=(-1)*x4+(-1)*Kp+(-1)*x5+2*x7+LS+(-1)*x2+(-2)*x0))
 (XZ:(0<=-1+(-1)*x6+(-1)*x7+x9+(-1)*x0+(-1)*x8\/0<=x6+x7+(-1)*x9+x0+x8))
 (Tw:FO3 x4 x7 x0)
 :False:=by
 exact Gap74.uci (jYA x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq)
  (efp (l (q (a (a (v 4) jVq) AdO))) (l (q (a jVq Adp))) (l (q (a (a jVM AWd) jVO))) (l (o CAz (q (a (a jVo AVs) jVb)))) (l (q (a jVc CmR))) (l (o (q (a jVr CAy)) (q (a (a (a jVr AVs) (v 4)) tZ)))) (l Mb9) (l (o (q (a (a jVn jVp) jVj)) (q (a (a jVn ZA) jVe)))) (l (q (a (v 3) AOQ))) (l JYx) (l (o CfY (o (q (a (v 4) jVq)) (q (a (a jVY vW) Aie))))) (l FUA) CJZ (l (q McA)) (l McB) (l McC) BN7 (l JYy) (l (q (a jVk jVM))) DtT BGX (l FVg) (l (q (a Dfc A1D))) (l Jc9) Bnh (l (q (a (a (a jV7 jVN) Acu) BwI))) (l (q (a (a (a jV8 tG) AYM) Bd6))) (l (q (a (a (a (a (a Abp jVi) AM2) jVL) Acu) BwI))) (l (o (q CJN) FU5)) (l (o (q sC) (q jVP))) (l JYz) (l (q (a (a jVk A0Z) jVi))) (l (q (a jVP AMU))) (l (q (a (a (a CfX jVW) (v 4)) Dfk))) DtW (l (o (q (a (v 0) AYL)) (q (a FVd AV9)))) (l (o (q (a (a (v 8) (v 0)) AYL)) (q (a (a Bbs jVj) AV9)))) (l (o (q (a (a C16 vW) BqI)) (q (a H4J ApS)))) (l (o (q (a (a (a (a (a (a Df5 vW) (v 5)) AV9) jVN) (v 2)) AN8)) (q (a (a (a (a (a (a jVY jVq) Zx) AYL) tG) sC) AOv)))) (l (o (q (a (a (a (a Ds6 kH) (v 9)) jVj) WI)) (q (a (a (a (a (v 6) (v 7)) Yc) (v 0)) (v 8))))) (l (o (q (a (a Df5 kH) (v 0))) (q (a (a jVY (v 7)) jVj)))))
  (d 34 (uD 0x1590a9) (d 23 (NT 0x4674e5c32511e2e044e06124160b17c122679072e48184ee20a442492903c440e1f9020e1404c9204654812320a0b9128894a907ac481c1e09) (NT 0x8ce834e2838a0c9828665c5b2e2747b003a906909802c1042650222fc87a3051eef4d9734dd801f48346b300582084c90425ef779ecb9a6ec00fb71ecc01608213220f97f66882d90529e843c0faf20d112a420b20825034b051dd220544249208282051d260a33c122679072e48184ee070a1863142c9b040416a0e5230105aa0d53d461429332181626141216060181b46204160181b410827c7bace538c003d6d58007a4104463c1d2facea0e842719b212941e8aa411978b433f4a07e208822e2284e4e82040890385f41d611d2c248a6d30420c54418da348371f16c80c3a74c283250a6110619032359035341a4931180c0721ca14c44316068ec83a78c313234177f4e60f98940251d0a0f04497020102d3a94038177f21c542a420b20825034b051dc298104502ca41240d20a257055bc41a290924105040a3a4c14670c3860ab2727160043180701c1d0404420404223058701c1d05410b97e54c2850b1134ca24b0eac4208325a20b2bc313262c4cb06a78cb0624cc8309e14e60f98940251f49c9c640512701c070745050a850505841a1c07854a42c3fc356cd6222f1b344234842a086bd390411194094bc70c1524a4a34058a300a0282a185c2a18442090a0282a802c161ffdacbc467180094b78c0038502088c903e5feb971bc98dec0060a403e6054e082132410979029594102980a9410484090820ad183c6e5f)))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨NG,NZ⟩,⟨OI,⟨OZ,Pc⟩⟩⟩,⟨⟨Nu,Qg⟩,⟨OP,⟨LQ,Oc⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ot,O6⟩,⟨PM,⟨Oo,Pr⟩⟩⟩,⟨⟨PN,VR⟩,⟨UW,⟨Qo,PT⟩⟩⟩⟩,⟨⟨⟨My,TS⟩,⟨NA,⟨Vo,Vg⟩⟩⟩,⟨⟨WK,⟨yk,VH⟩⟩,⟨Sj,⟨XZ,Tw⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def iU:=XO d (fun i=>[JI,JJ,JK,JL,JM,JN,JO,JP,JQ].getD i JI) (fun i=>[(s 4 6 8),(uEg),(uAB),(s 3 8 18),(s 3 6 18),(uZO),(uCc),(uBO),((fun t=>jU (t%268435456) (t>>>28))),(s 3 6 14),(s 3 7 17),(uL7),(uAk),(uBk),(s 3 8 17),(uFI),(uAw),(uBb),(uKC),(uCb),(uIC),(s 3 7 16),(uDl),(uIA),(uPi),(uAC)].getD i (s 4 6 8)) (s 4 6 8) 6 4 5
theorem SdH {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr:ℤ}
 (r0:ELu x5 La x7)
 (r1:ABe x5 La x7)
 (r2:sX La x8)
 (r3:0<=Ku)
 (r4:Avo Ku La NJ)
 (r5:Af3 Ku La NJ)
 (r6:BT8 KV La)
 (r7:A9P KV La x5 LU)
 (r8:BMc KV La x5 LU)
 (r9:iX KL x5)
 (NG:iX KL KV)
 (NZ:Azl KL x5 KV)
 (OI:Aul MI Lr x1 LS x2)
 (OZ:Ec5 LS MU)
 (Pc:AyO LS MU)
 (Nu:AGY x4 KW)
 (Qg:ABR x5 x9)
 (OP:0<=x5)
 (LQ:0<=LU)
 (Oc:AUk x5 LU MJ Ms)
 (Ot:AFD NJ MJ LH)
 (O6:ABe NJ MJ LH)
 (PM:0<=La)
 (Oo:AN7 x8 Kp)
 (Pr:WB KN Ku)
 (PN:APf Ms)
 (VR:0<=Lr)
 (UW:ARH MJ x6 x0)
 (Qo:AXK MJ x6 x0)
 (PT:WB MD KL)
 (My:AV8 MD x2)
 (TS:AeC Mq MI)
 (NA:0<=LH)
 (Vo:iX x0 MU)
 (Vg:WB x0 MU)
 (WK:Ap2 x3 Kp x5 x1)
 (yk:AyP x3 Kp x5 x1)
 (VH:Ahc x4 MJ LH KN x5 x1)
 (Sj:AmT x4 MJ LH KN x5 x1)
 (XZ:Aa4 x3 x4)
 (Tw:ATp x3 x4)
 (Rk:iX LH LS)
 (RC:WB LH LS)
 (Sl:Bbf KN Mq MJ)
 (PZ:CYJ Mq KN MJ)
 (Oe:sX x4 KW)
 (Rb:0<=-1+(-1)*Kp+Mq+x5+(-4)*x9)
 (TM:Bvi x5 x7 x9)
 (St:oW x9)
 (Sx:(0<=x5+2*La+(-1)*x7+(-1)*x8+(-1)*KV+(-1)*LU\/0<=-1+(-1)*x5+(-2)*La+x7+x8+KV+LU))
 (r50:(0<=-1+La+x7+KW+x9+(-1)*MJ+x6+(-1)*LH+MU+x1\/0<=(-1)*La+(-1)*x7+(-1)*KW+(-1)*x9+MJ+(-1)*x6+LH+(-1)*MU+(-1)*x1))
 (r51:(0<=x8+(-1)*x6+(-1)*MU+x4+x1+(-1)*KW+2*x9\/0<=-1+(-1)*x8+x6+MU+(-1)*x4+(-1)*x1+KW+(-2)*x9))
 (ZM:(0<=-1+La+x7+x1\/0<=(-1)*La+(-1)*x7+(-1)*x1))
 :False:=by
 exact Gap74.uci (jYL x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr)
  (ef1 (l MeO) (l MeP) F6J BEF (l (q (a H18 jVv))) JY0 (l (q (a C2L Bd5))) (l (q (a (a (a jVZ AYs) Zx) jVL))) (l (o (q (a DTj BRI)) (q (a (a (a jVn AW4) (v 5)) jVk)))) (l (q (a jVh Zx))) H2B (l (o (q (a jVi (v 5))) H2C)) (l (o (q (a (a jVl jVm) jVe)) (q (a (a jVl jVN) sC)))) (l (o Eex (q jVW))) (l (o Eex Bnf)) (l (q (a (v 4) ALP))) (l JYu) Ee8 BJA (l (q (a (a (a Zx jVk) Asx) jVV))) (l MkD) (l JZ3) BRL (l Jed) (l JYv) Eei BSm (l MeQ) (l MeR) (l (q (a jVR jVh))) Gu7 (l (o BUJ (q (a jVp jVS)))) CJZ (l (q (a (v 0) jVx))) (l (q (a jVj jVW))) (l (q (a (a (a Abp jVq) Aie) A1D))) (l (q (a (a (a ASE vW) AdO) BRK))) (l MeS) (l MeT) (l (o (q Bs7) (q (v 3)))) (l (o (q jVP) (q jVY))) (l FVQ) H5G (l MeU) (l MeV) (l (q (a jVY ANQ))) (l (q MeW)) (l (o (q (a (a CA5 kH) Yc)) (q (a (a Zx (v 7)) (v 9))))) B3A (l (o (q (a (a (a (a (a (v 5) AW4) kH) WI) jVn) jVk)) (q (a (a (a (a (a Cff AYs) (v 7)) (v 8)) jVZ) jVL)))) (l (o (q (a (a (a (a (a (a (a (a C2A (v 7)) YL) (v 9)) jVb) (v 6)) tZ) jVW) (v 1))) (q (a (a (a (a (a (a (a H7h ZA) Yc) jVO) jVQ) rI) jVx) jVe)))) (l (o (q (a (a (a (a (a (a (v 8) jVQ) jVx) (v 4)) (v 1)) ZA) jV6)) (q (a (a (a (a (a (a Bbs (v 6)) jVW) jVY) jVe) YL) AM2)))) (l (o (q (a (a C2A (v 7)) (v 1))) (q (a H7h jVe)))))
  (d 47 (iU 0x18c581f102de3e16769f6160404b6862fdd81127206640c4342014a3b0c021a4a020080aa361a00932880883c7e58d66386c0a720080aa320a0a0090aa10301f60981010b44d35021038dc57ec7d3cc00bcd5e7cc8787c3e3068be081e5d6b50440c070506708520808c81841017c0fa862208c09149188490129904e71aa4120d939038102915291628525014a99404bdd192a10483f810138554046c142080ba050229209a2212b59a4a8288301f040f2eb5a82206038221) (d 5 (iU 0x306638f8c162109a10484d04040204a42625420428050d4411df9af2ad29928f8f6001e4e5a59878238a082142412a3d0ca428a4d881361125d81865629a06c9c7d9352921c631f8d012bacc674e981db7e9e147084e95842bf20309a0d0651e768a07d78d2bc09d0002d1a3f2082241a0e23be3058851b05022aa15a0080ab47589a0a0090ab5044ef0e0404a909a01035857428050d640e57a73972772c9a60fc212cca0bf87c28992830c5078508eeaaf8c1621c721e0cce478c0303a5836c2c0343a53d0113bc0f01806320888c0180d510c1600c86a81a00494f86c1408cc46880202a3082803023600f1fb28d8a141228181404a106410113188650719ed9a75d8ab09301178e5c0c248381b477d38c1a2d8ac10426301011464d1201021240262552040286a20967c921a280e71c91514f2e5c506a7281326881845090448f8483004246c876a1fa8a640b4bc270180a15a2ac824022a84c00bc789ab26e3f4f9c212f889c97c23f2592828c50804c8fa280bc5f385e272d276d7b49c4082d014e67248004ec271179125d03108cc8748f39cb93b8fc326982f3842599419f0a264a0c3142014a3e1b05021a13119a020080a8d200c08d80410e5881867402056023234a04024561032de2e19d0081581169408062102affa280ac0a0b229020058239a0110184d0803c8eeb26ac4128b0201a2110a2a104182184048d239a844ee4282c103444452a2228c8145a0cb7d8a141228181404a106410113287650719ed9a75d8ab09301277e5c0c248381b47353b4501c3cf0e249397a4d4291b009d5960717d545e75497a1a5a863c04edc0c248381b479da2821e080b10222ab441051a840c4e49503caeaa38a90c2828a90a104953aa0aa7825f) (iU 0x30643560ebc39106ca67cf889b77ea810246441e47e6f1d25a2d73887336f16504089900751ec5c7894947f08413200814e2fa11894e028090804c8fc0c0a2a51e42a48040490e8280a2600f1f9cb0771292149da10afc60061341a0ca3ced14075cf10f9b874e44080a2bc80c248401e478380804143442b60f3620533e11d88993a2874e443c0a2bc540631ec5c7894947f08413200813e31a11894e028090804c8fc0c0a2a51e42a4804047108280a2600f1f8217)))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,NG⟩,⟨NZ,OI⟩⟩⟩⟩,⟨⟨⟨OZ,⟨Pc,Nu⟩⟩,⟨Qg,⟨OP,LQ⟩⟩⟩,⟨⟨Oc,⟨Ot,O6⟩⟩,⟨⟨PM,Oo⟩,⟨Pr,PN⟩⟩⟩⟩⟩,⟨⟨⟨⟨VR,⟨UW,Qo⟩⟩,⟨PT,⟨My,TS⟩⟩⟩,⟨⟨NA,⟨Vo,Vg⟩⟩,⟨⟨WK,yk⟩,⟨VH,Sj⟩⟩⟩⟩,⟨⟨⟨XZ,⟨Tw,Rk⟩⟩,⟨⟨RC,Sl⟩,⟨PZ,Oe⟩⟩⟩,⟨⟨Rb,⟨TM,St⟩⟩,⟨⟨Sx,r50⟩,⟨r51,ZM⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def kB:=XO d (fun i=>[JR,JS,JT,JU,JV,JW,JX,JY,JZ,Ja,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jo,Jp,Jq,Jt,Jr,Js,Ju,Jv,Jw,Jx,Jy,Jz,J0,J1,J2,Jk,Jl,Jb,J3].getD i JR) (fun i=>[(uD),(uAA),(uKB),(s 3 6 16),(uA6),(uB6),(uR),(s 3 6 18),(uDa),(uBk),(uDb),((fun t=>jU (t%268435456) (t>>>28))),(uAZ),(uBb),(uU1),(uW),(uAk),(uEg),(uLg),(s 4 6 12),(uKe),(uVB),(uNh),(uSU),(uMJ),(uR5),(uY5),(uKp),(uFz),(uJT),(uL),(uYO),(uSG),(uBm),(uNj),(uF5),(uOD),(uZf),(uFL),(uEm),(uPk),(uEC),(uII),(uFs),(s 7 9 7),(uNn),(uDM),(uK),(uCS),(uMC),(uSY),(uYR),(uE),(uIG),(s 5 6 6),(uHT),(uKq),(s 4 7 22),(uHf),(uMO),(uKf),(uYN),(uBH),(uGj),(s 4 6 13),(uNf),(uHS),(uL6),(s 3 6 14),(uEA),(uKk),(uAw),(uUp),(uBV),(uBP),(uEH)].getD i (uD)) (uD) 8 6 7
theorem SdI {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms:ℤ}
 (r0:ELu x5 La x7)
 (r1:ABe x5 La x7)
 (r2:AC6 La x8)
 (r3:sX La x8)
 (r4:BT8 Ku La)
 (r5:A9P Ku La x5 LU)
 (r6:BMc Ku La x5 LU)
 (r7:iX KV x5)
 (r8:iX KV Ku)
 (r9:Azl KV x5 Ku)
 (NG:Aul KL Ms x1 LS x2)
 (NZ:AyO LH MI)
 (OI:AxD LS MU)
 (OZ:(0<=(-1)*LS\/0<=1+(-1)*MU))
 (Pc:Ec5 LS MU)
 (Nu:AyO LS MU)
 (Qg:AGY x4 KW)
 (OP:ABR x4 KW)
 (LQ:ABR x5 x9)
 (Oc:0<=x5)
 (Ot:0<=LU)
 (O6:AUk x5 LU MJ NJ)
 (PM:0<=La)
 (Oo:AN7 x8 Kp)
 (Pr:APf NJ)
 (PN:0<=Ms)
 (VR:ARH MJ x6 x0)
 (UW:AXK MJ x6 x0)
 (Qo:WB MD KV)
 (PT:AV8 MD x2)
 (My:AeC Mq KL)
 (TS:0<=LH)
 (NA:iX NJ MI)
 (Vo:WB NJ MI)
 (Vg:iX x0 MU)
 (WK:WB x0 MU)
 (yk:Ckd x3 Kp x5 x1)
 (VH:DHS x3 Kp x5 x1)
 (Sj:Ahc x4 MJ LH KN x5 x1)
 (XZ:AmT x4 MJ LH KN x5 x1)
 (Tw:Aa4 x3 x4)
 (Rk:ATp x3 x4)
 (RC:iX LH LS)
 (Sl:WB LH LS)
 (PZ:Bbf KN Mq MJ)
 (Oe:CYJ Mq KN MJ)
 (Rb:sX x4 KW)
 (TM:0<=-1+(-1)*Kp+Mq+x5+(-4)*x9)
 (St:oW x9)
 (Sx:vL x7)
 (r50:vL x3)
 (r51:vL x1)
 (ZM:BA7 KW)
 (r53:oW x6)
 (Yh:BiC KL)
 (Vh:Aag x1)
 (Ux:BiC KW)
 (r57:CSw KL)
 (Zy:(0<=x2+(-1)*x5+x9+KV\/0<=-1+(-1)*x2+x5+(-1)*x9+(-1)*KV))
 (ZF:(0<=2*x2+(-1)*x5+2*x9+KV\/0<=-1+(-2)*x2+x5+(-2)*x9+(-1)*KV))
 (Wi:Azm x1)
 (r61:CSw KW)
 (lS:BAI x1)
 (r63:DHQ KW)
 (r64:A3c x1)
 (r65:(0<=-1+x1+x4+x5+(-1)*x6+(-1)*x7+(-1)*KW\/0<=(-1)*x1+(-1)*x4+(-1)*x5+x6+x7+KW))
 (r66:oW KN)
 (yU:vL MJ)
 (iW:vL x6)
 (kQ:Dq6 KW)
 (oL:Byz x1)
 (r71:(0<=x1+x6+2*x9+KW+(-1)*LH+(-1)*MJ\/0<=-1+(-1)*x1+(-1)*x6+(-2)*x9+(-1)*KW+LH+MJ))
 (r72:vL x8)
 (r73:oW x7)
 (qJ:BA7 x1)
 (Zt:BXh x3)
 (lG:Dq6 x2)
 (r77:AOl x6)
 (wB:BiC x1)
 (r79:BiC x7)
 (lF:(0<=-1+x1+x5+(-1)*x6+(-1)*x8+(-2)*x9+Mq\/0<=(-1)*x1+(-1)*x5+x6+x8+2*x9+(-1)*Mq))
 (r81:oW KW)
 (zO:BAI x8)
 (r83:Ckb x3)
 (r84:Bkc Kp)
 (r85:AOl LU)
 (r86:vL LU)
 (r87:BA7 MI)
 (r88:BiC MI)
 (r89:CSw x1)
 (r90:CSn x3)
 (r91:(0<=52+(-1)*Ku\/0<=-53+Ku))
 (r92:Crr x3)
 (r93:(0<=60+(-1)*KV\/0<=-61+KV))
 (r94:CH7 x3)
 (r95:(0<=68+(-1)*MD\/0<=-69+MD))
 (r96:Ecv x7)
 (r97:DHQ x1)
 (r98:CSo x3)
 (r99:CSo La)
 (AEd:Bkc x8)
 (AUs:D56 KW)
 (Adu:DR5 x3)
 (AeV:DHM KL)
 (AZq:Ecu KW)
 (Af7:CSp x3)
 (Ajv:Gk8 Mq)
 (AcF:Ecv KW)
 (AmX:DHM x3)
 (Ak5:(0<=116+(-1)*Ku\/0<=-117+Ku))
 (AcP:(0<=-30+(-1)*x2\/0<=29+x2))
 (Am3:Dq6 x1)
 (AeJ:GlB x7)
 (AlZ:GlC KW)
 (Ar8:Dq3 x3)
 (Ar9:(0<=132+(-1)*KV\/0<=-133+KV))
 (Agm:Exy Kp)
 (AuN:D56 x1)
 (Atd:D53 x3)
 (AuO:(0<=140+(-1)*MD\/0<=-141+MD))
 (ArY:Eck La)
 (A4U:Ecu x1)
 (A7h:Eck x3)
 (BDD:FPL KL)
 (BDE:GlA KW)
 (BDF:HpX x7)
 (BFQ:Ecv x1)
 (BFR:Fyz x3)
 (BFS:D5z Mq)
 (BHe:FPM KW)
 (BKV:Fy2 x3)
 (BKW:HpG KN)
 (BKX:(0<=-43+(-1)*x6+Mq\/0<=42+x6+(-1)*Mq))
 (BHf:(0<=-64+x1+x4+x9+(-1)*KW+KN\/0<=63+(-1)*x1+(-1)*x4+(-1)*x9+KW+(-1)*KN))
 (BHg:GlC x1)
 (BKY:FPR x3)
 (BMv:(0<=88+(-1)*KN\/0<=-89+KN))
 (BMw:(0<=-45+(-1)*x6+Mq\/0<=44+x6+(-1)*Mq))
 (BMx:(0<=x1+x6+x8+2*x9+KW+(-1)*LH+(-1)*MJ\/0<=-1+(-1)*x1+(-1)*x6+(-1)*x8+(-2)*x9+(-1)*KW+LH+MJ))
 :False:=by
 exact Gap74.uci (jYK x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms)
  (MDk (l MeO) (l MeP) (l (q (a E1A AOQ))) F6J (l (q (a DT7 Bd5))) (l (q (a (a H18 Zx) jVL))) (l (o (q (a CmX BRI)) (q (a (a H19 (v 5)) jVk)))) (l (q (a jVZ Zx))) (l (q (a jVZ jVg))) (l (o (q (a jVn (v 5))) (q F8f))) (l (o (q (a (a jVi jVs) jVe)) (q (a (a jVi jVN) sC)))) (l (o (q DJD) Bs5)) (l (o (q jVN) Eeq)) (l (o (q jVN) (q Dsy))) (l (o Eex (q jVW))) (l (o Eex Bnf)) (l (q (a (v 4) ALP))) GvC (l JYu) Ee8 BJA (l (q (a (a (a Zx jVk) Asx) jVv))) BRL (l Jed) ENZ BSo (l MeQ) (l MeR) (l (q (a jVR jVZ))) Gu7 (l (o BUJ (q (a jVp jVh)))) CJZ (l (q (a jVv jVl))) (l JX5) (l (q (a (v 0) jVx))) (l (q (a jVj jVW))) (l (q (a (a (a (a Am1 Abp) jVq) Aie) A1D))) (l (q (a (a (a (a (k 4) ASE) vW) AdO) BRK))) (l MeS) (l MeT) (l (o (q Bs7) (q (v 3)))) (l (o (q jVP) (q jVY))) (l FVQ) H5G (l MeU) (l MeV) (l (q (a jVY ANQ))) (l (q MeW)) B3A (l JYw) DAN EfX (l H1Z) (l (o (q Ds6) (q (v 6)))) (l H0r) (l H2H) (l JeQ) (l Mdk) (l (o (q (a (a (a (v 2) Zx) (v 9)) jVZ)) (q (a (a (a CZd (v 5)) Yc) jVn)))) (l (o (q (a (a (a jV7 Zx) jV6) jVZ)) (q (a (a (a FUx (v 5)) AM2) jVn)))) (l H2g) (l Mfc) (l H5D) (l (o (q (a AwY ZA)) (q (a (k 4) YL)))) (l H1a) (l (o (q (a (a (a (a (a F6I (v 4)) (v 5)) jVQ) kH) ZA)) (q (a (a (a (a (a jVe jVY) Zx) (v 6)) (v 7)) YL)))) CJV Eer (l F5T) (l (o (q (a A6s ZA)) (q (a (k 5) YL)))) (l MlM) (l (o (q (a (a (a (a H7F jV6) YL) tZ) jVb)) (q (a (a (a (a (a D8E jVQ) AM2) ZA) rI) jVO)))) DJY DtW (l (o (q GvF) (q GvE))) JZi (l (o (q (a A6s sC)) (q (a (k 5) (v 2))))) (l (o FUq (q F6H))) (l H4g) (l (o (q (a ATt kH)) (q (a (k 2) (v 7))))) (l (o (q (a (a (a (a (a F6I (v 5)) jVQ) WI) AM2) jVf)) (q (a (a (a (a (a jVe Zx) (v 6)) (v 8)) jV6) jVp)))) CfW (l Gut) (l (o (q (a CJR jVP)) (q (a CZb (v 3))))) JXm DAB Bbq (l Mdl) (l (o (q F7A) (q F6z))) (l Mju) (l (o (q (a B27 jVP)) (q (a CfU (v 3))))) (l (o (q (a (k 52) jVg)) (q (a (k (-53)) jVT)))) (l MlW) (l (o (q (a (k 60) jVn)) (q (a (k (-61)) jVZ)))) (l (o (q (a (k 17) jVP)) (q (a CtT (v 3))))) (l (o (q (a (k 68) jVR)) (q (a (k (-69)) jVU)))) (l (o (q (a BSn kH)) (q (a (k 8) (v 7))))) (l (o (q (a AwY jVe)) (q (a (k 4) (v 1))))) (l (o (q (a (k 21) jVP)) (q (a Ds0 (v 3))))) JXC (l (o (q (a CEz WI)) (q (a CJQ (v 8))))) (l (o (q (a BRJ ZA)) (q (a (k 6) YL)))) (l (o (q (a (k 23) jVP)) (q (a C12 (v 3))))) (l (o (q (a (k 25) jVi)) (q (a DTp jVh)))) (l (o (q (a A11 ZA)) (q (a (k 7) YL)))) (l (o (q (a CJT jVP)) (q (a CtU (v 3))))) (l (o (q (a (k 27) jVp)) (q (a E0a jVf)))) (l (o (q (a BSn ZA)) (q (a (k 8) YL)))) (l (o (q (a (k 25) jVP)) (q (a DTp (v 3))))) (l (o (q (a (k 116) jVg)) (q (a (k (-117)) jVT)))) (l (o (q (a Dft sC)) (q (a (k 29) (v 2))))) (l MjG) (l (o (q (a B60 kH)) (q (a Bks (v 7))))) (l Mfm) (l (o (q (a (k 29) jVP)) (q (a Dft (v 3))))) (l (o (q (a (k 132) jVn)) (q (a (k (-133)) jVZ)))) (l (o (q (a (k 33) jVq)) (q (a FUV vW)))) (l (o (q (a BRJ jVe)) (q (a (k 6) (v 1))))) (l (o (q (a (k 32) jVP)) (q (a DTb (v 3))))) (l (o (q (a (k 140) jVR)) (q (a (k (-141)) jVU)))) (l (o (q (a (k 35) jVr)) (q (a ENx jVc)))) (l (o (q (a A11 jVe)) (q (a (k 7) (v 1))))) (l (o (q (a (k 35) jVP)) (q (a ENx (v 3))))) (l (o (q (a (k 37) jVi)) (q (a Eec jVh)))) (l (o (q (a B62 ZA)) (q (a B61 YL)))) (l (o (q (a CZc kH)) (q (a CA1 (v 7))))) (l (o (q (a BSn jVe)) (q (a (k 8) (v 1))))) (l (o (q (a (k 39) jVP)) (q (a (k (-40)) (v 3))))) (l (o (q (a (k 41) jVp)) (q (a DtC jVf)))) (l Gu1) (l (o (q (a (k 40) jVP)) (q (a FUR (v 3))))) (l (o (q (a (k 84) jVo)) (q (a (k (-85)) jVM)))) (l (o (q (a (a FUS jVQ) jVf)) (q (a (a (k 42) (v 6)) jVp)))) (l (o (q (a (a (a (a (a FVF (v 1)) (v 4)) (v 9)) ZA) jVM)) (q (a (a (a (a (a (k 63) jVe) jVY) Yc) YL) jVo)))) (l (o (q (a BqD jVe)) (q (a (k 9) (v 1))))) (l (o (q (a (k 43) jVP)) (q (a FUQ (v 3))))) (l (o (q (a (k 88) jVo)) (q (a (k (-89)) jVM)))) (l (o (q (a (a (k (-45)) jVQ) jVf)) (q (a (a (k 44) (v 6)) jVp)))) (l (o (q (a (a (a (a (a H7F (v 8)) jV6) YL) tZ) jVb)) (q (a (a (a (a (a (a D8E jVQ) WI) AM2) ZA) rI) jVO)))))
  (d 48 (uD 0x171032) (d 30 (d 49 (uAA 0x40803026332121) (d 50 (d 51 (uKB 0x4044a8aa660ce733) (d 52 (d 11 (kB 0x30143a0ca0844346a2825c0850504544593102738982e238684829a8d904122089a5a71a10a09ca8213260d87e6e381421502009908989cd480120dc408a820164458b955e40140bce50452a089a5a71a10a09ca8213260d87e74193b0a9e0f4508a40802642262735200483710252080591162e557900502f3e1f8a11881004c844c4e6a400906e204c4100b222c5caaf200a05e802847c0132113151981c07a0844360498a81095268e1a2408e2a04e8c1c09e09e541134b4e34904e54174c1807e38a541134b4e34904e54174c1807e182441134b4e34904e54174c1807c34120a0233) (kB 0x74193b0a849088a8606220386e2842a040132113148d08880a90030479c1e1f4e1e2c756a78cf8202c010268381e17cf07a808a408026422629134611101520070873e1fa02310200990898a44d18444054801c21d008a848e408026422629134611101520070874623a0a4f0081050d05009aadc8161fd04f4e4d4c4b4a43c4a6e410e01ed8723079160602e01845468362f868a031d28b16141961216889c447a0c89e62ffef386b923a659a40be660801260f0ee435dd3c84e63fb482eaa100a606134220f0be504e06632320824021189400b8de3a844543220386e2842e093211313b1a8b00241b9c0408b84b222c5d9a15ec0140bcf07a1025612c88b1766857b00502f3e1f8409984b222c5d9a15ec0140bd008a1127612c88b1766857b00502f4623a0a4b0481050d05009a9d8f45801a19d04f4e4d4c4b4a43c4a6e411c03db0e3f17276018454502c2f940a9ca73bd23c338c4dbb7c10228341c17c350cf82812a22291123204e229260d0ae430350a220468cba6408e12b460c09e3a59)) (kB 0x3a0c9d85424929207))) (kB 0x1d064ec2a164222a1910520e78f304540550a3e3e0f9d82a53a0fc302904482cda770244fa687894a5420c04486042409b5a29e0a92e9a3a184108868a47ef0720a4c34148400d2de061341e0e8be9a0a021d))) (d 58 (d 59 (d 49 (d 72 (kB 0x1409030bb698f987e5f8c0013d04f8108d4941e31cfb678f987e5f8c0013ccf0211ee41c2fd5a99f61f2f98009cce02c90c90c1442a382217ca456d63ca2a0dc1c99c090139cd952a0e96f5bae1f1aa82e9892cfb164b20c15e09) (d 10 (d 41 (uBb 0x2ae80429104a8440a918e8a) (uR5 0x3df8a2a0dc3937024054fbab)) (d 11 (d 9 (jU 4262540 0xfbd6c3e6700138949b9813) (d 6 (jU 4266509 0x78cf67c00134db0c020b3) (jU 3152527 0x77f436d9d800468199860208b))) (d 9 (uB6 0x130d2046ad026489d019) (d 67 (d 6 (uY5 0x7cb7cc3f27ce30004f38c8f1810b0f) (uKp 0x1a272ef8cf279270c0013124168e48c02093)) (d 6 (d 68 (d 15 Jq Ja) (d 14 (jU 4266636 0x3c687c00134cf3c020b3) (d 73 (d 74 (d 75 (d 41 (uFz 0x1f07e7e789f34c300043e1e7f80411e71) (uJT 0x38bd3d3ad01e6418ca61e21193e5dcde2527b)) (d 41 (uL 0x30e9) (d 76 (d 77 (d 78 (d 79 (d 80 (d 15 Jq (d 81 (d 82 (uYO 0x70e9d3de9e1103c1cac380065477370213b) (d 52 (d 83 (uSG 0x1e5e79ff9e2c440f818ca61e21193e5dcde2527b) (d 84 (uBm 0xb376ffdebe519342b4f3000eb478fc0858f) (d 85 (d 86 (d 87 (d 88 (d 89 (d 90 (uNj 0x717a73bf9e2c440f818ca61e21193e5dcde2527b) (d 91 (jU 5343893 0x8eadf7df1f8ce0d8b92c617859cb9081f1ec3f0eb913) (d 56 (d 92 (uF5 kY) (d 93 (jU 5311123 0x20f1f7ef9efb0f0f172730f839cba21b9935d5) (d 61 (d 94 (uF5 (KB kY 160 0xfed00014005)) (d 95 (jU 5311122 0x20f2f6afb2fb0f0f172730f839cba1f9935d5) (d 63 (d 96 (d 97 (d 98 (uF5 (KB kY 160 0xfe96f81c007)) (d 99 (jU 5311125 0x171e9ec5f75f61e1e2e4e61f073974437326ba0b0d) (d 69 (d 100 (uOD 0x6f5c3f476977eb985ed86e4ec187d9ce371830dd8b2e3edc64c9b8f) (d 101 (d 102 (jU 6396695 0x3e0fbbe476a3a71c58378c79318e1b8c191b960c678fdb8c589bb) (d 103 (jU 3181327 0xa8e649ee1030580380e291029) (d 104 (kB 0x1a4d46b30b61b4dcc079de33c5fc36d30ff30b30411b0c0785f6f45174b4b26f7bc638fe009a6238416608236160e8bee0f87dbe976a3ae38b09e3463b89c4088b960c6f1fce21425d700519b170e45f7130b91cce87530bb1dcf07945174b4b263c0102954223906082cef47b3e228ba5a598dde31c4389a611c20b30411b8a06c5f7d178fbd0fc56fbbb1cb0b89b0cf3cce2e20870bf1cf5c26b8920bae028c98d07a2fbf185fd008145174b4b3a55a0229f048342080359128745a380e55e147abab27e2784c4e4e0254e8608126160f8bf0c2d2a8ff5b680cafc3a2112200db44a1d168e039572d2ae956808a7968b1e2dfa227a6c3c86e60e019e4c0038941442c3c2817c8716fa24f5a1d0d907019c98018941022c3c2417cf8bf0fd1da8e9c7160de31e4c6386e30646e58319e3f6e31626ec1866c5c3c17cb563cfd113d361e43730700cf26001c4a0a2161e130bf0e7d127ad0e86c8380ce4c00c4a081161e110be3e1fafcbb51a73961b89b3d331c6e61826dd6199e3edccb26e1e1a25e294f1e4fb8120b801e31380a60ca8e3e5f4fc7b51a73961b89b3d331c6e61826dd6199e3edccb26e1e1a25e5445d893dc2060b00701c522052061161e110bef97c7cfb1b51a73961b89b3d331c6e61826dd6199e3edccb26e1e1aa5e4006d1244110c06a7f07897d8e9efb0f078b89cc1f039cba0fcc4d72a0a21624170be7c5f67d8ed474e38b06f18f2631c371832372c18cf1fb718b13760c3362e1e0bf001b7069044140607a6e41e7d8e9efb0f078b89cc1f039cba20dcc4d72a0a21626170be3e1f6fadb51a73961b89b3d331c6e61826dd6199e3edccb26e1e1a25e41e7d2e9efb0f078b89cc1f039cba20dcc4d74260a21628178bef87c9ef91b51a73961b89b3d331c6e61826dd6199e3edccb26e1e1aa5ea8e7c9ee1030580380e26052061161c0f8be7c1fd7c8ed474e38b06f18f2631c371832372c18cf1fb718b13760c3362e1e0be5b) (d 45 (uNn 0x18bbd1a3efffa7b8fe539003174257627810b0f) (d 111 Jt (uDM 0xfc78d9e7f3be314734f5000cf6c34c020b3)))))) (d 45 (uK 0xb38041554452) (d 111 Jt (uCS 0x3d3cf07db9fcf783ca39a7a6000199f31c34c020b3))))) (d 45 (uAZ 0x419d438f404080252647448e43) (d 111 Jt (uCS 0x7afeaf3cfcfa7bc1e51cd3d30000ccf98e1a601047b)))))) (d 138 (d 45 (uMC 0xafafcdeff860f0aad909a3d1c20b3) Jr) Js)) (uSY 0xbde5fab7f77ff6396174d8679e6717104397e39eb935c49175c)) (d 138 (d 45 (uYR 0x7afe51af7c7051570a005d2284016e) Jr) Js)))) (d 138 (d 45 (uYR 0x7b7e31ff777051570a005d2284016e) Jr) Js)))) (d 45 (uE 0x6380415a52) Jt)))) (d 138 (d 45 (uIG 0x7543418a4e44418d4c92) Jr) Js)) Jv) Jv) Jv) Jv))) (d 138 (d 45 (s 5 6 6 0x861a76eb2) Jr) Js))) (d 45 (uHT 0x40602878b43c4029840884483) Jw))) Jx) (uKq 0xe393f53e885d6887b4f8b8822d7137c7b0f5c492e98)) (kB 0x1441e2d1d1c1c5bf7072198e9000267918520211d844779370040a3c402442220442241832dfa8a7b178cb6d4e82206802492c600028ff34f0085c02675cd114712d2c8fc77cf5d4ee4c991dd5830000ba78edd980408d8200d8a05e2fa90e01e2d0f6783e9cf3fbc1e51cd3d30000ccf98e1a601059852c3d0c020aaa229018bfa8c51c4b4b2fff7ae5f723b9326477560c0002e9e3b7660102360803628180be478b3e22042422134582010228924347009128613b9e1b)) (kB 0x9ebd7dedebcc4ef4c35d6e4e410f5c4ef1fc3e7228ba5c0b1df5036a883c5a6940a00818e43c4029840884483065bf5152451c4b4b3430082aa88a4062fe70edd3ebc2207839587000ca8ee6e04276111fe11)) (uKf 0x51679f8080a64014a42b8fc73557)))) (kB 0x9a29281b5445a0f34a8babca114114712d2c8ff9cf9b8f4b5ee723d1f657c9cc002be6e367d5e1f810b07830898b0702fbc941e4b45a8fb11244058fc83b8420abdeea5a0f283aeb8ec6fc2e3d97b0c0004cbb36020b9641864a442917d44d2aaa2ea21)) (kB 0x1446650451c5f4b41e69512bc042d523202df70f45175f54628e2fa13)))) (uGj 0xfbf8c3f2fc60009e92b3f812413))))))) (kB 0x59101443048386628033e963e63f47d97c60017089f020bc01d97cfa78f987e8fb17c60023e040be01b2fc188e69a3c9d3530921b8920176c6db46c617db32c91a00a65735a393a567ae50b53167e93452a71eb2524c00964f9106148e357cd36602d180f1b4b3c6995d3c4fb165a6102791d78e38543209a8251de0492ac1807e4418aa0508d090c38701122860a92e9ee687b515ce0214a006135180c8be1c33141ef19cb478a72cb93ebc23010228381d17d1d0510b4404082814482804b4156cf40b21047f968eafe7924164f19e50468a39e0ac60fc6e52484743621081221322a083226063832380456309a2f5e38e150c826a2bde056b05627aa0508d021c387012c304e171d43070a47a790a43941dc1cc26ee6fa60c43f0218293d3c83090e6ee0e6137718be9832f3c0c68e87a2430860a04818aa0508d090c28901122860a92e9ee687b515520214a006135180c8bf540a11a04385120258609c2e52a7e418483f78e6137547d305a0f811d850c050240c1a823b268919a08124a30520719828d62648d9020244912005c476a08ec9a08e68205630489f291aa548a48b4e34214139504264c1807c34120b02024d)) JW) JX)))
  ⟨⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨NG,NZ⟩⟩,⟨⟨OI,OZ⟩,⟨Pc,⟨Nu,Qg⟩⟩⟩⟩⟩,⟨⟨⟨⟨OP,LQ⟩,⟨Oc,Ot⟩⟩,⟨⟨O6,PM⟩,⟨Oo,Pr⟩⟩⟩,⟨⟨⟨PN,VR⟩,⟨UW,Qo⟩⟩,⟨⟨PT,My⟩,⟨TS,⟨NA,Vo⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Vg,WK⟩,⟨yk,VH⟩⟩,⟨⟨Sj,XZ⟩,⟨Tw,Rk⟩⟩⟩,⟨⟨⟨RC,Sl⟩,⟨PZ,Oe⟩⟩,⟨⟨Rb,TM⟩,⟨St,⟨Sx,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,ZM⟩,⟨r53,Yh⟩⟩,⟨⟨Vh,Ux⟩,⟨r57,⟨Zy,ZF⟩⟩⟩⟩,⟨⟨⟨Wi,r61⟩,⟨lS,r63⟩⟩,⟨⟨r64,r65⟩,⟨r66,⟨yU,iW⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨kQ,oL⟩,⟨r71,r72⟩⟩,⟨⟨r73,qJ⟩,⟨Zt,lG⟩⟩⟩,⟨⟨⟨r77,wB⟩,⟨r79,lF⟩⟩,⟨⟨r81,zO⟩,⟨r83,⟨r84,r85⟩⟩⟩⟩⟩,⟨⟨⟨⟨r86,r87⟩,⟨r88,r89⟩⟩,⟨⟨r90,r91⟩,⟨r92,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,r96⟩,⟨r97,r98⟩⟩,⟨⟨r99,AEd⟩,⟨AUs,⟨Adu,AeV⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨AZq,Af7⟩,⟨Ajv,AcF⟩⟩,⟨⟨AmX,Ak5⟩,⟨AcP,Am3⟩⟩⟩,⟨⟨⟨AeJ,AlZ⟩,⟨Ar8,Ar9⟩⟩,⟨⟨Agm,AuN⟩,⟨Atd,⟨AuO,ArY⟩⟩⟩⟩⟩,⟨⟨⟨⟨A4U,A7h⟩,⟨BDD,BDE⟩⟩,⟨⟨BDF,BFQ⟩,⟨BFR,⟨BFS,BHe⟩⟩⟩⟩,⟨⟨⟨BKV,BKW⟩,⟨BKX,BHf⟩⟩,⟨⟨BHg,BKY⟩,⟨BMv,⟨BMw,BMx⟩⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
theorem SdJ {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI:ℤ}
 (r0:sX LS x5)
 (r1:BI3 LU LS)
 (r2:BRA LU LS x4 x9)
 (r3:BGO LU LS x4 x9)
 (r4:Bdk Kp x4)
 (r5:BGR Kp x4 LU)
 (r6:Aul KN MI x0 x8 x1)
 (r7:ABR x4 x6)
 (r8:0<=x4)
 (r9:0<=1+x9)
 (NG:AUk x4 x9 La KL)
 (NZ:0<=LS)
 (OI:BC4 x5 KW)
 (OZ:APf KL)
 (Pc:0<=MI)
 (Nu:WB Ku Kp)
 (Qg:AV8 Ku x1)
 (OP:AeC KV KN)
 (LQ:0<=x7)
 (Oc:Ap2 x2 KW x4 x0)
 (Ot:AyP x2 KW x4 x0)
 (O6:Ahc x3 La x7 LH x4 x0)
 (PM:ATp x2 x3)
 (Oo:WB x7 x8)
 (Pr:Bbf LH KV La)
 (PN:0<=-5+(-1)*KW+KV+x4+(-4)*x6)
 (VR:oW x6)
 :False:=by
 exact Gap74.uci (jYG x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI)
  (efb (l (q (a jVN Aie))) (l (q (a (a ATt jVL) CT3))) (l (q (a (a (a Ds2 API) jVY) (v 9)))) (l (o (q (a H1g B26)) (q (a (a (a (a (k 2) jVk) AOn) (v 4)) Yc)))) (l (q (a (a ATt vW) jVY))) (l (o (q (a (a (k 3) jVq) (v 4))) (q (a jVq jVL)))) (l (o (q (a (a jVo jVl) jVj)) (q (a (a jVo WI) jVe)))) (l (q (a DtE Adp))) (l FUA) (l (q Ctk)) (l (q (a (a (a jVY Yc) AW4) jVh))) CO0 (l (q (a (a (k 2) AdO) YL))) H6C BEE H44 (l (q (a DT7 A1D))) (l (o BZd JdL)) Eeu (l (q (a (a (a jV7 ZA) Acu) BwI))) (l (q (a (a (a jV8 YL) AYM) Bd6))) (l (q (a (a (a (a (a Abp jVr) AV9) rI) Acu) BwI))) (l (o (q sC) (q jVP))) (l (q (a kH (v 8)))) (l (q (a (a tZ Ae8) jVr))) (l (q (a (a (a (a AwY ZA) jVZ) (v 4)) C2M))) (l (o (q Ds6) (q (v 6)))))
  (d 17 (s 3 5 7 0x3d88522c8) (d 6 (d 22 (s 3 7 11 0x88909448542a21012a8) (d 26 (uD 0x145027) (jU 3180944 0x481c163ab8480353dc))) (d 26 (uD 0x145027) (d 5 (s 3 6 13 0x3086482020a823a20320) (d 3 (jU 4262285 0x7b1e9cc00ba730185c) (s 3 6 15 0x3086482020a8112688092a0))))))
  ⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,NG⟩,⟨NZ,OI⟩⟩⟩⟩,⟨⟨⟨OZ,⟨Pc,Nu⟩⟩,⟨⟨Qg,OP⟩,⟨LQ,Oc⟩⟩⟩,⟨⟨Ot,⟨O6,PM⟩⟩,⟨⟨Oo,Pr⟩,⟨PN,VR⟩⟩⟩⟩⟩ (by decide+kernel)
theorem SdK {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN:ℤ}
 (r0:sX x8 x3)
 (r1:BI3 x9 x8)
 (r2:BGO x9 x8 x2 x6)
 (r3:iX KW x9)
 (r4:BGR KW x2 x9)
 (r5:BMd LH LU KN x0 x1)
 (r6:AxD x5 LS)
 (r7:Ec5 x5 LS)
 (r8:ABR x2 x4)
 (r9:0<=x2)
 (NG:0<=1+x6)
 (NZ:0<=x8)
 (OI:BC4 x3 x7)
 (OZ:0<=KN)
 (Pc:WB LU KW)
 (Nu:AV8 LU x1)
 (Qg:BT6 Kp LH)
 (OP:iX x0 LS)
 (LQ:0<=-5+(-1)*x7+Kp+x2+(-4)*x4)
 (Oc:oW x4)
 :False:=by
 exact Gap74.uci (jYr x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN)
  (efU (l (q (a WI Abp))) (l (q (a (a ATt (v 9)) Dfy))) (l (o (q (a (a (k 3) Yc) FUP)) (q (a (a (a (a (k 2) Yc) AMU) (v 2)) jVQ)))) (l (q (a YL Yc))) (l (o (q (a Gyk (v 2))) (q (a ZA (v 9))))) (l (o (q (a (a tZ jVL) BzW)) (q (a (a tZ jVj) BRK)))) (l (o (q Zx) Eex)) (l (o (q CA5) (q tG))) (l (q (a F5q Acu))) BJD (l (q (a (k 1) (v 6)))) Asy (l (q (a (a (k 2) ASE) (v 7)))) BUL (l (q (a jVk YL))) (l (q (a Dsz A1D))) (l (o CfY (q (a CmR rI)))) (l (q (a (v 0) jVN))) (l (q (a (a (a (a AwY kH) vW) (v 2)) A8h))) Eel)
  (d 16 (s 3 5 7 0x25684a2e8) (d 5 (d 2 (d 4 J4 (s 2 6 11 0x11144412422105150)) (d 4 J4 (uOp 0x11144410204322105150))) (d 19 (uAE 0x29418) (d 2 (d 4 (d 7 (d 6 J5 J6) J7) (d 7 (d 6 J5 (uOp 0x20404104153444105150)) (uOp 0x20404104153405105150))) (d 7 (d 6 J5 (d 4 J6 (s 1 4 15 0xc82223843b22338))) (d 4 J7 (s 1 4 15 0xc82223843a32338)))))))
  ⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨NG,NZ⟩,⟨OI,⟨OZ,Pc⟩⟩⟩,⟨⟨Nu,Qg⟩,⟨OP,⟨LQ,Oc⟩⟩⟩⟩⟩ (by decide+kernel)
theorem RoL {zF zH zR zT zX zY za zb zd ze zg Ki zh zi zk zl zm zo NQ zs NC zy LO:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:A6j za zh zo zy)
 (r8:AaU NC zo zg)
 (r9:(zm>=0))
 (NZ:BAJ zm zi zk)
 (OI:BNt zl zm NC zi)
 (Pc:(zy<=1))
 (OP:(LO>=0))
 (LQ:A6k zo zd zF)
 (Oo:BAF NQ za zi zm ze zh)
 (Pr:AY5 NQ zT)
 (PN:((zs>0)->((zs<=(max ((-LO)-zR) ((-Ki)-zT)))/\((4*zs)<=(max (NQ-(4*LO)) ((-zF)-(4*zT)))))))
 (Qo:(zg>=0))
 (My:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (Ki>0) then 1 else 0)))))
 (PZ:BLU zX zk zH za zR)
 (Oe:BVY zY zo zg zl za zR)
 (St:BE9 zX zY)
 (Vh:(zg=Ki))
 (r57:(zl<=((2*zs)-zo)))
 (ZF:((zs>0)->(zl=((2*zs)-zo))))
 (iW:((zY%2)=0))
 :0<=(((((0+(1*zk))+((-1)*zs))+(1*za))+((-2)*(za%2)))+(4*zi)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let WQ:ℤ:=((za+0-0-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let oE:ℤ:=(max (za+3*0) (sZ))
  let AC3:ℤ:=(max (-LO-zR) (-Ki-zT))
  let AE1:ℤ:=((zY)/2)
  let AGD:ℤ:=((za)/2)
  exact SdG (x0:=zR) (x1:=zT) (x2:=zX) (x3:=zY) (x4:=za) (x5:=WQ) (x6:=oR) (x7:=AGD) (x8:=AE1) (x9:=zg) (KW:=Ki) (LH:=zh) (LS:=zk) (LU:=zl) (Kp:=zm) (KN:=XL) (La:=sZ) (Ku:=oE) (KV:=AC3) (KL:=zo) (MI:=NQ) (MU:=zs) (MJ:=NC) (MD:=zy) (Mq:=LO)
   Heu
   om5
   A0a
   Agk
   CHQ
   CHR
   CHS
   AvQ
   om2
   om0
   (Hex r4)
   r5
   (AqB r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (Atb NZ)
   (A5L OI)
   (om3 Pc)
   OP
   (CHU Oo)
   (AY8 Pr)
   (AvR PN)
   Qo
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (BAW St)
   (A3n St)
   (AZ5 Vh)
   (BeC r57)
   (BEJ iW)
   (OB no)
   om6
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
 .let WQ:ℤ:=((za+1-0-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let oE:ℤ:=(max (za+3*0) (sZ))
  let AC3:ℤ:=(max (-LO-zR) (-Ki-zT))
  let ALA:ℤ:=(if 0<Ki then 1 else 0)
  let AE1:ℤ:=((zY)/2)
  let AGD:ℤ:=((za)/2)
  exact SdH (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zX) (x4:=zY) (x5:=za) (x6:=zd) (x7:=WQ) (x8:=oR) (x9:=AGD) (KW:=AE1) (LH:=zg) (LS:=Ki) (LU:=zh) (Kp:=zk) (KN:=zl) (La:=zm) (Ku:=XL) (KV:=sZ) (KL:=oE) (MI:=AC3) (MU:=ALA) (MJ:=zo) (MD:=NQ) (Mq:=zs) (NJ:=NC) (Ms:=zy) (Lr:=LO)
   EZ3
   FsL
   om5
   AyY
   A0a
   Agk
   BV3
   Bbv
   BOG
   Bj2
   Bhl
   BOH
   AvQ
   EuU
   Azp
   om2
   om0
   r5
   (AqB r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   r9
   (Atb NZ)
   (A5L OI)
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (BPo Oo)
   (AY8 Pr)
   (AvR PN)
   Qo
   (BOI My)
   (Bhn My)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (BAW St)
   (A3n St)
   (AYv Vh)
   (AZ5 Vh)
   (BeC r57)
   (CdG ZF)
   (BEJ iW)
   (OB no)
   (OA)
   om6
   (OA)
   (OA)
   (OA)
   (OA)
 .let WQ:ℤ:=((za+1-0-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let sZ:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let oE:ℤ:=(max (za+3*0) (sZ))
  let AC3:ℤ:=(max (-LO-zR) (-Ki-zT))
  let tF:ℤ:=(if 0<zg then 1 else 0)
  let ALA:ℤ:=(if 0<Ki then 1 else 0)
  let AE1:ℤ:=((zY)/2)
  let AGD:ℤ:=((za)/2)
  exact SdI (x0:=zF) (x1:=zR) (x2:=zT) (x3:=zX) (x4:=zY) (x5:=za) (x6:=zd) (x7:=WQ) (x8:=oR) (x9:=AGD) (KW:=AE1) (LH:=zg) (LS:=Ki) (LU:=zh) (Kp:=zk) (KN:=zl) (La:=zm) (Ku:=sZ) (KV:=oE) (KL:=AC3) (MI:=tF) (MU:=ALA) (MJ:=zo) (MD:=NQ) (Mq:=zs) (NJ:=zy) (Ms:=LO)
   EZ3
   FsL
   Ar6
   om5
   BV3
   Bbv
   BOG
   Bj2
   Bhl
   BOH
   AvQ
   Azp
   A16
   (OA)
   EuU
   Azp
   om2
   om0
   om0
   r5
   (AqB r6)
   (om7 r7)
   r9
   (Atb NZ)
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (BPo Oo)
   (AY8 Pr)
   (AvR PN)
   Qo
   (Bu9 My)
   (Bj3 My)
   (BOI My)
   (Bhn My)
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (Am2 Oe)
   (BAW St)
   (A3n St)
   (AYv Vh)
   (AZ5 Vh)
   (BeC r57)
   (CdG ZF)
   (BEJ iW)
   (OB no)
   om6
   (OA)
   AbB
   AbB
   IyD
   om8
   (OA)
   BvA
   Ivm
   (OA)
   (OA)
   (OA)
   CDL
   Iwl
   Cqd
   (OA)
   D3D
   (OA)
   om8
   AbB
   AbB
   (OA)
   D3G
   (OA)
   Bu8
   (OA)
   EJA
   Cqe
   GdL
   BgX
   EJN
   (OA)
   (OA)
   om6
   EJD
   FK5
   EZ5
   BgX
   AbB
   (OA)
   (OA)
   Fsg
   Gc9
   (OA)
   FsQ
   (OA)
   Gcx
   (OA)
   (OA)
   He4
   Gc7
   Gc7
   Iwk
   (OA)
   Iwo
   (OA)
   (OA)
   EuB
   (OA)
   (OA)
   Gcz
   (OA)
   (OA)
   GdL
   (OA)
   (OA)
   Iva
   (OA)
   He1
   FsK
   Gcy
   (OA)
   Hey
   Iwh
   Hey
   (OA)
   (OA)
   (OA)
   Iwf
   (OA)
   GdX
   (OA)
   Hez
   (OA)
   (OA)
   (OA)
   (OA)
   GdY
   (OA)
   (OA)
   (OA)
 .let oR:ℤ:=((1+zm)/2)
  let sZ:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let oE:ℤ:=(max (za+3*1) (sZ))
  let AC3:ℤ:=(max (-LO-zR) (-Ki-zT))
  let AGD:ℤ:=((za)/2)
  exact SdJ (x0:=zR) (x1:=zT) (x2:=zX) (x3:=zY) (x4:=za) (x5:=oR) (x6:=AGD) (x7:=zg) (x8:=Ki) (x9:=zh) (KW:=zk) (LH:=zl) (LS:=zm) (LU:=sZ) (Kp:=oE) (KN:=AC3) (La:=zo) (Ku:=NQ) (KV:=zs) (KL:=zy) (MI:=LO)
   om5
   BMs
   BSs
   BHc
   BgW
   BHd
   AvQ
   om0
   r5
   (A5x r6)
   (om7 r7)
   r9
   (BFO NZ)
   (om3 Pc)
   OP
   (BJG Oo)
   (AY8 Pr)
   (AvR PN)
   Qo
   (OB PZ)
   (OB PZ)
   (Aig Oe)
   (A3n St)
   (AZ5 Vh)
   (BeC r57)
   (OB no)
   om6
 .let oR:ℤ:=((1+zm)/2)
  let sZ:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let oE:ℤ:=(max (za+3*1) (sZ))
  let XQ:ℤ:=(max (NQ-4*LO) (-zF-4*zT))
  let ALA:ℤ:=(if 0<Ki then 1 else 0)
  let AGD:ℤ:=((za)/2)
  exact SdK (x0:=zF) (x1:=zT) (x2:=za) (x3:=oR) (x4:=AGD) (x5:=Ki) (x6:=zh) (x7:=zk) (x8:=zm) (x9:=sZ) (KW:=oE) (LH:=XQ) (LS:=ALA) (LU:=NQ) (Kp:=zs) (KN:=LO)
   om5
   BMs
   BHc
   Bbw
   BHd
   BOE
   A16
   EuU
   om0
   r5
   (A5x r6)
   r9
   (BFO NZ)
   OP
   (BJG Oo)
   (AY8 Pr)
   (BV1 PN)
   (BOI My)
   (OB no)
   om6
private abbrev kR:=(d 105 (s 5 14 16 0x8304b80020051241904b809045cb2e20a01280424109100800244241) (s 5 14 18 0xb104b8002005125890a7809045d4110444109002e014805c302000822e38241))
private abbrev Ub:=(s 4 17 23 0x45dc4036026790b86b159c171c2ba1065082e2c17020b820b8102e0082c24161093086080170e0b8205c002e0c2e0c1821)
private abbrev SS:=(s 5 12 23 0x1a71a41750eaf030410210e11e90e11a23421a00a10a30a01440620e21401433460a1)
private abbrev kT:=(s 5 15 23 0x250806204410d8429001ba02ca940a04082c0094105840b0416102c105804304b2102c606ca100c2c31648)
private abbrev Q9:=(s 5 17 16 0xac0080200700c0bc23340017b2002c5781080819a04cd0658812c418179417946688)
private abbrev YY:=(s 5 25 25 0x1ba8002051ba00009e80016acc02cd4e0105d00015d0005330006ea0100ae8a803ba840a374602ba04015d01008230813480209a407010a90002e08802ba00020ba00105d080306a813480c021521)
private abbrev kV:=(s 4 14 26 0xd4046504882650080128010c12fac1405108c4561091024211887a11e9816007c00b20480160058410a1e981f1)
private abbrev kZ:=(s 5 15 25 0x400521cc9c10f6481c2020097112a803012a072e125c115014a852a092a0044108825a084218c001484541e5431681)
private abbrev l5:=(s 5 14 23 0x3651780d05178262234039e0e7a148258217010b84b0009853c04f002614f009e5e7c0263580426e)
private abbrev ka:=(d 88 (s 4 11 25 0x3a30e1a14382e2741a0344342514104a0081740e8040ba03bc6c4da980204a04469b0) l5)
private abbrev Uc:=(s 4 12 25 0x8022700994940909c09c602a4e40612a29e09e29e12a14e64e44200723b31f01822a44ea420)
private abbrev MN:=(s 7 8 2 0x80d7)
private abbrev kb:=(s 4 16 27 0x4021ec24901ab03051028812f0014411ec0ae00ae085d085e84110177026ac06ac26ac177015e8405115e831c451c411c4477045e8b)
private abbrev YZ:=(s 4 12 28 0x8020e00990714200710909c09c60213288040612a25c05c25c12a18068031930711912700601822a480b)
private abbrev kc:=(d 84 (s 4 10 16 0x70265984a71c4a86a901088e23a3473c4f3734f0) (s 4 11 16 0x28d304a4948694804211c238415743b1162648d34b10))
private abbrev ke:=(s 4 16 24 0xc00a01d10243004200b001d1016601a0030100b70101002100e700e3034003460160012101210160016300e503440120)
private abbrev kf:=(s 4 15 25 iZ)
private abbrev kg:=(s 4 15 25 (MH iZ 305 0x1d 140 0x17))
private abbrev kh:=(s 4 19 24 0xad0000f50800b2009e000bc00348405d3002e001a42017180670015a1005d2011840f5383d4302b40056a000b800170005c002e8005d4815a5)
private abbrev ki:=(s 4 16 25 0xd00001c700e1016800c00160008001820174034100c001a600e1002100e701c3034003470160002201700171001703440160)
private abbrev kj:=(s 4 15 25 (KB iZ 31 0x800080052000000400000000a07d40e080b8018e03d807901d7028a0f0008b80a201240104047))
private abbrev kk:=(s 4 17 25 oJ)
private abbrev ko:=(s 4 17 25 (KB (KB (KB oJ 357 0xe04b7) 276 0x7) 160 0x17))
private abbrev kp:=(s 4 17 25 (KB (KB (KB (KB oJ 357 0x3a00000e04b7) 276 0x7) 160 0x17) 40 0x2f))
private abbrev kq:=(s 4 20 24 0x8c80202ae00018602af5011a20131002af1026280232001310022e80066102ca1052c2052c0052c107f63087000414602624026200262302ca504145)
private abbrev ks:=(s 4 21 30 0x377804071800026b01d960070c0076510386401bbc0070c00910600a30805c0414202182820c140060a0444702070c10aa08044e480e1860a92002a4982a480152460a10101c3000e18822728070c0)
private abbrev k6:=(s 4 20 24 0x9000202e0000582032a20178a032a8033810240a0118107a8107a8207a8007a810f500015a30568202b4302d92015a102d9002d900007207a8505685)
private abbrev k7:=(s 4 22 20 0xf4e00c007a0002304077e2001aa8077e102fc980700003d3ac01ec20317080c5c2017e500f4e003d39c09e310278dc0c5c403d39009e30)
private abbrev k8:=(s 4 19 24 rZ)
private abbrev k9:=(s 4 19 24 (KB rZ 156 0x5f000000004b))
private abbrev PR:=(s 6 9 3 0x428c528)
private abbrev kC:=(s 5 15 22 0x268082441500111077102203b802a0232046407700ee0077126823b9c2219ba0bb8f8c84328465b0ca1)
private abbrev kD:=(s 4 15 23 0x170040e100d704640a90208041602fa0688028809b0122068406981a104a20940032806000c2050404981ac)
private abbrev kI:=(s 4 20 23 0xfb801058e10022001daa04ee408dc008dc603eed0392003cc1010a10392b039210392101b8303921041010410301c9003926039230392a01c91)
private abbrev YT:=(s 5 19 20 0x2b804cf97655243784d9541b2a9442288b62152646a4c8091412932052642245029324ab5e156bd011100b360a9330)
private abbrev UN:=(s 5 12 22 jY)
private abbrev UR:=(s 5 12 22 (KB jY 153 0x7))
private abbrev kL:=(s 5 19 23 0x12e00c011280a2003050060800d5001aa50210204bbc034082d8305b000170816c002d81005c016c0c0d54013a50274004e8001e102d90)
private abbrev M9:=(s 5 12 15 0x90e11e48418a40108118b1848031411420600600c518e)
private abbrev Q8:=(s 6 13 14 0x1218223185200420230b182400c502282060030030a30e)
private abbrev K5:=(s 7 8 2 0x8ed3)
private abbrev Ua:=(s 5 8 13 0xcf32412244613546418b242032)
private abbrev Lo:=(s 7 9 3 0x43d38c5)
private abbrev Nn:=(s 7 8 4 0xca819480)
private abbrev kN:=(s 5 14 19 0x27140a145822c2016130905838a0474105046400a142845e11dc32c04b0a5e0428c)
private abbrev S5:=(s 6 9 7 0x42d1046599108052)
private abbrev K7:=(s 7 8 2 0xc191)
private abbrev SE:=(s 6 8 4 0x9e4d6f55)
private abbrev K4:=(d 83 K7 SE)
private abbrev L5:=(s 6 10 3 0x4c8a10d)
private abbrev MM:=(s 5 13 13 0x41026402c056022022008404c04e0230148040032)
private abbrev SF:=(s 4 15 19 oK)
private abbrev kt:=(s 5 16 21 0x990a008028f028604c50683028604010082038503890d0000a000a50a4107c30384038700a000a20a40)
private abbrev Yz:=(d 118 (d 83 (s 6 9 8 0x81c551046599108052) K4) kt)
private abbrev Qv:=(s 4 15 22 0x280403af07580d0c0a40042038a0724340005000a804c01608221026006001d00103038e014002902c0)
private abbrev Pn:=(s 5 8 11 0xcf32412244613546522032)
private abbrev Uh:=(s 7 9 4 0x88d410090)
private abbrev L8:=(d 98 Nn Uh)
private abbrev K9:=(d 98 Lo L8)
private abbrev N0:=(d 98 Pn K9)
private abbrev Su:=(d 83 (d 98 K5 N0) K4)
private abbrev ku:=(d 67 (d 54 (d 83 (d 98 K5 (d 98 Ua (d 98 Lo (d 98 Nn (d 104 kN S5))))) K4) L5) (d 116 (d 101 MM (d 4 SF (d 3 Yz Qv))) Su))
private abbrev Sz:=(s 5 13 22 0x2002295061182cd800c16c20510d1a0821c0b611406d846830a046c03603600a0050a38c)
private abbrev N1:=(s 7 10 5 0x2112188930110)
private abbrev LR:=(s 6 9 5 0x11824400b934)
private abbrev O0:=(s 6 9 7 0x4448c48401f88290)
private abbrev Uj:=(d 81 LR O0)
private abbrev kv:=(d 81 N1 Uj)
private abbrev Ls:=(d 98 kv K9)
private abbrev kx:=(d 98 K5 Ls)
private abbrev N2:=(d 83 kx K4)
private abbrev O2:=(s 7 10 5 0x2032590b2094a)
private abbrev RK:=(s 6 9 6 0x222463e9311644)
private abbrev N4:=(s 5 8 7 0x98289d96382023)
private abbrev Rd:=(s 6 9 9 0x11123121684a20a2c8043)
private abbrev ky:=(d 3 N4 Rd)
private abbrev T2:=(d 4 RK ky)
private abbrev On:=(d 98 T2 K9)
private abbrev Yd:=(d 112 Q8 (d 74 (d 45 ku (d 116 Sz N2)) (d 116 O2 (d 83 (d 98 K5 On) K4))))
private abbrev K3:=(s 6 8 4 0x9f4c6f55)
private abbrev Nr:=(s 5 13 22 0x25aa74f3a3a5a8d05a030410e0cf823831f03411a08d0113209804c0020100b40470ad06)
private abbrev Yn:=(s 5 16 22 0x260bae09800ba113100ac2abc300e105e23a803a8027823a8396441624162124042400240103815bc71626)
private abbrev SW:=(s 4 19 23 tY)
private abbrev LI:=(s 4 16 23 0xd80800af00aa00b5036002c002d20e03006102a303600223036209a40864086101c401c001c0007000d109a70866)
private abbrev Ud:=(s 5 15 21 yG)
private abbrev LL:=(s 7 10 6 0x8051842c82410c5)
private abbrev Lq:=(s 6 9 8 0x88ab6108526904a840)
private abbrev QL:=(s 5 15 23 (O5 yG 30 1 0x180030f02ca083c0fa07aa000014c12800400005400110b4067f0e0e14683))
private abbrev Pe:=(s 4 19 23 (KB tY 216 0x35))
private abbrev Sm:=(s 5 15 22 (KB (O5 yG 15 187 0xc001878065) 1 0x90c3a0c683))
private abbrev Sn:=(s 4 14 19 yH)
private abbrev L7:=(s 6 9 12 0x4120a22822241d1068431009686)
private abbrev L6:=(s 5 9 14 0x8442489084887240b23646100910c46)
private abbrev LP:=(s 6 9 6 0x22a48801da2706)
private abbrev Nt:=(s 5 10 19 0x161cc440321803010312149689c3084f0d13461010122746)
private abbrev Mr:=(d 81 LP Nt)
private abbrev Nz:=(s 5 12 18 0x70099128012884012428c68c0823839013832c5d04d043c4209d06)
private abbrev Sq:=(s 5 10 22 0x40331100c8600c040c48425a230c21180833048309744d1cc122746)
private abbrev K2:=(s 7 9 3 0x40556c4)
private abbrev Qn:=(s 5 8 14 0x81984b428441358083838b244052)
private abbrev Yt:=(s 4 17 23 0xbb3e01003a800e1001c00ac403a600b8801dc0f8203440100801080384026101300070404c20135034201a34038a0686)
private abbrev Ue:=(s 5 12 19 0x403860b9274b0e37483496860823853832e5d04d06260260024945d06)
private abbrev Mx:=(s 6 9 6 0x202ad2c214a890)
private abbrev Ug:=(s 4 14 18 (KB yH 140 0x2fc1c08800102ecce23304bca1de8c29))
private abbrev Uo:=(s 5 14 20 0x10093000f007121d0096925800e207007480d2468602083850e24d04801826009ae006)
private abbrev TH:=(s 5 12 23 0xb911801685801602231886a9682703081382680680682683684d04d06480481209d06)
private abbrev TR:=(s 5 11 23 0x174460168580580f18c8592d0a4184138420040082111a13430e048240843686)
private abbrev K8:=(s 6 9 12 0x826055084201510e802890082d0)
private abbrev Up:=(d 98 K5 (d 98 N1 K9))
private abbrev Uq:=(d 98 K5 (d 98 O0 K9))
private abbrev Ur:=(d 81 (d 83 Up K4) (d 81 LR (d 83 Uq K4)))
private abbrev TT:=(s 6 9 12 0x8268490852a21d004f2090082d0)
private abbrev Z3:=(s 5 16 25 qY)
private abbrev Lx:=(s 5 7 4 0x7b45aae)
private abbrev l1:=(s 4 16 23 0x5c8d00800c000b802c000b001e300c80426034203420383004101c2034103440346068406860240024101090686)
private abbrev l2:=(s 4 13 23 0xba201006005c05801600f303405980841a20e180841c404102201186883460380484112346)
private abbrev Lg:=(d 81 l1 l2)
private abbrev L9:=(s 5 18 21 0x508d805003ec0268402c5036000b0002d08150100404018102a0c0d800220c0d870861021860170005c100b242186)
private abbrev Td:=(s 4 17 23 0x6c008088a014b00a98052002a201650360016000b440a8101a0803040a8606c0022181b1c218810c301c000e000e1a10c6)
private abbrev N8:=(s 5 19 21 zI)
private abbrev Z5:=(s 5 19 22 (KB (O5 zI 19 274 0x7) 1 0x1608d001063))
private abbrev Q0:=(s 6 9 11 0x4130666429510e802890082d0)
private abbrev Us:=(s 5 21 21 0x278a92000801d00092220094c004a30124080260401e810110080110401e8404901024820124180948804a430163000b1800b19a04a46)
private abbrev N9:=(s 4 19 24 _hc)
private abbrev ZB:=(s 4 19 25 (KB (O5 _hc 19 253 0x13) 1 0x600e4a00548020b))
private abbrev NL:=(d 101 ZB Z5)
private abbrev Md:=(s 6 9 8 0x80408cc9c40a10a890)
private abbrev Mo:=(s 5 9 9 0x8b23a1cab1f100808c8d)
private abbrev Ut:=(s 5 14 20 0x98047121d012e94b800e216007411e183491a180820e14389341330609802610827306)
private abbrev Te:=(s 6 9 6 0x242664293c8890)
private abbrev T4:=(d 82 (d 98 Lq (d 114 Mx Ls)) Te)
private abbrev N5:=(s 6 8 3 0xa47d4c)
private abbrev Uk:=(s 5 12 22 0xb911801685801602231886a9682703081382681682683684d04d06480481209d06)
private abbrev Ul:=(s 5 11 22 0x2e88c02d0b00b01c3190aa5a138308270840882106213426861c090484e86)
private abbrev Po:=(s 5 8 13 0x81984b4284413584838b244052)
private abbrev T7:=(d 82 (d 114 Mx (d 98 Lq Ls)) Te)
private abbrev MP:=(s 5 8 13 0x8b857e2e868182838841452032)
private abbrev Z2:=(s 5 16 24 (Qt qY 16 1 0x800100012f410aa3083000011913000093c1a261aa228291))
private abbrev Pq:=(s 5 9 15 0x22f16cf6ba19028241a2d0220101010092)
private abbrev Kj:=(s 5 12 20 0x893743d0b752682703081384605300704d04d01424420420020201707d06)
private abbrev kz:=(s 5 17 25 0x2a05d00aba413000ba1203802b0a030600e202f0901845ac205e22030a03102c48568112020900048020381406081794ad004065)
private abbrev MT:=(d 87 kz MN)
private abbrev P5:=(s 5 16 24 0x260bae09800ba113100ac2abc300e105e23a80250027822501158180c416242ba124042400240103815bc72ba01585)
private abbrev P6:=(s 4 18 24 0xa802003ae00b0003a1016340a8200d08478100084004100708110102e101101096100684034040a9402a400a91003c42587034000685)
private abbrev Lw:=(s 4 18 24 0x9002000af002a800b50240002c000b4802c100384006100a8c03600088c03620101008640380401c40070001c10018404070380005a5)
private abbrev MZ:=(s 6 8 3 0x8d597e)
private abbrev Um:=(s 4 13 25 0x1808d6487380801c1644064dac464035964044020e231298919093a49d093d09e04f1078b20644b3a6)
private abbrev P7:=(s 5 12 19 0x96070608f70b712686082383b413833e4d00d04d01244240241209d06)
private abbrev N6:=(s 5 15 18 0xf53d3040d0c5a3cb4b94010504120c9a08483134a82110408ec41d803b14242a086)
private abbrev Py:=(s 5 14 24 0x2a5474e0100741021454a1a0bb0101040810e08d013410d018410d046804aa42a80aa107861076800d05)
private abbrev Mc:=(s 5 14 21 0x4011e013011c4874025a496307007470f2868602083850e20d003412001099026009ae006)
private abbrev N7:=(s 5 12 21 0x685b911801611471600831881c968270308138fd00d04d0258314014bd05580)
private abbrev T8:=(s 5 11 21 0x583ca2200c430030018c43ac01d2d09c184139fa034268610080484e86)
private abbrev T9:=(s 5 10 21 0x10130e313008610500210c718089689c3084efd0344d188042f46)
private abbrev Re:=(s 4 16 23 yF)
private abbrev Un:=(s 5 15 26 _he)
private abbrev To:=(d 42 (s 6 9 8 0x80208cc5c20910a890) Md)
private abbrev W1:=(s 4 19 24 _hf)
private abbrev PL:=(s 4 10 17 _hg)
private abbrev Q4:=(s 5 11 20 0x58394440188600600318881d2d09c184139fa034268610080484e86)
private abbrev Q6:=(s 4 12 21 0x4b07c604b3874873881233489030421c51c31f56846861201211024805a5686)
private abbrev Tq:=(s 4 16 24 (KB (O5 yF 16 233 0x7) 1 0x585b00433))
private abbrev Tu:=(s 5 11 20 0x10b74460168580580218c81d2d09c184139fa034268614080464e86)
private abbrev i3:=(s 5 16 26 (KB (KB (KB (KB qY 355 0x4c2a4c66170209d) 264 0x5f) 130 0x104f1) 39 0x37))
private abbrev i4:=(s 4 19 25 (KB (O5 _hf 19 253 0x43) 1 0x16032c0058b))
private abbrev i5:=(d 104 (d 88 (s 5 13 20 0x9611c48e86d0b3a3a5a8d080410410e0d6823831f2b411a0226413009843d2d06) P7) N6)
private abbrev M5:=(s 5 9 14 0x301004d8b108401b20d04404810082d0)
private abbrev Rh:=(s 6 9 9 0x100802a1085740a10a890)
private abbrev i6:=(d 114 (d 44 M5 (d 42 (s 6 9 9 0x100402a0885720910a890) Rh)) (d 98 (d 83 K5 K4) (d 98 N1 K9)))
private abbrev i7:=(s 5 12 27 0x5903ac0e81c00e31642c42a91a2ec30210e27c07c07c27c02c21433403443462a03810826812c4346)
private abbrev Mp:=(s 5 13 23 0x351805e1ca0b007052e01a296180881c2964441cb0c6803441a09510a80541040a584f0a346)
private abbrev M8:=(s 5 15 23 _hh)
private abbrev LC:=(s 4 12 24 0x1e21c602f1ca0701c70fa1a2b430220e15a15a24c3b433403443413643603610815a7346)
private abbrev U1:=(s 5 14 21 0x14c406985ae15005a12a4fd4114040a10489d814c09d83f51082420853044c013037f1c826)
private abbrev Rt:=(s 5 9 13 0x814c12c8484208d50883859108052)
private abbrev i8:=(d 111 (s 5 13 23 _hi) Mp)
private abbrev i9:=(s 5 15 25 (Qt _he 15 1 0x800200057a0af40d8030748000991300014f0a4200291))
private abbrev W2:=(s 5 16 25 (MH qY 130 0x241b18088c629cdc34bb2e42071688140d218800040000000000104f1 39 0x37))
private abbrev Ln:=(s 5 15 23 (KB _hh 188 0x3f))
private abbrev U4:=(s 5 15 23 (MH yG 137 0xe2c1d2816702c101a2364a6c0e5810600980c3c1b501d201541 22 0x27))
private abbrev j3:=(d 86 (d 54 (d 43 (d 104 (d 88 Kj P7) N6) (d 88 Ln U4)) (s 6 8 4 0x415da84d)) (s 6 9 11 _hj))
private abbrev j5:=(d 88 Ln (s 5 13 23 (KB _hi 148 0x77)))
private abbrev Uv:=(s 4 14 24 0x2a2856a035805709982a0014c5442132de30144092500540250005471050416210084105096611510416)
private abbrev ZH:=(s 4 17 21 _hk)
private abbrev ZT:=(s 4 19 23 _hl)
private abbrev Tf:=(s 4 19 23 0x2e36f00100a85000dc00b00003080b4000b9000d0c0bc4800410038402d180880801c300d0001a200478008f0023c60040400e380686)
private abbrev Zh:=(d 98 Tf (d 85 (d 67 (s 6 9 3 0x444bd24) (d 98 Pn (d 98 Lo (d 116 MM L8)))) (s 7 8 2 0x80d5)))
private abbrev Zk:=(s 4 19 23 (KB _hl 329 0x5d))
private abbrev Q1:=(s 4 16 22 0x5a401c60022d00801c20250034a007001cc01a20349002200e500e90346009000f100f10090009b034500f0)
private abbrev V1:=(s 4 13 24 0x585012c7066813bc0b007065841898d300841c1c2065030857803416510d16a80540840c38a686)
private abbrev P8:=(s 4 17 22 (O5 _hk 17 1 0x40446003603b981ec80008000000900044c018c07430343))
private abbrev P9:=(s 5 13 21 0x7024a98600605a0a0e0060c70ed0d0809c20704704d0016811562602009c1f4028a4)
private abbrev V2:=(s 4 17 26 0x1219d0010083808c8100a046d0242006080e8e012100408060c018200c20061006101002023100a0805180462017100c38200404600233)
private abbrev Zn:=(s 4 19 29 0xb0dba01000e800009006810035000b0001d1805840116600d080ba48004100384059040b22010c10038801a04000b0002100080029400530801010038e01a04000800013)
private abbrev Rf:=(s 6 9 7 0x42d0a495c1008051)
private abbrev Zo:=(s 4 19 20 0x80dd62004001300ba203960058a804c000ba10261402b080b14800e200bca017a40b13003d4007a000f5402f281626)
private abbrev V3:=(s 4 17 25 0x1a002016280e8003000041068280a54075e068201a200804008201cb00e201a04030801810038803800300030300e381a0403000183)
private abbrev Ve:=(s 4 17 27 _hm)
private abbrev Vn:=(s 5 15 24 _hn)
private abbrev Q3:=(s 4 17 27 (KB _hm 357 0x20003))
private abbrev Zp:=(s 5 16 26 0x911c008030000220685008503020484048300a3030202a6004101c3080108020381024001c40681002c010101c7068100200023)
private abbrev Zq:=(s 4 19 27 _ho)
private abbrev Zz:=(s 4 19 27 (MH _ho 342 0x4060059405e340b2300587 83 0x5))
private abbrev ft:=(s 5 13 25 _hp)
private abbrev i2:=(s 5 13 25 (KB _hp 266 0x819485d83ae19f))
private abbrev Vq:=(s 4 20 22 0x130ab1001000460174302c41022090174800d330158202c49001c200bc1034c1034c2029030698402c4b02200022010070300bc502c46)
private abbrev l3:=(s 5 9 17 0x8144c3090802190908411aa11070840a188250)
private abbrev Vv:=(d 81 (s 5 9 15 0x205130c2490c8484208d50883842051050) (d 81 LR l3))
private abbrev X3:=(s 4 16 26 0xf00800c3068502c500cb02e0006203c50a03004101c20341034203430a04068000b000b4024402400241010106c7068100b000b3)
private abbrev XX:=(s 5 15 25 (KB _hn 181 0x2830d459485d608b43a18411822544aca05c5258034107c7))
private abbrev jr:=(s 5 15 24 (O5 _hh 15 1 0x806183034c00a009781d1864408000e690182600085400b9024604c083a0c683))
private abbrev Xb:=(s 5 14 23 0x743680588816007412c4068401040820e072803401a82bc00d02ca10d06549152054841e30e14d06)
private abbrev Xf:=(s 5 12 22 0x2d33836814493880c20203283830411c2c80680602c80682c8468b500501109686)
private abbrev jt:=(s 5 15 24 0xe8668282c0074116201a09880804101040e059400d003504bc006814b041a0c5490a90152103c262041c28d06)
private abbrev Xs:=(s 4 17 22 (KB (O5 _hk 17 311 0x3b4703a3af029) 1 0x190408c6003603b901ed00f6c00040090000cc03aa078f0343))
private abbrev Xv:=(s 4 16 21 _hq)
private abbrev ju:=(s 4 19 24 (KB _hl 95 0x2c34000200004049600000000010174e01442068140cb3000630030604c000a80019830260e05114000300c1f))
private abbrev jw:=(s 4 17 21 0x96203e4e80300716038702598008006440689002100714038601f4034001a180248012000908040c0b4a0686)
private abbrev Xx:=(s 4 18 23 0x25c000045c0c1100f00051c030700843025e0034105b0c16c000b8816c005b0401700b60c0d500355807f401fc007f305b1c0d56)
private abbrev jx:=(s 5 17 24 0xb0008124805c802eb01c181618058202020282814203b001d800460023041282094108c2017840d4605050ec08230011841180)
private abbrev Q7:=(s 5 16 24 _hr)
private abbrev S3:=(s 4 13 29 0xcf9c4903c80e0630e9270c628301030878018440120003048022000f227002e01752e283083c20c54e085c02e45c0)
private abbrev UD:=(s 5 16 23 0x990a00802830d050545028604c50683028604010082038503890d0003e003e50a45038403850d0103e003e20a40)
private abbrev Xy:=(s 5 16 27 _hs)
private abbrev UE:=(s 5 16 23 (KB (Qt _hr 16 224 0x280000404cd02250d030282030004020689) 5 0x85d08132013207810032877184d))
private abbrev jz:=(s 4 18 23 0x3100c0051412c400b0001410162402600038c0c480010801c40160001c801a000680012c004bb021000103007140681012c004b3)
private abbrev Xz:=(s 5 16 27 (KB _hs 233 0x1))
private abbrev Y5:=(s 5 14 26 0x6000e83d0112463a48d04200410114002023a04e800804e811d0050468002e00b9c6c308085010815a010b802e3)
private abbrev Y6:=(s 5 17 24 0xf0020490817800a030f82042181420078109c20300403040a85054489c0017400ba00bc18051002800145054289c0417400ba3)
private abbrev Y7:=(s 4 17 29 0xda00b80382f003f8e2ac0170307f38da0205c11382060040602094005e10680434000bc10d008340012884e000738039c02f1a094105e2938041ce00e73)
private abbrev k3:=(s 5 16 29 _ht)
private abbrev YD:=(s 4 12 30 0x72538080539147010849610e1c10214e43010611c00e20e10e00e10e10701c49c02402408ed1c10e59c1240243)
private abbrev YE:=(s 4 12 29 0x6353808044710e110772049610e1c10214e43010611c00e20e10e00e10e10759c024024e1c10e59c1240243)
private abbrev YN:=(s 5 17 29 0x1400408410740019061a0309000bf1010820c9002808d01808020f00068101e040f000d0103c080f14d00019600cb00e82c20020f0106829a00432c01963)
private abbrev WC:=(s 5 17 25 _hu)
private abbrev Rv:=(s 4 13 30 0x1252d464029a85208100845041c93002127301843800e207083801c20e10380711380240120482c3021c1072a704480243)
private abbrev U6:=(s 4 14 25 0x6a90d9a80606d45231f1c5270d600a1069802203883e10f800e10f841f41a00346015005001440830394346)
private abbrev Wd:=(s 5 16 23 (KB _hr 81 0x58850cc532601110500826180a2820181200101828181850742874403f00772010201000575))
private abbrev l4:=(s 5 16 29 (KB _ht 194 0x10001cdd08de581344dc1cc01c540468080e0c00040e040e003304550c581))
private abbrev S0:=(s 4 13 29 0x9296e32011202265080420a08e10724c00849cc0610e003881c20e007083840ea9c012009303021c1072a704480243)
private abbrev Wf:=(s 5 19 30 0x47a84f00409f040e5100cc00de021270a09f040cc3847a80278214518032080b80040840170402e00204100b8200b94514002c20058401ca2c0c8080b810408a28a04161002c23)
private abbrev j6:=(d 96 Wd (d 96 l4 (d 96 S0 Wf)))
private abbrev j7:=(s 5 17 25 (KB _hu 211 0x29))
private abbrev j8:=(d 43 (d 93 WC (d 108 Rv (d 84 U6 j6))) (d 93 j7 (d 108 Rv (d 84 U6 j6))))
private abbrev Wg:=(s 5 16 29 (KB _ht 384 0x10003))
private abbrev j9:=(s 4 12 29 0x47538080447310772026049510e1c10214e60611c00e20e10e00e10e10759c024024c1811c10e59c1240243)
private abbrev jG:=(s 5 19 28 _hv)
private abbrev jK:=(d 83 K7 (d 93 Y5 (d 84 Y7 (d 96 Y6 (d 96 Wg (d 108 YD (d 96 YE YN)))))))
private abbrev jL:=(s 5 13 27 0x6064507a05c228a1980ad0a4008404a002021408a004022810a014134005e02f3830c404501102e804bc05e3)
private abbrev jN:=(s 5 16 24 (KB _hr 304 0xc09cf012408e3))
private abbrev U7:=(s 5 16 29 (KB _ht 194 0x100018dd04de581344dc1cc01c540468080e0c00040e040e003304550c581))
private abbrev ja:=(s 5 19 28 (KB _hv 171 0x2000001c0063a400126184682027a20f6444c838880703a020e0081241800010490209200072285bc5))
private abbrev jc:=(s 5 13 28 0x8e8403040b205103239538604630083047001c20e087003821c10700e0e701380240122c3843810e2ce04900483)
private abbrev je:=(s 5 13 29 0x13118018410a1238528126113100413e1a708182543ce0e70a0824c02a0a70a7000e0070272c6025444e14e041c00e3)
private abbrev jg:=(s 5 13 32 0x888c00c2085092018204a048844440104f869c2060950ef837c27a09100a829c29c004802409c708084046025444e14e04240123)
private abbrev ji:=(s 5 16 29 0xa00301490f040592040302850e02008103830a010a020a0203810e020d00016001600e0001010100020402000201020103840e020d0101600163)
private abbrev Wl:=(s 4 18 28 0xd00a200a01d24058501d381a0002208068400c04008100e0803c100f1003c100e100d0000840021400d0402c101600034000d04008100e1c0d01008400213)
private abbrev jk:=(s 4 19 31 0x12c02003e1814850218800a0003e08050e0258205b1800e080c4205f000be0c17c002f820778208d0816c0004300086008d0c0ba20174002e8201c040621811a0023440b604021800433)
private abbrev jm:=(s 5 19 32 _hw)
private abbrev jo:=(s 5 19 32 (KB _hw 406 0x21))
private abbrev k5:=(s 5 17 24 0xa0020340c030e1301058181a04032005010683004040e06038101c100e1c340006e0037380c0c0f0004010383868040dc006e3)
private def K6 (a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
theorem OZq {zP zl WA OR zF zH zQ zR zT zU zX zY NN za zb zd ze zg Ki zh zi zk zm zo NQ zs O8 NC zv zy KQ LO:ℤ} (st:uev ze zi zb zH)
 (gd:zd+2*min zg Ki<=zP)
 (cy:2*zY=zo+2*zg-zl-2*za-4*zR)
 (BEs:(zR-zT)%64=0)
 (pd:zd<=zP)
 (Ba6:0<=6*zk-4*zl-2*zs+za+11*zd-4*zo-za%2+28*zi-6*zb+3*zP)
 (AfY:K6 ze (zy-4*KQ) (4*(zg-KQ)))
 (BPp:(zP+zd)%2=0)
 (CUQ:zg-KQ-NN+zY-zX-zY%2<=zv)
 (BQr:K6 (-zl-zo+2*Ki-2*zg) (2*zR+zP-zd-2*zg) (2*WA))
 (AzJ:zs=max 0 (-WA))
 (d75:zo=2*zd+zF)
 (l75:zl<=max 0 (2*zm-NC)+2*zi)
 (Zt:2*zX=zk+4*zH-2*za-4*zR)
 (ABf:0<=zT+zk+3*zi)
 (A2d:0<=zy)
 (BXF:NC-zm<(zm+1)/2->NC-zm-zi-za=2*zR)
 (CBE:min ((zm+1)/2) (NC-zm)-zi<=za+2*zR)
 (Aw1:zg=0\/KQ=0)
 (dji:0<=zd+zi)
 (BJw:zF<=1)
 (Atc:0<zm->min (max 0 (za+min ((za+3*(ze-zi)+1)/2) ((zm+1)/2+ze-zi+ze)-1)) (ze+zo+2*KQ)<=2*(zd+2*Ki)+2*KQ+za+ze-zi-zm)
 (nz3:zg-zi-zR-(max 0 (NC-(zm+1)/2-zh-zi)+1)/2<=zP)
 (CM9:0<=zk-5*zs+12*zd-zo+6*zi+4*KQ+5*zP-zR+2*zH+2*zv)
 (Br9:0<=35*zk-67*zs+17*za+34*zd-zo-17*(za%2)+138*zi-21*zb+32*zP+zR+zH)
 (ACr:Ki=0\/LO=0)
 (Br3:K6 (zy-4*KQ) (zF-4*LO) (2*(zP-zd)-4*KQ-4*LO))
 (AdB:K6 (2*(LO+zR)) (2*(Ki+zT)) (2*WA))
 (Ajo:NQ=max (za+3*zi) (max (4*zm+4*zi-ze) (2*zm+za+2*zi-zh)))
 (AIn:ze=1->zy=(if 0<zg then 1 else 0)/\zF=(if 0<Ki then 1 else 0))
 (oji:0<=zo+zi)
 (BLh:-NQ-1+ze<=4*zR)
 (AVc:K6 (zP-zd) (2*(zg+LO)) (2*(Ki+KQ)))
 (AKp:K6 zX zY 0)
 (C2f:NC=zo+2*zg)
 (sg:Ki%2=0)
 (dp:0<=zP+zd)
 (Aqj:zk%2=0)
 (Bzy:(zX+zU)%2=0)
 (o75:za+zh=2*zo+zy)
 (BXE:zb=1->za=0\/0<zm->zm+1<=zk+2*zi)
 (Cw5:0<zg->zm+zi-ze<=za+2*zQ)
 (EaV:zb=1->za=1->zk= -2->0<=zR)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:A6j za zh zo zy)
 (r8:AaU NC zo zg)
 (r9:(zm>=0))
 (NG:A7d zm NC)
 (NZ:BAJ zm zi zk)
 (Pc:(zy<=1))
 (Nu:(zF>=0))
 (OP:(LO>=0))
 (LQ:A6k zo zd zF)
 (Oc:AaU zQ zd Ki)
 (Oo:BAF NQ za zi zm ze zh)
 (Pr:AY5 NQ zT)
 (PN:((zs>0)->((zs<=(max ((-LO)-zR) ((-Ki)-zT)))/\((4*zs)<=(max (NQ-(4*LO)) ((-zF)-(4*zT)))))))
 (PT:(Ki>=0))
 (My:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (Ki>0) then 1 else 0)))))
 (Tw:BgD zo zg za zR NC zm ze zi zQ)
 (Rk:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (RC:(KQ>=0))
 (PZ:BLU zX zk zH za zR)
 (Rb:BC3 zU zo zg zT za zR)
 (TM:BGS NN zo zg KQ za zR)
 (St:BE9 zX zY)
 (Sx:BC1 zU NN zY)
 (lS:(((zR-zT)%8)=0))
 (r66:((((zg-KQ)-NN)-(zX%2))<=zv))
 (iW:(((zg-KQ)-((zg-KQ)%2))<=zv))
 (r83:(0<=(0:ℤ)))
 :0<=((((((((((((0+(11*zk))+((-26)*zs))+(4*za))+(16*zd))+(2*zo))+((-4)*(za%2)))+(46*zi))+((-31)*zb))+(14*KQ))+(13*zP))+((-2)*zR))+(7*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let XL:ℤ:=(max (za+3*0) (kS))
  let sZ:ℤ:=(max (-LO-zR) (-Ki-zT))
  let oE:ℤ:=(max (NQ-4*LO) (-zF-4*zT))
  let tF:ℤ:=(max (0) (NC-WQ-za-0+0))
  let ALW:ℤ:=((1+tF)/2)
  let AE1:ℤ:=((zR-zT)/8)
  let AGD:ℤ:=((zX)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((Ki)/2)
  let AGE:ℤ:=((za)/2)
  exact Gap74.uci (b 25 (b 12 (b 6 (b 3 (b 1 (l zF) (b 2 (l zQ) (l zR))) (b 4 (l zT) (b 5 (l zU) (l zX)))) (b 9 (b 7 (l zY) (b 8 (l NN) (l za))) (b 10 (l zd) (b 11 (l WQ) (l AGD))))) (b 18 (b 15 (b 13 (l AGb) (b 14 (l ADj) (l AGE))) (b 16 (l ALW) (b 17 (l AE1) (l zg)))) (b 21 (b 19 (l Ki) (b 20 (l zh) (l zk))) (b 23 (b 22 (l zm) (l kS)) (b 24 (l XL) (l sZ)))))) (b 37 (b 31 (b 28 (b 26 (l oE) (b 27 (l tF) (l zo))) (b 29 (l NQ) (b 30 (l zs) (l O8)))) (b 34 (b 32 (l NC) (b 33 (l zv) (l zy))) (b 35 (l KQ) (b 36 (l LO) (l OR))))) (b 43 (b 40 (b 38 (l zP) (b 39 (l zl) (l ((zR-zT)/64)))) (b 41 (l ((Ki)/2)) (b 42 (l ((LO)/2)) (l ((zk)/2))))) (b 46 (b 44 (l (zl/2)) (b 45 (l ((zP+zd)/2)) (l ((zX+zU)/2)))) (b 48 (b 47 (l (zY/2)) (l WA)) (b 49 (l ((zm+1)/2)) (l ((za+3*((0:ℤ)-(0:ℤ))+1)/2)))))))) (b 54 (b 27 (b 13 KVx (b 20 (b 16 KVy KXd) (b 23 KXe (b 25 KMo KMr)))) (b 40 (b 33 KXg (b 36 KXi (b 38 KM6 KXE))) (b 47 (b 43 KXF (b 45 KUX KXj)) (b 50 (b 48 KDS KUZ) KXm)))) (b 81 (b 67 (b 60 (b 57 (b 55 (l (q (a (a (a (a (a (a (a (a (a KEC KXn) (m 26 KAu)) KXo) KJa) KNV) KXp) KCs) KNY) KXq))) KXr) (b 58 KNe KXs)) (b 63 KXt (b 65 (b 64 KNr KNt) KNw))) (b 74 (b 70 (b 68 KNy (b 69 KNz KN1)) (b 72 (b 71 KN2 KN3) KOA)) (b 77 (b 75 KOC (b 76 KOG KOJ)) (b 79 (b 78 KXu KXv) (b 80 KOQ KOY))))) (b 95 (b 88 (b 84 (b 82 KOo (b 83 KOq KXw)) (b 86 (b 85 KXx KXy) (b 87 KXz KX0))) (b 91 (b 89 KX1 (b 90 KPC KPF)) (b 93 (b 92 KPG KX2) (b 94 KPJ KCc)))) (b 102 (b 98 (b 96 KX3 (b 97 (l (o (q (a (a KBS lX) KCs)) (q (a (a (a KC7 KBt) lX) KCs)))) KPI)) (b 100 (b 99 KFe KFv) (b 101 KX4 KX5))) (b 105 (b 103 KX6 (b 104 KYA KYC)) (b 107 (b 106 KFz KKP) (b 108 KQD KPv))))))) (d 56 (s 6 8 3 0xa34053) (d 35 (d 107 kR (s 5 12 20 0xc07149145603098081280105104284d075800a062014330020228010d581)) (d 8 (d 107 kR (d 82 (d 88 (s 5 19 24 0xbcc040ea104f6385e0113d811dc045e000bc015e6000bc040bc185e1519f033c2185e025ac8423b084760c9e1013c204f08a2f006784391d88) (d 105 (d 96 (d 90 (d 87 (s 5 11 24 0x904090741c01c0e00e1a430b0205c5b827024909082024248810022042e1c93121) (d 102 (s 5 15 20 0x3f82d8000e089820092010102010231ff81705425c34b0d80080410106c00d841b046a70201) (s 5 16 27 0xc281f50009413d822b82694353603d403d402b807a803d407a807a8161463d5523017a867a84f504a7c4a7c453603d823d821149a7c8))) (s 5 17 27 0x65a08084825a28361a0d80b6005b0012d12d8016c02cb402d8100b08b62a1a085b025b0131f498fa117700ca8cb6002ee01770887ab1f4c32a1)) (s 5 12 22 0x5413851023061052a01420b80411cb8846846812002c004228020020110a6862c1)) (s 7 11 3 0x105860a10))) (d 96 (d 90 (d 102 (s 5 14 24 0x8c080c108086826b046213580c40310068262018814600725315438862268c4a310d620400101052a8c8) (d 105 (s 5 17 27 0x30a05ea0009410f71128890fc653601ea00f50094447a803d40985003d4a3d5511809ea18f508f504912248910a6c01ee10f500f60822932248) (s 5 16 22 0x2781f50005810fe224a207211ea10b8224a513c03d5b11817a90568456840b800fe11ea02e821781f5075688))) (s 5 17 26 0x32d04042412d141b04584283602d8016c004b44b6005b00b2d00b60402c22d8a868216c138fa4c7d10ca8cb6002ee01770887ab1f4c32a1)) (s 5 12 22 0xa8720260620554036215808138b384d04d010a0580082500400401202387d06581)))) (d 48 (d 71 (d 12 (s 6 8 3 0xb9404c) (d 106 Ub (d 60 SS (s 5 15 28 0x1e820b0016f8e8a700a2405cc1ab035600ac0b2409202480448000208040190420808208c8019042b05cc087002080410d2030821)))) (d 60 (d 105 (d 106 (s 5 13 20 0xcd02f0010045780c0884cc60830400209984081041a4052021a10d4021c10c1a1) (d 107 (s 7 9 4 0x8021d1ad4) (d 96 kT (s 5 10 26 0x6004050426530d64142128421a0e80a0bc2a86a30842030143500c03048aa9941)))) (d 82 (s 7 11 3 0x105860a10) (d 96 (d 106 Q9 kT) (s 5 14 23 0x200105100811a344a20e600c10b0cd433500d453504d471c040811a004a012801200c092c73518701)))) (s 4 11 23 0x414b190934e6aa828211c6a0d402826c2689a11a32ea5c0b805010438452b48))) (d 90 (d 108 (d 60 (d 105 (d 106 (d 96 Q9 (d 81 YY (d 75 (s 5 16 22 _hx) (s 5 16 22 (MH _hx 277 0xb9 119 0x69006f))))) (d 71 (d 12 (s 6 8 3 0xb9404c) SS) (s 4 11 28 0x34c08023070340088700e834862b828231c298870a64300105a11830403c479020042229a30f1))) (d 82 (s 7 11 3 0x105860a10) (d 71 (d 12 (s 6 8 3 0xb9404c) (d 106 Ub SS)) (s 4 17 24 0x313000700057804b708b08160039441ab408b54421411a2385111088d5906ac4072108b00d2c4aee4116908b004590d30e5778)))) (s 6 13 4 0x80e814445a04e)) (s 5 20 23 0xad00303bc0040c313fe81962013fe91384102b40196350c40132c401ae4232c421ae4132c4232c42301013010e0c6810e7c132c401ae4630108)) (d 95 (d 108 (d 60 (d 105 (d 106 (d 96 Q9 (d 81 YY (d 75 (s 4 17 24 0xaf900210045ee34820d20919a023684660089756e144622af9115b8a3311198518625c18ae0cc79a23cd11f01847b9706c3e01) (s 5 15 24 0xe18009004138f820f823e2072003433900323bb828a6170c23b85c8239026f8583863f18fa11f421f4a3f307c1)))) (d 96 (d 71 (d 12 (s 6 8 3 0xb9404c) SS) (s 4 11 25 _hy)) kV)) (d 82 (s 7 11 3 0x105860a10) (d 71 (d 12 (s 6 8 3 0xb9404c) (d 106 Ub SS)) (d 96 (d 106 Q9 (s 4 11 25 _hy)) (s 4 20 27 0x3028000a7001e86061bd0d361022a00ee6208a8409caae5b8503fc1181411cb71115041150409ca01a7312e07209ca4061b3061b00d3600d36102af2302872e076061b1))))) (s 6 13 4 0x80e814445a04e)) (d 75 (s 5 17 27 0x6c02048861d82076088f80489205e1036008f803568028102e002f088f840bc123e101708820241070dc1819882b800a0202e002f18820c1b81) (d 39 (s 5 19 27 0x1da00c03320bc6313d8413d844f600bc6913302076804f698034103702196002d8113d820b6024f60832c00d80123fc247f9c27b305b030cb0016c188ff304f61) (d 97 (s 5 17 27 0x6c020488235410ec103b0447c02449104081b0047e61401014081700178447c205e091f080b844101208386e0c0cc40bc302e002f18820c1b81) (d 101 (s 5 21 25 0x15a00303bc0020604984c227fc81962009ff244e102056801962a862004cb10035c8232c410d7204cb104658823010098082032c4a18d010e7c09962006b90c60208) (d 81 (d 101 (s 5 16 29 0xe803026216210f83110208811a400f87088303a01a401c14080122001602348216013485106130e704e309400880088208612200160630e604e1) (d 101 (s 5 18 28 0xc800c18c2079000f202fb0cb24216484c8e02fb249da103200c8e0128d04ec159200c2c264708c2c16470928001a08d85423412016a41a705648030b198548) (s 5 15 28 0xa00c1084190848103c40c046d0032b0280368068a010107800d08da1034136861d043409a021d082c0c5e1840207800d18d030b01))) (s 5 18 27 0x36008122045f010ec081d8111f00488706a8441010360047d30a004050102e00178223e08178123e1482012081c370303308178302e001786208183701))))))) (d 71 (d 12 (s 6 8 3 0xb9404c) (d 106 Ub (d 108 (s 4 14 23 0x3c01035c0d402f80f601f8021004407b01c40d206880d0014405301400a400c807202800a30698051) (d 39 (s 4 12 27 0x8083032e44f03094e10204f46ae3010612a39e49e22a09c04e29c24e44223b33c32a25c05c39c6701) (d 75 (s 4 12 26 0x8083032e44f030b0204f04e36ae3010612a39e49e22a14e29c24e44223b33c32a25c05c39c6701) (s 5 17 29 0x1a003084212a8cdac88500255581a010a009a834a680d206df070a0485015be00c1805ac281c14710c39c660210e70073888d036f823be01df0e070c3be1)))))) (d 105 (d 108 (d 60 (d 106 (d 96 Q9 (d 81 YY (d 97 (s 4 14 21 _hz) (s 4 14 21 (KB _hz 214 0x97))))) (d 96 (s 4 11 25 (KB _hy 247 0x7)) kV)) (s 6 13 4 0x80e814445a04e)) (d 102 kZ (d 81 (d 75 (s 5 16 26 0x700509862f4204c12c29050201c0402022433f50054124c38044804224c13f427e823f441bc008811da20981100224c77e861bc1) (s 4 18 29 0x2c00301d046da2115cdb4b20db457c20115dc532302c017c202990e1cee16d842f815320ef844be1121ce2bb50a1ce443308a63114c80c0c1054494c87bb5190cc1)) (s 4 13 28 0xc029708686e62170bb4068e1911908181da8eae4408484fc7da4ed10685d45d427523188aa45c10211f9fa8cc61)))) (d 82 (s 7 11 3 0x105860a10) (d 108 (d 96 (d 106 Q9 (d 60 (s 4 11 25 (KB _hy 247 0x7)) (s 6 13 4 0x80e814445a04e))) (s 5 24 27 0xe5b8020605000014e0003d0600c36d01a6c100454001dcc00396e1011504013950007f81030283022a04022a04013940034e6105c0e201394400c36300c36001a6c001a6c10055e206050705c0e600c361)) (d 102 kZ (s 4 15 28 0xa004d2087b1041356a41ec54a00418034034840a02fc45e5c4c841e09a43bf097e117915e425e487e088b90f6107a4d21ef231f81)))))))))))) ⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR1 r5,⟨OR1 r6,OR1 r7⟩⟩,⟨⟨OR1 r8,OR1 r8⟩,⟨OR1 r9,OR1 NG⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 NZ,⟨OR1 Pc,OR1 Nu⟩⟩,⟨OR1 OP,⟨OR1 LQ,OR1 Oc⟩⟩⟩,⟨⟨OR1 Oo,⟨OR1 Pr,OR1 PN⟩⟩,⟨⟨OR1 PN,OR1 PT⟩,⟨OR1 Tw,OR1 Rk⟩⟩⟩⟩,⟨⟨⟨OR1 RC,⟨OR1 PZ,OR1 Rb⟩⟩,⟨⟨OR1 Rb,OR1 TM⟩,⟨OR1 TM,OR1 St⟩⟩⟩,⟨⟨OR1 St,⟨OR1 Sx,OR1 Sx⟩⟩,⟨⟨OR1 lS,OR1 r66⟩,⟨OR1 iW,OR1 r83⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 no,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR1 gd,OR1 cy⟩⟩,⟨⟨OR1 BEs,OR1 BEs⟩,⟨OR1 pd,OR1 Ba6⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by unfold K6 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),⟨(by unfold K6 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR1 BPp⟩⟩,⟨⟨OR1 BPp,OR1 CUQ⟩,⟨OR0,(by unfold K6 at BQr;clear * - BQr;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩,⟨⟨OR1 AzJ,⟨OR1 d75,OR1 l75⟩⟩,⟨⟨OR1 Zt,OR0⟩,⟨OR1 ABf,OR1 A2d⟩⟩⟩⟩,⟨⟨⟨OR1 BXF,⟨OR1 CBE,OR1 Aw1⟩⟩,⟨⟨OR1 dji,OR1 BJw⟩,⟨OR0,OR1 Atc⟩⟩⟩,⟨⟨OR1 nz3,⟨OR1 CM9,OR1 Br9⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let XL:ℤ:=(max (za+3*0) (kS))
  let sZ:ℤ:=(max (-LO-zR) (-Ki-zT))
  let AC3:ℤ:=(if 0<zg then 1 else 0)
  let XQ:ℤ:=(if 0<Ki then 1 else 0)
  let tF:ℤ:=(max (0) (NC-WQ-za-1+0))
  let ALW:ℤ:=((1+tF)/2)
  let AE1:ℤ:=((zR-zT)/8)
  let AGD:ℤ:=((zX)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((Ki)/2)
  let AGE:ℤ:=((za)/2)
  exact Gap74.uci (b 25 (b 12 (b 6 (b 3 (b 1 (l zF) (b 2 (l zQ) (l zR))) (b 4 (l zT) (b 5 (l zU) (l zX)))) (b 9 (b 7 (l zY) (b 8 (l NN) (l za))) (b 10 (l zd) (b 11 (l WQ) (l AGD))))) (b 18 (b 15 (b 13 (l AGb) (b 14 (l ADj) (l AGE))) (b 16 (l ALW) (b 17 (l AE1) (l zg)))) (b 21 (b 19 (l Ki) (b 20 (l zh) (l zk))) (b 23 (b 22 (l zm) (l kS)) (b 24 (l XL) (l sZ)))))) (b 38 (b 31 (b 28 (b 26 (l AC3) (b 27 (l XQ) (l tF))) (b 29 (l zo) (b 30 (l NQ) (l zs)))) (b 34 (b 32 (l O8) (b 33 (l NC) (l zv))) (b 36 (b 35 (l zy) (l KQ)) (b 37 (l LO) (l OR))))) (b 44 (b 41 (b 39 (l zP) (b 40 (l zl) (l ((zR-zT)/64)))) (b 42 (l ((Ki)/2)) (b 43 (l ((LO)/2)) (l ((zk)/2))))) (b 47 (b 45 (l (zl/2)) (b 46 (l ((zP+zd)/2)) (l ((zX+zU)/2)))) (b 49 (b 48 (l (zY/2)) (l WA)) (b 50 (l ((zm+1)/2)) (l ((za+3*((1:ℤ)-(0:ℤ))+1)/2)))))))) (b 49 (b 24 (b 12 (b 6 KWR (b 9 KQS (b 10 KJh KYD))) (b 18 (b 15 (b 13 KQX KQZ) KQc) (b 21 (b 19 KMg KYE) (b 22 KMj KQf)))) (b 36 (b 30 (b 27 (b 25 KQg KQi) KYF) (b 33 (b 31 KFk KQp) KQs)) (b 42 (b 39 KYG (b 40 KQw KQ1)) (b 45 KQ4 KQ8)))) (b 73 (b 61 (b 55 (b 52 KYH (b 53 KXk (b 54 (l (q (a (a (a (a (a (a (a (a (a KEC KXn) (m 26 KAf)) KXo) KCZ) (m (-14) KA9)) (m (-13) KAd)) KCs) KRC) KXq))) KLz))) (b 58 KWa KWb)) (b 67 KYJ (b 70 (b 68 KRY (b 69 KRa KYK)) (b 71 KYL (b 72 KRe KRh))))) (b 85 (b 79 (b 76 (b 74 KYM (b 75 KYN KYO)) (b 77 KYP (b 78 KYQ KRz))) (b 82 (b 80 KPG (b 81 KYR KPJ)) (b 83 KAJ (b 84 KYS KYT)))) (b 91 (b 88 (b 86 KYU (b 87 KWf KWg)) (b 89 KWi (b 90 KYV KFe))) (b 94 (b 92 KC3 (b 93 KR2 KFv)) (b 96 (b 95 KYW KYY) (b 97 KYZ KSL))))))) (d 55 (s 6 8 3 0xa24053) (d 58 (s 6 8 3 0xad4249) (d 77 (d 64 (d 89 (s 6 10 3 0x588bd10) (d 67 (s 5 11 16 0x106184630c4812308c4201082348508a1482924c7a40) (s 4 10 17 0x430c4360d209188c8404211b4c4144514852933d20))) (d 67 (d 89 (s 5 11 15 0x20c3086b812308c4201082321848a11429052ca40) (s 5 11 16 0x10618433064812308c4201082320c48a11429052ca40)) (s 5 11 15 0x20c36c0918462100841190610c20a11429052ca40))) (d 76 (d 64 (d 89 (s 6 10 3 0x588bd10) (d 67 (d 83 (d 84 (s 5 18 20 0x350019c20520896640520455a428000a00808e0a128a0b50509532800808410210840c1103082c4184a3c0840) (d 84 (s 5 18 21 0xcc0079080e42276900e4009a00596104d08d200348203082856282ec142b4cd202097104441111081dc18563c25c0) (s 5 19 21 0x2dc00f984201092df208040083005558410613978072f103620bdf450b1417bea6e5e086fe21068130d8411307df478dfc0))) (s 5 16 21 0x380164554653d8026648dc08dc81482ad8a12c156d220c08dc020c13d833d802e012e010f82ad8f3d80)) (d 83 (d 88 (s 5 17 22 0xf4008c13bf198b81c0085c4217109df81e9c0f4e8380162e283d82c5d37a710fa84d98462e1317101a87171e3ea0) (s 4 16 22 0x3d0046531703bf42e2217113bf07a707a783802c5ca0f6162ed70057a721f513662317131720351c5cf1f50)) (s 4 15 22 0xe00b254a2a7b0070a46e08dd0290ab65096156da521083046e020c27b0cf6017012e021f0ab679ec0)))) (d 67 (d 83 (d 86 (s 5 16 21 0x380042141267982334219a1412083a083a83cc2bfca0ee15fe8bfca83a1334025013ea2334133542500) (d 85 (d 89 (s 6 9 3 0x10e552a) (d 84 (s 5 17 20 _hA) (d 84 (s 5 17 21 0x24421ce10be107380430004108860ae68173482f8126220e582154126242622ae684c58413b089d843764c580) (s 5 16 20 0x30017c231c21b8206a131c6dbc0dbc83702c38820c114c161c8c38adbc26384222153e10fb26380)))) (s 7 8 2 0x80d5))) (d 89 (s 5 18 20 0x268024a51401478054af012bc812309ccca0ad84e668c33292bc11b88067a00418857401b8846e21027c867a0) (s 5 17 20 0x4d009294a00a780595e04af209185ccca15b0b99a399952bc10f1019e8020c4574037109b88413e467a0))) (d 86 (d 83 (d 11 (d 84 (s 5 19 26 0x11200a06218b0a2c80462c20590162840c508059000b20102c861640e2f250972145e482c80e2f249c9e0628407278009c0050c10a18404e0409ca050c0) (d 84 (s 4 22 29 0xea4008f00817d753f7b0417d702fae085f5c012cc061eb4087ad009660025980412cc312cc00a65827b4a14678c410bb04f694425980ded28119e3087d98319e3061eb4123f9148fe4123f924678cb) (s 4 22 27 0x33600469083301569668433010330108660201d0106778809de200e80803a02041d0131d0100da7982f6490263063a0214bd9220e738cbd9219de2048f66523d984c2671114a5cbd92b))) (s 4 15 29 0x1d58eec6c086c00bc1b8217040bc0178105e62f01571126555c821c51ca17835982ab995700f30b8203ccd2582e6834c8b9841c41730)) (s 5 16 21 0x30017c8c7026385dbc0dbc83702c38820c114c161c8c3846e05dbc153e06383638053e153e10fb26380)) (d 84 (s 5 17 20 (KB _hA 119 0x1c51061dc72d2300020839518888ff5a48271bd92acf)) (d 84 (d 83 (s 5 17 21 0x24421ce289d847380430210c15cd02e6905f024c441cb042a824c484c422f816e684c58413b089d843764c580) (d 11 (s 4 17 24 0x1f8033206784247539381c9e03e856d85083204404bb11144108310770c20c272721239891c0678233c100899650c20d42470) (s 4 14 18 0x3c070b389603080eea0820845015422a0947c203047c4f3120b8e2138a1640))) (s 5 16 20 0x30017c231c5222131c6dbc0dbc83702c38820c114c161c8c3846e05dbc26384222153e10fb26380)))))) (d 67 (d 64 (d 89 (s 6 10 3 0x588bd10) (d 48 (d 11 (s 4 12 23 0x2033560702c2200680688342b053440411c23c23c03c33463492e12e00a010274434b) (s 4 10 24 0x42d6240340d21a2f15a4084e2789e0784e1699a65c2e470082b12e152170)) (d 11 (d 97 (d 94 (s 4 19 22 _hB) (s 4 19 25 (O5 _hB 57 0 0x1d000540000000000c0f31000050158e077001a6383d8101a0a0722c0a6400e41001140151c06b20334500a940301018c20094b))) (d 47 ka (d 94 (d 71 (s 4 18 22 _hC) (d 73 (s 6 10 6 0x13c4141a2113510) (s 4 13 25 0x10022e0010c46c15042101027013820708e04088a854e118041825425c02e097069c64e6070d5089cb))) (d 71 (s 4 15 27 0x19000038860b02001ac018116b02d682e440ca080a040238088c811922322280489311260600180808005010124480c448089b) (d 73 (s 6 10 6 0x13c4141a2113510) (s 4 19 29 0x47000004020a4ac0770017800292415c002b81011e108f02047103b8282b84011020ee0828a0051420a2860ae1815c0005a100b46052401491020c0010c00140c3b8202b8b)))))) (d 47 ka (d 83 (s 4 16 27 0x50234c31d552ee01d500940177134c06480648839c2ea85324410c175425b405b425b4332463246309032441a611201ea84324a1920) (s 4 11 24 _hD)))))) (d 97 (d 11 (d 89 (d 83 (s 5 22 21 0x2600000020000198400620001d4500cb04044800065880dc800372140980200ea081760a0088040bb0807ac100dc8700cb080196200cb04032d5) (s 4 21 25 _hE)) (d 83 (s 5 23 21 0x5e0000001a0000c61006b400061450118820376000231102558004ab0a05e0080614102d60a00840205ac2016b0202558a008c44018504030a0802b13) (s 4 21 25 (MH _hE 237 0x7a7 151 0x3e1)))) (s 4 19 23 0x1240040101801290228608e0011c281242019840422800e08084802102043080101810c6015200549005b000706010c005484066400a90)) (d 48 (d 11 (s 4 16 24 0xc003010b0162010003400346030101a201c501a4002100e204e204e004e106a101a601a30175017101700050008701ab) (s 4 14 26 0x80c4e9450e3808e20ccb38041c1210924249012416a050c2080d0c3028881040840a1029084321810211f20810)) (d 47 (s 5 16 23 0xd803122b1522122020802086036110420bca014102e005e10ec00ec005e10ec0076008c420900ae00503030005ee) (d 11 (d 88 (d 83 (s 5 10 21 0x1a21874470560385a0d0348688c840421389e0789e153ce508c90) (d 94 Uc (s 4 12 27 0xc022e01a97a21711a0ea0ea60311987524410913f2ed0ed2ed13f17567546334c22e10223f475a630))) (d 87 (d 94 (s 4 18 22 (KB _hC 270 0xa096981023000103587)) (s 4 15 26 0x200101260a0a0b0004906800d0c040408405c40082070826004c2098207042e305c000c2018c0480123024204080e205cb)) MN)) (d 83 (s 4 14 26 0xc00c409108458008444003400d06030468b10040810e0884021088410e046861a183b00d100e30e0c3400d281a0) (s 4 11 24 _hD))))))) (d 97 (d 11 (d 64 (d 89 (s 6 10 3 0x588bd10) (d 94 (s 4 19 22 (MH _hB 314 0x80003 107 0x1)) (s 4 19 25 (O5 _hB 57 0 0x1d001aa001ac00000c0f31000050158e077001a6383d8101a0a0722c0a6400e41036140151c06b20334500a940301018c20094b)))) (d 86 (s 4 15 23 0x1900402c018403860d401aa819201c405940c20031017005840c10213030002c405800c501820304063818b) (d 83 (s 5 21 21 0x13d80000240003fa00348401a41012800034880e8c007465027b100650819894013210331403311014dc800621003118034880348201a55) (s 4 21 22 0x36f00000180005f400a7c80638a06de0036f281b78803704128c800830802984061d00c5440527400c70c06380029f1014f8801f4c0c71c031c0)))) (s 4 23 25 0x705000001a00005d0c0473681c14003828a07050805d04015444006e820551200aa20815d0200f68605740c00230008181025ba00562840023080046402a8860011800ac55012dd0)) (d 84 (s 4 14 18 0xa00c1d104d80a205881d00d0034602841ab0404022038c0e81a040ae01140ee) (d 48 (d 11 (s 4 14 25 0x2803042c16204003400d180a106b402103882820a002810d841a20d0c1a305d417105c005002080e303400db) (s 4 17 28 0x9000002c8076404fb01d802b4015ac0481033e808c41ea40f5207a803d443d4205c206198170c0ba401700170817440ba402f107a980b8005d40170)) (d 47 (d 41 (s 5 18 23 0x3880005488acee2b38090a0242980e211a0343c01423009b4127b009ec026d049ec013d8108c00d30d60b0090847721423049b4e) (d 84 (d 88 (s 4 15 28 0xd000158931240e304aa98815702ae6034276347c0c6804c028d011a0260146804682340094504a24a0c05280a101447586340a60e) (s 4 15 28 0xd000159d31182554c40ab8157301a13b1a3e06340260146808d01300a34023411a004a1c0e104a24a0c05280a101447586340a60e)) (s 4 15 23 0x1400c0f1014503ea0780340068602820d3402101c30388048c44081f1048601401620051048204100e682c0))) (d 11 (d 88 (d 89 (d 84 (d 83 kb (d 94 Uc YZ)) (s 4 12 27 _hF)) (d 84 (d 83 kb (d 94 Uc YZ)) (s 4 12 27 (KB _hF 100 0x2c000000000007)))) (d 84 (d 83 (s 4 20 28 0x9200000607037430055002a8104680015410374010500105060248108b8d019810b2820cdc00cdc20cdc10b2810e90204a01005510e903045c5045c1045c40b283074800748b) (d 94 Uc YZ)) (s 4 14 28 0xa02006301480c201803400d180a106a02e400840e207801e207840e10b880c101442e303400a4034412102080e40ba80a0))) (d 84 (d 83 (s 4 22 29 0x2ea00003f7000f8ca0361400b7a2016f48d0700341c180ba8116493433e01530208a6040298108a6041530204c15c4036144c15c3083a4c60ae1083a4420e90072a443e1c153020c60ae0182ba830570) (d 41 (s 4 16 26 0x9c000215203608b5207020760271135d06912df222e022e222e12df0067022c2019322c00661066408b608d12df31160116a08b0) (s 4 17 27 0x44000160a63a61b62ab4015a0c0441338688c05ea04b14058a12c505ea000ed04fe10010d7ac613330c9084cc426642f017a8193f809fd427f0))) (s 4 19 25 0x49000015800fb28481b22e8045d0c04904454587c8107a8235a002c61858c31ad08d0e04481b0eac20d686240c019e98d6810b1841ad0435a412060)))))))))))) ⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR1 r5⟩⟩,⟨OR1 r6,⟨OR1 r7,OR1 r7⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 r8,⟨OR1 r8,OR1 r9⟩⟩,⟨OR1 NG,⟨OR1 NZ,OR1 Pc⟩⟩⟩,⟨⟨OR1 Nu,⟨OR1 OP,OR1 LQ⟩⟩,⟨OR1 Oc,⟨OR1 Oo,OR1 Pr⟩⟩⟩⟩,⟨⟨⟨OR1 PN,⟨OR1 PT,OR1 My⟩⟩,⟨OR1 My,⟨OR1 Tw,OR1 Rk⟩⟩⟩,⟨⟨OR1 RC,⟨OR1 PZ,OR1 Rb⟩⟩,⟨⟨OR1 TM,OR1 TM⟩,⟨OR1 St,OR1 Sx⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 lS,⟨OR1 r66,OR1 iW⟩⟩,⟨OR1 r83,⟨OR1 no,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR1 gd,⟨OR1 cy,OR1 BEs⟩⟩,⟨OR1 BEs,⟨OR1 ACr,OR1 Ba6⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by unfold K6 at Br3;clear * - Br3;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),⟨OR1 CUQ,OR0⟩⟩,⟨(by unfold K6 at AdB;clear * - AdB;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),⟨OR1 AzJ,OR1 d75⟩⟩⟩,⟨⟨OR1 Zt,⟨OR0,OR1 ABf⟩⟩,⟨OR1 A2d,⟨OR1 CBE,OR1 Ajo⟩⟩⟩⟩,⟨⟨⟨OR1 AIn,⟨OR1 AIn,OR1 AIn⟩⟩,⟨OR1 AIn,⟨(by unfold K6 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR1 dji⟩⟩⟩,⟨⟨OR1 oji,⟨OR1 BLh,OR1 BJw⟩⟩,⟨⟨OR1 nz3,OR1 CM9⟩,⟨OR1 Br9,OR0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let XL:ℤ:=(max (za+3*0) (kS))
  let sZ:ℤ:=(max (-LO-zR) (-Ki-zT))
  let XQ:ℤ:=(if 0<Ki then 1 else 0)
  let tF:ℤ:=(max (0) (NC-WQ-za-1+0))
  let ALW:ℤ:=((1+tF)/2)
  let AGD:ℤ:=((zX)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((Ki)/2)
  let AGE:ℤ:=((za)/2)
  exact Gap74.uci (b 24 (b 12 (b 6 (b 3 (b 1 (l zF) (b 2 (l zQ) (l zR))) (b 4 (l zT) (b 5 (l zU) (l zX)))) (b 9 (b 7 (l zY) (b 8 (l NN) (l za))) (b 10 (l zd) (b 11 (l WQ) (l AGD))))) (b 18 (b 15 (b 13 (l AGb) (b 14 (l ADj) (l AGE))) (b 16 (l ALW) (b 17 (l zg) (l Ki)))) (b 21 (b 19 (l zh) (b 20 (l zk) (l zm))) (b 22 (l kS) (b 23 (l XL) (l sZ)))))) (b 36 (b 30 (b 27 (b 25 (l XQ) (b 26 (l tF) (l zo))) (b 28 (l NQ) (b 29 (l zs) (l O8)))) (b 33 (b 31 (l NC) (b 32 (l zv) (l zy))) (b 34 (l KQ) (b 35 (l LO) (l OR))))) (b 42 (b 39 (b 37 (l zP) (b 38 (l zl) (l ((zR-zT)/64)))) (b 40 (l ((Ki)/2)) (b 41 (l ((LO)/2)) (l ((zk)/2))))) (b 45 (b 43 (l (zl/2)) (b 44 (l ((zP+zd)/2)) (l ((zX+zU)/2)))) (b 47 (b 46 (l (zY/2)) (l WA)) (b 48 (l ((zm+1)/2)) (l ((za+3*((1:ℤ)-(0:ℤ))+1)/2)))))))) (b 44 (b 22 (b 11 (b 5 KYa (b 8 (b 6 KSY (b 7 KSZ KSa)) (b 9 KSb KYb))) (b 16 (b 13 (b 12 KSe KSg) (b 14 KMh KWr)) (b 19 KYc (b 20 KSn KWs)))) (b 33 (b 27 (b 24 KWt KYd) (b 30 KYe KWv)) (b 38 KYf (b 41 (b 39 KDQ KTC) (b 42 KTD (b 43 KXk (l (q (a (a (a (a (a (a (a (a (a KEC (m (-11) KBo)) (m 26 KBQ)) KXo) KAc) KTF) (m (-13) KAQ)) KCs) KTG) KXq))))))))) (b 66 (b 55 (b 49 (b 46 KTH (b 47 KTI KWz)) KYh) (b 60 (b 57 (b 56 KYi KTa) (b 58 KPI (b 59 KTe KTj))) (b 63 (b 61 KYk (b 62 KYm KYn)) (b 64 KDS (b 65 KYo KTo))))) (b 77 (b 71 (b 68 (b 67 KW1 KYp) (b 69 KYq (b 70 KTs KJb))) (b 74 (b 72 KTr (b 73 KW5 KW7)) (b 75 KYr (b 76 KYs KMg)))) (b 82 (b 79 (b 78 KFe KHr) (b 80 KFv (b 81 KYt KYu))) (b 85 (b 83 KYv (b 84 KSF KI7)) (b 86 KFz (b 87 KT8 (l (o (q (a (a KF4 KEb) KAF)) (q (a (a KF5 KAb) KAB))))))))))) (d 45 (s 5 7 3 0x17902d) (d 28 (d 85 (d 83 (s 5 11 14 0xe08458686a8808211ce711a1841082584b8960) (d 74 (d 75 (s 7 8 2 0x80ca) kc) (s 5 10 14 0x30c43188911a901084673120320d214c520))) (d 60 (s 6 10 3 0x2181c10b) (d 83 (s 4 11 16 0x382116130790e66a8808211d8d0c208412c2598e5160) (d 74 (d 75 (s 7 8 2 0x80ca) kc) (s 4 12 16 0x3410211662a30d90d314a5010a11ac9632a358158634a580))))) (d 5 (d 63 (s 4 11 20 0x75ae85f334c084708e11f5d09a04984b19624c098010204713424b0) (d 73 (s 4 13 22 _hG) (d 72 (d 60 (s 6 9 3 0x42cb521) (d 85 (d 75 (d 59 (d 74 (s 7 8 2 0x80ca) (d 57 (s 6 7 2 0x28f9) (d 87 (s 4 13 17 0xcd1cc9020088d5d19a6268659a221333e6501075d30d086b01081a0) (d 66 (s 4 14 20 0x1f4757205892121788ba60b81211170c2e23f082e91185ea7d5d15a43f98ba02ea55a5) (s 4 10 23 0x1511d5d5418c07408060d42b88c9084e71d344309600890040487d1160))))) (s 4 13 24 (KB _hG 124 0x209405f905420021e05cea92378d9bacd8000143600021))) (d 66 (s 4 11 22 0x1c4ba142c601d0b02186d08c39a108271dc2684d04b0560ad05a20df422c0) (s 4 9 23 0x39ca2c13b18180406114da46740844eee4d268960126032748b0))) (d 75 (d 59 (d 57 (s 6 7 2 0x28f9) (d 74 (s 7 8 2 0x80ca) (d 87 (s 4 14 17 0x19a1cc88100221abae664722019704413330103ae8c3410d1b3250410340) (d 66 (s 4 15 20 0x1f43ab88161242217845d182e024211706ecc659054f20b922305ea62b4b2e805d0f572ab45) (s 4 10 23 0xe118c21314c6280c0281435c4409c8a9084aca9d43300c120465a9140))))) (s 4 13 24 (KB _hG 124 0x209405f905420021e05cea92378d9bacd8000143600021))) (d 66 (s 4 11 22 0x1c4ba126c601d0b02346d08c39a108273342682582b05682d1062e17422c0) (s 4 12 23 0x5471e13a11261b03a01b04623410214822372c10612ac984982363460463545984360))))) (s 7 8 2 0x80c8)))) (d 39 (d 75 (d 63 (s 4 17 21 0x5900729bffc6990a9805206322b703bc2b4815a412d20169002060b482532184fa827d013e8863c5690b4c85) (d 66 (d 74 (s 7 8 2 0x80ca) (s 4 17 21 0xa01ebad7d413088d5021229122982e042457188086bc483628a5245282294598095f534c2512284836b5f55)) (s 4 12 26 0xe1861c650e21600e01605440515922a9081381b82b80b81f04c663902c33903911b1385c642c0))) (d 74 (d 86 (d 63 (s 4 17 22 0x3401403a901d080f980680068b002100708038401f4034001a18026004b10258804c0026000100081007100d0804b0) (d 73 (d 66 ke (d 71 (s 7 8 2 0x81c7) (d 85 (d 52 kf kg) (s 6 8 4 0x8b417b4b)))) (d 72 (d 60 (s 6 9 3 0x42cb521) (d 85 (d 66 kh (d 52 ki kj)) (d 66 (s 4 12 26 0xa093a12061803a13063421890411c16826806813436806872c00d03901a02002011016c56842c0) (d 52 kk (d 71 ko kp))))) (s 7 8 2 0x80c8)))) (d 63 (s 4 19 23 0x17900c01380028101564029e80558805260148205e6803e083141062840c50018a0002900c506066c00cdb00f9401f2003e4c18a2819b5) (d 47 (d 8 (s 6 8 3 0xa54048) (d 52 (s 4 24 29 0x8138030009a4019f8700a5250003840000730204e00001c0011f18002de10141210382c20382c00382c104c3e10111820223020111830078d20044600088c00078d00078d10013710141210088c00088c2022304004460) (d 73 (d 32 (s 6 7 2 0x3460) (d 83 (d 66 kq ks) k6)) (d 85 (d 32 (s 4 19 29 0x5208202c0409b855b218f8631fe8609b840402001013ff84010242ee0a904158484b09016120fe2c05748078309e0c11e0c60f0603c1807c300f8651e0c03c189e0c207830) (d 83 (d 66 kq ks) k6)) (s 4 14 29 0x354516844e3441c5a12c101615e085890884ee1d20b480d2068c1690b4826910f2156c0d2044011011c869813480d22d2115b0))))) (s 4 14 26 0xf028130051017304e027103d831300c4151118846011845b10c484e20c4c25002840a10940251030415513900a0)))) (s 7 8 2 0x80ca))) (d 66 (d 86 (d 63 k7 (d 83 (d 75 (d 60 k8 k9) (d 73 ke (d 85 kh (d 60 (s 6 10 3 0x2181c10b) (d 38 (d 52 (s 4 11 24 0x752b8dd404360c80420940100e81d0081740740a1e80d0e6c4d9882280213421b0) (s 4 14 22 0x40001250e813152f4d3110e68e680f85b21364112236408906c8f62065987341cc07336c95965)) (d 52 (s 4 14 24 0xee0810672907734d81ca439d93605d204417706b80130ab85ae02b872f04bc11c007002f0bb85ae10bc0) (d 71 (s 4 14 24 0x7708086394c86426c0e540e189b02ea02213b855c009895c5b4015c717845e10e003801789dc557105e0) (d 47 (d 8 (s 6 8 3 0xa54048) (s 4 15 25 0x79010f9697045e1072708027908b9390c106825b0606012828186990a641264613204c8c050d34126404c8a6420990)) (s 4 12 25 0xd092634c42802683422852830411c16801826832811806822842c00b03701631018456842c0))))))))) (s 4 15 19 0x1a0080f980510276016006801a90102004803900770340069c05880b300e601d00d200b0))) (s 4 19 23 0x15a00c0ef00206113fe41cfa4658809ff81384205680658c8620132c4035c80cb108d72132c426588cc0401808d0c684658806b9218085)) (d 86 (d 63 k7 (d 75 (d 60 k8 k9) (d 85 (d 52 (d 73 kf (d 60 (s 4 16 25 0xd00001c700a10181018600c00180008001820174034100c001a60101002100e7078303400347016000220180018903440160) ki)) (d 73 kg (d 60 (s 4 15 25 (KB iZ 31 0x800080044000000400000000a07d40e080b8018e03d807901d7070a0f0008b80a201240104047)) kj))) (d 60 (s 6 10 3 0x2181c10b) (d 52 kk (d 71 ko kp)))))) (d 38 (d 32 (s 4 11 26 0x1d61707405dda1177402104a0080d00e8040e803a050301680d0f244d988228021342490) (s 4 17 27 0x4c00c1e00012132411462417e0648005fb9390409800bf915b0b1000d2c079e031001a584f3c03100620005f882b40752217e6b1000d2c87525)) (d 8 (d 47 (s 6 8 3 0xa54048) (d 80 (d 74 (s 4 16 26 0x980300210143002106e7009100990260009900810381070005e20701038105c204a205c0010101010128038102e002e204a40120) (s 4 14 26 0x8014875089c5a116940e302009290604a8197013829704a814a8a5424a802232d146001484a8125409529510b40)) (d 52 (s 4 12 27 0xc052e01aa1713d01a00f90303d01947530913f1ed0732ed13f1752ea27546342e02202413f5ea4630) (s 4 13 29 0x10050e10c201c249116c81009206448018304a833c05514f04a830029c140000c2060130210c4c04211809516708840)))) (d 52 (s 4 13 26 0x200c60c38018280807004e318041825419e0170a7825414e14e093888401a892081c4541270138a708ab0) (d 32 (d 73 (s 6 7 2 0x3460) (d 85 (s 4 15 27 0xb62c06b0b1708027908d8b920106825b0664016629902b6028002642990499105e000d113600340068041426404c8a6421550) (d 71 (s 3 13 25 _hH) (s 3 13 25 (MH _hH 321 0xb 60 0x1f))))) (s 4 16 29 0xd003084200214a6023491490002a034014904d481a41b7c185005be28501b7c00b3077c281c28e230e7327500e700e73b7c13be03be281c41df0))))))))))) ⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR1 r5,OR1 r6⟩⟩⟩,⟨⟨OR1 r7,⟨OR1 r8,OR1 r9⟩⟩,⟨OR1 NG,⟨OR1 NZ,OR1 Pc⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Nu,OR1 OP⟩,⟨OR1 LQ,⟨OR1 Oc,OR1 Oo⟩⟩⟩,⟨⟨OR1 Pr,⟨OR1 PN,OR1 PT⟩⟩,⟨OR1 My,⟨OR1 Tw,OR1 Rk⟩⟩⟩⟩,⟨⟨⟨OR1 RC,OR1 PZ⟩,⟨OR1 Rb,⟨OR1 TM,OR1 TM⟩⟩⟩,⟨⟨OR1 St,⟨OR1 Sx,OR1 r66⟩⟩,⟨OR1 iW,⟨OR1 r83,OR1 no⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR1 gd,⟨OR1 cy,OR1 BEs⟩⟩⟩⟩,⟨⟨⟨OR1 BEs,OR1 pd⟩,⟨OR1 ACr,⟨OR1 Ba6,(by unfold K6 at AVc;clear * - AVc;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩,⟨⟨(by unfold K6 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),⟨OR1 CUQ,OR0⟩⟩,⟨(by unfold K6 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),⟨OR1 C2f,OR1 d75⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 l75,OR1 Zt⟩,⟨OR0,⟨OR1 ABf,OR1 A2d⟩⟩⟩,⟨⟨OR1 Aw1,⟨OR1 AIn,OR1 AIn⟩⟩,⟨OR1 AIn,⟨OR1 AIn,OR0⟩⟩⟩⟩,⟨⟨⟨OR1 dji,OR1 oji⟩,⟨OR1 BJw,⟨OR1 nz3,OR1 CM9⟩⟩⟩,⟨⟨OR1 Br9,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let XL:ℤ:=(max (za+3*1) (kS))
  let sZ:ℤ:=(max (-LO-zR) (-Ki-zT))
  let XQ:ℤ:=(if 0<Ki then 1 else 0)
  let tF:ℤ:=(max (0) (NC-WQ-za-1+1))
  let ALW:ℤ:=((1+tF)/2)
  let AE1:ℤ:=((zR-zT)/8)
  let AGD:ℤ:=((zX)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((Ki)/2)
  let AGE:ℤ:=((za)/2)
  exact Gap74.uci (b 25 (b 12 (b 6 (b 3 (b 1 (l zF) (b 2 (l zQ) (l zR))) (b 4 (l zT) (b 5 (l zU) (l zX)))) (b 9 (b 7 (l zY) (b 8 (l NN) (l za))) (b 10 (l zd) (b 11 (l WQ) (l AGD))))) (b 18 (b 15 (b 13 (l AGb) (b 14 (l ADj) (l AGE))) (b 16 (l ALW) (b 17 (l AE1) (l zg)))) (b 21 (b 19 (l Ki) (b 20 (l zh) (l zk))) (b 23 (b 22 (l zm) (l kS)) (b 24 (l XL) (l sZ)))))) (b 37 (b 31 (b 28 (b 26 (l XQ) (b 27 (l tF) (l zo))) (b 29 (l NQ) (b 30 (l zs) (l O8)))) (b 34 (b 32 (l NC) (b 33 (l zv) (l zy))) (b 35 (l KQ) (b 36 (l LO) (l OR))))) (b 43 (b 40 (b 38 (l zP) (b 39 (l zl) (l ((zR-zT)/64)))) (b 41 (l ((Ki)/2)) (b 42 (l ((LO)/2)) (l ((zk)/2))))) (b 46 (b 44 (l (zl/2)) (b 45 (l ((zP+zd)/2)) (l ((zX+zU)/2)))) (b 48 (b 47 (l (zY/2)) (l WA)) (b 49 (l ((zm+1)/2)) (l ((za+3*((1:ℤ)-(1:ℤ))+1)/2)))))))) (b 50 KYy (b 75 (b 62 (b 56 (b 53 (b 51 KNM KNQ) (b 54 KXk (b 55 (l (q (a (a (a (a (a (a (a (a (a KYz KXn) (m 26 KAu)) KXo) KJa) KNV) KXp) KCs) KNY) KXq))) KLz))) (b 59 KXK KXL)) (b 68 KY1 (b 71 (b 69 KOG (b 70 KOJ KXu)) (b 73 (b 72 KXv KOQ) (b 74 KOS KOk))))) (b 88 (b 81 (b 78 (b 76 KVh (b 77 KXy KXz)) (b 79 KY2 (b 80 KX1 KPC))) (b 84 (b 82 KVi (b 83 KPG KX2)) (b 86 (b 85 KU0 KCc) (b 87 KXa KXO)))) (b 94 (b 91 (b 89 KWg (b 90 KWi KMg)) (b 92 KFv (b 93 KX4 KY3))) (b 97 (b 95 KY4 (b 96 KY5 KY6)) (b 99 (b 98 KY8 KFx) (b 100 KFz KPv))))))) (d 79 (s 5 12 16 0x10f80619108118b1891411414800604e00c320020118e481) (d 57 (s 6 8 3 0xab424a) (d 56 (s 6 8 3 0xa44052) (d 78 (d 47 (d 98 (d 87 (d 81 (s 4 13 22 0x16421402ebe655343950ca84d0268c9ae2a8995268334432ca0432a0811470a39ccbc8e1) (s 5 16 22 0x858106402c878a854541cbc0cbc08a808a86454e20869dc18a8309aa2e80cbc02e8167e022a5048017d067e1)) (d 99 (s 5 15 20 0xcc80f3041400ba306464d1819032a0656e2a859921345134199299511b6136c44d009a91b61) (d 75 (d 86 PR (s 7 8 2 0x80d6)) (s 5 16 21 0xcc8079810500174306450ca40640654065423334154166442685134b654236c136c226802683cc8e36c1)))) (d 68 (d 87 (s 4 12 21 0x3a38463a068068934d0411c43051801ca6812104414422102100101011ce441) (d 86 (d 75 PR (d 81 kC (s 5 12 24 _hI))) (s 7 8 2 0x80d6))) (d 81 (d 75 (d 89 (s 5 12 25 (MH _hI 246 0x1018b1fa38001b 49 0x93ba13a1800000000005f45ec0af09c0331)) (d 87 (s 5 12 24 0x4085413851c0540d00d003803861c068d0867c1383224d06d012407a17a22402412107a1) (d 86 PR (s 7 8 2 0x80d6)))) kC) (d 75 (s 5 12 26 (O5 _hI 24 0 0x774274300000000000ba02d86aa06616616613810505e02107a1)) (s 5 12 24 _hI))))) (d 81 (d 87 (s 4 12 22 0xd3143775290140a90a9534229e09125452625aa912e05615622e02e124125e561) (d 86 (d 75 PR (d 98 (d 99 (s 5 10 21 0xc028847114818020210862238211910632a02485222008124121) (d 88 (d 89 (s 7 8 2 0x80d8) (d 97 (s 5 13 21 _hJ) (s 4 13 22 0x2600e011a38950e00b418204108c6ab4c50085044896861254108702382440220c49c381))) (s 4 13 22 0x1a0434618003548830408210ad489c14112222184923008212a055043801c0940449ca81))) (d 68 (s 5 15 20 0xd002062932118806a8346028c031006200c095aa02b0d0e0ce605887d18713c027801f00292) (s 5 13 24 0xbc30b142443805a00b03401a003801c00b4ab406868419f02708d036808f027822401204820781)))) (s 7 8 2 0x80d6))) (d 87 (s 4 14 22 0xe9dee52486520949498224b82211e912461eaa52127013c00d404d10a009c027048811eb93c1) (d 86 (d 75 PR (d 98 (d 97 (d 99 (s 5 13 23 0x12026007411a38b94143040821029415c141122051474048a82138859c20a01c00e04a20e21) (d 89 (d 88 (s 7 8 2 0x80d8) (s 4 13 23 0x270868c4a6220c1020844d522705044888861249282084a8110091009a04d00a8140449ca81)) (s 5 13 21 _hJ))) (s 4 15 23 0x17c00840904717282100ec0d140a2844654ec617410c822d11d830b4aa284b1007619d203a4235845a72c41)) (d 68 (s 4 11 23 0x151882953300403406826aa601a6841388c18e568258010880200402404e72c1) (s 4 11 24 0xa8c424c0100d01a08da98069a104e2306387a1b4085058010880200402404e72c1)))) (s 7 8 2 0x80d6))))) (d 48 (d 87 (d 100 (d 98 (d 12 kD kI) (d 89 (d 47 YT (d 49 UN UR)) (d 47 (s 5 16 22 0xb46103661ca44b831ca0baa0baa562710fe16f236f2026026f206f211300de43baa81fe51fe01fe106216f30) (d 49 UN UR)))) (d 89 (d 47 YT (d 49 UN UR)) (d 47 kL (d 49 UN UR)))) (d 86 (d 47 (d 89 YT (d 100 (d 99 (s 5 21 21 0x19800001e81803a1c01f8402e8404a4002521404c000661000440807a100638a018e001e81825224072c203962007e0003f040442003961) (s 5 13 24 0x9849d0484c7406803414d220811c1b400c04d006808c00e06d09440a2088404200100805a1c881)) kL)) (d 99 (d 49 (s 5 15 23 _hK) (s 5 15 23 (KB _hK 172 0xcd))) (d 49 (s 5 15 23 _hL) (s 5 15 23 (KB _hL 187 0xcd))))) (s 7 8 2 0x80d6))) (d 100 (d 98 (d 12 (d 87 kD (d 86 (d 75 PR (d 89 (d 88 (s 7 8 2 0x80d8) (d 46 (s 5 16 24 0x800109c203450ac006030bc4104010460210014102430281028202810140024102c502c1060a0240050102420160016c) (d 97 (s 5 13 23 0x2700302345060220d68904082a86042822432809408a020c01209f14f8288b22089087c03ec) (d 81 (s 4 16 27 0xd9001d811a0722c245410ec01e61820082081e6b41004e810a0112033cc43cc2120141054106059005900b2122c022c100c11203410c) (d 99 (s 4 18 28 0xec00006000d9080687025d408e108200208603b0408eb04100066100a0404830471011c201e041045041141500011c007b2025c0097101b440183041281501) (s 4 17 28 0xb000012003284034701aa815842080104602c0815ac0c80042100a08090c15880ac4032080f0c0c8a0a800158009c806a0035101788120c0c940a81)))))) (d 88 (d 99 (d 46 (s 4 15 28 _hM) (s 4 9 24 0x7016061e0480856630d0695bdc2089cde2f2793878bca482448bcc)) (d 46 (s 4 15 28 (MH _hM 351 0x19 31 0x1006400000ed00018332000206800a3)) (s 4 9 24 0x7016061e0312cc61a0d10c9bdc2089cde2f27a717949048905c7cc))) (s 7 8 2 0x80d8)))) (s 7 8 2 0x80d6))) kI) (d 81 (d 12 (d 68 (d 75 (s 4 12 25 0x6462e63c11c06602e0d00d0038038027566068a2804010859423819429c128180328c10628c) (d 89 (s 4 11 25 0xc6683a0c29b40681a0341055680d2d0084128020b41081d0453560ac410450046ac1) (s 4 14 23 0x20010920283024c3000a006801a0809302043000d2c20101041c31810602070c6890b042c707382c1))) (s 4 14 29 0x3801079802801c01a000803400d000e003900e106801ad009426203842640604383061002003c40f2008002102100c003280f1)) (s 4 18 25 0x2680109a04012401500022803300054008c80232504d0009a10333804410770c1984066081dc308ca40761021c002260770c0221008a00871)) (d 12 (d 68 (d 75 (s 4 15 28 _hN) (d 89 (d 46 (s 4 11 27 0x91940e8316680140680d042d50034b402104a0082d02a0040e8128053601a0210450046c01) (d 47 (s 4 11 26 0x2641832667074068226a701a528208270f40180605a04601c150aa15c19c320270d45381) (d 94 (s 4 17 24 0x80008170c0188068300b9807040d00068200b981004038001cd00208070c05000103014100734058000c2002180404039c02c1) (s 4 18 27 0x2e00103f0c020200404138300fc4010101600010004e00138200fcc0b810160005cd00304054302000030302008054d0210001c4008040301015380841)))) (s 4 15 28 (KB _hN 120 0x3800500e301a00c8000102310124054408d0008030603080c380060f8605100008085)))) (d 87 (s 4 15 29 (MH _hN 377 0x3c00f947024a0bb 151 0x40124054408d0008030603080c3800603061c00173)) (d 86 (d 75 PR (d 94 (s 4 15 28 0xf002080c01e00b106800d0805181e10160053401080e302c80588070814106860510010016301600300060808101c402800550161) (s 4 18 29 0x3e80104d0c028a0050406d1075001d420104c0fa101b4009ab00184012101f8c0da40368807e1021841fc3021940c6301140041001a44045101f880430010e80c61))) (s 7 8 2 0x80d6)))) (s 4 19 26 0x29000819c1002ca017a00048815a002b4a033800a408009b014c4011840f51801240024407a840530800e3014cc008800490013f603d460410402f400821)))) (d 81 (s 5 21 24 0xb6c0180ce800c4861002003553835c8062f0010020212b010958035c801ae430b540816d8062f1c0c0c11694192030835c82480c2169419095c0287442d290) (d 46 (d 68 (s 4 16 27 _hO) (d 39 (s 4 16 27 (KB _hO 112 0x12b00000000c075a0b4003a1070226032d210b212600248105801841)) (d 89 (s 4 17 27 0x4c00c1e000123324014601644e0bf032401d480ea4e04c005f81393456c2c40034b11e784c40069613cf08c401880017e617e482fd58800696f) (d 93 (s 4 13 27 0x500c1240321880fdc1403f024812546420500570684e804222708e808424e10e81d002240531148294e8042f) (d 93 (s 4 14 29 0x3006324c1f731401f06801a000b002c50300c503434101110dac113802c16b04110110c1c81740c1331405d017444011138c11) (d 93 (s 4 17 28 0xb201836c803c000f1255817adc1a605eb036f81b7dc0b200d3025c689e056480624239c096480c482738116482ba0031049b731884834d56480624f) (s 4 18 28 0xfd00c23d201688c3503e1d402d108f00f87048141205703f4023c0317b467617450102624c084e8a04098530211d141c6000fc4999531f8a423c574501026f))))))) (d 12 (d 68 (d 94 (s 4 11 26 0x202842292680a04e09ce040d01fa4e40c4a9cf13653c8a8a754ea840988c418254d3d211) (s 4 11 28 0x80a108a3821340502704e7020680fd27206254e789b29e45453aa754204446104118254d3d211)) (d 98 (s 4 13 28 0x800901864c8420380c8270138702001c1395382060950d702aa25c1150670b3842f083842a25e02f08c04a8738c) (d 94 (s 4 13 26 0x200224322e12467013870201240256581060950e782aa29e115055caae542003885a60412a115c0af4841) (s 4 13 30 0x200a1c209383849201209c04e1c08049032540003020c12a1cf055453c22a0c0160083204218b406404e1120950e014841)))) (d 68 (s 4 11 26 0x204189380602704e70207013d2703020c4a9cf12e53c8a8a754ea848919e22a6b843c381) (d 39 (s 4 12 27 0x8083093803009c09c54e102038c3010612a39e12e29e22a09c04e54e54222433c22a22705c1358701) (d 93 (s 4 19 23 0x12d00c0099028d1025a0070200ad0012d0030e0061dc0968015a001c160be84020101c02056840700415a303479004e6056980e0680271) (d 98 (d 93 (s 4 12 29 0x8014844712d94802d09c09c70204804ea0e03010612a39e10e29e22a10e50e43904233a03903932a30ea491) (d 93 (s 4 16 30 0x9003030209a004d0126933601260828082870240336045ca1d420cc1594384c11e0284c246002b401d4573c40870234316200870087359431d4a31e1) (s 4 17 30 0x22006010202a08189c0542127003100ae00570e0440093805d28100404410ee18bf0415c42fc209a003500100a2284013002f0c14e0026001318770c10140fc1))) (s 4 16 29 0xd0014a610844002023481490002081c081c7034014904d4d1a41b7c385015be28502b7c00b3077c58e240e7327510e700e73b7c23be03bea1df1)))))))))))))) ⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR1 r5,OR1 r6⟩⟩,⟨⟨OR1 r7,OR1 r8⟩,⟨OR1 r8,OR1 r9⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 NG,⟨OR1 NZ,OR1 Pc⟩⟩,⟨OR1 Nu,⟨OR1 OP,OR1 LQ⟩⟩⟩,⟨⟨OR1 Oc,⟨OR1 Oc,OR1 Oo⟩⟩,⟨OR1 Pr,⟨OR1 PN,OR1 PT⟩⟩⟩⟩,⟨⟨⟨OR1 My,⟨OR1 Tw,OR1 Rk⟩⟩,⟨OR1 RC,⟨OR1 PZ,OR1 Rb⟩⟩⟩,⟨⟨OR1 Rb,⟨OR1 TM,OR1 TM⟩⟩,⟨⟨OR1 St,OR1 St⟩,⟨OR1 Sx,OR1 Sx⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 lS,⟨OR1 r66,OR1 iW⟩⟩,⟨OR1 r83,⟨OR1 no,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR1 gd,⟨OR1 cy,OR1 BEs⟩⟩,⟨⟨OR1 BEs,OR1 pd⟩,⟨OR1 ACr,(by unfold K6 at AVc;clear * - AVc;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩⟩⟩,⟨⟨⟨⟨(by unfold K6 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),⟨OR1 CUQ,OR0⟩⟩,⟨(by unfold K6 at AdB;clear * - AdB;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),⟨OR1 AzJ,OR1 d75⟩⟩⟩,⟨⟨OR1 l75,⟨OR1 Zt,OR0⟩⟩,⟨⟨OR1 ABf,OR1 A2d⟩,⟨OR1 AIn,OR1 AIn⟩⟩⟩⟩,⟨⟨⟨OR1 AIn,⟨OR1 AIn,OR0⟩⟩,⟨OR1 BJw,⟨OR0,OR1 Atc⟩⟩⟩,⟨⟨OR1 nz3,⟨OR1 CM9,OR1 Br9⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((1+zm)/2)
  let kS:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let XL:ℤ:=(max (za+3*1) (kS))
  let sZ:ℤ:=(max (-LO-zR) (-Ki-zT))
  let XQ:ℤ:=(if 0<Ki then 1 else 0)
  let tF:ℤ:=(max (0) (NC-WQ-za-1+1))
  let ALW:ℤ:=((1+tF)/2)
  let AE1:ℤ:=((zR-zT)/8)
  let AGD:ℤ:=((zX)/2)
  let AGb:ℤ:=((zg-KQ)/2)
  let ADj:ℤ:=((Ki)/2)
  let AGE:ℤ:=((za)/2)
  exact Gap74.uci (b 25 (b 12 (b 6 (b 3 (b 1 (l zF) (b 2 (l zQ) (l zR))) (b 4 (l zT) (b 5 (l zU) (l zX)))) (b 9 (b 7 (l zY) (b 8 (l NN) (l za))) (b 10 (l zd) (b 11 (l WQ) (l AGD))))) (b 18 (b 15 (b 13 (l AGb) (b 14 (l ADj) (l AGE))) (b 16 (l ALW) (b 17 (l AE1) (l zg)))) (b 21 (b 19 (l Ki) (b 20 (l zh) (l zk))) (b 23 (b 22 (l zm) (l kS)) (b 24 (l XL) (l sZ)))))) (b 37 (b 31 (b 28 (b 26 (l XQ) (b 27 (l tF) (l zo))) (b 29 (l NQ) (b 30 (l zs) (l O8)))) (b 34 (b 32 (l NC) (b 33 (l zv) (l zy))) (b 35 (l KQ) (b 36 (l LO) (l OR))))) (b 43 (b 40 (b 38 (l zP) (b 39 (l zl) (l ((zR-zT)/64)))) (b 41 (l ((Ki)/2)) (b 42 (l ((LO)/2)) (l ((zk)/2))))) (b 46 (b 44 (l (zl/2)) (b 45 (l ((zP+zd)/2)) (l ((zX+zU)/2)))) (b 48 (b 47 (l (zY/2)) (l WA)) (b 49 (l ((zm+1)/2)) (l ((za+3*((1:ℤ)-(1:ℤ))+1)/2)))))))) (b 61 (b 30 KVQ (b 45 KVX (b 53 (b 49 KVZ (b 51 (b 50 KXk (l (q (a (a (a (a (a (a (a (a (a KY9 KXn) (m 26 KAu)) KXo) KJa) KNV) KXp) KCs) KNY) KXq)))) (b 52 KLz KNd))) (b 57 KVd (b 59 (b 58 KOG KOJ) (b 60 KXu KXv)))))) (b 91 (b 76 (b 68 (b 64 (b 62 KOM (b 63 KON KOQ)) (b 66 (b 65 KUt KVf) (b 67 KOm KVh))) (b 72 (b 70 (b 69 KZA KZB) (b 71 KXw KXx)) (b 74 (b 73 (l (q (a KOw KKH))) (l (q (a KOz KCd)))) (b 75 KDM KPB)))) (b 83 (b 79 (b 77 KPC (b 78 KPG KX2)) (b 81 (b 80 KU0 KCc) (b 82 KXZ KVl))) (b 87 (b 85 (b 84 KVm KPI) (b 86 KXa KXO)) (b 89 (b 88 KWg KWi) (b 90 KMg KU7))))) (b 106 (b 98 (b 94 (b 92 KU1 (b 93 KFv KNA)) (b 96 (b 95 (l (q (a KR4 KO9))) KX4) (b 97 KY3 KY4))) (b 102 (b 100 (b 99 KVn KY5) (b 101 KZC KPv)) (b 104 (b 103 KSL KP5) (b 105 KVC KE6)))) (b 114 (b 110 (b 108 (b 107 (l (o (q (a KPy KAr)) (q (a KPz KAo)))) (l (o (q (a KZD KCy)) (q (a KZE KCx))))) (b 109 KZF KQG)) (b 112 (b 111 KFx KI7) (b 113 KZH (l (o (q KZI) (q KZJ)))))) (b 118 (b 116 (b 115 KPt KSJ) (b 117 (l (o (q (a KBT KAq)) (q (a KNc KAt)))) KVu)) (b 120 (b 119 (l (o (q (a KCT KEL)) (q (a KPs yO)))) (l (o (q KCa) (q (a KSI KCY))))) (b 121 (l (o (q (a KBS KCT)) (q (a KZK KCY)))) (l (o (q (a KBb KAP)) (q (a KYj KAL))))))))))) (d 52 (s 6 8 3 0xa24050) (d 53 (s 6 8 3 0xaa4148) (d 6 (d 57 (d 31 (d 114 M9 (d 82 Yd K3)) (d 67 (d 54 (d 74 (d 43 (d 114 Nr (d 45 (d 98 (d 83 K5 K4) (d 98 Ua (d 98 Lo (d 98 Nn (d 116 (d 101 (s 5 13 12 _hP) (d 44 (s 5 9 14 0x102982590908411aa010683859108052) (d 42 (d 83 (s 4 16 24 0x9802056503a801c603a80077026103440201004201c20261026001c10261013001c40684068203f103f801c5068503f0) K4) (s 5 8 7 0x4f9422443a5851)))) Uh))))) (s 5 15 22 (KB (KB (O5 yG 15 277 0x5d) 187 0xc00187801b) 1 0x90c3a0c683)))) (d 45 (d 44 Yn (d 101 SW LI)) Ud)) (d 43 (d 114 Nr (d 82 (d 116 LL (d 98 Lq Ls)) K3)) (d 45 (d 44 QL (d 101 Pe LI)) Sm))) L5) (d 45 (d 74 (d 43 (d 116 (d 111 (d 114 (d 113 Sn (d 81 (s 5 14 21 0x4011e013011c4874025a496003881c01d1c3c00d2468602083850e24d04801826009ae006) (d 54 Nr (d 112 (d 110 (d 84 L7 L6) (d 82 Mr (d 81 Nz Sq))) K2)))) (d 44 Qn (d 101 MM (d 83 (d 98 K5 (d 98 Pn (d 98 Lo (d 42 Yt (d 98 Nn (s 5 8 7 0x4f9422443a5851)))))) K4)))) (d 112 Ue (d 114 K2 (d 44 Qn (d 101 MM (d 42 (d 83 Yt K4) (s 6 8 4 0xa45f5d4c))))))) (d 114 Mx (d 98 Lq N0))) (d 44 (d 54 Yn (d 111 (d 121 (d 116 (d 114 (d 112 (d 113 Ug (d 81 Uo (d 84 (d 110 L7 (d 82 Mr (d 81 TH TR))) (d 110 L6 (d 82 Mr (d 81 TH TR)))))) K2) Qn) (d 82 (d 114 K8 Ur) TT)) Z3) (s 5 15 23 0xb8483a705800e828818a948682880602041c122004406880c1c20d041a0c5480a90002004047a00b828d06))) (d 116 (d 114 (d 112 (d 111 (d 113 Ug (d 81 Uo (d 84 (d 110 L7 (d 54 Lx (d 101 (d 82 Mr Lg) L9))) (d 110 (d 54 (d 101 SW LI) L6) (d 54 (d 101 SW LI) (d 101 (d 82 Mr Lg) L9)))))) Ue) K2) (d 101 MM (d 54 LI (d 98 Td (d 98 Pn (d 110 (d 84 N8 Z5) L9)))))) (d 114 (d 112 (d 121 Q0 (d 54 (d 101 SW LI) (d 42 (d 98 (d 101 Us Td) (d 98 (d 81 N1 (d 82 Uj (d 84 (d 110 (d 101 N9 N8) (d 101 Lg L9)) (d 110 NL (d 101 Lg L9))))) (d 98 (s 6 9 6 0x2227640210a890) L8))) (d 115 Md (d 81 (d 104 (s 4 10 21 _hQ) (d 84 (s 6 9 7 0x42d0f075a9008094) Mo)) (d 82 (d 81 LR (d 110 (d 84 (d 101 N9 N8) NL) Nt)) (d 84 (d 110 (d 101 N9 N8) (d 101 Lg L9)) (d 98 (d 110 NL (d 101 Lg L9)) (d 110 NL (d 101 Lg L9)))))))))) K2) (d 98 (d 83 K5 K4) N0))))) (d 111 (d 43 (d 116 (d 114 (d 113 Sn (d 81 Ut (d 54 Nr (d 112 (d 110 (d 84 L7 L6) (d 81 (d 82 LP Nz) (d 82 Nt Sq))) K2)))) LL) T4) (d 116 (d 114 (d 113 Sn (d 81 Ut (d 112 (d 84 (d 110 L7 (d 54 Lx (d 82 Mr (d 101 Lg (d 44 (d 81 TH TR) L9))))) (d 54 (d 101 Pe (d 44 QL LI)) (d 110 L6 (d 82 Mr (d 101 Lg (d 44 (d 81 TH TR) L9)))))) K2))) LL) (d 81 (d 54 (d 44 QL (d 101 Pe LI)) (d 44 (d 104 (d 121 (d 114 K8 (d 83 Up K4)) (s 5 12 25 _hR)) (s 5 9 16 0x45e2d9ed743201008241a2d0220101010092)) (d 98 (d 83 K5 (d 101 (d 112 Us (d 114 K2 K4)) Td)) (d 98 N1 (d 83 (d 104 (d 115 (d 98 (d 42 (s 6 9 6 0x2227640210a890) (s 5 8 8 0x8090385c41443450)) L8) (s 4 10 21 _hQ)) S5) (d 83 K7 (d 114 (d 110 (d 121 K8 (d 84 (d 101 N9 N8) NL)) (s 5 10 19 0x3b239d413812208846525a270c213c344d11410802122746)) SE))))))) (d 82 (d 81 LR (d 44 (d 54 QL (d 104 (d 121 (d 114 K8 (d 83 Uq K4)) (s 5 12 26 (MH _hR 264 0x59063c344129 53 0x9))) (s 5 9 16 0x45e2d9ed743201008241a2d0220101010092))) (d 98 (d 83 K5 (d 83 K7 (d 114 (d 112 (d 54 (d 101 Pe LI) (d 101 Us Td)) K2) SE))) (d 98 O0 (d 54 (d 101 Pe LI) (d 83 (d 98 (d 110 (d 121 (s 5 8 11 0x84d1384534474031202170) (d 84 (d 101 N9 N8) NL)) (s 4 11 19 0xe03a59e65ae442d02d014438455b4c084714e4e84d0e8c484e86)) L8) (d 83 K7 (d 114 (d 110 (d 112 (d 121 Q0 (d 84 (d 101 N9 N8) NL)) K2) (s 5 12 19 0x700e925a73c07805a01421c114b68c082385389d04d07460220209d06)) SE)))))))) (d 114 (d 121 K8 (d 44 (d 54 QL Z3) (d 54 (d 101 Pe LI) (d 84 (d 110 (d 101 N9 N8) (d 101 Lg L9)) (d 110 NL (d 101 Lg L9)))))) K3))))) N5)) (d 74 (d 116 (d 114 (d 112 (d 111 (d 113 Ug (d 81 Uo (d 43 (d 54 Nr (d 110 (d 84 L7 L6) (d 82 Mr (d 81 Nz Sq)))) (d 54 Ud (d 84 (d 110 L7 (d 81 (d 82 LP Uk) (d 82 Nt Ul))) (d 110 L6 (d 81 (d 82 LP Uk) (d 82 Nt Ul)))))))) Ue) K2) Po) (d 43 T7 (d 54 Ud (d 104 (d 98 MP (d 121 (d 114 K8 (d 82 Ls K3)) Z2)) Pq)))) (d 111 (d 116 (d 114 (d 113 Sn (d 81 Ut (d 112 (d 110 (d 84 L7 (d 54 (d 43 Nr Sm) L6)) (d 43 (d 54 Nr (d 81 (d 82 LP Nz) (d 82 Nt Sq))) (d 54 Sm (d 81 (d 82 LP Uk) (d 82 Nt Ul))))) K2))) LL) (d 43 T4 (d 54 Sm (d 104 (d 98 MP (d 121 (d 82 (d 114 K8 Ls) TT) Z2)) Pq)))) N5))))) (d 31 (d 114 M9 (d 82 Yd K3)) (d 45 (d 67 (d 54 (d 74 (d 114 (d 112 (d 43 (d 88 Kj MT) (d 44 P5 (d 101 P6 Lw))) K2) (d 83 (d 98 K5 (d 98 Ua (d 98 Lo (d 104 (d 98 Nn (d 116 (d 111 (s 4 11 18 _hS) (d 101 (s 5 13 12 _hP) (d 44 (s 5 9 14 0x102982590908411aa010683859108052) (d 43 (d 102 (d 88 MZ MT) Um) Lw)))) Uh)) S5)))) K4)) (d 111 (d 116 (d 114 (d 43 (d 112 (d 104 (d 88 Kj P7) N6) K2) Py) LL) (d 43 T7 (d 114 Py (d 82 N2 K3)))) N5)) L5) (d 74 (d 84 (d 54 Lx (d 104 (d 86 (s 7 8 2 0x81d4) (d 116 (d 114 (d 113 (s 4 10 18 (KB _hg 112 0x50782022c9e18734f)) (d 110 (s 6 9 11 _hj) (d 111 (d 81 Mc (d 81 N7 (d 82 T8 T9))) (s 4 12 21 0x2018625c604b3874873874301293460421c51c31746806846861201254a5686)))) (d 44 (s 5 7 14 0x20d8491914442d60438741032) (d 101 MM (d 43 (d 115 (d 42 (s 4 18 24 _hT) (s 4 18 24 (KB (KB (KB _hT 419 0xad) 328 0xad) 202 0x6d401b5))) (s 6 8 5 0xa8415a41ab)) Re)))) (d 82 (d 44 (d 43 (d 114 Mx (d 98 Lq N0)) (d 121 (d 114 K8 Ur) Un)) (d 114 (d 43 Mx (d 112 (d 101 (d 115 To W1) Re) K2)) (d 98 (d 83 K5 K4) N0))) (d 43 Te (d 114 (d 112 (d 121 Q0 (d 44 Un (d 101 (d 115 To W1) Re))) K2) K3))))) (s 6 9 7 0x42d0f075a9008094))) (d 116 (d 82 (d 114 (d 112 (d 43 (d 104 (d 113 (d 54 (d 88 Kj MT) PL) (d 110 (d 54 (d 88 Kj MT) L6) (d 111 (d 81 Mc (d 81 LP (d 54 (d 88 Kj P7) Q4))) (d 54 (d 88 Kj MT) Q6)))) N6) (d 54 (d 44 P5 (d 101 P6 Lw)) (d 104 (d 113 PL (d 110 L6 (d 111 (d 81 Mc (d 81 LP Q4)) Q6))) Mo))) K2) (d 44 Qn (d 101 MM (d 104 (d 54 (d 43 (d 98 (d 83 K5 K4) (d 98 Pn (d 98 Lo (d 98 Nn (d 83 (d 111 (s 4 11 18 _hS) (d 102 (d 88 MZ MT) Um)) K4))))) Lw) (d 43 (d 115 (d 42 (s 4 18 25 (KB (O5 _hT 18 296 0x1d) 4 0x2c048301e540a9)) (s 4 18 25 0x144d8402007470261c0742028b4084101a081a03002040383049841262021040514034000d04034080a9102a4c0020008080986034140a90)) (s 6 8 5 0xa8415a41ab)) Tq)) (d 54 (d 88 (d 43 (d 87 MN (d 111 (s 5 15 24 0xa084545404097c92344d01141186863407a00c0c10a8336822a11a021a032f8068045320a6014c00e89a039a06) (s 4 16 23 0xc5c6d954141b05f90bd27a880f563d43f5013b610b4226a526a47a84a19305f0a1913c443c403c437a818985a196))) Lw) (s 7 9 4 0x86a0516cc)) Mo))))) (d 114 (d 112 (d 43 (d 104 (d 110 (d 113 (d 54 (d 88 Kj MT) PL) (d 54 (d 88 Kj MT) L6)) (d 111 (d 113 (s 5 11 16 0x404901d038699653ca634c08470dc09c31cba1229c46) (d 81 Mc (d 81 Nz (s 5 12 19 _hU)))) (d 54 (d 88 Kj MT) Q6))) N6) (d 110 (d 104 (d 113 (d 54 (d 101 P6 (d 44 P5 Lw)) PL) (d 54 (d 101 P6 (d 44 P5 Lw)) L6)) (d 54 (d 101 P6 (d 44 P5 Lw)) Mo)) (d 54 (d 44 P5 (d 101 P6 Lw)) (d 104 (d 111 (d 113 PL (d 81 Mc (d 81 N7 Tu))) Q6) Mo)))) K2) K3)) (d 43 (d 114 Mx (d 98 Lq N0)) (d 44 (d 54 P5 (d 121 (d 82 (d 114 K8 Ur) TT) i3)) (d 114 (d 112 (d 54 (d 101 P6 Lw) (d 101 (d 115 To i4) Tq)) K2) (d 98 (d 83 K5 K4) N0)))))) (d 111 (d 43 (d 116 (d 114 (d 112 i5 K2) LL) T4) (d 116 (d 113 (s 5 15 18 _hV) (d 81 (s 5 14 20 _hW) (d 114 (d 54 Py (d 112 (d 84 (d 110 L7 (d 81 N7 (d 82 Q4 T9))) (d 110 L6 (d 81 N7 (d 82 Q4 Tu)))) K2)) LL))) (d 84 (d 54 Lx (d 104 (d 86 (s 7 8 2 0x81d4) (d 82 (d 81 (d 115 i6 (s 4 11 22 _hX)) (d 81 LR (d 114 (d 110 (d 121 K8 (d 44 i7 (d 101 N9 Re))) T8) (d 98 (d 83 K5 K4) (d 98 O0 K9))))) (d 114 (d 121 K8 (d 44 Un (d 101 (d 115 (d 42 (s 6 9 9 0x10050120b8412213c8890) Rh) W1) Re))) K3))) (s 6 9 7 0x42d0f075a9008094))) (d 82 (d 81 (d 54 (d 114 Py (d 83 Up K4)) (d 104 (d 115 (d 86 (s 6 8 4 0x415da84d) i6) (s 4 11 22 _hX)) Mo)) (d 81 LR (d 54 (d 114 Py (d 83 Uq K4)) (d 104 (d 114 (d 110 (d 112 (d 121 Q0 (d 44 i7 (d 101 ZB Tq))) K2) T8) (d 98 (d 83 K5 K4) (d 98 O0 K9))) Mo)))) (d 114 (d 54 Py (d 112 (d 121 Q0 (d 44 i3 (d 101 (d 115 To i4) Tq))) K2)) K3))))) N5))) (d 74 (d 116 (d 84 (d 67 (s 6 9 3 0x440bd24) (d 114 (d 54 Lx (d 104 (d 113 (s 4 10 18 (KB _hg 112 0x50782022c9e18734f)) (d 110 L7 (d 81 (s 5 14 23 0x17941d00ba62608ba316007412c189a91a09d0302043822c10b073400d0492189a026842022c1a486) (d 81 N7 (d 82 T8 T9))))) (s 6 9 7 0x42d0f075a9008094))) (s 5 7 13 0x41b0923228885ac48741032))) (d 67 (d 114 (d 54 (d 112 (d 104 (d 43 (d 88 Kj (d 111 P7 Mp)) (d 88 M8 (d 111 LC Mp))) (d 43 N6 U1)) K2) L5) Rt) (d 114 (d 112 (d 110 (d 113 (d 111 (s 4 14 19 (KB yH 43 0x18ef46110cec3759c462c5294b146f94acd1)) (d 54 (d 102 (d 88 MZ (d 104 Mp (s 7 9 4 0x86a0516cc))) Um) (s 5 13 22 0x2584f923a3a61ce8e9601319a226060821c28e0c7cad0468309804c0020101260168ad06))) (d 54 (d 104 (d 43 (d 88 Kj (d 111 P7 Mp)) (d 88 M8 (d 111 LC Mp))) (d 88 (d 43 Kj U1) (s 7 9 4 0x86a0516cc))) L6)) (d 82 (d 104 (d 54 (d 111 (d 113 (s 5 12 17 _hY) (d 81 Mc (d 81 LP (d 43 (d 88 Kj P7) (d 88 M8 LC))))) (d 88 (d 43 Kj M8) Mp)) (d 111 (d 113 PL (d 81 Mc (d 81 LP Q4))) Q6)) (d 54 (d 43 N6 U1) Mo)) (d 54 (d 104 (d 111 (d 113 (s 5 12 17 _hY) (d 81 Mc (d 81 (d 43 Nz (d 88 M8 LC)) (d 43 (s 5 12 19 _hU) (d 88 M8 LC))))) (d 88 (d 43 Kj M8) Mp)) (d 43 N6 U1)) (d 104 (d 111 (d 113 PL (d 81 Mc (d 81 N7 Tu))) Q6) Mo)))) K2) Po))) (d 43 T7 (d 104 (d 67 (d 54 (d 88 M8 i8) L5) (d 98 MP (d 84 (d 54 Lx (d 121 (d 82 (d 114 K8 Ls) TT) i9)) (d 98 (d 81 N1 (d 82 Uj (d 114 (d 121 K8 (d 54 (d 88 M8 (d 111 LC Mp)) W2)) K3))) (d 54 (d 88 M8 i8) (d 121 (d 98 (s 5 8 11 0x84d1384534474031202170) L8) W2)))))) Pq))) (d 111 (d 116 (d 113 (s 5 15 18 _hV) (d 81 (s 5 14 20 _hW) (d 114 (d 112 (d 81 (d 82 LP (d 84 (d 54 Lx (d 67 (s 6 9 3 0x440bd24) (d 110 L7 N7))) (d 110 j3 (d 43 Nz (d 54 (d 88 Ln U4) (d 67 L5 N7)))))) (d 84 (d 67 (s 6 9 3 0x440bd24) (d 110 L7 (d 82 (s 5 14 21 0x26141d012e626065c04b8c5801d04b06098c68c02083850e24d04cc1826055042030e17306) (d 54 Lx T9)))) (d 110 j3 (d 43 i5 (d 67 (d 54 (d 88 Ln U4) L5) (d 54 (d 88 Ln U4) (d 82 Q4 Tu))))))) K2) LL))) (d 43 T4 (d 104 (d 67 (d 54 j5 L5) (d 98 MP (d 110 (d 84 (d 54 Lx (d 121 (d 114 K8 (d 82 Ls K3)) (s 4 13 24 0x54515a81ac057b330a800a6544426048c0a2092a00d00a800542a02105082c8404208510a88416))) (d 98 (d 81 N1 (d 81 (d 82 LR (d 114 (d 121 K8 (d 54 (d 88 Ln LC) Uv)) K3)) (d 82 O0 (d 114 (d 121 K8 (d 54 (d 88 Ln LC) Uv)) K3)))) (d 54 j5 (d 121 (d 114 K8 K9) Uv)))) (d 98 (d 81 N1 (d 81 (d 82 LR (d 54 (d 114 (d 88 Ln LC) K3) (s 5 13 23 0x2e443001682c00590310489341400c1023823409a08d062036803411a0c480240880890cd06))) (d 82 O0 (d 54 (d 114 (d 88 Ln LC) K3) (s 5 11 23 0x174460168580580118c8212d09c184138420441083107a03426861c090484e86))))) (d 82 (d 98 (d 114 (d 81 (d 54 (d 88 Ln LC) (s 4 10 19 0x3ab518e938052088461e5a270c213bf40d13460802122746)) (d 81 LR (s 4 11 23 0x1d2d531c87007002902208c165a3042382504a0884287a034268738240ce2e86))) Lo) L8) (d 114 (d 112 (d 121 Q0 (d 54 (d 88 Ln LC) (d 84 i9 W2))) K2) K3)))))) Pq))) N5))))) (d 101 (d 88 (d 45 (d 31 (d 114 M9 (d 82 (d 112 Q8 (d 74 (d 67 (d 83 (d 98 K5 (d 98 Ua (d 98 Lo (d 98 Nn (s 5 13 11 (KB _hP 78 0x9902882b01d80cc065)))))) K4) (d 116 MM Su)) (d 116 O2 N2))) K3)) (d 74 (d 43 (d 114 ZH (d 86 ZT (d 115 Zh (s 6 8 5 0xa8415a41ab)))) (d 86 Zk (d 104 (d 85 (d 67 (s 6 9 3 0x444bd24) (d 111 (d 116 Q1 (d 54 (s 5 7 4 0x7d45aae) (d 44 (d 115 (d 114 M5 (d 98 Tf N0)) V1) (d 82 (d 42 (d 114 P8 Su) (d 3 (d 4 (d 98 (s 6 9 6 0x2224633458b044) (d 98 RK (d 114 (d 112 (d 115 Md P9) K2) K9))) N4) (d 98 (d 115 Tf (s 5 20 24 0x120d8800100100003b4004840090400d630018202207004010008100182023010230401a01001830080000803001410014500d6000d630018700806)) (d 98 (d 4 RK Rd) (d 114 (d 112 (d 4 (d 115 Md P9) V2) K2) K9))))) (d 114 (d 42 P8 (d 112 (d 115 Md (d 4 P9 (d 3 (d 97 (s 5 18 22 0xd000c024400c0001e20341405810038c030800388020303414070101004008100e400d01007980201010340d010078001e3) (s 4 19 29 0x144c9c00601a10040181a070038200d040400001c60144e04e1407018010100e040090401220024603400008c0011a800e00094203f0402608040903402008c00119000e0)) Zn))) K2)) K3))))) (s 4 18 23 _hZ))) (s 7 8 2 0x80d5)) Rf))) (d 116 Zo (d 111 (d 43 (d 82 (d 114 Mx (d 98 Lq On)) Te) (d 44 (d 104 (d 54 (s 4 17 25 0x1a00801d181a28058003a102c500d080d0a2583002100704258012c009610440c4b080686054a02a4015200010008084b04038a0686) (d 67 L5 (d 4 (d 98 (s 6 9 6 0x2224633458b044) (d 98 RK (d 98 (s 4 17 26 0x70c0682d0010079400c0026203450038000d80342034380304008401c100e000700038c01c403408099800e000700071802a40d020264) L8))) (d 82 (d 3 N4 (d 83 (d 98 K5 (d 98 Rd (d 98 (d 114 (d 57 (d 86 (s 5 13 24 (Qt _hp 13 0 0xe180ba11c800043b00010680602172ba19c82003)) (d 115 M5 V1)) V3) Lo) L8))) (d 83 K7 (d 57 (d 86 (s 5 13 24 (KB _hp 157 0x2a280000000011e20410e027d130a0a14900304187)) (d 81 (s 4 12 24 0x38674c1c26812a21511c317212a34c0421c1680d00682b40682d046891512a02a1109686) (d 81 LR (s 4 12 24 0x38674c1c26812a21502301c317212a34c0421c1680d00682b40682d0468b2a0461109686)))) Ve)))) (d 114 (d 3 (s 4 17 27 0x68020018000b2034280b14019001b20170001880d0a03830020807080680034001a100d0c06880681005a0025004800241008481a04016000b3) (d 57 (d 86 Vn (d 115 M5 V1)) Q3)) K3))))) (s 5 9 16 0x45e2d9ed743201008241a2d0220101010092)) (d 82 (d 114 (d 42 P8 (d 112 (d 115 Md (d 4 P9 (d 3 N4 V2))) K2)) (d 83 (d 98 K5 On) K4)) (d 114 (d 42 P8 (d 115 Rh (d 112 (d 4 P9 (d 67 (d 86 (d 57 (d 3 (d 119 Zp (s 6 10 14 AWq)) Vn) (d 3 (d 83 Zq (d 83 K7 Zz)) Q3)) (s 4 20 24 0xc20010002600ba301621011030098500ba800d3300ac203089000e2005e101a6101a61005e201a61034c40162900981011000110100383005e501626)) (d 119 (d 57 (d 3 Zp (d 86 Vn Zn)) (d 3 (d 83 Zq (d 83 K7 Zz)) Q3)) (s 5 14 13 0x8600aa0170090042010404602380c103100920100052)))) K2))) K3)))) N5)))) (d 31 (d 114 M9 (d 82 (d 112 Q8 (d 74 (d 116 Sz N2) (d 116 O2 N2))) K3)) (d 43 (d 114 ZH (d 82 (d 112 (s 4 17 20 (KB (Qt _hk 17 226 0x1bac000000100000000580494003) 0 0x20001000088044c018c0743)) (d 74 (d 83 (d 98 K5 (d 98 (d 67 (d 116 Rt T2) (d 116 Po T2)) (d 98 Lo (d 98 Nn (s 5 8 15 0x8f9442845784838b21202040202031))))) K4) (d 116 O2 (d 98 Lq On)))) K3)) (d 74 (d 82 (d 114 (d 42 P8 (d 111 (d 112 (d 4 (d 104 (d 44 (s 4 11 23 AVL) (d 116 Q1 (d 98 (s 6 9 6 0x2224633458b044) (d 98 RK (d 115 Md P9))))) (s 4 11 25 AVM)) (d 3 (d 116 (d 104 Q1 (d 86 (d 54 (d 83 S5 (d 83 K7 (s 4 17 24 0xd0040018003040684016000d1400d60343034280e0c008201cb01c201a04030800740038001c002e0010101c381a0403000183))) (s 4 11 27 0x18f40c0380810030889692e0c209c210820c42680340690582831602c0d8109d02680d1280)) Rf)) N4) (d 44 (d 104 (d 116 Q1 (d 67 (d 86 (d 83 (d 98 K5 (d 98 Rd (d 98 (d 57 ft V3) L8))) (d 83 K7 (d 57 i2 Ve))) Vq) (d 98 MP (d 98 Rd (d 86 (d 98 (d 57 ft V3) L8) (d 98 (s 4 12 26 0x3867451561c26812a338417212a34c0421c1680680562b40682d046811c92a04611096811c01c3) L8)))))) (d 86 (d 83 S5 (d 83 K7 (d 57 i2 Ve))) Rf)) V2))) K2) (s 6 8 4 0xa45f5d4c))) (d 67 (d 116 Rt (d 104 Vv Pq)) (d 116 Po (d 104 (d 98 MP On) Pq)))) (d 114 (d 42 P8 (d 111 (d 112 (d 4 (d 104 (d 44 (s 4 11 23 AVL) (d 116 Q1 (d 115 Md P9))) (s 4 11 25 AVM)) (d 44 (d 67 (d 86 (d 54 (d 3 X3 (d 57 XX Q3)) L5) Vq) (d 104 (d 116 Q1 (d 86 (d 84 (s 7 8 2 0x81d4) (d 54 (d 3 X3 (d 57 XX Q3)) (s 6 8 4 0x415da84d))) (d 115 M5 (s 5 14 24 0x3c0c7121d0cd013c205801d0c784188c68c0208381b400580b40af00340b284342d52054800200824d06)))) (d 86 (d 84 (s 7 8 2 0x81d4) (d 54 (d 3 X3 (d 57 XX Q3)) (s 6 8 4 0x415da84d))) Rf))) (d 67 (d 86 (d 57 (d 54 jr L5) Xb) Vq) (d 57 (d 54 jr (d 86 (d 84 (s 7 8 2 0x81d4) (s 6 8 4 0x415da84d)) Xf)) (d 86 Xb (d 54 jt Xf)))))) K2) (s 6 8 4 0xa45f5d4c))) K3)) (d 86 (s 4 16 23 0xd00801c303410968016001c102c9001001920349002200e109610962088309640346054405400541008300e50346) (d 104 (d 116 Zo (d 54 (s 4 16 24 0xd00801c3034a016001c102c900100192034512c3002200e109610962088312c403460544054005410081096100e50346) (d 67 L5 (d 98 MP (d 115 (d 82 (d 98 T2 (d 44 (d 114 M5 K9) (d 112 Xf (d 114 K2 K9)))) (d 114 (d 42 P8 (d 44 M5 Rh)) K3)) (s 4 15 27 0x2c3600403a30d021d2016003a30b080d0c1a1010900840704c2098422d001608c220688002000400100a801502040c0e28686)))))) Rf)))))) (d 104 (d 45 (d 31 (d 114 M9 (d 82 (d 112 Q8 (d 74 (d 67 (d 54 (d 83 kN K4) L5) (d 116 MM Su)) (d 116 O2 N2))) K3)) (d 74 (d 43 (d 86 ZT (d 114 (s 4 17 21 (MH _hk 290 0x8000203d9 102 0x4000c07bf)) (d 115 Zh (s 6 8 5 0xa8415a41ab)))) (d 86 Zk (d 67 (s 4 19 24 (KB (O5 _hl 19 288 0x8000101788000000000005d30051081a05032d) 1 0x101181800060183e000000000800e30018c01d0c0343)) (d 111 (d 115 (d 98 Tf (d 114 (d 42 Xs (d 44 (d 116 Xv M5) (s 4 17 24 0x5a0025880713a00c01c580e080b4804b3001000c880d12004200e1016840b4001c300fa01a000d0c012400900048402120686))) (d 98 Pn (d 116 MM K9)))) ju) (s 4 18 23 (KB _hZ 127 0x200012011500142045381ba8025100304069d8191600618130404c08130e0513)))))) (d 111 (d 116 (s 4 16 20 (KB _hq 193 0x2d08443000000000330000000880003008d)) (d 43 T7 (d 86 (s 4 18 23 (MH _hZ 94 0xc950f281900048118200000001002eb00510032e401b00312009430260009810261c0a260000005d 23 0x3b)) (d 67 (s 4 19 24 0xca01800e84054c002c0007420161804b180342032920010800e0812c1025820070809608258300d0001a2c054800a90000200040c00e280686) (d 115 (d 42 (d 114 Xs (d 83 (d 98 K5 (d 98 (s 5 8 12 0xcf3241224461354144522032) K9)) K4)) (d 114 (d 44 M5 Rh) (d 83 (d 98 K5 (d 98 (s 5 8 12 0xcf3241224461354144522032) K9)) K4))) ju))))) N5))) (d 31 (d 114 M9 (d 82 (d 112 Q8 (d 74 (d 116 Sz N2) (d 116 O2 N2))) K3)) (d 43 (d 114 (d 116 (d 111 Xv jw) Mx) (d 82 (d 74 (d 67 (d 116 Rt Vv) (d 116 Po (d 98 Lq Ls))) (d 116 LL (d 98 Lq Ls))) K3)) (d 114 (d 111 (d 42 Xs (d 86 (s 4 16 24 0x1e201c9d00a001101d105a8007001d700f401a20349002200e105a105a204c305a30340034603640360036100890346) (d 116 Xv (d 112 (d 54 (s 4 16 24 0xf001c9d00c01ca007001cb0010019203450b43002200e105a105a204c30b4303400346036403600361008105a70346) (d 67 L5 (d 44 (d 115 M5 (s 5 14 24 0x58687413c205801d0cb04188c68c0208381c200200c20af00340b2833400d0b548152000802030e14d06)) (d 115 Md (s 5 14 24 0x58687413c205801d0cb04188c68a01040820e072800803082bc00d02ca0cd00342d52054841e30e14d06))))) K2)))) jw) (d 82 (d 74 (d 67 (d 116 Rt Vv) (d 116 Po (d 98 MP On))) (d 116 LL (d 111 (d 54 (s 4 16 24 0x1c9d00c01ca016001c101e900100192034512c3002200e109610962088312c303400346054405400541008109670346) (d 67 L5 (d 98 MP On))) N5))) K3))))) (s 7 9 4 0x86a0516cc))) (d 44 (d 45 (d 74 (d 31 (d 114 M9 (d 82 (d 4 SF (d 3 (d 116 (d 67 (s 5 9 14 0x102982590908411aa010683859108052) Qn) N4) Qv)) K3)) (d 43 Xx (d 88 (s 4 18 24 AV6) (d 4 (s 4 15 21 (O5 oK 30 6 0x400006d0034a0cd000100b303a603100cb044103e60b)) (d 3 (d 9 (s 4 15 29 0x5008019e032c0a00203028a0d0802081c30a06140028106c106841a0005800b0068609001618240048204040e203420d0202c005902c0) (s 4 17 28 0xc006001a80580006102c480d100c10004200e084b003e800d420ec0032083e860680034301d880320032003b001d84020601c2019000c840d0a0190)) jx))))) (d 31 (d 114 M9 (d 4 SF (d 82 (d 3 (d 116 LL N4) Qv) K3))) (d 43 Xx (d 88 (s 4 18 24 (KB AV6 205 0x3f)) (s 4 17 24 0xc4050004403b4016000e880b280346062800110038412c012c004b10478012c412c301a000d180a88054002a08020c01ca0346))))) (d 31 (d 114 M9 (d 4 SF (d 82 (d 112 Q8 (d 3 (d 116 (d 74 Sz O2) N4) Qv)) K3))) (d 43 Xx (d 74 (s 4 18 24 (KB AV6 146 0x34044a00584062b01b240f0b03028018304c0400000a3082e820c408374108c1)) (s 4 18 24 (KB AV6 146 0x34044a00584062b01b240f0b03028018304c0400000dd082e820c408374108c1)))))) (d 31 (d 114 M9 (d 4 SF (d 3 Yz Qv))) (d 4 (s 4 15 21 (O5 oK 30 6 0x400006d0034a0cd000100b303a603100cb044103e60b)) (d 3 (d 82 (d 74 (d 57 (d 43 (d 88 (d 118 (d 83 Q7 (d 83 K7 (d 114 (d 112 (d 42 (d 102 MZ S3) (s 5 13 23 0x314c307a05b42862da168010809c0c7002801c10e04280704d001680b56102383e804b405a3)) K2) SE))) UD) (d 42 (d 118 Xy UE) jz)) (d 88 (d 118 (d 83 Q7 (d 83 K7 (d 102 MZ (d 42 S3 (d 9 (s 4 18 27 0x258080042409c400580010100b3809610069800210038c02e10168802e20038401a200d000270009c001aa0120000810038c00d0003480341009c00273) (s 5 19 28 0x900100202406a2808100240203418008080703021020420808410070101a04068000370006e001a0802c08034100e000080201c0c0340006820340201b80037100e40)))))) UD) (d 42 (d 118 Xz UE) jz))) (d 42 (d 88 (d 118 (d 83 Q7 (d 83 K7 (d 93 Y5 (d 96 Y6 (d 102 MZ (d 84 Y7 (d 96 k3 (d 108 YD (d 96 YE YN))))))))) UD) (d 118 (d 83 Q7 (d 83 K7 (d 87 j8 MN))) UE)) (s 5 17 27 0x500201d1210850748014041a080801008081c0c0702038201c101c0c68001a00037001b900d000b03034001a00140407070d0081b800dc40b00))) (d 42 (d 88 (d 118 (d 83 Q7 (d 83 K7 (d 102 MZ (d 57 S3 (d 93 Y5 (d 84 Y7 (d 96 Y6 (d 96 k3 (d 108 YD (d 96 YE YN)))))))))) UD) (d 118 (d 83 Q7 (d 83 K7 (d 87 (d 57 (d 43 Xy Xz) j8) MN))) UE)) (d 88 (s 4 19 24 0xc40100030c0682823c400b00003040584806840310c01004004080383003820070800e10038401a00023c0047d80cc20070e034040478008f3) (s 4 19 27 0x18803003a2823c400b0001d04058500683031100020401c1801c1003840070801c180d0001a00023c0047a003440068000d000900002010070e034040478008f3)))) (d 42 (d 43 (d 88 (d 102 MZ (d 118 (d 57 S3 (d 83 (d 84 (s 5 14 23 0x32999f0f403d000ce69f1d94a34181021c09a000a01a001c05a013915a06119046011844031c15a06) (d 96 (s 5 14 24 AXp) (d 96 Wg (d 108 (s 7 9 3 0x43116d3) (d 96 j9 jG))))) jK)) jL)) (d 118 (d 57 Xy (d 87 (d 84 (d 83 (s 5 14 23 0x329d9f0f400339a7c76528d060408702680028068007016804e44d001a06119046011844031c15a06) (d 83 K7 (d 93 WC (d 108 Rv U6)))) (d 83 (d 108 (s 7 9 3 0x43116d3) (d 96 jN (d 96 U7 (d 96 S0 ja)))) (d 83 K7 (d 93 WC (d 108 Rv (d 96 Wd (d 96 U7 (d 96 S0 Wf)))))))) MN)) jc)) (d 88 (d 102 MZ (d 118 (d 57 S3 (d 83 (d 84 (s 5 16 26 0x2b839c0337001a0032852b922706030215021b800780230015011b8111854e000ca00ca40084008000810c0315054e010ca00ca3) (d 96 (s 5 14 25 (KB AXp 182 0x62542960302ec79d889a15a3414c3010601160c001)) (d 96 Wg (d 108 (s 7 9 3 0x43116d3) (d 96 j9 jG))))) jK)) jL)) (d 87 (d 118 (d 57 Xz (d 83 (d 84 (s 5 15 26 0x2e8500c0d062a0016002850d0e0ba00a08346008407082a08540038215041520d000d0002800560103038a1a0405000a3) (d 96 jN (d 108 (s 7 9 3 0x43116d3) (d 96 U7 (d 96 S0 ja))))) (d 83 K7 (d 93 j7 (d 108 Rv (d 84 U6 (d 96 Wd (d 96 U7 (d 96 S0 Wf))))))))) jc) MN))) (d 43 (d 9 (d 57 (d 119 (d 97 je jg) (s 5 17 27 0x2e47e010020904428080c0b8405c903e080d100402004100e20170c0b8401c101a101a000440022001a500a08038601a000d101a0404400223)) (d 88 (s 5 17 30 0x280100683040288e140d2005011381928080602150317c0014005f042f8101400540494044e000470023809406138409c004e041802150425011380411c008e3) (d 87 (d 97 ji (s 4 16 32 0xa003028800c02308014100cc0e830285250201810a8317c117c217c20a8125022700047004702503074010820280074009c106010a8425022701047004721080)) MN))) (s 4 25 28 0x8ea800007290004620c021482043626008523006930604754802c040888860c20588008a480081621040b10408a4802221830614a0030a500003920001c98007242888861001c90000e4810614a08007240003924007240)) (d 9 (d 57 (d 45 (d 119 (d 97 je jg) (s 6 10 14 AWq)) (s 4 17 29 0x15008006480b140196014402a080818008201c204800240c12000902056080d080d0000b0005800d0c04880240012080404038601a000d101a04016000b3)) (d 97 (d 54 (d 87 ji (d 88 (d 106 (s 5 16 30 0xe04a0030149010405930702028104030e02008103830a010a020a0203810e020d00016001600e000102020402000201020103840e020d0101600163) (d 103 (d 45 Wl (d 74 jt jk)) (s 5 15 30 AbW))) MN)) (s 5 17 29 0x10003017200924210a02500200837082a00214200c082a0c2e0217020b82085084e00050002800850c088203810380011000882060610a109c040a000503)) (d 87 (s 5 17 31 0x5000c0a08018406020840c0502019002808740c940403010a818be045f042f820a80928089c0008e004701280c1d060500074004e041802150425011380411c008e3) (d 88 (d 54 (d 84 Lx (d 103 (d 85 (s 5 7 4 0x7d45aae) (d 86 (d 45 (d 106 (d 107 (s 4 15 31 0xa00102500801920b1406201480204050424188420082070c28085020a0407044210680016002c042182440480090408081c410841a0405800b3) (d 66 (d 120 (s 4 14 32 0x1bb03a00a0ac0504a40c8101c1d10dd414102d84b201442330dc43720dc823112c8820040010012c00c60484121050423412c88210400103) (s 4 14 34 0x330340040b80503240c1030022107180c40680062060c081039806200840e302840a202900620d0007001c006003180c302040e4018834101c0073)) (s 4 13 32 0x2f02a20492184371849c5e60b32a202cd5840a1231a105084842180ab0a0802001002b0030016512089045024645614104400203))) Wl) (d 74 Xb jk)) (s 7 8 2 0x80d5))) (s 5 15 31 (MH AbW 392 0x10016200808d4b148c1 100 0x100000000007)))) (s 5 17 30 0x20006070401248420c070202500200816082a00190200c082a0c2e0217020b82064084e00050002800640c00460700001001c80084006060c8109c040a000503)) MN)))) (d 57 (d 106 (s 4 19 29 0x6a049401001b240dc2806cd06a0404a04104201401005020460c14a08294205284046041d81041000152002a401d8381d82017840460c0ec001d820820202a40054900ec0) (d 103 (d 45 (s 4 18 27 0x4e02c802815c90421415ce09c000c8204e100c01006040a820130404c4013040a8409c0007d001f601d82063080a84076001d8109c0407d001f480ec0) (d 74 jm jo)) (s 5 12 28 0x80a3094253100214e34e03010612a32e12e22e22a14e29c01c01c04e75c23c22a45c00e19c11c01c22e0))) (d 84 (s 5 17 29 Adl) (d 93 (s 5 17 29 (MH Adl 445 0x79d21ce91 102 0x21200060087104000300000e20c4e00610119001e980000029640b8305c001f043483)) (d 45 (d 96 (d 74 (s 5 20 28 AbX) (s 5 20 28 (KB AbX 140 0xe0090000602004820000301a0000483004000170100e0000b2000000012270028501d8201c03))) (d 103 (d 106 (d 108 (s 4 17 31 Abk) (d 96 (d 107 (s 4 16 28 0x5000404a004084301890585018402880202028109060081038301c101c201c203840d0003700374048404800481020103870d0103700373) (d 87 (d 74 (s 4 15 29 AdG) (s 4 15 29 (KB AdG 260 0x3))) (s 4 16 28 0xd000402e00603c80304058b0687020103890081038201410144014103840d0002b002b10306030302010384030003010d0102b002b20180))) (d 96 (s 4 17 31 (MH Abk 323 0x4c00000000023bc017e08003868081bc8072782e0c4a0a3487 121 0xc16832301139c00000087725c20261)) k5))) Wl) (d 96 (s 5 15 29 0x40064e061225082849002029c18180950307020e081c115049c004b8097213830e004e009c003001802541038007019c024b809710380) (d 96 (s 5 14 32 0x80191c02388247640508509400814e0c38030041812a0c3810e083840e0a70024009000e0c0e30e000e00380d422a103829c0490024081c0) k5)))) (d 74 jm jo))))))))) jx)))))))) ⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR1 r5⟩⟩,⟨⟨OR1 r6,OR1 r7⟩,⟨OR1 r8,OR1 r9⟩⟩⟩,⟨⟨⟨OR1 NG,OR1 NZ⟩,⟨OR1 Pc,OR1 Nu⟩⟩,⟨⟨OR1 OP,OR1 LQ⟩,⟨OR1 Oc,OR1 Oo⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Pr,⟨OR1 PN,OR1 PT⟩⟩,⟨⟨OR1 My,OR1 Tw⟩,⟨OR1 Rk,OR1 RC⟩⟩⟩,⟨⟨⟨OR1 PZ,OR1 Rb⟩,⟨OR1 Rb,OR1 TM⟩⟩,⟨⟨OR1 TM,OR1 St⟩,⟨OR1 St,OR1 Sx⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Sx,OR1 lS⟩,⟨OR1 r66,OR1 iW⟩⟩,⟨⟨OR1 r83,OR1 no⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR1 gd,OR1 cy⟩,⟨OR1 BEs,OR1 BEs⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 sg,⟨OR1 sg,OR1 pd⟩⟩,⟨⟨OR1 dp,OR1 Ba6⟩,⟨(by unfold K6 at AVc;clear * - AVc;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),(by unfold K6 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩⟩⟩,⟨⟨⟨OR1 Aqj,OR1 Aqj⟩,⟨OR1 BPp,OR1 BPp⟩⟩,⟨⟨OR1 Bzy,OR1 Bzy⟩,⟨(by unfold K6 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR1 o75⟩⟩⟩⟩,⟨⟨⟨OR1 d75,⟨OR1 Zt,OR0⟩⟩,⟨⟨OR1 ABf,OR1 A2d⟩,⟨OR1 Ajo,OR1 BXE⟩⟩⟩,⟨⟨⟨OR1 BXE,OR1 Aw1⟩,⟨OR1 AIn,OR1 AIn⟩⟩,⟨⟨OR1 AIn,OR1 AIn⟩,⟨OR0,OR1 oji⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 BLh,⟨OR1 BJw,OR1 Cw5⟩⟩,⟨⟨OR0,OR0⟩,⟨OR1 Atc,OR1 nz3⟩⟩⟩,⟨⟨⟨OR1 EaV,OR1 CM9⟩,⟨OR1 Br9,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
end ProximityPrize.SubmissionBinaryLower.uhf
