import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type}:= @RArray.leaf α
private abbrev b {α:Type}:= @RArray.branch α
private abbrev q:=Formula.le (.num 0)
private abbrev o:=Formula.alt
private abbrev k:=Expr.num
private abbrev a:=Expr.add
private abbrev m:=Expr.mulL
private abbrev v:=Expr.var
private abbrev s:=Gap74.Tree.s
private abbrev d:=Gap74.Tree.d
private abbrev JA:=uGY 0x22310059
private abbrev JB:=jU 5280518 0x1f20488cf
private abbrev JC:=uA 0xa64057
private abbrev JD:=uZW 0x7fb2fa0f53b0f53d82fdea7ac2
private abbrev JE:=uAD 0xbf293f79e05ca4827841265594911f90f6fbf94bd05360
private abbrev JF:=uA 0xa5405d
private abbrev JG:=uCR 0x19dc2308e382e3307179a38227a4f23887427179
private abbrev JH:=jU 3183369 0x7155464144cd7a
private abbrev JI:=uF2 0xa639ce187de784393e3d87d64a25fa8f8efe8c823d985
private abbrev JJ:=uD6 (n75 [":'ebH4~t(BKFP5X","{)NddkhUxkSvId2","rJt&epoakOS@IqV"])
private abbrev JK:=uOx 0x1c2a0a0d81c443140a44f26948b302
private abbrev JL:=jU 5313291 0x3dc1ee707ce67090728579
private abbrev JM:=uBb 0x2c0603098546c5550bc7542
private abbrev JN:=uA4 0x19ba471cbc297c97d777d333101b2733e70d4d24f9a5a3caf3434bcd39cb955
private abbrev JO:=uAU 0xd641414340a1468686ab4f21
private abbrev JP:=jU 6331022 0x527a389a2579201206235a971fc29
private abbrev JQ:=jU 5280404 0x1f8ef91350f9118e0c4c463603242b9
private abbrev JR:=uAB 0x6085892a4f5a4061
private abbrev JS:=uA6 0x4585a412ec889226754114e73151
private abbrev JT:=d 4 JS (uGW 0x22c2d209764449132b9d4114e73151)
private abbrev JU:=uAF 0x49d048022100805e
private abbrev JV:=uZt 0x1fc0f33a42441b4e101300ac263f
private abbrev JW:=uZt 0xfe633ad040a3d64d2a309a9579
private abbrev JX:=uU5 0x28ae0bc92a5180602101
private abbrev JY:=uJi 0x398f23d658e5a08236b9edc13081fe85d
private abbrev JZ:=uCW 0x34b7cc390ee701e63c423d07a22263134282620fe855
private abbrev Ja:=jU 5345937 0x7ceba7f2c70d351413e1ed73f827142b5d
private abbrev Jb:=uJ 0x3a7e3f98f23d658e5a0823658e3daf04c2819be85d
private abbrev Jc:=jU 8458898 0x6877f04e05d0bc0f331063790b99ce6f09e6f9
private abbrev Jd:=uBL 0x1b7b31722eb971e4c19142847997067c8b771262af50b5
private abbrev Je:=uJi 0x3bb9f27d658e5a08236b9edc13081fe85d
private abbrev Jf:=jU 8458900 0xd0dfe05c07a0fb194821bc83cce2795a272c8479
private abbrev Jg:=uAP 0x6decc5c8bae5c79306450a11e65c19f2258558931427f50b5
private abbrev Jh:=uG 0x12420180844c
private abbrev Ji:=jU 7379597 0x24d13e3e0c80240c46b52e3f829
private abbrev Jj:=uR 0x9f2640472022264142
private abbrev Jk:=jU 7410317 0xcbe7c0f33ac3f0008f57c8833
private abbrev Jl:=uLF 0xd0dfe05ce7a619290db21721626cad001e93208d9
private abbrev Jm:=uBd 0x4a8030415462
private abbrev Jn:=uDy 0x87ce3cfc6701e63c4ea0e4344a6d0a1fe835
private abbrev Jo:=uFh 0x776df23eb2c05c63c27281e432124d90507fd065
private abbrev Jp:=jU 8458772 0x5f8ff7380b98f0be3d4107a15129c9a143fd055
private abbrev Jq:=uAC 0x45424f902f3222214221
private abbrev Jr:=jU 7377424 0x7f03c0741e89101ba01302b133f
private abbrev Js:=uU5 0x60b9c1000820628a91
private abbrev Jt:=jU 10719762 0x1ec892727fb82651a41cce7388271008b39b126e5a3929f3b382b89
private abbrev Ju:=jU 9572884 0x1ff0273cfab064cb063663c458f11255199364e411d9
private abbrev Jv:=d 84 JO Ji
private abbrev Jw:=jU 7410318 0xcbf81e67389e469c28004ff47
private abbrev Jx:=jU 8524306 0x2fe0bcb368c38f04887ba7361c9bb3226489599
private abbrev Jy:=jU 8524431 0x2d8efe0bcb368c38f0436e9d209b9992599
private abbrev Jz:=uAP 0x3fbfc9897fae5c895165c79916865121f50909b9f74623046bc1
private abbrev J0:=uaK 0x646ff66ffafe13c13a2703e07c6a13f484f9e37c7512d9
private abbrev J1:=uFh 0xc2fc7facb01718f05d8f281e10c08f68c3f6b9
private abbrev J2:=uCJ 0xe4cd7197e97a2744f28d02083922666cd8b1209e7c892ea4c9392447cbf1fd
private abbrev J3:=jU 9638422 0xbc99265f04422b68cbaf4343a07cde3f43620f39526c932a7d088adf5f1
private abbrev J4:=uJi 0x398f23d658e5a08236b86ec13081feb9
private abbrev J5:=jU 6328853 0x1c5e918bc4b40281e022e149bab1f238a21
private abbrev J6:=uJj 0x19c3e18ef79e789f0002c958c9448f90d0fe1f47f908078e83a5d1
private abbrev J7:=uWk 0x94dcbe088456d1975224d0e81f35011686c424938125f472a7d088adf5a1
private abbrev J8:=jU 8458899 0x1a1bfc0b80f41f63298437a4e2795a272c8479
private abbrev J9:=uKB 0x4a206e0c320b4ec1
private abbrev JAA:=uGY 0x22210055
private abbrev JAB:=uaK 0xbf1ff30cb017989b5434c11c8562096a75054
private abbrev JAC:=uA 0xa04058
private abbrev JAD:=d 57 JAA (d 3 (uaK 0x17e3fe619602f30f61f434c11c8562096a75054) (uLF 0x17e3fe619602f30f61f434c11c211104b53ab8))
private abbrev JAE:=uGY 0x2021904e
private abbrev JAF:=jU 8458772 0x5f8ff3f380b99707e14107a15149c7a13623d054
private abbrev JAG:=d 3 (uTS 0x5fc7fcb4e5c05f38f11f604798f04031149832ebc51da0ac) (uTS 0x17f1ff2d397017ce3c47d811e63c40c0a4c1975e28ed78)
private abbrev JAH:=uOV 0x17e1fef1c02e33043c140790a8491cd050111f20a8
private abbrev JAI:=uDh 0x41918201e8884a80
private abbrev JAJ:=jU 8456597 0x675f9fef8f02edb9712a307802a53a74e7db9426
private abbrev JAK:=jU 7445136 0x1d23c47b62c38b4040d971e8f040828b8
private abbrev JAL:=uE 0x8541424568
private abbrev JAM:=jU 6357514 0x313f15800361cb34460
private abbrev JAN:=d 6 (jU 6357514 0x313f1d800367da082e0) (jU 6361612 0xd3f56600de51e19b882f8)
private abbrev JAO:=s 5 11 9 0x8080e2282288114a14c210a0
private abbrev JAP:=uBS 0x8062110053
private abbrev JAQ:=jU 6357514 0x313f1d800361c938460
private abbrev JAR:=jU 6363658 0xc9f9d9c01b6ddc2170
private abbrev JAS:=jU 6361612 0xd3f76600de51e09d882f8
private abbrev JAT:=jU 6359562 0xc57fd00dc3c905b11c
private abbrev JAU:=jU 6359562 0xc57fd00dcd45b050bc
private abbrev JAV:=jU 6359564 0xc57fd00dc347005b050bc
private abbrev JAW:=jU 6359690 0x31f9f9545e042d4e85c
private abbrev JAX:=uE 0x8541424469
private abbrev JAY:=jU 6394260 0x4fba753a7c69807d0794e74faedf1d304f8105d8
private abbrev JAZ:=jU 8491414 0x7fa4f78fd13a2703e07c6b89c001eba7d73c4f71db138105d8
private abbrev aC:=uGY 0x22810053
private abbrev aD:=uSC 0x7ae74f44790c9c817033227
private abbrev aF:=uZV 0x1edf9c73d30001cb0550cf57c02444
private abbrev aG:=jU 6392213 0x13ed39a733e6901f000f8cfb2797b79d2067c0a16c
private abbrev aH:=uSC 0xf5ce9e88f101a017033227
private abbrev aI:=jU 5278104 0x5f6b9ae67a4e0f00cb33c4871cc17a38790cf0a5c
private abbrev aJ:=jU 4266637 0x1e73c71db34704800147e57
private abbrev aK:=jU 7410191 0xfcf0f70ff6718cb84d420017e33
private abbrev aL:=jU 4266509 0x7cc31cb5c92d0657f6480
private abbrev aM:=uZW 0x7ef27e73caeae2262a74848
private abbrev aN:=uHd 0x43d33874f140f1012ba9b222913
private abbrev aO:=uGY 0x20218c4e
private abbrev aP:=uQr 0x7fbce7cfd999878781af3080827473f03273de1e668e0edcc21217f8
private abbrev aQ:=uQr 0x7fbce7cfd999878781af3080827473f47470f0f3347076e61090b91c
private abbrev aR:=jU 3185166 0xabd8c6d30c094f000b57
private abbrev ak:=uGY 0x2241045d
private abbrev aS:=jU 6365836 0xfe3021448d08017b7ef4debe1
private abbrev aT:=jU 7442959 0x1fc219698f04848dae7974cc1f79af9
private abbrev aU:=d 11 (uZR 0xfd3e12a44d000bf6b104f9) (jU 6328975 0xfd3c4d44e005e1d87892c84e1d)
private abbrev aV:=uSv 0x1fe3c6758f0a247a0f5d2b30dbca97d7c3d
private abbrev aW:=uFh 0x3fca39ea8289a29b23c00fa1f80063327de7587d
private abbrev aX:=uEW 0x17e3fd6580bcd02f47b4811c8562096cc177fcf5055
private abbrev aY:=uFh 0x3fdf5fccb0179a05e8f6902390ac412d987f5055
private abbrev aZ:=uGY 0x2061a456
private abbrev a_:=uS3 0xfe9af062cd871028133243c9a3c33cb798c18f1
private abbrev b7:=uIC 0x8690486406004022301a2190eca08859a6d9
private abbrev b9:=d 68 ak (uCU 0xfc7ea51944d1348f0085d4b7e9d59)
private abbrev ba:=jU 9568665 0x717fd06fdc5c181d046c349ccc5c0c7c1482f6e210b7616d3d47211
private abbrev be:=jU 9568664 0x717fd06fdc5c181d0474349ccc847c1482f6e210b7616d3d47211
private abbrev bf:=jU 7410191 0x1fcf1f5d19d680184bc3df95842f3b
private abbrev bj:=uHR 0x43482432030422201a20c848766059a6d9
private abbrev bl:=uFa 0x197f3d2e1e67397c21369c243c0aaf4fa529c35
private abbrev bm:=uWg (n75 ["&+B?]Uj(0[[O[D\\","1GUNg^M]cfDjrI.","E5u?e]`+20gT8g"])
private abbrev am:=d 68 ak (uES 0x165fd3bf9fd2f2cd87165ec3061e295292f04a8f1364ed3da64c9cbd)
private abbrev bo:=d 71 (jU 6331021 0xff07c58824621c6700822) am
private abbrev bq:=uAd 0x12fe6e8f338c65f108da923d7563d0a7d084e3d
private abbrev JBA:=d 68 ak (uAo 0xfe9cfe7fa4f26661e1e064e614146ce8e49f1d1d4c79c1d3cd2929395d)
private abbrev JBB:=uOW 0x3f73fc0021c7807cf3244baf20f86d99cac0d40f720f9
private abbrev JBC:=uU1 0x59ce08e6914d04a5b6ca44ff4e38fc1
private abbrev JBD:=uD 0x169035
private abbrev JBE:=s 5 9 4 0x80c784032
private abbrev JBF:=uZX 0xfca2862928b62262974448
private abbrev JBG:=uSm 0x3f28a18a4a2d8012297470
private abbrev JBH:=jU 6361613 0xfe4254a480479c989c578
private abbrev JBI:=jU 7445007 0xfe883164c80904acb8f44a0d2bf0
private abbrev JBJ:=s 4 10 10 0x8004f701f07d44a719c10c5f9
private abbrev JBK:=uGY 0x22d10052
private abbrev JBL:=uZO 0x86736b40d82e8788f1630516d939516
private abbrev JBM:=uar 0x1a90ffa295e8d89e04e84e78f063e0db97227ce5d4270ea0d2b15c
private abbrev JBN:=uCn 0x1ff4a57a1fa989e09d139e3c18f836e5c93e72ea13875069595c
private abbrev JBO:=jU 7408145 0x5febf9f05d8f86e3c8870f487b4ddf8707227e
private abbrev JBP:=jU 6392336 0x39bf7c761731d8ac421f93dd61a0d22c
private abbrev JBQ:=uCM 0x2986b2040a11a1c9
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false)->False) (r:known c (follow g i true)->False) (h:known c g):False:=
 (choose h i).elim l r
private def u72:RArray Formula:=(b 43 (b 21 (b 10 (b 5 (b 2 V1G (b 3 yEZ (b 4 (l (q yO2)) (l yO3)))) (b 7 (b 6 Jhs (l (q V1H))) (b 8 (l (o Ji7 (q V1I))) (b 9 yz0 (l (q (a jVb Jg9))))))) (b 15 (b 12 (b 11 (l (q (a jVU Jnf))) (l (q (a (a (a jVU JgB) jVQ) jVT)))) (b 13 (l (o (q (a jVR Jo2)) (q (a (a (a jVR Jgu) (v 6)) jVg)))) (b 14 (l (q (a jVf jVQ))) yFl))) (b 18 (b 16 (l V1J) (b 17 (l (q yOL)) (l (o V1K yOM)))) (b 19 (l V1L) (b 20 (l V1M) (l (o V1N (q yON)))))))) (b 32 (b 26 (b 23 (b 22 Jia (l (q (a (a (a jVW jVy) (v 8)) jVT)))) (b 24 (l (o Jis (q (a (a (a jVx jVa) jVA) jVg)))) (b 25 (l yOO) yF1))) (b 29 (b 27 yF2 (b 28 (l (q (a jVc Jly))) yF3)) (b 30 yyP (b 31 Jle Jhc)))) (b 37 (b 34 (b 33 (l (q yO5)) (l yO6)) (b 35 Jh9 (b 36 (l yO7) yO8))) (b 40 (b 38 JRp (b 39 Jh6 Jj8)) (b 41 (l (q yO9)) (b 42 (l (q yOa)) V1O)))))) (b 65 (b 54 (b 48 (b 45 (b 44 yyQ (l (o yOb V0X))) (b 46 yOc (b 47 (l yOd) (l (q (a jVu jVp)))))) (b 51 (b 49 (l (q V1P)) (b 50 (l yOe) (l V1Q))) (b 52 (l V1R) (b 53 (l yOP) yz3)))) (b 59 (b 56 (b 55 yz4 (l (q (a (a (a jVo (v 4)) (v 9)) (v 1))))) (b 57 yF5 (b 58 JZC (l (q (a jVr JkL)))))) (b 62 (b 60 (l (q V0Y)) (b 61 (l (o (q (a (a jVZ jVL) (v 5))) (q (a (a Jp3 jVk) jVE)))) (l JZD))) (b 63 (l JZE) (b 64 (l yyN) (l (o (q (a (a (a (a Jo4 jVk) jVY) jVD) jVG)) (q (a (a (a (a jVl jVL) (v 4)) jVB) jVJ))))))))) (b 76 (b 70 (b 67 (b 66 (l (o (q (a (a (a (a (a (a (a (a (a (a Jo4 jVA) jVa) Jgh) Jge) jVX) jVF) jVP) Jgc) JgZ) jVN)) (q (a (a (a (a (a (a (a (a (a yCT jVy) Jgi) Jg9) jVm) (v 7)) (v 3)) Jgj) JgP) jVI)))) (l (o (q (a (a (a (a Jov xcf) jVS) Jkj) Jsc)) (q (a (a (a (a jVh xKD) jVl) Jj5) Jso))))) (b 68 (l (o (q (a (a (a (a (a (a xKD jVS) jVa) jVQ) Jge) jVY) yyR)) (q (a (a (a (a (a (a (a jV2 xcf) jVl) jVy) (v 6)) Jg9) (v 4)) yyS)))) (b 69 JjK (l (o (q (a (a (a (a (a (a JPX xKD) jVS) jVz) Jkb) JSc) jVG)) (q (a (a (a (a (a (a Jo5 xcf) jVl) jVu) Jin) Jrq) jVJ))))))) (b 73 (b 71 (l (o (q (a (a (a (a (a yB6 jVS) jVY) jVD) jVi) jVE)) (q (a (a (a (a (a JRg jVl) (v 4)) jVB) jVh) (v 5))))) (b 72 (l (o (q (a (a (a (a (a Jo4 jVE) JSc) jVk) jVJ) jVi)) (q (a (a (a (a (a jVl (v 5)) Jrq) jVL) jVG) jVh)))) (l (o (q (a (a (a (a yEh jVi) jVk) jVE) yOh)) (q (a (a (a (a JgF jVh) jVL) (v 5)) JQy)))))) (b 74 (l (o (q (a (a (a jVh jVY) (v 5)) Jke)) (q (a (a (a Jov (v 4)) jVE) JnN)))) (b 75 (l (o (q (a (a (a (a (a (a (a (a yEh jVy) jVK) jVY) Jar) (v 6)) Jga) (v 8)) Jsc)) (q (a (a (a (a (a (a (a (a JgF jVa) jVq) (v 4)) JfS) jVQ) Jg6) jVA) Jso)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (k 1) xcf) jVQ) jVp) jVU) Jkb) jVr) jVm) jVn) yM1) Jgm) jVP) jVS) jVY) jVe) Jkj) (m 7 jVG)) jVk) Jrf)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a (a JfZ xKD) (v 6)) jVf) jVR) Jin) jVc) jVX) jVZ) JYZ) Jgb) (v 3)) jVl) (v 4)) (v 1)) Jj5) yFa) jVL) Js9)))))))) (b 81 (b 78 (b 77 (l (o (q (a (a (a (a (a (a (a (a (a (a jVO Jge) jVr) jVa) jVP) jVe) JgZ) Jar) Jlf) jVk) jVQ)) (q (a (a (a (a (a (a (a (a (a (a JiO Jg9) jVc) jVy) (v 3)) (v 1)) JgP) JfS) JQz) jVL) (v 6))))) (l (o (q (a (a (a (a jVS jVY) Jar) xnV) jVk)) (q (a (a (a (a Jn5 (v 4)) JfS) xhL) jVL))))) (b 79 (l V0Z) (b 80 (l (o (q (a jVN jVJ)) (q (a Jn6 jVG)))) (l (o (q (a (a (a (a (a (a (a jVQ jVY) jVE) Jar) jVa) jVq) jVA) jVi)) (q (a (a (a (a (a (a (a JjS (v 4)) (v 5)) JfS) jVy) jVK) (v 8)) jVh))))))) (b 84 (b 82 JZB (b 83 (l (o V1S (q (a Jl0 jVG)))) (l (o (q (a (a (a (a (a (a (a (a (a (a JjY (v 8)) jVS) jVy) jVK) jVY) (v 5)) Jj5) jVP) Jke) JfX)) (q (a (a (a (a (a (a (a (a (a (a jVi jVA) jVl) jVa) jVq) (v 4)) jVE) Jkj) (v 3)) JnN) Jck)))))) (b 85 (l (o (q (a (a (a (a (a (a JjY (v 8)) jVk) jVP) jVr) yyR) (v 5))) (q (a (a (a (a (a (a jVi jVA) jVL) (v 3)) jVc) yyS) jVE)))) (b 86 (l (o (q (a (a (a (a (a (a jV3 jVF) jVr) Jlf) Jlj) jVd) (v 5))) (q (a (a (a (a (a (a JRi (v 7)) jVc) JQz) JiZ) jVw) jVE)))) (l (o (q (a Jk6 jVi)) (q (a (v 5) jVh)))))))))))
private theorem ao {c:Context} (h:known c (follow (follow u72.get 60 false) 50 false)):False:=
 Gap74.udp (d 61 (jU 5280518 0x7c81203ccb) (d 62 JA (d 64 (uPp 0x9958590822322d1ecbd73a) (d 4 (uSL 0x4c64688483c6f22f7a15) (uMI 0x4c64688483c6f0077a9))))) h (by decide +kernel)
private def a9:=tree85 d (fun i=>[JA,JB,JC,JD,JE,JF,JG,JH,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JT,JS].getD i JA) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uBA),(uCn),(uQ7),(uCq),(uH4),(uAJ),(uUZ),(uAV),(uB4),(uCG),(uNW),(uAP),(uAL),(uEb),(uJK),(uJ9),(uDc),(uQs),(uD5),(uDx),(uJf),(uKu),(uBL),(uQ9),(uPH),(uF7),(uCM),(uWU),(uRJ),(uKz),(uAo),(uW),(uQW),(uGp),(uBO),(s 4 7 22),(uFv),(s 4 11 21),(s 4 13 20),(uK3),(uAG),(uMv),(uX5),(uN0),(uVn),(uCc),(uAX),(uLG),(uF),(uAk),(uDz),(uAw),(uWk),(uH6),(s 5 10 12),(uFI),(uHO),(uJ),(uSz),(uBr),(uRS),(uBc),(uIe),(uAf),(uWz),(uIC),(uNi),(uSD),(uEh),(uEH),(uOx),(uFA),(uHX),(uDX),(uHe),(uGI),(uCd),(uBW),(uWf),(uYQ),(uPK),(uPx),(uWE),(uS1)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 5 7
private theorem ap {c:Context} (h:known c (follow (follow (follow u72.get 60 false) 50 true) 64 false)):False:=
 Gap74.udp (d 62 JA (d 61 (d 51 JB (d 52 (a9 (n75 ["F~66<V:YR0jE4:D9Ju;#","=KoK#oicD+HyS5NZ2A\\v","SaSj1O?}6XUf=fEU&<Xq","N}tOgi6oQ1Nk*8>0sN#Z","XY#Y;wbe~S_:,_}AO|>L","6bB]Ndh:N^#wfL^e3*uH","z;p*hIySr>ciMlRZRTWH","#[:znTbbsOtihpha9]cw","Fvp~ZSlJ~t&_G)`DNA*x","?4iIM&7=[g9>zQw^VX*I","5q:0rkN'qG#&;m?TNwHB","FpBi`GpplYt.bm\\G06Ih","y:}&8Xtj/eHAUHCn>N}7",",G@3DWSh|%<X62R{XnDN","w}Eeje9^GVsUi\\?ps]ZM","jU[K.'4L:#mg}swsQ"])) (d 17 (uAJ 0x7e9f04ca682aaa4c5cfa68a1023d04446faeda) (d 23 (a9 (n75 ["&+SW}_|_IR$wT39VN}MM","%I[a3s\\%]d?WBH#pdy+|","d+(g2|^8^A`{ZI^=f(f3","HN2B]sz/>0Cd]gLx.bw?","o4,@f_A<5',l$IzMytwe","Z>'nv8/\\.\\s|yi)Y_x2,","U7uEv9[FW1gJ7uI5;wN8","g|q[3YE@9r7S2Mv~f3'c","7kvx.c7RLv~RX}|_FC42","@^}:++784W+dL#pR)j>D","cL+zEr2[~9,;]8UJ:j<O","DIY~K_,T=M``<Cloo\\6r","));7%/o/qRb9|/'B>ey{","[v*FZ5?6H@RTC6:=va1y","mWJL34bk6~Hv2f}*`38n","+C/+^aAGacTOlQ.}P@+v","|`VAQUrlUpnL6=]<V_|_","*&2eJ9'S\\X7}:UJm?WUK","T>:0^(xbn4O9$q;3{3>s","=ScESKg+v\\1P&0R{@9$(","K$tBEFTNm7WalXl(pcZ`","d*FhhLsdgiuQ9$6],]gP",")Pn'ud_$BChm=pLNdQ$o","=M,{MR\\'<<fg=7.E|Vor","/u09>]L_Gw|OGD'[#LZQ","8,CJJ_Gz?[dj{8HIk5>g","Hreu7%#*LxK&dI2]BDB1","KE=`29E:Hxe?R{lB$Wg#","Q4P2gIk::al<>*JAo.=*","HxTb_OXmC9js#zZbkyqQ","tW@qig`wh9#7tF7:0bG6","&k}e=)Xuf@nHFy4#_F>y","Z^Fdnb5LGT:(H>LU\\Q9k","yg9KdK7SJD|Gi7i2q|e\\","3\\'<e>\\b%f_^y5LsFp2|","MJ9W9XrHd2?\\mk[VL&1F","#<8U02?)nsUV]S8lY)(K","hZ[BlcM4_mvX"])) (d 65 JD (d 63 (d 68 JF (d 66 (a9 (n75 ["$+(XoS]'S#thZrIO1p^^","%\\=^V;;byR\\1lZG`^M3h","XU6xF<5G0?LBzhS7yGG4","=+u#ZXQUE*6?Y1zBOe:d","/Zn79(])fru5VR30tk]{","ot9TiuHEGz/aX=9wzfO|","8^8%v3XwU^l.tSfUYHUY","MIuK`yOM6>r~WN`#[O0f","Sr_25oa`H$LP5jT[Mr)b","tu9Z=xC<g&NH@<n}A:){","Fn(K$v%t_rjG%w.e#wR6","Vtr:?ZA36s.ix\\#%NSCU","y()2z[%S0dr.?jcLJ4$V","m73n^uEvQo6d`f{_hkvR","&x>R/B1HVUI^oDVSafz/","k}P>s1Vc|d6UL0\\lm3=f","Q6|SlqS/>^Hn$J\\TX[)}","Xe>yt_7oEE\\c6#Nh('{(","|O@re#b?GfL%`I~<Xw1)","S{<Cep^H^?tAAjf:=|[]","G8gSG+,EVj()0q$jZ+/<","TU{@F$,mfN+tm3OQvF*J","59Z9S|p'42TMq}@x9:Y~","Y,zuli0g3>EZUyVVSWu5","^{QHk?BY5s'$0Mo$56EH","]KV36*iv6{}e)ZF@]S8'","?5>$v\\>`pIW[3|'7][AF","HY&H{/)'.5bCY$FTVyC>","2;I[yW3]*OOtzsfW/h<I","%=(:I}*1XZ&GanWDh}~J",":~M36PqHLOr~pw~cm8KV","<O['|h&`r2m/6Yz[f~#:","P.XC}AY<[:jfR\\#;2X5s",",X%Uf}s#co<FhmG>D[5o","HaS\\rn9cx+D5<wv_l/0e","jbpjqY~{>9Z)UJ;Aux#6","\\WdD=JFaIk?fX[rtr81V","$|5nq8mh\\}k:8Jal#\\9X","@s;t2?gZxmwQ{7]RHVS8","Uo(9az=R>a7Id*,21i=F","hOrM~Sr#t2:0w/6*K,4O",".@q>Wge&wc$"])) (d 15 (jU 6328845 0x56ef89de04cff6e7879e03c7c788d) (d 20 (d 74 (a9 (n75 ["&,.6mHg^]_.Ff4\\`P\\kj","Hl/7g_BP%,bQ:oS]me&B","Ao`mHY}fv8>.dk5*Pm@y","=K5ON,vTbH3M/4+|Ta[d","iiaf7QX;].ck|cZL(k`=","l}z|=HM9HlE5LyA9()x6","HtiJJdZz/|OfJZZn9AiQ","(L~Np/7hohHo(Q|#7u2s","Qyd4TgHt2+gPjP|0Gsaa","Bx<bDPoV%XTXG|$/x'3b","a#5$BUHecTh\\/>uIv\\W3","TMa[pW?XM}`B~0JqtLfx","J|%FWPyR4@%8#b]]}*QW","JL$EK<~:kdP$J@OBmFEr",">j'PEtf,z=;6#Mi:}2J{","\\]F?,|/?|{>D3^&b:RyA","d]4=QDaj{f|KPiu*b%RD","7;d2|V`^}Yc5,ezENnr4","VW=NdAY\\|#o3z$eLo5w^","VB%$v%0_>CGnm?]f3Z31",">PBolHlmINtJ}K?(b*/z","ZW|$/ngBZhv`m0c*;v8I","W0Afk[t$U0u1FI{2j4}&","i2*xT7X8dZE</^;Z`v$5","2AsZ{Eg0s{5=uoBr%D7j","<9AUY:|IaGWi[1V)s~+2",":[VRBVK7&b#Z<d.|sY*u","p*w8w,i+*erEvtJes+R8","cRqeYU%UQh{yo%wkA2\\^","<Ya4gvjlQ@:%k,XGGe`j","5M:d{JA5@k{c(u~Mvqq'","Z/%WpMrx/W`E{fpAzX13","QNJl<1Hj0a8:[C8U2w|Q",":jNv>6A/AT[7pKO<i+~K","t#auY\\MDE>V4/>W\\$iE@","@.1:7t+WzH\\9k,;7PBMp","m`l?%,u1UgU:)%EG$iA_","D.wM5RX4~kB{,_>dDEaO","[CLW+jAJ~fhC^z[(+dVU","<AU(5ln]9$A^j|}G7==`","p#6u|ti<_/l49:)*0<yl","]9\\X[s>*@b</d)]bAO6\\","N7sID|@[8;n>)4@$&||;","C5mXjh(9F^/CH`70OSV)",",ToJ.SEau2Q^I)fz>sz'","uB|[qnl/'W=2_~ySr@Lv","Wm|6k~IFOP$zoMN~0k^u","X+ndsNZ1)p~[pT]BlVmT","U`kw)qg`h\\jAiJs;*;fc","P/\\qUWhB1T90V?jb5(;*","muC%zU(ea;MGCo+:Tz`E","1HZi`NbhvbU\\_@=I8]<\\","i#R=e~g4l4saw;XzTXC=","'&;#dKrQIUwHvO$::bi>","aaA)WDRD)wXikcn,'0j*",".&Vr%_3hW:QiCH9bU9&B","h|M.c1|]bKa:r{WI`CX<","`[:,M#Ak|206j8qIs?:m","|R6l~VH@LsaXyTIA3NiD","T/jYLq~f8>m/yz|S%ND@","IkOX5F=1.zT@0=mhXfsJ","Ac@ODA6A2_GE?CwQqc+q","'Rez85|\\sMKJ?,vwjX0Y","@>fdu~`jc{RA\\g#7)Q.P","$1lodoSs1Wk<5BVjU9fX","qX[QVmy`Ckpr[f&A%Ktm",",BXinw9Jx$0R12(zC0*j","t;Is594)hUKlwrN/:a<%","N>Vu?L8)\\3_UAVUaUdQt","B~gQyTws*T.vXfy1IS/i","14_9,u.'2muk#BV;|rks","VpdKMBdFR?nN^%9\\l3JM","v4h_u`>r4S\\oGU%eEZ%E","e8i<RU[#dARnIc3u23j9",")Rd7bri46(XThOhHFTr#","ur5RwHZL6y3K%065m]ik","ose1.J*}wkZL&@==$lyk","lxY&_Uo6u\\fM[5HE89uB","]jitp]0YQm^9.$d(9r,/","v?[KT1CVM>k\\>;,$1<Uk","d&}o{r"])) (a9 (n75 [",+d@]J&GlTRU0^)]Pz81","j6:Ko2y^BRYCuw.3a8uS","j%f4*f]P.@}e89gI1L0&",">i.N2YUza(zgk.,5Z18B","n/cS>~so#hHrqiksD6>h","VLb{l<B.7lRH%RnZYyP@","U3>%<u8P#:8:@^*Sq)z~","O8pnqkDskwy%r>^J(ol`","SQO{d,l$O}eJ?UBnZg6/","JRi,=)kHk1Wn&oj[[YC/",")D$f&8%O0GJTtb7`aD$5","ZtI1N;`pc+D\\Sp5]wFeB","`wj{4ZW.W`V0[iMYI];X","bmG\\f+{8kE'R=elfR@\\l","(OYKvvX0wt3J;HJ$y'xV","U:XnY(\\T$ziCh:Lz32rD",")bByN_lJP9Dcs|\\H&X@G","&.f{O>Y&g>k#{N0?mh@Y","X@rjkSmdiN~PXET0}Zn.","%ljcpL8bSAxXy~g:Zo/@","+CfIfYglX;ek~&ONy3)J","\\q((VH7F'm6^:e]zqXRt","?|zns),h^So$[9\\#TwBg","u1r`G1;Y@#[t$q<a;R/7","'FLm3V`B]z&ktf#fI`T6","Sp8n)8F[2O?T8A'Hi1\\u","?]3|m.kcGB/W`SJX(T[S","wqW+kq`y78SzWyRx#`i,","t0A':9.6c6s|A]~$x[(F","t@4GBw5`aMTvX=\\qj3wD","xSuHl.a%%HEXuKXylG#[","O&eqWEG>`]mXQrw0|Ai@","@o(x}e`@+H^oP2(*RAfO","U8/MOX<ou>eyF8n'R>W)","Wf^7vdBJ10qpTsd2)4I@","$aw>z%61A@q11l_sEc{6","xwciTbS?@wGGwdeDvXgZ","?vIO}2_:%OsjF_y|,k8[","drF<07&P*wK^]H@P?'z2","O+9wNrTiQ[lW_dM1l12$","<Pb$}0\\k`PD&W3g7LP&}","p1BRQ]3DU1o.Y53:E`#}","mw/I#ARH[Sqo1v=M~d,u","R82+@q'%iVi<9y+,G1P:","]lxri03pdzS|<6FF@:tE","ORY3'%/@i\\}47mKP3#V6","o9+ST}B(;?n#g&uj;//s","(n<+)2yB"]))) (d 12 (a9 (n75 ["NgniT&P1E4lpay9f6bvd","ED9Bk{hacmC+vlz\\}lVL","1z&LONZeLZ5_>Ot9f.j^","5DG+w&id'u/WmISKg@H,","AIEw(;Vhv~:Hoh;;YUCz","O(ept_YYSSu3'}}1hJ,J","/@}c4Bfn=R.BsMVjW0~a","U<p8)aF:a\\R@aHmz3r'&","ne9*0#IyGP{&DitS+raq",";H/FAu@:Pk0y]?&*%N$c","s[Vk=QEhe1[^4(vEtr8?","q`c3QbrgBo+YqOwg3wjr","hBe=S5rY1rEEu{Zi_6^;","Wulxe3mhVCVu}iXK*^g#","FT_BBp,V)lz?3VCxvV.^","<*j]S/WrP'A27+<6#==K","W/{8_5]u';jH)x'g<JdN","yF`5BsT7v*F7o+g_zE2%","{{poKrT+|u2M.Oyi:')K","gPlb+)1_U0Fwc}7yQ$48","=JW4V7%'mzgTk*;YNMA{","CX1TI_]eQXz+[M8[LE~$","U;_/pP7.RkF%hz^?q@}i","[GxUgp#WdNt0@*@BJATu","rJUCd^t[8YfD5$hXScCG","*4dt6=).eQ+Et[bL's3.","am.R3#q+D31KDH:O6#)N","V@EYPysm{ytpd7r[8&:b",".5gvnrNh=q_Ap%5Iuc\\P","$47.$)Ksbf*Ct8q<}?e6","LPj46+B&tVHZqk;2XlKp","'(Lro[yKS*ZB'OK=oH^I","$'LC*es\\lyYPc1.&NKz,","j#x@qVFkr5Jozf=amP%H","S4LPjFR)nhkE\\>jE8U'V","[AE~us:>P;KUU}Cb7/1j","JBjN)+H=]HbgA`Z2%*I6","5bg[E^$/5CH}7id0]cb*","p,rjJzndh#huHy=xY+@K",";rE7&<\\yc^Z7~z|vpGa(","@K1+IXnjO'kk)*'|Eq\\c","uZHmC{*dzZk[Q)F9tD=F","O`MFl3W6:E:GJbQfGRD}","rlrL28&Smf7F(Isjc7z*",")b\\=|93RK7AO^83L7hk[","nl#3q$\\CjYsmowm$vx42","16VD,HQ=|2,js[69s*/P","Sn'(;)Ir:]ciVxJ,?`6L","vY;g37#~jQNXPG`ZTXKF","uZ?tNsuvXy0*a>RGy@y6","PdQp;//B:QzGhfCTrQco","B$nE8l.3=SK6dUz70Mm2","l6F_D@vX1aqMVExaB}ld","7Q]h,^4sm}I_CK2t5'}l","co9$E8%D3MLd`vTf{dBX","dm*?/q`j#X|UQ^`Gzl[~","dcd2s1U')r6uvdy~4PrU","xQ0:^kwwt\\Wre)]@Xew2","w\\p981eJ_LvS*\\Mp>tJ#","2qLW,X[v=v`(Zgrq,~n'","lFazkN?WzrN~a|$8rx]|","95Bw0:E5yR9#;I0dS}>p",")f4W>L)kL_`}Rt1g|$\\K","2Wo^Z_S\\wD5`R#goH~[E","}k@OhP%s4}gLYaNhC''e","OE/OYW{:i][+`}s6lAeg","d$Y2TO(f1n~~V(>czP|,","E\\>4T4Es%AOP8'@E|T:q","X`yYrS82<d5.,X)IuZ:Z","v+8:O6jF[qiK]25Ht/iv","7w3hAXfndZ2nlSPNA`@$","qdrKnozi2u2;xZPRUxws","7]3TW?rafmT|\\K^`=0t&","^~]C_QK4{0ApxDTx)e2v","Wbt`1&b98KnV[S6p?,nz","wawVpk;"])) (uOx 0xe1c14ac20125688586490908430e1)))))) (a9 (n75 ["&IxO2<+5l=p#|.3[&S;'","tXy;mPkwg@3I7XbZrq4J","b@\\;iuBq[2uIOw>:krxs",">ue2p#CO%o@RIE2;x=yZ","=t_OMH99b`yuKd@9b$~E","%UhQ52w7S#=,MLsR]cGG","w0H1fxPm)JuQ|9W/@Pi;","uz_<4(Z*n(Cp={Q&&QWd","vH<iIS<1f,}m^9;I@XqD","DW|pNQ<Cc@:px)MInmg.","6aT'X[UGUbS|9p9g[z`@","9z(HpVe#uN&\\X[bfkaR3","<UQ~0(?\\C(/>2Y%3xT|%","JF6rAMZ1a\\dhj]V;erq*","0X&UJ19lwwoy[h3_vg|r","C_Sw6H3Tc~(p+j\\l`n7H","]p1OTvlI`+D|AEPQsph]","#'Z7Xly4*|`szkq$x3VY","2Bs[9nwIpH9oJlvNw)qz","}_z2:?N~Tx}vca^p6?*W","28C_(F)XNA[.V+<|5c=V","FTWxC(b9<cN8L~;h2U[D","/@EMT)Z~|3O9[ui[ib8h","et|36s/DHG{jDo.;j}>7","jKG8w]g[>:~"])))))))) (a9 (n75 ["%OrX|`YOQRrgzwCQUXNu","5g_VAb%KMo)OaxEP1ib>","4G}$A$)Zs@KkJh/E~&tu","8fq7D45+0RXHK3_h?@z)","I&Yf2SEstDuFT69NL(d6","J)<o5grdh4Y%M}fbzPZs",",'|%CNKgn/{)W)0YyLRd","1Yp)ExaX$3.Bk^qq1)0&","UqfBn0{P'Kn`3p^WZ,4E","['h;c5QoBu4CNILW:Wtd","bd/IYCu?Ka%%<P>n+%KQ","mSZiFFPFiRi"])))) h (by decide +kernel)
private theorem aq {c:Context} (h:known c (follow (follow (follow (follow u72.get 60 false) 50 true) 64 true) 51 false)):False:=
 Gap74.udp (d 61 JB (d 62 JA (d 4 (uSL 0x26323442487722f7a15) (uMI 0x2632344248770077a9)))) h (by decide +kernel)
private def ai:=tree85 d (fun i=>[JF,JA,JU,JC,JV,JW,JX,JO,JY,JZ,Ja,Jb,JD,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jk,Jl,Jm,Jn,Jo,Jp,Jq,Jr,Js,Jt,Ju,Jv,Jw].getD i JF) (fun i=>[(uDp),(uRS),(uXO),(uRW),(s 3 12 26),(uMZ),(uVn),(uBL),(uID),(uAP),(uIE),(uH2),(uBr),(uML),((fun t=>jU (t%268435456) (t >>> 28))),(uFy),(uDz),(uE4),(uJt),(uEz),(uCY),(uDX),(uAo),(uJ),(uZw),(uKF),(uDs),(uX9),(uDL),(uKQ),(uGn),(uIt),(uGR),(uER),(uOj),(uWt),(uQ7),(uV2),(uGG),(uS),(uPU),(uQl),(uPH),(uMj),(uAe),(uWz),(uWp),(uad),(uKR),(uBi),(uUq),(uFv),(uM0),(uF),(uTR),(uFa),(uD5),(uCI),(uGH),(uCU),(uDR),(uE0),(uYz),(uGI),(uDC),(uOh),(uCx),(uNH),(uCA),(uKJ),(uGP),(uI6),(uWk),(uI5),(uEX),(uJF),(uWE),(uQk)].getD i (uDp)) (uDp) 7 6 7
private theorem av {c:Context} (h:known c (follow (follow (follow (follow (follow u72.get 60 false) 50 true) 64 true) 51 true) 80 false)):False:=
 Gap74.udp (d 68 JF (d 62 JA (d 81 JU (d 63 (d 20 (d 23 JC (d 78 (ai (n75 ["'q;xxrWj]^H$GOi1tfSO","CSHb%uCGo$:T{Z~,9kCV","'GlF)jAaYl?Z2~\\4Y~zM","hhHQQ`#:=1We)`y5JVRR","RAP56HK6b_iPz0zsl<FS","94b}GeqQ&ve@x@UU69Zt","Y<~eC.l`eHRXpa[to2\\W","8^3:v^;X0QB_Q.JL2YKv","ZXq)\\JDs$ja$H|*<.<=R","(|SBNtx)x4h(~S<;}_fB","L1m.JYQJ8(|<9+?dOHw+",")52/KOQ~*9NsalVlc&'d",">'(g^#jY.wg19]>tE~cJ","mQZ9NsBr.(LTALovW24k","_#4e<>:Zw1=$Qq5{<t\\=","Mop<M.7rU;_g`,O]eZF'",")BTOdzaT*]xeCZb\\71.n","UNg'$Pg$e5HU@na,,Ju/",",,Gb/[.G~jX9)NFOX}j\\","~G4<sAvEngM'y17e?WW&","av:'~#`W,}Eese#<j/78","qVV^<wtXUZM#cq.#BhMx",")nfP)['e|bx9`~b%OR6?","Cei`IW88kcoMeR;S@2MQ",")V(<^&L*OT%?gOQRrUJ5","Y_5GPW(Kyw>*#U~`oTrd","a@W&bR^E.)#mU,wprlNF","mX;@=a$(;qlQFZUUHHJ<","of4#HK8TA(e^eyYcH?c6","y:[(Myo1u%h^2=?IRgSp","thfNhcBC72)pN?$YD9q+","=,BX$)T|W78,&)Tw;)ty","(qgOJ*:K@.8Z22@xM=q0","0E\\xolg07?|$DD&r?Iis","=l)W<)r^^LSIvpGld%l7","Py6\\TgZIZ*X@G3mfDUEK","RYSGI[C%T)_Pk/^qYksu","40CkDaT\\n%Dj~;dl'la1","_C7XU`S]%}BtiO%.fUAE","(PPP3}J)*094{\\SLuA^B","3OO318[2Z8Q5m`A+:`\\#","y&_&iEWg,(fLaPxrD}yZ","kRS`E*wp9mv<&eoDLZcO","n~?}E?yQgTa?D.'u<]D>","{%%Vd7B(]1M6X:t`JU&`","#Nbs+/~}O6wesRn;?D8F",")[5o%ubU|XEzS8\\k<e{=","#]UNRw5fP<wb({{MwSA~","^|,ZntRu:c<[e55C9UnQ","wi>^\\i:t&$<pt%eGtY:/","Qa=IrF)h35=lNR46,]?`","k'r[bo?H$|KadzT@9.)C","O1J5BY14Y}uxge{;OuRu","UN_b1j];z8}s0Xd>yd@<","vf1w>fE*i^('{kaVWtxE","oMhPhpG7lJC`~i$loO%u","8ZNB#p?\\=xBqWQUSWn.E","l&YQwaT8R;71VGV10pzt",";=fQM$aIdT>}>h^~NOM5","89f@BMApbiUcSN9[II4'","S`FK3h1yV}|(<Z9.bv$H","oa3'EuQ.2[i\\_chsX'(7","Q?tCtH+<Mj~bf$ML6hSl","A%V06SG\\?D'E%CakHL{D","fO1r{s3LzU#zpGwEM00L",">`&*QZLh~1tpcO7&[YHA","_#&pmm[:oI*RFd,=spdS","d`@yI%bb<Rr:\\Q~OP459","VO_Hk'5Sczi@5>GWC{b}","IabX5Ud;Jq?kKA2Z0d_(","aUjI/;>;*>}D*.2BK5i2","0b`U:+k0}6(yrEqn}E/f","Z*/wuV_(e,"])) (d 65 JD (d 85 (ai (n75 ["xTy<Rh]?MYu,p@<8hAl","N<M)0)4AK)dg\\C.dD5q","PSH{HlRJ6myJ2\\onIqx","_}dvgFappWKQ&2j:>)A","Lx$PtMsOIp|FLuNkGOB","Sk>qBk)6T#DB&1:23Lq","L?B`G\\[P$MlGYT7{Uun","{_/}E/;VK=tie*53SD\\",".1Mdx9eVy+GFpp,9&iG","V;K{`6.F]H_w,c`(oz)","+cuSyU44d`R&9&w^T;e","v<4mz1gv9K.h7K<Oa`f","P&dfM~2XE^z?SX+Vk~z","L|nWq;tiM#gt[Lg\\XOC","pZOKg0?/{&zOIt`7R3R","N8&OwAmfiWDWbgI]75R","@r[XlFIJ)*^6^|P)czN"])) (d 76 (ai (n75 [")+K@.;]gJC@Wvm@H^s/]","NTZ(LSH5<,?:EbF690pJ","^A^s/rE[b+u,Q|AC|A<_","f(U@w9r%}a|S7Q2XU=JF","'nTmGV|o~}l`ye_bziq(","Z]H,cNe:B845`]|96#=J","Ga:wDEyz;)T`DOm`}o9Y","859Tt%K;i94J:b]+{$w?","+UrM3@aE@(hK15aK?r@2","0y[:c]:hv2pxG</U<sWy","BZ<llz,Gs%_%q_9PR,55","T%:Dj/zdt8Cl>v#nD^UD","}_m9>I)T4Gk0bP@Wki]x","Z:?)aTdnXeS%;BQQ[#u=","@Go>t0_}K8\\{+ACKc9wr","0q+r2I@$_:;*?oD0rB~P","73'3(r[(?M)aGhIaMS[[","Q,Jc/+OLL$&'RyEl(R=(","+5\\<iXx#D4?xZ?8~Vcoq","/y+SyWnrI.,f&VHkm`:4","P>Bn,ua>PQ8x/m9m5^i(","MK}\\Q^hRJ_:3'bA+FV[v","_)v#Jw<n=Ic;h`F{.(a<","blW[Nc2D_%Elr2MU3HKG","J+K,LBRMYS{RXsbM`))u","u)`qs^xjYPND*Q(20}IU",")J>?nricRqQ8zB_:{%c$","lLj86>To`y)A#^EL_as:","/{,gxbq5h?;+)GWgM#h0","o;4|Ee21J>q\\aJ<WC\\&A","lD5V\\P:mg9i*Dcuv;I4L","g`\\fo+6e7@Mi}%rVy^I9","6{h*wm=&ygL4r8w~Hki5","a%rX?KuR~;|.&v8rLR;8","sjVNiU[\\Pp<r>Bj{>cXv","SsCf>6ZqKHw(}Buw1i,r","|TFB^?D0Vy40m_'5U&d9","LJs]H:v@RU;N)bN},_{R","c'dQ2&Q[CoEO9E^1zJyT","sZa<O3W>=BeLV5Ff@$p$","eLT;tT7j^@ipRD[<[e0(","&Oa]@8gZ1N+ooW5r$(b*","x,eGD_w<c6@V@c&U3g?0","YyEub7U&sf_f4WZMhA^`","#.yFl(UZ|Q_F&3KtgBD3","9B/1^Lbr\\]pNaNjz|}~g","g,$=okk3i^Pq/x7q,K,z","h0}qhvF??H6xL3H&O9XK","P_}|)X9@F5[tHW8:\\Elb","ZJ^{9]m+DxZ9Wv=txLYx","<,=iPoM>aX4;5MKGW`r)","az(rs#?]mG2ji??5er5J","N|IuYE_cL$bCJ/*Ul\\kX","R>y{I[N&I`PU$X{.z?CS","B%l%raKun~1%5::ui)6A","8X0/`ZP^5hjbXv6(3.P9","G[#C?g{Z6ROI4j:`x}Wz","qLf^6GE5`a;6@b0STwbT","`3zF~Bko1:f|T8Y7Oxgg","^`5^VPj^\\#ads3a<tMJG","CI$$S}_3U[j,&='_dTl8","|_I4|@qk}cIUy'Dv|P#7","xYH5f;]n7JPEEQ[<4Q<y","9CQ{a/Y,~&Y50E([X_n?","{gJ$kyH8Ax88b9'Z$gxT","&7ctD/m$NbtT%g]7?.H{","cS;tZhyRWk1qea5G>qxM","%c%8LZ;lss~)fpY|Q'h[","eoepi*2H6bX=p2a[bQg;","csv6*>UN\\LU.i:?},S\\U","Ou{.G5v[p;^IX[Fn:I^J",">;@tvr3kl[frb~AMy5&:","(gMF}aR=9:=oC?C*x.~l","`Y0:[2wXrqw50Da.9;%y","YsH7V]`Up)7kaGig+uxB","'sijvM{f`{'a6#L.hr[7","`KPQqc*Ik#nRo$kAEs7U","b/>UpCZRuwOxS9fEB/G2","L%v)~S]u9$fjI[orc|Bq",";cf%V0^%[=E_7xd=_yh|",":5T`h4bB{y>xbDW6R+&}","OK|M8h<oG<NUqj]6rm|n","DK*\\Q.j(EP\\]H$xthy_*","'<RRm|POEa)kG}ekePkB","6"])) (ai (n75 ["0;^IfUCChyp*Z&U|Ei'8","D[l1&Np?UqF@.sv?g[N:","omIs,(Orch^eDDmNnVvw","J/?=Bp%}oN'h1/j;@h(o","Pt^%Ra873U'kXf:68TK@","Kk_<,>'KYEd,cAl{;X@%","9Zo`@?eGdnsdJ[NV/Cp&","@&0jrp2,6ERtjsS1A#`x","bW|E$CFo2,xmFaI0iO*]","ez|zOE@qm]$YIdy%S`Ln","Ille:H#F1B=`&7|bgZGz","o#bea:QS%0~Qj/9=Dx=@","58:}27OYIV+<GJ]Kh0aw","k~QRZNARIwhXoxnTF9[O",")$Qw1xr5]/Sf@#ZpC$gl","y1L5#=VSORW|&4UW:Col","0\\Od2woV%_tL$W|h^4vI","Nc+/<lG=QYG:]yl_O'P%","W`&l_VMT47W8W561jM|#","hCWsdGbh<ZOIofy$~u4Z","M$}L0:rvKUUDjb}4]1%E","#?oApqSWSG4Ieb:bJ3k$","$vNz{(d)06wSZ#'@e*\\q","j7n0Fj3:lydPyl7%i`$o","iEH_Yf9BYq}~uNI]K8s`","GE*sMxj(\\o&@(dTf0:~%","jD5rI)TB7W[YygTc.`C.","B8ZrMHS0MG.aXzB^<<}F","i@74^pgyT*nFfOP=ysp;","WhH<y2{.q|/@IzhBFkUe","1*V&o)[,fo'GL2<jfKF+","N.,V3riX$Yl&.zST_K/N","~~KA;`o=.:+;~S\\Q9Tk}","qNFTk520jLzo1dV~?.ZL","b06VARY'~D>}g3u`I$'>","[\\[pdm=B}4[u$znJzv[+","=FZ(7F{s(xuLcB]hf;(}","XR]){N:M))f2ChbLB=yr","*[^gD1g,8Su*j5'AXp6u","Q/X4b?dqiTGnXDTXNMY)","#AFU<(W~*0$70YY|5W>o","gu3lQ8PDBtP6w3}*ijo?","{)({>"]))))))) (d 23 JC (d 52 (ai (n75 ["$tIcEeabV>gg{:;]2635","P38q&LR:6{HHwP_:~eAV","B.4\\zKCq*M,1WfEnh?|e","|pF3.|Y?nSAl1{9R>%1x","\\Naj4d9e5/c'l/4_+XId","WCt$&tvq],7mm>,_b`Z)","#NB39?yDRya.j<%.4Mz[","PSg&yg@@^U?5th^pvi|:","xzt'Eg5TOKn}64i8\\6Ux","3s&_.skfAY|MPVuDJ>jZ","3$s>()JraslPqXWv'VOF",":(*WX4M;:T/%@f5+>(7u","tC~vw'2#wd}\\N.oKLeU%",".y5~q+Q[)vSX>8n}#C@M","~bl42gqE.o5NB00xmAXo","&zkhskjO9*$sC2sI0;1X","0{bYppF?/t8piNO4>vuX","9vi0Xz8eM^~BD\\U}f2q8","aw)V3EtiL792|Blki]uW","Ym'dpf/D~{FOHZ@y[(7J","^G3?t=}llzC|9t_:2w)>","WIar>H9<tGt)B\\vZ]Utk","D#%d)5PcQH7aX7_+L>@F","@]t$u6~3f<(T.wvO51(f","p3PzCnKc3S'v<64BPUN%","6g,+H(`_AK\\&aM>H$Tuq","`2\\Px2CzR6HJYYDu/GPq","'@n9z5(;_oV3kwigE=ZW",">1C}NFap4NR<+h2G#ie,","NfE1Co;'4`|7^B6,J]V;","{PlW/i`%Jx\\T0Z<W^>A0",".Y%d8q2/n~tq~1[DX*f%","H'd*iPT~#,KPOd=`33i3","^ywjbCbRta;H]A@Z/>B&","G'XIT%?Qx12v`ev5*~^C","^H*@/E%5Mf2ni/^=M)T{","[w@)J/}$u<rkTgmc0Bx?","k,ddiw;]4Q`,"])) (ai (n75 ["$Hfu\\xjvD~BJ4[%4,Kik","MH`WBZpL/gX\\#M/O2HW:","~u5Of*WYAM0n67(b?5b$","%kz.(G^mUC:3r0_8X]%5","q`C'IvP`)VqNISAo)N.Q","_|OdX6tz=9Sm$scuer@N","NWPF5/v4'5+q@J*NoyQ&","l]}[o%~ft(}LQ&O_E<Be","85ts'^ysV)2c5/z&D94e","IrFr6@pE+}UBF,NHmOU$","B|$jd_:2HlMbPjlg?ReS","5*qW.5I8Ew;$;9E$ZCs)","iCZ%{Y;gpkj%{E$$:zsS","[Xe_D0/^x[Cdi#GaG5_N",",LZHL,3j|VSVLwfD:AqU","0@kFE(H/FS0F:_gr&ZB[","R^5O4D|%uP&h5NZ)HwhZ","8]7o|<QwHq@f+a?qY?C*","X>,.4y4}(~KRty)?${tk","t+yn%T*ay.fh5TV#q`"]))))) (ai (n75 ["$_lIWv5(X>?~|Y{(}O}/","2o<Xs]:$ei6gO=wl)IS'",".7Xir1CCIc#B=O'}R<lf","\\%)4~<TT^jKFKx6Gj[Ky","0`CK\\A^Pf}_{x@*&YL^w","p_~~(sb6;@'](lIgxGja","0kcPiV^?*\\gMDE?n)YbW","LT#;0;q^Mz.qfGu\\]EW:","2y`)@TE6b7%]bHSW8xC[","?MA.ce)o_5jUi;<zx4SH","^Om*4xKD9T9u~o;nS\\[L",";OT>[Ec,O#<a],(*;h/2","/bMr9`Rp&()<X?@SoG^~","FV{M4mDN8kf7}Zi^yHD3",":Km=sQhb;&ksXO9{'{<w","j\\OaU]y>%l:lhrLRMi:E","ze}cue_e:5,b7<Pb32e;","%,Be:*V`meisp6P`P;4p","=lXR<GVzAPRa&|nn.@s7","'/6_;=V(mkTL|Wi^Zi5p","{u51Jy_~>,W4L~u<7#`F","L^H#VWwVliCgcP/I8'2y","zAAyIlus0Cy\\Af&yx??=","PT2eB0A@@mHHxEA#"])))))) h (by decide +kernel)
private def a7:=tree85 d (fun i=>[JU,JF,JA,JV,Jx,Jh,JW,Jr,Jy,JC,Jz,JO,J0,Js,Ji,Jt,Ju,J1,J2,Jk,Jv,J3,Jb,J4,Jd,JY,Jg,Jc,Jw,Jj,J5,J6,Jm,Jf,J7,Jl,J8].getD i JU) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uA3),(uJ5),(uWg),(uLG),(uXD),(uH6),(uCq),(uIr),(uHq),(uKE),(uB5),(uPH),(uRT),(uNP),(uAt),(uCm),(uFk),(uTC),(uGD),(uCA),(uO2),(uIp),(uXP),(uH5),(uWB),(uWd),(uFh),(uEW),(uE5),(uAL),(uBQ),(uOh),(uHw),(uE6),(uCc),(uJv),(uNZ),(uQR),(uZe),(uWk),(uP7),(uSv),(uGO),(uIO),(uT9),(uF),(uaV),(uLv),(uCJ),(uJl),(uDR),(uEb),(uPK),(uS),(uAD),(uLR),(uMf),(uM0),(uJB),(s 4 11 24),(uAV),(uC8),(uSK),(uAJ),(uAG),(uDt),(uE8),(uHX),(uBJ),(uW2),(uD5),(ua0),(uKQ),(uHg),(uGI),(uBX),(uAX),(uSj),(uJK),(uCX),(uGX),(uWz),(uS4),(uAd),(uWe),(uIn),(uB4),(uDW),(uMG),(uJi),(uCW),(uCC),(uTB),(uDy),(uMy),(uML),(uOL),(uCG),(uEH),(uXK),(uVB),(uCY)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 7
private theorem aw {c:Context} (h:known c (follow (follow (follow (follow (follow u72.get 60 false) 50 true) 64 true) 51 true) 80 true)):False:=
 Gap74.udp (d 81 JU (d 75 (d 68 JF (d 62 JA (d 61 (d 20 (a7 (n75 ["1i<fJF|\\>b.%EJWNZeup","FHV/Od.Yp.Y[@aG#Dg&k","x]:6&x{4.tB*g$%2HJ[g","d|W%l0.qbRRhIOOYGEFJ","FdS~#X_N}6ZYtZ}BR]@0","t(fx|o_)7]q&=\\pq8MBW","jnOln_y6h|]xmwX];~6{","@6)9khg|XB$KNhxt`#vv","i)>M|kcNtn<:Rd[8}c<b","0ZdKQ>DYr$^*89zz(zA0","cmhal'%~RoC6cV7qohS}","OfDhlZ\\Lg~ZH<X>UtVVh","$;vpG}j.6.9p^jb+=#zW","KU0}H>AW*?:0mCAUYt#f","||?FB~plBC_'H6&z'GuJ","w5rBTySe(t1:{m*9O4o%","d0Jal@~]oxf<rS\\YW:L5","[Q*]/S+v'mZbQt55H5Nt","_^[vtlx:0`bOc%/C({Ry","yih/QB;:'Gx{aXWw8I\\i","#`8T0cP_WAdEi;=$%kaq","`&)cRTc~<?[xawMX(7rT","FXeoVpT^5CL>F\\zUB4/k","B)HKWy|Xnd*H9EQ,QLQ'","|#u3Xe.8P2bL~6WC[G$+","r4CHonAq$3oIdzOZT7uK","90NkV(6hB[4fWq9Jq/:T","I|GR&e$pAtnMN{]o,38=","_dk}qVyX*;wgRA#5j9]N","$'lwlFL?\\;:ZhX]$/{CF","z'_~q+[>4?LAa\\fq)eRW","ospvr$K5}@LkaHX1vxLL","*N.BBiEBg<Sx\\CKErhA"])) (a7 (n75 ["<>P<n=>h3_][wZA>I2<9","s8;D(O2%}e~0]Fh1[4%j","sGBB*~.mRpg[n@lJO,oG",";mZsY~=0~,~`6d$J)tBt","_6QD%xD?c2qcHRbV&`zP","deb=}VBVbFyniH50m|e@","zAvz.1BL_FLhnAq&vevM","gt*96@o+dVO$P7pWC/2Z","/{p2.+I&]&n+%wSh'~E[",";G$O5Sf2g7JavWTmF2q'","un;^,gE&gHU.U~8Y=xv/","`][hlkZTl`?fg'}Lq6$\\","1IC|x#5_'0&(~9JN>n$>","YgRp0%Xl[PgcVJt(hW'_","&iPlqQMHsPmn~~,(LB<w","/=4hp(l1?$f[KDJ]3ruP","9{Z*2;`X>@c`y2\\|=+Gc","A^.+=/B\\aauV=X|A:(~A","%RaTxvL\\1^s>^5R*}^vV","z9NI_YFCFRfu*yB5hTab","T#kj)'?7NWW/~BBz/U`U","&X7)FE*D$7YI+4q3Crz0","2cquSh,Ns_,Lqme(H*M5","{MRMWL[#R|Ixe4a'5_YW","xgDv4u+VJZ88@7gOfI~M","?xq,B/%~,3$Gswh\\OB(f","ES\\CG6J=Gau,;>n5KG~8","xO`ED;0DgLPa3Xw/jdfO","#l2;D:),EhK)`i@=q+\\1","\\+F]S+NicWXrsAj`8sC|","wivi$a{a&Y%pBECto,#W","S9xmPn:2Xvpy(2qo;xOU","<AT*+c\\8xBIH/ZU$&tK1","x=#2Z(#4b3QK95Rl_<=?","Gr&FL$,>90D=f+5d.)PW","J$%jd@i=Z/~e$XdoG8c'","Og9R}q>((1IWXPJIo:he","u>`VnU'qv6qEfO|E,#o:","{M(|GexzCZT++eX3If2i","9PVxus_S;c:.C,JQiQOo","O%ZGf}5u<{3`<5ur{fOM","ChUNl5=.rNL/w}G%Bg)M","b`a\\Q/3H_1t]fAoH^mUA",":v.U#4&X,]o#Nl}Pi82#","Xrya>'\\R#)b#g8wV~r7f","cy(\\W%+p]L|L/_SG'8g0",":~S@uXwW'<5CKWCX?#g/","Bb^$)1qGdd/5vWm,<$,\\","n#}\\L4|]7CByE#NR|E4&","\\(\\l]{#a@^|O+Zq;|%*^","/[ltJ[6Dw|[9]h1m$nMv","'1;?KHA(4wrM1s.l(D36","\\nh0A@Ka\\U).gEo^>@,8","<8Sh_.#"]))) (a7 (n75 [".FXc]gKI`zw@|==B_J81","[RPc0zdniP~plD)iP5``","?}Km',s[PMpR\\S5WCXj]",")Q/'F1uTG|3^jc\\6galP","+h||j#JlK.ON^9DCU.(u","6((]Df<Fmm`?PRcOZ01.","ztI@%uE8$LlcRp/}&f9z","y'W2(Oi^F67r?6HVWld.","jx\\J}nNZLc]~j}9aa?2(","&]7v[&xco+f_76;FM)_l","Mb[f%gDK#:g%zebWiTh0","uxk]\\_9M^.yFsga0XeT2","kBZ8ShR030sk\\g65iI0+","K#4oSeLE$[UHm@VhGW@M","zej)>0GZU`U'_8L@mlv<","+K9l\\(@IVi{mLAExVH'I","z^^mwf%p?trLGa(i9mSG","h+RSPK_7IPbT1w76deNR","P~]Gq`MA$e:GmBrcdeU_","Z?LdlC%nOI+|tK8Y}hZ/","*F\\9pmB92*;boN;UF\\cS","@[ED]4US)_i`il+>t<@@","/FaDC.6bf2B2AyhO~#`+","TGsj'e$f*W&{BWJRDvr`","|\\J8w#x^#8B5xs\\Qdcfz","BLTi<YCd]F7Wqml2i*oe","T,LD{fK|9WAw@)]+N#D%","^aWG2nc5vHQiINqg@Ksb","(aPBuh7z3.rOcqL.UcHy","&O6xd'vSfY6B$O7[`BG\\","&aIS`t7z`kq)*(W(Uu`^","\\r1K0<Z*g(BtO_rezRId","IU:yhl3Ojfb,9P+pF&/I","$yLD?8`BY')@4;'L;6Q?","@bN<x+cToC7uir.&/EK6",">K/Bi'&n6LL:dEAobx4L","bg_>m2QI3~lQ3Y(;:XM+","MH5<&),*L;YeUh8iLEms","`dq#18_@M(|)%9+GJ?nd","5J5vDkIdHU$xLLtI'7$b","<1lAjJp4y{hAj4J5r>T3","4{f,T%15M9Y|)fXod7vW","~;UF7uJ@|~=`;6"]))))) (d 68 JF (d 78 (d 62 JA (d 61 (d 20 (a7 (n75 ["%+LiT9tHD%Nf4?Di|53U",";GHFk>%V0#O;hZ<^RZJ4","~%_\\F$`}ReFk}8D7o5hK","@9JjfKGg]3UBKM&:x]_M","C\\_+Y%s+|`~9Jm'yd4/j","{zgUCIIi0X7(92WkIW_,","2JxOJ)6$]\\qdcX2#r.MG","Ivun_0jt%[GZ8mF8FE.W","5~}\\y<f|.,%MF8xjgQ[w","^~5fW|LB(>LC*9F<?~Ev","<]3*P)eC^?E.{:J4U6k8","_v@HR@CM(gUHqzE1*D7Y","T/<jt6<}>q\\o*mP8#@9M","NG^SN?%rzk,)Rxvv?HLg",">egqep{v5K*@1.ud?CPM","M6AjSNs8Zh~MW.#m>q2b","hE{~ug4e+YMO(*|`}g+J","yati7]9^/`H)]m|Bo\\q+","_jC*d0Xo(b^S`HO$]+sz","Ey~[~A_C~j)cuC5.;Zi=","{)foB}Rnw&T80C`7S5P8","ERKgh_X6IY}AI46ATr$q","Vco\\2S(|6MRmQp2^0{.7","aYJy&{Sw:@B*aWXOG;Rg","b;3<<:MM#*|0iPDI/e#Q","r`R3@e?9g;#A*c>v4B$>","GPXiR}9e`I2^z7yHpr*'","~:wo9fb+Il?p9tbKqfU_","~i&E{dWO9X%C+K$(g~%2","AjKQoB}F~Hzu\\~/LW}o~","BhGi1;pF?AI,|r4wv3x]","H_H*`{2xYt[$ne3?Zy4V","b?ZIRJQyk<{<Air%q?i9","/\\B&[x#09b^#}%2k}@gK","3k[(p\\oWB[iR:g&(k.1G","[bUjoi:7k:yy?g'0F21?","U`F:Cp,#@=sEJMp5Ci=.","Egn:KB8rFU\\"])) (a7 (n75 ["MW::xW^_@+abccvNxi$^","~J<?UJD'bQ]~,`jOFnIN","sCA/(NgvdmN6)K$FsaUP","#pJ+Bm~:)SGh;QUsou%o","^.o?NTDcV[rVSeE^;xi{","pS;Vk_4y_r$'\\#bTY}Kn","cC41H6<~x'w:~BtL~prE","wz(.QR_jXVXz[Uy=/)~t","PUK%(``lInr`GDzVI4AZ",":2kKD*|A@Mv/^FhwUvfb","<f.8]z_BeAX)[OSRwAum","p<1KQ=KQOa4[5X$=<hhM","<qz|Db>92(|5B.nMxU1)","l[fx|.cnme:stoyu{R#~","DPd0''?`{r%#[<)%f`;J","Kw$'qely6N'Zm>|o&5,k","U,5<jy{&H4V`t&BdMF%K","45Vj^F]h?_U2LT:X}%pX","d`lyQJez%ug{L\\]\\DsH.","XhnoFf(*rfcN:DcKhFI7","zhVhc|D>CCi%['}M)yM@","7JQRmg[Wpbb.y^sv^OTA","PpVadMxUs601~jkKQ7+]","5hgEJ<prIL\\T\\F|,7|7|","^0;ekrqDSuZ+rWAd3IgU","mvNx4^J=b&aYlr7r@crP","u5&dCKqW?Kgzf.kF4K>_","G&cKWgKRK_{OYH1fhWD0","&Vu8D8J1C<V<m0~.|WF(","UmaURv,Tj_#Yrw_ow4An","rbn%i}2Y@r{Y$DZ;l,E~","@\\`dw,WvLW+DcAEUCu9N","Td+q`E>Fc@m5N+{Tfe^e","O~d&Tjy7JLQb1Njw3W\\[","^y%Q?6[PtWeCgdVZJ$Vq","^&|/A(gqf[U"]))) (a7 (n75 [")EH;Dr$;jWAmtdsM^eKW","F``&/jU[oDgEp5hq<t^}","='`ZU>Ig/5^UI%}s/Gtd","Y.jy/hc''p#Xj_U:k/qL","Oe;}QZhkmaH40120{L:n","@.$|M#lUYVrhDW<TcLjO","oC?)D913r3^dNf)#cQRE","?mn4pYc`\\AwC.$2d\\}J#","CeQLRf}1Me`aQOK%zECM","<+Te$%e\\sI/ERR=Zdw`=","<7Yfj]\\@6%D`{"])))) (d 73 (d 62 JA (d 4 (a7 (n75 ["/SA$Cz4}jjexG,<u0\\g\\","^%62^Bb+`FRXO6MF1Jn9","`ujv0I,Vvrm{#{ew=B/7","3Au9%:V#rmxOD}yHl9D'","f'MH(}`UggOQjIM~ZAYC","gy8[Mad,]S\\?kc?\\SbhJ","#cv4prA_xdYsKJw}T(]i","tBd/4<2u5jAqhx.h,}'E","?t1~O4`cyk$b1FR42p.n","?`{egb(ZdqU?M)eHuGhD","o$A`V/I%o`J|r,:)hC8'","(XXM$fJfv<&uj:xpbmg6","Zb{M/ndp:UB:kP,N2`vL","]`28'aSsbpI^4IqyLu'u","9j$6de1j#2J+Wrh]av2a","p^gHTWqiy4a.qjF+(4tY","Jbo~pzR3VLv2tYHwMX@+","e)@sTKR9tZqDYFP+~XW4","~I$NV&PW8i8~cn`*`vn/",",?g.>Z{pq,9DqglYmqx@",",E/,.]f`*XXI>6>3ki%X","Hy<a({45S7dQGALB;AhD","T50/a@4w>HSy@|$3{BT(","PL&BSL/+5Aq0#+&EJ{,Z","v=(Do5Km[@Niz<]91Eoi","AMMj^6b<O.GV@%lT.@Jf","ob|D^WUOl%PhF`[r|r`6","HN;:m6#],F`z.OcXf\\lz",";R(**xkqMlaj?8t;*|LP","M*:sjl(b?+M:Qzqti0qa","3_ccu1=X/}renh`hq+S'",":_fBA+dWIt@HzwiC?7rp","v4UyE&Bt+Fpg#Am62X4t","9a{@%jP:{E&Z%T>R:,:h","f^YC}pNbn,X@B~zsWU'p","Ut?B7pR|yx.RYEvd$_bX","Os4YcN4flX7],a32@Cwy","No)DcFf;ATEv9Bu>p'}f","6iA4T<QuR+2_,x04Jx_]","N7E7/cg<i/5,S<ehyJUy","o%X/s7Oz|T_trKb\\@SV?","6].?yc%mQI}a+1QMl~{N","+;WTAzmN`R\\g8PxxdIG#",")Aw`T1^cnT\\NZ.T))4KH","t27W<Z/F.p%T:s>b5^o=","+^,XTM,1%X:2*()zzq0T","X+hSk27`N3|.t(;Dw.@A","}iWg"])) (d 63 (a7 (n75 ["$JmV`avFu##o8@99>9so","4Rm'dzgK_OR1W6<G3ZT;","L]<Ev16y*Ur#Of:'p$+y","HEQ@jVz,NG%)l*PGQ7v1","D\\9~E$E?f^_V2s@{&<9q","OKi_pucg@mr7(X?s|BO@","AW;wKGQO2g%?y^uF=Zd\\","<wc8is2567jM.Y):~RL8","Y;H65S7a&0UY@OaOaydk","Rl$Q~&\\D]/W`/[;qD`T,","=Arl%D4V?eWL%d#g1akd","s7ZfM@sOLB6dCIkd:{lT","mWbk:jnh*E]XASS2C1[t","VdX773zPWP?|1)Zp&:OL","WrzU`0Xxv})h3GNY*)*`","YXPl6yJP@$Q+t5tZ1;S6","ow(]W@+2F`i+aUhNL8's","r.Y+.mVF\\#?9?c$|GNH$","'9cuLW+[kjgqqX^DBV^^","b3blhf,y+$/xL0~[Q696","O/F2=>)R.$@Y_1t]6exA",",xQ}ZnpA1fS;4OTs]i>C",";L7'~(`GVVJot{`Wd6]7",":Yc+2NE3D\\+J[]`KHwl,","}q6W3hiDDIPEe&+@#LvN","}1:CFX=K_[2P&?MrWoH$","ITKC6rO'TZF%c`gl<cN<","B%4<n42}Wh3E7hg}S4/a","v`f[xrzLC$Z50.L96mqw","K(dk9,[ILcpr)K|md<NO","^+.{#^3y$'1irIY#e,\\~","pSPW.HQ;KI7vH`d}dh2e","^ItE)xjjFrSUoGO2A}Ut","#IB*VM`df5Uap4~fPl)?",">@W=1,x)f~N$@w,B2s1d","#kNb]7sE0ZLnn^b%R4{D","R/$cjZg(]@s>[O#r(F,X","K7?2mE_Dt,m3d/u[{D6m","Ha1+])FdSf%^>+z&'P%^","p[:Lc*_}<:Y|qMEC&i${","K;xgbt<v0Ydh{Ru%>TiI","6*.Zy,X4@x]\\R'X<iu5y","W2^%VsK160X`k<$Ip`R4","+;2:`|5xL;X{.m)@O%t4","_4{hH`VLY(<ZW(3f5.aq","=;U1qb<P4M7/F.yXciuv","l1d#xR^o:>~8`'cC;C0n","Pv\\w4pn(`[(ljRflO$=?","#)Mn?&(>0I|Q>_d$[B2(","AA7Ybk]{6e%hH)hzrj]{","4BmV4xF,nlI%~AX][o3M","e~5<;%o#)"])) (a7 (n75 [")3+BG]m+PtF9sh8Cb8?g","xRBjS^1o+%Y=Bdc.$4&R","O/hwLG'aJFPL#04$a5&X","e)4v}8</IAhV^]%^w}Pt","*@HxpabjeEt$qQ[KB(eP",",v_K6oh0(CR>Ao^e<coX","JoQ$`[(XJWy9*.rzI0p9","#4?[M6xj:ktcr5:&SwHK","?#J1&@(E{fI<rTOK5c=B","i)&Pi>gD?3S*'1=DcSd6","^<'S<7[{L1IC,:.uJEiB","h})RQpC4YAC[3$+OXh^:","rx#n^>X>'QF1ULLTqaei","nKdr~+.xE^}|F9<M}KRv","0ecWKN3]C}ep?aqBN+VS","^2nBf0F\\8ia4#GUMz/,Z","ltm@JpA/fcB5tYNU'x&}","tPesiT^4+~+`AqrA<a&+","sj[uDTsJQfW?m*b:x]ds","=R|%x,sN(?(gv,g8v49'","IyVG=emo15%.L;&Rv.9'","Ur].zp^a}ad?tB\\g;yN)","OjI|;{@Lrf`y1mu_Rx:7","`(np(8uG0vbagunEqs^)","J2#~NGj#\\=|S~.nJGQve","~[I*kLT$MkSR(C^BbcS?","NPb41AHB`~bi/D~rENd_","TYc_=n_)QH3=9b*v|TaN","KoSE<c<ZvSNnrKAviyz$","PfWSURUu3/L+_83c^o)G","=E*j]4t_RKC?(qRs.Xin",".4k14`;B`|>:i}Z+ND#+","@:$Wjb5g%]LC'UW+W*(Y","xR5,KB.0h\\dS&N)7^;en","wY?'rp*kZ1yfyq~fJ%H9","YyEjNG#MMQH%+n_4EA6#","F\\g7kK~JP\\,oE`)q4Nz3","/X'>4NY&sHx%z/`fgA;_","a).%Wxf8Bgp=}GwY'|qw","~NqZ;ThUrO\\zLe#{q(|g","*S+QQ;fDX:F>uOaWM,y4","/rM}]9$0h>2H~.bU>^%j","&@T8mHmgR%GpKf.RyF6'","I:?Q|i4$t3v>_b6,(C[K","T2Tz3cQJi7L=4]\\$D{SA","CCO~S{>::N]bI`;FJ2e9","hTY[NX"]))))) (d 20 (a7 (n75 ["$v\\Shq{#hk;bDWj64]{","fd^,mnD9<P_{c#CxyQ:","HT|{aDmW?2@p>(<RQ\\o","VDv5OC0J=2uSVfwF>Xu",":98i)U7_DMr6o#Y`,@*","*iOg3<MwgBkd*41I:Pc","qD4/&w:iQDV&C4Z"])) (a7 (n75 ["d^#MwuM$KdDb8)xIQ]bF","+@aIEex>sq_vT/y%.rhi","Q,|?/Ctz{I<yzE63e#R_","D4XOdxx.,jeNRD}s$*:d","Nlwzr1WfTV3{k#uz8u{2","PXoqFu*\\?D;{4gx'T5[i",";4mpsvr@jpAc\\%pDf*q\\","TFl;GbKCbxZQqz*N|VAB","J3OmeawmSZ'.Upe6q}'Q","/:&t|DGv`\\WS6`uR}Rh6","%TYf?0?8)YNa+)j`$dDB","@OH)w/%@\\:X3,*QKQtPF","zhjKzyn@'b#&TVjj\\c(:","pWqsq&vFBaZ#^b47biyb","V;'xPNr}d(5@&0WG^Jw<","dBDcl:n.&E*B(dXe^7Om","GlcC<~7k4LQa1Ea5r3`\\","dGi9P4i8k1/[WD~g%NHE","Nk9lLcNHNBdcgfk7B:'9","O^y9(+hVNZSc2)/_IX@T","c[hy}MnPgAYf?kCEDH1k","75J5y,AvO]j)T1|n+u0)",">p@]?amyb&Q)Kq^Q4_@H","F&)@~#h_c{bzNfqQrRf_","F{0O9Mt)=S;T~g^Y%/hE",",8T'sW~&up691EQ*@=yO","vG@BJk.MOFsf3tH$7Eb]","}5ft6TG4,Rl1:9ju5LDo","xI#<<8Cii/l>oD3,Eprl","z~X0wROX&,0tvhW\\R1?f","+=;bJBuj}##D#$Ak|#)_","Y}5y&1{8EDN,~>yigmSv","Fb_PE?CXhpV(UB#ebk.\\","pYJfyNhKLOCwa'0"])))))))) h (by decide +kernel)
private theorem aA {c:Context} (h:known c (follow u72.get 60 true)):False:=
 Gap74.udp (d 12 (d 15 J9 (uKB 0x4a206e2a05a48d41)) (d 15 J9 (uB6 0x12881b82888105a48d41))) h (by decide +kernel)
theorem qRo {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:xce x19 x8)
 (r1:x92 x19 x8)
 (r2:x85 x20 x8)
 (r3:J5r x20 x30 x19)
 (r4:J4V x20 x8 x30 x19)
 (r5:0<=x22)
 (r6:xK9 x22 x30 x8 x6)
 (r7:bZx x22 x30 x8 x6)
 (r8:xce x22 x14)
 (r9:x92 x22 x14)
 (r10:x_w x23 x19)
 (r11:J5N x23 x19 x6 x17)
 (r12:J8u x23 x19 x6 x17)
 (r13:x9g x24 x6)
 (r14:x9g x24 x23)
 (aB:J54 x24 x6 x23)
 (r16:0<=x25+x16+x5)
 (bI:J4x x25 x32 x4 x16 x5)
 (r18:J76 x26 x28 x32)
 (bB:0<=x26+x0+4*x5)
 (r20:J5y x26 x28 x32 x0 x5)
 (r21:0<=x21)
 (bD:xK9 x21 x30 x8 x17)
 (r23:bZx x21 x30 x8 x17)
 (r24:xce x21 x9)
 (r25:J4B x4 x5 x10)
 (r26:J9W x4 x5 x11)
 (r27:0<=x16+(-8)*x12)
 (r28:xcH x6 x13)
 (r29:xb9 x6 x13)
 (bU:0<=x6)
 (r31:0<=x17)
 (bN:xAz x6 x17 x27 x31)
 (r33:x9j x30 x27 x15)
 (bW:0<=x19)
 (r35:x92 x19 x30)
 (bV:x_s x8 x18)
 (bO:xAC x31)
 (bQ:0<=1+(-1)*x0)
 (bA:0<=x32)
 (r40:xvq x27 x7 x0)
 (r41:xK7 x27 x7 x0)
 (bT:xcJ x3 x7 x16)
 (r43:x9j x3 x7 x16)
 (r44:J5G x30 x19 x8 x6 x4)
 (bJ:x9j x20 x6 x4)
 (bF:xvw x27 x15 x6 x4 x14 x3)
 (r47:x9g x28 x24)
 (r48:x85 x28 x24)
 (bG:xKG x28 x5)
 (r50:J4p x29 x25)
 (r51:J5T x29 x26)
 (r52:J6A x15 x19 x6 x3)
 (bH:x85 x7 x1)
 (r54:0<=x1+x7)
 (r55:J8L x15 x4 x9 x1)
 (bt:J5a x4 x5 x10)
 (r57:J9Q x11 x2)
 (bC:0<=(-1)*x16+8*x12)
 (r59:Ja6 x18 x29 x7 x13 x1 x5 x2)
 (bM:JdB x18 x13 x5)
 (r61:J6a x11)
 (bY:J7w x10 x11)
 (r63:J53 x9)
 (bE:JeC x20 x13 x4 x10 x11)
 (r65:(0<= -1+x20+(-1)*x8+x30+(-2)*x6+(-2)*x14+x27+(-1)*x7+(-1)*x3+2*x16+(-2)*x4+(-1)*x12\/0<=(-1)*x20+x8+(-1)*x30+2*x6+2*x14+(-1)*x27+x7+x3+(-2)*x16+2*x4+x12))
 (r66:(0<= -1+(-1)*x19+2*x8+x20+(-4)*x10+3*x11\/0<=x19+(-2)*x8+(-1)*x20+4*x10+(-3)*x11))
 (bP:(0<=(-2)*x8+x20+x30+(-1)*x6+(-2)*x14+(-1)*x4+5*x11\/0<= -1+2*x8+(-1)*x20+(-1)*x30+x6+2*x14+x4+(-5)*x11))
 (r68:bZV x13)
 (r69:(0<= -2+x19+(-2)*x8+x20+(-1)*x28+(-4)*x5+(-3)*x10+x11\/0<=1+(-1)*x19+2*x8+(-1)*x20+x28+4*x5+3*x10+(-1)*x11))
 (r70:(0<= -2+(-1)*x13+x20+(-1)*x4+(-1)*x10+(-1)*x19+(-1)*x5\/0<=1+x13+(-1)*x20+x4+x10+x19+x5))
 (r71:(0<= -1+x20+(-1)*x5+(-3)*x10+(-1)*x13+(-1)*x11+(-1)*x19\/0<=(-1)*x20+x5+3*x10+x13+x11+x19))
 (bu:(0<= -1+2*x20+(-1)*x19+(-1)*x13+(-1)*x5+(-6)*x10\/0<=(-2)*x20+x19+x13+x5+6*x10))
 (bX:(0<=x19+(-1)*x4+x5+4*x11\/0<= -1+(-1)*x19+x4+(-1)*x5+(-4)*x11))
 (r74:(0<= -1+2*x20+(-1)*x30+x14+(-1)*x4+(-2)*x10+x6+(-2)*x13+x8+3*x11\/0<=(-2)*x20+x30+(-1)*x14+x4+2*x10+(-1)*x6+2*x13+(-1)*x8+(-3)*x11))
 (r75:(0<=1+2*x8+(-1)*x6+(-1)*x24+x23+(-4)*x5+(-1)*x16+(-1)*x27+(-1)*x18+3*x32+2*x7+(-1)*x3+x20+(-1)*x4+(-1)*x1+(-4)*x10+7*x11+(-1)*x13+(-3)*x19\/0<= -2+(-2)*x8+x6+x24+(-1)*x23+4*x5+x16+x27+x18+(-3)*x32+(-2)*x7+x3+(-1)*x20+x4+x1+4*x10+(-7)*x11+x13+3*x19))
 (r76:(0<=x22+(-2)*x14+(-1)*x16+x30+(-1)*x3+(-1)*x1+(-2)*x4+(-2)*x10+6*x11+(-1)*x13+(-1)*x6\/0<= -1+(-1)*x22+2*x14+x16+(-1)*x30+x3+x1+2*x4+2*x10+(-6)*x11+x13+x6))
 (r77:(0<=x20+(-1)*x4+(-2)*x10+2*x11+(-1)*x13\/0<= -1+(-1)*x20+x4+2*x10+(-2)*x11+x13))
 (r78:J94 x6 x13 x27)
 (bx:J9M x12 x11)
 (r80:(0<=(-1)*x6+(-1)*x4+(-1)*x5+(-2)*x10+x30+(-1)*x14+(-1)*x8+(-1)*x19\/0<= -1+x6+x4+x5+2*x10+(-1)*x30+x14+x8+x19))
 (bL:bZV x7)
 (r82:JeU x12 x11)
 (r83:(0<= -1+x19+x8+x20+(-1)*x30+x14+(-1)*x4+x5+4*x10+(-1)*x3+4*x11+(-2)*x12\/0<=(-1)*x19+(-1)*x8+(-1)*x20+x30+(-1)*x14+x4+(-1)*x5+(-4)*x10+x3+(-4)*x11+2*x12))
 (bS:(0<= -1+x19+x8+(-1)*x13+(-1)*x3+(-1)*x16+5*x11+x5\/0<=(-1)*x19+(-1)*x8+x13+x3+x16+(-5)*x11+(-1)*x5))
 (bK:(0<=x32+(-1)*x7+(-1)*x16+6*x11+(-4)*x12+x29+x5\/0<= -1+(-1)*x32+x7+x16+(-6)*x11+4*x12+(-1)*x29+(-1)*x5))
 (r86:J5W x5 x19)
 : False:=by
 have r:present (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32) u72:=⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨aB,⟨r16,bI⟩⟩,⟨r18,⟨bB,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,bD⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,⟨r27,r28⟩⟩,⟨r29,⟨bU,r31⟩⟩⟩⟩,⟨⟨⟨bN,r33⟩,⟨bW,⟨r35,bV⟩⟩⟩,⟨⟨bO,⟨bQ,bA⟩⟩,⟨r40,⟨r41,bT⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r43,r44⟩,⟨bJ,⟨bF,r47⟩⟩⟩,⟨⟨r48,⟨bG,r50⟩⟩,⟨r51,⟨r52,bH⟩⟩⟩⟩,⟨⟨⟨r54,r55⟩,⟨bt,⟨r57,bC⟩⟩⟩,⟨⟨r59,⟨bM,r61⟩⟩,⟨bY,⟨r63,bE⟩⟩⟩⟩⟩,⟨⟨⟨⟨r65,r66⟩,⟨bP,⟨r68,r69⟩⟩⟩,⟨⟨r70,⟨r71,bu⟩⟩,⟨bX,⟨r74,r75⟩⟩⟩⟩,⟨⟨⟨r76,r77⟩,⟨r78,⟨bx,r80⟩⟩⟩,⟨⟨bL,⟨r82,r83⟩⟩,⟨bS,⟨bK,r86⟩⟩⟩⟩⟩⟩⟩
 exact (bk 60 (bk 50 ao (bk 64 ap (bk 51 aq (bk 80 av aw)))) aA) (load r)
private def ab:=tree85 d (fun i=>[JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK].getD i JAA) (fun i=>[(uY0),(uCF),((fun t=>jU (t%268435456) (t >>> 28))),(uLF),(uZX),(uA3),(uWD),(uK6),(uEW),(uOK),(uTF),(uQk),(uJ),(uBL),(uAS),(uF),(uJt),(uOV),(uOI),(uZM),(uWH),(uTS),(uZt),(uFi),(uCX),(uFh),(uHv),(uVL),(uBQ),(uGH),(uBA),(uAP),(uKm),(uas),(uLR),(uO),(uGY),(uBJ),(uTK),(uP),(uSv),(uSx),(uFa),(uCV),(uGG),(uZN),(uAv),(uKE),(s 4 9 11),(uE4),(uMj),(uA),(uDy),(uPp),(uJi),(uGp),(uF7),(uVm),(uSu),(uK3),(uMZ),(uVn),(uU6),(uEX),(uAa),(uDz),(uF8),(uLG),(uKy)].getD i (uY0)) (uY0) 6 4 7
theorem qRp {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:x92 x18 x7)
 (r1:x85 x19 x7)
 (r2:J5r x19 x29 x18)
 (r3:J4V x19 x7 x29 x18)
 (r4:J6M x21 x18)
 (r5:J5N x21 x18 x5 x16)
 (r6:J6d x21 x18 x5 x16)
 (r7:x9g x22 x5)
 (r8:x9g x22 x21)
 (r9:J54 x22 x5 x21)
 (r10:J4x x23 x31 x3 x15 x4)
 (r11:0<=x24+x0+4*x4)
 (r12:J5y x24 x27 x31 x0 x4)
 (r13:Jdj x15 x25)
 (r14:J5n x15 x25)
 (aB:xcH x26 x8)
 (r16:xb9 x26 x8)
 (bF:0<=x20)
 (r18:xK9 x20 x29 x7 x16)
 (bx:bZx x20 x29 x7 x16)
 (r20:xce x20 x9)
 (r21:J4B x3 x4 x10)
 (bB:J9W x3 x4 x11)
 (r23:0<=x15+(-8)*x12)
 (r24:xb9 x5 x13)
 (r25:0<=x5)
 (r26:0<=x16)
 (r27:xAz x5 x16 x26 x30)
 (r28:xcJ x29 x26 x14)
 (r29:x9j x29 x26 x14)
 (bM:0<=x18)
 (r31:x92 x18 x29)
 (bI:x_s x7 x17)
 (r33:xAC x30)
 (bO:0<=1+(-1)*x0)
 (r35:0<=x31)
 (bN:xvq x26 x6 x0)
 (bJ:xK7 x26 x6 x0)
 (bK:x9j x19 x5 x3)
 (bu:x85 x27 x22)
 (r40:xKG x27 x4)
 (r41:J4p x28 x23)
 (bL:J5T x28 x24)
 (r43:x9g x0 x25)
 (r44:x85 x0 x25)
 (bG:Jcn x26 x8 x18 x5 x16)
 (bC:x85 x6 x1)
 (r47:0<=x1+x6)
 (r48:J8L x14 x3 x9 x1)
 (bD:J5a x3 x4 x10)
 (r50:J9Q x11 x2)
 (r51:0<=(-1)*x15+8*x12)
 (r52:Ja6 x17 x28 x6 x13 x1 x4 x2)
 (bE:bZV x4)
 (r54:bZa x12)
 (r55:JeR x26 x14 x6)
 (bt:J6a x11)
 (r57:J7w x10 x11)
 (bA:bZV x13)
 (r59:J4Q x8 x6)
 (bH:bZa x7)
 (r61:J4Q x20 x9)
 (bP:(0<= -1+(-1)*x13+x7+(-1)*x3+(-1)*x10+x11\/0<=x13+(-1)*x7+x3+x10+(-1)*x11))
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAB (l (q (a jVn Jgm))) (l (q (a jVi (v 7)))) yyT (l V1T) (l (q (a Jlw Jlr))) (l V1U) (l V1V) (l (q (a jVO jVE))) JS3 (l V1W) (l V1X) (l V1Y) (l V1Z) (l (o JsL (q jVv))) (l yyU) (l (q (a jVV xKD))) (l (q (a JRt xcf))) Jhn (l (q (a (a (a jVS jVw) (v 7)) jVc))) (l (o Jk4 V20)) (l (q (a Job xKA))) (l (q (a JjJ JZA))) (l (q V21)) (l (q (a jVM Jly))) yEP yBh Jim (l (q V22)) JZF JZG Jh3 yyV (l yOQ) JRZ Jh6 Jip (l (q yOR)) (l V23) (l V24) yyW (l (q (a JnW JiV))) (l yyX) (l yFd) yDf JQi (l V25) (l (q (a jVQ (v 1)))) (l (q V26)) (l (q V27)) (l (q (a Jl8 JZz))) JZC (l (q (a jVo JkL))) (l (q V28)) yC4 Ji1 (l (o (q (a (a Jrm jVK) jVQ)) (q (a (a jVs jVq) (v 6))))) (l JZD) (l JZE) JjK (l (o (q (a Jhr (v 6))) (q (a (v 8) jVQ)))) (l y_0) (l (o (q (a Jn5 (v 9))) (q (a jVS jVC)))) (l (o (q (a (a (a (a Jls (v 7)) jVP) jVD) jVG)) (q (a (a (a (a jVL jVF) (v 3)) jVB) jVJ)))))
  (d 53 (d 41 (ab (n75 ["H(6FE{|wx[1}Lm2(96|","~\\$K,k{VX|[bOK5$RL,","(1ka'?n\\B/e]vjw}U#q","w$#`['LXIH$(tGdYR+\\","Y3oo}IkX|#':4uCwli*","e%v2`OpotV1l8t*_k2/","km<?DjLg:oZe35V3gu`","QVoiW$/DheWL?C0a*Q\\","^LX/7}+*nU+dRbg0`Cy","Sz*{]^BCmsF9RM/TIrJ","?LfLY3,EG;>'"])) (d 58 JAC (d 9 (ab (n75 ["J~OJS5k1FNiYs'lCtvI>","),D0b(4</jmw;3SB#InA","~bs{YXv8.e`MKqZv)0d_","+ObO9^}S]htky_y[y@i6","a=79#=>0g*R;Df?sBjhv","aBE,=nW/n5E1&yWXQOdv","/x3s<ed/K~;iVF9LU=:&","hmqi4l|PYbAGqka/Xe`S","%U+#$I/2].Eh^z2_D/*3","Iv~yLWZV?bvIq{^ml9mL","T\\~/v1tDM,A)*F)pKT=:","61La=`gxHC9Nw,s]G#Gd",".ILn:3s)4,uJ)v`*Uqi&","%{,EctC_NRU$N<dEEt,*","p1,ja/a`u|}3jZ%|;Vjx","m{72tIQ(Tk*r>BAT6^PZ","f8c,6An<];$ACRE<oj_3","b'bANEntw)Y,UQaZq5Nf","\\y`'esyTC,**8T:I{ZuF",":.'Y(A6_~By6R3Lx9bFR","O6*5:??#>dZZc$z(A}r_","*ByHH%)45JFaCcO_Yld=","<pYh]S]812`^\\0$#@qP.","Q{l7_XooHUq)7t)9UPQ.","Bv}7EnQT7f{\\yZ9(:kJc","K'81.1_2.yMNju_^4dyt","yT`[n#;5NicSlh]xzOQq","]@(_llor[_Wm03hs]A2J","%r2P95l.*cOlmy=t|'1T","|F[k;Zd|$itz+*p{&#7x","XAyJ,}wE}#T#v4,@]_TI","T.7Nk[L)[_Oc?e`t@N1;",")J[<0+Wz5'W)nEoZ>E/1",".^A#u\\N+xw5o1]VM1Yi7","eGTQbQ]LVjF]Ok_7s0XR","(xo7.qkoG_KfZFeR5bP:","aGb?/YhU}/:ZzlZ,Q4;M","edYd1V)t0zH1,=F+/(%?","KeCe<c&CrH%`1igzVSJY","Q^w@c"])) (d 42 (ab (n75 ["8K4)xk]vlY2m<L$d%W","2cNLBy'M]sS?e%hB/U","OkcO5r8HJa~YtYE45k","~IZgD0`[2)tE2cj`5[","&hV3U#4}eh.>G<C=X;","T5sQkF@r;L%nc*/<xu"])) (d 14 (ab (n75 ["(^^Q1$+QzJ|H2E*yuPa@","Y~q33|n5S'b\\[1T^luKd","P}Ti^XIz]u#>,hMC[b]&","Twx\\B2tAMsLO]Okd_*qC","Zy^bgb2&ztvHZpyAw;oG","C4X?6(N'2G4KMpee_\\{c","epS,G5%.0lf.P3bAA%(v",".oL=@i_HaQ8x]bAiN4=Z","yaeN{=OQ9G\\+$l6*4`jF",".y6s$e&|B2lfs^=h*Q\\q","WXm6U+X3hv)w$|n%*vf~","mbL{uZ|RfZ,o:C,I#fi{","\\B+TOS4%[a';2=x09|a2","%9sCbUB`5.XXNAG{vh,[","}q]R4;ZY)}SfH535pO.#","neG}_r1:A`8$U(LD)8\\Z","9eLe5kAg<r+0s'5]qI|l","+lMG,(6k>+E=8Ysbt\\67","UU.h,4hvhRb[/?pz5<[g","_7&)9Y~DBuP\\W7}.Tx]B","@<b&(E.boIeBz4'd\\`iu","Oye{N3Jb[Y2Qt_GuAD%`","|,v9Y@Mo5doylxcD3vam","<.#2x*{H9S#]Y8%Bc\\0{","mHD$}9LOoG'.lN<zE~^e","_|r4i5?4m9x{#@8ex4j7","$)#@t|HOrr\\exUXsUw^{","pJsu#d_P~Jov>x9s~aWC","_t='SJcufIKPPe43,5yZ","L`vaQo.{}%T9.I1dG03(","~~R+{~zq,9a#'46i}wO3","vf6M2d6F=&9,y6sZIf?n",";e>evH=qd[AD8B3j|0?N","(sdDomI1L8ld]=}w/K,]","cO2|f+oQ6_nCJRrQ<f{h",",#gM5W{7.cBV{fs2u|>E","I?+nTyKwe>v~@91_+E7K"])) (ab (n75 ["XdPyD`M.$9.rA<,H`;7B","w6]AJ7Vm:6pb9PDaBQF7","|jJ/9m^5;sW*UhN7\\DJx","o<z/r4H#~b2_E>gT#;Tz","A|&v(.KEZIhg@ta/h^$8","}q|G(PXY'&EyjXS#Ikw>","?*)K_[I0*z7e1/c.[Jp[","i&RI6Ptun1&lug+j3{|;","tBa*_~IlAw*d}B\\M_('S","6[pxXjEc+4Gb*61Hg+h.","dRdx,Erd%f#r2?XK>=Xr","0)<|*7|c@Iteth,)r[5{","[8qqzXYz4)=5qjM,ATr9","bpXr4b0s6V_5s@Ib>S^j","32Q~+'\\NX<UmM0Q<b4@/","%1Kmw*rjb1$}6*mV+.yp",":lJ[_Xal_3ks.<{+WDf=","`R'Sl.8X9A;>>{=tk}|D",";@\\IjNb'N9?S5nic*DP'","Q$c^LlLWu[gi_$E(39a4","{eLZYiMjD<P{tnwlK*8>","h^a6GKT*^:\\8EX>P'5^7","R8RA8a>22&a.wyjDM4]r","Y8pvDhm#dbzZ~:#3h}SK","PXV,AwvL#vz5EACz^x;q","5]^yx3gG@<H[S/DdQ29A",",U4'95wmv7RO(uis+ut,","%TFLbb=xg'.5CIB&%'@o","ep0q)@{n?aBLb&7uq(mx","tPzEQbm}m_Sx^rWiEX(a","}{GRm{4IjmeQ{Djp&5nl","gX5d?38G+YWU~8T$/RHj","|<#[bT+oJ4[25h%Vbax2","sS0nC#~,g85_IcU|=>r8",")IrBGIt89UJATwoZ5;w.","Vfjr;FZu4k7g(bXz_7vi","O+o=|#DSF6u9LV>FG0)v","#XD*5s8eG;Bh52M0cI('","w`@RZ;d&=&>d|=bqX@eD","d;q^Xkpaji*z6gqeM(wP","YDg_#GFILZ$Q(S&%ye|&","NByo%L^Gz)*KOjT(l_DP",",Xh_z|UxQaga::(jo)Zl","SKd/Zw:X&*25~~;OANkQ","`ZLdN)XkATQ/C*9*q#>h","m:+nH2\\YpjN;)gs~~j1K","EI~1_7CC19d4pu%(;sa4","nN,JhX]=.,GG1jh>p>?}","Z{bs{=W3WQz5OGmC_S<L","Kxt7_EzR|;lsdS6)x:WO","Y1c*?)Fk0b6E2"]))))))) (d 58 JAC (d 41 (ab (n75 ["%(BbeAcI'9\\0d9+mNHwZ",":sLc}~$Z3DmiQpnE&KH7","xGyfS+k^usX|Q#q08LQk",".eOu4ZU5#5e8WZvt:SV4","VY0Tmp[@suV,qL&e*:f)","xI[[^_&&+e<Ou;4LOqj^","t4NV5S]r0^q8+a0?]e,}","2)=;G^$3+}tdbIGon$[%","M:rNLG?~V__{d]v2v)uo","?]r[pH=$ZXbJ?rRnr'rx","2jk0ZWp92*a60QKWGuz_","pb?mw9?ch"])) (d 56 (ab (n75 ["*XBSJu5@|lQ2V%NeO,","OHs9T@/?WUfdcp:j.m","z|{3c\\~m\\f(6d\\^;H4","LI=kF>\\Y>bFc:R)u\\}","gl_V@4YYV~vx=Qz`x=","}UEM$s@Ln.>1OR_S^l","&U2s,y^)*#o:RsBq^U"])) (ab (n75 ["NcnL:,UlH2qFN=\\R2AJT",":6'`Q$;/uw2kERJ$AlwP","zDYka{Y@/:uidW(xK@Qb","d[+|0x?.XPv/3@hSU5qD","xP(Iyh)b^]?6|Suk4rN7","BCS(LwwUj8oD|v9XOj[2","./.dw+q7,p5Wj<e[F>Lw","(#fFFh)F`q8ccqo<qZ'B","Ec/*{E?o.6reguU(&*ho","iE4]Opi1sNHtcXQ4r;QH","}@^98aJCyK9KyySzLbjD","m5yL#v8,];.f\\aF[@y=e","%G^L<]Kc&GV~6$+>2{=c","1|di1GK>A,;Q3D##nr3v","UL~;BY$1H/Qc%K2d;v(G","TPCqz']K&'kCO^H_.>6B","PBm=DzB$+wF1_H>z_1TW","98L}lp0rKC~].RqGH\\L,","a,_;oD~1^elGXj_iG`'E","eIAFgRKCwUOk}Rpni>Ge","d<8$yF7_.}kOTR:kD<P*","<$zE48sKtNBjnH:ek{r6","=4z90_{^C~S%R\\`YXS*Y","j:t[r9QiT(38m<T4r~}g","lJBhQYv:L&hdb*R#l8R<","5Wq375%Kn>cF+})Rh#_w","y}g/A~&AR{y7b?@(P7+u","ChI'Ld7Zh+xt3/}fZcwJ","}rvL/a~{/AI56pP#w;3F",":6te)G7YGDuP1xBP?u^E","yWi'%nMq~<\\{`8#h5GHO","aN>s'HZb'k&d&3:NaS|%","}P*qph}4'}s./~/(3aPy","Ni}v@otm.@mTOwzO~e1L",",_EA}|#vn%VhU4wG|E;g","<]pVI2=`0#uUUj5WX=(2","al5<f$$)KUq3%*GzM?x/","3vm+yLWUl?lv&0b$?k9y","w\\_h\\.\\^`8HO1}0~H\\x?","z4(~E0akn'0c,nkLd6A)","DpH?)Js&^7PxUz^Pwk?j","yi#jkYZ+IbPfS$3ZiuU.","Xw,MX2U>):PfDR@n#jz^","N13PtJ1$PKGRo#:@\\`H2","QoLTebQ^eCl0Wt)@#icb","MCy+)Q<zen}[ozZGqoS:","%,q:k]N6,7?'Zu3m&TRU","tc^S~'^*uH9ae;+a%E1M","EzDO3WY]:%5.L<2)bK2|","Z6?gh;WscRwHP4HD}/Bz","|45D0=W$q@NSxp`OYzWo","X<.4lQ:j7^Q4&$Xm58ro","b1dpR+AL86PP{RY(hwC)","gQ_?Rcbx^o|%k?Nf<7e^","x9evTRVk:k3Hr.;{u9F#","(D<a8}OK90%E)2;QVZTL","[Fa<'l73{_,7w),JrAF:","8<'=>q|S.q%{>_xwA'R:","2d=>dZC9A_r7/92m/DFN","tfs0=B|H`ZRpDQ(g?@0C","BSOHbl$I3ZET:z<xB\\GT","wqd"]))))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨⟨r7,r8⟩,⟨r9,r10⟩⟩,⟨⟨r11,r12⟩,⟨r13,r14⟩⟩⟩⟩,⟨⟨⟨⟨aB,r16⟩,⟨bF,r18⟩⟩,⟨⟨bx,r20⟩,⟨r21,bB⟩⟩⟩,⟨⟨⟨r23,r24⟩,⟨r25,r26⟩⟩,⟨⟨r27,r28⟩,⟨r29,bM⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r31,bI⟩,⟨r33,bO⟩⟩,⟨⟨r35,bN⟩,⟨bJ,bK⟩⟩⟩,⟨⟨⟨bu,r40⟩,⟨r41,bL⟩⟩,⟨⟨r43,r44⟩,⟨bG,bC⟩⟩⟩⟩,⟨⟨⟨⟨r47,r48⟩,⟨bD,r50⟩⟩,⟨⟨r51,r52⟩,⟨bE,r54⟩⟩⟩,⟨⟨⟨r55,bt⟩,⟨r57,bA⟩⟩,⟨⟨r59,bH⟩,⟨r61,bP⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def al:=tree85 d (fun i=>[JAL,JAM,JAN,JAO,JAP,JAQ,JAR,JAS,JAT,JAU,JAV,JAW,JAX,JAY,JAZ,aC,aD,aF,aG,aH,aI,aJ,aK,aL,aM,aN,aO,aP,aQ,aR].getD i JAL) (fun i=>[(uSm),(uGY),(uA),(uEH),(s 6 11 5),(uQr),((fun t=>jU (t%268435456) (t >>> 28))),(uEz),(uAo),(uKm),(uBh),(uAS),(uAe),(uAd),(uAP),(uAX),(uZW),(uAQ),(uJi),(uBJ),(uGI),(uKt),(uFV),(uKC),(uTF),(uAL),(uTK),(uAk),(uSC),(uQE),(uO),(uIf),(uP),(uQn),(uS5),(uOA),(uU0),(uIW),(uK7),(uOK),(uSl),(uP7),(uCs),(uBg),(uZH),(uSv),(uOJ)].getD i (uSm)) (uSm) 7 5 6
theorem qRq {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:ℤ}
 (r0:x92 x18 x7)
 (r1:x85 x19 x7)
 (r2:J5r x19 x29 x18)
 (r3:J4V x19 x7 x29 x18)
 (r4:J6M x21 x18)
 (r5:J5N x21 x18 x5 x16)
 (r6:J6d x21 x18 x5 x16)
 (r7:x9g x22 x5)
 (r8:x9g x22 x21)
 (r9:J54 x22 x5 x21)
 (r10:J4x x23 x31 x3 x15 x4)
 (r11:0<=x24+x0+4*x4)
 (r12:J5y x24 x27 x31 x0 x4)
 (r13:Jdj x15 x25)
 (r14:J5n x15 x25)
 (aB:xcH x26 x8)
 (r16:xb9 x26 x8)
 (bG:bZx x20 x29 x7 x16)
 (r18:xce x20 x9)
 (bx:J4B x3 x4 x10)
 (r20:J9W x3 x4 x11)
 (r21:0<=x15+(-8)*x12)
 (bB:xcH x5 x13)
 (r23:xb9 x5 x13)
 (r24:0<=x5)
 (r25:0<=x16)
 (r26:xAz x5 x16 x26 x30)
 (r27:xcJ x29 x26 x14)
 (r28:x9j x29 x26 x14)
 (r29:0<=x18)
 (bN:x92 x18 x29)
 (r31:x_s x7 x17)
 (bJ:xAC x30)
 (r33:0<=1+(-1)*x0)
 (bP:0<=x31)
 (r35:xvq x26 x6 x0)
 (bO:xK7 x26 x6 x0)
 (bK:x9j x19 x5 x3)
 (bL:x85 x27 x22)
 (bu:xKG x27 x4)
 (r40:J4p x28 x23)
 (r41:J5T x28 x24)
 (bM:x9g x0 x25)
 (r43:x85 x0 x25)
 (r44:Jcn x26 x8 x18 x5 x16)
 (bH:x85 x6 x1)
 (bD:0<=x1+x6)
 (r47:J8L x14 x3 x9 x1)
 (r48:J5a x3 x4 x10)
 (bE:J9Q x11 x2)
 (r50:0<=(-1)*x15+8*x12)
 (r51:Ja6 x17 x28 x6 x13 x1 x4 x2)
 (r52:J7c x5 x13)
 (bF:bZa x12)
 (r54:J6a x11)
 (r55:J53 x9)
 (bt:J7i x10 x11)
 (r57:(0<=8*x11+x17+x13+x4\/0<= -1+(-8)*x11+(-1)*x17+(-1)*x13+(-1)*x4))
 (bA:bZV x8)
 (r59:JeU x12 x10)
 (bI:bZa x11)
 (r61:J7w x10 x11)
 (bQ:J7i x6 x8)
 (r63:JfG x8 x29 x14)
 (bC:(0<= -1+(-2)*x18+(-1)*x7+(-1)*x26+(-2)*x4+x0+x28\/0<=2*x18+x7+x26+2*x4+(-1)*x0+(-1)*x28))
 : False:=by
 exact Gap74.uci (jYT x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
  (efAD (l (q (a jVn Jgm))) (l (q (a jVi (v 7)))) yyT (l V1T) (l (q (a Jlw Jlr))) (l V1U) (l V1V) (l (q (a jVO jVE))) JS3 (l V1W) (l V1X) (l V1Y) (l V1Z) (l (o JsL (q jVv))) (l yyU) (l (q (a jVV xKD))) (l (q (a JRt xcf))) (l (o Jk4 V20)) (l (q (a Job xKA))) (l (q (a JjJ JZA))) (l (q V21)) (l (q (a jVM Jly))) yz5 yEP yBh Jim (l (q V22)) JZF JZG Jh3 yyV (l yOQ) JRZ Jh6 Jip (l (q yOR)) (l V23) (l V24) yyW (l (q (a JnW JiV))) (l yyX) (l yFd) yDf JQi (l V25) (l (q (a jVQ (v 1)))) (l (q V26)) (l (q V27)) (l (q (a Jl8 JZz))) JZC (l (q (a jVo JkL))) (l (q V28)) (l (o (q (a JiU jVk)) (q (a jVE jVL)))) Ji1 (l JZD) (l yyN) (l (o (q yBE) (q yBD))) (l (o (q (a (a (a Jof jVT) jVL) (v 4))) (q (a (a (a (a jV2 Jrw) jVg) jVk) jVY)))) (l (o (q Jhr) (q (v 8)))) (l (o (q (a jVI jVD)) (q (a Jl0 jVB)))) JkZ (l JZE) (l (o (q (a jVQ (v 8))) (q (a JjS jVA)))) (l (o (q (a (a (v 8) jVw) jVK)) (q (a (a Jhr jVd) jVq)))) (l (o (q (a (a (a (a (a yF7 jVF) jVs) JgZ) (v 0)) jVu)) (q (a (a (a (a (a Jgq (v 7)) jVV) JgP) jVj) jVz)))))
  (d 40 (al (n75 [">Rre:vCKLRmsZG+5'~LA","'LqM#|I`uw93g%w%+t9c","MjPp9>rc/Y;?d63m_bx^"])) (d 13 (d 53 (uGY 0x2021904d) (d 52 (al (n75 ["$m@(qNXB;biP9*Rr{TOd","d~r2l'X2I?TfgX;f6eyR","a'd5Aj:NK]P,di$HVgm~",">;k|Pw[X*?<V#wVzjSfA","K,QS%]bW35}Y5P=I2>MR","+UrFB6e:2(>tg.BbUh3=","T~$vTL{?Jx9;}J]S`h6u","i?y8:10gszuBf==:gisf","=THfM[A=CtmH.:s#>5Yf","F_@Gn>SnmF@=71H<Lmd=","b`EY<92AAz]F{.H/T=o{","vyjC_yG.J_WLO+=daFdO","r'G<qDOHj?\\o(BhLB:\\.","#\\ec`mx.(`h/{S+mSFxc","IM<Wx[^RGXI9~3Rcwz[u","CPa/dA5||;+5a>m5J`0a","MXcIvq~z?ogU3BW~/E*$","kA.QWt~Z??v[),,]Ll{T","V]wLc'Ck[,`_BDecV'z&","]aY)$O@ukL$[C8c=dvBI","L8&[+s`wgU{k0bu7IsJ6","TVYL@;T4I$FC\\*sz=0DR","0<)lto8Sh}0M@i[>CHLY","@R{D40~Q6QS{poCH?{b`","?$W$J{r'|`WNf'vd}J5&","OwQY>?<^#XuPS.SO5hrF","^#0lGnyzEYFIoy@VQ5Id","]lO=.W[z)jm7@zd#'xm[","=oSnOtM+eV"])) (al (n75 [",/fj5ppG7Wcc7WSc[yLz","s^X5&}{hch(lT&g2F[Yw","X[.h&:sf$j*Hx7hS;PtO","sTFroFpRbS7[#Pc1k3`^","O`BhV}T[oT3TD.LL>@C{","%vTqBXYSF|'ky]F\\vJK?","o)J1L9g<S`a^BnEgbRt|","JZ+7NgSW0o9XC6^5u=s]","$7<KU+bO*,Xx(`|k5<sZ","~{$)]PAnB(o*lSB/&jrJ","`eUN'01{F]u[wDU3^V`5","h^Qyg4}_Iku?=(zrqb{r","FJ10JpE;2On,+1g(k<dE","(.djLKhw;uW8hFrxrQ`c","j0/>Y'Ymk\\^J[$DLrlN7",".fovV[F/[u[4+6C*V4Hb","R0|\\]5J@l`3f5(.^KT%@","yo}v)Dv\\kaPXk6|ZL/ic","4063&W?qti0^Jhb8^'pL","Pzp/T,YXF~lx'gu4u'yz","VgNxa%ip]M5M_e?0^K~[",",,ttpU:oj~Je}h;Erh9j","5FaBwL.;p0n@lYb]TV+5","%aGIR$v5bcY_9<e54DUV","X@K#j]Mjc&,?Rz`@cJ3>","u)xrf*ly6Tx.SD#|3}&@","1i?smQGwB28X`cOMk18n","^BQX4QcqHLLI`/D}0]Gd","1>gmGzCp<`}^e5}zJ4+/",")|_49Nd*]COQobOk4am0",".Fv*:ULF@r)v4g8Q;[~t","o5zCKvT1COR+'{Ss^oAB","QuA;AT''},O,9GjH^5+#","EQ`_"])))) (d 57 (al (n75 ["&OwCsxPyB:~a>kPgRgOZ","%n[&PGoh52*D[6ORQK9\\","JOW#+l;i=OM~4:CU$<J>","POaojy54rT`Rf|<\\IEW&","ZB9FWD~IF|8Eea@k~pbQ","#thVYk&0M$%kX8V7Uw+D","*21%v;@dWUOa:yo2)<=Q","#xCC*@USd2pn@Q+;NNb7","'@cZ+O6&m2:LSLMU'3'Z","_lVn^vH?TRmUviTHp4`@","NI90Cv>C,02.X^tP>h{c","iq~.rkx6>APG{#MOJCpB","Nn$s'Bu$FesOS@rL6~#p","4N~M)=nEi5*>d.%8sxu'","+Z#3l#+xYvJ<h\\]j`$@?",",6[~N7]TQ%r@x\\<xNvaw","p\\Svl5]FF.>Z#76[@U,w","`2I>Yy2Ky`F*7iI150`<","H@OhO}X0#7m`ro5A81Ma","G_y5Ho|}W/DFGfo,Y+82","@r~;'RV*?,3w)k(Bo5WS","x]cpb]fxX4`G|UK,OJf2","sa$E41{6+UDQ<PiTS,;T","33&G#F}e2{1fyL(W/=4/","K34VGr=#$Cd&V_S+;MH:","(\\/|Q(dv?KRusZ#6&Vc/","P6f:wAe2bfdLu$sITh}^","|X@m+_)5mr'xrI#;U<5y","B5Fmth;dR.hP*5G@ic3X","aqq87)A$S%K2;8Gg.+R<","9?uAC<fqKKYqUwLP',+\\","Re5r?/[x}s]<aQX2=@;{","tH)WzE.EpXb_<51pOf9O","25+|+9je\\%Ve)bJC[2wV","5:a|'#<$hgpOop~#z`UE","w*)lkTrSq%JYSmH"])) (al 0x700c6c2224a508936114ad8450832d1a11))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,aB⟩⟩⟩⟩,⟨⟨⟨⟨r16,bG⟩,⟨r18,bx⟩⟩,⟨⟨r20,r21⟩,⟨bB,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨bN,r31⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bJ,r33⟩,⟨bP,r35⟩⟩,⟨⟨bO,bK⟩,⟨bL,bu⟩⟩⟩,⟨⟨⟨r40,r41⟩,⟨bM,r43⟩⟩,⟨⟨r44,bH⟩,⟨bD,r47⟩⟩⟩⟩,⟨⟨⟨⟨r48,bE⟩,⟨r50,r51⟩⟩,⟨⟨r52,bF⟩,⟨r54,r55⟩⟩⟩,⟨⟨⟨bt,r57⟩,⟨bA,r59⟩⟩,⟨⟨bI,r61⟩,⟨bQ,⟨r63,bC⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def a8:=tree85 d (fun i=>[ak,aS,aT,aU,aV,aW,aX,aY,aZ,a_,b7,b9,ba,be,bf,bj,bl,bm,am,bo,bq,JBA,JBB,JBC].getD i ak) (fun i=>[(uA),(uZS),(uN3),(uCU),((fun t=>jU (t%268435456) (t >>> 28))),(uSm),(uDz),(uFh),(uad),(uLl),(uCW),(uCV),(uO),(uFa),(uJt),(s 3 12 25),(uAj),(uCX),(uOO),(uE4),(uIn),(uZ3),(uTF),(uTS),(uAN),(uCj),(uSP),(uS3),(uCR),(uVy),(uCI),(uG0),(s 3 9 27),(uBz),(uOW),(uCG),(uHG),(uSl),(uDs),(uD1),(uDL),(uK4),(uQd),(uIC),(uP8),(uAy),(uCJ),(uN2),(uCH),(uVp),(uP7),(uOJ),(uGp),(uGJ),(uA4),(uBX),(uFb),(uFA),(uDT),(uCQ),(uOf),(uOr),(uJr),(uM5),(uEw),(uBq),(uAx),(uaq),(uDW),(uAS),(uCq),(uGH),(uMf),(uG1),(uCS),(uML),(uaO),(uDR),(uSv),(uHv),(uBd),(uWz),(uQU),(uAe),(uOc),(uQ7),(uEW),(uGI)].getD i (uA)) (uA) 7 5 7
theorem qRr {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34:ℤ}
 (r0:xce x20 x8)
 (r1:x92 x20 x8)
 (r2:x85 x21 x8)
 (r3:J5r x21 x32 x20)
 (r4:J4V x21 x8 x32 x20)
 (r5:0<=x23)
 (r6:xK9 x23 x32 x8 x6)
 (r7:bZx x23 x32 x8 x6)
 (r8:xce x23 x15)
 (r9:J5U x24 x20)
 (r10:J6i x24 x20 x6 x18)
 (r11:J5H x24 x20 x6 x18)
 (r12:J6L x25 x6)
 (r13:x9g x25 x24)
 (r14:J5I x25 x6 x24)
 (aB:0<=x26+x34+x4)
 (r16:0<=x26+x17+x5)
 (bI:J4x x26 x34 x4 x17 x5)
 (r18:J76 x27 x30 x34)
 (bB:0<=x27+x0+4*x5)
 (r20:J5y x27 x30 x34 x0 x5)
 (r21:J5d x17 x28)
 (bD:Jdj x17 x28)
 (r23:xcH x29 x9)
 (r24:xb9 x29 x9)
 (r25:0<=x22)
 (r26:Jal x22 x32 x8 x18)
 (r27:J95 x22 x32 x8 x18)
 (r28:xce x22 x10)
 (r29:J4B x4 x5 x11)
 (bQ:JbH x4 x5 x12)
 (r31:J9W x4 x5 x12)
 (bL:0<=x17+(-8)*x13)
 (r33:xb9 x6 x14)
 (bT:0<=x6)
 (r35:0<=1+x18)
 (bS:xAz x6 x18 x29 x33)
 (bM:xcJ x32 x29 x16)
 (bO:x9j x32 x29 x16)
 (bA:0<=x20)
 (r40:x92 x20 x32)
 (r41:J5F x8 x19)
 (bP:xAC x33)
 (r43:0<=1+(-1)*x0)
 (r44:0<=x34)
 (bJ:xvq x29 x7 x0)
 (bF:xK7 x29 x7 x0)
 (r47:xcJ x3 x7 x17)
 (r48:x9j x3 x7 x17)
 (bG:J6y x32 x20 x8 x6 x4)
 (r50:x_A x21 x6 x4)
 (r51:xvw x29 x16 x6 x4 x15 x3)
 (r52:x9g x30 x25)
 (bH:x85 x30 x25)
 (r54:xKG x30 x5)
 (r55:J4p x31 x26)
 (bt:J5T x31 x27)
 (r57:x9g x0 x28)
 (bC:J6A x16 x20 x6 x3)
 (r59:x85 x7 x1)
 (bK:0<=x1+x7)
 (r61:0<=1+(-1)*x16+x4+x10+x1)
 (bV:J5a x4 x5 x11)
 (r63:J9Q x12 x2)
 (bE:0<=(-1)*x17+8*x13)
 (r65:JcF x19 x31 x7 x14 x1 x5 x2)
 (r66:bZV x14)
 (bN:(0<=3+(-1)*x25+x6+x12\/0<= -4+x25+(-1)*x6+(-1)*x12))
 (r68:J7w x11 x12)
 (r69:bZV x7)
 (r70:J7c x9 x7)
 (r71:bZa x13)
 (bu:bZa x8)
 (bU:(0<=1+2*x20+x8+(-1)*x25+(-1)*x32+x29+2*x16+(-2)*x5+(-2)*x11+4*x12\/0<= -2+(-2)*x20+(-1)*x8+x25+x32+(-1)*x29+(-2)*x16+2*x5+2*x11+(-4)*x12))
 (r74:(0<= -1+(-1)*x6+x14+(-1)*x4+x11+(-2)*x12\/0<=x6+(-1)*x14+x4+(-1)*x11+2*x12))
 (r75:(0<=3+4*x20+(-1)*x25+x12\/0<= -4+(-4)*x20+x25+(-1)*x12))
 (r76:bZV x12)
 (r77:bZa x11)
 (r78:J4Q x22 x10)
 (bx:(0<=2+4*x20+(-1)*x25+(-1)*x14+x8+(-1)*x3+(-1)*x17+4*x12\/0<= -3+(-4)*x20+x25+x14+(-1)*x8+x3+x17+(-4)*x12))
 : False:=by
 exact Gap74.uci (jYa x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34)
  (efAS (l (q (a Job xKD))) (l (q (a jVl xcf))) (l (q yC9)) (l (q (a (a jVx jV3) jVl))) (l (o (q (a jVW jVA)) (q (a (a jVW jV5) jVS)))) Jh8 (l (q (a (a (a jVU jV5) (v 8)) (v 6)))) (l (o Ji3 (q (a (a (a jVR jV3) jVA) jVQ)))) (l (q (a Jkm Jg5))) (l (q (a (a Jg7 jVf) JkP))) (l (q (a (a (a yx7 JgF) jVQ) jVZ))) (l (o (q (a yEM JmZ)) (q (a (a (a yUL JgW) (v 6)) jVn)))) (l (q (a yE5 jVQ))) (l (q yLj)) (l (o (q (a yE6 (v 6))) (q yN9))) (l (q (a (a jVV x8P) (v 4)))) (l (q (a (a jVV jVT) (v 5)))) (l (o (q (a (a jVs JfY) jVY)) (q (a (a jVs jVg) jVE)))) (l (q (a (a jVX jVy) JZs))) (l (q (a (a jVX (v 0)) Jin))) (l (o (q (a (a jVm jVa) JQj)) (q (a (a jVm jVj) Jkb)))) (l (o JiG yCD)) (l (o JYK (q jVu))) (l (q (a jVd xKA))) (l (q (a JYS jV6))) Jhs (l (q (a (a (a Jl4 jV5) (v 8)) jVZ))) (l (o Ji7 (q (a (a (a JiO jV3) jVA) jVn)))) (l yND) (l (q (a Jj3 Jrw))) (l (q (a Jj3 yMX))) (l (q (a yyw (m 16 jVI)))) (l (q (a jVT Jnv))) JRR Jle (l (q Jod)) (l (q (a (a (a jVQ jVn) JhF) jV0))) (l (q (a ywj Jgj))) (l (q (a ywk Jgc))) Jhn (l (q (a jVl Jj6))) (l (q (a yBd jVh))) yBF Jh6 JoF (l V29) (l V2a) (l (q (a (a (v 3) jVF) Jgl))) (l (q (a (a jVP (v 7)) Jgs))) (l (o (q (a (a jV3 jVl) jVA)) (q (a (a (a JPO jVl) jVQ) JgZ)))) (l (q (a (a JsN (v 6)) JgP))) (l (q (a (a (a (a (a jVw jVr) (v 6)) (v 4)) jVM) (v 3)))) (l (q (a jVa jV9))) (l (q (a jVy jVv))) (l (q (a JnL Jin))) (l (o Jic (q (a jV1 jVV)))) (l (o Jic (q (a JQt jVX)))) yYu (l (o JiF (q (a yEv Jgt)))) yz3 yz4 (l (q (a (a (a Jne (v 4)) jVB) (v 1)))) (l (q (a Jl9 Jof))) (l (q (a yMX (v 2)))) (l (q (a jVg JkM))) (l (q (a (a (a (a (a (a (a JgY JgB) jVt) jVF) Jge) jVe) JgC) jVH))) JjO (l (o (q (a (a yE6 (v 6)) jVI)) (q (a (a (a Jgx jVv) jVQ) jVN)))) (l (o (q (a ylu JfX)) (q (a JRa Jck)))) JZB (l (o (q (a Jox jVF)) (q (a jVC (v 7))))) JhL JS6 (l (o (q (a (a (a (a (a (a (a (a (a (k 1) JgW) (v 8)) jV9) jV5) jVd) Jgc) JgC) xhL) JiZ)) (q (a (a (a (a (a (a (a (a (a JfZ JgF) jVA) jVv) jV3) jVw) Jgj) JgG) xnV) Jlj)))) (l (o (q (a (a (a (a JYz jVK) jVY) jVG) JfX)) (q (a (a (a (a (v 6) jVq) (v 4)) jVJ) Jck)))) (l (o (q (a (a (a (k 3) JmZ) jV9) jVI)) (q (a (a (a Jgx JkP) jVv) jVN)))) JiD JkZ (l (o (q (a JiO jVB)) (q (a jVO jVD)))) (l (o (q (a (a (a (a (a (a (a (k 2) JmZ) jV9) jVq) (v 8)) jVP) jVg) JiZ)) (q (a (a (a (a (a (a (a Jg7 JkP) jVv) jVK) jVA) (v 3)) jVT) Jlj)))))
  (d 66 (uA 0x9f4061) (d 56 (a8 (n75 [",v9Shx[R$)iKwB.UJkxv","6d1m4%V{ZeU$%7r`*2_V","t/<RzdqRx[/\\A6v<_n8r","<E@fVSExYU?/>|6`nK,c","jIQ_(yEXe^Nz^n>le6n<","\\Fp94Ah*[0+X9YPu$dV/","&V/Kym4>nRUlQgpRH\\sE","v39+Br0uVxozue]aETP8","l8&.e7H2qNx/c6{PPLS%","IjMAKBmHqj.3=;pmsBho","7~T1i`N=7Y:~)]^y|\\vH","YCi+6eF/1f^|Dp?60(f]","Y.F32o1&F|{Y|1MN)Dy#","9K<lEBB47hs9|}|f]5B0","j~QwT@S:7_._kU5Ewf^v","<0>Loz/bE+YZ%Dp)=4T{","}{c+4(_t{<C8>ei@rAQ7","c##=vS(ofY+t$_{"])) (d 4 (d 20 (a8 (n75 ["*;r~9{:ao??ea0O&xN//","a\\Orv~;u+Io;:)gOZ=/R","?GYH1Tbg(.sx:j8?a,)[","fEt_ho'NhAXLnN59eZ.u","vgbsRA}Feb3;Db3)teCR","5r.`bDjL7BlB?t(WsF2Y","FQ_{C*~F|Y.;t9G@?33d","bGu#h=vr^#K&DmkD^czd","pS/?W}h%>u_aE6eD/pi;",":`v[|_:/qqx88$Nw1[BM","<7L[|&`.[D8*bj4K]&(_","C'ZB]XOr>eG$T8]WY+Qq","Oa:tunI*A7)Z9+]}*YdC","A]|%Wf|Fl(kV=I~7GD:,","y;mRE/,X[lQAs1*8w7Hv","G+<I3exUKVHIovJ=Qv%^","k\\CzNIHhSr'RG=fSb5\\Z","|uH}\\2R2%k$G,^Ib3S;(","e=)}FL:V\\5/G/_0Rxw@r","Q;_n(?%+26zN3#\\_wDd+","L8J]W{+3P\\'9V"])) (a8 (n75 ["J<c{ajcZ:saCgD]m+kfy","Eo.ALhjNKUOl<4E)<yQ'","/8#?9vhe3n\\csa~88`5_","KK=H@zek~DD&gwAAw0+A","yb^r+*4p(+l?j;9o9Piy","j5>|=0Z^vUclPRmo6GS.","D{x's6PlC)X1Vmv).ouu","lf+```7X$b\\0z:o2uCG,",",(S0&>4(RXBPv0:W+L(?","e@u8e?~hZ,2t{[EPdK0:","f/~Rg0ldp`H}_y)=Gmp}","e]ka9j\\8z8/>a+E$kvc/","wq]kn.s{M98G'T+^<x5T","^K?L38nf@Ww'(OYdM9.%","eq4A8KTywCDxB{s5vDlc","%2+cm|5+d=rcV4Rxk%^t","],QU6~DW*U~9cnf~]C._","xHvGnim1H>T'5T}=}w/a","a'(Q(}uxPdH[.OGP/}9n","_L'rN9~'_q*^x<V`t/)b","7nE3W=#GE/<QOj#5T%sA","8cgtz[cdR9g7E=AVXGbM","ZIKOTMNn*QN)t%][<,Ok","*Z^zLS6O`Q{NDtfy'eah","7i#.H[e{sjYIi4hq.8{I","zny%&*t}i$2c9USX5yKe","1@bMM}1L|v.%FrT&,5U?","imU?KmpW(`\\R>X+>DGi5","tE`(L,0[OS(?P*f(AM:,","fsoT%j46n]YbuF@`.y|,","k3(:}jFa&Q#[\\bKU/J`e","7)>`f`)w/$~V2w`JIBF]","Mvm9gMqkn+~hw_z$2TLI","FoT10#Q2cP<z>Ti`Ja$M","co6A3RK^J_]z=.|`^a(N","mk|XK+=3t'@Q^E'(iq;O","9;PHWigM*{J)>F3>&$zd","+Qwa,Ve12;9F`^t.|iRt","Fi1zegR#j]P#XH>qAYn2","l0T=#GGK`$c#TiUKpmkr","c,EG%kiC^FFGJV$++nO)",",S~)y5]lLufGH(05gZBe",")_t9J(*c5le.u4h@RufE","El*sKXF.[upXa[)"]))) (d 55 (a8 (n75 ["/8appfas6U(1r21J&Kw|","k)`j]}eoRHW:SwUj.xii",":m5`IcG0Nl9McIBxJF0+","*1zn9?y*\\6d8QK,/i29:","|^[)[wRJ(tGB`iTFxGAd","l1xZ=IT$:|z0iQ?3,GF7","*Qn*(hgGp>6B8`~3?6z7"])) (d 78 (uA 0xb14259) (d 73 (d 27 (d 70 (uAN 0xae899b7) (d 72 (d 20 (uCj 0x1f10e8f18e18e609104d2b90f011f871b04b44909) (uSP 0xa3e2fa781c8e0710985309a190f02767d8c4811304b9)) (d 21 (a8 (n75 ["$?0N\\wy$f8}'PlLXJFfd","$Y_>qIni#71Am\\E(yns(","XW\\l&SL*K`?h,B1X:_{2","b('(5kos5Dk=`JXhnyM`","/]OUU:dVj)fM[cs_=M<]","/_bwiFEUKgCK\\ZlD)pyF","/a[Od/6s^T(j3&u?c|mz","A@qu,F8f49vQ$9Cn^:UT","9t_myGqr],0<5ss(*AKD","@MJM.O{8MZcE.Bwt(D:\\","]io14yvPaF8O#i}UbRWA","JHLTB]zZjB/38Ar*]N0C","hC}nJ.ue{/SY{=xnE&E.","(6Ay<wTQ$||PjB{pCbv>","S;I8u3PCdUoJtrUx9uB|","|[XoCAtjGfzn#@$E#S61","Hl)c88YHI[j^PKHm8cNW","gPaqi',zbD<mXn@{saHE","xVX>~&Jd<otDo%w>M{#e","BezvZioXRjAZHMzHxEY"])) (a8 (n75 ["1S?~STod^:=lU:AY7umL","O]cPxjoG54<%@mW~Z%Db","|Zwr$J2G(eS;ip,Z&ne2","E9F33]Kf]s_`i0pS(A}q","`#Ab&E>)^AD7b+5/q5{z","xCI(xn/KabM]ifoc$\\Y:","F5\\N$H&7_~#TYT%T2/rS","H@~2GC``ab&4?ShqQYC0","YjTve\\AK00j8b.w]y/Ll","fgy<1~>~`QrCor#?1N~D","}eAgv$<Gr:17aTid_HYV","AH[b)d#q%K`/@6x;d//x","1yb<JAQF,GF2#v.LPv.*",":0yo<\\tIf#G8YI$ZA%Gj","JItJ0ifXg<y6lCG6<0MO","@N2j[rvUgnrhfo%$aF,/","lK&Wy$xP.uHj=6d]N'T^","mFKVyr%Ce=W'I+1bL2\\$","r<5B]z9;P|4^A(NkHf{$","5|5BZ6TO1<V)4XtSWF)>","Y5'$a_M}Rj$0WX:/C)|U","eBoh[B,=~SxSpn<_bu%#","P$rrI81@2/Qu<X@%V[A:","8A~tA3r7oJX*4BuL<x_Q","6GdRF~zj{RoDJ@*&,}9Q","g\\<wZ*\\=sNxZXMmj'`Qe","']&ov_0)'.S[Ai&+cC=v","Jn*^d~9&`rG(TZA.,^La","U:@)jAqwyr)_4oABxn='","o/`Zd_k(Qhr]<IWGw^%h","90Yj+T04Fn@z[]H4NRg;","olpjp2FuCmiX?%[Z_xLU","DH>xcYA0L0*I2]Z|V0xm","7GiA)/;^*FG<QHS_N&q/","u6coP,QNh@]kzr*GDAIe","h=1'x(r4jiqo<C7Gh}a}","9}U=.PxXpR+w@s\\^Ulo1","uh6JA/+1kcmPzU#:`Mnn","M:U0Z\\x1lbP@$szd4CNM","gaa{WuOre'C?B=O.3*\\p","uV+N;2\\)l60{sK=tB?Bk","~cGh4uzT|Q(:~]PWPeN.","]'V|1"]))))) (a8 (n75 ["NKSPj(`vB6EBjUy<Z,(t","O>w#`C?Uf6&^^`UHr`?:","kGrmP<nZuJY>g.P`:Z::","^b(|16msmo4sa8v?Q5%q","+kgM=Cwke7x[N5Z`wggd","X'{r/NCt/kj+68*p&cUF","nvf[>c/j5lzHpG:J}X7t","f<<=d(yW}4+6~bGpf:S+","9='tP+4@xk9KbB[j#K6O","]$rlhR(22?fJgrjpQ&dK","XAxUUUY@72xHscP1TkWj","du}&_JJFUx^ue?cbX`hc","CwI=iTWFLIK2BpE+0h5Q","RBO7TQLd~ab#jQ(8KgK@","pe(qR3V$e0x1'c}^9ohK","TDKrBtMW@HM#,M$_yka[","F|8@|ff]lH/4>VToa;*m","{u:jPrT/An^\\0M]bxD;T","T1A1v*?B99p;>?K@KOb7","$j]O%Qk99)qULQ4UfT8c","T5\\8sIQd,3S5c$02SY<0","+cD\\Oc.9`D;uV5VbJn7j",".vG{qf`O:r{T:FdswsGB","PWe7On5DC{H7zkw?3^Iu",",E[z[wd_J5BJMac18^k?","u,mP%Xbu8r=I4JX29p^`","Ejef7ZE)#,`1f572_8P:","Z3eUSc6c5XlWH+wSR+Tz","oxyO.0z[8wv.q%WDZs7d","ICI1wwBSY?$_x/M<;H*;","qB3fI%_YLHoix&qwhHn`","c+]e%RLM/I2i:nG3c.Nk","BCBAfP<6SD{9^'}D|:Hi","dZ#F*xJAfC,a(>EWSy;g","=oj9&enltuS9?iSxVT6y","b&Fy{~f(s;O2yT$,;$BQ","U?L4X=T'E/MYZ{7m>l$k","6oF}8nX.?3.gMH~$N%?e","+QdVW6;kFR`/~#L[u,aD","}kiN@&d/iX+eLr]\\f8~[","B{hB07upTKRSBh,Y(2zb","Af$KtghpV$[E@}cA0Zs:","DHbzEQ@](j[ne'0^n^:m","Q+,ds%wnDGSm,4>{Pn,B","d*~FSe''v?W._AH.rz3?","g\\7I>iv(X;ttCl.OyNx`","&*]e8e:EY,x[jcUgi=<}","IJ?ai.o7M_},MH=Ff3oF","WMc'XNcmhr0?S#@O@iW^","M.w7A}jd{xd]7,?urM\\7","4,3lXXLjD@.(H$z#mmb6","ultp50wNGRi<]FXH59;3","~|(M@R$e~vOn/Ik0..\\g","ei\\HXBzFPT'fD8kDhITB","sWv]H[trX]2%Qz&;Q4kI","}z}_hs~F4/WVRdS%I/X0","y([',HLR]LhF9{Q9(ro\\","_Y>ivE/%FMx0nf75FkYr","d$}U$/i8t6[\\RZH[w>2|","p)0#:PACi]H%9LIxgyGE","6`iDKoO}>q*}IOhpQi,a","MU?xp_`;P?/2cm/:%YQ@","aNxH%:_AFQpYR`\\W4K{l",">b$J+f{MfWZDQkz&_b7>","dQD?:Px8T9(<X/izwq+N","mpMN'Y%qWv"]))) (d 20 (a8 (n75 ["{w@25_Su%4bEE4`HDa~c","G$:YoA*vr|k49CGuKji1","2Ec3M\\+Ir9){KQjTtv.a","s7W(O(o@jXPPPi4w41e#","+L@G(~qa0d;+6itpG*K3","#^pab3z;Sfu&J}:9^EDu","IkAwq&)/'H@?nPvb)g2e","`,Iv^>Qw)e1}DMZwFd0y","o7~%#N^5QqNeAHwdTNiv","[IT'}r?)aPT9L`j6S.&f","gXS*1KA,*n;UB}7j5n6*","MqF4{{e){\\gbf`D+QCz#","g^J)vNClKwp_luK)OPyL","D%obTa8qjK4*5gD~'nO,","d@'%kYYn}@dEJ@O^N@|%","<j3lz6tE/;nTpwT:${QD","L&.`RmT_Q'=TgbD%okoR","FIObI^Uc;'nfSTC\\wZhy","8q=5YRI0t*T*dH9[Xd8J","@S(YvTiI%CBgpUSXLn61","{bT,v(5.|1|:@F`|R%'k","Gn,3>_|D=.UEQ3>O^,21","Y8~'Vu0~&m~@Lb4iP/Zv","SM]%,JfH+_C_4EPvvk5X","x_3LgV0(P;hH,%CZ=1K>","0]|k*kD>M7fxen/B6Tb:",".\\\\l33]wBf['FfkDZ7b8","nvD/BPE~&lI8Of}RX%h]","_e6C}vLBdO0=\\%:fGi(7",")ca#TV&5bwo9M`o[[|].","(FG~2%4l_&m6?)QAFaJM","59Hk$pkU;zH,bxLUHreS","M,mll44"])) (a8 (n75 ["'b}.375zI8%wey2tdcso","NGtm`DCPc_%GzO^W6hBf","YrUKyvUMf},'wHb`V7Dz","[xuC3[m)iV#*(j.H7vk[","47nxu(hb`&)](q8}>5%B","'m3n`lbVgqkj;41`L7vX","Xo5~*@e/8*.#J4_:'>+z","Yx>`8'Vxq63Hq8c}L{BO","]XxaNaWbXA7{VAkntV\\*","mMfhdyD5MYg1^4`JizZC","&[]I(bWihRI36i2v7\\_}","w:xIQxUDHN\\{2T$];(w>","/=9%LZiHN%C4;+Lr]sw(","p_{,T3W;}_K#p+_L6G&r","NkC4}VozEXpdXM.?>UA)","JTpEGuiJ.].g03zeH@Qc","w5l4<Ys'4OKtUpj_McKr","q_Wqpna2aKcHg:yAhQiT","/h@w)}y_Fzajq,#ywU2>","cm@a{hdl>br?#cEv3Pel","(5GjM:=9jAb5y3eJuA5j","aQbZ,EWXu8&9wiz_BV@Z","o2PM^].UW)k`$f+hhhk.","ZZ$OR$@Z7k=l90Rqc**q","$<Y=A/buVF1(F_%e%03Z","@Bwg;rf'$Tob^HqLuwCp","0ri0rOcM,A[}R#)'3QOC","h\\>&'.u,Sw7$|FH&R'XH","$,\\f~7AHb6+$LA5&.AFJ","CY[T/anyfHyt;yPL_?C#","Ud$2uF7:{1O~~v'821?i","\\W)K1/EjtF}zxx:l,v&%","yh)qw~qKD(]Wmx@;O+X=","sIPglTF*=^A?:Q3A.iLQ","PY`ST?~$&Ke^1|xo^7>F",",sS.KTX}5+}b$rC5WEsV","McmM#:bg3X*z^@h`s+((","wDFK*TZ~J.ZS~(y=GL`i","R9\\R;]KeXfB[9]_}{MNY","vs%Mla.dJXu(;o3~<J2_","bx:}Jt$$FjjJre"])))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨aB,r16⟩,⟨bI,⟨r18,bB⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨bD,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨bQ,r31⟩,⟨bL,⟨r33,bT⟩⟩⟩,⟨⟨r35,bS⟩,⟨bM,⟨bO,bA⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r40,r41⟩,⟨bP,⟨r43,r44⟩⟩⟩,⟨⟨bJ,bF⟩,⟨r47,⟨r48,bG⟩⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,⟨bH,r54⟩⟩⟩,⟨⟨r55,bt⟩,⟨r57,⟨bC,r59⟩⟩⟩⟩⟩,⟨⟨⟨⟨bK,r61⟩,⟨bV,⟨r63,bE⟩⟩⟩,⟨⟨r65,r66⟩,⟨bN,⟨r68,r69⟩⟩⟩⟩,⟨⟨⟨r70,r71⟩,⟨bu,⟨bU,r74⟩⟩⟩,⟨⟨r75,r76⟩,⟨r77,⟨r78,bx⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def aj:=tree85 d (fun i=>[JBD,JBE,JBF,JBG,JBH,JBI,JBJ,JBK,JBL,JBM,JBN,JBO,JBP,JBQ].getD i JBD) (fun i=>[(uZX),(uSm),((fun t=>jU (t%268435456) (t >>> 28))),(uZR),(uVm),(uVk),(uZs),(uBQ),(uSu),(uVl),(uDz),(uWC),(uWD),(uOJ),(uA),(uGI),(uAQ),(uBA),(uJ9),(uWI),(uDr),(uAL),(uL8),(uWJ),(uAP),(s 4 10 10),(uCT),(uCX),(uHG),(uER),(uWy),(uCF),(uDW),(s 4 8 7),(uEX),(uFi),(uas),(uTF),(uQn),(uCJ),(uDY),(uKs),(uOh),(uFv),(uO2),(uH4),(uQ7),(uDy),(uSv)].getD i (uZX)) (uZX) 7 4 6
theorem qRs {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32:ℤ}
 (r0:x92 x19 x8)
 (r1:J5r x20 x30 x19)
 (r2:J4V x20 x8 x30 x19)
 (r3:0<=x22)
 (r4:xK9 x22 x30 x8 x6)
 (r5:bZx x22 x30 x8 x6)
 (r6:xce x22 x14)
 (r7:J5U x23 x19)
 (r8:J6i x23 x19 x6 x17)
 (r9:J5H x23 x19 x6 x17)
 (r10:x9g x24 x23)
 (r11:J5I x24 x6 x23)
 (r12:0<=x25+x16+x5)
 (r13:J4x x25 x32 x4 x16 x5)
 (r14:J76 x26 x28 x32)
 (aB:J5y x26 x28 x32 x0 x5)
 (r16:J95 x21 x30 x8 x17)
 (bG:xce x21 x9)
 (r18:J4B x4 x5 x10)
 (bx:J9W x4 x5 x11)
 (r20:0<=x16+(-8)*x12)
 (r21:xb9 x6 x13)
 (bB:0<=x6)
 (r23:0<=1+x17)
 (r24:xAz x6 x17 x27 x31)
 (r25:x9j x30 x27 x15)
 (r26:0<=x19)
 (r27:x92 x19 x30)
 (r28:J5F x8 x18)
 (r29:xAC x31)
 (bO:0<=1+(-1)*x0)
 (r31:0<=x32)
 (bJ:xK7 x27 x7 x0)
 (r33:x9j x3 x7 x16)
 (bQ:J6y x30 x19 x8 x6 x4)
 (r35:x_A x20 x6 x4)
 (bP:xvw x27 x15 x6 x4 x14 x3)
 (bK:x85 x28 x24)
 (bM:xKG x28 x5)
 (bu:J4p x29 x25)
 (r40:J5T x29 x26)
 (r41:J6A x15 x19 x6 x3)
 (bN:x85 x7 x1)
 (r43:0<=x1+x7)
 (r44:0<=1+(-1)*x15+x4+x9+x1)
 (bH:J5a x4 x5 x10)
 (bD:J9Q x11 x2)
 (r47:0<=(-1)*x16+8*x12)
 (r48:JcF x18 x29 x7 x13 x1 x5 x2)
 (bE:bZV x13)
 (r50:J7i x10 x11)
 (r51:(0<=2+(-1)*x23+3*x19+x6+(-1)*x27\/0<= -3+x23+(-3)*x19+(-1)*x6+x27))
 (r52:J6a x11)
 (bF:J4Q x22 x14)
 (r54:J53 x9)
 (r55:(0<= -1+(-1)*x24+x23+(-1)*x19+x29+x32\/0<=x24+(-1)*x23+x19+(-1)*x29+(-1)*x32))
 (bt:(0<= -4+7*x12+(-1)*x24+(-3)*x5+x29+x23+(-4)*x19\/0<=3+(-7)*x12+x24+3*x5+(-1)*x29+(-1)*x23+4*x19))
 (r57:(0<=x4+2*x10+x16+2*x11+x29+(-1)*x19\/0<= -1+(-1)*x4+(-2)*x10+(-1)*x16+(-2)*x11+(-1)*x29+x19))
 (bA:(0<= -1+(-1)*x22+(-1)*x6+x9+x27+(-2)*x7+(-1)*x12\/0<=x22+x6+(-1)*x9+(-1)*x27+2*x7+x12))
 (r59:(0<=(-1)*x19+x9+(-1)*x5+x10+(-1)*x16+(-1)*x6+x27+(-2)*x7+3*x11+(-1)*x22\/0<= -1+x19+(-1)*x9+x5+(-1)*x10+x16+x6+(-1)*x27+2*x7+(-3)*x11+x22))
 (bI:(0<=3+(-1)*x19+x6+(-1)*x30+3*x4+(-1)*x5+8*x11+x16+x29\/0<= -4+x19+(-1)*x6+x30+(-3)*x4+x5+(-8)*x11+(-1)*x16+(-1)*x29))
 (r61:(0<=2+(-1)*x19+x9+(-1)*x6+x27+(-2)*x7+(-1)*x16+(-1)*x5+7*x11+(-1)*x22\/0<= -3+x19+(-1)*x9+x6+(-1)*x27+2*x7+x16+x5+(-7)*x11+x22))
 (bS:JeU x11 x12)
 (r63:(0<= -1+x20+(-1)*x19+x12+(-2)*x13+x8+(-1)*x4+(-1)*x5+(-4)*x10+4*x11\/0<=(-1)*x20+x19+(-1)*x12+2*x13+(-1)*x8+x4+x5+4*x10+(-4)*x11))
 (bC:(0<= -1+(-2)*x19+x4+(-2)*x5+6*x10+2*x12+(-1)*x30+6*x11\/0<=2*x19+(-1)*x4+2*x5+(-6)*x10+(-2)*x12+x30+(-6)*x11))
 (r65:J7w x10 x11)
 (r66:(0<=x11+(-2)*x12\/0<= -1+(-1)*x11+2*x12))
 (bL:(0<= -1+x19+(-1)*x8+(-1)*x13+(-2)*x12+(-1)*x3\/0<=(-1)*x19+x8+x13+2*x12+x3))
 : False:=by
 exact Gap74.uci (jYi x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32)
  (efAG yEY (l (q yO2)) (l yO3) Jhs (l (q V1H)) (l (o Ji7 (q V1I))) yz0 (l (q (a Jrj Jnf))) (l (q V2b)) (l V2c) yFl (l V2d) (l (q yOL)) (l (o V1K yOM)) (l V1L) (l (o V1N (q yON))) (l (o Jis (q (a (a (a JnO jVa) jVA) jVg)))) (l yOO) yF1 yF2 (l (q (a jVc Jly))) yyP Jle JS0 (l (q yO5)) (l yO6) Jh9 (l yO7) (l V2e) JRp Jh6 Jj8 (l (q yOa)) yyQ (l (o yOb (q (a (a (a JYh jVi) jVQ) JgZ)))) (l (q V2f)) (l yOd) (l (q V1P)) (l yOe) (l V1Q) (l V1R) (l yOP) yz3 yz4 (l (q V2g)) yF5 JZC (l (q (a jVr JkL))) (l (q (a (a (a (a (a (a (a JgY Jgo) jVd) jVF) Jga) jVe) JgC) jVH))) JjK (l (o (q yBE) (q yBD))) (l (o (q (a (a (a JoD Js9) (v 6)) jVm)) (q (a (a (a Jrj Jrf) jVQ) jVX)))) (l JZD) (l V2h) (l yyN) (l (o (q (a (a (a (a Jn7 jVU) jVi) jVd) jV3)) (q (a (a (a (a jVf jVR) jVh) jVw) jV5)))) (l (o (q (a (a (a (a (a (a Jgx (m 7 jVI)) jVp) Jla) jVd) jVU) Jnf)) (q (a (a (a (a (a (a (k 3) (m (-7) jVI)) jVf) Jni) jVw) jVR) Jo2)))) (l (o (q (a (a (a (a (a (v 4) JfS) jVc) xnV) jVd) jVi)) (q (a (a (a (a (a JYA Jar) jVr) xhL) jVw) jVh)))) (l (o (q (a (a (a (a (a JiO jVQ) (v 9)) jVX) Jgb) jVN)) (q (a (a (a (a (a jVO (v 6)) jVC) jVm) Jgm) jVI)))) (l (o (q (a (a (a (a (a (a (a (a (a jVi (v 9)) jVE) jVB) jVr) jVQ) jVX) Jgb) Jsc) jVb)) (q (a (a (a (a (a (a (a (a (a JjY jVC) (v 5)) jVD) jVc) (v 6)) jVm) Jgm) Jso) jVO)))) (l (o (q (a (a (a (a (a (a (a JRu (v 6)) jVy) Jsk) jVE) Jof) jVc) jVd)) (q (a (a (a (a (a (a (a (a Jgx jVh) jVQ) jVa) JoP) (v 5)) Jrw) jVr) jVw)))) (l (o (q (a (a (a (a (a (a (a (a JRv (v 9)) jVQ) jVX) Jgb) jVr) jVE) (m 7 jVG)) jVb)) (q (a (a (a (a (a (a (a (a yC2 jVC) (v 6)) jVm) Jgm) jVc) (v 5)) yFa) jVO)))) (l (o yyp (q (a JkW jVI)))) (l (o (q (a (a (a (a (a (a (a (a Jo4 jVi) jVI) Jga) (v 8)) jVY) jVE) Jkj) Jke)) (q (a (a (a (a (a (a (a (a jVl jVh) jVN) Jg6) jVA) (v 4)) (v 5)) Jj5) JnN)))) (l (o (q (a (a (a (a (a (a yFb (v 4)) JgC) JQy) Jck) jVy) Jlf)) (q (a (a (a (a (a (a Jgu jVY) JgG) yOh) JfX) jVa) JQz)))) (l JZE) (l (o (q (a jVG JfX)) (q (a JkW Jck)))) (l (o (q (a (a (a (a JjY jVA) jVk) JfX) jVP)) (q (a (a (a yDN jVL) Jck) (v 3))))))
  (d 39 (aj (n75 ["'}^1&9d#'1bY;{GN>/","RSw?4,V;&%vd}u/r\\@","2<RRs|N3znt*u,R>sD","8jM4@5'?X\\N2h>w}zX","VaULB]3'(mo^)<O.[a","1|k9BKI%(aDx'\\"])) (d 51 (aj (n75 ["$TOl[ZjW*w9Y'yzB_>^@","Wq4Ibw@`s~e{bN11XWqb","CawUsuV0KlM)m;KZFXYx","i,L,E$a|GV@pHBcP,oxX","uY>Pv6@nI/TC},\\i;,#T","8af)&Ceyaif=EXmIw5XC","rLts3J9PH+@TG'r7>;A4","w0A\\F,so&84{q_23?+9y","g7jyPK#n#|UZ<Zvc9P<a","h.'=Ng@HZWT&2'@I?.]B","kZy%V:vf+RZl8~_&o63C","'w&`OQCM7QBjidV_i8HD",")Tm#zezh&B#$$$q.kGrO","V)eG]W,8.GSfNf{12M9;","%hA*lxq>Dd]>x}sx[}uo","j;4m;w~_H&acC@eu*.0;","'~Gw:."])) (d 49 JBD (d 50 (aj (n75 [")k}a=L4ZiQ{>F48}.xkJ","cvC3^1n86tf<`we'F(3F","vbAP7#@4_FI;|;aW]Kjv","+S@0^NBQ#zknuq3Y6co}","#p0U>$Sr.8cpGE'sk70W","T+Y^_iW:BDn3i%X2F}`w","jp};:peC]Q?M2<fvEswn","?v9)~fb`LS~fbA[L;*S^","u@4RG?#E<tQFC7V$Hd(:","6Fu}&X&\\Nh{bI%<9#Ea_","QI($\\Vba=c;LHRV==QYJ","7&(x^/8D*XS}Vyc1]vS4","v<h3epP9.VDR%Jn'{u@d","41VUP>sg}oB0DNJp6b0u","jzJQyvyTU<'(\\Y5s%I};","beSo*Pq4o3BWv)qC\\;;E","d0c>|%y=l2CMpqJkk]%p","Ey#lKhu?|s7qCsN<pueP","U~%RJX"])) (d 52 (d 9 (d 11 (d 40 JBH (d 15 JBI (uOJ 0x7f00e18e50020c12061e4362a1c223878))) (d 40 (uZR 0x3fb095292008f4308478) (d 53 (uA 0xae4243) (d 15 (d 41 (aj (n75 ["$q,hvFJ:X%yJ'MJvl}QR","lnT~$T;<P1>'pVJ3nhq4","YsZkr5o]2k8eAZTTQ'Bl","T=o6f?GN?1ARCw~1[&_^",">9'b|P}4kW1lV83ry&Iu","$HMBk%`tfjG0789*nbzg","BRwFf=K<=a19H['/]M}p","JZt?]TuwvccBm6}|w.r>","5gxkVa5)}>o11z8L,`jm","P6^]<./qK;M&T#pUxN2+","DHndr'BMTNdLfxl3kh2D","uJc0(:uDBkYiiy3Q%a7%","6wsCSb}W,SdsP=P<ZswM","A:@n(e>7]WQuXjLNgj&m","f~l`{%&NXB4?2L<b=dOd","1L&mcOCRKhgk?A8C+;4s","'EAUu;A23T~t*CC/=Y]`","Tm:rk;U_r{Mc#VGb5vm8","Hvjibs_n@gZb?jY(^w@x","'iCdn)>anR#VvfLqTDf3","d}xG}Wu45%U>8xNyAnIV","hn0z$2D^hw1{04]PYd<g",">93gke0E\\e0;tirF4}he","<3iooYekC760+EtUvgIT","uxcw|a]CTwr27ic_eNua","U+fgIl6kN'k97\\X`+[Gx","%%Sa]i%]AQa#\\FDP#\\yv","\\DT2T'Y3tkOWi*sFNq)k","qM/_hreGrcD:vlE'g8I>","KF[Xwo'I{A7z3H'|*PJg","@Z~15yc%gmG.h&*tcor2","atq*L875T(pGaY@z%K*,","z1I.25gxV/&tO]?jrt3+","KnZXJ%Kv~[A+/0%[s\\xh","xy|QIWf&HzE[7$.h(Vfa","Zz~4F~=h@=N(vQu8[~p.",">nUIzFGyol1DP\\?6^2C_","Sbl^ENQ~Yg'jL?FBFA]J","(xjXKN\\x$|[g~=9X[p15","]5*4d8u=Zo?13aJW4:)*","gnD?qRIFE_~}iO#qjjP}",":~(=xqf/IZ8CFz}>9YS_","*&WD\\4u3<V_*N(j}yUdP","[qId^V13eVx?Ak{Njp]9","`}w^J+jSbxzv'6x$R1(h","{`g/t13Rm\\b5L@{A>Jtp","Fhz#q[@+OK'#X=]dm^py","O*mj~r/bf+\\^G.*XS?'j","^LY~}j)btGA,'w0.hx?&","P'R)z7;&T2~bY[a*94gR","4MtkWe@UL@ml9;XTH7j,","22_AJ~2vR;l2a+qmcK9=","dm6Z,xmfxwSfZRLN6}nU","7&`3~^4{{u(rf5]<1n{?","4Xd?@VzZ?QzkMP@0>(qD","MMuXf2?niz|IR(YJ1#3}","4d4a\\a$gW#%)W)~3hRgN","j&KY5_Mw$(mP=Ol@_{R1","]X>^FdW\\y/'0w40*P/<W","{Xgdc5l3ST+qhN98bj5:","(T7)bOKG[`s`|QItpFby","1c/)zKS|w%d41r5Jm5Y#","9D='~A,K4v#>lk*)A`p@","(o(d&qt,h=h?FZNFw*a]","5L[(5,Q$p66D<z}B[~dn","YVatVv6ASJQ"])) (aj (n75 ["]h}<Z'9p&ao>|@<q;0X#","%dNwShU,*Mt^6MjJCIjY","@;+_Dfj7aa~X/PB[pV}f","q`h1jHSj^3bglKdwNGs>","Ur2)O5GIDp5efBYgjZ;0","&5get]OkMV(0[wHf1S}Z","Nqo:&2\\sk<P>a8ia(rS0","9$,7/g@lX=5M(ww)s<Vg","[F>pqPU>/.>1m|OZcZh~","dV%3:)U^c(<LuNNhoE;_","$DRZ@`]CK`]}H$8ipz|c","r4GH;3;[*?=o##^|`I[a","/aHoq&pkWNN|/EIT3,VK","K|]2Q>RGY\\x@Ghb4gdQ:","R0|tYxBYp`F8M`N^.^|c","GT689Q./@xr&VjG|hyf.","`Qc>')e]E,vdTLDp}K.&","B$gs$8IQoWO&`KE~=AS8",";yQ(FZ}(ouDQ>'Zk2B@<","=[g]Z,&eOWjZO1+L\\ZUy","+dyYq'g/Fzzi*7;pI+p;","4Vr3_HCj|0?LI[~k?*n:","TS=Ng7UY6MLXoLtOf>.>","ceqzTP#lb/0pHC)htEM)","Kvl<^Im?|=R&dH<zo+sv","V>E*jI\\IXP2}3`t%sP;S","huYSqbM4:PPlnid64Hn$","Re_v]ap6T2U_GhEO.>XU","U@gf^|uW.;"]))) (aj (n75 [":r(dSr<8dFa+h~&%`FpL",".w2eh?ts3[+NLDj1v/I~","Hkc\\g;50|AQfn<'&n#vb","SA3E6a6can::B%AR\\huZ","n^\\FRvgR`r$n&{n/3x31","LRycX>e+8KS#`0i.+h(y","^%d[UvYGr+)(+@Os6QNB","7Om]664E45\\2>E})GR3=","iz8Xm$OIA+UNor8[5`ih","czx0btZo>~`dP*b{]X?M","KNk|BOIye;7)B>zv#@Q~","6.@nf[T6i#i,K:+V$D#:","Z(=rB>5m4LA7~$cHd\\z9","NsO+@)crR_g>T(r.Zeb,","yot@`va}9r&<5u:ZnKid","g>1M()mtp8x3*dS<|\\|v","Zdx0Y{/3C(EtXBigDQn?","_I2Q]fUjlF/U0r__NYj^","$?+9X]a:JjU#]rX#QtXk",";drgzV~0p]3Av\\yaJc2O",",<2$w#?{i=_j&s@YfU}U","w.{:]7w+VNU<l:(MnR$q","AT4=d[IP@)I#HHUdkLN]","AR=BP&aD*Oc]|DkYo{G/","j@E7_P{n+ul\\PM0BkL6<","J9k\\9onZUpGpU)TT|~;9","x)IA]:H+J9EP#wDBMy{,","L}dDDvDv/B><,wrx,:i`","R7d&[_l}080{w9v9$~OI","&o3l[~I'}5C#Q]D=/h^3","r_b@~HkMgq1~Bo[X*Evh",")9Hsb:E'/>&;M:}uoja_","Q8MS`%i()VPr&^(=v9j]","X2;4|kf5dP?p9FJV4i(C","pQ<6$1{`d/r$vy?Sp&i%","Q7]wJ3?GB]H~Ljm?Y<@<","spSj=00q^G#JS[3E\\qTb","((2WjX4;(*A@+~S4{W.{","B%K%L&)VsthhYDfA5sP*","]``)%Lx<iiX2LoC~+mje","BZq%{]wC'u,V;u}ZMUb9","'|>>reT<SVfDs,f*}L6b","I'U#qY<Zcq,JVP(iz7+\\","f@Y,gqx6O1=p<B?zz_4c","_;PFC9eAEjBG\\0u_4GLN","]#uW~b&V+ltQ.('b9]/L","epY@;.v57]h@C1luVw*u","n_f\\"])))))) (aj (n75 ["'a(RBOv,gL$raKmIO9~F","l+%e>$?G<3vvD1PG_uUC","/d25SPPxYc62LyF%?$St","S(H?*#Hp+?)gw5Q*;q>a","dUr7.Q{`IF>j>@RX4i"]))) JBE)))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨aB,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨bG,r18⟩,⟨bx,r20⟩⟩,⟨⟨r21,bB⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,bO⟩,⟨r31,⟨bJ,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bQ,r35⟩,⟨bP,bK⟩⟩,⟨⟨bM,bu⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨bN,r43⟩,⟨r44,bH⟩⟩,⟨⟨bD,r47⟩,⟨r48,⟨bE,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨bF,r54⟩⟩,⟨⟨r55,bt⟩,⟨r57,bA⟩⟩⟩,⟨⟨⟨r59,bI⟩,⟨r61,bS⟩⟩,⟨⟨r63,bC⟩,⟨r65,⟨r66,bL⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Kes {zF zH zP zPay zQ zR zT za zb zd ze zg zg1 zh zi zk zm zo zpi zs zth zy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:J77 za zh zo zy)
 (r8:J5k zth zo zg)
 (r9:(zm>=0))
 (r10:J7a zm zth)
 (r11:J7l zm zi zk)
 (r14:(zy<=1))
 (r16:(zF<=1))
 (bP:(zzd>=0))
 (r18:J79 zo zd zF)
 (bN:J5k zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))->((((zth-zm)-zi)-za)=(2*zR))))
 (r21:J8N zm zth zi za zR)
 (bU:J6Z zo zg za zR zth zm zQ)
 (r23:J7s zpi za zi zm ze zh)
 (r24:J5L zpi zT)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (bS:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (r41:((zg>0)->(((zm+zi)-ze)<=(za+(2*zQ)))))
 (r51:(((ze=1)/\(zi=0)/\((zo%2)=0))->((zm<=za)\/((2*zm)<=zh))))
 (r55:(zd<=zP))
 (bM:((zP+zd)>=0))
 (bO:JaW zg zi zR zth zm zh zP)
 (bT:(((zR-zT)%8)=0))
 (r63:(((zR-zT)-((zR-zT)%16))<=zPay))
 (bQ:((zg1%8)=0))
 :0<=(((((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zP))+(2*zT))+(1*zPay)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let aB:ℤ:=((1+zm)/2)
  let bE:ℤ:=(min (aB) (zth-zm))
  let bI:ℤ:=(max (0) (zth-aB-za))
  let bK:ℤ:=((1+bI)/2)
  let bu:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let bH:ℤ:=(max (za+3*0) (bu))
  let bF:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let bG:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bt:ℤ:=(max (0) (zth-aB-zh-0))
  let bC:ℤ:=((1+bt)/2)
  let bD:ℤ:=((zR-zT)/8)
  let bA:ℤ:=((zR-zT)/16)
  let bx:ℤ:=((zg1)/8)
  let bB:ℤ:=((za)/2)
  refine qRo (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=aB) (x9:=bC) (x10:=bD) (x11:=bA) (x12:=bx) (x13:=bB) (x14:=bK) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=bE) (x21:=bt) (x22:=bI) (x23:=bu) (x24:=bH) (x25:=bF) (x26:=bG) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zth) (x31:=zy) (x32:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-bP;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-bN;omega) (by clear*-bN;omega) (by clear*-r20;omega) (by clear*-r21;omega) (by clear*-bU;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r41;omega) (by clear*-r55;omega) (by clear*-bM;omega) (by clear*-bO;omega) (by clear*-bT;omega) (by clear*-r63;omega) (by clear*-bQ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aB:ℤ:=((1+zm)/2)
  let bE:ℤ:=(min (aB) (zth-zm))
  let bu:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let bH:ℤ:=(max (za+3*0) (bu))
  let bF:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let bG:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bL:ℤ:=(if 0<zg1 then 1 else 0)
  let bJ:ℤ:=((zo)/2)
  let bt:ℤ:=(max (0) (zth-aB-zh-0))
  let bC:ℤ:=((1+bt)/2)
  let bD:ℤ:=((zR-zT)/8)
  let bA:ℤ:=((zR-zT)/16)
  let bx:ℤ:=((zg1)/8)
  let bB:ℤ:=((za)/2)
  refine qRp (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zR) (x4:=zT) (x5:=za) (x6:=zd) (x7:=aB) (x8:=bJ) (x9:=bC) (x10:=bD) (x11:=bA) (x12:=bx) (x13:=bB) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=bE) (x20:=bt) (x21:=bu) (x22:=bH) (x23:=bF) (x24:=bG) (x25:=bL) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-bP;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-r21;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-bS;omega) (by clear*-bS;omega) (by clear*-r51;omega) (by clear*-r55;omega) (by clear*-bM;omega) (by clear*-bO;omega) (by clear*-bT;omega) (by clear*-r63;omega) (by clear*-bQ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aB:ℤ:=((1+zm)/2)
  let bE:ℤ:=(min (aB) (zth-zm))
  let bu:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let bH:ℤ:=(max (za+3*0) (bu))
  let bF:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let bG:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bL:ℤ:=(if 0<zg1 then 1 else 0)
  let bJ:ℤ:=((zo)/2)
  let bt:ℤ:=(max (0) (zth-aB-zh-0))
  let bC:ℤ:=((1+bt)/2)
  let bD:ℤ:=((zR-zT)/8)
  let bA:ℤ:=((zR-zT)/16)
  let bx:ℤ:=((zg1)/8)
  let bB:ℤ:=((za)/2)
  refine qRq (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zR) (x4:=zT) (x5:=za) (x6:=zd) (x7:=aB) (x8:=bJ) (x9:=bC) (x10:=bD) (x11:=bA) (x12:=bx) (x13:=bB) (x14:=zg) (x15:=zg1) (x16:=zh) (x17:=zk) (x18:=zm) (x19:=bE) (x20:=bt) (x21:=bu) (x22:=bH) (x23:=bF) (x24:=bG) (x25:=bL) (x26:=zo) (x27:=zpi) (x28:=zs) (x29:=zth) (x30:=zy) (x31:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-bP;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-r21;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-bS;omega) (by clear*-bS;omega) (by clear*-r51;omega) (by clear*-r55;omega) (by clear*-bM;omega) (by clear*-bO;omega) (by clear*-bT;omega) (by clear*-r63;omega) (by clear*-bQ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aB:ℤ:=((1+zm)/2)
  let bE:ℤ:=(min (aB) (zth-zm))
  let bI:ℤ:=(max (0) (zth-aB-za))
  let bK:ℤ:=((1+bI)/2)
  let bu:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let bH:ℤ:=(max (za+3*1) (bu))
  let bF:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let bG:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bL:ℤ:=(if 0<zg1 then 1 else 0)
  let bJ:ℤ:=((zo)/2)
  let bt:ℤ:=(max (0) (zth-aB-zh-1))
  let bC:ℤ:=((1+bt)/2)
  let bD:ℤ:=((zR-zT)/8)
  let bA:ℤ:=((zR-zT)/16)
  let bx:ℤ:=((zg1)/8)
  let bB:ℤ:=((za)/2)
  refine qRr (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=aB) (x9:=bJ) (x10:=bC) (x11:=bD) (x12:=bA) (x13:=bx) (x14:=bB) (x15:=bK) (x16:=zg) (x17:=zg1) (x18:=zh) (x19:=zk) (x20:=zm) (x21:=bE) (x22:=bt) (x23:=bI) (x24:=bu) (x25:=bH) (x26:=bF) (x27:=bG) (x28:=bL) (x29:=zo) (x30:=zpi) (x31:=zs) (x32:=zth) (x33:=zy) (x34:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-bP;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-bN;omega) (by clear*-bN;omega) (by clear*-r20;omega) (by clear*-r21;omega) (by clear*-bU;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-bS;omega) (by clear*-r41;omega) (by clear*-r55;omega) (by clear*-bM;omega) (by clear*-bO;omega) (by clear*-bT;omega) (by clear*-r63;omega) (by clear*-bQ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let aB:ℤ:=((1+zm)/2)
  let bE:ℤ:=(min (aB) (zth-zm))
  let bI:ℤ:=(max (0) (zth-aB-za))
  let bK:ℤ:=((1+bI)/2)
  let bu:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let bH:ℤ:=(max (za+3*1) (bu))
  let bF:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let bG:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bt:ℤ:=(max (0) (zth-aB-zh-1))
  let bC:ℤ:=((1+bt)/2)
  let bD:ℤ:=((zR-zT)/8)
  let bA:ℤ:=((zR-zT)/16)
  let bx:ℤ:=((zg1)/8)
  let bB:ℤ:=((za)/2)
  refine qRs (x0:=zF) (x1:=zP) (x2:=zPay) (x3:=zQ) (x4:=zR) (x5:=zT) (x6:=za) (x7:=zd) (x8:=aB) (x9:=bC) (x10:=bD) (x11:=bA) (x12:=bx) (x13:=bB) (x14:=bK) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zm) (x20:=bE) (x21:=bt) (x22:=bI) (x23:=bu) (x24:=bH) (x25:=bF) (x26:=bG) (x27:=zo) (x28:=zpi) (x29:=zs) (x30:=zth) (x31:=zy) (x32:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r14;omega) (by clear*-r16;omega) (by clear*-bP;omega) (by clear*-r18;omega) (by clear*-bN;omega) (by clear*-r20;omega) (by clear*-r21;omega) (by clear*-bU;omega) (by clear*-r23;omega) (by clear*-r24;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r41;omega) (by clear*-r55;omega) (by clear*-bM;omega) (by clear*-bO;omega) (by clear*-bT;omega) (by clear*-r63;omega) (by clear*-bQ;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
