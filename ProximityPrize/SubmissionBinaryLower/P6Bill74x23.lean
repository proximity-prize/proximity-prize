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
private abbrev JA:=uW 0x8644404340412549617760
private abbrev JB:=uAw 0x86444043404125111343612b11111760
private abbrev JC:=d 10 (uKk 0x7e7c78c12c319514deb0c9ccfc515b2c8) (d 8 JB (uCb 0x4689010124084e91270906996550912251168))
private abbrev JD:=uAk 0x86444043404122421612212b1b20
private abbrev JE:=uDc 0x8d2142411d4011142440494210
private abbrev JF:=s 3 6 18 0x8a08d045149049224e5ca4c9393
private abbrev JG:=jU 5280153 0x5e86d1402c2d9d2e64662e9a115de3bcb8b7ccd37c1e
private abbrev JH:=d 8 (s 3 6 17 0x1892154d24b2a099484924c8a0) (uCb 0x22c1930b12441112327a83530728993272930)
private abbrev JI:=uE 0xa246404053
private abbrev JJ:=uEf 0x991c3604c889154e0a040448985028512691cd28
private abbrev JK:=uKk 0x1f7d05a593334f1c53025a491570c1290
private abbrev JL:=uJ8 0x4743735020122218128371404408530a103154770a50
private abbrev JM:=d 4 (d 66 (uA 0xbc4044) JJ) (d 67 JK JL)
private abbrev JN:=d 4 (jU 5345688 0xfbf9f414f8566bf2c30492c9395045529dd7208669c) (jU 5345688 0xfbf9f414f8566bf2c30492c939104d529dd720866a4)
private abbrev JO:=s 3 10 23 0xb61c1911201858d622cd631044206419262080a84c590411044426a08
private abbrev JP:=d 35 (jU 5282318 0x1f8f3b1273f04c52953c50) (d 11 (jU 7471509 0x3fc33b33073130293b4b270c0221232315071b772c0) JM)
private abbrev JQ:=uW 0x8644404340412648617760
private abbrev JR:=d 48 (s 4 6 16 0x9934914975e08644914198a0) JE
private abbrev JS:=s 4 5 11 0x429ebc23995e50
private abbrev JT:=jU 3183118 0x1f78a2899f8127a9fa0
private abbrev JU:=uAk 0x89434342284720801090258d2280
private abbrev JV:=d 48 (uCs 0x8147434240442184474061744260) (d 62 JQ JE)
private abbrev JW:=uAx 0x8943434224414147204010502585472240
private abbrev JX:=uFx 0x767e3ea24c5c999f81339fa0
private abbrev JY:=uOq 0x4263402110402122084041616740898c1145674288
private abbrev JZ:=d 65 (uBk 0x24a34688ba821008302b34940) (uNf 0xe63f9ce43772381cc497138)
private abbrev Ja:=uB6 0x12902124ad0112ea5090
private abbrev Jb:=uEg 0xe22210111546272781801922
private abbrev Jc:=uFI 0x4488811389d0418e650c0
private abbrev Jd:=uDc 0x88406241405e40313462494130
private abbrev Je:=uAk 0x4363632122156740919740284190
private abbrev Jf:=uAk 0x4363632122146840919740284190
private abbrev Jg:=s 3 9 19 0x10d86c118884420d188cd84a09ccfd4021188d14338
private abbrev Jh:=s 3 8 19 0x436363212214191b62409137402119181b4190
private abbrev Ji:=d 7 Jg (s 3 9 21 0x4361b0462211083462336128272db19a804231180cd4338)
private abbrev Jj:=jU 4233742 0xf2767313a39218412548e0
private abbrev Jk:=uAk 0x8143412142411341481114264710
private abbrev Jl:=d 44 (s 3 5 18 0x2324252a5a6374258965528) Jk
private abbrev Jm:=s 3 7 12 0x842c79618287a1402c68a
private abbrev Jn:=d 44 (s 3 7 18 0x1032346481a224071c34a24cf26754c8) Jd
private abbrev Jo:=uP4 0x7afab9eb9ebd92dd46e4951e6468
private abbrev Jp:=s 3 7 18 0x1142408528d224e140f3f882222520f8
private abbrev Jq:=jU 5345686 0x70b8800c52434083d3a7820f0fafbd7a7d5f97c
private abbrev Jr:=uAw 0x41434420211223444260903863456190
private abbrev Js:=s 3 6 21 0x228a29912a386081145060d472865458
private abbrev Jt:=uM3 0x12c26054e40250502026a2012144581123154c0
private abbrev Ju:=jU 5312916 0xd1f635d42694f3e2c8441aa9a349532d84
private abbrev Jv:=jU 3182995 0x75e89f42346c4151299e6c54
private abbrev Jw:=d 1 (s 3 5 11 0x25eb5223642910) (s 3 6 12 0x4574d242020e412420)
private abbrev Jx:=uAA 0x9a414026202038
private abbrev Jy:=uAD 0x171fce07ee6d93e8ae3823de4639e9e4791e6e4ca361a6b8
private abbrev Jz:=uAQ 0x96212f67246b
private abbrev J0:=s 5 11 8 0x804800408300404108a110
private abbrev J1:=jU 3152529 0x71b6da2d86be010cb40000b97298
private abbrev J2:=uDa 0x44890529299018b4493e130
private abbrev J3:=uA 0xb84046
private abbrev J4:=uBO 0x85434622254542202070106d4a2220
private abbrev J5:=uDr 0xaeb93e7176ba2b8e59a78a7826c1e5f0b3ea8
private abbrev J6:=uZa 0x6f73d865fccd87ee494fa57606de7e65a28ae6c372bb0
private abbrev J7:=uGV 0x508c63018e1150c50c870c50b55b4862320d06834a0514401250
private abbrev J8:=s 4 10 16 0x8284410043401016090225c91509095089c50900
private abbrev J9:=uHR 0x61568d468a0584c17093020c6420407c13
private abbrev JAA:=jU 6394381 0x7f7b26db83e0b1cf4ec374336b8
private abbrev JAB:=uAw 0x8a1410134041624191985249549a5240
private abbrev JAC:=uDb 0x1121a0429494c80c5a2242be130
private abbrev JAD:=uDr 0x17b8f6197d3a3ae0929db90a3d39964828e8a9b90
private abbrev JAE:=uCx 0x7ee7a67985671174a4cf9729619d794a75e84
private abbrev JAF:=uYn 0x1f9d717325d0101169616b3d10c414020b0c96b0
private abbrev JAG:=uBO 0x8d4441214142154543115425434d50
private abbrev JAH:=d 10 (uEA 0x8d44404341402511144280e1698212121682a0) (uEv 0x3f79f0f18258e12a2a1e9714965aaba492597508)
private abbrev JAI:=uA 0x8e6055
private abbrev JAJ:=uBb 0x21c90419108ce0703150a50
private abbrev JAK:=s 4 10 11 0x20f13d027c60a701c06101041e0e
private abbrev JAL:=d 64 (d 6 J3 (d 72 J8 (d 54 (jU 3185175 0x45c46727130461221150271a91e12540) (jU 7379478 0x1fea1a8a1b81f927103f47a52c404d10803fc4e661e4ce3)))) (uG8 0x7f6de9fc99873e617e99f849676621e8134a31733e5e1e3ce660e5e3e60cdccf)
private abbrev JAM:=uUx 0x63d0970fe9e0f0111292bf93c
private abbrev JAN:=d 6 J3 (uAC 0x66546b66902022212040)
private abbrev JAO:=uNo 0x33cf24f4c7e020f002500003a5d278
private abbrev JAP:=d 80 (uGl 0x3e5d6125e930c973391a925a58c97b0ca258) (uEK 0x77fe49ba0c2a245da67875c0fa86982345a279832c4d8)
private abbrev JAQ:=d 80 (jU 3150360 0x7fdb02a05d2745648547b1866bd40856add4) (uNz 0x1d2e9ba0c2a245da67875c0f8230e811a2d1357c4b8)
private abbrev JAR:=uAC 0x9c472127444b62636443
private abbrev JAS:=uAA 0x9b41402620203b
private abbrev JAT:=uEg 0x821518261512174340141c14
private abbrev JAU:=uR 0x932e41616240445561
private abbrev JAV:=uHg 0x9d2d97d5c85e2d1798f83c93cc5c677d5c93a73ec5
private abbrev JAW:=jU 5280153 0x274b65f572178b4bccf83c93cc5a5f5df5729d5b3ec5
private abbrev JAX:=uCx 0x7d2d4aeaeaf169e82e98e1b5b9d757077a6d
private abbrev JAY:=uAQ 0x9a212f67266c
private abbrev JAZ:=uL5 0xf8e86e102b04e66017a1
private abbrev ak:=uDL 0xc75553a993c9e114413da2a26b0b4bb3d708a9a7e569
private abbrev aq:=d 78 (uBP 0x39ebf97e8965a04c924fa5cc5c5fe571924ca75ec5) ak
private abbrev al:=jU 5308825 0xc75553a993c9e114413da2a26b0b49af55c22a65b6569
private abbrev av:=d 78 (uEK 0x1c7aff5e4458b20844a725c626964f8ae189424597589) al
private abbrev aw:=uIX 0x7cfd74cb04c2c4678595c11e40000d03f7a59
private abbrev ai:=uA 0xbd4245
private abbrev aA:=uDa 0x494a95022228d2a362f97b1
private abbrev aB:=uDb 0x12123560849296ac99482051e34
private abbrev aC:=s 4 10 15 0x20a91640134168001190281a26420520990a81
private abbrev aD:=uGy 0x3c7d7fd7c8c5c5c850c4d3c978c758bf15e1c4d1895218e5eb19
private abbrev aF:=uBg 0xf79d73d1f3e22674163dbc01f2784c9d73d
private abbrev aG:=uAw 0x874444422711144220822b1412164023
private abbrev aH:=uU1 0x7bfcb1d324f2c0118041f0011c413d4
private abbrev aI:=uB7 0x125ca58c91941
private abbrev aJ:=uCT 0xe7d790018a8868106e93041e1f7a7a4eb3eb9
private abbrev aK:=uEr 0x1df76a265e93786e061c00a3983b93
private abbrev aL:=d 63 (uQd 0xd978fa20a3a3aa0d388415c2423ca4a63c89625fe9ea093ea78fa25) (s 3 8 27 0xc58163c2c19032f490a9c311116060313190d91f313214966292d9)
private abbrev aM:=uYb 0x1dbdfbe3e3d442771a3d43a00715399d29f269
private abbrev aN:=uEf 0x8e3c489088894644a4221e049224849942458939
private abbrev aO:=uS 0xdd78f88ca5dd470ee4708d1d91e248fa6947195659dde24cee747995
private abbrev aP:=uIB 0x8e0a54a8501244450294645b21209d651
private abbrev aQ:=uAu 0x71ebe9ea727c9f0c58913ee0c44eb85b2ee245e18c489fcad9
private abbrev aj:=d 61 (uGj 0xc4d08d83f93c1e02225254793d) (uZI 0x139fb71b8dac6cdb47018371460800005a9f171)
private abbrev aR:=uW 0x9f22474420624242435221
private abbrev aS:=uDx 0x2d7f8f7e9af1cdd924fc14fef1e047a71cc26d1ae453f9d18253cdd
private abbrev aT:=uA4 0x1d3bd3fc74ff0e1e3ce9c24fe7c4c49c1c9c7b4c0f8c9c49c4da6d4589b5361a5
private abbrev am:=jU 6298136 0x5c0f7c776c741e11a710566ed4f87e3c3d483640a5927cb678e9e5a9
private abbrev aU:=d 83 (uGl 0xf87584d67f26192e6723524b4b192d1f0ca259) am
private abbrev aV:=s 3 12 28 (n75 ["2EQHBfws<l&d.V+1K[","@i+O(w^yQVlQDvlQew","3{A`}%Q?m<=3/gh)"])
private abbrev aW:=uDk 0x79dd38978586c1270544aa3c0ec95
private abbrev aX:=d 64 (jU 6296085 0x5db1ccd2d0cad3ae54f1c6e19f1944bc2d1577d35c1bb465d) (uIB 0x9e0b289092422cc08a080852b46079121)
private abbrev aY:=uGt 0x1fbe7d33e99fb9f65933f70fc87af64e823c9a68e91
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false)->False) (r:known c (follow g i true)->False) (h:known c g):False:=
 (choose h i).elim l r
private def a9:=tree85 d (fun i=>[JA,JC,JD,JE,JF,JG,JH,JI,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JV,JW,JX,JY,JZ,JB,JJ,JK,JL].getD i JA) (fun i=>[(uAU),(uL6),((fun t=>jU (t%268435456) (t >>> 28))),(uDl),(uHR),(uCb),(uOq),(s 3 6 20),(s 3 8 25),(uAj),(uCA),(uSb),(uIA),(uDb),(uB6),(uR),(uLc),(s 3 7 19),(uAG),(uYz),(s 3 11 28),(uCQ),(uD),(uEh),(uSr),(uGV),(ua6),(uV0),(uDF),(s 4 6 17),(uFx),(uP3),(s 3 6 17),(uST),(uSl),(s 2 8 27),(uG),(uAk),(uAw),(uIY),(uOs),(uU0),(uGW),(uBk),(uNf),(uDa),(uNl),(s 3 5 16),(uBz),(uAm),(s 3 7 25),(uA),(s 3 8 23),(uA6)].getD i (uAU)) (uAU) 7 5 6
theorem qRj {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37:ℤ}
 (r0:x92 x23 x11)
 (r1:0<=x24)
 (r2:J4C x24 x23 x33)
 (r3:x_z x24 x23 x33)
 (r4:bZx x25 x33 x11 x9)
 (r5:xce x25 x17)
 (r6:x_w x26 x23)
 (r7:J5N x26 x23 x9 x20)
 (r8:J8u x26 x23 x9 x20)
 (r9:x9g x27 x26)
 (r10:J54 x27 x9 x26)
 (r11:J4x x28 x37 x3 x19 x4)
 (r12:J5y x29 x31 x37 x0 x4)
 (r13:J4B x3 x4 x12)
 (r14:J69 x6 x5 x13)
 (ao:xcH x6 x14)
 (r16:xb9 x6 x14)
 (bl:x_A x18 x36 x15)
 (r18:x_w x19 x16)
 (a_:0<=x9)
 (r20:0<=x20)
 (r21:xAz x9 x20 x30 x35)
 (b9:xcJ x33 x30 x18)
 (r23:x9j x33 x30 x18)
 (r24:0<=x23)
 (r25:x92 x23 x33)
 (r26:x_s x11 x21)
 (r27:x85 x22 x24)
 (r28:xAC x35)
 (r29:0<=x0)
 (bB:0<=x37)
 (r31:xvq x30 x10 x0)
 (bq:x9j x2 x10 x19)
 (r33:xvw x30 x18 x9 x3 x17 x2)
 (bD:x85 x31 x27)
 (r35:J4p x32 x28)
 (bC:J5T x32 x29)
 (bt:0<=x19)
 (bx:0<=x32)
 (aZ:0<=x4+x21)
 (r40:0<=x36)
 (r41:J4q x6 x21 x9 x3)
 (bA:J4K x6 x21 x9 x3)
 (r43:x_v x7 x30 x18 x22 x9 x3)
 (r44:x_u x7 x30 x18 x22 x9 x3)
 (bm:xKI x5 x30 x18 x4 x9 x3)
 (be:x_y x5 x30 x18 x4 x9 x3)
 (r47:xKF x8 x30 x18 x36 x9 x3)
 (r48:x_o x6 x7)
 (bf:J5a x3 x4 x12)
 (r50:J6N x6 x5 x13 x34)
 (r51:J6H x6 x14 x7 x34 x8 x18 x36 x15)
 (r52:Jcp x21 x22 x32 x10 x30 x1 x3 x34)
 (bj:J8t x18 x37 x1 x10 x19 x36)
 (r54:J4E x19 x16)
 (r55:0<= -1+(-2)*x21+x22+x32+x3+(-1)*x34)
 (ap:J9M x21 x37)
 (r57:JfC x30 x21 x18 x37)
 (b7:Jds x6 x13 x18)
 (r59:(0<=(-1)*x4+(-1)*x7+(-1)*x22+x13\/0<= -1+x4+x7+x22+(-1)*x13))
 (bo:(0<= -1+(-1)*x13+(-2)*x16+x22+(-1)*x21+x7+(-4)*x12\/0<=x13+2*x16+(-1)*x22+x21+(-1)*x7+4*x12))
 (r61:bZV x14)
 (bE:(0<=x9+2*x3+x7+(-1)*x5+(-4)*x12+x13\/0<= -1+(-1)*x9+(-2)*x3+(-1)*x7+x5+4*x12+(-1)*x13))
 (r63:bZV x30)
 (ba:bZa x12)
 (r65:bZV x15)
 (r66:J53 x17)
 (bu:(0<= -1+(-1)*x23+x17+2*x3+2*x12+x9+(-1)*x30+(-1)*x18+x22+x10+x7+x19+(-3)*x16\/0<=x23+(-1)*x17+(-2)*x3+(-2)*x12+(-1)*x9+x30+x18+(-1)*x22+(-1)*x10+(-1)*x7+(-1)*x19+3*x16))
 : False:=by
 exact Gap74.uci (jYj x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37)
  (b 34 (b 17 (b 8 (b 4 (b 2 yYI (b 3 (l (q (a yBj jV0))) (l (o Ji0 (q (a ywo jV4)))))) (b 6 (b 5 (l (o JhN (q (a (a (a jV9 jV0) jVJ) jVC)))) (l yOw)) (b 7 (l (q (a jVV Jn0))) (l (q (a (a (a jVV Jgy) jVC) jVS)))))) (b 12 (b 10 (b 9 (l (o (q (a jVs Jo1)) (q (a (a (a jVs JgJ) (v 9)) jVl)))) JQs) (b 11 (l (o (q (a jVm (v 9))) JZq)) (l (o (q (a (a jVz JfW) jVP)) (q yOx))))) (b 14 (b 13 (l (o V16 V17)) yFe) (b 15 JZ9 (b 16 yxL JRR))))) (b 25 (b 21 (b 19 (b 18 (l (q (a (a JoK xmJ) Jg2))) yFf) (b 20 JmY Jhn)) (b 23 (b 22 (l (q (a (a yxM Jhb) xed))) (l V18)) (b 24 (l (q (a yDe Jgq))) Jh8))) (b 29 (b 27 (b 26 (l (q (a jVR JiH))) yJO) (b 28 yJP yyY)) (b 31 (b 30 JgS Jk9) (b 32 (l V19) (b 33 yDd (l (q (a (a (a (a (a jVy jVn) (v 9)) (v 3)) jVT) (v 2)))))))))) (b 51 (b 42 (b 38 (b 36 (b 35 (l (q yyZ)) (l yOy)) (b 37 yOz Jh9)) (b 40 (b 39 Jj8 (l (q (a (v 4) jVW)))) (b 41 Jnt yDp))) (b 46 (b 44 (b 43 (l yOA) (l (q (a (a (a (a (a Jgm jVy) Jgo) jVO) jV6) Jgv)))) (b 45 (l (q (a (a (a (a (a Jgb jVa) Jgq) jVb) xKA) JgA))) (l (q (a (a (a (a (a (v 5) jVy) Jgo) jVY) (v 9)) Jgt))))) (b 48 (b 47 (l (q (a (a (a (a (a jVE jVa) Jgq) (v 4)) jVC) Jgd))) (l (q (a (a (a (a (a (v 8) jVy) jVn) Jap) (v 9)) (v 3))))) (b 49 JoO (b 50 yFg (l (q (a JZa x8P)))))))) (b 59 (b 55 (b 53 (b 52 (l (o (q (a yxO x8P)) (q (a (a (a (a Jrt jVZ) Jap) Jg5) x8P)))) (l (q (a (a (a (a (a (a (a (m 7 jVW) JQk) yOB) jVD) Jhb) Ji4) Jgd) Jik)))) (b 54 (l (o (q (a (a (a Jgq JhD) jVe) jVB)) (q (a (a (a jVZ x8Q) jVi) Jap)))) (l (q yFh)))) (b 57 (b 56 (l (q (a (a (a (a (a jV2 JgI) jVO) jV3) (v 3)) JfY))) (l (o (q (a jVx JfW)) (q (a Jp6 x8Q))))) (b 58 (l (o (q (a (a (a jVy jVx) jVn) JfW)) (q (a (a (a JYh jVW) jVZ) x8Q)))) (l (o (q (a yF8 jVZ)) (q (a yF9 jVn))))))) (b 63 (b 61 (b 60 (l (o (q (a (a (a jVY jVF) jVb) jVL)) (q (a (a (a JPY (v 7)) jVO) jVk)))) (l (o (q (a (a (a (a (a Jls Jgj) jVO) jVx) (v 7)) Jlj)) (q (a (a (a (a (a jVL Jgc) jVb) jVW) jVF) JiZ))))) (b 62 JjO (l (o (q (a (a (a (a (a (v 9) Jgt) (v 7)) jVE) Jlj) jVL)) (q (a (a (a (a (a JlA Jgd) jVF) (v 5)) JiZ) jVk)))))) (b 65 (b 64 (l yOC) Ji1) (b 66 Jkl (b 67 yOD (l (o (q (a (a (a (a (a (a (a (a (a (a (a Jnd jVT) Jgt) Jck) (v 9)) jVy) jVn) jVO) jVB) (v 7)) jVh) JnU)) (q (a (a (a (a (a (a (a (a (a (a (a jVU jVg) Jgd) JfX) jVC) jVa) jVZ) jVb) jVD) jVF) jVi) Jlt)))))))))))
  (d 53 (d 56 (a9 (n75 ["3XvXCcF+b+k}K+cb$","&+T(790i`=/P0l9ps","TT/Qj=Rx%X#eSq~PB","jD%u+}waShSqFUpD[","|mv>TMv3+x+NT"])) (d 58 (a9 (n75 ["C|V@E/Becu@_|/hH}kVX","wPZ{v?k$J+]{Hs>pBrp~","`(ODR:gk}c^Dl0Cgt`)9","t*{MqH,P4~CkuO+J)on6","Q4:@5\\F}<HxGy,A\\$3^W","CL82S}]EBekWdW(nG1j/","u$Qm0={k@E<l=o:~4d;h","fP6\\V<*Ypz2KqN&uI(.e","<.5,yKAQUPThPOBv0M}@","GSHuA4<YF~VnPSJs,T8w","E(d*hsExk_z]hS*&R5+.","lNv2f|S8qaSk1IW~tCeu","'2ez1;nSs,vKu=y/0X}s","2w0ps5AJ{DKrL%eQK87p","LO2(/,Xi7x>m3a%e+X[.","xd%<)7y?O/r&<R;]&QO_",">8:$e0E3V*MJe.N>e7}W","Rn}I#>uz%YeE#++zXX&D","juXZ_TG)5Za`r2>\\Nq`N","Ch&<yU'[1G,[+AKEf6{/","9;$Txc'':.=mTPcRCks%","~%x81Uos<SO5A[`ZkzTX","o|h)F?Tsv%pp&xj.bx=Y","OolTAgHH>y1bKo<md8$V","p[73%0|I8nvq7Sg~EE{n","KN5t^<9$=%~M;9y[Q0xJ","]'c%=hk[)$;lLPND:k`l","CiTXPnU4o,dRE5zY8{v}",".9,)E8O{<M6JEe8,WOs7","><^<{6A}%`}1c.34uYl%","yJ0J7MI)M$(\\&\\^pd{Zm","X4k):'T2O)3E0F./i;\\=","Sc6O*ie4sUt}CNFU3g|[","L5nc3sX6)@b+:b]9,<%c","v3DSq))|xdwDGQ%AQb)Z","`^eHmx<p[<8j?3e)=}2b","r?WN<O/`k*){H1*I6eRn","#tp&/q5xL;n9b7.;2#e^","[PlT`9[q1v&_k7^?9[0?","b;SO]S,'oM04l$wVa.B0","&E{1^z=t{+5@QDIR93mL","YSkYrYBMNcHWln2#6F}B","$Lckb]pbxj8>YK@5CHMu","lU;ex}K@l~*MC~}63MLm","5oR4>qA9w;11HD=g,m@K","e_`me)>3::adcL;5bAOR","K@yld3[gug=e':pUi46z","9ehrC>A[PB8`^lzj:{vE",",@Jp`]XsG<_eyw.hJfiD","0($I~4G4MZ*J2GM?A8q[","vNvM?U;&5AbWzdo(omr^","qy8O5T4.5t?g+Go81$:u","$Um3SAgrs%f1haX/^2,C","5hu[9jI1q~P7n9WX_2Km","'k\\{k+1=V~B}st.JQxn[","u|d{n|G%W>q,m,^GhY,O","Yf^r@I^swT;Yi~nKb'Ot","g'Q6jh[[U7MEA_};KjX6","XW>&j$5t/;n>Kr$W_7_$"])) (a9 (n75 ["8w[>|>}HQBYdy=w?woa/","CnD\\<D7h[=yUG,Bu3[[F","?IMA&dkwH{aqk(P4;iE'","QMC~L/\\`;9`\\K$X9?g.Q","G0],tpxwsmQQY[p4\\o%R","O:TE1txW{A`2b3jO&{c^","Hc:fR\\0v/NV*z]CP9Z67","9*Zc_v3N2h_5'j)QGw@8","`,VQmK>m'2h@4prR>~dW","cE=7?EwlM&A:E~Mz^1wq","N\\FR)M~l'J*p[+%fvei$","EbJ&4~I$+Tsqj\\oD.{:y","HW=]w'QDI8:7c\\d\\`t?y","Y(e8]F_,x'n,m0ieF3*p","uLNEhxZeO1fwYdWpR}%;","Qc]}1`Gx+^u69RHMkh{x","o6~tmn5\\6w%gjfv,'+]m","k8M2h%5gT0>a?0a3V'79","}VE^8@{RKPxRL}R~UQ|2","tC34gcsCL2#X}A$1l\\h]","qhESp</x?82MS=%nzwqn","&u)MtRE$}j5(m[oE(LJ5","I3V8a6*PpCNvQZ`|glBG","wux:mFn~_4GR:9=x*49q","K?^t%o:6B{.^,|35`&@`","+jFIvipEI{AM$|4.%]_$","S?'MgR3c]qDk&<C/5crW","eif^z{d+V`8"])))) (a9 (n75 ["&*Y=%uxDZ_)B>i@dVZIf",",/<&7w4;K)@oHhOjmAo_","X`:P+t.58/6F0I(=8Ba|","{pDOxAHXXvX?TSE:_SS)","[O7fY$JOsVTJyXSg/}=~","3zp/Py8Sc+o_M~UW5s6{","]t92|DTo}_'f.REU5]C$","&h\\Au]OM^ged*^7V/GyP","u~z6WlWL+0&RPlg=xXn8","d1Lw$}z#Fi`HN64jj|L>","s/D}o<Ju%_VKy7LukMV`","y?/'$GdfSqm(y0|Gxi|*","lB9^VpiF[e)|M>/S2c{U","Nl*Ar.SH3~D96D*/W<*s","w'Bg&i^brJ<4zh&R%}Cv","\\p&T_i4PX}'\\UNb=7/N@","4\\{Bi(FN1i:SD7bM#NL8","{\\_euzp8039V]9x1AY@v","1nsC.~Ai2l[6D~%.W;t9","]HqfDza^Uw{xw\\[6YUV5","Yh>W+*qs04}3VXk6@ru%","pHcIewKCKq_VB/R(A,%Z","aNOW98mj?D:Xm;D=\\R%o","xWnYh@DJaZJlU8|l%7~D","QH/[~}3~C8Z7jr9@*7g\\","g:m<p$0lWhjC<@/9}9rE","Cl9pp=$@jKQ~P[~]B8.+","Q\\Ultl[^i+fIly0ANQje","$5M'IQwSRs}~PS%8r=["])))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,⟨ao,r16⟩⟩⟩⟩⟩,⟨⟨⟨⟨bl,r18⟩,⟨a_,r20⟩⟩,⟨⟨r21,b9⟩,⟨r23,r24⟩⟩⟩,⟨⟨⟨r25,r26⟩,⟨r27,r28⟩⟩,⟨⟨r29,bB⟩,⟨r31,⟨bq,r33⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bD,r35⟩,⟨bC,bt⟩⟩,⟨⟨bx,aZ⟩,⟨r40,r41⟩⟩⟩,⟨⟨⟨bA,r43⟩,⟨r44,bm⟩⟩,⟨⟨be,r47⟩,⟨r48,⟨bf,r50⟩⟩⟩⟩⟩,⟨⟨⟨⟨r51,r52⟩,⟨bj,r54⟩⟩,⟨⟨r55,ap⟩,⟨r57,b7⟩⟩⟩,⟨⟨⟨r59,bo⟩,⟨r61,bE⟩⟩,⟨⟨r63,ba⟩,⟨r65,⟨r66,bu⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def ab:=tree85 d (fun i=>[Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jj,Jl,Jm,Jn,Jo,Jp,Jq,Jk,Jr,Js,Jt,Ju,Jv].getD i Ja) (fun i=>[(uIA),(uGW),((fun t=>jU (t%268435456) (t >>> 28))),(uPi),(uNk),(uNl),(uKC),(s 3 6 15),(s 3 6 14),(uAk),(uIW),(s 3 6 17),(uJW),(uMA),(uCb),(uYU),(uDm),(uBv),(uFx),(uBk),(uBO),(uA),(uBJ),(uJ7),(uEf),(uP),(uZP),(s 4 6 15),(s 3 6 19),(s 3 6 16),(s 3 6 18),(uST),(uOq)].getD i (uIA)) (uIA) 6 5 6
theorem qRk {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37:ℤ}
 (r0:x92 x22 x11)
 (r1:0<=x23)
 (r2:x_z x23 x22 x33)
 (r3:bZx x24 x33 x11 x9)
 (r4:xce x24 x16)
 (r5:J5N x25 x22 x9 x19)
 (r6:J6d x25 x22 x9 x19)
 (r7:J54 x26 x9 x25)
 (r8:J4x x27 x37 x3 x18 x4)
 (r9:J5y x28 x31 x37 x0 x4)
 (r10:J5d x18 x29)
 (r11:J4B x3 x4 x12)
 (r12:J69 x6 x5 x13)
 (r13:xb9 x6 x14)
 (r14:x_A x17 x36 x15)
 (aZ:0<=x9)
 (r16:0<=x19)
 (be:xAz x9 x19 x30 x35)
 (r18:xcJ x33 x30 x17)
 (bl:x9j x33 x30 x17)
 (r20:0<=x22)
 (r21:x92 x22 x33)
 (bu:x_s x11 x20)
 (r23:x85 x21 x23)
 (r24:xAC x35)
 (r25:0<=x0)
 (r26:0<=x37)
 (r27:xvq x30 x10 x0)
 (r28:x9j x2 x10 x18)
 (r29:xvw x30 x17 x9 x3 x16 x2)
 (b9:x85 x31 x26)
 (r31:J4p x32 x27)
 (bq:J5T x32 x28)
 (r33:0<=x18)
 (bo:x9g x0 x29)
 (r35:0<=x4+x20)
 (bf:0<=x36)
 (bt:J4q x6 x20 x9 x3)
 (bx:J4K x6 x20 x9 x3)
 (bj:x_v x7 x30 x17 x21 x9 x3)
 (r40:x_u x7 x30 x17 x21 x9 x3)
 (r41:xKI x5 x30 x17 x4 x9 x3)
 (a_:x_y x5 x30 x17 x4 x9 x3)
 (r43:xKF x8 x30 x17 x36 x9 x3)
 (r44:x_o x6 x7)
 (bm:J5a x3 x4 x12)
 (ao:J6N x6 x5 x13 x34)
 (r47:J6H x6 x14 x7 x34 x8 x17 x36 x15)
 (r48:Jcp x20 x21 x32 x10 x30 x1 x3 x34)
 (ap:J8t x17 x37 x1 x10 x18 x36)
 (r50:0<= -1+(-2)*x20+x21+x32+x3+(-1)*x34)
 (r51:(0<= -1+(-1)*x17+(-1)*x15+(-1)*x30+x33\/0<=x17+x15+x30+(-1)*x33))
 (r52:(0<= -1+x6+(-1)*x13+(-1)*x20+x21+x9+2*x3+x7\/0<=(-1)*x6+x13+x20+(-1)*x21+(-1)*x9+(-2)*x3+(-1)*x7))
 (b7:Jds x6 x14 x3)
 (r54:(0<= -1+x6+(-1)*x13+(-1)*x9+(-1)*x20+(-1)*x7+x30+2*x17+(-4)*x12\/0<=(-1)*x6+x13+x9+x20+x7+(-1)*x30+(-2)*x17+4*x12))
 (r55:bZV x30)
 (ba:J53 x16)
 (r57:(0<=(-1)*x6+2*x14+2*x9+(-1)*x33+(-1)*x20+x21+(-1)*x4+4*x3+x7+(-1)*x12+(-1)*x34\/0<= -1+x6+(-2)*x14+(-2)*x9+x33+x20+(-1)*x21+x4+(-4)*x3+(-1)*x7+x12+x34))
 : False:=by
 exact Gap74.uci (jYj x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37)
  (ef6 VxW Jh8 yOE (l (o Ji0 (q (a (a (a jVp jV0) jVJ) jVC)))) (l (q (a Jny Jgj))) (l (q (a (a (a jVv JgH) jVC) jVh))) (l (o (q (a Js7 JmX)) (q (a (a (a jV9 JgT) (v 9)) jVi)))) (l (o (q yDi) yMC)) (l (o (q (a (a jVm JfW) jVP)) (q (a (a jVm jVn) jVY)))) (l (o (q (a (a jVz jVt) yxi)) (q (a (a jVz jVj) Jk7)))) (l (o JhZ JYJ)) yFe JZ9 JRR (l (q (a (a Jlz xmJ) Jg2))) JmY Jh9 (l (q (a (a yYJ Jhb) xed))) (l yOF) (l yOG) Jhs (l yOH) (l Vy3) (l JZm) yyY JgS Jk9 (l V19) (l VxX) (l (q (a (a (a (a (a jVy jVg) (v 9)) (v 3)) jVc) (v 2)))) (l (q (a jV1 jVV))) (l (o JkO yOI)) (l (o JkO (q (a Jpe jVu)))) Jh3 (l yXe) (l (q (a (v 4) jVS))) Jnt (l (q VxY)) (l (q (a (a (a Jgh jVS) xKA) JgA))) (l (q (a (a (a (a (a Jgm jVy) Jgl) jVW) jV6) Jgv))) (l (q (a (a (a (a (a Jgb jVa) Jgs) jVx) xKA) JgA))) (l (q (a (a (a (a (a (v 5) jVy) Jgl) jVY) (v 9)) Jgt))) (l (q (a (a (a (a (a jVE jVa) Jgs) (v 4)) jVC) Jgd))) (l (q (a (a (a (a (a (v 8) jVy) jVg) Jap) (v 9)) (v 3)))) JoO yFg (l (q (a JZa x8P))) (l (o (q (a yxO x8P)) (q (a (a (a (a Jrt jVT) Jap) Jg5) x8P)))) (l (q (a (a (a (a (a (a (a (m 7 jVS) JYY) yOB) jVD) Jhb) Ji4) Jgd) Jik))) (l (o (q (a (a (a Jgs JhD) jVe) jVB)) (q (a (a (a jVT x8Q) jVn) Jap)))) (l (q (a (a (a (a (a jV2 JgF) jVW) jV3) (v 3)) JfY))) (l (o (q (a (a (a Jnc jVo) jVy) jV0)) (q (a (a (a jVT jVM) jVa) jV4)))) (l (o (q (a (a (a (a (a yF8 jVl) jVW) (v 9)) Jgt) (v 7))) (q (a (a (a (a (a yF9 jVS) jVx) jVC) Jgd) jVF)))) (l (o (q (a (a JjS jVq) (v 3))) (q (a (a jVQ jVK) jVP)))) (l (o (q (a (a (a (a (a (a yF8 jVC) jVl) jVF) jVa) Jgs) Jlj)) (q (a (a (a (a (a (a yF9 (v 9)) jVS) (v 7)) jVy) Jgl) JiZ)))) (l yOC) (l Vxi) (l (o (q (a (a (a (a (a (a (a (a (a (a jVQ Jg9) jV6) jV4) jVl) jVW) jVY) Jgv) (v 7)) jVN) JfY)) (q (a (a (a (a (a (a (a (a (a (a JjS Jge) xKA) jV0) jVS) jVx) (v 4)) JgA) jVF) jVI) x8P)))))
  (d 2 (d 51 (ab (n75 ["fQaw.>R9Z~M9dW\\.`QJ","DWs:;*RC0tpdlHSX~Ev","R?Qt=+/QYT9jx;wu#X*","Df9JRqFNGuZ)x3mSHF=","~\\3D<|ULrhAUc<X'Xq'","a$)'*T\\.UYOo9AGc&:6","s,g==;56jglxj;}#k?S","I'*{q`hyL]g`xI_{C^W","OCL06[>6(Wq)ylP);:b","F9]%xa:I{T54EJ`.5*>","'~Y2j[W+yc'pSiy=:vi","<I;@%Y`%oR{:u3x^By8","]m^l/}AZ1(l1[MJha8p","T&%Y|Bt'Cm?st#5BKB[","&82y|2j_RCCsO5?]OUd","oU8wvuGkyln6'K/15k&","w~hR}6kC&r<)i]XZDdO"])) (ab (n75 [")8pY4I=g{2o~:GEj;RZ%","(Au6I@;1wvZf@;8Q(.;Z",".fpg(}LQ&.EBlG5kE~km","@W0aXY`.{lq,Zn/RXND]","<5k.Y?+K'Z3,Ypmlaamn","lh}(ud\\MuusK?8;',yuX","x?&)Zc?(|oKH])RF#bmW","g~5Iu8iG^[O2mlzTV]^8","jN/CWKT.su)%OB{hr|w\\","BGQvTvxCs)O^OO}mEHl%","z_[`b>abG0L1:nETMY3O","YV2t5M*XD_(<(|@|Q|>#","(5.'B.\\Vr:c[.1)(Wnx=","mq@[O@u2)YT+g+r>0DZ}","/\\S3A)dB\\*HCHJW+YHG~","51DQE~_$nwSTRSm9B>v8","g>2Jo.zoeciT[dPZ5aHJ","2OB^rLIppt)G>I9viU]'","xK).%Fp2yzw@COA*e*d}","y&{c0ajRG&Ar~ixzyp3Z","it9cK}&4=W&Mc{FNcnH3","UZxp|j|^_B{i9qy4Kki.","Xzu<@Q|s*PL^2_rVtmN/","?PIy%H,FWTc`4}:\\:Nu?","V'F$VsFXC'4_uma|d$`c","iRS3I}|iGHo_Xg>W@nq5","k{ShMy>"]))) (d 31 (ab (n75 ["h%WBx4TYYGjVN1v@dB","%Q*~bVzW/7RNDX3,h<",".;;L>#/i@AODgk+=D~","\\D[\\6d2l6\\A23$=?UZ","#K]4swf22`tES23"])) (ab (n75 ["6_F[18,G1i{j$[vvr`b>","'%g48athUw^6%NblTXs#",",KDUx53`EgYVb1S_`>`K",")]+n|20|$.#;nWi7y67A","KX&7cOJ?,Uv8e@W&tGG(",";N}#=O]qB7sfi*HKnIrt","WoPV}`IYH(@SZwaU\\=9J","kt=je<h&Rix~W{+RNF>}","d7lBDLf`G_>5\\7@X=$&S","Dgl]#;bD%K(b'Fzx:2'^","2\\4.ux?4LbyXK]oYcyY.",">h)Uz#hL43Sxds0wX~)y","4pUZ3iJ2\\12~GbSKrPOH","9QypqgIDo0'IPh[ecoSO","\\TA^S+i'eRd4H=>Gt(GI",">#~f<&OA[l{,blj}82gs","qyLw_K;P<[F@dw8'&j{'","hm+_$}$\\2geGV]]&Ve7]","t4cpN)5cU/?vYi1s1Yn=","bVzxzY`Fg._0Sl2#45RO","u7}w,[yW9uZWW@#j@\\h_","&90Wa/H3{<.jqHzPy=?k","nIqfOQ3[0Ie?t}N,YOLm","0E*%{u)qpX`u'yy[y4r>","V[5V>%;{}KXx,$&RKIna","xvGZH5c+,G,;$F+@4zL5","lN:o9PdZl9q[;}v8>[r}","eI?t=;a{(bPqk|6,)J50","7Ye/Dxa?Su:7|l<<P:}q","d^x?~~Wx9O[tyVO4uXut","neE'On4Kj5?H\\tL8o\\m5","'JGFhqK17dBKQk}#T&sD","@I>M?i1`L<w*|D\\/%h@u","R;_Qnpb>/tEZB`LcQl9t",".VFV_QXVpyObj{K60(go","aL_/o{D3|lAWpM.'K=82","LrrmY_EHHU_%x>N`09H,",">=r?R@\\Qq^jR;{q%8jUg","+<F$bk%QzX9ULHRxAwI.","^qQiUV;WAn_:#YU0}n*J","?2uUvyhDQ>ib,Q#l/DL)","kq|CI>%K}B))nKFdC\\.r","Np/no]1DL+h7dCCEQDQ#","Yi3=Q<'Q773JW"]))))
  ⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨⟨r3,r4⟩,⟨r5,r6⟩⟩⟩,⟨⟨r7,⟨r8,r9⟩⟩,⟨⟨r10,r11⟩,⟨r12,r13⟩⟩⟩⟩,⟨⟨⟨r14,⟨aZ,r16⟩⟩,⟨⟨be,r18⟩,⟨bl,r20⟩⟩⟩,⟨⟨⟨r21,bu⟩,⟨r23,r24⟩⟩,⟨⟨r25,r26⟩,⟨r27,r28⟩⟩⟩⟩⟩,⟨⟨⟨⟨r29,⟨b9,r31⟩⟩,⟨⟨bq,r33⟩,⟨bo,r35⟩⟩⟩,⟨⟨bf,⟨bt,bx⟩⟩,⟨⟨bj,r40⟩,⟨r41,a_⟩⟩⟩⟩,⟨⟨⟨r43,⟨r44,bm⟩⟩,⟨⟨ao,r47⟩,⟨r48,ap⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,b7⟩⟩,⟨⟨r54,r55⟩,⟨ba,r57⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem qRl {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30:ℤ}
 (r0:x92 x20 x10)
 (r1:x_z x21 x20 x26)
 (r2:bZx x22 x26 x10 x8)
 (r3:xce x22 x14)
 (r4:J4x x23 x30 x2 x16 x3)
 (r5:J69 x5 x4 x11)
 (r6:xb9 x5 x12)
 (r7:x_A x15 x29 x13)
 (r8:0<=x8)
 (r9:0<=x17)
 (r10:xAz x8 x17 x24 x28)
 (r11:xcJ x26 x24 x15)
 (r12:0<=x20)
 (r13:x92 x20 x26)
 (r14:x_s x10 x18)
 (ao:x85 x19 x21)
 (r16:xAC x28)
 (aZ:0<=x0)
 (r18:0<=x30)
 (a_:xvq x24 x9 x0)
 (r20:x9j x1 x9 x16)
 (r21:xvw x24 x15 x8 x2 x14 x1)
 (b9:J4p x25 x23)
 (r23:0<=x16)
 (r24:0<=x3+x18)
 (r25:0<=x29)
 (r26:x_u x6 x24 x15 x19 x8 x2)
 (r27:xKI x4 x24 x15 x3 x8 x2)
 (r28:xKF x7 x24 x15 x29 x8 x2)
 (r29:xgy x6 x4 x7)
 (ap:J6N x5 x4 x11 x27)
 (r31:J6H x5 x12 x6 x27 x7 x15 x29 x13)
 (b7:0<= -2+(-2)*x18+x19+x25+x2+(-1)*x27)
 : False:=by
 exact Gap74.uci (jYY x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30)
  (efh Joc (l V1a) (l (o Ji7 (q V1b))) yz0 (l (o (q (a (a jVR jVy) jVH)) (q (a (a jVR jVr) jVP)))) JZH JZI (l (q (a (a Jl2 jVd) Jg6))) Jgw Jhc (l (q (a (a yDI JgU) jVu))) (l (q (a (a jVV jVp) Jg5))) Jhn (l (q (a jVl Jhd))) (l V1c) JQl Jsi JgS JkT JRH (l (q (a JkV Jgc))) (l (q (a (a (a (a (a jVp jVo) (v 8)) (v 2)) jVK) (v 1)))) (l (o JhN JRJ)) Jim (l (q (a (v 3) jVZ))) JiE (l (q (a (a (a (a yDj Jg2) jVi) xKD) JgK))) (l (q (a (a (a (a (a (v 4) jVp) Jg5) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a (v 7) jVp) jVo) jVw) (v 8)) (v 2)))) Jht (l (q (a JXq jVX))) (l (o (q (a yFj jVX)) (q (a (a (a (a (a jVF (v 6)) jVM) jVw) Jga) jVX)))) (l (q (a (a (a (a (a JfZ Jgo) jVh) jVv) (v 2)) jVm))))
  (d 22 (d 1 (d 29 (d 31 (s 3 5 16 0x82109425364676942d18) (jU 4262288 0x665c69975823cde6001ad1e)) (jU 4264337 0x19c6328d6b810f5e8002cf43c)) (d 31 (jU 4262287 0x311387db0f04054689e1e) (jU 4262289 0xccb8d32eb0478126001ad1e))) (d 31 (d 4 Jw (d 1 (d 29 (s 3 5 18 0x20842509c42c84ad2844908) (jU 3148180 0xcd99993333b0266cc002b3526)) (d 2 (s 2 6 22 0x8182cd860410249520246258220208520) (s 2 6 22 0x8182cd860410249520146458220208524)))) (d 4 Jw (d 1 (jU 3148179 0xcd5993333b0266cc001ab526) (jU 3148180 0x19ab326667604c00c001ab526)))))
  ⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,r3⟩⟩,⟨⟨r4,r5⟩,⟨r6,r7⟩⟩⟩,⟨⟨⟨r8,r9⟩,⟨r10,r11⟩⟩,⟨⟨r12,r13⟩,⟨r14,ao⟩⟩⟩⟩,⟨⟨⟨⟨r16,aZ⟩,⟨r18,a_⟩⟩,⟨⟨r20,r21⟩,⟨b9,r23⟩⟩⟩,⟨⟨⟨r24,r25⟩,⟨r26,r27⟩⟩,⟨⟨r28,r29⟩,⟨ap,⟨r31,b7⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def a8:=tree85 d (fun i=>[Jx,Jy,Jz,J0,J1,J2,J3,J4,J5,J6,J7,J8,J9,JAA,JAB,JAC,JAD,JAE,JAF,JAG,JAH,JAI,JAJ,JAK,JAL,JAM,JAN,JAO,JAP,JAQ,JAR].getD i Jx) (fun i=>[(uBk),(uFI),(uMC),(uQE),(uKu),(uJf),((fun t=>jU (t%268435456) (t >>> 28))),(uN0),(uJZ),(uBK),(uCP),(uLG),(uWI),(uBA),(uBi),(uEJ),(uCB),(s 4 10 19),(uYJ),(uUp),(uCb),(uOr),(uVZ),(uU3),(uKy),(uEX),(uBV),(uZP),(uBP),(uYU),(uOP),(s 3 10 24),(uDb),(uF2),(s 3 9 16),(uUk),(uEx),(s 4 6 12),(uOq),(uJp),(s 5 10 9),(s 3 11 24),(uYd),(uDn),(uPv),(uBv),(uAG),(uKo),(uST),(uR8),(uAI),(uEB),(s 4 6 13),(s 3 11 25),(s 3 12 22),(s 4 9 18),(uZD),(s 4 12 18),(uRK),(uCz),(uOa),(uE2),(uRG),(uV0),(uAm),(uDm),(uCT),(uJ7),(uDo),(uU1),(uIX),(uFe),(uJv),(uBO),(uGn),(uGV),(uQG),(uY3),(uQd),(uSc),(uEP),(uNo),(uFy),(uCi),(uDK),(uJ9),(uOs),(uaD),(uCA),(uNt),(uDR),(uD6),(uQs),(uBI),(uDs),(uAu),(uIi),(uES),(uEh),(uCy),(uU2),(uYc),(uOA),(s 4 12 20),(uUx),(uMG),(uDd),(uSY),(s 3 10 25),(uan),(uEi),(uHe),(uVE),(uWK),(uJ6),(uZw),(uG9),(uQt),(uMk),(uH2),(s 3 14 32),(uDC)].getD i (uBk)) (uBk) 7 5 7
theorem qRm {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38:ℤ}
 (r0:x92 x23 x11)
 (r1:0<=x24)
 (r2:J4C x24 x23 x34)
 (r3:x_z x24 x23 x34)
 (r4:0<=x25)
 (r5:xK9 x25 x34 x11 x9)
 (r6:bZx x25 x34 x11 x9)
 (r7:xce x25 x17)
 (r8:J5U x26 x23)
 (r9:J6i x26 x23 x9 x20)
 (r10:J5H x26 x23 x9 x20)
 (r11:J6L x27 x9)
 (r12:x9g x27 x26)
 (r13:J5I x27 x9 x26)
 (r14:J4x x28 x38 x3 x19 x4)
 (ao:J76 x29 x32 x38)
 (r16:J5y x29 x32 x38 x0 x4)
 (bo:J5d x19 x30)
 (r18:J4B x3 x4 x12)
 (b9:J69 x6 x5 x13)
 (r20:xcH x6 x14)
 (r21:xb9 x6 x14)
 (be:x_A x18 x37 x15)
 (r23:x_w x19 x16)
 (r24:0<=x9)
 (r25:0<=1+x20)
 (r26:xAz x9 x20 x31 x36)
 (r27:xcJ x34 x31 x18)
 (r28:x9j x34 x31 x18)
 (r29:0<=x23)
 (bD:x92 x23 x34)
 (r31:J5F x11 x21)
 (bu:J6c x22 x24)
 (r33:xAC x36)
 (bF:0<=x0)
 (r35:0<=x38)
 (bE:xvq x31 x10 x0)
 (bx:xK7 x31 x10 x0)
 (bB:x9j x2 x10 x19)
 (b7:xvw x31 x18 x9 x3 x17 x2)
 (r40:x85 x32 x27)
 (r41:J4p x33 x28)
 (bC:J5T x33 x29)
 (r43:0<=x19)
 (r44:x9g x0 x30)
 (bq:0<=3+x4+x21)
 (bj:0<=x37)
 (r47:J4q x6 x21 x9 x3)
 (r48:J4K x6 x21 x9 x3)
 (bl:x_v x7 x31 x18 x22 x9 x3)
 (r50:x_u x7 x31 x18 x22 x9 x3)
 (r51:xKI x5 x31 x18 x4 x9 x3)
 (r52:x_y x5 x31 x18 x4 x9 x3)
 (bm:xKF x8 x31 x18 x37 x9 x3)
 (r54:x_o x6 x7)
 (r55:J5a x3 x4 x12)
 (ap:J6N x6 x5 x13 x35)
 (r57:J6H x6 x14 x7 x35 x8 x18 x37 x15)
 (ba:JbA x21 x22 x33 x10 x31 x1 x3 x35)
 (r59:J8t x18 x38 x1 x10 x19 x37)
 (bt:J4E x19 x16)
 (r61:0<= -7+(-2)*x21+x22+x33+x3+(-1)*x35)
 (bH:(0<= -2+(-2)*x31+(-1)*x16\/0<=1+2*x31+x16))
 (r63:J4Q x31 x10)
 (bf:J53 x17)
 (r65:JeO x27 x33 x38)
 (r66:JcO x33 x4)
 (bA:(0<=2+x23+(-1)*x34+(-1)*x31+(-2)*x18+x21+(-1)*x6+x14\/0<= -3+(-1)*x23+x34+x31+2*x18+(-1)*x21+x6+(-1)*x14))
 (r68:(0<= -1+x11+x22+x7+3*x3+(-1)*x12\/0<=(-1)*x11+(-1)*x22+(-1)*x7+(-3)*x3+x12))
 (r69:bZV x14)
 (r70:JfM x23 x27 x9 x21 x3)
 (r71:(0<= -2+(-1)*x9+x11+(-1)*x21+(-1)*x19\/0<=1+x9+(-1)*x11+x21+x19))
 (aZ:(0<= -3+(-1)*x11+2*x6+(-1)*x13+x22+x4+(-1)*x21+2*x9+4*x3+x7+(-1)*x12+x33\/0<=2+x11+(-2)*x6+x13+(-1)*x22+(-1)*x4+x21+(-2)*x9+(-4)*x3+(-1)*x7+x12+(-1)*x33))
 (bG:(0<=x3+(-1)*x4+(-7)*x12\/0<= -1+(-1)*x3+x4+7*x12))
 (r74:(0<=1+x17+x3+x4+4*x12+x11+x6+x9+(-1)*x5+x13\/0<= -2+(-1)*x17+(-1)*x3+(-1)*x4+(-4)*x12+(-1)*x11+(-1)*x6+(-1)*x9+x5+(-1)*x13))
 (r75:(0<=3+(-1)*x11+2*x3+4*x12+x7+(-1)*x31+(-2)*x18+x9+(-1)*x6+x13+x21\/0<= -4+x11+(-2)*x3+(-4)*x12+(-1)*x7+x31+2*x18+(-1)*x9+x6+(-1)*x13+(-1)*x21))
 (r76:(0<= -3+(-2)*x23+x9+2*x18+(-1)*x37+(-1)*x15+(-1)*x31+(-1)*x34+x33+x38\/0<=2+2*x23+(-1)*x9+(-2)*x18+x37+x15+x31+x34+(-1)*x33+(-1)*x38))
 (r77:(0<= -3+(-1)*x4+(-1)*x21+(-1)*x12\/0<=2+x4+x21+x12))
 (r78:(0<= -1+(-1)*x18+(-1)*x37+(-1)*x15+(-1)*x34+(-1)*x31+x33+x4\/0<=x18+x37+x15+x34+x31+(-1)*x33+(-1)*x4))
 (a_:(0<=1+2*x23+(-1)*x27+(-1)*x29+x32+(-3)*x38+x22+x7+x9+2*x3+x33\/0<= -2+(-2)*x23+x27+x29+(-1)*x32+3*x38+(-1)*x22+(-1)*x7+(-1)*x9+(-2)*x3+(-1)*x33))
 (r80:Jfk x11 x17 x4 x12 x9 x34 x18 x10 x21 x19 x16)
 : False:=by
 exact Gap74.uci (jYk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38)
  (b 40 (b 20 (b 10 (b 5 (b 2 yYI (b 3 (l (q (a yBj x8P))) (b 4 (l V1d) Jhp))) (b 7 (b 6 (l (q V1e)) (l (o JhN (q V1f)))) (b 8 (l yOw) (b 9 (l (q (a JZ1 Jn0))) (l (q V1g)))))) (b 15 (b 12 (b 11 (l V1h) (l (q (a JRn jVC)))) (b 13 JQs (b 14 (l V1i) (l (o V1j (q yOx)))))) (b 17 (b 16 (l V1k) (l V1l)) (b 18 (l (o JkY yB8)) (b 19 yFe JZ9))))) (b 30 (b 25 (b 22 (b 21 yxL JRR) (b 23 (l V1m) (b 24 yFf JmY))) (b 27 (b 26 (l yxQ) (l V1n)) (b 28 (l V1o) (b 29 (l (q (a JRS Jgq))) Jh8)))) (b 35 (b 32 (b 31 (l yOJ) yMb) (b 33 yYL (b 34 yz1 JgS))) (b 37 (b 36 Jn9 (l V1p)) (b 38 (l (q (a (a jV1 JfS) (v 0)))) (b 39 yDd (l V1q))))))) (b 60 (b 50 (b 45 (b 42 (b 41 (l yOI) (l (o JjV yOK))) (b 43 (l V1r) (b 44 Jh9 yJp))) (b 47 (b 46 (l (q (a JZb jVW))) Jk9) (b 48 yDp (b 49 (l yOA) (l V1s))))) (b 55 (b 52 (b 51 (l V1t) (l V1u)) (b 53 (l V1v) (b 54 (l (q (a V1w (v 3)))) JoO))) (b 57 (b 56 yFg (l (q (a JZa xed)))) (b 58 (l V1x) (b 59 (l V1y) (l (o (q V1z) (q V1A)))))))) (b 70 (b 65 (b 62 (b 61 (l (q yFh)) (l V1B)) (b 63 (l (o (q (a (a JfZ JhJ) jVr)) (q (a (a (k 1) JhV) jVc)))) (b 64 (l V1C) yOD))) (b 67 (b 66 (l (o V1D V1E)) (l (o (q (a jV0 (v 4))) (q (a Jrn jVY))))) (b 68 (l (o (q (a (a (a (a (a (a yBL JfY) jV1) Jgo) jVW) jVQ) jVK)) (q (a (a (a (a (a (a yBN x8P) jVt) Jgq) jVx) (v 6)) jVq)))) (b 69 (l (o (q (a (a (a (a JYe jVO) (v 7)) Jja) jVN)) (q (a (a (a (a jVJ jVb) jVF) Jj9) jVI)))) JjO)))) (b 75 (b 72 (b 71 (l (o (q (a (a (a (a Jkm jVm) (v 9)) jVx) (v 3))) (q (a (a (a (a yz2 jVX) jVC) jVW) jVP)))) (l (o (q (a (a (a yFk jVG) jVx) jVi)) (q (a (a (a Jru jVJ) jVW) jVh))))) (b 73 (l (o (q (a (a (a (a (a (a (a (a (a (a yNN Jgi) jVk) jVO) (v 4)) jVx) jV6) Jgv) (v 7)) jVN) jV0)) (q (a (a (a (a (a (a (a (a (a (a yNO Jgh) jVL) jVb) jVY) jVW) xKA) JgA) jVF) jVI) jV4)))) (b 74 (l (o (q (a JjJ (m (-7) jVI))) (q (a (a JoI (v 4)) (m 7 jVI))))) (l (o (q (a (a (a (a (a (a (a (a JQm (v 3)) (v 4)) JiZ) jVG) (v 6)) (v 9)) jVE) jVL)) (q (a (a (a (a (a (a (a (a yNz jVP) jVY) Jlj) jVJ) jVQ) jVC) (v 5)) jVk))))))) (b 78 (b 76 (l (o (q (a (a (a (a (a (a (a (a (a yx5 Jgt) JiZ) (v 7)) jV1) Jgo) (v 9)) jVQ) jVL) jVW)) (q (a (a (a (a (a (a (a (a (a yx6 Jgd) Jlj) jVF) jVt) Jgq) jVC) (v 6)) jVk) jVx)))) (b 77 (l (o (q (a (a (a (a (a (a (a (a (a Jg7 Jgy) (v 9)) Jgq) JfW) jVo) jV1) JfY) jV0) JfR)) (q (a (a (a (a (a (a (a (a (a (k 2) JgJ) jVC) Jgo) x8Q) jVM) jVt) x8P) jV4) Jgg)))) (l (o (q (a (a (a Jg7 jVY) jVx) jVN)) (q (a (a (a (k 2) (v 4)) jVW) jVI)))))) (b 79 (l (o (q (a (a (a (a (a (a Jp3 JfW) jVo) JfY) jV1) jV0) (v 4))) (q (a (a (a (a (a (a jVZ x8Q) jVM) x8P) jVt) jV4) jVY)))) (b 80 (l (o (q (a (a (a (a (a (a (a (a (a (a (k 1) JgJ) jVm) jVw) jV3) (m (-3) JfR)) jVO) (v 7)) (v 9)) Jgt) jV0)) (q (a (a (a (a (a (a (a (a (a (a JfZ Jgy) jVX) jVd) jV5) yDt) jVb) jVF) jVC) Jgd) jV4)))) (l V1F))))))))
  (d 3 (d 42 (d 57 (d 54 (uBk 0x21a04294ac981c7a2242be170) (uFI 0x890529593038f4493e170)) (uMC 0xcf3c93cf238083cbd00003a5d278)) (d 62 (a8 (n75 ["$3cAF(0\\&GZ2~6,H5k_;","=Q6)U0a8;LrD}19HcE>f","RVf`5{hc$W79}rU'>Lz8","C'vo\\<5MLmq5yCFrg^HB","/Ck+jN;2AteFL'+Vn^8#","==;>;heDjd^wL;|x`<5M","_N3HO>.hq&r`lnkt;)N3","bb58O^0{scnf5rRGC@Cs","(nBsE7XFr<c{OO[MP]jr","zg%,965+usORComT8D`y","`AS[X]{?q1gj*MMOx{6&",">IY%Pvh>B~*CqRijm?Ty","*&lBV.uPbNy'wA}.Rm0$",">8Z<.3$LvmyX1cp/<ETI","@1}}6;(edt{dUAGU;|:_","A8WX`6y>RU>tF:7Bp+~$","+)yi'`D(Bxe3,lJexsxS","'>h&a#R&A]be)5.%5PHh","9NNg9dK*C@J9g($21IoD","o0OulSR~'dCov</T\\'OL","d5qc@3QNjYtBB(h9y9\\d","l;$lk5vJ9pM>\\=dAz@=~",":t%jnb<m,Sc_\\TLv_0YV","UsH?y~aL|rP75Fa:XC*]","2|`4[.e3k]8rDcEs:aFg","6@ibdlt|T$x)|(x'2=wS","584J80/MuOizVlj';kn7","iDh$C'{)o%fps7l&/?qB","A(JOyx'W4qfpfAr_:@i`","&eLjw*83HlcFCuo=6nnm","8R>8S'A_g.o08@krs$2I","F5C+^NQYC9JzU.o3g~<2","B^J`biV65)#]D}qF$r&V","_p;F&:^Ith~Vv'Up$F`g","NlJ_QOwK$Kx@eT[={n8T",">Q$+DYGY(pf44_f1+~;s","9&APH,:35MRKNKSdr(e_","*uyC&$P_6He4ywws=b=V","TD&Cni]D\\<UCxHiDw#st","??>iM&iZA~v<]$dzC3^g","6;SR>u&WeQOd#P+b^3b9","2|=w8FwD.MenN^>:zj@"])) (d 63 Jx (d 41 (d 57 (d 54 (uBk 0x21a04294b4881c7a2242be170) (uFI 0x890529691038f4493e170)) (uMC 0xcf3c93d31f8083cbd00003a5d278)) (d 57 (d 17 (a8 (n75 ["I#eU%>7XPk6ZoE'Hm4sk","zM'm0khYOzF,>pvL:u5i","l8,#yZ@s5uUpk<wR;P#K","<XTbYmt*Vr\\eWL\\rlPYV","L(M8xoUDS`HRxnX&v4)}","G]QAYcv^vVa[i&~fk{4Q","SkFkOG0/^dB){4qb(h~=","%^SeJN.3s<;`g*_r`Tb$","CK/<jh>wYhro+U5c#=PA","5D)~%hmMz=1'k{Q;\\d5t","ENt,qab~}2$&rlb`<Koz","Q0V[bxUpa%f.H@mNG,oy","UOp)gzsEY_4$/OCH1v*J","fROb`D5XBWfgck`aTH#M","9eqjkHS_jxGv;@ieXq:U","@/='9\\(Qcz{'tFE\\nWF]","&)b)a|$3Bnb[(skMFP?_","Fn6<:4*lF[Ij,<mT_{#q","n:*TIlqk/F%S7AtE|>1B","E&yl7})IdfRSv:D^mq.O","e6%`4I;I)[{4s@m&EtAi","1=DQEKVOFHT@_j=}U;Zu","tuLz69u|?<*0ux2]}3}=","%$BLeC}2eh`T`0)Ao7Cy","hBM'tm[wzX=#Te5iDfC%","rhyr_W%~'x4A7tXdD68O","bK/g_:[K*FMDT=zcQ<jc","RZZm<*>_C6]W'si$?]Rl","vXKV`Ftt$\\N}q6/7<wj4","/J'%&%@dS#Vq9I'^mY(Z",">Wm=p,8bV]W:WJ$6~Hr}","oF6AcUg{i+Uqx+~Ax4@}","X6Fr3g(SI/idx;<fT80M","6p?aVn|fYY?_VHf{eVLA","DbPKJqx,2ew?Z%vt%=QO","%`]e(RLaa[TCSV9&f$M,","f%@g(%/b}C^ia|@u~wJ_","FjaScuc<mw0gepvdRMis","e'GtdMc+A@137GbonOCo","{_Q8x=y^UQ`qLagkn8:^","&n]++c6j?;u|j6Rkdl[I","u8+a0@E]$x>`ri1yiw#k","i~)A<Tni<RsW6'w64wg)","3KNeWO,gJ/]J(oXA}R$X","3`^BzxlDQg\\q6(]amWan",":lo`p&N=S,w0Aw_kzIfx","Q~+G//Otf0A_D\\EJY{Cs","6Y2Zby6lIt&/^gZ"])) (a8 (n75 ["0K`7q`b~=nbJ]EWvP@xp","eS]Vhi`^1^l::3(cV:Al","be/\\{RSn9t(dZU/k*njM","ViOvdOTi*sDYM(5g&kUy","XNj7VyAE'3r;h?d_OoN8","L{\\|.Ub[[H?XKKjluQW}","6NUluFfAPF4b\\4CJ9{\\D","|&nqW\\2ZdjMr{wx3dbL,","<Leh]'/zY`qnOROtE99e","HIGl0jf'0J*(|95X1Fga","hFB32+/6U+S7PQb`.*6W",")9b1T{X)'mKAsUXdVggY","[hSh4*a/a\\98e5i,Wg&q","#3c<C{fhz#qd%K0gH'=L","6h$&FtW7&*7^q_@L}2aW","nn&~F@9W=EcOk5);Ag65","y~tSIt;%H1UZ}#&]uIKd","b&tX3^3`RN\\:on(8(S^C","QwDF4ZhypbXeGGOXz]KC","Tos;YV#@YEcVk6@Bwv9h",";8&Z|(loTuS{A/ViOVj4","{:1ed@X*l`(dJ;3tgnQ0","fF1NxbmI3,[Y$4dDA~G$","qlVL>_mjVte?H_r8SmX:","f;K'#*&a:Z85iH7GoQx,","8\\X<L|8hEk\\hZRPm1(2+","^ZiSA&Lm(iB<}Ws@5kai",">qQ%G4`{$W&1qC>PbL9M","="]))) (d 67 (a8 (n75 ["=#RdB)0q&x`:BEy:Qh~R","W$N~n`+?>prx&lWGf1fp","fC#[~hhR+wiljn~FGJm6",".mb&mg&(zs\\&byu?eGl#","JD6i8*M$f7ka[MdkCu^v","KM|1&e=(&6=qJZ~~ZUCd","D%\\=#&mvx+nMO`}Iv%]O","wxO`:RhVH3&=Bo?1P71c","x0;g#$?cI)oU6j]SGFAb","7MA9z7F7x3X1?t=LjM./","8|,$Qsb.UUlKN:k)::NT","vX1Ohu%(Sl+[d}P]}c>_","L8G4z{TkP;D%OLi3I]?,","oo?zJLg$L:3^y:?*ao$^","0{A(,nLo@K|$BQX@l(kN","hL+]IqReI,eT|TQ%N|.s","YZNUYJv\\52E7+wt932dm","QLA&e;Pn,?r:Jsa\\,RuX",",yQ@t4bv$ZzMhqDN<LV@","%#x<DUZ+d@QANSJ<N;A,","(y3dS;v1o8k<aQV.3rn]","D,JEw(A+M8G0my%=INJ*","g<5`E?p'MW<SOSh{.c@&","@$s,=;AYWn#vl~GL\\\\{m","|'FTtBK[BRagvclt02'e",":9H;2UuS.IGIxiksHVjl","UU,kT_K}*zuMyz/vNae]","&l>?oKT]8>o\\>T_}pX%M",">wYI+ub{NISx{e.yqq{o","CCoyKZB69W<24t'1X.|r","ofsYh8$955y*v]q/6#x~","_aqx\\Bee#F=ZL]]Ll'c@","F{ygF2.FH#GNlYDc(BiX","^;KG,T+?v<yo7G>:asrn","Af)2n/5WNqp$`j'MplqV","\\R^xvA)(L49P@JeWC#y_","mfv<M.))RQ9<KVoTNA]^","1oVDCsC`j4%E_DW~X]Qr","%xYXA|(NbzI%&ZXu5Z&D","kH,B1f#eKg?@mCu$}He@","&@F{L&m{?K%FGp6uRE,D","]y<YbY~syNk9o33FY_\\*","*qBJ4)o~+(}bMQKdWF/]","wzwbDMS&[cyka]0k=T%&","kGG<K?0~K+/Paz,#(|\\G","*VT2c|)d=k@S;w?PXG\\'","h,G>dTZ~M;rXfK$=l#q+","4ILolddYNU?~M7,h2fwb","IWHrb'lvX,0w=~RE:5&@","HT4h7b6[@L)"])) (a8 (n75 ["rl^=O\\FvzXC%QFF@$8kX","S+Q:iD'N~4m7vD]Cl:wk","OUCUjq+'zRz0LNP,]Osr","FI_2`KeoMCNymt#(;9Ca","8_Wq=j^hh(4/'t{6mHTf","Ls*JckD%=DYRg8%lbu~6","HHFpZoin+k@]a*S:cIrh","HjFBpzy|.BE1,0mI{8p>","JPrLu5lNPu)A^FO]3t94","C}$K$fjb@Yy%\\&*Qr;YT","_=os0TsvDA'~8)juAdS\\","l1hio>d)WM@U,M+Tu;aQ","gn'`]=Y\\UCTb&i)B3o}P","vNsMr2](QE{N8qznSn}o","vjR647i]Cmn}U3>k,#ha","h;,'6z1N?ft]ed/]%)h;","t{SxvE<gE't,|_}t?TSp","(GfX#1[T#K7U3<TZA([+","A=I#C)NdgV*KA[gL6l%M","R&3]0yrQrH&<I+uQG51;",">reIv~xpR8272aYx&,35","&33,71Z:xF()Kp&eX1WW","e?E3;H4]b[j$+lso./Wu","aULn=Vj(tE{jpkRWC<o$","Zb/=as`8T[t^Zh2\\'^l<","o*NcCV7N*M%1;+>PDIQ,","C=fe#(w+Q0y'|)O3;<v2","H+ToTdxj3Y$ejQL;DL7d","T_&u`j+a4&Q6OGd9\\GUR","3Nl0G`E.Eij<UZ3Fp?G(","xNg';t).hVWs/4xp)@uE","YsPf.i:[o;}td+](^J^8","Dm1=#i\\2*m7ZNx&NcOS6","k}Sc7Ctv=u4cA>"])))))))) (d 63 Jx (d 71 (a8 (n75 ["/:lQg_uy'S~0#}@zKgWU","cSH$QV\\Gc\\[OlugNj.p>","J'=P~:W\\\\3sRDrlf(2nC","CjEy||h#PC`Sv4`@.RZ^","ISAKydJ^Kz{y}Qj7,UdR","XRdZN`q)hMYa|6c>>lop","/c&8\\fRe3<Zw*fmwwiPl","wT4)[N4A^$&3NPS|j&nh","ntsubpQ3{]]8y87Iwv~p","M:e2+'/%bK8l.?|8r4.0","=A)~?;Hl7GA7&AMKU<'2","|K&N5Vty4ep?%MGt6)Dl","Xx]@tgedCA~E.K{;7;kr","*50}\\(QoT[;WozNGQzF)","w{1;QJSuT9(*]xI_oL2$","()HPl9MQsn@5O]ke5^n4",",kOh]jn^FE]FF]q@6wAO","|3M;EW>H<Jr>&&U$_SsY","ou0a^f"])) (d 42 (d 57 JAM (uNo 0x33cf24f3c8e020f002500003a5d278)) (d 17 (a8 (n75 ["$(K0pX~'s9Y./<\\r_`R{","9VN/^u?,`jT{b}b)$Ynp","1s#*AQnRmgRn+20dR'LF","50u3Ngjnv%S._^[E7#,e","c5sr{Sk&KvK]btUJj*L+","|\\%gsAC>'K%?}*}=MKj>","%9;T'd\\N20$cc1Tc>CI)","F38vy%+/#WOq<a@w:Ejk","t@$/xQw=yT&7EV:qK:8N","cmCnD84z#@PmK#cz&;3b","X6,,Q6B$*z7sDQ.7|lDw","49.Y&&_e.#xc;0X9\\q]J","%QDISDq@d[Z4Zin/BTSK","<II56BQ#708H2^W4f;@4","68a^^duE7'KSS7?1W(^%","R)_wHkl^.[nT,=pbb9*c","AJihRk/J=+VY2RJ@u[/^","V@#gOMvrI=gV0_Y*0%%N","g6<0U+Z+01.re)>pe&OR","6qXK}|SC|A?h*&J\\}'8%","m'fH(Q4@2@$cRJN[/a=.","\\l2f[)qlT>i<w}(`aS<d","l9b@n3DlTQLrzo:|,Gee","jmw'DE\\@G~oh36m8{,gY","hwgxM>cQeJ`?gEJ;rd{@","0^hSN%TLlx'e6VwQ$t_%","8Q;Q/n/pO%Opmmn0R\\]3","i46i83II|Niz$O{e<{^S","t3#s'}?*~u2fuLkxR=TR","_c)[m4Im|&#<hy*s%L6I",";tLqIK'zu:Js)yxuv<'Z","xMiw^qgekh|4GQ`P\\>M&","P7YNa@Tmr:Qh@K=~*pr7","]B~GLuZq\\li;(0#UeI}:","BzWK/XAD1.@s2YbH`8Xe","1%nP9>9Dn)Tp#do@b:\\v","l5PkoHyj*TE0fV5Y.<.]","5:oKw&%kigq0Nfh7yX%N","P~O4v,EQ;HE`s?N$.(Wx","Q&K0Tsn]hh5g`L.5mEYq","jfIfxzm}WA\\3p.Be|%9v","neNZ`TP]b@s=;H]nuafH","E$HUdAuzchbnk~n:ZOy6","9zzt)CnIX%wTF~aSU;{W","SbCs/<>Hzu[crK3#.)<Q","6y9D\\l4qr?wD\\G?CjeES","z<jx+*WBl'4EZ`UY>;{$","2t@D3bd.|st3P^<<ZP>M","1,N8fHfMtXH]Ht%O4Q_#","LcvyHE5ruvNg8dHP=lJM","SQ@{E\\7&_a5iJvW@ckO4",";Q8WEGW2KJ`Sq*X9sQ<6","k@,sgO1#YE20Vv(C(NbV","]sQ^fM>OS':G<u'EDo`l","aqi$XIm<UENqxAR/F~V@","n{NOf'M+sGTl%I&)=x{[","7EIoSjX3^%g0_0PhIOq<","KEU|Q[*lPucP.;@ey==`","7np@`'iAr0KGy5XZpN2S","s^nSxDIH(X~f*g5_X,r4","[1Htta+mdkn=V2N$|bmL","+g0N@CgUTjaS4/JT}|'$","@eFt<j+hU9m)ShhGiLN^","|LG1(+358TyQ1Ht^\\ged","F(=tMJiVJ)5}HBL4Ct4J","2l5<bT*;FV6%n*e)\\FMq","+G$EXKv3H}.uQaG$rJ,]","_0D.oNrRhYXdb*(vKMXH","B)\\E@bGV*fnm$Y3o`u0i","?QO6|5$);?P7>R|,0};a","='&sI"])) (a8 (n75 ["$]wWWdV&`@NR0)g{>\\Px","O6=TnI`bBM.me(%$o.Md","swFUR1bN{W|JX`Ge&oH?","c}I:NiP4`z|k{a3(glk;","VCz9uy#:m4kYHT4~oA:W","r$d?Q#;OXUgQ$S(#K_x<","aQ,`TV2Gy%D0M?eN\\mmt","?FWE(%v{e.t36GnB5tEw","|Co{3bt>dasiY#}(j.^L","/$#sv4oC{U~.d2CC:U]b","`z)%pG/~;~gjDh$spuLY","`BPEF')nCKa:`OiE5Ia^","Q8@{~#r1V^?P=s/mvZ{O","|+i:gJ\\/K6M(H{GQP{b`","3#Y?h(~o>9p,ZtySu9zN","a#DsszAhS0H&(5\\:7Kl{","g#S)<CS[YeV3Ng2lKNOT",";6{C^4O)br%^^WlAUS')","W`v@3K7)EBr\\ruhi'T_h",",xjaR.oZFZ5%8@uj^nsJ","7t/F_NH?fGcZd8_s]P}V","T0B|*`ZsQ91D5'7B{8MR","lKClZ?'4/[{9Tu;C%oDl","t1K$~v0654Jn7xP)Q/b0","\\oM*4,9\\sUK]g.?'kggB","_MD4GGT|L3,0lI?^{/tH","r#Gbk%))'dM9_J/rtz2O","_ly;~BptvJk3~yVV^hSf","W(:^iL+7X<aD?oX;rjbI","Y/$1ZkuaaQ}pud^<Y\\?E","[Mfz5smzI\\]naVY%$)p=","eE,zV*ti%_E8x7omI1<a","]moQR}2)SUXRp`R{+D8`","?VvL,HR(=qRzYgl.QC[y","\\kW<9om'p4]EKx8`IgIF",")FmtAyYAjZ))N\\0Q1T4]","HYQ7$Q)iv'qHq`/,'xor","HI&Zc+m8j[~]jd?)K9Mp","uCA?Y,@efPvYqQuK%*`U","N)[_x%`/zu/+/v2{Gg~W","nPs}fa6FaozrNQvWt0^|","sB6C2Rl\\=.meq9:FEk$[","PX=+:YNV,xqW36]iG)Y)","tS3_yx>q5'>}@*OX])kA",";{i(%A=1zg&y]PI&r67V","N6lY+E9kJG6ZmXu32c%n","Hk}#PJ&>%6|C`86zxw,$","nN]39%e)cC@z[N`~8NZa","OP2JbG}@qa?E<?gXc)0e","u<6yv(AU]s5'Tt+zu?37","@Udp/PB2{#E68:G;h;}:","QFpv~us8whkP~Iy_Cx@l","i.Bk8~J#o}xc=dgy/ckK",",loz0/4ddTyDGKSp8oN7",";9,7[jbP]@3,oza#%=TN","upf%_4xb\\[RTI=)|?35^","QoFb&1I;p*BdX_#].s}=","7dL)nDKp.0X3LM_prx7o","p}*oyF'^.T'~\\{4t,m3P","\\=AwVVDB0U>}|Pi`_G+3","*=tZvi/Pae\\f6h@a?BUK","ni1\\3~{/A\\8P}o18"])))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨ao,r16⟩,⟨bo,⟨r18,b9⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨be,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨bD,r31⟩,⟨bu,⟨r33,bF⟩⟩⟩,⟨⟨r35,bE⟩,⟨bx,⟨bB,b7⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r40,r41⟩,⟨bC,⟨r43,r44⟩⟩⟩,⟨⟨bq,bj⟩,⟨r47,⟨r48,bl⟩⟩⟩⟩,⟨⟨⟨r50,r51⟩,⟨r52,⟨bm,r54⟩⟩⟩,⟨⟨r55,ap⟩,⟨r57,⟨ba,r59⟩⟩⟩⟩⟩,⟨⟨⟨⟨bt,r61⟩,⟨bH,⟨r63,bf⟩⟩⟩,⟨⟨r65,r66⟩,⟨bA,⟨r68,r69⟩⟩⟩⟩,⟨⟨⟨r70,r71⟩,⟨aZ,⟨bG,r74⟩⟩⟩,⟨⟨r75,⟨r76,r77⟩⟩,⟨r78,⟨a_,r80⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def a7:=tree85 d (fun i=>[JAS,JAT,JAU,JAV,JAW,JAX,JAY,JAZ,ak,aq,av,aw,ai,aA,aB,aC,aD,al,aF,aG,aH,aI,aJ,aK,aL,aM,aN,aO,aP,aQ,aj,aR,aS,aT,aU,aV,aW,aX,am,aY].getD i JAS) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uMC),(uNo),(uCs),(uAU),(uKs),(uBX),(uDo),(uEL),(uAZ),(uL6),(uDF),(uUp),(uSj),(uCi),(uAG),(uR7),(uOA),(uAe),(uIC),(uKk),(uBJ),(uBO),(uDS),(uU3),(uP4),(uMS),(uGJ),(uVM),(uCI),(uA4),(uCQ),(uCA),(s 4 8 23),(s 3 10 24),(uHS),(uCB),(uOs),(uXE),(uEr),(uMG),(uAx),(uSF),(uEJ),(uUh),(uKg),(uNq),(uBg),(uER),(uCk),(uDY),(uM3),(uHM),(uGN),(uLd),(uOq),(uCG),(uIB),(uWg),(uLe),(uYV),(uTK),(uMe),(uF),(uFe),(uSh),(uAV),(uG7),(uCT),(uQV),(uaD),(uL8),(uCy),(uBW),(uMi),(uDd),(uNm),(uBI),(uC0),(s 4 7 20),(uDR),(uMZ),(uPv),(uYa),(uDs),(s 4 6 19),(uJ7),(uAt),(uDq),(uDm),(uMH),(s 3 8 25),(uBo),(uBm),(uDh),(uFy),(s 4 7 22),(s 3 10 20),(uOP),(uIV),(uES),(uVI),(uGy),(uEA),(uVF),(uJ9),(uNg),(uIX),(uAw),(uC8),(uJr),(uEO),(uAk),(uGx),(uDg),(uGj),(uSG),(uAf),(uYc),(uEz),(uJf),(uLB),(uAD),(uDr),(uDx),(s 3 12 34),(s 3 12 30),(uAC),(uCm),(uP3),(s 3 11 27),(uEK),(uEi),(uEh),(s 4 11 21),(s 3 10 27),(uDk),(s 3 10 22),(uIe),(s 3 9 21),(uC3),(uS),(uJg),(uIi),(uAj),(uMa),(uBq),(uGR),(s 3 10 23),(s 3 11 23),(uBK),(uJF),(uH1),(uOY),(uBP),(uDL),(uOT)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 6 8
theorem qRn {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38:ℤ}
 (r0:xce x23 x11)
 (r1:x92 x23 x11)
 (r2:0<=x24)
 (r3:J4C x24 x23 x34)
 (r4:x_z x24 x23 x34)
 (r5:0<=x25)
 (r6:xK9 x25 x34 x11 x9)
 (r7:bZx x25 x34 x11 x9)
 (r8:xce x25 x17)
 (r9:J5U x26 x23)
 (r10:J6i x26 x23 x9 x20)
 (r11:J5H x26 x23 x9 x20)
 (r12:J6L x27 x9)
 (r13:x9g x27 x26)
 (r14:J5I x27 x9 x26)
 (ao:0<=x28+x38+x3)
 (r16:0<=x28+x19+x4)
 (bo:J4x x28 x38 x3 x19 x4)
 (r18:J76 x29 x32 x38)
 (b9:J5y x29 x32 x38 x0 x4)
 (r20:J5d x19 x30)
 (r21:J4B x3 x4 x12)
 (be:J69 x6 x5 x13)
 (r23:xcH x6 x14)
 (r24:xb9 x6 x14)
 (r25:x_A x18 x37 x15)
 (r26:x_w x19 x16)
 (r27:0<=x9)
 (r28:0<=1+x20)
 (r29:xAz x9 x20 x31 x36)
 (bE:xcJ x34 x31 x18)
 (r31:x9j x34 x31 x18)
 (bx:0<=x23)
 (r33:x92 x23 x34)
 (bG:J5F x11 x21)
 (r35:J6c x22 x24)
 (bF:xAC x36)
 (bA:0<=x0)
 (bC:0<=x38)
 (b7:xvq x31 x10 x0)
 (r40:x9j x2 x10 x19)
 (r41:xvw x31 x18 x9 x3 x17 x2)
 (bD:x9g x32 x27)
 (r43:x85 x32 x27)
 (r44:J4p x33 x28)
 (bq:J5T x33 x29)
 (bj:0<=x19)
 (r47:x9g x0 x30)
 (r48:0<=3+x4+x21)
 (bl:0<=x37)
 (r50:J4q x6 x21 x9 x3)
 (r51:J4K x6 x21 x9 x3)
 (r52:x_v x7 x31 x18 x22 x9 x3)
 (bm:x_u x7 x31 x18 x22 x9 x3)
 (r54:xKI x5 x31 x18 x4 x9 x3)
 (r55:x_y x5 x31 x18 x4 x9 x3)
 (ap:xKF x8 x31 x18 x37 x9 x3)
 (r57:x_o x6 x7)
 (ba:xgy x7 x5 x8)
 (r59:J5a x3 x4 x12)
 (bu:J6N x6 x5 x13 x35)
 (r61:J6H x6 x14 x7 x35 x8 x18 x37 x15)
 (bI:JbA x21 x22 x33 x10 x31 x1 x3 x35)
 (r63:J8t x18 x38 x1 x10 x19 x37)
 (bf:J8t x19 x37 x1 x10 x18 x38)
 (r65:J4E x19 x16)
 (r66:0<= -7+(-2)*x21+x22+x33+x3+(-1)*x35)
 (bB:J4Q x31 x10)
 (r68:(0<= -6+x14+x9+(-2)*x31+(-1)*x21+x22+x3+x33\/0<=5+(-1)*x14+(-1)*x9+2*x31+x21+(-1)*x22+(-1)*x3+(-1)*x33))
 (r69:JcO x14 x3)
 (r70:J4Q x25 x17)
 (r71:(0<= -3+x14+x9+(-1)*x31+(-1)*x21+x3\/0<=2+(-1)*x14+(-1)*x9+x31+x21+(-1)*x3))
 (aZ:JeO x27 x33 x38)
 (bH:(0<= -2+(-2)*x23+x9+(-2)*x31+(-1)*x37+x33+(-1)*x16+x38\/0<=1+2*x23+(-1)*x9+2*x31+x37+(-1)*x33+x16+(-1)*x38))
 (r74:(0<= -1+(-2)*x11+x18+(-1)*x37+(-1)*x15\/0<=2*x11+(-1)*x18+x37+x15))
 (r75:J6a x10)
 (r76:JeY x6 x7 x5 x13)
 (r77:(0<=1+x9+(-1)*x27+x3+x12+(-1)*x21+x33+x38\/0<= -2+(-1)*x9+x27+(-1)*x3+(-1)*x12+x21+(-1)*x33+(-1)*x38))
 (r78:(0<= -3+(-1)*x23+x9+(-1)*x14+(-1)*x31+x22+x3+x7+(-1)*x18\/0<=2+x23+(-1)*x9+x14+x31+(-1)*x22+(-1)*x3+(-1)*x7+x18))
 (a_:(0<= -3+x7+(-1)*x31+(-1)*x18+x22+x9+3*x3+(-1)*x21+2*x33+x10+(-1)*x1\/0<=2+(-1)*x7+x31+x18+(-1)*x22+(-1)*x9+(-3)*x3+x21+(-2)*x33+(-1)*x10+x1))
 (r80:(0<=2+(-1)*x23+(-1)*x6+x14+(-1)*x5+x18+(-4)*x12+x13+x21\/0<= -3+x23+x6+(-1)*x14+x5+(-1)*x18+4*x12+(-1)*x13+(-1)*x21))
 (bt:bZa x12)
 (r82:(0<= -1+x23+(-1)*x14+(-1)*x9+(-2)*x34+x18+x10+(-1)*x3\/0<=(-1)*x23+x14+x9+2*x34+(-1)*x18+(-1)*x10+x3))
 (r83:Jfk x11 x17 x4 x12 x9 x34 x18 x10 x21 x19 x16)
 : False:=by
 exact Gap74.uci (jYk x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35 x36 x37 x38)
  (b 42 (b 21 (b 10 (b 5 (b 2 VxT (b 3 Ji2 (b 4 (l (q (a yBj x8P))) (l V1d)))) (b 7 (b 6 Jhp (l (q V1e))) (b 8 (l (o JhN (q V1f))) (b 9 (l yOw) (l (q (a JZ1 Jn0))))))) (b 15 (b 12 (b 11 (l (q V1g)) (l V1h)) (b 13 (l (q (a JRn jVC))) (b 14 JQs (l V1i)))) (b 18 (b 16 (l (q (a (a jVu JfR) (v 3)))) (b 17 (l (q (a (a jVu jVh) (v 4)))) (l (o V1j (q yOx))))) (b 19 (l V1k) (b 20 (l V1l) (l (o JkY yB8))))))) (b 31 (b 26 (b 23 (b 22 yFe JZ9) (b 24 yxL (b 25 JRR (l V1m)))) (b 28 (b 27 yFf JmY) (b 29 (l yxQ) (b 30 (l V1n) (l V1o))))) (b 36 (b 33 (b 32 (l (q (a JRS Jgq))) Jh8) (b 34 (l yOJ) (b 35 yMb yYL))) (b 39 (b 37 yz1 (b 38 JgS Jn9)) (b 40 (l V1p) (b 41 yDd (l V1q))))))) (b 63 (b 52 (b 47 (b 44 (b 43 (l (q (a jV3 jVm))) (l yOI)) (b 45 (l (o JjV yOK)) (b 46 (l V1r) Jh9))) (b 49 (b 48 yJp (l (q (a JZb jVW)))) (b 50 Jk9 (b 51 yDp (l yOA))))) (b 57 (b 54 (b 53 (l V1s) (l V1t)) (b 55 (l V1u) (b 56 (l V1v) (l (q (a V1w (v 3))))))) (b 60 (b 58 JoO (b 59 JQg yFg)) (b 61 (l (q (a JZa xed))) (b 62 (l V1x) (l V1y)))))) (b 73 (b 68 (b 65 (b 64 (l (o (q V1z) (q V1A))) (l (o (q (a (a (a Jgu JhD) jVe) jVB)) (q (a (a (a jVh x8Q) jVn) Jgg))))) (b 66 (l (q yFh)) (b 67 (l V1B) (l V1C)))) (b 70 (b 69 (l (o (q (a (a (a (a (a (a (a Jh4 jVK) (v 9)) JhJ) jVx) jVO) (v 3)) jV0)) (q (a (a (a (a (a (a (a (k 5) jVq) jVC) JhV) jVW) jVb) jVP) jV4)))) (l (o (q (a jVK (v 3))) (q (a Jnl jVP))))) (b 71 (l (o (q (a Js7 jVT)) yWe)) (b 72 (l (o (q (a (a (a (a (a Jg7 jVK) (v 9)) jV1) jVx) (v 3))) (q (a (a (a (a (a (k 2) jVq) jVC) jVt) jVW) jVP)))) (l (o V1D V1E)))))) (b 78 (b 75 (b 74 (l (o (q (a (a (a (a (a (a (a JfZ Jgy) (v 9)) JhJ) JfW) jV0) jVr) JfR)) (q (a (a (a (a (a (a (a (k 1) JgJ) jVC) JhV) x8Q) jV4) jVc) Jgg)))) (l (o (q (a (a (a (a jV2 xhL) jVZ) JfW) jVo)) (q (a (a (a xnV jVn) x8Q) jVM))))) (b 76 (l yMf) (b 77 (l (o (q (a (a (a jVQ (v 7)) jVE) jVL)) (q (a (a (a JjS jVF) (v 5)) jVk)))) (l (o (q (a (a (a (a (a (a Jru jVm) (v 3)) jVI) jVx) jV0) JfR)) (q (a (a (a (a (a (a yFk jVX) jVP) jVN) jVW) jV4) Jgg))))))) (b 81 (b 79 (l (o (q (a (a (a (a (a (a (a yBN (v 9)) jVq) jV1) jVO) (v 3)) (v 7)) jVn)) (q (a (a (a (a (a (a (a yBL jVC) jVK) jVt) jVb) jVP) jVF) jVZ)))) (b 80 (l (o (q (a (a (a (a (a (a (a (a (a (a Jg7 (v 7)) jV1) jVn) jVO) (v 9)) Jja) jVx) JiH) jVB) jVe)) (q (a (a (a (a (a (a (a (a (a (a (k 2) jVF) jVt) jVZ) jVb) jVC) Jj9) jVW) JjL) jVD) (v 1))))) (l (o (q (a (a (a (a (a (a (a JoD jVQ) jVK) jVE) jVZ) Jlj) jVL) jVW)) (q (a (a (a (a (a (a (a Jrj (v 6)) jVq) (v 5)) jVn) JiZ) jVk) jVx)))))) (b 82 Ji1 (b 83 (l (o (q (a (a (a (a (a (a Jlo jVq) jVC) Jij) jVZ) jVB) jVP)) (q (a (a (a (a (a (a jVR jVK) (v 9)) Jik) jVn) jVD) (v 3))))) (l V1F))))))))
  (d 4 (d 45 (d 58 (d 61 (jU 2103952 0x18008c04129e08d04123c51) (uMC 0xd34c93cf238083cbd00003a9d279)) (uNo 0x35c71c93cf238083cbd00009a3d279)) (d 64 (d 67 JAS (d 44 (d 57 (d 61 (uCs 0x84404245268880e1e442415182e1) (uMC 0xd34c93d31f8083cbd00003a9d279)) (uAU 0x858245268880e1e4449182e1)) (d 63 (a7 (n75 ["%IGqY(>?sQ8;[i|](jAH","Mj6]zU9s+<^NCEngq[`M","(CpebiwDArzGo+(\\MC)#","bRiq5$0B#AphwW7v>a=7",";i{]}wqvuN<]p0ETmrEP","RET]Xmic#U%_[qnG?}Xe","XvL<@/KDs?WpwB4rVo^_","by\\4d=|{4]kT.`,#uFZ?","P5wC^5(]YI}OG=prVoFJ","+UpaO$5{r?x1v^K#Y+%W","j3b#`YtECKK^yf2@2'Iu","J.*6H`]B]R8wd~k/hn*|","d?.:*I\\/|81:irc`gB4r","EP]xtu<^RJ2'\\5vSN%Ii","=X$h;}(6/*$e7n?fHDYH","L22jf;(DqL(F^=fX1/(#","nQ9MV0?=Z)6m&J)1+baw","PWYiP=sbXSD?ZAg~9'92","5zho2:(pGt@6HeC_m1Rv","?\\@UBGa>wSy_:?2G2\\sf","4PrnJlJvya~dS4J`rvAN","4D%e1j[w)Mf.Rz*5g*A~","R>`q^Ch&v9'[@DmVgZ*[","uJWoksK'lL.@7(aTW=]v","`*OQWBcutr4UsZ[+Kd%)","4C+:Hgf\\ue%e@sJJ4b{]","$=W<rLYS_6h,|j^@R}lh","p7\\lxTN>a$|$D8P4NP`^","d]jZd}vD_yb2l7hYHbwh","I35M^Vq*kG<qX7kT^I=y","`b>RE*}]4zVy;tH7\\HZl","iibz0s5f}tKC.:_o&bT*","[QOCW3#O.2?$<~JUQ)OF","0C.03TZV`%KqNzUm;0cy","$456.d?LI*H`Jgh$;E^>","1X&Y+h*v<&Dih]Wl0LU/","4}&O`_}63An9r.xv(S|2","4#m$I5S;0Dyk{M(HA%3d","t~WE//4'.IeU]MRVgxGo","wNZIy0<sv[{A)_*]T6l[","8N.GM|F5y[)'PT"])) (d 70 ai (d 71 JAU (d 7 (a7 (n75 ["$1,[QcwH*VC3?=Jgo:4N","@z1?@1HgkZKMqP5mh1Hm","m?<&/b]S=p'`UN43~}D6","&~nX8O6A`}i}9L%G`($;","ERf5Iy_pJ0Ay:U)4wHOl","Exg^E7TKt``{M#PYXcff","e'Qi}v\\r}7b8*Qn8{>Ci","6Ee<84:myq$x\\JOWl5)y","/xPm6v+i].}|[E?`3>M<","5S8}OQZa76^x`Ann0$7~","MuIMVNl2bN#_yV9,ssi%","<'I(7p=I<bn34ZEq}&=1",":IOG1,86%&EFXTQ#(D7h","7;EE4gbBgAvMF=7fOG.'",";x}z)/%B>vX_8qNTxobM","h7LCXC>lRfE+MfkJ]cch","x_&5B3}tXxnK?oVY`Bz[","s\\+Z/OCP1muX1i*b]c7K","|C?^&Jt(fp,_:`]H7byN","OFz_m8Y}%lCgP}Tjw}l3","E_UfWV%''Fk[lYZish^Y","N{Ih}%$kOITxy9J6s]=)","fUR91gRDv].lFS^Ypv?+","DDh.>hp+ZM~v}0YqR++P","5==t8rC<4E)i{B]huw{A",":I?;ts##G43qE_zdw2bq",".DR6o'4B.ot'Di6V\\[4U",">VG,jP(/Y]y?Do|27G\\s","dS;7*,uzL%$VdIIp;~@6","?2@+&M[u*K~t93c@F#2A","s)3#c1QH_5[Ga}5L+:Cg","aq\\3k]H\\`He'S8l':zAC","c?qVFs3?T4GQIs)QY)va","o;MoE37)n}A*Wx;J(J5c","{Ko1i6H#'1CBH`*K=05~","=46ayQEDfLU6zi%ER7@Q","XPVz]sIo+[}DQdXWIQ.F","}$/$<a]3ff`^Gw[xtQn>","ap_\\)*T?V(Er%rmC6liR","`)A&\\H$\\i/O^"])) (d 20 (a7 (n75 ["+Cs$nkT(3B?c5o9lgvM",",pI0H>O6w3JxhNoZ<Ff","gmKf#eSxmWa}<\\m&q>\\","HQ)iA$[gZe\\J]X8oYYW","KhBpsJjtU))DDzW?7`e","PG3+7k{l'?`%rZ'#j*l",":yi]}\\hmy+91A<HZ)DG","khUM*%pN'4PjWTNqwvX","]=;01?GJ(t2g14B@"])) (a7 (n75 ["293A+*B6HTg)D~p2t0>5","Zm/EZdZa?_rbQvmw|,ky","gL|,dr:z)Ckz)hoW=+3V","$i|%+.lia4mU3|PPkt%J","rVGdmeY%/}tqYbmIb{En","QtXOLHU5LkCcIq</hyCX",".Q@}?rcoVQ0lq`I$u@$z","+%Wf|uC6)%+PEp:TC,2\\","Qx1*hdGT~(Qo0f?W=Lu2","sp'd8>~w\\[|zDiM9#b@/","JTWx'i/9X=J>U(TMsJ(N","ALbU;>t>g\\`m+P<)Y8.M","t|^c}ef<{AAhoCG~52$|","C~4gxu`>[Mmihypw:fLt","M$sbv/S}C]*]cbZrr'Lz","M+nAb#nkP</f9:03:y@d","tmMyB%?1P{s~Jn8RybLy","$v%l*,:}aD1^Oceo:I&u",")s6|}_>U7@Vu489C6e9a","H?}v(7$vuh)~4%w1b2?+","o|?$VvY)z9sp*j1~_|8&","FBM@S.DV?`bl@a94|+KU","f0&WL5:#IU>'7J{#sJzg","U*iaXFc%F'fy2%/JXaf\\","JZCC,wlAQL5a$P~U(KcR","N.hCKe\\qP:S2d:G%@ikO","k0_3SBx~r6ETgRkuF2lU","X3F,x]T3NW#R6MQo%OBk","Ib4K;VUld$aVcNi8OtFJ","mW>9VpOTA&jm?4uH?*=)","h'\\>kwg\\uD<j^BH4Zgai","k__eJ~upSA?H4C#sqEOt","/jN~x(X<~)J+[&Znaa+W","/Q0ZH^:N6NpDhoP`S8#E","pa[YV[8]eJB$Kms|:S.%","q}FmCOb240iFKq\\W#+M4","ZJVNknOhOJPw6m>E$+Bp","IQHMvl7wQTn?tv@cLj5s","iF]|J8t4Z^}IT(2C&f8/","fkuaZ$T#vgKlr?%qnyP]","2H|7TJ2zR_rtUaDw=x8u","eK?EU7<5\\g/s{T9Kb1(O",">~Cb@'Y(%Qpc(5s(iDH{","/?Dg[SG:v}/2PmG<E*7B","IiHoyXCcqFM1I:DYq(y?","X^rdjT<I&q9UsUlv_h6D","90Q\\;\\y'W}OiET9U#sdx","&5QI5P_E+jQHv9nR^=%3","C8J(fe6L+,(F)?CgG})]","`@>T]q)c{[/5~[\\8I*&}","<@;9<IbmghF1^{OYTomq","i.^`H>%*^w[|uSuZ0Wp:","[f`044(t/D5[0M7fO8R3","oj?(d0:/AO.l;o3ktv=2","u"]))))))))) (d 67 JAS (d 78 (d 58 (a7 (n75 ["$i[n~Ps:4foe27)&E1e?","'Hdw=h\\OZe'}&Q@}^sD{","en\\qb`e.ltvW*be8Jt7t","{Z)BQb)ULoME@tG)UlkM","'@X{nD_nfhAFhuohm1`O","isM]*X%m@S'P^,]X+b)X","2Jr`4x>a;Zy`P3TPKQcH","q$ovttDKJ6IMGgSn{F:I","M[3<HZ:M*$7P)8}$f):i","(g3a~h}ltWsC0'n&yE:F","wIoew=sHn@)'etvm;_cn","990Kk2SqsYokyOO[GKbu","E][<|OfQbjU8r=^;B+9)","OOe&3j|kxOVRUo$St|>t",">=*Lo%oaLqsk83riT;,#","JyQ_`d]_1h01S&r,l+KI","5(K1hSKNSw0b&%_b.AdP","<q=PXWCJKj?3:MPl_N:l","V$N.P+oeKg{|3\\PFQ>LQ","~i\\V$W3`exkioI_O;EYt","RpjT2fT~|Fyz|f:,c*)A","H\\r\\D?@uwD7Q$=zmYgn(","/1]@TUK.vMEH.AjU,?~w","R|~^n;IC(sNq|8r%:k;c","=2C7s#bN$gy[,lQ~&/1+","%;lIyY*q"])) (a7 (n75 ["*vf2dr*[/fbb[n^7>eGc","_?._n9$Mo+&at)VQ@ZU\\","aH2eS1U`i,Q{/m?sNF97","vM15k{.{N(>HXkIt.kF)","4NQ4qQ)rBwm*3+YEyAg\\",":JP0MYeMhEZ%SFo&^o_U","=S}Mo+u'Zh[jfga6Qqv_","_^,[{s[jI};^QpY*__Ma","&+B6U_GqA+H#%[~?;'lK","9v.WZ0kku&2Rw|2y~esG","oh1FId./`mYK%]ABwv8F","p:%ilTaFtEA3>DG%zNO4","|$G;U+9CrqKy)>b#Wj4P","p>5Z5l>n*mIz8Zs)#)a@","'#d4D&$/HLlA39L>5[20","R\\@]8EHl[/smaF|2dFJ&","X4V]t.#0Y}7PM'T?g=o@","3+m'+S3()_Js{E'QQrjb","~DalUHH$~3a1BfY=<Z'g","X+\\OXd;57t9<jhp)?h3J","chcCqZ/[O90K_9$uyN}v","w)<Y%/0lBthF}GR<:=iR","'E;nTX/_)mf8,m/=d1y:","<c;ezt@\\v2bjlpc|PUgb","Z1@6T,;FpsVT~*3CAu74","?VYROyn:BSX$Qt[PTX^`","rp/l)>QqxIZ6Mng0J[P6","ug{Rc8W*Qx:w]E#Rzltk","dVJ?i*}r[<BXR}nYVwA6","H3LO,3K<>Vik'?Pb[}'#","szsq3qL;Wh#}A'Co|D/4","c|R9y6N4m[chfY.uRCp2",":ehE_*|\\pwlZ4~yI6V}d","2_Kid&DTvix3bloh_5Ry","dnEb(j1V23$c3NG~_e^Q","f]Ojj#e3}sE.QvLFJ<AG","U0f|$jNA|@|<+U)moLDo","<\\rNc6.eg@E)J8>,]eTE","pa'c:VP,"]))) (d 57 (a7 (n75 ["nuw?e|EKIV<^SdY<=9[H","fG=R,h$3E+([x&*mD=jo","W\\vf%Y@q]>F13UI^S_RC","mL/O/Giq:u.WaQgi59Do","O/Y|AybzCqnYzq%fqQcK","A=e9rw'Pi+x:J9VsKoti","R7e)=jZFM_>b:j:]E6Z<",":a1:vd)d#eZ[rH*7Oc2*","XrEcwK2<WP}/rME}Y+p{","?};Z|6Sn&&+r81t@vn6l","]7Na0&FX.IbB)vY,pR3%","Z2ml~thO'(F{gD@\\r5OC","J]Zazn|9ODuN1|0>SoTZ","(2IX|7\\P:NAYKZ#5gQ~w","hb,p`blc`iS7zXo*][KS",">J%vDAXQ+F`t0uBpNpV*","?1pK3|~bpF>`of9?6@[|","cgFtCSV6+Y~i1TU(BEtZ","kQmIoZo@\\~EBI:\\EU:Xd","d,lw8Dq7qFBO1Ub1SGhi","Vo2_@98o[+JO{}u)$y}h","EUN6qe_3B)U\\I'o~{L=Q","y{><,?DHAQimb^g]?gV+","x_d${JE}{<]X:oXzu+w]","v*MvDO;_<G{+IT9Hr,mC","rK0&a8cX<sHI^`k'`<=;","o)QzL.1,3pi>hpbH62fx","V`:+:5E#[T$[j?FBe`yo","{kopCT7Lk2c1zEyU0'[u","#Kx2byj.#scE'TW?]{U&","TIXB::uIQjWWLRb3@RJ\\","p&k{y3MU7}e+qmB@x#c.","CA^zfakSBp/.f*b9(1=6","/5;po_I_Tl;PSxpFNp<z","JPC)MI;xF6p`S{]IE*a\\","Fg7jdWJrq=HN~o&`(#WD","cQ3usK;a)7I.WH\\f_v]1","yx_d%N[c8GK_qPf'\\iA"])) (a7 (n75 ["py4&=b|Vxx[H_Bv7tw4%","?+tc.+L:I&,4_B~zdB$V","L=,;GHuG79KC'}h1pN%'","n]Ox^*|h9)VZ3.KBc(;f","H<}734i5dJ<g76YUTV6`","z?s;Om'bgpL#*4rg3=`i","]_J;Y*[<Z'FItcH$YGCl",">~j\\?di)lF_tTRA{j53M","lyu@b`=h0R21vhv,1k}~","q5ivROI=j*Bt:[k:N)&&","7PD'O?eFCs'EA7{X4)S5","DU`X}|Qdl(CiEy;Yd.w>","2s1Li%}nnN'jf'}lP`)O","m>H]T*&fot+WLi\\+09.v","B1Aw}yDj(W:(w~d=_}SH","o~v2$HF7C%;JD[;4$j0C","1mxo+t)(}yZr3<|XG=j4","B$N.>+}Q0.Vy;HiQz}2;","oBB0,*7}@2bu?d;dA{nL","hc/SYgzY1pqMf]N)66_v","E8zL[i{PF$T2,C~,N`{]","5MiGcTfs}*E~a>sJZPK@","RfjwTkQ^+&=x|<O6pyw=","Nx:L^LI7%elYH9.G9aHz","+0:$q99W/9J9k|b_RdDN","S.*NhMsUM`l%uPu)sf[6","@E)<r;p(GbI<:|'I*^{d","Sv9j8I}RmZ>D6^wZt|p)","6DV`tQX1z+)rUw't~J$k","VL~oO0oW\\~s'/aptl6_8","scwjJi&$~+2ZyB'~Bw?e",")::<;U~z([1e;5@h$ZHH","'3ilg[l55fw[{TjWR)fq","2}=U(yWG@qhNNh3[?z7W","<Om3E~yZYjd^vRu\\j.G8","yXIhvbb5c]zu4KW.LWFc","cKZY^r)v_fO7k)m2t;@?","h#WKROvsv}S|n%NouSDk","^\\^;pe8H++/a?$lO9gsU","3m)8X:yc;(Ot\\n\\%v@#=","nk1We{jzEMYNBS9*`J58","4`xzT|e@_:br,B]n4O(P","$|D}1=t"]))))))) (d 70 ai (d 67 JAS (d 71 JAU (d 44 (d 61 (uGj 0xc4d08d84791c1e02225254793d) (jU 4201105 0x71e3c746803c747318043412e067cd61)) (d 74 (jU 4231820 0x3f19d983cec0009e9cc3d) (d 73 (d 45 aj (d 61 (a7 (n75 ["7ObRI}4q;bAT6nOMI$tg","6h{%DQavs)E3jsT;%\\j_","d}|pW,]~qP>b~e/%=~IE",")7C5cKLBCZ5VgYdjj:YI","&+oziBLuy>mYEx4tj}WV","A=^*\\c_fbFAJWje}u,5|","e6TJMYgyrHixR.t\\/Mj{","uaYTep./}R=q=rYTGN&U","RNiey%8V:m}8@Jyq~liQ","~R_N^mKzneeN_\\JBj9ut","#Q}O~<~;M?7.xW0b0)0b","L23mQ3)+Gf\\dsF$>jbVA","0DzG;DTvMJ9G3]osk|o7",")WHS`{}$EqNv=jBy,W$p","Uw7Ft$hIoMVj8}gbVC1i","BM7/Aj#C2J+a2%2dy/}K",")HXaC&#+X~Ch0g6sVlJl","@l=CoI*$i74\\?~+'xQQ:","g;|yC`x]koSZ(MQH);&'","$0[?q*6)m%?Cz@>>YtKH","~Vvm4yKDRZt)zD>'f:)@","5T)Z*2Xo\\wZcGug%M+_^","NkodRX96^s&g^X_[b'6>","nr^EFWj>y+lJ|C\\*J9z2","@qnHHI;Of:0^X4i+S_U}","9YAGg{ES{cl.loV)x2]H","+Y7%J?b]Q29n4kH37{c6","VH&QV'c_?`6OCU\\bp)mm","P}Qo4:[ZMGa]a/sGNE_4","QCPB|$*Zc#p_E)*NGIKi","*wazU0}]%<ZDX(2O+xu#","5v_G:{=i7An,z|3Z%Mr9","s(`[)zE^>,~I5z,`pHc:","w_7Up;aIqbH8Fbxo*H]?","3AN/eA$mBKoJaHSEMeZv","@M{CxF%.{]Tzuw6LkiP6","eA$kq`:e.U{mHU2;S>MR",",=Zyf]y6<00\\A7Z\\1inO","moxTEGdBU&fh=eh#_SW0","&&a4fauSC4mVQ{4T~{&D","5UucsXN.5<{o$2\\>revU","8l1P7KG)6Rr^)rKZ=bw#","2IgH}MjU[$R7[W$axT$?","t&8=vc4@J'h/{2IQzO@h","Y40V%CV>`H~QHDDO>rFs","5{Zy~E;a]1PDt=;RU;,k","epK0g/lxfj49twSH+{`y","oGH\\nUFJ60Cyyi4_)QLe","?bBDp#lQ%BhA<KrX9yks","e5h3#]RGvEUm+C>xP;sQ","7~yXbmvCgt$fDNEx{.1q","'<GtrHvAo.kYE#t'i&=~","TIFX[${A%=WQoAnhR`XN","({TJG.ED.$sv*gKLubP,","eBR_\\IF)?^gD#q/;ZqIl","V;xWZpO.|>W&I1nrve8Q","jhK<7`_\\^0l,Hel9gI[{",">?,j>UMC>QLdkTXYcGQv","0Bm[D~;i[5Z{$rWfrS5u","'rhNB]kOzWFGK=b[~^1M","/_v;_0_E'%B~%RFpQyi}","75Ztr'T=nKR\\_A|>1x8o","dD[l7)o4O|?6B<+$d]Nb","p\\5(_4;T[w0'/PSDn?A$","=i7~_][`[=WAIxK+s$Sx","TW5jS9)8<i[z2JGpyD&t","gU,x/oP|buH?Kl4)LAku","[j]ax*Dem#+Eu{/\\2U)"])) (a7 (n75 ["B[WSBWD_X8\\K89tS{>&u","EMP=CVo{jE)A=5V\\OMfg","yVxA>fr8#r<*Lsdg*DF.","8qQMF<g7<TAO5=QV\\AY*","{{h.djiCin&PB,NJYH|h","'WO@reIoYbiO(/,~cTnd","UB3iOll*?kn_rc$P^b3d","\\:Jz}3+5XrjK3R<[Gy$f","UV8q<|*F1dMh^$OOUH*}","{Y,6/*`RCzNFOj_'X<]}",")b:z&+9*9cN}&HlM+|,(","XYm2g<`4MhIINy,3M=7i","e'C6p|[e|@A/w+I.U\\~j","AUO_@v;}DTrTFEf\\oxvP","rml#;\\6Iyiaq'B]En'8_","`#'v259ynZUEhH\\KI31l","R\\aD%LKQ8i`MC8tOa#6/","&NTLlSPsYB(SAz9h?M9i","%~a)dsn,W8<`3h;|g8%x","mcC'B}\\U|Iy_f8g0.3?{","m2V7;eO%q1ErJW3G>~M1",")V%pf~(qK"])))) (d 45 aj (d 20 (a7 (n75 ["M:YD#Odc[dKFDhQdhwz?","8N7Y1/@&oKfP7j3I\\(Wq","(?;Y3~z)p/#.9zmwP~oA","s+Q;iG5?A0g&bItN?2V}","0;m}k,s0f\\yoh+=IK*fS","9bUP%_IK'Bc6pe7h)~<u","pk%7.}VKL).p,ag@AJ4`","mXeY*;YGY8IA3~wQc/x7",".W@JYpRrVL6{6Q?+Dy+3","mD6U7B*^3UqV)\\E/=n<A","+(EreM57Q$uY'Lm/D#Vo","(~s:@Q/;rZ@7N`S{7bOQ","}nh{H|a\\=0dtcFab~RG1","nV?kd#{m.q:yE$.86BPT","/&91=DlOZgrf=\\>>[Z]c","T`ML1vABi3Em.U1Be@lg","Tr8bZin`n'K1177iWWq`","',sOD.4BLG3Kjwq~M;ee","nCivkXSBAyX)DDrfARWI","f/OFS`@wNw@#vy8;zROU","S'Q_GA`vofHp~NKowtj]","EOJ]Mn9sIqp\\1:n7*8yy","[z2Zcg:quoPRQCY@j/DE","cu;%@=H(Egy4ZZ@Yj,p~","ZJ^OS[E=$CmQpddy7y']","C1$jV;(sVGp8Aq9kMJf@","&=@SVmHDAg7iAj.o|8mD","1YzK39w|^;M~jtO=.q/N","ff#H8L%V$a+:J[L.d+gS","T<o%*;f3Tl\\>:r%M^?1t","LY\\U;2t0)=>+PR|7GjM@",">L)t*Jc?T=jpuY*w,P[;","v8LhEB7`5[3>0e}0yJ8*","ldu*k{+o_w0)3*8v+X3~","i+vIRn&gK(sXADD[9iY>","5ZQyz0Et<DRBp{S29zK,","`n\\`'\\(}JOPvRq0%bj`C","kWnD\\MJE~EhIyb$_6wSt","7Dr`qwxL#^Cd~o~sNR`V","oxv2o_7juuOp9<$Ew<Rk","A2'lg]p<*>2`il9P}wYX"])) (a7 (n75 ["$W30[>n^WAc*q;rZu/P#","}`qNCVAt1)@:9%N}3?y$","[p9'MBHM^yG@@%X^c8\\7","kX7tsRR>6SNuTUy/LQ1+","\\&0H8s0w,%+3x0jFGU;e","'GhcZ7PV.SpE?j.srstE","E&{K'~,76R$x)>>*Vva/","u;b/qvazT$<G|Y(./`BR","86m*d{}(7Z=)'kbnuWJU","u0=x8C4FdrcrYezBOrCU","MU\\&N2bBIgNPC)=;ygDv","c^n1exd_2<KP6hoy_C0(",">O+D,JU[_{H)ljtS$?Kn","m2'%vdk?fS/E#hc|^Ji|","0[^yT)n?s$)B'LvKM/C#","ocQ_EO,7:mzV^td>;;M$","qs+AH#DJ*OYC:P:&m.pA","GA8k:{FpK:Ju=+88.Zjo","bhr|lG9aD9JehV3<v&w^","D+'x\\Kb=(BAk%E`\\Zx;\\","qi3RyBHy/NENK2rLf${1","cpA()}^B#_?J]m]om~}N","]JL|ROpu5fdB\\RI0)V_Q","`_Pd3(%LwAQogDaOnpP'","(6~3jl0{zp9#*4O5^2Ec","=1<u5k^e~f;@~_RSBGS=","OhQK#d/=5.4k4gpMHA}C","Bg+Q+?JOjRa(F&,I@&VB","C:%duanz[0Pp~/~moI*2","'g&$9V/Fszq0y^6+>#~T","*q~TP=Um],^5=4;Jl[_C","FC`mp@*F>~)H`n3;St56","~ss{Ko@s6_Svd~q2Fe3[","G]zVEAY{jz}>O}aDvr\\x","G%Ik[k;cvX?Tm1BXf$7f","Vmd,l4^>W9G~'FX'z{<i","&O_zJn>n;Jgdn|)wEI)d","Oyft}OX\\?$jzml:_f9:K","<@x`yBj^F'c7kO|lrGD7","6rQppDd9sW}DnfG%TxLw","'nD(cEa:Vei%CKVd0r_i","9S$EHc.<6d*g^~u@(z*M","63LpW]B%~[||Yc4Ng0r$","@V*^cPtxr6]z&]@nm0E[","0IBp=`V75viTkFh[e[)A","khYcE}1YeH}F4+Wi#B:S","<|/F&V`lsUDy]>RKyM11","k2DWJ~,Ibbm2D0%5WYAi","vuYXpVJ{Kj9l6^UPBe5u","jB^o[;@6:9{O8DRxW/nN","4;GIqX2aPMY;2;uqVZD;","l<~U@ac:b(G~]@?x6mk6","I|T|'XLd4uHNmqRCz?B]","l~J=r2N@$ZxoaV5Z;42n","00BPyoOP&Q49mR?YRbu.","IH[E|G^k[d5wJ&3N:L_"])))))))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨ao,⟨r16,bo⟩⟩,⟨r18,⟨b9,r20⟩⟩⟩⟩⟩,⟨⟨⟨⟨r21,be⟩,⟨r23,⟨r24,r25⟩⟩⟩,⟨⟨r26,r27⟩,⟨r28,⟨r29,bE⟩⟩⟩⟩,⟨⟨⟨r31,bx⟩,⟨r33,⟨bG,r35⟩⟩⟩,⟨⟨bF,⟨bA,bC⟩⟩,⟨b7,⟨r40,r41⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bD,r43⟩,⟨r44,⟨bq,bj⟩⟩⟩,⟨⟨r47,r48⟩,⟨bl,⟨r50,r51⟩⟩⟩⟩,⟨⟨⟨r52,bm⟩,⟨r54,⟨r55,ap⟩⟩⟩,⟨⟨r57,⟨ba,r59⟩⟩,⟨bu,⟨r61,bI⟩⟩⟩⟩⟩,⟨⟨⟨⟨r63,bf⟩,⟨r65,⟨r66,bB⟩⟩⟩,⟨⟨r68,r69⟩,⟨r70,⟨r71,aZ⟩⟩⟩⟩,⟨⟨⟨bH,r74⟩,⟨r75,⟨r76,r77⟩⟩⟩,⟨⟨r78,⟨a_,r80⟩⟩,⟨bt,⟨r82,r83⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem Ker {zF zH zP zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zpi zs zth zw zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:J77 za zh zo zy)
 (r8:J5k zth zo zg)
 (r9:(zm>=0))
 (r10:J7a zm zth)
 (r11:J7l zm zi zk)
 (r12:J84 zl zm zth zi)
 (r14:(zy<=1))
 (bx:(zF>=0))
 (bC:(zzd>=0))
 (r18:J79 zo zd zF)
 (bA:J5k zQ zd zg1)
 (bB:J6Z zo zg za zR zth zm zQ)
 (r23:J7s zpi za zi zm ze zh)
 (r25:((zs>0)->((zs<=(max ((-zzd)-zR) ((-zg1)-zT)))/\((4*zs)<=(max (zpi-(4*zzd)) ((-zF)-(4*zT)))))))
 (r29:(zg1>=0))
 (bJ:((ze=1)->((zy=(if (zg>0) then 1 else 0))/\(zF=(if (zg1>0) then 1 else 0)))))
 (bL:(zs>=0))
 (bD:J93 zT zk zi)
 (bF:(zyy>=0))
 (r44:J8e zX zk zH za zR)
 (bt:J8d zY zo zg zl za zR)
 (bq:J7q zU zo zg zT za zR)
 (r47:J7K zZz zo zg zyy za zR)
 (r48:J7Y zX zY)
 (bK:J7h zU zZz zY)
 (bH:(((zR-zT)%8)=0))
 (bE:((-((zX+zU)%2))<=zw))
 (r69:((((-(zX%2))-zY)<=zw)\/(((zZz-zY)-((zg-zyy)%2))<=zw)))
 (bG:Jdn zk zl zs zd zo zi zP zR zH zw)
 (r83:JaT zP zd zg zzd zg1 zyy)
 (bI:((zg1%4)=0))
 :0<=(((((((0+(2*zk))+((-1)*zl))+((-1)*zs))+(6*zi))+((-1)*zR))+(1*zH))+(1*zw)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let ao:ℤ:=((1+zm)/2)
  let be:ℤ:=(max (0) (2*zm-zth))
  let ap:ℤ:=(max (0) (zth-ao-za))
  let bj:ℤ:=((1+ap)/2)
  let b9:ℤ:=(max (4*zm+4*0-0) (2*zm+za+2*0-zh))
  let bo:ℤ:=(max (za+3*0) (b9))
  let bf:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let bm:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let ba:ℤ:=((zR-zT)/8)
  let b7:ℤ:=((zX+zU)/2)
  let aZ:ℤ:=((zX)/2)
  let a_:ℤ:=((zg-zyy)/2)
  let bl:ℤ:=((zg1)/4)
  refine qRj (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=ao) (x12:=ba) (x13:=b7) (x14:=aZ) (x15:=a_) (x16:=bl) (x17:=bj) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=be) (x25:=ap) (x26:=b9) (x27:=bo) (x28:=bf) (x29:=bm) (x30:=zo) (x31:=zpi) (x32:=zs) (x33:=zth) (x34:=zw) (x35:=zy) (x36:=zyy) (x37:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bx;omega) (by clear*-bC;omega) (by clear*-r18;omega) (by clear*-bA;omega) (by clear*-bB;omega) (by clear*-r23;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r29;omega) (by clear*-bL;omega) (by clear*-bD;omega) (by clear*-bF;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-bt;omega) (by clear*-bt;omega) (by clear*-bq;omega) (by clear*-bq;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-bH;omega) (by clear*-bE;omega) (by clear*-r69;omega) (by clear*-bG;omega) (by clear*-r83;omega) (by clear*-bI;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let ao:ℤ:=((1+zm)/2)
  let be:ℤ:=(max (0) (2*zm-zth))
  let ap:ℤ:=(max (0) (zth-ao-za))
  let bj:ℤ:=((1+ap)/2)
  let b9:ℤ:=(max (4*zm+4*0-1) (2*zm+za+2*0-zh))
  let bo:ℤ:=(max (za+3*0) (b9))
  let bf:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let bm:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bu:ℤ:=(if 0<zg1 then 1 else 0)
  let ba:ℤ:=((zR-zT)/8)
  let b7:ℤ:=((zX+zU)/2)
  let aZ:ℤ:=((zX)/2)
  let a_:ℤ:=((zg-zyy)/2)
  refine qRk (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=ao) (x12:=ba) (x13:=b7) (x14:=aZ) (x15:=a_) (x16:=bj) (x17:=zg) (x18:=zg1) (x19:=zh) (x20:=zk) (x21:=zl) (x22:=zm) (x23:=be) (x24:=ap) (x25:=b9) (x26:=bo) (x27:=bf) (x28:=bm) (x29:=bu) (x30:=zo) (x31:=zpi) (x32:=zs) (x33:=zth) (x34:=zw) (x35:=zy) (x36:=zyy) (x37:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bx;omega) (by clear*-bC;omega) (by clear*-r18;omega) (by clear*-bA;omega) (by clear*-bB;omega) (by clear*-r23;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r29;omega) (by clear*-bJ;omega) (by clear*-bD;omega) (by clear*-bF;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-bt;omega) (by clear*-bt;omega) (by clear*-bq;omega) (by clear*-bq;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-bH;omega) (by clear*-bE;omega) (by clear*-r69;omega) (by clear*-bG;omega) (by clear*-r83;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let ao:ℤ:=((1+zm)/2)
  let be:ℤ:=(max (0) (2*zm-zth))
  let ap:ℤ:=(max (0) (zth-ao-za))
  let bj:ℤ:=((1+ap)/2)
  let bf:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let b7:ℤ:=((zX+zU)/2)
  let aZ:ℤ:=((zX)/2)
  let a_:ℤ:=((zg-zyy)/2)
  refine qRl (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=ao) (x11:=b7) (x12:=aZ) (x13:=a_) (x14:=bj) (x15:=zg) (x16:=zg1) (x17:=zh) (x18:=zk) (x19:=zl) (x20:=zm) (x21:=be) (x22:=ap) (x23:=bf) (x24:=zo) (x25:=zs) (x26:=zth) (x27:=zw) (x28:=zy) (x29:=zyy) (x30:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bx;omega) (by clear*-bC;omega) (by clear*-r18;omega) (by clear*-bA;omega) (by clear*-bB;omega) (by clear*-r25;omega) (by clear*-r29;omega) (by clear*-bD;omega) (by clear*-bF;omega) (by clear*-bt;omega) (by clear*-bq;omega) (by clear*-r47;omega) (by clear*-bK;omega) (by clear*-bE;omega) (by clear*-r69;omega) (by clear*-no;omega) <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let ao:ℤ:=((1+zm)/2)
  let be:ℤ:=(max (0) (2*zm-zth))
  let ap:ℤ:=(max (0) (zth-ao-za))
  let bj:ℤ:=((1+ap)/2)
  let b9:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let bo:ℤ:=(max (za+3*1) (b9))
  let bf:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let bm:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bu:ℤ:=(if 0<zg1 then 1 else 0)
  let ba:ℤ:=((zR-zT)/8)
  let b7:ℤ:=((zX+zU)/2)
  let aZ:ℤ:=((zX)/2)
  let a_:ℤ:=((zg-zyy)/2)
  let bl:ℤ:=((zg1)/4)
  refine qRm (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=ao) (x12:=ba) (x13:=b7) (x14:=aZ) (x15:=a_) (x16:=bl) (x17:=bj) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=be) (x25:=ap) (x26:=b9) (x27:=bo) (x28:=bf) (x29:=bm) (x30:=bu) (x31:=zo) (x32:=zpi) (x33:=zs) (x34:=zth) (x35:=zw) (x36:=zy) (x37:=zyy) (x38:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bx;omega) (by clear*-bC;omega) (by clear*-r18;omega) (by clear*-r18;omega) (by clear*-bA;omega) (by clear*-bB;omega) (by clear*-r23;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r29;omega) (by clear*-bJ;omega) (by clear*-bD;omega) (by clear*-bF;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-bt;omega) (by clear*-bt;omega) (by clear*-bq;omega) (by clear*-bq;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-bH;omega) (by clear*-bE;omega) (by clear*-r69;omega) (by clear*-bG;omega) (by clear*-r83;omega) (by clear*-bI;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
 ·let ao:ℤ:=((1+zm)/2)
  let be:ℤ:=(max (0) (2*zm-zth))
  let ap:ℤ:=(max (0) (zth-ao-za))
  let bj:ℤ:=((1+ap)/2)
  let b9:ℤ:=(max (4*zm+4*1-1) (2*zm+za+2*1-zh))
  let bo:ℤ:=(max (za+3*1) (b9))
  let bf:ℤ:=(max (-zzd-zR) (-zg1-zT))
  let bm:ℤ:=(max (zpi-4*zzd) (-zF-4*zT))
  let bu:ℤ:=(if 0<zg1 then 1 else 0)
  let ba:ℤ:=((zR-zT)/8)
  let b7:ℤ:=((zX+zU)/2)
  let aZ:ℤ:=((zX)/2)
  let a_:ℤ:=((zg-zyy)/2)
  let bl:ℤ:=((zg1)/4)
  refine qRn (x0:=zF) (x1:=zP) (x2:=zQ) (x3:=zR) (x4:=zT) (x5:=zU) (x6:=zX) (x7:=zY) (x8:=zZz) (x9:=za) (x10:=zd) (x11:=ao) (x12:=ba) (x13:=b7) (x14:=aZ) (x15:=a_) (x16:=bl) (x17:=bj) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=be) (x25:=ap) (x26:=b9) (x27:=bo) (x28:=bf) (x29:=bm) (x30:=bu) (x31:=zo) (x32:=zpi) (x33:=zs) (x34:=zth) (x35:=zw) (x36:=zy) (x37:=zyy) (x38:=zzd) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by clear*-r5;omega) (by clear*-r6;omega) (by clear*-r7;omega) (by clear*-r8;omega) (by clear*-r8;omega) (by clear*-r9;omega) (by clear*-r10;omega) (by clear*-r11;omega) (by clear*-r12;omega) (by clear*-r14;omega) (by clear*-bx;omega) (by clear*-bC;omega) (by clear*-r18;omega) (by clear*-bA;omega) (by clear*-bB;omega) (by clear*-r23;omega) (by clear*-r23;omega) (by clear*-r25;omega) (by clear*-r25;omega) (by clear*-r29;omega) (by clear*-bJ;omega) (by clear*-bD;omega) (by clear*-bF;omega) (by clear*-r44;omega) (by clear*-r44;omega) (by clear*-bt;omega) (by clear*-bt;omega) (by clear*-bq;omega) (by clear*-bq;omega) (by clear*-r47;omega) (by clear*-r48;omega) (by clear*-bK;omega) (by clear*-bH;omega) (by clear*-bE;omega) (by clear*-r69;omega) (by clear*-bG;omega) (by clear*-r83;omega) (by clear*-r83;omega) (by clear*-bI;omega) (by clear*-no;omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (clear * -;first|omega|dsimp +zetaDelta only;omega)
end ProximityPrize.SubmissionBinaryLower.uhf
