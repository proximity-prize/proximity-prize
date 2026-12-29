import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.Ar85
open ProximityPrize.SubmissionBinaryLower.ue5
namespace ProximityPrize.SubmissionBinaryLower.uhf
open Lean (RArray)
open Int.Internal.Linear
open ubP
set_option autoImplicit false
set_option maxRecDepth 24500
set_option maxHeartbeats 300000000
private abbrev l {α:Type} := @RArray.leaf α
private abbrev b {α:Type} := @RArray.branch α
private abbrev q := Formula.le (.num 0)
private abbrev o := Formula.alt
private abbrev k := Expr.num
private abbrev a := Expr.add
private abbrev m := Expr.mulL
private abbrev v := Expr.var
private abbrev s := Gap74.Tree.s
private abbrev d := Gap74.Tree.d
private abbrev JA:=(uR 0x8a4026265342642136)
private abbrev JB:=(uJB 0x22824108c85433)
private abbrev JC:=(uP1 0x39141f3f94cb031e8590be4)
private abbrev JD:=(uAW 0x80890840091)
private abbrev JE:=(uBx 0xa042834652495a)
private abbrev JF:=(d 102 (uDK 0x1f3db9df8f9a3293d332f31350075b1aef13) JE)
private abbrev JG:=(uCd 0xb150424243484e41)
private abbrev JH:=(uA 0xbd4047)
private abbrev JI:=(jU 4236043 0x1f025d7c30cc54852b04)
private abbrev JJ:=(jU 3187469 0x2479be78c611ea302714310f)
private abbrev JK:=(uCN 0x214423d1048246251108451)
private abbrev JL:=(jU 4233998 0x41e6979c918d862183f90e0)
private abbrev JM:=(s 6 8 13 0x8081b48345804a884483454350)
private abbrev JN:=(uBx 0x83979c46665142)
private abbrev JO:=(jU 5282578 0x3c9f17f3f300ee31b0a0180c808c8f)
private abbrev JP:=(uAW 0x81499440091)
private abbrev JQ:=(jU 5317388 0x407fafc815fc38732acf8912b)
private abbrev JR:=(jU 6365965 0x3f09da8fcd7e1c399441d489422)
private abbrev JS:=(uCd 0x86629c465f465142)
private abbrev JT:=(uEC 0xf194)
private abbrev JU:=(uEl 0xc1c7264a8c713094458a619818424308844274)
private abbrev JV:=(uBx 0x84ad9c46665142)
private abbrev JW:=(d 146 JV (uB 0x409e69b))
private abbrev JX:=(jU 3187468 0x708dcae3eba86bc222b0e0)
private abbrev JY:=(uCN 0x10e9099941268262104aa40)
private abbrev JZ:=(uDg 0x99d4c422c366648a43204828c1424b)
private abbrev Ja:=(uM9 0x402884100111)
private abbrev Jb:=(uM9 0x400898100111)
private abbrev Jc:=(uM9 0x40189d100111)
private abbrev Jd:=(jU 5317517 0x80fe9fc6bf0e1cca20e7c489422)
private abbrev Je:=(jU 3154830 0x10573d94f680afa142995282248b93)
private abbrev Jf:=(jU 3187602 0x141edfc53e78c654715153528dc25869ae4)
private abbrev Jg:=(s 7 11 6 0x2003fe10ae4c45093)
private abbrev Jh:=(uBT 0x30a746e2b10c824121910a051)
private abbrev Ji:=(jU 4238221 0xf31b3e2a00121060c69106b42)
private abbrev Jj:=(jU 2104202 0x3f7ad660971b4a3087)
private abbrev Jk:=(jU 2104329 0xc7f0438c2303f8c80)
private abbrev Jl:=(d 196 (d 20 (uB 0x5d16094) (d 20 (uAO 0x15a8cac10690) Jj)) Jk)
private abbrev Jm:=(d 7 JH (uK 0x83b742424047))
private abbrev Jn:=(jU 6364054 0x29ff2befc57c5117041fa28ad2e2063ae08c17c1c40)
private abbrev Jo:=(jU 3185429 0x5e5dc7ea68311231b2b1000e6d4843f0ca)
private abbrev Jp:=(uCP 0xfde87e7c253e80fe739bcba41925342ec3a)
private abbrev Jq:=(uCP 0xfde87eb4a7d01fce7379748324a6852bc3a)
private abbrev Jr:=(jU 4234134 0x3fa73e5829a0c448c6c562000e60fd6e107e14a)
private abbrev Js:=(s 8 10 4 0xb310d40500)
private abbrev Jt:=(s 8 10 5 0x2974090649914)
private abbrev Ju:=(uP 0x5b68950b9)
private abbrev Jv:=(uA 0x9c6352)
private abbrev Jw:=(uAX 0x9a197f4c65a6a3e1245e9aaa03f0f4784101984d7e2a4cd17)
private abbrev Jx:=(uAW 0x80490440893)
private abbrev Jy:=(uBe 0x24122090)
private abbrev Jz:=(uAW 0x80093440893)
private abbrev J0:=(uA7 0xb223d0280)
private abbrev J1:=(uE 0xab41476957)
private abbrev J2:=(d 119 J0 J1)
private abbrev J3:=(uB 0x5110088)
private abbrev J4:=(uAW 0x40f18040893)
private abbrev J5:=(jU 7443218 0x287fc723271344c9e2837448e8a2820827280ce180f)
private abbrev J6:=(uGa 0x402186220438b7)
private abbrev J7:=(uAF 0x4197e572a2008461)
private abbrev J8:=(jU 6394650 0x3fc36a72488f80905c9a4e26b0b848f06c04024aa56e08e38233017)
private abbrev J9:=(uYr 0x7e1e6ff593e04504e151291864841152930f)
private abbrev JAA:=(jU 4234008 0x7e1e5fdd1ef11840f22745518d22319608251f9c94ce3)
private abbrev JAB:=(uM9 0x410898101113)
private abbrev JAC:=(s 8 11 3 0x131080913)
private abbrev JAD:=(jU 3185295 0x1f02622d4b2100157c010)
private abbrev JAE:=(uM 0x449d850)
private abbrev JAF:=(uY5 0x1f2e5ab4a94bc5accf6c99683507972ebc38)
private theorem bk {c:Context} {g:Store} (i:Nat) (l:known c (follow g i false) → False) (r:known c (follow g i true) → False) (h:known c g):False :=
 (choose h i).elim l r
private def u0z : RArray Formula := (b 111 (efAx (l jVqM) jVhd jVTR (l (q (a jVTS jVd))) (l jVqN) jVBv (l (q (a (a jVZK jVG) (v 8)))) (l (o jVCX (q (a (a jVZL jVJ) jVA)))) jVQZ jVZM jVCT (l (q (a (a (a jVV jVw) jVG) (v 8)))) (l (o jVCv (q (a (a (a jVs jVd) jVJ) jVA)))) jVTT (l (q (a jVs jVAX))) (l (q (a (v 8) jVAn))) (l (q (a jVEe jVAj))) (l jVhe) (l jVqO) (l jVqP) (l jVqQ) jVBJ jVB1 (l (q (a (a (a (v 8) jVS) jVB3) jV1))) (l jVqR) (l (q (a jVTU jVAq))) (l (q (a jVZO jVA0))) jVQa jVQb jVKv jVCZ jVJV jVZP (l (q jVZQ)) jVZR (l (o (q (a jVLx jVJ)) jVqS)) (l (o (q (a jVLx jVJ)) jVqT)) (l jVqV) jVBo (l jVqW) (l (q jVhf)) (l (q jVhg)) (l (q (a jVqX jV7))) (l (q (a jVqY jV8))) (l (q (a jVqZ (v 2)))) jVDI jVDl jVDe jVCu jVhh jVZV jVZW (l jVhi) jVZX (l jVqa) (l (o jVC5 jVqb)) (l jVhj) jVZY (l jVqc) (l (q (a jVqd jVa))) (l (q jVqe)) (l (q (a (a (a (a (a jVGG jVb) jVAJ) jVC) jVTV) jVa))) (l (q (a jVqf jVBf))) (l jVhk) (l jVqg) (l jVqh) (l jVqi) jVFa jVDM (l (o (q (a jVH1 jVAH)) (q (a jVU jVAD)))) jVEh (l (o (q jVZa) (q jVZb))) (l jVZd) jVKw jVEf (l jVqj) (l jVZe) jVCn jVDy (l jVhl) (l jVqk) (l (o (q (a (k 38) jVp)) (q (a (k (-39)) jVf)))) (l (o (q (a (k 29) jVx)) (q (a jVIe jVW)))) (l (o (q (a jVC3 jVJ)) (q (a jVD2 jVG)))) (l jVTX) (l jVZf) (l (o (q (a jVLz jVP)) (q (a (k 31) (v 3))))) (l jVql) (l (o (q (a jVOb jVy)) (q (a (k 43) jVa)))) (l (o (q (a (k 16) jVJ)) (q (a jVFn jVG)))) jVKx (l (o (q (a jVEF jVJ)) (q (a jVE8 jVG)))) (l (o (q (a jVZg jVFZ)) (q (a (a (a jVBE (v 2)) jVP) jVGf)))) (l (o (q (a jVM2 jVy)) (q (a (k 49) jVa)))) (l (o (q (a (k 37) jVR)) (q (a jVL0 jVU)))) jVEI jVG5 (l jVTY) (l (o (q (a (k 67) jVE)) (q (a (k (-68)) (v 5))))) (l (o (q (a (k 51) jVz)) (q (a (k (-52)) jVu)))) (l jVqm) jVhO (l (o (q (a (a (a (a (a (a (a jVZh (v 8)) jVC) jVG) jVr) jVZ) jVX) jVw)) (q (a (a (a (a (a (a (a jVQd jVA) (v 9)) jVJ) jVc) jVn) jVm) jVd)))) (l (o (q (a (k 13) jVJ)) (q (a jVFm jVG)))) (l (o (q (a jVHP jVD)) (q (a (k 26) jVB)))) (l jVqn) (l jVTZ) (l (o (q (a (k 32) jVe)) (q (a jVH3 (v 1))))) (l jVQe) (l (o (q (a jVFS jVH)) (q (a jVEV (v 2))))) (l (o (q (a (k 49) jVe)) (q (a jVM2 (v 1)))))) (b 166 (b 138 (b 124 (b 117 (b 114 (b 112 (l (o (q (a (k 131) jVp)) (q (a (k (-132)) jVf)))) (b 113 (l (o (q (a (k 86) jVE)) (q (a (k (-87)) (v 5))))) (l (o (q (a jVEW jVn)) (q (a jVF8 jVZ)))))) (b 115 (l jVhm) (b 116 (l (o (q (a (a jVTa (v 3)) jVFZ)) (q (a (a jVTb jVP) jVGf)))) (l (o (q (a (a jVTc (v 3)) jVFZ)) (q (a (a jVTd jVP) jVGf))))))) (b 120 (b 118 (l (o (q (a (k 96) jVx)) (q (a (k (-97)) jVW)))) (b 119 (l (o (q (a (k (-48)) jVD)) (q (a (k 47) jVB)))) (l (o (q (a (k (-47)) jVD)) (q (a (k 46) jVB)))))) (b 122 (b 121 (l jVpw) jVGX) (b 123 (l jVqo) (l (o (q (a (k 48) jVJ)) (q (a (k (-49)) jVG)))))))) (b 131 (b 127 (b 125 (l (o (q (a (k (-128)) jVy)) (q (a (k 127) jVa)))) (b 126 jVH4 (l (o (q (a (k 49) jVJ)) (q (a jVM2 jVG)))))) (b 129 (b 128 (l (o (q (a (k 72) jVz)) (q (a (k (-73)) jVu)))) jVJX) (b 130 (l (o (q (a (k (-137)) jVy)) (q (a (k 136) jVa)))) (l (o (q (a (k 102) jVx)) (q (a (k (-103)) jVW))))))) (b 134 (b 132 (l jVQf) (b 133 (l (o (q (a (k 53) jVF)) (q (a (k (-54)) (v 7))))) (l jVpx))) (b 136 (b 135 (l (o (q (a (k 101) jVR)) (q (a (k (-102)) jVU)))) (l (o (q (a (k 25) jVn)) (q (a jVHu jVZ))))) (b 137 (l (o (q (a (k 26) jVn)) (q (a jVHP jVZ)))) (l (o (q (a jVM2 jVD)) (q (a (k 49) jVB))))))))) (b 152 (b 145 (b 141 (b 139 (l (o (q (a (k (-52)) jVD)) (q (a (k 51) jVB)))) (b 140 (l (o (q (a (k 101) jVE)) (q (a (k (-102)) (v 5))))) (l (o (q (a (k (-104)) jVP)) (q (a (k 103) (v 3))))))) (b 143 (b 142 (l (o (q (a (k (-51)) jVD)) (q (a (k 50) jVB)))) (l (o (q (a (k (-136)) jVy)) (q (a (k 135) jVa))))) (b 144 (l (o (q (a (k 105) jVx)) (q (a (k (-106)) jVW)))) (l (o (q (a jVTe jVFZ)) (q (a jVTf jVGf))))))) (b 148 (b 146 (l (o (q (a (k 78) jVz)) (q (a (k (-79)) jVu)))) (b 147 (l (o (q (a (k 52) jVJ)) (q (a (k (-53)) jVG)))) (l (o (q (a (k 53) jVJ)) (q (a (k (-54)) jVG)))))) (b 150 (b 149 (l jVZl) (l (o (q (a (k 128) jVE)) (q (a (k (-129)) (v 5)))))) (b 151 (l (o (q (a (k (-61)) jVD)) (q (a (k 60) jVB)))) (l jVZm))))) (b 159 (b 155 (b 153 (l (o (q (a (k 130) jVx)) (q (a (k (-131)) jVW)))) (b 154 (l (o (q (a (k (-168)) jVy)) (q (a (k 167) jVa)))) (l (o (q (a (k 23) jVg)) (q (a jVGY jVT)))))) (b 157 (b 156 (l (o (q (a (k (-138)) jVP)) (q (a (k 137) (v 3))))) (l (o (q (a (k 35) jVn)) (q (a jVKy jVZ))))) (b 158 (l (o (q (a (k (-174)) jVy)) (q (a (k 173) jVa)))) (l (o (q (a (k 97) jVz)) (q (a (k (-98)) jVu))))))) (b 162 (b 160 (l (o (q (a (k 4) jVk)) (q (a jVBU jVL)))) (b 161 (l (o (q (a (k (-80)) jVD)) (q (a (k 79) jVB)))) (l (o (q (a (k 240) jVb)) (q (a (k (-241)) jVO)))))) (b 164 (b 163 (l (o (q (a (k 120) jVz)) (q (a (k (-121)) jVu)))) (l (o (q (a (k 240) jVp)) (q (a (k (-241)) jVf))))) (b 165 (l (o (q (a (k 161) jVR)) (q (a (k (-162)) jVU)))) (l (o (q (a (k 40) jVi)) (q (a jVOc jVh)))))))))) (b 194 (b 180 (b 173 (b 169 (b 167 (l jVqp) (b 168 (l (o (q (a (k (-217)) jVy)) (q (a (k 216) jVa)))) (l (o (q (a (k 87) jVw)) (q (a (k (-88)) jVd)))))) (b 171 (b 170 (l (o (q (a (k 84) jVJ)) (q (a (k (-85)) jVG)))) (l jVZn)) (b 172 (l jVqq) (l (o (q (a (k 35) jVg)) (q (a jVKy jVT))))))) (b 176 (b 174 (l jVZo) (b 175 (l (o (q (a (k 224) jVE)) (q (a (k (-225)) (v 5))))) (l (o (q (a (k 225) jVx)) (q (a (k (-226)) jVW)))))) (b 178 (b 177 (l jVqr) (l (o (q (a (k 226) jVx)) (q (a (k (-227)) jVW))))) (b 179 (l (o (q (a (k 41) jVg)) (q (a jVJY jVT)))) (l (o (q (a (k (-57)) jVH)) (q (a (k 56) (v 2))))))))) (b 187 (b 183 (b 181 (l (o (q (a (k 42) jVg)) (q (a jVOd jVT)))) (b 182 (l (o (q (a (k 229) jVx)) (q (a (k (-230)) jVW)))) (l jVqs))) (b 185 (b 184 (l (o (q (a (k 57) jVi)) (q (a (k (-58)) jVh)))) (l (o (q (a (a (k (-51)) jVk) jVZ)) (q (a (a (k 50) jVL) jVn))))) (b 186 (l (o (q (a (k 348) jVp)) (q (a (k (-349)) jVf)))) (l (o (q (a (k 116) jVJ)) (q (a (k (-117)) jVG))))))) (b 190 (b 188 (l (o (q (a (k 175) jVz)) (q (a (k (-176)) jVu)))) (b 189 (l (o (q (a (k (-235)) jVP)) (q (a (k 234) (v 3))))) (l (o (q (a (k 351) jVp)) (q (a (k (-352)) jVf)))))) (b 192 (b 191 (l (o (q (a (k 176) jVz)) (q (a (k (-177)) jVu)))) (l (o (q (a (a (a jVHN jVP) jVAP) jVGh)) (q (a (a jVE5 jVAL) jVFb))))) (b 193 (l (o (q (a (k 58) jVi)) (q (a (k (-59)) jVh)))) (l (o (q (a (a (a (k 5) jVH) (v 3)) jVFZ)) (q (a (a (a jVBm (v 2)) jVP) jVGf))))))))) (b 208 (b 201 (b 197 (b 195 (l jVZp) (b 196 (l jVhn) (l (o (q (a (a (a (a (a (a (a jVj jVH) jVC) jVD) jVK) jVn) jVR) jVd)) (q (a (a (a (a (a (a (a jVJw (v 2)) (v 9)) jVB) jVq) jVZ) jVU) jVw)))))) (b 199 (b 198 (l jVqt) (l jVqu)) (b 200 (l jVho) (l jVTg)))) (b 204 (b 202 (l jVTh) (b 203 (l (o (q (a jVE8 jVD)) (q (a jVEF jVB)))) (l (o (q (a jVMw jVD)) (q (a (k 27) jVB)))))) (b 206 (b 205 (l (o (q (a (k 13) jVg)) (q (a jVFm jVT)))) (l (o (q (a (k 115) jVE)) (q (a (k (-116)) (v 5)))))) (b 207 (l jVYs) (l (o (q (a (k 25) jVg)) (q (a jVHu jVT)))))))) (b 215 (b 211 (b 209 jVGi (b 210 (l (o (q (a jVG6 jVAg)) (q (a jVv jVAi)))) (l (o (q (a (k 65) jVJ)) (q (a (k (-66)) jVG)))))) (b 213 (b 212 (l (o (q (a (k 29) jVg)) (q (a jVIe jVT)))) (l (o (q (a (k 147) jVE)) (q (a (k (-148)) (v 5)))))) (b 214 (l jVZr) (l (o (q (a (k 31) jVg)) (q (a jVLz jVT))))))) (b 218 (b 216 (l jVqv) (b 217 (l (o (q (a (k 179) jVE)) (q (a (k (-180)) (v 5))))) (l (o (q (a (k 16) jVN)) (q (a jVFn jVI)))))) (b 220 (b 219 (l (o (q (a (k 37) jVg)) (q (a jVL0 jVT)))) (l (o (q (a (k 97) jVJ)) (q (a (k (-98)) jVG))))) (b 221 jVhp (l (o (q (a (a jVZs jVr) jVU)) (q (a (a jVZt jVc) jVR))))))))))))
private theorem uCoh {c:Context} (h:known c (follow u0z.get 55 false)) : False :=
 Gap74.udp (jU 6427275 0x792fc1e80a55a7da424d0a0157) h (by decide +kernel)
private theorem uCoi {c:Context} (h:known c (follow (follow u0z.get 55 true) 4 false)) : False :=
 Gap74.udp (jU 5315213 0x379860fb2d1f3e7a442608021d4) h (by decide +kernel)
private theorem uCoj {c:Context} (h:known c (follow (follow (follow u0z.get 55 true) 4 true) 35 false)) : False :=
 Gap74.udp (uCC 0x8e4f02c4e3c7c4e1e89c54c282010f3a) h (by decide +kernel)
private theorem uCok {c:Context} (h:known c (follow (follow (follow (follow (follow u0z.get 55 true) 4 true) 35 true) 48 false) 46 false)) : False :=
 Gap74.udp (uFY 0x11e602c2763d13baa9913454619020087c72) h (by decide +kernel)
private theorem uCol {c:Context} (h:known c (follow (follow (follow (follow (follow (follow u0z.get 55 true) 4 true) 35 true) 48 false) 46 true) 67 false)) : False :=
 Gap74.udp (uA 0xad4450) h (by decide +kernel)
private theorem uCom {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow u0z.get 55 true) 4 true) 35 true) 48 false) 46 true) 67 true) 68 false)) : False :=
 Gap74.udp (uN2 0x7e4dc4101ee2cf1cf31692c858041453dbc4) h (by decide +kernel)
private def bKA:=tree85 d (fun i=>[JA,JB,JC,JD,JF,JG,JE,JH].getD i JA) (fun i=>[(uEy),(uVh),((fun t=>jU (t%268435456) (t >>> 28))),(uKh),(uBW),(uJe),(uCz),(uCq),(uA),(uDN),(uCc),(uMJ),(uBo),(s 5 8 19),(uBX),(uCI),(uG1),(uC2),(uUl),(uBv),(uFb),(uEv),(uE),(uG4),(uYd)].getD i (uEy)) (uEy) 7 3 5
private theorem uCon {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow u0z.get 55 true) 4 true) 35 true) 48 false) 46 true) 67 true) 68 true) 69 false)) : False :=
 Gap74.udp (bKA 0x169783b312334c23609729fc728429f08280be3d52233b1d20230c0890fed97462ea989af3e7c5c47112ca008b2420914710f801adfc94a0c5e202220230156f7880980323cb0b2fbc9151c210b2592f12c2000c4bc860af87004f5f3135393cbb7f5a53e2e082694a7e4117300c879190b89518982688217d3b150515253546666b5558283f2f8208e48e3cc12020a146160e0bd7595a5b5c6666b7483588e4062c0c62c689842204a4102305648124fde6061625f471b232a22c51ea7e7c69a23eb1a0ca044eb08082451e120bd13787561fbbaa859558380d4844f75f20432e705212737b7729852cb8f372274e2e2e24325832d838475f0e1947a83fc2b72d24604c89a3c2884648c91a4632e140805a48d1c17e206b0ffcbf9faded1d252a7c5e112262447897426405e90b32089217ca8c4092261e3ffe2246a3418826109835a1009c4887830914804a2f7da0ae3f1fef33e63dcba3326ebcf9f2e6349930063c918040b82f3261bbbe0504046c3a1e0c0b3324140c0c2a050a4546804cdea0fefb32854d0a2c432465c78f32584a90e246395f281633b4b105fe518062e18661c29ec10102083c2017b08070dac2ac409b5acdb1e20b5e703012900885ecad3f08f9c252310279ce37878839d9c1c5f6c260d50a14ca9c81caef80357edfb63fc73d94c024410b47a20fa7a69a01d96c06474e05c54bff59494ffc09089949494ac98ae788fc2809541c9d7c14959d478767e232fdf13253f8104d29503e1e1c20025c04584abc26159b942c5bf017b43906c0dc5120cc6e7211c0dcd1a35685111d01c7356f0810334301e0b97b4393668906b9386e68d1ab428c74071cd5bc2028cd0a85e2eb9e0fe900c18873e3c79f5604920109d1e11179fb45103f59639f2422f9d00d40904728228bb5e498544e220b3cbc1c7d09d9c8494448091e260f0f8e2431b41974a9bd8b3a582851200423ea028cd488522efdaa9a11012807c0a90f71e1cf872b93e109362cb615078e2431b41974aab06845932a582871200423ea04c0e5f) h (by decide +kernel)
private def bKB:=tree85 d (fun i=>[JA,JB,JD,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JW,JX,JV,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jl,Jj,Jk,Jm,Jn,JH,Jo,Jp,Jq,Jr,Js,Jt].getD i JA) (fun i=>[(uCC),(uVz),(uVh),(uIa),((fun t=>jU (t%268435456) (t >>> 28))),(uZv),(uHq),(uAe),(uZx),(uA),(uF6),(uN9),(uAW),(uDu),(uEM),(uCd),(uDN),(uP2),(uQS),(uUs),(uQF),(uUv),(uA0),(uK),(uI),(uBS),(uSU),(uE),(uAF),(uAO),(s 6 8 12),(uMK),(uGZ),(uA7),(uYx),(uBT),(uHS),(uUo),(uIH),(uYP),(uDg),(uEl),(uLh),(uCj),(uB),(uBx),(uGa),(s 6 8 13),(uZ2),(uVa),(uYq),(s 7 9 7),(uaj),(uMW),(uZp),(uBe),(uYS),(uEm),(s 8 9 2),(s 7 8 7),(uVq),(uVn),(uHF),(uAS),(uEu),(s 8 10 7),(uJc),(uGm),(uJe),(uJw),(uDO),(uSp),(uM9)].getD i (uCC)) (uCC) 8 6 7
private theorem uCoo {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow u0z.get 55 true) 4 true) 35 true) 48 false) 46 true) 67 true) 68 true) 69 true)) : False :=
 Gap74.udp (d 36 (uCC 0x8924f02c523c7c4dfe1e4e2a614111f3a) (d 45 (uVz 0x62c102d0ca00b48aed85a2a5915a31161644248fb1b2) (d 47 (uVh 0x7e28da9ab061ede2d231ee3c39f0e568df0c49b165b) (d 78 JA (d 74 (d 77 (d 49 (uIa 0x2cbbebeab003c7ea4bb9ce1e5c12d96420089e2) (jU 7410331 0x17f05971f47c17158007a2eea22e0bb9ce1e17042d96420089e2)) (d 79 (d 49 JB (d 103 (uZv 0x277c3dbf56947c5c102694a361a3c22e60190f2321712978446) (d 85 (uHq 0x2a39f9fbf56491c6c5c0807d343e8d8408b8c00d2290b8492f042) (d 90 JD (d 96 (uAe 0xbeb9fbd1f9f160b129316c4c782dce71fa4e5c1991ebc3a) (d 104 (d 105 (bKB 0xd4140a1ac3000fc74bc9700c04171e3cfb30641188102cc10e148be3004eff3fc1e4723b04f0826085c9e0e3261a1284e236fcbbfbecb1f60a227cf3c6f8792c204724c04181a65e4e4190af42e0a80309f00fa3dfd787c576173fc73d941711a10c42f32cbe1488e09) (d 97 (uAW 0x40f13840091) (d 108 (uDu 0x17d5cfcba78fc581611505990781671c73c91d40c623e5f072) (d 109 (d 110 (d 111 (jU 8524569 0x21d0ffa752a1ff048826a54a86fc1e47c30216741935e14a8cc45a) (d 112 (jU 4231957 0xf12d5731190273347133c400f61b98bd6be) (d 106 (bKB 0x71412fad48b08146fb91ccfa9267467b020c7783b17c28143bad1f02ecfc815fc38732acf820a255001448c3c2609de4f47b40c2583a27a00185f908e8c8a8f83ff86198a8c029582020518583613be976cba7898af9ce3695e3f88a92b803e6b8a050223a3e0ffe18662a4294158808146180e84ef23964f6818a23a8c674914a0215a8ce5808136281484e82081190fe0519ee8783b8f82dac3a288e108592c9789610006258ff045f071801446c543209dd8f2140a17cf47b3e1f524ce8cf60418f030960e89e800617e4a45ab3e479fc625803f8c6c2da0b641fc500a136281584e423ac927bf67174fa059ab82c7d15c849492b801190e1a2147d209048c4a22108a20a96e322814088a8f82bf8062e18662a42958202e57bf15427fbd2fa286c26064535551308018c08a42692f8390388d4c86c13af9dc291f7ecd734a3f8102694a37078708067011682f0e401614ef0763e96ac74a2310132d2d2c6c90f100192c7f08bc398028898a862138a050221a7a395fea78fcc511d4633a48a5010ad4ce581213ef8f63f7eceb9b2c31b170a27ec3c91720239a11485e05e4f41892eea7127e3cf871da67ed98978d93a8c669b8274227aebe40b08f76127bf67170f9e8166ae0b1f457212524ae0046438a05100e3008cbe8ca284080fefd9c5c3e7a059ab82c7d1403212524be100eefd9f43e7a059ab82c7d14032c524be0f0effd12bf218f171ff1e7d9a0b844450a2171c6f280e336221704e4f) (bKB 0xf2723c1dcf111e2fe7e601dc63614030196321c00a136261304ef4140a1f8ec7f4020504709e21e5fa7e98063e10858ab0e0050a30f08c278327e86c92eb3f319a814284f24f24fc4f61208e049e4780df81700414d898761394915e87e1b3dfaf90fc76f00dd912259106c611d80ab40c590ec123d0040cd8b07e13c0c3d83a27a00185f90d3244f7e9f8a22a007e8a2b4a9632a08c37a200288d8b05e13c143d1c3c1a327c1a422a1a80307b883431aa91410187792bc9f17c98f9807718d8500c064046478284d8984c138a0503a4a3e043af86198a90a560808146160d84e4817e97ec7c8a7ea2a16c23042243aa0808c9058c0088908d28be4364104362e2004e27e8161f1fd3cc3e2384078468461e118028b9088e0260102282308e056c5e2412126322384e871d5268262104ac081ce21)))) (d 120 (jU 4231960 0x2e4e70ab9828f893d103c1793c4074a081f31789e) (d 131 JP (d 132 (d 133 (uMK 0x3ebf4e7f8bcb51846e132dba61706623cbc3a) (d 130 (bKB 0xbe7318c409d49ed27e35df0e84f870e62db020645b0c39709645b214c81448c5c3809de50e5d245d751f9ee38732df0e1ccb741519c3c512643320ad17863e9c5f092bae84a0304128d1ad0c100018687e46703881466c543109e2420488b623d00061de28141aa22d08348012879c96c48424f17e89c918d862181fc43801026e382109c5028351278bf44e48c6c310c8288f0409b8d078271173e9048246251108451054b786398c61c208628840e0f034326c828880a09160f20ee04df29f3c6308f518139321e061461a1004e5a21) (d 134 (uN9 0xaa7e3b3eccb50a2c432465c78f32584a92224722f94) (d 115 (bKB 0x792fa24b6fa3d61d14470842c964bc4b0800312c7f822f838c00a2362a1984e281443a352bebad87b8c234f0c332b80e2f0b60b88006146261484f248a3ea4d00940ff2d24ccad87b0b3f013b0b0b352f0001070f00081712590f090038d18c87813a060c510e21c5881cbbc444dd3a27a00185fc2c7dd233328a101cb7c3c65bba27a00185fc2c55b41a2c025442241a2a1a8034bfa490bf9f3c6308f518138a1887818518683e138fa3d61d14470842c964bc4b0800312e45822f8390288d8a060139ca8c397d108d09c9d4fd27e6c3fe3c4761ff1e3d97c8183e630852f124598ba60028cd8c07813c92289a281449a503f9fe4354787d287c5c10134a3086c07845cc03388c83e4a90d8640e226381e84e81631843887162072ef1155388ccca284072df31332824d04c420904a80a16ea62c12803ace281424bd0ef61e311c448c6cac500297010ce2f8550184d8b056139cc4a674c47bd5874511c26c4515a36aa80b0c7545f0d201046c583109c50288b460cc1f73e7f4fab87cbe54e835acacab6ac0fba9108a244918f503357e34804bbc4f4084c392b0042bc0061371c0f84f025c452489a927b148e3a23c8a831e459048905068549252a08b50a10568140a198c2180b00422128c082d55f2e27cfe90fd787427c38732d802078bc00859685e2801048c583309d0d844dee16c96e4209048c637158cc0814a9802653cf628b4aa1feeacba2fb6228ad1b555c18e57c008236221484e7a83010a5133388c8c96488484848aa80f28fcbee5f38f4084c392b0042211e0d27e731410527c840e084281a193a88a0a09144008137880e749f687d9ba0566ab02d50248458c55842978a05042fefcf18c23d4604e28621e061461a0f84fe7f68776f04eed3be839328be061361a1004e2ccda12e1a664a9223a00a24e60c2cdc5741104824322140a20ca3e5f) (d 148 (uZ2 0xbf433f3f2a3a1fa05c2484c5d4131705da69a0fa89a1701942362f05a) (jU 7410460 0x7f3fdcf87d287c5c10134a3086c07845cc03388c83c4a5486c32)))))) (d 148 (jU 7410456 0x9f431f5351f87c2c131284c4d8262e09b9ce0fd242c5c198478bc3a) (d 149 (bKB 0xf29a4bbfaa6f75df87ecb910da84dd79f3e881a72617304a9191c954a1b33e81c84c603f09d57adf6bd6de89020568225cad100c52d022c5f02c82863e588bf6b8fbbe80cf9e4fe380d6843168922b800c236221584ebe904b8fe55afb29cc3f71711cc8d3c7c7c88e4cc8c0c094f88e22242c624681c86c5c3f09e6168bf236dfedbf1e23b2e6c59b1c9cb909862c4893273c5f680e3362c1c04f329a2af5bed7abbb40a5a9a3224cb024342980428aa1222f8542fcd154b811fb5f71c09b34d14d13d1c34452c025c1846c482a09c517f0f8b0e64398be2621fb841005e26262840fa04c02e5009af400815d1c5e824d820a4c684b09e5c2fe628dde647cb0b8dc23ad1e45f25f25f48039644eab03893388f11693596263410537302484e3eafe9e90f4da02a696826224cb04a816811a2488be158be19) (d 151 (jU 9474969 0x13f40b23fa3cc1f11c201e11a1183c230050b9088e0260102282308e056c2f12) (d 121 (d 155 (d 156 (bKB 0x9d0c5333e6b2c2d8d264929296962aa0f2b11d0be8bd0208dca86213cf27c80438c4c88a126072ee3f621faee88f87fa038620821a8884a0216e0c236241584f9499ded6426719a4c9a5a5ad27959e5fb158def4082372a1784e07) (d 159 (uGa 0x4021b421c438b1) (d 160 (d 161 (bKB 0x5110053d050493412741067c5028a35217d4aa678c85fa02c0908306348835a102055c684013df152a07221c85f0c14151a34eb2308840814344b830cdc986013978b9be67a53ac7e30a0deb702d090820c53848cbd2a99e329fc54002420c18d220d684081571a1004ff08089f10fae31848618e62078621e0a147201284fc044fd48f0c30f8602389a006157180f04fc22a8fb9cf66aca8f51814081adc806147201204e4aeaf7818184dd6ca0fe606137160e04e3f978fbbe80cf9e4fe380d6843081a248be0c236201504e3f97ebbe80cf9a4fa3866822881a248be0c236201404e15) (d 166 (jU 6364052 0xfe037d2f5038b61e39ec9022c400828a42c61bc4) (d 167 (d 168 (d 169 (jU 4232074 0x741f970873306e15c5ba) (d 170 (jU 6363922 0x1f857fd77503c3fd01c313d30110920410b7) (jU 6364044 0xfcac9d0182c67e01a008589f))) (d 170 (jU 5280522 0x7d2eedf87e13290c886b) (d 171 (d 172 (uN9 0xe37f0f5776814b534644996048685300851542445f) Jb) (d 173 (jU 6364056 0xbe4fdce9e0fc581611505990781671c73c91d40c608f85f072) (d 174 (bKB 0xbeb03f954ef629cc1fb8b8473234f1f1f22393323030253e11c444858c48d0390dcb88013d8ad17e46f4fdb7e3c4765cd8b36393972130c5891264e78bed01c66c583809ec8bbd2fe7eaeed0296a68c8932c090d0a6010a2a8488be150bee6b00fed75f278ba9938992bf3cf482643e8f11d2270997838c98806413fd5f9be887a6d01534b4131126582540b408d12442f856d7d78f0febc9f9a9ef0aa311c448c647894200a23b4ad2f101026c5c3309dd1603f275ea7cd79ce1b4471c56a446a061130d08c271f57f9f27c3a1e61e067168919d8601700110b51945f0609b160cc2790580fc13da2ff6b070719220729092108184ae342409c4faeff1d653dc87e9bc3fe8845abd0731c4e6760a744003132f4b62723b0103e69ec03f9563e6d60e2e11cc8d3c7c7c88e4cc8c0c094f847111216312340e4372e1e84e3eaf9ced07d0bf44895a084b95a2018a5a4c2f81640c337241884e19) (d 179 (d 176 (jU 9474841 0x67d03cb7f3edb987c5b0a0f0bd0bc3c2f00717a916c06c1105d05e16c0dd8bc13) (d 95 (bKB 0x5a2d4e8b75c1b6e88c85bb5e1a6f584c13cdf8928e2644086fdcd8881140a1f491e9e6fdc1f0e0041735b901771d74582500759f0cf22f07c8e414f047143f174052108c822e0a1371c1384e7f65ce2c87c1fa62dcd26208622487fc4590e0c237201604ecb80c1611d4f8cb5af887d01463090c31cc40f0c43c1428e442709dcd8475be2855ab5d887211d07f05468d3ac8c22102148870619b920c0275c611d4f89733e27e590f2dc7008b3158542c618e62482da2981428e4c3309efc494713220437e4c44e37e0437ee5ad7ea44050c30f8602389a0061571a1004e305fb1ed90f6cdb76c08b1087148bfe436385960a3471e1704ee36cb7482fc45c7f3220437e4945a37e0437f706db95d2ed7869bd5f2fcfe1f341faca2b499228a6922a818c0fd630be0e4082372a1784e45c6837e0437e80b3d07adc1fbcc4b8b0ea319ca3639288e917c274081372a1884eca60b53f41ef6b21338cd2658e39a492b3ca44758de94082372a1904e6f8370ffa79b8ae3606c72c9c70e3e23f29b8c38479b96f40e337241b84e451df9fed87c3a1f46f7e3fd18e86c56b3a2d1bd1d8ec76c531fb40de61247d896fa6f8fe8625b4fc056fd48f0c30f8602389a006157180f04e23160fffea97998b5828a88e4865a3a3a625622a45c1fb8ce4819b6ec26153f4876c87f500b28c821846123e90e06037201404e4d) (bKB 0x5a2dd6ab65c1b70c8c85c4408a050b2bef271460c0a20870a820202a8060571a1184ff1fe73cb81e628fe314c09608c4113e0a1371c1304e6862802bae7147b10e4396206b9e6061cdfa1e8e7425018209468d68608002a0fc867080a337281904ec2e227ee7fa1e514e983f9c6709d0150c6729c6719cd32c45310c921c4710384e54837e2412637302604e15))) (jU 7445400 0x5fc2fbfd9a9c132ee0ecd42f691951a3445c931f055166a64e89f24))))))) (d 170 (jU 6364056 0xbecfd7e9e0fc581611505990781671c73c91d40c608f85f072) (jU 7410580 0x9f958d03c3c3e84e260318988064244a84e4eb06c2a))))) (bKB 0x8c85c4408a050fa3f978fcbe00cf9e4fe380d684308189e92c0c236201504fd703030d150928073be09)))) (d 159 (jU 6366104 0x5f73f23d1e71602c10a416310780b1c3871e2439406191ac0e2) (jU 8493978 0x13f7133b30b87ec583f1382c041850a270c087108862c84e18b1a5588c2))) (bKB 0x2fa7c8c85c4408a050fa3f97edbe288b821fa28ad2e2063a018230be0e40c2362a1704ebf97daee61fd8989ad8287e62626cab6220e328416062e2242c22c40e436301f04f7c7cfbbabbc3e2c1625098b6098f05b9ce0fd270b83308f178740c226301d84ea20d))))))))) (jU 7410459 0x5cbf8727131250f8b8202694a1f9045cc0321e4642e25227098d813))))) (uVq 0xa3f7f5d8fb2c7c5c2889b2cb1ba1e48b9011c8988a42e32c9446c9c50))))))) (uVn 0x5dbf89e624af8b82134a57e4117300c879190b89489c27b13))) (d 12 (uA 0xbc404c) (d 77 (d 49 (uHF 0xe3e27edab9645c824e4e152b39c867c010d727071db3c8c9f7162) (uAS 0xefd26cc1f41da7c082001da89889c1dcf23d04964c10cb39127d0a2)) (d 90 (bKB 0x18a5dbe0fc57c5117041fa28ad2e2063ae08c17c1c400611b960c027313ea445028c62fb1cc0bf4fafd2fd12256824b95a2018a5a0c597c0b209a27463cb2512ce5504ce8fa3cf3f7cfc52816068cec499a5438410fac3078e2194c9141020cf83b24413e6fec3fe8f101418306303040c3d0000a157221484e53fe31df81663e706b0e89621d249502fa0a040c237241684f1b07708084848c0617f79acbc887217c57054c15209469d646029a102050513e16b5ef2c944aa82453fc8f9e1fbe2bca0581a33b126504821c1426e482909d817cb9f5e95a128f8b04b45c5800660110b32178741442f8ec830e9be8c7be73d041550d445448912c0d122011c990213c1030cdcb06e13e49661fcf9667057ce706d0af07f115215c01444e3c2809d5412b9f3f41f15e502c0d19d893282410e0a137241284e3c59bc43c1f0fc52816068cec499a510e0a137261404e40140c008324c88a040941e55dc4c4f95c4c91028c4c40fc8912c944cb0c3918098237b1c40e3362c1d04e21f563970a831c8084c276240c40e0a31) (d 49 JB (d 202 (d 200 (d 96 (d 20 Jp (d 20 Jq (jU 6364048 0x22b3f7e77a19098898613d30107e286087))) (d 70 (uK 0x83b840424246) (d 125 (d 95 (d 203 (d 105 (d 20 (jU 7478168 0x1b3f9fbe17e42fc8888889c8203f3131363591205184409412162142) (d 20 (jU 6364048 0x6cfdf81643e11c2cd5c118fa2806424a485f) (jU 5282706 0x161e788ef91f0bf2816068cec499412087))) (d 97 (uAW 0x40f13840091) (d 108 (bKB 0x198f1cadfdfe28cf8094162225848960b0984c26351801500730284442b07223970fc27637f7fdf11c9be39f851e0d289187c50e3cf973e1d60e09fc98307f049030cdcc87e13ae08fa3497f932b1e43044244c46226227113939390f1aa11912119991784049e88408befd3a4c44e37e0437e09) (d 110 (bKB 0x3a14285df96e5d57a0993202ef8f1e7481504488047e64084f041835f061e5ff38e8b02984c62246361588001cc8784824a0509b170bc277238a097d6a45840a37de053fa7edfefa5fa241815a092e568806296932f81641446ed579fb7c67a21e847054d2d04c4499609502d02344910be17b5f1a0d) (bKB 0x1e0eed3fef80bb97915c1c1c64ac7c081424a800512b8f0a427140a20d28974fafd3b4caa55ab560dd52d0ee2c8bafa9e7e5fbde85fa241815a084b95a2018a5a4c2f81640c337261984e5f27f8d78fcde1721c462f88c91ea23011cc59b0be232018c5118e21f2c9b012410337302404fb4f11f235efe6f519e04a1644962496162626266a600a11c01f982889085f0721b9710827d06d8745f13cda4e7f3fa08481760c103e3cfb120400030e19f0607e101866e5c3c09ca37f89f7f9fd0424298304128d1ad0c10000c68a703882d6bca21f88fbf27fa3d017042814172905c0b9a3469d22354031411d85f02c81c66e644209eb0b3b0e57ccf36fcaeb887b42fda208320aada0b32e2b9ae01a82968802035a008c617c040931b9712827d909f0657cfccfdbf215ec24641da4101fd8d8d909dac8a015921b24617d04ad0390dcc08a138f90ec77df95e887a11c1534b4131126582540b408d12442f862d7eb1ed91dfbf95ea33e0250588896122582c2613098d46005401cc0a1110ac1c88e5c4109f41ae3a2fd36a79fc5e821205d83040f8f3ec4810000c3867c181f840619b970e82728bfe31dfe2f41090a60c104a346b430400031a29c0e20b5af2887e29efd9fe3f405c10a0505ca41702e68d1a7488d500c5047617c0b20719b9910827d321644988008881923ea1c0cfcfdbfff5c87b45fb441064155b41665c5735c035052d100406b40118c5f01024c6c5c4909f5427c181fb3f3f43c857b091907690407f636364276b228056486c9185f412b40e437302284ef99da8f7fff487a2382a696826224cb04a816811a2488be178bf9e7b4a8f7fff533c0942c892c492c2c4c4c4cd4c0144700fcc1444845f0721b170fc27074cafcbf876759714684748ca8d1aa4389540b9c0fe36811800485b40a337301c84fa0d1144e5fefe1fa7e9f882c2e09008012e254b85c623118aac182b5204c5611c211ca441b10414dcd89c13e9152587daf5579622cc3083c73d92080030c33c103f101446e583209ca25f93f7f4fd0424298304128d1ad0c10000c68a703882d6bc921f9fefc7cff7d4ce09459b0413b2413b164c99307a83c0288c046a4508bc1c84c604509dfdfdff6093f7fce7e01f1038340f9681f01f244895e04787e44fe1fb068482066c644409e3668ab9a765ccfb6fe9d721ed17ed104190556d0599715cd700d414b440101ad0046317c040931b1712427ce09f0665cfecfc5f215ec24641da4101fd8d8d909dac8a015921b24617d04ad0390dcc08a1389faf67fbfa7b90fd17fa2116af41cc71399d829d1000c4cbd058ec4e4760207cd3ae2242abf9b933c8911c104a346b430400031a23917c0b1401647f33f7f4a37a0c413084c1a51804e141821e0c247201484eff97723a98d458f0a4827e54262f3ca952a0f34c6c2e42cb88d50810f91c410426342204e5234ffbf82f22b83838c958905810284960a2571c1384fa7fbecbc15fc38732ac90b122560a247181104fa7fbe672c87c804b2411a22c50a34c0240858a25608247281804e53))))) (jU 6364049 0x96cfdf81643e11c2cd5c118fa2b90929215c0)) (bKB 0xdd0a0514a3b9d7e388d787da1f03c567205e9a68d8449802b7810a21010781594df910c10325322284f7cfe7f47e2f85c5fe2cc989c312bc78f6e8404e5804c88c11221102794ab31c410337362384f4207)) Jo))) (bKB 0xdd0a0514b332b4207)) (bKB 0x17e9ddd0a0514aec9df97e448507e08251a35a18200018d44642f81640c337281904eec9df96f41090a60c104a346b430400031a883f816415b5f4209))))))))))) h (by decide +kernel)
private theorem uCop {c:Context} (h:known c (follow (follow (follow (follow u0z.get 55 true) 4 true) 35 true) 48 true)) : False :=
 Gap74.udp (d 46 (uaA 0x62c102d0ca00b48aedaaa5915a31161644248fb1b2) (uKj 0x6c9a10fb12c3f39c5d4ace16042951c13)) h (by decide +kernel)
theorem uCjb {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZAy x8 x23 x10)
 (r1:bZBg x23 x11)
 (r2:bZAz x23 x11)
 (r3:bZIh x24 x23 x29)
 (r4:bZAg x24 x23 x29)
 (r5:0≤x25)
 (r6:bZGJ x25 x29 x11 x8)
 (r7:bZx x25 x29 x11 x8)
 (r8:bZBg x25 x14)
 (r9:bZAz x25 x14)
 (r10:0≤x26)
 (r11:bZGJ x26 x29 x11 x8)
 (r12:bZx x26 x29 x11 x8)
 (r13:bZBg x26 x15)
 (r14:bZAz x26 x15)
 (r15:bZDj x8 x16)
 (r16:bZAf x8 x16)
 (r17:bZGk x2 x3 x17)
 (r18:bZNN x2 x3 x12)
 (r19:bZFC x18 x32 x13)
 (r20:bZHi x23 x8 x10)
 (r21:0≤x8)
 (r22:0≤x20)
 (r23:bZE2 x8 x20 x27 x31)
 (r24:bZCB x8 x20 x27 x31)
 (r25:bZAy x29 x27 x18)
 (r26:bZBM x29 x27 x18)
 (r27:bZE8 x11 x21)
 (r28:bZAt x22 x24)
 (r29:bZDk x31)
 (r30:0≤x33)
 (r31:bZCa x27 x9 x0)
 (r32:bZEv x27 x9 x0)
 (r33:bZAy x1 x9 x19)
 (r34:bZBM x1 x9 x19)
 (r35:bZBO x29 x23 x11 x8 x2)
 (r36:bZI6 x29 x23 x11 x8 x2)
 (r37:bZCr x27 x18 x8 x2 x14 x1)
 (r38:0≤x18)
 (r39:bZCr x27 x18 x8 x2 x15 x1)
 (r40:bZES x5 x21 x8 x2)
 (r41:bZDu x5 x21 x8 x2)
 (r42:bZBn x4 x27 x18 x3 x8 x2)
 (r43:bZB3 x4 x27 x18 x3 x8 x2)
 (r44:bZB9 x7 x27 x18 x32 x8 x2)
 (r45:bZBs x6 x5)
 (r46:bZA2 x5 x6)
 (r47:bZAE x4 x7 x6)
 (r48:bZAE x6 x4 x7)
 (r49:bZA2 x19 x33)
 (r50:bZBf x18 x19)
 (r51:bZAt x18 x19)
 (r52:bZBf x31 x0)
 (r53:bZAt x31 x0)
 (r54:bZHQ x22 x28 x27)
 (r55:bZHI x28 x22 x27)
 (r56:bZBf x32 x33)
 (r57:bZAt x32 x33)
 (r58:bZIS x21 x28 x8 x9 x27 x16)
 (r59:0≤2*x21+(-1)*x28+x8+x9+x30)
 (r60:0≤3*x21+(-2)*x8+8*x16+2*x30)
 (r61:0≤3*x21+(-1)*x22+(-2)*x8+(-1)*x9+6*x16+x30)
 (r62:0≤4*x21+(-1)*x22+x8+2*x16+2*x30)
 (r63:bZJz x2 x3 x17)
 (r64:0≤(-2)*x3+(-8)*x12+x30)
 (r65:bZHW x18 x32 x13)
 (r66:0≤-1+(-2)*x21+x28+(-1)*x9+(-2)*x16+(-1)*x30)
 (r67:bZV x16)
 (r68:bZV x12)
 (r69:bZC2 x23 x11)
 (r70:bZa x14)
 (r71:bZDg x11)
 (r72:bZDy x10)
 (r73:bZAN x17)
 (r74:bZa x15)
 (r75:bZHX x10)
 (r76:bZDA x1)
 (r77:bZa x13)
 (r78:bZV x9)
 (r79:bZLM x2)
 (r80:bZG8 x5)
 (r81:bZP3 x24)
 (r82:bZJo x21)
 (r83:bZGD x11)
 (r84:bZCi x8)
 (r85:bZDA x17)
 (r86:(0≤-32+(-1)*x3∨0≤31+x3))
 (r87:bZO4 x22)
 (r88:(0≤-44+(-1)*x30∨0≤43+x30))
 (r89:bZHt x11)
 (r90:bZBK x12)
 (r91:bZG7 x11)
 (r92:bZOe x2 x3 x12)
 (r93:(0≤-50+(-1)*x30∨0≤49+x30))
 (r94:bZMr x23)
 (r95:bZa x16)
 (r96:bZAN x13)
 (r97:bZDA x12)
 (r98:(0≤67+(-1)*x5∨0≤-68+x5))
 (r99:bZP8 x28)
 (r100:bZLO x7)
 (r101:bZGs x18)
 (r102:(0≤-2+x2+x8+(-1)*x9+x11+(-1)*x16+x18+x27+(-1)*x29∨0≤1+(-1)*x2+(-1)*x8+x9+(-1)*x11+x16+(-1)*x18+(-1)*x27+x29))
 (r103:bZGd x11)
 (r104:bZP9 x10)
 (r105:bZFQ x17)
 (r106:bZDg x8)
 (r107:bZKW x1)
 (r108:bZBK x13)
 (r109:(0≤-23+(-1)*x2∨0≤22+x2))
 (r110:bZO5 x1)
 (r111:(0≤131+(-1)*x24∨0≤-132+x24))
 (r112:bZQA x5)
 (r113:bZG8 x18)
 (r114:bZEq x12)
 (r115:bZMz x2 x3 x12)
 (r116:(0≤2+(-1)*x2+x3+8*x12∨0≤-3+x2+(-1)*x3+(-8)*x12))
 (r117:(0≤96+(-1)*x21∨0≤-97+x21))
 (r118:(0≤-48+(-1)*x10∨0≤47+x10))
 (r119:(0≤-47+(-1)*x10∨0≤46+x10))
 (r120:bZGs x17)
 (r121:bZa x9)
 (r122:bZQJ x7)
 (r123:bZQJ x11)
 (r124:(0≤-128+(-1)*x30∨0≤127+x30))
 (r125:bZAN x16)
 (r126:bZO5 x11)
 (r127:(0≤72+(-1)*x28∨0≤-73+x28))
 (r128:bZBK x16)
 (r129:(0≤-137+(-1)*x30∨0≤136+x30))
 (r130:bZPk x21)
 (r131:bZFf x12)
 (r132:(0≤53+(-1)*x7∨0≤-54+x7))
 (r133:bZG7 x17)
 (r134:(0≤101+(-1)*x23∨0≤-102+x23))
 (r135:bZIT x18)
 (r136:bZKT x18)
 (r137:(0≤-50+(-1)*x10∨0≤49+x10))
 (r138:(0≤-52+(-1)*x10∨0≤51+x10))
 (r139:(0≤101+(-1)*x5∨0≤-102+x5))
 (r140:(0≤-104+(-1)*x3∨0≤103+x3))
 (r141:(0≤-51+(-1)*x10∨0≤50+x10))
 (r142:(0≤-136+(-1)*x30∨0≤135+x30))
 (r143:(0≤105+(-1)*x21∨0≤-106+x21))
 (r144:bZOo x2 x3 x12)
 (r145:(0≤78+(-1)*x28∨0≤-79+x28))
 (r146:(0≤52+(-1)*x11∨0≤-53+x11))
 (r147:(0≤53+(-1)*x11∨0≤-54+x11))
 (r148:bZCi x13)
 (r149:(0≤128+(-1)*x5∨0≤-129+x5))
 (r150:(0≤-61+(-1)*x10∨0≤60+x10))
 (r151:bZFQ x12)
 (r152:(0≤130+(-1)*x21∨0≤-131+x21))
 (r153:(0≤-168+(-1)*x30∨0≤167+x30))
 (r154:bZIt x17)
 (r155:(0≤-138+(-1)*x3∨0≤137+x3))
 (r156:bZL0 x18)
 (r157:(0≤-174+(-1)*x30∨0≤173+x30))
 (r158:(0≤97+(-1)*x28∨0≤-98+x28))
 (r159:bZDg x13)
 (r160:(0≤-80+(-1)*x10∨0≤79+x10))
 (r161:(0≤240+(-1)*x22∨0≤-241+x22))
 (r162:(0≤120+(-1)*x28∨0≤-121+x28))
 (r163:(0≤240+(-1)*x24∨0≤-241+x24))
 (r164:(0≤161+(-1)*x23∨0≤-162+x23))
 (r165:bZO9 x19)
 (r166:bZGD x12)
 (r167:(0≤-217+(-1)*x30∨0≤216+x30))
 (r168:(0≤87+(-1)*x29∨0≤-88+x29))
 (r169:bZP4 x11)
 (r170:bZDA x13)
 (r171:bZGs x12)
 (r172:bZL0 x17)
 (r173:bZFr x13)
 (r174:(0≤224+(-1)*x5∨0≤-225+x5))
 (r175:(0≤225+(-1)*x21∨0≤-226+x21))
 (r176:bZH6 x12)
 (r177:(0≤226+(-1)*x21∨0≤-227+x21))
 (r178:bZKN x17)
 (r179:(0≤-57+(-1)*x2∨0≤56+x2))
 (r180:bZQB x17)
 (r181:(0≤229+(-1)*x21∨0≤-230+x21))
 (r182:(0≤229+(-1)*x23∨0≤-230+x23))
 (r183:(0≤57+(-1)*x19∨0≤-58+x19))
 (r184:(0≤-51+(-1)*x13+x18∨0≤50+x13+(-1)*x18))
 (r185:(0≤348+(-1)*x24∨0≤-349+x24))
 (r186:(0≤116+(-1)*x11∨0≤-117+x11))
 (r187:(0≤175+(-1)*x28∨0≤-176+x28))
 (r188:(0≤-235+(-1)*x3∨0≤234+x3))
 (r189:(0≤351+(-1)*x24∨0≤-352+x24))
 (r190:(0≤176+(-1)*x28∨0≤-177+x28))
 (r191:(0≤-1+x2+(-1)*x3+(-2)*x12+(-3)*x17∨0≤(-1)*x2+x3+2*x12+3*x17))
 (r192:bZQK x19)
 (r193:(0≤5+(-1)*x2+x3+8*x12∨0≤-6+x2+(-1)*x3+(-8)*x12))
 (r194:bZG6 x12)
 (r195:bZEq x13)
 (r196:(0≤(-1)*x0+(-1)*x2+(-1)*x9+(-1)*x10+x14+(-1)*x18+(-1)*x23+x29∨0≤-1+x0+x2+x9+x10+(-1)*x14+x18+x23+(-1)*x29))
 (r197:bZPM x10)
 (r198:bZFb x11)
 (r199:bZDg x17)
 (r200:bZBK x15)
 (r201:bZMs x10)
 (r202:bZQL x10)
 (r203:(0≤-28+(-1)*x10∨0≤27+x10))
 (r204:bZGd x17)
 (r205:(0≤115+(-1)*x5∨0≤-116+x5))
 (r206:bZFb x12)
 (r207:bZIT x17)
 (r208:bZAN x15)
 (r209:bZC2 x25 x14)
 (r210:bZP5 x11)
 (r211:bZJo x17)
 (r212:(0≤147+(-1)*x5∨0≤-148+x5))
 (r213:bZGd x12)
 (r214:bZL4 x17)
 (r215:(0≤81+(-1)*x11∨0≤-82+x11))
 (r216:(0≤179+(-1)*x5∨0≤-180+x5))
 (r217:bZHt x12)
 (r218:bZMr x17)
 (r219:(0≤97+(-1)*x11∨0≤-98+x11))
 (r220:bZJn x12)
 (r221:bZIb x10 x11 x16 x23)
 : False := by
 have r:present (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33) u0z:=⟨⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨⟨r30,r31⟩,⟨r32,r33⟩⟩⟩,⟨⟨r34,⟨r35,r36⟩⟩,⟨⟨r37,r38⟩,⟨r39,r40⟩⟩⟩⟩,⟨⟨⟨r41,⟨r42,r43⟩⟩,⟨⟨r44,r45⟩,⟨r46,r47⟩⟩⟩,⟨⟨r48,⟨r49,r50⟩⟩,⟨⟨r51,r52⟩,⟨r53,r54⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r55,⟨r56,r57⟩⟩,⟨⟨r58,r59⟩,⟨r60,r61⟩⟩⟩,⟨⟨r62,⟨r63,r64⟩⟩,⟨⟨r65,r66⟩,⟨r67,r68⟩⟩⟩⟩,⟨⟨⟨r69,⟨r70,r71⟩⟩,⟨⟨r72,r73⟩,⟨r74,r75⟩⟩⟩,⟨⟨r76,⟨r77,r78⟩⟩,⟨⟨r79,r80⟩,⟨r81,r82⟩⟩⟩⟩⟩,⟨⟨⟨⟨r83,⟨r84,r85⟩⟩,⟨⟨r86,r87⟩,⟨r88,r89⟩⟩⟩,⟨⟨r90,⟨r91,r92⟩⟩,⟨⟨r93,r94⟩,⟨r95,r96⟩⟩⟩⟩,⟨⟨⟨r97,⟨r98,r99⟩⟩,⟨⟨r100,r101⟩,⟨r102,r103⟩⟩⟩,⟨⟨r104,⟨r105,r106⟩⟩,⟨⟨r107,r108⟩,⟨r109,r110⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r111,⟨r112,r113⟩⟩,⟨r114,⟨r115,r116⟩⟩⟩,⟨⟨r117,⟨r118,r119⟩⟩,⟨⟨r120,r121⟩,⟨r122,r123⟩⟩⟩⟩,⟨⟨⟨r124,⟨r125,r126⟩⟩,⟨⟨r127,r128⟩,⟨r129,r130⟩⟩⟩,⟨⟨r131,⟨r132,r133⟩⟩,⟨⟨r134,r135⟩,⟨r136,r137⟩⟩⟩⟩⟩,⟨⟨⟨⟨r138,⟨r139,r140⟩⟩,⟨⟨r141,r142⟩,⟨r143,r144⟩⟩⟩,⟨⟨r145,⟨r146,r147⟩⟩,⟨⟨r148,r149⟩,⟨r150,r151⟩⟩⟩⟩,⟨⟨⟨r152,⟨r153,r154⟩⟩,⟨⟨r155,r156⟩,⟨r157,r158⟩⟩⟩,⟨⟨r159,⟨r160,r161⟩⟩,⟨⟨r162,r163⟩,⟨r164,r165⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r166,⟨r167,r168⟩⟩,⟨⟨r169,r170⟩,⟨r171,r172⟩⟩⟩,⟨⟨r173,⟨r174,r175⟩⟩,⟨⟨r176,r177⟩,⟨r178,r179⟩⟩⟩⟩,⟨⟨⟨r180,⟨r181,r182⟩⟩,⟨⟨r183,r184⟩,⟨r185,r186⟩⟩⟩,⟨⟨r187,⟨r188,r189⟩⟩,⟨⟨r190,r191⟩,⟨r192,r193⟩⟩⟩⟩⟩,⟨⟨⟨⟨r194,⟨r195,r196⟩⟩,⟨⟨r197,r198⟩,⟨r199,r200⟩⟩⟩,⟨⟨r201,⟨r202,r203⟩⟩,⟨⟨r204,r205⟩,⟨r206,r207⟩⟩⟩⟩,⟨⟨⟨r208,⟨r209,r210⟩⟩,⟨⟨r211,r212⟩,⟨r213,r214⟩⟩⟩,⟨⟨r215,⟨r216,r217⟩⟩,⟨⟨r218,r219⟩,⟨r220,r221⟩⟩⟩⟩⟩⟩⟩⟩
 exact (bk 55 uCoh (bk 4 uCoi (bk 35 uCoj (bk 48 (bk 46 uCok (bk 67 uCol (bk 68 uCom (bk 69 uCon uCoo)))) uCop)))) (load r)
private def bKC:=tree85 d (fun i=>[Ju,Jv,Jw,Jx,Jy,Jz,J2,J0,J1,J3,J4,J5,J6,J7,J8,J9,JAA,JAB,JAC].getD i Ju) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uEM),(uaA),(uE0),(uC8),(uA),(uI),(uUq),(uPq),(uYN),(uCj),(uQm),(uJB),(uP1),(uEv),(uIo),(uAe),(uJw),(uQG),(uNx),(uCY),(uCd),(uPm),(uDO),(uBp),(uEN),(uCR),(s 5 8 20),(uAU),(uDi),(uG3),(uP0),(uZX),(uGD),(uW),(uJT),(uJX),(uIB),(uHk),(uAv),(uCz),(uAP),(uUk),(uMQ),(uVt),(uAu),(uBT),(uAW),(uOP),(uS3),(uEb),(uHh),(uBi),(uNV),(uE5),(uB),(uZ2),(uAR),(uaY),(uHW),(s 7 11 6),(uZA),(uEy),(s 8 11 3),(uZl),(uHf),(uEP),(uVa),(uSp),(uZC),(uVS),(uM9),(uIp),(uBl),(uGa),(uQw),(uQH),(s 8 12 7),(s 7 12 8),(s 8 12 6),(uBz),(uII),(uL),(uDp),(uFY),(uCG)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 8 5 7
theorem uCjc {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35:ℤ}
 (r0:bZPl x8 x25 x10)
 (r1:bZBM x8 x25 x10)
 (r2:bZBg x25 x11)
 (r3:bZAz x25 x11)
 (r4:bZIh x26 x25 x31)
 (r5:bZAg x26 x25 x31)
 (r6:0≤x27)
 (r7:bZGJ x27 x31 x11 x8)
 (r8:bZx x27 x31 x11 x8)
 (r9:bZBg x27 x15)
 (r10:0≤x28)
 (r11:bZOO x28 x31 x11 x8)
 (r12:bZEE x28 x31 x11 x8)
 (r13:bZBg x28 x16)
 (r14:bZAz x28 x16)
 (r15:bZGw x22 x17)
 (r16:bZJd x22 x17)
 (r17:bZDj x8 x18)
 (r18:bZAf x8 x18)
 (r19:bZGk x2 x3 x19)
 (r20:bZGw x5 x12)
 (r21:bZNN x2 x3 x13)
 (r22:bZFC x20 x34 x14)
 (r23:bZI1 x25 x8 x10)
 (r24:0≤x8)
 (r25:0≤x22)
 (r26:bZE2 x8 x22 x29 x33)
 (r27:bZCB x8 x22 x29 x33)
 (r28:bZAy x31 x29 x20)
 (r29:bZBM x31 x29 x20)
 (r30:bZAz x25 x31)
 (r31:bZE8 x11 x23)
 (r32:bZAt x24 x26)
 (r33:bZDk x33)
 (r34:0≤x35)
 (r35:bZCa x29 x9 x0)
 (r36:bZEv x29 x9 x0)
 (r37:bZAy x1 x9 x21)
 (r38:bZBM x1 x9 x21)
 (r39:bZBO x31 x25 x11 x8 x2)
 (r40:bZI6 x31 x25 x11 x8 x2)
 (r41:bZCr x29 x20 x8 x2 x15 x1)
 (r42:0≤x3+x23)
 (r43:bZCr x29 x20 x8 x2 x16 x1)
 (r44:bZES x5 x23 x8 x2)
 (r45:bZDu x5 x23 x8 x2)
 (r46:bZBn x4 x29 x20 x3 x8 x2)
 (r47:bZB3 x4 x29 x20 x3 x8 x2)
 (r48:bZB9 x7 x29 x20 x34 x8 x2)
 (r49:bZFU x7 x29 x20 x34 x8 x2)
 (r50:bZBs x6 x5)
 (r51:bZA2 x5 x6)
 (r52:bZAE x4 x7 x6)
 (r53:bZAE x6 x4 x7)
 (r54:(0≤(-1)*x8∨(0≤-2+x8∨(0≤-1+(-1)*x22+4*x17∨(0≤-1+x22+(-4)*x17∨(0≤x22+(-2)*x25∨0≤1+(-1)*x25))))))
 (r55:bZA2 x21 x35)
 (r56:bZBf x20 x21)
 (r57:bZAt x20 x21)
 (r58:bZBf x33 x0)
 (r59:bZAt x33 x0)
 (r60:bZHQ x24 x30 x29)
 (r61:bZHI x30 x24 x29)
 (r62:bZBf x34 x35)
 (r63:bZAt x34 x35)
 (r64:bZIS x23 x30 x8 x9 x29 x18)
 (r65:0≤2*x23+(-1)*x30+x8+x9+x32)
 (r66:0≤3*x23+(-2)*x8+8*x18+2*x32)
 (r67:0≤3*x23+(-1)*x24+(-2)*x8+(-1)*x9+6*x18+x32)
 (r68:0≤4*x23+(-1)*x24+x8+2*x18+2*x32)
 (r69:bZJz x2 x3 x19)
 (r70:bZGf x5 x12)
 (r71:0≤(-2)*x3+(-8)*x13+x32)
 (r72:bZHW x20 x34 x14)
 (r73:0≤-1+(-2)*x23+x30+(-1)*x9+(-2)*x18+(-1)*x32)
 (r74:bZV x18)
 (r75:bZC2 x25 x11)
 (r76:bZDg x11)
 (r77:bZBK x12)
 (r78:bZa x15)
 (r79:bZa x13)
 (r80:bZa x14)
 (r81:(0≤7+(-1)*x27+2*x15∨0≤-8+x27+(-2)*x15))
 (r82:bZa x29)
 (r83:bZa x18)
 (r84:bZa x17)
 (r85:bZGj x5)
 (r86:bZMs x10)
 (r87:bZDA x19)
 (r88:bZL4 x25)
 (r89:bZAN x14)
 (r90:bZBK x13)
 (r91:bZV x17)
 (r92:(0≤1+(-1)*x22+4*x17∨0≤-2+x22+(-4)*x17))
 (r93:bZMt x31)
 (r94:bZJo x11)
 (r95:bZPE x2)
 (r96:bZGD x12)
 (r97:bZQA x24)
 (r98:(0≤-62+(-1)*x3∨0≤61+x3))
 (r99:bZFQ x19)
 (r100:bZDA x13)
 (r101:bZL0 x11)
 (r102:bZLO x1)
 (r103:bZLO x7)
 (r104:bZGs x20)
 (r105:(0≤6+(-1)*x2+x3+8*x13∨0≤-7+x2+(-1)*x3+(-8)*x13))
 (r106:bZGd x19)
 (r107:(0≤-75+(-1)*x3∨0≤74+x3))
 (r108:(0≤109+(-1)*x26∨0≤-110+x26))
 (r109:(0≤-36+(-1)*x10∨0≤35+x10))
 (r110:bZG7 x21)
 (r111:bZBK x14)
 (r112:bZGj x12)
 (r113:(0≤-24+(-1)*x2∨0≤23+x2))
 (r114:bZCi x8)
 (r115:bZa x9)
 (r116:bZQM x5)
 (r117:(0≤95+(-1)*x23∨0≤-96+x23))
 (r118:bZFf x13)
 (r119:(0≤-2+x10+x11+(-1)*x18∨0≤1+(-1)*x10+(-1)*x11+x18))
 (r120:bZDg x19)
 (r121:bZAN x13)
 (r122:bZFb x19)
 (r123:bZGd x12)
 (r124:bZEq x13)
 (r125:bZO4 x11)
 (r126:bZGs x19)
 (r127:bZCi x14)
 (r128:bZKW x12)
 (r129:bZFb x13)
 (r130:bZIt x19)
 (r131:bZDg x14)
 (r132:bZLH x19)
 (r133:bZGd x13)
 (r134:(0≤150+(-1)*x5∨0≤-151+x5))
 (r135:(0≤14+(-1)*x27+2*x15∨0≤-15+x27+(-2)*x15))
 (r136:(0≤-77+(-1)*x10∨0≤76+x10))
 (r137:bZJo x19)
 (r138:bZGD x13)
 (r139:(0≤81+(-1)*x11∨0≤-82+x11))
 (r140:bZO9 x20)
 (r141:bZKU x15)
 (r142:(0≤-41+(-1)*x2∨0≤40+x2))
 (r143:bZDA x14)
 (r144:bZMz x2 x3 x13)
 (r145:bZO4 x12)
 (r146:(0≤97+(-1)*x1∨0≤-98+x1))
 (r147:(0≤2+(-1)*x2+x3+8*x13∨0≤-3+x2+(-1)*x3+(-8)*x13))
 (r148:bZOo x2 x3 x13)
 (r149:(0≤-1+(-1)*x3+(-2)*x13+x19+(-1)*x23∨0≤x3+2*x13+(-1)*x19+x23))
 (r150:(0≤194+(-1)*x23∨0≤-195+x23))
 (r151:(0≤-195+(-1)*x3∨0≤194+x3))
 (r152:(0≤96+(-1)*x7∨0≤-97+x7))
 (r153:bZQJ x21)
 (r154:bZGs x13)
 (r155:(0≤-198+(-1)*x3∨0≤197+x3))
 (r156:(0≤-50+(-1)*x2∨0≤49+x2))
 (r157:(0≤99+(-1)*x31∨0≤-100+x31))
 (r158:bZO5 x21)
 (r159:bZFM x17)
 (r160:bZFr x14)
 (r161:bZH6 x13)
 (r162:(0≤229+(-1)*x23∨0≤-230+x23))
 (r163:bZEq x14)
 (r164:(0≤-1+x2+x8+x12+2*x14+x19+(-1)*x20+(-1)*x29∨0≤(-1)*x2+(-1)*x8+(-1)*x12+(-2)*x14+(-1)*x19+x20+x29))
 (r165:bZAN x17)
 (r166:bZKQ x12)
 (r167:bZO6 x11)
 (r168:bZFQ x13)
 (r169:(0≤93+(-1)*x11∨0≤-94+x11))
 (r170:(0≤45+(-1)*x12∨0≤-46+x12))
 (r171:bZHX x15)
 (r172:bZL0 x19)
 (r173:bZKN x19)
 (r174:bZIt x13)
 (r175:bZFf x14)
 (r176:bZKT x13)
 (r177:(0≤75+(-1)*x12∨0≤-76+x12))
 (r178:(0≤-146+(-1)*x10∨0≤145+x10))
 (r179:(0≤73+(-1)*x20∨0≤-74+x20))
 (r180:bZFp x14)
 (r181:(0≤81+(-1)*x12∨0≤-82+x12))
 (r182:(0≤161+(-1)*x7∨0≤-162+x7))
 (r183:(0≤60+(-1)*x19∨0≤-61+x19))
 (r184:(0≤5+(-1)*x2+x3+8*x13∨0≤-6+x2+(-1)*x3+(-8)*x13))
 (r185:(0≤166+(-1)*x11∨0≤-167+x11))
 (r186:(0≤-1+(-1)*x13+(-5)*x14+x20∨0≤x13+5*x14+(-1)*x20))
 (r187:bZGj x13)
 (r188:bZIU x22 x17)
 (r189:bZP6 x12)
 (r190:bZa x16)
 (r191:(0≤47+(-1)*x19∨0≤-48+x19))
 (r192:bZOy x12)
 (r193:(0≤77+(-1)*x12∨0≤-78+x12))
 (r194:(0≤158+(-1)*x11∨0≤-159+x11))
 (r195:bZFb x14)
 (r196:bZP5 x19)
 (r197:bZKW x13)
 (r198:(0≤-178+(-1)*x10∨0≤177+x10))
 (r199:(0≤91+(-1)*x20∨0≤-92+x20))
 (r200:bZFQ x14)
 (r201:(0≤71+(-1)*x19∨0≤-72+x19))
 (r202:(0≤-36+x13∨0≤35+(-1)*x13))
 (r203:(0≤-499+(-1)*x32∨0≤498+x32))
 (r204:(0≤388+(-1)*x5∨0≤-389+x5))
 (r205:(0≤99+(-1)*x21∨0≤-100+x21))
 (r206:(0≤-88+(-1)*x14+x20∨0≤87+x14+(-1)*x20))
 (r207:(0≤592+(-1)*x24∨0≤-593+x24))
 (r208:(0≤204+(-1)*x31∨0≤-205+x31))
 (r209:(0≤-192+(-1)*x0+(-1)*x14+x31∨0≤191+x0+x14+(-1)*x31))
 (r210:(0≤-402+(-1)*x3∨0≤401+x3))
 (r211:(0≤300+(-1)*x30∨0≤-301+x30))
 (r212:(0≤204+(-1)*x1∨0≤-205+x1))
 (r213:(0≤-193+x1+(-1)*x14+x20+(-1)*x21∨0≤192+(-1)*x1+x14+(-1)*x20+x21))
 (r214:(0≤603+(-1)*x26∨0≤-604+x26))
 (r215:(0≤-102+(-1)*x2∨0≤101+x2))
 (r216:(0≤-26+(-1)*x2+(-1)*x19+x23+(-1)*x25+x27∨0≤25+x2+x19+(-1)*x23+x25+(-1)*x27))
 (r217:(0≤-13+x11+x13+(-3)*x19+x23+(-1)*x25+x27∨0≤12+(-1)*x11+(-1)*x13+3*x19+(-1)*x23+x25+(-1)*x27))
 (r218:(0≤1+2*x13+(-1)*x19∨0≤-2+(-2)*x13+x19))
 : False := by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33 x34 x35)
  (b 109 (efAv (l (q (a (a jVJZ jV9) jVAA))) (l (q (a (a jVA jVv) jVAG))) (l (q (a jVGe jVAD))) (l (q (a jV9 jVAH))) (l (q (a (a jVV jVB8) jVt))) (l (o jVCv (q (a (a jVs jVCG) jV1)))) jVCR (l (q (a jVhq (v 8)))) (l (o jVDN (q (a (a jVY0 jVJ) jVA)))) (l (q (a jVEw jVAe))) jVC4 (l (q (a (a (a jVHQ jV1) jVG) (v 8)))) (l (o jVC5 (q (a (a (a jVHL jVt) jVJ) jVA)))) (l (q (a jVHQ jVAn))) (l (q (a jVz jVAj))) (l (q (a jVO jVCa))) (l (q (a jVM3 jVCm))) (l (q (a (v 8) jVAq))) (l (q (a jVEe jVA0))) (l (q (a jVEQ jVGH))) (l (q (a (v 5) jVEq))) (l (q (a (a (a (k 7) jVH) (v 3)) jVEk))) (l (q (a (a jVS jVAR) jVKz))) (l (o jVCX (o (q (a jVJZ jV9)) (q (a (a jVCp jVv) jVAG))))) jVBJ jVCH (l (q (a (a (a (v 8) jVO) jVCI) jV4))) (l (q (a (a (a jVA jVb) jVBu) jV0))) (l (q (a (a jVt jVw) jVA7))) (l (q (a (a jV1 jVd) jVBO))) (l (q (a jV9 jVCL))) jVM4 (l (q (a jVp jVV))) jVOf jVD7 jVZu (l jVqw) (l (q (a jVHJ jVA6))) (l (q (a jVGT jVBX))) (l (o jVqx (q (a (a (a jVt jV9) jVA) jV8)))) (l (o jVqx (q (a (a (a jV1 jVv) (v 8)) jV7)))) (l (q (a (a jVqy jVM) (v 1)))) (l (q (a (v 3) jVU))) (l (q (a (a jVqy jVc) (v 1)))) (l (q (a (a (a jVA8 jVR) jVAE) jVBB))) (l (q (a (a (a jVAv jVU) jVAJ) jVBi))) (l (q (a (a (a (a jVZG jVA7) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a jVY jVd) jVBO) (v 3)) jVA) jV8))) (l (q (a (a (a (a (a (v 7) jVw) jVl) jVAR) (v 8)) (v 2)))) (l (q (a (a (a (a (a jVF jVd) jVS) jVAC) jVA) jVH))) jVDI jVDl jVDe jVCu (l (o (q jVA) (o (q jVIn) (o (q (a jVDx jVCm)) (o (q (a jVGV jVCa)) (o (q (a jVO jVB8)) (q jVQg))))))) (l (o jVDB jVFD)) (l (q (a jVS jVx))) (l (q (a jVl jVW))) jVZH jVTP (l (q (a (a jVp jVBf) jVw))) (l (o jVEz (q (a (a jVf jVCE) jVd)))) jVTQ (l jVhr) (l (q (a (a (a (a (a (m 15 jVU) (m (-20) jVa)) jVAE) jVDt) jVBu) jVA0))) (l (q (a (a (a (a jVBD jVy) (v 8)) (v 9)) jV3))) (l (q (a (a (a jVIo jVAJ) jVH5) jVDg))) (l (q (a (a (a (a (a jVIo jVp) jVAJ) jVC) (m 6 jVZ)) jV3))) (l (q (a (a (a (a jVGI jVp) (v 8)) jVA0) jVDg))) (l (q (a jVE5 jVGj))) (l (q (a jVE jVDu))) (l (q (a (a jVAV jVIm) jV3))) (l (q (a (a jVl jVAC) jVIp))) (l (q (a (a (a (a (a jV2 jVA2) jVa) jVC) jVAq) jV5))) jVHp (l (o (q (a jVG6 jVAH)) (q (a jVv jVAD)))) (l (o (q jVZa) (q jVZb))) jVKx jVEf jVCn jVEh (l (o (q (a jVZv jVAX)) (q (a (a jVBc jVX) jVAe)))) (l (o jVDX jVM6)) jVJJ jVJ5 (l (o (q (a jVEV jVE)) (q (a jVFS (v 5))))) (l jVTh) (l (o (q (a (k 5) jVi)) (q (a jVBm jVh)))) (l (o (q (a (k 31) jV9)) (q (a jVLz jVv)))) jVGb (l jVQe) jVHz (l (o (q (a jVH6 jVCm)) (q (a jVJ6 jVCa)))) (l (o (q (a (k 33) jV1)) (q (a jVOg jVt)))) (l (o (q (a (k 29) jVJ)) (q (a jVIe jVG)))) (l jVqz) (l jVqp) (l (o (q (a (k 86) jVp)) (q (a (k (-87)) jVf)))) (l (o (q (a (k (-62)) jVP)) (q (a (k 61) (v 3))))) (l jVZw) (l jVZn) (l (o (q (a (k 35) jVJ)) (q (a jVKy jVG)))) (l (o (q (a (k 34) jVe)) (q (a jVJW (v 1))))) (l jVqm) (l jVq0) (l (o (q (a (a (a (k 6) jVH) (v 3)) jVEk)) (q (a (a (a jVCN (v 2)) jVP) jVIm)))) (l jVq1) (l (o (q (a (k (-75)) jVP)) (q (a (k 74) (v 3))))) (l (o (q (a (k 109) jVs)) (q (a (k (-110)) jVV))))) (b 164 (b 136 (b 122 (b 115 (b 112 (b 110 (l (o (q (a jVKy jVD)) (q (a (k 35) jVB)))) (b 111 (l (o (q (a jVEF jVx)) (q (a jVE8 jVW)))) jVM7)) (b 113 (l (o (q (a jVEV jVN)) (q (a jVFS jVI)))) (b 114 (l (o (q (a jVGY jVH)) (q (a (k 23) (v 2))))) (l jVTX)))) (b 118 (b 116 jVGX (b 117 (l (o (q (a (k 92) jVE)) (q (a (k (-93)) (v 5))))) (l (o (q (a (k 95) jVR)) (q (a (k (-96)) jVU)))))) (b 120 (b 119 (l jVq2) (l (o (q (a (a jVJ1 jVG) jVn)) (q (a (a jVGa jVJ) jVZ))))) (b 121 (l jVq3) jVG5)))) (b 129 (b 125 (b 123 jVhs (b 124 (l jVZr) (l jVhn))) (b 127 (b 126 (l (o (q (a (k 46) jVJ)) (q (a (k (-47)) jVG)))) (l jVq4)) (b 128 jVOh (l (o (q (a (k 32) jVN)) (q (a jVH3 jVI))))))) (b 132 (b 130 (l (o (q (a jVD3 jVk)) (q (a jVD4 jVL)))) (b 131 (l (o (q (a (k 23) jVi)) (q (a jVGY jVh)))) (l jVq5))) (b 134 (b 133 (l (o (q (a (k 28) jVi)) (q (a jVLg jVh)))) (l jVq6)) (b 135 (l (o (q (a (k 150) jVE)) (q (a (k (-151)) (v 5))))) (l (o (q (a (a jVC3 jVm) jVAX)) (q (a (a jVD2 jVX) jVAe))))))))) (b 150 (b 143 (b 139 (b 137 (l (o (q (a (k (-77)) jVD)) (q (a (k 76) jVB)))) (b 138 (l (o (q (a (k 29) jVi)) (q (a jVIe jVh)))) jVht)) (b 141 (b 140 (l jVqv) (l (o (q (a (k 40) jVl)) (q (a jVOc jVS))))) (b 142 (l (o (q (a jVBm jVo)) (q (a (k 5) jVM)))) (l (o (q (a jVOc jVH)) (q (a (k 40) (v 2)))))))) (b 146 (b 144 jVOi (b 145 (l (o (q (a (a jVTa (v 3)) jVEk)) (q (a (a jVTb jVP) jVIm)))) (l (o (q (a (k 46) jVN)) (q (a (k (-47)) jVI)))))) (b 148 (b 147 (l (o (q (a (k 97) jVe)) (q (a (k (-98)) (v 1))))) (l (o (q (a (a jVTc (v 3)) jVEk)) (q (a (a jVTd jVP) jVIm))))) (b 149 (l (o (q (a jVTe jVEk)) (q (a jVTf jVIm)))) (l (o (q (a (a (a jVHV jVAf) jVh) jVR)) (q (a (a (a (v 3) jVAT) jVi) jVU)))))))) (b 157 (b 153 (b 151 (l (o (q (a (k 194) jVR)) (q (a (k (-195)) jVU)))) (b 152 (l (o (q (a (k (-195)) jVP)) (q (a (k 194) (v 3))))) (l (o (q (a (k 96) jVF)) (q (a (k (-97)) (v 7))))))) (b 155 (b 154 (l (o (q (a (k 48) jVx)) (q (a (k (-49)) jVW)))) (l jVq7)) (b 156 (l (o (q (a (k (-198)) jVP)) (q (a (k 197) (v 3))))) (l (o (q (a jVM2 jVH)) (q (a (k 49) (v 2)))))))) (b 160 (b 158 (l (o (q (a (k 99) jV1)) (q (a (k (-100)) jVt)))) (b 159 (l (o (q (a (k 49) jVx)) (q (a jVM2 jVW)))) jVhu)) (b 162 (b 161 (l jVq8) (l (o (q (a (k 20) jVk)) (q (a jVG2 jVL))))) (b 163 (l jVqs) (l jVq9))))))) (b 191 (b 177 (b 170 (b 167 (b 165 (l (o (q (a (a (a (a (a (a jVHN (v 8)) jVI) jVAg) jVh) jVl) jVw)) (q (a (a (a (a (a (a jVH jVA) jVN) jVAi) jVi) jVS) jVd)))) (b 166 jVKw (l (o (q (a (k 30) jVN)) (q (a jVJ7 jVI)))))) (b 168 (l (o (q (a (k 64) jVJ)) (q (a (k (-65)) jVG)))) (b 169 (l jVrA) (l (o (q (a (k 93) jVJ)) (q (a (k (-94)) jVG))))))) (b 173 (b 171 (l (o (q (a (k 45) jVN)) (q (a (k (-46)) jVI)))) (b 172 (l jVrB) (l (o (q (a (k 35) jVi)) (q (a jVKy jVh)))))) (b 175 (b 174 (l jVrC) (l jVrD)) (b 176 (l (o (q (a (k 8) jVq)) (q (a jVCS jVK)))) (l (o (q (a (k 26) jVk)) (q (a jVHP jVL)))))))) (b 184 (b 180 (b 178 (l (o (q (a (k 75) jVN)) (q (a (k (-76)) jVI)))) (b 179 (l (o (q (a (k (-146)) jVD)) (q (a (k 145) jVB)))) (l (o (q (a (k 73) jVl)) (q (a (k (-74)) jVS)))))) (b 182 (b 181 (l (o (q (a (k 9) jVq)) (q (a jVDK jVK)))) (l (o (q (a (k 81) jVN)) (q (a (k (-82)) jVI))))) (b 183 (l (o (q (a (k 161) jVF)) (q (a (k (-162)) (v 7))))) (l (o (q (a (k 60) jVi)) (q (a (k (-61)) jVh))))))) (b 187 (b 185 (l (o (q (a (a (a (k 5) jVH) (v 3)) jVEk)) (q (a (a (a jVBm (v 2)) jVP) jVIm)))) (b 186 (l (o (q (a (k 166) jVJ)) (q (a (k (-167)) jVG)))) (l (o (q (a (a jVFo (m (-5) jVK)) jVS)) (q (a (a jVL (m 5 jVK)) jVl)))))) (b 189 (b 188 (l jVrE) (l (o (q (a jVMv jVCm)) (q (a jVKn jVCa))))) (b 190 (l (o (q (a (k 62) jVN)) (q (a (k (-63)) jVI)))) jVEI))))) (b 205 (b 198 (b 194 (b 192 (l (o (q (a (k 47) jVi)) (q (a (k (-48)) jVh)))) (b 193 (l (o (q (a (k 69) jVN)) (q (a (k (-70)) jVI)))) (l (o (q (a (k 77) jVN)) (q (a (k (-78)) jVI)))))) (b 196 (b 195 (l (o (q (a (k 158) jVJ)) (q (a (k (-159)) jVG)))) (l (o (q (a jVD3 jVq)) (q (a jVD4 jVK))))) (b 197 (l (o (q (a (k 65) jVi)) (q (a (k (-66)) jVh)))) (l (o (q (a (k 32) jVk)) (q (a jVH3 jVL))))))) (b 201 (b 199 (l (o (q (a (k (-178)) jVD)) (q (a (k 177) jVB)))) (b 200 (l (o (q (a (k 91) jVl)) (q (a (k (-92)) jVS)))) jVhv)) (b 203 (b 202 (l (o (q (a (k 71) jVi)) (q (a (k (-72)) jVh)))) (l (o (q (a jVKy jVL)) (q (a (k 35) jVk))))) (b 204 (l (o (q (a (k (-499)) jV5)) (q (a (k 498) jV3)))) (l (o (q (a (k 388) jVE)) (q (a (k (-389)) (v 5))))))))) (b 212 (b 208 (b 206 (l (o (q (a (k 99) jVx)) (q (a (k (-100)) jVW)))) (b 207 (l (o (q (a (a (k (-88)) jVq) jVS)) (q (a (a (k 87) jVK) jVl)))) (l (o (q (a (k 592) jVp)) (q (a (k (-593)) jVf)))))) (b 210 (b 209 (l (o (q (a (k 204) jV1)) (q (a (k (-205)) jVt)))) (l (o (q (a (a (a (k (-192)) jVj) jVq) jVt)) (q (a (a (a (k 191) (v 0)) jVK) jV1))))) (b 211 (l (o (q (a (k (-402)) jVP)) (q (a (k 401) (v 3))))) (l (o (q (a (k 300) jVy)) (q (a (k (-301)) jVa))))))) (b 215 (b 213 (l (o (q (a (k 204) jVe)) (q (a (k (-205)) (v 1))))) (b 214 (l (o (q (a (a (a (a (k (-193)) (v 1)) jVq) jVS) jVx)) (q (a (a (a (a (k 192) jVe) jVK) jVl) jVW)))) (l (o (q (a (k 603) jVs)) (q (a (k (-604)) jVV)))))) (b 217 (b 216 (l (o (q (a (k (-102)) jVH)) (q (a (k 101) (v 2))))) (l (o (q (a (a (a (a (a jVHu jVH) jVi) jVU) jV9) jVX)) (q (a (a (a (a (a (k 25) (v 2)) jVh) jVR) jVv) jVm))))) (b 218 (l (o (q (a (a (a (a (a (a jVE7 jVG) jVL) jVK0) jVU) jV9) jVX)) (q (a (a (a (a (a (a jVEU jVJ) jVk) jVJ8) jVR) jVv) jVm)))) (l (o (q (a (a (k 1) jVAT) jVi)) (q (a (a jVAc jVAf) jVh))))))))))))
  (d 61 (jU 6427275 0x7937c1e80a55abda425d0a0163) (d 5 (jU 5315213 0x37b860fb2d1f5e7a442808025d5) (d 39 (uEM 0x23dc0584ec7a272f913454609820097c73) (d 23 (jU 7475855 0x12a5c41089a0275eafe8945248891847517) (d 53 (d 51 (uaA 0x62d102d0ca00b48af5b2a5915a31161664249fb1b3) (d 50 (uE0 0x47b80b09d8f44f61aa9913454619820097c73) (d 52 (uC8 0x2fd08f78586ba628b84e22622a6027ccb86612c2110394140f0bf217) (d 74 (uA 0xb14552) (d 54 (uI 0x80474a76) (d 54 (d 75 (d 76 (uUq 0x814bf40ee557ca10818f5) (d 77 (uPq 0x1e2117a9c0ee5379252840b9f5) (d 40 (uYN 0xbe04c4478c40019e5) (d 78 (d 79 (d 80 (d 55 (jU 4264602 0xb1ec6ee1f9c3f52bd9d640f58956cb30480207e153) (jU 7410331 0x5fb80f622e0b987e722eeb21e0bd9d640fc05b9d66111e153)) (jU 9474586 0x8fc4fd0bd19a311c21308d08d308c01572111c04c00f04504611c0ac02db317)) (d 80 (d 55 (uCj 0x3f03ca008b39ab1a28d6396980f43e808002fc5) (uQm 0x47c0fc712006808c3326232903e04698b268c39750040005f85)) (d 81 (bKC 0xa4532a1dc2e42614fd3ca5478105d2a4dc3c384035807830a109c2e1528e75546e56261277e9e2cb462e144bb2d3209f1e48b901190988a42e34d9927006c9f8b95cb0592d970bec80c5fd26fc7912750b0495c72db34708101e858130dfd50bd3732ba5f42663c142a4915428932324408424cbca84297b1990ca66339a0d232d46b40f855e59fe30aa1842c314c9840019447cde284c6bb61b573e2ef94a4e205cb4b8b3648f1001a2d1e13304e014a4edc6f381c4787eabe67e529352b1163289062000aa3f9dca1323ee432e68035278ac466623529277205917743a9d8644f8654b7e8bd7b0c472248e360104e3d3b12023600020c370e143443e051ff3ac99f4388ae492badc1841c4450597f9cc33d1e32c845adc193fc707fb55e267e3268d023fe0892d1a5481e343c2020194260892e60ce943a3de0019448118401dc0f3be0179111098cd0481209490c81839d0185551e0505248896868a9b0c8880820aa4b4902837c7408705c1f11122ec0c24c281801d328bf5f9625949691778e5ae089740ca27e67142735c8c2098ff1a2cb2346140b0fe794671f0090519411d010c1b66645c3633cf8261fd79f4858b27922bc79753f095021c01316ccce542e31d41fc3f1f952c593c915e3cbb73244087003d6e54282fcabcb9639d998f911e1e40074f5330b83a5baf17d010093128eb2c8840815ec061313047fa7f6d3d4454c84e00812869280d448044e140080505084e041ddc143b29d8cc8fe89f8ff14527842e396d984001823adc50889f2af0206fe7d6c8e08817f0100042d6e0e92e2878dcfcbd47ea5656473054517595a59089d43ca66146aaa0848a6160640961f91fc28c3bf6f0847e2f1e0c28b8420a821442f6e0e335201600e937ebe7c4a951e04174a9370f0e100d6022c2fc2e1490e45683f17f4a52e3405c32082e520b8175c7975a106a90e00627b672a1a0fe3503ecb7f8c2a8610a592d178961000645e476f14271dde2617d5ed23c696250a0adc171bef95504060bc888904234158d80e19c485025b) (bKC 0xa4532a9dc2e42c9dfc5fafa7518bc64ccc50cd41ec45e6061f614a91282f056b362e1ba9e74485020b)))) (d 8 J3 (d 83 Jv (uUk 0x171d49535188b195958800756afc245))))))) (d 82 Ju (d 83 Jv (d 78 (d 77 (d 80 (d 55 (uMQ 0x60f8ff768983c8e3ccc7c49356ac8b327e464a2953e17) (uVt 0x4fde1ef6493521c23b27111d256226688e23088845f217)) (uAu 0x6086fae7458130741126f02d50d04082925a0dfd0d3)) (d 115 (d 80 (d 55 (jU 7510810 0xaf93ad89f7710a1412662d95ba0884822935b4b6764c60c2d0a0d46a61098ee65) (jU 7478039 0x1a8befa73b0d52051d12292d1111410021592902150811c47725)) (d 90 (bKC 0xf0373c9587e2e3b0bfa311e020fe3d0c0032ce339200a136261480eae1af130beaf691e34b1286a9c20b8df0013108112605afe82190a84161104844521148a60caeef978537f4636160448d27508b00048a2c4a338660c136301780e0b) (d 55 (uOP 0x1ff1a5a48b98aa18899a111214d0b130b5211045716725) (d 89 (jU 8493717 0x16397c47eb4e9404628fc465207c08d9c2e38b0ea84842bb33a5) (d 100 (bKC 0x3d1bcbeae7e3c2a3c647160448d27508b00048a2c075338660c1352e1980ef65f3f7e8fbffb3bdbce6ca0972ed2135512512cb94d30103e47760b868d394180c62b7e67c1fb76fff3219b62d852617a17a617803af522d80d8420ba0bc2d9007b662e12124362480e4e5cf05d7e5e3f992de31926079100522aa5c61333e25af3fd612623b12681e279150235a3a27a1e2c811721302279b11452a2a427917f12b1e2432fc0bf09b9fdfa4f40264a21139084d418508085850df53e1731e7e0f7f42c9f8e3b0b8494c74cf5445c048432421885c640ce8e60e236341d80e0f) (d 111 (uNV 0x2539efab9a7e1e1a774d2027b1a581809ec8c40ef813da762ec9da04bc772eea304c8262bc3338c5) (d 118 (bKC 0xe07e296795e41f8b7e5f1886785b02a05e42f817801eca22d806c0820b905d0b6200798ce50909b1b12c077c3e91b3f55f37e1c02e112d888912040564796c428c1848c482e01ca0fc523e4fb3dfe788e8a3b0b0108f4c11600032945b4ce0e6160ae3f46393cc4e41f8e81e4035881e0a1261c1100e3ecf7f9c2a3c647160448d27508b00048a2c075338660c1352e1980e0d) (d 127 (uNV 0x4f7d1cd3e92bfe1a774d2027b1a581809ec8c40ef813da762ec9da04bc772eea304c8262bc3338c5) (d 128 (bKC 0x814120c3faeb3d0623d1a043fe08920108040e543c1020a497852433a1a60e336341e00f3e17bccc4ffd27404d22688993884e86288102f1437a9e1736e3f07e6febe164fc710fc2e12531d33d511701210c908621760ce8e60e236341f00ff37ece148f188e2c0891a4ea116000914580ea338660c1362e1900e07) (d 131 (jU 9605917 0x7fef8cf693a84c23e021ff9021915cfa090a09183eaaa469a00420452520f083908cc017) (bKC 0x8442a190ea43d7310a43dfdbcd79f1faa9c4888e40230bd9b564c466647800780b36a4b870233009880f6071744a29168c142351cadfb7593ca6a3107f2a1080009e1fc230409b1109c078f48291f879bfd64f288c265344a8c69118d2924431c6081362a1680ee6452495521f9dfa1f1dfebe142e3810e04d933c41232c389b26e1b2c8890228d2300817e141866c704701ff4f2736a72488f80905c9a4e26b0b848f06c04024aa56e78e08cc05c1864c683f01e6936a0fd07c1f17214650c207f9520820002ed043060a3920b0079c1c057bcf64f5351883faa1080019e118184d8884c03cea793e121484110025ffa050a8946a40fbbb40e79ffd74fa0c5823a2d134cae4e9a69334ab1e985cfbbf3b9a01ceed3b99ad8d958988e62e1eb6364e2e104f8310d89066039793cbfa1e24e2c23cc844084260104b84f846f7d07f63e0f8b90a3286103fcd904100017682183051c905803fe5f9ff79d13b2c462e1448ec1e48b9011d508a42e1e0664f07838c98b0740390046a88810c2005b822f3c034dc204a2121ae82057a93e87c1fa473218a43c4906889f82851c704603b7e59607812b9e94f11113c10ccae296388a001a580a2a8604023380e98390d8c08203c9a5534fe072140bff8562e4620fc458caa2cc84010578ce50609b160c4073f3482ff9e11d14461602131d36481160008616d19c50611b170cc07993551040bf8fefe1673ade1e671fac5627951e2412b1592c6e6cf0d167cd014be3a1d217cac4f33a28e4c20a6c6c5401c7ddf09cf5e1f35e1a445ea281b181b42c0204b12d071a4d2141428c5c3901e69e0b47f92714e4088a226e08136160e00ebf967e1c13f6f9b4e2762338a498889c38c94828a909c9810ff26104362a1e00f28954b25ce0e57ff4c348424324c10400205460a06146261300f3099358064644e4745474266049df392e92799036e102771190b90212206e1981703093960b007c04e48dffdf70711dc5c51bc0c8d2c6d2d9c8c7c0c0c8dbccc67350d9d7804e885893029cf95170883fc7c9c3c28ec8f930b23270b072b0367630b1828d1ca06403c0074c2c49814e79c50ffdf4311d3410ff0921b834807a3c20864c2fc1e8668e07866e3b1b1749ef9f0871c7690264b1304623a1f041130f09c0746d016fe941a344f44920c4800952ab4481140fe9515d0a50519b170dc0713040fadea4fc4050a9087ee0c283281012960505123130b8072c1fede2c11a4c3a5101da3c1080420802312310c306123150c4078009cc4089302d7ff147f0e19ed11e34b128504b70509b0e080075c12a8101dbf5b0013708112605afe3c5fc38523c636160448d27508b00048a2c4a338660c136301880e5f))))))))))) (d 40 (jU 8559386 0x4793f41fed7e62970e99061dd64729907915c740ae7a85020a50944a710f8ee41353) (d 80 (d 55 (uHf 0x130f7739e39e40bc5d02102141353216b0c782a7) (jU 7410330 0x17e8981e3c5c1730fce45dd049c1782208a02709a2c5e307e153)) (d 90 (d 87 (uDO 0x56ff6bfa8912056825395a201925a04999c0b3) Jx) (d 55 (jU 6396433 0xff14a9459064a5f3f0a282a910095db395) (d 89 (uEP 0x1639f17d5da50a048a5149c299d83120d4102bb3385) (d 100 (d 99 (uDO 0x14ffc9f7dfe8912056825395a201925a04999c0b3) Jz) (d 111 (uEP 0x13beae7ebda50a048a5149c299d83120d4102bb3385) (d 118 (d 124 (jU 6396690 0x3e47a77e5f44915a08a72b440324b419319c0b3) (d 126 (uVa 0xf93e47a77e5f448b02b4114e5688064969b19c0b3) J4)) (d 127 (jU 6398740 0xbf07c8a4f64a0a02224a144e0ac60612065020a6c05) (d 165 (d 130 (uVa 0xe57cbf54fa244815a08a72b440324b409319c0b3) (d 131 (bKC 0x298a8a81fc9dfddb0427c2740b8d0098ba8843e0b99f1cb1d04512046d01390b838c98c88003c254d820449816bfd3aa1f93df3f949da50a048a5149c28cec18906a080aec670a16c4f0953608112605afe51fbe07f4f78f4384724310514314c18e08d0426060a1462e1880e3c09e1e7e17eec44f204e9940989d44884f4995284885d04e81bb065086104262e2100e0b) (d 138 (bKC 0x42a19128009cc4089302d7ffb3e6f9fea9f448b02b4114e5688064969b19c0b30a61f5bf37cff54fa248ad041fb168cd914a20835064c670a1544e07) (d 140 (uZC 0x162fadea4fc858a24d10fdc185065042b605) (d 143 J6 (d 154 (bKC 0xa8ac208c420808898191fbee77fd62e513b2cb0d8b85123b07922e4047542098b8d0484e4f0786ee3d4a65f05cbcba796525a42cfe87e0653658ce0e611bdf24f82f172396525a42c7f44ba0653658670730511b910a8075b551441017f7ebfeedfff44ccfddcd235c7739d1a5445db38c2d510f9fd02f2769e66908cb10a475c0f5f3eb94b939c7e62712795943d03c30007945e26273c207820498d07003d20be9fa3c7d3fe5d07e2e8447fc88706cc90b2e3d3882230048a4040507ec4f1180c1c66c704901dfa580fa508f002781f9d65484a103f0582096976118c2138805c1444e703b01ead584118841011130323f39cf7dbf54fa244815a08a72b440324b409319c0b30aa1f565948601dbf5e3eb7bdf11c5282c8c503cce2a25c490025d0135241581705113190dc07222ceff78ff79593558be04c1fa40f0e40a481f850b42b0c1e1846e1b) (d 160 (uSp 0xbf4fcdca4ed285024528a4e146760c48350405763385) (d 173 (uVa 0x38cf7ecf54fa244815a08a72b440324b409319c0b3) (d 161 (uM9 0x40b88b101113) (d 163 (uSp 0xbe4fdbca4ed285024528a4e146760c48350405763385) (d 164 (bKC 0x572bd60b1590f9c3fe6f9e13b4c170420421d501ed30ca201f27866c13e01c64e583701ecc2eb434ae9fd0e8d7170594954e242ed1494c059405b4e42193bc338a0c2372c1b00e3e57bed68c20fe442d129312c84a1260828a883f0585886602e0a227341d00f6ab65bae12a7e765e1f89e1ff9e23e188d9699617613e38658e79eb9e20e3361706193190f407ba0fcad3c5c1652553890bb452530165016d390864ef0ce28308dcb06a038fabdfd79fd1843f910b44a4c4b212849820a2a22658588cc0b828898d07403dcae9f2b9f6b9846b8405c545854850b8ae40c0a892ec443302e0a127321b00e3e8e9efe1d4f0590f9682e5d353550b961096962638391982e0a126321c80e5981f25bfdaf38463e2905cbd2f8bd0f11a47c2b1222749e1f47c2730cd301e0e227342300e3e0b479fd79ff18d472210f4b64158a001448228c63384560a136341b80e9c178ff95c7f984647080b8889c102c542470261084508c1f416c3302e10127362080fc3f9fcff5d3fd34466e2482e5a96c5a88c95489b8762489aa6b1ba4613946682e0e326362400e8003a84408716e074ae5348aa020449ee163f9241847e840a0a08782061471a0f80f787f17c7ed7264232388901730a618c2f24529091c3188909652cc47040ec239219a02e10427362700ff2f8ad7dae61197080b8944c250b15097098424523170382c1643302e0c127362000ebe1f138fb5a3083f910b51944502e2405110809a1086602e0c227341b80ff13af2fd9e61197080b8944c250b15097098424523170382c1643302e0c127362000e25) (d 187 (jU 6396690 0xfafefdfea9f44915a08a72b440324b419319c0b3) (d 175 (bKC 0xae5f07fae52769428122945270a33b06241a8202bb19c285913ad9c97e8a9f69f5bbc3bf7f48154748a406176c8103f188d062135ae44815282e4d233906a6214bea8bc21b9f95dfe183b8b9c4ecb118b85123b07922e4047542098b9c7e4f07838c98b88003a8afd147ecfcbfbf9dc5c509ec58f61704888f66445c4021ca8241760904f23cc1c66e604101ef43ff33fab7f87877c5bd61d02dc11240be217d02f800f5c4845b80310448416a0b700de007c7102d94a14246362c80eb8bf451fb3f2fefe3781f8b80b13f1c43f0b8494c74cf5445c0484324241760674730711b9b11407693c2bfb9fc89fbfb6220532013898508271412084e52191488422544a1cc97841118b88803df0317e4211106a89302d7f4f0c97cbfbf9dc5c0b89f46889e17089241890f2a11714104200905f2120590d30719b9d120072b04010c0224f1e7f9fd5fe1f2329e2f0b05e30e4cc905c2220882ed0316b07123140dc07803d8ac46662352927613005917821f) (bKC 0x2d951b49360ba3fcbd814e9459054e10823e37f0e2c39004e4911089db2013ca830cdcc07403bf3feff2f970a9604e0c3ca9c488893f31914010715024012490f1830d1cb87a038fd4f3f17f6b8b8a13d8b1ec2e09111ecc88b88043950482ec1209e479838cdcc08203df031a575cf75c578ca47e4541fd10e30149124cc482c0c60a2372a1900e560802180449f56da49b05d1f8dd24fa1652553121e37e18a19a6421937867141446e4c2f01df3fefc6f2d4f9609821c091318a9f27018a4ec038c1448e483101cfd3cf8bfdfaa7d122c0ad045395a201925a6c6702cc2b87ef0c610eb9fee47e384f442b8df82c80b40a086504b96692a8c608237321c00f80b460b0986c462b182c3f67adfea78b390d26378f0880aa609e24cea400c236241800e2ec764325948004b31011130323fcb084f37a436df7ef6bcaefb1271b5f53c6e4c6486683d8a89a1f6e66cd07830c98c08403e63359c80078e10571510b11604a7fcf68344f8ea7c434367e19ef6b95a50843e25dc5e2445594401312c1352330921e0a226382100fa43807e53f247379ee7715e560c0768ef0c52ab88c33f0f1975f016489720ed2cc67e12cb0821b9813807d36a355000fc016820ae2410421622c0c4efacd72805d8448fbf3400d2232109210483a191128281815c905a03ec0702b3c29d6cb8228c0c290241801c21b49279df2475cf75c578ca281f91507f4438c05207e989e8a00c60a2372a1c00fb28004ad41410150c4024030566fda4917aee9e7ed74c6058c130a624c9c615d141318a7605d2a279e27e18c29b0511b9a108072078c7948ed67ba78af660409d22c1159523e0219c9cc8f8c9c813ae194274da33a093b0721b9a13807238b93f8bcff6ba1878541e0f02a3c7890e1e15ce2508b4876c0b6acd52d867b0adb0729b9912c07308af0875bf5def8aef9c8bc5a071bcd080288810226499dc30511b170e4078891f5f3f87d4f7c638607cc4f978c71d31497382f6048f279e678530511b1b0fc07302f91ed48f867bb78aff60a1b2618517d4d22867d8b4da660d9505a9b29919cc3b30729b9812c0729c905bcf733ef5ae670602d06061e862338270615c44a60ce44e0cf64a42b91c67950821b98130071f0542fd291fc7bfa971b6688b78732a223a0a4249c97ca1a3051a3950e407e17ea7a53e89120568214e568806496812619c0b30619b930c0074001fc220438b703a571c16ac3f881823ba0809014212030ab8d084072ae455010224f8004ae1011130323fe17e7fa53e89120568214e568806496812619c0b30619b930c0075fc2c5bd59eb5ea1b0480c06054d8a90ae3615c2250a955480f223249e19c82930829b99120075e2fabcde3f871f4f563047027312b1b8c51510ccd8264dd0cae40792e6704bb10267e4c27bfc0fca7f16044af0621c0b07fc48426bc195324548b30719b970e407785f7f88f167ad7884c0a2302a4c50847132088482b1028c5440b243149619c42b30829b9a1280739a19dffbe4ef7172b999a0444ef019486f03441a1e28313147c290f99d0e30719b1a114078257)))))))))))))) (bKC 0xa84020db493ed3cf47e492186710fb0452000440101120c6081472a1600eff2d0effc763d426f1f074309fc9c890ae7d0081008138549c55090d0c883612b42138c2e125263c2800e3fcf97d9919389a26511c506e891d14504104e5019c301e0e326261b00e7f0bcbdfd7d13b2c462e1448ec1e48b9011d508262e74121393c1e0e3262e1e80e09))))))))))))) (bKC 0x209eba7fcdc8c4f1722682a78a85e37918173005da798046b27824423d0a5061838cdcb882039b940f2a439954aea57e5397a3e84f609c307e9c92249cd1a94e91225008134bc81209e449830cdcc87e03ed248fcff3f1bd1fe5e74a04c51ea4ca52658b467c27a06204fb064869830cdcb87a03dc0fad4b37efb76c58c2384c2bc32474811123e03182851ca062038ff1f4919389a264f141ba247451410413940670c07838c98906403bd7f47cc3c8c238f0229324d1321e8823c13028912450f101e078847848230609b9d108073f370a6fe8c47160448d27508b00048a2c07519c330609b170c4071d380432210eb703a8f67eeefe9139ef31510d00126e3291493ce6ae087cb6810fd5829c3f335f8708725814330b41a1513807b6f83e3ba045c5222a2c1450410a7eafe19424b09e874a19))))) (bKC 0x6c77143692690b6375d138100c0e3fdff7f2302e44c900a9e2a178ce2e08d401769e6011ac9eca50ad061838cdcc08403ffafb3a1459054e121719e872414d3924993b288111024441830cdcc07003a54f95fd5793ba04e44c1021157c09c4f17c0918273809daf98084b2fb1719e0a30719b9911c0713e7fcf95e5f67918130de04c5033ade61426f346a514632e140805a88c4f019e096b0719b9a13007081b97c61f1e5c5995dbe5192e2c4834f42920784b4f9f21e6cc9643607971e16a74d40bc4c9f1f442780118284a0b86403911ed77ed69423c0805f3aca9420e0b020492936708433017051139a0d8072126e02c2963d1388a89a38244d151922089fc530a0573a669e0252e19))))))) (d 51 (uFY 0x11ee02c2763d13db29913454619820097c73) (uCG 0x4ba23ec4853bc10c5a9f9f5e5c5322d7c1d88483962c3c5fa17)))))))
  ⟨⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,r10⟩,⟨r11,r12⟩⟩⟩⟩,⟨⟨⟨r13,⟨r14,r15⟩⟩,⟨⟨r16,r17⟩,⟨r18,r19⟩⟩⟩,⟨⟨r20,⟨r21,r22⟩⟩,⟨⟨r23,r24⟩,⟨r25,r26⟩⟩⟩⟩⟩,⟨⟨⟨⟨r27,⟨r28,r29⟩⟩,⟨r30,⟨r31,r32⟩⟩⟩,⟨⟨r33,⟨r34,r35⟩⟩,⟨⟨r36,r37⟩,⟨r38,r39⟩⟩⟩⟩,⟨⟨⟨r40,⟨r41,r42⟩⟩,⟨⟨r43,r44⟩,⟨r45,r46⟩⟩⟩,⟨⟨r47,⟨r48,r49⟩⟩,⟨⟨r50,r51⟩,⟨r52,r53⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r54,⟨r55,r56⟩⟩,⟨r57,⟨r58,r59⟩⟩⟩,⟨⟨r60,⟨r61,r62⟩⟩,⟨⟨r63,r64⟩,⟨r65,r66⟩⟩⟩⟩,⟨⟨⟨r67,⟨r68,r69⟩⟩,⟨⟨r70,r71⟩,⟨r72,r73⟩⟩⟩,⟨⟨r74,⟨r75,r76⟩⟩,⟨⟨r77,r78⟩,⟨r79,r80⟩⟩⟩⟩⟩,⟨⟨⟨⟨r81,⟨r82,r83⟩⟩,⟨⟨r84,r85⟩,⟨r86,r87⟩⟩⟩,⟨⟨r88,⟨r89,r90⟩⟩,⟨⟨r91,r92⟩,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨r100,r101⟩⟩⟩,⟨⟨r102,⟨r103,r104⟩⟩,⟨⟨r105,r106⟩,⟨r107,r108⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨r109,⟨r110,r111⟩⟩,⟨r112,⟨r113,r114⟩⟩⟩,⟨⟨r115,⟨r116,r117⟩⟩,⟨⟨r118,r119⟩,⟨r120,r121⟩⟩⟩⟩,⟨⟨⟨r122,⟨r123,r124⟩⟩,⟨⟨r125,r126⟩,⟨r127,r128⟩⟩⟩,⟨⟨r129,⟨r130,r131⟩⟩,⟨⟨r132,r133⟩,⟨r134,r135⟩⟩⟩⟩⟩,⟨⟨⟨⟨r136,⟨r137,r138⟩⟩,⟨⟨r139,r140⟩,⟨r141,r142⟩⟩⟩,⟨⟨r143,⟨r144,r145⟩⟩,⟨⟨r146,r147⟩,⟨r148,r149⟩⟩⟩⟩,⟨⟨⟨r150,⟨r151,r152⟩⟩,⟨⟨r153,r154⟩,⟨r155,r156⟩⟩⟩,⟨⟨r157,⟨r158,r159⟩⟩,⟨⟨r160,r161⟩,⟨r162,r163⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r164,⟨r165,r166⟩⟩,⟨r167,⟨r168,r169⟩⟩⟩,⟨⟨r170,⟨r171,r172⟩⟩,⟨⟨r173,r174⟩,⟨r175,r176⟩⟩⟩⟩,⟨⟨⟨r177,⟨r178,r179⟩⟩,⟨⟨r180,r181⟩,⟨r182,r183⟩⟩⟩,⟨⟨r184,⟨r185,r186⟩⟩,⟨⟨r187,r188⟩,⟨r189,r190⟩⟩⟩⟩⟩,⟨⟨⟨⟨r191,⟨r192,r193⟩⟩,⟨⟨r194,r195⟩,⟨r196,r197⟩⟩⟩,⟨⟨r198,⟨r199,r200⟩⟩,⟨⟨r201,r202⟩,⟨r203,r204⟩⟩⟩⟩,⟨⟨⟨r205,⟨r206,r207⟩⟩,⟨⟨r208,r209⟩,⟨r210,r211⟩⟩⟩,⟨⟨r212,⟨r213,r214⟩⟩,⟨⟨r215,r216⟩,⟨r217,r218⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
private def bKD:=tree85 d (fun i=>[JAD,JAE,JAF].getD i JAD) (fun i=>[((fun t=>jU (t%268435456) (t >>> 28))),(uE),(uLc),(uFY),(uDz),(uA),(uAG),(uF5),(uEi),(uE1),(uHF),(uNr),(uJF),(uP),(uRG),(uVL),(uKH),(uFg),(uCq),(uan),(uI7),(uTp),(uR),(uHX),(uQz),(uE3),(uaT),(uC8),(uKj)].getD i ((fun t=>jU (t%268435456) (t >>> 28)))) ((fun t=>jU (t%268435456) (t >>> 28))) 7 2 5
theorem uCjd {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33:ℤ}
 (r0:bZAz x23 x10)
 (r1:0≤x24)
 (r2:bZAg x24 x23 x29)
 (r3:0≤x25)
 (r4:bZGJ x25 x29 x10 x8)
 (r5:bZx x25 x29 x10 x8)
 (r6:bZBg x25 x14)
 (r7:bZAz x25 x14)
 (r8:0≤x26)
 (r9:bZOO x26 x29 x10 x8)
 (r10:bZEE x26 x29 x10 x8)
 (r11:bZBg x26 x15)
 (r12:bZAz x26 x15)
 (r13:bZAf x8 x16)
 (r14:bZGk x2 x3 x17)
 (r15:bZGw x5 x11)
 (r16:bZNN x2 x3 x12)
 (r17:bZFC x18 x32 x13)
 (r18:0≤x8)
 (r19:0≤x20)
 (r20:bZCB x8 x20 x27 x31)
 (r21:bZAy x29 x27 x18)
 (r22:bZBM x29 x27 x18)
 (r23:bZAz x23 x29)
 (r24:bZE8 x10 x21)
 (r25:bZAt x22 x24)
 (r26:bZDk x31)
 (r27:0≤x33)
 (r28:bZCa x27 x9 x0)
 (r29:bZEv x27 x9 x0)
 (r30:bZAy x1 x9 x19)
 (r31:bZBM x1 x9 x19)
 (r32:bZBO x29 x23 x10 x8 x2)
 (r33:bZI6 x29 x23 x10 x8 x2)
 (r34:bZCr x27 x18 x8 x2 x14 x1)
 (r35:0≤x18)
 (r36:0≤x3+x21)
 (r37:bZCr x27 x18 x8 x2 x15 x1)
 (r38:bZJv x5 x21 x8 x2)
 (r39:bZKA x5 x21 x8 x2)
 (r40:bZBn x4 x27 x18 x3 x8 x2)
 (r41:bZB3 x4 x27 x18 x3 x8 x2)
 (r42:bZB9 x7 x27 x18 x32 x8 x2)
 (r43:bZBs x6 x5)
 (r44:bZA2 x5 x6)
 (r45:bZAE x4 x7 x6)
 (r46:bZAE x6 x4 x7)
 (r47:bZA2 x19 x33)
 (r48:bZBf x18 x19)
 (r49:bZAt x18 x19)
 (r50:bZBf x31 x0)
 (r51:bZAt x31 x0)
 (r52:bZHQ x22 x28 x27)
 (r53:bZHI x28 x22 x27)
 (r54:bZBf x32 x33)
 (r55:bZAt x32 x33)
 (r56:bZIS x21 x28 x8 x9 x27 x16)
 (r57:0≤2*x21+(-1)*x28+x8+x9+x30)
 (r58:0≤3*x21+(-2)*x8+8*x16+2*x30)
 (r59:0≤1+3*x21+(-1)*x22+(-2)*x8+(-1)*x9+6*x16+x30)
 (r60:0≤4*x21+(-1)*x22+x8+2*x16+2*x30)
 (r61:bZJz x2 x3 x17)
 (r62:bZGf x5 x11)
 (r63:0≤(-2)*x3+(-8)*x12+x30)
 (r64:bZHW x18 x32 x13)
 (r65:0≤-1+(-2)*x21+x28+(-1)*x9+(-2)*x16+(-1)*x30)
 (r66:bZV x27)
 (r67:(0≤-1+(-1)*x15+2*x8+(-1)*x31+(-1)*x23+x22+(-1)*x9+(-1)*x1+x19+2*x18+(-6)*x21+2*x28+(-10)*x16+(-3)*x30+(-3)*x17∨0≤x15+(-2)*x8+x31+x23+(-1)*x22+x9+x1+(-1)*x19+(-2)*x18+6*x21+(-2)*x28+10*x16+3*x30+3*x17))
 (r68:(0≤(-1)*x23+(-1)*x18+7*x13+x29+(-1)*x21+x22+x33∨0≤-1+x23+x18+(-7)*x13+(-1)*x29+x21+(-1)*x22+(-1)*x33))
 (r69:bZB4 x14)
 (r70:bZB4 x15)
 (r71:(0≤-1+3*x2+(-2)*x3+(-1)*x12+x8+(-1)*x29+(-1)*x18+x23+(-1)*x9+(-1)*x19+(-1)*x21∨0≤(-3)*x2+2*x3+x12+(-1)*x8+x29+x18+(-1)*x23+x9+x19+x21))
 (r72:(0≤(-1)*x31+(-1)*x29+(-2)*x9+(-1)*x19+x28+(-1)*x17∨0≤-1+x31+x29+2*x9+x19+(-1)*x28+x17))
 (r73:(0≤(-2)*x2+x3+3*x17+x10+(-1)*x21+(-1)*x9+(-2)*x19+(-1)*x4+x28+(-2)*x16∨0≤-1+2*x2+(-1)*x3+(-3)*x17+(-1)*x10+x21+x9+2*x19+x4+(-1)*x28+2*x16))
 (r74:(0≤-4+(-1)*x12+x18+(-2)*x21+x28+(-1)*x30+(-2)*x16∨0≤3+x12+(-1)*x18+2*x21+(-1)*x28+x30+2*x16))
 (r75:bZV x16)
 (r76:bZV x9)
 (r77:(0≤2+x23+x15+x8+x27+(-1)*x31+(-5)*x21+(-2)*x9+x18+(-2)*x30+(-4)*x16+x22+(-1)*x29∨0≤-3+(-1)*x23+(-1)*x15+(-1)*x8+(-1)*x27+x31+5*x21+2*x9+(-1)*x18+2*x30+4*x16+(-1)*x22+x29))
 (r78:bZa x13)
 (r79:bZC2 x12 x13)
 (r80:bZIg x2 x3 x12 x17)
 (r81:(0≤x25+(-1)*x14+(-1)*x29+x27+x18+x10+(-1)*x1+x19+(-1)*x2+(-1)*x11∨0≤-1+(-1)*x25+x14+x29+(-1)*x27+(-1)*x18+(-1)*x10+x1+(-1)*x19+x2+x11))
 (r82:(0≤x23+x2+x3+3*x17+3*x13+(-1)*x29+x27+(-2)*x21+x22+(-1)*x28+(-1)*x9+(-1)*x30+x12∨0≤-1+(-1)*x23+(-1)*x2+(-1)*x3+(-3)*x17+(-3)*x13+x29+(-1)*x27+2*x21+(-1)*x22+x28+x9+x30+(-1)*x12))
 : False := by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 x32 x33)
  (efAV (l jVhw) jVB5 (l jVqN) jVBv (l (q (a (a jVZK jVB) (v 8)))) (l (o jVCX (q (a (a jVZL jVD) jVA)))) jVQZ jVZM jVCT (l (q (a (a (a jVFr jVw) jVB) (v 8)))) (l (o jVCv (q (a (a (a jVEg jVd) jVD) jVA)))) jVTT (l (q (a jVs jVAX))) (l (q (a jVEe jVAj))) (l jVhe) (l (q (a (v 5) jVDm))) (l jVqO) (l jVqP) jVBJ jVB1 (l jVqR) (l (q (a jVTU jVAq))) (l (q (a jVZO jVA0))) (l (q (a jVR jVBu))) (l (q (a jVAA jVW))) jVQb jVKv jVCZ jVJV jVZP (l (q jVZQ)) jVZR (l (o (q (a jVLx jVD)) jVqS)) (l (o (q (a jVLx jVD)) jVqT)) (l jVqV) jVBo (l (q (a (v 3) jVW))) (l jVqW) (l (q (a (a (a jVMz jVx) jVAE) jVBB))) (l (q (a (a (a jVTI jVW) jVAJ) jVBi))) (l (q (a jVqX jV7))) (l (q (a jVqY jV8))) (l (q (a jVqZ (v 2)))) jVDI jVDl jVDe jVCu jVhh jVZV jVZW (l jVhi) jVZX (l jVqa) (l (o jVC5 jVqb)) (l jVhj) jVZY (l jVqc) (l (q (a jVqd jVa))) (l (q jVqe)) (l (q (a (a (a (a (a (a (k 1) jVGG) jVb) jVAJ) jVC) jVTV) jVa))) (l (q (a jVqf jVBf))) (l jVhk) (l (q (a jVE jVDT))) (l jVqg) (l jVqh) (l jVqi) jVOO (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVFp jVAE) jV1) jVR) jVO) jVC) jVe) jVh) jVA0) (m (-6) jVW)) jVBd) (m (-10) jVc)) jVGk) jVGh)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVM jVAJ) jVt) jVU) jVb) (v 9)) (v 1)) jVi) jVAq) (m 6 jVW)) jVBn) (m 10 jVc)) jVOj) jVFb)))) (l (o (q (a (a (a (a (a (a jVR jVn) (m 7 jVL)) jVd) jVx) jVO) jV0)) (q (a (a (a (a (a (a jVGA jVZ) jVZx) jVw) jVW) jVb) jV4)))) (l jVQh) jVIg (l (o (q (a (a (a (a (a (a (a (a (a (a jV2 jVC6) jVAV) jVN) (v 8)) jVw) jVn) jVU) jVC) jVi) jVx)) (q (a (a (a (a (a (a (a (a (a jVDp jVAr) jVI) jVA) jVd) jVZ) jVR) (v 9)) jVh) jVW)))) (l (o (q (a (a (a (a (a jV1 jVw) jVAF) jVi) jVu) jVg)) (q (a (a (a (a (a jVJ9 jVd) jV6) jVh) jVz) jVT)))) (l (o (q (a (a (a (a (a (a (a (a (a jV8 (v 3)) jVFb) jVB) jVx) jVC) jVAs) jVY) jVu) jVAn)) (q (a (a (a (a (a (a (a (a (a jVL1 jVP) jVGh) jVD) jVW) (v 9)) jVAt) (v 4)) jVz) jVAj)))) (l (o (q (a (a (a (a (a (a jVBE jVN) jVZ) jVA6) jVu) jVy) jVAn)) (q (a (a (a (a (a (a (k 3) jVI) jVn) jVBX) jVz) jVa) jVAj)))) jVFa jVDy (l (o (q (a (a (a (a (a (a (a (a (a (a (a jVZy jVM) (v 8)) jVX) jV1) jVL2) jVAF) jVZ) jVCE) jVCs) jVO) jVw)) (q (a (a (a (a (a (a (a (a (a (a (a jVZz jVo) jVA) jVm) jVt) jVOk) jV6) jVn) jVBf) jVCM) jVb) jVd)))) jVCn (l (o (q (a jVFU jVAT)) (q (a jVI jVAf)))) (l (o (q (a (a jVTf jVAP) jVGh)) (q (a (a jVTe jVAL) jVFb)))) (l (o (q (a (a (a (a (a (a (a (a (a jVv jVq) jVw) jVX) jVZ) jVB) jVe) jVh) jVH) jVJ)) (q (a (a (a (a (a (a (a (a (a jVG6 jVK) jVd) jVm) jVn) jVD) (v 1)) jVi) (v 2)) jVG)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVU (v 2)) (v 3)) jVFb) jVFX) jVw) jVX) jVA6) jVO) jVz) jVC) jVy) jVI)) (q (a (a (a (a (a (a (a (a (a (a (a (a jVH1 jVH) jVP) jVGh) jVFE) jVd) jVm) jVBX) jVb) jVu) (v 9)) jVa) jVN)))))
  (d 53 (jU 6427275 0x7937c1e80a55a9da425d02014b) (d 2 (jU 7443085 0x254b90422681743f4c7e25289a090ea) (d 32 (jU 7475857 0xb9365a2e80b113bb15689e2d303a004090f0e8) (d 46 (d 44 JAD (d 66 (uE 0xa745404052) (d 67 (uLc 0xc086e42d0a44e014a271c864722623c580e23454465088718ccb52) (d 68 (bKD 0x2f3f165e479b0aa8f50e8da136ddbab603cbe14c5b5b2c8b9049ca42a567990d8021b2520e5b7f019280e2c018abab2d4546472148494a21f939009263463302b48653a9620c863cc6adc5fa3c602a42aa463e3826336e5e7131700500525a70062494c8b20e2ca535e956d7801bb5ea04e6885a56b5b94b8b5002630e1727c81450382a80204351088c3018109605011130522a78705a8e310110630cb6ab04311044866a21180920c3a4060353016839e0fd1f80514a68093f809d602add5fe53d789a9d27e7fd13f93a1f8879f2f5f3a73405a090b8980e7ebb1e9cbb04171ed64dd76bb5d9376bb5e8edcba001002686191f8a318fdd7c61f3cb8b32be79464b8b120d5a13e9004e6f7480940317df202280c5ffdb6ba1888f8fc2591c334ccc633a7523c9610c42a126fd90c19138f74981e23b329182649ac3457246918850133f10503e19) (bKD 0x115314884bd41018189887603008848619a200d441203848a120c5282416a3acf504f8f4f71f54e7c549d04cfcfd4d2fd77372117335328140b3eefba006fbebfeadd0fcdb8f4311d380203cf87f8fba72413c5dc39189e8618eb8f1fbabf282f70bed0dd3ced85e1ef220f133a99c03949480600f292bda227404b785464b4a20b887d371e4f2106ab228424e7860ec53811d1de19b3a289074420882fe71c38f103c408f5f313cbd413948843f2fe54a0ce582e19042e62c2e0bcfa1c9c9aa4923c3c40911001a679f17cd43c8c8f021c3aac4639c25610304d4904a0f29f4e8f990a4c55702c6547123c3e7929a23e89200c2142a1783aa88e1ec1b85251514ad20a7348d2adb000806016c8d86c8e6a809ed83686807b8e41f8c32fa1ee824de1da19e3e9f1ff9fc7fe7dd4f921e083424188442467821cf05028c1024dfc02493932a213290198256f70889a03178a4a21f3dc7b3c84127c8a10939e3e98a7023a3bc336745120e88411053d05b671c38ef903c40915eb52d31351c853cbc4067fa3fd1594d7a0a32744105146bc4fd1e8acd63eb3781f05188cd2a854f824a021d38a238600d251514ad20a7348d2adb000806016c8d86c8e6a808d8369e680773f7fac049aec37459af26f0f44a824ac27f3f1ff5ec062822a4a020224a83ffea0204be412233f48fd44b81f7a4e6139c8fb92a74332f2393cb0cc8610cc9047039a32614b326c2636442fc05940cd0b00eacbd3885414548fe5c47a714f5e5c25189dccba771720202022504eedcb9128d941447b6b2b242502147cfcbebac3399c22842b615a820514603a0ea3ff426dfeb30aaa817e051541f9c2308c2835d32171543f854051827f83ade5098021c3a1d27344416bc0945b421c0f3c98490795c53804cfe3f9878d3943f124b4e0a7cc90d398a0b6901e21e61e59e8de19e62886ea1e8de0de9e6e0148342e278393690c5dd612682fdc3bee83dd4f0309cf13c9a72307dc53c8e13ca749c98c7e9c084ef00dae274c066e270026254f68286868684f204760007ef0f9ef00a034321d83a4af6889d012df70889a0317acf3cefa93ecde2055d27927e29e24fb98f75e3551d7ad55587cebdccb9f0e79eecf31cd2c27dc774eec0a8cf7480940317df202280c5e49))))) (d 44 JAD (uKj 0x365d087d8961f9ce36a5670b04142862))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨r10,r11⟩,⟨r12,⟨r13,r14⟩⟩⟩,⟨⟨r15,r16⟩,⟨r17,⟨r18,r19⟩⟩⟩⟩⟩,⟨⟨⟨⟨r20,r21⟩,⟨r22,⟨r23,r24⟩⟩⟩,⟨⟨r25,r26⟩,⟨r27,⟨r28,r29⟩⟩⟩⟩,⟨⟨⟨r30,r31⟩,⟨r32,⟨r33,r34⟩⟩⟩,⟨⟨r35,⟨r36,r37⟩⟩,⟨r38,⟨r39,r40⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨r41,r42⟩,⟨r43,⟨r44,r45⟩⟩⟩,⟨⟨r46,r47⟩,⟨r48,⟨r49,r50⟩⟩⟩⟩,⟨⟨⟨r51,r52⟩,⟨r53,⟨r54,r55⟩⟩⟩,⟨⟨r56,⟨r57,r58⟩⟩,⟨r59,⟨r60,r61⟩⟩⟩⟩⟩,⟨⟨⟨⟨r62,r63⟩,⟨r64,⟨r65,r66⟩⟩⟩,⟨⟨r67,r68⟩,⟨r69,⟨r70,r71⟩⟩⟩⟩,⟨⟨⟨r72,r73⟩,⟨r74,⟨r75,r76⟩⟩⟩,⟨⟨r77,⟨r78,r79⟩⟩,⟨r80,⟨r81,r82⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
theorem uCje {x0 x1 x2 x3 x4 x5:ℤ}
 (r0:bZAf x0 x2)
 (r1:0≤6+2*x3+(-1)*x4+x0+x1+x5)
 (r2:0≤-8+(-2)*x3+x4+(-1)*x1+(-2)*x2+(-1)*x5)
 : False := by
 exact Gap74.uci (ebG x0 x1 x2 x3 x4 x5)
  jVrF
  (s 0 1 3 0x7)
  ⟨r0,⟨r1,r2⟩⟩ (by decide +kernel)
theorem uCjf {x0 x1 x2 x3 x4 x5:ℤ}
 (r0:bZAf x0 x2)
 (r1:0≤6+2*x3+(-1)*x4+x0+x1+x5)
 (r2:0≤-8+(-2)*x3+x4+(-1)*x1+(-2)*x2+(-1)*x5)
 : False := by
 exact Gap74.uci (ebG x0 x1 x2 x3 x4 x5)
  jVrF
  (s 0 1 3 0x7)
  ⟨r0,⟨r1,r2⟩⟩ (by decide +kernel)
private theorem om275 {a0 a1:ℤ} :bZAN (((a0-a1)/4)):=by omega
private theorem om380 {a0 a1:ℤ} :bZDg (((a0-a1)/4)):=by omega
private theorem om450 {a0 a1:ℤ} :bZBK (((a0-a1)/8)):=by omega
private theorem om552 {a0 a1:ℤ} :bZDA (((a0-a1)/4)):=by omega
private theorem om553 {a0 a1:ℤ} :bZDA (((a0-a1)/8)):=by omega
private theorem om554 {a0 a1:ℤ} :bZEq (((a0-a1)/8)):=by omega
private theorem om650 {a0:ℤ} :bZGD (((a0)/4)):=by omega
private theorem om653 {a0 a1 a2 a3 a4:ℤ} (h:(((((((2*a0)-a1)+a2)+a3)+(6*0))+a4)≥0)):0≤2*a0+(-1)*a1+a2+a3+a4:=by omega
private theorem om654 {a0 a1 a2:ℤ} (h:((((((3*a0)+(2*a1))-(4*(a1%2)))+(12*0))+(2*a2))≥0)):0≤3*a0+(-2)*a1+8*(((a1)/2))+2*a2:=by omega
private theorem om655 {a0 a1 a2 a3:ℤ} (h:(((((((4*a0)-(1*a1))+(2*a2))-(1*(a2%2)))+(13*0))+(2*a3))≥0)):0≤4*a0+(-1)*a1+a2+2*(((a2)/2))+2*a3:=by omega
private theorem om656 {a0 a1 a2:ℤ} (h:(((a0+a1)-((a0-a1)%8))≤a2)):0≤(-2)*a1+(-8)*(((a0-a1)/8))+a2:=by omega
private theorem om658 {a0:ℤ} :bZO4 a0:=by omega
private theorem om660 {a0:ℤ} :bZG7 (((1+a0)/2)):=by omega
private theorem om662 {a0:ℤ} :bZP8 a0:=by omega
private theorem om663 {a0:ℤ} :bZO5 a0:=by omega
private theorem om664 {a0:ℤ} :bZQA a0:=by omega
private theorem om665 {a0 a1:ℤ} :bZMz a0 a1 (((a0-a1)/8)):=by omega
private theorem om667 {a0 a1:ℤ} :bZGs (((a0-a1)/4)):=by omega
private theorem om668 {a0:ℤ} :bZQJ a0:=by omega
private theorem om669 {a0:ℤ} :(0≤72+(-1)*a0∨0≤-73+a0):=by omega
private theorem om670 {a0:ℤ} :bZPk a0:=by omega
private theorem om671 {a0 a1:ℤ} :bZFf (((a0-a1)/8)):=by omega
private theorem om672 {a0 a1:ℤ} :bZOo a0 a1 (((a0-a1)/8)):=by omega
private theorem om673 {a0 a1:ℤ} :bZFQ (((a0-a1)/8)):=by omega
private theorem om674 {a0:ℤ} :(0≤229+(-1)*a0∨0≤-230+a0):=by omega
private theorem om675 {a0:ℤ} :bZQK a0:=by omega
private theorem om676 {a0 a1:ℤ} :bZGd (((a0-a1)/4)):=by omega
private theorem om677 {a0 a1:ℤ} :bZFb (((a0-a1)/8)):=by omega
private theorem om679 {a0:ℤ} :bZQM a0:=by omega
private theorem om680 {a0:ℤ} :(0≤99+(-1)*a0∨0≤-100+a0):=by omega
theorem uBcK {zF zH zQ zR zT zU zX zY zZz za zb zd ze zg zg1 zh zi zk zl zm zo zs zth zv zy zyy zzd:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)∧(((za+ze)-zi)<zm))→(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za≥0))
 (r6:(zh≥(-zi)))
 (r7:bZMf za zh zo zy)
 (r8:bZLj zth zo zg)
 (r10:bZP0 zm zth)
 (r11:bZGL zm zi zk)
 (r12:bZGV zl zm zth zi)
 (r14:(zy≤1))
 (r17:(zzd≥0))
 (r18:bZPj zo zd zF)
 (r19:bZLj zQ zd zg1)
 (r20:(((zth-zm)<((zm+1)/2))→((((zth-zm)-zi)-za)=(2*zR))))
 (r22:bZDU zo zg za zR zth zm zQ)
 (r28:(zg≥0))
 (r37:bZMG zT zk zi)
 (r40:bZFe zo zg za zR zth zm ze zi zQ)
 (r44:bZGH zX zk zH za zR)
 (r46:bZHl zU zo zg zT za zR)
 (r47:bZNm zZz zo zg zyy za zR)
 (r48:bZBu zX zY)
 (r49:bZBh zU zZz zY)
 (r50:(((ze=1)∧(zi=0)∧(za=1)∧((zh%4)=0)∧(zh<(2*zm)))→(zm≤1)))
 (r54:bZE9 zg1 zzd)
 (r55:(zg=zg1))
 (r56:(zy=zF))
 (r57:(zl≤((2*zs)-zo)))
 (r59:((zs>0)→(zl=((2*zs)-zo))))
 (r60:(zyy=zzd))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))≥0))
 (r65:(((((((2*zk)-zs)+za)+zd)+(6*zi))+zv)≥0))
 (r66:((((((3*zk)+(2*za))-(4*(za%2)))+(12*zi))+(2*zv))≥0))
 (r68:(((((((((3*zk)-(1*zl))+(1*za))-(1*zd))-(3*(za%2)))+(12*zi))+(1*zH))+(1*zv))≥0))
 (r69:(((((((4*zk)-(1*zl))+(2*za))-(1*(za%2)))+(13*zi))+(2*zv))≥0))
 (r74:(((zR-zT)%4)=0))
 (r75:((zX%4)=0))
 (r79:(((zR+zT)-((zR-zT)%8))≤zv))
 (r80:(((zg-zyy)%8)=0))
 :0≤(((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 ·let zdq0:ℤ:=((za+0-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq1-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (0) (zth-zdq1-za-0+0))
  let zdq6:ℤ:=((1+zmx5)/2)
  let zdq8:ℤ:=((za)/2)
  let zdq9:ℤ:=((zR-zT)/4)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zg-zyy)/8)
  exact uCjb (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq1) (x12:=zdq11) (x13:=zdq12) (x14:=zdq4) (x15:=zdq6) (x16:=zdq8) (x17:=zdq9) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=zmx2) (x25:=zmx3) (x26:=zmx5) (x27:=zo) (x28:=zs) (x29:=zth) (x30:=zv) (x31:=zy) (x32:=zyy) (x33:=zzd)
   om548
   om30
   om5
   om43
   om22
   om33
   om28
   om15
   om16
   om81
   om549
   om550
   om335
   om336
   (by clear * -;omega)
   om2
   om0
   om66
   om165
   om39
   (om551 r4)
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om277 r20)
   (om17 r22)
   r28
   (om378 r40)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om38 r54)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (om92 r57)
   (om149 r59)
   (om11 r60)
   (om13 r60)
   (om150 r61)
   (om653 r65)
   (om654 r66)
   (by clear * - r68;omega)
   (om655 r69)
   (om84 r74)
   (om656 r79)
   (om48 r80)
   (by clear * - no;omega)
   om6
   om210
   om128
   om130
   om251
   (by clear * -;omega)
   om275
   (by clear * -;omega)
   (by clear * -;omega)
   om233
   om109
   om8
   om379
   om306
   (by clear * -;omega)
   om657
   (by clear * -;omega)
   om134
   om552
   (by clear * -;omega)
   om658
   (by clear * -;omega)
   om659
   om450
   om660
   om661
   (by clear * -;omega)
   (by clear * -;omega)
   om74
   om173
   om553
   (by clear * -;omega)
   om662
   om451
   om452
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om174
   om453
   om450
   (by clear * -;omega)
   om663
   (by clear * -;omega)
   om664
   om306
   om554
   om665
   (by clear * -;omega)
   om666
   (by clear * -;omega)
   (by clear * -;omega)
   om667
   om18
   om668
   (by clear * -;omega)
   (by clear * -;omega)
   om148
   (by clear * -;omega)
   om669
   om252
   (by clear * -;omega)
   om670
   om671
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om454
   om455
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om672
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om673
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om555
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om556
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om553
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om674
   om674
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om675
   (by clear * -;omega)
   (by clear * -;omega)
   om554
   (by clear * -;omega)
   (by clear * -;omega)
   om557
   om380
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om676
   (by clear * -;omega)
   om677
   (by clear * -;omega)
   (by clear * -;omega)
   om678
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq0:ℤ:=((za+1-0-zm)/2)
  let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq1-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq6:ℤ:=((1+zmx5)/2)
  let zdq7:ℤ:=((zh)/4)
  let zdq8:ℤ:=((za)/2)
  let zdq9:ℤ:=((zR-zT)/4)
  let zdq10:ℤ:=((zX)/4)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zg-zyy)/8)
  exact uCjc (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq0) (x11:=zdq1) (x12:=zdq10) (x13:=zdq11) (x14:=zdq12) (x15:=zdq4) (x16:=zdq6) (x17:=zdq7) (x18:=zdq8) (x19:=zdq9) (x20:=zg) (x21:=zg1) (x22:=zh) (x23:=zk) (x24:=zl) (x25:=zm) (x26:=zmx2) (x27:=zmx3) (x28:=zmx5) (x29:=zo) (x30:=zs) (x31:=zth) (x32:=zv) (x33:=zy) (x34:=zyy) (x35:=zzd)
   om278
   om381
   om30
   om5
   om43
   om22
   om33
   om28
   om15
   om16
   om172
   om209
   om162
   om163
   om334
   om31
   om111
   om2
   om0
   om66
   om31
   om165
   om39
   (om382 r4)
   r5
   (om27 r6)
   (om32 r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om277 r20)
   (om17 r22)
   (om61 r37)
   (om164 r40)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om68 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (by clear * - r50;omega)
   (om38 r54)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (om92 r57)
   (om149 r59)
   (om11 r60)
   (om13 r60)
   (om150 r61)
   (om653 r65)
   (om654 r66)
   (by clear * - r68;omega)
   (om655 r69)
   (om84 r74)
   (om37 r75)
   (om656 r79)
   (om48 r80)
   (by clear * - no;omega)
   om6
   om128
   om251
   om234
   om130
   om109
   om109
   (by clear * -;omega)
   om18
   om74
   om108
   om337
   (by clear * -;omega)
   om552
   om456
   om173
   om450
   om146
   (by clear * -;omega)
   om558
   (by clear * -;omega)
   (by clear * -;omega)
   om650
   om664
   (by clear * -;omega)
   (by clear * -;omega)
   om553
   (by clear * -;omega)
   om451
   om451
   om452
   (by clear * -;omega)
   om676
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om279
   om450
   (by clear * -;omega)
   (by clear * -;omega)
   om134
   om18
   om679
   (by clear * -;omega)
   om671
   (by clear * -;omega)
   om380
   om173
   (by clear * -;omega)
   (by clear * -;omega)
   om554
   (by clear * -;omega)
   om667
   (by clear * -;omega)
   (by clear * -;omega)
   om677
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om556
   (by clear * -;omega)
   (by clear * -;omega)
   om553
   om665
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om672
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om666
   om668
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om680
   om663
   om681
   (by clear * -;omega)
   (by clear * -;omega)
   om674
   om554
   (by clear * -;omega)
   om208
   (by clear * -;omega)
   (by clear * -;omega)
   om673
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om671
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om253
   (by clear * -;omega)
   om682
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om677
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om673
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om680
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq1:ℤ:=((1+zm)/2)
  let zmx2:ℤ:=(max (0) (2*zm-zth))
  let zmx3:ℤ:=(max (0) (zth-zdq1-za))
  let zdq4:ℤ:=((1+zmx3)/2)
  let zmx5:ℤ:=(max (0) (zth-zdq1-za-1+0))
  let zdq6:ℤ:=((1+zmx5)/2)
  let zdq8:ℤ:=((za)/2)
  let zdq9:ℤ:=((zR-zT)/4)
  let zdq10:ℤ:=((zX)/4)
  let zdq11:ℤ:=((zR-zT)/8)
  let zdq12:ℤ:=((zg-zyy)/8)
  exact uCjd (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=zZz) (x8:=za) (x9:=zd) (x10:=zdq1) (x11:=zdq10) (x12:=zdq11) (x13:=zdq12) (x14:=zdq4) (x15:=zdq6) (x16:=zdq8) (x17:=zdq9) (x18:=zg) (x19:=zg1) (x20:=zh) (x21:=zk) (x22:=zl) (x23:=zm) (x24:=zmx2) (x25:=zmx3) (x26:=zmx5) (x27:=zo) (x28:=zs) (x29:=zth) (x30:=zv) (x31:=zy) (x32:=zyy) (x33:=zzd)
   om5
   om41
   om22
   om33
   om28
   om15
   om16
   om81
   om172
   om209
   om162
   om163
   om334
   om0
   om66
   om31
   om165
   om39
   r5
   (om27 r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   (om10 r10)
   (om34 r11)
   (om49 r12)
   (om3 r14)
   r17
   (om9 r18)
   (om20 r18)
   (om4 r19)
   (om1 r19)
   (om58 r20)
   (om277 r20)
   (om17 r22)
   r28
   (om61 r37)
   (om164 r40)
   (by clear * - r44;omega)
   (by clear * - r44;omega)
   (om21 r46)
   (om23 r46)
   (om19 r47)
   (om55 r48)
   (om47 r48)
   (om46 r49)
   (om29 r49)
   (om38 r54)
   (om11 r55)
   (om13 r55)
   (om11 r56)
   (om13 r56)
   (om92 r57)
   (om149 r59)
   (om11 r60)
   (om13 r60)
   (om150 r61)
   (om653 r65)
   (om654 r66)
   (by clear * - r68;omega)
   (om655 r69)
   (om84 r74)
   (om37 r75)
   (om656 r79)
   (om48 r80)
   (by clear * - no;omega)
   om8
   (by clear * -;omega)
   (by clear * -;omega)
   om93
   om249
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   (by clear * -;omega)
   om6
   om8
   (by clear * -;omega)
   om109
   (by clear * -;omega)
   om383
   (by clear * -;omega)
   (by clear * -;omega)
 ·let zdq8:ℤ:=((za)/2)
  exact uCje (x0:=za) (x1:=zd) (x2:=zdq8) (x3:=zk) (x4:=zs) (x5:=zv)
   om0
   (by clear * - r65;omega)
   (by clear * - no;omega)
 ·let zdq8:ℤ:=((za)/2)
  exact uCjf (x0:=za) (x1:=zd) (x2:=zdq8) (x3:=zk) (x4:=zs) (x5:=zv)
   om0
   (by clear * - r65;omega)
   (by clear * - no;omega)

end ProximityPrize.SubmissionBinaryLower.uhf
