import ProximityPrize.SubmissionBinaryLower.TreePack85
import ProximityPrize.SubmissionBinaryLower.Arrays85
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.P6Local74
local notation "OA" => (by clear * - ;omega)
local notation "OB" a:arg => (by clear * - a;omega)
set_option Elab.async false
set_option linter.all false
private def KB (a s d:Nat):Nat:=Nat.xor a (Nat.shiftLeft d s)
private def MH (a s1 d1 s2 d2:Nat):Nat:=Nat.xor (Nat.xor a (Nat.shiftLeft d1 s1)) (Nat.shiftLeft d2 s2)
private def oU:=0x2539efab9a7e1e1a774d2027b1a581809ec8c40ef813da762ec9da04bc772eea304c8262bc3338c5
private def kY:=0x3e47a77e5f44915a08a72b440324b419319c0b3
private def iZ:=0xbf4fcdca4ed285024528a4e146760c48350405763385
private def oJ:=0xc0789d106204100810604804617602
private def rZ:=0x1e022008002000a0c497100c00c404400082100880240c10108048081011000404208c11
private def jY:=0x1002ca6d20088110421c8290220041842103102220c6882
private def oK:=0x6001002008225c401800450110088000810301080880c1008402080c20110002010811811
private def tY:=0x1e05090024030a972401900127011202360012040f0114024802240224002405240224021406140114000215
private def yG:=0x501030a90078e840f0cc4092408c04a02607101080c20020308184102042071008809e06712
private def yH:=0x1005100840440d08fa00080480240910310108022091010c00c043072008830602603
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
private theorem bk {c:Context} {g:AZV} (i:Nat) (l:known c (follow g i false) ->False) (r:known c (follow g i true) ->False) (h:known c g):False:=
 (choose h i).elim l r
private def K2:RArray Lh:=(b 111 (PjK (l MfF) JXU Gul (l (q (a Gum jVd))) (l MfG) BAS (l (q (a (a H1G rI) (v 8)))) (l (o BUK (q (a (a H1H tZ) WI)))) F5m H1I BSo (l (q (a (a (a jVV jVw) rI) (v 8)))) (l (o BgS (q (a (a (a jVs jVd) tZ) WI)))) Gun (l (q (a jVs ASu))) (l (q (a (v 8) AYs))) (l (q (a COt AW4))) (l JXV) (l MfH) (l MfI) (l MfJ) Asy BEE (l (q (a (a (a (v 8) jVS) BFI) jV1))) (l MfK) (l (q (a Guo Aah))) (l (q (a H1K Ae8))) F5n F5o ENu BVt Ds9 H1L (l (q H1M)) H1N (l (o (q (a EfA tZ)) MfL)) (l (o (q (a EfA tZ)) MfM)) (l MfO) A6u (l MfP) (l (q JXW)) (l (q JXX)) (l (q (a MfQ jV7))) (l (q (a MfR jV8))) (l (q (a MfS (v 2)))) BqB BzY BwE BgR JXY H1R H1S (l JXZ) H1T (l MfT) (l (o Bku MfU)) (l JXa) H1U (l MfV) (l (q (a MfW jVa))) (l (q MfX)) (l (q (a (a (a (a (a Ctc jVb) AOQ) Yc) Gup) jVa))) (l (q (a MfY A4T))) (l JXb) (l MfZ) (l Mfa) (l Mfb) Cfd BqF (l (o (q (a DTZ ANR)) (q (a jVU AL3)))) COw (l (o (q H1W) (q H1X))) (l H1Z) ENv COu (l Mfc) (l H1a) Bbq B3A (l JXc) (l Mfd) (l (o (q (a (k 38) jVp)) (q (a (k (-39)) jVf)))) (l (o (q (a (k 29) jVx)) (q (a Dft jVW)))) (l (o (q (a Bks tZ)) (q (a B60 rI)))) (l Gur) (l H1b) (l (o (q (a EfC jVP)) (q (a (k 31) (v 3))))) (l Mfe) (l (o (q (a FUQ jVy)) (q (a (k 43) jVa)))) (l (o (q (a (k 16) tZ)) (q (a CmU rI)))) ENw (l (o (q (a CA1 tZ)) (q (a CZc rI)))) (l (o (q (a H1c Cfc)) (q (a (a (a Am1 (v 2)) jVP) C19)))) (l (o (q (a E0M jVy)) (q (a (k 49) jVa)))) (l (o (q (a (k 37) jVR)) (q (a Eec jVU)))) CA4 DAB (l Gus) (l (o (q (a (k 67) Zx)) (q (a (k (-68)) (v 5))))) (l (o (q (a (k 51) jVz)) (q (a (k (-52)) jVu)))) (l Mff) JXF (l (o (q (a (a (a (a (a (a (a H1d (v 8)) Yc) rI) jVr) jVZ) jVX) jVw)) (q (a (a (a (a (a (a (a F5q WI) (v 9)) tZ) jVc) jVn) jVm) jVd)))) (l (o (q (a (k 13) tZ)) (q (a CmT rI)))) (l (o (q (a DJE ZA)) (q (a (k 26) YL)))) (l Mfg) (l Gut) (l (o (q (a (k 32) jVe)) (q (a DTb (v 1))))) (l F5r) (l (o (q (a CfV sC)) (q (a CJS (v 2))))) (l (o (q (a (k 49) jVe)) (q (a E0M (v 1)))))) (b 166 (b 138 (b 124 (b 117 (b 114 (b 112 (l (o (q (a (k 131) jVp)) (q (a (k (-132)) jVf)))) (b 113 (l (o (q (a (k 86) Zx)) (q (a (k (-87)) (v 5))))) (l (o (q (a CJT jVn)) (q (a CtU jVZ)))))) (b 115 (l JXd) (b 116 (l (o (q (a (a Guu (v 3)) Cfc)) (q (a (a Guv jVP) C19)))) (l (o (q (a (a Guw (v 3)) Cfc)) (q (a (a Gux jVP) C19))))))) (b 120 (b 118 (l (o (q (a (k 96) jVx)) (q (a (k (-97)) jVW)))) (b 119 (l (o (q (a (k (-48)) ZA)) (q (a (k 47) YL)))) (l (o (q (a (k (-47)) ZA)) (q (a (k 46) YL)))))) (b 122 (b 121 (l Mep) C11) (b 123 (l Mfh) (l (o (q (a (k 48) tZ)) (q (a (k (-49)) rI)))))))) (b 131 (b 127 (b 125 (l (o (q (a (k (-128)) jVy)) (q (a (k 127) jVa)))) (b 126 DTc (l (o (q (a (k 49) tZ)) (q (a E0M rI)))))) (b 129 (b 128 (l (o (q (a (k 72) jVz)) (q (a (k (-73)) jVu)))) DtB) (b 130 (l (o (q (a (k (-137)) jVy)) (q (a (k 136) jVa)))) (l (o (q (a (k 102) jVx)) (q (a (k (-103)) jVW))))))) (b 134 (b 132 (l F5s) (b 133 (l (o (q (a (k 53) kH)) (q (a (k (-54)) (v 7))))) (l Meq))) (b 136 (b 135 (l (o (q (a (k 101) jVR)) (q (a (k (-102)) jVU)))) (l (o (q (a (k 25) jVn)) (q (a DTp jVZ))))) (b 137 (l (o (q (a (k 26) jVn)) (q (a DJE jVZ)))) (l (o (q (a E0M ZA)) (q (a (k 49) YL))))))))) (b 152 (b 145 (b 141 (b 139 (l (o (q (a (k (-52)) ZA)) (q (a (k 51) YL)))) (b 140 (l (o (q (a (k 101) Zx)) (q (a (k (-102)) (v 5))))) (l (o (q (a (k (-104)) jVP)) (q (a (k 103) (v 3))))))) (b 143 (b 142 (l (o (q (a (k (-51)) ZA)) (q (a (k 50) YL)))) (l (o (q (a (k (-136)) jVy)) (q (a (k 135) jVa))))) (b 144 (l (o (q (a (k 105) jVx)) (q (a (k (-106)) jVW)))) (l (o (q (a Guy Cfc)) (q (a Guz C19))))))) (b 148 (b 146 (l (o (q (a (k 78) jVz)) (q (a (k (-79)) jVu)))) (b 147 (l (o (q (a (k 52) tZ)) (q (a (k (-53)) rI)))) (l (o (q (a (k 53) tZ)) (q (a (k (-54)) rI)))))) (b 150 (b 149 (l H1h) (l (o (q (a (k 128) Zx)) (q (a (k (-129)) (v 5)))))) (b 151 (l (o (q (a (k (-61)) ZA)) (q (a (k 60) YL)))) (l H1i))))) (b 159 (b 155 (b 153 (l (o (q (a (k 130) jVx)) (q (a (k (-131)) jVW)))) (b 154 (l (o (q (a (k (-168)) jVy)) (q (a (k 167) jVa)))) (l (o (q (a (k 23) jVg)) (q (a C12 jVT)))))) (b 157 (b 156 (l (o (q (a (k (-138)) jVP)) (q (a (k 137) (v 3))))) (l (o (q (a (k 35) jVn)) (q (a ENx jVZ))))) (b 158 (l (o (q (a (k (-174)) jVy)) (q (a (k 173) jVa)))) (l (o (q (a (k 97) jVz)) (q (a (k (-98)) jVu))))))) (b 162 (b 160 (l (o (q (a (k 4) jVk)) (q (a AwY jVL)))) (b 161 (l (o (q (a (k (-80)) ZA)) (q (a (k 79) YL)))) (l (o (q (a (k 240) jVb)) (q (a (k (-241)) jVO)))))) (b 164 (b 163 (l (o (q (a (k 120) jVz)) (q (a (k (-121)) jVu)))) (l (o (q (a (k 240) jVp)) (q (a (k (-241)) jVf))))) (b 165 (l (o (q (a (k 161) jVR)) (q (a (k (-162)) jVU)))) (l (o (q (a (k 40) jVi)) (q (a FUR jVh)))))))))) (b 194 (b 180 (b 173 (b 169 (b 167 (l Mfi) (b 168 (l (o (q (a (k (-217)) jVy)) (q (a (k 216) jVa)))) (l (o (q (a (k 87) jVw)) (q (a (k (-88)) jVd)))))) (b 171 (b 170 (l (o (q (a (k 84) tZ)) (q (a (k (-85)) rI)))) (l H1j)) (b 172 (l Mfj) (l (o (q (a (k 35) jVg)) (q (a ENx jVT))))))) (b 176 (b 174 (l H1k) (b 175 (l (o (q (a (k 224) Zx)) (q (a (k (-225)) (v 5))))) (l (o (q (a (k 225) jVx)) (q (a (k (-226)) jVW)))))) (b 178 (b 177 (l Mfk) (l (o (q (a (k 226) jVx)) (q (a (k (-227)) jVW))))) (b 179 (l (o (q (a (k 41) jVg)) (q (a DtC jVT)))) (l (o (q (a (k (-57)) sC)) (q (a (k 56) (v 2))))))))) (b 187 (b 183 (b 181 (l (o (q (a (k 42) jVg)) (q (a FUS jVT)))) (b 182 (l (o (q (a (k 229) jVx)) (q (a (k (-230)) jVW)))) (l Mfl))) (b 185 (b 184 (l (o (q (a (k 57) jVi)) (q (a (k (-58)) jVh)))) (l (o (q (a (a (k (-51)) jVk) jVZ)) (q (a (a (k 50) jVL) jVn))))) (b 186 (l (o (q (a (k 348) jVp)) (q (a (k (-349)) jVf)))) (l (o (q (a (k 116) tZ)) (q (a (k (-117)) rI))))))) (b 190 (b 188 (l (o (q (a (k 175) jVz)) (q (a (k (-176)) jVu)))) (b 189 (l (o (q (a (k (-235)) jVP)) (q (a (k 234) (v 3))))) (l (o (q (a (k 351) jVp)) (q (a (k (-352)) jVf)))))) (b 192 (b 191 (l (o (q (a (k 176) jVz)) (q (a (k (-177)) jVu)))) (l (o (q (a (a (a DJC jVP) API) C2B)) (q (a (a CZZ AOn) Cfe))))) (b 193 (l (o (q (a (k 58) jVi)) (q (a (k (-59)) jVh)))) (l (o (q (a (a (a (k 5) sC) (v 3)) Cfc)) (q (a (a (a A6s (v 2)) jVP) C19))))))))) (b 208 (b 201 (b 197 (b 195 (l H1l) (b 196 (l JXe) (l (o (q (a (a (a (a (a (a (a jVj sC) Yc) ZA) vW) jVn) jVR) jVd)) (q (a (a (a (a (a (a (a D8A (v 2)) (v 9)) YL) jVq) jVZ) jVU) jVw)))))) (b 199 (b 198 (l Mfm) (l Mfn)) (b 200 (l JXf) (l Gu0)))) (b 204 (b 202 (l Gu1) (b 203 (l (o (q (a CZc ZA)) (q (a CA1 YL)))) (l (o (q (a E0a ZA)) (q (a (k 27) YL)))))) (b 206 (b 205 (l (o (q (a (k 13) jVg)) (q (a CmT jVT)))) (l (o (q (a (k 115) Zx)) (q (a (k (-116)) (v 5)))))) (b 207 (l H0o) (l (o (q (a (k 25) jVg)) (q (a DTp jVT)))))))) (b 215 (b 211 (b 209 C2C (b 210 (l (o (q (a DAC AVs)) (q (a jVv AWd)))) (l (o (q (a (k 65) tZ)) (q (a (k (-66)) rI)))))) (b 213 (b 212 (l (o (q (a (k 29) jVg)) (q (a Dft jVT)))) (l (o (q (a (k 147) Zx)) (q (a (k (-148)) (v 5)))))) (b 214 (l H1n) (l (o (q (a (k 31) jVg)) (q (a EfC jVT))))))) (b 218 (b 216 (l Mfo) (b 217 (l (o (q (a (k 179) Zx)) (q (a (k (-180)) (v 5))))) (l (o (q (a (k 16) jVN)) (q (a CmU tG)))))) (b 220 (b 219 (l (o (q (a (k 37) jVg)) (q (a Eec jVT)))) (l (o (q (a (k 97) tZ)) (q (a (k (-98)) rI))))) (b 221 JXg (l (o (q (a (a H1o jVr) jVU)) (q (a (a H1p jVc) jVR))))))))))))
private theorem LR {c:Context} (h:known c (follow K2.get 55 false)):False:=
 Gap74.udp (jU 6427275 0x792fc1e80a55a7da424d0a0157) h (by decide+kernel)
private theorem Lg {c:Context} (h:known c (follow (follow K2.get 55 true) 4 false)):False:=
 Gap74.udp (jU 5315213 0x379860fb2d1f3e7a442608021d4) h (by decide+kernel)
private theorem Ln {c:Context} (h:known c (follow (follow (follow K2.get 55 true) 4 true) 35 false)):False:=
 Gap74.udp (uCC 0x8e4f02c4e3c7c4e1e89c54c282010f3a) h (by decide+kernel)
private theorem Lo {c:Context} (h:known c (follow (follow (follow (follow (follow K2.get 55 true) 4 true) 35 true) 48 false) 46 false)):False:=
 Gap74.udp (uFY 0x11e602c2763d13baa9913454619020087c72) h (by decide+kernel)
private theorem Lq {c:Context} (h:known c (follow (follow (follow (follow (follow (follow K2.get 55 true) 4 true) 35 true) 48 false) 46 true) 67 false)):False:=
 Gap74.udp (uA 0xad4450) h (by decide+kernel)
private theorem Ls {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow K2.get 55 true) 4 true) 35 true) 48 false) 46 true) 67 true) 68 false)):False:=
 Gap74.udp (uN2 0x7e4dc4101ee2cf1cf31692c858041453dbc4) h (by decide+kernel)
private def NT:=XO d (fun i=>[JA,JB,JC,JD,JF,JG,JE,JH].getD i JA) (fun i=>[(uEy),(uVh),((fun t=>jU (t%268435456) (t>>>28))),(uKh),(uBW),(uJe),(uCz),(uCq),(uA),(uDN),(uCc),(uMJ),(uBo),(s 5 8 19),(uBX),(uCI),(uG1),(uC2),(uUl),(uBv),(uFb),(uEv),(uE),(uG4),(uYd)].getD i (uEy)) (uEy) 7 3 5
private theorem Lw {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow K2.get 55 true) 4 true) 35 true) 48 false) 46 true) 67 true) 68 true) 69 false)):False:=
 Gap74.udp (NT 0x169783b312334c23609729fc728429f08280be3d52233b1d20230c0890fed97462ea989af3e7c5c47112ca008b2420914710f801adfc94a0c5e202220230156f7880980323cb0b2fbc9151c210b2592f12c2000c4bc860af87004f5f3135393cbb7f5a53e2e082694a7e4117300c879190b89518982688217d3b150515253546666b5558283f2f8208e48e3cc12020a146160e0bd7595a5b5c6666b7483588e4062c0c62c689842204a4102305648124fde6061625f471b232a22c51ea7e7c69a23eb1a0ca044eb08082451e120bd13787561fbbaa859558380d4844f75f20432e705212737b7729852cb8f372274e2e2e24325832d838475f0e1947a83fc2b72d24604c89a3c2884648c91a4632e140805a48d1c17e206b0ffcbf9faded1d252a7c5e112262447897426405e90b32089217ca8c4092261e3ffe2246a3418826109835a1009c4887830914804a2f7da0ae3f1fef33e63dcba3326ebcf9f2e6349930063c918040b82f3261bbbe0504046c3a1e0c0b3324140c0c2a050a4546804cdea0fefb32854d0a2c432465c78f32584a90e246395f281633b4b105fe518062e18661c29ec10102083c2017b08070dac2ac409b5acdb1e20b5e703012900885ecad3f08f9c252310279ce37878839d9c1c5f6c260d50a14ca9c81caef80357edfb63fc73d94c024410b47a20fa7a69a01d96c06474e05c54bff59494ffc09089949494ac98ae788fc2809541c9d7c14959d478767e232fdf13253f8104d29503e1e1c20025c04584abc26159b942c5bf017b43906c0dc5120cc6e7211c0dcd1a35685111d01c7356f0810334301e0b97b4393668906b9386e68d1ab428c74071cd5bc2028cd0a85e2eb9e0fe900c18873e3c79f5604920109d1e11179fb45103f59639f2422f9d00d40904728228bb5e498544e220b3cbc1c7d09d9c8494448091e260f0f8e2431b41974a9bd8b3a582851200423ea028cd488522efdaa9a11012807c0a90f71e1cf872b93e109362cb615078e2431b41974aab06845932a582871200423ea04c0e5f) h (by decide+kernel)
private def iU:=XO d (fun i=>[JA,JB,JD,JI,JJ,JK,JL,JM,JN,JO,JP,JQ,JR,JS,JT,JU,JW,JX,JV,JY,JZ,Ja,Jb,Jc,Jd,Je,Jf,Jg,Jh,Ji,Jl,Jj,Jk,Jm,Jn,JH,Jo,Jp,Jq,Jr,Js,Jt].getD i JA) (fun i=>[(uCC),(uVz),(uVh),(uIa),((fun t=>jU (t%268435456) (t>>>28))),(uZv),(uHq),(uAe),(uZx),(uA),(uF6),(uN9),(uAW),(uDu),(uEM),(uCd),(uDN),(uP2),(uQS),(uUs),(uQF),(uUv),(uA0),(uK),(uI),(uBS),(uSU),(uE),(uAF),(uAO),(s 6 8 12),(uMK),(uGZ),(uA7),(uYx),(uBT),(uHS),(uUo),(uIH),(uYP),(uDg),(uEl),(uLh),(uCj),(uB),(uBx),(uGa),(s 6 8 13),(uZ2),(uVa),(uYq),(s 7 9 7),(uaj),(uMW),(uZp),(uBe),(uYS),(uEm),(s 8 9 2),(s 7 8 7),(uVq),(uVn),(uHF),(uAS),(uEu),(s 8 10 7),(uJc),(uGm),(uJe),(uJw),(uDO),(uSp),(uM9)].getD i (uCC)) (uCC) 8 6 7
private theorem Lx {c:Context} (h:known c (follow (follow (follow (follow (follow (follow (follow (follow K2.get 55 true) 4 true) 35 true) 48 false) 46 true) 67 true) 68 true) 69 true)):False:=
 Gap74.udp (d 36 (uCC 0x8924f02c523c7c4dfe1e4e2a614111f3a) (d 45 (uVz 0x62c102d0ca00b48aed85a2a5915a31161644248fb1b2) (d 47 (uVh 0x7e28da9ab061ede2d231ee3c39f0e568df0c49b165b) (d 78 JA (d 74 (d 77 (d 49 (uIa 0x2cbbebeab003c7ea4bb9ce1e5c12d96420089e2) (jU 7410331 0x17f05971f47c17158007a2eea22e0bb9ce1e17042d96420089e2)) (d 79 (d 49 JB (d 103 (uZv 0x277c3dbf56947c5c102694a361a3c22e60190f2321712978446) (d 85 (uHq 0x2a39f9fbf56491c6c5c0807d343e8d8408b8c00d2290b8492f042) (d 90 JD (d 96 (uAe 0xbeb9fbd1f9f160b129316c4c782dce71fa4e5c1991ebc3a) (d 104 (d 105 (iU 0xd4140a1ac3000fc74bc9700c04171e3cfb30641188102cc10e148be3004eff3fc1e4723b04f0826085c9e0e3261a1284e236fcbbfbecb1f60a227cf3c6f8792c204724c04181a65e4e4190af42e0a80309f00fa3dfd787c576173fc73d941711a10c42f32cbe1488e09) (d 97 (uAW 0x40f13840091) (d 108 (uDu 0x17d5cfcba78fc581611505990781671c73c91d40c623e5f072) (d 109 (d 110 (d 111 (jU 8524569 0x21d0ffa752a1ff048826a54a86fc1e47c30216741935e14a8cc45a) (d 112 (jU 4231957 0xf12d5731190273347133c400f61b98bd6be) (d 106 (iU 0x71412fad48b08146fb91ccfa9267467b020c7783b17c28143bad1f02ecfc815fc38732acf820a255001448c3c2609de4f47b40c2583a27a00185f908e8c8a8f83ff86198a8c029582020518583613be976cba7898af9ce3695e3f88a92b803e6b8a050223a3e0ffe18662a4294158808146180e84ef23964f6818a23a8c674914a0215a8ce5808136281484e82081190fe0519ee8783b8f82dac3a288e108592c9789610006258ff045f071801446c543209dd8f2140a17cf47b3e1f524ce8cf60418f030960e89e800617e4a45ab3e479fc625803f8c6c2da0b641fc500a136281584e423ac927bf67174fa059ab82c7d15c849492b801190e1a2147d209048c4a22108a20a96e322814088a8f82bf8062e18662a42958202e57bf15427fbd2fa286c26064535551308018c08a42692f8390388d4c86c13af9dc291f7ecd734a3f8102694a37078708067011682f0e401614ef0763e96ac74a2310132d2d2c6c90f100192c7f08bc398028898a862138a050221a7a395fea78fcc511d4633a48a5010ad4ce581213ef8f63f7eceb9b2c31b170a27ec3c91720239a11485e05e4f41892eea7127e3cf871da67ed98978d93a8c669b8274227aebe40b08f76127bf67170f9e8166ae0b1f457212524ae0046438a05100e3008cbe8ca284080fefd9c5c3e7a059ab82c7d1403212524be100eefd9f43e7a059ab82c7d14032c524be0f0effd12bf218f171ff1e7d9a0b844450a2171c6f280e336221704e4f) (iU 0xf2723c1dcf111e2fe7e601dc63614030196321c00a136261304ef4140a1f8ec7f4020504709e21e5fa7e98063e10858ab0e0050a30f08c278327e86c92eb3f319a814284f24f24fc4f61208e049e4780df81700414d898761394915e87e1b3dfaf90fc76f00dd912259106c611d80ab40c590ec123d0040cd8b07e13c0c3d83a27a00185f90d3244f7e9f8a22a007e8a2b4a9632a08c37a200288d8b05e13c143d1c3c1a327c1a422a1a80307b883431aa91410187792bc9f17c98f9807718d8500c064046478284d8984c138a0503a4a3e043af86198a90a560808146160d84e4817e97ec7c8a7ea2a16c23042243aa0808c9058c0088908d28be4364104362e2004e27e8161f1fd3cc3e2384078468461e118028b9088e0260102282308e056c5e2412126322384e871d5268262104ac081ce21)))) (d 120 (jU 4231960 0x2e4e70ab9828f893d103c1793c4074a081f31789e) (d 131 JP (d 132 (d 133 (uMK 0x3ebf4e7f8bcb51846e132dba61706623cbc3a) (d 130 (iU 0xbe7318c409d49ed27e35df0e84f870e62db020645b0c39709645b214c81448c5c3809de50e5d245d751f9ee38732df0e1ccb741519c3c512643320ad17863e9c5f092bae84a0304128d1ad0c100018687e46703881466c543109e2420488b623d00061de28141aa22d08348012879c96c48424f17e89c918d862181fc43801026e382109c5028351278bf44e48c6c310c8288f0409b8d078271173e9048246251108451054b786398c61c208628840e0f034326c828880a09160f20ee04df29f3c6308f518139321e061461a1004e5a21) (d 134 (uN9 0xaa7e3b3eccb50a2c432465c78f32584a92224722f94) (d 115 (iU 0x792fa24b6fa3d61d14470842c964bc4b0800312c7f822f838c00a2362a1984e281443a352bebad87b8c234f0c332b80e2f0b60b88006146261484f248a3ea4d00940ff2d24ccad87b0b3f013b0b0b352f0001070f00081712590f090038d18c87813a060c510e21c5881cbbc444dd3a27a00185fc2c7dd233328a101cb7c3c65bba27a00185fc2c55b41a2c025442241a2a1a8034bfa490bf9f3c6308f518138a1887818518683e138fa3d61d14470842c964bc4b0800312e45822f8390288d8a060139ca8c397d108d09c9d4fd27e6c3fe3c4761ff1e3d97c8183e630852f124598ba60028cd8c07813c92289a281449a503f9fe4354787d287c5c10134a3086c07845cc03388c83e4a90d8640e226381e84e81631843887162072ef1155388ccca284072df31332824d04c420904a80a16ea62c12803ace281424bd0ef61e311c448c6cac500297010ce2f8550184d8b056139cc4a674c47bd5874511c26c4515a36aa80b0c7545f0d201046c583109c50288b460cc1f73e7f4fab87cbe54e835acacab6ac0fba9108a244918f503357e34804bbc4f4084c392b0042bc0061371c0f84f025c452489a927b148e3a23c8a831e459048905068549252a08b50a10568140a198c2180b00422128c082d55f2e27cfe90fd787427c38732d802078bc00859685e2801048c583309d0d844dee16c96e4209048c637158cc0814a9802653cf628b4aa1feeacba2fb6228ad1b555c18e57c008236221484e7a83010a5133388c8c96488484848aa80f28fcbee5f38f4084c392b0042211e0d27e731410527c840e084281a193a88a0a09144008137880e749f687d9ba0566ab02d50248458c55842978a05042fefcf18c23d4604e28621e061461a0f84fe7f68776f04eed3be839328be061361a1004e2ccda12e1a664a9223a00a24e60c2cdc5741104824322140a20ca3e5f) (d 148 (uZ2 0xbf433f3f2a3a1fa05c2484c5d4131705da69a0fa89a1701942362f05a) (jU 7410460 0x7f3fdcf87d287c5c10134a3086c07845cc03388c83c4a5486c32)))))) (d 148 (jU 7410456 0x9f431f5351f87c2c131284c4d8262e09b9ce0fd242c5c198478bc3a) (d 149 (iU 0xf29a4bbfaa6f75df87ecb910da84dd79f3e881a72617304a9191c954a1b33e81c84c603f09d57adf6bd6de89020568225cad100c52d022c5f02c82863e588bf6b8fbbe80cf9e4fe380d6843168922b800c236221584ebe904b8fe55afb29cc3f71711cc8d3c7c7c88e4cc8c0c094f88e22242c624681c86c5c3f09e6168bf236dfedbf1e23b2e6c59b1c9cb909862c4893273c5f680e3362c1c04f329a2af5bed7abbb40a5a9a3224cb024342980428aa1222f8542fcd154b811fb5f71c09b34d14d13d1c34452c025c1846c482a09c517f0f8b0e64398be2621fb841005e26262840fa04c02e5009af400815d1c5e824d820a4c684b09e5c2fe628dde647cb0b8dc23ad1e45f25f25f48039644eab03893388f11693596263410537302484e3eafe9e90f4da02a696826224cb04a816811a2488be158be19) (d 151 (jU 9474969 0x13f40b23fa3cc1f11c201e11a1183c230050b9088e0260102282308e056c2f12) (d 121 (d 155 (d 156 (iU 0x9d0c5333e6b2c2d8d264929296962aa0f2b11d0be8bd0208dca86213cf27c80438c4c88a126072ee3f621faee88f87fa038620821a8884a0216e0c236241584f9499ded6426719a4c9a5a5ad27959e5fb158def4082372a1784e07) (d 159 (uGa 0x4021b421c438b1) (d 160 (d 161 (iU 0x5110053d050493412741067c5028a35217d4aa678c85fa02c0908306348835a102055c684013df152a07221c85f0c14151a34eb2308840814344b830cdc986013978b9be67a53ac7e30a0deb702d090820c53848cbd2a99e329fc54002420c18d220d684081571a1004ff08089f10fae31848618e62078621e0a147201284fc044fd48f0c30f8602389a006157180f04fc22a8fb9cf66aca8f51814081adc806147201204e4aeaf7818184dd6ca0fe606137160e04e3f978fbbe80cf9e4fe380d6843081a248be0c236201504e3f97ebbe80cf9a4fa3866822881a248be0c236201404e15) (d 166 (jU 6364052 0xfe037d2f5038b61e39ec9022c400828a42c61bc4) (d 167 (d 168 (d 169 (jU 4232074 0x741f970873306e15c5ba) (d 170 (jU 6363922 0x1f857fd77503c3fd01c313d30110920410b7) (jU 6364044 0xfcac9d0182c67e01a008589f))) (d 170 (jU 5280522 0x7d2eedf87e13290c886b) (d 171 (d 172 (uN9 0xe37f0f5776814b534644996048685300851542445f) Jb) (d 173 (jU 6364056 0xbe4fdce9e0fc581611505990781671c73c91d40c608f85f072) (d 174 (iU 0xbeb03f954ef629cc1fb8b8473234f1f1f22393323030253e11c444858c48d0390dcb88013d8ad17e46f4fdb7e3c4765cd8b36393972130c5891264e78bed01c66c583809ec8bbd2fe7eaeed0296a68c8932c090d0a6010a2a8488be150bee6b00fed75f278ba9938992bf3cf482643e8f11d2270997838c98806413fd5f9be887a6d01534b4131126582540b408d12442f856d7d78f0febc9f9a9ef0aa311c448c647894200a23b4ad2f101026c5c3309dd1603f275ea7cd79ce1b4471c56a446a061130d08c271f57f9f27c3a1e61e067168919d8601700110b51945f0609b160cc2790580fc13da2ff6b070719220729092108184ae342409c4faeff1d653dc87e9bc3fe8845abd0731c4e6760a744003132f4b62723b0103e69ec03f9563e6d60e2e11cc8d3c7c7c88e4cc8c0c094f847111216312340e4372e1e84e3eaf9ced07d0bf44895a084b95a2018a5a4c2f81640c337241884e19) (d 179 (d 176 (jU 9474841 0x67d03cb7f3edb987c5b0a0f0bd0bc3c2f00717a916c06c1105d05e16c0dd8bc13) (d 95 (iU 0x5a2d4e8b75c1b6e88c85bb5e1a6f584c13cdf8928e2644086fdcd8881140a1f491e9e6fdc1f0e0041735b901771d74582500759f0cf22f07c8e414f047143f174052108c822e0a1371c1384e7f65ce2c87c1fa62dcd26208622487fc4590e0c237201604ecb80c1611d4f8cb5af887d01463090c31cc40f0c43c1428e442709dcd8475be2855ab5d887211d07f05468d3ac8c22102148870619b920c0275c611d4f89733e27e590f2dc7008b3158542c618e62482da2981428e4c3309efc494713220437e4c44e37e0437ee5ad7ea44050c30f8602389a0061571a1004e305fb1ed90f6cdb76c08b1087148bfe436385960a3471e1704ee36cb7482fc45c7f3220437e4945a37e0437f706db95d2ed7869bd5f2fcfe1f341faca2b499228a6922a818c0fd630be0e4082372a1784e45c6837e0437e80b3d07adc1fbcc4b8b0ea319ca3639288e917c274081372a1884eca60b53f41ef6b21338cd2658e39a492b3ca44758de94082372a1904e6f8370ffa79b8ae3606c72c9c70e3e23f29b8c38479b96f40e337241b84e451df9fed87c3a1f46f7e3fd18e86c56b3a2d1bd1d8ec76c531fb40de61247d896fa6f8fe8625b4fc056fd48f0c30f8602389a006157180f04e23160fffea97998b5828a88e4865a3a3a625622a45c1fb8ce4819b6ec26153f4876c87f500b28c821846123e90e06037201404e4d) (iU 0x5a2dd6ab65c1b70c8c85c4408a050b2bef271460c0a20870a820202a8060571a1184ff1fe73cb81e628fe314c09608c4113e0a1371c1304e6862802bae7147b10e4396206b9e6061cdfa1e8e7425018209468d68608002a0fc867080a337281904ec2e227ee7fa1e514e983f9c6709d0150c6729c6719cd32c45310c921c4710384e54837e2412637302604e15))) (jU 7445400 0x5fc2fbfd9a9c132ee0ecd42f691951a3445c931f055166a64e89f24))))))) (d 170 (jU 6364056 0xbecfd7e9e0fc581611505990781671c73c91d40c608f85f072) (jU 7410580 0x9f958d03c3c3e84e260318988064244a84e4eb06c2a))))) (iU 0x8c85c4408a050fa3f978fcbe00cf9e4fe380d684308189e92c0c236201504fd703030d150928073be09)))) (d 159 (jU 6366104 0x5f73f23d1e71602c10a416310780b1c3871e2439406191ac0e2) (jU 8493978 0x13f7133b30b87ec583f1382c041850a270c087108862c84e18b1a5588c2))) (iU 0x2fa7c8c85c4408a050fa3f97edbe288b821fa28ad2e2063a018230be0e40c2362a1704ebf97daee61fd8989ad8287e62626cab6220e328416062e2242c22c40e436301f04f7c7cfbbabbc3e2c1625098b6098f05b9ce0fd270b83308f178740c226301d84ea20d))))))))) (jU 7410459 0x5cbf8727131250f8b8202694a1f9045cc0321e4642e25227098d813))))) (uVq 0xa3f7f5d8fb2c7c5c2889b2cb1ba1e48b9011c8988a42e32c9446c9c50))))))) (uVn 0x5dbf89e624af8b82134a57e4117300c879190b89489c27b13))) (d 12 (uA 0xbc404c) (d 77 (d 49 (uHF 0xe3e27edab9645c824e4e152b39c867c010d727071db3c8c9f7162) (uAS 0xefd26cc1f41da7c082001da89889c1dcf23d04964c10cb39127d0a2)) (d 90 (iU 0x18a5dbe0fc57c5117041fa28ad2e2063ae08c17c1c400611b960c027313ea445028c62fb1cc0bf4fafd2fd12256824b95a2018a5a0c597c0b209a27463cb2512ce5504ce8fa3cf3f7cfc52816068cec499a5438410fac3078e2194c9141020cf83b24413e6fec3fe8f101418306303040c3d0000a157221484e53fe31df81663e706b0e89621d249502fa0a040c237241684f1b07708084848c0617f79acbc887217c57054c15209469d646029a102050513e16b5ef2c944aa82453fc8f9e1fbe2bca0581a33b126504821c1426e482909d817cb9f5e95a128f8b04b45c5800660110b32178741442f8ec830e9be8c7be73d041550d445448912c0d122011c990213c1030cdcb06e13e49661fcf9667057ce706d0af07f115215c01444e3c2809d5412b9f3f41f15e502c0d19d893282410e0a137241284e3c59bc43c1f0fc52816068cec499a510e0a137261404e40140c008324c88a040941e55dc4c4f95c4c91028c4c40fc8912c944cb0c3918098237b1c40e3362c1d04e21f563970a831c8084c276240c40e0a31) (d 49 JB (d 202 (d 200 (d 96 (d 20 Jp (d 20 Jq (jU 6364048 0x22b3f7e77a19098898613d30107e286087))) (d 70 (uK 0x83b840424246) (d 125 (d 95 (d 203 (d 105 (d 20 (jU 7478168 0x1b3f9fbe17e42fc8888889c8203f3131363591205184409412162142) (d 20 (jU 6364048 0x6cfdf81643e11c2cd5c118fa2806424a485f) (jU 5282706 0x161e788ef91f0bf2816068cec499412087))) (d 97 (uAW 0x40f13840091) (d 108 (iU 0x198f1cadfdfe28cf8094162225848960b0984c26351801500730284442b07223970fc27637f7fdf11c9be39f851e0d289187c50e3cf973e1d60e09fc98307f049030cdcc87e13ae08fa3497f932b1e43044244c46226227113939390f1aa11912119991784049e88408befd3a4c44e37e0437e09) (d 110 (iU 0x3a14285df96e5d57a0993202ef8f1e7481504488047e64084f041835f061e5ff38e8b02984c62246361588001cc8784824a0509b170bc277238a097d6a45840a37de053fa7edfefa5fa241815a092e568806296932f81641446ed579fb7c67a21e847054d2d04c4499609502d02344910be17b5f1a0d) (iU 0x1e0eed3fef80bb97915c1c1c64ac7c081424a800512b8f0a427140a20d28974fafd3b4caa55ab560dd52d0ee2c8bafa9e7e5fbde85fa241815a084b95a2018a5a4c2f81640c337261984e5f27f8d78fcde1721c462f88c91ea23011cc59b0be232018c5118e21f2c9b012410337302404fb4f11f235efe6f519e04a1644962496162626266a600a11c01f982889085f0721b9710827d06d8745f13cda4e7f3fa08481760c103e3cfb120400030e19f0607e101866e5c3c09ca37f89f7f9fd0424298304128d1ad0c10000c68a703882d6bca21f88fbf27fa3d017042814172905c0b9a3469d22354031411d85f02c81c66e644209eb0b3b0e57ccf36fcaeb887b42fda208320aada0b32e2b9ae01a82968802035a008c617c040931b9712827d909f0657cfccfdbf215ec24641da4101fd8d8d909dac8a015921b24617d04ad0390dcc08a138f90ec77df95e887a11c1534b4131126582540b408d12442f862d7eb1ed91dfbf95ea33e0250588896122582c2613098d46005401cc0a1110ac1c88e5c4109f41ae3a2fd36a79fc5e821205d83040f8f3ec4810000c3867c181f840619b970e82728bfe31dfe2f41090a60c104a346b430400031a29c0e20b5af2887e29efd9fe3f405c10a0505ca41702e68d1a7488d500c5047617c0b20719b9910827d321644988008881923ea1c0cfcfdbfff5c87b45fb441064155b41665c5735c035052d100406b40118c5f01024c6c5c4909f5427c181fb3f3f43c857b091907690407f636364276b228056486c9185f412b40e437302284ef99da8f7fff487a2382a696826224cb04a816811a2488be178bf9e7b4a8f7fff533c0942c892c492c2c4c4c4cd4c0144700fcc1444845f0721b170fc27074cafcbf876759714684748ca8d1aa4389540b9c0fe36811800485b40a337301c84fa0d1144e5fefe1fa7e9f882c2e09008012e254b85c623118aac182b5204c5611c211ca441b10414dcd89c13e9152587daf5579622cc3083c73d92080030c33c103f101446e583209ca25f93f7f4fd0424298304128d1ad0c10000c68a703882d6bc921f9fefc7cff7d4ce09459b0413b2413b164c99307a83c0288c046a4508bc1c84c604509dfdfdff6093f7fce7e01f1038340f9681f01f244895e04787e44fe1fb068482066c644409e3668ab9a765ccfb6fe9d721ed17ed104190556d0599715cd700d414b440101ad0046317c040931b1712427ce09f0665cfecfc5f215ec24641da4101fd8d8d909dac8a015921b24617d04ad0390dcc08a1389faf67fbfa7b90fd17fa2116af41cc71399d829d1000c4cbd058ec4e4760207cd3ae2242abf9b933c8911c104a346b430400031a23917c0b1401647f33f7f4a37a0c413084c1a51804e141821e0c247201484eff97723a98d458f0a4827e54262f3ca952a0f34c6c2e42cb88d50810f91c410426342204e5234ffbf82f22b83838c958905810284960a2571c1384fa7fbecbc15fc38732ac90b122560a247181104fa7fbe672c87c804b2411a22c50a34c0240858a25608247281804e53))))) (jU 6364049 0x96cfdf81643e11c2cd5c118fa2b90929215c0)) (iU 0xdd0a0514a3b9d7e388d787da1f03c567205e9a68d8449802b7810a21010781594df910c10325322284f7cfe7f47e2f85c5fe2cc989c312bc78f6e8404e5804c88c11221102794ab31c410337362384f4207)) Jo))) (iU 0xdd0a0514b332b4207)) (iU 0x17e9ddd0a0514aec9df97e448507e08251a35a18200018d44642f81640c337281904eec9df96f41090a60c104a346b430400031a883f816415b5f4209))))))))))) h (by decide+kernel)
private theorem M5 {c:Context} (h:known c (follow (follow (follow (follow K2.get 55 true) 4 true) 35 true) 48 true)):False:=
 Gap74.udp (d 46 (uaA 0x62c102d0ca00b48aedaaa5915a31161644248fb1b2) (uKj 0x6c9a10fb12c3f39c5d4ace16042951c13)) h (by decide+kernel)
theorem SZV {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9:ℤ}
 (r0:AFD x8 MD KW)
 (r1:AC6 MD LH)
 (r2:sX MD LH)
 (r3:Avo Mq MD Nb)
 (r4:Af3 Mq MD Nb)
 (r5:0<=NJ)
 (r6:AWr NJ Nb LH x8)
 (r7:bZx NJ Nb LH x8)
 (r8:AC6 NJ Kp)
 (r9:sX NJ Kp)
 (NG:0<=Ms)
 (NZ:AWr Ms Nb LH x8)
 (OI:bZx Ms Nb LH x8)
 (OZ:AC6 Ms KN)
 (Pc:sX Ms KN)
 (Nu:AGY x8 La)
 (Qg:ABR x8 La)
 (OP:BC2 x2 x3 Ku)
 (LQ:CeH x2 x3 LS)
 (Oc:AtU KV PK LU)
 (Ot:D5i MD x8 KW)
 (O6:0<=x8)
 (PM:0<=MI)
 (Oo:Ar3 x8 MI Lr OV)
 (Pr:AUk x8 MI Lr OV)
 (PN:AFD Nb Lr KV)
 (VR:ABe Nb Lr KV)
 (UW:AN7 LH MU)
 (Qo:WB MJ Mq)
 (PT:APf OV)
 (My:0<=O9)
 (TS:ARH Lr x9 x0)
 (NA:AXK Lr x9 x0)
 (Vo:AFD x1 x9 KL)
 (Vg:ABe x1 x9 KL)
 (WK:BD7 Nb MD LH x8 x2)
 (yk:ELh Nb MD LH x8 x2)
 (VH:ASh Lr KV x8 x2 Kp x1)
 (Sj:0<=KV)
 (XZ:ASh Lr KV x8 x2 KN x1)
 (Tw:Ap2 x5 MU x8 x2)
 (Rk:AyP x5 MU x8 x2)
 (RC:Acp x4 Lr KV x3 x8 x2)
 (Sl:Af4 x4 Lr KV x3 x8 x2)
 (PZ:Abo x7 Lr KV PK x8 x2)
 (Oe:Aa4 x6 x5)
 (Rb:ATp x5 x6)
 (TM:ALU x4 x7 x6)
 (St:ALU x6 x4 x7)
 (Sx:ATp KL O9)
 (r50:iX KV KL)
 (r51:WB KV KL)
 (ZM:iX OV x0)
 (r53:WB OV x0)
 (Yh:Bbf MJ NP Lr)
 (Vh:CYJ NP MJ Lr)
 (Ux:iX PK O9)
 (r57:WB PK O9)
 (Zy:CYM MU NP x8 x9 Lr La)
 (ZF:0<=2*MU+(-1)*NP+x8+x9+Nk)
 (Wi:0<=3*MU+(-2)*x8+8*La+2*Nk)
 (r61:0<=3*MU+(-1)*MJ+(-2)*x8+(-1)*x9+6*La+Nk)
 (lS:0<=4*MU+(-1)*MJ+x8+2*La+2*Nk)
 (r63:BT9 x2 x3 Ku)
 (r64:0<=(-2)*x3+(-8)*LS+Nk)
 (r65:A2s KV PK LU)
 (r66:0<=-1+(-2)*MU+NP+(-1)*x9+(-2)*La+(-1)*Nk)
 (yU:oW La)
 (iW:oW LS)
 (kQ:BNr MD LH)
 (oL:vL Kp)
 (r71:BAI LH)
 (r72:BA7 KW)
 (r73:AOl Ku)
 (qJ:vL KN)
 (Zt:CSw KW)
 (lG:A3c x1)
 (r77:vL LU)
 (wB:oW x9)
 (r79:D56 x2)
 (lF:CSp x5)
 (r81:HpF Mq)
 (zO:Dq3 MU)
 (r83:CAH LH)
 (r84:Azm x8)
 (r85:A3c Ku)
 (r86:(0<=-32+(-1)*x3\/0<=31+x3))
 (r87:FPU MJ)
 (r88:(0<=-44+(-1)*Nk\/0<=43+Nk))
 (r89:Crr LH)
 (r90:Aag LS)
 (r91:CNs LH)
 (r92:Ho7 x2 x3 LS)
 (r93:(0<=-50+(-1)*Nk\/0<=49+Nk))
 (r94:FPL MD)
 (r95:vL La)
 (r96:AOl LU)
 (r97:A3c LS)
 (r98:(0<=67+(-1)*x5\/0<=-68+x5))
 (r99:FzA NP)
 (AEd:ELq x7)
 (AUs:CH7 KV)
 (Adu:(0<=-2+x2+x8+(-1)*x9+LH+(-1)*La+KV+Lr+(-1)*Nb\/0<=1+(-1)*x2+(-1)*x8+x9+(-1)*LH+La+(-1)*KV+(-1)*Lr+Nb))
 (AeV:CD8 LH)
 (AZq:HpK KW)
 (Af7:Bkc Ku)
 (Ajv:BAI x8)
 (AcF:D53 x1)
 (AmX:Aag LU)
 (Ak5:(0<=-23+(-1)*x2\/0<=22+x2))
 (AcP:FPV x1)
 (Am3:(0<=131+(-1)*Mq\/0<=-132+Mq))
 (AeJ:FzI x5)
 (AlZ:CSp KV)
 (Ar8:BXh LS)
 (Ar9:Fyr x2 x3 LS)
 (Agm:(0<=2+(-1)*x2+x3+8*LS\/0<=-3+x2+(-1)*x3+(-8)*LS))
 (AuN:(0<=96+(-1)*MU\/0<=-97+MU))
 (Atd:(0<=-48+(-1)*KW\/0<=47+KW))
 (AuO:(0<=-47+(-1)*KW\/0<=46+KW))
 (ArY:CH7 Ku)
 (A4U:vL x9)
 (A7h:FzK x7)
 (BDD:FzK LH)
 (BDE:(0<=-128+(-1)*Nk\/0<=127+Nk))
 (BDF:AOl La)
 (BFQ:FPV LH)
 (BFR:(0<=72+(-1)*NP\/0<=-73+NP))
 (BFS:Aag La)
 (BHe:(0<=-137+(-1)*Nk\/0<=136+Nk))
 (BKV:FzE MU)
 (BKW:BgE LS)
 (BKX:(0<=53+(-1)*x7\/0<=-54+x7))
 (BHf:CNs Ku)
 (BHg:(0<=101+(-1)*MD\/0<=-102+MD))
 (BKY:DHM KV)
 (BMv:D52 KV)
 (BMw:(0<=-50+(-1)*KW\/0<=49+KW))
 (BMx:(0<=-52+(-1)*KW\/0<=51+KW))
 (BPq:(0<=101+(-1)*x5\/0<=-102+x5))
 (BPr:(0<=-104+(-1)*x3\/0<=103+x3))
 (BSw:(0<=-51+(-1)*KW\/0<=50+KW))
 (BV4:(0<=-136+(-1)*Nk\/0<=135+Nk))
 (BZs:(0<=105+(-1)*MU\/0<=-106+MU))
 (BeH:Gk6 x2 x3 LS)
 (Biu:(0<=78+(-1)*NP\/0<=-79+NP))
 (Bnq:(0<=52+(-1)*LH\/0<=-53+LH))
 (Bnr:(0<=53+(-1)*LH\/0<=-54+LH))
 (Bns:Azm LU)
 (BtI:(0<=128+(-1)*x5\/0<=-129+x5))
 (BtJ:(0<=-61+(-1)*KW\/0<=60+KW))
 (BtK:Bkc LS)
 (B7C:(0<=130+(-1)*MU\/0<=-131+MU))
 (B7D:(0<=-168+(-1)*Nk\/0<=167+Nk))
 (CE9:DR5 Ku)
 (CFA:(0<=-138+(-1)*x3\/0<=137+x3))
 (CFB:Eck KV)
 (CFD:(0<=-174+(-1)*Nk\/0<=173+Nk))
 (CPA:(0<=97+(-1)*NP\/0<=-98+NP))
 (CFE:BAI LU)
 (CPB:(0<=-80+(-1)*KW\/0<=79+KW))
 (CFF:(0<=240+(-1)*MJ\/0<=-241+MJ))
 (CPC:(0<=120+(-1)*NP\/0<=-121+NP))
 (CPD:(0<=240+(-1)*Mq\/0<=-241+Mq))
 (CFG:(0<=161+(-1)*MD\/0<=-162+MD))
 (CPE:Fy2 KL)
 (CPF:CAH LS)
 (CFH:(0<=-217+(-1)*Nk\/0<=216+Nk))
 (CFI:(0<=87+(-1)*Nb\/0<=-88+Nb))
 (CPG:HpG LH)
 (CPH:A3c LU)
 (CPI:CH7 LS)
 (CPJ:Eck Ku)
 (CPK:Byz LU)
 (CZ1:(0<=224+(-1)*x5\/0<=-225+x5))
 (CZ2:(0<=225+(-1)*MU\/0<=-226+MU))
 (CZ3:C8m LS)
 (CZ4:(0<=226+(-1)*MU\/0<=-227+MU))
 (CZ5:D5z Ku)
 (CZ6:(0<=-57+(-1)*x2\/0<=56+x2))
 (CZ7:HpU Ku)
 (CZ8:(0<=229+(-1)*MU\/0<=-230+MU))
 (CZ9:(0<=229+(-1)*MD\/0<=-230+MD))
 (CaA:(0<=57+(-1)*KL\/0<=-58+KL))
 (C2a:(0<=-51+(-1)*LU+KV\/0<=50+LU+(-1)*KV))
 (C2b:(0<=348+(-1)*Mq\/0<=-349+Mq))
 (DJp:(0<=116+(-1)*LH\/0<=-117+LH))
 (DJq:(0<=175+(-1)*NP\/0<=-176+NP))
 (DJr:(0<=-235+(-1)*x3\/0<=234+x3))
 (DJs:(0<=351+(-1)*Mq\/0<=-352+Mq))
 (DJt:(0<=176+(-1)*NP\/0<=-177+NP))
 (DJu:(0<=-1+x2+(-1)*x3+(-2)*LS+(-3)*Ku\/0<=(-1)*x2+x3+2*LS+3*Ku))
 (DJv:FzL KL)
 (DJw:(0<=5+(-1)*x2+x3+8*LS\/0<=-6+x2+(-1)*x3+(-8)*LS))
 (DJx:CSo LS)
 (DJy:BXh LU)
 (DJz:(0<=(-1)*x0+(-1)*x2+(-1)*x9+(-1)*KW+Kp+(-1)*KV+(-1)*MD+Nb\/0<=-1+x0+x2+x9+KW+(-1)*Kp+KV+MD+(-1)*Nb))
 (DJ0:GlC KW)
 (DJ1:BnK LH)
 (DJ2:BAI Ku)
 (DJ3:Aag KN)
 (DJ4:FPM KW)
 (DgV:HpX KW)
 (DgW:(0<=-28+(-1)*KW\/0<=27+KW))
 (DgX:CD8 Ku)
 (DgY:(0<=115+(-1)*x5\/0<=-116+x5))
 (DgZ:BnK LS)
 (Dga:DHM Ku)
 (Dgb:AOl KN)
 (Dgc:BNr NJ Kp)
 (Dgd:HpH LH)
 (Dge:Dq3 Ku)
 (D8t:(0<=147+(-1)*x5\/0<=-148+x5))
 (D8u:CD8 LS)
 (D8v:Ecl Ku)
 (D8w:(0<=81+(-1)*LH\/0<=-82+LH))
 (CPL:(0<=179+(-1)*x5\/0<=-180+x5))
 (D8x:Crr LS)
 (D8y:FPL Ku)
 (FWD:(0<=97+(-1)*LH\/0<=-98+LH))
 (FWE:Dq2 LS)
 (FWF:Exk KW LH La MD)
 :False:=by
 have r:present (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9) K2:=⟨⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,NG⟩,⟨NZ,OI⟩⟩⟩⟩,⟨⟨⟨OZ,⟨Pc,Nu⟩⟩,⟨⟨Qg,OP⟩,⟨LQ,Oc⟩⟩⟩,⟨⟨Ot,⟨O6,PM⟩⟩,⟨⟨Oo,Pr⟩,⟨PN,VR⟩⟩⟩⟩⟩,⟨⟨⟨⟨UW,⟨Qo,PT⟩⟩,⟨⟨My,TS⟩,⟨NA,Vo⟩⟩⟩,⟨⟨Vg,⟨WK,yk⟩⟩,⟨⟨VH,Sj⟩,⟨XZ,Tw⟩⟩⟩⟩,⟨⟨⟨Rk,⟨RC,Sl⟩⟩,⟨⟨PZ,Oe⟩,⟨Rb,TM⟩⟩⟩,⟨⟨St,⟨Sx,r50⟩⟩,⟨⟨r51,ZM⟩,⟨r53,Yh⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Vh,⟨Ux,r57⟩⟩,⟨⟨Zy,ZF⟩,⟨Wi,r61⟩⟩⟩,⟨⟨lS,⟨r63,r64⟩⟩,⟨⟨r65,r66⟩,⟨yU,iW⟩⟩⟩⟩,⟨⟨⟨kQ,⟨oL,r71⟩⟩,⟨⟨r72,r73⟩,⟨qJ,Zt⟩⟩⟩,⟨⟨lG,⟨r77,wB⟩⟩,⟨⟨r79,lF⟩,⟨r81,zO⟩⟩⟩⟩⟩,⟨⟨⟨⟨r83,⟨r84,r85⟩⟩,⟨⟨r86,r87⟩,⟨r88,r89⟩⟩⟩,⟨⟨r90,⟨r91,r92⟩⟩,⟨⟨r93,r94⟩,⟨r95,r96⟩⟩⟩⟩,⟨⟨⟨r97,⟨r98,r99⟩⟩,⟨⟨AEd,AUs⟩,⟨Adu,AeV⟩⟩⟩,⟨⟨AZq,⟨Af7,Ajv⟩⟩,⟨⟨AcF,AmX⟩,⟨Ak5,AcP⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨Am3,⟨AeJ,AlZ⟩⟩,⟨Ar8,⟨Ar9,Agm⟩⟩⟩,⟨⟨AuN,⟨Atd,AuO⟩⟩,⟨⟨ArY,A4U⟩,⟨A7h,BDD⟩⟩⟩⟩,⟨⟨⟨BDE,⟨BDF,BFQ⟩⟩,⟨⟨BFR,BFS⟩,⟨BHe,BKV⟩⟩⟩,⟨⟨BKW,⟨BKX,BHf⟩⟩,⟨⟨BHg,BKY⟩,⟨BMv,BMw⟩⟩⟩⟩⟩,⟨⟨⟨⟨BMx,⟨BPq,BPr⟩⟩,⟨⟨BSw,BV4⟩,⟨BZs,BeH⟩⟩⟩,⟨⟨Biu,⟨Bnq,Bnr⟩⟩,⟨⟨Bns,BtI⟩,⟨BtJ,BtK⟩⟩⟩⟩,⟨⟨⟨B7C,⟨B7D,CE9⟩⟩,⟨⟨CFA,CFB⟩,⟨CFD,CPA⟩⟩⟩,⟨⟨CFE,⟨CPB,CFF⟩⟩,⟨⟨CPC,CPD⟩,⟨CFG,CPE⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨CPF,⟨CFH,CFI⟩⟩,⟨⟨CPG,CPH⟩,⟨CPI,CPJ⟩⟩⟩,⟨⟨CPK,⟨CZ1,CZ2⟩⟩,⟨⟨CZ3,CZ4⟩,⟨CZ5,CZ6⟩⟩⟩⟩,⟨⟨⟨CZ7,⟨CZ8,CZ9⟩⟩,⟨⟨CaA,C2a⟩,⟨C2b,DJp⟩⟩⟩,⟨⟨DJq,⟨DJr,DJs⟩⟩,⟨⟨DJt,DJu⟩,⟨DJv,DJw⟩⟩⟩⟩⟩,⟨⟨⟨⟨DJx,⟨DJy,DJz⟩⟩,⟨⟨DJ0,DJ1⟩,⟨DJ2,DJ3⟩⟩⟩,⟨⟨DJ4,⟨DgV,DgW⟩⟩,⟨⟨DgX,DgY⟩,⟨DgZ,Dga⟩⟩⟩⟩,⟨⟨⟨Dgb,⟨Dgc,Dgd⟩⟩,⟨⟨Dge,D8t⟩,⟨D8u,D8v⟩⟩⟩,⟨⟨D8w,⟨CPL,D8x⟩⟩,⟨⟨D8y,FWD⟩,⟨FWE,FWF⟩⟩⟩⟩⟩⟩⟩⟩
 exact (bk 55 LR (bk 4 Lg (bk 35 Ln (bk 48 (bk 46 Lo (bk 67 Lq (bk 68 Ls (bk 69 Lw Lx)))) M5)))) (load r)
private def kB:=XO d (fun i=>[Ju,Jv,Jw,Jx,Jy,Jz,J2,J0,J1,J3,J4,J5,J6,J7,J8,J9,JAA,JAB,JAC].getD i Ju) (fun i=>[((fun t=>jU (t%268435456) (t>>>28))),(uEM),(uaA),(uE0),(uC8),(uA),(uI),(uUq),(uPq),(uYN),(uCj),(uQm),(uJB),(uP1),(uEv),(uIo),(uAe),(uJw),(uQG),(uNx),(uCY),(uCd),(uPm),(uDO),(uBp),(uEN),(uCR),(s 5 8 20),(uAU),(uDi),(uG3),(uP0),(uZX),(uGD),(uW),(uJT),(uJX),(uIB),(uHk),(uAv),(uCz),(uAP),(uUk),(uMQ),(uVt),(uAu),(uBT),(uAW),(uOP),(uS3),(uEb),(uHh),(uBi),(uNV),(uE5),(uB),(uZ2),(uAR),(uaY),(uHW),(s 7 11 6),(uZA),(uEy),(s 8 11 3),(uZl),(uHf),(uEP),(uVa),(uSp),(uZC),(uVS),(uM9),(uIp),(uBl),(uGa),(uQw),(uQH),(s 8 12 7),(s 7 12 8),(s 8 12 6),(uBz),(uII),(uL),(uDp),(uFY),(uCG)].getD i ((fun t=>jU (t%268435456) (t>>>28)))) ((fun t=>jU (t%268435456) (t>>>28))) 8 5 7
theorem SZW {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri:ℤ}
 (r0:ELu x8 NJ KW)
 (r1:ABe x8 NJ KW)
 (r2:AC6 NJ LH)
 (r3:sX NJ LH)
 (r4:Avo Ms NJ OV)
 (r5:Af3 Ms NJ OV)
 (r6:0<=Lr)
 (r7:AWr Lr OV LH x8)
 (r8:bZx Lr OV LH x8)
 (r9:AC6 Lr KN)
 (NG:0<=NP)
 (NZ:CNw NP OV LH x8)
 (OI:Bvm NP OV LH x8)
 (OZ:AC6 NP La)
 (Pc:sX NP La)
 (Nu:Aa5 MJ Ku)
 (Qg:BnL MJ Ku)
 (OP:AGY x8 KV)
 (LQ:ABR x8 KV)
 (Oc:BC2 x2 x3 KL)
 (Ot:Aa5 x5 LS)
 (O6:CeH x2 x3 LU)
 (PM:AtU MI RG Kp)
 (Oo:FOu NJ x8 KW)
 (Pr:0<=x8)
 (PN:0<=MJ)
 (VR:Ar3 x8 MJ Nb O9)
 (UW:AUk x8 MJ Nb O9)
 (Qo:AFD OV Nb MI)
 (PT:ABe OV Nb MI)
 (My:sX NJ OV)
 (TS:AN7 LH MD)
 (NA:WB Mq Ms)
 (Vo:APf O9)
 (Vg:0<=Ri)
 (WK:ARH Nb x9 x0)
 (yk:AXK Nb x9 x0)
 (VH:AFD x1 x9 MU)
 (Sj:ABe x1 x9 MU)
 (XZ:BD7 OV NJ LH x8 x2)
 (Tw:ELh OV NJ LH x8 x2)
 (Rk:ASh Nb MI x8 x2 KN x1)
 (RC:0<=x3+MD)
 (Sl:ASh Nb MI x8 x2 La x1)
 (PZ:Ap2 x5 MD x8 x2)
 (Oe:AyP x5 MD x8 x2)
 (Rb:Acp x4 Nb MI x3 x8 x2)
 (TM:Af4 x4 Nb MI x3 x8 x2)
 (St:Abo x7 Nb MI RG x8 x2)
 (Sx:BLT x7 Nb MI RG x8 x2)
 (r50:Aa4 x6 x5)
 (r51:ATp x5 x6)
 (ZM:ALU x4 x7 x6)
 (r53:ALU x6 x4 x7)
 (Yh:(0<=(-1)*x8\/(0<=-2+x8\/(0<=-1+(-1)*MJ+4*Ku\/(0<=-1+MJ+(-4)*Ku\/(0<=MJ+(-2)*NJ\/0<=1+(-1)*NJ))))))
 (Vh:ATp MU Ri)
 (Ux:iX MI MU)
 (r57:WB MI MU)
 (Zy:iX O9 x0)
 (ZF:WB O9 x0)
 (Wi:Bbf Mq Nk Nb)
 (r61:CYJ Nk Mq Nb)
 (lS:iX RG Ri)
 (r63:WB RG Ri)
 (r64:CYM MD Nk x8 x9 Nb KV)
 (r65:0<=2*MD+(-1)*Nk+x8+x9+PK)
 (r66:0<=3*MD+(-2)*x8+8*KV+2*PK)
 (yU:0<=3*MD+(-1)*Mq+(-2)*x8+(-1)*x9+6*KV+PK)
 (iW:0<=4*MD+(-1)*Mq+x8+2*KV+2*PK)
 (kQ:BT9 x2 x3 KL)
 (oL:AuK x5 LS)
 (r71:0<=(-2)*x3+(-8)*LU+PK)
 (r72:A2s MI RG Kp)
 (r73:0<=-1+(-2)*MD+Nk+(-1)*x9+(-2)*KV+(-1)*PK)
 (qJ:oW KV)
 (Zt:BNr NJ LH)
 (lG:BAI LH)
 (r77:Aag LS)
 (wB:vL KN)
 (r79:vL LU)
 (lF:vL Kp)
 (r81:(0<=7+(-1)*Lr+2*KN\/0<=-8+Lr+(-2)*KN))
 (zO:vL Nb)
 (r83:vL KV)
 (r84:vL Ku)
 (r85:CSu x5)
 (r86:FPM KW)
 (r87:A3c KL)
 (r88:Ecl NJ)
 (r89:AOl Kp)
 (r90:Aag LU)
 (r91:oW Ku)
 (r92:(0<=1+(-1)*MJ+4*Ku\/0<=-2+MJ+(-4)*Ku))
 (r93:Exy OV)
 (r94:Dq3 LH)
 (r95:GlB x2)
 (r96:CAH LS)
 (r97:FzI Mq)
 (r98:(0<=-62+(-1)*x3\/0<=61+x3))
 (r99:Bkc KL)
 (AEd:A3c LU)
 (AUs:Eck LH)
 (Adu:ELq x1)
 (AeV:ELq x7)
 (AZq:CH7 MI)
 (Af7:(0<=6+(-1)*x2+x3+8*LU\/0<=-7+x2+(-1)*x3+(-8)*LU))
 (Ajv:CD8 KL)
 (AcF:(0<=-75+(-1)*x3\/0<=74+x3))
 (AmX:(0<=109+(-1)*Ms\/0<=-110+Ms))
 (Ak5:(0<=-36+(-1)*KW\/0<=35+KW))
 (AcP:CNs MU)
 (Am3:Aag Kp)
 (AeJ:CSu LS)
 (AlZ:(0<=-24+(-1)*x2\/0<=23+x2))
 (Ar8:Azm x8)
 (Ar9:vL x9)
 (Agm:FzM x5)
 (AuN:(0<=95+(-1)*MD\/0<=-96+MD))
 (Atd:BgE LU)
 (AuO:(0<=-2+KW+LH+(-1)*KV\/0<=1+(-1)*KW+(-1)*LH+KV))
 (ArY:BAI KL)
 (A4U:AOl LU)
 (A7h:BnK KL)
 (BDD:CD8 LS)
 (BDE:BXh LU)
 (BDF:FPU LH)
 (BFQ:CH7 KL)
 (BFR:Azm Kp)
 (BFS:D53 LS)
 (BHe:BnK LU)
 (BKV:DR5 KL)
 (BKW:BAI Kp)
 (BKX:ELp KL)
 (BHf:CD8 LU)
 (BHg:(0<=150+(-1)*x5\/0<=-151+x5))
 (BKY:(0<=14+(-1)*Lr+2*KN\/0<=-15+Lr+(-2)*KN))
 (BMv:(0<=-77+(-1)*KW\/0<=76+KW))
 (BMw:Dq3 KL)
 (BMx:CAH LU)
 (BPq:(0<=81+(-1)*LH\/0<=-82+LH))
 (BPr:Fy2 MI)
 (BSw:Dq6 KN)
 (BV4:(0<=-41+(-1)*x2\/0<=40+x2))
 (BZs:A3c Kp)
 (BeH:Fyr x2 x3 LU)
 (Biu:FPU LS)
 (Bnq:(0<=97+(-1)*x1\/0<=-98+x1))
 (Bnr:(0<=2+(-1)*x2+x3+8*LU\/0<=-3+x2+(-1)*x3+(-8)*LU))
 (Bns:Gk6 x2 x3 LU)
 (BtI:(0<=-1+(-1)*x3+(-2)*LU+KL+(-1)*MD\/0<=x3+2*LU+(-1)*KL+MD))
 (BtJ:(0<=194+(-1)*MD\/0<=-195+MD))
 (BtK:(0<=-195+(-1)*x3\/0<=194+x3))
 (B7C:(0<=96+(-1)*x7\/0<=-97+x7))
 (B7D:FzK MU)
 (CE9:CH7 LU)
 (CFA:(0<=-198+(-1)*x3\/0<=197+x3))
 (CFB:(0<=-50+(-1)*x2\/0<=49+x2))
 (CFD:(0<=99+(-1)*OV\/0<=-100+OV))
 (CPA:FPV MU)
 (CFE:BSc Ku)
 (CPB:Byz Kp)
 (CFF:C8m LU)
 (CPC:(0<=229+(-1)*MD\/0<=-230+MD))
 (CPD:BXh Kp)
 (CFG:(0<=-1+x2+x8+LS+2*Kp+KL+(-1)*MI+(-1)*Nb\/0<=(-1)*x2+(-1)*x8+(-1)*LS+(-2)*Kp+(-1)*KL+MI+Nb))
 (CPE:AOl Ku)
 (CPF:Dq5 LS)
 (CFH:Gk0 LH)
 (CFI:Bkc LU)
 (CPG:(0<=93+(-1)*LH\/0<=-94+LH))
 (CPH:(0<=45+(-1)*LS\/0<=-46+LS))
 (CPI:CSw KN)
 (CPJ:Eck KL)
 (CPK:D5z KL)
 (CZ1:DR5 LU)
 (CZ2:BgE Kp)
 (CZ3:D52 LU)
 (CZ4:(0<=75+(-1)*LS\/0<=-76+LS))
 (CZ5:(0<=-146+(-1)*KW\/0<=145+KW))
 (CZ6:(0<=73+(-1)*MI\/0<=-74+MI))
 (CZ7:Bvq Kp)
 (CZ8:(0<=81+(-1)*LS\/0<=-82+LS))
 (CZ9:(0<=161+(-1)*x7\/0<=-162+x7))
 (CaA:(0<=60+(-1)*KL\/0<=-61+KL))
 (C2a:(0<=5+(-1)*x2+x3+8*LU\/0<=-6+x2+(-1)*x3+(-8)*LU))
 (C2b:(0<=166+(-1)*LH\/0<=-167+LH))
 (DJp:(0<=-1+(-1)*LU+(-5)*Kp+MI\/0<=LU+5*Kp+(-1)*MI))
 (DJq:CSu LU)
 (DJr:D5l MJ Ku)
 (DJs:HpI LS)
 (DJt:vL La)
 (DJu:(0<=47+(-1)*KL\/0<=-48+KL))
 (DJv:Gk9 LS)
 (DJw:(0<=77+(-1)*LS\/0<=-78+LS))
 (DJx:(0<=158+(-1)*LH\/0<=-159+LH))
 (DJy:BnK Kp)
 (DJz:HpH KL)
 (DJ0:D53 LU)
 (DJ1:(0<=-178+(-1)*KW\/0<=177+KW))
 (DJ2:(0<=91+(-1)*MI\/0<=-92+MI))
 (DJ3:Bkc Kp)
 (DJ4:(0<=71+(-1)*KL\/0<=-72+KL))
 (DgV:(0<=-36+LU\/0<=35+(-1)*LU))
 (DgW:(0<=-499+(-1)*PK\/0<=498+PK))
 (DgX:(0<=388+(-1)*x5\/0<=-389+x5))
 (DgY:(0<=99+(-1)*MU\/0<=-100+MU))
 (DgZ:(0<=-88+(-1)*Kp+MI\/0<=87+Kp+(-1)*MI))
 (Dga:(0<=592+(-1)*Mq\/0<=-593+Mq))
 (Dgb:(0<=204+(-1)*OV\/0<=-205+OV))
 (Dgc:(0<=-192+(-1)*x0+(-1)*Kp+OV\/0<=191+x0+Kp+(-1)*OV))
 (Dgd:(0<=-402+(-1)*x3\/0<=401+x3))
 (Dge:(0<=300+(-1)*Nk\/0<=-301+Nk))
 (D8t:(0<=204+(-1)*x1\/0<=-205+x1))
 (D8u:(0<=-193+x1+(-1)*Kp+MI+(-1)*MU\/0<=192+(-1)*x1+Kp+(-1)*MI+MU))
 (D8v:(0<=603+(-1)*Ms\/0<=-604+Ms))
 (D8w:(0<=-102+(-1)*x2\/0<=101+x2))
 (CPL:(0<=-26+(-1)*x2+(-1)*KL+MD+(-1)*NJ+Lr\/0<=25+x2+KL+(-1)*MD+NJ+(-1)*Lr))
 (D8x:(0<=-13+LH+LU+(-3)*KL+MD+(-1)*NJ+Lr\/0<=12+(-1)*LH+(-1)*LU+3*KL+(-1)*MD+NJ+(-1)*Lr))
 (D8y:(0<=1+2*LU+(-1)*KL\/0<=-2+(-2)*LU+KL))
 :False:=by
 exact Gap74.uci (jYQ x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9 RG Ri)
  (b 109 (MDi (l (q (a (a DtD jV9) ALP))) (l (q (a (a WI jVv) ANQ))) (l (q (a C18 AL3))) (l (q (a jV9 ANR))) (l (q (a (a jVV BI8) jVt))) (l (o BgS (q (a (a jVs BMm) jV1)))) BSm (l (q (a JXh (v 8)))) (l (o BqG (q (a (a H0G tZ) WI)))) (l (q (a CT9 AVF))) Bkt (l (q (a (a (a DJF jV1) rI) (v 8)))) (l (o Bku (q (a (a (a DJA jVt) tZ) WI)))) (l (q (a DJF AYs))) (l (q (a jVz AW4))) (l (q (a jVO BXq))) (l (q (a E0N Bbp))) (l (q (a (v 8) Aah))) (l (q (a COt Ae8))) (l (q (a CJN Ctd))) (l (q (a (v 5) CT3))) (l (q (a (a (a (k 7) sC) (v 3)) COz))) (l (q (a (a jVS ARI) ENy))) (l (o BUK (o (q (a DtD jV9)) (q (a (a Bbs jVv) ANQ))))) Asy BMn (l (q (a (a (a (v 8) jVO) BN6) jV4))) (l (q (a (a (a WI jVb) A9U) jV0))) (l (q (a (a jVt jVw) Aid))) (l (q (a (a jV1 jVd) AvN))) (l (q (a jV9 BPl))) E0O (l (q (a jVp jVV))) FUU B65 H1q (l Mfp) (l (q (a DI8 Ahn))) (l (q (a C1x A0Z))) (l (o Mfq (q (a (a (a jVt jV9) WI) jV8)))) (l (o Mfq (q (a (a (a jV1 jVv) (v 8)) jV7)))) (l (q (a (a Mfr jVM) (v 1)))) (l (q (a (v 3) jVU))) (l (q (a (a Mfr jVc) (v 1)))) (l (q (a (a (a Aie jVR) AMU) Ak4))) (l (q (a (a (a AdO jVU) AOQ) A5t))) (l (q (a (a (a (a H1C Aid) jVP) (v 8)) jV7))) (l (q (a (a (a (a (a jVY jVd) AvN) (v 3)) WI) jV8))) (l (q (a (a (a (a (a (v 7) jVw) jVl) ARI) (v 8)) (v 2)))) (l (q (a (a (a (a (a kH jVd) jVS) AL2) WI) sC))) BqB BzY BwE BgR (l (o (q WI) (o (q Df2) (o (q (a B29 Bbp)) (o (q (a C1z BXq)) (o (q (a jVO BI8)) (q F5t))))))) (l (o Bnf CZh)) (l (q (a jVS jVx))) (l (q (a jVl jVW))) H1D Guj (l (q (a (a jVp A4T) jVw))) (l (o CUC (q (a (a jVf BKP) jVd)))) Guk (l JXi) (l (q (a (a (a (a (a (m 15 jVU) (m (-20) jVa)) AMU) B25) A9U) Ae8))) (l (q (a (a (a (a Am0 jVy) (v 8)) (v 9)) jV3))) (l (q (a (a (a Df3 AOQ) DTd) BwG))) (l (q (a (a (a (a (a Df3 jVp) AOQ) Yc) (m 6 jVZ)) jV3))) (l (q (a (a (a (a Cte jVp) (v 8)) Ae8) BwG))) (l (q (a CZZ C2D))) (l (q (a Zx B26))) (l (q (a (a ASE Df1) jV3))) (l (q (a (a jVl AL2) Df4))) (l (q (a (a (a (a (a jV2 Af6) jVa) Yc) Aah) jV5))) DTk (l (o (q (a DAC ANR)) (q (a jVv AL3)))) (l (o (q H1W) (q H1X))) ENw COu Bbq COw (l (o (q (a H1r ASu)) (q (a (a A11 jVX) AVF)))) (l (o Bs2 E0Q)) Dsx D73 (l (o (q (a CJS Zx)) (q (a CfV (v 5))))) (l Gu1) (l (o (q (a (k 5) jVi)) (q (a A6s jVh)))) (l (o (q (a (k 31) jV9)) (q (a EfC jVv)))) C15 (l F5r) DTu (l (o (q (a DTe Bbp)) (q (a D74 BXq)))) (l (o (q (a (k 33) jV1)) (q (a FUV jVt)))) (l (o (q (a (k 29) tZ)) (q (a Dft rI)))) (l Mfs) (l Mfi) (l (o (q (a (k 86) jVp)) (q (a (k (-87)) jVf)))) (l (o (q (a (k (-62)) jVP)) (q (a (k 61) (v 3))))) (l H1s) (l H1j) (l (o (q (a (k 35) tZ)) (q (a ENx rI)))) (l (o (q (a (k 34) jVe)) (q (a DtA (v 1))))) (l Mff) (l Met) (l (o (q (a (a (a (k 6) sC) (v 3)) COz)) (q (a (a (a BRJ (v 2)) jVP) Df1)))) (l Meu) (l (o (q (a (k (-75)) jVP)) (q (a (k 74) (v 3))))) (l (o (q (a (k 109) jVs)) (q (a (k (-110)) jVV))))) (b 164 (b 136 (b 122 (b 115 (b 112 (b 110 (l (o (q (a ENx ZA)) (q (a (k 35) YL)))) (b 111 (l (o (q (a CA1 jVx)) (q (a CZc jVW)))) E0R)) (b 113 (l (o (q (a CJS jVN)) (q (a CfV tG)))) (b 114 (l (o (q (a C12 sC)) (q (a (k 23) (v 2))))) (l Gur)))) (b 118 (b 116 C11 (b 117 (l (o (q (a (k 92) Zx)) (q (a (k (-93)) (v 5))))) (l (o (q (a (k 95) jVR)) (q (a (k (-96)) jVU)))))) (b 120 (b 119 (l Mev) (l (o (q (a (a D7z rI) jVn)) (q (a (a C14 tZ) jVZ))))) (b 121 (l Mew) DAB)))) (b 129 (b 125 (b 123 JXj (b 124 (l H1n) (l JXe))) (b 127 (b 126 (l (o (q (a (k 46) tZ)) (q (a (k (-47)) rI)))) (l Mex)) (b 128 FUW (l (o (q (a (k 32) jVN)) (q (a DTb tG))))))) (b 132 (b 130 (l (o (q (a B61 jVk)) (q (a B62 jVL)))) (b 131 (l (o (q (a (k 23) jVi)) (q (a C12 jVh)))) (l Mey))) (b 134 (b 133 (l (o (q (a (k 28) jVi)) (q (a Eet jVh)))) (l Mez)) (b 135 (l (o (q (a (k 150) Zx)) (q (a (k (-151)) (v 5))))) (l (o (q (a (a Bks jVm) ASu)) (q (a (a B60 jVX) AVF))))))))) (b 150 (b 143 (b 139 (b 137 (l (o (q (a (k (-77)) ZA)) (q (a (k 76) YL)))) (b 138 (l (o (q (a (k 29) jVi)) (q (a Dft jVh)))) JXk)) (b 141 (b 140 (l Mfo) (l (o (q (a (k 40) jVl)) (q (a FUR jVS))))) (b 142 (l (o (q (a A6s jVo)) (q (a (k 5) jVM)))) (l (o (q (a FUR sC)) (q (a (k 40) (v 2)))))))) (b 146 (b 144 FUX (b 145 (l (o (q (a (a Guu (v 3)) COz)) (q (a (a Guv jVP) Df1)))) (l (o (q (a (k 46) jVN)) (q (a (k (-47)) tG)))))) (b 148 (b 147 (l (o (q (a (k 97) jVe)) (q (a (k (-98)) (v 1))))) (l (o (q (a (a Guw (v 3)) COz)) (q (a (a Gux jVP) Df1))))) (b 149 (l (o (q (a Guy COz)) (q (a Guz Df1)))) (l (o (q (a (a (a DJK AVG) jVh) jVR)) (q (a (a (a (v 3) AR1) jVi) jVU)))))))) (b 157 (b 153 (b 151 (l (o (q (a (k 194) jVR)) (q (a (k (-195)) jVU)))) (b 152 (l (o (q (a (k (-195)) jVP)) (q (a (k 194) (v 3))))) (l (o (q (a (k 96) kH)) (q (a (k (-97)) (v 7))))))) (b 155 (b 154 (l (o (q (a (k 48) jVx)) (q (a (k (-49)) jVW)))) (l Me0)) (b 156 (l (o (q (a (k (-198)) jVP)) (q (a (k 197) (v 3))))) (l (o (q (a E0M sC)) (q (a (k 49) (v 2)))))))) (b 160 (b 158 (l (o (q (a (k 99) jV1)) (q (a (k (-100)) jVt)))) (b 159 (l (o (q (a (k 49) jVx)) (q (a E0M jVW)))) JXl)) (b 162 (b 161 (l Me1) (l (o (q (a (k 20) jVk)) (q (a C98 jVL))))) (b 163 (l Mfl) (l Me2))))))) (b 191 (b 177 (b 170 (b 167 (b 165 (l (o (q (a (a (a (a (a (a DJC (v 8)) tG) AVs) jVh) jVl) jVw)) (q (a (a (a (a (a (a sC WI) jVN) AWd) jVi) jVS) jVd)))) (b 166 ENv (l (o (q (a (k 30) jVN)) (q (a D75 tG)))))) (b 168 (l (o (q (a (k 64) tZ)) (q (a (k (-65)) rI)))) (b 169 (l Mf3) (l (o (q (a (k 93) tZ)) (q (a (k (-94)) rI))))))) (b 173 (b 171 (l (o (q (a (k 45) jVN)) (q (a (k (-46)) tG)))) (b 172 (l Mf4) (l (o (q (a (k 35) jVi)) (q (a ENx jVh)))))) (b 175 (b 174 (l Mf5) (l Mf6)) (b 176 (l (o (q (a (k 8) jVq)) (q (a BSn vW)))) (l (o (q (a (k 26) jVk)) (q (a DJE jVL)))))))) (b 184 (b 180 (b 178 (l (o (q (a (k 75) jVN)) (q (a (k (-76)) tG)))) (b 179 (l (o (q (a (k (-146)) ZA)) (q (a (k 145) YL)))) (l (o (q (a (k 73) jVl)) (q (a (k (-74)) jVS)))))) (b 182 (b 181 (l (o (q (a (k 9) jVq)) (q (a BqD vW)))) (l (o (q (a (k 81) jVN)) (q (a (k (-82)) tG))))) (b 183 (l (o (q (a (k 161) kH)) (q (a (k (-162)) (v 7))))) (l (o (q (a (k 60) jVi)) (q (a (k (-61)) jVh))))))) (b 187 (b 185 (l (o (q (a (a (a (k 5) sC) (v 3)) COz)) (q (a (a (a A6s (v 2)) jVP) Df1)))) (b 186 (l (o (q (a (k 166) tZ)) (q (a (k (-167)) rI)))) (l (o (q (a (a CmV (m (-5) vW)) jVS)) (q (a (a jVL (m 5 vW)) jVl)))))) (b 189 (b 188 (l Mf7) (l (o (q (a E0Z Bbp)) (q (a ENm BXq))))) (b 190 (l (o (q (a (k 62) jVN)) (q (a (k (-63)) tG)))) CA4))))) (b 205 (b 198 (b 194 (b 192 (l (o (q (a (k 47) jVi)) (q (a (k (-48)) jVh)))) (b 193 (l (o (q (a (k 69) jVN)) (q (a (k (-70)) tG)))) (l (o (q (a (k 77) jVN)) (q (a (k (-78)) tG)))))) (b 196 (b 195 (l (o (q (a (k 158) tZ)) (q (a (k (-159)) rI)))) (l (o (q (a B61 jVq)) (q (a B62 vW))))) (b 197 (l (o (q (a (k 65) jVi)) (q (a (k (-66)) jVh)))) (l (o (q (a (k 32) jVk)) (q (a DTb jVL))))))) (b 201 (b 199 (l (o (q (a (k (-178)) ZA)) (q (a (k 177) YL)))) (b 200 (l (o (q (a (k 91) jVl)) (q (a (k (-92)) jVS)))) JXm)) (b 203 (b 202 (l (o (q (a (k 71) jVi)) (q (a (k (-72)) jVh)))) (l (o (q (a ENx jVL)) (q (a (k 35) jVk))))) (b 204 (l (o (q (a (k (-499)) jV5)) (q (a (k 498) jV3)))) (l (o (q (a (k 388) Zx)) (q (a (k (-389)) (v 5))))))))) (b 212 (b 208 (b 206 (l (o (q (a (k 99) jVx)) (q (a (k (-100)) jVW)))) (b 207 (l (o (q (a (a (k (-88)) jVq) jVS)) (q (a (a (k 87) vW) jVl)))) (l (o (q (a (k 592) jVp)) (q (a (k (-593)) jVf)))))) (b 210 (b 209 (l (o (q (a (k 204) jV1)) (q (a (k (-205)) jVt)))) (l (o (q (a (a (a (k (-192)) jVj) jVq) jVt)) (q (a (a (a (k 191) (v 0)) vW) jV1))))) (b 211 (l (o (q (a (k (-402)) jVP)) (q (a (k 401) (v 3))))) (l (o (q (a (k 300) jVy)) (q (a (k (-301)) jVa))))))) (b 215 (b 213 (l (o (q (a (k 204) jVe)) (q (a (k (-205)) (v 1))))) (b 214 (l (o (q (a (a (a (a (k (-193)) (v 1)) jVq) jVS) jVx)) (q (a (a (a (a (k 192) jVe) vW) jVl) jVW)))) (l (o (q (a (k 603) jVs)) (q (a (k (-604)) jVV)))))) (b 217 (b 216 (l (o (q (a (k (-102)) sC)) (q (a (k 101) (v 2))))) (l (o (q (a (a (a (a (a DTp sC) jVi) jVU) jV9) jVX)) (q (a (a (a (a (a (k 25) (v 2)) jVh) jVR) jVv) jVm))))) (b 218 (l (o (q (a (a (a (a (a (a CZb rI) jVL) ENY) jVU) jV9) jVX)) (q (a (a (a (a (a (a CJR tZ) jVk) D76) jVR) jVv) jVm)))) (l (o (q (a (a (k 1) AR1) jVi)) (q (a (a AT9 AVG) jVh))))))))))))
  (d 61 (jU 6427275 0x7937c1e80a55abda425d0a0163) (d 5 (jU 5315213 0x37b860fb2d1f5e7a442808025d5) (d 39 (uEM 0x23dc0584ec7a272f913454609820097c73) (d 23 (jU 7475855 0x12a5c41089a0275eafe8945248891847517) (d 53 (d 51 (uaA 0x62d102d0ca00b48af5b2a5915a31161664249fb1b3) (d 50 (uE0 0x47b80b09d8f44f61aa9913454619820097c73) (d 52 (uC8 0x2fd08f78586ba628b84e22622a6027ccb86612c2110394140f0bf217) (d 74 (uA 0xb14552) (d 54 (uI 0x80474a76) (d 54 (d 75 (d 76 (uUq 0x814bf40ee557ca10818f5) (d 77 (uPq 0x1e2117a9c0ee5379252840b9f5) (d 40 (uYN 0xbe04c4478c40019e5) (d 78 (d 79 (d 80 (d 55 (jU 4264602 0xb1ec6ee1f9c3f52bd9d640f58956cb30480207e153) (jU 7410331 0x5fb80f622e0b987e722eeb21e0bd9d640fc05b9d66111e153)) (jU 9474586 0x8fc4fd0bd19a311c21308d08d308c01572111c04c00f04504611c0ac02db317)) (d 80 (d 55 (uCj 0x3f03ca008b39ab1a28d6396980f43e808002fc5) (uQm 0x47c0fc712006808c3326232903e04698b268c39750040005f85)) (d 81 (kB 0xa4532a1dc2e42614fd3ca5478105d2a4dc3c384035807830a109c2e1528e75546e56261277e9e2cb462e144bb2d3209f1e48b901190988a42e34d9927006c9f8b95cb0592d970bec80c5fd26fc7912750b0495c72db34708101e858130dfd50bd3732ba5f42663c142a4915428932324408424cbca84297b1990ca66339a0d232d46b40f855e59fe30aa1842c314c9840019447cde284c6bb61b573e2ef94a4e205cb4b8b3648f1001a2d1e13304e014a4edc6f381c4787eabe67e529352b1163289062000aa3f9dca1323ee432e68035278ac466623529277205917743a9d8644f8654b7e8bd7b0c472248e360104e3d3b12023600020c370e143443e051ff3ac99f4388ae492badc1841c4450597f9cc33d1e32c845adc193fc707fb55e267e3268d023fe0892d1a5481e343c2020194260892e60ce943a3de0019448118401dc0f3be0179111098cd0481209490c81839d0185551e0505248896868a9b0c8880820aa4b4902837c7408705c1f11122ec0c24c281801d328bf5f9625949691778e5ae089740ca27e67142735c8c2098ff1a2cb2346140b0fe794671f0090519411d010c1b66645c3633cf8261fd79f4858b27922bc79753f095021c01316ccce542e31d41fc3f1f952c593c915e3cbb73244087003d6e54282fcabcb9639d998f911e1e40074f5330b83a5baf17d010093128eb2c8840815ec061313047fa7f6d3d4454c84e00812869280d448044e140080505084e041ddc143b29d8cc8fe89f8ff14527842e396d984001823adc50889f2af0206fe7d6c8e08817f0100042d6e0e92e2878dcfcbd47ea5656473054517595a59089d43ca66146aaa0848a6160640961f91fc28c3bf6f0847e2f1e0c28b8420a821442f6e0e335201600e937ebe7c4a951e04174a9370f0e100d6022c2fc2e1490e45683f17f4a52e3405c32082e520b8175c7975a106a90e00627b672a1a0fe3503ecb7f8c2a8610a592d178961000645e476f14271dde2617d5ed23c696250a0adc171bef95504060bc888904234158d80e19c485025b) (kB 0xa4532a9dc2e42c9dfc5fafa7518bc64ccc50cd41ec45e6061f614a91282f056b362e1ba9e74485020b)))) (d 8 J3 (d 83 Jv (uUk 0x171d49535188b195958800756afc245))))))) (d 82 Ju (d 83 Jv (d 78 (d 77 (d 80 (d 55 (uMQ 0x60f8ff768983c8e3ccc7c49356ac8b327e464a2953e17) (uVt 0x4fde1ef6493521c23b27111d256226688e23088845f217)) (uAu 0x6086fae7458130741126f02d50d04082925a0dfd0d3)) (d 115 (d 80 (d 55 (jU 7510810 0xaf93ad89f7710a1412662d95ba0884822935b4b6764c60c2d0a0d46a61098ee65) (jU 7478039 0x1a8befa73b0d52051d12292d1111410021592902150811c47725)) (d 90 (kB 0xf0373c9587e2e3b0bfa311e020fe3d0c0032ce339200a136261480eae1af130beaf691e34b1286a9c20b8df0013108112605afe82190a84161104844521148a60caeef978537f4636160448d27508b00048a2c4a338660c136301780e0b) (d 55 (uOP 0x1ff1a5a48b98aa18899a111214d0b130b5211045716725) (d 89 (jU 8493717 0x16397c47eb4e9404628fc465207c08d9c2e38b0ea84842bb33a5) (d 100 (kB 0x3d1bcbeae7e3c2a3c647160448d27508b00048a2c075338660c1352e1980ef65f3f7e8fbffb3bdbce6ca0972ed2135512512cb94d30103e47760b868d394180c62b7e67c1fb76fff3219b62d852617a17a617803af522d80d8420ba0bc2d9007b662e12124362480e4e5cf05d7e5e3f992de31926079100522aa5c61333e25af3fd612623b12681e279150235a3a27a1e2c811721302279b11452a2a427917f12b1e2432fc0bf09b9fdfa4f40264a21139084d418508085850df53e1731e7e0f7f42c9f8e3b0b8494c74cf5445c048432421885c640ce8e60e236341d80e0f) (d 111 (uNV oU) (d 118 (kB 0xe07e296795e41f8b7e5f1886785b02a05e42f817801eca22d806c0820b905d0b6200798ce50909b1b12c077c3e91b3f55f37e1c02e112d888912040564796c428c1848c482e01ca0fc523e4fb3dfe788e8a3b0b0108f4c11600032945b4ce0e6160ae3f46393cc4e41f8e81e4035881e0a1261c1100e3ecf7f9c2a3c647160448d27508b00048a2c075338660c1352e1980e0d) (d 127 (uNV (KB oU 269 0x352279bc39aaf)) (d 128 (kB 0x814120c3faeb3d0623d1a043fe08920108040e543c1020a497852433a1a60e336341e00f3e17bccc4ffd27404d22688993884e86288102f1437a9e1736e3f07e6febe164fc710fc2e12531d33d511701210c908621760ce8e60e236341f00ff37ece148f188e2c0891a4ea116000914580ea338660c1362e1900e07) (d 131 (jU 9605917 0x7fef8cf693a84c23e021ff9021915cfa090a09183eaaa469a00420452520f083908cc017) (kB 0x8442a190ea43d7310a43dfdbcd79f1faa9c4888e40230bd9b564c466647800780b36a4b870233009880f6071744a29168c142351cadfb7593ca6a3107f2a1080009e1fc230409b1109c078f48291f879bfd64f288c265344a8c69118d2924431c6081362a1680ee6452495521f9dfa1f1dfebe142e3810e04d933c41232c389b26e1b2c8890228d2300817e141866c704701ff4f2736a72488f80905c9a4e26b0b848f06c04024aa56e78e08cc05c1864c683f01e6936a0fd07c1f17214650c207f9520820002ed043060a3920b0079c1c057bcf64f5351883faa1080019e118184d8884c03cea793e121484110025ffa050a8946a40fbbb40e79ffd74fa0c5823a2d134cae4e9a69334ab1e985cfbbf3b9a01ceed3b99ad8d958988e62e1eb6364e2e104f8310d89066039793cbfa1e24e2c23cc844084260104b84f846f7d07f63e0f8b90a3286103fcd904100017682183051c905803fe5f9ff79d13b2c462e1448ec1e48b9011d508a42e1e0664f07838c98b0740390046a88810c2005b822f3c034dc204a2121ae82057a93e87c1fa473218a43c4906889f82851c704603b7e59607812b9e94f11113c10ccae296388a001a580a2a8604023380e98390d8c08203c9a5534fe072140bff8562e4620fc458caa2cc84010578ce50609b160c4073f3482ff9e11d14461602131d36481160008616d19c50611b170cc07993551040bf8fefe1673ade1e671fac5627951e2412b1592c6e6cf0d167cd014be3a1d217cac4f33a28e4c20a6c6c5401c7ddf09cf5e1f35e1a445ea281b181b42c0204b12d071a4d2141428c5c3901e69e0b47f92714e4088a226e08136160e00ebf967e1c13f6f9b4e2762338a498889c38c94828a909c9810ff26104362a1e00f28954b25ce0e57ff4c348424324c10400205460a06146261300f3099358064644e4745474266049df392e92799036e102771190b90212206e1981703093960b007c04e48dffdf70711dc5c51bc0c8d2c6d2d9c8c7c0c0c8dbccc67350d9d7804e885893029cf95170883fc7c9c3c28ec8f930b23270b072b0367630b1828d1ca06403c0074c2c49814e79c50ffdf4311d3410ff0921b834807a3c20864c2fc1e8668e07866e3b1b1749ef9f0871c7690264b1304623a1f041130f09c0746d016fe941a344f44920c4800952ab4481140fe9515d0a50519b170dc0713040fadea4fc4050a9087ee0c283281012960505123130b8072c1fede2c11a4c3a5101da3c1080420802312310c306123150c4078009cc4089302d7ff147f0e19ed11e34b128504b70509b0e080075c12a8101dbf5b0013708112605afe3c5fc38523c636160448d27508b00048a2c4a338660c136301880e5f))))))))))) (d 40 (jU 8559386 0x4793f41fed7e62970e99061dd64729907915c740ae7a85020a50944a710f8ee41353) (d 80 (d 55 (uHf 0x130f7739e39e40bc5d02102141353216b0c782a7) (jU 7410330 0x17e8981e3c5c1730fce45dd049c1782208a02709a2c5e307e153)) (d 90 (d 87 (uDO 0x56ff6bfa8912056825395a201925a04999c0b3) Jx) (d 55 (jU 6396433 0xff14a9459064a5f3f0a282a910095db395) (d 89 (uEP 0x1639f17d5da50a048a5149c299d83120d4102bb3385) (d 100 (d 99 (uDO 0x14ffc9f7dfe8912056825395a201925a04999c0b3) Jz) (d 111 (uEP 0x13beae7ebda50a048a5149c299d83120d4102bb3385) (d 118 (d 124 (jU 6396690 kY) (d 126 (uVa 0xf93e47a77e5f448b02b4114e5688064969b19c0b3) J4)) (d 127 (jU 6398740 0xbf07c8a4f64a0a02224a144e0ac60612065020a6c05) (d 165 (d 130 (uVa (MH kY 104 0xe698c5231fd001 32 0x1)) (d 131 (kB 0x298a8a81fc9dfddb0427c2740b8d0098ba8843e0b99f1cb1d04512046d01390b838c98c88003c254d820449816bfd3aa1f93df3f949da50a048a5149c28cec18906a080aec670a16c4f0953608112605afe51fbe07f4f78f4384724310514314c18e08d0426060a1462e1880e3c09e1e7e17eec44f204e9940989d44884f4995284885d04e81bb065086104262e2100e0b) (d 138 (kB 0x42a19128009cc4089302d7ffb3e6f9fea9f448b02b4114e5688064969b19c0b30a61f5bf37cff54fa248ad041fb168cd914a20835064c670a1544e07) (d 140 (uZC 0x162fadea4fc858a24d10fdc185065042b605) (d 143 J6 (d 154 (kB 0xa8ac208c420808898191fbee77fd62e513b2cb0d8b85123b07922e4047542098b8d0484e4f0786ee3d4a65f05cbcba796525a42cfe87e0653658ce0e611bdf24f82f172396525a42c7f44ba0653658670730511b910a8075b551441017f7ebfeedfff44ccfddcd235c7739d1a5445db38c2d510f9fd02f2769e66908cb10a475c0f5f3eb94b939c7e62712795943d03c30007945e26273c207820498d07003d20be9fa3c7d3fe5d07e2e8447fc88706cc90b2e3d3882230048a4040507ec4f1180c1c66c704901dfa580fa508f002781f9d65484a103f0582096976118c2138805c1444e703b01ead584118841011130323f39cf7dbf54fa244815a08a72b440324b409319c0b30aa1f565948601dbf5e3eb7bdf11c5282c8c503cce2a25c490025d0135241581705113190dc07222ceff78ff79593558be04c1fa40f0e40a481f850b42b0c1e1846e1b) (d 160 (uSp iZ) (d 173 (uVa (MH kY 104 0x38cc9ab5231fd001 32 0x1)) (d 161 (uM9 0x40b88b101113) (d 163 (uSp (KB iZ 153 0x800b)) (d 164 (kB 0x572bd60b1590f9c3fe6f9e13b4c170420421d501ed30ca201f27866c13e01c64e583701ecc2eb434ae9fd0e8d7170594954e242ed1494c059405b4e42193bc338a0c2372c1b00e3e57bed68c20fe442d129312c84a1260828a883f0585886602e0a227341d00f6ab65bae12a7e765e1f89e1ff9e23e188d9699617613e38658e79eb9e20e3361706193190f407ba0fcad3c5c1652553890bb452530165016d390864ef0ce28308dcb06a038fabdfd79fd1843f910b44a4c4b212849820a2a22658588cc0b828898d07403dcae9f2b9f6b9846b8405c545854850b8ae40c0a892ec443302e0a127321b00e3e8e9efe1d4f0590f9682e5d353550b961096962638391982e0a126321c80e5981f25bfdaf38463e2905cbd2f8bd0f11a47c2b1222749e1f47c2730cd301e0e227342300e3e0b479fd79ff18d472210f4b64158a001448228c63384560a136341b80e9c178ff95c7f984647080b8889c102c542470261084508c1f416c3302e10127362080fc3f9fcff5d3fd34466e2482e5a96c5a88c95489b8762489aa6b1ba4613946682e0e326362400e8003a84408716e074ae5348aa020449ee163f9241847e840a0a08782061471a0f80f787f17c7ed7264232388901730a618c2f24529091c3188909652cc47040ec239219a02e10427362700ff2f8ad7dae61197080b8944c250b15097098424523170382c1643302e0c127362000ebe1f138fb5a3083f910b51944502e2405110809a1086602e0c227341b80ff13af2fd9e61197080b8944c250b15097098424523170382c1643302e0c127362000e25) (d 187 (jU 6396690 (KB kY 122 0x3e46a1e253)) (d 175 (kB 0xae5f07fae52769428122945270a33b06241a8202bb19c285913ad9c97e8a9f69f5bbc3bf7f48154748a406176c8103f188d062135ae44815282e4d233906a6214bea8bc21b9f95dfe183b8b9c4ecb118b85123b07922e4047542098b9c7e4f07838c98b88003a8afd147ecfcbfbf9dc5c509ec58f61704888f66445c4021ca8241760904f23cc1c66e604101ef43ff33fab7f87877c5bd61d02dc11240be217d02f800f5c4845b80310448416a0b700de007c7102d94a14246362c80eb8bf451fb3f2fefe3781f8b80b13f1c43f0b8494c74cf5445c0484324241760674730711b9b11407693c2bfb9fc89fbfb6220532013898508271412084e52191488422544a1cc97841118b88803df0317e4211106a89302d7f4f0c97cbfbf9dc5c0b89f46889e17089241890f2a11714104200905f2120590d30719b9d120072b04010c0224f1e7f9fd5fe1f2329e2f0b05e30e4cc905c2220882ed0316b07123140dc07803d8ac46662352927613005917821f) (kB 0x2d951b49360ba3fcbd814e9459054e10823e37f0e2c39004e4911089db2013ca830cdcc07403bf3feff2f970a9604e0c3ca9c488893f31914010715024012490f1830d1cb87a038fd4f3f17f6b8b8a13d8b1ec2e09111ecc88b88043950482ec1209e479838cdcc08203df031a575cf75c578ca47e4541fd10e30149124cc482c0c60a2372a1900e560802180449f56da49b05d1f8dd24fa1652553121e37e18a19a6421937867141446e4c2f01df3fefc6f2d4f9609821c091318a9f27018a4ec038c1448e483101cfd3cf8bfdfaa7d122c0ad045395a201925a6c6702cc2b87ef0c610eb9fee47e384f442b8df82c80b40a086504b96692a8c608237321c00f80b460b0986c462b182c3f67adfea78b390d26378f0880aa609e24cea400c236241800e2ec764325948004b31011130323fcb084f37a436df7ef6bcaefb1271b5f53c6e4c6486683d8a89a1f6e66cd07830c98c08403e63359c80078e10571510b11604a7fcf68344f8ea7c434367e19ef6b95a50843e25dc5e2445594401312c1352330921e0a226382100fa43807e53f247379ee7715e560c0768ef0c52ab88c33f0f1975f016489720ed2cc67e12cb0821b9813807d36a355000fc016820ae2410421622c0c4efacd72805d8448fbf3400d2232109210483a191128281815c905a03ec0702b3c29d6cb8228c0c290241801c21b49279df2475cf75c578ca281f91507f4438c05207e989e8a00c60a2372a1c00fb28004ad41410150c4024030566fda4917aee9e7ed74c6058c130a624c9c615d141318a7605d2a279e27e18c29b0511b9a108072078c7948ed67ba78af660409d22c1159523e0219c9cc8f8c9c813ae194274da33a093b0721b9a13807238b93f8bcff6ba1878541e0f02a3c7890e1e15ce2508b4876c0b6acd52d867b0adb0729b9912c07308af0875bf5def8aef9c8bc5a071bcd080288810226499dc30511b170e4078891f5f3f87d4f7c638607cc4f978c71d31497382f6048f279e678530511b1b0fc07302f91ed48f867bb78aff60a1b2618517d4d22867d8b4da660d9505a9b29919cc3b30729b9812c0729c905bcf733ef5ae670602d06061e862338270615c44a60ce44e0cf64a42b91c67950821b98130071f0542fd291fc7bfa971b6688b78732a223a0a4249c97ca1a3051a3950e407e17ea7a53e89120568214e568806496812619c0b30619b930c0074001fc220438b703a571c16ac3f881823ba0809014212030ab8d084072ae455010224f8004ae1011130323fe17e7fa53e89120568214e568806496812619c0b30619b930c0075fc2c5bd59eb5ea1b0480c06054d8a90ae3615c2250a955480f223249e19c82930829b99120075e2fabcde3f871f4f563047027312b1b8c51510ccd8264dd0cae40792e6704bb10267e4c27bfc0fca7f16044af0621c0b07fc48426bc195324548b30719b970e407785f7f88f167ad7884c0a2302a4c50847132088482b1028c5440b243149619c42b30829b9a1280739a19dffbe4ef7172b999a0444ef019486f03441a1e28313147c290f99d0e30719b1a114078257)))))))))))))) (kB 0xa84020db493ed3cf47e492186710fb0452000440101120c6081472a1600eff2d0effc763d426f1f074309fc9c890ae7d0081008138549c55090d0c883612b42138c2e125263c2800e3fcf97d9919389a26511c506e891d14504104e5019c301e0e326261b00e7f0bcbdfd7d13b2c462e1448ec1e48b9011d508262e74121393c1e0e3262e1e80e09))))))))))))) (kB 0x209eba7fcdc8c4f1722682a78a85e37918173005da798046b27824423d0a5061838cdcb882039b940f2a439954aea57e5397a3e84f609c307e9c92249cd1a94e91225008134bc81209e449830cdcc87e03ed248fcff3f1bd1fe5e74a04c51ea4ca52658b467c27a06204fb064869830cdcb87a03dc0fad4b37efb76c58c2384c2bc32474811123e03182851ca062038ff1f4919389a264f141ba247451410413940670c07838c98906403bd7f47cc3c8c238f0229324d1321e8823c13028912450f101e078847848230609b9d108073f370a6fe8c47160448d27508b00048a2c07519c330609b170c4071d380432210eb703a8f67eeefe9139ef31510d00126e3291493ce6ae087cb6810fd5829c3f335f8708725814330b41a1513807b6f83e3ba045c5222a2c1450410a7eafe19424b09e874a19))))) (kB 0x6c77143692690b6375d138100c0e3fdff7f2302e44c900a9e2a178ce2e08d401769e6011ac9eca50ad061838cdcc08403ffafb3a1459054e121719e872414d3924993b288111024441830cdcc07003a54f95fd5793ba04e44c1021157c09c4f17c0918273809daf98084b2fb1719e0a30719b9911c0713e7fcf95e5f67918130de04c5033ade61426f346a514632e140805a88c4f019e096b0719b9a13007081b97c61f1e5c5995dbe5192e2c4834f42920784b4f9f21e6cc9643607971e16a74d40bc4c9f1f442780118284a0b86403911ed77ed69423c0805f3aca9420e0b020492936708433017051139a0d8072126e02c2963d1388a89a38244d151922089fc530a0573a669e0252e19))))))) (d 51 (uFY 0x11ee02c2763d13db29913454619820097c73) (uCG 0x4ba23ec4853bc10c5a9f9f5e5c5322d7c1d88483962c3c5fa17)))))))
  ⟨⟨⟨⟨⟨⟨⟨r0,⟨r1,r2⟩⟩,⟨r3,⟨r4,r5⟩⟩⟩,⟨⟨r6,⟨r7,r8⟩⟩,⟨⟨r9,NG⟩,⟨NZ,OI⟩⟩⟩⟩,⟨⟨⟨OZ,⟨Pc,Nu⟩⟩,⟨⟨Qg,OP⟩,⟨LQ,Oc⟩⟩⟩,⟨⟨Ot,⟨O6,PM⟩⟩,⟨⟨Oo,Pr⟩,⟨PN,VR⟩⟩⟩⟩⟩,⟨⟨⟨⟨UW,⟨Qo,PT⟩⟩,⟨My,⟨TS,NA⟩⟩⟩,⟨⟨Vo,⟨Vg,WK⟩⟩,⟨⟨yk,VH⟩,⟨Sj,XZ⟩⟩⟩⟩,⟨⟨⟨Tw,⟨Rk,RC⟩⟩,⟨⟨Sl,PZ⟩,⟨Oe,Rb⟩⟩⟩,⟨⟨TM,⟨St,Sx⟩⟩,⟨⟨r50,r51⟩,⟨ZM,r53⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Yh,⟨Vh,Ux⟩⟩,⟨r57,⟨Zy,ZF⟩⟩⟩,⟨⟨Wi,⟨r61,lS⟩⟩,⟨⟨r63,r64⟩,⟨r65,r66⟩⟩⟩⟩,⟨⟨⟨yU,⟨iW,kQ⟩⟩,⟨⟨oL,r71⟩,⟨r72,r73⟩⟩⟩,⟨⟨qJ,⟨Zt,lG⟩⟩,⟨⟨r77,wB⟩,⟨r79,lF⟩⟩⟩⟩⟩,⟨⟨⟨⟨r81,⟨zO,r83⟩⟩,⟨⟨r84,r85⟩,⟨r86,r87⟩⟩⟩,⟨⟨r88,⟨r89,r90⟩⟩,⟨⟨r91,r92⟩,⟨r93,r94⟩⟩⟩⟩,⟨⟨⟨r95,⟨r96,r97⟩⟩,⟨⟨r98,r99⟩,⟨AEd,AUs⟩⟩⟩,⟨⟨Adu,⟨AeV,AZq⟩⟩,⟨⟨Af7,Ajv⟩,⟨AcF,AmX⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨Ak5,⟨AcP,Am3⟩⟩,⟨AeJ,⟨AlZ,Ar8⟩⟩⟩,⟨⟨Ar9,⟨Agm,AuN⟩⟩,⟨⟨Atd,AuO⟩,⟨ArY,A4U⟩⟩⟩⟩,⟨⟨⟨A7h,⟨BDD,BDE⟩⟩,⟨⟨BDF,BFQ⟩,⟨BFR,BFS⟩⟩⟩,⟨⟨BHe,⟨BKV,BKW⟩⟩,⟨⟨BKX,BHf⟩,⟨BHg,BKY⟩⟩⟩⟩⟩,⟨⟨⟨⟨BMv,⟨BMw,BMx⟩⟩,⟨⟨BPq,BPr⟩,⟨BSw,BV4⟩⟩⟩,⟨⟨BZs,⟨BeH,Biu⟩⟩,⟨⟨Bnq,Bnr⟩,⟨Bns,BtI⟩⟩⟩⟩,⟨⟨⟨BtJ,⟨BtK,B7C⟩⟩,⟨⟨B7D,CE9⟩,⟨CFA,CFB⟩⟩⟩,⟨⟨CFD,⟨CPA,CFE⟩⟩,⟨⟨CPB,CFF⟩,⟨CPC,CPD⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨CFG,⟨CPE,CPF⟩⟩,⟨CFH,⟨CFI,CPG⟩⟩⟩,⟨⟨CPH,⟨CPI,CPJ⟩⟩,⟨⟨CPK,CZ1⟩,⟨CZ2,CZ3⟩⟩⟩⟩,⟨⟨⟨CZ4,⟨CZ5,CZ6⟩⟩,⟨⟨CZ7,CZ8⟩,⟨CZ9,CaA⟩⟩⟩,⟨⟨C2a,⟨C2b,DJp⟩⟩,⟨⟨DJq,DJr⟩,⟨DJs,DJt⟩⟩⟩⟩⟩,⟨⟨⟨⟨DJu,⟨DJv,DJw⟩⟩,⟨⟨DJx,DJy⟩,⟨DJz,DJ0⟩⟩⟩,⟨⟨DJ1,⟨DJ2,DJ3⟩⟩,⟨⟨DJ4,DgV⟩,⟨DgW,DgX⟩⟩⟩⟩,⟨⟨⟨DgY,⟨DgZ,Dga⟩⟩,⟨⟨Dgb,Dgc⟩,⟨Dgd,Dge⟩⟩⟩,⟨⟨D8t,⟨D8u,D8v⟩⟩,⟨⟨D8w,CPL⟩,⟨D8x,D8y⟩⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
private def bKD:=XO d (fun i=>[JAD,JAE,JAF].getD i JAD) (fun i=>[((fun t=>jU (t%268435456) (t>>>28))),(uE),(uLc),(uFY),(uDz),(uA),(uAG),(uF5),(uEi),(uE1),(uHF),(uNr),(uJF),(uP),(uRG),(uVL),(uKH),(uFg),(uCq),(uan),(uI7),(uTp),(uR),(uHX),(uQz),(uE3),(uaT),(uC8),(uKj)].getD i ((fun t=>jU (t%268435456) (t>>>28)))) ((fun t=>jU (t%268435456) (t>>>28))) 7 2 5
theorem SZX {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9:ℤ}
 (r0:sX MD KW)
 (r1:0<=Mq)
 (r2:Af3 Mq MD Nb)
 (r3:0<=NJ)
 (r4:AWr NJ Nb KW x8)
 (r5:bZx NJ Nb KW x8)
 (r6:AC6 NJ Kp)
 (r7:sX NJ Kp)
 (r8:0<=Ms)
 (r9:CNw Ms Nb KW x8)
 (NG:Bvm Ms Nb KW x8)
 (NZ:AC6 Ms KN)
 (OI:sX Ms KN)
 (OZ:ABR x8 La)
 (Pc:BC2 x2 x3 Ku)
 (Nu:Aa5 x5 LH)
 (Qg:CeH x2 x3 LS)
 (OP:AtU KV PK LU)
 (LQ:0<=x8)
 (Oc:0<=MI)
 (Ot:AUk x8 MI Lr OV)
 (O6:AFD Nb Lr KV)
 (PM:ABe Nb Lr KV)
 (Oo:sX MD Nb)
 (Pr:AN7 KW MU)
 (PN:WB MJ Mq)
 (VR:APf OV)
 (UW:0<=O9)
 (Qo:ARH Lr x9 x0)
 (PT:AXK Lr x9 x0)
 (My:AFD x1 x9 KL)
 (TS:ABe x1 x9 KL)
 (NA:BD7 Nb MD KW x8 x2)
 (Vo:ELh Nb MD KW x8 x2)
 (Vg:ASh Lr KV x8 x2 Kp x1)
 (WK:0<=KV)
 (yk:0<=x3+MU)
 (VH:ASh Lr KV x8 x2 KN x1)
 (Sj:Ckd x5 MU x8 x2)
 (XZ:DHS x5 MU x8 x2)
 (Tw:Acp x4 Lr KV x3 x8 x2)
 (Rk:Af4 x4 Lr KV x3 x8 x2)
 (RC:Abo x7 Lr KV PK x8 x2)
 (Sl:Aa4 x6 x5)
 (PZ:ATp x5 x6)
 (Oe:ALU x4 x7 x6)
 (Rb:ALU x6 x4 x7)
 (TM:ATp KL O9)
 (St:iX KV KL)
 (Sx:WB KV KL)
 (r50:iX OV x0)
 (r51:WB OV x0)
 (ZM:Bbf MJ NP Lr)
 (r53:CYJ NP MJ Lr)
 (Yh:iX PK O9)
 (Vh:WB PK O9)
 (Ux:CYM MU NP x8 x9 Lr La)
 (r57:0<=2*MU+(-1)*NP+x8+x9+Nk)
 (Zy:0<=3*MU+(-2)*x8+8*La+2*Nk)
 (ZF:0<=1+3*MU+(-1)*MJ+(-2)*x8+(-1)*x9+6*La+Nk)
 (Wi:0<=4*MU+(-1)*MJ+x8+2*La+2*Nk)
 (r61:BT9 x2 x3 Ku)
 (lS:AuK x5 LH)
 (r63:0<=(-2)*x3+(-8)*LS+Nk)
 (r64:A2s KV PK LU)
 (r65:0<=-1+(-2)*MU+NP+(-1)*x9+(-2)*La+(-1)*Nk)
 (r66:oW Lr)
 (yU:(0<=-1+(-1)*KN+2*x8+(-1)*OV+(-1)*MD+MJ+(-1)*x9+(-1)*x1+KL+2*KV+(-6)*MU+2*NP+(-10)*La+(-3)*Nk+(-3)*Ku\/0<=KN+(-2)*x8+OV+MD+(-1)*MJ+x9+x1+(-1)*KL+(-2)*KV+6*MU+(-2)*NP+10*La+3*Nk+3*Ku))
 (iW:(0<=(-1)*MD+(-1)*KV+7*LU+Nb+(-1)*MU+MJ+O9\/0<=-1+MD+KV+(-7)*LU+(-1)*Nb+MU+(-1)*MJ+(-1)*O9))
 (kQ:AmS Kp)
 (oL:AmS KN)
 (r71:(0<=-1+3*x2+(-2)*x3+(-1)*LS+x8+(-1)*Nb+(-1)*KV+MD+(-1)*x9+(-1)*KL+(-1)*MU\/0<=(-3)*x2+2*x3+LS+(-1)*x8+Nb+KV+(-1)*MD+x9+KL+MU))
 (r72:(0<=(-1)*OV+(-1)*Nb+(-2)*x9+(-1)*KL+NP+(-1)*Ku\/0<=-1+OV+Nb+2*x9+KL+(-1)*NP+Ku))
 (r73:(0<=(-2)*x2+x3+3*Ku+KW+(-1)*MU+(-1)*x9+(-2)*KL+(-1)*x4+NP+(-2)*La\/0<=-1+2*x2+(-1)*x3+(-3)*Ku+(-1)*KW+MU+x9+2*KL+x4+(-1)*NP+2*La))
 (qJ:(0<=-4+(-1)*LS+KV+(-2)*MU+NP+(-1)*Nk+(-2)*La\/0<=3+LS+(-1)*KV+2*MU+(-1)*NP+Nk+2*La))
 (Zt:oW La)
 (lG:oW x9)
 (r77:(0<=2+MD+KN+x8+Lr+(-1)*OV+(-5)*MU+(-2)*x9+KV+(-2)*Nk+(-4)*La+MJ+(-1)*Nb\/0<=-3+(-1)*MD+(-1)*KN+(-1)*x8+(-1)*Lr+OV+5*MU+2*x9+(-1)*KV+2*Nk+4*La+(-1)*MJ+Nb))
 (wB:vL LU)
 (r79:BNr LS LU)
 (lF:FOx x2 x3 LS Ku)
 (r81:(0<=NJ+(-1)*Kp+(-1)*Nb+Lr+KV+KW+(-1)*x1+KL+(-1)*x2+(-1)*LH\/0<=-1+(-1)*NJ+Kp+Nb+(-1)*Lr+(-1)*KV+(-1)*KW+x1+(-1)*KL+x2+LH))
 (zO:(0<=MD+x2+x3+3*Ku+3*LU+(-1)*Nb+Lr+(-2)*MU+MJ+(-1)*NP+(-1)*x9+(-1)*Nk+LS\/0<=-1+(-1)*MD+(-1)*x2+(-1)*x3+(-3)*Ku+(-3)*LU+Nb+(-1)*Lr+2*MU+(-1)*MJ+NP+x9+Nk+(-1)*LS))
 :False:=by
 exact Gap74.uci (jYR x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 KW LH LS LU Kp KN La Ku KV KL MI MU MJ MD Mq NJ Ms Lr NP Nb Nk OV PK O9)
  (MDc (l JXn) BGX (l MfG) BAS (l (q (a (a H1G YL) (v 8)))) (l (o BUK (q (a (a H1H ZA) WI)))) F5m H1I BSo (l (q (a (a (a CmY jVw) YL) (v 8)))) (l (o BgS (q (a (a (a COv jVd) ZA) WI)))) Gun (l (q (a jVs ASu))) (l (q (a COt AW4))) (l JXV) (l (q (a (v 5) BzZ))) (l MfH) (l MfI) Asy BEE (l MfK) (l (q (a Guo Aah))) (l (q (a H1K Ae8))) (l (q (a jVR A9U))) (l (q (a ALP jVW))) F5o ENu BVt Ds9 H1L (l (q H1M)) H1N (l (o (q (a EfA ZA)) MfL)) (l (o (q (a EfA ZA)) MfM)) (l MfO) A6u (l (q (a (v 3) jVW))) (l MfP) (l (q (a (a (a E0d jVx) AMU) Ak4))) (l (q (a (a (a Guc jVW) AOQ) A5t))) (l (q (a MfQ jV7))) (l (q (a MfR jV8))) (l (q (a MfS (v 2)))) BqB BzY BwE BgR JXY H1R H1S (l JXZ) H1T (l MfT) (l (o Bku MfU)) (l JXa) H1U (l MfV) (l (q (a MfW jVa))) (l (q MfX)) (l (q (a (a (a (a (a (a (k 1) Ctc) jVb) AOQ) Yc) Gup) jVa))) (l (q (a MfY A4T))) (l JXb) (l (q (a Zx Bsy))) (l MfZ) (l Mfa) (l Mfb) FUD (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a CmW AMU) jV1) jVR) jVO) Yc) jVe) jVh) Ae8) (m (-6) jVW)) A2Z) (m (-10) jVc)) C2E) C2B)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a jVM AOQ) jVt) jVU) jVb) (v 9)) (v 1)) jVi) Aah) (m 6 jVW)) A6t) (m 10 jVc)) FUY) Cfe)))) (l (o (q (a (a (a (a (a (a jVR jVn) (m 7 jVL)) jVd) jVx) jVO) jV0)) (q (a (a (a (a (a (a CtW jVZ) H1t) jVw) jVW) jVb) jV4)))) (l F5u) Dfv (l (o (q (a (a (a (a (a (a (a (a (a (a jV2 Bkv) ASE) jVN) (v 8)) jVw) jVn) jVU) Yc) jVi) jVx)) (q (a (a (a (a (a (a (a (a (a Bzc Abp) tG) WI) jVd) jVZ) jVR) (v 9)) jVh) jVW)))) (l (o (q (a (a (a (a (a jV1 jVw) AM2) jVi) jVu) jVg)) (q (a (a (a (a (a D77 jVd) jV6) jVh) jVz) jVT)))) (l (o (q (a (a (a (a (a (a (a (a (a jV8 (v 3)) Cfe) YL) jVx) Yc) Ab6) jVY) jVu) AYs)) (q (a (a (a (a (a (a (a (a (a Eed jVP) C2B) ZA) jVW) (v 9)) Ab8) (v 4)) jVz) AW4)))) (l (o (q (a (a (a (a (a (a Am1 jVN) jVZ) Ahn) jVu) jVy) AYs)) (q (a (a (a (a (a (a (k 3) tG) jVn) A0Z) jVz) jVa) AW4)))) Cfd B3A (l (o (q (a (a (a (a (a (a (a (a (a (a (a H1u jVM) (v 8)) jVX) jV1) Eee) AM2) jVZ) BKP) Bd5) jVO) jVw)) (q (a (a (a (a (a (a (a (a (a (a (a H1v jVo) WI) jVm) jVt) FUZ) jV6) jVn) A4T) BRI) jVb) jVd)))) Bbq (l (o (q (a CfX AR1)) (q (a tG AVG)))) (l (o (q (a (a Guz API) C2B)) (q (a (a Guy AOn) Cfe)))) (l (o (q (a (a (a (a (a (a (a (a (a jVv jVq) jVw) jVX) jVZ) YL) jVe) jVh) sC) tZ)) (q (a (a (a (a (a (a (a (a (a DAC vW) jVd) jVm) jVn) ZA) (v 1)) jVi) (v 2)) rI)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a jVU (v 2)) (v 3)) Cfe) Cfa) jVw) jVX) Ahn) jVO) jVz) Yc) jVy) tG)) (q (a (a (a (a (a (a (a (a (a (a (a (a DTZ sC) jVP) C2B) CZi) jVd) jVm) A0Z) jVb) jVu) (v 9)) jVa) jVN)))))
  (d 53 (jU 6427275 0x7937c1e80a55a9da425d02014b) (d 2 (jU 7443085 0x254b90422681743f4c7e25289a090ea) (d 32 (jU 7475857 0xb9365a2e80b113bb15689e2d303a004090f0e8) (d 46 (d 44 JAD (d 66 (uE 0xa745404052) (d 67 (uLc 0xc086e42d0a44e014a271c864722623c580e23454465088718ccb52) (d 68 (bKD 0x2f3f165e479b0aa8f50e8da136ddbab603cbe14c5b5b2c8b9049ca42a567990d8021b2520e5b7f019280e2c018abab2d4546472148494a21f939009263463302b48653a9620c863cc6adc5fa3c602a42aa463e3826336e5e7131700500525a70062494c8b20e2ca535e956d7801bb5ea04e6885a56b5b94b8b5002630e1727c81450382a80204351088c3018109605011130522a78705a8e310110630cb6ab04311044866a21180920c3a4060353016839e0fd1f80514a68093f809d602add5fe53d789a9d27e7fd13f93a1f8879f2f5f3a73405a090b8980e7ebb1e9cbb04171ed64dd76bb5d9376bb5e8edcba001002686191f8a318fdd7c61f3cb8b32be79464b8b120d5a13e9004e6f7480940317df202280c5ffdb6ba1888f8fc2591c334ccc633a7523c9610c42a126fd90c19138f74981e23b329182649ac3457246918850133f10503e19) (bKD 0x115314884bd41018189887603008848619a200d441203848a120c5282416a3acf504f8f4f71f54e7c549d04cfcfd4d2fd77372117335328140b3eefba006fbebfeadd0fcdb8f4311d380203cf87f8fba72413c5dc39189e8618eb8f1fbabf282f70bed0dd3ced85e1ef220f133a99c03949480600f292bda227404b785464b4a20b887d371e4f2106ab228424e7860ec53811d1de19b3a289074420882fe71c38f103c408f5f313cbd413948843f2fe54a0ce582e19042e62c2e0bcfa1c9c9aa4923c3c40911001a679f17cd43c8c8f021c3aac4639c25610304d4904a0f29f4e8f990a4c55702c6547123c3e7929a23e89200c2142a1783aa88e1ec1b85251514ad20a7348d2adb000806016c8d86c8e6a809ed83686807b8e41f8c32fa1ee824de1da19e3e9f1ff9fc7fe7dd4f921e083424188442467821cf05028c1024dfc02493932a213290198256f70889a03178a4a21f3dc7b3c84127c8a10939e3e98a7023a3bc336745120e88411053d05b671c38ef903c40915eb52d31351c853cbc4067fa3fd1594d7a0a32744105146bc4fd1e8acd63eb3781f05188cd2a854f824a021d38a238600d251514ad20a7348d2adb000806016c8d86c8e6a808d8369e680773f7fac049aec37459af26f0f44a824ac27f3f1ff5ec062822a4a020224a83ffea0204be412233f48fd44b81f7a4e6139c8fb92a74332f2393cb0cc8610cc9047039a32614b326c2636442fc05940cd0b00eacbd3885414548fe5c47a714f5e5c25189dccba771720202022504eedcb9128d941447b6b2b242502147cfcbebac3399c22842b615a820514603a0ea3ff426dfeb30aaa817e051541f9c2308c2835d32171543f854051827f83ade5098021c3a1d27344416bc0945b421c0f3c98490795c53804cfe3f9878d3943f124b4e0a7cc90d398a0b6901e21e61e59e8de19e62886ea1e8de0de9e6e0148342e278393690c5dd612682fdc3bee83dd4f0309cf13c9a72307dc53c8e13ca749c98c7e9c084ef00dae274c066e270026254f68286868684f204760007ef0f9ef00a034321d83a4af6889d012df70889a0317acf3cefa93ecde2055d27927e29e24fb98f75e3551d7ad55587cebdccb9f0e79eecf31cd2c27dc774eec0a8cf7480940317df202280c5e49))))) (d 44 JAD (uKj 0x365d087d8961f9ce36a5670b04142862))))))
  ⟨⟨⟨⟨⟨⟨r0,r1⟩,⟨r2,⟨r3,r4⟩⟩⟩,⟨⟨r5,r6⟩,⟨r7,⟨r8,r9⟩⟩⟩⟩,⟨⟨⟨NG,NZ⟩,⟨OI,⟨OZ,Pc⟩⟩⟩,⟨⟨Nu,Qg⟩,⟨OP,⟨LQ,Oc⟩⟩⟩⟩⟩,⟨⟨⟨⟨Ot,O6⟩,⟨PM,⟨Oo,Pr⟩⟩⟩,⟨⟨PN,VR⟩,⟨UW,⟨Qo,PT⟩⟩⟩⟩,⟨⟨⟨My,TS⟩,⟨NA,⟨Vo,Vg⟩⟩⟩,⟨⟨WK,⟨yk,VH⟩⟩,⟨Sj,⟨XZ,Tw⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨Rk,RC⟩,⟨Sl,⟨PZ,Oe⟩⟩⟩,⟨⟨Rb,TM⟩,⟨St,⟨Sx,r50⟩⟩⟩⟩,⟨⟨⟨r51,ZM⟩,⟨r53,⟨Yh,Vh⟩⟩⟩,⟨⟨Ux,⟨r57,Zy⟩⟩,⟨ZF,⟨Wi,r61⟩⟩⟩⟩⟩,⟨⟨⟨⟨lS,r63⟩,⟨r64,⟨r65,r66⟩⟩⟩,⟨⟨yU,iW⟩,⟨kQ,⟨oL,r71⟩⟩⟩⟩,⟨⟨⟨r72,r73⟩,⟨qJ,⟨Zt,lG⟩⟩⟩,⟨⟨r77,⟨wB,r79⟩⟩,⟨lF,⟨r81,zO⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
theorem SZY {x0 x1 x2 x3 x4 x5:ℤ}
 (r0:ABR x0 x2)
 (r1:0<=6+2*x3+(-1)*x4+x0+x1+x5)
 (r2:0<=-8+(-2)*x3+x4+(-1)*x1+(-2)*x2+(-1)*x5)
 :False:=by
 exact Gap74.uci (ebG x0 x1 x2 x3 x4 x5)
  Mf8
  (s 0 1 3 0x7)
  ⟨r0,⟨r1,r2⟩⟩ (by decide+kernel)
theorem SZZ {x0 x1 x2 x3 x4 x5:ℤ}
 (r0:ABR x0 x2)
 (r1:0<=6+2*x3+(-1)*x4+x0+x1+x5)
 (r2:0<=-8+(-2)*x3+x4+(-1)*x1+(-2)*x2+(-1)*x5)
 :False:=by
 exact Gap74.uci (ebG x0 x1 x2 x3 x4 x5)
  Mf8
  (s 0 1 3 0x7)
  ⟨r0,⟨r1,r2⟩⟩ (by decide+kernel)
private theorem D3R {a0 a1:ℤ}:AOl (((a0-a1)/4)):=by omega
private theorem Eud {a0 a1:ℤ}:BAI (((a0-a1)/4)):=by omega
private theorem FtS {a0 a1:ℤ}:Aag (((a0-a1)/8)):=by omega
private theorem GeM {a0 a1:ℤ}:A3c (((a0-a1)/4)):=by omega
private theorem K4 {a0 a1:ℤ}:A3c (((a0-a1)/8)):=by omega
private theorem K5 {a0 a1:ℤ}:BXh (((a0-a1)/8)):=by omega
private theorem HgK {a0:ℤ}:CAH (((a0)/4)):=by omega
private theorem K6 {a0 a1 a2 a3 a4:ℤ} (h:(((((((2*a0)-a1)+a2)+a3)+(6*0))+a4)>=0)):0<=2*a0+(-1)*a1+a2+a3+a4:=by omega
private theorem K7 {a0 a1 a2:ℤ} (h:((((((3*a0)+(2*a1))-(4*(a1%2)))+(12*0))+(2*a2))>=0)):0<=3*a0+(-2)*a1+8*(((a1)/2))+2*a2:=by omega
private theorem K8 {a0 a1 a2 a3:ℤ} (h:(((((((4*a0)-(1*a1))+(2*a2))-(1*(a2%2)))+(13*0))+(2*a3))>=0)):0<=4*a0+(-1)*a1+a2+2*(((a2)/2))+2*a3:=by omega
private theorem K9 {a0 a1 a2:ℤ} (h:(((a0+a1)-((a0-a1)%8))<=a2)):0<=(-2)*a1+(-8)*(((a0-a1)/8))+a2:=by omega
private theorem HgM {a0:ℤ}:FPU a0:=by omega
private theorem GeQ {a0:ℤ}:CNs (((1+a0)/2)):=by omega
private theorem HgN {a0:ℤ}:FzA a0:=by omega
private theorem HgO {a0:ℤ}:FPV a0:=by omega
private theorem HgP {a0:ℤ}:FzI a0:=by omega
private theorem HgQ {a0 a1:ℤ}:Fyr a0 a1 (((a0-a1)/8)):=by omega
private theorem HgR {a0 a1:ℤ}:CH7 (((a0-a1)/4)):=by omega
private theorem HgS {a0:ℤ}:FzK a0:=by omega
private theorem HgT {a0:ℤ}:(0<=72+(-1)*a0\/0<=-73+a0):=by omega
private theorem HgU {a0:ℤ}:FzE a0:=by omega
private theorem Kj {a0 a1:ℤ}:BgE (((a0-a1)/8)):=by omega
private theorem HgV {a0 a1:ℤ}:Gk6 a0 a1 (((a0-a1)/8)):=by omega
private theorem L5 {a0 a1:ℤ}:Bkc (((a0-a1)/8)):=by omega
private theorem L6 {a0:ℤ}:(0<=229+(-1)*a0\/0<=-230+a0):=by omega
private theorem HgW {a0:ℤ}:FzL a0:=by omega
private theorem HgX {a0 a1:ℤ}:CD8 (((a0-a1)/4)):=by omega
private theorem L7 {a0 a1:ℤ}:BnK (((a0-a1)/8)):=by omega
private theorem HgY {a0:ℤ}:FzM a0:=by omega
private theorem HgZ {a0:ℤ}:(0<=99+(-1)*a0\/0<=-100+a0):=by omega
theorem Rnz {zF zH zQ zR zT zU zX zY NN za zb zd ze zg Ki zh zi zk zl zm zo zs NC zv zy KQ LO:ℤ} (st:uev ze zi zb zH)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:A6j za zh zo zy)
 (r8:AaU NC zo zg)
 (NG:A7d zm NC)
 (NZ:BAJ zm zi zk)
 (OI:BNt zl zm NC zi)
 (Pc:(zy<=1))
 (OP:(LO>=0))
 (LQ:A6k zo zd zF)
 (Oc:AaU zQ zd Ki)
 (Ot:(((NC-zm)<((zm+1)/2))->((((NC-zm)-zi)-za)=(2*zR))))
 (PM:BIz zo zg za zR NC zm zQ)
 (Qo:(zg>=0))
 (VH:BiE zT zk zi)
 (Tw:BgD zo zg za zR NC zm ze zi zQ)
 (PZ:BLU zX zk zH za zR)
 (Rb:BC3 zU zo zg zT za zR)
 (TM:BGS NN zo zg KQ za zR)
 (St:BE9 zX zY)
 (Sx:BC1 zU NN zY)
 (r50:(((ze=1)/\(zi=0)/\(za=1)/\((zh%4)=0)/\(zh<(2*zm)))->(zm<=1)))
 (Yh:AYp Ki LO)
 (Vh:(zg=Ki))
 (Ux:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (ZF:((zs>0)->(zl=((2*zs)-zo))))
 (Wi:(KQ=LO))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (r65:(((((((2*zk)-zs)+za)+zd)+(6*zi))+zv)>=0))
 (r66:((((((3*zk)+(2*za))-(4*(za%2)))+(12*zi))+(2*zv))>=0))
 (iW:(((((((((3*zk)-(1*zl))+(1*za))-(1*zd))-(3*(za%2)))+(12*zi))+(1*zH))+(1*zv))>=0))
 (kQ:(((((((4*zk)-(1*zl))+(2*za))-(1*(za%2)))+(13*zi))+(2*zv))>=0))
 (qJ:(((zR-zT)%4)=0))
 (Zt:((zX%4)=0))
 (r79:(((zR+zT)-((zR-zT)%8))<=zv))
 (lF:(((zg-KQ)%8)=0))
 :0<=(((((((0+(2*zk))+((-1)*zs))+(1*za))+(1*zd))+((-1)*(za%2)))+(7*zi))+(1*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let WQ:ℤ:=((za+0-0-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(max (0) (NC-oR-za))
  let AYg:ℤ:=((1+sZ)/2)
  let AC3:ℤ:=(max (0) (NC-oR-za-0+0))
  let A7v:ℤ:=((1+AC3)/2)
  let ALW:ℤ:=((za)/2)
  let AE1:ℤ:=((zR-zT)/4)
  let AGb:ℤ:=((zR-zT)/8)
  let ADj:ℤ:=((zg-KQ)/8)
  exact SZV (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=WQ) (LH:=oR) (LS:=AGb) (LU:=ADj) (Kp:=AYg) (KN:=A7v) (La:=ALW) (Ku:=AE1) (KV:=zg) (KL:=Ki) (MI:=zh) (MU:=zk) (MJ:=zl) (MD:=zm) (Mq:=XL) (NJ:=sZ) (Ms:=AC3) (Lr:=zo) (NP:=zs) (Nb:=NC) (Nk:=zv) (OV:=zy) (PK:=KQ) (O9:=LO)
   Heu
   Ar6
   om5
   A0a
   Agk
   As2
   Aqk
   Aak
   Aal
   BUO
   Hev
   Hew
   FKx
   FKy
   (OA)
   om2
   om0
   BKT
   CjW
   AxL
   (Hex r4)
   r5
   (AqB r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   (Atb NZ)
   (A5L OI)
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om4 Oc)
   (om1 Oc)
   (BFN Ot)
   (EZ2 Ot)
   (Aam PM)
   Qo
   (FsJ Tw)
   (OB PZ)
   (OB PZ)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BCJ St)
   (A3n St)
   (A2c Sx)
   (ArX Sx)
   (AxK Yh)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (CdG ZF)
   (AYv Wi)
   (AZ5 Wi)
   (CdH r61)
   (K6 r65)
   (K7 r66)
   (OB iW)
   (K8 kQ)
   (BV2 qJ)
   (K9 r79)
   (A3o lF)
   (OB no)
   om6
   Db2
   B5T
   B9Z
   EJD
   (OA)
   D3R
   (OA)
   (OA)
   D3D
   Bmm
   om8
   FsK
   EuB
   (OA)
   Iva
   (OA)
   CDL
   GeM
   (OA)
   HgM
   (OA)
   Ivb
   FtS
   GeQ
   Ivc
   (OA)
   (OA)
   BOF
   Cqc
   K4
   (OA)
   HgN
   Gcw
   Gcx
   (OA)
   (OA)
   (OA)
   (OA)
   Cqd
   Gcy
   FtS
   (OA)
   HgO
   (OA)
   HgP
   EuB
   K5
   HgQ
   (OA)
   Ivd
   (OA)
   (OA)
   HgR
   AbB
   HgS
   (OA)
   (OA)
   CXN
   (OA)
   HgT
   EJE
   (OA)
   HgU
   Kj
   (OA)
   (OA)
   (OA)
   Gcz
   Gc0
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   HgV
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   L5
   (OA)
   (OA)
   (OA)
   (OA)
   Hey
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   Hez
   (OA)
   (OA)
   (OA)
   (OA)
   K4
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   L6
   L6
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   HgW
   (OA)
   (OA)
   K5
   (OA)
   (OA)
   He0
   Eud
   (OA)
   (OA)
   (OA)
   (OA)
   HgX
   (OA)
   L7
   (OA)
   (OA)
   Ive
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
 .let WQ:ℤ:=((za+1-0-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(max (0) (NC-oR-za))
  let AYg:ℤ:=((1+sZ)/2)
  let AC3:ℤ:=(max (0) (NC-oR-za-1+0))
  let A7v:ℤ:=((1+AC3)/2)
  let ATU:ℤ:=((zh)/4)
  let ALW:ℤ:=((za)/2)
  let AE1:ℤ:=((zR-zT)/4)
  let AGD:ℤ:=((zX)/4)
  let AGb:ℤ:=((zR-zT)/8)
  let ADj:ℤ:=((zg-KQ)/8)
  exact SZW (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=WQ) (LH:=oR) (LS:=AGD) (LU:=AGb) (Kp:=ADj) (KN:=AYg) (La:=A7v) (Ku:=ATU) (KV:=ALW) (KL:=AE1) (MI:=zg) (MU:=Ki) (MJ:=zh) (MD:=zk) (Mq:=zl) (NJ:=zm) (Ms:=XL) (Lr:=sZ) (NP:=AC3) (Nb:=zo) (Nk:=zs) (OV:=NC) (PK:=zv) (O9:=zy) (RG:=KQ) (Ri:=LO)
   EZ3
   FsL
   Ar6
   om5
   A0a
   Agk
   As2
   Aqk
   Aak
   Aal
   Cqb
   Db1
   CjT
   CjU
   FKw
   AsX
   BpE
   om2
   om0
   BKT
   AsX
   CjW
   AxL
   (FsM r4)
   r5
   (AqB r6)
   (AsY r7)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   (AWs NG)
   (Atb NZ)
   (A5L OI)
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om4 Oc)
   (om1 Oc)
   (BFN Ot)
   (EZ2 Ot)
   (Aam PM)
   (BHb VH)
   (CjV Tw)
   (OB PZ)
   (OB PZ)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BMq TM)
   (BCJ St)
   (A3n St)
   (A2c Sx)
   (ArX Sx)
   (OB r50)
   (AxK Yh)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (CdG ZF)
   (AYv Wi)
   (AZ5 Wi)
   (CdH r61)
   (K6 r65)
   (K7 r66)
   (OB iW)
   (K8 kQ)
   (BV2 qJ)
   (Avw Zt)
   (K9 r79)
   (A3o lF)
   (OB no)
   om6
   B5T
   EJD
   D3E
   B9Z
   Bmm
   Bmm
   (OA)
   AbB
   BOF
   Bml
   FKz
   (OA)
   GeM
   Gc1
   Cqc
   FtS
   CR1
   (OA)
   He1
   (OA)
   (OA)
   HgK
   HgP
   (OA)
   (OA)
   K4
   (OA)
   Gcw
   Gcw
   Gcx
   (OA)
   HgX
   (OA)
   (OA)
   (OA)
   EZ4
   FtS
   (OA)
   (OA)
   CDL
   AbB
   HgY
   (OA)
   Kj
   (OA)
   Eud
   Cqc
   (OA)
   (OA)
   K5
   (OA)
   HgR
   (OA)
   (OA)
   L7
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   Hez
   (OA)
   (OA)
   K4
   HgQ
   (OA)
   (OA)
   (OA)
   HgV
   (OA)
   (OA)
   (OA)
   Ivd
   HgS
   (OA)
   (OA)
   (OA)
   HgZ
   HgO
   Ivf
   (OA)
   (OA)
   L6
   K5
   (OA)
   Db0
   (OA)
   (OA)
   L5
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   Kj
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   EJF
   (OA)
   Ivg
   (OA)
   (OA)
   (OA)
   (OA)
   L7
   (OA)
   (OA)
   (OA)
   (OA)
   L5
   (OA)
   (OA)
   (OA)
   (OA)
   HgZ
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
   (OA)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(max (0) (NC-oR-za))
  let AYg:ℤ:=((1+sZ)/2)
  let AC3:ℤ:=(max (0) (NC-oR-za-1+0))
  let A7v:ℤ:=((1+AC3)/2)
  let ALW:ℤ:=((za)/2)
  let AE1:ℤ:=((zR-zT)/4)
  let AGD:ℤ:=((zX)/4)
  let AGb:ℤ:=((zR-zT)/8)
  let ADj:ℤ:=((zg-KQ)/8)
  exact SZX (x0:=zF) (x1:=zQ) (x2:=zR) (x3:=zT) (x4:=zU) (x5:=zX) (x6:=zY) (x7:=NN) (x8:=za) (x9:=zd) (KW:=oR) (LH:=AGD) (LS:=AGb) (LU:=ADj) (Kp:=AYg) (KN:=A7v) (La:=ALW) (Ku:=AE1) (KV:=zg) (KL:=Ki) (MI:=zh) (MU:=zk) (MJ:=zl) (MD:=zm) (Mq:=XL) (NJ:=sZ) (Ms:=AC3) (Lr:=zo) (NP:=zs) (Nb:=NC) (Nk:=zv) (OV:=zy) (PK:=KQ) (O9:=LO)
   om5
   AyY
   Agk
   As2
   Aqk
   Aak
   Aal
   BUO
   Cqb
   Db1
   CjT
   CjU
   FKw
   om0
   BKT
   AsX
   CjW
   AxL
   r5
   (AqB r6)
   (om7 r7)
   (om4 r8)
   (om1 r8)
   (AWs NG)
   (Atb NZ)
   (A5L OI)
   (om3 Pc)
   OP
   (om9 LQ)
   (AdS LQ)
   (om4 Oc)
   (om1 Oc)
   (BFN Ot)
   (EZ2 Ot)
   (Aam PM)
   Qo
   (BHb VH)
   (CjV Tw)
   (OB PZ)
   (OB PZ)
   (AdT Rb)
   (Agl Rb)
   (AcD TM)
   (BCJ St)
   (A3n St)
   (A2c Sx)
   (ArX Sx)
   (AxK Yh)
   (AYv Vh)
   (AZ5 Vh)
   (AYv Ux)
   (AZ5 Ux)
   (BeC r57)
   (CdG ZF)
   (AYv Wi)
   (AZ5 Wi)
   (CdH r61)
   (K6 r65)
   (K7 r66)
   (OB iW)
   (K8 kQ)
   (BV2 qJ)
   (Avw Zt)
   (K9 r79)
   (A3o lF)
   (OB no)
   om8
   (OA)
   (OA)
   BeD
   EJB
   (OA)
   (OA)
   (OA)
   (OA)
   om6
   om8
   (OA)
   Bmm
   (OA)
   FsN
   (OA)
   (OA)
 .let ALW:ℤ:=((za)/2)
  exact SZY (x0:=za) (x1:=zd) (x2:=ALW) (x3:=zk) (x4:=zs) (x5:=zv)
   om0
   (OB r65)
   (OB no)
 .let ALW:ℤ:=((za)/2)
  exact SZZ (x0:=za) (x1:=zd) (x2:=ALW) (x3:=zk) (x4:=zs) (x5:=zv)
   om0
   (OB r65)
   (OB no)
private abbrev L8:=(s 8 16 24 0x2b031200090212949009020112030600060409020801100c0801040008010803030105010101010d0400040203010202)
private abbrev LP:=(s 7 14 26 0xa0c3010c0182180548501824681100020008049070c08403180050218006020400204080830c480c904040010c)
private abbrev L9:=(d 164 (s 7 12 26 0x50092181545010910110408610630330030108910118010020210028128260110010038c101203) LP)
private abbrev LC:=(s 7 12 27 0x804403704700b1c20386660908110b70240340440110120420270208010208570120020060c081103)
private abbrev LI:=(s 7 14 28 0xc011400040a1046c03b206199e09060430b840880348112011804404100a10202081866c04c00300180408002060204103)
private abbrev LL:=(s 7 13 26 0x702404500b06ca070666048a04a02309201180ce087031820c0880460050108154069042001018c02c03)
private def K3 (a b c:ℤ):Prop:=(a>=b\/a>=c)/\(b>=a\/b>=c)/\(c>=a\/c>=b)
theorem OpX {NQ OR zF zH zQ zR zT zU zX zY NN za zb zd ze zg Ki zh zi zk zl zm zo zs NC zv zy KQ LO:ℤ} (st:uev ze zi zb zH)
 (dji:0<=zd+zi)
 (Bu5:0<=KQ)
 (A2d:0<=zy)
 (Bir:0<=zF)
 (Aw1:zg=0\/KQ=0)
 (AfY:K3 ze (zy-4*KQ) (4*(zg-KQ)))
 (y75:2*zY=zo+2*zg-zl-2*za-4*zR)
 (BwY:0<=zg)
 (Cmv:0<zs->zl=2*zs-zo)
 (AIn:ze=1->zy=(if 0<zg then 1 else 0)/\zF=(if 0<Ki then 1 else 0))
 (AKp:K3 zX zY 0)
 (ATh:K3 zU NN zY)
 (D9U:zl<=2*zs-zo)
 (eqO:zo=2*zd+zF)
 (r4:(((zm>0)/\(((za+ze)-zi)<zm))->(((((za+ze)-zi)-zm)%2)=0)))
 (r5:(za>=0))
 (r6:(zh>=(-zi)))
 (r7:A6j za zh zo zy)
 (r8:AaU NC zo zg)
 (NG:A7d zm NC)
 (NZ:BAJ zm zi zk)
 (OI:BNt zl zm NC zi)
 (Pc:(zy<=1))
 (OP:(LO>=0))
 (LQ:A6k zo zd zF)
 (Oc:AaU zQ zd Ki)
 (Ot:(((NC-zm)<((zm+1)/2))->((((NC-zm)-zi)-za)=(2*zR))))
 (PM:BIz zo zg za zR NC zm zQ)
 (Qo:(zg>=0))
 (VH:BiE zT zk zi)
 (Tw:BgD zo zg za zR NC zm ze zi zQ)
 (PZ:BLU zX zk zH za zR)
 (Rb:BC3 zU zo zg zT za zR)
 (TM:BGS NN zo zg KQ za zR)
 (St:BE9 zX zY)
 (Sx:BC1 zU NN zY)
 (r50:(((ze=1)/\(zi=0)/\(za=1)/\((zh%4)=0)/\(zh<(2*zm)))->(zm<=1)))
 (Yh:AYp Ki LO)
 (Vh:(zg=Ki))
 (Ux:(zy=zF))
 (r57:(zl<=((2*zs)-zo)))
 (ZF:((zs>0)->(zl=((2*zs)-zo))))
 (Wi:(KQ=LO))
 (r61:(((((((((15*zk)-(20*zs))+(3*za))+(6*zd))+(2*zo))-(za%2))+(50*zi))-(2*zb))>=0))
 (r65:(((((((2*zk)-zs)+za)+zd)+(6*zi))+zv)>=0))
 (r66:((((((3*zk)+(2*za))-(4*(za%2)))+(12*zi))+(2*zv))>=0))
 (iW:(((((((((3*zk)-(1*zl))+(1*za))-(1*zd))-(3*(za%2)))+(12*zi))+(1*zH))+(1*zv))>=0))
 (kQ:(((((((4*zk)-(1*zl))+(2*za))-(1*(za%2)))+(13*zi))+(2*zv))>=0))
 (qJ:(((zR-zT)%4)=0))
 (Zt:((zX%4)=0))
 (r79:(((zR+zT)-((zR-zT)%8))<=zv))
 (lF:(((zg-KQ)%8)=0))
 :0<=(((((((((0+(4*zk))+((-1)*zl))+(2*za))+((-2)*zd))+(1*zo))+((-6)*(za%2)))+(18*zi))+(2*zH))+(2*zv)):=by
 by_contra! no
 unfold uev at st
 rcases st with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
 .let WQ:ℤ:=((za+0-0-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(max (0) (NC-oR-za))
  let AYg:ℤ:=((1+sZ)/2)
  let AC3:ℤ:=(max (0) (NC-oR-za-0+0))
  let A7v:ℤ:=((1+AC3)/2)
  let ALW:ℤ:=((za)/2)
  let AE1:ℤ:=((zR-zT)/4)
  let AGb:ℤ:=((zR-zT)/8)
  let ADj:ℤ:=((zg-KQ)/8)
  exact Gap74.uci (b 20 (b 10 (b 5 (b 2 (b 1 (l zF) (l zQ)) (b 3 (l zR) (b 4 (l zT) (l zU)))) (b 7 (b 6 (l zX) (l zY)) (b 8 (l NN) (b 9 (l za) (l zd))))) (b 15 (b 12 (b 11 (l WQ) (l oR)) (b 13 (l AGb) (b 14 (l ADj) (l AYg)))) (b 17 (b 16 (l A7v) (l ALW)) (b 18 (l AE1) (b 19 (l zg) (l Ki)))))) (b 30 (b 25 (b 22 (b 21 (l zh) (l zk)) (b 23 (l zl) (b 24 (l zm) (l XL)))) (b 27 (b 26 (l sZ) (l AC3)) (b 28 (l zo) (b 29 (l zs) (l NC))))) (b 35 (b 32 (b 31 (l zv) (l zy)) (b 33 (l KQ) (b 34 (l LO) (l OR)))) (b 37 (b 36 (l ((zk)/2)) (l (zl/2))) (b 38 (l ((za+(0:ℤ)-(0:ℤ)-zm)/2)) (b 39 (l ((zm+1)/2)) (l NQ))))))) (b 118 (b 59 (b 29 (b 14 (b 7 (b 3 (b 1 (l (q (a (a lX KER) KAE))) (b 2 Kuk Kul)) (b 5 (b 4 (l (q (a (a KCD KB8) KAu))) Kun) (b 6 KSa (l (q (a (a KnK KBD) lX)))))) (b 10 (b 8 (l (o KQP (q (a (a KnM KEJ) KAY)))) (b 9 KnO Kpn)) (b 12 (b 11 KHr (l (q (a (a (a KAb KAv) KBD) lX)))) (b 13 (l (o KE7 (q (a (a (a KEb KAu) KEJ) KAY)))) KMX)))) (b 21 (b 17 (b 15 Kuo (b 16 (l (q (a lX KTS))) Kup)) (b 19 (b 18 Kuq Kus) (b 20 Kut (l (o Kcm (o (q (a lX KER)) (q (a (a KAY KB7) KAG)))))))) (b 25 (b 23 (b 22 KCR KSm) (b 24 (l (q (a (a (a lX KBq) KJa) KC7))) Kuu)) (b 27 (b 26 Kuv Kuw) (b 28 Kux Kuy))))) (b 44 (b 36 (b 32 (b 30 Kfu (b 31 KCc KMv)) (b 34 (b 33 KPC Kuz) (b 35 Ku0 (l (o (q (a KkE KEJ)) Ku1))))) (b 40 (b 38 (b 37 (l (o (q (a KkE KEJ)) Ku2)) Ku4) (b 39 KM5 Ku5)) (b 42 (b 41 (l (q (a (a Ku6 KC8) KC5))) (l (q (a (a (a KDA KBt) KDB) KDC)))) (b 43 Ku7 Ku8)))) (b 51 (b 47 (b 45 Ku9 (b 46 KDQ KDS)) (b 49 (b 48 KDT KDW) (b 50 KvA KvB))) (b 55 (b 53 (b 52 KvC (l (q KKG))) (b 54 KvD KvE)) (b 57 (b 56 KvF KvG) (b 58 KvH KvI)))))) (b 88 (b 73 (b 66 (b 62 (b 60 KvJ (b 61 KvK (l (q (a (a (a (a (a KNi KES) KDB) KEL) KNs) KAf))))) (b 64 (b 63 KvL KvM) (b 65 KvN KvO))) (b 69 (b 67 (l (q (a (a (a (a (a (a (a KEC KBu) KB0) KcY) KFl) KEO) KIR) (m (-12) KBa)))) (b 68 KLy KRS)) (b 71 (b 70 (l (o (q (a KFV KBG)) (q (a KB7 KBE)))) KE6) (b 72 KvP KfI)))) (b 80 (b 76 (b 74 KEn (b 75 KGJ (l (o (q (a KFQ KAS)) (q (a KBw KAD)))))) (b 78 (b 77 (l (o (q (a KP2 KCn)) (q (a KP3 KCm)))) KEk) (b 79 Keh KvQ))) (b 84 (b 82 (b 81 KvR (l (o (q (a (k 38) KEf)) (q (a KvS KCD))))) (b 83 (l (o (q (a KvT KB3)) (q (a KvU KBt)))) (l (o (q (a Ke9 KEJ)) (q (a KvV KBD)))))) (b 86 (b 85 KvY KvZ) (b 87 (l (o (q (a Kva KAx)) (q (a KKr KAw)))) Kvb))))) (b 103 (b 95 (b 91 (b 89 (l (o (q (a Kvc KAi)) (q (a KLu KAf)))) (b 90 (l (o (q (a KVp KEJ)) (q (a KVq KBD)))) Koq)) (b 93 (b 92 (l (o (q (a KuI KEJ)) (q (a Kvd KBD)))) (l (o (q (a KBx KIB)) (q (a (a (a KFQ KAq) KAx) KG1))))) (b 94 (l (o (q (a Kve KAi)) (q (a Kvf KAf)))) (l (o (q (a (k 37) KER)) (q (a Kvg KB7))))))) (b 99 (b 97 (b 96 KF3 KEs) (b 98 Kvh (l (o (q (a (k 67) KDN)) (q (a (k (-68)) KBV)))))) (b 101 (b 100 (l (o (q (a (k 51) KBk)) (q (a Kvi KBQ)))) Kvj) (b 102 Kvk (l (o (q (a (a (a (a (a (a (a KN6 lX) KEL) KBD) KCN) KBh) KDs) KAv)) (q (a (a (a (a (a (a (a KN4 KAY) yO) KEJ) KBa) KEH) KEO) KAu)))))))) (b 110 (b 106 (b 104 (l (o (q (a KLG KEJ)) (q (a KLH KBD)))) (b 105 (l (o (q (a Kvl KAS)) (q (a KfB KAD)))) (l (o (q (a KdH KDt)) (q (a KXV KBe)))))) (b 108 (b 107 Kvm (l (o (q (a KsI KCn)) (q (a KsJ KCm))))) (b 109 KFL (l (o (q (a Kvn KAt)) (q (a KVe KAq))))))) (b 114 (b 112 (b 111 (l (o (q (a Kvf KCn)) (q (a Kve KCm)))) (l (o (q (a (k 131) KEf)) (q (a (k (-132)) KCD))))) (b 113 (l (o (q (a (k 86) KDN)) (q (a Kvo KBV)))) (l (o (q (a Kpk KEH)) (q (a KiE KBh)))))) (b 116 (b 115 Kvp (l (o (q (a (a Knm KAw) KIB)) (q (a (a Knn KAx) KG1))))) (b 117 (l (o (q (a (a KGT KAw) KIB)) (q (a (a KGU KAx) KG1)))) (l (o (q (a (k 96) KB3)) (q (a (k (-97)) KBt))))))))))) (b 177 (b 147 (b 132 (b 125 (b 121 (b 119 (l (o (q (a Kvq KAS)) (q (a (k 47) KAD)))) (b 120 (l (o (q (a KYz KAS)) (q (a (k 46) KAD)))) Kvr)) (b 123 (b 122 KFx Kvs) (b 124 (l (o (q (a KLp KEJ)) (q (a Kub KBD)))) (l (o (q (a (k (-128)) KAi)) (q (a (k 127) KAf))))))) (b 128 (b 126 KWP (b 127 (l (o (q (a Kvf KEJ)) (q (a Kve KBD)))) (l (o (q (a (k 72) KBk)) (q (a KuM KBQ)))))) (b 130 (b 129 KL4 (l (o (q (a (k (-137)) KAi)) (q (a (k 136) KAf))))) (b 131 (l (o (q (a (k 102) KB3)) (q (a Kvt KBt)))) Kvu)))) (b 139 (b 135 (b 133 (l (o (q (a (k 53) KDI)) (q (a (k (-54)) KBd)))) (b 134 Kvv (l (o (q (a (k 101) KER)) (q (a (k (-102)) KB7)))))) (b 137 (b 136 (l (o (q (a KuJ KEH)) (q (a Kvw KBh)))) (l (o (q (a KfB KEH)) (q (a Kvl KBh))))) (b 138 (l (o (q (a Kve KAS)) (q (a Kvf KAD)))) (l (o (q (a Kvi KAS)) (q (a (k 51) KAD))))))) (b 143 (b 141 (b 140 (l (o (q (a (k 101) KDN)) (q (a (k (-102)) KBV)))) (l (o (q (a (k (-104)) KAx)) (q (a (k 103) KAw))))) (b 142 (l (o (q (a (k (-51)) KAS)) (q (a KKp KAD)))) (l (o (q (a (k (-136)) KAi)) (q (a (k 135) KAf)))))) (b 145 (b 144 (l (o (q (a (k 105) KB3)) (q (a (k (-106)) KBt)))) (l (o (q (a KN5 KIB)) (q (a KN7 KG1))))) (b 146 (l (o (q (a (k 78) KBk)) (q (a Kvx KBQ)))) (l (o (q (a (k 52) KEJ)) (q (a (k (-53)) KBD))))))))) (b 162 (b 154 (b 150 (b 148 (l (o (q (a (k 53) KEJ)) (q (a (k (-54)) KBD)))) (b 149 KGF (l (o (q (a (k 128) KDN)) (q (a (k (-129)) KBV)))))) (b 152 (b 151 (l (o (q (a (k (-61)) KAS)) (q (a (k 60) KAD)))) KdI) (b 153 (l (o (q (a (k 130) KB3)) (q (a (k (-131)) KBt)))) (l (o (q (a (k (-168)) KAi)) (q (a (k 167) KAf))))))) (b 158 (b 156 (b 155 (l (o (q (a KKs KDt)) (q (a KT6 KBe)))) (l (o (q (a (k (-138)) KAx)) (q (a (k 137) KAw))))) (b 157 (l (o (q (a Kvy KEH)) (q (a Kvz KBh)))) (l (o (q (a (k (-174)) KAi)) (q (a (k 173) KAf)))))) (b 160 (b 159 (l (o (q (a (k 97) KBk)) (q (a (k (-98)) KBQ)))) (l (o (q (a KFE KEi)) (q (a KFF KBN))))) (b 161 (l (o (q (a (k (-80)) KAS)) (q (a (k 79) KAD)))) (l (o (q (a (k 240) KES)) (q (a (k (-241)) KB0)))))))) (b 169 (b 165 (b 163 (l (o (q (a (k 120) KBk)) (q (a (k (-121)) KBQ)))) (b 164 (l (o (q (a (k 240) KEf)) (q (a (k (-241)) KCD)))) (l (o (q (a (k 161) KER)) (q (a (k (-162)) KB7)))))) (b 167 (b 166 (l (o (q (a (k 40) KBp)) (q (a Kv0 KBo)))) Kv1) (b 168 (l (o (q (a (k (-217)) KAi)) (q (a (k 216) KAf)))) (l (o (q (a (k 87) KAv)) (q (a (k (-88)) KAu))))))) (b 173 (b 171 (b 170 (l (o (q (a (k 84) KEJ)) (q (a (k (-85)) KBD)))) Kv2) (b 172 Kv3 (l (o (q (a Kvy KDt)) (q (a Kvz KBe)))))) (b 175 (b 174 (l (o (q (a KIZ KEi)) (q (a KIY KBN)))) (l (o (q (a (k 224) KDN)) (q (a (k (-225)) KBV))))) (b 176 (l (o (q (a (k 225) KB3)) (q (a (k (-226)) KBt)))) (l (o (q (a KZD KFG)) (q (a KZE KBI)))))))))) (b 207 (b 192 (b 184 (b 180 (b 178 (l (o (q (a (k 226) KB3)) (q (a (k (-227)) KBt)))) (b 179 (l (o (q (a KuY KDt)) (q (a Kv4 KBe)))) (l (o (q (a (k (-57)) KAt)) (q (a (k 56) KAq)))))) (b 182 (b 181 (l (o (q (a (k 42) KDt)) (q (a Ka8 KBe)))) (l (o (q (a (k 229) KB3)) (q (a (k (-230)) KBt))))) (b 183 Kv5 (l (o (q (a (k 57) KBp)) (q (a (k (-58)) KBo))))))) (b 188 (b 186 (b 185 (l (o (q (a (a (k (-51)) KEi) KBh)) (q (a (a KKp KBN) KEH)))) (l (o (q (a (k 348) KEf)) (q (a (k (-349)) KCD))))) (b 187 (l (o (q (a (k 116) KEJ)) (q (a (k (-117)) KBD)))) (l (o (q (a (k 175) KBk)) (q (a (k (-176)) KBQ)))))) (b 190 (b 189 (l (o (q (a (k (-235)) KAx)) (q (a (k 234) KAw)))) (l (o (q (a (k 351) KEf)) (q (a (k (-352)) KCD))))) (b 191 (l (o (q (a (k 176) KBk)) (q (a (k (-177)) KBQ)))) (l (o (q (a (a (a KGD KAx) KBJ) Kdm)) (q (a (a KDf KDe) Kdl)))))))) (b 199 (b 195 (b 193 (l (o (q (a (k 58) KBp)) (q (a Kv6 KBo)))) (b 194 (l (o (q (a Kv7 KIB)) (q (a Kv8 KG1)))) KsH)) (b 197 (b 196 Kv9 (l (o (q (a (a (a (a (a (a (a KA6 KAt) KEL) KAS) KBT) KEH) KER) KAu)) (q (a (a (a (a (a (a (a KEd KAq) yO) KAD) KCG) KBh) KB7) KAv))))) (b 198 (l (o (q (a KaB KAS)) (q (a KLt KAD)))) Kca))) (b 203 (b 201 (b 200 KwA KwB) (b 202 KfG (l (o (q (a Kvd KAS)) (q (a KuI KAD)))))) (b 205 (b 204 (l (o (q (a KwC KAS)) (q (a KwD KAD)))) (l (o (q (a KLG KDt)) (q (a KLH KBe))))) (b 206 (l (o (q (a (k 115) KDN)) (q (a (k (-116)) KBV)))) KwE))))) (b 222 (b 214 (b 210 (b 208 (l (o (q (a KuJ KDt)) (q (a Kvw KBe)))) (b 209 KP7 (l (o (q (a KKE KJ9)) (q (a KCK KJ8)))))) (b 212 (b 211 (l (o (q (a (k 65) KEJ)) (q (a KwF KBD)))) (l (o (q (a KvT KDt)) (q (a KvU KBe))))) (b 213 (l (o (q (a (k 147) KDN)) (q (a (k (-148)) KBV)))) KwG))) (b 218 (b 216 (b 215 (l (o (q (a KKr KDt)) (q (a Kva KBe)))) KwH) (b 217 (l (o (q (a (k 179) KDN)) (q (a (k (-180)) KBV)))) (l (o (q (a KVp KFG)) (q (a KVq KBI)))))) (b 220 (b 219 (l (o (q (a (k 37) KDt)) (q (a Kvg KBe)))) (l (o (q (a (k 97) KEJ)) (q (a (k (-98)) KBD))))) (b 221 KwJ (l (o (q (a (a KdD KCN) KB7)) (q (a (a KdE KBa) KER)))))))) (b 229 (b 225 (b 223 KFe (b 224 KJb KHb)) (b 227 (b 226 KFk KwK) (b 228 KwL KwM))) (b 233 (b 231 (b 230 KJD (l (o (q (a (a (a (a (a KFJ KAY) KEL) KIJ) KBQ) KAi)) (q (a (a (a (a (a KFK lX) yO) KHO) KBk) KAf))))) (b 232 (l (o KwN KwO)) (l (o (q (a (a (a (a (a (a (a KAt KAY) yO) KEJ) KBa) KEH) KEO) KAu)) (q (a (a (a (a (a (a (a KGD lX) KEL) KBD) KCN) KBh) KDs) KAv)))))) (b 235 (b 234 KwP (l (o (q (a KAY KSk)) (q (a KE3 KTS))))) (b 236 (l (o (q (a KId KBI)) (q (a (a KEC KIb) KFG)))) (l (o (q (a KK8 KDt)) (q (a (a KEC (m (-6) KBN)) KBe)))))))))))) (d 234 (s 8 11 7 0x18254e9064084010aa1f) (d 67 (s 6 8 3 0xad4450) (d 230 (d 55 (s 8 11 11 0xa8a005048010120010042a81900a16) (d 231 (d 229 (d 121 (s 7 12 10 0x86bc35600086104081513507301316) (d 4 (s 7 10 9 0x1e74d9844011c6088b82c84) (d 36 (s 7 9 14 0x20b669b612018440c4209028025a0302) (d 35 (s 7 9 14 0x20b669b612018440c4607028025a0302) (d 232 (s 8 12 10 oJ) (d 235 (d 226 (d 7 (d 70 (d 68 (s 8 13 22 rZ) (d 47 (s 7 11 17 jY) (s 7 12 20 0x303201101568132201801081102205104402203205201100205081095084))) (s 6 8 3 0xbd4047)) (s 8 14 22 0xac0d200240929e08146001810902200500c200440020048030c04501040410d10004020c04202)) (d 47 (d 77 (d 68 (d 70 (s 8 13 22 rZ) (d 7 (s 6 8 3 0xbd4047) L8)) (s 7 11 17 jY)) (s 8 15 22 0x9000290c0140c0430504050c041800303060408040c006008900080210002008c000c02482c1808c02)) (d 70 (s 7 12 20 0x80240310136813220308030010d40220320520130020518020128850b184) (d 7 (s 6 8 3 0xbd4047) (d 77 L8 (d 227 (d 12 (s 8 14 28 0x800920110044002002c9e1804c0010202022004c02200c80308044013000601200c6002004a081808100040c2000808604) (d 208 (d 236 (s 8 15 27 0x20028012e0114005800480989e2402600050002070a045804c0112032406300ce000c012c063800a009a081c0418003038e04) (s 8 13 25 0x8008012004400200180b044d1cc001040408402c02301980cc06800300880c8004012038800816404)) (s 8 13 22 0x1400802080100202248c3000404416404101881c8044031001004c0e600401080040e204))) (s 8 14 3 0x19580e4413))))))) (s 7 12 15 0x80240080736533608111c10608020138530160050b084))))))) (d 4 (s 8 11 12 0x7428030240080d0560120320241785a04) (d 35 (s 8 11 13 0x4065370110030682280e0120021582d00a02) (d 36 (s 8 10 14 0x80206a6f048030440610812028011680602) (d 232 (s 8 12 10 oJ) (d 233 (d 226 (d 7 (d 70 (d 68 (s 8 14 21 oK) (d 47 (d 227 (s 8 13 21 0x501080200c52e401800980440460010318090044022001014804402303080440aa10) (s 8 16 22 tY)) (s 8 13 21 0x400100a80c52e4018008c04404407201200880640520088008044020808424c16104))) (s 6 8 3 0xbd4047)) (s 8 13 21 0x90294f0801208600303280a0188012002009404301280840420ab072001008602202)) (d 227 (s 8 11 3 0x404804e2) (d 77 (d 7 (d 70 (d 68 (s 8 14 21 oK) (d 47 (s 8 16 22 (KB tY 328 0x1b)) (s 8 14 22 0x20004001401403125c801800460110088072009002200c805200440020088020804209302c204))) (s 6 8 3 0xbd4047)) (s 8 16 23 0x90212949009020009001203060006060a02100c0801040008020a0203010501010101050b070400040203010202)) (s 8 14 3 0x19580e4413)))) (s 8 11 7 0x80d5110b20085507610))))))) (s 8 11 3 0x129d96112))) (s 8 11 7 0x8154e90b20085507610)))) ⟨⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR1 r4⟩⟩⟩,⟨⟨⟨OR1 r5,OR1 r6⟩,⟨OR1 r7,OR1 r7⟩⟩,⟨⟨OR1 r8,OR1 r8⟩,⟨OR1 NZ,OR1 OI⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 Pc,⟨OR1 OP,OR1 LQ⟩⟩,⟨⟨OR1 LQ,OR1 Oc⟩,⟨OR1 Oc,OR1 Ot⟩⟩⟩,⟨⟨⟨OR1 Ot,OR1 PM⟩,⟨OR1 Qo,OR1 Tw⟩⟩,⟨⟨OR1 PZ,OR1 PZ⟩,⟨OR1 Rb,OR1 Rb⟩⟩⟩⟩,⟨⟨⟨OR1 TM,⟨OR1 St,OR1 St⟩⟩,⟨⟨OR1 Sx,OR1 Sx⟩,⟨OR1 Yh,OR1 Vh⟩⟩⟩,⟨⟨⟨OR1 Vh,OR1 Ux⟩,⟨OR1 Ux,OR1 r57⟩⟩,⟨⟨OR1 ZF,OR1 Wi⟩,⟨OR1 Wi,OR1 r61⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 r65,⟨OR1 r66,OR1 iW⟩⟩,⟨⟨OR1 kQ,OR1 qJ⟩,⟨OR1 r79,OR1 lF⟩⟩⟩,⟨⟨OR1 no,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR1 dji,⟨OR1 Bu5,OR1 A2d⟩⟩,⟨⟨OR1 Bir,OR1 Aw1⟩,⟨(by unfold K3 at AfY;clear * - AfY;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR1 y75⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let WQ:ℤ:=((za+1-0-zm)/2)
  let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(max (0) (NC-oR-za))
  let AYg:ℤ:=((1+sZ)/2)
  let AC3:ℤ:=(max (0) (NC-oR-za-1+0))
  let A7v:ℤ:=((1+AC3)/2)
  let ATU:ℤ:=((zh)/4)
  let ALW:ℤ:=((za)/2)
  let AE1:ℤ:=((zR-zT)/4)
  let AGD:ℤ:=((zX)/4)
  let AGb:ℤ:=((zR-zT)/8)
  let ADj:ℤ:=((zg-KQ)/8)
  exact Gap74.uci (b 21 (b 10 (b 5 (b 2 (b 1 (l zF) (l zQ)) (b 3 (l zR) (b 4 (l zT) (l zU)))) (b 7 (b 6 (l zX) (l zY)) (b 8 (l NN) (b 9 (l za) (l zd))))) (b 15 (b 12 (b 11 (l WQ) (l oR)) (b 13 (l AGD) (b 14 (l AGb) (l ADj)))) (b 18 (b 16 (l AYg) (b 17 (l A7v) (l ATU))) (b 19 (l ALW) (b 20 (l AE1) (l zg)))))) (b 31 (b 26 (b 23 (b 22 (l Ki) (l zh)) (b 24 (l zk) (b 25 (l zl) (l zm)))) (b 28 (b 27 (l XL) (l sZ)) (b 29 (l AC3) (b 30 (l zo) (l zs))))) (b 36 (b 33 (b 32 (l NC) (l zv)) (b 34 (l zy) (b 35 (l KQ) (l LO)))) (b 39 (b 37 (l OR) (b 38 (l ((zk)/2)) (l (zl/2)))) (b 40 (l ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (b 41 (l ((zm+1)/2)) (l NQ))))))) (b 118 (b 59 (b 29 (b 14 (b 7 (b 3 (b 1 (l (q (a (a KUk KEN) KAE))) (b 2 (l (q (a (a KAY KCK) KAG))) (l (q (a KEP KBE))))) (b 5 (b 4 (l (q (a KEN KBG))) (l (q (a (a KAb KCL) KCe)))) (b 6 (l (o KE7 (q (a KwQ KC7)))) KJh))) (b 10 (b 8 (l (q (a KwR lX))) (b 9 (l (o KGy (q (a KwS KAY)))) KQX)) (b 12 (b 11 KC3 (l (q (a (a (a KM0 KC7) KBD) lX)))) (b 13 (l (o KJs (q (a (a (a KRE KCe) KEJ) KAY)))) (l (q (a KM0 KTS))))))) (b 21 (b 17 (b 15 (l (q (a KBk KSk))) (b 16 (l (q (a KB0 KBf))) (l (q (a KUE KDn))))) (b 19 (b 18 (l (q (a lX KOF))) (l (q (a KKZ KMx)))) (b 20 (l (q (a KBM Kcr))) (l (q (a KBV Kgm)))))) (b 25 (b 23 (b 22 (l (q (a Kur KDg))) (l (q (a (a KBq KAM) KXq)))) (b 24 (l (o KQP (o (q (a KUk KEN)) (q (a (a Kct KCK) KAG))))) KCR)) (b 27 (b 26 Kd5 (l (q (a (a (a lX KB0) KFo) KAF)))) (b 28 (l (q (a (a (a KAY KES) KCp) KAB))) (l (q (a (a KCe KAv) KDq)))))))) (b 44 (b 36 (b 32 (b 30 (l (q (a (a KC7 KAu) KBr))) (b 31 (l (q (a KEN KD4))) (l (q (a KBE KB7))))) (b 34 (b 33 KwT KMt) (b 35 KLS (l (q (a (a KAu KCk) KA6)))))) (b 40 (b 38 (b 37 (l (q (a (a KAv KFl) KA2))) (l (q (a KFn KIJ)))) (b 39 (l (q (a KCo KHO))) (l (o KwU (q (a (a (a KCe KEN) KAY) KCr)))))) (b 42 (b 41 (l (o KwU (q (a (a (a KC7 KCK) lX) KCs)))) (l (q (a (a KwV KBW) KCm)))) (b 43 (l (q (a KAw KB7))) (l (q (a (a KwV KBa) KCm))))))) (b 51 (b 47 (b 45 (l (q (a (a (a KC6 KER) KC8) KC5))) (b 46 (l (q (a (a (a KDA KB7) KDB) KDC))) (l (q (a (a (a (a Kpt KDq) KAx) lX) KCs))))) (b 49 (b 48 (l (q (a (a (a (a (a KDH KAu) KBr) KAw) KAY) KCr))) (l (q (a (a (a (a (a KBd KAv) KHM) KAM) lX) KAq)))) (b 50 (l (q (a (a (a (a (a KDI KAu) KBq) KAI) KAY) KAt))) KDQ))) (b 55 (b 53 (b 52 KDS KDT) (b 54 KDW (l (o KPn (o (q KZp) (o (q (a KET KDn)) (o (q (a KJJ KBf)) (o (q (a KB0 KCL)) (q Kdq))))))))) (b 57 (b 56 (l (o KKC KBB)) (l (q (a KBq KB3)))) (b 58 (l (q (a KHM KBt))) Kpu)))))) (b 88 (b 73 (b 66 (b 62 (b 60 Kpv (b 61 (l (q (a (a KEf KI2) KAv))) (l (o KQt (q (a (a KCD KIR) KAu)))))) (b 64 (b 63 Kpw Kpx) (b 65 (l (q (a (a (a (a (a (m 15 KB7) (m (-20) KAf)) KC8) KDd) KCp) KMx))) (l (q (a (a (a (a KCB KAi) lX) yO) KCf)))))) (b 69 (b 67 (l (q (a (a (a KwW KDB) KBl) KGC))) (b 68 (l (q (a (a (a (a (a KwW KEf) KDB) KEL) (m 6 KBh)) KCf))) (l (q (a (a (a (a KwX KEf) lX) KMx) KGC))))) (b 71 (b 70 (l (q (a KDf KTf))) (l (q (a KDN Kgn)))) (b 72 (l (q (a (a KMA KBO) KCf))) (l (q (a (a KHM KAI) KOZ))))))) (b 80 (b 76 (b 74 (l (q (a (a (a (a (a (a (a KEC Kcg) KCD) KcY) KFl) KAv) KD8) (m (-12) KBh)))) (b 75 KJ7 (l (o (q (a KKE KBG)) (q (a KCK KBE)))))) (b 78 (b 77 KvP Koq) (b 79 KGJ KEk))) (b 84 (b 82 (b 81 KE6 (l (o (q (a KJW KEY)) (q (a (a KSM KDs) KEZ))))) (b 83 KVo KSB)) (b 86 (b 85 Ka2 (l (o (q (a KVe KDN)) (q (a Kvn KBV))))) (b 87 KfG (l (o (q (a KP2 KBp)) (q (a KP3 KBo))))))))) (b 103 (b 95 (b 91 (b 89 (l (o (q (a KKr KEN)) (q (a Kva KCK)))) (b 90 KVs KFL)) (b 93 (b 92 KL1 (l (o (q (a Kdo KDn)) (q (a KUC KBf))))) (b 94 (l (o (q (a Ktw KC7)) (q (a KwY KCe)))) (l (o (q (a KvT KEJ)) (q (a KvU KBD))))))) (b 99 (b 97 (b 96 KwZ Kv1) (b 98 (l (o (q (a (k 86) KEf)) (q (a Kvo KCD)))) (l (o (q (a (k (-62)) KAx)) (q (a (k 61) KAw)))))) (b 101 (b 100 Kwa Kv2) (b 102 (l (o (q (a Kvy KEJ)) (q (a Kvz KBD)))) (l (o (q (a (k 34) KCn)) (q (a Kpm KCm)))))))) (b 110 (b 106 (b 104 Kvj (b 105 Kwb (l (o (q (a (a (a KIZ KAt) KAw) KDg)) (q (a (a (a KIY KAq) KAx) KBO)))))) (b 108 (b 107 (l (o (q (a KLG KBp)) (q (a KLH KBo)))) (l (o (q (a (k (-75)) KAx)) (q (a (k 74) KAw))))) (b 109 (l (o (q (a (k 109) KEb)) (q (a (k (-110)) KAb)))) (l (o (q (a Kvz KAS)) (q (a Kvy KAD))))))) (b 114 (b 112 (b 111 (l (o (q (a KuI KB3)) (q (a Kvd KBt)))) Kn2) (b 113 (l (o (q (a KVe KFG)) (q (a Kvn KBI)))) (l (o (q (a KT6 KAt)) (q (a KKs KAq)))))) (b 116 (b 115 KvY KFx) (b 117 (l (o (q (a (k 92) KDN)) (q (a Kwc KBV)))) (l (o (q (a (k 95) KER)) (q (a (k (-96)) KB7))))))))))) (b 177 (b 147 (b 132 (b 125 (b 121 (b 119 (l (o (q (a KFB KEi)) (q (a KFC KBN)))) (b 120 (l (o (q (a (a KLE KBD) KEH)) (q (a (a KLD KEJ) KBh)))) Kwd)) (b 123 (b 122 KEs Kwe) (b 124 KwG Kv9))) (b 128 (b 126 (l (o (q (a (k 46) KEJ)) (q (a KYz KBD)))) (b 127 (l (o (q (a KoU KBp)) (q (a KXJ KBo)))) Kwf)) (b 130 (b 129 (l (o (q (a KsI KFG)) (q (a KsJ KBI)))) (l (o (q (a KPy KEi)) (q (a KPz KBN))))) (b 131 (l (o (q (a KKs KBp)) (q (a KT6 KBo)))) (l (o (q (a KFE KCG)) (q (a KFF KBT)))))))) (b 139 (b 135 (b 133 (l (o (q (a KUu KBp)) (q (a Kwg KBo)))) (b 134 (l (o (q (a KLG KEi)) (q (a KLH KBN)))) (l (o (q (a (k 150) KDN)) (q (a (k (-151)) KBV)))))) (b 137 (b 136 (l (o (q (a (a Ke9 KEO) KEY)) (q (a (a KvV KDs) KEZ)))) (l (o (q (a (k (-77)) KAS)) (q (a (k 76) KAD))))) (b 138 (l (o (q (a KvT KBp)) (q (a KvU KBo)))) Kwh))) (b 143 (b 141 (b 140 KwH (l (o (q (a (k 40) KHM)) (q (a Kv0 KBq))))) (b 142 (l (o (q (a KP3 KBm)) (q (a KP2 KBW)))) (l (o (q (a Kv0 KAt)) (q (a (k 40) KAq)))))) (b 145 (b 144 KuU (l (o (q (a (a Knm KAw) KDg)) (q (a (a Knn KAx) KBO))))) (b 146 (l (o (q (a (k 46) KFG)) (q (a KYz KBI)))) (l (o (q (a (k 97) KCn)) (q (a (k (-98)) KCm))))))))) (b 162 (b 154 (b 150 (b 148 (l (o (q (a (a KGT KAw) KDg)) (q (a (a KGU KAx) KBO)))) (b 149 (l (o (q (a KN5 KDg)) (q (a KN7 KBO)))) (l (o (q (a (a (a KOB KIh) KBo) KER)) (q (a (a (a KAw KIg) KBp) KB7)))))) (b 152 (b 151 (l (o (q (a (k 194) KER)) (q (a (k (-195)) KB7)))) (l (o (q (a (k (-195)) KAx)) (q (a (k 194) KAw))))) (b 153 (l (o (q (a (k 96) KDI)) (q (a (k (-97)) KBd)))) (l (o (q (a KLp KB3)) (q (a Kub KBt))))))) (b 158 (b 156 (b 155 Kwi (l (o (q (a (k (-198)) KAx)) (q (a (k 197) KAw))))) (b 157 (l (o (q (a Kve KAt)) (q (a Kvf KAq)))) (l (o (q (a (k 99) KC7)) (q (a (k (-100)) KCe)))))) (b 160 (b 159 (l (o (q (a Kvf KB3)) (q (a Kve KBt)))) (l (o (q KBe) (q KL0)))) (b 161 (l (o (q (a KIZ KCG)) (q (a KIY KBT)))) (l (o (q (a KZD KEi)) (q (a KZE KBN)))))))) (b 169 (b 165 (b 163 Kv5 (b 164 (l (o (q (a KBj KCG)) (q (a KSM KBT)))) (l (o (q (a (a (a (a (a (a KGD lX) KBI) KJ9) KBo) KHM) KAv)) (q (a (a (a (a (a (a KAt KAY) KFG) KJ8) KBp) KBq) KAu)))))) (b 167 (b 166 KEn (l (o (q (a (k 30) KFG)) (q (a Kwj KBI))))) (b 168 (l (o (q (a (k 64) KEJ)) (q (a Kwk KBD)))) (l (o (q (a KdH KEi)) (q (a KXV KBN))))))) (b 173 (b 171 (b 170 (l (o (q (a (k 93) KEJ)) (q (a (k (-94)) KBD)))) (l (o (q (a (k 45) KFG)) (q (a (k (-46)) KBI))))) (b 172 Kwl (l (o (q (a Kvy KBp)) (q (a Kvz KBo)))))) (b 175 (b 174 Kwm (l (o (q (a KKs KEi)) (q (a KT6 KBN))))) (b 176 (l (o (q (a KFB KCG)) (q (a KFC KBT)))) (l (o (q (a KfB KEi)) (q (a Kvl KBN)))))))))) (b 206 (b 191 (b 184 (b 180 (b 178 (l (o (q (a (k 75) KFG)) (q (a (k (-76)) KBI)))) (b 179 (l (o (q (a (k (-146)) KAS)) (q (a (k 145) KAD)))) (l (o (q (a (k 73) KHM)) (q (a (k (-74)) KBq)))))) (b 182 (b 181 (l (o (q (a KLt KCG)) (q (a KaB KBT)))) (l (o (q (a (k 81) KFG)) (q (a KKu KBI))))) (b 183 (l (o (q (a (k 161) KDI)) (q (a (k (-162)) KBd)))) (l (o (q (a (k 60) KBp)) (q (a (k (-61)) KBo))))))) (b 187 (b 185 (l (o (q (a Kv7 KDg)) (q (a Kv8 KBO)))) (b 186 (l (o (q (a (k 166) KEJ)) (q (a (k (-167)) KBD)))) (l (o (q (a (a KIf (m (-5) KBT)) KBq)) (q (a (a KBN (m 5 KBT)) KHM)))))) (b 189 (b 188 (l (o (q (a KVe KEi)) (q (a Kvn KBN)))) (l (o (q (a KUF KDn)) (q (a KT9 KBf))))) (b 190 (l (o (q (a (k 62) KFG)) (q (a (k (-63)) KBI)))) KF3)))) (b 198 (b 194 (b 192 (l (o (q (a (k 47) KBp)) (q (a Kvq KBo)))) (b 193 (l (o (q (a (k 69) KFG)) (q (a (k (-70)) KBI)))) (l (o (q (a (k 77) KFG)) (q (a (k (-78)) KBI)))))) (b 196 (b 195 (l (o (q (a (k 158) KEJ)) (q (a (k (-159)) KBD)))) (l (o (q (a KPy KCG)) (q (a KPz KBT))))) (b 197 (l (o (q (a (k 65) KBp)) (q (a KwF KBo)))) (l (o (q (a KsI KEi)) (q (a KsJ KBN))))))) (b 202 (b 200 (b 199 (l (o (q (a (k (-178)) KAS)) (q (a (k 177) KAD)))) (l (o (q (a (k 91) KHM)) (q (a (k (-92)) KBq))))) (b 201 Kwn (l (o (q (a (k 71) KBp)) (q (a (k (-72)) KBo)))))) (b 204 (b 203 (l (o (q (a Kvz KBN)) (q (a Kvy KEi)))) (l (o (q (a (k (-499)) KCg)) (q (a (k 498) KCf))))) (b 205 (l (o (q (a (k 388) KDN)) (q (a (k (-389)) KBV)))) (l (o (q (a (k 99) KB3)) (q (a (k (-100)) KBt))))))))) (b 221 (b 213 (b 209 (b 207 (l (o (q (a (a (k (-88)) KCG) KBq)) (q (a (a (k 87) KBT) KHM)))) (b 208 (l (o (q (a (k 592) KEf)) (q (a (k (-593)) KCD)))) (l (o (q (a (k 204) KC7)) (q (a (k (-205)) KCe)))))) (b 211 (b 210 (l (o (q (a (a (a (k (-192)) KA6) KCG) KCe)) (q (a (a (a (k 191) KA2) KBT) KC7)))) (l (o (q (a (k (-402)) KAx)) (q (a (k 401) KAw))))) (b 212 (l (o (q (a (k 300) KAi)) (q (a (k (-301)) KAf)))) (l (o (q (a (k 204) KCn)) (q (a (k (-205)) KCm))))))) (b 217 (b 215 (b 214 (l (o (q (a (a (a (a (k (-193)) KCm) KCG) KBq) KB3)) (q (a (a (a (a (k 192) KCn) KBT) KHM) KBt)))) (l (o (q (a (k 603) KEb)) (q (a (k (-604)) KAb))))) (b 216 (l (o (q (a (k (-102)) KAt)) (q (a (k 101) KAq)))) (l (o (q (a (a (a (a (a Kvw KAt) KBp) KB7) KEN) KDs)) (q (a (a (a (a (a KuJ KAq) KBo) KER) KCK) KEO)))))) (b 219 (b 218 (l (o (q (a (a (a (a (a (a KJ3 KBD) KBN) Kge) KB7) KEN) KDs)) (q (a (a (a (a (a (a Kee KEJ) KEi) Kgg) KER) KCK) KEO)))) (l (o (q (a (a KAA KIg) KBp)) (q (a (a KEM KIh) KBo))))) (b 220 KFe KAJ)))) (b 228 (b 224 (b 222 KSm (b 223 (l (o KQt (q (a (a KIR KAu) KCD)))) KCc)) (b 226 (b 225 (l (o KTu KAN)) (l (o KTu (q (a KAB KEC))))) (b 227 (l (o (q (a KBq KEC)) KFf)) (l (q (a (a (a (a (a KDE KAv) KDq) KCD) KC8) KC5)))))) (b 232 (b 230 (b 229 (l (q (a (a (a (a (a KDF KAu) KBr) KEf) KDB) KDC))) KZm) (b 231 KRy KFI)) (b 234 (b 233 KPr (l (o (q (a (a (a (a KKZ KEL) KB8) KAf) KCg)) (q (a (a (a (a KZp yO) KCB) KAi) KCf))))) (b 235 (l (o (q (a (a (a (a (a (a KAq lX) KBI) KJ9) KBo) KHM) KAv)) (q (a (a (a (a (a (a KFM KAY) KFG) KJ8) KBp) KBq) KAu)))) (l (o (q (a KFG KAt)) (q (a KFH KAq)))))))))))) (d 218 (d 74 (s 6 8 3 0xb14552) (d 225 (d 226 (s 8 9 2 0x201e1) (d 115 (s 7 12 10 0x86ec28600087104081515508301319) (d 229 (s 7 10 12 0x400824066b4a685801868388884312) (d 51 (s 7 10 13 0x100209019ad29a160061a074188884312) (d 5 (s 7 10 10 0x7ad2961500419976088d83085) (d 12 (d 190 (d 83 (s 7 11 16 0x20020980b2049487d049852004198140c40880988312) (d 231 (s 7 11 14 0x200900104405359295044090018641c22108312) (d 186 (d 230 (d 52 (s 7 12 19 0x60118610241f87048050210130030630650030250110a307301306612) (d 232 (s 8 16 20 0xa000300024010101100446021090030104012c01020702072204240006090207120112040c010c12) (s 8 13 20 0x8011004203001202224060220320390098066043019810c0440f100181060030c))) (s 7 11 21 0x400606410c00a188c2a44028010621c43b026042244398130640080992)) (d 52 L9 (d 232 (s 7 13 23 yG) (s 7 12 21 0x40220108150120251d30387018110320720260330430330430220c502100312)))))) (s 8 10 3 0x2b04010c)) (s 7 12 20 0x20010290166b22948530030660280c40440260208218a604200206081103))))))) (d 226 (d 224 (s 8 9 2 0x203e0) (d 5 (s 8 11 10 0x182a9160a8010331760443606105) (d 229 (s 8 11 16 0x40040500405522c198340e2110090040241383100c03) (d 233 (d 186 (d 51 (s 7 12 21 0x10040050440081f87020050010120218640710608840220040220960c201403) (d 230 (d 52 (s 7 12 18 0x60118112787048050430030630650030250110a307301303102612) (d 235 (d 115 (d 164 (s 7 15 25 0x3024e08340240fc81530b2100024027001202302458306040c020c2458107801e041e005808b040c0264303c08f03) (s 6 11 22 0xc2102105416cff155602a42050010040108a0420222c6018219263060983)) (s 7 12 19 0x8250020481f84632908050010120920710f20210020210930c101203)) (s 8 13 21 yH))) (s 8 11 14 0x20090140b24982a0040c81d0140c40e80503412))) (d 52 (d 12 (d 190 (d 83 (s 7 12 25 0x20050470051c20386620918110410650240320320020320420250218030218550360c181303) (d 51 (s 7 12 20 0x101100721866209401103400186206200102200202088207101102503512) L9)) (s 8 10 3 0x2b04010c)) (s 7 12 25 0x100504700420870201104186502403203200203204202502200382105503604100106201403)) (d 235 (d 83 (d 51 (d 234 (d 12 (d 190 LC (s 8 10 3 0x2b04010c)) LI) (s 7 13 23 0x4001014802190a199012e810801800402d003c3201ce0c6884010600604185181d830302303)) (d 12 (d 190 (d 115 (d 234 LC (s 7 12 26 0x80610631d20384692908110020020a30140420610020420130230018030218330130330c181303)) (s 7 12 23 0x10108120451d20384612908110b20240320420320420220210020210550330c101203)) (s 8 10 3 0x2b04010c)) (d 115 (d 234 LI (s 7 13 27 0x601870c921c237ca430230030018298028043830c008084016013000a00902181b0052069041000818a02a03)) (s 7 12 20 0xc0710136d41fc0c30a30240420618020420230210018c604100106101203)))) (d 51 (d 190 (s 7 14 22 0x10044831009e1d040f0663024b811c0d00710082033400403340820004101021031e000408f12) (d 12 (s 8 10 3 0x2b04010c) LL)) (d 190 (d 12 (d 164 (s 7 13 28 0x280821984301542d04044163024019810c021012021008604180181060060230260088004006041000818302303) (d 232 (s 7 13 23 yG) (d 222 (s 7 17 29 0x1b0036010880441060f000d80adc745e07281504280f0240a022500010503c08bc0663043181004005e082f02078109600960425855b81064344b024b03) (s 7 15 28 0x12061c042c086020902c074a01d01510a018240408a00040008243012803240848080801404280418085401502150ac0405409503)))) (s 7 14 25 0x3010a0450450742038198609080440b1408c032010803181060214084802008285500c90408002061204903)) (d 12 (s 8 10 3 0x2b04010c) LL)))) (s 8 13 21 yH)))) (s 8 11 7 0x81d4b90c20085d08612))))) (s 8 9 2 0x201e1)))) (s 8 11 3 0x131080913)) ⟨⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR1 r4,OR1 r5⟩⟩,⟨⟨OR1 r6,OR1 r7⟩,⟨OR1 r7,OR1 r8⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 r8,⟨OR1 NG,OR1 NZ⟩⟩,⟨⟨OR1 OI,OR1 Pc⟩,⟨OR1 OP,OR1 LQ⟩⟩⟩,⟨⟨⟨OR1 LQ,OR1 Oc⟩,⟨OR1 Oc,OR1 Ot⟩⟩,⟨⟨OR1 Ot,OR1 PM⟩,⟨OR1 VH,OR1 Tw⟩⟩⟩⟩,⟨⟨⟨OR1 PZ,⟨OR1 PZ,OR1 Rb⟩⟩,⟨⟨OR1 Rb,OR1 TM⟩,⟨OR1 TM,OR1 St⟩⟩⟩,⟨⟨⟨OR1 St,OR1 Sx⟩,⟨OR1 Sx,OR1 r50⟩⟩,⟨⟨OR1 Yh,OR1 Vh⟩,⟨OR1 Vh,OR1 Ux⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 Ux,⟨OR1 r57,OR1 ZF⟩⟩,⟨⟨OR1 Wi,OR1 Wi⟩,⟨OR1 r61,OR1 r65⟩⟩⟩,⟨⟨OR1 r66,⟨OR1 iW,OR1 kQ⟩⟩,⟨⟨OR1 qJ,OR1 Zt⟩,⟨OR1 r79,OR1 lF⟩⟩⟩⟩,⟨⟨⟨OR1 no,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩,⟨⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR1 dji,OR1 Bu5⟩⟩⟩⟩,⟨⟨⟨OR1 BwY,⟨OR1 Cmv,OR1 A2d⟩⟩,⟨⟨OR1 Aw1,OR1 AIn⟩,⟨OR1 AIn,OR1 y75⟩⟩⟩,⟨⟨⟨OR1 y75,(by unfold K3 at AKp;clear * - AKp;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega)⟩,⟨(by unfold K3 at ATh;clear * - ATh;simp only[present,seen,Expr.denote,Var.denote,RArray.get,Nat.ble];omega),OR0⟩⟩,⟨⟨OR0,OR0⟩,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 .let oR:ℤ:=((1+zm)/2)
  let XL:ℤ:=(max (0) (2*zm-NC))
  let sZ:ℤ:=(max (0) (NC-oR-za))
  let AYg:ℤ:=((1+sZ)/2)
  let AC3:ℤ:=(max (0) (NC-oR-za-1+0))
  let A7v:ℤ:=((1+AC3)/2)
  let ALW:ℤ:=((za)/2)
  let AE1:ℤ:=((zR-zT)/4)
  let AGD:ℤ:=((zX)/4)
  let AGb:ℤ:=((zR-zT)/8)
  let ADj:ℤ:=((zg-KQ)/8)
  exact Gap74.uci (b 20 (b 10 (b 5 (b 2 (b 1 (l zF) (l zQ)) (b 3 (l zR) (b 4 (l zT) (l zU)))) (b 7 (b 6 (l zX) (l zY)) (b 8 (l NN) (b 9 (l za) (l zd))))) (b 15 (b 12 (b 11 (l oR) (l AGD)) (b 13 (l AGb) (b 14 (l ADj) (l AYg)))) (b 17 (b 16 (l A7v) (l ALW)) (b 18 (l AE1) (b 19 (l zg) (l Ki)))))) (b 30 (b 25 (b 22 (b 21 (l zh) (l zk)) (b 23 (l zl) (b 24 (l zm) (l XL)))) (b 27 (b 26 (l sZ) (l AC3)) (b 28 (l zo) (b 29 (l zs) (l NC))))) (b 35 (b 32 (b 31 (l zv) (l zy)) (b 33 (l KQ) (b 34 (l LO) (l OR)))) (b 37 (b 36 (l ((zk)/2)) (l (zl/2))) (b 38 (l ((za+(1:ℤ)-(0:ℤ)-zm)/2)) (b 39 (l ((zm+1)/2)) (l NQ))))))) (b 47 (b 23 (b 11 (b 5 (b 2 (b 1 (l (q (a KER KAG))) Kbx) (b 3 Kun (b 4 KSa (l (q (a (a KnK KAD) lX)))))) (b 8 (b 6 (l (o KQP (q (a (a KnM KAS) KAY)))) (b 7 KnO Kpn)) (b 9 KHr (b 10 (l (q (a (a (a KMW KAv) KAD) lX))) (l (o KE7 (q (a (a (a KIa KAu) KAS) KAY)))))))) (b 17 (b 14 (b 12 KMX (b 13 Kuo Kup)) (b 15 Kuq (b 16 Kpq Kus))) (b 20 (b 18 Kut (b 19 KCR KSm)) (b 21 Kuu (b 22 Kuv Kuw))))) (b 35 (b 29 (b 26 (b 24 (l (q (a KER KCp))) (b 25 (l (q (a KAE KBt))) Kuy)) (b 27 Kfu (b 28 KCc KMv))) (b 32 (b 30 KPC (b 31 Kuz Ku0)) (b 33 (l (o (q (a KkE KAS)) Ku1)) (b 34 (l (o (q (a KkE KAS)) Ku2)) Ku4)))) (b 41 (b 38 (b 36 KM5 (b 37 (l (q (a KAw KBt))) Ku5)) (b 39 (l (q (a (a (a KJj KB3) KC8) KC5))) (b 40 (l (q (a (a (a KJl KBt) KDB) KDC))) Ku7))) (b 44 (b 42 Ku8 (b 43 Ku9 KDQ)) (b 45 KDS (b 46 KDT KDW)))))) (b 71 (b 59 (b 53 (b 50 (b 48 KvA (b 49 KvB KvC)) (b 51 (l (q KKG)) (b 52 KvD KvE))) (b 56 (b 54 KvF (b 55 KvG KvH)) (b 57 KvI (b 58 KvJ KvK)))) (b 65 (b 62 (b 60 (l (q (a (a (a (a (a (a KAA KNi) KES) KDB) KEL) KNs) KAf))) (b 61 KvL KvM)) (b 63 Kpy (b 64 KvN KvO))) (b 68 (b 66 (l (q (a (a (a (a (a (a (a KFK KBu) KB0) KcY) KFl) KEO) KIR) (m (-12) KBa)))) (b 67 KNe (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a (a KLK KC8) KC7) KER) KB0) KEL) KCn) KBo) KMx) (m (-6) KBt)) KCb) (m (-10) KBa)) KIT) Kdm)) (q (a (a (a (a (a (a (a (a (a (a (a (a (a KBW KDB) KCe) KB7) KES) yO) KCm) KBp) KOF) (m 6 KBt)) KCZ) (m 10 KBa)) (m 3 KAf)) Kdl)))))) (b 69 (l (o (q (a (a (a (a (a (a KER KEH) (m 7 KBN)) KAu) KB3) KB0) KAB)) (q (a (a (a (a (a (a KL5 KBh) (m (-7) KBN)) KAv) KBt) KES) KAF)))) (b 70 Kp2 KN3))))) (b 83 (b 77 (b 74 (b 72 (l (o (q (a (a (a (a (a (a (a (a (a (a KEC KLO) KMA) KFG) lX) KAv) KEH) KB7) KEL) KBp) KB3)) (q (a (a (a (a (a (a (a (a (a KLQ KNn) KBI) KAY) KAu) KBh) KER) yO) KBo) KBt)))) (b 73 (l (o (q (a (a (a (a (a KC7 KAv) KCk) KBp) KBQ) KDt)) (q (a (a (a (a (a KGQ KAu) KFl) KBo) KBk) KBe)))) (l (o (q (a (a (a (a (a (a (a (a (a KCr KAw) Kdl) KAD) KB3) KEL) KHE) KDH) KBQ) KTS)) (q (a (a (a (a (a (a (a (a (a KuT KAx) Kdm) KAS) KBt) yO) KHG) KDG) KBk) KSk)))))) (b 75 (l (o (q (a (a (a (a (a (a KFQ KFG) KBh) KIJ) KBQ) KAi) KTS)) (q (a (a (a (a (a (a KBw KBI) KEH) KHO) KBk) KAf) KSk)))) (b 76 KLy Keh))) (b 80 (b 78 (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a KFJ KB7) KBW) lX) KDs) KC7) (m (-5) KBt)) KCk) KBh) KIR) KBb) KB0) KAv)) (q (a (a (a (a (a (a (a (a (a (a (a (a KFK KER) KBm) KAY) KEO) KCe) (m 5 KBt)) KFl) KEH) KI2) KDl) KES) KAu)))) (b 79 KEk (l (o (q (a KFy KIg)) (q (a KBI KIh)))))) (b 81 (l (o KwO KwN)) (b 82 (l (o (q (a (a (a (a (a (a (a (a (a KCK KCG) KAv) KDs) KBh) KAD) KCn) KBo) KAt) KEJ)) (q (a (a (a (a (a (a (a (a (a KKE KBT) KAu) KEO) KEH) KAS) KCm) KBp) KAq) KBD)))) (l (o (q (a (a (a (a (a (a (a (a (a (a (a (a KB7 KAq) KAw) Kdl) KIb) KAv) KDs) KIJ) KB0) KBk) KEL) KAi) KBI)) (q (a (a (a (a (a (a (a (a (a (a (a (a KFV KAt) KAx) Kdm) KId) KAu) KEO) KHO) KES) KBQ) yO) KAf) KFG)))))))) (b 89 (b 86 (b 84 KFe (b 85 KJb (l (o KJs (q (a (a KCZ KDs) KB0)))))) (b 87 KHb (b 88 KwK (l (o KOR (q (a KCe KEC))))))) (b 92 (b 90 (l (o KWh KJC)) (b 91 KwM (l (o (q (a (a (a (a KAY KEL) KIJ) KBQ) KAi)) (q (a (a (a (a KE3 yO) KHO) KBk) KAf)))))) (b 93 Kek (b 94 Ka2 KwP))))))) (d 2 (s 5 8 10 0x625165404676622b8a22) (d 80 (s 6 9 3 0x449d850) (d 32 (s 5 8 13 0x8251854066924382402aca4140) (d 33 (s 5 9 15 0x2d20a806334508c24010c4020126290280) (d 75 (s 6 8 3 0xb8444d) (d 85 (s 5 7 12 0x41264e581150568e812ed) (d 92 (s 4 9 18 0x20a5a14a088440331b04a433110086100aae88240) (d 44 (s 6 9 3 0x4bcb84f) (d 94 (d 88 (d 89 (s 7 8 2 0x80d8) (d 45 (s 4 11 23 0x40580850100a884010381c344819a810840050900202194918852404986030e) (d 93 (s 4 11 19 0x202003011c26882240e22240cd71c40da244901b6180800c5092) (d 10 (s 4 9 23 0x408630122a386223239098463319908062210884ea0308c06e22) (s 4 9 21 0x1214d0a52a603328a1484202094432288402ab12011c6220))))) (d 82 (s 5 10 17 0x43300c084845711e0149c310820208633098b08480) (d 91 (d 89 (d 87 (s 7 8 2 0x81d7) (d 45 (s 4 8 18 0xc5a281ce2030243c323037a74070383b4170) (d 10 (s 4 10 24 0x88031080c184a0163cc008469088c218c6318dc1188221004c0c03710440) (s 4 12 27 0x8e012108030187280190424903030014b0823022432431837611820821c02820660c20c00c71c12e0)))) (s 7 8 2 0x80d8)) (s 5 8 7 0x42562c20564ecd)))) (s 5 8 7 0x47542c20564ecd)))))))))) ⟨⟨⟨⟨⟨⟨OR0,OR0⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR1 r5,OR1 r6⟩⟩,⟨OR1 r7,⟨OR1 r8,OR1 r8⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR1 NG,⟨OR1 NZ,OR1 OI⟩⟩,⟨OR1 Pc,⟨OR1 OP,OR1 LQ⟩⟩⟩,⟨⟨OR1 LQ,⟨OR1 Oc,OR1 Oc⟩⟩,⟨OR1 Ot,⟨OR1 Ot,OR1 PM⟩⟩⟩⟩,⟨⟨⟨OR1 Qo,⟨OR1 VH,OR1 Tw⟩⟩,⟨OR1 PZ,⟨OR1 PZ,OR1 Rb⟩⟩⟩,⟨⟨OR1 Rb,⟨OR1 TM,OR1 St⟩⟩,⟨OR1 St,⟨OR1 Sx,OR1 Sx⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨OR1 Yh,⟨OR1 Vh,OR1 Vh⟩⟩,⟨OR1 Ux,⟨OR1 Ux,OR1 r57⟩⟩⟩,⟨⟨OR1 ZF,⟨OR1 Wi,OR1 Wi⟩⟩,⟨OR1 r61,⟨OR1 r65,OR1 r66⟩⟩⟩⟩,⟨⟨⟨OR1 iW,⟨OR1 kQ,OR1 qJ⟩⟩,⟨OR1 Zt,⟨OR1 r79,OR1 lF⟩⟩⟩,⟨⟨OR1 no,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩,⟨⟨⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩,⟨⟨OR0,⟨OR0,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩,⟨⟨⟨OR1 dji,⟨OR1 Bu5,OR1 Cmv⟩⟩,⟨OR1 A2d,⟨OR1 Aw1,OR1 AIn⟩⟩⟩,⟨⟨OR1 AIn,⟨OR1 y75,OR0⟩⟩,⟨OR0,⟨OR0,OR0⟩⟩⟩⟩⟩⟩⟩ (by decide+kernel)
 .let ALW:ℤ:=((za)/2)
  exact Gap74.uci (b 15 (b 7 (b 3 (b 1 (l za) (b 2 (l zd) (l ALW))) (b 5 (b 4 (l zk) (l zs)) (b 6 (l zv) (l OR)))) (b 11 (b 9 (b 8 (l ((zk)/2)) (l zl)) (b 10 (l zF) (l (zl/2)))) (b 13 (b 12 (l NC) (l zR)) (b 14 (l zo) (l KQ))))) (b 22 (b 18 (b 16 (l zg) (b 17 (l LO) (l zm))) (b 20 (b 19 (l ((za+(1:ℤ)-(1:ℤ)-zm)/2)) (l ((zm+1)/2))) (b 21 (l zT) (l zy)))) (b 26 (b 24 (b 23 (l zh) (l zQ)) (b 25 (l Ki) (l NQ))) (b 28 (b 27 (l zX) (l zY)) (b 29 (l zU) (l NN)))))) (b 3 (b 1 (l (q (a (a (k 1) (m (-1) (v 0))) (m 2 (v 2))))) (b 2 (l (q (a (a (a (a (a (k 6) (m 2 (v 3))) (m (-1) (v 4))) (v 0)) (v 1)) (v 5)))) (l (q (a (a (a (a (a (a (a (k (-19)) (m (-4) (v 3))) (v 8)) (m 4 (v 0))) (m 2 (v 1))) (m (-1) (v 13))) (m (-2) (v 5))) (m (-12) (v 2))))))) (b 4 (l (q (a (a (m 2 (v 4)) (m (-1) (v 8))) (m (-1) (v 13))))) (b 5 (l (q (v 9))) (l (q (a (a (v 13) (m (-2) (v 1))) (m (-1) (v 9)))))))) (s 0 3 6 0x12256) ⟨⟨OR0,⟨OR1 r65,OR1 no⟩⟩,⟨OR1 D9U,⟨OR1 Bir,OR1 eqO⟩⟩⟩ (by decide+kernel)
 .let ALW:ℤ:=((za)/2)
  exact Gap74.uci (b 15 (b 7 (b 3 (b 1 (l za) (b 2 (l zd) (l ALW))) (b 5 (b 4 (l zk) (l zs)) (b 6 (l zv) (l OR)))) (b 11 (b 9 (b 8 (l ((zk)/2)) (l zl)) (b 10 (l zF) (l (zl/2)))) (b 13 (b 12 (l NC) (l zR)) (b 14 (l zo) (l KQ))))) (b 22 (b 18 (b 16 (l zg) (b 17 (l LO) (l zm))) (b 20 (b 19 (l ((za+(1:ℤ)-(1:ℤ)-zm)/2)) (l ((zm+1)/2))) (b 21 (l zT) (l zy)))) (b 26 (b 24 (b 23 (l zh) (l zQ)) (b 25 (l Ki) (l NQ))) (b 28 (b 27 (l zX) (l zY)) (b 29 (l zU) (l NN)))))) (b 3 (b 1 (l (q (a (a (k 1) (m (-1) (v 0))) (m 2 (v 2))))) (b 2 (l (q (a (a (a (a (a (k 6) (m 2 (v 3))) (m (-1) (v 4))) (v 0)) (v 1)) (v 5)))) (l (q (a (a (a (a (a (a (a (k (-19)) (m (-4) (v 3))) (v 8)) (m 4 (v 0))) (m 2 (v 1))) (m (-1) (v 13))) (m (-2) (v 5))) (m (-12) (v 2))))))) (b 4 (l (q (a (a (m 2 (v 4)) (m (-1) (v 8))) (m (-1) (v 13))))) (b 5 (l (q (v 9))) (l (q (a (a (v 13) (m (-2) (v 1))) (m (-1) (v 9)))))))) (s 0 3 6 0x12256) ⟨⟨OR0,⟨OR1 r65,OR1 no⟩⟩,⟨OR1 D9U,⟨OR1 Bir,OR1 eqO⟩⟩⟩ (by decide+kernel)
end ProximityPrize.SubmissionBinaryLower.uhf
