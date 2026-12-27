import ProximityPrize.SubmissionBinaryLower.F3Parity73
import ProximityPrize.SubmissionBinaryLower.ContactLog72
import ProximityPrize.SubmissionBinaryLower.IntSum73
import ProximityPrize.SubmissionBinaryLower.F3Contact73
import ProximityPrize.SubmissionBinaryLower.TMiddle69
set_option Elab.async false
set_option linter.all false
section ProofsOuterH73
namespace ProximityPrize.SubmissionBinaryLower.T60
open AlphaTerminalLog6430
open Polynomial B6401Params B6407Table4Common B6407TerminalResultant B6407NativePlace
section
open B6430Wall1R B6430Wall1Hasse2
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 2300000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:KerD45Data} {s:KerD45Syzygy D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}

theorem outerH73 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L)
 {kind:TerminalSiteKind} {m:ℤ} (atx:TerminalSiteAt D x kind)
 (pr:TerminalPointRows kind (data.pointNumbers x m)) :
 let n:=data.pointNumbers x m
 0<n.secondNumerator → n.finalSource=0 → n.leading=0 →
  2*n.terminalDenominator+n.finalSource<2*n.secondNumerator →
  n.determinantRoot<2*n.terminalDenominator+n.finalSource →
  (2*n.terminalDenominator+n.finalSource-n.determinantRoot)%2=1 → 2≤n.middle:=by
 intro n hg he ha hi hk hj
 have out:kind.isNode=0:=by
  by_contra h
  have h1:kind.isNode=1:=by cases kind <;> first | rfl | exact False.elim (h rfl)
  have no:n.finalSource=if 0<n.secondNumerator then 1 else 0:=pr.originY1 h1
  rw[if_pos hg] at no
  omega
 have t:n.firstCoefficient=2*n.secondCoefficient+n.finalSource:=pr.second_factor
 have d:n.terminalDenominator=n.secondCoefficient+n.crossPolynomial:=pr.D_eq
 have non: -kind.lowAllowance≤n.firstCoefficient:=pr.source_lower
 have cl:min (n.firstNumerator+n.secondDenominator) (n.secondNumerator+n.firstDenominator)≤n.crossPolynomial:=pr.cross_low
 have cu:min n.crossPolynomial (n.secondNumerator+n.firstDenominator)≤n.firstNumerator+n.secondDenominator:=pr.cross_upper_first
 have fd:0≤n.firstDenominator:=pr.first_denominator_nonneg
 have cc:n.secondNumerator=0∨n.secondDenominator=0:=pr.coprime_second
 have wr:n.wronskianOrder=n.firstCoefficient+2*n.firstNumerator:=pr.wronskian
 have il:kind.lowAllowance=0:=by clear * - out;cases kind <;> simp_all [TerminalSiteKind.lowAllowance,TerminalSiteKind.isNode]
 have dq:n.wronskianOrder=2*n.terminalDenominator+n.finalSource:=by omega
 have om:=atx.site_values.1.trans out
 have mm:=outerParity73 data input x om ha
 rw[←dq] at hk hj
 change ord x (ext A.terminalK)<ord x (ext (planeMap q)) at hk
 specialize mm hk hj
 change 2≤ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
 omega
end
end ProximityPrize.SubmissionBinaryLower.T60
end ProofsOuterH73

section ProofsZhPaySb73
set_option maxHeartbeats 18500000
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.T60
open AstraLog6430
open ProximityPrize.SubmissionBinaryLower.IntSum73
set_option maxRecDepth 22000
namespace _IS726_0
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 13 (b 6 (b 3 (b 1 (l (L z0 v0)) (b 2 (l (L z0 (d v0 v1))) (l (L z0 v1)))) (b 4 (l (L z0 (d (d z1 v0) v2))) (b 5 (l (L z0 v5)) (l (L z0 (d z1 v5)))))) (b 9 (b 7 (l (L z0 v4)) (b 8 (l (L z0 (a v3 v0))) (l (L z0 (d (a (d (d (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1))))) (b 11 (b 10 (l (L z0 v8)) (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10)))) (b 12 (l (L z0 (a v12 v13))) (l (L z0 (d z1 v13))))))) (b 19 (b 16 (b 14 (l (A (L z0 (a (d (d v3 v8) (m 2 v7)) (m 2 v6))) (L z0 (a (d (m 2 v3) v4) (m 2 v6))))) (b 15 (l (L z0 (d z1 v14))) (l (L z0 v15)))) (b 17 (l (L z0 (d z1 v15))) (b 18 (l (B (L v7 z0) (L z0 v7))) (l (L z0 (d (a v4 v0) v6)))))) (b 22 (b 20 (l (A (L z0 (g v2)) (L z0 (d v4 (n 2))))) (b 21 (l (A (L z0 (a (d (a v12 v3) v4) v6)) (L z0 (d (a (d v12 v3) v4) v6)))) (l (L z0 v17)))) (b 24 (b 23 (l (L z0 (d (g z1) (a (a (d (a (d (d (d (a (a (d (d (m 18302038941 v0) (m 9437893904 v1)) (m 15299719616 v2)) (m 4718946952 v3)) (m 8136035797 v4)) (m 3417088845 v5)) (m 3172846107 v6)) (m 4718946952 v7)) (m 241933251 v8)) (m 241933251 v14)) (m 4718946952 v12)) (m 569129893 v17))))) (l (A (L z0 (d z0 (d (d (a v5 v10) v9) v15))) (L z0 (d (d (d (a v5 v10) v9) v15) (n 4)))))) (b 25 (l (A (L z0 (d (g (n 2)) (d v4 v5))) (L z0 (d (d v4 v5) z0)))) (l (A (L z0 (d (g (n 2)) (d v8 v14))) (L z0 (d (d v8 v14) z0)))))))))
def c:=u 12 3 0xc12c1c832
def e:=u 12 3 0xc0a830c0c
def _p:IntSum73.Proof:=(s 23 (s 20 (s 24 e (s 19 (s 25 c (u 45 11 0x1cd737860c9d66334a38488ca2b54442200000000616043d8774b0a8cbaca34d06119456a88402e3fbcc70013073e9d3d500119456a880502e13d036c0c)) (u 46 15 0x15a169a4c12697a07f3108815a169a4c1c7598cd28d08032e25977c2a3acc6694704000000001c2c7598cd28d054a4e03fafc087598cd28c0b9ab20615a4069827a951b00aed415a8ac00697a07f300a2a6efffe8826))) (s 24 e (s 19 (s 13 (s 25 c (u 46 12 0x39ae6f0c0ca047704d9c0e2f477286d0882e13d03681a46515aa200a021ec3ba542a0000000050b02e13d036c12e3fbcc70009a328ad51040202f8466cf000cbaca34d030)) (s 25 c (u 46 12 0x39ae6f0c0c9d66334a340e46515aa2108919456a88028087b0ee950a80000000142c0b84f40da06b8fef31c00268ca2b544100839f4e9ea40032eb28d340c02e13d036c0c))) (u 46 14 0x5685a693049756d0af5418697a07f3108815a169a4c1c0c1ec535c0a0eb319a51c100000000070b032e25977c2a6ac81856901a609ea546c02bb5056a2b001756d0af54164c60bd3cf02aa6efffe8826)))) (s 19 (u 45 16 0x39ae6f0e092328ad511061e4f20dd58148ca2b544422039ae6f0e0e71fde63800980000000185810f61dd2c2a46515aa220b2328ad51107a6c7fbefa8041cfa74f540446515aa20172328ad511051d66334a384893ea21dd40c) (u 45 14 0xe6b9bc38248ca2b54441832eb28d36052328ad5110880e6b9bc383846515aa241000000000616060f629af09119456a8882caeb22e5840688fefef7a02043d8774b0abc9e41baa804da3b7c7f026)))
end _IS726_0
set_option maxHeartbeats 125000000 in
private theorem treeZhPaySb730 {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q8:0 ≤ k+i)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q12:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q13:0 ≤ D+remU)
 (q15:0 ≤ 1-remU)
 (q16:0 ≤ k-a-2*g+2*w∨0 ≤ 2*k-r+2*w)
 (q20:0 ≤ 1-remA)
 (q21:0 ≤ remT)
 (q22:0 ≤ 1-remT)
 (q23:g ≤ 0∧0 ≤ g)
 (q24:0 ≤ r+i-w)
 (q26:0 ≤ -v∨0 ≤ r-2)
 (q29:0 ≤ D+k-r+w∨0 ≤ D-k+r-w)
 (q37:0 ≤ c)
 (q40:0 ≤ -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c))
 (extra41:0 ≤ (0)-(e+u-z-remT)∨0 ≤ (e+u-z-remT)-(4))
 (extra42:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra43:0 ≤ (-2)-(a-remA)∨0 ≤ (a-remA)-(0)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.leaf D))) (.branch 15 (.branch 14 (.leaf remU) (.leaf remA)) (.branch 16 (.leaf remT) (.branch 17 (.leaf height) (.leaf c))))))
  _IS726_0._t
  _IS726_0._p
  ⟨⟨⟨⟨q0,⟨q1,q2⟩⟩,⟨q4,⟨q5,q6⟩⟩⟩,⟨⟨q7,⟨q8,q9⟩⟩,⟨⟨q10,q12⟩,⟨q13,q15⟩⟩⟩⟩,⟨⟨⟨q16,⟨q20,q21⟩⟩,⟨q22,⟨q23,q24⟩⟩⟩,⟨⟨q26,⟨q29,q37⟩⟩,⟨⟨q40,extra41⟩,⟨extra42,extra43⟩⟩⟩⟩⟩
  (by decide +kernel)

namespace _IS726_1
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 7 (b 3 (b 1 (l (L z0 v0)) (b 2 (l (L z0 (d v0 v1))) (l (L z0 (d (d z1 v0) v2))))) (b 5 (b 4 (l (L z0 (d z1 v5))) (l (L z0 (d (a (d (d (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1)))) (b 6 (l (L z0 v8)) (l (L z0 (a v12 v13)))))) (b 10 (b 8 (l (L z0 (d z1 v13))) (b 9 (l (L z0 (d z1 v14))) (l (L z0 (d v7 (n 16)))))) (b 12 (b 11 (l (L z0 (d v4 v7))) (l (L z0 (d (a (m 2 v4) v0) v6)))) (b 13 (l (L z0 v17)) (l (L z0 (d (g z1) (a (a (d (a (d (d (d (a (a (d (d (m 18302038941 v0) (m 9437893904 v1)) (m 15299719616 v2)) (m 4718946952 v3)) (m 8136035797 v4)) (m 3417088845 v5)) (m 3172846107 v6)) (m 4718946952 v7)) (m 241933251 v8)) (m 241933251 v14)) (m 4718946952 v12)) (m 569129893 v17)))))))))
def _p:IntSum73.Proof:=(u 45 14 0xe6b9bc38148ca2b54440e5759172c20201cd7378704000000001834183d8a6bc1632eb28d36030d56cf33f04821ec3ba58308ca2b54440c60fef909e0a119456a89021a5e81fcc80511fdfdef400)
end _IS726_1
set_option maxHeartbeats 125000000 in
private theorem treeZhPaySb731 {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q4:0 ≤ 1-i-v)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q13:0 ≤ D+remU)
 (q15:0 ≤ 1-remU)
 (q20:0 ≤ 1-remA)
 (q23:0 ≤ g-16)
 (q26:0 ≤ r-g)
 (q31:0 ≤ 2*r+i-w)
 (q37:0 ≤ c)
 (q40:0 ≤ -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.leaf D))) (.branch 15 (.branch 14 (.leaf remU) (.leaf remA)) (.branch 16 (.leaf remT) (.branch 17 (.leaf height) (.leaf c))))))
  _IS726_1._t
  _IS726_1._p
  ⟨⟨⟨q0,⟨q1,q4⟩⟩,⟨⟨q6,q9⟩,⟨q10,q13⟩⟩⟩,⟨⟨q15,⟨q20,q23⟩⟩,⟨⟨q26,q31⟩,⟨q37,q40⟩⟩⟩⟩
  (by decide +kernel)

namespace _IS726_2
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 16 (b 8 (b 4 (b 2 (b 1 (l (L z0 v0)) (l (L z0 (d v0 v1)))) (b 3 (l (L z0 v1)) (l (L z0 v2)))) (b 6 (b 5 (l (L z0 (d (d z1 v0) v2))) (l (L z0 v5))) (b 7 (l (L z0 (d z1 v5))) (l (L z0 v4))))) (b 12 (b 10 (b 9 (l (L z0 (d (a (d (d (m 2 v3) v6) (m 4 v2)) (m 3 v0)) v1))) (l (L z0 v8))) (b 11 (l (L z0 v9)) (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10))))) (b 14 (b 13 (l (L z0 (d z1 v14))) (l (L z0 v15))) (b 15 (l (L z0 (d z1 v15))) (l (B (L v9 z0) (L z0 v9))))))) (b 24 (b 20 (b 18 (b 17 (l (A (L z0 (g v2)) (L z0 (d v5 z1)))) (l (B (L v3 (d v4 v6)) (L (d v4 v6) v3)))) (b 19 (l (L z0 (d (a (a v4 v0) v12) v7))) (l (B (L v10 z0) (L z0 v10))))) (b 22 (b 21 (l (A (L z0 (g v2)) (L z0 (d v4 (n 2))))) (l (L z0 v17))) (b 23 (l (L z0 (d (g z1) (a (a (d (a (d (d (d (a (a (d (d (m 18302038941 v0) (m 9437893904 v1)) (m 15299719616 v2)) (m 4718946952 v3)) (m 8136035797 v4)) (m 3417088845 v5)) (m 3172846107 v6)) (m 4718946952 v7)) (m 241933251 v8)) (m 241933251 v14)) (m 4718946952 v12)) (m 569129893 v17))))) (l (A (L z0 (d z0 (d (d (a v5 v10) v9) v15))) (L z0 (d (d (d (a v5 v10) v9) v15) (n 4)))))))) (b 28 (b 26 (b 25 (l (A (L z0 (d (g (n 2)) (d v4 v5))) (L z0 (d (d v4 v5) z0)))) (l (A (L z0 (d (g z1) (d (a v12 v10) v7))) (L z0 (d (d (a v12 v10) v7) z0))))) (b 27 (l (A (L z0 (d z0 (d v4 v5))) (L z0 (d (d v4 v5) (n 2))))) (l (A (L z0 (d z0 v5)) (L z0 (d v5 z1)))))) (b 30 (b 29 (l (A (L z0 (d (g z1) v3)) (L z0 (d v3 z0)))) (l (A (L z0 (d (g z1) (d v3 v6))) (L z0 (d (d v3 v6) z0))))) (b 31 (l (A (L z0 (d z0 v0)) (L z0 (d v0 z1)))) (l (A (L z0 (d (g (n 2)) (d v8 v14))) (L z0 (d (d v8 v14) z0)))))))))
def _p:IntSum73.Proof:=(s 23 (s 16 (s 24 (u 12 6 0xc23c1782e830c1cc0e) (s 25 (s 26 (s 27 (s 28 (u 47 12 0xe6b9bc38302eada15eb02890466b908184541f8c4dc064c13d4a8d070043d8774b0a8000000006161b7017b0dc0800e6b9bc38242eada15eb08c8ca2b54420808ca2b544424) (u 46 14 0x1cd73787060eb319a5183890e03cb8a0c9c7f798e040846515aa2100a4380f2e2c17043d8774b0a800000000c2c8f0e619260d2a20fd7f003601cd73787049e4f20dd542390e03cb8b052d023a826c24)) (s 29 (s 30 (u 47 13 0xe6b9bc34181d66334a382e3acc6694707010f61dd2a1500000000142c1d66334a305c9827a951a0e80fc27b8241a53a3c228040601cd73786824db80bd86c0f119456a88208119456a88424) (s 28 (u 47 14 0x39ae6f0e0c4541f8c4dc061756d0af582c9827a951a0e090466b908180bab6857ac1e021ec3ba58540000000030b05d5b42bd6139b7017b0dc0800e6b9bc38242eada15ea0d88ca2b54420808ca2b544424) (u 46 13 0x735cde1c183acc669460e05e8ee50dc1c46515aa2100807476c990300000000030b05e8ee50d82e90e03cb8a0f010f61dd2c2a17a3b943705c0735cde1c1271fde63810208ca2b544424))) (u 46 15 0x2adbf7e8303dc4ad015050c8fee3cec1c3dc4ad0140c821ec3ba542a0000000050b0c8fee3ce82ee3fbcc700082328ad510402039ae6f0d0600e6b9bc3412700465f4f05dee25680a4233acc669460ea10581e8d424))) (u 46 12 0x5685a69306063c7269bc080c1ec535d03032e25977c2a0000000070b0307b14d742251d64eafa082609ea546c0205685a6930490107e01c8343acc66947041a5e81fcc424)) (s 31 (u 12 3 0xc1883ec12) (u 46 12 0xcd30471302815a169a483e18f1c9a6e0c863c7269bc260000000070b032e25977c2a0c1ec535d089ab20615a0209827a951b00964cf06b80303acc669470414220f930c24)))) (s 26 (s 29 (s 30 (u 47 13 0xe6b9bc34181d66334a38383acc6694705c10f61dd2a1500000000142c1d66334a305c9827a951a0e80fc27b8241a00e6b9bc34126dc05ec360794e8f08a0101919456a88208119456a88424) (s 28 (u 47 12 0xe6b9bc383019759469b031304f52a341c010f61dd2c2a000000001858482335c850385d5b42bd6119b7017b0dc0800e6b9bc38251507e31370188ca2b54420808ca2b544424) (u 46 13 0x735cde1c1819759469b07119456a8840219759469b05c07476c9903a0000000030b065d651a682e3e701ce0e0e24380f2e283c043d8774b0a80735cde1c1271fde63810208ca2b544424))) (s 20 (s 24 (u 12 3 0xc0ec0c830) (u 46 12 0x39ae6f0d060f9c07383830087b0ee950a80000000142c0b84f40da0838fef31c00288ca2b54410080e6b9bc34120b84f40db08cf712b4054003acc669460e919456a88424)) (u 12 3 0xc0c828834))) (u 46 13 0x307b14d741c0c1ec535d05c00000001c2c0c1ec535c0b815a169a4c180cb8965df0a90107e01c834e9fdf801500815a169a4c1251d64eafb011ab20615a4083acc66947041a5e81fcc424))) (u 12 5 0xc22c0cc16c1a82e))
end _IS726_2
set_option maxHeartbeats 125000000 in
private theorem treeZhPaySb732 {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q7:0 ≤ r)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q20:0 ≤ 1-remA)
 (q21:0 ≤ remT)
 (q22:0 ≤ 1-remT)
 (q24:z ≤ 0∧0 ≤ z)
 (q25:0 ≤ -v∨0 ≤ e-1)
 (q26:k ≤ r-w∧r-w ≤ k)
 (q27:0 ≤ r+i+D-g)
 (q30:u ≤ 0∧0 ≤ u)
 (q31:0 ≤ -v∨0 ≤ r-2)
 (q37:0 ≤ c)
 (q40:0 ≤ -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c))
 (extra41:0 ≤ (0)-(e+u-z-remT)∨0 ≤ (e+u-z-remT)-(4))
 (extra42:0 ≤ (-2)-(r-e)∨0 ≤ (r-e)-(0))
 (extra43:0 ≤ (-1)-(D+u-g)∨0 ≤ (D+u-g)-(0))
 (extra44:0 ≤ (0)-(r-e)∨0 ≤ (r-e)-(2))
 (extra45:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra46:0 ≤ (-1)-(k)∨0 ≤ (k)-(0))
 (extra47:0 ≤ (-1)-(k-w)∨0 ≤ (k-w)-(0))
 (extra48:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra49:0 ≤ (-2)-(a-remA)∨0 ≤ (a-remA)-(0)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.leaf D))) (.branch 15 (.branch 14 (.leaf remU) (.leaf remA)) (.branch 16 (.leaf remT) (.branch 17 (.leaf height) (.leaf c))))))
  _IS726_2._t
  _IS726_2._p
  ⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,q3⟩⟩,⟨⟨q4,q5⟩,⟨q6,q7⟩⟩⟩,⟨⟨⟨q9,q10⟩,⟨q11,q12⟩⟩,⟨⟨q20,q21⟩,⟨q22,q24⟩⟩⟩⟩,⟨⟨⟨⟨q25,q26⟩,⟨q27,q30⟩⟩,⟨⟨q31,q37⟩,⟨q40,extra41⟩⟩⟩,⟨⟨⟨extra42,extra43⟩,⟨extra44,extra45⟩⟩,⟨⟨extra46,extra47⟩,⟨extra48,extra49⟩⟩⟩⟩⟩
  (by decide +kernel)

namespace _IS726_3
open ProximityPrize.SubmissionBinaryLower.IntSum73.S
@[reducible] def c:=d (d (m 3 v10) (m 3 v13)) (m 4 v7)
@[reducible] def e:=d (m 3 (d (a v5 v10) v15)) (m 4 v7)
@[reducible] def f:=d (m 3 (d v4 v5)) (m 2 v7)
@[reducible] def h:=d (d (a v5 v10) v9) v15
@[reducible] def i:=d (m 3 v6) (m 4 v7)
@[reducible] def j:=d (m 3 v3) (m 2 v7)
@[reducible] def k:=d v7 (m 3 v16)
@[reducible] def o:=d (m 2 v3) v6
@[reducible] def _t:Lean.RArray IntSum73.Formula:=(b 40 (b 20 (b 10 (b 5 (b 2 (b 1 (l (L z0 v0)) (l (L z0 (d v0 v1)))) (b 3 (l (L z0 v1)) (b 4 (l (L z0 v2)) (l (L z0 (d (d z1 v0) v2)))))) (b 7 (b 6 (l (L z0 v5)) (l (L z0 (d z1 v5)))) (b 8 (l (L z0 (d (a (d o (m 4 v2)) (m 3 v0)) v1))) (b 9 (l (L z0 v8)) (l (L z0 v9)))))) (b 15 (b 12 (b 11 (l (B (L v10 (a (d (a v9 v3) v4) v6)) (L (a (d (a v9 v3) v4) v6) v10))) (l (L z0 (a v12 v13)))) (b 13 (l (L z0 v13)) (b 14 (l (L z0 (d z1 v13))) (l (L z0 v14))))) (b 17 (b 16 (l (L z0 (d z1 v14))) (l (L z0 v15))) (b 18 (l (L z0 (d z1 v15))) (b 19 (l (L z0 (d v7 (n 16)))) (l (B (L v9 z0) (L z0 v9)))))))) (b 30 (b 25 (b 22 (b 21 (l (A (L z0 (g v2)) (L z0 (d v5 z1)))) (l (B (L v6 (d (a (m 2 v7) v8) v4)) (L (d (a (m 2 v7) v8) v4) v6)))) (b 23 (l (L z0 (d (d (a (m 2 v4) v0) (m 4 v2)) v6))) (b 24 (l (L z0 (d (a (a (d (a (m 4 v7) (m 4 v4)) (m 2 v5)) (m 5 v0)) (n 2)) (m 5 v6)))) (l (A (L z0 (g v2)) (L z0 (d v8 z1))))))) (b 27 (b 26 (l (A (L z0 (g v2)) (L z0 (d z1 v8)))) (l (L z0 (d v16 (n 16))))) (b 28 (l (A (L z0 (d v16 v7)) (L z0 (d v7 (m 2 v16))))) (b 29 (l (A (L z0 (d v16 v7)) (A (L z0 k) (L z0 (d v17 v7))))) (l (L z0 v17)))))) (b 35 (b 32 (b 31 (l (L z0 (a (d v17 v7) v16))) (l (B (L v16 (n 16)) (L (n 16) v16)))) (b 33 (l (L z0 (d (g z1) (a (a (d (a (d (d (d (a (a (d (d (m 18302038941 v0) (m 9437893904 v1)) (m 15299719616 v2)) (m 4718946952 v3)) (m 8136035797 v4)) (m 3417088845 v5)) (m 3172846107 v6)) (m 4718946952 v7)) (m 241933251 v8)) (m 241933251 v14)) (m 4718946952 v12)) (m 569129893 v17))))) (b 34 (l (A (L z0 (d z0 f)) (L z0 (d f (n 2))))) (l (A (L z0 (d (g (n 8)) e)) (L z0 (d e (g (n 4))))))))) (b 37 (b 36 (l (A (L z0 (d (g z1) o)) (L z0 (d o z0)))) (l (A (L z0 (d z0 v1)) (L z0 (d v1 z1))))) (b 38 (l (A (L z0 (d z0 v15)) (L z0 (d v15 z1)))) (b 39 (l (A (L z0 (d (g (n 2)) f)) (L z0 (d f z0)))) (l (A (L z0 (d (g z1) v12)) (L z0 (d v12 z0)))))))))) (b 60 (b 50 (b 45 (b 42 (b 41 (l (A (L z0 (d z0 v0)) (L z0 (d v0 z1)))) (l (A (L z0 (d (g (n 12)) e)) (L z0 (d e (g (n 8))))))) (b 43 (l (A (L z0 (d z0 v5)) (L z0 (d v5 z1)))) (b 44 (l (A (L z0 (d z0 (d v8 v14))) (L z0 (d (d v8 v14) (n 2))))) (l (A (L z0 (d z0 v8)) (L z0 (d v8 z1))))))) (b 47 (b 46 (l (A (L z0 (d (g (n 4)) e)) (L z0 (d e z0)))) (l (A (L z0 (d (g (n 6)) c)) (L z0 (d c (g (n 4))))))) (b 48 (l (A (L z0 (d (g (n 2)) (d v8 v14))) (L z0 (d (d v8 v14) z0)))) (b 49 (l (A (L z0 (d (g (n 4)) f)) (L z0 (d f (g (n 2)))))) (l (A (L z0 (d z0 v13)) (L z0 (d v13 z1)))))))) (b 55 (b 52 (b 51 (l (A (L z0 (d (g (n 8)) c)) (L z0 (d c (g (n 6)))))) (l (A (L z0 (d z0 (d (m 3 v4) (m 2 v7)))) (L z0 (d (d (m 3 v4) (m 2 v7)) z1))))) (b 53 (l (A (L z0 (d (g (n 4)) c)) (L z0 (d c (g (n 2)))))) (b 54 (l (A (L z0 (d (g z1) i)) (L z0 (d i z0)))) (l (A (L z0 (d z0 e)) (L z0 (d e (n 4)))))))) (b 57 (b 56 (l (A (L z0 (d z0 (d v4 v3))) (L z0 (d (d v4 v3) z1)))) (l (A (L z0 (d z0 c)) (L z0 (d c (n 2)))))) (b 58 (l (A (L z0 (d (g (n 2)) c)) (L z0 (d c z0)))) (b 59 (l (A (L z0 (d (n 8) (d v4 v5))) (L z0 (d (d v4 v5) (n 10))))) (l (A (L z0 (d (g z1) (d v3 (m 2 v16)))) (L z0 (d (d v3 (m 2 v16)) z0))))))))) (b 70 (b 65 (b 62 (b 61 (l (A (L z0 (d z0 k)) (L z0 (d k (n 16))))) (l (A (L z0 (d (n 10) (d v3 (m 2 v16)))) (L z0 (d (d v3 (m 2 v16)) (n 11)))))) (b 63 (l (A (L z0 (d (n 16) k)) (L z0 (d k (n 32))))) (b 64 (l (A (L z0 (d (n 4) e)) (L z0 (d e (n 8))))) (l (A (L z0 (d (g z1) (d v4 v3))) (L z0 (d (d v4 v3) z0))))))) (b 67 (b 66 (l (A (L z0 (d (n 4) c)) (L z0 (d c (n 6))))) (l (A (L z0 (d (g (n 2)) (d v4 v3))) (L z0 (d (d v4 v3) (g z1)))))) (b 68 (l (A (L z0 (d (n 8) e)) (L z0 (d e (n 12))))) (b 69 (l (A (L z0 (d z0 o)) (L z0 (d o z1)))) (l (A (L z0 (d (n 20) h)) (L z0 (d h (n 24))))))))) (b 75 (b 72 (b 71 (l (A (L z0 (d (n 2) c)) (L z0 (d c (n 4))))) (l (A (L z0 (d z0 j)) (L z0 (d j z1))))) (b 73 (l (A (L z0 (d (n 2) (d v8 v14))) (L z0 (d (d v8 v14) (n 4))))) (b 74 (l (A (L z0 (d z0 v14)) (L z0 (d v14 z1)))) (l (A (L z0 (d z0 v2)) (L z0 (d v2 z1))))))) (b 78 (b 76 (l (A (L z0 (d (n 2) f)) (L z0 (d f (n 4))))) (b 77 (l (A (L z0 (d z1 (d (a v12 v10) v7))) (L z0 (d (d (a v12 v10) v7) (n 2))))) (l (A (L z0 (d (n 16) h)) (L z0 (d h (n 20))))))) (b 79 (l (A (L z0 (d (g z1) j)) (L z0 (d j z0)))) (b 80 (l (A (L z0 (d z0 i)) (L z0 (d i z1)))) (l (A (L z0 (d (g (n 3)) (d v3 v7))) (L z0 (d (d v3 v7) (g (n 2)))))))))))))
def q:=u 12 3 0x838836c34
def r:=u 13 5 0x1c1ae0661290e086c
def t:=u 13 4 0x81b218287d874
def w:=u 13 5 0x1c1a43f70310e1c20
def x:=u 13 5 0x1854434216b835c20
def y:=u 12 3 0x832856c1c
def _p:IntSum73.Proof:=(s 33 (s 34 (s 35 (s 36 (s 40 (u 14 5 0x84630398503012406) (u 47 18 0x32e25977a1f0183d8a6b8427ba82fc3a82a52701fd7c11233be77606075329c9c51c100cb8965de8793c6e17d9105819712cbbe1d3dd417e1d4127ba82fc3a84410390f3b7078000000026204f1b85f6441a9e370bec8856658fd6c8901abdf9e803c245f6867c01050)) (s 37 (u 16 12 0x304a341510441c0e4c104c0c4c0828424c2bac0618483412) (s 41 (u 16 12 0x3422341510521c0e4c104c0c4c0828424c2bac0618483427) (s 38 (u 16 12 0x3422342734151c0e4c104c0c4c08284c4c2bac0618481044) (s 42 (u 16 12 0x3422342734151c0e4c1048544c0828424c2bac0618481044) (s 44 (u 15 9 0x184620a4d09a615485490b0a131a0a304a) (u 48 18 0x21ec3ba543e1a5e81fcc41a4f1b85f644274f1b85f64415b5676851cc06021ec3ba543c1a5e81fcc416010f61dd2c3a37f1c515cc083140dbe280427377d5978058015a169a4c1e57bf3d007c0c000000001c4034bd03f9840e721dbefd3c2b4f1b85f644221a5e81fcc044))))))) (u 15 9 0x1846682a41126084c0c508530ada113412)) (s 38 (s 45 (s 46 (s 37 (s 47 (u 12 3 0xc1ec1085e) (u 48 18 0x21ec3ba543e1a5e81fcc41a4f1b85f644124f1b85f6441534bd03f9840e721dbefd3c10021ec3ba543c1a5e81fcc416010f61dd2c3a37f1c515cc0857bf3d007c0c015a169a485e000000001c403140dbe2804c721dbefd3c2bb5676851cc064f1b85f6404a1a5e81fcc05a)) (s 49 (u 13 5 0x1862422217381984a) (s 42 (u 13 5 0x1c1a42221730a984a) (s 50 (u 13 5 0x1c0c42270690c984a) (u 13 5 0x1c2243261530c485a))))) (s 51 (s 42 (u 14 7 0xc0830418542130c2bb018c2c) (s 48 (u 48 18 0x21ec3ba543e08ca2b54405c4f1b85f644274f1b85f6441534bd03f9840e7377d5978410021ec3ba543c1a5e81fcc416010f61dd2c3a37f1c515cc08147593abe866015a169a4c1e000000001c401ccb48369860721dbefd3c2bb5676851cc06697a07f304222328ad51005a) (u 13 3 0x21810cd854))) (s 40 (u 15 12 0x684ed089a0a9c0e98213032428284c98579018e02105a) (s 53 (s 47 (u 48 16 0x32e25977c3e13182f4f3c0c1a5e81fcc4262abf3655005e26a4d56800662c194cef4c2a1a5e81fcc414032e25977c3c08ca2b54405c1a5e81fcc41634bd03f98402010f61dd2c24000000001c402c194cef4c1e8706af873850557e6caa0408) (u 48 15 0x21ec3ba543e13182f4f3c0c1a5e81fcc426010f61dd2c3a17f1bbc2e8661a5e81fcc414021ec3ba543c08ca2b54405c1a5e81fcc41634bd03f98402015a169a485e000000001c400eb319a5186a8706af873850557e6caa0408)) (s 44 (u 13 4 0xc2c219b85486a) (u 47 18 0x10f61dd2a1f0f069dbdfc08811dc1366844043d8774b0e93182f4f3a13a047704d9c0e697a07f30856087b0ee950f046515aa202e36171a93c858754be494b80c98c17a79d0540ad0b4d260f000000001c401e4f20dd509851d64eafb008d2f40fe620b1584f589105a)))))) (s 52 (s 48 (s 49 (u 16 12 0x3062286034271c0e4c1010687c0c4c0834154c2bac061c04) (s 46 (u 16 12 0x341a286034271c0e4c10105c7c0c4c0834154c2bac061c04) (s 55 (u 13 9 0x1c1a430704b0ddc104347057857c0c) (u 15 10 0xe04106010b87050c371862384c70b3e03340c)))) (s 55 (s 54 (s 37 (u 13 8 0xc2561bb84fc104367055099c2b) (u 13 5 0x1c0c42d706b094868)) (u 13 5 0x1c0ce1021b3834868)) (s 40 (u 15 11 0x4130e0a085a384c703a4374c0c90a070832031c04) (s 42 (u 13 5 0x1c1a42d21a30a9c20) (s 44 (u 13 8 0xc2c70510b5c26c3770a90c1c20) (s 54 (s 39 (s 46 (u 16 12 0x341a7c0c34271c0e48583415ac06105c284c1c044c2b4c08) (s 37 (u 13 6 0x309485c436613b0a9c16) (u 13 5 0x1c0c42d612b834868))) (s 36 (u 49 14 0x1daeb430687c39527734e42c1429380d94301712b1bd29038856a85bcd0b00ed75a18343c03b5d6860e1d01963f5b230b812ed3c6ff83d14e054dde048aefa9856d0282e25637a50138727d494ce85600000000ac40) (s 37 (u 16 12 0x304a4c0c34271c0e4858106c3415ac064c08284c18484c2b) (u 13 5 0x1c1ae06216b094868)))) (u 13 5 0x1c0c43621a3841c1a))))))) (s 48 (s 54 (s 37 (u 14 10 0x612886030b0c10706086c302086830aec06) (s 55 (u 13 8 0xe1161bb84fc1543021b3821c2b) (u 15 10 0xe041c1410b470988301c2c30953030c377c06))) (s 56 (s 36 (s 58 (u 49 15 0x5685a693078119456a880d01a5e81fcc4140d2f40fe62132fb855130a1d0cc8a8dad7858032e25977c3a0d2f40fe620b347e60e6d9030fa443e464848000000001c401d15fcf3ba15d0e5abac39018770c2103782034bd03f98048) (s 27 t (u 49 16 0x87b0ee961f0697a07f3105034bd03f9884c3fa0716eb8603322a36b5e160043d8774a0d8065c4b2ef87808ca2b5440680d2f40fe620b347e60e6d903002b42d34983c000000001c401d15fcf3ba15d0e5abac39018770c2103782034bd03f98048))) (s 49 (u 13 5 0x186243621c3819c20) (s 58 (u 14 8 0x304187430b1c0c5090c0830aec06) (s 27 t (s 28 q (s 28 (s 59 (u 15 11 0x7020e0a086c384c2180e16103868187083e031876) (s 57 (s 60 (u 14 10 0x41e1c2770558767068872d03106070adc10) (s 61 (u 15 11 0x2180e13086c3858705083c340c38107083e03187a) (s 62 (u 14 10 0x41f1c274181c1a21cb40c7041c1570ad87a) (u 47 15 0x5685a693078d2f40fe62133b861081bc02021ec3ba50f80cb8965df0f020d307680301a5e81fcc4163ecea42c781805685a6930a955f9b2a8216000000001c40119456a880d155f9b2a8101836486441c241a5e81fcc414)))) (s 63 (s 37 (u 14 10 0x30208726128c2c21f98622180c2bb018c10) r) (u 13 5 0x1c1ae0670810e087e)))) (u 47 16 0x2b42d34983c697a07f31050d2f40fe6213041a60ed0060557e6caa0858043d8774a0d819712cbbc1c015a169a4c2a34bd03f9882c7d9d4858f03010f61dd2a1a000000001c40119456a880d155f9b2a8101836486441c243b861081bc02))))))) (s 63 (s 36 (u 49 16 0x10f61dd2a1f0697a07f3105834bd03f9882808ca2b5440700d2f40fe62130fe81c5bae180cc8a8dad7858021ec3ba543c0087b0ee961d347e60e6d903002b42d34983c000000001c401d15fcf3ba15d0e5abac39018770c2103782034bd03f98048) (s 64 (s 58 (u 13 9 0x1c22c40709f0e887ea127057857c10) (s 27 t (s 28 q (s 28 (u 47 16 0x2b42d34983c697a07f30200d2f40fe621108ca2b544070408ee09b3858043d8774a0e019712cbbe1e08ca2b54407e04d98c73b0c0697a07f310588a06947d02445fdd68924021d194ab62856ae7d523190187f35dfaae08000000001c40) (u 47 17 0x15a169a4c1e34bd03f98100697a07f3108846515aa20382047704d9c2c021ec3ba506c0cb8965de0e046515aa203f026cc639d86034bd03f9882c45034a3e812010f61dd2a1a45fdd68924021d194ab62856ae7d523190187f35dfaae08000000001c40))))) (u 15 10 0x1a061c1410e070988301c2c38107063e031880))) (s 65 (s 66 (s 67 (s 37 (u 13 8 0xc25218384fc154436213821c2b) (u 13 5 0x1c1ac25220b81887e)) (u 13 5 0x1c1ae10221b818882)) (u 15 10 0xc421c1410fc70988301c2c98187020e107c06)) (u 47 16 0x43d8774a87c2328ad510208d2f40fe620a1a5e81fcc42615c6daea70c0c6210b74f0b010f61dd2a1e010f61dd2c3a34bd03f9882ccf09debb90300ad0b4d260f000000001c400addebdbe857c28a7b2b901836486441e0834bd03f98402))))) (s 57 (s 40 (s 54 (s 55 (s 42 (u 14 6 0xa14184c30bb854b042c2b) (s 37 (u 13 8 0xc2521310d9c15c37704384fc2b) (s 49 (u 13 5 0x1c0cc2561890b4872) (u 13 5 0x1c2243661510d1862)))) (u 15 11 0xd0308261c18384c7038434486e382921432031c04)) (s 64 (u 13 9 0x84ce13f043835c15c4070af818872) (u 16 9 0x204c7c20286c7c261c2e7c147880ac0c7850))) (s 55 (s 54 (s 42 (u 13 9 0x1c1ae0821330ddc15e13a1cb0a9c2b) (u 48 18 0x21ec3ba543e1060b458441208ca2b54406834bd03f984022abf3655006e1060b4584415021ec3ba543c0e3fbcc7006c010f61dd2c3a557e6caa0408015a169a4c2a2abf36550422015a169a4c1e1a5e81fcc416000000001c408706af87385060d650e8c854186518a10060)) (s 44 (u 48 18 0x21ec3ba543e2abf365500582047704d986c60d650e8cc1a1a5e81fcc426021ec3ba543c1a5e81fcc416557e6caa040826a4d56800602c194cef4c2a34bd03f98402015a169a4c1e177d44f95872000000001c401a5e81fcc4148706af87385060d650e8cc20010f61dd2c3a) (u 13 9 0x84ce0d61bb0b1c0ce13a1cb857c15))) (s 43 (s 42 (u 15 10 0x8261c1410b47098e101c2c381061bbe034854) (s 54 (s 44 (u 13 9 0x1858e0a709b855c1843421830dd854) (s 36 (u 48 16 0x21ec3ba543e2c194cef4c1e60d650e8c8541a5e81fcc414021ec3ba543c2abf36550056557e6caa040808ca2b54406826a4d56800602c194cef4c2a010f61dd2c3a1a5e81fcc416000000001c40bbc3b380b8501a5e81fcc42634bd03f98048) (s 37 (u 16 12 0x304a284c1c0e4c2b106c34154c0cac0648584c0818483427) (u 13 9 0x1c1ee0a61bb095856e1370a90c085a)))) (u 13 9 0x1c1ee0a21b384dc2ae1061590c186e))) (u 14 8 0xb022c2b6133c0ca15ac06b070c2e)))) (s 54 (s 42 (u 14 7 0xc082130c1030b0c2bb019854) (s 64 (u 13 8 0x42670af84486ce08620382bc27) (s 43 (s 68 (s 55 (u 15 8 0x384e70884364854382a62224371060) (u 13 10 0x383dc14e1321cb0a9856e0c61bb854860)) (u 15 8 0x68187050e0c1c2610e441324401888)) (u 48 18 0x21ec3ba543e37f1c515cc084f1b85f64427721dbefd3c1c697a07f304222328ad51006c08ca2b544072021ec3ba543c4f1b85f644151a5e81fcc416721dbefd3c2b010f61dd2c3a7377d59780563d60bb03bc0c000000001c403140dbe2804c34bd03f9840eb5676851cc06)))) (s 42 (u 14 7 0xc08304084c6152c0630b0c2b) (s 56 (s 64 (s 24 (s 63 (s 49 (u 47 17 0x21ec3ba543e0cbaca34d0c0d85c6a4f30418c4216e9e001a5e81fcc416c1aca1d1910119df3bb0309c10f61dd2a1e010f61dd2c3a697a07f3085719df3bb03054bbea27cac38015a169a4c1e000000003881835943a3218aabf3655001834bd03f98402) (s 37 (u 13 5 0x184ac2a21c90fd862) (u 13 5 0x1c0ce0d21b3094870))) (u 13 5 0x1c0ce1070690fc870)) (u 13 9 0x1c0cc182133101c27e15f0550e1c1a)) (s 43 (s 44 (u 13 8 0xc2c70510d9c264306203841c2a) (s 40 (u 14 6 0x6130c2ea142c2ba163c0c) (s 55 (s 49 (u 48 17 0x21ec3ba543e065d651a686034bd03f9842b1a5e81fcc4164677ceec0c2760d650e8c862021ec3ba543c010f61dd2c3a557e6caa04084677ceec0c15177d44f9587036171a93c858015a169a4c1e8706af873850000000001c4060d650e8c86e34bd03f98402) (u 13 10 0x383dc14c2a21c90c1856e13618b101c2a)) (u 13 9 0x1c1ee0a21b384c860c2b70830ddc2a)))) (u 14 8 0xb01ac2b30bac1ca15bc0c6132c08))) (s 24 (s 43 (s 44 (u 47 16 0x43d8774a87c2328ad5101c0d2f40fe620a318842dd3c0034bd03f9884c9a9355a0018010f61dd2a1e010f61dd2c3a557e6caa00b0697a07f3105b06b2874642a34bd03f9840202b42d34983cb06533bd30a800000000e20557e6caa0030) (s 40 (u 14 6 0xa14184cf032858b0acc2e) (u 47 16 0x43d8774a87c2328ad5101c0d2f40fe620a318842dd385034bd03f9884c9a9355a0018010f61dd2a1e2abf36550056583299de983c697a07f3105b06b2874642a34bd03f98402021ec3ba5874b06533bd30a800000000e20557e6caa0030))) (u 49 16 0x54ce951ca1f733fce09a903107b113df8829c6a2ecf7b42b69edf1c6d42620f6227bf109b8d45d9ef68380a99d2a3943c41ec44f7e20b41ec44f7e100b9acabbf630ac054ce951cc3a438357c39e170afcb629501c000000000f881ab781f520408)) (s 43 (s 40 (u 14 6 0xf03184cb0ae850a0c0c2e) (u 48 16 0x21ec3ba543e2c194cef4c1e1a5e81fcc4148706af8738501a5e81fcc42626a4d5680060021ec3ba543c2abf365500561a5e81fcc41660d650e8c85434bd03f98402010f61dd2c3a2c194cef4c2a08ca2b544070000000001c40557e6caa0408)) (u 49 16 0x54ce951ca1f41ec44f7e100907b113df8829cd655dfb185669edf1c6d42620f6227bf109b8d45d9ef68560a99d2a3943c41ec44f7e20b6ade07d4810238d45d9ef6838054ce951cc3a438357c39e170afcb629501c000000000f881ccff3826a40c)))))))))) (s 35 (s 45 (s 42 (s 52 (s 40 (u 14 5 0x8466140c0e3012406) (s 36 (s 47 (u 47 15 0x87b0ee950f8d2f40fe620b0d2f40fe640e091713e8583c42ada455813010f61dd2a1e010f61dd2c3a4f1b85f640917de3b2306140245c4fa16151a5e81fcc41a0662e6b3c0bc000000007100f7505f8760520c168b08408) (s 44 (u 47 15 0x87b0ee950f8d2f40fe620b0d2f40fe640e02b42d3490bc42ada455813010f61dd2a1e010f61dd2c3a4f1b85f640917de3b2306140245c4fa16151a5e81fcc41a091713e850b0000000007100f7505f8760520c168b08408) (u 49 17 0xa99d2a3943e1eea0bf0ea0920f6227bf1058c1aca1d1981c4604720df42b0fe97cc2042602a674a8e50f00a99d2a39874a6dac2f6b848827b2593102811811c837c161835943a3283406c27103685e000000003e20052701fd7c1a07ba82fc3a82a281edbaee408))) (s 37 (u 16 12 0x304a34124c081c0e4854284218484c104c2bac06105a3415) (s 55 (u 15 8 0x3834704a437184610d0d0288261c15) (u 16 11 0x104208441c261c14486e184848544c081c0eac06184a))))) (s 55 (u 15 8 0x384521b88261c15384e611a605085a) (u 48 17 0x21ec3ba543e0ac394b0004234bd03f9840e0c1ec535c068245c4fa144263362ed5f385409fdcda48418021ec3ba543c245c4fa14414010f61dd2c3a1a5e81fcc416015a169a4c2a7377d597806e015a169a4c1e000000001c4037f1c515cc08b5676851cc06))) (s 43 (s 36 (s 44 (u 15 9 0x48586829215142618469854d099a101044) (s 37 (u 46 18 0x87b0ee950f9a5e81fcc41a37bf91a6c169a5e81fcc416885c5e73b039fcd77eab40c087b0ee950f122c51f2d842043d8774b0e92a5ec5c9848a73eb4f4412a9cfad3d1427ee184206e16015a169a4c1e000000007103a2bf9e7742bcb77c726901a9cfad3d1415) (u 15 10 0x260f18466094a13082248569854d099a0a4854))) (s 44 (u 15 9 0x18466829215242c284c9854d099a101044) (s 37 (u 16 12 0x304a4c084c0c105aac061c0e48584c2b3427284218483415) (u 15 10 0x260f48545098c12a42b3426308d30a9a0a1044)))) (u 48 18 0x21ec3ba543e1a5e81fcc41a721dbefd3c2b1a5e81fcc05a1a5e81fcc41634bd03f9840e57bf3d007c0c021ec3ba543c3140dbe2804237f1c515cc084f1b85f644224f1b85f644277377d5978056010f61dd2c3a000000001c40721dbefd3c1cb5676851cc064f1b85f64415))) (s 43 (s 44 (u 15 9 0x4c0a6828416a42c284c308d30a9a103426) (s 57 (s 40 (u 14 5 0xc046140846303a406) (s 49 (u 48 18 0x21ec3ba543e2c194cef4c1e177d44f958721a5e81fcc4142abf3655005626a4d568004c021ec3ba543c1a5e81fcc41634bd03f984022047704d985a1a5e81fcc426010f61dd2c3a2c194cef4c2a000000001c4060d650e8c86260d650e8cc208706af873850557e6caa0408) (s 52 (s 42 x (u 15 10 0x260f48565098611882d4c2a90a8d081a133414)) (s 36 (u 47 16 0x43d8774a87c5ae6c7133078aafcd95402b11453a3d804c043d8774a878697a07f31059a5e81fcc02408ca2b5440682d7363899854043d8774b0e8d2f40fe620a000000001c4034bd03f9884c82ddfda5302a872d5d61c28155f9b2a842c) (s 55 (u 14 8 0x7068872a1b9c12416084650adc15) (u 14 12 0x50798624159c0850a88682121c14709a86ef018c0e)))))) (s 54 (s 40 (u 14 5 0x84630398509018c04) (s 51 (s 56 (s 36 (u 48 16 0x87b0ee9443e697a07f3042657bf3d007c2c11bacaf28c2e2328ad510072087b0ee9443ce8afe79dc05005685a692058d2f40fe6004805685a69241e697a07f30414000000006440043d8774a43a09034159e406697a07f304160da3b7c7f04c) (s 55 (s 69 (u 14 10 0x706988a219985821c24242169c2b61b9c15) (s 27 (u 14 5 0x203621b243e6229c27) (s 28 q (s 28 (u 47 14 0xad0b4d260f0658fd6c8c0a34bd03f98834697a07f31058087b0ee941c032e25977c3c38514f65709013fb9b49016043d8774a026155f9b2a842c0000000038800e9340dff0ae872d5d61e011a5e81fcc06e) (u 50 15 0x9769e37fc1e2e25637a510682852701b284c2e25637a51058076bad0c18360590c1c9120e0a55fa2c4604810ad50b79a1600658fd6c8c2e25674f8a610b00ed75a183434000000002b100393ea4a6742b85a2afa5b9008b8958de9406e))))) (u 14 8 0x41b886621208583038c2bf019c08))) (s 37 (u 14 10 0x302086c2108870612885830b1c1830aec06) (s 70 (s 49 (u 13 6 0x10cc85ac31612911884c) (u 13 5 0x1c2243861890d9c0a)) (u 17 11 0x190884084308c10360d0509858342626040611ad80c9418)))) (u 48 16 0x21ec3ba543e065d651a684c2c194cef4c1e2abf3655005608ca2b544072021ec3ba543c8706af87385034bd03f984021a5e81fcc4142047704d98661a5e81fcc426010f61dd2c3a2c194cef4c2a000000001c401a5e81fcc416557e6caa0408))) (u 15 10 0x260f284c68292159a104c0a684c611a615106c)))) (s 56 (s 54 (s 57 (s 49 (u 47 17 0x43d8774a43e6fe38a2b9804f198bae470ada5e81fcc20b318842dd3c0e6bf95901181810f61dd290f02a20cfb04210f712b405072c6210b74e0c4fc696fb6a15810f61dd2a1d2e5381c0f427000000006880f198bae47070d92191072032e5381c0f415) (s 46 (u 48 17 0x21ec3ba543e37f1c515cc08721dbefd3c2b1a5e81fcc41634bd03f9840ea6dac2f6bc0c021ec3ba543c3140dbe280421a5e81fcc05c697a07f3041a7377d5978056010f61dd2c3a4f1b85f64427000000001c40721dbefd3c1cb5676851cc064f1b85f64415) (s 37 (u 48 18 0x21ec3ba543e37f1c515cc08721dbefd3c2b1a5e81fcc41634bd03f9840e1d3fbf00285c021ec3ba543c3140dbe280423d60bb03b862a6dac2f6b84a7377d5978056010f61dd2c3a4f1b85f64427000000001c40721dbefd3c1cb5676851cc06379e40fce86c4f1b85f64415) (s 42 (u 13 5 0x1c1a42d61510e584a) (s 52 (u 13 5 0x1c0c42d21a383584a) (u 13 5 0x1c22434618b0a886c)))))) (s 36 (u 47 18 0x10f61dd2a1f0f069dbdf848697a07f30856697a07f31059023b826ce0708ca2b544072043d8774a8783c9e41baa1082b77af6fa01408ee09b34226c2e352790ac043d8774b0e93182f4f3a13800000001c40697a07f30838ae7d52319018ac27ac4883626305e9e7415) (s 42 (u 14 8 0x30bac2bb023854610a856b072c06) (u 49 16 0x54ce951ca1f0122e27d0b0b907b113df882c41ec44f7e40e15f96c52a03902a674a8e50f1fd33ffee60a8054ce951cc3ae351767bda01403787840412107b113df884406c271036856000000003e20116d9be39a13057e5b14a80d8a3c70b728408)))) (s 20 (s 40 (u 17 9 0x1042261725030a0d87846b4283d051e84cf420) (s 42 (u 14 8 0xb018c2eb0aec08e152c1ca159842) (s 57 (s 71 (s 72 (s 73 (u 13 10 0x3125c2a82662410d9854447705384dc20) (u 48 17 0x21ec3ba543e37f1c515cc084f1b85f6442734bd03f9840e697a07f3041a021ec3ba543c721dbefd3892721dbefd3c2b7377d5978056010f61dd2c3aa6dac2f6bc0c000000001c404f1b85f64415b5676851cc063140dbe280421a5e81fcc0721a5e81fcc416)) (u 48 17 0xa99d2a3943e51e385b944158608d57a341c06c90c883c2e6ade07d4840e61a5ea54240c0a99d2a3943c8608d57a342b8ccb467d9890054ce951cc3a1b4bd73dc072000000007c4051e385b944279cd30c0b0402053fb248284283d889efc416d5bc0fa9041a)) (u 13 8 0x4217033835846e13e2390e5c15)) (s 39 (s 55 (u 15 8 0x3834413182a1846384f21b84381c15) (u 50 17 0xa99d2a3943e0e83dbb92810806c271036c2a6ade07d48102107b113df840202a674a8e50f0054ce951cc3a001989751e151cd655dfb186e01b09c40db07a513de7eadc14000000001f101cd655dfb184e944f79fab70988706af873c2e944f79fab7058c5bf4d4e4872)) (u 48 13 0xa99d2a3943e048b89f42c2ea3c70b72802845b66f8e684c0a99d2a3943c054ce951cc3a7ac176077054c5c4cee7a40206c271036856000000007c4041ec44f7e40e83d889efc04e5d17129d9050))))) (s 40 (u 48 18 0x43d8774a43e34bd03f9841a1bb898970c2e697a07f3040e17a1856c704c043d8774a43c021ec3ba543a1d61cb9c506c7b2e3760b846fa7e851eb85002b42d34941e582562d4f414000000003440faeb46780406582562d4f42602b42d34942a34bd03f98416582562d4f420) (s 57 (s 71 (s 72 (s 73 (u 13 10 0x312504cc4821b111d828e0a709b855c20) (u 48 17 0x21ec3ba543e37f1c515cc083140dbe2804234bd03f9840e697a07f3041a021ec3ba543c721dbefd38927377d5978056721dbefd3c2b010f61dd2c3aa6dac2f6bc0c000000001c404f1b85f64415b5676851cc064f1b85f644271a5e81fcc0721a5e81fcc416)) (u 48 17 0xa99d2a3943e51e385b94415053fb24828428608d57a342b6ade07d4840e61a5ea54240c0a99d2a3943c8ccb467d98908608d57a341c054ce951cc3a1b4bd73dc072000000007c4051e385b944279cd30c0b040206c90c883c2e83d889efc416d5bc0fa9041a)) (u 13 8 0x421703308dc1ae13e2390e5c15)) (s 39 (s 55 (u 51 15 0x2a674a8e50f841ec44f7e20d08706af873c2e356f03ea40810545bcaedfc130054ce951ca1e0054ce951cc3a4a27bcfd5b08d28b87d6a8a0a003613881b60f0000000007c4020f6227bf0805499516715c1b803613881b615083d889efc416) (u 50 17 0xa99d2a3943e0e83dbb9281088706af873c2e6ade07d48102107b113df840202a674a8e50f0054ce951cc3a7359577ec61b8006625d4782801b09c40db07a513de7eadc14000000001f101cd655dfb184e944f79fab709806c271036c2a944f79fab7058c5bf4d4e4872)) (u 49 13 0xa99d2a3943e0245c4fa16174037878404141478e16e5081045b66f8e684c054ce951ca1e01533a54730e98b899dcf48047ac17607702803613881b42b000000001f10083d889efc81c83d889efc04e)))))) (s 20 (s 36 (u 49 17 0xed75a18343e269e39e33207134f1cf1981195efcf401e856b8958de944145c4ac6f4a20b4860ca63200a07b0e5e9b80e00ed75a18343c91f7540610242e3d460e3a1580ed75a18387400000000ac4057bf3d007a0e2e25637a51098c1aca1d1985c14011ce25842) (s 42 (u 14 8 0xb021842b0af854b07285630bac06) (u 49 15 0x2a674a8e50f907b113df882c1b2acda5b04841ec44f7e20a0afcb629501c079d8887450980a99d2a3943c02a674a8e61d000000001f10356f03ea4005006c27103685657bf3d00782a48b6f8614d008583299de985c83d889efc426))) (s 25 (u 49 16 0x54ce951ca1f5d48a101a80c879d88874509883d889efc41441ec44f7e20b036559b4b703857e5b14a80e00a99d2a3943c02a674a8e61d036559b4b61180d84e206d0acaf7e7a00f028000000003e203e86eb432b00907b113df884c2c194cef4c2e) (u 49 17 0xa99d2a3943e5d48a101a8192b37415bd613107b113df882883d889efc416356f03ea42070afcb629501c01533a5472878054ce951cc3a356f03ea40232ea45080d50a80d84e206d0adb4b03cd26028000000003e202734c302c100907b113df884c06c90c883c2e)))))) (s 42 (s 69 (u 15 9 0x3422682b30418454854884861194214c2b) (s 27 (u 45 17 0x735cde1c1e46515aa220a2328ad510228486085ad800ad46c01842c63692d73a1f2328ad51106815e204f085c10f61dd2c3c039ae6f0e153b48d9e0101919456a8882c00000000c4046515aa22103725c07ea1516bb87a2906d19456a88402) (s 28 q (s 28 (s 57 (s 49 (u 15 9 0x30626824d0554211072982130afc2a1846) (s 52 (u 15 9 0x341a6824d0554211068982130afc2a1846) (s 64 (u 13 9 0x1c1a4217057824872c407043857854) (u 15 8 0x60a84108e131846382922004341862)))) (s 47 (u 12 3 0xc1e85ec10) (u 47 15 0x5685a69217846515aa20391a5e81fcc426697a07f30804c6210b74f0b0d2f40fe620a010f61dd283815c6daea70840cb8965df0f38514f657203000000001c400addebdbe82015bbd7b7d0ad9e13bd7702a1a5e81fcc416))) (u 46 15 0x15a169a4c1e9e370bec9009729c0e07c2c697a07f3106810f61dd2836087b0ee950d067e57cb18420cb8965de0e3be59ad164060000000071013f84d869c104a78dbb150acd2f40fe640e9a4cdac20151a5e81fcc416))))) (s 24 (s 43 (s 68 (s 44 (u 15 9 0x485868284111a13284c311130aa42a3420) (s 52 (s 69 (u 15 9 0x3422508530ae606308a90b0d0562121846) (s 27 (u 15 11 0x110f9a0a4c1e9854d08242a308a509900d8c444856) (s 28 q (s 28 (u 46 14 0x198b9acf015b7f1c515cc0219712cbbd0f1b243220e406087b0ee940e34bd03f98416d2f40fe6106891713e8541e855b48ab013000000003440c6210b74f039729c0e07888f7505f87415091713e8542a) (u 49 17 0xd84e206d41e149c07f5f03407f35dfaac0e10f69f548c80c0a99d2a390363dd417e1d20941ec44f7e10591811c837c8567ba82fc3a4154cc6e311582c45ee365b3b0082a674a8e486800000000f4407bd4a7290e070d7f2b20222207f4be6102099835943a3241a))))) (u 15 10 0x260f3414683062208344c2a684de1514264856))) (s 45 (s 37 (u 15 9 0x304a682b303142118889856d04882d4c10) (s 55 (u 47 18 0x10f61dd2a1f1060b458442220c168b0882ad2f40fe61008087b0ee961d021ec3ba543c20c168b08824697a07f31058d2f40fe620d015a169a4c2a557e6caa00dc05685a6930782bac8b9602d186518a1004c631085ba7800000000007102abf365500184677ceec0854) (u 15 8 0x208421124371c14384c612a6061888))) (s 52 (s 44 (u 47 18 0x10f61dd2a1f1a5e81fcc41a34bd03f988282328ad510168d2f40fe621326a4d568004c043d8774a878697a07f3105955f9b2a802c2c194cef4c2a697a07f3080405685a69307a33be776042a1a5e81fcc420631085ba7800000000007102abf36550018010f61dd2c3a) (s 55 (u 47 17 0x21ec3ba543e0cbaca34d098697a07f3105b06b2874660d60d650e8c86e043d8774a878d85c6a4f2160bbea27cac344677ceec0c12697a07f3080405685a693079a5e81fcc215c677ceec0c15631085ba7800000000007102abf36550018010f61dd2c3a) (u 13 6 0x20dc84244470310b0c2b))) (u 47 16 0x43d8774a87cb06533bd3078d2f40fe620a1a5e81fcc4264d49aad00098087b0ee950f0d2f40fe620b2c194cef4c2a697a07f30804043d8774b0eb06b2874642a08ca2b544068631085ba7800000000007102abf365500182abf36550056)))) (s 56 (s 63 (s 55 (s 37 (u 13 9 0x184ae15a10b0dc87ee09615b82bc1c) (s 54 (u 13 9 0x1c22e15a10b0dc86ce09615b82bc1c) r)) (u 13 7 0x41b985684242370310acc1c)) w) (u 49 16 0x54ce951ca1f20f6227bf109836559b4b68568975c07f605402a674a8e61d02a674a8e50f107b113df882c83d889efc41410f69f548c2b0b27d89c1613057e5b14a80e01b2acda5b41c18c4216e9e17000000001f10356f03ea4006107b113df8402))) (s 43 (s 52 (s 49 (u 15 9 0x30625084611be061068682520c2615b415) (s 69 (u 15 9 0x34225084611a606308a90611092615b415) (s 27 (u 14 8 0x80d8868703243e7081c12706988a) (s 28 (u 12 3 0x838c34836) (s 28 (s 54 (s 71 (u 45 14 0x2b42d34983d6b9b1c4c8546f8502e0026043d8774a0e065c4b2ef8785759172c08eaafcd954207697a07f310589fdcda480603a4d037fc2b36486441e000000000071034bd03f98835f5d68cf0402) (s 46 (u 14 9 0x1c1a410888e217183070adc15704b40c) (s 37 (u 13 5 0x184ac2a21b30c485c) (s 45 (u 13 5 0x1c22c2a216b0c485c) (u 13 5 0x1c0ce0d61290d085a))))) (u 13 5 0x1c0ce1021a10d9c1a)) (u 47 17 0x2b42d34941e0876a73b60d032eb28d3413021ec3ba521a021ec3ba50360cb8965de070281edbaef0b105bbfb4a60734bd03f984162d5f90fb20604fee6d2410acbcce7fe16000cb1fad914151963f5b2282400000000d1020b77f694a0d48c28889bc02)))))) (s 54 (s 55 (s 74 (u 47 17 0x21ec3ba543e34bd03f98844697a07f3105846515aa2034021ec3ba543c119456a880d84182d16101588dd657946151a5e81fcc06e237595e5183c043d8774b0e8eed5509e026557e6caa0094631085ba780000000000710306b2874642a34bd03f98402) (u 14 7 0xc0830ac84220c28947030c2c)) (u 14 9 0x141e7051c1821a1056709942aa1b8846)) (s 56 (s 64 (s 74 (u 47 17 0x21ec3ba543e0bd1dca1b0e0b06533bd3068d2f40fe620b021ec3ba543caafcd9540128043d8774b0e88dd6579460aac194cef4880237595e5182405685a6920c00ad0b4d260f17f1bbc2e84c631085ba7800000000007101a5e81fcc02a34bd03f98402) (u 14 7 0xc0830ac84220c0c2c7032894)) (u 13 9 0x1c1ee0a21b30adc20e1370ab10084c)) (s 74 (u 47 16 0x43d8774a87cb06533bd3078d2f40fe620a1a5e81fcc416119456a880e0087b0ee950f155f9b2a802b1a5e81fcc426583299de9854d2f40fe61008087b0ee961d26a4d568004caafcd9540128c6210b74f00000000000e2060d650e8c854) (u 14 7 0xc0830ae89420c0c2c7030842))))) (s 25 (s 56 (s 63 (s 55 (s 37 (u 13 9 0x184ac2b210b0dc87ee097073857c15) (s 54 (u 13 9 0x1c22c2b210b0dc86ce097073857c15) r)) (u 13 7 0x41b90ac8424237031838c2b)) w) (u 49 16 0x54ce951ca1f20f6227bf109843da7d5230ac8975c07f605402a674a8e61d02a674a8e50f107b113df882c83d889efc4140d9566d2da0e0b27d89c1613036559b4b6857ab781f52003218c4216e9e17000000001f10057e5b14a80e107b113df8402)) y))))))) (s 34 (s 42 (s 75 (s 35 (s 36 (s 37 (u 46 18 0x87b0ee950f9a5e81fcc41aa73eb4f45054defe469b044885c5e73b03bb861081bc10087b0ee950f122c51f2d896043d8774b0ea9cfad3d14127f35dfaac15015a169a4c1e0000000071012a5ec5c9848e8afe79dd0af2ddf1c9a406697a07f3105a9cfad3d104a) (s 41 (u 46 18 0x87b0ee950f9a5e81fcc41aa73eb4f45054defe469b052885c5e73b03bb861081bc10087b0ee950f122c51f2d896043d8774b0ea9cfad3d14127f35dfaac15015a169a4c1e0000000071012a5ec5c9848e8afe79dd0af2ddf1c9a406697a07f3105a9cfad3d1422) (s 44 (u 15 9 0x485820a4d099a0a4c0a6094a10a6151846) (u 46 18 0x87b0ee950f9a5e81fcc41aa73eb4f4504a9cfad3d1415885c5e73b03ba2bf9e7742b087b0ee950f122c51f2d896043d8774b0e8defe469b0447f35dfaac153b861081b85805685a69307800000001c404a97b17261232ddf1c9a406697a07f3105a9cfad3d1422)))) (s 39 (s 76 (u 16 14 0x341a341530981c0e4c102896785414244c0834124c2bac0634161848) (s 37 (s 27 (u 13 7 0x30fb814844c4c612b09c836) (u 46 18 0x43d8774b0f85759172c044557e6caa104262675573c0250161240f0ac32e25977c3c4182d1611048658fd6c8c0a4182d1610129a5e81fcc41a043d8774a0d83057d7680424182d161105555f9b2a840e00000000710015a169a4c1e697a07f310586c90c883848)) (s 41 (u 48 18 0x17305c654c1a4f1b85f6441534bd03f9840e7377d5978410549117690054032e25977c3e032e25977c3c37f1c515cc084f1b85f644121b6de3d9e852032e259778985249ab8dbc22b5676851cc06015a169a4c1e721dbefd3c2b000000001c4017305c654c163140dbe28096) (s 44 (u 15 9 0x1846684d30a9a0a4c0a609441494214858) (u 48 18 0x21ec3ba543e1a5e81fcc41a000000001c404f1b85f644153140dbe28096b5676851cc06021ec3ba543c7377d5978058010f61dd2c3a1a5e81fcc0444f1b85f64412015a169a4c1e57bf3d00785437f1c515cc0834bd03f9840e721dbefd3c2b1a5e81fcc4164f1b85f64422))))) (u 47 17 0x65c4b2ef43e9e370bec8814245c4fa15054183d8a6b822401ed17f840e280b0920708c10390f3b704032e25977a1e4f1b85f6404e065c4b2ef874245c4fa150495377fff4421091713e85422000000009881c9cd8016b00820721e76e0f145b2598a848))) (s 77 (u 15 9 0x3422682b304144b309a90a910926159846) (s 27 (u 14 5 0x2036211243e704989a) (s 28 q (s 28 (u 46 17 0x2b42d34941eb94e0703d054f712b405044c6210b74f03bf1a5bedac10087b0ee940e065c4b2ef43c151067d8225b4bd03f9841ab94e0703d0487a92abf985400000000d1037f1c515cc02f198bae470adb243220e406d2f40fe6105ae5381c0f422) (u 46 18 0xad0b4d2507ae5381c0f4153dc4ad01411318842dd3c0efc696fb6b04021ec3ba503619712cbbc0e054419f60896d2f40fe6106ae5381c0f4121ea4aafe615043d8774a43400000000d1037f1c515cc02f198bae470adb243220e406d2f40fe6105ae5381c0f422)))))) (s 20 (u 47 18 0x32e25977a1f557e6caa00280cc5cd67882a0883de45011155f9b2a8207032e25977c3a9e370bec883419712cbbd0f020721e76e0f040e43cedc2a595fa0aa012c198b9acf1088000000026207377d59784020cc5cd678824fc696fb6b002994e4e28e054f1b85f64416) (u 12 2 0x854828))) (s 24 (s 47 (u 46 15 0x21ec3ba543e8305a2c200c0d2f40fe640e043d8774b0e9a5e81fcc41a087b0ee950f048b89f42c1e122e27d0b0a9eea0bf0e85442ada45581083317359e05e00000000710278dc2fb24025ca70381f001a5e81fcc416) (s 37 (u 47 17 0x65c4b2ef43ea02c2481c060245c4fa15054183d8a6b8222c194cef4c0e065c4b2ef8753c6e17d9106832e25977a1e040e43ced85e9e370bec80a8a9bbfffa210848b89f42825000000004c40e43b7dfa7804245c4fa1509de33175c8e004f1b85f64416) (s 41 (u 47 17 0x65c4b2ef43ea02c2481c060245c4fa15054183d8a6b8292c194cef4c0e065c4b2ef8753c6e17d9106832e25977a1e040e43ced85e9e370bec80a8a9bbfffa210848b89f42a11000000004c40e43b7dfa7804245c4fa15049e33175c8e004f1b85f64416) (s 68 (s 76 (u 13 7 0x70310a5898e0d3093095c16) (u 48 17 0x122e27d0a4129498c897ac0e1314e18cd0988b222a5fb41a122e27d0a415a7d54f415c021314e18cd43e1314e18cd43c081c879db05eb14bed79505454ddfffd10422543095d74220000000094403c662eb918880c6badc9d044516c9662a4068b222a5fb416)) (u 49 17 0x91713e85422803da2ff00180245c4fa15048122e27d0a82a2c194cef488804c53863361f13c6e17d910681314e18cd878040e43ced85e278dc2fb202a0a9bbfffa2108065c4b2ef848000000004c404f1b85f6420100c1ec535c1112931912f58004f1b85f64416))))) (s 75 (s 35 (u 48 18 0x122e27d0a4229e370bec8054122e27d0a415060f629ae0449498c897ac0e081c879db0309e370bec841a1314e18cd43c122e27d0a4271314e18cd43e54ddfffd1042065c4b2ef424000000009440a7d54f415c02081c879db41e516c9662a4069e370bec84163c662eb91846) (s 76 (u 15 11 0xd069a0ac830512cd09fe061424308cc262615b416) (u 45 18 0xddea6078016bacbb044154517d8bf42262329b5a103bdcd7c5d006024595fd809619712cbbe1f0cb8965df0f065c4b2ef131c305d230402cf478a3de115aeb2ec1104ae60b8ca983415a169a4c1eec653ca1e15b2d0bac0101ae60b8ca982c00000001c40))) (u 45 18 0x2b42d34983d060b45844228305a2c220a95d645cb0112abf3655081d55f9b2a8030d2f40fe620d0cb8965df0f20c168b0884e32e25977c3e32c7eb6442a0c15f5da025821ec3ba584800000001c40faeb467820150161240f0acd9219107801a5e81fcc416)))) (s 20 (s 43 (s 78 (s 35 (s 36 (s 44 (u 15 9 0x48586828d09a6051846508530a88223420) (s 42 (s 75 (s 52 (s 40 (u 15 9 0x109c30b07038e158896380861524286406) (u 47 17 0x43d8774a43e06afcf47d138d2f40fe6105905bbfb4a42c2abf3655040e3c06a4697856087b0ee950e821ec3ba521e4b76b5be4c1a9899d55ce0a0faeb4678012065d651a682116b9b1c4cc1205685a69283c00000000d100b5cd8e2660a87933b419868)) (u 46 17 0x21ec3ba543e697a07f31099a5e81fcc4162808d54990aa217179cec0e043d8774b0e88a81eb81856087b0ee950f3ebf394be40a5ae83ef7c2712a5ec5c98482328ad5101a1a5e81fcc4142808d549907800000001c406d1f3624210b2ddf1c9a406)) (u 48 15 0xa99d2a3943e7ac17607740a83d889efc41606c271036858a2e03acef40e06c271036c1e054ce951cc3a0a99d2a3943c83d889efc41a60f3f5d7104664d0d910904845b66f8e6896048b89f42c2e000000007c40e008cbe9c406)) (u 48 15 0xa99d2a3943e7ac17607705483d889efc41606c271036858a2e03acef40e06c271036c1e054ce951cc3a0a99d2a3943c83d889efc41a60f3f5d7104664d0d910904845b66f8e6842048b89f42c2e000000007c40e008cbe9c406))) (s 79 (u 48 18 0x21ec3ba543e1a5e81fcc41a1a5e81fcc4141a5e81fcc4161a5e81fcc4260e3fbcc7009e1bb898970c0a010f61dd2c3a021ec3ba543c557e6caa0408bbc3b380bc02186518a10042015a169a4c2a015a169a4c1e000000001c4008ca2b5440441a5e81fcc4208706af873848) (s 45 (s 37 (u 16 13 0x341e289e1c0e340a3056105a3415304a342a4c08ac0634121848) (u 13 10 0x383dc26e05615b09484482170ab82889c)) (u 13 10 0x383dc14e13702b0ac89c82170a90b5c20)))) (u 13 7 0x611b829c26c4e2109089c20)) (s 46 (s 55 (u 47 17 0x21ec3ba543e34bd03f9882c5df513e5617306b28746437557e6caa0028c1aca1d19834043d8774b0e810f61dd2a1e36171a93cc100cbaca34d08519df3bb03049a5e81fcc201015a169a4c1e000000003880d2f40fe610ad8c4216e9e004677ceec0c15) (s 68 (s 45 (s 75 (s 37 (u 13 7 0x612b11189c44b70550b5c12) (u 13 10 0x383d88884e61590b9c1a421211385584a)) (u 13 7 0x707b11109cc2b702912dc2a)) (u 13 10 0x383c85cc4442730adc1ae10210b85485a)) (s 42 (u 47 18 0x10f61dd2a1f1a5e81fcc41a286de132882850dbc265109aabf365500142497a4f18088021ec3ba5874087b0ee950f2183dc3fc0371a5e81fcc4164e9e3fd0f0a805685a6930a9a5e81fcc201015a169a4c1e0000000038801af3eb7701118c4216e9e001436f0994420) (u 47 15 0x87b0ee950f8d2f40fe620d010f61dd2c3aaafcd954005069c67699215010f61dd2a1e34bd03f9840234bd03f9882c3b03c2b101080ad0b4d26150d2f40fe60880146faf0c85c00000000710172b67c1ae00015a169a4c1e)))) (s 45 (s 68 (s 44 (u 13 6 0x30b1888e054271085c2a) (s 75 (s 52 (s 37 (u 13 7 0x612b111c1542d627112dc12) (s 55 (u 14 8 0x7068888705505821a1c1250ae86e) (u 13 9 0x1c1e42161bb0ad84ae0a7099089c2a))) (s 79 (u 47 17 0x43d8774a43e697a07f3084c46515aa201a1a5e81fcc20b0cbaca34d042d2f40fe60857b0b8d49e416010f61dd2a1d043d8774a43c36486441c80d023b826cc2798c4216e9e0737f1c515cc0205685a69283c00000000d1018c4216e9c4434bd03f98414) (s 55 (u 13 8 0xe1161bb82bc2bc2c216912dc12) (u 13 6 0x383c89e44e61bb855856)))) (u 48 17 0x43d8774a43e583299de941e119456a8805c34bd03f98416c1aca1d1940a34bd03f9841434bd03f98426557e6caa0056043d8774a43c1b243220e4064d49aad00096318842dd3888318842dd3c0e37f1c515cc02021ec3ba543a000000003440583299de942a))) (s 39 (s 44 (u 47 16 0x43d8774a87caafcd9540160d2f40fe620a08ca2b54405caafcd9540051835943a33028087b0ee961d021ec3ba543c34bd03f9882c697a07f310993526ab400212c194cef4c2a697a07f3080405685a69307800000000e20318842dd3c00) (s 75 (u 15 11 0xd056615985c50b53058c44342790b0a25be11484e) (u 47 16 0x43d8774a87cb06533bd30793526ab4004b08ca2b54405caafcd9540050c6210b74f00155f9b2a802b021ec3ba543c34bd03f9882c697a07f3109800000000e202c194cef4c2a697a07f30804043d8774b0eb06b287466051a5e81fcc414))) (u 47 14 0x10f61dd2a1f1a5e81fcc04eaafcd954005069c676993028051bebc3217021ec3ba543c021ec3ba58743b03c2b101080ad0b4d261534bd03f9840202b42d34983c00000000710172b67c1ae000d2f40fe6088))) (s 68 (u 15 10 0x260f3414684d302a42b1888508530a882d3420) (s 57 (s 44 (u 47 16 0x43d8774a87c2328ad510170d2f40fe620a1a5e81fcc426aafcd9540051835943a33028087b0ee961d021ec3ba543c34bd03f9882caafcd95401613526ab400212c194cef4c2a697a07f3080405685a69307800000000e20318842dd3c00) (s 54 (s 52 (s 42 x (u 47 16 0x43d8774a87cb06533bd3078d2f40fe620a557e6caa002834bd03f9884caafcd954015810f61dd2a1e1a5e81fcc4164d49aad00084b06533bd30a9a5e81fcc201010f61dd2c3a000000003881835943a321518c4216e9e0008ca2b54405c)) (s 75 (s 39 (s 37 (u 15 11 0x1e12a60b1888512d216143618686825213a615b415) (u 47 18 0x10f61dd2a1f2c194cef4c1e2efa89f2b0e555f9b2a800a0d2f40fe62132abf36550056043d8774a878697a07f31050d2f40fe620b60d650e8c84a4d49aad00084b06533bd30a9a5e81fcc201010f61dd2c3a000000003881835943a330698c4216e9e002047704d985a)) (u 49 17 0xa99d2a3943e1eea0bf0ea0d052701fd7c1cb56f03ea4005060d650e8c88802a674a8e61d02a674a8e50f107b113df809c4cc6e31158580fe97cc204210f7505f87504a0f6227bf080406c271036c1e000000003e2011811c837d0adef529ca438003dd417e1d415)) (u 47 16 0x43d8774a87cb06533bd3078d2f40fe620b08ca2b544068aafcd9540050aafcd954015810f61dd2a1e1a5e81fcc42634bd03f988289a9355a0025960ca677a61534bd03f98402021ec3ba587400000000710306b28746605318842dd3c00))) (u 47 18 0x10f61dd2a1f2c194cef4c1e34bd03f9882955f9b2a800a0d2f40fe62132abf36550056043d8774a878697a07f31058bbea27cac3926a4d5680042583299de9854d2f40fe61008087b0ee961d000000001c40408ee09b30d9835943a330698c4216e9e0060d650e8cc20))) (s 54 (s 37 (u 47 17 0x21ec3ba543e34bd03f98094043d8774b0eaabf3655001434d01fa30c0a0146faf0c85c087b0ee950f046515aa20361a5e81fcc4161a5e81fcc1103b03c2b101080ad0b4d261534bd03f9840202b42d34983c00000000710172b67c1ae0008ca2b544072) (s 56 (s 64 (u 47 17 0x21ec3ba543e0aeb22e580e0aafcd95410688305a2c220ad57e6caa00286c2e35279814043d8774b0e810f61dd2a1e1a5e81fcc416557e6caa01006194628401080ad0b4d261534bd03f9840202b42d34983c0000000071018c4216e9e001060b4584412) (u 13 9 0x1c1ee0a709b0ad84ac40210b85485a)) (u 47 16 0x43d8774a87c2328ad5101c0d2f40fe620a1a5e81fcc426aafcd9540051835943a3302955f9b2a802b021ec3ba543c34bd03f9882cb06533bd30793526ab400212c194cef4c2a697a07f30804043d8774b0e800000000e20318842dd3c00))) (u 47 18 0x10f61dd2a1f1a5e81fcc41a34bd03f98828697a07f3109aabf365500144677ceec0c0a557e6caa00ac087b0ee950f0d2f40fe620b2c194cef4c1e4d49aad00084b06533bd30a9a5e81fcc201010f61dd2c3a0000000038802328ad5101b18c4216e9e001a5e81fcc420))))))) (s 54 (s 46 (s 45 (u 48 18 0xa99d2a3943e0fcc4de21c047f4cfffb9c2b83d889efc41673ee8038040e6404768044150a99d2a3943c886413e3ec1a1fd2f984085a5f78ec8c1c22640476804412860f70ff0056054ce951cc3a000000007c40a38ee1899c022441e18e04067f4cfffb9c1c0183d8a6b85c) (s 71 (u 47 17 0x43d8774a43e6fe38a2b98045914ebece168709567c160a697a07f3041a631085ba781c6c90c883901821ec3ba521e021ec3ba543a2328ad5100b88c0014c02108709567c161302b42d3490560000000068810b3ec3c6b080a1107c9844734bd03f98416) (u 47 17 0x21ec3ba543e237595e5182a0b84f40da1688dd6579460934bd03f9841a1d66334a311cc6210b74f01010f61dd2a1e010f61dd2c3a119456a880b824fa88774108d2f40fe620b015a169a485600000000388199151b5af008451db851e10557e6caa0028))) (s 75 (s 39 (s 42 (s 57 (s 36 (u 47 17 0x21ec3ba543e254bd8b93090e8afe79dd0acd2f40fe620b2217179cec0e539f5a7a282a087b0ee950f091628f96c4b499d2527c054539f5a7a2824ee184206e158087b0ee961d000000001c401bdfc8d360e4cb77c7269019d15fcf3ba0e442e2f39d41a) (s 37 (u 16 13 0x304a4c2b1c0e34152896106c4854341248564c08ac064c1c1848) (s 45 (u 16 13 0x34224c2b1c0e34152896105a4854341248564c08ac064c1c1848) (u 13 5 0x1c1a439216b095854)))) (s 40 (u 16 11 0xac227c2bac164896386c387278507856a84e1c2e7c1c) (s 55 (u 50 14 0x2a674a8e50f811bacaf28c2e20f6227bf105883d889efc06e390edf7e9d0280a99d2a3943c01533a54730e883d889efc41a18053c62ca10907b113df840201b09c40da158000000007c40929eddb9dc141ab781f520408) (u 16 12 0x3422ac167c267c147c062096106c3872786ea84e1c2e7c08)))) (s 37 (u 13 6 0x3095c16c2a21b10b984e) (s 45 (u 13 6 0x3845c16c2a21690b984e) (s 52 (u 13 5 0x1c0c434706b09485a) (u 13 6 0x3845c16c2a21b10d184e))))) (u 46 14 0x87b0ee950fa0c168b080284625680450acd2f40fe640e087b0ee950f1a5e81fcc04e0daeb46f61092e3709b5856045373ad101000000001c40a28a7f99900846a93fddc2e46256804507010f61dd2c3a)) (s 45 (u 48 17 0x65c4b2ef43e50161240e0284f1b85f644164f1b85f6440a2c194cef4c0e091713e85415065c4b2ef43c0307b14d705a2a6efffe8896091713e85412040e43ced856091713e85422000000004c40ae83edb654023c662eb91c04032e25977c3a4f1b85f6441a) (s 52 (u 46 17 0x21ec3ba543e8305a2c200a08d089e21868d3407e8c3068d2f40fe640e23422788616821ec3ba543c05685a6930a8ec0f0ac4096028df5e190b9a719da64c2005685a69307800000001c40ee184206f0093f84d869c04043d8774b0e9a5e81fcc416) (s 37 (u 49 16 0x54ce951ca1f28f1c2dca00a107b113df882cfe99fff7340a20f6227bf20702a674a8e50f057e5b14a80d845b66f8e68960245c4fa16170afcb629501a00d84e206d0ac000000007c40916df0c29a011745c4a7650100a99d2a3987483d889efc04a) (s 55 (u 49 14 0x1533a547287dab781f52002841ec44f7e20b390edf7e9d028237595e5185c0a99d2a3943c300a78c5944b20f6227bf10680d84e206d0ac000000007c40d35a35ba7a0127c0d5e55d0100a99d2a3987483d889efc06e) (u 50 18 0x1674da3e902250d7c21660283b6c870c9b050b8958de944160d4723924a1b84677ceec0c2e03b5d6860d0f0edb21c32684a025da78dff0a84cce9881a0962e25637a510684f3b5ebb785a000000002b101712b1bd28402025da78dff078076bad0c1c3a3b6c870c9b0980ed75a18343e))))))) (s 56 (s 42 (u 13 5 0x1c1a43870830a886c) (s 72 (s 68 (s 69 (u 14 4 0x622a42421b1c26) (s 27 (u 15 11 0x110f9a0a48546841307a4482842311130aa01b308a) (u 49 17 0xfe6bbf55c3e0b338ce4520a58b4d4a77c1502cce33914841409a177d840e07f35dfaac1b0bed0cf8030f317133b9e8835d6792421040267d27bceec212182355e8c22317133b9e882c1447530a385603bbd9a17036000000005b1002cce3391484c145b2598ac2e))) (u 49 14 0x1533a547287c83d889efc41a3d60bb03b82a000000001f1001533a5472878048b89f42c2e20f6227bf044116d9be39a10b56f03ea4005083d889efc41603613881b42b7a282c1b35009c1df391aa808054ce951cc3a)) (u 48 17 0x65c4b2ef43e1060b45840704b2c01012c2b032e25977c3a31221d08c415803da2ff041a000000004c40065c4b2ef43c333d9300ac0c4f3a44d000904f1b85f64416053fb2482c00401ed17f840e03057d76842e31221d08c4124b2c01012c1c5e183a6d0402))) (s 39 (s 75 (s 63 (s 40 (u 50 16 0x3b5d6860d0f9712b1bd284022e25637a51050af7e7a00f42b2e25637a510588975c07f60502e25637a510980ed75a18343c1835943a330ba5674f8a600282e3d460e3a158076bad0c1c3a000000002b10014011ce258962bdf9e803d0703d872f4dc070) (s 37 (u 13 6 0x3095c1643f613b814870) (u 49 17 0xa99d2a3943e41ec44f7e20d20f6227bf105107b113df882c1b2acda5b05041ec44f7e21302a674a8e50f107b113df8094054ce951cc3a160ca677a6176ade07d4800a20f6227bf080406c271036856000000003e200ae97c044d02879d8887450842bf2d8a5406c))) (u 48 18 0x43d8774a43e34bd03f9841a34bd03f984140addebdbe42b34bd03f98416119456a8807e34bd03f98426043d8774a43c13883e6aec2e697a07f30402a55fa2c460280d921910705601674da3ec2c00000000344034bd03f98420021ec3ba543a0addebdbe41c1149a1eb6042)) (u 49 16 0x54ce951ca1f225d701fd902907b113df88281b2acda5b42b41ec44f7e20b0b27d89c1625907b113df884c0a99d2a3943c18c4216e9e176ade07d4800a043da7d5230ac054ce951cc3a000000003e2041ec44f7e100836559b4b68382bf2d8a54070)) (u 48 17 0x43d8774a43e34bd03f9804e34bd03f984140addebdbe42b34bd03f9842034bd03f98426043d8774a43c13883e6aec2e1149a1eb6042a55fa2c460280d921910705601674da3ec2c000000003440697a07f30402119456a8806c0addebdbe41c021ec3ba543a))))) (s 24 (s 43 (u 47 18 0x10f61dd2a1f2abf3655005634bd03f98828d2f40fe6100960ca677a60f557e6caa0030043d8774a878697a07f31098d2f40fe620b26a4d5680042583299de9854697a07f31068087b0ee961d000000001c40119456a8808919df3bb020a18c4216e9e001a5e81fcc420) (s 45 (u 48 18 0xfe6bbf55c3e64047680441293c293a7840273ee8038040e0fcc4de21c000fe6bbf55c3c83d889efc41a7f4cfffb9c2b83d889efc4166404768044227f4cfffb9c1c048b89f42828054ce951cc24000000007c406404768044152156d22ac05a2441e18e0406860f70ff0056) (s 71 (u 46 17 0x2b42d349056384ab3e0b050e12acf82c20dfc71457300b18842dd3c0ed2f40fe6106865c4b2ef43c50883e4c223b4bd03f984168c0014c0210865c4b2ef43e12c3914ae16821ec3ba542400000000d1034bd03f980286c90c8839018e12acf82c26) (s 54 (s 68 (s 37 (u 47 17 0x15a169a48563777ccb2e110d2f40fe610096bb58a5fe091a5e81fcc41a065c4b2ef8783c9e41baa1b2abf365500181a5e81fcc4165aed6297f0940cb8965df0f96bb58a5fe0a810f61dd2c24000000003880697a07f300a18c4216e9e002a6efffe888e) (s 52 (u 13 5 0x1c0cc2521a10b5c1a) (u 48 16 0x6c271036856c5c4cee7a40241ec44f7e40e048b89f42c2e0fe6bbf55c3c2bf2d8a5406ca3c70b72803083d889efc41645b66f8e68420fe6bbf55c3e2bf2d8a54068054ce951cc24000000007c40fe99fff730285d17129d940083d889efc422))) (u 49 14 0x91713e8585c83d889efc41a83d889efc201107b113df82201fcd77eab879ab781f52003041ec44f7e20b116d9be39a1081fcd77eab87c054ce951cc24000000003e201eb05d81dc0a1c1df391aa80006c271036856)) (s 57 (s 72 (s 68 (s 69 (u 14 4 0x622886c9091c26) (s 27 (u 16 13 0x4c1e4c2a34147c204890187228421888a43e4c124c1aa036788a) (u 49 17 0xfe6bbf55c3e0b338ce4520a0599c6722908000000002d8818b899dcf441a17da19f0061e62e26773d105bacf248420804cfa4f79dd84243046abd184401ddecd0b81b01fcd77eab06d409a177d840eb169a94ef8140511d4c28e1582cce3391484c145b2598ac2e))) (u 49 14 0xd84e206d0ad07b113df840207f35dfaae1f20f6227bf1068091713e8585dab781f52003020f6227bf044116d9be39a10907b113df882c054ce951cc24000000003e201eb05d81dc0a1c1df391aa8000fe6bbf55c3c)) (u 50 15 0x2957e8b11c3e1336ad67f30ba2bc6471d0c022074bb239f0381bb79592f08e0a55fa2c470f2501fd268203017a13ef1930311b9c2a5c7c1c0371fe0ec3090000000013c4046e70a971f0ad56cc99d5c4164b4bd40c8824156cc99d5c41a)) (u 49 15 0x1b09c40da15907b113df88282bf2d8a5407283d889efc2010b06533bd30b81fcd77eab879ab781f52003041ec44f7e20b0f3b110e8a1081fcd77eab87c054ce951cc24000000003e202bdf9e803c0a036559b4b680083d889efc426)))))) (s 43 (s 68 (u 15 10 0x260f3414311121594214c2a684c41124143420) (s 45 (s 75 (s 71 (u 13 6 0x211dc2b44b7033061888) (s 37 (u 13 9 0x184ae15c25b819c12c1870550b488e) (s 74 (u 47 18 0x10f61dd2a1f1a5e81fcc41a583299de983d55f9b2a80250d2f40fe620a021ec3ba543c8cef9dd81050aafcd9540158d2f40fe620b08ca2b544044583299de9854d2f40fe61008087b0ee961d000000001c404d49aad00084697a07f301298c4216e9e001a5e81fcc426) (u 16 12 0x3422341528961c0e1c044c08483034124c0c105aa8944c2b)))) (u 46 15 0x21ec3ba543e8305a2c2102278dc2fb240234bd03f9903848b89f42c1e087b0ee950f010f61dd2c3a697a07f310590ab69156096122e27d0b0a83317359e056000000007101eea0bf0e828dfaca643f001a5e81fcc41a)) (s 52 (s 55 (s 75 (s 49 (u 13 9 0x1c0ce15e1b912c868e0960c30c5c15) (s 46 (u 13 9 0x1c0ce15e1b912c85ce0960c3835c15) (s 64 (u 13 9 0x1c0ce15e20112c868e0960c3835c15) (u 13 10 0x383dc14e13618b0ac842e15620305085c)))) (u 48 15 0x21ec3ba543e11bacaf28c1e1a5e81fcc41a1a5e81fcc06e557e6caa04081ddaaa13c096021ec3ba543c34bd03f984021060b45840561a5e81fcc41611bacaf28c2a010f61dd2c3a000000001c404677ceec08288706af873c00)) (u 13 9 0x1c1ee0a709b0ac842e1561b90b5c20)) (s 54 (s 37 (u 13 5 0x184a43621a3051c18) (s 39 (u 13 6 0x384584e436705b050868) (u 46 17 0x21ec3ba543e5ae6c7133079a5e81fcc414697a07f3109955f9b2a842cd2f40fe6100821ec3ba543c697a07f3012955f9b2a80564514e8f601096b9b1c4cc2a697a07f3013810f61dd2c3a000000007100658fd6c882870a29ecaf0008ca2b54405a))) (s 74 (u 47 16 0x43d8774a87c2328ad5101a0d2f40fe620a1a5e81fcc426aafcd9540128d2f40fe6100810f61dd2a1e2abf36550056583299de983c9a9355a0010960ca677a6151a5e81fcc416021ec3ba587400000000710306b28746414318842dd3c00) (s 80 (s 27 (u 14 14 0x20d9c1430b0c3e4158842709942a50798a021b0c08a251c20) (u 47 16 0x21ec3ba587c697a07f31051023b826ce16000000001c408bfbad124804043d8774a0d819712cbbe1e0a77c607685634bd03f9882c19759469a108d2f40fe62130bd1dca1b42a17a3b943683c45034a3e901046515aa20342b9f548c6094)) (u 47 16 0xed5541084c679f5d711068cf3ebae2050032e25977c2b38514f657808557e6caa10b019712cbbe1d0076aaa0841402b42d34983c4c60bd3cf0302441e18e0180683d9647424004f1c6b00d0000000007102872d5d61e011a5e81fcc416))))))) (s 45 (u 48 18 0xa99d2a3943e0fcc4de21c00860f70ff005693c293a7840273ee8038040e7f4cfffb9c2b0a99d2a3943c83d889efc41a83d889efc4166404768044226404768044127f4cfffb9c1c054ce951cc3a000000007c406404768044152156d22ac05a2441e18e0406048b89f42828) (s 25 (s 71 (u 46 17 0x43d8774a43ed2f40fe61068e12acf82c14384ab3e0b098e12acf82c20dfc71457300b18842dd3c0e10f61dd290f021ec3ba543ad2f40fe6105a3000530084250883e4c22382b42d34905600000000d1034bd03f980286c90c88390184b0e452b85a) (s 54 (s 68 (s 37 (u 47 17 0x21ec3ba543e34bd03f98834a9bbfffa2238dddf32cb84434bd03f984025aed6297f824087b0ee950f0793c8375436010f61dd2c3a34bd03f9882cb5dac52fe12aabf36550019015a169a4856000000003880697a07f300a18c4216e9e002d76b14bfc15) (s 52 (u 13 5 0x1c0cc2521a383485a) (u 46 17 0x21ec3ba543e028df5e190b9a5e81fcc4229e370bec9008d2f40fe640e087b0ee950f08ca2b54406c043d8774b0e9a5e81fcc4163b03c2b1010815a169a4c2a8305a2c200c815a169a4c1e0000000071034d01fa308284fe1361a70008ca2b544068))) (u 49 14 0x1533a547287c41ec44f7e08803613881b42b20f6227bf106a0f6227bf08040a99d2a3943c02a674a8e61d20f6227bf10588b6cdf1cd085ab781f5200320245c4fa1617000000001f100f582ec0ee050e0ef9c8d5400)) (s 57 (s 72 (s 68 (s 69 (u 14 4 0x6229c26909086c) (s 27 (u 16 13 0x4c1e3414788a7c2048901888187228424c2a4c124c1aa036a43e) (u 49 18 0x1fcd77eab87c23ebfbcf741411f5fde7ba1308fafef3dd08000000002d8818b899dcf441a17da19f0061e2332d19f66223acf248420804dae9094e30420a23a9851e1562e26773d10581fcd77eab06d409a177d840ebb8d52d414140511d4c28f07817f2a7dfa0d8145b2598ac2e))) (u 47 15 0x87b0ee950f8d2f40fe620d010f61dd2c3a697a07f30804028df5e190b810f61dd2a1e1a5e81fcc4161a5e81fcc1103b03c2b101080ad0b4d2615557e6caa003202b42d34983c000000007100d38ced324142e56cf835c00)) (u 50 15 0x1b8ff076143e06ede564bc2392d2f503220908af191c74300881d2ec8e7c0e46e70a971f0ac1b8ff076143c17a13ef1930304cdab59fcc2e9407f49a080c80dc7f83b0c3a000000004f1011b9c2a5c7c1c55b326757105956cc99d5c41a)) (u 49 16 0x54ce951ca1f0aafcd95410b907b113df882883d889efc42615f96c52a03941ec44f7e10081533a5472878054ce951cc3a41ec44f7e20b103ea202401080d84e206d855ab781f52003203613881b60f000000001f10171ea3071d05021ed3ea91c00)))) y)))))))
end _IS726_3
set_option maxHeartbeats 125000000 in
private theorem treeZhPaySb733 {i b v k r e w g a z u n D remU remA remT height c:ℤ}
 (q0:0 ≤ i)
 (q1:0 ≤ i-b)
 (q2:0 ≤ b)
 (q3:0 ≤ v)
 (q4:0 ≤ 1-i-v)
 (q5:0 ≤ e)
 (q6:0 ≤ 1-e)
 (q9:0 ≤ 2*k-w-4*v+3*i-b)
 (q10:0 ≤ a)
 (q11:0 ≤ z)
 (q12:u ≤ z+k-r+w∧z+k-r+w ≤ u)
 (q13:0 ≤ D+remU)
 (q14:0 ≤ remU)
 (q15:0 ≤ 1-remU)
 (q19:0 ≤ remA)
 (q20:0 ≤ 1-remA)
 (q21:0 ≤ remT)
 (q22:0 ≤ 1-remT)
 (q23:0 ≤ g-16)
 (q24:z ≤ 0∧0 ≤ z)
 (q25:0 ≤ -v∨0 ≤ e-1)
 (q26:w ≤ 2*g+a-r∧2*g+a-r ≤ w)
 (q27:0 ≤ 2*r+i-4*v-w)
 (q28:0 ≤ 4*g+4*r-2*e+5*i+2-5*w)
 (q29:0 ≤ -v∨0 ≤ a-1)
 (q30:0 ≤ -v∨0 ≤ 1-a)
 (q31:0 ≤ height-16)
 (q33:0 ≤ height-g∨0 ≤ g-2*height)
 (q35:0 ≤ height-g∨0 ≤ g-3*height∨0 ≤ c-g)
 (q36:0 ≤ c)
 (q37:0 ≤ c-g+height)
 (q38:height ≤ 16∧16 ≤ height)
 (q39:0 ≤ -1-(18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(remA)+4718946952*D+569129893*c))
 (extra40:0 ≤ (0)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(2))
 (extra41:0 ≤ (-8)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(-4))
 (extra42:0 ≤ (-1)-(2*k-w)∨0 ≤ (2*k-w)-(0))
 (extra43:0 ≤ (0)-(b)∨0 ≤ (b)-(1))
 (extra44:0 ≤ (0)-(remT)∨0 ≤ (remT)-(1))
 (extra45:0 ≤ (-2)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(0))
 (extra46:0 ≤ (-1)-(D)∨0 ≤ (D)-(0))
 (extra47:0 ≤ (0)-(i)∨0 ≤ (i)-(1))
 (extra48:0 ≤ (-12)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(-8))
 (extra49:0 ≤ (0)-(e)∨0 ≤ (e)-(1))
 (extra50:0 ≤ (0)-(a-remA)∨0 ≤ (a-remA)-(2))
 (extra51:0 ≤ (0)-(a)∨0 ≤ (a)-(1))
 (extra52:0 ≤ (-4)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(0))
 (extra53:0 ≤ (-6)-(3*u-3*remU-4*g)∨0 ≤ (3*u-3*remU-4*g)-(-4))
 (extra54:0 ≤ (-2)-(a-remA)∨0 ≤ (a-remA)-(0))
 (extra55:0 ≤ (-4)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(-2))
 (extra56:0 ≤ (0)-(remU)∨0 ≤ (remU)-(1))
 (extra57:0 ≤ (-8)-(3*u-3*remU-4*g)∨0 ≤ (3*u-3*remU-4*g)-(-6))
 (extra58:0 ≤ (0)-(3*r-2*g)∨0 ≤ (3*r-2*g)-(1))
 (extra59:0 ≤ (-4)-(3*u-3*remU-4*g)∨0 ≤ (3*u-3*remU-4*g)-(-2))
 (extra60:0 ≤ (-1)-(3*w-4*g)∨0 ≤ (3*w-4*g)-(0))
 (extra61:0 ≤ (0)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(4))
 (extra62:0 ≤ (0)-(r-k)∨0 ≤ (r-k)-(1))
 (extra63:0 ≤ (0)-(3*u-3*remU-4*g)∨0 ≤ (3*u-3*remU-4*g)-(2))
 (extra64:0 ≤ (-2)-(3*u-3*remU-4*g)∨0 ≤ (3*u-3*remU-4*g)-(0))
 (extra65:0 ≤ (8)-(r-e)∨0 ≤ (r-e)-(10))
 (extra66:0 ≤ (-1)-(k-2*height)∨0 ≤ (k-2*height)-(0))
 (extra67:0 ≤ (0)-(g-3*height)∨0 ≤ (g-3*height)-(16))
 (extra68:0 ≤ (10)-(k-2*height)∨0 ≤ (k-2*height)-(11))
 (extra69:0 ≤ (16)-(g-3*height)∨0 ≤ (g-3*height)-(32))
 (extra70:0 ≤ (4)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(8))
 (extra71:0 ≤ (-1)-(r-k)∨0 ≤ (r-k)-(0))
 (extra72:0 ≤ (4)-(3*u-3*remU-4*g)∨0 ≤ (3*u-3*remU-4*g)-(6))
 (extra73:0 ≤ (-2)-(r-k)∨0 ≤ (r-k)-(-1))
 (extra74:0 ≤ (8)-(3*(e+u-remT)-4*g)∨0 ≤ (3*(e+u-remT)-4*g)-(12))
 (extra75:0 ≤ (0)-(2*k-w)∨0 ≤ (2*k-w)-(1))
 (extra76:0 ≤ (20)-(e+u-z-remT)∨0 ≤ (e+u-z-remT)-(24))
 (extra77:0 ≤ (2)-(3*u-3*remU-4*g)∨0 ≤ (3*u-3*remU-4*g)-(4))
 (extra78:0 ≤ (0)-(3*k-2*g)∨0 ≤ (3*k-2*g)-(1))
 (extra79:0 ≤ (2)-(a-remA)∨0 ≤ (a-remA)-(4))
 (extra80:0 ≤ (0)-(remA)∨0 ≤ (remA)-(1))
 (extra81:0 ≤ (0)-(v)∨0 ≤ (v)-(1))
 (extra82:0 ≤ (2)-(3*(r-e)-2*g)∨0 ≤ (3*(r-e)-2*g)-(4))
 (extra83:0 ≤ (1)-(D+u-g)∨0 ≤ (D+u-g)-(2))
 (extra84:0 ≤ (16)-(e+u-z-remT)∨0 ≤ (e+u-z-remT)-(20))
 (extra85:0 ≤ (-1)-(3*k-2*g)∨0 ≤ (3*k-2*g)-(0))
 (extra86:0 ≤ (0)-(3*w-4*g)∨0 ≤ (3*w-4*g)-(1))
 (extra87:0 ≤ (-3)-(k-g)∨0 ≤ (k-g)-(-2)):False:=by
 exact IntSum73.sumFalse
  (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf i) (.leaf b)) (.branch 3 (.leaf v) (.leaf k))) (.branch 6 (.branch 5 (.leaf r) (.leaf e)) (.branch 7 (.leaf w) (.branch 8 (.leaf g) (.leaf a))))) (.branch 13 (.branch 11 (.branch 10 (.leaf z) (.leaf u)) (.branch 12 (.leaf n) (.leaf D))) (.branch 15 (.branch 14 (.leaf remU) (.leaf remA)) (.branch 16 (.leaf remT) (.branch 17 (.leaf height) (.leaf c))))))
  _IS726_3._t
  _IS726_3._p
  ⟨⟨⟨⟨⟨⟨q0,q1⟩,⟨q2,⟨q3,q4⟩⟩⟩,⟨⟨q5,q6⟩,⟨q9,⟨q10,q11⟩⟩⟩⟩,⟨⟨⟨q12,q13⟩,⟨q14,⟨q15,q19⟩⟩⟩,⟨⟨q20,q21⟩,⟨q22,⟨q23,q24⟩⟩⟩⟩⟩,⟨⟨⟨⟨q25,q26⟩,⟨q27,⟨q28,q29⟩⟩⟩,⟨⟨q30,q31⟩,⟨q33,⟨q35,q36⟩⟩⟩⟩,⟨⟨⟨q37,q38⟩,⟨q39,⟨extra40,extra41⟩⟩⟩,⟨⟨extra42,extra43⟩,⟨extra44,⟨extra45,extra46⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨extra47,extra48⟩,⟨extra49,⟨extra50,extra51⟩⟩⟩,⟨⟨extra52,extra53⟩,⟨extra54,⟨extra55,extra56⟩⟩⟩⟩,⟨⟨⟨extra57,extra58⟩,⟨extra59,⟨extra60,extra61⟩⟩⟩,⟨⟨extra62,extra63⟩,⟨extra64,⟨extra65,extra66⟩⟩⟩⟩⟩,⟨⟨⟨⟨extra67,extra68⟩,⟨extra69,⟨extra70,extra71⟩⟩⟩,⟨⟨extra72,extra73⟩,⟨extra74,⟨extra75,extra76⟩⟩⟩⟩,⟨⟨⟨extra77,extra78⟩,⟨extra79,⟨extra80,extra81⟩⟩⟩,⟨⟨extra82,⟨extra83,extra84⟩⟩,⟨extra85,⟨extra86,extra87⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

theorem ZhPaySb73 {j:ℕ} {i b v k r e w g a z u n D:ℤ} {height c:ℤ}
 (ft:Frame j 0 i b v k r e w g a z u n D)
 (hj:4≤j) (mid:Middle69 i v k r e w g a)
 (tw:(e+u)%4≤1)
 (hb:16≤height) (hd:16∣height) (lower:g≤0∨height≤g) (upper:g≤height∨2*height≤g)
 (gt3:g≤2*height ∨ 3*height≤g) (cd:g≤height ∨ 3*height≤g ∨ g≤c) (cn:0≤c) (cg:g-height≤c)
 (cap:height=16) :
 0≤18302038941*i-9437893904*b-15299719616*v+4718946952*k+8136035797*r-3417088845*e-3172846107*w-4718946952*g+241933251*a-241933251*(a%2)+4718946952*D+569129893*c:=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 have gd:16∣g:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ hj) gd
 have zd:16∣z:=dvd_trans (show (2:ℤ)^4∣2^j from pow_dvd_pow _ (by omega)) zd
 obtain ⟨ms,mt,mz,ma⟩:=mid
 norm_num at ord cs
 by_contra! bd73
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·refine treeZhPaySb730 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - ki; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ms; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - g0; omega
  ·clear * - wi; omega
  ·clear * - z3 vn iv ii; omega
  ·clear * - zl; omega
  ·clear * - cn; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
 ·refine treeZhPaySb731 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - iv; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ge gd; omega
  ·clear * - far; omega
  ·clear * - far; omega
  ·clear * - cn; omega
  ·clear * - bd73; omega
 ·refine treeZhPaySb732 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - rn; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ord; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near; omega
  ·clear * - near iv ii; omega
  ·clear * - cn; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
 ·refine treeZhPaySb733 (i:=i) (b:=b) (v:=v) (k:=k) (r:=r) (e:=e) (w:=w) (g:=g) (a:=a) (z:=z) (u:=u) (n:=n) (D:=D) (remU:=(u%2)) (remA:=(a%2)) (remT:=((e+u)%4)) (height:=height) (c:=c) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  ·clear * - ii; omega
  ·clear * - bi; omega
  ·clear * - bn; omega
  ·clear * - vn; omega
  ·clear * - iv; omega
  ·clear * - en; omega
  ·clear * - eu; omega
  ·clear * - so; omega
  ·clear * - an; omega
  ·clear * - zn; omega
  ·clear * - ord; omega
  ·clear * - lo; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - ; omega
  ·clear * - tw; omega
  ·clear * - tw; omega
  ·clear * - ge gd; omega
  ·clear * - zz; omega
  ·clear * - ve iv ii; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high; omega
  ·clear * - high iv ii; omega
  ·clear * - high iv ii; omega
  ·clear * - hb; omega
  ·clear * - upper; omega
  ·clear * - cd; omega
  ·clear * - cn; omega
  ·clear * - cg; omega
  ·clear * - cap; omega
  ·clear * - bd73; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega
  ·clear * - er gd zd hd; omega

end ProximityPrize.SubmissionBinaryLower.T60
end ProofsZhPaySb73
