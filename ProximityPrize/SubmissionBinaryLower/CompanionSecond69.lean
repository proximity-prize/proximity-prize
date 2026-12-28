import ProximityPrize.SubmissionBinaryLower.TableDigits75
import ProximityPrize.SubmissionBinaryLower.Props85
import ProximityPrize.SubmissionBinaryLower.CpNative60
import ProximityPrize.SubmissionBinaryLower.NativeCompanionSite6432
import ProximityPrize.SubmissionBinaryLower.IntSum67
import ProximityPrize.SubmissionBinaryLower.CompanionNrRoot67
import ProximityPrize.SubmissionBinaryLower.CpBoost62
import ProximityPrize.SubmissionBinaryLower.IntSum69
import ProximityPrize.SubmissionBinaryLower.CompanionHaX67
set_option Elab.async false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower (n75)
open ProximityPrize.SubmissionBinaryLower.ue5
section ProofsCompanionSecond69
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open Polynomial ubl ubY ucB ucP
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
open ucs
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
local notation "K" => BinaryIRSProfile.Field
local notation "I" => BinaryIRSProfile.Index
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "G" => FractionRing L[X]
local notation "jK" => (algebraMap K L)
local notation "ext" => (extend jK)
local notation "∂" => xmE
local notation "deg" => xdc
attribute [local irreducible] Ndom
private theorem a7 (p:K[X]) (pn:p≠0):planeMap p≠0:=
 fun z=> pn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using z))
private theorem a8 {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):
 IsCoprime (A.secondG B) B.den:=by
 obtain ⟨u,v,h⟩:=B.coprime
 let inv:=C A.gamma⁻¹
 have unit:inv*C A.gamma=1:=by
  unfold inv
  rw[←C_mul,inv_mul_cancel₀ A.gamma_ne,map_one]
 refine ⟨u*inv,v-u*inv*A.nu,?_⟩
 unfold NativeAlphaData.secondG k3u
 calc
  _=u*(inv*C A.gamma)*B.num+v*B.den:=by ring
  _=_:=by rw[unit,mul_one,h]
private theorem ab (x:L) (p q:K[X]) (pn:p≠0) (qn:q≠0)
  (h:IsCoprime p q):ord x (ext (planeMap p))=0\/ord x (ext (planeMap q))=0:=by
 rw[ucj,ucj]
 by_contra! bad
 have pm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr pn
 have qm:=(Polynomial.map_ne_zero_iff (jK).injective).mpr qn
 have pr:(p.map jK).eval x=0:=(rootMultiplicity_pos pm).mp (by omega)
 have qr:(q.map jK).eval x=0:=(rootMultiplicity_pos qm).mp (by omega)
 obtain ⟨u,v,e⟩:=h
 have eq:=congrArg (fun z:K[X] => (z.map jK).eval x) e
 simp only[Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,eval_add,
  eval_mul,eval_one,pr,qr,mul_zero,add_zero] at eq
 exact zero_ne_one eq
theorem z3v {D:ubN} {s:ubh D}
 {p q:K[X]} {R T:E} (A:NativeAlphaData s p q R T)
 (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
 (bn:D.gj 1≠0) (width:D.W_F+1-5*wY+2*(D.n0+D.n1)<525067):
 ∃ (flat:Bool) (cost:G),cost≠0/\
   deg cost<=(max B.num.natDegree B.den.natDegree:ℤ)+B.den.natDegree/\
   ∀ x:L,let g:=ord x (ext (planeMap (A.secondG B)))
         let z:=ord x (ext (planeMap B.den))
         (g=0\/z=0)/\(if flat then (g-z)%2=0/\g%2=0
          else g-(g-z)%2<=ord x cost/\g-g%2<=ord x cost):=by
 let U:ℤ:=max B.num.natDegree B.den.natDegree
 let xx:=ext (planeMap (A.secondG B))
 let yy:=ext (planeMap B.den)
 let ν:=ext (planeMap A.nu)
 have gn:=(A.uln B bn width).1
 have xn:xx≠0:=(_root_.map_ne_zero ext).mpr (a7 _ gn)
 have yn:yy≠0:=(_root_.map_ne_zero ext).mpr (a7 _ B.den_ne)
 have rel:xx+ν*yy=ext (planeMap (C A.gamma*B.num)):=by
  unfold xx yy ν NativeAlphaData.secondG k3u
  simp only[map_add,map_mul]
  rw[add_comm (_+_),←add_assoc,CharTwo.add_self_eq_zero,zero_add]
 have red (x:L):ord x xx=0\/ord x yy=0:=ab x _ _ gn B.den_ne (a8 A B)
 by_cases h:∂ (xx*yy)=0
 ·refine ⟨true,1,one_ne_zero,by simp[xdc];omega,?_⟩
  intro x
  have k:=flat_order (mul_ne_zero xn yn) h x
  rw[ord_mul x xn yn] at k
  have r:=red x
  exact ⟨r,by simp only[ite_true];unfold xx yy at r k;clear*-r k;omega⟩
 have yd:deg yy=B.den.natDegree:=by
  unfold yy;rw[uec jK _ (a7 _ B.den_ne),spatialDegree_algebraMap]
 have ud:4*deg yy<=4*U:=by unfold U;omega
 have xd:xx+ν*yy=0\/4*deg (xx+ν*yy)<=4*U:=by
  rw[rel]
  by_cases z:planeMap (C A.gamma*B.num)=0
  ·left;rw[z,map_zero]
  right
  rw[uec jK _ z,spatialDegree_algebraMap]
  have v:natDegree (C A.gamma*B.num)<=(C A.gamma).natDegree+B.num.natDegree:=natDegree_mul_le
  rw[natDegree_C] at v
  unfold U;omega
 have q:=YJP xx yy ν (4*U) yn (ext_deriv (nu_low A)) ud xd h
 refine ⟨false,_,h,by unfold U at q;omega,?_⟩
 intro x
 have a:=ugV x (mul_ne_zero xn yn) h
 rw[ord_mul x xn yn] at a
 have z:0<=ord x yy:=by unfold yy;rw[ucj];omega
 have r:=red x
 refine ⟨r,?_⟩
 simp only[Bool.false_eq_true,ite_false]
 unfold xx yy at r a z ⊢
 clear*-r a z
 omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionSecond69
section ProofsCompanionPb69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.IntSum67
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem ai {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz rA:ℤ}
 (a6:0<=i)
 (I:0<= -i+e)
 (w:0<=H)
 (P:0<=a)
 (h4:0<=a-z)
 (h8:0<=1-z)
 (b0:0<=m)
 (b3:x6B o g m)
 (x:0<=k+2*i-m)
 (V:0<= -2*d+o)
 (c7:0<=1+2*d-o)
 (h:x9r a d o i)
 (Q:0<=g)
 (c4:0<=s)
 (M:0<= -l+2*s-o)
 (h6:0<= -d+o-z+i)
 (b7:x7U R e π₀)
 (al:bZN a i m π₀ e)
 (b9:bZm l i m)
 (N:bZq k a R H xr)
 (f1:bZj k a R H xr)
 (B:bZl l a o R g yr)
 (d6:bZ9 xr yr)
 (p:x7Q xr yr)
 (j:0<=1-R-T+v)
 (e4:xfl k s a d o z i b)
 (L:0<=1-rA)
 (a9:x_t R T v rA)
 (D:x8v d)
 (a2:J6Q a o R rA)
 (a0:bZH H)
 (ucp:J4t e o d g)
 (ao:0<=1-i)
 (ubn:0<=1-b)
 (ueY:xbs k i m)
 (ucO:bZS R)
 (plusbs:0<=i-b)
 (am:bZO b a k R)
 (uds:J4h k)
 (ak:0<=a+2*R+i-1\/0<=k+a+3*i-2*T+2*v+2*o-4*d):
 0<=4*k+1*s+1*a-5*d+9*o-1*z+17*i-1*b+9*H-9*T+9*v:=by
 by_contra! bad62
 exact IntSum67.sumFalse
  (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.branch 4 (.leaf a) (.leaf d)))) (.branch 8 (.branch 6 (.leaf o) (.branch 7 (.leaf z) (.leaf i))) (.branch 9 (.leaf b) (.branch 10 (.leaf yy) (.leaf R))))) (.branch 17 (.branch 14 (.branch 12 (.leaf H) (.branch 13 (.leaf T) (.leaf v))) (.branch 15 (.leaf g) (.branch 16 (.leaf e) (.leaf m)))) (.branch 20 (.branch 18 (.leaf π₀) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 21 (.leaf uu) (.branch 22 (.leaf zz) (.leaf rA))))))
  (.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.branch 4 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.branch 9 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7))))) (.branch 13 (.leaf (.le (.num 0) (.var 14))) (.branch 14 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5))))))) (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.sub (.add (.neg (.var 4)) (.var 5)) (.var 6)) (.var 7)))) (.leaf (.le (.num 0) (.add (.sub (.add (.num 1) (.mulL 4 (.var 10))) (.var 15)) (.var 17))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19)))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 18))) (.le (.num 0) (.neg (.var 19))))) (.leaf (.le (.num 0) (.add (.sub (.sub (.num 1) (.var 10)) (.var 12)) (.var 13))))))) (.branch 27 (.branch 26 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))) (.branch 28 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 10)) (.var 12)) (.var 13)) (.var 22)))) (.branch 29 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.neg (.num 2)) (.var 3)) (.var 5)) (.var 10)) (.var 22))) (.le (.num 0) (.sub (.add (.sub (.var 3) (.var 5)) (.var 10)) (.var 22))))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.var 14) (.num 1))))))) (.branch 33 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.branch 34 (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.num 2))) (.le (.num 0) (.neg (.var 16)))))))) (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 10)) (.neg (.num 1)))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.branch 37 (.leaf (.le (.num 0) (.sub (.var 7) (.var 8)))) (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.add (.var 0) (.num 1))) (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.num 3))) (.le (.num 0) (.var 10))))))))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.sub (.var 0) (.num 2))))) (.branch 40 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.num 1))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.add (.var 0) (.var 3)) (.mulL 3 (.var 7))) (.mulL 2 (.var 12))) (.mulL 2 (.var 13))) (.mulL 2 (.var 5))) (.mulL 4 (.var 4)))))) (.leaf (.lt (.add (.sub (.add (.sub (.add (.sub (.add (.sub (.add (.add (.mulL 4 (.var 0)) (.mulL 1 (.var 2))) (.mulL 1 (.var 3))) (.mulL 5 (.var 4))) (.mulL 9 (.var 5))) (.mulL 1 (.var 6))) (.mulL 17 (.var 7))) (.mulL 1 (.var 8))) (.mulL 9 (.var 11))) (.mulL 9 (.var 12))) (.mulL 9 (.var 13))) (.num 0)))))))))
  (.step 22 (.step 30 (.step 31 (.step 28 (.sum 14 6 0x80e0c023019c14305883e) (.step 23 (.step 38 (.step 29 (.sum 23 17 (n75 [":C_kXwlJ>3zr?yd17XBr","VtW0S?^Q,\\`P[VWF2vKq","^s;25tF`a@Xp5'`UQ6\\G"])) (.sum 17 18 (n75 ["9+<$9na=F9y7DS5K","D.;H?Z;}9BK@dEqP","(n5W]yEQI7r@$@g"]))) (.sum 18 15 0x142a050703c26090617400091403414080b07416090792430240b824482e1320404)) (.step 29 (.sum 23 16 (n75 ["&nvD=n}dUgraTs&k]ay","]y&l`v=z?M&FKY]@UV+","z@2cQ<k9??U^(ETsEBn"])) (.step 38 (.sum 17 18 (n75 ["9+<$9na=F9y7DS5K","D.;H?Z;}9BK@dEqP","(n5W]yEQI7r@$@g"])) (.sum 16 15 0xc2a0c1c1418703a84007436145054147416141e2430102e1448404c9404))))) (.step 31 (.step 29 (.step 23 (.sum 23 17 (n75 [":C_kXwlJ>3zr?yd17XBr","VtW0S?^Q,\\`P[VWF2vKq","^s;25tF`a@Xp5'`UQ6\\G"])) (.sum 23 16 (n75 ["&nvD=n}dUgraTs&k]ay","]y&l`v=z?M&FKY]@UV+","z@2cQ<k9??U^(ETsEBn"]))) (.sum 21 16 (n75 ["%VoM;jn(~$@+`,gedp","F^to}E%Aop{@/c<kK8","gzR;TRj2=C`3'B^G"]))) (.step 29 (.step 23 (.sum 23 17 (n75 [":C_kXwlJ>3zr?yd17XBr","VtW0S?^Q,\\`P[VWF2vKq","^s;25tF`a@Xp5'`UQ6\\G"])) (.sum 23 16 (n75 ["&nvD=n}dUgraTs&k]ay","]y&l`v=z?M&FKY]@UV+","z@2cQ<k9??U^(ETsEBn"]))) (.step 34 (.sum 16 14 0xc2a0c1c903a943614506414102c0c288416141e103e384414487404) (.sum 17 16 (n75 [",DnOe7Yt[n)22S","_}nWJ498PE1A3K","C,5Hzpl/|ziwFF"])))))) (.step 35 (.step 23 (.sum 18 17 (n75 ["$4wZ%}5d=;h}#7)v","=ant;~#}L>]5ejQl","F{I60s=L|~U1lZn"])) (.step 28 (.sum 23 16 (n75 ["$^qsIv5]Qhm<WvYmA^5","w;M{4k&IPzo~\\<C76U9","d8I*M`hKbv:Vn.tF>]Z"])) (.sum 20 15 (n75 ["=+kA*0CZ0ALoVut8","a>IV?R|w/wqrf,GE","oWmE5+Zanpb0<d"])))) (.sum 19 12 0x2780c1104a1c1e00c000f8a0bf0681219124160b83d0f0c21c2303c48))) (.step 29 (.step 23 (.step 39 (.step 17 (.sum 17 17 (n75 ["1N/}0k8h~K?LSDY","+\\L;Y:HMab;iF@)","r{[AMEtH#Mmj9L"])) (.sum 19 17 (n75 ["?k<shyCsA+qx.3X0O","Y,b;3_NP_r6|dZHeh","C`c%h;,x@)2oq+A"]))) (.step 35 (.step 17 (.step 37 (.sum 12 2 0xc4284a) (.step 37 (.sum 18 17 (n75 ["*IC;awV}/GMkQr^P","V`L\\;wzb{J&)r@34","(D9*if`42,Xbmde"])) (.step 37 (.sum 20 17 (n75 [">X+}IERo85ZrKO`J|~","M$&JF\\,BlGeeD%izvG","Z^|q%qxZF^hlB@Ga"])) (.step 37 (.sum 14 8 0x3098c0c40b9440811904a9010c10) (.step 37 (.sum 21 17 (n75 ["'ZN%jsJn_:[;%[4h^l(","IP@J(#G:5A=Q2J|[^5w","\\7g83~9y6LEXQnDlG"])) (.step 37 (.sum 13 4 0x6065101094c10) (.sum 12 2 0x84684a))))))) (.sum 21 17 (n75 ["'&OsJ}~BI^F.8t,JL$P","AB)hP@_^LRmhobfu4,/","l`YT:mF};O0D</|6l"]))) (.sum 16 14 0x6c340c261406683a2c001450141a6c141408102e48461448484eb404))) (.sum 23 16 (n75 ["&nvD=n}dUgraTs&k]ay","]y&l`v=z?M&FKY]@UV+","z@2cQ<k9??U^(ETsEBn"]))) (.step 37 (.sum 12 2 0xc4284a) (.step 37 (.step 38 (.step 17 (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 16 12 0xa0380c02142608220c207c142c16202e5c40604644041410) (.sum 21 16 (n75 ["$Zn@R$bnAc%c5PKNG;","P(w(%:cb{W1ntecT^<","rj6oT/sLwM9q0s5}"]))) (.sum 18 15 (n75 [")S/xm,wY&o|Ur@",",20ihH2aH1J$A(",":5jMX%4{AdcyhP"]))))) (.step 35 (.step 34 (.sum 18 16 (n75 ["([<clej)5za`KQ0","|gp2lAG):|IjexJ","bpjDdBVQ6d@\\4>"])) (.step 30 (.sum 17 17 (n75 ["'BqN@kWSwYjK'=L","FIx'.VAB^6Ko]oE","L{7jNP}zFCwAXj3"])) (.sum 16 16 0x50382c022822d83c483a4c36140c2c201c501c1a5c161c1e943010461c486410))) (.sum 18 14 0x740e2d03ab50d8545065068f02c050c87c2871058441e7811834480a130f404))) (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 17 12 0x801c05008484c0822061031050882c402e4a202811908082410) (.sum 21 16 (n75 ["$Zn@R$bnAc%c5PKNG;","P(w(%:cb{W1ntecT^<","rj6oT/sLwM9q0s5}"]))) (.sum 18 15 (n75 [")S/xm,wY&o|Ur@",",20ihH2aH1J$A(",":5jMX%4{AdcyhP"]))))) (.step 35 (.step 34 (.sum 18 16 (n75 ["([<]D8=RIwW0pF0","*LtS_6kjwh}y,cB","R7l7~mqo'b2c13"])) (.sum 14 6 0x500882230814408112046)) (.sum 18 14 0x740e2d03ab50d8545065068f02c050c87c2871058441e7811834480a130f404)))) (.step 17 (.sum 17 16 0x6010208a0074ec00821b0308048a0241a4e0a3b0584814243012241c13248081410) (.sum 18 16 (n75 ["([<]D8=RD'WxZBL",":^*(=ZCJ)}:NeAs","*Vp]4Zz&8ye;\\k"])))) (.step 37 (.step 17 (.step 28 (.sum 14 5 0x20387050c16310084a) (.step 35 (.step 34 (.sum 17 16 0x6010208a00740c00821b0308048a0241a4e0a3b0584814243038220912248081410) (.step 30 (.sum 16 17 (n75 ["<{TkE+DYoJuXtr","u#EzyrP[lwV~_)","'apTq[5fme5L0K"])) (.sum 16 16 0x50382c022822d83c483a4c36140c2c201c501c1a5c161c1e943010461c486410))) (.sum 19 14 0x401c354001581819140320d1b02c1b85041058320f36430d808c1912188250ac10))) (.step 34 (.sum 18 16 (n75 ["([<]D8=Q~=#^{ru","TehK5BY?>Ul~ILn","<V?4JoE.t.n4Z\\"])) (.sum 19 16 (n75 [".X[Mr~P&8.VM{_UY","_?`JsR>Q;VtBYDKB","m<CT`1=+qZo:,3="])))) (.step 37 (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 30 (.step 35 (.step 23 (.sum 14 8 0x3098c0c40b9440811904a9010c10) (.sum 21 16 (n75 ["&5p:0Xu^Dq,UpmLp:m","c/6P=;x~GZKKB4?v.e","yD8cv8L@$kfX_d<#"]))) (.sum 17 14 0x210707c061c1e120e8986c0c50060d3d05080582428420b03021008c0c48)) (.sum 21 13 (n75 ["KSY<Qf_@pijKA1","F*p}WT3X}})a2q","VRw(>3mRD8<H^Q"]))))) (.sum 19 13 0x54038e1075c30d91a060cc5041834050ca360b0bc1e158908212b860223410)) (.step 37 (.step 17 (.step 38 (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 15 9 0x4038184cd050a0b102e288081184252404) (.sum 21 16 (n75 ["$Zn@R$bnAc%c5PKNG;","P(w(%:cb{W1ntecT^<","rj6oT/sLwM9q0s5}"]))) (.sum 19 14 0x2101c1740624074490d812280241a78828240b0261420416048104811812240384a)))) (.step 34 (.sum 17 16 0x6010208a00740c00821b0308048a0241a4e0a3b0584814243038220912248081410) (.step 35 (.step 30 (.sum 17 17 (n75 ["'BqN@kWSwYjK'=L","FIx'.VAB^6Ko]oE","L{7jNq@~m)UM~Y)"])) (.sum 16 16 0x50382c022822d83c483a4c36140c2c201c501c1a5c161c1e943010461c486410)) (.sum 18 14 0x740e2d03ab50d8545065068f02c050c87c2871058441e7811834480a130f404)))) (.sum 17 16 0x6010208a0074ec00821b0308048a0241a4e0a3b0584814243012241c13248081410)) (.step 28 (.step 31 (.sum 14 6 0x80e0c023019c14305883e) (.step 31 (.sum 14 5 0x20383018c1660f8c40) (.step 35 (.step 23 (.sum 15 9 0x4038184cd050a0b102e288081184252404) (.sum 21 16 (n75 ["$Zn@R$bnAc%c5PKNG;","P(w(%:cb{W1ntecT^<","rj6oT/sLwM9q0s5}"]))) (.sum 19 14 0x2101c1740624074490d812280241a78828240b0261420416048104811812240384a)))) (.step 35 (.step 34 (.sum 18 16 (n75 ["([<]D8=Q~=#^{ru","TehK5BY?>Ul~ILn","<V?4JoE.t.n4Z\\"])) (.sum 14 6 0x500882230814408112046)) (.sum 21 14 (n75 ["$?r9[GPP/~*h&Rv(","GbgL\\b#k1BdWW|X]","@1=?_GPeEPrujf"]))))) (.step 37 (.sum 13 4 0x6065101094c10) (.step 28 (.sum 18 15 (n75 ["(G#k/?bcLjz($d","]/3ajU?<*gju^+","RI_d3(7\\[R~TL,"])) (.sum 21 14 (n75 ["$?r9[GPP/~*h&Rv(","GbgL\\b#k1BdWW|X]","@1=?TXyBgC2W^G"])))))))))))
  ⟨⟨⟨⟨⟨a6,I⟩,⟨w,⟨P,h4⟩⟩⟩,⟨⟨h8,b0⟩,⟨b3,⟨x,V⟩⟩⟩⟩,⟨⟨⟨c7,h⟩,⟨Q,⟨c4,M⟩⟩⟩,⟨⟨h6,b7⟩,⟨al,⟨b9,N⟩⟩⟩⟩⟩,⟨⟨⟨⟨f1,B⟩,⟨d6,⟨p,j⟩⟩⟩,⟨⟨e4,L⟩,⟨a9,⟨D,a2⟩⟩⟩⟩,⟨⟨⟨a0,ucp⟩,⟨ao,⟨ubn,ueY⟩⟩⟩,⟨⟨ucO,⟨plusbs,am⟩⟩,⟨uds,⟨ak,bad62⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem z3u (r:Cell .pb o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .pb k l s a d o i b yy P R H T v):
 0<=4*k+1*s+1*a-5*d+9*o-1*(a%2)+17*i-1*b+9*H-9*T+9*v:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have ak:=r.data.second_source
 have r17:=r.data.denominator
 have r18:=r.data.second_factor
 have r19:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have am:=r.par
 have r31:=r.s0
 have al:=r.ke
 have r33:=r.boost
 have aq:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have ao:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,ap,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pb,pc⟩:=old₁ true
 obtain ⟨pa,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 have na:=he
 subst zd
 refine ai (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((R+T)%2)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aq;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-ak r18;omega
 ·clear*-ak r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-r31;omega
 ·clear*-ap;omega
 ·clear*-r0 r13 ak r18 r44 r5 r6 r7;omega
 ·clear*-ao;omega
 ·clear*-r18 r23 r44 r6 r7 r9;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-tx;omega
 ·clear*-tz;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-;omega
 ·clear*-ex ey je op we;omega
 ·clear*-;omega
 ·clear*-eu na;omega
 ·clear*-;omega
 ·clear*-r29 r44 r18 r0;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r11;omega
 ·clear*-al am r18 na;omega
 ·clear*-r3;omega
 ·clear*-r40;omega
 ·clear*-al;omega
 ·exact Or.inr (k_2 r pr)
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionPb69
section ProofsCompanionHaX69
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
open ucs
open ProximityPrize.SubmissionBinaryLower.uAYu
set_option maxRecDepth 19000
set_option maxHeartbeats 140000000 in
private theorem aj {k l s a d o z i b yy R H T v w g e m π₀ xr yr uu zz rA rB rD rE rF fee:ℤ}
 (d3:0<=i)
 (j:0<=b)
 (x:0<= -i+e)
 (b1:0<=1-e)
 (B:0<=H)
 (N:0<=1-i-H)
 (d8:0<= -H+e)
 (b5:0<=a)
 (I:0<=a-z)
 (d0:0<=z)
 (b0:0<=1-z)
 (e4:0<=m)
 (d5:x6B o g m)
 (C:0<=k+2*i-m)
 (g5:0<= -2*d+o)
 (p:0<=1+2*d-o)
 (a2:x9r a d o i)
 (E:0<=g)
 (t:0<=yy)
 (b2:x7Q g yy)
 (q:0<= -l+2*s-o)
 (c5:J6F s l o)
 (L:0<=k+3*i+T)
 (e5:bZm l i m)
 (W:bZ7 a d o R g i e m)
 (c0:bZq k a R H xr)
 (M:bZj k a R H xr)
 (h:bZh l a o R g yr)
 (F:0<=a-o-yy+R-g+zz)
 (c4:x7y a o yy R g zz)
 (d4:x8R xr yr)
 (h5:J6C l o yy R T g)
 (J:0<=2+yy+v-g)
 (g7:xfl k s a d o z i b)
 (g0:J4z k l s a d o z i b yy H v)
 (g3:J8k k l s a d o z i b yy v)
 (G:J4H k l s a d z i b yy v)
 (a6:J4F k s a d z i b yy v)
 (s2:0<=rA)
 (S:0<=2-rA)
 (V:0<=yy+v-g+rA)
 (j3:0<=rE)
 (a3:0<=2-rE)
 (c3:xc1 rA)
 (e3:J6q k z)
 (n:J74 yy g rA)
 (P:bZH i)
 (B8:J8x yy g xr rA rE)
 (j5:J5f yy g rA)
 (C8:J9B k z)
 (r7:Jd8 k z)
 (k1:xc1 rE)
 (u8:J7m R T zz)
 (w6:J96 yy g xr rA rE)
 (n9:J9a yy g rA)
 (l0:J6S yy g xr rA rE)
 (q1:J9V yy g rA)
 (r6:Jb2 yy g xr rA rE)
 (z9:0<=52-k+2*a\/0<= -56+k-2*a)
 (z5:0<= -8+R-T-xr+rE\/0<=4-R+T+xr-rE)
 (ubc:bZC a e i m k z)
 (ao:0<=1+o)
 (ubW:xvs o d)
 (ap:0<=1-i)
 (ubn:0<=1-b)
 (al:bZo b m k i)
 (av:0<=(0)-(d-1*g)\/0<=(d-1*g)-(1))
 (ubp:JdK d R T)
 (aq:0<=(0)-(4*d-1*R+T)\/0<=(4*d-1*R+T)-(4))
 (ufy:0<=(-4)-(xr-1*zz)\/0<=(xr-1*zz)-(-2))
 (am:0<=v-g+yy+zz-xr+rE)
 (uce:xev a z)
 (ak:bZM o g m i a R)
 (udJ:0<=2*k-3*s+2*a+6*d-2*o-2*z+13*i-4*b+2*yy+3*H+v):
 0<=15*k-4*l-15*s+5*a+11*d-1*o+56*i-7*b+16*yy+6*H+1*T+8*v:=by
 by_contra! bad62
 exact uAYu.sumFalse
  (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf k) (.branch 2 (.leaf l) (.leaf s))) (.branch 5 (.branch 4 (.leaf a) (.leaf d)) (.branch 6 (.leaf o) (.leaf z)))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf b) (.leaf yy))) (.branch 12 (.branch 11 (.leaf R) (.leaf H)) (.branch 13 (.leaf T) (.leaf v))))) (.branch 21 (.branch 17 (.branch 15 (.leaf w) (.branch 16 (.leaf g) (.leaf e))) (.branch 19 (.branch 18 (.leaf m) (.leaf π₀)) (.branch 20 (.leaf xr) (.leaf yr)))) (.branch 25 (.branch 23 (.branch 22 (.leaf uu) (.leaf zz)) (.branch 24 (.leaf rA) (.leaf rB))) (.branch 27 (.branch 26 (.leaf rD) (.leaf rE)) (.branch 28 (.leaf rF) (.leaf fee))))))
  (.branch 37 (.branch 18 (.branch 9 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 8)))) (.branch 3 (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 16)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 16)))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))) (.branch 7 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 16)))) (.branch 8 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))))))) (.branch 13 (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 6))))) (.branch 12 (.leaf (.le (.num 0) (.var 17))) (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.var 17)))))) (.branch 15 (.branch 14 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)))) (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5))))) (.branch 16 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.sub (.neg (.var 3)) (.mulL 2 (.var 4))) (.mulL 3 (.var 5))) (.var 7)))) (.leaf (.le (.num 0) (.var 15)))))))) (.branch 27 (.branch 22 (.branch 20 (.branch 19 (.leaf (.le (.num 0) (.var 9))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.le (.num 0) (.neg (.var 9)))))) (.branch 21 (.leaf (.le (.num 0) (.sub (.add (.neg (.var 1)) (.mulL 2 (.var 2))) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.sub (.var 1) (.mulL 2 (.var 2))) (.var 5))))))) (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 17)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 15))) (.le (.num 0) (.sub (.sub (.add (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 8 (.var 15))) (.mulL 2 (.var 16))) (.var 17))))) (.branch 26 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 19))))))))) (.branch 32 (.branch 29 (.branch 28 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.mulL 2 (.var 20))))) (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 22))))) (.branch 30 (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 15)) (.var 22)))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.var 20))) (.le (.num 0) (.var 20)))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 9))) (.mulL 2 (.var 10)))) (.le (.num 0) (.sub (.sub (.sub (.neg (.var 1)) (.var 5)) (.mulL 2 (.var 12))) (.mulL 2 (.var 15))))))))) (.branch 34 (.branch 33 (.leaf (.le (.num 0) (.sub (.add (.add (.num 2) (.var 9)) (.var 13)) (.var 15)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mulL 15 (.var 0)) (.mulL 20 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 50 (.var 7))) (.mulL 2 (.var 8)))))) (.branch 35 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 2 (.var 1))) (.mulL 10 (.var 2))) (.mulL 3 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.var 6)) (.mulL 34 (.var 7))) (.mulL 2 (.var 8))) (.mulL 4 (.var 9))) (.var 11)) (.mulL 2 (.var 13))))) (.branch 36 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mulL 10 (.var 0)) (.mulL 7 (.var 1))) (.var 2)) (.mulL 4 (.var 3))) (.mulL 9 (.var 4))) (.mulL 7 (.var 5))) (.mulL 2 (.var 6))) (.mulL 39 (.var 7))) (.mulL 6 (.var 8))) (.mulL 10 (.var 9))) (.mulL 5 (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 3 (.var 0)) (.var 1)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 2 (.var 4))) (.mulL 3 (.var 6))) (.mulL 13 (.var 7))) (.var 8)) (.mulL 6 (.var 9))) (.mulL 3 (.var 13))))))))))) (.branch 56 (.branch 46 (.branch 41 (.branch 39 (.branch 38 (.leaf (.le (.num 0) (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mulL 13 (.var 0)) (.mulL 20 (.var 2))) (.mulL 6 (.var 3))) (.mulL 12 (.var 4))) (.mulL 4 (.var 6))) (.mulL 52 (.var 7))) (.mulL 8 (.var 8))) (.mulL 16 (.var 9))) (.mulL 8 (.var 13))))) (.leaf (.le (.num 0) (.var 23)))) (.branch 40 (.leaf (.le (.num 0) (.sub (.num 2) (.var 23)))) (.leaf (.le (.num 0) (.add (.sub (.add (.var 9) (.var 13)) (.var 15)) (.var 23)))))) (.branch 43 (.branch 42 (.leaf (.le (.num 0) (.var 26))) (.leaf (.le (.num 0) (.sub (.num 2) (.var 26))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.add (.neg (.num 2)) (.var 23))))) (.branch 45 (.leaf (.alt (.le (.num 0) (.sub (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.var 0) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.neg (.num 4)) (.var 9)) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.neg (.var 9)) (.var 15)) (.var 23))))))))) (.branch 51 (.branch 48 (.branch 47 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.mulL 4 (.var 9)) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26)))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.add (.sub (.var 9) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 4)) (.var 9)) (.var 15)) (.var 23))))) (.branch 50 (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 28) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 32)) (.var 0)) (.mulL 2 (.var 6)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.num 4) (.var 0)) (.mulL 2 (.var 6)))) (.le (.num 0) (.add (.add (.neg (.num 8)) (.var 0)) (.mulL 2 (.var 6))))))))) (.branch 53 (.branch 52 (.leaf (.alt (.le (.num 0) (.neg (.var 26))) (.le (.num 0) (.add (.neg (.num 2)) (.var 26))))) (.leaf (.alt (.le (.num 0) (.add (.add (.sub (.neg (.num 8)) (.var 10)) (.var 12)) (.mulL 2 (.var 22)))) (.le (.num 0) (.sub (.sub (.add (.num 4) (.var 10)) (.var 12)) (.mulL 2 (.var 22))))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.mulL (-4) (.var 9)) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 4)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.num 4) (.var 9)) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 8)) (.var 9)) (.var 15)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 4) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 8)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26)))))))))) (.branch 65 (.branch 60 (.branch 58 (.branch 57 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.num 8) (.var 9)) (.var 15)) (.var 23))) (.le (.num 0) (.sub (.add (.sub (.neg (.num 12)) (.var 9)) (.var 15)) (.var 23))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.sub (.num 8) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.num 12)) (.mulL 4 (.var 9))) (.mulL 4 (.var 15))) (.var 19)) (.mulL 4 (.var 23))) (.var 26)))))) (.branch 59 (.leaf (.alt (.le (.num 0) (.add (.sub (.num 52) (.var 0)) (.mulL 2 (.var 3)))) (.le (.num 0) (.sub (.add (.neg (.num 56)) (.var 0)) (.mulL 2 (.var 3)))))) (.leaf (.alt (.le (.num 0) (.add (.sub (.sub (.add (.neg (.num 8)) (.var 10)) (.var 12)) (.var 19)) (.var 26))) (.le (.num 0) (.sub (.add (.add (.sub (.num 4) (.var 10)) (.var 12)) (.var 19)) (.var 26))))))) (.branch 62 (.branch 61 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 16)) (.var 7)) (.var 17))) (.alt (.le (.num 0) (.neg (.var 17))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.var 6)) (.var 16)) (.var 7)))))))) (.leaf (.le (.num 0) (.add (.num 1) (.var 5))))) (.branch 63 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1))))) (.branch 64 (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 8)))))))) (.branch 70 (.branch 67 (.branch 66 (.leaf (.alt (.le (.num 0) (.sub (.var 8) (.num 2))) (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.neg (.var 17))) (.le (.num 0) (.sub (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 17)) (.num 1))))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 4) (.mulL 1 (.var 15))))) (.le (.num 0) (.sub (.sub (.var 4) (.mulL 1 (.var 15))) (.num 1)))))) (.branch 68 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.add (.sub (.mulL 4 (.var 4)) (.mulL 1 (.var 10))) (.var 12)))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 4)) (.mulL 1 (.var 10))) (.var 12)) (.num 0))))) (.branch 69 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.sub (.mulL 4 (.var 4)) (.mulL 1 (.var 10))) (.var 12)))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 4)) (.mulL 1 (.var 10))) (.var 12)) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.sub (.var 19) (.mulL 1 (.var 22))))) (.le (.num 0) (.sub (.sub (.var 19) (.mulL 1 (.var 22))) (.neg (.num 2))))))))) (.branch 72 (.branch 71 (.leaf (.le (.num 0) (.add (.sub (.add (.add (.sub (.var 13) (.var 15)) (.var 9)) (.var 22)) (.var 19)) (.var 26)))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1))))))) (.branch 73 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 15))) (.mulL 3 (.var 17)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 15))) (.var 17)) (.var 7)) (.var 3)) (.mulL 2 (.var 10))))))) (.branch 74 (.leaf (.le (.num 0) (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.mulL 2 (.var 0)) (.mulL 3 (.var 2))) (.mulL 2 (.var 3))) (.mulL 6 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 6))) (.mulL 13 (.var 7))) (.mulL 4 (.var 8))) (.mulL 2 (.var 9))) (.mulL 3 (.var 11))) (.var 13)))) (.leaf (.lt (.add (.add (.add (.add (.sub (.add (.sub (.add (.add (.sub (.sub (.mulL 15 (.var 0)) (.mulL 4 (.var 1))) (.mulL 15 (.var 2))) (.mulL 5 (.var 3))) (.mulL 11 (.var 4))) (.mulL 1 (.var 5))) (.mulL 56 (.var 7))) (.mulL 7 (.var 8))) (.mulL 16 (.var 9))) (.mulL 6 (.var 11))) (.mulL 1 (.var 12))) (.mulL 8 (.var 13))) (.num 0))))))))))
  (.step 53 (.step 52 (.step 24 (.step 21 (.sum 26 21 (n75 ["$6ss:)NHnm];W{Yxy","dKaTJxP>wZ8dEup3J","LDW+hMM$OO?>P[uwb","0Vv6:KpA6~^OuDGL)","]<@c@wjf1bV2&y*0"])) (.step 43 (.step 72 (.sum 22 19 (n75 ["$Gq$ye?F21V9ROi<|","c\\YTKaJ>g`0>c_OG|","=Xxx<SP),DVKM?L&a","Do^C_[wi8iQo/T"])) (.step 30 (.sum 23 20 (n75 ["8hXA^LA`ITj*H6Khp?",";<u5tOnn5+fPYJBz=w","?'z)Znl:zB36i<do%<","=1j]vx)`(wP5(nZf1"])) (.sum 22 22 (n75 ["(<1]I:]TsEYlNin]}(E","yl*c.v)*\\AM4Sagn'&}","K\\E;XSw5r>79g1$Ax\\I","~sZCRH80y<r&UG%ET4"])))) (.step 68 (.step 48 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 31 (.sum 23 19 (n75 ["$YAARg5i_A+v2M[Ic","zacK[39m3S?^ahZAH","_tL9mc.UUKX}:tbr8","f~+g'7uk.ja[g<bS*"])) (.sum 21 20 (n75 ["*w{*4,[HB=j:++j5K","|=FlZ?,FW8UuE7+%1","i~6Q`y6Bv;q\\VJp_4","3~b]Z|E?1kA<LK"])))) (.step 50 (.sum 20 15 (n75 ["EI:D#&4zq4F%hJJ/","LP({FM?FW(Q~m=+9","dK@n*H6,&lae1N"])) (.step 31 (.sum 22 19 (n75 ["%]>NRruZsiump%9Sy",";$o~yz?Fn6N.%'*l<","]AU'UR{q[ltzH3Phd",";4x]0'@{6G<{]}"])) (.step 30 (.sum 19 18 (n75 ["(HfVa^/n5GloMZj7;C","#[$(~1S`72./+j@u1Z","x82:#Zc}|OE[_+Rjk"])) (.sum 22 21 (n75 ["Su8JZ4lD\\/BqY26oel","{]a|Y(upG5ezdIoO^R","VN7Boz9n{j)ku(Gdoc","u)QA&f(:SJIkKSKVb"])))))) (.step 31 (.sum 23 20 (n75 [".n,[+dgSxO]zLKK~'g","aws6Qs#xQyv|Uq(Fl~","C~TQUd+39*rWQMNI$&","^:Gf^B$$7i.axiB$W"])) (.step 30 (.sum 19 21 (n75 ["%S9]/[G.cLQjL%EX","Hgjw<Aa:>@@13~>e","'k>$,.}[)dL\\5&9N","I7}`Y{R$o9$7t<"])) (.sum 20 20 (n75 ["&:i]&M,9oDAIY\\L`","(x_viZmdSr;Uqaju","ss`z=KGG=%5^L6I6","m#>8B=E^_}\\>_\\"]))))))) (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 68 (.step 19 (.sum 29 22 (n75 [",zxsZiNJR%a7/h^{km=(","ECzQVVxG7,w$%QBlCE1h","Z:w8ZZU0HVrNndj?S]b)","rS~:8^Wbr.1N7QjsdPjb","y%xK}o7)&P_G7NMmaH"])) (.step 48 (.step 31 (.sum 26 19 (n75 ["Q8]+~u0.T(H3R<Zg4/U","d`vCYb|;6oCi{i:)j&'","u''22T35:;3,iDV$F<5","V4&NiIqX>{,4GP9J#*K"])) (.sum 16 20 (n75 ["$ri~18*V@I$1z;'H8","`T]+)J>HYQ(Op^?N~","PRxVmRI:]60Nrtj$"]))) (.step 31 (.sum 22 19 (n75 ["%*}hv,<.sJ.<L6fyO","_el&1&x|4$eBZ8dR+","}_Iu$rSsJgbmT6W+e","YvM1Lqa,_fJNK^"])) (.step 30 (.sum 22 18 (n75 ["<5FB\\%<O9DKr;L}h","$Fcci%FoZ5n}`HON","z|:^YuE<<`;KW,'/","nAI_6SH,Na1@{"])) (.step 21 (.sum 17 15 0x250b0c8a0342022070525120542058201f05009c0c02c1e063d0924908994424) (.step 72 (.sum 18 17 (n75 ["9M,o%WwHpBSmy0n\\","C$sWvoU.B+FMe?;j","C;\\K`bTfU~b<~hg"])) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 47 (.sum 23 21 (n75 ["$PS%?zse]']V7UP:C:0","vV)kDDVAEf*W(Pygnr+","rk2_fF29'Z@Kt_D7/I6","~V)\\6FXhCyJt#)kEJT"])) (.step 67 (.step 43 (.sum 20 21 (n75 ["$s(?kx;]|HzCioXCz","1fDo%)Ux^AioL?A>0","7[xW~yXi44lhD'IV)","S.?sWS&L(2X$Q4"])) (.sum 18 20 (n75 ["%^TDPQ#Bvm/YoD/Cb1b","YF$11K)<?Q=m}'7.@Ms","8bE#|u\\w&TSWZ`L~:g"]))) (.step 59 (.sum 21 22 (n75 ["]Yl6GC/nKYg~J{nnmF","MNIg1C=NzKn@d34]?@","aaQA;WPn$1C+OC/:3n","_mx[?G(Epl$TX'kEg"])) (.sum 20 19 (n75 ["oDZ9iiNR#B?S?uzjDL}c","vA6U)0/u\\(Ra*C=V^{Px",";xy~Zn'h^qh/o8iVn`"]))))) (.step 65 (.sum 23 20 (n75 ["&=m|R9jSvTY[4d,~FG","@V%cRLh8w>4+;N)(3#","]A%6m;&4B6@_f0{I{C","Mer|\\1#qT,*K5DoGL"])) (.sum 25 23 (n75 ["$mgH>2:):tUK:bO46K","3(8S9]@kX[R}:RK:Su","GAiz*Leb^<,IZ#_h2[","GeV*lRQ_96BfsY=]R6","1z6/R'TL^AW]Aqy_B"]))))))))))) (.step 31 (.sum 27 20 (n75 ["^2)=8x^?k%fB{T]47","q'Adnlhuf3;iW_6L^","JB@Be3_+hYY}Eu|+H","U8S0HP;xI[BC9]>7c","N<A?*`HcXaI+qh1"])) (.step 72 (.sum 21 21 (n75 ["3j0QbIb<owh4]CIIn","e#$xi~dWkB>[sG61n","YY~EG5tC6Bxe4sMtr","WHqAdaCr^4C^bij`F"])) (.step 48 (.sum 23 21 (n75 ["%5%eSVzhtHb<~%;9hr_","8UC[<X?mFyoLm{fy+{x","IL=SG+%'n~DbV9E21f*",",fP.8PJyvL0?#5a9dI"])) (.step 21 (.sum 17 15 0x250b0c8a0342022070525120542058201f05009c0c02c1e063d0924908994424) (.step 30 (.sum 22 18 (n75 ["<5FB\\%<O9DKr;L}h","$Fcci%FoZ5n}`HON","z|:^YuE<<`;KW,'/","nAI_6SH,Na1@{"])) (.sum 19 22 (n75 ["$<7[n`QK&wCChy;O*","o*jb)m/xa#|2L3I&f","{lF;HD:XzF\\WjVK3L","O5I?jmoEMt4ssx"])))))))))) (.step 47 (.step 31 (.step 48 (.sum 26 19 (n75 ["8U>\\bb\\kvj=MQzidg2;","1JAn>GSW2'4b.0ggLFd","*)m.MMw}'nZ;p:3t(:>","Bm&yS7,jey7Xv*vNUVC"])) (.sum 25 18 (n75 ["51<'0*7+g;U&%+7'\\k","&#SxQC7qmUPYNldIF,","yris'x[ZM=FC%rz0q\\","]C;h\\77[pRXqFEu"]))) (.step 45 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 30 (.sum 25 18 (n75 ["$\\K)z}`V:q2Kd(7>K{","K2fo0T_2OulM*c\\yJ$","5,by[3q4GV\\f\\v,1%l","_i6W2idU2jgnbYrg"])) (.sum 24 21 (n75 ["(IoYA7h/$\\I&wBgS1um=","Dz]w.)Y]%~s?9'jf},xr","B{u7*B#9Fc6:7sme+##s","kf'XKIBG+616zYYjFZ"])))) (.step 67 (.step 72 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 46 (.sum 23 17 (n75 ["nK?pU\\XWv*J6?b0+>vP'","TapXPrV]\\Bg'%gCMHy]e","C?.K}UdhVwHWF}VdF`jm"])) (.step 21 (.sum 21 15 (n75 ["%Wz[[bT+?sL2Bcry]","K\\WspP9Ws;rnuk6:A",")gCV2\\ze7jA`}pD"])) (.step 30 (.sum 24 18 (n75 ["%nCWHCkz)~BmRy/~g","=E8HOWfebG'E'`Pxq","bcK8E\\|I\\YT#8r7e;","U12k:j%|:Bg>gS1?"])) (.sum 20 21 (n75 ["&V#:Z'D4(a&1Qp[pk","3mNrkjk;xHviyC*Rx","a+avrHDKiWrxT/+ea","Hvy#ggz,L%Gp6P"])))))) (.step 48 (.sum 19 19 (n75 ["'[lhGP8^NAoIC35#It?","sP%eNM_LMz|V}w8m?qN","D|i`x6H9\\g'5NW@opJ"])) (.step 21 (.sum 22 16 (n75 ["(IAy\\};VTvFdwCRy0_","+J#e]j2;*.{Z)tGHR7","$q`Q7EldUeSoCo2?0K"])) (.step 30 (.sum 22 18 (n75 ["<5FB\\%<O9DKr;L}h","$Fcci%FoZ5n}`HON","z|:^YuE<<`;KW,'/","nAI_6SH,Na1@{"])) (.sum 23 21 (n75 ["$PS%=x%UOC3}>E:;T?T","Z}fx#X'ialR4jGZ*d<R","J6/{&M3@WVFw_r]d?A#","74>{LFMD\\RI_]CZa$R"])))))) (.step 30 (.sum 21 20 (n75 [")>&Cm>.:#APD95;ax","rJmlmxt6vUu,D.aaS","CFR[C%=[5Iu*S.UlI","6CT)g4$z\\~_g,P"])) (.sum 24 21 (n75 ["&+wbWs_<LatzAm{pdNp'","<F(N'J4|rL|{c]j,dciL","]V$HmDd:HjL%xV8ikaBV","Wm#P&e`AWCqB&ny6#p"])))))) (.step 67 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 30 (.step 45 (.sum 27 18 (n75 ["32:opV^tJ$Gmh%=K5hc","8P3X?W6)+s;p8u]U(&n","Bj,60GNf#Bg+[5rX,+M","^kiUU=|bvzouoTm1>b"])) (.step 21 (.sum 23 18 (n75 ["s(hXZc+y6G$B>hmg","$wSk_N]6Zl?8Whqt","V@0&Qt$g'vZ8*Aa%","DV*'GoD~On?XKGQ"])) (.step 43 (.sum 27 21 (n75 ["$/@fi&V]}PX}?9H#s=","2]'k#x(yY0/'uoml/8","Nz^cFtS17WGzo9siMp","XT4h1*ABn'F;K2ywP7","_HX}/c6.7R',5u_="])) (.step 31 (.step 51 (.sum 23 18 (n75 ["31a#=d5bUoAeap|j","YihanE\\l^+1J4b(%","x`v,j2ss,lD`U9cN","(Pr1?Lcham3),hj="])) (.step 46 (.sum 29 18 (n75 ["KY,mdctfMqZoT\\CF\\3$,","oR0h/\\X^#hEO$f;)pVfv","r./|'F.OxVV#bBx{BQyt","+GhkEb2>J`lZ&e,hdhMd"])) (.step 60 (.sum 23 20 (n75 ["$kceV:ELaeyh888H9X","49nNL??V'>b]{8]SOO","sK,K(~Lh<Fo\\#ec#X;","%jRI6$'0PXhN#@\\@{"])) (.step 60 (.sum 24 19 (n75 ["2(sO}8'wP?)UIYWejH","K`rSPY't6M>H,og~zX","*#9eh'w#GZ;FeJl;0W","8WSUMH^T(s~{@e?H"])) (.step 60 (.sum 26 21 (n75 ["5&H=IZ%/*1&w%Piq2","B8H=xxut^(7(4^mVJ","O~Sj0lRB(z1Xr;U)<","WGm=U5f{{>GqU@>c>","Wj&^vaRoqy\\IC]Ak"])) (.sum 23 22 (n75 ["4O;kit.C`@4b,EYbKDur","P>)^F&)Jabs2J:EXZogF","y({FtCFsf_i.+4NMP7;{","WW?EqCu'7:96#=$TO["]))))))) (.sum 24 18 (n75 ["%nCWHCkz)~BmRy/~g","=E8HOWfebG'E'`Pxq","bcK8E\\|I\\YT#8r7e;","U12k:j%|:Bg>gS1?"])))))) (.step 21 (.sum 22 17 (n75 ["C8.VTvB?']pSX)..YPX","|$VdAvAl%o0'#m%4>RX","z=F&x$;Q|X4EU@'J<uh"])) (.step 45 (.sum 27 21 (n75 ["Z9{t;h$Bio'Q:I23'.","30_=P97ltMR7v$=h>n","%]=/tp99\\UE1O59~P6","<PivbFTXB;;Z=|vm+4","#@A:6EZiS:[&k?b"])) (.step 51 (.step 48 (.step 31 (.sum 23 18 (n75 ["31a#=d5bUoAeap|j","YihanE\\l^+1J4b(%","x`v,j2ss,lD`U9cN","(Pr1?Lcham3),hj="])) (.sum 22 21 (n75 ["i7`pf(2'?bf{,aAi:6","a.GFcHaa85uLNiZZ*<","b(@g4#~*JCoPlc%f%7","M^*g^~FB:\\owu4=:r"]))) (.sum 25 21 (n75 [",xB94E,\\JiQdC#9>;","|[7(KcnhX<\\=xlZ;<","cDZ3Rqw`{>%U'DKT@","c}U^kpL>}C%b>dM0n","ntD[[YMRLJB@\\"]))) (.step 72 (.step 43 (.sum 23 20 (n75 ["$kcefcLtqZdVnr/c(@",";zUzBKBxxL`Gij}c/<","W*BiY66,~niRSw+&XS","ntn/>j6v9Q6=vsI@*"])) (.step 46 (.step 31 (.sum 29 18 (n75 ["KY,mdctfMqZoT\\CF\\3$,","oR0h/\\X^#hEO$f;)pVfv","r./|'F.OxVV#bBx{BQyt","+GhkEb2>J`lZ&e,hdhMd"])) (.sum 23 17 (n75 ["nK?pU\\XWv*J6?b0+>vP'","TapXPrV]\\Bg'%gCMHy]e","C?.K}UdhVwHWF}VdF`jm"]))) (.step 31 (.step 60 (.sum 23 20 (n75 ["$kceV:ELaeyh888H9X","49nNL??V'>b]{8]SOO","sK,K(~Lh<Fo\\#ec#X;","%jRI6$'0PXhN#@\\@{"])) (.step 60 (.sum 24 19 (n75 ["2(sO}8'wP?)UIYWejH","K`rSPY't6M>H,og~zX","*#9eh'w#GZ;FeJl;0W","8WSUMH^T(s~{@e?H"])) (.step 60 (.sum 26 21 (n75 ["5&H=IZ%/*1&w%Piq2","B8H=xxut^(7(4^mVJ","O~Sj0lRB(z1Xr;U)<","WGm=U5f{{>GqU@>c>","Wj&^vaRoqy\\IC]Ak"])) (.sum 23 22 (n75 ["4O;kit.C`@4b,EYbKDur","P>)^F&)Jabs2J:EXZogF","y({FtCFsf_i.+4NMP7;{","WW?EqCu'7:96#=$TO["]))))) (.sum 19 20 (n75 ["$O*wDXZjPPjgV,'Jf@Hb","]bRN=J3n5hVgAnApPq3V","3Aorj$_2'jd/,HB]IwS"]))))) (.step 43 (.step 19 (.sum 22 19 (n75 ["I>c'%{u=GjQ%fXRK","0)GKUEv9R{9MTFqN","4,ZoB3mL[/^UcUIl","O4%AE0VLX>>eU<N6"])) (.step 24 (.sum 30 21 (n75 ["'&NwD)`yNu\\sAZb[gmUk","ciy[`Z'&Uk[%feE(}K5+","'NIp>7;(Yg(~85Bu~)/#","5z}?`U@dXvpG+XE(=|16","n<6tnz\\p3LoyS9)S>"])) (.sum 25 23 (n75 ["jiT~N$a)&N^W<<[l}w","t3RsTgyf/.M{cEZJtP","9N)G:4FRA|8Ugg5*x=","'j0&vvB:+FQISaWJVW","SPN7*A%V%SI}t`D@"])))) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 23 22 (n75 ["4XUh_xOYYHb|aIlqp%yP","?|_.{F%Oc>#~wQy[*~?J","(S/yM4SxT,^yXN1}qA].","T[zX$#DruC|'WlN]q#"])) (.step 65 (.sum 22 22 (n75 ["e@CThKS)z{m<,~Mq;lT","BP#UiYeUX9x<0ukonm;","P<Uj?7h|p<6&N.)vQ^^","gl/1|PH9SipQKPvkU"])) (.sum 23 22 (n75 ["4XUgJA8RqA,_0Ke>mf=I","7kLlUAb#1v{I&;PA8Vo3","s\\Vc2ERlK7p$X@d;XMyH","d{%Y{Phm>thi7OzjDR"])))))))))))) (.step 51 (.step 31 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.sum 29 19 (n75 [".Yrv9]0o)KZ0AT:X;","YJ[Tk=D$TSjYYU{hJ","L_0?BFsI6gTZ._kRK","B?>ig(*HnrF<m7x,I","#)@SUWhf+3g}mLu?w"]))) (.step 72 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 21 (.sum 27 19 (n75 ["LGNa0z\\Np++w}W#~2|&#","NYV]#'^W@UE$RPFy4`c/","@%I_^&S<00(sm~nycZWk","I}6l;r]I'L4kE{uFP#9"])) (.step 45 (.sum 21 20 (n75 ["(`be5SPCKTc'L(Q7H","9QI{)OHjcl`%h9jcN",".HI8_3{wI3xAmuOE{","7X@M|:WP&^5j.B"])) (.step 30 (.sum 24 18 (n75 ["%nCWHCkz)~BmRy/~g","=E8HOWfebG'E'`Pxq","bcK8E\\|I\\YT#8r7e;","U12k:j%|:Bg>gS1?"])) (.step 48 (.sum 19 18 (n75 ["+uSImvD^`W>|^$acm%","9'bMQ/>$=i,3%*xiV3","jdDW*;#e&J9F@&&1B"])) (.sum 18 17 (n75 ["9M,o%WwHpBSmy0n\\","C$sWvoU.B+FMe?;j","C;\\K`bTfU~b<~hg"]))))))) (.step 21 (.sum 24 19 (n75 ["{}KMlR>Y,Go6/pDlno","%JwbjB2(s2rZWRM&ue","oYj;bu6>sy$4(z+hCc","\\g~sjdue1K,}1(ZZ"])) (.step 48 (.step 43 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.sum 25 20 (n75 ["::E_&/,yumPHAxT.~<a#","T_Z.B($UHV|9AXHrfkDN","x.x|^%[?119wNh2q?tX5",">>qFAVR*Al.,aK1Ie"]))) (.sum 23 20 (n75 ["2=eTujcby0WpD16uO`","vx(heNvu}E4k1L\\NdE","=l_I.aBYepIQYCOe%c","hjf8J3q}D@)34qO_a"]))) (.sum 21 20 (n75 ["$F=<E%r,3t*^sm\\HC","]5z\\t<d|m;O_r:1zU","/&Z]@d$=[;%5SJp5@",".(P&A#N{6XJKvf"])))))) (.step 43 (.step 72 (.step 24 (.sum 26 20 (n75 [")J%4YX8C?nP\\F*_{`tTJ","waY>g?<4Im`>b*L'=CuA","hrAT)PyLa)a:U~[c.jA*","])rJU2&@3UI|nX1ZN01W"])) (.sum 30 21 (n75 ["8{at)W)F)bRsfI[CS5r`","Vt;rJP3~V;hlkMr4s6v_","qYVyaa^%YHE,AO39TZ0N","L{JwsXE7$P`m#3}1PyZ+","6[OwJs=;tVZ<3fH2r"]))) (.step 45 (.sum 26 20 (n75 ["Ae+DVBvOVDVE\\W'*}f\\\\","<Thiu5pjTSEV<x~33EUy","OI)14AO1i$v)hE`3,T1N","LF;w`rh<Ig=%ly:aTG~k"])) (.step 24 (.step 21 (.sum 27 20 (n75 ["5lFX3%DttD$eyklH/","Jr*}:~7%G}`2q`6zV","$]Su^R&7BKvyibg{]","F,*3`AR.'(F*2Z]$3","J}Z=}Qq&&|&Q98x"])) (.step 46 (.step 48 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 20 20 (n75 ["&QvD]^a/AZ%,o~gb","WB^Snrm`HP2I{bFM","VFiv.a9VuKOd+915","Y?;`[=(V9].:lJ"])) (.step 65 (.sum 28 20 (n75 [":m@Wut|NdwUjSZ(aUg","_wOY&M*|AJ)#/$GoSJ","YcEtNH^OWto6nu|,*'","Srko8?)[YTj_y\\<y1d","uC%:{LPcIdG{j$"])) (.sum 19 20 (n75 ["$j.$hJCQ=.Vdr0L:E@PF","rLJVnPdp#S/U&$e5O9#h","DS/[}qd8i>@<z;'g|w."]))))) (.sum 21 20 (n75 ["}'w8@@oY_s.j:d+K","}[T*aDejwI{7Un44","%rDPXo.E(irHhLJa","0[0;nOnF)1nXK?z4"]))) (.step 48 (.step 68 (.sum 23 20 (n75 ["*#A'Lb?@TcG3f_[.PM","WdMbw;Ft*(jp(`,,O&","\\;l7)w^%V0]|V&Li{@","$Gs?zFx,t}i;Gt)J0"])) (.sum 21 20 (n75 ["(7KQd~M|UlgB&5U4f","}y%y(%>HBhmL{P~EF","WK\\hbFWm'P$[&pRKh","TZ#Ks}BK<)8bZo"]))) (.sum 21 20 (n75 ["}'w8@@oY_s.j:d+K","}[T*aDejwI{7Un44","%rDPXo.E(irHhLJa","0[0;nOnF)1nXK?z4"]))))) (.step 30 (.sum 18 19 (n75 ["%@N,49U3NI%/#<:$Bp","Q`IpY#'hN881_/`8un","`L`c#+>D)TomKj<H>"])) (.step 19 (.sum 28 22 (n75 ["&H}u#|~PPsr;Zm5B5Qu","CZtpo/&M9<I}0\\8:N9M","c.he|JM:bP;e?PVJKs~","7q)JBLb/@N{?)S}=7pb","Q|?DzsbrViPLM.YeQ*8"])) (.sum 22 23 (n75 ["(WjjzuQ%EF8M6[(NP+z;","|kfLEyi.(I*N4sDN;nrE","}1|4A@h`vZ~aR|Uhf47G","2FId~?(.g$^_sv[\\tx"]))))))) (.step 45 (.step 72 (.sum 26 20 (n75 ["9jUfX}pU$$~_oF5#1@{O","VG_O5h4KTR]dKyNhbt$B","==6W;TEW}I5oP[C4WoF@","QQ`Vm8+X'K`TP5>/5)A{"])) (.sum 22 20 (n75 [")$lt`3J>=I$_fXcP)","75p?,Pcm_iMNqZ+yZ","R:'v_&.RuX<p.#p*L","lbrX(8`kn={sHOysz"]))) (.step 21 (.sum 30 20 (n75 ["B|nKq?LoTQyHDR~d+.s","x7$>&ewRp<g#iOE<F{B","#]`URJD{K9kD;h$k2.C","<lp[DsjbD1&%s2+VX3]","12}J{|f|)q\\Cyh{U"])) (.step 31 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 22 20 (n75 ["%/Wq8z<AA9T3'6la~",",@$r5^#%+o{0Jb,S9","S`j1;bKB/5(Dr{~=}","kW0(;]V`(_mZ8q$o["])) (.step 65 (.sum 23 21 (n75 ["I4P4ejEl@rCXh'{,@ob","oH*&8FxheBKpvG(4T_d","KYyzm3Zqy1tAJxY`rT&",":#L3@=zwEkYZ)/Vi@"])) (.sum 24 21 (n75 ["pOeG:3Zy'vPI/f^k2O}T","kD44pFF[~/uw*E{./be7","c*.BUM`^oLxyHLz]*^\\S","`tZ10CJOO~D%9Q}?n"]))))) (.step 30 (.sum 18 19 (n75 ["(SP;^NyC2cO?d1U:Z7","?@+<Ik>tt]Z^<=#.2#",":kB+|(K0\\cuuiQBVT"])) (.sum 22 20 (n75 [".b&QI_zOcNlkszPH;","LWi9k#/19V.]]2cf`","EpwCRUB;>8{a6t$to","z#)*=+@VHtZ/WrTyA"]))))))))))) (.step 45 (.step 19 (.step 72 (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 66 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 23 17 (n75 ["h6(a5d'%w4?xf%?RF<\\B","BRbKFGUmVo53Omi#|mHz","8;q=W2vj=`Z@IV+KMyEG"])) (.step 65 (.sum 25 16 (n75 ["'C?QxVdt4GRG}Ozh","VDCDoN;,DQafb/1R","DnAe]zx]aChsX08$","le#iQbG3n%=H09"])) (.sum 23 17 (n75 ["$I~1<TSZfv<94\\\\u","h~F0,B\\o*=24UpP}","~fQh;[^V7GO<]7pj","GAjddN1DY9^qV"]))))) (.sum 19 17 (n75 [".=2b9Cw[,r|o1BS@?","K,eEX@oB\\CD}4}SqU","VOS(,u{(IYwD19(."])))) (.step 52 (.step 31 (.sum 18 19 (n75 ["%@N)A3|fdoE,9:<j5k","Ja1TQt9Fyh^/8U&V1t","I]7nt+>icC+Z;k~7<"])) (.step 24 (.sum 21 20 (n75 ["+eHkKFZAi#\\lcZSZv","[FgE#2bPu},';By~\\","QS@HCZr3^E`#h<HyX","n+VRAJQ5L^<F.V"])) (.sum 26 19 (n75 ["<LlWb#30Yt+t4R}Ju)8","1i(q(N)NI09d[2|TH+y","Mka&i]uU;]LJPC&;sI|","H;_@.uLVr]rETh[/'[$"])))) (.step 44 (.sum 13 5 0xc1aa09216182d47e) (.step 21 (.sum 22 17 (n75 [")q,,kjhD,riIN*JGucf~","IH28P=IAMKlS>`E:n\\vJ","+ixa0HD0xK\\ZnFX#PH"])) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 67 (.sum 18 18 (n75 [")_#H,<d]BNipR8r;a","*sqnga7&.$/6E\\k^s","?]P[dwB9&$t\\q08B"])) (.sum 20 19 (n75 ["oDZA}NimU]#FRZ>sX;ki","j<[edp?a%L9hqJ/{fKhp","S?%8~&|k|<Pv%v4\\Uw"]))) (.step 65 (.sum 18 15 (n75 ["'~I7w&wXi&i/bl",";P@_aJR=J%j'%C","BBpRi0;.HRgHX1"])) (.sum 22 19 (n75 ["Ln4$0L[826C6a3mh","S:8WP}5gbe2I*=(0","B:*sH8|T#?qo6}3G","2RwvY\\/PP,78#rHi"]))))))))) (.sum 12 4 0xc22c4e82685a)) (.step 24 (.step 31 (.sum 25 20 (n75 [":2Y_c$=NHxm1{F2Bl(l:","bX|0C*eO:?2Py$IewNOB","\\m7#V_#1OVZO,EH74:@g","}C:D[{}4zghn{W\\@x"])) (.step 30 (.sum 22 20 (n75 [",ko^BKp}Q>WkJBcC>","9:VRk@bi5tm[rkENs","N83Xm3$2'Ct*1Qdej",";=%PGj5hD|ASan<5T"])) (.step 19 (.sum 20 21 (n75 ["'{l^qQKM#eV6B8@E?","^d)^lu~,|SZq>*Y\\u","RW7TP+<qY1S*+;.2\\","nk{[[4&3y_yhZ@"])) (.step 43 (.sum 20 21 (n75 ["'{l^qQKM#eV6B8@Dx","cE$b$}k3dqLb?fsdy","~>b=$:]rD]0p&\\/@@","JCC7/AaC*h@SS$"])) (.step 21 (.sum 23 19 (n75 ["%~hhumCH=2{p*}=MP","uF)#PTfm}D.v[&lw,","dUnO&kXGGTWy:2vT?","iR:Qez$)tzz&'3;F"])) (.step 72 (.sum 22 21 (n75 ["/`w#3Z[@g?|hBZs#a?","$Zi~^])'_xstZju0^0","J9:&MM)*1>skKhe%((","+EjwPVoPV[UK|1}gt"])) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 67 (.sum 19 20 (n75 ["&XB,&SZdX>LHPa]}<q=A","ih6qU3&1RImeW,a8%dPS","pU4%,(qiWk9ac;*}>X."])) (.sum 18 20 (n75 ["%:abtr;kzc:98VYPLb`","V02@SZ,F=3Pm4_?F+nZ","xI~D6D{4r#q[Z=h5YL"]))) (.step 65 (.sum 28 21 (n75 ["(;l`7%,C;NJY_kC{gj","R}E;+kPl#@AfxFOWe{","ZYaXX<Z&:y<^m33n:w","5Zw|t6g@@M~,@MtjG3",":}q>UUFqZS,y]d'@%F"])) (.sum 21 22 (n75 [">BE&r7_0?;JtRzHT#[","y)rLs&Q[xgA&`G58T2","]pznMDy^>m|*D7Z>;o","+m$%g2}L1Sz.fGm.9"]))))))))))) (.step 21 (.sum 25 19 (n75 ["Okx}n%^g4zmB&xZEfXs","VkO+~#*TT8|2Hb}Gcv.","\\Wn_3*vF1Yb;Cj~d^Au","tF~*N7~b|8fZWFN9"])) (.step 68 (.step 43 (.step 72 (.sum 29 22 (n75 ["*J:l5fs.7YQ`<v5kCvEZ","/MC[vL%Y>|g.=/,I]IJw",";q3_{?fSf&gG\\//\\(B5q","#NjSQD?[N0bb$ZP=BSa{","c(?I5'aGp*Nk@zyVmB"])) (.step 19 (.sum 29 22 (n75 ["*1KLSM;h$n;v]A&JRA]l","ize9u;rQeEKpT4ZSh[V\\","KUY7$w^0+d[p\\0_J'S2p","oq2dH@F?TG=+,vdj(~9n","xIov+:30'A`\\7}hLzO"])) (.step 30 (.sum 25 23 (n75 ["DNXI/tJDQ<xR1u>]H0","Ef)WE_,h=o^T'dklK5","y~7qUld[LR1$YClD.#","~$:z6c6bmhQYMlJeAz","9X2xx%TUhz&AMr,S"])) (.sum 20 23 (n75 ["dF4kq,)/Fc49y\\i(pk","mt]^>3Tf)\\Jk#dl'sg","1sZzH|g0@v{2qfNk@{","qQWs2rflW~eyuQ/e"]))))) (.step 62 (.step 31 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 22 19 (n75 ["%WFS@hTc/A6EkzLIO","acQz)HU)0ozB}k+S`","r|qiaTTawTK4*eiy;","hpn9vvl+%O6#_O"])) (.step 65 (.sum 21 18 (n75 ["3_c9Nr:'zw]EFdC03fXz","o%+_DTXAv,QO/{@0{t%h","~5VR4/<+ygt8PexR5D"])) (.sum 22 19 (n75 ["$t\\bVO5$8yzGd,)yC","rG/N:a0/X=QMb_,3k","(z`+\\R,19gl*\\$>m>","tKOn??{\\.ox>~J"]))))) (.step 30 (.sum 21 20 (n75 ["(PY_8_OTx('5jiPP@","cqQtT|wA<hDA^x&xp","P..|>r0yU9,,LB?7}","eU/A%<~W/Fin`b"])) (.step 72 (.sum 18 17 (n75 ["IoYUnc7y:bJOvPhB","#EZZu]FTx/<H]LL%","93TJI7>#8Q}yCbm"])) (.step 50 (.sum 19 20 (n75 ["Vy=lAH{[FmO}xHKbe@iK","L^und]=jn)1K)t`g?ae2","7m?yct8oNI>%AwIB_."])) (.step 55 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 67 (.step 48 (.sum 19 20 (n75 ["(itt0_V,x/iNO3gD7cF,","<fhtO#@dK,&)})`cQ)hO","@~vs,UhmxY9@W5F1N]6"])) (.sum 21 20 (n75 ["*{}Axq5Bfv[qyXPT:","XZGi(Q2^\\fM'8)S0,","hw~whz{9b@iLyBp(c",".KkK)5m4T|K9}f"]))) (.step 59 (.sum 18 19 (n75 [")pfTkWRiEh}$w5)9Dd","C>CT'PqzBP=fRfflP=","uJ&HI_#E|E'Ahe7St"])) (.sum 21 19 (n75 ["UD>Wp|>^nm\\/.Y.|","SlhRSTC'WWpyJ:ea","JU9ur).y:a'$3dxm","1c2nyj,i+hvEa"])))) (.step 65 (.sum 21 18 (n75 ["3_c9Nr:'zw]EFdC03fXz","o%+_DTXAv,QO/{@0{t%h","~5VR4/<+ygt8PexR5D"])) (.sum 23 22 (n75 ["4XUgJA8RqA,_0Ke>mf=I","7kLlUAb#1v{I&;PA8Vo3","s\\Vc2EV*i}k_TIFYWv@T","gv/e##J+#VMk:Urb.M"]))))) (.step 19 (.sum 12 4 0x82685685ac24) (.step 52 (.step 48 (.sum 22 20 (n75 ["+hWmw[n[K@96vm\\#S","<WkR,(X@O6Au,N`e6","Gty?j~Vl]nx3S?o,G","~+N8oJI<GV}w43V8"])) (.step 59 (.step 51 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 54 (.sum 19 20 (n75 ["&P$ICES<F#s6f@ZSl#cu","+K=t~m7_lwjAi_p18C<_","jtQ)|yexTQ:MUO'r\\Xc"])) (.sum 19 22 (n75 ["$bM+~),}[Z3L*,<v4","wN,]hqi][[.0F(8#n","O#Tmh+T,ap\\)2q_I%","*E[mXEIgo'm#G<"]))) (.step 65 (.sum 21 18 (n75 ["3_c9Nr:'zw]EFdC03fXz","o%+_DTXAv,QO/{@0{t%h","~5VR4/<+ygt8PexR5D"])) (.sum 18 22 (n75 ["?`2(S=6IUk^{i#:6","n<zLg9i)'mH%Ecb<","v8P:Z?N3t2$D\\~}'","i|Yp]3wnH^}~/"]))))) (.sum 20 21 (n75 ["M?/Xuiu#/\\}rg2wb","myth#plw4kf|Gk9M","g^%UXA&P,%]7}tM|","|8Y<TV@2+LY%L1QG"]))) (.sum 16 21 (n75 [")doYhn@*YkB=oM6CQs","2<{bMuZI@iG]za@179","oU>q,G*2|'?n/]~U"])))) (.sum 25 22 (n75 ["$KJCV_5eD/b#v+a66","*>Tc^eS^:^@{<mBOj","1>Y>R<,}F?Yjl2HaX","ek5%:XP=\\sagh9n'I","wAu'@JK|B2^u]agRa"]))))))))) (.step 46 (.step 50 (.sum 20 18 (n75 ["UaM=LVej@b#Ou(P+CVL","i(zD[(q?rKppsSyoNM5","oSI[1j$RtCgPJwJ&'"])) (.step 31 (.sum 27 19 (n75 ["9_X+e7jEdq@)rZ2{LOH~","lKl~)8+g&~_|z%is/w'0","Ayxh(T\\vc,mJ<r|A<Y4o","y:/~W^=<$8srz_1X;(G"])) (.step 72 (.sum 23 17 (n75 ["nK?pU\\XWv*J6?b0+>vP'","TapXPrV]\\Bg'%gCMHy]e","C?.K}UdhVwHWF}VdF`jm"])) (.step 30 (.sum 28 22 (n75 [",I+#[$Cf&zj%|/I/AHO","|JS|xrC@eIs(B9`D]4|","Cy5:#z2wNya07FT`5:K","RX7[4GZ@0yMm$q^@[A>","]hg}gOK[/%<[k1n\\&3c"])) (.step 52 (.step 57 (.step 48 (.step 19 (.sum 12 4 0x82685685ac24) (.sum 20 20 (n75 ["1h~i:#LRNqk2yNh[","fJ>PlI_|lG\\U1T_,","R/z]1>XXEt)KpBS2","O|~Z8mlZ'n(vb"]))) (.step 49 (.sum 20 21 (n75 ["%p[(p'=e*Nn9D2_+i","@5j1g?..nX~*=8xm.","XoZ}TJ),Z5'?sCz52","8(w])r;~KArPp}"])) (.step 67 (.step 55 (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 59 (.step 71 (.step 54 (.sum 21 20 (n75 ["&QNptbbNqqg<DZZ:b","nMsf_O[m|HvC$rVqD","]Z;YcY0g]*vI|N222","4DWgg?)m*Y#\\#\\"])) (.step 58 (.sum 19 20 (n75 ["$Fj:Ekoq{Jh#N&VsOQJc","JP/x3c@ji,[P/nSEn?k6","a.|Dvp,ao{ne7OK'Led"])) (.step 56 (.sum 21 19 (n75 ["$;Kd4SB<jOj0?2,W","3@\\qExSZ}>OufjN=","X\\[%Qgi)ga9GY/.7",">tWm^n|l}X(J5:"])) (.sum 18 20 (n75 ["%^TDPQ#Bvm/YoD/Cb1b","YF$11K)<?Q=m}'7.@Ms","8cg=>?Q%~@E)SvWn9J"]))))) (.step 71 (.sum 18 20 (n75 ["&K9gkWAw}={`Oulu>#3","(>(P|pz&g3m2|9\\&a.K","On0K}Ku3|M0?um<8K`"])) (.sum 18 21 (n75 ["$5\\:[$p$|7B.I^b0i}vc","iWb*gA>@SoBzG'kr`;z$","7{%Gq{xqo5|DfQkUKZ,"])))) (.sum 18 21 (n75 ["{oY?flsRBf5kmKeNINOV","zMJ6|w;{J%;m;JFTPcK~","ks2mYQl}o1]e'{;94H"]))) (.step 65 (.sum 18 18 (n75 ["'6lY1r:n+{$XY`Ij^","]+RNyQZ;T$Wr2@xW;","bLUQ|Fo]A'st{Y~l"])) (.sum 19 22 (n75 ["$<7[Nq+3KS79$L`Zi","Y$l@8|m12Z]u/&D7U","E2}|Hz22]xOK7Vj/u","gAEf4FCKI(X||H"]))))) (.step 19 (.sum 12 4 0x82685685ac24) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.sum 20 21 (n75 ["$s(ADCXf[PY}&|uUr","a{fL~xN#8Ud<kgg$,","Z+&1{69$6HrugnOj=",">|mhEftHNkx84k"])) (.step 65 (.sum 18 18 (n75 ["'6lY1r:n+{$XY`Ij^","]+RNyQZ;T$Wr2@xW;","bLUQ|Fo]A'st{Y~l"])) (.sum 20 22 (n75 ["$Pnu?S<TNMts,</{n","o'g)epKNaQ;Xj_:|B","yA*JxY'x%Pu0+Vx<>",">'$cbgv7U|desBm2p"]))))))) (.step 69 (.sum 19 22 (n75 ["%Gq?/uN\\kh'ZoC_Uj","`\\PA^&a~<QKGo[$xY","~:qOl0=G#jWz'\\zIc","3O~FNBA;+uohD9"])) (.step 55 (.sum 22 20 (n75 ["%+j%S1CwR]l^5k{h8","LR2rE&N^|~60DA'Bx","kuSq}UmbF9`,wH.]Z","lH\\T*&begb>#JO2GB"])) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 19 (.sum 12 4 0x82685685ac24) (.step 59 (.step 71 (.step 60 (.sum 19 20 (n75 ["%x43E5:yEp~k0|e?(l1f","j?lmI%~oE2gRa}0Kc~Ej","`03w>\\{Ch*rT|^~ga3,"])) (.step 60 (.sum 24 21 (n75 ["S]=3`NlOJK4*xFsXSKc(","v6Q2Fay[3VCgjcqMJ'e`",":\\CLF+tc539x>i{nxO%5","(o%+)_ix>+<#^uT9<"])) (.step 60 (.sum 18 23 (n75 ["@xYhqlq<]luw$]Bj",">?&StH\\}3ow$>h2O","%Ei)4V]]3c7EcqN?","~jZNJYX/sm|cjJt"])) (.sum 20 22 (n75 [")>bNIR*UxE)OQT1j6","V#,veK6+^Y:15L%J'","D~Hc5S1x^sp/jOG/@","K6A;Qu01e`0/5(Q1X"]))))) (.step 71 (.sum 19 21 (n75 ["GKzn3%U/u+,G#W@C","fp2^iF6.u?%%(E(w",";;PXdl+G>=i>~$F(","Co#b5{@B^p$VW"])) (.sum 19 22 (n75 ["<_eV0{5z/3Tl_OV=","B>L]}1uWCk9<N;u>","l9Nn$fmkaieB+)ps","o(Q0icglxLKDvi<}"])))) (.sum 20 20 (n75 ["$rzij%vLD7h[I}Hj","18Fu:?tE{#*Ol`MG","wSH}8h1`EW19f57~","CK\\8<oW}m^DJm2"])))) (.step 65 (.sum 21 19 (n75 ["$o0fnMut4D}>}Sh*","OXu{,MU5Rb,@?>SX","(CY(}jIzD^ELo.~<","o^w1S*l(ay0?Cl"])) (.sum 20 21 (n75 ["=746Q6MH97FETe>v","|tTna<Ok|&If[k'g","?'$T#[DX|iS|yE9E","$z*I?`LSL{:jZ]\\8"])))))))))) (.step 19 (.sum 12 4 0x82685685ac24) (.sum 24 23 (n75 ["$RRrjy=|`**k/]hq]","44c#H@os_yE`9%s8.","=+%D^%?:9nghEm1Zj","eD{ntmtS/xJ;TSj\\e","}o&X/GDV}.,t/6ZJI"])))) (.step 67 (.step 71 (.sum 20 21 (n75 ["A9KZlfsmtu>ZWdA?","7l>~?#tr2}8Z9XLD","IM{&047xgWlykRRK","@T\\Z$|5hfR_fyU]Y"])) (.step 71 (.sum 23 22 (n75 ["5#$CqVBb~(z]rS**T/;^","&LN@%q?ZPpZ5*:|LRe8%","*:C*:a).Cwp[qfzZ;?+6","#M8Fnt*w1x$8YWw?3o"])) (.sum 24 22 (n75 ["5>S{uf|DN{m44~,9s","3jTRk5mX3N7_MxkVJ","F*d$a+klm>(H.>iK3","E8/:zG}|xWFai=@G'","}/;E{$vtAQfoo"])))) (.sum 21 21 (n75 [")9(V,}vNTD{jBqRDW","vz{O2d`CYYt=yCQkm","6G:bH[i}X<r#NYmg1","OXxow#^uPG=$rkPY&"])))))))) (.step 19 (.sum 12 4 0x82685685ac24) (.step 51 (.step 31 (.sum 29 19 (n75 [".U>5;)IlzPAgf/@c|","$aCrl^xHcXvW^nXRZ","Tt.Wsm~oU@F/c?yFu","aQChV7b1b)UmY3`y\\","U.Z{~z(Q{QN[7nNm%"])) (.step 50 (.sum 20 20 (n75 ["%96]E~.}6GZA#~hv","K<1PyU%@smiG`)>=","zFWv5Au')O//07Vg","vXM:=$[22x;^0s"])) (.step 30 (.sum 25 20 (n75 [">)o0mqn_\\@3Wj[A=SY$y","O96Y},DZiCFt.=t~jjC$","'Q0[bTL5bF8i8f=jBu_N","Vhj%uk_}Ej#i&F'iR"])) (.step 52 (.step 55 (.step 59 (.sum 18 20 (n75 ["%^TDPPzA>:vJwKP/VDx","5gN?xZ|Y68]r{212sKZ","O#Ta6JO0sX_BzIXyv8"])) (.sum 19 19 (n75 ["(<V]9F1Y3kvsuYR+0lt","l8Q*3_p&N59N}?mK3n&","g(^B\\>k?o[0NmA60Dy"]))) (.step 72 (.sum 20 21 (n75 ["}W(/(DN]Ea6*w},h","f|X+)cE0v@hm<L+U","b|.GgR\\LKTIyyL[E","H%Fgg$'.>0&Ve~sT"])) (.sum 21 22 (n75 ["%kRn@Fuv=_DBWcKw{L","|=WM.5'31_P|7%e9@Q","#7A.=B<OPl?DKCz7Ot","QUhoBQ2{|Eoy.gLyk"])))) (.sum 20 21 (n75 [")dj~@B_?wX+:xc\\6u","mg<8w4SbZjjg1Bgg.","+Dl>zUmNktYrV*5B}","PB30h{k]Xh<4zx"])))))) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 31 (.sum 22 19 (n75 ["$VW36mk(C<e.ZCXit","v=&22*sJ:;3y.I1z+","VRLeH8SKG+S]?_A>|","_',VD<7h>;fJ*&"])) (.step 72 (.sum 20 19 (n75 ["$NW:)mI8#@G#P0J7+=F,","XP}p<Qh~GB>9%G=CAOFz","}u'U8[h]*]'PZo;%E>S"])) (.step 50 (.sum 21 21 (n75 [",#*[P,Idv'<4KxHc]","9n=qr8dKLl)JZmrAp","/$E[.cI$h<^^JuJ[A","V)KQ&wYP\\D^,nz,x("])) (.step 30 (.sum 25 20 (n75 [">)o0mqn_\\@3Wj[A=SY$y","O96Y},DZiCFt.=t~jjC$","'Q0[bTL5bF8i8f=jBu_N","Vhj%uk_}Ej#i&F'iR"])) (.step 67 (.step 60 (.sum 23 20 (n75 ["%4{t@(qrtzk{j(v',4","r(1E/m{ivM'q(zV}dN","Mi3V]$zCEnta8uFd{l","jJ*BNI`MelpX@kgo="])) (.step 60 (.sum 22 19 (n75 ["i9u^o'z0.K{\\R<0k","{_TrZX_m<:A*0GuV","*8t(`P.'y6KAkBi,","wF=za~y=p>/dfG_Y"])) (.step 60 (.sum 20 21 (n75 ["+9^$]9gr@jE|<q#h{","=~|6/$+{.f]8]#M)a","OsF%eJ>j(uUOW[k{v","it`Fwl.H}>?/O8"])) (.step 48 (.sum 17 14 0x18341410121624172889c1830a01350180283c607810431024070c89404) (.step 49 (.step 59 (.sum 16 11 0x2862242c0c34240a140e5412c0601066447e306a2076) (.sum 18 22 (n75 ["5Tuf(_1C~vQ.dA]y","4Ur:ZiYhkndE$d],","t5pSObWVo)b\\wwZu","%\\:orG=[119NK"]))) (.step 54 (.sum 17 14 0x183438620a08090b120b9444e0c185009a80d8141e303c0821881209404) (.step 66 (.sum 19 22 (n75 ["$NAmM??N*|kQ}5`y3","Ee.oQh'.b@4h81}ys","&)6Z~pA2O:D|Sev{|","UYl0Y[\\uI%A9<Y"])) (.step 55 (.sum 18 18 (n75 [",v>(9ADEh9V@=Kn3V","pCDcz@bz2Bhm.PLBf","jE\\)}Pcx9@F(}<B^"])) (.sum 15 12 0x1868902982e444e10610098609106620dc21e083e1c04))))))))) (.step 52 (.step 55 (.sum 22 20 (n75 ["(klf9`A;>y:CFFKit","2ivoP,iO/`d$a^Kaj","(4InJ=}DrAw/6BYD[","6]a\\8K~U/cvZ\\wJWz"])) (.sum 22 21 (n75 ["'nO<L*`N9p`e5N%8mi","tAdeS=NBf>NH,gN4U1","Fx@8UucB,=RZ'epK(V","d16Q:@h&K<V0&=Vl?"]))) (.sum 20 20 (n75 ["$1r5VuW$GDJ84\\9%","Imk%9vRie[}mOi%w","X6$py;nRM8dl4fhM","T]on{iGFu6}QJ{"])))))))) (.step 65 (.sum 21 19 (n75 ["$o0fnMut4D}>}Sh*","OXu{,MU5Rb,@?>SX","(CY(}jIzD^ELo.~<","o^w1S*l(ay0?Cl"])) (.step 60 (.sum 25 20 (n75 [")f29w|I0~~%/Y[q%/mGK","MJv`[$59p%@zMPWq>uM@","Eusw8\\>](P1Axd93?Y(?","GK^Vdey<Q0?uR5o?C"])) (.step 60 (.sum 19 18 (n75 ["&95$h}Vni1h8FD<7jC","c8WOVxB:|9Nx{ff~p$","lFTiSYMD]X5WzrQTA"])) (.step 60 (.step 31 (.sum 25 21 (n75 ["0{R$W8@jf}(;/'N4^","^Cam<zacF<Do/9\\xY","3{pzPuRh[f5,v$$1(","4YGg%>M_llC0D.;8x","OzXr/>gW62,#H"])) (.step 52 (.step 72 (.step 50 (.sum 20 20 (n75 ["(2@gy+$H$d5|y8I:","%;krujW4YQCZBWU3","m1)@B5&1*sM2;NMu","_lp#qKvcHjN_5&"])) (.step 59 (.sum 22 20 (n75 ["$J2y>#=P0{)\\@$oG8","/[FO0=IPEyTT2ejVJ","m;k|pf.x0JRCM:Yth","3v_+Ca/^ssDwZ2#~m"])) (.step 55 (.sum 19 20 (n75 ["%.>QCgJ0_8DG1jmC>YtW","PajbRglSM^#V._|20umy",".l+bnnDm=&7[']p=oR4"])) (.sum 20 21 (n75 ["}W(/(DN]Ea6*w},h","f|X+)cE0v@hm<L+U","b|.GgR\\LKTIyyL[E","H%Fgg$'.>0&Ve~sT"]))))) (.step 48 (.sum 21 20 (n75 ["0XxKE_%rQ44iW$_:","6U6{7v_Yz=Cn72gV","6oc'<&Hc^}wK}Jqu","r#>Z^<J4_PE]Z;#U"])) (.step 30 (.sum 22 18 (n75 ["<5FB\\%<O9DKr;L}h","$Fcci%FoZ5n}`HON","z|:^YuE<<`;KW,'/","nAI_6SH,Na1@{"])) (.sum 17 23 (n75 ["VGOZ~$+}71a%9;]EMix^","gQ1k[LQ~x*[Y;:p7eUCA","K5X=$%6+~'A4nHwE*nD@"]))))) (.step 72 (.sum 22 20 (n75 ["%9G84NAj5S2^lw{Yj","kx_>@WCn6CLI;nyk9","i^qB/Vf}7y_l]sXLR","ws]mP}pPNhHc}7kx#"])) (.step 30 (.sum 28 23 (n75 [")n5q(i1h\\])a_}(/>Ava","$7XqGm[A(g8Vu|\\CHit9","5~CV@i>UFG_PaoAJ8R:_",";hDBR]W(LfWyI\\n#|sE~","GLOOGkx$Osi[`7_\\YxZ"])) (.sum 17 23 (n75 ["w>X)(+&q7Dbb^$}&FLhw","[((B1>DH^\\}*UI}O^Li}","()T<OR;{ipi<Zs|rVU~q"])))))) (.sum 12 4 0xc12878882c04)))))))))))) (.step 43 (.step 31 (.sum 32 22 (n75 ["@_#hB+Y%1#d'4#F]wl","=}Kaa)%ykpU7bLR2H2","`8GEuy<Z_P,cZjDcXe",")>].FP+NA4*WPSS>d*",":%D54_uie[sBTM15;>",";eo8]^1r2%od)G2]Ip"])) (.step 72 (.sum 27 21 (n75 ["9@l)F0Ge1mr/'KiZP|","7{~v_KDEseXUM$=[jL","VZVWInJOS^l$rbk3yS","qi8f5X?mv\\ka*JLH\\6","H&i,Ifb${Ac@sI/"])) (.step 30 (.sum 25 22 (n75 ["^{>o[v=yV{44//0TV","Ia}Xvxg~;\\Cw~z;zz","lzDn~c)\\X@;Cx>J^b",",=y~MRYFd[+YiLjn%","P3QBkqrQn0E*|A5n"])) (.sum 22 22 (n75 ["$*kue34ynnR{:6wg.j3","`%(yB2i\\azchC<WlpJD","\\A0']vl|+Q~#9>2&G=@","[qLH?bjb<5ni<kEIE0"]))))) (.step 65 (.sum 12 2 0xc80882) (.step 65 (.step 31 (.sum 21 19 (n75 ["%]TucT00Oc\\FqmF_","lK]\\>j)O}#xsk@Zt","cU>LY63h=xhDB+h=","S[EEu@wBWt1z@<"])) (.step 72 (.sum 21 19 (n75 ["%s9&@KfJ^Dh3j]=g","iF}Y]?A5:tG11Xd'","1V$?JHy]mX]ED,T>","Tpft=ou5%>uavU"])) (.step 69 (.step 19 (.sum 12 4 0x82685685ac24) (.step 59 (.step 55 (.step 30 (.sum 20 22 (n75 ["'*&}*$~b*_rQa+k@k","J?dczlX`L5Jwg#TjR","iMz+n^(4xef;RYql8","xi0*7Z/o0K0l@~EoU"])) (.sum 22 21 (n75 ["OD5~2RK?K`LePc=BzZ","ZQdV?A.q$4W8?bdCG7","hrj85v]?{M&wcg7&1u","1g*o)/4OQ2|B)z^X0"]))) (.step 30 (.sum 22 21 (n75 ["/pGX/@@0|Ck:ulVw@l","r2u3=pEbC35=WZJ_?r","9#}[H&)pQ$]47V}`@x","Cf(;\\[?MBqv'_<&kw"])) (.step 48 (.sum 24 21 (n75 ["&X=H5\\pir0D/neWQiu`x","~L}:Ix,j{#Pl?f@7:v,D","jt\\RO:vmV_ybNaYx0~fZ","[n7nL3.lK\\s<R>e>6["])) (.step 62 (.step 51 (.step 57 (.sum 18 20 (n75 ["%^TDPQ&Z5@6*QBCj%s%","_|Hidi/6ZR'HyC4Rhme","ZQV4vEm=~|=3JU.2j>"])) (.sum 23 23 (n75 [">},^CPy*L^$'B}o`E","]{l@?EM:[6mW(Yq#p","I/'aM9z};CLSV6|Dr",",JRkfL?w1YPnw(YnH","]z7KjO[mRGLel"]))) (.sum 23 23 (n75 [">},^CPy*L^$'B}o`E","]{l@?EM:[6mW(Yq#p","I/'aM9z};CLSV6|Dr",",JRkfL?w15W/T)r}1","0%}=S[*(fdGKH"]))) (.sum 17 20 (n75 ["$j(M_k#/3,XTwV#s+4","<whh''kRuCN}TmR%1A",",Wj?4q_.=G3x|eoKw"])))))) (.sum 22 22 (n75 ["$l0.{i*Ky(}yyV4j~m*","f+^MzirkZ=^i:\\~2\\@2","f@<OJ4dFekO6b`%]Fes","]qWMJ?>no4vg{ns31a"])))) (.step 57 (.step 51 (.step 30 (.sum 22 22 (n75 ["~b1>I*&6c7Xfxk3_P+%","<`C$#uc5$(X0B.W]5Lc","/Cw'*Qbx&G$(%\\:u$`Z","0E|/X+=y<qYkC|:ho"])) (.sum 22 20 (n75 ["%+j%S1CwR]l^5kqlB","4rw&;*9e^~7}UXGDR","VJ:`Apq1)%%>c|_I=","THOyGapI8.`m%}sFu"]))) (.step 59 (.step 30 (.sum 20 22 (n75 ["'*&}*$~b*_rQa+k@k","J?dczlX`L5Jwg#TjR","iMz+n^(4xef;RYql8","xi0*7Z/o0K0l@~EoU"])) (.step 48 (.sum 21 22 (n75 ["P`9_d8G%uhP9|deRRx","Wmu19dBWY_N3P)vB?d","=jBnrpmXF5tus\\M%>x","`|O)xPm9pA[ODEPtA"])) (.sum 21 21 (n75 [")kTCJ5o_tMGxL?_h^","gS*S~Kb=#9/[`#fp/",";Y*t*+x~sEh:tFdv^","k,Z'BMF;Xw'(`&bCe"])))) (.sum 20 21 (n75 [")hpNZaZ:HqLb^ZpS6","Qq[JaJ1Y7uKk&$R2h","El2mDHW+&z$GVZY.k","}uo|XUY|l#=w4D"])))) (.step 30 (.sum 22 22 (n75 ["~b1>I*&6c7Xfxk3_P+%","<`C$#uc5$(X0B.W]5Lc","/Cw'*Qbx&G$(%\\:u$`Z","0E|/X+=y<qYkC|:ho"])) (.sum 21 22 (n75 ["6tVxR:|jO1]H1`6\\GY","ao%I+3d[UH'L%@Awwg","1f>\\dlR+GnaMw?R5Zh","/A|cG.i32'AMm|9#S"]))))))) (.step 65 (.sum 21 20 (n75 [")_:#w0Z5$L_7@M9RG","Wf/V6zmfTZtxTgh~_","*&3)mHtv'%VoWNkB>","tgL;$`mleR;4UV"])) (.step 31 (.step 46 (.sum 21 19 (n75 ["&ALuftGZQ5lmRaU^","_1kCi5PxF70r\\dMH","4$**,Q^(.H'A.9h)","$1%{8%9mf@ran&"])) (.step 60 (.sum 21 21 (n75 ["20euf^HMYpV?LTNti","IEGq5d1g$s7??1~G.","~,PiS`3K.g>ze={[F","iR0%:9;dqRj]UsXP*"])) (.step 60 (.sum 21 20 (n75 ["*'NE^Eaf&lL%nO>pa","7@{eca7[j(t'bfW9H","^}UG@Fw7J?U?K\\OTa","9ISEA6}qLGx%j0"])) (.step 60 (.sum 25 22 (n75 ["*FIHK)~6MX[K]Pr4Y","g.]o'IV11<.^FZR;_",":Dn+@F}yRyAA`;1>s","gh~F=JkusDk~uC|(t","LUDo4h10d|wxD@(<p"])) (.sum 12 4 0xc12878882c04))))) (.step 72 (.step 62 (.sum 18 17 (n75 ["IoYUnc7y:bJOvPhB","#EZZu]FTx/<H]LL%","93TJI7>#8Q}yCbm"])) (.sum 22 19 (n75 ["%5>gJ}MMWySd4^l*[","<+@K*9ZmtSX*;W5da","1M\\BX:{PwQ|h[zQ+b","GE0`7ni}c,Sl#o"]))) (.step 30 (.sum 24 21 (n75 ["$'t,EOL4(wA:S{E&3SFm","*>U#_[9}/TYXO>V'5f=D","_37FR_b3,&X)z3>r8fi/","0R7{7,uNAv9J_}d8F8"])) (.sum 22 19 (n75 ["IlO<VdW@};l5G<LQ","PPdY_in7z*@2FB36","U2AwV~G_e\\`$]s%`","|SUTB[Nk#yONcV??"]))))))))))))))
  ⟨⟨⟨⟨⟨⟨d3,j⟩,⟨x,b1⟩⟩,⟨⟨B,N⟩,⟨d8,⟨b5,I⟩⟩⟩⟩,⟨⟨⟨d0,b0⟩,⟨e4,d5⟩⟩,⟨⟨C,g5⟩,⟨p,⟨a2,E⟩⟩⟩⟩⟩,⟨⟨⟨⟨t,b2⟩,⟨q,c5⟩⟩,⟨⟨L,e5⟩,⟨W,⟨c0,M⟩⟩⟩⟩,⟨⟨⟨h,F⟩,⟨c4,⟨d4,h5⟩⟩⟩,⟨⟨J,g7⟩,⟨g0,⟨g3,G⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨a6,s2⟩,⟨S,V⟩⟩,⟨⟨j3,a3⟩,⟨c3,⟨e3,n⟩⟩⟩⟩,⟨⟨⟨P,B8⟩,⟨j5,⟨C8,r7⟩⟩⟩,⟨⟨k1,u8⟩,⟨w6,⟨n9,l0⟩⟩⟩⟩⟩,⟨⟨⟨⟨q1,r6⟩,⟨z9,z5⟩⟩,⟨⟨ubc,ao⟩,⟨ubW,⟨ap,ubn⟩⟩⟩⟩,⟨⟨⟨al,av⟩,⟨ubp,⟨aq,ufy⟩⟩⟩,⟨⟨am,uce⟩,⟨ak,⟨udJ,bad62⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)
variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 7000000 in
theorem z3t (r:Cell .ha o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:klv .ha k l s a d o i b yy P R H T v)
 (ao:umA .ha false (k+4*H) o l a g yy R T v fee):
 0<=15*k-4*l-15*s+5*a+11*d-1*o+56*i-7*b+16*yy+6*H+1*T+8*v:=by
 have r0:=r.data.site
 have r3:=r.bs
 have r5:=r.data.leading
 have r6:=r.data.middle
 have r7:=r.data.factor
 have r8:=r.data.wronskian
 have r9:=r.data.plane
 have r10:=r.data.plane_upper
 have r11:=r.data.determinant
 have r12:=r.data.companion
 have r13:=r.data.source
 have ap:=r.data.second_source
 have aq:=r.data.denominator
 have r18:=r.data.second_factor
 have av:=r.data.second_wronskian
 have r20:=r.data.polar
 have r21:=r.data.polar_lower
 have r22:=r.data.leading_odd
 have r23:=r.data.quartic
 have r24:=r.data.fourth
 have r25:=r.data.second_companion
 have r26:=r.data.parity37
 have r27:=r.g0
 have r28:=r.g1
 have r29:=r.node
 have al:=r.par
 have r31:=r.s0
 have ak:=r.ke
 have r33:=r.boost
 have aA:=r.h0
 have r35:=r.hc
 have aB:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,aw,r46,r47,dy⟩:=r.ze rfl
 obtain ⟨J,W,je,we,op⟩:=loc_old r.raw rfl
 simp only[Tag.route,Route.point] at op
 obtain ⟨previous,Ext,old₁,old₂⟩:=pr.2 rfl
 obtain ⟨pa,pc⟩:=old₁ true
 obtain ⟨pb,pd⟩:=old₁ false
 simp only[Tag.route,score,ufZ,ite_true,ite_false,Bool.false_eq_true] at pa pb pc pd
 have pe:=old₂ (by simp[Tag.route])
 simp only[Tag.route,uey] at pe
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨⟨na,nb,nc,nd,ne,nf⟩,⟨ng,nh,ni,nj,nk⟩,nl⟩:=he
 subst zd
 have am:=K0y r pr ao
 obtain ⟨x₀,y₀,u₀,z₀,hx,hy,hu,hz,det⟩:=ao
 rw[show x₀=xr by omega,show y₀=yr by omega,show u₀=uu by omega,show z₀=zz by omega] at det
 simp only[ujk,Bool.false_eq_true,if_false,if_true] at det
 obtain ⟨a₀,a₁,a₂,a₃⟩:=det
 refine aj (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (w:=w) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (rA:=((-yy+g)%4)) (rB:=((xr+uu)%4)) (rD:=((R-T+xr+uu)%4)) (rE:=((xr)%4)) (rF:=((yr)%4)) (fee:=fee) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear*-r0;omega
 ·clear*-r3;omega
 ·clear*-r0;omega
 ·clear*-r0;omega
 ·clear*-aA;omega
 ·clear*-r35;omega
 ·clear*-hh;omega
 ·clear*-r5;omega
 ·clear*-r5;omega
 ·clear*-;omega
 ·clear*-;omega
 ·clear*-r9;omega
 ·clear*-r10 r8;omega
 ·clear*-r11;omega
 ·clear*-ap r18;omega
 ·clear*-ap r18;omega
 ·clear*-r18 r44 r6 r7;omega
 ·clear*-r27;omega
 ·clear*-aq;omega
 ·clear*-red;omega
 ·clear*-aw;omega
 ·clear*-r47;omega
 ·clear*-aB;omega
 ·clear*-r10 r12 r8 r9;omega
 ·clear*-r18 av r41 r43 r8;omega
 ·clear*-ex;omega
 ·clear*-ex;omega
 ·clear*-ey;omega
 ·clear*-ez;omega
 ·clear*-ez;omega
 ·clear*-ty;omega
 ·clear*-la;omega
 ·clear*-ex ey je op we;omega
 ·clear*-previous;omega
 ·clear*-pa;omega
 ·clear*-pb;omega
 ·clear*-pc;omega
 ·clear*-pe;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex nc;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-na nb nc nd ne nf;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-eu ex ey ez je na nb nc nd ne nf op we;omega
 ·clear*-ex ey je na nb nc nd ne nf op we;omega
 ·clear*-r26 ak r0 r11;omega
 ·clear*-r0 r7 r6 r5 r13;omega
 ·clear*-;omega
 ·clear*-r0;omega
 ·clear*-r3 r0;omega
 ·clear*-r33 r0 r3 r5 r11;omega
 ·clear*-ak al r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-ak al r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-ak al r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-ak al r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-ak al r18 na nb nc nd ne nf op we je ex ey a₀ a₁ a₂ a₃;omega
 ·clear*-;omega
 ·clear*-r20 r8;omega
 ·clear*-am;omega
end ProximityPrize.SubmissionBinaryLower.ubQ.Cp60
end ProofsCompanionHaX69
