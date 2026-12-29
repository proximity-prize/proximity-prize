import ProximityPrize.SubmissionBinaryLower.P8Pay74x0
import ProximityPrize.SubmissionBinaryLower.P8Small74
import ProximityPrize.SubmissionBinaryLower.TSpill73
import ProximityPrize.SubmissionBinaryLower.TDich60
import ProximityPrize.SubmissionBinaryLower.ExtraLong74
import ProximityPrize.SubmissionBinaryLower.TOneMove73
import ProximityPrize.SubmissionBinaryLower.F3PayNo73
import ProximityPrize.SubmissionBinaryLower.F3PayYes73
import ProximityPrize.SubmissionBinaryLower.TLocalF2Nosingle73
import ProximityPrize.SubmissionBinaryLower.PureAt72
import ProximityPrize.SubmissionBinaryLower.MarkAt71
import ProximityPrize.SubmissionBinaryLower.TAsymJet70
import ProximityPrize.SubmissionBinaryLower.TU3lo70
import ProximityPrize.SubmissionBinaryLower.RatioStep70
import ProximityPrize.SubmissionBinaryLower.RatioPoint69
import ProximityPrize.SubmissionBinaryLower.Bypass69
import ProximityPrize.SubmissionBinaryLower.TMoveAt69
import ProximityPrize.SubmissionBinaryLower.AuxCaps70
import ProximityPrize.SubmissionBinaryLower.TLongCaps68
import ProximityPrize.SubmissionBinaryLower.TLongWide69
import ProximityPrize.SubmissionBinaryLower.TLongDeep69
import ProximityPrize.SubmissionBinaryLower.Mid72
import ProximityPrize.SubmissionBinaryLower.TZHLast70
import ProximityPrize.SubmissionBinaryLower.TMiddle69
import ProximityPrize.SubmissionBinaryLower.ThinSite69
import ProximityPrize.SubmissionBinaryLower.TZH4New66
import ProximityPrize.SubmissionBinaryLower.TZ5Log67
import ProximityPrize.SubmissionBinaryLower.JointPair69
import ProximityPrize.SubmissionBinaryLower.TU3hi70
import ProximityPrize.SubmissionBinaryLower.TLocalThin369
import ProximityPrize.SubmissionBinaryLower.EvenCuts47
import ProximityPrize.SubmissionBinaryLower.TerminalCompanion6407
set_option Elab.async false
set_option linter.all false
set_option linter.all false
open ProximityPrize.SubmissionBinaryLower.CutSumF
private abbrev _cqe47_0:_F:=(_le (_a (_s (_m 4 _v11) (_m 3 _v4)) _v0) (_s (_m 2 _v5) _v2))
private abbrev _cqe47_1:_F:=(_le (_s _v3 _v1) (_m 2 _v14))
private abbrev _cqe47_2:_F:=(_le (_m 2 _v14) (_s _v3 _v1))
private abbrev _cqe47_3:_F:=(_le _v6 (_a (_m 2 _v13) (_n 1)))
private abbrev _cqe47_4:_F:=(_le _v7 (_a (_m 8 _v12) (_n 4)))
private abbrev _cqe47_5:_F:=(_al (_le (_s (_a _v6 (_m 2 _v7)) (_m 2 _v2)) _v5) (_le (_s _v3 (_m 2 _v2)) (_m 2 _v5)))
private abbrev _cqe47_6:_F:=(_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 162000009 _v4)) (_m 30548997 _v0)) (_m (-149454771) _v11)) (_m 72998221 _v5)) (_m 54000008 _v3)) (_m 18998218 _v1)) (_m (-16003566) _v2)) (_m (-72998215) _v7)) (_m 13008915 (_m 2 _v13))) (_m 72998217 _v10)) (_m 16003566 (_m 8 _v12))) (_m 45016047 _v1)) (_n 0))
set_option maxHeartbeats 35000000
set_option maxRecDepth 8000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
variable {i b v k r e w g a z u n D ht tw height h c y:ℤ}
theorem R75x77 (ft:Frame 2 0 i b v k r e w g a z u n D) (mid:Middle69 i v k r e w g a):
 0 ≤ (162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(a-a%2)+(72998217)*D+(16003566)*(g-g%8)+(45016047)*(if 0<g then e else 0):=by
 obtain ⟨⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩,an,zn,gd,zd,ord,lo,cs⟩:=ft
 obtain ⟨sh,mth,msm,ml⟩:=mid
 norm_num at cs ord gd zd

 by_contra! bad
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,far|near|high⟩
 ·have mt:=mth g0
  have mz:¬(r=1 ∧ w=1):=fun p=>msm g0 p.1 p.2
  have U:0 ≤ i:=by clear * - ii;omega
  have A:0 ≤ b:=by clear * - bn;omega
  have y:i+v ≤ 1:=by clear * - iv;omega
  have W:0 ≤ e:=by clear * - en;omega
  have Uf:e ≤ 1:=by clear * - eu;omega
  have Un:0 ≤ r:=by clear * - rn;omega
  have Uo:0 ≤ k+i:=by clear * - ki;omega
  have B:4*v-3*i+b ≤ 2*k-w:=by clear * - so;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er;omega
  have P:0 ≤ a:=by clear * - an;omega
  have V:1*(u-z) ≤ k-r+w ∧ k-r+w ≤ 1*(u-z):=by clear * - ord zd;omega
  have d:-1 ≤ D:=by clear * - lo;omega
  have Ua:2*((u-z)/2)-(u-z) ≤ D:=by clear * - lo zd;omega
  have t:2*((u-z)/2) ≤ (u-z) ∧ (u-z) ≤ 2*((u-z)/2)+1:=by clear * - ii zd;omega
  have Ug:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k:=by clear * - sh;omega
  have f:0 ≤ g ∧ g ≤ 0:=by clear * - g0;omega
  have m:w ≤ r+i:=by clear * - wi;omega
  have S:v ≤ 0 ∨ 2 ≤ r ∧ w ≤ 0:=by clear * - z3 vn ii iv;omega
  have L:r-k-w ≤ 1*D ∨ k-r+w ≤ 1*D:=by clear * - zl;omega
  have q:r ≤ 0 ∨ 2 ≤ r ∨ w ≤ 0 ∨ 2 ≤ w:=by clear * - mz;omega
  have s:8*(g/8) ≤ g ∧ g ≤ 8*(g/8)+4:=by clear * - gd;omega
  have H:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1:=by clear * - an;omega
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*0 ≤ 0:=by clear * - bad g0;simp only [g0,lt_self_iff_false,if_false] at bad;omega
  exact _go 36 (_B 9 (_B 4 (_B 2 (_B 1 (_L b) (_L e)) (_B 3 (_L w) (_L r))) (_B 6 (_B 5 (_L i) (_L k)) (_B 7 (_L a) (_B 8 (_L g) (_L u))))) (_B 13 (_B 11 (_B 10 (_L z) (_L D)) (_B 12 (_L v) (_L (g/8)))) (_B 15 (_B 14 (_L (a/2)) (_L ((r-e)/2))) (_B 16 (_L (0:ℤ)) (_B 17 (_L (0:ℤ)) (_L ((u-z)/2))))))) (_B 17 (_B 8 (_B 4 (_B 2 (_B 1 (_L (_p _v0)) (_L _cqe47_0)) (_B 3 (_L _cqe47_1) (_L _cqe47_2))) (_B 6 (_B 5 (_L (_le (_m 2 _v13) _v6)) (_L _cqe47_3)) (_B 7 (_L (_al (_le (_s (_s _v3 _v5) _v2) (_m 1 _v10)) (_le (_a (_s _v5 _v3) _v2) (_m 1 _v10)))) (_L (_p _v6))))) (_B 12 (_B 10 (_B 9 (_L (_le (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_a (_n 1) (_m 162000009 _v4)) (_m 30548997 _v0)) (_m (-149454771) _v11)) (_m 72998221 _v5)) (_m 54000008 _v3)) (_m 18998218 _v1)) (_m (-16003566) _v2)) (_m (-72998215) _v7)) (_m 13008915 (_m 2 _v13))) (_m 72998217 _v10)) (_m 16003566 (_m 8 _v12))) (_m 45016047 (_n 0))) (_n 0))) (_L (_al (_le _v11 (_n 0)) (_bo (_le (_n 2) _v3) (_le _v2 (_n 0)))))) (_B 11 (_L (_p _v4)) (_L (_le (_s (_m 2 _v17) (_s _v8 _v9)) _v10)))) (_B 14 (_B 13 (_L (_le _v1 (_n 1))) (_L _cqe47_5)) (_B 15 (_L (_p _v3)) (_B 16 (_L (_p (_a _v5 _v4))) (_L (_le (_m 1 (_s _v8 _v9)) (_a (_s _v5 _v3) _v2)))))))) (_B 25 (_B 21 (_B 19 (_B 18 (_L (_le (_a (_s _v5 _v3) _v2) (_m 1 (_s _v8 _v9)))) (_L (_p _v1))) (_B 20 (_L (_le (_n (-1)) _v10)) (_L (_p _v7)))) (_B 23 (_B 22 (_L (_le _v7 (_n 0))) (_L (_le _v2 (_a _v3 _v4)))) (_B 24 (_L (_al (_le _v3 (_n 0)) (_al (_le (_n 2) _v3) (_al (_le _v2 (_n 0)) (_le (_n 2) _v2))))) (_L (_le (_m 8 _v12) _v7))))) (_B 29 (_B 27 (_B 26 (_L _cqe47_4) (_L (_le (_m 2 _v17) (_s _v8 _v9)))) (_B 28 (_L (_le (_s _v8 _v9) (_a (_m 2 _v17) (_n 1)))) (_L (_le (_a _v4 _v11) (_n 1))))) (_B 31 (_B 30 (_L _0) (_L _0)) (_B 32 (_L _0) (_B 33 (_L _0) (_L _0))))))) (_J 13 (_J 6 (_C 12 (-1) (_V 3 0x1190114081d) (_C 13 (-1) (_V 3 0x1050107021e) (_C 11 0 (_V 13 0x243c792123804878f2849201080459dd49121815383cfc4960459dd3f12541034101c074890144800459dd4a122823a1fecc49f018d002612781e863dc049d) (_J 9 (_Z 31 9) (_V 12 0x2010121e3ca124823a1feac49c01080459dd49121815383cd44a00791d6d112241167751c49501d2240712004a41b0b848a018d002612781e863dc049d))))) (_C 12 (-1) (_V 3 0x1190114081d) (_C 17 (-1) (_C 14 0 (_C 13 (-1) (_V 3 0x10501070220) (_V 16 0x11d0ff6612042df2a3a448f080822ceea48121828bdc138494167f2d431235206d204459fcb50c487090f1e50120881887e384800c4fbd2d122831a004c04a0121e3ca0127e4078f431ee0049d)) (_V 14 0x269fb22048115c1529a124817ab317c49c050803e0805f121443797e04495027179711234570549b44930651f9d0121c405f7ea048312c2a0a1120064ea95d048a202fbf50127c989f34c049d)) (_C 14 0 (_J 23 (_C 17 0 (_C 13 (-1) (_V 3 0x10501070221) (_V 15 0x11d0ff6612041bd4670448f090f1e5012482020791d6d10486012051fe125047de786c48d04878f04122c121e3c1049011f79e1b121c81887e3848010d74c55122831a004c04a1090f1e081278f431ee0049d)) (_V 15 0x54e0f3b12043065982448e0365ab5e1248160508b449c030802538039121434365f6c4860d0d97d512543dfc453049a0f7f114c1240094e00e44870ac47b4a12004a3b685c48a1efe229812805b92b94049d)) (_J 23 (_V 4 0x10c01170102021f) (_J 23 (_C 13 (-1) (_V 3 0x10501070220) (_V 15 0x11d0ff6612041bd4670448f090f1e5012482020791d6d10486012051fe125047de786c48d04878f04122c121e3c1049011f79e1b121c81887e3848010d74c55122831a004c04a0090f1e081278f431ee0049d)) (_V 14 0x9dcb1a612045f25068848f2d120517b7e7127014200f82017c4851ad90a6d125c570549b448615c1526312540f82017c48705a972c512084bdd96fc4800b52e58a127c989f34c049d)))) (_V 16 0x15383cec4810f7f11671248160508b449c030802538039121415383cd44860d0d97d512541efe229848b07bf88a61240094e00e44870c196609120c2b11ed28480128eda17122860cb304849f0f7f114c12785b92b94049d))))) (_J 6 (_C 12 (-1) (_V 3 0x1190114081d) (_C 13 (-1) (_V 3 0x1050107021e) (_C 11 0 (_V 12 0x2010243c79c123804878f2849201080459dd49121815383cd44960459dd4712540748901c4800459dd4e122823a1feac49f018d002612781e863dc049d) (_J 9 (_Z 31 9) (_V 12 0x2010121e3ca124823a1feac49c01080459dd49121815383cd44a00791d6d112241167751c49501d2240712004a41b0b848a018d002612781e863dc049d))))) (_C 12 (-1) (_V 3 0x1190114081d) (_C 17 (-1) (_V 15 0x54e0f3b12040d96ad784920581422d12700c20094e00e44850d0d97db121834365f544950c196609123422ceeb1849b08b3bac61244094e00e44870ac47b4a12004a3b685c48a1167758c12785b92b94049d) (_C 13 (-1) (_V 3 0x1050107021f) (_C 11 0 (_V 12 0x15383cec4810459dd6312380d96ad7849203080d0d97db121834365f5449507bf88a612342b11ed284800d0d97ea1228160508b44a004a70072127c5b92b94049d) (_J 9 (_Z 32 9) (_V 14 0x15383cec4810365ab5e1248160508b449c0308054e0f351218306598244890d0d97d512541efe229848b07bf88a612402b11ed28480128eda171228129c01c849f0f7f114c12785b92b94049d)))))))) 29 ⟨⟨⟨⟨⟨A,B⟩,⟨C.1,C.2⟩⟩,⟨⟨H.1,H.2⟩,⟨L,P⟩⟩⟩,⟨⟨⟨Q,S⟩,⟨U,Ua⟩⟩,⟨⟨Uf,Ug⟩,⟨Un,⟨Uo,V.1⟩⟩⟩⟩⟩,⟨⟨⟨⟨V.2,W⟩,⟨d,f.1⟩⟩,⟨⟨f.2,m⟩,⟨q,s.1⟩⟩⟩,⟨⟨⟨s.2,t.1⟩,⟨t.2,y⟩⟩,⟨⟨_r0,_r0⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g:=by omega
  have U:0 ≤ i:=by clear * - ii;omega
  have A:0 ≤ b:=by clear * - bn;omega
  have Uq:b ≤ i:=by clear * - bi;omega
  have j:0 ≤ v:=by clear * - vn;omega
  have y:i+v ≤ 1:=by clear * - iv;omega
  have W:0 ≤ e:=by clear * - en;omega
  have Uf:e ≤ 1:=by clear * - eu;omega
  have Un:0 ≤ r:=by clear * - rn;omega
  have Uo:0 ≤ k+i:=by clear * - ki;omega
  have B:4*v-3*i+b ≤ 2*k-w:=by clear * - so;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er;omega
  have P:0 ≤ a:=by clear * - an;omega
  have Ub:0 ≤ z:=by clear * - zn;omega
  have Ur:z ≤ 4*(z/4) ∧ 4*(z/4) ≤ z:=by clear * - zd;omega
  have V:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u:=by clear * - ord;omega
  have d:-1 ≤ D:=by clear * - lo;omega
  have Ua:2*(u/2)-u ≤ D:=by clear * - lo;omega
  have t:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1:=by clear * - ii;omega
  have Ug:a+2*g-2*w ≤ k ∨ r-2*w ≤ 2*k:=by clear * - sh;omega
  have f:4 ≤ g:=by clear * - ge gd;omega
  have m:4*(g/4) ≤ g ∧ g ≤ 4*(g/4):=by clear * - gd;omega
  have Uc:0 ≤ z ∧ z ≤ 0:=by clear * - zz;omega
  have S:v ≤ e:=by clear * - ve ii iv en;omega
  have E:g ≤ r:=by clear * - far;omega
  have L:2*g ≤ w+r ∨ 2*g-i ≤ r:=by clear * - far;omega
  have q:w ≤ r+i ∨ w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - far;omega
  have s:w ≤ 2*r+i:=by clear * - far;omega
  have H:8*(g/8) ≤ g ∧ g ≤ 8*(g/8)+4:=by clear * - gd;omega
  have Q:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1:=by clear * - an;omega
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e ≤ 0:=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 35 (_B 9 (_B 4 (_B 2 (_B 1 (_L b) (_L e)) (_B 3 (_L w) (_L r))) (_B 6 (_B 5 (_L i) (_L k)) (_B 7 (_L a) (_B 8 (_L g) (_L u))))) (_B 14 (_B 11 (_B 10 (_L z) (_L D)) (_B 12 (_L v) (_B 13 (_L (g/8)) (_L (a/2))))) (_B 16 (_B 15 (_L ((r-e)/2)) (_L (u/2))) (_B 17 (_L (g/4)) (_B 18 (_L (0:ℤ)) (_L (z/4))))))) (_B 24 (_B 12 (_B 6 (_B 3 (_B 1 (_L (_p _v0)) (_B 2 (_L _cqe47_0) (_L _cqe47_1))) (_B 4 (_L _cqe47_2) (_B 5 (_L (_le _v7 _v3)) (_L (_le (_m 8 _v12) _v7))))) (_B 9 (_B 7 (_L _cqe47_4) (_B 8 (_L (_al (_le (_m 2 _v7) (_a _v2 _v3)) (_le (_s (_m 2 _v7) _v4) _v3))) (_L (_p _v6)))) (_B 10 (_L (_le (_m 2 _v13) _v6)) (_B 11 (_L _cqe47_3) (_L (_le _v11 _v1)))))) (_B 18 (_B 15 (_B 13 (_L (_p _v4)) (_B 14 (_L (_le (_s (_m 2 _v15) _v8) _v10)) (_L (_p _v9)))) (_B 16 (_L (_p _v9)) (_B 17 (_L (_le _v9 (_n 0))) (_L (_le _v1 (_n 1)))))) (_B 21 (_B 19 (_L _cqe47_5) (_B 20 (_L (_p _v3)) (_L (_p (_a _v5 _v4))))) (_B 22 (_L (_le _v0 _v4)) (_B 23 (_L (_le _v9 (_m 4 _v18))) (_L (_le (_m 4 _v18) _v9))))))) (_B 36 (_B 30 (_B 27 (_B 25 (_L (_le (_m 1 _v8) (_a (_s (_a _v9 _v5) _v3) _v2))) (_B 26 (_L (_le (_a (_s (_a _v9 _v5) _v3) _v2) (_m 1 _v8))) (_L (_p _v1)))) (_B 28 (_L (_le (_n (-1)) _v10)) (_B 29 (_L (_le (_n 4) _v7)) (_L (_p _v11))))) (_B 33 (_B 31 (_L (_le (_m 4 _v16) _v7)) (_B 32 (_L (_le _v7 (_m 4 _v16))) (_L _cqe47_6))) (_B 34 (_L (_al (_le _v2 (_a _v3 _v4)) (_bo (_le _v2 (_s (_a (_m 2 _v7) _v6) _v3)) (_le (_s (_a (_m 2 _v7) _v6) _v3) _v2)))) (_B 35 (_L (_le _v2 (_a (_m 2 _v3) _v4))) (_L (_le (_m 2 _v15) _v8)))))) (_B 42 (_B 39 (_B 37 (_L (_le _v8 (_a (_m 2 _v15) (_n 1)))) (_B 38 (_L (_le (_a _v4 _v11) (_n 1))) (_L _0))) (_B 40 (_L _0) (_B 41 (_L _0) (_L _0)))) (_B 45 (_B 43 (_L _0) (_B 44 (_L _0) (_L _0))) (_B 46 (_L _0) (_B 47 (_L _0) (_L _0))))))) (_J 18 (_J 7 (_C 15 1 (_C 14 2 (_C 13 (-1) (_V 3 0x10a01080228) (_C 15 0 (_C 1 0 (_C 4 0 (_V 13 0x101041d0307061c02240219020e05020100032b052a04290a27) (_C 5 0 (_V 8 0x20106250e1d021c011201080200052c) (_V 16 0x483d0c7b83860365ab59121023a1fecc48bf431ee0e901167752449bf431ee0e67d0c7b838e0121e3bf12080748901448009a7ec8912ac18e66ee44aa01e863dc12a4063400984a80243c77e129c15383cec4ac))) (_V 15 0xcdfe610120414801bd4670449d04c4f9a61218306598244870736735512700ff9e67c4a415c1526d126c0ff9e67c49903fe799f123857ea68a448009a7ec7d12304c4f9a744aa07fcf33e12a41f0402f84a8)) (_J 33 (_C 16 1 (_C 14 1 (_V 5 0x1110104011c0102022b) (_C 11 0 (_V 16 0x2010120f431ee0e1815383cd44a10365ab5912100abb8ff048b0459dd4912401167752448d0459dd49126004878ef448201d2240712001167753848c08b3ba9212a4063400984a80243c77a129c18e66ebc4ac) (_V 17 0x54e0f3b12040c800b725728486178bbd34122c09c5e5c44900a31020b127c09c5e5c448d0a9c1e6a126c09c5e5c44980c196609120c2b11ed284800d0d97ea1230a31020b04aa04e2f2e212a4129c01c84a8120a7b0712b060cb30484ab))) (_V 6 0x1110104011e0102042a0227)) (_C 10 (-1) (_C 5 2 (_C 4 0 (_V 12 0x101041d01040110011c010d01180100012b0229032d032c) (_V 16 0x121e3ca048102d714b212680c80094e00e448a02dc95ca1218094e00e44a10ff9e6681210226d09e448b03fe7997124004878fac49c03fe79971234243c791049b03fe7997126027f7ecdc48007fcf32e12a43d84608c4ad)) (_C 14 1 (_V 5 0x1110104011c0102022d) (_C 16 1 (_C 11 0 (_V 16 0x483d0c7b83860365ab5912100abb8fe848bf431ee0e901167752449bf431ee0e67d0c7b838e0121e3bf12080748901448009a7ec891230063400984a80243c77e129c07a18f704a606399bb912bc15383cec4ac) (_V 17 0x54e0f3b12040c800b725728486178bbd34122c09c5e5c44900a31020b127c09c5e5c448d0a9c1e6a126c09c5e5c44980c196609120c2b11ed284800d0d97ea1230138bcb884a904a7007212a04829ec1c4af28c4082c12b860cb30484ad)) (_V 6 0x1110104011e01020227042e)))) (_V 12 0x11677534481073805401268088007a18f7048602717971121c0ff9e67c484698a320e2c0858573c49c07fe25571200190904ac48c08b3ba9212ac0c6801304a8))))) (_C 16 1 (_V 15 0x9a7ec8812047503e79849a052003e0805f12281313e69848605eacc5f122c3065976c49f027179711248570549b449b0651f9d01220405f7ea048312c2a0a112004d3f645448c3065976c12a080befd404a7) (_V 17 0xcdfe61012044c4f9a7449a052003e0805f12281bd4670449d04c4f9a61218306598244870736735512780ff9e67c4a415c1526d126c0ff9e67c49903fe799f12380f82017c48815fa9a291200269fb1f448c1cd9cd5412a01ff3ccf84a6))) (_J 33 (_V 16 0x90f1df8481012051fc124408800634009848a01e863dc12181cd9cd544a10365ab59121c230785b848b042c2b9e124010b0ae7848d04878ef4126c10b0ae78498018d0026122017a03e20480054e0f43123021615cf04a6) (_C 13 0 (_C 14 1 (_V 5 0x1110104011c01020229) (_V 17 0x6399bb9120414801f65e3f048a04c4f9a612181f65e3f04a120af4ab512104e903e6c48b094e1b0f124025386c3c48d0c73375e126c25386c3c4989028fe0e0c3d513f484801d9acb821230048147f04a907f1f13a12a04a70d8784a6)) (_V 13 0x7fcf32e12a009c5e5c44a7022002717971122407a18f7048603fe799f1211a628c838b021615cf127022ceea4849b0459dd4d12041ce0150049a07fe25571200190904ac48c)))) (_V 13 0x9a7ec88120434a468f849a052003e0805f12281313e6984861017dfa8121c17ab317c48b14165975127009c5e5c449215c1526d126c1947e74048812c2a0a112000cdfe5b448c)) (_J 7 (_C 15 1 (_C 14 2 (_C 13 (-1) (_V 3 0x10a01080228) (_J 33 (_C 15 0 (_C 1 0 (_C 4 0 (_V 13 0x101041d0307061c02240219020e05020100052a04290a27032b) (_C 15 (-1) (_V 13 0x1010325071d0307061c02240219020e05020100052a0a27042c) (_C 10 (-1) (_C 5 0 (_V 12 0x1010325071d01040110011c010d01180100032e012d022c) (_V 16 0x18e66ee44a50120f431ee0e180d96ad6448402aee3fa122fd0c7b83a40459dd49126fd0c7b8399f431ee0e3804878efc48201d22405120007a18f704a9018d002612a0090f1df84a7054e0f3b12b83f8621084ab)) (_V 12 0x11677534481073805401268088007a18f7048602717971121c0ff9e67c484698a320e2c0858573c49c07fe255712000c6801304a808b3ba9212b4190904ac4ab)))) (_V 15 0xcdfe610120414801bd4670449d04c4f9a61218306598244870736735512700ff9e67c4a415c1526d126c0ff9e67c49903fe799f123857ea68a448009a7ec7d12304c4f9a744aa07fcf33e12a41f0402f84a8)) (_C 14 1 (_V 5 0x1110104011c0102022a) (_C 11 0 (_V 16 0x401022001e863dc12183807270c4a10365ab59121c15771fe048b08b3ba92124022ceea4848d08b3ba921260090f1de848203a4480e120015383d0c48c1167752412a40c6801304a804878ef4129c31ccdd784ab) (_V 16 0x12ad0d14481022001e863dc12180d96ad644870a090b39122e8b2fc03a408b3ba92126e8b2fc0399a2cbf00e38099def1c483084f8b4f120015383d0c48c04cef78e12a80c6801304a8014597e012982b94639c4ab)))) (_C 5 2 (_C 15 0 (_C 1 0 (_C 4 0 (_V 13 0x101041d0307061c02240219020e05020100042b0a27032d052c) (_C 5 0 (_V 10 0x1010325071d0107021c010201000227022e012c) (_V 16 0x18e66ee44a50120f431ee0e180d96ad6448402aee3fa122fd0c7b83a40459dd49126fd0c7b8399f431ee0e3804878efc48201d22405120007a18f704ab018d002612a0090f1df84a7054e0f3b12b83f8621084ad))) (_V 15 0xcdfe610120414801bd4670449d04c4f9a61218306598244870736735512700ff9e67c4a415c1526d126c0ff9e67c49903fe799f123857ea68a448009a7ec7d12301ff3ccf84ab07c100be12a04c4f9a744ac)) (_C 4 0 (_V 15 0x54e0f3712040f431ee449a01200c4fbd291277d0c7b83860791d6d1121011677524490042c2b7812701167752448d0459dd4912601c80ccf048008b3ba9212ac2a7079a84aa018d002612a0190904704ac) (_V 16 0x121e3ca048102d714b212680c80094e00e448a02dc95ca1218094e00e44a10ff9e6681210226d09e448b03fe7997124004878fac49c03fe79971234243c791049b03fe7997126027f7ecdc48007fcf32e12ac3d84608c4ac))) (_C 16 1 (_C 14 1 (_V 5 0x1110104011c0102022c) (_C 11 0 (_V 16 0x483d0c7b83860365ab5912100abb8fe848bf431ee0e901167752449bf431ee0e67d0c7b838e0121e3bf12080748901448009a7ec89123015383cec4aa018d002612a0090f1df84a701e863dc129818e66ee44ad) (_V 14 0x11677534481022001e863dc121809c5e5c44870ba00911122c07a18f4049f08b3ba92126c0ff9e67c48307fe25571200190904ac48c07a18f4012ac0c6801304a80b367edf12b41ff3ccf84ac))) (_V 6 0x1110104011e0102042b0227))))) (_C 16 1 (_C 15 (-2) (_C 13 (-1) (_V 3 0x10a0108022a) (_V 16 0x12ad0d144810a090b39126808837036b839d01e863dc12180d96ad64487a2cbf00e9022ceea4849ba2cbf00e668b2fc038e02677bc7120c213e2d3c480054e0f4312300c6801304aa014597e012a4133bde384a7)) (_V 18 0x15383cec481120a7b0712680c80094e00e448a02dc95ca1218160508b448b02717971124028c4082c49f0271797112342a7079a849b027179711260094e00e44880c196609120c2b11ed284800d0d97ea1230138bcb884a928c4082c12a060cb30484a7)) (_V 17 0xcdfe61012044c4f9a7449a052003e0805f12281bd4670449d04c4f9a61218306598244870736735512780ff9e67c4a415c1526d126c0ff9e67c49903fe799f12380f82017c48815fa9a291200269fb1f448c1cd9cd5412a01ff3ccf84a6))) (_J 33 (_V 16 0x90f1df8481012051fc124408800634009848a01e863dc12181cd9cd544a10365ab59121c230785b848b042c2b9e124010b0ae7848d04878ef4126c10b0ae78498018d0026122017a03e20480054e0f43123021615cf04a6) (_C 13 0 (_C 14 1 (_V 5 0x1110104011c01020229) (_V 17 0x6399bb9120414801f65e3f048a04c4f9a612181f65e3f04a120af4ab512104e903e6c48b094e1b0f124025386c3c48d0c73375e126c25386c3c4989028fe0e0c3d513f484801d9acb821230048147f04a907f1f13a12a04a70d8784a6)) (_V 13 0x7fcf32e12a009c5e5c44a7022002717971122407a18f7048603fe799f1211a628c838b021615cf127022ceea4849b0459dd4d12041ce0150049a07fe25571200190904ac48c)))) (_V 13 0xa9c1e7612042f88a7f049a062004a70072122816e4ae5048615c152a1121c2c0a116848b1720a12c127009c5e5c44921a1b2fb6126c129c01c84881588f6941200116774cc48c))) 38 ⟨⟨⟨⟨⟨A,⟨B,C.1⟩⟩,⟨C.2,⟨E,H.1⟩⟩⟩,⟨⟨H.2,⟨L,P⟩⟩,⟨Q.1,⟨Q.2,S⟩⟩⟩⟩,⟨⟨⟨U,⟨Ua,Ub⟩⟩,⟨Uc.1,⟨Uc.2,Uf⟩⟩⟩,⟨⟨Ug,⟨Un,Uo⟩⟩,⟨Uq,⟨Ur.1,Ur.2⟩⟩⟩⟩⟩,⟨⟨⟨⟨V.1,⟨V.2,W⟩⟩,⟨d,⟨f,j⟩⟩⟩,⟨⟨m.1,⟨m.2,o⟩⟩,⟨q,⟨s,t.1⟩⟩⟩⟩,⟨⟨⟨t.2,⟨y,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g:=by omega
  have U:0 ≤ i:=by clear * - ii;omega
  have A:0 ≤ b:=by clear * - bn;omega
  have j:0 ≤ v:=by clear * - vn;omega
  have y:i+v ≤ 1:=by clear * - iv;omega
  have W:0 ≤ e:=by clear * - en;omega
  have B:4*v-3*i+b ≤ 2*k-w:=by clear * - so;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er;omega
  have P:0 ≤ a:=by clear * - an;omega
  have V:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u:=by clear * - ord;omega
  have Ua:2*(u/2)-u ≤ D:=by clear * - lo;omega
  have t:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1:=by clear * - ii;omega
  have f:4 ≤ g:=by clear * - ge gd;omega
  have m:4*(g/4) ≤ g ∧ g ≤ 4*(g/4):=by clear * - gd;omega
  have Uc:0 ≤ z ∧ z ≤ 0:=by clear * - zz;omega
  have S:v ≤ e:=by clear * - ve ii iv en;omega
  have E:k ≤ r-w ∧ r-w ≤ k:=by clear * - near;omega
  have L:g-1*D ≤ r+i:=by clear * - near;omega
  have q:u ≤ 0 ∧ 0 ≤ u ∧ 1 ≤ n:=by clear * - near;omega
  have s:a+2*g-w-r ≤ 1*n ∨ 2*g-r-i ≤ 2*n:=by clear * - near;omega
  have H:8*(g/8) ≤ g ∧ g ≤ 8*(g/8)+4:=by clear * - gd;omega
  have Q:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1:=by clear * - an;omega
  have o:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e ≤ 0:=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  exact _go 36 (_B 10 (_B 5 (_B 2 (_B 1 (_L b) (_L e)) (_B 3 (_L w) (_B 4 (_L r) (_L i)))) (_B 7 (_B 6 (_L k) (_L a)) (_B 8 (_L g) (_B 9 (_L u) (_L z))))) (_B 15 (_B 12 (_B 11 (_L D) (_L v)) (_B 13 (_L (g/8)) (_B 14 (_L (a/2)) (_L ((r-e)/2))))) (_B 17 (_B 16 (_L (u/2)) (_L (g/4))) (_B 18 (_L (0:ℤ)) (_B 19 (_L (0:ℤ)) (_L n)))))) (_B 20 (_B 10 (_B 5 (_B 2 (_B 1 (_L (_p _v0)) (_L _cqe47_0)) (_B 3 (_L _cqe47_1) (_B 4 (_L _cqe47_2) (_L (_le _v5 (_s _v3 _v2)))))) (_B 7 (_B 6 (_L (_le (_s _v3 _v2) _v5)) (_L (_le (_m 8 _v12) _v7))) (_B 8 (_L _cqe47_4) (_B 9 (_L (_le (_s _v7 (_m 1 _v10)) (_a _v3 _v4))) (_L (_p _v6)))))) (_B 15 (_B 12 (_B 11 (_L (_le (_m 2 _v13) _v6)) (_L _cqe47_3)) (_B 13 (_L (_le _v11 _v1)) (_B 14 (_L (_p _v4)) (_L (_le (_s (_m 2 _v15) _v8) _v10))))) (_B 17 (_B 16 (_L (_p _v9)) (_L (_le _v9 (_n 0)))) (_B 18 (_L (_le (_m 1 _v8) (_a (_s (_a _v9 _v5) _v3) _v2))) (_B 19 (_L (_le (_a (_s (_a _v9 _v5) _v3) _v2) (_m 1 _v8))) (_L (_p _v1))))))) (_B 30 (_B 25 (_B 22 (_B 21 (_L (_le (_n 4) _v7)) (_L (_p _v11))) (_B 23 (_L (_le (_m 4 _v16) _v7)) (_B 24 (_L (_le _v7 (_m 4 _v16))) (_L _cqe47_6)))) (_B 27 (_B 26 (_L (_le _v8 (_n 0))) (_L (_p _v8))) (_B 28 (_L (_le (_n 1) _v19)) (_B 29 (_L (_al (_le (_s (_s (_a _v6 (_m 2 _v7)) _v2) _v3) (_m 1 _v19)) (_le (_s (_s (_m 2 _v7) _v3) _v4) (_m 2 _v19)))) (_L (_le (_m 2 _v15) _v8)))))) (_B 35 (_B 32 (_B 31 (_L (_le _v8 (_a (_m 2 _v15) (_n 1)))) (_L (_le (_a _v4 _v11) (_n 1)))) (_B 33 (_L _0) (_B 34 (_L _0) (_L _0)))) (_B 38 (_B 36 (_L _0) (_B 37 (_L _0) (_L _0))) (_B 39 (_L _0) (_B 40 (_L _0) (_L _0))))))) (_J 28 (_C 15 (-1) (_V 3 0x11a011e0220) (_C 13 (-1) (_V 3 0x10b01090221) (_C 14 0 (_V 13 0x15383cec48104fce32c124c0c600b7257284870d0d97db122009c5e5c44850581422d12300b725740494f431d20e082b11ed284800f0d01e863a41288129c01c84a1) (_C 19 5 (_C 5 1 (_C 5 0 (_C 14 1 (_C 4 0 (_V 9 0x10101130415010501030100032502220327) (_C 5 (-1) (_V 9 0x1010113031f071501050103010002220328) (_V 13 0x72dcda9127c0463d0c7b83870459dd491223d0c7b838401bab20a1233d0c7c0394021615af120807489014480042c2b5e1298063400984a1054e0f3b12a031ef73a44a7))) (_V 9 0x1010113031f071501050103010002260325)) (_C 14 1 (_C 11 0 (_V 13 0x118f431ee0e1c11677524488f431ee0e1006eac82848cf431f00e50085856bc48201d22405120015383d0048d042c2b5e129815383cec4a5018d002612841cb736a44a7) (_V 9 0x101031f0105010c01030100032402220827)) (_C 16 1 (_V 17 0x337f983120425322358493011803f766591257d0c7b8387021615b41264090f1e544900365ab59125c1167752448e0243c795124415ef0474483050a1d8812002bde08e84a60459dd4e1290063400984a108b3ba921280365ab5904a7) (_V 13 0x21615af12040f431ee4493f431cd0e7c0461902358395f431ee0e1c116775244880121e3c11217d0c7c039603e839b41203d0c7483a4018d002612840f431f004a7)))) (_C 14 1 (_V 13 0x72dcda9120414601313e69848715c1526d122009a3500c4850fd347db12301313e6c049403409ec212084122070848004fce34512341a04f6104a504fce32c12901f0402f84a1) (_C 16 1 (_V 16 0xb4fc180481051804c4f9a6121c570549b449901f10946121084eaf3fc48c10fc58bd125c570549b448e0e26d662120c2fba91e448027cbcd8d12350fc58bd04a61c4dacc412944829ec1c4a407c100be1284ae0a93684a0) (_V 15 0x54e0f3b120417c453f8493031802dc95ca121fd0c7483990c196609122009c5e5c44850581422d123007a18ff8496f431d20e382b11ed28480f431e10e341e863fe04a604a70072128407a18e904a0)))) (_C 5 0 (_C 14 1 (_C 11 0 (_C 4 0 (_V 9 0x10101130415010501030100032402220327) (_C 5 (-1) (_V 9 0x1010113031f071501050103010002220328) (_V 13 0x118f431ee0e1c11677524488f431ee0e1006eac82848cf431f00e50085856bc48201d2240512001cb736a44a6042c2b5e1294063400984a1054e0f3b12a015383d004a7))) (_V 9 0x101031f0105010c01030100082603240222)) (_V 9 0x1010113031f071501050103010002250324)) (_C 11 0 (_C 5 1 (_C 14 1 (_V 13 0x118f431ee0e1c11677524488f431ee0e1006eac82848cf431f00e50085856bc48201d22405120015383d0048d072dcda9129415383cec4a4018d0026128410b0ad784a7) (_C 16 1 (_V 17 0x337f983120425322358493011803f766591257d0c7b8387021615b41264090f1e544900365ab59125c1167752448e0243c795124415ef0474483050a1d881200116775384a6018d0026128422ceea484a00d96ad6412a02bde08e84a7) (_V 13 0x21615af12040f431ee4493f431cd0e7c0461902358395f431ee0e1c116775244880121e3c11217d0c7c039603e839b41203d0c7483a6018d002612840f431f004a8))) (_V 15 0x121e3bf12040463d0c7b8387c6801f0e640d96ad6448803d0c7b91230b6c744390f431f00e38b6c74439102f407c412000b7257cc48d01e863fe129a40a3f83a5018d0026128407a18f804a0)) (_V 15 0x54e0f3b12040c600b7257284870c196609122005f51e7c4850b72572b1233d0c74839001e863fe1253d0c74838ef431d20e442b11ed28480f431e10e3417c453f84a504a70072128407a18e904a0))))))) (_C 15 (-1) (_V 3 0x11a011e0220) (_C 13 (-1) (_V 3 0x10b01090221) (_C 14 0 (_V 13 0x15383cec48104fce32c124c0c600b7257284870d0d97db122009c5e5c44850581422d12300b725740494f431d20e082b11ed284800f0d01e863a41288129c01c84a1) (_C 5 0 (_C 14 1 (_C 11 0 (_C 4 0 (_V 9 0x10101130415010501030100032603230222) (_C 19 2 (_V 14 0x15383cec4810a7e254a127c0c6013f38c7449502dc95ca121c29f8956449c0d0d97db122009c5e5c448517d8e08212502dc95cac4820ac47b4a12005b92b9584a404a70072128453f12ac84a7) (_C 5 (-1) (_V 9 0x1010113031f071501050103010002220328) (_V 13 0x118f431ee0e1c11677524488f431ee0e1006eac82848cf431f00e50085856bc48201d22405120015383d004a6072dcda9129410b0ad784a4018d0026128415383cec4a8)))) (_V 9 0x101031f0105010c01030100082503230222)) (_V 9 0x1010113031f071501050103010002240323)) (_C 11 0 (_C 5 1 (_C 14 1 (_V 13 0x118f431ee0e1c11677524488f431ee0e1006eac82848cf431f00e50085856bc48201d22405120015383d0048d042c2b5e12981cb736a44a4054e0f3b128c063400984a1) (_C 16 1 (_V 17 0x337f983120425322358493011803f766591257d0c7b8387021615b41264090f1e544900365ab59125c1167752448e0243c795124415ef0474483050a1d8812002bde08e84a60459dd4e1294063400984a108b3ba921280365ab5904a7) (_V 13 0x21615af12040f431ee4493f431cd0e7c0461902358395f431ee0e1c116775244880121e3c11217d0c7c039603e839b41203d0c7483a5018d002612840f431f004a7))) (_V 15 0x121e3bf12040463d0c7b8387c6801f0e640d96ad6448803d0c7b91230b6c744390f431f00e38b6c74439102f407c412000b7257cc48d01e863fe129640a3f83a4018d0026128407a18f804a0)) (_V 15 0x54e0f3b12040c600b7257284870c196609122005f51e7c4850b72572b1233d0c74839001e863fe1253d0c74838ef431d20e442b11ed28480f431e10e3417c453f84a404a70072128407a18e904a0))))))) 32 ⟨⟨⟨⟨⟨A,B⟩,⟨C.1,⟨C.2,E.1⟩⟩⟩,⟨⟨E.2,H.1⟩,⟨H.2,⟨L,P⟩⟩⟩⟩,⟨⟨⟨Q.1,Q.2⟩,⟨S,⟨U,Ua⟩⟩⟩,⟨⟨Uc.1,Uc.2⟩,⟨V.1,⟨V.2,W⟩⟩⟩⟩⟩,⟨⟨⟨⟨f,j⟩,⟨m.1,⟨m.2,o⟩⟩⟩,⟨⟨q.1,q.2.1⟩,⟨q.2.2,⟨s,t.1⟩⟩⟩⟩,⟨⟨⟨t.2,y⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩,⟨⟨_r0,⟨_r0,_r0⟩⟩,⟨_r0,⟨_r0,_r0⟩⟩⟩⟩⟩⟩ (by decide +kernel)
 ·have gpos:0<g:=by omega
  have U:0 ≤ i:=by clear * - ii;omega
  have A:0 ≤ b:=by clear * - bn;omega
  have j:0 ≤ v:=by clear * - vn;omega
  have y:i+v ≤ 1:=by clear * - iv;omega
  have W:0 ≤ e:=by clear * - en;omega
  have Uf:e ≤ 1:=by clear * - eu;omega
  have B:4*v-3*i+b ≤ 2*k-w:=by clear * - so;omega
  have C:r-e ≤ 2*((r-e)/2) ∧ 2*((r-e)/2) ≤ r-e:=by clear * - er;omega
  have P:0 ≤ a:=by clear * - an;omega
  have Ub:0 ≤ z:=by clear * - zn;omega
  have V:1*u ≤ z+k-r+w ∧ z+k-r+w ≤ 1*u:=by clear * - ord;omega
  have d:-1 ≤ D:=by clear * - lo;omega
  have Ua:2*(u/2)-u ≤ D:=by clear * - lo;omega
  have t:2*(u/2) ≤ u ∧ u ≤ 2*(u/2)+1:=by clear * - ii;omega
  have f:4 ≤ g:=by clear * - ge gd;omega
  have m:4*(g/4) ≤ g ∧ g ≤ 4*(g/4):=by clear * - gd;omega
  have Uc:0 ≤ z ∧ z ≤ 0:=by clear * - zz;omega
  have S:v ≤ e:=by clear * - ve ii iv en;omega
  have E:w ≤ 2*g+a-r ∧ 2*g+a-r ≤ w:=by clear * - high;omega
  have L:w ≤ 2*r+i-4*v:=by clear * - high;omega
  have Up:5*w ≤ 4*g+4*r-2*e+5*i+2:=by clear * - high;omega
  have q:v ≤ 0 ∨ a ≤ 1 ∧ 1 ≤ a:=by clear * - high ii iv;omega
  have s:8*(g/8) ≤ g ∧ g ≤ 8*(g/8)+4:=by clear * - gd;omega
  have H:2*(a/2) ≤ a ∧ a ≤ 2*(a/2)+1:=by clear * - an;omega
  have Q:1+(162000009)*i+(30548997)*b+(-149454771)*v+(72998221)*k+(54000008)*r+(18998218)*e+(-16003566)*w+(-72998215)*g+(13008915)*(2*(a/2))+(72998217)*D+(16003566)*(8*(g/8))+(45016047)*e ≤ 0:=by clear * - bad gpos;simp only [if_pos gpos] at bad;omega
  obtain Uj|Uj:=lt_or_ge ((r-e)/2) 2
  ·obtain Ud|Ud:=lt_or_ge (u/2) 3
   ·obtain F|F:=lt_or_ge (a/2) 0
    ·linarith only[F,P,H]
    ·obtain O|O:=lt_or_ge e 1
     ·linarith only[Uj,O,C,P,f,E,L,j,y]
     ·obtain G|G:=lt_or_ge ((r-e)/2) 1
      ·linarith only[G,C,P,f,E,L,j,y,Uf]
      ·obtain K|K:=lt_or_ge k 3
       ·obtain M|M:=lt_or_ge (u/2) 2
        ·linarith only[Uj,F,O,M,A,C,P,Ub,V,d,t,f,E,s,j,Q,B]
        ·obtain N|N:=lt_or_ge (g/4) 2
         ·linarith only[F,O,G,K,M,N,A,C,V,d,Ua,m,Uc,s,j,Q,B]
         ·linarith only[Uj,Ud,N,A,C,P,Ub,V,t,m,E,j,y,Uf,B]
       ·obtain q|q:=q
        ·linarith only[Uj,Ud,F,O,K,U,A,C,P,Ub,V,d,t,E,q,s,Q]
        ·linarith only[Uj,Ud,K,C,Ub,V,t,f,E,q,Uf]
   ·linarith only[Uj,Ud,A,C,P,V,Ua,Uc,E,L,Up,s,H,j,Q,Uf,B]
  ·obtain Ud|Ud:=lt_or_ge (u/2) 2
   ·obtain F|F:=lt_or_ge (a/2) 0
    ·linarith only[F,P,H]
    ·obtain O|O:=lt_or_ge k 3
     ·obtain G|G:=lt_or_ge (u/2) 1
      ·obtain K|K:=lt_or_ge ((r-e)/2) 3
       ·obtain M|M:=lt_or_ge e 1
        ·obtain N|N:=lt_or_ge i 1
         ·linarith only[G,K,M,N,A,C,P,Ub,V,t,f,E,j,B]
         ·obtain T|T:=lt_or_ge k 1
          ·linarith only[T,K,M,A,C,P,f,E,j,y,B]
          ·linarith only[T,F,G,K,M,N,A,C,P,Ub,V,d,t,S,E,s,Q]
        ·linarith only[Uj,F,G,M,U,A,C,P,Ub,V,d,t,E,s,j,Q,B]
       ·obtain M|M:=lt_or_ge (g/4) 2
        ·linarith only[F,K,M,U,A,C,P,d,m,S,E,s,Q,W,B]
        ·linarith only[F,O,G,M,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      ·obtain K|K:=lt_or_ge (g/4) 2
       ·obtain M|M:=lt_or_ge i 1
        ·linarith only[Uj,F,O,G,M,A,C,P,V,Ua,Uc,E,s,j,Q,W,B]
        ·linarith only[Uj,G,K,M,A,C,V,d,Ua,m,Uc,S,E,s,H,Q,W,B]
       ·linarith only[F,O,K,A,P,d,m,E,s,j,Q,y,W,B]
     ·obtain q|q:=q
      ·obtain K|K:=lt_or_ge (g/4) 2
       ·linarith only[Ud,F,O,K,U,A,P,Ub,V,d,t,m,S,E,q,s,Q]
       ·linarith only[Ud,F,K,U,A,P,Ub,V,d,t,m,E,s,j,Q,W,B]
      ·obtain K|K:=lt_or_ge ((r-e)/2) 3
       ·linarith only[Ud,F,O,K,U,A,C,Ub,V,d,t,f,E,q,s,Q,B]
       ·obtain M|M:=lt_or_ge (g/4) 2
        ·linarith only[F,O,K,M,U,A,C,d,m,S,E,s,H,Q,B]
        ·linarith only[Ud,F,M,U,A,Ub,V,d,t,m,E,q,s,j,Q,W,B]
   ·obtain F|F:=lt_or_ge (a/2) 1
    ·obtain O|O:=lt_or_ge (g/4) 2
     ·linarith only[Uj,Ud,F,O,U,A,C,V,Ua,m,Uc,S,E,s,H,Q,W,B]
     ·obtain G|G:=lt_or_ge (g/8) 1
      ·linarith only[O,G,m,s]
      ·obtain K|K:=lt_or_ge ((r-e)/2) 4
       ·obtain M|M:=lt_or_ge (u/2) 4
        ·linarith only[O,G,K,M,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
        ·obtain N|N:=lt_or_ge ((r-e)/2) 3
         ·linarith only[O,G,N,A,C,P,d,m,E,L,Up,H,j,Q,B]
         ·obtain T|T:=lt_or_ge (g/4) 3
          ·obtain l|l:=lt_or_ge (a/2) 0
           ·linarith only[l,P,H]
           ·linarith only[T,l,G,N,U,A,C,P,d,m,S,E,Q,W,B]
          ·linarith only[T,G,K,A,C,P,d,m,E,L,H,j,Q,Uf,B]
       ·obtain M|M:=lt_or_ge (g/4) 3
        ·linarith only[G,K,M,U,A,C,P,d,m,S,E,H,Q,W,B]
        ·obtain N|N:=lt_or_ge ((r-e)/2) 6
         ·obtain T|T:=lt_or_ge (u/2) 5
          ·linarith only[T,G,M,N,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
          ·obtain l|l:=lt_or_ge (a/2) 0
           ·linarith only[l,P,H]
           ·obtain Ue|Ue:=lt_or_ge ((r-e)/2) 5
            ·obtain Uh|Uh:=lt_or_ge (u/2) 7
             ·linarith only[l,Ue,Uh,G,M,A,C,P,Ub,V,d,t,m,E,j,Q,y,B]
             ·obtain Um|Um:=lt_or_ge i 1
              ·obtain Ui|Ui:=lt_or_ge (g/8) 2
               ·obtain Uk|Uk:=lt_or_ge e 1
                ·obtain Ul|Ul:=lt_or_ge (u/2) 8
                 ·linarith only[Ue,Um,Uk,Ul,M,A,C,P,Ub,V,t,m,E,j,B]
                 ·linarith only[l,Ue,Uk,Ul,U,A,C,P,V,Ua,Uc,E,L,s,j,Q,B]
                ·linarith only[l,Ui,Uk,K,U,A,C,P,d,E,L,s,Q,B]
               ·linarith only[l,Ue,Um,Ui,A,C,P,d,E,L,Up,s,Q,B]
              ·obtain Ui|Ui:=lt_or_ge e 1
               ·obtain Uk|Uk:=lt_or_ge (g/8) 2
                ·obtain Ul|Ul:=lt_or_ge k 7
                 ·linarith only[l,Uh,Ul,G,K,A,C,P,V,Ua,Uc,E,j,Q,y,W,B]
                 ·linarith only[l,Um,Uk,Ul,K,A,C,d,S,L,s,Q,W]
                ·linarith only[l,Ue,Ui,Uk,A,C,P,d,E,L,s,j,Q,B]
               ·linarith only[l,Um,Ui,K,A,C,P,d,E,L,s,j,Q,B]
            ·obtain Uh|Uh:=lt_or_ge (g/4) 4
             ·linarith only[l,Ue,Uh,U,A,C,P,d,m,S,E,s,Q,W,B]
             ·linarith only[l,Uh,N,U,A,C,P,d,m,E,L,s,j,Q,B]
         ·obtain T|T:=lt_or_ge (g/4) 4
          ·linarith only[T,N,U,A,C,P,d,m,S,E,s,H,Q,W,B]
          ·obtain l|l:=lt_or_ge (g/8) 2
           ·linarith only[T,l,m,s]
           ·obtain Ue|Ue:=lt_or_ge (g/4) 5
            ·linarith only[l,Ue,N,U,A,C,P,d,m,S,E,H,Q,W,B]
            ·obtain Uh|Uh:=lt_or_ge ((r-e)/2) 8
             ·obtain Um|Um:=lt_or_ge (u/2) 12
              ·linarith only[l,Ue,Uh,Um,A,C,P,Ub,V,d,t,m,E,H,j,Q,W,B]
              ·obtain Ui|Ui:=lt_or_ge (a/2) 0
               ·linarith only[Ui,P,H]
               ·obtain Uk|Uk:=lt_or_ge ((r-e)/2) 7
                ·linarith only[l,Ue,Ui,Uk,A,C,P,d,m,E,L,Up,j,Q,B]
                ·obtain Ul|Ul:=lt_or_ge (g/4) 6
                 ·linarith only[Ui,Uk,Ul,U,A,C,P,d,m,S,E,s,Q,W,B]
                 ·linarith only[Uh,Ui,Ul,A,C,P,d,m,E,L,Up,s,j,Q,B]
             ·linarith only[Uh,U,A,C,P,d,E,L,s,H,j,Q,W,B]
    ·obtain O|O:=lt_or_ge (g/4) 2
     ·linarith only[Uj,F,O,U,A,C,d,m,S,E,s,H,Q,W,B]
     ·linarith only[F,O,U,A,d,m,S,E,Up,s,H,Q,W,B]

end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
variable {i b v k r e w g a d u z n y c:ℤ}
section
lemma pd80 (st:Site i b v k r e w) (an:0≤a) (cn:0≤c) (td8:(k-r+w)%8=0) (wi:w≤r+i) :
  0≤3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 first | omega | grind -ring
lemma pd81 (st:Site i b v k r e w) (an:0≤a) (g8:8≤g) (dv8:g%8=0) (cd8:c=g-g%16)
  (td8:(k-r+w)%8=0) (wm:w=2*g+a-r) (wv:w≤2*r+i-4*v) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤3*k+10*r-5*e-8*w+4*c+13*i+3*b-15*v+1*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:8≤g:=by omega
 have ex2:g%16≤8:=by omega
 by_contra! bad
 by_cases bc0:(k-r+w)/8≤1
 ·by_cases bc1:(r-e)/2≤2<;>omega
 have bc1:(g)/16≤0:=by omega
 have bc2:3≤(r-e)/2:=by omega
 by_cases bc3:v≤0
 ·by_cases bc4:k≤10<;>omega
 by_cases bc4:r≤8<;>omega
end
section
end
section
end
section
lemma psp0 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g) (c4:c=g-g%8) (wi:w≤r+i) :
  0≤43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have re:e≤r:=by omega
 have ia:i≤1:=by omega
 have az:0≤a-a%2:=by omega
 have cn:0≤c:=by omega
 grind -ring
lemma psp1 (st:Site i b v k r e w) (an:0≤a) (gn:0≤g) (c4:c=g-g%8) (dv4:g%4=0)
  (ev:(k-r+w)%2=0) (wm:w=2*g+a-r) (wc:w≤2*r+i) (wp:5*w≤4*g+4*r-2*e+5*i+2) :
  0≤43*k+42*r-18*e-56*w+27*c+100*i-86*v+8*(a-a%2):=by
 rcases st with ⟨ii,bi,bn,vn,iv,en,eu,er,rn,k0,so⟩
 have ere:e≤r:=by omega
 have ia:i≤1:=by omega
 have ex0:0≤a-a%2:=by omega
 have ex1:0≤c:=by omega
 have ex2:g%8≤4:=by omega
 by_contra! bad
 by_cases bc0:(r-e)/2≤0
 ·have bc1:(g)/4≤0:=by omega
  by_cases bc2:e≤0<;>omega
 by_cases bc1:r≤2
 ·by_cases bc2:(g)/4≤0<;>omega
 by_cases bc2:(g)/8≤0
 ·by_cases bc3:(k-r+w)/2≤2
  ·have bc4:1≤(g)/4:=by omega
   by_cases bc5:i≤0
   ·have bc6:2≤(r-e)/2:=by omega
    have bc7:3≤k:=by omega
    by_cases bc8:v≤0<;>omega
   have bc6:k≤1:=by omega
   by_cases bc7:(k-r+w)/2≤1<;>omega
  by_cases bc4:w≤5
  ·have bc5:1≤v:=by omega
   have bc6:5≤k:=by omega
   have bc7:(k-r+w)/2≤3:=by omega
   by_cases bc8:(r-e)/2≤1<;>omega
  by_cases bc5:i≤0
  ·have bc6:2≤(r-e)/2:=by omega
   have bc7:2≤3*r-2*g-a:=by omega
   by_cases bc8:r≤4
   ·have bc9:1≤(a)/2:=by omega
    have bc10:(k-r+w)/2≤3:=by omega
    by_cases bc11:v≤0<;>omega
   have bc9:2≤(a)/2:=by omega
   have bc10:3≤3*r-2*g-a:=by omega
   have bc11:(r-e)/2≤2:=by omega
   have bc12:k≤5:=by omega
   by_cases bc13:v≤0<;>omega
  have bc6:1≤(a)/2:=by omega
  by_cases bc7:(r-e)/2≤1
  ·by_cases bc8:w≤6<;>omega
  have bc8:3≤k:=by omega
  by_cases bc9:(k-r+w)/2≤3<;>omega
 have bc3:4≤(r-e)/2:=by omega
 have bc4:9≤r:=by omega
 by_cases bc5:(g)/8≤1<;>omega
end
end ProximityPrize.SubmissionBinaryLower.T60
namespace ProximityPrize.SubmissionBinaryLower.T60
open ucl
open Polynomial ubl ubY ucB ubQ
section
section
open ube
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1000000
set_option maxRecDepth 5500
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
private def smOne74 : TerminalSiteKind → ℤ
 | .one => 1
 | _ => 0
private def smExc74 : TerminalSiteKind → ℤ
 | .exception => 1
 | _ => 0
private theorem smCredits74 {kind:TerminalSiteKind} {x:L} (atSite:TerminalSiteAt D x kind) :
 uem D x=smOne74 kind ∧ u5m (terminalExceptional D) x=smExc74 kind := by
 have rep:uem D x=u5m (fun i=>D.k i=1) x:=by
  have e : x∈ui8 D ↔ x∈uwH (fun i=>D.k i=1):=by
   unfold ui8 uwH
   simp only[Finset.mem_map,Finset.mem_filter]
   constructor
   ·rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
   ·rintro ⟨i,hi,ix⟩;exact ⟨i,hi,ix⟩
  simp only[uem,u5m,e]
 rw [rep]
 cases atSite with
 | exterior away => rw[uDh8 _ _ away,uDh8 _ _ away];exact ⟨rfl,rfl⟩
 | high i h two reg => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [two,reg,smOne74,smExc74]
 | exception i h exc => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [exc.1,exc,smOne74,smExc74]
 | one i h val => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,smOne74,smExc74]
 | zero i h val => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,smOne74,smExc74]
 | three i h val => rw[uAPw _ _ _ h,uAPw _ _ _ h];simp [val,terminalExceptional,smOne74,smExc74]
theorem small_at (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (x:L) :
  let i:=ucY D x
  let b:=uem D x
  let v:=udQ D x
  let k:=ord x (ext A.terminalK)
  let r₀:=2*ord x (ext (A.terminalD B))+ord x (ext (A.terminalY B))
  let e₀:=ord x (ext (A.terminalY B))
  let g:=ord x (ext (planeMap (A.secondG B)))
  let w:=g-ord x (ext R)
  let a:=ord x (ext (planeMap (D.gj 2)))
  let c:=uf0 j J x
  let mid:=ord x (ext (planeMap (D.gj 1)))-ord x (ext (planeMap Ndom))
  (j=0 → 0≤613*r₀-512*e₀-700*w+44*(a-a%2)+788*c+1000*i+184*b-1000*v+300*mid) ∧
  (j=1 → 0≤154*k+491*r₀-237*e₀-418*w+54*(a-a%2)+191*c+1000*i-154*b-783*v+21*a) ∧
  (j=2 → (∃ f:EL,rho data=f^2) → 0≤43*k+42*r₀-18*e₀-56*w+27*c+100*i-86*v+8*(a-a%2)):=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 obtain ⟨_,ai,av⟩:=atSite.site_values
 let n:=data.pointNumbers x m
 change TerminalPointRows kind n at pr
 have st:=u6G data input atSite pr
 have hoG:=uk9 j J Jn x
 dsimp only at hoG
 rw[←gPow] at hoG
 let c:=uf0 j J x
 let g:=n.secondNumerator
 let H:=((2^j:ℕ):ℤ)
 have dg:g%H=0:=hoG.2.1
 have cg:c=H*(g/H-g/H%2):=hoG.2.2.1
 dsimp only
 rw[ai,av]
 let i:=kind.lowAllowance
 let r:=2*n.terminalDenominator+n.finalSource
 let w:=n.secondNumerator-n.firstDirection
 have hr:=(uod pr).1
 have loss:n.shiftedLoss=2*w-r:=by
  have:=pr.loss
  have ph:=pr.phi_eq
  dsimp only[r,w]; clear * - hr this ph;omega
 have cases:w≤ r+i∨(w=2*n.secondNumerator+n.leading-r∧w≤2*r+i ∧
   5*w≤4*n.secondNumerator+4*r-2*n.finalSource+5*i+2):=by
  by_cases hw:w≤ r+i
  ·exact Or.inl hw
  right
  have gp:0< n.secondNumerator:=by
   by_contra! h
   have hh:=pr.second_numerator_nonneg
   have:=(ul6 pr (by clear * - h hh;omega)).2.2.2.1
   dsimp only[r,w,i] at hw; clear * - this hw;omega
  have cl:n.crossPolynomial< n.secondNumerator:=by
   by_contra! h
   have aux:=(unb pr gp h).2.2
   have:=st.ii
   dsimp only[r,w,i] at hw; clear * - hw this aux;omega
  obtain ⟨gc,qc,rg,_,_⟩:=ukb pr gp cl
  have sh:n.shiftedRoot=r-w:=by
   have:=pr.w_eq; have hh:=pr.phi_eq
   dsimp only[r,w]; clear * - this hh gc hr;omega
  have equ:w=2*n.secondNumerator+n.leading-r:=by
   have hp:=pr.polar_eq
   have hh:=pr.polar_triangle
   have hq:=pr.shift_triangle
   have hk : -i≤n.determinantRoot:=st.k
   dsimp only[i,w,r] at hw sh ⊢; clear * - hp hh hq hk hw sh;omega
  have qi:0 ≤ i∧i≤1:=by have:=st.ii; have hv:=st.vn; have hi:=st.iv; unfold i; omega
  have bound:w-i≤ n.effectivePole:=by
   have hp:=pr.shift_cap
   dsimp only[r,w,i] at hw loss qi ⊢; clear * - hp qc hw qi loss rg;omega
  have lim:w≤2*r+i:=by
   have:=pr.effective_pole_cap
   unfold r at *; clear * - this bound qc;omega
  refine ⟨equ,lim,?_⟩
  have pay:=pr.middle_plane
  have hcf:=pr.umD
  have hD:=pr.D_eq
  have hsf:=pr.second_factor
  have hml:=pr.middle_lower
  have hcap:=pr.effective_pole_cap
  have h4pb:4*n.middlePayment i≤2*r-n.effectivePole+2:=by
   unfold TerminalPointNumbers.middlePayment TerminalPointNumbers.halfPole
   dsimp only[i,r] at hml ⊢
   clear * - hcap hml qc;omega
  dsimp only[w,r,i] at pay h4pb bound ⊢
  clear * - pay hcf hD hsf h4pb bound gc;omega
 have an:=pr.leading_nonneg
 have gn:=pr.second_numerator_nonneg
 have smAux:
   (j=0 → 0≤613*r-512*n.finalSource-700*w+44*(n.leading-n.leading%2)+788*c+1000*i+184*uem D x-1000*kind.threeCredit+300*n.middle) ∧
   (j=1 → 0≤154*n.determinantRoot+491*r-237*n.finalSource-418*w+54*(n.leading-n.leading%2)+191*c+1000*i-154*uem D x-783*kind.threeCredit+21*n.leading) := by
  have sr:=st.so
  have rn:=st.rn
  have kn:=st.k
  obtain ⟨ob,ex⟩:=smCredits74 atSite
  rw [ob] at sr
  rw [ob]
  dsimp only [r,w,i,g] at cases dg cg
  constructor
  ·intro hj
   subst j
   have keep:n.secondNumerator%1=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%2:=by clear * - cg dg; omega
   rw [eq]
   cases kind
   ·exact Sm740exterior.row n pr keep sr rn kn cases
   ·exact Sm740high.row n pr keep sr rn kn cases
   ·exact Sm740exception.row n pr keep sr rn kn cases
   ·exact Sm740three.row n pr keep sr rn kn cases
   ·exact Sm740one.row n pr keep sr rn kn cases
   ·exact Sm740zero.row n pr keep sr rn kn cases
  ·intro hj
   subst j
   have keep:n.secondNumerator%2=0:=dg
   norm_num [H] at dg cg
   have eq:c=n.secondNumerator-n.secondNumerator%4:=by clear * - cg dg; omega
   rw [eq]
   cases kind
   ·have aux:=Sm741exterior.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741high.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741exception.row n pr keep sr rn kn cases;have aa:=pr.exception_leading rfl;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741three.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741one.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
   ·have aux:=Sm741zero.row n pr keep sr rn kn cases;have aa:=pr.leading_nonneg;clear * - aux aa;dsimp only [smOne74,TerminalSiteKind.lowAllowance,TerminalSiteKind.threeCredit,r,w,i];omega
 refine ⟨smAux.1,smAux.2,?_⟩
 ·intro hj sq
  obtain ⟨f,hf⟩:=sq
  subst j
  have lg:c=g-g%8:=by
   clear * - dg cg
   unfold H at cg dg
   norm_num at cg dg
   omega
  rcases cases with h|⟨wm,wc,wp⟩
  ·exact psp0 st an gn lg h
  have ord:=rho_order data x m pr
  have fn:f≠0:=by intro z;apply rho_ne data;rw[hf,z,zero_pow (by decide)]
  rw[hf,ord_pow x fn] at ord
  have hoD:=uk9 2 e en x
  dsimp only at hoD
  rw[←dPow] at hoD
  have dz:n.secondDenominator%4=0:=hoD.2.1
  change (↑(2:ℕ):ℤ)*ubQ.ord x f=n.secondDenominator+n.determinantRoot-r+w at ord
  have ev:(n.determinantRoot-r+w)%2=0:=by clear * - dz ord;omega
  exact psp1 st an gn lg dg ev wm wc wp
end
section
open ube ufC BetaKernel.Table
open ProximityPrize.Benchmark ProximityPrize.Benchmark.Binary
open scoped Classical BigOperators
attribute [local irreducible] Ndom
set_option maxHeartbeats 1600000
local notation "K" => BinaryIRSProfile.Field
local notation "L" => AlgebraicClosure K
local notation "E" => FractionRing K[X]
local notation "EL" => FractionRing L[X]
local notation "ext" => extend (algebraMap K L)
variable {D:ubN} {s:ubh D} {p q r:K[X]} {R T:E}
variable {A:NativeAlphaData s p q R T}
variable {B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q}
section
noncomputable def basicSites (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q):Finset L :=
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 (((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset)
theorem account (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (sites:Finset L) (hs:basicSites A B ⊆ sites) :
 let g:=ext (planeMap (A.secondG B))
 let rv:=ext R
 let k:=ext A.terminalK
 let d:=ext (A.terminalD B)
 let y:=ext (A.terminalY B)
 let lead:=ext (planeMap (D.gj 2))
 Account (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ)
  (∑ x∈sites,ucY D x) (∑ x∈sites,uem D x)
  (∑ x∈sites,udQ D x) (∑ x∈sites,ord x k) (∑ x∈sites,ord x d)
  (∑ x∈sites,ord x y) (∑ x∈sites,ord x rv) (∑ x∈sites,ord x g)
  (∑ x∈sites,ord x lead) (∑ x∈sites,ord x lead%2) (∑ x∈sites,uf0 j J x):=by
 intro g rv k d y lead
 have us:(((terminalSupport g ∪ terminalSupport rv) ∪ (terminalSupport k ∪ terminalSupport d)) ∪
  (terminalSupport y ∪ (uil D ∪ ui8 D))) ∪
  (terminalSupport lead ∪ ((D.gj 2).map (algebraMap K L)).roots.toFinset) ⊆ sites:=hs
 have sg:terminalSupport g ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sr:terminalSupport rv ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sk:terminalSupport k ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sd:terminalSupport d ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sy:terminalSupport y ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sv:uil D ⊆ sites:=by intro x hx; apply us; simp[hx]
 have sb:ui8 D ⊆ sites:=by intro x hx; apply us; simp[hx]
 have av:=umP D sites
 obtain ⟨hg,hk,hy,hr,hd⟩:=utx data input.bn input.qn input.q2 input.width
 change spatialDegree g=_ at hg
 change 2*spatialDegree k=_ at hk
 change spatialDegree y=_ at hy
 change spatialDegree rv=_ at hr
 change 2*spatialDegree d=_ at hd
 have osum:(∑ x∈sites,ord x lead%2)=((uby.denominator (D.gj 2)).natDegree:ℤ):=by
  have cover:((D.gj 2).map (algebraMap K L)).roots.toFinset ⊆ sites:=by
   intro x hx; apply us; simp[hx]
  have he:=unq (algebraMap K L) (D.gj 2) D.ucc sites cover
  rw[he,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only[lead]
  rw[ucj]
  omega
 have asum:(∑ x∈sites,ord x lead)=((D.gj 2).natDegree:ℤ):=by
  have cover:terminalSupport lead⊆sites:=by intro x hx; apply us; simp[hx]
  have nz:planeMap (D.gj 2)≠0:=fun he =>
   D.ucc ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  rw[ucW lead sites cover]
  dsimp only[lead]
  rw[uec _ _ nz,spatialDegree_algebraMap]
 have ch:=u09 A B j J e Jn en df₂ gPow dPow sites
 have den:=uqq (A:=A) (B:=B) (r:=r)
 have yo:=umx (A:=A) (B:=B) (r:=r)
 have uo:=u5t (A:=A) (B:=B) (r:=r)
 rw[uo9 D input.cap sites sv,urE D sites sb,asum,osum,
  ucW k sites sk,ucW d sites sd,ucW y sites sy,
  ucW rv sites sr,ucW g sites sg,hg,hy,hr]
 constructor
 ·have av':=Int.cast_le (R:=ℚ).mpr av
  push_cast at av'
  simpa only [terminalCoordinates,Nat.cast_add,Int.cast_natCast,Int.cast_sum] using av'
 ·simp[terminalCoordinates]
 ·simp[terminalCoordinates]
 ·have hk':=congrArg (fun a:ℤ => (a:ℚ)) hk
  push_cast at hk'
  exact hk'
 ·have hd':=congrArg (fun a:ℤ => (a:ℚ)) hd
  push_cast at hd' ⊢
  linarith only[yo,uo,hd']
 ·push_cast;exact yo
 ·rfl
 ·unfold qDegree
  push_cast
  rw[den]
 ·rfl
 ·simp
 ·have hi:=Int.cast_le (R:=ℚ).mpr ch
  push_cast at hi ⊢
  linarith only[hi,den,yo]
end
section
theorem small_all (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0)
  (sm:j≤1∨(j=2∧∃ f:EL,rho data=f^2)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(basicSites A B ∪ uwH (terminalExceptional D)) ∪
    (terminalSupport middle ∪ terminalSupport nd)
 have ac:=account data input j J e Jn en gPow dPow df₂ S
   (Finset.subset_union_left.trans Finset.subset_union_left)
 have hp:=small_at data input j J e Jn en gPow dPow
 rcases sm with lo|⟨hj,sq⟩
 ·have j01:j=0∨j=1:=by omega
  rcases j01 with hj|hj
  ·have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)≤terminalCoordinates A B r 9:=by
    rw[Finset.sum_sub_distrib,ucW middle S (Finset.subset_union_left.trans Finset.subset_union_right),
      ucW nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
    have nddeg:=ucP.udu
    have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
    have nz:planeMap (D.gj 1)≠0:=fun he =>
     input.bn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
    have nn':planeMap Ndom≠0:=fun he =>
     nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
    unfold middle nd
    rw[uec _ _ nz,uec _ _ nn',spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
    exact le_rfl
   apply ac.sm0 fee
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => (hp x).1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   simp only [Finset.sum_sub_distrib]
   exact pay
  ·apply ac.sm1
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => (hp x).2.1 hj)
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
 ·apply ac.sp
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => (hp x).2.2 hj sq)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
theorem log_sum (f:EL) (fn:f≠0) (df:rationalDerivative f≠0)
  (S:Finset L) (cover:terminalSupport (rationalDerivative f/f) ⊆ S) :
  (∑x∈S,ord x (rationalDerivative f/f))≤0:=by
 rw[ucW _ S cover]
 exact (utG fn df).trans (by decide)
theorem charge_at (j:ℕ) (jj:j=2∨j=3) (J:K[X]) (Jn:J≠0)
   (gPow:A.secondG B=J^(2^j)) (x:L) :
  let g:=ord x (ext (planeMap (A.secondG B)))
  uf0 j J x=g-g%(2*((2:ℤ)^j)):=by
 intro g
 have hp:=uk9 j J Jn x
 dsimp only at hp
 rw[←gPow] at hp
 have dg:g%((2^j:ℕ):ℤ)=0:=hp.2.1
 have hc:uf0 j J x=((2^j:ℕ):ℤ)*(g/((2^j:ℕ):ℤ)-g/((2^j:ℕ):ℤ)%2):=hp.2.2.1
 clear * - dg hc jj
 rcases jj with rfl|rfl<;>norm_num at dg hc ⊢<;>omega
local notation "jK" => algebraMap K L
theorem uAP1 (data:A.TerminalData B r) (input:NativeInputs A r) (x:L) :
 udQ D x=1 → ord x (ext (planeMap (D.gj 2)))=1:=by
 obtain ⟨kind,atSite⟩:=ujT D input.cap x
 obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
  input.Tn input.norm input.width input.cap input.primitive x atSite
 rw [atSite.site_values.2.2]
 intro hv
 have hk:kind=.three:=by
  clear * - hv
  cases kind <;>simp [TerminalSiteKind.threeCredit] at *
 exact pr.three_leading hk

theorem inverse74 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (f:EL) (df:rationalDerivative f≠0) (S:Finset L)
  (sub:(mpol ((alphaY (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset⊆S) :
 (∀x:L,(ord x (ext (A.terminalY B))-ord x f)%4≤1) ∨
 ∃ tw:L→ℤ,(∑x∈S,tw x)≤0 ∧ ∀x:L,-2≤tw x ∧ -((ord x (ext (A.terminalY B))-ord x f)%4)≤tw x ∧
  (ord x f=0 → 0<ord x (f+1) → 4*((ord x (ext (A.terminalY B))+ord x (f+1))/4)-ord x (ext (A.terminalY B))≤tw x):=by
 let y:=(alphaY (C A.eta) B.num B.den).map jK
 let a:=(jK A.eta)^2
 let P:=mpol y f⁻¹
 have fn:=Z5.nz df
 have fi:=inv_ne_zero fn
 have yn:y≠0 :=
  (Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr (uic (c:=C A.eta) B.coprime).ne_zero
 have ty:twist a y=0:=by
  have hh:y=alphaY (C (jK A.eta)) (B.num.map jK) (B.den.map jK):=by
   simp only[y,alphaY,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_X,Polynomial.map_C]
  rw[hh];exact tw_Y _ _ _
 have ey (x:L):ord x (ext (A.terminalY B))=(y.rootMultiplicity x:ℤ) :=
  ucj _ _
 have oi (x:L):ord x f⁻¹= -ord x f:=by
  have m:=ord_mul x fi fn
  rw[inv_mul_cancel₀ fn,ord_one] at m
  omega
 have op:f⁻¹+1=(f+1)/f:=by rw[add_div,div_self fn,one_div,add_comm]
 have pn:f⁻¹+1≠0:=by rw[op];exact div_ne_zero (add_one df) fn
 by_cases zp:twist a P=0
 ·left
  intro x
  have q:=(tw_local yn fi x a).1 zp
  rw[oi x] at q
  rw[ey,sub_eq_add_neg];exact q
 right
 refine ⟨twcost a P,tw_sum a P S sub,?_⟩
 intro x
 obtain ⟨lb,rb⟩:=(tw_local yn fi x a).2 zp
 rw[oi x] at rb
 refine ⟨lb,?_,?_⟩
 ·rw[ey,sub_eq_add_neg];exact rb
 intro hu _
 have v:=tw_near yn fi pn x a (by rw[oi,hu,neg_zero]) ty zp
 rw[op,ord_div x (add_one df) fn,hu,sub_zero] at v
 rw[ey]
 unfold P
 clear * - v;omega

theorem denSum74 (A:NativeAlphaData s p q R T)
  (B:AlphaLayer (C A.eta) (C A.gamma) A.nu Ndom A.layer.next A.Q)
  (r:K[X]) (S:Finset L) (hs:terminalSupport (ext (planeMap B.den)) ⊆ S) :
  ((∑x∈S,ord x (ext (planeMap B.den)):ℤ):ℚ)≤(terminalCoordinates A B r 18-terminalCoordinates A B r 19)/2:=by
 rw[←uqq,ucW _ S hs,uec _ _ (plane_ne B.den_ne),spatialDegree_algebraMap,Int.cast_natCast]

set_option maxHeartbeats 4800000 in
theorem sum_f2 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^2)) (dPow:B.den=e^(2^2))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let m:=hasseR (J.map jK) (e.map jK) (ratModel f).num (ratModel f).denom
 let middle:=ext (planeMap (D.gj 1))
 let nd:=ext (planeMap Ndom)
 let S:=(((((basicSites A B ∪ terminalSupport m) ∪ terminalSupport f) ∪ (mpol ((alphaY (C A.eta) B.num B.den).map jK) f⁻¹).roots.toFinset) ∪ terminalSupport (ext (planeMap B.den))) ∪ terminalSupport (rationalDerivative f/f)) ∪
    (terminalSupport middle ∪ terminalSupport nd)
 have ac:=account data input 2 J e Jn en gPow dPow df₂ S
   (by intro x hx;dsimp only[S];simp[hx])
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have dn:=log_sum f fn df S (Finset.subset_union_right.trans Finset.subset_union_left)
 have hp:=at_frame data input 2 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 2 J x=g-g%8:=charge_at 2 (by decide) J Jn gPow x
 have num:2^2*J.natDegree=524288+B.den.natDegree:=by
  have d:=(A.uln B input.bn input.width).2
  rw[gPow,natDegree_pow] at d
  exact d
 have cuts:=ucG.uCRO A B J e Jn en gPow dPow num S
 simp only[ucG.uAYe] at cuts
 obtain ⟨ht,paths⟩:=cuts
 have fee:((∑ x∈S,(ord x middle-ord x nd):ℤ):ℚ)≤terminalCoordinates A B r 9:=by
  rw[Finset.sum_sub_distrib,ucW middle S (Finset.subset_union_left.trans Finset.subset_union_right),
    ucW nd S (Finset.subset_union_right.trans Finset.subset_union_right)]
  have nddeg:=ucP.udu
  have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
  have nz:planeMap (D.gj 1)≠0:=fun he =>
   input.bn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  have nn':planeMap Ndom≠0:=fun he =>
   nn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
  unfold middle nd
  rw[uec _ _ nz,uec _ _ nn',spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  exact le_rfl
 have more74: ((0≤12*((terminalCoordinates A B r) 10/2)+3*uDegree (terminalCoordinates A B r)-yDegree (terminalCoordinates A B r)-6*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-3*qDegree (terminalCoordinates A B r)+25*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-18*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)) ∨ (0≤8*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-4*qDegree (terminalCoordinates A B r)+24*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-7*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+6*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)) ∨ (0≤6*((terminalCoordinates A B r) 10/2)+5*uDegree (terminalCoordinates A B r)-3*yDegree (terminalCoordinates A B r)-5*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-2*qDegree (terminalCoordinates A B r)+21*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-16*(terminalCoordinates A B r) 6+(terminalCoordinates A B r) 8-((uby.denominator (D.gj 2)).natDegree:ℚ)+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+2*0+(terminalCoordinates A B r) 9)) ∧
  ((240:ℚ)*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2) → ((0≤8*((terminalCoordinates A B r) 10/2)+6*uDegree (terminalCoordinates A B r)-2*yDegree (terminalCoordinates A B r)-4*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-6*qDegree (terminalCoordinates A B r)+19*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-6*(terminalCoordinates A B r) 5-20*(terminalCoordinates A B r) 6+2*(terminalCoordinates A B r) 8-2*((uby.denominator (D.gj 2)).natDegree:ℚ)+4*0+3*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+8*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)) ∨ (0≤41*((terminalCoordinates A B r) 10/2)+41*uDegree (terminalCoordinates A B r)-82*yDegree (terminalCoordinates A B r)-11*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-41*qDegree (terminalCoordinates A B r)+100*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)+3*(terminalCoordinates A B r) 5-100*(terminalCoordinates A B r) 6+41*0+2*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+85*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+97*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)) ∨ (0≤19*((terminalCoordinates A B r) 10/2)+21*uDegree (terminalCoordinates A B r)-7*yDegree (terminalCoordinates A B r)-17*(qDegree (terminalCoordinates A B r)-(terminalCoordinates A B r) 14)-9*qDegree (terminalCoordinates A B r)+66*((terminalCoordinates A B r) 4+(terminalCoordinates A B r) 5)-14*(terminalCoordinates A B r) 5-52*(terminalCoordinates A B r) 6+4*(terminalCoordinates A B r) 8-4*((uby.denominator (D.gj 2)).natDegree:ℚ)+0+8*((((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r)/4)+3*((8*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2)+yDegree (terminalCoordinates A B r))/16)+6*((2097152+130*yDegree (terminalCoordinates A B r)+12*(((terminalCoordinates A B r) 18-(terminalCoordinates A B r) 19)/2))/240)+6*0+(terminalCoordinates A B r) 9))):=by
  have gm (x:L):ord x (ext (planeMap (A.secondG B)))=4*((J.map jK).rootMultiplicity x:ℤ):=by
   rw[gPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne Jn)),ucj];rfl
  have em (x:L):ord x (ext (planeMap B.den))=4*((e.map jK).rootMultiplicity x:ℤ):=by
   rw[dPow,map_pow,map_pow,ord_pow x (extend_ne (plane_ne en)),ucj];rfl
  have aux (x:L):=hpass x (J.map jK) (e.map jK)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en) f fn df (2*ord x (ext (planeMap (A.secondG B)))) (2*ord x (ext (planeMap B.den))) (by have:=gm x;clear * - this;omega) (by have:=em x;clear * - this;omega)
  have dz:=denSum74 A B r S ((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left)
  by_cases mz:m=0
  ·have rise (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
       (div:ord x f%4=0):2≤ord x (rationalDerivative f/f):=by
    obtain ⟨pn,qn,cop,ofr,lr,_⟩:=utr f fn
    obtain ⟨wn,wo⟩:=lr df
    have gj:(J.map jK).rootMultiplicity x=1:=by have :=gm x;clear * - this gh;omega
    have ge:(e.map jK).rootMultiplicity x=0:=by have :=em x;clear * - this eh;omega
    rw[wo,ofr]
    rw[ofr] at div
    exact ufC.uCEE x
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn)
     ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr en)
     pn qn cop wn mz gj ge (Int.dvd_iff_emod_eq_zero.mpr div)
   have flat (x:L) (gh:ord x (ext (planeMap (A.secondG B)))=4) (eh:ord x (ext (planeMap B.den))=0)
     (zero:ord x f=0):2≤ord x (rationalDerivative f/f) ∧ (4≤ord x (f+1) → 6≤ord x (rationalDerivative f/f)):=by
    refine ⟨rise x gh eh (by rw[zero];decide),?_⟩
    intro nn
    have a0:=((aux x).2 mz zero (by omega) (by rw[eh];norm_num) (by rw[gh];norm_num)).2 nn
    clear * - a0;omega
   constructor
   ·left
    apply ac.pf2wa dn
    have pt (x:L) := xf2wa74 (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·intro jfee
    left
    apply ac.pf2fa dn jfee
    have pt (x:L) := xf2fa74 (hp x) (uqy data input x (hp x)) (flat x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  have cp:=uAGf A B 2 J e Jn gPow dPow f fn mz S
   (((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
   ((((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left)
  have ym:(16:ℚ)*((∑x∈S,ord x m-∑x∈S,|ord x f|:ℤ):ℚ) ≤
     4*(terminalCoordinates A B r 18-terminalCoordinates A B r 19)+yDegree (terminalCoordinates A B r):=by
   have h:=Int.cast_le (R:=ℚ).mpr cp
   rw[Finset.sum_sub_distrib] at h
   push_cast at h ⊢
   rw[uqq (A:=A) (B:=B) (r:=r),umx (A:=A) (B:=B) (r:=r)] at h
   unfold m
   linarith only[h]
  have extra (x:L) (gz:ord x (ext (planeMap (A.secondG B)))=0) (hu:ord x f%4=3) :
      -1≤ord x m-|ord x f|:=by
   obtain ⟨pn,qn,cop,ofr,_⟩:=utr f fn
   have gj:(J.map jK).rootMultiplicity x=0:=by have :=gm x;clear * - this gz;omega
   rw[ofr] at hu ⊢
   exact ufC.uCNX x
    ((Polynomial.map_ne_zero_iff (algebraMap K L).injective).mpr Jn) pn qn cop mz gj hu
  rcases inverse74 A B f df S (((Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left).trans Finset.subset_union_left) with tw4|⟨tt,tcap,hua⟩
  ·
   constructor
   ·right;left
    apply ac.pf2wb ym
    have pt (x:L) := xf2wb74 (hp x) (uqy data input x (hp x)) (uBOC data input x) ((aux x).1 mz) (extra x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
   ·intro jfee
    right;left
    apply ac.pf2fb dn dz jfee
    have pt (x:L) := xf2fb74 (hp x) (uqy data input x (hp x)) (uBOC data input x) (tw4 x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    exact pay
  ·
   constructor
   ·right;right
    apply ac.pf2wc0 tcap fee
    have pt (x:L) := xf2wc074 (hp x) (uqy data input x (hp x)) (hua x).1 (hua x).2.1 (hua x).2.2 (uAP1 data input x) (uA8z data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    simp only [Finset.sum_sub_distrib]
    exact pay
   ·intro jfee
    right;right
    apply ac.pf2fc0 dn ym jfee tcap fee
    have pt (x:L) := xf2fc074 (hp x) (uqy data input x (hp x)) ((aux x).1 mz) (extra x) (hua x).1 (hua x).2.1 (hua x).2.2 (uAP1 data input x) (uA8z data input x)
    have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
    simp only[←eq] at pay
    simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,one_mul] at pay
    simp only [Finset.sum_sub_distrib]
    exact pay
 by_cases e0:120000≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
 ·have pt (x:L):=uCGq (uA8z data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.uAE6 more74.1 dn qht qe0 fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
 have e0:((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤120000:=by omega
 have more73:
     (59*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤4194400+52*(B.den.natDegree:ℤ) ∧
       239*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤16777216+196*(B.den.natDegree:ℤ) ∧
       48*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤2097152+8*B.den.natDegree+17*((alphaY (C A.eta) B.num B.den).natDegree:ℤ) ∧
       (63*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤4194304+268*(B.den.natDegree:ℤ) ∨
        128*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤
        4194304+65*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+12*(B.den.natDegree:ℤ)) ∧
       (301*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)≤20971520+236*(B.den.natDegree:ℤ) ∨
        2560*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤
        20971520+1923*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+52*(B.den.natDegree:ℤ))) ∨
     (∀x:L,ord x (ext (planeMap (A.secondG B)))=4→ ord x (ext (A.terminalY B))=1) ∨
     240*ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S≤2097152+130*((alphaY (C A.eta) B.num B.den).natDegree:ℤ)+12*B.den.natDegree:=by
  by_cases lo:110000≤((alphaY (C A.eta) B.num B.den).natDegree:ℤ)
  ·exact .inr (ucG.uCRP A B J e Jn en gPow dPow num S lo e0)
  rcases paths with h|⟨h,w⟩|h|h
  ·omega
  ·omega
  ·exact .inl h
  exact .inr (.inr h.2)
 rcases more73 with ⟨e0,short76,jj,axis,step⟩|ng|jj
 ·have pt (x:L):=R75x77 (hp x) (uqy data input x (hp x))
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  have h76:=Int.cast_le (R:=ℚ).mpr short76
  push_cast at h76
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at h76
  have qa:F2Axis76 (terminalCoordinates A B r)
      (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S):=by
   rcases axis with ha | ha
   ·left
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   ·right
    have cast:=Int.cast_le (R:=ℚ).mpr ha
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  have qs:F2Step76 (terminalCoordinates A B r)
      (ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S):=by
   rcases step with hs | hs
   ·left
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
   ·right
    have cast:=Int.cast_le (R:=ℚ).mpr hs
    push_cast at cast
    rwa[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at cast
  apply ac.uAE4 more74.1 h76 dn qht qe0 qjj qa qs
  ·have po (x:L):=uCGo (hp x)
   have pay:=Finset.sum_le_sum (s:=S) (fun x _ => po x)
   simp only[←eq] at pay
   simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
   exact pay
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCGp (ng x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  push_cast at qht qe0
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0
  apply ac.uAE5 more74.1 dn qht qe0
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  exact pay
 ·have pt (x:L):=uCGn (uA8z data input x) (hp x)
  have qht:=Int.cast_le (R:=ℚ).mpr ht
  have qe0:=Int.cast_le (R:=ℚ).mpr e0
  have qjj:=Int.cast_le (R:=ℚ).mpr jj
  push_cast at qht qe0 qjj
  simp only[umx (A:=A) (B:=B) (r:=r),uqq (A:=A) (B:=B) (r:=r)] at qht qe0 qjj
  apply ac.uAE3 (more74.2 qjj) dn qht qe0 qjj fee
  have pay:=Finset.sum_le_sum (s:=S) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  simp only[Finset.sum_sub_distrib]
  exact pay
set_option maxHeartbeats 12000000 in
theorem sum_f3 (data:A.TerminalData B r) (input:NativeInputs A r)
  (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^3)) (dPow:B.den=e^(2^3))
  (df₂:(J*e).derivative≠0)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^0)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ):=by
 let l:=ext (planeMap (D.gj 1)/planeMap Ndom)
 let v₀:=l*ext data.direction
 let Λ:=rationalDerivative v₀/v₀
 let χ:=rationalDerivative (ux6 A B)
 let S₀:=basicSites A B ∪ terminalSupport (rationalDerivative f/f) ∪ terminalSupport Λ ∪ terminalSupport l ∪ terminalSupport χ
 have ac:=account data input 3 J e Jn en gPow dPow df₂ S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have fn:=Z5.nz df
 have dn:=log_sum f fn df S₀ (by intro x hx;dsimp only[S₀];simp[hx])
 have hp:=at_frame data input 3 0 (by decide) (.inr (by decide)) J e Jn en gPow dPow f df hf
 have eq (x:L):let g:=ord x (ext (planeMap (A.secondG B)));uf0 3 J x=g-g%16:=charge_at 3 (by decide) J Jn gPow x
 have lc:terminalSupport l⊆S₀:=by dsimp only[S₀];intro x hx;simp[hx]
 have nddeg:=ucP.udu
 have nn:Ndom≠0:=by intro z;rw[z,natDegree_zero] at nddeg;omega
 have nz:=plane_ne input.bn
 have nn':=plane_ne nn
 have ql:((∑x∈S₀,ord x l:ℤ):ℚ)=terminalCoordinates A B r 9:=by
  rw[ucW l S₀ lc]
  unfold l
  rw[uec _ _ (div_ne_zero nz nn'),ufz nz nn',
     spatialDegree_algebraMap,spatialDegree_algebraMap,nddeg]
  rfl
 by_cases dlog:rationalDerivative v₀=0
 case neg =>
  apply Bill.f3log73
  have hΛ:=log_sum v₀ (Z5.nz dlog) dlog S₀ (by dsimp only[S₀];intro x hx;simp[Λ,hx])
  change (∑ x∈S₀,ord x Λ)≤0 at hΛ
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0≤159500*(i)-154033*(v)+45750*(k)+77950*(t)-32200*(y)-31350*(w)-45750*(g)+45750*(d)+4250*(g-g%16)+3600*(ord x Λ+ord x l):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAcm data input x atx pr
   dsimp only
   rw[ai,av]
   have fee:=uAsG data input x e dPow hf pr dlog N.middle le_rfl
   have res:=uBRe ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp fee.1 fee.2
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  have hh:=Int.cast_le (R:=ℚ).mpr hΛ
  simp only[Int.cast_zero] at hh
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hh]
 by_cases bc:χ=0
 case neg =>
  apply Bill.f3flat73
  have hχ:((∑x∈S₀,ord x χ:ℤ):ℚ)≤terminalCoordinates A B r 16-
     (terminalCoordinates A B r 17-terminalCoordinates A B r 19)/2-1:=by
    rw[ucW χ S₀ (by dsimp only[S₀];intro x hx;simp[hx])]
    have bound:=ujh _ bc
    have nd:=plane_ne A.layer.den_ne
    have nc:A.terminalCross B≠0:=right_ne_zero_of_mul data.den_ne
    have deg:2*spatialDegree (ext (A.terminalD B))=spatialDegree A.P+spatialDegree B.next:=
     (utx data input.bn input.qn input.q2 input.width).2.2.2.2
    rw[uec _ _ data.den_ne,NativeAlphaData.terminalD,uc8 B.next_ne nc] at deg
    conv_rhs at bound =>
     rw[ux6,uec _ _ (div_ne_zero nd nc),ufz nd nc,spatialDegree_algebraMap]
    have d₁:=congrArg (fun i:ℤ => (i:ℚ)) deg
    have d₂:=(Int.cast_le (R:=ℚ)).mpr bound
    push_cast at d₁ d₂
    change (spatialDegree (rationalDerivative (ux6 A B)):ℚ)≤ (A.layer.den.natDegree:ℤ)-
     ((spatialDegree A.P:ℚ)-(spatialDegree B.next:ℚ))/2-1
    push_cast
    linarith only[d₁,d₂]
  have pt (x:L) :
    let k:=ord x (ext A.terminalK)
    let y:=ord x (ext (A.terminalY B))
    let t:=2*ord x (ext (A.terminalD B))+y
    let g:=ord x (ext (planeMap (A.secondG B)))
    let w:=g-ord x (ext R)
    let i:=ucY D x
    let v:=udQ D x
    let d:=ord x (rationalDerivative f/f)
    0≤1485036*(i)-1406020*(v)+374585*(k)+846610*(t)-353635*(y)-334454*(w)-374585*(g)+374585*(d)+55774*(g-g%16)-59195*(ord x l)+4766*(ord x χ):=by
   obtain ⟨kind,atx⟩:=ujT D input.cap x
   obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
     input.Tn input.norm input.width input.cap input.primitive x atx
   obtain ⟨_,ai,av⟩:=atx.site_values
   let N:=data.pointNumbers x m
   have ft:=hp x
   rw[ai,av] at ft
   have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
    have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
    have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
    omega
   have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
   have me:ord x l=N.middle:=u38 data input x m
   have sp:=uAcm data input x atx pr
   dsimp only
   rw[ai,av]
   have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
    have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
    obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
    have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
    have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
     unfold v₀
     rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
    rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
    omega
   have fee:=(uAFB data x J e gPow dPow df hf pr dlog).2 bc
   have res:=uBRf ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
     (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
   rw[me]
   exact res
  have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
  simp only[←eq] at pay
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
  obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
  have pp:=Int.cast_le (R:=ℚ).mpr pay
  have dd:=Int.cast_le (R:=ℚ).mpr dn
  simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
  linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd,ql,hχ]
 apply Bill.f3zero73
 have pt (x:L) :
   let k:=ord x (ext A.terminalK)
   let y:=ord x (ext (A.terminalY B))
   let t:=2*ord x (ext (A.terminalD B))+y
   let g:=ord x (ext (planeMap (A.secondG B)))
   let w:=g-ord x (ext R)
   let i:=ucY D x
   let v:=udQ D x
   let d:=ord x (rationalDerivative f/f)
   0≤92000*(i)-108053*(v)+30000*(k)+59300*(t)-29300*(y)-3400*(w)-55225*(g)+30000*(d)+2000*(g-g%16):=by
  obtain ⟨kind,atx⟩:=ujT D input.cap x
  obtain ⟨m,pr⟩:=data.point_rows input.p0 input.bn input.qn input.p2 input.q2 input.r2
    input.Tn input.norm input.width input.cap input.primitive x atx
  obtain ⟨_,ai,av⟩:=atx.site_values
  let N:=data.pointNumbers x m
  have ft:=hp x
  rw[ai,av] at ft
  have t:N.firstCoefficient+2*N.crossPolynomial=2*N.terminalDenominator+N.finalSource:=by
   have h:N.firstCoefficient=2*N.secondCoefficient+N.finalSource:=pr.second_factor
   have d:N.terminalDenominator=N.secondCoefficient+N.crossPolynomial:=pr.D_eq
   omega
  have yu:N.initialSource=0∨N.initialSource=1:=pr.first_source_simple
  have me:ord x l=N.middle:=u38 data input x m
  have sp:=uAcm data input x atx pr
  dsimp only
  rw[ai,av]
  have par:(N.middle-(N.secondNumerator-N.firstDirection))%2=0:=by
   have vv:v₀≠0:=mul_ne_zero (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne)
   obtain ⟨y,hy⟩:=(uh9 v₀).mp dlog
   have ny:y≠0:=by intro e;apply vv;rw[hy,e];simp
   have mo:ord x v₀=N.middle+(N.firstDirection-N.secondNumerator):=by
    unfold v₀
    rw[ord_mul x (extend_ne (div_ne_zero nz nn')) (extend_ne data.direction_ne),me,uAAO data x m]
   rw[hy,ord_pow x ny,Nat.cast_ofNat] at mo
   omega
  have fee:=(uAFB data x J e gPow dPow df hf pr dlog).1 bc
  have res:=uBRd ft pr.middle_lower pr.uiX t pr.cross_polynomial_nonneg
    (show 0≤N.initialSource by omega) (show N.initialSource≤1 by omega) pr.first_factor sp par fee
  exact res
 have pay:=Finset.sum_le_sum (s:=S₀) (fun x _ => pt x)
 simp only[←eq] at pay
 simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at pay
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 have pp:=Int.cast_le (R:=ℚ).mpr pay
 have dd:=Int.cast_le (R:=ℚ).mpr dn
 simp only[Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,Int.cast_zero] at pp dd
 linarith only[ii,iv,ik,ir,ie,iw,ig,ic,pp,dd]
private def u4n : ueU :=⟨13,20,-33,0,-20,50,-36,20,0⟩
private theorem uAh8 {j l:ℕ} (lj:l+3≤j) (mid:4≤l) :
    u4n.Good72 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have pr:=uCG7 node sharp ft (by omega) (by omega) lj (by omega) mid pos floor
 simp only[ueU.value,u4n,zero_mul,add_zero]
 linarith only[pr]
private theorem uCX6 {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:64*d≤ -64) (high:yDegree x=1024) (fee:(jm:ℚ)≤1)
  (pay:169*(db:ℤ)+106*dp≤53*k+53*(2*t+y)-106*y-10*(g-w)-53*g+63*i-212*v+53*(64*d)+142*jm)
  {cash:ℕ} {spent:ℤ} (le:spent≤(cash:ℤ))
  (better:166*(db:ℤ)+104*dp≤52*k+52*(2*t+y)-104*y-10*(g-w)-52*g+92*i-208*v+52*(64*d)+320*jm+spent)
  (cap73:46*(db:ℤ)+33*dp≤13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*(64*d)+2*spent)
  (ext0:14*(db:ℤ)+13*dp≤(3)*k+(10)*(2*t+y)+(2)*(g-w)+(-10)*g+(14)*i+(10)*(64*d)+(1)*spent)
  (addL372:12149*(db:ℤ)+12146*dp≤(2135)*k+(10011)*(2*t+y)+(-9997)*y+(2132)*(g-w)+(-9997)*g+(10005)*i+(2)*v+(9999)*(64*d)+(10000)*jm+(1136)*spent):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 left
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL372
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  have l75:=Int.cast_le (R:=ℚ).mpr le
  push_cast at cv dn75 l75
  linarith only[cv,dn75,l75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  have l74:=Int.cast_le (R:=ℚ).mpr le
  push_cast at cv74 dn74 l74
  linear_combination cv74 + (3/2) * ik + (10) * ir - (8) * ig - (2) * iw + (14) * ii + (10) * dn74 + l74
 refine ⟨⟨high,?_,?_⟩,?_⟩ <;> (have dnQ:=Int.cast_le (R:=ℚ).mpr dn;push_cast at dnQ)
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  push_cast at h
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr better
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,fee,l]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have l:=Int.cast_le (R:=ℚ).mpr le
  push_cast at h l
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dnQ,l]

private theorem uABF {v:K[X]} (vn:v≠0) (S:Finset L)
  (hv:terminalSupport (ext (planeMap v))⊆S) :
   (∑ x∈S,ord x (ext (planeMap v)))=(v.natDegree:ℤ):=by
 have nz:planeMap v≠0:=fun he =>
  vn ((IsFractionRing.injective K[X] E) (by simpa [planeMap] using he))
 rw[ucW _ S hv,uec _ _ nz,spatialDegree_algebraMap]

theorem uCYn (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (hj:9≤j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^((2:ℕ)^6))
  (gap:yDegree (terminalCoordinates A B r)=1024) : uoJ A B r:=by
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
          terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have mass:((ucG.Mass (A.secondG B) (alphaY (C A.eta) B.num B.den) S:ℤ):ℚ)≤1:=by
  rcases uAsr (B:=B) input j hj J e Jn en gPow dPow S with ⟨_,hm⟩|⟨low,_⟩|up
  ·exact hm
  ·linarith only[gap,low]
  ·linarith only[gap,up]
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by decide)])
 have dn:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
  rw[ucW _ S Finset.subset_union_right]
  exact utG fn df
 have bound:64*(∑ x∈S,ord x (rationalDerivative f/f))≤ -64:=by clear * - dn;omega
 have cs:=uABF cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=uABF pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have pay:=Finset.sum_le_sum (s:=S)
   (fun x _ => uCYk data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay
 have better:=Finset.sum_le_sum (s:=S)
   (fun x _ => uCYl data input cut pole T₀ (moved data) j hj J e Jn en gPow dPow f df hf x)
 simp only[Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at better
 have le:(∑x∈S,(uhB D cut pole x:ℤ))≤(ujD D cut pole:ℤ):=by
  exact_mod_cast usT D cut pole S
 have gd73:=uAh8 (j:=j) (l:=6) hj (by decide)
 have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 u4n 2 gd73 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
 have gd740:=uCVQ (l:=6) hj rfl
 have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 uAUr 1 gd740 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,uAUr,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
 have gdL372:=T75gL372 (l:=6) hj (by omega)
 have payL372:=Finset.sum_le_sum (s:=S) (fun x _ =>
   urc data input cut pole T₀ (moved data) j 6 T75L372 1136 gdL372 (by decide) hj J e Jn en gPow dPow f df hf x)
 simp only[ueU.due,ueU.value,T75L372,zero_mul,add_zero,
   Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL372
 exact uCX6 ac bound gap mass pay le better pay73 pay740 payL372

private def uAU9 : ueU :=⟨24,23,-12,-5,-23,50,-64,23,0⟩
private theorem uCVm {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    uAU9.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uAv0 node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU9,zero_mul,add_zero]
 have le:(if 0<g then e else 0)≤e:=by split <;> first | exact le_rfl | exact ft.st.en
 linarith only[p,le]
private def uAVA : ueU :=⟨31,31,-14,-6,-31,63,-75,31,0⟩
private theorem uCVn {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    uAVA.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG4 node ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVA,zero_mul,add_zero]
 linarith only[p]
private def uAVC : ueU :=⟨30,30,-13,-6,-30,62,-73,30,0⟩
private theorem uCVp {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=2) :
    uAVC.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG5 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAVC,zero_mul,add_zero]
 linarith only[p]
private def uAVD : ueU :=⟨135,150,-75,-21,-150,276,-350,150,0⟩
private theorem uCVq {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=3) :
    uAVD.Good72 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG6 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAVD,zero_mul,add_zero]
 linarith only[p]
private def uAVB : ueU :=⟨384,368,-224,-80,-367,800,-1024,368,0⟩
private theorem uCVo {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l≤3) :
    uAVB.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uAv0 node ft (by omega) (by omega) lj h mid
 have gd:(32:ℤ)∣g:=(show (2:ℤ)^5∣2^j from pow_dvd_pow _ (by omega)).trans ft.gd
 have gn:0≤g:=by
  rcases ft.cases with t|t
  ·have:=t.1;omega
  ·have:=t.1;omega
 have bound:32*(if 0<g then e else 0)≤g:=by
  have eu:=ft.st.eu
  clear * - gn gd eu
  split <;> omega
 simp only[ueU.value,uAVB,zero_mul,add_zero]
 linarith only[p,bound]
private theorem uA8U {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -4) (lo:64≤yDegree x)
  (pay:76*(db:ℤ)+47*dp≤(24)*k+(23)*(2*t+y)+(-12)*y+(-5)*(g-w)+(-23)*g+(50)*i+(-64)*v+(23)*d)
  (extra:99*(db:ℤ)+62*dp≤31*k+31*(2*t+y)+(-14)*y+(-6)*(g-w)+(-31)*g+63*i+(-75)*v+31*d)
  (limit:1216*(db:ℤ)+752*dp≤384*k+368*(2*t+y)+(-224)*y+(-80)*(g-w)+(-367)*g+800*i+(-1024)*v+368*d)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:(11601*(db:ℤ)+7816*dp≤(3404)*k+(4412)*(2*t+y)+(-2458)*y+(-381)*(g-w)+(-4397)*g+(10005)*i+(-9382)*v+(4400)*d+1000*(fund+2*dp) ∧ 10881*(db:ℤ)+6802*dp≤(3399)*k+(3403)*(2*t+y)+(-2230)*y+(-680)*(g-w)+(-3397)*g+(8746)*i+(-9999)*v+(3398)*d ∧ 16*(db:ℤ)+10*dp≤(5)*k+(5)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-5)*g+(14)*i+(-2)*v+(5)*d+(1)*fund ∧ 96*(db:ℤ)+60*dp≤30*k+30*(2*t+y)+(-13)*y+(-6)*(g-w)+(-30)*g+62*i+(-73)*v+30*d ∧ 1272*(db:ℤ)+883*dp≤(363)*k+(520)*(2*t+y)+(-263)*y+(-26)*(g-w)+(-514)*g+(1002)*i+(-999)*v+(515)*d+(22)*(fund+2*dp)) ∨ d≤ -8 ∧ 8007*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(1)*y+(-500)*(g-w)+(-2499)*g+(3002)*i+(-9999)*v+(2500)*d ∧ 7976*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(-2654)*y+(-469)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d ∧ 196044*(db:ℤ)+196041*dp≤(35516)*k+(160525)*(2*t+y)+(2700)*y+(35513)*(g-w)+(-160510)*g+(1000005)*i+(-176028)*v+(160513)*d+(33334)*fund ∧ 441*(db:ℤ)+285*dp≤135*k+150*(2*t+y)+(-75)*y+(-21)*(g-w)+(-150)*g+276*i+(-350)*v+150*d+4*fund ∧ 116577*(db:ℤ)+77514*dp≤(34946)*k+(42568)*(2*t+y)+(-23215)*y+(-4117)*(g-w)+(-42562)*g+(100002)*i+(-95795)*v+(42563)*d+(521)*(fund+2*dp))
  (ext0:41*(db:ℤ)+26*dp≤(13)*k+(13)*(2*t+y)+(15)*y+(-2)*(g-w)+(-13)*g+(28)*i+(-50)*v+(13)*d)
  (ext1:45*(db:ℤ)+28*dp≤(14)*k+(14)*(2*t+y)+(-15)*y+(-3)*(g-w)+(-13)*g+(17)*i+(-56)*v+(14)*d):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;left;refine ⟨?_,?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (13/2) * ik + (13) * ir + (15) * ie - (15) * ig + (2) * iw + (28) * ii - (50) * iv + (13) * dn74
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext1
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (7) * ik + (14) * ir - (15) * ie - (16) * ig + (3) * iw + (17) * ii - (56) * iv + (14) * dn74
 refine ⟨⟨lo,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr limit
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·rcases added with ⟨addL411,addL83,sa,added,l76⟩|⟨dn8,addL118,addL121,addL449,added,m76⟩
  ·left
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL411
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL83
    have dn75:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv74:=Int.cast_le (R:=ℚ).mpr sa
    have dn74:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at cv74 dn74
    linear_combination cv74 + (5/2) * ik + (5) * ir - (6) * ie - (6) * ig + iw + (14) * ii - (2) * iv + (5) * dn74 + refund
   refine ⟨?_,?_⟩
   ·have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr l76
   have dn:=Int.cast_le (R:=ℚ).mpr dn
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
  ·right
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL118
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL121
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
   refine ⟨?_,?_⟩
   ·have cv:=Int.cast_le (R:=ℚ).mpr addL449
    have dn75:=Int.cast_le (R:=ℚ).mpr dn8
    push_cast at cv dn75
    linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
   refine ⟨?_,?_⟩
   ·have h:=Int.cast_le (R:=ℚ).mpr added
    have dn:=Int.cast_le (R:=ℚ).mpr dn
    push_cast at h dn
    linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]
   have h:=Int.cast_le (R:=ℚ).mpr m76
   have dn:=Int.cast_le (R:=ℚ).mpr dn8
   push_cast at h dn
   linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn]

private def uAUx : ueU :=⟨26,26,-52,-5,-26,47,-79,26,57⟩
private theorem uCVX {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    uAUx.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGr node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAUx,zero_mul,add_zero]
 linarith only[p]
private def uAUy : ueU :=⟨57,57,-114,-11,-57,129,-138,57,99⟩
private theorem uCVY {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    uAUy.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGs node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAUy,zero_mul,add_zero]
 linarith only[p]
private def uAUz : ueU :=⟨19,21,-40,-3,-21,38,-49,21,46⟩
private theorem uCVZ {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=4) :
    uAUz.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCGt node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAUz,zero_mul,add_zero]
 linarith only[p]
private theorem uCVW {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -16) (lo:256≤yDegree x) (fee:2*(jm:ℚ)≤yDegree x+44)
  (pay:83*(db:ℤ)+52*dp≤(26)*k+(26)*(2*t+y)+(-52)*y+(-5)*(g-w)+(-26)*g+(47)*i+(-79)*v+(26)*d+(57)*jm)
  (extra:182*(db:ℤ)+114*dp≤57*k+57*(2*t+y)+(-114)*y+(-11)*(g-w)+(-57)*g+129*i+(-138)*v+57*d+99*jm)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:62*(db:ℤ)+40*dp≤19*k+21*(2*t+y)+(-40)*y+(-3)*(g-w)+(-21)*g+38*i+(-49)*v+21*d+46*jm+1*fund)
  (ext0:16*(db:ℤ)+16*dp≤(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(58)*i+(13)*d+(2)*fund)
  (addL485:5441*(db:ℤ)+5438*dp≤(955)*k+(4483)*(2*t+y)+(-4574)*y+(952)*(g-w)+(-4469)*g+(10005)*i+(-6748)*v+(4471)*d+(10000)*jm+(909)*fund):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL485
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (3/2) * ik + (13) * ir - (10) * ig - (3) * iw + (58) * ii + (13) * dn74 + (2) * refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def uAU6 : ueU :=⟨21,21,-42,-4,-21,28,-58,21,48⟩
private theorem uCVj {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    uAU6.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG0 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU6,zero_mul,add_zero]
 linarith only[p]
private def uAU7 : ueU :=⟨83,83,-166,-16,-83,99,-202,83,233⟩
private theorem uCVk {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    uAU7.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG1 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU7,zero_mul,add_zero]
 linarith only[p]
private def uAU8 : ueU :=⟨7,32,-29,7,-32,52,-52,32,52⟩
private theorem uCVl {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=5) :
    uAU8.Good72 5 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCG2 node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAU8,zero_mul,add_zero]
 linarith only[p]
private theorem uCVi {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -32) (lo:512≤yDegree x) (fee:3*(jm:ℚ)≤yDegree x)
  (pay:67*(db:ℤ)+42*dp≤(21)*k+(21)*(2*t+y)+(-42)*y+(-4)*(g-w)+(-21)*g+(28)*i+(-58)*v+(21)*d+(48)*jm)
  (extra:265*(db:ℤ)+166*dp≤83*k+83*(2*t+y)+(-166)*y+(-16)*(g-w)+(-83)*g+99*i+(-202)*v+83*d+233*jm)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:39*(db:ℤ)+39*dp≤7*k+32*(2*t+y)+(-29)*y+7*(g-w)+(-32)*g+52*i+(-52)*v+32*d+52*jm+5*fund)
  (addL183:7988*(db:ℤ)+5005*dp≤(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6332)*i+(-9999)*v+(2500)*d+(7019)*jm)
  (addL192:7988*(db:ℤ)+5005*dp≤(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-482)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7019)*jm):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL183
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL192
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def uAU3 : ueU :=⟨16,16,-32,-3,-16,32,-45,16,38⟩
private theorem uCVf {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    uAU3.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGx node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU3,zero_mul,add_zero]
 linarith only[p]
private def uAU4 : ueU :=⟨461,461,-922,-87,-461,1185,-1207,461,659⟩
private theorem uCVg {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    uAU4.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGy node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU4,zero_mul,add_zero]
 linarith only[p]
private def uAU5 : ueU :=⟨23,30,-53,-2,-30,64,-43,30,77⟩
private theorem uCVh {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=6) :
    uAU5.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 have p:=uCGz node sharp ft (by omega) (by omega) lj h mid pos floor
 simp only[ueU.value,uAU5,zero_mul,add_zero]
 linarith only[p]
private theorem uCVe {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -64) (lo:2048≤yDegree x) (fee:4*(jm:ℚ)≤yDegree x)
  (pay:51*(db:ℤ)+32*dp≤(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(32)*i+(-45)*v+(16)*d+(38)*jm)
  (extra:1470*(db:ℤ)+922*dp≤461*k+461*(2*t+y)+(-922)*y+(-87)*(g-w)+(-461)*g+1185*i+(-1207)*v+461*d+659*jm)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (added:78*(db:ℤ)+53*dp≤23*k+30*(2*t+y)+(-53)*y+(-2)*(g-w)+(-30)*g+64*i+(-43)*v+30*d+77*jm+1*fund)
  (ext0:16*(db:ℤ)+16*dp≤(3)*k+(13)*(2*t+y)+(3)*(g-w)+(-13)*g+(13)*i+(-14)*v+(13)*d+(5)*jm+(4)*fund)
  (addL228:7978*(db:ℤ)+5005*dp≤(2501)*k+(2504)*(2*t+y)+(-4999)*y+(-472)*(g-w)+(-2499)*g+(6551)*i+(-9999)*v+(2500)*d+(7029)*jm)
  (addL556:12138*(db:ℤ)+12137*dp≤(2133)*k+(10004)*(2*t+y)+(-9999)*y+(2132)*(g-w)+(-9999)*g+(10002)*i+(-9999)*v+(10000)*d+(10001)*jm+(1135)*fund):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL228
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,fee]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL556
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund,fee]
 refine ⟨?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (3/2) * ik + (13) * ir - (10) * ig - (3) * iw + (13) * ii - (14) * iv + (13) * dn74 + (5/4) * fee + (4) * refund
 refine ⟨⟨lo,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[refund,ii,iv,ik,ir,ie,iw,ig,h,dn,fee]

private def uAVE : ueU :=⟨16,16,-32,-3,-16,40,-64,16,15⟩
private theorem uCVs {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    uAVE.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG8 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVE,zero_mul,add_zero]
 linarith only[p]
private def uAVF : ueU :=⟨13,13,-26,-2,-13,15,-31,13,37⟩
private theorem uCVt {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    uAVF.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCG9 node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVF,zero_mul,add_zero]
 linarith only[p]
private def uAVG : ueU :=⟨7000,7000,-14000,-1322,-7000,12008,-17061,7000,19678⟩
private theorem uCVu {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:l=7) :
    uAVG.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCHA node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAVG,zero_mul,add_zero]
 linarith only[p]
private theorem uCVr {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ} {jm:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -128) (lo:2048≤yDegree x) (fee:(jm:ℚ)≤1)
  (pay:51*(db:ℤ)+32*dp≤(16)*k+(16)*(2*t+y)+(-32)*y+(-3)*(g-w)+(-16)*g+(40)*i+(-64)*v+(16)*d+(15)*jm)
  (extra:41*(db:ℤ)+26*dp≤13*k+13*(2*t+y)+(-26)*y+(-2)*(g-w)+(-13)*g+15*i+(-31)*v+13*d+37*jm)
  (added:22322*(db:ℤ)+14000*dp≤7000*k+7000*(2*t+y)+(-14000)*y+(-1322)*(g-w)+(-7000)*g+12008*i+(-17061)*v+7000*d+19678*jm)
  {spent:ℤ} (le:(spent:ℚ)≤cash) (cap73:46*(db:ℤ)+33*dp≤13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent)
  (q76:126*(db:ℤ)+125*dp≤(21)*k+(104)*(2*t+y)+(-99)*y+(20)*(g-w)+(-99)*g+(102)*i+(-99)*v+(100)*d+(100)*jm+(11)*(spent+2*dp)):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;left;refine ⟨⟨lo,?_,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr q76
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le,fee]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]

private def uAU0 : ueU :=⟨11,11,-19,-2,-11,25,-30,11,0⟩
private theorem uCVb {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    uAU0.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGu node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU0,zero_mul,add_zero]
 linarith only[p]
private def uAU1 : ueU :=⟨11,11,-22,-2,-11,23,-28,11,0⟩
private theorem uCVc {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    uAU1.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGv node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU1,zero_mul,add_zero]
 linarith only[p]
private def uAU2 : ueU :=⟨152,152,-304,-28,-152,390,-368,152,0⟩
private theorem uCVd {j l:ℕ} (lj:l+3≤j) (h:2≤l) (mid:4≤l) :
    uAU2.Good j l:=by
 refine ⟨by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp
 have p:=uCGw node sharp ft (by omega) (by omega) lj h mid
 simp only[ueU.value,uAU2,zero_mul,add_zero]
 linarith only[p]
private theorem uCVa {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -16) (lo:4096≤yDegree x)
  (pay:35*(db:ℤ)+22*dp≤(11)*k+(11)*(2*t+y)+(-19)*y+(-2)*(g-w)+(-11)*g+(25)*i+(-30)*v+(11)*d)
  (extra:35*(db:ℤ)+22*dp≤11*k+11*(2*t+y)+(-22)*y+(-2)*(g-w)+(-11)*g+23*i+(-28)*v+11*d)
  (added:484*(db:ℤ)+304*dp≤152*k+152*(2*t+y)+(-304)*y+(-28)*(g-w)+(-152)*g+390*i+(-368)*v+152*d)
  {spent:ℤ} (le:(spent:ℚ)≤cash) (cap73:46*(db:ℤ)+33*dp≤13*k+20*(2*t+y)+(-33)*y+(-20)*g+50*i+(-36)*v+20*d+2*spent)
  (ext0:22*(db:ℤ)+14*dp≤(7)*k+(7)*(2*t+y)+(-7)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (ext1:22*(db:ℤ)+14*dp≤(7)*k+(7)*(2*t+y)+(-6)*y+(-1)*(g-w)+(-7)*g+(8)*i+(-28)*v+(7)*d)
  (addL299:7948*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2499)*g+(2943)*i+(-9999)*v+(2500)*d)
  (addL302:7948*(db:ℤ)+5006*dp≤(2501)*k+(2505)*(2*t+y)+(-4999)*y+(-441)*(g-w)+(-2500)*g+(6551)*i+(-9999)*v+(2500)*d)
  (r76:4232*(db:ℤ)+4231*dp≤(762)*k+(3469)*(2*t+y)+(-4224)*y+(761)*(g-w)+(-3464)*g+(10002)*i+(-3459)*v+(3464)*d+(652)*(spent+2*dp)):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;left;refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL299
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL302
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig]
 refine ⟨?_,?_,?_⟩
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext0
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (7/2) * ik + (7) * ir - (7) * ie - (8) * ig + iw + (8) * ii - (28) * iv + (7) * dn74
 ·have cv74:=Int.cast_le (R:=ℚ).mpr ext1
  have dn74:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv74 dn74
  linear_combination cv74 + (7/2) * ik + (7) * ir - (6) * ie - (8) * ig + iw + (8) * ii - (28) * iv + (7) * dn74
 refine ⟨⟨lo,?_,?_,?_,?_⟩,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr extra
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr added
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr r76
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]
 ·have h:=Int.cast_le (R:=ℚ).mpr cap73
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn,le]

private theorem uCcV {cash:ℚ} {x:ℕ→ℚ} {z:ℚ} {i b v k t y w g a z0 c d:ℤ}
  {db dp dt:ℕ} (ac:Account x z i b v k t y w g a z0 c)
  (dn:d≤ -2) (lo:32≤yDegree x)
  {fund:ℤ} (refund:(fund:ℚ)≤cash)
  (addL664:15061*(db:ℤ)+10686*dp≤(4245)*k+(6441)*(2*t+y)+(-3179)*y+(-130)*(g-w)+(-6426)*g+(10005)*i+(2)*v+(6429)*d+1094*(fund+2*dp))
  (plain:0≤7*k+8*(2*t+y)-4*y-2*(g-w)-7*g+20*i-1*b-19*v+7*d)
  (pay:64*(db:ℤ)+40*dp≤20*k+20*(2*t+y)+(-9)*y+(-4)*(g-w)+(-20)*g+41*i+(-63)*v+20*d)
  (variation:0≤39*k+39*(2*t+y)-77*y-7*(g-w)-36*g+100*i-100*v+39*d+65*b):
  uwU x z db dp dt cash:=by
 obtain ⟨ii,ib,iv,ik,ir,ie,iw,ig,ia,iz,ic⟩:=ac
 right;right;right;right;right;right;right
 refine ⟨?_,?_⟩
 ·have cv:=Int.cast_le (R:=ℚ).mpr addL664
  have dn75:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at cv dn75
  linarith only[cv,dn75,ii,iv,ik,ir,ie,iw,ig,refund]
 refine ⟨lo,?_,?_,?_⟩
 ·have h:=Int.cast_le (R:=ℚ).mpr plain
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]
 ·have h:=Int.cast_le (R:=ℚ).mpr pay
  have dn:=Int.cast_le (R:=ℚ).mpr dn
  push_cast at h dn
  linarith only[ii,iv,ik,ir,ie,iw,ig,h,dn]
 have h:=Int.cast_le (R:=ℚ).mpr variation
 have dn:=Int.cast_le (R:=ℚ).mpr dn
 push_cast at h dn
 linarith only[ii,ib,iv,ik,ir,ie,iw,ig,h,dn]

theorem sum_ll (data:A.TerminalData B r) (input:NativeInputs A r)
  (j:ℕ) (J e:K[X]) (Jn:J≠0) (en:e≠0)
  (gPow:A.secondG B=J^(2^j)) (dPow:B.den=e^(2^j))
  (df₂:(J*e).derivative≠0) (l:ℕ) (hl:1≤l) (lj:l+3≤j)
  (f:EL) (df:rationalDerivative f≠0) (hf:rho data=f^(2^l)):Bill (terminalCoordinates A B r) ((uby.denominator (D.gj 2)).natDegree:ℚ) ∨ uoJ A B r:=by
 have fn:f≠0:=by intro z;exact rho_ne data (by rw[hf,z,zero_pow (by positivity)])
 have hp:=at_frame data input j l (by omega) (.inl lj) J e Jn en gPow dPow f df hf
 by_cases h:l=1
 ·right
  intro cut pole T₀ tn cn pn moved
  left
  let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
           terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
  have ac:=account data input j J e Jn en gPow dPow df₂ S (by
   exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  have cs:=uABF cn S (Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_left))
  have ps:=uABF pn S (Finset.subset_union_right.trans Finset.subset_union_left)
  have small:32≤yDegree (terminalCoordinates A B r):=by
   have le:=uAVH (B:=B) input j J e gPow dPow (r:=r)
   have pw:(2:ℚ)^4≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw]
  have bound:(2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))≤ -2:=by
   have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
    rw[ucW _ S Finset.subset_union_right]
    exact utG fn df
   rw[h,pow_one]
   omega
  have plain:=Finset.sum_le_sum (s:=S) (fun x _=>uCG3 (hp x) (by omega) hl lj h)
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at plain
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVw (uCcW lj h) hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVw,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gdL664:=T75gL664 (l:=l) lj (by omega)
  have payL664:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75L664 1094 gdL664 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L664,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL664
  have refund75:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have variation:=Finset.sum_le_sum (s:=S) (fun x _ =>
   h2VariationRow (hp x) lj h (u26 data input x) (uAB1 data input x))
  simp only[Finset.sum_const_zero,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at variation
  exact uCcV ac bound small refund75 payL664 plain paid variation
 right
 by_cases special:l=6 ∧ yDegree (terminalCoordinates A B r)=1024
 ·obtain ⟨rfl,gap⟩:=special
  exact uCYn data input j J e Jn en gPow dPow df₂ lj f df hf gap
 intro cut pole T₀ tn cn pn moved
 left
 let S:=((basicSites A B ∪ terminalSupport (ext (planeMap cut))) ∪
          terminalSupport (ext (planeMap pole))) ∪ terminalSupport (rationalDerivative f/f)
 have ac:=account data input j J e Jn en gPow dPow df₂ S (by
  exact Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
 have cs:=uABF cn S (Finset.subset_union_right.trans
   (Finset.subset_union_left.trans Finset.subset_union_left))
 have ps:=uABF pn S (Finset.subset_union_right.trans Finset.subset_union_left)
 have bound (w:ℤ) (hw:w≤(2:ℤ)^l) :
   (2:ℤ)^l*(∑ x∈S,ord x (rationalDerivative f/f))≤ -w:=by
  have logdeg:(∑ x∈S,ord x (rationalDerivative f/f))≤ -1:=by
   rw[ucW _ S Finset.subset_union_right]
   exact utG fn df
  have u:=mul_le_mul_of_nonneg_left logdeg (show 0≤(2:ℤ)^l by positivity)
  rw[mul_neg_one] at u
  exact u.trans (neg_le_neg hw)
 have two:2≤l:=by omega
 have h2:(2:ℤ)^2≤2^l:=pow_le_pow_right₀ (by decide) two
 have small:64≤yDegree (terminalCoordinates A B r):=by
  have le:=uAVH (B:=B) input j J e gPow dPow (r:=r)
  have pw:(2:ℚ)^5≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
  linarith only[le,pw]
 by_cases hs:l≤3
 ·have gd:=uCVm lj two hs
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU9 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVn lj two hs
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVA gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVA,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
  have gd73:=uCVo lj two hs
  have limit73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVB gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVB,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at limit73
  have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  rcases (show l=2 ∨ l=3 by omega) with atS|atS
  ·have gd72:=uCVp lj two atS
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAVC 0 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAVC,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   have gd740:=uA8S (l:=l) lj (by omega)
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAA9 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAA9,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
   have gd741:=uA8T (l:=l) lj (by omega)
   have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uABA 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uABA,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay741
   have gd742:=uCVR (l:=l) lj atS
   have pay742:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUs 1 gd742 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUs,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay742
   have gdL83:=T75gL83 (l:=l) lj (by omega)
   have payL83:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L83 0 gdL83 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L83,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL83
   have gdL411:=T75gL411 (l:=l) lj (by omega)
   have payL411:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc75 data input cut pole T₀ (moved data) j l T75L411 1000 gdL411 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L411,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL411
   have goodL:=T75gL76 (l:=l) lj atS
   have payL:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc75 data input cut pole T₀ (moved data) j l T75L76 22 goodL hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L76,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL
   exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inl ⟨payL411,payL83,pay742,extra72,payL⟩) pay740 pay741
  have gd72:=uCVq lj two atS
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAVD 4 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVD,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
  have gd740:=uA8S (l:=l) lj (by omega)
  have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAA9 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAA9,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
  have gd741:=uA8T (l:=l) lj (by omega)
  have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uABA 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uABA,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay741
  have gdL118:=T75gL118 (l:=l) lj (by omega)
  have payL118:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L118 0 gdL118 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L118,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL118
  have gdL121:=T75gL121 (l:=l) lj (by omega)
  have payL121:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L121 0 gdL121 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L121,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL121
  have gdL449:=T75gL449 (l:=l) lj (by omega)
  have payL449:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L449 33334 gdL449 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L449,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL449
  have goodM:=T75gM76 (l:=l) lj atS
  have payM:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75M76 521 goodM hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75M76,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payM
  exact uA8U ac (bound 4 h2) small paid uju limit73 refund72 (Or.inr ⟨bound 8 (by rw[atS];decide),payL118,payL121,payL449,extra72,payM⟩) pay740 pay741
 have late:4≤l:=by omega
 have h4:(2:ℤ)^4≤2^l:=pow_le_pow_right₀ (by decide) late
 have wide (h:4096≤yDegree (terminalCoordinates A B r)) : uwU (terminalCoordinates A B r)
    ((uby.denominator (D.gj 2)).natDegree:ℚ)
    cut.natDegree pole.natDegree T₀.natDegree (ujD D cut pole):=by
  have gd:=uCVb lj two late
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU0 gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU0,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVc lj two late
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU1 gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU1,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
  have gd72:=uCVd lj two late
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAU2 gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAU2,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have gd73:=uAh8 (j:=j) (l:=l) lj late
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l u4n 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
  have gd740:=uCVU (l:=l) lj late
  have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAUv 0 gd740 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAUv,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
  have gd741:=uCVV (l:=l) lj late
  have pay741:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l uAUw 0 gd741 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAUw,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay741
  have gdL299:=T75gL299 (l:=l) lj (by omega)
  have payL299:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L299 0 gdL299 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L299,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL299
  have gdL302:=T75gL302 (l:=l) lj (by omega)
  have payL302:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l T75L302 0 gdL302 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75L302,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL302
  have goodR:=T75gR76 (l:=l) lj late
  have payR:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75R76 652 goodR hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75R76,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payR
  exact uCVa ac (bound 16 h4) h paid uju extra72 refund73 pay73 pay740 pay741 payL299 payL302 payR
 by_cases at4:l=4
 ·rcases uBj7 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=uCVX lj two at4
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAUx gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUx,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVY lj two at4
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAUy gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUy,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVZ lj two at4
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUz 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUz,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   have gd740:=uCVS lj at4
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUt 2 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUt,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
   have gdL485:=T75gL485 (l:=l) lj (by omega)
   have payL485:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L485 909 gdL485 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L485,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL485
   exact uCVW ac (bound 16 h4) lo mass paid uju refund72 extra72 pay740 payL485
  exact wide up
 have h5:(2:ℤ)^5≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at5:l=5
 ·rcases uBj8 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,hi,mass⟩|up
  ·have gd:=uCVj lj two at5
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU6 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU6,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVk lj two at5
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU7 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU7,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVl lj two at5
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAU8 5 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU8,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   have gdL183:=T75gL183 (l:=l) lj (by omega)
   have payL183:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L183 0 gdL183 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L183,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL183
   have gdL192:=T75gL192 (l:=l) lj (by omega)
   have payL192:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L192 0 gdL192 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L192,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL192
   exact uCVi ac (bound 32 h5) lo mass paid uju refund72 extra72 payL183 payL192
  exact wide up
 have h6:(2:ℤ)^6≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 by_cases at6:l=6
 ·rcases uAsr (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨gap,hm⟩|⟨lo,hi,mass⟩|up
  ·exact (special ⟨at6,gap⟩).elim
  ·have gd:=uCVf lj two at6
   have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU3 gd hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU3,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
   have gd71:=uCVg lj two at6
   have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
     utD data input cut pole T₀ (moved data) j l uAU4 gd71 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU4,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
   have refund72:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
    exact_mod_cast usT D cut pole S
   have gd72:=uCVh lj two at6
   have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAU5 1 gd72 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAU5,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
   have gd740:=uCVT lj at6
   have pay740:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l uAUu 4 gd740 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,uAUu,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay740
   have gdL228:=T75gL228 (l:=l) lj (by omega)
   have payL228:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L228 0 gdL228 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L228,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL228
   have gdL556:=T75gL556 (l:=l) lj (by omega)
   have payL556:=Finset.sum_le_sum (s:=S) (fun x _ =>
     urc data input cut pole T₀ (moved data) j l T75L556 1135 gdL556 hl lj J e Jn en gPow dPow f df hf x)
   simp only[ueU.due,ueU.value,T75L556,zero_mul,add_zero,
     Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payL556
   exact uCVe ac (bound 64 h6) lo mass paid uju refund72 extra72 pay740 payL228 payL556
  exact wide up
 have h7:(2:ℤ)^7≤2^l:=pow_le_pow_right₀ (by decide) (by omega)
 rcases uBj4 (B:=B) input j (by omega) J e Jn en gPow dPow S with ⟨lo,mass⟩|up
 ·have at7:l=7:=by
   have le:=uAVH (B:=B) input j J e gPow dPow (r:=r)
   by_contra h
   have pw:(2:ℚ)^11≤2^j:=pow_le_pow_right₀ (by decide) (by omega)
   linarith only[le,pw,lo]
  have gd:=uCVs lj two at7
  have paid:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVE gd hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVE,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at paid
  have gd71:=uCVt lj two at7
  have uju:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVF gd71 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVF,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at uju
  have gd72:=uCVu lj two at7
  have extra72:=Finset.sum_le_sum (s:=S) (fun x _ =>
    utD data input cut pole T₀ (moved data) j l uAVG gd72 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,uAVG,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at extra72
  have refund73:((∑x∈S,(uhB D cut pole x:ℤ):ℤ):ℚ)≤(ujD D cut pole:ℚ):=by
   exact_mod_cast usT D cut pole S
  have gd73:=uAh8 (j:=j) (l:=l) lj (by omega)
  have pay73:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc data input cut pole T₀ (moved data) j l u4n 2 gd73 hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,u4n,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at pay73
  have goodQ:=T75gQ76 (l:=l) lj at7
  have payQ:=Finset.sum_le_sum (s:=S) (fun x _ =>
    urc75 data input cut pole T₀ (moved data) j l T75Q76 11 goodQ hl lj J e Jn en gPow dPow f df hf x)
  simp only[ueU.due,ueU.value,T75Q76,zero_mul,add_zero,
    Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,cs,ps] at payQ
  exact uCVr ac (bound 128 h7) lo.ge mass paid uju extra72 refund73 pay73 payQ
 exact wide up

end
end
end
end ProximityPrize.SubmissionBinaryLower.T60
