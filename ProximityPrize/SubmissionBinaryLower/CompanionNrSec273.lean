import ProximityPrize.SubmissionBinaryLower.IntSumHigh73
import ProximityPrize.SubmissionBinaryLower.CompanionNrFlatEven72
set_option linter.all false
set_option Elab.async false
section ProofsCompanionNrSec273
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSumHigh73
set_option maxRecDepth 19000
set_option maxHeartbeats 280000000 in
private theorem tree73NrSec2 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC mc Pay deepRem Sec:ℤ}
 (M:0 ≤  i)
 (U:0 ≤  -i+e)
 (d0:0 ≤  1-e)
 (a4:0 ≤  H)
 (W:0 ≤  1-i-H)
 (d9:0 ≤  -H+e)
 (a0:0 ≤  a)
 (j:0 ≤  a-z)
 (d1:0 ≤  z)
 (N:0 ≤  1-z)
 (d4:0 ≤  m)
 (a9:0 ≤  2*o+4*g-m)
 (Q:0 ≤  k+2*i-m)
 (w:0 ≤  -2*d+o)
 (e2:0 ≤  1+2*d-o)
 (b9:0 ≤  1-y)
 (b1:0 ≤  -a+2*o+i+y)
 (b3:0 ≤  g)
 (n:0 ≤  yy)
 (p:0 ≤  k+3*i+T)
 (L:0 ≤  1+4*T+π₀)
 (d6:0 ≤  a+3*i+2*m-π₀ ∨ 0 ≤  4*i-e+4*m-π₀)
 (a3:0 ≤  -2*l+4*i+3*m)
 (b8:0 ≤  2*a+2*i+4*R+m)
 (b4:0 ≤  a+d-o+R-g+2*g₁ ∨ 0 ≤  2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0 ≤  -g ∨ 0 ≤  a+2*d-i+e-m+4*g₁)
 (c7:0 ≤  -k+2*a+4*R-4*H+2*xr)
 (b7:0 ≤  k-2*a-4*R+4*H-2*xr)
 (b2:0 ≤  l+2*a-o+4*R-2*g+2*yr)
 (B:0 ≤  -l-2*a+o-4*R+2*g-2*yr)
 (J:0 ≤  a-o+2*R-T-2*g+uu)
 (c8:0 ≤  a-o-yy+R-g+zz)
 (r:0 ≤  -a+o+yy-R+g-zz)
 (n3:0 ≤  xr-yr ∨ 0 ≤  xr)
 (C:0 ≤  yr-uu ∨ 0 ≤  yr-zz)
 (s4:0 ≤  rA)
 (d7:0 ≤  1-rA)
 (h1:0 ≤  rB)
 (e0:0 ≤  1-rB)
 (f4:0 ≤  -2-uu+rB ∨ 0 ≤  uu-rB)
 (j8:0 ≤  -g ∨ 0 ≤  -1+g)
 (n9:0 ≤  -H ∨ 0 ≤  -1+H)
 (f6:0 ≤  -k-2*i ∨ 0 ≤  -2+k+2*i)
 (g8:0 ≤  -k-2*o-4*i-2*R ∨ 0 ≤  -4+k+2*o+4*i+2*R)
 (k0:0 ≤  -k-2*o-2*yy-2*R+2*g-2*rA ∨ 0 ≤  -4+k+2*o+2*yy+2*R-2*g+2*rA)
 (j6:0 ≤  k-2*a-4*g₁-2*rB ∨ 0 ≤  -4-k+2*a+4*g₁+2*rB)
 (n6:0 ≤  -k+2*d+xr+rB ∨ 0 ≤  -2+k-2*d-xr-rB)
 (plusadv12:0 ≤  a+e-i-m ∨ 0 ≤  -m ∨ 0 ≤  (k+2*i-m+z+e-i)-2 ∨ 0 ≤  0-(k+2*i-m+z+e-i))
 (plusaug41:0 ≤  -e ∨ 0 ≤  -g₁ ∨ 0 ≤  o-2*d-1)
 (plusaug42:0 ≤  -e ∨ 0 ≤  g₁-1 ∨ 0 ≤  -o+2*d)
 (plusaug56:0 ≤  -(yr)+(0) ∨ 0 ≤  (yr)-(1))
 (pluscut0:0 ≤  (0)-(R-T) ∨ 0 ≤  (R-T)-(16))
 (pluscut10:0 ≤  (0)-(2*R+2*g₁) ∨ 0 ≤  (2*R+2*g₁)-(2))
 (plusextra7213:0 ≤  (0)-(g₁) ∨ 0 ≤  (g₁)-(2))
 (pluspolar62:0 ≤  2*o+4*g-3*m ∨ 0 ≤  o+2*g-m-i-a-2*R ∧ 0 ≤  -o-2*g+m+i+a+2*R)
 (plusred:0 ≤  -g ∨ 0 ≤  -yy)
 (new73q1:0 ≤ e-i)
 (new73q2:0 ≤ 1-e)
 (new73q3:0 ≤ a-z)
 (new73q5:0 ≤ 1-z)
 (new73q7:0 ≤ 2*o+4*g-m)
 (new73q8:0 ≤ k+2*i-m)
 (new73q9:0 ≤ k+2*i-2*mc)
 (new73q10:0 ≤ 2*mc-m)
 (new73q13:0 ≤ 1+2*d-o)
 (new73q14:0 ≤ 2*o+1-a+i)
 (new73q15:0 ≤ 2*o+y-a+i)
 (new73q16:0 ≤ π₀-4*m-4*i+e)
 (new73q17:0 ≤ g)
 (new73q26:0 ≤ a+2*R+i-mc ∨ 0 ≤ a+2*R+i-o-2*g+m)
 (new73q27:0 ≤ 2*a+2*i+4*R+m)
 (new73q40:0 ≤ e-H)
 (new73q42:uu ≤ o+2*g+T-a-2*R ∧ o+2*g+T-a-2*R ≤ uu)
 (new73q43:2*yr ≤ o+2*g-l-2*a-4*R ∧ o+2*g-l-2*a-4*R ≤ 2*yr)
 (new73q44:zz ≤ o+g+yy-a-R ∧ o+g+yy-a-R ≤ zz)
 (new73q46:0 ≤ yr-xr ∨ 0 ≤ yr)
 (new73q49:0 ≤ zz-uu ∨ 0 ≤ zz-yr)
 (new73q52:0 ≤ -e ∨ 0 ≤ g-1 ∨ 0 ≤ -y)
 (new73q53:0 ≤ yy)
 (new73q55:0 ≤ 2*i-l ∨ 0 ≤ 2*m-o-2*g+2*i-l)
 (new73q56:0 ≤ 3*m+4*i-2*l)
 (pd1:0 ≤ deepRem)
 (pd4:0 ≤ R-T-deepRem-Pay)
 (pd100:0 ≤  Pay-(0) ∨ 0 ≤ (-32)-R+T)
 (sg2:0 ≤ Sec+2-g₁)
 (sg3:0 ≤ Sec)
 (bad62:1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*Sec<0)
 (extra178:0 ≤ (0)-(R-T-deepRem) ∨ 0 ≤ (R-T-deepRem)-(64))
 (extra179:0 ≤ (0)-(deepRem) ∨ 0 ≤ (deepRem)-(32))
 (extra181:0 ≤ (-1)-(R) ∨ 0 ≤ (R)-(0))
 (extra182:0 ≤ (-1)-(d) ∨ 0 ≤ (d)-(0)):False:=by
 exact IntSumHigh73.sumFalse
  (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf yy)) (.branch 11 (.leaf R) (.leaf H))) (.branch 14 (.branch 13 (.leaf T) (.leaf v)) (.branch 15 (.leaf g) (.leaf e))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 22 (.branch 21 (.leaf uu) (.leaf zz)) (.branch 23 (.leaf y) (.leaf g₁)))) (.branch 28 (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))) (.branch 30 (.branch 29 (.leaf rC) (.leaf mc)) (.branch 31 (.leaf Pay) (.branch 32 (.leaf deepRem) (.leaf Sec)))))))
  (.branch 45 (.branch 22 (.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15))))) (.branch 3 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.branch 4 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15)))) (.branch 7 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))))) (.branch 9 (.leaf (.le (.num 0) (.var 6))) (.branch 10 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))) (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.branch 15 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))))) (.branch 19 (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.branch 18 (.leaf (.le (.num 0) (.var 14))) (.leaf (.le (.num 0) (.var 9))))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12)))) (.branch 21 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17)))))))))) (.branch 33 (.branch 27 (.branch 24 (.branch 23 (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14)) (.mulL 2 (.var 23)))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.var 16)) (.mulL 8 (.var 23)))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.mulL 2 (.var 4))) (.var 7)) (.var 15)) (.var 16)) (.mulL 4 (.var 23)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))) (.branch 30 (.branch 28 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 29 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 31 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))))))) (.branch 39 (.branch 36 (.branch 34 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.branch 35 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.le (.num 0) (.var 26))))) (.branch 37 (.leaf (.le (.num 0) (.sub (.num 1) (.var 26)))) (.branch 38 (.leaf (.le (.num 0) (.var 27))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 27))))))) (.branch 42 (.branch 40 (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 20)) (.var 27))) (.le (.num 0) (.sub (.var 20) (.var 27))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))))) (.branch 43 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.add (.neg (.num 2)) (.var 0)) (.mulL 2 (.var 7)))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 10)))))) (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 26)))) (.le (.num 0) (.add (.sub (.add (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 26)))))))))))) (.branch 68 (.branch 56 (.branch 50 (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 27)))) (.le (.num 0) (.add (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 27)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL 2 (.var 4))) (.var 18)) (.var 27))) (.le (.num 0) (.sub (.sub (.sub (.add (.neg (.num 2)) (.var 0)) (.mulL 2 (.var 4))) (.var 18)) (.var 27)))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))) (.branch 49 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 23) (.num 1))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))))))))) (.branch 53 (.branch 51 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.num 0))) (.le (.num 0) (.sub (.var 19) (.num 1))))) (.branch 52 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 16))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.mulL 2 (.var 10)) (.mulL 2 (.var 23))))) (.le (.num 0) (.sub (.add (.mulL 2 (.var 10)) (.mulL 2 (.var 23))) (.num 2))))))) (.branch 54 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 23))) (.le (.num 0) (.sub (.var 23) (.num 2))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10))))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))))))) (.branch 62 (.branch 59 (.branch 57 (.leaf (.le (.num 0) (.sub (.var 15) (.var 7)))) (.branch 58 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))))) (.branch 60 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.branch 61 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16))))))) (.branch 65 (.branch 63 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.mulL 2 (.var 29))))) (.branch 64 (.leaf (.le (.num 0) (.sub (.mulL 2 (.var 29)) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))))) (.branch 66 (.leaf (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 5)) (.num 1)) (.var 3)) (.var 7)))) (.branch 67 (.leaf (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 5)) (.var 22)) (.var 3)) (.var 7)))) (.leaf (.le (.num 0) (.add (.sub (.sub (.var 17) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15))))))))) (.branch 79 (.branch 73 (.branch 70 (.branch 69 (.leaf (.le (.num 0) (.var 14))) (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.var 29))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.var 5)) (.mulL 2 (.var 14))) (.var 16)))))) (.branch 71 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.branch 72 (.leaf (.le (.num 0) (.sub (.var 15) (.var 11)))) (.leaf (.both (.le (.var 20) (.sub (.sub (.add (.add (.var 5) (.mulL 2 (.var 14))) (.var 12)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.sub (.sub (.add (.add (.var 5) (.mulL 2 (.var 14))) (.var 12)) (.var 3)) (.mulL 2 (.var 10))) (.var 20))))))) (.branch 76 (.branch 74 (.leaf (.both (.le (.mulL 2 (.var 19)) (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 1)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10)))) (.le (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 1)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 2 (.var 19))))) (.branch 75 (.leaf (.both (.le (.var 21) (.sub (.sub (.add (.add (.var 5) (.var 14)) (.var 9)) (.var 3)) (.var 10))) (.le (.sub (.sub (.add (.add (.var 5) (.var 14)) (.var 9)) (.var 3)) (.var 10)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 18))) (.le (.num 0) (.var 19)))))) (.branch 77 (.leaf (.alt (.le (.num 0) (.sub (.var 21) (.var 20))) (.le (.num 0) (.sub (.var 21) (.var 19))))) (.branch 78 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 14) (.num 1))) (.le (.num 0) (.neg (.var 22)))))) (.leaf (.le (.num 0) (.var 9))))))) (.branch 85 (.branch 82 (.branch 80 (.leaf (.alt (.le (.num 0) (.sub (.mulL 2 (.var 7)) (.var 1))) (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 16)) (.var 5)) (.mulL 2 (.var 14))) (.mulL 2 (.var 7))) (.var 1))))) (.branch 81 (.leaf (.le (.num 0) (.sub (.add (.mulL 3 (.var 16)) (.mulL 4 (.var 7))) (.mulL 2 (.var 1))))) (.leaf (.le (.num 0) (.var 31))))) (.branch 83 (.leaf (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.var 31)) (.var 30)))) (.branch 84 (.leaf (.alt (.le (.num 0) (.sub (.var 30) (.num 0))) (.le (.num 0) (.add (.sub (.neg (.num 32)) (.var 10)) (.var 12))))) (.leaf (.le (.num 0) (.sub (.add (.var 32) (.num 2)) (.var 23))))))) (.branch 88 (.branch 86 (.leaf (.le (.num 0) (.var 32))) (.branch 87 (.leaf (.lt (.add (.add (.sub (.sub (.add (.add (.sub (.mulL 1 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 4 (.var 7))) (.mulL 3 (.var 32))) (.num 0))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.var 10) (.var 12)) (.var 31)))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.var 31)) (.num 64))))))) (.branch 89 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 31))) (.le (.num 0) (.sub (.var 31) (.num 32))))) (.branch 90 (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.num 0))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 0))))))))))))
  (.step 46 (.step 45 (.step 43 (.step 24 (.step 34 (.step 39 (.sum 16 21 0x441e4426404e440a205c443c740e54ac5056f4aa447e603024103c782c2c447c305a4420440464001436) (.step 51 (.sum 16 15 0x2066844a4044243c540e34ac94aa603024101c780c2c305a204ea4002492) (.sum 16 15 0x247c244a6066440e9056247e203044100c78141a6426105a9420941e2c2e))) (.sum 16 22 0xc1e544a240a105c5c0e44ac4424c4aa1c7e60301c101c78142c1c7c305a0c2024048c000c36449540442492)) (.step 42 (.sum 16 17 0x14041830205ca40e54ac444af4aa647e2c2c647c305a10563400440a143620545410) (.step 25 (.sum 16 17 0x141a3c781030105c240e24ac344a64aae032142c205a40566400240a0c3648541c2e) (.step 34 (.step 51 (.sum 17 21 0x141c1e3c080c040b8e0443a071d2b0a83d54aa7033390f0c894405a2a10181598800448e0a1b1d24940a85c2e) (.sum 17 14 0x78f4083022252c199081d041e120d0816a084108564208040c9684c542e)) (.sum 15 18 0xe0808308848f0392562c1ec955112a022205a5840815b60010324924815221f1c2e))))) (.step 34 (.step 51 (.sum 16 15 0xc1850660c2e1856343a240e34ac94aa6422643c1400141214266044341c) (.step 21 (.sum 16 19 0x141280662c282c868044405c340e44acc4aa843c444c1400502a84882436840844922c726426) (.step 54 (.sum 20 20 0x10488100660f4281406c600440805c3840e304ac904aa6043c0844c0f02a0bc702841c03c0a044360cc08304920841034426) (.step 24 (.sum 19 18 0x420d080660385020110c207184ac73800210f0702d0182a80060711280e382406c909501124852500a426) (.step 79 (.sum 18 18 0x9128105a241981c282c1115c0e3d2b2d4aa2d0f0989e060a80830390702c70161b05c921b040e426) (.step 87 (.step 88 (.sum 12 3 0x8b08668ae) (.step 83 (.sum 18 17 0xc2e1129040a639038c4ac211f0847e102c074003027848300d0709470301b244a8090404426) (.sum 12 2 0x8a6866))) (.sum 18 16 0x30b840ae11288e40e312b0847c211f874003027848300d0709470301b244a8090404426))))))) (.sum 15 14 0xa0044244874503925664aa18290110a09443e20ac30b920e1418))) (.step 39 (.step 43 (.step 75 (.step 77 (.sum 15 18 0x1a0114784830c138a0724ac412d92a9a1e1c141859513102e143a20acd098a3b309a) (.step 77 (.sum 14 11 0xc02413a09a50f1c1e51310563011c205098c0c) (.sum 13 9 0x109aa4231e209d43c60a51320ad426))) (.sum 15 15 0x82592421c78809c903925664aa887830b2226241e2874815a213241c)) (.step 75 (.step 51 (.sum 17 18 0x148102096382e2c138681c74acaa55050516878342c92265108828744412520c0b0d830acb066) (.step 34 (.sum 16 18 0x14341c043c91085c3844340e34ac94aa2c8014220c4c343a28960c0c4c261c0244061066) (.sum 15 14 0xa0044244874503925664aa18290110a09443e20ac30b920e1418))) (.step 21 (.sum 17 18 0x28246480502715038c95924aa604b290f03808302a522621088c8741c86102b1109828001c28) (.step 51 (.sum 16 18 0x14123480704e240e34ac94aa6096743c2478082a744c343a0c0a342614000c0620660c28) (.step 24 (.sum 19 18 0x9e3b02c70179007e1382607184ac32060c0258fe1e0585a148f00a0a956260806630875212a0ee1302c28) (.sum 20 18 0xe4761e470174803f04e2240e304ac0c830600963f43c0b05a07c780502a5544c100663043a904a83b42605428)))))) (.step 43 (.step 53 (.step 40 (.step 33 (.step 41 (.step 79 (.step 89 (.step 49 (.sum 15 14 0x8310c2e41645200a38209e2958d2a8a1c204280a431e0a3b1436) (.step 49 (.sum 12 2 0x86286a) (.sum 15 14 0xa380c2e4164418904f14042958d2a8a1c204280a431e0a3b1436))) (.sum 18 17 0x605009280606a0c17030562027834740d2b094aa0616864781913094384810aa052302c8ac36)) (.step 89 (.step 42 (.step 49 (.sum 14 12 0x418a47a51d947052b34aa31e0c2e41520b2520109e) (.step 49 (.sum 12 2 0x86286a) (.sum 14 12 0x502247a51d94acd2a8c7830b905482c90624279406))) (.sum 15 13 0x147c20ac5048a5634aa20a851f8a400c2c28f050020280c8c)) (.sum 15 17 0x2050816481a882e247828e852b1a55085a48f49130a1c2042c0a4415904f1c36))) (.step 49 (.sum 12 3 0x862852c8e) (.step 49 (.sum 12 2 0x86286a) (.sum 14 11 0x140881a906270614acd2a885a51310523281476)))) (.step 41 (.step 79 (.step 24 (.step 89 (.sum 17 11 0x191e85940c06a1a4004278c06064ac9255182c8c8ec1c78) (.sum 14 7 0x20b281a885a513104230da052)) (.step 89 (.sum 15 9 0x1476194101a8a38083028f452b1a5520b2) (.sum 14 7 0x20b281a885a513104230da052))) (.step 89 (.step 42 (.step 49 (.sum 14 12 0x418a47a51d947052b34aa31e0c2e41520b2520109e) (.step 49 (.sum 12 2 0x86286a) (.sum 14 12 0x502247a51d94acd2a8c7830b905482c90624279406))) (.sum 15 13 0x147c20ac5048a5634aa20a851f8a400c2c28f050020280c8c)) (.sum 14 7 0x20b281a885a513104230da052))) (.step 49 (.sum 12 3 0x862852c8e) (.step 49 (.sum 12 2 0x86286a) (.sum 14 11 0x140881a906270614acd2a885a51310523281476))))) (.step 41 (.step 33 (.step 79 (.sum 15 16 0x481081aa0281cac9954703842d141ec0a4e278a264042284090d8e402438) (.step 24 (.sum 14 11 0x103081aa05032b1caa507889e30394182159420) (.sum 15 17 0x830c0d5014125664aa28e0216920f1408413c9039e0c144c20ac9080a031480))) (.step 42 (.step 24 (.sum 15 16 0x180101a90280c0e2958d2a90180c2c183c41510291c182084308061b0c12) (.step 83 (.sum 16 18 0x24a220a6a06a2426240e24ac24a464aa2470085a1030142c30546052144c241830421c36) (.step 76 (.step 34 (.sum 14 13 0x140052b34aa90f14188110c2e504948031e1414829943a) (.sum 17 20 0x2240171e980a0241e621e09038c95924aa2209170b98130a052321d09131814c3042121008170586cc044)) (.step 55 (.sum 12 2 0x86e850) (.sum 16 19 0x1056a06a406e1030240e24ac64aa2470085a4440242c305440986052144c30421c36547a2438))))) (.step 69 (.sum 14 7 0x108a30ba05431fa41e815a420) (.sum 15 12 0x481081aa028240610a82169045341e4830513102b3420)))) (.step 49 (.sum 12 3 0x862852c8e) (.step 49 (.sum 12 2 0x86286a) (.sum 14 11 0x140881a906270614acd2a885a51310523281476))))) (.step 41 (.step 40 (.step 83 (.step 42 (.step 90 (.sum 14 5 0x205052020b431e0c14) (.sum 14 13 0x1c7c429885641520b450394ac52934aa71f94a230b1426)) (.sum 15 13 0x147c20ac5048a5634aa20a851f8a400c2c28f050020280c8c)) (.step 44 (.step 90 (.sum 14 5 0x205052020b431e0c14) (.sum 16 14 0xc78185608581424140e34ac94aa14461c2c142e60b4541830502412)) (.step 34 (.sum 14 13 0x140052b34aa90f14188110c2e504948031e1414829943a) (.sum 15 15 0x520082b14ac695450610220c2e2824912082c0c782874505121f5400)))) (.step 90 (.step 33 (.step 42 (.sum 14 12 0x3020c1ee148c2ca151c188140c0c8108c2050d9438) (.step 34 (.step 51 (.sum 14 15 0xc1890f14acd2a941e811206650e8c2e920205051d142082d0854) (.sum 17 14 0x1858440840330810a083c1493802b190b8e8300c782206050da08408426)) (.sum 14 14 0x306204452b34aa507947450e8c2e9272480508243e82d0854))) (.step 50 (.step 42 (.sum 14 13 0xc08307b8528108c2ca151c188140c0c8190c2050d9438) (.step 34 (.step 51 (.sum 14 15 0xc1890f14acd2a941e811206650e8c2e920205051d142082d0854) (.sum 16 11 0x104224084066841e3c1880563c2e240c0c3644268420)) (.sum 14 14 0x306204452b34aa507947450e8c2e9272480508243e82d0854))) (.step 89 (.step 54 (.step 69 (.sum 16 10 0x108a241e0c7e44080c2e448040b24406242080b4) (.sum 16 10 0x108a241e44080c2e086c448040b24406242080b4)) (.sum 13 12 0x42b32b3954c1e436b0e985cc0e6405061841064)) (.sum 15 10 0x42b241e40a4c2c9a4010426818908061b60b4)))) (.step 47 (.step 48 (.sum 15 12 0x10c0415860724acc95430b8a1640b438242179a0c1c00) (.step 48 (.sum 12 2 0x86086a) (.sum 15 10 0x83010562958d2a86170c2c8168504920c1400))) (.step 47 (.sum 15 11 0x217882b140e495992a8617142c81685049a0c1400) (.step 47 (.step 48 (.sum 14 13 0xc1e4158c0e52b34aa30b8c2030b20b4b04a05e8182c00) (.step 48 (.sum 12 2 0x86086a) (.sum 15 10 0x83010562958d2a86170c2c8168504920c1400))) (.sum 15 11 0x506882b105e2958d2a86170c2c81685009a0c1400)))))) (.step 90 (.sum 14 7 0xc0830794803080c0c214a0b4) (.step 48 (.sum 12 3 0xc8e852860) (.step 48 (.sum 12 2 0x86086a) (.sum 15 10 0x83010562958d2a86170c2c8168504920c1400)))))) (.step 34 (.step 51 (.sum 16 15 0xc1850660c2e1856343a240e34ac94aa6422643c1400141214266044341c) (.step 21 (.sum 16 19 0x141280662c282c868044405c340e44acc4aa843c444c1400502a84882436840844922c726426) (.step 24 (.step 47 (.sum 17 18 0x48f0804e4033070a0889484764256200c20088843c102d060a908742c04c254101788838a426) (.step 47 (.sum 20 18 0x802a4e04e52066084284a44a3440e344ac4a030520440443c0205a05ca02943a084029c4a83085e0f41c36426) (.step 47 (.sum 19 18 0x323c1404e100cc130a05e020448c30958400c180221c43c140b4120a8c21d284769095040178820e12426) (.sum 19 18 0x1da3e1a04e180cc0f1e062250840e48958a00c0d0221c05e768fc1c1685e500d43a38805b12a0820e0c426)))) (.step 47 (.sum 18 18 0xf1d8c04e281982428211288c0e312b0383060110c43c08168202a310e84c02912a0485e15070e426) (.step 47 (.sum 17 18 0x80bc804e4033070a08894840e4256080c20088843c102d060a908748402c2540b0108838a426) (.step 47 (.sum 20 18 0x7ca02104e10066054280b44a2240e304ac0c830420442143c0b05a0502a2143a2c476904a81e05e1741c1d426) (.sum 18 18 0x31f0b04e18198805e2903924ac100c24044650f00c7e161683c78490e96402d92a0640429071f426))))))) (.sum 15 14 0xa0044244874503925664aa18290110a09443e20ac30b920e1418))))) (.step 44 (.step 43 (.step 34 (.step 39 (.sum 14 15 0xc18b078c3431e141450f0c0c5099c00b082406413905c815941c) (.step 42 (.sum 14 18 0x2150c1030d0c1e308143a70394ac509b4aa8112406700104e912905c524641c) (.sum 14 12 0x4158c1030d1c1e7080c0e2152406700144a417141c))) (.step 33 (.step 40 (.step 90 (.sum 14 5 0x205052020b431e0c14) (.sum 16 14 0xc78185608581424140e34ac94aa14461c2c142e60b4541830502412)) (.sum 16 18 0x2406849c0c34343a340e34ac204294aa44826400344a305c80440c2e843e0c18641c2050)) (.sum 15 17 0x449c2868b08121d443e581c92b082164aa880d700160f344a60b90110608541c))) (.step 34 (.step 51 (.sum 16 15 0xc1850660c2e1856343a240e34ac94aa6422643c1400141214266044341c) (.step 21 (.sum 15 20 0x190c81112134c02a80850e8e0f140e2958d2a9223243c20549090e10105818188198614141c) (.step 25 (.sum 16 11 0x2416242684027c044446c032082a4424205840660c28) (.step 54 (.sum 16 21 0x1c12804464266c028404443a1c1e2c0e44ac4446843c182a303244241c202058106cc4a840661c28141c) (.step 45 (.sum 17 22 0x30800c0447a2519010c874640e32560b0d0688cc43c1c15260c9480c505a1a120616090d924a810330f0a0a0b81c1c) (.sum 22 21 0x1b4a0840111864262c61684b4824210e81e40e4f92b069c342411321043c0f40a83d032699019204124201b3ba4a81a81983d42834c171d441c)))))) (.sum 15 14 0xa0044244874503925664aa18290110a09443e20ac30b920e1418))) (.step 43 (.step 34 (.step 39 (.sum 14 15 0xc18b078c3431e141450f0c0c5099c00b082406413905c815941c) (.step 42 (.sum 14 18 0x2150c1030d0c1e308143a70394ac509b4aa8112406700104e912905c524641c) (.sum 14 12 0x4158c1030d1c1e7080c0e2152406700144a417141c))) (.sum 15 15 0x520082b14ac695450610220c2e2824912082c0c782874505121f5400)) (.step 34 (.step 51 (.sum 16 15 0xc1850660c2e1856343a240e34ac94aa6422643c1400141214266044341c) (.step 21 (.step 75 (.step 90 (.step 40 (.sum 14 5 0x205052020b431e0c14) (.sum 16 17 0xc700c101434343a3c0e34ac94aa0c04443c0c2044260c1e404420962050341c4406)) (.sum 15 13 0x10b4212c70e8e071cac995490f12130c3428448110a0e2406)) (.sum 14 14 0x301102a50e940e52b34aa50f10965098c284112066321941c)) (.step 54 (.step 75 (.step 90 (.step 40 (.sum 14 5 0x205052020b431e0c14) (.sum 16 17 0xc700c101434343a3c0e34ac94aa0c04443c0c2044260c1e404420962050341c4406)) (.sum 15 13 0x10b4212c70e8e071cac995490f12130c3428448110a0e2406)) (.sum 16 16 0xc00206c1410543a640e54acf4aa943c182a54261c281c70904420661096541c)) (.step 24 (.step 55 (.sum 17 22 0x200dcc05c2e05210e9081c84acc2003112ac0d9043c2c15300c0484064341213170a0483d84a880222019bb80ce41c) (.sum 20 23 0x16412284483c05c24c0a4843a3240e484acde4003c44a9206c9043c140582482a6c0301e4341642624c282806ed84a890044180669cc064e41c)) (.step 25 (.sum 15 20 0x185830406050c3a481c72b2655344a70d850f3019082a38697000614305c2088419b6034c1c) (.step 52 (.step 45 (.sum 18 21 0x34740c0c27400310e89068312b0941261128c06c610f244a81c0a8d0321b0d0585a1d0a0d05c60110406669018641c) (.sum 22 21 0x1b4a0840111864262c61684b4824210e81e40e4f92b069c342411321043c0f40a83d032699019204124201b3ba4a81a81983d42834c171d441c)) (.sum 18 21 0x2868040c184003d0e8c40e3d2b0341221128f06c790f2d4a8180a88032110d0b426190a0805c78110506641018d41c))))))) (.sum 15 14 0xa0044244874503925664aa18290110a09443e20ac30b920e1418)))))
  ⟨⟨⟨⟨⟨⟨M,U⟩,⟨d0,⟨a4,W⟩⟩⟩,⟨⟨d9,⟨a0,j⟩⟩,⟨d1,⟨N,d4⟩⟩⟩⟩,⟨⟨⟨a9,Q⟩,⟨w,⟨e2,b9⟩⟩⟩,⟨⟨b1,⟨b3,n⟩⟩,⟨p,⟨L,d6⟩⟩⟩⟩⟩,⟨⟨⟨⟨a3,b8⟩,⟨b4,⟨A,c7⟩⟩⟩,⟨⟨b7,⟨b2,B⟩⟩,⟨J,⟨c8,r⟩⟩⟩⟩,⟨⟨⟨n3,⟨C,s4⟩⟩,⟨d7,⟨h1,e0⟩⟩⟩,⟨⟨f4,⟨j8,n9⟩⟩,⟨f6,⟨g8,k0⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨j6,n6⟩,⟨plusadv12,⟨plusaug41,plusaug42⟩⟩⟩,⟨⟨plusaug56,⟨pluscut0,pluscut10⟩⟩,⟨plusextra7213,⟨pluspolar62,plusred⟩⟩⟩⟩,⟨⟨⟨new73q1,⟨new73q2,new73q3⟩⟩,⟨new73q5,⟨new73q7,new73q8⟩⟩⟩,⟨⟨new73q9,⟨new73q10,new73q13⟩⟩,⟨new73q14,⟨new73q15,new73q16⟩⟩⟩⟩⟩,⟨⟨⟨⟨new73q17,new73q26⟩,⟨new73q27,⟨new73q40,new73q42⟩⟩⟩,⟨⟨new73q43,⟨new73q44,new73q46⟩⟩,⟨new73q49,⟨new73q52,new73q53⟩⟩⟩⟩,⟨⟨⟨new73q55,⟨new73q56,pd1⟩⟩,⟨pd4,⟨pd100,sg2⟩⟩⟩,⟨⟨sg3,⟨bad62,extra178⟩⟩,⟨extra179,⟨extra181,extra182⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 21000000 in
theorem r73NrSec2 (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (red72:g₁=0∨zd=0) (sec72:(g₁-zd)%2=0 ∧ g₁%2=0)
 (rootLoc:(R-T)%32=0)
 (Pay:ℤ) (rootPaid:R-T-(R-T)%64≤Pay)
 (sec:ℤ) (secMore:g₁%2=0 ∧ zd%2=0 ∧ g₁-g₁%4≤sec)
 (common67:d+2*min g g₁≤P)
 (hard72:e=1→i=0→∀ j:ℤ,o=2*j→m≤a∨2*m≤h)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤1*k-1*l+1*a+2*d-1*o-1*(a%2)+4*i+3*sec:=by
 have use70NrRoot:=r70NrRoot r pr (R-T) (by clear * - rootLoc;omega) common67 strong67
 have use70NrFourthFlat:=r70NrFourthFlat r pr (by clear * - rootLoc;omega) common67 strong67
 have use68NrFlat:=r68NrFlat r pr (by clear * - rootLoc;omega) common67 strong67
 have use71NrEighthFlat:=r71NrEighthFlat r pr (by clear * - rootLoc;omega) common67 strong67
 have use65nr:=r65nr r pr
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
 have r15:=r.data.second_source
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
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have hardZ:=fun en iz=>hard72 en iz d
 have base72:=r72NrFlatEven r pr red72 sec72 (by clear * - rootLoc;omega) common67 strong67
 by_contra! bd73
 refine tree73NrSec2 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=(xr%2)) (rC:=(yr%2)) (mc:=((m+1)/2)) (Pay:=(R-T-(R-T)%64)) (deepRem:=((R-T)%64)) (Sec:=(g₁-g₁%4)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - yr0;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tw;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ex;omega
 ·clear * - r32;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * - sec72;omega
 ·clear * - r20 r8;omega
 ·clear * - red;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - r7 r6 r13;omega
 ·clear * - r7 r6 r13;omega
 ·clear * - r23;omega
 ·clear * - r27;omega
 ·clear * - r21 r8;omega
 ·clear * - r21 r8 r10 r9;omega
 ·clear * - hh;omega
 ·clear * - eu;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - tx ty tz;omega
 ·clear * - tu tv tw;omega
 ·clear * - r0 r13 r29 r27;split_ifs at r29 <;> omega
 ·clear * - yr0;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r8 r12 r9;omega
 ·clear * - rootLoc rootPaid;omega
 ·clear * - rootLoc rootPaid;omega
 ·clear * - rootLoc rootPaid;omega
 ·clear * - rGG secMore sec72;omega
 ·clear * - rGG secMore sec72;omega
 ·clear * - bd73 secMore rootPaid;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionNrSec273

section ProofsCompanionNrSec473
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedVariables false
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
open Companion32
open ProximityPrize.SubmissionBinaryLower.IntSumHigh73
set_option maxRecDepth 19000
set_option maxHeartbeats 280000000 in
private theorem tree73NrSec4 {k l s a d o z i b yy R H T v g e m π₀ xr yr uu zz y g₁ zd P rA rB rC mc Pay deepRem Sec:ℤ}
 (M:0 ≤  i)
 (j4:0 ≤  b)
 (U:0 ≤  -i+e)
 (d0:0 ≤  1-e)
 (a4:0 ≤  H)
 (W:0 ≤  1-i-H)
 (d9:0 ≤  -H+e)
 (a0:0 ≤  a)
 (j:0 ≤  a-z)
 (d1:0 ≤  z)
 (N:0 ≤  1-z)
 (d4:0 ≤  m)
 (a9:0 ≤  2*o+4*g-m)
 (Q:0 ≤  k+2*i-m)
 (w:0 ≤  -2*d+o)
 (e2:0 ≤  1+2*d-o)
 (b9:0 ≤  1-y)
 (b1:0 ≤  -a+2*o+i+y)
 (b3:0 ≤  g)
 (n:0 ≤  yy)
 (p:0 ≤  k+3*i+T)
 (L:0 ≤  1+4*T+π₀)
 (d6:0 ≤  a+3*i+2*m-π₀ ∨ 0 ≤  4*i-e+4*m-π₀)
 (a3:0 ≤  -2*l+4*i+3*m)
 (b8:0 ≤  2*a+2*i+4*R+m)
 (b4:0 ≤  a+d-o+R-g+2*g₁ ∨ 0 ≤  2+2*a+4*d-2*o+2*i+4*R-2*e-m+8*g₁)
 (A:0 ≤  -g ∨ 0 ≤  a+2*d-i+e-m+4*g₁)
 (c7:0 ≤  -k+2*a+4*R-4*H+2*xr)
 (b7:0 ≤  k-2*a-4*R+4*H-2*xr)
 (b2:0 ≤  l+2*a-o+4*R-2*g+2*yr)
 (B:0 ≤  -l-2*a+o-4*R+2*g-2*yr)
 (J:0 ≤  a-o+2*R-T-2*g+uu)
 (a8:0 ≤  -a+o-2*R+T+2*g-uu)
 (c8:0 ≤  a-o-yy+R-g+zz)
 (r:0 ≤  -a+o+yy-R+g-zz)
 (n3:0 ≤  xr-yr ∨ 0 ≤  xr)
 (C:0 ≤  yr-uu ∨ 0 ≤  yr-zz)
 (s4:0 ≤  rA)
 (d7:0 ≤  1-rA)
 (h1:0 ≤  rB)
 (e0:0 ≤  1-rB)
 (f4:0 ≤  -2-uu+rB ∨ 0 ≤  uu-rB)
 (j8:0 ≤  -g ∨ 0 ≤  -1+g)
 (n9:0 ≤  -H ∨ 0 ≤  -1+H)
 (q9:0 ≤  -rA ∨ 0 ≤  -1+rA)
 (f6:0 ≤  -k-2*i ∨ 0 ≤  -2+k+2*i)
 (g8:0 ≤  -k-2*o-4*i-2*R ∨ 0 ≤  -4+k+2*o+4*i+2*R)
 (k0:0 ≤  -k-2*o-2*yy-2*R+2*g-2*rA ∨ 0 ≤  -4+k+2*o+2*yy+2*R-2*g+2*rA)
 (j6:0 ≤  k-2*a-4*g₁-2*rB ∨ 0 ≤  -4-k+2*a+4*g₁+2*rB)
 (n6:0 ≤  -k+2*d+xr+rB ∨ 0 ≤  -2+k-2*d-xr-rB)
 (plusadv12:0 ≤  a+e-i-m ∨ 0 ≤  -m ∨ 0 ≤  (k+2*i-m+z+e-i)-2 ∨ 0 ≤  0-(k+2*i-m+z+e-i))
 (plusaug20:0 ≤  1-i)
 (plusaug41:0 ≤  -e ∨ 0 ≤  -g₁ ∨ 0 ≤  o-2*d-1)
 (plusaug42:0 ≤  -e ∨ 0 ≤  g₁-1 ∨ 0 ≤  -o+2*d)
 (plusaug56:0 ≤  -(yr)+(0) ∨ 0 ≤  (yr)-(1))
 (plusaug99:0 ≤  -(a-z)+(2) ∨ 0 ≤  (a-z)-(4))
 (pluscut0:0 ≤  (0)-(R-T) ∨ 0 ≤  (R-T)-(16))
 (pluscut10:0 ≤  (0)-(2*R+2*g₁) ∨ 0 ≤  (2*R+2*g₁)-(2))
 (pluscut13:0 ≤  (-2)-(yy-1*g+g₁+rA) ∨ 0 ≤  (yy-1*g+g₁+rA)-(0))
 (pluscut17:0 ≤  (4)-(k-1*xr+rB) ∨ 0 ≤  (k-1*xr+rB)-(6))
 (pluscut29:0 ≤  (-4)-(yy-1*g+g₁+rA) ∨ 0 ≤  (yy-1*g+g₁+rA)-(-2))
 (plusextra7213:0 ≤  (0)-(g₁) ∨ 0 ≤  (g₁)-(2))
 (plusparA:0 ≤  -a ∨ 0 ≤  a-2 ∨ 0 ≤  z-1)
 (plusparA2:0 ≤  1-a ∨ 0 ≤  a-3 ∨ 0 ≤  -z)
 (pluspolar62:0 ≤  2*o+4*g-3*m ∨ 0 ≤  o+2*g-m-i-a-2*R ∧ 0 ≤  -o-2*g+m+i+a+2*R)
 (plusred:0 ≤  -g ∨ 0 ≤  -yy)
 (new73q0:0 ≤ i)
 (new73q1:0 ≤ e-i)
 (new73q2:0 ≤ 1-e)
 (new73q3:0 ≤ a-z)
 (new73q5:0 ≤ 1-z)
 (new73q7:0 ≤ 2*o+4*g-m)
 (new73q8:0 ≤ k+2*i-m)
 (new73q9:0 ≤ k+2*i-2*mc)
 (new73q10:0 ≤ 2*mc-m)
 (new73q13:0 ≤ 1+2*d-o)
 (new73q14:0 ≤ 2*o+1-a+i)
 (new73q15:0 ≤ 2*o+y-a+i)
 (new73q16:0 ≤ π₀-4*m-4*i+e)
 (new73q17:0 ≤ g)
 (new73q20:0 ≤ 1+4*T+π₀)
 (new73q25:0 ≤ 1-y)
 (new73q26:0 ≤ a+2*R+i-mc ∨ 0 ≤ a+2*R+i-o-2*g+m)
 (new73q27:0 ≤ 2*a+2*i+4*R+m)
 (new73q39:0 ≤ 1-H-i)
 (new73q40:0 ≤ e-H)
 (new73q41:2*xr ≤ k+4*H-2*a-4*R ∧ k+4*H-2*a-4*R ≤ 2*xr)
 (new73q42:uu ≤ o+2*g+T-a-2*R ∧ o+2*g+T-a-2*R ≤ uu)
 (new73q43:2*yr ≤ o+2*g-l-2*a-4*R ∧ o+2*g-l-2*a-4*R ≤ 2*yr)
 (new73q44:zz ≤ o+g+yy-a-R ∧ o+g+yy-a-R ≤ zz)
 (new73q46:0 ≤ yr-xr ∨ 0 ≤ yr)
 (new73q49:0 ≤ zz-uu ∨ 0 ≤ zz-yr)
 (new73q50:0 ≤ uu-zz ∨ 0 ≤ uu-yr)
 (new73q52:0 ≤ -e ∨ 0 ≤ g-1 ∨ 0 ≤ -y)
 (new73q53:0 ≤ yy)
 (new73q55:0 ≤ 2*i-l ∨ 0 ≤ 2*m-o-2*g+2*i-l)
 (new73q56:0 ≤ 3*m+4*i-2*l)
 (new73q58:0 ≤ i-b)
 (pd1:0 ≤ deepRem)
 (pd2:0 ≤ 32-deepRem)
 (pd4:0 ≤ R-T-deepRem-Pay)
 (pd100:0 ≤  Pay-(0) ∨ 0 ≤ (-32)-R+T)
 (sg2:0 ≤ Sec+4-g₁)
 (sg3:0 ≤ Sec)
 (bad62:1*k-1*l+1*a+2*d-1*o-1*z+4*i+3*Sec<0)
 (extra177:0 ≤ (0)-(Sec) ∨ 0 ≤ (Sec)-(8))
 (extra178:0 ≤ (0)-(R-T-deepRem) ∨ 0 ≤ (R-T-deepRem)-(64))
 (extra179:0 ≤ (0)-(deepRem) ∨ 0 ≤ (deepRem)-(32))
 (extra183:0 ≤ (24)-(k+2*(o-2*d)+2*R-2*g₁) ∨ 0 ≤ (k+2*(o-2*d)+2*R-2*g₁)-(28))
 (extra191:0 ≤ (-1)-(R) ∨ 0 ≤ (R)-(0))
 (extra192:0 ≤ (0)-(g₁) ∨ 0 ≤ (g₁)-(4))
 (extra193:0 ≤ (-1)-(d) ∨ 0 ≤ (d)-(0)):False:=by
 exact IntSumHigh73.sumFalse
  (.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf k) (.leaf l)) (.branch 3 (.leaf s) (.leaf a))) (.branch 6 (.branch 5 (.leaf d) (.leaf o)) (.branch 7 (.leaf z) (.leaf i)))) (.branch 12 (.branch 10 (.branch 9 (.leaf b) (.leaf yy)) (.branch 11 (.leaf R) (.leaf H))) (.branch 14 (.branch 13 (.leaf T) (.leaf v)) (.branch 15 (.leaf g) (.leaf e))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf m) (.leaf π₀)) (.branch 19 (.leaf xr) (.leaf yr))) (.branch 22 (.branch 21 (.leaf uu) (.leaf zz)) (.branch 23 (.leaf y) (.leaf g₁)))) (.branch 28 (.branch 26 (.branch 25 (.leaf zd) (.leaf P)) (.branch 27 (.leaf rA) (.leaf rB))) (.branch 30 (.branch 29 (.leaf rC) (.leaf mc)) (.branch 31 (.leaf Pay) (.branch 32 (.leaf deepRem) (.leaf Sec)))))))
  (.branch 56 (.branch 28 (.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 7))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.neg (.var 7)) (.var 15)))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.var 11)))) (.branch 6 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 7)) (.var 11)))) (.leaf (.le (.num 0) (.add (.neg (.var 11)) (.var 15))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.var 3))) (.branch 9 (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))) (.leaf (.le (.num 0) (.var 6))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.leaf (.le (.num 0) (.var 16)))) (.branch 13 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.mulL (-2) (.var 4)) (.var 5)))) (.branch 16 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22)))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.mulL 2 (.var 5))) (.var 7)) (.var 22)))) (.leaf (.le (.num 0) (.var 14)))) (.branch 20 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.var 0) (.mulL 3 (.var 7))) (.var 12))))))) (.branch 24 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.branch 23 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 3 (.var 7))) (.mulL 2 (.var 16))) (.var 17))) (.le (.num 0) (.sub (.add (.sub (.mulL 4 (.var 7)) (.var 15)) (.mulL 4 (.var 16))) (.var 17))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 1)) (.mulL 4 (.var 7))) (.mulL 3 (.var 16))))))) (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.var 4)) (.var 5)) (.var 10)) (.var 14)) (.mulL 2 (.var 23)))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.sub (.add (.add (.num 2) (.mulL 2 (.var 3))) (.mulL 4 (.var 4))) (.mulL 2 (.var 5))) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.mulL 2 (.var 15))) (.var 16)) (.mulL 8 (.var 23))))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 3) (.mulL 2 (.var 4))) (.var 7)) (.var 15)) (.var 16)) (.mulL 4 (.var 23)))))) (.leaf (.le (.num 0) (.add (.sub (.add (.add (.neg (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18)))))))))) (.branch 42 (.branch 35 (.branch 31 (.branch 29 (.leaf (.le (.num 0) (.sub (.add (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 4 (.var 11))) (.mulL 2 (.var 18))))) (.branch 30 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.add (.var 1) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.sub (.neg (.var 1)) (.mulL 2 (.var 3))) (.var 5)) (.mulL 4 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 19))))))) (.branch 33 (.branch 32 (.leaf (.le (.num 0) (.add (.sub (.sub (.add (.sub (.var 3) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20)))) (.leaf (.le (.num 0) (.sub (.add (.add (.sub (.add (.neg (.var 3)) (.var 5)) (.mulL 2 (.var 10))) (.var 12)) (.mulL 2 (.var 14))) (.var 20))))) (.branch 34 (.leaf (.le (.num 0) (.add (.sub (.add (.sub (.sub (.var 3) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21)))) (.leaf (.le (.num 0) (.sub (.add (.sub (.add (.add (.neg (.var 3)) (.var 5)) (.var 9)) (.var 10)) (.var 14)) (.var 21))))))) (.branch 38 (.branch 36 (.leaf (.alt (.le (.num 0) (.sub (.var 18) (.var 19))) (.le (.num 0) (.var 18)))) (.branch 37 (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 20))) (.le (.num 0) (.sub (.var 19) (.var 21))))) (.leaf (.le (.num 0) (.var 26))))) (.branch 40 (.branch 39 (.leaf (.le (.num 0) (.sub (.num 1) (.var 26)))) (.leaf (.le (.num 0) (.var 27)))) (.branch 41 (.leaf (.le (.num 0) (.sub (.num 1) (.var 27)))) (.leaf (.alt (.le (.num 0) (.add (.sub (.neg (.num 2)) (.var 20)) (.var 27))) (.le (.num 0) (.sub (.var 20) (.var 27))))))))) (.branch 49 (.branch 45 (.branch 43 (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.add (.neg (.num 1)) (.var 14))))) (.branch 44 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 26))) (.le (.num 0) (.add (.neg (.num 1)) (.var 26))))))) (.branch 47 (.branch 46 (.leaf (.alt (.le (.num 0) (.sub (.neg (.var 0)) (.mulL 2 (.var 7)))) (.le (.num 0) (.add (.add (.neg (.num 2)) (.var 0)) (.mulL 2 (.var 7)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 4 (.var 7))) (.mulL 2 (.var 10))))))) (.branch 48 (.leaf (.alt (.le (.num 0) (.sub (.add (.sub (.sub (.sub (.neg (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 26)))) (.le (.num 0) (.add (.sub (.add (.add (.add (.add (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 5))) (.mulL 2 (.var 9))) (.mulL 2 (.var 10))) (.mulL 2 (.var 14))) (.mulL 2 (.var 26)))))) (.leaf (.alt (.le (.num 0) (.sub (.sub (.sub (.var 0) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 27)))) (.le (.num 0) (.add (.add (.add (.sub (.neg (.num 4)) (.var 0)) (.mulL 2 (.var 3))) (.mulL 4 (.var 23))) (.mulL 2 (.var 27))))))))) (.branch 52 (.branch 50 (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL 2 (.var 4))) (.var 18)) (.var 27))) (.le (.num 0) (.sub (.sub (.sub (.add (.neg (.num 2)) (.var 0)) (.mulL 2 (.var 4))) (.var 18)) (.var 27))))) (.branch 51 (.leaf (.alt (.le (.num 0) (.sub (.sub (.add (.var 3) (.var 15)) (.var 7)) (.var 16))) (.alt (.le (.num 0) (.neg (.var 16))) (.alt (.le (.num 0) (.sub (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)) (.num 2))) (.le (.num 0) (.sub (.num 0) (.sub (.add (.add (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)) (.var 6)) (.var 15)) (.var 7)))))))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 7)))))) (.branch 54 (.branch 53 (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.neg (.var 23))) (.le (.num 0) (.sub (.sub (.var 5) (.mulL 2 (.var 4))) (.num 1)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 23) (.num 1))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL 2 (.var 4)))))))) (.branch 55 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 19)) (.num 0))) (.le (.num 0) (.sub (.var 19) (.num 1))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.sub (.var 3) (.var 6))) (.num 2))) (.le (.num 0) (.sub (.sub (.var 3) (.var 6)) (.num 4))))))))))) (.branch 84 (.branch 70 (.branch 63 (.branch 59 (.branch 57 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.var 10) (.var 12)))) (.le (.num 0) (.sub (.sub (.var 10) (.var 12)) (.num 16))))) (.branch 58 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.add (.mulL 2 (.var 10)) (.mulL 2 (.var 23))))) (.le (.num 0) (.sub (.add (.mulL 2 (.var 10)) (.mulL 2 (.var 23))) (.num 2))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 2)) (.add (.add (.sub (.var 9) (.mulL 1 (.var 14))) (.var 23)) (.var 26)))) (.le (.num 0) (.sub (.add (.add (.sub (.var 9) (.mulL 1 (.var 14))) (.var 23)) (.var 26)) (.num 0))))))) (.branch 61 (.branch 60 (.leaf (.alt (.le (.num 0) (.sub (.num 4) (.add (.sub (.var 0) (.mulL 1 (.var 18))) (.var 27)))) (.le (.num 0) (.sub (.add (.sub (.var 0) (.mulL 1 (.var 18))) (.var 27)) (.num 6))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 4)) (.add (.add (.sub (.var 9) (.mulL 1 (.var 14))) (.var 23)) (.var 26)))) (.le (.num 0) (.sub (.add (.add (.sub (.var 9) (.mulL 1 (.var 14))) (.var 23)) (.var 26)) (.neg (.num 2))))))) (.branch 62 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 23))) (.le (.num 0) (.sub (.var 23) (.num 2))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 2))) (.le (.num 0) (.sub (.var 6) (.num 1))))))))) (.branch 66 (.branch 64 (.leaf (.alt (.le (.num 0) (.sub (.num 1) (.var 3))) (.alt (.le (.num 0) (.sub (.var 3) (.num 3))) (.le (.num 0) (.neg (.var 6)))))) (.branch 65 (.leaf (.alt (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.mulL 3 (.var 16)))) (.both (.le (.num 0) (.sub (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.num 0) (.add (.add (.add (.add (.sub (.neg (.var 5)) (.mulL 2 (.var 14))) (.var 16)) (.var 7)) (.var 3)) (.mulL 2 (.var 10))))))) (.leaf (.alt (.le (.num 0) (.neg (.var 14))) (.le (.num 0) (.neg (.var 9))))))) (.branch 68 (.branch 67 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.sub (.var 15) (.var 7))))) (.branch 69 (.leaf (.le (.num 0) (.sub (.num 1) (.var 15)))) (.leaf (.le (.num 0) (.sub (.var 3) (.var 6)))))))) (.branch 77 (.branch 73 (.branch 71 (.leaf (.le (.num 0) (.sub (.num 1) (.var 6)))) (.branch 72 (.leaf (.le (.num 0) (.sub (.add (.mulL 2 (.var 5)) (.mulL 4 (.var 14))) (.var 16)))) (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.var 16)))))) (.branch 75 (.branch 74 (.leaf (.le (.num 0) (.sub (.add (.var 0) (.mulL 2 (.var 7))) (.mulL 2 (.var 29))))) (.leaf (.le (.num 0) (.sub (.mulL 2 (.var 29)) (.var 16))))) (.branch 76 (.leaf (.le (.num 0) (.sub (.add (.num 1) (.mulL 2 (.var 4))) (.var 5)))) (.leaf (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 5)) (.num 1)) (.var 3)) (.var 7))))))) (.branch 80 (.branch 78 (.leaf (.le (.num 0) (.add (.sub (.add (.mulL 2 (.var 5)) (.var 22)) (.var 3)) (.var 7)))) (.branch 79 (.leaf (.le (.num 0) (.add (.sub (.sub (.var 17) (.mulL 4 (.var 16))) (.mulL 4 (.var 7))) (.var 15)))) (.leaf (.le (.num 0) (.var 14))))) (.branch 82 (.branch 81 (.leaf (.le (.num 0) (.add (.add (.num 1) (.mulL 4 (.var 12))) (.var 17)))) (.leaf (.le (.num 0) (.sub (.num 1) (.var 22))))) (.branch 83 (.leaf (.alt (.le (.num 0) (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.var 29))) (.le (.num 0) (.add (.sub (.sub (.add (.add (.var 3) (.mulL 2 (.var 10))) (.var 7)) (.var 5)) (.mulL 2 (.var 14))) (.var 16))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL 2 (.var 3)) (.mulL 2 (.var 7))) (.mulL 4 (.var 10))) (.var 16))))))))) (.branch 98 (.branch 91 (.branch 87 (.branch 85 (.leaf (.le (.num 0) (.sub (.sub (.num 1) (.var 11)) (.var 7)))) (.branch 86 (.leaf (.le (.num 0) (.sub (.var 15) (.var 11)))) (.leaf (.both (.le (.mulL 2 (.var 18)) (.sub (.sub (.add (.var 0) (.mulL 4 (.var 11))) (.mulL 2 (.var 3))) (.mulL 4 (.var 10)))) (.le (.sub (.sub (.add (.var 0) (.mulL 4 (.var 11))) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 2 (.var 18))))))) (.branch 89 (.branch 88 (.leaf (.both (.le (.var 20) (.sub (.sub (.add (.add (.var 5) (.mulL 2 (.var 14))) (.var 12)) (.var 3)) (.mulL 2 (.var 10)))) (.le (.sub (.sub (.add (.add (.var 5) (.mulL 2 (.var 14))) (.var 12)) (.var 3)) (.mulL 2 (.var 10))) (.var 20)))) (.leaf (.both (.le (.mulL 2 (.var 19)) (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 1)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10)))) (.le (.sub (.sub (.sub (.add (.var 5) (.mulL 2 (.var 14))) (.var 1)) (.mulL 2 (.var 3))) (.mulL 4 (.var 10))) (.mulL 2 (.var 19)))))) (.branch 90 (.leaf (.both (.le (.var 21) (.sub (.sub (.add (.add (.var 5) (.var 14)) (.var 9)) (.var 3)) (.var 10))) (.le (.sub (.sub (.add (.add (.var 5) (.var 14)) (.var 9)) (.var 3)) (.var 10)) (.var 21)))) (.leaf (.alt (.le (.num 0) (.sub (.var 19) (.var 18))) (.le (.num 0) (.var 19))))))) (.branch 94 (.branch 92 (.leaf (.alt (.le (.num 0) (.sub (.var 21) (.var 20))) (.le (.num 0) (.sub (.var 21) (.var 19))))) (.branch 93 (.leaf (.alt (.le (.num 0) (.sub (.var 20) (.var 21))) (.le (.num 0) (.sub (.var 20) (.var 19))))) (.leaf (.alt (.le (.num 0) (.neg (.var 15))) (.alt (.le (.num 0) (.sub (.var 14) (.num 1))) (.le (.num 0) (.neg (.var 22)))))))) (.branch 96 (.branch 95 (.leaf (.le (.num 0) (.var 9))) (.leaf (.alt (.le (.num 0) (.sub (.mulL 2 (.var 7)) (.var 1))) (.le (.num 0) (.sub (.add (.sub (.sub (.mulL 2 (.var 16)) (.var 5)) (.mulL 2 (.var 14))) (.mulL 2 (.var 7))) (.var 1)))))) (.branch 97 (.leaf (.le (.num 0) (.sub (.add (.mulL 3 (.var 16)) (.mulL 4 (.var 7))) (.mulL 2 (.var 1))))) (.leaf (.le (.num 0) (.sub (.var 7) (.var 8)))))))) (.branch 105 (.branch 101 (.branch 99 (.leaf (.le (.num 0) (.var 31))) (.branch 100 (.leaf (.le (.num 0) (.sub (.num 32) (.var 31)))) (.leaf (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.var 31)) (.var 30)))))) (.branch 103 (.branch 102 (.leaf (.alt (.le (.num 0) (.sub (.var 30) (.num 0))) (.le (.num 0) (.add (.sub (.neg (.num 32)) (.var 10)) (.var 12))))) (.leaf (.le (.num 0) (.sub (.add (.var 32) (.num 4)) (.var 23))))) (.branch 104 (.leaf (.le (.num 0) (.var 32))) (.leaf (.lt (.add (.add (.sub (.sub (.add (.add (.sub (.mulL 1 (.var 0)) (.mulL 1 (.var 1))) (.mulL 1 (.var 3))) (.mulL 2 (.var 4))) (.mulL 1 (.var 5))) (.mulL 1 (.var 6))) (.mulL 4 (.var 7))) (.mulL 3 (.var 32))) (.num 0)))))) (.branch 108 (.branch 106 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 32))) (.le (.num 0) (.sub (.var 32) (.num 8))))) (.branch 107 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.sub (.sub (.var 10) (.var 12)) (.var 31)))) (.le (.num 0) (.sub (.sub (.sub (.var 10) (.var 12)) (.var 31)) (.num 64))))) (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 31))) (.le (.num 0) (.sub (.var 31) (.num 32))))))) (.branch 110 (.branch 109 (.leaf (.alt (.le (.num 0) (.sub (.num 24) (.sub (.add (.add (.var 0) (.mulL 2 (.sub (.var 5) (.mulL 2 (.var 4))))) (.mulL 2 (.var 10))) (.mulL 2 (.var 23))))) (.le (.num 0) (.sub (.sub (.add (.add (.var 0) (.mulL 2 (.sub (.var 5) (.mulL 2 (.var 4))))) (.mulL 2 (.var 10))) (.mulL 2 (.var 23))) (.num 28))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 10))) (.le (.num 0) (.sub (.var 10) (.num 0)))))) (.branch 111 (.leaf (.alt (.le (.num 0) (.sub (.num 0) (.var 23))) (.le (.num 0) (.sub (.var 23) (.num 4))))) (.leaf (.alt (.le (.num 0) (.sub (.neg (.num 1)) (.var 4))) (.le (.num 0) (.sub (.var 4) (.num 0))))))))))))
  (.step 49 (.step 48 (.step 46 (.step 25 (.step 36 (.step 41 (.sum 16 21 0x442044284052440c2062443e741054d0505cf4ce4494603224123c8e2c2e449230604422440664001438) (.step 56 (.sum 16 15 0x2070844e4048243e541034d094ce603224121c8e0c2e30602052a40024b0) (.sum 16 15 0x2492244e60704410905c2494203244120c8e141c64281060942294202c30))) (.sum 16 22 0xc20544e240c10625c1044d04426c4ce1c9460321c121c8e142e1c9230600c2224068c000c3844b3404824b0)) (.step 45 (.sum 16 17 0x140618322062a41054d0444ef4ce64942c2e64923060105c3400440c1438205a5412) (.step 26 (.sum 16 17 0x141c3c8e10321062241024d0344e64cee034142e2060405c6400240c0c38485a1c30) (.step 36 (.step 56 (.sum 17 21 0x141e1e47080c840c4e0483a081d340a84154ce7038390f8c89c40602a1118171880044aa0a1c1d2c140b45c30) (.sum 17 14 0x7920083222272c1c108210420120e081820845085c4209040d168505430)) (.sum 15 18 0xe090832884cf0412682c20c99d113a02420605844817360010344960816a2211c30))))) (.step 36 (.step 56 (.sum 16 15 0xc1a50700c30185c343c241034d094ce6424643e1400141414286048341e) (.step 22 (.sum 16 19 0x141480702c2a2c9c80484062341044d0c4ce843e44501400502c849e2438840a44b02c886428) (.step 64 (.sum 20 20 0x1049e100700f42a14080600480806238410304d0904ce6043e084500f02c0bc862841e03c0c044380cc0a304b00841234428) (.step 25 (.step 95 (.sum 19 18 0x505f1c0701385470120d208184d090998710f8fe000982c60064311384e43260800c0c0392c0120912428) (.step 41 (.sum 14 8 0x9140c2a8148c0020b24af321a080) (.step 105 (.sum 15 14 0xa0e10702880304066844cc117c90008293032489c420043028d2) (.sum 14 13 0x24cc50414d04348c9442fa40030c2032513a0802180c92)))) (.step 95 (.sum 18 18 0x91381060241c01c2a2c1215c103d342d4ce2d0f898be060b00832390782c86162005cb01b048e428) (.step 106 (.step 107 (.sum 12 3 0x8d68708d4) (.step 101 (.step 108 (.step 105 (.sum 17 17 0x241c2a641432be9989410426813248992850d60c6c202f8706470d23a432020028245428) (.sum 17 18 0x290c40482a0015068489c106032081934241a440d4205f020c8a83c3c303040112bc496044c6)) (.sum 16 20 0x34c640d834af24083048dc0274104cd0dcce0c9430d4dcc230be1032ac1e24aa48801cb02c120c92)) (.sum 12 2 0x8ca870))) (.sum 18 17 0xc301035044c439040c4d00921884941d020c0be120c8341e9133074aa302008492090484428))))))) (.sum 15 14 0xa0044264878504126864ce182d0120a0a444220b830c120f141a))) (.step 41 (.step 46 (.step 90 (.step 93 (.sum 15 18 0x1a02148e4834c148a0824d041699339a1f1c16185d5141031143c20b8d0a0a4630ba) (.step 93 (.sum 14 11 0xc04414a0ba50f9c20514105c3019c2250a0c0e) (.sum 13 9 0x10baa4d323a0a543e60b51420b9428))) (.sum 15 15 0x82d124d1c8e80a4904126864ce887c30ba228242028788172214241e)) (.step 90 (.step 56 (.sum 17 18 0x1481420b438312c148682074d0aa6705059687c342e92285109028784414520d0b0e030b8b070) (.step 36 (.sum 16 18 0x14361c063caf08623848341034d094ce2c9614240c50343c28b40c0e4c281c0444081070) (.sum 15 14 0xa0044264878504126864ce182d0120a0a444220b830c120f141a))) (.step 22 (.sum 17 18 0x28286496502915040c9a124ce605a290f8380c302c522821090c8781c9c102e110a028001c2a) (.step 56 (.sum 16 18 0x141434967052241034d094ce60b4743e248e082c7450343c0c0c342814000c0820700c2a) (.step 64 (.sum 19 18 0x504007c863392cb6148ea0819cd09199ccc2d16e1f01060078241e0b17e280b0703387811330d61407c2a) (.sum 14 8 0x9140c2a8148c0020b24af321a080)))))) (.step 46 (.step 61 (.step 42 (.step 35 (.step 43 (.step 95 (.step 109 (.step 53 (.sum 15 14 0x8350c3041b45258a4320be29a0d338a1d204680ac3238a461438) (.step 53 (.sum 12 2 0x86a87a) (.sum 15 14 0xa430c3041b441a905f140629a0d338a1d204680ac3238a461438))) (.sum 18 17 0x605409300607a0c188305c202f8348a0d34094ce06180648e19140943a4811aa05630368ac38)) (.step 109 (.step 45 (.step 53 (.sum 14 12 0x41aa490523148653434ce3238c30416a0da52590be) (.step 53 (.sum 12 2 0x86a87a) (.sum 14 12 0x502a49052314d0d338c8e30c105a836906a42f9408))) (.sum 15 13 0x149220b85050a6834ce20b45250a4b0c2e291c500202a0ca6)) (.sum 15 17 0x205481b481e8831248e29145341a67086049209140a1d2046c0ac417105f1c38))) (.step 53 (.sum 12 3 0x86a856caa) (.step 53 (.sum 12 2 0x86a87a) (.sum 14 11 0x140a81e906a70694d0d3388605141056330148c)))) (.step 43 (.step 95 (.step 25 (.step 109 (.sum 17 11 0x192405980c07a1a4b042f8c06464d0926718368c9181c8e) (.sum 14 7 0x20da81e8860514104630e2056)) (.step 109 (.sum 15 9 0x148c198101e8a43083229205341a6720da) (.sum 14 7 0x20da81e8860514104630e2056))) (.step 109 (.step 45 (.step 53 (.sum 14 12 0x41aa490523148653434ce3238c30416a0da52590be) (.step 53 (.sum 12 2 0x86a87a) (.sum 14 12 0x502a49052314d0d338c8e30c105a836906a42f9408))) (.sum 15 13 0x149220b85050a6834ce20b45250a4b0c2e291c500202a0ca6)) (.sum 14 7 0x20da81e8860514104630e2056))) (.step 53 (.sum 12 3 0x86a856caa) (.step 53 (.sum 12 2 0x86a87a) (.sum 14 11 0x140a81e906a70694d0d3388605141056330148c))))) (.step 43 (.step 35 (.step 95 (.sum 15 16 0x481481ea02a1cd0999c70404301420c0ace2f8a284046284490e0e4b243a) (.step 25 (.sum 14 11 0x103281ea0543341cce50808be304141a2171422) (.sum 15 17 0x832c0f5015126864ce290c2181210140a417c9041e0d145020b89088a041496))) (.step 45 (.step 25 (.sum 15 16 0x180101e902a0c1029a0d3390190c2e1840416902b1c1a208c308861c0c14) (.step 101 (.sum 16 18 0x24c420caa07a2428241024d024c864ce248608601032142e305a60561450241a30461c38) (.step 91 (.step 36 (.sum 14 13 0x140053434ce90f941a8120c3050514963239416832943c) (.sum 17 20 0x224b1724180a82420621f09040c9a124ce220a170c1816ca056321e09141819430461211081885870c048)) (.step 65 (.sum 12 2 0x882854) (.sum 16 19 0x105ca07a40821032241024d064ce248608604444242e305a40b66056145030461c385490243a))))) (.step 82 (.sum 14 7 0x10a430c205a32524208172422) (.sum 15 12 0x481481ea02a240810b4218105234204834514102e3422)))) (.step 53 (.sum 12 3 0x86a856caa) (.step 53 (.sum 12 2 0x86a87a) (.sum 14 11 0x140a81e906a70694d0d3388605141056330148c))))) (.step 43 (.step 42 (.step 101 (.step 45 (.step 111 (.sum 14 5 0x2054525a0de3238c16) (.sum 14 13 0x1c92432885c416a0de50414d053234ce72514c430b9428)) (.sum 15 13 0x149220b85050a6834ce20b45250a4b0c2e291c500202a0ca6)) (.step 47 (.step 111 (.sum 14 5 0x2054525a0de3238c16) (.sum 16 14 0xc8e185c085e1426141034d094ce144a1c2e143060de541a30542414)) (.step 36 (.sum 14 13 0x140053434ce90f941a8120c3050514963239416832943c) (.sum 15 15 0x525882e14d0699c50690240c302828913082f0c8e287850592215400)))) (.step 110 (.sum 12 2 0x8dc87a) (.step 111 (.step 35 (.step 45 (.sum 14 12 0x3028c20e158c2ea169c1a8150c0e8118c2250e143a) (.step 36 (.step 56 (.sum 14 15 0xc1a90f94d0d339420812207050f0c30925a0545229422837885a) (.sum 17 14 0x185c440a40380811a084014b1802e190c0e8340c8e2207050e208448428)) (.sum 14 14 0x306a04853434ce508148a50f0c3092f2496508a442837885a))) (.step 54 (.step 45 (.sum 14 13 0xc0a30838568118c2ea169c1a8150c0e81b0c2250e143a) (.step 36 (.step 56 (.sum 14 15 0xc1a90f94d0d339420812207050f0c30925a0545229422837885a) (.sum 16 11 0x1046240a407084203c1a805c3c30240e0c3844288422)) (.sum 14 14 0x306a04853434ce508148a50f0c3092f2496508a442837885a))) (.step 109 (.step 64 (.step 82 (.sum 16 10 0x10a424200c94440a0c30449640da4408242280de) (.sum 16 10 0x10a42420440a0c300880449640da4408242280de)) (.sum 13 12 0x42e334399cc20440b0f1860c1064b506984506c)) (.sum 15 10 0x42e242040acc369a4b1046681c908861c60de)))) (.step 50 (.step 52 (.sum 15 12 0x10d0417060824d0c99c30c0a1740de38282191a0d1c00) (.step 52 (.sum 12 2 0x8688dc) (.sum 15 10 0x834105c29a0d3386180c2e81bc505120d1400))) (.step 50 (.sum 15 11 0x219082e141049a19338618142e81bc5051a0d1400) (.step 50 (.step 52 (.sum 14 13 0xc204170c1053434ce30c0c2230ba0deb05206481a2c00) (.step 52 (.sum 12 2 0x8688dc) (.sum 15 10 0x834105c29a0d3386180c2e81bc505120d1400))) (.sum 15 11 0x507082e106429a0d3386180c2e81bc5011a0d1400))))))) (.step 110 (.sum 12 2 0x8dc87a) (.step 111 (.sum 14 7 0xc0a30814963088c0e215a0de) (.step 52 (.sum 12 3 0xcaa856868) (.step 52 (.sum 12 2 0x8688dc) (.sum 15 10 0x834105c29a0d3386180c2e81bc505120d1400))))))) (.step 36 (.step 56 (.sum 16 15 0xc1a50700c30185c343c241034d094ce6424643e1400141414286048341e) (.step 22 (.sum 16 19 0x141480702c2a2c9c80484062341044d0c4ce843e44501400502c849e2438840a44b02c886428) (.step 50 (.sum 17 17 0x248e2029201c108282c2a403221342099d0048621f081805058843c426617019083ca428) (.step 50 (.sum 16 17 0x6064405280701c2a441044d044ce8048443e2060182c443c840484cc6c06441e6428) (.step 50 (.step 64 (.sum 20 20 0x1049e100700f42a14080600480806238410304d0904ce6043e084500f02c0bc862841e03c0c044380cc0a304b00841234428) (.step 105 (.step 106 (.step 107 (.sum 12 3 0x8d68708d4) (.step 101 (.step 25 (.sum 17 21 0xc8e3029113208194c4140a1510349006484d016601812081ac74941830040b068784064e2661d248680c441e) (.sum 16 19 0xcc0405224c820ca84140c2a30d234d02081404820d62060082c243c5064c4cc08323c06241e)) (.sum 12 2 0x8ca870))) (.step 25 (.sum 17 20 0x6471814881a844c4620a050a881a4803242680b300c09074941830040b068784064e2661d248680c441e) (.sum 16 18 0xcc0405220d424c484140c2a30d234d0208140482060082c243c5064c4cc08323c06241e))) (.sum 15 16 0x2860814aa0a0c2a280093410694048487c4180416243c60c91331603241e))) (.step 64 (.sum 20 20 0x1049e100700f42a14080600480806238410304d0904ce6043e084500f02c0bc862841e03c0c044380cc0a304b00841234428) (.step 59 (.step 105 (.step 106 (.step 107 (.sum 12 3 0x8d68708d4) (.step 101 (.step 25 (.sum 16 19 0xc04205224c820ca0cac1c0a50d22440344e20d6106414d02c1a0c0c0cc084cc1076141c4032) (.sum 17 17 0x441c4264203288959040ac0691113901ac2060041621010194184cc403b0f01840646428)) (.sum 12 2 0x8ca870))) (.step 25 (.sum 16 18 0xc04205220d424c40cac1c0a50d22440344e106414d02c1a0c0c0cc084cc1076141c4032) (.sum 17 16 0x220e20351098844ac820560348889c2060041621010194184cc403b0f01840646428))) (.sum 14 15 0x1c1a4190c3052bd052534143c2182048519a4cc50110d25079428)) (.step 106 (.step 107 (.sum 12 3 0x8d68708d4) (.step 101 (.step 25 (.sum 17 22 0x191c7052126408328c0c81430103b193418090543e106b1b25050c0643c220419010286d24cc3649100c8883c7428) (.sum 18 22 0x30c150521132040ca3019090811c1d8c4d060120343e103594c941c180c43c39020e4040f0da44cc532481032290787428)) (.sum 12 2 0x8ca870))) (.step 25 (.sum 17 21 0xc8e382908350498860640a18081d8c9a0c0482a1f1b25050c0643c220419010286d24cc3649100c8883c7428) (.sum 18 21 0xc305414840d411310c0642420470763134180480d0f94c941c180c43c39020e4040f0da44cc532481032290787428)))))))))) (.sum 15 14 0xa0044264878504126864ce182d0120a0a444220b830c120f141a))))) (.step 47 (.step 46 (.step 36 (.step 41 (.sum 14 15 0xc1ab080c36323941650f8c0e50a1c00b08a4084149062817141e) (.step 45 (.sum 14 18 0x2168c1230d8c20308943c70414d050a34ce81224087001052913906252be41e) (.sum 14 12 0x4170c1230d9c207088c10216a408700144e418941e))) (.step 35 (.step 42 (.step 111 (.sum 14 5 0x2054525a0de3238c16) (.sum 16 14 0xc8e185c085e1426141034d094ce144a1c2e143060de541a30542414)) (.sum 16 18 0x240884bc0c36343c341034d0204694ce44986400344e306280480c3084420c1a641e2054)) (.sum 15 17 0x44bc286cb08921e44425820934082364ce88117001610344e60c50120609541e))) (.step 36 (.step 56 (.sum 16 15 0xc1a50700c30185c343c241034d094ce6424643e1400141414286048341e) (.step 22 (.sum 15 20 0x193881212144c04a80c50f0e10141029a0d339225243e20589098e11105e181c81c0615141e) (.step 26 (.sum 16 11 0x2418242884047c06444ac034082c4426205e40700c2a) (.step 64 (.sum 16 20 0x2080a04864285c044406543c1c20541054d0f4ce244aa43e182c24261c22105e1c0e20701c2a541e) (.step 48 (.step 50 (.sum 18 19 0x1041490121642890191243c3820024104934364ce5f01a443e320b08426101786498901c0844a330a9241e) (.step 50 (.sum 18 21 0x344e9c1212428041813c3c3721938804f0413cd0eb3380c360418a743e3a0b010340902258644f03a50703b0a93c1e) (.step 50 (.step 62 (.step 60 (.sum 18 20 0xd0724048a01f14064490f204000420264104934224268912a443e2a0b15034d9330205e7b01860702b0a9e078) (.step 52 (.sum 15 11 0x21f08321081393450412253c863944417a4342426) (.step 52 (.sum 15 11 0x9071227207820c020b101a105e380c81c06156068) (.step 105 (.sum 15 12 0xc1a4913903c206820c020b101a64cc20bc70190380c2a) (.sum 15 21 0x44cc895f012060c541049a050a92253406484c507881a14a260c8834882f243c293501f0618102c))))) (.step 62 (.step 52 (.sum 13 13 0xc86a273071102ca243e20d1935426430217a0d144a) (.step 52 (.sum 17 23 0x4188c090c44e320e0d0f1880120681a0a0d341299c0c36183e190f85058a034120419098b0c0305e3e03101c05854644a) (.step 58 (.sum 19 22 0x503a0c0488889c8c1a0321e1b08130944190503268124cc3c0f8310f81c1629034309350909910301c05e4b80c081c01e154244a) (.sum 19 23 0x250c0c0246644e260c4310f2703a214a21882831341226609c36780f8610f838161f0344c810852694c302705e3080c101c03a1506418)))) (.step 52 (.step 95 (.sum 15 20 0x217c4121a2708641878d001a081cd0999c41f0a1f082c30685098c30085e30d041c0615144a) (.step 60 (.sum 17 18 0x6103444ec200281e0c82064d05a0e49330c17c082c881a4909940c0405e8434081c01855244a) (.step 92 (.sum 18 22 0x1106a34406d138743c4128b10b84d04074d01b07154cc301f11881360d0e0484126b14263618314b32a178d8688c1c15078) (.step 105 (.sum 14 14 0xc34944051390b850734cc22f903430e8860217906841c1078) (.sum 17 20 0x2040d9138e9a0d4a272663904028605062161b1c348e0c870be601a29021a935642644302c17a60d1644a))))) (.step 52 (.sum 18 22 0x1c189204861138943c9100060802504094d06d3383c36781a1243e160b1003439020642622180305e2b0184070170a8644a) (.step 106 (.step 107 (.sum 12 3 0x8d68708d4) (.step 101 (.step 58 (.sum 17 22 0x6102c04812645113960d0643cc20049330c82064d0106b310f870591034503a4909940c0405e6e03083287855244a) (.sum 19 22 0x4a18044c8cc89c193009831244cc7882031342703a09c36600f8103590a510102c3e068990210a4d298604e0bc7901820650142a)) (.sum 12 2 0x8ca870))) (.sum 19 22 0x461830048101a96913938341843cac801213311208184d0140f8c10f870163f03403830a909968301505e6280c2131072152a44a)))))) (.step 60 (.sum 18 21 0x106290122a4281a181243c91128841c493409412030d9c078910f9b03409021b0649109b64cc10178340e181c0e44e) (.step 105 (.sum 17 16 0x831190a0d0c0841c4a09030da41a490341204241924998405e1a07181c100f0e44e) (.sum 18 23 0x124cc290a0d8601d04a6400090a894d0080b0943c130d92048480d1243e4902100641909890d20c17860803d03890621912a444e)))))) (.step 41 (.sum 14 8 0x9140c2a8148c0020b24af321a080) (.step 50 (.sum 17 17 0x248e2029201c108282c2a403221342099d0048621f081805058843c426617019083ca428) (.step 50 (.sum 16 17 0x6064405280701c2a441044d044ce8048443e2060182c443c840484cc6c06441e6428) (.step 50 (.step 60 (.step 55 (.sum 17 21 0x206e50242912a0828543c203009260a9a08081081a090f81058a078402929331484c9c062a67030a920c8441e) (.step 25 (.sum 17 19 0x39331c091444a620a1d0f1093074d07019141b9c87c382c703c1020060bd442636031d3387854a064) (.sum 18 20 0xa9332a048611294414550f0b4985534070326c1baa43e2a0b0e07824200505e610981c0655338ac2a68190741e))) (.step 44 (.step 65 (.sum 15 20 0x185c30486060c3c48207342667344e710050f84163062386d7000615104820e1b0230414c1e) (.step 105 (.sum 15 16 0x192c20d12041880c1a4513982c40781058c2088310c36c99821790380c2a) (.sum 15 16 0x2860814aa0a0c2a280093410694048487c4180416243c60c91331603241e))) (.step 59 (.step 58 (.step 63 (.sum 14 15 0x87e9098cac41d88603021081b02a05881d141430894064190ca2) (.step 63 (.step 106 (.step 107 (.sum 12 3 0x8d68708d4) (.step 101 (.sum 17 23 0xc1784990a44e321e04180c06864d0224d3820540e820d6802c020b180a444a2820a493318090fc061065030a940c90426) (.sum 12 2 0x8ca870))) (.sum 21 18 0x208602e4960f06a09c1f8b49a02c0340ca511781e00f0582d4c071a0a43933032934adc060f26201f0a9120c82f05e)) (.sum 17 21 0x305e82133014980901060321e19341c1026034802c020b140e8a44e803f493308844fc061038030a940c844a2))) (.step 65 (.sum 15 20 0x185c30486060c3c48207342667344e710050f84163062386d7000615104820e1b0230414c1e) (.step 105 (.sum 19 20 0x484101130424315076480c426181322720080cc1a500208401607c3604844090a04215664cc440e1001d0f2042441e) (.sum 15 16 0x2860814aa0a0c2a280093410694048487c4180416243c60c91331603241e)))) (.sum 16 21 0x107860488414343c2060144034d0242650811c362498205830766408705294cc185e540610705064341e)))) (.step 59 (.step 105 (.step 106 (.step 107 (.sum 12 3 0x8d68708d4) (.step 101 (.sum 16 23 0xc1e206424c84428144e40d224d0144a0c2a0c3620d6106240481426243c082c18802408a4cc085e20ca2834443e) (.sum 12 2 0x8ca870))) (.sum 17 17 0xc98406a210a03980441ea8690d3404958c87626030c192a89c8862f2662102909887834)) (.sum 14 15 0x1c1a4190c3052bd052534143c2182048519a4cc50110d25079428)) (.sum 18 21 0x844ac01218404610f0d8605c1d984d078204bc36d90686498210998064b90232052d9330405e49338207009101841e))))))))))) (.sum 15 14 0xa0044264878504126864ce182d0120a0a444220b830c120f141a))) (.step 46 (.step 36 (.step 41 (.sum 14 15 0xc1ab080c36323941650f8c0e50a1c00b08a4084149062817141e) (.step 45 (.sum 14 18 0x2168c1230d8c20308943c70414d050a34ce81224087001052913906252be41e) (.sum 14 12 0x4170c1230d9c207088c10216a408700144e418941e))) (.sum 15 15 0x525882e14d0699c50690240c302828913082f0c8e287850592215400)) (.step 36 (.step 56 (.sum 16 15 0xc1a50700c30185c343c241034d094ce6424643e1400141414286048341e) (.step 22 (.step 90 (.step 111 (.step 42 (.sum 14 5 0x2054525a0de3238c16) (.sum 16 17 0xc860c121436343c3c1034d094ce0c06443e0c2244280c20404820b42054341e4408)) (.sum 15 13 0x10de216870f0e081cd0999c90f92140c3628488120a0f2408)) (.sum 14 14 0x301902c50f141053434ce50f90b450a0c2a4122070327141e)) (.step 64 (.step 90 (.step 111 (.step 42 (.sum 14 5 0x2054525a0de3238c16) (.sum 16 17 0xc860c121436343c3c1034d094ce0c06443e0c2244280c20404820b42054341e4408)) (.sum 15 13 0x10de216870f0e081cd0999c90f92140c3628488120a0f2408)) (.sum 16 16 0xc0020801412543c641054d0f4ce943e182c54281c2a1c869048207010b4541e)) (.step 25 (.step 48 (.step 95 (.sum 19 18 0x505f1c0701385470120d208184d090998710f8fe000982c60064311384e43260800c0c0392c0120912428) (.step 41 (.sum 14 8 0x9140c2a8148c0020b24af321a080) (.step 105 (.sum 15 14 0xa0e10702880304066844cc117c90008293032489c420043028d2) (.sum 14 13 0x24cc50414d04348c9442fa40030c2032513a0802180c92)))) (.step 41 (.sum 14 8 0x9140c2a8148c0020b24af321a080) (.step 58 (.step 59 (.step 43 (.sum 14 10 0x815942661d8862913885e40c944a30e2074) (.step 63 (.sum 15 11 0x81fa2133076c950618082f208188949068e1c6074) (.step 63 (.step 50 (.sum 16 14 0x24208076242284a8c44e1c2a4c88441e40626064242880702438182c) (.step 50 (.sum 16 17 0x6064405280701c2a441044d044ce8048443e2060182c443c840484cc6c06441e6428) (.step 50 (.step 44 (.step 54 (.step 60 (.sum 16 17 0x243e74265876186284a80860644e085e206c2048242224282420303224388078744a) (.step 65 (.sum 15 20 0x185c30486060c3c48207342667344e710050f84163062386d7000615104820e1b0230414c1e) (.step 105 (.sum 14 12 0x218907821da44e4149082c349440d33103241c1058) (.sum 15 16 0x2860814aa0a0c2a280093410694048487c4180416243c60c91331603241e)))) (.sum 17 21 0xc484502b21249296094d0182910180a0c48494142f20205483d206c4a460b0d86881b4cc083f0c1c0a0e88032)) (.step 52 (.sum 12 3 0xcaa856868) (.step 52 (.sum 16 20 0x1c003c3c90323cd0c0521060b44e0c2040813c140c220c36b8685440accc7048507024081062441a) (.sum 17 21 0x4420d213341d869a1a4a838343513850bc643ea01911089a80060483a140d2c12998348c08381b0e3e0e9a058)))) (.sum 13 6 0x1824c0c6542191835056)))) (.step 50 (.sum 16 14 0x24208076242284a8c44e1c2a4c88441e40626064242880702438182c) (.step 50 (.sum 16 17 0x6064405280701c2a441044d044ce8048443e2060182c443c840484cc6c06441e6428) (.step 50 (.sum 18 21 0x1a44e5109a003248191243c493405060901201c2a1417a407e30204241e5112a40529100364cc432206070781d0182c) (.sum 13 6 0x1824c0c6542191835056))))))) (.step 50 (.sum 17 17 0x248e2029201c108282c2a403221342099d0048621f081805058843c426617019083ca428) (.step 50 (.sum 16 17 0x6064405280701c2a441044d044ce8048443e2060182c443c840484cc6c06441e6428) (.step 50 (.step 105 (.step 52 (.sum 16 19 0x10762064243c403224d060520860444e208144140c3640d22440a4cc40482070240820684400) (.step 52 (.sum 16 20 0x1c003c3c90323cd0c0521060b44e0c2040813c140c220c36b8685440accc7048507024081062441a) (.sum 15 15 0x300061e203219a0814922708811828a348a2044cc209041c04340c1a))) (.sum 15 16 0x2860814aa0a0c2a280093410694048487c4180416243c60c91331603241e)) (.sum 17 18 0xc818643c10409934140a42860420d090f880642c362214181924998c048103841020a0ec441e))))) (.step 65 (.sum 15 20 0x185c30486060c3c48207342667344e710050f84163062386d7000615104820e1b0230414c1e) (.step 59 (.step 105 (.sum 19 20 0x484101130424315076480c426181322720080cc1a500208401607c3604844090a04215664cc440e1001d0f2042441e) (.sum 15 22 0x816105e2818820b024141069a09133a0440806878618120a6400485050a9869643e386cc18b266641e)) (.step 50 (.sum 17 17 0x248e2029201c108282c2a403221342099d0048621f081805058843c426617019083ca428) (.step 50 (.sum 16 17 0x6064405280701c2a441044d044ce8048443e2060182c443c840484cc6c06441e6428) (.step 50 (.step 105 (.sum 15 21 0x14004898219061e28d219a02180a0a18804104418861b082c18551330824107040e89020a1f1c1e) (.sum 15 16 0x2860814aa0a0c2a280093410694048487c4180416243c60c91331603241e)) (.sum 17 18 0xc818643c10409934140a42860420d090f880642c362214181924998c048103841020a0ec441e))))))))) (.step 26 (.sum 15 20 0x185c30486060c3c48207342667344e710050fb01a082c386d70006153062209041c36044c1e) (.step 65 (.sum 15 20 0x185c30486060c3c48207342667344e710050f84163062386d7000615104820e1b0230414c1e) (.step 95 (.sum 20 22 0x40820444c1441206c0c1843c534103f4d0bd4ce0644e1a0803043e060620682c034363a42806c2a3004824070270be12c080205e4541e) (.step 41 (.sum 14 8 0x9140c2a8148c0020b24af321a080) (.step 106 (.step 107 (.sum 12 3 0x8d68708d4) (.step 101 (.step 50 (.sum 18 20 0x819084c81706850343504104d035000544e4020080d6402f850620b0d884280e0cb04cc20328a4080d050941e) (.step 50 (.sum 17 20 0x83211320583430343a0821340e800344e404010359017c30620e1b110a0306584cc2065190202828541e) (.step 50 (.step 59 (.step 43 (.step 57 (.step 52 (.sum 18 24 0x820844c810190b034a1210c4d038189b44e0913040d61e2f8105e11100f41e24120d052101c84c3c91330f06810329c4084105074ad) (.step 52 (.sum 17 21 0x20764a6420190806824844a6810189e89c90d6485f2510240d090524c39180cb6998341c486511022282814ad) (.step 48 (.step 63 (.step 105 (.sum 18 21 0x207625321007e200d034d020189344e6034890d60c2f894401820490523e1c8403285330506824328c4080d05034ad) (.sum 17 18 0x290c40482a0015068489c106032081934241a440d4205f020c8a83c3c303040112bc496044c6)) (.step 63 (.sum 17 20 0xa1e05321095434d0203b4513980fc10d6105f05100a0c020481829061c8806494cc28340432848703414) (.sum 18 22 0x30f074c85019020341b0b954d008188a44e0d2a870d61e2f874400412080525a1c8c832fd33040681c3287408a41f814ad))) (.sum 18 25 0x14aa11320b49245078444c3134060621113840d6142f8b49408178743c110a0e048381481c30020ca44cc1020840ca20180d4083105034ad)))) (.sum 18 20 0x5921064c85819284104934100562113920801835920be060b08076430182032d93301ca01832844384c1c8e41e)) (.sum 18 21 0xc20113203064240d05c1031341dc0029138c08010358c0be281880c22152b444283101a44cc10329405627050d41e)) (.sum 18 22 0x414844c8261900c3c39040c4d02700010762c20040d62e2f81048020b00c36090a04832913300ca01032824081f050341e)) (.sum 18 22 0x4208144c193211c1a360d0841049341cc003d13928801835920be02178f0621f0d864280f04b64cc18329e408361913c1e)))) (.sum 12 2 0x8ca870))) (.sum 18 17 0xc301035044c439040c4d00921884941d020c0be120c8341e9133074aa302008492090484428)))))))))) (.sum 15 14 0xa0044264878504126864ce182d0120a0a444220b830c120f141a)))))
  ⟨⟨⟨⟨⟨⟨M,⟨j4,U⟩⟩,⟨⟨d0,a4⟩,⟨W,d9⟩⟩⟩,⟨⟨a0,⟨j,d1⟩⟩,⟨⟨N,d4⟩,⟨a9,Q⟩⟩⟩⟩,⟨⟨⟨w,⟨e2,b9⟩⟩,⟨⟨b1,b3⟩,⟨n,p⟩⟩⟩,⟨⟨L,⟨d6,a3⟩⟩,⟨⟨b8,b4⟩,⟨A,c7⟩⟩⟩⟩⟩,⟨⟨⟨⟨b7,⟨b2,B⟩⟩,⟨⟨J,a8⟩,⟨c8,r⟩⟩⟩,⟨⟨n3,⟨C,s4⟩⟩,⟨⟨d7,h1⟩,⟨e0,f4⟩⟩⟩⟩,⟨⟨⟨j8,⟨n9,q9⟩⟩,⟨⟨f6,g8⟩,⟨k0,j6⟩⟩⟩,⟨⟨n6,⟨plusadv12,plusaug20⟩⟩,⟨⟨plusaug41,plusaug42⟩,⟨plusaug56,plusaug99⟩⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨pluscut0,⟨pluscut10,pluscut13⟩⟩,⟨⟨pluscut17,pluscut29⟩,⟨plusextra7213,plusparA⟩⟩⟩,⟨⟨plusparA2,⟨pluspolar62,plusred⟩⟩,⟨⟨new73q0,new73q1⟩,⟨new73q2,new73q3⟩⟩⟩⟩,⟨⟨⟨new73q5,⟨new73q7,new73q8⟩⟩,⟨⟨new73q9,new73q10⟩,⟨new73q13,new73q14⟩⟩⟩,⟨⟨new73q15,⟨new73q16,new73q17⟩⟩,⟨⟨new73q20,new73q25⟩,⟨new73q26,new73q27⟩⟩⟩⟩⟩,⟨⟨⟨⟨new73q39,⟨new73q40,new73q41⟩⟩,⟨⟨new73q42,new73q43⟩,⟨new73q44,new73q46⟩⟩⟩,⟨⟨new73q49,⟨new73q50,new73q52⟩⟩,⟨⟨new73q53,new73q55⟩,⟨new73q56,new73q58⟩⟩⟩⟩,⟨⟨⟨pd1,⟨pd2,pd4⟩⟩,⟨⟨pd100,sg2⟩,⟨sg3,bad62⟩⟩⟩,⟨⟨extra177,⟨extra178,extra179⟩⟩,⟨⟨extra183,extra191⟩,⟨extra192,extra193⟩⟩⟩⟩⟩⟩⟩
  (by decide +kernel)

variable {o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w fee:ℤ}
set_option maxHeartbeats 21000000 in
theorem r73NrSec4 (r:Cell .nr o g a h y m k Q l R T θ g₁ f d s π₀ zd i e b H yy P v w) (pr:Prior .nr k l s a d o i b yy P R H T v)
 (red72:g₁=0∨zd=0) (sec72:(g₁-zd)%2=0 ∧ g₁%2=0)
 (rootLoc:(R-T)%32=0)
 (Pay:ℤ) (rootPaid:R-T-(R-T)%64≤Pay)
 (sec:ℤ) (secMore:g₁%4=0 ∧ zd%4=0 ∧ g₁-g₁%8≤sec)
 (common67:d+2*min g g₁≤P)
 (hard72:e=1→i=0→∀ j:ℤ,o=2*j→m≤a∨2*m≤h)
 (strong67:e=1→i=0→a=1→∀ j:ℤ,h=4*j→2*j<m→m≤1):
 0≤1*k-1*l+1*a+2*d-1*o-1*(a%2)+4*i+3*sec:=by
 have use70NrRoot:=r70NrRoot r pr (R-T) (by clear * - rootLoc;omega) common67 strong67
 have use70NrFourthFlat:=r70NrFourthFlat r pr (by clear * - rootLoc;omega) common67 strong67
 have use68NrFlat:=r68NrFlat r pr (by clear * - rootLoc;omega) common67 strong67
 have use71NrEighthFlat:=r71NrEighthFlat r pr (by clear * - rootLoc;omega) common67 strong67
 have use65nr:=r65nr r pr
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
 have r15:=r.data.second_source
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
 have r30:=r.par
 have r31:=r.s0
 have r32:=r.ke
 have r33:=r.boost
 have r34:=r.h0
 have r35:=r.hc
 have r38:=r.tp
 have r39:=r.ro
 have r40:=r.one
 have r41:=r.sharp
 have r42:=r.sharper
 have tr:=r.tr
 have red:=r.red
 have yr0:=r.yr
 have hh:=r.hh
 have la:=r.large
 obtain ⟨r43,r44,r45,r46⟩:=r.nz rfl
 have nonzero:=pr.1 rfl
 obtain ⟨xr,yr,uu,zz,ex,ey,eu,ez,⟨tx,ty,tz⟩,⟨tu,tv,tw⟩,spec⟩:=r.raw.atPlace
 have ext₀:=spec.quo rfl
 have he:=spec.new
 simp only[Tag.extra] at he
 obtain ⟨na,nb,⟨nc,nd⟩⟩:=he
 have rGG:=r.g1
 have rZD:=r.data.denominator
 have hardZ:=fun en iz=>hard72 en iz d
 have base72:=r72NrFlatEven r pr red72 sec72 (by clear * - rootLoc;omega) common67 strong67
 by_contra! bd73
 refine tree73NrSec4 (k:=k) (l:=l) (s:=s) (a:=a) (d:=d) (o:=o) (z:=(a%2)) (i:=i) (b:=b) (yy:=yy) (R:=R) (H:=H) (T:=T) (v:=v) (g:=g) (e:=e) (m:=m) (π₀:=π₀) (xr:=xr) (yr:=yr) (uu:=uu) (zz:=zz) (y:=y) (g₁:=g₁) (zd:=zd) (P:=P) (rA:=((-yy+g)%2)) (rB:=(xr%2)) (rC:=(yr%2)) (mc:=((m+1)/2)) (Pay:=(R-T-(R-T)%64)) (deepRem:=((R-T)%64)) (Sec:=(g₁-g₁%8)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
 ·clear * - r0;omega
 ·clear * - r3;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r34;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r9;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r15 r18;omega
 ·clear * - r15 r18;omega
 ·clear * - r13;omega
 ·clear * - r6 r7;omega
 ·clear * - r27;omega
 ·clear * - yr0;omega
 ·clear * - r38;omega
 ·clear * - r24;omega
 ·clear * - r23 r6 r7 r9;omega
 ·clear * - r10 r12 r8 r9;omega
 ·clear * - r10 r21 r8 r9;omega
 ·clear * - r18 r19 r41 r8;omega
 ·clear * - r18 r19 r42;omega
 ·clear * - ex;omega
 ·clear * - ex;omega
 ·clear * - ey;omega
 ·clear * - ey;omega
 ·clear * - eu;omega
 ·clear * - eu;omega
 ·clear * - ez;omega
 ·clear * - ez;omega
 ·clear * - tx;omega
 ·clear * - tw;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - nb;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r32;omega
 ·clear * - eu ex na nb;omega
 ·clear * - eu ex na nb;omega
 ·clear * - ex;omega
 ·clear * - r32;omega
 ·clear * - r26 r32 r0 r11;omega
 ·clear * - r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - r29 r18 r0;omega
 ·clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * - ;omega
 ·clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * - rootLoc sec72 r32 r30 r18 r45 na nb;omega
 ·clear * - sec72;omega
 ·clear * - ;omega
 ·clear * - ;omega
 ·clear * - r20 r8;omega
 ·clear * - red;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r0;omega
 ·clear * - r5;omega
 ·clear * - r5;omega
 ·clear * - r10 r8;omega
 ·clear * - r11;omega
 ·clear * - r11;omega
 ·clear * - ;omega
 ·clear * - r15 r18;omega
 ·clear * - r7 r6 r13;omega
 ·clear * - r7 r6 r13;omega
 ·clear * - r23;omega
 ·clear * - r27;omega
 ·clear * - r24;omega
 ·clear * - r13;omega
 ·clear * - r21 r8;omega
 ·clear * - r21 r8 r10 r9;omega
 ·clear * - r35;omega
 ·clear * - hh;omega
 ·clear * - ex;omega
 ·clear * - eu;omega
 ·clear * - ey;omega
 ·clear * - ez;omega
 ·clear * - tx ty tz;omega
 ·clear * - tu tv tw;omega
 ·clear * - tu tv tw;omega
 ·clear * - r0 r13 r29 r27;split_ifs at r29 <;> omega
 ·clear * - yr0;omega
 ·clear * - r12 r8;omega
 ·clear * - r10 r8 r12 r9;omega
 ·clear * - r3;omega
 ·clear * - rootLoc rootPaid;omega
 ·clear * - rootLoc rootPaid;omega
 ·clear * - rootLoc rootPaid;omega
 ·clear * - rootLoc rootPaid;omega
 ·clear * - rGG secMore sec72;omega
 ·clear * - rGG secMore sec72;omega
 ·clear * - bd73 secMore rootPaid;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
 ·clear * - rootLoc secMore sec72 r32 r30 r18 r45 na nb eu ex;omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Cp60
end ProofsCompanionNrSec473
